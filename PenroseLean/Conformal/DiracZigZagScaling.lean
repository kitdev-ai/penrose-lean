import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Penrose's Zig-Zag Weyl–Dirac Conformal Scaling & De Sitter CCC Phase-Obstruction Threshold

This module formalizes **Sharp Research Insight #1**, directly auditing and sharpening
Penrose's 2025 CCC Dirac scaling claim (`arXiv:2503.24263`):

1. **Theorem A (Exact `Υ`-Cancellation & Uniqueness of Conformal Weight `-1`):**
   For Penrose's 2-spinor zig-zag Weyl–Dirac system
   `∇_{AA'} α^A = (i m / √2) β_{A'}`, `∇^{AA'} β_{A'} = (i m / √2) α^A`
   with explicit antisymmetric `ε^{AB}` on `Fin 2 → ℂ`, under Weyl rescaling `ĝ = Ω² g`,
   `ε̂^{AB} = Ω⁻¹ ε^{AB}`, `α̂_A = Ω^w α_A`:
   - The connection-shift contraction `∑ B C, ε^{BC} (w Υ_{BA'} α_C - Υ_{CA'} α_B)` equals
     `(w + 1) ∑ B C, ε^{BC} Υ_{BA'} α_C`, which vanishes identically for all `Υ, α`
     **if and only if `w = -1`** (`α̂_A = Ω⁻¹ α_A`, `α̂^A = Ω⁻² α^A`).
   - At `w = -1`, `∇̂_{AA'} α̂^A = Ω⁻² ∇_{AA'} α^A` and `∇̂^{AA'} β̂_{A'} = Ω⁻³ ∇^{AA'} β_{A'}`:
     strict conformal invariance holds for `m = 0`, and exact mass rescaling `m̂ = Ω⁻¹ m` holds
     for `m ≠ 0`.

2. **Theorem B (Big Bang vs. `ℐ⁺` De Sitter Phase-Obstruction & Sharp Decay Threshold):**
   In flat-slicing de Sitter conformal time `η ∈ (-∞, 0)` with `a(η) = -1 / (H η)` (`H > 0`)
   and compactification factor `Ω(η) = 1 / a(η) = -H η → 0⁺` as `η → 0⁻`:
   - At the **Big Bang** (`a → 0⁺`), `m_conf = m * a → 0`.
   - At **Future Infinity `ℐ⁺`** (`η → 0⁻`), for any constant rest mass `m > 0`,
     `m_conf(η) = m / (-H η) → +∞`, and the accumulated conformal-time phase
     `∫_{-η₀}^{-ε} m_conf(η) dη = (m / H) * log(η₀ / ε) → +∞` as `ε → 0⁺`.
   - **Sharp Decay Thresholds:**
     1. Critical logarithmic decay `m(η) = c / |log(-η)|` (`c > 0`): total phase still
        diverges (`(c / H) (log(log(1/ε)) - log(log(1/η₀))) → +∞`).
     2. Super-logarithmic decay `m(η) = c / |log(-η)|^(1 + δ)` (`δ > 0`): total phase
        **converges** (`→ c / (H δ (log(1/η₀))^δ) < ∞`), **even though** pointwise
        effective mass `m_conf(η)` still diverges to `+∞`!
     3. Strict vanishing `m_conf(η) → 0` at `ℐ⁺` holds **iff** `m(η) / (-η) → 0`
        (physical rest mass decays strictly faster than `Ω(η) = e^{-Ht}`).
-/

namespace PenroseLean.Conformal

open Complex Real Filter Topology BigOperators

/-! ## 1. Explicit 2-Spinor Algebra & Zig-Zag Weyl–Dirac System -/

/-- A 2-component Weyl spinor on `Fin 2 → ℂ`. -/
abbrev Spinor2 := Fin 2 → ℂ

/-- The antisymmetric 2-spinor Levi-Civita symbol `ε^{AB}` (and `ε_{AB}`). -/
def eps2 (A B : Fin 2) : ℂ :=
  if A = 0 ∧ B = 1 then 1
  else if A = 1 ∧ B = 0 then -1
  else 0

lemma eps2_antisymm (A B : Fin 2) : eps2 A B = -eps2 B A := by
  fin_cases A <;> fin_cases B <;> simp [eps2]

lemma eps2_self (A : Fin 2) : eps2 A A = 0 := by
  fin_cases A <;> simp [eps2]

/-- Raise a 2-spinor index: `α^A = ∑ B, ε^{AB} α_B`. -/
def raiseSpinor (α : Spinor2) : Spinor2 :=
  fun A => ∑ B : Fin 2, eps2 A B * α B

/-- Lower a 2-spinor index: `α_B = ∑ A, α^A ε_{AB}`. -/
def lowerSpinor (α : Spinor2) : Spinor2 :=
  fun B => ∑ A : Fin 2, α A * eps2 A B

lemma lower_raise_spinor (α : Spinor2) : lowerSpinor (raiseSpinor α) = α := by
  ext C
  fin_cases C <;> simp [lowerSpinor, raiseSpinor, Fin.sum_univ_two, eps2]

lemma raise_lower_spinor (α : Spinor2) : raiseSpinor (lowerSpinor α) = α := by
  ext C
  fin_cases C <;> simp [lowerSpinor, raiseSpinor, Fin.sum_univ_two, eps2]

/-- Spinor divergence `∇_{AA'} α^A = ∑ A B, ε^{AB} (∇_{AA'} α_B)`, where
`D_α A A' B` denotes the covariant derivative `∇_{AA'} α_B`. -/
def spinorDivAlpha (D_α : Fin 2 → Fin 2 → Fin 2 → ℂ) (A' : Fin 2) : ℂ :=
  ∑ A : Fin 2, ∑ B : Fin 2, eps2 A B * D_α A A' B

/-- Primed spinor divergence with raised unprimed index
`∇^{AA'} β_{A'} = ∑ B A' B', ε^{AB} ε^{A'B'} (∇_{BA'} β_{B'})`, where
`D_β B A' B'` denotes `∇_{BA'} β_{B'}`. -/
def spinorDivBeta (D_β : Fin 2 → Fin 2 → Fin 2 → ℂ) (A : Fin 2) : ℂ :=
  ∑ B : Fin 2, ∑ A' : Fin 2, ∑ B' : Fin 2, eps2 A B * eps2 A' B' * D_β B A' B'

/-- Penrose's coupled 2-spinor zig-zag Weyl–Dirac system of mass `m : ℝ`:
`∇_{AA'} α^A = (i m / √2) β_{A'}` and `∇^{AA'} β_{A'} = (i m / √2) α^A`. -/
def SatisfiesZigZagDirac (m : ℝ)
    (α_down β_down : Spinor2)
    (D_α D_β : Fin 2 → Fin 2 → Fin 2 → ℂ) : Prop :=
  (∀ A' : Fin 2, spinorDivAlpha D_α A' =
    (Complex.I * (m : ℂ) / (Real.sqrt 2 : ℂ)) * β_down A') ∧
  (∀ A : Fin 2, spinorDivBeta D_β A =
    (Complex.I * (m : ℂ) / (Real.sqrt 2 : ℂ)) * raiseSpinor α_down A)

/-! ## 2. Theorem A: Exact `Υ`-Cancellation & Conformal Scaling of Zig-Zag Dirac -/

/-- Under Weyl rescaling `ĝ = Ω² g` (`Ω ≠ 0`) with `Υ_{BA'} = Ω⁻¹ ∇_{BA'} Ω`,
the covariant derivative of a weight-`w` lowered unprimed spinor `α̂_C = Ω^w α_C` is
`∇̂_{BA'} α̂_C = Ω^w (∇_{BA'} α_C + w Υ_{BA'} α_C - Υ_{CA'} α_B)` (Penrose–Rindler Vol. 1 §5.6). -/
def conformalSpinorDerivAlpha (Ω_pow_w : ℂ) (w : ℂ)
    (Υ : Fin 2 → Fin 2 → ℂ) (α_down : Spinor2)
    (D_α : Fin 2 → Fin 2 → Fin 2 → ℂ) (B A' C : Fin 2) : ℂ :=
  Ω_pow_w * (D_α B A' C + w * Υ B A' * α_down C - Υ C A' * α_down B)

/-- Under Weyl rescaling `ĝ = Ω² g` with `Υ_{BA'} = Ω⁻¹ ∇_{BA'} Ω`, the covariant derivative
of a weight-`w` lowered primed spinor `β̂_{C'} = Ω^w β_{C'}` is
`∇̂_{BB'} β̂_{C'} = Ω^w (∇_{BB'} β_{C'} + w Υ_{BB'} β_{C'} - Υ_{BC'} β_{B'})`. -/
def conformalSpinorDerivBeta (Ω_pow_w : ℂ) (w : ℂ)
    (Υ : Fin 2 → Fin 2 → ℂ) (β_down : Spinor2)
    (D_β : Fin 2 → Fin 2 → Fin 2 → ℂ) (B B' C' : Fin 2) : ℂ :=
  Ω_pow_w * (D_β B B' C' + w * Υ B B' * β_down C' - Υ B C' * β_down B')

/-- **Theorem A.1 (Exact `Υ`-Cancellation by Antisymmetry of `ε^{BC}`):**
For arbitrary `Υ_{BA'}` and `α_C`, the symmetrized connection shift cancels identically:
`∑ B C, ε^{BC} (Υ_{BA'} α_C + Υ_{CA'} α_B) = 0`. -/
theorem upsilon_cancellation (Υ : Fin 2 → Fin 2 → ℂ) (α : Spinor2) (A' : Fin 2) :
    ∑ B : Fin 2, ∑ C : Fin 2, eps2 B C * (Υ B A' * α C + Υ C A' * α B) = 0 := by
  simp [Fin.sum_univ_two, eps2]
  ring

/-- **General Weight Formula:** For arbitrary conformal weight `w : ℂ`,
`∑ B C, ε^{BC} (w Υ_{BA'} α_C - Υ_{CA'} α_B) = (w + 1) ∑ B C, ε^{BC} Υ_{BA'} α_C`.
Hence universal `Υ`-cancellation holds **if and only if `w = -1`**! -/
theorem upsilon_weight_characterization (w : ℂ) :
    (∀ (Υ : Fin 2 → Fin 2 → ℂ) (α : Spinor2) (A' : Fin 2),
      ∑ B : Fin 2, ∑ C : Fin 2, eps2 B C * (w * Υ B A' * α C - Υ C A' * α B) = 0) ↔
    w = -1 := by
  have hfactor : ∀ (Υ : Fin 2 → Fin 2 → ℂ) (α : Spinor2) (A' : Fin 2),
      ∑ B : Fin 2, ∑ C : Fin 2, eps2 B C * (w * Υ B A' * α C - Υ C A' * α B) =
        (w + 1) * (∑ B : Fin 2, ∑ C : Fin 2, eps2 B C * (Υ B A' * α C)) := by
    intro Υ α A'
    simp [Fin.sum_univ_two, eps2]
    ring
  constructor
  · intro hall
    let Υ0 : Fin 2 → Fin 2 → ℂ := fun B _ => if B = 0 then 1 else 0
    let α0 : Spinor2 := fun C => if C = 1 then 1 else 0
    have h0 := hall Υ0 α0 0
    rw [hfactor] at h0
    have hsum1 : ∑ B : Fin 2, ∑ C : Fin 2, eps2 B C * (Υ0 B 0 * α0 C) = 1 := by
      simp [eps2, Υ0, α0]
    rw [hsum1, mul_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro hw Υ α A'
    rw [hfactor, hw]
    ring

/-- **Theorem A.2 (Exact Conformal Covariance of Both Weyl Operators at Weight `w = -1`):**
Under `ĝ = Ω² g` (`Ω ≠ 0`), `ε̂^{AB} = Ω⁻¹ ε^{AB}`, `α̂_A = Ω⁻¹ α_A`, `β̂_{A'} = Ω⁻¹ β_{A'}`:
1. `∇̂_{AA'} α̂^A = Ω⁻² ∇_{AA'} α^A`,
2. `∇̂^{AA'} β̂_{A'} = Ω⁻³ ∇^{AA'} β_{A'}`. -/
theorem conformal_weyl_operators (Ω : ℝ)
    (Υ : Fin 2 → Fin 2 → ℂ) (α_down β_down : Spinor2)
    (D_α D_β : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∀ A' : Fin 2,
      ∑ B : Fin 2, ∑ C : Fin 2,
        ((Ω : ℂ)⁻¹ * eps2 B C) *
          conformalSpinorDerivAlpha (Ω : ℂ)⁻¹ (-1) Υ α_down D_α B A' C =
        ((Ω : ℂ) ^ 2)⁻¹ * spinorDivAlpha D_α A') ∧
    (∀ A : Fin 2,
      ∑ B : Fin 2, ∑ B' : Fin 2, ∑ C' : Fin 2,
        ((Ω : ℂ)⁻¹ * eps2 A B) * ((Ω : ℂ)⁻¹ * eps2 B' C') *
          conformalSpinorDerivBeta (Ω : ℂ)⁻¹ (-1) Υ β_down D_β B B' C' =
        ((Ω : ℂ) ^ 3)⁻¹ * spinorDivBeta D_β A) := by
  constructor
  · intro A'
    unfold conformalSpinorDerivAlpha spinorDivAlpha
    simp [Fin.sum_univ_two, eps2]
    ring
  · intro A
    unfold conformalSpinorDerivBeta spinorDivBeta
    fin_cases A <;> (simp [Fin.sum_univ_two, eps2]; ring)

/-- **Theorem A.3 (Exact Conformal Rescaling of the Zig-Zag Dirac System):**
If `(α, β)` solves the zig-zag Dirac system with mass `m`, then under `ĝ = Ω² g` (`Ω ≠ 0`)
with `α̂_A = Ω⁻¹ α_A` (`α̂^A = Ω⁻² α^A`), `β̂_{A'} = Ω⁻¹ β_{A'}`, the rescaled spinors
solve the exact rescaled zig-zag Dirac system with effective mass `m̂ = Ω⁻¹ * m`!
In particular, the massless system (`m = 0`) is strictly conformally invariant (`m̂ = 0`). -/
theorem zigzag_dirac_conformal_rescaling (Ω m : ℝ)
    (Υ : Fin 2 → Fin 2 → ℂ) (α_down β_down : Spinor2)
    (D_α D_β : Fin 2 → Fin 2 → Fin 2 → ℂ)
    (hDirac : SatisfiesZigZagDirac m α_down β_down D_α D_β) :
    let α_hat_up : Spinor2 := fun A => ((Ω : ℂ) ^ 2)⁻¹ * raiseSpinor α_down A
    let β_hat_down : Spinor2 := fun A' => (Ω : ℂ)⁻¹ * β_down A'
    let m_hat : ℝ := Ω⁻¹ * m
    (∀ A' : Fin 2,
      ∑ B : Fin 2, ∑ C : Fin 2,
        ((Ω : ℂ)⁻¹ * eps2 B C) *
          conformalSpinorDerivAlpha (Ω : ℂ)⁻¹ (-1) Υ α_down D_α B A' C =
        (Complex.I * (m_hat : ℂ) / (Real.sqrt 2 : ℂ)) * β_hat_down A') ∧
    (∀ A : Fin 2,
      ∑ B : Fin 2, ∑ B' : Fin 2, ∑ C' : Fin 2,
        ((Ω : ℂ)⁻¹ * eps2 A B) * ((Ω : ℂ)⁻¹ * eps2 B' C') *
          conformalSpinorDerivBeta (Ω : ℂ)⁻¹ (-1) Υ β_down D_β B B' C' =
        (Complex.I * (m_hat : ℂ) / (Real.sqrt 2 : ℂ)) * α_hat_up A) := by
  have hOps := conformal_weyl_operators Ω Υ α_down β_down D_α D_β
  dsimp only
  constructor
  · intro A'
    rw [hOps.1 A', hDirac.1 A']
    push_cast
    ring
  · intro A
    rw [hOps.2 A, hDirac.2 A]
    push_cast
    ring

/-! ## 3. Theorem B: Big Bang vs. `ℐ⁺` De Sitter Phase-Obstruction & Sharp Decay Threshold -/

/-- Flat-slicing de Sitter scale factor `a(η) = -1 / (H * η)` for conformal time `η < 0`. -/
noncomputable def dSScaleFactor (H η : ℝ) : ℝ := -1 / (H * η)

/-- Conformal compactification factor `Ω(η) = 1 / a(η) = -H * η` approaching `0⁺` at `ℐ⁺`
(`η → 0⁻`). -/
noncomputable def dSOmega (H η : ℝ) : ℝ := -(H * η)

lemma dSOmega_eq_inv_scaleFactor (H η : ℝ) (hH : H ≠ 0) (hη : η ≠ 0) :
    dSOmega H η = (dSScaleFactor H η)⁻¹ := by
  unfold dSOmega dSScaleFactor
  field_simp [hH, hη]

/-- Effective conformal mass `m_conf = m / Ω = Ω⁻¹ * m` in the compactified bridging metric. -/
noncomputable def conformalMass (Ω m : ℝ) : ℝ := m / Ω

/-- **Big Bang Vanishing (`a → 0⁺`):** At a Big Bang singularity (`Ω_BB = a⁻¹`),
the effective conformal mass `m_conf(a) = m / a⁻¹ = m * a` vanishes continuously to `0`
as `a → 0⁺` for any constant physical mass `m`. -/
theorem bigBang_conformalMass_tendsto_zero (m : ℝ) :
    Tendsto (fun a : ℝ => conformalMass a⁻¹ m) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun a : ℝ => conformalMass a⁻¹ m) = fun a : ℝ => m * a := by
    ext a
    simp [conformalMass, div_inv_eq_mul]
  rw [heq]
  have h0 : Tendsto (fun a : ℝ => m * a) (𝓝 0) (𝓝 (m * 0)) :=
    (continuous_const.mul continuous_id).continuousAt
  rw [mul_zero] at h0
  exact h0.mono_left nhdsWithin_le_nhds

/-- **Future Infinity `ℐ⁺` Divergence (`η → 0⁻`) for Constant Physical Mass `m > 0`:**
In flat-slicing de Sitter (`H > 0`), `m_conf(η) = m / (-H * η) → +∞` as `η → 0⁻`!
This sharpens the Big Bang vs. `ℐ⁺` asymmetry: constant rest mass scales to `0` at the
Big Bang, but diverges to `+∞` at `ℐ⁺`. -/
theorem deSitter_constMass_conformalMass_tendsto_atTop
    (H m : ℝ) (hH : 0 < H) (hm : 0 < m) :
    Tendsto (fun η : ℝ => conformalMass (dSOmega H η) m) (𝓝[<] 0) atTop := by
  have heq : (fun η : ℝ => conformalMass (dSOmega H η) m) =
      fun η : ℝ => (m / H) * (-η)⁻¹ := by
    ext η
    unfold conformalMass dSOmega
    ring
  rw [heq]
  have hneg : Tendsto (fun η : ℝ => -η) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_neg.continuousAt (x := (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact neg_pos.mpr (Set.mem_Iio.mp hη)
  have hinv : Tendsto (fun η : ℝ => (-η)⁻¹) (𝓝[<] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hneg
  exact Filter.Tendsto.const_mul_atTop (div_pos hm hH) hinv

/-- **Exact Accumulated Conformal-Time Phase Integral for Constant Rest Mass `m`:**
For `H > 0` and `0 < ε ≤ η₀`:
`∫_{-η₀}^{-ε} (m / (-H * η)) dη = (m / H) * log (η₀ / ε)`. -/
theorem deSitter_constMass_phase_integral
    (H m η₀ ε : ℝ) (hH : 0 < H) (hε : 0 < ε) (hεη : ε ≤ η₀) :
    ∫ η in (-η₀)..(-ε), conformalMass (dSOmega H η) m = (m / H) * Real.log (η₀ / ε) := by
  set F : ℝ → ℝ := fun η => -(m / H) * Real.log (-η)
  have hderiv : ∀ η ∈ Set.uIcc (-η₀) (-ε),
      HasDerivAt F (conformalMass (dSOmega H η) m) η := by
    intro η hη
    rw [Set.uIcc_of_le (by linarith)] at hη
    have hη_neg : η < 0 := lt_of_le_of_lt hη.2 (by linarith)
    have hneg_ne : -η ≠ 0 := ne_of_gt (neg_pos.mpr hη_neg)
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) η := (hasDerivAt_id η).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.log (-x)) ((-η)⁻¹ * (-1)) η :=
      (Real.hasDerivAt_log hneg_ne).comp η h1
    have h3 : HasDerivAt F (-(m / H) * ((-η)⁻¹ * (-1))) η := h2.const_mul (-(m / H))
    convert h3 using 1
    unfold conformalMass dSOmega
    have hHne : H ≠ 0 := ne_of_gt hH
    have hηne : η ≠ 0 := ne_of_lt hη_neg
    field_simp [hHne, hηne]
  have hint : IntervalIntegrable (fun η => conformalMass (dSOmega H η) m)
      MeasureTheory.volume (-η₀) (-ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    intro η hη
    have hη_neg : η < 0 := lt_of_le_of_lt hη.2 (by linarith)
    have hden_ne : dSOmega H η ≠ 0 := by
      unfold dSOmega
      nlinarith
    exact (continuousAt_const.div (continuous_const.mul continuous_id).neg.continuousAt
      hden_ne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, neg_neg]
  have hη₀_ne : η₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le hε hεη)
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  rw [Real.log_div hη₀_ne hε_ne]
  ring

/-- **Logarithmic Divergence of Conformal Phase for Any Constant Mass `m > 0`:**
As `ε → 0⁺`, the accumulated phase `(m / H) * log (η₀ / ε) → +∞`, producing an essential
infinite-oscillation singularity at `ℐ⁺`. -/
theorem deSitter_constMass_phase_diverges
    (H m η₀ : ℝ) (hH : 0 < H) (hm : 0 < m) (hη₀ : 0 < η₀) :
    Tendsto (fun ε : ℝ => (m / H) * Real.log (η₀ / ε)) (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun ε : ℝ => η₀ / ε) (𝓝[>] (0 : ℝ)) atTop := by
    have : (fun ε : ℝ => η₀ / ε) = fun ε : ℝ => η₀ * ε⁻¹ := by
      ext ε; rw [div_eq_mul_inv]
    rw [this]
    exact Filter.Tendsto.const_mul_atTop hη₀ tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun ε : ℝ => Real.log (η₀ / ε)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hdiv
  exact Filter.Tendsto.const_mul_atTop (div_pos hm hH) hlog

/-! ### Sharp Decay Thresholds (1, 2, 3) -/

/-- **Threshold 1 (Critical Logarithmic Decay `m(η) = c / |log(-η)|` Still Diverges!):**
For `0 < ε ≤ η₀ < exp(-1)` (so `-log(-η) = |log(-η)| > 1`), the exact accumulated phase is
`(c / H) * (log(log(1/ε)) - log(log(1/η₀)))`, which still diverges to `+∞` as `ε → 0⁺`! -/
theorem threshold1_log_decay_phase_integral
    (H c η₀ ε : ℝ) (hH : 0 < H) (hε : 0 < ε) (hεη : ε ≤ η₀)
    (hη₀ : η₀ < Real.exp (-1)) :
    ∫ η in (-η₀)..(-ε),
        conformalMass (dSOmega H η) (c / |Real.log (-η)|) =
      (c / H) * (Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / η₀))) := by
  set G : ℝ → ℝ := fun η => (c / H) * Real.log (-Real.log (-η))
  have hlog_neg_gt_one : ∀ η ∈ Set.Icc (-η₀) (-ε), 1 < -Real.log (-η) := by
    intro η hη
    have hpos : 0 < -η := by linarith [hη.2]
    have hlt : -η < Real.exp (-1) := by linarith [hη.1]
    have hloglt : Real.log (-η) < -1 := by
      have := Real.log_lt_log hpos hlt
      rwa [Real.log_exp] at this
    linarith
  have hderiv : ∀ η ∈ Set.uIcc (-η₀) (-ε),
      HasDerivAt G (conformalMass (dSOmega H η) (c / |Real.log (-η)|)) η := by
    intro η hη
    rw [Set.uIcc_of_le (by linarith)] at hη
    have hpos : 0 < -η := by linarith [hη.2]
    have hgt1 : 1 < -Real.log (-η) := hlog_neg_gt_one η hη
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) η := (hasDerivAt_id η).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.log (-x)) ((-η)⁻¹ * (-1)) η :=
      (Real.hasDerivAt_log (ne_of_gt hpos)).comp η h1
    have h3 : HasDerivAt (fun x : ℝ => -Real.log (-x)) (-((-η)⁻¹ * (-1))) η := h2.neg
    have h4 : HasDerivAt (fun x : ℝ => Real.log (-Real.log (-x)))
        ((-Real.log (-η))⁻¹ * (-((-η)⁻¹ * (-1)))) η :=
      (Real.hasDerivAt_log (ne_of_gt (by linarith))).comp η h3
    have h5 : HasDerivAt G ((c / H) * ((-Real.log (-η))⁻¹ * (-((-η)⁻¹ * (-1))))) η :=
      h4.const_mul (c / H)
    convert h5 using 1
    have habs : |Real.log (-η)| = -Real.log (-η) := abs_of_neg (by linarith)
    unfold conformalMass dSOmega
    rw [habs]
    have hHne : H ≠ 0 := ne_of_gt hH
    have hηne : η ≠ 0 := by linarith
    have hlne : Real.log (-η) ≠ 0 := by linarith
    field_simp [hHne, hηne, hlne]
  have hint : IntervalIntegrable
      (fun η => conformalMass (dSOmega H η) (c / |Real.log (-η)|))
      MeasureTheory.volume (-η₀) (-ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    intro η hη
    have hpos : 0 < -η := by linarith [hη.2]
    have hgt1 : 1 < -Real.log (-η) := hlog_neg_gt_one η hη
    have hlog_ne : |Real.log (-η)| ≠ 0 := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hden_ne : dSOmega H η ≠ 0 := by
      unfold dSOmega; nlinarith
    have hcont_log : ContinuousAt (fun x : ℝ => |Real.log (-x)|) η :=
      continuous_abs.continuousAt.comp
        ((Real.continuousAt_log (ne_of_gt hpos)).comp continuous_neg.continuousAt)
    have hcont_num : ContinuousAt (fun x : ℝ => c / |Real.log (-x)|) η :=
      continuousAt_const.div hcont_log hlog_ne
    exact (hcont_num.div (continuous_const.mul continuous_id).neg.continuousAt
      hden_ne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, neg_neg]
  have h1 : -Real.log ε = Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
  have h2 : -Real.log η₀ = Real.log (1 / η₀) := by
    rw [one_div, Real.log_inv]
  rw [h1, h2]
  ring

/-- The critical logarithmic decay phase `(c / H) (log(log(1/ε)) - log(log(1/η₀)))`
still diverges to `+∞` as `ε → 0⁺`. -/
theorem threshold1_log_decay_phase_diverges
    (H c η₀ : ℝ) (hH : 0 < H) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => (c / H) * (Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / η₀))))
      (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    have : (fun ε : ℝ => 1 / ε) = fun ε : ℝ => ε⁻¹ := by ext ε; rw [one_div]
    rw [this]
    exact tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun ε : ℝ => Real.log (Real.log (1 / ε))) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1)
  have h3 : Tendsto (fun ε : ℝ => Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / η₀)))
      (𝓝[>] (0 : ℝ)) atTop :=
    Filter.Tendsto.atTop_add h2 tendsto_const_nhds
  exact Filter.Tendsto.const_mul_atTop (div_pos hc hH) h3

/-- **Threshold 2a (Super-Logarithmic Decay `m(η) = c / |log(-η)|^(1 + δ)` (`δ > 0`) Has
FINITE Total Phase!):**
For `δ > 0` and `0 < ε ≤ η₀ < exp(-1)`, the accumulated conformal phase equals
`(c / (H * δ)) * ((log(1/η₀))^(-δ) - (log(1/ε))^(-δ))`. -/
theorem threshold2_superlog_decay_phase_integral
    (H c δ η₀ ε : ℝ) (hH : 0 < H) (hδ : 0 < δ) (hε : 0 < ε) (hεη : ε ≤ η₀)
    (hη₀ : η₀ < Real.exp (-1)) :
    ∫ η in (-η₀)..(-ε),
        conformalMass (dSOmega H η) (c / |Real.log (-η)| ^ (1 + δ)) =
      (c / (H * δ)) *
        ((Real.log (1 / η₀)) ^ (-δ) - (Real.log (1 / ε)) ^ (-δ)) := by
  set K : ℝ → ℝ := fun η => -(c / (H * δ)) * (-Real.log (-η)) ^ (-δ)
  have hlog_neg_gt_one : ∀ η ∈ Set.Icc (-η₀) (-ε), 1 < -Real.log (-η) := by
    intro η hη
    have hpos : 0 < -η := by linarith [hη.2]
    have hlt : -η < Real.exp (-1) := by linarith [hη.1]
    have hloglt : Real.log (-η) < -1 := by
      have := Real.log_lt_log hpos hlt
      rwa [Real.log_exp] at this
    linarith
  have hderiv : ∀ η ∈ Set.uIcc (-η₀) (-ε),
      HasDerivAt K (conformalMass (dSOmega H η) (c / |Real.log (-η)| ^ (1 + δ))) η := by
    intro η hη
    rw [Set.uIcc_of_le (by linarith)] at hη
    have hpos : 0 < -η := by linarith [hη.2]
    have hgt1 : 1 < -Real.log (-η) := hlog_neg_gt_one η hη
    have hLpos : 0 < -Real.log (-η) := by linarith
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) η := (hasDerivAt_id η).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.log (-x)) ((-η)⁻¹ * (-1)) η :=
      (Real.hasDerivAt_log (ne_of_gt hpos)).comp η h1
    have h3 : HasDerivAt (fun x : ℝ => -Real.log (-x)) (-((-η)⁻¹ * (-1))) η := h2.neg
    have h4 : HasDerivAt (fun x : ℝ => (-Real.log (-x)) ^ (-δ))
        ((-δ) * (-Real.log (-η)) ^ (-δ - 1) * (-((-η)⁻¹ * (-1)))) η := by
      have hr := Real.hasDerivAt_rpow_const (p := -δ) (Or.inl (ne_of_gt hLpos))
      exact hr.comp η h3
    have h5 : HasDerivAt K
        (-(c / (H * δ)) * ((-δ) * (-Real.log (-η)) ^ (-δ - 1) * (-((-η)⁻¹ * (-1))))) η :=
      h4.const_mul (-(c / (H * δ)))
    convert h5 using 1
    have habs : |Real.log (-η)| = -Real.log (-η) := abs_of_neg (by linarith)
    unfold conformalMass dSOmega
    rw [habs]
    have hrpow : (-Real.log (-η)) ^ (-δ - 1) = ((-Real.log (-η)) ^ (1 + δ))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hLpos)]
      congr 1
      ring
    rw [hrpow]
    have hHne : H ≠ 0 := ne_of_gt hH
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hηne : η ≠ 0 := by linarith
    have hLpow_ne : (-Real.log (-η)) ^ (1 + δ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hLpos _)
    field_simp [hHne, hδne, hηne, hLpow_ne]
  have hint : IntervalIntegrable
      (fun η => conformalMass (dSOmega H η) (c / |Real.log (-η)| ^ (1 + δ)))
      MeasureTheory.volume (-η₀) (-ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by linarith)]
    intro η hη
    have hpos : 0 < -η := by linarith [hη.2]
    have hgt1 : 1 < -Real.log (-η) := hlog_neg_gt_one η hη
    have hLpos : 0 < -Real.log (-η) := by linarith
    have habs_pos : 0 < |Real.log (-η)| := by
      rw [abs_of_neg (by linarith)]; exact hLpos
    have hpow_ne : |Real.log (-η)| ^ (1 + δ) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos habs_pos _)
    have hden_ne : dSOmega H η ≠ 0 := by
      unfold dSOmega; nlinarith
    have hcont_abs : ContinuousAt (fun x : ℝ => |Real.log (-x)|) η :=
      continuous_abs.continuousAt.comp
        ((Real.continuousAt_log (ne_of_gt hpos)).comp continuous_neg.continuousAt)
    have hcont_pow : ContinuousAt (fun x : ℝ => |Real.log (-x)| ^ (1 + δ)) η :=
      ContinuousAt.rpow_const hcont_abs (Or.inl (ne_of_gt habs_pos))
    have hcont_num : ContinuousAt (fun x : ℝ => c / |Real.log (-x)| ^ (1 + δ)) η :=
      continuousAt_const.div hcont_pow hpow_ne
    exact (hcont_num.div (continuous_const.mul continuous_id).neg.continuousAt
      hden_ne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [K, neg_neg]
  have h1 : -Real.log ε = Real.log (1 / ε) := by rw [one_div, Real.log_inv]
  have h2 : -Real.log η₀ = Real.log (1 / η₀) := by rw [one_div, Real.log_inv]
  rw [h1, h2]
  ring

/-- **Threshold 2b (Finite Conformal Phase Limit for `δ > 0`):**
As `ε → 0⁺`, the accumulated phase for `m(η) = c / |log(-η)|^(1 + δ)` converges to
the finite value `(c / (H * δ)) * (log (1 / η₀))^(-δ)`. -/
theorem threshold2_superlog_decay_phase_converges
    (H c δ η₀ : ℝ) (hδ : 0 < δ) :
    Tendsto
      (fun ε : ℝ => (c / (H * δ)) * ((Real.log (1 / η₀)) ^ (-δ) - (Real.log (1 / ε)) ^ (-δ)))
      (𝓝[>] 0)
      (𝓝 ((c / (H * δ)) * (Real.log (1 / η₀)) ^ (-δ))) := by
  have h1 : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
    have : (fun ε : ℝ => 1 / ε) = fun ε : ℝ => ε⁻¹ := by ext ε; rw [one_div]
    rw [this]
    exact tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp h1
  have hrpow : Tendsto (fun ε : ℝ => (Real.log (1 / ε)) ^ (-δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp hlog
  have hsub : Tendsto
      (fun ε : ℝ => (Real.log (1 / η₀)) ^ (-δ) - (Real.log (1 / ε)) ^ (-δ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.log (1 / η₀)) ^ (-δ) - 0)) :=
    tendsto_const_nhds.sub hrpow
  rw [sub_zero] at hsub
  exact hsub.const_mul (c / (H * δ))

/-- **Threshold 2c (Pointwise Conformal Mass Still Diverges Even When Phase Converges!):**
For `m(η) = c / |log(-η)|^(1 + δ)` (`c, H, δ > 0`), the total phase converges, **yet**
the effective conformal mass `m_conf(η) = m(η) / (-H * η)` still diverges to `+∞` as `η → 0⁻`!
This cleanly separates finite conformal phase from pointwise mass vanishing. -/
theorem threshold2_superlog_conformalMass_still_diverges
    (H c δ : ℝ) (hH : 0 < H) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun η : ℝ => conformalMass (dSOmega H η) (c / |Real.log (-η)| ^ (1 + δ)))
      (𝓝[<] 0) atTop := by
  -- Substitute u = (-η)⁻¹ → +∞; then m_conf = (c / H) * (u / (log u)^(1 + δ)).
  have hu : Tendsto (fun η : ℝ => (-η)⁻¹) (𝓝[<] (0 : ℝ)) atTop := by
    have hneg : Tendsto (fun η : ℝ => -η) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (continuous_neg.continuousAt (x := (0 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact neg_pos.mpr (Set.mem_Iio.mp hη)
    exact tendsto_inv_nhdsGT_zero.comp hneg
  -- Show u / (log u)^(1 + δ) → +∞ as u → +∞.
  have hdiv_atTop : Tendsto (fun u : ℝ => u / (Real.log u) ^ (1 + δ)) atTop atTop := by
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hexp_pos : 0 < (1 + δ)⁻¹ := inv_pos.mpr h1δ_pos
    -- (log u) / u^((1+δ)⁻¹) → 0 as u → +∞
    have hlo := (isLittleO_log_rpow_atTop hexp_pos).tendsto_div_nhds_zero
    -- Raise to power (1 + δ) > 0: ((log u) / u^((1+δ)⁻¹))^(1+δ) → 0⁺
    have hpow0 : Tendsto (fun u : ℝ => (Real.log u) ^ (1 + δ) / u) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcomp : Tendsto (fun u : ℝ => (Real.log u / u ^ (1 + δ)⁻¹) ^ (1 + δ))
            atTop (𝓝 ((0 : ℝ) ^ (1 + δ))) :=
          ((Real.continuous_rpow_const (le_of_lt h1δ_pos)).tendsto 0).comp hlo
        rw [Real.zero_rpow (ne_of_gt h1δ_pos)] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu1
        have hlu_nonneg : 0 ≤ Real.log u := le_of_lt (Real.log_pos hu1)
        have hu_pos : 0 < u := by linarith
        have hupow_nonneg : 0 ≤ u ^ (1 + δ)⁻¹ := le_of_lt (Real.rpow_pos_of_pos hu_pos _)
        rw [Real.div_rpow hlu_nonneg hupow_nonneg, ← Real.rpow_mul (le_of_lt hu_pos),
          inv_mul_cancel₀ (ne_of_gt h1δ_pos), Real.rpow_one]
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu1
        exact div_pos (Real.rpow_pos_of_pos (Real.log_pos hu1) _) (by linarith)
    have hinv_top := tendsto_inv_nhdsGT_zero.comp hpow0
    refine hinv_top.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u _
    simp only [Function.comp_apply, inv_div]
  have hcomp : Tendsto (fun η : ℝ => (c / H) * ((-η)⁻¹ / (Real.log (-η)⁻¹) ^ (1 + δ)))
      (𝓝[<] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hc hH) (hdiv_atTop.comp hu)
  refine hcomp.congr' ?_
  have hev : ∀ᶠ η : ℝ in 𝓝[<] (0 : ℝ), η ∈ Set.Ioo (-1 : ℝ) 0 := by
    have hopen : Set.Ioo (-1 : ℝ) 0 ∈ 𝓝[<] (0 : ℝ) := by
      have h1 : Set.Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
      have h2 : Set.Ioi (-1 : ℝ) ∈ 𝓝[<] (0 : ℝ) := nhdsWithin_le_nhds h1
      filter_upwards [h2, self_mem_nhdsWithin] with η hη1 hη2
      exact ⟨hη1, hη2⟩
    exact hopen
  filter_upwards [hev] with η hη
  have hneg_pos : 0 < -η := by linarith [hη.2]
  have hneg_lt1 : -η < 1 := by linarith [hη.1]
  have hlog_neg : Real.log (-η) < 0 := Real.log_neg hneg_pos hneg_lt1
  have habs : |Real.log (-η)| = Real.log (-η)⁻¹ := by
    rw [Real.log_inv, abs_of_neg hlog_neg]
  unfold conformalMass dSOmega
  rw [habs]
  have hHne : H ≠ 0 := ne_of_gt hH
  have hηne : η ≠ 0 := by linarith [hη.2]
  field_simp [hHne, hηne]

/-- **Threshold 3 (Exact Criterion for Strict Vanishing `m_conf(η) → 0` at `ℐ⁺`):**
For any rest-mass profile `m : ℝ → ℝ` and `H > 0`, the effective conformal mass
`m_conf(η) = m(η) / (-H * η)` vanishes at `ℐ⁺` (`η → 0⁻`) **if and only if**
`m(η) / (-η) → 0` (i.e., physical rest mass decays strictly faster than
`Ω(η) = -H * η = e^{-Ht}`). -/
theorem threshold3_strict_vanishing_iff_faster_than_omega
    (H : ℝ) (hH : 0 < H) (m : ℝ → ℝ) :
    Tendsto (fun η : ℝ => conformalMass (dSOmega H η) (m η)) (𝓝[<] 0) (𝓝 0) ↔
      Tendsto (fun η : ℝ => m η / (-η)) (𝓝[<] 0) (𝓝 0) := by
  have hrel : (fun η : ℝ => conformalMass (dSOmega H η) (m η)) =
      fun η : ℝ => H⁻¹ * (m η / (-η)) := by
    ext η
    unfold conformalMass dSOmega
    ring
  rw [hrel]
  constructor
  · intro h
    have hmul := h.const_mul H
    rw [mul_zero] at hmul
    refine hmul.congr fun η => ?_
    have hHne : H ≠ 0 := ne_of_gt hH
    field_simp [hHne]
  · intro h
    have hmul := h.const_mul H⁻¹
    rwa [mul_zero] at hmul

/-- Cosmic-time restatement of Threshold 3: under `η(t) = -H⁻¹ e^{-Ht}`,
`Ω(η(t)) = e^{-Ht}`, so `m_conf(t) = m_phys(t) * e^{Ht}`, which vanishes as `t → +∞`
iff `m_phys(t)` decays strictly faster than `e^{-Ht}`. -/
theorem threshold3_cosmic_time_form (H : ℝ) (hH : 0 < H) (m_phys : ℝ → ℝ) (t : ℝ) :
    conformalMass (dSOmega H (-(H⁻¹ * Real.exp (-H * t)))) (m_phys t) =
      m_phys t * Real.exp (H * t) := by
  unfold conformalMass dSOmega
  have hHne : H ≠ 0 := ne_of_gt hH
  have h1 : -(H * -(H⁻¹ * Real.exp (-H * t))) = Real.exp (-(H * t)) := by
    rw [neg_mul]
    field_simp [hHne]
  rw [h1, Real.exp_neg, div_inv_eq_mul]

end PenroseLean.Conformal
