import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Null Raychaudhuri Riccati Focusing & Quantum Focusing Conjecture (QFC) Interface

This module formalizes:
1. **Theorem A (Exact Null Raychaudhuri Riccati Blow-Up Bound):**
   If a smooth expansion scalar `θ : ℝ → ℝ` satisfies `θ 0 = θ₀ < 0` and the Riccati differential
   inequality `θ'(λ) ≤ -c * (θ λ)^2` (`c > 0`, with `c = 1/2` for null congruences and `c = 1/3`
   for timelike congruences), then:
   - `θ(λ) < 0` and `θ(λ) ≤ θ₀ / (1 + c * θ₀ * λ)` whenever `1 + c * θ₀ * λ > 0`;
   - **Finite-Affine-Length Blow-Up:** no smooth solution can exist on `[0, L]` for
     `L ≥ 1 / (c * |θ₀|)` (in particular `L ≥ 2 / |θ₀|` for null congruences).
2. **Theorem B (Unified Classical Raychaudhuri / Quantum Focusing Conjecture Interface):**
   An abstract `FocusingLaw` structure capturing generalized expansion `Θ` with quadratic
   coefficient `c ≥ 0` (`Θ' ≤ -c * Θ²`), instantiated by:
   - Classical null Raychaudhuri (`c = 1/2`, from shear² ≥ 0 and NCC `R_{ab} k^a k^b ≥ 0`);
   - Classical timelike Raychaudhuri (`c = 1/3`, from Strong Energy / Timelike Convergence);
   - Wall (2013) / Bousso–Fisher–Leichenauer–Wall (2016) QFC (`c = 0`, `Θ' ≤ 0`, `Θ₀ < 0`).
   We prove an explicit smooth counterexample (`Θ(λ) = -1`) demonstrating that pure QFC
   monotonicity (`Θ' ≤ 0` + `Θ₀ < 0`) does **not** force finite-parameter blow-up on its own,
   and then prove the **Wall Entropy-Floor Focusing Theorem**, isolating the exact additional
   lower-bound ingredient (`S_gen ≥ S_min` with `S_gen' ≤ Θ`) that forces finite-affine-length
   incompleteness under QFC.
-/

namespace PenroseLean.Singularities

open Set

/-! ### General Riccati Differential Inequality (`θ' ≤ -c * θ²`) -/

/-- Under `θ'(λ) ≤ -c * (θ λ)^2` with `c ≥ 0` on `[0, L]`, `θ` is antitone on `[0, L]`. -/
theorem riccati_antitoneOn {θ θ' : ℝ → ℝ} {L c : ℝ} (hc : 0 ≤ c)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -c * (θ t) ^ 2) :
    AntitoneOn θ (Icc 0 L) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Icc 0 L := interior_subset ht
    rw [(hderiv t ht').deriv]
    have hsq : 0 ≤ (θ t) ^ 2 := sq_nonneg (θ t)
    nlinarith [hric t ht']

/-- If `θ 0 = θ₀ < 0` and `θ' ≤ -c * θ²` (`c ≥ 0`) on `[0, L]`, then `θ t ≤ θ₀ < 0`
for all `t ∈ [0, L]`. -/
theorem riccati_neg_on {θ θ' : ℝ → ℝ} {L c θ₀ : ℝ} (hc : 0 ≤ c) (hθ₀ : θ₀ < 0)
    (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -c * (θ t) ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    θ t ≤ θ₀ ∧ θ t < 0 := by
  have hanti := riccati_antitoneOn hc hderiv hric
  have h0mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle : θ t ≤ θ 0 := hanti h0mem ht ht.1
  rw [h0] at hle
  exact ⟨hle, lt_of_le_of_lt hle hθ₀⟩

/-- Core reciprocal comparison inequality for the Riccati inequality `θ' ≤ -c * θ²`:
on `[0, L]`, `1 / θ t ≥ 1 / θ₀ + c * t`. -/
theorem riccati_inv_ge {θ θ' : ℝ → ℝ} {L c θ₀ : ℝ} (hc : 0 ≤ c) (hθ₀ : θ₀ < 0)
    (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -c * (θ t) ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    1 / θ₀ + c * t ≤ 1 / θ t := by
  let w : ℝ → ℝ := fun s => (θ s)⁻¹ - c * s
  have hne : ∀ s ∈ Icc 0 L, θ s ≠ 0 := fun s hs =>
    ne_of_lt (riccati_neg_on hc hθ₀ h0 hderiv hric hs).2
  have hwderiv : ∀ s ∈ Icc 0 L, HasDerivAt w (-(θ' s) / (θ s) ^ 2 - c) s := by
    intro s hs
    have hinv : HasDerivAt (fun x => (θ x)⁻¹) (-(θ' s) / (θ s) ^ 2) s :=
      (hderiv s hs).inv (hne s hs)
    have hlin : HasDerivAt (fun x => c * x) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    exact hinv.sub hlin
  have hwmono : MonotoneOn w (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    · intro s hs
      exact (hwderiv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hwderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Icc 0 L := interior_subset hs
      rw [(hwderiv s hs').deriv]
      have hsq : 0 < (θ s) ^ 2 := sq_pos_of_ne_zero (hne s hs')
      have hnum : c * (θ s) ^ 2 ≤ -(θ' s) := by linarith [hric s hs']
      have hdiv : c ≤ -(θ' s) / (θ s) ^ 2 := by
        rw [le_div_iff₀ hsq]
        exact hnum
      linarith
  have h0mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle : w 0 ≤ w t := hwmono h0mem ht ht.1
  dsimp only [w] at hle
  rw [h0, mul_zero, sub_zero] at hle
  simpa [one_div] using (by linarith : (θ₀)⁻¹ + c * t ≤ (θ t)⁻¹)

/-- Exact Riccati upper bound `θ t ≤ θ₀ / (1 + c * θ₀ * t)` whenever `1 + c * θ₀ * t > 0`. -/
theorem riccati_upper_bound {θ θ' : ℝ → ℝ} {L c θ₀ : ℝ} (hc : 0 ≤ c) (hθ₀ : θ₀ < 0)
    (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -c * (θ t) ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 L) (hden : 0 < 1 + c * θ₀ * t) :
    θ t ≤ θ₀ / (1 + c * θ₀ * t) := by
  have hθt : θ t < 0 := (riccati_neg_on hc hθ₀ h0 hderiv hric ht).2
  have hinv := riccati_inv_ge hc hθ₀ h0 hderiv hric ht
  have hprod : 0 < θ t * θ₀ := mul_pos_of_neg_of_neg hθt hθ₀
  have h1 : (1 / θ₀ + c * t) * (θ t * θ₀) ≤ (1 / θ t) * (θ t * θ₀) :=
    mul_le_mul_of_nonneg_right hinv (le_of_lt hprod)
  have hθ₀_ne : θ₀ ≠ 0 := ne_of_lt hθ₀
  have hθt_ne : θ t ≠ 0 := ne_of_lt hθt
  have hL : (1 / θ₀ + c * t) * (θ t * θ₀) = θ t * (1 + c * θ₀ * t) := by
    field_simp
  have hR : (1 / θ t) * (θ t * θ₀) = θ₀ := by
    field_simp
  rw [hL, hR] at h1
  exact (le_div_iff₀ hden).mpr h1

/-- **General Riccati Finite-Parameter Blow-Up Theorem:**
If `c > 0`, `θ 0 = θ₀ < 0`, and `θ' ≤ -c * θ²` on `[0, L]`, then `L < 1 / (c * |θ₀|)`.
Equivalently, no smooth solution can exist on `[0, L]` with `L ≥ 1 / (c * |θ₀|)`. -/
theorem riccati_no_smooth_solution_ge {θ θ' : ℝ → ℝ} {L c θ₀ : ℝ}
    (hc : 0 < c) (hθ₀ : θ₀ < 0) (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -c * (θ t) ^ 2)
    (hL : 1 / (c * |θ₀|) ≤ L) : False := by
  have habs : |θ₀| = -θ₀ := abs_of_neg hθ₀
  have hpos_t : 0 ≤ 1 / (c * |θ₀|) := by positivity
  let tstar : ℝ := 1 / (c * |θ₀|)
  have htstar : tstar ∈ Icc 0 L := ⟨hpos_t, hL⟩
  have hinv := riccati_inv_ge (le_of_lt hc) hθ₀ h0 hderiv hric htstar
  have hθt : θ tstar < 0 := (riccati_neg_on (le_of_lt hc) hθ₀ h0 hderiv hric htstar).2
  have hinv_neg : 1 / θ tstar < 0 := div_neg_of_pos_of_neg zero_lt_one hθt
  have hzero : 1 / θ₀ + c * tstar = 0 := by
    dsimp only [tstar]
    rw [habs]
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hθ₀_ne : θ₀ ≠ 0 := ne_of_lt hθ₀
    field_simp
    ring
  linarith

/-! ### Theorem A: Exact Null Raychaudhuri Riccati Blow-Up Bound (`c = 1/2`) -/

/-- Physical null Raychaudhuri equation with twist-free (`ω = 0`) shear `σ_sq ≥ 0` and
Null Convergence Condition `R_kk ≥ 0` implies the Riccati inequality `θ' ≤ -(1/2) * θ²`. -/
theorem null_raychaudhuri_riccati_of_ncc {θ θ' σ_sq R_kk : ℝ → ℝ} {L : ℝ}
    (heq : ∀ t ∈ Icc 0 L, θ' t = -(1 / 2) * (θ t) ^ 2 - σ_sq t - R_kk t)
    (hσ : ∀ t ∈ Icc 0 L, 0 ≤ σ_sq t)
    (hncc : ∀ t ∈ Icc 0 L, 0 ≤ R_kk t) :
    ∀ t ∈ Icc 0 L, θ' t ≤ -(1 / 2) * (θ t) ^ 2 := by
  intro t ht
  linarith [heq t ht, hσ t ht, hncc t ht]

/-- **Theorem A.1 (Exact Null Raychaudhuri Comparison Bound):**
Under `θ 0 = θ₀ < 0` and `θ'(λ) ≤ -(1/2) * (θ λ)^2` on `[0, L]`:
1. `θ λ < 0` for all `λ ∈ [0, L]`;
2. `θ λ ≤ θ₀ / (1 + (1/2) * θ₀ * λ)` whenever `1 + (1/2) * θ₀ * λ > 0`. -/
theorem null_raychaudhuri_comparison {θ θ' : ℝ → ℝ} {L θ₀ : ℝ}
    (hθ₀ : θ₀ < 0) (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -(1 / 2) * (θ t) ^ 2) :
    (∀ t ∈ Icc 0 L, θ t < 0) ∧
    (∀ t ∈ Icc 0 L, 0 < 1 + (1 / 2) * θ₀ * t → θ t ≤ θ₀ / (1 + (1 / 2) * θ₀ * t)) := by
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨?_, ?_⟩
  · intro t ht
    exact (riccati_neg_on hc hθ₀ h0 hderiv hric ht).2
  · intro t ht hden
    exact riccati_upper_bound hc hθ₀ h0 hderiv hric ht hden

/-- **Theorem A.2 (Exact Null Raychaudhuri Finite-Affine-Length Blow-Up):**
If `θ 0 = θ₀ < 0` and `θ'(λ) ≤ -(1/2) * (θ λ)^2` on `[0, L]`, then no smooth solution
can exist for `L ≥ 2 / |θ₀|` (a focal/conjugate point forms strictly before `2 / |θ₀|`). -/
theorem null_raychaudhuri_blowup {θ θ' : ℝ → ℝ} {L θ₀ : ℝ}
    (hθ₀ : θ₀ < 0) (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -(1 / 2) * (θ t) ^ 2)
    (hL : 2 / |θ₀| ≤ L) : False := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hL' : 1 / ((1 / 2 : ℝ) * |θ₀|) ≤ L := by
    have : 1 / ((1 / 2 : ℝ) * |θ₀|) = 2 / |θ₀| := by ring
    linarith
  exact riccati_no_smooth_solution_ge hc hθ₀ h0 hderiv hric hL'

/-- Corollary for timelike geodesic congruences (`c = 1/3`, Hawking 1966/67):
no smooth solution with `θ 0 = θ₀ < 0` and `θ' ≤ -(1/3) * θ²` exists on `[0, L]`
for `L ≥ 3 / |θ₀|`. -/
theorem timelike_raychaudhuri_blowup {θ θ' : ℝ → ℝ} {L θ₀ : ℝ}
    (hθ₀ : θ₀ < 0) (h0 : θ 0 = θ₀)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ∈ Icc 0 L, θ' t ≤ -(1 / 3) * (θ t) ^ 2)
    (hL : 3 / |θ₀| ≤ L) : False := by
  have hc : (0 : ℝ) < 1 / 3 := by norm_num
  have hL' : 1 / ((1 / 3 : ℝ) * |θ₀|) ≤ L := by
    have : 1 / ((1 / 3 : ℝ) * |θ₀|) = 3 / |θ₀| := by ring
    linarith
  exact riccati_no_smooth_solution_ge hc hθ₀ h0 hderiv hric hL'

/-! ### Theorem B: Unified Classical Raychaudhuri / Quantum Focusing Conjecture (QFC) Interface -/

/-- Unified abstract focusing law on `[0, L]` for a generalized expansion `Θ` with
Riccati focusing coefficient `c ≥ 0`:
- `c = 1/2`: classical null Raychaudhuri (Penrose 1965);
- `c = 1/3`: classical timelike Raychaudhuri (Hawking 1966/67);
- `c = 0`: Wall (2013) / Bousso–Fisher–Leichenauer–Wall (2016) Quantum Focusing Conjecture
  (`Θ' ≤ 0` alone). -/
structure FocusingLaw (L : ℝ) where
  Θ : ℝ → ℝ
  Θ' : ℝ → ℝ
  c : ℝ
  hc : 0 ≤ c
  hderiv : ∀ t ∈ Icc 0 L, HasDerivAt Θ (Θ' t) t
  hfocus : ∀ t ∈ Icc 0 L, Θ' t ≤ -c * (Θ t) ^ 2

/-- Any `FocusingLaw` preserves non-positivity and monotonicity of expansion:
if `Θ 0 < 0` (trapped / quantum-trapped), then `Θ t ≤ Θ 0 < 0` everywhere on `[0, L]`. -/
theorem FocusingLaw.trapped_stays_neg {L : ℝ} (F : FocusingLaw L) (htrap : F.Θ 0 < 0)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    F.Θ t ≤ F.Θ 0 ∧ F.Θ t < 0 :=
  riccati_neg_on F.hc htrap rfl F.hderiv F.hfocus ht

/-- Any `FocusingLaw` with strictly positive Riccati coefficient `c > 0` forces finite-parameter
blow-up strictly before `1 / (c * |Θ 0|)`. -/
theorem FocusingLaw.finite_blowup_of_pos_coeff {L : ℝ} (F : FocusingLaw L)
    (hc_pos : 0 < F.c) (htrap : F.Θ 0 < 0) :
    L < 1 / (F.c * |F.Θ 0|) := by
  by_contra hge
  push Not at hge
  exact riccati_no_smooth_solution_ge hc_pos htrap rfl F.hderiv F.hfocus hge

/-- Instantiation 1: Classical Null Raychaudhuri congruence (`c = 1/2`). -/
noncomputable def classicalNullFocusing {L : ℝ} (θ θ' σ_sq R_kk : ℝ → ℝ)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (heq : ∀ t ∈ Icc 0 L, θ' t = -(1 / 2) * (θ t) ^ 2 - σ_sq t - R_kk t)
    (hσ : ∀ t ∈ Icc 0 L, 0 ≤ σ_sq t)
    (hncc : ∀ t ∈ Icc 0 L, 0 ≤ R_kk t) : FocusingLaw L where
  Θ := θ
  Θ' := θ'
  c := 1 / 2
  hc := by norm_num
  hderiv := hderiv
  hfocus := null_raychaudhuri_riccati_of_ncc heq hσ hncc

/-- Instantiation 2: Classical Timelike Raychaudhuri congruence (`c = 1/3`). -/
noncomputable def classicalTimelikeFocusing {L : ℝ} (θ θ' σ_sq R_uu : ℝ → ℝ)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt θ (θ' t) t)
    (heq : ∀ t ∈ Icc 0 L, θ' t = -(1 / 3) * (θ t) ^ 2 - σ_sq t - R_uu t)
    (hσ : ∀ t ∈ Icc 0 L, 0 ≤ σ_sq t)
    (hsec : ∀ t ∈ Icc 0 L, 0 ≤ R_uu t) : FocusingLaw L where
  Θ := θ
  Θ' := θ'
  c := 1 / 3
  hc := by norm_num
  hderiv := hderiv
  hfocus := fun t ht => by linarith [heq t ht, hσ t ht, hsec t ht]

/-- Instantiation 3: Pure Quantum Focusing Conjecture (`c = 0`, `Θ' ≤ 0`, BFLW 2016). -/
def qfcFocusing {L : ℝ} (Θ Θ' : ℝ → ℝ)
    (hderiv : ∀ t ∈ Icc 0 L, HasDerivAt Θ (Θ' t) t)
    (hqfc : ∀ t ∈ Icc 0 L, Θ' t ≤ 0) : FocusingLaw L where
  Θ := Θ
  Θ' := Θ'
  c := 0
  hc := le_rfl
  hderiv := hderiv
  hfocus := fun t ht => by simpa using hqfc t ht

/-- **Explicit Counterexample Separating Pure QFC (`Θ' ≤ 0`) from Classical Riccati Focusing:**
The constant function `Θ(λ) = -1` satisfies `Θ 0 = -1 < 0` (quantum-trapped) and the pure QFC
inequality `Θ'(λ) = 0 ≤ 0` smoothly on `[0, L]` for **arbitrarily large** `L ≥ 0`, including
`L ≥ 2 / |Θ 0| = 2`. Hence pure QFC monotonicity (`c = 0`) does NOT imply finite-parameter
blow-up without an additional entropy-floor / area-vanishing condition. -/
theorem qfc_pure_monotonicity_no_blowup (L : ℝ) :
    ∃ F : FocusingLaw L, F.c = 0 ∧ F.Θ 0 = -1 ∧ F.Θ 0 < 0 ∧ ∀ t ∈ Icc 0 L, F.Θ t = -1 := by
  refine ⟨qfcFocusing (fun _ => -1) (fun _ => 0)
    (fun t _ => hasDerivAt_const t (-1 : ℝ)) (fun _ _ => le_rfl),
    rfl, rfl, ?_, fun _ _ => rfl⟩
  change (-1 : ℝ) < 0
  norm_num

/-- **Wall (2013) / QFC Generalized-Entropy-Floor Focusing Bound:**
Isolating the exact extra ingredient needed beyond `Θ' ≤ 0` + `Θ 0 < 0`:
if generalized entropy `S_gen` satisfies `S_gen'(λ) ≤ Θ(λ)` along the null sheet (for instance
`dS_gen/dλ = (A / 4Għ) Θ` on a unit-area slice or normalized `S_gen' = Θ`) and admits a global
lower bound `S_min ≤ S_gen(λ)` on `[0, L]`, then a quantum-trapped initial state `Θ 0 < 0`
**does** force a finite affine-parameter bound `L ≤ (S_gen 0 - S_min) / |Θ 0|`. -/
theorem qfc_entropy_floor_affine_bound {L S_min : ℝ} (hL0 : 0 ≤ L)
    (F : FocusingLaw L) (htrap : F.Θ 0 < 0)
    (S_gen S_gen' : ℝ → ℝ)
    (hSderiv : ∀ t ∈ Icc 0 L, HasDerivAt S_gen (S_gen' t) t)
    (hSrate : ∀ t ∈ Icc 0 L, S_gen' t ≤ F.Θ t)
    (hSfloor : ∀ t ∈ Icc 0 L, S_min ≤ S_gen t) :
    L ≤ (S_gen 0 - S_min) / |F.Θ 0| := by
  let g : ℝ → ℝ := fun t => S_gen t - F.Θ 0 * t
  have hgderiv : ∀ t ∈ Icc 0 L, HasDerivAt g (S_gen' t - F.Θ 0) t := by
    intro t ht
    have hlin : HasDerivAt (fun x => F.Θ 0 * x) (F.Θ 0) t := by
      simpa using (hasDerivAt_id t).const_mul (F.Θ 0)
    exact (hSderiv t ht).sub hlin
  have hganti : AntitoneOn g (Icc 0 L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
    · intro t ht
      exact (hgderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hgderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 L := interior_subset ht
      rw [(hgderiv t ht').deriv]
      have hle1 : S_gen' t ≤ F.Θ t := hSrate t ht'
      have hle2 : F.Θ t ≤ F.Θ 0 := (F.trapped_stays_neg htrap ht').1
      linarith
  have h0mem : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL0⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL0, le_rfl⟩
  have hgle : g L ≤ g 0 := hganti h0mem hLmem hL0
  dsimp only [g] at hgle
  rw [mul_zero, sub_zero] at hgle
  have hfloorL : S_min ≤ S_gen L := hSfloor L hLmem
  have habs : |F.Θ 0| = -F.Θ 0 := abs_of_neg htrap
  have habs_pos : 0 < |F.Θ 0| := abs_pos.mpr (ne_of_lt htrap)
  rw [le_div_iff₀ habs_pos, habs]
  linarith

end PenroseLean.Singularities
