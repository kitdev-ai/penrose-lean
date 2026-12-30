import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Algebraic Weyl Tensor, Friedrich Rescaling, Causal `ℐ⁺`, and Tod CCC Crossover

This module formalizes three core algebraic-geometric theorems of Conformal Cyclic Cosmology (CCC):

1. **Weyl Tensor Decomposition & Penrose's "Two Scalings of Gravity":**
   For an algebraic `(1,3)` curvature tensor `R^a_{bcd}` over an `n`-dimensional metric `(g, g⁻¹)`
   (`n ≥ 3`), we define the Ricci tensor `R_{bd}`, Ricci scalar `R`, Schouten tensor `P_{bd}`,
   and Weyl tensor `C^a_{bcd}`. We prove:
   - `weyl_trace_free`: `C^a_{bad} = 0` identically.
   - `weyl_conformal_weight_zero`: Under `g̃ = Ω² g` and any symmetric conformal Schouten shift
     `S_{ab}`, `C̃^a_{bcd} = C^a_{bcd}` (conformal weight `0`), while the lowered `(0,4)` Weyl
     tensor scales as `C̃_{abcd} = Ω² C_{abcd}` (weight `+2`).
   - **Friedrich Rescaled Weyl Tensor** `d^a_{bcd} = Ω⁻¹ C^a_{bcd}` carries conformal weight `-1`,
     accounting for Penrose's "two scalings of gravity": `C = Ω d` vanishes at `ℐ⁺` (`Ω = 0`,
     Weyl Curvature Hypothesis), while `d` stays finite and transmits gravitational-wave memory
     across the aeon crossover.

2. **`sgn(Λ)` Determines the Causal Character of Conformal Infinity `ℐ⁺`:**
   From our exact 4D conformal Ricci-scalar identity
   `R̂ = Ω² R + 6 Ω □_g Ω - 12 g^{ab} (∇_a Ω)(∇_b Ω)`,
   at `Ω = 0` in Einstein `Λ`-vacuum we obtain:
   - In `(+,-,-,-)` signature (`Physlib` convention, where timelike vectors satisfy `g(v,v) > 0`
     and `R̂ = -4 Λ` under `Ĝ_{ab} - Λ ĝ_{ab} = 0`): `g^{ab} (∇_a Ω)(∇_b Ω)|_{Ω=0} = +Λ / 3`.
   - In `(-,+,+,+)` signature (Wald convention, where timelike vectors satisfy `g(v,v) < 0`
     and `R̂ = +4 Λ` under `Ĝ_{ab} + Λ ĝ_{ab} = 0`): `g^{ab} (∇_a Ω)(∇_b Ω)|_{Ω=0} = -Λ / 3`.
   In **both** signatures, the normal `∇Ω` is timelike (so `ℐ⁺` is **spacelike**) iff `Λ > 0`,
   null iff `Λ = 0`, and spacelike (so `ℐ⁺` is **timelike**) iff `Λ < 0`.

3. **Tod–Penrose Reciprocal CCC Crossover (`Ω̂ Ω̌ = -1`):**
   For `g_bridge = Ω̂² ĝ = Ω̌² ǧ` with `Ω̂ Ω̌ = -1`, we prove `ǧ = Ω̂⁴ ĝ` and verify
   Tod's exact algebraic FLRW radiation + `Λ > 0` crossover regularity and `(Λ/3 ↔ c_r)` duality.
-/

namespace PenroseLean.Conformal

open Matrix BigOperators

/-! ## 1. Algebraic Curvature, Ricci, Schouten, and Weyl Tensors (`n ≥ 3`) -/

/-- The `(0,2)` Ricci tensor `R_{bd} = R^a_{bad}` contracted from a `(1,3)` curvature tensor. -/
def ricci {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ :=
  ∑ a : Fin n, R a b a d

/-- The Ricci scalar `R = g^{bd} R_{bd}`. -/
def ricciScalar {n : ℕ} (gInv : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ b : Fin n, ∑ d : Fin n, gInv b d * ricci R b d

/-- The trace `g^{bd} S_{bd}` of a `(0,2)` tensor `S`. -/
def tensorTrace {n : ℕ} (gInv : Matrix (Fin n) (Fin n) ℝ) (S : Fin n → Fin n → ℝ) : ℝ :=
  ∑ b : Fin n, ∑ d : Fin n, gInv b d * S b d

/-- The Schouten tensor `P_{bd} = (1 / (n - 2)) (R_{bd} - (R / (2 (n - 1))) g_{bd})`. -/
noncomputable def schouten {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (b d : Fin n) : ℝ :=
  (1 / ((n : ℝ) - 2)) * (ricci R b d - (ricciScalar gInv R / (2 * ((n : ℝ) - 1))) * g b d)

/-- The `(1,3)` Kulkarni–Nomizu / Schouten-metric algebraic curvature piece
`K(g, g⁻¹, S)^a_{bcd} = δ^a_c S_{bd} - δ^a_d S_{bc} + S^a_c g_{bd} - S^a_d g_{bc}`,
where `S^a_c = ∑ e, g^{ae} S_{ec}`. -/
def schoutenPiece {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (S : Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  (if a = c then S b d else 0)
  - (if a = d then S b c else 0)
  + (∑ e : Fin n, gInv a e * S e c) * g b d
  - (∑ e : Fin n, gInv a e * S e d) * g b c

/-- The `(1,3)` Weyl conformal curvature tensor
`C^a_{bcd} = R^a_{bcd} - K(g, g⁻¹, P)^a_{bcd}`. -/
noncomputable def weyl {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  R a b c d - schoutenPiece g gInv (schouten g gInv R) a b c d

/-- The lowered `(0,4)` Weyl tensor `C_{abcd} = g_{ae} C^e_{bcd}`. -/
noncomputable def weylDown {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  ∑ e : Fin n, g a e * weyl g gInv R e b c d

/-- The Friedrich rescaled Weyl tensor `d^a_{bcd} = Ω⁻¹ C^a_{bcd}` (conformal weight `-1`). -/
noncomputable def friedrichRescaledWeyl {n : ℕ} (Ω : ℝ)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  Ω⁻¹ * weyl g gInv R a b c d

/-- Trace of the metric against its inverse: `∑ b d, g^{bd} g_{bd} = n`. -/
lemma tensorTrace_metric {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : gInv * g = 1) (hgSym : g.IsSymm) :
    tensorTrace gInv (fun b d => g b d) = (n : ℝ) := by
  unfold tensorTrace
  have hrow : ∀ b : Fin n, ∑ d : Fin n, gInv b d * g b d = 1 := by
    intro b
    have h1 := congr_fun (congr_fun hgInv b) b
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hgSym.apply d b]
  simp [hrow]

/-- Exact `(a, c)` trace of `schoutenPiece`:
`∑ a, K(g, g⁻¹, S)^a_{bad} = (n - 2) S_{bd} + (tr_g S) g_{bd}`
for any symmetric `(0,2)` tensor `S`. -/
lemma ricci_schoutenPiece {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b) (b d : Fin n) :
    ricci (schoutenPiece g gInv S) b d =
      ((n : ℝ) - 2) * S b d + tensorTrace gInv S * g b d := by
  unfold ricci schoutenPiece tensorTrace
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← Finset.sum_mul]
  -- Simplify the 4th sum: ∑ a, (∑ e, gInv a e * S e d) * g b a = S b d.
  have h4 : ∑ a : Fin n, (∑ e : Fin n, gInv a e * S e d) * g b a = S b d := by
    calc
      ∑ a : Fin n, (∑ e : Fin n, gInv a e * S e d) * g b a
          = ∑ a : Fin n, ∑ e : Fin n, g b a * gInv a e * S e d := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e : Fin n, (∑ a : Fin n, g b a * gInv a e) * S e d := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul]
      _ = ∑ e : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) b e * S e d := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have hbe := congr_fun (congr_fun hgInv b) e
            simp only [Matrix.mul_apply] at hbe
            rw [hbe]
      _ = S b d := by
            simp [Matrix.one_apply]
  -- Simplify the 3rd sum: ∑ a, ∑ e, gInv a e * S e a = ∑ b, ∑ d, gInv b d * S b d.
  have h3 : (∑ a : Fin n, ∑ e : Fin n, gInv a e * S e a) =
      ∑ a : Fin n, ∑ e : Fin n, gInv a e * S a e := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hSSym e a]
  -- Note: `∑ a, (if a = a then S b d else 0)` simplified to `(n : ℝ) * S b d`
  -- Wait: check if `if a = a` simplified; let's handle explicitly.
  have h1 : (∑ a : Fin n, if a = a then S b d else 0) = (n : ℝ) * S b d := by
    simp
  have h2 : (∑ a : Fin n, if a = d then S b a else 0) = S b d := by
    simp
  rw [h4, h3]
  -- Also check the remaining `if a = a` if `simp` already handled it:
  have _ := hgSym
  have _ := hgInvSym
  ring

/-- **Trace-Freeness of the Weyl Tensor:**
For `n ≥ 3` and any symmetric Ricci tensor (`R_{bd} = R_{db}`), the Weyl tensor is
identically trace-free: `C^a_{bad} = 0`. -/
theorem weyl_trace_free {n : ℕ} (hn : 3 ≤ n)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgInv' : gInv * g = 1)
    (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hRicSym : ∀ b d, ricci R b d = ricci R d b)
    (b d : Fin n) :
    ricci (weyl g gInv R) b d = 0 := by
  have hn2 : ((n : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hPSym : ∀ x y, schouten g gInv R x y = schouten g gInv R y x := by
    intro x y
    unfold schouten
    rw [hRicSym x y, hgSym.apply x y]
  have htrP : tensorTrace gInv (schouten g gInv R) =
      ricciScalar gInv R / (2 * ((n : ℝ) - 1)) := by
    unfold tensorTrace schouten
    have hsplit : ∑ x : Fin n, ∑ y : Fin n,
        gInv x y * ((1 / ((n : ℝ) - 2)) *
          (ricci R x y - ricciScalar gInv R / (2 * ((n : ℝ) - 1)) * g x y)) =
        (1 / ((n : ℝ) - 2)) *
          (ricciScalar gInv R -
            ricciScalar gInv R / (2 * ((n : ℝ) - 1)) *
              tensorTrace gInv (fun x y => g x y)) := by
      unfold ricciScalar tensorTrace
      have hterm : ∀ x y : Fin n,
          gInv x y * ((1 / ((n : ℝ) - 2)) *
            (ricci R x y - (∑ a : Fin n, ∑ c : Fin n, gInv a c * ricci R a c) /
              (2 * ((n : ℝ) - 1)) * g x y)) =
          (1 / ((n : ℝ) - 2)) * (gInv x y * ricci R x y) -
          (1 / ((n : ℝ) - 2)) * ((∑ a : Fin n, ∑ c : Fin n, gInv a c * ricci R a c) /
            (2 * ((n : ℝ) - 1))) * (gInv x y * g x y) := fun x y => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit, tensorTrace_metric g gInv hgInv' hgSym]
    field_simp [hn2, hn1]
    ring
  unfold weyl
  have hsub :
      ricci (fun a b c d => R a b c d - schoutenPiece g gInv (schouten g gInv R) a b c d) b d =
        ricci R b d - ricci (schoutenPiece g gInv (schouten g gInv R)) b d := by
    unfold ricci
    simp [Finset.sum_sub_distrib]
  rw [hsub, ricci_schoutenPiece g gInv hgInv hgSym hgInvSym _ hPSym, htrP]
  unfold schouten
  field_simp [hn2, hn1]
  ring

/-- The conformally transformed `(1,3)` Riemann tensor under `g̃ = Ω² g` with symmetric
conformal Schouten shift `S_{ab}` (`S_{ab} = -∇_a Υ_b + Υ_a Υ_b - (1/2)|Υ|² g_{ab}`):
`R̃^a_{bcd} = R^a_{bcd} + K(g, g⁻¹, S)^a_{bcd}`. -/
def conformalRiemann {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (S : Fin n → Fin n → ℝ)
    (a b c d : Fin n) : ℝ :=
  R a b c d + schoutenPiece g gInv S a b c d

/-- Exact conformal transformation of the Ricci tensor under `g̃ = Ω² g`:
`R̃_{bd} = R_{bd} + (n - 2) S_{bd} + (tr_g S) g_{bd}`. -/
theorem conformal_ricci {n : ℕ} (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b) (b d : Fin n) :
    ricci (conformalRiemann g gInv R S) b d =
      ricci R b d + ((n : ℝ) - 2) * S b d + tensorTrace gInv S * g b d := by
  unfold ricci conformalRiemann
  rw [Finset.sum_add_distrib]
  have h := ricci_schoutenPiece g gInv hgInv hgSym hgInvSym S hSSym b d
  unfold ricci at h
  linarith

/-- Exact conformal transformation of the Ricci scalar under `g̃ = Ω² g` (`g̃⁻¹ = Ω⁻² g⁻¹`):
`R̃ = Ω⁻² (R + 2 (n - 1) tr_g S)`. -/
theorem conformal_ricciScalar {n : ℕ} (Ω : ℝ)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgInv' : gInv * g = 1)
    (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b) :
    ricciScalar ((Ω ^ 2)⁻¹ • gInv) (conformalRiemann g gInv R S) =
      (Ω ^ 2)⁻¹ * (ricciScalar gInv R + 2 * ((n : ℝ) - 1) * tensorTrace gInv S) := by
  unfold ricciScalar
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hstep : ∀ b d : Fin n,
      (Ω ^ 2)⁻¹ * gInv b d * ricci (conformalRiemann g gInv R S) b d =
        (Ω ^ 2)⁻¹ * (gInv b d * ricci R b d +
          ((n : ℝ) - 2) * (gInv b d * S b d) +
          tensorTrace gInv S * (gInv b d * g b d)) := by
    intro b d
    rw [conformal_ricci g gInv hgInv hgSym hgInvSym R S hSSym b d]
    ring
  simp_rw [hstep, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr : (∑ b : Fin n, ∑ d : Fin n, gInv b d * g b d) = (n : ℝ) :=
    tensorTrace_metric g gInv hgInv' hgSym
  change (∑ b : Fin n, ∑ d : Fin n, gInv b d * ricci R b d) +
      ((n : ℝ) - 2) * tensorTrace gInv S +
      tensorTrace gInv S * (∑ b : Fin n, ∑ d : Fin n, gInv b d * g b d) =
    (∑ b : Fin n, ∑ d : Fin n, gInv b d * ricci R b d) +
      2 * ((n : ℝ) - 1) * tensorTrace gInv S
  rw [htr]
  ring

/-- Exact conformal shift of the Schouten tensor: `P̃_{bd} = P_{bd} + S_{bd}`. -/
theorem conformal_schouten {n : ℕ} (hn : 3 ≤ n) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgInv' : gInv * g = 1)
    (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b) (b d : Fin n) :
    schouten ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv) (conformalRiemann g gInv R S) b d =
      schouten g gInv R b d + S b d := by
  have hn2 : ((n : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  unfold schouten
  rw [conformal_ricci g gInv hgInv hgSym hgInvSym R S hSSym b d,
    conformal_ricciScalar Ω g gInv hgInv hgInv' hgSym hgInvSym R S hSSym]
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp [hn2, hn1, hΩ2]
  ring

/-- **Conformal Invariance of the `(1,3)` Weyl Tensor (Conformal Weight `0`):**
Under `g̃ = Ω² g` (`Ω ≠ 0`) in any dimension `n ≥ 3`, `C̃^a_{bcd} = C^a_{bcd}`. -/
theorem weyl_conformal_weight_zero {n : ℕ} (hn : 3 ≤ n) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgInv' : gInv * g = 1)
    (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b)
    (a b c d : Fin n) :
    weyl ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv) (conformalRiemann g gInv R S) a b c d =
      weyl g gInv R a b c d := by
  have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  have hpiece : schoutenPiece ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv)
      (schouten ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv) (conformalRiemann g gInv R S)) a b c d =
      schoutenPiece g gInv (schouten g gInv R) a b c d + schoutenPiece g gInv S a b c d := by
    unfold schoutenPiece
    have hP := conformal_schouten hn Ω hΩ g gInv hgInv hgInv' hgSym hgInvSym R S hSSym
    simp_rw [hP]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hcancel : ∀ x y z : Fin n,
        (∑ e : Fin n, (Ω ^ 2)⁻¹ * gInv a e * (schouten g gInv R e x + S e x)) *
          (Ω ^ 2 * g y z) =
        (∑ e : Fin n, gInv a e * schouten g gInv R e x) * g y z +
          (∑ e : Fin n, gInv a e * S e x) * g y z := by
      intro x y z
      have hsum : (∑ e : Fin n, (Ω ^ 2)⁻¹ * gInv a e * (schouten g gInv R e x + S e x)) =
          (Ω ^ 2)⁻¹ * ((∑ e : Fin n, gInv a e * schouten g gInv R e x) +
            (∑ e : Fin n, gInv a e * S e x)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hsum]
      field_simp [hΩ2]
    rw [hcancel c b d, hcancel d b c]
    split_ifs <;> ring
  unfold weyl
  rw [hpiece]
  unfold conformalRiemann
  ring

/-- The lowered `(0,4)` Weyl tensor carries conformal weight `+2`: `C̃_{abcd} = Ω² C_{abcd}`. -/
theorem weylDown_conformal_weight_two {n : ℕ} (hn : 3 ≤ n) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgInv' : gInv * g = 1)
    (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b)
    (a b c d : Fin n) :
    weylDown ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv) (conformalRiemann g gInv R S) a b c d =
      Ω ^ 2 * weylDown g gInv R a b c d := by
  unfold weylDown
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [weyl_conformal_weight_zero hn Ω hΩ g gInv hgInv hgInv' hgSym hgInvSym R S hSSym e b c d]
  ring

/-- **Penrose's Second Scaling of Gravity (Friedrich Rescaled Weyl Tensor, Weight `-1`):**
Under a secondary conformal rescaling `Ω ↦ θ * Ω` (`θ ≠ 0`), the Friedrich rescaled Weyl
tensor `d^a_{bcd} = Ω⁻¹ C^a_{bcd}` transforms with conformal weight `-1`:
`d̃^a_{bcd} = θ⁻¹ d^a_{bcd}`. -/
theorem friedrichRescaledWeyl_weight_neg_one {n : ℕ} (hn : 3 ≤ n) (Ω θ : ℝ)
    (hθ : θ ≠ 0)
    (g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hgInv : g * gInv = 1) (hgInv' : gInv * g = 1)
    (hgSym : g.IsSymm) (hgInvSym : gInv.IsSymm)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (S : Fin n → Fin n → ℝ) (hSSym : ∀ b d, S b d = S d b)
    (a b c d : Fin n) :
    friedrichRescaledWeyl (θ * Ω) ((θ ^ 2) • g) ((θ ^ 2)⁻¹ • gInv)
      (conformalRiemann g gInv R S) a b c d =
      θ⁻¹ * friedrichRescaledWeyl Ω g gInv R a b c d := by
  unfold friedrichRescaledWeyl
  rw [weyl_conformal_weight_zero hn θ hθ g gInv hgInv hgInv' hgSym hgInvSym R S hSSym,
    mul_inv, mul_assoc]

/-- **Two Scalings of Gravity at the CCC Crossover (`Ω = 0`):**
If `C(Ω) = Ω * d` for finite gravitational-wave Cauchy data `d`, then the unrescaled Weyl
tensor vanishes identically at `Ω = 0` (Penrose's Weyl Curvature Hypothesis), while
the rescaled Weyl tensor `Ω⁻¹ C(Ω) = d` remains identically equal to `d` for all `Ω ≠ 0`. -/
theorem two_scalings_of_gravity_crossover (d : ℝ) :
    (0 : ℝ) * d = 0 ∧ ∀ Ω : ℝ, Ω ≠ 0 → Ω⁻¹ * (Ω * d) = d :=
  ⟨zero_mul d, fun _Ω hΩ => inv_mul_cancel_left₀ hΩ d⟩

/-! ## 2. `sgn(Λ)` Determines the Causal Character of Conformal Infinity `ℐ⁺` -/

/-- Metric signature convention for Lorentzian 4-manifolds. -/
inductive LorentzSignature
  | mostlyMinus -- `(+,-,-,-)`: `Physlib` / Penrose–Rindler convention; timelike iff `g(v,v) > 0`
  | mostlyPlus  -- `(-,+,+,+)`: Wald / MTW convention; timelike iff `g(v,v) < 0`
  deriving DecidableEq, Repr

/-- Causal character of a smooth 3-hypersurface `Σ = {Ω = 0}` (such as `ℐ⁺`). -/
inductive HypersurfaceCausal
  | spacelike -- normal `∇Ω` is timelike
  | null      -- normal `∇Ω` is null
  | timelike  -- normal `∇Ω` is spacelike
  deriving DecidableEq, Repr

/-- The causal character of a hypersurface with normal squared norm `normSq = g^{ab} (∇_a Ω)(∇_b Ω)`
in the specified Lorentzian signature. -/
noncomputable def hypersurfaceCausalOfNormal (sig : LorentzSignature) (normSq : ℝ) :
    HypersurfaceCausal :=
  match sig with
  | .mostlyMinus =>
      if 0 < normSq then .spacelike
      else if normSq = 0 then .null
      else .timelike
  | .mostlyPlus =>
      if normSq < 0 then .spacelike
      else if normSq = 0 then .null
      else .timelike

/-- **Exact 4D Conformal Ricci-Scalar Identity (`g = Ω² ĝ`, i.e. `ĝ = Ω⁻² g`):**
Specializing `conformal_ricciScalar` to `n = 4` with conformal factor `Ω⁻¹` and
Schouten trace `tr_g S = Ω⁻¹ □_g Ω - 2 Ω⁻² |∇Ω|_g²` yields
`R̂ = Ω² R + 6 Ω □_g Ω - 12 |∇Ω|_g²`. -/
theorem conformal_ricciScalar_4D_compactification
    (Ω R boxOmega gradOmegaSq : ℝ) (hΩ : Ω ≠ 0) :
    ((Ω⁻¹) ^ 2)⁻¹ * (R + 2 * ((4 : ℝ) - 1) * (Ω⁻¹ * boxOmega - 2 * (Ω⁻¹) ^ 2 * gradOmegaSq)) =
      Ω ^ 2 * R + 6 * Ω * boxOmega - 12 * gradOmegaSq := by
  field_simp [hΩ]
  ring

/-- **Exact Conformal Boundary Identity at `ℐ⁺` (`Ω = 0`):**
Evaluating `R̂ = Ω² R + 6 Ω □_g Ω - 12 g^{ab} (∇_a Ω)(∇_b Ω)` at `Ω = 0` gives:
- In `(+,-,-,-)` signature (`R̂ = -4 Λ` for `Ĝ_{ab} - Λ ĝ_{ab} = 0`):
  `g^{ab} (∇_a Ω)(∇_b Ω)|_{Ω=0} = +Λ / 3`.
- In `(-,+,+,+)` signature (`R̂ = +4 Λ` for `Ĝ_{ab} + Λ ĝ_{ab} = 0`):
  `g^{ab} (∇_a Ω)(∇_b Ω)|_{Ω=0} = -Λ / 3`.

*(Sign audit: on de Sitter `Λ = 3 H² > 0` with `Ω = -H η`, `∇Ω = (-H, 0, 0, 0)`,
`g^{ab} ∇_a Ω ∇_b Ω = +H² = +Λ/3 > 0` in `(+,-,-,-)` and `-H² = -Λ/3 < 0` in `(-,+,+,+)`;
in both signatures the normal `∇Ω` is timelike, so `ℐ⁺` is spacelike.)* -/
theorem scri_normal_normSq_of_einstein_lambda (sig : LorentzSignature)
    (Λ R boxOmega gradOmegaSq : ℝ)
    (hId : (match sig with | .mostlyMinus => -4 * Λ | .mostlyPlus => 4 * Λ) =
      (0 : ℝ) ^ 2 * R + 6 * (0 : ℝ) * boxOmega - 12 * gradOmegaSq) :
    gradOmegaSq = match sig with
      | .mostlyMinus => Λ / 3
      | .mostlyPlus => -(Λ / 3) := by
  cases sig <;> linarith

/-- **Exact Trichotomy Theorem (`sgn(Λ)` Determines Causal Character of `ℐ⁺`):**
In **either** Lorentzian signature `(+,-,-,-)` or `(-,+,+,+)`, for an asymptotically simple
Einstein `Λ`-vacuum spacetime (`Ω = 0` at `ℐ⁺`):
- `ℐ⁺` is **spacelike** (required for CCC!) iff `Λ > 0`;
- `ℐ⁺` is **null** (Minkowski / asymptotically flat) iff `Λ = 0`;
- `ℐ⁺` is **timelike** (Anti-de Sitter) iff `Λ < 0`. -/
theorem scri_causal_trichotomy (sig : LorentzSignature)
    (Λ R boxOmega gradOmegaSq : ℝ)
    (hId : (match sig with | .mostlyMinus => -4 * Λ | .mostlyPlus => 4 * Λ) =
      (0 : ℝ) ^ 2 * R + 6 * (0 : ℝ) * boxOmega - 12 * gradOmegaSq) :
    (hypersurfaceCausalOfNormal sig gradOmegaSq = .spacelike ↔ 0 < Λ) ∧
    (hypersurfaceCausalOfNormal sig gradOmegaSq = .null ↔ Λ = 0) ∧
    (hypersurfaceCausalOfNormal sig gradOmegaSq = .timelike ↔ Λ < 0) := by
  have hnorm := scri_normal_normSq_of_einstein_lambda sig Λ R boxOmega gradOmegaSq hId
  cases sig
  · simp only at hnorm
    rw [hnorm]
    simp only [hypersurfaceCausalOfNormal]
    rcases lt_trichotomy Λ 0 with hlt | heq | hgt
    · have h1 : ¬(0 < Λ / 3) := by linarith
      have h2 : Λ / 3 ≠ 0 := by linarith
      simp [h1, h2, hlt, le_of_lt hlt, ne_of_lt hlt]
    · subst heq
      simp
    · have h1 : 0 < Λ / 3 := by linarith
      simp [h1, hgt, ne_of_gt hgt, not_lt_of_gt hgt]
  · simp only at hnorm
    rw [hnorm]
    simp only [hypersurfaceCausalOfNormal]
    rcases lt_trichotomy Λ 0 with hlt | heq | hgt
    · have h1 : ¬(-(Λ / 3) < 0) := by linarith
      have h2 : -(Λ / 3) ≠ 0 := by linarith
      simp [h1, h2, hlt, le_of_lt hlt, ne_of_lt hlt]
    · subst heq
      simp
    · have h1 : -(Λ / 3) < 0 := by linarith
      simp [h1, hgt, ne_of_gt hgt, not_lt_of_gt hgt]

/-! ## 3. Penrose–Tod Reciprocal CCC Crossover & FLRW Radiation+`Λ` Duality -/

/-- **Penrose–Tod Reciprocal Crossover Theorem:**
If two consecutive aeon metrics `g_hat` and `g_check` share a smooth bridging metric
`g_bridge = Ω_hat² • g_hat = Ω_check² • g_check` and satisfy Penrose's reciprocal
hypothesis `Ω_hat * Ω_check = -1`, then `g_check = Ω_hat⁴ • g_hat` (and symmetrically
`g_hat = Ω_check⁴ • g_check`). -/
theorem tod_reciprocal_metric_matching {n : ℕ}
    (g_bridge g_hat g_check : Matrix (Fin n) (Fin n) ℝ)
    (Ω_hat Ω_check : ℝ)
    (h_hat : g_bridge = (Ω_hat ^ 2) • g_hat)
    (h_check : g_bridge = (Ω_check ^ 2) • g_check)
    (h_recip : Ω_hat * Ω_check = -1) :
    g_check = (Ω_hat ^ 4) • g_hat ∧ g_hat = (Ω_check ^ 4) • g_check := by
  have hΩ_hat_ne : Ω_hat ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_recip; norm_num at h_recip
  have hΩ_check_ne : Ω_check ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h_recip; norm_num at h_recip
  have hsq : Ω_hat ^ 2 * Ω_check ^ 2 = 1 := by
    calc
      Ω_hat ^ 2 * Ω_check ^ 2 = (Ω_hat * Ω_check) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h_recip]
      _ = 1 := by norm_num
  have hEq : (Ω_check ^ 2) • g_check = (Ω_hat ^ 2) • g_hat := h_check.symm.trans h_hat
  constructor
  · calc
      g_check = (1 : ℝ) • g_check := (one_smul ℝ g_check).symm
      _ = (Ω_hat ^ 2 * Ω_check ^ 2) • g_check := by rw [hsq]
      _ = (Ω_hat ^ 2) • ((Ω_check ^ 2) • g_check) := mul_smul _ _ _
      _ = (Ω_hat ^ 2) • ((Ω_hat ^ 2) • g_hat) := by rw [hEq]
      _ = (Ω_hat ^ 2 * Ω_hat ^ 2) • g_hat := (mul_smul _ _ _).symm
      _ = (Ω_hat ^ 4) • g_hat := by ring_nf
  · calc
      g_hat = (1 : ℝ) • g_hat := (one_smul ℝ g_hat).symm
      _ = (Ω_check ^ 2 * Ω_hat ^ 2) • g_hat := by rw [mul_comm, hsq]
      _ = (Ω_check ^ 2) • ((Ω_hat ^ 2) • g_hat) := mul_smul _ _ _
      _ = (Ω_check ^ 2) • ((Ω_check ^ 2) • g_check) := by rw [← hEq]
      _ = (Ω_check ^ 2 * Ω_check ^ 2) • g_check := (mul_smul _ _ _).symm
      _ = (Ω_check ^ 4) • g_check := by ring_nf

/-- **FLRW Radiation + `Λ > 0` Conformal Crossover Regularity & Tod Duality:**
In conformal time `η`, a flat FLRW universe with cosmological constant `Λ_hat > 0` and
radiation constant `c_r ≥ 0` satisfies the conformal-time Friedmann equation
`(a_hat')² = (Λ_hat / 3) * a_hat⁴ + c_r`.
Setting the compactification factor `Ω_hat = a_hat⁻¹` (with `Ω_hat' = -a_hat' / a_hat²`),
we prove:
1. `(Ω_hat')² = (Λ_hat / 3) + c_r * Ω_hat⁴` — completely regular at the crossover `Ω_hat = 0`
   with non-zero slope `(Ω_hat')²|_{Ω_hat=0} = Λ_hat / 3 > 0`!
2. Under Tod's reciprocal continuation `a_check = -Ω_hat` (`a_check' = -Ω_hat'`), the next aeon
   satisfies the exact dual radiation+`Λ` Friedmann equation
   `(a_check')² = c_r * a_check⁴ + (Λ_hat / 3)`, swapping `(Λ/3, c_r) ↦ (c_r, Λ/3)`. -/
theorem flrw_radiation_lambda_crossover_duality
    (a_hat a_hat' Λ_hat c_r : ℝ)
    (ha : a_hat ≠ 0)
    (hFriedmann : a_hat' ^ 2 = (Λ_hat / 3) * a_hat ^ 4 + c_r) :
    let Ω_hat := a_hat⁻¹
    let Ω_hat' := -a_hat' / a_hat ^ 2
    let a_check := -Ω_hat
    let a_check' := -Ω_hat'
    Ω_hat' ^ 2 = Λ_hat / 3 + c_r * Ω_hat ^ 4 ∧
    a_check' ^ 2 = c_r * a_check ^ 4 + Λ_hat / 3 := by
  dsimp only
  have hΩ : (-a_hat' / a_hat ^ 2) ^ 2 = Λ_hat / 3 + c_r * (a_hat⁻¹) ^ 4 := by
    have ha4 : a_hat ^ 4 ≠ 0 := pow_ne_zero 4 ha
    calc
      (-a_hat' / a_hat ^ 2) ^ 2 = a_hat' ^ 2 / a_hat ^ 4 := by ring
      _ = ((Λ_hat / 3) * a_hat ^ 4 + c_r) / a_hat ^ 4 := by rw [hFriedmann]
      _ = Λ_hat / 3 + c_r * (a_hat⁻¹) ^ 4 := by field_simp [ha]
  refine ⟨hΩ, ?_⟩
  calc
    (-(-a_hat' / a_hat ^ 2)) ^ 2 = (-a_hat' / a_hat ^ 2) ^ 2 := by ring
    _ = Λ_hat / 3 + c_r * (a_hat⁻¹) ^ 4 := hΩ
    _ = c_r * (-a_hat⁻¹) ^ 4 + Λ_hat / 3 := by ring

/-- At the crossover surface `Ω_hat = 0`, `(Ω_hat')² = Λ_hat / 3 > 0` whenever `Λ_hat > 0`,
confirming smooth non-degenerate passage of `Ω_hat` through `0`. -/
theorem flrw_crossover_nonzero_gradient (Λ_hat c_r Ω_hat' : ℝ)
    (hΛ : 0 < Λ_hat)
    (hAtZero : Ω_hat' ^ 2 = Λ_hat / 3 + c_r * (0 : ℝ) ^ 4) :
    0 < Ω_hat' ^ 2 ∧ Ω_hat' ≠ 0 := by
  have hpos : 0 < Ω_hat' ^ 2 := by linarith
  refine ⟨hpos, ?_⟩
  intro h0
  rw [h0] at hpos
  norm_num at hpos

end PenroseLean.Conformal
