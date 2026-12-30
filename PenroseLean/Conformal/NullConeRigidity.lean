import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic
import Physlib.Relativity.MinkowskiMatrix

/-!
# Null Cone Conformal Rigidity (9/10 Metric Theorem) and 4D Maxwell Rigidity

This module formalizes two foundational pillars of Penrose's conformal spacetime geometry:

1. **Null Cone Determines 9/10 of the Metric:**
   In 4D Lorentzian signature `(+,-,-,-)` (matching `Physlib.Relativity.MinkowskiMatrix`),
   a symmetric bilinear form `g` on `ℝ⁴` has `4 * 5 / 2 = 10` independent components.
   If `g` shares the exact same null cone as the Minkowski form `η`
   (`∀ v, g v v = 0 ↔ η v v = 0`) and agrees in sign on the timelike basis vector `e₀`,
   then `g = λ • η` for a **unique** strictly positive conformal factor `λ > 0`.
   Thus the null cone fixes 9 out of 10 components (canonically captured by the
   scale-invariant unimodular density `|det g|^{-1/4} g`), leaving only the overall scale.

2. **Dimension-4 Conformal Rigidity of the Maxwell Action:**
   Under a conformal rescaling `g̃ = Ω² g` (`Ω > 0`) in spacetime dimension `n : ℕ`,
   the Maxwell Lagrangian density `F_{ab} F_{cd} g^{ac} g^{bd} √|det g|` scales by the
   exact factor `Ω^(n - 4)`. Hence conformal invariance holds **if and only if `n = 4`**.
-/

namespace PenroseLean.Conformal

open Matrix BigOperators

/-! ## 1. Minkowski Bilinear Form and Bridge to `Physlib` -/

/-- The 4D Minkowski bilinear form in `(+,-,-,-)` signature on `Fin 4 → ℝ`,
matching `Physlib.Relativity.MinkowskiMatrix`. -/
def minkowskiForm (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- The 4×4 Minkowski metric matrix `diag(1, -1, -1, -1)` on `Fin 4`. -/
def minkowskiMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Equivalence between `Fin 4` and `Fin 1 ⊕ Fin 3` used to bridge to
`Physlib`'s `minkowskiMatrix`. -/
def fin4EquivSum : Fin 4 ≃ Fin 1 ⊕ Fin 3 where
  toFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inr 1
    | 3 => Sum.inr 2
  invFun
    | Sum.inl _ => 0
    | Sum.inr 0 => 1
    | Sum.inr 1 => 2
    | Sum.inr 2 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    rcases x with i | j
    · fin_cases i; rfl
    · fin_cases j <;> rfl

/-- `minkowskiForm` agrees identically with `Physlib`'s `minkowskiMatrix` in `3 + 1` dimensions. -/
theorem minkowskiForm_eq_physlib (u v : Fin 4 → ℝ) :
    minkowskiForm u v =
      (u ∘ fin4EquivSum.symm) ⬝ᵥ
        ((@minkowskiMatrix 3) *ᵥ (v ∘ fin4EquivSum.symm)) := by
  simp only [minkowskiForm, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    Fin.sum_univ_three, Function.comp_apply, fin4EquivSum, Equiv.coe_fn_symm_mk]
  simp
  ring

/-- `minkowskiForm` expressed via `minkowskiMat`. -/
theorem minkowskiForm_eq_mat (u v : Fin 4 → ℝ) :
    minkowskiForm u v = u ⬝ᵥ (minkowskiMat *ᵥ v) := by
  simp [minkowskiForm, minkowskiMat, dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- `minkowskiForm` is symmetric. -/
theorem minkowskiForm_symm (u v : Fin 4 → ℝ) : minkowskiForm u v = minkowskiForm v u := by
  simp only [minkowskiForm]
  ring

/-- `minkowskiForm` evaluated on standard basis vectors `Pi.single i 1`. -/
lemma minkowskiForm_basis (i j : Fin 4) :
    minkowskiForm (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = minkowskiMat i j := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiForm, minkowskiMat]

/-- The timelike unit vector `e₀ = (1, 0, 0, 0)`. -/
abbrev e0 : Fin 4 → ℝ := Pi.single 0 1

lemma minkowskiForm_e0_e0 : minkowskiForm e0 e0 = 1 := by
  simp [minkowskiForm, e0]

/-! ## 2. Null Cone Rigidity Theorem (Penrose's 9/10 Metric Theorem) -/

/-- The standard basis vector `e_i` in `Fin 4 → ℝ`. -/
private abbrev stdBasis (i : Fin 4) : Fin 4 → ℝ := Pi.single i (1 : ℝ)

private lemma vec_eq_sum_stdBasis (v : Fin 4 → ℝ) :
    v = ∑ i : Fin 4, v i • stdBasis i := by
  ext j
  simp [stdBasis, Finset.sum_apply, Pi.single_apply]

/-- Helper: expanding a bilinear form `g` in the standard basis of `Fin 4 → ℝ`. -/
private lemma bilin_eq_sum (g : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) (u v : Fin 4 → ℝ) :
    g u v = ∑ i : Fin 4, ∑ j : Fin 4, u i * v j * g (stdBasis i) (stdBasis j) := by
  conv_lhs => rw [vec_eq_sum_stdBasis u, vec_eq_sum_stdBasis v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Helper: expanding `minkowskiForm` in the standard basis of `Fin 4 → ℝ`. -/
private lemma minkowskiForm_eq_sum (u v : Fin 4 → ℝ) :
    minkowskiForm u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        u i * v j * minkowskiForm (stdBasis i) (stdBasis j) := by
  simp [minkowskiForm, stdBasis, Fin.sum_univ_four]
  ring

/-- **Null Cone Rigidity Theorem (Penrose's 9/10 Metric Theorem):**
Let `g` be a symmetric bilinear form on `ℝ⁴` with the exact same null cone as the Minkowski
metric `η` (`∀ v, g v v = 0 ↔ η v v = 0`) and agreeing in sign on `e₀` (`g e₀ e₀ > 0`).
Then there exists a **unique** strictly positive conformal factor `λ > 0` such that
`g u v = λ * η u v` for all `u, v ∈ ℝ⁴`. -/
theorem nullCone_determines_metric_up_to_conformal_factor
    (g : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hsym : g.IsSymm)
    (hnull : ∀ v : Fin 4 → ℝ, g v v = 0 ↔ minkowskiForm v v = 0)
    (htime : 0 < g e0 e0) :
    ∃! c : ℝ, 0 < c ∧ ∀ u v : Fin 4 → ℝ, g u v = c * minkowskiForm u v := by
  set c : ℝ := g e0 e0
  have hsym' : ∀ u v, g u v = g v u := fun u v => hsym.eq u v
  -- Step 1: For each spatial basis vector e_i (i ∈ {1, 2, 3}),
  -- e₀ ± e_i are null, giving g(e_i, e_i) = -c and g(e₀, e_i) = 0.
  have h_spatial : ∀ i : Fin 4, i ≠ 0 →
      g (stdBasis i) (stdBasis i) = -c ∧ g e0 (stdBasis i) = 0 := by
    intro i hi
    have hplus_η : minkowskiForm (e0 + stdBasis i) (e0 + stdBasis i) = 0 := by
      fin_cases i
      · exact absurd rfl hi
      · simp [minkowskiForm, e0, stdBasis]
      · simp [minkowskiForm, e0, stdBasis]
      · simp [minkowskiForm, e0, stdBasis]
    have hminus_η : minkowskiForm (e0 - stdBasis i) (e0 - stdBasis i) = 0 := by
      fin_cases i
      · exact absurd rfl hi
      · simp [minkowskiForm, e0, stdBasis]
      · simp [minkowskiForm, e0, stdBasis]
      · simp [minkowskiForm, e0, stdBasis]
    have hplus : g (e0 + stdBasis i) (e0 + stdBasis i) = 0 := (hnull _).2 hplus_η
    have hminus : g (e0 - stdBasis i) (e0 - stdBasis i) = 0 := (hnull _).2 hminus_η
    have hexp_plus : g (e0 + stdBasis i) (e0 + stdBasis i) =
        c + 2 * g e0 (stdBasis i) + g (stdBasis i) (stdBasis i) := by
      simp only [map_add, LinearMap.add_apply, hsym' (stdBasis i) e0, c]
      ring
    have hexp_minus : g (e0 - stdBasis i) (e0 - stdBasis i) =
        c - 2 * g e0 (stdBasis i) + g (stdBasis i) (stdBasis i) := by
      simp only [map_sub, LinearMap.sub_apply, hsym' (stdBasis i) e0, c]
      ring
    constructor <;> linarith
  -- Step 2: For distinct spatial basis vectors e_i, e_j (i ≠ j, i ≠ 0, j ≠ 0),
  -- the Pythagorean null vector 5 • e₀ + 3 • e_i + 4 • e_j has η(v,v) = 25 - 9 - 16 = 0,
  -- forcing g(e_i, e_j) = 0.
  have h_offdiag : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      g (stdBasis i) (stdBasis j) = 0 := by
    intro i j hi hj hij
    let v : Fin 4 → ℝ := (5 : ℝ) • e0 + (3 : ℝ) • stdBasis i + (4 : ℝ) • stdBasis j
    have hv_η : minkowskiForm v v = 0 := by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd rfl hij
        | (simp [v, minkowskiForm, e0, stdBasis]; norm_num)
    have hv_g : g v v = 0 := (hnull v).2 hv_η
    have hi_diag := (h_spatial i hi).1
    have hi_0 := (h_spatial i hi).2
    have hj_diag := (h_spatial j hj).1
    have hj_0 := (h_spatial j hj).2
    have hexp : g v v =
        25 * c + 9 * g (stdBasis i) (stdBasis i) + 16 * g (stdBasis j) (stdBasis j) +
        30 * g e0 (stdBasis i) + 40 * g e0 (stdBasis j) + 24 * g (stdBasis i) (stdBasis j) := by
      simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsym' (stdBasis i) e0, hsym' (stdBasis j) e0, hsym' (stdBasis j) (stdBasis i), c]
      ring
    linarith
  -- Step 3: Basis agreement g(e_i, e_j) = c * η(e_i, e_j) for all i, j.
  have h_basis : ∀ i j : Fin 4,
      g (stdBasis i) (stdBasis j) = c * minkowskiForm (stdBasis i) (stdBasis j) := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        simp [c, stdBasis, e0, minkowskiForm_e0_e0]
      · have h0j := (h_spatial j hj).2
        have hη0j : minkowskiForm (stdBasis 0) (stdBasis j) = 0 := by
          rw [minkowskiForm_basis]
          fin_cases j
          · exact absurd rfl hj
          · simp [minkowskiMat]
          · simp [minkowskiMat]
          · simp [minkowskiMat]
        rw [show stdBasis 0 = e0 from rfl, h0j, hη0j, mul_zero]
    · by_cases hj : j = 0
      · subst hj
        have h0i := (h_spatial i hi).2
        have hηi0 : minkowskiForm (stdBasis i) (stdBasis 0) = 0 := by
          rw [minkowskiForm_basis]
          fin_cases i
          · exact absurd rfl hi
          · simp [minkowskiMat]
          · simp [minkowskiMat]
          · simp [minkowskiMat]
        rw [hsym', show stdBasis 0 = e0 from rfl, h0i, hηi0, mul_zero]
      · by_cases hij : i = j
        · subst hij
          have hii := (h_spatial i hi).1
          have hηii : minkowskiForm (stdBasis i) (stdBasis i) = -1 := by
            rw [minkowskiForm_basis]
            fin_cases i
            · exact absurd rfl hi
            · simp [minkowskiMat]
            · simp [minkowskiMat]
            · simp [minkowskiMat]
          rw [hii, hηii]
          ring
        · have hij0 := h_offdiag i j hi hj hij
          have hηij : minkowskiForm (stdBasis i) (stdBasis j) = 0 := by
            rw [minkowskiForm_basis]
            fin_cases i <;> fin_cases j <;>
              first
              | exact absurd rfl hi
              | exact absurd rfl hj
              | exact absurd rfl hij
              | simp [minkowskiMat]
          rw [hij0, hηij, mul_zero]
  -- Step 4: Bilinear extension and uniqueness.
  refine ⟨c, ⟨htime, fun u v => ?_⟩, ?_⟩
  · rw [bilin_eq_sum, minkowskiForm_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h_basis i j]
    ring
  · rintro c' ⟨_, h'⟩
    have h0 := h' e0 e0
    rw [minkowskiForm_e0_e0, mul_one] at h0
    exact h0.symm

/-- The unimodular conformal representative `g_bar := |det g|^{-1/4} • g` of a 4×4
metric matrix `g`, capturing the 9 scale-free components of a 4D metric. -/
noncomputable def unimodularMetric (g : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (|g.det| ^ (-(1 : ℝ) / 4)) • g

/-- The unimodular representative is strictly invariant under positive conformal rescalings
`g ↦ Ω² • g` (`Ω > 0`). -/
theorem unimodularMetric_conformal_invariant (g : Matrix (Fin 4) (Fin 4) ℝ)
    (Ω : ℝ) (hΩ : 0 < Ω) :
    unimodularMetric ((Ω ^ 2) • g) = unimodularMetric g := by
  unfold unimodularMetric
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul, smul_smul]
  have hΩ2_pos : 0 < Ω ^ 2 := sq_pos_of_pos hΩ
  have hΩ8_pos : 0 < (Ω ^ 2) ^ 4 := pow_pos hΩ2_pos 4
  rw [abs_of_pos hΩ8_pos, Real.mul_rpow (le_of_lt hΩ8_pos) (abs_nonneg _)]
  have hpow : ((Ω ^ 2) ^ 4 : ℝ) ^ (-(1 : ℝ) / 4) * Ω ^ 2 = 1 := by
    rw [← Real.rpow_natCast (Ω ^ 2) 4, ← Real.rpow_mul (le_of_lt hΩ2_pos)]
    have h1 : ((4 : ℕ) : ℝ) * (-(1 : ℝ) / 4) = -1 := by norm_num
    rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hΩ2_pos)]
  have hassoc : ((Ω ^ 2) ^ 4 : ℝ) ^ (-(1 : ℝ) / 4) * |g.det| ^ (-(1 : ℝ) / 4) * Ω ^ 2 =
      |g.det| ^ (-(1 : ℝ) / 4) := by
    calc
      ((Ω ^ 2) ^ 4 : ℝ) ^ (-(1 : ℝ) / 4) * |g.det| ^ (-(1 : ℝ) / 4) * Ω ^ 2
          = (((Ω ^ 2) ^ 4 : ℝ) ^ (-(1 : ℝ) / 4) * Ω ^ 2) * |g.det| ^ (-(1 : ℝ) / 4) := by ring
      _ = 1 * |g.det| ^ (-(1 : ℝ) / 4) := by rw [hpow]
      _ = |g.det| ^ (-(1 : ℝ) / 4) := one_mul _
  rw [hassoc]

/-! ## 3. Dimension-4 Conformal Rigidity of the Maxwell Action -/

/-- The scalar contraction `F_{ab} F_{cd} g^{ac} g^{bd}` in arbitrary spacetime dimension `n`. -/
def maxwellContraction {n : ℕ} (F gInv : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    F a b * F c d * gInv a c * gInv b d

/-- The vacuum Maxwell Lagrangian density `-(1/4) F_{ab} F^{ab} √|det g|`
in arbitrary spacetime dimension `n`. -/
noncomputable def maxwellLagrangianDensity {n : ℕ}
    (F g gInv : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(1 / 4 : ℝ) * maxwellContraction F gInv * Real.sqrt |g.det|

/-- Under `g̃ = Ω² g` (`g̃⁻¹ = Ω⁻² g⁻¹`, `Ω > 0`), `F_{ab} F^{ab}` scales as `Ω⁻⁴`. -/
lemma maxwellContraction_conformal {n : ℕ}
    (F gInv : Matrix (Fin n) (Fin n) ℝ) (Ω : ℝ) :
    maxwellContraction F ((Ω ^ 2)⁻¹ • gInv) =
      (Ω ^ 4)⁻¹ * maxwellContraction F gInv := by
  unfold maxwellContraction
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hinv : (Ω ^ 2)⁻¹ * (Ω ^ 2)⁻¹ = (Ω ^ 4)⁻¹ := by
    rw [← mul_inv]
    ring_nf
  calc
    F a b * F c d * ((Ω ^ 2)⁻¹ * gInv a c) * ((Ω ^ 2)⁻¹ * gInv b d)
        = ((Ω ^ 2)⁻¹ * (Ω ^ 2)⁻¹) * (F a b * F c d * gInv a c * gInv b d) := by ring
    _ = (Ω ^ 4)⁻¹ * (F a b * F c d * gInv a c * gInv b d) := by rw [hinv]

/-- Under `g̃ = Ω² g` (`Ω > 0`), the volume element `√|det g|` scales as `Ω^n`. -/
lemma sqrt_abs_det_conformal {n : ℕ}
    (g : Matrix (Fin n) (Fin n) ℝ) (Ω : ℝ) (hΩ : 0 < Ω) :
    Real.sqrt |((Ω ^ 2) • g).det| = Ω ^ n * Real.sqrt |g.det| := by
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul]
  have hpow_eq : (Ω ^ 2) ^ n = (Ω ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hΩn_nonneg : 0 ≤ Ω ^ n := pow_nonneg (le_of_lt hΩ) n
  rw [hpow_eq, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hΩn_nonneg]

/-- **Exact Conformal Scaling Law of the Vacuum Maxwell Lagrangian Density:**
In spacetime dimension `n : ℕ`, under `g̃ = Ω² g` (`Ω > 0`),
`L_Max(F, Ω² g) = Ω^(n - 4) * L_Max(F, g)`. -/
theorem maxwellLagrangianDensity_conformal_scaling {n : ℕ}
    (F g gInv : Matrix (Fin n) (Fin n) ℝ) (Ω : ℝ) (hΩ : 0 < Ω) :
    maxwellLagrangianDensity F ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv) =
      Ω ^ ((n : ℤ) - 4) * maxwellLagrangianDensity F g gInv := by
  unfold maxwellLagrangianDensity
  rw [maxwellContraction_conformal, sqrt_abs_det_conformal g Ω hΩ]
  have hΩ_ne : Ω ≠ 0 := ne_of_gt hΩ
  have hpow : (Ω ^ 4)⁻¹ * Ω ^ n = Ω ^ ((n : ℤ) - 4) := by
    rw [zpow_sub₀ hΩ_ne, zpow_natCast, zpow_ofNat, div_eq_inv_mul]
  calc
    -(1 / 4 : ℝ) * ((Ω ^ 4)⁻¹ * maxwellContraction F gInv) * (Ω ^ n * Real.sqrt |g.det|)
        = ((Ω ^ 4)⁻¹ * Ω ^ n) * (-(1 / 4 : ℝ) * maxwellContraction F gInv * Real.sqrt |g.det|) := by
          ring
    _ = Ω ^ ((n : ℤ) - 4) * (-(1 / 4 : ℝ) * maxwellContraction F gInv * Real.sqrt |g.det|) := by
          rw [hpow]

/-- **Dimension-4 Conformal Rigidity of Maxwell's Action:**
For any non-degenerate metric (`det g ≠ 0`) and field strength with non-zero
contraction (`F_{ab} F^{ab} ≠ 0`), the vacuum Maxwell Lagrangian density is
conformally invariant under all positive rescalings `g ↦ Ω² g`
**if and only if the spacetime dimension is `n = 4`**. -/
theorem maxwell_conformal_invariance_iff_dim_four {n : ℕ}
    (F g gInv : Matrix (Fin n) (Fin n) ℝ)
    (hF : maxwellContraction F gInv ≠ 0)
    (hg : g.det ≠ 0) :
    (∀ Ω : ℝ, 0 < Ω →
      maxwellLagrangianDensity F ((Ω ^ 2) • g) ((Ω ^ 2)⁻¹ • gInv) =
        maxwellLagrangianDensity F g gInv) ↔ n = 4 := by
  constructor
  · intro hinv
    have h2 := hinv 2 (by norm_num)
    rw [maxwellLagrangianDensity_conformal_scaling F g gInv 2 (by norm_num)] at h2
    have hL_ne : maxwellLagrangianDensity F g gInv ≠ 0 := by
      unfold maxwellLagrangianDensity
      have hdet_pos : 0 < |g.det| := abs_pos.mpr hg
      have hsqrt_ne : Real.sqrt |g.det| ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdet_pos)
      exact mul_ne_zero (mul_ne_zero (by norm_num) hF) hsqrt_ne
    have hpow1 : (2 : ℝ) ^ ((n : ℤ) - 4) = 1 := by
      have h2' : ((2 : ℝ) ^ ((n : ℤ) - 4) - 1) * maxwellLagrangianDensity F g gInv = 0 := by
        linarith
      rcases mul_eq_zero.mp h2' with h | h
      · linarith
      · exact absurd h hL_ne
    have hz : ((n : ℤ) - 4) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt1 : (2 : ℝ) ^ ((n : ℤ) - 4) < (2 : ℝ) ^ (0 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
        rw [zpow_zero] at hlt1
        linarith
      · have hgt1 : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ ((n : ℤ) - 4) :=
          zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
        rw [zpow_zero] at hgt1
        linarith
    omega
  · intro hn Ω hΩ
    subst hn
    rw [maxwellLagrangianDensity_conformal_scaling F g gInv Ω hΩ]
    simp

end PenroseLean.Conformal
