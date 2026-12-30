import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-!
# The `Λ`-Parameterized Infinity Twistor, Googly Dichotomy & Palatial / `w_{1+∞}` Poisson Algebra

This module formalizes **Sharp Research Insight #3**, bridging Penrose's twistor googly
problem, Palatial Twistor Theory (Penrose 2015), and celestial `w_{1+∞}` symmetry:

1. **Infinity Twistor Matrices `I_down(Λ)` and `I_up(Λ)` on `𝕋 = ℂ⁴`:**
   - Skew-symmetric block matrices `I_down(Λ) = diag(-(Λ/6) ε, ε)` and
     `I_up(Λ) = diag(ε, -(Λ/6) ε)`.
   - Exact contractions:
     `I_down(Λ) * I_up(Λ) = (Λ / 6) • 1` (`I_{αγ} I^{γβ} = (Λ/6) δ_α^β`) and
     `I_down(Λ) * (I_up(Λ))ᵀ = -(Λ / 6) • 1` (`I_{αγ} I^{βγ} = -(Λ/6) δ_α^β`).
   - Exact Pfaffian² determinant: `det (I_down Λ) = (Λ / 6)^2` and `det (I_up Λ) = (Λ / 6)^2`.

2. **Infinity Twistor `Λ`-Dichotomy Theorem:**
   - `I_down(Λ)` is invertible (`IsUnit (I_down Λ)`) **if and only if `Λ ≠ 0`**.
   - The holomorphic 2-form `ω_Λ(Z, W) = Z ⬝ᵥ (I_down(Λ) *ᵥ W)` on `𝕋 = ℂ⁴` is
     non-degenerate symplectic **if and only if `Λ ≠ 0`**.
   - At `Λ = 0`, `I_down(0) * I_up(0) = 0` and `ker(I_down(0))` is the 2-dimensional
     `ω`-subspace `{Z : Z 2 = 0 ∧ Z 3 = 0}` (rank-2 degenerate).

3. **`Λ`-Deformed Twistor Poisson Algebra on `MvPolynomial (Fin 4) ℂ`:**
   - Bracket `{f, g}_Λ = ∑ α β, I_up(Λ) α β * ∂_α f * ∂_β g`.
   - Verified skew-symmetry, Leibniz derivation rule, and **Jacobi identity** for all
     polynomial twistor functions `f, g, h`.
   - **Sharp Poisson Center / Casimir Dichotomy:**
     - At `Λ = 0`: `IsPoissonCasimir 0 f ↔ ∂₀ f = 0 ∧ ∂₁ f = 0` — every polynomial in
       `π_{A'}` (`X 2, X 3`) is a non-trivial Casimir!
     - At `Λ ≠ 0`: `IsPoissonCasimir Λ f ↔ ∃ c : ℂ, f = C c` — the Poisson center
       collapses completely to constants (non-degenerate Palatial / Heisenberg algebra)!
   - **Exact `Λ → 0` Contraction & `O(2)` Graviton Subalgebra Closure:**
     - `{f, g}_Λ = {f, g}_0 - (Λ / 6) * {f, g}_π`, recovering the flat `w_{1+∞}` fiberwise
       Poisson bracket as `Λ → 0`.
     - Under the Euler homogeneity operator `Υ = ∑ α, Z^α ∂_α`,
       `Υ {f, g}_Λ = {Υ f, g}_Λ + {f, Υ g}_Λ - 2 {f, g}_Λ`, proving that weight-`2`
       (`O(2)`) twistor functions form a **closed Lie subalgebra** for every `Λ`!
-/

namespace PenroseLean.Twistor

open Complex Matrix MvPolynomial BigOperators

/-! ## 1. Infinity Twistor Matrices `I_down(Λ)` and `I_up(Λ)` -/

/-- The lowered infinity twistor matrix `I_{αβ}(Λ) = diag(-(Λ/6) ε, ε)` on `Fin 4`. -/
noncomputable def I_down (Λ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -(Λ / 6), 0, 0;
     Λ / 6, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, -1, 0]

/-- The raised dual infinity twistor matrix `I^{αβ}(Λ) = diag(ε, -(Λ/6) ε)` on `Fin 4`. -/
noncomputable def I_up (Λ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, -(Λ / 6);
     0, 0, Λ / 6, 0]

/-- `I_down(Λ)` is skew-symmetric: `(I_down Λ)ᵀ = -I_down Λ`. -/
theorem I_down_skew (Λ : ℂ) : (I_down Λ)ᵀ = -I_down Λ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [I_down]

/-- `I_up(Λ)` is skew-symmetric: `(I_up Λ)ᵀ = -I_up Λ`. -/
theorem I_up_skew (Λ : ℂ) : (I_up Λ)ᵀ = -I_up Λ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [I_up]

/-- Exact contraction `I_{αγ}(Λ) I^{γβ}(Λ) = (Λ / 6) δ_α^β` (matrix product `I_down * I_up`). -/
theorem I_down_mul_I_up (Λ : ℂ) :
    I_down Λ * I_up Λ = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [I_down, I_up, Matrix.mul_apply, Fin.sum_univ_four]

/-- Exact transposed contraction `I_{αγ}(Λ) I^{βγ}(Λ) = -(Λ / 6) δ_α^β`
(matrix product `I_down * (I_up)ᵀ`). -/
theorem I_down_mul_I_up_transpose (Λ : ℂ) :
    I_down Λ * (I_up Λ)ᵀ = -(Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [I_up_skew, Matrix.mul_neg, I_down_mul_I_up, neg_smul]

/-- Symmetric contraction `I_up(Λ) * I_down(Λ) = (Λ / 6) • 1`. -/
theorem I_up_mul_I_down (Λ : ℂ) :
    I_up Λ * I_down Λ = (Λ / 6) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [I_down, I_up, Matrix.mul_apply, Fin.sum_univ_four]

/-- At `Λ = 0`, the contraction vanishes identically: `I_down(0) * I_up(0) = 0`. -/
theorem I_down_zero_mul_I_up_zero : I_down 0 * I_up 0 = 0 := by
  rw [I_down_mul_I_up]
  simp

/-- Exact Pfaffian² determinant: `det (I_down Λ) = (Λ / 6)^2`. -/
theorem det_I_down (Λ : ℂ) : (I_down Λ).det = (Λ / 6) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [I_down, Matrix.det_fin_three, Fin.sum_univ_four, Matrix.submatrix, Fin.succAbove]
  ring

/-- Exact Pfaffian² determinant: `det (I_up Λ) = (Λ / 6)^2`. -/
theorem det_I_up (Λ : ℂ) : (I_up Λ).det = (Λ / 6) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [I_up, Matrix.det_fin_three, Fin.sum_univ_four, Matrix.submatrix, Fin.succAbove]
  ring

/-! ## 2. Infinity Twistor `Λ`-Dichotomy: Invertibility, Symplectic Form & Rank-2 Kernel -/

/-- **Invertibility Dichotomy:** `I_down(Λ)` is invertible **if and only if `Λ ≠ 0`**. -/
theorem isUnit_I_down_iff (Λ : ℂ) : IsUnit (I_down Λ) ↔ Λ ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_I_down, isUnit_iff_ne_zero]
  constructor
  · intro h h0
    rw [h0] at h
    norm_num at h
  · intro hΛ
    exact pow_ne_zero 2 (div_ne_zero hΛ (by norm_num))

/-- Explicit inverse of `I_down(Λ)` for `Λ ≠ 0`: `(I_down Λ) * ((6 / Λ) • I_up Λ) = 1`. -/
theorem I_down_mul_explicit_inv (Λ : ℂ) (hΛ : Λ ≠ 0) :
    I_down Λ * ((6 / Λ) • I_up Λ) = 1 := by
  rw [Matrix.mul_smul, I_down_mul_I_up, smul_smul]
  have h1 : (6 / Λ) * (Λ / 6) = 1 := by field_simp [hΛ]
  rw [h1, one_smul]

/-- The holomorphic bilinear 2-form `ω_Λ(Z, W) = Z ⬝ᵥ (I_down(Λ) *ᵥ W)` on `𝕋 = ℂ⁴`. -/
noncomputable def twistorSymplectic (Λ : ℂ) (Z W : Fin 4 → ℂ) : ℂ :=
  Z ⬝ᵥ (I_down Λ *ᵥ W)

/-- `twistorSymplectic` is skew-symmetric for every `Λ`. -/
theorem twistorSymplectic_skew (Λ : ℂ) (Z W : Fin 4 → ℂ) :
    twistorSymplectic Λ Z W = -twistorSymplectic Λ W Z := by
  unfold twistorSymplectic
  simp [I_down, dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- **Symplectic Non-Degeneracy Dichotomy:**
`ω_Λ` is a non-degenerate holomorphic symplectic 2-form on `𝕋 = ℂ⁴`
**if and only if `Λ ≠ 0`**. -/
theorem twistorSymplectic_nondegenerate_iff (Λ : ℂ) :
    (∀ Z : Fin 4 → ℂ, (∀ W : Fin 4 → ℂ, twistorSymplectic Λ Z W = 0) → Z = 0) ↔ Λ ≠ 0 := by
  constructor
  · intro hnd hΛ
    subst hΛ
    have h0 : ![1, 0, 0, 0] = (0 : Fin 4 → ℂ) := by
      refine hnd ![1, 0, 0, 0] fun W => ?_
      simp [twistorSymplectic, I_down, dotProduct, mulVec, Fin.sum_univ_four]
    have := congr_fun h0 0
    norm_num at this
  · intro hΛ Z hZ
    have h0 : Z 0 = 0 ∨ Λ = 0 := by
      simpa [twistorSymplectic, I_down, dotProduct, mulVec, Fin.sum_univ_four] using
        hZ ![0, 1, 0, 0]
    have h1 : Z 1 = 0 ∨ Λ = 0 := by
      simpa [twistorSymplectic, I_down, dotProduct, mulVec, Fin.sum_univ_four] using
        hZ ![1, 0, 0, 0]
    have h2 : Z 2 = 0 := by
      simpa [twistorSymplectic, I_down, dotProduct, mulVec, Fin.sum_univ_four] using
        hZ ![0, 0, 0, 1]
    have h3 : Z 3 = 0 := by
      simpa [twistorSymplectic, I_down, dotProduct, mulVec, Fin.sum_univ_four] using
        hZ ![0, 0, 1, 0]
    ext i
    fin_cases i
    · exact h0.resolve_right hΛ
    · exact h1.resolve_right hΛ
    · exact h2
    · exact h3

/-- At `Λ = 0`, `I_down 0` is rank-2 degenerate: its kernel is precisely the 2-dimensional
`ω`-subspace `{Z : Z 2 = 0 ∧ Z 3 = 0}`. -/
theorem ker_I_down_zero (Z : Fin 4 → ℂ) :
    I_down 0 *ᵥ Z = 0 ↔ Z 2 = 0 ∧ Z 3 = 0 := by
  constructor
  · intro h
    have h2 : Z 3 = 0 := by
      simpa [I_down, mulVec, dotProduct, Fin.sum_univ_four] using congr_fun h 2
    have h3 : Z 2 = 0 := by
      simpa [I_down, mulVec, dotProduct, Fin.sum_univ_four] using congr_fun h 3
    exact ⟨h3, h2⟩
  · rintro ⟨h2, h3⟩
    ext i
    fin_cases i <;> simp [I_down, mulVec, dotProduct, Fin.sum_univ_four, h2, h3]

/-! ## 3. `Λ`-Deformed Twistor Poisson Algebra, Center Dichotomy & `Λ → 0` Contraction -/

/-- The `Λ`-deformed twistor Poisson bracket on polynomial functions `ℂ[Z⁰, Z¹, Z², Z³]`:
`{f, g}_Λ = ∑ α β, I_up(Λ) α β * ∂_α f * ∂_β g`. -/
noncomputable def twistorPoisson (Λ : ℂ) (f g : MvPolynomial (Fin 4) ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    MvPolynomial.C (I_up Λ α β) * (pderiv α f * pderiv β g)

/-- The flat (`Λ = 0`) fiberwise `w_{1+∞}` Poisson bracket on `ω^A`:
`{f, g}_0 = ∂₀ f ∂₁ g - ∂₁ f ∂₀ g`. -/
noncomputable def omegaPoisson (f g : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The `π_{A'}`-sector Poisson bracket activated by `Λ ≠ 0`:
`{f, g}_π = ∂₂ f ∂₃ g - ∂₃ f ∂₂ g`. -/
noncomputable def piPoisson (f g : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  pderiv 2 f * pderiv 3 g - pderiv 3 f * pderiv 2 g

/-- **Exact `Λ`-Decomposition Formula:**
`{f, g}_Λ = {f, g}_0 - (Λ / 6) * {f, g}_π`.
Setting `Λ = 0` recovers the flat `w_{1+∞}` fiberwise Poisson structure identically! -/
theorem twistorPoisson_eq_decomp (Λ : ℂ) (f g : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f g =
      omegaPoisson f g - MvPolynomial.C (Λ / 6) * piPoisson f g := by
  unfold twistorPoisson omegaPoisson piPoisson
  simp [Fin.sum_univ_four, I_up, map_neg]
  ring

theorem twistorPoisson_zero_eq_omegaPoisson (f g : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson 0 f g = omegaPoisson f g := by
  rw [twistorPoisson_eq_decomp]
  simp

/-- Skew-symmetry of the `Λ`-deformed twistor Poisson bracket. -/
theorem twistorPoisson_skew (Λ : ℂ) (f g : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f g = -twistorPoisson Λ g f := by
  rw [twistorPoisson_eq_decomp, twistorPoisson_eq_decomp]
  unfold omegaPoisson piPoisson
  ring

/-- Self-bracket vanishes: `{f, f}_Λ = 0`. -/
theorem twistorPoisson_self (Λ : ℂ) (f : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f f = 0 := by
  rw [twistorPoisson_eq_decomp]
  unfold omegaPoisson piPoisson
  ring

/-- Leibniz derivation rule in the second argument:
`{f, g * h}_Λ = {f, g}_Λ * h + g * {f, h}_Λ`. -/
theorem twistorPoisson_leibniz_right (Λ : ℂ) (f g h : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f (g * h) =
      twistorPoisson Λ f g * h + g * twistorPoisson Λ f h := by
  rw [twistorPoisson_eq_decomp, twistorPoisson_eq_decomp, twistorPoisson_eq_decomp]
  unfold omegaPoisson piPoisson
  simp only [pderiv_mul]
  ring

/-- Helper: splitting `{f, {g, h}_Λ}_Λ` into its `∂²g`-part and `∂²h`-part via Leibniz + linearity
for any constant skew-symmetric bivector `I_up Λ`. -/
private lemma twistorPoisson_nested_split (Λ : ℂ) (f g h : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f (twistorPoisson Λ g h) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
          (pderiv α f * pderiv β (pderiv γ g) * pderiv δ h)) +
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
          (pderiv α f * pderiv γ g * pderiv β (pderiv δ h))) := by
  unfold twistorPoisson
  have hinner : ∀ β : Fin 4,
      pderiv β (∑ γ : Fin 4, ∑ δ : Fin 4,
        MvPolynomial.C (I_up Λ γ δ) * (pderiv γ g * pderiv δ h)) =
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        MvPolynomial.C (I_up Λ γ δ) * (pderiv β (pderiv γ g) * pderiv δ h)) +
      (∑ γ : Fin 4, ∑ δ : Fin 4,
        MvPolynomial.C (I_up Λ γ δ) * (pderiv γ g * pderiv β (pderiv δ h))) := by
    intro β
    simp only [map_sum]
    simp_rw [MvPolynomial.pderiv_C_mul]
    simp only [pderiv_mul, mul_add, Finset.sum_add_distrib]
  simp_rw [hinner]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [map_mul]
    ring
  · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [map_mul]
    ring

/-- Helper: pairwise cancellation between the `∂²g`-part of `{f, {g, h}_Λ}_Λ` and the
`∂²g`-part of `{h, {f, g}_Λ}_Λ` by skew-symmetry of `I_up Λ` and Schwarz symmetry `pderiv_comm`. -/
private lemma twistorPoisson_jacobi_pair_cancel (Λ : ℂ) (f g h : MvPolynomial (Fin 4) ℂ) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
        (pderiv α f * pderiv β (pderiv γ g) * pderiv δ h)) +
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
        (pderiv α h * pderiv γ f * pderiv β (pderiv δ g))) = 0 := by
  have hskew : ∀ i j : Fin 4, I_up Λ j i = -I_up Λ i j := fun i j => by
    have := congr_fun (congr_fun (I_up_skew Λ) i) j
    simpa [transpose_apply] using this
  -- Reorder the second quadruple sum from (α, β, γ, δ) to (γ, δ, β, α).
  have hreord :
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
          (pderiv α h * pderiv γ f * pderiv β (pderiv δ g))) =
      ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
        -(MvPolynomial.C (I_up Λ γ δ * I_up Λ β α) *
          (pderiv γ f * pderiv δ (pderiv β g) * pderiv α h)) := by
    calc
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
            (pderiv α h * pderiv γ f * pderiv β (pderiv δ g)))
          = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
              MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
                (pderiv α h * pderiv γ f * pderiv β (pderiv δ g)) :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
              MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
                (pderiv α h * pderiv γ f * pderiv β (pderiv δ g)) :=
            Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ δ : Fin 4, ∑ β : Fin 4,
              MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
                (pderiv α h * pderiv γ f * pderiv β (pderiv δ g)) :=
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
                (pderiv α h * pderiv γ f * pderiv β (pderiv δ g)) :=
            Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
              MvPolynomial.C (I_up Λ α β * I_up Λ γ δ) *
                (pderiv α h * pderiv γ f * pderiv β (pderiv δ g)) :=
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4,
              -(MvPolynomial.C (I_up Λ γ δ * I_up Λ β α) *
                (pderiv γ f * pderiv δ (pderiv β g) * pderiv α h)) := by
            refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ =>
              Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
            have hneg : I_up Λ α β * I_up Λ γ δ = -(I_up Λ γ δ * I_up Λ β α) := by
              rw [hskew β α]
              ring
            rw [hneg, map_neg, MvPolynomial.pderiv_comm δ β g]
            ring
  rw [hreord]
  simp only [Finset.sum_neg_distrib, add_neg_cancel]

/-- **Jacobi Identity for the `Λ`-Deformed Twistor Poisson Bracket:**
For all `Λ ∈ ℂ` and all polynomial twistor functions `f, g, h ∈ ℂ[Z⁰, Z¹, Z², Z³]`,
`{f, {g, h}_Λ}_Λ + {g, {h, f}_Λ}_Λ + {h, {f, g}_Λ}_Λ = 0`. -/
theorem twistorPoisson_jacobi (Λ : ℂ) (f g h : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f (twistorPoisson Λ g h) +
    twistorPoisson Λ g (twistorPoisson Λ h f) +
    twistorPoisson Λ h (twistorPoisson Λ f g) = 0 := by
  rw [twistorPoisson_nested_split Λ f g h,
      twistorPoisson_nested_split Λ g h f,
      twistorPoisson_nested_split Λ h f g]
  have h1 := twistorPoisson_jacobi_pair_cancel Λ f g h
  have h2 := twistorPoisson_jacobi_pair_cancel Λ g h f
  have h3 := twistorPoisson_jacobi_pair_cancel Λ h f g
  linear_combination h1 + h2 + h3

/-- Canonical coordinate brackets: `{Z^α, Z^β}_Λ = I^{αβ}(Λ)`. -/
theorem twistorPoisson_X (Λ : ℂ) (α β : Fin 4) :
    twistorPoisson Λ (X α) (X β) = MvPolynomial.C (I_up Λ α β) := by
  rw [twistorPoisson_eq_decomp]
  unfold omegaPoisson piPoisson
  fin_cases α <;> fin_cases β <;>
    simp [I_up, pderiv_X, map_neg]

/-! ### Poisson Center / Casimir Dichotomy (`Λ = 0` vs. `Λ ≠ 0`) -/

/-- A polynomial twistor function `f` lies in the Poisson center (is a Casimir) at `Λ` iff
`{f, g}_Λ = 0` for all `g`. -/
def IsPoissonCasimir (Λ : ℂ) (f : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ g : MvPolynomial (Fin 4) ℂ, twistorPoisson Λ f g = 0

/-- Helper: evaluating `{f, X β}_Λ` isolates single partial derivatives of `f`. -/
private lemma twistorPoisson_X_right (Λ : ℂ) (f : MvPolynomial (Fin 4) ℂ) :
    twistorPoisson Λ f (X 1) = pderiv 0 f ∧
    twistorPoisson Λ f (X 0) = -pderiv 1 f ∧
    twistorPoisson Λ f (X 3) = -MvPolynomial.C (Λ / 6) * pderiv 2 f ∧
    twistorPoisson Λ f (X 2) = MvPolynomial.C (Λ / 6) * pderiv 3 f := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [twistorPoisson_eq_decomp]
    unfold omegaPoisson piPoisson
    simp [pderiv_X]

/-- **Casimir Characterization at `Λ = 0` (Degenerate Flat Twistor Algebra):**
At `Λ = 0`, `f` is a Casimir **if and only if** `∂₀ f = 0 ∧ ∂₁ f = 0` (i.e., `f` depends
only on `π_{A'}`). In particular, `π₀' = X 2` and `π₁' = X 3` are **non-constant Casimirs**! -/
theorem isPoissonCasimir_zero_iff (f : MvPolynomial (Fin 4) ℂ) :
    IsPoissonCasimir 0 f ↔ pderiv 0 f = 0 ∧ pderiv 1 f = 0 := by
  constructor
  · intro hcas
    have hX := twistorPoisson_X_right 0 f
    have h0 : pderiv 0 f = 0 := by rw [← hX.1]; exact hcas (X 1)
    have h1 : pderiv 1 f = 0 := by
      have := hcas (X 0)
      rw [hX.2.1] at this
      exact neg_eq_zero.mp this
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ g
    rw [twistorPoisson_zero_eq_omegaPoisson]
    unfold omegaPoisson
    rw [h0, h1]
    ring

/-- Explicit witness that the Poisson center at `Λ = 0` contains non-constant functions of `π`:
`X 2` (`π₀'`) is a Casimir at `Λ = 0` and is not a constant polynomial. -/
theorem pi_is_nontrivial_casimir_at_zero :
    IsPoissonCasimir 0 (X 2) ∧ ∀ c : ℂ, (X 2 : MvPolynomial (Fin 4) ℂ) ≠ MvPolynomial.C c := by
  constructor
  · rw [isPoissonCasimir_zero_iff]
    simp [pderiv_X]
  · intro c h
    have hc := congr_arg
      (fun p : MvPolynomial (Fin 4) ℂ => p.coeff (Finsupp.single (2 : Fin 4) 1)) h
    have hne : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single (2 : Fin 4) 1 := by
      intro h0
      have h2 := congr_arg (fun f : Fin 4 →₀ ℕ => f 2) h0
      simp at h2
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne] at hc

/-- **Collapse of the Poisson Center at `Λ ≠ 0` (Non-Degenerate Palatial Algebra):**
When `Λ ≠ 0`, a polynomial `f ∈ ℂ[Z⁰, Z¹, Z², Z³]` is a Casimir **if and only if**
`f` is a constant polynomial `C c`! -/
theorem isPoissonCasimir_ne_zero_iff (Λ : ℂ) (hΛ : Λ ≠ 0) (f : MvPolynomial (Fin 4) ℂ) :
    IsPoissonCasimir Λ f ↔ ∃ c : ℂ, f = MvPolynomial.C c := by
  constructor
  · intro hcas
    have hX := twistorPoisson_X_right Λ f
    have hp0 : pderiv 0 f = 0 := by rw [← hX.1]; exact hcas (X 1)
    have hp1 : pderiv 1 f = 0 := by
      have := hcas (X 0); rw [hX.2.1] at this; exact neg_eq_zero.mp this
    have hCne : MvPolynomial.C (Λ / 6) ≠ (0 : MvPolynomial (Fin 4) ℂ) := by
      intro h0
      have h0' : Λ / 6 = 0 := by
        simpa [MvPolynomial.coeff_C] using
          congr_arg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff 0) h0
      exact div_ne_zero hΛ (by norm_num) h0'
    have hp2 : pderiv 2 f = 0 := by
      have h := hcas (X 3)
      rw [hX.2.2.1, neg_mul, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hCne
    have hp3 : pderiv 3 f = 0 := by
      have h := hcas (X 2)
      rw [hX.2.2.2] at h
      exact (mul_eq_zero.mp h).resolve_left hCne
    have hpall : ∀ α : Fin 4, pderiv α f = 0 := by
      intro α
      fin_cases α
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
    refine ⟨f.coeff 0, ?_⟩
    ext m
    by_cases hm : m = 0
    · subst hm
      simp [MvPolynomial.coeff_C]
    · have h0m : (0 : Fin 4 →₀ ℕ) ≠ m := Ne.symm hm
      simp only [MvPolynomial.coeff_C, h0m, ↓reduceIte]
      have hex : ∃ α : Fin 4, m α ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hm
        ext α
        exact hall α
      rcases hex with ⟨α, hα⟩
      let m' : Fin 4 →₀ ℕ := m - Finsupp.single α 1
      have hcoeff := congr_arg (fun p : MvPolynomial (Fin 4) ℂ => p.coeff m') (hpall α)
      rw [MvPolynomial.coeff_pderiv] at hcoeff
      simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
      have hmadd : m' + Finsupp.single α 1 = m := by
        ext β
        by_cases hβα : β = α
        · subst hβα
          simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hβα]
      rw [hmadd] at hcoeff
      have hnat : ((m α : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hα
      have hm1 : (m' α : ℂ) + 1 = (m α : ℂ) := by
        have hnat1 : m' α + 1 = m α := by
          simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        exact_mod_cast hnat1
      rw [hm1] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right hnat
  · rintro ⟨c, rfl⟩ g
    rw [twistorPoisson_eq_decomp]
    unfold omegaPoisson piPoisson
    simp

/-! ### Euler Homogeneity Operator & `O(2)` Graviton Lie Subalgebra Closure -/

/-- The twistor Euler homogeneity operator `Υ f = ∑ α, Z^α ∂_α f`. -/
noncomputable def eulerOp (f : MvPolynomial (Fin 4) ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ α : Fin 4, X α * pderiv α f

private lemma eulerOp_add (f g : MvPolynomial (Fin 4) ℂ) :
    eulerOp (f + g) = eulerOp f + eulerOp g := by
  unfold eulerOp
  simp only [map_add, mul_add, Finset.sum_add_distrib]

private lemma eulerOp_C_mul (c : ℂ) (f : MvPolynomial (Fin 4) ℂ) :
    eulerOp (MvPolynomial.C c * f) = MvPolynomial.C c * eulerOp f := by
  unfold eulerOp
  simp only [MvPolynomial.pderiv_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private lemma eulerOp_mul (f g : MvPolynomial (Fin 4) ℂ) :
    eulerOp (f * g) = eulerOp f * g + f * eulerOp g := by
  unfold eulerOp
  simp only [pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun α _ => by ring
  · refine Finset.sum_congr rfl fun α _ => by ring

/-- Canonical commutator `[∂_γ, Υ] = ∂_γ`, i.e. `∂_γ (Υ f) = ∂_γ f + Υ (∂_γ f)`. -/
theorem pderiv_eulerOp (γ : Fin 4) (f : MvPolynomial (Fin 4) ℂ) :
    pderiv γ (eulerOp f) = pderiv γ f + eulerOp (pderiv γ f) := by
  unfold eulerOp
  simp only [map_sum, pderiv_mul, pderiv_X, Pi.single_apply, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · simp
  · refine Finset.sum_congr rfl fun α _ => by rw [MvPolynomial.pderiv_comm α γ f]

private lemma eulerOp_fin4_sum (F : Fin 4 → MvPolynomial (Fin 4) ℂ) :
    eulerOp (∑ i : Fin 4, F i) = ∑ i : Fin 4, eulerOp (F i) := by
  simp only [Fin.sum_univ_four, eulerOp_add]

/-- **Exact Homogeneity Shift Identity (`-2` Weight of the Poisson Bracket):**
`Υ {f, g}_Λ = {Υ f, g}_Λ + {f, Υ g}_Λ - 2 * {f, g}_Λ` for all `Λ, f, g`. -/
theorem eulerOp_twistorPoisson (Λ : ℂ) (f g : MvPolynomial (Fin 4) ℂ) :
    eulerOp (twistorPoisson Λ f g) =
      twistorPoisson Λ (eulerOp f) g + twistorPoisson Λ f (eulerOp g) -
        2 * twistorPoisson Λ f g := by
  unfold twistorPoisson
  rw [eulerOp_fin4_sum]
  simp_rw [eulerOp_fin4_sum, eulerOp_C_mul, eulerOp_mul]
  have hstep : ∀ α β : Fin 4,
      MvPolynomial.C (I_up Λ α β) *
        (eulerOp (pderiv α f) * pderiv β g + pderiv α f * eulerOp (pderiv β g)) =
      MvPolynomial.C (I_up Λ α β) * (pderiv α (eulerOp f) * pderiv β g) +
      MvPolynomial.C (I_up Λ α β) * (pderiv α f * pderiv β (eulerOp g)) -
      2 * (MvPolynomial.C (I_up Λ α β) * (pderiv α f * pderiv β g)) := by
    intro α β
    have hf := pderiv_eulerOp α f
    have hg := pderiv_eulerOp β g
    have hf' : eulerOp (pderiv α f) = pderiv α (eulerOp f) - pderiv α f :=
      eq_sub_of_add_eq' hf.symm
    have hg' : eulerOp (pderiv β g) = pderiv β (eulerOp g) - pderiv β g :=
      eq_sub_of_add_eq' hg.symm
    rw [hf', hg']
    ring
  simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **`O(2)` Graviton Subalgebra Closure (Penrose 1976 / Palatial / `w_{1+∞}`):**
If `f` and `g` have homogeneity degree `2` (`Υ f = 2 f` and `Υ g = 2 g`), then
`{f, g}_Λ` also has homogeneity degree `2` for EVERY cosmological constant `Λ`! -/
theorem twistorPoisson_O2_closed (Λ : ℂ) (f g : MvPolynomial (Fin 4) ℂ)
    (hf : eulerOp f = 2 * f) (hg : eulerOp g = 2 * g) :
    eulerOp (twistorPoisson Λ f g) = 2 * twistorPoisson Λ f g := by
  rw [eulerOp_twistorPoisson, hf, hg]
  simp only [twistorPoisson_eq_decomp, omegaPoisson, piPoisson, pderiv_mul,
    show (2 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.C 2 from rfl, pderiv_C]
  ring

/-- **Exact `Λ → 0` Coefficient-Wise Contraction:**
For every monomial `m`, the `m`-th coefficient of `{f, g}_Λ` is affine-linear in `Λ`
and equals `(coeff m {f, g}_0) - (Λ / 6) * (coeff m {f, g}_π)`, so its `Λ → 0` limit
is identically the flat `w_{1+∞}` fiberwise Poisson bracket `{f, g}_0`. -/
theorem twistorPoisson_coeff_contraction (Λ : ℂ) (f g : MvPolynomial (Fin 4) ℂ)
    (m : Fin 4 →₀ ℕ) :
    (twistorPoisson Λ f g).coeff m =
      (twistorPoisson 0 f g).coeff m - (Λ / 6) * (piPoisson f g).coeff m := by
  rw [twistorPoisson_eq_decomp, twistorPoisson_zero_eq_omegaPoisson,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]

end PenroseLean.Twistor
