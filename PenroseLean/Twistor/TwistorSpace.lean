import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic
import PenroseLean.Conformal.NullConeRigidity

/-!
# Flat Twistor Space `𝕋`, `SU(2,2)` Signature `(2,2)`, Real Slice `ℙℕ`, and the Klein Correspondence

This module formalizes the core algebra and geometry of Penrose's flat twistor theory:

1. **Flat Twistor Space `𝕋 := (Fin 2 → ℂ) × (Fin 2 → ℂ)` (`Z = (ω^A, π_{A'})`):**
   - Pseudo-Hermitian `SU(2,2)` form
     `Σ(Z, W) = ∑ A, ω^A * conj(π'_A) + ∑ A', π_{A'} * conj(ω'^{A'})`.
   - Sesquilinearity, Hermiticity (`conj(Σ(W, Z)) = Σ(Z, W)`), real diagonal norm,
     and explicit proof of **signature `(2, 2)`** via a `Σ`-orthogonal `ℂ`-basis of
     2 positive-norm and 2 negative-norm twistors.

2. **Complexified Minkowski Space `ℂ𝕄 := Matrix (Fin 2) (Fin 2) ℂ` & Incidence Relation:**
   - Explicit bridge `vecToSpinorMatrix : (Fin 4 → ℝ) → ℂ𝕄` proving Hermiticity and
     `det (vecToSpinorMatrix v) = minkowskiForm v v`.
   - Incidence relation `IsIncident x Z : ω = I • (x *ᵥ π)`.
   - **Real Slice & `ℙℕ` Characterization (`real_slice_iff_null_line`):**
     Every twistor incident to `x` lies in null twistor space `ℙℕ` (`Σ(Z, Z) = 0`)
     **if and only if** `x.IsHermitian` (i.e., `x` lies on the real Minkowski slice `𝕄`)!

3. **Klein Null-Separation Theorem & Plücker / Klein Quadric Identity:**
   - **Klein Null-Separation Theorem (`klein_null_separation`):**
     For any `x, y ∈ ℂ𝕄`, there exists a twistor `Z = (ω, π)` with `π ≠ 0` incident to
     **both** `x` and `y` (`L_x ∩ L_y ≠ ∅` in the finite patch) **if and only if**
     `Matrix.det (x - y) = 0` (null separation!).
   - **Plücker Bivector & Klein Quadric (`klein_quadric_plucker_self`,
     `klein_quadric_linePlucker_eq_det`):**
     Every decomposable bivector `X^{αβ} = Z₁^α Z₂^β - Z₂^α Z₁^β` satisfies the exact
     Klein quadric equation `∑ α β γ δ, ε_{αβγδ} X^{αβ} X^{γδ} = 0`, and for two twistor
     lines `L_x, L_y`, their Klein pairing equals `-4 * det (x - y)`.
-/

namespace PenroseLean.Twistor

open Complex Matrix BigOperators

/-! ## 1. Flat Twistor Space `𝕋` and the `SU(2,2)` Pseudo-Hermitian Form `Σ` -/

/-- Flat twistor space `𝕋 = ℂ² × ℂ²`, with `Z = (ω^A, π_{A'})`. -/
abbrev TwistorSpace := (Fin 2 → ℂ) × (Fin 2 → ℂ)

/-- The `SU(2,2)` pseudo-Hermitian form on twistor space:
`Σ(Z, W) = ∑ A, ω^A * conj(π'_A) + ∑ A', π_{A'} * conj(ω'^{A'})`. -/
def twistorForm (Z W : TwistorSpace) : ℂ :=
  (∑ A : Fin 2, Z.1 A * starRingEnd ℂ (W.2 A)) +
  (∑ A' : Fin 2, Z.2 A' * starRingEnd ℂ (W.1 A'))

/-- `twistorForm` is Hermitian: `conj (Σ(W, Z)) = Σ(Z, W)`. -/
theorem twistorForm_hermitian (Z W : TwistorSpace) :
    starRingEnd ℂ (twistorForm W Z) = twistorForm Z W := by
  unfold twistorForm
  simp only [map_add, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [add_comm]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The diagonal twistor norm `Σ(Z, Z)` is real (`im = 0`). -/
theorem twistorForm_self_im (Z : TwistorSpace) : (twistorForm Z Z).im = 0 := by
  have h := twistorForm_hermitian Z Z
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- Linearity in the first argument (addition). -/
theorem twistorForm_add_left (Z₁ Z₂ W : TwistorSpace) :
    twistorForm (Z₁ + Z₂) W = twistorForm Z₁ W + twistorForm Z₂ W := by
  unfold twistorForm
  simp [Fin.sum_univ_two]
  ring

/-- Linearity in the first argument (scalar multiplication). -/
theorem twistorForm_smul_left (c : ℂ) (Z W : TwistorSpace) :
    twistorForm (c • Z) W = c * twistorForm Z W := by
  unfold twistorForm
  simp [Fin.sum_univ_two]
  ring

/-- Conjugate-linearity in the second argument (scalar multiplication). -/
theorem twistorForm_smul_right (c : ℂ) (Z W : TwistorSpace) :
    twistorForm Z (c • W) = starRingEnd ℂ c * twistorForm Z W := by
  unfold twistorForm
  simp [Fin.sum_univ_two]
  ring

/-- A null twistor (`Z ∈ ℕ`, projectively `ℙℕ`) satisfies `Σ(Z, Z) = 0`. -/
def IsNullTwistor (Z : TwistorSpace) : Prop := twistorForm Z Z = 0

/-- Explicit `Σ`-orthogonal `ℂ`-basis of `𝕋` exhibiting signature `(+, +, -, -)`:
`e₀⁺, e₁⁺` have `Σ = +2 > 0`; `e₀⁻, e₁⁻` have `Σ = -2 < 0`. -/
def signatureBasis : Fin 4 → TwistorSpace
  | 0 => (Pi.single 0 1, Pi.single 0 1)
  | 1 => (Pi.single 1 1, Pi.single 1 1)
  | 2 => (Pi.single 0 1, -Pi.single 0 1)
  | 3 => (Pi.single 1 1, -Pi.single 1 1)

/-- The four basis twistors are pairwise `Σ`-orthogonal. -/
theorem signatureBasis_orthogonal (i j : Fin 4) (hij : i ≠ j) :
    twistorForm (signatureBasis i) (signatureBasis j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [twistorForm, signatureBasis, Fin.sum_univ_two]

/-- **Signature `(2, 2)` Theorem for `Σ`:**
`signatureBasis` is a `ℂ`-linearly independent spanning basis of `𝕋` whose `Σ`-norms
are strictly `(+2, +2, -2, -2)` (2 positive-norm and 2 negative-norm orthogonal twistors). -/
theorem twistorForm_signature_two_two :
    (0 < (twistorForm (signatureBasis 0) (signatureBasis 0)).re ∧
     0 < (twistorForm (signatureBasis 1) (signatureBasis 1)).re ∧
     (twistorForm (signatureBasis 2) (signatureBasis 2)).re < 0 ∧
     (twistorForm (signatureBasis 3) (signatureBasis 3)).re < 0) ∧
    (∀ i j : Fin 4, i ≠ j → twistorForm (signatureBasis i) (signatureBasis j) = 0) ∧
    (∀ c : Fin 4 → ℂ, (∑ i : Fin 4, c i • signatureBasis i) = 0 → ∀ i, c i = 0) ∧
    (∀ Z : TwistorSpace, ∃ c : Fin 4 → ℂ, Z = ∑ i : Fin 4, c i • signatureBasis i) := by
  refine ⟨?_, signatureBasis_orthogonal, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [twistorForm, signatureBasis, Fin.sum_univ_two]
  · intro c hc
    have h10 : c 0 + c 2 = 0 := by
      simpa [Fin.sum_univ_four, signatureBasis] using congr_fun (congr_arg Prod.fst hc) 0
    have h11 : c 1 + c 3 = 0 := by
      simpa [Fin.sum_univ_four, signatureBasis] using congr_fun (congr_arg Prod.fst hc) 1
    have h20 : c 0 - c 2 = 0 := by
      simpa [Fin.sum_univ_four, signatureBasis, sub_eq_add_neg] using
        congr_fun (congr_arg Prod.snd hc) 0
    have h21 : c 1 - c 3 = 0 := by
      simpa [Fin.sum_univ_four, signatureBasis, sub_eq_add_neg] using
        congr_fun (congr_arg Prod.snd hc) 1
    have hc0 : c 0 = 0 := by
      have : (2 : ℂ) * c 0 = 0 := by linear_combination h10 + h20
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hc2 : c 2 = 0 := by linear_combination h10 - hc0
    have hc1 : c 1 = 0 := by
      have : (2 : ℂ) * c 1 = 0 := by linear_combination h11 + h21
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hc3 : c 3 = 0 := by linear_combination h11 - hc1
    intro i
    fin_cases i <;> assumption
  · intro Z
    refine ⟨![(Z.1 0 + Z.2 0) / 2, (Z.1 1 + Z.2 1) / 2,
              (Z.1 0 - Z.2 0) / 2, (Z.1 1 - Z.2 1) / 2], ?_⟩
    apply Prod.ext
    · ext a; fin_cases a <;> (simp [Fin.sum_univ_four, signatureBasis]; ring)
    · ext a; fin_cases a <;> (simp [Fin.sum_univ_four, signatureBasis]; ring)

/-! ## 2. Complexified Minkowski Space `ℂ𝕄`, Real Slice, and Incidence Relation -/

/-- Complexified Minkowski space `ℂ𝕄` represented as 2×2 complex spinor matrices `x^{AA'}`. -/
abbrev CMinkowski := Matrix (Fin 2) (Fin 2) ℂ

/-- Infeld–van der Waerden spinor-matrix map sending a real 4-vector `v = (t, x, y, z)`
to a Hermitian 2×2 matrix `x^{AA'}` with `det x = t² - x² - y² - z²`. -/
def vecToSpinorMatrix (v : Fin 4 → ℝ) : CMinkowski :=
  !![(v 0 + v 3 : ℂ), (v 1 : ℂ) - Complex.I * (v 2 : ℂ);
     (v 1 : ℂ) + Complex.I * (v 2 : ℂ), (v 0 - v 3 : ℂ)]

/-- Real spacetime vectors map to Hermitian 2×2 spinor matrices. -/
theorem vecToSpinorMatrix_isHermitian (v : Fin 4 → ℝ) :
    (vecToSpinorMatrix v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecToSpinorMatrix, conjTranspose_apply, sub_eq_add_neg]

/-- The determinant of `vecToSpinorMatrix v` equals the exact Minkowski quadratic norm
`minkowskiForm v v = v₀² - v₁² - v₂² - v₃²`. -/
theorem det_vecToSpinorMatrix (v : Fin 4 → ℝ) :
    (vecToSpinorMatrix v).det = (PenroseLean.Conformal.minkowskiForm v v : ℂ) := by
  simp [vecToSpinorMatrix, Matrix.det_fin_two, PenroseLean.Conformal.minkowskiForm]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The Twistor Incidence Relation:**
A spacetime point `x ∈ ℂ𝕄` and a twistor `Z = (ω, π) ∈ 𝕋` are incident iff
`ω^A = i x^{AA'} π_{A'}`. -/
def IsIncident (x : CMinkowski) (Z : TwistorSpace) : Prop :=
  Z.1 = Complex.I • (x *ᵥ Z.2)

/-- The canonical incident twistor `(i x *ᵥ π, π)` on the projective line `L_x`. -/
def incidentTwistor (x : CMinkowski) (π : Fin 2 → ℂ) : TwistorSpace :=
  (Complex.I • (x *ᵥ π), π)

lemma isIncident_incidentTwistor (x : CMinkowski) (π : Fin 2 → ℂ) :
    IsIncident x (incidentTwistor x π) := rfl

/-- **Real Slice & Null Twistor Space `ℙℕ` Theorem (Forward Direction):**
If `x` is a real Minkowski point (`x.IsHermitian`) and `Z` is incident to `x`,
then `Σ(Z, Z) = 0` (`L_x ⊆ ℙℕ`). -/
theorem real_slice_incident_isNull (x : CMinkowski) (hx : x.IsHermitian)
    (Z : TwistorSpace) (hinc : IsIncident x Z) :
    IsNullTwistor Z := by
  unfold IsNullTwistor twistorForm
  rw [hinc]
  have h00 : starRingEnd ℂ (x 0 0) = x 0 0 := by
    have := congr_fun (congr_fun hx 0) 0
    simpa [conjTranspose_apply] using this
  have h11 : starRingEnd ℂ (x 1 1) = x 1 1 := by
    have := congr_fun (congr_fun hx 1) 1
    simpa [conjTranspose_apply] using this
  have h01 : starRingEnd ℂ (x 1 0) = x 0 1 := by
    have := congr_fun (congr_fun hx 0) 1
    simpa [conjTranspose_apply] using this
  have h10 : starRingEnd ℂ (x 0 1) = x 1 0 := by
    have := congr_fun (congr_fun hx 1) 0
    simpa [conjTranspose_apply] using this
  simp [Fin.sum_univ_two, mulVec, dotProduct, h00, h11, h01, h10]
  ring

/-- **Real Slice & `ℙℕ` Characterization (Exact Iff):**
Every twistor incident to `x ∈ ℂ𝕄` is null (`L_x ⊆ ℙℕ`) **if and only if** `x.IsHermitian`. -/
theorem real_slice_iff_null_line (x : CMinkowski) :
    (∀ Z : TwistorSpace, IsIncident x Z → IsNullTwistor Z) ↔ x.IsHermitian := by
  constructor
  · intro hnull
    have hπ : ∀ π : Fin 2 → ℂ, twistorForm (incidentTwistor x π) (incidentTwistor x π) = 0 :=
      fun π => hnull (incidentTwistor x π) rfl
    have he0 : Complex.I * x 0 0 + -(Complex.I * starRingEnd ℂ (x 0 0)) = 0 := by
      simpa [twistorForm, incidentTwistor, Fin.sum_univ_two, mulVec, dotProduct] using hπ ![1, 0]
    have he1 : Complex.I * x 1 1 + -(Complex.I * starRingEnd ℂ (x 1 1)) = 0 := by
      simpa [twistorForm, incidentTwistor, Fin.sum_univ_two, mulVec, dotProduct] using hπ ![0, 1]
    have hp : Complex.I * (x 0 0 + x 0 1) + Complex.I * (x 1 0 + x 1 1) +
        (-(Complex.I * (starRingEnd ℂ (x 1 0) + starRingEnd ℂ (x 1 1))) +
          -(Complex.I * (starRingEnd ℂ (x 0 0) + starRingEnd ℂ (x 0 1)))) = 0 := by
      simpa [twistorForm, incidentTwistor, Fin.sum_univ_two, mulVec, dotProduct] using hπ ![1, 1]
    have hi : Complex.I * (x 0 0 + x 0 1 * Complex.I) +
        -(Complex.I * (x 1 0 + x 1 1 * Complex.I) * Complex.I) +
        (-(Complex.I * (Complex.I *
            (starRingEnd ℂ (x 1 0) + -(starRingEnd ℂ (x 1 1) * Complex.I)))) +
          -(Complex.I *
            (starRingEnd ℂ (x 0 0) + -(starRingEnd ℂ (x 0 1) * Complex.I)))) = 0 := by
      simpa [twistorForm, incidentTwistor, Fin.sum_univ_two, mulVec, dotProduct] using
        hπ ![1, Complex.I]
    have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h00 : starRingEnd ℂ (x 0 0) = x 0 0 := by
      have : Complex.I * (x 0 0 - starRingEnd ℂ (x 0 0)) = 0 := by linear_combination he0
      have hsub := (mul_eq_zero.mp this).resolve_left hI_ne
      exact (sub_eq_zero.mp hsub).symm
    have h11 : starRingEnd ℂ (x 1 1) = x 1 1 := by
      have : Complex.I * (x 1 1 - starRingEnd ℂ (x 1 1)) = 0 := by linear_combination he1
      have hsub := (mul_eq_zero.mp this).resolve_left hI_ne
      exact (sub_eq_zero.mp hsub).symm
    have hsum : (x 0 1 - starRingEnd ℂ (x 1 0)) + (x 1 0 - starRingEnd ℂ (x 0 1)) = 0 := by
      have : Complex.I *
          ((x 0 1 - starRingEnd ℂ (x 1 0)) + (x 1 0 - starRingEnd ℂ (x 0 1))) = 0 := by
        linear_combination hp - he0 - he1
      exact (mul_eq_zero.mp this).resolve_left hI_ne
    have hdiff : (x 0 1 - starRingEnd ℂ (x 1 0)) - (x 1 0 - starRingEnd ℂ (x 0 1)) = 0 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [h00, h11] at hi
      linear_combination -hi +
        (x 0 1 - x 1 0 - starRingEnd ℂ (x 1 0) + starRingEnd ℂ (x 0 1)) * hI2
    have h01 : starRingEnd ℂ (x 1 0) = x 0 1 := by
      have : (2 : ℂ) * (x 0 1 - starRingEnd ℂ (x 1 0)) = 0 := by linear_combination hsum + hdiff
      have hsub := (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact (sub_eq_zero.mp hsub).symm
    have h10 : starRingEnd ℂ (x 0 1) = x 1 0 := by
      have : (2 : ℂ) * (x 1 0 - starRingEnd ℂ (x 0 1)) = 0 := by linear_combination hsum - hdiff
      have hsub := (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact (sub_eq_zero.mp hsub).symm
    ext a b
    fin_cases a <;> fin_cases b <;> simp [conjTranspose_apply, h00, h11, h01, h10]
  · intro hx Z hinc
    exact real_slice_incident_isNull x hx Z hinc

/-! ## 3. Klein Null-Separation Theorem & Plücker / Klein Quadric Identity -/

/-- **Klein Null-Separation Theorem:**
Two points `x, y ∈ ℂ𝕄` share a common incident twistor `Z = (ω, π)` with `π ≠ 0`
(`L_x ∩ L_y ≠ ∅` in the finite patch) **if and only if** `x` and `y` are null-separated:
`Matrix.det (x - y) = 0`. -/
theorem klein_null_separation (x y : CMinkowski) :
    (∃ Z : TwistorSpace, Z.2 ≠ 0 ∧ IsIncident x Z ∧ IsIncident y Z) ↔
      (x - y).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨Z, hπ, hx, hy⟩
    refine ⟨Z.2, hπ, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero]
    have heq : Complex.I • (x *ᵥ Z.2) = Complex.I • (y *ᵥ Z.2) := hx.symm.trans hy
    exact smul_right_injective (Fin 2 → ℂ) Complex.I_ne_zero heq
  · rintro ⟨π, hπ, hmul⟩
    refine ⟨incidentTwistor x π, hπ, rfl, ?_⟩
    unfold IsIncident incidentTwistor
    rw [Matrix.sub_mulVec, sub_eq_zero] at hmul
    simp [hmul]

/-- Embed `TwistorSpace` into `Fin 4 → ℂ` via `Z ↦ (ω⁰, ω¹, π₀', π₁')`. -/
def twistorToVec (Z : TwistorSpace) : Fin 4 → ℂ
  | 0 => Z.1 0
  | 1 => Z.1 1
  | 2 => Z.2 0
  | 3 => Z.2 1

/-- The decomposable Plücker bivector `X^{αβ} = Z₁^α Z₂^β - Z₂^α Z₁^β` of two twistors. -/
def pluckerBivector (Z₁ Z₂ : TwistorSpace) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun α β => twistorToVec Z₁ α * twistorToVec Z₂ β - twistorToVec Z₂ α * twistorToVec Z₁ β

lemma pluckerBivector_skew (Z₁ Z₂ : TwistorSpace) :
    (pluckerBivector Z₁ Z₂)ᵀ = -pluckerBivector Z₁ Z₂ := by
  ext α β
  simp [pluckerBivector]
  ring

/-- Strict order sign on `Fin 4`, used to construct the exact 4D Levi-Civita symbol. -/
def sgnDiff (i j : Fin 4) : ℂ :=
  if i < j then 1 else if j < i then -1 else 0

/-- The totally antisymmetric 4D Levi-Civita symbol `ε_{αβγδ}` on `Fin 4`,
with `ε_{0123} = +1`. -/
def leviCivita4 (a b c d : Fin 4) : ℂ :=
  sgnDiff a b * sgnDiff a c * sgnDiff a d * sgnDiff b c * sgnDiff b d * sgnDiff c d

lemma leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  simp [leviCivita4, sgnDiff]

/-- The Klein quadric / Pfaffian bilinear pairing `∑ α β γ δ, ε_{αβγδ} X^{αβ} Y^{γδ}`. -/
def kleinQuadricForm (X Y : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    leviCivita4 a b c d * X a b * Y c d

/-- Explicit 6-term Pfaffian reduction of `kleinQuadricForm` for skew-symmetric 4×4 matrices. -/
theorem kleinQuadricForm_eq_pfaffian (X Y : Matrix (Fin 4) (Fin 4) ℂ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    kleinQuadricForm X Y =
      4 * (X 0 1 * Y 2 3 - X 0 2 * Y 1 3 + X 0 3 * Y 1 2 +
           X 1 2 * Y 0 3 - X 1 3 * Y 0 2 + X 2 3 * Y 0 1) := by
  have hX' : ∀ i j, X j i = -X i j := fun i j => by
    have := congr_fun (congr_fun hX i) j
    simpa [transpose_apply] using this
  have hY' : ∀ i j, Y j i = -Y i j := fun i j => by
    have := congr_fun (congr_fun hY i) j
    simpa [transpose_apply] using this
  unfold kleinQuadricForm
  simp only [Fin.sum_univ_four, leviCivita4, sgnDiff]
  norm_num
  rw [hX' 0 1, hX' 0 2, hX' 0 3, hX' 1 2, hX' 1 3, hX' 2 3,
      hY' 0 1, hY' 0 2, hY' 0 3, hY' 1 2, hY' 1 3, hY' 2 3]
  ring

/-- **Klein Quadric Identity for Decomposable 2-Twistors:**
Every simple bivector `X^{αβ} = Z₁^α Z₂^β - Z₂^α Z₁^β` lies on the Klein quadric:
`∑ α β γ δ, ε_{αβγδ} X^{αβ} X^{γδ} = 0`. -/
theorem klein_quadric_plucker_self (Z₁ Z₂ : TwistorSpace) :
    kleinQuadricForm (pluckerBivector Z₁ Z₂) (pluckerBivector Z₁ Z₂) = 0 := by
  rw [kleinQuadricForm_eq_pfaffian _ _ (pluckerBivector_skew Z₁ Z₂) (pluckerBivector_skew Z₁ Z₂)]
  simp only [pluckerBivector, twistorToVec]
  ring

/-- The Plücker bivector of the projective twistor line `L_x` corresponding to `x ∈ ℂ𝕄`,
spanned by the two incident twistors at `π = (1, 0)` and `π = (0, 1)`. -/
def linePlucker (x : CMinkowski) : Matrix (Fin 4) (Fin 4) ℂ :=
  pluckerBivector (incidentTwistor x ![1, 0]) (incidentTwistor x ![0, 1])

/-- **Klein Correspondence Exact Pairing Theorem:**
For any two complexified spacetime points `x, y ∈ ℂ𝕄`, the Klein quadric pairing of their
twistor lines `L_x, L_y` equals `-4 * det (x - y)`!
Hence `ε_{αβγδ} X_x^{αβ} X_y^{γδ} = 0 ↔ det (x - y) = 0 ↔ L_x ∩ L_y ≠ ∅`. -/
theorem klein_quadric_linePlucker_eq_det (x y : CMinkowski) :
    kleinQuadricForm (linePlucker x) (linePlucker y) = -4 * (x - y).det := by
  unfold linePlucker
  rw [kleinQuadricForm_eq_pfaffian _ _ (pluckerBivector_skew _ _) (pluckerBivector_skew _ _)]
  simp only [pluckerBivector, twistorToVec, incidentTwistor, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Combined Plücker / Klein correspondence equivalence for null separation. -/
theorem klein_correspondence_iff (x y : CMinkowski) :
    kleinQuadricForm (linePlucker x) (linePlucker y) = 0 ↔
      ∃ Z : TwistorSpace, Z.2 ≠ 0 ∧ IsIncident x Z ∧ IsIncident y Z := by
  rw [klein_quadric_linePlucker_eq_det, klein_null_separation]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · intro h
    rw [h, mul_zero]

end PenroseLean.Twistor
