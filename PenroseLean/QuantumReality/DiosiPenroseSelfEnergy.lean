import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Diósi–Penrose Gravitational Self-Energy `E_G` and Collapse Timescale `τ_DP`

This module formalizes the Diósi–Penrose gravitational self-energy `E_G(ρ₁, ρ₂)` and
objective-reduction timescale `τ_DP = ℏ / E_G` in three complementary representations:

1. **Discrete Fourier-mode representation** (`E_G_fourier_diosi`, `E_G_fourier_penrose`),
   proving strict non-negativity, faithfulness (`E_G = 0 ↔ ρhat₁ = ρhat₂`), symmetry, and
   quadratic mass scaling.
2. **Discrete finite-lattice Coulomb/Green matrix representation** (`E_G_lattice_diosi`,
   `E_G_lattice_penrose`), proving positivity and faithfulness for any positive-definite
   Green kernel `K`, together with the exact discrete Poisson / field-gradient equivalence
   (`E_G_discrete_field_diosi = E_G_lattice_diosi`).
3. **Continuum `ℝ³` field-gradient & Fourier integral representations**
   (`E_G_cont_field_diosi`, `E_G_cont_field_penrose`, `E_G_cont_fourier_diosi`), proving
   non-negativity, exact factor-of-2 convention reconciliation between Penrose (1996,
   `1/(4πG)`) and Diósi (1987/89, `1/(8πG)`), and faithfulness for continuous `L²` fields.
4. **Uniform-sphere displacement formula** (`E_G_sphere_diosi`, `E_G_sphere_penrose`):
   exact piecewise formula for overlapping (`0 ≤ d ≤ 2R`) and separated (`d > 2R`) uniform
   spheres, continuity at `d = 2R`, exact small-displacement dipole scaling
   `(1/2) G M² d² / R³`, and strict positivity for `d > 0`.
5. **Planck-scale collapse identity**: for `M = m_Pl` and `R = l_Pl`,
   `E_G_scale G m_Pl l_Pl = E_Pl` and `τ_DP = ℏ / E_G_scale = t_Pl` exactly (verifying
   Penrose's "flea's eye = Planck mass ⟹ τ ~ t_Pl" remark).
-/

noncomputable section

namespace PenroseLean.QuantumReality

open Real Matrix MeasureTheory

/-! ## 1. Collapse Timescale and Convention Reconciliation -/

/-- The Diósi–Penrose objective-reduction timescale `τ_DP = ℏ / E_G`. -/
def tauDP (ℏ E_G : ℝ) : ℝ := ℏ / E_G

theorem tauDP_pos {ℏ E_G : ℝ} (hℏ : 0 < ℏ) (hE : 0 < E_G) : 0 < tauDP ℏ E_G :=
  div_pos hℏ hE

theorem tauDP_mul_selfEnergy {ℏ E_G : ℝ} (hE : E_G ≠ 0) : tauDP ℏ E_G * E_G = ℏ :=
  div_mul_cancel₀ ℏ hE

/-- Factor-of-2 timescale scaling: doubling `E_G` (Penrose vs. Diósi convention) halves `τ_DP`. -/
theorem tauDP_convention_factor_two (ℏ E_diosi : ℝ) :
    tauDP ℏ E_diosi = 2 * tauDP ℏ (2 * E_diosi) := by
  unfold tauDP
  ring

/-! ## 2. Discrete Fourier-Mode Representation -/

/-- Diósi-convention (`1/(8πG)` field energy, `2πG` Fourier prefactor) gravitational self-energy
for a finite set of nonzero Fourier wavevectors `k : ι → EuclideanSpace ℝ (Fin 3)`. -/
def E_G_fourier_diosi {ι : Type*} [Fintype ι] (G : ℝ) (k : ι → EuclideanSpace ℝ (Fin 3))
    (ρhat₁ ρhat₂ : ι → ℂ) : ℝ :=
  (2 * π * G) * ∑ i, ‖ρhat₁ i - ρhat₂ i‖ ^ 2 / ‖k i‖ ^ 2

/-- Penrose-convention (`1/(4πG)` field energy, `4πG` Fourier prefactor) gravitational
self-energy. -/
def E_G_fourier_penrose {ι : Type*} [Fintype ι] (G : ℝ) (k : ι → EuclideanSpace ℝ (Fin 3))
    (ρhat₁ ρhat₂ : ι → ℂ) : ℝ :=
  (4 * π * G) * ∑ i, ‖ρhat₁ i - ρhat₂ i‖ ^ 2 / ‖k i‖ ^ 2

/-- Exact factor-of-2 reconciliation in Fourier-mode form: Penrose's `E_G` is twice Diósi's. -/
theorem E_G_fourier_penrose_eq_two_mul_diosi {ι : Type*} [Fintype ι] (G : ℝ)
    (k : ι → EuclideanSpace ℝ (Fin 3)) (ρhat₁ ρhat₂ : ι → ℂ) :
    E_G_fourier_penrose G k ρhat₁ ρhat₂ = 2 * E_G_fourier_diosi G k ρhat₁ ρhat₂ := by
  unfold E_G_fourier_penrose E_G_fourier_diosi
  ring

theorem E_G_fourier_diosi_nonneg {ι : Type*} [Fintype ι] {G : ℝ} (hG : 0 ≤ G)
    (k : ι → EuclideanSpace ℝ (Fin 3)) (ρhat₁ ρhat₂ : ι → ℂ) :
    0 ≤ E_G_fourier_diosi G k ρhat₁ ρhat₂ := by
  unfold E_G_fourier_diosi
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro i _
    positivity

theorem E_G_fourier_penrose_nonneg {ι : Type*} [Fintype ι] {G : ℝ} (hG : 0 ≤ G)
    (k : ι → EuclideanSpace ℝ (Fin 3)) (ρhat₁ ρhat₂ : ι → ℂ) :
    0 ≤ E_G_fourier_penrose G k ρhat₁ ρhat₂ := by
  rw [E_G_fourier_penrose_eq_two_mul_diosi]
  exact mul_nonneg (by norm_num) (E_G_fourier_diosi_nonneg hG k ρhat₁ ρhat₂)

theorem E_G_fourier_diosi_symm {ι : Type*} [Fintype ι] (G : ℝ)
    (k : ι → EuclideanSpace ℝ (Fin 3)) (ρhat₁ ρhat₂ : ι → ℂ) :
    E_G_fourier_diosi G k ρhat₁ ρhat₂ = E_G_fourier_diosi G k ρhat₂ ρhat₁ := by
  unfold E_G_fourier_diosi
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev]

/-- Faithfulness of Fourier-mode Diósi–Penrose self-energy: `E_G = 0 ↔ ρhat₁ = ρhat₂`. -/
theorem E_G_fourier_diosi_eq_zero_iff {ι : Type*} [Fintype ι] {G : ℝ} (hG : 0 < G)
    {k : ι → EuclideanSpace ℝ (Fin 3)} (hk : ∀ i, k i ≠ 0) (ρhat₁ ρhat₂ : ι → ℂ) :
    E_G_fourier_diosi G k ρhat₁ ρhat₂ = 0 ↔ ρhat₁ = ρhat₂ := by
  unfold E_G_fourier_diosi
  have hpre : 2 * π * G ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpre]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    have hki : ‖k i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hk i))
    rw [div_eq_zero_iff] at hi
    rcases hi with hnum | hden
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnum))
    · exact absurd hden hki
  · intro h i _
    subst h
    simp

/-- Quadratic mass scaling of Fourier-mode self-energy: scaling densities by `α` scales `E_G`
by `α²`. -/
theorem E_G_fourier_diosi_scale {ι : Type*} [Fintype ι] (G : ℝ)
    (k : ι → EuclideanSpace ℝ (Fin 3)) (α : ℝ) (ρhat₁ ρhat₂ : ι → ℂ) :
    E_G_fourier_diosi G k (fun i => (α : ℂ) * ρhat₁ i) (fun i => (α : ℂ) * ρhat₂ i) =
      α ^ 2 * E_G_fourier_diosi G k ρhat₁ ρhat₂ := by
  unfold E_G_fourier_diosi
  have hsum :
      ∑ i, ‖(α : ℂ) * ρhat₁ i - (α : ℂ) * ρhat₂ i‖ ^ 2 / ‖k i‖ ^ 2 =
        α ^ 2 * ∑ i, ‖ρhat₁ i - ρhat₂ i‖ ^ 2 / ‖k i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]
  rw [hsum]
  ring

/-! ## 3. Discrete Lattice Coulomb/Green Matrix & Field-Gradient Equivalence -/

/-- Diósi-convention discrete lattice self-energy `(G/2) ⟨ρ₁ - ρ₂, K (ρ₁ - ρ₂)⟩`. -/
def E_G_lattice_diosi {n : ℕ} (G : ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (ρ₁ ρ₂ : Fin n → ℝ) : ℝ :=
  (G / 2) * dotProduct (ρ₁ - ρ₂) (K *ᵥ (ρ₁ - ρ₂))

/-- Penrose-convention discrete lattice self-energy `G ⟨ρ₁ - ρ₂, K (ρ₁ - ρ₂)⟩`. -/
def E_G_lattice_penrose {n : ℕ} (G : ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (ρ₁ ρ₂ : Fin n → ℝ) : ℝ :=
  G * dotProduct (ρ₁ - ρ₂) (K *ᵥ (ρ₁ - ρ₂))

theorem E_G_lattice_penrose_eq_two_mul_diosi {n : ℕ} (G : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (ρ₁ ρ₂ : Fin n → ℝ) :
    E_G_lattice_penrose G K ρ₁ ρ₂ = 2 * E_G_lattice_diosi G K ρ₁ ρ₂ := by
  unfold E_G_lattice_penrose E_G_lattice_diosi
  ring

/-- Non-negativity of discrete lattice self-energy for any positive-definite Coulomb kernel `K`. -/
theorem E_G_lattice_diosi_nonneg {n : ℕ} {G : ℝ} (hG : 0 ≤ G)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (ρ₁ ρ₂ : Fin n → ℝ) :
    0 ≤ E_G_lattice_diosi G K ρ₁ ρ₂ := by
  unfold E_G_lattice_diosi
  apply mul_nonneg (by linarith)
  by_cases h : ρ₁ - ρ₂ = 0
  · simp [h]
  · exact le_of_lt (by simpa [star_trivial] using hK.dotProduct_mulVec_pos h)

/-- Faithfulness of discrete lattice self-energy: for `G > 0` and positive-definite `K`,
`E_G_lattice_diosi G K ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂`. -/
theorem E_G_lattice_diosi_eq_zero_iff {n : ℕ} {G : ℝ} (hG : 0 < G)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (ρ₁ ρ₂ : Fin n → ℝ) :
    E_G_lattice_diosi G K ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂ := by
  unfold E_G_lattice_diosi
  have hG2 : G / 2 ≠ 0 := by linarith
  rw [mul_eq_zero, or_iff_right hG2]
  constructor
  · intro h
    by_contra hne
    have hsub : ρ₁ - ρ₂ ≠ 0 := sub_ne_zero.mpr hne
    have hpos : 0 < dotProduct (ρ₁ - ρ₂) (K *ᵥ (ρ₁ - ρ₂)) := by
      simpa [star_trivial] using hK.dotProduct_mulVec_pos hsub
    linarith
  · intro h
    subst h
    simp

/-- Discrete field-gradient self-energy in Diósi's `1/(8πG)` convention:
`(1/(8πG)) ‖D(Φ₁ - Φ₂)‖²` where `D` is the discrete gradient matrix. -/
def E_G_discrete_field_diosi {m n : ℕ} (G : ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (Φ₁ Φ₂ : Fin n → ℝ) : ℝ :=
  (1 / (8 * π * G)) * dotProduct (D *ᵥ (Φ₁ - Φ₂)) (D *ᵥ (Φ₁ - Φ₂))

/-- Discrete field-gradient self-energy in Penrose's `1/(4πG)` convention. -/
def E_G_discrete_field_penrose {m n : ℕ} (G : ℝ) (D : Matrix (Fin m) (Fin n) ℝ)
    (Φ₁ Φ₂ : Fin n → ℝ) : ℝ :=
  (1 / (4 * π * G)) * dotProduct (D *ᵥ (Φ₁ - Φ₂)) (D *ᵥ (Φ₁ - Φ₂))

/-- **Exact Discrete Field-Gradient ↔ Coulomb Self-Energy Identity**:
If `Dᵀ D` is the discrete negative Laplacian, `Φᵢ` solve the discrete Poisson equations
`(Dᵀ D) Φᵢ = (4πG) ρᵢ`, and `K` is the discrete Coulomb Green matrix satisfying
`K (Dᵀ D v) = (4π) v`, then
`(1/(8πG)) ‖D(Φ₁ - Φ₂)‖² = (G/2) ⟨ρ₁ - ρ₂, K (ρ₁ - ρ₂)⟩`. -/
theorem E_G_discrete_field_eq_lattice_diosi {m n : ℕ} {G : ℝ} (hG : G ≠ 0)
    (D : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (ρ₁ ρ₂ Φ₁ Φ₂ : Fin n → ℝ)
    (hPois₁ : (Dᵀ * D) *ᵥ Φ₁ = (4 * π * G) • ρ₁)
    (hPois₂ : (Dᵀ * D) *ᵥ Φ₂ = (4 * π * G) • ρ₂)
    (hGreen : ∀ v, K *ᵥ ((Dᵀ * D) *ᵥ v) = (4 * π) • v) :
    E_G_discrete_field_diosi G D Φ₁ Φ₂ = E_G_lattice_diosi G K ρ₁ ρ₂ := by
  unfold E_G_discrete_field_diosi E_G_lattice_diosi
  have hPoisDiff : (Dᵀ * D) *ᵥ (Φ₁ - Φ₂) = (4 * π * G) • (ρ₁ - ρ₂) := by
    rw [mulVec_sub, hPois₁, hPois₂, ← smul_sub]
  have hKρ : K *ᵥ (ρ₁ - ρ₂) = (1 / G) • (Φ₁ - Φ₂) := by
    have h1 := hGreen (Φ₁ - Φ₂)
    rw [hPoisDiff, mulVec_smul] at h1
    have hpi : 4 * π ≠ 0 := by positivity
    ext i
    have hi := congr_fun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hG]
    have hmul : 4 * π * ((K *ᵥ (ρ₁ - ρ₂)) i * G) = 4 * π * (Φ₁ - Φ₂) i := by linarith
    exact mul_left_cancel₀ hpi hmul
  have hdot : dotProduct (D *ᵥ (Φ₁ - Φ₂)) (D *ᵥ (Φ₁ - Φ₂)) =
      dotProduct (Φ₁ - Φ₂) ((Dᵀ * D) *ᵥ (Φ₁ - Φ₂)) := by
    calc dotProduct (D *ᵥ (Φ₁ - Φ₂)) (D *ᵥ (Φ₁ - Φ₂))
        = dotProduct ((Φ₁ - Φ₂) ᵥ* Dᵀ) (D *ᵥ (Φ₁ - Φ₂)) := by rw [vecMul_transpose]
      _ = dotProduct (Φ₁ - Φ₂) (Dᵀ *ᵥ (D *ᵥ (Φ₁ - Φ₂))) := (dotProduct_mulVec _ _ _).symm
      _ = dotProduct (Φ₁ - Φ₂) ((Dᵀ * D) *ᵥ (Φ₁ - Φ₂)) := by rw [mulVec_mulVec]
  rw [hdot, hPoisDiff, hKρ, dotProduct_smul, dotProduct_smul, dotProduct_comm (Φ₁ - Φ₂) (ρ₁ - ρ₂)]
  simp only [smul_eq_mul]
  have hpi : π ≠ 0 := ne_of_gt pi_pos
  field_simp [hG, hpi]
  ring

/-! ## 4. Continuum `ℝ³` Field-Gradient and Fourier Integral Forms -/

/-- Continuum `ℝ³` Diósi-convention field-gradient self-energy
`E_G^D(g₁, g₂) = (1/(8πG)) ∫_{ℝ³} ‖g₁(x) - g₂(x)‖² d³x`. -/
def E_G_cont_field_diosi (G : ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (8 * π * G)) * ∫ x, ‖g₁ x - g₂ x‖ ^ 2

/-- Continuum `ℝ³` Penrose-convention field-gradient self-energy
`E_G^P(g₁, g₂) = (1/(4πG)) ∫_{ℝ³} ‖g₁(x) - g₂(x)‖² d³x`. -/
def E_G_cont_field_penrose (G : ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (4 * π * G)) * ∫ x, ‖g₁ x - g₂ x‖ ^ 2

/-- Continuum `ℝ³` Fourier-space Diósi self-energy
`E_G^D(σ_hat) = 2πG ∫_{ℝ³} ‖σ_hat(k)‖² / ‖k‖² d³k`. -/
def E_G_cont_fourier_diosi (G : ℝ) (σ_hat : EuclideanSpace ℝ (Fin 3) → ℂ) : ℝ :=
  (2 * π * G) * ∫ k, ‖σ_hat k‖ ^ 2 / ‖k‖ ^ 2

/-- Exact factor-of-2 continuum reconciliation between Penrose (1996) and Diósi (1987/89). -/
theorem E_G_cont_penrose_eq_two_mul_diosi (G : ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    E_G_cont_field_penrose G g₁ g₂ = 2 * E_G_cont_field_diosi G g₁ g₂ := by
  unfold E_G_cont_field_penrose E_G_cont_field_diosi
  ring

theorem E_G_cont_field_diosi_nonneg {G : ℝ} (hG : 0 ≤ G)
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ E_G_cont_field_diosi G g₁ g₂ := by
  unfold E_G_cont_field_diosi
  apply mul_nonneg (by positivity)
  exact MeasureTheory.integral_nonneg (fun _ => sq_nonneg _)

theorem E_G_cont_fourier_diosi_nonneg {G : ℝ} (hG : 0 ≤ G)
    (σ_hat : EuclideanSpace ℝ (Fin 3) → ℂ) :
    0 ≤ E_G_cont_fourier_diosi G σ_hat := by
  unfold E_G_cont_fourier_diosi
  apply mul_nonneg (by positivity)
  exact MeasureTheory.integral_nonneg (fun _ => by positivity)

/-- Continuum faithfulness for continuous square-integrable gravitational field differences:
`E_G_cont_field_diosi G g₁ g₂ = 0 ↔ g₁ = g₂`. -/
theorem E_G_cont_field_diosi_eq_zero_iff {G : ℝ} (hG : 0 < G)
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous (fun x => g₁ x - g₂ x))
    (hint : Integrable (fun x => ‖g₁ x - g₂ x‖ ^ 2)) :
    E_G_cont_field_diosi G g₁ g₂ = 0 ↔ g₁ = g₂ := by
  unfold E_G_cont_field_diosi
  have hpre : 1 / (8 * π * G) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hpre]
  constructor
  · intro h
    have hcont : Continuous (fun x => ‖g₁ x - g₂ x‖ ^ 2) := (hc.norm).pow 2
    have hzero : ∀ x, ‖g₁ x - g₂ x‖ ^ 2 = 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp h
        |> (Continuous.ae_eq_iff_eq volume hcont continuous_const).mp
        |> congr_fun
    funext x
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero x)))
  · intro h
    subst h
    simp

/-! ## 5. Exact Scaling Law `E_G ∝ G M² / R` and Uniform-Sphere Displacement Formula -/

/-- Dimensional gravitational self-energy scale `G M² / R`. -/
def E_G_scale (G M R : ℝ) : ℝ := G * M ^ 2 / R

/-- Exact scaling law: rescaling mass by `α` and radius by `β` scales `E_G_scale` by `α² / β`. -/
theorem E_G_scale_homogeneity (G M R α β : ℝ) :
    E_G_scale G (α * M) (β * R) = (α ^ 2 / β) * E_G_scale G M R := by
  unfold E_G_scale
  ring

/-- Exact Diósi-convention gravitational self-energy of two uniform spheres of mass `M`
and radius `R` separated by center-to-center distance `d ≥ 0`:
- Overlapping regime (`d ≤ 2R`, `λ = d/(2R)`): `(G M² / R) * (2λ² - (3/2)λ³ + (1/5)λ⁵)`
- Separated regime (`d > 2R`): `(G M² / R) * (6/5 - R / d)`. -/
def E_G_sphere_diosi (G M R d : ℝ) : ℝ :=
  if d ≤ 2 * R then
    let lam := d / (2 * R)
    E_G_scale G M R * (2 * lam ^ 2 - (3 / 2) * lam ^ 3 + (1 / 5) * lam ^ 5)
  else
    E_G_scale G M R * (6 / 5 - R / d)

/-- Exact Penrose-convention uniform-sphere displacement self-energy (`2 * E_G_sphere_diosi`). -/
def E_G_sphere_penrose (G M R d : ℝ) : ℝ :=
  2 * E_G_sphere_diosi G M R d

/-- Exact continuity at touching separation `d = 2R`: both branches equal `(7/10) G M² / R`. -/
theorem E_G_sphere_diosi_touching {G M R : ℝ} (hR : R ≠ 0) :
    E_G_sphere_diosi G M R (2 * R) = (7 / 10) * E_G_scale G M R := by
  unfold E_G_sphere_diosi
  simp only [le_refl, ↓reduceIte]
  have h2R : 2 * R ≠ 0 := mul_ne_zero (by norm_num) hR
  rw [div_self h2R]
  ring

/-- Matching of the separated-sphere branch at `d = 2R`: `(6/5 - R/(2R)) = 7/10`. -/
theorem E_G_sphere_diosi_separated_limit_at_touching {G M R : ℝ} (hR : R ≠ 0) :
    E_G_scale G M R * (6 / 5 - R / (2 * R)) = (7 / 10) * E_G_scale G M R := by
  field_simp [hR]
  ring

/-- Zero displacement gives zero self-energy. -/
theorem E_G_sphere_diosi_zero {G M R : ℝ} (hR : 0 ≤ R) :
    E_G_sphere_diosi G M R 0 = 0 := by
  unfold E_G_sphere_diosi
  have h0 : (0 : ℝ) ≤ 2 * R := by linarith
  simp [h0]

/-- Strict positivity of uniform-sphere self-energy for every positive separation `d > 0`. -/
theorem E_G_sphere_diosi_pos {G M R d : ℝ} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hd : 0 < d) :
    0 < E_G_sphere_diosi G M R d := by
  have hscale : 0 < E_G_scale G M R := by
    unfold E_G_scale; positivity
  unfold E_G_sphere_diosi
  split_ifs with hle
  · set lam := d / (2 * R)
    have hlam_pos : 0 < lam := div_pos hd (by linarith)
    have hlam_le : lam ≤ 1 := (div_le_one (by linarith)).mpr hle
    have hpoly : 0 < 2 * lam ^ 2 - (3 / 2) * lam ^ 3 + (1 / 5) * lam ^ 5 := by
      have h1 : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
      have h2 : 0 < 2 - (3 / 2) * lam + (1 / 5) * lam ^ 3 := by
        have h3 : (3 / 2) * lam ≤ 3 / 2 := by linarith
        have h4 : 0 ≤ (1 / 5) * lam ^ 3 := by positivity
        linarith
      nlinarith
    exact mul_pos hscale hpoly
  · push Not at hle
    have hRd : R / d < 1 / 2 := by
      rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hfac : 0 < 6 / 5 - R / d := by linarith
    exact mul_pos hscale hfac

/-- Exact small-displacement (`d ≤ 2R`) expansion showing leading quadratic dipole term
`(1/2) G M² d² / R³` plus higher-order overlap corrections. -/
theorem E_G_sphere_diosi_small_disp_decomp {G M R d : ℝ} (hR : R ≠ 0) (hle : d ≤ 2 * R) :
    E_G_sphere_diosi G M R d =
      (1 / 2) * G * M ^ 2 * d ^ 2 / R ^ 3
        - (3 / 16) * G * M ^ 2 * d ^ 3 / R ^ 4
        + (1 / 160) * G * M ^ 2 * d ^ 5 / R ^ 6 := by
  unfold E_G_sphere_diosi E_G_scale
  simp only [hle, ↓reduceIte]
  field_simp [hR]
  ring

/-! ## 6. Planck-Scale Collapse Identity (`m = m_Pl, d ~ l_Pl ⟹ τ_DP = t_Pl`) -/

/-- Planck mass `m_Pl = √(ℏ c / G)`. -/
def planckMass (ℏ c G : ℝ) : ℝ := √(ℏ * c / G)

/-- Planck length `l_Pl = √(ℏ G / c³)`. -/
def planckLength (ℏ c G : ℝ) : ℝ := √(ℏ * G / c ^ 3)

/-- Planck time `t_Pl = √(ℏ G / c⁵)`. -/
def planckTime (ℏ c G : ℝ) : ℝ := √(ℏ * G / c ^ 5)

/-- Planck energy `E_Pl = √(ℏ c⁵ / G)`. -/
def planckEnergy (ℏ c G : ℝ) : ℝ := √(ℏ * c ^ 5 / G)

/-- At the Planck scale (`M = m_Pl`, `R = l_Pl`), the gravitational self-energy scale
`G m_Pl² / l_Pl` equals the Planck energy `E_Pl = √(ℏ c⁵ / G)` identically. -/
theorem E_G_scale_planck {ℏ c G : ℝ} (hℏ : 0 < ℏ) (hc : 0 < c) (hG : 0 < G) :
    E_G_scale G (planckMass ℏ c G) (planckLength ℏ c G) = planckEnergy ℏ c G := by
  unfold E_G_scale planckMass planckLength planckEnergy
  rw [sq_sqrt (by positivity)]
  have h1 : 0 < G * (ℏ * c / G) := by positivity
  rw [← sqrt_sq (le_of_lt h1), ← sqrt_div (sq_nonneg _)]
  congr 1
  field_simp [ne_of_gt hℏ, ne_of_gt hc, ne_of_gt hG]

/-- **Planck-Scale Collapse Timescale Identity**:
For a Planck-mass object (`m = m_Pl`, Penrose's "flea's eye") displaced by a Planck length
(`l_Pl`), the Diósi–Penrose collapse lifetime `τ_DP = ℏ / E_G` equals the Planck time `t_Pl`
EXACTLY! -/
theorem tauDP_planck_eq_planckTime {ℏ c G : ℝ} (hℏ : 0 < ℏ) (hc : 0 < c) (hG : 0 < G) :
    tauDP ℏ (E_G_scale G (planckMass ℏ c G) (planckLength ℏ c G)) = planckTime ℏ c G := by
  rw [E_G_scale_planck hℏ hc hG]
  unfold tauDP planckEnergy planckTime
  have hnum : ℏ = √(ℏ ^ 2) := (sqrt_sq (le_of_lt hℏ)).symm
  conv_lhs => arg 1; rw [hnum]
  rw [← sqrt_div (sq_nonneg _)]
  congr 1
  field_simp [ne_of_gt hℏ, ne_of_gt hc, ne_of_gt hG]

/-- Touching Planck-mass uniform spheres (`M = m_Pl`, `R = l_Pl`, `d = 2 l_Pl`) collapse in
`(10/7) t_Pl` (Diósi convention) and `(5/7) t_Pl` (Penrose convention). -/
theorem tauDP_planck_touching_spheres {ℏ c G : ℝ} (hℏ : 0 < ℏ) (hc : 0 < c) (hG : 0 < G) :
    tauDP ℏ
        (E_G_sphere_diosi G (planckMass ℏ c G) (planckLength ℏ c G) (2 * planckLength ℏ c G)) =
      (10 / 7) * planckTime ℏ c G ∧
    tauDP ℏ
        (E_G_sphere_penrose G (planckMass ℏ c G) (planckLength ℏ c G) (2 * planckLength ℏ c G)) =
      (5 / 7) * planckTime ℏ c G := by
  have hl_pos : 0 < planckLength ℏ c G := by
    unfold planckLength; exact sqrt_pos.mpr (by positivity)
  have hl_ne : planckLength ℏ c G ≠ 0 := ne_of_gt hl_pos
  have ht := tauDP_planck_eq_planckTime hℏ hc hG
  rw [E_G_sphere_penrose, E_G_sphere_diosi_touching hl_ne]
  constructor
  · unfold tauDP at ht ⊢
    rw [← ht]
    ring
  · unfold tauDP at ht ⊢
    rw [← ht]
    ring

end PenroseLean.QuantumReality
