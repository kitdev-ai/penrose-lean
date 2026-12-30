import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Penrose's "Two Realities" & Past-Light-Cone Retrocausal EPR

This module formalizes Penrose's bifurcation between **Classical Reality** (single-copy
non-disturbing state ascertainment) and **Quantum Reality** (Einstein's non-disturbing
projective confirmation criterion), together with his 2-party EPR singlet past-light-cone
retrocausal consistency argument (Penrose 2016, 2022, 2026):

1. **No-Single-Copy-Ascertainment Theorem** (`no_single_copy_ascertainment`,
   `no_universal_single_copy_ascertainment_of_two_le`):
   No projective measurement (PVM) can distinguish two non-orthogonal pure states
   (`⟨ψ₁|ψ₂⟩ ≠ 0`) with certainty and zero disturbance; for every `d ≥ 2`, there exist
   distinct unit rays with `0 < |⟨ψ₁|ψ₂⟩| < 1` that cannot be ascertained on a single copy.
2. **Einstein Confirmation Theorem** (`einstein_confirmation_theorem`):
   For every unit ray `|ψ⟩`, the rank-1 projector `P_ψ = |ψ⟩⟨ψ|` forms a valid 2-outcome
   PVM `{P_ψ, I - P_ψ}` that confirms `|ψ⟩` with probability `1` and zero disturbance,
   rejects every `|φ⟩ ⊥ |ψ⟩` with probability `0` and zero disturbance, and yields Born
   confirmation probability `|⟨ψ|φ⟩|²` on arbitrary states `|φ⟩`.
3. **2-Party EPR Singlet Born Probabilities** (`epr_singlet_born_joint_prob`):
   For `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2` and arbitrary Bloch directions `n_A, n_B ∈ S²`,
   `P(a, b | n_A, n_B) = (1 - a b (n_A · n_B)) / 4`.
4. **Past-Light-Cone Retrocausal Consistency** (`epr_past_light_cone_retrocausal_consistency`):
   Both Lorentz orderings (Alice collapses first, retroactively assigning the pure ray
   `|-a · n_A⟩` along Bob's past-cone worldline `O → M_B`; or Bob collapses first,
   retroactively assigning `|-b · n_B⟩` along `O → M_A`) assign pure rank-1 single-qubit
   states of purity `1` and yield the **identical** joint probability distribution.
5. **Strict No-Signaling** (`epr_strict_no_signaling`):
   Bob's marginal probability `P(b | n_A, n_B) = 1/2` is strictly independent of Alice's
   measurement axis `n_A` (and symmetrically for Alice's marginal).
-/

noncomputable section

namespace PenroseLean.QuantumReality

open Matrix Complex Real

/-! ## 1. Finite-Dimensional Quantum States, Projectors, and PVMs -/

/-- Hermitian inner product `⟨ψ | φ⟩ = ∑_i conj(ψ i) * φ i` on `ι → ℂ`. -/
def qInner {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) : ℂ :=
  ∑ i, star (ψ i) * φ i

/-- A vector `ψ : ι → ℂ` is a normalized pure quantum state iff `⟨ψ | ψ⟩ = 1`. -/
def IsUnitState {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  qInner ψ ψ = 1

/-- Born transition probability `|⟨ψ | φ⟩|²`. -/
def bornProb {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) : ℝ :=
  ‖qInner ψ φ‖ ^ 2

/-- Rank-1 outer-product projector `|ψ⟩⟨ψ|` associated with a ray `ψ`. -/
def rayProj {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Adjoint identity for `qInner`: `⟨A ψ | φ⟩ = ⟨ψ | Aᴴ φ⟩`. -/
theorem qInner_mulVec_left {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (ψ φ : ι → ℂ) :
    qInner (A *ᵥ ψ) φ = qInner ψ (Aᴴ *ᵥ φ) := by
  unfold qInner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem qInner_zero_right {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    qInner ψ 0 = 0 := by
  unfold qInner
  simp

/-- Action of a rank-1 outer product `|ψ⟩⟨ψ|` on any vector `φ`: `(|ψ⟩⟨ψ|) φ = ⟨ψ | φ⟩ • ψ`. -/
theorem rayProj_mulVec {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) :
    rayProj ψ *ᵥ φ = qInner ψ φ • ψ := by
  ext i
  simp only [rayProj, qInner, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rayProj_isHermitian {ι : Type*} (ψ : ι → ℂ) : (rayProj ψ).IsHermitian := by
  ext i j
  simp [rayProj, Matrix.conjTranspose_apply, mul_comm]

theorem rayProj_idem {ι : Type*} [Fintype ι] {ψ : ι → ℂ} (hψ : IsUnitState ψ) :
    rayProj ψ * rayProj ψ = rayProj ψ := by
  ext i j
  simp only [Matrix.mul_apply, rayProj, Matrix.of_apply]
  have hsum : ∑ k : ι, ψ i * star (ψ k) * (ψ k * star (ψ j)) =
      (ψ i * star (ψ j)) * qInner ψ ψ := by
    unfold qInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum, hψ, mul_one]

/-- A finite-outcome Projection-Valued Measurement (PVM) on `ℂ^d`. -/
structure PVM (d : ℕ) (O : Type*) [Fintype O] [DecidableEq O] where
  proj : O → Matrix (Fin d) (Fin d) ℂ
  herm : ∀ o, (proj o).IsHermitian
  idem : ∀ o, proj o * proj o = proj o
  orth : ∀ o₁ o₂, o₁ ≠ o₂ → proj o₁ * proj o₂ = 0
  complete : ∑ o, proj o = 1

/-! ## 2. Classical Reality (`IsAscertainable`) vs. Quantum Reality (`EinsteinConfirmable`) -/

/-- Classical-reality distinguishability (single-copy non-disturbing ascertainment):
two pure states `ψ₁, ψ₂` are jointly ascertainable if a single PVM outputs distinct outcomes
`o₁ ≠ o₂` with certainty and zero disturbance on `ψ₁` and `ψ₂`. -/
def IsAscertainablePair {d : ℕ} (ψ₁ ψ₂ : Fin d → ℂ) : Prop :=
  ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (M : PVM d O) (o₁ o₂ : O),
    o₁ ≠ o₂ ∧ M.proj o₁ *ᵥ ψ₁ = ψ₁ ∧ M.proj o₂ *ᵥ ψ₂ = ψ₂

/-- **No-Single-Copy-Ascertainment Theorem**:
No projective measurement can ascertain two non-orthogonal pure states (`⟨ψ₁ | ψ₂⟩ ≠ 0`)
with certainty and zero disturbance. -/
theorem no_single_copy_ascertainment {d : ℕ} {ψ₁ ψ₂ : Fin d → ℂ}
    (hnonorth : qInner ψ₁ ψ₂ ≠ 0) :
    ¬ IsAscertainablePair ψ₁ ψ₂ := by
  rintro ⟨O, _, _, M, o₁, o₂, hne, h1, h2⟩
  apply hnonorth
  calc qInner ψ₁ ψ₂
      = qInner (M.proj o₁ *ᵥ ψ₁) (M.proj o₂ *ᵥ ψ₂) := by rw [h1, h2]
    _ = qInner ψ₁ ((M.proj o₁)ᴴ *ᵥ (M.proj o₂ *ᵥ ψ₂)) := qInner_mulVec_left _ _ _
    _ = qInner ψ₁ ((M.proj o₁ * M.proj o₂) *ᵥ ψ₂) := by rw [(M.herm o₁).eq, Matrix.mulVec_mulVec]
    _ = qInner ψ₁ 0 := by rw [M.orth o₁ o₂ hne, Matrix.zero_mulVec]
    _ = 0 := qInner_zero_right ψ₁

/-- For every Hilbert-space dimension `d ≥ 2`, there exist two unit states with
`0 < |⟨ψ₁|ψ₂⟩| < 1` (explicitly `|0⟩` and `(|0⟩ + |1⟩)/√2`) that cannot be ascertained on
a single copy — proving quantum rays do not satisfy Penrose's Classical Reality criterion. -/
theorem no_universal_single_copy_ascertainment_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ ψ₁ ψ₂ : Fin d → ℂ,
      IsUnitState ψ₁ ∧ IsUnitState ψ₂ ∧
      0 < ‖qInner ψ₁ ψ₂‖ ∧ ‖qInner ψ₁ ψ₂‖ < 1 ∧
      ¬ IsAscertainablePair ψ₁ ψ₂ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let ψ₁ : Fin d → ℂ := fun i => if i = i0 then 1 else 0
  let s : ℂ := ((1 / √2 : ℝ) : ℂ)
  let ψ₂ : Fin d → ℂ := fun i => if i = i0 then s else if i = i1 then s else 0
  have hs_sq : star s * s = (1 / 2 : ℂ) := by
    simp only [s, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    have h2 : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
      have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [h2]
    norm_num
  have hψ₁ : IsUnitState ψ₁ := by
    unfold IsUnitState qInner
    simp [ψ₁]
  have hψ₂ : IsUnitState ψ₂ := by
    unfold IsUnitState qInner
    have hterm : ∀ i : Fin d, star (ψ₂ i) * ψ₂ i =
        (if i = i0 then (1 / 2 : ℂ) else 0) + (if i = i1 then (1 / 2 : ℂ) else 0) := by
      intro i
      by_cases hi0 : i = i0
      · subst hi0; simpa [ψ₂, h01] using hs_sq
      · by_cases hi1 : i = i1
        · subst hi1; simpa [ψ₂, hi0] using hs_sq
        · simp [ψ₂, hi0, hi1]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
    simp
    ring
  have hinner : qInner ψ₁ ψ₂ = s := by
    unfold qInner
    have hterm : ∀ i : Fin d, star (ψ₁ i) * ψ₂ i = if i = i0 then s else 0 := by
      intro i
      by_cases hi0 : i = i0
      · subst hi0; simp [ψ₁, ψ₂]
      · simp [ψ₁, hi0]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp
  have hnorm : ‖qInner ψ₁ ψ₂‖ = 1 / √2 := by
    rw [hinner]
    simp only [s, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)))
  have hpos : 0 < ‖qInner ψ₁ ψ₂‖ := by
    rw [hnorm]; positivity
  have hlt1 : ‖qInner ψ₁ ψ₂‖ < 1 := by
    rw [hnorm, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have h1lt2 : (1 : ℝ) < 2 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) h1lt2
  refine ⟨ψ₁, ψ₂, hψ₁, hψ₂, hpos, hlt1, no_single_copy_ascertainment ?_⟩
  exact norm_pos_iff.mp hpos

/-- The 2-outcome Einstein confirmation PVM `{P_ψ, I - P_ψ}` associated with a unit ray `|ψ⟩`. -/
def einsteinPVM {d : ℕ} {ψ : Fin d → ℂ} (hψ : IsUnitState ψ) : PVM d Bool where
  proj b := if b then rayProj ψ else 1 - rayProj ψ
  herm b := by
    cases b
    · simpa using (Matrix.isHermitian_one (n := Fin d) (α := ℂ)).sub (rayProj_isHermitian ψ)
    · simpa using rayProj_isHermitian ψ
  idem b := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
        rayProj_idem hψ]
      abel
    · simpa using rayProj_idem hψ
  orth o₁ o₂ hne := by
    cases o₁ <;> cases o₂
    · exact absurd rfl hne
    · simp [sub_mul, rayProj_idem hψ]
    · simp [mul_sub, rayProj_idem hψ]
    · exact absurd rfl hne
  complete := by
    simp

/-- **Einstein Confirmation Theorem (Penrose's Quantum Reality Criterion)**:
For every unit ray `|ψ⟩`, the rank-1 projector `P_ψ = |ψ⟩⟨ψ|`:
1. confirms `|ψ⟩` with probability `1` and zero disturbance (`P_ψ |ψ⟩ = |ψ⟩`);
2. rejects every orthogonal state `|φ⟩ ⊥ |ψ⟩` with probability `0` and zero disturbance;
3. yields Born confirmation probability `⟨φ | P_ψ | φ⟩ = |⟨ψ | φ⟩|²` on any state `|φ⟩`. -/
theorem einstein_confirmation_theorem {d : ℕ} {ψ : Fin d → ℂ} (hψ : IsUnitState ψ) :
    (einsteinPVM hψ).proj true *ᵥ ψ = ψ ∧
    qInner ψ ((einsteinPVM hψ).proj true *ᵥ ψ) = 1 ∧
    (∀ φ : Fin d → ℂ, qInner ψ φ = 0 →
      (einsteinPVM hψ).proj true *ᵥ φ = 0 ∧ (einsteinPVM hψ).proj false *ᵥ φ = φ) ∧
    (∀ φ : Fin d → ℂ,
      qInner φ ((einsteinPVM hψ).proj true *ᵥ φ) = ((bornProb ψ φ : ℝ) : ℂ)) := by
  have hψ' : qInner ψ ψ = 1 := hψ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [einsteinPVM, rayProj_mulVec, hψ']
  · simp [einsteinPVM, rayProj_mulVec, hψ']
  · intro φ horth
    constructor
    · simp [einsteinPVM, rayProj_mulVec, horth]
    · simp [einsteinPVM, Matrix.sub_mulVec, Matrix.one_mulVec, rayProj_mulVec, horth]
  · intro φ
    simp only [einsteinPVM, ↓reduceIte, rayProj_mulVec]
    unfold qInner bornProb
    have hsmul : ∑ i : Fin d, star (φ i) * ((∑ j, star (ψ j) * φ j) • ψ) i =
        (∑ j, star (ψ j) * φ j) * ∑ i, star (φ i) * ψ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    have hconj : ∑ i : Fin d, star (φ i) * ψ i = starRingEnd ℂ (∑ i : Fin d, star (ψ i) * φ i) := by
      simp [map_sum, mul_comm]
    rw [hconj, Complex.mul_conj']
    push_cast
    rfl

/-! ## 3. Pauli Matrices, Bloch Spin Projectors, and 2-Qubit Kronecker Product -/

/-- A 3D Bloch direction `(nx, ny, nz)`. -/
abbrev BlochVec := ℝ × ℝ × ℝ

/-- Unit sphere condition `nx² + ny² + nz² = 1`. -/
def IsUnitBloch (n : BlochVec) : Prop :=
  n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1

/-- Euclidean inner product on the Bloch sphere. -/
def blochDot (n m : BlochVec) : ℝ :=
  n.1 * m.1 + n.2.1 * m.2.1 + n.2.2 * m.2.2

/-- Pauli `σ_x`, `σ_y`, `σ_z` matrices. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Spin observable `n · σ` along Bloch direction `n`. -/
def spinMat (n : BlochVec) : Matrix (Fin 2) (Fin 2) ℂ :=
  (n.1 : ℂ) • pauliX + (n.2.1 : ℂ) • pauliY + (n.2.2 : ℂ) • pauliZ

/-- Spin-1/2 eigenprojector `P(n, s) = (1/2) (I + s (n · σ))` for outcome `s ∈ {-1, +1}`. -/
def spinProj (n : BlochVec) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • spinMat n)

/-- Two-qubit Kronecker product `A ⊗ B` on `Fin 2 × Fin 2`. -/
def kronMat (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

theorem spinProj_isHermitian (n : BlochVec) (s : ℝ) : (spinProj n s).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinProj, spinMat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply] <;> ring

theorem spinProj_idem {n : BlochVec} {s : ℝ} (hn : IsUnitBloch n) (hs : s ^ 2 = 1) :
    spinProj n s * spinProj n s = spinProj n s := by
  have hnC : (n.1 : ℂ) ^ 2 + (n.2.1 : ℂ) ^ 2 + (n.2.2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast hn
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinProj, spinMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination
      (1 / 4 : ℂ) * (s : ℂ) ^ 2 * hnC + (1 / 4 : ℂ) * hsC -
        (1 / 4 : ℂ) * (s : ℂ) ^ 2 * (n.2.1 : ℂ) ^ 2 * hI2
  · ring
  · ring
  · linear_combination
      (1 / 4 : ℂ) * (s : ℂ) ^ 2 * hnC + (1 / 4 : ℂ) * hsC -
        (1 / 4 : ℂ) * (s : ℂ) ^ 2 * (n.2.1 : ℂ) ^ 2 * hI2

theorem spinProj_complete (n : BlochVec) :
    spinProj n 1 + spinProj n (-1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinProj, spinMat, pauliX, pauliY, pauliZ] <;> ring

/-- Exact Hilbert–Schmidt overlap between two spin-1/2 eigenprojectors:
`Tr(P(n, a) * P(m, b)) = (1 + a b (n · m)) / 2`. -/
theorem trace_spinProj_mul_spinProj (n m : BlochVec) (a b : ℝ) :
    Matrix.trace (spinProj n a * spinProj m b) =
      (((1 + a * b * blochDot n m) / 2 : ℝ) : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    spinProj, spinMat, pauliX, pauliY, pauliZ, blochDot,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  push_cast
  linear_combination -(1 / 2 : ℂ) * (a : ℂ) * (b : ℂ) * (n.2.1 : ℂ) * (m.2.1 : ℂ) * hI2

/-- Purity of a single-qubit spin projector: for `n ∈ S²` and `s² = 1`, `Tr(P(n, s)²) = 1`. -/
theorem spinProj_purity_one {n : BlochVec} {s : ℝ} (hn : IsUnitBloch n) (hs : s ^ 2 = 1) :
    Matrix.trace (spinProj n s * spinProj n s) = 1 := by
  rw [trace_spinProj_mul_spinProj]
  have hdot : blochDot n n = 1 := by
    unfold blochDot; unfold IsUnitBloch at hn; linarith
  rw [hdot]
  have : (1 + s * s * 1) / 2 = 1 := by nlinarith
  rw [this]
  norm_num

/-! ## 4. 2-Party EPR Singlet, Past-Light-Cone Consistency & Strict No-Signaling -/

/-- The 2-qubit EPR singlet state `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2` on `Fin 2 × Fin 2 → ℂ`. -/
def singlet : (Fin 2 × Fin 2) → ℂ
  | (0, 1) => ((1 / √2 : ℝ) : ℂ)
  | (1, 0) => ((-(1 / √2) : ℝ) : ℂ)
  | _ => 0

theorem singlet_isUnitState : IsUnitState singlet := by
  unfold IsUnitState qInner
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, singlet, Complex.star_def, Complex.conj_ofReal,
    map_zero, mul_zero, add_zero, zero_add]
  have h2C : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    have hsq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hne : ((√2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    field_simp [hne]
    simpa [sq] using hsq.symm
  push_cast
  linear_combination 2 * h2C

/-- Quantum joint Born probability `P(a, b | n_A, n_B)` on the EPR singlet `|Ψ⁻⟩`. -/
def eprJointProb (nA nB : BlochVec) (a b : ℝ) : ℝ :=
  (qInner singlet (kronMat (spinProj nA a) (spinProj nB b) *ᵥ singlet)).re

/-- **EPR Singlet Exact Born Joint Probability Theorem**:
`⟨Ψ⁻ | P(n_A, a) ⊗ P(n_B, b) | Ψ⁻⟩ = (1 - a b (n_A · n_B)) / 4`. -/
theorem epr_singlet_born_joint_prob_complex (nA nB : BlochVec) (a b : ℝ) :
    qInner singlet (kronMat (spinProj nA a) (spinProj nB b) *ᵥ singlet) =
      (((1 - a * b * blochDot nA nB) / 4 : ℝ) : ℂ) := by
  have hsq2 : (((√2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    have hsq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hne : ((√2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    field_simp [hne]
    simpa [sq] using hsq.symm
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold qInner
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    kronMat, Matrix.of_apply, singlet, spinProj, spinMat, pauliX, pauliY, pauliZ, blochDot,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal, map_zero,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    mul_zero, add_zero, zero_add]
  push_cast
  linear_combination
    ((1 / 2 : ℂ) - (1 / 2 : ℂ) * (a : ℂ) * (b : ℂ) *
        ((nA.1 : ℂ) * (nB.1 : ℂ) + (nA.2.1 : ℂ) * (nB.2.1 : ℂ) + (nA.2.2 : ℂ) * (nB.2.2 : ℂ))) *
      hsq2 +
    (1 / 2 : ℂ) * (((√2 : ℝ) : ℂ)⁻¹) ^ 2 * (a : ℂ) * (b : ℂ) * (nA.2.1 : ℂ) * (nB.2.1 : ℂ) * hI2

theorem epr_singlet_born_joint_prob (nA nB : BlochVec) (a b : ℝ) :
    eprJointProb nA nB a b = (1 - a * b * blochDot nA nB) / 4 := by
  unfold eprJointProb
  rw [epr_singlet_born_joint_prob_complex, Complex.ofReal_re]

/-- Penrose's past-light-cone retroactively assigned pure single-qubit state on Bob's worldline
`O → M_B` given Alice's outcome `(n_A, a)` at `M_A`: the opposite spin projector `P(n_A, -a)`. -/
def retroWingState (n : BlochVec) (outcome : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinProj n (-outcome)

/-- Alice-first past-light-cone joint probability:
Alice obtains `(n_A, a)` with marginal `1/2`, propagates `|-a · n_A⟩` back along `∂⁻J⁻(M_A)`
to vertex `O` and forward along `O → M_B`, where Bob applies Einstein confirmation `P(n_B, b)`. -/
def aliceFirstPLCProb (nA nB : BlochVec) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (spinProj nB b * retroWingState nA a)).re

/-- Bob-first past-light-cone joint probability (reversed Lorentz time ordering). -/
def bobFirstPLCProb (nA nB : BlochVec) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (spinProj nA a * retroWingState nB b)).re

/-- **Past-Light-Cone Retrocausal Consistency Theorem (2-Party EPR Singlet)**:
1. Each retroactively propagated single-wing state `retroWingState n a` is a **pure**
   rank-1 quantum reality ray (idempotent, purity `Tr(ρ²) = 1`).
2. Both Lorentz time orderings (`aliceFirstPLCProb` and `bobFirstPLCProb`) yield the
   **identical** joint probability distribution, matching exact quantum Born probabilities
   `eprJointProb nA nB a b = (1 - a b (n_A · n_B)) / 4`. -/
theorem epr_past_light_cone_retrocausal_consistency
    {nA nB : BlochVec} {a b : ℝ}
    (hnA : IsUnitBloch nA) (hnB : IsUnitBloch nB) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Matrix.trace (retroWingState nA a * retroWingState nA a) = 1 ∧
    Matrix.trace (retroWingState nB b * retroWingState nB b) = 1 ∧
    aliceFirstPLCProb nA nB a b = eprJointProb nA nB a b ∧
    bobFirstPLCProb nA nB a b = eprJointProb nA nB a b ∧
    aliceFirstPLCProb nA nB a b = bobFirstPLCProb nA nB a b := by
  have ha' : (-a) ^ 2 = 1 := by nlinarith
  have hb' : (-b) ^ 2 = 1 := by nlinarith
  have hAF : aliceFirstPLCProb nA nB a b = eprJointProb nA nB a b := by
    unfold aliceFirstPLCProb retroWingState
    rw [trace_spinProj_mul_spinProj, Complex.ofReal_re, epr_singlet_born_joint_prob]
    unfold blochDot
    ring
  have hBF : bobFirstPLCProb nA nB a b = eprJointProb nA nB a b := by
    unfold bobFirstPLCProb retroWingState
    rw [trace_spinProj_mul_spinProj, Complex.ofReal_re, epr_singlet_born_joint_prob]
    unfold blochDot
    ring
  exact ⟨spinProj_purity_one hnA ha', spinProj_purity_one hnB hb', hAF, hBF, hAF.trans hBF.symm⟩

/-- **Strict No-Signaling Theorem for 2-Party EPR**:
Bob's marginal probability `P(b | n_A, n_B)` is identically `1/2`, strictly independent of
Alice's measurement axis `n_A` (and symmetrically for Alice's marginal). -/
theorem epr_strict_no_signaling (nA nB : BlochVec) (a b : ℝ) :
    eprJointProb nA nB 1 b + eprJointProb nA nB (-1) b = 1 / 2 ∧
    eprJointProb nA nB a 1 + eprJointProb nA nB a (-1) = 1 / 2 := by
  simp only [epr_singlet_born_joint_prob]
  constructor <;> ring

end PenroseLean.QuantumReality
