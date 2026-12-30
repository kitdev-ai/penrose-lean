import PenroseLean.QuantumReality.TwoRealitiesAndEPR

/-!
# GHZ & Hardy Obstructions to Single-Cone Pure-Ray Quantum Reality

This module proves two sharp structural obstructions to Penrose's (2022, 2026) past-light-cone
single-ray Quantum Reality picture:

1. **Theorem A — 3-Party GHZ Single-Cone Pure-Ray Breakdown**:
   For `|GHZ⟩ = (|000⟩ + |111⟩) / √2` on `ℂ⁸`:
   * **Reduced-State Mixedness Obstruction** (`ghz_cond_reduced_maximally_mixed`,
     `ghz_cond_no_single_qubit_pure_ray`): After Alice measures `X` and obtains `|+⟩` or `|-⟩`,
     the conditional 2-qubit state on `(B, C)` is a maximally entangled Bell state `|Φ±⟩` whose
     1-qubit reduced density matrices on `B` and `C` are **maximally mixed** (`(1/2) I₂`,
     purity `1/2 < 1`). Hence NO pure single-qubit Einstein-confirmable ray exists to propagate
     along `O → M_B` or `O → M_C` from Alice's past light cone alone!
   * **GHZ Algebraic Contextuality Obstruction** (`ghz_eigenvalues`,
     `ghz_no_deterministic_single_wing_assignment`): `|GHZ⟩` is an exact simultaneous eigenstate
     of `X⊗Y⊗Y` (`-1`), `Y⊗X⊗Y` (`-1`), `Y⊗Y⊗X` (`-1`), and `X⊗X⊗X` (`+1`), and NO assignment
     of deterministic single-wing spin values `v_A, v_B, v_C : {X, Y} → ℤ` can simultaneously
     satisfy all four equations.

2. **Theorem B — 2-Party Hardy's Paradox & Myrvold Relativistic No-Go Theorem**:
   For the exact 2-qubit Hardy state `|ψ_H⟩ = (|00⟩ + |01⟩ + |10⟩) / √3` with measurement bases
   `A₀ = B₀ = {|0⟩, |1⟩}` and `A₁ = B₁ = {|+⟩, |-⟩}`:
   * **All Four Exact Hardy Conditions** (`hardy_four_conditions`):
     - `P(A₁ = 1, B₁ = 1) = 1/12 > 0`,
     - `P(A₁ = 1, B₀ = 0) = 0` (`A₁ = 1 ⟹ B₀ = 1` with certainty),
     - `P(A₀ = 0, B₁ = 1) = 0` (`B₁ = 1 ⟹ A₀ = 1` with certainty),
     - `P(A₀ = 1, B₀ = 1) = 0` (`A₀ = 1` and `B₀ = 1` NEVER co-occur).
   * **Myrvold Relativistic No-Go Theorem** (`myrvold_lorentz_invariant_single_wing_nogo`):
     No Lorentz-invariant single-wing pre-measurement pure-ray assignment obeying Einstein's
     confirmation criterion across boosted frames (`Frame_AB` and `Frame_BA`) can be consistent
     with the Hardy state (`LorentzSingleWingHardyModel → False`). Even for 2 parties,
     Penrose's past-light-cone picture must be upgraded from single-particle worldline rays to
     a joint two-time / multi-flash ontology.
-/

noncomputable section

namespace PenroseLean.QuantumReality

open Matrix Complex Real

/-! ## 1. Standard Single-Qubit Basis States & Helper Identities -/

/-- Computational basis states `|0⟩` and `|1⟩` on `Fin 2 → ℂ`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]
def ket1 : Fin 2 → ℂ := ![0, 1]

/-- Hadamard / `X`-eigenbasis states `|+⟩ = (|0⟩ + |1⟩)/√2` and `|-⟩ = (|0⟩ - |1⟩)/√2`. -/
def ketPlus : Fin 2 → ℂ := ![((1 / √2 : ℝ) : ℂ), ((1 / √2 : ℝ) : ℂ)]
def ketMinus : Fin 2 → ℂ := ![((1 / √2 : ℝ) : ℂ), ((-(1 / √2) : ℝ) : ℂ)]

/-- Product of two single-qubit states `|u⟩ ⊗ |v⟩` on `Fin 2 × Fin 2 → ℂ`. -/
def prodState (u v : Fin 2 → ℂ) : (Fin 2 × Fin 2) → ℂ :=
  fun p => u p.1 * v p.2

/-- Exact factorization of inner products on product states:
`⟨u₁ ⊗ v₁ | u₂ ⊗ v₂⟩ = ⟨u₁ | u₂⟩ * ⟨v₁ | v₂⟩`. -/
theorem qInner_prodState (u₁ v₁ u₂ v₂ : Fin 2 → ℂ) :
    qInner (prodState u₁ v₁) (prodState u₂ v₂) = qInner u₁ u₂ * qInner v₁ v₂ := by
  unfold qInner prodState
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, star_mul']
  ring

/-- Exact factorization of Born probabilities on product states. -/
theorem bornProb_prodState (u₁ v₁ u₂ v₂ : Fin 2 → ℂ) :
    bornProb (prodState u₁ v₁) (prodState u₂ v₂) = bornProb u₁ u₂ * bornProb v₁ v₂ := by
  unfold bornProb
  rw [qInner_prodState, norm_mul, mul_pow]

/-- Algebraic helper: `((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 1/2`. -/
private lemma inv_sqrt2_sq_complex : (((√2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  have hsq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  field_simp [hne]
  simpa [sq] using hsq.symm

/-- Algebraic helper: `((√3 : ℝ) : ℂ)⁻¹ ^ 2 = 1/3`. -/
private lemma inv_sqrt3_sq_complex : (((√3 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 3 : ℂ) := by
  have hsq : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : ((√3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  field_simp [hne]
  simpa [sq] using hsq.symm

/-! ## 2. Theorem A: 3-Party GHZ Single-Cone Pure-Ray Breakdown -/

/-- The 3-qubit GHZ state `|GHZ⟩ = (|000⟩ + |111⟩) / √2` on `Fin 2 × Fin 2 × Fin 2 → ℂ`. -/
def ghzState : (Fin 2 × Fin 2 × Fin 2) → ℂ
  | (0, 0, 0) => ((1 / √2 : ℝ) : ℂ)
  | (1, 1, 1) => ((1 / √2 : ℝ) : ℂ)
  | _ => 0

theorem ghzState_isUnitState : IsUnitState ghzState := by
  unfold IsUnitState qInner
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ghzState,
    Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, add_zero, zero_add]
  push_cast
  linear_combination 2 * inv_sqrt2_sq_complex

/-- Normalized conditional 2-qubit state on `(B, C)` after Alice measures `X` and obtains
`|+⟩` (`s = true`, yielding `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`) or `|-⟩` (`s = false`, yielding
`|Φ⁻⟩ = (|00⟩ - |11⟩)/√2`). -/
def ghzCondBC (s : Bool) : (Fin 2 × Fin 2) → ℂ :=
  fun bc =>
    let braA := if s then ketPlus else ketMinus
    ((√2 : ℝ) : ℂ) * (star (braA 0) * ghzState (0, bc.1, bc.2) +
      star (braA 1) * ghzState (1, bc.1, bc.2))

/-- 1-qubit reduced density matrix on subsystem `B` (`ρ_B = Tr_C(|ψ⟩⟨ψ|)`) for a 2-qubit
pure state `ψ : Fin 2 × Fin 2 → ℂ`. -/
def partialTraceC (ψ : (Fin 2 × Fin 2) → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b₁ b₂ => ∑ c : Fin 2, ψ (b₁, c) * star (ψ (b₂, c))

/-- 1-qubit reduced density matrix on subsystem `C` (`ρ_C = Tr_B(|ψ⟩⟨ψ|)`) for a 2-qubit
pure state `ψ : Fin 2 × Fin 2 → ℂ`. -/
def partialTraceB (ψ : (Fin 2 × Fin 2) → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun c₁ c₂ => ∑ b : Fin 2, ψ (b, c₁) * star (ψ (b, c₂))

/-- Explicit simplification of Alice's `X`-measurement conditional state on `(B, C)` to the
maximally entangled Bell states `|Φ±⟩`. -/
theorem ghzCondBC_apply (s : Bool) (b c : Fin 2) :
    ghzCondBC s (b, c) =
      if b = 0 ∧ c = 0 then ((1 / √2 : ℝ) : ℂ)
      else if b = 1 ∧ c = 1 then (if s then ((1 / √2 : ℝ) : ℂ) else ((-(1 / √2) : ℝ) : ℂ))
      else 0 := by
  cases s <;> fin_cases b <;> fin_cases c <;>
    simp [ghzCondBC, ketPlus, ketMinus, ghzState, Complex.conj_ofReal]

/-- **Theorem A1 (GHZ Reduced-State Mixedness Obstruction)**:
After Alice measures `X` on `|GHZ⟩` (obtaining either `|+⟩` or `|-⟩`), the 1-qubit reduced
density matrices on BOTH `B` and `C` are **maximally mixed** (`(1/2) I₂`), with purity
`Tr(ρ²) = 1/2 < 1`. -/
theorem ghz_cond_reduced_maximally_mixed (s : Bool) :
    partialTraceC (ghzCondBC s) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    partialTraceB (ghzCondBC s) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    Matrix.trace (partialTraceC (ghzCondBC s) * partialTraceC (ghzCondBC s)) = (1 / 2 : ℂ) ∧
    Matrix.trace (partialTraceB (ghzCondBC s) * partialTraceB (ghzCondBC s)) = (1 / 2 : ℂ) := by
  have hB : partialTraceC (ghzCondBC s) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    cases s <;> fin_cases i <;> fin_cases j <;>
      simp [partialTraceC, Fin.sum_univ_two, ghzCondBC_apply, Complex.conj_ofReal] <;>
      linear_combination inv_sqrt2_sq_complex
  have hC : partialTraceB (ghzCondBC s) = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    cases s <;> fin_cases i <;> fin_cases j <;>
      simp [partialTraceB, Fin.sum_univ_two, ghzCondBC_apply, Complex.conj_ofReal] <;>
      linear_combination inv_sqrt2_sq_complex
  have hpur : Matrix.trace (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = (1 / 2 : ℂ) := by
    simp [Matrix.trace, Matrix.diag]
  exact ⟨hB, hC, by rw [hB, hpur], by rw [hC, hpur]⟩

/-- **No Single-Qubit Pure Ray Propagates from Alice's Past Light Cone on GHZ**:
There exists NO single-qubit pure state `ψ : Fin 2 → ℂ` whose rank-1 projector `|ψ⟩⟨ψ|` equals
the conditional reduced state `ρ_B` (or `ρ_C`) after Alice's `X`-measurement! -/
theorem ghz_cond_no_single_qubit_pure_ray (s : Bool) :
    (¬ ∃ ψ : Fin 2 → ℂ, rayProj ψ = partialTraceC (ghzCondBC s)) ∧
    (¬ ∃ ψ : Fin 2 → ℂ, rayProj ψ = partialTraceB (ghzCondBC s)) := by
  have hnot : ¬ ∃ ψ : Fin 2 → ℂ, rayProj ψ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨ψ, hψ⟩
    have h00 := congr_fun (congr_fun hψ 0) 0
    have h11 := congr_fun (congr_fun hψ 1) 1
    have h01 := congr_fun (congr_fun hψ 0) 1
    have h00' : ψ 0 * star (ψ 0) = (1 / 2 : ℂ) := by
      simpa [rayProj] using h00
    have h11' : ψ 1 * star (ψ 1) = (1 / 2 : ℂ) := by
      simpa [rayProj] using h11
    have h01' : ψ 0 * star (ψ 1) = 0 := by
      simpa [rayProj] using h01
    rcases mul_eq_zero.mp h01' with h0 | h1
    · rw [h0, zero_mul] at h00'
      norm_num at h00'
    · have h10 : ψ 1 = 0 := star_eq_zero.mp h1
      rw [h10, zero_mul] at h11'
      norm_num at h11'
  have ⟨hB, hC, _, _⟩ := ghz_cond_reduced_maximally_mixed s
  exact ⟨by rwa [hB], by rwa [hC]⟩

/-- 3-qubit Kronecker product `A ⊗ B ⊗ C` on `Fin 2 × Fin 2 × Fin 2`. -/
def kronMat3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2

/-- **Theorem A2a (Exact GHZ Simultaneous Eigenvalues)**:
`|GHZ⟩` is an exact simultaneous eigenstate of `X⊗Y⊗Y` (`-1`), `Y⊗X⊗Y` (`-1`),
`Y⊗Y⊗X` (`-1`), and `X⊗X⊗X` (`+1`). -/
theorem ghz_eigenvalues :
    kronMat3 pauliX pauliY pauliY *ᵥ ghzState = -ghzState ∧
    kronMat3 pauliY pauliX pauliY *ᵥ ghzState = -ghzState ∧
    kronMat3 pauliY pauliY pauliX *ᵥ ghzState = -ghzState ∧
    kronMat3 pauliX pauliX pauliX *ᵥ ghzState = ghzState := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [kronMat3, pauliX, pauliY, ghzState, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · ext ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [kronMat3, pauliX, pauliY, ghzState, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · ext ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [kronMat3, pauliX, pauliY, ghzState, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]
  · ext ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [kronMat3, pauliX, ghzState, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two]

/-- **Theorem A2b (GHZ Algebraic Contextuality Obstruction)**:
NO assignment of deterministic single-wing Einstein-confirmable spin values
`vA, vB, vC : Bool → ℤ` (`true` = `X`, `false` = `Y`) can simultaneously satisfy all four
GHZ eigenvalue constraints (`(-1)(-1)(-1)(+1) = -1 ≠ +1`). -/
theorem ghz_no_deterministic_single_wing_assignment :
    ¬ ∃ (vA vB vC : Bool → ℤ),
      vA true * vB false * vC false = -1 ∧
      vA false * vB true * vC false = -1 ∧
      vA false * vB false * vC true = -1 ∧
      vA true * vB true * vC true = 1 := by
  rintro ⟨vA, vB, vC, h1, h2, h3, h4⟩
  have hprod :
      (vA true * vA false * vB true * vB false * vC true * vC false) ^ 2 = -1 := by
    calc (vA true * vA false * vB true * vB false * vC true * vC false) ^ 2
        = (vA true * vB false * vC false) *
          (vA false * vB true * vC false) *
          (vA false * vB false * vC true) *
          (vA true * vB true * vC true) := by ring
      _ = (-1) * (-1) * (-1) * 1 := by rw [h1, h2, h3, h4]
      _ = -1 := by norm_num
  have hnonneg : (0 : ℤ) ≤ (vA true * vA false * vB true * vB false * vC true * vC false) ^ 2 :=
    sq_nonneg _
  omega

/-! ## 3. Theorem B: 2-Party Hardy's Paradox & Myrvold Relativistic No-Go Theorem -/

/-- Exact 2-qubit Hardy state `|ψ_H⟩ = (|00⟩ + |01⟩ + |10⟩) / √3` on `Fin 2 × Fin 2 → ℂ`.
Measurement bases:
- `A₀ = B₀ = {|0⟩, |1⟩}` (`0 ↦ |0⟩`, `1 ↦ |1⟩`),
- `A₁ = B₁ = {|+⟩, |-⟩}` (`0 ↦ |+⟩`, `1 ↦ |-⟩`). -/
def hardyState : (Fin 2 × Fin 2) → ℂ
  | (0, 0) => ((1 / √3 : ℝ) : ℂ)
  | (0, 1) => ((1 / √3 : ℝ) : ℂ)
  | (1, 0) => ((1 / √3 : ℝ) : ℂ)
  | (1, 1) => 0

theorem hardyState_isUnitState : IsUnitState hardyState := by
  unfold IsUnitState qInner
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, hardyState, Complex.star_def, Complex.conj_ofReal,
    map_zero, mul_zero, add_zero]
  push_cast
  linear_combination 3 * inv_sqrt3_sq_complex

/-- **Theorem B1 (All Four Exact Hardy Conditions)**:
1. `P(A₁ = 1, B₁ = 1) = |⟨-, - | ψ_H⟩|² = 1/12 > 0`;
2. `P(A₁ = 1, B₀ = 0) = |⟨-, 0 | ψ_H⟩|² = 0` (`A₁ = 1 ⟹ B₀ = 1` with certainty);
3. `P(A₀ = 0, B₁ = 1) = |⟨0, - | ψ_H⟩|² = 0` (`B₁ = 1 ⟹ A₀ = 1` with certainty);
4. `P(A₀ = 1, B₀ = 1) = |⟨1, 1 | ψ_H⟩|² = 0` (`A₀ = 1` and `B₀ = 1` NEVER co-occur). -/
theorem hardy_four_conditions :
    bornProb (prodState ketMinus ketMinus) hardyState = 1 / 12 ∧
    0 < bornProb (prodState ketMinus ketMinus) hardyState ∧
    bornProb (prodState ketMinus ket0) hardyState = 0 ∧
    bornProb (prodState ket0 ketMinus) hardyState = 0 ∧
    bornProb (prodState ket1 ket1) hardyState = 0 := by
  have h1 : bornProb (prodState ketMinus ketMinus) hardyState = 1 / 12 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ketMinus, hardyState, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, star_mul', Complex.conj_ofReal, mul_zero, add_zero]
    have hval :
        ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
        ((1 / √2 : ℝ) : ℂ) * ((-(1 / √2) : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
        ((-(1 / √2) : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) =
          ((-(1 / (2 * √3)) : ℝ) : ℂ) := by
      push_cast
      linear_combination -((√3 : ℝ) : ℂ)⁻¹ * inv_sqrt2_sq_complex
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [show (√3)⁻¹ ^ 2 = (√3 ^ 2)⁻¹ by rw [inv_pow], h3]
    norm_num
  have h2 : bornProb (prodState ketMinus ket0) hardyState = 0 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ketMinus, ket0, hardyState,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, star_mul', Complex.conj_ofReal, map_zero, map_one,
      mul_zero, zero_mul, add_zero, mul_one]
    have hzero :
        ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
          ((-(1 / √2) : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hzero]
    simp
  have h3 : bornProb (prodState ket0 ketMinus) hardyState = 0 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, ketMinus, ket0, hardyState,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, star_mul', Complex.conj_ofReal, map_zero, map_one,
      mul_zero, zero_mul, add_zero, one_mul]
    have hzero :
        ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
          ((-(1 / √2) : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hzero]
    simp
  have h4 : bornProb (prodState ket1 ket1) hardyState = 0 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, ket1, hardyState]
  exact ⟨h1, by linarith, h2, h3, h4⟩

/-- A Lorentz-invariant pre-measurement single-wing reality assignment for a realized
`(A₁ = 1, B₁ = 1)` Hardy run across two boosted frames (`Frame_AB`: Alice measures before Bob;
`Frame_BA`: Bob measures before Alice) obeying Einstein's confirmation criterion. -/
structure LorentzSingleWingHardyModel where
  /-- Frame-independent pre-measurement single-wing pure ray on Alice's worldline `O → M_A`. -/
  rayA : Fin 2 → ℂ
  /-- Frame-independent pre-measurement single-wing pure ray on Bob's worldline `O → M_B`. -/
  rayB : Fin 2 → ℂ
  unitA : IsUnitState rayA
  unitB : IsUnitState rayB
  /-- In `Frame_AB` (Alice obtains `A₁ = 1` first), since `P(A₁ = 1, B₀ = 0) = 0`, Einstein's
  confirmation criterion fixes `B₀ = 1` (`|1⟩`) on Bob's worldline `O → M_B`. -/
  frameAB_einstein : bornProb ket1 rayB = 1
  /-- In `Frame_BA` (Bob obtains `B₁ = 1` first), since `P(A₀ = 0, B₁ = 1) = 0`, Einstein's
  confirmation criterion fixes `A₀ = 1` (`|1⟩`) on Alice's worldline `O → M_A`. -/
  frameBA_einstein : bornProb ket1 rayA = 1
  /-- Probabilistic consistency with the Hardy state on the common pre-measurement slice:
  any product event confirmed with probability `1` by `rayA ⊗ rayB` cannot have zero quantum
  probability in `|ψ_H⟩`. -/
  consistent_with_hardy :
    ∀ u v : Fin 2 → ℂ,
      bornProb (prodState u v) (prodState rayA rayB) = 1 →
      0 < bornProb (prodState u v) hardyState

/-- **Theorem B2 (Myrvold Relativistic No-Go Theorem for 2-Party Hardy States)**:
Even for 2 parties, NO Lorentz-invariant single-wing pre-measurement pure-ray assignment
obeying Einstein's confirmation criterion across boosted frames can be consistent with
Hardy's state! Thus Penrose's past-light-cone picture CANNOT survive as single-particle rays
on worldlines for non-maximally-entangled 2-party states and must be upgraded to a joint
two-time / multi-flash ontology. -/
theorem myrvold_lorentz_invariant_single_wing_nogo :
    LorentzSingleWingHardyModel → False := by
  intro M
  have h11 : bornProb (prodState ket1 ket1) (prodState M.rayA M.rayB) = 1 := by
    rw [bornProb_prodState, M.frameBA_einstein, M.frameAB_einstein, mul_one]
  have hpos : 0 < bornProb (prodState ket1 ket1) hardyState :=
    M.consistent_with_hardy ket1 ket1 h11
  have hzero : bornProb (prodState ket1 ket1) hardyState = 0 :=
    hardy_four_conditions.2.2.2.2
  linarith

/-- **Joint Two-Time / Multi-Flash Consistency Witness**:
If the reality assignment is upgraded from single-wing pre-measurement rays to a **joint
flash pair** `((A₁, 1), (B₁, 1))`, then only the actually performed joint measurement `(A₁, B₁)`
is constrained (`P(A₁ = 1, B₁ = 1) = 1/12 > 0`), escaping Myrvold's contradiction cleanly! -/
theorem joint_flash_hardy_consistent :
    ∃ (u v : Fin 2 → ℂ),
      IsUnitState u ∧ IsUnitState v ∧
      0 < bornProb (prodState u v) hardyState := by
  refine ⟨ketMinus, ketMinus, ?_, ?_, hardy_four_conditions.2.1⟩
  · unfold IsUnitState qInner
    simp only [Fin.sum_univ_two, ketMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    linear_combination 2 * inv_sqrt2_sq_complex
  · unfold IsUnitState qInner
    simp only [Fin.sum_univ_two, ketMinus, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    linear_combination 2 * inv_sqrt2_sq_complex

end PenroseLean.QuantumReality
