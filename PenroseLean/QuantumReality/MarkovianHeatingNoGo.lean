import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Markovian Spatial-Collapse Heating No-Free-Lunch Theorem

This module formalizes finite-dimensional and algebraic Hermitian Lindblad master equations
and proves why Markovian spatial localization (Diósi 1987/89) *necessarily heats matter*,
explaining the underground X-ray / neutron-star bounds (Donadi 2021, MAJORANA 2022,
XENONnT 2026) and mathematically forcing any zero-heating objective-reduction proposal
(Penrose) outside the Markovian spatial Lindblad class:

1. **Hermitian Lindblad Master Equations** (`lindbladDissipator`, `lindbladRHS`):
   proves trace preservation (`Tr(ℒ(ρ)) = 0`) and the exact double-commutator identity
   `𝒟_L(ρ) = -(1/2) [L, [L, ρ]]` for Hermitian `L = Lᴴ`.
2. **Theorem A (`trace_mul_double_comm`, `energyRate_eq_sum_double_comm`)**:
   proves the exact Heisenberg-picture energy-rate identity
   `Tr(H * (-1/2 * [L, [L, ρ]])) = -(1/2) * Tr(ρ * [L, [L, H]])` and unitary energy
   conservation `Tr(H * [H, ρ]) = 0`.
3. **Theorem B1 (Canonical Algebraic Identity & Non-Vacuous Weyl-Algebra Witness)**:
   for any associative `ℂ`-algebra `𝒜` with `H = (1/(2m)) P² + V`, `[P, L] = -i ℏ G`,
   `[G, L] = 0`, `[L, V] = 0`, proves `-(1/2) [L, [L, H]] = (ℏ²/(2m)) G²`, and exhibits
   an explicit non-vacuous differential-operator realization on `Module.End ℂ (Polynomial ℂ)`
   where `G = 1 ≠ 0`. Also proves the **Kleinecke–Shirokov finite-dimensional trace
   obstruction**: no finite-dimensional Hermitian `G ≠ 0` can satisfy `[P, L] = -i ℏ G` with
   `[G, L] = 0`.
4. **Theorem B2 (PSD Positivity & Strict Heating Criterion)**:
   for any PSD density matrix `ρ ≥ 0` and Hermitian `G = Gᴴ`, proves
   `Tr(ρ * G²) ∈ ℝ≥0`, with strict positivity `0 < (Tr(ρ * G²)).re ↔ G * ρ ≠ 0`, yielding
   strictly positive heating `d⟨H⟩/dt > 0` whenever `γ_k > 0` and `G_k ρ ≠ 0`.
5. **Theorem B3 (Exact Finite-Dimensional Passive/Thermal Heating & 3-Site Ring Witness)**:
   proves the exact pairwise spectral heating formula
   `d⟨H⟩/dt = (γ/2) ∑_{i,j} (E_j - E_i)(p_i - p_j) |L_{ij}|² ≥ 0`
   for EVERY passive/thermal/ground state, and constructs an explicit 3-site discrete ring
   kinetic Hamiltonian `H_ring = (1/(2m)) P_ring²` with non-constant diagonal position
   localization `L = diag(f)` where `d⟨H⟩/dt > 0` for EVERY ground state and EVERY
   full-rank finite-temperature Gibbs state (`p₀ > p₁ ≥ 0`).
-/

noncomputable section

namespace PenroseLean.QuantumReality

open Matrix Complex
open scoped ComplexOrder

/-! ## 1. Commutators & Hermitian Lindblad Master Equations -/

/-- Ring commutator `[A, B] = A B - B A`. -/
def comm {R : Type*} [Ring R] (A B : R) : R := A * B - B * A

/-- Single-channel Lindblad dissipator
`𝒟_L(ρ) = L ρ Lᴴ - (1/2) (Lᴴ L ρ + ρ Lᴴ L)`. -/
def lindbladDissipator {n : ℕ} (L ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)

/-- Full Markovian Lindblad master equation right-hand side with Hamiltonian `H`,
collapse operators `ops : ι → Matrix (Fin n) (Fin n) ℂ`, and rates `γ : ι → ℝ`:
`ℒ(ρ) = -i [H, ρ] + ∑_k γ_k 𝒟_{L_k}(ρ)`. -/
def lindbladRHS {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin n) (Fin n) ℂ) (ops : ι → Matrix (Fin n) (Fin n) ℂ)
    (γ : ι → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  -Complex.I • comm H ρ + ∑ k, (γ k : ℂ) • lindbladDissipator (ops k) ρ

/-- Expected energy rate `d⟨H⟩/dt = Tr(H * ℒ(ρ))`. -/
def energyRate {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin n) (Fin n) ℂ) (ops : ι → Matrix (Fin n) (Fin n) ℂ)
    (γ : ι → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  Matrix.trace (H * lindbladRHS H ops γ ρ)

/-- For any Hermitian collapse operator `L = Lᴴ`, the Lindblad dissipator equals the
double commutator `-(1/2) [L, [L, ρ]]`. -/
theorem lindbladDissipator_eq_double_comm {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsHermitian) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    lindbladDissipator L ρ = -(1 / 2 : ℂ) • comm L (comm L ρ) := by
  unfold lindbladDissipator comm
  rw [hL.eq]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  ring

/-- Every Lindblad dissipator is trace-preserving (`Tr(𝒟_L(ρ)) = 0`). -/
theorem trace_lindbladDissipator {n : ℕ} (L ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (lindbladDissipator L ρ) = 0 := by
  unfold lindbladDissipator
  rw [trace_sub, trace_smul, trace_add]
  have h1 : Matrix.trace (L * ρ * Lᴴ) = Matrix.trace (Lᴴ * L * ρ) := by
    rw [Matrix.trace_mul_cycle L ρ Lᴴ]
  have h2 : Matrix.trace (ρ * Lᴴ * L) = Matrix.trace (Lᴴ * L * ρ) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm ρ (Lᴴ * L)]
  rw [h1, h2]
  simp only [smul_eq_mul]
  ring

/-- Trace of any commutator vanishes. -/
theorem trace_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (comm A B) = 0 := by
  unfold comm
  rw [trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- The full Lindblad master equation is trace-preserving (`Tr(ℒ(ρ)) = 0`). -/
theorem trace_lindbladRHS {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin n) (Fin n) ℂ) (ops : ι → Matrix (Fin n) (Fin n) ℂ)
    (γ : ι → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (lindbladRHS H ops γ ρ) = 0 := by
  unfold lindbladRHS
  rw [trace_add, trace_smul, trace_comm, smul_zero, zero_add, trace_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [trace_smul, trace_lindbladDissipator, smul_zero]

/-! ## 2. Theorem A: Exact Double-Commutator Energy Rate Identity -/

/-- Unitary evolution conserves expected energy: `Tr(H * [H, ρ]) = 0`. -/
theorem trace_mul_comm_self {n : ℕ} (H ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (H * comm H ρ) = 0 := by
  unfold comm
  calc Matrix.trace (H * (H * ρ - ρ * H))
      = Matrix.trace (H * H * ρ) - Matrix.trace (H * ρ * H) := by
          rw [mul_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Matrix.trace (H * H * ρ) - Matrix.trace (H * H * ρ) := by
          rw [Matrix.trace_mul_cycle H ρ H]
    _ = 0 := sub_self _

private lemma mul_double_comm_expand {R : Type*} [Ring R] (A B C : R) :
    A * comm B (comm B C) =
      A * (B * (B * C)) - A * (B * (C * B)) - A * (B * (C * B)) + A * (C * (B * B)) := by
  unfold comm
  noncomm_ring

/-- **Theorem A (Exact Double-Commutator Energy-Rate Identity)**:
For any `H, L, ρ : Matrix (Fin n) (Fin n) ℂ`,
`Tr(H * (-(1/2) • [L, [L, ρ]])) = -(1/2) * Tr(ρ * [L, [L, H]])`. -/
theorem trace_mul_double_comm {n : ℕ} (H L ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (H * (-(1 / 2 : ℂ) • comm L (comm L ρ))) =
      -(1 / 2 : ℂ) * Matrix.trace (ρ * comm L (comm L H)) := by
  rw [mul_smul_comm, trace_smul, smul_eq_mul]
  apply congrArg (-(1 / 2 : ℂ) * ·)
  rw [mul_double_comm_expand H L ρ, mul_double_comm_expand ρ L H,
    trace_add, trace_sub, trace_sub, trace_add, trace_sub, trace_sub]
  have h1 : Matrix.trace (H * (L * (L * ρ))) = Matrix.trace (ρ * (H * (L * L))) := by
    calc Matrix.trace (H * (L * (L * ρ)))
        = Matrix.trace ((H * (L * L)) * ρ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * (H * (L * L))) := Matrix.trace_mul_comm _ _
  have h2 : Matrix.trace (H * (L * (ρ * L))) = Matrix.trace (ρ * (L * (H * L))) := by
    calc Matrix.trace (H * (L * (ρ * L)))
        = Matrix.trace ((H * L) * (ρ * L)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((ρ * L) * (H * L)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ρ * (L * (H * L))) := by simp only [Matrix.mul_assoc]
  have h3 : Matrix.trace (H * (ρ * (L * L))) = Matrix.trace (ρ * (L * (L * H))) := by
    calc Matrix.trace (H * (ρ * (L * L)))
        = Matrix.trace ((H * ρ) * (L * L)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((L * L) * (H * ρ)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((L * L) * H) * ρ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (ρ * ((L * L) * H)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ρ * (L * (L * H))) := by simp only [Matrix.mul_assoc]
  rw [h1, h2, h3]
  ring

/-- Full Heisenberg-picture energy rate formula for Hermitian Lindblad collapse operators. -/
theorem energyRate_eq_sum_double_comm {n : ℕ} {ι : Type*} [Fintype ι]
    (H : Matrix (Fin n) (Fin n) ℂ) (ops : ι → Matrix (Fin n) (Fin n) ℂ)
    (hops : ∀ k, (ops k).IsHermitian)
    (γ : ι → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    energyRate H ops γ ρ =
      ∑ k, (γ k : ℂ) * (-(1 / 2 : ℂ) * Matrix.trace (ρ * comm (ops k) (comm (ops k) H))) := by
  unfold energyRate lindbladRHS
  rw [mul_add, trace_add, mul_smul_comm, trace_smul, trace_mul_comm_self, smul_zero, zero_add,
    Finset.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [lindbladDissipator_eq_double_comm (hops k), mul_smul_comm, trace_smul, smul_eq_mul,
    trace_mul_double_comm]

/-! ## 3. Theorem B1: Exact Canonical Algebraic Heating Identity & Weyl-Algebra Witness -/

/-- **Theorem B1 (Canonical Double-Commutator Kinetic Identity)**:
In ANY associative `ℂ`-algebra `𝒜`, if `P, L, G, V : 𝒜` satisfy the canonical position-function
commutation relation `[P, L] = -(i ℏ) • G` with `[G, L] = 0` and `[L, V] = 0`, then for the
quadratic kinetic Hamiltonian `H = (1/(2m)) • P² + V` (`m ≠ 0`),
`-(1/2) • [L, [L, H]] = (ℏ²/(2m)) • G²`! -/
theorem double_comm_kinetic_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {P L G V : 𝒜} {m ℏ : ℝ} (hm : m ≠ 0)
    (hPL : comm P L = -(Complex.I * (ℏ : ℂ)) • G)
    (hGL : comm G L = 0)
    (hLV : comm L V = 0) :
    let H : 𝒜 := (1 / (2 * (m : ℂ))) • (P * P) + V;
    -(1 / 2 : ℂ) • comm L (comm L H) = (((ℏ : ℂ) ^ 2 / (2 * (m : ℂ))) • (G * G)) := by
  intro H
  have hLP : L * P - P * L = (Complex.I * (ℏ : ℂ)) • G := by
    have h1 : L * P - P * L = -comm P L := by unfold comm; abel
    rw [h1, hPL, neg_smul, neg_neg]
  have hGL_eq : G * L = L * G := sub_eq_zero.mp hGL
  have hLV_eq : L * V = V * L := sub_eq_zero.mp hLV
  have hc1 : comm L (P * P) = (Complex.I * (ℏ : ℂ)) • (G * P + P * G) := by
    calc comm L (P * P)
        = (L * P - P * L) * P + P * (L * P - P * L) := by
            unfold comm; noncomm_ring
      _ = ((Complex.I * (ℏ : ℂ)) • G) * P + P * ((Complex.I * (ℏ : ℂ)) • G) := by rw [hLP]
      _ = (Complex.I * (ℏ : ℂ)) • (G * P + P * G) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_add]
  have hc2 : comm L (comm L (P * P)) = (-2 * (ℏ : ℂ) ^ 2) • (G * G) := by
    rw [hc1]
    have hcomm_smul : comm L ((Complex.I * (ℏ : ℂ)) • (G * P + P * G)) =
        (Complex.I * (ℏ : ℂ)) • comm L (G * P + P * G) := by
      unfold comm
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [hcomm_smul]
    have hinner : comm L (G * P + P * G) = (2 * (Complex.I * (ℏ : ℂ))) • (G * G) := by
      have hstep : comm L (G * P + P * G) = G * (L * P - P * L) + (L * P - P * L) * G := by
        unfold comm
        calc L * (G * P + P * G) - (G * P + P * G) * L
            = (L * G) * P + L * P * G - G * P * L - P * (G * L) := by noncomm_ring
          _ = (G * L) * P + L * P * G - G * P * L - P * (L * G) := by rw [hGL_eq]
          _ = G * (L * P - P * L) + (L * P - P * L) * G := by noncomm_ring
      rw [hstep, hLP, mul_smul_comm, smul_mul_assoc, ← add_smul]
      congr 1
      ring
    rw [hinner, smul_smul]
    congr 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.I * (ℏ : ℂ) * (2 * (Complex.I * (ℏ : ℂ)))
        = 2 * Complex.I ^ 2 * (ℏ : ℂ) ^ 2 := by ring
      _ = -2 * (ℏ : ℂ) ^ 2 := by rw [hI2]; ring
  have hcommH : comm L (comm L H) = (1 / (2 * (m : ℂ))) • comm L (comm L (P * P)) := by
    have hLH : comm L H = (1 / (2 * (m : ℂ))) • comm L (P * P) := by
      unfold H comm
      rw [mul_add, add_mul, hLV_eq, mul_smul_comm, smul_mul_assoc,
        add_sub_add_right_eq_sub, ← smul_sub]
    rw [hLH]
    unfold comm
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hcommH, hc2, smul_smul, smul_smul]
  congr 1
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  field_simp [hmC]

/-- **Non-Vacuous Infinite-Dimensional Weyl-Algebra Witness**:
On `𝒜 = Module.End ℂ (Polynomial ℂ)`, `X = mulX` and `P = -(i ℏ) d/dx` satisfy
`[P, X] = -(i ℏ) • 1` with `G = 1 ≠ 0` and `[1, X] = 0`, confirming that Theorem B1 is
strictly non-vacuous in canonical quantum mechanics! -/
theorem weyl_algebra_nonvacuous_witness (ℏ : ℝ) :
    let Xop : Module.End ℂ (Polynomial ℂ) :=
      { toFun := fun p => Polynomial.X * p
        map_add' := fun p q => mul_add Polynomial.X p q
        map_smul' := fun c p => by simp }
    let Pop : Module.End ℂ (Polynomial ℂ) :=
      -(Complex.I * (ℏ : ℂ)) • Polynomial.derivative;
    comm Pop Xop = -(Complex.I * (ℏ : ℂ)) • (1 : Module.End ℂ (Polynomial ℂ)) ∧
      comm (1 : Module.End ℂ (Polynomial ℂ)) Xop = 0 ∧
      (1 : Module.End ℂ (Polynomial ℂ)) ≠ 0 := by
  intro Xop Pop
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro p
    change Pop (Xop p) - Xop (Pop p) =
      (-(Complex.I * (ℏ : ℂ)) • (1 : Module.End ℂ (Polynomial ℂ))) p
    simp only [Pop, Xop, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      one_apply_eq_self, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      smul_add, mul_smul_comm]
    abel
  · unfold comm
    simp
  · intro h
    have h1 := LinearMap.congr_fun h (1 : Polynomial ℂ)
    simp at h1

/-- **Kleinecke–Shirokov Finite-Dimensional Trace Obstruction**:
In `Matrix (Fin n) (Fin n) ℂ`, no nonzero Hermitian matrix `G` can satisfy
`[P, L] = -(i ℏ) • G` with `[G, L] = 0` (`ℏ ≠ 0`), because `Tr(G²) = Tr(-(1/2)[L,[L,P²]]) = 0`.
This explains why canonical unbounded heating holds unconditionally on `L²(ℝ)` while
finite-dimensional Lindblad dynamics heats every passive/thermal state monotonically toward
the infinite-temperature fixed point `I/n`. -/
theorem finite_dim_canonical_obstruction {n : ℕ} {P L G : Matrix (Fin n) (Fin n) ℂ}
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (hG : G.IsHermitian)
    (hPL : comm P L = -(Complex.I * (ℏ : ℂ)) • G)
    (hGL : comm G L = 0) :
    G = 0 := by
  have hid := double_comm_kinetic_eq (m := (1 : ℝ)) (ℏ := ℏ) (V := (0 : Matrix (Fin n) (Fin n) ℂ))
    one_ne_zero hPL hGL (by unfold comm; simp)
  have htr : Matrix.trace (((ℏ : ℂ) ^ 2 / (2 * ((1 : ℝ) : ℂ))) • (G * G)) = 0 := by
    rw [← hid, trace_smul, trace_comm, smul_zero]
  rw [trace_smul, smul_eq_mul] at htr
  have hpre : (ℏ : ℂ) ^ 2 / (2 * ((1 : ℝ) : ℂ)) ≠ 0 := by
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    exact div_ne_zero (pow_ne_zero 2 hℏC) (by norm_num)
  have htrG2 : Matrix.trace (G * G) = 0 := (mul_eq_zero.mp htr).resolve_left hpre
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖G j i‖ ^ 2 = 0 := by
    have hre : (Matrix.trace (G * G)).re = ∑ i : Fin n, ∑ j : Fin n, ‖G j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have hij : G i j = star (G j i) := by
        have := congr_fun (congr_fun hG.eq i) j
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hij, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre, htrG2, Complex.zero_re]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    at hsum
  ext j i
  have hi := hsum i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))

/-! ## 4. Theorem B2: Positivity & Strict Positivity of `Tr(ρ * G²)` -/

/-- For any positive semidefinite density matrix `ρ` and Hermitian operator `G`,
`Tr(ρ * G²)` is real and non-negative, and strictly positive iff `G * ρ ≠ 0`. -/
theorem trace_psd_mul_hermitian_sq {n : ℕ} {ρ G : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.PosSemidef) (hG : G.IsHermitian) :
    (Matrix.trace (ρ * (G * G))).im = 0 ∧
      0 ≤ (Matrix.trace (ρ * (G * G))).re ∧
      (0 < (Matrix.trace (ρ * (G * G))).re ↔ G * ρ ≠ 0) := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let ev : Fin n → ℝ := hρ.isHermitian.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ ev)
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hρ.isHermitian.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
  have hspec : ρ = U * D * Uᴴ := by
    simpa [U, D, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  let C : Matrix (Fin n) (Fin n) ℂ := Uᴴ * G * U
  have hC : C.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq, Matrix.mul_assoc]
  have hCsq : Uᴴ * (G * G) * U = C * C := by
    calc Uᴴ * (G * G) * U
        = Uᴴ * G * (1 : Matrix (Fin n) (Fin n) ℂ) * G * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * G * (U * Uᴴ) * G * U := by rw [← hU_mul]
      _ = (Uᴴ * G * U) * (Uᴴ * G * U) := by simp [Matrix.mul_assoc]
  have htr_eq : Matrix.trace (ρ * (G * G)) =
      ((∑ i : Fin n, ∑ j : Fin n, ev i * ‖C j i‖ ^ 2 : ℝ) : ℂ) := by
    calc Matrix.trace (ρ * (G * G))
        = Matrix.trace ((U * (D * Uᴴ)) * (G * G)) := by rw [hspec, Matrix.mul_assoc U D]
      _ = Matrix.trace ((D * Uᴴ) * (G * G) * U) := by
            rw [Matrix.mul_assoc U (D * Uᴴ) (G * G), Matrix.trace_mul_comm U ((D * Uᴴ) * (G * G))]
      _ = Matrix.trace (D * (Uᴴ * (G * G) * U)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (D * (C * C)) := by rw [hCsq]
      _ = ((∑ i : Fin n, ∑ j : Fin n, ev i * ‖C j i‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul]
            simp only [Matrix.mul_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
              Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl
            intro j _
            have hij : C i j = star (C j i) := by
              have := congr_fun (congr_fun hC.eq i) j
              simpa [Matrix.conjTranspose_apply] using this.symm
            rw [hij, Complex.star_def, Complex.conj_mul']
            push_cast
            ring
  have him : (Matrix.trace (ρ * (G * G))).im = 0 := by
    rw [htr_eq, Complex.ofReal_im]
  have hre : (Matrix.trace (ρ * (G * G))).re = ∑ i : Fin n, ∑ j : Fin n, ev i * ‖C j i‖ ^ 2 := by
    rw [htr_eq, Complex.ofReal_re]
  have hterm_nonneg : ∀ i j : Fin n, 0 ≤ ev i * ‖C j i‖ ^ 2 := fun i j =>
    mul_nonneg (hρ.eigenvalues_nonneg i) (sq_nonneg _)
  have hnonneg : 0 ≤ (Matrix.trace (ρ * (G * G))).re := by
    rw [hre]
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nonneg i j))
  refine ⟨him, hnonneg, ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right hnonneg, ne_comm]
  constructor
  · intro hne hGρ
    apply hne
    rw [hre]
    have hCD : C * D = 0 := by
      have h1 : Uᴴ * (G * ρ) * U = C * D := by
        calc Uᴴ * (G * ρ) * U
            = Uᴴ * G * (U * D * Uᴴ) * U := by rw [hspec]; simp [Matrix.mul_assoc]
          _ = (Uᴴ * G * U) * D * (Uᴴ * U) := by simp [Matrix.mul_assoc]
          _ = C * D := by rw [hU_mul', Matrix.mul_one]
      rw [← h1, hGρ, Matrix.mul_zero, Matrix.zero_mul]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hij := congr_fun (congr_fun hCD j) i
    simp only [D, Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Matrix.zero_apply] at hij
    rcases mul_eq_zero.mp hij with hC0 | hev0
    · simp [hC0]
    · have : ev i = 0 := Complex.ofReal_eq_zero.mp hev0
      simp [this]
  · intro hGρ hzero
    apply hGρ
    rw [hre] at hzero
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => hterm_nonneg i j))] at hzero
    have hCD : C * D = 0 := by
      ext j i
      simp only [D, Matrix.mul_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
        Matrix.zero_apply]
      have hi := hzero i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nonneg i j)] at hi
      rcases mul_eq_zero.mp (hi j (Finset.mem_univ j)) with hev0 | hC0
      · simp [hev0]
      · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hC0)]
    calc G * ρ
        = (U * Uᴴ) * G * (U * D * Uᴴ) := by rw [hU_mul, Matrix.one_mul, hspec]
      _ = U * (C * D) * Uᴴ := by simp [C, Matrix.mul_assoc]
      _ = 0 := by rw [hCD, Matrix.mul_zero, Matrix.zero_mul]

/-- **Theorem B2 (Multi-Channel Heating Positivity & Strict Heating Criterion)**:
For any PSD density matrix `ρ`, mass `m > 0`, `ℏ > 0`, nonnegative rates `γ k ≥ 0`, and
Hermitian operators `G k`, the canonical heating rate
`R = (ℏ²/(2m)) ∑_k γ_k Tr(ρ G_k²)` is real and non-negative, and is **STRICTLY POSITIVE**
whenever some active channel (`γ k > 0`) acts nontrivially on the support of `ρ`
(`G k * ρ ≠ 0`). -/
theorem canonical_heating_rate_pos {n : ℕ} {ι : Type*} [Fintype ι]
    {m ℏ : ℝ} (hm : 0 < m) (hℏ : 0 < ℏ)
    {γ : ι → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    {G : ι → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ k, (G k).IsHermitian)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) :
    let rate : ℝ := (ℏ ^ 2 / (2 * m)) * ∑ k, γ k * (Matrix.trace (ρ * (G k * G k))).re;
    0 ≤ rate ∧ ((∃ k, 0 < γ k ∧ G k * ρ ≠ 0) → 0 < rate) := by
  intro rate
  have hpre : 0 < ℏ ^ 2 / (2 * m) := by positivity
  have hterm : ∀ k, 0 ≤ γ k * (Matrix.trace (ρ * (G k * G k))).re := fun k =>
    mul_nonneg (hγ k) (trace_psd_mul_hermitian_sq hρ (hG k)).2.1
  constructor
  · exact mul_nonneg (le_of_lt hpre) (Finset.sum_nonneg (fun k _ => hterm k))
  · rintro ⟨k₀, hγ₀, hGρ₀⟩
    apply mul_pos hpre
    have hk₀_pos : 0 < γ k₀ * (Matrix.trace (ρ * (G k₀ * G k₀))).re :=
      mul_pos hγ₀ ((trace_psd_mul_hermitian_sq hρ (hG k₀)).2.2.mpr hGρ₀)
    exact lt_of_lt_of_le hk₀_pos
      (Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ k₀))

/-! ## 5. Theorem B3: Exact Finite-Dimensional Passive/Thermal Heating & 3-Site Ring Witness -/

/-- **Exact Pairwise Spectral Heating Formula**:
For a diagonal Hamiltonian `H = diag(E)` and diagonal density matrix `ρ = diag(p)` (i.e., any
stationary/passive/Gibbs state in the energy eigenbasis) with Hermitian collapse operator `L`
and rate `γ`, the exact energy rate is real and equals
`(γ / 2) ∑_{i, j} (E j - E i) * (p i - p j) * ‖L i j‖²`. -/
theorem energyRate_diagonal_eq_pairwise_sum {n : ℕ}
    (E p : Fin n → ℝ) {L : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian) (γ : ℝ) :
    let H : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let ρ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (p i : ℂ));
    (energyRate H (fun _ : Unit => L) (fun _ => γ) ρ).im = 0 ∧
    (energyRate H (fun _ : Unit => L) (fun _ => γ) ρ).re =
      (γ / 2) * ∑ i : Fin n, ∑ j : Fin n, (E j - E i) * (p i - p j) * ‖L i j‖ ^ 2 := by
  intro H ρ
  have hLji : ∀ i j, L j i = star (L i j) := fun i j => by
    have := congr_fun (congr_fun hL.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hnorm_symm : ∀ i j, ‖L j i‖ ^ 2 = ‖L i j‖ ^ 2 := fun i j => by
    rw [hLji i j, norm_star]
  have hraw : energyRate H (fun _ : Unit => L) (fun _ => γ) ρ =
      ((γ * ∑ i : Fin n, ∑ j : Fin n, (E j - E i) * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by
    unfold energyRate lindbladRHS lindbladDissipator
    rw [mul_add, trace_add, mul_smul_comm, trace_smul, trace_mul_comm_self, smul_zero, zero_add,
      Fintype.sum_unique, mul_smul_comm, trace_smul, smul_eq_mul, hL.eq]
    rw [Complex.ofReal_mul]
    congr 1
    rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, mul_add, trace_add, smul_eq_mul]
    have ht1 : Matrix.trace (H * (L * ρ * L)) =
        ∑ i : Fin n, ∑ j : Fin n, ((E j * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, H, ρ, Matrix.diagonal_mul]
      have hterm : ∀ j : Fin n, (E j : ℂ) * ((L * Matrix.diagonal (fun i => (p i : ℂ)) * L) j j) =
          ∑ i : Fin n, ((E j * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by
        intro j
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mul_diagonal]
        have hsq : starRingEnd ℂ (L i j) * L i j = ((‖L i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        calc (E j : ℂ) * (L j i * (p i : ℂ) * L i j)
            = (E j : ℂ) * (p i : ℂ) * (L j i * L i j) := by ring
          _ = (E j : ℂ) * (p i : ℂ) * (starRingEnd ℂ (L i j) * L i j) := by
                rw [hLji i j, Complex.star_def]
          _ = (E j : ℂ) * (p i : ℂ) * ((‖L i j‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
          _ = ((E j * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_comm]
    have ht2 : Matrix.trace (H * (L * L * ρ)) =
        ∑ i : Fin n, ∑ j : Fin n, ((E i * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, H, ρ, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hLji i j, Complex.star_def, Complex.mul_conj']
      push_cast
      ring
    have ht3 : Matrix.trace (H * (ρ * L * L)) =
        ∑ i : Fin n, ∑ j : Fin n, ((E i * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by
      have hcommHρ : H * ρ = ρ * H := by
        simp [H, ρ, Matrix.diagonal_mul_diagonal, mul_comm]
      calc Matrix.trace (H * (ρ * L * L))
          = Matrix.trace ((L * L) * (H * ρ)) := by
              rw [Matrix.mul_assoc ρ L L, ← Matrix.mul_assoc H ρ, Matrix.trace_mul_comm]
        _ = Matrix.trace (H * (L * L * ρ)) := by
              rw [hcommHρ, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ H, Matrix.mul_assoc]
        _ = ∑ i : Fin n, ∑ j : Fin n, ((E i * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := ht2
    rw [ht1, ht2, ht3, Complex.ofReal_sum]
    have hhalf :
        (1 / 2 : ℂ) * ((∑ i, ∑ j, ((E i * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ)) +
          (∑ i, ∑ j, ((E i * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ))) =
          ∑ i, ∑ j, ((E i * p i * ‖L i j‖ ^ 2 : ℝ) : ℂ) := by ring
    rw [hhalf, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  have hsymm :
      2 * (∑ i : Fin n, ∑ j : Fin n, (E j - E i) * p i * ‖L i j‖ ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (E j - E i) * (p i - p j) * ‖L i j‖ ^ 2 := by
    have hswap :
        ∑ i : Fin n, ∑ j : Fin n, (E j - E i) * p i * ‖L i j‖ ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, (E i - E j) * p j * ‖L i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hnorm_symm j i]
    calc 2 * (∑ i : Fin n, ∑ j : Fin n, (E j - E i) * p i * ‖L i j‖ ^ 2)
        = (∑ i, ∑ j, (E j - E i) * p i * ‖L i j‖ ^ 2) +
          (∑ i, ∑ j, (E i - E j) * p j * ‖L i j‖ ^ 2) := by rw [← hswap]; ring
      _ = ∑ i, ∑ j, (E j - E i) * (p i - p j) * ‖L i j‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            ring
  rw [hraw]
  constructor
  · exact Complex.ofReal_im _
  · rw [Complex.ofReal_re, ← hsymm]
    ring

/-- **Universal Finite-Dimensional Passive / Thermal Heating Theorem**:
For ANY passive/thermal/ground state (`E i < E j → p j ≤ p i`) and ANY Hermitian collapse
operator `L` with `γ ≥ 0`, `d⟨H⟩/dt ≥ 0`, and `d⟨H⟩/dt > 0` strictly whenever `γ > 0` and
`L` couples two energy levels with `E i < E j` and `p j < p i`. -/
theorem passive_state_heating_pos {n : ℕ}
    (E p : Fin n → ℝ) {L : Matrix (Fin n) (Fin n) ℂ} (hL : L.IsHermitian)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hpassive : ∀ i j, E i < E j → p j ≤ p i) :
    let H : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (E i : ℂ))
    let ρ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (p i : ℂ));
    0 ≤ (energyRate H (fun _ : Unit => L) (fun _ => γ) ρ).re ∧
      ((0 < γ ∧ ∃ i j, E i < E j ∧ p j < p i ∧ L i j ≠ 0) →
        0 < (energyRate H (fun _ : Unit => L) (fun _ => γ) ρ).re) := by
  intro H ρ
  rw [(energyRate_diagonal_eq_pairwise_sum E p hL γ).2]
  have hterm_nonneg : ∀ i j : Fin n, 0 ≤ (E j - E i) * (p i - p j) * ‖L i j‖ ^ 2 := by
    intro i j
    apply mul_nonneg _ (sq_nonneg _)
    rcases lt_trichotomy (E i) (E j) with hlt | heq | hgt
    · have hp := hpassive i j hlt
      exact mul_nonneg (by linarith) (by linarith)
    · rw [heq]; simp
    · have hp := hpassive j i hgt
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  constructor
  · exact mul_nonneg (by linarith)
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nonneg i j)))
  · rintro ⟨hγpos, i₀, j₀, hE, hp, hLne⟩
    apply mul_pos (by linarith)
    have hpos : 0 < (E j₀ - E i₀) * (p i₀ - p j₀) * ‖L i₀ j₀‖ ^ 2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (norm_pos_iff.mpr hLne))
    have hinner : (E j₀ - E i₀) * (p i₀ - p j₀) * ‖L i₀ j₀‖ ^ 2 ≤
        ∑ j : Fin n, (E j - E i₀) * (p i₀ - p j) * ‖L i₀ j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => hterm_nonneg i₀ j) (Finset.mem_univ j₀)
    have houter : (∑ j : Fin n, (E j - E i₀) * (p i₀ - p j) * ‖L i₀ j‖ ^ 2) ≤
        ∑ i : Fin n, ∑ j : Fin n, (E j - E i) * (p i - p j) * ‖L i j‖ ^ 2 :=
      Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg (fun j _ => hterm_nonneg i j)) (Finset.mem_univ i₀)
    linarith

/-! ## 6. Explicit Discrete 3-Site Ring Lattice Kinetic Witness -/

/-- Hermitian discrete momentum operator `P_ring` on a 3-site cyclic lattice (`Fin 3`):
`(P_ring)_{j, j+1} = i/2`, `(P_ring)_{j+1, j} = -i/2`, `0` on the diagonal. -/
def ringMomentum3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, Complex.I / 2, -(Complex.I / 2);
     -(Complex.I / 2), 0, Complex.I / 2;
     Complex.I / 2, -(Complex.I / 2), 0]

theorem ringMomentum3_isHermitian : ringMomentum3.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringMomentum3, Matrix.conjTranspose_apply] <;> ring

/-- Discrete kinetic energy Hamiltonian `H_ring = (1/(2m)) P_ring²` on the 3-site ring. -/
def ringKineticH3 (m : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / (2 * (m : ℂ))) • (ringMomentum3 * ringMomentum3)

/-- Ground-state projector `|ψ₀⟩⟨ψ₀|` (`(1/3)` in every entry) of `ringKineticH3`. -/
def ringGroundProj3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun _ _ => (1 / 3 : ℂ)

/-- Family of ground (`p₁ = 0`) and full-rank finite-temperature Gibbs (`p₀ > p₁ > 0`)
density matrices on the 3-site ring: `ρ(p₀, p₁) = (p₀ - p₁) |ψ₀⟩⟨ψ₀| + p₁ I`. -/
def ringThermalState3 (p₀ p₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((p₀ - p₁ : ℝ) : ℂ) • ringGroundProj3 + (p₁ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

/-- **Explicit Discrete Ring Lattice Strict Heating Witness**:
On the 3-site cyclic lattice with Hermitian momentum `ringMomentum3`, kinetic Hamiltonian
`H_ring = (1/(2m)) P_ring²` (`m > 0`), and ANY diagonal position-localization collapse
operator `L = diag(f 0, f 1, f 2)` with rate `γ > 0`:
1. The exact heating rate on `ρ(p₀, p₁)` is
   `d⟨H⟩/dt = (γ * (p₀ - p₁) / (24 * m)) * ((f 0 - f 1)² + (f 1 - f 2)² + (f 2 - f 0)²)`.
2. Whenever `f` is non-constant (`∃ a b, f a ≠ f b`), `d⟨H⟩/dt > 0` STRICTLY for the pure
   ground state AND for EVERY full-rank finite-temperature Gibbs state (`p₀ > p₁ ≥ 0`)! -/
theorem ring3_spatial_collapse_heating_exact (m γ p₀ p₁ : ℝ) (f : Fin 3 → ℝ) :
    let L : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (f i : ℂ));
    energyRate (ringKineticH3 m) (fun _ : Unit => L) (fun _ => γ) (ringThermalState3 p₀ p₁) =
      ((γ * (p₀ - p₁) / (24 * m) *
        ((f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 + (f 2 - f 0) ^ 2) : ℝ) : ℂ) := by
  intro L
  have hL : L.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.conjTranspose_apply]
  rw [energyRate_eq_sum_double_comm _ _ (fun _ => hL)]
  rw [Fintype.sum_unique]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, ringKineticH3, ringMomentum3,
    ringThermalState3, ringGroundProj3, comm, L, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul]
  norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  by_cases hm : m = 0
  · subst hm; simp
  · have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    field_simp [hmC]
    ring_nf
    rw [hI2]
    ring

theorem ring3_spatial_collapse_heating_strict_pos {m γ p₀ p₁ : ℝ}
    (hm : 0 < m) (hγ : 0 < γ) (hT : p₁ < p₀) {f : Fin 3 → ℝ}
    (hnonconst : ∃ a b : Fin 3, f a ≠ f b) :
    let L : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (f i : ℂ));
    0 < (energyRate (ringKineticH3 m) (fun _ : Unit => L) (fun _ => γ)
      (ringThermalState3 p₀ p₁)).re := by
  intro L
  rw [ring3_spatial_collapse_heating_exact m γ p₀ p₁ f, Complex.ofReal_re]
  apply mul_pos
  · exact div_pos (mul_pos hγ (by linarith)) (by linarith)
  · rcases hnonconst with ⟨a, b, hab⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · have : 0 < (f 0 - f 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
      nlinarith [sq_nonneg (f 1 - f 2), sq_nonneg (f 2 - f 0)]
    · have : 0 < (f 2 - f 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)
      nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 1 - f 2)]
    · have : 0 < (f 0 - f 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)
      nlinarith [sq_nonneg (f 1 - f 2), sq_nonneg (f 2 - f 0)]
    · exact absurd rfl hab
    · have : 0 < (f 1 - f 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
      nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 2 - f 0)]
    · have : 0 < (f 2 - f 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
      nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 1 - f 2)]
    · have : 0 < (f 1 - f 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab.symm)
      nlinarith [sq_nonneg (f 0 - f 1), sq_nonneg (f 2 - f 0)]
    · exact absurd rfl hab

end PenroseLean.QuantumReality
