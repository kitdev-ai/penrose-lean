import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic
import PenroseLean.Singularities.RaychaudhuriAndQFC

/-!
# Black Hole Horizon Area, Christodoulou Irreducible Mass, Hawking (1971) & Penrose Inequality

This module formalizes:
1. **Theorem A (Christodoulou 1970 Exact Irreducible Mass Identity):**
   For a sub-extremal Kerr–Newman black hole (`M > 0`, `a² + Q² ≤ M²`) with outer horizon
   radius `r₊ = M + √(M² - a² - Q²)`, area `A = 4π (r₊² + a²)`, and irreducible mass
   `M_irr = √(A / 16π)`:
   `M² = (M_irr + Q² / (4 M_irr))² + (M a)² / (4 M_irr²)` and `A = 16π M_irr²`.
2. **Theorem B (Penrose Process Maximum Rotational Extraction = `1 - 1/√2`):**
   For uncharged Kerr (`Q = 0`, `0 ≤ a ≤ M`), `M_irr ≥ M / √2` with equality iff `a = M`
   (extremal Kerr), giving `(M - M_irr) / M ≤ 1 - 1 / √2`.
3. **Theorem C (Hawking 1971 Area Theorem & 29.29% Merger Bound):**
   - Future null completeness + Null Convergence Condition imply `θ ≥ 0` everywhere on the
     event horizon (via `null_raychaudhuri_blowup`), forcing horizon area monotonicity;
   - For two equal-mass Schwarzschild black holes (`M₁ = M₂ = m`) merging with `A_f ≥ A₁ + A₂`,
     `M_f ≥ √2 * m` and radiated energy fraction `η = (2m - M_f) / (2m) ≤ 1 - 1 / √2`,
     together with exact numeric bounds `0.2928 < 1 - 1 / √2 < 0.2930`.
4. **Theorem D (Kerr–Newman Penrose Inequality Saturation):**
   `√(A / 16π) ≤ M` for all sub-extremal Kerr–Newman black holes, with equality **iff**
   `a = 0 ∧ Q = 0` (Schwarzschild).
-/

namespace PenroseLean.Singularities

open Set

/-! ### Kerr–Newman Horizon Geometry -/

/-- Outer event horizon radius `r₊(M, a, Q) = M + √(M² - a² - Q²)` in Boyer–Lindquist
coordinates (`G = c = 1`). -/
noncomputable def rPlus (M a Q : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)

/-- Kerr–Newman event horizon area `A(M, a, Q) = 4π (r₊² + a²)`. -/
noncomputable def horizonArea (M a Q : ℝ) : ℝ :=
  4 * Real.pi * (rPlus M a Q ^ 2 + a ^ 2)

/-- Christodoulou (1970) irreducible mass `M_irr = √(A / (16π))`. -/
noncomputable def irreducibleMass (M a Q : ℝ) : ℝ :=
  Real.sqrt (horizonArea M a Q / (16 * Real.pi))

lemma rPlus_ge_mass {M a Q : ℝ} : M ≤ rPlus M a Q := by
  unfold rPlus
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2)]

lemma rPlus_pos {M a Q : ℝ} (hM : 0 < M) : 0 < rPlus M a Q :=
  lt_of_lt_of_le hM rPlus_ge_mass

/-- Key Kerr–Newman horizon identity: `r₊² + a² = 2 M r₊ - Q²` under `a² + Q² ≤ M²`. -/
lemma rPlus_sq_add_a_sq {M a Q : ℝ} (hext : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    rPlus M a Q ^ 2 + a ^ 2 = 2 * M * rPlus M a Q - Q ^ 2 := by
  unfold rPlus
  have hdisc : 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 := by linarith
  have hsq : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 :=
    Real.sq_sqrt hdisc
  nlinarith

lemma horizonArea_div_16pi (M a Q : ℝ) :
    horizonArea M a Q / (16 * Real.pi) = (rPlus M a Q ^ 2 + a ^ 2) / 4 := by
  unfold horizonArea
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

lemma irreducibleMass_sq {M a Q : ℝ} :
    irreducibleMass M a Q ^ 2 = (rPlus M a Q ^ 2 + a ^ 2) / 4 := by
  unfold irreducibleMass
  rw [horizonArea_div_16pi]
  have hnn : 0 ≤ (rPlus M a Q ^ 2 + a ^ 2) / 4 := by positivity
  exact Real.sq_sqrt hnn

lemma irreducibleMass_pos {M a Q : ℝ} (hM : 0 < M) : 0 < irreducibleMass M a Q := by
  unfold irreducibleMass
  rw [horizonArea_div_16pi]
  have hr : 0 < rPlus M a Q := rPlus_pos hM
  have hpos : 0 < (rPlus M a Q ^ 2 + a ^ 2) / 4 := by positivity
  exact Real.sqrt_pos.mpr hpos

lemma horizonArea_eq_16pi_mirr_sq (M a Q : ℝ) :
    horizonArea M a Q = 16 * Real.pi * irreducibleMass M a Q ^ 2 := by
  rw [irreducibleMass_sq]
  unfold horizonArea
  ring

lemma horizonArea_schwarzschild {m : ℝ} (hm : 0 ≤ m) :
    horizonArea m 0 0 = 16 * Real.pi * m ^ 2 := by
  unfold horizonArea rPlus
  have hsqrt : Real.sqrt (m ^ 2 - 0 ^ 2 - 0 ^ 2) = m := by
    simpa using Real.sqrt_sq hm
  rw [hsqrt]
  ring

/-! ### Theorem A: Christodoulou's (1970) Exact Irreducible Mass Identity -/

/-- **Theorem A (Christodoulou 1970 Exact Mass–Area–Spin–Charge Identity):**
For any sub-extremal Kerr–Newman black hole (`M > 0`, `a² + Q² ≤ M²`) with angular
momentum `J = M * a` and irreducible mass `M_irr = √(A / 16π)`:
`M² = (M_irr + Q² / (4 M_irr))² + J² / (4 M_irr²)`. -/
theorem christodoulou_mass_identity {M a Q : ℝ} (hM : 0 < M) (hext : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    let M_irr := irreducibleMass M a Q
    let J := M * a
    M ^ 2 = (M_irr + Q ^ 2 / (4 * M_irr)) ^ 2 + J ^ 2 / (4 * M_irr ^ 2) := by
  dsimp only
  set M_irr := irreducibleMass M a Q
  have hMirr_pos : 0 < M_irr := irreducibleMass_pos hM
  have hMirr_ne : M_irr ≠ 0 := ne_of_gt hMirr_pos
  have h4x : 4 * M_irr ^ 2 = rPlus M a Q ^ 2 + a ^ 2 := by
    have := irreducibleMass_sq (M := M) (a := a) (Q := Q)
    linarith
  have hlin : 4 * M_irr ^ 2 + Q ^ 2 = 2 * M * rPlus M a Q := by
    rw [h4x, rPlus_sq_add_a_sq hext]
    ring
  have hnum : (4 * M_irr ^ 2 + Q ^ 2) ^ 2 + 4 * (M * a) ^ 2 = 16 * M ^ 2 * M_irr ^ 2 := by
    rw [hlin]
    nlinarith [h4x]
  field_simp
  nlinarith [hnum]

/-! ### Theorem B: Penrose Process Maximum Rotational Extraction (`1 - 1/√2`) -/

/-- For uncharged Kerr (`Q = 0`, `0 < M`, `a² ≤ M²`), `M_irr² = (M² + M √(M² - a²)) / 2`. -/
lemma kerr_irreducibleMass_sq {M a : ℝ} (hext : a ^ 2 ≤ M ^ 2) :
    irreducibleMass M a 0 ^ 2 = (M ^ 2 + M * Real.sqrt (M ^ 2 - a ^ 2)) / 2 := by
  have hext' : a ^ 2 + 0 ^ 2 ≤ M ^ 2 := by linarith
  rw [irreducibleMass_sq, rPlus_sq_add_a_sq hext']
  unfold rPlus
  simp only [sq, mul_zero, sub_zero]
  ring

/-- **Theorem B (Penrose Process Maximum Rotational Extraction = `1 - 1/√2`):**
For an uncharged Kerr black hole (`Q = 0`, `0 < M`, `0 ≤ a`, `a ≤ M`):
1. `M_irr ≥ M / √2`;
2. `M_irr = M / √2 ↔ a = M` (saturated uniquely at extremal Kerr);
3. Extractable rotational energy fraction `(M - M_irr) / M ≤ 1 - 1 / √2`,
   with equality iff `a = M`. -/
theorem penrose_process_max_extraction {M a : ℝ} (hM : 0 < M) (ha0 : 0 ≤ a) (haM : a ≤ M) :
    M / Real.sqrt 2 ≤ irreducibleMass M a 0 ∧
    (irreducibleMass M a 0 = M / Real.sqrt 2 ↔ a = M) ∧
    (M - irreducibleMass M a 0) / M ≤ 1 - 1 / Real.sqrt 2 ∧
    ((M - irreducibleMass M a 0) / M = 1 - 1 / Real.sqrt 2 ↔ a = M) := by
  have hext : a ^ 2 ≤ M ^ 2 := by nlinarith
  have hsq_eq := kerr_irreducibleMass_sq hext
  have hsqrt_nn : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hMirr_nn : 0 ≤ irreducibleMass M a 0 := le_of_lt (irreducibleMass_pos hM)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs_nn : 0 ≤ M / Real.sqrt 2 := div_nonneg (le_of_lt hM) (le_of_lt hsqrt2_pos)
  have hsq_rhs : (M / Real.sqrt 2) ^ 2 = M ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq_le : (M / Real.sqrt 2) ^ 2 ≤ irreducibleMass M a 0 ^ 2 := by
    rw [hsq_rhs, hsq_eq]
    nlinarith
  have hle : M / Real.sqrt 2 ≤ irreducibleMass M a 0 := by
    nlinarith [sq_nonneg (irreducibleMass M a 0 - M / Real.sqrt 2)]
  have heq_iff : irreducibleMass M a 0 = M / Real.sqrt 2 ↔ a = M := by
    constructor
    · intro h
      have hsq : irreducibleMass M a 0 ^ 2 = (M / Real.sqrt 2) ^ 2 := by rw [h]
      rw [hsq_eq, hsq_rhs] at hsq
      have hsr0 : Real.sqrt (M ^ 2 - a ^ 2) = 0 := by nlinarith
      have hdiff0 : M ^ 2 - a ^ 2 = 0 := by
        have hsub : 0 ≤ M ^ 2 - a ^ 2 := by linarith
        have := Real.sq_sqrt hsub
        nlinarith
      nlinarith
    · intro h
      subst h
      have hsq : irreducibleMass a a 0 ^ 2 = (a / Real.sqrt 2) ^ 2 := by
        rw [hsq_eq, hsq_rhs]
        simp
      nlinarith
  have hfrac_le : (M - irreducibleMass M a 0) / M ≤ 1 - 1 / Real.sqrt 2 := by
    have hM_ne : M ≠ 0 := ne_of_gt hM
    rw [sub_div, div_self hM_ne]
    have hdiv : 1 / Real.sqrt 2 ≤ irreducibleMass M a 0 / M := by
      rw [le_div_iff₀ hM]
      have : 1 / Real.sqrt 2 * M = M / Real.sqrt 2 := by ring
      linarith
    linarith
  have hfrac_eq : (M - irreducibleMass M a 0) / M = 1 - 1 / Real.sqrt 2 ↔ a = M := by
    rw [← heq_iff]
    have hM_ne : M ≠ 0 := ne_of_gt hM
    constructor
    · intro h
      have h1 : irreducibleMass M a 0 / M = 1 / Real.sqrt 2 := by
        rw [sub_div, div_self hM_ne] at h
        linarith
      have h2 := congr_arg (fun x => x * M) h1
      field_simp at h2 ⊢
      linarith
    · intro h
      rw [h]
      field_simp
  exact ⟨hle, heq_iff, hfrac_le, hfrac_eq⟩

/-! ### Theorem D: Kerr–Newman Penrose Inequality Saturation -/

/-- **Theorem D (Kerr–Newman Penrose Inequality & Unique Schwarzschild Saturation):**
For all sub-extremal Kerr–Newman black holes (`M > 0`, `a² + Q² ≤ M²`):
1. `√(A / (16π)) ≤ M` (equivalently `A ≤ 16π M²`);
2. Equality holds **if and only if** `a = 0 ∧ Q = 0` (Schwarzschild). -/
theorem kerr_newman_penrose_inequality_saturation {M a Q : ℝ} (hM : 0 < M)
    (hext : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    Real.sqrt (horizonArea M a Q / (16 * Real.pi)) ≤ M ∧
    (Real.sqrt (horizonArea M a Q / (16 * Real.pi)) = M ↔ a = 0 ∧ Q = 0) := by
  change irreducibleMass M a Q ≤ M ∧ (irreducibleMass M a Q = M ↔ a = 0 ∧ Q = 0)
  have hMirr_pos : 0 < irreducibleMass M a Q := irreducibleMass_pos hM
  have hMirr_ne : irreducibleMass M a Q ≠ 0 := ne_of_gt hMirr_pos
  have hid := christodoulou_mass_identity hM hext
  have hexpand :
      M ^ 2 - irreducibleMass M a Q ^ 2 =
        Q ^ 2 / 2 + Q ^ 4 / (16 * irreducibleMass M a Q ^ 2) +
        (M * a) ^ 2 / (4 * irreducibleMass M a Q ^ 2) := by
    have h1 : (irreducibleMass M a Q + Q ^ 2 / (4 * irreducibleMass M a Q)) ^ 2 =
        irreducibleMass M a Q ^ 2 + Q ^ 2 / 2 + Q ^ 4 / (16 * irreducibleMass M a Q ^ 2) := by
      field_simp
      ring
    linarith
  have hterm1 : 0 ≤ Q ^ 2 / 2 := by positivity
  have hterm2 : 0 ≤ Q ^ 4 / (16 * irreducibleMass M a Q ^ 2) := by positivity
  have hterm3 : 0 ≤ (M * a) ^ 2 / (4 * irreducibleMass M a Q ^ 2) := by positivity
  have hsq_le : irreducibleMass M a Q ^ 2 ≤ M ^ 2 := by linarith
  have hle : irreducibleMass M a Q ≤ M := by
    nlinarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hzero : M ^ 2 - irreducibleMass M a Q ^ 2 = 0 := by rw [heq]; ring
    have hQ2 : Q ^ 2 / 2 = 0 := by linarith
    have ha2 : (M * a) ^ 2 / (4 * irreducibleMass M a Q ^ 2) = 0 := by linarith
    have hQ : Q = 0 := by nlinarith
    have hMa : M * a = 0 := by
      have hpos : 0 < 4 * irreducibleMass M a Q ^ 2 := by positivity
      have hmul : (M * a) ^ 2 = 0 := by
        rw [div_eq_zero_iff] at ha2
        rcases ha2 with h | h
        · exact h
        · linarith
      nlinarith
    have ha : a = 0 := (mul_eq_zero.mp hMa).resolve_left (ne_of_gt hM)
    exact ⟨ha, hQ⟩
  · rintro ⟨ha, hQ⟩
    subst ha; subst hQ
    have hsq_eq : M ^ 2 - irreducibleMass M 0 0 ^ 2 = 0 := by
      rw [hexpand]
      simp
    nlinarith

lemma horizonArea_le_schwarzschild {M a Q : ℝ} (hM : 0 < M) (hext : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    horizonArea M a Q ≤ 16 * Real.pi * M ^ 2 := by
  have hle := (kerr_newman_penrose_inequality_saturation hM hext).1
  change irreducibleMass M a Q ≤ M at hle
  have hMirr_nn : 0 ≤ irreducibleMass M a Q := le_of_lt (irreducibleMass_pos hM)
  rw [horizonArea_eq_16pi_mirr_sq]
  have hsq : irreducibleMass M a Q ^ 2 ≤ M ^ 2 := by nlinarith
  have hpi : 0 ≤ 16 * Real.pi := by positivity
  exact mul_le_mul_of_nonneg_left hsq hpi

/-! ### Theorem C: Hawking (1971) Area Theorem & 29.29% Merger Radiation Bound -/

/-- **Hawking (1971) Horizon Non-Negativity Lemma (via Null Raychaudhuri Blow-Up):**
If an event horizon's future null generators are future-complete (`∀ t ≥ 0`) and satisfy
the null Raychaudhuri Riccati inequality `θ' t ≤ -(1/2) * (θ t)^2` (from the Null
Convergence Condition), then the horizon expansion must be non-negative everywhere:
`∀ t ≥ 0, 0 ≤ θ t`. -/
theorem horizon_expansion_nonneg {θ θ' : ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, HasDerivAt θ (θ' t) t)
    (hric : ∀ t ≥ 0, θ' t ≤ -(1 / 2) * (θ t) ^ 2) :
    ∀ t ≥ 0, 0 ≤ θ t := by
  intro t₀ ht₀
  by_contra hneg
  push Not at hneg
  let φ : ℝ → ℝ := fun s => θ (t₀ + s)
  let φ' : ℝ → ℝ := fun s => θ' (t₀ + s)
  let L : ℝ := 2 / |θ t₀|
  have hφderiv : ∀ s ∈ Icc 0 L, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hts : t₀ + s ≥ 0 := by linarith [hs.1]
    have hcomp := (hderiv (t₀ + s) hts).comp_const_add t₀ s
    simpa [φ, φ'] using hcomp
  have hφric : ∀ s ∈ Icc 0 L, φ' s ≤ -(1 / 2) * (φ s) ^ 2 := by
    intro s hs
    exact hric (t₀ + s) (by linarith [hs.1])
  have hφ0 : φ 0 = θ t₀ := by simp [φ]
  exact null_raychaudhuri_blowup hneg hφ0 hφderiv hφric le_rfl

/-- **Hawking (1971) Horizon Area Monotonicity:**
If cross-sectional area `A : ℝ → ℝ` has non-negative derivative `A'(t) = θ_avg(t) * A(t) ≥ 0`
(coming from `θ ≥ 0` on the horizon and `A ≥ 0`), then `A t₁ ≤ A t₂` for `0 ≤ t₁ ≤ t₂`. -/
theorem horizon_area_monotone {A A' : ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hderiv : ∀ t ∈ Icc t₁ t₂, HasDerivAt A (A' t) t)
    (hnonneg : ∀ t ∈ Icc t₁ t₂, 0 ≤ A' t) :
    A t₁ ≤ A t₂ := by
  have hmono : MonotoneOn A (Icc t₁ t₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂)
    · intro t ht'
      exact (hderiv t ht').continuousAt.continuousWithinAt
    · intro t ht'
      exact (hderiv t (interior_subset ht')).differentiableAt.differentiableWithinAt
    · intro t ht'
      have ht'' : t ∈ Icc t₁ t₂ := interior_subset ht'
      rw [(hderiv t ht'').deriv]
      exact hnonneg t ht''
  exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- **Theorem C.1 (Hawking 1971 Equal-Mass Schwarzschild Merger Bound):**
When two equal-mass non-spinning black holes (`M₁ = M₂ = m > 0`) merge into a sub-extremal
Kerr–Newman remnant `(M_f, a_f, Q_f)` satisfying Hawking's area inequality
`A_f ≥ A₁ + A₂`:
1. The final remnant mass satisfies `M_f ≥ √2 * m`;
2. The fractional gravitational-wave radiation efficiency `η = (2m - M_f) / (2m)` satisfies
   `η ≤ 1 - 1 / √2`. -/
theorem hawking_merger_equal_mass_bound {m M_f a_f Q_f : ℝ}
    (hm : 0 < m) (hMf : 0 < M_f) (hext : a_f ^ 2 + Q_f ^ 2 ≤ M_f ^ 2)
    (harea : horizonArea m 0 0 + horizonArea m 0 0 ≤ horizonArea M_f a_f Q_f) :
    Real.sqrt 2 * m ≤ M_f ∧ (2 * m - M_f) / (2 * m) ≤ 1 - 1 / Real.sqrt 2 := by
  have hA1 : horizonArea m 0 0 = 16 * Real.pi * m ^ 2 :=
    horizonArea_schwarzschild (le_of_lt hm)
  have hAf_le : horizonArea M_f a_f Q_f ≤ 16 * Real.pi * M_f ^ 2 :=
    horizonArea_le_schwarzschild hMf hext
  have h16pi_pos : 0 < 16 * Real.pi := by positivity
  have hsq : 2 * m ^ 2 ≤ M_f ^ 2 := by
    have : 16 * Real.pi * (2 * m ^ 2) ≤ 16 * Real.pi * M_f ^ 2 := by
      linarith
    exact le_of_mul_le_mul_left this h16pi_pos
  have hsqrt2_sq : (Real.sqrt 2 * m) ^ 2 = 2 * m ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt2_m_nn : 0 ≤ Real.sqrt 2 * m := by positivity
  have hmass : Real.sqrt 2 * m ≤ M_f := by
    nlinarith [sq_nonneg (M_f - Real.sqrt 2 * m)]
  refine ⟨hmass, ?_⟩
  have h2m_pos : 0 < 2 * m := by linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ h2m_pos]
  have hcalc : (1 - 1 / Real.sqrt 2) * (2 * m) = 2 * m - Real.sqrt 2 * m := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith
  linarith

/-- **Theorem C.2 (Exact Numeric Verification of the 29.29% Bound):**
`0.2928 < 1 - 1 / √2 < 0.2930`. -/
theorem hawking_efficiency_numeric_bounds :
    (0.2928 : ℝ) < 1 - 1 / Real.sqrt 2 ∧ 1 - 1 / Real.sqrt 2 < (0.2930 : ℝ) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (1.4142 : ℝ) < Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2 < (1.4143 : ℝ) := by nlinarith
  constructor
  · have h1 : 1 / Real.sqrt 2 < (0.7072 : ℝ) := by
      rw [div_lt_iff₀ hsqrt2_pos]
      nlinarith
    linarith
  · have h2 : (0.7070 : ℝ) < 1 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hsqrt2_pos]
      nlinarith
    linarith

end PenroseLean.Singularities
