import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Schurger (2012) Leaky Stochastic Accumulator & Back-Averaging Ramp Theorem

This module formalizes the discrete-time **Schurger–Sitt–Dehaene (2012)** leaky stochastic
accumulator model of Libet's Readiness Potential (discussed by Penrose in his Nov 3, 2025 TOE interview):
$$X_0 = 0, \qquad X_{t+1} = (1 - \lambda) X_t + I + \sigma \varepsilon_t,
\qquad \varepsilon_t \in \{-1, +1\} \text{ i.i.d. symmetric.}$$

We prove:
1. **Unconditional Zero Mean (`unconditional_mean_zero`):**
   Under zero drift (`I = 0`), the unconditional expectation vanishes identically at every
   time step: `E[X_t] = 0` for all `t`.
2. **General Back-Averaging Ramp Theorem (`schurger_back_averaging_ramp`):**
   Conditioning a zero-drift (`I = 0`) leaky stochastic accumulator (`0 ≤ λ < 1`, `σ > 0`,
   threshold `θ > σ`) on first-hitting time `τ = T` strictly induces a positive pre-threshold
   expected trajectory:
   `E[X_{T-1} | τ = T] ≥ (θ - σ) / (1 - λ) > 0 = E[X_0]`.
3. **Multi-Step Backward Ramp Bound (`schurger_multistep_back_averaging_ramp`):**
   For any lag `k ≤ T` such that `(I + σ) ∑_{j < k} (1 - λ)^j < θ`,
   `E[X_{T-k} | τ = T] ≥ (θ - (I + σ) ∑_{j < k} (1 - λ)^j) / (1 - λ)^k > 0`.
4. **Explicit Concrete Witnesses:**
   - A genuine leaky zero-drift accumulator (`λ = 1/4, I = 0, σ = 1, θ = 2, T = 3`) with
     nonempty hitting event and strict positive pre-threshold expectations at lags `k = 1, 2`;
   - An exact multi-path unbiased random walk (`λ = 0, I = 0, σ = 1, θ = 3, T = 5`, 3 distinct
     first-hitting paths) exhibiting the strictly increasing 5-step conditional ramp
     `0 < 1/3 < 2/3 < 1 < 2 < 3` while `E[X_t] = 0` unconditionally at every time `t`.
-/

namespace PenroseLean.Godel

/-! ### Discrete-Time Leaky Stochastic Accumulator Model -/

/-- Sample space of length-`T` binary noise sequences (`2^T` equiprobable paths). -/
abbrev NoisePath (T : ℕ) := Fin T → Bool

/-- Symmetric Rademacher noise step `ε ∈ {-1, +1}`. -/
def noiseStep (b : Bool) : ℝ :=
  if b then 1 else -1

lemma noiseStep_le_one (b : Bool) : noiseStep b ≤ 1 := by
  cases b <;> norm_num [noiseStep]

lemma noiseStep_not (b : Bool) : noiseStep (!b) = -noiseStep b := by
  cases b <;> norm_num [noiseStep]

/-- Discrete-time leaky stochastic accumulator trajectory:
`X_0 = 0`, `X_{t+1} = (1 - λ) X_t + I + σ ε_t` for `t < T`. -/
def accTraj (lam drift σ : ℝ) {T : ℕ} (ω : NoisePath T) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
      if h : t < T then
        (1 - lam) * accTraj lam drift σ ω t + drift + σ * noiseStep (ω ⟨t, h⟩)
      else
        accTraj lam drift σ ω t

lemma accTraj_zero (lam drift σ : ℝ) {T : ℕ} (ω : NoisePath T) :
    accTraj lam drift σ ω 0 = 0 := rfl

lemma accTraj_succ_of_lt (lam drift σ : ℝ) {T : ℕ} (ω : NoisePath T) {t : ℕ} (ht : t < T) :
    accTraj lam drift σ ω (t + 1) =
      (1 - lam) * accTraj lam drift σ ω t + drift + σ * noiseStep (ω ⟨t, ht⟩) := by
  simp [accTraj, ht]

/-- Sign-flip involution on noise paths (`ω ↦ !ω`). -/
def flipPath {T : ℕ} (ω : NoisePath T) : NoisePath T :=
  fun i => !(ω i)

lemma flipPath_involutive (T : ℕ) : Function.Involutive (@flipPath T) := by
  intro ω
  funext i
  simp [flipPath]

/-- Under zero drift (`I = 0`), the accumulator trajectory is odd under path sign-flip. -/
lemma accTraj_zero_drift_flip (lam σ : ℝ) {T : ℕ} (ω : NoisePath T) (t : ℕ) :
    accTraj lam 0 σ (flipPath ω) t = -accTraj lam 0 σ ω t := by
  induction t with
  | zero => simp [accTraj]
  | succ t ih =>
      by_cases ht : t < T
      · simp only [accTraj_succ_of_lt _ _ _ _ ht, ih, flipPath, noiseStep_not]
        ring
      · simp [accTraj, ht, ih]

/-- Unconditional expectation under uniform probability on `NoisePath T`. -/
noncomputable def uncondMean {T : ℕ} (f : NoisePath T → ℝ) : ℝ :=
  (∑ ω : NoisePath T, f ω) / (Fintype.card (NoisePath T) : ℝ)

/-- **Unconditional Zero-Mean Theorem:**
For zero drift (`I = 0`), the unconditional expected accumulator state vanishes identically
at every time `t`: `E[X_t] = 0`. -/
theorem unconditional_mean_zero (lam σ : ℝ) (T t : ℕ) :
    uncondMean (fun ω : NoisePath T => accTraj lam 0 σ ω t) = 0 := by
  unfold uncondMean
  have hsum : ∑ ω : NoisePath T, accTraj lam 0 σ ω t = 0 := by
    let e : NoisePath T ≃ NoisePath T :=
      (flipPath_involutive T).toPerm
    have h1 : ∑ ω : NoisePath T, accTraj lam 0 σ (e ω) t =
        ∑ ω : NoisePath T, accTraj lam 0 σ ω t :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have h2 : ∑ ω : NoisePath T, accTraj lam 0 σ (e ω) t =
        -(∑ ω : NoisePath T, accTraj lam 0 σ ω t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      exact accTraj_zero_drift_flip lam σ ω t
    linarith
  rw [hsum, zero_div]

/-! ### First-Hitting Time Event & Conditional Expectation -/

/-- Path `ω` first crosses threshold `θ` at time `T` (`τ(ω) = T`). -/
def hitsAt (lam drift σ θ : ℝ) {T : ℕ} (ω : NoisePath T) : Prop :=
  (∀ t : ℕ, t < T → accTraj lam drift σ ω t < θ) ∧ θ ≤ accTraj lam drift σ ω T

/-- The finite event `{ω : τ(ω) = T}` inside `NoisePath T`. -/
noncomputable def hittingEvent (lam drift σ θ : ℝ) (T : ℕ) : Finset (NoisePath T) :=
  by
    classical
    exact Finset.univ.filter (fun ω => hitsAt lam drift σ θ ω)

/-- Conditional expectation `E[f | S]` over a finite event `S ⊆ NoisePath T`. -/
noncomputable def condMean {T : ℕ} (S : Finset (NoisePath T)) (f : NoisePath T → ℝ) : ℝ :=
  (∑ ω ∈ S, f ω) / (S.card : ℝ)

lemma condMean_const {T : ℕ} {S : Finset (NoisePath T)} (hS : S.Nonempty) (c : ℝ) :
    condMean S (fun _ => c) = c := by
  unfold condMean
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  field_simp

lemma condMean_ge_of_forall_ge {T : ℕ} {S : Finset (NoisePath T)} (hS : S.Nonempty)
    {f : NoisePath T → ℝ} {c : ℝ} (hf : ∀ ω ∈ S, c ≤ f ω) :
    c ≤ condMean S f := by
  unfold condMean
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  rw [le_div_iff₀ hcard_pos]
  calc
    c * (S.card : ℝ) = ∑ _ω ∈ S, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω ∈ S, f ω := Finset.sum_le_sum hf

/-! ### Pointwise & Multi-Step Backward Threshold Bounds -/

/-- One-step upper bound on accumulator growth: for `σ ≥ 0` and `t < T`,
`X_{t+1} ≤ (1 - λ) X_t + I + σ`. -/
lemma accTraj_step_upper {lam drift σ : ℝ} (hσ : 0 ≤ σ) {T : ℕ} (ω : NoisePath T)
    {t : ℕ} (ht : t < T) :
    accTraj lam drift σ ω (t + 1) ≤ (1 - lam) * accTraj lam drift σ ω t + drift + σ := by
  rw [accTraj_succ_of_lt _ _ _ _ ht]
  have hstep : noiseStep (ω ⟨t, ht⟩) ≤ 1 := noiseStep_le_one _
  nlinarith

/-- Multi-step backward upper bound: for `0 ≤ 1 - λ`, `0 ≤ σ`, and `k ≤ T`,
`X_T ≤ (1 - λ)^k * X_{T - k} + (I + σ) * ∑_{j < k} (1 - λ)^j`. -/
lemma accTraj_multistep_upper {lam drift σ : ℝ} (hlam : lam ≤ 1) (hσ : 0 ≤ σ)
    {T : ℕ} (ω : NoisePath T) :
    ∀ k : ℕ, k ≤ T →
      accTraj lam drift σ ω T ≤
        (1 - lam) ^ k * accTraj lam drift σ ω (T - k) +
        (drift + σ) * ∑ j ∈ Finset.range k, (1 - lam) ^ j := by
  intro k hk
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hkT : k ≤ T := Nat.le_of_succ_le hk
      have hsub_lt : T - (k + 1) < T := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hk)
        (Nat.zero_lt_succ k)
      have hsub_succ : T - (k + 1) + 1 = T - k := by omega
      have hstep := accTraj_step_upper (lam := lam) (drift := drift) hσ ω hsub_lt
      rw [hsub_succ] at hstep
      have h1ml : 0 ≤ 1 - lam := by linarith
      have hpow_nn : 0 ≤ (1 - lam) ^ k := pow_nonneg h1ml k
      have hih := ih hkT
      have hmul : (1 - lam) ^ k * accTraj lam drift σ ω (T - k) ≤
          (1 - lam) ^ k * ((1 - lam) * accTraj lam drift σ ω (T - (k + 1)) + drift + σ) :=
        mul_le_mul_of_nonneg_left hstep hpow_nn
      rw [Finset.sum_range_succ, pow_succ]
      linarith

/-- **Multi-Step Back-Averaging Ramp Theorem (Schurger 2012):**
Conditioning a leaky stochastic accumulator (`λ < 1`, `σ ≥ 0`) on a nonempty first-hitting
event `S = {τ = T}` forces a strictly positive pre-threshold expected trajectory at every
lag `k ≤ T` where `θ > (I + σ) * ∑_{j < k} (1 - λ)^j`. -/
theorem schurger_multistep_back_averaging_ramp
    {lam drift σ θ : ℝ} (hlam : lam < 1) (hσ : 0 ≤ σ) {T k : ℕ} (hk : k ≤ T)
    (hS : (hittingEvent lam drift σ θ T).Nonempty) :
    (θ - (drift + σ) * ∑ j ∈ Finset.range k, (1 - lam) ^ j) / (1 - lam) ^ k ≤
      condMean (hittingEvent lam drift σ θ T) (fun ω => accTraj lam drift σ ω (T - k)) := by
  have h1ml_pos : 0 < 1 - lam := by linarith
  have hpow_pos : 0 < (1 - lam) ^ k := pow_pos h1ml_pos k
  apply condMean_ge_of_forall_ge hS
  intro ω hω
  have hhit : hitsAt lam drift σ θ ω := by
    classical
    exact (Finset.mem_filter.mp hω).2
  have hup := accTraj_multistep_upper (drift := drift) (le_of_lt hlam) hσ ω k hk
  rw [div_le_iff₀ hpow_pos]
  linarith [hhit.2]

/-- **Main Back-Averaging Ramp Theorem (Zero-Drift Leaky Accumulator):**
For ANY zero-drift (`I = 0`) leaky stochastic accumulator with `λ < 1`, `σ > 0`, threshold
`θ > σ`, and horizon `T ≥ 1` whose first-hitting event `S = {τ = T}` is nonempty:
1. Unconditional mean is `0` at every time `t` (`E[X_t] = 0`);
2. Conditional mean at `t = 0` is `0` (`E[X_0 | τ = T] = 0`);
3. Pre-threshold conditional mean satisfies `E[X_{T-1} | τ = T] ≥ (θ - σ) / (1 - λ) > 0`;
4. Strictly positive pre-threshold ramp: `E[X_{T-1} | τ = T] > E[X_0]`. -/
theorem schurger_back_averaging_ramp
    {lam σ θ : ℝ} (hlam : lam < 1) (hσ : 0 < σ) (hθ : σ < θ) {T : ℕ} (hT : 1 ≤ T)
    (hS : (hittingEvent lam 0 σ θ T).Nonempty) :
    (∀ t : ℕ, uncondMean (fun ω : NoisePath T => accTraj lam 0 σ ω t) = 0) ∧
    condMean (hittingEvent lam 0 σ θ T) (fun ω => accTraj lam 0 σ ω 0) = 0 ∧
    (θ - σ) / (1 - lam) ≤
      condMean (hittingEvent lam 0 σ θ T) (fun ω => accTraj lam 0 σ ω (T - 1)) ∧
    uncondMean (fun ω : NoisePath T => accTraj lam 0 σ ω 0) <
      condMean (hittingEvent lam 0 σ θ T) (fun ω => accTraj lam 0 σ ω (T - 1)) := by
  have hmulti := schurger_multistep_back_averaging_ramp hlam (le_of_lt hσ) hT hS
  simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one] at hmulti
  have h1ml_pos : 0 < 1 - lam := by linarith
  have hpos : 0 < (θ - σ) / (1 - lam) := div_pos (by linarith) h1ml_pos
  have hcond0 : condMean (hittingEvent lam 0 σ θ T) (fun ω => accTraj lam 0 σ ω 0) = 0 := by
    simpa [accTraj_zero] using condMean_const hS 0
  refine ⟨fun t => unconditional_mean_zero lam σ T t, hcond0, hmulti, ?_⟩
  rw [unconditional_mean_zero]
  linarith

/-! ### Explicit Concrete Witnesses (Leaky Accumulator & Multi-Path Random Walk) -/

/-- **Concrete Leaky Zero-Drift Witness (`λ = 1/4, I = 0, σ = 1, θ = 2, T = 3`):**
Proves the hitting event is nonempty (witnessed by `allTrue`) and yields explicit strictly
positive pre-threshold conditional expectations at both `t = 1` (`≥ 4/9`) and `t = 2` (`≥ 4/3`)
while unconditional `E[X_t] = 0` at every time step. -/
theorem schurger_leaky_witness :
    let S := hittingEvent (1 / 4) 0 1 2 3
    S.Nonempty ∧
    (4 / 9 : ℝ) ≤ condMean S (fun ω => accTraj (1 / 4) 0 1 ω 1) ∧
    (4 / 3 : ℝ) ≤ condMean S (fun ω => accTraj (1 / 4) 0 1 ω 2) ∧
    (∀ t : ℕ, uncondMean (fun ω : NoisePath 3 => accTraj (1 / 4) 0 1 ω t) = 0) := by
  dsimp only
  let ω₀ : NoisePath 3 := fun _ => true
  have hhit : hitsAt (1 / 4) 0 1 2 ω₀ := by
    refine ⟨?_, ?_⟩
    · intro t ht
      interval_cases t <;>
        norm_num [accTraj, noiseStep, ω₀]
    · norm_num [accTraj, noiseStep, ω₀]
  have hS : (hittingEvent (1 / 4) 0 1 2 3).Nonempty := by
    refine ⟨ω₀, ?_⟩
    classical
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhit⟩
  have hk1 := schurger_multistep_back_averaging_ramp (lam := 1 / 4) (drift := 0) (σ := 1)
    (θ := 2) (T := 3) (k := 1) (by norm_num) (by norm_num) (by decide) hS
  have hk2 := schurger_multistep_back_averaging_ramp (lam := 1 / 4) (drift := 0) (σ := 1)
    (θ := 2) (T := 3) (k := 2) (by norm_num) (by norm_num) (by decide) hS
  have h1 : (4 / 3 : ℝ) ≤ condMean (hittingEvent (1 / 4) 0 1 2 3)
      (fun ω => accTraj (1 / 4) 0 1 ω 2) := by
    norm_num [Finset.sum_range_one] at hk1
    exact hk1
  have h2 : (4 / 9 : ℝ) ≤ condMean (hittingEvent (1 / 4) 0 1 2 3)
      (fun ω => accTraj (1 / 4) 0 1 ω 1) := by
    norm_num [Finset.sum_range_succ] at hk2
    exact hk2
  exact ⟨hS, h2, h1, fun t => unconditional_mean_zero (1 / 4) 1 3 t⟩

/-- Helper: exact evaluation of `accTraj 0 0 1` on a 5-step path as a sum of `±1` steps. -/
private def p1 : NoisePath 5 := fun i => i.val ≠ 0
private def p2 : NoisePath 5 := fun i => i.val ≠ 1
private def p3 : NoisePath 5 := fun i => i.val ≠ 2

private lemma accTraj_rw5_eval (ω : NoisePath 5) :
    accTraj 0 0 1 ω 1 = noiseStep (ω 0) ∧
    accTraj 0 0 1 ω 2 = noiseStep (ω 0) + noiseStep (ω 1) ∧
    accTraj 0 0 1 ω 3 = noiseStep (ω 0) + noiseStep (ω 1) + noiseStep (ω 2) ∧
    accTraj 0 0 1 ω 4 =
      noiseStep (ω 0) + noiseStep (ω 1) + noiseStep (ω 2) + noiseStep (ω 3) ∧
    accTraj 0 0 1 ω 5 =
      noiseStep (ω 0) + noiseStep (ω 1) + noiseStep (ω 2) +
        noiseStep (ω 3) + noiseStep (ω 4) := by
  have h1 : accTraj 0 0 1 ω 1 = noiseStep (ω 0) := by
    rw [accTraj_succ_of_lt _ _ _ _ (by decide : 0 < 5), accTraj_zero]; simp
  have h2 : accTraj 0 0 1 ω 2 = noiseStep (ω 0) + noiseStep (ω 1) := by
    rw [accTraj_succ_of_lt _ _ _ _ (by decide : 1 < 5), h1]; simp
  have h3 : accTraj 0 0 1 ω 3 = noiseStep (ω 0) + noiseStep (ω 1) + noiseStep (ω 2) := by
    rw [accTraj_succ_of_lt _ _ _ _ (by decide : 2 < 5), h2]; simp
  have h4 : accTraj 0 0 1 ω 4 =
      noiseStep (ω 0) + noiseStep (ω 1) + noiseStep (ω 2) + noiseStep (ω 3) := by
    rw [accTraj_succ_of_lt _ _ _ _ (by decide : 3 < 5), h3]; simp
  have h5 : accTraj 0 0 1 ω 5 =
      noiseStep (ω 0) + noiseStep (ω 1) + noiseStep (ω 2) +
        noiseStep (ω 3) + noiseStep (ω 4) := by
    rw [accTraj_succ_of_lt _ _ _ _ (by decide : 4 < 5), h4]; simp
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma hitsAt_rw5_iff (ω : NoisePath 5) :
    hitsAt 0 0 1 3 ω ↔ ω = p1 ∨ ω = p2 ∨ ω = p3 := by
  rcases accTraj_rw5_eval ω with ⟨_, _, he3, _, he5⟩
  constructor
  · intro ⟨hbefore, hend⟩
    have h3 : accTraj 0 0 1 ω 3 < 3 := hbefore 3 (by decide)
    rw [he3] at h3
    rw [he5] at hend
    cases hb0 : ω 0 <;> cases hb1 : ω 1 <;> cases hb2 : ω 2 <;>
      cases hb3 : ω 3 <;> cases hb4 : ω 4 <;>
      simp only [hb0, hb1, hb2, hb3, hb4, noiseStep, Bool.false_eq_true, ↓reduceIte] at h3 hend
    all_goals try linarith
    · left
      funext i; fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
    · right; left
      funext i; fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
    · right; right
      funext i; fin_cases i
      · exact hb0
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
  · rintro (rfl | rfl | rfl) <;>
    refine ⟨fun t ht => by interval_cases t <;> norm_num [accTraj, noiseStep, p1, p2, p3],
      by norm_num [accTraj, noiseStep, p1, p2, p3]⟩

/-- **Exact Multi-Path Back-Averaging Ramp Witness (`λ = 0, I = 0, σ = 1, θ = 3, T = 5`):**
For a pure unbiased symmetric random walk (`E[X_t] = 0` for all `t`), the first-hitting
event `{τ = 5}` consists of exactly 3 distinct paths (`p1, p2, p3`), and the conditional
back-averaged trajectory exhibits a strictly increasing 5-step Readiness-Potential-like ramp:
`E[X_0 | τ = 5] = 0 < 1/3 = E[X_1 | τ = 5] < 2/3 = E[X_2 | τ = 5] < 1 = E[X_3 | τ = 5]`
`< 2 = E[X_4 | τ = 5] < 3 = E[X_5 | τ = 5]`. -/
theorem schurger_multipath_exact_ramp :
    let S := hittingEvent 0 0 1 3 5
    S.card = 3 ∧
    condMean S (fun ω => accTraj 0 0 1 ω 0) = 0 ∧
    condMean S (fun ω => accTraj 0 0 1 ω 1) = 1 / 3 ∧
    condMean S (fun ω => accTraj 0 0 1 ω 2) = 2 / 3 ∧
    condMean S (fun ω => accTraj 0 0 1 ω 3) = 1 ∧
    condMean S (fun ω => accTraj 0 0 1 ω 4) = 2 ∧
    condMean S (fun ω => accTraj 0 0 1 ω 5) = 3 := by
  dsimp only
  have h12 : p1 ≠ p2 := by
    intro h; have := congr_fun h ⟨0, by decide⟩; simp [p1, p2] at this
  have h13 : p1 ≠ p3 := by
    intro h; have := congr_fun h ⟨0, by decide⟩; simp [p1, p3] at this
  have h23 : p2 ≠ p3 := by
    intro h; have := congr_fun h ⟨1, by decide⟩; simp [p2, p3] at this
  have hSeq : hittingEvent 0 0 1 3 5 = {p1, p2, p3} := by
    ext ω
    classical
    simp only [hittingEvent, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact hitsAt_rw5_iff ω
  rw [hSeq]
  have hcard : ({p1, p2, p3} : Finset (NoisePath 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hsum : ∀ f : NoisePath 5 → ℝ,
      ∑ ω ∈ ({p1, p2, p3} : Finset (NoisePath 5)), f ω = f p1 + f p2 + f p3 := by
    intro f
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp [h23]
    · simp [h12, h13]
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [condMean, hcard, hsum] <;>
    norm_num [accTraj, noiseStep, p1, p2, p3]

end PenroseLean.Godel
