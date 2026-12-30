import PenroseLean.QuantumReality.DiosiPenroseSelfEnergy
import PenroseLean.QuantumReality.GHZHardyObstruction

/-!
# Frauchiger–Renner (2018) No-Go Theorem & Diósi–Penrose OR Threshold Escape

This module formalizes the finite-dimensional 4-agent Frauchiger–Renner (2018) Wigner's-friend
paradox (`F̄, F, W̄, W`) and analyzes how Penrose's Diósi–Penrose Objective Reduction (DP-OR)
threshold `(E_G, t_exp, ℏ)` and "Two Realities" ontology resolve it:

1. **Exact 4-Agent Quantum State & Measurement Projectors** (`frState`, `projFBar`, `projF`,
   `projWBar`, `projW`) on `ℂ⁴` (`Fin 2 × Fin 2 → ℂ`):
   `|Ψ_FR⟩ = (1/√3) (|h, ↓⟩ + |t, ↓⟩ + |t, ↑⟩)`.
2. **Exact Born Probabilities & Certainty Chains** (`fr_quantum_probabilities`):
   * Positive overlap: `P(w̄ = ok, w = ok) = 1/12 > 0`;
   * `P(r = tails, w = ok) = 0` (`r = tails ⟹ w = fail` with certainty);
   * `P(r = heads, z = up) = 0` (`z = up ⟹ r = tails` with certainty);
   * `P(w̄ = ok, z = down) = 0` (`w̄ = ok ⟹ z = up` with certainty).
3. **Frauchiger–Renner Contradiction** (`frauchiger_renner_contradiction`):
   Proves `Assumptions_Q_S_C → False` directly from the verified quantum probability table.
4. **DP-OR Threshold Escape Theorem** (`dp_or_macroscopic_escape`,
   `dp_or_mesoscopic_open_regime`, `two_realities_dp_or_global_consistency`):
   * In the **macroscopic regime** (`E_G * t_exp ≥ ℏ`, equivalently `t_exp ≥ τ_DP`), imposing
     the DP-OR collapse axiom `E_G * t_exp ≥ ℏ → ¬ Q_macro` cleanly escapes the contradiction
     with an explicit consistent model satisfying `(S)` and `(C)`.
   * In the **mesoscopic regime** (`E_G * t_exp < ℏ`, equivalently `t_exp < τ_DP`), the DP-OR
     axiom does not fire, so retaining `Q_macro ∧ S ∧ C` still yields `False`.
   * Under Penrose's **Two Realities + DP-OR** rule (`Q_macro ↔ E_G * t_exp < ℏ` and
     classical single-outcome lab reality `S_lab ↔ E_G * t_exp ≥ ℏ`), the contradiction is
     globally excluded across ALL mass/time scales `(E_G, t_exp, ℏ)`.
-/

noncomputable section

namespace PenroseLean.QuantumReality

open Matrix Complex Real

/-! ## 1. 4-Agent Frauchiger–Renner Outcomes, State, and Measurement Projectors -/

/-- The four agents in the Frauchiger–Renner (2018) protocol. -/
inductive FRAgent
  | FBar
  | F
  | WBar
  | W
  deriving DecidableEq, Repr

/-- Coin outcome observed by `F̄`. -/
inductive CoinOutcome
  | heads
  | tails
  deriving DecidableEq, Repr

/-- Spin outcome observed by `F`. -/
inductive SpinOutcome
  | down
  | up
  deriving DecidableEq, Repr

/-- Lab-superposition outcome observed by `W̄` and `W`. -/
inductive WignerOutcome
  | ok
  | fail
  deriving DecidableEq, Repr

/-- Basis kets in lab `L̄` for `F̄`'s coin measurement (`|h⟩ = |0⟩`, `|t⟩ = |1⟩`). -/
def frCoinKet : CoinOutcome → (Fin 2 → ℂ)
  | .heads => ket0
  | .tails => ket1

/-- Basis kets in lab `L` for `F`'s spin measurement (`|↓⟩ = |0⟩`, `|↑⟩ = |1⟩`). -/
def frSpinKet : SpinOutcome → (Fin 2 → ℂ)
  | .down => ket0
  | .up => ket1

/-- Basis kets for `W̄` and `W`'s measurements:
`|ok⟩ = (|0⟩ - |1⟩)/√2 = |-⟩`, `|fail⟩ = (|0⟩ + |1⟩)/√2 = |+⟩`. -/
def frWignerKet : WignerOutcome → (Fin 2 → ℂ)
  | .ok => ketMinus
  | .fail => ketPlus

/-- Global 2-lab unitary state in the Frauchiger–Renner (2018) protocol:
`|Ψ_FR⟩ = (1/√3) (|h, ↓⟩ + |t, ↓⟩ + |t, ↑⟩)` on `Fin 2 × Fin 2 → ℂ`. -/
def frState : (Fin 2 × Fin 2) → ℂ
  | (0, 0) => ((1 / √3 : ℝ) : ℂ)
  | (0, 1) => 0
  | (1, 0) => ((1 / √3 : ℝ) : ℂ)
  | (1, 1) => ((1 / √3 : ℝ) : ℂ)

/-- Rank-2 measurement projectors on `L̄ ⊗ L` for the four agents `F̄, F, W̄, W`. -/
def projFBar (r : CoinOutcome) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (rayProj (frCoinKet r)) 1

def projF (z : SpinOutcome) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat 1 (rayProj (frSpinKet z))

def projWBar (wb : WignerOutcome) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat (rayProj (frWignerKet wb)) 1

def projW (w : WignerOutcome) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  kronMat 1 (rayProj (frWignerKet w))

private lemma fr_inv_sqrt2_sq : (((√2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  have hsq : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  field_simp [hne]
  simpa [sq] using hsq.symm

private lemma fr_inv_sqrt3_sq : (((√3 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 3 : ℂ) := by
  have hsq : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : ((√3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  field_simp [hne]
  simpa [sq] using hsq.symm

theorem frState_isUnitState : IsUnitState frState := by
  unfold IsUnitState qInner
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, frState, Complex.star_def, Complex.conj_ofReal,
    map_zero, mul_zero, add_zero]
  push_cast
  linear_combination 3 * fr_inv_sqrt3_sq

/-! ## 2. Exact Quantum Certainty Chains & Positive Overlap `1/12` -/

/-- **Exact Frauchiger–Renner (2018) Quantum Probability Table**:
1. `P(w̄ = ok, w = ok) = 1/12 > 0`;
2. `P(r = tails, w = ok) = 0` (`r = tails ⟹ w = fail` with certainty);
3. `P(r = heads, z = up) = 0` (`z = up ⟹ r = tails` with certainty);
4. `P(w̄ = ok, z = down) = 0` (`w̄ = ok ⟹ z = up` with certainty). -/
theorem fr_quantum_probabilities :
    bornProb (prodState (frWignerKet .ok) (frWignerKet .ok)) frState = 1 / 12 ∧
    0 < bornProb (prodState (frWignerKet .ok) (frWignerKet .ok)) frState ∧
    bornProb (prodState (frCoinKet .tails) (frWignerKet .ok)) frState = 0 ∧
    bornProb (prodState (frCoinKet .heads) (frSpinKet .up)) frState = 0 ∧
    bornProb (prodState (frWignerKet .ok) (frSpinKet .down)) frState = 0 := by
  have h1 : bornProb (prodState (frWignerKet .ok) (frWignerKet .ok)) frState = 1 / 12 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, frWignerKet, ketMinus, frState,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, star_mul', Complex.conj_ofReal, mul_zero, add_zero]
    have hval :
        ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
        (((-(1 / √2) : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
          ((-(1 / √2) : ℝ) : ℂ) * ((-(1 / √2) : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ)) =
          ((1 / (2 * √3) : ℝ) : ℂ) := by
      push_cast
      linear_combination ((√3 : ℝ) : ℂ)⁻¹ * fr_inv_sqrt2_sq
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [show (√3)⁻¹ ^ 2 = (√3 ^ 2)⁻¹ by rw [inv_pow], h3]
    norm_num
  have h2 : bornProb (prodState (frCoinKet .tails) (frWignerKet .ok)) frState = 0 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, frCoinKet, frWignerKet, ket1, ketMinus, frState,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, star_mul', Complex.conj_ofReal, map_zero, map_one,
      mul_zero, zero_mul, zero_add, one_mul]
    have hzero :
        ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
          ((-(1 / √2) : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hzero]
    simp
  have h3 : bornProb (prodState (frCoinKet .heads) (frSpinKet .up)) frState = 0 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, frCoinKet, frSpinKet, ket0, ket1, frState]
  have h4 : bornProb (prodState (frWignerKet .ok) (frSpinKet .down)) frState = 0 := by
    unfold bornProb qInner prodState
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, frWignerKet, frSpinKet, ketMinus, ket0, frState,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, star_mul', Complex.conj_ofReal, map_zero, map_one,
      mul_zero, zero_mul, add_zero, mul_one]
    have hzero :
        ((1 / √2 : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) +
          ((-(1 / √2) : ℝ) : ℂ) * ((1 / √3 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [hzero]
    simp
  exact ⟨h1, by linarith, h2, h3, h4⟩

/-- Exact joint projector expectation `⟨Ψ_FR | (P_{W̄=ok} ⊗ P_{W=ok}) | Ψ_FR⟩ = 1/12`. -/
theorem fr_projWBar_projW_expectation :
    qInner frState ((projWBar .ok * projW .ok) *ᵥ frState) = (1 / 12 : ℂ) := by
  have hprod :
      projWBar .ok * projW .ok =
        rayProj (prodState (frWignerKet .ok) (frWignerKet .ok)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [projWBar, projW, kronMat, rayProj, prodState, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
      Fin.isValue, star_mul']
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [frWignerKet, ketMinus]
  rw [hprod, rayProj_mulVec]
  have hinner : qInner frState (qInner (prodState (frWignerKet .ok) (frWignerKet .ok)) frState •
      prodState (frWignerKet .ok) (frWignerKet .ok)) =
      ((bornProb (prodState (frWignerKet .ok) (frWignerKet .ok)) frState : ℝ) : ℂ) := by
    unfold qInner bornProb
    have hsmul :
        ∑ p : Fin 2 × Fin 2, star (frState p) *
            ((∑ q, star (prodState (frWignerKet .ok) (frWignerKet .ok) q) * frState q) •
              prodState (frWignerKet .ok) (frWignerKet .ok)) p =
          (∑ q, star (prodState (frWignerKet .ok) (frWignerKet .ok) q) * frState q) *
            ∑ p, star (frState p) * prodState (frWignerKet .ok) (frWignerKet .ok) p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsmul]
    have hconj :
        ∑ p : Fin 2 × Fin 2, star (frState p) * prodState (frWignerKet .ok) (frWignerKet .ok) p =
          starRingEnd ℂ
            (∑ p : Fin 2 × Fin 2,
              star (prodState (frWignerKet .ok) (frWignerKet .ok) p) * frState p) := by
      simp [map_sum, mul_comm]
    rw [hconj, Complex.mul_conj']
    push_cast
    rfl
  rw [hinner, fr_quantum_probabilities.1]
  norm_num

/-! ## 3. Formalization of Assumptions `(Q)`, `(S)`, `(C)` & the FR Contradiction -/

/-- Epistemic structure for a single experimental run of the Frauchiger–Renner protocol. -/
structure FRRun where
  /-- Epistemic knowledge modality `Knows a P`: agent `a` is certain of proposition `P`. -/
  Knows : FRAgent → Prop → Prop
  R_is : CoinOutcome → Prop
  Z_is : SpinOutcome → Prop
  WBar_is : WignerOutcome → Prop
  W_is : WignerOutcome → Prop

/-- **Assumption (Q) — Universal Unitary Quantum Mechanics at Macroscopic Lab Scale**:
1. The positive-probability outcome `(w̄ = ok, w = ok)` (`P = 1/12 > 0`) occurs on some run.
2. Each agent applies the quantum Born-certainty inference rules validated by `frState`. -/
def Assumption_Q (runs : Type) (run : runs → FRRun) : Prop :=
  (0 < bornProb (prodState (frWignerKet .ok) (frWignerKet .ok)) frState →
      ∃ r : runs, (run r).WBar_is .ok ∧ (run r).W_is .ok) ∧
  (∀ r : runs,
    (bornProb (prodState (frWignerKet .ok) (frSpinKet .down)) frState = 0 →
      (run r).WBar_is .ok → (run r).Knows .WBar ((run r).Knows .F ((run r).Z_is .up))) ∧
    (bornProb (prodState (frCoinKet .heads) (frSpinKet .up)) frState = 0 →
      (run r).Knows .F ((run r).Z_is .up) →
        (run r).Knows .F ((run r).Knows .FBar ((run r).R_is .tails))) ∧
    (bornProb (prodState (frCoinKet .tails) (frWignerKet .ok)) frState = 0 →
      (run r).Knows .FBar ((run r).R_is .tails) →
        (run r).Knows .FBar ((run r).W_is .fail)))

/-- **Assumption (S) — Single Objective Outcome**:
`W` obtains at most one definite outcome (`ok` and `fail` cannot both hold). -/
def Assumption_S (runs : Type) (run : runs → FRRun) : Prop :=
  ∀ (r : runs) (w₁ w₂ : WignerOutcome), (run r).W_is w₁ → (run r).W_is w₂ → w₁ = w₂

/-- **Assumption (C) — Cross-Agent Logical Consistency**:
1. Trust / transitivity across agents: if `a` knows that `b` knows `P`, then `a` knows `P`.
2. Monotonicity of knowledge under implication (epistemic closure).
3. Factivity of certainty: if an agent knows `P`, then `P` holds. -/
def Assumption_C (runs : Type) (run : runs → FRRun) : Prop :=
  ∀ r : runs,
    (∀ a b P, (run r).Knows a ((run r).Knows b P) → (run r).Knows a P) ∧
    (∀ a P Q, (P → Q) → (run r).Knows a P → (run r).Knows a Q) ∧
    (∀ a P, (run r).Knows a P → P)

/-- Bundled Frauchiger–Renner assumptions `(Q) ∧ (S) ∧ (C)`. -/
def Assumptions_Q_S_C (runs : Type) (run : runs → FRRun) : Prop :=
  Assumption_Q runs run ∧ Assumption_S runs run ∧ Assumption_C runs run

/-- **Theorem 1 (Frauchiger–Renner No-Go Theorem)**:
`Assumptions_Q_S_C → False`! Combining the verified quantum probability table of `frState`
with `(Q)`, `(S)`, and `(C)` derives a formal contradiction. -/
theorem frauchiger_renner_contradiction {runs : Type} {run : runs → FRRun} :
    Assumptions_Q_S_C runs run → False := by
  rintro ⟨⟨hExists, hQ⟩, hS, hC⟩
  have ⟨_, hpos, hTailsFail, hHeadsUp, hWBarUp⟩ := fr_quantum_probabilities
  rcases hExists hpos with ⟨r, hWBarOk, hWOk⟩
  have ⟨hQ_WBar, hQ_F, hQ_FBar⟩ := hQ r
  have ⟨hC_trans, hC_mono, hC_fact⟩ := hC r
  have h1 : (run r).Knows .WBar ((run r).Knows .F ((run r).Z_is .up)) :=
    hQ_WBar hWBarUp hWBarOk
  have h2 : (run r).Knows .WBar ((run r).Knows .F ((run r).Knows .FBar ((run r).R_is .tails))) :=
    hC_mono .WBar _ _ (hQ_F hHeadsUp) h1
  have h3 : (run r).Knows .WBar ((run r).Knows .FBar ((run r).R_is .tails)) :=
    hC_trans .WBar .F _ h2
  have h4 : (run r).Knows .WBar ((run r).Knows .FBar ((run r).W_is .fail)) :=
    hC_mono .WBar _ _ (hQ_FBar hTailsFail) h3
  have h5 : (run r).Knows .WBar ((run r).W_is .fail) :=
    hC_trans .WBar .FBar _ h4
  have hWFail : (run r).W_is .fail := hC_fact .WBar _ h5
  have hEq : WignerOutcome.ok = WignerOutcome.fail := hS r .ok .fail hWOk hWFail
  cases hEq

/-! ## 4. Diósi–Penrose OR Threshold Escape & Two-Realities Global Consistency -/

/-- Diósi–Penrose macroscopic collapse threshold predicate: `E_G * t_exp ≥ ℏ`. -/
def DPThresholdReached (E_G t_exp ℏ : ℝ) : Prop :=
  ℏ ≤ E_G * t_exp

/-- Exact equivalence between `E_G * t_exp ≥ ℏ` and `t_exp ≥ τ_DP = ℏ / E_G` when `E_G > 0`. -/
theorem dpThresholdReached_iff_tauDP_le {E_G t_exp ℏ : ℝ} (hEG : 0 < E_G) :
    DPThresholdReached E_G t_exp ℏ ↔ tauDP ℏ E_G ≤ t_exp := by
  unfold DPThresholdReached tauDP
  rw [div_le_iff₀ hEG]
  constructor <;> intro h <;> linarith

/-- **Theorem 2 (DP-OR Macroscopic Escape Theorem)**:
If a collapse model obeys the Diósi–Penrose Objective Reduction law
`hDP : E_G * t_exp ≥ ℏ → ¬ Q_macro`, then in the macroscopic regime (`E_G * t_exp ≥ ℏ`):
1. `¬ Q_macro` holds, blocking the Frauchiger–Renner contradiction;
2. `(S)`, `(C)`, and the DP-OR collapse law are **jointly consistent** (witnessed by an
   explicit model where every lab has single definite outcomes and cross-agent consistency). -/
theorem dp_or_macroscopic_escape {E_G t_exp ℏ : ℝ} (hMacro : DPThresholdReached E_G t_exp ℏ) :
    (∀ (runs : Type) (run : runs → FRRun),
      (DPThresholdReached E_G t_exp ℏ → ¬ Assumption_Q runs run) →
        ¬ Assumptions_Q_S_C runs run) ∧
    (∃ (runs : Type) (run : runs → FRRun),
      Assumption_S runs run ∧
      Assumption_C runs run ∧
      (DPThresholdReached E_G t_exp ℏ → ¬ Assumption_Q runs run)) := by
  constructor
  · intro runs run hDP hQSC
    exact hDP hMacro hQSC.1
  · let trivialRun : FRRun :=
      { Knows := fun _ P => P
        R_is := fun r => r = .heads
        Z_is := fun z => z = .down
        WBar_is := fun wb => wb = .fail
        W_is := fun w => w = .fail }
    refine ⟨Unit, fun _ => trivialRun, ?_, ?_, ?_⟩
    · intro _ w₁ w₂ h1 h2
      exact h1.trans h2.symm
    · intro _
      exact ⟨fun _ _ _ h => h, fun _ _ _ hf hp => hf hp, fun _ _ h => h⟩
    · intro _ hQ
      rcases hQ.1 fr_quantum_probabilities.2.1 with ⟨_, hWBarOk, _⟩
      exact WignerOutcome.noConfusion hWBarOk

/-- **Theorem 3 (Mesoscopic Regime Open-Gap Isolation)**:
In the mesoscopic regime (`E_G * t_exp < ℏ`, equivalently `t_exp < τ_DP` for `E_G > 0`),
the DP-OR threshold `E_G * t_exp ≥ ℏ` is NOT reached, so the DP-OR axiom
`DPThresholdReached E_G t_exp ℏ → ¬ Q_macro` is vacuously satisfied and does **not** by itself
forbid `Q_macro`. Hence retaining `Q_macro ∧ S ∧ C` in the mesoscopic regime still produces
`False`! -/
theorem dp_or_mesoscopic_open_regime {E_G t_exp ℏ : ℝ} (hMeso : E_G * t_exp < ℏ) :
    ¬ DPThresholdReached E_G t_exp ℏ ∧
    (∀ (runs : Type) (run : runs → FRRun),
      (DPThresholdReached E_G t_exp ℏ → ¬ Assumption_Q runs run)) ∧
    (∀ (runs : Type) (run : runs → FRRun),
      Assumptions_Q_S_C runs run → False) := by
  have hnot : ¬ DPThresholdReached E_G t_exp ℏ := by
    unfold DPThresholdReached
    linarith
  exact ⟨hnot, fun _ _ h => absurd h hnot, fun _ _ hQSC => frauchiger_renner_contradiction hQSC⟩

/-- **Theorem 4 (Unified Two-Realities + DP-OR Global Consistency Across All Scales)**:
If Penrose's Two-Realities boundary ties universal lab unitarity `Q_macro` to the sub-threshold
(Quantum Reality) regime `E_G * t_exp < ℏ` and definite classical lab outcomes `S_lab` to the
supra-threshold (Classical Reality / OR) regime `E_G * t_exp ≥ ℏ`, then for EVERY triple
`(E_G, t_exp, ℏ : ℝ)` — macroscopic, mesoscopic, or microscopic — `Q_macro` and `S_lab` NEVER
hold simultaneously, globally immunizing the protocol against the FR contradiction! -/
theorem two_realities_dp_or_global_consistency (E_G t_exp ℏ : ℝ)
    {Q_macro S_lab : Prop}
    (hQuantumRegime : Q_macro → E_G * t_exp < ℏ)
    (hClassicalRegime : S_lab → DPThresholdReached E_G t_exp ℏ) :
    ¬ (Q_macro ∧ S_lab) := by
  rintro ⟨hQ, hS⟩
  have hlt : E_G * t_exp < ℏ := hQuantumRegime hQ
  have hge : ℏ ≤ E_G * t_exp := hClassicalRegime hS
  linarith

end PenroseLean.QuantumReality
