import PenroseLean.ConformalTwistor
import PenroseLean.SingularitiesGodel
import PenroseLean.QuantumReality

/-!
# Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme

This module proves genuinely cross-pillar theorems connecting all five pillars of
`PenroseLean` (Conformal/CCC, Singularities, Quantum Reality/OR, Gödel/Mind, Twistor Theory)
with **zero `sorry`** and **zero custom `axiom`**:

1. **Signature & Curvature Bridges** (`minkowskiInner_eq_neg_minkowskiForm`,
   `deSitter_ricciScalar_mostlyPlus`, `deSitterRic_satisfiesSEC_iff`):
   Reconciles the `(+,-,-,-)` `Physlib`/Penrose–Rindler signature of `NullConeRigidity` and
   `WeylAndCCC` with the `(-,+,+,+)` Wald/Hawking–Ellis signature of `Penrose1965VsHP1970`,
   proving `R̂ = +4 Λ` for `deSitterRiem Λ` and the exact characterization
   `SatisfiesSEC (deSitterRic Λ) ↔ Λ ≤ 0`.

2. **Cross-Pillar Theorem 1 (`lambda_triality_unification` &
   `lambda_gt_zero_unique_ccc_palatial_regime`):**
   Unifies `WeylAndCCC`, `InfinityTwistorGoogly`, and `Penrose1965VsHP1970` into a single
   3-way trichotomy over `Λ : ℝ` (`Λ > 0` CCC / Palatial Googly / 1965-not-1970 vs.
   `Λ = 0` asymptotically flat / rank-2 degenerate / pp-wave generic separation vs.
   `Λ < 0` AdS timelike `ℐ⁺` / non-degenerate symplectic / NCC + SEC).

3. **Cross-Pillar Theorem 2 (`twistor_intersection_determines_conformal_metric`):**
   Unifies `NullConeRigidity` (Penrose's 9/10 conformal metric theorem) with `TwistorSpace`
   (Klein null-separation correspondence and real-slice `ℙℕ` characterization), proving that a
   symmetric bilinear form `g` on `ℝ⁴` with `g e₀ e₀ > 0` matches the real null-twistor-line
   intersection locus (equivalently the Klein quadric incidence locus, equivalently
   `det(vecToSpinorMatrix v) = 0`) **if and only if** `∃! c > 0, ∀ u v, g u v = c * η u v`.

4. **Cross-Pillar Theorem 3 (`ccc_collapse_thermodynamic_trilemma`):**
   Synthesizes `MarkovianHeatingNoGo`, `TwoRealitiesAndEPR`, `GHZHardyObstruction`, and
   `DiracZigZagScaling` into a formal trilemma stating the three independent mathematical
   constraints any consistent completion of Penrose's CCC + Gravitational OR programme must
   satisfy.

5. **Cross-Pillar Theorem 4 (`penrose_programme_unified_summary`):**
   Contrasts Penrose's two flagship impossibility arguments — Gödel–Lindström anti-mechanism
   (`PenroseSoundnessHierarchy`) and Frauchiger–Renner Wigner's-friend (`FrauchigerRennerOR`) —
   pairing each formal contradiction (`→ False`) with its exact formal escape clause
   (Carlson's *de dicto* existential quantifier shift vs. Penrose's macroscopic DP-OR
   mass-time threshold `E_G * t_exp ≥ ℏ`).
-/

noncomputable section

namespace PenroseLean.CrossPillar

open Complex Matrix MvPolynomial Filter Topology BigOperators
open PenroseLean.Conformal
open PenroseLean.Twistor
open PenroseLean.Singularities
open PenroseLean.QuantumReality
open PenroseLean.Godel

/-! ## 0. Exact Signature, Curvature & Energy-Condition Bridges -/

/-- Exact signature bridge between `Penrose1965VsHP1970`'s `(-,+,+,+)` Minkowski inner product
and `NullConeRigidity`'s `(+,-,-,-)` (`Physlib`) Minkowski bilinear form:
`minkowskiInner u v = -minkowskiForm u v`. -/
theorem minkowskiInner_eq_neg_minkowskiForm (u v : Fin 4 → ℝ) :
    minkowskiInner u v = -minkowskiForm u v := by
  rw [minkowskiInner_eq]
  unfold minkowskiForm
  ring

/-- Null vectors coincide identically across both Lorentzian signature conventions. -/
theorem isNull_iff_minkowskiForm_zero (v : Fin 4 → ℝ) :
    IsNull v ↔ v ≠ 0 ∧ minkowskiForm v v = 0 := by
  unfold IsNull
  rw [minkowskiInner_eq_neg_minkowskiForm, neg_eq_zero]

/-- Exact Ricci scalar of `deSitterRiem Λ` in `(-,+,+,+)` signature (`Penrose1965VsHP1970`):
`∑ a b, η^{ab} R_{ab} = 4 * Λ`, matching `WeylAndCCC`'s `.mostlyPlus` convention
`R̂ = +4 * Λ` for `Ĝ_{ab} + Λ ĝ_{ab} = 0`. -/
theorem deSitter_ricciScalar_mostlyPlus (Λ : ℝ) :
    ∑ a : Fin 4, ∑ b : Fin 4,
      Singularities.eta a b * ricciOfRiem (deSitterRiem Λ) a b = 4 * Λ := by
  simp only [ricciOfRiem_deSitter, deSitterRic, Singularities.eta, Fin.sum_univ_four]
  norm_num
  ring

/-- **Exact SEC Characterization for Einstein `Λ`-Vacuum (`(-,+,+,+)` Signature):**
For `R_{ab} = Λ η_{ab}`, the Strong Energy / Timelike + Null Convergence Condition holds
**if and only if `Λ ≤ 0`** (so it holds for Minkowski `Λ = 0` and Anti-de Sitter `Λ < 0`,
and fails strictly for de Sitter `Λ > 0`). -/
theorem deSitterRic_satisfiesSEC_iff (Λ : ℝ) :
    SatisfiesSEC (deSitterRic Λ) ↔ Λ ≤ 0 := by
  constructor
  · intro hsec
    by_contra hgt
    push Not at hgt
    exact deSitterRic_violatesSEC hgt hsec
  · intro hΛ v hv
    have hsum : ∑ a : Fin 4, ∑ b : Fin 4, deSitterRic Λ a b * v a * v b =
        Λ * minkowskiInner v v := by
      simp only [deSitterRic, minkowskiInner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hsum]
    exact mul_nonneg_of_nonpos_of_nonpos hΛ hv.2

/-- Ricci tensor of `deSitterRiem Λ` equals `deSitterRic Λ` as a function. -/
lemma ricciOfRiem_deSitter_fun (Λ : ℝ) :
    ricciOfRiem (deSitterRiem Λ) = deSitterRic Λ := by
  funext b d
  exact ricciOfRiem_deSitter Λ b d

/-- For any `Λ > 0`, the concrete `deSitterRiem Λ` spacetime model separates Penrose (1965)
from Hawking–Penrose (1970) because NCC holds identically while SEC fails strictly. -/
theorem deSitter_separates_1965_from_1970 {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ M : SpacetimeHypothesesModel,
      M.Riem = deSitterRiem Λ ∧
      Penrose1965Hypotheses M ∧
      ¬ SatisfiesSEC (ricciOfRiem M.Riem) ∧
      ¬ HawkingPenrose1970Hypotheses M := by
  let M : SpacetimeHypothesesModel := {
    Sigma := ℝ
    globallyHyperbolic := True
    chronological := True
    hasClosedTrappedSurface := True
    hasCompactAchronalNoEdge := False
    Riem := deSitterRiem Λ
  }
  have hnotsec : ¬ SatisfiesSEC (ricciOfRiem M.Riem) := by
    change ¬ SatisfiesSEC (ricciOfRiem (deSitterRiem Λ))
    rw [ricciOfRiem_deSitter_fun]
    exact deSitterRic_violatesSEC hΛ
  refine ⟨M, rfl, ?_, hnotsec, fun hhp => hnotsec hhp.2.1⟩
  refine ⟨trivial, not_compactSpace_real, trivial, ?_⟩
  change SatisfiesNCC (ricciOfRiem (deSitterRiem Λ))
  rw [ricciOfRiem_deSitter_fun]
  exact deSitterRic_satisfiesNCC Λ

/-! ## 1. Cross-Pillar Theorem 1: `Λ`-Triality Unification (CCC × Twistor Googly × Singularities) -/

/-- **Cross-Pillar Theorem 1 (`lambda_triality_unification`):**
For any cosmological constant `Λ : ℝ` and any Lorentzian signature `sig` (`(+,-,-,-)` or
`(-,+,+,+)`), under the conformal boundary identity at `ℐ⁺` (`Ω = 0`) with Einstein `Λ`-vacuum
Ricci scalar (`R̂ = -4 Λ` in `(+,-,-,-)`, `R̂ = +4 Λ` in `(-,+,+,+)` — proved directly from
`deSitterRiem Λ` in `deSitter_ricciScalar_mostlyPlus`), the sign of `Λ` simultaneously governs
**all three** geometric pillars:

1. **`Λ > 0` (Penrose's CCC + Palatial Googly + 1965-not-1970 Regime):**
   - `ℐ⁺` is **spacelike** (required for CCC crossover);
   - `I_down(Λ)` is **rank-4 invertible / non-degenerate symplectic** AND the twistor Poisson
     center collapses completely to constants `ℂ` (enabling Palatial Twistor Theory);
   - Vacuum `Λ`-spacetime curvature satisfies **Penrose (1965) NCC** while **strictly violating
     Hawking–Penrose (1970) SEC** (with an explicit `deSitterRiem Λ` model separating 1965
     from 1970).
2. **`Λ = 0` (Asymptotically Flat / Pre-1998 Googly / `w_{1+∞}` Regime):**
   - `ℐ⁺` is **null**;
   - `I_down(0)` is **rank-2 degenerate** (`I_down 0 * I_up 0 = 0`, `ker = {Z : Z₂ = Z₃ = 0}`)
     with non-trivial `π_{A'}` Poisson Casimirs (`X 2` is a non-constant Casimir);
   - Vacuum `Λ = 0` satisfies **both** NCC and SEC, while non-flat vacuum pp-waves still
     separate Penrose (1965) from Hawking–Penrose (1970) via Generic Condition violation.
3. **`Λ < 0` (Witten's AdS String Regime):**
   - `ℐ⁺` is **timelike** (obstructing spacelike CCC crossover);
   - `I_down(Λ)` remains **rank-4 invertible / non-degenerate symplectic** with collapsed
     Poisson center `ℂ`;
   - Vacuum `Λ < 0` satisfies **both** NCC and SEC (in `(-,+,+,+)` signature, `R_{ab} v^a v^b =
     Λ η(v,v) ≥ 0` on all causal vectors `v`). -/
theorem lambda_triality_unification (sig : LorentzSignature)
    (Λ R boxOmega gradOmegaSq : ℝ)
    (hId : (match sig with | .mostlyMinus => -4 * Λ | .mostlyPlus => 4 * Λ) =
      (0 : ℝ) ^ 2 * R + 6 * (0 : ℝ) * boxOmega - 12 * gradOmegaSq) :
    (0 < Λ →
      hypersurfaceCausalOfNormal sig gradOmegaSq = .spacelike ∧
      IsUnit (I_down (Λ : ℂ)) ∧
      (∀ Z : Fin 4 → ℂ, (∀ W : Fin 4 → ℂ, twistorSymplectic (Λ : ℂ) Z W = 0) → Z = 0) ∧
      (∀ f : MvPolynomial (Fin 4) ℂ,
        IsPoissonCasimir (Λ : ℂ) f ↔ ∃ c : ℂ, f = MvPolynomial.C c) ∧
      SatisfiesNCC (ricciOfRiem (deSitterRiem Λ)) ∧
      ¬ SatisfiesSEC (ricciOfRiem (deSitterRiem Λ)) ∧
      (∃ M : SpacetimeHypothesesModel,
        M.Riem = deSitterRiem Λ ∧ Penrose1965Hypotheses M ∧ ¬ HawkingPenrose1970Hypotheses M)) ∧
    (Λ = 0 →
      hypersurfaceCausalOfNormal sig gradOmegaSq = .null ∧
      ¬ IsUnit (I_down (Λ : ℂ)) ∧
      I_down (Λ : ℂ) * I_up (Λ : ℂ) = 0 ∧
      (∀ Z : Fin 4 → ℂ, I_down (Λ : ℂ) *ᵥ Z = 0 ↔ Z 2 = 0 ∧ Z 3 = 0) ∧
      (IsPoissonCasimir (Λ : ℂ) (MvPolynomial.X 2) ∧
        ∀ c : ℂ, (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) ≠ MvPolynomial.C c) ∧
      SatisfiesNCC (ricciOfRiem (deSitterRiem Λ)) ∧
      SatisfiesSEC (ricciOfRiem (deSitterRiem Λ)) ∧
      (∃ M : SpacetimeHypothesesModel,
        Penrose1965Hypotheses M ∧ SatisfiesSEC (ricciOfRiem M.Riem) ∧
        ¬ SatisfiesGeneric M.Riem ∧ ¬ HawkingPenrose1970Hypotheses M)) ∧
    (Λ < 0 →
      hypersurfaceCausalOfNormal sig gradOmegaSq = .timelike ∧
      IsUnit (I_down (Λ : ℂ)) ∧
      (∀ Z : Fin 4 → ℂ, (∀ W : Fin 4 → ℂ, twistorSymplectic (Λ : ℂ) Z W = 0) → Z = 0) ∧
      (∀ f : MvPolynomial (Fin 4) ℂ,
        IsPoissonCasimir (Λ : ℂ) f ↔ ∃ c : ℂ, f = MvPolynomial.C c) ∧
      SatisfiesNCC (ricciOfRiem (deSitterRiem Λ)) ∧
      SatisfiesSEC (ricciOfRiem (deSitterRiem Λ))) := by
  have hscri := scri_causal_trichotomy sig Λ R boxOmega gradOmegaSq hId
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: Λ > 0
    intro hpos
    have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    rcases deSitter_separates_1965_from_1970 hpos with ⟨M, hRiem, hP65, _, hnotHP⟩
    refine ⟨hscri.1.mpr hpos,
      (isUnit_I_down_iff (Λ : ℂ)).mpr hΛC,
      (twistorSymplectic_nondegenerate_iff (Λ : ℂ)).mpr hΛC,
      fun f => isPoissonCasimir_ne_zero_iff (Λ : ℂ) hΛC f,
      ?_, ?_, ⟨M, hRiem, hP65, hnotHP⟩⟩
    · rw [ricciOfRiem_deSitter_fun]; exact deSitterRic_satisfiesNCC Λ
    · rw [ricciOfRiem_deSitter_fun]; exact deSitterRic_violatesSEC hpos
  · -- Regime 2: Λ = 0
    intro hzero
    subst hzero
    refine ⟨hscri.2.1.mpr rfl, ?_, ?_, ?_, ?_, ?_, ?_,
      penrose1965_not_implied_by_HP1970_via_generic⟩
    · simp [isUnit_I_down_iff]
    · simpa using I_down_zero_mul_I_up_zero
    · simpa using ker_I_down_zero
    · simpa using pi_is_nontrivial_casimir_at_zero
    · rw [ricciOfRiem_deSitter_fun]; exact deSitterRic_satisfiesNCC 0
    · rw [ricciOfRiem_deSitter_fun]; exact (deSitterRic_satisfiesSEC_iff 0).mpr le_rfl
  · -- Regime 3: Λ < 0
    intro hneg
    have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hneg)
    refine ⟨hscri.2.2.mpr hneg,
      (isUnit_I_down_iff (Λ : ℂ)).mpr hΛC,
      (twistorSymplectic_nondegenerate_iff (Λ : ℂ)).mpr hΛC,
      fun f => isPoissonCasimir_ne_zero_iff (Λ : ℂ) hΛC f,
      ?_, ?_⟩
    · rw [ricciOfRiem_deSitter_fun]; exact deSitterRic_satisfiesNCC Λ
    · rw [ricciOfRiem_deSitter_fun]; exact (deSitterRic_satisfiesSEC_iff Λ).mpr (le_of_lt hneg)

/-- **Uniqueness of the `Λ > 0` CCC + Palatial Regime:**
Among all real cosmological constants `Λ : ℝ`, `Λ > 0` is the **unique** regime where
conformal infinity `ℐ⁺` is spacelike AND the infinity twistor `I_down(Λ)` is non-degenerate
symplectic — and in that exact regime, vacuum SEC fails while Penrose (1965) NCC survives. -/
theorem lambda_gt_zero_unique_ccc_palatial_regime (sig : LorentzSignature)
    (Λ R boxOmega gradOmegaSq : ℝ)
    (hId : (match sig with | .mostlyMinus => -4 * Λ | .mostlyPlus => 4 * Λ) =
      (0 : ℝ) ^ 2 * R + 6 * (0 : ℝ) * boxOmega - 12 * gradOmegaSq) :
    (hypersurfaceCausalOfNormal sig gradOmegaSq = .spacelike ∧ IsUnit (I_down (Λ : ℂ))) ↔
      0 < Λ := by
  have hscri := scri_causal_trichotomy sig Λ R boxOmega gradOmegaSq hId
  constructor
  · intro ⟨hsp, _⟩
    exact hscri.1.mp hsp
  · intro hpos
    exact ⟨hscri.1.mpr hpos,
      (isUnit_I_down_iff (Λ : ℂ)).mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))⟩

/-! ## 2. Cross-Pillar Theorem 2: Twistor Line Intersection Determines the Conformal Metric -/

/-- Any twistor incident to the spacetime origin `0 ∈ ℂ𝕄` has `ω = 0`, so `Z ≠ 0 ↔ Z.2 ≠ 0`. -/
lemma isIncident_zero_ne_zero_iff {Z : TwistorSpace} (hinc : IsIncident 0 Z) :
    Z ≠ 0 ↔ Z.2 ≠ 0 := by
  have h1 : Z.1 = 0 := by
    unfold IsIncident at hinc
    simpa using hinc
  constructor
  · intro hZ h2
    apply hZ
    exact Prod.ext h1 h2
  · intro h2 hZ
    apply h2
    exact congrArg Prod.snd hZ

/-- Exact bridge between the Minkowski null cone `η(v,v) = 0`, spinor determinant
`det(vecToSpinorMatrix v) = 0`, real null-twistor-line intersection `L_0 ∩ L_v ≠ ∅` in `ℙℕ`,
and the Plücker–Klein quadric incidence locus `ε_{αβγδ} X_v^{αβ} X_0^{γδ} = 0`. -/
theorem minkowski_null_iff_twistor_intersection (v : Fin 4 → ℝ) :
    (minkowskiForm v v = 0 ↔
      (vecToSpinorMatrix v).det = 0) ∧
    (minkowskiForm v v = 0 ↔
      ∃ Z : TwistorSpace, Z ≠ 0 ∧ IsNullTwistor Z ∧
        IsIncident 0 Z ∧ IsIncident (vecToSpinorMatrix v) Z) ∧
    (minkowskiForm v v = 0 ↔
      kleinQuadricForm (linePlucker (vecToSpinorMatrix v)) (linePlucker 0) = 0) := by
  have hdet : minkowskiForm v v = 0 ↔ (vecToSpinorMatrix v).det = 0 := by
    rw [det_vecToSpinorMatrix, Complex.ofReal_eq_zero]
  have h0herm : (0 : CMinkowski).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have htw : minkowskiForm v v = 0 ↔
      ∃ Z : TwistorSpace, Z ≠ 0 ∧ IsNullTwistor Z ∧
        IsIncident 0 Z ∧ IsIncident (vecToSpinorMatrix v) Z := by
    have hklein := klein_null_separation (vecToSpinorMatrix v) 0
    rw [sub_zero] at hklein
    rw [hdet, ← hklein]
    constructor
    · rintro ⟨Z, hπ, hv, h0⟩
      exact ⟨Z, (isIncident_zero_ne_zero_iff h0).mpr hπ,
        real_slice_incident_isNull 0 h0herm Z h0, h0, hv⟩
    · rintro ⟨Z, hZ, _, h0, hv⟩
      exact ⟨Z, (isIncident_zero_ne_zero_iff h0).mp hZ, hv, h0⟩
  have hkl : minkowskiForm v v = 0 ↔
      kleinQuadricForm (linePlucker (vecToSpinorMatrix v)) (linePlucker 0) = 0 := by
    rw [hdet, klein_quadric_linePlucker_eq_det, sub_zero]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact ⟨hdet, htw, hkl⟩

/-- **Cross-Pillar Theorem 2 (`twistor_intersection_determines_conformal_metric`):**
Machine-checked unification of Penrose's **Null Cone 9/10 Metric Rigidity Theorem**
(`NullConeRigidity`) and **Twistor Klein Correspondence** (`TwistorSpace`):

Let `g` be a symmetric bilinear form on `Fin 4 → ℝ` agreeing in sign with Minkowski `η` on `e₀`
(`0 < g e₀ e₀`). Then the following four characterizations are pairwise equivalent:
1. `g`'s null cone equals the **real null-twistor-line intersection locus**:
   `∀ v, g v v = 0 ↔ ∃ Z ≠ 0, IsNullTwistor Z ∧ IsIncident 0 Z ∧`
   `IsIncident (vecToSpinorMatrix v) Z`;
2. `g`'s null cone equals the **Plücker–Klein quadric incidence locus**:
   `∀ v, g v v = 0 ↔ kleinQuadricForm (linePlucker (vecToSpinorMatrix v)) (linePlucker 0) = 0`;
3. `g`'s null cone equals the **spinor-matrix determinant-zero locus**:
   `∀ v, g v v = 0 ↔ (vecToSpinorMatrix v).det = 0`;
4. `g` is a **unique** strictly positive conformal multiple of Minkowski `η`:
   `∃! c : ℝ, 0 < c ∧ ∀ u v : Fin 4 → ℝ, g u v = c * minkowskiForm u v`. -/
theorem twistor_intersection_determines_conformal_metric
    (g : LinearMap.BilinForm ℝ (Fin 4 → ℝ))
    (hsym : g.IsSymm)
    (htime : 0 < g e0 e0) :
    ((∀ v : Fin 4 → ℝ, g v v = 0 ↔
        ∃ Z : TwistorSpace, Z ≠ 0 ∧ IsNullTwistor Z ∧
          IsIncident 0 Z ∧ IsIncident (vecToSpinorMatrix v) Z) ↔
      (∃! c : ℝ, 0 < c ∧ ∀ u v : Fin 4 → ℝ, g u v = c * minkowskiForm u v)) ∧
    ((∀ v : Fin 4 → ℝ, g v v = 0 ↔
        kleinQuadricForm (linePlucker (vecToSpinorMatrix v)) (linePlucker 0) = 0) ↔
      (∃! c : ℝ, 0 < c ∧ ∀ u v : Fin 4 → ℝ, g u v = c * minkowskiForm u v)) ∧
    ((∀ v : Fin 4 → ℝ, g v v = 0 ↔ (vecToSpinorMatrix v).det = 0) ↔
      (∃! c : ℝ, 0 < c ∧ ∀ u v : Fin 4 → ℝ, g u v = c * minkowskiForm u v)) := by
  have hmain :
      (∀ v : Fin 4 → ℝ, g v v = 0 ↔ minkowskiForm v v = 0) ↔
        (∃! c : ℝ, 0 < c ∧ ∀ u v : Fin 4 → ℝ, g u v = c * minkowskiForm u v) := by
    constructor
    · intro hnull
      exact nullCone_determines_metric_up_to_conformal_factor g hsym hnull htime
    · rintro ⟨c, ⟨hcpos, hceq⟩, _⟩ v
      rw [hceq v v, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (ne_of_gt hcpos), fun h => Or.inr h⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmain]
    refine forall_congr' fun v => ?_
    rw [(minkowski_null_iff_twistor_intersection v).2.1]
  · rw [← hmain]
    refine forall_congr' fun v => ?_
    rw [(minkowski_null_iff_twistor_intersection v).2.2]
  · rw [← hmain]
    refine forall_congr' fun v => ?_
    rw [(minkowski_null_iff_twistor_intersection v).1]

/-! ## 3. Cross-Pillar Theorem 3: The CCC + Gravitational Collapse Thermodynamic Trilemma -/

/-- **Cross-Pillar Theorem 3 (`ccc_collapse_thermodynamic_trilemma`):**
Unifies `MarkovianHeatingNoGo`, `TwoRealitiesAndEPR`, `GHZHardyObstruction`, and
`DiracZigZagScaling` into a single formal trilemma characterizing the three sharp mathematical
obstructions constraining any consistent completion of Penrose's CCC + Gravitational OR
programme:

1. **(i) Markovian Spatial-Collapse Heating Obstruction:**
   - Every passive/thermal/ground state under Hermitian Lindblad collapse has `d⟨H⟩/dt ≥ 0`,
     with **strict heating `d⟨H⟩/dt > 0`** whenever `γ > 0` couples two non-degenerate levels
     with `p_j < p_i`;
   - Concretely, on the 3-site cyclic kinetic lattice (`m > 0`, `γ > 0`, any non-constant
     spatial collapse `L = diag(f)`), EVERY ground state and EVERY full-rank finite-temperature
     Gibbs state (`p₁ < p₀`) strictly heats (`d⟨H⟩/dt > 0`), obstructing cold vacuum approach
     to `ℐ⁺` under Markovian spatial collapse.
2. **(ii) Retrocausal Past-Light-Cone Ontology Breakdown & Joint-Flash Upgrade:**
   - Penrose's past-light-cone single-ray retrocausal ontology IS consistent on 2-party EPR
     singlets (both Lorentz orderings yield pure rank-1 rays of purity `1` and reproduce
     exact quantum Born probabilities with strict no-signaling);
   - YET it breaks down strictly on BOTH 3-party GHZ states (no single-qubit pure ray exists
     for `ρ_B, ρ_C = (1/2) I₂`, and no deterministic single-wing spin assignment exists) AND
     2-party Hardy states (`LorentzSingleWingHardyModel → False`), forcing a joint multi-flash
     / two-time state ontology (`joint_flash_hardy_consistent`).
3. **(iii) De Sitter `ℐ⁺` Massive-Dirac Conformal Mass & Phase Obstruction:**
   - Independently of collapse, for any `H > 0`, `m > 0`, `η₀ > 0`, constant-mass Dirac
     fermions suffer BOTH diverging effective conformal mass `m_conf(η) = m / (-H η) → +∞`
     AND diverging accumulated conformal phase `∫_{-η₀}^{-ε} m_conf(η) dη = (m/H) log(η₀/ε) → +∞`
     at `ℐ⁺`;
   - Critical decay `m(η) = c / |log(-η)|` (`c > 0`) still diverges in phase, whereas
     super-logarithmic decay `m(η) = c / |log(-η)|^(1+δ)` (`δ > 0`) achieves finite phase
     (even while `m_conf → +∞`), and strict vanishing `m_conf(η) → 0` at `ℐ⁺` holds **iff**
     `m(η) / (-η) → 0` (decay strictly faster than `Ω(η) = e^{-Ht}`). -/
theorem ccc_collapse_thermodynamic_trilemma :
    -- (i) Markovian spatial-collapse strict heating obstruction
    ((∀ {n : ℕ} (E p : Fin n → ℝ) (L : Matrix (Fin n) (Fin n) ℂ) (_ : L.IsHermitian)
        (γ : ℝ), 0 ≤ γ → (∀ i j, E i < E j → p j ≤ p i) →
        0 ≤ (energyRate (Matrix.diagonal fun i => (E i : ℂ)) (fun _ : Unit => L) (fun _ => γ)
              (Matrix.diagonal fun i => (p i : ℂ))).re ∧
        ((0 < γ ∧ ∃ i j, E i < E j ∧ p j < p i ∧ L i j ≠ 0) →
          0 < (energyRate (Matrix.diagonal fun i => (E i : ℂ)) (fun _ : Unit => L) (fun _ => γ)
                (Matrix.diagonal fun i => (p i : ℂ))).re)) ∧
     (∀ (m γ p₀ p₁ : ℝ) (f : Fin 3 → ℝ),
        0 < m → 0 < γ → p₁ < p₀ → (∃ a b : Fin 3, f a ≠ f b) →
        let L : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i => (f i : ℂ));
        0 < (energyRate (ringKineticH3 m) (fun _ : Unit => L) (fun _ => γ)
              (ringThermalState3 p₀ p₁)).re)) ∧
    -- (ii) Past-light-cone single-ray consistency on EPR vs. strict failure on GHZ & Hardy
    ((∀ (nA nB : BlochVec) (a b : ℝ),
        IsUnitBloch nA → IsUnitBloch nB → a ^ 2 = 1 → b ^ 2 = 1 →
        Matrix.trace (retroWingState nA a * retroWingState nA a) = 1 ∧
        aliceFirstPLCProb nA nB a b = eprJointProb nA nB a b ∧
        aliceFirstPLCProb nA nB a b = bobFirstPLCProb nA nB a b) ∧
     (∀ s : Bool,
        (¬ ∃ ψ : Fin 2 → ℂ, rayProj ψ = partialTraceC (ghzCondBC s)) ∧
        (¬ ∃ ψ : Fin 2 → ℂ, rayProj ψ = partialTraceB (ghzCondBC s))) ∧
     (LorentzSingleWingHardyModel → False) ∧
     (∃ u v : Fin 2 → ℂ, IsUnitState u ∧ IsUnitState v ∧
        0 < bornProb (prodState u v) hardyState)) ∧
    -- (iii) De Sitter ℐ⁺ Dirac conformal mass & phase obstruction + sharp decay thresholds
    ((∀ H m η₀ : ℝ, 0 < H → 0 < m → 0 < η₀ →
        Tendsto (fun η : ℝ => conformalMass (dSOmega H η) m) (𝓝[<] 0) atTop ∧
        Tendsto (fun ε : ℝ => (m / H) * Real.log (η₀ / ε)) (𝓝[>] 0) atTop) ∧
     (∀ H c η₀ : ℝ, 0 < H → 0 < c →
        Tendsto
          (fun ε : ℝ => (c / H) * (Real.log (Real.log (1 / ε)) - Real.log (Real.log (1 / η₀))))
          (𝓝[>] 0) atTop) ∧
     (∀ H c δ η₀ : ℝ, 0 < H → 0 < c → 0 < δ →
        Tendsto
          (fun ε : ℝ => (c / (H * δ)) * ((Real.log (1 / η₀)) ^ (-δ) - (Real.log (1 / ε)) ^ (-δ)))
          (𝓝[>] 0) (𝓝 ((c / (H * δ)) * (Real.log (1 / η₀)) ^ (-δ))) ∧
        Tendsto (fun η : ℝ => conformalMass (dSOmega H η) (c / |Real.log (-η)| ^ (1 + δ)))
          (𝓝[<] 0) atTop) ∧
     (∀ H : ℝ, 0 < H → ∀ m : ℝ → ℝ,
        Tendsto (fun η : ℝ => conformalMass (dSOmega H η) (m η)) (𝓝[<] 0) (𝓝 0) ↔
          Tendsto (fun η : ℝ => m η / (-η)) (𝓝[<] 0) (𝓝 0))) := by
  refine ⟨⟨?_, fun m γ p₀ p₁ f hm hγ hT hnc =>
      @ring3_spatial_collapse_heating_strict_pos m γ p₀ p₁ hm hγ hT f hnc⟩,
    ⟨?_, ?_, myrvold_lorentz_invariant_single_wing_nogo,
      joint_flash_hardy_consistent⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n E p L hL γ hγ hpassive
    have hpas := passive_state_heating_pos E p hL hγ hpassive
    dsimp only at hpas
    exact hpas
  · intro nA nB a b hnA hnB ha hb
    have h := epr_past_light_cone_retrocausal_consistency hnA hnB ha hb
    exact ⟨h.1, h.2.2.1, h.2.2.2.2⟩
  · exact ghz_cond_no_single_qubit_pure_ray
  · intro H m η₀ hH hm hη₀
    exact ⟨deSitter_constMass_conformalMass_tendsto_atTop H m hH hm,
      deSitter_constMass_phase_diverges H m η₀ hH hm hη₀⟩
  · intro H c η₀ hH hc
    exact threshold1_log_decay_phase_diverges H c η₀ hH hc
  · intro H c δ η₀ hH hc hδ
    exact ⟨threshold2_superlog_decay_phase_converges H c δ η₀ hδ,
      threshold2_superlog_conformalMass_still_diverges H c δ hH hc hδ⟩
  · intro H hH m
    exact threshold3_strict_vanishing_iff_faster_than_omega H hH m

/-! ## 4. Cross-Pillar Theorem 4: Epistemic + Physical Separation of Impossibility Arguments -/

/-- **Cross-Pillar Theorem 4 (`penrose_programme_unified_summary`):**
Contrasts the **exact formal contradictions and escape clauses** of Roger Penrose's two
flagship impossibility arguments across Pillars 3 and 4:

1. **Metamathematical / Gödelian Anti-Mechanism (`PenroseSoundnessHierarchy`):**
   - *Impossibility:* Every sound computable verifier `A` fails on its own Penrose diagonal
     index `a = (penroseDiagCode A).encodeCode` (`penrose_stage1_diagonal`), and no factive
     epistemic agent with Gödel reflection can possess *de re* explicit-index mechanistic
     self-knowledge (`¬ ∃ e₀, K(Sound e₀) ∧ K(Equiv e₀)`).
   - *Exact Formal Escape (Carlson's Quantifier Shift):* Shifting the quantifier inside the
     knowledge modality (`K(∃ e, Sound e ∧ Equiv e)`) IS formally consistent in a full S5
     Kripke model (satisfying T, K, and 4) while *de re* self-knowledge strictly fails.
2. **Physical / Wigner's-Friend Frauchiger–Renner Paradox (`FrauchigerRennerOR`):**
   - *Impossibility:* Universal lab unitarity `(Q)`, single outcomes `(S)`, and cross-agent
     consistency `(C)` are strictly contradictory (`Assumptions_Q_S_C → False`), and in the
     **mesoscopic regime** (`E_G * t_exp < ℏ`), the DP-OR collapse law does not fire, leaving
     `Q ∧ S ∧ C → False` open.
   - *Exact Formal Escape (Penrose's Macroscopic DP-OR Threshold):* In the **macroscopic
     regime** (`E_G * t_exp ≥ ℏ`), imposing the DP-OR collapse law (`DPThresholdReached → ¬ Q`)
     escapes the contradiction with an explicit consistent model satisfying `(S)` and `(C)`;
     globally across all scales `(E_G, t_exp, ℏ)`, Penrose's Two-Realities boundary
     (`Q_macro → E_G * t_exp < ℏ` and `S_lab → ℏ ≤ E_G * t_exp`) precludes `Q_macro ∧ S_lab`. -/
theorem penrose_programme_unified_summary :
    -- Part A: Gödel–Penrose impossibility vs. Carlson existential S5 escape
    ((∀ A : Nat.Partrec.Code, IsSoundNonHaltingVerifier A →
        let a := (penroseDiagCode A).encodeCode
        ¬ (A.eval (Nat.pair a a)).Dom ∧ ¬ Halts a a) ∧
     (∀ E : EpistemicProvabilitySystem,
        ¬ ∃ e₀ : ℕ, E.K (E.SoundStmt e₀) ∧ E.K (E.EquivStmt e₀)) ∧
     ((∀ w φ, carlsonK w φ → φ w) ∧
      (∀ w φ ψ, carlsonK w (fun u => φ u → ψ u) → carlsonK w φ → carlsonK w ψ) ∧
      (∀ w φ, carlsonK w φ → carlsonK w (fun u => carlsonK u φ)) ∧
      carlsonK 0 (fun w => ∃ e : ℕ, carlsonSound w e ∧ carlsonEquiv w e) ∧
      ¬ ∃ e : ℕ, carlsonK 0 (fun w => carlsonSound w e ∧ carlsonEquiv w e))) ∧
    -- Part B: Frauchiger–Renner impossibility vs. macroscopic DP-OR & Two-Realities escape
    ((∀ (runs : Type) (run : runs → FRRun), Assumptions_Q_S_C runs run → False) ∧
     (∀ E_G t_exp ℏ : ℝ, DPThresholdReached E_G t_exp ℏ →
        (∀ (runs : Type) (run : runs → FRRun),
          (DPThresholdReached E_G t_exp ℏ → ¬ Assumption_Q runs run) →
            ¬ Assumptions_Q_S_C runs run) ∧
        (∃ (runs : Type) (run : runs → FRRun),
          Assumption_S runs run ∧ Assumption_C runs run ∧
          (DPThresholdReached E_G t_exp ℏ → ¬ Assumption_Q runs run))) ∧
     (∀ E_G t_exp ℏ : ℝ, E_G * t_exp < ℏ →
        ¬ DPThresholdReached E_G t_exp ℏ ∧
        (∀ (runs : Type) (run : runs → FRRun), Assumptions_Q_S_C runs run → False)) ∧
     (∀ (E_G t_exp ℏ : ℝ) (Q_macro S_lab : Prop),
        (Q_macro → E_G * t_exp < ℏ) →
        (S_lab → DPThresholdReached E_G t_exp ℏ) →
        ¬ (Q_macro ∧ S_lab))) := by
  refine ⟨⟨penrose_stage1_diagonal, penrose_lindstrom_no_de_re_index,
      carlson_existential_escape_consistent⟩,
    ⟨fun _ _ => frauchiger_renner_contradiction,
      fun _ _ _ hMacro => dp_or_macroscopic_escape hMacro,
      fun _ _ _ hMeso =>
        ⟨(dp_or_mesoscopic_open_regime hMeso).1, (dp_or_mesoscopic_open_regime hMeso).2.2⟩,
      fun E_G t_exp ℏ _ _ hQ hS => two_realities_dp_or_global_consistency E_G t_exp ℏ hQ hS⟩⟩

end PenroseLean.CrossPillar
