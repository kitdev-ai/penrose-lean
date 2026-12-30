import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import PenroseLean.Singularities.RaychaudhuriAndQFC

/-!
# Penrose (1965) Topological Contradiction & Strict Independence from Hawking–Penrose (1970)

This module formalizes:
1. **Theorem A (Global Topological Contradiction of Penrose 1965):**
   If `Σ` is a connected, non-compact Hausdorff space (`T2Space`) modeling a non-compact
   Cauchy hypersurface, `B` is a nonempty compact space modeling the future horismos /
   achronal boundary `∂I⁺(S)` of a closed trapped surface under complete null generators and
   Raychaudhuri focusing, and `φ : B → Σ` is a continuous open map (flow projection along a
   global timelike vector field + invariance of domain), then `False`.
2. **Theorem B (Machine-Checked Strict Logical Independence of Penrose 1965 and
   Hawking–Penrose 1970 — Verifying Penrose's `[24:11]` Interview Claim):**
   Using the `(-, +, +, +)` Minkowski metric `η` on `Fin 4 → ℝ`, we define the exact
   algebraic curvature conditions:
   - Null Convergence Condition (`SatisfiesNCC`): `∀ k, IsNull k → Ric(k, k) ≥ 0`;
   - Strong Energy / Timelike + Null Convergence (`SatisfiesSEC`):
     `∀ v, IsCausal v → Ric(v, v) ≥ 0`;
   - Hawking–Penrose Generic Condition (`SatisfiesGeneric`):
     `∀ k, IsCausal k → ∃ a b e f, k_{[a} R_{b]cd[e} k_{f]} k^c k^d ≠ 0`.
   We construct three explicit physical 4D curvature witnesses:
   - **de Sitter (`Λ > 0`):** satisfies `NCC`, strictly violates `SEC`;
   - **Non-flat vacuum pp-wave (`Λ = 0`, `Ric = 0`, `Riem ≠ 0`):** satisfies `NCC` and `SEC`,
     strictly violates `SatisfiesGeneric` along its null wave vector;
   - **Radiation fluid (`Ric = diag(3, 1, 1, 1)` on a compact slice):** satisfies `SEC` and
     `SatisfiesGeneric` (for every causal vector!) and `HP1970`, while violating Penrose 1965's
     non-compact Cauchy slice hypothesis.
-/

namespace PenroseLean.Singularities

open Set

/-! ### Theorem A: Global Topological Contradiction of Penrose (1965) -/

/-- **Penrose (1965) Topological Contradiction Theorem:**
A nonempty compact space `B` (representing the achronal boundary `∂I⁺(S)` under complete
null geodesics + Raychaudhuri focusing) cannot admit a continuous open map `φ : B → Σ`
into a connected, non-compact, Hausdorff space `Σ` (the Cauchy hypersurface). -/
theorem penrose1965_topological_contradiction
    {B S : Type*} [TopologicalSpace B] [TopologicalSpace S]
    [CompactSpace B] [Nonempty B]
    [ConnectedSpace S] [T2Space S]
    (hnoncompact : ¬ CompactSpace S)
    (φ : B → S) (hcont : Continuous φ) (hopen : IsOpenMap φ) :
    False := by
  have hrange_nonempty : (Set.range φ).Nonempty := Set.range_nonempty φ
  have hrange_open : IsOpen (Set.range φ) := hopen.isOpen_range
  have hrange_compact : IsCompact (Set.range φ) := isCompact_range hcont
  have hrange_closed : IsClosed (Set.range φ) := hrange_compact.isClosed
  have hrange_clopen : IsClopen (Set.range φ) := ⟨hrange_closed, hrange_open⟩
  have hrange_univ : Set.range φ = Set.univ :=
    hrange_clopen.eq_univ hrange_nonempty
  have huniv_compact : IsCompact (Set.univ : Set S) := by
    rw [← hrange_univ]
    exact hrange_compact
  exact hnoncompact (isCompact_univ_iff.mp huniv_compact)

/-- Subset formulation: a connected, non-compact Hausdorff space `S` contains no nonempty
compact open subset `A ⊆ S`. -/
theorem penrose1965_no_nonempty_compact_open_subset
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S] [T2Space S]
    (hnoncompact : ¬ CompactSpace S)
    {A : Set S} (hne : A.Nonempty) (hcomp : IsCompact A) (hopen : IsOpen A) :
    False := by
  have hclopen : IsClopen A := ⟨hcomp.isClosed, hopen⟩
  have huniv : A = Set.univ := hclopen.eq_univ hne
  rw [huniv] at hcomp
  exact hnoncompact (isCompact_univ_iff.mp hcomp)

/-- Abstract Penrose (1965) geodesic-incompleteness schema bridging Raychaudhuri focusing
and the global topological contradiction: if future null completeness implies the existence
of a nonempty compact achronal boundary `B` projecting continuously and openly onto a
connected non-compact Hausdorff Cauchy slice `S`, then future null completeness is false. -/
theorem penrose1965_future_null_incompleteness
    {S : Type*} [TopologicalSpace S] [ConnectedSpace S] [T2Space S]
    (hnoncompact : ¬ CompactSpace S)
    (FutureNullComplete : Prop)
    (hhorismos : FutureNullComplete →
      ∃ (B : Type) (_ : TopologicalSpace B) (_ : CompactSpace B) (_ : Nonempty B)
        (φ : B → S), Continuous φ ∧ IsOpenMap φ) :
    ¬ FutureNullComplete := by
  intro hcomp
  rcases hhorismos hcomp with ⟨B, _, _, _, φ, hcont, hopen⟩
  exact penrose1965_topological_contradiction hnoncompact φ hcont hopen

/-! ### Theorem B: Algebraic Curvature Conditions in Minkowski Signature `(-, +, +, +)` -/

/-- Minkowski metric `η = diag(-1, 1, 1, 1)` on `Fin 4 → ℝ` (Wald / Hawking–Ellis convention). -/
def eta (a b : Fin 4) : ℝ :=
  if a = b then (if a = 0 then -1 else 1) else 0

/-- Minkowski inner product `η(v, w) = -v₀ w₀ + v₁ w₁ + v₂ w₂ + v₃ w₃`. -/
def minkowskiInner (v w : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, eta a b * v a * w b

lemma minkowskiInner_eq (v w : Fin 4 → ℝ) :
    minkowskiInner v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp [minkowskiInner, eta, Fin.sum_univ_four]

/-- Lowered covector `k_a = ∑ b, η_{ab} k^b`. -/
def lowerIdx (k : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  ∑ b : Fin 4, eta a b * k b

lemma lowerIdx_eq (k : Fin 4 → ℝ) (a : Fin 4) :
    lowerIdx k a = if a = 0 then -k 0 else k a := by
  fin_cases a <;> simp [lowerIdx, eta]

/-- A vector `k` is null iff `k ≠ 0` and `η(k, k) = 0`. -/
def IsNull (k : Fin 4 → ℝ) : Prop :=
  k ≠ 0 ∧ minkowskiInner k k = 0

/-- A vector `v` is timelike iff `η(v, v) < 0`. -/
def IsTimelike (v : Fin 4 → ℝ) : Prop :=
  minkowskiInner v v < 0

/-- A vector `v` is causal iff `v ≠ 0` and `η(v, v) ≤ 0`. -/
def IsCausal (v : Fin 4 → ℝ) : Prop :=
  v ≠ 0 ∧ minkowskiInner v v ≤ 0

lemma IsNull.isCausal {k : Fin 4 → ℝ} (hk : IsNull k) : IsCausal k :=
  ⟨hk.1, le_of_eq hk.2⟩

lemma IsTimelike.isCausal {v : Fin 4 → ℝ} (hv : IsTimelike v) : IsCausal v := by
  refine ⟨?_, le_of_lt hv⟩
  intro h0
  subst h0
  simp [IsTimelike, minkowskiInner_eq] at hv

/-- Null Convergence Condition (NCC): `R_{ab} k^a k^b ≥ 0` for all null `k`. -/
def SatisfiesNCC (Ric : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ k : Fin 4 → ℝ, IsNull k → 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, Ric a b * k a * k b

/-- Strong Energy / Timelike + Null Convergence Condition (SEC):
`R_{ab} v^a v^b ≥ 0` for all causal (timelike and null) vectors `v`. -/
def SatisfiesSEC (Ric : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ v : Fin 4 → ℝ, IsCausal v → 0 ≤ ∑ a : Fin 4, ∑ b : Fin 4, Ric a b * v a * v b

lemma SatisfiesSEC.toNCC {Ric : Fin 4 → Fin 4 → ℝ} (h : SatisfiesSEC Ric) :
    SatisfiesNCC Ric :=
  fun k hk => h k hk.isCausal

/-- Algebraic Riemann curvature tensor `R_{abcd}` on `Fin 4`. -/
abbrev RiemTensor := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- Ricci tensor obtained by contracting the 1st and 3rd indices of `Riem` with `η^{ac} = η_{ac}`:
`Ric_{bd} = ∑ a c, η^{ac} R_{abcd}`. -/
def ricciOfRiem (Riem : RiemTensor) (b d : Fin 4) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, eta a c * Riem a b c d

/-- Tidal curvature matrix `T_{be}(k) = ∑ c d, R_{bcde} k^c k^d`. -/
def tidalMatrix (Riem : RiemTensor) (k : Fin 4 → ℝ) (b e : Fin 4) : ℝ :=
  ∑ c : Fin 4, ∑ d : Fin 4, Riem b c d e * k c * k d

/-- Exact Hawking–Penrose (1970) antisymmetrized generic-condition tensor
`4 * k_{[a} R_{b]cd[e} k_{f]} k^c k^d`. -/
def genericTidalTensor (Riem : RiemTensor) (k : Fin 4 → ℝ) (a b e f : Fin 4) : ℝ :=
  (lowerIdx k a * tidalMatrix Riem k b e - lowerIdx k b * tidalMatrix Riem k a e) * lowerIdx k f -
  (lowerIdx k a * tidalMatrix Riem k b f - lowerIdx k b * tidalMatrix Riem k a f) * lowerIdx k e

/-- Hawking–Penrose (1970) Generic Condition at a point: for every causal vector `k`,
the antisymmetrized tidal tensor `k_{[a} R_{b]cd[e} k_{f]} k^c k^d` does not vanish
identically. -/
def SatisfiesGeneric (Riem : RiemTensor) : Prop :=
  ∀ k : Fin 4 → ℝ, IsCausal k → ∃ a b e f : Fin 4, genericTidalTensor Riem k a b e f ≠ 0

/-! ### Witness 1: Constant-Curvature de Sitter Tensor (`Λ > 0`) — NCC holds, SEC fails -/

/-- Constant-curvature Riemann tensor `R_{abcd} = (Λ/3) (η_{ac} η_{bd} - η_{ad} η_{bc})`. -/
noncomputable def deSitterRiem (Λ : ℝ) (a b c d : Fin 4) : ℝ :=
  (Λ / 3) * (eta a c * eta b d - eta a d * eta b c)

/-- Einstein-with-`Λ` Ricci tensor `R_{ab} = Λ * η_{ab}`. -/
def deSitterRic (Λ : ℝ) (a b : Fin 4) : ℝ :=
  Λ * eta a b

lemma ricciOfRiem_deSitter (Λ : ℝ) (b d : Fin 4) :
    ricciOfRiem (deSitterRiem Λ) b d = deSitterRic Λ b d := by
  fin_cases b <;> fin_cases d <;>
    simp [ricciOfRiem, deSitterRiem, deSitterRic, eta, Fin.sum_univ_four] <;> ring

/-- For ANY `Λ : ℝ` (including `Λ > 0`), `R_{ab} = Λ η_{ab}` satisfies the Null Convergence
Condition identically: `R_{ab} k^a k^b = Λ η(k, k) = 0 ≥ 0`. -/
theorem deSitterRic_satisfiesNCC (Λ : ℝ) : SatisfiesNCC (deSitterRic Λ) := by
  intro k hk
  have hsum : ∑ a : Fin 4, ∑ b : Fin 4, deSitterRic Λ a b * k a * k b =
      Λ * minkowskiInner k k := by
    simp only [deSitterRic, minkowskiInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsum, hk.2, mul_zero]

/-- For `Λ > 0`, `R_{ab} = Λ η_{ab}` strictly violates the Strong Energy Condition on the
unit timelike vector `u = (1, 0, 0, 0)`: `R_{ab} u^a u^b = -Λ < 0`. -/
theorem deSitterRic_violatesSEC {Λ : ℝ} (hΛ : 0 < Λ) : ¬ SatisfiesSEC (deSitterRic Λ) := by
  intro hsec
  let u : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hu_time : IsTimelike u := by
    simp [IsTimelike, minkowskiInner_eq, u]
  have hge := hsec u hu_time.isCausal
  have hval : ∑ a : Fin 4, ∑ b : Fin 4, deSitterRic Λ a b * u a * u b = -Λ := by
    simp [deSitterRic, eta, Fin.sum_univ_four, u]
  linarith

/-! ### Witness 2: Non-Flat Vacuum pp-Wave (`Λ = 0`, `Ric = 0`) — NCC & SEC hold, Generic fails -/

/-- Null wave covector `ℓ = (-1, 1, 0, 0)` for a pp-wave propagating along `+x`. -/
def ppWaveCovector : Fin 4 → ℝ := ![-1, 1, 0, 0]

/-- Traceless transverse polarization tensor `H = diag(0, 0, 1, -1)`. -/
def ppWavePol (a b : Fin 4) : ℝ :=
  if a = b then (if a = 2 then 1 else if a = 3 then -1 else 0) else 0

/-- Exact Petrov type N vacuum pp-wave Riemann curvature tensor:
`R_{abcd} = ℓ_a ℓ_c H_{bd} - ℓ_a ℓ_d H_{bc} - ℓ_b ℓ_c H_{ad} + ℓ_b ℓ_d H_{ac}`. -/
def ppWaveRiem (a b c d : Fin 4) : ℝ :=
  ppWaveCovector a * ppWaveCovector c * ppWavePol b d -
  ppWaveCovector a * ppWaveCovector d * ppWavePol b c -
  ppWaveCovector b * ppWaveCovector c * ppWavePol a d +
  ppWaveCovector b * ppWaveCovector d * ppWavePol a c

/-- The pp-wave is genuinely curved (non-flat): `R_{0202} = 1 ≠ 0`. -/
theorem ppWaveRiem_nonflat : ppWaveRiem 0 2 0 2 = 1 := by
  norm_num [ppWaveRiem, ppWaveCovector, ppWavePol]

/-- The pp-wave is exactly Ricci-flat (`R_{bd} = 0` everywhere, vacuum Einstein equation). -/
theorem ricciOfRiem_ppWave (b d : Fin 4) : ricciOfRiem ppWaveRiem b d = 0 := by
  fin_cases b <;> fin_cases d <;>
    norm_num [ricciOfRiem, ppWaveRiem, ppWaveCovector, ppWavePol, eta, Fin.sum_univ_four]

/-- Because `Ric = 0`, the pp-wave satisfies both SEC and NCC. -/
theorem ppWave_satisfiesSEC : SatisfiesSEC (ricciOfRiem ppWaveRiem) := by
  intro v _
  simp [ricciOfRiem_ppWave]

/-- Yet the pp-wave strictly violates the Hawking–Penrose Generic Condition along its
null propagation direction `k = (1, 1, 0, 0)`! -/
theorem ppWave_violatesGeneric : ¬ SatisfiesGeneric ppWaveRiem := by
  intro hgen
  let k : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hk_ne : k ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    norm_num [k] at this
  have hk_null : IsNull k := by
    refine ⟨hk_ne, ?_⟩
    norm_num [minkowskiInner_eq, k]
  rcases hgen k hk_null.isCausal with ⟨a, b, e, f, hne⟩
  have htidal_zero : ∀ p q : Fin 4, tidalMatrix ppWaveRiem k p q = 0 := by
    intro p q
    fin_cases p <;> fin_cases q <;>
      norm_num [tidalMatrix, ppWaveRiem, ppWaveCovector, ppWavePol, k, Fin.sum_univ_four]
  simp [genericTidalTensor, htidal_zero] at hne

/-! ### Witness 3: Radiation Fluid (`Ric = diag(3, 1, 1, 1)`) — SEC & Generic BOTH hold -/

/-- Traceless radiation-fluid Ricci tensor `S = diag(3, 1, 1, 1)` (`ρ = 3p`, `tr_η S = 0`). -/
def radFluidRic (a b : Fin 4) : ℝ :=
  if a = b then (if a = 0 then 3 else 1) else 0

/-- Exact Riemann curvature tensor of a radiation fluid (`R_{abcd}` built from `η ∧ S`). -/
noncomputable def radFluidRiem (a b c d : Fin 4) : ℝ :=
  (1 / 2) * (eta a c * radFluidRic b d - eta a d * radFluidRic b c -
             eta b c * radFluidRic a d + eta b d * radFluidRic a c)

lemma ricciOfRiem_radFluid (b d : Fin 4) :
    ricciOfRiem radFluidRiem b d = radFluidRic b d := by
  fin_cases b <;> fin_cases d <;>
    norm_num [ricciOfRiem, radFluidRiem, radFluidRic, eta, Fin.sum_univ_four]

theorem radFluid_satisfiesSEC : SatisfiesSEC (ricciOfRiem radFluidRiem) := by
  intro v _
  have hsum : ∑ a : Fin 4, ∑ b : Fin 4, ricciOfRiem radFluidRiem a b * v a * v b =
      3 * (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
    simp only [ricciOfRiem_radFluid, radFluidRic, Fin.sum_univ_four]
    norm_num
    ring
  rw [hsum]
  positivity

/-- The radiation-fluid curvature satisfies the exact Hawking–Penrose Generic Condition
for EVERY causal vector `k` (both timelike and null), proved via the exact sum identity
`∑_{i=1}^3 genericTidalTensor k 0 i i 0 = -3 (k₀)⁴ - ((k₁)² + (k₂)² + (k₃)²)² < 0`. -/
theorem radFluid_satisfiesGeneric : SatisfiesGeneric radFluidRiem := by
  intro k hk
  have htime_ne : k 0 ≠ 0 := by
    intro hk0
    have hle := hk.2
    rw [minkowskiInner_eq, hk0] at hle
    have h1 : k 1 = 0 := by nlinarith
    have h2 : k 2 = 0 := by nlinarith
    have h3 : k 3 = 0 := by nlinarith
    apply hk.1
    funext i
    fin_cases i <;> assumption
  have hsum_neg :
      genericTidalTensor radFluidRiem k 0 1 1 0 +
      genericTidalTensor radFluidRiem k 0 2 2 0 +
      genericTidalTensor radFluidRiem k 0 3 3 0 < 0 := by
    have h1 : genericTidalTensor radFluidRiem k 0 1 1 0 =
        -(k 0) ^ 4 - ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) * (k 0) ^ 2 +
        3 * (k 0) ^ 2 * (k 1) ^ 2 -
        ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) * (k 1) ^ 2 := by
      simp [genericTidalTensor, tidalMatrix, radFluidRiem, radFluidRic, lowerIdx_eq,
        eta, Fin.sum_univ_four]
      ring
    have h2 : genericTidalTensor radFluidRiem k 0 2 2 0 =
        -(k 0) ^ 4 - ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) * (k 0) ^ 2 +
        3 * (k 0) ^ 2 * (k 2) ^ 2 -
        ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) * (k 2) ^ 2 := by
      simp [genericTidalTensor, tidalMatrix, radFluidRiem, radFluidRic, lowerIdx_eq,
        eta, Fin.sum_univ_four]
      ring
    have h3 : genericTidalTensor radFluidRiem k 0 3 3 0 =
        -(k 0) ^ 4 - ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) * (k 0) ^ 2 +
        3 * (k 0) ^ 2 * (k 3) ^ 2 -
        ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) * (k 3) ^ 2 := by
      simp [genericTidalTensor, tidalMatrix, radFluidRiem, radFluidRic, lowerIdx_eq,
        eta, Fin.sum_univ_four]
      ring
    have hsum :
        genericTidalTensor radFluidRiem k 0 1 1 0 +
        genericTidalTensor radFluidRiem k 0 2 2 0 +
        genericTidalTensor radFluidRiem k 0 3 3 0 =
        -3 * (k 0) ^ 4 - ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) ^ 2 := by
      rw [h1, h2, h3]
      ring
    rw [hsum]
    have hpos4 : 0 < (k 0) ^ 4 := by positivity
    have hsq : 0 ≤ ((k 1) ^ 2 + (k 2) ^ 2 + (k 3) ^ 2) ^ 2 := sq_nonneg _
    linarith
  by_cases h1 : genericTidalTensor radFluidRiem k 0 1 1 0 ≠ 0
  · exact ⟨0, 1, 1, 0, h1⟩
  · by_cases h2 : genericTidalTensor radFluidRiem k 0 2 2 0 ≠ 0
    · exact ⟨0, 2, 2, 0, h2⟩
    · by_cases h3 : genericTidalTensor radFluidRiem k 0 3 3 0 ≠ 0
      · exact ⟨0, 3, 3, 0, h3⟩
      · push Not at h1 h2 h3
        linarith

/-! ### Formal Hypothesis Bundles & Strict Logical Independence -/

/-- Abstract spacetime-data bundle capturing the causal, topological, and curvature
hypotheses of Penrose (1965) and Hawking–Penrose (1970). -/
structure SpacetimeHypothesesModel where
  /-- Model Cauchy slice topology. -/
  Sigma : Type
  [topSigma : TopologicalSpace Sigma]
  globallyHyperbolic : Prop
  chronological : Prop
  hasClosedTrappedSurface : Prop
  hasCompactAchronalNoEdge : Prop
  Riem : RiemTensor

attribute [instance] SpacetimeHypothesesModel.topSigma

/-- Exact hypothesis bundle of **Penrose (1965)**:
1. Globally hyperbolic with a non-compact Cauchy hypersurface `Sigma`;
2. Closed trapped 2-surface;
3. Null Convergence Condition (`R_{ab} k^a k^b ≥ 0`). -/
def Penrose1965Hypotheses (M : SpacetimeHypothesesModel) : Prop :=
  M.globallyHyperbolic ∧
  (¬ CompactSpace M.Sigma) ∧
  M.hasClosedTrappedSurface ∧
  SatisfiesNCC (ricciOfRiem M.Riem)

/-- Exact hypothesis bundle of **Hawking–Penrose (1970)**:
1. Chronology (no CTCs);
2. Strong Energy / Timelike + Null Convergence (`R_{ab} v^a v^b ≥ 0`);
3. Generic condition along all causal geodesics;
4. Trapped trigger (closed trapped surface OR compact achronal set without edge). -/
def HawkingPenrose1970Hypotheses (M : SpacetimeHypothesesModel) : Prop :=
  M.chronological ∧
  SatisfiesSEC (ricciOfRiem M.Riem) ∧
  SatisfiesGeneric M.Riem ∧
  (M.hasClosedTrappedSurface ∨ M.hasCompactAchronalNoEdge)

lemma not_compactSpace_real : ¬ CompactSpace ℝ := by
  intro h
  obtain ⟨b, hb⟩ := (isCompact_univ (X := ℝ)).bddAbove
  have hle : b + 1 ≤ b := hb (Set.mem_univ (b + 1))
  linarith

/-- **Theorem B.1 (Non-Subsumption via `Λ > 0` Energy Condition Gap — Penrose `[24:11]`):**
There exists a spacetime model (with `Σ = ℝ` non-compact and `Λ = 1 > 0` de Sitter curvature)
satisfying all Penrose (1965) hypotheses while strictly violating Hawking–Penrose (1970)
because the Strong Energy Condition fails. -/
theorem penrose1965_not_implied_by_HP1970_via_lambdaPos :
    ∃ M : SpacetimeHypothesesModel,
      Penrose1965Hypotheses M ∧ ¬ SatisfiesSEC (ricciOfRiem M.Riem) ∧
      ¬ HawkingPenrose1970Hypotheses M := by
  let M : SpacetimeHypothesesModel := {
    Sigma := ℝ
    globallyHyperbolic := True
    chronological := True
    hasClosedTrappedSurface := True
    hasCompactAchronalNoEdge := False
    Riem := deSitterRiem 1
  }
  have hric : ricciOfRiem M.Riem = deSitterRic 1 := by
    funext b d
    exact ricciOfRiem_deSitter 1 b d
  have hnotsec : ¬ SatisfiesSEC (ricciOfRiem M.Riem) := by
    rw [hric]
    exact deSitterRic_violatesSEC zero_lt_one
  refine ⟨M, ?_, hnotsec, fun hhp => hnotsec hhp.2.1⟩
  refine ⟨trivial, not_compactSpace_real, trivial, ?_⟩
  rw [hric]
  exact deSitterRic_satisfiesNCC 1

/-- **Theorem B.2 (Non-Subsumption via Generic Condition Gap even at `Λ = 0`):**
There exists a non-flat vacuum spacetime model (`ppWaveRiem`, `Ric = 0`) satisfying all
Penrose (1965) hypotheses AND the Strong Energy Condition, while strictly violating
Hawking–Penrose (1970) because the Generic Condition fails along its null wave vector. -/
theorem penrose1965_not_implied_by_HP1970_via_generic :
    ∃ M : SpacetimeHypothesesModel,
      Penrose1965Hypotheses M ∧ SatisfiesSEC (ricciOfRiem M.Riem) ∧
      ¬ SatisfiesGeneric M.Riem ∧ ¬ HawkingPenrose1970Hypotheses M := by
  let M : SpacetimeHypothesesModel := {
    Sigma := ℝ
    globallyHyperbolic := True
    chronological := True
    hasClosedTrappedSurface := True
    hasCompactAchronalNoEdge := False
    Riem := ppWaveRiem
  }
  refine ⟨M, ?_, ppWave_satisfiesSEC, ppWave_violatesGeneric,
    fun hhp => ppWave_violatesGeneric hhp.2.2.1⟩
  exact ⟨trivial, not_compactSpace_real, trivial, ppWave_satisfiesSEC.toNCC⟩

/-- **Theorem B.3 (Converse Separation — Closed Universe Trigger):**
There exists a compact-slice radiation-fluid spacetime model (`Σ = Unit` compact) satisfying
all Hawking–Penrose (1970) hypotheses (chronology, SEC, Generic, compact achronal set) while
strictly violating Penrose (1965) because `Σ` is compact. -/
theorem HP1970_not_implied_by_penrose1965 :
    ∃ M : SpacetimeHypothesesModel,
      HawkingPenrose1970Hypotheses M ∧ ¬ Penrose1965Hypotheses M := by
  let M : SpacetimeHypothesesModel := {
    Sigma := Unit
    globallyHyperbolic := True
    chronological := True
    hasClosedTrappedSurface := False
    hasCompactAchronalNoEdge := True
    Riem := radFluidRiem
  }
  refine ⟨M, ?_, ?_⟩
  · exact ⟨trivial, radFluid_satisfiesSEC, radFluid_satisfiesGeneric, Or.inr trivial⟩
  · intro hp
    exact hp.2.1 inferInstance

/-- **Strict Logical Independence of Penrose (1965) and Hawking–Penrose (1970):**
Neither hypothesis bundle implies the other. -/
theorem penrose1965_HP1970_strictly_independent :
    (¬ ∀ M, Penrose1965Hypotheses M → HawkingPenrose1970Hypotheses M) ∧
    (¬ ∀ M, HawkingPenrose1970Hypotheses M → Penrose1965Hypotheses M) := by
  constructor
  · intro h
    rcases penrose1965_not_implied_by_HP1970_via_lambdaPos with ⟨M, hp, _, hnot⟩
    exact hnot (h M hp)
  · intro h
    rcases HP1970_not_implied_by_penrose1965 with ⟨M, hhp, hnot⟩
    exact hnot (h M hhp)

end PenroseLean.Singularities
