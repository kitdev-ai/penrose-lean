# `PenroseLean`: Machine-Checked Formalization of Roger Penrose's Mathematical Physics Programme

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![sorry: 0](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verification--trust-audit)
[![custom axioms: 0](https://img.shields.io/badge/custom%20axioms-0-brightgreen.svg)](#verification--trust-audit)
[![native_decide: 0](https://img.shields.io/badge/native__decide-0-brightgreen.svg)](#verification--trust-audit)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/license-Apache--2.0%20%2F%20CC--BY--4.0-informational.svg)](#licensing)

**`PenroseLean`** (`kitdev-ai/penrose-lean`, release `v0.1.0`) is a unified, zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4 (`v4.36.0`) library built on `mathlib4` with a verified [`Physlib`](https://github.com/leanprover-community/physlib) Minkowski-form bridge (`minkowskiForm_eq_physlib`). It formalizes core mathematical theorems, sharp algebraic obstructions, and cross-pillar connections spanning all five pillars of Roger Penrose's mathematical physics programme—plus a synthesis module (`PenroseLean.CrossPillarInsights`) containing two cross-pillar algebraic/signature bridges and two structured cross-pillar summary conjunctions.

| Metric | Verified Value |
| :--- | :--- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (`mathlib4` + `Physlib` bridge) |
| Lean source files | **21 files** (17 proof modules + 4 umbrella modules) |
| Total Lean 4 LOC | **7,870 lines** |
| Authored declarations | **306** (`241 theorem` + `65 lemma`) |
| Kernel-verified constants | **684** theorem constants in `PenroseLean.*` |
| `sorry` / `admit` | **0** |
| Custom `axiom` declarations | **0** |
| `native_decide` uses | **0** |
| Executable axiom audit | [`scripts/audit_axioms.lean`](scripts/audit_axioms.lean) (`lake env lean scripts/audit_axioms.lean`) |
| Kernel axiom footprint (`Lean.collectAxioms`) | Strictly `[propext, Classical.choice, Quot.sound]` across all 684 constants |

**Companion Paper & Reports:**
- Research paper PDF: [`paper/penrose_lean_paper.pdf`](paper/penrose_lean_paper.pdf) (compiled from [`paper/main.typ`](paper/main.typ); synced arXiv LaTeX bundle in [`paper/main.tex`](paper/main.tex), [`paper/main.bbl`](paper/main.bbl), [`paper/references.bib`](paper/references.bib), [`paper/arxiv_source.tar.gz`](paper/arxiv_source.tar.gz))
- Complete module-by-module verification report: [`PENROSE_LEAN_REPORT.md`](PENROSE_LEAN_REPORT.md)

---

## Six Mathematical-Physics Refinements Surfaced by Formalization

1. **Three-Tier de Sitter Dirac CCC Conformal-Mass / WKB Phase Audit (`DiracZigZagScaling.lean`):**
   Taking the Penrose–Rindler spinor conformal connection shift, universal $\Upsilon_{AA'} = \Omega^{-1}\nabla_{AA'}\Omega$ cancellation uniquely forces conformal weight $w = -1$ (`upsilon_weight_characterization`), under which the zig-zag Weyl–Dirac mass transforms as $\hat{m} = \Omega^{-1} m$ (`zigzag_dirac_conformal_rescaling`). This exposes an exact Big Bang vs. $\mathscr{I}^+$ asymmetry: at the Big Bang ($\Omega = a^{-1} \to \infty$), $\hat{m} = m a \to 0$ (`bigBang_conformalMass_tendsto_zero`), whereas at de Sitter $\mathscr{I}^+$ ($\Omega(\eta) = -H\eta \to 0^+$), constant $m > 0$ forces *both* $\hat{m}(\eta) \to +\infty$ and diverging 1D WKB phase $\int_{-\eta_0}^{-\varepsilon} \hat{m}\,d\eta = \frac{m}{H}\ln(\eta_0/\varepsilon) \to +\infty$. Quantifying decay thresholds for Meissner–Penrose (`arXiv:2503.24263`), Lean isolates **three exact tiers**:
   - $m(\eta) = c / |\ln(-\eta)|$: accumulated phase still diverges (`threshold1_log_decay_phase_diverges`);
   - $m(\eta) = c / |\ln(-\eta)|^{1+\delta}$ ($\delta > 0$): **intermediate regime** where total phase converges while $\hat{m}(\eta) \to +\infty$ (`threshold2_superlog_decay_phase_converges`, `threshold2_superlog_conformalMass_still_diverges`);
   - Strict conformal-mass vanishing $\hat{m}(\eta) \to 0$ holds **if and only if** $m(\eta)/(-\eta) \to 0$, i.e., decay strictly faster than $e^{-Ht}$ (`threshold3_strict_vanishing_iff_faster_than_omega`, `threshold3_cosmic_time_form`).

2. **Past-Light-Cone "Two Realities" Boundary: EPR-2 Consistency vs. GHZ-3 & Hardy-2/Myrvold Breakdown (`TwoRealitiesAndEPR.lean`, `GHZHardyObstruction.lean`):**
   Single-copy state ascertainment is impossible for $d \ge 2$ (`no_universal_single_copy_ascertainment_of_two_le`), whereas Einstein's projective confirmation holds without disturbance (`einstein_confirmation_theorem`). Penrose's single-ray past-light-cone retrocausal ontology is globally consistent, Lorentz-order invariant (purity $1$), and strictly no-signaling on 2-party EPR singlets (`epr_past_light_cone_retrocausal_consistency`, `epr_strict_no_signaling`). However, it breaks down strictly on **both** 3-party GHZ states (conditional reduced states $\rho_B = \rho_C = \frac{1}{2}I_2$ have purity $\frac{1}{2}$, forbidding any single-qubit pure ray: `ghz_cond_no_single_qubit_pure_ray`, `ghz_no_deterministic_single_wing_assignment`) **and** 2-party non-maximally entangled Hardy models (`myrvold_lorentz_invariant_single_wing_nogo : LorentzSingleWingHardyModel → False`), paired with algebraic positivity ($1/12 > 0$) of the joint two-wing Hardy event (`joint_flash_hardy_consistent`).

3. **Finite-Dimensional Trace Obstruction vs. Weyl Canonical Markovian Collapse Heating (`MarkovianHeatingNoGo.lean`):**
   For Hermitian Lindblad collapse operators $L = L^\dagger$, the energy rate obeys $\mathrm{Tr}(H \mathcal{D}_L(\rho)) = -\frac{1}{2}\mathrm{Tr}(\rho [L,[L,H]])$ (`energyRate_eq_sum_double_comm`). Formalizing the canonical spatial heating law $-\frac{1}{2}[L,[L,H]] = \frac{\hbar^2}{2m}G^2$ (`double_comm_kinetic_eq`) exposed an exact finite-dimensional trace / Wielandt–Wintner obstruction—the finite-dimensional special case of Kleinecke–Shirokov (`finite_dim_canonical_obstruction`): no nonzero Hermitian matrix $G \in M_n(\mathbb{C})$ can satisfy $[P,L] = -i\hbar G$ with $[G,L]=0$ because $\mathrm{Tr}(G^2) = 0$. The canonical theorem is therefore witnessed on the infinite-dimensional Weyl algebra `Module.End ℂ (Polynomial ℂ)` (`weyl_algebra_nonvacuous_witness`), while finite-dimensional systems obey the exact pairwise spectral law $d\langle H\rangle/dt = \frac{\gamma}{2}\sum_{i,j}(E_j - E_i)(p_i - p_j)|L_{ij}|^2 \ge 0$ (`passive_state_heating_pos`), verified strictly positive on all ground and Gibbs states of a 3-site cyclic kinetic lattice (`ring3_spatial_collapse_heating_strict_pos`).

4. **$\Lambda$-Triality Unification across CCC, Infinity Twistors, and Curvature Independence (`CrossPillarInsights.lean`, `WeylAndCCC.lean`, `InfinityTwistorGoogly.lean`, `Penrose1965VsHP1970.lean`):**
   Bridging `(+,-,-,-)` (`Physlib`/Penrose–Rindler) and `(-,+,+,+)` (Wald/Hawking–Ellis) signatures (`minkowskiInner_eq_neg_minkowskiForm`, `deSitter_ricciScalar_mostlyPlus`), `lambda_triality_unification` proves that $\mathrm{sgn}(\Lambda)$ simultaneously governs three pillars:
   - **$\Lambda > 0$ (unique CCC + Palatial + NCC-not-SEC regime, `lambda_gt_zero_unique_ccc_palatial_regime`):** $\mathscr{I}^+$ is spacelike; $I_{\alpha\beta}(\Lambda)$ is rank-4 non-degenerate symplectic ($I_{\alpha\gamma}I^{\gamma\beta} = +(\Lambda/6)\delta_\alpha^\beta$, $\det = (\Lambda/6)^2$) with polynomial Poisson center collapsed to $\mathbb{C}$; vacuum curvature satisfies NCC while strictly violating SEC (`deSitter_separates_1965_from_1970`).
   - **$\Lambda = 0$ (asymptotically flat / pre-1998 Googly regime):** $\mathscr{I}^+$ is null; $I_{\alpha\beta}(0)$ is rank-2 degenerate ($I_{\alpha\gamma}I^{\gamma\beta}=0$) with non-constant $\pi_{A'}$ Casimirs (`pi_is_nontrivial_casimir_at_zero`) and $\Lambda \to 0$ contraction onto the flat fiberwise bracket (`twistorPoisson_coeff_contraction`); at the algebraic curvature-condition level, a non-flat vacuum Petrov type N pp-wave tensor (`ppWaveRiem`) satisfies NCC and SEC while violating the pointwise Generic Condition (`ppWave_violatesGeneric`).
   - **$\Lambda < 0$ (AdS / Witten string regime):** $\mathscr{I}^+$ is timelike; $I_{\alpha\beta}(\Lambda)$ remains rank-4 non-degenerate with center $\mathbb{C}$; AdS vacuum satisfies both NCC and SEC (`deSitterRic_satisfiesSEC_iff`).
   Together with a compact radiation-fluid curvature witness (`HP1970_not_implied_by_penrose1965`), `penrose1965_HP1970_strictly_independent` establishes algebraic curvature-condition and abstract hypothesis-bundle independence between Penrose (1965) and Hawking–Penrose (1970).

5. **Equivalence-Principle Sign-Dual Phase & Factor-of-2 DP Self-Energy Reconciliation (`EquivalencePrinciplePhase.lean`, `DiosiPenroseSelfEnergy.lean`):**
   Formalizing Penrose's (2014) exact 1D free-fall/lab Schrödinger PDE equivalence (`lab_schrodinger_iff_free_fall`, with $V(x) = +mgx$, $X = x + \frac{1}{2}gt^2$, and $\Phi(x,t) = -m g x t - \frac{1}{6} m g^2 t^3$) and its $g \mapsto -g$ sign dual (`lab_schrodinger_downward_iff_free_fall`, `eqPrinciplePhase_neg_g`) confirms that flipping $g$ flips only the linear term while keeping $-\frac{1}{6} m g^2 t^3$ negative, and any two-branch superposition with $g_1^2 \neq g_2^2$ incurs a non-stationary cubic relative phase (`deltaPhase_not_separable_stationary`). In parallel, `DiosiPenroseSelfEnergy.lean` reconciles Penrose's $\frac{1}{4\pi G}$ and Diósi's $\frac{1}{8\pi G}$ conventions by an exact factor of $2$ across Fourier, lattice, continuum, and uniform-sphere algebraic forms, culminating in the exact Planck-scale identity (`tauDP_planck_eq_planckTime`).

6. **Epistemic Quantifier Boundary & Frauchiger–Renner Scale Split (`PenroseSoundnessHierarchy.lean`, `SchurgerAccumulator.lean`, `FrauchigerRennerOR.lean`):**
   Formalizing Stage I diagonalization over `Nat.Partrec.Code` (`penrose_stage1_diagonal`), abstract HBL/Löb/Gödel II, and the strict 4-tier soundness predicate chain `Sound ⊊ ωConsistent ⊊ Σ₁Sound ⊊ Consistent` (`soundness_hierarchy_chain`) isolates Lindström's explicit-index (*de re*) anti-mechanist impossibility (`penrose_lindstrom_no_de_re_index`) from a 2-world S5 Kripke modal illustration (`carlson_existential_escape_consistent`) of the *de dicto* quantifier shift motivated by Carlson (2000). `penrose_programme_unified_summary` bundles this alongside the Frauchiger–Renner (2018) probability table (`fr_quantum_probabilities`), contradiction (`frauchiger_renner_contradiction`), and macroscopic DP-OR scale split (`dp_or_macroscopic_escape`, $E_G t_{\mathrm{exp}} \ge \hbar$).

---

## Scope & Modeling Boundaries

To build a unified, zero-`sorry` cross-pillar library on today's `mathlib4`/`Physlib` stack, several relativistic, differential-geometric, and proof-theoretic components are intentionally formalized at algebraic, pointwise, 1D-analytic, or abstract-interface levels. We state these boundaries explicitly:

| Module | Kernel-Verified Core | Explicit Modeling Boundary |
| :--- | :--- | :--- |
| `Penrose1965VsHP1970.lean` | Compact-to-noncompact topological contradiction; exact 4D algebraic curvature witnesses (`deSitterRiem`, `ppWaveRiem`, `radFluidRiem`) & abstract hypothesis-bundle independence. | `SpacetimeHypothesesModel` decouples the pointwise `Riem` tensor from global causality flags; in full Lorentzian geometry, exact global vacuum pp-waves admit neither Cauchy hypersurfaces nor closed trapped surfaces (Penrose, *Rev. Mod. Phys.* 37, 215, 1965). |
| `PenroseSoundnessHierarchy.lean` | Stage I `Nat.Partrec.Code` diagonalization; abstract HBL/Löb/Gödel II; Lindström *de re* impossibility; 4-tier predicate separation & 2-world S5 quantifier-shift witness. | `ArithTheory` is an abstract sentence-predicate interface without first-order deductive closure; `carlson_existential_escape_consistent` is a 2-world S5 modal illustration of $\Box\exists \not\Rightarrow \exists\Box$ rather than full proof-theoretic Epistemic Arithmetic. |
| `InfinityTwistorGoogly.lean` | Exact $I_{\alpha\beta}(\Lambda)$, contractions ($I_{\alpha\gamma}I^{\gamma\beta}=+(\Lambda/6)\delta_\alpha^\beta$, $I_{\alpha\gamma}I^{\beta\gamma}=-(\Lambda/6)\delta_\alpha^\beta$), Jacobi identity on $\mathbb{C}[Z^0..Z^3]$, center collapse ($\Lambda\neq 0$), and closed 10-dim quadratic $\mathcal{O}(2)$ Lie algebra. | Formalizes the polynomial Poisson subalgebra ($\cong \mathfrak{sp}(4,\mathbb{C})$ on $\mathcal{O}(2)$ for $\Lambda\neq 0$), rather than infinite-dimensional meromorphic $w_{1+\infty}$ loop algebras or Čech cohomology $H^1(\mathbb{PT}^+,\mathcal{O}(2))$. |
| `GHZHardyObstruction.lean` & `FrauchigerRennerOR.lean` | Exact GHZ conditional purity ($\frac{1}{2}$) & contextuality; exact 4-condition Hardy probabilities & `LorentzSingleWingHardyModel → False`; exact 4-agent FR probability table ($P(\text{ok},\text{ok})=\frac{1}{12}$). | `joint_flash_hardy_consistent` verifies algebraic positivity of the joint two-wing Hardy event ($1/12 > 0$) rather than constructing Tumulka's full Lorentz-covariant multi-flash distribution; `Assumption_Q` encodes FR's epistemic inference steps directly. |
| `DiracZigZagScaling.lean` & `WeylAndCCC.lean` | Unique $w=-1$ $\Upsilon$-cancellation; exact `MeasureTheory.intervalIntegral` + `Filter.Tendsto` 3-tier dS phase/mass audit; dual-signature $\mathscr{I}^+$ causal trichotomy & trace-free algebraic Weyl. | Takes the Penrose–Rindler spinor connection shift and $\Omega=0$ boundary identity as algebraic inputs; phase audit is a 1D rest-frame WKB integral rather than full curved-spacetime Dirac PDEs. |
| `CrossPillarInsights.lean` | `twistor_intersection_determines_conformal_metric` (Theorem 1) and `lambda_triality_unification` (Theorem 2) prove genuine cross-pillar algebraic & signature bridges. | `ccc_collapse_thermodynamic_trilemma` (Theorem 4) and `penrose_programme_unified_summary` (Theorem 5) are structured synthesis conjunctions aggregating independent pillar theorems. |
| `SchurgerAccumulator.lean` & `NullConeRigidity.lean` | Exact discrete-time zero-mean & multi-step back-averaging ramp bounds; 9/10 null-cone rigidity & `Physlib` Minkowski bridge. | Discrete-time random walk rather than continuous Itô Ornstein–Uhlenbeck SDE; **1 of 21 files** (`NullConeRigidity.lean`) imports `Physlib.Relativity.MinkowskiMatrix`. |

---

## Architecture & Module Map

| Module | Pillar | Lines | `theorem` | `lemma` | Total | Core Results |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `PenroseLean.lean` | Root | 36 | 0 | 0 | 0 | Top-level unified umbrella importing all 5 pillars + synthesis |
| `PenroseLean/ConformalTwistor.lean` | 1 & 5 | 19 | 0 | 0 | 0 | Pillars 1 & 5 umbrella |
| `PenroseLean/Conformal/NullConeRigidity.lean` | 1 | 391 | 7 | 7 | 14 | 9/10 null-cone rigidity, `Physlib` Minkowski bridge, 4D Maxwell iff $n=4$ |
| `PenroseLean/Conformal/WeylAndCCC.lean` | 1 | 549 | 14 | 2 | 16 | Trace-free Weyl, Friedrich rescaling, $\mathrm{sgn}(\Lambda)$ $\mathscr{I}^+$ trichotomy, Tod crossover |
| `PenroseLean/Conformal/DiracZigZagScaling.lean` | 1 | 626 | 15 | 5 | 20 | $\Upsilon$-cancellation iff $w=-1$, zig-zag Dirac scaling, 3 de Sitter WKB phase thresholds |
| `PenroseLean/Twistor/TwistorSpace.lean` | 5 | 389 | 16 | 3 | 19 | $\mathbb{T}=\mathbb{C}^2\times\mathbb{C}^2$, $SU(2,2)$ $(2,2)$ form, $\mathbb{P}\mathbb{N}$ real slice, Klein–Plücker quadric |
| `PenroseLean/Twistor/InfinityTwistorGoogly.lean` | 5 | 574 | 27 | 7 | 34 | $I_{\alpha\beta}(\Lambda)$, $\det=(\Lambda/6)^2$, Jacobi, center collapse, 10-dim poly $\mathcal{O}(2)$, $\Lambda\to 0$ limit |
| `PenroseLean/SingularitiesGodel.lean` | 2 & 4 | 16 | 0 | 0 | 0 | Pillars 2 & 4 umbrella |
| `PenroseLean/Singularities/RaychaudhuriAndQFC.lean` | 2 | 332 | 13 | 0 | 13 | Null/timelike Riccati blow-up, unified `FocusingLaw`, QFC $\Theta\equiv -1$ witness, Wall floor |
| `PenroseLean/Singularities/Penrose1965VsHP1970.lean` | 2 | 469 | 15 | 8 | 23 | Penrose (1965) topological contradiction; algebraic curvature & hypothesis-bundle independence |
| `PenroseLean/Singularities/BlackHoleArea.lean` | 2 | 365 | 7 | 10 | 17 | Christodoulou $M_{\mathrm{irr}}$, Penrose process & Hawking $1-1/\sqrt{2}$ bound, Kerr–Newman |
| `PenroseLean/Godel/PenroseSoundnessHierarchy.lean` | 4 | 479 | 15 | 4 | 19 | Stage I diagonalization, HBL/Löb/Gödel II, 4-tier predicate chain, Lindström vs. 2-world S5 |
| `PenroseLean/Godel/SchurgerAccumulator.lean` | 4 | 379 | 5 | 12 | 17 | Zero-drift leaky accumulator unconditional zero mean, back-averaging ramp witnesses |
| `PenroseLean/QuantumReality.lean` | 3 | 14 | 0 | 0 | 0 | Pillar 3 umbrella |
| `PenroseLean/QuantumReality/DiosiPenroseSelfEnergy.lean` | 3 | 445 | 26 | 0 | 26 | $E_G$ & $\tau_{\mathrm{DP}}$ (Fourier, lattice, continuum, sphere), factor-of-2 & Planck identity |
| `PenroseLean/QuantumReality/EquivalencePrinciplePhase.lean` | 3 | 365 | 15 | 0 | 15 | Exact 1D Schrödinger PDE equivalence ($X = x + \frac{1}{2}gt^2$), sign dual, two-branch divergence |
| `PenroseLean/QuantumReality/MarkovianHeatingNoGo.lean` | 3 | 681 | 17 | 1 | 18 | Lindblad double commutator, Weyl kinetic heating, finite-dim trace obstruction, 3-site ring |
| `PenroseLean/QuantumReality/TwoRealitiesAndEPR.lean` | 3 | 463 | 18 | 0 | 18 | No-ascertainment ($d\ge 2$), Einstein confirmation, EPR PLC consistency & no-signaling |
| `PenroseLean/QuantumReality/GHZHardyObstruction.lean` | 3 | 385 | 12 | 2 | 14 | GHZ mixedness & contextuality, Hardy conditions, Myrvold no-go & algebraic Hardy positivity |
| `PenroseLean/QuantumReality/FrauchigerRennerOR.lean` | 3 | 382 | 8 | 2 | 10 | Exact 4-agent FR table ($P(\text{ok},\text{ok})=1/12$), DP-OR escape & mesoscopic open regime |
| `PenroseLean/CrossPillarInsights.lean` | **All 5** | 511 | 11 | 2 | 13 | 2 algebraic/signature bridges (`lambda_triality_unification`, `twistor_intersection_determines_conformal_metric`) + 2 structured summary conjunctions |
| **Total** | **All 5** | **7,870** | **241** | **65** | **306** | **0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 684 kernel-verified theorem constants** |

---

## Building & Verifying Locally

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain)).

### Build Instructions
```bash
git clone https://github.com/kitdev-ai/penrose-lean.git
cd penrose-lean

# Fetch cached Mathlib oleans (avoids compiling Mathlib from scratch)
lake exe cache get

# Build the entire unified PenroseLean library (all 21 modules)
lake build PenroseLean
```

> **Note on `Physlib` cache:** `PenroseLean` pins `leanprover-community/physlib` (`3a61c790`) in `lakefile.toml` because `PenroseLean/Conformal/NullConeRigidity.lean` (1 of 21 files) imports `Physlib.Relativity.MinkowskiMatrix` for the verified bridge `minkowskiForm_eq_physlib`. Running `lake exe cache get` fetches Mathlib's `.olean` cache; on a fresh machine, Lake will additionally build `Physlib.Relativity.MinkowskiMatrix` and its transitive Physlib dependencies (or restore them if Physlib's artifact cache is fetched via `lake exe get_cache` inside `.lake/packages/Physlib`).

### Verification & Trust Audit
Run the executable 684-constant kernel axiom audit directly from the repository root:

```bash
lake env lean scripts/audit_axioms.lean
```

Expected output:
```text
PenroseLean Kernel Axiom Audit
  Theorem constants audited : 684
  Custom axioms declared    : 0
  sorryAx dependencies      : 0
  native_decide deps        : 0
  Axiom footprint           : [Classical.choice, Quot.sound, propext]
AUDIT PASSED: All PenroseLean.* theorem constants depend strictly on [propext, Classical.choice, Quot.sound].
```

---

## Ecosystem Interoperability

- **[`leanprover-community/physlib`](https://github.com/leanprover-community/physlib):** Direct `lakefile.toml` dependency; 1 of 21 files (`PenroseLean/Conformal/NullConeRigidity.lean`) imports `Physlib.Relativity.MinkowskiMatrix`, proving `minkowskiForm_eq_physlib` via an explicit equivalence `fin4EquivSum : Fin 4 ≃ Fin 1 ⊕ Fin 3`. The remaining 20 modules are standalone `mathlib4` formalizations designed for clean adaptation to Physlib conventions.
- **`mathlib4`:** Built natively on `LinearMap.BilinForm`, `Matrix.PosSemidef` / spectral theorem, `MvPolynomial.pderiv`, `MeasureTheory.intervalIntegral`, `Filter.Tendsto`, `Nat.Partrec.Code`, and `CompactSpace`/`ConnectedSpace`.
- **Modular Interfaces:** Abstract interfaces (`HBLSystem`, `EpistemicProvabilitySystem`, `FocusingLaw`, `SpacetimeHypothesesModel`) are structured for interoperability with `FormalizedFormalLogic/Foundation`, `drdedge/pseudo-riemannian-lean`, `iphysresearch/singularity-theorems-formalization`, and `lioristhmus/projective-twistor-einstein-germs-lean`.

---

## Citation

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff). If you use `PenroseLean` or the companion paper in academic work, please cite:

```bibtex
@misc{penroselean2026,
  title        = {{PenroseLean}: A Machine-Checked Formalization and Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme in Lean 4},
  author       = {Mohit (kitdev-ai)},
  year         = {2026},
  howpublished = {\url{https://github.com/kitdev-ai/penrose-lean}},
  note         = {Release v0.1.0; Lean 4.36.0 library (21 modules, 7,870 lines, 306 authored theorems and lemmas, 684 kernel-verified theorem constants, zero sorry, zero custom axioms)}
}
```

---

## Licensing

This repository is dual-licensed:
- **Code & Lean 4 Formalizations** (`PenroseLean/`, `PenroseLean.lean`, `scripts/`, `lakefile.toml`): **Apache License 2.0** ([`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE)).
- **Paper, Figures & Technical Reports** (`paper/`, `PENROSE_LEAN_REPORT.md`): **Creative Commons Attribution 4.0 International (CC BY 4.0)** ([`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0)).
