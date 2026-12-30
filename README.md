# `PenroseLean`: Machine-Checked Formalization of Roger Penrose's Mathematical Physics Programme

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![sorry: 0](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#verification--trust-audit)
[![custom axioms: 0](https://img.shields.io/badge/custom%20axioms-0-brightgreen.svg)](#verification--trust-audit)
[![native_decide: 0](https://img.shields.io/badge/native__decide-0-brightgreen.svg)](#verification--trust-audit)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/license-Apache--2.0%20%2F%20CC--BY--4.0-informational.svg)](#licensing)

**`PenroseLean`** (`kitdev-ai/penrose-lean`) is a unified, zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4 (`v4.36.0`) library built on `mathlib4` and [`Physlib`](https://github.com/leanprover-community/physlib) that formalizes the core mathematical theorems, sharp physical obstructions, and cross-pillar unifications spanning all five pillars of Roger Penrose's mathematical physics programme—plus a synthesis module (`PenroseLean.CrossPillarInsights`) proving machine-checked cross-pillar theorems directly inside the Lean kernel.

| Metric | Verified Value |
| :--- | :--- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (with `Physlib` + `mathlib4`) |
| Lean source files | **21 files** (17 proof modules + 4 umbrella modules) |
| Total Lean 4 LOC | **7,870 lines** |
| Authored declarations | **306** (`241 theorem` + `65 lemma`) |
| Kernel-verified constants | **684** theorem constants in `PenroseLean.*` |
| `sorry` / `admit` | **0** |
| Custom `axiom` declarations | **0** |
| `native_decide` uses | **0** |
| Kernel axiom footprint (`Lean.collectAxioms`) | Strictly `[propext, Classical.choice, Quot.sound]` across all 684 constants |

**Companion Paper & Reports:**
- Research paper PDF: [`paper/penrose_lean_paper.pdf`](paper/penrose_lean_paper.pdf) (compiled from [`paper/main.typ`](paper/main.typ); arXiv LaTeX bundle in [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/arxiv_source.tar.gz`](paper/arxiv_source.tar.gz))
- Complete module-by-module verification report: [`PENROSE_LEAN_REPORT.md`](PENROSE_LEAN_REPORT.md)

---

## Six Sharp Mathematical-Physics Insights Surfaced by Formalization

Rather than merely digitizing textbook definitions, formalizing Penrose's programme in Lean 4 surfaced six sharp structural theorems, obstructions, and literature refinements:

1. **Three-Tier de Sitter Dirac CCC Decay Obstruction (Sharpening Meissner–Penrose `arXiv:2503.24263`, `DiracZigZagScaling.lean`):**
   Universal $\Upsilon_{AA'} = \Omega^{-1}\nabla_{AA'}\Omega$ connection cancellation uniquely forces conformal weight $w = -1$ (`upsilon_weight_characterization`), under which the zig-zag Weyl–Dirac mass transforms as $\hat{m} = \Omega^{-1} m$ (`zigzag_dirac_conformal_rescaling`). This creates an exact Big Bang vs. $\mathscr{I}^+$ asymmetry: at the Big Bang ($\Omega = a^{-1} \to \infty$), $\hat{m} = m a \to 0$ (`bigBang_conformalMass_tendsto_zero`), whereas at de Sitter $\mathscr{I}^+$ ($\Omega(\eta) = -H\eta \to 0^+$), constant $m > 0$ forces *both* $\hat{m}(\eta) \to +\infty$ and diverging conformal phase $\int_{-\eta_0}^{-\varepsilon} \hat{m}\,d\eta = \frac{m}{H}\ln(\eta_0/\varepsilon) \to +\infty$. Lean isolates **three sharp thresholds**:
   - $m(\eta) = c / |\ln(-\eta)|$: accumulated phase still diverges (`threshold1_log_decay_phase_diverges`);
   - $m(\eta) = c / |\ln(-\eta)|^{1+\delta}$ ($\delta > 0$): **intermediate regime** where total phase converges while $\hat{m}(\eta) \to +\infty$ (`threshold2_superlog_decay_phase_converges`, `threshold2_superlog_conformalMass_still_diverges`);
   - Strict conformal-mass vanishing $\hat{m}(\eta) \to 0$ holds **if and only if** $m(\eta)/(-\eta) \to 0$, i.e., decay strictly faster than $e^{-Ht}$ (`threshold3_strict_vanishing_iff_faster_than_omega`, `threshold3_cosmic_time_form`).

2. **Past-Light-Cone "Two Realities" Boundary: EPR-2 Consistency vs. GHZ-3 & Hardy-2/Myrvold Breakdown (`TwoRealitiesAndEPR.lean`, `GHZHardyObstruction.lean`):**
   Single-copy state ascertainment is impossible for $d \ge 2$ (`no_universal_single_copy_ascertainment_of_two_le`), whereas Einstein's projective confirmation holds without disturbance (`einstein_confirmation_theorem`). Penrose's single-ray past-light-cone retrocausal ontology is globally consistent, Lorentz-order invariant (purity $1$), and strictly no-signaling on 2-party EPR singlets (`epr_past_light_cone_retrocausal_consistency`, `epr_strict_no_signaling`). However, it breaks down strictly on **both** 3-party GHZ states (conditional reduced states $\rho_B = \rho_C = \frac{1}{2}I_2$ have purity $\frac{1}{2}$, forbidding any single-qubit pure ray: `ghz_cond_no_single_qubit_pure_ray`, `ghz_no_deterministic_single_wing_assignment`) **and** 2-party non-maximally entangled Hardy states (`myrvold_lorentz_invariant_single_wing_nogo : LorentzSingleWingHardyModel → False`), forcing an upgrade to a joint multi-flash / two-time ontology (`joint_flash_hardy_consistent`).

3. **Kleinecke–Shirokov Finite-Dimensional Obstruction vs. Weyl Canonical Markovian Collapse Heating (`MarkovianHeatingNoGo.lean`):**
   For Hermitian Lindblad collapse operators $L = L^\dagger$, the energy rate obeys $\mathrm{Tr}(H \mathcal{D}_L(\rho)) = -\frac{1}{2}\mathrm{Tr}(\rho [L,[L,H]])$ (`energyRate_eq_sum_double_comm`). Formalizing the canonical spatial heating law $-\frac{1}{2}[L,[L,H]] = \frac{\hbar^2}{2m}G^2$ (`double_comm_kinetic_eq`) exposed an exact finite-dimensional obstruction (`finite_dim_canonical_obstruction`): no nonzero Hermitian matrix $G \in M_n(\mathbb{C})$ can satisfy $[P,L] = -i\hbar G$ with $[G,L]=0$ because $\mathrm{Tr}(G^2) = 0$. The canonical theorem is therefore witnessed on the infinite-dimensional Weyl algebra `Module.End ℂ (Polynomial ℂ)` (`weyl_algebra_nonvacuous_witness`), while finite-dimensional systems obey the exact pairwise spectral law $d\langle H\rangle/dt = \frac{\gamma}{2}\sum_{i,j}(E_j - E_i)(p_i - p_j)|L_{ij}|^2 \ge 0$ (`passive_state_heating_pos`), verified strictly positive on all ground and Gibbs states of a 3-site cyclic kinetic lattice (`ring3_spatial_collapse_heating_strict_pos`).

4. **$\Lambda$-Triality Unification across CCC, Palatial Googly, and Penrose (1965) vs. Hawking–Penrose (1970) (`CrossPillarInsights.lean`, `WeylAndCCC.lean`, `InfinityTwistorGoogly.lean`, `Penrose1965VsHP1970.lean`):**
   Bridging `(+,-,-,-)` (`Physlib`/Penrose–Rindler) and `(-,+,+,+)` (Wald/Hawking–Ellis) signatures (`minkowskiInner_eq_neg_minkowskiForm`, `deSitter_ricciScalar_mostlyPlus`), `lambda_triality_unification` proves that $\mathrm{sgn}(\Lambda)$ simultaneously controls three pillars:
   - **$\Lambda > 0$ (unique CCC + Palatial + 1965-not-1970 regime, `lambda_gt_zero_unique_ccc_palatial_regime`):** $\mathscr{I}^+$ is spacelike; $I_{\alpha\beta}(\Lambda)$ is rank-4 non-degenerate symplectic ($\det = (\Lambda/6)^2$) with Poisson center collapsed to $\mathbb{C}$; vacuum curvature satisfies NCC while strictly violating SEC (`deSitter_separates_1965_from_1970`).
   - **$\Lambda = 0$ (asymptotically flat / pre-1998 Googly / $w_{1+\infty}$ regime):** $\mathscr{I}^+$ is null; $I_{\alpha\beta}(0)$ is rank-2 degenerate ($I_{\alpha\gamma}I^{\gamma\beta}=0$) with non-constant $\pi_{A'}$ Casimirs (`pi_is_nontrivial_casimir_at_zero`) and $\Lambda \to 0$ contraction onto the flat fiberwise $w_{1+\infty}$ bracket (`twistorPoisson_coeff_contraction`); non-flat vacuum pp-waves still separate Penrose (1965) from Hawking–Penrose (1970) via Generic Condition failure (`penrose1965_not_implied_by_HP1970_via_generic`).
   - **$\Lambda < 0$ (AdS / Witten string regime):** $\mathscr{I}^+$ is timelike; $I_{\alpha\beta}(\Lambda)$ remains rank-4 non-degenerate with center $\mathbb{C}$; vacuum satisfies both NCC and SEC (`deSitterRic_satisfiesSEC_iff`).
   Together with a compact radiation-fluid witness (`HP1970_not_implied_by_penrose1965`), this machine-checks the strict 3-witness logical independence of Penrose (1965) and Hawking–Penrose (1970) (`penrose1965_HP1970_strictly_independent`).

5. **Equivalence-Principle $t^3$ Sign-Locking & Factor-of-2 DP Self-Energy Reconciliation (`EquivalencePrinciplePhase.lean`, `DiosiPenroseSelfEnergy.lean`):**
   Formalizing Penrose's (2014) exact 1D free-fall/lab Schrödinger PDE equivalence (`lab_schrodinger_iff_free_fall`) via $\Phi(x,t) = -m g x t - \frac{1}{6} m g^2 t^3$ proves that flipping $g \mapsto -g$ flips only the linear term while locking the cubic term $-\frac{1}{6} m g^2 t^3$ strictly negative (`eqPrinciplePhase_neg_g`), and that any two-branch superposition with $g_1^2 \neq g_2^2$ incurs a non-removable cubic phase divergence (`deltaPhase_not_separable_stationary`). In parallel, `DiosiPenroseSelfEnergy.lean` reconciles Penrose's $\frac{1}{4\pi G}$ and Diósi's $\frac{1}{8\pi G}$ conventions by an exact factor of $2$ across Fourier, lattice, continuum, and uniform-sphere formulations, culminating in the exact Planck-scale identity (`tauDP_planck_eq_planckTime`).

6. **Gödel–Lindström *de re* Impossibility vs. Carlson S5 *de dicto* Quantifier Boundary (`PenroseSoundnessHierarchy.lean`, `SchurgerAccumulator.lean`, `FrauchigerRennerOR.lean`):**
   Formalizing Stage I diagonalization over `Nat.Partrec.Code` (`penrose_stage1_diagonal`), HBL/Löb/Gödel II, and the strict 4-tier soundness chain `Sound ⊊ ωConsistent ⊊ Σ₁Sound ⊊ Consistent` (`soundness_hierarchy_chain`) pinpoints the exact epistemic boundary: explicit-index (*de re*) mechanistic self-knowledge $\exists e_0,\, K(\mathrm{Sound}(e_0)) \wedge K(\mathrm{Equiv}(e_0))$ yields `False` (`penrose_lindstrom_no_de_re_index`), whereas Carlson's (2000) *de dicto* shift $K(\exists e,\, \mathrm{Sound}(e) \wedge \mathrm{Equiv}(e))$ is consistent in a full S5 Kripke model (`carlson_existential_escape_consistent`). `penrose_programme_unified_summary` pairs this directly with the Frauchiger–Renner (2018) Wigner's-friend contradiction (`frauchiger_renner_contradiction`) and its exact macroscopic DP-OR escape (`dp_or_macroscopic_escape`, $E_G t_{\mathrm{exp}} \ge \hbar$).

---

## Architecture & Module Map

| Module | Pillar | Lines | `theorem` | `lemma` | Total | Core Results |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `PenroseLean.lean` | Root | 36 | 0 | 0 | 0 | Unified root umbrella importing all 5 pillars + synthesis |
| `PenroseLean/ConformalTwistor.lean` | 1 & 5 | 19 | 0 | 0 | 0 | Pillars 1 & 5 umbrella |
| `PenroseLean/Conformal/NullConeRigidity.lean` | 1 | 391 | 7 | 7 | 14 | 9/10 null-cone rigidity, `Physlib` bridge, 4D Maxwell iff $n=4$ |
| `PenroseLean/Conformal/WeylAndCCC.lean` | 1 | 549 | 14 | 2 | 16 | Trace-free Weyl, Friedrich rescaling, $\mathrm{sgn}(\Lambda)$ $\mathscr{I}^+$ trichotomy, Tod crossover |
| `PenroseLean/Conformal/DiracZigZagScaling.lean` | 1 | 626 | 15 | 5 | 20 | $\Upsilon$-cancellation iff $w=-1$, zig-zag Dirac scaling, 3 de Sitter thresholds |
| `PenroseLean/Twistor/TwistorSpace.lean` | 5 | 389 | 16 | 3 | 19 | $\mathbb{T}=\mathbb{C}^2\times\mathbb{C}^2$, $SU(2,2)$ $(2,2)$ form, $\mathbb{P}\mathbb{N}$ real slice, Klein–Plücker quadric |
| `PenroseLean/Twistor/InfinityTwistorGoogly.lean` | 5 | 574 | 27 | 7 | 34 | $I_{\alpha\beta}(\Lambda)$, $\det=(\Lambda/6)^2$, Jacobi, center collapse, $\mathcal{O}(2)$ closure, $w_{1+\infty}$ limit |
| `PenroseLean/SingularitiesGodel.lean` | 2 & 4 | 16 | 0 | 0 | 0 | Pillars 2 & 4 umbrella |
| `PenroseLean/Singularities/RaychaudhuriAndQFC.lean` | 2 | 332 | 13 | 0 | 13 | Null/timelike Riccati blow-up, unified `FocusingLaw`, QFC counterexample, Wall floor |
| `PenroseLean/Singularities/Penrose1965VsHP1970.lean` | 2 | 469 | 15 | 8 | 23 | Penrose (1965) topological contradiction & 3-witness independence vs. HP (1970) |
| `PenroseLean/Singularities/BlackHoleArea.lean` | 2 | 365 | 7 | 10 | 17 | Christodoulou $M_{\mathrm{irr}}$, Penrose process & Hawking $1-1/\sqrt{2}$ bound, Kerr–Newman |
| `PenroseLean/Godel/PenroseSoundnessHierarchy.lean` | 4 | 479 | 15 | 4 | 19 | Stage I diagonalization, HBL/Löb/Gödel II, 4-tier hierarchy, Lindström vs. Carlson S5 |
| `PenroseLean/Godel/SchurgerAccumulator.lean` | 4 | 379 | 5 | 12 | 17 | Zero-drift leaky accumulator unconditional zero mean, back-averaging ramp witnesses |
| `PenroseLean/QuantumReality.lean` | 3 | 14 | 0 | 0 | 0 | Pillar 3 umbrella |
| `PenroseLean/QuantumReality/DiosiPenroseSelfEnergy.lean` | 3 | 445 | 26 | 0 | 26 | $E_G$ & $\tau_{\mathrm{DP}}$ (Fourier, lattice, continuum, sphere), factor-of-2 & Planck identity |
| `PenroseLean/QuantumReality/EquivalencePrinciplePhase.lean` | 3 | 365 | 15 | 0 | 15 | Exact 1D Schrödinger PDE equivalence, $t^3$ sign-locking, two-branch divergence |
| `PenroseLean/QuantumReality/MarkovianHeatingNoGo.lean` | 3 | 681 | 17 | 1 | 18 | Lindblad double commutator, Weyl kinetic heating, Kleinecke–Shirokov, 3-site ring |
| `PenroseLean/QuantumReality/TwoRealitiesAndEPR.lean` | 3 | 463 | 18 | 0 | 18 | No-ascertainment ($d\ge 2$), Einstein confirmation, EPR PLC consistency & no-signaling |
| `PenroseLean/QuantumReality/GHZHardyObstruction.lean` | 3 | 385 | 12 | 2 | 14 | GHZ mixedness & contextuality, Hardy conditions, Myrvold no-go vs. joint-flash escape |
| `PenroseLean/QuantumReality/FrauchigerRennerOR.lean` | 3 | 382 | 8 | 2 | 10 | Exact 4-agent FR table ($P(\text{ok},\text{ok})=1/12$), DP-OR escape & mesoscopic open regime |
| `PenroseLean/CrossPillarInsights.lean` | **All 5** | 511 | 11 | 2 | 13 | `lambda_triality_unification`, `twistor_intersection_determines_conformal_metric`, `ccc_collapse_thermodynamic_trilemma`, `penrose_programme_unified_summary` |
| **Total** | **All 5** | **7,870** | **241** | **65** | **306** | **0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 684 kernel-verified constants** |

---

## Building & Verifying Locally

### Prerequisites
- [`elan`](https://github.com/leanprover/elan) (which automatically installs the pinned toolchain `leanprover/lean4:v4.36.0` from [`lean-toolchain`](lean-toolchain)).

### Build Instructions
```bash
git clone https://github.com/kitdev-ai/penrose-lean.git
cd penrose-lean

# Fetch cached Mathlib oleans (recommended to avoid compiling Mathlib from scratch)
lake exe cache get

# Build the entire unified PenroseLean library (all 21 modules)
lake build PenroseLean
```

### Verification & Trust Audit
To reproduce the kernel-level axiom check on the four headline cross-pillar theorems (or across all 684 `PenroseLean.*` constants):

```bash
lake env lean --stdin <<'EOF'
import PenroseLean
#print axioms PenroseLean.CrossPillar.lambda_triality_unification
#print axioms PenroseLean.CrossPillar.twistor_intersection_determines_conformal_metric
#print axioms PenroseLean.CrossPillar.ccc_collapse_thermodynamic_trilemma
#print axioms PenroseLean.CrossPillar.penrose_programme_unified_summary
EOF
```

Expected output: every theorem depends strictly on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.

---

## Ecosystem Interoperability

- **[`leanprover-community/physlib`](https://github.com/leanprover-community/physlib):** Direct `lakefile.toml` dependency; `PenroseLean.Conformal.minkowskiForm_eq_physlib` provides an explicit verified equivalence (`fin4EquivSum : Fin 4 ≃ Fin 1 ⊕ Fin 3`) proving `PenroseLean.Conformal.minkowskiForm` coincides identically with `Physlib.Relativity.MinkowskiMatrix.minkowskiMatrix`.
- **`mathlib4`:** Built natively on `LinearMap.BilinForm`, `Matrix.PosSemidef`, `MvPolynomial.pderiv`, `MeasureTheory.intervalIntegral`, `Filter.Tendsto`, `Nat.Partrec.Code`, and `CompactSpace`/`ConnectedSpace`.
- **Modular Interfaces:** Abstract interfaces (`HBLSystem`, `EpistemicProvabilitySystem`, `FocusingLaw`, `SpacetimeHypothesesModel`) are designed for interoperability with `FormalizedFormalLogic/Foundation`, `drdedge/pseudo-riemannian-lean`, `iphysresearch/singularity-theorems-formalization`, and `lioristhmus/projective-twistor-einstein-germs-lean`.

---

## Citation

If you use `PenroseLean` or the companion paper in academic work, please cite:

```bibtex
@misc{penroselean2026,
  title        = {{PenroseLean}: A Machine-Checked Formalization and Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme in Lean 4},
  author       = {{PenroseLean Contributors}},
  year         = {2026},
  howpublished = {\url{https://github.com/kitdev-ai/penrose-lean}},
  note         = {Lean 4.36.0 library (21 modules, 7,870 lines, 306 authored theorems and lemmas, 684 kernel-verified constants, zero sorry, zero custom axioms)}
}
```

---

## Licensing

This repository is dual-licensed:
- **Code & Lean 4 Formalizations** (`PenroseLean/`, `PenroseLean.lean`, `lakefile.toml`, scripts): **Apache License 2.0** ([`LICENSE-APACHE`](LICENSE-APACHE)).
- **Paper, Figures & Technical Reports** (`paper/`, `PENROSE_LEAN_REPORT.md`): **Creative Commons Attribution 4.0 International (CC BY 4.0)** ([`LICENSE-CC-BY-4.0`](LICENSE-CC-BY-4.0)).
