# `PenroseLean`: Unified Formalization of Roger Penrose's Mathematical Physics Programme

`PenroseLean` is a unified, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.36.0`) library formalizing the core mathematical theorems, sharp physical obstructions, and cross-pillar unifications spanning all five pillars of Roger Penrose's mathematical physics programme:

1. **Pillar 1 — Conformal Spacetime Geometry & Conformal Cyclic Cosmology (CCC)**
2. **Pillar 2 — Spacetime Singularities, Raychaudhuri/QFC Focusing & Black Hole Horizon Area**
3. **Pillar 3 — Gravitational Objective Reduction (DP-OR), Heating No-Go & Quantum Reality**
4. **Pillar 4 — Gödel–Penrose Metamathematics, Soundness Hierarchy & Libet/Schurger Neurophysics**
5. **Pillar 5 — Flat Twistor Geometry, Klein Correspondence, Infinity Twistor & Palatial / $w_{1+\infty}$ Algebra**
6. **Cross-Pillar Synthesis (`PenroseLean.CrossPillarInsights`)** — Machine-checked unification theorems connecting all five pillars.

---

## 1. Verification Summary & Build Audit

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (backed by `Physlib` and `mathlib4`)
- **Build Command:** `lake build PenroseLean` — **0 errors** (7,289 jobs)
- **Total Files:** **21 Lean files** (17 substantive proof modules + 4 umbrella modules)
- **Total Lines:** **7,870 lines** of Lean 4
- **Authored Theorems & Lemmas:** **241 `theorem` + 65 `lemma` = 306** explicit declarations (**684** kernel-verified theorem constants in `PenroseLean.*` including compiler-generated equational lemmas)
- **Completeness & Trust Audit:**
  - `sorry` / `admit` occurrences in code: **0**
  - Custom `axiom` declarations in `PenroseLean.*`: **0**
  - Kernel-level `Lean.collectAxioms` audit across **all 684** `PenroseLean.*` theorem constants: **0 declarations** depend on `sorryAx` or any non-standard axiom; every theorem depends strictly on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

---

## 2. Complete Module Map & Theorem Counts

| Module | Pillar | Lines | `theorem` | `lemma` | Total | Highlights |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `PenroseLean.lean` | Root | 36 | 0 | 0 | 0 | Top-level unified umbrella importing all pillars + synthesis |
| `PenroseLean/ConformalTwistor.lean` | 1 & 5 | 19 | 0 | 0 | 0 | Pillars 1 & 5 umbrella |
| `PenroseLean/Conformal/NullConeRigidity.lean` | 1 | 391 | 7 | 7 | 14 | 9/10 null-cone metric rigidity, `Physlib` bridge, unimodular invariance, 4D Maxwell conformal rigidity iff $n=4$ |
| `PenroseLean/Conformal/WeylAndCCC.lean` | 1 | 549 | 14 | 2 | 16 | Trace-free Weyl ($n\ge 3$), weight-$0$/$+2$/$-1$ Friedrich rescaling ("two scalings of gravity"), dual-signature $\mathrm{sgn}(\Lambda)$ trichotomy of $\mathscr{I}^+$, Tod reciprocal crossover & $(\Lambda/3 \leftrightarrow c_r)$ duality |
| `PenroseLean/Conformal/DiracZigZagScaling.lean` | 1 | 626 | 15 | 5 | 20 | Exact $\Upsilon$-cancellation iff $w=-1$, zig-zag Dirac rescaling $\hat m=\Omega^{-1}m$, Big Bang vs. $\mathscr{I}^+$ asymmetry, 3 sharp de Sitter phase/mass decay thresholds |
| `PenroseLean/Twistor/TwistorSpace.lean` | 5 | 389 | 16 | 3 | 19 | $\mathbb{T}=\mathbb{C}^2\times\mathbb{C}^2$, $SU(2,2)$ form $\Sigma$ of signature $(2,2)$, $\mathbb{P}\mathbb{N}$ real-slice iff Hermitian, Klein null-separation & Plücker quadric pairing $=-4\det(x-y)$ |
| `PenroseLean/Twistor/InfinityTwistorGoogly.lean` | 5 | 574 | 27 | 7 | 34 | $I_{\alpha\beta}(\Lambda), I^{\alpha\beta}(\Lambda)$, $\det=(\Lambda/6)^2$, symplectic non-degeneracy iff $\Lambda\neq 0$, Jacobi identity, Poisson center collapse $\mathbb{C}[\pi]\to\mathbb{C}$, $\mathcal{O}(2)$ closure, $\Lambda\to 0$ contraction to $w_{1+\infty}$ |
| `PenroseLean/SingularitiesGodel.lean` | 2 & 4 | 16 | 0 | 0 | 0 | Pillars 2 & 4 umbrella |
| `PenroseLean/Singularities/RaychaudhuriAndQFC.lean` | 2 | 332 | 13 | 0 | 13 | Null ($c=\frac12$) & timelike ($c=\frac13$) Riccati finite-affine blow-up, unified `FocusingLaw`, QFC ($c=0$) counterexample $\Theta\equiv -1$, Wall entropy-floor focusing theorem |
| `PenroseLean/Singularities/Penrose1965VsHP1970.lean` | 2 | 469 | 15 | 8 | 23 | Penrose (1965) global topological contradiction, strict logical independence of Penrose (1965) vs. Hawking–Penrose (1970) via dS ($\Lambda>0$), pp-wave ($\Lambda=0$), and compact radiation fluid |
| `PenroseLean/Singularities/BlackHoleArea.lean` | 2 | 365 | 7 | 10 | 17 | Christodoulou (1970) irreducible mass identity, Penrose process & Hawking merger $1-1/\sqrt{2}\approx 29.29\%$ bound, Kerr–Newman Penrose inequality saturation iff Schwarzschild |
| `PenroseLean/Godel/PenroseSoundnessHierarchy.lean` | 4 | 479 | 15 | 4 | 19 | Penrose Stage I diagonalization (`Partrec.Code`), HBL/Löb/Gödel II, strict 4-tier soundness hierarchy (`Sound ⊊ ωConsistent ⊊ Σ₁Sound ⊊ Consistent`), Lindström impossibility vs. Carlson S5 escape |
| `PenroseLean/Godel/SchurgerAccumulator.lean` | 4 | 379 | 5 | 12 | 17 | Zero-drift leaky accumulator unconditional zero mean, general & multi-step back-averaging ramp bounds, concrete 3-step leaky and 5-step multi-path witnesses |
| `PenroseLean/QuantumReality.lean` | 3 | 14 | 0 | 0 | 0 | Pillar 3 umbrella |
| `PenroseLean/QuantumReality/DiosiPenroseSelfEnergy.lean` | 3 | 445 | 26 | 0 | 26 | $E_G$ & $\tau_{\mathrm{DP}}=\hbar/E_G$ in Fourier, lattice, continuum, and uniform-sphere forms; factor-of-2 Penrose/Diósi reconciliation; exact Planck-scale identity |
| `PenroseLean/QuantumReality/EquivalencePrinciplePhase.lean` | 3 | 365 | 15 | 0 | 15 | Exact 1D Schrödinger PDE equivalence via Penrose's cubic phase $\Phi=-mgxt-\frac16 mg^2 t^3$, sign-convention dual, non-removability of two-branch $t^3$ divergence |
| `PenroseLean/QuantumReality/MarkovianHeatingNoGo.lean` | 3 | 681 | 17 | 1 | 18 | Hermitian Lindblad double-commutator identity, canonical Weyl-algebra kinetic heating, Kleinecke–Shirokov finite-dim obstruction, PSD positivity, universal passive heating & 3-site ring witness |
| `PenroseLean/QuantumReality/TwoRealitiesAndEPR.lean` | 3 | 463 | 18 | 0 | 18 | No-single-copy ascertainment ($d\ge 2$), Einstein confirmation PVM, EPR singlet Born probabilities, past-light-cone retrocausal consistency (purity 1) & strict no-signaling |
| `PenroseLean/QuantumReality/GHZHardyObstruction.lean` | 3 | 385 | 12 | 2 | 14 | 3-party GHZ reduced-state mixedness ($\rho_B=\rho_C=\frac12 I_2$, purity $\frac12$) & algebraic contextuality; 2-party Hardy conditions & Myrvold relativistic single-wing no-go vs. joint-flash escape |
| `PenroseLean/QuantumReality/FrauchigerRennerOR.lean` | 3 | 382 | 8 | 2 | 10 | Exact 4-agent FR probability table ($P(\text{ok},\text{ok})=\frac{1}{12}$), `(Q) ∧ (S) ∧ (C) → False`, macroscopic DP-OR escape ($E_G t_{\text{exp}}\ge \hbar$), mesoscopic open regime, Two-Realities global consistency |
| `PenroseLean/CrossPillarInsights.lean` | **All 5** | 511 | 11 | 2 | 13 | Cross-pillar unification theorems (`lambda_triality_unification`, `twistor_intersection_determines_conformal_metric`, `ccc_collapse_thermodynamic_trilemma`, `penrose_programme_unified_summary`) |
| **TOTAL** | **All 5** | **7,870** | **241** | **65** | **306** | **0 `sorry`, 0 custom `axiom`, 684 kernel-verified constants** |

---

## 3. Cross-Pillar Synthesis Theorems (`PenroseLean/CrossPillarInsights.lean`)

All four headline cross-pillar theorems depend strictly on `[propext, Classical.choice, Quot.sound]`:

1. **`lambda_triality_unification` & `lambda_gt_zero_unique_ccc_palatial_regime` (Pillars 1 × 2 × 5):**
   Bridges the `(+,-,-,-)` (`NullConeRigidity`/`WeylAndCCC`) and `(-,+,+,+)` (`Penrose1965VsHP1970`) conventions (`minkowskiInner_eq_neg_minkowskiForm`, `deSitter_ricciScalar_mostlyPlus`, `deSitterRic_satisfiesSEC_iff : SatisfiesSEC (deSitterRic Λ) ↔ Λ ≤ 0`) and proves the simultaneous 3-way trichotomy governed by $\mathrm{sgn}(\Lambda)$:
   - **$\Lambda > 0$ (Penrose's unique CCC + Palatial Googly + 1965-not-1970 regime):** $\mathscr{I}^+$ is **spacelike**; $I_{\alpha\beta}(\Lambda)$ is **rank-4 invertible / non-degenerate symplectic** with Poisson center collapsed to constants $\mathbb{C}$; vacuum curvature satisfies **Penrose (1965) NCC** while **strictly violating Hawking–Penrose (1970) SEC** (giving an explicit `deSitterRiem Λ` model separating 1965 from 1970). Moreover, $\Lambda > 0$ is the **unique** real regime where $\mathscr{I}^+$ is spacelike AND $I_{\alpha\beta}(\Lambda)$ is non-degenerate.
   - **$\Lambda = 0$ (Asymptotically flat / pre-1998 Googly / $w_{1+\infty}$ regime):** $\mathscr{I}^+$ is **null**; $I_{\alpha\beta}(0)$ is **rank-2 degenerate** ($I_{\alpha\gamma}(0) I^{\gamma\beta}(0) = 0$) with non-constant $\pi_{A'}$ Poisson Casimirs (`X 2`); vacuum $\Lambda = 0$ satisfies both NCC and SEC, while non-flat vacuum pp-waves still separate Penrose (1965) from Hawking–Penrose (1970) via Generic Condition violation.
   - **$\Lambda < 0$ (Witten's AdS string regime):** $\mathscr{I}^+$ is **timelike** (obstructing spacelike CCC crossover); $I_{\alpha\beta}(\Lambda)$ remains **rank-4 non-degenerate symplectic** with collapsed Poisson center $\mathbb{C}$; vacuum curvature satisfies **both** NCC and SEC (since $R_{ab} v^a v^b = \Lambda \eta(v,v) \ge 0$ on causal vectors in `(-,+,+,+)`).

2. **`twistor_intersection_determines_conformal_metric` (Pillars 1 × 5):**
   Unifies Penrose's 9/10 null-cone conformal rigidity theorem with the twistor Klein correspondence and real-slice $\mathbb{P}\mathbb{N}$ theorem: for any symmetric bilinear form $g$ on $\mathbb{R}^4$ with $g(e_0, e_0) > 0$, the following four conditions are pairwise equivalent:
   - $g(v,v) = 0 \iff \exists Z \neq 0,\; \mathrm{IsNullTwistor}(Z) \wedge \mathrm{IsIncident}(0, Z) \wedge \mathrm{IsIncident}(x(v), Z)$ (real null-twistor-line intersection $L_0 \cap L_v \neq \emptyset$ in $\mathbb{P}\mathbb{N}$);
   - $g(v,v) = 0 \iff \varepsilon_{\alpha\beta\gamma\delta} X_{x(v)}^{\alpha\beta} X_0^{\gamma\delta} = 0$ (Plücker–Klein quadric incidence);
   - $g(v,v) = 0 \iff \det(\mathrm{vecToSpinorMatrix}\; v) = 0$;
   - $\exists! \lambda > 0,\; \forall u, v,\; g(u,v) = \lambda\,\eta(u,v)$.

3. **`ccc_collapse_thermodynamic_trilemma` (Pillars 1 × 3):**
   Unifies `MarkovianHeatingNoGo`, `TwoRealitiesAndEPR`, `GHZHardyObstruction`, and `DiracZigZagScaling` into three sharp constraints governing any consistent completion of CCC + Gravitational OR:
   - *(i) Markovian spatial collapse heats matter:* passive/thermal/ground states strictly heat ($d\langle H\rangle/dt > 0$) under Hermitian spatial Lindblad collapse (verified universally and on the 3-site cyclic kinetic lattice for all ground and finite-temperature Gibbs states), obstructing cold vacuum approach to $\mathscr{I}^+$.
   - *(ii) Single-ray past-light-cone ontology breaks down beyond EPR:* consistent on 2-party EPR singlets (purity $1$, Lorentz-order invariant), yet strictly impossible on both 3-party GHZ (maximally mixed conditional single-qubit states, purity $\frac12 < 1$) and 2-party Hardy states (Myrvold relativistic no-go), forcing an upgrade to a joint multi-flash / two-time ontology (`joint_flash_hardy_consistent`).
   - *(iii) Constant-mass Dirac fermions diverge at de Sitter $\mathscr{I}^+$:* both $m_{\text{conf}}(\eta) = m/(-H\eta) \to +\infty$ and accumulated conformal phase $(m/H)\log(\eta_0/\varepsilon) \to +\infty$; critical decay $c/|\log(-\eta)|$ still diverges in phase; $c/|\log(-\eta)|^{1+\delta}$ achieves finite phase while $m_{\text{conf}} \to +\infty$; strict vanishing $m_{\text{conf}}(\eta) \to 0$ holds iff $m(\eta)/(-\eta) \to 0$ (faster than $e^{-Ht}$).

4. **`penrose_programme_unified_summary` (Pillars 3 × 4):**
   Pairs Penrose's two flagship impossibility arguments with their exact formal escape clauses:
   - **Gödel–Penrose / Lindström (2001) anti-mechanism:** explicit-index (*de re*) mechanistic self-knowledge $\exists e_0,\; K(\mathrm{Sound}(e_0)) \wedge K(\mathrm{Equiv}(e_0))$ yields `False`, whereas Carlson's (2000) *de dicto* quantifier shift $K(\exists e,\; \mathrm{Sound}(e) \wedge \mathrm{Equiv}(e))$ is consistent in a full S5 Kripke model (satisfying T, K, and 4).
   - **Frauchiger–Renner (2018) Wigner's-friend paradox:** `(Q) ∧ (S) ∧ (C) → False`, and in the mesoscopic regime ($E_G t_{\text{exp}} < \hbar$) DP-OR does not fire; in the macroscopic regime ($E_G t_{\text{exp}} \ge \hbar$), DP-OR blocks `(Q)` with an explicit consistent model of `(S) ∧ (C)`, and Penrose's Two-Realities boundary globally precludes `Q_macro ∧ S_lab` across all scales.

---

## 4. Mathematical & Physical Insights and Literature Refinements Surfaced During Formalization

1. **Sharpening Penrose's 2025 CCC Dirac Scaling Claim (`arXiv:2503.24263`, `DiracZigZagScaling.lean`):**
   Formalizing the 2-spinor zig-zag Weyl–Dirac equations exposed an exact Big Bang vs. $\mathscr{I}^+$ asymmetry: while conformal weight $w=-1$ is uniquely forced by universal $\Upsilon$-cancellation (`upsilon_weight_characterization`), effective mass scales as $\hat m = \Omega^{-1} m$. At the Big Bang ($a \to 0^+$, $\Omega_{\text{BB}} = a^{-1}$), $m_{\text{conf}} = m a \to 0$; at de Sitter $\mathscr{I}^+$ ($\Omega = -H\eta \to 0^+$), constant $m > 0$ makes *both* $m_{\text{conf}}(\eta) \to +\infty$ and $\int m_{\text{conf}}\,d\eta \to +\infty$. Lean isolated **three distinct sharp decay thresholds**: $c/|\log(-\eta)|$ (phase still diverges), $c/|\log(-\eta)|^{1+\delta}$ (finite phase even though $m_{\text{conf}} \to +\infty$), and $o(-\eta) = o(e^{-Ht})$ (necessary and sufficient for $m_{\text{conf}} \to 0$).
2. **Exact Signature Audit for $\mathrm{sgn}(\Lambda)$ and $\mathscr{I}^+$ (`WeylAndCCC.lean`, `CrossPillarInsights.lean`):**
   Reconciling `(+,-,-,-)` (`Physlib`/Penrose–Rindler, $\hat R = -4\Lambda$, $|\nabla\Omega|^2 = +\Lambda/3$) with `(-,+,+,+)` (Wald/Hawking–Ellis, $\hat R = +4\Lambda$, $|\nabla\Omega|^2 = -\Lambda/3$) proved that in **both** conventions $\mathscr{I}^+$ is spacelike iff $\Lambda > 0$, null iff $\Lambda = 0$, and timelike iff $\Lambda < 0$.
3. **Algebraic Mechanism of the Googly Dichotomy (`InfinityTwistorGoogly.lean`):**
   Formalizing the polynomial twistor Poisson algebra proved that the $\Lambda \neq 0$ transition is not merely matrix invertibility ($\det I_{\alpha\beta}(\Lambda) = (\Lambda/6)^2$), but a sharp structural phase transition in the Poisson center: at $\Lambda = 0$ all polynomials in $\pi_{A'}$ are Casimirs, while for any $\Lambda \neq 0$ the center collapses completely to $\mathbb{C}$ while preserving exact $\mathcal{O}(2)$ graviton Lie subalgebra closure and an affine-linear $\Lambda \to 0$ contraction onto the flat $w_{1+\infty}$ fiberwise bracket.
4. **Machine-Checked Confirmation of Penrose's `[24:11]` Independence Claim & Second Gap (`Penrose1965VsHP1970.lean`):**
   Penrose (1965) and Hawking–Penrose (1970) are strictly logically independent — not only because $\Lambda > 0$ de Sitter satisfies NCC while violating SEC, but also *even at $\Lambda = 0$* via a non-flat vacuum Petrov type N pp-wave (`Ric = 0`, `Riem ≠ 0`) that satisfies both NCC and SEC while strictly violating the Generic Condition along its null wave vector.
5. **Why Pure QFC Monotonicity Cannot Force Focusing Blow-Up (`RaychaudhuriAndQFC.lean`):**
   Embedding classical null ($c=\frac12$), classical timelike ($c=\frac13$), and QFC ($c=0$) inside a unified `FocusingLaw` exposed an explicit smooth counterexample ($\Theta(\lambda) \equiv -1$) showing $\Theta' \le 0$ + $\Theta_0 < 0$ never forces finite-affine blow-up without an entropy floor ($S_{\text{gen}} \ge S_{\min}$), formalized as the Wall Entropy-Floor Focusing Theorem.
6. **Exposing the *Shadows of the Mind* §3.2 Soundness Conflation (`PenroseSoundnessHierarchy.lean`):**
   Explicit countermodel theories prove that every step in `Sound ⊊ ωConsistent ⊊ Σ₁Sound ⊊ Consistent` is strictly irreversible, separating $\Sigma_1$-soundness from $\omega$-consistency and isolating Lindström's *de re* impossibility from Carlson's *de dicto* S5 escape.
7. **Kleinecke–Shirokov Finite-Dimensional Obstruction in Collapse Heating (`MarkovianHeatingNoGo.lean`):**
   Formalizing canonical spatial-collapse heating (`-(1/2)[L,[L,H]] = (\hbar^2/(2m)) G^2`) surfaced an exact finite-dimensional obstruction (`finite_dim_canonical_obstruction`): no nonzero Hermitian matrix $G$ in $M_n(\mathbb{C})$ can satisfy $[P,L] = -i\hbar G$ with $[G,L]=0$ because $\mathrm{Tr}(G^2) = 0$. The canonical theorem is therefore witnessed on the infinite-dimensional Weyl algebra `Module.End ℂ (Polynomial ℂ)`, while finite-dimensional systems obey the exact pairwise spectral heating law $d\langle H\rangle/dt = (\gamma/2)\sum_{i,j}(E_j - E_i)(p_i - p_j)|L_{ij}|^2 \ge 0$ (strictly positive on the 3-site cyclic kinetic lattice).
8. **Sign-Invariant Cubic Phase & Factor-of-2 Reconciliation (`EquivalencePrinciplePhase.lean`, `DiosiPenroseSelfEnergy.lean`):**
   Formalizing Penrose (2014) revealed that flipping the acceleration convention $g \mapsto -g$ flips the linear term $\mp m g x t$ while keeping the cubic term $-\frac{1}{6} m g^2 t^3$ identically negative (sourced by $+(\partial_x\Phi)^2/(2m)$). Similarly, `DiosiPenroseSelfEnergy` reconciles Penrose's `1/(4πG)` and Diósi's `1/(8πG)` conventions by an exact factor of $2$ across Fourier, lattice, continuum, and uniform-sphere formulations.
9. **Sharp Ontology Boundary for Retrocausal Quantum Reality (`TwoRealitiesAndEPR.lean`, `GHZHardyObstruction.lean`):**
   Penrose's past-light-cone single-ray ontology works cleanly for 2-party EPR singlets, but fails already for 2-party non-maximally entangled Hardy states (Myrvold relativistic no-go) as well as 3-party GHZ states — forcing a joint multi-flash / two-time ontology.

---

## 5. Ecosystem Interoperability Notes

`PenroseLean` is designed to interoperate cleanly with the broader Lean 4 mathematical-physics ecosystem:

- **`leanprover-community/physlib`:** `PenroseLean` directly depends on `Physlib` in `lakefile.toml`, and `NullConeRigidity.minkowskiForm_eq_physlib` provides an explicit verified isomorphism (`fin4EquivSum : Fin 4 ≃ Fin 1 ⊕ Fin 3`) proving `PenroseLean.Conformal.minkowskiForm` agrees identically with `Physlib.Relativity.MinkowskiMatrix.minkowskiMatrix` in $3+1$ dimensions.
- **`mathlib4`:** Built natively on `mathlib4` (Lean `v4.36.0`) using `LinearMap.BilinForm`, `Matrix.PosSemidef` / spectral theorem, `MvPolynomial.pderiv`, `MeasureTheory.intervalIntegral`, `Filter.Tendsto`, `Nat.Partrec.Code`, and `CompactSpace`/`ConnectedSpace`.
- **`FormalizedFormalLogic/Foundation`:** `PenroseSoundnessHierarchy` uses abstract `HBLSystem` and `EpistemicProvabilitySystem` interfaces (`D1`, `D2`, `D3`, diagonal lemma, S5 Kripke semantics) so any concrete Peano arithmetic / Gödel-Rosser encoding from `FormalizedFormalLogic/Foundation` can instantiate `HBLSystem` directly to inherit `loeb`, `godel_second_incompleteness`, and `penrose_lindstrom_explicit_index_impossibility`.
- **`drdedge/pseudo-riemannian-lean`:** Our algebraic curvature/Weyl (`WeylAndCCC`), null-cone rigidity (`NullConeRigidity`), and algebraic Riemann/Ricci/NCC/SEC/Generic interfaces (`Penrose1965VsHP1970`) are formulated pointwise over `Fin n → ℝ` and `Matrix (Fin n) (Fin n) ℝ`, allowing direct pointwise instantiation from smooth pseudo-Riemannian tangent-space metrics and Levi-Civita curvature tensors.
- **`iphysresearch/singularity-theorems-formalization`:** `RaychaudhuriAndQFC` and `Penrose1965VsHP1970` factor the analytical Riccati blow-up (`null_raychaudhuri_blowup`), topological horismos contradiction (`penrose1965_topological_contradiction`), and causal energy/generic witnesses (`deSitterRiem`, `ppWaveRiem`, `radFluidRiem`) into clean, reusable theorems compatible with differential-geometric Lorentzian causality libraries.
- **`lioristhmus/projective-twistor-einstein-germs-lean`:** `TwistorSpace` and `InfinityTwistorGoogly` formalize the flat `SU(2,2)` / Klein-quadric / $\Lambda$-deformed infinity-twistor Poisson algebra (`twistorPoisson`, `O(2)` closure, `Λ → 0` contraction to $w_{1+\infty}$), providing the exact global algebraic counterpart to local projective twistor / Einstein-germ deformations.
