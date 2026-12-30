#set document(
  title: "PenroseLean: A Machine-Checked Formalization and Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme in Lean 4",
  author: "Mohit (kitdev-ai)",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.66in, y: 0.65in),
  columns: 2,
  numbering: "1",
  footer: context [
    #set text(size: 8pt, fill: rgb("#64748B"))
    #grid(
      columns: (1fr, auto),
      align: (left, right),
      [_PenroseLean_ — Machine-Checked Formalization in Lean 4.36.0 (`kitdev-ai/penrose-lean`, `v0.1.0`)],
      [Page #counter(page).display("1 of 1", both: true)],
    )
  ],
)

#set columns(gutter: 0.24in)
#set text(font: ("Liberation Serif", "DejaVu Serif", "Linux Libertine"), size: 9.15pt, fill: rgb("#0F172A"))
#set par(justify: true, leading: 0.55em, spacing: 0.72em)

#let navy = rgb("#1B365D")
#let tealc = rgb("#1E7B85")
#let crimson = rgb("#B83A2D")
#let slate = rgb("#475569")
#let lightnavy = rgb("#EEF2F8")
#let lightteal = rgb("#EAF6F7")

#show heading.where(level: 1): it => {
  v(0.65em, weak: true)
  block(below: 0.42em, {
    set text(size: 10.6pt, weight: "bold", fill: navy)
    counter(heading).display("1.")
    h(0.4em)
    it.body
    v(-0.25em)
    line(length: 100%, stroke: 0.6pt + rgb("#CBD5E1"))
  })
}

#show heading.where(level: 2): it => {
  v(0.52em, weak: true)
  block(below: 0.28em, {
    set text(size: 9.5pt, weight: "bold", fill: tealc)
    counter(heading).display("1.1")
    h(0.35em)
    it.body
  })
}

#set heading(numbering: "1.1")

#show raw.where(block: false): it => text(
  font: ("DejaVu Sans Mono", "Liberation Mono"),
  size: 7.5pt,
  fill: rgb("#1E293B"),
  it.text.replace("_", "_\u{200B}").replace(".", ".\u{200B}"),
)

#let thmbox(kind, title, body) = block(
  width: 100%,
  fill: lightnavy,
  stroke: (left: 2.2pt + navy, rest: 0.5pt + rgb("#CBD5E1")),
  inset: (x: 7pt, y: 5.5pt),
  radius: 2pt,
  breakable: false,
  above: 0.6em,
  below: 0.6em,
)[
  #block(below: 0.3em)[
    #set par(justify: false, leading: 0.48em)
    #align(left)[
      #text(weight: "bold", fill: navy)[#kind]
      #if title != none [ #text(weight: "bold", fill: rgb("#0F172A"))[(#title).] ] else [.]
    ]
  ]
  #body
]

#let scri = $cal(I)$

// ================== FULL-WIDTH HEADER & ABSTRACT ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  block(width: 100%, below: 0.75em)[
    #align(center)[
      #text(size: 14.2pt, weight: "bold", fill: navy)[
        PenroseLean: A Machine-Checked Formalization and Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme in Lean 4
      ]
      #v(0.32em)
      #text(size: 9.5pt, weight: "semibold", fill: rgb("#1E293B"))[Mohit (kitdev-ai)]
      #h(0.8em)#text(size: 8.8pt, fill: slate)[•]#h(0.8em)
      #text(size: 8.6pt, fill: tealc)[`https://github.com/kitdev-ai/penrose-lean`]
      #h(0.8em)#text(size: 8.8pt, fill: slate)[•]#h(0.8em)
      #text(size: 8.6pt, fill: slate)[Release `v0.1.0` • December 2026]
    ]
    #v(0.42em)
    #block(
      width: 100%,
      fill: rgb("#F8FAFC"),
      stroke: 0.7pt + rgb("#CBD5E1"),
      inset: (x: 10pt, y: 7.5pt),
      radius: 3pt,
    )[
      #set text(size: 8.5pt)
      #set par(leading: 0.51em)
      #text(weight: "bold", fill: navy)[Abstract.]
      We present `PenroseLean`, a unified Lean 4 (`v4.36.0`) library built on `mathlib4` with a verified `Physlib` Minkowski-form bridge formalizing core mathematical theorems, sharp algebraic obstructions, and cross-pillar connections across all five pillars of Roger Penrose's mathematical physics programme: (1) conformal spacetime geometry and Conformal Cyclic Cosmology (CCC), (2) spacetime singularities, Raychaudhuri/Quantum Focusing, and black hole horizon area, (3) Diósi–Penrose gravitational objective reduction (DP-OR), collapse heating, and the Two-Realities ontology, (4) Gödel–Penrose metamathematics and Schurger's leaky accumulator, and (5) flat twistor space, the Klein correspondence, and the $Lambda$-deformed infinity-twistor polynomial Poisson algebra. The library comprises #strong[21 Lean files], #strong[7,870 lines of code], and #strong[306 authored theorems and lemmas] (#strong[684] kernel-verified theorem constants in `PenroseLean.*`) with #strong[0 `sorry`], #strong[0 custom axioms], and #strong[0 `native_decide`]. An executable audit script (`scripts/audit_axioms.lean`) invoking `Lean.collectAxioms` confirms every constant depends strictly on `[propext, Classical.choice, Quot.sound]`. Formalization surfaces six crisp mathematical-physics refinements: a three-tier conformal-mass and 1D WKB phase-decay audit of Meissner–Penrose (`arXiv:2503.24263`), a finite-dimensional trace obstruction (Wielandt–Wintner / finite-dimensional Kleinecke–Shirokov case) separating Weyl-algebra canonical kinetic heating from finite-dimensional passive heating, an exact causal boundary separating 2-party EPR past-light-cone consistency from 3-party GHZ and 2-party Hardy/Myrvold breakdown, exact equivalence-principle sign-dual phase verification and factor-of-2 self-energy reconciliation, the _de re_ vs. _de dicto_ epistemic quantifier boundary, and a machine-checked $Lambda$-Triality Unification Theorem proving that $Lambda > 0$ is the unique real regime combining spacelike $scri^+$ (CCC) with a rank-4 symplectic infinity twistor while separating Penrose (1965) from Hawking–Penrose (1970) at the curvature-condition level. We explicitly document all modeling boundaries between algebraic/pointwise formalizations and full Lorentzian manifold or first-order proof-theoretic treatments.
    ]
  ],
)

// ================== SECTION 1 ==================
= Introduction and Verification Architecture

Formal verification in mathematical physics has matured rapidly through `mathlib4` and `Physlib` @ToobySmith2024HepLean. Yet most formalizations target isolated results within a single subdiscipline. Roger Penrose's six-decade mathematical physics programme provides a uniquely demanding cross-disciplinary testbed: its five pillars—conformal geometry and Conformal Cyclic Cosmology (CCC) @Penrose2010 @MeissnerPenrose2025, singularity theorems and black hole mechanics @Penrose1965 @HawkingPenrose1970 @Hawking1971, gravitational objective reduction (DP-OR) and quantum reality @Penrose1996 @Penrose2014 @Penrose2022Gao @Penrose2026JPCS, Gödelian metamathematics @Penrose1989 @Penrose1994, and twistor theory @Penrose1967 @Penrose1976 @PenroseRindler1986 @Penrose2015Palatial—interlock across Lorentzian signature conventions, spinor algebra, differential inequalities, quantum channels, and epistemic logic.

In `PenroseLean`, we formalize core theorems and obstructions of all five pillars inside a single compiling Lean 4.36.0 codebase and construct a synthesis module (`PenroseLean.CrossPillarInsights`) containing two genuine cross-pillar algebraic/signature bridges (Theorems 1–2) and two structured cross-pillar summary conjunctions (Theorems 4–5). Insisting on zero-`sorry`, zero-custom-axiom proofs forced subtle regularity, dimensionality, signature, and quantifier assumptions into the open, surfacing six concrete mathematical-physics refinements:

1. *Three-tier de Sitter Dirac conformal-mass / WKB phase audit (§3):* Universal $Upsilon$-cancellation uniquely forces conformal weight $w = -1$ and $hat(m) = Omega^(-1) m$, exposing an exact Big Bang vs. $scri^+$ asymmetry that quantifies three decay thresholds for Meissner–Penrose @MeissnerPenrose2025 (critical $c\/|ln(-eta)|$, intermediate finite-phase / diverging-mass $c\/|ln(-eta)|^(1+delta)$, and strict vanishing iff $m(eta) = o(e^(-H t))$).
2. *Past-light-cone Two-Realities boundary (§4.3):* Penrose's single-ray past-light-cone ontology is consistent and no-signaling on 2-party EPR singlets, but breaks down strictly on 3-party GHZ states (purity $1\/2 < 1$) and 2-party Hardy states (Myrvold's relativistic no-go @Myrvold2002), pointing toward a joint multi-flash / two-time ontology @Tumulka2006.
3. *Finite-dimensional trace obstruction vs. Weyl heating separation (§4.2):* Formalizing Hermitian Lindblad kinetic heating uncovers a finite-dimensional trace / Wielandt–Wintner obstruction ($"Tr"(G^2) = 0$, the finite-dimensional special case of Kleinecke–Shirokov), forcing the canonical commutator witness onto the infinite-dimensional Weyl algebra `Module.End ℂ (Polynomial ℂ)` while finite-dimensional systems obey an exact pairwise spectral heating law strictly positive on a 3-site cyclic kinetic ring.
4. *$Lambda$-Triality Unification (§2):* Reconciling $(+,-,-,-)$ and $(-,+,+,+)$ signatures proves that $"sgn"(Lambda)$ simultaneously governs the causal character of $scri^+$, the rank and polynomial Poisson center collapse of $I_(alpha beta)(Lambda)$, and the algebraic curvature-condition separation of Penrose (1965) from Hawking–Penrose (1970).
5. *Equivalence-principle sign-dual phase & factor-of-2 reconciliation (§4.1):* Verifying Penrose's (2014) exact 1D Schrödinger gauge transformation and its $g |-> -g$ sign dual confirms that reversing $g$ flips $-m g x t$ while keeping $-1\/6 m g^2 t^3$ negative; separately, Penrose's $1\/(4 pi G)$ and Diósi's $1\/(8 pi G)$ self-energy conventions differ by an exact factor of $2$ across four representations.
6. *Epistemic quantifier boundary & Frauchiger–Renner scale split (§5):* Separating the 4-tier soundness predicate chain isolates Lindström's _de re_ impossibility @Lindstrom2001 from a 2-world S5 _de dicto_ quantifier-shift illustration motivated by Carlson @Carlson2000, paired alongside Frauchiger–Renner @FrauchigerRenner2018 and its macroscopic DP-OR escape.

Table 1 summarizes the verified module map of `PenroseLean` (21 files, 7,870 lines, 241 `theorem` + 65 `lemma` = 306 authored declarations, 684 kernel-verified theorem constants).

// ================== TABLE 1 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    caption: [Complete verified module map of `PenroseLean` (`v0.1.0`, Lean 4.36.0 + `mathlib4` + `Physlib` bridge): 21 files, 7,870 LOC, 306 authored declarations, 684 kernel theorem constants, 0 `sorry`, 0 custom axioms, 0 `native_decide`.],
    kind: table,
    {
      set text(size: 7.3pt)
      set par(leading: 0.44em, justify: false)
      table(
        columns: (auto, auto, auto, auto, auto, 1fr),
        inset: (x: 4.3pt, y: 3.0pt),
        stroke: (x, y) => if y == 0 { (top: 1.1pt + navy, bottom: 0.8pt + navy) } else if y == 18 { (bottom: 0.8pt + navy) } else if y == 19 { (bottom: 1.1pt + navy) } else { (bottom: 0.25pt + rgb("#E2E8F0")) },
        fill: (_, y) => if y == 0 { lightnavy } else if y == 19 { lightteal } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
        align: (left, center, right, right, right, left),
        [*Module*], [*Pillar*], [*LOC*], [*Thm*], [*Lem*], [*Key Machine-Checked Results*],
        [`PenroseLean.lean` (+3 umbrellas)], [Root], [85], [0], [0], [Unified root and pillar re-export umbrellas],
        [`Conformal/NullConeRigidity.lean`], [1], [391], [7], [7], [9/10 null-cone rigidity, `Physlib` Minkowski bridge, 4D Maxwell iff $n = 4$],
        [`Conformal/WeylAndCCC.lean`], [1], [549], [14], [2], [Trace-free Weyl, Friedrich scaling, $"sgn"(Lambda)$ $scri^+$, Tod crossover],
        [`Conformal/DiracZigZagScaling.lean`], [1], [626], [15], [5], [$Upsilon$-cancellation iff $w=-1$, zig-zag scaling, 3 dS WKB phase thresholds],
        [`Twistor/TwistorSpace.lean`], [5], [389], [16], [3], [$bb(T)=bb(C)^2 times bb(C)^2$, $S U(2,2)$ $(2,2)$ form, $bb(P N)$, Klein quadric],
        [`Twistor/InfinityTwistorGoogly.lean`], [5], [574], [27], [7], [$I_(alpha beta)(Lambda)$, $det=(Lambda\/6)^2$, Jacobi, center collapse, 10-dim poly $cal(O)(2)$],
        [`Singularities/RaychaudhuriAndQFC.lean`], [2], [332], [13], [0], [Null/timelike Riccati blow-up, `FocusingLaw`, QFC $Theta equiv -1$ witness, Wall floor],
        [`Singularities/Penrose1965VsHP1970.lean`], [2], [469], [15], [8], [Penrose (1965) topological contradiction; algebraic curvature & bundle independence],
        [`Singularities/BlackHoleArea.lean`], [2], [365], [7], [10], [Christodoulou $M_"irr"$, Penrose process, Hawking $1-1\/sqrt(2)$ bound, Kerr–Newman],
        [`Godel/PenroseSoundnessHierarchy.lean`], [4], [479], [15], [4], [Stage I diagonalization, HBL/Löb/GII, 4-tier predicate chain, Lindström vs. S5],
        [`Godel/SchurgerAccumulator.lean`], [4], [379], [5], [12], [Zero-drift leaky accumulator zero mean, multi-step ramp bounds & witnesses],
        [`QuantumReality/DiosiPenroseSelfEnergy.lean`], [3], [445], [26], [0], [$E_G$ & $tau_"DP"$ (Fourier, lattice, continuum, sphere), factor-of-2 & Planck identity],
        [`QuantumReality/EquivalencePrinciplePhase.lean`], [3], [365], [15], [0], [1D Schrödinger PDE equivalence ($X=x+1\/2 g t^2$), sign dual, 2-branch divergence],
        [`QuantumReality/MarkovianHeatingNoGo.lean`], [3], [681], [17], [1], [Double commutator, Weyl kinetic heating, finite-dim trace obstruction, 3-site ring],
        [`QuantumReality/TwoRealitiesAndEPR.lean`], [3], [463], [18], [0], [No-ascertainment ($d >= 2$), Einstein confirmation, EPR PLC & no-signaling],
        [`QuantumReality/GHZHardyObstruction.lean`], [3], [385], [12], [2], [GHZ mixedness/contextuality, Hardy/Myrvold no-go & algebraic Hardy positivity],
        [`QuantumReality/FrauchigerRennerOR.lean`], [3], [382], [8], [2], [4-agent FR table ($P("ok","ok")=1\/12$), macroscopic DP-OR escape & open regime],
        [`CrossPillarInsights.lean`], [All 5], [511], [11], [2], [2 algebraic/signature bridges + 2 structured summary conjunctions],
        [*Total (21 Lean files)*], [*All 5*], [*7,870*], [*241*], [*65*], [*306 authored decls / 684 kernel constants; 0 `sorry`, 0 custom axioms*],
      )
    },
  ),
)

// ================== SECTION 2 ==================
= $Lambda$-Triality Unification: CCC, Twistors, and Singularities

== Null-Cone Rigidity and the Twistor Klein Bridge

In `NullConeRigidity.lean`, we construct an explicit verified equivalence (`fin4EquivSum : Fin 4 ≃ Fin 1 ⊕ Fin 3`) proving `minkowskiForm_eq_physlib`: our $(+,-,-,-)$ bilinear form `minkowskiForm` agrees identically with `Physlib.Relativity.MinkowskiMatrix.minkowskiMatrix`. We then prove Penrose's "9 of 10 metric components" theorem (`nullCone_determines_metric_up_to_conformal_factor`): any symmetric bilinear form $g$ on $bb(R)^4$ with the same null cone as $eta$ and $g(e_0, e_0) > 0$ equals $lambda eta$ for a unique $lambda > 0$. We also prove exact 4D conformal scaling rigidity of the vacuum Maxwell Lagrangian density $sqrt(|det g|) g^(a c) g^(b d) F_(a b) F_(c d)$, which is conformally invariant if and only if $n = 4$ (`maxwell_conformal_invariance_iff_dim_four`).

In `TwistorSpace.lean`, we formalize flat twistor space $bb(T) = bb(C)^2 times bb(C)^2$ @PenroseRindler1986 with its $S U(2,2)$-invariant Hermitian form $Sigma$ of exact signature $(2,2)$ (`twistorForm_signature_two_two`), the real-slice characterization ($L_x subset bb(P N)$ iff $x^(A A')$ is Hermitian, `real_slice_iff_null_line`), and the Plücker–Klein quadric pairing $epsilon_(alpha beta gamma delta) X_x^(alpha beta) X_y^(gamma delta) = -4 det(x - y)$ (`klein_quadric_linePlucker_eq_det`). Composing Pillar 1's null-cone rigidity with Pillar 5's Klein correspondence yields our first genuine cross-pillar bridge:

#thmbox("Theorem 1", "Twistor–Conformal Rigidity — twistor_intersection_determines_conformal_metric")[
  Let $g$ be a symmetric bilinear form on $bb(R)^4$ with $g(e_0, e_0) > 0$. Then the following four characterizations are pairwise equivalent:
  (1) $g(v,v) = 0 <=> exists Z != 0, "IsNullTwistor"(Z) and "IsIncident"(0, Z) and "IsIncident"(x(v), Z)$ (real null-twistor line intersection $L_0 inter L_v != emptyset$ in $bb(P N)$);
  (2) $g(v,v) = 0 <=> epsilon_(alpha beta gamma delta) X_(x(v))^(alpha beta) X_0^(gamma delta) = 0$ (Plücker–Klein quadric incidence);
  (3) $g(v,v) = 0 <=> det("vecToSpinorMatrix" v) = 0$;
  (4) $exists! lambda > 0, forall u, v, g(u, v) = lambda eta(u, v)$.
]

== Weyl Scaling, Infinity Twistor, and Curvature Independence

In `WeylAndCCC.lean`, we formalize the trace-free algebraic Weyl decomposition in $n >= 3$ dimensions (`weyl_trace_free`), Friedrich's "two scalings of gravity" @Friedrich1986—weight $0$ for $C^a_(b c d)$ (`weyl_conformal_weight_zero`), weight $+2$ for $C_(a b c d)$, and weight $-1$ for the Friedrich rescaled Weyl tensor $d^a_(b c d) = Omega^(-1) C^a_(b c d)$ (`friedrichRescaledWeyl_weight_neg_one`)—and Tod's reciprocal CCC crossover $hat(Omega) caron(Omega) = -1$ @Tod2015 (`tod_reciprocal_metric_matching`, `flrw_radiation_lambda_crossover_duality`). Auditing both Lorentzian signatures—$(+,-,-,-)$ with $hat(R) = -4 Lambda$, $|nabla Omega|^2 = +Lambda\/3$ and $(-,+,+,+)$ with $hat(R) = +4 Lambda$, $|nabla Omega|^2 = -Lambda\/3$—proves in `scri_causal_trichotomy` that under the $Omega = 0$ conformal boundary identity, in *both* conventions $scri^+$ is spacelike iff $Lambda > 0$, null iff $Lambda = 0$, and timelike iff $Lambda < 0$.

In `InfinityTwistorGoogly.lean`, we construct the $Lambda$-deformed infinity twistor $I_(alpha beta)(Lambda)$ and dual $I^(alpha beta)(Lambda)$, proving the exact contractions
$ I_(alpha gamma) I^(gamma beta) = +(Lambda / 6) delta_alpha^beta, quad I_(alpha gamma) I^(beta gamma) = -(Lambda / 6) delta_alpha^beta $
(`I_down_mul_I_up`, `I_down_mul_I_up_transpose`, reflecting skew-symmetry $I^(beta gamma) = -I^(gamma beta)$), $det I_(alpha beta)(Lambda) = (Lambda\/6)^2$ (`det_I_down`), and the polynomial Poisson bracket ${f, g}_Lambda = I^(alpha beta)(Lambda) partial_alpha f partial_beta g$ on $bb(C)[Z^0, Z^1, Z^2, Z^3]$ satisfying skew-symmetry, Leibniz, and the Jacobi identity (`twistorPoisson_jacobi`). Formalization isolates the polynomial algebraic mechanism of the Googly dichotomy @Penrose2015Palatial: at $Lambda = 0$, every polynomial in $pi_(A')$ is a Casimir (`pi_is_nontrivial_casimir_at_zero`, witnessed by `X 2`), whereas for every $Lambda != 0$, the Poisson center collapses completely to $bb(C)$ (`isPoissonCasimir_ne_zero_iff`) while preserving exact closure of the 10-dimensional quadratic homogeneous subalgebra $cal(O)(2) subset bb(C)[Z^0, Z^1, Z^2, Z^3]$ (`twistorPoisson_O2_closed`) and an affine-linear $Lambda -> 0$ contraction onto the flat fiberwise bracket (`twistorPoisson_coeff_contraction`, cf. @AdamoMasonSharma2022). We note explicitly that this formalizes the finite-dimensional polynomial Poisson subalgebra ($tilde.equiv frak("sp")(4, bb(C))$ on quadratic polynomials for $Lambda != 0$), rather than infinite-dimensional meromorphic $w_(1+infinity)$ loop algebras or Čech cohomology $H^1(bb(P T)^+, cal(O)(2))$.

In Pillar 2, `RaychaudhuriAndQFC.lean` proves null ($c = 1\/2$) and timelike ($c = 1\/3$) Riccati finite-affine blow-up (`null_raychaudhuri_blowup`, `timelike_raychaudhuri_blowup`) inside a unified `FocusingLaw` interface that also embeds the Quantum Focusing Conjecture ($c = 0$, @Bousso2016QFC). Inside this interface, the elementary constant witness $Theta(lambda) equiv -1$ (`qfc_pure_monotonicity_no_blowup`) illustrates why pure $c = 0$ monotonicity $Theta' <= 0$ with $Theta_0 < 0$ does not force finite-affine blow-up without an entropy floor $S_"gen" >= S_"min"$ (`qfc_entropy_floor_affine_bound`, following Wall @Wall2013). `BlackHoleArea.lean` formalizes Christodoulou's irreducible mass identity @Christodoulou1970, Penrose-process extraction @PenroseFloyd1971, Hawking's $1 - 1\/sqrt(2) approx 29.29\%$ equal-mass merger radiation bound @Hawking1971 @LVK2025Area (`hawking_merger_equal_mass_bound`), and Kerr–Newman Penrose-inequality saturation iff Schwarzschild.

In `Penrose1965VsHP1970.lean`, we formalize both the global topological contradiction step of Penrose (1965) @Penrose1965 (`penrose1965_topological_contradiction`, given an abstract compact achronal boundary projection) and **algebraic curvature-condition & abstract hypothesis-bundle independence** between Penrose (1965) and Hawking–Penrose (1970) @HawkingPenrose1970 (`penrose1965_HP1970_strictly_independent`):
(i) `deSitterRiem Λ` ($Lambda > 0$) satisfies pointwise NCC while strictly violating SEC (`deSitterRic_satisfiesSEC_iff`: SEC $<=> Lambda <= 0$);
(ii) even at $Lambda = 0$, an explicit non-flat vacuum Petrov type N pp-wave curvature tensor (`ppWaveRiem`, $"Ric" = 0$, $"Riem" != 0$) satisfies *both* pointwise NCC and SEC while strictly violating the pointwise 1970 Generic Condition (`ppWave_violatesGeneric`, `penrose1965_not_implied_by_HP1970_via_generic`);
(iii) a compact radiation-fluid curvature witness satisfies SEC and Generic while failing Penrose (1965)'s non-compact Cauchy slice hypothesis (`HP1970_not_implied_by_penrose1965`).
Crucially, `SpacetimeHypothesesModel` treats the pointwise curvature tensor `Riem` and the global causality flags as independent fields: in full Lorentzian geometry, exact global vacuum pp-waves admit neither Cauchy hypersurfaces nor closed trapped surfaces @Penrose1965RMP, so this result is strictly an algebraic curvature-condition and abstract hypothesis-bundle independence proof rather than a global pp-wave trapped-surface spacetime construction.

// ================== FIGURE 1 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    image("figures/fig1_lambda_triality.svg", width: 100%),
    caption: [The $Lambda$-Triality Unification Theorem (`lambda_triality_unification` and `lambda_gt_zero_unique_ccc_palatial_regime`), bridging conformal infinity $scri^+$ (Pillar 1), the infinity twistor $I_(alpha beta)(Lambda)$ and its polynomial Poisson center (Pillar 5), and pointwise Penrose (1965) vs. Hawking–Penrose (1970) curvature witnesses (Pillar 2) across $Lambda < 0$, $Lambda = 0$, and $Lambda > 0$.],
  ),
)

== The $Lambda$-Triality Unification Theorem

Bridging the $(+,-,-,-)$ and $(-,+,+,+)$ signatures via `minkowskiInner_eq_neg_minkowskiForm` and `deSitter_ricciScalar_mostlyPlus` ($hat(R) = +4 Lambda$) yields our second genuine cross-pillar algebraic bridge (Figure 1):

#thmbox("Theorem 2", "Λ-Triality Unification — lambda_triality_unification & lambda_gt_zero_unique_ccc_palatial_regime")[
  For any $Lambda in bb(R)$ and either Lorentzian signature, under the conformal $scri^+$ boundary identity:
  - *$Lambda > 0$ (Unique CCC + Palatial + NCC-not-SEC):* $scri^+$ is spacelike; $I_(alpha beta)(Lambda)$ is rank-4 non-degenerate symplectic ($I_(alpha gamma) I^(gamma beta) = (Lambda\/6) delta_alpha^beta$) with polynomial Poisson center collapsed to $bb(C)$; vacuum `deSitterRiem Λ` satisfies NCC while strictly violating SEC. Moreover, $Lambda > 0$ is the *unique* real regime where $scri^+$ is spacelike *and* $I_(alpha beta)(Lambda)$ is non-degenerate.
  - *$Lambda = 0$ (Flat / Pre-1998 Googly):* $scri^+$ is null; $I_(alpha beta)(0)$ is rank-2 degenerate ($I_(alpha gamma) I^(gamma beta) = 0$) with non-constant $pi_(A')$ Casimirs (`X 2`); flat vacuum satisfies NCC and SEC, while the algebraic Petrov type N pp-wave curvature tensor separates NCC/SEC from the pointwise Generic Condition.
  - *$Lambda < 0$ (AdS / Witten String @Witten2004):* $scri^+$ is timelike; $I_(alpha beta)(Lambda)$ remains rank-4 non-degenerate with center $bb(C)$; AdS vacuum satisfies both NCC and SEC.
]

This theorem provides a machine-checked algebraic backdrop for two episodes recounted by Penrose: his Edinburgh debate with Edward Witten over $Lambda < 0$ vs. $Lambda > 0$ (timelike vs. spacelike $scri^+$) and his post-1998 transition from null-$scri$ ($Lambda = 0$, rank-2 degenerate) Googly approaches to $Lambda > 0$ Palatial Twistor Theory and CCC.

// ================== SECTION 3 ==================
= Three-Tier de Sitter Dirac CCC Audit

In CCC, Penrose and Meissner @MeissnerPenrose2025 argue that massive Dirac fermions effectively "scale out" in the remote future near $scri^+$. In `DiracZigZagScaling.lean`, taking the Penrose–Rindler spinor conformal connection shift @PenroseRindler1984 under $hat(g)_(a b) = Omega^2 g_(a b)$ with spinor weight $w$ ($hat(alpha)_A = Omega^w alpha_A$), we formalize the coupled 2-spinor zig-zag Weyl–Dirac equations
$ nabla_(A A') alpha^A = (i m) / sqrt(2) beta_(A'), quad nabla^(A A') beta_(A') = (i m) / sqrt(2) alpha^A $
and prove that universal cancellation of the connection-shift 1-form $Upsilon_(A A') = Omega^(-1) nabla_(A A') Omega$ holds *if and only if* $w = -1$ (`upsilon_weight_characterization`), forced by antisymmetry of $epsilon^(A B)$ (`upsilon_cancellation`). Under this unique weight, the zig-zag Dirac system rescales covariantly (`zigzag_dirac_conformal_rescaling`) with effective conformal mass
$ hat(m) = Omega^(-1) m. $

This scaling law exposes a sharp asymmetry between the Big Bang and de Sitter future conformal infinity $scri^+$ in the 1D rest-frame WKB / conformal-mass phase integral:
- *Big Bang ($a -> 0^+$):* With $Omega_"BB" = a^(-1) -> +infinity$, $hat(m) = m a -> 0$ (`bigBang_conformalMass_tendsto_zero`)—genuine geometric mass vanishing.
- *de Sitter $scri^+$ ($eta -> 0^-$, $a(eta) = -1\/(H eta)$):* With $Omega(eta) = -H eta -> 0^+$, constant physical rest mass $m > 0$ causes *both* the effective conformal mass $hat(m)(eta) = m\/(-H eta) -> +infinity$ (`deSitter_constMass_conformalMass_tendsto_atTop`) *and* the exact accumulated conformal phase $Delta Phi(epsilon) = integral_(-eta_0)^(-epsilon) hat(m)(eta) d eta = (m\/H) ln(eta_0\/epsilon) -> +infinity$ (`deSitter_constMass_phase_integral`, `deSitter_constMass_phase_diverges`).

Using Mathlib's `MeasureTheory.intervalIntegral` and `Filter.Tendsto`, formalization resolves the boundary behavior into three exact Bertrand-type decay thresholds (Figure 2):

#thmbox("Theorem 3", "Three-Tier de Sitter Dirac Audit — DiracZigZagScaling.lean")[
  Let $H > 0$, $c > 0$, $delta > 0$, and $eta_0 > 0$. As $eta -> 0^-$ ($epsilon -> 0^+$):
  1. *Tier 0 & Tier 1 (Diverging Mass and Phase):* For constant $m > 0$ and critical logarithmic decay $m(eta) = c\/|ln(-eta)|$, the exact phase integrals evaluate to $Delta Phi_"const" (epsilon) = (m\/H) ln(eta_0\/epsilon) -> +infinity$ and $Delta Phi_log (epsilon) = (c\/H)(ln ln(1\/epsilon) - ln ln(1\/eta_0)) -> +infinity$ (`threshold1_log_decay_phase_integral`, `threshold1_log_decay_phase_diverges`).
  2. *Tier 2 (Intermediate Finite-Phase / Diverging-Mass Regime):* For $m(eta) = c\/|ln(-eta)|^(1+delta)$, the accumulated phase converges to the finite limit $(c\/(H delta)) (ln(1\/eta_0))^(-delta)$ (`threshold2_superlog_decay_phase_integral`, `threshold2_superlog_decay_phase_converges`), *yet* the effective conformal mass still diverges: $hat(m)(eta) -> +infinity$ (`threshold2_superlog_conformalMass_still_diverges`).
  3. *Tier 3 (Strict Mass Vanishing):* For any $m : bb(R) -> bb(R)$, $hat(m)(eta) -> 0$ as $eta -> 0^-$ *if and only if* $m(eta)\/(-eta) -> 0$ (`threshold3_strict_vanishing_iff_faster_than_omega`), equivalently decay strictly faster than $e^(-H t)$ in cosmic time (`threshold3_cosmic_time_form`).
]

Within this conformal-mass and 1D rest-frame WKB audit, conformal rescaling of the standard Dirac equation cannot eliminate constant rest masses at $scri^+$ without an additional physical mass-decay, decoherence, or boundary projection mechanism.

// ================== FIGURE 2 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    image("figures/fig2_ccc_dirac_thresholds.svg", width: 100%),
    caption: [Three-tier de Sitter Dirac conformal mass $hat(m)(eta) = m(eta)\/(-H eta)$ and accumulated WKB phase $Delta Phi(epsilon) = integral_(-eta_0)^(-epsilon) hat(m)(eta) d eta$ as $eta -> 0^-$ ($H = 1$, $eta_0 = e^(-2)$), verified in `DiracZigZagScaling.lean`. Tier 2 ($c\/|ln(-eta)|^(1+delta)$) isolates an intermediate regime with finite total phase yet diverging effective mass; strict vanishing $hat(m) -> 0$ holds iff $m(eta) = o(e^(-H t))$.],
  ),
)

// ================== SECTION 4 ==================
= Objective Reduction, Heating No-Go, and Two Realities

== Diósi–Penrose Self-Energy and Equivalence-Principle Phase

In `DiosiPenroseSelfEnergy.lean`, we formalize the gravitational self-energy $E_G$ and collapse timescale $tau_"DP" = ℏ \/ E_G$ @Diosi1987 @Diosi1989 @Penrose1996 in Fourier, discrete lattice, continuum field, and uniform-sphere ($R, d$) algebraic expressions. Across all four representations, Penrose's $1\/(4 pi G)$ and Diósi's $1\/(8 pi G)$ conventions obey the exact identity $E_G^"Penrose" = 2 E_G^"Diósi"$ (`E_G_fourier_penrose_eq_two_mul_diosi`, `tauDP_convention_factor_two`), culminating in the exact Planck-scale identity $tau_"DP" (m_P, ell_P) = t_P$ (`tauDP_planck_eq_planckTime`).

In `EquivalencePrinciplePhase.lean`, we formalize Penrose's (2014) exact 1D equivalence-principle Schrödinger PDE transformation @Penrose2014: with lab potential $V(x) = +m g x$ (downward acceleration $-g$) and comoving free-fall coordinate $X = x + 1\/2 g t^2$, multiplying a free-fall solution $psi_F (X, t)$ by $exp(i Phi(x, t)\/ℏ)$ with
$ Phi(x, t) = -m g x t - 1/6 m g^2 t^3 $
maps solutions of $i ℏ partial_t psi_F = -(ℏ^2\/(2m)) partial_X^2 psi_F$ identically onto solutions of $i ℏ partial_t psi_G = (-(ℏ^2\/(2m)) partial_x^2 + m g x) psi_G$ (`lab_schrodinger_iff_free_fall`). Checking the $g |-> -g$ sign dual (`lab_schrodinger_downward_iff_free_fall`, `eqPrinciplePhase_neg_g`) confirms that reversing the gravitational sign flips the linear term $∓ m g x t$ while keeping the cubic term $-1\/6 m g^2 t^3$ strictly negative (sourced by $+(partial_x Phi)^2\/(2m)$). Consequently, superposing two distinct gravitational branches with $g_1^2 != g_2^2$ incurs a non-stationary cubic relative phase (`deltaPhase_not_separable_stationary`) and linear momentum drift (`momentumBoost_ne_zero`).

== Finite-Dimensional Trace Obstruction and Markovian Heating

Underground X-ray and gamma-ray searches at Gran Sasso @Donadi2021, MAJORANA @MAJORANA2022, and XENONnT @XENONnT2026 tightly constrain spontaneous heating in Markovian gravitational collapse models. In `MarkovianHeatingNoGo.lean`, we formalize Hermitian Lindblad dissipators $cal(D)_L (rho) = -1\/2 [L, [L, rho]]$ ($L = L^dagger$) and prove the exact double-commutator energy-rate identity (`energyRate_eq_sum_double_comm`):
$ (d chevron.l H chevron.r)/(d t) = sum_k gamma_k "Tr"(-1/2 [L_k, [L_k, H]] rho). $
For kinetic energy $H = (1\/(2m)) P^2$ and canonical commutation $[P, L] = -i ℏ G$ with $[G, L] = 0$, we prove $-1\/2 [L, [L, H]] = (ℏ^2\/(2m)) G^2$ (`double_comm_kinetic_eq`). Remarkably, formalizing this canonical identity over $M_n (bb(C))$ exposed an exact finite-dimensional trace / Wielandt–Wintner obstruction—the finite-dimensional special case of Kleinecke–Shirokov (`finite_dim_canonical_obstruction`): no nonzero Hermitian matrix $G in M_n (bb(C))$ can satisfy $[P, L] = -i ℏ G$ and $[G, L] = 0$, because
$ "Tr"(G^2) = i/ℏ "Tr"(G [P, L]) = i/ℏ "Tr"([L, G] P) = 0 ==> G = 0. $

`MarkovianHeatingNoGo.lean` therefore establishes the heating no-go theorem cleanly in both regimes:
1. *Infinite-dimensional canonical witness (`weyl_algebra_nonvacuous_witness`):* Over the Weyl algebra `Module.End ℂ (Polynomial ℂ)` with $P = -i ℏ d\/d x$ and $L = X$, $G = I != 0$ satisfies every canonical hypothesis, certifying non-vacuous strictly positive kinetic heating.
2. *Finite-dimensional universal passive heating (`passive_state_heating_pos` & `ring3_spatial_collapse_heating_strict_pos`):* Using Mathlib's Hermitian spectral theorem, in the energy eigenbasis
$ (d chevron.l H chevron.r)/(d t) = gamma/2 sum_(i, j) (E_j - E_i)(p_i - p_j) |L_(i j)|^2 >= 0 $
for every passive state ($E_i < E_j => p_j <= p_i$), with strict heating $d chevron.l H chevron.r\/d t > 0$ verified on every ground state and finite-temperature Gibbs state ($p_1 < p_0$) of a 3-site cyclic kinetic ring for any non-constant spatial collapse operator $L = "diag"(f)$.

== Two Realities: EPR-2 vs. GHZ-3 and Hardy-2/Myrvold

In `TwoRealitiesAndEPR.lean`, we formalize Penrose's distinction between Classical Reality and Quantum Reality @Penrose2022Gao @Penrose2026JPCS: no universal single-copy measurement can ascertain an unknown pure state in dimension $d >= 2$ (`no_universal_single_copy_ascertainment_of_two_le`), whereas Einstein's projective confirmation $P_psi |psi chevron.r = |psi chevron.r$ succeeds with unit probability and zero disturbance (`einstein_confirmation_theorem`). On the 2-qubit EPR singlet $|Psi^- chevron.r$, Penrose's past-light-cone single-ray backward propagation from spacelike OR events $M_A, M_B$ produces pure rank-1 rays (purity $1$), reproduces exact Lorentz-order-invariant Born probabilities $1\/4 (1 - a b hat(n)_A dot hat(n)_B)$, and obeys strict no-signaling (`epr_past_light_cone_retrocausal_consistency`, `epr_strict_no_signaling`).

However, `GHZHardyObstruction.lean` proves that this single-ray past-light-cone ontology fails strictly beyond EPR-2:
- *3-party GHZ:* After Alice's measurement, the conditional single-qubit marginals on $B$ and $C$ are maximally mixed $rho_B = rho_C = 1\/2 I_2$ (purity $1\/2 < 1$), precluding any single-qubit pure ray (`ghz_cond_no_single_qubit_pure_ray`), alongside the algebraic $(X, Y)$ GHZ contextuality contradiction (`ghz_no_deterministic_single_wing_assignment`).
- *2-party Hardy / Myrvold @Hardy1992 @Myrvold2002:* Even for two parties in Hardy's non-maximally entangled state $|psi_H chevron.r$, the four exact Hardy probability conditions (`hardy_four_conditions`) contradict the boosted single-wing Einstein-reality conditions encoded in `LorentzSingleWingHardyModel` (`myrvold_lorentz_invariant_single_wing_nogo : LorentzSingleWingHardyModel → False`). Conversely, `joint_flash_hardy_consistent` verifies algebraic positivity of the joint two-wing Hardy event ($P = 1\/12 > 0$), illustrating why relativistic collapse proposals such as Tumulka's multi-flash ontology @Tumulka2006 abandon single-wing rays for joint multi-flash distributions.

// ================== FIGURE 3 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    image("figures/fig3_two_realities_boundary.svg", width: 100%),
    caption: [(a) Causal boundary of Penrose's Two-Realities past-light-cone ontology: consistent on 2-party EPR singlets (`TwoRealitiesAndEPR.lean`), strictly obstructed on 3-party GHZ and 2-party Hardy/Myrvold models (`GHZHardyObstruction.lean`). (b) The CCC–OR Thermodynamic Trilemma (`ccc_collapse_thermodynamic_trilemma`), a structured synthesis conjunction aggregating Markovian heating, single-ray PLC failure, and de Sitter $scri^+$ Dirac divergence.],
  ),
)

Aggregating these Pillar 1 and Pillar 3 obstructions produces our first structured synthesis conjunction in `CrossPillarInsights.lean` (Figure 3b):

#thmbox("Theorem 4", "CCC–OR Thermodynamic Trilemma (Structured Synthesis Conjunction) — ccc_collapse_thermodynamic_trilemma")[
  The kernel-checked conjunction `ccc_collapse_thermodynamic_trilemma` aggregates three independent obstructions jointly confronting a combined CCC + Gravitational OR completion: (i) strict heating $d chevron.l H chevron.r \/ d t > 0$ of passive/Gibbs states under Hermitian Markovian spatial collapse (verified universally and on the 3-site cyclic kinetic ring); (ii) strict breakdown of single-ray past-light-cone ontology on GHZ-3 and Hardy-2 models (paired with algebraic joint-event positivity `1/12 > 0`); and (iii) the three-tier de Sitter $scri^+$ Dirac conformal-mass and phase divergence (requiring $m(eta) = o(e^(-H t))$ for $hat(m) -> 0$).
]

// ================== SECTION 5 ==================
= Metamathematics, Wigner's Friend, and Schurger Neurophysics

== Gödel–Penrose Soundness Hierarchy and Quantifier Shift

In `PenroseSoundnessHierarchy.lean`, we formalize Penrose's _Shadows of the Mind_ @Penrose1994 Stage I halting diagonalization directly over `Nat.Partrec.Code` (`penrose_stage1_diagonal`), abstract Hilbert–Bernays–Löb provability systems (`loeb`, `godel_second_incompleteness`), and the strict four-tier soundness predicate chain
$ "Sound" ⊊ omega"-Consistent" ⊊ Sigma_1"-Sound" ⊊ "Consistent" $
(`soundness_hierarchy_chain`, `consistent_not_implies_sigma1Sound`, `sigma1Sound_not_implies_omegaConsistent`, `omegaConsistent_not_implies_sound`). Importantly, `ArithTheory` is formalized as an abstract sentence-predicate interface without first-order deductive closure (so its countermodels separate the four soundness predicates cleanly without formalizing Peano arithmetic's deductive calculus or Rosser/Gödel sentences).

Formalizing epistemic provability isolates the exact quantifier boundary of Penrose's Stage II argument: explicit-index (_de re_) mechanistic self-knowledge $exists e_0, K("Sound"(e_0)) and K("Equiv"(e_0))$ yields `False` (`penrose_lindstrom_no_de_re_index`, after Lindström @Lindstrom2001). By contrast, `carlson_existential_escape_consistent` constructs a 2-world S5 Kripke modal illustration (satisfying T, K, and 4) showing that shifting the existential inside the modality—_de dicto_ $K(exists e, "Sound"(e) and "Equiv"(e))$—does not entail _de re_ knowledge, mirroring the quantifier shift behind Carlson's proof-theoretic consistency of Epistemic Arithmetic @Carlson2000 (without instantiating full `EpistemicProvabilitySystem` Gödel sentences).

== Frauchiger–Renner, DP-OR Escape, and Unified Summary

In `FrauchigerRennerOR.lean`, we compute the exact 4-agent Frauchiger–Renner @FrauchigerRenner2018 probability table ($P("ok","ok") = 1\/12$, `fr_quantum_probabilities`) and prove $(Q) and (S) and (C) -> "False"$ (`frauchiger_renner_contradiction`) from the three formalized epistemic rules encoded in `Assumption_Q`. Parametrizing by the DP-OR threshold $E_G t_"exp" >= ℏ$ isolates a scale split: in the macroscopic regime ($E_G t_"exp" >= ℏ$), assuming the threshold blocks $(Q)$ yields an explicit consistent model of $(S) and (C)$ (`dp_or_macroscopic_escape`); in the mesoscopic regime ($E_G t_"exp" < ℏ$), DP-OR does not fire and the contradiction remains open (`dp_or_mesoscopic_open_regime`). Across all scales, Penrose's Two-Realities boundary precludes $Q_"macro" and S_"lab"$ (`two_realities_dp_or_global_consistency`).

#thmbox("Theorem 5", "Epistemic & Physical Impossibility Summary (Structured Synthesis Conjunction) — penrose_programme_unified_summary")[
  The kernel-checked conjunction `penrose_programme_unified_summary` pairs the two flagship impossibility-vs.-escape structures of Pillars 3 and 4: (A) Gödel–Penrose Stage I diagonalization and Lindström's _de re_ anti-mechanist impossibility (`¬ ∃ e₀, K(Sound e₀) ∧ K(Equiv e₀)`) juxtaposed with the 2-world S5 _de dicto_ quantifier-shift consistency witness; and (B) Frauchiger–Renner's `Q ∧ S ∧ C → False` (open for $E_G t_"exp" < ℏ$) juxtaposed with macroscopic DP-OR threshold escape ($E_G t_"exp" >= ℏ$) and global Two-Realities consistency.
]

== Schurger's Leaky Accumulator Back-Averaging Ramp

Addressing Penrose's discussion of Benjamin Libet's readiness potential and Aaron Schurger's stochastic accumulator model @Schurger2012, `SchurgerAccumulator.lean` proves formally in discrete time that a zero-drift leaky random walk has identically zero unconditional expectation (`unconditional_mean_zero`), yet conditioning on threshold crossing ${tau = T}$ forces a strictly positive pre-threshold back-averaged ramp (`schurger_multistep_back_averaging_ramp`, witnessed explicitly on 3-step leaky and 5-step multi-path trajectories in `schurger_leaky_witness` and `schurger_multipath_exact_ramp`). Readiness-potential ramps thus emerge purely from threshold-locked stochastic selection without early unconscious commitment or retrocausal physics.

// ================== SECTION 6 ==================
= Trust Audit, Scope, and Ecosystem Interoperability

*Kernel-Level Audit.* Running `lake build PenroseLean` completes with zero errors across 7,289 Lake jobs. The repository includes an executable Lean 4 metaprogram, `scripts/audit_axioms.lean`, that imports `PenroseLean`, invokes `Lean.collectAxioms` across all *684* theorem constants in `PenroseLean.*`, and asserts *0* custom axioms, *0* `sorryAx` dependencies, and *0* uses of `native_decide`:
#block(
  width: 100%,
  fill: rgb("#F8FAFC"),
  stroke: 0.6pt + rgb("#CBD5E1"),
  inset: (x: 6pt, y: 4.5pt),
  radius: 2pt,
  breakable: false,
)[
  #set text(font: ("DejaVu Sans Mono", "Liberation Mono"), size: 6.9pt, fill: rgb("#1E293B"))
  #set par(leading: 0.42em, justify: false)
  ```
  lake exe cache get && lake build PenroseLean
  lake env lean scripts/audit_axioms.lean
  # -> 684 constants; 0 custom axioms, 0 sorryAx, 0 native_decide
  #    footprint: [Classical.choice, Quot.sound, propext]
  ```
]

*Ecosystem Interoperability.* `PenroseLean` (`v0.1.0`) pins `leanprover-community/physlib` (commit `3a61c790`) directly in `lakefile.toml`. Specifically, 1 of the 21 modules (`Conformal/NullConeRigidity.lean`) directly imports `Physlib.Relativity.MinkowskiMatrix` to prove `minkowskiForm_eq_physlib`; the remaining 20 modules are standalone `mathlib4` formalizations written for clean adaptation to `Physlib` and related Lean efforts including `FormalizedFormalLogic/Foundation` @SaitouNoguchi2026, `drdedge/pseudo-riemannian-lean`, `iphysresearch/singularity-theorems-formalization`, and `lioristhmus/projective-twistor-einstein-germs-lean`.

*Scope and Modeling Boundaries.* To achieve a unified zero-`sorry` cross-pillar library on today's `mathlib4`/`Physlib` stack, several relativistic, differential-geometric, and proof-theoretic components are intentionally formalized at algebraic, pointwise, 1D-analytic, or abstract-interface levels rather than over full smooth Lorentzian manifold atlases or full syntactic Peano arithmetic. Table 3 makes these modeling boundaries completely explicit alongside the six main mathematical-physics insights in Table 2.

// ================== TABLE 2 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    caption: [Summary of the six mathematical-physics refinements surfaced during `PenroseLean` formalization, with exact kernel-verified Lean 4 anchors.],
    kind: table,
    {
      set text(size: 7.3pt)
      set par(leading: 0.45em, justify: false)
      table(
        columns: (auto, 1.05fr, 1.25fr),
        inset: (x: 4.8pt, y: 3.3pt),
        stroke: (x, y) => if y == 0 { (top: 1.1pt + navy, bottom: 0.8pt + navy) } else if y == 6 { (bottom: 1.1pt + navy) } else { (bottom: 0.25pt + rgb("#E2E8F0")) },
        fill: (_, y) => if y == 0 { lightnavy } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
        align: (left, left, left),
        [*Refinement*], [*Physical / Mathematical Result*], [*Primary Lean 4 Theorem Anchors*],
        [1. 3-Tier dS Dirac CCC Audit], [Quantifies 3 thresholds for Meissner–Penrose (`arXiv:2503.24263`): $w = -1$ forces $hat(m) = Omega^(-1) m$; Big Bang vanishes while dS $scri^+$ yields 3 exact WKB phase/mass tiers ($hat(m) -> 0 <=> m = o(e^(-H t))$).], [`upsilon_weight_characterization`, `threshold1_log_decay_phase_diverges`, `threshold2_superlog_decay_phase_converges`, `threshold3_strict_vanishing_iff_faster_than_omega`],
        [2. Two-Realities PLC Boundary], [Single-ray past-light-cone ontology holds on 2-party EPR singlets (purity 1, no-signaling) but fails strictly on GHZ-3 (purity $1\/2$) and Hardy-2/Myrvold models; algebraic Hardy event is positive ($1\/12 > 0$).], [`epr_past_light_cone_retrocausal_consistency`, `ghz_cond_no_single_qubit_pure_ray`, `myrvold_lorentz_invariant_single_wing_nogo`, `joint_flash_hardy_consistent`],
        [3. Trace Obstruction vs. Weyl Heating], [Finite-dim trace / Wielandt–Wintner obstruction: no nonzero Hermitian $G in M_n (bb(C))$ solves $[P,L] = -i ℏ G$, $[G,L]=0$; separates Weyl kinetic witness from finite-dim passive & 3-site ring heating.], [`finite_dim_canonical_obstruction`, `weyl_algebra_nonvacuous_witness`, `passive_state_heating_pos`, `ring3_spatial_collapse_heating_strict_pos`],
        [4. $Lambda$-Triality Unification], [Across both Lorentzian signatures, $Lambda > 0$ is the unique regime with spacelike $scri^+$ and rank-4 symplectic $I_(alpha beta)(Lambda)$ (polynomial center $bb(C)$), separating NCC from SEC.], [`lambda_triality_unification`, `lambda_gt_zero_unique_ccc_palatial_regime`, `isPoissonCasimir_ne_zero_iff`, `penrose1965_HP1970_strictly_independent`],
        [5. Equiv.-Principle Dual & Factor-of-2 DP], [Exact 1D Schrödinger PDE gauge equivalence ($X = x + 1\/2 g t^2$) & $g |-> -g$ dual keep $-1\/6 m g^2 t^3 < 0$; reconciles Penrose $1\/(4 pi G)$ and Diósi $1\/(8 pi G)$ by an exact factor of 2 across 4 forms.], [`lab_schrodinger_iff_free_fall`, `eqPrinciplePhase_neg_g`, `deltaPhase_not_separable_stationary`, `E_G_fourier_penrose_eq_two_mul_diosi`, `tauDP_planck_eq_planckTime`],
        [6. Epistemic Quantifier & FR Escape], [4-tier soundness predicate chain isolates Lindström _de re_ impossibility from 2-world S5 _de dicto_ consistency; paired with Frauchiger–Renner macroscopic DP-OR escape.], [`soundness_hierarchy_chain`, `penrose_lindstrom_no_de_re_index`, `carlson_existential_escape_consistent`, `dp_or_macroscopic_escape`, `penrose_programme_unified_summary`],
      )
    },
  ),
)

// ================== TABLE 3 (FULL-WIDTH SCOPE MATRIX) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    caption: [Explicit modeling-scope transparency matrix distinguishing what `PenroseLean` (`v0.1.0`) proves directly inside Lean's kernel from deliberate abstractions left to future manifold-level or syntactic proof-theory extensions.],
    kind: table,
    {
      set text(size: 7.1pt)
      set par(leading: 0.42em, justify: false)
      table(
        columns: (0.72fr, 1.12fr, 1.18fr),
        inset: (x: 4.4pt, y: 2.8pt),
        stroke: (x, y) => if y == 0 { (top: 1.1pt + navy, bottom: 0.8pt + navy) } else if y == 7 { (bottom: 1.1pt + navy) } else { (bottom: 0.25pt + rgb("#E2E8F0")) },
        fill: (_, y) => if y == 0 { lightnavy } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
        align: (left, left, left),
        [*Module*], [*Kernel-Verified Core*], [*Explicit Modeling Boundary*],
        [`Penrose1965VsHP1970.lean`], [Compact-to-noncompact topological contradiction; exact 4D algebraic curvature witnesses (dS, pp-wave, radiation fluid) & hypothesis-bundle independence.], [`SpacetimeHypothesesModel` decouples `Riem` from global causality; exact global vacuum pp-waves lack Cauchy slices & trapped surfaces @Penrose1965RMP.],
        [`PenroseSoundnessHierarchy.lean`], [Stage I `Nat.Partrec.Code` diagonalization; abstract HBL/Löb/GII; Lindström _de re_ impossibility; 4-tier predicate separation & 2-world S5 quantifier-shift model.], [`ArithTheory` has no first-order deductive closure; Carlson witness is a 2-world S5 modal illustration rather than full proof-theoretic Epistemic Arithmetic.],
        [`InfinityTwistorGoogly.lean`], [Exact $I_(alpha beta)(Lambda)$, contractions, Jacobi identity on $bb(C)[Z^0..Z^3]$, Poisson center collapse ($Lambda != 0$), and closed 10-dim quadratic $cal(O)(2)$ Lie algebra.], [Formalizes the polynomial Poisson subalgebra ($tilde.equiv frak("sp")(4, bb(C))$ on $cal(O)(2)$), not meromorphic $w_(1+infinity)$ loop algebras or Čech cohomology $H^1(bb(P T)^+, cal(O)(2))$.],
        [`GHZHardyObstruction.lean` & `FrauchigerRennerOR.lean`], [Exact GHZ reduced-state purity ($1\/2$) & contextuality; exact 4-condition Hardy probabilities & `LorentzSingleWingHardyModel → False`; exact FR probability table ($1\/12$).], [`joint_flash_hardy_consistent` verifies algebraic Hardy event positivity ($1\/12 > 0$) rather than Tumulka's full Lorentz-covariant flash distribution; `Assumption_Q` encodes FR inference rules directly.],
        [`DiracZigZagScaling.lean` & `WeylAndCCC.lean`], [Unique $w = -1$ $Upsilon$-cancellation; exact `intervalIntegral` + `Tendsto` 3-tier dS phase/mass audit; dual-signature $scri^+$ causal trichotomy & trace-free algebraic Weyl.], [Takes Penrose–Rindler spinor shift and $Omega = 0$ boundary identity as algebraic inputs; phase audit is 1D rest-frame WKB rather than full curved-spacetime Dirac PDEs.],
        [`CrossPillarInsights.lean`], [Theorems 1–2 (`twistor_intersection_determines_conformal_metric`, `lambda_triality_unification`) prove genuine cross-pillar algebraic & signature bridges.], [Theorems 4–5 (`ccc_collapse_thermodynamic_trilemma`, `penrose_programme_unified_summary`) are structured synthesis conjunctions aggregating independent pillar results.],
        [`SchurgerAccumulator.lean` & `NullConeRigidity.lean`], [Exact discrete-time zero-mean & multi-step back-averaging ramp bounds; 9/10 null-cone rigidity & `Physlib` Minkowski bridge.], [Discrete-time random walk rather than continuous Itô Ornstein–Uhlenbeck SDE; 1 of 21 files imports `Physlib` (`minkowskiMatrix`).],
      )
    },
  ),
)

*Conclusion.* `PenroseLean` demonstrates that Lean 4 formalization can audit an interconnected mathematical-physics programme end to end—isolating exact decay thresholds, exposing finite-dimensional and causal obstructions, and proving cross-pillar algebraic unifications with full kernel-level certainty and complete transparency on modeling scope.

// ================== REFERENCES ==================
#set heading(numbering: none)
#show heading.where(level: 1): it => {
  v(0.65em, weak: true)
  block(below: 0.42em, {
    set text(size: 10.6pt, weight: "bold", fill: navy)
    it.body
    v(-0.25em)
    line(length: 100%, stroke: 0.6pt + rgb("#CBD5E1"))
  })
}
#show "w_{1+\\infty}": $w_(1+infinity)$
#show "p. 12003": "Art. no. 012003"
#show "p. 16, 2022": "Art. no. 016, 2022"
#show "p. 64044": "Art. no. 064044"
#show "p. 80401": "Art. no. 080401"
#set text(size: 7.5pt)
#set par(leading: 0.43em, spacing: 0.38em)
#bibliography("references.bib", title: "References", style: "ieee")
