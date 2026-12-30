#set document(
  title: "PenroseLean: A Machine-Checked Formalization and Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme in Lean 4",
  author: "PenroseLean Contributors",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.68in, y: 0.72in),
  columns: 2,
  numbering: "1",
  footer: context [
    #set text(size: 8pt, fill: rgb("#64748B"))
    #grid(
      columns: (1fr, auto),
      align: (left, right),
      [_PenroseLean_ — Machine-Checked Formalization in Lean 4.36.0 (`kitdev-ai/penrose-lean`)],
      [Page #counter(page).display("1 of 1", both: true)],
    )
  ],
)

#set columns(gutter: 0.24in)
#set text(font: ("Liberation Serif", "DejaVu Serif", "Linux Libertine"), size: 9.2pt, fill: rgb("#0F172A"))
#set par(justify: true, leading: 0.56em, spacing: 0.75em)

#let navy = rgb("#1B365D")
#let tealc = rgb("#1E7B85")
#let crimson = rgb("#B83A2D")
#let slate = rgb("#475569")
#let lightnavy = rgb("#EEF2F8")
#let lightteal = rgb("#EAF6F7")

#show heading.where(level: 1): it => {
  v(0.7em, weak: true)
  block(below: 0.45em, {
    set text(size: 10.8pt, weight: "bold", fill: navy)
    counter(heading).display("1.")
    h(0.4em)
    it.body
    v(-0.25em)
    line(length: 100%, stroke: 0.6pt + rgb("#CBD5E1"))
  })
}

#show heading.where(level: 2): it => {
  v(0.55em, weak: true)
  block(below: 0.3em, {
    set text(size: 9.6pt, weight: "bold", fill: tealc)
    counter(heading).display("1.1")
    h(0.35em)
    it.body
  })
}

#set heading(numbering: "1.1")

#show raw.where(block: false): it => text(
  font: ("DejaVu Sans Mono", "Liberation Mono"),
  size: 7.6pt,
  fill: rgb("#1E293B"),
  it.text.replace("_", "_\u{200B}").replace(".", ".\u{200B}"),
)

#let thmbox(kind, title, body) = block(
  width: 100%,
  fill: lightnavy,
  stroke: (left: 2.2pt + navy, rest: 0.5pt + rgb("#CBD5E1")),
  inset: (x: 7pt, y: 6pt),
  radius: 2pt,
  breakable: false,
  above: 0.65em,
  below: 0.65em,
)[
  #text(weight: "bold", fill: navy)[#kind]
  #if title != none [ #text(weight: "bold", fill: rgb("#0F172A"))[(#title).] ] else [.]
  #h(0.25em)#body
]

#let scri = $cal(I)$

// ================== FULL-WIDTH HEADER & ABSTRACT ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  block(width: 100%, below: 0.8em)[
    #align(center)[
      #text(size: 14.5pt, weight: "bold", fill: navy)[
        PenroseLean: A Machine-Checked Formalization and Cross-Pillar Synthesis of Roger Penrose's Mathematical Physics Programme in Lean 4
      ]
      #v(0.35em)
      #text(size: 9.5pt, weight: "semibold", fill: rgb("#1E293B"))[PenroseLean Contributors]
      #h(0.8em)#text(size: 8.8pt, fill: slate)[•]#h(0.8em)
      #text(size: 8.6pt, fill: tealc)[`https://github.com/kitdev-ai/penrose-lean`]
      #h(0.8em)#text(size: 8.8pt, fill: slate)[•]#h(0.8em)
      #text(size: 8.6pt, fill: slate)[December 2026]
    ]
    #v(0.45em)
    #block(
      width: 100%,
      fill: rgb("#F8FAFC"),
      stroke: 0.7pt + rgb("#CBD5E1"),
      inset: (x: 11pt, y: 8pt),
      radius: 3pt,
    )[
      #set text(size: 8.6pt)
      #set par(leading: 0.52em)
      #text(weight: "bold", fill: navy)[Abstract.]
      We present `PenroseLean`, a unified Lean 4 (`v4.36.0`) library built on `mathlib4` and `Physlib` formalizing core mathematical theorems, sharp physical obstructions, and cross-pillar unifications across all five pillars of Roger Penrose's mathematical physics programme: (1) conformal spacetime geometry and Conformal Cyclic Cosmology (CCC), (2) spacetime singularities, Raychaudhuri/Quantum Focusing, and black hole horizon area, (3) Diósi–Penrose gravitational objective reduction (DP-OR), collapse heating, and the Two-Realities ontology, (4) Gödel–Penrose metamathematics and Schurger's leaky accumulator, and (5) flat twistor space, the Klein correspondence, and the $Lambda$-deformed infinity-twistor Poisson algebra. The library comprises #strong[21 Lean files], #strong[7,870 lines of code], and #strong[306 authored theorems and lemmas] (#strong[684] kernel-verified constants in `PenroseLean.*`) with #strong[0 `sorry`], #strong[0 custom axioms], and #strong[0 `native_decide`]. A kernel-level `Lean.collectAxioms` audit confirms every constant depends strictly on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`. Beyond digitizing established proofs, formalization surfaces six sharp mathematical-physics results: a three-tier de Sitter Dirac mass/phase decay obstruction sharpening Meissner–Penrose (`arXiv:2503.24263`), a Kleinecke–Shirokov finite-dimensional obstruction separating canonical Weyl-algebra kinetic heating from finite-dimensional passive heating, an exact causal boundary separating 2-party EPR past-light-cone consistency from 3-party GHZ and 2-party Hardy/Myrvold breakdown, equivalence-principle $t^3$ sign-locking with exact factor-of-2 self-energy reconciliation, the Gödel–Lindström _de re_ vs. Carlson S5 _de dicto_ quantifier boundary, and a machine-checked $Lambda$-Triality Unification Theorem proving that $Lambda > 0$ is the unique real regime combining spacelike $scri^+$ (CCC) with a rank-4 symplectic infinity twistor (Palatial Googly) while separating Penrose (1965) from Hawking–Penrose (1970).
    ]
  ],
)

// ================== SECTION 1 ==================
= Introduction and Verification Architecture

Formal verification in mathematical physics has matured rapidly through `mathlib4` and `Physlib` @ToobySmith2024HepLean. Yet most formalizations target isolated textbook results within a single subdiscipline. Roger Penrose's six-decade mathematical physics programme provides a uniquely demanding cross-disciplinary testbed: its five pillars—conformal geometry and Conformal Cyclic Cosmology (CCC) @Penrose2010 @MeissnerPenrose2025, global singularity theorems and black hole mechanics @Penrose1965 @HawkingPenrose1970 @Hawking1971, gravitational objective reduction (DP-OR) and quantum reality @Penrose1996 @Penrose2014 @Penrose2022Gao @Penrose2026JPCS, Gödelian metamathematics @Penrose1989 @Penrose1994, and twistor theory @Penrose1967 @Penrose1976 @Penrose2015Palatial—interlock across Lorentzian signature conventions, spinor algebra, differential inequalities, quantum channels, and epistemic logic.

In `PenroseLean`, we formalize the core theorems and obstructions of all five pillars inside a single compiling Lean 4.36.0 codebase and construct a synthesis module (`PenroseLean.CrossPillarInsights`) proving four machine-checked cross-pillar theorems directly inside Lean's kernel. Insisting on zero-`sorry`, zero-custom-axiom proofs forced subtle regularity, dimensionality, signature, and quantifier assumptions into the open, surfacing six sharp mathematical-physics insights:

1. *Three-tier de Sitter Dirac CCC obstruction (§3):* Universal $Upsilon$-cancellation uniquely forces conformal weight $w = -1$ and $hat(m) = Omega^(-1) m$, exposing an exact Big Bang vs. $scri^+$ asymmetry that sharpens Meissner–Penrose @MeissnerPenrose2025 into three decay thresholds (critical $c\/|ln(-eta)|$, intermediate finite-phase / diverging-mass $c\/|ln(-eta)|^(1+delta)$, and strict vanishing iff $m(eta) = o(e^(-H t))$).
2. *Past-light-cone Two-Realities boundary (§4.3):* Penrose's single-ray past-light-cone ontology is consistent and no-signaling on 2-party EPR singlets, but breaks down strictly on 3-party GHZ states (purity $1\/2 < 1$) and 2-party Hardy states (Myrvold's relativistic no-go @Myrvold2002), requiring a joint multi-flash upgrade @Tumulka2006.
3. *Kleinecke–Shirokov vs. Weyl heating separation (§4.2):* Formalizing Hermitian Lindblad kinetic heating uncovers a finite-dimensional obstruction ($"Tr"(G^2) = 0$), forcing the canonical commutator witness onto the infinite-dimensional Weyl algebra `Module.End ℂ (Polynomial ℂ)` while finite-dimensional systems obey an exact pairwise spectral heating law strictly positive on a 3-site cyclic kinetic ring.
4. *$Lambda$-Triality Unification (§2):* Reconciling $(+,-,-,-)$ and $(-,+,+,+)$ signatures proves that $"sgn"(Lambda)$ simultaneously governs the causal character of $scri^+$, the rank and Poisson center collapse of $I_(alpha beta)(Lambda)$, and the 3-witness logical independence of Penrose (1965) from Hawking–Penrose (1970).
5. *Equivalence-principle $t^3$ sign-locking & factor-of-2 reconciliation (§4.1):* Flipping $g |-> -g$ in Penrose's (2014) exact 1D Schrödinger gauge factor flips only $-m g x t$ while locking $-1\/6 m g^2 t^3$ strictly negative; separately, Penrose's $1\/(4 pi G)$ and Diósi's $1\/(8 pi G)$ conventions differ by an exact factor of $2$ across four representations.
6. *Gödel–Lindström vs. Carlson S5 quantifier boundary (§5):* Separating the strict 4-tier soundness chain isolates Lindström's _de re_ impossibility @Lindstrom2001 from Carlson's S5 _de dicto_ escape @Carlson2000, paired directly with Frauchiger–Renner @FrauchigerRenner2018 and its macroscopic DP-OR escape.

Table 1 summarizes the complete verified module map of `PenroseLean` (21 files, 7,870 lines, 241 `theorem` + 65 `lemma` = 306 authored declarations, 684 kernel-verified constants).

// ================== TABLE 1 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    caption: [Complete verified module map of `PenroseLean` (Lean 4.36.0 + `Physlib` + `mathlib4`): 21 files, 7,870 LOC, 306 authored declarations, 684 kernel constants, 0 `sorry`, 0 custom axioms, 0 `native_decide`.],
    kind: table,
    {
      set text(size: 7.4pt)
      set par(leading: 0.45em, justify: false)
      table(
        columns: (auto, auto, auto, auto, auto, 1fr),
        inset: (x: 4.5pt, y: 3.1pt),
        stroke: (x, y) => if y == 0 { (top: 1.1pt + navy, bottom: 0.8pt + navy) } else if y == 18 { (bottom: 0.8pt + navy) } else if y == 19 { (bottom: 1.1pt + navy) } else { (bottom: 0.25pt + rgb("#E2E8F0")) },
        fill: (_, y) => if y == 0 { lightnavy } else if y == 19 { lightteal } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
        align: (left, center, right, right, right, left),
        [*Module*], [*Pillar*], [*LOC*], [*Thm*], [*Lem*], [*Key Machine-Checked Results*],
        [`PenroseLean.lean` (+3 umbrellas)], [Root], [85], [0], [0], [Unified root and pillar re-export umbrellas],
        [`Conformal/NullConeRigidity.lean`], [1], [391], [7], [7], [9/10 null-cone rigidity, `Physlib` bridge, 4D Maxwell iff $n = 4$],
        [`Conformal/WeylAndCCC.lean`], [1], [549], [14], [2], [Trace-free Weyl, Friedrich scaling, $"sgn"(Lambda)$ $scri^+$, Tod crossover],
        [`Conformal/DiracZigZagScaling.lean`], [1], [626], [15], [5], [$Upsilon$-cancellation iff $w=-1$, zig-zag scaling, 3 dS decay thresholds],
        [`Twistor/TwistorSpace.lean`], [5], [389], [16], [3], [$bb(T)=bb(C)^2 times bb(C)^2$, $S U(2,2)$ $(2,2)$ form, $bb(P N)$, Klein quadric],
        [`Twistor/InfinityTwistorGoogly.lean`], [5], [574], [27], [7], [$I_(alpha beta)(Lambda)$, $det=(Lambda\/6)^2$, Jacobi, center collapse, $cal(O)(2)$, $w_(1+infinity)$],
        [`Singularities/RaychaudhuriAndQFC.lean`], [2], [332], [13], [0], [Null/timelike Riccati blow-up, `FocusingLaw`, QFC counterexample, Wall floor],
        [`Singularities/Penrose1965VsHP1970.lean`], [2], [469], [15], [8], [Penrose (1965) topological contradiction; 3-witness independence vs. HP (1970)],
        [`Singularities/BlackHoleArea.lean`], [2], [365], [7], [10], [Christodoulou $M_"irr"$, Penrose process, Hawking $1-1\/sqrt(2)$ bound, Kerr–Newman],
        [`Godel/PenroseSoundnessHierarchy.lean`], [4], [479], [15], [4], [Stage I diagonalization, HBL/Löb/GII, 4-tier chain, Lindström vs. Carlson S5],
        [`Godel/SchurgerAccumulator.lean`], [4], [379], [5], [12], [Zero-drift leaky accumulator zero mean, multi-step ramp bounds & witnesses],
        [`QuantumReality/DiosiPenroseSelfEnergy.lean`], [3], [445], [26], [0], [$E_G$ & $tau_"DP"$ (Fourier, lattice, continuum, sphere), factor-of-2 & Planck identity],
        [`QuantumReality/EquivalencePrinciplePhase.lean`], [3], [365], [15], [0], [1D Schrödinger PDE equivalence, $t^3$ sign-locking, 2-branch divergence],
        [`QuantumReality/MarkovianHeatingNoGo.lean`], [3], [681], [17], [1], [Double commutator, Weyl kinetic heating, Kleinecke–Shirokov, 3-site ring],
        [`QuantumReality/TwoRealitiesAndEPR.lean`], [3], [463], [18], [0], [No-ascertainment ($d >= 2$), Einstein confirmation, EPR PLC & no-signaling],
        [`QuantumReality/GHZHardyObstruction.lean`], [3], [385], [12], [2], [GHZ mixedness/contextuality, Hardy/Myrvold no-go vs. joint-flash escape],
        [`QuantumReality/FrauchigerRennerOR.lean`], [3], [382], [8], [2], [4-agent FR table ($P("ok","ok")=1\/12$), macroscopic DP-OR escape & open regime],
        [`CrossPillarInsights.lean`], [All 5], [511], [11], [2], [4 unified cross-pillar theorems + $(+,-,-,-) <-> (-,+,+,+)$ bridges],
        [*Total (21 Lean files)*], [*All 5*], [*7,870*], [*241*], [*65*], [*306 authored decls / 684 kernel constants; 0 `sorry`, 0 custom axioms*],
      )
    },
  ),
)

// ================== SECTION 2 ==================
= $Lambda$-Triality Unification: CCC, Twistors, and Singularities

== Null-Cone Rigidity and the Twistor Klein Bridge

In `NullConeRigidity.lean`, we construct an explicit verified equivalence (`fin4EquivSum : Fin 4 ≃ Fin 1 ⊕ Fin 3`) proving `minkowskiForm_eq_physlib`: our $(+,-,-,-)$ bilinear form `minkowskiForm` agrees identically with `Physlib.Relativity.MinkowskiMatrix.minkowskiMatrix`. We then prove Penrose's "9 of 10 metric components" theorem (`nullCone_determines_metric_up_to_conformal_factor`): any symmetric bilinear form $g$ on $bb(R)^4$ with the same null cone as $eta$ and $g(e_0, e_0) > 0$ equals $lambda eta$ for a unique $lambda > 0$. We also prove exact 4D conformal rigidity of vacuum Maxwell's Lagrangian density $sqrt(|det g|) g^(a c) g^(b d) F_(a b) F_(c d)$, which is conformally invariant if and only if $n = 4$ (`maxwell_conformal_invariance_iff_dim_four`).

In `TwistorSpace.lean`, we formalize flat twistor space $bb(T) = bb(C)^2 times bb(C)^2$ with its $S U(2,2)$-invariant Hermitian form $Sigma$ of exact signature $(2,2)$ (`twistorForm_signature_two_two`), the real-slice characterization ($L_x subset bb(P N)$ iff $x^(A A')$ is Hermitian, `real_slice_iff_null_line`), and the Plücker–Klein quadric pairing $epsilon_(alpha beta gamma delta) X_x^(alpha beta) X_y^(gamma delta) = -4 det(x - y)$ (`klein_quadric_linePlucker_eq_det`). Unifying Pillars 1 and 5 yields our first cross-pillar geometry bridge:

#thmbox("Theorem 1", "Twistor–Conformal Rigidity — twistor_intersection_determines_conformal_metric")[
  Let $g$ be a symmetric bilinear form on $bb(R)^4$ with $g(e_0, e_0) > 0$. Then the following four characterizations are pairwise equivalent:
  (1) $g(v,v) = 0 <=> exists Z != 0, "IsNullTwistor"(Z) and "IsIncident"(0, Z) and "IsIncident"(x(v), Z)$ (real null-twistor line intersection $L_0 inter L_v != emptyset$ in $bb(P N)$);
  (2) $g(v,v) = 0 <=> epsilon_(alpha beta gamma delta) X_(x(v))^(alpha beta) X_0^(gamma delta) = 0$ (Plücker–Klein quadric incidence);
  (3) $g(v,v) = 0 <=> det("vecToSpinorMatrix" v) = 0$;
  (4) $exists! lambda > 0, forall u, v, g(u, v) = lambda eta(u, v)$.
]

== Weyl Scaling, Infinity Twistor, and 1965 vs. 1970

In `WeylAndCCC.lean`, we formalize the trace-free algebraic Weyl decomposition in $n >= 3$ dimensions (`weyl_trace_free`), Friedrich's "two scalings of gravity" @Friedrich1986—weight $0$ for $C^a_(b c d)$ (`weyl_conformal_weight_zero`), weight $+2$ for $C_(a b c d)$, and weight $-1$ for the Friedrich rescaled Weyl tensor $d^a_(b c d) = Omega^(-1) C^a_(b c d)$ (`friedrichRescaledWeyl_weight_neg_one`)—and Tod's reciprocal CCC crossover $hat(Omega) caron(Omega) = -1$ @Tod2015 (`tod_reciprocal_metric_matching`, `flrw_radiation_lambda_crossover_duality`). Auditing both Lorentzian signatures—$(+,-,-,-)$ with $hat(R) = -4 Lambda$, $|nabla Omega|^2 = +Lambda\/3$ and $(-,+,+,+)$ with $hat(R) = +4 Lambda$, $|nabla Omega|^2 = -Lambda\/3$—proves in `scri_causal_trichotomy` that in *both* conventions $scri^+$ is spacelike iff $Lambda > 0$, null iff $Lambda = 0$, and timelike iff $Lambda < 0$.

In `InfinityTwistorGoogly.lean`, we construct the $Lambda$-deformed infinity twistor $I_(alpha beta)(Lambda)$ and dual $I^(alpha beta)(Lambda)$, proving $I_(alpha gamma) I^(beta gamma) = (Lambda\/6) delta_alpha^beta$, $det I_(alpha beta)(Lambda) = (Lambda\/6)^2$ (`det_I_down`), and the polynomial Poisson bracket ${f, g}_Lambda = I^(alpha beta)(Lambda) partial_alpha f partial_beta g$ on $bb(C)[Z^0, Z^1, Z^2, Z^3]$ satisfying skew-symmetry, Leibniz, and the Jacobi identity (`twistorPoisson_jacobi`). Formalization isolates the exact algebraic mechanism of the Googly dichotomy @Penrose2015Palatial: at $Lambda = 0$, every polynomial in $pi_(A')$ is a Casimir (`pi_is_nontrivial_casimir_at_zero`, witnessed by `X 2`), whereas for every $Lambda != 0$, the Poisson center collapses completely to $bb(C)$ (`isPoissonCasimir_ne_zero_iff`) while preserving exact $cal(O)(2)$ graviton Lie closure (`twistorPoisson_O2_closed`) and an affine-linear $Lambda -> 0$ contraction onto the flat fiberwise $w_(1+infinity)$ bracket @AdamoMasonSharma2022 (`twistorPoisson_coeff_contraction`).

In Pillar 2, `RaychaudhuriAndQFC.lean` proves null ($c = 1\/2$) and timelike ($c = 1\/3$) Riccati finite-affine blow-up (`null_raychaudhuri_blowup`, `timelike_raychaudhuri_blowup`) inside a unified `FocusingLaw` interface that also embeds the Quantum Focusing Conjecture ($c = 0$, @Bousso2016QFC). This unification reveals an explicit smooth counterexample ($Theta(lambda) equiv -1$, `qfc_pure_monotonicity_no_blowup`) proving that pure QFC monotonicity $Theta' <= 0$ with $Theta_0 < 0$ never forces finite-affine blow-up without an entropy floor $S_"gen" >= S_"min"$ (`qfc_entropy_floor_affine_bound`, following Wall @Wall2013). `BlackHoleArea.lean` formalizes Christodoulou's irreducible mass identity @Christodoulou1970, Penrose-process extraction @PenroseFloyd1971, Hawking's horizon area monotonicity and $1 - 1\/sqrt(2) approx 29.29\%$ equal-mass merger radiation bound @Hawking1971 @LVK2025Area (`hawking_merger_equal_mass_bound`), and Kerr–Newman Penrose-inequality saturation iff Schwarzschild.

Most incisively, `Penrose1965VsHP1970.lean` formalizes both the global topological contradiction of Penrose (1965) @Penrose1965 (`penrose1965_topological_contradiction`) and the strict 3-witness logical independence of Penrose (1965) and Hawking–Penrose (1970) @HawkingPenrose1970 (`penrose1965_HP1970_strictly_independent`):
(i) `deSitterRiem Λ` ($Lambda > 0$) satisfies NCC while strictly violating SEC (`deSitterRic_satisfiesSEC_iff`: SEC $<=> Lambda <= 0$);
(ii) even at $Lambda = 0$, an explicit non-flat vacuum Petrov type N pp-wave (`ppWaveRiem`, $"Ric" = 0$, $"Riem" != 0$) satisfies *both* NCC and SEC while strictly violating the 1970 Generic Condition (`penrose1965_not_implied_by_HP1970_via_generic`);
(iii) a compact radiation-fluid witness satisfies Hawking–Penrose (1970) while failing Penrose (1965)'s non-compact Cauchy slice hypothesis (`HP1970_not_implied_by_penrose1965`).

// ================== FIGURE 1 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    image("figures/fig1_lambda_triality.svg", width: 100%),
    caption: [The $Lambda$-Triality Unification Theorem (`lambda_triality_unification` and `lambda_gt_zero_unique_ccc_palatial_regime`), unifying conformal infinity $scri^+$ (Pillar 1), the infinity twistor $I_(alpha beta)(Lambda)$ and its Poisson center (Pillar 5), and Penrose (1965) vs. Hawking–Penrose (1970) curvature witnesses (Pillar 2) across $Lambda < 0$, $Lambda = 0$, and $Lambda > 0$.],
  ),
)

== The $Lambda$-Triality Unification Theorem

Bridging the $(+,-,-,-)$ and $(-,+,+,+)$ signatures via `minkowskiInner_eq_neg_minkowskiForm` and `deSitter_ricciScalar_mostlyPlus` ($hat(R) = +4 Lambda$) yields our flagship geometric unification (Figure 1):

#thmbox("Theorem 2", "Λ-Triality Unification — lambda_triality_unification & lambda_gt_zero_unique_ccc_palatial_regime")[
  For any $Lambda in bb(R)$ and either Lorentzian signature, under the conformal $scri^+$ boundary identity:
  - *$Lambda > 0$ (Unique CCC + Palatial + 1965-not-1970):* $scri^+$ is spacelike; $I_(alpha beta)(Lambda)$ is rank-4 non-degenerate symplectic with Poisson center collapsed to $bb(C)$; vacuum `deSitterRiem Λ` satisfies NCC while strictly violating SEC, separating Penrose (1965) from Hawking–Penrose (1970). Moreover, $Lambda > 0$ is the *unique* real regime where $scri^+$ is spacelike *and* $I_(alpha beta)(Lambda)$ is non-degenerate.
  - *$Lambda = 0$ (Flat / Pre-1998 Googly / $w_(1+infinity)$):* $scri^+$ is null; $I_(alpha beta)(0)$ is rank-2 degenerate ($I_(alpha gamma) I^(gamma beta) = 0$) with non-constant $pi_(A')$ Casimirs (`X 2`); vacuum satisfies NCC and SEC, while vacuum pp-waves separate 1965 from 1970 via Generic Condition failure.
  - *$Lambda < 0$ (AdS / Witten String @Witten2004):* $scri^+$ is timelike; $I_(alpha beta)(Lambda)$ remains rank-4 non-degenerate with center $bb(C)$; vacuum satisfies both NCC and SEC.
]

This theorem provides a machine-checked mathematical backdrop for two episodes recounted by Penrose: his Edinburgh debate with Edward Witten over $Lambda < 0$ vs. $Lambda > 0$ (timelike vs. spacelike $scri^+$) and his own post-1998 transition from null-$scri$ ($Lambda = 0$, rank-2 degenerate) Googly approaches to $Lambda > 0$ Palatial Twistor Theory and CCC.

// ================== SECTION 3 ==================
= Three-Tier de Sitter Dirac CCC Obstruction

In CCC, Penrose and Meissner @MeissnerPenrose2025 argue that massive Dirac fermions effectively "scale out" in the remote future near $scri^+$. In `DiracZigZagScaling.lean`, we formalize the coupled 2-spinor zig-zag Weyl–Dirac equations @PenroseRindler1984
$ nabla_(A A') alpha^A = (i m) / sqrt(2) beta_(A'), quad nabla^(A A') beta_(A') = (i m) / sqrt(2) alpha^A $
under conformal rescaling $hat(g)_(a b) = Omega^2 g_(a b)$ with spinor weight $w$ ($hat(alpha)_A = Omega^w alpha_A$). We prove first that universal cancellation of the connection-shift 1-form $Upsilon_(A A') = Omega^(-1) nabla_(A A') Omega$ holds *if and only if* $w = -1$ (`upsilon_weight_characterization`), forced by antisymmetry of $epsilon^(A B)$ (`upsilon_cancellation`). Under this unique weight, the zig-zag Dirac system rescales covariantly (`zigzag_dirac_conformal_rescaling`) with effective conformal mass
$ hat(m) = Omega^(-1) m. $

This algebraic scaling identity forces a sharp asymmetry between the Big Bang and de Sitter future conformal infinity $scri^+$:
- *Big Bang ($a -> 0^+$):* With $Omega_"BB" = a^(-1) -> +infinity$, $hat(m) = m a -> 0$ (`bigBang_conformalMass_tendsto_zero`)—genuine geometric mass vanishing.
- *de Sitter $scri^+$ ($eta -> 0^-$, $a(eta) = -1\/(H eta)$):* With $Omega(eta) = -H eta -> 0^+$, constant physical rest mass $m > 0$ causes *both* the effective conformal mass $hat(m)(eta) = m\/(-H eta) -> +infinity$ (`deSitter_constMass_conformalMass_tendsto_atTop`) *and* the accumulated conformal phase $Delta Phi(epsilon) = integral_(-eta_0)^(-epsilon) hat(m)(eta) d eta = (m\/H) ln(eta_0\/epsilon) -> +infinity$ (`deSitter_constMass_phase_diverges`).

Using Mathlib's `MeasureTheory.intervalIntegral` and `Filter.Tendsto`, formalization resolves the boundary behavior into three exact decay thresholds (Figure 2):

#thmbox("Theorem 3", "Three-Tier de Sitter Dirac Obstruction — DiracZigZagScaling.lean")[
  Let $H > 0$, $c > 0$, $delta > 0$, and $eta_0 > 0$. As $eta -> 0^-$ ($epsilon -> 0^+$):
  1. *Tier 0 & Tier 1 (Diverging Mass and Phase):* For constant $m > 0$ and critical logarithmic decay $m(eta) = c\/|ln(-eta)|$, the exact phase integrals diverge: $Delta Phi_"const" (epsilon) = (m\/H) ln(eta_0\/epsilon) -> +infinity$ and $Delta Phi_log (epsilon) = (c\/H)(ln ln(1\/epsilon) - ln ln(1\/eta_0)) -> +infinity$ (`threshold1_log_decay_phase_diverges`).
  2. *Tier 2 (Intermediate Finite-Phase / Diverging-Mass Regime):* For $m(eta) = c\/|ln(-eta)|^(1+delta)$, the accumulated phase converges to the finite limit $(c\/(H delta)) (ln(1\/eta_0))^(-delta)$ (`threshold2_superlog_decay_phase_converges`), *yet* the effective conformal mass still diverges: $hat(m)(eta) -> +infinity$ (`threshold2_superlog_conformalMass_still_diverges`).
  3. *Tier 3 (Strict Mass Vanishing):* For any $m : bb(R) -> bb(R)$, $hat(m)(eta) -> 0$ as $eta -> 0^-$ *if and only if* $m(eta)\/(-eta) -> 0$ (`threshold3_strict_vanishing_iff_faster_than_omega`), equivalently decay strictly faster than $e^(-H t)$ in cosmic time (`threshold3_cosmic_time_form`).
]

Conformal rescaling of the standard Dirac equation therefore cannot replace physical mass fade-out at $scri^+$ without an additional mass-decay, decoherence, or boundary projection mechanism.

// ================== FIGURE 2 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    image("figures/fig2_ccc_dirac_thresholds.svg", width: 100%),
    caption: [Three-tier de Sitter Dirac conformal mass $hat(m)(eta) = m(eta)\/(-H eta)$ and accumulated phase $Delta Phi(epsilon) = integral_(-eta_0)^(-epsilon) hat(m)(eta) d eta$ as $eta -> 0^-$ ($H = 1$, $eta_0 = e^(-2)$), verified in `DiracZigZagScaling.lean`. Tier 2 ($c\/|ln(-eta)|^(1+delta)$) isolates an intermediate regime with finite total phase yet diverging effective mass; strict vanishing $hat(m) -> 0$ holds iff $m(eta) = o(e^(-H t))$.],
  ),
)

// ================== SECTION 4 ==================
= Objective Reduction, Heating No-Go, and Two Realities

== Diósi–Penrose Self-Energy and $t^3$ Sign-Locking

In `DiosiPenroseSelfEnergy.lean`, we formalize the gravitational self-energy $E_G$ and collapse timescale $tau_"DP" = ℏ \/ E_G$ @Diosi1987 @Diosi1989 @Penrose1996 in Fourier, discrete lattice, continuum field, and uniform-sphere ($R, d$) forms. Across all four representations, Penrose's $1\/(4 pi G)$ and Diósi's $1\/(8 pi G)$ conventions obey the exact identity $E_G^"Penrose" = 2 E_G^"Diósi"$ (`E_G_fourier_penrose_eq_two_mul_diosi`, `tauDP_convention_factor_two`), culminating in the exact Planck-scale identity $tau_"DP" (m_P, ell_P) = t_P$ (`tauDP_planck_eq_planckTime`).

In `EquivalencePrinciplePhase.lean`, we formalize Penrose's (2014) exact 1D equivalence-principle Schrödinger PDE transformation @Penrose2014: multiplying a free-fall solution $psi_F (X, t)$ ($X = x - 1\/2 g t^2$) by $exp(i Phi(x, t)\/ℏ)$ with
$ Phi(x, t) = -m g x t - 1/6 m g^2 t^3 $
maps solutions of $i ℏ partial_t psi_F = -(ℏ^2\/(2m)) partial_X^2 psi_F$ identically onto solutions of $i ℏ partial_t psi_G = (-(ℏ^2\/(2m)) partial_x^2 + m g x) psi_G$ (`lab_schrodinger_iff_free_fall`). Auditing the sign dual revealed an exact sign-locking property (`eqPrinciplePhase_neg_g`): reversing $g |-> -g$ flips the linear term $∓ m g x t$ while locking the cubic term $-1\/6 m g^2 t^3$ strictly negative (sourced by $+(partial_x Phi)^2\/(2m)$). Consequently, superposing two distinct gravitational branches with $g_1^2 != g_2^2$ incurs an irremovable non-stationary cubic relative phase (`deltaPhase_not_separable_stationary`) and linear momentum drift (`momentumBoost_ne_zero`).

== Kleinecke–Shirokov Obstruction and Markovian Heating

Underground X-ray and gamma-ray searches at Gran Sasso @Donadi2021, MAJORANA @MAJORANA2022, and XENONnT @XENONnT2026 tightly constrain spontaneous heating in Markovian gravitational collapse models. In `MarkovianHeatingNoGo.lean`, we formalize Hermitian Lindblad dissipators $cal(D)_L (rho) = -1\/2 [L, [L, rho]]$ ($L = L^dagger$) and prove the exact double-commutator energy-rate identity (`energyRate_eq_sum_double_comm`):
$ (d chevron.l H chevron.r)/(d t) = sum_k gamma_k "Tr"(-1/2 [L_k, [L_k, H]] rho). $
For kinetic energy $H = (1\/(2m)) P^2$ and canonical commutation $[P, L] = -i ℏ G$ with $[G, L] = 0$, we prove $-1\/2 [L, [L, H]] = (ℏ^2\/(2m)) G^2$ (`double_comm_kinetic_eq`). Remarkably, formalizing this canonical identity exposed a sharp Kleinecke–Shirokov finite-dimensional obstruction (`finite_dim_canonical_obstruction`): no nonzero Hermitian matrix $G in M_n (bb(C))$ can satisfy $[P, L] = -i ℏ G$ and $[G, L] = 0$, because
$ "Tr"(G^2) = i/ℏ "Tr"(G [P, L]) = i/ℏ "Tr"([L, G] P) = 0 ==> G = 0. $

`MarkovianHeatingNoGo.lean` therefore establishes the heating no-go theorem cleanly in both regimes:
1. *Infinite-dimensional canonical witness (`weyl_algebra_nonvacuous_witness`):* Over the Weyl algebra `Module.End ℂ (Polynomial ℂ)` with $P = -i ℏ d\/d x$ and $L = X$, $G = I != 0$ satisfies every canonical hypothesis, certifying non-vacuous strictly positive kinetic heating.
2. *Finite-dimensional universal passive heating (`passive_state_heating_pos` & `ring3_spatial_collapse_heating_strict_pos`):* In the energy eigenbasis,
$ (d chevron.l H chevron.r)/(d t) = gamma/2 sum_(i, j) (E_j - E_i)(p_i - p_j) |L_(i j)|^2 >= 0 $
for every passive state ($E_i < E_j => p_j <= p_i$), with strict heating $d chevron.l H chevron.r\/d t > 0$ verified on every ground state and finite-temperature Gibbs state ($p_1 < p_0$) of a 3-site cyclic kinetic ring for any non-constant spatial collapse operator $L = "diag"(f)$.

== Two Realities: EPR-2 vs. GHZ-3 and Hardy-2/Myrvold

In `TwoRealitiesAndEPR.lean`, we formalize Penrose's distinction between Classical Reality and Quantum Reality @Penrose2022Gao @Penrose2026JPCS: no universal single-copy measurement can ascertain an unknown pure state in dimension $d >= 2$ (`no_universal_single_copy_ascertainment_of_two_le`), whereas Einstein's projective confirmation $P_psi |psi chevron.r = |psi chevron.r$ succeeds with unit probability and zero disturbance (`einstein_confirmation_theorem`). On the 2-qubit EPR singlet $|Psi^- chevron.r$, Penrose's past-light-cone single-ray backward propagation from spacelike OR events $M_A, M_B$ produces pure rank-1 rays (purity $1$), reproduces exact Lorentz-order-invariant Born probabilities $1\/4 (1 - a b hat(n)_A dot hat(n)_B)$, and obeys strict no-signaling (`epr_past_light_cone_retrocausal_consistency`, `epr_strict_no_signaling`).

However, `GHZHardyObstruction.lean` proves that this single-ray past-light-cone ontology fails strictly immediately beyond EPR-2:
- *3-party GHZ:* After Alice's measurement, the conditional single-qubit marginals on $B$ and $C$ are maximally mixed $rho_B = rho_C = 1\/2 I_2$ (purity $1\/2 < 1$), precluding any single-qubit pure ray (`ghz_cond_no_single_qubit_pure_ray`), alongside the algebraic $(X, Y)$ GHZ contextuality contradiction (`ghz_no_deterministic_single_wing_assignment`).
- *2-party Hardy / Myrvold @Hardy1992 @Myrvold2002:* Even for two parties in Hardy's non-maximally entangled state $|psi_H chevron.r$, the four exact Hardy probability conditions (`hardy_four_conditions`) forbid any Lorentz-invariant single-wing past-light-cone assignment (`myrvold_lorentz_invariant_single_wing_nogo : LorentzSingleWingHardyModel → False`), whereas upgrading to a joint multi-flash / two-time state restores consistency (`joint_flash_hardy_consistent`, cf. @Tumulka2006).

// ================== FIGURE 3 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    image("figures/fig3_two_realities_boundary.svg", width: 100%),
    caption: [(a) Causal boundary of Penrose's Two-Realities past-light-cone ontology: consistent on 2-party EPR singlets (`TwoRealitiesAndEPR.lean`), strictly obstructed on 3-party GHZ and 2-party Hardy/Myrvold states (`GHZHardyObstruction.lean`), forcing a joint multi-flash upgrade. (b) The CCC–OR Thermodynamic Trilemma (`ccc_collapse_thermodynamic_trilemma`) connecting Markovian heating, single-ray PLC failure, and de Sitter $scri^+$ Dirac divergence.],
  ),
)

Unifying Pillars 1 and 3 produces our third cross-pillar synthesis theorem (Figure 3b):

#thmbox("Theorem 4", "CCC–OR Thermodynamic Trilemma — ccc_collapse_thermodynamic_trilemma")[
  Any consistent completion of Penrose's CCC + Gravitational OR programme is jointly constrained by three machine-checked obstructions: (i) strict heating $d chevron.l H chevron.r \/ d t > 0$ of passive/Gibbs states under Hermitian Markovian spatial collapse (verified universally and on the 3-site cyclic kinetic ring, obstructing cold vacuum approach to $scri^+$); (ii) strict breakdown of single-ray past-light-cone ontology on GHZ-3 and Hardy-2 states (forcing joint-flash / two-time states); and (iii) the three-tier de Sitter $scri^+$ Dirac mass and phase obstruction (forcing $m(eta) = o(e^(-H t))$ for $hat(m) -> 0$).
]

// ================== SECTION 5 ==================
= Metamathematics, Wigner's Friend, and Schurger Neurophysics

== Gödel–Penrose Soundness Hierarchy and Quantifier Shift

In `PenroseSoundnessHierarchy.lean`, we formalize Penrose's _Shadows of the Mind_ @Penrose1994 Stage I halting diagonalization directly over `Nat.Partrec.Code` (`penrose_stage1_diagonal`), abstract Hilbert–Bernays–Löb provability systems (`loeb`, `godel_second_incompleteness`), and the strict four-tier soundness hierarchy
$ "Sound" ⊊ omega"-Consistent" ⊊ Sigma_1"-Sound" ⊊ "Consistent" $
with explicit arithmetic countermodel theories proving every step irreversible (`soundness_hierarchy_chain`, `consistent_not_implies_sigma1Sound`, `sigma1Sound_not_implies_omegaConsistent`, `omegaConsistent_not_implies_sound`), formally separating the _Shadows_ §3.2 conflation of $omega$-consistency and $Sigma_1$-soundness.

Formalizing epistemic provability isolates the exact quantifier boundary of Penrose's Stage II argument: explicit-index (_de re_) mechanistic self-knowledge $exists e_0, K("Sound"(e_0)) and K("Equiv"(e_0))$ yields `False` (`penrose_lindstrom_no_de_re_index`, after Lindström @Lindstrom2001), whereas shifting the existential inside the knowledge modality—Carlson's _de dicto_ $K(exists e, "Sound"(e) and "Equiv"(e))$ @Carlson2000—is formally consistent inside a full S5 Kripke model satisfying T, K, and 4 (`carlson_existential_escape_consistent`).

== Frauchiger–Renner, DP-OR Escape, and Unified Summary

In `FrauchigerRennerOR.lean`, we compute the exact 4-agent Frauchiger–Renner @FrauchigerRenner2018 probability table ($P("ok","ok") = 1\/12$, `fr_quantum_probabilities`) and prove $(Q) and (S) and (C) -> "False"$ (`frauchiger_renner_contradiction`). Parametrizing by the DP-OR threshold $E_G t_"exp" >= ℏ$ isolates a sharp scale split: in the macroscopic regime ($E_G t_"exp" >= ℏ$), DP-OR blocks universal lab unitarity $(Q)$ with an explicit consistent model of $(S) and (C)$ (`dp_or_macroscopic_escape`); in the mesoscopic regime ($E_G t_"exp" < ℏ$), DP-OR does not fire and the contradiction remains open (`dp_or_mesoscopic_open_regime`). Across all scales, Penrose's Two-Realities boundary precludes $Q_"macro" and S_"lab"$ (`two_realities_dp_or_global_consistency`).

#thmbox("Theorem 5", "Epistemic & Physical Impossibility Synthesis — penrose_programme_unified_summary")[
  Both flagship impossibility arguments in Pillars 3 and 4 admit exact kernel-checked pairings between contradiction and escape clause: (A) Gödel–Penrose Stage I diagonalization and Lindström's _de re_ anti-mechanist impossibility (`¬ ∃ e₀, K(Sound e₀) ∧ K(Equiv e₀)`) vs. Carlson's full S5 _de dicto_ existential consistency; and (B) Frauchiger–Renner's `Q ∧ S ∧ C → False` (which persists in the mesoscopic regime $E_G t_"exp" < ℏ$) vs. macroscopic DP-OR threshold escape ($E_G t_"exp" >= ℏ$) and global Two-Realities consistency.
]

== Schurger's Leaky Accumulator Back-Averaging Ramp

Addressing Penrose's discussion of Benjamin Libet's readiness potential and Aaron Schurger's stochastic accumulator model @Schurger2012, `SchurgerAccumulator.lean` proves formally that a zero-drift leaky random walk has identically zero unconditional expectation (`unconditional_mean_zero`), yet conditioning on threshold crossing ${tau = T}$ forces a strictly positive pre-threshold back-averaged ramp (`schurger_multistep_back_averaging_ramp`, witnessed explicitly on 3-step leaky and 5-step multi-path trajectories in `schurger_leaky_witness` and `schurger_multipath_exact_ramp`). Readiness-potential ramps thus emerge purely from threshold-locked stochastic selection without early unconscious commitment or retrocausal physics.

// ================== SECTION 6 ==================
= Trust Audit, Interoperability, and Outlook

*Kernel-Level Audit.* Running `lake build PenroseLean` completes with zero errors across 7,289 Lake jobs. A Lean metaprogram running `Lean.collectAxioms` across all *684* theorem constants in `PenroseLean.*` confirms *0* dependencies on `sorryAx`, *0* custom axioms, and *0* uses of `native_decide`: every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. To reproduce the full build and audit locally:
#block(
  width: 100%,
  fill: rgb("#F8FAFC"),
  stroke: 0.6pt + rgb("#CBD5E1"),
  inset: (x: 6pt, y: 5pt),
  radius: 2pt,
  breakable: false,
)[
  #set text(font: ("DejaVu Sans Mono", "Liberation Mono"), size: 7.0pt, fill: rgb("#1E293B"))
  #set par(leading: 0.42em, justify: false)
  ```
  lake exe cache get && lake build PenroseLean
  #print axioms
    PenroseLean.CrossPillar.lambda_triality_unification
  #print axioms
    PenroseLean.CrossPillar.ccc_collapse_thermodynamic_trilemma
  #print axioms
    PenroseLean.CrossPillar.penrose_programme_unified_summary
  ```
]
Every constant in `PenroseLean.*` reports strictly `[propext, Classical.choice, Quot.sound]`. The full 684-constant `Lean.collectAxioms` audit script and release manifest are included in the repository under `README.md` and `PENROSE_LEAN_REPORT.md`.

*Ecosystem Interoperability.* `PenroseLean` pins `leanprover-community/physlib` (commit `3a61c790`) directly in `lakefile.toml` with a verified `Physlib` Minkowski bridge (`minkowskiForm_eq_physlib`). Abstract interfaces (`HBLSystem`, `EpistemicProvabilitySystem`, `FocusingLaw`, `SpacetimeHypothesesModel`) are engineered for interoperability with `FormalizedFormalLogic/Foundation` @SaitouNoguchi2026, `drdedge/pseudo-riemannian-lean`, `iphysresearch/singularity-theorems-formalization`, and `lioristhmus/projective-twistor-einstein-germs-lean`.

*Scope and Limitations.* To achieve a unified zero-`sorry` cross-pillar synthesis on today's `mathlib4`/`Physlib` stack, several relativistic and differential-geometric components are formulated pointwise/algebraically over $bb(R)^4$, via 1D PDE/ODE analysis, or via abstract causal interfaces rather than full global smooth Lorentzian manifold atlases, and Schurger's accumulator is proved in discrete time rather than continuous Ornstein–Uhlenbeck Itô calculus. Lifting these algebraic and pointwise interfaces onto smooth Lorentzian manifolds and Čech-cohomological Penrose transforms is a natural next step as Lorentzian geometry grows in `Physlib` and `mathlib4`.

*Conclusion.* `PenroseLean` demonstrates that Lean 4 formalization can audit an entire interconnected mathematical-physics programme end to end—isolating exact decay thresholds, exposing finite-dimensional and causal obstructions, and proving cross-pillar unifications with full kernel-level certainty. Table 2 collects all six sharp mathematical-physics refinements alongside their exact Lean 4 theorem anchors.

// ================== TABLE 2 (FULL-WIDTH) ==================
#place(
  top + center,
  scope: "parent",
  float: true,
  figure(
    caption: [Summary of the six sharp mathematical-physics insights and literature refinements surfaced during `PenroseLean` formalization, with exact kernel-verified Lean 4 anchors.],
    kind: table,
    {
      set text(size: 7.4pt)
      set par(leading: 0.46em, justify: false)
      table(
        columns: (auto, 1.05fr, 1.25fr),
        inset: (x: 5pt, y: 3.5pt),
        stroke: (x, y) => if y == 0 { (top: 1.1pt + navy, bottom: 0.8pt + navy) } else if y == 6 { (bottom: 1.1pt + navy) } else { (bottom: 0.25pt + rgb("#E2E8F0")) },
        fill: (_, y) => if y == 0 { lightnavy } else if calc.odd(y) { white } else { rgb("#FAFBFD") },
        align: (left, left, left),
        [*Insight*], [*Physical / Mathematical Refinement*], [*Primary Lean 4 Theorem Anchors*],
        [1. 3-Tier dS Dirac CCC Obstruction], [Sharpens Meissner–Penrose (`arXiv:2503.24263`): $w = -1$ forces $hat(m) = Omega^(-1) m$; Big Bang vanishes while dS $scri^+$ separates into 3 exact decay tiers ($hat(m) -> 0 <=> m = o(e^(-H t))$).], [`upsilon_weight_characterization`, `threshold1_log_decay_phase_diverges`, `threshold2_superlog_decay_phase_converges`, `threshold3_strict_vanishing_iff_faster_than_omega`],
        [2. Two-Realities PLC Boundary], [Single-ray past-light-cone ontology holds on 2-party EPR singlets (purity 1, no-signaling) but fails strictly on GHZ-3 (purity $1\/2$) and Hardy-2/Myrvold, forcing joint-flash states.], [`epr_past_light_cone_retrocausal_consistency`, `ghz_cond_no_single_qubit_pure_ray`, `myrvold_lorentz_invariant_single_wing_nogo`, `joint_flash_hardy_consistent`],
        [3. Kleinecke–Shirokov vs. Weyl Heating], [No nonzero Hermitian $G in M_n (bb(C))$ solves $[P,L] = -i ℏ G$, $[G,L]=0$ ($"Tr"(G^2)=0$); separates infinite-dim Weyl kinetic witness from finite-dim passive & 3-site ring heating.], [`finite_dim_canonical_obstruction`, `weyl_algebra_nonvacuous_witness`, `passive_state_heating_pos`, `ring3_spatial_collapse_heating_strict_pos`],
        [4. $Lambda$-Triality Unification], [Across both Lorentzian signatures, $Lambda > 0$ is the unique regime with spacelike $scri^+$ and rank-4 symplectic $I_(alpha beta)(Lambda)$ (center $bb(C)$), separating Penrose 1965 from HP 1970.], [`lambda_triality_unification`, `lambda_gt_zero_unique_ccc_palatial_regime`, `isPoissonCasimir_ne_zero_iff`, `penrose1965_HP1970_strictly_independent`],
        [5. $t^3$ Sign-Locking & Factor-of-2 DP], [Flipping $g |-> -g$ in Penrose (2014) flips $-m g x t$ while locking $-1\/6 m g^2 t^3 < 0$; reconciles Penrose $1\/(4 pi G)$ and Diósi $1\/(8 pi G)$ by an exact factor of 2 across 4 forms.], [`lab_schrodinger_iff_free_fall`, `eqPrinciplePhase_neg_g`, `deltaPhase_not_separable_stationary`, `E_G_fourier_penrose_eq_two_mul_diosi`, `tauDP_planck_eq_planckTime`],
        [6. Gödel–Lindström vs. Carlson S5], [Strict 4-tier soundness chain isolates Lindström _de re_ impossibility from Carlson S5 _de dicto_ consistency; paired with Frauchiger–Renner macroscopic DP-OR escape.], [`soundness_hierarchy_chain`, `penrose_lindstrom_no_de_re_index`, `carlson_existential_escape_consistent`, `dp_or_macroscopic_escape`, `penrose_programme_unified_summary`],
      )
    },
  ),
)

// ================== REFERENCES ==================
#set heading(numbering: none)
#show heading.where(level: 1): it => {
  v(0.7em, weak: true)
  block(below: 0.45em, {
    set text(size: 10.8pt, weight: "bold", fill: navy)
    it.body
    v(-0.25em)
    line(length: 100%, stroke: 0.6pt + rgb("#CBD5E1"))
  })
}
#show "w_{1+\\infty}": $w_(1+infinity)$
#set text(size: 8.1pt)
#set par(leading: 0.48em, spacing: 0.5em)
#bibliography("references.bib", title: "References", style: "ieee")
