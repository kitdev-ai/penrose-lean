import Mathlib.Computability.PartrecCode
import Mathlib.Tactic

/-!
# Gödel–Penrose Soundness Hierarchy, Löb Obstruction, Lindström & Carlson Separation

This module formalizes the exact metamathematical boundary of Penrose's Gödelian argument
(*The Emperor's New Mind* 1989; *Shadows of the Mind* 1994 §§2.5–2.6, §3.2) with ZERO
custom axioms and ZERO `sorry`s:

1. **Penrose Stage I Diagonalization (*Shadows* §2.5) over `Mathlib.Computability.PartrecCode`:**
   For any sound computable non-halting verifier `A : Nat.Partrec.Code`
   (`A(k, n)↓ → C_k(n)↑`), we explicitly construct the diagonal code `diagCode A` with
   index `a := (diagCode A).encodeCode` and prove:
   - `A` cannot halt on `(a, a)` (cannot certify that `C_a(a)` diverges);
   - Yet `C_a(a)` indeed diverges (proved directly from the soundness of `A`).
2. **Hilbert–Bernays–Löb (HBL) Provability Algebra, Löb's Theorem & Gödel II:**
   From `D1`, `D2`, `D3`, propositional modus ponens (`K`, `S`), and the diagonal fixed-point
   lemma, we prove **Löb's Theorem** (`Prv (□φ → φ) → Prv φ`) and **Gödel's Second
   Incompleteness Theorem** (`Consistent T → ¬ Prv (□⊥ → ⊥)`).
3. **Strict Soundness Hierarchy (`Sound → ωConsistent → Σ₁Sound → Consistent`):**
   We formalize all four levels over a stratified arithmetic sentence language and construct
   explicit countermodel theories witnessing that **every implication is strictly irreversible**.
4. **Lindström (2001) Impossibility & Carlson (2000) Quantifier-Shift Separation:**
   - **Explicit-Index Contradiction:** No factive epistemic agent with Gödel reflection can
     simultaneously know `Sound(e₀)` and `K ↔ Prov(e₀)` for a fixed index `e₀` (`→ False`).
   - **Carlson's Existential Escape:** We construct an explicit 2-world S5 Kripke epistemic
     model satisfying facticity, deductive closure, positive introspection, AND de dicto
     mechanistic self-knowledge `K(∃ e, Sound(e) ∧ (K ↔ Prov e))`, while strictly refuting
     de re explicit-index knowledge `∃ e, K(Sound(e) ∧ (K ↔ Prov e))`.
-/

namespace PenroseLean.Godel

/-! ### Part 1: Penrose Stage I Diagonalization (*Shadows of the Mind* §2.5) -/

/-- `Halts k n` means the `k`-th partial recursive program `C_k` halts on input `n`. -/
def Halts (k n : ℕ) : Prop :=
  ((Nat.Partrec.Code.ofNatCode k).eval n).Dom

/-- A computable non-halting verifier `A` is **sound** if whenever `A` halts on
`Nat.pair k n`, the computation `C_k(n)` genuinely diverges (`¬ Halts k n`). -/
def IsSoundNonHaltingVerifier (A : Nat.Partrec.Code) : Prop :=
  ∀ k n : ℕ, (A.eval (Nat.pair k n)).Dom → ¬ Halts k n

/-- Penrose's explicit diagonal code `C_a(n) := A(n, n)` built constructively from `A`. -/
def penroseDiagCode (A : Nat.Partrec.Code) : Nat.Partrec.Code :=
  Nat.Partrec.Code.comp A (Nat.Partrec.Code.pair Nat.Partrec.Code.id Nat.Partrec.Code.id)

lemma eval_penroseDiagCode (A : Nat.Partrec.Code) (n : ℕ) :
    (penroseDiagCode A).eval n = A.eval (Nat.pair n n) := by
  have h1 : (Nat.Partrec.Code.pair Nat.Partrec.Code.id Nat.Partrec.Code.id).eval n =
      Part.some (Nat.pair n n) := by
    simp [Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_id, Seq.seq]
  rw [penroseDiagCode, Nat.Partrec.Code.eval]
  dsimp only
  rw [h1]
  ext y
  simp [Bind.bind, Part.bind]

lemma ofNatCode_encodeCode (c : Nat.Partrec.Code) :
    Nat.Partrec.Code.ofNatCode c.encodeCode = c := by
  rw [← Nat.Partrec.Code.encodeCode_eq, ← Nat.Partrec.Code.ofNatCode_eq]
  exact Denumerable.ofNat_encode c

/-- **Penrose Stage I Diagonal Theorem (*Shadows of the Mind* §2.5):**
If `A` is a sound computable non-halting verifier, then for the diagonal index
`a := (penroseDiagCode A).encodeCode`:
1. `A` fails to certify that `C_a(a)` diverges (`¬ (A.eval (Nat.pair a a)).Dom`);
2. Yet `C_a(a)` genuinely diverges (`¬ Halts a a`), directly entailed by `A`'s soundness. -/
theorem penrose_stage1_diagonal (A : Nat.Partrec.Code)
    (hsound : IsSoundNonHaltingVerifier A) :
    let a := (penroseDiagCode A).encodeCode
    ¬ (A.eval (Nat.pair a a)).Dom ∧ ¬ Halts a a := by
  dsimp only
  set a := (penroseDiagCode A).encodeCode
  have heq : ((Nat.Partrec.Code.ofNatCode a).eval a) = A.eval (Nat.pair a a) := by
    rw [ofNatCode_encodeCode, eval_penroseDiagCode]
  have hnotA : ¬ (A.eval (Nat.pair a a)).Dom := by
    intro hdom
    have hnotH : ¬ Halts a a := hsound a a hdom
    apply hnotH
    unfold Halts
    rw [heq]
    exact hdom
  have hnotH : ¬ Halts a a := by
    unfold Halts
    rw [heq]
    exact hnotA
  exact ⟨hnotA, hnotH⟩

/-- Corollary: no computable algorithm can be both sound and complete for non-halting. -/
theorem no_sound_complete_nonhalting_verifier (A : Nat.Partrec.Code)
    (hsound : IsSoundNonHaltingVerifier A) :
    ¬ (∀ k n : ℕ, ¬ Halts k n → (A.eval (Nat.pair k n)).Dom) := by
  intro hcomp
  have ⟨hnotA, hnotH⟩ := penrose_stage1_diagonal A hsound
  exact hnotA (hcomp _ _ hnotH)

/-! ### Part 2: Hilbert–Bernays–Löb Provability Algebra, Löb's Theorem & Gödel II -/

/-- Abstract Hilbert–Bernays–Löb (HBL) provability system with intuitionistic implication
(`K`, `S`, `MP`), the three HBL derivability conditions (`D1`, `D2`, `D3`), and the
diagonal fixed-point property for `□x → φ`. -/
structure HBLSystem where
  Form : Type
  bot : Form
  imp : Form → Form → Form
  box : Form → Form
  Prv : Form → Prop
  mp : ∀ {φ ψ}, Prv (imp φ ψ) → Prv φ → Prv ψ
  k_ax : ∀ {φ ψ}, Prv (imp φ (imp ψ φ))
  s_ax : ∀ {φ ψ χ}, Prv (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  D1 : ∀ {φ}, Prv φ → Prv (box φ)
  D2 : ∀ {φ ψ}, Prv (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  D3 : ∀ {φ}, Prv (imp (box φ) (box (box φ)))
  diagonal : ∀ φ : Form, ∃ ψ : Form,
    Prv (imp ψ (imp (box ψ) φ)) ∧ Prv (imp (imp (box ψ) φ) ψ)

namespace HBLSystem

lemma imp_refl (S : HBLSystem) (φ : S.Form) : S.Prv (S.imp φ φ) :=
  S.mp (S.mp S.s_ax (S.k_ax (φ := φ) (ψ := S.imp φ φ))) (S.k_ax (φ := φ) (ψ := φ))

lemma imp_trans (S : HBLSystem) {φ ψ χ : S.Form}
    (h1 : S.Prv (S.imp φ ψ)) (h2 : S.Prv (S.imp ψ χ)) : S.Prv (S.imp φ χ) :=
  S.mp (S.mp S.s_ax (S.mp S.k_ax h2)) h1

/-- **Löb's Theorem (1955):** In any HBL provability system, if `T ⊢ (□φ → φ)`, then `T ⊢ φ`. -/
theorem loeb (S : HBLSystem) {φ : S.Form} (h : S.Prv (S.imp (S.box φ) φ)) : S.Prv φ := by
  rcases S.diagonal φ with ⟨ψ, hfwd, hbwd⟩
  have h1 : S.Prv (S.box (S.imp ψ (S.imp (S.box ψ) φ))) := S.D1 hfwd
  have h2 : S.Prv (S.imp (S.box ψ) (S.box (S.imp (S.box ψ) φ))) := S.mp S.D2 h1
  have h3 : S.Prv (S.imp (S.box ψ) (S.imp (S.box (S.box ψ)) (S.box φ))) :=
    S.imp_trans h2 S.D2
  have h4 : S.Prv (S.imp (S.box ψ) (S.box φ)) :=
    S.mp (S.mp S.s_ax h3) S.D3
  have h5 : S.Prv (S.imp (S.box ψ) φ) := S.imp_trans h4 h
  have hψ : S.Prv ψ := S.mp hbwd h5
  exact S.mp h5 (S.D1 hψ)

/-- **Gödel's Second Incompleteness Theorem:** A consistent HBL system (`¬ Prv ⊥`)
cannot prove its own consistency statement `Con(T) := (□⊥ → ⊥)`. -/
theorem godel_second_incompleteness (S : HBLSystem) (hcon : ¬ S.Prv S.bot) :
    ¬ S.Prv (S.imp (S.box S.bot) S.bot) :=
  fun h => hcon (S.loeb h)

/-- **Löb's Obstruction to Internal Soundness Reflection:**
No HBL system can prove local reflection `(□φ → φ)` for any sentence `φ` it does not
already prove. -/
theorem no_internal_reflection_of_unprovable (S : HBLSystem) {φ : S.Form}
    (hunprov : ¬ S.Prv φ) : ¬ S.Prv (S.imp (S.box φ) φ) :=
  fun h => hunprov (S.loeb h)

end HBLSystem

/-! ### Part 3: Strict Soundness Hierarchy (`Sound → ωConsistent → Σ₁Sound → Consistent`) -/

/-- Stratified arithmetic sentence language distinguishing `⊥`, `Δ₀`, `Σ₁`, `Π₁`,
existential quantification over sentences, and negation. -/
inductive ArithSent where
  | bot : ArithSent
  | delta0 (P : Prop) : ArithSent
  | sigma1 (P : ℕ → Prop) : ArithSent
  | pi1 (P : ℕ → Prop) : ArithSent
  | exists1 (φ : ℕ → ArithSent) : ArithSent
  | neg (φ : ArithSent) : ArithSent

/-- Standard truth in `ℕ` for `ArithSent`. -/
def ArithSent.trueInN : ArithSent → Prop
  | .bot => False
  | .delta0 P => P
  | .sigma1 P => ∃ n : ℕ, P n
  | .pi1 P => ∀ n : ℕ, P n
  | .exists1 φ => ∃ n : ℕ, (φ n).trueInN
  | .neg φ => ¬ φ.trueInN

/-- An arithmetic theory over `ArithSent` satisfying basic `Δ₀`-completeness and
structural links between `⊥`, `Σ₁`, and `exists1`. -/
structure ArithTheory where
  Prv : ArithSent → Prop
  delta0_complete : ∀ P : Prop, P → Prv (.delta0 P)
  delta0_neg_complete : ∀ P : Prop, ¬ P → Prv (.neg (.delta0 P))
  sigma1_to_exists : ∀ P : ℕ → Prop,
    Prv (.sigma1 P) → Prv (.exists1 (fun n => .delta0 (P n)))
  bot_to_false_sigma1 : Prv .bot → Prv (.sigma1 (fun _ => False))

/-- Consistency: `T ⊬ ⊥`. -/
def ArithTheory.Consistent (T : ArithTheory) : Prop :=
  ¬ T.Prv .bot

/-- `Σ₁`-Soundness (1-consistency): every provable `Σ₁` sentence is true in `ℕ`. -/
def ArithTheory.Sigma1Sound (T : ArithTheory) : Prop :=
  ∀ P : ℕ → Prop, T.Prv (.sigma1 P) → ∃ n : ℕ, P n

/-- `ω`-Consistency: if `T ⊢ ¬φ(n)` for every standard `n : ℕ`, then `T ⊬ ∃ x, φ(x)`. -/
def ArithTheory.OmegaConsistent (T : ArithTheory) : Prop :=
  ∀ φ : ℕ → ArithSent, (∀ n : ℕ, T.Prv (.neg (φ n))) → ¬ T.Prv (.exists1 φ)

/-- Full semantic soundness: every provable sentence is true in `ℕ`. -/
def ArithTheory.Sound (T : ArithTheory) : Prop :=
  ∀ φ : ArithSent, T.Prv φ → φ.trueInN

/-- Implication 1: `Sound T → OmegaConsistent T`. -/
theorem ArithTheory.Sound.omegaConsistent {T : ArithTheory} (h : T.Sound) :
    T.OmegaConsistent := by
  intro φ hall hex
  rcases h (.exists1 φ) hex with ⟨n, hn⟩
  have hneg : ¬ (φ n).trueInN := h (.neg (φ n)) (hall n)
  exact hneg hn

/-- Implication 2: `OmegaConsistent T → Sigma1Sound T`. -/
theorem ArithTheory.OmegaConsistent.sigma1Sound {T : ArithTheory} (h : T.OmegaConsistent) :
    T.Sigma1Sound := by
  intro P hprv
  by_contra hnot
  push Not at hnot
  have hall : ∀ n : ℕ, T.Prv (.neg (.delta0 (P n))) :=
    fun n => T.delta0_neg_complete (P n) (hnot n)
  exact h (fun n => .delta0 (P n)) hall (T.sigma1_to_exists P hprv)

/-- Implication 3: `Sigma1Sound T → Consistent T`. -/
theorem ArithTheory.Sigma1Sound.consistent {T : ArithTheory} (h : T.Sigma1Sound) :
    T.Consistent := by
  intro hbot
  rcases h (fun _ => False) (T.bot_to_false_sigma1 hbot) with ⟨_, hf⟩
  exact hf

/-- Full hierarchy chain: `Sound → ωConsistent → Σ₁Sound → Consistent`. -/
theorem soundness_hierarchy_chain (T : ArithTheory) :
    (T.Sound → T.OmegaConsistent) ∧
    (T.OmegaConsistent → T.Sigma1Sound) ∧
    (T.Sigma1Sound → T.Consistent) :=
  ⟨ArithTheory.Sound.omegaConsistent,
   ArithTheory.OmegaConsistent.sigma1Sound,
   ArithTheory.Sigma1Sound.consistent⟩

/-- **Strict Separation Witness 1 (`Consistent` does NOT imply `Σ₁`-Sound):**
Models `PA + ¬Con(PA)`: consistent, `Δ₀`-complete, yet proves the false `Σ₁` sentence
`∃ n, False`. -/
theorem consistent_not_implies_sigma1Sound :
    ∃ T : ArithTheory, T.Consistent ∧ ¬ T.Sigma1Sound := by
  let T : ArithTheory := {
    Prv := fun φ => φ.trueInN ∨ φ = .sigma1 (fun _ => False) ∨
      φ = .exists1 (fun _ => .delta0 False)
    delta0_complete := fun _ hP => Or.inl hP
    delta0_neg_complete := fun _ hnP => Or.inl hnP
    sigma1_to_exists := by
      intro P h
      rcases h with htrue | hsig | hex
      · exact Or.inl htrue
      · cases hsig
        exact Or.inr (Or.inr rfl)
      · cases hex
    bot_to_false_sigma1 := fun _ => Or.inr (Or.inl rfl)
  }
  refine ⟨T, ?_, ?_⟩
  · intro hbot
    rcases hbot with hf | h1 | h2
    · exact hf
    · cases h1
    · cases h2
  · intro hs1
    rcases hs1 (fun _ => False) (Or.inr (Or.inl rfl)) with ⟨_, hf⟩
    exact hf

/-- **Strict Separation Witness 2 (`Σ₁`-Sound does NOT imply `ω`-Consistent):**
Proves all true sentences plus the false `Σ₂` sentence `∃ n, (∀ k, False)`, while remaining
100% `Σ₁`-sound (exposing the *Shadows of the Mind* §3.2 conflation). -/
theorem sigma1Sound_not_implies_omegaConsistent :
    ∃ T : ArithTheory, T.Sigma1Sound ∧ ¬ T.OmegaConsistent := by
  let T : ArithTheory := {
    Prv := fun φ => φ.trueInN ∨ φ = .exists1 (fun _ => .pi1 (fun _ => False))
    delta0_complete := fun _ hP => Or.inl hP
    delta0_neg_complete := fun _ hnP => Or.inl hnP
    sigma1_to_exists := by
      intro P h
      rcases h with htrue | hEq
      · exact Or.inl htrue
      · cases hEq
    bot_to_false_sigma1 := by
      intro h
      rcases h with hf | hEq
      · exact False.elim hf
      · cases hEq
  }
  refine ⟨T, ?_, ?_⟩
  · intro P hprv
    rcases hprv with htrue | hEq
    · exact htrue
    · cases hEq
  · intro homega
    have hall : ∀ n : ℕ, T.Prv (.neg (.pi1 (fun _ => False))) := by
      intro _
      left
      intro hpi
      exact hpi 0
    exact homega (fun _ => .pi1 (fun _ => False)) hall (Or.inr rfl)

/-- **Strict Separation Witness 3 (`ω`-Consistent does NOT imply `Sound`):**
An incomplete theory proving all `Δ₀` truths/refutations, all true `Σ₁` sentences, AND
a single false unrefuted existential sentence `∃ n, ¬(∀ k, True)` without refuting its
instances — hence `ω`-consistent yet semantically unsound! -/
theorem omegaConsistent_not_implies_sound :
    ∃ T : ArithTheory, T.OmegaConsistent ∧ ¬ T.Sound := by
  let PrvT : ArithSent → Prop := fun φ =>
    φ = .exists1 (fun _ => .neg (.pi1 (fun _ => True))) ∨
    (∃ P : Prop, φ = .delta0 P ∧ P) ∨
    (∃ P : Prop, φ = .neg (.delta0 P) ∧ ¬ P) ∨
    (∃ P : ℕ → Prop, φ = .sigma1 P ∧ ∃ n, P n) ∨
    (∃ P : ℕ → Prop, φ = .exists1 (fun n => .delta0 (P n)) ∧ ∃ n, P n)
  let T : ArithTheory := {
    Prv := PrvT
    delta0_complete := fun P hP => Or.inr (Or.inl ⟨P, rfl, hP⟩)
    delta0_neg_complete := fun P hnP => Or.inr (Or.inr (Or.inl ⟨P, rfl, hnP⟩))
    sigma1_to_exists := by
      intro P h
      rcases h with h0 | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ | ⟨Q, h3, hQ⟩ | ⟨_, h4, _⟩
      · cases h0
      · cases h1
      · cases h2
      · cases h3
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨P, rfl, hQ⟩)))
      · cases h4
    bot_to_false_sigma1 := by
      intro h
      rcases h with h0 | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨_, h4, _⟩ <;> cases ‹_ = _›
  }
  refine ⟨T, ?_, ?_⟩
  · intro φ hall hex
    have hneg0 : PrvT (.neg (φ 0)) := hall 0
    have hφ0_delta : ∃ P : Prop, φ 0 = .delta0 P := by
      rcases hneg0 with h0 | ⟨_, h1, _⟩ | ⟨P, h2, _⟩ | ⟨_, h3, _⟩ | ⟨_, h4, _⟩
      · cases h0
      · cases h1
      · injection h2 with h2'
        exact ⟨P, h2'⟩
      · cases h3
      · cases h4
    rcases hex with h0 | ⟨_, h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h3, _⟩ | ⟨P, h4, ⟨n, hPn⟩⟩
    · injection h0 with hfun
      have h0eq : φ 0 = .neg (.pi1 (fun _ => True)) := congr_fun hfun 0
      rcases hφ0_delta with ⟨_, hcontra⟩
      rw [h0eq] at hcontra
      cases hcontra
    · cases h1
    · cases h2
    · cases h3
    · injection h4 with hfun
      have hneq : φ n = .delta0 (P n) := congr_fun hfun n
      have hnegn : PrvT (.neg (.delta0 (P n))) := by
        rw [← hneq]
        exact hall n
      rcases hnegn with h0 | ⟨_, h1, _⟩ | ⟨Q, h2, hnQ⟩ | ⟨_, h3, _⟩ | ⟨_, h4, _⟩
      · cases h0
      · cases h1
      · injection h2 with h2'
        injection h2' with hPQ
        rw [← hPQ] at hnQ
        exact hnQ hPn
      · cases h3
      · cases h4
  · intro hsound
    have htrue := hsound (.exists1 (fun _ => .neg (.pi1 (fun _ => True)))) (Or.inl rfl)
    rcases htrue with ⟨_, hnot⟩
    exact hnot (fun _ => trivial)

/-! ### Part 4: Lindström (2001) Impossibility & Carlson (2000) Quantifier-Shift Separation -/

/-- Epistemic provability interface modeling an idealized mathematician `K` alongside
an indexed family of r.e. formal systems `Prov e`. -/
structure EpistemicProvabilitySystem where
  Form : Type
  TrueInN : Form → Prop
  Prov : ℕ → Form → Prop
  K : Form → Prop
  SoundStmt : ℕ → Form
  EquivStmt : ℕ → Form
  GodelSent : ℕ → Form
  /-- Facticity (T): everything known by `K` is true in `ℕ`. -/
  facticity : ∀ φ, K φ → TrueInN φ
  /-- Semantic meaning of `SoundStmt e`. -/
  soundStmt_spec : ∀ e, TrueInN (SoundStmt e) → ∀ φ, Prov e φ → TrueInN φ
  /-- Semantic meaning of `EquivStmt e` ("I am extensionally identical to system `e`"). -/
  equivStmt_spec : ∀ e, TrueInN (EquivStmt e) → ∀ φ, K φ ↔ Prov e φ
  /-- Penrose/Gödel reflection: knowing system `e` is sound entails knowing its Gödel sentence. -/
  godel_reflection : ∀ e, K (SoundStmt e) → K (GodelSent e)
  /-- Gödel incompleteness: no sound system `e` proves its own Gödel sentence `GodelSent e`. -/
  godel_unprovable_of_sound :
    ∀ e, (∀ φ, Prov e φ → TrueInN φ) → ¬ Prov e (GodelSent e)

/-- **Penrose–Lindström (2001) Explicit-Index Impossibility Theorem:**
No factive epistemic agent with Gödel reflection can know, for a fixed explicit index `e₀`,
both that `e₀` is sound (`K (SoundStmt e₀)`) and that its own knowledge coincides with `e₀`
(`K (EquivStmt e₀)`). -/
theorem penrose_lindstrom_explicit_index_impossibility (E : EpistemicProvabilitySystem)
    (e₀ : ℕ) (hKsound : E.K (E.SoundStmt e₀)) (hKequiv : E.K (E.EquivStmt e₀)) :
    False := by
  have hsound : ∀ φ, E.Prov e₀ φ → E.TrueInN φ :=
    E.soundStmt_spec e₀ (E.facticity _ hKsound)
  have hequiv : ∀ φ, E.K φ ↔ E.Prov e₀ φ :=
    E.equivStmt_spec e₀ (E.facticity _ hKequiv)
  have hKgodel : E.K (E.GodelSent e₀) := E.godel_reflection e₀ hKsound
  have hProvGodel : E.Prov e₀ (E.GodelSent e₀) := (hequiv (E.GodelSent e₀)).mp hKgodel
  exact E.godel_unprovable_of_sound e₀ hsound hProvGodel

/-- De re explicit-index self-knowledge is strictly impossible. -/
theorem penrose_lindstrom_no_de_re_index (E : EpistemicProvabilitySystem) :
    ¬ ∃ e₀ : ℕ, E.K (E.SoundStmt e₀) ∧ E.K (E.EquivStmt e₀) := by
  rintro ⟨e₀, hs, he⟩
  exact penrose_lindstrom_explicit_index_impossibility E e₀ hs he

/-! #### Carlson (2000) Quantifier-Shift Separation: Explicit S5 Kripke Consistency Model -/

/-- Two-world S5 epistemic model (`W = Fin 2`, universal accessibility `R _ _ = True`):
- Epistemic propositions are predicates `φ : Fin 2 → Prop`;
- `carlsonK w φ` means `∀ w' : Fin 2, φ w'` (full S5 knowledge);
- At world `w`, machine index `e = w.val` is sound and extensionally equal to `carlsonK w`,
  while every other index `e ≠ w.val` is inconsistent (`Prov = True`). -/
def carlsonK (_w : Fin 2) (φ : Fin 2 → Prop) : Prop :=
  ∀ w' : Fin 2, φ w'

/-- Indexed provability predicate in the Carlson 2-world model. -/
def carlsonProv (w : Fin 2) (e : ℕ) (φ : Fin 2 → Prop) : Prop :=
  if e = w.val then (∀ w' : Fin 2, φ w') else True

/-- World-relative soundness of machine index `e` at world `w`. -/
def carlsonSound (w : Fin 2) (e : ℕ) : Prop :=
  ∀ φ : Fin 2 → Prop, carlsonProv w e φ → φ w

/-- World-relative extensional identity between `K` and `Prov e` at world `w`. -/
def carlsonEquiv (w : Fin 2) (e : ℕ) : Prop :=
  ∀ φ : Fin 2 → Prop, carlsonK w φ ↔ carlsonProv w e φ

/-- **Carlson (2000) Quantifier-Shift Consistency Witness:**
In the 2-world S5 Kripke model (at actual world `w₀ = 0`):
1. `K` satisfies **Facticity (T)**: `K w φ → φ w`;
2. `K` satisfies **Deductive Closure (K)**: `K w (φ → ψ) → K w φ → K w ψ`;
3. `K` satisfies **Positive Introspection (4)**: `K w φ → K w (K φ)`;
4. **De Dicto Existential Self-Knowledge IS CONSISTENT AND TRUE:**
   `K w₀ (fun w => ∃ e, carlsonSound w e ∧ carlsonEquiv w e)` — the agent knows *that*
   it is some sound machine;
5. **De Re Explicit-Index Self-Knowledge FAILS:**
   `¬ ∃ e, K w₀ (fun w => carlsonSound w e ∧ carlsonEquiv w e)` — the agent does NOT
   know *which* index `e` it is! -/
theorem carlson_existential_escape_consistent :
    (∀ w φ, carlsonK w φ → φ w) ∧
    (∀ w φ ψ, carlsonK w (fun u => φ u → ψ u) → carlsonK w φ → carlsonK w ψ) ∧
    (∀ w φ, carlsonK w φ → carlsonK w (fun u => carlsonK u φ)) ∧
    carlsonK 0 (fun w => ∃ e : ℕ, carlsonSound w e ∧ carlsonEquiv w e) ∧
    ¬ ∃ e : ℕ, carlsonK 0 (fun w => carlsonSound w e ∧ carlsonEquiv w e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Facticity (T)
    intro w φ hK
    exact hK w
  · -- Deductive Closure (K)
    intro _ φ ψ hImp hφ w'
    exact hImp w' (hφ w')
  · -- Positive Introspection (4)
    intro _ φ hK _ w''
    exact hK w''
  · -- De dicto: K (∃ e, Sound e ∧ Equiv e) holds!
    intro w'
    refine ⟨w'.val, ?_, ?_⟩
    · intro φ hprv
      simp only [carlsonProv, ↓reduceIte] at hprv
      exact hprv w'
    · intro φ
      simp [carlsonK, carlsonProv]
  · -- De re: ¬ ∃ e, K (Sound e ∧ Equiv e)
    rintro ⟨e, hK⟩
    by_cases he0 : e = 0
    · subst he0
      have h1 := (hK 1).1 (fun _ => False)
      simp [carlsonProv] at h1
    · have h0 := (hK 0).1 (fun _ => False)
      simp [carlsonProv, he0] at h0

end PenroseLean.Godel
