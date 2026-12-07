module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko A. Rodriguez, "The Gremlin Graph
   Traversal Machine and Language", arXiv:1508.03843v1, https://arxiv.org/abs/1508.03843v1, DOI:
   https://doi.org/10.1145/2815072.2815073. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Automata.DPDA.Basic
public import CslibFrontier.Computability.Languages.DeterministicContextFree
public import Mathlib.Computability.DFA
public import PaperLib.Computability.Automata.PushdownAutomata
public import Papers.arxiv_1508_03843.TuringComplete

/-!
# Minimal Gremlin Machine Hierarchy: Finite-State (Regular) and Pushdown (Context-Free)

This module formalizes the minimal machine hierarchy table in Section 6 of Marko A. Rodriguez,
*The Gremlin Graph Traversal Machine and Language* (`arXiv:1508.03843v1`, `main.tex:526-535`):

* **FiniteState (`Ψ \ {property, in}` ↔ Regular Languages, `main.tex:530`)**: Read-only
  forward-only Gremlin traversals (`ReadOnlyForwardStep`) simulate any Mathlib `DFA`
  (`gremlin_simulates_dfa`), and any finite-sack `MinimalProgram` with `ReadOnlyForwardStep`
  body (`NoSymbolAfterOut` and bounded forward stride) recognizes a `Language.IsRegular` language
  directly under `MinimalProgram.step` and `StateTransition.eval` (`finiteStateGremlin_isRegular`,
  and `finiteStateGremlin_isRegular_of_finiteSym` for finite alphabets).
* **Pushdown (`Ψ \ {in}` with stack-valued sack `U_ς`, `main.tex:531`)**: One-way (`in()`-free)
  Gremlin machines (`OneWayStep`, `compileDPDA`) simulate any `Cslib.Automata.DPDA` via
  `MinimalProgram.step` (`gremlin_simulates_dpda`, `gremlin_recognizes_dcfl`), and branching
  one-way Gremlin machines (`OneWayForkStep`, `compilePDA`) simulate any finitely branching
  `Language.PushdownAutomaton` (`gremlin_simulates_pda`), capturing every
  `Language.IsContextFree` language over a finite alphabet (`gremlin_recognizes_cfl`).
-/

public section

namespace Papers.arxiv_1508_03843

private theorem relatesInSteps_succ_head_iff_aux {α : Type*} {r : α → α → Prop} {a c : α} {n : ℕ} :
    Relation.RelatesInSteps r a c (n + 1) ↔ ∃ b, r a b ∧ Relation.RelatesInSteps r b c n := by
  constructor
  · intro h; induction n generalizing c with
    | zero => cases h with | tail _ _ _ h0 hs => cases h0; exact ⟨c, hs, .refl c⟩
    | succ n ih => cases h with
      | tail _ _ _ hp hs => obtain ⟨b, hab, hbm⟩ := ih hp; exact ⟨b, hab, .tail _ _ _ _ hbm hs⟩
  · rintro ⟨b, hab, hbc⟩; exact .head _ _ _ _ hab hbc

/-! ## Finite-State Gremlin Machines (`Ψ \ {property, in}`) and Regular Languages -/

/-- Read-only forward-only Gremlin step (`Ψ \ {property, in}`, `main.tex:530`): permits reading
vertex symbols, reading/writing the sack, branching, and moving right (`out()`), forbidding both
`property()` and `in()`. -/
inductive ReadOnlyForwardStep (Q Sym : Type*)
  | writeSack : Q → ReadOnlyForwardStep Q Sym
  | outStep : ReadOnlyForwardStep Q Sym
  | chooseSymbol : (Option Sym → ReadOnlyForwardStep Q Sym) → ReadOnlyForwardStep Q Sym
  | chooseSack : (Q → ReadOnlyForwardStep Q Sym) → ReadOnlyForwardStep Q Sym
  | seq : ReadOnlyForwardStep Q Sym → ReadOnlyForwardStep Q Sym → ReadOnlyForwardStep Q Sym

/-- Embed any read-only forward-only step into `MinimalStep`, witnessing that it uses neither
`propertySymbol` nor `inStep`. -/
@[expose] def ReadOnlyForwardStep.toMinimal {Q Sym : Type*} :
    ReadOnlyForwardStep Q Sym → MinimalStep Q (Option Sym)
  | .writeSack q => .writeSack q
  | .outStep => .outStep
  | .chooseSymbol br => .chooseSymbol fun a ↦ (br a).toMinimal
  | .chooseSack br => .chooseSack fun q ↦ (br q).toMinimal
  | .seq s₁ s₂ => .seq s₁.toMinimal s₂.toMinimal

/-- Encode an input word `w : List Sym` as a read-only line graph (`some w[i]` on
`0 ≤ i < w.length` and end-marker `none` elsewhere). -/
@[expose] def wordTape {Sym : Type*} (w : List Sym) : ℤ → Option Sym
  | .ofNat n => w[n]?
  | .negSucc _ => none

/-- Compile any Mathlib `DFA Sym σ` into a read-only forward-only Gremlin program (using neither
`property()` nor `in()`, `main.tex:530`). -/
@[expose] def compileDFA {Sym σ : Type*} (M : DFA Sym σ) :
    MinimalProgram (σ × Bool) (Option Sym) where
  body :=
    (ReadOnlyForwardStep.chooseSymbol fun sym? ↦
      ReadOnlyForwardStep.chooseSack fun ⟨q, _⟩ ↦
        match sym? with
        | none => .writeSack (q, true)
        | some a => .seq (.writeSack (M.step q a, false)) .outStep).toMinimal
  haltPred st := st.2

/-- Initial Gremlin configuration for simulating `M : DFA Sym σ` on input word `w`. -/
@[expose] def initDFAGremlin {Sym σ : Type*} (M : DFA Sym σ) (w : List Sym) :
    MinimalMachineCfg ℤ ℤ (σ × Bool) (Option Sym) where
  graph := tapeLineGraph (wordTape w)
  traversers := [Traverser.init 0 (some ()) (M.start, false)]

private theorem compileDFA_eval_steps_rem {Sym σ : Type*} (M : DFA Sym σ) (w : List Sym) :
    ∀ (r k : ℕ), k + r = w.length → ∀ (t : Traverser ℤ Unit Unit (σ × Bool)),
      t.loc = (k : ℤ) → t.sack = (M.eval (w.take k), false) →
      ∃ t_f,
        Relation.RelatesInSteps (fun a b ↦ b ∈ (compileDFA M).step lineOut lineIn a)
          ⟨tapeLineGraph (wordTape w), [t]⟩ ⟨tapeLineGraph (wordTape w), [t_f]⟩ (r + 1) ∧
        (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t_f]⟩ = none ∧
        t_f.sack = (M.eval w, true) := by
  intro r
  induction r with
  | zero =>
    intro k hk t hloc hsack
    have hkw : k = w.length := by omega
    subst hkw
    have hnone : wordTape w (w.length : ℤ) = none := by simp [wordTape]
    refine ⟨t.incLoops.withSack (M.eval w, true), ?_, ?_, rfl⟩
    · refine .head _ _ _ _ ?_ (.refl _)
      rw [Option.mem_def, MinimalProgram.step_singleton_of_not_halt _ _ _ _ _
        (by simp [compileDFA, hsack])]
      have hloc' : t.incLoops.loc = (w.length : ℤ) := hloc
      have hsack' : t.incLoops.sack = (M.eval (w.take w.length), false) := hsack
      simp only [compileDFA, ReadOnlyForwardStep.toMinimal, MinimalStep.evalOne_chooseSymbol,
        vertexProp_tapeLineGraph, hloc', hnone, MinimalStep.evalOne_chooseSack, hsack',
        List.take_length, MinimalStep.evalOne_writeSack]
    · exact MinimalProgram.step_singleton_of_halt _ _ _ _ _ (by simp [compileDFA])
  | succ r ih =>
    intro k hk t hloc hsack; have hlt : k < w.length := by omega
    have hget : wordTape w (k : ℤ) = some w[k] := by simp [wordTape, List.getElem?_eq_getElem hlt]
    let t₁ := (t.incLoops.withSack (M.step (M.eval (w.take k)) w[k], false)).moveTo ((k : ℤ) + 1)
    have hstep1 :
        (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t]⟩ =
        some ⟨tapeLineGraph (wordTape w), [t₁]⟩ := by
      rw [MinimalProgram.step_singleton_of_not_halt _ _ _ _ _ (by simp [compileDFA, hsack])]
      have hloc' : t.incLoops.loc = (k : ℤ) := hloc
      have hsack' : t.incLoops.sack = (M.eval (w.take k), false) := hsack
      simp only [compileDFA, ReadOnlyForwardStep.toMinimal, MinimalStep.evalOne_chooseSymbol,
        vertexProp_tapeLineGraph, hloc', hget, MinimalStep.evalOne_chooseSack, hsack',
        MinimalStep.evalOne_seq, MinimalStep.evalOne_writeSack, statefulFlatMap_cons,
        statefulFlatMap_nil, List.append_nil, MinimalStep.evalOne_outStep, lineOut_apply]
      have hloc'' :
          (t.incLoops.withSack (M.step (M.eval (w.take k)) w[k], false)).loc = (k : ℤ) := hloc
      rw [hloc'']; rfl
    have hsack₁ : t₁.sack = (M.eval (w.take (k + 1)), false) := by
      rw [List.take_succ_eq_append_getElem hlt, DFA.eval_append_singleton]; rfl
    obtain ⟨t_f, hrest, hstop, hsack_f⟩ := ih (k + 1) (by omega) t₁ (by simp [t₁]) hsack₁
    exact ⟨t_f, .head _ _ _ _ (Option.mem_def.mpr hstep1) hrest, hstop, hsack_f⟩

/-- **Finite-State Gremlin = Regular Languages (Forward, `main.tex:530`)**: Every Mathlib
`DFA Sym σ` is simulated by the read-only forward-only Gremlin machine `compileDFA M` (without
`property()` or `in()`), halting in `w.length + 1` steps with final state `M.eval w`. -/
theorem gremlin_simulates_dfa {Sym σ : Type*} (M : DFA Sym σ) (w : List Sym) :
    ∃ t_f,
      Relation.RelatesInSteps (fun a b ↦ b ∈ (compileDFA M).step lineOut lineIn a)
        (initDFAGremlin M w) ⟨tapeLineGraph (wordTape w), [t_f]⟩ (w.length + 1) ∧
      (compileDFA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t_f]⟩ = none ∧
      (t_f.sack.1 ∈ M.accept ↔ w ∈ M.accepts) := by
  obtain ⟨t_f, hrel, hstop, hsack⟩ :=
    compileDFA_eval_steps_rem M w w.length 0 (Nat.zero_add _)
      (Traverser.init 0 (some ()) (M.start, false)) rfl rfl
  exact ⟨t_f, hrel, hstop, by rw [hsack, DFA.mem_accepts]⟩

/-- Predicate asserting that a `ReadOnlyForwardStep` contains no `outStep`. -/
@[expose] def ReadOnlyForwardStep.HasNoOut {Q Sym : Type*} :
    ReadOnlyForwardStep Q Sym → Prop
  | .writeSack _ => True
  | .outStep => False
  | .chooseSymbol br => ∀ a, HasNoOut (br a)
  | .chooseSack br => ∀ q, HasNoOut (br q)
  | .seq s₁ s₂ => HasNoOut s₁ ∧ HasNoOut s₂

/-- Predicate asserting that a `ReadOnlyForwardStep` contains no `chooseSymbol`. -/
@[expose] def ReadOnlyForwardStep.HasNoChooseSymbol {Q Sym : Type*} :
    ReadOnlyForwardStep Q Sym → Prop
  | .writeSack _ => True
  | .outStep => True
  | .chooseSymbol _ => False
  | .chooseSack br => ∀ q, HasNoChooseSymbol (br q)
  | .seq s₁ s₂ => HasNoChooseSymbol s₁ ∧ HasNoChooseSymbol s₂

/-- Predicate asserting that within one `MinimalProgram` iteration of `s`, no `chooseSymbol` reads
the vertex symbol after an `outStep` has already moved the traverser forward. -/
@[expose] def ReadOnlyForwardStep.NoSymbolAfterOut {Q Sym : Type*} :
    ReadOnlyForwardStep Q Sym → Prop
  | .writeSack _ => True
  | .outStep => True
  | .chooseSymbol br => ∀ a, NoSymbolAfterOut (br a)
  | .chooseSack br => ∀ q, NoSymbolAfterOut (br q)
  | .seq s₁ s₂ =>
    NoSymbolAfterOut s₁ ∧ (HasNoChooseSymbol s₂ ∨ (HasNoOut s₁ ∧ NoSymbolAfterOut s₂))

/-- Pure local state/offset summary `(nextSack, forwardShift)` of a `ReadOnlyForwardStep`. -/
@[expose] def ReadOnlyForwardStep.stepLocal {Q Sym : Type*} :
    ReadOnlyForwardStep Q Sym → Option Sym → Q → Q × ℕ
  | .writeSack q', _, _ => (q', 0)
  | .outStep, _, q => (q, 1)
  | .chooseSymbol br, sym?, q => (br sym?).stepLocal sym? q
  | .chooseSack br, sym?, q => (br q).stepLocal sym? q
  | .seq s₁ s₂, sym?, q =>
    let r₁ := s₁.stepLocal sym? q
    let r₂ := s₂.stepLocal sym? r₁.1
    (r₂.1, r₁.2 + r₂.2)

private theorem ReadOnlyForwardStep.stepLocal_eq_of_hasNoChooseSymbol {Q Sym : Type*}
    {s : ReadOnlyForwardStep Q Sym} (h : s.HasNoChooseSymbol)
    (a b : Option Sym) (q : Q) : s.stepLocal a q = s.stepLocal b q := by
  induction s generalizing q with
  | writeSack _ | outStep => rfl
  | chooseSymbol => simp [HasNoChooseSymbol] at h
  | chooseSack br ih => exact ih q (h q) q
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases h with ⟨h₁, h₂⟩; dsimp [stepLocal]; rw [ih₁ h₁ q, ih₂ h₂ (s₁.stepLocal b q).1]

private theorem ReadOnlyForwardStep.shift_eq_zero_of_hasNoOut {Q Sym : Type*}
    {s : ReadOnlyForwardStep Q Sym} (h : s.HasNoOut)
    (a : Option Sym) (q : Q) : (s.stepLocal a q).2 = 0 := by
  induction s generalizing q with
  | writeSack _ => rfl
  | outStep => simp [HasNoOut] at h
  | chooseSymbol br ih => exact ih a (h a) q
  | chooseSack br ih => exact ih q (h q) q
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases h with ⟨h₁, h₂⟩; dsimp [stepLocal]; rw [ih₁ h₁ q, ih₂ h₂ (s₁.stepLocal a q).1]

private theorem ReadOnlyForwardStep.evalOne_eq_of_hasNoChooseSymbol {Q Sym : Type*}
    {s : ReadOnlyForwardStep Q Sym} (h : s.HasNoChooseSymbol)
    (G : PropertyGraph ℤ ℤ Unit (Option Sym)) (t : Traverser ℤ Unit Unit Q) :
    ∃ t', s.toMinimal.evalOne lineOut lineIn G t = (G, [t']) ∧
      t'.loc = t.loc + ((s.stepLocal none t.sack).2 : ℤ) ∧
      t'.sack = (s.stepLocal none t.sack).1 := by
  induction s generalizing t with
  | writeSack q' => exact ⟨t.withSack q', rfl, by simp [stepLocal], rfl⟩
  | outStep =>
    exact ⟨t.moveTo (t.loc + 1), by simp [toMinimal, lineOut_apply], by simp [stepLocal], rfl⟩
  | chooseSymbol => simp [HasNoChooseSymbol] at h
  | chooseSack br ih => simpa [toMinimal, stepLocal] using ih t.sack (h t.sack) t
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases h with ⟨h₁, h₂⟩
    obtain ⟨t₁, hev₁, hloc₁, hsack₁⟩ := ih₁ h₁ t
    obtain ⟨t₂, hev₂, hloc₂, hsack₂⟩ := ih₂ h₂ t₁
    refine ⟨t₂, ?_, ?_, ?_⟩
    · simp only [toMinimal, MinimalStep.evalOne_seq, hev₁, statefulFlatMap_cons,
        statefulFlatMap_nil, List.append_nil, hev₂]
    · simp only [stepLocal, Nat.cast_add]; rw [hloc₂, hloc₁, hsack₁, add_assoc]
    · simp only [stepLocal]; rw [hsack₂, hsack₁]

private theorem ReadOnlyForwardStep.evalOne_eq_of_noSymbolAfterOut {Q Sym : Type*}
    {s : ReadOnlyForwardStep Q Sym} (h : s.NoSymbolAfterOut)
    (f : ℤ → Option Sym) (t : Traverser ℤ Unit Unit Q) :
    ∃ t', s.toMinimal.evalOne lineOut lineIn (tapeLineGraph f) t = (tapeLineGraph f, [t']) ∧
      t'.loc = t.loc + ((s.stepLocal (f t.loc) t.sack).2 : ℤ) ∧
      t'.sack = (s.stepLocal (f t.loc) t.sack).1 := by
  induction s generalizing t with
  | writeSack q' => exact ⟨t.withSack q', rfl, by simp [stepLocal], rfl⟩
  | outStep =>
    exact ⟨t.moveTo (t.loc + 1), by simp [toMinimal, lineOut_apply], by simp [stepLocal], rfl⟩
  | chooseSymbol br ih => simpa [toMinimal, stepLocal] using ih (f t.loc) (h (f t.loc)) t
  | chooseSack br ih => simpa [toMinimal, stepLocal] using ih t.sack (h t.sack) t
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases h with ⟨h₁, h₂ | ⟨hnoOut₁, h₂⟩⟩
    · obtain ⟨t₁, hev₁, hloc₁, hsack₁⟩ := ih₁ h₁ t
      obtain ⟨t₂, hev₂, hloc₂, hsack₂⟩ :=
        ReadOnlyForwardStep.evalOne_eq_of_hasNoChooseSymbol h₂ (tapeLineGraph f) t₁
      have hlocEq := ReadOnlyForwardStep.stepLocal_eq_of_hasNoChooseSymbol h₂ none (f t.loc)
        (s₁.stepLocal (f t.loc) t.sack).1
      refine ⟨t₂, ?_, ?_, ?_⟩
      · simp only [toMinimal, MinimalStep.evalOne_seq, hev₁, statefulFlatMap_cons,
          statefulFlatMap_nil, List.append_nil, hev₂]
      · simp only [stepLocal, Nat.cast_add]; rw [hloc₂, hloc₁, hsack₁, hlocEq, add_assoc]
      · simp only [stepLocal]; rw [hsack₂, hsack₁, hlocEq]
    · obtain ⟨t₁, hev₁, hloc₁, hsack₁⟩ := ih₁ h₁ t
      have hshift : (s₁.stepLocal (f t.loc) t.sack).2 = 0 :=
        ReadOnlyForwardStep.shift_eq_zero_of_hasNoOut hnoOut₁ (f t.loc) t.sack
      have ht₁loc : t₁.loc = t.loc := by rw [hloc₁, hshift]; simp
      obtain ⟨t₂, hev₂, hloc₂, hsack₂⟩ := ih₂ h₂ t₁
      refine ⟨t₂, ?_, ?_, ?_⟩
      · simp only [toMinimal, MinimalStep.evalOne_seq, hev₁, statefulFlatMap_cons,
          statefulFlatMap_nil, List.append_nil, hev₂]
      · simp only [stepLocal, hshift, zero_add]; rw [hloc₂, ht₁loc, hsack₁]
      · simp only [stepLocal]; rw [hsack₂, ht₁loc, hsack₁]

private theorem wordTape_of_le {Sym : Type*} (w : List Sym) {pos : ℕ} (h : w.length ≤ pos) :
    wordTape w (pos : ℤ) = none := by
  change w[pos]? = none; exact List.getElem?_eq_none h

private theorem finiteStateGremlin_step_iff {Sym Q : Type*}
    (prog : MinimalProgram Q (Option Sym)) (rof : ReadOnlyForwardStep Q Sym)
    (hbody : prog.body = rof.toMinimal) (hnoSym : rof.NoSymbolAfterOut)
    (w : List Sym) (q₀ : Q) (accept : Set Q) :
    let nextCfg : Q × ℕ → Option (Q × ℕ) := fun (q, pos) ↦
      if prog.haltPred q then none
      else
        let r := rof.stepLocal (wordTape w (pos : ℤ)) q
        some (r.1, pos + r.2)
    (∃ g_f t_f,
      g_f ∈ StateTransition.eval (prog.step lineOut lineIn)
        ⟨tapeLineGraph (wordTape w), [Traverser.init 0 (some ()) q₀]⟩ ∧
      g_f.traversers = [t_f] ∧ t_f.sack ∈ accept) ↔
    (∃ q_f pos_f,
      (q_f, pos_f) ∈ StateTransition.eval nextCfg (q₀, 0) ∧ q_f ∈ accept) := by
  intro nextCfg
  have hsingle : ∀ (t : Traverser ℤ Unit Unit Q) (pos : ℕ), t.loc = (pos : ℤ) →
      (prog.step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t]⟩ = none ↔
        nextCfg (t.sack, pos) = none) ∧
      (∀ q' pos', nextCfg (t.sack, pos) = some (q', pos') →
        ∃ t', prog.step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t]⟩ =
          some ⟨tapeLineGraph (wordTape w), [t']⟩ ∧ t'.loc = (pos' : ℤ) ∧ t'.sack = q') := by
    intro t pos hloc
    by_cases hhalt : prog.haltPred t.sack = true
    · constructor
      · rw [MinimalProgram.step_singleton_of_halt _ _ _ _ _ hhalt]; simp [nextCfg, hhalt]
      · simp [nextCfg, hhalt]
    · have hhaltF : prog.haltPred t.sack = false := Bool.eq_false_iff.mpr hhalt
      obtain ⟨t', hev', hloc', hsack'⟩ :=
        ReadOnlyForwardStep.evalOne_eq_of_noSymbolAfterOut hnoSym (wordTape w) t.incLoops
      have hstepEq :
          prog.step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t]⟩ =
          some ⟨tapeLineGraph (wordTape w), [t']⟩ := by
        rw [MinimalProgram.step_singleton_of_not_halt _ _ _ _ _ hhaltF, hbody, hev']
      constructor
      · constructor
        · intro hnone; rw [hstepEq] at hnone; cases hnone
        · intro hnone; simp [nextCfg, hhaltF] at hnone
      · intro q' pos' hsome
        simp only [nextCfg, hhaltF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at hsome
        rcases hsome with ⟨hq', hpos'⟩
        have hincLoc : t.incLoops.loc = (pos : ℤ) := hloc
        have hincSack : t.incLoops.sack = t.sack := rfl
        refine ⟨t', hstepEq, ?_, ?_⟩
        · rw [hloc', hincLoc, hincSack, ← hpos', Nat.cast_add]
        · rw [hsack', hincLoc, hincSack, hq']
  have hreach_iff : ∀ (n : ℕ) (t : Traverser ℤ Unit Unit Q) (pos : ℕ), t.loc = (pos : ℤ) →
      ((∃ g_f t_f,
        Relation.RelatesInSteps (fun a b ↦ b ∈ prog.step lineOut lineIn a)
          ⟨tapeLineGraph (wordTape w), [t]⟩ g_f n ∧
        prog.step lineOut lineIn g_f = none ∧
        g_f.traversers = [t_f] ∧ t_f.sack ∈ accept) ↔
      (∃ q_f pos_f,
        Relation.RelatesInSteps (fun a b ↦ b ∈ nextCfg a) (t.sack, pos) (q_f, pos_f) n ∧
        nextCfg (q_f, pos_f) = none ∧ q_f ∈ accept)) := by
    intro n
    induction n with
    | zero =>
      intro t pos hloc
      obtain ⟨hnone, _⟩ := hsingle t pos hloc
      constructor
      · rintro ⟨g_f, t_f, hrel, hstop, htrav, hacc⟩
        cases hrel; simp only [List.cons.injEq, and_true] at htrav; subst htrav
        exact ⟨t.sack, pos, Relation.RelatesInSteps.refl _, hnone.mp hstop, hacc⟩
      · rintro ⟨q_f, pos_f, hrel, hstop, hacc⟩
        cases hrel
        exact ⟨⟨tapeLineGraph (wordTape w), [t]⟩, t, Relation.RelatesInSteps.refl _,
          hnone.mpr hstop, rfl, hacc⟩
    | succ n ih =>
      intro t pos hloc
      obtain ⟨_, hsome⟩ := hsingle t pos hloc
      constructor
      · rintro ⟨g_f, t_f, hrel, hstop, htrav, hacc⟩
        obtain ⟨g₁, hg₁, hrest⟩ := relatesInSteps_succ_head_iff_aux.mp hrel
        have hnh : prog.haltPred t.sack = false := Bool.eq_false_iff.mpr fun hh ↦ by
          rw [Option.mem_def, MinimalProgram.step_singleton_of_halt _ _ _ _ _ hh] at hg₁; cases hg₁
        obtain ⟨q', pos', hnq⟩ : ∃ q' pos', nextCfg (t.sack, pos) = some (q', pos') :=
          ⟨(rof.stepLocal (wordTape w (pos : ℤ)) t.sack).1,
            pos + (rof.stepLocal (wordTape w (pos : ℤ)) t.sack).2, by simp [nextCfg, hnh]⟩
        obtain ⟨t', hstep', hloc', hsack'⟩ := hsome q' pos' hnq
        rw [Option.mem_def, hstep', Option.some.injEq] at hg₁; subst hg₁
        obtain ⟨q_f, pos_f, hrest', hstop', hacc'⟩ :=
          (ih t' pos' hloc').mp ⟨g_f, t_f, hrest, hstop, htrav, hacc⟩
        rw [hsack'] at hrest'
        exact ⟨q_f, pos_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hnq) hrest',
          hstop', hacc'⟩
      · rintro ⟨q_f, pos_f, hrel, hstop, hacc⟩
        obtain ⟨⟨q', pos'⟩, hnq, hrest⟩ := relatesInSteps_succ_head_iff_aux.mp hrel
        rw [Option.mem_def] at hnq
        obtain ⟨t', hstep', hloc', hsack'⟩ := hsome q' pos' hnq
        have hrest' :
            Relation.RelatesInSteps (fun a b ↦ b ∈ nextCfg a) (t'.sack, pos') (q_f, pos_f) n := by
          rwa [hsack']
        obtain ⟨g_f, t_f, hGrest, hGstop, hGtrav, hGacc⟩ :=
          (ih t' pos' hloc').mpr ⟨q_f, pos_f, hrest', hstop, hacc⟩
        exact ⟨g_f, t_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hstep') hGrest,
          hGstop, hGtrav, hGacc⟩
  simp only [StateTransition.mem_eval, StateTransition.Reaches]
  constructor
  · rintro ⟨g_f, t_f, ⟨hreach, hstop⟩, htrav, hacc⟩
    obtain ⟨n, hn⟩ := hreach.relatesInSteps
    obtain ⟨q_f, pos_f, hMrel, hMstop, hMacc⟩ :=
      (hreach_iff n (Traverser.init 0 (some ()) q₀) 0 rfl).mp ⟨g_f, t_f, hn, hstop, htrav, hacc⟩
    exact ⟨q_f, pos_f, ⟨hMrel.reflTransGen, hMstop⟩, hMacc⟩
  · rintro ⟨q_f, pos_f, ⟨hreach, hstop⟩, hacc⟩
    obtain ⟨n, hn⟩ := hreach.relatesInSteps
    obtain ⟨g_f, t_f, hGrel, hGstop, hGtrav, hGacc⟩ :=
      (hreach_iff n (Traverser.init 0 (some ()) q₀) 0 rfl).mpr ⟨q_f, pos_f, hn, hstop, hacc⟩
    exact ⟨g_f, t_f, ⟨hGrel.reflTransGen, hGstop⟩, hGtrav, hGacc⟩

private theorem deterministic_eval_unique {α : Type*} (f : α → Option α)
    {a b₁ b₂ : α} (hb₁ : b₁ ∈ StateTransition.eval f a) (hb₂ : b₂ ∈ StateTransition.eval f a) :
    b₁ = b₂ := by
  simp only [StateTransition.mem_eval, StateTransition.Reaches] at hb₁ hb₂
  obtain ⟨n₁, hn₁⟩ := hb₁.1.relatesInSteps; obtain ⟨n₂, hn₂⟩ := hb₂.1.relatesInSteps
  suffices hdet : ∀ (n₁ n₂ : ℕ) (x : α),
      Relation.RelatesInSteps (fun u v ↦ v ∈ f u) x b₁ n₁ → f b₁ = none →
      Relation.RelatesInSteps (fun u v ↦ v ∈ f u) x b₂ n₂ → f b₂ = none →
      b₁ = b₂ from hdet n₁ n₂ a hn₁ hb₁.2 hn₂ hb₂.2
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ x hx₁ hf₁ hx₂ _; cases hx₁
    cases n₂ with
    | zero => cases hx₂; rfl
    | succ n₂ =>
      obtain ⟨_, hy, _⟩ := relatesInSteps_succ_head_iff_aux.mp hx₂
      rw [Option.mem_def, hf₁] at hy; cases hy
  | succ n₁ ih =>
    intro n₂ x hx₁ hf₁ hx₂ hf₂
    obtain ⟨y₁, hy₁, hr₁⟩ := relatesInSteps_succ_head_iff_aux.mp hx₁
    cases n₂ with
    | zero => cases hx₂; rw [Option.mem_def, hf₂] at hy₁; cases hy₁
    | succ n₂ =>
      obtain ⟨y₂, hy₂, hr₂⟩ := relatesInSteps_succ_head_iff_aux.mp hx₂
      rw [Option.mem_def] at hy₁ hy₂; have hy := Option.some.inj (hy₁.symm.trans hy₂); subst hy
      exact ih n₂ y₁ hr₁ hf₁ hr₂ hf₂

private theorem minimal_pigeonhole_of_iterate {Q : Type*} [Fintype Q]
    (step : Q → Q) (stop : Q → Bool) (q₀ : Q)
    (hex : ∃ m, stop (step^[m] q₀) = true) :
    ∃ m < Fintype.card Q, stop (step^[m] q₀) = true ∧
      ∀ j < m, stop (step^[j] q₀) = false := by
  classical
  let m := Nat.find hex
  have hm_spec : stop (step^[m] q₀) = true := Nat.find_spec hex
  have hm_min : ∀ j < m, stop (step^[j] q₀) = false := fun j hj ↦
    Bool.eq_false_iff.mpr (Nat.find_min hex (m := j) hj)
  have hlt_contra : ∀ i j, i < m + 1 → j < m + 1 → i < j →
      step^[i] q₀ = step^[j] q₀ → False := by
    intro i j hi hj hlt hij
    have hperiod : step^[i + (m - j)] q₀ = step^[m] q₀ := by
      have h1 : step^[i + (m - j)] q₀ = (step^[m - j]) (step^[i] q₀) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
      have h2 : step^[m] q₀ = (step^[m - j]) (step^[j] q₀) := by
        have hadd : m = (m - j) + j := by omega
        conv_lhs => rw [hadd, Function.iterate_add_apply]
      rw [h1, h2, hij]
    have hfalse := hm_min (i + (m - j)) (by omega)
    rw [hperiod, hm_spec] at hfalse; cases hfalse
  have hinj : Function.Injective (fun i : Fin (m + 1) ↦ step^[i.1] q₀) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij; dsimp only at hij; ext
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_contra i j hi hj hlt)
    · rfl
    · exact absurd hij.symm (hlt_contra j i hj hi hgt)
  have hcard : m + 1 ≤ Fintype.card Q := by simpa using Fintype.card_le_of_injective _ hinj
  exact ⟨m, by omega, hm_spec, hm_min⟩

private noncomputable def runAtSym {Sym Q : Type*}
    (prog : MinimalProgram Q (Option Sym)) (rof : ReadOnlyForwardStep Q Sym)
    (accept : Set Q) [DecidablePred (· ∈ accept)] (sym : Option Sym) :
    ℕ → Q → Option (Unit ⊕ (Q × ℕ))
  | 0, _ => none
  | k + 1, q =>
    if prog.haltPred q then
      if q ∈ accept then some (Sum.inl ()) else none
    else
      let r := rof.stepLocal sym q
      if r.2 = 0 then runAtSym prog rof accept sym k r.1
      else some (Sum.inr (r.1, r.2 - 1))

private noncomputable def haltsAcceptAtNone {Sym Q : Type*}
    (prog : MinimalProgram Q (Option Sym)) (rof : ReadOnlyForwardStep Q Sym)
    (accept : Set Q) [DecidablePred (· ∈ accept)] : ℕ → Q → Bool
  | 0, _ => false
  | k + 1, q =>
    if prog.haltPred q then decide (q ∈ accept)
    else haltsAcceptAtNone prog rof accept k (rof.stepLocal none q).1

/-- **Finite-State Gremlin = Regular Languages (Converse, `main.tex:530`)**: Any finite-sack
`MinimalProgram` whose body is a `ReadOnlyForwardStep` (`Ψ \ {property, in}`) with
`NoSymbolAfterOut` and bounded forward stride recognizes a `Language.IsRegular` language under
`MinimalProgram.step` and `StateTransition.eval`. -/
theorem finiteStateGremlin_isRegular {Sym Q : Type*} [Finite Q]
    (q₀ : Q) (accept : Set Q) (prog : MinimalProgram Q (Option Sym))
    (rof : ReadOnlyForwardStep Q Sym)
    (hbody : prog.body = rof.toMinimal)
    (hnoSym : rof.NoSymbolAfterOut)
    (hbound : ∃ B : ℕ, ∀ sym q, (rof.stepLocal sym q).2 ≤ B) :
    Language.IsRegular {w : List Sym |
      ∃ g_f t_f,
        g_f ∈ StateTransition.eval (prog.step lineOut lineIn)
          ⟨tapeLineGraph (wordTape w), [Traverser.init 0 (some ()) q₀]⟩ ∧
        g_f.traversers = [t_f] ∧
        t_f.sack ∈ accept} := by
  classical
  rcases hbound with ⟨B, hB⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let N := Fintype.card Q
  let e : Q ≃ Fin N := Fintype.equivFin Q
  let DFAState := Option (Unit ⊕ (Fin N × Fin (B + 1)))
  let M : DFA Sym DFAState :=
    { start := some (Sum.inr (e q₀, ⟨0, Nat.succ_pos B⟩))
      accept := { st | match st with
        | none => False
        | some (Sum.inl ()) => True
        | some (Sum.inr (qi, _)) => haltsAcceptAtNone prog rof accept N (e.symm qi) = true }
      step := fun st a ↦
        match st with
        | none => none
        | some (Sum.inl ()) => some (Sum.inl ())
        | some (Sum.inr (qi, ⟨skip, hskip⟩)) =>
          if skip = 0 then
            match runAtSym prog rof accept (some a) N (e.symm qi) with
            | none => none
            | some (Sum.inl ()) => some (Sum.inl ())
            | some (Sum.inr (q', d')) =>
              if hd : d' < B + 1 then some (Sum.inr (e q', ⟨d', hd⟩)) else none
          else some (Sum.inr (qi, ⟨skip - 1, by omega⟩)) }
  refine ⟨DFAState, inferInstance, M, ?_⟩
  ext w
  let nextCfg : Q × ℕ → Option (Q × ℕ) := fun (q, pos) ↦
    if prog.haltPred q then none
    else
      let r := rof.stepLocal (wordTape w (pos : ℤ)) q
      some (r.1, pos + r.2)
  let AcceptsFrom : Q × ℕ → Prop := fun st ↦
    ∃ q_f pos_f, (q_f, pos_f) ∈ StateTransition.eval nextCfg st ∧ q_f ∈ accept
  have acceptsFrom_step : ∀ {c₁ c₂ : Q × ℕ},
      nextCfg c₁ = some c₂ → (AcceptsFrom c₁ ↔ AcceptsFrom c₂) := by
    intro c₁ c₂ hstep
    constructor
    · rintro ⟨q_f, pos_f, heval, hacc⟩
      simp only [StateTransition.mem_eval, StateTransition.Reaches] at heval
      cases Relation.ReflTransGen.cases_head heval.1 with
      | inl heq =>
        have hstop' : nextCfg c₁ = none := by rw [← heq] at heval; exact heval.2
        rw [hstep] at hstop'; cases hstop'
      | inr hrest =>
        rcases hrest with ⟨cm, hcm, htail⟩
        rw [Option.mem_def, hstep, Option.some.injEq] at hcm; subst hcm
        exact ⟨q_f, pos_f, StateTransition.mem_eval.mpr ⟨htail, heval.2⟩, hacc⟩
    · rintro ⟨q_f, pos_f, heval, hacc⟩
      simp only [StateTransition.mem_eval, StateTransition.Reaches] at heval
      exact ⟨q_f, pos_f, StateTransition.mem_eval.mpr
        ⟨Relation.ReflTransGen.head (Option.mem_def.mpr hstep) heval.1, heval.2⟩, hacc⟩
  have hrunAtSym_lt_B : ∀ k sym q q' d',
      runAtSym prog rof accept sym k q = some (Sum.inr (q', d')) → d' < B + 1 := by
    intro k
    induction k with
    | zero => intro sym q q' d' h; simp [runAtSym] at h
    | succ k ih =>
      intro sym q q' d' h; dsimp only [runAtSym] at h
      by_cases hh : prog.haltPred q = true
      · simp only [hh, ↓reduceIte] at h
        by_cases hacc : q ∈ accept <;> simp [hacc] at h
      · have hhF : prog.haltPred q = false := Bool.eq_false_iff.mpr hh
        simp only [hhF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h0 : (rof.stepLocal sym q).2 = 0
        · simp only [h0, ↓reduceIte] at h; exact ih sym _ q' d' h
        · simp only [h0, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
          have hle := hB sym q; omega
  have hhaltsNone_iff : ∀ q pos, w.length ≤ pos →
      (haltsAcceptAtNone prog rof accept N q = true ↔ AcceptsFrom (q, pos)) := by
    intro q pos hpos
    let stepNone : Q → Q := fun x ↦ (rof.stepLocal none x).1
    have hnone_trace : ∀ (k : ℕ) (x : Q) (p : ℕ), w.length ≤ p →
        (∃ p', Relation.RelatesInSteps (fun u v ↦ v ∈ nextCfg u)
          (x, p) (stepNone^[k] x, p') k ∧
          ∀ j < k, prog.haltPred (stepNone^[j] x) = false) ∨
        (∃ j < k, prog.haltPred (stepNone^[j] x) = true) := by
      intro k
      induction k with
      | zero => intro x p _; exact Or.inl ⟨p, Relation.RelatesInSteps.refl _, fun j hj ↦ by omega⟩
      | succ k ih =>
        intro x p hp
        by_cases hh : prog.haltPred x = true
        · exact Or.inr ⟨0, Nat.succ_pos k, hh⟩
        · have hhF : prog.haltPred x = false := Bool.eq_false_iff.mpr hh
          have hstep1 : nextCfg (x, p) = some (stepNone x, p + (rof.stepLocal none x).2) := by
            simp [nextCfg, hhF, wordTape_of_le w hp, stepNone]
          rcases ih (stepNone x) (p + (rof.stepLocal none x).2) (by omega) with
            ⟨p', hrel, hmin⟩ | ⟨j, hj, htrue⟩
          · refine Or.inl ⟨p', ?_, ?_⟩
            · rw [Function.iterate_succ_apply]
              exact Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hstep1) hrel
            · intro j hj
              cases j with
              | zero => exact hhF
              | succ j => rw [Function.iterate_succ_apply]; exact hmin j (by omega)
          · exact Or.inr ⟨j + 1, by omega, by rw [Function.iterate_succ_apply]; exact htrue⟩
    have hhalts_exact : ∀ (k : ℕ) (x : Q),
        haltsAcceptAtNone prog rof accept k x = true ↔
          ∃ m < k, prog.haltPred (stepNone^[m] x) = true ∧
            (∀ j < m, prog.haltPred (stepNone^[j] x) = false) ∧
            stepNone^[m] x ∈ accept := by
      intro k
      induction k with
      | zero => intro x; simp [haltsAcceptAtNone]
      | succ k ih =>
        intro x; dsimp only [haltsAcceptAtNone]
        split_ifs with hh
        · simp only [decide_eq_true_eq]
          constructor
          · intro hx; exact ⟨0, Nat.succ_pos k, hh, fun j hj ↦ by omega, hx⟩
          · rintro ⟨m, _, _, hmin, hx⟩
            cases m with
            | zero => exact hx
            | succ m =>
              have hF := hmin 0 (Nat.succ_pos m)
              rw [Function.iterate_zero_apply, hh] at hF; cases hF
        · have hhF : prog.haltPred x = false := Bool.eq_false_iff.mpr hh
          rw [ih (stepNone x)]
          constructor
          · rintro ⟨m, hm, hmT, hmmin, hacc⟩
            refine ⟨m + 1, by omega, ?_, ?_, ?_⟩
            · rw [Function.iterate_succ_apply]; exact hmT
            · intro j hj
              cases j with
              | zero => exact hhF
              | succ j => rw [Function.iterate_succ_apply]; exact hmmin j (by omega)
            · rw [Function.iterate_succ_apply]; exact hacc
          · rintro ⟨m, hm, hmT, hmmin, hacc⟩
            cases m with
            | zero => rw [Function.iterate_zero_apply, hhF] at hmT; cases hmT
            | succ m =>
              refine ⟨m, by omega, ?_, ?_, ?_⟩
              · simpa [Function.iterate_succ_apply] using hmT
              · intro j hj; simpa [Function.iterate_succ_apply] using hmmin (j + 1) (by omega)
              · simpa [Function.iterate_succ_apply] using hacc
    rw [hhalts_exact N q]
    constructor
    · rintro ⟨m, _, hmT, hmmin, hmacc⟩
      rcases hnone_trace m q pos hpos with ⟨p', hrel, _⟩ | ⟨j, hj, hjT⟩
      · exact ⟨stepNone^[m] q, p', StateTransition.mem_eval.mpr
          ⟨hrel.reflTransGen, by simp [nextCfg, hmT]⟩, hmacc⟩
      · have hF := hmmin j hj; rw [hjT] at hF; cases hF
    · rintro ⟨q_f, pos_f, heval, hacc⟩
      have hex : ∃ m, prog.haltPred (stepNone^[m] q) = true := by
        simp only [StateTransition.mem_eval, StateTransition.Reaches] at heval
        obtain ⟨n, hn⟩ := heval.1.relatesInSteps
        suffices hreach_eq : ∀ (a : ℕ) (x : Q) (p : ℕ), w.length ≤ p →
            Relation.RelatesInSteps (fun u v ↦ v ∈ nextCfg u) (x, p) (q_f, pos_f) a →
            nextCfg (q_f, pos_f) = none →
            stepNone^[a] x = q_f ∧ prog.haltPred q_f = true by
          obtain ⟨hqf, hpf⟩ := hreach_eq n q pos hpos hn heval.2; exact ⟨n, by rw [hqf, hpf]⟩
        intro a
        induction a with
        | zero =>
          intro x p _ hr hs; cases hr
          exact ⟨rfl, by by_contra hh'; simp [nextCfg, Bool.eq_false_iff.mpr hh'] at hs⟩
        | succ a iha =>
          intro x p hp hr hs
          obtain ⟨⟨xm, pm⟩, hm1, hm2⟩ := relatesInSteps_succ_head_iff_aux.mp hr
          rw [Option.mem_def] at hm1; dsimp only [nextCfg] at hm1; split_ifs at hm1
          simp only [wordTape_of_le w hp, Option.some.injEq, Prod.mk.injEq] at hm1
          obtain ⟨hqf, hpf⟩ := iha xm pm (by rw [← hm1.2]; omega) hm2 hs
          rw [Function.iterate_succ_apply]
          have hxm' : stepNone x = xm := hm1.1; exact ⟨by rw [hxm']; exact hqf, hpf⟩
      obtain ⟨m, hmN, hmT, hmmin⟩ := minimal_pigeonhole_of_iterate stepNone prog.haltPred q hex
      rcases hnone_trace m q pos hpos with ⟨p', hrel, _⟩ | ⟨j, hj, hjT⟩
      · have hev' : (stepNone^[m] q, p') ∈ StateTransition.eval nextCfg (q, pos) :=
          StateTransition.mem_eval.mpr ⟨hrel.reflTransGen, by simp [nextCfg, hmT]⟩
        have hqeq : stepNone^[m] q = q_f :=
          congrArg Prod.fst (deterministic_eval_unique nextCfg hev' heval)
        exact ⟨m, hmN, hmT, hmmin, hqeq ▸ hacc⟩
      · have hF := hmmin j hj; rw [hjT] at hF; cases hF
  have hrunSym_iff : ∀ (a : Sym) (w_pos : ℕ), wordTape w (w_pos : ℤ) = some a → ∀ (k : ℕ) (q : Q),
      (runAtSym prog rof accept (some a) k q = none → k = N → ¬ AcceptsFrom (q, w_pos)) ∧
      (runAtSym prog rof accept (some a) k q = some (Sum.inl ()) → AcceptsFrom (q, w_pos)) ∧
      (∀ q' d', runAtSym prog rof accept (some a) k q = some (Sum.inr (q', d')) →
        (AcceptsFrom (q, w_pos) ↔ AcceptsFrom (q', w_pos + 1 + d'))) := by
    intro a w_pos hwt k
    induction k with
    | zero =>
      intro q
      refine ⟨fun _ _ ↦ by have := Fintype.card_pos_iff.mpr ⟨q⟩; omega,
        fun h ↦ by simp [runAtSym] at h, fun _ _ h ↦ by simp [runAtSym] at h⟩
    | succ k ih =>
      intro q
      refine ⟨?_, ?_, ?_⟩
      · intro hnone hkN hacc
        let stepStay : Q → Q := fun x ↦ (rof.stepLocal (some a) x).1
        let stopStay : Q → Bool := fun x ↦
          prog.haltPred x || decide ((rof.stepLocal (some a) x).2 ≠ 0)
        have hex : ∃ m, stopStay (stepStay^[m] q) = true := by
          rcases hacc with ⟨q_f, pos_f, heval, _⟩
          simp only [StateTransition.mem_eval, StateTransition.Reaches] at heval
          obtain ⟨n, hn⟩ := heval.1.relatesInSteps
          suffices hstay_or_stop : ∀ (t : ℕ) (x : Q),
              Relation.RelatesInSteps (fun u v ↦ v ∈ nextCfg u) (x, w_pos) (q_f, pos_f) t →
              nextCfg (q_f, pos_f) = none → ∃ m, stopStay (stepStay^[m] x) = true from
            hstay_or_stop n q hn heval.2
          intro t
          induction t with
          | zero =>
            intro x hr hs; cases hr
            exact ⟨0, by simp [stopStay, show prog.haltPred q_f = true by
              by_contra hh'; simp [nextCfg, Bool.eq_false_iff.mpr hh'] at hs]⟩
          | succ t iht =>
            intro x hr hs
            obtain ⟨⟨xm, pm⟩, hm1, hm2⟩ := relatesInSteps_succ_head_iff_aux.mp hr
            rw [Option.mem_def] at hm1; dsimp only [nextCfg] at hm1; split_ifs at hm1
            simp only [hwt, Option.some.injEq, Prod.mk.injEq] at hm1
            by_cases hsh : (rof.stepLocal (some a) x).2 = 0
            · have hpm' : pm = w_pos := by rw [← hm1.2, hsh, add_zero]
              rw [hpm'] at hm2; obtain ⟨m, hm⟩ := iht xm hm2 hs
              refine ⟨m + 1, ?_⟩; rw [Function.iterate_succ_apply]
              have hxm' : stepStay x = xm := hm1.1; rwa [hxm']
            · exact ⟨0, by simp [stopStay, hsh]⟩
        obtain ⟨m, hmN, hmT, hmmin⟩ := minimal_pigeonhole_of_iterate stepStay stopStay q hex
        have hm_reach :
            Relation.RelatesInSteps (fun u v ↦ v ∈ nextCfg u)
              (q, w_pos) (stepStay^[m] q, w_pos) m := by
          suffices hgen : ∀ (t : ℕ) (x : Q),
              (∀ j < t, stopStay (stepStay^[j] x) = false) →
              Relation.RelatesInSteps (fun u v ↦ v ∈ nextCfg u)
                (x, w_pos) (stepStay^[t] x, w_pos) t from hgen m q hmmin
          intro t
          induction t with
          | zero => intro x _; exact .refl _
          | succ t iht =>
            intro x hmin'
            have h0 := hmin' 0 (Nat.succ_pos t); rw [Function.iterate_zero_apply] at h0
            simp only [stopStay, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq,
              not_not] at h0
            have hstep1 : nextCfg (x, w_pos) = some (stepStay x, w_pos) := by
              simp [nextCfg, h0.1, hwt, h0.2, stepStay]
            have hrest := iht (stepStay x) fun j hj ↦ by
              simpa [Function.iterate_succ_apply] using hmin' (j + 1) (by omega)
            rw [Function.iterate_succ_apply]
            exact .head _ _ _ _ (Option.mem_def.mpr hstep1) hrest
        have hnot_halt_rej :
            ¬ (prog.haltPred (stepStay^[m] q) = true ∧ stepStay^[m] q ∉ accept) := by
          rintro ⟨hhm, hnacc⟩; rcases hacc with ⟨q_f, pos_f, heval, hqacc⟩
          have hev' : (stepStay^[m] q, w_pos) ∈ StateTransition.eval nextCfg (q, w_pos) :=
            StateTransition.mem_eval.mpr ⟨hm_reach.reflTransGen, by simp [nextCfg, hhm]⟩
          have hqeq : stepStay^[m] q = q_f :=
            congrArg Prod.fst (deterministic_eval_unique nextCfg hev' heval)
          exact hnacc (hqeq ▸ hqacc)
        have hrun_ne_none : ∀ (j : ℕ) (t : ℕ) (x : Q), t < j →
            stopStay (stepStay^[t] x) = true →
            (∀ i < t, stopStay (stepStay^[i] x) = false) →
            ¬ (prog.haltPred (stepStay^[t] x) = true ∧ stepStay^[t] x ∉ accept) →
            runAtSym prog rof accept (some a) j x ≠ none := by
          intro j
          induction j with
          | zero => intro t x ht; omega
          | succ j ihj =>
            intro t x ht htT htmin hnotRej hrunNone
            dsimp only [runAtSym] at hrunNone
            cases t with
            | zero =>
              rw [Function.iterate_zero_apply] at htT hnotRej
              simp only [stopStay, Bool.or_eq_true, decide_eq_true_eq] at htT
              by_cases hh : prog.haltPred x = true
              · by_cases haccx : x ∈ accept
                · simp [hh, haccx] at hrunNone
                · exact hnotRej ⟨hh, haccx⟩
              · have hhF : prog.haltPred x = false := Bool.eq_false_iff.mpr hh
                simp only [hhF, Bool.false_eq_true, false_or] at htT
                simp only [hhF, Bool.false_eq_true, ↓reduceIte, htT] at hrunNone
                cases hrunNone
            | succ t =>
              have h0 := htmin 0 (Nat.succ_pos t); rw [Function.iterate_zero_apply] at h0
              simp only [stopStay, Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq,
                not_not] at h0
              simp only [h0.1, Bool.false_eq_true, ↓reduceIte, h0.2] at hrunNone
              exact ihj t (stepStay x) (by omega)
                (by simpa [Function.iterate_succ_apply] using htT)
                (fun i hi ↦ by simpa [Function.iterate_succ_apply] using htmin (i + 1) (by omega))
                (by simpa [Function.iterate_succ_apply] using hnotRej) hrunNone
        exact hrun_ne_none (k + 1) m q (by omega) hmT hmmin hnot_halt_rej hnone
      · intro hsome; dsimp only [runAtSym] at hsome
        by_cases hh : prog.haltPred q = true
        · simp only [hh, ↓reduceIte] at hsome
          by_cases hacc : q ∈ accept
          · exact ⟨q, w_pos, StateTransition.mem_eval.mpr ⟨.refl, by simp [nextCfg, hh]⟩, hacc⟩
          · simp [hacc] at hsome
        · have hhF : prog.haltPred q = false := Bool.eq_false_iff.mpr hh
          simp only [hhF, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases hsh : (rof.stepLocal (some a) q).2 = 0
          · simp only [hsh, ↓reduceIte] at hsome
            have hnext1 : nextCfg (q, w_pos) = some ((rof.stepLocal (some a) q).1, w_pos) := by
              simp [nextCfg, hhF, hwt, hsh]
            exact (acceptsFrom_step hnext1).mpr ((ih _).2.1 hsome)
          · simp [hsh] at hsome
      · intro q' d' hsome; dsimp only [runAtSym] at hsome
        by_cases hh : prog.haltPred q = true
        · simp only [hh, ↓reduceIte] at hsome
          by_cases hacc : q ∈ accept <;> simp [hacc] at hsome
        · have hhF : prog.haltPred q = false := Bool.eq_false_iff.mpr hh
          simp only [hhF, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases hsh : (rof.stepLocal (some a) q).2 = 0
          · simp only [hsh, ↓reduceIte] at hsome
            have hnext1 : nextCfg (q, w_pos) = some ((rof.stepLocal (some a) q).1, w_pos) := by
              simp [nextCfg, hhF, hwt, hsh]
            exact (acceptsFrom_step hnext1).trans ((ih _).2.2 q' d' hsome)
          · simp only [hsh, ↓reduceIte, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hsome
            rcases hsome with ⟨rfl, hd'⟩
            have hposEq : w_pos + (rof.stepLocal (some a) q).2 = w_pos + 1 + d' := by omega
            have hnext1 :
                nextCfg (q, w_pos) = some ((rof.stepLocal (some a) q).1, w_pos + 1 + d') := by
              simp [nextCfg, hhF, hwt, hposEq]
            exact acceptsFrom_step hnext1
  have hdfa_prefix : ∀ k ≤ w.length,
      match M.eval (w.take k) with
      | none => ¬ AcceptsFrom (q₀, 0)
      | some (Sum.inl ()) => AcceptsFrom (q₀, 0)
      | some (Sum.inr (qi, skip)) => AcceptsFrom (q₀, 0) ↔ AcceptsFrom (e.symm qi, k + skip.1) := by
    intro k
    induction k with
    | zero => intro _; simp [M]
    | succ k ih =>
      intro hk
      have htake : w.take (k + 1) = w.take k ++ [w[k]] :=
        List.take_succ_eq_append_getElem (by omega)
      have heval_succ : M.eval (w.take (k + 1)) = M.step (M.eval (w.take k)) w[k] := by
        rw [htake, DFA.eval_append_singleton]
      have hwt : wordTape w (k : ℤ) = some w[k] := by
        simp [wordTape, List.getElem?_eq_getElem (by omega : k < w.length)]
      have ihk := ih (by omega)
      rw [heval_succ]
      cases hm : M.eval (w.take k) with
      | none => rw [hm] at ihk; simpa [M] using ihk
      | some v =>
        rcases v with ⟨⟩ | ⟨qi, ⟨skip, hskip⟩⟩
        · rw [hm] at ihk; simpa [M] using ihk
        · rw [hm] at ihk
          by_cases hsk0 : skip = 0
          · subst hsk0; simp only [add_zero] at ihk; dsimp only [M]; simp only [↓reduceIte]
            cases hrun : runAtSym prog rof accept (some w[k]) N (e.symm qi) with
            | none =>
              have hnot := (hrunSym_iff w[k] k hwt N (e.symm qi)).1 hrun rfl
              exact fun ha ↦ hnot (ihk.mp ha)
            | some r =>
              rcases r with ⟨⟩ | ⟨q', d'⟩
              · exact ihk.mpr ((hrunSym_iff w[k] k hwt N (e.symm qi)).2.1 hrun)
              · have hdB : d' < B + 1 := hrunAtSym_lt_B N (some w[k]) (e.symm qi) q' d' hrun
                simp only [hdB, ↓reduceDIte, e.symm_apply_apply]
                exact ihk.trans (by
                  simpa [Nat.add_assoc] using (hrunSym_iff w[k] k hwt N (e.symm qi)).2.2 q' d' hrun)
          · dsimp only [M]; simp only [hsk0, ↓reduceIte]
            simpa [show k + 1 + (skip - 1) = k + skip by omega] using ihk
  have hfin := hdfa_prefix w.length (le_refl _); rw [List.take_length] at hfin
  have hstepIff := finiteStateGremlin_step_iff prog rof hbody hnoSym w q₀ accept
  dsimp only at hstepIff
  change w ∈ M.accepts ↔
    ∃ g_f t_f,
      g_f ∈ StateTransition.eval (prog.step lineOut lineIn)
        ⟨tapeLineGraph (wordTape w), [Traverser.init 0 (some ()) q₀]⟩ ∧
      g_f.traversers = [t_f] ∧
      t_f.sack ∈ accept
  rw [DFA.mem_accepts, hstepIff]
  change (M.eval w ∈ M.accept) ↔ AcceptsFrom (q₀, 0)
  cases hm : M.eval w with
  | none => rw [hm] at hfin; simpa [M] using iff_false_intro hfin
  | some v =>
    rcases v with ⟨⟩ | ⟨qi, skip⟩
    · rw [hm] at hfin; simpa [M] using iff_true_intro hfin
    · rw [hm] at hfin
      have hnone := hhaltsNone_iff (e.symm qi) (w.length + skip.1) (Nat.le_add_right _ _)
      change haltsAcceptAtNone prog rof accept N (e.symm qi) = true ↔ AcceptsFrom (q₀, 0)
      exact hnone.trans hfin.symm

/-- Finite-alphabet specialization of `finiteStateGremlin_isRegular`: when both `Q` and `Sym` are
finite, any `NoSymbolAfterOut` read-only forward-only Gremlin traversal automatically has bounded
forward stride and therefore recognizes a regular language. -/
theorem finiteStateGremlin_isRegular_of_finiteSym {Sym Q : Type*} [Finite Q] [Finite Sym]
    (q₀ : Q) (accept : Set Q) (prog : MinimalProgram Q (Option Sym))
    (rof : ReadOnlyForwardStep Q Sym)
    (hbody : prog.body = rof.toMinimal)
    (hnoSym : rof.NoSymbolAfterOut) :
    Language.IsRegular {w : List Sym |
      ∃ g_f t_f,
        g_f ∈ StateTransition.eval (prog.step lineOut lineIn)
          ⟨tapeLineGraph (wordTape w), [Traverser.init 0 (some ()) q₀]⟩ ∧
        g_f.traversers = [t_f] ∧
        t_f.sack ∈ accept} := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype Sym := Fintype.ofFinite Sym
  let B := Finset.univ.sup (fun p : Option Sym × Q ↦ (rof.stepLocal p.1 p.2).2)
  refine finiteStateGremlin_isRegular q₀ accept prog rof hbody hnoSym ⟨B, fun sym q ↦ ?_⟩
  exact Finset.le_sup (f := fun p : Option Sym × Q ↦ (rof.stepLocal p.1 p.2).2)
    (Finset.mem_univ (sym, q))

/-- Non-degenerate witness for `finiteStateGremlin_isRegular` (`a*b` recognizer, `main.tex:524`). -/
theorem finiteStateGremlin_isRegular_witness :
    let rof : ReadOnlyForwardStep (Fin 3 × Bool) Bool := .chooseSymbol fun sym? ↦
      .chooseSack fun ⟨q, _⟩ ↦ match sym? with
        | none => .writeSack (q, true)
        | some a => .seq (.writeSack ((match q, a with
          | 0, false => 0 | 0, true => 1 | _, _ => 2), false)) .outStep
    let prog : MinimalProgram (Fin 3 × Bool) (Option Bool) := ⟨rof.toMinimal, Prod.snd⟩
    rof.NoSymbolAfterOut ∧ (∀ sym q, (rof.stepLocal sym q).2 ≤ 1) ∧
      Language.IsRegular {w : List Bool | ∃ g_f t_f, g_f ∈ StateTransition.eval
        (prog.step lineOut lineIn) ⟨tapeLineGraph (wordTape w),
          [Traverser.init 0 (some ()) (0, false)]⟩ ∧
        g_f.traversers = [t_f] ∧ t_f.sack ∈ ({(1, true)} : Set (Fin 3 × Bool))} := by
  intro rof prog
  have hno : rof.NoSymbolAfterOut := fun sym? ⟨_, _⟩ ↦ by
    cases sym? <;> simp [ReadOnlyForwardStep.NoSymbolAfterOut,
      ReadOnlyForwardStep.HasNoChooseSymbol]
  have hbd : ∀ sym q, (rof.stepLocal sym q).2 ≤ 1 := fun sym ⟨_, _⟩ ↦ by
    cases sym <;> simp [rof, ReadOnlyForwardStep.stepLocal]
  exact ⟨hno, hbd, finiteStateGremlin_isRegular (0, false) {(1, true)} prog rof rfl hno ⟨1, hbd⟩⟩

/-! ## Pushdown Gremlin Machines (`Ψ \ {in}`) and Context-Free Languages -/

/-- One-way (`in()`-free) Gremlin step (`Ψ \ {in}`, `main.tex:531`): permits every operation in
`MinimalStep` except moving backward (`inStep`). -/
inductive OneWayStep (Sack Sym : Type*)
  | propertySymbol : Sym → OneWayStep Sack Sym
  | writeSack : Sack → OneWayStep Sack Sym
  | outStep : OneWayStep Sack Sym
  | chooseSymbol : (Sym → OneWayStep Sack Sym) → OneWayStep Sack Sym
  | chooseSack : (Sack → OneWayStep Sack Sym) → OneWayStep Sack Sym
  | seq : OneWayStep Sack Sym → OneWayStep Sack Sym → OneWayStep Sack Sym

/-- Embed any `in()`-free one-way step into `MinimalStep`. -/
@[expose] def OneWayStep.toMinimal {Sack Sym : Type*} :
    OneWayStep Sack Sym → MinimalStep Sack Sym
  | .propertySymbol γ => .propertySymbol γ
  | .writeSack q => .writeSack q
  | .outStep => .outStep
  | .chooseSymbol br => .chooseSymbol fun a ↦ (br a).toMinimal
  | .chooseSack br => .chooseSack fun q ↦ (br q).toMinimal
  | .seq s₁ s₂ => .seq s₁.toMinimal s₂.toMinimal

@[simp] private theorem OneWayStep.toMinimal_writeSack {Sack Sym : Type*} (q : Sack) :
    (OneWayStep.writeSack (Sym := Sym) q).toMinimal = .writeSack q := rfl
@[simp] private theorem OneWayStep.toMinimal_outStep {Sack Sym : Type*} :
    (OneWayStep.outStep (Sack := Sack) (Sym := Sym)).toMinimal = .outStep := rfl
@[simp] private theorem OneWayStep.toMinimal_chooseSymbol {Sack Sym : Type*}
    (br : Sym → OneWayStep Sack Sym) : (OneWayStep.chooseSymbol br).toMinimal =
      .chooseSymbol fun a ↦ (br a).toMinimal := rfl
@[simp] private theorem OneWayStep.toMinimal_chooseSack {Sack Sym : Type*}
    (br : Sack → OneWayStep Sack Sym) : (OneWayStep.chooseSack br).toMinimal =
      .chooseSack fun q ↦ (br q).toMinimal := rfl
@[simp] private theorem OneWayStep.toMinimal_seq {Sack Sym : Type*} (s₁ s₂ : OneWayStep Sack Sym) :
    (OneWayStep.seq s₁ s₂).toMinimal = .seq s₁.toMinimal s₂.toMinimal := rfl

/-- Compile any deterministic pushdown automaton `M : Cslib.Automata.DPDA State Symbol Γ` into an
`in()`-free `OneWayStep` body (`Ψ \ {in}`, `main.tex:531`), storing `Option (State × List Γ)`
(`none` = stuck/rejected) in the traverser's sack `U_ς`. -/
@[expose] def compileDPDABody {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) :
    OneWayStep (Option (State × List Γ)) (Option Symbol) :=
  .chooseSack fun s? ↦
    match s? with
    | none | some (_, []) => .writeSack none
    | some (q, γ :: tail) =>
      match M.transition q γ none with
      | some move => .writeSack (some (move.state, move.replacement ++ tail))
      | none =>
        .chooseSymbol fun sym? ↦
          match sym? with
          | none => .writeSack none
          | some a =>
            match M.transition q γ (some a) with
            | none => .writeSack none
            | some move =>
              .seq (.writeSack (some (move.state, move.replacement ++ tail))) .outStep

/-- Full `MinimalProgram` wrapping `(compileDPDABody M).toMinimal`. -/
@[expose] def compileDPDA {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) :
    MinimalProgram (Option (State × List Γ)) (Option Symbol) where
  body := (compileDPDABody M).toMinimal
  haltPred _ := false

/-- Initial one-way Gremlin traverser for `M : Cslib.Automata.DPDA State Symbol Γ`. -/
@[expose] def initDPDAGremlin {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) :
    Traverser ℤ Unit Unit (Option (State × List Γ)) :=
  Traverser.init 0 (some ()) (some (M.start, [M.bottom]))

/-- **Pushdown Gremlin simulates DPDA / DCFL (`main.tex:531`)**: Executed directly under
`MinimalProgram.step` on `(compileDPDA M)` (`OneWayStep`, `Ψ \ {in}`), `M` accepts `w` iff a
reachable singleton traverser finishes scanning `w` (`loc = w.length`) with an accepting control
state in its stack-valued sack `U_ς`. -/
theorem gremlin_simulates_dpda {State Symbol Γ : Type*}
    (M : Cslib.Automata.DPDA State Symbol Γ) (w : List Symbol) :
    Cslib.Automata.Acceptor.Accepts M w ↔
      ∃ t_f,
        Relation.ReflTransGen (fun a b ↦ b ∈ (compileDPDA M).step lineOut lineIn a)
          ⟨tapeLineGraph (wordTape w), [initDPDAGremlin M]⟩
          ⟨tapeLineGraph (wordTape w), [t_f]⟩ ∧
        t_f.loc = (w.length : ℤ) ∧
        ∃ q ∈ M.accept, ∃ stk, t_f.sack = some (q, stk) := by
  let toOptCfg :
      Traverser ℤ Unit Unit (Option (State × List Γ)) →
        Option (Cslib.Automata.DPDA.Config State Symbol Γ) :=
    fun t ↦ t.sack.map fun (q, stk) ↦ ⟨q, w.drop t.loc.toNat, stk⟩
  have hsingle : ∀ (t : Traverser ℤ Unit Unit (Option (State × List Γ))),
      0 ≤ t.loc → t.loc ≤ (w.length : ℤ) →
      ∃ t', (compileDPDA M).step lineOut lineIn ⟨tapeLineGraph (wordTape w), [t]⟩ =
          some ⟨tapeLineGraph (wordTape w), [t']⟩ ∧
        0 ≤ t'.loc ∧ t'.loc ≤ (w.length : ℤ) ∧
        toOptCfg t' = (toOptCfg t).bind M.step? := by
    intro t h0 hle
    rw [MinimalProgram.step_singleton_of_not_halt _ _ _ _ _ (by simp [compileDPDA])]
    cases hs : t.sack with
    | none =>
      refine ⟨t.incLoops.withSack none, ?_, h0, hle, ?_⟩ <;>
        simp [compileDPDA, compileDPDABody, hs, toOptCfg]
    | some qstk =>
      rcases qstk with ⟨q, stk⟩
      cases hstk : stk with
      | nil =>
        refine ⟨t.incLoops.withSack none, ?_, h0, hle, ?_⟩ <;>
          simp [compileDPDA, compileDPDABody, hs, hstk, toOptCfg, Cslib.Automata.DPDA.step?]
      | cons γ tail =>
        cases heps : M.transition q γ none with
        | some move =>
          refine ⟨t.incLoops.withSack (some (move.state, move.replacement ++ tail)),
            ?_, h0, hle, ?_⟩ <;>
            simp [compileDPDA, compileDPDABody, hs, hstk, heps, toOptCfg, Cslib.Automata.DPDA.step?]
        | none =>
          have hlocNat : (t.loc.toNat : ℤ) = t.loc := Int.toNat_of_nonneg h0
          have hvp : wordTape w t.loc = w[t.loc.toNat]? := by rw [← hlocNat]; rfl
          cases hget : w[t.loc.toNat]? with
          | none =>
            have hge : w.length ≤ t.loc.toNat := by
              by_contra hlt
              rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge hlt)] at hget; cases hget
            have hdrop : w.drop t.loc.toNat = [] := List.drop_eq_nil_of_le hge
            refine ⟨t.incLoops.withSack none, ?_, h0, hle, ?_⟩ <;>
              simp [compileDPDA, compileDPDABody, hs, hstk, heps, hvp, hget, toOptCfg,
                Cslib.Automata.DPDA.step?, hdrop]
          | some a =>
            have hlt : t.loc.toNat < w.length := by
              by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
            have ha : w[t.loc.toNat] = a := by
              have hEq := List.getElem?_eq_getElem hlt; rw [hget] at hEq
              exact Option.some.inj hEq.symm
            have hdrop : w.drop t.loc.toNat = a :: w.drop (t.loc.toNat + 1) := by
              rw [← ha]; exact List.drop_eq_getElem_cons hlt
            cases htr : M.transition q γ (some a) with
            | none =>
              refine ⟨t.incLoops.withSack none, ?_, h0, hle, ?_⟩ <;>
                simp [compileDPDA, compileDPDABody, hs, hstk, heps, hvp, hget, toOptCfg,
                  Cslib.Automata.DPDA.step?, hdrop, htr]
            | some move =>
              let t' := (t.incLoops.withSack
                (some (move.state, move.replacement ++ tail))).moveTo (t.loc + 1)
              have htoNat : (t.loc + 1).toNat = t.loc.toNat + 1 := by omega
              refine ⟨t', ?_, by simp [t']; omega, by simp [t']; omega, ?_⟩
              · have hvp' : wordTape w t.loc = some a := by rw [hvp, hget]
                simp [compileDPDA, compileDPDABody, hs, hstk, heps, hvp', htr, t']
              · simp [toOptCfg, hs, hstk, Cslib.Automata.DPDA.step?, heps, hdrop, htr, t', htoNat]
  rw [Cslib.Automata.DPDA.accepts_iff]
  constructor
  · rintro ⟨q, hq, stk, hreach⟩
    have hlift : ∀ c₁ c₂, Relation.ReflTransGen M.Step c₁ c₂ →
        ∀ t₁, toOptCfg t₁ = some c₁ → 0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) →
          ∃ t₂, Relation.ReflTransGen (fun a b ↦ b ∈ (compileDPDA M).step lineOut lineIn a)
              ⟨tapeLineGraph (wordTape w), [t₁]⟩
              ⟨tapeLineGraph (wordTape w), [t₂]⟩ ∧
            toOptCfg t₂ = some c₂ ∧ 0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
      intro c₁ c₂ hr
      induction hr with
      | refl => intro t₁ hEq h0 hle; exact ⟨t₁, .refl, hEq, h0, hle⟩
      | @tail b c _ hbc ih =>
        intro t₁ hEq h0 hle
        obtain ⟨t_b, hrb, hEq_b, h0b, hleb⟩ := ih t₁ hEq h0 hle
        obtain ⟨t_c, hst, h0c, hlec, hopt⟩ := hsingle t_b h0b hleb
        have hbc' : M.step? b = some c := hbc
        exact ⟨t_c, hrb.tail (Option.mem_def.mpr hst),
          by rw [hopt, hEq_b, Option.bind_some, hbc'], h0c, hlec⟩
    obtain ⟨t_f, hrf, hEq_f, _, _⟩ :=
      hlift (M.initial w) ⟨q, [], stk⟩ hreach (initDPDAGremlin M) rfl (le_refl 0)
        (Int.natCast_nonneg _)
    cases hs_f : t_f.sack with
    | none => simp [toOptCfg, hs_f] at hEq_f
    | some qstk_f =>
      rcases qstk_f with ⟨qf, stkf⟩
      simp only [toOptCfg, hs_f, Option.map_some, Option.some.injEq] at hEq_f
      have hdropNil : w.drop t_f.loc.toNat = [] :=
        congrArg Cslib.Automata.DPDA.Config.input hEq_f
      have hstateEq : qf = q := congrArg Cslib.Automata.DPDA.Config.state hEq_f
      have hge : w.length ≤ t_f.loc.toNat := List.drop_eq_nil_iff.mp hdropNil
      exact ⟨t_f, hrf, by omega, q, hq, stkf, by rw [hs_f, hstateEq]⟩
  · rintro ⟨t_f, hrf, hloc_f, q, hq, stk, hs_f⟩
    have hproj : ∀ g₁ g₂,
        Relation.ReflTransGen (fun a b ↦ b ∈ (compileDPDA M).step lineOut lineIn a) g₁ g₂ →
        ∀ t₁, g₁ = ⟨tapeLineGraph (wordTape w), [t₁]⟩ → 0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) →
        ∃ t₂, g₂ = ⟨tapeLineGraph (wordTape w), [t₂]⟩ ∧
          0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) ∧
          match toOptCfg t₁, toOptCfg t₂ with
          | none, none | some _, none => True
          | none, some _ => False
          | some c₁, some c₂ => Relation.ReflTransGen M.Step c₁ c₂ := by
      intro g₁ g₂ hr
      induction hr with
      | refl =>
        intro t₁ hg h0 hle; subst hg; refine ⟨t₁, rfl, h0, hle, ?_⟩
        cases toOptCfg t₁ <;> simp [Relation.ReflTransGen.refl]
      | @tail b c _ hbc ih =>
        intro t₁ hg h0 hle
        obtain ⟨t_b, hgb, h0b, hleb, hrel⟩ := ih t₁ hg h0 hle; subst hgb
        obtain ⟨t_c, hst, h0c, hlec, hopt⟩ := hsingle t_b h0b hleb
        rw [Option.mem_def, hst, Option.some.injEq] at hbc; subst hbc
        refine ⟨t_c, rfl, h0c, hlec, ?_⟩
        cases h1 : toOptCfg t₁ <;> cases h2 : toOptCfg t_b <;> cases h3 : toOptCfg t_c <;>
          simp only [h1, h2, h3] at hrel hopt ⊢ <;>
          first
          | (simp only [Option.bind_none] at hopt; cases hopt)
          | (dsimp only [Option.bind] at hopt; exact hrel.tail hopt.symm)
    obtain ⟨t₂, hEqg, _, _, hrel⟩ :=
      hproj _ _ hrf (initDPDAGremlin M) rfl (le_refl 0) (Int.natCast_nonneg _)
    have htEq : t_f = t₂ := by have := congrArg MinimalMachineCfg.traversers hEqg; simpa using this
    subst htEq
    have h1 : toOptCfg (initDPDAGremlin M) = some (M.initial w) := rfl
    have h2 : toOptCfg t_f = some ⟨q, [], stk⟩ := by
      simp [toOptCfg, hs_f, hloc_f, Int.toNat_natCast]
    rw [h1, h2] at hrel; exact ⟨q, hq, stk, hrel⟩

/-- Every deterministic context-free language (`Cslib.Language.IsDeterministicContextFree`) is
recognized by an `in()`-free Pushdown Gremlin traversal machine via `compileDPDA`
(`main.tex:531`). -/
theorem gremlin_recognizes_dcfl {Symbol : Type*} {L : Language Symbol}
    (hL : Cslib.Language.IsDeterministicContextFree L) :
    ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ)
      (M : Cslib.Automata.DPDA State Symbol Γ),
      ∀ w : List Symbol, w ∈ L ↔
        ∃ t_f,
          Relation.ReflTransGen (fun a b ↦ b ∈ (compileDPDA M).step lineOut lineIn a)
            ⟨tapeLineGraph (wordTape w), [initDPDAGremlin M]⟩
            ⟨tapeLineGraph (wordTape w), [t_f]⟩ ∧
          t_f.loc = (w.length : ℤ) ∧
          ∃ q ∈ M.accept, ∃ stk, t_f.sack = some (q, stk) := by
  rcases hL with ⟨_, State, Γ, hFinS, hFinΓ, M, hlang⟩
  refine ⟨State, Γ, hFinS, hFinΓ, M, fun w ↦ ?_⟩; rw [← hlang]; exact gremlin_simulates_dpda M w

/-- Nondeterministic (`union`-branching) one-way Gremlin traversal step without `in()`
(`Ψ \ {in}`, `main.tex:531`), capturing general pushdown automata and context-free languages. -/
inductive OneWayForkStep (Sack Sym : Type*)
  | propertySymbol : Sym → OneWayForkStep Sack Sym
  | writeSack : Sack → OneWayForkStep Sack Sym
  | outStep : OneWayForkStep Sack Sym
  | chooseSymbol : (Sym → OneWayForkStep Sack Sym) → OneWayForkStep Sack Sym
  | chooseSack : (Sack → OneWayForkStep Sack Sym) → OneWayForkStep Sack Sym
  | seq : OneWayForkStep Sack Sym → OneWayForkStep Sack Sym → OneWayForkStep Sack Sym
  | fail : OneWayForkStep Sack Sym
  | union : OneWayForkStep Sack Sym → OneWayForkStep Sack Sym → OneWayForkStep Sack Sym

/-- N-ary `union(b₁, ..., bₖ)` (`main.tex:152`) built from `union` and `fail`. -/
@[expose] def OneWayForkStep.unionList {Sack Sym : Type*} :
    List (OneWayForkStep Sack Sym) → OneWayForkStep Sack Sym
  | [] => .fail | b :: bs => .union b (unionList bs)

/-- Evaluate a branching one-way Gremlin step on a single traverser (using only `outL`, no
`inL`). -/
@[expose] def OneWayForkStep.evalOne {V E Q Γ : Type*} [DecidableEq V]
    (outL : V → List V) :
    OneWayForkStep Q Γ → PropertyGraph V E Unit Γ → Traverser V Unit Unit Q →
      PropertyGraph V E Unit Γ × List (Traverser V Unit Unit Q)
  | .propertySymbol γ, G, t => (G.setVertexProp t.loc () γ, [t])
  | .writeSack q, G, t => (G, [t.withSack q])
  | .outStep, G, t => (G, (outL t.loc).map fun w ↦ t.moveTo w)
  | .chooseSymbol br, G, t =>
    match G.vertexProp t.loc () with | some γ => (br γ).evalOne outL G t | none => (G, [])
  | .chooseSack br, G, t => (br t.sack).evalOne outL G t
  | .seq s₁ s₂, G, t => let (G₁, T₁) := s₁.evalOne outL G t; statefulFlatMap (s₂.evalOne outL) G₁ T₁
  | .fail, G, _ => (G, [])
  | .union b₁ b₂, G, t =>
    let (G₁, T₁) := b₁.evalOne outL G t; let (G₂, T₂) := b₂.evalOne outL G₁ t; (G₂, T₁ ++ T₂)

/-- Evaluate a branching one-way Gremlin step across a collection of traversers. -/
@[expose] def OneWayForkStep.eval {V E Q Γ : Type*} [DecidableEq V] (outL : V → List V)
    (s : OneWayForkStep Q Γ) (G : PropertyGraph V E Unit Γ) (T : List (Traverser V Unit Unit Q)) :
    PropertyGraph V E Unit Γ × List (Traverser V Unit Unit Q) :=
  statefulFlatMap (s.evalOne outL) G T

/-- Read-only predicate for `OneWayForkStep` (no `propertySymbol`). -/
@[expose] def OneWayForkStep.IsReadOnly {Q Sym : Type*} : OneWayForkStep Q Sym → Prop
  | .propertySymbol _ => False | .writeSack _ | .outStep | .fail => True
  | .chooseSymbol br => ∀ a, IsReadOnly (br a) | .chooseSack br => ∀ q, IsReadOnly (br q)
  | .seq s₁ s₂ | .union s₁ s₂ => IsReadOnly s₁ ∧ IsReadOnly s₂

private theorem OneWayForkStep.isReadOnly_unionList {Q Sym : Type*}
    (bs : List (OneWayForkStep Q Sym)) (hbs : ∀ b ∈ bs, b.IsReadOnly) :
    (OneWayForkStep.unionList bs).IsReadOnly := by
  induction bs with
  | nil => trivial
  | cons b bs ih => exact ⟨hbs b List.mem_cons_self, ih fun x hx ↦ hbs x (.tail _ hx)⟩

theorem OneWayForkStep.evalOne_fst_of_isReadOnly {V E Q Γ : Type*} [DecidableEq V]
    (outL : V → List V) {s : OneWayForkStep Q Γ} (hs : s.IsReadOnly)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) : (s.evalOne outL G t).1 = G := by
  induction s generalizing G t with
  | propertySymbol => simp [IsReadOnly] at hs
  | writeSack _ | outStep | fail => rfl
  | chooseSymbol _ ih =>
    simp only [evalOne]
    cases G.vertexProp t.loc () with | none => rfl | some γ => exact ih γ (hs γ) G t
  | chooseSack _ ih => exact ih t.sack (hs t.sack) G t
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases hs with ⟨h₁, h₂⟩; simp only [evalOne]; rw [ih₁ h₁ G t]
    have hsf : ∀ (T : List (Traverser V Unit Unit Q)) (G' : PropertyGraph V E Unit Γ),
        (statefulFlatMap (s₂.evalOne outL) G' T).1 = G' := by
      intro T; induction T with
      | nil => intro _; rfl
      | cons x xs ihT => intro G'; simp only [statefulFlatMap_cons, ih₂ h₂ G' x, ihT]
    exact hsf _ G
  | union _ _ ih₁ ih₂ => simp only [evalOne]; rw [ih₁ hs.1 G t, ih₂ hs.2 G t]

private theorem OneWayForkStep.evalOne_unionList_of_isReadOnly {V E Q Γ : Type*} [DecidableEq V]
    (outL : V → List V) (bs : List (OneWayForkStep Q Γ)) (hbs : ∀ b ∈ bs, b.IsReadOnly)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    ((OneWayForkStep.unionList bs).evalOne outL G t).2 =
      bs.flatMap fun b ↦ (b.evalOne outL G t).2 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := evalOne_fst_of_isReadOnly outL (hbs b List.mem_cons_self) G t
    simp only [unionList, evalOne, hb, List.flatMap_cons]; rw [ih fun x hx ↦ hbs x (.tail _ hx)]

theorem OneWayForkStep.eval_snd_of_isReadOnly {V E Q Γ : Type*} [DecidableEq V]
    (outL : V → List V) {s : OneWayForkStep Q Γ} (hs : s.IsReadOnly)
    (G : PropertyGraph V E Unit Γ) (T : List (Traverser V Unit Unit Q)) :
    (s.eval outL G T).2 = T.flatMap fun t ↦ (s.evalOne outL G t).2 := by
  change (statefulFlatMap (s.evalOne outL) G T).2 = _
  induction T generalizing G with
  | nil => simp
  | cons t ts ih => simp only [statefulFlatMap_cons, List.flatMap_cons,
      evalOne_fst_of_isReadOnly outL hs G t, ih]

/-- Finite-syntax LIFO pushdown branching Gremlin step (`Ψ \ {in}`, finite `Q` and top-of-stack
access on `Γ`, `main.tex:531`): inspects only `Q × Option Γ` and updates only control state or
replaces the top stack symbol with a finite `List Γ`. -/
inductive PushdownForkStep (Q Γ Sym : Type*)
  | writeState : Q → PushdownForkStep Q Γ Sym
  | replaceTop : List Γ → PushdownForkStep Q Γ Sym
  | outStep : PushdownForkStep Q Γ Sym
  | chooseSymbol : (Option Sym → PushdownForkStep Q Γ Sym) → PushdownForkStep Q Γ Sym
  | chooseTop : (Q → Option Γ → PushdownForkStep Q Γ Sym) → PushdownForkStep Q Γ Sym
  | seq : PushdownForkStep Q Γ Sym → PushdownForkStep Q Γ Sym → PushdownForkStep Q Γ Sym
  | fail : PushdownForkStep Q Γ Sym
  | union : PushdownForkStep Q Γ Sym → PushdownForkStep Q Γ Sym → PushdownForkStep Q Γ Sym

/-- N-ary `union` for `PushdownForkStep`. -/
@[expose] def PushdownForkStep.unionList {Q Γ Sym : Type*} :
    List (PushdownForkStep Q Γ Sym) → PushdownForkStep Q Γ Sym
  | [] => .fail | b :: bs => .union b (unionList bs)

/-- Embed any finite-syntax LIFO `PushdownForkStep` into `OneWayForkStep (Q × List Γ) (Option Sym)`.
-/
@[expose] def PushdownForkStep.toOneWayFork {Q Γ Sym : Type*} :
    PushdownForkStep Q Γ Sym → OneWayForkStep (Q × List Γ) (Option Sym)
  | .writeState q' => .chooseSack fun ⟨_, stk⟩ ↦ .writeSack (q', stk)
  | .replaceTop repl => .chooseSack fun ⟨q, stk⟩ ↦
      match stk with | [] => .fail | _ :: tail => .writeSack (q, repl ++ tail)
  | .outStep => .outStep
  | .chooseSymbol br => .chooseSymbol fun sym? ↦ (br sym?).toOneWayFork
  | .chooseTop br => .chooseSack fun ⟨q, stk⟩ ↦ (br q stk.head?).toOneWayFork
  | .seq s₁ s₂ => .seq s₁.toOneWayFork s₂.toOneWayFork
  | .fail => .fail
  | .union b₁ b₂ => .union b₁.toOneWayFork b₂.toOneWayFork

theorem PushdownForkStep.toOneWayFork_isReadOnly {Q Γ Sym : Type*}
    (s : PushdownForkStep Q Γ Sym) : s.toOneWayFork.IsReadOnly := by
  induction s with
  | writeState _ => intro ⟨_, _⟩; trivial
  | replaceTop _ => intro ⟨_, stk⟩; cases stk <;> trivial
  | outStep | fail => trivial
  | chooseSymbol _ ih => exact ih
  | chooseTop _ ih => intro ⟨q, stk⟩; exact ih q stk.head?
  | seq _ _ ih₁ ih₂ | union _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

private theorem PushdownForkStep.toOneWayFork_unionList {Q Γ Sym : Type*}
    (bs : List (PushdownForkStep Q Γ Sym)) :
    (PushdownForkStep.unionList bs).toOneWayFork =
      OneWayForkStep.unionList (bs.map PushdownForkStep.toOneWayFork) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [PushdownForkStep.unionList, OneWayForkStep.unionList, toOneWayFork, ih]

/-- Compile any finitely branching `Language.PushdownAutomaton Symbol Q Γ` into a finite-syntax
LIFO `PushdownForkStep Q Γ Symbol` (`Ψ \ {in}`, `main.tex:531`). -/
@[expose] noncomputable def compilePDAStep {Symbol Q Γ : Type*}
    (P : Language.PushdownAutomaton Symbol Q Γ) (hfin : ∀ q a g, (P.step q a g).Finite) :
    PushdownForkStep Q Γ Symbol :=
  .chooseTop fun q g? ↦ match g? with
    | none => .fail
    | some g =>
      let eps := (hfin q none g).toFinset.toList.map fun p : Q × List Γ ↦
        .seq (.writeState p.1) (.replaceTop p.2)
      let rd := .chooseSymbol fun sym? ↦ match sym? with
        | none => .fail
        | some a => .unionList ((hfin q (some a) g).toFinset.toList.map fun p : Q × List Γ ↦
            .seq (.seq (.writeState p.1) (.replaceTop p.2)) .outStep)
      .union (.unionList eps) rd

/-- Compile any finitely branching `Language.PushdownAutomaton Symbol Q Γ` into an `in()`-free
branching Gremlin traversal (`OneWayForkStep`, `Ψ \ {in}`, `main.tex:531`). -/
@[expose] noncomputable def compilePDA {Symbol Q Γ : Type*}
    (P : Language.PushdownAutomaton Symbol Q Γ) (hfin : ∀ q a g, (P.step q a g).Finite) :
    OneWayForkStep (Q × List Γ) (Option Symbol) := (compilePDAStep P hfin).toOneWayFork

private theorem evalOne_unionList_pushdown {V E Q Γ Sym : Type*} [DecidableEq V]
    (outL : V → List V) (bs : List (PushdownForkStep Q Γ Sym))
    (G : PropertyGraph V E Unit (Option Sym)) (t : Traverser V Unit Unit (Q × List Γ)) :
    ((OneWayForkStep.unionList (bs.map PushdownForkStep.toOneWayFork)).evalOne outL G t).2 =
      bs.flatMap fun b ↦ (b.toOneWayFork.evalOne outL G t).2 := by
  rw [OneWayForkStep.evalOne_unionList_of_isReadOnly outL _ (by
    intro b hb; rcases List.mem_map.mp hb with ⟨x, _, rfl⟩; exact x.toOneWayFork_isReadOnly),
    List.flatMap_map]

private theorem mem_compilePDA_evalOne_iff {Symbol Q Γ : Type*}
    (P : Language.PushdownAutomaton Symbol Q Γ) (hfin : ∀ q a g, (P.step q a g).Finite)
    (w : List Symbol) (t t' : Traverser ℤ Unit Unit (Q × List Γ)) :
    t' ∈ ((compilePDA P hfin).evalOne lineOut (tapeLineGraph (wordTape w)) t).2 ↔
      ∃ g tail, t.sack.2 = g :: tail ∧
        ((∃ q' repl, (q', repl) ∈ P.step t.sack.1 none g ∧ t' = t.withSack (q', repl ++ tail)) ∨
          (∃ a, wordTape w t.loc = some a ∧ ∃ q' repl, (q', repl) ∈ P.step t.sack.1 (some a) g ∧
            t' = (t.withSack (q', repl ++ tail)).moveTo (t.loc + 1))) := by
  rcases t with ⟨loc, pc, path, bulk, ⟨q, stk⟩, loops⟩
  cases stk with
  | nil => simp [compilePDA, compilePDAStep, PushdownForkStep.toOneWayFork, OneWayForkStep.evalOne]
  | cons g tail =>
    have hro : (OneWayForkStep.unionList (((hfin q none g).toFinset.toList.map
        fun p : Q × List Γ ↦ (PushdownForkStep.seq (.writeState p.1) (.replaceTop p.2) :
          PushdownForkStep Q Γ Symbol)).map PushdownForkStep.toOneWayFork)).IsReadOnly :=
      OneWayForkStep.isReadOnly_unionList _ fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨x, _, rfl⟩; exact x.toOneWayFork_isReadOnly
    let t0 : Traverser ℤ Unit Unit (Q × List Γ) := ⟨loc, pc, path, bulk, (q, g :: tail), loops⟩
    have heps : ∀ (q' : Q) (repl : List Γ),
        ((PushdownForkStep.seq (.writeState q') (.replaceTop repl) :
          PushdownForkStep Q Γ Symbol).toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w))
          t0).2 = [Traverser.withSack t0 (q', repl ++ tail)] := fun _ _ ↦ rfl
    have hrd : ∀ (q' : Q) (repl : List Γ),
        ((PushdownForkStep.seq (.seq (.writeState q') (.replaceTop repl)) .outStep :
          PushdownForkStep Q Γ Symbol).toOneWayFork.evalOne lineOut (tapeLineGraph (wordTape w))
          t0).2 = [(Traverser.withSack t0 (q', repl ++ tail)).moveTo (loc + 1)] := fun _ _ ↦ by
      simp [PushdownForkStep.toOneWayFork, OneWayForkStep.evalOne, lineOut_apply]; rfl
    simp only [compilePDA, compilePDAStep, PushdownForkStep.toOneWayFork, OneWayForkStep.evalOne,
      List.head?_cons, PushdownForkStep.toOneWayFork_unionList]
    rw [OneWayForkStep.evalOne_fst_of_isReadOnly lineOut hro, List.mem_append,
      evalOne_unionList_pushdown]
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
      Prod.exists]
    constructor
    · rintro (⟨b, ⟨q', repl, hmem, rfl⟩, ht'⟩ | hread)
      · rw [heps, List.mem_singleton] at ht'; exact ⟨g, tail, rfl, Or.inl ⟨q', repl, hmem, ht'⟩⟩
      · simp only [vertexProp_tapeLineGraph] at hread
        cases hwt : wordTape w loc with
        | none =>
          rw [hwt] at hread; simp [PushdownForkStep.toOneWayFork, OneWayForkStep.evalOne] at hread
        | some a =>
          rw [hwt, PushdownForkStep.toOneWayFork_unionList, evalOne_unionList_pushdown] at hread
          simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
            Prod.exists] at hread
          rcases hread with ⟨b, ⟨q', repl, hmem, rfl⟩, ht'⟩
          rw [hrd, List.mem_singleton] at ht'
          exact ⟨g, tail, rfl, Or.inr ⟨a, rfl, q', repl, hmem, ht'⟩⟩
    · rintro ⟨_, _, hstk, ⟨q', repl, hmem, ht'⟩ | ⟨a, hwt, q', repl, hmem, ht'⟩⟩
      · rcases List.cons.inj hstk with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, ⟨q', repl, hmem, rfl⟩, by rw [heps, List.mem_singleton]; exact ht'⟩
      · rcases List.cons.inj hstk with ⟨rfl, rfl⟩
        refine Or.inr ?_; simp only [vertexProp_tapeLineGraph]; rw [hwt]
        rw [PushdownForkStep.toOneWayFork_unionList, evalOne_unionList_pushdown]
        simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
          Prod.exists]
        exact ⟨_, ⟨q', repl, hmem, rfl⟩, by rw [hrd, List.mem_singleton]; exact ht'⟩

private theorem iterate_eval_mem_iff_relatesInSteps {V E Q Γ : Type*} [DecidableEq V]
    (outL : V → List V) (s : OneWayForkStep Q Γ) (hs : s.IsReadOnly)
    (G : PropertyGraph V E Unit Γ) (t₀ : Traverser V Unit Unit Q) (n : ℕ)
    (t_f : Traverser V Unit Unit Q) :
    t_f ∈ (fun T ↦ (s.eval outL G T).2)^[n] [t₀] ↔
      Relation.RelatesInSteps (fun a b ↦ b ∈ (s.evalOne outL G a).2) t₀ t_f n := by
  induction n generalizing t_f with
  | zero => simp only [Function.iterate_zero_apply, List.mem_singleton]
            exact ⟨fun h ↦ h ▸ .refl _, fun h ↦ by cases h; rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', OneWayForkStep.eval_snd_of_isReadOnly outL hs,
      List.mem_flatMap]
    exact ⟨fun ⟨_, htm, htf⟩ ↦ .tail _ _ _ _ ((ih _).mp htm) htf,
      fun h ↦ by cases h with | tail _ _ _ hp hs => exact ⟨_, (ih _).mpr hp, hs⟩⟩

/-- **Pushdown Gremlin simulates general PDA / Context-Free Languages (`main.tex:531`)**:
Every finitely branching `Language.PushdownAutomaton Symbol Q Γ` is simulated by the `in()`-free
branching Gremlin machine `compilePDA P hfin` over `tapeLineGraph (wordTape w)`. -/
theorem gremlin_simulates_pda {Symbol Q Γ : Type*}
    (P : Language.PushdownAutomaton Symbol Q Γ) (hfin : ∀ q a g, (P.step q a g).Finite)
    (w : List Symbol) :
    w ∈ P.accepts ↔
      ∃ n t_f,
        t_f ∈ (fun T ↦ ((compilePDA P hfin).eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
            [Traverser.init 0 (some ()) (P.start, [P.initStack])] ∧
        t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ P.accept := by
  let pdaGStep :
      Traverser ℤ Unit Unit (Q × List Γ) → Traverser ℤ Unit Unit (Q × List Γ) → Prop :=
    fun t₁ t₂ ↦ t₂ ∈ ((compilePDA P hfin).evalOne lineOut (tapeLineGraph (wordTape w)) t₁).2
  let toCfg : Traverser ℤ Unit Unit (Q × List Γ) → Q × List Symbol × List Γ :=
    fun t ↦ (t.sack.1, w.drop t.loc.toNat, t.sack.2)
  have hfwd : ∀ t₁ t₂, pdaGStep t₁ t₂ → 0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) →
      P.Step (toCfg t₁) (toCfg t₂) ∧ 0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
    intro t₁ t₂ hst h0 hle
    rw [show pdaGStep t₁ t₂ ↔ _ from mem_compilePDA_evalOne_iff P hfin w t₁ t₂] at hst
    rcases hst with ⟨g, tail, hstk, ⟨q', repl, hmem, ht₂⟩ | ⟨a, hwt, q', repl, hmem, ht₂⟩⟩
    · subst ht₂; refine ⟨?_, h0, hle⟩
      rw [show toCfg t₁ = (t₁.sack.1, w.drop t₁.loc.toNat, g :: tail) by simp [toCfg, hstk]]
      exact Language.PushdownAutomaton.Step.eps hmem
    · subst ht₂
      have hget : w[t₁.loc.toNat]? = some a := by rwa [← Int.toNat_of_nonneg h0] at hwt
      have hlt : t₁.loc.toNat < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hdrop : w.drop t₁.loc.toNat = a :: w.drop (t₁.loc.toNat + 1) := by
        rw [← Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)]
        exact List.drop_eq_getElem_cons hlt
      have htoNat : (t₁.loc + 1).toNat = t₁.loc.toNat + 1 := by omega
      refine ⟨?_, by simp; omega, by simp; omega⟩
      rw [show toCfg t₁ = (t₁.sack.1, a :: w.drop (t₁.loc.toNat + 1), g :: tail) by
        simp [toCfg, hstk, hdrop],
        show toCfg ((t₁.withSack (q', repl ++ tail)).moveTo (t₁.loc + 1)) =
          (q', w.drop (t₁.loc.toNat + 1), repl ++ tail) by simp [toCfg, htoNat]]
      exact Language.PushdownAutomaton.Step.read hmem
  have hbwd : ∀ t₁ c₂, 0 ≤ t₁.loc → t₁.loc ≤ (w.length : ℤ) → P.Step (toCfg t₁) c₂ →
      ∃ t₂, pdaGStep t₁ t₂ ∧ toCfg t₂ = c₂ ∧ 0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
    intro t₁ c₂ h0 hle hstep; generalize hc₁ : toCfg t₁ = c₁ at hstep
    cases hstep with
    | @eps q q' u g repl tail hmem =>
      have hu₁ : w.drop t₁.loc.toNat = u := congrArg (fun x ↦ x.2.1) hc₁
      refine ⟨t₁.withSack (q', repl ++ tail), ?_, by simp [toCfg, hu₁], h0, hle⟩
      rw [show pdaGStep _ _ ↔ _ from mem_compilePDA_evalOne_iff P hfin w t₁ _]
      exact ⟨g, tail, congrArg (fun x ↦ x.2.2) hc₁,
        Or.inl ⟨q', repl, (congrArg Prod.fst hc₁) ▸ hmem, rfl⟩⟩
    | @read q q' a u g repl tail hmem =>
      have hdrop : w.drop t₁.loc.toNat = a :: u := congrArg (fun x ↦ x.2.1) hc₁
      have hlt : t₁.loc.toNat < w.length := by
        by_contra hge; rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
      have hcons := List.drop_eq_getElem_cons hlt; rw [hdrop] at hcons
      have hwt : wordTape w t₁.loc = some a := by
        rw [← Int.toNat_of_nonneg h0]; change w[t₁.loc.toNat]? = some a
        rw [List.getElem?_eq_getElem hlt, (List.cons.inj hcons).1.symm]
      have htoNat : (t₁.loc + 1).toNat = t₁.loc.toNat + 1 := by omega
      refine ⟨(t₁.withSack (q', repl ++ tail)).moveTo (t₁.loc + 1), ?_,
        by simp [toCfg, htoNat, (List.cons.inj hcons).2.symm], by simp; omega, by simp; omega⟩
      rw [show pdaGStep _ _ ↔ _ from mem_compilePDA_evalOne_iff P hfin w t₁ _]
      exact ⟨g, tail, congrArg (fun x ↦ x.2.2) hc₁,
        Or.inr ⟨a, hwt, q', repl, (congrArg Prod.fst hc₁) ▸ hmem, rfl⟩⟩
  simp only [Language.PushdownAutomaton.mem_accepts_iff]; constructor
  · rintro ⟨q, hq, γ, hsteps⟩
    have hlift : ∀ c₁ c₂, P.Steps c₁ c₂ → ∀ t₁, toCfg t₁ = c₁ → 0 ≤ t₁.loc →
        t₁.loc ≤ (w.length : ℤ) → ∃ t₂, Relation.ReflTransGen pdaGStep t₁ t₂ ∧
          toCfg t₂ = c₂ ∧ 0 ≤ t₂.loc ∧ t₂.loc ≤ (w.length : ℤ) := by
      intro c₁ c₂ hr; rw [Language.PushdownAutomaton.steps_def] at hr; induction hr with
      | refl => intro t₁ hEq h0 hle; exact ⟨t₁, .refl, hEq, h0, hle⟩
      | @tail b c _ hbc ih =>
        intro t₁ hEq h0 hle; obtain ⟨t_b, hrb, hEq_b, h0b, hleb⟩ := ih t₁ hEq h0 hle
        rw [← hEq_b] at hbc; obtain ⟨t_c, hstc, hEq_c, h0c, hlec⟩ := hbwd t_b c h0b hleb hbc
        exact ⟨t_c, hrb.tail hstc, hEq_c, h0c, hlec⟩
    obtain ⟨t_f, hrf, hEq_f, _, _⟩ := hlift (P.start, w, [P.initStack]) (q, [], γ) hsteps
      (Traverser.init 0 (some ()) (P.start, [P.initStack])) rfl (le_refl 0) (Int.natCast_nonneg _)
    obtain ⟨n, hn⟩ := hrf.relatesInSteps
    have hge : w.length ≤ t_f.loc.toNat := List.drop_eq_nil_iff.mp (congrArg (fun x ↦ x.2.1) hEq_f)
    exact ⟨n, t_f, (iterate_eval_mem_iff_relatesInSteps lineOut (compilePDA P hfin)
      (compilePDAStep P hfin).toOneWayFork_isReadOnly (tapeLineGraph (wordTape w))
      (Traverser.init 0 (some ()) (P.start, [P.initStack])) n t_f).mpr hn,
      by omega, (congrArg Prod.fst hEq_f) ▸ hq⟩
  · rintro ⟨n, t_f, hmem, hloc, hacc⟩
    have hn := (iterate_eval_mem_iff_relatesInSteps lineOut (compilePDA P hfin)
      (compilePDAStep P hfin).toOneWayFork_isReadOnly (tapeLineGraph (wordTape w))
      (Traverser.init 0 (some ()) (P.start, [P.initStack])) n t_f).mp hmem
    have hproj : ∀ t₁ t₂, Relation.ReflTransGen pdaGStep t₁ t₂ → 0 ≤ t₁.loc →
        t₁.loc ≤ (w.length : ℤ) → P.Steps (toCfg t₁) (toCfg t₂) ∧ 0 ≤ t₂.loc ∧
          t₂.loc ≤ (w.length : ℤ) := by
      intro t₁ t₂ hr; induction hr with
      | refl => intro h0 hle; exact ⟨Language.PushdownAutomaton.Steps.refl _, h0, hle⟩
      | @tail b c _ hbc ih =>
        intro h0 hle; obtain ⟨hrb, h0b, hleb⟩ := ih h0 hle
        obtain ⟨hstc, h0c, hlec⟩ := hfwd b c hbc h0b hleb; exact ⟨hrb.tail hstc, h0c, hlec⟩
    obtain ⟨hsteps, _, _⟩ := hproj _ t_f hn.reflTransGen (le_refl 0) (Int.natCast_nonneg _)
    have hdropNil : w.drop t_f.loc.toNat = [] := by rw [hloc, Int.toNat_natCast, List.drop_length]
    exact ⟨t_f.sack.1, hacc, t_f.sack.2, by simpa [toCfg, hdropNil] using hsteps⟩

/-- **Pushdown Gremlin = Context-Free Languages (`main.tex:531`)**: Every context-free language
`L : Language Symbol` (`Language.IsContextFree`) over a finite alphabet is recognized by a
finite-syntax LIFO `in()`-free branching Gremlin traversal machine (`PushdownForkStep`, `Ψ \ {in}`)
with finite control states `Q` and finite stack alphabet `Γ`. -/
theorem gremlin_recognizes_cfl {Symbol : Type*} [Finite Symbol] {L : Language Symbol}
    (hL : L.IsContextFree) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : Fintype Γ) (prog : PushdownForkStep Q Γ Symbol)
      (q₀ : Q) (z₀ : Γ) (accept : Set Q),
      ∀ w : List Symbol, w ∈ L ↔ ∃ n t_f,
        t_f ∈ (fun T ↦ (prog.toOneWayFork.eval lineOut (tapeLineGraph (wordTape w)) T).2)^[n]
          [Traverser.init 0 (some ()) (q₀, [z₀])] ∧
        t_f.loc = (w.length : ℤ) ∧ t_f.sack.1 ∈ accept := by
  have hpda := (Language.isPDARecognizable_iff_isContextFree L).mpr hL
  rw [Language.isPDARecognizable_def] at hpda
  rcases hpda with ⟨Q, Γ, hFinQ, hFinΓ, P, hfin, hlang⟩
  refine ⟨Q, Γ, hFinQ, hFinΓ, compilePDAStep P hfin, P.start, P.initStack, P.accept, fun w ↦ ?_⟩
  rw [← hlang]; exact gremlin_simulates_pda P hfin w

end Papers.arxiv_1508_03843

end
