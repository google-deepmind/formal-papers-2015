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

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import CslibFrontier.Foundations.Data.BiTape
public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Papers.arxiv_1508_03843.Defs

import CslibFrontier.Computability.Machines.Turing.SingleTape.PostTuringMachine

/-!
# Minimal Gremlin Machines, Turing Completeness, and 3-State Busy Beaver

This module formalizes Section 6.1 of Marko A. Rodriguez, *The Gremlin Graph Traversal Machine
and Language* (`arXiv:1508.03843v1`, `main.tex:536-591`):

* Minimal 8-step Gremlin instruction set (`MinimalStep`, `MinimalProgram`, `main.tex:556-567`)
  evaluated over any `PropertyGraph` equipped with a sound local neighbor index `LocalGraphNav`.
* Bi-infinite tape line graph `tapeLineGraph` (`main.tex:555`) with unique incoming/outgoing
  neighbors at every vertex `v : ℤ`.
* **Main Theorem (`gremlin_turing_complete`, Theorem @ `main.tex:551-553`)**: Every 5-tuple
  Turing machine `M = (Q, F, Γ, Σ, δ)` (`main.tex:538-550`) is simulated in exact lockstep by a
  minimal Gremlin traversal machine preserving traverser-set cardinality `1` at every step.
* Upstream bridges to `Cslib.Turing.SingleTapeTM` (`gremlin_simulates_singleTapeTM`), Mathlib's
  `Turing.TM0` (`gremlin_simulates_tm0`), and partial recursive functions `Nat.Partrec'`
  (`gremlin_computes_partrec`).
* Concrete verification of Rodriguez's 3-state Busy Beaver Gremlin traversal (`main.tex:571-591`),
  halting in 13 iterations in state `HALT` at vertex `2` with six `1`-cells on `[-2, 3]`.
-/

public section

namespace Papers.arxiv_1508_03843

/-! ## Helper Lemmas on `RelatesInSteps` and `Turing.Tape` -/

private theorem relatesInSteps_succ_head_iff {α : Type*} {r : α → α → Prop} {a c : α} {n : ℕ} :
    Relation.RelatesInSteps r a c (n + 1) ↔
      ∃ b, r a b ∧ Relation.RelatesInSteps r b c n := by
  constructor
  · intro h
    induction n generalizing c with
    | zero =>
      cases h with
      | tail _ mid _ h0 hstep =>
        cases h0
        exact ⟨c, hstep, Relation.RelatesInSteps.refl c⟩
    | succ n ih =>
      cases h with
      | tail _ mid _ hprev hstep =>
        obtain ⟨b, hab, hbm⟩ := ih hprev
        exact ⟨b, hab, Relation.RelatesInSteps.tail _ _ _ _ hbm hstep⟩
  · rintro ⟨b, hab, hbc⟩
    exact Relation.RelatesInSteps.head _ _ _ _ hab hbc

private theorem tape_ext_of_nth {Γ : Type*} [Inhabited Γ] {T₁ T₂ : _root_.Turing.Tape Γ}
    (h : ∀ i : ℤ, T₁.nth i = T₂.nth i) : T₁ = T₂ := by
  rcases T₁ with ⟨h₁, l₁, r₁⟩
  rcases T₂ with ⟨h₂, l₂, r₂⟩
  have hh : h₁ = h₂ := h 0
  have hl : l₁ = l₂ := _root_.Turing.ListBlank.ext fun n ↦ h (-(n + 1 : ℕ))
  have hr : r₁ = r₂ := _root_.Turing.ListBlank.ext fun n ↦ h ((n + 1 : ℕ) : ℤ)
  subst hh; subst hl; subst hr
  rfl

/-! ## Section 6.1: Local Graph Navigation and the Minimal 8-Step Instruction Set -/

/-- Sound and complete local outgoing/incoming neighbor lists for a (possibly infinite)
`PropertyGraph`, coupling operational traversal directly to `G.OutAdj`. -/
structure LocalGraphNav {V E K P : Type*} (G : PropertyGraph V E K P) where
  /-- Outgoing neighbors of vertex `u`. -/
  outList : V → List V
  /-- Incoming neighbors of vertex `v`. -/
  inList : V → List V
  /-- Soundness and completeness of `outList`. -/
  mem_outList_iff : ∀ u v, v ∈ outList u ↔ G.OutAdj u v
  /-- Soundness and completeness of `inList`. -/
  mem_inList_iff : ∀ u v, u ∈ inList v ↔ G.OutAdj u v

/-- Property mutations preserve graph topology and therefore preserve `LocalGraphNav`. -/
@[expose] def LocalGraphNav.setVertexProp {V E K P : Type*} [DecidableEq V] [DecidableEq K]
    {G : PropertyGraph V E K P} (nav : LocalGraphNav G) (v : V) (k : K) (p : P) :
    LocalGraphNav (G.setVertexProp v k p) where
  outList := nav.outList
  inList := nav.inList
  mem_outList_iff := nav.mem_outList_iff
  mem_inList_iff := nav.mem_inList_iff

/-- The minimal Turing-complete Gremlin step language (`main.tex:556-567`):
`property("symbol", γ)`, `sack(q)`, `in()`, `out()`, `choose(values("symbol"))`,
`choose(sack())`, and sequential composition `seq`. -/
inductive MinimalStep (Q Γ : Type*)
  /-- `property("symbol", γ)` (`sideEffect : V → V`, write tape). -/
  | propertySymbol : Γ → MinimalStep Q Γ
  /-- `sack(q)` (`sideEffect : V → V`, write state). -/
  | writeSack : Q → MinimalStep Q Γ
  /-- `in()` (`map/flatMap : V → V`, move left). -/
  | inStep : MinimalStep Q Γ
  /-- `out()` (`map/flatMap : V → V`, move right). -/
  | outStep : MinimalStep Q Γ
  /-- `choose(values("symbol")).option(γ, ...)` (`branch`, read tape & dispatch). -/
  | chooseSymbol : (Γ → MinimalStep Q Γ) → MinimalStep Q Γ
  /-- `choose(sack()).option(q, ...)` (`branch`, read state & dispatch). -/
  | chooseSack : (Q → MinimalStep Q Γ) → MinimalStep Q Γ
  /-- Linear sequential composition `s₁.s₂` (`main.tex:59`). -/
  | seq : MinimalStep Q Γ → MinimalStep Q Γ → MinimalStep Q Γ

/-- A minimal Gremlin traversal machine program `repeat(body).until(haltPred)`
(`main.tex:563,575-590`). -/
structure MinimalProgram (Q Γ : Type*) where
  /-- Loop body executed at each repeat iteration. -/
  body : MinimalStep Q Γ
  /-- Halting predicate evaluated on `sack()` (`until(sack().is(...))`). -/
  haltPred : Q → Bool

/-- Evaluate a `MinimalStep` on a single traverser over a `PropertyGraph` with `LocalGraphNav`
(updating the graph via `propertySymbol` and producing output traversers). -/
@[expose] def MinimalStep.evalOne {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) :
    MinimalStep Q Γ → PropertyGraph V E Unit Γ → Traverser V Unit Unit Q →
      PropertyGraph V E Unit Γ × List (Traverser V Unit Unit Q)
  | .propertySymbol γ, G, t =>
    (G.setVertexProp t.loc () γ, [t])
  | .writeSack q, G, t =>
    (G, [t.withSack q])
  | .inStep, G, t =>
    (G, (inL t.loc).map fun u ↦ t.moveTo u)
  | .outStep, G, t =>
    (G, (outL t.loc).map fun w ↦ t.moveTo w)
  | .chooseSymbol br, G, t =>
    match G.vertexProp t.loc () with
    | some γ => (br γ).evalOne outL inL G t
    | none => (G, [])
  | .chooseSack br, G, t =>
    (br t.sack).evalOne outL inL G t
  | .seq s₁ s₂, G, t =>
    let (G₁, T₁) := s₁.evalOne outL inL G t
    statefulFlatMap (s₂.evalOne outL inL) G₁ T₁

/-- Evaluate a `MinimalStep` across a traverser list via stateful `flatMap`. -/
@[expose] def MinimalStep.eval {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (s : MinimalStep Q Γ)
    (G : PropertyGraph V E Unit Γ) (T : List (Traverser V Unit Unit Q)) :
    PropertyGraph V E Unit Γ × List (Traverser V Unit Unit Q) :=
  statefulFlatMap (s.evalOne outL inL) G T

@[simp]
theorem MinimalStep.eval_singleton {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (s : MinimalStep Q Γ)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    s.eval outL inL G [t] = s.evalOne outL inL G t := by
  cases G; cases t
  simp [MinimalStep.eval]

@[simp]
theorem MinimalStep.evalOne_propertySymbol {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (γ : Γ) (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.propertySymbol γ).evalOne outL inL G t = (G.setVertexProp t.loc () γ, [t]) := rfl

@[simp]
theorem MinimalStep.evalOne_writeSack {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (q : Q) (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.writeSack q).evalOne outL inL G t = (G, [t.withSack q]) := rfl

@[simp]
theorem MinimalStep.evalOne_inStep {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.inStep (Q := Q) (Γ := Γ)).evalOne outL inL G t =
      (G, (inL t.loc).map fun u ↦ t.moveTo u) := rfl

@[simp]
theorem MinimalStep.evalOne_outStep {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.outStep (Q := Q) (Γ := Γ)).evalOne outL inL G t =
      (G, (outL t.loc).map fun w ↦ t.moveTo w) := rfl

@[simp]
theorem MinimalStep.evalOne_chooseSymbol {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (br : Γ → MinimalStep Q Γ)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.chooseSymbol br).evalOne outL inL G t =
      match G.vertexProp t.loc () with
      | some γ => (br γ).evalOne outL inL G t
      | none => (G, []) := by
  cases h : G.vertexProp t.loc () <;> simp [evalOne, h]

@[simp]
theorem MinimalStep.evalOne_chooseSack {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (br : Q → MinimalStep Q Γ)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.chooseSack br).evalOne outL inL G t = (br t.sack).evalOne outL inL G t := rfl

@[simp]
theorem MinimalStep.evalOne_seq {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (s₁ s₂ : MinimalStep Q Γ)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) :
    (MinimalStep.seq s₁ s₂).evalOne outL inL G t =
      let (G₁, T₁) := s₁.evalOne outL inL G t
      statefulFlatMap (s₂.evalOne outL inL) G₁ T₁ := rfl

/-- Full configuration of a minimal Gremlin machine `(G, T)` over a `PropertyGraph`. -/
structure MinimalMachineCfg (V E Q Γ : Type*) where
  /-- Current property graph `G`. -/
  graph : PropertyGraph V E Unit Γ
  /-- Current traverser collection `T`. -/
  traversers : List (Traverser V Unit Unit Q)

/-- One `repeat(body).until(haltPred)` macro-step of a `MinimalProgram`: halts (`none`) when
every traverser satisfies `haltPred t.sack` (including when `T = []`), and otherwise increments
loop counters and runs `body`. -/
@[expose] def MinimalProgram.step {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (prog : MinimalProgram Q Γ)
    (cfg : MinimalMachineCfg V E Q Γ) : Option (MinimalMachineCfg V E Q Γ) :=
  if cfg.traversers.all (fun t ↦ prog.haltPred t.sack) then
    none
  else
    let (G', T') := prog.body.eval outL inL cfg.graph (cfg.traversers.map Traverser.incLoops)
    some ⟨G', T'⟩

theorem MinimalProgram.step_singleton_of_halt {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (prog : MinimalProgram Q Γ)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q) (h : prog.haltPred t.sack = true) :
    prog.step outL inL ⟨G, [t]⟩ = none := by
  cases prog; cases G; cases t
  dsimp at h
  simp [MinimalProgram.step, h]

theorem MinimalProgram.step_singleton_of_not_halt {V E Q Γ : Type*} [DecidableEq V]
    (outL inL : V → List V) (prog : MinimalProgram Q Γ)
    (G : PropertyGraph V E Unit Γ) (t : Traverser V Unit Unit Q)
    (h : prog.haltPred t.sack = false) :
    prog.step outL inL ⟨G, [t]⟩ =
      let (G', T') := prog.body.evalOne outL inL G t.incLoops
      some ⟨G', T'⟩ := by
  simp [MinimalProgram.step, h]

/-! ## Bi-Infinite Tape Line Graph (`main.tex:555`) -/

/-- The bi-infinite line graph `G` representing a Turing machine tape (`main.tex:555`):
vertices are `ℤ`, each vertex `i` has one incoming edge from `i - 1`, one outgoing edge to
`i + 1`, and `"symbol"` property `tape i`. -/
@[expose] def tapeLineGraph {Γ : Type*} (tape : ℤ → Γ) : PropertyGraph ℤ ℤ Unit Γ where
  vertices := Set.univ
  edges := Set.univ
  src i := i
  dst i := i + 1
  src_mem _ _ := trivial
  dst_mem _ _ := trivial
  prop x _ :=
    match x with
    | .inl v => some (tape v)
    | .inr _ => none

/-- Exact `LocalGraphNav` for `tapeLineGraph`, witnessing that every vertex `v : ℤ` has unique
outgoing neighbor `v + 1` and unique incoming neighbor `v - 1`. -/
@[expose] def tapeLineNav {Γ : Type*} (tape : ℤ → Γ) : LocalGraphNav (tapeLineGraph tape) where
  outList v := [v + 1]
  inList v := [v - 1]
  mem_outList_iff u v := by
    simp only [List.mem_singleton, PropertyGraph.mem_outAdj_iff, tapeLineGraph, Set.mem_univ,
      true_and]
    constructor
    · rintro rfl; exact ⟨u, rfl, rfl⟩
    · rintro ⟨e, rfl, rfl⟩; rfl
  mem_inList_iff u v := by
    simp only [List.mem_singleton, PropertyGraph.mem_outAdj_iff, tapeLineGraph, Set.mem_univ,
      true_and]
    constructor
    · rintro rfl; exact ⟨v - 1, rfl, by omega⟩
    · rintro ⟨e, rfl, rfl⟩; omega

/-- Reading the `"symbol"` property on `tapeLineGraph tape` at `v` returns `some (tape v)`. -/
@[simp]
theorem vertexProp_tapeLineGraph {Γ : Type*} (tape : ℤ → Γ) (v : ℤ) :
    (tapeLineGraph tape).vertexProp v () = some (tape v) := rfl

/-- Mutating the `"symbol"` property at cell `pos` on `tapeLineGraph tape` produces
`tapeLineGraph (Function.update tape pos γ)`. -/
theorem tapeLineGraph_setVertexProp {Γ : Type*} (tape : ℤ → Γ) (pos : ℤ) (γ : Γ) :
    (tapeLineGraph tape).setVertexProp pos () γ =
      tapeLineGraph (Function.update tape pos γ) := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inl v =>
      simp only [PropertyGraph.prop_inl_setVertexProp, tapeLineGraph, Function.update_apply]
      by_cases hv : v = pos <;> simp [hv]
    | inr e =>
      rfl

/-- Canonical `outList` for the bi-infinite line graph (`v ↦ [v + 1]`). -/
@[expose] def lineOut (v : ℤ) : List ℤ := [v + 1]

/-- Canonical `inList` for the bi-infinite line graph (`v ↦ [v - 1]`). -/
@[expose] def lineIn (v : ℤ) : List ℤ := [v - 1]

@[simp]
theorem lineOut_apply (v : ℤ) : lineOut v = [v + 1] := rfl

@[simp]
theorem lineIn_apply (v : ℤ) : lineIn v = [v - 1] := rfl

/-- Move an integer tape head left (`-1`) or right (`+1`). -/
@[expose] def moveHead (pos : ℤ) : _root_.Turing.Dir → ℤ
  | .left => pos - 1
  | .right => pos + 1

@[simp]
theorem moveHead_left (pos : ℤ) : moveHead pos .left = pos - 1 := rfl

@[simp]
theorem moveHead_right (pos : ℤ) : moveHead pos .right = pos + 1 := rfl

/-- Translate a Turing tape head direction `{L, R}` into `in()` or `out()` (`main.tex:564-565`). -/
@[expose] def dirToMinimalStep {Q Γ : Type*} : _root_.Turing.Dir → MinimalStep Q Γ
  | .left => .inStep
  | .right => .outStep

@[simp]
theorem evalOne_dirToMinimalStep {Q Γ : Type*} (d : _root_.Turing.Dir)
    (G : PropertyGraph ℤ ℤ Unit Γ) (t : Traverser ℤ Unit Unit Q) :
    (dirToMinimalStep d).evalOne lineOut lineIn G t = (G, [t.moveTo (moveHead t.loc d)]) := by
  cases G; cases t; cases d <;> rfl

/-! ## 5-Tuple Turing Machine (`main.tex:538-550`) & Main Theorem (`main.tex:551-569`) -/

/-- A single-headed 5-tuple Turing machine `M = (Q, F, Γ, Σ, δ)` (`main.tex:538-550`), where
`halt` is the set `F ⊆ Q` of legal halt states, `blank ∈ Γ` is the default tape symbol, and
`delta : ((Q \ F) × Γ) → (Q × Γ × {L, R})` is the transition function. -/
structure TuringMachine5 (Q Γ : Type*) where
  /-- Set of legal halt states `F ⊆ Q`. -/
  halt : Set Q
  /-- Blank tape symbol in `Γ`. -/
  blank : Γ
  /-- Transition function `δ : ((Q \ F) × Γ) → (Q × Γ × {L, R})`. -/
  delta : (q : Q) → q ∉ halt → Γ → Q × Γ × _root_.Turing.Dir

/-- Instantaneous configuration `(q, head, tape)` of a 5-tuple Turing machine. -/
@[ext]
structure TM5Cfg (Q Γ : Type*) where
  /-- Current machine control state `q ∈ Q`. -/
  state : Q
  /-- Current integer cell index of the tape head. -/
  head : ℤ
  /-- Tape contents mapping each cell `ℤ` to its symbol in `Γ`. -/
  tape : ℤ → Γ

/-- Initialize a 5-tuple Turing machine tape with input word `input : List Γ` placed on cells
`0, 1, ..., input.length - 1` and `M.blank` elsewhere (`main.tex:542,555`). -/
@[expose] def initTape5 {Q Γ : Type*} (M : TuringMachine5 Q Γ) (input : List Γ) : ℤ → Γ
  | .ofNat n => input.getD n M.blank
  | .negSucc _ => M.blank

/-- Single transition step of a 5-tuple Turing machine `M` (`main.tex:542`): returns `none` iff
`c.state ∈ M.halt`, otherwise updates state, writes symbol, and moves head left or right. -/
@[expose] def TuringMachine5.step {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (c : TM5Cfg Q Γ) : Option (TM5Cfg Q Γ) :=
  if hq : c.state ∈ M.halt then
    none
  else
    let (q', γ', dir) := M.delta c.state hq (c.tape c.head)
    some ⟨q', moveHead c.head dir, Function.update c.tape c.head γ'⟩

theorem TuringMachine5.step_of_mem_halt {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] {c : TM5Cfg Q Γ} (hq : c.state ∈ M.halt) :
    M.step c = none := by
  unfold TuringMachine5.step
  simp [(hq : c.state ∈ M.halt)]

theorem TuringMachine5.step_of_not_mem_halt {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] {c : TM5Cfg Q Γ} (hq : c.state ∉ M.halt) :
    M.step c = some ⟨(M.delta c.state hq (c.tape c.head)).1,
      moveHead c.head (M.delta c.state hq (c.tape c.head)).2.2,
      Function.update c.tape c.head (M.delta c.state hq (c.tape c.head)).2.1⟩ := by
  unfold TuringMachine5.step
  simp [(hq : c.state ∉ M.halt)]

theorem TuringMachine5.mem_halt_of_step_eq_none {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] {c : TM5Cfg Q Γ} (h : M.step c = none) :
    c.state ∈ M.halt := by
  unfold TuringMachine5.step at h
  by_contra hc
  simp [(hc : c.state ∉ M.halt)] at h

theorem TuringMachine5.not_mem_halt_of_step_eq_some {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] {c c' : TM5Cfg Q Γ} (h : M.step c = some c') :
    c.state ∉ M.halt := by
  unfold TuringMachine5.step at h
  by_contra hc
  simp [(hc : c.state ∈ M.halt)] at h

/-- Compile any 5-tuple Turing machine `M` into a minimal Gremlin traversal program
`repeat(choose(values("symbol")).option(γ, choose(sack()).option(q, property("symbol", γ').
(in|out)().sack(q')))).until(sack() ∈ F)` using solely the 8 steps of `main.tex:558-565`. -/
@[expose] def compileTM5 {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] : MinimalProgram Q Γ where
  body :=
    .chooseSymbol fun γ ↦
      .chooseSack fun q ↦
        if hq : q ∈ M.halt then
          .writeSack q
        else
          let (q', γ', dir) := M.delta q hq γ
          .seq (.propertySymbol γ') (.seq (dirToMinimalStep dir) (.writeSack q'))
  haltPred q := decide (q ∈ M.halt)

/-- Encode a Turing machine configuration `c` as a minimal Gremlin machine configuration on the
bi-infinite line graph with a single traverser of bulk `1` at `c.head` carrying `sack = c.state`. -/
@[expose] def encodeTM5Cfg {Q Γ : Type*} (c : TM5Cfg Q Γ) : MinimalMachineCfg ℤ ℤ Q Γ where
  graph := tapeLineGraph c.tape
  traversers := [Traverser.init c.head (some ()) c.state]

/-- Relation matching a Gremlin machine configuration `(G, T)` to a Turing machine configuration
`c`: `G` is `tapeLineGraph c.tape`, and `T` is a singleton traverser `[t]` with `t.loc = c.head`
and `t.sack = c.state` (leaving path and loop-counter metadata unconstrained). -/
@[expose] def SimulatesTM5Cfg {Q Γ : Type*}
    (gCfg : MinimalMachineCfg ℤ ℤ Q Γ) (tCfg : TM5Cfg Q Γ) : Prop :=
  gCfg.graph = tapeLineGraph tCfg.tape ∧
  ∃ t, gCfg.traversers = [t] ∧ t.loc = tCfg.head ∧ t.sack = tCfg.state

/-- Initial encoding satisfies `SimulatesTM5Cfg`. -/
theorem simulatesTM5Cfg_encode {Q Γ : Type*} (c : TM5Cfg Q Γ) :
    SimulatesTM5Cfg (encodeTM5Cfg c) c :=
  ⟨rfl, Traverser.init c.head (some ()) c.state, rfl, rfl, rfl⟩

/-- Single-step lockstep simulation and singleton-traverser preservation (`main.tex:554-569`):
if a Gremlin configuration simulates `c`, then either both halt (`none`), or both step in one
iteration to matching configurations while preserving traverser-set cardinality `1`. -/
theorem compileTM5_step_sim {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] {gCfg : MinimalMachineCfg ℤ ℤ Q Γ} {c : TM5Cfg Q Γ}
    (hsim : SimulatesTM5Cfg gCfg c) :
    match M.step c with
    | none => (compileTM5 M).step lineOut lineIn gCfg = none
    | some c' =>
      ∃ gCfg', (compileTM5 M).step lineOut lineIn gCfg = some gCfg' ∧
        gCfg'.traversers.length = 1 ∧ SimulatesTM5Cfg gCfg' c' := by
  rcases hsim with ⟨hG, t, hT, hloc, hsack⟩
  unfold TuringMachine5.step MinimalProgram.step
  by_cases hq : c.state ∈ M.halt
  · simp [hq, hT, hsack, compileTM5]
  · simp only [hq, ↓reduceDIte]
    cases hδ : M.delta c.state hq (c.tape c.head) with
    | mk q' rest =>
      cases rest with
      | mk γ' dir =>
        simp only [hδ]
        have hnotAll :
            (gCfg.traversers.all fun tr ↦ (compileTM5 M).haltPred tr.sack) = false := by
          simp [hT, hsack, compileTM5, hq]
        simp only [hnotAll, Bool.false_eq_true, ↓reduceIte]
        have heval :
            (compileTM5 M).body.eval lineOut lineIn gCfg.graph
              (gCfg.traversers.map Traverser.incLoops) =
            (tapeLineGraph (Function.update c.tape c.head γ'),
              [(t.incLoops.moveTo (moveHead c.head dir)).withSack q']) := by
          rw [hG, hT, List.map_cons, List.map_nil, MinimalStep.eval_singleton]
          have hloc' : t.incLoops.loc = c.head := hloc
          have hsack' : t.incLoops.sack = c.state := hsack
          simp only [compileTM5, MinimalStep.evalOne_chooseSymbol, vertexProp_tapeLineGraph,
            hloc', MinimalStep.evalOne_chooseSack, hsack', hq, ↓reduceDIte, hδ,
            MinimalStep.evalOne_seq, MinimalStep.evalOne_propertySymbol,
            tapeLineGraph_setVertexProp, statefulFlatMap_cons, statefulFlatMap_nil,
            List.append_nil, evalOne_dirToMinimalStep, MinimalStep.evalOne_writeSack]
        rw [heval]
        refine ⟨_, rfl, rfl, rfl, (t.incLoops.moveTo (moveHead c.head dir)).withSack q',
          rfl, rfl, rfl⟩

/-- **Theorem (Turing Completeness of the Gremlin Graph Traversal Machine, `main.tex:551-553`)**:
For any 5-tuple Turing machine `M = (Q, F, Γ, Σ, δ)`, initial configuration `c₀`, and step count
`n`, the minimal Gremlin traversal machine `compileTM5 M` (using solely the 8 steps
`values("symbol")`, `property("symbol", ·)`, `sack()`, `sack(·)`, `choose`, `repeat/until`,
`in()`, `out()`) simulates `M` in exact lockstep:
1. It preserves traverser-set cardinality `1` at every intermediate step;
2. It reaches a halting configuration `g_f` matching `c_f` in `n` steps if and only if `M` halts
   at `c_f` in `n` steps. -/
theorem gremlin_turing_complete {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (c₀ c_f : TM5Cfg Q Γ) (n : ℕ) :
    (∃ g_f,
      Relation.RelatesInSteps (fun a b ↦ b ∈ (compileTM5 M).step lineOut lineIn a)
        (encodeTM5Cfg c₀) g_f n ∧
      (compileTM5 M).step lineOut lineIn g_f = none ∧
      SimulatesTM5Cfg g_f c_f) ↔
    (Relation.RelatesInSteps (fun a b ↦ b ∈ M.step a) c₀ c_f n ∧ M.step c_f = none) := by
  suffices hgen : ∀ (k : ℕ) (g₀ : MinimalMachineCfg ℤ ℤ Q Γ) (c : TM5Cfg Q Γ),
      SimulatesTM5Cfg g₀ c →
      ((∃ g_f,
        Relation.RelatesInSteps (fun a b ↦ b ∈ (compileTM5 M).step lineOut lineIn a) g₀ g_f k ∧
        (compileTM5 M).step lineOut lineIn g_f = none ∧
        SimulatesTM5Cfg g_f c_f) ↔
      (Relation.RelatesInSteps (fun a b ↦ b ∈ M.step a) c c_f k ∧ M.step c_f = none)) by
    exact hgen n (encodeTM5Cfg c₀) c₀ (simulatesTM5Cfg_encode c₀)
  intro k
  induction k with
  | zero =>
    intro g₀ c hsim
    constructor
    · rintro ⟨g_f, hrel, hstop, hsim_f⟩
      cases hrel
      have heq : c = c_f := by
        rcases hsim with ⟨hG₁, t₁, hT₁, hloc₁, hsack₁⟩
        rcases hsim_f with ⟨hG₂, t₂, hT₂, hloc₂, hsack₂⟩
        have ht : t₁ = t₂ := (List.cons.inj (hT₁.symm.trans hT₂)).1
        have htape : c.tape = c_f.tape := by
          funext i
          have hp := congrArg (fun g ↦ g.vertexProp i ()) (hG₁.symm.trans hG₂)
          simp only [vertexProp_tapeLineGraph, Option.some.injEq] at hp
          exact hp
        exact TM5Cfg.ext (hsack₁.symm.trans (ht ▸ hsack₂)) (hloc₁.symm.trans (ht ▸ hloc₂)) htape
      subst heq
      have hstep := compileTM5_step_sim M hsim
      cases hM : M.step c with
      | none => exact ⟨Relation.RelatesInSteps.refl c, rfl⟩
      | some c' =>
        rw [hM] at hstep
        rcases hstep with ⟨g', hg', _, _⟩
        rw [hstop] at hg'
        cases hg'
    · rintro ⟨hrel, hstop⟩
      cases hrel
      have hstep := compileTM5_step_sim M hsim
      rw [hstop] at hstep
      exact ⟨g₀, Relation.RelatesInSteps.refl g₀, hstep, hsim⟩
  | succ k ih =>
    intro g₀ c hsim
    have hstep := compileTM5_step_sim M hsim
    constructor
    · rintro ⟨g_f, hrel, hstop, hsim_f⟩
      obtain ⟨g₁, hg₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hrel
      cases hM : M.step c with
      | none =>
        rw [hM] at hstep
        rw [Option.mem_def, hstep] at hg₁
        cases hg₁
      | some c₁ =>
        rw [hM] at hstep
        rcases hstep with ⟨g₁', hg₁', _, hsim₁⟩
        have hgEq : g₁ = g₁' := Option.some.inj ((Option.mem_def.mp hg₁).symm.trans hg₁')
        subst hgEq
        obtain ⟨hMrest, hMstop⟩ := (ih g₁ c₁ hsim₁).mp ⟨g_f, hrest, hstop, hsim_f⟩
        exact ⟨Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hM) hMrest, hMstop⟩
    · rintro ⟨hrel, hstop⟩
      obtain ⟨c₁, hc₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hrel
      rw [Option.mem_def] at hc₁
      rw [hc₁] at hstep
      rcases hstep with ⟨g₁, hg₁, _, hsim₁⟩
      obtain ⟨g_f, hGrest, hGstop, hsim_f⟩ := (ih g₁ c₁ hsim₁).mpr ⟨hrest, hstop⟩
      exact ⟨g_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hg₁) hGrest,
        hGstop, hsim_f⟩

/-- Partial-evaluation form of `gremlin_turing_complete` via Mathlib's `StateTransition.eval`:
`M` halts at `c_f` from `c₀` iff the compiled minimal Gremlin machine halts at a configuration
simulating `c_f`. -/
theorem gremlin_turing_complete_eval {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (c₀ c_f : TM5Cfg Q Γ) :
    (∃ g_f, g_f ∈ StateTransition.eval ((compileTM5 M).step lineOut lineIn) (encodeTM5Cfg c₀) ∧
        SimulatesTM5Cfg g_f c_f) ↔
      c_f ∈ StateTransition.eval M.step c₀ := by
  simp only [StateTransition.mem_eval, StateTransition.Reaches]
  constructor
  · rintro ⟨g_f, ⟨hreach, hstop⟩, hsim⟩
    rcases hreach.relatesInSteps with ⟨n, hn⟩
    obtain ⟨hMrel, hMstop⟩ := (gremlin_turing_complete M c₀ c_f n).mp ⟨g_f, hn, hstop, hsim⟩
    exact ⟨hMrel.reflTransGen, hMstop⟩
  · rintro ⟨hreach, hstop⟩
    rcases hreach.relatesInSteps with ⟨n, hn⟩
    obtain ⟨g_f, hGrel, hGstop, hsim⟩ := (gremlin_turing_complete M c₀ c_f n).mpr ⟨hn, hstop⟩
    exact ⟨g_f, ⟨hGrel.reflTransGen, hGstop⟩, hsim⟩

/-! ## Upstream Bridges: `Cslib.Turing.SingleTapeTM`, `Turing.TM0`, and `Nat.Partrec'` -/

section UpstreamBridges

/-- Stay-in-place movement on the line graph implemented solely from `out()` and `in()`
(`v ↦ v + 1 ↦ v`). -/
@[expose] def stayOnLine {Q Γ : Type*} : MinimalStep Q Γ :=
  .seq .outStep .inStep

/-- Translate optional head movement (`none` = stay, `some d` = left/right) into minimal steps. -/
@[expose] def optionDirToMinimalStep {Q Γ : Type*} : Option _root_.Turing.Dir → MinimalStep Q Γ
  | none => stayOnLine
  | some d => dirToMinimalStep d

/-- Compile any `Cslib.Turing.SingleTapeTM Symbol` into a minimal Gremlin program using solely
the 8 steps of `main.tex:558-565` (with `stay` realized by `out().in()`). -/
@[expose] def compileSingleTapeTM {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) : MinimalProgram (Option tm.State) (Option Symbol) where
  body :=
    .chooseSymbol fun γ ↦
      .chooseSack fun q? ↦
        match q? with
        | none => .writeSack none
        | some q =>
          let ⟨⟨wr, dir⟩, q'⟩ := tm.tr q γ
          .seq (.propertySymbol wr) (.seq (optionDirToMinimalStep dir) (.writeSack q'))
  haltPred q? := q?.isNone

/-- Simulation relation between a Gremlin machine configuration and a `Cslib.Turing.SingleTapeTM`
configuration using `Cslib.Turing.BiTape.Represents`. -/
@[expose] def SimulatesSingleTapeCfg {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol)
    (gCfg : MinimalMachineCfg ℤ ℤ (Option tm.State) (Option Symbol)) (c : tm.Cfg) : Prop :=
  ∃ (tape : ℤ → Option Symbol) (t : Traverser ℤ Unit Unit (Option tm.State)),
    gCfg.graph = tapeLineGraph tape ∧
    gCfg.traversers = [t] ∧
    t.sack = c.state ∧
    c.BiTape.Represents tape t.loc

/-- Initial Gremlin configuration for `tm` on input word `l : List Symbol`. -/
@[expose] def initSingleTapeGremlin {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (l : List Symbol) :
    MinimalMachineCfg ℤ ℤ (Option tm.State) (Option Symbol) where
  graph := tapeLineGraph (Cslib.Turing.BiTape.mk₁ l).read
  traversers := [Traverser.init 0 (some ()) (some tm.q₀)]

private theorem represents_optionMove {Symbol : Type}
    {bt : Cslib.Turing.BiTape Symbol} {tape : ℤ → Option Symbol} {head : ℤ}
    (hrep : bt.Represents tape head) (wr : Option Symbol) (dir : Option _root_.Turing.Dir) :
    ((bt.write wr).optionMove dir).Represents (Function.update tape head wr)
      (match dir with | none => head | some d => moveHead head d) := by
  have hstep := hrep.step (some wr, Cslib.Turing.SingleTapeTM.dirToSign dir)
  rw [Cslib.Turing.SingleTapeTM.biTape_step_dirToSign] at hstep
  cases dir with
  | none => simpa [Cslib.Turing.SingleTapeTM.dirToSign] using hstep
  | some d =>
    cases d with
    | left =>
      simpa [Cslib.Turing.SingleTapeTM.dirToSign, moveHead, sub_eq_add_neg] using hstep
    | right =>
      simpa [Cslib.Turing.SingleTapeTM.dirToSign, moveHead] using hstep

private theorem evalOne_stayOnLine {Q Γ : Type*}
    (G : PropertyGraph ℤ ℤ Unit Γ) (t : Traverser ℤ Unit Unit Q) :
    (stayOnLine (Q := Q) (Γ := Γ)).evalOne lineOut lineIn G t =
      (G, [(t.moveTo (t.loc + 1)).moveTo (t.loc + 1 - 1)]) := rfl

private theorem evalOne_optionDirToMinimalStep {Q Γ : Type*} (dir : Option _root_.Turing.Dir)
    (G : PropertyGraph ℤ ℤ Unit Γ) (t : Traverser ℤ Unit Unit Q) :
    (optionDirToMinimalStep dir).evalOne lineOut lineIn G t =
      (G, [match dir with
        | none => (t.moveTo (t.loc + 1)).moveTo (t.loc + 1 - 1)
        | some d => t.moveTo (moveHead t.loc d)]) := by
  cases dir with
  | none => rfl
  | some d => cases d <;> rfl

private theorem compileSingleTapeTM_step_sim {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol)
    {gCfg : MinimalMachineCfg ℤ ℤ (Option tm.State) (Option Symbol)} {c : tm.Cfg}
    (hsim : SimulatesSingleTapeCfg tm gCfg c) :
    match tm.step c with
    | none => (compileSingleTapeTM tm).step lineOut lineIn gCfg = none
    | some c' =>
      ∃ gCfg', (compileSingleTapeTM tm).step lineOut lineIn gCfg = some gCfg' ∧
        SimulatesSingleTapeCfg tm gCfg' c' := by
  rcases hsim with ⟨tape, t, hG, hT, hsack, hrep⟩
  rcases c with ⟨q?, bt⟩
  cases q? with
  | none =>
    have hnone : tm.step ⟨none, bt⟩ = none := rfl
    rw [hnone]
    simp [MinimalProgram.step, hT, hsack, compileSingleTapeTM]
  | some q =>
    cases htr : tm.tr q bt.head with
    | mk stmt q' =>
      cases stmt with
      | mk wr dir =>
        have hstepTM : tm.step ⟨some q, bt⟩ =
            some ⟨q', (bt.write wr).optionMove dir⟩ := by
          change (match tm.tr q bt.head with
            | (stmt, next_q) =>
                (some ⟨next_q, (bt.write stmt.symbol).optionMove stmt.movement⟩ :
                  Option tm.Cfg)) = _
          rw [htr]
        rw [hstepTM]
        have hhead : bt.head = tape t.loc := hrep.head
        have htr' : tm.tr q (tape t.loc) = ⟨⟨wr, dir⟩, q'⟩ := hhead ▸ htr
        have hnotAll :
            (gCfg.traversers.all fun tr ↦ (compileSingleTapeTM tm).haltPred tr.sack) = false := by
          simp [hT, hsack, compileSingleTapeTM]
        unfold MinimalProgram.step
        simp only [hnotAll, Bool.false_eq_true, ↓reduceIte]
        have heval :
            (compileSingleTapeTM tm).body.eval lineOut lineIn gCfg.graph
              (gCfg.traversers.map Traverser.incLoops) =
            (tapeLineGraph (Function.update tape t.loc wr),
              [(match dir with
                | none => (t.incLoops.moveTo (t.loc + 1)).moveTo (t.loc + 1 - 1)
                | some d => t.incLoops.moveTo (moveHead t.loc d)).withSack q']) := by
          rw [hG, hT, List.map_cons, List.map_nil, MinimalStep.eval_singleton]
          have hloc' : t.incLoops.loc = t.loc := rfl
          have hsack' : t.incLoops.sack = some q := hsack
          simp only [compileSingleTapeTM, MinimalStep.evalOne_chooseSymbol,
            vertexProp_tapeLineGraph, hloc', MinimalStep.evalOne_chooseSack, hsack', htr',
            MinimalStep.evalOne_seq, MinimalStep.evalOne_propertySymbol,
            tapeLineGraph_setVertexProp, statefulFlatMap_cons, statefulFlatMap_nil,
            List.append_nil, evalOne_optionDirToMinimalStep, MinimalStep.evalOne_writeSack]
          rfl
        rw [heval]
        refine ⟨_, rfl, Function.update tape t.loc wr, _, rfl, rfl, rfl, ?_⟩
        have hrep' := represents_optionMove hrep wr dir
        cases dir with
        | none => simpa [Traverser.loc_withSack] using hrep'
        | some d => exact hrep'

/-- **Upstream CSLib Bridge**: Every `Cslib.Turing.SingleTapeTM Symbol` is simulated in exact
lockstep by the minimal Gremlin traversal machine `compileSingleTapeTM tm`, preserving
`OutputsWithinTime` and `Outputs`. -/
theorem gremlin_simulates_singleTapeTM {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (l l' : List Symbol) (m : ℕ) :
    tm.OutputsWithinTime l l' m ↔
      ∃ g_f,
        Relation.RelatesWithinSteps
          (fun a b ↦ b ∈ (compileSingleTapeTM tm).step lineOut lineIn a)
          (initSingleTapeGremlin tm l) g_f m ∧
        (compileSingleTapeTM tm).step lineOut lineIn g_f = none ∧
        SimulatesSingleTapeCfg tm g_f (tm.haltCfg l') := by
  suffices hstepN : ∀ (k : ℕ)
      (g₀ : MinimalMachineCfg ℤ ℤ (Option tm.State) (Option Symbol)) (c₀ : tm.Cfg),
      SimulatesSingleTapeCfg tm g₀ c₀ →
      (Relation.RelatesInSteps tm.TransitionRelation c₀ (tm.haltCfg l') k ↔
        ∃ g_f,
          Relation.RelatesInSteps
            (fun a b ↦ b ∈ (compileSingleTapeTM tm).step lineOut lineIn a) g₀ g_f k ∧
          (compileSingleTapeTM tm).step lineOut lineIn g_f = none ∧
          SimulatesSingleTapeCfg tm g_f (tm.haltCfg l')) by
    have hinit : SimulatesSingleTapeCfg tm (initSingleTapeGremlin tm l) (tm.initCfg l) :=
      ⟨(Cslib.Turing.BiTape.mk₁ l).read, Traverser.init 0 (some ()) (some tm.q₀), rfl, rfl, rfl,
        fun pos ↦ by rw [Traverser.loc_init, zero_add]; rfl⟩
    constructor
    · rintro ⟨k, hkm, hk⟩
      obtain ⟨g_f, hgrel, hstop, hsim⟩ := (hstepN k _ _ hinit).mp hk
      exact ⟨g_f, ⟨k, hkm, hgrel⟩, hstop, hsim⟩
    · rintro ⟨g_f, ⟨k, hkm, hgrel⟩, hstop, hsim⟩
      exact ⟨k, hkm, (hstepN k _ _ hinit).mpr ⟨g_f, hgrel, hstop, hsim⟩⟩
  intro k
  induction k with
  | zero =>
    intro g₀ c₀ hsim
    constructor
    · intro hrel
      cases hrel
      have hst := compileSingleTapeTM_step_sim tm hsim
      simp only [Cslib.Turing.SingleTapeTM.step_haltCfg] at hst
      exact ⟨g₀, Relation.RelatesInSteps.refl g₀, hst, hsim⟩
    · rintro ⟨g_f, hrel, _, hsim_f⟩
      cases hrel
      rcases hsim with ⟨tape₁, t₁, hG₁, hT₁, hsack₁, hrep₁⟩
      rcases hsim_f with ⟨tape₂, t₂, hG₂, hT₂, hsack₂, hrep₂⟩
      have ht : t₁ = t₂ := (List.cons.inj (hT₁.symm.trans hT₂)).1
      subst ht
      have htape : tape₁ = tape₂ := by
        funext i
        have hp := congrArg (fun g ↦ g.vertexProp i ()) (hG₁.symm.trans hG₂)
        simp only [vertexProp_tapeLineGraph, Option.some.injEq] at hp
        exact hp
      subst htape
      have hstate : c₀.state = (tm.haltCfg l').state := hsack₁.symm.trans hsack₂
      have hbt : c₀.BiTape = (tm.haltCfg l').BiTape := by
        apply Cslib.Turing.BiTape.equivTape.injective
        apply tape_ext_of_nth
        intro i
        have h1 := Cslib.Turing.BiTape.nth_equivTape c₀.BiTape i
        have h2 := Cslib.Turing.BiTape.nth_equivTape (tm.haltCfg l').BiTape i
        rw [h1, h2, hrep₁ i, hrep₂ i]
      have hcEq : c₀ = tm.haltCfg l' := by
        cases c₀
        change Cslib.Turing.SingleTapeTM.Cfg.mk _ _ = Cslib.Turing.SingleTapeTM.Cfg.mk _ _
        exact congrArg₂ Cslib.Turing.SingleTapeTM.Cfg.mk hstate hbt
      rw [hcEq]
      exact Relation.RelatesInSteps.refl _
  | succ k ih =>
    intro g₀ c₀ hsim
    have hst := compileSingleTapeTM_step_sim tm hsim
    constructor
    · intro hrel
      obtain ⟨c₁, hc₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hrel
      change tm.step c₀ = some c₁ at hc₁
      rw [hc₁] at hst
      rcases hst with ⟨g₁, hg₁, hsim₁⟩
      obtain ⟨g_f, hGrest, hGstop, hsim_f⟩ := (ih g₁ c₁ hsim₁).mp hrest
      exact ⟨g_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hg₁) hGrest,
        hGstop, hsim_f⟩
    · rintro ⟨g_f, hrel, hstop, hsim_f⟩
      obtain ⟨g₁, hg₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hrel
      cases hM : tm.step c₀ with
      | none =>
        rw [hM] at hst
        rw [Option.mem_def, hst] at hg₁
        cases hg₁
      | some c₁ =>
        rw [hM] at hst
        rcases hst with ⟨g₁', hg₁', hsim₁⟩
        have hgEq : g₁ = g₁' := Option.some.inj ((Option.mem_def.mp hg₁).symm.trans hg₁')
        subst hgEq
        exact Relation.RelatesInSteps.head _ _ _ _ hM
          ((ih g₁ c₁ hsim₁).mpr ⟨g_f, hrest, hstop, hsim_f⟩)

/-- Compile any Mathlib Post–Turing machine `M : Turing.TM0.Machine Γ Λ` into a minimal Gremlin
program using solely the 8 steps of `main.tex:558-565` (with write-without-move realized by
`property(b).out().in().sack(q')`). -/
@[expose] def compileTM0 {Γ Λ : Type*} [Inhabited Λ]
    (M : _root_.Turing.TM0.Machine Γ Λ) : MinimalProgram (Option Λ) Γ where
  body :=
    .chooseSymbol fun γ ↦
      .chooseSack fun q? ↦
        match q? with
        | none => .writeSack none
        | some q =>
          match M q γ with
          | none => .writeSack none
          | some (q', .write b) => .seq (.propertySymbol b) (.seq stayOnLine (.writeSack (some q')))
          | some (q', .move d) => .seq (dirToMinimalStep d) (.writeSack (some q'))
  haltPred q? := q?.isNone

/-- Simulation relation between a minimal Gremlin machine configuration and a Mathlib `TM0.Cfg`. -/
@[expose] def SimulatesTM0Cfg {Γ Λ : Type*} [Inhabited Γ]
    (gCfg : MinimalMachineCfg ℤ ℤ (Option Λ) Γ) (c : _root_.Turing.TM0.Cfg Γ Λ) : Prop :=
  ∃ (tape : ℤ → Γ) (t : Traverser ℤ Unit Unit (Option Λ)),
    gCfg.graph = tapeLineGraph tape ∧
    gCfg.traversers = [t] ∧
    t.sack = some c.q ∧
    (∀ i : ℤ, c.Tape.nth i = tape (t.loc + i))

/-- Halted simulation relation for `compileTM0` (`t.sack = none`, tape matches `c.Tape`). -/
@[expose] def SimulatesTM0Halted {Γ Λ : Type*} [Inhabited Γ]
    (gCfg : MinimalMachineCfg ℤ ℤ (Option Λ) Γ) (T : _root_.Turing.Tape Γ) : Prop :=
  ∃ (tape : ℤ → Γ) (t : Traverser ℤ Unit Unit (Option Λ)),
    gCfg.graph = tapeLineGraph tape ∧
    gCfg.traversers = [t] ∧
    t.sack = none ∧
    (∀ i : ℤ, T.nth i = tape (t.loc + i))

/-- Initial Gremlin configuration for a Mathlib `TM0` machine on input `l : List Γ`. -/
@[expose] def initTM0Gremlin {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (l : List Γ) : MinimalMachineCfg ℤ ℤ (Option Λ) Γ where
  graph := tapeLineGraph (_root_.Turing.Tape.mk₁ l).nth
  traversers := [Traverser.init 0 (some ()) (some default)]

private theorem compileTM0_step_sim {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : _root_.Turing.TM0.Machine Γ Λ)
    {gCfg : MinimalMachineCfg ℤ ℤ (Option Λ) Γ} {c : _root_.Turing.TM0.Cfg Γ Λ}
    (hsim : SimulatesTM0Cfg gCfg c) :
    match _root_.Turing.TM0.step M c with
    | none =>
      ∃ g_h, (compileTM0 M).step lineOut lineIn gCfg = some g_h ∧
        (compileTM0 M).step lineOut lineIn g_h = none ∧
        SimulatesTM0Halted g_h c.Tape
    | some c' =>
      ∃ gCfg', (compileTM0 M).step lineOut lineIn gCfg = some gCfg' ∧
        SimulatesTM0Cfg gCfg' c' := by
  rcases hsim with ⟨tape, t, hG, hT, hsack, hrep⟩
  rcases c with ⟨q, T⟩
  have hhead : T.head = tape t.loc := by simpa using hrep 0
  have hnotAll :
      (gCfg.traversers.all fun tr ↦ (compileTM0 M).haltPred tr.sack) = false := by
    simp [hT, hsack, compileTM0]
  simp only [_root_.Turing.TM0.step, hhead]
  have hloc' : t.incLoops.loc = t.loc := rfl
  have hsack' : t.incLoops.sack = some q := hsack
  cases hM : M q (tape t.loc) with
  | none =>
    refine ⟨⟨tapeLineGraph tape, [t.incLoops.withSack none]⟩, ?_, ?_, ?_⟩
    · unfold MinimalProgram.step
      rw [hnotAll]
      simp only [Bool.false_eq_true, ↓reduceIte, hG, hT, List.map_cons, List.map_nil,
        MinimalStep.eval_singleton, compileTM0, MinimalStep.evalOne_chooseSymbol,
        vertexProp_tapeLineGraph, hloc', MinimalStep.evalOne_chooseSack, hsack', hM,
        MinimalStep.evalOne_writeSack]
    · simp [MinimalProgram.step, compileTM0]
    · exact ⟨tape, t.incLoops.withSack none, rfl, rfl, rfl, hrep⟩
  | some val =>
    rcases val with ⟨q', stmt⟩
    cases stmt with
    | write b =>
      refine ⟨⟨tapeLineGraph (Function.update tape t.loc b),
          [((t.incLoops.moveTo (t.loc + 1)).moveTo (t.loc + 1 - 1)).withSack (some q')]⟩,
        ?_, ?_⟩
      · unfold MinimalProgram.step
        rw [hnotAll]
        simp only [Bool.false_eq_true, ↓reduceIte, hG, hT, List.map_cons, List.map_nil,
          MinimalStep.eval_singleton, compileTM0, MinimalStep.evalOne_chooseSymbol,
          vertexProp_tapeLineGraph, hloc', MinimalStep.evalOne_chooseSack, hsack', hM,
          MinimalStep.evalOne_seq, MinimalStep.evalOne_propertySymbol,
          tapeLineGraph_setVertexProp, statefulFlatMap_cons, statefulFlatMap_nil,
          List.append_nil, evalOne_stayOnLine, MinimalStep.evalOne_writeSack]
        rfl
      · refine ⟨Function.update tape t.loc b, _, rfl, rfl, rfl, fun i ↦ ?_⟩
        simp only [Traverser.loc_withSack, Traverser.loc_moveTo, add_sub_cancel_right,
          _root_.Turing.Tape.write_nth, Function.update_apply]
        by_cases hi : i = 0
        · subst hi; simp
        · have hne : t.loc + i ≠ t.loc := by omega
          simp [hi, hne, hrep i]
    | move d =>
      refine ⟨⟨tapeLineGraph tape, [(t.incLoops.moveTo (moveHead t.loc d)).withSack (some q')]⟩,
        ?_, ?_⟩
      · unfold MinimalProgram.step
        rw [hnotAll]
        simp only [Bool.false_eq_true, ↓reduceIte, hG, hT, List.map_cons, List.map_nil,
          MinimalStep.eval_singleton, compileTM0, MinimalStep.evalOne_chooseSymbol,
          vertexProp_tapeLineGraph, hloc', MinimalStep.evalOne_chooseSack, hsack', hM,
          MinimalStep.evalOne_seq, evalOne_dirToMinimalStep, statefulFlatMap_cons,
          statefulFlatMap_nil, List.append_nil, MinimalStep.evalOne_writeSack]
      · refine ⟨tape, _, rfl, rfl, rfl, fun i ↦ ?_⟩
        cases d with
        | left =>
          simp only [Traverser.loc_withSack, Traverser.loc_moveTo, moveHead,
            _root_.Turing.Tape.move_left_nth, hrep (i - 1)]
          congr 1; omega
        | right =>
          simp only [Traverser.loc_withSack, Traverser.loc_moveTo, moveHead,
            _root_.Turing.Tape.move_right_nth, hrep (i + 1)]
          congr 1; omega

/-- **Upstream Mathlib `TM0` Bridge**: Every Mathlib Post–Turing machine
`M : Turing.TM0.Machine Γ Λ` is simulated in lockstep (up to the single final halting transition)
by the minimal Gremlin traversal machine `compileTM0 M`. -/
theorem gremlin_simulates_tm0 {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : _root_.Turing.TM0.Machine Γ Λ) (l : List Γ) (T_f : _root_.Turing.Tape Γ) :
    (∃ g_f,
      g_f ∈ StateTransition.eval ((compileTM0 M).step lineOut lineIn)
        (initTM0Gremlin (Λ := Λ) l) ∧
      SimulatesTM0Halted g_f T_f) ↔
    ∃ q_f, (⟨q_f, T_f⟩ : _root_.Turing.TM0.Cfg Γ Λ) ∈
      StateTransition.eval (_root_.Turing.TM0.step M) (_root_.Turing.TM0.init l) := by
  suffices hsteps : ∀ (k : ℕ) (g₀ : MinimalMachineCfg ℤ ℤ (Option Λ) Γ)
      (c₀ : _root_.Turing.TM0.Cfg Γ Λ), SimulatesTM0Cfg g₀ c₀ →
      ((∃ g_f,
        Relation.RelatesInSteps
          (fun a b ↦ b ∈ (compileTM0 M).step lineOut lineIn a) g₀ g_f (k + 1) ∧
        (compileTM0 M).step lineOut lineIn g_f = none ∧
        SimulatesTM0Halted g_f T_f) ↔
      ∃ q_f, Relation.RelatesInSteps (fun a b ↦ b ∈ _root_.Turing.TM0.step M a) c₀ ⟨q_f, T_f⟩ k ∧
        _root_.Turing.TM0.step M ⟨q_f, T_f⟩ = none) by
    have hinit : SimulatesTM0Cfg (initTM0Gremlin (Λ := Λ) l) (_root_.Turing.TM0.init l) :=
      ⟨(_root_.Turing.Tape.mk₁ l).nth, Traverser.init 0 (some ()) (some default), rfl, rfl, rfl,
        fun i ↦ by simp [_root_.Turing.TM0.init, Traverser.loc_init]⟩
    simp only [StateTransition.mem_eval, StateTransition.Reaches]
    constructor
    · rintro ⟨g_f, ⟨hreach, hstop⟩, hsim_h⟩
      rcases hreach.relatesInSteps with ⟨m, hm⟩
      cases m with
      | zero =>
        cases hm
        rcases hsim_h with ⟨_, t, _, hT, hsack, _⟩
        have ht : t = Traverser.init 0 (some ()) (some default) :=
          (List.cons.inj hT.symm).1
        rw [ht] at hsack
        cases hsack
      | succ k =>
        obtain ⟨q_f, hMrel, hMstop⟩ := (hsteps k _ _ hinit).mp ⟨g_f, hm, hstop, hsim_h⟩
        exact ⟨q_f, hMrel.reflTransGen, hMstop⟩
    · rintro ⟨q_f, hreach, hstop⟩
      rcases hreach.relatesInSteps with ⟨k, hk⟩
      obtain ⟨g_f, hGrel, hGstop, hsim_h⟩ := (hsteps k _ _ hinit).mpr ⟨q_f, hk, hstop⟩
      exact ⟨g_f, ⟨hGrel.reflTransGen, hGstop⟩, hsim_h⟩
  intro k
  induction k with
  | zero =>
    intro g₀ c₀ hsim
    have hst := compileTM0_step_sim M hsim
    constructor
    · rintro ⟨g_f, hrel, hstop, hsim_h⟩
      obtain ⟨g₁, hg₁, hzero⟩ := relatesInSteps_succ_head_iff.mp hrel
      cases hzero
      cases hM : _root_.Turing.TM0.step M c₀ with
      | none =>
        rw [hM] at hst
        rcases hst with ⟨g_h, hg_h, _, hsim_h'⟩
        have hEq : g_f = g_h := Option.some.inj ((Option.mem_def.mp hg₁).symm.trans hg_h)
        subst hEq
        have hTapeEq : c₀.Tape = T_f := by
          rcases hsim_h with ⟨t₁, tr₁, hG₁, hT₁, _, hrep₁⟩
          rcases hsim_h' with ⟨t₂, tr₂, hG₂, hT₂, _, hrep₂⟩
          have htr : tr₁ = tr₂ := (List.cons.inj (hT₁.symm.trans hT₂)).1
          subst htr
          have ht : t₁ = t₂ := by
            funext i
            have hp := congrArg (fun g ↦ g.vertexProp i ()) (hG₁.symm.trans hG₂)
            simp only [vertexProp_tapeLineGraph, Option.some.injEq] at hp
            exact hp
          subst ht
          apply tape_ext_of_nth
          intro i
          rw [hrep₂ i, hrep₁ i]
        refine ⟨c₀.q, ?_, ?_⟩
        · rcases c₀ with ⟨q₀, T₀⟩
          dsimp only at hTapeEq
          subst hTapeEq
          exact Relation.RelatesInSteps.refl _
        · rcases c₀ with ⟨q₀, T₀⟩
          dsimp only at hTapeEq
          subst hTapeEq
          exact hM
      | some c₁ =>
        rw [hM] at hst
        rcases hst with ⟨g₁', hg₁', hsim₁⟩
        have hEq : g_f = g₁' := Option.some.inj ((Option.mem_def.mp hg₁).symm.trans hg₁')
        subst hEq
        rcases hsim₁ with ⟨_, tr, _, hT, hsack, _⟩
        simp [MinimalProgram.step, hT, hsack, compileTM0] at hstop
    · rintro ⟨q_f, hrel, hstop⟩
      cases hrel
      rw [hstop] at hst
      rcases hst with ⟨g_h, hg_h, hstop_h, hsim_h⟩
      exact ⟨g_h, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hg_h)
        (Relation.RelatesInSteps.refl _), hstop_h, hsim_h⟩
  | succ k ih =>
    intro g₀ c₀ hsim
    have hst := compileTM0_step_sim M hsim
    constructor
    · rintro ⟨g_f, hrel, hstop, hsim_h⟩
      obtain ⟨g₁, hg₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hrel
      cases hM : _root_.Turing.TM0.step M c₀ with
      | none =>
        rw [hM] at hst
        rcases hst with ⟨g_h, hg_h, hstop_h, _⟩
        have hEq : g₁ = g_h := Option.some.inj ((Option.mem_def.mp hg₁).symm.trans hg_h)
        subst hEq
        obtain ⟨g₂, hg₂, _⟩ := relatesInSteps_succ_head_iff.mp hrest
        rw [Option.mem_def, hstop_h] at hg₂
        cases hg₂
      | some c₁ =>
        rw [hM] at hst
        rcases hst with ⟨g₁', hg₁', hsim₁⟩
        have hEq : g₁ = g₁' := Option.some.inj ((Option.mem_def.mp hg₁).symm.trans hg₁')
        subst hEq
        obtain ⟨q_f, hMrest, hMstop⟩ := (ih g₁ c₁ hsim₁).mp ⟨g_f, hrest, hstop, hsim_h⟩
        exact ⟨q_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hM) hMrest, hMstop⟩
    · rintro ⟨q_f, hrel, hstop⟩
      obtain ⟨c₁, hc₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hrel
      rw [Option.mem_def] at hc₁
      rw [hc₁] at hst
      rcases hst with ⟨g₁, hg₁, hsim₁⟩
      obtain ⟨g_f, hGrest, hGstop, hsim_h⟩ := (ih g₁ c₁ hsim₁).mpr ⟨q_f, hrest, hstop⟩
      exact ⟨g_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hg₁) hGrest,
        hGstop, hsim_h⟩

/-- Fixed tape alphabet used by the `Nat.Partrec'` → `TM0` → Gremlin compilation
(independent of any particular partial recursive function). -/
abbrev PartrecTapeSymbol : Type :=
  _root_.Turing.TM2to1.Γ' _root_.Turing.PartrecToTM2.K' (fun _ ↦ _root_.Turing.PartrecToTM2.Γ')

/-- Fixed canonical input encoder `List.Vector ℕ n → List PartrecTapeSymbol` for
`gremlin_computes_partrec` (independent of the function `f`). -/
@[expose] def partrecEncode {n : ℕ} (v : List.Vector ℕ n) : List PartrecTapeSymbol :=
  _root_.Turing.TM2to1.trInit _root_.Turing.PartrecToTM2.K'.main
    (_root_.Turing.PartrecToTM2.trList v.1)

/-- Fixed canonical output decoder `_root_.Turing.Tape PartrecTapeSymbol → ℕ → Prop` for
`gremlin_computes_partrec` (independent of the function `f`). -/
@[expose] def PartrecDecode (T : _root_.Turing.Tape PartrecTapeSymbol) (y : ℕ) : Prop :=
  ∃ L' : _root_.Turing.ListBlank (∀ _ : _root_.Turing.PartrecToTM2.K',
      Option _root_.Turing.PartrecToTM2.Γ'),
    _root_.Turing.TM2to1.addBottom L' = T.right₀ ∧
    ∀ idx : ℕ, L'.nth idx _root_.Turing.PartrecToTM2.K'.main =
      (_root_.Turing.PartrecToTM2.trList [y]).reverse[idx]?

/-- `PartrecDecode` is single-valued on any tape `T`: a halting tape decodes at most one `y : ℕ`. -/
theorem partrecDecode_unique {T : _root_.Turing.Tape PartrecTapeSymbol} {y z : ℕ}
    (hy : PartrecDecode T y) (hz : PartrecDecode T z) : y = z := by
  rcases hy with ⟨L', hbot, hnth⟩
  rcases hz with ⟨L'', hbot'', hnth''⟩
  have hL'eq : L' = L'' := by
    have hmap := congrArg (fun x ↦ x.map ⟨Prod.snd, rfl⟩) (hbot.trans hbot''.symm)
    simpa [_root_.Turing.TM2to1.addBottom_map] using hmap
  subst hL'eq
  have hrev : (_root_.Turing.PartrecToTM2.trList [y]).reverse =
      (_root_.Turing.PartrecToTM2.trList [z]).reverse := by
    apply List.ext_getElem?
    intro idx
    rw [← hnth idx, hnth'' idx]
  have htrList : _root_.Turing.PartrecToTM2.trList [y] =
      _root_.Turing.PartrecToTM2.trList [z] := by
    have h1 := congrArg List.reverse hrev
    simpa only [List.reverse_reverse] using h1
  have h1 : _root_.Turing.PartrecToTM2.trNat y ++ [_root_.Turing.PartrecToTM2.Γ'.cons] =
      _root_.Turing.PartrecToTM2.trNat z ++ [_root_.Turing.PartrecToTM2.Γ'.cons] := by
    simpa [_root_.Turing.PartrecToTM2.trList] using htrList
  have hnat : _root_.Turing.PartrecToTM2.trNat y = _root_.Turing.PartrecToTM2.trNat z :=
    List.append_cancel_right h1
  have hnum : (y : Num) = (z : Num) := by
    cases hy' : (y : Num) <;> cases hz' : (z : Num) <;>
      simp only [_root_.Turing.PartrecToTM2.trNat, hy', hz',
        _root_.Turing.PartrecToTM2.trNum] at hnat
    · rfl
    · rename_i p; cases p <;> simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
    · rename_i p; cases p <;> simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
    · rename_i p q
      congr 1
      clear hy' hz'
      induction p generalizing q with
      | one =>
        cases q with
        | one => rfl
        | bit0 q => simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
        | bit1 q =>
          simp only [_root_.Turing.PartrecToTM2.trPosNum, List.cons.injEq, true_and] at hnat
          cases q <;> simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
      | bit0 p ih =>
        cases q with
        | one => simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
        | bit0 q =>
          simp only [_root_.Turing.PartrecToTM2.trPosNum, List.cons.injEq, true_and] at hnat
          rw [ih q hnat]
        | bit1 q => simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
      | bit1 p ih =>
        cases q with
        | one =>
          simp only [_root_.Turing.PartrecToTM2.trPosNum, List.cons.injEq, true_and] at hnat
          cases p <;> simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
        | bit0 q => simp [_root_.Turing.PartrecToTM2.trPosNum] at hnat
        | bit1 q =>
          simp only [_root_.Turing.PartrecToTM2.trPosNum, List.cons.injEq, true_and] at hnat
          rw [ih q hnat]
  exact (Nat.cast_inj (R := Num)).mp hnum

/-- **Computability Completeness Corollary (`Nat.Partrec'` → Minimal Gremlin)**:
Every partial recursive function `f : List.Vector ℕ n →. ℕ` is computed by a finite-state minimal
Gremlin traversal program over the fixed tape alphabet `PartrecTapeSymbol`, fixed canonical input
encoder `partrecEncode`, and fixed single-valued output decoder `PartrecDecode`, using solely the
8 steps of `main.tex:558-565` (composing Mathlib's `ToPartrec.Code.exists_code`,
`PartrecToTM2.tr_eval`, `TM2to1.tr_eval`, `TM1to0.tr_eval`, finite TM0 support, and
`gremlin_simulates_tm0`). -/
theorem gremlin_computes_partrec {n : ℕ} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : Inhabited Λ)
      (prog : MinimalProgram (Option Λ) PartrecTapeSymbol),
      ∀ (v : List.Vector ℕ n) (y : ℕ),
        y ∈ f v ↔
          ∃ g_f T_f,
            g_f ∈ StateTransition.eval (prog.step lineOut lineIn)
              (initTM0Gremlin (Λ := Λ) (partrecEncode v)) ∧
            SimulatesTM0Halted g_f T_f ∧
            PartrecDecode T_f y := by
  classical
  obtain ⟨c, hc⟩ := _root_.Turing.ToPartrec.Code.exists_code hf
  let instΛ2 : Inhabited _root_.Turing.PartrecToTM2.Λ' :=
    ⟨_root_.Turing.PartrecToTM2.trNormal c _root_.Turing.PartrecToTM2.Cont'.halt⟩
  let M₁ := _root_.Turing.TM2to1.tr _root_.Turing.PartrecToTM2.tr
  let M₀ := _root_.Turing.TM1to0.tr M₁
  let S₂ := _root_.Turing.PartrecToTM2.codeSupp c _root_.Turing.PartrecToTM2.Cont'.halt
  have hsupp₂ : _root_.Turing.TM2.Supports _root_.Turing.PartrecToTM2.tr S₂ :=
    _root_.Turing.PartrecToTM2.tr_supports c _root_.Turing.PartrecToTM2.Cont'.halt
  let S₁ := _root_.Turing.TM2to1.trSupp _root_.Turing.PartrecToTM2.tr S₂
  have hsupp₁ : _root_.Turing.TM1.Supports M₁ S₁ :=
    _root_.Turing.TM2to1.tr_supports _ hsupp₂
  let S₀ := _root_.Turing.TM1to0.trStmts M₁ S₁
  have hsupp₀ : _root_.Turing.TM0.Supports M₀ (S₀ : Set (_root_.Turing.TM1to0.Λ' M₁)) :=
    _root_.Turing.TM1to0.tr_supports _ hsupp₁
  let Λ : Type := {q : _root_.Turing.TM1to0.Λ' M₁ // q ∈ S₀}
  let instFinΛ : Fintype Λ := inferInstance
  let instInhabΛ : Inhabited Λ := ⟨⟨default, hsupp₀.1⟩⟩
  let g₁ : _root_.Turing.TM1to0.Λ' M₁ → Λ := fun q ↦
    if hq : q ∈ S₀ then ⟨q, hq⟩ else ⟨default, hsupp₀.1⟩
  let M₀' : _root_.Turing.TM0.Machine PartrecTapeSymbol Λ := fun q γ ↦
    (M₀ q.1 γ).map (Prod.map g₁ id)
  have hg₁_def : g₁ default = default := by
    apply Subtype.ext
    dsimp only [g₁]
    split_ifs <;> rfl
  have hstep_lift : ∀ c₀ : _root_.Turing.TM0.Cfg PartrecTapeSymbol (_root_.Turing.TM1to0.Λ' M₁),
      c₀.q ∈ S₀ →
      _root_.Turing.TM0.step M₀' ⟨g₁ c₀.q, c₀.Tape⟩ =
        (_root_.Turing.TM0.step M₀ c₀).map fun c₁ ↦ ⟨g₁ c₁.q, c₁.Tape⟩ := by
    intro c₀ hc₀
    rcases c₀ with ⟨q₀, T₀⟩
    dsimp only at hc₀ ⊢
    have hqeq : (g₁ q₀).1 = q₀ := by simp [g₁, hc₀]
    unfold _root_.Turing.TM0.step
    simp only [M₀', hqeq]
    cases h : M₀ q₀ T₀.head with
    | none => rfl
    | some val =>
      rcases val with ⟨q', s⟩
      cases s <;> rfl
  have heval_equiv : ∀ (l : List PartrecTapeSymbol) (T_f : _root_.Turing.Tape PartrecTapeSymbol),
      (∃ q_f' : Λ, (⟨q_f', T_f⟩ : _root_.Turing.TM0.Cfg PartrecTapeSymbol Λ) ∈
        StateTransition.eval (_root_.Turing.TM0.step M₀') (_root_.Turing.TM0.init l)) ↔
      (∃ q_f, (⟨q_f, T_f⟩ : _root_.Turing.TM0.Cfg PartrecTapeSymbol (_root_.Turing.TM1to0.Λ' M₁)) ∈
        StateTransition.eval (_root_.Turing.TM0.step M₀) (_root_.Turing.TM0.init l)) := by
    intro l T_f
    suffices hrel : ∀ (k : ℕ)
        (c₀ : _root_.Turing.TM0.Cfg PartrecTapeSymbol (_root_.Turing.TM1to0.Λ' M₁)),
        c₀.q ∈ S₀ →
        ((∃ q_f' : Λ,
          Relation.RelatesInSteps (fun a b ↦ b ∈ _root_.Turing.TM0.step M₀' a)
            ⟨g₁ c₀.q, c₀.Tape⟩ ⟨q_f', T_f⟩ k ∧
          _root_.Turing.TM0.step M₀' ⟨q_f', T_f⟩ = none) ↔
        (∃ q_f,
          Relation.RelatesInSteps (fun a b ↦ b ∈ _root_.Turing.TM0.step M₀ a) c₀ ⟨q_f, T_f⟩ k ∧
          _root_.Turing.TM0.step M₀ ⟨q_f, T_f⟩ = none)) by
      simp only [StateTransition.mem_eval, StateTransition.Reaches]
      constructor
      · rintro ⟨q_f', hreach, hstop⟩
        rcases hreach.relatesInSteps with ⟨k, hk⟩
        have hk' : Relation.RelatesInSteps (fun a b ↦ b ∈ _root_.Turing.TM0.step M₀' a)
            ⟨g₁ (_root_.Turing.TM0.init (Λ := _root_.Turing.TM1to0.Λ' M₁) l).q,
              (_root_.Turing.TM0.init (Λ := _root_.Turing.TM1to0.Λ' M₁) l).Tape⟩
            ⟨q_f', T_f⟩ k := by
          simpa [_root_.Turing.TM0.init, hg₁_def] using hk
        obtain ⟨q_f, hMrel, hMstop⟩ := (hrel k _ hsupp₀.1).mp ⟨q_f', hk', hstop⟩
        exact ⟨q_f, hMrel.reflTransGen, hMstop⟩
      · rintro ⟨q_f, hreach, hstop⟩
        rcases hreach.relatesInSteps with ⟨k, hk⟩
        obtain ⟨q_f', hMrel, hMstop⟩ := (hrel k _ hsupp₀.1).mpr ⟨q_f, hk, hstop⟩
        refine ⟨q_f', ?_, hMstop⟩
        have hMrel' : Relation.RelatesInSteps (fun a b ↦ b ∈ _root_.Turing.TM0.step M₀' a)
            (_root_.Turing.TM0.init l) ⟨q_f', T_f⟩ k := by
          simpa [_root_.Turing.TM0.init, hg₁_def] using hMrel
        exact hMrel'.reflTransGen
    intro k
    induction k with
    | zero =>
      intro c₀ hc₀
      constructor
      · rintro ⟨q_f', hr, hstop⟩
        have hcfgEq : (⟨g₁ c₀.q, c₀.Tape⟩ : _root_.Turing.TM0.Cfg PartrecTapeSymbol Λ) =
            ⟨q_f', T_f⟩ := by
          cases hr; rfl
        have hTapeEq : c₀.Tape = T_f := congrArg _root_.Turing.TM0.Cfg.Tape hcfgEq
        have hqEq : g₁ c₀.q = q_f' := congrArg _root_.Turing.TM0.Cfg.q hcfgEq
        refine ⟨c₀.q, ?_, ?_⟩
        · rw [← hTapeEq]
          exact Relation.RelatesInSteps.refl c₀
        · have hs := hstep_lift c₀ hc₀
          rw [hqEq, hTapeEq, hstop] at hs
          cases h : _root_.Turing.TM0.step M₀ c₀ with
          | none => rw [← hTapeEq]; exact h
          | some _ => simp [h] at hs
      · rintro ⟨q_f, hr, hstop⟩
        have hcfgEq : c₀ = ⟨q_f, T_f⟩ := by cases hr; rfl
        have hTapeEq : c₀.Tape = T_f := congrArg _root_.Turing.TM0.Cfg.Tape hcfgEq
        refine ⟨g₁ c₀.q, ?_, ?_⟩
        · rw [← hTapeEq]
          exact Relation.RelatesInSteps.refl _
        · rw [← hTapeEq, hstep_lift c₀ hc₀, hcfgEq, hstop]
          rfl
    | succ k ih =>
      intro c₀ hc₀
      have hs := hstep_lift c₀ hc₀
      constructor
      · rintro ⟨q_f', hr, hstop⟩
        obtain ⟨c₁', hc₁', hrest⟩ := relatesInSteps_succ_head_iff.mp hr
        cases hM : _root_.Turing.TM0.step M₀ c₀ with
        | none =>
          rw [hM, Option.map_none] at hs
          rw [Option.mem_def, hs] at hc₁'
          cases hc₁'
        | some c₁ =>
          have hc₁q : c₁.q ∈ S₀ :=
            _root_.Turing.TM0.step_supports M₀ hsupp₀ (Option.mem_def.mpr hM) hc₀
          rw [hM, Option.map_some] at hs
          rw [Option.mem_def, hs, Option.some.injEq] at hc₁'
          subst hc₁'
          obtain ⟨q_f, hMrest, hMstop⟩ := (ih c₁ hc₁q).mp ⟨q_f', hrest, hstop⟩
          exact ⟨q_f, Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hM) hMrest, hMstop⟩
      · rintro ⟨q_f, hr, hstop⟩
        obtain ⟨c₁, hc₁, hrest⟩ := relatesInSteps_succ_head_iff.mp hr
        have hc₁q : c₁.q ∈ S₀ := _root_.Turing.TM0.step_supports M₀ hsupp₀ hc₁ hc₀
        rw [Option.mem_def] at hc₁
        rw [hc₁, Option.map_some] at hs
        obtain ⟨q_f', hMrest, hMstop⟩ := (ih c₁ hc₁q).mpr ⟨q_f, hrest, hstop⟩
        exact ⟨q_f', Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hs) hMrest,
          hMstop⟩
  refine ⟨Λ, instFinΛ, instInhabΛ, compileTM0 M₀', fun v y ↦ ?_⟩
  have hinitEq :
      _root_.Turing.TM2.init (Λ := _root_.Turing.PartrecToTM2.Λ')
        (σ := Option _root_.Turing.PartrecToTM2.Γ')
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1) =
      _root_.Turing.PartrecToTM2.init c v.1 := by
    unfold _root_.Turing.TM2.init _root_.Turing.PartrecToTM2.init
    congr 1
    funext k
    cases k <;> rfl
  have hTM2_eq :
      _root_.Turing.TM2.eval _root_.Turing.PartrecToTM2.tr
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1) =
      (_root_.Turing.PartrecToTM2.trList <$> c.eval v.1) := by
    unfold _root_.Turing.TM2.eval
    rw [hinitEq, _root_.Turing.PartrecToTM2.tr_eval]
    change Part.map (fun cfg ↦ cfg.stk _root_.Turing.PartrecToTM2.K'.main)
        (Part.map _root_.Turing.PartrecToTM2.halt (c.eval v.1)) =
      Part.map _root_.Turing.PartrecToTM2.trList (c.eval v.1)
    rw [Part.map_map]
    rfl
  have hTM2_mem : ∀ out,
      out ∈ _root_.Turing.TM2.eval _root_.Turing.PartrecToTM2.tr
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1) ↔
      ∃ z ∈ f v, out = _root_.Turing.PartrecToTM2.trList [z] := by
    intro out
    rw [hTM2_eq, hc v]
    simp [eq_comm]
  constructor
  · intro hy
    have h2 : _root_.Turing.PartrecToTM2.trList [y] ∈
        _root_.Turing.TM2.eval _root_.Turing.PartrecToTM2.tr
          _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1) :=
      (hTM2_mem _).mpr ⟨y, hy, rfl⟩
    have hdom1 : (_root_.Turing.TM1.eval M₁
        (_root_.Turing.TM2to1.trInit _root_.Turing.PartrecToTM2.K'.main
          (_root_.Turing.PartrecToTM2.trList v.1))).Dom :=
      (_root_.Turing.TM2to1.tr_eval_dom (M := _root_.Turing.PartrecToTM2.tr)
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1)).mpr
        (Part.dom_iff_mem.mpr ⟨_, h2⟩)
    have hdom0 : (_root_.Turing.TM0.eval M₀
        (_root_.Turing.TM2to1.trInit _root_.Turing.PartrecToTM2.K'.main
          (_root_.Turing.PartrecToTM2.trList v.1))).Dom := by
      rw [_root_.Turing.TM1to0.tr_eval]; exact hdom1
    obtain ⟨L₁, hL₁⟩ := Part.dom_iff_mem.mp hdom0
    have hL₁' : L₁ ∈ _root_.Turing.TM1.eval M₁
        (_root_.Turing.TM2to1.trInit _root_.Turing.PartrecToTM2.K'.main
          (_root_.Turing.PartrecToTM2.trList v.1)) := by
      rwa [← _root_.Turing.TM1to0.tr_eval]
    obtain ⟨S, L', hbot, hproj, hSmain⟩ :=
      _root_.Turing.TM2to1.tr_eval (M := _root_.Turing.PartrecToTM2.tr)
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1) hL₁' h2
    simp only [_root_.Turing.TM0.eval, Part.mem_map_iff] at hL₁
    rcases hL₁ with ⟨⟨q_f, T_f⟩, hcfg, hright⟩
    obtain ⟨q_f', hcfg'⟩ := (heval_equiv (partrecEncode v) T_f).mpr ⟨q_f, hcfg⟩
    obtain ⟨g_f, hg_f, hsim⟩ := (gremlin_simulates_tm0 M₀' (partrecEncode v) T_f).mpr ⟨q_f', hcfg'⟩
    refine ⟨g_f, T_f, hg_f, hsim, L', hbot.trans hright.symm, fun idx ↦ ?_⟩
    rw [_root_.Turing.TM2to1.stk_nth_val idx (hproj _root_.Turing.PartrecToTM2.K'.main), hSmain]
  · rintro ⟨g_f, T_f, hg_f, hsim, hdec⟩
    obtain ⟨q_f', hcfg'⟩ := (gremlin_simulates_tm0 M₀' (partrecEncode v) T_f).mp ⟨g_f, hg_f, hsim⟩
    obtain ⟨q_f, hcfg⟩ := (heval_equiv (partrecEncode v) T_f).mp ⟨q_f', hcfg'⟩
    have hL₁ : T_f.right₀ ∈ _root_.Turing.TM0.eval M₀ (partrecEncode v) := by
      rw [_root_.Turing.TM0.eval, Part.mem_map_iff]
      exact ⟨⟨q_f, T_f⟩, hcfg, rfl⟩
    have hL₁' : T_f.right₀ ∈ _root_.Turing.TM1.eval M₁ (partrecEncode v) := by
      rwa [← _root_.Turing.TM1to0.tr_eval]
    have hdom2 : (_root_.Turing.TM2.eval _root_.Turing.PartrecToTM2.tr
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1)).Dom :=
      (_root_.Turing.TM2to1.tr_eval_dom (M := _root_.Turing.PartrecToTM2.tr)
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1)).mp
        (Part.dom_iff_mem.mpr ⟨_, hL₁'⟩)
    obtain ⟨out, hout⟩ := Part.dom_iff_mem.mp hdom2
    obtain ⟨z, hz, rfl⟩ := (hTM2_mem out).mp hout
    obtain ⟨S, L'', hbot'', hproj'', hSmain''⟩ :=
      _root_.Turing.TM2to1.tr_eval (M := _root_.Turing.PartrecToTM2.tr)
        _root_.Turing.PartrecToTM2.K'.main (_root_.Turing.PartrecToTM2.trList v.1) hL₁' hout
    have hdec_z : PartrecDecode T_f z := ⟨L'', hbot'', fun idx ↦ by
      rw [_root_.Turing.TM2to1.stk_nth_val idx (hproj'' _root_.Turing.PartrecToTM2.K'.main),
        hSmain'']⟩
    exact (partrecDecode_unique hdec hdec_z) ▸ hz

end UpstreamBridges

/-! ## Concrete Witness: Rodriguez's 3-State Busy Beaver Gremlin Traversal (`main.tex:571-591`) -/

section BusyBeaver3

/-- States `{A, B, C, HALT}` of the 3-state Busy Beaver Turing machine (`main.tex:571`). -/
inductive BB3State
  /-- State A. -/
  | A
  /-- State B. -/
  | B
  /-- State C. -/
  | C
  /-- Halting state HALT. -/
  | HALT
deriving DecidableEq

/-- Exact 3-state Busy Beaver 5-tuple Turing machine from `main.tex:571-591` (`false` = `"0"`,
`true` = `"1"`). -/
@[expose] def busyBeaver3TM : TuringMachine5 BB3State Bool where
  halt := {BB3State.HALT}
  blank := false
  delta q hq sym :=
    match sym, q with
    | false, .A => (.B, true, .right)
    | false, .B => (.A, true, .left)
    | false, .C => (.B, true, .left)
    | true, .A => (.C, true, .left)
    | true, .B => (.B, true, .right)
    | true, .C => (.HALT, true, .right)
    | _, .HALT => absurd rfl hq

/-- Decidable halt membership for `busyBeaver3TM`. -/
instance instDecidablePredBB3Halt : DecidablePred (· ∈ busyBeaver3TM.halt) := fun q ↦ by
  unfold busyBeaver3TM
  dsimp only [Set.mem_singleton_iff]
  infer_instance

/-- Initial configuration of the 3-state Busy Beaver (`g.V(1).sack("A")` on all-`0` tape,
`main.tex:573-574`). -/
@[expose] def bb3InitCfg : TM5Cfg BB3State Bool :=
  ⟨.A, 1, fun _ ↦ false⟩

/-- Expected final tape of `busyBeaver3TM`: `true` (`1`) on `[-2, 3]` (6 ones) and `false`
elsewhere. -/
@[expose] def bb3FinalTape : ℤ → Bool :=
  fun i ↦ decide (-2 ≤ i ∧ i ≤ 3)

/-- Expected final configuration of `busyBeaver3TM`: state `HALT` at vertex `2` with six `1`s. -/
@[expose] def bb3FinalCfg : TM5Cfg BB3State Bool :=
  ⟨.HALT, 2, bb3FinalTape⟩

@[simp]
theorem bb3FinalCfg_head : bb3FinalCfg.head = 2 := rfl

private def bb3Run (n : ℕ) (c : TM5Cfg BB3State Bool) : Option (TM5Cfg BB3State Bool) :=
  match n with
  | 0 => some c
  | n + 1 => (busyBeaver3TM.step c).bind (bb3Run n)

private theorem bb3Run_eq_relatesInSteps :
    ∀ n c c', bb3Run n c = some c' →
      Relation.RelatesInSteps (fun a b ↦ b ∈ busyBeaver3TM.step a) c c' n := by
  intro n
  induction n with
  | zero =>
    intro c c' h
    simp only [bb3Run, Option.some.injEq] at h
    subst h
    exact Relation.RelatesInSteps.refl c
  | succ n ih =>
    intro c c' h
    simp only [bb3Run] at h
    cases hst : busyBeaver3TM.step c with
    | none => simp [hst] at h
    | some mid =>
      rw [hst, Option.bind_some] at h
      exact Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hst) (ih mid c' h)

private theorem bb3Run_13 : bb3Run 13 bb3InitCfg = some bb3FinalCfg := by
  have hstep : bb3Run 13 bb3InitCfg = some ⟨.HALT, 2,
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (fun _ : ℤ ↦ false)
            1 true) 2 true) 1 true) 0 true) (-1) true) (-2) true)
            (-1) true) 0 true) 1 true) 2 true) 3 true) 2 true) 1 true⟩ := by
    rfl
  rw [hstep]
  congr 1
  unfold bb3FinalCfg
  refine TM5Cfg.ext rfl rfl ?_
  funext i
  simp only [bb3FinalTape, Function.update_apply]
  by_cases h1 : i = 1 <;> by_cases h2 : i = 2 <;> by_cases h3 : i = 3 <;>
    by_cases h0 : i = 0 <;> by_cases hm1 : i = -1 <;> by_cases hm2 : i = -2 <;>
    simp [h1, h2, h3, h0, hm1, hm2]; omega

/-- Exact verification of Rodriguez's 3-state Busy Beaver Gremlin traversal (`main.tex:571-591`):
starting from `g.V(1).sack("A")` on an all-`0` tape, `compileTM5 busyBeaver3TM` halts in exactly
`13` repeat iterations in state `HALT` at vertex `2`, having written `1` on `[-2, 3]` (6 cells)
and `0` elsewhere. Also serves as a non-degenerate joint witness for `gremlin_turing_complete`. -/
theorem busyBeaver3_gremlin_halts_in_13 :
    ∃ g_f,
      Relation.RelatesInSteps (fun a b ↦ b ∈ (compileTM5 busyBeaver3TM).step lineOut lineIn a)
        (encodeTM5Cfg bb3InitCfg) g_f 13 ∧
      (compileTM5 busyBeaver3TM).step lineOut lineIn g_f = none ∧
      SimulatesTM5Cfg g_f bb3FinalCfg ∧
      ({-2, -1, 0, 1, 2, 3} : Finset ℤ).card = 6 ∧
      (∀ i : ℤ, g_f.graph.vertexProp i () =
        some (decide (i ∈ ({-2, -1, 0, 1, 2, 3} : Finset ℤ)))) := by
  have hrel := bb3Run_eq_relatesInSteps 13 bb3InitCfg bb3FinalCfg bb3Run_13
  have hstop : busyBeaver3TM.step bb3FinalCfg = none := rfl
  obtain ⟨g_f, hgrel, hgstop, hsim⟩ :=
    (gremlin_turing_complete busyBeaver3TM bb3InitCfg bb3FinalCfg 13).mpr ⟨hrel, hstop⟩
  refine ⟨g_f, hgrel, hgstop, hsim, by decide, fun i ↦ ?_⟩
  rw [hsim.1, vertexProp_tapeLineGraph]
  congr 1
  simp only [bb3FinalCfg, bb3FinalTape, decide_eq_decide]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end BusyBeaver3

end Papers.arxiv_1508_03843

end
