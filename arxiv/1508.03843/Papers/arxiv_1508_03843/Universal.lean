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

public import Papers.arxiv_1508_03843.TuringComplete

/-!
# Universal Gremlin Machine (`main.tex:593-637`)

This module formalizes Section 6.2 of Marko A. Rodriguez, *The Gremlin Graph Traversal Machine
and Language* (`arXiv:1508.03843v1`, `main.tex:593-637`):

* Encoding both the traversal `Ψ` and the traverser set `T` inside the same `PropertyGraph` `G`
  (`UGMVertex`, `UGMEdge`, `UGMKey`, `UGMOp`, `UGMVal`, `UGMGraph`).
* Relational UGM execution `UGMStep` (`main.tex:607-625`) operating directly via `PropertyGraph`
  edge and property primitives, plus halting (`UGMHalted`, `main.tex:624`) and tape-subgraph
  result extraction (`ugmTapeResult`, `main.tex:628-634`).
* Full lockstep universality (`ugm_is_universal`) simulating any 5-tuple Turing machine in
  `6 * n + 2` UGM steps, with concrete witness `ugm_simulates_busyBeaver3` on the 3-state Busy
  Beaver.
-/

public section

namespace Papers.arxiv_1508_03843

private theorem relatesInSteps_zero_iff {α : Type*} {r : α → α → Prop} {a b : α} :
    Relation.RelatesInSteps r a b 0 ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Relation.RelatesInSteps.refl a

private theorem relatesInSteps_add {α : Type*} {r : α → α → Prop} {a b c : α} {m n : ℕ}
    (h₁ : Relation.RelatesInSteps r a b m) (h₂ : Relation.RelatesInSteps r b c n) :
    Relation.RelatesInSteps r a c (m + n) := by
  induction h₂ with
  | refl => simpa using h₁
  | tail _ _ _ _ hstep ih =>
    rw [← Nat.add_assoc]
    exact Relation.RelatesInSteps.tail _ _ _ _ ih hstep

private theorem relatesInSteps_succ_head_iff' {α : Type*} {r : α → α → Prop} {a c : α} {n : ℕ} :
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

/-! ## Section 6.2: Universal Gremlin Machine (`main.tex:593-637`) -/

section UniversalGremlinMachine

/-- Vertex role label `λ(v, label)` in a Universal Gremlin Machine graph (`main.tex:595`). -/
inductive UGMNodeLabel
  /-- Data-subgraph vertex in `G \ (Ψ ∪ T)`. -/
  | data
  /-- Step vertex in `Ψ ⊂ G` (`λ(v, label) = "step"`). -/
  | step
  /-- Traverser vertex in `T ⊂ G` (`λ(t, label) = "traverser"`). -/
  | traverser
  /-- Path-history join vertex for `Δ(t)` (`main.tex:599`). -/
  | pathEntry
deriving DecidableEq

/-- Unified vertex universe of a Universal Gremlin Machine `PropertyGraph` co-locating data `G`,
traversal steps `Ψ`, traversers `T`, and path-history entries `Δ` (`main.tex:595-603`). -/
inductive UGMVertex (V S : Type*)
  /-- Data-graph vertex `v ∈ V`. -/
  | data (v : V)
  /-- Traversal step vertex `s ∈ S`. -/
  | step (s : S)
  /-- Reified traverser vertex identified by `tid : ℕ`. -/
  | traverser (tid : ℕ)
  /-- Path-history vertex `idx` belonging to traverser `tid` (`main.tex:599`). -/
  | pathNode (tid : ℕ) (idx : ℕ)
deriving DecidableEq

/-- Unified edge universe of a Universal Gremlin Machine `PropertyGraph` (`main.tex:595-603`). -/
inductive UGMEdge (V E S Q Γ : Type*)
  /-- Data-graph edge `e ∈ E`. -/
  | dataEdge (e : E)
  /-- Sequential control-flow edge `nextStep` from step `s` to `s'` (`main.tex:595`). -/
  | nextStep (s s' : S)
  /-- Symbol-dispatch edge from `choose(values("symbol"))` step `s` on `γ` to `s'`. -/
  | branchSym (s : S) (γ : Γ) (s' : S)
  /-- Sack-dispatch edge from `choose(sack())` step `s` on `q` to `s'`. -/
  | branchSack (s : S) (q : Q) (s' : S)
  /-- Traverser location edge `μ(t)` from `traverser tid` to `data v` (`main.tex:597`). -/
  | muEdge (tid : ℕ) (v : V)
  /-- Traverser program-counter edge `ψ(t)` from `traverser tid` to `step s` (`main.tex:598`). -/
  | psiEdge (tid : ℕ) (s : S)
  /-- Traverser path-history edge from `traverser tid` to `pathNode tid idx` (`main.tex:599`). -/
  | deltaEdge (tid : ℕ) (idx : ℕ)
  /-- Location edge from `pathNode tid idx` to `data v` (`main.tex:599`). -/
  | deltaLocEdge (tid : ℕ) (idx : ℕ) (v : V)
deriving DecidableEq

/-- Property keys `K` of a Universal Gremlin Machine `PropertyGraph`
(`main.tex:595-602, 628-646`). -/
inductive UGMKey
  /-- Vertex role label (`"label"`). -/
  | label
  /-- Step operation (`"op"`). -/
  | op
  /-- Data-vertex symbol (`"symbol"`). -/
  | symbol
  /-- Traverser bulk `β(t)` (`"bulk"`, `main.tex:600`). -/
  | bulk
  /-- Traverser sack `ς(t)` (`"sack"`, `main.tex:601`). -/
  | sack
  /-- Traverser loop counter `ι(t)` (`"loops"`, `main.tex:602`). -/
  | loops
  /-- Traversal identifier (`"psiId"`, `main.tex:640-646`). -/
  | psiId
deriving DecidableEq

/-- Data-only step operations stored at `λ(s, op)` on step vertices (`main.tex:595, 609-625`). -/
inductive UGMOp (Q Γ : Type*)
  /-- Advance `μ(t)` along an outgoing data edge (`option("out", ...)`). -/
  | opOut
  /-- Advance `μ(t)` along an incoming data edge (`option("in", ...)`). -/
  | opIn
  /-- Mutate `λ(μ(t), symbol) := γ` (`property("symbol", γ)`). -/
  | opProperty (γ : Γ)
  /-- Mutate `λ(t, sack) := q` (`sack(q)`). -/
  | opWriteSack (q : Q)
  /-- Branch `ψ(t)` along `branchSym` matching `λ(μ(t), symbol)`. -/
  | opBranchSymbol
  /-- Branch `ψ(t)` along `branchSack` matching `λ(t, sack)`. -/
  | opBranchSack
  /-- Increment `λ(t, loops)` by `1` (`repeat` iteration counter). -/
  | opIncLoops
  /-- Drop `ψ(t)` so `out("psi").count() = 0` (`until(out("psi").count().is(0))`). -/
  | opHalt
deriving DecidableEq

/-- Property values `P` stored in a Universal Gremlin Machine `PropertyGraph`. -/
inductive UGMVal (Q Γ : Type*)
  /-- Vertex role label (`data`, `step`, `traverser`, `pathEntry`). -/
  | nodeLabel (l : UGMNodeLabel)
  /-- Step operation stored on a `step` vertex. -/
  | op (o : UGMOp Q Γ)
  /-- Data symbol stored on a `data` vertex. -/
  | sym (γ : Γ)
  /-- Control/sack value stored on a `traverser` vertex. -/
  | state (q : Q)
  /-- Positive bulk value `β(t)`. -/
  | bulkVal (b : ℕ+)
  /-- Natural-number metadata (`loops`, `psiId`). -/
  | natVal (n : ℕ)
deriving DecidableEq

/-- A Universal Gremlin Machine state is a single `PropertyGraph` co-locating data, steps, and
traversers (`main.tex:595-604`). -/
abbrev UGMGraph (V E S Q Γ : Type*) :=
  PropertyGraph (UGMVertex V S) (UGMEdge V E S Q Γ) UGMKey (UGMVal Q Γ)

/-- Move a `G`-encoded traverser's `μ`-edge from `v` to `v'` via `dropEdge` and `addEdge`
(`main.tex:611-618`). -/
@[expose] def ugmMoveMu {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ]
    (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V) : UGMGraph V E S Q Γ :=
  (G.dropEdge (.muEdge tid v)).addEdge (.muEdge tid v') (.traverser tid) (.data v')

/-- Advance a `G`-encoded traverser's `ψ`-edge from `s` to `s'` via `dropEdge` and `addEdge`
(`main.tex:620-622`). -/
@[expose] def ugmAdvancePsi {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ]
    (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S) : UGMGraph V E S Q Γ :=
  (G.dropEdge (.psiEdge tid s)).addEdge (.psiEdge tid s') (.traverser tid) (.step s')

section UGMPrimitiveAPI

variable {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
  [DecidableEq Q] [DecidableEq Γ]

@[simp]
theorem vertices_ugmMoveMu (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V) :
    (ugmMoveMu G tid v v').vertices = insert (.traverser tid) (insert (.data v') G.vertices) := rfl

@[simp]
theorem mem_edges_ugmMoveMu (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V) (e : UGMEdge V E S Q Γ) :
    e ∈ (ugmMoveMu G tid v v').edges ↔ e = .muEdge tid v' ∨ (e ∈ G.edges ∧ e ≠ .muEdge tid v) := by
  simp [ugmMoveMu]

@[simp]
theorem src_ugmMoveMu (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V) (e : UGMEdge V E S Q Γ) :
    (ugmMoveMu G tid v v').src e = if e = .muEdge tid v' then .traverser tid else G.src e := rfl

@[simp]
theorem dst_ugmMoveMu (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V) (e : UGMEdge V E S Q Γ) :
    (ugmMoveMu G tid v v').dst e = if e = .muEdge tid v' then .data v' else G.dst e := rfl

@[simp]
theorem prop_ugmMoveMu (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V) :
    (ugmMoveMu G tid v v').prop = G.prop := rfl

@[simp]
theorem vertexProp_ugmMoveMu (G : UGMGraph V E S Q Γ) (tid : ℕ) (v v' : V)
    (w : UGMVertex V S) (k : UGMKey) :
    (ugmMoveMu G tid v v').vertexProp w k = G.vertexProp w k := rfl

@[simp]
theorem vertices_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S) :
    (ugmAdvancePsi G tid s s').vertices =
      insert (.traverser tid) (insert (.step s') G.vertices) := rfl

@[simp]
theorem mem_edges_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S)
    (e : UGMEdge V E S Q Γ) :
    e ∈ (ugmAdvancePsi G tid s s').edges ↔
      e = .psiEdge tid s' ∨ (e ∈ G.edges ∧ e ≠ .psiEdge tid s) := by
  simp [ugmAdvancePsi]

@[simp]
theorem src_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S) (e : UGMEdge V E S Q Γ) :
    (ugmAdvancePsi G tid s s').src e =
      if e = .psiEdge tid s' then .traverser tid else G.src e := rfl

@[simp]
theorem dst_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S) (e : UGMEdge V E S Q Γ) :
    (ugmAdvancePsi G tid s s').dst e = if e = .psiEdge tid s' then .step s' else G.dst e := rfl

@[simp]
theorem prop_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S) :
    (ugmAdvancePsi G tid s s').prop = G.prop := rfl

@[simp]
theorem vertexProp_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid : ℕ) (s s' : S)
    (w : UGMVertex V S) (k : UGMKey) :
    (ugmAdvancePsi G tid s s').vertexProp w k = G.vertexProp w k := rfl

theorem ugmMoveMu_comm_ugmMoveMu (G : UGMGraph V E S Q Γ) {tid₁ tid₂ : ℕ} (htid : tid₁ ≠ tid₂)
    (v₁ v₁' v₂ v₂' : V) :
    ugmMoveMu (ugmMoveMu G tid₁ v₁ v₁') tid₂ v₂ v₂' =
      ugmMoveMu (ugmMoveMu G tid₂ v₂ v₂') tid₁ v₁ v₁' := by
  unfold ugmMoveMu
  calc
    (((G.dropEdge (.muEdge tid₁ v₁)).addEdge (.muEdge tid₁ v₁') (.traverser tid₁)
      (.data v₁')).dropEdge (.muEdge tid₂ v₂)).addEdge (.muEdge tid₂ v₂') (.traverser tid₂)
      (.data v₂')
    _ = (((G.dropEdge (.muEdge tid₁ v₁)).dropEdge (.muEdge tid₂ v₂)).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁')).addEdge
          (.muEdge tid₂ v₂') (.traverser tid₂) (.data v₂') := by
      rw [← PropertyGraph.dropEdge_addEdge_comm _ (by simp [htid.symm])]
    _ = (((G.dropEdge (.muEdge tid₂ v₂)).dropEdge (.muEdge tid₁ v₁)).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁')).addEdge
          (.muEdge tid₂ v₂') (.traverser tid₂) (.data v₂') := by
      rw [PropertyGraph.dropEdge_comm]
    _ = (((G.dropEdge (.muEdge tid₂ v₂)).dropEdge (.muEdge tid₁ v₁)).addEdge
          (.muEdge tid₂ v₂') (.traverser tid₂) (.data v₂')).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁') := by
      rw [PropertyGraph.addEdge_comm _ (by simp [htid])]
    _ = (((G.dropEdge (.muEdge tid₂ v₂)).addEdge (.muEdge tid₂ v₂') (.traverser tid₂)
          (.data v₂')).dropEdge (.muEdge tid₁ v₁)).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁') := by
      rw [PropertyGraph.dropEdge_addEdge_comm _ (by simp [htid])]

theorem ugmMoveMu_comm_ugmAdvancePsi (G : UGMGraph V E S Q Γ) (tid₁ tid₂ : ℕ) (v₁ v₁' : V)
    (s₂ s₂' : S) :
    ugmAdvancePsi (ugmMoveMu G tid₁ v₁ v₁') tid₂ s₂ s₂' =
      ugmMoveMu (ugmAdvancePsi G tid₂ s₂ s₂') tid₁ v₁ v₁' := by
  unfold ugmMoveMu ugmAdvancePsi
  calc
    (((G.dropEdge (.muEdge tid₁ v₁)).addEdge (.muEdge tid₁ v₁') (.traverser tid₁)
      (.data v₁')).dropEdge (.psiEdge tid₂ s₂)).addEdge (.psiEdge tid₂ s₂') (.traverser tid₂)
      (.step s₂')
    _ = (((G.dropEdge (.muEdge tid₁ v₁)).dropEdge (.psiEdge tid₂ s₂)).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁')).addEdge
          (.psiEdge tid₂ s₂') (.traverser tid₂) (.step s₂') := by
      rw [← PropertyGraph.dropEdge_addEdge_comm _ (by simp)]
    _ = (((G.dropEdge (.psiEdge tid₂ s₂)).dropEdge (.muEdge tid₁ v₁)).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁')).addEdge
          (.psiEdge tid₂ s₂') (.traverser tid₂) (.step s₂') := by
      rw [PropertyGraph.dropEdge_comm]
    _ = (((G.dropEdge (.psiEdge tid₂ s₂)).dropEdge (.muEdge tid₁ v₁)).addEdge
          (.psiEdge tid₂ s₂') (.traverser tid₂) (.step s₂')).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁') := by
      rw [PropertyGraph.addEdge_comm _ (by simp)]
    _ = (((G.dropEdge (.psiEdge tid₂ s₂)).addEdge (.psiEdge tid₂ s₂') (.traverser tid₂)
          (.step s₂')).dropEdge (.muEdge tid₁ v₁)).addEdge
          (.muEdge tid₁ v₁') (.traverser tid₁) (.data v₁') := by
      rw [PropertyGraph.dropEdge_addEdge_comm _ (by simp)]

theorem ugmAdvancePsi_comm_ugmAdvancePsi (G : UGMGraph V E S Q Γ) {tid₁ tid₂ : ℕ}
    (htid : tid₁ ≠ tid₂) (s₁ s₁' s₂ s₂' : S) :
    ugmAdvancePsi (ugmAdvancePsi G tid₁ s₁ s₁') tid₂ s₂ s₂' =
      ugmAdvancePsi (ugmAdvancePsi G tid₂ s₂ s₂') tid₁ s₁ s₁' := by
  unfold ugmAdvancePsi
  calc
    (((G.dropEdge (.psiEdge tid₁ s₁)).addEdge (.psiEdge tid₁ s₁') (.traverser tid₁)
      (.step s₁')).dropEdge (.psiEdge tid₂ s₂)).addEdge (.psiEdge tid₂ s₂') (.traverser tid₂)
      (.step s₂')
    _ = (((G.dropEdge (.psiEdge tid₁ s₁)).dropEdge (.psiEdge tid₂ s₂)).addEdge
          (.psiEdge tid₁ s₁') (.traverser tid₁) (.step s₁')).addEdge
          (.psiEdge tid₂ s₂') (.traverser tid₂) (.step s₂') := by
      rw [← PropertyGraph.dropEdge_addEdge_comm _ (by simp [htid.symm])]
    _ = (((G.dropEdge (.psiEdge tid₂ s₂)).dropEdge (.psiEdge tid₁ s₁)).addEdge
          (.psiEdge tid₁ s₁') (.traverser tid₁) (.step s₁')).addEdge
          (.psiEdge tid₂ s₂') (.traverser tid₂) (.step s₂') := by
      rw [PropertyGraph.dropEdge_comm]
    _ = (((G.dropEdge (.psiEdge tid₂ s₂)).dropEdge (.psiEdge tid₁ s₁)).addEdge
          (.psiEdge tid₂ s₂') (.traverser tid₂) (.step s₂')).addEdge
          (.psiEdge tid₁ s₁') (.traverser tid₁) (.step s₁') := by
      rw [PropertyGraph.addEdge_comm _ (by simp [htid])]
    _ = (((G.dropEdge (.psiEdge tid₂ s₂)).addEdge (.psiEdge tid₂ s₂') (.traverser tid₂)
          (.step s₂')).dropEdge (.psiEdge tid₁ s₁)).addEdge
          (.psiEdge tid₁ s₁') (.traverser tid₁) (.step s₁') := by
      rw [PropertyGraph.dropEdge_addEdge_comm _ (by simp [htid])]

theorem ugmAdvancePsi_dropEdge_comm (G : UGMGraph V E S Q Γ) {tid₁ tid₂ : ℕ}
    (htid : tid₁ ≠ tid₂) (s₁ s₁' s₂ : S) :
    (ugmAdvancePsi G tid₁ s₁ s₁').dropEdge (.psiEdge tid₂ s₂) =
      ugmAdvancePsi (G.dropEdge (.psiEdge tid₂ s₂)) tid₁ s₁ s₁' := by
  unfold ugmAdvancePsi
  rw [← PropertyGraph.dropEdge_addEdge_comm _ (by simp [htid.symm]), PropertyGraph.dropEdge_comm]

theorem ugmMoveMu_dropEdge_comm (G : UGMGraph V E S Q Γ) (tid₁ tid₂ : ℕ) (v₁ v₁' : V) (s₂ : S) :
    (ugmMoveMu G tid₁ v₁ v₁').dropEdge (.psiEdge tid₂ s₂) =
      ugmMoveMu (G.dropEdge (.psiEdge tid₂ s₂)) tid₁ v₁ v₁' := by
  unfold ugmMoveMu
  rw [← PropertyGraph.dropEdge_addEdge_comm _ (by simp), PropertyGraph.dropEdge_comm]

theorem ugmAdvancePsi_setVertexProp (G : UGMGraph V E S Q Γ) (v : UGMVertex V S) (k : UGMKey)
    (p : UGMVal Q Γ) (tid : ℕ) (s s' : S) :
    ugmAdvancePsi (G.setVertexProp v k p) tid s s' =
      (ugmAdvancePsi G tid s s').setVertexProp v k p := rfl

theorem ugmMoveMu_setVertexProp (G : UGMGraph V E S Q Γ) (v : UGMVertex V S) (k : UGMKey)
    (p : UGMVal Q Γ) (tid : ℕ) (u u' : V) :
    ugmMoveMu (G.setVertexProp v k p) tid u u' =
      (ugmMoveMu G tid u u').setVertexProp v k p := rfl

end UGMPrimitiveAPI

/-- A `G`-encoded traverser `tid` is halted iff it has no outgoing `psi` edge
(`until(out("psi").count().is(0))`, `main.tex:624, 644`). -/
@[expose] def UGMHalted {V E S Q Γ : Type*} (G : UGMGraph V E S Q Γ) (tid : ℕ) : Prop :=
  ∀ s : S, UGMEdge.psiEdge tid s ∉ G.edges

/-- One execution step of the Universal Gremlin Machine `Ψ_UGM` (`main.tex:607-625`) advancing
`G`-encoded traverser `tid` inside `G` using exclusively `PropertyGraph` edge/property lookups
and mutations. -/
inductive UGMStep {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ] :
    UGMGraph V E S Q Γ → ℕ → UGMGraph V E S Q Γ → Prop
  /-- `option("out", ...)`: move `μ(t)` along an outgoing data edge and advance `ψ(t)`. -/
  | stepOut {G : UGMGraph V E S Q Γ} {tid : ℕ} {v v' : V} {e : E} {s s' : S}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opOut))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (he : UGMEdge.dataEdge e ∈ G.edges)
      (hsrc : G.src (.dataEdge e) = .data v)
      (hdst : G.dst (.dataEdge e) = .data v')
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStep G tid (ugmAdvancePsi (ugmMoveMu G tid v v') tid s s')
  /-- `option("in", ...)`: move `μ(t)` along an incoming data edge and advance `ψ(t)`. -/
  | stepIn {G : UGMGraph V E S Q Γ} {tid : ℕ} {v v' : V} {e : E} {s s' : S}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opIn))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (he : UGMEdge.dataEdge e ∈ G.edges)
      (hsrc : G.src (.dataEdge e) = .data v')
      (hdst : G.dst (.dataEdge e) = .data v)
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStep G tid (ugmAdvancePsi (ugmMoveMu G tid v v') tid s s')
  /-- `property("symbol", γ)`: write `λ(μ(t), symbol) := γ` and advance `ψ(t)`. -/
  | stepProperty {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {γ : Γ}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op (.opProperty γ)))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStep G tid (ugmAdvancePsi (G.setVertexProp (.data v) .symbol (.sym γ)) tid s s')
  /-- `sack(q)`: write `λ(t, sack) := q` and advance `ψ(t)`. -/
  | stepWriteSack {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {q : Q}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op (.opWriteSack q)))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStep G tid (ugmAdvancePsi (G.setVertexProp (.traverser tid) .sack (.state q)) tid s s')
  /-- `choose(values("symbol"))`: read `λ(μ(t), symbol)` and follow matching `branchSym` edge. -/
  | stepBranchSymbol {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {γ : Γ}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opBranchSymbol))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hsym : G.vertexProp (.data v) .symbol = some (.sym γ))
      (hbr : UGMEdge.branchSym s γ s' ∈ G.edges) :
      UGMStep G tid (ugmAdvancePsi G tid s s')
  /-- `choose(sack())`: read `λ(t, sack)` and follow matching `branchSack` edge. -/
  | stepBranchSack {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {q : Q}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opBranchSack))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hsack : G.vertexProp (.traverser tid) .sack = some (.state q))
      (hbr : UGMEdge.branchSack s q s' ∈ G.edges) :
      UGMStep G tid (ugmAdvancePsi G tid s s')
  /-- Increment loop counter `λ(t, loops) ↦ n + 1` and advance `ψ(t)`. -/
  | stepIncLoops {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s s' : S} {n : ℕ}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opIncLoops))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges)
      (hloops : G.vertexProp (.traverser tid) .loops = some (.natVal n))
      (hnext : UGMEdge.nextStep s s' ∈ G.edges) :
      UGMStep G tid
        (ugmAdvancePsi (G.setVertexProp (.traverser tid) .loops (.natVal (n + 1))) tid s s')
  /-- Halt traverser `tid` by dropping `ψ(t)` (`out("psi").count() = 0`). -/
  | stepHalt {G : UGMGraph V E S Q Γ} {tid : ℕ} {v : V} {s : S}
      (ht : G.vertexProp (.traverser tid) .label = some (.nodeLabel .traverser))
      (hs : G.vertexProp (.step s) .label = some (.nodeLabel .step))
      (hop : G.vertexProp (.step s) .op = some (.op .opHalt))
      (hmu : UGMEdge.muEdge tid v ∈ G.edges)
      (hpsi : UGMEdge.psiEdge tid s ∈ G.edges) :
      UGMStep G tid (G.dropEdge (.psiEdge tid s))

/-- A halted `G`-encoded traverser cannot take any `UGMStep`. -/
theorem not_ugmStep_of_halted {V E S Q Γ : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq S]
    [DecidableEq Q] [DecidableEq Γ]
    {G G' : UGMGraph V E S Q Γ} {tid : ℕ} (h : UGMHalted G tid) : ¬ UGMStep G tid G' := by
  intro hstep
  cases hstep with
  | stepOut _ _ _ _ hpsi => exact h _ hpsi
  | stepIn _ _ _ _ hpsi => exact h _ hpsi
  | stepProperty _ _ _ _ hpsi => exact h _ hpsi
  | stepWriteSack _ _ _ _ hpsi => exact h _ hpsi
  | stepBranchSymbol _ _ _ _ hpsi => exact h _ hpsi
  | stepBranchSack _ _ _ _ hpsi => exact h _ hpsi
  | stepIncLoops _ _ _ _ hpsi => exact h _ hpsi
  | stepHalt _ _ _ _ hpsi => exact h _ hpsi

/-- Tape-subgraph result multiset (`main.tex:628-634`): collects `λ(v, symbol)` over every vertex
in `verts` whose label is neither `traverser` nor `step`. -/
@[expose] def ugmTapeResult {V E S Q Γ : Type*}
    (G : UGMGraph V E S Q Γ) (verts : Finset (UGMVertex V S)) : Multiset Γ :=
  verts.val.bind fun v ↦
    match G.vertexProp v .label with
    | some (.nodeLabel .traverser) => 0
    | some (.nodeLabel .step) => 0
    | _ =>
      match G.vertexProp v .symbol with
      | some (.sym γ) => {γ}
      | _ => 0

/-! ### Encoding Any 5-Tuple Turing Machine Inside a Single `UGMGraph` -/

/-- Step-vertex identifiers for the `G`-encoded traversal `Ψ_M` simulating a 5-tuple Turing
machine `M`. -/
inductive TM5StepNode (Q Γ : Type*)
  /-- Dispatch on `λ(t, sack)` to either `haltNode` or `readSym q`. -/
  | readSack
  /-- Terminal step dropping `ψ(t)` to halt the `G`-encoded traverser. -/
  | haltNode
  /-- Dispatch on `λ(μ(t), symbol)` for non-halting state `q`. -/
  | readSym (q : Q)
  /-- Execute `property("symbol", γ')` for transition `(q, γ)`. -/
  | doWrite (q : Q) (γ : Γ)
  /-- Execute `in()` or `out()` for transition `(q, γ)`. -/
  | doMove (q : Q) (γ : Γ)
  /-- Execute `sack(q')` for transition `(q, γ)`. -/
  | doSack (q : Q) (γ : Γ)
  /-- Increment `λ(t, loops)` and loop back to `readSack`. -/
  | doLoop
deriving DecidableEq

/-- Operation stored at `λ(step s, op)` in the `G`-encoded traversal `Ψ_M`. -/
@[expose] def tm5StepOp {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)] :
    TM5StepNode Q Γ → UGMOp Q Γ
  | .readSack => .opBranchSack
  | .haltNode => .opHalt
  | .readSym _ => .opBranchSymbol
  | .doWrite q γ => if hq : q ∈ M.halt then .opHalt else .opProperty (M.delta q hq γ).2.1
  | .doMove q γ =>
    if hq : q ∈ M.halt then .opHalt
    else match (M.delta q hq γ).2.2 with
      | .left => .opIn
      | .right => .opOut
  | .doSack q γ => if hq : q ∈ M.halt then .opHalt else .opWriteSack (M.delta q hq γ).1
  | .doLoop => .opIncLoops

@[simp]
theorem tm5StepOp_readSack {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)] :
    tm5StepOp M .readSack = .opBranchSack := rfl

@[simp]
theorem tm5StepOp_haltNode {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)] :
    tm5StepOp M .haltNode = .opHalt := rfl

@[simp]
theorem tm5StepOp_readSym {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (q : Q) : tm5StepOp M (.readSym q) = .opBranchSymbol := rfl

@[simp]
theorem tm5StepOp_doWrite {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    {q : Q} (hq : q ∉ M.halt) (γ : Γ) :
    tm5StepOp M (.doWrite q γ) = .opProperty (M.delta q hq γ).2.1 := by
  unfold tm5StepOp
  simp [(hq : q ∉ M.halt)]

@[simp]
theorem tm5StepOp_doMove_left {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    {q : Q} (hq : q ∉ M.halt) {γ : Γ} (hdir : (M.delta q hq γ).2.2 = .left) :
    tm5StepOp M (.doMove q γ) = .opIn := by
  unfold tm5StepOp
  simp [(hq : q ∉ M.halt), hdir]

@[simp]
theorem tm5StepOp_doMove_right {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    {q : Q} (hq : q ∉ M.halt) {γ : Γ} (hdir : (M.delta q hq γ).2.2 = .right) :
    tm5StepOp M (.doMove q γ) = .opOut := by
  unfold tm5StepOp
  simp [(hq : q ∉ M.halt), hdir]

@[simp]
theorem tm5StepOp_doSack {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    {q : Q} (hq : q ∉ M.halt) (γ : Γ) :
    tm5StepOp M (.doSack q γ) = .opWriteSack (M.delta q hq γ).1 := by
  unfold tm5StepOp
  simp [(hq : q ∉ M.halt)]

@[simp]
theorem tm5StepOp_doLoop {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)] :
    tm5StepOp M .doLoop = .opIncLoops := rfl

/-- Sequential `nextStep` control-flow edges of `Ψ_M`. -/
@[expose] def tm5NextStep {Q Γ : Type*} (s s' : TM5StepNode Q Γ) : Prop :=
  (∃ q γ, s = .doWrite q γ ∧ s' = .doMove q γ) ∨
  (∃ q γ, s = .doMove q γ ∧ s' = .doSack q γ) ∨
  (∃ q γ, s = .doSack q γ ∧ s' = .doLoop) ∨
  (s = .doLoop ∧ s' = .readSack)

theorem tm5NextStep_doWrite {Q Γ : Type*} (q : Q) (γ : Γ) :
    tm5NextStep (.doWrite q γ) (.doMove q γ) := Or.inl ⟨q, γ, rfl, rfl⟩

theorem tm5NextStep_doMove {Q Γ : Type*} (q : Q) (γ : Γ) :
    tm5NextStep (.doMove q γ) (.doSack q γ) := Or.inr (Or.inl ⟨q, γ, rfl, rfl⟩)

theorem tm5NextStep_doSack {Q Γ : Type*} (q : Q) (γ : Γ) :
    tm5NextStep (.doSack q γ) .doLoop := Or.inr (Or.inr (Or.inl ⟨q, γ, rfl, rfl⟩))

theorem tm5NextStep_doLoop {Q Γ : Type*} :
    tm5NextStep (.doLoop : TM5StepNode Q Γ) .readSack := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Symbol-dispatch edges `branchSym` of `Ψ_M`. -/
@[expose] def tm5BranchSym {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    (s : TM5StepNode Q Γ) (γ : Γ) (s' : TM5StepNode Q Γ) : Prop :=
  ∃ q, s = .readSym q ∧ q ∉ M.halt ∧ s' = .doWrite q γ

theorem tm5BranchSym_readSym {Q Γ : Type*} (M : TuringMachine5 Q Γ) {q : Q} (hq : q ∉ M.halt)
    (γ : Γ) : tm5BranchSym M (.readSym q) γ (.doWrite q γ) := ⟨q, rfl, hq, rfl⟩

/-- Sack-dispatch edges `branchSack` of `Ψ_M`. -/
@[expose] def tm5BranchSack {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (s : TM5StepNode Q Γ) (q : Q) (s' : TM5StepNode Q Γ) : Prop :=
  s = .readSack ∧ s' = if q ∈ M.halt then .haltNode else .readSym q

theorem tm5BranchSack_readSack {Q Γ : Type*} (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (q : Q) : tm5BranchSack M .readSack q (if q ∈ M.halt then .haltNode else .readSym q) :=
  ⟨rfl, rfl⟩

/-- Canonical endpoint source function for `UGMEdge` given a data-edge source function. -/
@[expose] def ugmEdgeSrc {V E S Q Γ : Type*} (dataSrc : E → V) :
    UGMEdge V E S Q Γ → UGMVertex V S
  | .dataEdge e => .data (dataSrc e)
  | .nextStep s _ => .step s
  | .branchSym s _ _ => .step s
  | .branchSack s _ _ => .step s
  | .muEdge tid _ => .traverser tid
  | .psiEdge tid _ => .traverser tid
  | .deltaEdge tid _ => .traverser tid
  | .deltaLocEdge tid idx _ => .pathNode tid idx

@[simp]
theorem ugmEdgeSrc_dataEdge {V E S Q Γ : Type*} (dataSrc : E → V) (e : E) :
    ugmEdgeSrc (S := S) (Q := Q) (Γ := Γ) dataSrc (.dataEdge e) = .data (dataSrc e) := rfl

/-- Canonical endpoint destination function for `UGMEdge` given a data-edge destination function. -/
@[expose] def ugmEdgeDst {V E S Q Γ : Type*} (dataDst : E → V) :
    UGMEdge V E S Q Γ → UGMVertex V S
  | .dataEdge e => .data (dataDst e)
  | .nextStep _ s' => .step s'
  | .branchSym _ _ s' => .step s'
  | .branchSack _ _ s' => .step s'
  | .muEdge _ v => .data v
  | .psiEdge _ s => .step s
  | .deltaEdge tid idx => .pathNode tid idx
  | .deltaLocEdge _ _ v => .data v

@[simp]
theorem ugmEdgeDst_dataEdge {V E S Q Γ : Type*} (dataDst : E → V) (e : E) :
    ugmEdgeDst (S := S) (Q := Q) (Γ := Γ) dataDst (.dataEdge e) = .data (dataDst e) := rfl

/-- Complete `G`-encoded Universal Gremlin Machine state embedding the bi-infinite tape line
graph, the traversal `Ψ_M`, and a single traverser `tid` (`psiId = pid`, loop count `loops`,
program counter `pc`, TM configuration `c`) inside one `PropertyGraph` (`main.tex:595-604`). -/
@[expose] def encodeTM5InGraph {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ))
    (c : TM5Cfg Q Γ) : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ where
  vertices := Set.univ
  edges := {e | match e with
    | .dataEdge _ => True
    | .nextStep s₁ s₂ => tm5NextStep s₁ s₂
    | .branchSym s₁ γ s₂ => tm5BranchSym M s₁ γ s₂
    | .branchSack s₁ q s₂ => tm5BranchSack M s₁ q s₂
    | .muEdge tid' v => tid' = tid ∧ v = c.head
    | .psiEdge tid' s => tid' = tid ∧ pc = some s
    | .deltaEdge _ _ => False
    | .deltaLocEdge _ _ _ => False}
  src := ugmEdgeSrc id
  dst := ugmEdgeDst (· + 1)
  src_mem _ _ := trivial
  dst_mem _ _ := trivial
  prop x k :=
    match x with
    | .inr _ => none
    | .inl (.data i) =>
      match k with
      | .label => some (.nodeLabel .data)
      | .symbol => some (.sym (c.tape i))
      | _ => none
    | .inl (.step s) =>
      match k with
      | .label => some (.nodeLabel .step)
      | .op => some (.op (tm5StepOp M s))
      | _ => none
    | .inl (.traverser tid') =>
      if tid' = tid then
        match k with
        | .label => some (.nodeLabel .traverser)
        | .bulk => some (.bulkVal 1)
        | .sack => some (.state c.state)
        | .loops => some (.natVal loops)
        | .psiId => some (.natVal pid)
        | _ => none
      else none
    | .inl (.pathNode _ _) =>
      match k with
      | .label => some (.nodeLabel .pathEntry)
      | _ => none

@[simp]
private theorem vertexProp_encodeTM5_data {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ))
    (c : TM5Cfg Q Γ) (i : ℤ) (k : UGMKey) :
    (encodeTM5InGraph M tid pid loops pc c).vertexProp (.data i) k =
      match k with
      | .label => some (.nodeLabel .data)
      | .symbol => some (.sym (c.tape i))
      | _ => none := rfl

@[simp]
private theorem vertexProp_encodeTM5_step {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ))
    (c : TM5Cfg Q Γ) (s : TM5StepNode Q Γ) (k : UGMKey) :
    (encodeTM5InGraph M tid pid loops pc c).vertexProp (.step s) k =
      match k with
      | .label => some (.nodeLabel .step)
      | .op => some (.op (tm5StepOp M s))
      | _ => none := rfl

@[simp]
private theorem vertexProp_encodeTM5_traverser {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ))
    (c : TM5Cfg Q Γ) (tid' : ℕ) (k : UGMKey) :
    (encodeTM5InGraph M tid pid loops pc c).vertexProp (.traverser tid') k =
      if tid' = tid then
        match k with
        | .label => some (.nodeLabel .traverser)
        | .bulk => some (.bulkVal 1)
        | .sack => some (.state c.state)
        | .loops => some (.natVal loops)
        | .psiId => some (.natVal pid)
        | _ => none
      else none := rfl

@[simp]
private theorem vertexProp_encodeTM5_pathNode {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ))
    (c : TM5Cfg Q Γ) (tid' idx : ℕ) (k : UGMKey) :
    (encodeTM5InGraph M tid pid loops pc c).vertexProp (.pathNode tid' idx) k =
      match k with
      | .label => some (.nodeLabel .pathEntry)
      | _ => none := rfl

private theorem encodeTM5_advancePsi {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (s s' : TM5StepNode Q Γ) (c : TM5Cfg Q Γ) :
    ugmAdvancePsi (encodeTM5InGraph M tid pid loops (some s) c) tid s s' =
      encodeTM5InGraph M tid pid loops (some s') c := by
  ext x k
  · simp [encodeTM5InGraph]
  · cases x with
    | psiEdge tid' st =>
      simp only [mem_edges_ugmAdvancePsi, encodeTM5InGraph, Set.mem_ofPred_eq,
        UGMEdge.psiEdge.injEq, Option.some.injEq]
      aesop
    | _ => simp [encodeTM5InGraph]
  · simp only [src_ugmAdvancePsi, encodeTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [dst_ugmAdvancePsi, encodeTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · rfl

private theorem encodeTM5_dropPsi {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (s : TM5StepNode Q Γ) (c : TM5Cfg Q Γ) :
    (encodeTM5InGraph M tid pid loops (some s) c).dropEdge (.psiEdge tid s) =
      encodeTM5InGraph M tid pid loops none c := by
  ext x k
  · rfl
  · cases x with
    | psiEdge tid' st =>
      simp only [PropertyGraph.mem_edges_dropEdge, encodeTM5InGraph, Set.mem_ofPred_eq,
        Option.some.injEq, reduceCtorEq, and_false]
      aesop
    | _ => simp [encodeTM5InGraph]
  · rfl
  · rfl
  · rfl

private theorem encodeTM5_moveMu {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ)) (c : TM5Cfg Q Γ) (v' : ℤ) :
    ugmMoveMu (encodeTM5InGraph M tid pid loops pc c) tid c.head v' =
      encodeTM5InGraph M tid pid loops pc { c with head := v' } := by
  ext x k
  · simp [encodeTM5InGraph]
  · cases x with
    | muEdge tid' v =>
      simp only [mem_edges_ugmMoveMu, encodeTM5InGraph, Set.mem_ofPred_eq, UGMEdge.muEdge.injEq]
      aesop
    | _ => simp [encodeTM5InGraph]
  · simp only [src_ugmMoveMu, encodeTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · simp only [dst_ugmMoveMu, encodeTM5InGraph]
    split_ifs with h
    · subst h; rfl
    · rfl
  · rfl

private theorem encodeTM5_setSymbol {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ)) (c : TM5Cfg Q Γ) (γ' : Γ) :
    (encodeTM5InGraph M tid pid loops pc c).setVertexProp (.data c.head) .symbol (.sym γ') =
      encodeTM5InGraph M tid pid loops pc
        { c with tape := Function.update c.tape c.head γ' } := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      cases v with
      | data i =>
        cases k <;> simp [encodeTM5InGraph, Function.update_apply]
        by_cases h : i = c.head <;> simp [h]
      | step s => simp [encodeTM5InGraph]
      | traverser tid' => simp [encodeTM5InGraph]
      | pathNode tid' idx => simp [encodeTM5InGraph]

private theorem encodeTM5_setSack {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ)) (c : TM5Cfg Q Γ) (q' : Q) :
    (encodeTM5InGraph M tid pid loops pc c).setVertexProp (.traverser tid) .sack (.state q') =
      encodeTM5InGraph M tid pid loops pc { c with state := q' } := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      cases v with
      | traverser tid' =>
        cases k <;> by_cases h : tid' = tid <;> simp [encodeTM5InGraph, h]
      | data i => simp [encodeTM5InGraph]
      | step s => simp [encodeTM5InGraph]
      | pathNode tid' idx => simp [encodeTM5InGraph]

private theorem encodeTM5_setLoops {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ)) (c : TM5Cfg Q Γ) (n : ℕ) :
    (encodeTM5InGraph M tid pid loops pc c).setVertexProp (.traverser tid) .loops (.natVal n) =
      encodeTM5InGraph M tid pid n pc c := by
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      cases v with
      | traverser tid' =>
        cases k <;> by_cases h : tid' = tid <;> simp [encodeTM5InGraph, h]
      | data i => simp [encodeTM5InGraph]
      | step s => simp [encodeTM5InGraph]
      | pathNode tid' idx => simp [encodeTM5InGraph]

private theorem ugmStep_encodeTM5_readSack_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some .readSack) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid loops
        (some (if c.state ∈ M.halt then .haltNode else .readSym c.state)) c := by
  constructor
  · intro h
    cases h with
    | stepBranchSack _ _ hop hmu hpsi hsack hbr =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
      subst hpsi; subst hmu
      simp only [vertexProp_encodeTM5_traverser, ↓reduceIte, Option.some.injEq,
        UGMVal.state.injEq] at hsack
      subst hsack
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5BranchSack, true_and] at hbr
      subst hbr
      exact encodeTM5_advancePsi M tid pid loops .readSack _ c
    | stepOut _ _ hop _ hpsi | stepIn _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi
    | stepWriteSack _ _ hop _ hpsi | stepBranchSymbol _ _ hop _ hpsi
    | stepIncLoops _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      simp at hop
  · rintro rfl
    rw [← encodeTM5_advancePsi M tid pid loops .readSack
      (if c.state ∈ M.halt then .haltNode else .readSym c.state) c]
    apply UGMStep.stepBranchSack (v := c.head) (q := c.state)
    · simp
    · simp
    · simp
    · simp [encodeTM5InGraph]
    · simp [encodeTM5InGraph]
    · simp
    · simp [encodeTM5InGraph, tm5BranchSack]

private theorem ugmStep_encodeTM5_haltNode_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some .haltNode) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid loops none c := by
  constructor
  · intro h
    cases h with
    | stepHalt _ _ _ _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      exact encodeTM5_dropPsi M tid pid loops .haltNode c
    | stepOut _ _ hop _ hpsi | stepIn _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi
    | stepWriteSack _ _ hop _ hpsi | stepBranchSymbol _ _ hop _ hpsi
    | stepBranchSack _ _ hop _ hpsi | stepIncLoops _ _ hop _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      simp at hop
  · rintro rfl
    rw [← encodeTM5_dropPsi M tid pid loops .haltNode c]
    refine UGMStep.stepHalt
      (v := c.head)
      (by simp)
      (by simp)
      (by simp)
      (by simp [encodeTM5InGraph])
      (by simp [encodeTM5InGraph])

private theorem ugmStep_encodeTM5_readSym_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) {q : Q} (hq : q ∉ M.halt)
    (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some (.readSym q)) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid loops (some (.doWrite q (c.tape c.head))) c := by
  constructor
  · intro h
    cases h with
    | stepBranchSymbol _ _ _ hmu hpsi hsym hbr =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
      subst hpsi; subst hmu
      simp only [vertexProp_encodeTM5_data, Option.some.injEq,
        UGMVal.sym.injEq] at hsym
      subst hsym
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5BranchSym, TM5StepNode.readSym.injEq,
        exists_eq_left'] at hbr
      rcases hbr with ⟨_, rfl⟩
      exact encodeTM5_advancePsi M tid pid loops (.readSym q) _ c
    | stepOut _ _ hop _ hpsi | stepIn _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi
    | stepWriteSack _ _ hop _ hpsi | stepBranchSack _ _ hop _ hpsi
    | stepIncLoops _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      simp at hop
  · rintro rfl
    rw [← encodeTM5_advancePsi M tid pid loops (.readSym q) (.doWrite q (c.tape c.head)) c]
    apply UGMStep.stepBranchSymbol (v := c.head) (γ := c.tape c.head)
    · simp
    · simp
    · simp
    · simp [encodeTM5InGraph]
    · simp [encodeTM5InGraph]
    · simp
    · simp [encodeTM5InGraph, tm5BranchSym, hq]

private theorem ugmStep_encodeTM5_doWrite_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) {q : Q} (hq : q ∉ M.halt) (γ : Γ)
    (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some (.doWrite q γ)) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid loops (some (.doMove q γ))
        { c with tape := Function.update c.tape c.head (M.delta q hq γ).2.1 } := by
  constructor
  · intro h
    cases h with
    | stepProperty _ _ hop hmu hpsi hnext =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
      subst hpsi; subst hmu
      simp only [vertexProp_encodeTM5_step, tm5StepOp_doWrite M hq,
        Option.some.injEq, UGMVal.op.injEq, UGMOp.opProperty.injEq] at hop
      subst hop
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5NextStep, TM5StepNode.doWrite.injEq,
        reduceCtorEq, false_and, exists_false, or_false] at hnext
      rcases hnext with ⟨q', γ', ⟨rfl, rfl⟩, rfl⟩
      rw [encodeTM5_setSymbol, encodeTM5_advancePsi]
    | stepOut _ _ hop _ hpsi | stepIn _ _ hop _ hpsi | stepWriteSack _ _ hop _ hpsi
    | stepBranchSymbol _ _ hop _ hpsi | stepBranchSack _ _ hop _ hpsi
    | stepIncLoops _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      simp [hq] at hop
  · rintro rfl
    rw [← encodeTM5_advancePsi M tid pid loops (.doWrite q γ) (.doMove q γ),
      ← encodeTM5_setSymbol M tid pid loops (some (.doWrite q γ)) c (M.delta q hq γ).2.1]
    refine UGMStep.stepProperty
      (by simp)
      (by simp)
      (by simp [hq])
      (by simp [encodeTM5InGraph])
      (by simp [encodeTM5InGraph])
      (by simp [encodeTM5InGraph, tm5NextStep])

private theorem ugmStep_encodeTM5_doMove_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) {q : Q} (hq : q ∉ M.halt) (γ : Γ)
    (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some (.doMove q γ)) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid loops (some (.doSack q γ))
        { c with head := moveHead c.head (M.delta q hq γ).2.2 } := by
  cases hdir : (M.delta q hq γ).2.2 with
  | left =>
    constructor
    · intro h
      cases h with
      | stepIn _ht _hs hop hmu hpsi _he hsrc hdst hnext =>
        simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
        subst hpsi; subst hmu
        rename_i v' _e _s'
        simp only [encodeTM5InGraph, ugmEdgeSrc, ugmEdgeDst, id_eq, UGMVertex.data.injEq]
          at hsrc hdst
        have hv' : v' = moveHead c.head .left := by
          rw [moveHead_left]; omega
        rw [hv']
        simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5NextStep, TM5StepNode.doMove.injEq,
          reduceCtorEq, false_and, exists_false, or_false, false_or] at hnext
        rcases hnext with ⟨q', γ', ⟨rfl, rfl⟩, rfl⟩
        rw [encodeTM5_moveMu, encodeTM5_advancePsi]
      | stepOut _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi | stepWriteSack _ _ hop _ hpsi
      | stepBranchSymbol _ _ hop _ hpsi | stepBranchSack _ _ hop _ hpsi
      | stepIncLoops _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
        simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
        subst hpsi
        simp [hq, hdir] at hop
    · rintro rfl
      rw [← encodeTM5_advancePsi M tid pid loops (.doMove q γ) (.doSack q γ),
        ← encodeTM5_moveMu M tid pid loops (some (.doMove q γ)) c (moveHead c.head .left)]
      refine UGMStep.stepIn (e := c.head - 1)
        (by simp)
        (by simp)
        (by simp [hq, hdir])
        (by simp [encodeTM5InGraph])
        (by simp [encodeTM5InGraph])
        (by simp [encodeTM5InGraph])
        (by simp [encodeTM5InGraph, ugmEdgeSrc, moveHead_left])
        (by simp [encodeTM5InGraph, ugmEdgeDst])
        (by simp [encodeTM5InGraph, tm5NextStep])
  | right =>
    constructor
    · intro h
      cases h with
      | stepOut _ht _hs hop hmu hpsi _he hsrc hdst hnext =>
        simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
        subst hpsi; subst hmu
        rename_i v' _e _s'
        simp only [encodeTM5InGraph, ugmEdgeSrc, ugmEdgeDst, id_eq, UGMVertex.data.injEq]
          at hsrc hdst
        have hv' : v' = moveHead c.head .right := by
          rw [moveHead_right]; omega
        rw [hv']
        simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5NextStep, TM5StepNode.doMove.injEq,
          reduceCtorEq, false_and, exists_false, or_false, false_or] at hnext
        rcases hnext with ⟨q', γ', ⟨rfl, rfl⟩, rfl⟩
        rw [encodeTM5_moveMu, encodeTM5_advancePsi]
      | stepIn _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi | stepWriteSack _ _ hop _ hpsi
      | stepBranchSymbol _ _ hop _ hpsi | stepBranchSack _ _ hop _ hpsi
      | stepIncLoops _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
        simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
        subst hpsi
        simp [hq, hdir] at hop
    · rintro rfl
      rw [← encodeTM5_advancePsi M tid pid loops (.doMove q γ) (.doSack q γ),
        ← encodeTM5_moveMu M tid pid loops (some (.doMove q γ)) c (moveHead c.head .right)]
      refine UGMStep.stepOut (e := c.head)
        (by simp)
        (by simp)
        (by simp [hq, hdir])
        (by simp [encodeTM5InGraph])
        (by simp [encodeTM5InGraph])
        (by simp [encodeTM5InGraph])
        (by simp [encodeTM5InGraph, ugmEdgeSrc])
        (by simp [encodeTM5InGraph, ugmEdgeDst, moveHead_right])
        (by simp [encodeTM5InGraph, tm5NextStep])

private theorem ugmStep_encodeTM5_doSack_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) {q : Q} (hq : q ∉ M.halt) (γ : Γ)
    (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some (.doSack q γ)) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid loops (some .doLoop)
        { c with state := (M.delta q hq γ).1 } := by
  constructor
  · intro h
    cases h with
    | stepWriteSack _ _ hop hmu hpsi hnext =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
      subst hpsi; subst hmu
      simp only [vertexProp_encodeTM5_step, tm5StepOp_doSack M hq,
        Option.some.injEq, UGMVal.op.injEq, UGMOp.opWriteSack.injEq] at hop
      subst hop
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5NextStep, TM5StepNode.doSack.injEq,
        reduceCtorEq, false_and, exists_false, or_false, false_or] at hnext
      rcases hnext with ⟨q', γ', ⟨rfl, rfl⟩, rfl⟩
      rw [encodeTM5_setSack, encodeTM5_advancePsi]
    | stepOut _ _ hop _ hpsi | stepIn _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi
    | stepBranchSymbol _ _ hop _ hpsi | stepBranchSack _ _ hop _ hpsi
    | stepIncLoops _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      simp [hq] at hop
  · rintro rfl
    rw [← encodeTM5_advancePsi M tid pid loops (.doSack q γ) .doLoop,
      ← encodeTM5_setSack M tid pid loops (some (.doSack q γ)) c (M.delta q hq γ).1]
    refine UGMStep.stepWriteSack (v := c.head)
      (by simp)
      (by simp)
      (by simp [hq])
      (by simp [encodeTM5InGraph])
      (by simp [encodeTM5InGraph])
      (by simp [encodeTM5InGraph, tm5NextStep])

private theorem ugmStep_encodeTM5_doLoop_iff {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ)
    (G' : UGMGraph ℤ ℤ (TM5StepNode Q Γ) Q Γ) :
    UGMStep (encodeTM5InGraph M tid pid loops (some .doLoop) c) tid G' ↔
      G' = encodeTM5InGraph M tid pid (loops + 1) (some .readSack) c := by
  constructor
  · intro h
    cases h with
    | stepIncLoops _ _ _ hmu hpsi hloops hnext =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi hmu
      subst hpsi; subst hmu
      simp only [vertexProp_encodeTM5_traverser, ↓reduceIte, Option.some.injEq,
        UGMVal.natVal.injEq] at hloops
      subst hloops
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, tm5NextStep, reduceCtorEq, false_and,
        exists_false, false_or, true_and] at hnext
      subst hnext
      rw [encodeTM5_setLoops, encodeTM5_advancePsi]
    | stepOut _ _ hop _ hpsi | stepIn _ _ hop _ hpsi | stepProperty _ _ hop _ hpsi
    | stepWriteSack _ _ hop _ hpsi | stepBranchSymbol _ _ hop _ hpsi
    | stepBranchSack _ _ hop _ hpsi | stepHalt _ _ hop _ hpsi =>
      simp only [encodeTM5InGraph, Set.mem_ofPred_eq, Option.some.injEq, true_and] at hpsi
      subst hpsi
      simp at hop
  · rintro rfl
    rw [← encodeTM5_advancePsi M tid pid (loops + 1) .doLoop .readSack,
      ← encodeTM5_setLoops M tid pid loops (some .doLoop) c (loops + 1)]
    refine UGMStep.stepIncLoops (v := c.head)
      (by simp)
      (by simp)
      (by simp)
      (by simp [encodeTM5InGraph])
      (by simp [encodeTM5InGraph])
      (by simp)
      (by simp [encodeTM5InGraph, tm5NextStep])

/-- Halting predicate for `encodeTM5InGraph`: `UGMHalted` holds iff `pc = none`. -/
theorem ugmHalted_encodeTM5_iff {Q Γ : Type*} (M : TuringMachine5 Q Γ)
    [DecidablePred (· ∈ M.halt)] (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ))
    (c : TM5Cfg Q Γ) :
    UGMHalted (encodeTM5InGraph M tid pid loops pc c) tid ↔ pc = none := by
  change (∀ s, UGMEdge.psiEdge tid s ∉ (encodeTM5InGraph M tid pid loops pc c).edges) ↔
    pc = none
  simp only [encodeTM5InGraph, Set.mem_ofPred_eq, true_and]
  cases pc with
  | none => simp
  | some s =>
    constructor
    · intro h; exact absurd rfl (h s)
    · intro h; cases h

/-- Single macro-step lockstep simulation of `TuringMachine5` by `UGMStep`:
* When `c.state ∉ M.halt` and `M.step c = some c'`, exactly `6` UGM steps deterministically
  advance `encodeTM5InGraph M tid pid loops (some .readSack) c` to
  `encodeTM5InGraph M tid pid (loops + 1) (some .readSack) c'`.
* When `c.state ∈ M.halt`, exactly `2` UGM steps deterministically halt the traverser at
  `encodeTM5InGraph M tid pid loops none c`. -/
theorem ugm_macroStep_simulates_tm5 {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (c : TM5Cfg Q Γ) :
    match M.step c with
    | none =>
      ∀ G', Relation.RelatesInSteps (fun G₁ G₂ ↦ UGMStep G₁ tid G₂)
        (encodeTM5InGraph M tid pid loops (some .readSack) c) G' 2 ↔
        G' = encodeTM5InGraph M tid pid loops none c
    | some c' =>
      ∀ G', Relation.RelatesInSteps (fun G₁ G₂ ↦ UGMStep G₁ tid G₂)
        (encodeTM5InGraph M tid pid loops (some .readSack) c) G' 6 ↔
        G' = encodeTM5InGraph M tid pid (loops + 1) (some .readSack) c' := by
  by_cases hq : c.state ∈ M.halt
  · rw [M.step_of_mem_halt hq]
    intro G'
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_readSack_iff, hq, ↓reduceIte, exists_eq_left]
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_haltNode_iff, exists_eq_left]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact Relation.RelatesInSteps.refl _
  · rw [M.step_of_not_mem_halt hq]
    intro G'
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_readSack_iff, hq, ↓reduceIte, exists_eq_left]
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_readSym_iff M tid pid loops c hq, exists_eq_left]
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_doWrite_iff M tid pid loops c hq, exists_eq_left]
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_doMove_iff M tid pid loops _ hq, exists_eq_left]
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_doSack_iff M tid pid loops _ hq, exists_eq_left]
    rw [relatesInSteps_succ_head_iff']
    simp only [ugmStep_encodeTM5_doLoop_iff, exists_eq_left]
    constructor
    · intro h
      cases h
      rfl
    · rintro rfl
      exact Relation.RelatesInSteps.refl _

/-- Exact tape-result extraction (`main.tex:628-634`) on `encodeTM5InGraph`: over any finite set
of data cells `cells : Finset ℤ` (plus arbitrary step/traverser vertices), `ugmTapeResult` yields
`cells.val.map c.tape`. -/
theorem ugmTapeResult_encodeTM5 {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid loops : ℕ) (pc : Option (TM5StepNode Q Γ)) (c : TM5Cfg Q Γ)
    (cells : Finset ℤ) (extra : Finset (UGMVertex ℤ (TM5StepNode Q Γ)))
    (hextra : ∀ v ∈ extra, ∀ i : ℤ, v ≠ .data i) :
    ugmTapeResult (encodeTM5InGraph M tid pid loops pc c)
      (cells.image UGMVertex.data ∪ extra) = cells.val.map c.tape := by
  have hdisj : Disjoint (cells.image UGMVertex.data) extra := by
    rw [Finset.disjoint_left]
    intro v hv hve
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    exact hextra _ hve i rfl
  let f : UGMVertex ℤ (TM5StepNode Q Γ) → Multiset Γ := fun v ↦
    match (encodeTM5InGraph M tid pid loops pc c).vertexProp v .label with
    | some (.nodeLabel .traverser) => 0
    | some (.nodeLabel .step) => 0
    | _ =>
      match (encodeTM5InGraph M tid pid loops pc c).vertexProp v .symbol with
      | some (.sym γ) => {γ}
      | _ => 0
  change (cells.image UGMVertex.data ∪ extra).val.bind f = cells.val.map c.tape
  rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.add_bind]
  have h1 : (cells.image UGMVertex.data).val.bind f = cells.val.map c.tape := by
    rw [Finset.image_val_of_injOn (fun a _ b _ h ↦ UGMVertex.data.inj h), Multiset.bind_map]
    simp [f]
  have h2 : extra.val.bind f = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro γ hγ
    rw [Multiset.mem_bind] at hγ
    rcases hγ with ⟨v, hv, hγ⟩
    cases v with
    | data i => exact absurd rfl (hextra _ hv i)
    | step s => simp [f] at hγ
    | traverser tid' =>
      by_cases ht : tid' = tid <;> simp [f, ht] at hγ
    | pathNode tid' idx => simp [f] at hγ
  rw [h1, h2, add_zero]

/-- **Universality of the Universal Gremlin Machine (`main.tex:593-637`)**:
For any 5-tuple Turing machine `M`, initial configuration `c₀`, target configuration `c_f`, and
step count `n`, the `G`-encoded Gremlin machine `encodeTM5InGraph M tid pid 0 (some .readSack) c₀`
reaches the halted state `encodeTM5InGraph M tid pid n none c_f` in exactly `6 * n + 2` UGM steps
if and only if `M` halts at `c_f` in `n` steps. -/
theorem ugm_is_universal {Q Γ : Type*} [DecidableEq Q] [DecidableEq Γ]
    (M : TuringMachine5 Q Γ) [DecidablePred (· ∈ M.halt)]
    (tid pid : ℕ) (c₀ c_f : TM5Cfg Q Γ) (n : ℕ) :
    (Relation.RelatesInSteps (fun G₁ G₂ ↦ UGMStep G₁ tid G₂)
      (encodeTM5InGraph M tid pid 0 (some .readSack) c₀)
      (encodeTM5InGraph M tid pid n none c_f) (6 * n + 2) ∧
      UGMHalted (encodeTM5InGraph M tid pid n none c_f) tid) ↔
    (Relation.RelatesInSteps (fun a b ↦ b ∈ M.step a) c₀ c_f n ∧ M.step c_f = none) := by
  suffices hgen : ∀ (k loops : ℕ) (c : TM5Cfg Q Γ),
      Relation.RelatesInSteps (fun G₁ G₂ ↦ UGMStep G₁ tid G₂)
        (encodeTM5InGraph M tid pid loops (some .readSack) c)
        (encodeTM5InGraph M tid pid (loops + k) none c_f) (6 * k + 2) ↔
      (Relation.RelatesInSteps (fun a b ↦ b ∈ M.step a) c c_f k ∧ M.step c_f = none) by
    simpa [ugmHalted_encodeTM5_iff] using hgen n 0 c₀
  intro k
  induction k with
  | zero =>
    intro loops c
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    constructor
    · intro hrel
      have hmacro := ugm_macroStep_simulates_tm5 M tid pid loops c
      cases hst : M.step c with
      | none =>
        rw [hst] at hmacro
        have heq := (hmacro _).mp hrel
        have hcf : c = c_f := by
          have hhead : (encodeTM5InGraph M tid pid loops none c_f).edges =
              (encodeTM5InGraph M tid pid loops none c).edges := congrArg PropertyGraph.edges heq
          have hprop : (encodeTM5InGraph M tid pid loops none c_f).prop =
              (encodeTM5InGraph M tid pid loops none c).prop := congrArg PropertyGraph.prop heq
          refine TM5Cfg.ext ?_ ?_ (funext fun i ↦ ?_)
          · have hs := congrFun (congrFun hprop (.inl (.traverser tid))) .sack
            simpa [encodeTM5InGraph] using hs.symm
          · have hm : UGMEdge.muEdge tid c.head ∈
                (encodeTM5InGraph M tid pid loops none c_f).edges := by
              rw [hhead]; simp [encodeTM5InGraph]
            simpa [encodeTM5InGraph] using hm.symm
          · have ht := congrFun (congrFun hprop (.inl (.data i))) .symbol
            simpa [encodeTM5InGraph] using ht.symm
        subst hcf
        exact ⟨Relation.RelatesInSteps.refl c, hst⟩
      | some c' =>
        exfalso
        have hq : c.state ∉ M.halt := M.not_mem_halt_of_step_eq_some hst
        rw [relatesInSteps_succ_head_iff'] at hrel
        simp only [ugmStep_encodeTM5_readSack_iff, hq, ↓reduceIte, exists_eq_left] at hrel
        rw [relatesInSteps_succ_head_iff'] at hrel
        simp only [ugmStep_encodeTM5_readSym_iff M tid pid loops c hq, exists_eq_left] at hrel
        have heq := relatesInSteps_zero_iff.mp hrel
        have hedges := congrArg PropertyGraph.edges heq
        have hmem : UGMEdge.psiEdge tid (.doWrite c.state (c.tape c.head)) ∈
            (encodeTM5InGraph M tid pid loops none c_f).edges := by
          rw [← hedges]; simp [encodeTM5InGraph]
        simp [encodeTM5InGraph] at hmem
    · rintro ⟨hrel, hstop⟩
      cases hrel
      have hmacro := ugm_macroStep_simulates_tm5 M tid pid loops c_f
      rw [hstop] at hmacro
      exact (hmacro _).mpr rfl
  | succ k ih =>
    intro loops c
    have hsplit : 6 * (k + 1) + 2 = 6 + (6 * k + 2) := by omega
    rw [hsplit]
    constructor
    · intro hrel
      cases hst : M.step c with
      | none =>
        exfalso
        have hq : c.state ∈ M.halt := M.mem_halt_of_step_eq_none hst
        rw [show 6 + (6 * k + 2) = (6 * k + 6) + 2 from by omega] at hrel
        rw [show (6 * k + 6) + 2 = ((6 * k + 6) + 1) + 1 from rfl,
          relatesInSteps_succ_head_iff'] at hrel
        simp only [ugmStep_encodeTM5_readSack_iff, hq, ↓reduceIte, exists_eq_left] at hrel
        rw [relatesInSteps_succ_head_iff'] at hrel
        simp only [ugmStep_encodeTM5_haltNode_iff, exists_eq_left] at hrel
        rw [show 6 * k + 6 = (6 * k + 5) + 1 from by omega,
          relatesInSteps_succ_head_iff'] at hrel
        rcases hrel with ⟨G₁, hstep, _⟩
        exact not_ugmStep_of_halted ((ugmHalted_encodeTM5_iff M tid pid loops none c).mpr rfl) hstep
      | some c' =>
        have hq : c.state ∉ M.halt := M.not_mem_halt_of_step_eq_some hst
        have hstep6 : Relation.RelatesInSteps (fun G₁ G₂ ↦ UGMStep G₁ tid G₂)
            (encodeTM5InGraph M tid pid (loops + 1) (some .readSack) c')
            (encodeTM5InGraph M tid pid (loops + (k + 1)) none c_f) (6 * k + 2) := by
          rw [show 6 + (6 * k + 2) = (((((6 * k + 2) + 1) + 1) + 1) + 1) + 1 + 1 from by omega]
            at hrel
          rw [relatesInSteps_succ_head_iff'] at hrel
          simp only [ugmStep_encodeTM5_readSack_iff, hq, ↓reduceIte, exists_eq_left] at hrel
          rw [relatesInSteps_succ_head_iff'] at hrel
          simp only [ugmStep_encodeTM5_readSym_iff M tid pid loops c hq, exists_eq_left] at hrel
          rw [relatesInSteps_succ_head_iff'] at hrel
          simp only [ugmStep_encodeTM5_doWrite_iff M tid pid loops c hq, exists_eq_left] at hrel
          rw [relatesInSteps_succ_head_iff'] at hrel
          simp only [ugmStep_encodeTM5_doMove_iff M tid pid loops _ hq, exists_eq_left] at hrel
          rw [relatesInSteps_succ_head_iff'] at hrel
          simp only [ugmStep_encodeTM5_doSack_iff M tid pid loops _ hq, exists_eq_left] at hrel
          rw [relatesInSteps_succ_head_iff'] at hrel
          simp only [ugmStep_encodeTM5_doLoop_iff, exists_eq_left] at hrel
          have hc' : c' = ⟨(M.delta c.state hq (c.tape c.head)).1,
              moveHead c.head (M.delta c.state hq (c.tape c.head)).2.2,
              Function.update c.tape c.head (M.delta c.state hq (c.tape c.head)).2.1⟩ :=
            Option.some.inj (hst.symm.trans (M.step_of_not_mem_halt hq))
          rw [hc']
          exact hrel
        rw [show loops + (k + 1) = (loops + 1) + k from by omega] at hstep6
        obtain ⟨hrest, hstop⟩ := (ih (loops + 1) c').mp hstep6
        exact ⟨Relation.RelatesInSteps.head _ _ _ _ (Option.mem_def.mpr hst) hrest, hstop⟩
    · rintro ⟨hrel, hstop⟩
      rw [relatesInSteps_succ_head_iff'] at hrel
      rcases hrel with ⟨c', hstep, hrest⟩
      have hst : M.step c = some c' := Option.mem_def.mp hstep
      have hmacro := ugm_macroStep_simulates_tm5 M tid pid loops c
      rw [hst] at hmacro
      have h6 := (hmacro _).mpr rfl
      have htail := (ih (loops + 1) c').mpr ⟨hrest, hstop⟩
      rw [show (loops + 1) + k = loops + (k + 1) from by omega] at htail
      exact relatesInSteps_add h6 htail

/-- Concrete non-degenerate witness for `ugm_is_universal`: the Universal Gremlin Machine
simulates Rodriguez's 3-state Busy Beaver (`main.tex:571-591`) in `6 * 13 + 2 = 80` UGM steps,
halting (`UGMHalted`) with `ugmTapeResult` over `[-2, 3]` (plus step/traverser vertices) equal to
`Multiset.replicate 6 true`. -/
theorem ugm_simulates_busyBeaver3 :
    let G₀ := encodeTM5InGraph busyBeaver3TM 0 123 0 (some .readSack) bb3InitCfg
    let G_f := encodeTM5InGraph busyBeaver3TM 0 123 13 none bb3FinalCfg
    Relation.RelatesInSteps (fun G₁ G₂ ↦ UGMStep G₁ 0 G₂) G₀ G_f 80 ∧
      UGMHalted G_f 0 ∧
      ugmTapeResult G_f
        (({-2, -1, 0, 1, 2, 3} : Finset ℤ).image UGMVertex.data ∪
          {.traverser 0, .step .readSack}) = Multiset.replicate 6 true := by
  have hbb := busyBeaver3_gremlin_halts_in_13
  obtain ⟨g_f, hrelG, hstopG, hsimG, _, _⟩ := hbb
  have htm : Relation.RelatesInSteps (fun a b ↦ b ∈ busyBeaver3TM.step a)
      bb3InitCfg bb3FinalCfg 13 ∧ busyBeaver3TM.step bb3FinalCfg = none :=
    (gremlin_turing_complete busyBeaver3TM bb3InitCfg bb3FinalCfg 13).mp
      ⟨g_f, hrelG, hstopG, hsimG⟩
  obtain ⟨hrel, hhalt⟩ := (ugm_is_universal busyBeaver3TM 0 123 bb3InitCfg bb3FinalCfg 13).mpr htm
  refine ⟨hrel, hhalt, ?_⟩
  rw [ugmTapeResult_encodeTM5]
  · decide
  · intro v hv i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp

end UniversalGremlinMachine

end Papers.arxiv_1508_03843

end
