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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.PNat.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card

/-!
# Core Gremlin Graph Traversal Machine Definitions

This module formalizes Section 2 of Marko A. Rodriguez, *The Gremlin Graph Traversal Machine and
Language* (`arXiv:1508.03843v1`):

* Section 2.1 (`main.tex:51-54`): Multi-relational, attributed digraphs `PropertyGraph` with
  disjoint object domain `GraphObj` separating vertices, edges, and property values.
* Section 2.2 (`main.tex:55-74`): Linear and nested traversal motifs, the five step families
  (`map`, `flatMap`, `filter`, `sideEffect`, `branch`), and their subsumption by stateful
  `flatMap`.
* Section 2.3 (`main.tex:75-94`): The 6-tuple `Traverser` `(μ, ψ, Δ, β, ς, ι)`, halting
  semantics, and weighted result multiset union (`main.tex:49`).
-/

public section

namespace Papers.arxiv_1508_03843

/-! ## Section 2.1: Multi-Relational, Attributed Digraph (`PropertyGraph`) -/

/-- Elements of the universal graph object domain `U`, partitioning vertices `V`, edges `E`, and
property values `P` disjointly so that property values lie in `U \ (V ∪ E)`. -/
inductive GraphObj (V E P : Type*)
  /-- A vertex in `V`. -/
  | vertex : V → GraphObj V E P
  /-- An edge in `E`. -/
  | edge : E → GraphObj V E P
  /-- A property value in `P ⊆ U \ (V ∪ E)`. -/
  | propVal : P → GraphObj V E P
deriving DecidableEq

/-- A multi-relational, attributed digraph (MADG) `G = (V, E, λ)` (`main.tex:53`), where `vertices`
is the vertex set, `edges` is the set of directed binary edges (allowing parallel edges with
distinct identities and properties), `src` and `dst` give edge endpoints inside `vertices`, and
`prop` is the partial property function `λ : (V ∪ E) × K ⇀ P`. -/
@[ext]
structure PropertyGraph (V E K P : Type*) where
  /-- The set of vertices `V`. -/
  vertices : Set V
  /-- The set of directed edges `E`. -/
  edges : Set E
  /-- The source (outgoing) vertex of an edge. -/
  src : E → V
  /-- The destination (incoming) vertex of an edge. -/
  dst : E → V
  /-- Every active edge has its source in `vertices`. -/
  src_mem : ∀ ⦃e : E⦄, e ∈ edges → src e ∈ vertices
  /-- Every active edge has its destination in `vertices`. -/
  dst_mem : ∀ ⦃e : E⦄, e ∈ edges → dst e ∈ vertices
  /-- Partial property map `λ : (V ⊕ E) → K → Option P`. -/
  prop : V ⊕ E → K → Option P

namespace PropertyGraph

variable {V E K P : Type*}

/-- Read property `k` on vertex `v`. -/
@[expose] def vertexProp (G : PropertyGraph V E K P) (v : V) (k : K) : Option P :=
  G.prop (.inl v) k

/-- Read property `k` on edge `e`. -/
@[expose] def edgeProp (G : PropertyGraph V E K P) (e : E) (k : K) : Option P :=
  G.prop (.inr e) k

/-- Predicate asserting that `e` is an active outgoing edge from `v`. -/
@[expose] def IsOutEdge (G : PropertyGraph V E K P) (v : V) (e : E) : Prop :=
  e ∈ G.edges ∧ G.src e = v

/-- Predicate asserting that `e` is an active incoming edge into `v`. -/
@[expose] def IsInEdge (G : PropertyGraph V E K P) (v : V) (e : E) : Prop :=
  e ∈ G.edges ∧ G.dst e = v

/-- Directed adjacency relation: there exists an active edge from `u` to `v`. -/
@[expose] def OutAdj (G : PropertyGraph V E K P) (u v : V) : Prop :=
  ∃ e ∈ G.edges, G.src e = u ∧ G.dst e = v

/-- The multiset of directed endpoint pairs `(src e, dst e)` for a finite edge carrier. -/
@[expose] def edgeMultiset (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] : Multiset (V × V) :=
  (Finset.univ.filter (· ∈ G.edges)).val.map fun e ↦ (G.src e, G.dst e)

/-- Mutate property `k` of vertex `v` to `p` (`property` step, `main.tex:328,559`). -/
@[expose] def setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) : PropertyGraph V E K P where
  vertices := G.vertices
  edges := G.edges
  src := G.src
  dst := G.dst
  src_mem := G.src_mem
  dst_mem := G.dst_mem
  prop x k' :=
    match x with
    | .inl v' => if v' = v ∧ k' = k then some p else G.prop (.inl v') k'
    | .inr e => G.prop (.inr e) k'

/-- Mutate property `k` of edge `e` to `p`. -/
@[expose] def setEdgeProp [DecidableEq E] [DecidableEq K]
    (G : PropertyGraph V E K P) (e : E) (k : K) (p : P) : PropertyGraph V E K P where
  vertices := G.vertices
  edges := G.edges
  src := G.src
  dst := G.dst
  src_mem := G.src_mem
  dst_mem := G.dst_mem
  prop x k' :=
    match x with
    | .inl v => G.prop (.inl v) k'
    | .inr e' => if e' = e ∧ k' = k then some p else G.prop (.inr e') k'

/-- Insert a vertex `v` into `G` (`addV` step, `main.tex:327`). -/
@[expose] def addVertex (G : PropertyGraph V E K P) (v : V) : PropertyGraph V E K P where
  vertices := insert v G.vertices
  edges := G.edges
  src := G.src
  dst := G.dst
  src_mem _ he := Or.inr (G.src_mem he)
  dst_mem _ he := Or.inr (G.dst_mem he)
  prop := G.prop

/-- Insert a directed edge `e` from `u` to `v` (ensuring endpoints belong to `vertices`;
`addOutE`/`addInE` steps, `main.tex:325-326`). -/
@[expose] def addEdge [DecidableEq E]
    (G : PropertyGraph V E K P) (e : E) (u v : V) : PropertyGraph V E K P where
  vertices := insert u (insert v G.vertices)
  edges := insert e G.edges
  src e' := if e' = e then u else G.src e'
  dst e' := if e' = e then v else G.dst e'
  src_mem e' he' := by
    by_cases h : e' = e
    · simp [h]
    · rcases he' with rfl | he'
      · exact absurd rfl h
      · simp [h, G.src_mem he']
  dst_mem e' he' := by
    by_cases h : e' = e
    · simp [h]
    · rcases he' with rfl | he'
      · exact absurd rfl h
      · simp [h, G.dst_mem he']
  prop := G.prop

/-- Remove edge `e` from `G` (`drop` on edges, `main.tex:329`). -/
@[expose] def dropEdge (G : PropertyGraph V E K P) (e : E) : PropertyGraph V E K P where
  vertices := G.vertices
  edges := G.edges \ {e}
  src := G.src
  dst := G.dst
  src_mem _ he := G.src_mem he.1
  dst_mem _ he := G.dst_mem he.1
  prop := G.prop

/-- Remove vertex `v` and all edges incident to `v` (`drop` on vertices, `main.tex:329`). -/
@[expose] def dropVertex (G : PropertyGraph V E K P) (v : V) : PropertyGraph V E K P where
  vertices := G.vertices \ {v}
  edges := {e ∈ G.edges | G.src e ≠ v ∧ G.dst e ≠ v}
  src := G.src
  dst := G.dst
  src_mem _ he := ⟨G.src_mem he.1, he.2.1⟩
  dst_mem _ he := ⟨G.dst_mem he.1, he.2.2⟩
  prop := G.prop

@[simp]
theorem vertexProp_setVertexProp_self [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) :
    (G.setVertexProp v k p).vertexProp v k = some p := by
  change (if v = v ∧ k = k then some p else G.vertexProp v k) = some p
  simp

theorem vertexProp_setVertexProp_of_ne [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) {v w : V} {k k' : K} (p : P) (h : w ≠ v ∨ k' ≠ k) :
    (G.setVertexProp v k p).vertexProp w k' = G.vertexProp w k' := by
  simp only [setVertexProp, vertexProp]
  have hne : ¬ (w = v ∧ k' = k) := by
    rintro ⟨rfl, rfl⟩
    exact h.elim (fun hw ↦ hw rfl) (fun hk ↦ hk rfl)
  simp [hne]

@[simp]
theorem edgeProp_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k k' : K) (p : P) (e : E) :
    (G.setVertexProp v k p).edgeProp e k' = G.edgeProp e k' := rfl

@[simp]
theorem edgeProp_setEdgeProp_self [DecidableEq E] [DecidableEq K]
    (G : PropertyGraph V E K P) (e : E) (k : K) (p : P) :
    (G.setEdgeProp e k p).edgeProp e k = some p := by
  change (if e = e ∧ k = k then some p else G.edgeProp e k) = some p
  simp

@[simp]
theorem vertexProp_setEdgeProp [DecidableEq E] [DecidableEq K]
    (G : PropertyGraph V E K P) (e : E) (k k' : K) (p : P) (v : V) :
    (G.setEdgeProp e k p).vertexProp v k' = G.vertexProp v k' := rfl

@[simp]
theorem edges_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) :
    (G.setVertexProp v k p).edges = G.edges := rfl

@[simp]
theorem vertices_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) :
    (G.setVertexProp v k p).vertices = G.vertices := rfl

@[simp]
theorem src_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) :
    (G.setVertexProp v k p).src = G.src := rfl

@[simp]
theorem dst_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) :
    (G.setVertexProp v k p).dst = G.dst := rfl

theorem mem_outAdj_iff (G : PropertyGraph V E K P) (u v : V) :
    G.OutAdj u v ↔ ∃ e ∈ G.edges, G.src e = u ∧ G.dst e = v := by
  cases G
  exact Iff.rfl

@[simp]
theorem vertexProp_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v w : V) (k k' : K) (p : P) :
    (G.setVertexProp v k p).vertexProp w k' =
      if w = v ∧ k' = k then some p else G.vertexProp w k' := rfl

@[simp]
theorem prop_inl_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v w : V) (k k' : K) (p : P) :
    (G.setVertexProp v k p).prop (.inl w) k' =
      if w = v ∧ k' = k then some p else G.prop (.inl w) k' := rfl

@[simp]
theorem prop_inr_setVertexProp [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k k' : K) (p : P) (e : E) :
    (G.setVertexProp v k p).prop (.inr e) k' = G.prop (.inr e) k' := rfl

@[simp]
theorem vertices_dropEdge (G : PropertyGraph V E K P) (e : E) :
    (G.dropEdge e).vertices = G.vertices := rfl

@[simp]
theorem src_dropEdge (G : PropertyGraph V E K P) (e : E) :
    (G.dropEdge e).src = G.src := rfl

@[simp]
theorem dst_dropEdge (G : PropertyGraph V E K P) (e : E) :
    (G.dropEdge e).dst = G.dst := rfl

@[simp]
theorem prop_dropEdge (G : PropertyGraph V E K P) (e : E) :
    (G.dropEdge e).prop = G.prop := rfl

@[simp]
theorem vertexProp_dropEdge (G : PropertyGraph V E K P) (e : E) (v : V) (k : K) :
    (G.dropEdge e).vertexProp v k = G.vertexProp v k := rfl

@[simp]
theorem edgeProp_dropEdge (G : PropertyGraph V E K P) (e e' : E) (k : K) :
    (G.dropEdge e).edgeProp e' k = G.edgeProp e' k := rfl

@[simp]
theorem mem_edges_dropEdge (G : PropertyGraph V E K P) (e e' : E) :
    e' ∈ (G.dropEdge e).edges ↔ e' ∈ G.edges ∧ e' ≠ e := by
  cases G
  simp [dropEdge]

@[simp]
theorem vertices_addEdge [DecidableEq E] (G : PropertyGraph V E K P) (e : E) (u v : V) :
    (G.addEdge e u v).vertices = insert u (insert v G.vertices) := rfl

@[simp]
theorem src_addEdge [DecidableEq E] (G : PropertyGraph V E K P) (e e' : E) (u v : V) :
    (G.addEdge e u v).src e' = if e' = e then u else G.src e' := rfl

@[simp]
theorem dst_addEdge [DecidableEq E] (G : PropertyGraph V E K P) (e e' : E) (u v : V) :
    (G.addEdge e u v).dst e' = if e' = e then v else G.dst e' := rfl

@[simp]
theorem prop_addEdge [DecidableEq E] (G : PropertyGraph V E K P) (e : E) (u v : V) :
    (G.addEdge e u v).prop = G.prop := rfl

@[simp]
theorem vertexProp_addEdge [DecidableEq E] (G : PropertyGraph V E K P)
    (e : E) (u v w : V) (k : K) :
    (G.addEdge e u v).vertexProp w k = G.vertexProp w k := rfl

@[simp]
theorem edgeProp_addEdge [DecidableEq E] (G : PropertyGraph V E K P)
    (e e' : E) (u v : V) (k : K) :
    (G.addEdge e u v).edgeProp e' k = G.edgeProp e' k := rfl

@[simp]
theorem mem_edges_addEdge [DecidableEq E] (G : PropertyGraph V E K P) (e e' : E) (u v : V) :
    e' ∈ (G.addEdge e u v).edges ↔ e' = e ∨ e' ∈ G.edges := by
  cases G
  simp [addEdge]

/-- Removing two edges commutes. -/
theorem dropEdge_comm (G : PropertyGraph V E K P) (e₁ e₂ : E) :
    (G.dropEdge e₁).dropEdge e₂ = (G.dropEdge e₂).dropEdge e₁ := by
  cases G
  ext x k
  · rfl
  · simp only [dropEdge, Set.mem_sdiff, Set.mem_singleton_iff]
    tauto
  · rfl
  · rfl
  · rfl

/-- Adding two distinct edges commutes. -/
theorem addEdge_comm [DecidableEq E] (G : PropertyGraph V E K P) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (u₁ v₁ u₂ v₂ : V) :
    (G.addEdge e₁ u₁ v₁).addEdge e₂ u₂ v₂ = (G.addEdge e₂ u₂ v₂).addEdge e₁ u₁ v₁ := by
  cases G
  ext x k
  · simp only [addEdge, Set.mem_insert_iff]
    tauto
  · simp only [addEdge, Set.mem_insert_iff]
    tauto
  · simp only [addEdge]
    by_cases h1 : x = e₁ <;> by_cases h2 : x = e₂
    · exact absurd (h1.symm.trans h2) hne
    · simp [h1, hne]
    · simp [h2, hne.symm]
    · simp [h1, h2]
  · simp only [addEdge]
    by_cases h1 : x = e₁ <;> by_cases h2 : x = e₂
    · exact absurd (h1.symm.trans h2) hne
    · simp [h1, hne]
    · simp [h2, hne.symm]
    · simp [h1, h2]
  · rfl

/-- Dropping edge `e₁` and adding a distinct edge `e₂` commute. -/
theorem dropEdge_addEdge_comm [DecidableEq E] (G : PropertyGraph V E K P) {e₁ e₂ : E}
    (hne : e₁ ≠ e₂) (u₂ v₂ : V) :
    (G.dropEdge e₁).addEdge e₂ u₂ v₂ = (G.addEdge e₂ u₂ v₂).dropEdge e₁ := by
  ext x k
  · rfl
  · simp only [dropEdge, addEdge, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hx, hne1⟩)
      · exact ⟨Or.inl rfl, hne.symm⟩
      · exact ⟨Or.inr hx, hne1⟩
    · rintro ⟨rfl | hx, hne1⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hne1⟩
  · rfl
  · rfl
  · rfl

/-- Setting a vertex property commutes with dropping an edge. -/
theorem setVertexProp_dropEdge [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) (e : E) :
    (G.setVertexProp v k p).dropEdge e = (G.dropEdge e).setVertexProp v k p := rfl

/-- Setting a vertex property commutes with adding an edge. -/
theorem setVertexProp_addEdge [DecidableEq V] [DecidableEq E] [DecidableEq K]
    (G : PropertyGraph V E K P) (v : V) (k : K) (p : P) (e : E) (u w : V) :
    (G.setVertexProp v k p).addEdge e u w = (G.addEdge e u w).setVertexProp v k p := rfl

/-- Setting two vertex properties at distinct `(vertex, key)` pairs commutes. -/
theorem setVertexProp_comm [DecidableEq V] [DecidableEq K]
    (G : PropertyGraph V E K P) {v₁ v₂ : V} {k₁ k₂ : K} (p₁ p₂ : P)
    (hne : v₁ ≠ v₂ ∨ k₁ ≠ k₂) :
    (G.setVertexProp v₁ k₁ p₁).setVertexProp v₂ k₂ p₂ =
      (G.setVertexProp v₂ k₂ p₂).setVertexProp v₁ k₁ p₁ := by
  have h12 : ¬ (v₁ = v₂ ∧ k₁ = k₂) := by
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  have h21 : ¬ (v₂ = v₁ ∧ k₂ = k₁) := by
    rintro ⟨rfl, rfl⟩
    exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
  ext x k
  · rfl
  · rfl
  · rfl
  · rfl
  · cases x with
    | inr e => rfl
    | inl v =>
      simp only [setVertexProp]
      by_cases h1 : v = v₁ ∧ k = k₁ <;> by_cases h2 : v = v₂ ∧ k = k₂
      · exact absurd (h1.1.symm.trans h2.1) (fun hv ↦ h12 ⟨hv, h1.2.symm.trans h2.2⟩)
      · rcases h1 with ⟨rfl, rfl⟩
        simp [h12]
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h21]
      · simp [h1, h2]

end PropertyGraph

/-! ## Section 2.3: The 6-Tuple Traverser and Halting Result Semantics -/

/-- A Gremlin traverser 6-tuple `t = (μ, ψ, Δ, β, ς, ι)` (`main.tex:77-93`), pairing its graph
location `loc`, optional traversal program counter `pc` (`none` when halted), labeled path history
`path`, positive bulk multiplicity `bulk`, local sack value `sack`, and loop counter `loops`. -/
@[ext]
structure Traverser (U Ψ L S : Type*) where
  /-- Current object location `μ(t) ∈ U`. -/
  loc : U
  /-- Current step location `ψ(t)` (`none` indicates a halted traverser). -/
  pc : Option Ψ
  /-- Labeled path history `Δ(t) ∈ (Finset L × U)*`. -/
  path : List (Finset L × U)
  /-- Positive bulk multiplicity `β(t) ∈ ℕ+`. -/
  bulk : ℕ+
  /-- Local variable (sack) `ς(t) ∈ S`. -/
  sack : S
  /-- Loop counter `ι(t) ∈ ℕ` (`0`-indexed per `main.tex:114,179`). -/
  loops : ℕ

namespace Traverser

variable {U Ψ L S : Type*}

/-- Construct an initial traverser of bulk `1` and loop counter `0` at location `u`. -/
@[expose] def init (u : U) (pc : Option Ψ) (sack : S) (labels : Finset L := ∅) :
    Traverser U Ψ L S where
  loc := u
  pc := pc
  path := [(labels, u)]
  bulk := 1
  sack := sack
  loops := 0

/-- Move a traverser to a new location `u`, appending `(labels, u)` to its path history. -/
@[expose] def moveTo (t : Traverser U Ψ L S) (u : U) (labels : Finset L := ∅)
    (nextPc : Option Ψ := t.pc) : Traverser U Ψ L S :=
  { t with loc := u, pc := nextPc, path := t.path ++ [(labels, u)] }

/-- Replace a traverser's sack value `ς(t)`. -/
@[expose] def withSack (t : Traverser U Ψ L S) (s : S) : Traverser U Ψ L S :=
  { t with sack := s }

/-- Increment the loop counter `ι(t) ↦ ι(t) + 1` (`main.tex:179`). -/
@[expose] def incLoops (t : Traverser U Ψ L S) : Traverser U Ψ L S :=
  { t with loops := t.loops + 1 }

/-- Reset the loop counter `ι(t) ↦ 0` (`main.tex:179`). -/
@[expose] def resetLoops (t : Traverser U Ψ L S) : Traverser U Ψ L S :=
  { t with loops := 0 }

/-- Halt a traverser by clearing its program counter `ψ(t) ↦ none` (`main.tex:49`). -/
@[expose] def halt (t : Traverser U Ψ L S) : Traverser U Ψ L S :=
  { t with pc := none }

/-- Look up the most recent object in `t.path` tagged with step label `lbl` (`Δ_lbl(t)`,
`main.tex:260,368`). -/
@[expose] def pathLookup [DecidableEq L] (t : Traverser U Ψ L S) (lbl : L) : Option U :=
  (t.path.reverse.find? fun entry ↦ lbl ∈ entry.1).map Prod.snd

/-- The sequence of unlabeled object locations along a traverser's path `Δ(t)`. -/
@[expose] def pathObjects (t : Traverser U Ψ L S) : List U :=
  t.path.map Prod.snd

@[simp]
theorem loc_init (u : U) (pc : Option Ψ) (sack : S) (labels : Finset L) :
    (init u pc sack labels).loc = u := rfl

@[simp]
theorem pc_init (u : U) (pc : Option Ψ) (sack : S) (labels : Finset L) :
    (init u pc sack labels).pc = pc := rfl

@[simp]
theorem sack_init (u : U) (pc : Option Ψ) (sack : S) (labels : Finset L) :
    (init u pc sack labels).sack = sack := rfl

@[simp]
theorem bulk_init (u : U) (pc : Option Ψ) (sack : S) (labels : Finset L) :
    (init u pc sack labels).bulk = 1 := rfl

@[simp]
theorem loops_init (u : U) (pc : Option Ψ) (sack : S) (labels : Finset L) :
    (init u pc sack labels).loops = 0 := rfl

@[simp]
theorem loc_moveTo (t : Traverser U Ψ L S) (u : U) (labels : Finset L) (nextPc : Option Ψ) :
    (t.moveTo u labels nextPc).loc = u := rfl

@[simp]
theorem pc_moveTo (t : Traverser U Ψ L S) (u : U) (labels : Finset L) (nextPc : Option Ψ) :
    (t.moveTo u labels nextPc).pc = nextPc := rfl

@[simp]
theorem sack_moveTo (t : Traverser U Ψ L S) (u : U) (labels : Finset L) (nextPc : Option Ψ) :
    (t.moveTo u labels nextPc).sack = t.sack := rfl

@[simp]
theorem loops_moveTo (t : Traverser U Ψ L S) (u : U) (labels : Finset L) (nextPc : Option Ψ) :
    (t.moveTo u labels nextPc).loops = t.loops := rfl

@[simp]
theorem loc_withSack (t : Traverser U Ψ L S) (s : S) :
    (t.withSack s).loc = t.loc := rfl

@[simp]
theorem pc_withSack (t : Traverser U Ψ L S) (s : S) :
    (t.withSack s).pc = t.pc := rfl

@[simp]
theorem sack_withSack (t : Traverser U Ψ L S) (s : S) :
    (t.withSack s).sack = s := rfl

@[simp]
theorem bulk_withSack (t : Traverser U Ψ L S) (s : S) :
    (t.withSack s).bulk = t.bulk := rfl

@[simp]
theorem loops_withSack (t : Traverser U Ψ L S) (s : S) :
    (t.withSack s).loops = t.loops := rfl

@[simp]
theorem loc_incLoops (t : Traverser U Ψ L S) :
    t.incLoops.loc = t.loc := rfl

@[simp]
theorem sack_incLoops (t : Traverser U Ψ L S) :
    t.incLoops.sack = t.sack := rfl

@[simp]
theorem loops_incLoops (t : Traverser U Ψ L S) :
    t.incLoops.loops = t.loops + 1 := rfl

@[simp]
theorem loops_resetLoops (t : Traverser U Ψ L S) :
    t.resetLoops.loops = 0 := rfl

@[simp]
theorem pc_halt (t : Traverser U Ψ L S) :
    t.halt.pc = none := rfl

@[simp]
theorem bulk_moveTo (t : Traverser U Ψ L S) (u : U) (labels : Finset L) (nextPc : Option Ψ) :
    (t.moveTo u labels nextPc).bulk = t.bulk := rfl

end Traverser

/-! ### Halting and Weighted Result Multiset (`main.tex:49`) -/

section Halting

variable {U Ψ L S : Type*}

/-- A Gremlin traverser collection has halted when every traverser has `pc = none`
(including when the collection is empty, `main.tex:49`). -/
@[expose] def IsHalted (T : List (Traverser U Ψ L S)) : Prop :=
  ∀ t ∈ T, t.pc = none

/-- Multi-set union `⨄_t μ(t)` of traverser locations weighted by bulk `β(t)` (`main.tex:49,62`). -/
@[expose] def resultMultiset (T : List (Traverser U Ψ L S)) : Multiset U :=
  (T.map fun t ↦ Multiset.replicate t.bulk.val t.loc).sum

/-- Total logical number of traversers `∑_t β(t)`. -/
@[expose] def totalBulk (T : List (Traverser U Ψ L S)) : ℕ :=
  (T.map fun t ↦ t.bulk.val).sum

/-- An empty traverser collection is halted (`main.tex:49`). -/
theorem isHalted_nil : IsHalted ([] : List (Traverser U Ψ L S)) := by
  intro t ht
  cases ht

/-- An empty traverser collection produces the empty result multiset (`main.tex:49`). -/
@[simp]
theorem resultMultiset_nil : resultMultiset ([] : List (Traverser U Ψ L S)) = 0 := rfl

/-- Result multiset of a single traverser `t` is `β(t)` copies of `μ(t)`. -/
theorem resultMultiset_singleton (t : Traverser U Ψ L S) :
    resultMultiset [t] = Multiset.replicate t.bulk.val t.loc := by
  cases t
  simp [resultMultiset]

/-- Result multiset of `t :: T`. -/
@[simp]
theorem resultMultiset_cons (t : Traverser U Ψ L S) (T : List (Traverser U Ψ L S)) :
    resultMultiset (t :: T) = Multiset.replicate t.bulk.val t.loc + resultMultiset T := by
  cases t
  simp [resultMultiset]

/-- Result multiset is additive under traverser-list concatenation. -/
@[simp]
theorem resultMultiset_append (T₁ T₂ : List (Traverser U Ψ L S)) :
    resultMultiset (T₁ ++ T₂) = resultMultiset T₁ + resultMultiset T₂ := by
  induction T₁ with
  | nil => simp
  | cons t ts ih => simp only [List.cons_append, resultMultiset_cons, ih, Multiset.add_assoc]

/-- Total bulk of the empty collection is `0`. -/
@[simp]
theorem totalBulk_nil : totalBulk ([] : List (Traverser U Ψ L S)) = 0 := rfl

/-- Total bulk of `t :: T`. -/
@[simp]
theorem totalBulk_cons (t : Traverser U Ψ L S) (T : List (Traverser U Ψ L S)) :
    totalBulk (t :: T) = t.bulk.val + totalBulk T := by
  cases t
  simp [totalBulk]

/-- Total bulk is additive under concatenation. -/
@[simp]
theorem totalBulk_append (T₁ T₂ : List (Traverser U Ψ L S)) :
    totalBulk (T₁ ++ T₂) = totalBulk T₁ + totalBulk T₂ := by
  simp [totalBulk]

/-- The cardinality of the result multiset equals the total logical bulk `∑_t β(t)`. -/
theorem card_resultMultiset (T : List (Traverser U Ψ L S)) :
    (resultMultiset T).card = totalBulk T := by
  induction T with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- Any nonempty traverser collection has strictly positive total bulk. -/
theorem totalBulk_pos_of_ne_nil {T : List (Traverser U Ψ L S)} (hT : T ≠ []) :
    0 < totalBulk T := by
  cases T with
  | nil => exact absurd rfl hT
  | cons t ts =>
    simp only [totalBulk_cons]
    exact Nat.add_pos_left t.bulk.pos _

end Halting

/-! ## Section 2.2: The Five Step Families and Subsumption by `flatMap` -/

section StepFamilies

variable {Γ τ τ' τ'' : Type*}

/-- Sequential (linear motif) composition `f ∘ g` of stateful traversal steps (`main.tex:59`). -/
@[expose] def stepComp (f : Γ × List τ → Γ × List τ') (g : Γ × List τ' → Γ × List τ'') :
    Γ × List τ → Γ × List τ'' :=
  fun s ↦ g (f s)

/-- `map : A* → B*` maps each traverser to one traverser without changing set size
(`main.tex:66`). -/
@[expose] def mapStep (f : τ → τ') (T : List τ) : List τ' :=
  T.map f

/-- `flatMap : A* → B*` maps each traverser to any finite list of output traversers
(`main.tex:67`). -/
@[expose] def flatMapStep (f : τ → List τ') (T : List τ) : List τ' :=
  T.flatMap f

/-- `filter : A* → A*` retains or removes traversers according to a predicate (`main.tex:68`). -/
@[expose] def filterStep (p : τ → Bool) (T : List τ) : List τ :=
  T.filter p

/-- `sideEffect : A* →_x A*` acts as the identity on traversers while mutating state `Γ`
(`main.tex:69`). -/
@[expose] def sideEffectStep (mutate : Γ → τ → Γ) (G : Γ) (T : List τ) : Γ × List τ :=
  (T.foldl mutate G, T)

/-- `branch : A* →^b B*` dispatches each traverser `t` to every nested traversal chosen by `b t`
(`main.tex:70,136`). -/
@[expose] def branchStep (b : τ → List (τ → List τ')) (T : List τ) : List τ' :=
  T.flatMap fun t ↦ (b t).flatMap fun s ↦ s t

/-- Stateful `flatMap` threading mutable graph/side-effect state `Γ` through each traverser
(`main.tex:73`). -/
@[expose] def statefulFlatMap (f : Γ → τ → Γ × List τ') : Γ → List τ → Γ × List τ'
  | G, [] => (G, [])
  | G, t :: ts =>
    let (G₁, out₁) := f G t
    let (G₂, out₂) := statefulFlatMap f G₁ ts
    (G₂, out₁ ++ out₂)

@[simp]
theorem statefulFlatMap_nil (f : Γ → τ → Γ × List τ') (G : Γ) :
    statefulFlatMap f G [] = (G, []) := rfl

@[simp]
theorem statefulFlatMap_cons (f : Γ → τ → Γ × List τ') (G : Γ) (t : τ) (ts : List τ) :
    statefulFlatMap f G (t :: ts) =
      let (G₁, out₁) := f G t
      let (G₂, out₂) := statefulFlatMap f G₁ ts
      (G₂, out₁ ++ out₂) := rfl

/-- `map` preserves traverser collection cardinality: `|map(T)| = |T|` (`main.tex:66`). -/
theorem length_mapStep (f : τ → τ') (T : List τ) :
    (mapStep f T).length = T.length :=
  List.length_map f

/-- `filter` preserves membership inclusion: `filter(T) ⊆ T` (`main.tex:68`). -/
theorem filterStep_subset (p : τ → Bool) (T : List τ) :
    ∀ t ∈ filterStep p T, t ∈ T :=
  fun _ ht ↦ (List.mem_filter.mp ht).1

/-- `sideEffect` acts as the identity on the traverser collection: `sideEffect(T) = T`
(`main.tex:69`). -/
theorem sideEffectStep_traversers (mutate : Γ → τ → Γ) (G : Γ) (T : List τ) :
    (sideEffectStep mutate G T).2 = T := rfl

/-- `map` is a specification of `flatMap` (`main.tex:73`). -/
theorem mapStep_eq_flatMap (f : τ → τ') (T : List τ) :
    mapStep f T = flatMapStep (fun t ↦ [f t]) T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [mapStep, flatMapStep] at ih ⊢
    simp [ih]

/-- `filter` is a specification of `flatMap` (`main.tex:73`). -/
theorem filterStep_eq_flatMap (p : τ → Bool) (T : List τ) :
    filterStep p T = flatMapStep (fun t ↦ if p t then [t] else []) T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [filterStep, flatMapStep] at ih ⊢
    cases h : p t <;> simp [h, ih]

/-- `branch` is a specification of `flatMap` (`main.tex:73`). -/
theorem branchStep_eq_flatMap (b : τ → List (τ → List τ')) (T : List τ) :
    branchStep b T = flatMapStep (fun t ↦ (b t).flatMap fun s ↦ s t) T := rfl

/-- Pure `flatMap` embeds into `statefulFlatMap` without mutating state `Γ`. -/
theorem statefulFlatMap_pure (f : τ → List τ') (G : Γ) (T : List τ) :
    statefulFlatMap (fun g t ↦ (g, f t)) G T = (G, flatMapStep f T) := by
  induction T with
  | nil => rfl
  | cons t ts ih => simp [statefulFlatMap, flatMapStep, ih]

/-- `sideEffect` is a specification of stateful `flatMap` (`main.tex:73`). -/
theorem sideEffectStep_eq_statefulFlatMap (mutate : Γ → τ → Γ) (G : Γ) (T : List τ) :
    sideEffectStep mutate G T = statefulFlatMap (fun g t ↦ (mutate g t, [t])) G T := by
  induction T generalizing G with
  | nil => rfl
  | cons t ts ih =>
    simp [sideEffectStep, statefulFlatMap, ← ih]

/-- Linear step composition is associative (`main.tex:59`). -/
theorem stepComp_assoc {α β γ δ : Type*}
    (f : Γ × List α → Γ × List β) (g : Γ × List β → Γ × List γ)
    (h : Γ × List γ → Γ × List δ) :
    stepComp (stepComp f g) h = stepComp f (stepComp g h) := rfl

end StepFamilies

end Papers.arxiv_1508_03843

end
