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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_1508_03843.Defs

/-!
# Primordial Graph Traversal Machine (`MADG ↪ MDG ↪ DG ↪ UG`, `main.tex:654-660`)

This module formalizes Section 6.5 of Marko A. Rodriguez, *The Gremlin Graph Traversal Machine
and Language* (`arXiv:1508.03843v1`, `main.tex:654-660`):

* `MADG ↪ MDG` (`madgToMdg`, `madgToMdg_injective`): Hartig (2014) edge reification and
  property-key edge encoding from multi-relational attributed digraphs to multi-relational
  unattributed digraphs.
* `MDG ↪ DG` (`mdgToDg`, `mdgToDg_has_binary_chain`, `mdgToDg_injective`): Rodriguez (2009)
  binary vertex-chain encoding into Mathlib's unlabeled `Digraph`.
* `DG ↪ UG` (`dgToUg`, `dgToUg_arrow_topology`, `dgToUg_injective`): Rodriguez (2009) asymmetric
  degree-2/3/1 topological arrow-gadget encoding into Mathlib's loopless `SimpleGraph`.
* End-to-end composite injectivity `madgToUg_injective` and concrete witness
  `primordial_encoding_witness`.
-/

public section

namespace Papers.arxiv_1508_03843

/-! ## Section 6.5: Primordial Graph Traversal Machine (`main.tex:654-660`) -/

section PrimordialGraphMachine

/-- A multi-relational, attributed digraph (**MADG**, `main.tex:656`): extensional representation
of an edge-labeled, vertex- and edge-attributed multigraph over universes `V`, `E`, `L`, `K`, `P`
(supporting parallel edges, self-loops, isolated vertices, and partial vertex/edge properties). -/
@[ext]
structure MADG (V E L K P : Type*) where
  /-- Active vertex set. -/
  vertices : Set V
  /-- Active labeled directed edges `(e, u, ℓ, v)` with identity `e ∈ E`. -/
  edges : Set (E × V × L × V)
  /-- Source endpoint of every active edge is an active vertex. -/
  src_mem : ∀ {e u ℓ v}, (e, u, ℓ, v) ∈ edges → u ∈ vertices
  /-- Target endpoint of every active edge is an active vertex. -/
  dst_mem : ∀ {e u ℓ v}, (e, u, ℓ, v) ∈ edges → v ∈ vertices
  /-- Each edge identity `e` determines a unique incidence `(u, ℓ, v)`. -/
  edge_unique : ∀ {e u₁ ℓ₁ v₁ u₂ ℓ₂ v₂},
    (e, u₁, ℓ₁, v₁) ∈ edges → (e, u₂, ℓ₂, v₂) ∈ edges →
    u₁ = u₂ ∧ ℓ₁ = ℓ₂ ∧ v₁ = v₂
  /-- Vertex property relation `(v, k, p)` (`λ(v, k) = p`). -/
  vProp : Set (V × K × P)
  /-- Vertex properties reside on active vertices. -/
  vProp_mem : ∀ {v k p}, (v, k, p) ∈ vProp → v ∈ vertices
  /-- Each `(v, k)` carries at most one value. -/
  vProp_unique : ∀ {v k p₁ p₂}, (v, k, p₁) ∈ vProp → (v, k, p₂) ∈ vProp → p₁ = p₂
  /-- Edge property relation `(e, k, p)` (`λ(e, k) = p`). -/
  eProp : Set (E × K × P)
  /-- Edge properties reside on active edges. -/
  eProp_mem : ∀ {e k p}, (e, k, p) ∈ eProp → ∃ u ℓ v, (e, u, ℓ, v) ∈ edges
  /-- Each `(e, k)` carries at most one value. -/
  eProp_unique : ∀ {e k p₁ p₂}, (e, k, p₁) ∈ eProp → (e, k, p₂) ∈ eProp → p₁ = p₂

/-- Embed a `PropertyGraph` (with edge labels read from `edgeLabel : E → L`) into a `MADG`,
restricting attributes strictly to active vertices and edges. -/
@[expose] def MADG.ofPropertyGraph {V E L K P : Type*}
    (G : PropertyGraph V E K P) (edgeLabel : E → L) : MADG V E L K P where
  vertices := G.vertices
  edges := {t | ∃ e ∈ G.edges, t = (e, G.src e, edgeLabel e, G.dst e)}
  src_mem := by rintro e u ℓ v ⟨e', he', h⟩; cases h; exact G.src_mem he'
  dst_mem := by rintro e u ℓ v ⟨e', he', h⟩; cases h; exact G.dst_mem he'
  edge_unique := by
    rintro e u₁ ℓ₁ v₁ u₂ ℓ₂ v₂ ⟨e₁, _, h₁⟩ ⟨e₂, _, h₂⟩
    cases h₁; cases h₂; exact ⟨rfl, rfl, rfl⟩
  vProp := {t | t.1 ∈ G.vertices ∧ G.vertexProp t.1 t.2.1 = some t.2.2}
  vProp_mem := fun h ↦ h.1
  vProp_unique := by
    rintro v k p₁ p₂ ⟨_, h1⟩ ⟨_, h2⟩
    exact Option.some.inj (h1.symm.trans h2)
  eProp := {t | t.1 ∈ G.edges ∧ G.edgeProp t.1 t.2.1 = some t.2.2}
  eProp_mem := by
    rintro e k p ⟨he, _⟩
    exact ⟨G.src e, edgeLabel e, G.dst e, e, he, rfl⟩
  eProp_unique := by
    rintro e k p₁ p₂ ⟨_, h1⟩ ⟨_, h2⟩
    exact Option.some.inj (h1.symm.trans h2)

/-- A multi-relational, unattributed digraph (**MDG**, `main.tex:656`): a vertex set together with
relation-labeled directed arcs `(u, r, v) ∈ W × R × W`. -/
@[ext]
structure MDG (W R : Type*) where
  /-- Active vertex set. -/
  vertices : Set W
  /-- Relation-labeled directed edges `(u, r, v)`. -/
  edges : Set (W × R × W)
  /-- Source endpoints belong to `vertices`. -/
  src_mem : ∀ {u r v}, (u, r, v) ∈ edges → u ∈ vertices
  /-- Target endpoints belong to `vertices`. -/
  dst_mem : ∀ {u r v}, (u, r, v) ∈ edges → v ∈ vertices

/-- Vertex universe of the Hartig (2014) reification `MADG → MDG` (`main.tex:656`): original
vertices, reified edge vertices, and property-value vertices. -/
inductive MDGVertex (V E P : Type*)
  /-- Original vertex `v ∈ V`. -/
  | origVertex (v : V)
  /-- Reified edge vertex representing edge identity `e ∈ E`. -/
  | reifiedEdge (e : E)
  /-- Property-value vertex representing attribute value `p ∈ P`. -/
  | propVal (p : P)
deriving DecidableEq

/-- Relation-label universe of the Hartig (2014) reification `MADG → MDG` (`main.tex:656`). -/
inductive MDGRel (L K : Type*)
  /-- Source incidence relation from `reifiedEdge e` to `origVertex u`. -/
  | edgeSrc
  /-- Labeled target incidence relation `ℓ` from `reifiedEdge e` to `origVertex v`. -/
  | edgeLabelDst (ℓ : L)
  /-- Property-key relation `k` from `origVertex v` or `reifiedEdge e` to `propVal p`. -/
  | propKey (k : K)
deriving DecidableEq

/-- **Step 1 (`MADG → MDG`, Hartig 2014, `main.tex:656`)**: reify every edge `e` as a vertex
`reifiedEdge e` incident to `origVertex u` (`edgeSrc`) and `origVertex v` (`edgeLabelDst ℓ`), and
encode every vertex/edge property `(x, k, p)` as a `propKey k`-labeled edge to `propVal p`. -/
@[expose] def madgToMdg {V E L K P : Type*} (G : MADG V E L K P) :
    MDG (MDGVertex V E P) (MDGRel L K) where
  vertices := {w | match w with
    | .origVertex v => v ∈ G.vertices
    | .reifiedEdge e => ∃ u ℓ v, (e, u, ℓ, v) ∈ G.edges
    | .propVal p => (∃ v k, (v, k, p) ∈ G.vProp) ∨ (∃ e k, (e, k, p) ∈ G.eProp)}
  edges := {t | match t with
    | (.reifiedEdge e, .edgeSrc, .origVertex u) => ∃ ℓ v, (e, u, ℓ, v) ∈ G.edges
    | (.reifiedEdge e, .edgeLabelDst ℓ, .origVertex v) => ∃ u, (e, u, ℓ, v) ∈ G.edges
    | (.origVertex v, .propKey k, .propVal p) => (v, k, p) ∈ G.vProp
    | (.reifiedEdge e, .propKey k, .propVal p) => (e, k, p) ∈ G.eProp
    | _ => False}
  src_mem := by
    rintro u r v h
    rcases u with v₀ | e₀ | p₀ <;> rcases r with _ | ℓ₀ | k₀ <;> rcases v with v₁ | e₁ | p₁ <;>
      simp only [Set.mem_ofPred_eq] at h ⊢
    · exact G.vProp_mem h
    · rcases h with ⟨ℓ, v, he⟩; exact ⟨v₁, ℓ, v, he⟩
    · rcases h with ⟨u, he⟩; exact ⟨u, ℓ₀, v₁, he⟩
    · exact G.eProp_mem h
  dst_mem := by
    rintro u r v h
    rcases u with v₀ | e₀ | p₀ <;> rcases r with _ | ℓ₀ | k₀ <;> rcases v with v₁ | e₁ | p₁ <;>
      simp only [Set.mem_ofPred_eq] at h ⊢
    · exact Or.inl ⟨v₀, k₀, h⟩
    · rcases h with ⟨ℓ, v, he⟩; exact G.src_mem he
    · rcases h with ⟨u, he⟩; exact G.dst_mem he
    · exact Or.inr ⟨e₀, k₀, h⟩

/-- Lossless injectivity of `MADG → MDG` (`main.tex:656`). -/
theorem madgToMdg_injective {V E L K P : Type*} :
    Function.Injective (madgToMdg (V := V) (E := E) (L := L) (K := K) (P := P)) := by
  intro G₁ G₂ h
  have hv : (madgToMdg G₁).vertices = (madgToMdg G₂).vertices := congrArg MDG.vertices h
  have he : (madgToMdg G₁).edges = (madgToMdg G₂).edges := congrArg MDG.edges h
  ext x
  · have hx := Set.ext_iff.mp hv (.origVertex x)
    simpa [madgToMdg] using hx
  · rcases x with ⟨e, u, ℓ, v⟩
    have hsrc := Set.ext_iff.mp he (.reifiedEdge e, .edgeSrc, .origVertex u)
    have hdst := Set.ext_iff.mp he (.reifiedEdge e, .edgeLabelDst ℓ, .origVertex v)
    simp only [madgToMdg, Set.mem_ofPred_eq] at hsrc hdst
    constructor
    · intro hmem
      obtain ⟨ℓ₂, v₂, h1⟩ := hsrc.mp ⟨ℓ, v, hmem⟩
      obtain ⟨u₂, h2⟩ := hdst.mp ⟨u, hmem⟩
      obtain ⟨rfl, rfl, rfl⟩ := G₂.edge_unique h1 h2
      exact h1
    · intro hmem
      obtain ⟨ℓ₁, v₁, h1⟩ := hsrc.mpr ⟨ℓ, v, hmem⟩
      obtain ⟨u₁, h2⟩ := hdst.mpr ⟨u, hmem⟩
      obtain ⟨rfl, rfl, rfl⟩ := G₁.edge_unique h1 h2
      exact h1
  · rcases x with ⟨v, k, p⟩
    have hp := Set.ext_iff.mp he (.origVertex v, .propKey k, .propVal p)
    simpa [madgToMdg] using hp
  · rcases x with ⟨e, k, p⟩
    have hp := Set.ext_iff.mp he (.reifiedEdge e, .propKey k, .propVal p)
    simpa [madgToMdg] using hp

/-- Vertex universe of Rodriguez's (2009) binary vertex-chain encoding `MDG → DG`
(`main.tex:656`). -/
inductive DGVertex (W : Type*)
  /-- Original `MDG` vertex `w ∈ W`. -/
  | base (w : W)
  /-- Active-vertex marker node preserving isolated vertices in an unlabeled `Digraph`. -/
  | active (w : W)
  /-- Binary-chain vertex at bit-prefix `pfx : List Bool` along a labeled arc from `u` to `v`. -/
  | chain (u v : W) (pfx : List Bool)
  /-- Pendant `1`-bit marker node attached to `chain u v pfx` when the latest bit is `true`. -/
  | bitOne (u v : W) (pfx : List Bool)
deriving DecidableEq

/-- **Step 2 (`MDG → DG`, Rodriguez 2009, `main.tex:656`)**: encode a multi-relational digraph
into Mathlib's canonical unlabeled `Digraph (DGVertex W)` via binary vertex chains under an
injective bit-code `code : R → List Bool`. Each `(u, r, v) ∈ G.edges` induces a directed spine
`base u → chain u v [] → ... → chain u v (code r) → base v`, with a pendant edge
`chain u v (pfx ++ [true]) → bitOne u v (pfx ++ [true])` at each `1`-bit. -/
@[expose] def mdgToDg {W R : Type*} (code : R → List Bool) (G : MDG W R) :
    Digraph (DGVertex W) where
  Adj x y :=
    match x, y with
    | .base w, .active w' => w = w' ∧ w ∈ G.vertices
    | .base u, .chain u' v [] => u = u' ∧ ∃ r, (u, r, v) ∈ G.edges
    | .chain u v pfx, .chain u' v' pfx' =>
      u = u' ∧ v = v' ∧
      ∃ r b suf, (u, r, v) ∈ G.edges ∧ pfx' = pfx ++ [b] ∧ code r = pfx ++ b :: suf
    | .chain u v pfx, .bitOne u' v' pfx' =>
      u = u' ∧ v = v' ∧ pfx = pfx' ∧
      ∃ r pfx₀ suf, (u, r, v) ∈ G.edges ∧ pfx = pfx₀ ++ [true] ∧ code r = pfx₀ ++ true :: suf
    | .chain u v pfx, .base v' =>
      v = v' ∧ ∃ r, (u, r, v) ∈ G.edges ∧ code r = pfx
    | _, _ => False

/-- Every labeled edge `(u, r, v) ∈ G.edges` realizes its complete binary vertex chain inside
`mdgToDg code G`: entry edge, every prefix spine edge, pendant `bitOne` edge at each `true` bit,
and exit edge to `base v`. -/
theorem mdgToDg_has_binary_chain {W R : Type*} (code : R → List Bool) (G : MDG W R)
    {u v : W} {r : R} (he : (u, r, v) ∈ G.edges) :
    (mdgToDg code G).Adj (.base u) (.chain u v []) ∧
    (∀ pfx b suf, code r = pfx ++ b :: suf →
      (mdgToDg code G).Adj (.chain u v pfx) (.chain u v (pfx ++ [b])) ∧
      (b = true → (mdgToDg code G).Adj (.chain u v (pfx ++ [true]))
        (.bitOne u v (pfx ++ [true])))) ∧
    (mdgToDg code G).Adj (.chain u v (code r)) (.base v) := by
  refine ⟨⟨rfl, r, he⟩, ?_, ⟨rfl, r, he, rfl⟩⟩
  intro pfx b suf hcode
  refine ⟨⟨rfl, rfl, r, b, suf, he, rfl, hcode⟩, ?_⟩
  rintro rfl
  exact ⟨rfl, rfl, rfl, r, pfx, suf, he, rfl, hcode⟩

/-- Lossless injectivity of `MDG → DG` (`main.tex:656`) for any injective binary label code. -/
theorem mdgToDg_injective {W R : Type*} {code : R → List Bool} (hcode : Function.Injective code) :
    Function.Injective (mdgToDg (W := W) code) := by
  intro G₁ G₂ h
  have hadj : (mdgToDg code G₁).Adj = (mdgToDg code G₂).Adj := congrArg Digraph.Adj h
  ext x
  · have hx := congrFun (congrFun hadj (.base x)) (.active x)
    simpa [mdgToDg] using hx
  · rcases x with ⟨u, r, v⟩
    have hx := congrFun (congrFun hadj (.chain u v (code r))) (.base v)
    simp only [mdgToDg, true_and, eq_iff_iff] at hx
    constructor
    · intro h1
      obtain ⟨r', h2, heq⟩ := hx.mp ⟨r, h1, rfl⟩
      rw [hcode heq] at h2
      exact h2
    · intro h2
      obtain ⟨r', h1, heq⟩ := hx.mpr ⟨r, h2, rfl⟩
      rw [hcode heq] at h1
      exact h1

/-- Vertex universe of Rodriguez's (2009) asymmetric undirected arrow-gadget encoding `DG → UG`
(`main.tex:656`). Each directed edge `u → v` is replaced by the undirected path
`node u — arrowTail u v — arrowHead u v — node v` with a degree-1 barb `arrowBarb u v` attached
exclusively to `arrowHead u v`. -/
inductive UGVertex (A : Type*)
  /-- Original digraph vertex `a ∈ A`. -/
  | node (a : A)
  /-- Degree-2 tail subdivision vertex adjacent to `node u` and `arrowHead u v`. -/
  | arrowTail (u v : A)
  /-- Degree-3 head subdivision vertex adjacent to `arrowTail u v`, `arrowBarb u v`, `node v`. -/
  | arrowHead (u v : A)
  /-- Degree-1 arrowhead barb adjacent solely to `arrowHead u v`, encoding edge orientation. -/
  | arrowBarb (u v : A)
deriving DecidableEq

/-- Undirected adjacency relation of the asymmetric arrow gadget (`main.tex:656`). -/
@[expose] def dgToUgAdj {A : Type*} (D : Digraph A) : UGVertex A → UGVertex A → Prop
  | .node u, .arrowTail u' v => u = u' ∧ D.Adj u' v
  | .arrowTail u' v, .node u => u = u' ∧ D.Adj u' v
  | .arrowTail u v, .arrowHead u' v' => u = u' ∧ v = v' ∧ D.Adj u v
  | .arrowHead u' v', .arrowTail u v => u = u' ∧ v = v' ∧ D.Adj u v
  | .arrowHead u v, .arrowBarb u' v' => u = u' ∧ v = v' ∧ D.Adj u v
  | .arrowBarb u' v', .arrowHead u v => u = u' ∧ v = v' ∧ D.Adj u v
  | .arrowHead u v', .node v => v = v' ∧ D.Adj u v'
  | .node v, .arrowHead u v' => v = v' ∧ D.Adj u v'
  | _, _ => False

/-- **Step 3 (`DG → UG`, Rodriguez 2009, `main.tex:656`)**: encode any unlabeled `Digraph A`
(including digraphs with self-loops) into Mathlib's canonical loopless undirected
`SimpleGraph (UGVertex A)` via asymmetric topological arrow gadgets. -/
@[expose] def dgToUg {A : Type*} (D : Digraph A) : SimpleGraph (UGVertex A) where
  Adj := dgToUgAdj D
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Topological orientation signature of `dgToUg D`: for every directed edge `D.Adj u v`,
* `arrowTail u v` has neighborhood `{node u, arrowHead u v}` (degree 2),
* `arrowHead u v` has neighborhood `{arrowTail u v, arrowBarb u v, node v}` (degree 3),
* `arrowBarb u v` has neighborhood `{arrowHead u v}` (degree 1). -/
theorem dgToUg_arrow_topology {A : Type*} (D : Digraph A) {u v : A} (h : D.Adj u v) :
    (dgToUg D).neighborSet (.arrowTail u v) = {.node u, .arrowHead u v} ∧
    (dgToUg D).neighborSet (.arrowHead u v) = {.arrowTail u v, .arrowBarb u v, .node v} ∧
    (dgToUg D).neighborSet (.arrowBarb u v) = {.arrowHead u v} := by
  refine ⟨?_, ?_, ?_⟩
  · ext w
    cases w <;> simp [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj, h, eq_comm]
  · ext w
    cases w with
    | node a => simp [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj, h, eq_comm]
    | arrowTail u' v' =>
      simp only [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj, Set.mem_insert_iff,
        Set.mem_singleton_iff, UGVertex.arrowTail.injEq, reduceCtorEq, or_false]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.symm ▸ h2.symm ▸ h⟩⟩
    | arrowHead u' v' => simp [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj]
    | arrowBarb u' v' => simp [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj, h, eq_comm]
  · ext w
    cases w with
    | arrowHead u' v' =>
      simp only [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj, Set.mem_singleton_iff,
        UGVertex.arrowHead.injEq]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.symm ▸ h2.symm ▸ h⟩⟩
    | node _ | arrowTail _ _ | arrowBarb _ _ =>
      simp [SimpleGraph.mem_neighborSet, dgToUg, dgToUgAdj]

/-- Lossless injectivity of `DG → UG` (`main.tex:656`). -/
theorem dgToUg_injective {A : Type*} :
    Function.Injective (dgToUg (A := A)) := by
  intro D₁ D₂ h
  have hadj : (dgToUg D₁).Adj = (dgToUg D₂).Adj := congrArg SimpleGraph.Adj h
  apply Digraph.adj_injective
  funext u v
  have hpair := congrFun (congrFun hadj (.node u)) (.arrowTail u v)
  simpa [dgToUg, dgToUgAdj] using hpair

/-- **Composite Primordial Encoding (`MADG → MDG → DG → UG`, `main.tex:658`)**: embeds any
multi-relational attributed digraph losslessly into a pure unlabeled undirected `SimpleGraph`. -/
@[expose] def madgToUg {V E L K P : Type*} (code : MDGRel L K → List Bool)
    (G : MADG V E L K P) :
    SimpleGraph (UGVertex (DGVertex (MDGVertex V E P))) :=
  dgToUg (mdgToDg code (madgToMdg G))

/-- **Lossless Injectivity of `MADG ↪ MDG ↪ DG ↪ UG` (`main.tex:656-659`)**:
the composite primordial encoding is injective whenever the binary relation code is injective. -/
theorem madgToUg_injective {V E L K P : Type*} {code : MDGRel L K → List Bool}
    (hcode : Function.Injective code) :
    Function.Injective (madgToUg (V := V) (E := E) (L := L) (K := K) (P := P) code) :=
  dgToUg_injective.comp ((mdgToDg_injective hcode).comp madgToMdg_injective)

/-- Concrete non-degenerate witness for `madgToUg_injective`: two distinct `MADG`s over `Bool`
vertices with parallel edges and vertex/edge properties map to distinct `SimpleGraph`s displaying
the exact asymmetric degree-2/3/1 arrow gadget topology. -/
theorem primordial_encoding_witness :
    let code : MDGRel Bool Bool → List Bool
      | .edgeSrc => [false]
      | .edgeLabelDst false => [true, false]
      | .edgeLabelDst true => [true, true]
      | .propKey false => [false, false]
      | .propKey true => [false, true]
    let G₁ : MADG Bool (Fin 2) Bool Bool ℕ := {
      vertices := Set.univ
      edges := {(0, false, false, true), (1, false, true, true)}
      src_mem := fun _ ↦ trivial
      dst_mem := fun _ ↦ trivial
      edge_unique := by
        rintro e u₁ ℓ₁ v₁ u₂ ℓ₂ v₂ h1 h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          rcases h2 with ⟨h, rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩ <;>
          simp_all
      vProp := {(false, false, 42)}
      vProp_mem := fun _ ↦ trivial
      vProp_unique := by
        rintro v k p₁ p₂ h1 h2
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        exact h1.2.2.trans h2.2.2.symm
      eProp := {(0, true, 7)}
      eProp_mem := by
        rintro e k p h
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _⟩
        exact ⟨false, false, true, Or.inl rfl⟩
      eProp_unique := by
        rintro e k p₁ p₂ h1 h2
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        exact h1.2.2.trans h2.2.2.symm
    }
    let G₂ : MADG Bool (Fin 2) Bool Bool ℕ := {
      vertices := Set.univ
      edges := {(0, true, false, false), (1, false, true, true)}
      src_mem := fun _ ↦ trivial
      dst_mem := fun _ ↦ trivial
      edge_unique := by
        rintro e u₁ ℓ₁ v₁ u₂ ℓ₂ v₂ h1 h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          rcases h2 with ⟨h, rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩ <;>
          simp_all
      vProp := {(false, false, 42)}
      vProp_mem := fun _ ↦ trivial
      vProp_unique := by
        rintro v k p₁ p₂ h1 h2
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        exact h1.2.2.trans h2.2.2.symm
      eProp := {(0, true, 7)}
      eProp_mem := by
        rintro e k p h
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _⟩
        exact ⟨true, false, false, Or.inl rfl⟩
      eProp_unique := by
        rintro e k p₁ p₂ h1 h2
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
        exact h1.2.2.trans h2.2.2.symm
    }
    madgToUg code G₁ ≠ madgToUg code G₂ := by
  intro code G₁ G₂ heq
  have hcode : Function.Injective code := by
    rintro a b hab
    cases a with
    | edgeSrc =>
      cases b with
      | edgeSrc => rfl
      | edgeLabelDst l => cases l <;> simp [code] at hab
      | propKey k => cases k <;> simp [code] at hab
    | edgeLabelDst l₁ =>
      cases l₁ <;> cases b with
      | edgeSrc => simp [code] at hab
      | edgeLabelDst l₂ => cases l₂ <;> simp [code] at hab ⊢
      | propKey k => cases k <;> simp [code] at hab
    | propKey k₁ =>
      cases k₁ <;> cases b with
      | edgeSrc => simp [code] at hab
      | edgeLabelDst l => cases l <;> simp [code] at hab
      | propKey k₂ => cases k₂ <;> simp [code] at hab ⊢
  have hG : G₁ = G₂ := madgToUg_injective hcode heq
  have hedge : ((0 : Fin 2), false, false, true) ∈ G₂.edges := by
    rw [← hG]; exact Or.inl rfl
  simp [G₂] at hedge

end PrimordialGraphMachine

end Papers.arxiv_1508_03843

end
