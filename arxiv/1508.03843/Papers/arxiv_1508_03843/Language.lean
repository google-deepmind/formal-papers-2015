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

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_1508_03843.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Filter

/-!
# Gremlin Graph Traversal Language and Traversal Strategies

This module formalizes Sections 3 and 4 of Marko A. Rodriguez, *The Gremlin Graph Traversal
Machine and Language* (`arXiv:1508.03843v1`):

* Section 3.1–3.4 (`main.tex:101-250`): Multiset graph-navigation primitives (`outE`, `inE`,
  `bothE`, `out`, `in`, `both`, `otherV`), branching (`choose`), bounded recursion (`repeat` with
  `times` and `emit`), path projection (`path`), and `simplePath` cardinality characterization.
* Section 3.6 (`main.tex:294-319`): Adjacency matrix `adjacencyMatrix`, `groupCount` / `cap`
  centrality accumulation, and exact identity with matrix power iteration `(Aᵀ)^k · 1`.
* Section 3.8 (`main.tex:340-378`): Declarative pattern matching (`bindVar`, `match`), proving
  schedule soundness and execution-order independence across all valid pattern schedules.
* Section 3.9 (`main.tex:379-406`): Domain-specific traversal compilation.
* Section 4 (`main.tex:407-490`): Total ordering of the five strategy categories and semantic
  soundness of the optimization rewrite rules (`ConjunctionStrategy`, `IncidentToAdjacentStrategy`,
  `AdjacentToIncidentStrategy`, `IdentityRemovalStrategy` via `identityRemoval_sound`,
  `FilterRankingStrategy`, `RangeByIsCountStrategy`, `XGraphStepStrategy`,
  `MatchPredicateStrategy`).
-/

public section

namespace Papers.arxiv_1508_03843

/-! ## Section 3.1–3.3: Navigation, Branching, and Recursive Traversals -/

section Navigation

variable {V E K P : Type*}

/-- Multiset of outgoing active edges from vertex `v` (`outE()`, `main.tex:337,432`). -/
@[expose] def outEdges (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (v : V) : Multiset E :=
  (Finset.univ.filter fun e ↦ e ∈ G.edges ∧ G.src e = v).val

/-- Multiset of incoming active edges into vertex `v` (`inE()`, `main.tex:439`). -/
@[expose] def inEdges (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (v : V) : Multiset E :=
  (Finset.univ.filter fun e ↦ e ∈ G.edges ∧ G.dst e = v).val

/-- Multiset of all incident active edges (outgoing plus incoming) at `v` (`bothE()`,
`main.tex:433`). Self-loops appear once in `outEdges` and once in `inEdges`. -/
@[expose] def bothEdges (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (v : V) : Multiset E :=
  outEdges G v + inEdges G v

/-- The endpoint of edge `e` opposite to `v` (`otherV()`, `main.tex:433`). -/
@[expose] def otherVertex [DecidableEq V] (G : PropertyGraph V E K P) (v : V) (e : E) : V :=
  if G.src e = v then G.dst e else G.src e

/-- Multiset of outgoing adjacent vertices of `v` (`out()`, `main.tex:112,432`). -/
@[expose] def outVertices (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (v : V) : Multiset V :=
  (outEdges G v).map G.dst

/-- Multiplicity of `v` in `outVertices G u` equals the number of active directed edges from `u`
to `v`. -/
theorem count_outVertices (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (u v : V) :
    (outVertices G u).count v =
      (Finset.univ.filter fun e ↦ (e ∈ G.edges ∧ G.src e = u) ∧ v = G.dst e).card := by
  change ((outEdges G u).map G.dst).count v = _
  unfold outEdges
  rw [Multiset.count_map, ← Finset.filter_val, Finset.filter_filter]
  rfl

/-- Multiset of incoming adjacent vertices of `v` (`in()`, `main.tex:144,439`). -/
@[expose] def inVertices (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (v : V) : Multiset V :=
  (inEdges G v).map G.src

/-- Multiset of all adjacent vertices (outgoing plus incoming) of `v` (`both()`,
`main.tex:433`). -/
@[expose] def bothVertices (G : PropertyGraph V E K P) [Fintype E]
    [DecidablePred (· ∈ G.edges)] [DecidableEq V] (v : V) : Multiset V :=
  outVertices G v + inVertices G v

/-- Starting traverser multiset `V_g` of all active vertices (`g.V()`, `main.tex:108`). -/
@[expose] def allVertices (G : PropertyGraph V E K P) [Fintype V]
    [DecidablePred (· ∈ G.vertices)] : Multiset V :=
  (Finset.univ.filter (· ∈ G.vertices)).val

/-- Property filter `has(k, p)` on vertices (`main.tex:105,120`). -/
@[expose] def hasVertexProp [DecidableEq P] (G : PropertyGraph V E K P) (k : K) (p : P)
    (v : V) : Bool :=
  decide (G.vertexProp v k = some p)

/-- Property value projection `values(k)` on vertices (`main.tex:106,122`). -/
@[expose] def vertexValues (G : PropertyGraph V E K P) (k : K) (vs : Multiset V) : Multiset P :=
  vs.bind fun v ↦ match G.vertexProp v k with
    | some p => {p}
    | none => 0

/-- Branching `choose` step with key selector, keyed branches, and optional `none` fallback
(`main.tex:140-159`). -/
@[expose] def chooseStep {α β γ : Type*} [DecidableEq β]
    (key : α → β) (options : List (β × (α → List γ))) (fallback : Option (α → List γ))
    (x : α) : List γ :=
  match options.find? (fun opt ↦ opt.1 == key x) with
  | some (_, branch) => branch x
  | none =>
    match fallback with
    | some f => f x
    | none => []

/-- `repeat(body).times(n)` following `main.tex:173-194`: while `t.loops < n`, increment `t.loops`,
apply `body`, and recurse; once `t.loops ≥ n`, reset the loop counter to `0` and emit `t`. -/
@[expose] def repeatTimes {U Ψ L S : Type*} (bound : ℕ)
    (body : Traverser U Ψ L S → List (Traverser U Ψ L S))
    (t : Traverser U Ψ L S) : List (Traverser U Ψ L S) :=
  go (bound - t.loops) t
where
  /-- Fuel-indexed recursion on remaining iterations `bound - t.loops`. -/
  go : ℕ → Traverser U Ψ L S → List (Traverser U Ψ L S)
    | 0, cur => [cur.resetLoops]
    | fuel + 1, cur =>
      if cur.loops < bound then
        (body cur.incLoops).flatMap (go fuel)
      else
        [cur.resetLoops]

/-- `repeat(body).emit().times(n)` following `main.tex:204-209`: when `t.loops < n`, emit
`t.resetLoops` alongside the recursive expansion of `body (t.incLoops)`. -/
@[expose] def repeatEmitTimes {U Ψ L S : Type*} (bound : ℕ)
    (body : Traverser U Ψ L S → List (Traverser U Ψ L S))
    (t : Traverser U Ψ L S) : List (Traverser U Ψ L S) :=
  go (bound - t.loops) t
where
  /-- Fuel-indexed recursion emitting intermediate loop states. -/
  go : ℕ → Traverser U Ψ L S → List (Traverser U Ψ L S)
    | 0, cur => [cur.resetLoops]
    | fuel + 1, cur =>
      if cur.loops < bound then
        (body cur.incLoops).flatMap (go fuel) ++ [cur.resetLoops]
      else
        [cur.resetLoops]

private theorem repeatTimes_go_loops_zero {U Ψ L S : Type*} (bound : ℕ)
    (body : Traverser U Ψ L S → List (Traverser U Ψ L S)) :
    ∀ fuel t t', t' ∈ repeatTimes.go bound body fuel t → t'.loops = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t t' ht'
    simp only [repeatTimes.go, List.mem_singleton] at ht'
    rw [ht']
    rfl
  | succ fuel ih =>
    intro t t' ht'
    simp only [repeatTimes.go] at ht'
    split at ht'
    · rw [List.mem_flatMap] at ht'
      rcases ht' with ⟨mid, _, hmid⟩
      exact ih mid t' hmid
    · simp only [List.mem_singleton] at ht'
      rw [ht']
      rfl

/-- Every traverser exiting `repeat(body).times(bound)` has its loop counter reset to `0`
(`main.tex:179,192`). -/
theorem repeatTimes_resets_loops {U Ψ L S : Type*} (bound : ℕ)
    (body : Traverser U Ψ L S → List (Traverser U Ψ L S))
    {t t' : Traverser U Ψ L S} (ht' : t' ∈ repeatTimes bound body t) :
    t'.loops = 0 :=
  repeatTimes_go_loops_zero bound body (bound - t.loops) t t' ht'

private theorem repeatEmitTimes_go_mem_self {U Ψ L S : Type*} (bound : ℕ)
    (body : Traverser U Ψ L S → List (Traverser U Ψ L S)) (fuel : ℕ) (t : Traverser U Ψ L S) :
    t.resetLoops ∈ repeatEmitTimes.go bound body fuel t := by
  cases fuel with
  | zero => simp [repeatEmitTimes.go]
  | succ fuel =>
    simp only [repeatEmitTimes.go]
    split <;> simp

/-- `repeat(body).emit().times(bound)` always emits the starting traverser (with reset loop
counter, `main.tex:206-207`). -/
theorem repeatEmitTimes_emits_self {U Ψ L S : Type*} (bound : ℕ)
    (body : Traverser U Ψ L S → List (Traverser U Ψ L S)) (t : Traverser U Ψ L S) :
    t.resetLoops ∈ repeatEmitTimes bound body t :=
  repeatEmitTimes_go_mem_self bound body (bound - t.loops) t

end Navigation

/-! ## Section 3.4: Path Projection and `simplePath` Filter -/

section PathTraversal

variable {U Ψ L S : Type*}

/-- The `path()` step (`main.tex:219-228`): maps a traverser `t` to a traverser whose current
location is `Δ(t)` (`Sum.inr t.path`) and whose path lifts each prior entry `(lbls, u)` to
`(lbls, Sum.inl u)` and appends `(∅, Sum.inr t.path)`. -/
@[expose] def pathStep (t : Traverser U Ψ L S) :
    Traverser (U ⊕ List (Finset L × U)) Ψ L S where
  loc := .inr t.path
  pc := t.pc
  path := (t.path.map fun entry ↦ (entry.1, .inl entry.2)) ++ [(∅, .inr t.path)]
  bulk := t.bulk
  sack := t.sack
  loops := t.loops

/-- Concrete verification of `main.tex:215-228` (`g.V().as("a").out().as("b","c").path()`):
`μ(t'') = Δ(t')` and `Δ(t'')` appends `(∅, Δ(t'))` to the lifted history of `t'`. -/
theorem pathStep_example {U Ψ S : Type*} (x y : U) (pc : Option Ψ) (sack : S) :
    let t₀ : Traverser U Ψ String S := Traverser.init x pc sack {"a"}
    let t₁ : Traverser U Ψ String S := t₀.moveTo y {"b", "c"}
    let t₂ := pathStep t₁
    t₂.loc = .inr [({"a"}, x), ({"b", "c"}, y)] ∧
      t₂.path = [({"a"}, .inl x), ({"b", "c"}, .inl y),
        (∅, .inr [({"a"}, x), ({"b", "c"}, y)])] := by
  exact ⟨rfl, rfl⟩

/-- The `simplePath()` filter (`main.tex:244-249`): retains `t` iff the set of distinct object
locations visited along `Δ(t)` has cardinality equal to `|Δ(t)|`. -/
@[expose] def simplePathFilter [DecidableEq U] (t : Traverser U Ψ L S) :
    Option (Traverser U Ψ L S) :=
  if t.pathObjects.toFinset.card = t.path.length then some t else none

/-- Equivalence between the paper's set-cardinality formulation of `simplePath()` (`main.tex:246`)
and duplicate-freeness (`List.Nodup`) of the visited object sequence `Δ(t).map Prod.snd`. -/
theorem simplePath_iff_nodup [DecidableEq U] (t : Traverser U Ψ L S) :
    (simplePathFilter t).isSome ↔ t.pathObjects.Nodup := by
  have hlen : t.pathObjects.length = t.path.length := List.length_map Prod.snd
  have hcard : t.pathObjects.toFinset.card = t.pathObjects.dedup.length := List.card_toFinset _
  simp only [simplePathFilter, ← hlen, hcard]
  constructor
  · intro h
    by_cases hc : t.pathObjects.dedup.length = t.pathObjects.length
    · have heq : t.pathObjects.dedup = t.pathObjects :=
        (List.dedup_sublist t.pathObjects).eq_of_length hc
      rw [← heq]
      exact List.nodup_dedup _
    · simp [hc] at h
  · intro hnodup
    simp [hnodup.dedup]

end PathTraversal

/-! ## Section 3.6: Adjacency Matrix, Centrality Power Iteration, and `groupCount`/`cap` -/

section Centrality

variable {V E K P : Type*}

/-- The adjacency matrix `A` of a finite `PropertyGraph` (`main.tex:298-303`), where `A i j`
counts directed edges from `i` to `j` (equaling `0` or `1` for simple digraphs). -/
@[expose] def adjacencyMatrix (G : PropertyGraph V E K P) [Fintype E]
    [DecidableEq V] [DecidablePred (· ∈ G.edges)] : Matrix V V ℕ :=
  Matrix.of fun u v ↦ (outVertices G u).count v

/-- One synchronous `out()` step updates vertex bulk counts by summing incoming edge
contributions from each predecessor `u`. -/
@[expose] def outStepBulk (G : PropertyGraph V E K P) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidablePred (· ∈ G.edges)] (counts : V → ℕ) : V → ℕ :=
  fun v ↦ ∑ u : V, counts u * (outVertices G u).count v

/-- One `out()` traversal step multiplies the bulk vector by the transpose of the adjacency matrix
`Aᵀ` (`main.tex:296-308`). -/
theorem outStepBulk_eq_transpose_mulVec (G : PropertyGraph V E K P) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidablePred (· ∈ G.edges)] (counts : V → ℕ) :
    outStepBulk G counts = (adjacencyMatrix G).transpose.mulVec counts := by
  funext v
  change (∑ u : V, counts u * (outVertices G u).count v) =
    (adjacencyMatrix G).transpose.mulVec counts v
  simp only [adjacencyMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Nat.mul_comm _ _

/-- Iterating `out()` `k` times multiplies the initial bulk vector by `(Aᵀ)^k`
(`main.tex:304-308`). -/
theorem iterate_outStepBulk_eq_pow_mulVec (G : PropertyGraph V E K P) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidablePred (· ∈ G.edges)] (k : ℕ) (counts : V → ℕ) :
    (outStepBulk G)^[k] counts = ((adjacencyMatrix G).transpose ^ k).mulVec counts := by
  induction k generalizing counts with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, outStepBulk_eq_transpose_mulVec G, ih, pow_succ,
      Matrix.mulVec_mulVec]

/-- Side-effect accumulator `groupCount("m")` over `k` iterations of
`g.V().repeat(groupCount("m").out()).times(k).cap("m")` (`main.tex:306-318`), initialized with
unit bulk at every vertex. -/
@[expose] def groupCountCap (G : PropertyGraph V E K P) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidablePred (· ∈ G.edges)] : ℕ → (V → ℕ)
  | 0 => fun _ ↦ 0
  | k + 1 => fun v ↦ groupCountCap G k v + (outStepBulk G)^[k] (fun _ ↦ 1) v

/-- The capped `groupCount("m")` map equals the cumulative power-iteration sum
`∑_{r < k} (Aᵀ)^r · 1` (`main.tex:306-318`). -/
theorem groupCountCap_eq_sum_pow_mulVec (G : PropertyGraph V E K P) [Fintype V] [Fintype E]
    [DecidableEq V] [DecidablePred (· ∈ G.edges)] (k : ℕ) (v : V) :
    groupCountCap G k v =
      ∑ r ∈ Finset.range k, ((adjacencyMatrix G).transpose ^ r).mulVec (fun _ ↦ 1) v := by
  induction k with
  | zero => simp [groupCountCap]
  | succ k ih =>
    simp only [groupCountCap, ih, Finset.sum_range_succ, iterate_outStepBulk_eq_pow_mulVec G]

end Centrality

/-! ## Section 3.8: Declarative `match()` and `bind_x()`, and Order-Independence -/

section DeclarativeMatch

variable {L U : Type*}

/-- Variable binding step `bind_x(env, u)` (`main.tex:368-373`): binds `x ↦ u` if `x` is
currently unbound, preserves `env` if `env x = some u`, and rejects (`none`) on mismatch. -/
@[expose] def bindVar [DecidableEq L] [DecidableEq U]
    (env : L → Option U) (x : L) (u : U) : Option (L → Option U) :=
  match env x with
  | none => some (fun y ↦ if y = x then some u else env y)
  | some u' => if u' = u then some env else none

/-- A declarative pattern clause `as(prefixVar).rel.as(postfixVar)` inside `match(...)`
(`main.tex:346-365`). -/
structure MatchClause (L U : Type*) where
  /-- Prefix variable label (must be bound before evaluating the clause). -/
  prefixVar : L
  /-- Binary traversal relation on locations. -/
  rel : Set (U × U)
  /-- Postfix variable label bound by `bindVar` upon exiting the clause. -/
  postfixVar : L

/-- One nondeterministic firing of a match clause `c` from environment `env` to `env'`
(`main.tex:359-375`): `c.prefixVar` must already be bound to some `u`, some `v` satisfies
`(u, v) ∈ c.rel`, and `bindVar env c.postfixVar v = some env'`. -/
@[expose] def FireClause [DecidableEq L] [DecidableEq U]
    (c : MatchClause L U) (env env' : L → Option U) : Prop :=
  ∃ u v, env c.prefixVar = some u ∧ (u, v) ∈ c.rel ∧ bindVar env c.postfixVar v = some env'

/-- Relational execution of a scheduled list of match clauses (`main.tex:358-377`). -/
@[expose] def EvalSchedule [DecidableEq L] [DecidableEq U] :
    List (MatchClause L U) → (L → Option U) → (L → Option U) → Prop
  | [], env, env' => env' = env
  | c :: cs, env, env' => ∃ mid, FireClause c env mid ∧ EvalSchedule cs mid env'

/-- A schedule `sched` is well-scheduled from initial bound domain `D` if every clause's
`prefixVar` is already in `D` or bound by an earlier clause in `sched` (`main.tex:377`). -/
@[expose] def IsValidSchedule [DecidableEq L] :
    List (MatchClause L U) → Set L → Prop
  | [], _ => True
  | c :: cs, D => c.prefixVar ∈ D ∧ IsValidSchedule cs (insert c.postfixVar D)

/-- Declarative satisfaction of a list/set of match clauses: `env` extends `env₀`, binds exactly
the initial domain plus clause postfix variables, and every clause holds on the bound values. -/
@[expose] def MatchesClauses (clauses : List (MatchClause L U))
    (env₀ env : L → Option U) : Prop :=
  (∀ x u, env₀ x = some u → env x = some u) ∧
  (∀ x, (env x).isSome ↔ (env₀ x).isSome ∨ ∃ c ∈ clauses, c.postfixVar = x) ∧
  (∀ c ∈ clauses, ∃ u v, env c.prefixVar = some u ∧ env c.postfixVar = some v ∧ (u, v) ∈ c.rel)

private theorem bindVar_extends [DecidableEq L] [DecidableEq U]
    {env env' : L → Option U} {x : L} {u : U}
    (h : bindVar env x u = some env') :
    (∀ y w, env y = some w → env' y = some w) ∧
    env' x = some u ∧
    (∀ y, y ≠ x → env' y = env y) := by
  simp only [bindVar] at h
  cases hx : env x with
  | none =>
    rw [hx] at h
    injection h with hEq
    subst hEq
    refine ⟨?_, by simp, fun y hy ↦ by simp [hy]⟩
    intro y w hyw
    by_cases hyx : y = x
    · subst hyx; rw [hx] at hyw; cases hyw
    · simp [hyx, hyw]
  | some u' =>
    rw [hx] at h
    by_cases hu : u' = u
    · subst hu
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨fun _ _ hw ↦ hw, hx, fun _ _ ↦ rfl⟩
    · simp [hu] at h

/-- Soundness and completeness of any valid match schedule (`main.tex:375-377`): running `sched`
from `env₀` reaches `env` if and only if `MatchesClauses sched env₀ env`. -/
theorem evalSchedule_iff_matchesClauses [DecidableEq L] [DecidableEq U] :
    ∀ (sched : List (MatchClause L U)) (env₀ env : L → Option U),
      IsValidSchedule sched {x | (env₀ x).isSome} →
      (EvalSchedule sched env₀ env ↔ MatchesClauses sched env₀ env) := by
  intro sched
  induction sched with
  | nil =>
    intro env₀ env _
    constructor
    · intro h
      subst h
      exact ⟨fun _ _ hw ↦ hw, fun _ ↦ by simp, fun _ hc ↦ by cases hc⟩
    · rintro ⟨hext, hdom, _⟩
      funext x
      cases h₀ : env₀ x with
      | some u => exact hext x u h₀
      | none =>
        simpa [h₀] using hdom x
  | cons c cs ih =>
    intro env₀ env ⟨hpre, hvalid⟩
    constructor
    · rintro ⟨mid, ⟨u, v, hu, hrel, hbind⟩, hrest⟩
      obtain ⟨hmidExt, hmidPost, hmidOther⟩ := bindVar_extends hbind
      have hdomMid : {x | (mid x).isSome} = insert c.postfixVar {x | (env₀ x).isSome} := by
        ext x
        by_cases hx : x = c.postfixVar
        · subst hx; simp [hmidPost]
        · simp [hx, hmidOther x hx]
      rw [← hdomMid] at hvalid
      obtain ⟨hrestExt, hrestDom, hrestSat⟩ := (ih mid env hvalid).mp hrest
      refine ⟨fun x w hw ↦ hrestExt x w (hmidExt x w hw), ?_, ?_⟩
      · intro x
        rw [hrestDom x]
        by_cases hx : x = c.postfixVar
        · subst hx
          simp [hmidPost]
        · simp [hmidOther x hx, Ne.symm hx]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ⟨u, v, hrestExt _ _ (hmidExt _ _ hu), hrestExt _ _ hmidPost, hrel⟩
        · exact hrestSat d hd
    · rintro ⟨hext, hdom, hsat⟩
      obtain ⟨u, v, huEnv, hvEnv, hrel⟩ := hsat c (List.mem_cons_self ..)
      have hpreSome : (env₀ c.prefixVar).isSome := hpre
      rcases Option.isSome_iff_exists.mp hpreSome with ⟨u₀, hu₀⟩
      have huEq : u₀ = u := Option.some.inj ((hext c.prefixVar u₀ hu₀).symm.trans huEnv)
      subst huEq
      have hbindEx : ∃ mid, bindVar env₀ c.postfixVar v = some mid ∧
          (∀ x w, mid x = some w → env x = some w) := by
        cases hpost₀ : env₀ c.postfixVar with
        | none =>
          refine ⟨fun y ↦ if y = c.postfixVar then some v else env₀ y, ?_, ?_⟩
          · simp [bindVar, hpost₀]
          · intro x w hxw
            by_cases hx : x = c.postfixVar
            · subst hx
              simp only [↓reduceIte, Option.some.injEq] at hxw
              exact hxw ▸ hvEnv
            · simp only [hx, ↓reduceIte] at hxw
              exact hext x w hxw
        | some v₀ =>
          have hvEq : v₀ = v :=
            Option.some.inj ((hext c.postfixVar v₀ hpost₀).symm.trans hvEnv)
          subst hvEq
          exact ⟨env₀, by simp [bindVar, hpost₀], hext⟩
      rcases hbindEx with ⟨mid, hbind, hmidToEnv⟩
      obtain ⟨_, hmidPost, hmidOther⟩ := bindVar_extends hbind
      have hdomMid : {x | (mid x).isSome} = insert c.postfixVar {x | (env₀ x).isSome} := by
        ext x
        by_cases hx : x = c.postfixVar
        · subst hx; simp [hmidPost]
        · simp [hx, hmidOther x hx]
      rw [← hdomMid] at hvalid
      refine ⟨mid, ⟨u₀, v, hu₀, hrel, hbind⟩, (ih mid env hvalid).mpr ?_⟩
      refine ⟨hmidToEnv, ?_, fun d hd ↦ hsat d (List.mem_cons_of_mem c hd)⟩
      intro x
      rw [hdom x]
      by_cases hx : x = c.postfixVar
      · subst hx
        simp [hmidPost]
      · simp [hmidOther x hx, Ne.symm hx]

/-- Order-independence of declarative `match()` (`main.tex:377`): any two valid execution schedules
covering the same set of patterns produce the exact same set of surviving variable bindings. -/
theorem match_order_independent [DecidableEq L] [DecidableEq U]
    {sched₁ sched₂ : List (MatchClause L U)} {env₀ env : L → Option U}
    (hset : ∀ c, c ∈ sched₁ ↔ c ∈ sched₂)
    (hvalid₁ : IsValidSchedule sched₁ {x | (env₀ x).isSome})
    (hvalid₂ : IsValidSchedule sched₂ {x | (env₀ x).isSome}) :
    EvalSchedule sched₁ env₀ env ↔ EvalSchedule sched₂ env₀ env := by
  rw [evalSchedule_iff_matchesClauses sched₁ env₀ env hvalid₁,
    evalSchedule_iff_matchesClauses sched₂ env₀ env hvalid₂]
  simp only [MatchesClauses, hset]

/-- Concrete non-degenerate joint-hypothesis witness for `match_order_independent`: two distinct
non-empty valid schedules `sched₁ ≠ sched₂` covering the same two `MatchClause`s evaluate to the
exact same target environment `env`. -/
theorem match_order_independent_witness :
    let c₁ : MatchClause String ℕ := ⟨"a", {p | p.2 = p.1 + 1}, "b"⟩
    let c₂ : MatchClause String ℕ := ⟨"a", {p | p.2 = p.1 + 10}, "c"⟩
    let sched₁ := [c₁, c₂]
    let sched₂ := [c₂, c₁]
    let env₀ : String → Option ℕ := fun x ↦ if x = "a" then some 1 else none
    let env : String → Option ℕ := fun x ↦
      if x = "a" then some 1 else if x = "b" then some 2 else if x = "c" then some 11 else none
    sched₁ ≠ sched₂ ∧
      IsValidSchedule sched₁ {x | (env₀ x).isSome} ∧
      IsValidSchedule sched₂ {x | (env₀ x).isSome} ∧
      EvalSchedule sched₁ env₀ env ∧ EvalSchedule sched₂ env₀ env := by
  intro c₁ c₂ sched₁ sched₂ env₀ env
  have hne : sched₁ ≠ sched₂ := by
    intro heq
    have h := congrArg (fun s ↦ s.head?.map MatchClause.postfixVar) heq
    simp [sched₁, sched₂, c₁, c₂] at h
  have hset : ∀ c, c ∈ sched₁ ↔ c ∈ sched₂ := by
    intro c; simp only [sched₁, sched₂, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hvalid₁ : IsValidSchedule sched₁ {x | (env₀ x).isSome} := by
    refine ⟨?_, Or.inr ?_, trivial⟩ <;> simp [env₀, c₁, c₂]
  have hvalid₂ : IsValidSchedule sched₂ {x | (env₀ x).isSome} := by
    refine ⟨?_, Or.inr ?_, trivial⟩ <;> simp [env₀, c₁, c₂]
  let mid : String → Option ℕ := fun x ↦ if x = "b" then some 2 else env₀ x
  have heval₁ : EvalSchedule sched₁ env₀ env := by
    refine ⟨mid, ⟨1, 2, by simp [c₁, env₀], by simp [c₁], ?_⟩,
      env, ⟨1, 11, by simp [c₂, mid, env₀], by simp [c₂], ?_⟩, rfl⟩
    · simp [bindVar, c₁, env₀, mid]
    · simp only [bindVar, c₂, mid, env₀]
      have hne1 : ("c" : String) ≠ "b" := by decide
      have hne2 : ("c" : String) ≠ "a" := by decide
      simp only [hne1, hne2, ↓reduceIte]
      congr 1; funext y
      by_cases hyc : y = "c" <;> by_cases hyb : y = "b" <;> by_cases hya : y = "a" <;>
        simp [env, hyc, hyb, hya]
  exact ⟨hne, hvalid₁, hvalid₂, heval₁,
    (match_order_independent hset hvalid₁ hvalid₂).mp heval₁⟩

end DeclarativeMatch

/-! ## Section 3.9: Domain-Specific Traversal Compilation -/

section DomainSpecific

/-- Social-domain DSL steps (`main.tex:384-404`) compiled into core Gremlin traversals. -/
inductive SocialDslStep
  /-- `g.people()` -> `g.V().hasLabel("person")`. -/
  | people
  /-- `named(s)` -> `has("name", s)`. -/
  | named (name : String)
  /-- `who()` -> `identity()`. -/
  | who
  /-- `knowWell(threshold)` -> `outE("knows").has("weight", gt(threshold)).inV()`. -/
  | knowWell (threshold : ℕ)
  /-- `created(lbl)` -> `out("created").hasLabel(lbl)`. -/
  | created (label : String)
  /-- `are()` -> `identity()`. -/
  | are
  /-- `getName()` -> `values("name")`. -/
  | getName

/-- Compositional compilation of a DSL step list equals composing the compiled step functions
(`main.tex:391-405`). -/
@[expose] def compileDsl {α : Type*} (interp : SocialDslStep → (α → α)) :
    List SocialDslStep → (α → α)
  | [] => id
  | s :: ss => fun x ↦ compileDsl interp ss (interp s x)

/-- DSL compilation is homomorphic with respect to sequential step concatenation. -/
theorem compileDsl_append {α : Type*} (interp : SocialDslStep → (α → α))
    (s₁ s₂ : List SocialDslStep) (x : α) :
    compileDsl interp (s₁ ++ s₂) x = compileDsl interp s₂ (compileDsl interp s₁ x) := by
  induction s₁ generalizing x with
  | nil => rfl
  | cons s ss ih => simp [compileDsl, ih]

end DomainSpecific

/-! ## Section 4: Traversal Strategies and Semantic Preservation -/

section Strategies

/-- The five totally ordered Gremlin traversal strategy categories (`main.tex:410-416`):
`decoration < optimization < vendorOptimization < finalization < verification`. -/
inductive StrategyCategory
  /-- Syntactic placeholder rewrites (e.g. `ConjunctionStrategy`). -/
  | decoration
  /-- Graph-independent query optimizations. -/
  | optimization
  /-- Graph-system-specific optimizations (e.g. index folding). -/
  | vendorOptimization
  /-- Final post-optimization adjustments (e.g. `ProfileStrategy`). -/
  | finalization
  /-- Static validity checks (e.g. `ComputerVerificationStrategy`). -/
  | verification
deriving DecidableEq

/-- Rank of each strategy category in the total order (`main.tex:409-416`). -/
@[expose] def StrategyCategory.rank : StrategyCategory → ℕ
  | .decoration => 0
  | .optimization => 1
  | .vendorOptimization => 2
  | .finalization => 3
  | .verification => 4

/-- `StrategyCategory.rank` is injective. -/
theorem StrategyCategory.rank_injective : Function.Injective StrategyCategory.rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [StrategyCategory.rank] at h

/-- Canonical linear order on the five traversal strategy categories (`main.tex:409-416`). -/
instance instLinearOrderStrategyCategory : LinearOrder StrategyCategory :=
  LinearOrder.lift' StrategyCategory.rank StrategyCategory.rank_injective

/-- Confirmation of the paper's category ordering chain (`main.tex:410-416`). -/
theorem strategyCategory_chain :
    StrategyCategory.decoration < StrategyCategory.optimization ∧
    StrategyCategory.optimization < StrategyCategory.vendorOptimization ∧
    StrategyCategory.vendorOptimization < StrategyCategory.finalization ∧
    StrategyCategory.finalization < StrategyCategory.verification := by
  decide

/-! ### ConjunctionStrategy (Decoration, `main.tex:420-428`) -/

/-- Boolean traversal filters evaluated on a location `x` (`ConjunctionStrategy`,
`main.tex:420-428`). -/
inductive BoolFilter (α : Type*)
  /-- Atomic predicate filter. -/
  | atom : (α → Bool) → BoolFilter α
  /-- Prefix conjunction `and(a, b)`. -/
  | conj : BoolFilter α → BoolFilter α → BoolFilter α
  /-- Prefix disjunction `or(a, b)`. -/
  | disj : BoolFilter α → BoolFilter α → BoolFilter α

/-- Semantic evaluation of a `BoolFilter`. -/
@[expose] def BoolFilter.eval {α : Type*} : BoolFilter α → α → Bool
  | .atom p, x => p x
  | .conj a b, x => a.eval x && b.eval x
  | .disj a b, x => a.eval x || b.eval x

/-- Infix boolean traversal chain `f₀ . op₁() . f₁ . ... . opₙ() . fₙ` (`main.tex:420-428`),
where `.and()` binds tighter than `.or()`. -/
inductive InfixChain (α : Type*)
  /-- Single filter `a`. -/
  | single : BoolFilter α → InfixChain α
  /-- Infix conjunction `c.and().b`. -/
  | andThen : InfixChain α → BoolFilter α → InfixChain α
  /-- Infix disjunction `c.or().b`. -/
  | orThen : InfixChain α → BoolFilter α → InfixChain α

/-- Semantic accumulator `(accOr, curAnd)` for an `InfixChain` with `.and()` binding tighter
than `.or()`. -/
@[expose] def InfixChain.evalPair {α : Type*} : InfixChain α → α → Bool × Bool
  | .single a, x => (false, a.eval x)
  | .andThen c b, x =>
    let (accOr, curAnd) := InfixChain.evalPair c x
    (accOr, curAnd && b.eval x)
  | .orThen c b, x =>
    let (accOr, curAnd) := InfixChain.evalPair c x
    (accOr || curAnd, b.eval x)

/-- Semantic evaluation of an `InfixChain`. -/
@[expose] def InfixChain.eval {α : Type*} (c : InfixChain α) (x : α) : Bool :=
  let (accOr, curAnd) := InfixChain.evalPair c x
  accOr || curAnd

/-- `ConjunctionStrategy` compilation pass: folds an infix chain into `(accOr?, curAnd)` prefix
`BoolFilter` AST respecting `.and()`-over-`.or()` precedence (`main.tex:420-428`). -/
@[expose] def conjunctionStrategyPair {α : Type*} :
    InfixChain α → Option (BoolFilter α) × BoolFilter α
  | .single a => (none, a)
  | .andThen c b =>
    let (accOr, curAnd) := conjunctionStrategyPair c
    (accOr, .conj curAnd b)
  | .orThen c b =>
    let (accOr, curAnd) := conjunctionStrategyPair c
    let accOr' := match accOr with
      | none => some curAnd
      | some prev => some (.disj prev curAnd)
    (accOr', b)

/-- `ConjunctionStrategy` rewrite pass converting an infix chain into a prefix `BoolFilter`
(`main.tex:420-428`). -/
@[expose] def conjunctionStrategy {α : Type*} (c : InfixChain α) : BoolFilter α :=
  let (accOr, curAnd) := conjunctionStrategyPair c
  match accOr with
  | none => curAnd
  | some prev => .disj prev curAnd

private theorem conjunctionStrategyPair_eval {α : Type*} (c : InfixChain α) (x : α) :
    (conjunctionStrategyPair c).1.elim false (·.eval x) = (InfixChain.evalPair c x).1 ∧
    (conjunctionStrategyPair c).2.eval x = (InfixChain.evalPair c x).2 := by
  induction c with
  | single a => exact ⟨rfl, rfl⟩
  | andThen c b ih =>
    simp only [conjunctionStrategyPair, InfixChain.evalPair, BoolFilter.eval]
    exact ⟨ih.1, congrArg (· && b.eval x) ih.2⟩
  | orThen c b ih =>
    simp only [conjunctionStrategyPair, InfixChain.evalPair]
    constructor
    · cases h : (conjunctionStrategyPair c).1 with
      | none =>
        have h1 := ih.1
        rw [h] at h1
        simp [← h1, ih.2]
      | some prev =>
        have h1 := ih.1
        rw [h] at h1
        simp [BoolFilter.eval, ← h1, ih.2]
    · trivial

/-- General semantic soundness of `ConjunctionStrategy` (`main.tex:420-428`): rewriting any
infix boolean chain `c` to prefix `conjunctionStrategy c` preserves evaluation on all inputs. -/
theorem conjunctionStrategy_sound {α : Type*} (c : InfixChain α) (x : α) :
    (conjunctionStrategy c).eval x = c.eval x := by
  have h := conjunctionStrategyPair_eval c x
  unfold conjunctionStrategy InfixChain.eval
  cases h1 : (conjunctionStrategyPair c).1 with
  | none =>
    have hfst := h.1
    rw [h1] at hfst
    simp [h1, ← hfst, h.2]
  | some prev =>
    have hfst := h.1
    rw [h1] at hfst
    simp [h1, BoolFilter.eval, ← hfst, h.2]

/-- Infix conjunction rule `a.and().b ↦ and(a, b)` (`main.tex:423`). -/
theorem conjunctionStrategy_and_sound {α : Type*} (a b : BoolFilter α) (x : α) :
    conjunctionStrategy (.andThen (.single a) b) = BoolFilter.conj a b ∧
    (conjunctionStrategy (.andThen (.single a) b)).eval x =
      (InfixChain.andThen (.single a) b).eval x :=
  ⟨rfl, conjunctionStrategy_sound (.andThen (.single a) b) x⟩

/-- Infix disjunction rule `a.or().b ↦ or(a, b)` (`main.tex:424`). -/
theorem conjunctionStrategy_or_sound {α : Type*} (a b : BoolFilter α) (x : α) :
    conjunctionStrategy (.orThen (.single a) b) = BoolFilter.disj a b ∧
    (conjunctionStrategy (.orThen (.single a) b)).eval x =
      (InfixChain.orThen (.single a) b).eval x :=
  ⟨rfl, conjunctionStrategy_sound (.orThen (.single a) b) x⟩

/-- Precedence rule `a.or().b.and().c ↦ or(a, and(b, c))` (`main.tex:425`). -/
theorem conjunctionStrategy_or_and_sound {α : Type*} (a b c : BoolFilter α) (x : α) :
    conjunctionStrategy (.andThen (.orThen (.single a) b) c) =
      BoolFilter.disj a (BoolFilter.conj b c) ∧
    (conjunctionStrategy (.andThen (.orThen (.single a) b) c)).eval x =
      (InfixChain.andThen (.orThen (.single a) b) c).eval x :=
  ⟨rfl, conjunctionStrategy_sound (.andThen (.orThen (.single a) b) c) x⟩

/-- Precedence rule `a.and().b.or().c ↦ or(and(a, b), c)` (`main.tex:426`). -/
theorem conjunctionStrategy_and_or_sound {α : Type*} (a b c : BoolFilter α) (x : α) :
    conjunctionStrategy (.orThen (.andThen (.single a) b) c) =
      BoolFilter.disj (BoolFilter.conj a b) c ∧
    (conjunctionStrategy (.orThen (.andThen (.single a) b) c)).eval x =
      (InfixChain.orThen (.andThen (.single a) b) c).eval x :=
  ⟨rfl, conjunctionStrategy_sound (.orThen (.andThen (.single a) b) c) x⟩

/-! ### IncidentToAdjacentStrategy (Optimization, `main.tex:429-435`) -/

section IncidentAdjacent

variable {V E K P : Type*} [Fintype E] [DecidableEq V]

/-- `outE().inV() ↦ out()` (`main.tex:432`): mapping outgoing edges to their destination vertex
produces the exact same multiset of vertices as direct `out()`. -/
theorem incidentToAdjacent_out_sound (G : PropertyGraph V E K P)
    [DecidablePred (· ∈ G.edges)] (v : V) :
    (outEdges G v).map G.dst = outVertices G v := rfl

/-- `bothE().otherV() ↦ both()` (`main.tex:433`): taking all incident edges and projecting to the
opposite vertex equals `both()`, even in the presence of parallel edges and self-loops. -/
theorem incidentToAdjacent_both_sound (G : PropertyGraph V E K P)
    [DecidablePred (· ∈ G.edges)] (v : V) :
    (bothEdges G v).map (otherVertex G v) = bothVertices G v := by
  unfold bothEdges bothVertices outVertices inVertices
  rw [Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun e he ↦ ?_
    simp only [outEdges, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp [otherVertex, he.2]
  · refine Multiset.map_congr rfl fun e he ↦ ?_
    simp only [inEdges, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at he
    unfold otherVertex
    by_cases hsrc : G.src e = v
    · simp [hsrc, he.2]
    · simp [hsrc]

/-! ### AdjacentToIncidentStrategy (Optimization, `main.tex:436-443`) -/

/-- `in().count() ↦ inE().count()` (`main.tex:439`). -/
theorem adjacentToIncident_in_count_sound (G : PropertyGraph V E K P)
    [DecidablePred (· ∈ G.edges)] (v : V) :
    (inVertices G v).card = (inEdges G v).card := by
  change ((inEdges G v).map G.src).card = (inEdges G v).card
  simp

/-- `where(out()) ↦ where(outE())` (`main.tex:440`): existence of an outgoing neighbor is
equivalent to existence of an outgoing edge. -/
theorem adjacentToIncident_where_out_sound (G : PropertyGraph V E K P)
    [DecidablePred (· ∈ G.edges)] (v : V) :
    outVertices G v ≠ 0 ↔ outEdges G v ≠ 0 := by
  change (outEdges G v).map G.dst ≠ 0 ↔ outEdges G v ≠ 0
  simp

/-- `and(in(), out()) ↦ and(inE(), outE())` (`main.tex:441`). -/
theorem adjacentToIncident_and_sound (G : PropertyGraph V E K P)
    [DecidablePred (· ∈ G.edges)] (v : V) :
    (inVertices G v ≠ 0 ∧ outVertices G v ≠ 0) ↔ (inEdges G v ≠ 0 ∧ outEdges G v ≠ 0) := by
  change ((inEdges G v).map G.src ≠ 0 ∧ (outEdges G v).map G.dst ≠ 0) ↔
    (inEdges G v ≠ 0 ∧ outEdges G v ≠ 0)
  simp

end IncidentAdjacent

/-! ### IdentityRemovalStrategy, FilterRankingStrategy, RangeByIsCountStrategy -/

/-- The `identity().as(lbls)` step (`main.tex:444-449`): leaves `loc`, `pc`, `bulk`, `sack`, and
`loops` unchanged while folding `as()` labels `lbls` into the most recent path entry. -/
@[expose] def identityStep {U Ψ L S : Type*} [DecidableEq L] (lbls : Finset L)
    (t : Traverser U Ψ L S) : Traverser U Ψ L S :=
  { t with
    path := match t.path.reverse with
      | [] => [(lbls, t.loc)]
      | (l₀, u₀) :: rest => rest.reverse ++ [(l₀ ∪ lbls, u₀)] }

/-- `IdentityRemovalStrategy` (label-free `a.identity().b ↦ a.b`, `main.tex:444-449`):
whenever every traverser produced by `a` has a nonempty path history (e.g. from `Traverser.init`
or `Traverser.moveTo`), removing an unlabeled `identity()` step preserves `a.b` identically. -/
theorem identityRemoval_sound {U Ψ L S τ : Type*} [DecidableEq L]
    (a : List (Traverser U Ψ L S)) (b : Traverser U Ψ L S → List τ)
    (hnonempty : ∀ t ∈ a, t.path ≠ []) :
    (a.map (identityStep ∅)).flatMap b = a.flatMap b := by
  have hid : ∀ t ∈ a, identityStep ∅ t = t := by
    intro t ht
    have hne := hnonempty t ht
    rcases hrev : t.path.reverse with _ | ⟨⟨l₀, u₀⟩, rest⟩
    · exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
    · have hpath : t.path = rest.reverse ++ [(l₀, u₀)] := by
        simpa using congrArg List.reverse hrev
      cases t
      simp only [identityStep, hrev, Finset.union_empty]
      congr 1
      exact hpath.symm
  rw [List.map_congr_left hid, List.map_id']

/-- `IdentityRemovalStrategy` (`as()`-label folding, `main.tex:444-449`):
evaluating `step` with labels `l₁` followed by `identity().as(l₂)` produces the exact same
traverser (including `loc`, `path`, and `pathLookup`) as folding `l₂` into `step.as(l₁ ∪ l₂)`. -/
theorem identityRemoval_as_fold_sound {U Ψ L S : Type*} [DecidableEq L]
    (t : Traverser U Ψ L S) (u : U) (l₁ l₂ : Finset L) (nextPc : Option Ψ) :
    identityStep l₂ (t.moveTo u l₁ nextPc) = t.moveTo u (l₁ ∪ l₂) nextPc := by
  change identityStep l₂ { t with loc := u, pc := nextPc, path := t.path ++ [(l₁, u)] } =
    { t with loc := u, pc := nextPc, path := t.path ++ [(l₁ ∪ l₂, u)] }
  simp [identityStep]

/-- `FilterRankingStrategy` (commutativity of pure filters):
`a.and(c, d).has(p) ↦ a.has(p).and(c, d)` (`main.tex:450-453`). -/
theorem filterRanking_comm_sound {α : Type*} (c d p : α → Bool) (xs : List α) :
    (xs.filter fun x ↦ c x && d x).filter p =
      (xs.filter p).filter fun x ↦ c x && d x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hc : c x <;> cases hd : d x <;> cases hp : p x <;> simp [hc, hd, hp, ih]

private theorem pairwise_lt_of_le_of_nodup {α : Type*} [LinearOrder α] {l : List α}
    (hle : l.Pairwise (· ≤ ·)) (hnodup : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnodup
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) (fun h ↦ hnodup.1 (h ▸ hb)), ih hle.2 hnodup.2⟩

private theorem pairwise_le_mergeSort {α : Type*} [LinearOrder α] (l : List α) :
    (l.mergeSort (fun a b ↦ decide (a ≤ b))).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : α ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by
      rcases le_total a b with hab | hba
      · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true hab))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true hba))) l
  exact h.imp fun hab ↦ of_decide_eq_true hab

/-- `FilterRankingStrategy` (`order().dedup() ↦ dedup().order()` on multisets, `main.tex:454`):
sorting a deduplicated list yields the same sorted list as deduplicating a sorted list. -/
theorem filterRanking_order_dedup_sound {α : Type*} [LinearOrder α] (xs : List α) :
    (xs.mergeSort (· ≤ ·)).dedup = xs.dedup.mergeSort (· ≤ ·) := by
  have h1 : ((xs.mergeSort (· ≤ ·)).dedup).Pairwise (· < ·) :=
    pairwise_lt_of_le_of_nodup ((pairwise_le_mergeSort xs).sublist (List.dedup_sublist _))
      (List.nodup_dedup _)
  have h2 : (xs.dedup.mergeSort (· ≤ ·)).Pairwise (· < ·) :=
    pairwise_lt_of_le_of_nodup (pairwise_le_mergeSort xs.dedup)
      ((List.mergeSort_perm xs.dedup _).nodup_iff.mpr (List.nodup_dedup xs))
  have hperm : (xs.mergeSort (· ≤ ·)).dedup.Perm (xs.dedup.mergeSort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) ?_).mpr fun a ↦ ?_
    · exact (List.mergeSort_perm xs.dedup _).nodup_iff.mpr (List.nodup_dedup xs)
    · rw [List.mem_dedup, (List.mergeSort_perm xs _).mem_iff,
        (List.mergeSort_perm xs.dedup _).mem_iff, List.mem_dedup]
  exact hperm.eq_of_pairwise' h1 h2

/-- `RangeByIsCountStrategy` (general form, `main.tex:457-462`): checking `count().is(n)` is
semantically identical to `limit(n + 1).count().is(n)`. -/
theorem rangeByIsCount_sound {α : Type*} (xs : List α) (n : ℕ) :
    (xs.take (n + 1)).length = n ↔ xs.length = n := by
  rw [List.length_take]
  omega

/-- `RangeByIsCountStrategy` (paper example `a.count().is(0) ↦ a.limit(1).count().is(0)`,
`main.tex:460`). -/
theorem rangeByIsCount_zero_sound {α : Type*} (xs : List α) :
    (xs.take 1).length = 0 ↔ xs.length = 0 :=
  rangeByIsCount_sound xs 0

/-- `XGraphStepStrategy`: `V().has(p₁).has(p₂) ↦ V[p₁ ∧ p₂]` (`main.tex:463-468`). -/
theorem xGraphStep_sound {V E K P : Type*} [Fintype V]
    (G : PropertyGraph V E K P) [DecidablePred (· ∈ G.vertices)]
    (p₁ p₂ : V → Bool) :
    ((allVertices G).filter (fun v ↦ p₁ v = true)).filter (fun v ↦ p₂ v = true) =
      (allVertices G).filter (fun v ↦ p₁ v = true ∧ p₂ v = true) := by
  rw [Multiset.filter_filter _ _ (allVertices G)]
  refine Multiset.filter_congr fun _ _ ↦ ?_
  exact and_comm

/-- `MatchPredicateStrategy` (hoisting a prefix-bound `has(p)` clause out of `match`,
`main.tex:469-473`): filtering the starting binding by `p` before running `match(clauses)` equals
adding the self-loop filter clause `(x, {uv | uv.1 = uv.2 ∧ p uv.1}, x)` inside `match`. -/
theorem matchPredicate_hoist_has_sound {L U : Type*} [DecidableEq L] [DecidableEq U]
    (x : L) (p : U → Prop) (clauses : List (MatchClause L U))
    (env₀ env : L → Option U)
    (hx : (env₀ x).isSome)
    (hvalid : IsValidSchedule clauses {y | (env₀ y).isSome}) :
    EvalSchedule (⟨x, {uv | uv.1 = uv.2 ∧ p uv.1}, x⟩ :: clauses) env₀ env ↔
      (∃ u, env₀ x = some u ∧ p u) ∧ EvalSchedule clauses env₀ env := by
  have hvalid' :
      IsValidSchedule (⟨x, {uv | uv.1 = uv.2 ∧ p uv.1}, x⟩ :: clauses)
        {y | (env₀ y).isSome} := by
    refine ⟨hx, ?_⟩
    have hins : insert x {y | (env₀ y).isSome} = {y | (env₀ y).isSome} :=
      Set.insert_eq_of_mem hx
    simpa [hins] using hvalid
  rw [evalSchedule_iff_matchesClauses _ env₀ env hvalid',
    evalSchedule_iff_matchesClauses _ env₀ env hvalid]
  rcases Option.isSome_iff_exists.mp hx with ⟨u₀, hu₀⟩
  constructor
  · rintro ⟨hext, hdom, hsat⟩
    obtain ⟨u, v, hu, _, huv, hpu⟩ :=
      hsat ⟨x, {uv | uv.1 = uv.2 ∧ p uv.1}, x⟩ (List.mem_cons_self ..)
    have huEq : u₀ = u := Option.some.inj ((hext x u₀ hu₀).symm.trans hu)
    refine ⟨⟨u₀, hu₀, huEq ▸ hpu⟩, hext, ?_, fun c hc ↦ hsat c (List.mem_cons_of_mem _ hc)⟩
    intro y
    rw [hdom y]
    by_cases hy : y = x
    · subst hy; simp [hu₀]
    · simp [Ne.symm hy]
  · rintro ⟨⟨u, hu, hpu⟩, hext, hdom, hsat⟩
    refine ⟨hext, ?_, ?_⟩
    · intro y
      rw [hdom y]
      by_cases hy : y = x
      · subst hy; simp [hu]
      · simp [Ne.symm hy]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨u, u, hext x u hu, hext x u hu, rfl, hpu⟩
      · exact hsat c hc

/-- `MatchPredicateStrategy` (folding trailing `where(e)` into `match(c, d)`, `main.tex:472`):
executing `match(clauses)` followed by a clause `e` equals executing `match(clauses ++ [e])`. -/
theorem matchPredicate_fold_where_sound {L U : Type*} [DecidableEq L] [DecidableEq U]
    (clauses : List (MatchClause L U)) (e : MatchClause L U) (env₀ env : L → Option U) :
    (∃ mid, EvalSchedule clauses env₀ mid ∧ FireClause e mid env) ↔
      EvalSchedule (clauses ++ [e]) env₀ env := by
  induction clauses generalizing env₀ with
  | nil =>
    constructor
    · rintro ⟨mid, hmid, hfire⟩
      subst hmid
      exact ⟨env, hfire, rfl⟩
    · rintro ⟨mid, hfire, hrest⟩
      subst hrest
      exact ⟨env₀, rfl, hfire⟩
  | cons c cs ih =>
    constructor
    · rintro ⟨mid, ⟨step₁, hfire₁, hrest⟩, hfireE⟩
      exact ⟨step₁, hfire₁, (ih step₁).mp ⟨mid, hrest, hfireE⟩⟩
    · rintro ⟨step₁, hfire₁, hrest⟩
      rcases (ih step₁).mpr hrest with ⟨mid, hcs, hfireE⟩
      exact ⟨mid, ⟨step₁, hfire₁, hcs⟩, hfireE⟩

end Strategies

end Papers.arxiv_1508_03843

end
