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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_1508_03843.Language

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Filter

/-!
# Distributed BSP Execution, Lossless Bulking, and Lattice Path Growth

This module formalizes Section 5 of Marko A. Rodriguez, *The Gremlin Graph Traversal Machine and
Language* (`arXiv:1508.03843v1`, `main.tex:491-519`):

* Vertex partitioning and bulk synchronous parallel (BSP) execution (`main.tex:493-496`),
  proving that distributed step-and-route execution produces the exact same global traverser
  multiset as single-machine breadth-first evaluation.
* Bulking equivalence `[t]` (`main.tex:502-511`) and the `barrier(T)` operator (`main.tex:512-518`),
  proving lossless compression (`resultMultiset_barrier`, `weightedKeyMultiset_barrier`),
  cardinality bounds (`length_barrier_le_card`, `length_barrier_le_card_loc`), idempotence
  (`barrier_idempotent`), and step commutation.
* Exponential path growth on an `n × n`-edge directed lattice (`main.tex:497-501`), proving the
  exact binomial bulk formula `Nat.choose (2 * n) n` (giving `137846528820` at `n = 20` on
  `Fin 21 × Fin 21` with `|V| = 441`) together with the boundary note on the `20 × 20`-vertex
  grid (`Fin 20 × Fin 20`, `|V| = 400`, where `times(40)` yields `0` traversers and `times(38)`
  yields `Nat.choose 38 19 = 35345263800`).
-/

public section

namespace Papers.arxiv_1508_03843

/-! ## Section 5.1: Vertex Partitioning and BSP Synchronous Execution -/

section BSP

variable {M U Ψ L S : Type*}

/-- Route a multiset of traversers to machines according to vertex partition `part : U → M`
(`main.tex:495`). -/
@[expose] def routeToMachines [DecidableEq M] (part : U → M)
    (T : Multiset (Traverser U Ψ L S)) (m : M) : Multiset (Traverser U Ψ L S) :=
  T.filter fun t ↦ part t.loc = m

/-- One BSP superstep (`main.tex:493-496`): every machine executes `step` locally on its
resident traversers and routes emitted traversers to their target partitions. -/
@[expose] def bspRound [Fintype M] [DecidableEq M] (part : U → M)
    (step : Traverser U Ψ L S → Multiset (Traverser U Ψ L S))
    (state : M → Multiset (Traverser U Ψ L S)) (m : M) : Multiset (Traverser U Ψ L S) :=
  ∑ m' : M, routeToMachines part ((state m').bind step) m

/-- Aggregate all traversers across every partition machine into a single global multiset. -/
@[expose] def aggregatePartitions [Fintype M]
    (state : M → Multiset (Traverser U Ψ L S)) : Multiset (Traverser U Ψ L S) :=
  ∑ m : M, state m

private theorem sum_routeToMachines [Fintype M] [DecidableEq M] (part : U → M)
    (T : Multiset (Traverser U Ψ L S)) :
    ∑ m : M, routeToMachines part T m = T := by
  classical
  induction T using Multiset.induction_on with
  | empty => simp [routeToMachines]
  | cons t ts ih =>
    simp only [routeToMachines, Multiset.filter_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp

/-- Initial routing into partitions preserves the global traverser multiset (`main.tex:495`). -/
theorem aggregatePartitions_routeToMachines [Fintype M] [DecidableEq M] (part : U → M)
    (T : Multiset (Traverser U Ψ L S)) :
    aggregatePartitions (routeToMachines part T) = T :=
  sum_routeToMachines part T

/-- Exact BSP equivalence (`main.tex:493-496`): one synchronous distributed superstep over any
vertex partition produces the exact same global traverser multiset as single-machine breadth-first
execution. -/
theorem aggregatePartitions_bspRound [Fintype M] [DecidableEq M] (part : U → M)
    (step : Traverser U Ψ L S → Multiset (Traverser U Ψ L S))
    (state : M → Multiset (Traverser U Ψ L S)) :
    aggregatePartitions (bspRound part step state) = (aggregatePartitions state).bind step := by
  unfold aggregatePartitions bspRound
  rw [Finset.sum_comm]
  simp only [sum_routeToMachines part]
  change (∑ m : M, (state m).bind step) = (∑ m : M, state m).bind step
  induction (Finset.univ : Finset M) using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm, Multiset.add_bind, ih]

/-- Multi-round BSP equivalence: iterating `k` distributed BSP supersteps matches `k`
single-machine breadth-first steps on the aggregate multiset. -/
theorem aggregatePartitions_bspRound_iterate [Fintype M] [DecidableEq M] (part : U → M)
    (step : Traverser U Ψ L S → Multiset (Traverser U Ψ L S))
    (T : Multiset (Traverser U Ψ L S)) (k : ℕ) :
    aggregatePartitions ((bspRound part step)^[k] (routeToMachines part T)) =
      (fun X ↦ X.bind step)^[k] T := by
  induction k with
  | zero => simp [aggregatePartitions_routeToMachines]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      aggregatePartitions_bspRound part step, ih]

end BSP

/-! ## Section 5.2: Bulking Equivalence `[t]` and Lossless `barrier(T)` Compression -/

section Bulking

variable {U Ψ L S : Type*}

/-- The 5 non-bulk components `(μ, ψ, Δ, ς, ι)` identifying a traverser's bulking equivalence
class `[t]` (`main.tex:502-510`). -/
@[ext]
structure TraverserKey (U Ψ L S : Type*) where
  /-- Location `μ(t)`. -/
  loc : U
  /-- Program counter `ψ(t)`. -/
  pc : Option Ψ
  /-- Labeled path `Δ(t)`. -/
  path : List (Finset L × U)
  /-- Sack `ς(t)`. -/
  sack : S
  /-- Loop counter `ι(t)`. -/
  loops : ℕ
deriving DecidableEq

/-- Project a traverser to its 5 non-bulk components `(μ, ψ, Δ, ς, ι)`. -/
@[expose] def Traverser.key (t : Traverser U Ψ L S) : TraverserKey U Ψ L S where
  loc := t.loc
  pc := t.pc
  path := t.path
  sack := t.sack
  loops := t.loops

/-- Reconstruct a traverser from its key and a positive bulk `b : ℕ+`. -/
@[expose] def TraverserKey.withBulk (k : TraverserKey U Ψ L S) (b : ℕ+) : Traverser U Ψ L S where
  loc := k.loc
  pc := k.pc
  path := k.path
  bulk := b
  sack := k.sack
  loops := k.loops

/-- Bulking equivalence relation on traversers (`main.tex:504-509`): two traversers belong to the
same class `[t]` iff they agree on `μ`, `ψ`, `Δ`, `ς`, and `ι`. -/
@[expose] def traverserEquiv (t₁ t₂ : Traverser U Ψ L S) : Prop :=
  t₁.key = t₂.key

/-- Component-wise characterization of bulking equivalence (`main.tex:504-509`). -/
theorem traverserEquiv_iff (t₁ t₂ : Traverser U Ψ L S) :
    traverserEquiv t₁ t₂ ↔
      t₁.loc = t₂.loc ∧ t₁.pc = t₂.pc ∧ t₁.path = t₂.path ∧
        t₁.sack = t₂.sack ∧ t₁.loops = t₂.loops := by
  simp only [traverserEquiv, TraverserKey.ext_iff, Traverser.key]

/-- Bulking equivalence is an `Equivalence` relation on traversers. -/
theorem traverserEquiv_equivalence :
    Equivalence (traverserEquiv (U := U) (Ψ := Ψ) (L := L) (S := S)) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Full 5-tuple multiset `⨄_t β(t) · {key(t)}` recording every logical traverser's complete
non-bulk state with multiplicity `β(t)`. -/
@[expose] def weightedKeyMultiset (T : List (Traverser U Ψ L S)) :
    Multiset (TraverserKey U Ψ L S) :=
  (T.map fun t ↦ Multiset.replicate t.bulk.val t.key).sum

@[simp]
theorem weightedKeyMultiset_nil :
    weightedKeyMultiset ([] : List (Traverser U Ψ L S)) = 0 := rfl

@[simp]
theorem weightedKeyMultiset_cons (t : Traverser U Ψ L S) (T : List (Traverser U Ψ L S)) :
    weightedKeyMultiset (t :: T) =
      Multiset.replicate t.bulk.val t.key + weightedKeyMultiset T := by
  cases t
  simp [weightedKeyMultiset]

@[simp]
theorem weightedKeyMultiset_append (T₁ T₂ : List (Traverser U Ψ L S)) :
    weightedKeyMultiset (T₁ ++ T₂) = weightedKeyMultiset T₁ + weightedKeyMultiset T₂ := by
  induction T₁ with
  | nil => simp
  | cons t ts ih => simp only [List.cons_append, weightedKeyMultiset_cons, ih, Multiset.add_assoc]

/-- Projecting `weightedKeyMultiset` to `loc` recovers `resultMultiset`. -/
theorem map_loc_weightedKeyMultiset (T : List (Traverser U Ψ L S)) :
    (weightedKeyMultiset T).map TraverserKey.loc = resultMultiset T := by
  induction T with
  | nil => simp
  | cons t ts ih =>
    simp only [weightedKeyMultiset_cons, resultMultiset_cons, Multiset.map_add,
      Multiset.map_replicate, ih]
    rfl

/-- Add `t.bulk` to the existing representative in `acc` with the same key as `t`. -/
@[expose] def addBulkToKey [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (t : Traverser U Ψ L S) : List (Traverser U Ψ L S) → List (Traverser U Ψ L S)
  | [] => []
  | x :: xs =>
    if x.key = t.key then
      { x with bulk := x.bulk + t.bulk } :: xs
    else
      x :: addBulkToKey t xs

/-- Merge `t` into a bulked list `acc`, preserving uniqueness of keys and summing bulks within
each equivalence class. -/
@[expose] def insertBulked [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (t : Traverser U Ψ L S) (acc : List (Traverser U Ψ L S)) : List (Traverser U Ψ L S) :=
  if t.key ∈ acc.map Traverser.key then
    addBulkToKey t acc
  else
    t :: acc

/-- The Gremlin `barrier(T)` bulking operator (`main.tex:512-518`): collapses each equivalence
class `[t]` into a single traverser whose bulk is the sum of bulks in `[t]`. -/
@[expose] def barrier [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) : List (Traverser U Ψ L S) :=
  T.foldr insertBulked []

private theorem map_key_addBulkToKey [DecidableEq U] [DecidableEq Ψ] [DecidableEq L]
    [DecidableEq S] (t : Traverser U Ψ L S) (acc : List (Traverser U Ψ L S)) :
    (addBulkToKey t acc).map Traverser.key = acc.map Traverser.key := by
  induction acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [addBulkToKey]
    split_ifs with h
    · simp [Traverser.key]
    · simp [ih]

private theorem weightedKeyMultiset_addBulkToKey [DecidableEq U] [DecidableEq Ψ] [DecidableEq L]
    [DecidableEq S] (t : Traverser U Ψ L S) (acc : List (Traverser U Ψ L S))
    (hmem : t.key ∈ acc.map Traverser.key) :
    weightedKeyMultiset (addBulkToKey t acc) =
      Multiset.replicate t.bulk.val t.key + weightedKeyMultiset acc := by
  induction acc with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [addBulkToKey]
    split_ifs with h
    · have hkey : ({ x with bulk := x.bulk + t.bulk } : Traverser U Ψ L S).key = x.key := rfl
      simp only [weightedKeyMultiset_cons, hkey, h, PNat.add_coe, Multiset.replicate_add]
      rw [Multiset.add_comm (Multiset.replicate x.bulk.val t.key), Multiset.add_assoc]
    · have hmem' : t.key ∈ xs.map Traverser.key := by
        simp only [List.map_cons, List.mem_cons] at hmem
        exact hmem.resolve_left (Ne.symm h)
      simp only [weightedKeyMultiset_cons, ih hmem']
      rw [← Multiset.add_assoc, Multiset.add_comm (Multiset.replicate x.bulk.val x.key),
        Multiset.add_assoc]

private theorem weightedKeyMultiset_insertBulked [DecidableEq U] [DecidableEq Ψ] [DecidableEq L]
    [DecidableEq S] (t : Traverser U Ψ L S) (acc : List (Traverser U Ψ L S)) :
    weightedKeyMultiset (insertBulked t acc) =
      Multiset.replicate t.bulk.val t.key + weightedKeyMultiset acc := by
  unfold insertBulked
  split_ifs with h
  · exact weightedKeyMultiset_addBulkToKey t acc h
  · simp

private theorem nodup_map_key_insertBulked [DecidableEq U] [DecidableEq Ψ] [DecidableEq L]
    [DecidableEq S] (t : Traverser U Ψ L S) {acc : List (Traverser U Ψ L S)}
    (hnd : (acc.map Traverser.key).Nodup) :
    ((insertBulked t acc).map Traverser.key).Nodup := by
  unfold insertBulked
  split_ifs with h
  · rwa [map_key_addBulkToKey]
  · simp [h, hnd]

/-- `barrier(T)` contains at most one representative per bulking equivalence class
(`|[t'']| = 1`, `main.tex:511`). -/
theorem barrier_nodup_keys [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) :
    ((barrier T).map Traverser.key).Nodup := by
  induction T with
  | nil => simp [barrier]
  | cons t ts ih => exact nodup_map_key_insertBulked t ih

/-- Lossless compression of full traverser state (`main.tex:501-518`): `barrier(T)` preserves
the exact bulk-weighted multiset of 5-tuples `(μ, ψ, Δ, ς, ι)`. -/
theorem weightedKeyMultiset_barrier [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) :
    weightedKeyMultiset (barrier T) = weightedKeyMultiset T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [barrier, List.foldr_cons] at ih ⊢
    rw [weightedKeyMultiset_insertBulked, ih, weightedKeyMultiset_cons]

/-- Lossless compression of location multisets (`main.tex:501-518`): `barrier(T)` preserves the
result multiset `⨄ μ(t)` identically. -/
theorem resultMultiset_barrier [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) :
    resultMultiset (barrier T) = resultMultiset T := by
  rw [← map_loc_weightedKeyMultiset, weightedKeyMultiset_barrier, map_loc_weightedKeyMultiset]

/-- `barrier(T)` preserves the total logical traverser count `∑ β(t)` (`main.tex:128,511`). -/
theorem totalBulk_barrier [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) :
    totalBulk (barrier T) = totalBulk T := by
  rw [← card_resultMultiset, resultMultiset_barrier, card_resultMultiset]

/-- `barrier(T)` is the identity on any list whose keys are already pairwise distinct. -/
theorem barrier_eq_self_of_nodup [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    {T : List (Traverser U Ψ L S)} (hnd : (T.map Traverser.key).Nodup) :
    barrier T = T := by
  induction T with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [barrier, List.foldr_cons] at ih ⊢
    rw [ih hnd.2]
    simp [insertBulked, hnd.1]

/-- Idempotence of `barrier`: applying `barrier` twice yields the exact same traverser list. -/
theorem barrier_idempotent [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) :
    barrier (barrier T) = barrier T :=
  barrier_eq_self_of_nodup (barrier_nodup_keys T)

private theorem count_weightedKeyMultiset_pos_of_mem [DecidableEq U] [DecidableEq Ψ]
    [DecidableEq L] [DecidableEq S] {L' : List (Traverser U Ψ L S)} {k : TraverserKey U Ψ L S}
    (hk : k ∈ L'.map Traverser.key) :
    0 < (weightedKeyMultiset L').count k := by
  induction L' with
  | nil => simp at hk
  | cons x xs ih =>
    rw [weightedKeyMultiset_cons, Multiset.count_add]
    rcases List.mem_cons.mp hk with rfl | hmem
    · rw [Multiset.count_replicate_self]
      exact Nat.add_pos_left x.bulk.pos _
    · exact Nat.add_pos_right _ (ih hmem)

private theorem mem_map_key_of_count_weightedKeyMultiset_pos [DecidableEq U] [DecidableEq Ψ]
    [DecidableEq L] [DecidableEq S] {L' : List (Traverser U Ψ L S)} {k : TraverserKey U Ψ L S}
    (hpos : 0 < (weightedKeyMultiset L').count k) :
    k ∈ L'.map Traverser.key := by
  induction L' with
  | nil => simp at hpos
  | cons x xs ih =>
    rw [weightedKeyMultiset_cons, Multiset.count_add] at hpos
    by_cases hx : x.key = k
    · rw [← hx]; exact List.mem_cons_self ..
    · have hzero : Multiset.count k (Multiset.replicate x.bulk.val x.key) = 0 := by
        simp [Multiset.count_replicate, hx]
      rw [hzero, zero_add] at hpos
      exact List.mem_cons_of_mem _ (ih hpos)

/-- Exact bulked traverser set size: `|barrier(T)|` equals the number of distinct traverser keys
appearing in `T`. -/
theorem length_barrier_eq_card_keys [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    (T : List (Traverser U Ψ L S)) :
    (barrier T).length = (T.map Traverser.key).toFinset.card := by
  have hnd := barrier_nodup_keys T
  have hlen : ((barrier T).map Traverser.key).length = (barrier T).length := List.length_map _
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext k
  simp only [List.mem_toFinset]
  constructor
  · intro hk
    have hpos := count_weightedKeyMultiset_pos_of_mem hk
    rw [weightedKeyMultiset_barrier] at hpos
    exact mem_map_key_of_count_weightedKeyMultiset_pos hpos
  · intro hk
    have hpos := count_weightedKeyMultiset_pos_of_mem hk
    rw [← weightedKeyMultiset_barrier] at hpos
    exact mem_map_key_of_count_weightedKeyMultiset_pos hpos

/-- Upper bound on bulked traverser set size: whenever every traverser's key belongs to a finite
set `K`, `|barrier(T)| ≤ |K|`. -/
theorem length_barrier_le_card [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    {T : List (Traverser U Ψ L S)} {K : Finset (TraverserKey U Ψ L S)}
    (hK : ∀ t ∈ T, t.key ∈ K) :
    (barrier T).length ≤ K.card := by
  rw [length_barrier_eq_card_keys]
  apply Finset.card_le_card
  intro k hk
  rw [List.mem_toFinset, List.mem_map] at hk
  rcases hk with ⟨t, ht, rfl⟩
  exact hK t ht

/-- Location-only cardinality bound (`main.tex:501`): when all traversers share the same
`(pc, path, sack, loops)` (e.g. path-free breadth-first execution at a fixed step), `|barrier(T)|`
is bounded above by `|U|`. -/
theorem length_barrier_le_card_loc [DecidableEq U] [DecidableEq Ψ] [DecidableEq L] [DecidableEq S]
    [Fintype U] {T : List (Traverser U Ψ L S)} {pc₀ : Option Ψ} {path₀ : List (Finset L × U)}
    {sack₀ : S} {loops₀ : ℕ}
    (hconst : ∀ t ∈ T, t.pc = pc₀ ∧ t.path = path₀ ∧ t.sack = sack₀ ∧ t.loops = loops₀) :
    (barrier T).length ≤ Fintype.card U := by
  have hmem_key : ∀ k ∈ (barrier T).map Traverser.key, k ∈ T.map Traverser.key := by
    intro k hk
    have hpos := count_weightedKeyMultiset_pos_of_mem hk
    rw [weightedKeyMultiset_barrier] at hpos
    exact mem_map_key_of_count_weightedKeyMultiset_pos hpos
  have hconstB :
      ∀ t ∈ barrier T, t.pc = pc₀ ∧ t.path = path₀ ∧ t.sack = sack₀ ∧ t.loops = loops₀ := by
    intro t ht
    have hk : t.key ∈ T.map Traverser.key := hmem_key t.key (List.mem_map_of_mem ht)
    rw [List.mem_map] at hk
    rcases hk with ⟨t', ht', heq⟩
    have hc := hconst t' ht'
    have hproj := (traverserEquiv_iff t' t).mp heq
    exact ⟨hproj.2.1.symm.trans hc.1, hproj.2.2.1.symm.trans hc.2.1,
      hproj.2.2.2.1.symm.trans hc.2.2.1, hproj.2.2.2.2.symm.trans hc.2.2.2⟩
  have hndLoc : ((barrier T).map Traverser.loc).Nodup := by
    have hnd := barrier_nodup_keys T
    have hndB : (barrier T).Nodup := List.Nodup.of_map _ hnd
    rw [List.nodup_map_iff_inj_on hndB] at hnd ⊢
    intro t₁ ht₁ t₂ ht₂ hloc
    apply hnd t₁ ht₁ t₂ ht₂
    have hc₁ := hconstB t₁ ht₁
    have hc₂ := hconstB t₂ ht₂
    exact (traverserEquiv_iff t₁ t₂).mpr
      ⟨hloc, hc₁.1.trans hc₂.1.symm, hc₁.2.1.trans hc₂.2.1.symm,
        hc₁.2.2.1.trans hc₂.2.2.1.symm, hc₁.2.2.2.trans hc₂.2.2.2.symm⟩
  have hlen : ((barrier T).map Traverser.loc).length = (barrier T).length := List.length_map _
  rw [← hlen]
  exact hndLoc.length_le_card

/-- Lifting a key-level transition `f : TraverserKey → List TraverserKey` to traversers while
preserving bulk multiplicity `β(t)`. -/
@[expose] def liftKeyStep (f : TraverserKey U Ψ L S → List (TraverserKey U Ψ L S))
    (T : List (Traverser U Ψ L S)) : List (Traverser U Ψ L S) :=
  T.flatMap fun t ↦ (f t.key).map fun k' ↦ k'.withBulk t.bulk

private theorem weightedKeyMultiset_map_withBulk (ks : List (TraverserKey U Ψ L S)) (b : ℕ+) :
    weightedKeyMultiset (ks.map fun k ↦ k.withBulk b) =
      b.val • (ks : Multiset _) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, weightedKeyMultiset_cons, ih]
    change Multiset.replicate b.val k + b.val • (ks : Multiset _) =
      b.val • (k ::ₘ (ks : Multiset _))
    rw [← Multiset.singleton_add, smul_add, Multiset.nsmul_singleton]

private theorem bind_replicate {α β : Type*} (n : ℕ) (a : α) (f : α → Multiset β) :
    (Multiset.replicate n a).bind f = n • f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul']

private theorem weightedKeyMultiset_liftKeyStep
    (f : TraverserKey U Ψ L S → List (TraverserKey U Ψ L S))
    (T : List (Traverser U Ψ L S)) :
    weightedKeyMultiset (liftKeyStep f T) =
      (weightedKeyMultiset T).bind fun k ↦ (f k : Multiset _) := by
  induction T with
  | nil => simp [liftKeyStep]
  | cons t ts ih =>
    simp only [liftKeyStep, List.flatMap_cons, weightedKeyMultiset_append,
      weightedKeyMultiset_cons, Multiset.add_bind] at ih ⊢
    rw [ih, weightedKeyMultiset_map_withBulk, bind_replicate]

/-- Interleaving `barrier` before a bulk-preserving traversal step yields the exact same
result multiset (`main.tex:511-518`). -/
theorem resultMultiset_liftKeyStep_barrier [DecidableEq U] [DecidableEq Ψ] [DecidableEq L]
    [DecidableEq S] (f : TraverserKey U Ψ L S → List (TraverserKey U Ψ L S))
    (T : List (Traverser U Ψ L S)) :
    resultMultiset (liftKeyStep f (barrier T)) = resultMultiset (liftKeyStep f T) := by
  rw [← map_loc_weightedKeyMultiset, ← map_loc_weightedKeyMultiset,
    weightedKeyMultiset_liftKeyStep, weightedKeyMultiset_liftKeyStep,
    weightedKeyMultiset_barrier]

end Bulking

/-! ## Section 5.3: Exponential Path Growth on an `n × n` Directed Lattice (`main.tex:497-501`) -/

section Lattice

/-- Edge identifiers for the `n × n`-cell directed lattice on `Fin (n + 1) × Fin (n + 1)`:
`false` denotes a rightward edge `(i, j) → (i + 1, j)` (when `i < n`), and `true` denotes a
downward edge `(i, j) → (i, j + 1)` (when `j < n`). -/
abbrev LatticeVertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- The `n × n`-cell directed lattice `PropertyGraph` (`(n + 1) × (n + 1)` vertices with one
rightward edge and one downward edge from each non-boundary vertex, `main.tex:497-501`). -/
@[expose] def cellLattice (n : ℕ) :
    PropertyGraph (LatticeVertex n) (LatticeVertex n × Bool) Unit Unit where
  vertices := Set.univ
  edges := {e | (e.2 = false ∧ e.1.1.val < n) ∨ (e.2 = true ∧ e.1.2.val < n)}
  src e := e.1
  dst e :=
    if h : e.2 = false ∧ e.1.1.val < n then
      (⟨e.1.1.val + 1, Nat.succ_lt_succ h.2⟩, e.1.2)
    else if h' : e.2 = true ∧ e.1.2.val < n then
      (e.1.1, ⟨e.1.2.val + 1, Nat.succ_lt_succ h'.2⟩)
    else
      e.1
  src_mem _ _ := trivial
  dst_mem _ _ := trivial
  prop _ _ := none

/-- Decidable edge membership for `cellLattice n`. -/
instance instDecidablePredCellLatticeEdges (n : ℕ) :
    DecidablePred (· ∈ (cellLattice n).edges) := fun e ↦ by
  unfold cellLattice
  dsimp only [Set.mem_ofPred_eq]
  infer_instance

/-- Initial bulk vector placing a single traverser of bulk `1` at the top-left corner `(0, 0)`. -/
@[expose] def topLeftBulk (n : ℕ) : LatticeVertex n → ℕ :=
  fun v ↦ if v = (0, 0) then 1 else 0

private theorem cellLattice_outVertices_count (n : ℕ) (u v : LatticeVertex n) :
    (outVertices (cellLattice n) u).count v =
      (if u.1.val + 1 = v.1.val ∧ u.2 = v.2 then 1 else 0) +
      (if u.1 = v.1 ∧ u.2.val + 1 = v.2.val then 1 else 0) := by
  rw [count_outVertices]
  have hsub :
      (Finset.univ.filter fun e : LatticeVertex n × Bool ↦
          (e ∈ (cellLattice n).edges ∧ (cellLattice n).src e = u) ∧ v = (cellLattice n).dst e) =
      (if u.1.val + 1 = v.1.val ∧ u.2 = v.2 then {(u, false)} else ∅) ∪
      (if u.1 = v.1 ∧ u.2.val + 1 = v.2.val then {(u, true)} else ∅) := by
    ext ⟨w, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases b with
    | false =>
      constructor
      · rintro ⟨⟨hedge, hw⟩, hdst⟩
        change w = u at hw
        subst hw
        have hlt : w.1.val < n := by
          simp only [cellLattice, Set.mem_ofPred_eq, Bool.false_eq_true, false_and, or_false,
            true_and] at hedge
          exact hedge
        have hv : v = (⟨w.1.val + 1, Nat.succ_lt_succ hlt⟩, w.2) := by
          simpa [cellLattice, hlt] using hdst
        have hcond : w.1.val + 1 = v.1.val ∧ w.2 = v.2 := by
          rw [hv]; exact ⟨rfl, rfl⟩
        exact Or.inl (by simp [hcond])
      · intro hmem
        rcases hmem with hL | hR
        · split_ifs at hL with hcond
          · simp only [Finset.mem_singleton, Prod.mk.injEq, and_true] at hL
            subst hL
            have hlt : w.1.val < n := by omega
            refine ⟨⟨Or.inl ⟨rfl, hlt⟩, rfl⟩, ?_⟩
            have hdst : (cellLattice n).dst (w, false) =
                (⟨w.1.val + 1, Nat.succ_lt_succ hlt⟩, w.2) := by
              simp [cellLattice, hlt]
            rw [hdst]
            exact Prod.ext (Fin.ext hcond.1.symm) hcond.2.symm
          · simp at hL
        · split_ifs at hR <;> simp at hR
    | true =>
      constructor
      · rintro ⟨⟨hedge, hw⟩, hdst⟩
        change w = u at hw
        subst hw
        have hlt : w.2.val < n := by
          simp only [cellLattice, Set.mem_ofPred_eq, Bool.true_eq_false, false_and, false_or,
            true_and] at hedge
          exact hedge
        have hv : v = (w.1, ⟨w.2.val + 1, Nat.succ_lt_succ hlt⟩) := by
          simpa [cellLattice, hlt] using hdst
        have hcond : w.1 = v.1 ∧ w.2.val + 1 = v.2.val := by
          rw [hv]; exact ⟨rfl, rfl⟩
        exact Or.inr (by simp [hcond])
      · intro hmem
        rcases hmem with hL | hR
        · split_ifs at hL <;> simp at hL
        · split_ifs at hR with hcond
          · simp only [Finset.mem_singleton, Prod.mk.injEq, and_true] at hR
            subst hR
            have hlt : w.2.val < n := by omega
            refine ⟨⟨Or.inr ⟨rfl, hlt⟩, rfl⟩, ?_⟩
            have hdst : (cellLattice n).dst (w, true) =
                (w.1, ⟨w.2.val + 1, Nat.succ_lt_succ hlt⟩) := by
              simp [cellLattice, hlt]
            rw [hdst]
            exact Prod.ext hcond.1.symm (Fin.ext hcond.2.symm)
          · simp at hR
  rw [hsub, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro e heL heR
    split_ifs at heL heR <;> simp_all

/-- Exact Pascal-triangle bulk distribution on the `n × n`-cell lattice: after `k` iterations of
`out()` from `(0, 0)`, the total bulk at vertex `(i, j)` equals `Nat.choose k i` when `i + j = k`
and `0` otherwise (`main.tex:497-501`). -/
theorem cellLattice_outStepBulk_eq_choose (n k : ℕ) (v : LatticeVertex n) :
    (outStepBulk (cellLattice n))^[k] (topLeftBulk n) v =
      if v.1.val + v.2.val = k then Nat.choose k v.1.val else 0 := by
  induction k generalizing v with
  | zero =>
    simp only [Function.iterate_zero_apply, topLeftBulk]
    rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    by_cases h0 : (⟨i, hi⟩, ⟨j, hj⟩) = ((0 : Fin (n + 1)), (0 : Fin (n + 1)))
    · rcases Prod.mk.inj h0 with ⟨hi0, hj0⟩
      have hi' : i = 0 := congrArg Fin.val hi0
      have hj' : j = 0 := congrArg Fin.val hj0
      subst hi'; subst hj'
      simp
    · have hne : i + j ≠ 0 := by
        intro hsum
        have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        exact h0 (Prod.ext (Fin.ext hi0) (Fin.ext hj0))
      simp only [h0, ↓reduceIte, hne]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ∑ u : LatticeVertex n,
        (outStepBulk (cellLattice n))^[k] (topLeftBulk n) u *
          (outVertices (cellLattice n) u).count v = _
    simp_rw [ih, cellLattice_outVertices_count]
    have hsplit :
        (∑ u : LatticeVertex n,
          (if u.1.val + u.2.val = k then k.choose u.1.val else 0) *
            ((if u.1.val + 1 = v.1.val ∧ u.2 = v.2 then 1 else 0) +
              (if u.1 = v.1 ∧ u.2.val + 1 = v.2.val then 1 else 0))) =
        (∑ u : LatticeVertex n,
          if u.1.val + 1 = v.1.val ∧ u.2 = v.2 then
            (if u.1.val + u.2.val = k then k.choose u.1.val else 0)
          else 0) +
        (∑ u : LatticeVertex n,
          if u.1 = v.1 ∧ u.2.val + 1 = v.2.val then
            (if u.1.val + u.2.val = k then k.choose u.1.val else 0)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [mul_add]
      congr 1 <;> split_ifs <;> simp
    rw [hsplit]
    rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hleft :
        (∑ u : LatticeVertex n,
          if u.1.val + 1 = i ∧ u.2 = ⟨j, hj⟩ then
            (if u.1.val + u.2.val = k then k.choose u.1.val else 0)
          else 0) =
        if 0 < i ∧ i + j = k + 1 then k.choose (i - 1) else 0 := by
      by_cases hi0 : 0 < i
      · let u₀ : LatticeVertex n := (⟨i - 1, by omega⟩, ⟨j, hj⟩)
        rw [Finset.sum_eq_single u₀]
        · have hu1 : u₀.1.val + 1 = i := by dsimp [u₀]; omega
          have hsum : (u₀.1.val + u₀.2.val = k) ↔ (i + j = k + 1) := by dsimp [u₀]; omega
          simp [hu1, hi0, hsum, u₀]
        · intro u _ hne
          have hnot : ¬ (u.1.val + 1 = i ∧ u.2 = ⟨j, hj⟩) := by
            rintro ⟨h1, h2⟩
            apply hne
            exact Prod.ext (Fin.ext (by dsimp [u₀]; omega)) h2
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
      · have hiEq : i = 0 := by omega
        subst hiEq
        simp
    have hup :
        (∑ u : LatticeVertex n,
          if u.1 = ⟨i, hi⟩ ∧ u.2.val + 1 = j then
            (if u.1.val + u.2.val = k then k.choose u.1.val else 0)
          else 0) =
        if 0 < j ∧ i + j = k + 1 then k.choose i else 0 := by
      by_cases hj0 : 0 < j
      · let u₀ : LatticeVertex n := (⟨i, hi⟩, ⟨j - 1, by omega⟩)
        rw [Finset.sum_eq_single u₀]
        · have hu2 : u₀.2.val + 1 = j := by dsimp [u₀]; omega
          have hsum : (u₀.1.val + u₀.2.val = k) ↔ (i + j = k + 1) := by dsimp [u₀]; omega
          simp [hu2, hj0, hsum, u₀]
        · intro u _ hne
          have hnot : ¬ (u.1 = ⟨i, hi⟩ ∧ u.2.val + 1 = j) := by
            rintro ⟨h1, h2⟩
            apply hne
            exact Prod.ext h1 (Fin.ext (by dsimp [u₀]; omega))
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ u₀) hnot
      · have hjEq : j = 0 := by omega
        subst hjEq
        simp
    rw [hleft, hup]
    by_cases hsum : i + j = k + 1
    · simp only [hsum, ↓reduceIte, and_true]
      cases i with
      | zero =>
        have hjpos : 0 < j := by omega
        simp [hjpos]
      | succ i' =>
        cases j with
        | zero =>
          have hk : i' = k := by omega
          subst hk
          simp
        | succ j' =>
          simp [Nat.choose_succ_succ]
    · simp [hsum]

/-- Bottom-right corner vertex `(n, n)` of `cellLattice n`. -/
@[expose] def bottomRight (n : ℕ) : LatticeVertex n :=
  (⟨n, Nat.lt_succ_self n⟩, ⟨n, Nat.lt_succ_self n⟩)

/-- Exact exponential path count on an `n × n`-cell lattice (`main.tex:501`): after `2 * n`
steps from `(0, 0)`, the bottom-right corner `(n, n)` has bulk `Nat.choose (2 * n) n`, and every
other vertex has bulk `0`. -/
theorem cellLattice_times_two_mul_bottomRight (n : ℕ) :
    (outStepBulk (cellLattice n))^[2 * n] (topLeftBulk n) (bottomRight n) =
      Nat.choose (2 * n) n ∧
    ∀ v : LatticeVertex n, v ≠ bottomRight n →
      (outStepBulk (cellLattice n))^[2 * n] (topLeftBulk n) v = 0 := by
  constructor
  · rw [cellLattice_outStepBulk_eq_choose]
    simp [bottomRight, two_mul]
  · intro v hv
    rw [cellLattice_outStepBulk_eq_choose]
    have hne : v.1.val + v.2.val ≠ 2 * n := by
      intro hsum
      apply hv
      have h1 : v.1.val = n := by omega
      have h2 : v.2.val = n := by omega
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    simp [hne]

/-- Exact numerical verification for the `20 × 20`-cell lattice (`main.tex:499-501`):
`times(40)` produces bulk `Nat.choose 40 20 = 137846528820` at `(20, 20)` on `441` vertices. -/
theorem lattice20_bulk_exact :
    (outStepBulk (cellLattice 20))^[40] (topLeftBulk 20) (bottomRight 20) = 137846528820 ∧
    Fintype.card (LatticeVertex 20) = 441 := by
  constructor
  · have h := (cellLattice_times_two_mul_bottomRight 20).1
    have hval : Nat.choose 40 20 = 137846528820 := by
      rw [Nat.choose_eq_factorial_div_factorial (by omega)]
      decide
    exact h.trans hval
  · simp [LatticeVertex]

/-- Boundary note for `main.tex:497-501` (`|V| = 400` vs `times(40)`): on a `20 × 20`-vertex
lattice (`cellLattice 19`, having `|V| = 400` vertices), every path has length at most `38`, so
`times(40)` yields bulk `0` at every vertex, while `times(38)` yields `Nat.choose 38 19 =
35345263800` at the bottom-right vertex `(19, 19)`. -/
theorem vertexLattice20_times40_empty :
    Fintype.card (LatticeVertex 19) = 400 ∧
    (∀ v : LatticeVertex 19,
      (outStepBulk (cellLattice 19))^[40] (topLeftBulk 19) v = 0) ∧
    (outStepBulk (cellLattice 19))^[38] (topLeftBulk 19) (bottomRight 19) = 35345263800 := by
  refine ⟨by simp [LatticeVertex], fun v ↦ ?_, ?_⟩
  · rw [cellLattice_outStepBulk_eq_choose]
    have hne : v.1.val + v.2.val ≠ 40 := by omega
    simp [hne]
  · have h := (cellLattice_times_two_mul_bottomRight 19).1
    have hval : Nat.choose 38 19 = 35345263800 := by
      rw [Nat.choose_eq_factorial_div_factorial (by omega)]
      decide
    exact h.trans hval

end Lattice

end Papers.arxiv_1508_03843

end
