module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C, Sunny Joseph
   Kalayathankal, "Competition Graphs of Jaco Graphs and the Introduction of the Grog Number of
   a Simple Connected Graph", arXiv:1502.01824, https://arxiv.org/abs/1502.01824. Original paper
   copyright (c) 2015 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Order.Lattice.Nat

/-!
# The Grog Algorithm, Basic Invariants, and Greedy Counterexample

This module formalizes the Grog predator-prey algorithm on finite digraphs, termination and
determinism, exact exit arc-set and degree-bounded simple-graph subgraph characterizations,
orientation invariance of `orientedGrogNumber`, the basic residual-population and parity
properties, and the `Gadget 7` disproof of greedy-strategy equivalence under standard Lean axioms.

## Main declarations

- `initPop`, `GrogState`, `initState`, `availOutFinset`, `IsValidMove`, `applyMove`, `IsExitState`
- `runMoves`, `IsValidStrategy`, `predatorArcs`, `residualPop`, `orientedGrogNumber`, `grogNumber`
- `IsGreedyMove`, `runGreedyMoves`, `IsGreedyStrategy`, `greedyGrogNumber`
- `applyMove_arcCount_lt`, `grog_terminates`, `exists_validStrategy`, `grog_deterministic`
- `IsValidArcSet`, `IsValidExitArcSet`, `orientedGrogNumber_eq_sub_two_mul_sSup`,
  `simpleGraph_validArcSet_equiv`, `orientedGrogNumber_eq_of_isOrientationOf`
- `exists_zero_and_pos_residualPop`, `residualPop_even_iff`, `predatorArcCount_eq`,
  `predatorArcCount_eq_div_two`
- `gadget7Digraph`, `gadget7Graph`, `orientedGrogNumber_gadget7Digraph`,
  `greedyGrogNumber_gadget7Digraph`, `not_greedyGrogNumber_eq_orientedGrogNumber`

## Source correspondence

- `main.tex` lines 79–134 (`arXiv:1502.01824v2`):
  - Section 2 setup & Grog algorithm (lines 79–89): `initPop`, `GrogState`, `initState`,
    `IsValidMove`, `applyMove`, `IsExitState`, `runMoves`, `IsValidStrategy`.
  - Observation 1 (line 90): `applyMove_arcCount_lt`, `grog_terminates`, `grog_terminates_init`,
    `exists_greedyStrategy`, `exists_validStrategy`.
  - Greedy strategies (line 91): `IsGreedyMove`, `runGreedyMoves`, `IsGreedyStrategy`.
  - Observation 2 (line 92): `runMoves_deterministic`, `grog_deterministic`.
  - Lemma 2.1 (lines 94–100): `exists_zero_and_pos_residualPop`.
  - Definitions 2.1–2.3 (lines 101–109): `residualPop`, `orientedGrogNumber`, `greedyGrogNumber`,
    `grogNumber`.
  - Predator-arc string properties (lines 111–113): `predatorArcs`, `IsValidArcSet`,
    `IsValidExitArcSet`, `orientedGrogNumber_eq_sub_two_mul_sSup`.
  - Lemma 2.2 (lines 114–127): `residualPop_even_iff`.
  - Lemma 2.3 (lines 128–134): `predatorArcCount_eq`, `predatorArcCount_eq_div_two`.
-/

namespace Papers.arxiv_1502_01824

public section

open Finset

section StatesAndMoves

/-- Initial vertex population `initPop ι v = (ι v).val + 1`. -/
def initPop {V : Type*} [Fintype V] (ι : V ≃ Fin (Fintype.card V)) (v : V) : ℕ :=
  (ι v).val + 1

/-- Definitional unfolding of `initPop`. -/
lemma initPop_def {V : Type*} [Fintype V] (ι : V ≃ Fin (Fintype.card V)) :
    initPop ι = fun v ↦ (ι v).val + 1 := by rfl

/-- Evaluation of `initPop` at a vertex. -/
@[simp, grind =]
theorem initPop_apply {V : Type*} [Fintype V] (ι : V ≃ Fin (Fintype.card V)) (v : V) :
    initPop ι v = (ι v).val + 1 := by rfl

/-- Every vertex begins with positive initial population. -/
theorem initPop_pos {V : Type*} [Fintype V] (ι : V ≃ Fin (Fintype.card V)) (v : V) :
    0 < initPop ι v := Nat.succ_pos _

/-- The sum of initial populations equals `|V| * (|V| + 1) / 2`. -/
theorem sum_initPop_eq {V : Type*} [Fintype V] (ι : V ≃ Fin (Fintype.card V)) :
    ∑ v, initPop ι v = Fintype.card V * (Fintype.card V + 1) / 2 := by
  have h1 : ∑ v, initPop ι v = ∑ i : Fin (Fintype.card V), (i.val + 1) := by
    simpa [initPop_apply] using ι.sum_comp (fun i : Fin (Fintype.card V) ↦ i.val + 1)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i + 1), Finset.sum_add_distrib,
    Finset.sum_range_id, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  set n := Fintype.card V
  have hmul : n * (n - 1) + 2 * n = n * (n + 1) := by
    cases n with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-- The sum of initial populations equals `∑ i ∈ Finset.Icc 1 |V|, i`. -/
theorem sum_initPop_eq_sum_Icc {V : Type*} [Fintype V] (ι : V ≃ Fin (Fintype.card V)) :
    ∑ v, initPop ι v = ∑ i ∈ Finset.Icc 1 (Fintype.card V), i := by
  have hIcc : Finset.Icc 1 (Fintype.card V) =
      Finset.image (fun i : Fin (Fintype.card V) ↦ i.val + 1) Finset.univ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x - 1, by omega⟩, by dsimp; omega⟩, fun ⟨i, hi⟩ ↦ by omega⟩
  rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega))]
  simpa [initPop_apply] using ι.sum_comp (fun i : Fin (Fintype.card V) ↦ i.val + 1)

/-- State of the Grog algorithm: remaining arcs `rem` and current vertex populations `pop`. -/
@[ext]
structure GrogState (V : Type*) where
  /-- Remaining directed arcs. -/
  rem : Digraph V
  /-- Current vertex populations. -/
  pop : V → ℕ

/-- Initial Grog state associated with digraph `D` and vertex indexing `ι`. -/
def initState {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V)) :
    GrogState V where
  rem := D
  pop := initPop ι

/-- Definitional unfolding of `initState`. -/
lemma initState_def {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V)) :
    initState D ι = ⟨D, initPop ι⟩ := by rfl

/-- The remaining digraph of `initState D ι` is `D`. -/
@[simp, grind =]
theorem initState_rem {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V)) :
    (initState D ι).rem = D := by rfl

/-- The population map of `initState D ι` is `initPop ι`. -/
@[simp, grind =]
theorem initState_pop {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V)) :
    (initState D ι).pop = initPop ι := by rfl

/-- Finset of out-neighbors `w` of `u` currently available as prey (`0 < s.pop w`). -/
noncomputable def availOutFinset {V : Type*} [Fintype V] (s : GrogState V) (u : V) :
    Finset V := by
  classical exact Finset.univ.filter fun w ↦ s.rem.Adj u w ∧ 0 < s.pop w

/-- Membership in `availOutFinset s u`. -/
@[simp, grind =]
theorem mem_availOutFinset_iff {V : Type*} [Fintype V] (s : GrogState V) (u w : V) :
    w ∈ availOutFinset s u ↔ s.rem.Adj u w ∧ 0 < s.pop w := by
  classical simp [availOutFinset]

/-- Predicate for a valid move `(u, S)` in state `s`. -/
def IsValidMove {V : Type*} (s : GrogState V) (u : V) (S : Finset V) : Prop :=
  S.Nonempty ∧ S.card ≤ s.pop u ∧ ∀ w ∈ S, s.rem.Adj u w ∧ 0 < s.pop w

/-- Definitional unfolding of `IsValidMove`. -/
lemma isValidMove_def {V : Type*} (s : GrogState V) (u : V) (S : Finset V) :
    IsValidMove s u S =
      (S.Nonempty ∧ S.card ≤ s.pop u ∧ ∀ w ∈ S, s.rem.Adj u w ∧ 0 < s.pop w) := by rfl

/-- Characterization of `IsValidMove`. -/
@[simp, grind =]
theorem isValidMove_iff {V : Type*} (s : GrogState V) (u : V) (S : Finset V) :
    IsValidMove s u S ↔
      S.Nonempty ∧ S.card ≤ s.pop u ∧ ∀ w ∈ S, s.rem.Adj u w ∧ 0 < s.pop w := by rfl

/-- Characterization of `IsValidMove` via `availOutFinset`. -/
theorem isValidMove_iff_subset_availOutFinset {V : Type*} [Fintype V]
    (s : GrogState V) (u : V) (S : Finset V) :
    IsValidMove s u S ↔ S.Nonempty ∧ S.card ≤ s.pop u ∧ S ⊆ availOutFinset s u := by
  simp [IsValidMove, Finset.subset_iff]

/-- Apply a move `(u, S)` to state `s`, removing arcs `{u} × S` and reducing populations. -/
noncomputable def applyMove {V : Type*} (s : GrogState V) (u : V) (S : Finset V) :
    GrogState V where
  rem := ⟨fun x y ↦ s.rem.Adj x y ∧ ¬ (x = u ∧ y ∈ S)⟩
  pop := by
    classical
    exact fun v ↦ if v = u then s.pop u - S.card else if v ∈ S then s.pop v - 1 else s.pop v

/-- Adjacency in `(applyMove s u S).rem`. -/
@[simp, grind =]
theorem applyMove_rem_adj {V : Type*} (s : GrogState V) (u : V) (S : Finset V) (x y : V) :
    (applyMove s u S).rem.Adj x y ↔ s.rem.Adj x y ∧ ¬ (x = u ∧ y ∈ S) := by rfl

/-- `applyMove` only removes arcs. -/
theorem applyMove_rem_le {V : Type*} (s : GrogState V) (u : V) (S : Finset V) :
    (applyMove s u S).rem ≤ s.rem := fun _ _ h ↦ h.1

/-- Population of `u` after `applyMove s u S`. -/
@[simp]
theorem applyMove_pop_self {V : Type*} (s : GrogState V) (u : V) (S : Finset V) :
    (applyMove s u S).pop u = s.pop u - S.card := by classical simp [applyMove]

/-- Population of `v ∈ S` (`v ≠ u`) after `applyMove s u S`. -/
theorem applyMove_pop_mem {V : Type*} (s : GrogState V) (u : V) (S : Finset V)
    {v : V} (hne : v ≠ u) (hv : v ∈ S) : (applyMove s u S).pop v = s.pop v - 1 := by
  classical simp [applyMove, hne, hv]

/-- Population of `v ≠ u`, `v ∉ S` after `applyMove s u S`. -/
theorem applyMove_pop_of_ne_notMem {V : Type*} (s : GrogState V) (u : V) (S : Finset V)
    {v : V} (hne : v ≠ u) (hv : v ∉ S) : (applyMove s u S).pop v = s.pop v := by
  classical simp [applyMove, hne, hv]

/-- Explicit formula for `(applyMove s u S).pop v`. -/
theorem applyMove_pop_eq {V : Type*} [DecidableEq V] (s : GrogState V) (u : V) (S : Finset V)
    (v : V) :
    (applyMove s u S).pop v =
      if v = u then s.pop u - S.card else if v ∈ S then s.pop v - 1 else s.pop v := by
  by_cases hvu : v = u
  · subst hvu; simp
  · by_cases hvS : v ∈ S <;> simp [applyMove_pop_mem, applyMove_pop_of_ne_notMem, hvu, hvS]

/-- Predicate for a terminal (exit) state in which no valid move remains. -/
def IsExitState {V : Type*} (s : GrogState V) : Prop :=
  ∀ u : V, ∀ S : Finset V, ¬ IsValidMove s u S

/-- Definitional unfolding of `IsExitState`. -/
lemma isExitState_def {V : Type*} (s : GrogState V) :
    IsExitState s = ∀ u : V, ∀ S : Finset V, ¬ IsValidMove s u S := by rfl

/-- An exit state is one where every remaining arc has an endpoint with population `0`. -/
theorem isExitState_iff {V : Type*} (s : GrogState V) :
    IsExitState s ↔ ∀ u w, s.rem.Adj u w → s.pop u = 0 ∨ s.pop w = 0 := by
  constructor
  · intro hex u w hadj
    by_contra hne; push Not at hne
    exact hex u {w}
      ⟨Finset.singleton_nonempty w, by rw [Finset.card_singleton]; omega, fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]; exact ⟨hadj, Nat.pos_iff_ne_zero.mpr hne.2⟩⟩
  · intro hzero u S hvalid
    obtain ⟨w, hw⟩ := hvalid.1
    have hpu : 0 < s.pop u := lt_of_lt_of_le (Finset.card_pos.mpr hvalid.1) hvalid.2.1
    rcases hzero u w (hvalid.2.2 w hw).1 with h | h <;> have := (hvalid.2.2 w hw).2 <;> omega

/-- Execute a list of moves starting from `s`, returning `none` if any move is invalid. -/
noncomputable def runMoves {V : Type*} (s : GrogState V) :
    List (V × Finset V) → Option (GrogState V)
  | [] => some s
  | (u, S) :: rest => by
    classical exact if IsValidMove s u S then runMoves (applyMove s u S) rest else none

/-- Base case of `runMoves`. -/
@[simp] theorem runMoves_nil {V : Type*} (s : GrogState V) : runMoves s [] = some s := by rfl

/-- Step equation for `runMoves`. -/
theorem runMoves_cons {V : Type*} (s : GrogState V) (u : V) (S : Finset V)
    (rest : List (V × Finset V)) [Decidable (IsValidMove s u S)] :
    runMoves s ((u, S) :: rest) =
      if IsValidMove s u S then runMoves (applyMove s u S) rest else none := by
  classical simp [runMoves]

/-- Characterization of `runMoves` succeeding on a cons list. -/
@[simp]
theorem runMoves_cons_eq_some {V : Type*} (s : GrogState V) (u : V) (S : Finset V)
    (rest : List (V × Finset V)) (s' : GrogState V) :
    runMoves s ((u, S) :: rest) = some s' ↔
      IsValidMove s u S ∧ runMoves (applyMove s u S) rest = some s' := by
  classical simp only [runMoves]; split_ifs with h
  · exact ⟨fun hs ↦ ⟨h, hs⟩, And.right⟩
  · exact ⟨fun hs ↦ by simp at hs, fun ⟨hm, _⟩ ↦ (h hm).elim⟩

/-- Composition of `runMoves` under list concatenation. -/
theorem runMoves_append {V : Type*} (s : GrogState V) (l₁ l₂ : List (V × Finset V)) :
    runMoves s (l₁ ++ l₂) = (runMoves s l₁).bind (fun s₁ ↦ runMoves s₁ l₂) := by
  induction l₁ generalizing s with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨u, S⟩; classical simp only [List.cons_append, runMoves]
    split_ifs with h; exacts [ih (applyMove s u S), rfl]

/-- Valid predator-prey strategy on `(D, ι)`. -/
def IsValidStrategy {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V))
    (strat : List (V × Finset V)) : Prop :=
  ∃ s', runMoves (initState D ι) strat = some s' ∧ IsExitState s'

/-- Definitional unfolding of `IsValidStrategy`. -/
lemma isValidStrategy_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) :
    IsValidStrategy D ι strat =
      (∃ s', runMoves (initState D ι) strat = some s' ∧ IsExitState s') := by rfl

/-- Characterization of `IsValidStrategy`. -/
theorem isValidStrategy_iff {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) :
    IsValidStrategy D ι strat ↔
      ∃ s', runMoves (initState D ι) strat = some s' ∧ IsExitState s' := by rfl

/-- Digraph of predator arcs used by a move sequence `strat`. -/
def predatorArcs {V : Type*} (strat : List (V × Finset V)) : Digraph V where
  Adj x y := ∃ S, (x, S) ∈ strat ∧ y ∈ S

/-- Definitional unfolding of `predatorArcs`. -/
lemma predatorArcs_def {V : Type*} (strat : List (V × Finset V)) :
    predatorArcs strat = ⟨fun x y ↦ ∃ S, (x, S) ∈ strat ∧ y ∈ S⟩ := by rfl

/-- Adjacency characterization of `predatorArcs`. -/
@[simp, grind =]
theorem predatorArcs_adj {V : Type*} (strat : List (V × Finset V)) (x y : V) :
    (predatorArcs strat).Adj x y ↔ ∃ S, (x, S) ∈ strat ∧ y ∈ S := by rfl

/-- Empty move list has no predator arcs. -/
@[simp] theorem predatorArcs_nil {V : Type*} : predatorArcs ([] : List (V × Finset V)) = ⊥ := by
  ext x y; simp

/-- Cons step for `predatorArcs`. -/
theorem predatorArcs_cons {V : Type*} (u : V) (S : Finset V) (rest : List (V × Finset V))
    (x y : V) :
    (predatorArcs ((u, S) :: rest)).Adj x y ↔ (x = u ∧ y ∈ S) ∨ (predatorArcs rest).Adj x y := by
  simp only [predatorArcs_adj, List.mem_cons]
  exact ⟨fun ⟨T, h, hy⟩ ↦ h.elim (fun h1 ↦ .inl (by cases h1; exact ⟨rfl, hy⟩))
      (fun h2 ↦ .inr ⟨T, h2, hy⟩),
    fun h ↦ h.elim (fun ⟨rfl, hy⟩ ↦ ⟨S, .inl rfl, hy⟩) (fun ⟨T, h2, hy⟩ ↦ ⟨T, .inr h2, hy⟩)⟩

/-- `predatorArcs` distributes over list append as digraph supremum. -/
theorem predatorArcs_append {V : Type*} (l₁ l₂ : List (V × Finset V)) :
    predatorArcs (l₁ ++ l₂) = predatorArcs l₁ ⊔ predatorArcs l₂ := by
  ext x y; simp only [predatorArcs_adj, List.mem_append, Digraph.sup_adj]
  exact ⟨fun ⟨S, h, hy⟩ ↦ h.elim (fun h1 ↦ .inl ⟨S, h1, hy⟩) (fun h2 ↦ .inr ⟨S, h2, hy⟩),
    fun h ↦ h.elim (fun ⟨S, h1, hy⟩ ↦ ⟨S, .inl h1, hy⟩) (fun ⟨S, h2, hy⟩ ↦ ⟨S, .inr h2, hy⟩)⟩

/-- Total residual population after running `strat` from `initState D ι` (`0` if invalid). -/
noncomputable def residualPop {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) : ℕ :=
  (runMoves (initState D ι) strat).elim 0 (fun s' ↦ ∑ v, s'.pop v)

/-- Definitional unfolding of `residualPop`. -/
lemma residualPop_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) :
    residualPop D ι strat = (runMoves (initState D ι) strat).elim 0 (fun s' ↦ ∑ v, s'.pop v) :=
  by rfl

/-- Evaluation of `residualPop` when `runMoves` succeeds with state `s'`. -/
theorem residualPop_eq {V : Type*} [Fintype V] {D : Digraph V} {ι : V ≃ Fin (Fintype.card V)}
    {strat : List (V × Finset V)} {s' : GrogState V}
    (h : runMoves (initState D ι) strat = some s') :
    residualPop D ι strat = ∑ v, s'.pop v := by simp [residualPop, h]

/-- The grog number `g(D, ι)` of an oriented/loopless digraph `D` with indexing `ι`. -/
noncomputable def orientedGrogNumber {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) : ℕ :=
  sInf {r : ℕ | ∃ strat, IsValidStrategy D ι strat ∧ residualPop D ι strat = r}

/-- Definitional unfolding of `orientedGrogNumber`. -/
lemma orientedGrogNumber_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) :
    orientedGrogNumber D ι =
      sInf {r : ℕ | ∃ strat, IsValidStrategy D ι strat ∧ residualPop D ι strat = r} := by rfl

/-- The grog number `g(G)` of a finite simple graph `G`. -/
noncomputable def grogNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {g : ℕ | ∃ (D : Digraph V) (ι : V ≃ Fin (Fintype.card V)),
    D.IsOrientationOf G ∧ orientedGrogNumber D ι = g}

/-- Definitional unfolding of `grogNumber`. -/
lemma grogNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    grogNumber G = sInf {g : ℕ | ∃ (D : Digraph V) (ι : V ≃ Fin (Fintype.card V)),
      D.IsOrientationOf G ∧ orientedGrogNumber D ι = g} := by rfl

end StatesAndMoves

section GreedyMoves

/-- A greedy move uses the maximum number `min (s.pop u) (availOutFinset s u).card` of out-arcs.
-/
def IsGreedyMove {V : Type*} [Fintype V] (s : GrogState V) (u : V) (S : Finset V) : Prop :=
  IsValidMove s u S ∧ S.card = min (s.pop u) (availOutFinset s u).card

/-- Definitional unfolding of `IsGreedyMove`. -/
lemma isGreedyMove_def {V : Type*} [Fintype V] (s : GrogState V) (u : V) (S : Finset V) :
    IsGreedyMove s u S =
      (IsValidMove s u S ∧ S.card = min (s.pop u) (availOutFinset s u).card) := by rfl

/-- Characterization of `IsGreedyMove`. -/
@[simp, grind =]
theorem isGreedyMove_iff {V : Type*} [Fintype V] (s : GrogState V) (u : V) (S : Finset V) :
    IsGreedyMove s u S ↔
      IsValidMove s u S ∧ S.card = min (s.pop u) (availOutFinset s u).card := by rfl

/-- Execute a list of greedy moves from `s`. -/
noncomputable def runGreedyMoves {V : Type*} [Fintype V] (s : GrogState V) :
    List (V × Finset V) → Option (GrogState V)
  | [] => some s
  | (u, S) :: rest => by
    classical exact if IsGreedyMove s u S then runGreedyMoves (applyMove s u S) rest else none

/-- Base case of `runGreedyMoves`. -/
@[simp] theorem runGreedyMoves_nil {V : Type*} [Fintype V] (s : GrogState V) :
    runGreedyMoves s [] = some s := by rfl

/-- Step equation for `runGreedyMoves`. -/
theorem runGreedyMoves_cons {V : Type*} [Fintype V] (s : GrogState V) (u : V) (S : Finset V)
    (rest : List (V × Finset V)) [Decidable (IsGreedyMove s u S)] :
    runGreedyMoves s ((u, S) :: rest) =
      if IsGreedyMove s u S then runGreedyMoves (applyMove s u S) rest else none := by
  classical simp [runGreedyMoves]

/-- Characterization of `runGreedyMoves` succeeding on a cons list. -/
@[simp]
theorem runGreedyMoves_cons_eq_some {V : Type*} [Fintype V] (s : GrogState V) (u : V)
    (S : Finset V) (rest : List (V × Finset V)) (s' : GrogState V) :
    runGreedyMoves s ((u, S) :: rest) = some s' ↔
      IsGreedyMove s u S ∧ runGreedyMoves (applyMove s u S) rest = some s' := by
  classical simp only [runGreedyMoves]; split_ifs with h
  · exact ⟨fun hs ↦ ⟨h, hs⟩, And.right⟩
  · exact ⟨fun hs ↦ by simp at hs, fun ⟨hm, _⟩ ↦ (h hm).elim⟩

/-- Any successful `runGreedyMoves` execution is also a valid `runMoves` execution. -/
theorem runMoves_eq_of_runGreedyMoves_eq {V : Type*} [Fintype V] {s s' : GrogState V}
    {strat : List (V × Finset V)} (h : runGreedyMoves s strat = some s') :
    runMoves s strat = some s' := by
  induction strat generalizing s with
  | nil => simpa using h
  | cons hd tl ih =>
    rcases hd with ⟨u, S⟩
    rw [runGreedyMoves_cons_eq_some] at h
    exact (runMoves_cons_eq_some s u S tl s').mpr ⟨h.1.1, ih h.2⟩

/-- A greedy strategy on `(D, ι)`. -/
def IsGreedyStrategy {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V))
    (strat : List (V × Finset V)) : Prop :=
  ∃ s', runGreedyMoves (initState D ι) strat = some s' ∧ IsExitState s'

/-- Definitional unfolding of `IsGreedyStrategy`. -/
lemma isGreedyStrategy_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) :
    IsGreedyStrategy D ι strat =
      (∃ s', runGreedyMoves (initState D ι) strat = some s' ∧ IsExitState s') := by rfl

/-- Characterization of `IsGreedyStrategy`. -/
theorem isGreedyStrategy_iff {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) :
    IsGreedyStrategy D ι strat ↔
      ∃ s', runGreedyMoves (initState D ι) strat = some s' ∧ IsExitState s' := by rfl

/-- Every greedy strategy is a valid strategy. -/
theorem IsGreedyStrategy.isValidStrategy {V : Type*} [Fintype V] {D : Digraph V}
    {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    (h : IsGreedyStrategy D ι strat) : IsValidStrategy D ι strat :=
  let ⟨s', hrun, hex⟩ := h; ⟨s', runMoves_eq_of_runGreedyMoves_eq hrun, hex⟩

/-- The greedy grog number of `(D, ι)`. -/
noncomputable def greedyGrogNumber {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) : ℕ :=
  sInf {r : ℕ | ∃ strat, IsGreedyStrategy D ι strat ∧ residualPop D ι strat = r}

/-- Definitional unfolding of `greedyGrogNumber`. -/
lemma greedyGrogNumber_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) :
    greedyGrogNumber D ι =
      sInf {r : ℕ | ∃ strat, IsGreedyStrategy D ι strat ∧ residualPop D ι strat = r} := by rfl

end GreedyMoves

section Observations

/-- Single-step termination measure: every valid move strictly decreases `rem.arcCount`. -/
theorem applyMove_arcCount_lt {V : Type*} [Fintype V] {s : GrogState V} {u : V} {S : Finset V}
    (hm : IsValidMove s u S) : (applyMove s u S).rem.arcCount < s.rem.arcCount := by
  classical
  obtain ⟨w, hw⟩ := hm.1
  rw [Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun p hp ↦ ?_).mpr ⟨(u, w), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, applyMove_rem_adj] at hp ⊢
    exact hp.1
  · simp [(hm.2.2 w hw).1]
  · simp [hw]

/-- Termination bound: any valid sequence of moves from `s` satisfies
`s'.rem.arcCount + strat.length ≤ s.rem.arcCount`. -/
theorem grog_terminates {V : Type*} [Fintype V] {s s' : GrogState V}
    {strat : List (V × Finset V)} (hrun : runMoves s strat = some s') :
    s'.rem.arcCount + strat.length ≤ s.rem.arcCount := by
  induction strat generalizing s with
  | nil => simp only [runMoves_nil, Option.some.injEq] at hrun; subst hrun; simp
  | cons hd tl ih =>
    rcases hd with ⟨u, S⟩; rw [runMoves_cons_eq_some] at hrun
    have hlt := applyMove_arcCount_lt hrun.1; have hih := ih hrun.2
    simp only [List.length_cons]; omega

/-- Initial termination bound: any valid sequence from `initState D ι` has length at most
`D.arcCount`. -/
theorem grog_terminates_init {V : Type*} [Fintype V] {D : Digraph V}
    {ι : V ≃ Fin (Fintype.card V)} {s' : GrogState V} {strat : List (V × Finset V)}
    (hrun : runMoves (initState D ι) strat = some s') : strat.length ≤ D.arcCount := by
  have h := grog_terminates hrun; rw [initState_rem] at h; omega

private theorem exists_greedy_exit_from {V : Type*} [Fintype V] :
    ∀ k : ℕ, ∀ s : GrogState V, s.rem.arcCount = k →
      ∃ strat s', runGreedyMoves s strat = some s' ∧ IsExitState s' := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hk
    by_cases hex : IsExitState s
    · exact ⟨[], s, rfl, hex⟩
    · rw [isExitState_iff] at hex; push Not at hex
      obtain ⟨u, w, hadj, hpu, hpw⟩ := hex
      have hcard_pos : 0 < (availOutFinset s u).card :=
        Finset.card_pos.mpr ⟨w, (mem_availOutFinset_iff s u w).mpr
          ⟨hadj, Nat.pos_iff_ne_zero.mpr hpw⟩⟩
      set m := min (s.pop u) (availOutFinset s u).card
      have hm_pos : 0 < m := lt_min (Nat.pos_iff_ne_zero.mpr hpu) hcard_pos
      obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (min_le_right (s.pop u) _)
      have hvalid : IsValidMove s u S := (isValidMove_iff_subset_availOutFinset s u S).mpr
        ⟨Finset.card_pos.mp (hS_card.symm ▸ hm_pos), hS_card ▸ min_le_left _ _, hS_sub⟩
      obtain ⟨rest, s', hrun, hex'⟩ := ih _ (hk ▸ applyMove_arcCount_lt hvalid)
        (applyMove s u S) rfl
      exact ⟨(u, S) :: rest, s', (runGreedyMoves_cons_eq_some _ _ _ _ _).mpr
        ⟨⟨hvalid, hS_card⟩, hrun⟩, hex'⟩

/-- Greedy strategy existence: every finite digraph with an indexing admits a greedy strategy. -/
theorem exists_greedyStrategy {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) : ∃ strat, IsGreedyStrategy D ι strat :=
  let ⟨strat, s', hrun, hex⟩ := exists_greedy_exit_from D.arcCount (initState D ι) rfl
  ⟨strat, s', hrun, hex⟩

/-- Strategy existence: every finite digraph with an indexing admits a valid strategy. -/
theorem exists_validStrategy {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) : ∃ strat, IsValidStrategy D ι strat :=
  let ⟨strat, h⟩ := exists_greedyStrategy D ι; ⟨strat, h.isValidStrategy⟩

/-- General determinism of `runMoves`. -/
theorem runMoves_deterministic {V : Type*} (s : GrogState V) (strat : List (V × Finset V))
    {s₁ s₂ : GrogState V} (h₁ : runMoves s strat = some s₁)
    (h₂ : runMoves s strat = some s₂) : s₁ = s₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- Determinism of the Grog algorithm: repeating `strat` from `initState D ι` yields a unique
terminal state. -/
theorem grog_deterministic {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (strat : List (V × Finset V)) {s₁ s₂ : GrogState V}
    (h₁ : runMoves (initState D ι) strat = some s₁)
    (h₂ : runMoves (initState D ι) strat = some s₂) : s₁ = s₂ :=
  runMoves_deterministic (initState D ι) strat h₁ h₂

end Observations

section ArcSetCharacterization

/-- A subdigraph `P ≤ D` is a valid predator arc set if
`P.outDegree v + P.inDegree v ≤ initPop ι v` at every vertex `v`. -/
def IsValidArcSet {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V))
    (P : Digraph V) : Prop :=
  P ≤ D ∧ ∀ v, P.outDegree v + P.inDegree v ≤ initPop ι v

/-- Definitional unfolding of `IsValidArcSet`. -/
lemma isValidArcSet_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (P : Digraph V) :
    IsValidArcSet D ι P = (P ≤ D ∧ ∀ v, P.outDegree v + P.inDegree v ≤ initPop ι v) := by rfl

/-- Characterization of `IsValidArcSet`. -/
@[simp, grind =]
theorem isValidArcSet_iff {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (P : Digraph V) :
    IsValidArcSet D ι P ↔ P ≤ D ∧ ∀ v, P.outDegree v + P.inDegree v ≤ initPop ι v := by rfl

/-- A valid predator arc set `P ≤ D` is an exit arc set if every unused arc of `D` has a saturated
endpoint. -/
def IsValidExitArcSet {V : Type*} [Fintype V] (D : Digraph V) (ι : V ≃ Fin (Fintype.card V))
    (P : Digraph V) : Prop :=
  IsValidArcSet D ι P ∧
    ∀ u v, D.Adj u v → ¬ P.Adj u v →
      P.outDegree u + P.inDegree u = initPop ι u ∨
        P.outDegree v + P.inDegree v = initPop ι v

/-- Definitional unfolding of `IsValidExitArcSet`. -/
lemma isValidExitArcSet_def {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (P : Digraph V) :
    IsValidExitArcSet D ι P =
      (IsValidArcSet D ι P ∧
        ∀ u v, D.Adj u v → ¬ P.Adj u v →
          P.outDegree u + P.inDegree u = initPop ι u ∨
            P.outDegree v + P.inDegree v = initPop ι v) := by rfl

/-- Characterization of `IsValidExitArcSet`. -/
@[simp, grind =]
theorem isValidExitArcSet_iff {V : Type*} [Fintype V] (D : Digraph V)
    (ι : V ≃ Fin (Fintype.card V)) (P : Digraph V) :
    IsValidExitArcSet D ι P ↔
      IsValidArcSet D ι P ∧
        ∀ u v, D.Adj u v → ¬ P.Adj u v →
          P.outDegree u + P.inDegree u = initPop ι u ∨
            P.outDegree v + P.inDegree v = initPop ι v := by rfl

private theorem runMoves_invariant {V : Type*} [Fintype V] :
    ∀ (strat : List (V × Finset V)) (s s' : GrogState V),
      s.rem.IsLoopless → runMoves s strat = some s' →
      predatorArcs strat ≤ s.rem ∧
        s'.rem = s.rem \ predatorArcs strat ∧
        ∀ v, s'.pop v +
          ((predatorArcs strat).outDegree v + (predatorArcs strat).inDegree v) = s.pop v := by
  classical
  intro strat
  induction strat with
  | nil => intro s s' _ h; simp only [runMoves_nil, Option.some.injEq] at h; subst h; simp
  | cons hd tl ih =>
    intro s s' hloop hrun
    rcases hd with ⟨u, S⟩
    rw [runMoves_cons_eq_some] at hrun
    rcases hrun with ⟨hm, htl⟩
    obtain ⟨hP1_le, hrem1, hpop1⟩ :=
      ih (applyMove s u S) s' (hloop.anti (applyMove_rem_le s u S)) htl
    have hu_notMem : u ∉ S := fun hu ↦ hloop u (hm.2.2 u hu).1
    have hle : predatorArcs ((u, S) :: tl) ≤ s.rem := fun x y hxy ↦ by
      rw [predatorArcs_cons] at hxy
      exact hxy.elim (fun ⟨rfl, hy⟩ ↦ (hm.2.2 y hy).1) fun h ↦ (hP1_le h).1
    have hrem_eq : s'.rem = s.rem \ predatorArcs ((u, S) :: tl) := by
      ext x y
      rw [hrem1, Digraph.sdiff_adj, applyMove_rem_adj, Digraph.sdiff_adj, predatorArcs_cons]
      tauto
    have hdisj_out : ∀ v, (predatorArcs ((u, S) :: tl)).outDegree v =
        (if v = u then S.card else 0) + (predatorArcs tl).outDegree v := fun v ↦ by
      rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
      by_cases hvu : v = u
      · subst hvu
        have hdisj : Disjoint S (Finset.univ.filter fun w ↦ (predatorArcs tl).Adj v w) :=
          Finset.disjoint_left.mpr fun w hwS hwtl ↦
            (hP1_le (Finset.mem_filter.mp hwtl).2).2 ⟨rfl, hwS⟩
        simp only [ite_true]
        rw [← Finset.card_union_of_disjoint hdisj]
        refine congrArg Finset.card ?_
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          predatorArcs_cons]
      · simp only [hvu, ite_false, zero_add]
        refine congrArg Finset.card ?_
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, predatorArcs_cons, hvu,
          false_and, false_or]
    have hdisj_in : ∀ v, (predatorArcs ((u, S) :: tl)).inDegree v =
        (if v ∈ S then 1 else 0) + (predatorArcs tl).inDegree v := fun v ↦ by
      rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      by_cases hvS : v ∈ S
      · have hu_notMem_tl : u ∉ Finset.univ.filter fun x ↦ (predatorArcs tl).Adj x v := fun h ↦
          (hP1_le (Finset.mem_filter.mp h).2).2 ⟨rfl, hvS⟩
        simp only [hvS, ite_true]
        rw [Nat.add_comm, ← Finset.card_insert_of_notMem hu_notMem_tl]
        refine congrArg Finset.card ?_
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          predatorArcs_cons, hvS, and_true]
      · simp only [hvS, ite_false, zero_add]
        refine congrArg Finset.card ?_
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, predatorArcs_cons, hvS,
          and_false, false_or]
    refine ⟨hle, hrem_eq, fun v ↦ ?_⟩
    have hstep : (applyMove s u S).pop v +
        ((if v = u then S.card else 0) + (if v ∈ S then 1 else 0)) = s.pop v := by
      by_cases hvu : v = u
      · subst hvu
        simp only [ite_true, hu_notMem, ite_false, add_zero, applyMove_pop_self]
        exact Nat.sub_add_cancel hm.2.1
      · by_cases hvS : v ∈ S
        · have := (hm.2.2 v hvS).2
          simp only [hvu, ite_false, hvS, ite_true, zero_add, applyMove_pop_mem s u S hvu hvS]
          omega
        · simp only [hvu, ite_false, hvS, add_zero, applyMove_pop_of_ne_notMem s u S hvu hvS]
    have := hpop1 v; rw [hdisj_out v, hdisj_in v]; omega

/-- Predator arcs used by a valid run from `initState D ι` form a subdigraph of `D`. -/
theorem predatorArcs_le_of_runMoves {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    {s' : GrogState V} (hrun : runMoves (initState D ι) strat = some s') :
    predatorArcs strat ≤ D :=
  (runMoves_invariant strat (initState D ι) s' hD hrun).1

/-- Vertex populations after `runMoves` equal `initPop` minus predator in- and out-degree. -/
theorem pop_eq_initPop_sub_of_runMoves {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    {s' : GrogState V} (hrun : runMoves (initState D ι) strat = some s') (v : V) :
    s'.pop v = initPop ι v -
      ((predatorArcs strat).outDegree v + (predatorArcs strat).inDegree v) := by
  have h := (runMoves_invariant strat (initState D ι) s' hD hrun).2.2 v
  rw [initState_pop] at h; omega

/-- Degree bound for `predatorArcs strat` after any successful run from `initState D ι`. -/
theorem isValidArcSet_of_runMoves {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    {s' : GrogState V} (hrun : runMoves (initState D ι) strat = some s') :
    IsValidArcSet D ι (predatorArcs strat) := by
  obtain ⟨hle, _, hpop⟩ := runMoves_invariant strat (initState D ι) s' hD hrun
  exact ⟨hle, fun v ↦ by have hv := hpop v; rw [initState_pop] at hv; omega⟩

/-- Total population after any successful run from `initState D ι`. -/
theorem sum_pop_eq_of_runMoves {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    {s' : GrogState V} (hrun : runMoves (initState D ι) strat = some s') :
    ∑ v, s'.pop v = (∑ v, initPop ι v) - 2 * (predatorArcs strat).arcCount := by
  have hpop := (runMoves_invariant strat (initState D ι) s' hD hrun).2.2
  have hsum : ∑ v, (s'.pop v +
      ((predatorArcs strat).outDegree v + (predatorArcs strat).inDegree v)) = ∑ v, initPop ι v :=
    Finset.sum_congr rfl fun v _ ↦ by simpa [initState_pop] using hpop v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    (predatorArcs strat).sum_outDegree_eq_arcCount,
    (predatorArcs strat).sum_inDegree_eq_arcCount] at hsum
  omega

/-- Every valid strategy on a loopless digraph produces a `IsValidExitArcSet`. -/
theorem isValidExitArcSet_of_isValidStrategy {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    {s' : GrogState V} (hrun : runMoves (initState D ι) strat = some s')
    (hex : IsExitState s') :
    IsValidExitArcSet D ι (predatorArcs strat) := by
  obtain ⟨_, hrem, hpop⟩ := runMoves_invariant strat (initState D ι) s' hD hrun
  refine ⟨isValidArcSet_of_runMoves hD hrun, fun u v huv hnotP ↦ ?_⟩
  rcases (isExitState_iff s').mp hex u v
      (by rw [hrem, Digraph.sdiff_adj]; exact ⟨huv, hnotP⟩) with hpu | hpv
  · left; have h := hpop u; rw [hpu, zero_add, initState_pop] at h; exact h
  · right; have h := hpop v; rw [hpv, zero_add, initState_pop] at h; exact h

private theorem exists_runMoves_of_validArcSet_aux {V : Type*} [Fintype V] :
    ∀ k : ℕ, ∀ s : GrogState V, ∀ P : Digraph V,
      s.rem.IsLoopless → P ≤ s.rem → (∀ v, P.outDegree v + P.inDegree v ≤ s.pop v) →
      P.arcCount = k →
      ∃ strat s', runMoves s strat = some s' ∧ predatorArcs strat = P := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s P hloop hle hdeg hk
    by_cases hk0 : k = 0
    · subst hk0; rw [Digraph.arcCount_eq_zero_iff.mp hk]; exact ⟨[], s, rfl, predatorArcs_nil⟩
    · obtain ⟨u, v, huv⟩ := Digraph.arcCount_pos_iff.mp (hk ▸ Nat.pos_iff_ne_zero.mpr hk0)
      have hne : u ≠ v := hloop.ne_of_adj (hle huv)
      have hu_pop : 1 ≤ s.pop u :=
        le_trans (Digraph.outDegree_pos_iff.mpr ⟨v, huv⟩)
          (le_trans (Nat.le_add_right _ _) (hdeg u))
      have hv_pop : 0 < s.pop v :=
        lt_of_lt_of_le (Digraph.inDegree_pos_iff.mpr ⟨u, huv⟩)
          (le_trans (Nat.le_add_left _ _) (hdeg v))
      have hm : IsValidMove s u {v} := ⟨Finset.singleton_nonempty v, by simpa using hu_pop,
        fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact ⟨hle huv, hv_pop⟩⟩
      let P₁ : Digraph V := ⟨fun x y ↦ P.Adj x y ∧ ¬ (x = u ∧ y = v)⟩
      have hP₁_lt : P₁.arcCount < k := by
        classical rw [← hk, Digraph.arcCount_eq_card_filter, Digraph.arcCount_eq_card_filter]
        refine Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset fun p hp ↦ ?_).mpr ⟨(u, v), by simp [huv], by simp [P₁]⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
      have hP₁_out_u : P₁.outDegree u + 1 = P.outDegree u := by
        classical rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter,
          ← Finset.card_insert_of_notMem (a := v) (by simp [P₁])]
        refine congrArg Finset.card ?_
        ext w
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, P₁]
        exact ⟨fun h ↦ h.elim (fun hw ↦ hw ▸ huv) And.left,
          fun h ↦ by by_cases hw : w = v <;> simp [hw, h]⟩
      have hP₁_in_v : P₁.inDegree v + 1 = P.inDegree v := by
        classical rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter,
          ← Finset.card_insert_of_notMem (a := u) (by simp [P₁])]
        refine congrArg Finset.card ?_
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, P₁]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ huv) And.left,
          fun h ↦ by by_cases hx : x = u <;> simp [hx, h]⟩
      have hP₁_out_ne : ∀ x ≠ u, P₁.outDegree x = P.outDegree x := fun x hxu ↦ by
        classical rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
        congr 1; ext w; simp [P₁, hxu]
      have hP₁_in_ne : ∀ y ≠ v, P₁.inDegree y = P.inDegree y := fun y hyv ↦ by
        classical rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
        congr 1; ext x; simp [P₁, hyv]
      have hP₁_deg : ∀ x, P₁.outDegree x + P₁.inDegree x ≤ (applyMove s u {v}).pop x := fun x ↦ by
        by_cases hxu : x = u
        · subst hxu; rw [applyMove_pop_self, Finset.card_singleton, hP₁_in_ne x hne]
          have := hdeg x; omega
        · by_cases hxv : x = v
          · subst hxv
            rw [applyMove_pop_mem s u {x} (Ne.symm hne) (Finset.mem_singleton_self x),
              hP₁_out_ne x hxu]; have := hdeg x; omega
          · rw [applyMove_pop_of_ne_notMem s u {v} hxu (by simp [hxv]),
              hP₁_out_ne x hxu, hP₁_in_ne x hxv]; exact hdeg x
      obtain ⟨rest, s', hrun, hpred⟩ := ih _ hP₁_lt (applyMove s u {v}) P₁
        (hloop.anti (applyMove_rem_le s u {v}))
        (fun x y hxy ↦ (applyMove_rem_adj s u {v} x y).mpr ⟨hle hxy.1, by simpa using hxy.2⟩)
        hP₁_deg rfl
      refine ⟨(u, {v}) :: rest, s', (runMoves_cons_eq_some _ _ _ _ _).mpr ⟨hm, hrun⟩, ?_⟩
      ext x y; rw [predatorArcs_cons, hpred]; simp only [Finset.mem_singleton, P₁]
      exact ⟨fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ huv) And.left,
        fun h ↦ by by_cases heq : x = u ∧ y = v <;> tauto⟩

/-- Conversely, every `IsValidExitArcSet` is realized by a valid strategy. -/
theorem exists_isValidStrategy_of_isValidExitArcSet {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {P : Digraph V}
    (hP : IsValidExitArcSet D ι P) :
    ∃ strat, IsValidStrategy D ι strat ∧ predatorArcs strat = P ∧
      residualPop D ι strat = (∑ v, initPop ι v) - 2 * P.arcCount := by
  obtain ⟨strat, s', hrun, hpred⟩ :=
    exists_runMoves_of_validArcSet_aux P.arcCount (initState D ι) P hD hP.1.1 hP.1.2 rfl
  obtain ⟨_, hrem, hpop⟩ := runMoves_invariant strat (initState D ι) s' hD hrun
  have hex : IsExitState s' := (isExitState_iff s').mpr fun u w hadj ↦ by
    rw [hrem, Digraph.sdiff_adj, initState_rem, hpred] at hadj
    rcases hP.2 u w hadj.1 hadj.2 with hu | hv
    · left; have h := hpop u; rw [hpred, initState_pop] at h; omega
    · right; have h := hpop w; rw [hpred, initState_pop] at h; omega
  exact ⟨strat, ⟨s', hrun, hex⟩, hpred,
    by rw [residualPop_eq hrun, sum_pop_eq_of_runMoves hD hrun, hpred]⟩

/-- Every valid arc set extends to a valid exit arc set. -/
theorem exists_isValidExitArcSet_of_isValidArcSet {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {ι : V ≃ Fin (Fintype.card V)} {P : Digraph V}
    (hP : IsValidArcSet D ι P) : ∃ P', P ≤ P' ∧ IsValidExitArcSet D ι P' := by
  obtain ⟨strat₁, s₁, hrun₁, hpred₁⟩ :=
    exists_runMoves_of_validArcSet_aux P.arcCount (initState D ι) P hD hP.1 hP.2 rfl
  obtain ⟨strat₂, s', hrun₂, hex'⟩ := exists_greedy_exit_from s₁.rem.arcCount s₁ rfl
  have hrun12 : runMoves (initState D ι) (strat₁ ++ strat₂) = some s' := by
    rw [runMoves_append, hrun₁]; exact runMoves_eq_of_runGreedyMoves_eq hrun₂
  exact ⟨predatorArcs (strat₁ ++ strat₂), by rw [predatorArcs_append, hpred₁]; exact le_sup_left,
    isValidExitArcSet_of_isValidStrategy hD hrun12 hex'⟩

/-- Expression of `orientedGrogNumber D ι` in terms of maximum `IsValidExitArcSet` arc count. -/
theorem orientedGrogNumber_eq_sub_two_mul_sSup_exit {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (ι : V ≃ Fin (Fintype.card V)) :
    orientedGrogNumber D ι =
      (∑ v, initPop ι v) - 2 * sSup {k : ℕ | ∃ P, IsValidExitArcSet D ι P ∧ P.arcCount = k} := by
  set S := {k : ℕ | ∃ P, IsValidExitArcSet D ι P ∧ P.arcCount = k}
  set R := {r : ℕ | ∃ strat, IsValidStrategy D ι strat ∧ residualPop D ι strat = r}
  have hS_ne : S.Nonempty := let ⟨strat, s', hrun, hex⟩ := exists_validStrategy D ι
    ⟨_, predatorArcs strat, isValidExitArcSet_of_isValidStrategy hD hrun hex, rfl⟩
  have hS_bdd : BddAbove S := ⟨D.arcCount, fun k ⟨P, hP, hk⟩ ↦ hk ▸ Digraph.arcCount_mono hP.1.1⟩
  have hR_eq : R = {r : ℕ | ∃ k ∈ S, r = (∑ v, initPop ι v) - 2 * k} := by
    ext r; constructor
    · rintro ⟨strat, ⟨s', hrun, hex⟩, rfl⟩
      exact ⟨_, ⟨predatorArcs strat, isValidExitArcSet_of_isValidStrategy hD hrun hex, rfl⟩,
        by rw [residualPop_eq hrun, sum_pop_eq_of_runMoves hD hrun]⟩
    · rintro ⟨k, ⟨P, hP, rfl⟩, rfl⟩
      obtain ⟨strat, hvalid, _, hres⟩ := exists_isValidStrategy_of_isValidExitArcSet hD hP
      exact ⟨strat, hvalid, hres⟩
  have hsSup_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  change sInf R = _
  rw [hR_eq]
  refine le_antisymm (Nat.sInf_le ⟨sSup S, hsSup_mem, rfl⟩)
    (le_csInf ⟨_, sSup S, hsSup_mem, rfl⟩ ?_)
  rintro r ⟨k, hkS, rfl⟩
  have := le_csSup hS_bdd hkS; omega

/-- **Exact arc-set characterization**: `orientedGrogNumber D ι` equals initial total population
minus twice the maximum arc count of a valid arc set. -/
theorem orientedGrogNumber_eq_sub_two_mul_sSup {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (ι : V ≃ Fin (Fintype.card V)) :
    orientedGrogNumber D ι =
      (∑ v, initPop ι v) - 2 * sSup {k : ℕ | ∃ P, IsValidArcSet D ι P ∧ P.arcCount = k} := by
  rw [orientedGrogNumber_eq_sub_two_mul_sSup_exit hD ι]; congr 2; apply le_antisymm
  · refine csSup_le (let ⟨strat, s', hrun, hex⟩ := exists_validStrategy D ι
      ⟨_, predatorArcs strat, isValidExitArcSet_of_isValidStrategy hD hrun hex, rfl⟩) ?_
    rintro k ⟨P, hP, rfl⟩
    exact le_csSup ⟨D.arcCount, fun m ⟨Q, hQ, hm⟩ ↦ hm ▸ Digraph.arcCount_mono hQ.1⟩
      ⟨P, hP.1, rfl⟩
  · refine csSup_le ⟨0, ⊥, ⟨bot_le, fun v ↦ by simp⟩, Digraph.arcCount_bot⟩ ?_
    rintro k ⟨P, hP, rfl⟩
    obtain ⟨P', hle, hP'⟩ := exists_isValidExitArcSet_of_isValidArcSet hD hP
    exact le_trans (Digraph.arcCount_mono hle)
      (le_csSup ⟨D.arcCount, fun m ⟨Q, hQ, hm⟩ ↦ hm ▸ Digraph.arcCount_mono hQ.1.1⟩
        ⟨P', hP', rfl⟩)

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeSet.ncard = #H.edgeFinset := by rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Equivalence between `IsValidArcSet D ι` and degree-bounded subgraphs `H ≤ G`. -/
noncomputable def simpleGraph_validArcSet_equiv {V : Type*} [Fintype V]
    {D : Digraph V} {G : SimpleGraph V} (hD : D.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) :
    {P : Digraph V // IsValidArcSet D ι P} ≃
      {H : SimpleGraph V // H ≤ G ∧ ∀ v, (H.neighborSet v).ncard ≤ initPop ι v} where
  toFun P := by
    refine ⟨P.1.toSimpleGraphInclusive, fun u v huv ↦ hD.2 ▸
      ⟨huv.1, huv.2.elim (fun h ↦ .inl (P.2.1 h)) (fun h ↦ .inr (P.2.1 h))⟩, fun v ↦ ?_⟩
    classical
    have hPor : P.1.IsOrientationOf P.1.toSimpleGraphInclusive := ⟨hD.1.anti P.2.1, rfl⟩
    rw [SimpleGraph.ncard_neighborSet, ← hPor.outDegree_add_inDegree v]; exact P.2.2 v
  invFun H := by
    refine ⟨D ⊓ H.1.toDigraph, inf_le_left, fun v ↦ ?_⟩
    classical
    have hHor : (D ⊓ H.1.toDigraph).IsOrientationOf H.1 := by
      refine ⟨hD.1.anti inf_le_left, ?_⟩
      ext u w
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.inf_adj,
        SimpleGraph.toDigraph_adj]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim And.right fun h1 ↦ h1.2.symm, fun huw ↦ ⟨huw.ne,
        (hD.adj_or_adj_of_adj (H.2.1 huw)).elim (fun h ↦ .inl ⟨h, huw⟩)
          (fun h ↦ .inr ⟨h, huw.symm⟩)⟩⟩
    rw [hHor.outDegree_add_inDegree v, ← SimpleGraph.ncard_neighborSet]; exact H.2.2 v
  left_inv P := by
    ext u v
    simp only [Digraph.inf_adj, SimpleGraph.toDigraph_adj, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨hDuv, _, h⟩ ↦ h.elim id fun hvu ↦ (hD.1.not_adj_symm hDuv (P.2.1 hvu)).elim,
      fun hPuv ↦ ⟨P.2.1 hPuv, hD.isLoopless.ne_of_adj (P.2.1 hPuv), .inl hPuv⟩⟩
  right_inv H := by
    ext u v; simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Digraph.inf_adj,
      SimpleGraph.toDigraph_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim And.right fun h1 ↦ h1.2.symm, fun huv ↦ ⟨huv.ne,
      (hD.adj_or_adj_of_adj (H.2.1 huv)).elim (fun h ↦ .inl ⟨h, huv⟩)
        (fun h ↦ .inr ⟨h, huv.symm⟩)⟩⟩

/-- `simpleGraph_validArcSet_equiv` preserves arc/edge count. -/
theorem simpleGraph_validArcSet_equiv_arcCount {V : Type*} [Fintype V]
    {D : Digraph V} {G : SimpleGraph V} (hD : D.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) (P : {P : Digraph V // IsValidArcSet D ι P}) :
    P.1.arcCount = (simpleGraph_validArcSet_equiv hD ι P).1.edgeSet.ncard := by
  classical
  have hPor : P.1.IsOrientationOf (simpleGraph_validArcSet_equiv hD ι P).1 :=
    ⟨hD.1.anti P.2.1, rfl⟩
  rw [hPor.arcCount_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]

/-- Simple-graph characterization of `orientedGrogNumber D ι`. -/
theorem orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph {V : Type*} [Fintype V]
    {D : Digraph V} {G : SimpleGraph V} (hD : D.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) :
    orientedGrogNumber D ι =
      (∑ v, initPop ι v) -
        2 * sSup {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
          (∀ v, (H.neighborSet v).ncard ≤ initPop ι v) ∧ H.edgeSet.ncard = k} := by
  rw [orientedGrogNumber_eq_sub_two_mul_sSup hD.isLoopless ι]
  have hset : {k : ℕ | ∃ P, IsValidArcSet D ι P ∧ P.arcCount = k} =
      {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧
        (∀ v, (H.neighborSet v).ncard ≤ initPop ι v) ∧ H.edgeSet.ncard = k} := by
    ext k; constructor
    · rintro ⟨P, hP, rfl⟩
      exact ⟨_, (simpleGraph_validArcSet_equiv hD ι ⟨P, hP⟩).2.1,
        (simpleGraph_validArcSet_equiv hD ι ⟨P, hP⟩).2.2,
        (simpleGraph_validArcSet_equiv_arcCount hD ι ⟨P, hP⟩).symm⟩
    · rintro ⟨H, hHG, hdeg, rfl⟩
      let e := (simpleGraph_validArcSet_equiv hD ι).symm ⟨H, hHG, hdeg⟩
      exact ⟨e.1, e.2, by simpa [e] using simpleGraph_validArcSet_equiv_arcCount hD ι e⟩
  rw [hset]

/-- **Orientation invariance**: for a fixed indexing `ι`, `orientedGrogNumber D ι` does not depend
on the orientation `D` of `G`. -/
theorem orientedGrogNumber_eq_of_isOrientationOf {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D₁ D₂ : Digraph V} (h₁ : D₁.IsOrientationOf G) (h₂ : D₂.IsOrientationOf G)
    (ι : V ≃ Fin (Fintype.card V)) :
    orientedGrogNumber D₁ ι = orientedGrogNumber D₂ ι := by
  rw [orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph h₁ ι,
    orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph h₂ ι]

end ArcSetCharacterization

section PaperLemmas

/-- On a connected simple graph with `2 ≤ |V|`, any exit state reached from `initState D ι` has a
vertex with residual population `0` and a vertex with positive residual population. -/
theorem exists_zero_and_pos_residualPop {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {D : Digraph V}
    (hD : D.IsOrientationOf G) (ι : V ≃ Fin (Fintype.card V))
    {strat : List (V × Finset V)} {s' : GrogState V}
    (hrun : runMoves (initState D ι) strat = some s') (hex : IsExitState s') :
    ∃ v₁ v₂ : V, s'.pop v₁ = 0 ∧ 0 < s'.pop v₂ := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let u₁ : V := ι.symm ⟨0, by omega⟩
  have hu₁_pop : initPop ι u₁ = 1 := by simp [u₁]
  obtain ⟨w, huw⟩ := (G.degree_pos_iff_exists_adj u₁).mp
    (hconn.preconnected.degree_pos_of_nontrivial u₁)
  have hrem_eq := (runMoves_invariant strat (initState D ι) s' hD.isLoopless hrun).2.1
  have hpop_u₁ := pop_eq_initPop_sub_of_runMoves hD.isLoopless hrun u₁
  have hle_u₁ : (predatorArcs strat).outDegree u₁ + (predatorArcs strat).inDegree u₁ ≤ 1 := by
    have := (isValidArcSet_of_runMoves hD.isLoopless hrun).2 u₁; omega
  have hv₁ : ∃ v₁ : V, s'.pop v₁ = 0 := by
    by_cases hzero : s'.pop u₁ = 0
    · exact ⟨u₁, hzero⟩
    · have hdeg0 : (predatorArcs strat).outDegree u₁ + (predatorArcs strat).inDegree u₁ = 0 := by
        omega
      have hno_out : ¬ (predatorArcs strat).Adj u₁ w := fun h ↦ by
        have := Digraph.outDegree_pos_iff.mpr ⟨w, h⟩; omega
      have hno_in : ¬ (predatorArcs strat).Adj w u₁ := fun h ↦ by
        have := Digraph.inDegree_pos_iff.mpr ⟨w, h⟩; omega
      rcases hD.adj_or_adj_of_adj huw with hduw | hdwu
      · have hs'uw : s'.rem.Adj u₁ w := by
          rw [hrem_eq, Digraph.sdiff_adj, initState_rem]; exact ⟨hduw, hno_out⟩
        rcases (isExitState_iff s').mp hex u₁ w hs'uw with h | h
        · exact (hzero h).elim
        · exact ⟨w, h⟩
      · have hs'wu : s'.rem.Adj w u₁ := by
          rw [hrem_eq, Digraph.sdiff_adj, initState_rem]; exact ⟨hdwu, hno_in⟩
        rcases (isExitState_iff s').mp hex w u₁ hs'wu with h | h
        · exact ⟨w, h⟩
        · exact (hzero h).elim
  let v₂ : V := ι.symm ⟨Fintype.card V - 1, by omega⟩
  have hv₂_init : initPop ι v₂ = Fintype.card V := by simp [v₂]; omega
  have hP_le_D : (predatorArcs strat).outDegree v₂ + (predatorArcs strat).inDegree v₂ ≤
      D.outDegree v₂ + D.inDegree v₂ :=
    Nat.add_le_add (Digraph.outDegree_mono (predatorArcs_le_of_runMoves hD.isLoopless hrun) v₂)
      (Digraph.inDegree_mono (predatorArcs_le_of_runMoves hD.isLoopless hrun) v₂)
  have hD_deg := hD.outDegree_add_inDegree v₂
  have hG_deg := G.degree_lt_card_verts v₂
  have hv₂_pos : 0 < s'.pop v₂ := by
    rw [pop_eq_initPop_sub_of_runMoves hD.isLoopless hrun v₂, hv₂_init]; omega
  obtain ⟨v₁, hv₁_zero⟩ := hv₁
  exact ⟨v₁, v₂, hv₁_zero, hv₂_pos⟩

/-- Parity conservation: for any valid strategy on a loopless digraph, `residualPop D ι strat`
has the same parity as `∑ i ∈ Finset.Icc 1 |V|, i`. -/
theorem residualPop_even_iff {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)}
    (hstrat : IsValidStrategy D ι strat) :
    Even (residualPop D ι strat) ↔ Even (∑ i ∈ Finset.Icc 1 (Fintype.card V), i) := by
  obtain ⟨s', hrun, _⟩ := hstrat
  rw [residualPop_eq hrun, sum_pop_eq_of_runMoves hD hrun, sum_initPop_eq_sum_Icc]
  have htot : ∑ v, (s'.pop v +
      ((predatorArcs strat).outDegree v + (predatorArcs strat).inDegree v)) =
      ∑ v, initPop ι v := Finset.sum_congr rfl fun v _ ↦ by
    simpa [initState_pop] using (runMoves_invariant strat (initState D ι) s' hD hrun).2.2 v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    (predatorArcs strat).sum_outDegree_eq_arcCount,
    (predatorArcs strat).sum_inDegree_eq_arcCount, sum_initPop_eq_sum_Icc] at htot
  rw [Nat.even_sub (by omega)]; simp

/-- Predator-arc conservation (multiplicative form): `2 * (predatorArcs strat).arcCount` equals
`(∑ i ∈ Finset.Icc 1 |V|, i) - residualPop D ι strat`. -/
theorem predatorArcCount_eq {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)} {s' : GrogState V}
    (hrun : runMoves (initState D ι) strat = some s') :
    2 * (predatorArcs strat).arcCount =
      (∑ i ∈ Finset.Icc 1 (Fintype.card V), i) - residualPop D ι strat := by
  have htot : ∑ v, (s'.pop v +
      ((predatorArcs strat).outDegree v + (predatorArcs strat).inDegree v)) =
      ∑ v, initPop ι v := Finset.sum_congr rfl fun v _ ↦ by
    simpa [initState_pop] using (runMoves_invariant strat (initState D ι) s' hD hrun).2.2 v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    (predatorArcs strat).sum_outDegree_eq_arcCount,
    (predatorArcs strat).sum_inDegree_eq_arcCount, sum_initPop_eq_sum_Icc,
    ← residualPop_eq hrun] at htot
  omega

/-- Predator-arc conservation (division form): `(predatorArcs strat).arcCount` equals half the
difference between `∑ i ∈ Finset.Icc 1 |V|, i` and `residualPop D ι strat`. -/
theorem predatorArcCount_eq_div_two {V : Type*} [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {ι : V ≃ Fin (Fintype.card V)} {strat : List (V × Finset V)} {s' : GrogState V}
    (hrun : runMoves (initState D ι) strat = some s') :
    (predatorArcs strat).arcCount =
      ((∑ i ∈ Finset.Icc 1 (Fintype.card V), i) - residualPop D ι strat) / 2 := by
  rw [← predatorArcCount_eq hD hrun]; omega

end PaperLemmas

section GreedyDisproof

private def gadget7AdjBool (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 2, 0 | 3, 0 | 4, 0 => true
  | 2, 1 | 3, 1 | 4, 1 => true
  | 4, 2 | 2, 3 | 3, 4 => true
  | 3, 5 | 5, 4 | 4, 6 => true
  | _, _ => false

/-- The 7-vertex oriented counterexample `Gadget 7` (12 arcs) separating optimal and greedy grog
numbers. -/
def gadget7Digraph : Digraph (Fin 7) where Adj u v := gadget7AdjBool u v = true

private instance : DecidableRel gadget7Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gadget7AdjBool u v = true))

/-- Underlying simple graph of `Gadget 7`. -/
def gadget7Graph : SimpleGraph (Fin 7) := gadget7Digraph.toSimpleGraphInclusive

/-- `gadget7Digraph` is an orientation of `gadget7Graph`. -/
theorem gadget7Digraph_isOrientationOf : gadget7Digraph.IsOrientationOf gadget7Graph :=
  ⟨fun u v huv hvu ↦
    (by decide : ∀ a b : Fin 7, gadget7AdjBool a b = true → ¬ gadget7AdjBool b a = true)
      u v huv hvu,
    rfl⟩

/-- `gadget7Graph` is connected (vertex `4` is universal). -/
theorem gadget7Graph_connected : gadget7Graph.Connected := by
  have hadj4 : ∀ v : Fin 7, v ≠ 4 → gadget7AdjBool 4 v = true ∨ gadget7AdjBool v 4 = true := by
    decide
  have hreach4 : ∀ v : Fin 7, gadget7Graph.Reachable 4 v := fun v ↦ by
    by_cases hv : v = 4
    · subst hv; exact .refl _
    · exact SimpleGraph.Adj.reachable ⟨Ne.symm hv, hadj4 v hv⟩
  exact ⟨fun u v ↦ (hreach4 u).symm.trans (hreach4 v)⟩

private theorem gadget7_init_sum : ∑ v : Fin 7, initPop (Equiv.refl (Fin 7)) v = 28 := by
  simpa using sum_initPop_eq (Equiv.refl (Fin 7))

private theorem gadget7_out5 : gadget7Digraph.outDegree 5 = 1 := by
  rw [Digraph.outDegree_eq_card_filter]; decide

private theorem gadget7_in5 : gadget7Digraph.inDegree 5 = 1 := by
  rw [Digraph.inDegree_eq_card_filter]; decide

private theorem gadget7_out6 : gadget7Digraph.outDegree 6 = 0 := by
  rw [Digraph.outDegree_eq_card_filter]; decide

private theorem gadget7_in6 : gadget7Digraph.inDegree 6 = 1 := by
  rw [Digraph.inDegree_eq_card_filter]; decide

/-- Every valid arc set in `gadget7Digraph` has at most `9` arcs. -/
theorem gadget7_arcCount_le_nine {P : Digraph (Fin 7)}
    (hP : IsValidArcSet gadget7Digraph (Equiv.refl (Fin 7)) P) : P.arcCount ≤ 9 := by
  have hd0 : P.outDegree 0 + P.inDegree 0 ≤ 1 := (hP.2 0).trans (by rfl)
  have hd1 : P.outDegree 1 + P.inDegree 1 ≤ 2 := (hP.2 1).trans (by rfl)
  have hd2 : P.outDegree 2 + P.inDegree 2 ≤ 3 := (hP.2 2).trans (by rfl)
  have hd3 : P.outDegree 3 + P.inDegree 3 ≤ 4 := (hP.2 3).trans (by rfl)
  have hd4 : P.outDegree 4 + P.inDegree 4 ≤ 5 := (hP.2 4).trans (by rfl)
  have hd5 : P.outDegree 5 + P.inDegree 5 ≤ 2 := by
    have := Digraph.outDegree_mono hP.1 5; have := Digraph.inDegree_mono hP.1 5
    rw [gadget7_out5] at *; rw [gadget7_in5] at *; omega
  have hd6 : P.outDegree 6 + P.inDegree 6 ≤ 1 := by
    have := Digraph.outDegree_mono hP.1 6; have := Digraph.inDegree_mono hP.1 6
    rw [gadget7_out6] at *; rw [gadget7_in6] at *; omega
  have hsum : 2 * P.arcCount = ∑ v : Fin 7, (P.outDegree v + P.inDegree v) := by
    rw [Finset.sum_add_distrib, P.sum_outDegree_eq_arcCount, P.sum_inDegree_eq_arcCount]; omega
  have hexp : ∑ v : Fin 7, (P.outDegree v + P.inDegree v) =
      (P.outDegree 0 + P.inDegree 0) + (P.outDegree 1 + P.inDegree 1) +
        (P.outDegree 2 + P.inDegree 2) + (P.outDegree 3 + P.inDegree 3) +
        (P.outDegree 4 + P.inDegree 4) + (P.outDegree 5 + P.inDegree 5) +
        (P.outDegree 6 + P.inDegree 6) := by simp [Fin.sum_univ_succ]; ring
  omega

private def gadget7OptArcBool (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 4, 0 | 4, 2 | 4, 6 | 3, 1 | 3, 4 | 3, 5 | 2, 1 | 2, 3 | 5, 4 => true
  | _, _ => false

private def gadget7OptDigraph : Digraph (Fin 7) where Adj u v := gadget7OptArcBool u v = true

private instance : DecidableRel gadget7OptDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (gadget7OptArcBool u v = true))

private theorem gadget7Opt_valid :
    IsValidArcSet gadget7Digraph (Equiv.refl (Fin 7)) gadget7OptDigraph := by
  refine ⟨fun u v huv ↦
    (by decide : ∀ a b : Fin 7, gadget7OptArcBool a b = true → gadget7AdjBool a b = true) u v huv,
    fun v ↦ ?_⟩
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide

private theorem gadget7Opt_arcCount : gadget7OptDigraph.arcCount = 9 := by
  rw [Digraph.arcCount_eq_card_filter]; decide

/-- `orientedGrogNumber gadget7Digraph (Equiv.refl (Fin 7)) = 10`. -/
theorem orientedGrogNumber_gadget7Digraph :
    orientedGrogNumber gadget7Digraph (Equiv.refl (Fin 7)) = 10 := by
  have heq := orientedGrogNumber_eq_sub_two_mul_sSup (D := gadget7Digraph)
    (ι := (Equiv.refl (Fin 7) : Fin 7 ≃ Fin (Fintype.card (Fin 7))))
    gadget7Digraph_isOrientationOf.isLoopless
  rw [heq, gadget7_init_sum]
  set S := {k : ℕ | ∃ P, IsValidArcSet gadget7Digraph (Equiv.refl (Fin 7)) P ∧ P.arcCount = k}
  have hsSup : sSup S = 9 := le_antisymm
    (csSup_le ⟨9, gadget7OptDigraph, gadget7Opt_valid, gadget7Opt_arcCount⟩
      fun _ ⟨_, hP, h⟩ ↦ h ▸ gadget7_arcCount_le_nine hP)
    (le_csSup ⟨gadget7Digraph.arcCount, fun _ ⟨_, hP, hm⟩ ↦ hm ▸ Digraph.arcCount_mono hP.1⟩
      ⟨gadget7OptDigraph, gadget7Opt_valid, gadget7Opt_arcCount⟩)
  rw [hsSup]

private theorem gadget7_nine_arcs_forced {P : Digraph (Fin 7)}
    (hP : IsValidArcSet gadget7Digraph (Equiv.refl (Fin 7)) P) (hcard : P.arcCount = 9) :
    P.Adj 4 2 ∧ P.Adj 2 3 ∧ P.Adj 3 4 ∧ P.Adj 5 4 := by
  classical
  have hin0 : P.inDegree 0 ≤ 1 := Nat.le_trans (Nat.le_add_left _ _) (hP.2 0)
  have hin1 : P.inDegree 1 ≤ 2 := Nat.le_trans (Nat.le_add_left _ _) (hP.2 1)
  let B : Finset (Fin 7 × Fin 7) := {(4, 2), (2, 3), (3, 4), (3, 5), (5, 4), (4, 6)}
  have hB_card : B.card = 6 := by decide
  let P_arc : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun p ↦ P.Adj p.1 p.2
  have hP_arc_card : P_arc.card = 9 := by
    rw [← hcard, Digraph.arcCount_eq_card_filter]
  have hsplit : ∀ x y : Fin 7, gadget7AdjBool x y = true → y = 0 ∨ y = 1 ∨ (x, y) ∈ B := by
    decide
  let A0 : Finset (Fin 7 × Fin 7) :=
    (Finset.univ.filter fun x : Fin 7 ↦ P.Adj x 0).map
      ⟨fun x ↦ (x, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let A1 : Finset (Fin 7 × Fin 7) :=
    (Finset.univ.filter fun x : Fin 7 ↦ P.Adj x 1).map
      ⟨fun x ↦ (x, 1), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let Bf := B.filter fun p ↦ P.Adj p.1 p.2
  have hsub : P_arc ⊆ A0 ∪ A1 ∪ Bf := by
    intro ⟨x, y⟩ hp
    have hpxy : P.Adj x y := (Finset.mem_filter.mp hp).2
    rcases hsplit x y (hP.1 hpxy) with rfl | rfl | hB
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpxy⟩, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpxy⟩, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, hpxy⟩)
  have hin0_card : (Finset.univ.filter fun x : Fin 7 ↦ P.Adj x 0).card = P.inDegree 0 := by
    rw [Digraph.inDegree_eq_card_filter]
  have hin1_card : (Finset.univ.filter fun x : Fin 7 ↦ P.Adj x 1).card = P.inDegree 1 := by
    rw [Digraph.inDegree_eq_card_filter]
  have hcard_le : P_arc.card ≤ P.inDegree 0 + P.inDegree 1 + Bf.card := by
    have hc := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (A0 ∪ A1) Bf
    have hu2 := Finset.card_union_le A0 A1
    have hA0 : A0.card = P.inDegree 0 := by rw [Finset.card_map, hin0_card]
    have hA1 : A1.card = P.inDegree 1 := by rw [Finset.card_map, hin1_card]
    omega
  have hB_filt_eq : Bf = B :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hmem : ∀ p ∈ B, P.Adj p.1 p.2 := fun p hp ↦ by
    rw [← hB_filt_eq] at hp; exact (Finset.mem_filter.mp hp).2
  exact ⟨hmem (4, 2) (by simp [B]), hmem (2, 3) (by simp [B]),
    hmem (3, 4) (by simp [B]), hmem (5, 4) (by simp [B])⟩

private def Gadget7Invariant (s : GrogState (Fin 7)) : Prop :=
  (∀ x : Fin 7, x = 2 ∨ x = 3 ∨ x = 4 → ∀ y : Fin 7, s.rem.Adj x y ↔ gadget7Digraph.Adj x y) ∧
  (∀ y : Fin 7, ¬ s.rem.Adj 0 y ∧ ¬ s.rem.Adj 1 y ∧ ¬ s.rem.Adj 6 y) ∧
  (∀ y : Fin 7, s.rem.Adj 5 y ↔ s.rem.Adj 5 4 ∧ y = 4) ∧
  s.pop 0 = 1 ∧ s.pop 1 = 2 ∧ s.pop 2 = 3 ∧ s.pop 3 = 4 ∧
  (s.rem.Adj 5 4 → s.pop 4 = 5) ∧ (¬ s.rem.Adj 5 4 → s.pop 4 = 4) ∧
  (s.rem.Adj 5 4 → s.pop 5 = 6) ∧ (¬ s.rem.Adj 5 4 → s.pop 5 = 5) ∧
  s.pop 6 = 7

private theorem gadget7_no_greedy_nine_aux :
    ∀ (rest : List (Fin 7 × Finset (Fin 7))) (s s' : GrogState (Fin 7)),
      s.rem.IsLoopless → Gadget7Invariant s → runGreedyMoves s rest = some s' →
      IsExitState s' → (predatorArcs rest).Adj 4 2 → (predatorArcs rest).Adj 2 3 →
      (predatorArcs rest).Adj 3 4 → (s.rem.Adj 5 4 → (predatorArcs rest).Adj 5 4) → False := by
  intro rest
  induction rest with
  | nil => intro s s' _ _ _ _ h42 _ _ _; simp at h42
  | cons hd tl ih =>
    intro s s' hloop hinv hrun hex h42 h23 h34 h54
    rcases hd with ⟨u, S⟩
    rw [runGreedyMoves_cons_eq_some] at hrun
    rcases hrun with ⟨⟨hm, hcard_greedy⟩, htl⟩
    have hrun_tl := runMoves_eq_of_runGreedyMoves_eq htl
    obtain ⟨hrem234, h016, h5, hp0, hp1, hp2, hp3, hp4a, hp4b, hp5a, hp5b, hp6⟩ := hinv
    have hpop_pos : ∀ y : Fin 7, 0 < s.pop y := by
      have hp4' : 0 < s.pop 4 := by
        by_cases hr : s.rem.Adj 5 4 <;> [have := hp4a hr; have := hp4b hr] <;> omega
      have hp5' : 0 < s.pop 5 := by
        by_cases hr : s.rem.Adj 5 4 <;> [have := hp5a hr; have := hp5b hr] <;> omega
      intro y
      have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by
        fin_cases y <;> simp
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have htl_inv := runMoves_invariant tl (applyMove s u S) s'
      (hloop.anti (applyMove_rem_le s u S)) hrun_tl
    have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
      fin_cases u <;> simp
    rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨w, hw⟩ := hm.1; exact (h016 w).1 (hm.2.2 w hw).1
    · obtain ⟨w, hw⟩ := hm.1; exact (h016 w).2.1 (hm.2.2 w hw).1
    · have hD2 : ∀ y : Fin 7, gadget7Digraph.Adj 2 y ↔ y ∈ ({0, 1, 3} : Finset (Fin 7)) := by
        decide
      have havail : availOutFinset s 2 = {0, 1, 3} := by
        ext y; rw [mem_availOutFinset_iff, hrem234 2 (.inl rfl) y, hD2 y]
        exact ⟨And.left, fun hy ↦ ⟨hy, hpop_pos y⟩⟩
      rw [havail, hp2] at hcard_greedy
      have hScard : S.card = 3 := by simpa using hcard_greedy
      have h42_tl : (predatorArcs tl).Adj 4 2 := by
        rw [predatorArcs_cons] at h42; exact h42.elim (fun h ↦ absurd h.1 (by decide)) id
      have := Digraph.inDegree_pos_iff.mpr ⟨4, h42_tl⟩
      have := htl_inv.2.2 2; rw [applyMove_pop_self, hp2, hScard] at this; omega
    · have hD3 : ∀ y : Fin 7, gadget7Digraph.Adj 3 y ↔ y ∈ ({0, 1, 4, 5} : Finset (Fin 7)) := by
        decide
      have havail : availOutFinset s 3 = {0, 1, 4, 5} := by
        ext y; rw [mem_availOutFinset_iff, hrem234 3 (.inr (.inl rfl)) y, hD3 y]
        exact ⟨And.left, fun hy ↦ ⟨hy, hpop_pos y⟩⟩
      rw [havail, hp3] at hcard_greedy
      have hScard : S.card = 4 := by simpa using hcard_greedy
      have h23_tl : (predatorArcs tl).Adj 2 3 := by
        rw [predatorArcs_cons] at h23; exact h23.elim (fun h ↦ absurd h.1 (by decide)) id
      have := Digraph.inDegree_pos_iff.mpr ⟨2, h23_tl⟩
      have := htl_inv.2.2 3; rw [applyMove_pop_self, hp3, hScard] at this; omega
    · have hD4 : ∀ y : Fin 7, gadget7Digraph.Adj 4 y ↔ y ∈ ({0, 1, 2, 6} : Finset (Fin 7)) := by
        decide
      have havail : availOutFinset s 4 = {0, 1, 2, 6} := by
        ext y; rw [mem_availOutFinset_iff, hrem234 4 (.inr (.inr rfl)) y, hD4 y]
        exact ⟨And.left, fun hy ↦ ⟨hy, hpop_pos y⟩⟩
      have hcard4 : ({0, 1, 2, 6} : Finset (Fin 7)).card = 4 := by decide
      rw [havail, hcard4] at hcard_greedy
      have h34_tl : (predatorArcs tl).Adj 3 4 := by
        rw [predatorArcs_cons] at h34; exact h34.elim (fun h ↦ absurd h.1 (by decide)) id
      have hpop4_tl := htl_inv.2.2 4
      by_cases hadj54 : s.rem.Adj 5 4
      · classical
        have hScard : S.card = 4 := by have := hp4a hadj54; omega
        have h54_all := h54 hadj54
        have h54_tl : (predatorArcs tl).Adj 5 4 := by
          rw [predatorArcs_cons] at h54_all
          exact h54_all.elim (fun h ↦ absurd h.1 (by decide)) id
        have hin4 : 2 ≤ (predatorArcs tl).inDegree 4 := by
          rw [Digraph.inDegree_eq_card_filter]
          have hsub : ({3, 5} : Finset (Fin 7)) ⊆ Finset.univ.filter fun x ↦
              (predatorArcs tl).Adj x 4 := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with rfl | rfl <;> assumption
          exact (by decide : ({3, 5} : Finset (Fin 7)).card = 2) ▸ Finset.card_le_card hsub
        rw [applyMove_pop_self, hp4a hadj54, hScard] at hpop4_tl; omega
      · have hScard : S.card = 4 := by have := hp4b hadj54; omega
        have := Digraph.inDegree_pos_iff.mpr ⟨3, h34_tl⟩
        rw [applyMove_pop_self, hp4b hadj54, hScard] at hpop4_tl; omega
    · have hrem54 : s.rem.Adj 5 4 := by
        obtain ⟨w, hw⟩ := hm.1; exact ((h5 w).mp (hm.2.2 w hw).1).1
      have hS_eq : S = {4} := by
        have havail : availOutFinset s 5 = {4} := by
          ext z; rw [mem_availOutFinset_iff, h5 z]
          exact ⟨fun hz ↦ by simp [hz.1.2], fun hz ↦ by
            rw [Finset.mem_singleton.mp hz]; exact ⟨⟨hrem54, rfl⟩, hpop_pos 4⟩⟩
        rw [havail, Finset.card_singleton, hp5a hrem54] at hcard_greedy
        have hScard : S.card = 1 := by omega
        have hS_sub : S ⊆ ({4} : Finset (Fin 7)) := by
          rw [← havail]; exact (isValidMove_iff_subset_availOutFinset s 5 S).mp hm |>.2.2
        exact Finset.eq_of_subset_of_card_le hS_sub (by simp [hScard])
      subst hS_eq
      have hnot54 : ¬ (applyMove s 5 {4}).rem.Adj 5 4 := by simp
      have hinv1 : Gadget7Invariant (applyMove s 5 {4}) := by
        refine ⟨fun x hx y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, ?_, ?_, ?_, ?_,
          fun h ↦ (hnot54 h).elim, fun _ ↦ ?_, fun h ↦ (hnot54 h).elim, fun _ ↦ ?_, ?_⟩
        · have hne : x ≠ 5 := by rcases hx with rfl | rfl | rfl <;> decide
          rw [applyMove_rem_adj, hrem234 x hx y]; simp [hne]
        · exact ⟨fun h ↦ (h016 y).1 h.1, fun h ↦ (h016 y).2.1 h.1, fun h ↦ (h016 y).2.2 h.1⟩
        · rw [applyMove_rem_adj, applyMove_rem_adj]
          exact ⟨fun ⟨h1, h2⟩ ↦ by
              have hy4 : y = 4 := ((h5 y).mp h1).2
              exact (h2 ⟨rfl, by simp [hy4]⟩).elim,
            fun ⟨⟨_, h2⟩, _⟩ ↦ (h2 ⟨rfl, by simp⟩).elim⟩
        · simp [applyMove_pop_of_ne_notMem, hp0]
        · simp [applyMove_pop_of_ne_notMem, hp1]
        · simp [applyMove_pop_of_ne_notMem, hp2]
        · simp [applyMove_pop_of_ne_notMem, hp3]
        · rw [applyMove_pop_mem s 5 {4} (by decide) (by simp), hp4a hrem54]
        · rw [applyMove_pop_self, Finset.card_singleton, hp5a hrem54]
        · simp [applyMove_pop_of_ne_notMem, hp6]
      have h42_tl : (predatorArcs tl).Adj 4 2 := by
        rw [predatorArcs_cons] at h42; exact h42.elim (fun h ↦ absurd h.1 (by decide)) id
      have h23_tl : (predatorArcs tl).Adj 2 3 := by
        rw [predatorArcs_cons] at h23; exact h23.elim (fun h ↦ absurd h.1 (by decide)) id
      have h34_tl : (predatorArcs tl).Adj 3 4 := by
        rw [predatorArcs_cons] at h34; exact h34.elim (fun h ↦ absurd h.1 (by decide)) id
      exact ih (applyMove s 5 {4}) s' (hloop.anti (applyMove_rem_le s 5 {4})) hinv1 htl hex
        h42_tl h23_tl h34_tl (fun h ↦ (hnot54 h).elim)
    · obtain ⟨w, hw⟩ := hm.1; exact (h016 w).2.2 (hm.2.2 w hw).1

private def gadget7GreedyStrat : List (Fin 7 × Finset (Fin 7)) :=
  [(2, {0, 1, 3}), (4, {1, 6}), (3, {4, 5}), (5, {4})]

private theorem gadget7GreedyStrat_valid :
    IsGreedyStrategy gadget7Digraph (Equiv.refl (Fin 7)) gadget7GreedyStrat ∧
      residualPop gadget7Digraph (Equiv.refl (Fin 7)) gadget7GreedyStrat = 12 := by
  let s₀ := initState gadget7Digraph (Equiv.refl (Fin 7))
  let s₁ := applyMove s₀ 2 {0, 1, 3}
  let s₂ := applyMove s₁ 4 {1, 6}
  let s₃ := applyMove s₂ 3 {4, 5}
  let s₄ := applyMove s₃ 5 {4}
  have hp0 : ∀ v : Fin 7, s₀.pop v = ![1, 2, 3, 4, 5, 6, 7] v := fun v ↦ by
    fin_cases v <;> decide
  have hp1 : ∀ v : Fin 7, s₁.pop v = ![0, 1, 0, 3, 5, 6, 7] v := fun v ↦ by
    rw [applyMove_pop_eq, hp0 2, hp0 v]; fin_cases v <;> decide
  have hp2 : ∀ v : Fin 7, s₂.pop v = ![0, 0, 0, 3, 3, 6, 6] v := fun v ↦ by
    rw [applyMove_pop_eq, hp1 4, hp1 v]; fin_cases v <;> decide
  have hp3 : ∀ v : Fin 7, s₃.pop v = ![0, 0, 0, 1, 2, 5, 6] v := fun v ↦ by
    rw [applyMove_pop_eq, hp2 3, hp2 v]; fin_cases v <;> decide
  have hp4 : ∀ v : Fin 7, s₄.pop v = ![0, 0, 0, 1, 1, 4, 6] v := fun v ↦ by
    rw [applyMove_pop_eq, hp3 5, hp3 v]; fin_cases v <;> decide
  have ha0 : ∀ x y : Fin 7, s₀.rem.Adj x y ↔ gadget7AdjBool x y = true := fun _ _ ↦ .rfl
  have ha1 : ∀ x y : Fin 7, s₁.rem.Adj x y ↔
      (gadget7AdjBool x y = true ∧ ¬ (x = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) :=
    fun _ _ ↦ .rfl
  have ha2 : ∀ x y : Fin 7, s₂.rem.Adj x y ↔
      ((gadget7AdjBool x y = true ∧ ¬ (x = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        ¬ (x = 4 ∧ y ∈ ({1, 6} : Finset (Fin 7)))) := fun _ _ ↦ .rfl
  have ha3 : ∀ x y : Fin 7, s₃.rem.Adj x y ↔
      (((gadget7AdjBool x y = true ∧ ¬ (x = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        ¬ (x = 4 ∧ y ∈ ({1, 6} : Finset (Fin 7)))) ∧
        ¬ (x = 3 ∧ y ∈ ({4, 5} : Finset (Fin 7)))) := fun _ _ ↦ .rfl
  have ha4 : ∀ x y : Fin 7, s₄.rem.Adj x y ↔
      ((((gadget7AdjBool x y = true ∧ ¬ (x = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        ¬ (x = 4 ∧ y ∈ ({1, 6} : Finset (Fin 7)))) ∧
        ¬ (x = 3 ∧ y ∈ ({4, 5} : Finset (Fin 7)))) ∧
        ¬ (x = 5 ∧ y ∈ ({4} : Finset (Fin 7)))) := fun _ _ ↦ .rfl
  have hm1 : IsGreedyMove s₀ 2 {0, 1, 3} := by
    have hdec : ∀ y : Fin 7, (gadget7AdjBool 2 y = true ∧ 0 < ![1, 2, 3, 4, 5, 6, 7] y) ↔
        y ∈ ({0, 1, 3} : Finset (Fin 7)) := by decide
    have hav : availOutFinset s₀ 2 = {0, 1, 3} := by
      ext y; rw [mem_availOutFinset_iff, ha0, hp0 y]; exact hdec y
    refine ⟨(isValidMove_iff_subset_availOutFinset s₀ 2 _).mpr
      ⟨by decide, by rw [hp0 2]; decide, hav ▸ Finset.Subset.rfl⟩, ?_⟩
    rw [hav, hp0 2]; decide
  have hm2 : IsGreedyMove s₁ 4 {1, 6} := by
    have hdec : ∀ y : Fin 7, ((gadget7AdjBool 4 y = true ∧
        ¬ ((4 : Fin 7) = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        0 < ![0, 1, 0, 3, 5, 6, 7] y) ↔
        y ∈ ({1, 6} : Finset (Fin 7)) := by decide
    have hav : availOutFinset s₁ 4 = {1, 6} := by
      ext y; rw [mem_availOutFinset_iff, ha1, hp1 y]; exact hdec y
    refine ⟨(isValidMove_iff_subset_availOutFinset s₁ 4 _).mpr
      ⟨by decide, by rw [hp1 4]; decide, hav ▸ Finset.Subset.rfl⟩, ?_⟩
    rw [hav, hp1 4]; decide
  have hm3 : IsGreedyMove s₂ 3 {4, 5} := by
    have hdec : ∀ y : Fin 7, (((gadget7AdjBool 3 y = true ∧
        ¬ ((3 : Fin 7) = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        ¬ ((3 : Fin 7) = 4 ∧ y ∈ ({1, 6} : Finset (Fin 7)))) ∧
        0 < ![0, 0, 0, 3, 3, 6, 6] y) ↔
        y ∈ ({4, 5} : Finset (Fin 7)) := by decide
    have hav : availOutFinset s₂ 3 = {4, 5} := by
      ext y; rw [mem_availOutFinset_iff, ha2, hp2 y]; exact hdec y
    refine ⟨(isValidMove_iff_subset_availOutFinset s₂ 3 _).mpr
      ⟨by decide, by rw [hp2 3]; decide, hav ▸ Finset.Subset.rfl⟩, ?_⟩
    rw [hav, hp2 3]; decide
  have hm4 : IsGreedyMove s₃ 5 {4} := by
    have hdec : ∀ y : Fin 7, ((((gadget7AdjBool 5 y = true ∧
        ¬ ((5 : Fin 7) = 2 ∧ y ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        ¬ ((5 : Fin 7) = 4 ∧ y ∈ ({1, 6} : Finset (Fin 7)))) ∧
        ¬ ((5 : Fin 7) = 3 ∧ y ∈ ({4, 5} : Finset (Fin 7)))) ∧
        0 < ![0, 0, 0, 1, 2, 5, 6] y) ↔
        y ∈ ({4} : Finset (Fin 7)) := by decide
    have hav : availOutFinset s₃ 5 = {4} := by
      ext y; rw [mem_availOutFinset_iff, ha3, hp3 y]; exact hdec y
    refine ⟨(isValidMove_iff_subset_availOutFinset s₃ 5 _).mpr
      ⟨by decide, by rw [hp3 5]; decide, hav ▸ Finset.Subset.rfl⟩, ?_⟩
    rw [hav, hp3 5]; decide
  have hex4 : IsExitState s₄ := (isExitState_iff s₄).mpr fun u w hadj ↦ by
    have hdec : ∀ a b : Fin 7, ((((gadget7AdjBool a b = true ∧
        ¬ (a = 2 ∧ b ∈ ({0, 1, 3} : Finset (Fin 7)))) ∧
        ¬ (a = 4 ∧ b ∈ ({1, 6} : Finset (Fin 7)))) ∧
        ¬ (a = 3 ∧ b ∈ ({4, 5} : Finset (Fin 7)))) ∧
        ¬ (a = 5 ∧ b ∈ ({4} : Finset (Fin 7)))) →
        ![0, 0, 0, 1, 1, 4, 6] a = 0 ∨ ![0, 0, 0, 1, 1, 4, 6] b = 0 := by decide
    rw [hp4 u, hp4 w]; exact hdec u w ((ha4 u w).mp hadj)
  have hrun_g : runGreedyMoves s₀ gadget7GreedyStrat = some s₄ := by
    simp only [gadget7GreedyStrat, runGreedyMoves_cons_eq_some]
    exact ⟨hm1, hm2, hm3, hm4, rfl⟩
  have hsum : ∑ v : Fin 7, s₄.pop v = 12 := by
    rw [Finset.sum_congr rfl fun v _ ↦ hp4 v]; decide
  exact ⟨⟨s₄, hrun_g, hex4⟩,
    (residualPop_eq (runMoves_eq_of_runGreedyMoves_eq hrun_g)).trans hsum⟩

/-- `greedyGrogNumber gadget7Digraph (Equiv.refl (Fin 7)) = 12`. -/
theorem greedyGrogNumber_gadget7Digraph :
    greedyGrogNumber gadget7Digraph (Equiv.refl (Fin 7)) = 12 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨gadget7GreedyStrat, gadget7GreedyStrat_valid.1, gadget7GreedyStrat_valid.2⟩
  · refine le_csInf
      ⟨12, gadget7GreedyStrat, gadget7GreedyStrat_valid.1, gadget7GreedyStrat_valid.2⟩ ?_
    rintro r ⟨strat, ⟨s', hrun_g, hex⟩, rfl⟩
    have hrun := runMoves_eq_of_runGreedyMoves_eq hrun_g
    have hP := isValidArcSet_of_runMoves gadget7Digraph_isOrientationOf.isLoopless hrun
    have hle9 := gadget7_arcCount_le_nine hP
    have hres := residualPop_eq hrun
    rw [sum_pop_eq_of_runMoves gadget7Digraph_isOrientationOf.isLoopless hrun,
      gadget7_init_sum] at hres
    by_contra hlt
    have hcard9 : (predatorArcs strat).arcCount = 9 := by omega
    obtain ⟨h42, h23, h34, h54⟩ := gadget7_nine_arcs_forced hP hcard9
    have h016_dec : ∀ y : Fin 7, ¬ gadget7AdjBool 0 y = true ∧
        ¬ gadget7AdjBool 1 y = true ∧ ¬ gadget7AdjBool 6 y = true := by
      decide
    have h5_dec : ∀ y : Fin 7, gadget7AdjBool 5 y = true ↔ gadget7AdjBool 5 4 = true ∧ y = 4 := by
      decide
    have h54_dec : gadget7AdjBool 5 4 = true := by decide
    have hinv0 : Gadget7Invariant (initState gadget7Digraph (Equiv.refl (Fin 7))) := by
      refine ⟨fun _ _ _ ↦ .rfl, fun y ↦ h016_dec y, fun y ↦ h5_dec y,
        by rfl, by rfl, by rfl, by rfl,
        fun _ ↦ by rfl, fun h ↦ absurd h54_dec h,
        fun _ ↦ by rfl, fun h ↦ absurd h54_dec h, by rfl⟩
    exact gadget7_no_greedy_nine_aux strat (initState gadget7Digraph (Equiv.refl (Fin 7))) s'
      gadget7Digraph_isOrientationOf.isLoopless hinv0 hrun_g hex h42 h23 h34 (fun _ ↦ h54)

/-- On `gadget7Digraph`, the greedy grog number (`12`) differs strictly from `orientedGrogNumber`
(`10`). -/
theorem greedyGrogNumber_gadget7_ne_orientedGrogNumber :
    greedyGrogNumber gadget7Digraph (Equiv.refl (Fin 7)) ≠
      orientedGrogNumber gadget7Digraph (Equiv.refl (Fin 7)) := by
  rw [greedyGrogNumber_gadget7Digraph, orientedGrogNumber_gadget7Digraph]; decide

/-- Disproof of greedy equivalence: `greedyGrogNumber` does not coincide with
`orientedGrogNumber` in general over finite simple connected graphs with at least two vertices. -/
theorem not_greedyGrogNumber_eq_orientedGrogNumber :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (D : Digraph V)
      (ι : V ≃ Fin (Fintype.card V)), G.Connected → 2 ≤ Fintype.card V →
      D.IsOrientationOf G → greedyGrogNumber D ι = orientedGrogNumber D ι := by
  intro h
  exact greedyGrogNumber_gadget7_ne_orientedGrogNumber
    (h (Fin 7) gadget7Graph gadget7Digraph (Equiv.refl (Fin 7))
      gadget7Graph_connected (by decide) gadget7Digraph_isOrientationOf)

end GreedyDisproof

end

end Papers.arxiv_1502_01824
