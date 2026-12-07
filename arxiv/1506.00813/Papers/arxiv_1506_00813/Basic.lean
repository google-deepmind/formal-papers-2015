module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Naduvath Sudev, Chithra Sudev,
   "On the Curling Number of Certain Graphs", arXiv:1506.00813 (v2),
   https://arxiv.org/abs/1506.00813. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-!
# Sequence Curling Numbers, Curling Subsequences, and Graph Curling Invariants

This module formalizes the foundational sequence-level and graph-level curling invariants studied
in Johan Kok, Naduvath Sudev, and Chithra Sudev, *On the Curling Number of Certain Graphs*
(`arXiv:1506.00813v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1506_00813.listPow` and `Papers.arxiv_1506_00813.seqCurlingNumber`:
  concatenation powers $Y^k$ of finite lists and the curling number $\mathrm{cn}(S)$ of a finite
  sequence.
* `Papers.arxiv_1506_00813.IsFactorDecomposition`,
  `Papers.arxiv_1506_00813.factorCurlingNumber`, and
  `Papers.arxiv_1506_00813.factorCurlingNumber_eq_seqCurlingNumber`: non-decreasing exponent
  string factorizations and their equivalence with the standard suffix curling number.
* `Papers.arxiv_1506_00813.vertexDeg`, `Papers.arxiv_1506_00813.degMult`,
  `Papers.arxiv_1506_00813.presentDegrees`, `Papers.arxiv_1506_00813.degreeMultiset`,
  `Papers.arxiv_1506_00813.degreeSeqAsc`, `Papers.arxiv_1506_00813.degreeSeqDesc`:
  classical-free graph degree multisets, multiplicities, and monotone degree sequences.
* `Papers.arxiv_1506_00813.curlingNumber`, `Papers.arxiv_1506_00813.IsCurlingSubsequence`,
  `Papers.arxiv_1506_00813.curlingIndex`, `Papers.arxiv_1506_00813.IsIdentitySubsequence`,
  `Papers.arxiv_1506_00813.IsIdentityCurlingSubsequence`,
  `Papers.arxiv_1506_00813.identityCurlingCount`, and
  `Papers.arxiv_1506_00813.compoundCurlingNumber`: graph curling invariants $\mathrm{cn}(G)$,
  $\vartheta(G)$, $\mathrm{ic}(G)$, and $\mathrm{cn}^c(G)$, together with the exact
  characterization `isCurlingSubsequence_iff`.
* `Papers.arxiv_1506_00813.illustration25Graph`: concrete connected 7-vertex realization with
  degrees $(6, 5, 5, 5, 3, 3, 3)$, $\mathrm{cn}(G) = 3$, $\mathrm{ic}(G) = 2$, and
  $\vartheta(G) = 4$.
* `Papers.arxiv_1506_00813.curlingIndex_eq_sum` and
  `Papers.arxiv_1506_00813.thm26CounterexampleGraph`: the exact formula
  $\vartheta(G) = \sum_{m=1}^{\mathrm{ic}(G)} m! \binom{\mathrm{ic}(G)}{m}$, its agreement with
  $\mathrm{ic}(G) + \mathrm{ic}(G)!$ for $\mathrm{ic}(G) = 2$, and a connected 7-vertex
  counterexample with $\mathrm{ic}(G) = 3$ and $\vartheta(G) = 15 \ne 9$.
* `Papers.arxiv_1506_00813.SatisfiesCurlingConjecture`,
  `Papers.arxiv_1506_00813.satisfiesCurlingConjecture_degreeSeqAsc`, and
  `Papers.arxiv_1506_00813.satisfiesCurlingConjecture_degreeSeqDesc`: validity of the Curling
  Number Conjecture on monotone degree sequences of finite non-empty graphs within two steps.

## Source correspondence

* Section 1 (`main.tex` lines 76–99, Definitions 1.1–1.2 / `Def-1.2`): `listPow`,
  `seqCurlingNumber`, `IsFactorDecomposition`, `factorCurlingNumber`,
  `factorCurlingNumber_eq_seqCurlingNumber`, and `exists_one_or_two_factorDecomposition`.
* Section 2 (`main.tex` lines 101–171, Definitions 2.1–2.4, Illustration 2.5, Theorem 2.6 /
  `Thm-2.2`, Theorem 2.7 / `Thm-2.3`): `curlingNumber`, `IsCurlingSubsequence`, `curlingIndex`,
  `IsIdentitySubsequence`, `IsIdentityCurlingSubsequence`, `identityCurlingCount`,
  `illustration25Graph`, `curlingIndex_eq_sum`, `thm26CounterexampleGraph`, and
  `satisfiesCurlingConjecture_degreeSeqAsc` / `satisfiesCurlingConjecture_degreeSeqDesc`.
* Section 2.1 (`main.tex` lines 206–208, Definition 2.10 / `Def-3.1`): `compoundCurlingNumber`.

## Formalization Notes

* In Theorem 2.6 (`\label{Thm-2.2}`, `main.tex` lines 131–147), the proof counts only curling
  subsequences formed from a single identity curling subsequence ($m = 1$) or from all
  $l = \mathrm{ic}(G)$ identity curling subsequences simultaneously ($m = l$), omitting intermediate
  subsets of size $2 \le m \le l - 1$. Whenever $\mathrm{ic}(G) \ge 3$, choosing any $m$-subset of
  the $\mathrm{ic}(G)$ degrees of maximum multiplicity $k$ and ordering those $m$ distinct degrees
  in $m!$ ways produces a valid maximal curling subsequence after placing the remaining degrees
  first. Consequently $\vartheta(G) = \sum_{m=1}^{\mathrm{ic}(G)} m! \binom{\mathrm{ic}(G)}{m}$,
  which equals $15 \ne 3 + 3! = 9$ on the connected 7-vertex graph `thm26CounterexampleGraph` with
  degree sequence $(4, 3, 3, 2, 2, 1, 1)$.
-/

public section

namespace Papers.arxiv_1506_00813

/-! ### Concatenation powers and sequence curling number -/

/-- The `k`-fold concatenation power $Y^k$ of a list `y`. -/
def listPow {α : Type*} (y : List α) (k : ℕ) : List α := (List.replicate k y).flatten

theorem listPow_def {α : Type*} (y : List α) (k : ℕ) :
    listPow y k = (List.replicate k y).flatten := by rfl

@[simp, grind =]
theorem listPow_zero {α : Type*} (y : List α) : listPow y 0 = [] := by rfl

@[simp, grind =]
theorem listPow_one {α : Type*} (y : List α) : listPow y 1 = y := by simp [listPow]

theorem listPow_succ {α : Type*} (y : List α) (k : ℕ) :
    listPow y (k + 1) = y ++ listPow y k := by simp [listPow, List.replicate_succ]

theorem listPow_add {α : Type*} (y : List α) (a b : ℕ) :
    listPow y (a + b) = listPow y a ++ listPow y b := by
  rw [listPow, listPow, listPow, List.replicate_add, List.flatten_append]

theorem listPow_succ_right {α : Type*} (y : List α) (k : ℕ) :
    listPow y (k + 1) = listPow y k ++ y := by rw [listPow_add, listPow_one]

@[simp, grind =]
theorem length_listPow {α : Type*} (y : List α) (k : ℕ) :
    (listPow y k).length = k * y.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [listPow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem count_listPow {α : Type*} [BEq α] (a : α) (y : List α) (k : ℕ) :
    (listPow y k).count a = k * y.count a := by
  induction k with
  | zero => simp
  | succ k ih => rw [listPow_succ, List.count_append, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_listPow_iff {α : Type*} {x : α} {y : List α} {k : ℕ} :
    x ∈ listPow y k ↔ 0 < k ∧ x ∈ y := by simp [listPow, Nat.pos_iff_ne_zero]

@[simp, grind =]
theorem listPow_singleton {α : Type*} (a : α) (k : ℕ) :
    listPow [a] k = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [listPow_succ, ih, List.replicate_succ, List.singleton_append]

@[simp]
theorem listPow_eq_nil_iff {α : Type*} {y : List α} {k : ℕ} :
    listPow y k = [] ↔ k = 0 ∨ y = [] := by
  rw [← List.length_eq_zero_iff, length_listPow, Nat.mul_eq_zero, List.length_eq_zero_iff]

/-- The curling number $\mathrm{cn}(s)$ of a finite list `s`: `0` on the empty list, and for
non-empty `s` the largest integer $k \ge 1$ such that `s = x ++ listPow y k` for some prefix `x`
and non-empty block `y`. -/
noncomputable def seqCurlingNumber {α : Type*} (s : List α) : ℕ :=
  sSup { k : ℕ | 1 ≤ k ∧ ∃ x y : List α, y ≠ [] ∧ s = x ++ listPow y k }

theorem seqCurlingNumber_def {α : Type*} (s : List α) :
    seqCurlingNumber s =
      sSup { k : ℕ | 1 ≤ k ∧ ∃ x y : List α, y ≠ [] ∧ s = x ++ listPow y k } := by
  rfl

private theorem bddAbove_seqCurlingSet {α : Type*} (s : List α) :
    BddAbove { k : ℕ | 1 ≤ k ∧ ∃ x y : List α, y ≠ [] ∧ s = x ++ listPow y k } := by
  refine ⟨s.length, ?_⟩
  rintro k ⟨_, x, y, hy, rfl⟩
  have hy_pos : 1 ≤ y.length := List.length_pos_iff.mpr hy
  calc
    k = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * y.length := Nat.mul_le_mul_left k hy_pos
    _ ≤ x.length + (listPow y k).length := by rw [length_listPow]; exact Nat.le_add_left _ _
    _ = (x ++ listPow y k).length := (List.length_append).symm

@[simp, grind =]
theorem seqCurlingNumber_nil {α : Type*} : seqCurlingNumber ([] : List α) = 0 := by
  have hEmpty :
      { k : ℕ | 1 ≤ k ∧ ∃ x y : List α, y ≠ [] ∧ ([] : List α) = x ++ listPow y k } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hk x y hy hEq
    have hlen := congrArg List.length hEq
    rw [List.length_nil, List.length_append, length_listPow] at hlen
    have hy_pos : 1 ≤ y.length := List.length_pos_iff.mpr hy
    have hk_pos : 1 ≤ k * y.length := Nat.mul_le_mul hk hy_pos
    omega
  rw [seqCurlingNumber, hEmpty, csSup_empty]
  rfl

theorem le_seqCurlingNumber_of_eq_append_listPow {α : Type*} {s x y : List α} {k : ℕ}
    (hk : 1 ≤ k) (hy : y ≠ []) (h : s = x ++ listPow y k) :
    k ≤ seqCurlingNumber s :=
  le_csSup (bddAbove_seqCurlingSet s) ⟨hk, x, y, hy, h⟩

theorem one_le_seqCurlingNumber_of_ne_nil {α : Type*} {s : List α} (hs : s ≠ []) :
    1 ≤ seqCurlingNumber s :=
  le_seqCurlingNumber_of_eq_append_listPow (s := s) (x := []) (y := s) le_rfl hs (by simp)

theorem seqCurlingNumber_le_length {α : Type*} (s : List α) :
    seqCurlingNumber s ≤ s.length := by
  by_cases hs : s = []
  · subst hs; simp
  · have hne : { k : ℕ | 1 ≤ k ∧ ∃ x y : List α, y ≠ [] ∧ s = x ++ listPow y k }.Nonempty :=
      ⟨1, le_rfl, [], s, hs, by simp⟩
    refine csSup_le hne ?_
    rintro k ⟨_, x, y, hy, rfl⟩
    have hy_pos : 1 ≤ y.length := List.length_pos_iff.mpr hy
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * y.length := Nat.mul_le_mul_left k hy_pos
      _ ≤ x.length + (listPow y k).length := by rw [length_listPow]; exact Nat.le_add_left _ _
      _ = (x ++ listPow y k).length := (List.length_append).symm

theorem exists_eq_append_listPow_seqCurlingNumber {α : Type*} {s : List α} (hs : s ≠ []) :
    ∃ x y : List α, y ≠ [] ∧ s = x ++ listPow y (seqCurlingNumber s) := by
  have hne : { k : ℕ | 1 ≤ k ∧ ∃ x y : List α, y ≠ [] ∧ s = x ++ listPow y k }.Nonempty :=
    ⟨1, le_rfl, [], s, hs, by simp⟩
  exact (Nat.sSup_mem hne (bddAbove_seqCurlingSet s)).2

theorem seqCurlingNumber_le_max_count {α : Type*} [BEq α] [LawfulBEq α] (s : List α) :
    seqCurlingNumber s ≤ sSup ((fun a ↦ s.count a) '' { a | a ∈ s }) := by
  by_cases hs : s = []
  · subst hs; simp
  · obtain ⟨x, y, hy, hEq⟩ := exists_eq_append_listPow_seqCurlingNumber hs
    have hk : 1 ≤ seqCurlingNumber s := one_le_seqCurlingNumber_of_ne_nil hs
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil y hy
    have ha_s : a ∈ s := by
      rw [hEq, List.mem_append, mem_listPow_iff]
      exact Or.inr ⟨hk, ha⟩
    have hcount_y : 1 ≤ y.count a := List.count_pos_iff.mpr ha
    have hcount_s : s.count a = x.count a + seqCurlingNumber s * y.count a := by
      conv_lhs => rw [hEq]
      rw [List.count_append, count_listPow]
    have hk_le_count : seqCurlingNumber s ≤ s.count a := by
      rw [hcount_s]
      calc
        seqCurlingNumber s = seqCurlingNumber s * 1 := (Nat.mul_one _).symm
        _ ≤ seqCurlingNumber s * y.count a := Nat.mul_le_mul_left _ hcount_y
        _ ≤ x.count a + seqCurlingNumber s * y.count a := Nat.le_add_left _ _
    have hbdd : BddAbove ((fun b ↦ s.count b) '' { b | b ∈ s }) := by
      refine ⟨s.length, ?_⟩
      rintro _ ⟨b, _, rfl⟩
      exact List.count_le_length
    exact hk_le_count.trans (le_csSup hbdd ⟨a, ha_s, rfl⟩)

@[simp]
theorem seqCurlingNumber_replicate {α : Type*} (n : ℕ) (a : α) :
    seqCurlingNumber (List.replicate n a) = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · apply le_antisymm
    · simpa using seqCurlingNumber_le_length (List.replicate n a)
    · exact le_seqCurlingNumber_of_eq_append_listPow (x := []) (y := [a]) hn
        (List.cons_ne_nil a []) (by simp [listPow_singleton])

theorem seqCurlingNumber_listPow_of_nodup {α : Type*} {y : List α} {k : ℕ}
    (hy : y ≠ []) (hnodup : y.Nodup) (hk : 0 < k) :
    seqCurlingNumber (listPow y k) = k := by
  classical
  apply le_antisymm
  · refine (seqCurlingNumber_le_max_count (listPow y k)).trans ?_
    obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil y hy
    have himg_ne :
        ((fun a ↦ (listPow y k).count a) '' { a | a ∈ listPow y k }).Nonempty :=
      ⟨(listPow y k).count a₀, a₀, mem_listPow_iff.mpr ⟨hk, ha₀⟩, rfl⟩
    refine csSup_le himg_ne ?_
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    have hay : a ∈ y := (mem_listPow_iff.mp ha).2
    have hcy : y.count a = 1 := List.count_eq_one_of_mem hnodup hay
    rw [count_listPow, hcy, Nat.mul_one]
  · exact le_seqCurlingNumber_of_eq_append_listPow (x := []) (y := y) hk hy (by simp)

/-! ### String factor decompositions -/

/-- A string factor decomposition of `s` into non-empty blocks with positive, weakly increasing
exponents $X_1^{k_1} \circ \dots \circ X_l^{k_l}$. -/
def IsFactorDecomposition {α : Type*} (s : List α) (fs : List (List α × ℕ)) : Prop :=
  fs ≠ [] ∧
    (∀ p ∈ fs, p.1 ≠ [] ∧ 0 < p.2) ∧
    (fs.map Prod.snd).Pairwise (· ≤ ·) ∧
    (fs.map fun p ↦ listPow p.1 p.2).flatten = s

/-- The curling number of `s` defined via string factorizations, taking the supremum of the final
exponent over all valid factor decompositions (`0` on the empty sequence). -/
noncomputable def factorCurlingNumber {α : Type*} (s : List α) : ℕ :=
  sSup { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
    IsFactorDecomposition s fs ∧ (fs.getLast h).2 = k }

theorem factorCurlingNumber_def {α : Type*} (s : List α) :
    factorCurlingNumber s =
      sSup { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
        IsFactorDecomposition s fs ∧ (fs.getLast h).2 = k } := by
  rfl

@[simp]
theorem factorCurlingNumber_nil {α : Type*} : factorCurlingNumber ([] : List α) = 0 := by
  have hEmpty :
      { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
        IsFactorDecomposition ([] : List α) fs ∧ (fs.getLast h).2 = k } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro fs hfs hdecomp _
    have hlast_mem : fs.getLast hfs ∈ fs := List.getLast_mem hfs
    obtain ⟨hy, hkpos⟩ := hdecomp.2.1 _ hlast_mem
    have hmem_pow : listPow (fs.getLast hfs).1 (fs.getLast hfs).2 ∈
        fs.map (fun p ↦ listPow p.1 p.2) :=
      List.mem_map_of_mem hlast_mem
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hy
    have ha_flat : a ∈ (fs.map fun p ↦ listPow p.1 p.2).flatten :=
      List.mem_flatten.mpr ⟨_, hmem_pow, mem_listPow_iff.mpr ⟨hkpos, ha⟩⟩
    rw [hdecomp.2.2.2] at ha_flat
    exact List.not_mem_nil ha_flat
  rw [factorCurlingNumber, hEmpty, csSup_empty]
  rfl

/-- Every non-empty list `s` achieves `seqCurlingNumber s` via either a 1-factor decomposition
`[(y, k)]` (empty prefix) or a 2-factor decomposition `[(x, 1), (y, k)]` (non-empty prefix `x`). -/
theorem exists_one_or_two_factorDecomposition {α : Type*} {s : List α} (hs : s ≠ []) :
    (∃ y : List α, IsFactorDecomposition s [(y, seqCurlingNumber s)]) ∨
      ∃ x y : List α, IsFactorDecomposition s [(x, 1), (y, seqCurlingNumber s)] := by
  obtain ⟨x, y, hy, hEq⟩ := exists_eq_append_listPow_seqCurlingNumber hs
  have hk : 1 ≤ seqCurlingNumber s := one_le_seqCurlingNumber_of_ne_nil hs
  rcases eq_or_ne x [] with rfl | hx
  · left
    refine ⟨y, List.cons_ne_nil _ _, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hy, hk⟩
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact (List.nil_append _ ▸ hEq).symm
  · right
    refine ⟨x, y, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨hx, Nat.zero_lt_one⟩
      · exact ⟨hy, hk⟩
    · simp [hk]
    · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, listPow_one]
      exact hEq.symm

theorem factorCurlingNumber_eq_seqCurlingNumber {α : Type*} {s : List α} (hs : s ≠ []) :
    factorCurlingNumber s = seqCurlingNumber s := by
  have hub : ∀ k ∈ { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
      IsFactorDecomposition s fs ∧ (fs.getLast h).2 = k }, k ≤ seqCurlingNumber s := by
    rintro k ⟨fs, hfs, hdecomp, rfl⟩
    have hsplit : fs = fs.dropLast ++ [fs.getLast hfs] := (List.dropLast_append_getLast hfs).symm
    have hflat := hdecomp.2.2.2
    rw [hsplit, List.map_append, List.flatten_append] at hflat
    simp only [List.map_singleton, List.flatten_cons, List.flatten_nil, List.append_nil] at hflat
    have hlast := hdecomp.2.1 _ (List.getLast_mem hfs)
    exact le_seqCurlingNumber_of_eq_append_listPow hlast.2 hlast.1 hflat.symm
  have hbdd : BddAbove { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
      IsFactorDecomposition s fs ∧ (fs.getLast h).2 = k } := ⟨seqCurlingNumber s, hub⟩
  obtain ⟨y, h1⟩ | ⟨x, y, h2⟩ := exists_one_or_two_factorDecomposition hs
  · have hmem : seqCurlingNumber s ∈ { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
        IsFactorDecomposition s fs ∧ (fs.getLast h).2 = k } :=
      ⟨[(y, seqCurlingNumber s)], List.cons_ne_nil _ _, h1, rfl⟩
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup hbdd hmem)
  · have hmem : seqCurlingNumber s ∈ { k : ℕ | ∃ (fs : List (List α × ℕ)) (h : fs ≠ []),
        IsFactorDecomposition s fs ∧ (fs.getLast h).2 = k } :=
      ⟨[(x, 1), (y, seqCurlingNumber s)], List.cons_ne_nil _ _, h2, rfl⟩
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup hbdd hmem)

/-! ### Graph degree multisets, curling subsequences, and graph invariants -/

/-- Classical-free vertex degree in a simple graph `G`, defined as `(G.neighborSet v).ncard`. -/
noncomputable def vertexDeg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

theorem vertexDeg_def {V : Type*} (G : SimpleGraph V) (v : V) :
    vertexDeg G v = (G.neighborSet v).ncard := by rfl

@[simp] theorem vertexDeg_eq_degree {V : Type*} (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : vertexDeg G v = G.degree v := by
  rw [vertexDeg, Set.ncard_eq_toFinset_card', SimpleGraph.degree, SimpleGraph.neighborFinset_def,
    Set.toFinset_card]

theorem vertexDeg_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    vertexDeg G v < Fintype.card V := by
  classical rw [vertexDeg_eq_degree]; exact G.degree_lt_card_verts v

theorem vertexDeg_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : vertexDeg G v = vertexDeg H (e v) := by
  rw [vertexDeg, vertexDeg]
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ e.map_rel_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    exact e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hw)
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- The multiplicity of degree `d` in a finite simple graph `G`. -/
noncomputable def degMult {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : ℕ := by
  classical exact (Finset.univ.filter fun v : V ↦ vertexDeg G v = d).card

theorem degMult_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    degMult G d = (by classical exact (Finset.univ.filter fun v : V ↦ vertexDeg G v = d).card) := by
  rfl

/-- The finite set of vertex degrees occurring in `G`. -/
noncomputable def presentDegrees {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset ℕ := by
  classical exact Finset.univ.image (vertexDeg G)

theorem mem_presentDegrees_iff_exists {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    d ∈ presentDegrees G ↔ ∃ v : V, vertexDeg G v = d := by classical simp [presentDegrees]

@[simp] theorem mem_presentDegrees_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    d ∈ presentDegrees G ↔ 0 < degMult G d := by
  classical simp [presentDegrees, degMult, Finset.card_pos, Finset.Nonempty]

theorem degMult_eq_zero_of_not_mem_presentDegrees {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hd : d ∉ presentDegrees G) : degMult G d = 0 := by
  have h := mt mem_presentDegrees_iff.mpr hd; omega

theorem presentDegrees_nonempty {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (presentDegrees G).Nonempty := by classical simp [presentDegrees]

theorem sum_degMult {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ d ∈ presentDegrees G, degMult G d = Fintype.card V := by
  classical
  simp only [presentDegrees, degMult]
  rw [← Finset.card_biUnion]
  · convert Finset.card_univ (α := V); ext v; simp
  · exact fun d₁ _ d₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

theorem degMult_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) : degMult G d = degMult H d := by
  classical
  simp only [degMult]
  refine Finset.card_bij (fun v _ ↦ e v) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← vertexDeg_congr e v, hv]
  · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [vertexDeg_congr e (e.symm w), e.apply_symm_apply, hw]

theorem presentDegrees_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    presentDegrees G = presentDegrees H := by
  ext d; rw [mem_presentDegrees_iff, mem_presentDegrees_iff, degMult_congr e d]

/-- The degree multiset of a finite simple graph `G`. -/
noncomputable def degreeMultiset {V : Type*} [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  Finset.univ.val.map (vertexDeg G)

@[simp] theorem count_degreeMultiset {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    (degreeMultiset G).count d = degMult G d := by
  classical
  simp only [degreeMultiset, degMult, Finset.card_def, Finset.filter_val, Multiset.count_map]
  congr 2; funext v; exact propext eq_comm

@[simp] theorem card_degreeMultiset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeMultiset G).card = Fintype.card V := by rw [degreeMultiset, Multiset.card_map]; rfl

/-- Predicate asserting that `s` is an ordering (rearrangement) of the degree multiset of `G`. -/
def IsDegreeRearrangement {V : Type*} [Fintype V] (G : SimpleGraph V) (s : List ℕ) : Prop :=
  Multiset.ofList s = degreeMultiset G

theorem IsDegreeRearrangement.length_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {s : List ℕ}
    (hs : IsDegreeRearrangement G s) : s.length = Fintype.card V := by
  simpa [card_degreeMultiset] using congrArg Multiset.card hs

theorem IsDegreeRearrangement.count_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {s : List ℕ}
    (hs : IsDegreeRearrangement G s) (d : ℕ) : s.count d = degMult G d := by
  simpa [count_degreeMultiset] using congrArg (Multiset.count d) hs

/-- The weakly increasing degree sequence of `G`. -/
noncomputable def degreeSeqAsc {V : Type*} [Fintype V] (G : SimpleGraph V) : List ℕ :=
  (degreeMultiset G).sort (· ≤ ·)

/-- The weakly decreasing degree sequence of `G`. -/
noncomputable def degreeSeqDesc {V : Type*} [Fintype V] (G : SimpleGraph V) : List ℕ :=
  (degreeMultiset G).sort (· ≥ ·)

theorem isDegreeRearrangement_degreeSeqAsc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDegreeRearrangement G (degreeSeqAsc G) := by exact Multiset.sort_eq (degreeMultiset G) (· ≤ ·)

theorem isDegreeRearrangement_degreeSeqDesc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDegreeRearrangement G (degreeSeqDesc G) := by
  exact Multiset.sort_eq (degreeMultiset G) (· ≥ ·)

@[simp] theorem length_degreeSeqAsc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeqAsc G).length = Fintype.card V := (isDegreeRearrangement_degreeSeqAsc G).length_eq

@[simp] theorem length_degreeSeqDesc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeqDesc G).length = Fintype.card V := (isDegreeRearrangement_degreeSeqDesc G).length_eq

theorem pairwise_degreeSeqAsc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeqAsc G).Pairwise (· ≤ ·) := by exact Multiset.pairwise_sort (degreeMultiset G) (· ≤ ·)

theorem pairwise_degreeSeqDesc {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (degreeSeqDesc G).Pairwise (· ≥ ·) := by exact Multiset.pairwise_sort (degreeMultiset G) (· ≥ ·)

/-- The curling number $\mathrm{cn}(G)$ of a finite simple graph `G`, defined as the maximum
sequence curling number over all rearrangements of the degree multiset of `G`. -/
noncomputable def curlingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup { seqCurlingNumber s | (s : List ℕ) (_ : IsDegreeRearrangement G s) }

theorem curlingNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    curlingNumber G =
      sSup { seqCurlingNumber s | (s : List ℕ) (_ : IsDegreeRearrangement G s) } := by rfl

private theorem bddAbove_curlingNumberSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove { seqCurlingNumber s | (s : List ℕ) (_ : IsDegreeRearrangement G s) } := by
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (seqCurlingNumber_le_length s).trans hs.length_eq.le

theorem seqCurlingNumber_le_curlingNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : List ℕ} (hs : IsDegreeRearrangement G s) :
    seqCurlingNumber s ≤ curlingNumber G :=
  le_csSup (bddAbove_curlingNumberSet G) ⟨s, hs, rfl⟩

theorem curlingNumber_eq_sup_degMult {V : Type*} [Fintype V] (G : SimpleGraph V) :
    curlingNumber G = (presentDegrees G).sup (degMult G) := by
  apply le_antisymm
  · have hne :
        { seqCurlingNumber s | (s : List ℕ) (_ : IsDegreeRearrangement G s) }.Nonempty :=
      ⟨seqCurlingNumber (degreeSeqAsc G), degreeSeqAsc G,
        isDegreeRearrangement_degreeSeqAsc G, rfl⟩
    refine csSup_le hne ?_
    rintro _ ⟨s, hs, rfl⟩
    by_cases hnil : s = []
    · subst hnil; simp
    · refine (seqCurlingNumber_le_max_count s).trans ?_
      obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil s hnil
      refine csSup_le ⟨s.count a₀, a₀, ha₀, rfl⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      dsimp only
      rw [hs.count_eq d]
      have hd_pos : 0 < degMult G d := by
        rw [← hs.count_eq d]
        exact List.count_pos_iff.mpr hd
      exact Finset.le_sup (f := degMult G) (mem_presentDegrees_iff.mpr hd_pos)
  · refine Finset.sup_le fun d hd ↦ ?_
    have hd_pos : 0 < degMult G d := mem_presentDegrees_iff.mp hd
    set k := degMult G d
    have hle_m : Multiset.ofList (List.replicate k d) ≤ degreeMultiset G := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.coe_count, count_degreeMultiset]
      by_cases had : d = a
      · subst had; simp [k]
      · simp [List.count_replicate, had]
    let rem := (degreeMultiset G - Multiset.ofList (List.replicate k d)).sort (· ≤ ·)
    let s := rem ++ List.replicate k d
    have hs : IsDegreeRearrangement G s := by
      change Multiset.ofList (rem ++ List.replicate k d) = degreeMultiset G
      rw [← Multiset.coe_add, Multiset.sort_eq, tsub_add_cancel_of_le hle_m]
    have hk_le_s : k ≤ seqCurlingNumber s :=
      le_seqCurlingNumber_of_eq_append_listPow (x := rem) (y := [d]) hd_pos
        (List.cons_ne_nil d []) (by simp [s, listPow_singleton])
    exact hk_le_s.trans (seqCurlingNumber_le_curlingNumber hs)

theorem degMult_le_curlingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    degMult G d ≤ curlingNumber G := by
  rw [curlingNumber_eq_sup_degMult]
  by_cases hd : d ∈ presentDegrees G
  · exact Finset.le_sup (f := degMult G) hd
  · rw [degMult_eq_zero_of_not_mem_presentDegrees hd]
    exact Nat.zero_le _

theorem exists_degMult_eq_curlingNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ d ∈ presentDegrees G, degMult G d = curlingNumber G := by
  rw [curlingNumber_eq_sup_degMult]
  obtain ⟨d, hd, hsup⟩ :=
    Finset.exists_mem_eq_sup (presentDegrees G) (presentDegrees_nonempty G) (degMult G)
  exact ⟨d, hd, hsup.symm⟩

theorem one_le_curlingNumber {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ curlingNumber G := by
  obtain ⟨d, hd, hEq⟩ := exists_degMult_eq_curlingNumber G
  rw [← hEq]
  exact mem_presentDegrees_iff.mp hd

theorem curlingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    curlingNumber G ≤ Fintype.card V := by
  have hne :
      { seqCurlingNumber s | (s : List ℕ) (_ : IsDegreeRearrangement G s) }.Nonempty :=
    ⟨seqCurlingNumber (degreeSeqAsc G), degreeSeqAsc G,
      isDegreeRearrangement_degreeSeqAsc G, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨s, hs, rfl⟩
  exact (seqCurlingNumber_le_length s).trans hs.length_eq.le

theorem curlingNumber_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    curlingNumber G = curlingNumber H := by
  rw [curlingNumber_eq_sup_degMult, curlingNumber_eq_sup_degMult, presentDegrees_congr e]
  exact Finset.sup_congr rfl fun d _ ↦ degMult_congr e d

/-- Graph degree pigeonhole theorem: every simple graph on at least $2$ vertices has curling number
at least $2$, because $0$ and $n - 1$ cannot simultaneously occur as vertex degrees. -/
theorem two_le_curlingNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    2 ≤ curlingNumber G := by
  classical
  set n := Fintype.card V
  have hnot_both : ¬ (0 ∈ presentDegrees G ∧ n - 1 ∈ presentDegrees G) := by
    rintro ⟨h0, hn1⟩
    rw [mem_presentDegrees_iff_exists] at h0 hn1
    obtain ⟨v₀, hv₀⟩ := h0
    obtain ⟨v₁, hv₁⟩ := hn1
    have hne01 : v₀ ≠ v₁ := by
      intro hEq
      subst hEq
      omega
    have hadj0 : ∀ w, ¬ G.Adj v₀ w := by
      intro w hw
      have hpos : 0 < vertexDeg G v₀ := by
        rw [vertexDeg_eq_degree, SimpleGraph.degree, Finset.card_pos]
        exact ⟨w, (G.mem_neighborFinset v₀ w).mpr hw⟩
      omega
    have hsub : G.neighborFinset v₁ ⊆ (Finset.univ.erase v₁).erase v₀ := by
      intro w hw
      have hadj1 : G.Adj v₁ w := (G.mem_neighborFinset v₁ w).mp hw
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, G.ne_of_adj hadj1.symm, Finset.mem_univ w⟩
      intro hw0
      subst hw0
      exact hadj0 v₁ hadj1.symm
    have hcard_le : (G.neighborFinset v₁).card ≤ ((Finset.univ.erase v₁).erase v₀).card :=
      Finset.card_le_card hsub
    have hv₁_deg : (G.neighborFinset v₁).card = n - 1 := by
      rw [← SimpleGraph.degree, ← vertexDeg_eq_degree, hv₁]
    have herase1 : v₀ ∈ Finset.univ.erase v₁ :=
      Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ v₀⟩
    rw [Finset.card_erase_of_mem herase1, Finset.card_erase_of_mem (Finset.mem_univ v₁),
      Finset.card_univ] at hcard_le
    omega
  have hcard_present : (presentDegrees G).card ≤ n - 1 := by
    by_cases h0 : 0 ∈ presentDegrees G
    · have hn1 : n - 1 ∉ presentDegrees G := fun hn1 ↦ hnot_both ⟨h0, hn1⟩
      have hsub : presentDegrees G ⊆ Finset.range (n - 1) := by
        intro d hd
        obtain ⟨v, rfl⟩ := mem_presentDegrees_iff_exists.mp hd
        have hlt : vertexDeg G v < n := vertexDeg_lt_card G v
        have hne_n1 : vertexDeg G v ≠ n - 1 := fun hEq ↦ hn1 (hEq ▸ hd)
        rw [Finset.mem_range]
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : presentDegrees G ⊆ Finset.Icc 1 (n - 1) := by
        intro d hd
        have hd0 : d ≠ 0 := fun hEq ↦ h0 (hEq ▸ hd)
        obtain ⟨v, rfl⟩ := mem_presentDegrees_iff_exists.mp hd
        have hlt : vertexDeg G v < n := vertexDeg_lt_card G v
        rw [Finset.mem_Icc]
        omega
      calc
        (presentDegrees G).card ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card hsub
        _ = n - 1 := by simp
  by_contra hlt2
  have hle1 : curlingNumber G ≤ 1 := by omega
  have hsum : n ≤ (presentDegrees G).card := by
    calc
      n = ∑ d ∈ presentDegrees G, degMult G d := (sum_degMult G).symm
      _ ≤ ∑ _d ∈ presentDegrees G, 1 :=
          Finset.sum_le_sum fun d _ ↦ (degMult_le_curlingNumber G d).trans hle1
      _ = (presentDegrees G).card := by simp
  omega

/-- Predicate asserting that `c` is a pure `k`-th power $Y^k$ of some non-empty block `y`. -/
def IsPurePowerOf {α : Type*} (c : List α) (k : ℕ) : Prop :=
  ∃ y : List α, y ≠ [] ∧ c = listPow y k

/-- A curling subsequence of `G` is a maximal contiguous pure-power factor $C = Y^{\mathrm{cn}(G)}$
of some degree rearrangement $S = L_1 \circ C \circ L_2$ whose sequence curling number equals
$\mathrm{cn}(G)$. -/
def IsCurlingSubsequence {V : Type*} [Fintype V] (G : SimpleGraph V) (c : List ℕ) : Prop :=
  0 < curlingNumber G ∧
    ∃ s l₁ l₂ : List ℕ,
      IsDegreeRearrangement G s ∧
      s = l₁ ++ c ++ l₂ ∧
      IsPurePowerOf c (curlingNumber G) ∧
      seqCurlingNumber c = curlingNumber G ∧
      ∀ p₁ p₂ q₁ q₂ : List ℕ,
        l₁ = p₁ ++ p₂ → l₂ = q₁ ++ q₂ →
        IsPurePowerOf (p₂ ++ c ++ q₁) (curlingNumber G) →
        p₂ = [] ∧ q₁ = []

theorem curlingNumber_eq_of_isCurlingSubsequence {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : List ℕ} (hc : IsCurlingSubsequence G c) :
    curlingNumber G = seqCurlingNumber c := by
  obtain ⟨_, _, _, _, _, _, _, hcn, _⟩ := hc
  exact hcn.symm

/-- Exact structural characterization of curling subsequences: `c` is a curling subsequence of `G`
if and only if `c = listPow y (curlingNumber G)` for some non-empty duplicate-free list `y` of
degrees each having maximum multiplicity `curlingNumber G`. -/
theorem isCurlingSubsequence_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {c : List ℕ} :
    IsCurlingSubsequence G c ↔
      ∃ y : List ℕ,
        y ≠ [] ∧
        y.Nodup ∧
        (∀ d ∈ y, degMult G d = curlingNumber G) ∧
        c = listPow y (curlingNumber G) := by
  have hk_pos : 0 < curlingNumber G := one_le_curlingNumber G
  constructor
  · rintro ⟨_, s, l₁, l₂, hs, hs_eq, ⟨y, hy, rfl⟩, _, _⟩
    refine ⟨y, hy, ?_, ?_, rfl⟩
    · rw [List.nodup_iff_count_le_one]
      intro d
      by_cases hdy : d ∈ y
      · have hcount_le : curlingNumber G * y.count d ≤ degMult G d := by
          rw [← hs.count_eq d, hs_eq, List.count_append, List.count_append, count_listPow]
          omega
        have hmult_le : degMult G d ≤ curlingNumber G := degMult_le_curlingNumber G d
        have hle_k : curlingNumber G * y.count d ≤ curlingNumber G * 1 := by omega
        exact Nat.le_of_mul_le_mul_left hle_k hk_pos
      · simp [List.count_eq_zero_of_not_mem hdy]
    · intro d hdy
      apply le_antisymm (degMult_le_curlingNumber G d)
      have hcy : 1 ≤ y.count d := List.count_pos_iff.mpr hdy
      have hcount_le : curlingNumber G * y.count d ≤ degMult G d := by
        rw [← hs.count_eq d, hs_eq, List.count_append, List.count_append, count_listPow]
        omega
      calc
        curlingNumber G = curlingNumber G * 1 := (Nat.mul_one _).symm
        _ ≤ curlingNumber G * y.count d := Nat.mul_le_mul_left _ hcy
        _ ≤ degMult G d := hcount_le
  · rintro ⟨y, hy, hnodup, hmult, rfl⟩
    set k := curlingNumber G with hk_def
    refine ⟨hk_pos, ?_⟩
    have hle_m : Multiset.ofList (listPow y k) ≤ degreeMultiset G := by
      rw [Multiset.le_iff_count]
      intro d
      rw [Multiset.coe_count, count_degreeMultiset, count_listPow]
      by_cases hdy : d ∈ y
      · rw [List.count_eq_one_of_mem hnodup hdy, Nat.mul_one, hmult d hdy]
      · rw [List.count_eq_zero_of_not_mem hdy, Nat.mul_zero]
        exact Nat.zero_le _
    let l₁ := (degreeMultiset G - Multiset.ofList (listPow y k)).sort (· ≤ ·)
    let s := l₁ ++ listPow y k
    have hs : IsDegreeRearrangement G s := by
      change Multiset.ofList (l₁ ++ listPow y k) = degreeMultiset G
      rw [← Multiset.coe_add, Multiset.sort_eq, tsub_add_cancel_of_le hle_m]
    have hl₁_not_mem : ∀ d ∈ y, d ∉ l₁ := by
      intro d hdy hdl₁
      have hpos : 0 < l₁.count d := List.count_pos_iff.mpr hdl₁
      have hsc : s.count d = degMult G d := hs.count_eq d
      rw [List.count_append, count_listPow, List.count_eq_one_of_mem hnodup hdy,
        Nat.mul_one, hmult d hdy] at hsc
      omega
    refine ⟨s, l₁, [], hs, by simp [s], ⟨y, hy, rfl⟩,
      seqCurlingNumber_listPow_of_nodup hy hnodup hk_pos, ?_⟩
    intro p₁ p₂ q₁ q₂ hp hq ⟨y', hy', hpow'⟩
    have hq_nil : q₁ = [] ∧ q₂ = [] := List.append_eq_nil_iff.mp hq.symm
    rcases hq_nil with ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [List.append_nil] at hpow'
    by_cases hcard1 : Fintype.card V ≤ 1
    · have hs_len : s.length ≤ 1 := hs.length_eq.le.trans hcard1
      have hy_pos : 1 ≤ y.length := List.length_pos_iff.mpr hy
      have hc_len : 1 ≤ (listPow y k).length := by
        rw [length_listPow]
        exact Nat.mul_le_mul hk_pos hy_pos
      have hs_decomp : s.length = p₁.length + (p₂.length + k * y.length) := by
        simp [s, hp]
      rw [length_listPow] at hc_len
      have hp₂_zero : p₂.length = 0 := by omega
      exact List.length_eq_zero_iff.mp hp₂_zero
    · have hk2 : 2 ≤ k := by rw [hk_def]; exact two_le_curlingNumber G (by omega)
      by_contra hp₂_ne
      obtain ⟨z, hz_mem⟩ := List.exists_mem_of_ne_nil p₂ hp₂_ne
      have hz_l₁ : z ∈ l₁ := by rw [hp]; exact List.mem_append_right _ hz_mem
      have hz_not_y : z ∉ y := fun hzy ↦ hl₁_not_mem z hzy hz_l₁
      have hz_y' : z ∈ y' := by
        have hz_pow' : z ∈ listPow y' k := by
          rw [← hpow']
          exact List.mem_append_left _ hz_mem
        exact (mem_listPow_iff.mp hz_pow').2
      have hpow_orig : p₂ ++ listPow y k = listPow y' k := hpow'
      have hk_split : listPow y' k = listPow y' (k - 1) ++ y' := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact listPow_succ_right y' (k - 1)
      rw [hk_split, List.append_eq_append_iff] at hpow'
      rcases hpow' with ⟨as, _, has_y⟩ | ⟨cs, _, hy'_cs⟩
      · have hz_pow : z ∈ listPow y k := by
          rw [has_y]
          exact List.mem_append_right _ hz_y'
        exact hz_not_y (mem_listPow_iff.mp hz_pow).2
      · obtain ⟨d, hd_y⟩ := List.exists_mem_of_ne_nil y hy
        have hd_not_p₂ : p₂.count d = 0 := by
          apply List.count_eq_zero_of_not_mem
          intro hdp₂
          exact hl₁_not_mem d hd_y (by rw [hp]; exact List.mem_append_right _ hdp₂)
        have hd_y'_ge : k ≤ y'.count d := by
          rw [hy'_cs, List.count_append, count_listPow,
            List.count_eq_one_of_mem hnodup hd_y, Nat.mul_one]
          omega
        have hlhs_count : (p₂ ++ listPow y k).count d = k := by
          rw [List.count_append, hd_not_p₂, count_listPow,
            List.count_eq_one_of_mem hnodup hd_y, Nat.mul_one, Nat.zero_add]
        have hrhs_count : k * k ≤ (listPow y' k).count d := by
          rw [count_listPow]
          exact Nat.mul_le_mul_left k hd_y'_ge
        have hkk : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk2
        rw [hpow_orig] at hlhs_count
        omega

/-- The curling index $\vartheta(G)$ of a finite simple graph `G`, counting distinct curling
subsequences of `G`. -/
noncomputable def curlingIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard { c : List ℕ | IsCurlingSubsequence G c }

theorem curlingIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    curlingIndex G = Set.ncard { c : List ℕ | IsCurlingSubsequence G c } := by
  rfl

/-- An identity subsequence of `G` is a maximal constant degree subsequence `List.replicate m d`
for some present degree `d` of multiplicity `m = degMult G d`. -/
def IsIdentitySubsequence {V : Type*} [Fintype V] (G : SimpleGraph V) (c : List ℕ) : Prop :=
  ∃ d ∈ presentDegrees G, c = List.replicate (degMult G d) d

/-- An identity curling subsequence of `G` is a subsequence that is simultaneously an identity
subsequence and a curling subsequence of `G`. -/
def IsIdentityCurlingSubsequence {V : Type*} [Fintype V] (G : SimpleGraph V) (c : List ℕ) :
    Prop :=
  IsIdentitySubsequence G c ∧ IsCurlingSubsequence G c

theorem isIdentityCurlingSubsequence_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {c : List ℕ} :
    IsIdentityCurlingSubsequence G c ↔
      ∃ d ∈ presentDegrees G,
        degMult G d = curlingNumber G ∧ c = List.replicate (curlingNumber G) d := by
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hc⟩
    have hcn := (curlingNumber_eq_of_isCurlingSubsequence hc).symm
    rw [seqCurlingNumber_replicate] at hcn
    exact ⟨d, hd, hcn, by rw [hcn]⟩
  · rintro ⟨d, hd, hmult, rfl⟩
    refine ⟨⟨d, hd, by rw [hmult]⟩, ?_⟩
    rw [isCurlingSubsequence_iff]
    refine ⟨[d], List.cons_ne_nil d [], List.nodup_singleton d, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hmult
    · simp [listPow_singleton]

/-- The number $\mathrm{ic}(G)$ of identity curling subsequences of `G`. -/
noncomputable def identityCurlingCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Set.ncard { c : List ℕ | IsIdentityCurlingSubsequence G c }

theorem identityCurlingCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    identityCurlingCount G = Set.ncard { c : List ℕ | IsIdentityCurlingSubsequence G c } := by
  rfl

theorem identityCurlingCount_eq_card_filter {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    identityCurlingCount G =
      ((presentDegrees G).filter fun d ↦ degMult G d = curlingNumber G).card := by
  let S := (presentDegrees G).filter fun d ↦ degMult G d = curlingNumber G
  let f : ℕ → List ℕ := fun d ↦ List.replicate (curlingNumber G) d
  have hinj : Function.Injective f := by
    intro d₁ d₂ hEq
    have hk : 1 ≤ curlingNumber G := one_le_curlingNumber G
    have hmem : d₁ ∈ List.replicate (curlingNumber G) d₂ := by
      change d₁ ∈ f d₂
      rw [← hEq]
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    exact (List.mem_replicate.mp hmem).2
  have hset : { c : List ℕ | IsIdentityCurlingSubsequence G c } = f '' (S : Set ℕ) := by
    ext c
    simp only [Set.mem_ofPred_eq, isIdentityCurlingSubsequence_iff, Set.mem_image,
      Finset.mem_coe, S, Finset.mem_filter, f]
    tauto
  rw [identityCurlingCount, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

theorem one_le_identityCurlingCount {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    1 ≤ identityCurlingCount G := by
  rw [identityCurlingCount_eq_card_filter]
  obtain ⟨d, hd, hmult⟩ := exists_degMult_eq_curlingNumber G
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hmult⟩⟩

/-- The compound curling number $\mathrm{cn}^c(G) = \prod_{d \in \mathrm{presentDegrees}(G)} m_G(d)$
of a finite simple graph `G`. -/
noncomputable def compoundCurlingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∏ d ∈ presentDegrees G, degMult G d

theorem compoundCurlingNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    compoundCurlingNumber G = ∏ d ∈ presentDegrees G, degMult G d := by
  rfl

theorem compoundCurlingNumber_pos {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 < compoundCurlingNumber G :=
  Finset.prod_pos fun _ hd ↦ mem_presentDegrees_iff.mp hd

theorem compoundCurlingNumber_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    compoundCurlingNumber G = compoundCurlingNumber H := by
  rw [compoundCurlingNumber, compoundCurlingNumber, presentDegrees_congr e]
  exact Finset.prod_congr rfl fun d _ ↦ degMult_congr e d

/-- The compound curling number equals the product of lengths of all distinct identity subsequences
of `G`. -/
theorem compoundCurlingNumber_eq_prod_identitySubsequence_length {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    compoundCurlingNumber G =
      ∏ᶠ c ∈ { c : List ℕ | IsIdentitySubsequence G c }, c.length := by
  classical
  let f : ℕ → List ℕ := fun d ↦ List.replicate (degMult G d) d
  have hinj : Set.InjOn f (presentDegrees G : Set ℕ) := by
    intro d₁ hd₁ d₂ _ hEq
    have hpos : 0 < degMult G d₁ := mem_presentDegrees_iff.mp hd₁
    have hmem : d₁ ∈ List.replicate (degMult G d₂) d₂ := by
      change d₁ ∈ f d₂
      rw [← hEq]
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    exact (List.mem_replicate.mp hmem).2
  have hset : { c : List ℕ | IsIdentitySubsequence G c } = f '' (presentDegrees G : Set ℕ) := by
    ext c
    simp only [Set.mem_ofPred_eq, IsIdentitySubsequence, Set.mem_image, Finset.mem_coe, f]
    constructor
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
  rw [hset, finprod_mem_image hinj, finprod_mem_coe_finset, compoundCurlingNumber]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  simp [f]

/-! ### Exact curling index formula and concrete 7-vertex graphs -/

private def permsOfFinset (T : Finset ℕ) : Finset (List ℕ) :=
  ((T.sort (· ≤ ·)).permutations).toFinset

private theorem mem_permsOfFinset_iff {T : Finset ℕ} {y : List ℕ} :
    y ∈ permsOfFinset T ↔ y.Nodup ∧ y.toFinset = T := by
  simp only [permsOfFinset, List.mem_toFinset, List.mem_permutations]
  have hnodupT : (T.sort (· ≤ ·)).Nodup := T.sort_nodup (· ≤ ·)
  constructor
  · intro hp
    refine ⟨hp.nodup_iff.mpr hnodupT, ?_⟩
    ext d; simp [hp.mem_iff]
  · rintro ⟨hy, rfl⟩
    exact (List.perm_ext_iff_of_nodup hy hnodupT).mpr fun d ↦ by simp

private theorem card_permsOfFinset (T : Finset ℕ) :
    (permsOfFinset T).card = T.card.factorial := by
  rw [permsOfFinset, List.toFinset_card_of_nodup (List.nodup_permutations _ (T.sort_nodup (· ≤ ·))),
    List.length_permutations, Finset.length_sort]

private def curlingBlockFinset (M : Finset ℕ) : Finset (List ℕ) :=
  (Finset.Icc 1 M.card).biUnion fun m ↦ (M.powersetCard m).biUnion permsOfFinset

private theorem mem_curlingBlockFinset_iff {M : Finset ℕ} {y : List ℕ} :
    y ∈ curlingBlockFinset M ↔ y ≠ [] ∧ y.Nodup ∧ ∀ d ∈ y, d ∈ M := by
  simp only [curlingBlockFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
    mem_permsOfFinset_iff]
  constructor
  · rintro ⟨m, ⟨hm1, _⟩, T, ⟨hTM, rfl⟩, hy, rfl⟩
    refine ⟨fun hnil ↦ by subst hnil; simp at hm1, hy, fun d hd ↦ hTM (List.mem_toFinset.mpr hd)⟩
  · rintro ⟨hne, hy, hsub⟩
    have hTM : y.toFinset ⊆ M := fun d hd ↦ hsub d (List.mem_toFinset.mp hd)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil y hne
    exact ⟨y.toFinset.card, ⟨Finset.card_pos.mpr ⟨a, List.mem_toFinset.mpr ha⟩,
      Finset.card_le_card hTM⟩, y.toFinset, ⟨hTM, rfl⟩, hy, rfl⟩

private theorem card_curlingBlockFinset (M : Finset ℕ) :
    (curlingBlockFinset M).card =
      ∑ m ∈ Finset.Icc 1 M.card, m.factorial * M.card.choose m := by
  rw [curlingBlockFinset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_biUnion]
    · calc
        ∑ T ∈ M.powersetCard m, (permsOfFinset T).card
          = ∑ _T ∈ M.powersetCard m, m.factorial := Finset.sum_congr rfl fun T hT ↦ by
              rw [card_permsOfFinset, (Finset.mem_powersetCard.mp hT).2]
        _ = m.factorial * M.card.choose m := by simp [Finset.card_powersetCard, Nat.mul_comm]
    · intro T₁ _ T₂ _ hne
      exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
        hne ((mem_permsOfFinset_iff.mp hy₁).2.symm.trans (mem_permsOfFinset_iff.mp hy₂).2)
  · intro m₁ _ m₂ _ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, mem_permsOfFinset_iff] at hy₁ hy₂
    rcases hy₁ with ⟨T₁, ⟨_, rfl⟩, _, hT₁⟩
    rcases hy₂ with ⟨T₂, ⟨_, rfl⟩, _, hT₂⟩
    rw [← hT₁, hT₂]

private theorem listPow_injective {α : Type*} {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun y : List α ↦ listPow y k) := by
  intro y₁ y₂ hEq
  dsimp only at hEq
  have hlen : y₁.length = y₂.length := by
    have hl := congrArg List.length hEq
    rw [length_listPow, length_listPow] at hl
    exact Nat.eq_of_mul_eq_mul_left hk hl
  have hsplit : ∀ y : List α, listPow y k = y ++ listPow y (k - 1) := fun y ↦ by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact listPow_succ y (k - 1)
  rw [hsplit y₁, hsplit y₂] at hEq
  exact (List.append_inj hEq hlen).1

/-- Exact formula for the curling index $\vartheta(G)$ of any finite non-empty simple graph `G`:
$\vartheta(G) = \sum_{m=1}^{\mathrm{ic}(G)} m! \binom{\mathrm{ic}(G)}{m}$. -/
theorem curlingIndex_eq_sum {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    curlingIndex G =
      ∑ m ∈ Finset.Icc 1 (identityCurlingCount G),
        m.factorial * (identityCurlingCount G).choose m := by
  let M := (presentDegrees G).filter fun d ↦ degMult G d = curlingNumber G
  have hM_card : M.card = identityCurlingCount G := (identityCurlingCount_eq_card_filter G).symm
  have hk : 1 ≤ curlingNumber G := one_le_curlingNumber G
  let f : List ℕ → List ℕ := fun y ↦ listPow y (curlingNumber G)
  have hset : { c : List ℕ | IsCurlingSubsequence G c } =
      f '' (curlingBlockFinset M : Set (List ℕ)) := by
    ext c
    simp only [Set.mem_ofPred_eq, isCurlingSubsequence_iff, Set.mem_image, Finset.mem_coe,
      mem_curlingBlockFinset_iff, M, Finset.mem_filter, f]
    exact ⟨fun ⟨y, hy, hnd, hm, hEq⟩ ↦ ⟨y, ⟨hy, hnd, fun d hd ↦
      ⟨mem_presentDegrees_iff.mpr (by have := hm d hd; omega), hm d hd⟩⟩, hEq.symm⟩,
      fun ⟨y, ⟨hy, hnd, hm⟩, hEq⟩ ↦ ⟨y, hy, hnd, fun d hd ↦ (hm d hd).2, hEq.symm⟩⟩
  rw [curlingIndex, hset, Set.ncard_image_of_injective _ (listPow_injective hk),
    Set.ncard_coe_finset, card_curlingBlockFinset, hM_card]

theorem curlingIndex_eq_one_of_ic_eq_one {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (h : identityCurlingCount G = 1) :
    curlingIndex G = 1 := by rw [curlingIndex_eq_sum, h]; decide

theorem curlingIndex_eq_ic_add_factorial_of_ic_eq_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (h : identityCurlingCount G = 2) :
    curlingIndex G = identityCurlingCount G + (identityCurlingCount G).factorial := by
  rw [curlingIndex_eq_sum, h]; decide

/-! ### Concrete 7-vertex graphs for Illustration 2.5 and `ic(G) = 3` -/

private theorem degMult_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    degMult G d = (Finset.univ.filter fun v : Fin n ↦ G.degree v = d).card := by
  rw [degMult_def]; congr 1
  exact Finset.filter_congr fun v _ ↦ by rw [vertexDeg_eq_degree]

private theorem presentDegrees_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    presentDegrees G = Finset.univ.image (fun v : Fin n ↦ G.degree v) := by
  ext d
  rw [mem_presentDegrees_iff_exists]
  simp [vertexDeg_eq_degree]

/-- Connected simple graph on `Fin 7` realizing vertex degrees `(6, 5, 5, 5, 3, 3, 3)`. -/
@[expose] def illustration25Graph : SimpleGraph (Fin 7) where
  Adj u v :=
    ((u != v) &&
      ((u == 0) || (v == 0) ||
        (u.val ≤ 3 && v.val ≤ 3) ||
        (u.val ≤ 3 && 4 ≤ v.val && u.val + 3 != v.val) ||
        (v.val ≤ 3 && 4 ≤ u.val && v.val + 3 != u.val))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel illustration25Graph.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

theorem illustration25Graph_connected : illustration25Graph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 7, illustration25Graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    all_goals exact SimpleGraph.Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

private theorem illustration25Graph_presentDegrees :
    presentDegrees illustration25Graph = {6, 5, 3} := by rw [presentDegrees_fin_eq]; decide

theorem curlingNumber_illustration25Graph : curlingNumber illustration25Graph = 3 := by
  rw [curlingNumber_eq_sup_degMult, illustration25Graph_presentDegrees]
  simp only [Finset.sup_insert, Finset.sup_singleton, degMult_fin_eq]; decide

private theorem filter_degMult_illustration25Graph :
    ((presentDegrees illustration25Graph).filter
      fun d ↦ degMult illustration25Graph d = curlingNumber illustration25Graph) = {3, 5} := by
  rw [illustration25Graph_presentDegrees, curlingNumber_illustration25Graph,
    Finset.filter_congr fun d _ ↦ by rw [degMult_fin_eq]]
  decide

theorem identityCurlingCount_illustration25Graph :
    identityCurlingCount illustration25Graph = 2 := by
  rw [identityCurlingCount_eq_card_filter, filter_degMult_illustration25Graph]; decide

theorem curlingIndex_illustration25Graph : curlingIndex illustration25Graph = 4 := by
  rw [curlingIndex_eq_ic_add_factorial_of_ic_eq_two illustration25Graph
    identityCurlingCount_illustration25Graph, identityCurlingCount_illustration25Graph]; decide

theorem curlingSubsequences_illustration25Graph :
    { c : List ℕ | IsCurlingSubsequence illustration25Graph c } =
      {[3, 3, 3], [5, 5, 5], [3, 5, 3, 5, 3, 5], [5, 3, 5, 3, 5, 3]} := by
  have hd_iff : ∀ d : ℕ, degMult illustration25Graph d = 3 ↔ d = 3 ∨ d = 5 := fun d ↦ by
    have hmem := Finset.ext_iff.mp filter_degMult_illustration25Graph d
    simp only [Finset.mem_filter, mem_presentDegrees_iff, curlingNumber_illustration25Graph,
      Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  ext c
  rw [Set.mem_ofPred_eq, isCurlingSubsequence_iff, curlingNumber_illustration25Graph]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hd_iff]
  constructor
  · rintro ⟨y, hy, hnd, hm, rfl⟩
    rcases y with _ | ⟨a, _ | ⟨b, _ | ⟨d, ys⟩⟩⟩
    · exact absurd rfl hy
    · rcases hm a (by simp) with rfl | rfl <;> decide
    · simp only [List.nodup_cons, List.mem_singleton] at hnd
      rcases hm a (by simp) with rfl | rfl <;> rcases hm b (by simp) with rfl | rfl
      · exact absurd rfl hnd.1
      · decide
      · decide
      · exact absurd rfl hnd.1
    · simp only [List.nodup_cons, List.mem_cons] at hnd
      rcases hm a (by simp) with rfl | rfl <;>
        rcases hm b (by simp) with rfl | rfl <;>
        rcases hm d (by simp) with rfl | rfl <;> simp at hnd
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[3], by decide, by decide, by decide, by decide⟩
    · exact ⟨[5], by decide, by decide, by decide, by decide⟩
    · exact ⟨[3, 5], by decide, by decide, by decide, by decide⟩
    · exact ⟨[5, 3], by decide, by decide, by decide, by decide⟩

/-- Connected 7-vertex simple graph with degree sequence `(4, 3, 3, 2, 2, 1, 1)`, demonstrating
that $\mathrm{ic}(G) = 3$ yields $\vartheta(G) = 15 \ne 3 + 3! = 9$. -/
@[expose] def thm26CounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    ((u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
     (v == 0 && (u == 1 || u == 2 || u == 3 || u == 4)) ||
     (u == 1 && (v == 2 || v == 5)) || (v == 1 && (u == 2 || u == 5)) ||
     (u == 2 && v == 6) || (v == 2 && u == 6) ||
     (u == 3 && v == 4) || (v == 3 && u == 4)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel thm26CounterexampleGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

theorem thm26CounterexampleGraph_connected : thm26CounterexampleGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 7, thm26CounterexampleGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (v := 2) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

private theorem thm26CounterexampleGraph_presentDegrees :
    presentDegrees thm26CounterexampleGraph = {4, 3, 2, 1} := by
  rw [presentDegrees_fin_eq]; decide

theorem curlingNumber_thm26CounterexampleGraph :
    curlingNumber thm26CounterexampleGraph = 2 := by
  rw [curlingNumber_eq_sup_degMult, thm26CounterexampleGraph_presentDegrees]
  simp only [Finset.sup_insert, Finset.sup_singleton, degMult_fin_eq]; decide

theorem identityCurlingCount_thm26CounterexampleGraph :
    identityCurlingCount thm26CounterexampleGraph = 3 := by
  rw [identityCurlingCount_eq_card_filter, thm26CounterexampleGraph_presentDegrees,
    curlingNumber_thm26CounterexampleGraph, Finset.filter_congr fun d _ ↦ by rw [degMult_fin_eq]]
  decide

theorem curlingIndex_thm26CounterexampleGraph :
    curlingIndex thm26CounterexampleGraph = 15 := by
  rw [curlingIndex_eq_sum, identityCurlingCount_thm26CounterexampleGraph]; decide

theorem curlingIndex_thm26CounterexampleGraph_ne :
    curlingIndex thm26CounterexampleGraph ≠
      identityCurlingCount thm26CounterexampleGraph +
        (identityCurlingCount thm26CounterexampleGraph).factorial := by
  rw [curlingIndex_thm26CounterexampleGraph, identityCurlingCount_thm26CounterexampleGraph]
  decide

/-! ### Curling Number Conjecture for monotone sequences and graph degree sequences -/

/-- One curling extension step: append the curling number of `s` to the end of `s`. -/
noncomputable def curlingStep (s : List ℕ) : List ℕ := s ++ [seqCurlingNumber s]

/-- Iterated curling extension starting from `s`. -/
noncomputable def curlingIter (s : List ℕ) : ℕ → List ℕ
  | 0 => s
  | t + 1 => curlingStep (curlingIter s t)

@[simp] theorem curlingIter_zero (s : List ℕ) : curlingIter s 0 = s := by rfl

@[simp] theorem curlingIter_succ (s : List ℕ) (t : ℕ) :
    curlingIter s (t + 1) = curlingIter s t ++ [seqCurlingNumber (curlingIter s t)] := by rfl

/-- Predicate asserting that the Curling Number Conjecture holds for `s`, i.e., some iterate
`curlingIter s t` has curling number `1`. -/
def SatisfiesCurlingConjecture (s : List ℕ) : Prop :=
  ∃ t : ℕ, seqCurlingNumber (curlingIter s t) = 1

theorem satisfiesCurlingConjecture_iff_exists_getLast_eq_one (s : List ℕ) :
    SatisfiesCurlingConjecture s ↔ ∃ t ≥ 1, (curlingIter s t).getLast? = some 1 := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t + 1, Nat.le_add_left 1 t, ?_⟩
    rw [curlingIter_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), ht]; rfl
  · rintro ⟨t, ht1, hlast⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [curlingIter_succ, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ [])] at hlast
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact ⟨t', hlast⟩

private theorem eq_append_replicate_of_pairwise_antisymm {R : ℕ → ℕ → Prop}
    (hanti : ∀ a b, R a b → R b a → a = b) :
    ∀ {s : List ℕ} {k : ℕ}, (s ++ [k]).Pairwise R →
      ∃ p : List ℕ, k ∉ p ∧ s ++ [k] = p ++ List.replicate ((s ++ [k]).count k) k
  | [], k, _ => ⟨[], List.not_mem_nil, by simp⟩
  | a :: t, k, hp => by
    rw [List.cons_append, List.pairwise_cons] at hp
    obtain ⟨p, hkp, heq⟩ := eq_append_replicate_of_pairwise_antisymm hanti hp.2
    rcases eq_or_ne a k with rfl | hne
    · cases p with
      | nil =>
        refine ⟨[], List.not_mem_nil, ?_⟩
        rw [List.cons_append, List.count_cons_self, List.replicate_succ, List.nil_append,
          ← List.nil_append (List.replicate _ a), ← heq]
      | cons b p' =>
        have hRab : R a b := hp.1 b (by rw [heq]; simp)
        have ha_rep : a ∈ List.replicate ((t ++ [a]).count a) a :=
          List.mem_replicate.mpr ⟨Nat.ne_of_gt (List.count_pos_iff.mpr (by simp)), rfl⟩
        have hpw_rhs : ((b :: p') ++ List.replicate ((t ++ [a]).count a) a).Pairwise R :=
          heq ▸ hp.2
        rw [List.cons_append, List.pairwise_cons] at hpw_rhs
        exact absurd (hanti a b hRab (hpw_rhs.1 a (List.mem_append_right _ ha_rep))).symm
          (fun hba ↦ hkp (by simp [hba]))
    · refine ⟨a :: p, List.not_mem_cons_of_ne_of_not_mem (Ne.symm hne) hkp, ?_⟩
      simp only [List.cons_append, List.count_cons_of_ne hne]
      conv_lhs => rw [heq]

private theorem getLast_block_eq {x y : List ℕ} {q a : ℕ} (hq : 1 ≤ q) (hy : y ≠ [])
    {s : List ℕ} (hEq : s ++ [a] = x ++ listPow y q) :
    ∃ u, y = u ++ [a] := by
  refine ⟨y.dropLast, ?_⟩
  have hpow_split : listPow y q = listPow y (q - 1) ++ y := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega]
    exact listPow_succ_right y (q - 1)
  have h1 := congrArg List.getLast? hEq
  rw [hpow_split, ← List.append_assoc,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []),
    List.getLast?_append_of_ne_nil _ hy, List.getLast?_eq_some_getLast hy,
    List.getLast?_singleton, Option.some.injEq] at h1
  rw [h1]
  exact (List.dropLast_append_getLast hy).symm

private theorem satisfiesCurlingConjecture_of_pairwise_antisymm {R : ℕ → ℕ → Prop}
    (hanti : ∀ a b, R a b → R b a → a = b) {s : List ℕ} (hs : s ≠ []) (hpw : s.Pairwise R) :
    ∃ t ≤ 2, seqCurlingNumber (curlingIter s t) = 1 := by
  set k := seqCurlingNumber s with hk_def
  have hk1 : 1 ≤ k := one_le_seqCurlingNumber_of_ne_nil hs
  by_cases hk_eq1 : k = 1
  · exact ⟨0, Nat.zero_le 2, hk_eq1⟩
  have hk2 : 2 ≤ k := by omega
  set s₁ := curlingIter s 1
  have hs₁_ne : s₁ ≠ [] := by simp [s₁]
  set m := seqCurlingNumber s₁
  have hm1 : 1 ≤ m := one_le_seqCurlingNumber_of_ne_nil hs₁_ne
  by_cases hm_eq1 : m = 1
  · exact ⟨1, by omega, hm_eq1⟩
  have hm2 : 2 ≤ m := by omega
  have hall_s₁ : ∀ {x y : List ℕ} {q : ℕ}, 2 ≤ q → y ≠ [] → s ++ [k] = x ++ listPow y q →
      (∀ z ∈ y, z = k) ∧ ∃ init, s = init ++ [k] := by
    intro x y q hq hy hEq
    obtain ⟨u, rfl⟩ := getLast_block_eq (by omega) hy hEq
    have hpow2 : listPow (u ++ [k]) q =
        listPow (u ++ [k]) (q - 2) ++ (u ++ [k]) ++ (u ++ [k]) := by
      conv_lhs => rw [show q = (q - 2) + 1 + 1 by omega]
      rw [listPow_succ_right, listPow_succ_right, List.append_assoc]
    rcases eq_or_ne u [] with rfl | hu
    · simp only [List.nil_append] at hEq hpow2 ⊢
      exact ⟨fun z hz ↦ by simpa using hz, x ++ listPow [k] (q - 2),
        List.append_cancel_right (by simpa [hpow2, List.append_assoc] using hEq)⟩
    · have hs_eq : s = (x ++ listPow (u ++ [k]) (q - 2)) ++ (u ++ [k] ++ u) := by
        have hc : s = x ++ listPow (u ++ [k]) (q - 2) ++ u ++ [k] ++ u :=
          List.append_cancel_right (by simpa [hpow2, List.append_assoc] using hEq)
        simpa [List.append_assoc] using hc
      have hpw_uku : (u ++ [k] ++ u).Pairwise R := by
        have hpw_s := hpw; rw [hs_eq, List.pairwise_append] at hpw_s; exact hpw_s.2.1
      have hu_eq_k : ∀ a ∈ u, a = k := by
        intro a ha
        rw [List.append_assoc, List.pairwise_append] at hpw_uku
        have hpw_kr := hpw_uku.2.1
        rw [List.singleton_append, List.pairwise_cons] at hpw_kr
        exact hanti a k (hpw_uku.2.2 a ha k (by simp)) (hpw_kr.1 a ha)
      have hu_last : u = u.dropLast ++ [u.getLast hu] := (List.dropLast_append_getLast hu).symm
      have hul_k : u.getLast hu = k := hu_eq_k _ (List.getLast_mem hu)
      refine ⟨fun z hz ↦ ?_, x ++ listPow (u ++ [k]) (q - 2) ++ u ++ [k] ++ u.dropLast, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hz; exact hz.elim (hu_eq_k z) id
      · conv_lhs => rw [hs_eq]; rhs; rhs; rw [hu_last, hul_k]
        simp [List.append_assoc]
  obtain ⟨x₁, y₁, hy₁, hEq₁⟩ := exists_eq_append_listPow_seqCurlingNumber hs₁_ne
  change s ++ [k] = x₁ ++ listPow y₁ m at hEq₁
  obtain ⟨y₁_all_k, init_s, hs_end⟩ := hall_s₁ hm2 hy₁ hEq₁
  obtain ⟨p, hkp, hs_rep⟩ := eq_append_replicate_of_pairwise_antisymm hanti (hs_end ▸ hpw)
  rw [← hs_end] at hs_rep
  obtain ⟨x₀, y₀, hy₀, hEq₀⟩ := exists_eq_append_listPow_seqCurlingNumber hs
  rw [← hk_def] at hEq₀
  have hy₀_all_k : ∀ a ∈ y₀, a = k := by
    have hpow0 : listPow y₀ k = listPow y₀ (k - 2) ++ (y₀ ++ y₀) := by
      conv_lhs => rw [show k = (k - 2) + 1 + 1 by omega]
      rw [listPow_succ_right, listPow_succ_right, List.append_assoc]
    have hpw_yy : (y₀ ++ y₀).Pairwise R := by
      have hpw_s := hpw; rw [hEq₀, hpow0, ← List.append_assoc, List.pairwise_append] at hpw_s
      exact hpw_s.2.1
    rw [List.pairwise_append] at hpw_yy
    obtain ⟨u₀, rfl⟩ := getLast_block_eq hk1 hy₀ (hs_end ▸ hEq₀)
    exact fun a ha ↦ hanti a k (hpw_yy.2.2 a ha k (by simp)) (hpw_yy.2.2 k (by simp) a ha)
  have hr_eq_k : s.count k = k := by
    apply le_antisymm
    · have hr_pos : 1 ≤ s.count k := List.count_pos_iff.mpr (by rw [hs_end]; simp)
      exact le_seqCurlingNumber_of_eq_append_listPow (x := p) (y := [k]) hr_pos
        (List.cons_ne_nil k []) (by simpa [listPow_singleton] using hs_rep)
    · obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil y₀ hy₀
      rw [hy₀_all_k a₀ ha₀] at ha₀
      have hcy₀ : 1 ≤ y₀.count k := List.count_pos_iff.mpr ha₀
      have hcs : s.count k = x₀.count k + k * y₀.count k := by
        conv_lhs => rw [hEq₀]; rw [List.count_append, count_listPow]
      have hle : k * 1 ≤ k * y₀.count k := Nat.mul_le_mul_left k hcy₀
      omega
  have hs₁_rep : s₁ = p ++ List.replicate (k + 1) k := by
    change s ++ [k] = p ++ List.replicate (k + 1) k
    rw [hs_rep, hr_eq_k, List.append_assoc]; congr 1; rw [List.replicate_add, List.replicate_one]
  have hm_eq_k1 : m = k + 1 := by
    apply le_antisymm
    · obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil y₁ hy₁
      rw [y₁_all_k b₀ hb₀] at hb₀
      have hcy₁ : 1 ≤ y₁.count k := List.count_pos_iff.mpr hb₀
      have hcnt1 : s₁.count k = k + 1 := by
        rw [hs₁_rep, List.count_append, List.count_eq_zero_of_not_mem hkp,
          List.count_replicate_self, Nat.zero_add]
      have hcnt2 : s₁.count k = x₁.count k + m * y₁.count k := by
        change (s ++ [k]).count k = _
        conv_lhs => rw [hEq₁]; rw [List.count_append, count_listPow]
      have hle : m * 1 ≤ m * y₁.count k := Nat.mul_le_mul_left m hcy₁
      omega
    · exact le_seqCurlingNumber_of_eq_append_listPow (x := p) (y := [k]) (by omega)
        (List.cons_ne_nil k []) (by simpa [listPow_singleton] using hs₁_rep)
  refine ⟨2, le_rfl, ?_⟩
  set s₂ := curlingIter s 2
  have hs₂_ne : s₂ ≠ [] := by simp [s₂]
  have hs₂_eq : s₂ = p ++ List.replicate (k + 1) k ++ [k + 1] := by
    change s₁ ++ [m] = _; rw [hs₁_rep, hm_eq_k1]
  apply le_antisymm _ (one_le_seqCurlingNumber_of_ne_nil hs₂_ne)
  by_contra hgt1
  set q := seqCurlingNumber s₂
  have hq2 : 2 ≤ q := by omega
  obtain ⟨x₂, w, hw, hEq₂⟩ := exists_eq_append_listPow_seqCurlingNumber hs₂_ne
  change s₂ = x₂ ++ listPow w q at hEq₂
  obtain ⟨u, rfl⟩ := getLast_block_eq (by omega) hw (hs₂_eq ▸ hEq₂)
  have hpow_q : listPow (u ++ [k + 1]) q =
      listPow (u ++ [k + 1]) (q - 2) ++ (u ++ [k + 1]) ++ (u ++ [k + 1]) := by
    conv_lhs => rw [show q = (q - 2) + 1 + 1 by omega]
    rw [listPow_succ_right, listPow_succ_right, List.append_assoc]
  have hcancel :
      (x₂ ++ listPow (u ++ [k + 1]) (q - 2) ++ u) ++ ([k + 1] ++ u) =
        p ++ List.replicate (k + 1) k := by
    refine List.append_cancel_right (bs := [k + 1]) ?_
    calc
      ((x₂ ++ listPow (u ++ [k + 1]) (q - 2) ++ u) ++ ([k + 1] ++ u)) ++ [k + 1]
        = x₂ ++ listPow (u ++ [k + 1]) q := by simp [hpow_q, List.append_assoc]
      _ = s₂ := hEq₂.symm
      _ = (p ++ List.replicate (k + 1) k) ++ [k + 1] := hs₂_eq
  rw [List.append_eq_append_iff] at hcancel
  rcases hcancel with ⟨as, hp_eq, hrep_eq⟩ | ⟨cs, _, hu_eq⟩
  · cases as with
    | nil =>
      rw [List.nil_append] at hrep_eq
      have hk1_mem : k + 1 ∈ List.replicate (k + 1) k := by rw [← hrep_eq]; simp
      have hk1_eq : k + 1 = k := (List.mem_replicate.mp hk1_mem).2
      omega
    | cons a as' =>
      rw [List.singleton_append, List.cons_append, List.cons.injEq] at hrep_eq
      rcases hrep_eq with ⟨_, rfl⟩
      exact hkp (by rw [hp_eq]; simp [List.mem_replicate])
  · have hk1_mem : k + 1 ∈ List.replicate (k + 1) k := by rw [hu_eq]; simp
    have hk1_eq : k + 1 = k := (List.mem_replicate.mp hk1_mem).2
    omega

theorem satisfiesCurlingConjecture_of_pairwise_le {s : List ℕ}
    (hs : s ≠ []) (hmono : s.Pairwise (· ≤ ·)) :
    SatisfiesCurlingConjecture s := by
  obtain ⟨t, _, ht⟩ := satisfiesCurlingConjecture_of_pairwise_antisymm
    (fun _ _ ↦ Nat.le_antisymm) hs hmono
  exact ⟨t, ht⟩

theorem satisfiesCurlingConjecture_of_pairwise_ge {s : List ℕ}
    (hs : s ≠ []) (hanti : s.Pairwise (· ≥ ·)) :
    SatisfiesCurlingConjecture s := by
  obtain ⟨t, _, ht⟩ := satisfiesCurlingConjecture_of_pairwise_antisymm
    (fun _ _ h₁ h₂ ↦ Nat.le_antisymm h₂ h₁) hs hanti
  exact ⟨t, ht⟩

theorem satisfiesCurlingConjecture_degreeSeqAsc {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    SatisfiesCurlingConjecture (degreeSeqAsc G) :=
  satisfiesCurlingConjecture_of_pairwise_le
    (List.length_pos_iff.mp (by rw [length_degreeSeqAsc]; exact Fintype.card_pos))
    (pairwise_degreeSeqAsc G)

theorem satisfiesCurlingConjecture_degreeSeqDesc {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    SatisfiesCurlingConjecture (degreeSeqDesc G) :=
  satisfiesCurlingConjecture_of_pairwise_ge
    (List.length_pos_iff.mp (by rw [length_degreeSeqDesc]; exact Fintype.card_pos))
    (pairwise_degreeSeqDesc G)

/-- Connected-graph specialization of the Curling Number Conjecture for ascending degree sequences.
-/
theorem satisfiesCurlingConjecture_degreeSeqAsc_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    SatisfiesCurlingConjecture (degreeSeqAsc G) := by
  have := hconn.nonempty
  exact satisfiesCurlingConjecture_degreeSeqAsc G

/-- Connected-graph specialization of the Curling Number Conjecture for descending degree
sequences. -/
theorem satisfiesCurlingConjecture_degreeSeqDesc_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    SatisfiesCurlingConjecture (degreeSeqDesc G) := by
  have := hconn.nonempty
  exact satisfiesCurlingConjecture_degreeSeqDesc G

end Papers.arxiv_1506_00813
