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
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Competition Graphs and Finite Jaco Graphs

This module formalizes competition graphs of directed graphs, the infinite and finite Jaco graphs
of order `1` (Kok, Susanth, Kalayathankal, arXiv:1502.01824), and the structural characterization
of the competition graph of a finite Jaco graph under standard Lean axioms.

## Main declarations

- `competitionGraph`: the competition graph of a digraph `D`, connecting distinct vertices that
  share a common out-neighbor.
- `jacoUpper`, `jacoInDeg`: the recursive upper-neighbor bound and indegree sequence of `J_∞(1)`.
- `jacoInfDigraph`, `jacoDigraph`: the infinite and finite order-`1` Jaco digraphs.
- `jacoDigraph_connected`, `jacoDigraph_consecutive_tails`, `jacoDigraph_degree_le`: structural
  properties of finite Jaco digraphs.
- `competitionGraph_jacoDigraph`: explicit edge-deletion characterization of `C(J_n(1))` for
  `5 ≤ n`.

## Source correspondence

- `main.tex` lines 43–78 (`arXiv:1502.01824v2`):
  - Section 1.1 (lines 53–56): `competitionGraph`, `competitionGraph_adj_iff_not_disjoint`.
  - Section 1.2 (lines 57–60): `jacoUpper`, `jacoInDeg`, `jacoInfDigraph`, `jacoDigraph`,
    `jacoInfDigraph_consecutive_tails`, `jacoDigraph_consecutive_tails`, `jacoDigraph_degree_le`.
  - Theorem 1.1 (lines 61–78): `competitionGraph_jacoDigraph_eq_bot`,
    `competitionGraph_jacoDigraph`.
-/

namespace Papers.arxiv_1502_01824

public section

open Finset

/-! ## Competition Graphs -/

section CompetitionGraph

/-- The competition graph of a directed graph `D`: an undirected simple graph on the same vertex
set whose edges join distinct vertices sharing a common out-neighbor in `D`. -/
def competitionGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : V, D.Adj u w ∧ D.Adj v w
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `competitionGraph`. -/
lemma competitionGraph_def {V : Type*} (D : Digraph V) :
    competitionGraph D =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : V, D.Adj u w ∧ D.Adj v w
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hu, hv⟩ ↦ ⟨hv, hu⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `competitionGraph D`. -/
@[simp, grind =] theorem competitionGraph_adj {V : Type*} (D : Digraph V) (u v : V) :
    (competitionGraph D).Adj u v ↔ u ≠ v ∧ ∃ w : V, D.Adj u w ∧ D.Adj v w := by rfl

/-- Two distinct vertices are adjacent in `competitionGraph D` if and only if their
out-neighborhoods in `D` are not disjoint. -/
theorem competitionGraph_adj_iff_not_disjoint {V : Type*} (D : Digraph V) (u v : V) :
    (competitionGraph D).Adj u v ↔
      u ≠ v ∧ ¬ Disjoint (D.outNeighborSet u) (D.outNeighborSet v) := by
  simp only [competitionGraph_adj, Set.not_disjoint_iff, Digraph.mem_outNeighborSet_iff]

/-- The competition graph of the empty digraph `⊥` is the empty simple graph `⊥`. -/
@[simp] theorem competitionGraph_bot {V : Type*} : competitionGraph (⊥ : Digraph V) = ⊥ := by
  ext; simp

/-- The competition graph construction is monotone with respect to spanning subdigraphs. -/
@[gcongr, mono] theorem competitionGraph_mono {V : Type*} {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    competitionGraph D₁ ≤ competitionGraph D₂ := fun _ _ ⟨hne, w, hu, hv⟩ ↦
  ⟨hne, w, h hu, h hv⟩

end CompetitionGraph

/-! ## The Jaco Sequence -/

section JacoSequence

/-- Upper neighbor bound `2 * k - d⁻(v_k)` of vertex `k` in the infinite Jaco graph of order `1`,
with `jacoUpper 0 = 0` as sentinel value outside `ℕ+`. -/
def jacoUpper : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    2 * (k + 1) -
      ((Finset.Ico 1 (k + 1)).attach.filter fun j ↦ k + 1 ≤ jacoUpper j.1).card
termination_by k => k
decreasing_by all_goals exact (Finset.mem_Ico.mp (Subtype.coe_prop _)).2

/-- Indegree `d⁻(v_k)` of vertex `k` in the infinite Jaco graph of order `1`, counting indices
`j ∈ [1, k)` with `k ≤ jacoUpper j`. -/
def jacoInDeg (k : ℕ) : ℕ := #{j ∈ Finset.Ico 1 k | k ≤ jacoUpper j}

/-- Definitional unfolding of `jacoInDeg`. -/
lemma jacoInDeg_def (k : ℕ) :
    jacoInDeg k = #{j ∈ Finset.Ico 1 k | k ≤ jacoUpper j} := by rfl

/-- Sentinel value `jacoUpper 0 = 0`. -/
@[simp] theorem jacoUpper_zero : jacoUpper 0 = 0 := by simp [jacoUpper]
/-- Sentinel value `jacoInDeg 0 = 0`. -/
@[simp] theorem jacoInDeg_zero : jacoInDeg 0 = 0 := by simp [jacoInDeg_def]
/-- Vertex `1` is a source in the infinite Jaco graph, so `jacoInDeg 1 = 0`. -/
@[simp] theorem jacoInDeg_one : jacoInDeg 1 = 0 := by simp [jacoInDeg_def]

/-- Recursive equation `jacoUpper (k + 1) = 2 * (k + 1) - jacoInDeg (k + 1)`. -/
theorem jacoUpper_succ (k : ℕ) : jacoUpper (k + 1) = 2 * (k + 1) - jacoInDeg (k + 1) := by
  rw [jacoUpper, jacoInDeg_def]; congr 1
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩)

/-- Explicit subtraction formula for `jacoUpper k` when `1 ≤ k`. -/
theorem jacoUpper_eq_sub {k : ℕ} (hk : 1 ≤ k) : jacoUpper k = 2 * k - jacoInDeg k := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩; exact jacoUpper_succ m

/-- Every positive index `k` has strictly fewer than `k` incoming arcs. -/
theorem jacoInDeg_le_pred (k : ℕ) : jacoInDeg k ≤ k - 1 := by
  rw [jacoInDeg_def]; exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico 1 k)

/-- Every positive vertex `k` has upper bound strictly exceeding `k`. -/
theorem lt_jacoUpper {k : ℕ} (hk : 1 ≤ k) : k < jacoUpper k := by
  rw [jacoUpper_eq_sub hk]; have hle := jacoInDeg_le_pred k; omega

/-- Every natural number `k` satisfies `k ≤ jacoUpper k`. -/
theorem le_jacoUpper (k : ℕ) : k ≤ jacoUpper k := by
  cases k with
  | zero => simp
  | succ m => exact (lt_jacoUpper (by omega : 1 ≤ m + 1)).le

private theorem jacoInDeg_succ_add_eq {k : ℕ} (hk : 1 ≤ k) :
    jacoInDeg (k + 1) + #{j ∈ Finset.Ico 1 k | jacoUpper j = k} = jacoInDeg k + 1 := by
  have hk_lt : k < jacoUpper k := lt_jacoUpper hk
  have hS_succ : (Finset.Ico 1 (k + 1)).filter (fun j ↦ k + 1 ≤ jacoUpper j) =
      insert k ((Finset.Ico 1 k).filter fun j ↦ k + 1 ≤ jacoUpper j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hj1, hjk⟩, hle⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | hjk_eq
      exacts [.inr ⟨⟨hj1, hlt⟩, hle⟩, .inl hjk_eq]
    · rintro (rfl | ⟨⟨hj1, hjk⟩, hle⟩)
      exacts [⟨⟨hk, Nat.lt_succ_self _⟩, hk_lt⟩, ⟨⟨hj1, Nat.lt_succ_of_lt hjk⟩, hle⟩]
  have hk_notMem : k ∉ (Finset.Ico 1 k).filter (fun j ↦ k + 1 ≤ jacoUpper j) := by simp
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.Ico 1 k).filter fun j ↦ k ≤ jacoUpper j) (fun j ↦ k + 1 ≤ jacoUpper j)
  have hf1 : ((Finset.Ico 1 k).filter fun j ↦ k ≤ jacoUpper j).filter
      (fun j ↦ k + 1 ≤ jacoUpper j) = (Finset.Ico 1 k).filter fun j ↦ k + 1 ≤ jacoUpper j := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, h2⟩ ↦ ⟨h, h2⟩, fun ⟨h, h2⟩ ↦ ⟨⟨h, by omega⟩, h2⟩⟩
  have hf2 : ((Finset.Ico 1 k).filter fun j ↦ k ≤ jacoUpper j).filter
      (fun j ↦ ¬ k + 1 ≤ jacoUpper j) = (Finset.Ico 1 k).filter fun j ↦ jacoUpper j = k := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h, h1⟩, h2⟩ ↦ ⟨h, by omega⟩, fun ⟨h, heq⟩ ↦ ⟨⟨h, by omega⟩, by omega⟩⟩
  rw [hf1, hf2] at hsplit
  rw [jacoInDeg_def, jacoInDeg_def, hS_succ, Finset.card_insert_of_notMem hk_notMem]; omega

private theorem jacoUpper_lt_succ_of_le : ∀ n : ℕ, ∀ k ≤ n, jacoUpper k < jacoUpper (k + 1)
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0; rw [jacoUpper_zero, jacoUpper_succ, jacoInDeg_one]; decide
  | n + 1, k, hk => by
    have IH := jacoUpper_lt_succ_of_le n
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hkn | rfl
    · exact IH k (Nat.lt_succ_iff.mp hkn)
    · have hmono_prefix : ∀ a b, a < b → b ≤ n + 1 → jacoUpper a < jacoUpper b := by
        intro a b hab hbn; induction b with
        | zero => omega
        | succ m ih =>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hab with ham | hbm
          · exact (ih ham (Nat.le_of_lt hbn)).trans (IH m (Nat.le_of_succ_le_succ hbn))
          · simpa [hbm] using IH m (Nat.le_of_succ_le_succ hbn)
      have hcard_le : #{j ∈ Finset.Ico 1 (n + 1) | jacoUpper j = n + 1} ≤ 1 := by
        rw [Finset.card_le_one]; intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; by_contra hne
        rcases lt_or_gt_of_ne hne with hab | hba
        · have := hmono_prefix a b hab hb.1.2.le; omega
        · have := hmono_prefix b a hba ha.1.2.le; omega
      have hsucc := jacoInDeg_succ_add_eq (by omega : 1 ≤ n + 1)
      have hle_n : jacoInDeg (n + 1) ≤ n := by simpa using jacoInDeg_le_pred (n + 1)
      have hu1 := jacoUpper_succ n; have hu2 := jacoUpper_succ (n + 1); omega

/-- The upper bound sequence `jacoUpper` is strictly increasing on `ℕ`. -/
theorem jacoUpper_strictMono : StrictMono jacoUpper :=
  strictMono_nat_of_lt_succ fun k ↦ jacoUpper_lt_succ_of_le k k le_rfl

/-- The upper bound sequence `jacoUpper` is monotone on `ℕ`. -/
theorem jacoUpper_mono : Monotone jacoUpper := jacoUpper_strictMono.monotone

/-- Explicit step identity for `jacoInDeg (k + 1)` when `1 ≤ k`. -/
theorem jacoInDeg_succ_eq_sub {k : ℕ} (hk : 1 ≤ k) :
    jacoInDeg (k + 1) = jacoInDeg k + 1 - #{j ∈ Finset.Ico 1 k | jacoUpper j = k} := by
  have h := jacoInDeg_succ_add_eq hk; omega

/-- Consecutive values of `jacoInDeg` are nondecreasing. -/
theorem jacoInDeg_le_succ (k : ℕ) : jacoInDeg k ≤ jacoInDeg (k + 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have hcard : #{j ∈ Finset.Ico 1 (m + 1) | jacoUpper j = m + 1} ≤ 1 := by
      rw [Finset.card_le_one]; intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact jacoUpper_strictMono.injective (ha.2.trans hb.2.symm)
    have h := jacoInDeg_succ_add_eq (by omega : 1 ≤ m + 1); omega

/-- The Jaco indegree sequence `jacoInDeg` is monotone on `ℕ`. -/
theorem jacoInDeg_mono : Monotone jacoInDeg := monotone_nat_of_le_succ jacoInDeg_le_succ

/-- Consecutive values of `jacoInDeg` increase by at most `1`. -/
theorem jacoInDeg_succ_sub (k : ℕ) : jacoInDeg (k + 1) - jacoInDeg k ≤ 1 := by
  cases k with
  | zero => simp
  | succ m => have h := jacoInDeg_succ_add_eq (by omega : 1 ≤ m + 1); omega

/-- Successive differences `jacoUpper (k + 1) - jacoUpper k` lie in `{1, 2}`. -/
theorem jacoUpper_succ_sub_mem (k : ℕ) :
    jacoUpper (k + 1) - jacoUpper k ∈ ({1, 2} : Set ℕ) := by
  cases k with
  | zero => rw [jacoUpper_zero, jacoUpper_succ, jacoInDeg_one]; simp
  | succ m =>
    have h1 : jacoInDeg (m + 1) ≤ jacoInDeg (m + 1 + 1) := jacoInDeg_le_succ (m + 1)
    have h2 : jacoInDeg (m + 1 + 1) - jacoInDeg (m + 1) ≤ 1 := jacoInDeg_succ_sub (m + 1)
    have hle : jacoInDeg (m + 1) ≤ m := by simpa using jacoInDeg_le_pred (m + 1)
    have hu1 := jacoUpper_succ m; have hu2 := jacoUpper_succ (m + 1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Successive values of `jacoUpper` differ by `1` or `2`. -/
theorem jacoUpper_succ_eq (k : ℕ) :
    jacoUpper (k + 1) = jacoUpper k + 1 ∨ jacoUpper (k + 1) = jacoUpper k + 2 := by
  have hmem := jacoUpper_succ_sub_mem k
  have hlt : jacoUpper k < jacoUpper (k + 1) := jacoUpper_strictMono (Nat.lt_succ_self k)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega

/-- The outdegree-like difference `k - jacoInDeg k` is monotone nondecreasing on `ℕ`. -/
theorem jacoSub_mono : Monotone (fun k ↦ k - jacoInDeg k) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hle : jacoInDeg k ≤ k := (jacoInDeg_le_pred k).trans (Nat.sub_le k 1)
  have hsub : jacoInDeg (k + 1) - jacoInDeg k ≤ 1 := jacoInDeg_succ_sub k
  omega

/-- Concrete value `jacoUpper 1 = 2`. -/
@[simp] theorem jacoUpper_one : jacoUpper 1 = 2 := by rw [jacoUpper_succ, jacoInDeg_one]

/-- Concrete value `jacoUpper 2 = 3`. -/
@[simp] theorem jacoUpper_two : jacoUpper 2 = 3 := by
  rw [jacoUpper_succ, jacoInDeg_def]
  have hf : (Finset.Ico 1 2).filter (fun j ↦ 2 ≤ jacoUpper j) = {1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ by omega, by rintro rfl; simp⟩
  rw [hf, Finset.card_singleton]

/-- Concrete value `jacoUpper 3 = 5`. -/
@[simp] theorem jacoUpper_three : jacoUpper 3 = 5 := by
  rw [jacoUpper_succ, jacoInDeg_def]
  have hf : (Finset.Ico 1 3).filter (fun j ↦ 3 ≤ jacoUpper j) = {2} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun ⟨h, hj⟩ ↦ ?_, by rintro rfl; simp⟩
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · simp at hj
    · rfl
  rw [hf, Finset.card_singleton]

end JacoSequence

/-! ## Infinite and Finite Jaco Digraphs -/

section JacoDigraph

/-- The infinite Jaco digraph of order `1` on vertex set `ℕ+`, with an arc `(i, j)` whenever
`i < j` and `j ≤ jacoUpper i`. -/
def jacoInfDigraph : Digraph ℕ+ where
  Adj i j := i < j ∧ j.1 ≤ jacoUpper i.1

/-- Definitional unfolding of `jacoInfDigraph`. -/
lemma jacoInfDigraph_def :
    jacoInfDigraph = ⟨fun i j ↦ i < j ∧ j.1 ≤ jacoUpper i.1⟩ := by rfl

/-- Adjacency characterization for `jacoInfDigraph`. -/
@[simp, grind =] theorem jacoInfDigraph_adj (i j : ℕ+) :
    jacoInfDigraph.Adj i j ↔ i < j ∧ j.1 ≤ jacoUpper i.1 := by rfl

/-- `jacoInfDigraph` is oriented (asymmetric). -/
theorem jacoInfDigraph_isOriented : jacoInfDigraph.IsOriented := fun _ _ hij hji ↦
  (lt_asymm hij.1 hji.1).elim

/-- `jacoInfDigraph` is loopless. -/
theorem jacoInfDigraph_isLoopless : jacoInfDigraph.IsLoopless :=
  jacoInfDigraph_isOriented.isLoopless

/-- Consecutive-tail property of `jacoInfDigraph`: if `(i, j)` is an arc and `i < k < j`, then
`(k, j)` is also an arc. -/
theorem jacoInfDigraph_consecutive_tails {i k j : ℕ+}
    (hij : jacoInfDigraph.Adj i j) (hik : i < k) (hkj : k < j) :
    jacoInfDigraph.Adj k j :=
  ⟨hkj, hij.2.trans (jacoUpper_mono hik.le)⟩

/-- The finite Jaco digraph of order `1` on `Fin n` (indexing vertices `0, ..., n - 1` for
`v_1, ..., v_n`), with an arc `(u, v)` whenever `u < v` and `v + 1 ≤ jacoUpper (u + 1)`. -/
def jacoDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val < v.val ∧ v.val + 1 ≤ jacoUpper (u.val + 1)

/-- Definitional unfolding of `jacoDigraph`. -/
lemma jacoDigraph_def (n : ℕ) :
    jacoDigraph n = ⟨fun u v ↦ u.val < v.val ∧ v.val + 1 ≤ jacoUpper (u.val + 1)⟩ := by rfl

/-- Adjacency characterization for `jacoDigraph n`. -/
@[simp, grind =] theorem jacoDigraph_adj (n : ℕ) (u v : Fin n) :
    (jacoDigraph n).Adj u v ↔ u.val < v.val ∧ v.val + 1 ≤ jacoUpper (u.val + 1) := by rfl

/-- Decidable adjacency relation on `jacoDigraph n`. -/
instance instDecidableRelJacoDigraphAdj (n : ℕ) : DecidableRel (jacoDigraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val ∧ v.val + 1 ≤ jacoUpper (u.val + 1)))

/-- `jacoDigraph n` is oriented (asymmetric). -/
theorem jacoDigraph_isOriented (n : ℕ) : (jacoDigraph n).IsOriented := by
  intro u v huv hvu; rw [jacoDigraph_adj] at huv hvu; omega

/-- `jacoDigraph n` is loopless. -/
theorem jacoDigraph_isLoopless (n : ℕ) : (jacoDigraph n).IsLoopless :=
  (jacoDigraph_isOriented n).isLoopless

/-- `jacoDigraph n` is an orientation of its underlying inclusive simple graph. -/
theorem jacoDigraph_isOrientationOf (n : ℕ) :
    (jacoDigraph n).IsOrientationOf (jacoDigraph n).toSimpleGraphInclusive :=
  ⟨jacoDigraph_isOriented n, rfl⟩

/-- Every consecutive vertex pair `(u, u + 1)` forms a forward arc in `jacoDigraph n`. -/
theorem jacoDigraph_succ_adj {n : ℕ} (u : Fin n) (hu : u.val + 1 < n) :
    (jacoDigraph n).Adj u ⟨u.val + 1, hu⟩ := by
  rw [jacoDigraph_adj]; have hlt := lt_jacoUpper (by omega : 1 ≤ u.val + 1); dsimp only; omega

/-- For `1 ≤ n`, the underlying simple graph of `jacoDigraph n` is connected. -/
theorem jacoDigraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (jacoDigraph n).toSimpleGraphInclusive.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, hn⟩, fun w ↦ ?_⟩
  have hreach : ∀ k : ℕ, ∀ hk : k < n,
      (jacoDigraph n).toSimpleGraphInclusive.Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
    intro k hk; induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      have hm : m < n := Nat.lt_of_succ_lt hk
      exact (ih hm).trans (SimpleGraph.Adj.reachable
        ⟨Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self m)),
          .inl (jacoDigraph_succ_adj ⟨m, hm⟩ hk)⟩)
  exact hreach w.val w.isLt

/-- Consecutive-tail property of `jacoDigraph n`: if `(u, v)` is an arc and `u < w < v`, then
`(w, v)` is also an arc. -/
theorem jacoDigraph_consecutive_tails {n : ℕ} {u w v : Fin n}
    (huv : (jacoDigraph n).Adj u v) (huw : u.val < w.val) (hwv : w.val < v.val) :
    (jacoDigraph n).Adj w v :=
  ⟨hwv, huv.2.trans (jacoUpper_mono (Nat.succ_le_succ huw.le))⟩

/-- The indegree of vertex `u` in `jacoDigraph n` equals `jacoInDeg (u.val + 1)`. -/
theorem jacoDigraph_inDegree_eq (n : ℕ) (u : Fin n) :
    (jacoDigraph n).inDegree u = jacoInDeg (u.val + 1) := by
  rw [Digraph.inDegree_eq_card_filter, jacoInDeg_def]
  refine Finset.card_bij (fun v _ ↦ v.val + 1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ hv.1⟩, hv.2⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨⟨j - 1, by omega⟩, ?_, by dsimp only; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj]
    exact ⟨by omega, by simpa [Nat.sub_add_cancel hj.1.1] using hj.2⟩

/-- The outdegree of vertex `u` in `jacoDigraph n` equals
`min n (jacoUpper (u.val + 1)) - (u.val + 1)`. -/
theorem jacoDigraph_outDegree_eq (n : ℕ) (u : Fin n) :
    (jacoDigraph n).outDegree u = min n (jacoUpper (u.val + 1)) - (u.val + 1) := by
  rw [Digraph.outDegree_eq_card_filter, ← Nat.card_Ico]
  refine Finset.card_bij (fun v _ ↦ v.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj] at hv
    exact Finset.mem_Ico.mpr ⟨hv.1, lt_min v.isLt hv.2⟩
  · intro j hj
    simp only [Finset.mem_Ico, lt_min_iff] at hj
    refine ⟨⟨j, hj.2.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, jacoDigraph_adj]
    exact ⟨hj.1, hj.2.2⟩

/-- Adding `(u.val + 1)` to `(jacoDigraph n).outDegree u` recovers
`min n (jacoUpper (u.val + 1))`. -/
theorem jacoDigraph_add_outDegree_eq (n : ℕ) (u : Fin n) :
    (u.val + 1) + (jacoDigraph n).outDegree u = min n (jacoUpper (u.val + 1)) := by
  rw [jacoDigraph_outDegree_eq]
  have hlt := lt_jacoUpper (by omega : 1 ≤ u.val + 1)
  have hu : u.val + 1 ≤ n := u.isLt
  omega

/-- For any vertex `u : Fin n`, `u.val + (jacoDigraph n).outDegree u < n`. -/
theorem jacoDigraph_add_outDegree_lt (n : ℕ) (u : Fin n) :
    u.val + (jacoDigraph n).outDegree u < n := by
  have h := jacoDigraph_add_outDegree_eq n u; omega

/-- The sum of outdegree and indegree at `u` in `jacoDigraph n` is at most `u.val + 1`. -/
theorem jacoDigraph_outDegree_add_inDegree_le (n : ℕ) (u : Fin n) :
    (jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u ≤ u.val + 1 := by
  rw [jacoDigraph_outDegree_eq, jacoDigraph_inDegree_eq]
  have hu := jacoUpper_eq_sub (by omega : 1 ≤ u.val + 1)
  have hle : jacoInDeg (u.val + 1) ≤ u.val := by simpa using jacoInDeg_le_pred (u.val + 1)
  omega

/-- Every vertex `u` has degree at most `u.val + 1` in the underlying simple graph of
`jacoDigraph n`. -/
theorem jacoDigraph_degree_le (n : ℕ) (u : Fin n)
    [Fintype ((jacoDigraph n).toSimpleGraphInclusive.neighborSet u)] :
    (jacoDigraph n).toSimpleGraphInclusive.degree u ≤ u.val + 1 := by
  classical
  have hdeg : (jacoDigraph n).toSimpleGraphInclusive.degree u =
      (jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u := by
    rw [← SimpleGraph.ncard_neighborSet]
    have h1 := (jacoDigraph_isOrientationOf n).outDegree_add_inDegree u
    rw [← SimpleGraph.ncard_neighborSet] at h1
    exact h1.symm
  rw [hdeg]; exact jacoDigraph_outDegree_add_inDegree_le n u

end JacoDigraph

/-! ## Competition Graph of a Finite Jaco Graph -/

section Theorem11

private lemma spanningCoe_induce_adj {V : Type*} (G : SimpleGraph V) (S : Set V) (u v : V) :
    ((G.induce S).spanningCoe).Adj u v ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  rw [SimpleGraph.map_adj]
  simp only [SimpleGraph.induce_adj, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨u', v', hadj, rfl, rfl⟩; exact ⟨u'.2, v'.2, hadj⟩
  · rintro ⟨hu, hv, hadj⟩; exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, rfl, rfl⟩

/-- Adjacency characterization for `competitionGraph (jacoDigraph n)`. -/
theorem competitionGraph_jacoDigraph_adj_iff {n : ℕ} (u v : Fin n) :
    (competitionGraph (jacoDigraph n)).Adj u v ↔
      u ≠ v ∧ max u.val v.val + 2 ≤ n ∧
        max u.val v.val + 2 ≤ jacoUpper (min u.val v.val + 1) := by
  rw [competitionGraph_adj]
  refine and_congr_right fun hne ↦ ?_
  have hval_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  constructor
  · rintro ⟨w, huw, hvw⟩
    rw [jacoDigraph_adj] at huw hvw
    rcases lt_or_gt_of_ne hval_ne with huv | hvu
    · rw [max_eq_right huv.le, min_eq_left huv.le]; exact ⟨by omega, by omega⟩
    · rw [max_eq_left hvu.le, min_eq_right hvu.le]; exact ⟨by omega, by omega⟩
  · rintro ⟨hn_bound, hjaco_bound⟩
    refine ⟨⟨max u.val v.val + 1, by omega⟩, ?_, ?_⟩
    · rw [jacoDigraph_adj]
      have hmono := jacoUpper_mono (Nat.succ_le_succ (min_le_left u.val v.val))
      dsimp only; exact ⟨by omega, hjaco_bound.trans hmono⟩
    · rw [jacoDigraph_adj]
      have hmono := jacoUpper_mono (Nat.succ_le_succ (min_le_right u.val v.val))
      dsimp only; exact ⟨by omega, hjaco_bound.trans hmono⟩

private theorem competitionGraph_jacoDigraph_adj_of_lt {n : ℕ} {u v : Fin n}
    (huv : u.val < v.val) :
    (competitionGraph (jacoDigraph n)).Adj u v ↔
      v.val + 2 ≤ n ∧ v.val + 2 ≤ jacoUpper (u.val + 1) := by
  rw [competitionGraph_jacoDigraph_adj_iff, max_eq_right huv.le, min_eq_left huv.le]
  exact and_iff_right (Fin.ne_of_val_ne huv.ne)

private lemma two_le_of_add_two_le_jacoUpper {a b : ℕ} (hab : a < b)
    (hb : b + 2 ≤ jacoUpper (a + 1)) : 2 ≤ a := by
  by_contra ha
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · rw [jacoUpper_one] at hb; omega
  · rw [jacoUpper_two] at hb; omega

/-- For `n ≤ 4`, every vertex of the competition graph of `jacoDigraph n` is isolated. -/
theorem competitionGraph_jacoDigraph_eq_bot {n : ℕ} (hn : n ≤ 4) :
    competitionGraph (jacoDigraph n) = ⊥ := by
  ext u v
  simp only [SimpleGraph.bot_adj, iff_false]
  wlog huv_le : u.val ≤ v.val with H
  · exact fun hadj ↦ H hn v u (Nat.le_of_not_ge huv_le) hadj.symm
  rcases eq_or_lt_of_le huv_le with heq | huv
  · exact (Fin.ext heq ▸ · |>.ne rfl)
  rw [competitionGraph_jacoDigraph_adj_of_lt huv]
  rintro ⟨hv_n, hv_jaco⟩
  have hu2 := two_le_of_add_two_le_jacoUpper huv hv_jaco
  omega

/-- Main characterization of the competition graph of a finite Jaco graph for `5 ≤ n`: it
is obtained from the subgraph induced by `{v_i | 3 ≤ i ≤ n - 1}` (in 0-based `Fin n` indexing,
`2 ≤ u.val ∧ u.val + 1 ≤ n - 1`) by deleting the terminal edges `v_i v_{m_i}` with
`m_i = i + d⁺(v_i)` for `3 ≤ i ≤ n - 2`. -/
theorem competitionGraph_jacoDigraph {n : ℕ} (hn : 5 ≤ n) :
    competitionGraph (jacoDigraph n) =
      (((jacoDigraph n).toSimpleGraphInclusive.induce
        {u : Fin n | 2 ≤ u.val ∧ u.val + 1 ≤ n - 1}).spanningCoe).deleteEdges
        {e | ∃ i : Fin n, 2 ≤ i.val ∧ i.val + 1 ≤ n - 2 ∧
          e = s(i, ⟨i.val + (jacoDigraph n).outDegree i, jacoDigraph_add_outDegree_lt n i⟩)} := by
  ext u v
  wlog huv_le : u.val ≤ v.val with H
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := SimpleGraph.deleteEdges _ _)]
    exact H hn v u (Nat.le_of_not_ge huv_le)
  rcases eq_or_lt_of_le huv_le with heq | huv
  · obtain rfl : u = v := Fin.ext heq; simp
  rw [competitionGraph_jacoDigraph_adj_of_lt huv, SimpleGraph.deleteEdges_adj,
    spanningCoe_induce_adj]
  simp only [Set.mem_ofPred_eq, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    jacoDigraph_adj, Fin.ne_of_val_ne huv.ne, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hv_n, hv_jaco⟩
    have hu2 : 2 ≤ u.val := two_le_of_add_two_le_jacoUpper huv hv_jaco
    refine ⟨⟨⟨hu2, by omega⟩, ⟨by omega, by omega⟩, .inl ⟨huv, by omega⟩⟩, ?_⟩
    rintro ⟨i, _, _, hi_eq⟩
    have hi_lt : i.val < i.val + (jacoDigraph n).outDegree i := by
      have hadd := jacoDigraph_add_outDegree_eq n i
      have hlt := lt_jacoUpper (by omega : 1 ≤ i.val + 1); omega
    rcases Sym2.eq_iff.mp hi_eq with ⟨rfl, hm⟩ | ⟨hm, rfl⟩
    · have hm_val : v.val = u.val + (jacoDigraph n).outDegree u := by
        simpa using congrArg Fin.val hm
      have hadd := jacoDigraph_add_outDegree_eq n u; omega
    · have hm_val : u.val = v.val + (jacoDigraph n).outDegree v := by
        simpa using congrArg Fin.val hm
      omega
  · rintro ⟨⟨⟨hu2, _⟩, ⟨_, hv_n⟩, hdir⟩, hnot_del⟩
    have hv_jaco : v.val + 1 ≤ jacoUpper (u.val + 1) := by
      rcases hdir with ⟨_, hle⟩ | ⟨hvu, _⟩ <;> [exact hle; omega]
    refine ⟨by omega, ?_⟩
    by_contra hlt_fail
    have hv_eq : v.val + 1 = jacoUpper (u.val + 1) := by omega
    apply hnot_del
    refine ⟨u, hu2, by omega, ?_⟩
    have hadd := jacoDigraph_add_outDegree_eq n u
    have hmin : min n (jacoUpper (u.val + 1)) = jacoUpper (u.val + 1) := by omega
    rw [hmin] at hadd
    rw [show v = ⟨u.val + (jacoDigraph n).outDegree u, jacoDigraph_add_outDegree_lt n u⟩ from
      Fin.ext (by dsimp only; omega)]

end Theorem11

end

end Papers.arxiv_1502_01824
