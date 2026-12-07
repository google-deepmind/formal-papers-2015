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

public import Papers.arxiv_1502_01824.JacoCompetition
public import Papers.arxiv_1502_01824.GrogAlgorithm

/-!
# Jaconian Vertices and Grog Numbers of Finite Jaco Graphs

This module formalizes the Jaconian vertex of finite order-`1` Jaco graphs, its degree and
outdegree bounds, the recursive arc-count identity, and the exact and recursive formulas for the
oriented and undirected grog numbers of finite Jaco graphs under standard Lean axioms.

## Main declarations

- `jaconianIdx`, `jaconianVertex`: the Jaconian index and vertex of `J_n(1)`.
- `jaconianVertex_add_outDegree_mem`: `i + d⁺(v_i) ∈ {n - 1, n}`.
- `jaconianVertex_degree_eq`, `jaconianVertex_is_smallest_maxDegree`: `v_i` is the smallest vertex
  attaining maximum degree `i` in `J_n(1)`.
- `jacoDigraph_arcCount_succ`, `two_mul_jacoDigraph_arcCount_le`: recursive arc count
  `ε(J_{n+1}(1)) = ε(J_n(1)) + (n - i)` and total population capacity bound.
- `two_mul_jaconianIdx_ge`: `n ≤ 2 * i` for `2 ≤ n`.
- `orientedGrogNumber_jacoDigraph`, `grogNumber_jacoGraph`,
  `orientedGrogNumber_jacoDigraph_succ`, `grogNumber_jacoGraph_succ`: exact and recursive grog
  number formulas for finite Jaco graphs.
- `grogNumber_jacoGraph_lt_succ`, `orientedGrogNumber_jacoDigraph_lt_succ`: strict monotonicity
  of grog numbers along `J_n(1)`.

## Source correspondence

- `main.tex` lines 71, 302–334 (`arXiv:1502.01824v2`):
  - Jaconian vertex (`main.tex:71, 308`): `jaconianIdx`, `jaconianVertex`,
    `jaconianVertex_add_outDegree_mem`, `jaconianVertex_degree_eq`,
    `jaconianVertex_is_smallest_maxDegree`.
  - Lemma 2.9 (`main.tex:304–319`): `two_mul_jaconianIdx_ge`.
  - Proposition 2.10 (`main.tex:320–328`): `jacoDigraph_arcCount_succ`,
    `orientedGrogNumber_jacoDigraph`, `grogNumber_jacoGraph`,
    `orientedGrogNumber_jacoDigraph_succ`, `grogNumber_jacoGraph_succ`.
  - Corollary 2.11 (`main.tex:329–334`): `grogNumber_jacoGraph_lt_succ`,
    `orientedGrogNumber_jacoDigraph_lt_succ`.
-/

namespace Papers.arxiv_1502_01824

public section

open Finset

/-! ## Jaconian Vertex of Finite Jaco Graphs -/

section JaconianVertex

/-- The 1-based index of the Jaconian vertex of `J_n(1)`, defined as the largest `i ∈ [1, n]`
satisfying `jacoUpper i ≤ n` (and `0` for `n ≤ 1`). -/
def jaconianIdx (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun i ↦ jacoUpper i ≤ n).sup id

/-- Definitional unfolding of `jaconianIdx`. -/
lemma jaconianIdx_def (n : ℕ) :
    jaconianIdx n = ((Finset.Icc 1 n).filter fun i ↦ jacoUpper i ≤ n).sup id := by rfl

/-- Sentinel value `jaconianIdx 0 = 0`. -/
@[simp] theorem jaconianIdx_zero : jaconianIdx 0 = 0 := by
  rw [jaconianIdx_def]; simp

/-- Boundary value `jaconianIdx 1 = 0`. -/
@[simp] theorem jaconianIdx_one : jaconianIdx 1 = 0 := by
  rw [jaconianIdx_def]
  have hf : (Finset.Icc 1 1).filter (fun i ↦ jacoUpper i ≤ 1) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨h1, h2⟩
    have : i = 1 := by omega
    subst this; simp
  rw [hf, Finset.sup_empty, Nat.bot_eq_zero]

/-- Every `jaconianIdx n` satisfies `jaconianIdx n ≤ n`. -/
theorem jaconianIdx_le (n : ℕ) : jaconianIdx n ≤ n := by
  rw [jaconianIdx_def]
  exact Finset.sup_le fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

/-- The upper neighbor bound at `jaconianIdx n` is at most `n`. -/
theorem jacoUpper_jaconianIdx_le (n : ℕ) : jacoUpper (jaconianIdx n) ≤ n := by
  rw [jaconianIdx_def]
  set S := (Finset.Icc 1 n).filter fun i ↦ jacoUpper i ≤ n
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sup_empty, Nat.bot_eq_zero, jacoUpper_zero]; exact Nat.zero_le n
  · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup S hS id
    rw [hsup]
    exact (Finset.mem_filter.mp ha).2

/-- For `2 ≤ n`, the Jaconian index satisfies `1 ≤ jaconianIdx n`. -/
theorem one_le_jaconianIdx {n : ℕ} (hn : 2 ≤ n) : 1 ≤ jaconianIdx n := by
  rw [jaconianIdx_def]
  refine Finset.le_sup (f := id) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simpa using hn⟩

/-- For `2 ≤ n`, the Jaconian index is strictly less than `n`. -/
theorem jaconianIdx_lt {n : ℕ} (hn : 2 ≤ n) : jaconianIdx n < n := by
  refine lt_of_le_of_ne (jaconianIdx_le n) fun heq ↦ ?_
  have h1 : jacoUpper n ≤ n := by simpa [heq] using jacoUpper_jaconianIdx_le n
  have h2 : n < jacoUpper n := lt_jacoUpper (by omega)
  omega

/-- For `1 ≤ n`, the upper neighbor bound at `jaconianIdx n + 1` strictly exceeds `n`. -/
theorem lt_jacoUpper_jaconianIdx_succ {n : ℕ} (hn : 1 ≤ n) :
    n < jacoUpper (jaconianIdx n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · by_contra hle; push Not at hle
    have hmem : jaconianIdx n + 1 ∈ (Finset.Icc 1 n).filter fun i ↦ jacoUpper i ≤ n :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, jaconianIdx_lt hn2⟩, hle⟩
    have hsup : jaconianIdx n + 1 ≤ jaconianIdx n := by
      rw [jaconianIdx_def]; exact Finset.le_sup (f := id) hmem
    omega

/-- For `2 ≤ n`, `jacoUpper (jaconianIdx n)` equals either `n - 1` or `n`. -/
theorem jacoUpper_jaconianIdx_mem {n : ℕ} (hn : 2 ≤ n) :
    jacoUpper (jaconianIdx n) = n - 1 ∨ jacoUpper (jaconianIdx n) = n := by
  have hle := jacoUpper_jaconianIdx_le n
  have hlt := lt_jacoUpper_jaconianIdx_succ (by omega : 1 ≤ n)
  rcases jacoUpper_succ_eq (jaconianIdx n) with h | h <;> omega

/-- A vertex `k : Fin n` sends an arc to the new vertex `v_{n+1}` in `J_{n+1}(1)` if and only
if `jaconianIdx n ≤ k.val`. -/
theorem le_jacoUpper_succ_iff_jaconianIdx_le {n : ℕ} (k : Fin n) :
    n + 1 ≤ jacoUpper (k.val + 1) ↔ jaconianIdx n ≤ k.val := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt k.pos
  have hle := jacoUpper_jaconianIdx_le n
  have hlt := lt_jacoUpper_jaconianIdx_succ hn
  constructor
  · intro hk
    have hlt_u : jacoUpper (jaconianIdx n) < jacoUpper (k.val + 1) := by omega
    have hlt_i : jaconianIdx n < k.val + 1 := jacoUpper_strictMono.lt_iff_lt.mp hlt_u
    omega
  · intro hk
    have hle_u : jacoUpper (jaconianIdx n + 1) ≤ jacoUpper (k.val + 1) :=
      jacoUpper_mono (Nat.succ_le_succ hk)
    omega

/-- Concrete value `jaconianIdx 2 = 1`. -/
@[simp] theorem jaconianIdx_two : jaconianIdx 2 = 1 := by
  have h1 := one_le_jaconianIdx (by decide : 2 ≤ 2)
  have h2 := jaconianIdx_lt (by decide : 2 ≤ 2)
  omega

/-- Concrete value `jaconianIdx 3 = 2`. -/
@[simp] theorem jaconianIdx_three : jaconianIdx 3 = 2 := by
  have hlt := lt_jacoUpper_jaconianIdx_succ (by decide : 1 ≤ 3)
  have hj := jaconianIdx_lt (by decide : 2 ≤ 3)
  have h1 := one_le_jaconianIdx (by decide : 2 ≤ 3)
  rcases (by omega : jaconianIdx 3 = 1 ∨ jaconianIdx 3 = 2) with h | h
  · rw [h] at hlt; simp at hlt
  · exact h

/-- The Jaconian vertex of `jacoDigraph n` (`2 ≤ n`), corresponding to `v_{jaconianIdx n}`. -/
def jaconianVertex (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨jaconianIdx n - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (jaconianIdx_lt hn)⟩

/-- Definitional unfolding of `jaconianVertex`. -/
lemma jaconianVertex_def (n : ℕ) (hn : 2 ≤ n) :
    jaconianVertex n hn =
      ⟨jaconianIdx n - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (jaconianIdx_lt hn)⟩ := by rfl

/-- Zero-based index of `jaconianVertex n hn`. -/
@[simp] theorem jaconianVertex_val {n : ℕ} (hn : 2 ≤ n) :
    (jaconianVertex n hn).val = jaconianIdx n - 1 := by rfl

/-- One-based index of `jaconianVertex n hn` recovers `jaconianIdx n`. -/
theorem jaconianVertex_val_add_one {n : ℕ} (hn : 2 ≤ n) :
    (jaconianVertex n hn).val + 1 = jaconianIdx n := by
  have h1 := one_le_jaconianIdx hn
  rw [jaconianVertex_val]; omega

/-- At the Jaconian vertex `v_i` of `J_n(1)` (`2 ≤ n`), `i + d⁺(v_i)` is either `n - 1` or
`n`. -/
theorem jaconianVertex_add_outDegree_mem {n : ℕ} (hn : 2 ≤ n) :
    jaconianIdx n + (jacoDigraph n).outDegree (jaconianVertex n hn) = n - 1 ∨
      jaconianIdx n + (jacoDigraph n).outDegree (jaconianVertex n hn) = n := by
  have hadd := jacoDigraph_add_outDegree_eq n (jaconianVertex n hn)
  rw [jaconianVertex_val_add_one hn, min_eq_right (jacoUpper_jaconianIdx_le n)] at hadd
  rw [hadd]
  exact jacoUpper_jaconianIdx_mem hn

/-- Every vertex `u : Fin n` with 1-based index at most `jaconianIdx n` has total directed degree
equal to `u.val + 1`. -/
theorem jacoDigraph_outDegree_add_inDegree_eq_of_le {n : ℕ} (u : Fin n)
    (hu : u.val + 1 ≤ jaconianIdx n) :
    (jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u = u.val + 1 := by
  have hadd := jacoDigraph_add_outDegree_eq n u
  have hu_le : jacoUpper (u.val + 1) ≤ n :=
    (jacoUpper_mono hu).trans (jacoUpper_jaconianIdx_le n)
  rw [min_eq_right hu_le, jacoUpper_eq_sub (by omega)] at hadd
  rw [jacoDigraph_inDegree_eq]
  have hle_deg := jacoInDeg_le_pred (u.val + 1)
  omega

private theorem antitone_sub_add_jacoInDeg (n : ℕ) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ n → (n - b) + jacoInDeg b ≤ (n - a) + jacoInDeg a := by
  intro a b hab hbn
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha; exact le_rfl
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hab) with ham | rfl
    · have hm : m ≤ n := Nat.le_of_lt hbn
      have hstep : (n - (m + 1)) + jacoInDeg (m + 1) ≤ (n - m) + jacoInDeg m := by
        have hsub := jacoInDeg_succ_sub m
        omega
      exact hstep.trans (ih (Nat.lt_succ_iff.mp ham) hm)
    · exact le_rfl

/-- Every vertex `u : Fin n` of `jacoDigraph n` (`2 ≤ n`) has total directed degree at most
`jaconianIdx n`. -/
theorem jacoDigraph_outDegree_add_inDegree_le_jaconianIdx {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    (jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u ≤ jaconianIdx n := by
  by_cases hu : u.val + 1 ≤ jaconianIdx n
  · rw [jacoDigraph_outDegree_add_inDegree_eq_of_le u hu]; exact hu
  · push Not at hu
    have hadd := jacoDigraph_add_outDegree_eq n u
    have hlt_u : n < jacoUpper (u.val + 1) :=
      (lt_jacoUpper_jaconianIdx_succ (by omega)).trans_le (jacoUpper_mono hu)
    rw [min_eq_left hlt_u.le] at hadd
    rw [jacoDigraph_inDegree_eq]
    have hdeg_eq : (jacoDigraph n).outDegree u + jacoInDeg (u.val + 1) =
        (n - (u.val + 1)) + jacoInDeg (u.val + 1) := by omega
    rw [hdeg_eq]
    have hi_lt : jaconianIdx n < n := jaconianIdx_lt hn
    have hi_one : 1 ≤ jaconianIdx n := one_le_jaconianIdx hn
    have hi_sub := jacoUpper_eq_sub hi_one
    have hi_in := jacoInDeg_le_pred (jaconianIdx n)
    rcases jacoUpper_jaconianIdx_mem hn with hcase | hcase
    · have hupper_succ : jacoUpper (jaconianIdx n + 1) = jacoUpper (jaconianIdx n) + 2 := by
        have hlt := lt_jacoUpper_jaconianIdx_succ (by omega : 1 ≤ n)
        rcases jacoUpper_succ_eq (jaconianIdx n) with h | h <;> omega
      have hsucc_sub := jacoUpper_eq_sub (by omega : 1 ≤ jaconianIdx n + 1)
      have hin_eq : jacoInDeg (jaconianIdx n + 1) = jacoInDeg (jaconianIdx n) := by omega
      have hanti := antitone_sub_add_jacoInDeg n (a := jaconianIdx n + 1)
        (b := u.val + 1) hu u.isLt
      have hi_eq : (n - (jaconianIdx n + 1)) + jacoInDeg (jaconianIdx n + 1) =
          jaconianIdx n := by omega
      omega
    · have hanti := antitone_sub_add_jacoInDeg n (a := jaconianIdx n)
        (b := u.val + 1) (by omega) u.isLt
      have hi_eq : (n - jaconianIdx n) + jacoInDeg (jaconianIdx n) = jaconianIdx n := by omega
      omega

private theorem jacoDigraph_degree_eq_outDegree_add_inDegree (n : ℕ) (u : Fin n)
    [Fintype ((jacoDigraph n).toSimpleGraphInclusive.neighborSet u)] :
    (jacoDigraph n).toSimpleGraphInclusive.degree u =
      (jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u := by
  classical
  rw [← SimpleGraph.ncard_neighborSet]
  have h1 := (jacoDigraph_isOrientationOf n).outDegree_add_inDegree u
  rw [← SimpleGraph.ncard_neighborSet] at h1
  exact h1.symm

/-- The Jaconian vertex of `J_n(1)` (`2 ≤ n`) has undirected degree equal to `jaconianIdx n`. -/
theorem jaconianVertex_degree_eq {n : ℕ} (hn : 2 ≤ n)
    [Fintype ((jacoDigraph n).toSimpleGraphInclusive.neighborSet (jaconianVertex n hn))] :
    (jacoDigraph n).toSimpleGraphInclusive.degree (jaconianVertex n hn) = jaconianIdx n := by
  rw [jacoDigraph_degree_eq_outDegree_add_inDegree]
  have hle : (jaconianVertex n hn).val + 1 ≤ jaconianIdx n :=
    (jaconianVertex_val_add_one hn).le
  rw [jacoDigraph_outDegree_add_inDegree_eq_of_le (jaconianVertex n hn) hle,
    jaconianVertex_val_add_one hn]

/-- The Jaconian vertex is the smallest vertex of maximum degree in `J_n(1)` (`2 ≤ n`): every
vertex has degree at most `jaconianIdx n`, and every strictly earlier vertex has strictly smaller
degree. -/
theorem jaconianVertex_is_smallest_maxDegree {n : ℕ} (hn : 2 ≤ n) (u : Fin n)
    [Fintype ((jacoDigraph n).toSimpleGraphInclusive.neighborSet u)] :
    (jacoDigraph n).toSimpleGraphInclusive.degree u ≤ jaconianIdx n ∧
      (u < jaconianVertex n hn →
        (jacoDigraph n).toSimpleGraphInclusive.degree u < jaconianIdx n) := by
  rw [jacoDigraph_degree_eq_outDegree_add_inDegree]
  refine ⟨jacoDigraph_outDegree_add_inDegree_le_jaconianIdx hn u, fun hu ↦ ?_⟩
  have hlt : u.val < (jaconianVertex n hn).val := hu
  rw [jaconianVertex_val] at hlt
  have h1 := one_le_jaconianIdx hn
  have hval : u.val + 1 ≤ jaconianIdx n := by omega
  rw [jacoDigraph_outDegree_add_inDegree_eq_of_le u hval]
  omega

end JaconianVertex

/-! ## Recursive Arc Count and Capacity Bound -/

section JacoArcCount

/-- Embedding `Fin n → Fin (n + 1)` via `Fin.castSucc` preserves and reflects arcs of
`jacoDigraph`. -/
theorem jacoDigraph_succ_adj_castSucc {n : ℕ} (u v : Fin n) :
    (jacoDigraph (n + 1)).Adj u.castSucc v.castSucc ↔ (jacoDigraph n).Adj u v := by
  simp only [jacoDigraph_adj, Fin.val_castSucc]

/-- An arc enters the newly added vertex `v_{n+1}` from `u : Fin n` in `J_{n+1}(1)` if and only
if `jaconianIdx n ≤ u.val`. -/
theorem jacoDigraph_succ_adj_last {n : ℕ} (u : Fin n) :
    (jacoDigraph (n + 1)).Adj u.castSucc (Fin.last n) ↔ jaconianIdx n ≤ u.val := by
  rw [jacoDigraph_adj, Fin.val_castSucc, Fin.val_last]
  exact (and_iff_right u.isLt).trans (le_jacoUpper_succ_iff_jaconianIdx_le u)

/-- The last vertex `v_{n+1}` in `J_{n+1}(1)` has no outgoing arcs. -/
theorem not_jacoDigraph_succ_adj_of_last {n : ℕ} (v : Fin (n + 1)) :
    ¬ (jacoDigraph (n + 1)).Adj (Fin.last n) v := by
  rw [jacoDigraph_adj, Fin.val_last]
  rintro ⟨hlt, _⟩
  omega

/-- The indegree of the last vertex `v_{n+1}` in `J_{n+1}(1)` equals `n - jaconianIdx n`. -/
theorem jacoInDeg_succ_eq_sub_jaconianIdx (n : ℕ) :
    jacoInDeg (n + 1) = n - jaconianIdx n := by
  have hcard : n - jaconianIdx n = (n + 1) - (jaconianIdx n + 1) := by omega
  rw [jacoInDeg_def, hcard, ← Nat.card_Ico (jaconianIdx n + 1) (n + 1)]
  refine congrArg Finset.card ?_
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hju⟩
    have hj_iff := le_jacoUpper_succ_iff_jaconianIdx_le (n := n) ⟨j - 1, by omega⟩
    dsimp only at hj_iff
    rw [Nat.sub_add_cancel hj1] at hj_iff
    have hj_ge := hj_iff.mp hju
    omega
  · rintro ⟨hj1, hj2⟩
    refine ⟨⟨by omega, hj2⟩, ?_⟩
    have hj_iff := le_jacoUpper_succ_iff_jaconianIdx_le (n := n) ⟨j - 1, by omega⟩
    dsimp only at hj_iff
    rw [Nat.sub_add_cancel (by omega)] at hj_iff
    exact hj_iff.mpr (by omega)

/-- Recursive arc count formula for finite Jaco graphs:
`(jacoDigraph (n + 1)).arcCount = (jacoDigraph n).arcCount + (n - jaconianIdx n)`. -/
theorem jacoDigraph_arcCount_succ (n : ℕ) :
    (jacoDigraph (n + 1)).arcCount = (jacoDigraph n).arcCount + (n - jaconianIdx n) := by
  rw [← (jacoDigraph (n + 1)).sum_inDegree_eq_arcCount,
    ← (jacoDigraph n).sum_inDegree_eq_arcCount, Fin.sum_univ_castSucc]
  simp only [jacoDigraph_inDegree_eq, Fin.val_castSucc, Fin.val_last]
  rw [jacoInDeg_succ_eq_sub_jaconianIdx]

/-- Twice the arc count of `jacoDigraph n` never exceeds the total initial population
`n * (n + 1) / 2`. -/
theorem two_mul_jacoDigraph_arcCount_le (n : ℕ) :
    2 * (jacoDigraph n).arcCount ≤ n * (n + 1) / 2 := by
  have hsum : 2 * (jacoDigraph n).arcCount =
      ∑ u : Fin n, ((jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u) := by
    rw [Finset.sum_add_distrib, (jacoDigraph n).sum_outDegree_eq_arcCount,
      (jacoDigraph n).sum_inDegree_eq_arcCount]; omega
  have hle : ∑ u : Fin n, ((jacoDigraph n).outDegree u + (jacoDigraph n).inDegree u) ≤
      ∑ u : Fin n, initPop (finCongr (Fintype.card_fin n).symm) u := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    simpa [initPop_apply] using jacoDigraph_outDegree_add_inDegree_le n u
  have htot : ∑ v, initPop (finCongr (Fintype.card_fin n).symm) v = n * (n + 1) / 2 := by
    simpa [Fintype.card_fin] using sum_initPop_eq (finCongr (Fintype.card_fin n).symm)
  omega

end JacoArcCount

/-! ## Grog Numbers of Finite Jaco Graphs -/

section JacoGrogNumbers

/-- For `2 ≤ n`, the Jaconian index satisfies `n ≤ 2 * jaconianIdx n`. -/
theorem two_mul_jaconianIdx_ge {n : ℕ} (hn : 2 ≤ n) : n ≤ 2 * jaconianIdx n := by
  have hdeg : (jacoDigraph n).outDegree (jaconianVertex n hn) +
      (jacoDigraph n).inDegree (jaconianVertex n hn) = jaconianIdx n := by
    have heq := jacoDigraph_outDegree_add_inDegree_eq_of_le (jaconianVertex n hn)
      (jaconianVertex_val_add_one hn).le
    rwa [jaconianVertex_val_add_one hn] at heq
  rcases jaconianVertex_add_outDegree_mem hn with hcase | hcase
  · have hi_ge : 2 ≤ jaconianIdx n := by
      by_contra hlt
      have hi_eq : jaconianIdx n = 1 := by have := one_le_jaconianIdx hn; omega
      have hadd := jacoDigraph_add_outDegree_eq n (jaconianVertex n hn)
      rw [jaconianVertex_val_add_one hn, min_eq_right (jacoUpper_jaconianIdx_le n), hi_eq,
        jacoUpper_one] at hadd
      have hn3 : n = 3 := by omega
      subst hn3
      rw [jaconianIdx_three] at hi_eq
      omega
    have hv_lt : jaconianIdx n < n := jaconianIdx_lt hn
    have hadj : (jacoDigraph n).Adj ⟨jaconianIdx n - 2, by omega⟩ (jaconianVertex n hn) := by
      have hsucc := jacoDigraph_succ_adj (n := n) ⟨jaconianIdx n - 2, by omega⟩
        (by dsimp only; omega)
      have hv_eq : (⟨jaconianIdx n - 2 + 1, by omega⟩ : Fin n) = jaconianVertex n hn := by
        apply Fin.ext
        rw [jaconianVertex_val]
        dsimp only
        omega
      rwa [hv_eq] at hsucc
    have hin_pos : 0 < (jacoDigraph n).inDegree (jaconianVertex n hn) :=
      Digraph.inDegree_pos_iff.mpr ⟨_, hadj⟩
    omega
  · omega

/-- Exact formula for `orientedGrogNumber` on `jacoDigraph n` under any vertex indexing `ι`
matching the canonical vertex order (`∀ v, (ι v).val = v.val`). -/
theorem orientedGrogNumber_jacoDigraph_of_val_eq (n : ℕ)
    {ι : Fin n ≃ Fin (Fintype.card (Fin n))} (hι : ∀ v : Fin n, (ι v).val = v.val) :
    orientedGrogNumber (jacoDigraph n) ι =
      n * (n + 1) / 2 - 2 * (jacoDigraph n).arcCount := by
  rw [orientedGrogNumber_eq_sub_two_mul_sSup (jacoDigraph_isOrientationOf n).isLoopless ι]
  have hsum : ∑ v, initPop ι v = n * (n + 1) / 2 := by
    simpa [Fintype.card_fin] using sum_initPop_eq ι
  have hvalid : IsValidArcSet (jacoDigraph n) ι (jacoDigraph n) := by
    rw [isValidArcSet_iff]
    refine ⟨le_rfl, fun v ↦ ?_⟩
    rw [initPop_apply, hι v]
    exact jacoDigraph_outDegree_add_inDegree_le n v
  set S : Set ℕ := {k : ℕ | ∃ P, IsValidArcSet (jacoDigraph n) ι P ∧ P.arcCount = k}
  have hsSup : sSup S = (jacoDigraph n).arcCount := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨(jacoDigraph n).arcCount, jacoDigraph n, hvalid, rfl⟩ ?_
      rintro k ⟨P, hP, rfl⟩
      exact Digraph.arcCount_mono ((isValidArcSet_iff _ _ _).mp hP).1
    · refine le_csSup
        ⟨(jacoDigraph n).arcCount,
          fun k ⟨P, hP, hk⟩ ↦ hk ▸ Digraph.arcCount_mono ((isValidArcSet_iff _ _ _).mp hP).1⟩
        ⟨jacoDigraph n, hvalid, rfl⟩
  rw [hsum, hsSup]

/-- Exact formula for the oriented grog number of `jacoDigraph n` under the canonical vertex
indexing. -/
theorem orientedGrogNumber_jacoDigraph (n : ℕ) :
    orientedGrogNumber (jacoDigraph n) (finCongr (Fintype.card_fin n).symm) =
      n * (n + 1) / 2 - 2 * (jacoDigraph n).arcCount :=
  orientedGrogNumber_jacoDigraph_of_val_eq n fun _ ↦ rfl

/-- Exact formula for the undirected grog number of `(jacoDigraph n).toSimpleGraphInclusive`. -/
theorem grogNumber_jacoGraph (n : ℕ) :
    grogNumber (jacoDigraph n).toSimpleGraphInclusive =
      n * (n + 1) / 2 - 2 * (jacoDigraph n).arcCount := by
  set G := (jacoDigraph n).toSimpleGraphInclusive
  set m := n * (n + 1) / 2 - 2 * (jacoDigraph n).arcCount
  set T : Set ℕ := {g : ℕ | ∃ (D : Digraph (Fin n)) (ι : Fin n ≃ Fin (Fintype.card (Fin n))),
    D.IsOrientationOf G ∧ orientedGrogNumber D ι = g}
  have hm_mem : m ∈ T :=
    ⟨jacoDigraph n, finCongr (Fintype.card_fin n).symm, jacoDigraph_isOrientationOf n,
      orientedGrogNumber_jacoDigraph n⟩
  rw [grogNumber_def]
  refine le_antisymm (Nat.sInf_le hm_mem) (le_csInf ⟨m, hm_mem⟩ ?_)
  rintro g ⟨D, ι, hD, rfl⟩
  rw [orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph hD ι]
  have hsum : ∑ v, initPop ι v = n * (n + 1) / 2 := by
    simpa [Fintype.card_fin] using sum_initPop_eq ι
  set K : Set ℕ := {k : ℕ | ∃ H : SimpleGraph (Fin n), H ≤ G ∧
    (∀ v, (H.neighborSet v).ncard ≤ initPop ι v) ∧ H.edgeSet.ncard = k}
  have hsSup_le : sSup K ≤ (jacoDigraph n).arcCount := by
    refine csSup_le ⟨0, ⊥, bot_le, fun v ↦ by simp, by simp⟩ ?_
    rintro k ⟨H, hHG, _, rfl⟩
    classical
    have hsub : H.edgeSet ⊆ G.edgeSet := fun e he ↦
      Sym2.inductionOn e (fun _ _ huv ↦ hHG huv) he
    have hle_ncard : H.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hG_edge : G.edgeSet.ncard = (jacoDigraph n).arcCount := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact (jacoDigraph_isOrientationOf n).arcCount_eq_card_edgeFinset.symm
    exact hle_ncard.trans_eq hG_edge
  rw [hsum]
  omega

private theorem tri_succ (n : ℕ) :
    (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Recursive formula for the oriented grog number of `jacoDigraph (n + 1)` (`2 ≤ n`). -/
theorem orientedGrogNumber_jacoDigraph_succ {n : ℕ} (hn : 2 ≤ n) :
    orientedGrogNumber (jacoDigraph (n + 1)) (finCongr (Fintype.card_fin (n + 1)).symm) =
      orientedGrogNumber (jacoDigraph n) (finCongr (Fintype.card_fin n).symm) +
        (2 * jaconianIdx n - n) + 1 := by
  rw [orientedGrogNumber_jacoDigraph (n + 1),
    orientedGrogNumber_jacoDigraph n, jacoDigraph_arcCount_succ n, tri_succ n]
  have hcap := two_mul_jacoDigraph_arcCount_le n
  have hle := jaconianIdx_le n
  have hge := two_mul_jaconianIdx_ge hn
  omega

/-- Recursive formula for the undirected grog number of `(jacoDigraph (n + 1))` (`2 ≤ n`). -/
theorem grogNumber_jacoGraph_succ {n : ℕ} (hn : 2 ≤ n) :
    grogNumber (jacoDigraph (n + 1)).toSimpleGraphInclusive =
      grogNumber (jacoDigraph n).toSimpleGraphInclusive + (2 * jaconianIdx n - n) + 1 := by
  rw [grogNumber_jacoGraph (n + 1), grogNumber_jacoGraph n,
    jacoDigraph_arcCount_succ n, tri_succ n]
  have hcap := two_mul_jacoDigraph_arcCount_le n
  have hle := jaconianIdx_le n
  have hge := two_mul_jaconianIdx_ge hn
  omega

/-- Strict monotonicity of `grogNumber` along finite Jaco graphs (`2 ≤ n`). -/
theorem grogNumber_jacoGraph_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    grogNumber (jacoDigraph n).toSimpleGraphInclusive <
      grogNumber (jacoDigraph (n + 1)).toSimpleGraphInclusive := by
  rw [grogNumber_jacoGraph_succ hn]
  omega

/-- Strict monotonicity of `orientedGrogNumber` along finite Jaco digraphs (`2 ≤ n`). -/
theorem orientedGrogNumber_jacoDigraph_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    orientedGrogNumber (jacoDigraph n) (finCongr (Fintype.card_fin n).symm) <
      orientedGrogNumber (jacoDigraph (n + 1)) (finCongr (Fintype.card_fin (n + 1)).symm) := by
  rw [orientedGrogNumber_jacoDigraph_succ hn]
  omega

end JacoGrogNumbers

end

end Papers.arxiv_1502_01824
