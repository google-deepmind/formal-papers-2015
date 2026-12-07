module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Kok, Susanth C., Sunny Joseph
   Kalayathankal, "A Study on Linear Jaco Graphs", arXiv:1506.06538 (v1),
   https://arxiv.org/abs/1506.06538v1. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Data.PNat.Defs

import Mathlib.Order.Interval.Finset.Nat

/-!
# Root Linear Jaco Digraphs and the Jaco Sequence

This module formalizes Section 1 of Kok, Susanth, and Kalayathankal, *A Study on Linear Jaco
Graphs* (`arXiv:1506.06538v1`, `Linear_Function_Jaco__V2.tex`), constructing the infinite
`(m, c)`-root linear Jaco digraph `rootJacoDigraph m c : Digraph ℕ+`, its recursively defined
in-degree and out-degree sequences `jacoInDeg` and `rootJacoOutDeg`, the Jaco sequence `jacoSeq`
and its literal published counterpart `jacoSeqPaper`, and their structural identities in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_1506_06538.linearFun`: linear target `m * x + c` on `ℕ`.
- `Papers.arxiv_1506_06538.jacoInDeg`: recursive in-degree `d⁻(vₙ)` on `ℕ`.
- `Papers.arxiv_1506_06538.rootJacoDigraph`: infinite `(m, c)`-root Jaco digraph on `ℕ+`, with
  orientation, looplessness, acyclicity, interval neighborhood descriptions, and `Set.ncard`
  in/out-degree and total-degree theorems.
- `Papers.arxiv_1506_06538.rootJacoOutDeg`: out-degree sequence `m * n + c - jacoInDeg m c n`.
- `Papers.arxiv_1506_06538.jacoSeqPaper`, `Papers.arxiv_1506_06538.jacoSeq`: published and
  `+ c`-corrected Jaco sequences, positivity, strict sublinearity, step law, and monotonicity.
- `Papers.arxiv_1506_06538.rootJacoOutDeg_eq_jacoSeq`,
  `Papers.arxiv_1506_06538.jacoInDeg_eq_sub_jacoSeq`,
  `Papers.arxiv_1506_06538.jacoSeq_shift_sub_eq_iff`,
  `Papers.arxiv_1506_06538.erratum_def12_lemma11d_counterexample`,
  `Papers.arxiv_1506_06538.erratum_cor12_counterexample`,
  `Papers.arxiv_1506_06538.erratum_prop13_counterexample`.

## Source correspondence

- `Linear_Function_Jaco__V2.tex` (`arXiv:1506.06538v1`), Section 1:
  - **Definition 1.1 & Properties (a)–(d)**: `linearFun`, `jacoInDeg`, `rootJacoDigraph`,
    `rootJacoDigraph_adj_iff_inDegree_ncard`, `rootJacoDigraph_inNeighborSet`,
    `rootJacoDigraph_outNeighborSet`, `rootJaco_totalDegree_eq`.
  - **Definition 1.2**: `jacoSeqPaper` (literal published formula) and `jacoSeq` (`+ c`-corrected
    series matching Lemma 1.1(d)).
  - **Lemma 1.1(a)**: `rootJacoOutDeg_add_jacoInDeg`, `rootJaco_totalDegree_eq`.
  - **Lemma 1.1(b)**: `jacoInDeg_succ_eq_or_eq_add_one` (for `1 ≤ m`), `jacoInDeg_succ_le_add_one`
    (all `m : ℕ`), and `jacoInDeg_m_zero_not_monotone` (showing `1 ≤ m` is necessary).
  - **Lemma 1.1(c)**: `rootJacoDigraph_adj_of_between` (generalized to all `m, c : ℕ`).
  - **Lemma 1.1(d)**: `rootJacoOutDeg_eq_jacoSeq`, `rootJacoDigraph_outDegree_eq_jacoSeq`,
    `jacoInDeg_eq_sub_jacoSeq`, and `erratum_def12_lemma11d_counterexample`.
  - **Corollary 1.2**: `jacoInDeg_succ_eq_sub_jacoSeq`,
    `jacoInDeg_succ_eq_sub_jacoSeq_or_add_one`, `jacoSeq_step`, `jacoSeq_mono`, and
    `erratum_cor12_counterexample`.
  - **Proposition 1.3**: `erratum_prop13_counterexample`, `jacoSeq_shift_sub_eq_iff`,
    `jacoSeq_shift_sub_eq`, and `jacoSeq_shift_sub_eq_of_lt`.

## Formalization Notes

See `Papers/arxiv-1506.06538/README.md` (`## Formalization Notes`) for full discussion.
1. Definition 1.2 omits `+ c` in `m * k + c + c_{f(x), k} ≥ n` and leaves the lower bound `1 ≤ k`
   implicit (needed when `c ≥ n ≥ 2`). With the literal formula `jacoSeqPaper`, Lemma 1.1(d) and
   Corollary 1.2 fail for `c ≥ 1` (witnessed at `m = 1, c = 1, n = 3` and `n = 2 + 1`); they hold
   for `jacoSeq` with `+ c` and `1 ≤ k < n`.
2. Proposition 1.3 states `c_{f(x), m * k + c_{f(x), k} - g(x)} = k` under `0 ≤ g(x) < f(x)`
   (omitting `+ c` and assuming a linear function bound `g(x) < f(x)` rather than the sharp
   step bound `g < m + (jacoSeq m c k - jacoSeq m c (k - 1))` for `2 ≤ k`, or `g ≤ m + c` for
   `k = 1`). Even for `c = 0`, `f(x) = 2x`, `g(x) = x` violates the literal statement at `k = 3`.
-/

@[expose] public section

namespace Papers.arxiv_1506_06538

open Finset

section LinearAndInDegree

/-- The linear degree-target function `x ↦ m * x + c` on `ℕ`. -/
def linearFun (m c x : ℕ) : ℕ := m * x + c

/-- Definitional unfolding of `linearFun`. -/
lemma linearFun_def (m c x : ℕ) : linearFun m c x = m * x + c := rfl

/-- Evaluation of `linearFun m c` at `x`. -/
@[simp, grind =] theorem linearFun_apply (m c x : ℕ) : linearFun m c x = m * x + c := rfl

/-- Prefix table `[d⁻(v₀), …, d⁻(vₙ)]` computing `jacoInDeg m c` by structural recursion. -/
def jacoInDegPrefix (m c : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
      let prev := jacoInDegPrefix m c n
      prev ++ [(List.range' 1 n).countP fun r ↦ decide (n + 1 ≤ m * r + c + r - prev.getD r 0)]

private theorem jacoInDegPrefix_length (m c n : ℕ) :
    (jacoInDegPrefix m c n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [jacoInDegPrefix, ih]

private theorem jacoInDegPrefix_getD_succ (m c n k : ℕ) (hk : k ≤ n) :
    (jacoInDegPrefix m c (n + 1)).getD k 0 = (jacoInDegPrefix m c n).getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, jacoInDegPrefix]
  rw [List.getElem?_append_left (by rw [jacoInDegPrefix_length]; omega)]

private theorem jacoInDegPrefix_getD_of_le (m c : ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (jacoInDegPrefix m c n).getD k 0 = (jacoInDegPrefix m c k).getD k 0 := by
  induction hkn with
  | refl => rfl
  | @step n hkn ih => exact (jacoInDegPrefix_getD_succ m c n k hkn).trans ih

/-- The recursive in-degree `d⁻(vₙ)` of vertex `vₙ` in the `(m, c)`-root linear Jaco digraph,
satisfying `jacoInDeg m c 0 = 0` and
`jacoInDeg m c (n + 1) = #{r ∈ Finset.Ico 1 (n + 1) | n + 1 ≤ m * r + c + r - jacoInDeg m c r}`.
-/
def jacoInDeg (m c n : ℕ) : ℕ := (jacoInDegPrefix m c n).getD n 0

/-- Definitional unfolding of `jacoInDeg`. -/
lemma jacoInDeg_def (m c n : ℕ) : jacoInDeg m c n = (jacoInDegPrefix m c n).getD n 0 := rfl

/-- At index `0`, the recursive in-degree `jacoInDeg m c 0` vanishes. -/
@[simp] theorem jacoInDeg_zero (m c : ℕ) : jacoInDeg m c 0 = 0 := rfl

private theorem mem_range'_one_iff (a len k : ℕ) :
    k ∈ List.range' a len ↔ a ≤ k ∧ k < a + len := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨k - a, by omega, by omega⟩

private theorem countP_range'_eq_card_filter_Ico (a n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (List.range' a n).countP (fun r ↦ decide (p r)) = #{r ∈ Finset.Ico a (a + n) | p r} := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range')]
  congr 1
  ext r
  simp only [List.mem_toFinset, List.mem_filter, mem_range'_one_iff, decide_eq_true_eq,
    Finset.mem_filter, Finset.mem_Ico]

/-- Characterization of `jacoInDeg m c (n + 1)` as the cardinality of the filtered interval
`{r ∈ Finset.Ico 1 (n + 1) | n + 1 ≤ m * r + c + r - jacoInDeg m c r}`. -/
theorem jacoInDeg_succ_eq_card_filter (m c n : ℕ) :
    jacoInDeg m c (n + 1) =
      #{r ∈ Finset.Ico 1 (n + 1) | n + 1 ≤ m * r + c + r - jacoInDeg m c r} := by
  rw [jacoInDeg, jacoInDegPrefix]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [jacoInDegPrefix_length])]
  simp only [jacoInDegPrefix_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hcongr :
      (List.range' 1 n).countP
          (fun r ↦ decide (n + 1 ≤ m * r + c + r - (jacoInDegPrefix m c n).getD r 0)) =
        (List.range' 1 n).countP
          (fun r ↦ decide (n + 1 ≤ m * r + c + r - jacoInDeg m c r)) := by
    refine List.countP_congr fun r hr ↦ ?_
    have hrn : r ≤ n := by
      have := (mem_range'_one_iff 1 n r).mp hr
      omega
    rw [jacoInDegPrefix_getD_of_le m c hrn, jacoInDeg]
  rw [hcongr, countP_range'_eq_card_filter_Ico, Nat.add_comm 1 n]

/-- The first vertex (`n = 1`) has in-degree `0` in every root linear Jaco digraph. -/
@[simp] theorem jacoInDeg_one (m c : ℕ) : jacoInDeg m c 1 = 0 := rfl

/-- Every vertex index `n` satisfies `jacoInDeg m c n ≤ n - 1`. -/
theorem jacoInDeg_le_sub_one (m c n : ℕ) : jacoInDeg m c n ≤ n - 1 := by
  cases n with
  | zero => simp
  | succ k =>
      rw [jacoInDeg_succ_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- For every positive vertex index `1 ≤ n`, `jacoInDeg m c n < n`. -/
theorem jacoInDeg_lt_self {m c n : ℕ} (hn : 1 ≤ n) : jacoInDeg m c n < n := by
  have h := jacoInDeg_le_sub_one m c n
  omega

/-- Every index `n` satisfies `jacoInDeg m c n ≤ n`. -/
theorem jacoInDeg_le_self (m c n : ℕ) : jacoInDeg m c n ≤ n := by
  have h := jacoInDeg_le_sub_one m c n
  omega

/-- The recursive in-degree never exceeds the linear target `m * n + c`, for all `m, c, n : ℕ`.
-/
theorem jacoInDeg_le_linearFun (m c n : ℕ) : jacoInDeg m c n ≤ m * n + c := by
  rcases eq_or_ne m 0 with rfl | hm
  · cases n with
    | zero => simp
    | succ k =>
        rw [jacoInDeg_succ_eq_card_filter, zero_mul, zero_add]
        have hsub :
            {r ∈ Finset.Ico 1 (k + 1) | k + 1 ≤ 0 * r + c + r - jacoInDeg 0 c r} ⊆
              Finset.Ico (k + 1 - c) (k + 1) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_Ico] at hr
          exact Finset.mem_Ico.mpr ⟨by omega, hr.1.2⟩
        have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
        omega
  · have hpos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hle : jacoInDeg m c n ≤ n := jacoInDeg_le_self m c n
    have hmul : n ≤ m * n := Nat.le_mul_of_pos_left n hpos
    omega

/-- Stepping from `n` to `n + 1` increases `jacoInDeg m c` by at most `1`, for all `m, c, n : ℕ`.
-/
theorem jacoInDeg_succ_le_add_one (m c n : ℕ) : jacoInDeg m c (n + 1) ≤ jacoInDeg m c n + 1 := by
  cases n with
  | zero => simp
  | succ k =>
      rw [jacoInDeg_succ_eq_card_filter, jacoInDeg_succ_eq_card_filter]
      have hsub :
          {r ∈ Finset.Ico 1 (k + 2) | k + 2 ≤ m * r + c + r - jacoInDeg m c r} ⊆
            insert (k + 1)
              {r ∈ Finset.Ico 1 (k + 1) | k + 1 ≤ m * r + c + r - jacoInDeg m c r} := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert] at hr ⊢
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr.1.2) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hr.1.1, hlt⟩, by omega⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The reach bound `r ↦ m * r + c + r - jacoInDeg m c r` is monotone for all `m, c : ℕ`. -/
theorem jacoReachBound_mono (m c : ℕ) :
    Monotone fun r ↦ m * r + c + r - jacoInDeg m c r := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  have h1 : jacoInDeg m c r ≤ m * r + c := jacoInDeg_le_linearFun m c r
  have h2 : jacoInDeg m c (r + 1) ≤ jacoInDeg m c r + 1 := jacoInDeg_succ_le_add_one m c r
  rw [Nat.mul_succ]
  omega

/-- When `1 ≤ m`, `jacoInDeg m c` is nondecreasing (`jacoInDeg m c n ≤ jacoInDeg m c (n + 1)`).
-/
theorem jacoInDeg_le_succ {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    jacoInDeg m c n ≤ jacoInDeg m c (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
      rw [jacoInDeg_succ_eq_card_filter, jacoInDeg_succ_eq_card_filter]
      refine Finset.card_le_card_of_injOn (· + 1) ?_ Nat.succ_injective.injOn
      intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
      have h1 : jacoInDeg m c r ≤ m * r + c := jacoInDeg_le_linearFun m c r
      have h2 : jacoInDeg m c (r + 1) ≤ jacoInDeg m c r + 1 := jacoInDeg_succ_le_add_one m c r
      rw [Nat.mul_succ]
      exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- When `1 ≤ m`, `jacoInDeg m c (n + 1)` equals either `jacoInDeg m c n` or
`jacoInDeg m c n + 1`. -/
theorem jacoInDeg_succ_eq_or_eq_add_one {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    jacoInDeg m c (n + 1) = jacoInDeg m c n ∨
      jacoInDeg m c (n + 1) = jacoInDeg m c n + 1 := by
  have hlo := jacoInDeg_le_succ hm c n
  have hhi := jacoInDeg_succ_le_add_one m c n
  omega

/-- The nondecreasing property fails at `m = 0`: for `m = 0, c = 2, n = 3`, `jacoInDeg 0 2 3 = 2`
while `jacoInDeg 0 2 4 = 0`. -/
theorem jacoInDeg_m_zero_not_monotone :
    jacoInDeg 0 2 3 = 2 ∧ jacoInDeg 0 2 4 = 0 ∧ ¬ jacoInDeg 0 2 3 ≤ jacoInDeg 0 2 4 := by
  decide

end LinearAndInDegree

section RootJacoDigraph

/-- The `(m, c)`-root infinite linear Jaco digraph on `ℕ+`, having a directed arc `(u, v)`
whenever `u < v` and `v ≤ m * u + c + u - jacoInDeg m c u`. -/
def rootJacoDigraph (m c : ℕ) : Digraph ℕ+ where
  Adj u v :=
    (u : ℕ) < (v : ℕ) ∧ (v : ℕ) ≤ m * (u : ℕ) + c + (u : ℕ) - jacoInDeg m c (u : ℕ)

/-- Definitional unfolding of `rootJacoDigraph`. -/
lemma rootJacoDigraph_def (m c : ℕ) :
    rootJacoDigraph m c =
      ⟨fun u v ↦
        (u : ℕ) < (v : ℕ) ∧
          (v : ℕ) ≤ m * (u : ℕ) + c + (u : ℕ) - jacoInDeg m c (u : ℕ)⟩ := rfl

/-- Adjacency characterization for `rootJacoDigraph`. -/
@[simp, grind =] theorem rootJacoDigraph_adj (m c : ℕ) (u v : ℕ+) :
    (rootJacoDigraph m c).Adj u v ↔
      (u : ℕ) < (v : ℕ) ∧ (v : ℕ) ≤ m * (u : ℕ) + c + (u : ℕ) - jacoInDeg m c (u : ℕ) := .rfl

/-- Every root linear Jaco digraph is oriented (asymmetric). -/
theorem rootJacoDigraph_isOriented (m c : ℕ) : (rootJacoDigraph m c).IsOriented := by
  intro u v huv hvu
  rw [rootJacoDigraph_adj] at huv hvu
  exact Nat.lt_asymm huv.1 hvu.1

/-- Every root linear Jaco digraph is loopless. -/
theorem rootJacoDigraph_isLoopless (m c : ℕ) : (rootJacoDigraph m c).IsLoopless :=
  (rootJacoDigraph_isOriented m c).isLoopless

/-- Every root linear Jaco digraph is acyclic, as every arc strictly increases the underlying `ℕ+`
order. -/
theorem rootJacoDigraph_isAcyclic (m c : ℕ) : (rootJacoDigraph m c).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun u v h ↦ (PNat.coe_lt_coe u v).mp h.1⟩

/-- If `(i, k)` is an arc of `rootJacoDigraph m c` and `i < j < k`, then `(j, k)` is also an arc.
This holds for all `m, c : ℕ`, including `m = 0`. -/
theorem rootJacoDigraph_adj_of_between (m c : ℕ) {i j k : ℕ+}
    (hik : (rootJacoDigraph m c).Adj i k) (hij : i < j) (hjk : j < k) :
    (rootJacoDigraph m c).Adj j k := by
  rw [rootJacoDigraph_adj] at hik ⊢
  exact ⟨(PNat.coe_lt_coe j k).mpr hjk,
    hik.2.trans (jacoReachBound_mono m c ((PNat.coe_lt_coe i j).mpr hij).le)⟩

private theorem filter_ico_reachBound_eq (m c n : ℕ) :
    {r ∈ Finset.Ico 1 n | n ≤ m * r + c + r - jacoInDeg m c r} =
      Finset.Ico (n - jacoInDeg m c n) n := by
  cases n with
  | zero => simp
  | succ k =>
      set S := {r ∈ Finset.Ico 1 (k + 1) | k + 1 ≤ m * r + c + r - jacoInDeg m c r}
      have hcard : #S = jacoInDeg m c (k + 1) := (jacoInDeg_succ_eq_card_filter m c k).symm
      by_cases hS : S.Nonempty
      · set ℓ := S.min' hS
        have hℓ_mem : ℓ ∈ S := S.min'_mem hS
        have hℓ_ico : ℓ ∈ Finset.Ico 1 (k + 1) := (Finset.mem_filter.mp hℓ_mem).1
        have hℓ_bound : k + 1 ≤ m * ℓ + c + ℓ - jacoInDeg m c ℓ :=
          (Finset.mem_filter.mp hℓ_mem).2
        have hS_eq : S = Finset.Ico ℓ (k + 1) := by
          ext r
          simp only [S, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨fun ⟨hr_ico, hr_b⟩ ↦ ⟨?_, hr_ico.2⟩, fun ⟨hℓr, hrk⟩ ↦ ?_⟩
          · exact S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hr_ico, hr_b⟩)
          · exact ⟨⟨(Finset.mem_Ico.mp hℓ_ico).1.trans hℓr, hrk⟩,
              hℓ_bound.trans (jacoReachBound_mono m c hℓr)⟩
        have hℓ_lt : ℓ < k + 1 := (Finset.mem_Ico.mp hℓ_ico).2
        have hdeg : jacoInDeg m c (k + 1) = k + 1 - ℓ := by
          rw [← hcard, hS_eq, Nat.card_Ico]
        have hsub : k + 1 - jacoInDeg m c (k + 1) = ℓ := by omega
        rw [hS_eq, hsub]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hzero : jacoInDeg m c (k + 1) = 0 := by rw [← hcard, hS, Finset.card_empty]
        rw [hS, hzero, Nat.sub_zero, Finset.Ico_self]

/-- The in-neighborhood of a vertex `v : ℕ+` in `rootJacoDigraph m c` is the interval
`v - jacoInDeg m c v ≤ u < v`. -/
theorem rootJacoDigraph_inNeighborSet (m c : ℕ) (v : ℕ+) :
    (rootJacoDigraph m c).inNeighborSet v =
      {u : ℕ+ | (v : ℕ) - jacoInDeg m c (v : ℕ) ≤ (u : ℕ) ∧ (u : ℕ) < (v : ℕ)} := by
  ext u
  rw [Digraph.mem_inNeighborSet_iff, rootJacoDigraph_adj]
  have heq := filter_ico_reachBound_eq m c (v : ℕ)
  have hu := Finset.ext_iff.mp heq (u : ℕ)
  simp only [Finset.mem_filter, Finset.mem_Ico] at hu
  have hu_pos : 1 ≤ (u : ℕ) := u.pos
  constructor
  · rintro ⟨huv, hbound⟩
    exact hu.mp ⟨⟨hu_pos, huv⟩, hbound⟩
  · rintro hmem
    have h := hu.mpr hmem
    exact ⟨h.1.2, h.2⟩

/-- The out-neighborhood of a vertex `u : ℕ+` in `rootJacoDigraph m c` consists of vertices `v`
with `u < v ≤ m * u + c + u - jacoInDeg m c u`. -/
theorem rootJacoDigraph_outNeighborSet (m c : ℕ) (u : ℕ+) :
    (rootJacoDigraph m c).outNeighborSet u =
      {v : ℕ+ |
        (u : ℕ) < (v : ℕ) ∧ (v : ℕ) ≤ m * (u : ℕ) + c + (u : ℕ) - jacoInDeg m c (u : ℕ)} :=
  rfl

private theorem coe_image_inNeighborSet (m c : ℕ) (v : ℕ+) :
    ((↑) : ℕ+ → ℕ) '' (rootJacoDigraph m c).inNeighborSet v =
      ↑(Finset.Ico ((v : ℕ) - jacoInDeg m c (v : ℕ)) (v : ℕ)) := by
  rw [rootJacoDigraph_inNeighborSet]
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨hlo, hhi⟩
  · have hlt := jacoInDeg_lt_self (v.pos) (m := m) (c := c)
    have hr_pos : 0 < r := by omega
    exact ⟨⟨r, hr_pos⟩, ⟨hlo, hhi⟩, rfl⟩

private theorem coe_image_outNeighborSet (m c : ℕ) (u : ℕ+) :
    ((↑) : ℕ+ → ℕ) '' (rootJacoDigraph m c).outNeighborSet u =
      ↑(Finset.Ioc (u : ℕ) (m * (u : ℕ) + c + (u : ℕ) - jacoInDeg m c (u : ℕ))) := by
  rw [rootJacoDigraph_outNeighborSet]
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc]
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro ⟨v, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨hlo, hhi⟩
  · have hr_pos : 0 < r := lt_trans u.pos hlo
    exact ⟨⟨r, hr_pos⟩, ⟨hlo, hhi⟩, rfl⟩

/-- Every vertex `v : ℕ+` in `rootJacoDigraph m c` has a finite in-neighborhood. -/
theorem rootJacoDigraph_inNeighborSet_finite (m c : ℕ) (v : ℕ+) :
    ((rootJacoDigraph m c).inNeighborSet v).Finite := by
  refine Set.Finite.of_finite_image ?_ PNat.coe_injective.injOn
  rw [coe_image_inNeighborSet]
  exact Finset.finite_toSet _

/-- Every vertex `u : ℕ+` in `rootJacoDigraph m c` has a finite out-neighborhood. -/
theorem rootJacoDigraph_outNeighborSet_finite (m c : ℕ) (u : ℕ+) :
    ((rootJacoDigraph m c).outNeighborSet u).Finite := by
  refine Set.Finite.of_finite_image ?_ PNat.coe_injective.injOn
  rw [coe_image_outNeighborSet]
  exact Finset.finite_toSet _

/-- The `Set.ncard` in-degree of vertex `v` in `rootJacoDigraph m c` equals `jacoInDeg m c v`.
-/
theorem rootJacoDigraph_inDegree_ncard (m c : ℕ) (v : ℕ+) :
    ((rootJacoDigraph m c).inNeighborSet v).ncard = jacoInDeg m c (v : ℕ) := by
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, coe_image_inNeighborSet,
    Set.ncard_coe_finset, Nat.card_Ico]
  have hle := jacoInDeg_le_self m c (v : ℕ)
  omega

/-- The `Set.ncard` out-degree of vertex `u` in `rootJacoDigraph m c` equals
`m * u + c - jacoInDeg m c u`. -/
theorem rootJacoDigraph_outDegree_ncard (m c : ℕ) (u : ℕ+) :
    ((rootJacoDigraph m c).outNeighborSet u).ncard = m * (u : ℕ) + c - jacoInDeg m c (u : ℕ) := by
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, coe_image_outNeighborSet,
    Set.ncard_coe_finset, Nat.card_Ioc]
  have hle := jacoInDeg_le_linearFun m c (u : ℕ)
  omega

/-- The out-degree `d⁺(vₙ)` of vertex `vₙ` in the `(m, c)`-root linear Jaco digraph. -/
def rootJacoOutDeg (m c n : ℕ) : ℕ := m * n + c - jacoInDeg m c n

/-- Definitional unfolding of `rootJacoOutDeg`. -/
lemma rootJacoOutDeg_def (m c n : ℕ) :
    rootJacoOutDeg m c n = m * n + c - jacoInDeg m c n := rfl

/-- At every vertex index `n`, `rootJacoOutDeg m c n + jacoInDeg m c n = linearFun m c n`. -/
theorem rootJacoOutDeg_add_jacoInDeg (m c n : ℕ) :
    rootJacoOutDeg m c n + jacoInDeg m c n = linearFun m c n := by
  have hle := jacoInDeg_le_linearFun m c n
  rw [rootJacoOutDeg_def, linearFun_apply]
  omega

/-- At every vertex `v : ℕ+` of `rootJacoDigraph m c`, its total degree (out-degree plus
in-degree measured by `Set.ncard`) equals `m * v + c`. -/
theorem rootJaco_totalDegree_eq (m c : ℕ) (v : ℕ+) :
    ((rootJacoDigraph m c).outNeighborSet v).ncard +
        ((rootJacoDigraph m c).inNeighborSet v).ncard =
      linearFun m c (v : ℕ) := by
  rw [rootJacoDigraph_outDegree_ncard, rootJacoDigraph_inDegree_ncard, linearFun_apply]
  have hle := jacoInDeg_le_linearFun m c (v : ℕ)
  omega

/-- Equivalence between `rootJacoDigraph` adjacency and the threshold condition
`u < v ∧ v ≤ linearFun m c u + u - (inNeighborSet u).ncard`. -/
theorem rootJacoDigraph_adj_iff_inDegree_ncard (m c : ℕ) (u v : ℕ+) :
    (rootJacoDigraph m c).Adj u v ↔
      (u : ℕ) < (v : ℕ) ∧
        (v : ℕ) ≤
          linearFun m c (u : ℕ) + (u : ℕ) - ((rootJacoDigraph m c).inNeighborSet u).ncard := by
  rw [rootJacoDigraph_adj, rootJacoDigraph_inDegree_ncard, linearFun_apply]

end RootJacoDigraph

section JacoSequence

/-- Prefix table `[c_{f,0}, …, c_{f,n}]` computing `jacoSeqPaper m` by structural recursion. -/
def jacoSeqPaperPrefix (m : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 =>
      let prev := jacoSeqPaperPrefix m (n + 1)
      let next :=
        ((List.range (n + 2)).find? fun k ↦
          decide (n + 2 ≤ m * k + prev.getD k 0)).getD 0
      prev ++ [next]

private theorem jacoSeqPaperPrefix_length (m n : ℕ) :
    (jacoSeqPaperPrefix m n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ k => simp [jacoSeqPaperPrefix, ih]

private theorem jacoSeqPaperPrefix_getD_succ (m n k : ℕ) (hk : k ≤ n) :
    (jacoSeqPaperPrefix m (n + 1)).getD k 0 = (jacoSeqPaperPrefix m n).getD k 0 := by
  cases n with
  | zero =>
      obtain rfl : k = 0 := by omega
      rfl
  | succ r =>
      simp only [List.getD_eq_getElem?_getD, jacoSeqPaperPrefix]
      rw [List.getElem?_append_left (by rw [jacoSeqPaperPrefix_length]; omega)]

private theorem jacoSeqPaperPrefix_getD_of_le (m : ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (jacoSeqPaperPrefix m n).getD k 0 = (jacoSeqPaperPrefix m k).getD k 0 := by
  induction hkn with
  | refl => rfl
  | @step n hkn ih => exact (jacoSeqPaperPrefix_getD_succ m n k hkn).trans ih

/-- The literal published sequence `(c_{f(x), n})_{n ≥ 0}` omitting `+ c`, taking `0 ↦ 0`,
`1 ↦ 1`, and for `n ≥ 2` the minimum `k < n` with `m * k + c_{f(x), k} ≥ n` (defaulting to `0`
if empty). -/
def jacoSeqPaper (m n : ℕ) : ℕ := (jacoSeqPaperPrefix m n).getD n 0

/-- Definitional unfolding of `jacoSeqPaper`. -/
lemma jacoSeqPaper_def (m n : ℕ) :
    jacoSeqPaper m n = (jacoSeqPaperPrefix m n).getD n 0 := rfl

/-- At `n = 0`, `jacoSeqPaper m 0 = 0`. -/
@[simp] theorem jacoSeqPaper_zero (m : ℕ) : jacoSeqPaper m 0 = 0 := rfl

/-- At `n = 1`, `jacoSeqPaper m 1 = 1`. -/
@[simp] theorem jacoSeqPaper_one (m : ℕ) : jacoSeqPaper m 1 = 1 := rfl

private theorem find?_congr {α : Type*} {p q : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.find?_cons]
      have ha : p a = q a := h a List.mem_cons_self
      rw [ha]
      cases q a with
      | false => exact ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
      | true => rfl

/-- Recurrence characterizing `jacoSeqPaper m (n + 2)` via the first qualifying index in
`List.range (n + 2)`. -/
theorem jacoSeqPaper_add_two_eq_find (m n : ℕ) :
    jacoSeqPaper m (n + 2) =
      ((List.range (n + 2)).find? fun k ↦
        decide (n + 2 ≤ m * k + jacoSeqPaper m k)).getD 0 := by
  rw [jacoSeqPaper, jacoSeqPaperPrefix]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [jacoSeqPaperPrefix_length])]
  simp only [jacoSeqPaperPrefix_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  refine find?_congr fun k hk ↦ ?_
  have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
  rw [jacoSeqPaperPrefix_getD_of_le m hk', jacoSeqPaper]

/-- Prefix table `[c_{m,c,0}, …, c_{m,c,n}]` computing `jacoSeq m c` by structural recursion. -/
def jacoSeqPrefix (m c : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 =>
      let prev := jacoSeqPrefix m c (n + 1)
      let next :=
        ((List.range' 1 (n + 1)).find? fun k ↦
          decide (n + 2 ≤ m * k + c + prev.getD k 0)).getD 0
      prev ++ [next]

private theorem jacoSeqPrefix_length (m c n : ℕ) :
    (jacoSeqPrefix m c n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ k => simp [jacoSeqPrefix, ih]

private theorem jacoSeqPrefix_getD_succ (m c n k : ℕ) (hk : k ≤ n) :
    (jacoSeqPrefix m c (n + 1)).getD k 0 = (jacoSeqPrefix m c n).getD k 0 := by
  cases n with
  | zero =>
      obtain rfl : k = 0 := by omega
      rfl
  | succ r =>
      simp only [List.getD_eq_getElem?_getD, jacoSeqPrefix]
      rw [List.getElem?_append_left (by rw [jacoSeqPrefix_length]; omega)]

private theorem jacoSeqPrefix_getD_of_le (m c : ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (jacoSeqPrefix m c n).getD k 0 = (jacoSeqPrefix m c k).getD k 0 := by
  induction hkn with
  | refl => rfl
  | @step n hkn ih => exact (jacoSeqPrefix_getD_succ m c n k hkn).trans ih

/-- The corrected Jaco sequence `(c_{f(x), n})_{n ≥ 0}` incorporating `+ c` and the vertex-index
lower bound `1 ≤ k < n`, with `0 ↦ 0`, `1 ↦ 1`, and for `n ≥ 2` the minimum `1 ≤ k < n` such
that `m * k + c + jacoSeq m c k ≥ n` (defaulting to `0` if empty). -/
def jacoSeq (m c n : ℕ) : ℕ := (jacoSeqPrefix m c n).getD n 0

/-- Definitional unfolding of `jacoSeq`. -/
lemma jacoSeq_def (m c n : ℕ) :
    jacoSeq m c n = (jacoSeqPrefix m c n).getD n 0 := rfl

/-- At `n = 0`, `jacoSeq m c 0 = 0`. -/
@[simp] theorem jacoSeq_zero (m c : ℕ) : jacoSeq m c 0 = 0 := rfl

/-- At `n = 1`, `jacoSeq m c 1 = 1`. -/
@[simp] theorem jacoSeq_one (m c : ℕ) : jacoSeq m c 1 = 1 := rfl

/-- Recurrence characterizing `jacoSeq m c (n + 2)` via the first qualifying index in
`List.range' 1 (n + 1)`. -/
theorem jacoSeq_add_two_eq_find (m c n : ℕ) :
    jacoSeq m c (n + 2) =
      ((List.range' 1 (n + 1)).find? fun k ↦
        decide (n + 2 ≤ m * k + c + jacoSeq m c k)).getD 0 := by
  rw [jacoSeq, jacoSeqPrefix]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [jacoSeqPrefix_length])]
  simp only [jacoSeqPrefix_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  refine find?_congr fun k hk ↦ ?_
  have hk' : k ≤ n + 1 := by
    have := (mem_range'_one_iff 1 (n + 1) k).mp hk
    omega
  rw [jacoSeqPrefix_getD_of_le m c hk', jacoSeq]

private theorem find?_range'_eq_some_iff (a len : ℕ) (p : ℕ → Bool) (k : ℕ) :
    (List.range' a len).find? p = some k ↔
      (a ≤ k ∧ k < a + len) ∧ p k = true ∧ ∀ j, a ≤ j → j < k → p j = false := by
  have hpair : (List.range' a len).Pairwise (· < ·) := List.pairwise_lt_range'
  constructor
  · intro hfind
    have hk_mem : k ∈ List.range' a len := List.mem_of_find?_eq_some hfind
    have hk_bounds : a ≤ k ∧ k < a + len := (mem_range'_one_iff a len k).mp hk_mem
    obtain ⟨hpk, as, bs, heq, has⟩ := List.find?_eq_some_iff_append.mp hfind
    refine ⟨hk_bounds, hpk, fun j haj hjk ↦ ?_⟩
    have hj_mem : j ∈ as ++ k :: bs :=
      heq ▸ (mem_range'_one_iff a len j).mpr ⟨haj, hjk.trans hk_bounds.2⟩
    rw [heq] at hpair
    rcases List.mem_append.mp hj_mem with hjas | hjbs
    · simpa using has j hjas
    · rcases List.mem_cons.mp hjbs with rfl | hjb
      · exact False.elim (lt_irrefl _ hjk)
      · have hgt : k < j := (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 j hjb
        exact False.elim (lt_asymm hjk hgt)
  · rintro ⟨⟨hak, hklen⟩, hpk, hmin⟩
    cases hres : (List.range' a len).find? p with
    | none =>
        have hk_mem : k ∈ List.range' a len := (mem_range'_one_iff a len k).mpr ⟨hak, hklen⟩
        have hfalse := List.find?_eq_none.mp hres k hk_mem
        simp [hpk] at hfalse
    | some k' =>
        have hk'_mem : k' ∈ List.range' a len := List.mem_of_find?_eq_some hres
        have hk'_bounds : a ≤ k' ∧ k' < a + len := (mem_range'_one_iff a len k').mp hk'_mem
        obtain ⟨hpk', as, bs, heq, has⟩ := List.find?_eq_some_iff_append.mp hres
        rcases lt_trichotomy k k' with hlt | rfl | hgt
        · have hk_mem : k ∈ as ++ k' :: bs :=
            heq ▸ (mem_range'_one_iff a len k).mpr ⟨hak, hklen⟩
          rw [heq] at hpair
          rcases List.mem_append.mp hk_mem with hkas | hkbs
          · have : p k = false := by simpa using has k hkas
            simp [hpk] at this
          · rcases List.mem_cons.mp hkbs with rfl | hkb
            · exact False.elim (lt_irrefl _ hlt)
            · have : k' < k := (List.pairwise_cons.mp (List.pairwise_append.mp hpair).2.1).1 k hkb
              exact False.elim (lt_asymm hlt this)
        · rfl
        · have := hmin k' hk'_bounds.1 hgt
          simp [hpk'] at this

/-- Characterization of `jacoSeq m c n = k` for `2 ≤ n` and `1 ≤ k < n` as the least witness
`k` satisfying `n ≤ m * k + c + jacoSeq m c k`. -/
theorem jacoSeq_eq_iff (m c : ℕ) {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n) :
    jacoSeq m c n = k ↔
      (∀ j, 1 ≤ j → j < k → m * j + c + jacoSeq m c j < n) ∧
        n ≤ m * k + c + jacoSeq m c k := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [jacoSeq_add_two_eq_find]
  set p : ℕ → Bool := fun j ↦ decide (r + 2 ≤ m * j + c + jacoSeq m c j)
  constructor
  · intro heq
    cases hres : (List.range' 1 (r + 1)).find? p with
    | none =>
        rw [hres, Option.getD_none] at heq
        omega
    | some k' =>
        rw [hres, Option.getD_some] at heq
        subst heq
        have hspec := (find?_range'_eq_some_iff 1 (r + 1) p k').mp hres
        refine ⟨fun j hj1 hjk ↦ ?_, ?_⟩
        · have hjf := hspec.2.2 j hj1 hjk
          simpa [p] using hjf
        · simpa [p] using hspec.2.1
  · rintro ⟨hmin, hkge⟩
    have hfind : (List.range' 1 (r + 1)).find? p = some k :=
      (find?_range'_eq_some_iff 1 (r + 1) p k).mpr
        ⟨⟨hk1, by omega⟩, by simpa [p] using hkge, fun j hj1 hjk ↦ by
          simpa [p] using hmin j hj1 hjk⟩
    rw [hfind, Option.getD_some]

/-- When `1 ≤ m`, `jacoSeq m c n ≥ 1` for every `1 ≤ n`. -/
theorem jacoSeq_pos {m : ℕ} (hm : 1 ≤ m) (c : ℕ) : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ jacoSeq m c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        rw [jacoSeq_add_two_eq_find]
        have hkpos : 1 ≤ jacoSeq m c (k + 1) := ih (k + 1) (by omega) (by omega)
        set p : ℕ → Bool := fun j ↦ decide (k + 2 ≤ m * j + c + jacoSeq m c j)
        have hpk : p (k + 1) = true := by
          have hmul : k + 1 ≤ m * (k + 1) := Nat.le_mul_of_pos_left _ hm
          simp [p]
          omega
        cases hres : (List.range' 1 (k + 1)).find? p with
        | none =>
            have hmem : k + 1 ∈ List.range' 1 (k + 1) :=
              (mem_range'_one_iff 1 (k + 1) (k + 1)).mpr ⟨by omega, by omega⟩
            have hfalse := List.find?_eq_none.mp hres (k + 1) hmem
            simp [hpk] at hfalse
        | some a =>
            rw [Option.getD_some]
            have ha := (find?_range'_eq_some_iff 1 (k + 1) p a).mp hres
            exact ha.1.1

/-- When `1 ≤ m` and `2 ≤ n`, `jacoSeq m c n < n`. -/
theorem jacoSeq_lt_self {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    jacoSeq m c n < n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [jacoSeq_add_two_eq_find]
  have hkpos : 1 ≤ jacoSeq m c (k + 1) := jacoSeq_pos hm c (by omega)
  set p : ℕ → Bool := fun j ↦ decide (k + 2 ≤ m * j + c + jacoSeq m c j)
  have hpk : p (k + 1) = true := by
    have hmul : k + 1 ≤ m * (k + 1) := Nat.le_mul_of_pos_left _ hm
    simp [p]
    omega
  cases hres : (List.range' 1 (k + 1)).find? p with
  | none =>
      have hmem : k + 1 ∈ List.range' 1 (k + 1) :=
        (mem_range'_one_iff 1 (k + 1) (k + 1)).mpr ⟨by omega, by omega⟩
      have hfalse := List.find?_eq_none.mp hres (k + 1) hmem
      simp [hpk] at hfalse
  | some a =>
      rw [Option.getD_some]
      have ha := (find?_range'_eq_some_iff 1 (k + 1) p a).mp hres
      omega

/-- For all `m, c, n : ℕ`, `jacoSeq m c n ≤ n`. -/
theorem jacoSeq_le_self (m c n : ℕ) : jacoSeq m c n ≤ n := by
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [jacoSeq_add_two_eq_find]
    cases hres : (List.range' 1 (k + 1)).find? _ with
    | none => rw [Option.getD_none]; exact Nat.zero_le _
    | some a =>
        rw [Option.getD_some]
        have ha := (mem_range'_one_iff 1 (k + 1) a).mp (List.mem_of_find?_eq_some hres)
        omega

/-- For all `m, n : ℕ`, `jacoSeq m 0 n` agrees with the literal published sequence
`jacoSeqPaper m n`. -/
theorem jacoSeq_eq_of_c_zero (m : ℕ) : ∀ n : ℕ, jacoSeq m 0 n = jacoSeqPaper m n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | k
      · rfl
      · rfl
      · rw [jacoSeq_add_two_eq_find, jacoSeqPaper_add_two_eq_find]
        have hrange : List.range (k + 2) = 0 :: List.range' 1 (k + 1) := by
          rw [List.range_eq_range']
          rfl
        rw [hrange]
        rw [List.find?_cons_of_neg (by simp)]
        congr 1
        refine find?_congr fun j hj ↦ ?_
        have hjlt : j < k + 2 := by
          have := (mem_range'_one_iff 1 (k + 1) j).mp hj
          omega
        rw [ih j hjlt, add_zero]

/-- When `1 ≤ m` and `1 ≤ n`, `jacoSeqPaper m n ≥ 1`, and for `2 ≤ n`, `jacoSeqPaper m n < n`.
-/
theorem jacoSeqPaper_pos_and_lt {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ jacoSeqPaper m n ∧ (2 ≤ n → jacoSeqPaper m n < n) := by
  rw [← jacoSeq_eq_of_c_zero m n]
  exact ⟨jacoSeq_pos hm 0 hn, fun hn2 ↦ jacoSeq_lt_self hm 0 hn2⟩

/-- When `1 ≤ m` and `1 ≤ n`, `jacoSeqPaper m n ≥ 1`. -/
theorem jacoSeqPaper_pos {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ jacoSeqPaper m n :=
  (jacoSeqPaper_pos_and_lt hm hn).1

/-- When `1 ≤ m` and `2 ≤ n`, `jacoSeqPaper m n < n`. -/
theorem jacoSeqPaper_lt_self {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) : jacoSeqPaper m n < n :=
  (jacoSeqPaper_pos_and_lt hm (by omega)).2 hn

end JacoSequence

section Lemma11Cor12Prop13

/-- When `1 ≤ m` and `1 ≤ n`, the recursive in-degree equals `n - jacoSeq m c n`. -/
theorem jacoInDeg_eq_sub_jacoSeq {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    ∀ {n : ℕ}, 1 ≤ n → jacoInDeg m c n = n - jacoSeq m c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have hseq_pos : 1 ≤ jacoSeq m c (k + 2) := jacoSeq_pos hm c (by omega)
        have hseq_lt : jacoSeq m c (k + 2) < k + 2 := jacoSeq_lt_self hm c (by omega)
        have hchar := (jacoSeq_eq_iff m c (by omega) hseq_pos hseq_lt).mp rfl
        have hbound_eq : ∀ j ∈ Finset.Ico 1 (k + 2),
            m * j + c + j - jacoInDeg m c j = m * j + c + jacoSeq m c j := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj2 : j < k + 2 := (Finset.mem_Ico.mp hj).2
          have hj_in := ih j hj2 hj1
          have hj_seq := jacoSeq_le_self m c j
          omega
        have hset :
            {j ∈ Finset.Ico 1 (k + 2) | k + 2 ≤ m * j + c + j - jacoInDeg m c j} =
              Finset.Ico (jacoSeq m c (k + 2)) (k + 2) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hj1, hj2⟩, hle⟩
            refine ⟨?_, hj2⟩
            rw [hbound_eq j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)] at hle
            by_contra hlt
            have hlt' := Nat.lt_of_not_le hlt
            have := hchar.1 j hj1 hlt'
            omega
          · rintro ⟨hlo, hhi⟩
            have hj1 : 1 ≤ j := hseq_pos.trans hlo
            refine ⟨⟨hj1, hhi⟩, ?_⟩
            rw [hbound_eq j (Finset.mem_Ico.mpr ⟨hj1, hhi⟩)]
            have hle_b := jacoReachBound_mono m c hlo
            dsimp only at hle_b
            rw [hbound_eq (jacoSeq m c (k + 2)) (Finset.mem_Ico.mpr ⟨hseq_pos, hseq_lt⟩),
              hbound_eq j (Finset.mem_Ico.mpr ⟨hj1, hhi⟩)] at hle_b
            exact hchar.2.trans hle_b
        rw [jacoInDeg_succ_eq_card_filter, hset, Nat.card_Ico]

/-- When `1 ≤ m` and `1 ≤ n`, `jacoSeq m c n = n - jacoInDeg m c n`. -/
theorem jacoSeq_eq_sub_jacoInDeg {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    jacoSeq m c n = n - jacoInDeg m c n := by
  have h1 := jacoInDeg_eq_sub_jacoSeq hm c hn
  have h2 := jacoSeq_le_self m c n
  omega

/-- When `1 ≤ m` and `1 ≤ n`, `rootJacoOutDeg m c n = (m - 1) * n + c + jacoSeq m c n`. -/
theorem rootJacoOutDeg_eq_jacoSeq {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    rootJacoOutDeg m c n = (m - 1) * n + c + jacoSeq m c n := by
  rw [rootJacoOutDeg_def, jacoInDeg_eq_sub_jacoSeq hm c hn]
  have hseq := jacoSeq_le_self m c n
  have hmul : m * n = (m - 1) * n + n := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

/-- For `1 ≤ m` and every `v : ℕ+`, the `Set.ncard` out-degree
`((rootJacoDigraph m c).outNeighborSet v).ncard` equals `(m - 1) * v + c + jacoSeq m c v`. -/
theorem rootJacoDigraph_outDegree_eq_jacoSeq {m : ℕ} (hm : 1 ≤ m) (c : ℕ) (v : ℕ+) :
    ((rootJacoDigraph m c).outNeighborSet v).ncard =
      (m - 1) * (v : ℕ) + c + jacoSeq m c (v : ℕ) := by
  rw [rootJacoDigraph_outDegree_ncard]
  exact rootJacoOutDeg_eq_jacoSeq hm c v.pos

/-- When `1 ≤ m`, `jacoInDeg m c (n + 1) = (n + 1) - jacoSeq m c (n + 1)` for all `n : ℕ`. -/
theorem jacoInDeg_succ_eq_sub_jacoSeq {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    jacoInDeg m c (n + 1) = (n + 1) - jacoSeq m c (n + 1) :=
  jacoInDeg_eq_sub_jacoSeq hm c (Nat.succ_pos n)

/-- When `1 ≤ m`, `jacoInDeg m c (n + 1)` equals either `n - jacoSeq m c n` or
`n - jacoSeq m c n + 1`. -/
theorem jacoInDeg_succ_eq_sub_jacoSeq_or_add_one {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    jacoInDeg m c (n + 1) = n - jacoSeq m c n ∨
      jacoInDeg m c (n + 1) = n - jacoSeq m c n + 1 := by
  rcases n with _ | k
  · simp
  · have h := jacoInDeg_succ_eq_or_eq_add_one hm c (k + 1)
    rwa [jacoInDeg_eq_sub_jacoSeq hm c (by omega : 1 ≤ k + 1)] at h

/-- When `1 ≤ m`, `jacoSeq m c (n + 1)` equals either `jacoSeq m c n` or `jacoSeq m c n + 1`
for all `n : ℕ`. -/
theorem jacoSeq_step {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    jacoSeq m c (n + 1) = jacoSeq m c n ∨ jacoSeq m c (n + 1) = jacoSeq m c n + 1 := by
  rcases n with _ | k
  · simp
  · rw [jacoSeq_eq_sub_jacoInDeg hm c (by omega : 1 ≤ k + 2),
      jacoSeq_eq_sub_jacoInDeg hm c (by omega : 1 ≤ k + 1)]
    have hlt := jacoInDeg_lt_self (m := m) (c := c) (by omega : 1 ≤ k + 1)
    have hlt2 := jacoInDeg_lt_self (m := m) (c := c) (by omega : 1 ≤ k + 2)
    rcases jacoInDeg_succ_eq_or_eq_add_one hm c (k + 1) with heq | heq
    · right; rw [heq]; omega
    · left; rw [heq]; omega

/-- When `1 ≤ m`, the sequence `jacoSeq m c` is monotone nondecreasing on `ℕ`. -/
theorem jacoSeq_mono {m : ℕ} (hm : 1 ≤ m) (c : ℕ) : Monotone (jacoSeq m c) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases jacoSeq_step hm c n with h | h <;> omega

/-- Counterexample showing that the literal published sequence `jacoSeqPaper` (without `+ c`)
violates the out-degree formula `d⁺(vₙ) = (m - 1) * n + c + c_{f(x), n}` at
`m = 1, c = 1, n = 3`. -/
theorem erratum_def12_lemma11d_counterexample :
    rootJacoOutDeg 1 1 3 = 2 ∧
      (1 - 1) * 3 + 1 + jacoSeqPaper 1 3 = 3 ∧
      rootJacoOutDeg 1 1 3 ≠ (1 - 1) * 3 + 1 + jacoSeqPaper 1 3 := by
  decide

/-- Counterexample showing that the literal published sequence `jacoSeqPaper` (without `+ c`)
violates the in-degree relation `d⁻(v_{n+1}) = n + 1 - c_{f(x), n + 1}` at
`m = 1, c = 1, n = 2`. -/
theorem erratum_cor12_counterexample :
    jacoInDeg 1 1 (2 + 1) = 2 ∧
      (2 + 1) - jacoSeqPaper 1 (2 + 1) = 1 ∧
      jacoInDeg 1 1 (2 + 1) ≠ (2 + 1) - jacoSeqPaper 1 (2 + 1) := by
  decide

/-- Counterexample showing that `c_{f(x), m * k + c_{f(x), k} - g(x)} = k` fails under
`0 < g(x) < f(x)` alone: even for `c = 0` (`f(x) = 2x`) and `g(x) = x`, at `k = 3` (`x = 3`) one
obtains `2 ≠ 3`; and for `m = 1, c = 1` (`f(x) = x + 1`) and `g(x) = x` (`m₁ = 1, c₁ = 0`), both
the `+ c`-shifted and unshifted values at `k = 3` (`x = 3`) evaluate to `1 ≠ 3`. -/
theorem erratum_prop13_counterexample :
    ((∀ x, 1 ≤ x → 0 < linearFun 1 0 x ∧ linearFun 1 0 x < linearFun 2 0 x) ∧
        jacoSeq 2 0 (2 * 3 + jacoSeq 2 0 3 - linearFun 1 0 3) = 2 ∧
        jacoSeq 2 0 (2 * 3 + jacoSeq 2 0 3 - linearFun 1 0 3) ≠ 3) ∧
      ((∀ x, 1 ≤ x → 0 < linearFun 1 0 x ∧ linearFun 1 0 x < linearFun 1 1 x) ∧
        jacoSeq 1 1 (1 * 3 + 1 + jacoSeq 1 1 3 - linearFun 1 0 3) = 1 ∧
        jacoSeq 1 1 (1 * 3 + 1 + jacoSeq 1 1 3 - linearFun 1 0 3) ≠ 3 ∧
        jacoSeq 1 1 (1 * 3 + jacoSeq 1 1 3 - linearFun 1 0 3) = 1 ∧
        jacoSeq 1 1 (1 * 3 + jacoSeq 1 1 3 - linearFun 1 0 3) ≠ 3) := by
  refine ⟨⟨fun x hx ↦ by simp only [linearFun_apply]; omega, by decide, by decide⟩, ?_⟩
  exact ⟨fun x hx ↦ by simp only [linearFun_apply]; omega,
    by decide, by decide, by decide, by decide⟩

/-- Sharp necessary and sufficient shift criterion: for `1 ≤ m` and `1 ≤ k`,
`jacoSeq m c (m * k + c + jacoSeq m c k - g) = k` holds if and only if `g ≤ m + c` (when `k = 1`)
or `g < m + (jacoSeq m c k - jacoSeq m c (k - 1))` (when `2 ≤ k`). -/
theorem jacoSeq_shift_sub_eq_iff {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {k g : ℕ} (hk : 1 ≤ k) :
    jacoSeq m c (m * k + c + jacoSeq m c k - g) = k ↔
      if k = 1 then g ≤ m + c else g < m + (jacoSeq m c k - jacoSeq m c (k - 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [↓reduceIte, mul_one, jacoSeq_one]
    set ℓ := m + c + 1 - g
    constructor
    · intro h
      by_contra hnot
      have hzero : ℓ = 0 := by omega
      rw [hzero, jacoSeq_zero] at h
      omega
    · intro hg
      have hℓ_pos : 1 ≤ ℓ := by omega
      rcases eq_or_lt_of_le hℓ_pos with h1 | h2
      · rw [← h1, jacoSeq_one]
      · exact (jacoSeq_eq_iff m c h2 le_rfl h2).mpr
          ⟨fun j hj1 hjlt ↦ by omega, by rw [jacoSeq_one]; omega⟩
  · have hne1 : k ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne1 heq))]
    set ℓ := m * k + c + jacoSeq m c k - g
    have hprev_pos : 1 ≤ jacoSeq m c (k - 1) := jacoSeq_pos hm c (by omega)
    have hmono : jacoSeq m c (k - 1) ≤ jacoSeq m c k := jacoSeq_mono hm c (by omega)
    have hprev_ge : k ≤ m * (k - 1) + c + jacoSeq m c (k - 1) := by
      have hmul : k - 1 ≤ m * (k - 1) := Nat.le_mul_of_pos_left _ hm
      omega
    have hdiff : m * k = m * (k - 1) + m := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ]
    constructor
    · intro heq
      have hℓ2 : 2 ≤ ℓ := by
        by_contra hlt
        rcases (by omega : ℓ = 0 ∨ ℓ = 1) with h0 | h1
        · rw [h0, jacoSeq_zero] at heq
          omega
        · rw [h1, jacoSeq_one] at heq
          omega
      have hkℓ : k < ℓ := by
        rw [← heq]
        exact jacoSeq_lt_self hm c hℓ2
      have hchar := (jacoSeq_eq_iff m c hℓ2 hk hkℓ).mp heq
      have hlt_prev := hchar.1 (k - 1) (by omega) (by omega)
      dsimp only [ℓ] at hlt_prev
      omega
    · intro hg
      have hprev_lt_ℓ : m * (k - 1) + c + jacoSeq m c (k - 1) < ℓ := by
        dsimp only [ℓ]
        omega
      have hkℓ : k < ℓ := hprev_ge.trans_lt hprev_lt_ℓ
      have hℓ2 : 2 ≤ ℓ := by omega
      refine (jacoSeq_eq_iff m c hℓ2 hk hkℓ).mpr ⟨fun j hj1 hjk ↦ ?_, by dsimp only [ℓ]; omega⟩
      have hjm : j ≤ k - 1 := by omega
      have hmul_j : m * j ≤ m * (k - 1) := Nat.mul_le_mul_left m hjm
      have hseq_j : jacoSeq m c j ≤ jacoSeq m c (k - 1) := jacoSeq_mono hm c hjm
      omega

/-- Sharp sufficiency form of the shift identity: for `1 ≤ m` and `1 ≤ k`, if `g ≤ m + c`
(when `k = 1`) or `g < m + (jacoSeq m c k - jacoSeq m c (k - 1))` (when `2 ≤ k`), then
`jacoSeq m c (m * k + c + jacoSeq m c k - g) = k`. -/
theorem jacoSeq_shift_sub_eq {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {k g : ℕ} (hk : 1 ≤ k)
    (hg : if k = 1 then g ≤ m + c else g < m + (jacoSeq m c k - jacoSeq m c (k - 1))) :
    jacoSeq m c (m * k + c + jacoSeq m c k - g) = k :=
  (jacoSeq_shift_sub_eq_iff hm c hk).mpr hg

/-- Uniform slope-bound shift identity: for `1 ≤ m`, `1 ≤ k`, and `g < m`,
`jacoSeq m c (m * k + c + jacoSeq m c k - g) = k`. -/
theorem jacoSeq_shift_sub_eq_of_lt {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {k g : ℕ} (hk : 1 ≤ k)
    (hg : g < m) : jacoSeq m c (m * k + c + jacoSeq m c k - g) = k := by
  refine jacoSeq_shift_sub_eq hm c hk ?_
  split_ifs <;> omega

end Lemma11Cor12Prop13

end Papers.arxiv_1506_06538
