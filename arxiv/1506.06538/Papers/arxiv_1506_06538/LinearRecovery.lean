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

public import Papers.arxiv_1506_06538.FiniteJacoGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear Function Recovery, Maximum Out-Neighbors, and `m = 0` Clique Unions

This module formalizes Section 3.1 of Kok, Susanth, and Kalayathankal, *A Study on Linear Jaco
Graphs* (`arXiv:1506.06538v1`, `Linear_Function_Jaco__V2.tex`), covering simultaneous linear
parameter recovery, the minimal two-saturated order `J_{f(2)+1}(f)`, maximum out-neighbor index
differences (Proposition 3.9), `f`-related linear Jaco graphs, exact characterization and
disjoint clique union isomorphism for `m = 0`, Illustration 3, complete-graph characterization,
positive-slope connectivity, and parameter uniqueness for two-clique Jaco graphs `K_s ⊔ K_t` in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_06538.recover_linearFun_params`,
  `Papers.arxiv_1506_06538.smallest_two_saturated_order`: parameter recovery from two saturated
  vertices and minimality of `N = linearFun m c 2 + 1`.
- `Papers.arxiv_1506_06538.outNeighborFinset_nonempty_of_degree_eq`,
  `Papers.arxiv_1506_06538.max_outNeighbor_add_one_eq`,
  `Papers.arxiv_1506_06538.prop39_max_outNeighbor_diff`: maximum out-neighbor index formulas and
  `{m, m + 1}` difference law.
- `Papers.arxiv_1506_06538.IsFRelated`, `Papers.arxiv_1506_06538.card_fRelated_pairs`:
  `f`-related parameter pairs `(m, c)` summing to `k`.
- `Papers.arxiv_1506_06538.finiteJacoDigraph_zero_zero`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_zero_zero`,
  `Papers.arxiv_1506_06538.jacoInDeg_zero_pos`,
  `Papers.arxiv_1506_06538.finiteJacoDigraph_zero_adj_iff`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_zero_adj_iff`: exact `m = 0` structural formulas.
- `Papers.arxiv_1506_06538.cliqueQuotGraph`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_zero_iso_cliqueQuotGraph`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_zero_card_edgeFinset`: disjoint clique union model
  for `m = 0, 1 ≤ k` and its edge count.
- `Papers.arxiv_1506_06538.illustration3_iso`,
  `Papers.arxiv_1506_06538.illustration3_card_edgeFinset`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_eq_top_iff`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_eq_top_of_isFRelated`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_preconnected_of_pos`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_connected_of_pos`,
  `Papers.arxiv_1506_06538.twoClique_iso_params_eq`: Illustration 3, complete-graph iff,
  connectivity for `1 ≤ m`, and unique recovery of `(m, c, n)` from `K_s ⊔ K_t`.

## Source correspondence

- `Linear_Function_Jaco__V2.tex` (`arXiv:1506.06538v1`),
  Section 3.1 (lines 265–288):
  - **Simultaneous equations & `J_{f(2)+1}(f)`**: `recover_linearFun_params`,
    `smallest_two_saturated_order`, `not_two_saturated_of_lt`.
  - **Proposition 3.9**: `outNeighborFinset_nonempty_of_degree_eq`,
    `max_outNeighbor_add_one_eq`, `prop39_max_outNeighbor_diff`.
  - **`f`-related Jaco graphs & `m = 0` classification**: `IsFRelated`, `card_fRelated_pairs`,
    `finiteJacoDigraph_zero_zero`, `finiteJacoGraph_zero_zero`, `jacoInDeg_zero_pos`,
    `finiteJacoDigraph_zero_adj_iff`, `finiteJacoGraph_zero_adj_iff`, `cliqueQuotGraph`,
    `finiteJacoGraph_zero_iso_cliqueQuotGraph`, `finiteJacoGraph_zero_card_edgeFinset`.
  - **Illustration 3**: `illustration3_iso`, `illustration3_card_edgeFinset`.
  - **Complete-graph & `K_s ⊔ K_t` uniqueness**: `finiteJacoGraph_eq_top_iff`,
    `finiteJacoGraph_eq_top_of_isFRelated`, `finiteJacoGraph_preconnected_of_pos`,
    `finiteJacoGraph_connected_of_pos`, `twoClique_iso_params_eq`.

## Formalization Notes

None. See `Papers/arxiv-1506.06538/README.md` (`## Formalization Notes`) for Section 1–3 notes.
-/

@[expose] public section

namespace Papers.arxiv_1506_06538

open Finset

section RecoveryAndProp39

/-- Given two distinct vertices `i ≠ j` in `finiteJacoGraph m c n` that both attain their linear
target degrees `linearFun m c (i.1 + 1)` and `linearFun m c (j.1 + 1)`, any pair `(m', c')`
solving `linearFun m' c' (i.1 + 1) = degree i` and `linearFun m' c' (j.1 + 1) = degree j`
must coincide with `(m, c)`. -/
theorem recover_linearFun_params {m c m' c' n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hi_deg : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1))
    (hj_deg : (finiteJacoGraph m c n).degree j = linearFun m c (j.1 + 1))
    (hi_eq : linearFun m' c' (i.1 + 1) = (finiteJacoGraph m c n).degree i)
    (hj_eq : linearFun m' c' (j.1 + 1) = (finiteJacoGraph m c n).degree j) :
    m' = m ∧ c' = c := by
  have h1 : m' * (i.1 + 1) + c' = m * (i.1 + 1) + c := by
    simpa [linearFun_apply] using hi_eq.trans hi_deg
  have h2 : m' * (j.1 + 1) + c' = m * (j.1 + 1) + c := by
    simpa [linearFun_apply] using hj_eq.trans hj_deg
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hmul1 : m' * (j.1 + 1) = m' * (i.1 + 1) + m' * (j.1 - i.1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hmul2 : m * (j.1 + 1) = m * (i.1 + 1) + m * (j.1 - i.1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hdiff : m' * (j.1 - i.1) = m * (j.1 - i.1) := by omega
    have hm_eq : m' = m := Nat.mul_right_cancel (by omega) hdiff
    exact ⟨hm_eq, by rw [hm_eq] at h1; omega⟩
  · have hmul1 : m' * (i.1 + 1) = m' * (j.1 + 1) + m' * (i.1 - j.1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hmul2 : m * (i.1 + 1) = m * (j.1 + 1) + m * (i.1 - j.1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hdiff : m' * (i.1 - j.1) = m * (i.1 - j.1) := by omega
    have hm_eq : m' = m := Nat.mul_right_cancel (by omega) hdiff
    exact ⟨hm_eq, by rw [hm_eq] at h1; omega⟩

private theorem jacoInDeg_two {m : ℕ} (hm : 1 ≤ m) (c : ℕ) : jacoInDeg m c 2 = 1 := by
  rw [jacoInDeg_succ_eq_card_filter]
  have hset : {r ∈ Finset.Ico 1 2 | 2 ≤ m * r + c + r - jacoInDeg m c r} = {1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hr1, hr2⟩, _⟩
      omega
    · rintro rfl
      rw [jacoInDeg_one, mul_one]
      exact ⟨⟨by decide, by decide⟩, by omega⟩
  rw [hset, Finset.card_singleton]

/-- For `1 ≤ m`, `N = linearFun m c 2 + 1` is the smallest finite Jaco graph order in which the
first two vertices `v₁, v₂` both attain their linear target degrees `linearFun m c 1` and
`linearFun m c 2`. -/
theorem smallest_two_saturated_order {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    let N := linearFun m c 2 + 1
    (finiteJacoGraph m c N).degree ⟨0, Nat.succ_pos _⟩ = linearFun m c 1 ∧
      (finiteJacoGraph m c N).degree ⟨1, by dsimp only [N]; rw [linearFun_apply]; omega⟩ =
        linearFun m c 2 ∧
      ∀ n (hn2 : 2 ≤ n), n < N →
        (finiteJacoGraph m c n).degree ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hn2⟩ <
          linearFun m c 2 := by
  intro N
  have hin2 : jacoInDeg m c 2 = 1 := jacoInDeg_two hm c
  have h0 : (finiteJacoGraph m c N).degree ⟨0, Nat.succ_pos _⟩ = linearFun m c 1 := by
    rw [finiteJacoGraph_degree_eq_linearFun_iff]
    dsimp only [N]
    rw [jacoInDeg_one, linearFun_apply, linearFun_apply]
    omega
  have h1 :
      (finiteJacoGraph m c N).degree ⟨1, by dsimp only [N]; rw [linearFun_apply]; omega⟩ =
        linearFun m c 2 := by
    rw [finiteJacoGraph_degree_eq_linearFun_iff]
    dsimp only [N]
    rw [hin2, linearFun_apply]
    omega
  refine ⟨h0, h1, fun n hn2 hnN ↦ ?_⟩
  rw [finiteJacoGraph_degree_eq]
  dsimp only [N] at hnN
  dsimp only
  have h11 : (1 : ℕ) + 1 = 2 := rfl
  rw [h11, hin2]
  rw [linearFun_apply] at hnN ⊢
  omega

/-- For `1 ≤ m` and `n < linearFun m c 2 + 1`, no two distinct vertices of `finiteJacoGraph m c n`
can both attain their linear target degrees. -/
theorem not_two_saturated_of_lt {m : ℕ} (hm : 1 ≤ m) (c n : ℕ)
    (hn : n < linearFun m c 2 + 1) (i j : Fin n) (hij : i ≠ j)
    (hi : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1))
    (hj : (finiteJacoGraph m c n).degree j = linearFun m c (j.1 + 1)) : False := by
  have hn2 : 2 ≤ n := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have := j.isLt; omega
    · have := i.isLt; omega
  have hlt := (smallest_two_saturated_order hm c).2.2 n hn2 hn
  have hle_or : ⟨1, by omega⟩ ≤ i ∨ ⟨1, by omega⟩ ≤ j := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hlt'
    · exact Or.inr (Fin.le_def.mpr (by dsimp only; omega))
    · exact Or.inl (Fin.le_def.mpr (by dsimp only; omega))
  rcases hle_or with hle | hle
  · have h1 := finiteJacoGraph_degree_eq_linearFun_of_le m c n hi hle
    exact (ne_of_lt hlt) h1
  · have h1 := finiteJacoGraph_degree_eq_linearFun_of_le m c n hj hle
    exact (ne_of_lt hlt) h1

/-- For `1 ≤ m`, if vertex `i` attains its linear target degree `linearFun m c (i.1 + 1)` in
`finiteJacoGraph m c n`, then its out-neighbor finset in `finiteJacoDigraph m c n` is nonempty. -/
theorem outNeighborFinset_nonempty_of_degree_eq {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (i : Fin n)
    (hdeg : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1)) :
    (Finset.univ.filter fun w ↦ (finiteJacoDigraph m c n).Adj i w).Nonempty := by
  rw [finiteJacoGraph_degree_eq_linearFun_iff] at hdeg
  have hin : jacoInDeg m c (i.1 + 1) ≤ i.1 := by
    simpa using jacoInDeg_le_sub_one m c (i.1 + 1)
  have hmul : i.1 + 1 ≤ m * (i.1 + 1) := Nat.le_mul_of_pos_left _ hm
  let B := linearFun m c (i.1 + 1) + (i.1 + 1) - jacoInDeg m c (i.1 + 1)
  have hB_lo : i.1 + 2 ≤ B := by
    dsimp only [B]
    rw [linearFun_apply]
    omega
  have hB_hi : B ≤ n := hdeg
  refine ⟨⟨B - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [finiteJacoDigraph_adj_iff]
  dsimp only [B] at hB_lo ⊢
  rw [linearFun_apply] at hB_lo ⊢
  omega

/-- For `1 ≤ m`, if vertex `i` attains `linearFun m c (i.1 + 1)`, then the largest out-neighbor
`p` of `i` in `finiteJacoDigraph m c n` satisfies
`p.1 + 1 = linearFun m c (i.1 + 1) + (i.1 + 1) - jacoInDeg m c (i.1 + 1)`. -/
theorem max_outNeighbor_add_one_eq {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (i : Fin n)
    (hdeg : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1))
    (hne : (Finset.univ.filter fun w ↦ (finiteJacoDigraph m c n).Adj i w).Nonempty) :
    ((Finset.univ.filter fun w ↦ (finiteJacoDigraph m c n).Adj i w).max' hne).1 + 1 =
      linearFun m c (i.1 + 1) + (i.1 + 1) - jacoInDeg m c (i.1 + 1) := by
  set S := Finset.univ.filter fun w ↦ (finiteJacoDigraph m c n).Adj i w
  set B := linearFun m c (i.1 + 1) + (i.1 + 1) - jacoInDeg m c (i.1 + 1)
  have hdeg' : B ≤ n := (finiteJacoGraph_degree_eq_linearFun_iff m c n i).mp hdeg
  have hin : jacoInDeg m c (i.1 + 1) ≤ i.1 := by
    simpa using jacoInDeg_le_sub_one m c (i.1 + 1)
  have hmul : i.1 + 1 ≤ m * (i.1 + 1) := Nat.le_mul_of_pos_left _ hm
  have hB_lo : i.1 + 2 ≤ B := by
    dsimp only [B]
    rw [linearFun_apply]
    omega
  let p : Fin n := ⟨B - 1, by omega⟩
  have hp_mem : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, finiteJacoDigraph_adj_iff]
    dsimp only [p, B]
    rw [linearFun_apply]
    omega
  have hp_max : S.max' hne = p := by
    refine le_antisymm (Finset.max'_le S hne p fun w hw ↦ ?_) (Finset.le_max' S p hp_mem)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, finiteJacoDigraph_adj_iff] at hw
    rw [Fin.le_def]
    dsimp only [p, B]
    rw [linearFun_apply]
    omega
  rw [hp_max]
  dsimp only [p]
  omega

/-- For `1 ≤ m`, if adjacent vertices `vᵢ` and `v_{i+1}` both attain their linear target degrees
in `finiteJacoGraph m c n`, then their out-neighbor finsets in `finiteJacoDigraph m c n` are
nonempty and their maximum out-neighbors `p₁` and `p₂` satisfy `p₁ ≤ p₂` and
`p₂.1 - p₁.1 ∈ {m, m + 1}`. -/
theorem prop39_max_outNeighbor_diff {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (i : Fin n)
    (hi : i.1 + 1 < n)
    (hdeg₁ : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1))
    (hdeg₂ : (finiteJacoGraph m c n).degree ⟨i.1 + 1, hi⟩ = linearFun m c (i.1 + 2)) :
    let i' : Fin n := ⟨i.1 + 1, hi⟩
    let S₁ := Finset.univ.filter fun w ↦ (finiteJacoDigraph m c n).Adj i w
    let S₂ := Finset.univ.filter fun w ↦ (finiteJacoDigraph m c n).Adj i' w
    ∃ (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      let p₁ := S₁.max' h₁
      let p₂ := S₂.max' h₂
      p₁.1 + 1 = linearFun m c (i.1 + 1) + (i.1 + 1) - jacoInDeg m c (i.1 + 1) ∧
        p₂.1 + 1 = linearFun m c (i'.1 + 1) + (i'.1 + 1) - jacoInDeg m c (i'.1 + 1) ∧
        p₁ ≤ p₂ ∧ (p₂.1 - p₁.1 = m ∨ p₂.1 - p₁.1 = m + 1) := by
  intro i' S₁ S₂
  have h₁ : S₁.Nonempty := outNeighborFinset_nonempty_of_degree_eq hm c n i hdeg₁
  have h₂ : S₂.Nonempty := outNeighborFinset_nonempty_of_degree_eq hm c n i' hdeg₂
  refine ⟨h₁, h₂, ?_⟩
  intro p₁ p₂
  have hp₁ : p₁.1 + 1 = linearFun m c (i.1 + 1) + (i.1 + 1) - jacoInDeg m c (i.1 + 1) :=
    max_outNeighbor_add_one_eq hm c n i hdeg₁ h₁
  have hp₂ : p₂.1 + 1 = linearFun m c (i'.1 + 1) + (i'.1 + 1) - jacoInDeg m c (i'.1 + 1) :=
    max_outNeighbor_add_one_eq hm c n i' hdeg₂ h₂
  have hin₁ : jacoInDeg m c (i.1 + 1) ≤ i.1 := by
    simpa using jacoInDeg_le_sub_one m c (i.1 + 1)
  have hin₂ : jacoInDeg m c (i.1 + 2) ≤ i.1 + 1 := by
    simpa using jacoInDeg_le_sub_one m c (i.1 + 2)
  have hmul₁ : i.1 + 1 ≤ m * (i.1 + 1) := Nat.le_mul_of_pos_left _ hm
  have hmul₂ : i.1 + 2 ≤ m * (i.1 + 2) := Nat.le_mul_of_pos_left _ hm
  have hstep : jacoInDeg m c (i.1 + 2) = jacoInDeg m c (i.1 + 1) ∨
      jacoInDeg m c (i.1 + 2) = jacoInDeg m c (i.1 + 1) + 1 :=
    jacoInDeg_succ_eq_or_eq_add_one hm c (i.1 + 1)
  have hi'1 : i'.1 + 1 = i.1 + 2 := rfl
  have hlin₁ : linearFun m c (i.1 + 1) = m * (i.1 + 1) + c := linearFun_apply m c (i.1 + 1)
  have hlin₂ : linearFun m c (i'.1 + 1) = m * (i.1 + 1) + m + c := by
    rw [hi'1, linearFun_apply, Nat.mul_succ]
  rw [hi'1, hlin₂] at hp₂
  rw [hlin₁] at hp₁
  rcases hstep with h | h
  · rw [hi'1, h] at hp₂
    refine ⟨by rw [hlin₁]; exact hp₁, by rw [hi'1, hlin₂, h]; exact hp₂,
      Fin.le_def.mpr (by omega), Or.inr (by omega)⟩
  · rw [hi'1, h] at hp₂
    refine ⟨by rw [hlin₁]; exact hp₁, by rw [hi'1, hlin₂, h]; exact hp₂,
      Fin.le_def.mpr (by omega), Or.inl (by omega)⟩

end RecoveryAndProp39

section FRelatedAndZeroSlope

/-- Two linear parameter pairs `(m₁, c₁)` and `(m₂, c₂)` are `f`-related when
`m₁ + c₁ = m₂ + c₂` (equivalently `linearFun m₁ c₁ 1 = linearFun m₂ c₂ 1`). -/
def IsFRelated (m₁ c₁ m₂ c₂ : ℕ) : Prop := m₁ + c₁ = m₂ + c₂

/-- Definitional unfolding of `IsFRelated`. -/
lemma isFRelated_def (m₁ c₁ m₂ c₂ : ℕ) : IsFRelated m₁ c₁ m₂ c₂ ↔ m₁ + c₁ = m₂ + c₂ := .rfl

/-- Characterization of `IsFRelated`. -/
@[simp, grind =] theorem isFRelated_iff (m₁ c₁ m₂ c₂ : ℕ) :
    IsFRelated m₁ c₁ m₂ c₂ ↔ m₁ + c₁ = m₂ + c₂ := .rfl

/-- There are `k + 1` non-negative pairs `(m, c)` with `m + c = k`. -/
theorem card_fRelated_pairs (k : ℕ) :
    #((Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter
        fun p ↦ p.1.1 + p.2.1 = k) = k + 1 := by
  have hcard := Finset.card_bij
    (s := (Finset.univ : Finset (Fin (k + 1))))
    (t := (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter
      fun p ↦ p.1.1 + p.2.1 = k)
    (fun a _ ↦ (a, ⟨k - a.1, by omega⟩))
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    (fun a₁ _ a₂ _ heq ↦ by simpa using congrArg Prod.fst heq)
    (fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      refine ⟨p.1, Finset.mem_univ _, ?_⟩
      ext <;> simp [← hp.2])
  simpa using hcard.symm

/-- For `m = 0, c = 0`, `finiteJacoDigraph 0 0 n` is the empty digraph `⊥`. -/
theorem finiteJacoDigraph_zero_zero (n : ℕ) : finiteJacoDigraph 0 0 n = ⊥ := by
  ext u v
  rw [finiteJacoDigraph_adj_iff]
  simp only [zero_mul, zero_add]
  have hle : u.1 + 1 - jacoInDeg 0 0 (u.1 + 1) ≤ u.1 + 1 := Nat.sub_le _ _
  constructor
  · rintro ⟨hlt, hbound⟩
    omega
  · intro hbot
    exact False.elim hbot

/-- For `m = 0, c = 0`, `finiteJacoGraph 0 0 n` is the edgeless graph `⊥`. -/
theorem finiteJacoGraph_zero_zero (n : ℕ) : finiteJacoGraph 0 0 n = ⊥ := by
  ext u v
  rw [finiteJacoGraph_adj, finiteJacoDigraph_zero_zero]
  simp [Digraph.bot_adj]

private theorem div_lt_succ_iff (a q d : ℕ) (hd : 0 < d) :
    a < (q + 1) * d ↔ a / d ≤ q := by
  have hmod : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hlt : a % d < d := Nat.mod_lt a hd
  constructor
  · intro h
    by_contra hnot
    have hge : q + 1 ≤ a / d := Nat.lt_of_not_le hnot
    have hmul : (q + 1) * d ≤ d * (a / d) := by
      rw [Nat.mul_comm (q + 1) d]
      exact Nat.mul_le_mul_left d hge
    omega
  · intro hle
    have hmul : d * (a / d) ≤ d * q := Nat.mul_le_mul_left d hle
    rw [Nat.mul_comm (q + 1) d, Nat.mul_add, Nat.mul_one]
    omega

private theorem le_div_iff_mul_le (q a d : ℕ) (hd : 0 < d) :
    q ≤ a / d ↔ q * d ≤ a := by
  have hmod : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have hlt : a % d < d := Nat.mod_lt a hd
  constructor
  · intro h
    have hmul : d * q ≤ d * (a / d) := Nat.mul_le_mul_left d h
    rw [Nat.mul_comm q d]
    omega
  · intro h
    by_contra hnot
    have hlt' : a / d + 1 ≤ q := Nat.lt_of_not_le hnot
    have hmul : d * (a / d + 1) ≤ d * q := Nat.mul_le_mul_left d hlt'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.mul_comm q d] at h
    omega

/-- Exact in-degree formula when `m = 0` and `1 ≤ k`: for every `1 ≤ r`,
`jacoInDeg 0 k r = (r - 1) % (k + 1)`. -/
theorem jacoInDeg_zero_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ {r : ℕ}, 1 ≤ r → jacoInDeg 0 k r = (r - 1) % (k + 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro hr
      rcases eq_or_lt_of_le hr with rfl | hr2
      · rw [jacoInDeg_one, Nat.sub_self, Nat.zero_mod]
      · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
        rw [jacoInDeg_succ_eq_card_filter]
        set q := n / (k + 1)
        have hd : 0 < k + 1 := by omega
        have hset :
            {t ∈ Finset.Ico 1 (n + 1) | n + 1 ≤ 0 * t + k + t - jacoInDeg 0 k t} =
              Finset.Ico (q * (k + 1) + 1) (n + 1) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_Ico, zero_mul, zero_add]
          constructor
          · rintro ⟨⟨ht1, htn⟩, hbound⟩
            have hih : jacoInDeg 0 k t = (t - 1) % (k + 1) := ih t (by omega) ht1
            rw [hih] at hbound
            have hmod : (t - 1) / (k + 1) * (k + 1) + (t - 1) % (k + 1) = t - 1 :=
              Nat.div_add_mod' (t - 1) (k + 1)
            have hreach : k + t - (t - 1) % (k + 1) = ((t - 1) / (k + 1) + 1) * (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
            rw [hreach] at hbound
            have hn_lt : n < ((t - 1) / (k + 1) + 1) * (k + 1) := by omega
            have hq_le : q ≤ (t - 1) / (k + 1) :=
              (div_lt_succ_iff n ((t - 1) / (k + 1)) (k + 1) hd).mp hn_lt
            have hmul : q * (k + 1) ≤ t - 1 := (le_div_iff_mul_le q (t - 1) (k + 1) hd).mp hq_le
            exact ⟨by omega, htn⟩
          · rintro ⟨htlo, htn⟩
            have ht1 : 1 ≤ t := by omega
            have hih : jacoInDeg 0 k t = (t - 1) % (k + 1) := ih t (by omega) ht1
            rw [hih]
            have hmod : (t - 1) / (k + 1) * (k + 1) + (t - 1) % (k + 1) = t - 1 :=
              Nat.div_add_mod' (t - 1) (k + 1)
            have hreach : k + t - (t - 1) % (k + 1) = ((t - 1) / (k + 1) + 1) * (k + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
            have hq_le : q ≤ (t - 1) / (k + 1) :=
              (le_div_iff_mul_le q (t - 1) (k + 1) hd).mpr (by omega)
            have hn_lt : n < (q + 1) * (k + 1) :=
              (div_lt_succ_iff n q (k + 1) hd).mpr le_rfl
            have hmul_le : (q + 1) * (k + 1) ≤ ((t - 1) / (k + 1) + 1) * (k + 1) :=
              Nat.mul_le_mul_right (k + 1) (Nat.add_le_add_right hq_le 1)
            exact ⟨⟨ht1, htn⟩, by omega⟩
        rw [hset, Nat.card_Ico]
        have hmod : q * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        rw [Nat.add_sub_cancel, Nat.succ_sub_succ]
        omega

/-- Directed adjacency characterization for `m = 0, 1 ≤ k`: `(u, v)` is an arc iff `u < v` and
`u` and `v` lie in the same `(k + 1)`-block (`u.1 / (k + 1) = v.1 / (k + 1)`). -/
theorem finiteJacoDigraph_zero_adj_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (u v : Fin n) :
    (finiteJacoDigraph 0 k n).Adj u v ↔ u.1 < v.1 ∧ u.1 / (k + 1) = v.1 / (k + 1) := by
  rw [finiteJacoDigraph_adj_iff, jacoInDeg_zero_pos hk (Nat.succ_pos u.1)]
  simp only [zero_mul, zero_add, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hd : 0 < k + 1 := Nat.succ_pos k
  have hmod : u.1 / (k + 1) * (k + 1) + u.1 % (k + 1) = u.1 := Nat.div_add_mod' u.1 (k + 1)
  have hreach : k + (u.1 + 1) - u.1 % (k + 1) = (u.1 / (k + 1) + 1) * (k + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hreach]
  constructor
  · rintro ⟨hlt, hle⟩
    have hv_lt : v.1 < (u.1 / (k + 1) + 1) * (k + 1) := by omega
    have hdiv1 : v.1 / (k + 1) ≤ u.1 / (k + 1) :=
      (div_lt_succ_iff v.1 (u.1 / (k + 1)) (k + 1) hd).mp hv_lt
    have hdiv2 : u.1 / (k + 1) ≤ v.1 / (k + 1) := Nat.div_le_div_right hlt.le
    exact ⟨hlt, le_antisymm hdiv2 hdiv1⟩
  · rintro ⟨hlt, heq⟩
    have hv_lt : v.1 < (u.1 / (k + 1) + 1) * (k + 1) :=
      (div_lt_succ_iff v.1 (u.1 / (k + 1)) (k + 1) hd).mpr heq.symm.le
    exact ⟨hlt, by omega⟩

/-- Undirected adjacency characterization for `m = 0, 1 ≤ k`: `u` and `v` are adjacent iff
`u ≠ v` and `u.1 / (k + 1) = v.1 / (k + 1)`. -/
theorem finiteJacoGraph_zero_adj_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (u v : Fin n) :
    (finiteJacoGraph 0 k n).Adj u v ↔ u ≠ v ∧ u.1 / (k + 1) = v.1 / (k + 1) := by
  rw [finiteJacoGraph_adj, finiteJacoDigraph_zero_adj_iff hk, finiteJacoDigraph_zero_adj_iff hk]
  constructor
  · rintro (⟨hlt, heq⟩ | ⟨hlt, heq⟩)
    · exact ⟨Fin.ne_of_lt hlt, heq⟩
    · exact ⟨(Fin.ne_of_lt hlt).symm, heq.symm⟩
  · rintro ⟨hne, heq⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Or.inl ⟨hlt, heq⟩
    · exact Or.inr ⟨hlt, heq.symm⟩

/-- Explicit disjoint union of `n / (k + 1)` cliques of size `k + 1` and one remainder clique of
size `n % (k + 1)`. -/
def cliqueQuotGraph (k n : ℕ) :
    SimpleGraph (Fin (n / (k + 1)) × Fin (k + 1) ⊕ Fin (n % (k + 1))) where
  Adj u v :=
    match u, v with
    | .inl p₁, .inl p₂ => p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2
    | .inr r₁, .inr r₂ => r₁ ≠ r₂
    | _, _ => False
  symm := ⟨by
    rintro (p₁ | r₁) (p₂ | r₂) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (p | r) h
    · exact h.2 rfl
    · exact h rfl⟩

/-- Definitional unfolding of `cliqueQuotGraph`. -/
lemma cliqueQuotGraph_def (k n : ℕ) :
    cliqueQuotGraph k n =
      { Adj := fun u v ↦
          match u, v with
          | .inl p₁, .inl p₂ => p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2
          | .inr r₁, .inr r₂ => r₁ ≠ r₂
          | _, _ => False
        symm := ⟨by
          rintro (p₁ | r₁) (p₂ | r₂) h
          · exact ⟨h.1.symm, h.2.symm⟩
          · exact h
          · exact h
          · exact h.symm⟩
        loopless := ⟨by
          rintro (p | r) h
          · exact h.2 rfl
          · exact h rfl⟩ } := rfl

/-- Adjacency characterization for `cliqueQuotGraph`. -/
@[simp] theorem cliqueQuotGraph_adj (k n : ℕ)
    (u v : Fin (n / (k + 1)) × Fin (k + 1) ⊕ Fin (n % (k + 1))) :
    (cliqueQuotGraph k n).Adj u v ↔
      match u, v with
      | .inl p₁, .inl p₂ => p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2
      | .inr r₁, .inr r₂ => r₁ ≠ r₂
      | _, _ => False :=
  .rfl

/-- Decidability of adjacency in `cliqueQuotGraph k n`. -/
instance instDecidableRelCliqueQuotGraphAdj (k n : ℕ) :
    DecidableRel (cliqueQuotGraph k n).Adj
  | .inl p₁, .inl p₂ => inferInstanceAs (Decidable (p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2))
  | .inr r₁, .inr r₂ => inferInstanceAs (Decidable (r₁ ≠ r₂))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

private theorem inl_val_lt (k n : ℕ) (q : Fin (n / (k + 1))) (r : Fin (k + 1)) :
    q.1 * (k + 1) + r.1 < n := by
  have hq : q.1 + 1 ≤ n / (k + 1) := q.isLt
  have hmul : (q.1 + 1) * (k + 1) ≤ (n / (k + 1)) * (k + 1) :=
    Nat.mul_le_mul_right (k + 1) hq
  have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hr : r.1 < k + 1 := r.isLt
  omega

/-- Canonical graph isomorphism between `finiteJacoGraph 0 k n` (`1 ≤ k`) and
`cliqueQuotGraph k n`. -/
def finiteJacoGraph_zero_iso_cliqueQuotGraph {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    finiteJacoGraph 0 k n ≃g cliqueQuotGraph k n where
  toFun v :=
    if h : v.1 / (k + 1) < n / (k + 1) then
      .inl (⟨v.1 / (k + 1), h⟩, ⟨v.1 % (k + 1), Nat.mod_lt v.1 (Nat.succ_pos k)⟩)
    else
      .inr ⟨v.1 - (n / (k + 1)) * (k + 1), by
        have hv_le : v.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right v.isLt.le
        have hdiv : v.1 / (k + 1) = n / (k + 1) := by omega
        have hmod_v : v.1 / (k + 1) * (k + 1) + v.1 % (k + 1) = v.1 :=
          Nat.div_add_mod' v.1 (k + 1)
        have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        rw [hdiv] at hmod_v
        have hlt := v.isLt
        omega⟩
  invFun
    | .inl (q, r) => ⟨q.1 * (k + 1) + r.1, by
        have hq : q.1 + 1 ≤ n / (k + 1) := q.isLt
        have hmul : (q.1 + 1) * (k + 1) ≤ (n / (k + 1)) * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) hq
        have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hr : r.1 < k + 1 := r.isLt
        omega⟩
    | .inr r => ⟨(n / (k + 1)) * (k + 1) + r.1, by
        have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        have hr : r.1 < n % (k + 1) := r.isLt
        omega⟩
  left_inv v := by
    dsimp only
    split_ifs with h
    · ext
      exact Nat.div_add_mod' v.1 (k + 1)
    · have hv_le : v.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right v.isLt.le
      have hdiv : v.1 / (k + 1) = n / (k + 1) := by omega
      have hmod_v : v.1 / (k + 1) * (k + 1) + v.1 % (k + 1) = v.1 :=
        Nat.div_add_mod' v.1 (k + 1)
      rw [hdiv] at hmod_v
      ext
      dsimp only
      omega
  right_inv x := by
    cases x with
    | inl p =>
        rcases p with ⟨q, r⟩
        have hdiv : (q.1 * (k + 1) + r.1) / (k + 1) = q.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
            Nat.div_eq_of_lt r.isLt, Nat.zero_add]
        have hmod : (q.1 * (k + 1) + r.1) % (k + 1) = r.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        dsimp only
        split_ifs with hlt
        · exact congrArg Sum.inl (Prod.ext (Fin.ext hdiv) (Fin.ext hmod))
        · exfalso
          exact hlt (by rw [hdiv]; exact q.isLt)
    | inr r =>
        have hdiv : ((n / (k + 1)) * (k + 1) + r.1) / (k + 1) = n / (k + 1) := by
          have hr : r.1 < k + 1 := r.isLt.trans_le (Nat.mod_lt n (Nat.succ_pos k)).le
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
            Nat.div_eq_of_lt hr, Nat.zero_add]
        dsimp only
        split_ifs with hlt
        · exfalso
          rw [hdiv] at hlt
          exact Nat.lt_irrefl _ hlt
        · exact congrArg Sum.inr (Fin.ext (by simp))
  map_rel_iff' {u v} := by
    rw [finiteJacoGraph_zero_adj_iff hk]
    simp only [Equiv.coe_fn_mk]
    have hmod_u : u.1 / (k + 1) * (k + 1) + u.1 % (k + 1) = u.1 := Nat.div_add_mod' u.1 (k + 1)
    have hmod_v : v.1 / (k + 1) * (k + 1) + v.1 % (k + 1) = v.1 := Nat.div_add_mod' v.1 (k + 1)
    split_ifs with hu hv
    · simp only [cliqueQuotGraph_adj]
      constructor
      · rintro ⟨hq, hr⟩
        refine ⟨fun heq ↦ hr (Fin.ext (by subst heq; rfl)), by simpa using congrArg Fin.val hq⟩
      · rintro ⟨hne, hdiv⟩
        refine ⟨Fin.ext hdiv, fun hr ↦ hne (Fin.ext ?_)⟩
        have hrem : u.1 % (k + 1) = v.1 % (k + 1) := by simpa using congrArg Fin.val hr
        rw [hdiv] at hmod_u
        omega
    · have hv_le : v.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right v.isLt.le
      have hv_eq : v.1 / (k + 1) = n / (k + 1) := by omega
      simp only [cliqueQuotGraph_adj, false_iff, not_and]
      intro _
      omega
    · have hu_le : u.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right u.isLt.le
      have hu_eq : u.1 / (k + 1) = n / (k + 1) := by omega
      simp only [cliqueQuotGraph_adj, false_iff, not_and]
      intro _
      omega
    · have hu_le : u.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right u.isLt.le
      have hv_le : v.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right v.isLt.le
      have hu_eq : u.1 / (k + 1) = n / (k + 1) := by omega
      have hv_eq : v.1 / (k + 1) = n / (k + 1) := by omega
      simp only [cliqueQuotGraph_adj]
      constructor
      · intro hr
        refine ⟨fun heq ↦ hr (Fin.ext (by subst heq; rfl)), by omega⟩
      · rintro ⟨hne, _⟩ hr
        apply hne
        ext
        have hsub : u.1 - (n / (k + 1)) * (k + 1) = v.1 - (n / (k + 1)) * (k + 1) := by
          simpa using congrArg Fin.val hr
        rw [hu_eq] at hmod_u
        rw [hv_eq] at hmod_v
        omega

/-- Evaluation of `finiteJacoGraph_zero_iso_cliqueQuotGraph` in the full-clique prefix. -/
@[simp] theorem finiteJacoGraph_zero_iso_cliqueQuotGraph_apply_of_lt {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (v : Fin n) (h : v.1 / (k + 1) < n / (k + 1)) :
    finiteJacoGraph_zero_iso_cliqueQuotGraph hk n v =
      .inl (⟨v.1 / (k + 1), h⟩, ⟨v.1 % (k + 1), Nat.mod_lt v.1 (Nat.succ_pos k)⟩) :=
  dite_eq_left h

/-- Evaluation of `finiteJacoGraph_zero_iso_cliqueQuotGraph` in the trailing clique. -/
@[simp] theorem finiteJacoGraph_zero_iso_cliqueQuotGraph_apply_of_not_lt {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (v : Fin n) (h : ¬ v.1 / (k + 1) < n / (k + 1)) :
    finiteJacoGraph_zero_iso_cliqueQuotGraph hk n v =
      .inr ⟨v.1 - (n / (k + 1)) * (k + 1), by
        have hv_le : v.1 / (k + 1) ≤ n / (k + 1) := Nat.div_le_div_right v.isLt.le
        have hdiv : v.1 / (k + 1) = n / (k + 1) := by omega
        have hmod_v : v.1 / (k + 1) * (k + 1) + v.1 % (k + 1) = v.1 :=
          Nat.div_add_mod' v.1 (k + 1)
        have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        rw [hdiv] at hmod_v
        omega⟩ :=
  dite_eq_right h

/-- Evaluation of `(finiteJacoGraph_zero_iso_cliqueQuotGraph hk n).symm` on a full-clique vertex.
-/
@[simp] theorem finiteJacoGraph_zero_iso_cliqueQuotGraph_symm_apply_inl {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (q : Fin (n / (k + 1))) (r : Fin (k + 1)) :
    (finiteJacoGraph_zero_iso_cliqueQuotGraph hk n).symm (.inl (q, r)) =
      ⟨q.1 * (k + 1) + r.1, by
        have hq : q.1 + 1 ≤ n / (k + 1) := q.isLt
        have hmul : (q.1 + 1) * (k + 1) ≤ (n / (k + 1)) * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) hq
        have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hr : r.1 < k + 1 := r.isLt
        omega⟩ :=
  rfl

/-- Evaluation of `(finiteJacoGraph_zero_iso_cliqueQuotGraph hk n).symm` on a trailing-clique
vertex. -/
@[simp] theorem finiteJacoGraph_zero_iso_cliqueQuotGraph_symm_apply_inr {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) (r : Fin (n % (k + 1))) :
    (finiteJacoGraph_zero_iso_cliqueQuotGraph hk n).symm (.inr r) =
      ⟨(n / (k + 1)) * (k + 1) + r.1, by
        have hmod_n : n / (k + 1) * (k + 1) + n % (k + 1) = n := Nat.div_add_mod' n (k + 1)
        have hr : r.1 < n % (k + 1) := r.isLt
        omega⟩ :=
  rfl

private theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel]
      rcases m with _ | m'
      · rfl
      · have hsub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
        rw [Nat.mul_add, ih, hsub]
        ring

private theorem cliqueQuotGraph_degree_inl (k n : ℕ) (q : Fin (n / (k + 1))) (r : Fin (k + 1)) :
    (cliqueQuotGraph k n).degree (.inl (q, r)) = k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij := Finset.card_bij
    (s := (Finset.univ.erase r : Finset (Fin (k + 1))))
    (t := (cliqueQuotGraph k n).neighborFinset (.inl (q, r)))
    (fun r' _ ↦ .inl (q, r'))
    (fun r' hr' ↦ by
      rw [SimpleGraph.mem_neighborFinset, cliqueQuotGraph_adj]
      exact ⟨rfl, (Finset.mem_erase.mp hr').1.symm⟩)
    (fun r₁ _ r₂ _ heq ↦ by simpa using heq)
    (fun x hx ↦ by
      rw [SimpleGraph.mem_neighborFinset, cliqueQuotGraph_adj] at hx
      rcases x with ⟨q', r'⟩ | r'
      · rcases hx with ⟨rfl, hne⟩
        exact ⟨r', Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩
      · exact False.elim hx)
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
  omega

private theorem cliqueQuotGraph_degree_inr (k n : ℕ) (r : Fin (n % (k + 1))) :
    (cliqueQuotGraph k n).degree (.inr r) = n % (k + 1) - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbij := Finset.card_bij
    (s := (Finset.univ.erase r : Finset (Fin (n % (k + 1)))))
    (t := (cliqueQuotGraph k n).neighborFinset (.inr r))
    (fun r' _ ↦ .inr r')
    (fun r' hr' ↦ by
      rw [SimpleGraph.mem_neighborFinset, cliqueQuotGraph_adj]
      exact (Finset.mem_erase.mp hr').1.symm)
    (fun r₁ _ r₂ _ heq ↦ by simpa using heq)
    (fun x hx ↦ by
      rw [SimpleGraph.mem_neighborFinset, cliqueQuotGraph_adj] at hx
      rcases x with ⟨q', r'⟩ | r'
      · exact False.elim hx
      · exact ⟨r', Finset.mem_erase.mpr ⟨hx.symm, Finset.mem_univ _⟩, rfl⟩)
  rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]

/-- Exact edge count of `finiteJacoGraph 0 k n` for `1 ≤ k`:
`#(finiteJacoGraph 0 k n).edgeFinset = (n / (k + 1)) * (k + 1).choose 2 + (n % (k + 1)).choose 2`.
-/
theorem finiteJacoGraph_zero_card_edgeFinset {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    #(finiteJacoGraph 0 k n).edgeFinset =
      (n / (k + 1)) * (k + 1).choose 2 + (n % (k + 1)).choose 2 := by
  let φ := finiteJacoGraph_zero_iso_cliqueQuotGraph hk n
  have hcard_edge :
      #(finiteJacoGraph 0 k n).edgeFinset = #(cliqueQuotGraph k n).edgeFinset := by
    rw [SimpleGraph.edgeFinset_card, SimpleGraph.edgeFinset_card]
    exact Fintype.card_congr φ.mapEdgeSet
  have hsum := (cliqueQuotGraph k n).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum
  have hleft :
      (∑ q : Fin (n / (k + 1)), ∑ r : Fin (k + 1),
          (cliqueQuotGraph k n).degree (.inl (q, r))) =
        (n / (k + 1)) * ((k + 1) * k) := by
    simp [cliqueQuotGraph_degree_inl]
  have hright :
      (∑ r : Fin (n % (k + 1)), (cliqueQuotGraph k n).degree (.inr r)) =
        (n % (k + 1)) * (n % (k + 1) - 1) := by
    simp [cliqueQuotGraph_degree_inr]
  rw [hleft, hright] at hsum
  have hchoose₁ : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa using two_mul_choose_two (k + 1)
  have hchoose₂ : 2 * (n % (k + 1)).choose 2 = (n % (k + 1)) * (n % (k + 1) - 1) :=
    two_mul_choose_two (n % (k + 1))
  have h2 :
      2 * #(cliqueQuotGraph k n).edgeFinset =
        2 * ((n / (k + 1)) * (k + 1).choose 2 + (n % (k + 1)).choose 2) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (n / (k + 1)), Nat.mul_assoc, hchoose₁,
      hchoose₂]
    omega
  exact hcard_edge.trans (Nat.mul_left_cancel (by decide : 0 < 2) h2)

end FRelatedAndZeroSlope

section Illustration3AndUniqueness

private def illustration3Equiv :
    (Fin (15 / 4) × Fin 4 ⊕ Fin (15 % 4)) ≃
      (Fin 4 ⊕ Fin 4) ⊕ (Fin 4 ⊕ Fin 3) where
  toFun
    | .inl (⟨0, _⟩, r) => .inl (.inl r)
    | .inl (⟨1, _⟩, r) => .inl (.inr r)
    | .inl (⟨2, _⟩, r) => .inr (.inl r)
    | .inr r => .inr (.inr r)
  invFun
    | .inl (.inl r) => .inl (⟨0, by decide⟩, r)
    | .inl (.inr r) => .inl (⟨1, by decide⟩, r)
    | .inr (.inl r) => .inl (⟨2, by decide⟩, r)
    | .inr (.inr r) => .inr r
  left_inv x := by
    rcases x with ⟨⟨q, hq⟩, r⟩ | r
    · interval_cases q <;> rfl
    · rfl
  right_inv y := by
    rcases y with (r | r) | (r | r) <;> rfl

/-- `finiteJacoGraph 0 3 15` (`m = 0, c = 3, n = 15`) is isomorphic to the disjoint union
`K_4 ⊔ K_4 ⊔ K_4 ⊔ K_3`. -/
theorem illustration3_iso :
    Nonempty
      (finiteJacoGraph 0 3 15 ≃g
        ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) ⊕g
          ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 3)))) := by
  let ψ :
      cliqueQuotGraph 3 15 ≃g
        ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))) ⊕g
          ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 3))) :=
    { toEquiv := illustration3Equiv
      map_rel_iff' := by
        intro u v
        rcases u with ⟨⟨q₁, hq₁⟩, r₁⟩ | r₁ <;>
          rcases v with ⟨⟨q₂, hq₂⟩, r₂⟩ | r₂
        · interval_cases q₁ <;> interval_cases q₂ <;> simp [illustration3Equiv]
        · interval_cases q₁ <;> simp [illustration3Equiv]
        · interval_cases q₂ <;> simp [illustration3Equiv]
        · simp [illustration3Equiv] }
  exact ⟨(finiteJacoGraph_zero_iso_cliqueQuotGraph (by decide : 1 ≤ 3) 15).trans ψ⟩

/-- The finite Jaco graph `finiteJacoGraph 0 3 15` has `21` edges. -/
theorem illustration3_card_edgeFinset : #(finiteJacoGraph 0 3 15).edgeFinset = 21 := by
  rw [finiteJacoGraph_zero_card_edgeFinset (by decide : 1 ≤ 3) 15]
  decide

/-- Complete-graph characterization: `finiteJacoGraph m c n = ⊤` if and only if
`n ≤ m + c + 1`. -/
theorem finiteJacoGraph_eq_top_iff (m c n : ℕ) :
    finiteJacoGraph m c n = ⊤ ↔ n ≤ m + c + 1 := by
  refine ⟨fun htop ↦ ?_, finiteJacoGraph_eq_top_of_le m c n⟩
  by_contra hlt
  have hgt : m + c + 2 ≤ n := Nat.lt_of_not_le hlt
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨m + c + 1, by omega⟩
  have hne : u ≠ v := Fin.ne_of_lt (by simp [Fin.lt_def, u, v])
  have hadj : (finiteJacoGraph m c n).Adj u v := by
    rw [htop]
    exact hne
  rw [finiteJacoGraph_adj_iff_lt m c n (by simp [Fin.lt_def, u, v]),
    finiteJacoDigraph_adj_iff] at hadj
  simp only [u, v, Nat.zero_add, mul_one, jacoInDeg_one] at hadj
  omega

/-- Every `f`-related linear parameter pair `(m', c')` to `(m, c)` yields the complete graph
`⊤` on `Fin n` whenever `n ≤ m + c + 1`. -/
theorem finiteJacoGraph_eq_top_of_isFRelated {m c m' c' n : ℕ} (hrel : IsFRelated m' c' m c)
    (hn : n ≤ m + c + 1) : finiteJacoGraph m' c' n = ⊤ :=
  finiteJacoGraph_eq_top_of_le m' c' n (by rw [(isFRelated_iff m' c' m c).mp hrel]; exact hn)

/-- For `1 ≤ m`, every finite linear Jaco graph `finiteJacoGraph m c n` is preconnected. -/
theorem finiteJacoGraph_preconnected_of_pos {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) :
    (finiteJacoGraph m c n).Preconnected := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro u
    exact Fin.elim0 u
  · have hsucc : ∀ k (hk : k + 1 < n),
        (finiteJacoGraph m c n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      intro k hk
      rw [finiteJacoGraph_adj_iff_lt m c n (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)),
        finiteJacoDigraph_adj_iff]
      dsimp only
      refine ⟨Nat.lt_succ_self k, ?_⟩
      have hin := jacoInDeg_le_sub_one m c (k + 1)
      have hmul : k + 1 ≤ m * (k + 1) := Nat.le_mul_of_pos_left _ hm
      omega
    have hfrom0 : ∀ k (hk : k < n),
        (finiteJacoGraph m c n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
          intro _
          exact SimpleGraph.Reachable.rfl
      | succ k ih =>
          intro hk
          exact (ih (by omega)).trans (hsucc k hk).reachable
    intro u v
    exact (hfrom0 u.1 u.isLt).symm.trans (hfrom0 v.1 v.isLt)

/-- For `1 ≤ m` and `1 ≤ n`, `finiteJacoGraph m c n` is connected. -/
theorem finiteJacoGraph_connected_of_pos {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (finiteJacoGraph m c n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨finiteJacoGraph_preconnected_of_pos hm c n⟩

private theorem zero_reachable_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (u v : Fin n) :
    (finiteJacoGraph 0 k n).Reachable u v ↔ u.1 / (k + 1) = v.1 / (k + 1) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
        have h1 : a.1 / (k + 1) = b.1 / (k + 1) :=
          ((finiteJacoGraph_zero_adj_iff hk n a b).mp hab).2
        exact h1.trans ih
  · intro heq
    by_cases huv : u = v
    · rw [huv]
    · exact ((finiteJacoGraph_zero_adj_iff hk n u v).mpr ⟨huv, heq⟩).reachable

private theorem zero_supp_ncard_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (u : Fin n) :
    ((finiteJacoGraph 0 k n).connectedComponentMk u).supp.ncard ≤ k + 1 := by
  classical
  set S := ((finiteJacoGraph 0 k n).connectedComponentMk u).supp
  let f : S → Fin (k + 1) := fun v ↦ ⟨v.1.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hf : Function.Injective f := by
    intro v₁ v₂ heq
    have h1 : v₁.1.1 / (k + 1) = u.1 / (k + 1) := by
      have hm1 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v₁.2
      rw [SimpleGraph.ConnectedComponent.eq, zero_reachable_iff hk] at hm1
      exact hm1
    have h2 : v₂.1.1 / (k + 1) = u.1 / (k + 1) := by
      have hm2 := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v₂.2
      rw [SimpleGraph.ConnectedComponent.eq, zero_reachable_iff hk] at hm2
      exact hm2
    have hrem : v₁.1.1 % (k + 1) = v₂.1.1 % (k + 1) := congrArg Fin.val heq
    have hmod1 : v₁.1.1 / (k + 1) * (k + 1) + v₁.1.1 % (k + 1) = v₁.1.1 :=
      Nat.div_add_mod' v₁.1.1 (k + 1)
    have hmod2 : v₂.1.1 / (k + 1) * (k + 1) + v₂.1.1 % (k + 1) = v₂.1.1 :=
      Nat.div_add_mod' v₂.1.1 (k + 1)
    rw [h1] at hmod1
    rw [h2] at hmod2
    exact Subtype.ext (Fin.ext (by omega))
  rw [← Set.fintypeCard_eq_ncard]
  exact (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin (k + 1))

private theorem zero_supp_ncard_eq_of_lt {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (u : Fin n)
    (hu : u.1 / (k + 1) < n / (k + 1)) :
    ((finiteJacoGraph 0 k n).connectedComponentMk u).supp.ncard = k + 1 := by
  classical
  set S := ((finiteJacoGraph 0 k n).connectedComponentMk u).supp
  let q : Fin (n / (k + 1)) := ⟨u.1 / (k + 1), hu⟩
  let g : Fin (k + 1) ≃ S :=
    { toFun := fun r ↦
        ⟨⟨q.1 * (k + 1) + r.1, inl_val_lt k n q r⟩, by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.eq, zero_reachable_iff hk]
          dsimp only [q]
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos k),
            Nat.div_eq_of_lt r.isLt, Nat.zero_add]⟩
      invFun := fun v ↦ ⟨v.1.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      left_inv := fun r ↦ by
        ext
        dsimp only
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun v ↦ by
        have hv : v.1.1 / (k + 1) = u.1 / (k + 1) := by
          have hm := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp v.2
          rw [SimpleGraph.ConnectedComponent.eq, zero_reachable_iff hk] at hm
          exact hm
        have hmod : v.1.1 / (k + 1) * (k + 1) + v.1.1 % (k + 1) = v.1.1 :=
          Nat.div_add_mod' v.1.1 (k + 1)
        rw [hv] at hmod
        exact Subtype.ext (Fin.ext (by dsimp only [q]; omega)) }
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_fin (k + 1)]
  exact (Fintype.card_congr g).symm

/-- Parameter uniqueness for two-clique Jaco graphs: if `1 ≤ s`, `1 ≤ t`, and
`finiteJacoGraph m c n` is isomorphic to `K_s ⊔ K_t`, then `m = 0`, `c = max s t - 1`, and
`n = s + t`. -/
theorem twoClique_iso_params_eq {m c n s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hiso :
      Nonempty
        (finiteJacoGraph m c n ≃g (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t)))) :
    m = 0 ∧ c = max s t - 1 ∧ n = s + t := by
  classical
  obtain ⟨φ⟩ := hiso
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hm0 : m = 0 := by
    by_contra hm
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hpre : (finiteJacoGraph m c n).Preconnected :=
      finiteJacoGraph_preconnected_of_pos hm_pos c n
    have hsum : ((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).Preconnected :=
      (φ.preconnected_iff).mp hpre
    exact SimpleGraph.not_preconnected_sum hsum
  have hn_eq : n = s + t := by
    have hcard := φ.card_eq
    simpa [Fintype.card_fin, Fintype.card_sum] using hcard
  refine ⟨hm0, ?_, hn_eq⟩
  subst hm0
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hbot : finiteJacoGraph 0 0 n = ⊥ := finiteJacoGraph_zero_zero n
    have hbot_adj : ∀ x y : Fin n, ¬ (finiteJacoGraph 0 0 n).Adj x y := fun x y h ↦ by
      rw [hbot] at h
      exact h
    have hs1 : s = 1 := by
      by_contra hs_ne
      have hs2 : 2 ≤ s := by omega
      have hadj :
          ((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).Adj
            (.inl ⟨0, hs⟩) (.inl ⟨1, hs2⟩) := by
        simp [Fin.ext_iff]
      exact hbot_adj _ _ (φ.symm.map_adj_iff.mpr hadj)
    have ht1 : t = 1 := by
      by_contra ht_ne
      have ht2 : 2 ≤ t := by omega
      have hadj :
          ((⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))).Adj
            (.inr ⟨0, ht⟩) (.inr ⟨1, ht2⟩) := by
        simp [Fin.ext_iff]
      exact hbot_adj _ _ (φ.symm.map_adj_iff.mpr hadj)
    omega
  · let G := (⊤ : SimpleGraph (Fin s)) ⊕g (⊤ : SimpleGraph (Fin t))
    let C₁ : G.ConnectedComponent := G.connectedComponentMk (.inl ⟨0, hs⟩)
    let C₂ : G.ConnectedComponent := G.connectedComponentMk (.inr ⟨0, ht⟩)
    have hC_ne : C₁ ≠ C₂ := by
      intro heq
      rw [SimpleGraph.ConnectedComponent.eq] at heq
      exact SimpleGraph.not_reachable_sum_inl_inr _ _ heq
    have hC₁_supp : C₁.supp = Set.range Sum.inl := by
      ext x
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      rcases x with a | b
      · constructor
        · intro _
          exact ⟨a, rfl⟩
        · intro _
          by_cases ha : a = ⟨0, hs⟩
          · rw [ha]
          · exact (SimpleGraph.sum_adj_inl.mpr ha).reachable
      · constructor
        · intro hreach
          exact False.elim
            (SimpleGraph.not_reachable_sum_inl_inr
              (G := (⊤ : SimpleGraph (Fin s))) (H := (⊤ : SimpleGraph (Fin t)))
              ⟨0, hs⟩ b hreach.symm)
        · rintro ⟨_, hbad⟩
          cases hbad
    have hC₂_supp : C₂.supp = Set.range Sum.inr := by
      ext x
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      rcases x with a | b
      · constructor
        · intro hreach
          exact False.elim
            (SimpleGraph.not_reachable_sum_inl_inr
              (G := (⊤ : SimpleGraph (Fin s))) (H := (⊤ : SimpleGraph (Fin t)))
              a ⟨0, ht⟩ hreach)
        · rintro ⟨_, hbad⟩
          cases hbad
      · constructor
        · intro _
          exact ⟨b, rfl⟩
        · intro _
          by_cases hb : b = ⟨0, ht⟩
          · rw [hb]
          · exact (SimpleGraph.sum_adj_inr.mpr hb).reachable
    have hC₁_card : C₁.supp.ncard = s := by
      rw [hC₁_supp, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_univ, Nat.card_fin]
    have hC₂_card : C₂.supp.ncard = t := by
      rw [hC₂_supp, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective,
        Set.ncard_univ, Nat.card_fin]
    let D₁ := φ.symm.connectedComponentEquiv C₁
    let D₂ := φ.symm.connectedComponentEquiv C₂
    have hD_ne : D₁ ≠ D₂ := fun heq ↦ hC_ne (φ.symm.connectedComponentEquiv.injective heq)
    have hD₁_card : D₁.supp.ncard = s := by
      rw [← Set.fintypeCard_eq_ncard,
        ← Fintype.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp φ.symm C₁),
        Set.fintypeCard_eq_ncard, hC₁_card]
    have hD₂_card : D₂.supp.ncard = t := by
      rw [← Set.fintypeCard_eq_ncard,
        ← Fintype.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp φ.symm C₂),
        Set.fintypeCard_eq_ncard, hC₂_card]
    obtain ⟨u₁, hu₁⟩ := D₁.exists_rep
    obtain ⟨u₂, hu₂⟩ := D₂.exists_rep
    change (finiteJacoGraph 0 c n).connectedComponentMk u₁ = D₁ at hu₁
    change (finiteJacoGraph 0 c n).connectedComponentMk u₂ = D₂ at hu₂
    rw [← hu₁] at hD₁_card hD_ne
    rw [← hu₂] at hD₂_card hD_ne
    have hs_le : s ≤ c + 1 := hD₁_card ▸ zero_supp_ncard_le hc n u₁
    have ht_le : t ≤ c + 1 := hD₂_card ▸ zero_supp_ncard_le hc n u₂
    have hdiv_ne : u₁.1 / (c + 1) ≠ u₂.1 / (c + 1) := by
      intro hdiv
      apply hD_ne
      rw [SimpleGraph.ConnectedComponent.eq, zero_reachable_iff hc]
      exact hdiv
    have hu₁_le : u₁.1 / (c + 1) ≤ n / (c + 1) := Nat.div_le_div_right u₁.isLt.le
    have hu₂_le : u₂.1 / (c + 1) ≤ n / (c + 1) := Nat.div_le_div_right u₂.isLt.le
    have hlt_or : u₁.1 / (c + 1) < n / (c + 1) ∨ u₂.1 / (c + 1) < n / (c + 1) := by
      omega
    rcases hlt_or with hlt | hlt
    · have hs_eq : s = c + 1 := hD₁_card ▸ zero_supp_ncard_eq_of_lt hc n u₁ hlt
      omega
    · have ht_eq : t = c + 1 := hD₂_card ▸ zero_supp_ncard_eq_of_lt hc n u₂ hlt
      omega

end Illustration3AndUniqueness

end Papers.arxiv_1506_06538
