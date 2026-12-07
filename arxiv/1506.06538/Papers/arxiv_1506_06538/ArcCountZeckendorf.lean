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
public import PaperLib.Data.Nat.Zeckendorf

import Mathlib.Order.Interval.Finset.Nat

/-!
# Arc Counting, Unit-Slope Shift Laws, and Bettina's Theorem for Linear Jaco Graphs

This module formalizes Section 3 of Kok, Susanth, and Kalayathankal, *A Study on Linear Jaco
Graphs* (`arXiv:1506.06538v1`, `Linear_Function_Jaco__V2.tex`), deriving general edge and arc
summation formulas for `finiteJacoGraph` and `finiteJacoDigraph`, proving Proposition 3.1,
repaired Theorem 3.2, Corollary 3.3, unit-slope Lemma 3.4, Corollary 3.5, repaired Lemma 3.6,
Bettina's Theorem (Theorem 3.7) connecting `rootJacoOutDeg 1 0` to Zeckendorf representations,
Illustration 2, and repaired Theorem 3.8, together with Lean counterexamples for the three
published statement discrepancies in Section 3.

## Main declarations

- `Papers.arxiv_1506_06538.finiteJacoGraph_card_edgeFinset_eq_arcCount`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_card_edgeFinset_eq_sum_outDegree`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_card_edgeFinset_eq_sum_inDegree`: general edge/arc
  counting identities via directed handshaking.
- `Papers.arxiv_1506_06538.prop31_card_edgeFinset_le`,
  `Papers.arxiv_1506_06538.prop31_arcCount_le`,
  `Papers.arxiv_1506_06538.prop31_card_edgeFinset_zero`: complete-prefix edge and arc counts.
- `Papers.arxiv_1506_06538.erratum_thm32_counterexample`,
  `Papers.arxiv_1506_06538.thm32_repaired`,
  `Papers.arxiv_1506_06538.thm32_saturated_rootOutDeg`,
  `Papers.arxiv_1506_06538.thm32_unit_slope`: Hope-plus-prefix arc count decomposition and its
  unit-slope specialization.
- `Papers.arxiv_1506_06538.cor33_edgeFinset_succ`: incremental edge-count recurrence from `n`
  to `n + 1`.
- `Papers.arxiv_1506_06538.jacoSeqOneZero`,
  `Papers.arxiv_1506_06538.lemma34_unit_slope`,
  `Papers.arxiv_1506_06538.cor35_unit_slope`,
  `Papers.arxiv_1506_06538.cor35_unit_slope_sub_inDeg`: unit-slope specialization
  (`m = 1, c = 0`).
- `Papers.arxiv_1506_06538.erratum_lemma36_counterexample`,
  `Papers.arxiv_1506_06538.lemma36_repaired`: self-inversion identities for `rootJacoOutDeg 1 0`.
- `Papers.arxiv_1506_06538.zeckendorfShiftDown`,
  `Papers.arxiv_1506_06538.bettina_theorem`,
  `Papers.arxiv_1506_06538.bettina_theorem_ncard`,
  `Papers.arxiv_1506_06538.unitSlope_card_edgeFinset_eq_sub_sum`,
  `Papers.arxiv_1506_06538.unitSlope_card_edgeFinset_eq_sub_sum_of_two_le`,
  `Papers.arxiv_1506_06538.illustration2_jaco15`: Bettina's Theorem and `J_15(x)`.
- `Papers.arxiv_1506_06538.erratum_thm38_counterexample`,
  `Papers.arxiv_1506_06538.thm38_repaired`: exact closed formula at `N = f(f(1) + 1) + 1`.

## Source correspondence

- `Linear_Function_Jaco__V2.tex` (`arXiv:1506.06538v1`), Section 3:
  - **Proposition 3.1**: `prop31_card_edgeFinset_le`, `prop31_arcCount_le`,
    `prop31_card_edgeFinset_zero`, `prop31_arcCount_zero`.
  - **Theorem 3.2**: `erratum_thm32_counterexample`, `thm32_repaired`, `thm32_saturated_rootOutDeg`,
    `thm32_unit_slope`.
  - **Corollary 3.3**: `cor33_edgeFinset_succ`.
  - **Lemma 3.4**: `jacoSeqOneZero`, `lemma34_unit_slope`.
  - **Corollary 3.5**: `cor35_unit_slope`, `cor35_unit_slope_sub_inDeg`.
  - **Lemma 3.6**: `erratum_lemma36_counterexample`, `lemma36_repaired`.
  - **Theorem 3.7 (Bettina's Theorem)**: `zeckendorfShiftDown`, `bettina_theorem`,
    `bettina_theorem_ncard`, `unitSlope_card_edgeFinset_eq_sub_sum`,
    `unitSlope_card_edgeFinset_eq_sub_sum_of_two_le`.
  - **Illustration 2**: `illustration2_jaco15`.
  - **Theorem 3.8**: `erratum_thm38_counterexample`, `thm38_repaired`.

## Formalization Notes

See `Papers/arxiv-1506.06538/README.md` (`## Formalization Notes`) for full discussion.
1. Theorem 3.2 (`arXiv:1506.06538v1`, lines 193–202) replaces the prime Jaconian index
   `p = (primeJaconian m c n hn).1 + 1` with `k = (finiteJacoGraph m 0 n).maxDegree` and uses the
   infinite-graph out-degrees `rootJacoOutDeg` rather than the finite out-degrees
   `finiteJacoOutDeg`. Both fail in general (witnessed at `m = 2, n = 3` and `m = 2, n = 2` as
   well as `m = 1, n = 1`); the literal formula holds when `m = 1, c = 0, 2 ≤ n`.
2. Lemma 3.6 (`arXiv:1506.06538v1`, line 234) writes `d^+(v_{i + d^+(v_{i + d^+(v_{i-1})})}) = i`
   with an extra nested `i + d^+(...)` instead of `d^+(v_{i + d^+(v_{i-1})}) = i`. At `i = 3`,
   the nested expression evaluates to `4 ≠ 3`, while the repaired identity holds for all `1 ≤ i`.
3. Theorem 3.8 (`arXiv:1506.06538v1`, lines 256–264) misstates both the vertex count
   (`f(f(1)+1)+1` vs extra `+1` in line 257, and `m^2 + m(c+1) + 2` omitting `+ c` in line 258)
   and the Hope clique order (`f(f(1)+1) - f(1)` missing `+ 1` in line 257, and
   `m^2 + m(c-1) - c + 2` in line 258 instead of `m^2 + m*c + 1`), failing already at
   `m = 2, c = 0` and `m = 2, c = 1`.
-/

@[expose] public section

namespace Papers.arxiv_1506_06538

open Finset

section CountingHelpers

private theorem sum_fin_eq_sum_Icc_one (n : ℕ) (f : ℕ → ℕ) :
    ∑ v : Fin n, f (v.1 + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij (fun (v : Fin n) _ ↦ v.1 + 1)
    (fun v _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos v.1, v.isLt⟩)
    (fun v₁ _ v₂ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by
      rw [Finset.mem_Icc] at hk
      omega⟩, Finset.mem_univ _, Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_one_split {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i =
      ∑ i ∈ Finset.Icc 1 p, f i + ∑ i ∈ Finset.Icc (p + 1) n, f i := by
  have hdisj : Disjoint (Finset.Icc 1 p) (Finset.Icc (p + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 n = Finset.Icc 1 p ∪ Finset.Icc (p + 1) n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]

private theorem sum_Icc_one_succ (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    rw [Finset.mem_Icc]
    omega
  have hins : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert hnot, add_comm]

private theorem sum_Icc_succ_sub {p n : ℕ} (hpn : p ≤ n) :
    ∑ i ∈ Finset.Icc (p + 1) n, (n - i) = (n - p) * (n - p - 1) / 2 := by
  have heq : ∑ i ∈ Finset.Icc (p + 1) n, (n - i) = ∑ k ∈ Finset.range (n - p), k := by
    refine Finset.sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        rw [Finset.mem_Icc] at hi₁ hi₂
        omega)
      (fun k hk ↦ ⟨n - k, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega), by
        rw [Finset.mem_range] at hk
        omega⟩)
      (fun _ _ ↦ rfl)
  rw [heq, Finset.sum_range_id]

private theorem sum_Icc_one_id (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) / 2 := by
  have h : ∑ i ∈ Finset.Icc 1 n, i = ∑ i ∈ Finset.range (n + 1), i := by
    have hins : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot, zero_add]
  rw [h, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

/-- The number of undirected edges of `finiteJacoGraph m c n` equals the arc count of its
canonical orientation `finiteJacoDigraph m c n`. -/
theorem finiteJacoGraph_card_edgeFinset_eq_arcCount (m c n : ℕ) :
    #(finiteJacoGraph m c n).edgeFinset = (finiteJacoDigraph m c n).arcCount :=
  ((finiteJacoDigraph_isOrientationOf m c n).arcCount_eq_card_edgeFinset).symm

/-- The number of edges of `finiteJacoGraph m c n` equals the sum of the finite out-degrees
`finiteJacoOutDeg m c n k` over `1 ≤ k ≤ n`. -/
theorem finiteJacoGraph_card_edgeFinset_eq_sum_outDegree (m c n : ℕ) :
    #(finiteJacoGraph m c n).edgeFinset = ∑ k ∈ Finset.Icc 1 n, finiteJacoOutDeg m c n k := by
  rw [finiteJacoGraph_card_edgeFinset_eq_arcCount, ← Digraph.sum_outDegree_eq_arcCount]
  have hcongr :
      ∑ v : Fin n, (finiteJacoDigraph m c n).outDegree v =
        ∑ v : Fin n, finiteJacoOutDeg m c n (v.1 + 1) :=
    Finset.sum_congr rfl fun v _ ↦ finiteJacoDigraph_outDegree m c n v
  rw [hcongr, sum_fin_eq_sum_Icc_one]

/-- The number of edges of `finiteJacoGraph m c n` equals the sum of the in-degrees
`jacoInDeg m c k` over `1 ≤ k ≤ n`. -/
theorem finiteJacoGraph_card_edgeFinset_eq_sum_inDegree (m c n : ℕ) :
    #(finiteJacoGraph m c n).edgeFinset = ∑ k ∈ Finset.Icc 1 n, jacoInDeg m c k := by
  rw [finiteJacoGraph_card_edgeFinset_eq_arcCount, ← Digraph.sum_inDegree_eq_arcCount]
  have hcongr :
      ∑ v : Fin n, (finiteJacoDigraph m c n).inDegree v =
        ∑ v : Fin n, jacoInDeg m c (v.1 + 1) :=
    Finset.sum_congr rfl fun v _ ↦ finiteJacoDigraph_inDegree m c n v
  rw [hcongr, sum_fin_eq_sum_Icc_one]

end CountingHelpers

section Prop31AndThm32

/-- Complete-prefix edge count: for `ℓ ≤ m + c + 1`, `finiteJacoGraph m c ℓ` is complete and has
`ℓ * (ℓ - 1) / 2` edges. -/
theorem prop31_card_edgeFinset_le (m c ℓ : ℕ) (hℓ : ℓ ≤ m + c + 1) :
    #(finiteJacoGraph m c ℓ).edgeFinset = ℓ * (ℓ - 1) / 2 := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, finiteJacoGraph_eq_top_of_le m c ℓ hℓ,
    ← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph (Fin ℓ)), Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-- Complete-prefix arc count: for `ℓ ≤ m + c + 1`, `finiteJacoDigraph m c ℓ` has
`ℓ * (ℓ - 1) / 2` arcs. -/
theorem prop31_arcCount_le (m c ℓ : ℕ) (hℓ : ℓ ≤ m + c + 1) :
    (finiteJacoDigraph m c ℓ).arcCount = ℓ * (ℓ - 1) / 2 := by
  rw [← finiteJacoGraph_card_edgeFinset_eq_arcCount, prop31_card_edgeFinset_le m c ℓ hℓ]

/-- Zero-intercept complete-prefix edge count: for `ℓ ≤ m + 1`, `finiteJacoGraph m 0 ℓ` has
`ℓ * (ℓ - 1) / 2` edges. -/
theorem prop31_card_edgeFinset_zero (m ℓ : ℕ) (hℓ : ℓ ≤ m + 1) :
    #(finiteJacoGraph m 0 ℓ).edgeFinset = ℓ * (ℓ - 1) / 2 :=
  prop31_card_edgeFinset_le m 0 ℓ (by omega)

/-- Zero-intercept complete-prefix arc count: for `ℓ ≤ m + 1`, `finiteJacoDigraph m 0 ℓ` has
`ℓ * (ℓ - 1) / 2` arcs. -/
theorem prop31_arcCount_zero (m ℓ : ℕ) (hℓ : ℓ ≤ m + 1) :
    (finiteJacoDigraph m 0 ℓ).arcCount = ℓ * (ℓ - 1) / 2 :=
  prop31_arcCount_le m 0 ℓ (by omega)

private theorem hope_finiteJacoOutDeg_eq {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n)
    {i : ℕ} (hi_lo : (primeJaconian m c n hn).1 + 2 ≤ i) (hi_hi : i ≤ n) :
    finiteJacoOutDeg m c n i = n - i := by
  rw [finiteJacoOutDeg_apply]
  refine min_eq_left ?_
  rcases eq_or_lt_of_le hi_hi with rfl | hlt
  · simp
  · have hclq := hopeSubgraph_isClique hm c n hn
    let u : Fin n := ⟨i - 1, by omega⟩
    let v : Fin n := ⟨n - 1, by omega⟩
    have hu : u ∈ hopeVerts m c n hn := by
      rw [mem_hopeVerts_iff, Fin.lt_def]
      dsimp only [u]
      omega
    have hv : v ∈ hopeVerts m c n hn := by
      rw [mem_hopeVerts_iff, Fin.lt_def]
      dsimp only [v]
      omega
    have huv : u < v := by
      rw [Fin.lt_def]
      dsimp only [u, v]
      omega
    have hadj : (finiteJacoDigraph m c n).Adj u v :=
      (finiteJacoGraph_adj_iff_lt m c n huv).mp (hclq hu hv huv.ne)
    rw [finiteJacoDigraph_adj_iff] at hadj
    dsimp only [u, v] at hadj
    have hi1 : i - 1 + 1 = i := by omega
    have hn1 : n - 1 + 1 = n := by omega
    rw [hi1, hn1] at hadj
    have hle := jacoInDeg_le_linearFun m c i
    rw [rootJacoOutDeg_def]
    omega

/-- General edge-count decomposition: for `1 ≤ m` and `1 ≤ n`, letting
`p := (primeJaconian m c n hn).1 + 1`, the edge count of `finiteJacoGraph m c n` decomposes as the
edge count of `hopeSubgraph m c n hn` plus the sum of the finite out-degrees
`finiteJacoOutDeg m c n i` over `1 ≤ i ≤ p`. -/
theorem thm32_repaired {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n) :
    let p := (primeJaconian m c n hn).1 + 1
    #(finiteJacoGraph m c n).edgeFinset =
        #(hopeSubgraph m c n hn).edgeFinset +
          ∑ i ∈ Finset.Icc 1 p, finiteJacoOutDeg m c n i ∧
      #(finiteJacoGraph m c n).edgeFinset =
        (n - p) * (n - p - 1) / 2 +
          ∑ i ∈ Finset.Icc 1 p, finiteJacoOutDeg m c n i := by
  intro p
  have hp1 : 1 ≤ p := Nat.succ_pos _
  have hpn : p ≤ n := (primeJaconian m c n hn).isLt
  have hsum :
      ∑ i ∈ Finset.Icc (p + 1) n, finiteJacoOutDeg m c n i = (n - p) * (n - p - 1) / 2 := by
    have hcongr :
        ∑ i ∈ Finset.Icc (p + 1) n, finiteJacoOutDeg m c n i =
          ∑ i ∈ Finset.Icc (p + 1) n, (n - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact hope_finiteJacoOutDeg_eq hm c n hn hi.1 hi.2
    rw [hcongr, sum_Icc_succ_sub hpn]
  have hmain :
      #(finiteJacoGraph m c n).edgeFinset =
        (n - p) * (n - p - 1) / 2 + ∑ i ∈ Finset.Icc 1 p, finiteJacoOutDeg m c n i := by
    rw [finiteJacoGraph_card_edgeFinset_eq_sum_outDegree,
      sum_Icc_one_split hp1 hpn (finiteJacoOutDeg m c n), hsum, add_comm]
  have hhope : #(hopeSubgraph m c n hn).edgeFinset = (n - p) * (n - p - 1) / 2 := by
    rw [hopeSubgraph_card_edgeFinset hm c n hn, Nat.choose_two_right]
  exact ⟨hhope ▸ hmain, hmain⟩

/-- When `primeJaconian m c n hn` attains its linear target degree `linearFun m c p`, every
vertex `1 ≤ i ≤ p` has `finiteJacoOutDeg m c n i = rootJacoOutDeg m c i`, so the prefix sum in
`thm32_repaired` uses `rootJacoOutDeg`. -/
theorem thm32_saturated_rootOutDeg {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n)
    (hsat : (finiteJacoGraph m c n).degree (primeJaconian m c n hn) =
      linearFun m c ((primeJaconian m c n hn).1 + 1)) :
    let p := (primeJaconian m c n hn).1 + 1
    (∀ i, 1 ≤ i → i ≤ p → finiteJacoOutDeg m c n i = rootJacoOutDeg m c i) ∧
      #(finiteJacoGraph m c n).edgeFinset =
        #(hopeSubgraph m c n hn).edgeFinset + ∑ i ∈ Finset.Icc 1 p, rootJacoOutDeg m c i ∧
      #(finiteJacoGraph m c n).edgeFinset =
        (n - p) * (n - p - 1) / 2 + ∑ i ∈ Finset.Icc 1 p, rootJacoOutDeg m c i := by
  intro p
  have hpt : ∀ i, 1 ≤ i → i ≤ p → finiteJacoOutDeg m c n i = rootJacoOutDeg m c i := by
    intro i hi1 hip
    have hpn : p ≤ n := (primeJaconian m c n hn).isLt
    let u : Fin n := ⟨i - 1, by omega⟩
    have hu_le : u ≤ primeJaconian m c n hn := by
      rw [Fin.le_def]
      dsimp only [u]
      omega
    have hdeg_u := property1_saturation_prefix m c n hn hsat u hu_le
    have hsum := (finiteJacoDigraph_isOrientationOf m c n).outDegree_add_inDegree u
    rw [finiteJacoDigraph_outDegree, finiteJacoDigraph_inDegree, hdeg_u] at hsum
    have hu1 : u.1 + 1 = i := by dsimp only [u]; omega
    rw [hu1] at hsum
    have htot := rootJacoOutDeg_add_jacoInDeg m c i
    omega
  have hcongr :
      ∑ i ∈ Finset.Icc 1 p, finiteJacoOutDeg m c n i =
        ∑ i ∈ Finset.Icc 1 p, rootJacoOutDeg m c i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact hpt i hi.1 hi.2
  rcases thm32_repaired hm c n hn with ⟨hrep1, hrep2⟩
  rw [hcongr] at hrep1 hrep2
  exact ⟨hpt, hrep1, hrep2⟩

/-- Unit-slope edge-count decomposition: for `m = 1, c = 0, 2 ≤ n`, the maximum degree equals the
1-based index of the prime Jaconian vertex and the edge count equals
`(n - Δ) * (n - Δ - 1) / 2 + ∑ i ∈ Finset.Icc 1 Δ, rootJacoOutDeg 1 0 i`. -/
theorem thm32_unit_slope (n : ℕ) (hn : 2 ≤ n) :
    let Δ := (finiteJacoGraph 1 0 n).maxDegree
    Δ = (primeJaconian 1 0 n (by omega)).1 + 1 ∧
      #(finiteJacoGraph 1 0 n).edgeFinset =
        (n - Δ) * (n - Δ - 1) / 2 + ∑ i ∈ Finset.Icc 1 Δ, rootJacoOutDeg 1 0 i := by
  have hn1 : 1 ≤ n := by omega
  let p := primeJaconian 1 0 n hn1
  have hsat : (finiteJacoGraph 1 0 n).degree p = linearFun 1 0 (p.1 + 1) := by
    have hle := finiteJacoGraph_degree_le 1 0 n p
    by_contra hne
    have hlt : (finiteJacoGraph 1 0 n).degree p < linearFun 1 0 (p.1 + 1) := lt_of_le_of_ne hle hne
    rw [linearFun_apply, one_mul, add_zero] at hlt
    rcases eq_or_lt_of_le (Nat.zero_le p.1) with hp0 | hp_pos
    · have hp_eq : p = ⟨0, hn1⟩ := Fin.ext hp0.symm
      have hdeg0 : (finiteJacoGraph 1 0 n).degree ⟨0, hn1⟩ = 1 := by
        rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide : 1 ≤ 1) 0 n ⟨0, hn1⟩]
        have h1 : jacoSeq 1 0 1 = 1 := jacoSeq_one 1 0
        rw [Nat.zero_add, h1, linearFun_apply, one_mul, add_zero]
        omega
      rw [hp_eq, hdeg0, ← hp_eq] at hlt
      omega
    · have hdeg_p : (finiteJacoGraph 1 0 n).degree p = n - jacoSeq 1 0 (p.1 + 1) := by
        rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide : 1 ≤ 1) 0 n p,
          linearFun_apply, one_mul, add_zero] at hlt ⊢
        omega
      let u : Fin n := ⟨p.1 - 1, by omega⟩
      have hu_lt : u < p := by
        rw [Fin.lt_def]
        dsimp only [u]
        omega
      have hdeg_u_lt := degree_lt_maxDegree_of_lt_primeJaconian 1 0 n hn1 hu_lt
      rw [← primeJaconian_degree_eq_maxDegree 1 0 n hn1] at hdeg_u_lt
      have hdeg_u :
          (finiteJacoGraph 1 0 n).degree u =
            min (n - jacoSeq 1 0 p.1) (linearFun 1 0 p.1) := by
        rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide : 1 ≤ 1) 0 n u]
        have hu1 : u.1 + 1 = p.1 := by dsimp only [u]; omega
        rw [hu1]
      have hmono : jacoSeq 1 0 p.1 ≤ jacoSeq 1 0 (p.1 + 1) :=
        jacoSeq_mono (by decide : 1 ≤ 1) 0 (Nat.le_succ _)
      have hlin_u : linearFun 1 0 p.1 = p.1 := by rw [linearFun_apply, one_mul, add_zero]
      rw [hdeg_u, hlin_u] at hdeg_u_lt
      rw [hdeg_p] at hdeg_u_lt
      omega
  have hmax : (finiteJacoGraph 1 0 n).maxDegree = p.1 + 1 := by
    rw [← primeJaconian_degree_eq_maxDegree 1 0 n hn1, hsat, linearFun_apply, one_mul, add_zero]
  have hrep := (thm32_saturated_rootOutDeg (by decide : 1 ≤ 1) 0 n hn1 hsat).2.2
  refine ⟨hmax, ?_⟩
  rwa [hmax]

/-- Counterexample showing that summing up to `k = maxDegree` in the edge-count decomposition
fails at `m = 2, n = 3` for both `rootJacoOutDeg` (`6 ≠ 3`) and `finiteJacoOutDeg` (`4 ≠ 3`),
and that replacing `finiteJacoOutDeg` with `rootJacoOutDeg` also fails at `m = 2, n = 2` (`2 ≠ 1`)
and `m = 1, n = 1` (`1 ≠ 0`). -/
theorem erratum_thm32_counterexample :
    let k23 := (finiteJacoGraph 2 0 3).maxDegree
    (k23 = 2 ∧
      #(finiteJacoGraph 2 0 3).edgeFinset = 3 ∧
      #(hopeSubgraph 2 0 3 (by decide)).edgeFinset = 1 ∧
      #(hopeSubgraph 2 0 3 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 k23, rootJacoOutDeg 2 0 i = 6 ∧
      #(hopeSubgraph 2 0 3 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 k23, rootJacoOutDeg 2 0 i ≠ #(finiteJacoGraph 2 0 3).edgeFinset ∧
      #(hopeSubgraph 2 0 3 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 k23, finiteJacoOutDeg 2 0 3 i = 4 ∧
      #(hopeSubgraph 2 0 3 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 k23, finiteJacoOutDeg 2 0 3 i ≠ #(finiteJacoGraph 2 0 3).edgeFinset) ∧
    ((primeJaconian 2 0 2 (by decide)).1 + 1 = 1 ∧
      #(finiteJacoGraph 2 0 2).edgeFinset = 1 ∧
      #(hopeSubgraph 2 0 2 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 1, rootJacoOutDeg 2 0 i = 2 ∧
      #(hopeSubgraph 2 0 2 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 1, rootJacoOutDeg 2 0 i ≠ #(finiteJacoGraph 2 0 2).edgeFinset) ∧
    ((primeJaconian 1 0 1 (by decide)).1 + 1 = 1 ∧
      #(finiteJacoGraph 1 0 1).edgeFinset = 0 ∧
      #(hopeSubgraph 1 0 1 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 1, rootJacoOutDeg 1 0 i = 1 ∧
      #(hopeSubgraph 1 0 1 (by decide)).edgeFinset +
        ∑ i ∈ Finset.Icc 1 1, rootJacoOutDeg 1 0 i ≠ #(finiteJacoGraph 1 0 1).edgeFinset) := by
  have hk23 : (finiteJacoGraph 2 0 3).maxDegree = 2 :=
    lemma21_maxDegree 2 0 3 (by decide) (by decide)
  have hp23 : primeJaconian 2 0 3 (by decide) = ⟨0, by decide⟩ := by
    refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
    refine primeJaconian_le_of_mem 2 0 3 (by decide) ?_
    rw [lemma21_jaconianSet 2 0 3 (by decide) (by decide)]
    exact Finset.mem_univ _
  have hhope23 : #(hopeSubgraph 2 0 3 (by decide)).edgeFinset = 1 := by
    rw [hopeSubgraph_card_edgeFinset (by decide : 1 ≤ 2), hp23]
    decide
  have hedge23 : #(finiteJacoGraph 2 0 3).edgeFinset = 3 := by
    rw [prop31_card_edgeFinset_le 2 0 3 (by decide)]
  have hsum_root23 : ∑ i ∈ Finset.Icc 1 2, rootJacoOutDeg 2 0 i = 5 := by decide
  have hsum_fin23 : ∑ i ∈ Finset.Icc 1 2, finiteJacoOutDeg 2 0 3 i = 3 := by decide
  have hp22 : primeJaconian 2 0 2 (by decide) = ⟨0, by decide⟩ := by
    refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
    refine primeJaconian_le_of_mem 2 0 2 (by decide) ?_
    rw [lemma21_jaconianSet 2 0 2 (by decide) (by decide)]
    exact Finset.mem_univ _
  have hhope22 : #(hopeSubgraph 2 0 2 (by decide)).edgeFinset = 0 := by
    rw [hopeSubgraph_card_edgeFinset (by decide : 1 ≤ 2), hp22]
    decide
  have hedge22 : #(finiteJacoGraph 2 0 2).edgeFinset = 1 := by
    rw [prop31_card_edgeFinset_le 2 0 2 (by decide)]
  have hsum_root22 : ∑ i ∈ Finset.Icc 1 1, rootJacoOutDeg 2 0 i = 2 := by decide
  have hp11 : primeJaconian 1 0 1 (by decide) = ⟨0, by decide⟩ := by
    refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
    refine primeJaconian_le_of_mem 1 0 1 (by decide) ?_
    rw [lemma21_jaconianSet 1 0 1 (by decide) (by decide)]
    exact Finset.mem_univ _
  have hhope11 : #(hopeSubgraph 1 0 1 (by decide)).edgeFinset = 0 := by
    rw [hopeSubgraph_card_edgeFinset (by decide : 1 ≤ 1), hp11]
    decide
  have hedge11 : #(finiteJacoGraph 1 0 1).edgeFinset = 0 := by
    rw [prop31_card_edgeFinset_le 1 0 1 (by decide)]
  have hsum_root11 : ∑ i ∈ Finset.Icc 1 1, rootJacoOutDeg 1 0 i = 1 := by decide
  refine ⟨⟨hk23, hedge23, hhope23, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [hp22], hedge22, ?_, ?_⟩, ⟨by rw [hp11], hedge11, ?_, ?_⟩⟩
  · rw [hhope23, hk23, hsum_root23]
  · rw [hhope23, hk23, hsum_root23, hedge23]; decide
  · rw [hhope23, hk23, hsum_fin23]
  · rw [hhope23, hk23, hsum_fin23, hedge23]; decide
  · rw [hhope22, hsum_root22]
  · rw [hhope22, hsum_root22, hedge22]; decide
  · rw [hhope11, hsum_root11]
  · rw [hhope11, hsum_root11, hedge11]; decide

end Prop31AndThm32

section Cor33AndUnitSlope

private theorem card_edgeFinset_succ (m c n : ℕ) :
    #(finiteJacoGraph m c (n + 1)).edgeFinset =
      #(finiteJacoGraph m c n).edgeFinset + jacoInDeg m c (n + 1) := by
  rw [finiteJacoGraph_card_edgeFinset_eq_sum_inDegree,
    finiteJacoGraph_card_edgeFinset_eq_sum_inDegree, sum_Icc_one_succ]

/-- Incremental edge-count recurrence: for `1 ≤ m` and `1 ≤ n`, letting
`p := primeJaconian m c n hn` and `i := p.1 + 1`, passing from `n` to `n + 1` adds `n - i` edges
when `degree p = linearFun m c i`, and adds `n + 1 - i` edges when
`degree p < linearFun m c i`. -/
theorem cor33_edgeFinset_succ {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n) :
    let p := primeJaconian m c n hn
    let i := p.1 + 1
    ((finiteJacoGraph m c n).degree p = linearFun m c i →
      #(finiteJacoGraph m c (n + 1)).edgeFinset =
        #(finiteJacoGraph m c n).edgeFinset + (n - i)) ∧
    ((finiteJacoGraph m c n).degree p < linearFun m c i →
      #(finiteJacoGraph m c (n + 1)).edgeFinset =
        #(finiteJacoGraph m c n).edgeFinset + (n + 1 - i)) := by
  intro p i
  rw [card_edgeFinset_succ, jacoInDeg_eq_sub_jacoSeq hm c (Nat.succ_pos n)]
  have hin : i ≤ n := p.isLt
  have hi1 : 1 ≤ i := Nat.succ_pos _
  constructor
  · intro hdeg
    have hle : m * i + c + jacoSeq m c i ≤ n := by
      have h := (finiteJacoGraph_degree_eq_linearFun_iff_jacoSeq hm c n p).mp hdeg
      rwa [linearFun_apply] at h
    have hi_lt_n : i < n := by
      have hseq_pos : 1 ≤ jacoSeq m c i := jacoSeq_pos hm c hi1
      have hmul : i ≤ m * i := Nat.le_mul_of_pos_left i hm
      omega
    let u : Fin n := ⟨i, hi_lt_n⟩
    have hdu_le : (finiteJacoGraph m c n).degree u ≤ m * i + c := by
      have := (finiteJacoGraph m c n).degree_le_maxDegree u
      rw [← primeJaconian_degree_eq_maxDegree m c n hn, hdeg, linearFun_apply] at this
      exact this
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n u, linearFun_apply] at hdu_le
    have hu1 : u.1 + 1 = i + 1 := rfl
    rw [hu1] at hdu_le
    have hmul_step : m * (i + 1) = m * i + m := Nat.mul_succ m i
    have hn_le : n ≤ m * i + c + jacoSeq m c (i + 1) := by
      rw [hmul_step] at hdu_le
      rcases min_le_iff.mp hdu_le with hleft | hright
      · omega
      · omega
    have hseq_eq : jacoSeq m c (n + 1) = i + 1 := by
      refine (jacoSeq_eq_iff m c (by omega) (by omega) (by omega)).mpr ⟨fun j hj1 hji ↦ ?_, ?_⟩
      · have hjm : j ≤ i := by omega
        have hmul : m * j ≤ m * i := Nat.mul_le_mul_left m hjm
        have hseq_j : jacoSeq m c j ≤ jacoSeq m c i := jacoSeq_mono hm c hjm
        omega
      · rw [hmul_step]
        omega
    rw [hseq_eq]
    omega
  · intro hdeg
    have hlt_min := hdeg
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n p] at hlt_min
    have hmin_lt : n - jacoSeq m c i < linearFun m c i := by
      rcases min_lt_iff.mp hlt_min with h1 | h2
      · exact h1
      · exact absurd h2 (lt_irrefl _)
    have hdeg_eq : (finiteJacoGraph m c n).degree p = n - jacoSeq m c i := by
      rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n p]
      exact min_eq_left hmin_lt.le
    have hreach : n + 1 ≤ m * i + c + jacoSeq m c i := by
      rw [linearFun_apply] at hmin_lt
      have hseq_i : jacoSeq m c i ≤ i := jacoSeq_le_self m c i
      omega
    have hseq_eq : jacoSeq m c (n + 1) = i := by
      refine (jacoSeq_eq_iff m c (by omega) hi1 (by omega)).mpr ⟨fun j hj1 hji ↦ ?_, hreach⟩
      let u : Fin n := ⟨j - 1, by omega⟩
      have hu_lt : u < p := by
        rw [Fin.lt_def]
        dsimp only [u]
        omega
      have hdu := degree_lt_maxDegree_of_lt_primeJaconian m c n hn hu_lt
      rw [← primeJaconian_degree_eq_maxDegree m c n hn, hdeg_eq,
        finiteJacoGraph_degree_eq_min_jacoSeq hm c n u] at hdu
      have hu1 : u.1 + 1 = j := by dsimp only [u]; omega
      rw [hu1] at hdu
      have hmono : jacoSeq m c j ≤ jacoSeq m c i := jacoSeq_mono hm c hji.le
      have hlin_lt : linearFun m c j < n - jacoSeq m c i := by
        rcases min_lt_iff.mp hdu with h1 | h2
        · have hsub := Nat.sub_le_sub_left hmono n
          omega
        · exact h2
      have hseq_j : jacoSeq m c j ≤ n := (jacoSeq_le_self m c j).trans (by omega)
      rw [linearFun_apply] at hlin_lt
      omega
    rw [hseq_eq]

/-- The unit-slope Jaco sequence `(a_n)_{n ≥ 0}` (`m = 1, c = 0`). -/
def jacoSeqOneZero (n : ℕ) : ℕ := jacoSeq 1 0 n

/-- Definitional unfolding of `jacoSeqOneZero`. -/
lemma jacoSeqOneZero_def (n : ℕ) : jacoSeqOneZero n = jacoSeq 1 0 n := rfl

/-- `jacoSeqOneZero` coincides with the literal published sequence `jacoSeqPaper 1`. -/
theorem jacoSeqOneZero_eq_jacoSeqPaper (n : ℕ) : jacoSeqOneZero n = jacoSeqPaper 1 n :=
  jacoSeq_eq_of_c_zero 1 n

/-- For `m = 1, c = 0`, `rootJacoOutDeg 1 0 n` equals `jacoSeqPaper 1 n` for every `n : ℕ`. -/
theorem rootJacoOutDeg_unit_slope_eq (n : ℕ) : rootJacoOutDeg 1 0 n = jacoSeqPaper 1 n := by
  rcases n with _ | k
  · simp [rootJacoOutDeg_def]
  · rw [rootJacoOutDeg_eq_jacoSeq (by decide : 1 ≤ 1) 0 (Nat.succ_pos k),
      Nat.sub_self, zero_mul, zero_add, zero_add, jacoSeq_eq_of_c_zero]

/-- Unit-slope (`m = 1, c = 0`) specialization of the root digraph identities: total degree sum
to `n`, unit-step in-degree growth, interval betweenness for arcs, and out-degree equality with
`jacoSeqPaper 1`. -/
theorem lemma34_unit_slope :
    (∀ n : ℕ, rootJacoOutDeg 1 0 n + jacoInDeg 1 0 n = n) ∧
      (∀ n : ℕ, jacoInDeg 1 0 (n + 1) = jacoInDeg 1 0 n ∨
        jacoInDeg 1 0 (n + 1) = jacoInDeg 1 0 n + 1) ∧
      (∀ i j k : ℕ+, (rootJacoDigraph 1 0).Adj i k → i < j → j < k →
        (rootJacoDigraph 1 0).Adj j k) ∧
      (∀ {n : ℕ}, 1 ≤ n → rootJacoOutDeg 1 0 n = jacoSeqPaper 1 n) :=
  ⟨fun n ↦ by simpa [linearFun_apply] using rootJacoOutDeg_add_jacoInDeg 1 0 n,
    fun n ↦ jacoInDeg_succ_eq_or_eq_add_one (by decide : 1 ≤ 1) 0 n,
    fun _ _ _ hik hij hjk ↦ rootJacoDigraph_adj_of_between 1 0 hik hij hjk,
    fun {n} _ ↦ rootJacoOutDeg_unit_slope_eq n⟩

/-- Unit-slope (`m = 1, c = 0`) step laws for `rootJacoOutDeg 1 0` and `jacoSeqPaper 1`. -/
theorem cor35_unit_slope (n : ℕ) :
    rootJacoOutDeg 1 0 (n + 1) = n + 1 - jacoInDeg 1 0 (n + 1) ∧
      (jacoSeqPaper 1 (n + 1) = jacoSeqPaper 1 n ∨
        jacoSeqPaper 1 (n + 1) = jacoSeqPaper 1 n + 1) ∧
      (rootJacoOutDeg 1 0 (n + 1) = rootJacoOutDeg 1 0 n ∨
        rootJacoOutDeg 1 0 (n + 1) = rootJacoOutDeg 1 0 n + 1) := by
  have htot := (lemma34_unit_slope.1) (n + 1)
  have hstep := jacoSeq_step (by decide : 1 ≤ 1) 0 n
  rw [jacoSeq_eq_of_c_zero 1 (n + 1), jacoSeq_eq_of_c_zero 1 n] at hstep
  have hout := hstep
  rw [← rootJacoOutDeg_unit_slope_eq (n + 1), ← rootJacoOutDeg_unit_slope_eq n] at hout
  exact ⟨by omega, hstep, hout⟩

/-- Unit-slope (`m = 1, c = 0`) out-degree at `n + 1` in terms of `n - jacoInDeg 1 0 n`:
`rootJacoOutDeg 1 0 (n + 1)` equals `n - jacoInDeg 1 0 n` or `n - jacoInDeg 1 0 n + 1`. -/
theorem cor35_unit_slope_sub_inDeg (n : ℕ) :
    rootJacoOutDeg 1 0 (n + 1) = n - jacoInDeg 1 0 n ∨
      rootJacoOutDeg 1 0 (n + 1) = n - jacoInDeg 1 0 n + 1 := by
  have h1 := lemma34_unit_slope.1 n
  have h2 := (cor35_unit_slope n).2.2
  omega

end Cor33AndUnitSlope

section Lemma36AndBettina

/-- Counterexample showing that the nested expression
`d^+(v_{i + d^+(v_{i + d^+(v_{i-1})})}) = i` fails at `i = 3` (`4 ≠ 3`), whereas
`d^+(v_{i + d^+(v_{i-1})}) = i` holds (`3`). -/
theorem erratum_lemma36_counterexample :
    rootJacoOutDeg 1 0 (3 + rootJacoOutDeg 1 0 (3 + rootJacoOutDeg 1 0 (3 - 1))) = 4 ∧
      rootJacoOutDeg 1 0 (3 + rootJacoOutDeg 1 0 (3 + rootJacoOutDeg 1 0 (3 - 1))) ≠ 3 ∧
      3 + rootJacoOutDeg 1 0 (3 - 1) = 4 ∧
      rootJacoOutDeg 1 0 (3 + rootJacoOutDeg 1 0 (3 - 1)) = 3 := by
  decide

/-- Self-inversion identities for `rootJacoOutDeg 1 0`: for all `1 ≤ i`, both
`d^+(v_{i + d^+(v_i)}) = i` and `d^+(v_{i + d^+(v_{i - 1})}) = i` hold in
`rootJacoDigraph 1 0`. -/
theorem lemma36_repaired {i : ℕ} (hi : 1 ≤ i) :
    rootJacoOutDeg 1 0 (i + rootJacoOutDeg 1 0 i) = i ∧
      rootJacoOutDeg 1 0 (i + rootJacoOutDeg 1 0 (i - 1)) = i := by
  have h0 : rootJacoOutDeg 1 0 (i + rootJacoOutDeg 1 0 i) = i := by
    rw [rootJacoOutDeg_unit_slope_eq i, ← jacoSeq_eq_of_c_zero 1 i,
      rootJacoOutDeg_unit_slope_eq, ← jacoSeq_eq_of_c_zero 1]
    have hshift := (jacoSeq_shift_sub_eq_iff (by decide : 1 ≤ 1) 0 hi (g := 0)).mpr
      (by split_ifs <;> omega)
    simpa [one_mul, add_zero, Nat.sub_zero] using hshift
  have h1 : rootJacoOutDeg 1 0 (i + rootJacoOutDeg 1 0 (i - 1)) = i := by
    rw [rootJacoOutDeg_unit_slope_eq (i - 1), ← jacoSeq_eq_of_c_zero 1 (i - 1),
      rootJacoOutDeg_unit_slope_eq, ← jacoSeq_eq_of_c_zero 1]
    have hmono : jacoSeq 1 0 (i - 1) ≤ jacoSeq 1 0 i :=
      jacoSeq_mono (by decide : 1 ≤ 1) 0 (by omega)
    have hshift := (jacoSeq_shift_sub_eq_iff (by decide : 1 ≤ 1) 0 hi
      (g := jacoSeq 1 0 i - jacoSeq 1 0 (i - 1))).mpr (by
        split_ifs with h_eq
        · rw [h_eq, Nat.sub_self, jacoSeq_one, jacoSeq_zero]
        · omega)
    have heq : 1 * i + 0 + jacoSeq 1 0 i - (jacoSeq 1 0 i - jacoSeq 1 0 (i - 1)) =
        i + jacoSeq 1 0 (i - 1) := by
      omega
    rwa [heq] at hshift
  exact ⟨h0, h1⟩

/-- The Zeckendorf down-shift function sending `n` with Zeckendorf representation
`∑ F_{i_r}` to `∑ F_{i_r - 1}`. -/
def zeckendorfShiftDown (n : ℕ) : ℕ :=
  (n.zeckendorf.map fun k ↦ Nat.fib (k - 1)).sum

/-- Definitional unfolding of `zeckendorfShiftDown`. -/
lemma zeckendorfShiftDown_def (n : ℕ) :
    zeckendorfShiftDown n = (n.zeckendorf.map fun k ↦ Nat.fib (k - 1)).sum :=
  rfl

/-- At `n = 0`, `zeckendorfShiftDown 0 = 0`. -/
@[simp] theorem zeckendorfShiftDown_zero : zeckendorfShiftDown 0 = 0 := by
  simp [zeckendorfShiftDown_def]

private theorem sum_fib_add_sum_fib_pred {l : List ℕ} (hl : ∀ j ∈ l, 2 ≤ j) :
    (l.map Nat.fib).sum + (l.map fun k ↦ Nat.fib (k - 1)).sum =
      (l.map fun k ↦ Nat.fib (k + 1)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have ha : 2 ≤ a := hl a List.mem_cons_self
      have ht : ∀ j ∈ t, 2 ≤ j := fun j hj ↦ hl j (List.mem_cons_of_mem a hj)
      have hstep : Nat.fib (a + 1) = Nat.fib (a - 1) + Nat.fib a := by
        obtain ⟨r, hr⟩ : ∃ r, a = r + 2 := ⟨a - 2, by omega⟩
        rw [hr]
        simpa [Nat.add_assoc] using (Nat.fib_add_two (n := r + 1))
      simp only [List.map_cons, List.sum_cons]
      have iht := ih ht
      omega

private theorem add_zeckendorfShiftDown_eq_fibSuccShift (k : ℕ) :
    k + zeckendorfShiftDown k = Nat.fibSuccShift k := by
  rw [zeckendorfShiftDown_def, Nat.fibSuccShift_def]
  nth_rw 1 [← Nat.sum_zeckendorf_fib k]
  exact sum_fib_add_sum_fib_pred fun j hj ↦
    (Nat.isZeckendorfRep_zeckendorf k).two_le_of_mem hj

private theorem zeckendorfShiftDown_fibSuccShift (k : ℕ) :
    zeckendorfShiftDown (Nat.fibSuccShift k) = k := by
  rw [zeckendorfShiftDown_def, Nat.zeckendorf_fibSuccShift, List.map_map]
  have hcongr :
      (k.zeckendorf.map ((fun j ↦ Nat.fib (j - 1)) ∘ (· + 1))) = k.zeckendorf.map Nat.fib :=
    List.map_congr_left fun j _ ↦ by simp
  rw [hcongr, Nat.sum_zeckendorf_fib]

private theorem isZeckendorfRep_of_pairwise :
    ∀ {l : List ℕ}, l.Pairwise (fun a b ↦ b + 2 ≤ a) → (∀ y ∈ l, 2 ≤ y) → l.IsZeckendorfRep
  | [], _, _ => by simp
  | a :: t, hpair, h2 => by
      rw [List.pairwise_cons] at hpair
      rw [List.isZeckendorfRep_cons_iff]
      refine ⟨h2 a List.mem_cons_self, fun b hb ↦ hpair.1 b (List.mem_of_mem_head? hb),
        isZeckendorfRep_of_pairwise hpair.2 fun y hy ↦ h2 y (List.mem_cons_of_mem a hy)⟩

private theorem zeckendorf_sub_one_of_two_mem {n : ℕ} (hn : 2 ≤ n) (h2 : 2 ∈ n.zeckendorf) :
    n.zeckendorf = (n - 1).zeckendorf ++ [2] ∧ 2 ∉ (n - 1).zeckendorf := by
  have hne : n.zeckendorf ≠ [] := List.ne_nil_of_mem h2
  let l := n.zeckendorf.dropLast
  let x := n.zeckendorf.getLast hne
  have hsplit : n.zeckendorf = l ++ [x] := (List.dropLast_append_getLast hne).symm
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  have hpair := hrep.pairwise_add_two_le
  rw [hsplit, List.pairwise_append] at hpair
  have hx2 : 2 ≤ x := hrep.two_le_of_mem (hsplit ▸ List.mem_append_right l (by simp))
  have hl_ge : ∀ y ∈ l, x + 2 ≤ y := fun y hy ↦ hpair.2.2 y hy x (by simp)
  have hx_eq : x = 2 := by
    rw [hsplit, List.mem_append, List.mem_singleton] at h2
    rcases h2 with h2l | h2x
    · have := hl_ge 2 h2l
      omega
    · exact h2x.symm
  rw [hx_eq] at hsplit
  have hl_four : ∀ y ∈ l, 4 ≤ y := fun y hy ↦ by
    have := hl_ge y hy
    omega
  have h2not_l : 2 ∉ l := fun h2l ↦ by
    have := hl_four 2 h2l
    omega
  have hl_rep : l.IsZeckendorfRep :=
    isZeckendorfRep_of_pairwise hpair.1 fun y hy ↦ by
      have := hl_four y hy
      omega
  have hsum : (l.map Nat.fib).sum = n - 1 := by
    have hn_sum := Nat.sum_zeckendorf_fib n
    rw [hsplit, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.fib_two] at hn_sum
    omega
  have hl_eq : (n - 1).zeckendorf = l := by
    rw [← hsum]
    exact Nat.zeckendorf_sum_fib hl_rep
  exact ⟨by rw [hl_eq, hsplit], hl_eq ▸ h2not_l⟩

/-- Bettina's Theorem: for every `n : ℕ`, the root out-degree `rootJacoOutDeg 1 0 n` equals
`zeckendorfShiftDown n`. -/
theorem bettina_theorem : ∀ n : ℕ, rootJacoOutDeg 1 0 n = zeckendorfShiftDown n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | m
      · simp [rootJacoOutDeg_def]
      · have hz1 : (1 : ℕ).zeckendorf = [2] := by
          simpa [Nat.fib_two] using Nat.zeckendorf_fib (by decide : 2 ≤ 2)
        have h1 : zeckendorfShiftDown 1 = 1 := by
          rw [zeckendorfShiftDown_def, hz1]
          simp [Nat.fib_one]
        rw [h1]
        decide
      · by_cases h2 : 2 ∈ (m + 2).zeckendorf
        · obtain ⟨hsplit, hnot2⟩ := zeckendorf_sub_one_of_two_mem (by omega) h2
          have hsub : m + 2 - 1 = m + 1 := by omega
          rw [hsub] at hsplit hnot2
          obtain ⟨k, hk⟩ := Nat.mem_range_fibSuccShift_iff.mpr hnot2
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', Nat.fibSuccShift_zero] at hk
            omega
          have hk_lt : k < m + 1 := hk ▸ Nat.lt_fibSuccShift hk_pos
          have hk_shift : zeckendorfShiftDown (m + 1) = k := by
            rw [← hk, zeckendorfShiftDown_fibSuccShift]
          have hsum_k : k + rootJacoOutDeg 1 0 k = m + 1 := by
            rw [ih k (by omega), add_zeckendorfShiftDown_eq_fibSuccShift, hk]
          have hout_prev : rootJacoOutDeg 1 0 (m + 1) = k := by
            rw [ih (m + 1) (by omega), hk_shift]
          have hstep := (cor35_unit_slope (m + 1)).2.2
          have hout_succ : rootJacoOutDeg 1 0 (m + 2) = k + 1 := by
            rcases hstep with heq | heq
            · exfalso
              have hseq_eq : jacoSeq 1 0 (m + 2) = k := by
                rw [rootJacoOutDeg_unit_slope_eq, rootJacoOutDeg_unit_slope_eq,
                  ← jacoSeq_eq_of_c_zero 1, ← jacoSeq_eq_of_c_zero 1] at heq
                rw [rootJacoOutDeg_unit_slope_eq, ← jacoSeq_eq_of_c_zero 1] at hout_prev
                exact heq.trans hout_prev
              have hchar := (jacoSeq_eq_iff 1 0 (by omega : 2 ≤ m + 2) hk_pos (by omega)).mp
                hseq_eq
              have hk_reach := hchar.2
              rw [jacoSeq_eq_of_c_zero 1 k, ← rootJacoOutDeg_unit_slope_eq k] at hk_reach
              omega
            · exact heq.trans (congrArg (· + 1) hout_prev)
          have hzeck_succ : zeckendorfShiftDown (m + 2) = k + 1 := by
            rw [zeckendorfShiftDown_def, hsplit, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, Nat.fib_one, ← zeckendorfShiftDown_def,
              hk_shift]
          exact hout_succ.trans hzeck_succ.symm
        · obtain ⟨k, hk⟩ := Nat.mem_range_fibSuccShift_iff.mpr h2
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', Nat.fibSuccShift_zero] at hk
            omega
          have hk_lt : k < m + 2 := hk ▸ Nat.lt_fibSuccShift hk_pos
          have hk_shift : zeckendorfShiftDown (m + 2) = k := by
            rw [← hk, zeckendorfShiftDown_fibSuccShift]
          have hsum_k : k + rootJacoOutDeg 1 0 k = m + 2 := by
            rw [ih k hk_lt, add_zeckendorfShiftDown_eq_fibSuccShift, hk]
          have hlem := (lemma36_repaired hk_pos).1
          rw [hsum_k] at hlem
          exact hlem.trans hk_shift.symm

/-- Digraph `Set.ncard` form of Bettina's Theorem: in `rootJacoDigraph 1 0`, the out-degree
`((rootJacoDigraph 1 0).outNeighborSet v).ncard` equals `zeckendorfShiftDown (v : ℕ)` for all
`v : ℕ+`. -/
theorem bettina_theorem_ncard (v : ℕ+) :
    ((rootJacoDigraph 1 0).outNeighborSet v).ncard = zeckendorfShiftDown (v : ℕ) := by
  rw [rootJacoDigraph_outDegree_ncard, ← rootJacoOutDeg_def, bettina_theorem]

/-- Edge count of `finiteJacoGraph 1 0 n` (`1 ≤ n`) in terms of `zeckendorfShiftDown`. -/
theorem unitSlope_card_edgeFinset_eq_sub_sum (n : ℕ) (hn : 1 ≤ n) :
    #(finiteJacoGraph 1 0 n).edgeFinset =
      n * (n + 1) / 2 - ∑ i ∈ Finset.Icc 1 n, zeckendorfShiftDown i := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ k =>
      rw [finiteJacoGraph_card_edgeFinset_eq_sum_inDegree]
      have hsum :
          ∑ i ∈ Finset.Icc 1 (k + 1), jacoInDeg 1 0 i +
              ∑ i ∈ Finset.Icc 1 (k + 1), zeckendorfShiftDown i =
            (k + 1) * (k + 1 + 1) / 2 := by
        rw [← Finset.sum_add_distrib]
        have hcongr :
            ∑ i ∈ Finset.Icc 1 (k + 1), (jacoInDeg 1 0 i + zeckendorfShiftDown i) =
              ∑ i ∈ Finset.Icc 1 (k + 1), i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← bettina_theorem i, add_comm]
          exact lemma34_unit_slope.1 i
        rw [hcongr, sum_Icc_one_id]
      omega

/-- Edge count of `finiteJacoGraph 1 0 n` (`2 ≤ n`) subtracting `1` and summing from `i = 2`. -/
theorem unitSlope_card_edgeFinset_eq_sub_sum_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    #(finiteJacoGraph 1 0 n).edgeFinset =
      (n * (n + 1) / 2 - 1) - ∑ i ∈ Finset.Icc 2 n, zeckendorfShiftDown i := by
  rw [unitSlope_card_edgeFinset_eq_sub_sum n (by omega)]
  have hins : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by
    rw [Finset.mem_Icc]
    omega
  have hz1 : zeckendorfShiftDown 1 = 1 := by
    rw [← bettina_theorem 1]
    decide
  rw [hins, Finset.sum_insert hnot, hz1, Nat.sub_add_eq]

/-- For `finiteJacoGraph 1 0 15`, `∑ i ∈ Finset.Icc 2 15, zeckendorfShiftDown i = 75` and
`#(finiteJacoGraph 1 0 15).edgeFinset = 44`. -/
theorem illustration2_jaco15 :
    ∑ i ∈ Finset.Icc 2 15, zeckendorfShiftDown i = 75 ∧
      #(finiteJacoGraph 1 0 15).edgeFinset = 44 := by
  have hsum : ∑ i ∈ Finset.Icc 2 15, zeckendorfShiftDown i = 75 := by
    have hcongr :
        ∑ i ∈ Finset.Icc 2 15, zeckendorfShiftDown i =
          ∑ i ∈ Finset.Icc 2 15, rootJacoOutDeg 1 0 i :=
      Finset.sum_congr rfl fun i _ ↦ (bettina_theorem i).symm
    rw [hcongr]
    decide
  refine ⟨hsum, ?_⟩
  rw [unitSlope_card_edgeFinset_eq_sub_sum_of_two_le 15 (by decide), hsum]

end Lemma36AndBettina

section Theorem38

/-- Counterexample showing that both unadjusted edge-count formulas at the two-clique transition
order fail at `m = 2, c = 0` (`n = 7` gives `15 ≠ 11`, `n = 8` gives `19 ≠ 11` and `19 ≠ 20` under
`ℕ` subtraction) and at `m = 2, c = 1` (`n = 10` avoids `0 - 1` underflow and gives `33` edges vs
`27` in the `f`-form and `22` in the `(m, c)`-form, while `n = 11` gives `39 ≠ 27`). -/
theorem erratum_thm38_counterexample :
    (linearFun 2 0 (linearFun 2 0 1 + 1) + 1 = 7 ∧
      2 ^ 2 + 2 * (0 + 1) + 2 = 8 ∧
      #(finiteJacoGraph 2 0 7).edgeFinset = 15 ∧
      #(finiteJacoGraph 2 0 8).edgeFinset = 19 ∧
      (linearFun 2 0 1 + 1).choose 2 +
        (linearFun 2 0 (linearFun 2 0 1 + 1) - linearFun 2 0 1).choose 2 +
        (2 * linearFun 2 0 1 * (linearFun 2 0 1 - 1)) / 2 = 11 ∧
      (2 + 0 + 1).choose 2 + (2 ^ 2 + 2 * (0 - 1) - 0 + 2).choose 2 +
        (2 * (2 + 0) * (2 + 0 - 1)) / 2 = 20 ∧
      (2 + 0 + 1).choose 2 +
        (Int.toNat ((2 : ℤ) ^ 2 + 2 * ((0 : ℤ) - 1) - 0 + 2)).choose 2 +
        (2 * (2 + 0) * (2 + 0 - 1)) / 2 = 11) ∧
    (linearFun 2 1 (linearFun 2 1 1 + 1) + 1 = 10 ∧
      2 ^ 2 + 2 * (1 + 1) + 2 = 10 ∧
      #(finiteJacoGraph 2 1 10).edgeFinset = 33 ∧
      #(finiteJacoGraph 2 1 11).edgeFinset = 39 ∧
      (linearFun 2 1 1 + 1).choose 2 +
        (linearFun 2 1 (linearFun 2 1 1 + 1) - linearFun 2 1 1).choose 2 +
        (2 * linearFun 2 1 1 * (linearFun 2 1 1 - 1)) / 2 = 27 ∧
      (2 + 1 + 1).choose 2 + (2 ^ 2 + 2 * (1 - 1) - 1 + 2).choose 2 +
        (2 * (2 + 1) * (2 + 1 - 1)) / 2 = 22) := by
  have he207 : #(finiteJacoGraph 2 0 7).edgeFinset = 15 := by
    rw [finiteJacoGraph_card_edgeFinset_eq_sum_inDegree]
    decide
  have he208 : #(finiteJacoGraph 2 0 8).edgeFinset = 19 := by
    rw [finiteJacoGraph_card_edgeFinset_eq_sum_inDegree]
    decide
  have he2110 : #(finiteJacoGraph 2 1 10).edgeFinset = 33 := by
    rw [finiteJacoGraph_card_edgeFinset_eq_sum_inDegree]
    decide
  have he2111 : #(finiteJacoGraph 2 1 11).edgeFinset = 39 := by
    rw [finiteJacoGraph_card_edgeFinset_eq_sum_inDegree]
    decide
  refine ⟨⟨by decide, by decide, he207, he208, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, he2110, he2111, by decide, by decide⟩⟩

private theorem jacoInDeg_eq_sub_one_of_le {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ m + c + 1) : jacoInDeg m c i = i - 1 := by
  rcases eq_or_lt_of_le hi1 with rfl | hi_gt
  · simp
  · have hseq : jacoSeq m c i = 1 :=
      (jacoSeq_eq_iff m c hi_gt le_rfl hi_gt).mpr ⟨fun _ _ _ ↦ by omega, by
        rw [jacoSeq_one]
        omega⟩
    rw [jacoInDeg_eq_sub_jacoSeq hm c hi1, hseq]

private theorem sum_range_sub_plus_mul (m M : ℕ) :
    ∑ j ∈ Finset.range M, ((M - j) + m * j) =
      (M + 1).choose 2 + (m * M * (M - 1)) / 2 := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range M, (M - j) = (M + 1).choose 2 := by
    have hbij : ∑ j ∈ Finset.range M, (M - j) = ∑ k ∈ Finset.Icc 1 M, k := by
      refine Finset.sum_bij (fun j _ ↦ M - j)
        (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          rw [Finset.mem_range] at hj₁ hj₂
          omega)
        (fun k hk ↦ ⟨M - k, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
          rw [Finset.mem_Icc] at hk
          omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, sum_Icc_one_id, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  have h2 : ∑ j ∈ Finset.range M, m * j = (m * M * (M - 1)) / 2 := by
    rw [← Finset.mul_sum, Finset.sum_range_id]
    have hdvd : 2 ∣ M * (M - 1) := by
      rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by
          rw [Nat.add_sub_cancel]
          ring⟩
    rw [← Nat.mul_div_assoc m hdvd, mul_assoc]
  rw [h1, h2]

/-- Closed two-clique transition edge count: for `1 ≤ m` and `c : ℕ`, with
`r := linearFun m c 1 + 1` and `N := linearFun m c r + 1`, the edge count of
`finiteJacoGraph m c N` equals
`(linearFun m c 1 + 1).choose 2 + (linearFun m c r - linearFun m c 1 + 1).choose 2 +
(m * linearFun m c 1 * (linearFun m c 1 - 1)) / 2`. -/
theorem thm38_repaired {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    let r := linearFun m c 1 + 1
    let N := linearFun m c r + 1
    #(finiteJacoGraph m c N).edgeFinset =
        (linearFun m c 1 + 1).choose 2 +
          (linearFun m c r - linearFun m c 1 + 1).choose 2 +
          (m * linearFun m c 1 * (linearFun m c 1 - 1)) / 2 ∧
      #(finiteJacoGraph m c (m ^ 2 + m * (c + 1) + c + 1)).edgeFinset =
        (m + c + 1).choose 2 + (m ^ 2 + m * c + 1).choose 2 +
          (m * (m + c) * (m + c - 1)) / 2 := by
  intro r N
  have hr_eq : r = m + c + 1 := by
    dsimp only [r]
    rw [linearFun_apply, mul_one]
  have hN_eq : N = m ^ 2 + m * (c + 1) + c + 1 := by
    dsimp only [N]
    rw [linearFun_apply, hr_eq]
    ring
  have hN1 : 1 ≤ N := by
    rw [hN_eq]
    omega
  have hN_lin : N = linearFun m c (m + c + 1) + 1 := by
    dsimp only [N]
    rw [hr_eq]
  have h26_inst :
      ∀ (k : ℕ) (hk : 1 ≤ k), k = linearFun m c (m + c + 1) + 1 →
        (finiteJacoGraph m c k).maxDegree = linearFun m c (m + c + 1) ∧
          (primeJaconian m c k hk).1 + 1 = m + c + 1 := by
    rintro k hk rfl
    have h26 := thm26_smallest_unique_jaconian hm c
    dsimp only at h26
    refine ⟨h26.1, ?_⟩
    have hmem := primeJaconian_mem_jaconianSet m c _ hk
    rw [h26.2.1, Finset.mem_singleton] at hmem
    rw [hmem]
    dsimp only
    omega
  obtain ⟨hmax, hp_val'⟩ := h26_inst N hN1 hN_lin
  have hp_val : (primeJaconian m c N hN1).1 + 1 = r := hp_val'.trans hr_eq.symm
  have hsat :
      (finiteJacoGraph m c N).degree (primeJaconian m c N hN1) =
        linearFun m c ((primeJaconian m c N hN1).1 + 1) := by
    rw [primeJaconian_degree_eq_maxDegree, hp_val, hr_eq]
    exact hmax
  have h32 := (thm32_saturated_rootOutDeg hm c N hN1 hsat).2.2
  rw [hp_val] at h32
  have hsplit :
      ∑ i ∈ Finset.Icc 1 r, rootJacoOutDeg m c i =
        (∑ i ∈ Finset.Icc 1 (m + c), rootJacoOutDeg m c i) + rootJacoOutDeg m c r := by
    rw [hr_eq, sum_Icc_one_succ]
  have hprefix :
      ∑ i ∈ Finset.Icc 1 (m + c), rootJacoOutDeg m c i =
        (m + c + 1).choose 2 + (m * (m + c) * (m + c - 1)) / 2 := by
    have hcongr :
        ∑ i ∈ Finset.Icc 1 (m + c), rootJacoOutDeg m c i =
          ∑ i ∈ Finset.Icc 1 (m + c), ((m + c - (i - 1)) + m * (i - 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [rootJacoOutDeg_def, jacoInDeg_eq_sub_one_of_le hm c hi.1 (by omega)]
      have hmul : m * i = m * (i - 1) + m := by
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.mul_succ]
      have hmul_le : i - 1 ≤ m * (i - 1) := Nat.le_mul_of_pos_left _ hm
      omega
    have hbij :
        ∑ i ∈ Finset.Icc 1 (m + c), ((m + c - (i - 1)) + m * (i - 1)) =
          ∑ j ∈ Finset.range (m + c), ((m + c - j) + m * j) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1)
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          rw [Finset.mem_Icc] at hi₁ hi₂
          omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega),
          Nat.add_sub_cancel j 1⟩)
        (fun _ _ ↦ rfl)
    rw [hcongr, hbij, sum_range_sub_plus_mul]
  have hlast : rootJacoOutDeg m c r = N - r := by
    rw [rootJacoOutDeg_def, jacoInDeg_eq_sub_one_of_le hm c (by omega) (by omega)]
    dsimp only [N]
    rw [linearFun_apply]
    omega
  have hcombine :
      (N - r) * (N - r - 1) / 2 + (N - r) =
        (linearFun m c r - linearFun m c 1 + 1).choose 2 := by
    have hdiff : N - r = linearFun m c r - linearFun m c 1 := by
      dsimp only [N, r]
      omega
    rw [← Nat.choose_two_right (N - r)]
    nth_rw 2 [← Nat.choose_one_right (N - r)]
    rw [add_comm, ← Nat.choose_succ_succ (N - r) 1, hdiff]
  have hlin1 : linearFun m c 1 = m + c := by rw [linearFun_apply, mul_one]
  rw [← hlin1] at hprefix hsplit
  have hmain :
      #(finiteJacoGraph m c N).edgeFinset =
        (linearFun m c 1 + 1).choose 2 +
          (linearFun m c r - linearFun m c 1 + 1).choose 2 +
          (m * linearFun m c 1 * (linearFun m c 1 - 1)) / 2 := by
    rw [h32, hsplit, hprefix, hlast]
    calc
      (N - r) * (N - r - 1) / 2 +
          ((linearFun m c 1 + 1).choose 2 +
            m * linearFun m c 1 * (linearFun m c 1 - 1) / 2 + (N - r))
          = (linearFun m c 1 + 1).choose 2 + ((N - r) * (N - r - 1) / 2 + (N - r)) +
              m * linearFun m c 1 * (linearFun m c 1 - 1) / 2 := by
            omega
      _ = (linearFun m c 1 + 1).choose 2 +
            (linearFun m c r - linearFun m c 1 + 1).choose 2 +
            m * linearFun m c 1 * (linearFun m c 1 - 1) / 2 := by
            rw [hcombine]
  have hlin_r_sub : linearFun m c r - linearFun m c 1 + 1 = m ^ 2 + m * c + 1 := by
    rw [linearFun_apply, linearFun_apply, mul_one, hr_eq]
    have hadd : m * (m + c + 1) + c = m ^ 2 + m * c + m + c := by ring
    omega
  refine ⟨hmain, ?_⟩
  rw [← hN_eq, hmain, hlin_r_sub, hlin1]

end Theorem38

end Papers.arxiv_1506_06538
