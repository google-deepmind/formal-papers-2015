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

public import Papers.arxiv_1506_06538.RootJacoGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite Linear Jaco Graphs, Jaconian Vertices, and Hope Subgraphs

This module formalizes Section 2 of Kok, Susanth, and Kalayathankal, *A Study on Linear Jaco
Graphs* (`arXiv:1506.06538v1`, `Linear_Function_Jaco__V2.tex`), constructing the finite
`(m, c)`-linear Jaco digraph `finiteJacoDigraph m c n : Digraph (Fin n)` and its underlying
simple graph `finiteJacoGraph m c n : SimpleGraph (Fin n)`, deriving exact in-degree, out-degree,
and simple-graph degree formulas, defining the Jaconian set `jaconianSet`, prime Jaconian vertex
`primeJaconian`, and Hope subgraph `hopeSubgraph`, and proving all structural properties,
illustrations, and extremal theorems under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1506_06538.finiteJacoDigraph`,
  `Papers.arxiv_1506_06538.finiteJacoGraph`: finite linear Jaco digraph and simple graph on
  `Fin n`, with orientation, acyclicity, induced isomorphism to `rootJacoDigraph`, and degree laws.
- `Papers.arxiv_1506_06538.finiteJacoOutDeg`,
  `Papers.arxiv_1506_06538.finiteJacoDigraph_inDegree`,
  `Papers.arxiv_1506_06538.finiteJacoDigraph_outDegree`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_degree_eq`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_degree_eq_min_jacoSeq`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_degree_mono`: exact finite degree formulas.
- `Papers.arxiv_1506_06538.jaconianSet`, `Papers.arxiv_1506_06538.primeJaconian`,
  `Papers.arxiv_1506_06538.hopeVerts`, `Papers.arxiv_1506_06538.hopeSubgraph`,
  `Papers.arxiv_1506_06538.hopeSubgraph_isClique`,
  `Papers.arxiv_1506_06538.hopeSubgraph_card_edgeFinset`: Jaconian set, prime Jaconian vertex,
  and completeness and edge count of the Hope subgraph.
- `Papers.arxiv_1506_06538.property1_saturation_prefix`,
  `Papers.arxiv_1506_06538.property2_maxDegree_mono`,
  `Papers.arxiv_1506_06538.property3_minDegree_le`,
  `Papers.arxiv_1506_06538.property4_inDegree_eq_prefix_degree`: the four structural properties.
- `Papers.arxiv_1506_06538.illustration1_degrees`,
  `Papers.arxiv_1506_06538.finiteJacoGraph_eq_top_of_le`,
  `Papers.arxiv_1506_06538.lemma21_maxDegree`,
  `Papers.arxiv_1506_06538.prop22_repaired`,
  `Papers.arxiv_1506_06538.primeJaconian_eq_of_degree_eq_and_adj_last`,
  `Papers.arxiv_1506_06538.unique_of_degree_eq_and_adj_last`,
  `Papers.arxiv_1506_06538.lemma24_adj_degree_diff_le`,
  `Papers.arxiv_1506_06538.prop25_primeJaconian_le`,
  `Papers.arxiv_1506_06538.maxDegree_succ_eq_or_eq_add_one`,
  `Papers.arxiv_1506_06538.thm26_smallest_unique_jaconian`: all Section 2 results and counterexample
  witnesses.

## Source correspondence

- `Linear_Function_Jaco__V2.tex` (`arXiv:1506.06538v1`), Section 2:
  - **Definition 2.1**: `finiteJacoDigraph`, `finiteJacoGraph`, `finiteJacoDigraph_iso_induce`,
    `finiteJacoDigraph_adj_iff`, `finiteJacoGraph_degree_le`.
  - **Definition 2.2**: `jaconianSet`.
  - **Definition 2.3**: `primeJaconian`.
  - **Definition 2.4**: `hopeVerts`, `hopeSubgraph`, `hopeSubgraph_isClique`,
    `hopeSubgraph_eq_top`, `hopeSubgraph_card_edgeFinset`.
  - **Property 1**: `property1_saturation_prefix`.
  - **Property 2**: `property2_maxDegree_mono`.
  - **Property 3**: `property3_minDegree_le`.
  - **Property 4**: `property4_inDegree_eq_prefix_degree`.
  - **Illustration 1**: `illustration1_degrees`, `illustration1_maxDegree`,
    `illustration1_jaconianSet`, `illustration1_primeJaconian`.
  - **Lemma 2.1**: `finiteJacoGraph_eq_top_of_le`, `lemma21_maxDegree`, `lemma21_jaconianSet`.
  - **Proposition 2.2**: `erratum_prop22_counterexample`, `prop22_repaired`.
  - **Lemma 2.3**: `primeJaconian_eq_of_degree_eq_and_adj_last`, `unique_of_degree_eq_and_adj_last`.
  - **Lemma 2.4**: `lemma24_adj_degree_diff_le`, `lemma24_m_zero_counterexample`.
  - **Proposition 2.5**: `prop25_primeJaconian_le`.
  - **Line 161 remark**: `maxDegree_succ_eq_or_eq_add_one`,
    `erratum_remark_maxDegree_jump_counterexample`.
  - **Theorem 2.6**: `thm26_smallest_unique_jaconian`.

## Formalization Notes

See `Papers/arxiv-1506.06538/README.md` (`## Formalization Notes`) for full discussion.
1. Proposition 2.2 (`arXiv:1506.06538v1`, lines 128–135) states its prime Jaconian and Jaconian-set
   claims for `J_{f(i)}(f(x))` (`1 ≤ i ≤ f(1)`), whereas its proof shifts to `J_{f(i)+1}(f(x))`.
   On `J_{f(1)}(f(x))`, the vertex `v_{f(1)+1}` lies outside the vertex set, and for
   `f(x) = x + 1` (`m = 1, c = 1`) at `i = 2`, `J_{f(2)}(f) = J_3(x + 1)` is `K_3` with prime
   Jaconian vertex `v_1` rather than `v_2` (`erratum_prop22_counterexample`). The repaired
   statement holds on `J_{f(i)+1}(f(x))` (`prop22_repaired`).
2. The remark after Proposition 2.5 (`arXiv:1506.06538v1`, line 161) states that when the maximum
   degree increases from `n` to `n + 1`, it increases by `m`. In fact `Δ(J_{n+1}(f(x)))` always
   equals `Δ(J_n(f(x)))` or `Δ(J_n(f(x))) + 1` (`maxDegree_succ_eq_or_eq_add_one`); for
   `f(x) = 2x` (`m = 2, c = 0`), `Δ(J_3(2x)) = 2` increases to `Δ(J_4(2x)) = 3 ≠ 2 + 2`
   (`erratum_remark_maxDegree_jump_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1506_06538

open Finset

section FiniteJacoGraphDefs

/-- The finite `(m, c)`-linear Jaco digraph on `Fin n`, induced from `rootJacoDigraph m c` via
the 1-based vertex map `u ↦ u.1 + 1`. -/
def finiteJacoDigraph (m c n : ℕ) : Digraph (Fin n) where
  Adj u v := (rootJacoDigraph m c).Adj u.1.succPNat v.1.succPNat

/-- Definitional unfolding of `finiteJacoDigraph`. -/
lemma finiteJacoDigraph_def (m c n : ℕ) :
    finiteJacoDigraph m c n =
      ⟨fun u v ↦ (rootJacoDigraph m c).Adj u.1.succPNat v.1.succPNat⟩ :=
  rfl

/-- Adjacency characterization for `finiteJacoDigraph` in terms of `rootJacoDigraph`. -/
@[simp, grind =] theorem finiteJacoDigraph_adj (m c n : ℕ) (u v : Fin n) :
    (finiteJacoDigraph m c n).Adj u v ↔
      (rootJacoDigraph m c).Adj u.1.succPNat v.1.succPNat :=
  .rfl

/-- Explicit arithmetic characterization of adjacency in `finiteJacoDigraph m c n`. -/
theorem finiteJacoDigraph_adj_iff (m c n : ℕ) (u v : Fin n) :
    (finiteJacoDigraph m c n).Adj u v ↔
      u.1 < v.1 ∧ v.1 + 1 ≤ m * (u.1 + 1) + c + (u.1 + 1) - jacoInDeg m c (u.1 + 1) := by
  simp only [finiteJacoDigraph_adj, rootJacoDigraph_adj, Nat.succPNat_coe, Nat.succ_eq_add_one,
    Nat.add_lt_add_iff_right]

/-- Adjacency characterization of `finiteJacoDigraph m c n` using `linearFun`. -/
theorem finiteJacoDigraph_adj_iff_linearFun (m c n : ℕ) (u v : Fin n) :
    (finiteJacoDigraph m c n).Adj u v ↔
      u < v ∧
        v.1 + 1 ≤ linearFun m c (u.1 + 1) + (u.1 + 1) - jacoInDeg m c (u.1 + 1) := by
  rw [finiteJacoDigraph_adj_iff, Fin.lt_def, linearFun_apply]

/-- Decidability of adjacency in `finiteJacoDigraph m c n`. -/
instance instDecidableRelFiniteJacoDigraphAdj (m c n : ℕ) :
    DecidableRel (finiteJacoDigraph m c n).Adj :=
  fun u v ↦ decidable_of_iff _ (finiteJacoDigraph_adj_iff m c n u v).symm

/-- Canonical digraph isomorphism between `finiteJacoDigraph m c n` and the induced subdigraph
of `rootJacoDigraph m c` on `{v : ℕ+ | (v : ℕ) ≤ n}`. -/
def finiteJacoDigraph_iso_induce (m c n : ℕ) :
    Digraph.Iso (finiteJacoDigraph m c n)
      ((rootJacoDigraph m c).induce {v : ℕ+ | (v : ℕ) ≤ n}) where
  toFun u := ⟨u.1.succPNat, u.isLt⟩
  invFun v :=
    ⟨(v.1 : ℕ) - 1, by
      have h1 : 0 < (v.1 : ℕ) := v.1.pos
      have h2 : (v.1 : ℕ) ≤ n := v.2
      omega⟩
  left_inv u := Fin.ext (by simp)
  right_inv v := Subtype.ext (PNat.eq (by have h1 : 0 < (v.1 : ℕ) := v.1.pos; dsimp; omega))
  map_rel_iff' := Digraph.induce_adj

/-- Evaluation of `finiteJacoDigraph_iso_induce`. -/
@[simp] theorem finiteJacoDigraph_iso_induce_apply (m c n : ℕ) (u : Fin n) :
    ((finiteJacoDigraph_iso_induce m c n u : {v : ℕ+ | (v : ℕ) ≤ n}) : ℕ+) =
      u.1.succPNat :=
  rfl

/-- Evaluation of `(finiteJacoDigraph_iso_induce m c n).symm`. -/
@[simp] theorem finiteJacoDigraph_iso_induce_symm_apply (m c n : ℕ)
    (v : {v : ℕ+ | (v : ℕ) ≤ n}) :
    ((finiteJacoDigraph_iso_induce m c n).symm v).1 = (v.1 : ℕ) - 1 :=
  rfl

/-- Every finite linear Jaco digraph is oriented (asymmetric). -/
theorem finiteJacoDigraph_isOriented (m c n : ℕ) : (finiteJacoDigraph m c n).IsOriented :=
  fun _ _ huv hvu ↦
    rootJacoDigraph_isOriented m c huv hvu

/-- Every finite linear Jaco digraph is loopless. -/
theorem finiteJacoDigraph_isLoopless (m c n : ℕ) : (finiteJacoDigraph m c n).IsLoopless :=
  (finiteJacoDigraph_isOriented m c n).isLoopless

/-- Every finite linear Jaco digraph is acyclic. -/
theorem finiteJacoDigraph_isAcyclic (m c n : ℕ) : (finiteJacoDigraph m c n).IsAcyclic :=
  (finiteJacoDigraph_iso_induce m c n).isAcyclic_iff.mpr
    ((rootJacoDigraph_isAcyclic m c).induce _)

/-- If `(i, k)` is an arc of `finiteJacoDigraph m c n` and `i < j < k`, then `(j, k)` is also an
arc. This holds for all `m, c, n : ℕ`, including `m = 0`. -/
theorem finiteJacoDigraph_adj_of_between (m c n : ℕ) {i j k : Fin n}
    (hik : (finiteJacoDigraph m c n).Adj i k) (hij : i < j) (hjk : j < k) :
    (finiteJacoDigraph m c n).Adj j k := by
  rw [finiteJacoDigraph_adj] at hik ⊢
  refine rootJacoDigraph_adj_of_between m c hik ?_ ?_
  · exact (PNat.coe_lt_coe _ _).mp (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
  · exact (PNat.coe_lt_coe _ _).mp (Nat.add_lt_add_right (Fin.lt_def.mp hjk) 1)

/-- The underlying simple graph `J_n^*(f)` of the finite linear Jaco digraph `finiteJacoDigraph`.
-/
def finiteJacoGraph (m c n : ℕ) : SimpleGraph (Fin n) :=
  (finiteJacoDigraph m c n).toSimpleGraphInclusive

/-- Definitional unfolding of `finiteJacoGraph`. -/
lemma finiteJacoGraph_def (m c n : ℕ) :
    finiteJacoGraph m c n = (finiteJacoDigraph m c n).toSimpleGraphInclusive :=
  rfl

/-- Adjacency in `finiteJacoGraph m c n` holds iff one of the two directed arcs is present in
`finiteJacoDigraph m c n`. -/
@[simp, grind =] theorem finiteJacoGraph_adj (m c n : ℕ) (u v : Fin n) :
    (finiteJacoGraph m c n).Adj u v ↔
      (finiteJacoDigraph m c n).Adj u v ∨ (finiteJacoDigraph m c n).Adj v u := by
  rw [finiteJacoGraph_def, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with huv | hvu
  · exact (finiteJacoDigraph_isLoopless m c n).ne_of_adj huv
  · exact ((finiteJacoDigraph_isLoopless m c n).ne_of_adj hvu).symm

/-- For ordered vertices `u < v`, undirected adjacency in `finiteJacoGraph m c n` coincides with
directed adjacency `u → v` in `finiteJacoDigraph m c n`. -/
theorem finiteJacoGraph_adj_iff_lt (m c n : ℕ) {u v : Fin n} (huv : u < v) :
    (finiteJacoGraph m c n).Adj u v ↔ (finiteJacoDigraph m c n).Adj u v := by
  rw [finiteJacoGraph_adj]
  refine ⟨fun h ↦ h.elim id fun hvu ↦ ?_, Or.inl⟩
  rw [finiteJacoDigraph_adj_iff] at hvu
  have hlt : u.1 < v.1 := Fin.lt_def.mp huv
  omega

/-- Decidability of adjacency in `finiteJacoGraph m c n`. -/
instance instDecidableRelFiniteJacoGraphAdj (m c n : ℕ) :
    DecidableRel (finiteJacoGraph m c n).Adj :=
  fun u v ↦ decidable_of_iff _ (finiteJacoGraph_adj m c n u v).symm

/-- `finiteJacoDigraph m c n` is a digraph orientation of `finiteJacoGraph m c n`. -/
theorem finiteJacoDigraph_isOrientationOf (m c n : ℕ) :
    (finiteJacoDigraph m c n).IsOrientationOf (finiteJacoGraph m c n) :=
  ⟨finiteJacoDigraph_isOriented m c n, rfl⟩

end FiniteJacoGraphDefs

section FiniteJacoDegrees

/-- In `finiteJacoDigraph m c n`, the in-degree of vertex `v` equals `jacoInDeg m c (v.1 + 1)`.
-/
theorem finiteJacoDigraph_inDegree (m c n : ℕ) (v : Fin n) :
    (finiteJacoDigraph m c n).inDegree v = jacoInDeg m c (v.1 + 1) := by
  rw [Digraph.inDegree_def]
  let f : Fin n → ℕ+ := fun u ↦ u.1.succPNat
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have hval := congrArg PNat.val heq
    exact Fin.ext (by simpa [f] using hval)
  have himg :
      f '' (finiteJacoDigraph m c n).inNeighborSet v =
        (rootJacoDigraph m c).inNeighborSet v.1.succPNat := by
    ext w
    simp only [Set.mem_image, Digraph.mem_inNeighborSet_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hw
      rw [rootJacoDigraph_adj] at hw
      have hlt : (w : ℕ) < v.1 + 1 := hw.1
      have hw_pos : 1 ≤ (w : ℕ) := w.pos
      have hu_lt : (w : ℕ) - 1 < n := by
        have hv_lt := v.isLt
        omega
      refine ⟨⟨(w : ℕ) - 1, hu_lt⟩, ?_, PNat.eq (by dsimp [f]; omega)⟩
      have hw_eq : (w : ℕ) - 1 + 1 = (w : ℕ) := by omega
      rw [finiteJacoDigraph_adj, rootJacoDigraph_adj]
      simpa [hw_eq] using hw
  rw [← Set.ncard_image_of_injective _ hf_inj, himg]
  exact rootJacoDigraph_inDegree_ncard m c v.1.succPNat

/-- The finite out-degree `min (n - k) (rootJacoOutDeg m c k)` of vertex index `k` in a finite
linear Jaco digraph on `n` vertices. -/
def finiteJacoOutDeg (m c n k : ℕ) : ℕ := min (n - k) (rootJacoOutDeg m c k)

/-- Definitional unfolding of `finiteJacoOutDeg`. -/
lemma finiteJacoOutDeg_def (m c n k : ℕ) :
    finiteJacoOutDeg m c n k = min (n - k) (rootJacoOutDeg m c k) :=
  rfl

/-- Evaluation of `finiteJacoOutDeg`. -/
@[simp] theorem finiteJacoOutDeg_apply (m c n k : ℕ) :
    finiteJacoOutDeg m c n k = min (n - k) (rootJacoOutDeg m c k) :=
  rfl

/-- In `finiteJacoDigraph m c n`, the out-degree of vertex `v` equals
`finiteJacoOutDeg m c n (v.1 + 1)`. -/
theorem finiteJacoDigraph_outDegree (m c n : ℕ) (v : Fin n) :
    (finiteJacoDigraph m c n).outDegree v = finiteJacoOutDeg m c n (v.1 + 1) := by
  rw [Digraph.outDegree_def]
  let g : Fin n → ℕ := fun w ↦ w.1 + 1
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ heq
    exact Fin.ext (by dsimp [g] at heq; omega)
  have hle_lin := jacoInDeg_le_linearFun m c (v.1 + 1)
  have hbound :
      m * (v.1 + 1) + c + (v.1 + 1) - jacoInDeg m c (v.1 + 1) =
        (v.1 + 1) + rootJacoOutDeg m c (v.1 + 1) := by
    rw [rootJacoOutDeg_def]
    omega
  have himg :
      g '' (finiteJacoDigraph m c n).outNeighborSet v =
        ↑(Finset.Ioc (v.1 + 1) (min n (v.1 + 1 + rootJacoOutDeg m c (v.1 + 1)))) := by
    ext r
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, finiteJacoDigraph_adj_iff,
      hbound, Finset.mem_coe, Finset.mem_Ioc]
    constructor
    · rintro ⟨w, ⟨hvw, hr⟩, rfl⟩
      have hwn : w.1 + 1 ≤ n := w.isLt
      exact ⟨by dsimp [g]; omega, le_min hwn hr⟩
    · rintro ⟨hvr, hr⟩
      have hrn : r ≤ n := hr.trans (min_le_left _ _)
      have hrr : r ≤ v.1 + 1 + rootJacoOutDeg m c (v.1 + 1) := hr.trans (min_le_right _ _)
      refine ⟨⟨r - 1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by dsimp [g]; omega⟩
  rw [← Set.ncard_image_of_injective _ hg_inj, himg, Set.ncard_coe_finset, Nat.card_Ioc,
    finiteJacoOutDeg_def]
  omega

/-- General degree formula in `finiteJacoGraph m c n` valid for all `m, c, n : ℕ`. -/
theorem finiteJacoGraph_degree_eq (m c n : ℕ) (v : Fin n) :
    (finiteJacoGraph m c n).degree v =
      min (n - (v.1 + 1) + jacoInDeg m c (v.1 + 1)) (linearFun m c (v.1 + 1)) := by
  have hsum := (finiteJacoDigraph_isOrientationOf m c n).outDegree_add_inDegree v
  rw [← hsum, finiteJacoDigraph_outDegree, finiteJacoDigraph_inDegree, finiteJacoOutDeg_def]
  have htot := rootJacoOutDeg_add_jacoInDeg m c (v.1 + 1)
  omega

/-- Simplified degree formula in `finiteJacoGraph m c n` using `jacoSeq` for `1 ≤ m`. -/
theorem finiteJacoGraph_degree_eq_min_jacoSeq {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (v : Fin n) :
    (finiteJacoGraph m c n).degree v =
      min (n - jacoSeq m c (v.1 + 1)) (linearFun m c (v.1 + 1)) := by
  rw [finiteJacoGraph_degree_eq, jacoInDeg_eq_sub_jacoSeq hm c (Nat.succ_pos v.1)]
  have hseq := jacoSeq_le_self m c (v.1 + 1)
  have hvn : v.1 + 1 ≤ n := v.isLt
  have heq : n - (v.1 + 1) + (v.1 + 1 - jacoSeq m c (v.1 + 1)) = n - jacoSeq m c (v.1 + 1) := by
    omega
  rw [heq]

/-- Every vertex `v : Fin n` in `finiteJacoGraph m c n` has degree at most
`linearFun m c (v.1 + 1)`. -/
theorem finiteJacoGraph_degree_le (m c n : ℕ) (v : Fin n) :
    (finiteJacoGraph m c n).degree v ≤ linearFun m c (v.1 + 1) := by
  rw [finiteJacoGraph_degree_eq]
  exact min_le_right _ _

/-- Characterization of when vertex `v` attains its full linear target degree
`linearFun m c (v.1 + 1)` in `finiteJacoGraph m c n`. -/
theorem finiteJacoGraph_degree_eq_linearFun_iff (m c n : ℕ) (v : Fin n) :
    (finiteJacoGraph m c n).degree v = linearFun m c (v.1 + 1) ↔
      linearFun m c (v.1 + 1) + (v.1 + 1) - jacoInDeg m c (v.1 + 1) ≤ n := by
  rw [finiteJacoGraph_degree_eq]
  have hle_lin := jacoInDeg_le_linearFun m c (v.1 + 1)
  have hle_self := jacoInDeg_le_self m c (v.1 + 1)
  have hvn : v.1 + 1 ≤ n := v.isLt
  rw [linearFun_apply]
  omega

/-- For `1 ≤ m`, characterization of target-degree attainment in terms of `jacoSeq`. -/
theorem finiteJacoGraph_degree_eq_linearFun_iff_jacoSeq {m : ℕ} (hm : 1 ≤ m) (c n : ℕ)
    (v : Fin n) :
    (finiteJacoGraph m c n).degree v = linearFun m c (v.1 + 1) ↔
      linearFun m c (v.1 + 1) + jacoSeq m c (v.1 + 1) ≤ n := by
  rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n v]
  have hseq := jacoSeq_le_self m c (v.1 + 1)
  have hvn : v.1 + 1 ≤ n := v.isLt
  omega

/-- Vertex degrees in `finiteJacoGraph m c n` are monotone nondecreasing as `n` increases. -/
theorem finiteJacoGraph_degree_mono (m c : ℕ) {k n : ℕ} (hkn : k ≤ n) (v : Fin k) :
    (finiteJacoGraph m c k).degree v ≤
      (finiteJacoGraph m c n).degree ⟨v.1, Nat.lt_of_lt_of_le v.isLt hkn⟩ := by
  rw [finiteJacoGraph_degree_eq, finiteJacoGraph_degree_eq]
  dsimp only
  omega

end FiniteJacoDegrees

section JaconianAndHope

/-- The Jaconian set of `finiteJacoGraph m c n`: all vertices attaining the maximum degree. -/
def jaconianSet (m c n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ (finiteJacoGraph m c n).degree v = (finiteJacoGraph m c n).maxDegree

/-- Definitional unfolding of `jaconianSet`. -/
lemma jaconianSet_def (m c n : ℕ) :
    jaconianSet m c n =
      Finset.univ.filter fun v ↦
        (finiteJacoGraph m c n).degree v = (finiteJacoGraph m c n).maxDegree :=
  rfl

/-- Membership characterization for `jaconianSet`. -/
@[simp] theorem mem_jaconianSet_iff (m c n : ℕ) (v : Fin n) :
    v ∈ jaconianSet m c n ↔
      (finiteJacoGraph m c n).degree v = (finiteJacoGraph m c n).maxDegree := by
  simp [jaconianSet_def]

/-- For every `1 ≤ n`, the Jaconian set `jaconianSet m c n` is nonempty. -/
theorem jaconianSet_nonempty (m c n : ℕ) (hn : 1 ≤ n) : (jaconianSet m c n).Nonempty := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := (finiteJacoGraph m c n).exists_maximal_degree_vertex
  exact ⟨v, (mem_jaconianSet_iff m c n v).mpr hv.symm⟩

/-- The prime Jaconian vertex of `finiteJacoGraph m c n` (`1 ≤ n`): the lowest-indexed vertex
in `jaconianSet m c n`. -/
def primeJaconian (m c n : ℕ) (hn : 1 ≤ n) : Fin n :=
  (jaconianSet m c n).min' (jaconianSet_nonempty m c n hn)

/-- Definitional unfolding of `primeJaconian`. -/
lemma primeJaconian_def (m c n : ℕ) (hn : 1 ≤ n) :
    primeJaconian m c n hn = (jaconianSet m c n).min' (jaconianSet_nonempty m c n hn) :=
  rfl

/-- The prime Jaconian vertex belongs to `jaconianSet m c n`. -/
theorem primeJaconian_mem_jaconianSet (m c n : ℕ) (hn : 1 ≤ n) :
    primeJaconian m c n hn ∈ jaconianSet m c n :=
  Finset.min'_mem _ (jaconianSet_nonempty m c n hn)

/-- The prime Jaconian vertex attains `maxDegree` in `finiteJacoGraph m c n`. -/
theorem primeJaconian_degree_eq_maxDegree (m c n : ℕ) (hn : 1 ≤ n) :
    (finiteJacoGraph m c n).degree (primeJaconian m c n hn) =
      (finiteJacoGraph m c n).maxDegree :=
  (mem_jaconianSet_iff m c n _).mp (primeJaconian_mem_jaconianSet m c n hn)

/-- Every vertex in `jaconianSet m c n` is at least `primeJaconian m c n hn`. -/
theorem primeJaconian_le_of_mem (m c n : ℕ) (hn : 1 ≤ n) {v : Fin n}
    (hv : v ∈ jaconianSet m c n) : primeJaconian m c n hn ≤ v :=
  Finset.min'_le _ v hv

/-- Every vertex strictly preceding `primeJaconian m c n hn` has degree strictly less than
`maxDegree`. -/
theorem degree_lt_maxDegree_of_lt_primeJaconian (m c n : ℕ) (hn : 1 ≤ n) {v : Fin n}
    (hv : v < primeJaconian m c n hn) :
    (finiteJacoGraph m c n).degree v < (finiteJacoGraph m c n).maxDegree := by
  refine lt_of_le_of_ne ((finiteJacoGraph m c n).degree_le_maxDegree v) fun heq ↦ ?_
  have hle := primeJaconian_le_of_mem m c n hn ((mem_jaconianSet_iff m c n v).mpr heq)
  exact not_le_of_gt hv hle

/-- The vertex set of the Hope subgraph: all vertices strictly following `primeJaconian`. -/
def hopeVerts (m c n : ℕ) (hn : 1 ≤ n) : Set (Fin n) :=
  {w : Fin n | primeJaconian m c n hn < w}

/-- Definitional unfolding of `hopeVerts`. -/
lemma hopeVerts_def (m c n : ℕ) (hn : 1 ≤ n) :
    hopeVerts m c n hn = {w : Fin n | primeJaconian m c n hn < w} :=
  rfl

/-- Membership characterization for `hopeVerts`. -/
@[simp] theorem mem_hopeVerts_iff (m c n : ℕ) (hn : 1 ≤ n) (w : Fin n) :
    w ∈ hopeVerts m c n hn ↔ primeJaconian m c n hn < w :=
  .rfl

/-- Decidability of membership in `hopeVerts m c n hn`. -/
instance instDecidablePredMemHopeVerts (m c n : ℕ) (hn : 1 ≤ n) :
    DecidablePred (· ∈ hopeVerts m c n hn) :=
  fun w ↦ decidable_of_iff (primeJaconian m c n hn < w) (mem_hopeVerts_iff m c n hn w).symm

/-- `Fintype` instance on `hopeVerts m c n hn`. -/
instance instFintypeHopeVerts (m c n : ℕ) (hn : 1 ≤ n) : Fintype (hopeVerts m c n hn) :=
  Subtype.fintype _

/-- The number of vertices in the Hope subgraph is `n - ((primeJaconian m c n hn).1 + 1)`. -/
theorem ncard_hopeVerts (m c n : ℕ) (hn : 1 ≤ n) :
    (hopeVerts m c n hn).ncard = n - ((primeJaconian m c n hn).1 + 1) := by
  let p := primeJaconian m c n hn
  have himg :
      Fin.val '' hopeVerts m c n hn = ↑(Finset.Ico (p.1 + 1) n) := by
    ext k
    simp only [Set.mem_image, mem_hopeVerts_iff, Fin.lt_def, Finset.mem_coe, Finset.mem_Ico]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by change p.1 + 1 ≤ w.1; omega, w.isLt⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨k, hhi⟩, by change p.1 < k; omega, rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective, himg, Set.ncard_coe_finset,
    Nat.card_Ico]

/-- The Hope subgraph `H_n(f)` of `finiteJacoGraph m c n`, induced on `hopeVerts m c n hn`. -/
def hopeSubgraph (m c n : ℕ) (hn : 1 ≤ n) : SimpleGraph (hopeVerts m c n hn) :=
  (finiteJacoGraph m c n).induce (hopeVerts m c n hn)

/-- Definitional unfolding of `hopeSubgraph`. -/
lemma hopeSubgraph_def (m c n : ℕ) (hn : 1 ≤ n) :
    hopeSubgraph m c n hn = (finiteJacoGraph m c n).induce (hopeVerts m c n hn) :=
  rfl

/-- Adjacency in `hopeSubgraph m c n hn` coincides with adjacency in `finiteJacoGraph m c n`. -/
@[simp] theorem hopeSubgraph_adj (m c n : ℕ) (hn : 1 ≤ n) (u v : hopeVerts m c n hn) :
    (hopeSubgraph m c n hn).Adj u v ↔ (finiteJacoGraph m c n).Adj u.1 v.1 :=
  .rfl

/-- Decidability of adjacency in `hopeSubgraph m c n hn`. -/
instance instDecidableRelHopeSubgraphAdj (m c n : ℕ) (hn : 1 ≤ n) :
    DecidableRel (hopeSubgraph m c n hn).Adj :=
  fun u v ↦ decidable_of_iff _ (hopeSubgraph_adj m c n hn u v).symm

private theorem primeJaconian_reach_ge_sub_one {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n) :
    n ≤ m * ((primeJaconian m c n hn).1 + 1) + c +
      jacoSeq m c ((primeJaconian m c n hn).1 + 1) + 1 := by
  by_contra hlt
  have hgt :
      m * ((primeJaconian m c n hn).1 + 1) + c +
        jacoSeq m c ((primeJaconian m c n hn).1 + 1) + 2 ≤ n := by
    omega
  set p := primeJaconian m c n hn
  have hseq_pos : 1 ≤ jacoSeq m c (p.1 + 1) := jacoSeq_pos hm c (Nat.succ_pos p.1)
  have hmul : p.1 + 1 ≤ m * (p.1 + 1) := Nat.le_mul_of_pos_left (p.1 + 1) hm
  let u : Fin n := ⟨p.1 + 1, by omega⟩
  have hdeg_u :
      (finiteJacoGraph m c n).degree u =
        min (n - jacoSeq m c (p.1 + 2)) (linearFun m c (p.1 + 2)) :=
    finiteJacoGraph_degree_eq_min_jacoSeq hm c n u
  have hstep :
      jacoSeq m c (p.1 + 2) = jacoSeq m c (p.1 + 1) ∨
        jacoSeq m c (p.1 + 2) = jacoSeq m c (p.1 + 1) + 1 :=
    jacoSeq_step hm c (p.1 + 1)
  have hmul_step : m * (p.1 + 2) = m * (p.1 + 1) + m := Nat.mul_succ m (p.1 + 1)
  have hlin_u : linearFun m c (p.1 + 1) + 1 ≤ linearFun m c (p.1 + 2) := by
    rw [linearFun_apply, linearFun_apply, hmul_step]
    omega
  have hn_u : linearFun m c (p.1 + 1) + 1 ≤ n - jacoSeq m c (p.1 + 2) := by
    rw [linearFun_apply]
    rcases hstep with h | h <;> rw [h] <;> omega
  have hgt_deg :
      linearFun m c (p.1 + 1) < (finiteJacoGraph m c n).degree u := by
    rw [hdeg_u]
    exact lt_min hn_u hlin_u
  have hle_p : (finiteJacoGraph m c n).degree p ≤ linearFun m c (p.1 + 1) :=
    finiteJacoGraph_degree_le m c n p
  have hle_max : (finiteJacoGraph m c n).degree u ≤ (finiteJacoGraph m c n).maxDegree :=
    (finiteJacoGraph m c n).degree_le_maxDegree u
  rw [← primeJaconian_degree_eq_maxDegree m c n hn] at hle_max
  exact absurd (hle_max.trans hle_p) (not_le_of_gt hgt_deg)

/-- For `1 ≤ m`, the Hope vertex set `hopeVerts m c n hn` forms a clique in
`finiteJacoGraph m c n`. -/
theorem hopeSubgraph_isClique {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n) :
    (finiteJacoGraph m c n).IsClique (hopeVerts m c n hn) := by
  intro u hu w hw hne
  change primeJaconian m c n hn < u at hu
  change primeJaconian m c n hn < w at hw
  have hreach := primeJaconian_reach_ge_sub_one hm c n hn
  have hadj_of_lt : ∀ {a b : Fin n},
      primeJaconian m c n hn < a → a < b → (finiteJacoGraph m c n).Adj a b := by
    intro a b ha hab
    rw [finiteJacoGraph_adj_iff_lt m c n hab, finiteJacoDigraph_adj_iff]
    refine ⟨Fin.lt_def.mp hab, ?_⟩
    rw [jacoInDeg_eq_sub_jacoSeq hm c (by omega : 1 ≤ a.1 + 1)]
    have hseq_le : jacoSeq m c (a.1 + 1) ≤ a.1 + 1 := jacoSeq_le_self m c (a.1 + 1)
    have hpa : (primeJaconian m c n hn).1 + 2 ≤ a.1 + 1 := by
      have := Fin.lt_def.mp ha
      omega
    have hmul :
        m * ((primeJaconian m c n hn).1 + 1) + m ≤ m * (a.1 + 1) := by
      have hmul' := Nat.mul_le_mul_left m hpa
      rw [Nat.mul_succ m _] at hmul'
      exact hmul'
    have hseq_mono :
        jacoSeq m c ((primeJaconian m c n hn).1 + 1) ≤ jacoSeq m c (a.1 + 1) :=
      jacoSeq_mono hm c (by omega)
    have hbn : b.1 + 1 ≤ n := b.isLt
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hadj_of_lt hu hlt
  · exact (hadj_of_lt hw hgt).symm

/-- For `1 ≤ m`, the Hope subgraph `hopeSubgraph m c n hn` is complete. -/
theorem hopeSubgraph_eq_top {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n) :
    hopeSubgraph m c n hn = ⊤ :=
  SimpleGraph.induce_eq_top.mpr (hopeSubgraph_isClique hm c n hn)

/-- For `1 ≤ m`, the number of edges in the Hope subgraph `hopeSubgraph m c n hn` is
`(n - ((primeJaconian m c n hn).1 + 1)).choose 2`. -/
theorem hopeSubgraph_card_edgeFinset {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (hn : 1 ≤ n) :
    #(hopeSubgraph m c n hn).edgeFinset =
      (n - ((primeJaconian m c n hn).1 + 1)).choose 2 := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, hopeSubgraph_eq_top hm c n hn,
    ← SimpleGraph.coe_edgeFinset (⊤ : SimpleGraph (hopeVerts m c n hn)), Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Set.fintypeCard_eq_ncard,
    ncard_hopeVerts]

/-- Saturation downward closure: if vertex `v` achieves its linear target degree
`linearFun m c (v.1 + 1)` in `finiteJacoGraph m c n`, then every earlier vertex `w ≤ v` also
achieves its linear target degree `linearFun m c (w.1 + 1)`. -/
theorem finiteJacoGraph_degree_eq_linearFun_of_le (m c n : ℕ) {v w : Fin n}
    (hv : (finiteJacoGraph m c n).degree v = linearFun m c (v.1 + 1)) (hwv : w ≤ v) :
    (finiteJacoGraph m c n).degree w = linearFun m c (w.1 + 1) := by
  rw [finiteJacoGraph_degree_eq_linearFun_iff] at hv ⊢
  have hmono := jacoReachBound_mono m c (Nat.add_le_add_right (Fin.le_def.mp hwv) 1)
  dsimp only at hmono
  rw [linearFun_apply] at hv ⊢
  exact hmono.trans hv

/-- If `primeJaconian m c n hn` attains its linear target degree `linearFun m c`, then every
vertex `w ≤ primeJaconian m c n hn` also attains its linear target degree. -/
theorem property1_saturation_prefix (m c n : ℕ) (hn : 1 ≤ n)
    (h : (finiteJacoGraph m c n).degree (primeJaconian m c n hn) =
      linearFun m c ((primeJaconian m c n hn).1 + 1)) :
    ∀ w ≤ primeJaconian m c n hn,
      (finiteJacoGraph m c n).degree w = linearFun m c (w.1 + 1) :=
  fun _ hw ↦ finiteJacoGraph_degree_eq_linearFun_of_le m c n h hw

/-- The maximum degree of `finiteJacoGraph m c` is monotone nondecreasing in the vertex count
`n`. -/
theorem property2_maxDegree_mono (m c : ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (finiteJacoGraph m c k).maxDegree ≤ (finiteJacoGraph m c n).maxDegree := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    obtain ⟨v, hv⟩ := (finiteJacoGraph m c k).exists_maximal_degree_vertex
    rw [hv]
    exact (finiteJacoGraph_degree_mono m c hkn v).trans
      ((finiteJacoGraph m c n).degree_le_maxDegree ⟨v.1, Nat.lt_of_lt_of_le v.isLt hkn⟩)

/-- The minimum degree of `finiteJacoGraph m c n` never exceeds `linearFun m c 1`. -/
theorem property3_minDegree_le (m c n : ℕ) :
    (finiteJacoGraph m c n).minDegree ≤ linearFun m c 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ((finiteJacoGraph m c n).minDegree_le_degree ⟨0, hn⟩).trans
      (finiteJacoGraph_degree_le m c n ⟨0, hn⟩)

/-- For `1 ≤ k ≤ n`, the in-degree of vertex `v_k` in `finiteJacoDigraph m c n` equals its
simple-graph degree in `finiteJacoGraph m c k`. -/
theorem property4_inDegree_eq_prefix_degree (m c : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (finiteJacoDigraph m c n).inDegree ⟨k - 1, by omega⟩ =
      (finiteJacoGraph m c k).degree ⟨k - 1, by omega⟩ := by
  rw [finiteJacoDigraph_inDegree, finiteJacoGraph_degree_eq]
  dsimp only
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1, Nat.sub_self, Nat.zero_add]
  exact (min_eq_left (by rw [linearFun_apply]; exact jacoInDeg_le_linearFun m c k)).symm

end JaconianAndHope

section Section2Results

private theorem jacoSeq_eq_one_of_le (m c : ℕ) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ m + c + 1) : jacoSeq m c k = 1 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk_gt
  · simp
  · refine (jacoSeq_eq_iff m c hk_gt le_rfl hk_gt).mpr ⟨fun j hj1 hjlt ↦ by omega, ?_⟩
    rw [jacoSeq_one]
    omega

private theorem jacoSeq_gt_one_of_gt {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {k : ℕ}
    (hk : m + c + 1 < k) : 2 ≤ jacoSeq m c k := by
  have hk2 : 2 ≤ k := by omega
  have hpos := jacoSeq_pos hm c (by omega : 1 ≤ k)
  have hlt := jacoSeq_lt_self hm c hk2
  have hchar := (jacoSeq_eq_iff m c hk2 hpos hlt).mp rfl
  by_contra hnot
  have h1 : jacoSeq m c k = 1 := by omega
  have hle := hchar.2
  rw [h1, jacoSeq_one] at hle
  omega

private theorem jacoSeq_m_add_c_add_two {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    jacoSeq m c (m + c + 2) = 2 := by
  refine (jacoSeq_eq_iff m c (by omega) (by decide) (by omega)).mpr ⟨fun j hj1 hj2 ↦ ?_, ?_⟩
  · obtain rfl : j = 1 := by omega
    rw [jacoSeq_one]
    omega
  · have h2 := jacoSeq_eq_one_of_le m c (by decide : 1 ≤ 2) (by omega : 2 ≤ m + c + 1)
    rw [h2]
    omega

/-- Vertex degrees of `finiteJacoGraph 2 1 11` (`f(x) = 2x + 1` on `11` vertices):
`[3, 5, 7, 9, 9, 9, 8, 8, 7, 7, 6]`. -/
theorem illustration1_degrees :
    (List.finRange 11).map (fun v ↦ (finiteJacoGraph 2 1 11).degree v) =
      [3, 5, 7, 9, 9, 9, 8, 8, 7, 7, 6] := by
  have hcongr :
      (List.finRange 11).map (fun v ↦ (finiteJacoGraph 2 1 11).degree v) =
        (List.finRange 11).map
          (fun v ↦ min (11 - jacoSeq 2 1 (v.1 + 1)) (linearFun 2 1 (v.1 + 1))) :=
    List.map_congr_left fun v _ ↦ finiteJacoGraph_degree_eq_min_jacoSeq (by decide) 1 11 v
  rw [hcongr]
  decide

/-- The maximum degree of `finiteJacoGraph 2 1 11` is `9`. -/
theorem illustration1_maxDegree : (finiteJacoGraph 2 1 11).maxDegree = 9 := by
  refine le_antisymm ?_ ?_
  · refine (finiteJacoGraph 2 1 11).maxDegree_le_of_forall_degree_le 9 fun v ↦ ?_
    rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide)]
    fin_cases v <;> decide
  · have hle := (finiteJacoGraph 2 1 11).degree_le_maxDegree ⟨3, by decide⟩
    rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide)] at hle
    exact (by decide : 9 ≤ min (11 - jacoSeq 2 1 4) (linearFun 2 1 4)).trans hle

/-- The Jaconian set of `finiteJacoGraph 2 1 11` is `{v₄, v₅, v₆}` (`{3, 4, 5}` in `Fin 11`).
-/
theorem illustration1_jaconianSet :
    jaconianSet 2 1 11 = {⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩} := by
  ext v
  rw [mem_jaconianSet_iff, illustration1_maxDegree,
    finiteJacoGraph_degree_eq_min_jacoSeq (by decide) 1 11 v]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases v <;> decide

/-- The prime Jaconian vertex of `finiteJacoGraph 2 1 11` is `v₄` (`⟨3, _⟩` in `Fin 11`). -/
theorem illustration1_primeJaconian :
    primeJaconian 2 1 11 (by decide) = ⟨3, by decide⟩ := by
  refine le_antisymm ?_ ?_
  · refine primeJaconian_le_of_mem 2 1 11 (by decide) ?_
    rw [illustration1_jaconianSet]
    simp
  · have hmem := primeJaconian_mem_jaconianSet 2 1 11 (by decide)
    rw [illustration1_jaconianSet] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> decide

/-- Whenever `n ≤ m + c + 1`, the simple graph `finiteJacoGraph m c n` is complete (`⊤`). -/
theorem finiteJacoGraph_eq_top_of_le (m c n : ℕ) (hn : n ≤ m + c + 1) :
    finiteJacoGraph m c n = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro u v hne
  have hlt_or : u < v ∨ v < u := lt_or_gt_of_ne hne
  have hadj_lt : ∀ {a b : Fin n}, a < b → (finiteJacoGraph m c n).Adj a b := by
    intro a b hab
    rw [finiteJacoGraph_adj_iff_lt m c n hab, finiteJacoDigraph_adj_iff]
    have hle := jacoInDeg_le_sub_one m c (a.1 + 1)
    have hbn : b.1 + 1 ≤ n := b.isLt
    have hmul : 1 ≤ m → m ≤ m * (a.1 + 1) := fun hm ↦
      (Nat.le_mul_of_pos_right m (Nat.succ_pos a.1)).trans' (by omega)
    refine ⟨Fin.lt_def.mp hab, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · omega
    · have hmul' := hmul hm
      omega
  exact hlt_or.elim hadj_lt fun hvu ↦ (hadj_lt hvu).symm

/-- For `1 ≤ i ≤ linearFun m c 1 + 1`, the maximum degree of `finiteJacoGraph m c i` is
`i - 1`. -/
theorem lemma21_maxDegree (m c i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ linearFun m c 1 + 1) :
    (finiteJacoGraph m c i).maxDegree = i - 1 := by
  have htop : finiteJacoGraph m c i = ⊤ := by
    apply finiteJacoGraph_eq_top_of_le
    rw [linearFun_apply, mul_one] at hi2
    exact hi2
  have hreg : (finiteJacoGraph m c i).IsRegularOfDegree (i - 1) := by
    intro v
    rw [← SimpleGraph.ncard_neighborSet, htop, SimpleGraph.ncard_neighborSet,
      SimpleGraph.complete_graph_degree, Fintype.card_fin]
  have hne : Nonempty (Fin i) := ⟨⟨0, hi1⟩⟩
  exact hreg.maxDegree_eq

/-- For `1 ≤ i ≤ linearFun m c 1 + 1`, every vertex of `finiteJacoGraph m c i` is Jaconian. -/
theorem lemma21_jaconianSet (m c i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ linearFun m c 1 + 1) :
    jaconianSet m c i = Finset.univ := by
  have htop : finiteJacoGraph m c i = ⊤ := by
    apply finiteJacoGraph_eq_top_of_le
    rw [linearFun_apply, mul_one] at hi2
    exact hi2
  have hmax : (finiteJacoGraph m c i).maxDegree = i - 1 := lemma21_maxDegree m c i hi1 hi2
  ext v
  simp only [mem_jaconianSet_iff, hmax, Finset.mem_univ, iff_true]
  rw [← SimpleGraph.ncard_neighborSet, htop, SimpleGraph.ncard_neighborSet,
    SimpleGraph.complete_graph_degree, Fintype.card_fin]

/-- Counterexample showing that the literal claim for `J_{f(i)}(f)` fails for `i = 2` when
`f(x) = x + 1` (`m = 1, c = 1`, where `f(2) = 3` gives `K_3` with prime Jaconian vertex `v₁ ≠ v₂`),
and that at `i = 1` the claimed vertex `v_{f(1)+1}` lies outside the `f(1)` vertices of
`J_{f(1)}(f)`. -/
theorem erratum_prop22_counterexample :
    (1 ≤ 2 ∧ 2 ≤ linearFun 1 1 1 ∧
      primeJaconian 1 1 (linearFun 1 1 2) (by decide) = ⟨0, by decide⟩ ∧
      (primeJaconian 1 1 (linearFun 1 1 2) (by decide)).1 + 1 ≠ 2) ∧
      ∀ m c : ℕ, Fintype.card (Fin (linearFun m c 1)) < linearFun m c 1 + 1 := by
  have hp : primeJaconian 1 1 (linearFun 1 1 2) (by decide) = ⟨0, by decide⟩ := by
    refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
    refine primeJaconian_le_of_mem 1 1 (linearFun 1 1 2) (by decide) ?_
    rw [lemma21_jaconianSet 1 1 (linearFun 1 1 2) (by decide) (by decide)]
    exact Finset.mem_univ _
  refine ⟨⟨by decide, by decide, hp, ?_⟩, fun m c ↦ by simp⟩
  rw [hp]
  decide

/-- Repaired characterization on `J_{f(i)+1}(f)` for `1 ≤ m` and `1 ≤ i ≤ linearFun m c 1`:
the maximum degree is `linearFun m c i`, the prime Jaconian vertex is `v_i` (`⟨i - 1, _⟩`),
and the Jaconian set consists precisely of vertices `w` with `i - 1 ≤ w.1 ≤ linearFun m c 1`. -/
theorem prop22_repaired {m : ℕ} (hm : 1 ≤ m) (c i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i ≤ linearFun m c 1) :
    let n := linearFun m c i + 1
    (finiteJacoGraph m c n).maxDegree = linearFun m c i ∧
      primeJaconian m c n (by
        have hlin : 1 ≤ linearFun m c i + 1 := by rw [linearFun_apply]; omega
        exact hlin) =
        ⟨i - 1, by
          have hmul : i ≤ m * i := Nat.le_mul_of_pos_left i hm
          have hlin : i - 1 < linearFun m c i + 1 := by rw [linearFun_apply]; omega
          exact hlin⟩ ∧
      ∀ w : Fin n, w ∈ jaconianSet m c n ↔ i - 1 ≤ w.1 ∧ w.1 ≤ linearFun m c 1 := by
  intro n
  have hn : 1 ≤ n := by dsimp only [n]; rw [linearFun_apply]; omega
  have hmc : linearFun m c 1 = m + c := by rw [linearFun_apply, mul_one]
  have hdeg_char :
      ∀ w : Fin n,
        (finiteJacoGraph m c n).degree w = linearFun m c i ↔
          i - 1 ≤ w.1 ∧ w.1 ≤ linearFun m c 1 := by
    intro w
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n w]
    by_cases hlow : w.1 + 1 < i
    · have hlin : linearFun m c (w.1 + 1) < linearFun m c i := by
        rw [linearFun_apply, linearFun_apply]
        have hmul : m * (w.1 + 1) < m * i := Nat.mul_lt_mul_of_pos_left hlow hm
        omega
      have hne : min (n - jacoSeq m c (w.1 + 1)) (linearFun m c (w.1 + 1)) ≠ linearFun m c i := by
        omega
      exact ⟨fun h ↦ False.elim (hne h), fun h ↦ by omega⟩
    · by_cases hmid : w.1 + 1 ≤ m + c + 1
      · have hseq1 : jacoSeq m c (w.1 + 1) = 1 :=
          jacoSeq_eq_one_of_le m c (Nat.succ_pos w.1) hmid
        have hn_sub : n - jacoSeq m c (w.1 + 1) = linearFun m c i := by
          dsimp only [n]
          rw [hseq1]
          omega
        have hlin_ge : linearFun m c i ≤ linearFun m c (w.1 + 1) := by
          rw [linearFun_apply, linearFun_apply]
          have hmul : m * i ≤ m * (w.1 + 1) := Nat.mul_le_mul_left m (by omega)
          omega
        rw [hn_sub, min_eq_left hlin_ge]
        exact ⟨fun _ ↦ ⟨by omega, by rw [hmc]; omega⟩, fun _ ↦ rfl⟩
      · have hseq2 : 2 ≤ jacoSeq m c (w.1 + 1) :=
          jacoSeq_gt_one_of_gt hm c (by omega)
        have hlin_pos : 1 ≤ linearFun m c i := by
          rw [linearFun_apply]
          have hmul : i ≤ m * i := Nat.le_mul_of_pos_left i hm
          omega
        have hn_lt : n - jacoSeq m c (w.1 + 1) < linearFun m c i := by
          dsimp only [n]
          omega
        have hne : min (n - jacoSeq m c (w.1 + 1)) (linearFun m c (w.1 + 1)) ≠ linearFun m c i := by
          omega
        exact ⟨fun h ↦ False.elim (hne h), fun h ↦ by rw [hmc] at h; omega⟩
  have hdeg_le : ∀ w : Fin n, (finiteJacoGraph m c n).degree w ≤ linearFun m c i := by
    intro w
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n w]
    by_cases hlow : w.1 + 1 < i
    · have hlin : linearFun m c (w.1 + 1) ≤ linearFun m c i := by
        rw [linearFun_apply, linearFun_apply]
        have hmul := Nat.mul_le_mul_left m (by omega : w.1 + 1 ≤ i)
        omega
      exact (min_le_right _ _).trans hlin
    · have hseq_pos : 1 ≤ jacoSeq m c (w.1 + 1) := jacoSeq_pos hm c (Nat.succ_pos w.1)
      have hn_le : n - jacoSeq m c (w.1 + 1) ≤ linearFun m c i := by
        dsimp only [n]
        omega
      exact (min_le_left _ _).trans hn_le
  have hi_lt_n : i - 1 < n := by
    dsimp only [n]
    rw [linearFun_apply]
    have hmul : i ≤ m * i := Nat.le_mul_of_pos_left i hm
    omega
  let vi : Fin n := ⟨i - 1, hi_lt_n⟩
  have hvi_deg : (finiteJacoGraph m c n).degree vi = linearFun m c i :=
    (hdeg_char vi).mpr ⟨le_rfl, by dsimp only [vi]; omega⟩
  have hmax : (finiteJacoGraph m c n).maxDegree = linearFun m c i := by
    refine le_antisymm ((finiteJacoGraph m c n).maxDegree_le_of_forall_degree_le _ hdeg_le) ?_
    simpa [hvi_deg] using (finiteJacoGraph m c n).degree_le_maxDegree vi
  have hjac : ∀ w : Fin n, w ∈ jaconianSet m c n ↔ i - 1 ≤ w.1 ∧ w.1 ≤ linearFun m c 1 := by
    intro w
    rw [mem_jaconianSet_iff, hmax]
    exact hdeg_char w
  refine ⟨hmax, ?_, hjac⟩
  refine le_antisymm ?_ ?_
  · exact primeJaconian_le_of_mem m c n hn ((hjac vi).mpr ⟨le_rfl, by dsimp only [vi]; omega⟩)
  · have hmem := (hjac (primeJaconian m c n hn)).mp (primeJaconian_mem_jaconianSet m c n hn)
    exact Fin.le_def.mpr hmem.1

/-- Without any minimality hypothesis, for `1 ≤ m` and `1 ≤ n`, if `i : Fin n` attains
`degree i = linearFun m c (i.1 + 1)` and has an arc to the last vertex `⟨n - 1, _⟩`, then
`primeJaconian m c n hn = i`. -/
theorem primeJaconian_eq_of_degree_eq_and_adj_last {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (i : Fin n)
    (hdeg : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1))
    (hadj : (finiteJacoDigraph m c n).Adj i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    primeJaconian m c n hn = i := by
  have hreach_ge : n ≤ linearFun m c (i.1 + 1) + jacoSeq m c (i.1 + 1) := by
    rw [finiteJacoDigraph_adj_iff] at hadj
    dsimp only at hadj
    rw [jacoInDeg_eq_sub_jacoSeq hm c (by omega : 1 ≤ i.1 + 1)] at hadj
    have hseq := jacoSeq_le_self m c (i.1 + 1)
    rw [linearFun_apply]
    omega
  have hreach_le : linearFun m c (i.1 + 1) + jacoSeq m c (i.1 + 1) ≤ n :=
    (finiteJacoGraph_degree_eq_linearFun_iff_jacoSeq hm c n i).mp hdeg
  have hdeg_lt_of_lt : ∀ w : Fin n, w < i →
      (finiteJacoGraph m c n).degree w < (finiteJacoGraph m c n).degree i := by
    intro w hwi
    have hw_lin : (finiteJacoGraph m c n).degree w ≤ linearFun m c (w.1 + 1) :=
      finiteJacoGraph_degree_le m c n w
    have hlt_lin : linearFun m c (w.1 + 1) < linearFun m c (i.1 + 1) := by
      rw [linearFun_apply, linearFun_apply]
      have hmul : m * (w.1 + 1) < m * (i.1 + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right (Fin.lt_def.mp hwi) 1) hm
      omega
    exact lt_of_le_of_lt hw_lin (by rw [hdeg]; exact hlt_lin)
  have hdeg_le_of_ge : ∀ w : Fin n, i ≤ w →
      (finiteJacoGraph m c n).degree w ≤ (finiteJacoGraph m c n).degree i := by
    intro w hiw
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c n w, hdeg]
    have hmono : jacoSeq m c (i.1 + 1) ≤ jacoSeq m c (w.1 + 1) :=
      jacoSeq_mono hm c (Nat.add_le_add_right (Fin.le_def.mp hiw) 1)
    exact (min_le_left _ _).trans (by omega)
  have hmax : (finiteJacoGraph m c n).maxDegree = (finiteJacoGraph m c n).degree i := by
    refine le_antisymm ((finiteJacoGraph m c n).maxDegree_le_of_forall_degree_le _ fun w ↦ ?_)
      ((finiteJacoGraph m c n).degree_le_maxDegree i)
    rcases lt_or_ge w i with hlt | hge
    · exact (hdeg_lt_of_lt w hlt).le
    · exact hdeg_le_of_ge w hge
  refine le_antisymm ?_ ?_
  · exact primeJaconian_le_of_mem m c n hn ((mem_jaconianSet_iff m c n i).mpr hmax.symm)
  · by_contra hlt
    have hlt' : primeJaconian m c n hn < i := lt_of_not_ge hlt
    have h1 := hdeg_lt_of_lt (primeJaconian m c n hn) hlt'
    rw [primeJaconian_degree_eq_maxDegree m c n hn, hmax] at h1
    exact lt_irrefl _ h1

/-- At most one vertex `i : Fin n` can satisfy both `degree i = linearFun m c (i.1 + 1)` and
`(finiteJacoDigraph m c n).Adj i ⟨n - 1, _⟩`, so any such `i` is automatically the unique and
hence smallest such vertex (and equals `primeJaconian m c n hn`). -/
theorem unique_of_degree_eq_and_adj_last {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin n}
    (hdi : (finiteJacoGraph m c n).degree i = linearFun m c (i.1 + 1))
    (hai : (finiteJacoDigraph m c n).Adj i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (hdj : (finiteJacoGraph m c n).degree j = linearFun m c (j.1 + 1))
    (haj : (finiteJacoDigraph m c n).Adj j ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    i = j :=
  (primeJaconian_eq_of_degree_eq_and_adj_last hm c hn i hdi hai).symm.trans
    (primeJaconian_eq_of_degree_eq_and_adj_last hm c hn j hdj haj)

/-- For `1 ≤ m`, adjacent-index vertices `v` and `v - 1` in `finiteJacoGraph m c n` have
degrees differing by at most `m`. -/
theorem lemma24_adj_degree_diff_le {m : ℕ} (hm : 1 ≤ m) (c n : ℕ) (v : Fin n) (hv : 1 ≤ v.1) :
    |((finiteJacoGraph m c n).degree v : ℤ) -
        (finiteJacoGraph m c n).degree ⟨v.1 - 1, by omega⟩| ≤ (m : ℤ) := by
  let u : Fin n := ⟨v.1 - 1, by omega⟩
  have hdv := finiteJacoGraph_degree_eq_min_jacoSeq hm c n v
  have hdu := finiteJacoGraph_degree_eq_min_jacoSeq hm c n u
  have hv_eq : v.1 + 1 = u.1 + 1 + 1 := by dsimp only [u]; omega
  rw [hv_eq] at hdv
  have hstep := jacoSeq_step hm c (u.1 + 1)
  have hmul_step : m * (u.1 + 1 + 1) = m * (u.1 + 1) + m := Nat.mul_succ m (u.1 + 1)
  have hlin : linearFun m c (u.1 + 1 + 1) = linearFun m c (u.1 + 1) + m := by
    rw [linearFun_apply, linearFun_apply, hmul_step]
    omega
  have hseq_le : jacoSeq m c (u.1 + 1 + 1) ≤ n := by
    have := jacoSeq_le_self m c (u.1 + 1 + 1)
    have hvn := v.isLt
    omega
  have hupper : (finiteJacoGraph m c n).degree v ≤ (finiteJacoGraph m c n).degree u + m := by
    rw [hdv, hdu, hlin]
    rcases hstep with h0 | h1 <;> omega
  have hlower : (finiteJacoGraph m c n).degree u ≤ (finiteJacoGraph m c n).degree v + m := by
    rw [hdv, hdu, hlin]
    rcases hstep with h0 | h1 <;> omega
  change |((finiteJacoGraph m c n).degree v : ℤ) - (finiteJacoGraph m c n).degree u| ≤ (m : ℤ)
  rw [abs_le]
  omega

/-- Sharpness witness showing `1 ≤ m` is necessary for the adjacent-index degree-difference
bound: for `m = 0, c = 2, n = 4`, vertices `v₃` and `v₄` have degrees `2` and `0`. -/
theorem lemma24_m_zero_counterexample :
    (finiteJacoGraph 0 2 4).degree ⟨2, by decide⟩ = 2 ∧
      (finiteJacoGraph 0 2 4).degree ⟨3, by decide⟩ = 0 ∧
      ¬ |((finiteJacoGraph 0 2 4).degree ⟨3, by decide⟩ : ℤ) -
          (finiteJacoGraph 0 2 4).degree ⟨2, by decide⟩| ≤ (0 : ℤ) := by
  have h2 : (finiteJacoGraph 0 2 4).degree ⟨2, by decide⟩ = 2 := by
    rw [finiteJacoGraph_degree_eq]
    decide
  have h3 : (finiteJacoGraph 0 2 4).degree ⟨3, by decide⟩ = 0 := by
    rw [finiteJacoGraph_degree_eq]
    decide
  refine ⟨h2, h3, ?_⟩
  rw [h2, h3]
  decide

/-- For `1 ≤ m` and `linearFun m c 1 + 1 ≤ i`, the prime Jaconian vertex of
`finiteJacoGraph m c (linearFun m c i)` has 1-based index at most `i`. -/
theorem prop25_primeJaconian_le {m : ℕ} (hm : 1 ≤ m) (c i : ℕ)
    (hi : linearFun m c 1 + 1 ≤ i) (hn : 1 ≤ linearFun m c i) :
    (primeJaconian m c (linearFun m c i) hn).1 + 1 ≤ i := by
  have hi1 : 1 ≤ i := by
    rw [linearFun_apply] at hi
    omega
  have hi_le_n : i ≤ linearFun m c i := by
    rw [linearFun_apply]
    have hmul : i ≤ m * i := Nat.le_mul_of_pos_left i hm
    omega
  let vi : Fin (linearFun m c i) := ⟨i - 1, by omega⟩
  have hvi_deg :
      (finiteJacoGraph m c (linearFun m c i)).degree vi =
        linearFun m c i - jacoSeq m c i := by
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c (linearFun m c i) vi]
    have hvi1 : vi.1 + 1 = i := by dsimp only [vi]; omega
    rw [hvi1]
    exact min_eq_left (Nat.sub_le _ _)
  by_contra hlt
  have hlt' : vi < primeJaconian m c (linearFun m c i) hn := by
    rw [Fin.lt_def]
    dsimp only [vi]
    omega
  have hdeg_p_le :
      (finiteJacoGraph m c (linearFun m c i)).degree
          (primeJaconian m c (linearFun m c i) hn) ≤
        (finiteJacoGraph m c (linearFun m c i)).degree vi := by
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c (linearFun m c i), hvi_deg]
    have hmono :
        jacoSeq m c i ≤ jacoSeq m c ((primeJaconian m c (linearFun m c i) hn).1 + 1) :=
      jacoSeq_mono hm c (by omega)
    exact (min_le_left _ _).trans (Nat.sub_le_sub_left hmono _)
  have hdeg_lt := degree_lt_maxDegree_of_lt_primeJaconian m c (linearFun m c i) hn hlt'
  have hdeg_p := primeJaconian_degree_eq_maxDegree m c (linearFun m c i) hn
  have hmax := (finiteJacoGraph m c (linearFun m c i)).degree_le_maxDegree vi
  omega

/-- Passing from `n` to `n + 1` vertices either keeps `maxDegree` unchanged or increases it by
exactly `1`, for all `m, c, n : ℕ`. -/
theorem maxDegree_succ_eq_or_eq_add_one (m c n : ℕ) :
    (finiteJacoGraph m c (n + 1)).maxDegree = (finiteJacoGraph m c n).maxDegree ∨
      (finiteJacoGraph m c (n + 1)).maxDegree = (finiteJacoGraph m c n).maxDegree + 1 := by
  have hlo : (finiteJacoGraph m c n).maxDegree ≤ (finiteJacoGraph m c (n + 1)).maxDegree :=
    property2_maxDegree_mono m c (Nat.le_succ n)
  have hhi :
      (finiteJacoGraph m c (n + 1)).maxDegree ≤ (finiteJacoGraph m c n).maxDegree + 1 := by
    refine (finiteJacoGraph m c (n + 1)).maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp v.isLt) with hvn | hv_eq
    · let u : Fin n := ⟨v.1, hvn⟩
      have hdu : (finiteJacoGraph m c n).degree u ≤ (finiteJacoGraph m c n).maxDegree :=
        (finiteJacoGraph m c n).degree_le_maxDegree u
      rw [finiteJacoGraph_degree_eq] at hdu ⊢
      dsimp only [u] at hdu
      omega
    · have hv' : v = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hv_eq
      rw [hv']
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [finiteJacoGraph_degree_eq]
        simp
      · let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        have hlast_le :
            (finiteJacoGraph m c n).degree last ≤ (finiteJacoGraph m c n).maxDegree :=
          (finiteJacoGraph m c n).degree_le_maxDegree last
        have hlast_eq : (finiteJacoGraph m c n).degree last = jacoInDeg m c n := by
          rw [finiteJacoGraph_degree_eq]
          dsimp only [last]
          have hn1 : n - 1 + 1 = n := by omega
          rw [hn1, Nat.sub_self, Nat.zero_add]
          exact min_eq_left (by rw [linearFun_apply]; exact jacoInDeg_le_linearFun m c n)
        have hv_eq2 :
            (finiteJacoGraph m c (n + 1)).degree ⟨n, Nat.lt_succ_self n⟩ =
              jacoInDeg m c (n + 1) := by
          rw [finiteJacoGraph_degree_eq]
          dsimp only
          rw [Nat.sub_self, Nat.zero_add]
          exact min_eq_left (by rw [linearFun_apply]; exact jacoInDeg_le_linearFun m c (n + 1))
        have hstep := jacoInDeg_succ_le_add_one m c n
        omega
  omega

/-- Counterexample showing that an increase in `maxDegree` from `n` to `n + 1` need not equal
`m`: for `f(x) = 2x` (`m = 2, c = 0`), `Δ(J_3(2x)) = 2` while `Δ(J_4(2x)) = 3 ≠ 2 + 2`. -/
theorem erratum_remark_maxDegree_jump_counterexample :
    (finiteJacoGraph 2 0 3).maxDegree = 2 ∧
      (finiteJacoGraph 2 0 4).maxDegree = 3 ∧
      (finiteJacoGraph 2 0 4).maxDegree ≠ (finiteJacoGraph 2 0 3).maxDegree + 2 := by
  have h3 : (finiteJacoGraph 2 0 3).maxDegree = 2 :=
    lemma21_maxDegree 2 0 3 (by decide) (by decide)
  have h4 : (finiteJacoGraph 2 0 4).maxDegree = 3 := by
    refine le_antisymm ?_ ?_
    · refine (finiteJacoGraph 2 0 4).maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_
      rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide)]
      fin_cases v <;> decide
    · have hle := (finiteJacoGraph 2 0 4).degree_le_maxDegree ⟨1, by decide⟩
      rw [finiteJacoGraph_degree_eq_min_jacoSeq (by decide)] at hle
      exact (by decide : 3 ≤ min (4 - jacoSeq 2 0 2) (linearFun 2 0 2)).trans hle
  refine ⟨h3, h4, ?_⟩
  rw [h3, h4]
  decide

/-- For `1 ≤ m`, `r = m + c + 1`, and `k = linearFun m c r + 1`, `finiteJacoGraph m c k` is the
smallest finite linear Jaco graph with maximum degree `linearFun m c r`, and its Jaconian set is
the singleton `{v_r}`. -/
theorem thm26_smallest_unique_jaconian {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    let r := m + c + 1
    let k := linearFun m c r + 1
    (finiteJacoGraph m c k).maxDegree = linearFun m c r ∧
      jaconianSet m c k =
        {⟨r - 1, by
          have hmul : r ≤ m * r := Nat.le_mul_of_pos_left r hm
          have hlt : r - 1 < linearFun m c r + 1 := by rw [linearFun_apply]; omega
          exact hlt⟩} ∧
      ∀ n, 1 ≤ n → n < k → (finiteJacoGraph m c n).maxDegree < linearFun m c r := by
  intro r k
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  have hmul_r : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have hr_lt_k : r - 1 < k := by
    dsimp only [k]
    rw [linearFun_apply]
    omega
  let vr : Fin k := ⟨r - 1, hr_lt_k⟩
  have hvr_eq : vr.1 + 1 = r := by dsimp only [vr, r]; omega
  have hseq_r : jacoSeq m c r = 1 := jacoSeq_eq_one_of_le m c hr_pos le_rfl
  have hseq_r1 : jacoSeq m c (r + 1) = 2 := by
    simpa [r, Nat.add_assoc] using jacoSeq_m_add_c_add_two hm c
  have hdeg_vr : (finiteJacoGraph m c k).degree vr = linearFun m c r := by
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c k vr, hvr_eq, hseq_r]
    dsimp only [k]
    simp
  have hdeg_lt : ∀ w : Fin k, w ≠ vr →
      (finiteJacoGraph m c k).degree w < linearFun m c r := by
    intro w hne
    rw [finiteJacoGraph_degree_eq_min_jacoSeq hm c k w]
    have hneq : w.1 + 1 ≠ r := by
      intro heq
      apply hne
      ext
      omega
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hlin : linearFun m c (w.1 + 1) < linearFun m c r := by
        rw [linearFun_apply, linearFun_apply]
        have hmul := Nat.mul_lt_mul_of_pos_left hlt hm
        omega
      exact lt_of_le_of_lt (min_le_right _ _) hlin
    · have hseq_w : 2 ≤ jacoSeq m c (w.1 + 1) := by
        rw [← hseq_r1]
        exact jacoSeq_mono hm c hgt
      have hlin_pos : 1 ≤ linearFun m c r := by
        rw [linearFun_apply]
        dsimp only [r] at hmul_r ⊢
        omega
      have hsub : k - jacoSeq m c (w.1 + 1) < linearFun m c r := by
        dsimp only [k]
        omega
      exact lt_of_le_of_lt (min_le_left _ _) hsub
  have hmax : (finiteJacoGraph m c k).maxDegree = linearFun m c r := by
    refine le_antisymm ?_ ?_
    · refine (finiteJacoGraph m c k).maxDegree_le_of_forall_degree_le _ fun w ↦ ?_
      by_cases h : w = vr
      · rw [h, hdeg_vr]
      · exact (hdeg_lt w h).le
    · simpa [hdeg_vr] using (finiteJacoGraph m c k).degree_le_maxDegree vr
  have hjac : jaconianSet m c k = {vr} := by
    ext w
    rw [mem_jaconianSet_iff, hmax, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hne
      exact absurd hw (ne_of_lt (hdeg_lt w hne))
    · rintro rfl
      exact hdeg_vr
  refine ⟨hmax, hjac, fun n hn hnk ↦ ?_⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w, hw⟩ := (finiteJacoGraph m c n).exists_maximal_degree_vertex
  rw [hw, finiteJacoGraph_degree_eq_min_jacoSeq hm c n w]
  rcases lt_or_ge (w.1 + 1) r with hlt | _
  · have hlin : linearFun m c (w.1 + 1) < linearFun m c r := by
      rw [linearFun_apply, linearFun_apply]
      have hmul := Nat.mul_lt_mul_of_pos_left hlt hm
      omega
    exact lt_of_le_of_lt (min_le_right _ _) hlin
  · have hseq_pos : 1 ≤ jacoSeq m c (w.1 + 1) := jacoSeq_pos hm c (Nat.succ_pos w.1)
    have hsub : n - jacoSeq m c (w.1 + 1) < linearFun m c r := by
      dsimp only [k] at hnk
      omega
    exact lt_of_le_of_lt (min_le_left _ _) hsub

end Section2Results

end Papers.arxiv_1506_06538
