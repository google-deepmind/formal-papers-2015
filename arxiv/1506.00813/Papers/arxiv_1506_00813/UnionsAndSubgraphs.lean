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

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_1506_00813.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Graph Unions, Standard Families, and Edge-Deleted Subgraphs

This module formalizes the results on graph unions, regular graphs, standard graph families, and
single-edge deletions in Johan Kok, Naduvath Sudev, and Chithra Sudev,
*On the Curling Number of Certain Graphs* (`arXiv:1506.00813v2`), under standard Lean axioms
(cage graphs and Moore bounds are formalized in `Papers.arxiv_1506_00813.CageGraphs`).

## Main declarations

* `Papers.arxiv_1506_00813.AreSimilarIdentitySubsequences` and
  `Papers.arxiv_1506_00813.mergeIdentitySubseq`: similarity of constant degree runs and their
  concatenation merger $X_i \uplus X_j$.
* `Papers.arxiv_1506_00813.curlingNumber_sigmaGraph` and
  `Papers.arxiv_1506_00813.curlingNumber_sigmaGraph_of_pairwise_disjoint`: curling numbers of
  indexed vertex-disjoint unions `SimpleGraph.sigmaGraph G`, plus binary counterparts on `G ⊕g H`.
* `Papers.arxiv_1506_00813.compoundCurlingNumber_eq_curlingNumber_of_isRegularOfDegree`:
  regular graphs satisfy $\mathrm{cn}(G) = \mathrm{cn}^c(G) = |V(G)|$.
* Standard graph families: curling and compound curling numbers for $K_n$, $K_{m,n}$, $P_n$
  (`SimpleGraph.pathGraph`), $C_n$ (`SimpleGraph.cycleGraph`), $W_n$ (`wheelGraph`, instantiating
  `SimpleGraph.wheelGraph (n - 1)`), and $L_n$ (`ladderGraph`).
* `Papers.arxiv_1506_00813.compoundCurlingNumber_sum`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_sum_of_inter_eq_singleton`, and
  `Papers.arxiv_1506_00813.compoundCurlingNumber_sum_of_disjoint`: compound curling number of
  disjoint graph sums `G ⊕g H`.
* `Papers.arxiv_1506_00813.compoundCurlingNumber_deleteEdge_of_isRegularOfDegree`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_deleteEdge_eq_mul_max`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_le_deleteEdge_iff_of_three_le_of_pos`,
  `Papers.arxiv_1506_00813.bullGraph`, and
  `Papers.arxiv_1506_00813.compoundCurlingNumber_top_fin_three_gt_deleteEdge`:
  compound curling number under single-edge deletion $G - uv$, universal multiplicity formulas,
  boundary counterexamples, and sharp comparison criteria.

## Source correspondence

* Section 2 (`main.tex` lines 172–200, Definition 2.8, Theorem 2.9):
  `AreSimilarIdentitySubsequences`, `mergeIdentitySubseq`, `curlingNumber_sigmaGraph`, and
  `curlingNumber_sigmaGraph_of_pairwise_disjoint`.
* Section 2.1 (`main.tex` lines 210–243, items 1–6 and Proposition 2.11):
  `compoundCurlingNumber_eq_curlingNumber_of_isRegularOfDegree`, `curlingNumber_top_fin`,
  `curlingNumber_completeBipartiteGraph_of_ne`, `curlingNumber_pathGraph`,
  `curlingNumber_cycleGraph`, `wheelGraph`, and `ladderGraph`.
* Section 2.1 (`main.tex` lines 245–250, Proposition 2.12):
  `compoundCurlingNumber_sum_of_inter_eq_singleton` and `compoundCurlingNumber_sum_of_disjoint`.
* Section 2.1 (`main.tex` lines 339–367, Proposition 2.21 / `Prop-2.21`, Theorem 2.22):
  `compoundCurlingNumber_deleteEdge_of_isRegularOfDegree`,
  `compoundCurlingNumber_deleteEdge_of_degMult_eq_two`,
  `compoundCurlingNumber_deleteEdge_of_three_le_degMult`,
  `compoundCurlingNumber_le_deleteEdge_iff`, and
  `compoundCurlingNumber_le_deleteEdge_iff_of_three_le_of_pos`.

## Formalization Notes

* In Section 2.1 item 5 (`main.tex` line 221), $W_n = C_{n-1} + K_1$ satisfies $\mathrm{cn}(W_n) =
  \mathrm{cn}^c(W_n) = n - 1$ for $n \ge 5$, whereas at $n = 4$ the hub degree $n - 1 = 3$ merges
  with the rim degree $3$ (`wheelGraph 4` is $3$-regular, isomorphic to $K_4$), giving
  $\mathrm{cn}(W_4) = \mathrm{cn}^c(W_4) = 4 \ne 3$.
* In Section 2.1 item 6 (`main.tex` line 223), $L_n = P_n \square P_2$ for $n \ge 3$ has degree
  runs $(2)^4 \circ (3)^{2n-4}$, so $\mathrm{cn}(L_n) = \max(4, 2(n - 2))$, which equals $2(n - 2)$
  for $n \ge 4$ and equals $4 \ne 2(3 - 2) = 2$ on the connected 6-vertex graph `ladderGraph 3`.
* In Section 2.1 (`main.tex` lines 350–366, Theorem 2.22), deleting an edge $uv$ between two
  adjacent vertices of equal degree $d_j$ with multiplicity $t_j = t^*_j + 2$ replaces $(d_j)^{t_j}$
  and $(d_j - 1)^s$ ($s = m_G(d_j - 1)$) by $(d_j)^{t^*_j}$ and $(d_j - 1)^{s + 2}$. Because an
  absent degree contributes factor $1$ in $\mathrm{cn}^c$, the equivalence
  $\mathrm{cn}^c(G - uv) \ge \mathrm{cn}^c(G) \iff t^*_j \ge t_{j+1}$ requires both $t_j \ge 3$
  ($t^*_j \ge 1$) and $d_{j+1} = d_j - 1$ ($s \ge 1$):
  1. When $t_j = 2$ ($t^*_j = 0$) and $s = 1$, the connected 5-vertex graph `bullGraph` (with
     `bullGraph - s(0, 1)` connected) has $t^*_j = 0 < 1 = t_{j+1}$ yet
     $\mathrm{cn}^c(\mathrm{bullGraph}) = 4 < 6 = \mathrm{cn}^c(\mathrm{bullGraph} - s(0, 1))$.
  2. When $t_j = 3$ ($t^*_j = 1$) and $s = 0$, the connected graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`,
     with $K_3 - s(0, 1) \cong P_3$ connected) has $t^*_j = 1 \ge 0 = m_{K_3}(1)$ yet
     $\mathrm{cn}^c(K_3 - s(0, 1)) = 2 < 3 = \mathrm{cn}^c(K_3)$.
-/

public section

namespace Papers.arxiv_1506_00813

/-! ### Similar identity subsequences and disjoint unions of graphs -/

/-- Two non-empty constant degree sequences `c₁` and `c₂` are similar identity subsequences when
they repeat the same degree entry `d` a positive number of times. -/
def AreSimilarIdentitySubsequences (c₁ c₂ : List ℕ) : Prop :=
  ∃ d s t : ℕ, 0 < s ∧ 0 < t ∧ c₁ = List.replicate s d ∧ c₂ = List.replicate t d

theorem areSimilarIdentitySubsequences_def (c₁ c₂ : List ℕ) :
    AreSimilarIdentitySubsequences c₁ c₂ ↔
      ∃ d s t : ℕ, 0 < s ∧ 0 < t ∧ c₁ = List.replicate s d ∧ c₂ = List.replicate t d := by
  rfl

theorem AreSimilarIdentitySubsequences.symm {c₁ c₂ : List ℕ}
    (h : AreSimilarIdentitySubsequences c₁ c₂) :
    AreSimilarIdentitySubsequences c₂ c₁ := by
  rcases h with ⟨d, s, t, hs, ht, h₁, h₂⟩; exact ⟨d, t, s, ht, hs, h₂, h₁⟩

theorem areSimilarIdentitySubsequences_comm {c₁ c₂ : List ℕ} :
    AreSimilarIdentitySubsequences c₁ c₂ ↔ AreSimilarIdentitySubsequences c₂ c₁ :=
  ⟨AreSimilarIdentitySubsequences.symm, AreSimilarIdentitySubsequences.symm⟩

@[simp, grind =]
theorem areSimilarIdentitySubsequences_replicate_iff {s t d₁ d₂ : ℕ} (hs : 0 < s) (ht : 0 < t) :
    AreSimilarIdentitySubsequences (List.replicate s d₁) (List.replicate t d₂) ↔ d₁ = d₂ := by
  refine ⟨fun ⟨d, s', t', _, _, h₁, h₂⟩ ↦ ?_, fun h ↦ h ▸ ⟨d₁, s, t, hs, ht, rfl, rfl⟩⟩
  have hm₁ : d₁ ∈ List.replicate s' d := h₁ ▸ List.mem_replicate.mpr ⟨Nat.ne_of_gt hs, rfl⟩
  have hm₂ : d₂ ∈ List.replicate t' d := h₂ ▸ List.mem_replicate.mpr ⟨Nat.ne_of_gt ht, rfl⟩
  exact (List.mem_replicate.mp hm₁).2.trans (List.mem_replicate.mp hm₂).2.symm

/-- The merger $X_i \uplus X_j$ of two identity subsequences by list concatenation. -/
def mergeIdentitySubseq (c₁ c₂ : List ℕ) : List ℕ := c₁ ++ c₂

theorem mergeIdentitySubseq_def (c₁ c₂ : List ℕ) : mergeIdentitySubseq c₁ c₂ = c₁ ++ c₂ := by rfl

@[simp, grind =]
theorem mergeIdentitySubseq_replicate (s t d : ℕ) :
    mergeIdentitySubseq (List.replicate s d) (List.replicate t d) = List.replicate (s + t) d := by
  exact (List.replicate_add s t d).symm

@[simp, grind =]
theorem length_mergeIdentitySubseq (c₁ c₂ : List ℕ) :
    (mergeIdentitySubseq c₁ c₂).length = c₁.length + c₂.length := by
  exact List.length_append

theorem seqCurlingNumber_mergeIdentitySubseq_of_similar {c₁ c₂ : List ℕ}
    (h : AreSimilarIdentitySubsequences c₁ c₂) :
    seqCurlingNumber (mergeIdentitySubseq c₁ c₂) = seqCurlingNumber c₁ + seqCurlingNumber c₂ := by
  rcases h with ⟨d, s, t, _, _, rfl, rfl⟩; simp

/-- Iterated merger of `m` constant blocks `(d)^{k_i}` (allowing `k_i = 0`) yields
`(d)^{\sum_i k_i}`. -/
theorem flatten_ofFn_replicate {m : ℕ} (k : Fin m → ℕ) (d : ℕ) :
    (List.ofFn fun i ↦ List.replicate (k i) d).flatten = List.replicate (∑ i, k i) d := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, List.flatten_cons, ih, Fin.sum_univ_succ, ← List.replicate_add]

@[simp, grind =]
theorem vertexDeg_sigmaGraph {ι : Type*} {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (i : ι) (u : V i) :
    vertexDeg (SimpleGraph.sigmaGraph G) ⟨i, u⟩ = vertexDeg (G i) u := by
  rw [vertexDeg_def, vertexDeg_def]
  have hset :
      (SimpleGraph.sigmaGraph G).neighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).neighborSet u := by
    ext ⟨j, v⟩
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sigmaGraph_adj_mk, Set.mem_image]
    refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨w, hadj, hEq⟩ ↦ ?_⟩
    · cases h; exact ⟨v, hadj, rfl⟩
    · cases hEq; exact ⟨rfl, hadj⟩
  have hinj : Function.Injective (Sigma.mk i : V i → Σ j, V j) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [hset, Set.ncard_image_of_injective _ hinj]

@[simp, grind =]
theorem degMult_sigmaGraph {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i, SimpleGraph (V i)) (d : ℕ) :
    degMult (SimpleGraph.sigmaGraph G) d = ∑ i, degMult (G i) d := by
  classical
  simp only [degMult_def]
  have hfilter :
      (Finset.univ.filter fun u : Σ i, V i ↦ vertexDeg (SimpleGraph.sigmaGraph G) u = d) =
        Finset.univ.sigma fun i ↦ Finset.univ.filter fun v : V i ↦ vertexDeg (G i) v = d := by
    ext ⟨i, v⟩; simp [-vertexDeg_eq_degree]
  rw [hfilter, Finset.card_sigma]

theorem presentDegrees_sigmaGraph {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) :
    presentDegrees (SimpleGraph.sigmaGraph G) =
      Finset.univ.biUnion fun i ↦ presentDegrees (G i) := by
  ext d
  simp only [mem_presentDegrees_iff, degMult_sigmaGraph, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  refine ⟨fun hpos ↦ ?_, fun ⟨i, hi⟩ ↦ lt_of_lt_of_le hi
    (Finset.single_le_sum (f := fun j ↦ degMult (G j) d) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i))⟩
  by_contra! hall
  have hzero : ∑ i, degMult (G i) d = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
  omega

/-- Merged-multiplicity formula for the curling number of a finite vertex-disjoint union of
graphs. -/
theorem curlingNumber_sigmaGraph {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i)) :
    curlingNumber (SimpleGraph.sigmaGraph G) =
      (Finset.univ.biUnion fun i ↦ presentDegrees (G i)).sup (fun d ↦ ∑ i, degMult (G i) d) := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_sigmaGraph]
  exact Finset.sup_congr rfl fun d _ ↦ degMult_sigmaGraph G d

/-- Attained merged-multiplicity formula for the curling number of a non-empty finite disjoint union
of non-empty graphs. -/
theorem exists_curlingNumber_sigmaGraph_eq_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (G : ∀ i, SimpleGraph (V i)) :
    ∃ d ∈ Finset.univ.biUnion (fun i ↦ presentDegrees (G i)),
      curlingNumber (SimpleGraph.sigmaGraph G) = ∑ i, degMult (G i) d := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨v₀⟩ := ‹∀ i, Nonempty (V i)› i₀
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, v₀⟩⟩
  obtain ⟨d, hd, hEq⟩ := exists_degMult_eq_curlingNumber (SimpleGraph.sigmaGraph G)
  rw [presentDegrees_sigmaGraph] at hd
  rw [degMult_sigmaGraph] at hEq
  exact ⟨d, hd, hEq.symm⟩

/-- Pairwise-dissimilar formula for the curling number of a finite vertex-disjoint union: when no
two component graphs share a present vertex degree, the curling number equals the supremum of the
component curling numbers. -/
theorem curlingNumber_sigmaGraph_of_pairwise_disjoint {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hdisj : Pairwise fun i j ↦ Disjoint (presentDegrees (G i)) (presentDegrees (G j))) :
    curlingNumber (SimpleGraph.sigmaGraph G) = Finset.univ.sup fun i ↦ curlingNumber (G i) := by
  rw [curlingNumber_sigmaGraph, Finset.sup_biUnion]
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  rw [curlingNumber_eq_sup_degMult]
  refine Finset.sup_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact fun j _ hji ↦ degMult_eq_zero_of_not_mem_presentDegrees
      (Finset.disjoint_left.mp (hdisj hji.symm) hd)
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

@[simp, grind =]
theorem vertexDeg_sum_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    vertexDeg (G ⊕g H) (.inl v) = vertexDeg G v := by
  rw [vertexDeg_def, vertexDeg_def, SimpleGraph.neighborSet_sum_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective]

@[simp, grind =]
theorem vertexDeg_sum_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    vertexDeg (G ⊕g H) (.inr w) = vertexDeg H w := by
  rw [vertexDeg_def, vertexDeg_def, SimpleGraph.neighborSet_sum_inr,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Degree multiplicity is additive under binary disjoint graph sum `G ⊕g H`. -/
@[simp, grind =]
theorem degMult_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ) :
    degMult (G ⊕g H) d = degMult G d + degMult H d := by
  classical
  simp only [degMult_def]
  have hfilter :
      (Finset.univ.filter fun u : V ⊕ W ↦ vertexDeg (G ⊕g H) u = d) =
        (Finset.univ.filter fun v : V ↦ vertexDeg G v = d).disjSum
          (Finset.univ.filter fun w : W ↦ vertexDeg H w = d) := by
    ext (v | w) <;> simp [-vertexDeg_eq_degree]
  rw [hfilter, Finset.card_disjSum]

theorem presentDegrees_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    presentDegrees (G ⊕g H) = presentDegrees G ∪ presentDegrees H := by
  ext d; simp only [mem_presentDegrees_iff, degMult_sum, Finset.mem_union]; omega

theorem curlingNumber_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    curlingNumber (G ⊕g H) =
      (presentDegrees G ∪ presentDegrees H).sup (fun d ↦ degMult G d + degMult H d) := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_sum]
  exact Finset.sup_congr rfl fun d _ ↦ degMult_sum G H d

theorem curlingNumber_sum_of_disjoint {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hdisj : Disjoint (presentDegrees G) (presentDegrees H)) :
    curlingNumber (G ⊕g H) = max (curlingNumber G) (curlingNumber H) := by
  rw [curlingNumber_sum, Finset.sup_union, curlingNumber_eq_sup_degMult,
    curlingNumber_eq_sup_degMult]
  have hG : (presentDegrees G).sup (fun d ↦ degMult G d + degMult H d) =
      (presentDegrees G).sup (degMult G) :=
    Finset.sup_congr rfl fun d hd ↦ by
      rw [degMult_eq_zero_of_not_mem_presentDegrees (Finset.disjoint_left.mp hdisj hd), add_zero]
  have hH : (presentDegrees H).sup (fun d ↦ degMult G d + degMult H d) =
      (presentDegrees H).sup (degMult H) :=
    Finset.sup_congr rfl fun d hd ↦ by
      rw [degMult_eq_zero_of_not_mem_presentDegrees (Finset.disjoint_right.mp hdisj hd), zero_add]
  rw [hG, hH]

/-! ### Regular graphs and standard graph families -/

/-- For a non-empty finite `r`-regular graph `G`, `r` is the unique present vertex degree. -/
theorem presentDegrees_eq_singleton_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (h : G.IsRegularOfDegree r) :
    presentDegrees G = {r} := by
  ext d
  rw [mem_presentDegrees_iff_exists, Finset.mem_singleton]
  refine ⟨fun ⟨v, hv⟩ ↦ by rw [← hv, vertexDeg_eq_degree, h v], fun hr ↦ ?_⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨v₀, by rw [hr, vertexDeg_eq_degree, h v₀]⟩

theorem degMult_eq_card_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (h : G.IsRegularOfDegree r) :
    degMult G r = Fintype.card V := by
  classical
  rw [degMult_def]
  have hfilter : (Finset.univ.filter fun v : V ↦ vertexDeg G v = r) = Finset.univ := by
    ext v; simp [vertexDeg_eq_degree, h v]
  rw [hfilter, Finset.card_univ]

/-- Every non-empty finite `r`-regular graph `G` has curling number equal to `Fintype.card V`. -/
theorem curlingNumber_eq_card_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (h : G.IsRegularOfDegree r) :
    curlingNumber G = Fintype.card V := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_eq_singleton_of_isRegularOfDegree h,
    Finset.sup_singleton, degMult_eq_card_of_isRegularOfDegree h]

/-- Every non-empty finite `r`-regular graph `G` has compound curling number equal to
`Fintype.card V`. -/
theorem compoundCurlingNumber_eq_card_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (h : G.IsRegularOfDegree r) :
    compoundCurlingNumber G = Fintype.card V := by
  rw [compoundCurlingNumber_def, presentDegrees_eq_singleton_of_isRegularOfDegree h,
    Finset.prod_singleton, degMult_eq_card_of_isRegularOfDegree h]

/-- The compound curling number of any non-empty finite regular graph equals its curling number. -/
theorem compoundCurlingNumber_eq_curlingNumber_of_isRegularOfDegree
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ}
    (h : G.IsRegularOfDegree r) :
    compoundCurlingNumber G = curlingNumber G := by
  rw [compoundCurlingNumber_eq_card_of_isRegularOfDegree h,
    curlingNumber_eq_card_of_isRegularOfDegree h]

/-! #### Complete graphs $K_n$ -/

/-- The curling number of the complete graph $K_n$ (`1 ≤ n`) is `n`. -/
theorem curlingNumber_top_fin {n : ℕ} (hn : 1 ≤ n) :
    curlingNumber (⊤ : SimpleGraph (Fin n)) = n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using curlingNumber_eq_card_of_isRegularOfDegree
    (SimpleGraph.IsRegularOfDegree.top (V := Fin n))

/-- The compound curling number of the complete graph $K_n$ (`1 ≤ n`) is `n`. -/
theorem compoundCurlingNumber_top_fin {n : ℕ} (hn : 1 ≤ n) :
    compoundCurlingNumber (⊤ : SimpleGraph (Fin n)) = n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa using compoundCurlingNumber_eq_card_of_isRegularOfDegree
    (SimpleGraph.IsRegularOfDegree.top (V := Fin n))

/-! #### Complete bipartite graphs $K_{m,n}$ -/

@[simp, grind =]
theorem vertexDeg_completeBipartiteGraph_inl {V W : Type*} [Fintype W] (v : V) :
    vertexDeg (completeBipartiteGraph V W) (.inl v) = Fintype.card W := by
  rw [vertexDeg_def]
  have hset : (completeBipartiteGraph V W).neighborSet (.inl v) =
      Sum.inr '' (Set.univ : Set W) := by ext (v' | w') <;> simp
  rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card]

@[simp, grind =]
theorem vertexDeg_completeBipartiteGraph_inr {V W : Type*} [Fintype V] (w : W) :
    vertexDeg (completeBipartiteGraph V W) (.inr w) = Fintype.card V := by
  rw [vertexDeg_def]
  have hset : (completeBipartiteGraph V W).neighborSet (.inr w) =
      Sum.inl '' (Set.univ : Set V) := by ext (v' | w') <;> simp
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
    Nat.card_eq_fintype_card]

instance instDecidableRelCompleteBipartiteGraphAdj {V W : Type*} :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∨ _ ∧ _))

theorem degMult_completeBipartiteGraph (m n d : ℕ) :
    degMult (completeBipartiteGraph (Fin m) (Fin n)) d =
      (if n = d then m else 0) + (if m = d then n else 0) := by
  classical
  rw [degMult_def]
  have hfilter :
      (Finset.univ.filter fun u : Fin m ⊕ Fin n ↦
          vertexDeg (completeBipartiteGraph (Fin m) (Fin n)) u = d) =
        (Finset.univ.filter fun _ : Fin m ↦ n = d).disjSum
          (Finset.univ.filter fun _ : Fin n ↦ m = d) := by
    ext (v | w) <;>
      simp only [Finset.mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and,
        vertexDeg_completeBipartiteGraph_inl, vertexDeg_completeBipartiteGraph_inr,
        Fintype.card_fin, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right, reduceCtorEq] <;> tauto
  rw [hfilter, Finset.card_disjSum, Finset.filter_const, Finset.filter_const]
  split_ifs <;> simp

theorem presentDegrees_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    presentDegrees (completeBipartiteGraph (Fin m) (Fin n)) = {m, n} := by
  ext d; rw [mem_presentDegrees_iff, degMult_completeBipartiteGraph]
  simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> omega

/-- For $m \ne n$ with $1 \le m, n$, the curling number of $K_{m,n}$ is $\max(m, n)$. -/
theorem curlingNumber_completeBipartiteGraph_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) :
    curlingNumber (completeBipartiteGraph (Fin m) (Fin n)) = max m n := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_completeBipartiteGraph hm hn,
    Finset.sup_insert, Finset.sup_singleton, degMult_completeBipartiteGraph,
    degMult_completeBipartiteGraph]
  simp only [ite_true, hmn, Ne.symm hmn, ite_false, add_zero, zero_add]
  exact Nat.max_comm n m

/-- For $m = n$ with $1 \le m, n$, the curling number of $K_{m,n}$ is $2n$. -/
theorem curlingNumber_completeBipartiteGraph_of_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m = n) :
    curlingNumber (completeBipartiteGraph (Fin m) (Fin n)) = 2 * n := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_completeBipartiteGraph hm hn, hmn,
    Finset.insert_eq_of_mem (Finset.mem_singleton_self n), Finset.sup_singleton,
    degMult_completeBipartiteGraph]
  simp [Nat.two_mul]

/-- The curling number of the balanced complete bipartite graph $K_{n,n}$ (`1 ≤ n`) is $2n$. -/
theorem curlingNumber_completeBipartiteGraph_self {n : ℕ} (hn : 1 ≤ n) :
    curlingNumber (completeBipartiteGraph (Fin n) (Fin n)) = 2 * n :=
  curlingNumber_completeBipartiteGraph_of_eq hn hn rfl

/-- For $m \ne n$ with $1 \le m, n$, the compound curling number of $K_{m,n}$ is $m n$. -/
theorem compoundCurlingNumber_completeBipartiteGraph_of_ne {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m ≠ n) :
    compoundCurlingNumber (completeBipartiteGraph (Fin m) (Fin n)) = m * n := by
  rw [compoundCurlingNumber_def, presentDegrees_completeBipartiteGraph hm hn,
    Finset.prod_pair hmn, degMult_completeBipartiteGraph, degMult_completeBipartiteGraph]
  simp only [ite_true, hmn, Ne.symm hmn, ite_false, add_zero, zero_add]
  exact Nat.mul_comm n m

/-- For $m = n$ with $1 \le m, n$, the compound curling number of $K_{m,n}$ is $2n$. -/
theorem compoundCurlingNumber_completeBipartiteGraph_of_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m = n) :
    compoundCurlingNumber (completeBipartiteGraph (Fin m) (Fin n)) = 2 * n := by
  rw [compoundCurlingNumber_def, presentDegrees_completeBipartiteGraph hm hn, hmn,
    Finset.insert_eq_of_mem (Finset.mem_singleton_self n), Finset.prod_singleton,
    degMult_completeBipartiteGraph]
  simp [Nat.two_mul]

/-- The compound curling number of $K_{n,n}$ (`1 ≤ n`) is $2n$. -/
theorem compoundCurlingNumber_completeBipartiteGraph_self {n : ℕ} (hn : 1 ≤ n) :
    compoundCurlingNumber (completeBipartiteGraph (Fin n) (Fin n)) = 2 * n :=
  compoundCurlingNumber_completeBipartiteGraph_of_eq hn hn rfl

/-! #### Path graphs $P_n$ -/

/-- Vertex degrees in `SimpleGraph.pathGraph n` for $n \ge 2$: endpoints `0` and `n - 1` have
degree `1`, and internal vertices have degree `2`. -/
theorem vertexDeg_pathGraph {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    vertexDeg (SimpleGraph.pathGraph n) v =
      if v.val = 0 ∨ v.val = n - 1 then 1 else 2 := by
  rw [vertexDeg_def]
  split_ifs with hv
  · rcases hv with hv0 | hvn
    · have hset : (SimpleGraph.pathGraph n).neighborSet v = {⟨1, by omega⟩} := by
        ext w; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj,
          Set.mem_singleton_iff, Fin.ext_iff]; omega
      rw [hset, Set.ncard_singleton]
    · have hset : (SimpleGraph.pathGraph n).neighborSet v = {⟨n - 2, by omega⟩} := by
        ext w; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj,
          Set.mem_singleton_iff, Fin.ext_iff]; have := w.isLt; omega
      rw [hset, Set.ncard_singleton]
  · push Not at hv
    have := v.isLt
    let u₁ : Fin n := ⟨v.val - 1, by omega⟩
    let u₂ : Fin n := ⟨v.val + 1, by omega⟩
    have hne : u₁ ≠ u₂ := fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [u₁, u₂] at this; omega
    have hset : (SimpleGraph.pathGraph n).neighborSet v = {u₁, u₂} := by
      ext w; simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff, u₁, u₂]; omega
    rw [hset, Set.ncard_pair hne]

theorem degMult_pathGraph_one {n : ℕ} (hn : 2 ≤ n) :
    degMult (SimpleGraph.pathGraph n) 1 = 2 := by
  classical
  rw [degMult_def]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [a, b] at this; omega
  have hfilter :
      (Finset.univ.filter fun v : Fin n ↦ vertexDeg (SimpleGraph.pathGraph n) v = 1) = {a, b} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexDeg_pathGraph hn,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
    split_ifs <;> omega
  rw [hfilter, Finset.card_pair hab]

theorem degMult_pathGraph_two {n : ℕ} (hn : 2 ≤ n) :
    degMult (SimpleGraph.pathGraph n) 2 = n - 2 := by
  classical
  rw [degMult_def]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [a, b] at this; omega
  have hfilter :
      (Finset.univ.filter fun v : Fin n ↦ vertexDeg (SimpleGraph.pathGraph n) v = 2) =
        Finset.univ \ {a, b} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexDeg_pathGraph hn,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, a, b]
    split_ifs <;> omega
  rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair hab]

theorem presentDegrees_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    presentDegrees (SimpleGraph.pathGraph n) = {1, 2} := by
  ext d
  rw [mem_presentDegrees_iff_exists]
  simp only [vertexDeg_pathGraph (by omega : 2 ≤ n), Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨v, hv⟩ ↦ by split_ifs at hv <;> omega, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨⟨0, by omega⟩, by simp⟩
  · exact ⟨⟨1, by omega⟩, by simp; omega⟩

@[simp, grind =] theorem curlingNumber_pathGraph_two :
    curlingNumber (SimpleGraph.pathGraph 2) = 2 := by
  rw [SimpleGraph.pathGraph_two_eq_top]; exact curlingNumber_top_fin (by omega)

@[simp, grind =] theorem compoundCurlingNumber_pathGraph_two :
    compoundCurlingNumber (SimpleGraph.pathGraph 2) = 2 := by
  rw [SimpleGraph.pathGraph_two_eq_top]; exact compoundCurlingNumber_top_fin (by omega)

@[simp, grind =] theorem curlingNumber_pathGraph_three :
    curlingNumber (SimpleGraph.pathGraph 3) = 2 := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_pathGraph_of_three_le le_rfl,
    Finset.sup_insert, Finset.sup_singleton, degMult_pathGraph_one (by omega),
    degMult_pathGraph_two (by omega)]; decide

/-- For $n \ge 4$, the curling number of the path graph $P_n$ is $n - 2$. -/
theorem curlingNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    curlingNumber (SimpleGraph.pathGraph n) = n - 2 := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_pathGraph_of_three_le (by omega),
    Finset.sup_insert, Finset.sup_singleton, degMult_pathGraph_one (by omega),
    degMult_pathGraph_two (by omega)]; exact max_eq_right (by omega)

/-- For $n \ge 3$, the compound curling number of the path graph $P_n$ is $2(n - 2)$. -/
theorem compoundCurlingNumber_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    compoundCurlingNumber (SimpleGraph.pathGraph n) = 2 * (n - 2) := by
  rw [compoundCurlingNumber_def, presentDegrees_pathGraph_of_three_le hn,
    Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), degMult_pathGraph_one (by omega),
    degMult_pathGraph_two (by omega)]

/-! #### Cycle graphs $C_n$ -/

/-- For $n \ge 3$, the curling number of the cycle graph $C_n$ is $n$. -/
theorem curlingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    curlingNumber (SimpleGraph.cycleGraph n) = n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  simpa using curlingNumber_eq_card_of_isRegularOfDegree
    (SimpleGraph.isRegularOfDegree_cycleGraph hn)

/-- For $n \ge 3$, the compound curling number of the cycle graph $C_n$ is $n$. -/
theorem compoundCurlingNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    compoundCurlingNumber (SimpleGraph.cycleGraph n) = n := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  simpa using compoundCurlingNumber_eq_card_of_isRegularOfDegree
    (SimpleGraph.isRegularOfDegree_cycleGraph hn)

/-! #### Wheel graphs $W_n = C_{n-1} + K_1$ -/

/-- The $n$-vertex wheel graph $W_n = C_{n-1} + K_1$ (`main.tex` line 221), realized on
`Option (Fin (n - 1))` as `SimpleGraph.wheelGraph (n - 1)` with central hub `none` and rim
`SimpleGraph.cycleGraph (n - 1)`. -/
abbrev wheelGraph (n : ℕ) : SimpleGraph (Option (Fin (n - 1))) :=
  SimpleGraph.wheelGraph (n - 1)

theorem wheelGraph_connected (n : ℕ) : (wheelGraph n).Connected :=
  SimpleGraph.connected_wheelGraph (n - 1)

@[grind =]
theorem vertexDeg_wheelGraph_none (n : ℕ) :
    vertexDeg (wheelGraph n) none = n - 1 := by
  rw [vertexDeg_def]
  have hset : (wheelGraph n).neighborSet none =
      (Option.some : Fin (n - 1) → Option (Fin (n - 1))) '' Set.univ := by
    ext (_ | i) <;> simp [wheelGraph]
  rw [hset, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem vertexDeg_wheelGraph_some {n : ℕ} (hn : 4 ≤ n) (i : Fin (n - 1)) :
    vertexDeg (wheelGraph n) (some i) = 3 := by
  rw [vertexDeg_def]
  have hset : (wheelGraph n).neighborSet (some i) =
      insert none (Option.some '' (SimpleGraph.cycleGraph (n - 1)).neighborSet i) := by
    ext (_ | j) <;> simp [wheelGraph]
  have hnot_mem : none ∉ Option.some '' (SimpleGraph.cycleGraph (n - 1)).neighborSet i := by simp
  have hdeg : ((SimpleGraph.cycleGraph (n - 1)).neighborSet i).ncard = 2 := by
    rw [← vertexDeg_def, vertexDeg_eq_degree]
    exact SimpleGraph.isRegularOfDegree_cycleGraph (by omega) i
  rw [hset, Set.ncard_insert_of_notMem hnot_mem,
    Set.ncard_image_of_injective _ (Option.some_injective _), hdeg]

theorem isRegularOfDegree_wheelGraph_four : (wheelGraph 4).IsRegularOfDegree 3 := by
  rintro (_ | i) <;>
    [rw [← vertexDeg_eq_degree, vertexDeg_wheelGraph_none];
     rw [← vertexDeg_eq_degree, vertexDeg_wheelGraph_some le_rfl]]

@[simp, grind =] theorem curlingNumber_wheelGraph_four : curlingNumber (wheelGraph 4) = 4 := by
  simpa using curlingNumber_eq_card_of_isRegularOfDegree isRegularOfDegree_wheelGraph_four

@[simp, grind =]
theorem compoundCurlingNumber_wheelGraph_four : compoundCurlingNumber (wheelGraph 4) = 4 := by
  simpa using compoundCurlingNumber_eq_card_of_isRegularOfDegree isRegularOfDegree_wheelGraph_four

theorem presentDegrees_wheelGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    presentDegrees (wheelGraph n) = {n - 1, 3} := by
  ext d; rw [mem_presentDegrees_iff_exists]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | i, rfl⟩
    · exact Or.inl (vertexDeg_wheelGraph_none n)
    · exact Or.inr (vertexDeg_wheelGraph_some (by omega) i)
  · rintro (rfl | rfl)
    · exact ⟨none, vertexDeg_wheelGraph_none n⟩
    · exact ⟨some ⟨0, by omega⟩, vertexDeg_wheelGraph_some (by omega) _⟩

theorem degMult_wheelGraph_hub {n : ℕ} (hn : 5 ≤ n) : degMult (wheelGraph n) (n - 1) = 1 := by
  classical
  rw [degMult_def]
  have hfilter :
      (Finset.univ.filter fun v : Option (Fin (n - 1)) ↦ vertexDeg (wheelGraph n) v = n - 1) =
        {none} := by
    ext (_ | i)
    · simp [-vertexDeg_eq_degree, vertexDeg_wheelGraph_none]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        vertexDeg_wheelGraph_some (by omega : 4 ≤ n), Finset.mem_singleton, reduceCtorEq, iff_false]
      omega
  rw [hfilter, Finset.card_singleton]

theorem degMult_wheelGraph_three {n : ℕ} (hn : 5 ≤ n) : degMult (wheelGraph n) 3 = n - 1 := by
  classical
  rw [degMult_def]
  have hfilter :
      (Finset.univ.filter fun v : Option (Fin (n - 1)) ↦ vertexDeg (wheelGraph n) v = 3) =
        Finset.univ.erase none := by
    ext (_ | i)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexDeg_wheelGraph_none,
        Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]; omega
    · simp [-vertexDeg_eq_degree, vertexDeg_wheelGraph_some (by omega : 4 ≤ n)]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ none), Finset.card_univ,
    Fintype.card_option, Fintype.card_fin]; omega

/-- For $n \ge 5$, the curling number of the wheel graph $W_n$ is $n - 1$. -/
theorem curlingNumber_wheelGraph {n : ℕ} (hn : 5 ≤ n) : curlingNumber (wheelGraph n) = n - 1 := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_wheelGraph_of_five_le hn,
    Finset.sup_insert, Finset.sup_singleton, degMult_wheelGraph_hub hn,
    degMult_wheelGraph_three hn]
  exact max_eq_right (by omega)

/-- For $n \ge 5$, the compound curling number of the wheel graph $W_n$ is $n - 1$. -/
theorem compoundCurlingNumber_wheelGraph {n : ℕ} (hn : 5 ≤ n) :
    compoundCurlingNumber (wheelGraph n) = n - 1 := by
  rw [compoundCurlingNumber_def, presentDegrees_wheelGraph_of_five_le hn,
    Finset.prod_pair (by omega : n - 1 ≠ 3), degMult_wheelGraph_hub hn,
    degMult_wheelGraph_three hn, one_mul]

/-! #### Ladder graphs $L_n = P_n \square P_2$ -/

/-- The ladder graph $L_n = P_n \square P_2$ on `Fin n × Fin 2`. -/
abbrev ladderGraph (n : ℕ) : SimpleGraph (Fin n × Fin 2) :=
  SimpleGraph.pathGraph n □ SimpleGraph.pathGraph 2

theorem ladderGraph_connected {n : ℕ} (hn : 1 ≤ n) : (ladderGraph n).Connected :=
  (SimpleGraph.connected_pathGraph.mpr (by omega)).boxProd
    (SimpleGraph.connected_pathGraph.mpr (by decide))

theorem vertexDeg_ladderGraph {n : ℕ} (hn : 2 ≤ n) (x : Fin n × Fin 2) :
    vertexDeg (ladderGraph n) x = if x.1.val = 0 ∨ x.1.val = n - 1 then 2 else 3 := by
  classical
  have hdeg2 : (SimpleGraph.pathGraph 2).degree x.2 = 1 := by
    rw [← vertexDeg_eq_degree, SimpleGraph.pathGraph_two_eq_top, vertexDeg_eq_degree,
      SimpleGraph.complete_graph_degree, Fintype.card_fin]
  rw [vertexDeg_eq_degree, SimpleGraph.degree_boxProd, ← vertexDeg_eq_degree,
    vertexDeg_pathGraph hn, hdeg2]; split_ifs <;> rfl

theorem isRegularOfDegree_ladderGraph_two : (ladderGraph 2).IsRegularOfDegree 2 := by
  classical
  intro x; rw [← vertexDeg_eq_degree, vertexDeg_ladderGraph le_rfl]
  have := x.1.isLt; split_ifs <;> omega

@[simp, grind =] theorem curlingNumber_ladderGraph_two : curlingNumber (ladderGraph 2) = 4 := by
  classical
  simpa using curlingNumber_eq_card_of_isRegularOfDegree isRegularOfDegree_ladderGraph_two

@[simp, grind =]
theorem compoundCurlingNumber_ladderGraph_two : compoundCurlingNumber (ladderGraph 2) = 4 := by
  classical
  simpa using compoundCurlingNumber_eq_card_of_isRegularOfDegree isRegularOfDegree_ladderGraph_two

theorem presentDegrees_ladderGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    presentDegrees (ladderGraph n) = {2, 3} := by
  ext d; rw [mem_presentDegrees_iff_exists]
  simp only [vertexDeg_ladderGraph (by omega : 2 ≤ n), Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨x, hx⟩ ↦ by split_ifs at hx <;> omega, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨(⟨0, by omega⟩, 0), by simp⟩
  · exact ⟨(⟨1, by omega⟩, 0), by simp; omega⟩

theorem degMult_ladderGraph_two_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    degMult (ladderGraph n) 2 = 4 := by
  classical
  rw [degMult_def]
  let ends : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 1, by omega⟩}
  have hends_card : ends.card = 2 :=
    Finset.card_pair fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega
  have hfilter :
      (Finset.univ.filter fun x : Fin n × Fin 2 ↦ vertexDeg (ladderGraph n) x = 2) =
        ends ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      vertexDeg_ladderGraph (by omega : 2 ≤ n), Finset.mem_product, and_true, ends,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    split_ifs <;> omega
  rw [hfilter, Finset.card_product, hends_card, Finset.card_univ, Fintype.card_fin]

theorem degMult_ladderGraph_three_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    degMult (ladderGraph n) 3 = 2 * (n - 2) := by
  have hsum := sum_degMult (ladderGraph n)
  rw [presentDegrees_ladderGraph_of_three_le hn, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    degMult_ladderGraph_two_of_three_le hn, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hsum
  omega

/-- For $n \ge 3$, the compound curling number of the ladder graph $L_n$ is $8(n - 2)$. -/
theorem compoundCurlingNumber_ladderGraph {n : ℕ} (hn : 3 ≤ n) :
    compoundCurlingNumber (ladderGraph n) = 8 * (n - 2) := by
  rw [compoundCurlingNumber_def, presentDegrees_ladderGraph_of_three_le hn,
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 3), degMult_ladderGraph_two_of_three_le hn,
    degMult_ladderGraph_three_of_three_le hn]
  ring

/-- For $n \ge 3$, the curling number of the ladder graph $L_n$ is $\max(4, 2(n - 2))$. -/
theorem curlingNumber_ladderGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    curlingNumber (ladderGraph n) = max 4 (2 * (n - 2)) := by
  rw [curlingNumber_eq_sup_degMult, presentDegrees_ladderGraph_of_three_le hn,
    Finset.sup_insert, Finset.sup_singleton, degMult_ladderGraph_two_of_three_le hn,
    degMult_ladderGraph_three_of_three_le hn]

@[simp, grind =]
theorem curlingNumber_ladderGraph_three : curlingNumber (ladderGraph 3) = 4 := by
  rw [curlingNumber_ladderGraph_of_three_le le_rfl]; decide

/-- For $n \ge 4$, the curling number of the ladder graph $L_n$ is $2(n - 2)$. -/
theorem curlingNumber_ladderGraph {n : ℕ} (hn : 4 ≤ n) :
    curlingNumber (ladderGraph n) = 2 * (n - 2) := by
  rw [curlingNumber_ladderGraph_of_three_le (by omega)]; exact max_eq_right (by omega)

/-! ### Compound curling number of disjoint graph unions -/

/-- General product formula for the compound curling number of a disjoint graph sum `G ⊕g H`. -/
theorem compoundCurlingNumber_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    compoundCurlingNumber (G ⊕g H) =
      ∏ d ∈ presentDegrees G ∪ presentDegrees H, (degMult G d + degMult H d) := by
  rw [compoundCurlingNumber_def, presentDegrees_sum]
  exact Finset.prod_congr rfl fun d _ ↦ degMult_sum G H d

/-- Single-shared-degree formula for the compound curling number of `G ⊕g H`: when `G` and `H`
share a unique present vertex degree `d₀`, $\mathrm{cn}^c(G \oplus_g H)$ decomposes as a linear
combination of $\mathrm{cn}^c(G)$ and $\mathrm{cn}^c(H)$. -/
theorem compoundCurlingNumber_sum_of_inter_eq_singleton
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {d₀ : ℕ}
    (hinter : presentDegrees G ∩ presentDegrees H = {d₀}) :
    compoundCurlingNumber (G ⊕g H) =
      compoundCurlingNumber G * (∏ d ∈ presentDegrees H \ {d₀}, degMult H d) +
        compoundCurlingNumber H * (∏ d ∈ presentDegrees G \ {d₀}, degMult G d) := by
  obtain ⟨hdG, hdH⟩ := Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self d₀)
  set A := presentDegrees G \ {d₀}
  set B := presentDegrees H \ {d₀}
  have hG_eq : presentDegrees G = insert d₀ A := by
    ext d; simp only [A, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases h : d = d₀ <;> simp [h, hdG]
  have hH_eq : presentDegrees H = insert d₀ B := by
    ext d; simp only [B, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases h : d = d₀ <;> simp [h, hdH]
  have hdA : d₀ ∉ A := by simp [A]
  have hdB : d₀ ∉ B := by simp [B]
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun d hd_in_A hd_in_B ↦ ?_
    have hd_inter : d ∈ presentDegrees G ∩ presentDegrees H :=
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hd_in_A).1, (Finset.mem_sdiff.mp hd_in_B).1⟩
    rw [hinter] at hd_inter
    exact (Finset.mem_sdiff.mp hd_in_A).2 hd_inter
  have hunion : presentDegrees G ∪ presentDegrees H = insert d₀ (A ∪ B) := by
    ext d; rw [Finset.mem_union, hG_eq, hH_eq]; simp [or_left_comm, or_assoc]
  have hdAB : d₀ ∉ A ∪ B := by simp [hdA, hdB]
  have hprodA : ∏ d ∈ A, (degMult G d + degMult H d) = ∏ d ∈ A, degMult G d := by
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hnotH : d ∉ presentDegrees H := fun hh ↦
      (Finset.mem_sdiff.mp hd).2 (hinter ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hd).1, hh⟩)
    rw [degMult_eq_zero_of_not_mem_presentDegrees hnotH, add_zero]
  have hprodB : ∏ d ∈ B, (degMult G d + degMult H d) = ∏ d ∈ B, degMult H d := by
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    have hnotG : d ∉ presentDegrees G := fun hg ↦
      (Finset.mem_sdiff.mp hd).2 (hinter ▸ Finset.mem_inter.mpr ⟨hg, (Finset.mem_sdiff.mp hd).1⟩)
    rw [degMult_eq_zero_of_not_mem_presentDegrees hnotG, zero_add]
  have hcnG : compoundCurlingNumber G = degMult G d₀ * ∏ d ∈ A, degMult G d := by
    rw [compoundCurlingNumber_def, hG_eq, Finset.prod_insert hdA]
  have hcnH : compoundCurlingNumber H = degMult H d₀ * ∏ d ∈ B, degMult H d := by
    rw [compoundCurlingNumber_def, hH_eq, Finset.prod_insert hdB]
  rw [compoundCurlingNumber_sum, hunion, Finset.prod_insert hdAB, Finset.prod_union hdisjAB,
    hprodA, hprodB, hcnG, hcnH]
  ring

/-- Multiplicativity of the compound curling number across disjoint-degree graph sums. -/
theorem compoundCurlingNumber_sum_of_disjoint {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hdisj : Disjoint (presentDegrees G) (presentDegrees H)) :
    compoundCurlingNumber (G ⊕g H) = compoundCurlingNumber G * compoundCurlingNumber H := by
  rw [compoundCurlingNumber_sum, Finset.prod_union hdisj, compoundCurlingNumber_def,
    compoundCurlingNumber_def]
  congr 1
  · refine Finset.prod_congr rfl fun d hd ↦ ?_
    rw [degMult_eq_zero_of_not_mem_presentDegrees (Finset.disjoint_left.mp hdisj hd), add_zero]
  · refine Finset.prod_congr rfl fun d hd ↦ ?_
    rw [degMult_eq_zero_of_not_mem_presentDegrees (Finset.disjoint_right.mp hdisj hd), zero_add]

/-! ### Single-edge deletion $G - uv$: regular graphs, universal formulas, and counterexamples -/

/-- Deleting an edge `s(u, v)` (`G.Adj u v`) decreases `vertexDeg` at `u` by `1`. -/
theorem vertexDeg_deleteEdge_left {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    vertexDeg (G.deleteEdges {s(u, v)}) u = vertexDeg G u - 1 := by
  rw [vertexDeg_def, vertexDeg_def]
  have hset : (G.deleteEdges {s(u, v)}).neighborSet u = G.neighborSet u \ {v} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Set.mem_sdiff]
    refine ⟨fun ⟨hw, hne⟩ ↦ ⟨hw, fun hEq ↦ hne (hEq ▸ rfl)⟩, fun ⟨hw, hne⟩ ↦ ⟨hw, fun hEq ↦ ?_⟩⟩
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨hu_eq, _⟩
    · exact hne rfl
    · exact huv.ne hu_eq
  rw [hset, Set.ncard_sdiff_singleton_of_mem huv]

/-- Deleting an edge `s(u, v)` (`G.Adj u v`) decreases `vertexDeg` at `v` by `1`. -/
theorem vertexDeg_deleteEdge_right {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    vertexDeg (G.deleteEdges {s(u, v)}) v = vertexDeg G v - 1 := by
  rw [Sym2.eq_swap]; exact vertexDeg_deleteEdge_left huv.symm

/-- Deleting an edge `s(u, v)` leaves `vertexDeg` unchanged at every vertex `w ≠ u, v`. -/
theorem vertexDeg_deleteEdge_of_ne {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    vertexDeg (G.deleteEdges {s(u, v)}) w = vertexDeg G w := by
  rw [vertexDeg_def, vertexDeg_def]
  have hset : (G.deleteEdges {s(u, v)}).neighborSet w = G.neighborSet w := by ext x; simp [hwu, hwv]
  rw [hset]

private theorem one_le_vertexDeg_of_adj {V : Type*} [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) : 1 ≤ vertexDeg G u := by
  rw [vertexDeg_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv⟩

private theorem card_filter_eq_rest_add_two {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (hne : u ≠ v) (f : V → ℕ) {c x : ℕ} (hu : f u = c) (hv : f v = c) :
    (Finset.univ.filter fun w : V ↦ f w = x).card =
      ((Finset.univ \ {u, v}).filter fun w : V ↦ f w = x).card + (if c = x then 2 else 0) := by
  let rest : Finset V := Finset.univ \ {u, v}
  have hpart : (Finset.univ.filter fun w : V ↦ f w = x) =
      (rest.filter fun w ↦ f w = x) ∪ (({u, v} : Finset V).filter fun w ↦ f w = x) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, rest,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint (rest.filter fun w ↦ f w = x)
      (({u, v} : Finset V).filter fun w ↦ f w = x) :=
    Finset.disjoint_left.mpr fun _ hw1 hw2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw1).1).2 (Finset.mem_filter.mp hw2).1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  split_ifs with hcx
  · have hpair : (({u, v} : Finset V).filter fun w ↦ f w = x) = {u, v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> [exact hu.trans hcx; exact hv.trans hcx]
    rw [hpair, Finset.card_pair hne]
  · have hpair : (({u, v} : Finset V).filter fun w ↦ f w = x) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) <;> [exact fun h ↦ hcx (hu.symm.trans h);
        exact fun h ↦ hcx (hv.symm.trans h)]
    rw [hpair, Finset.card_empty]

/-- Degree multiplicities of `G.deleteEdges {s(u, v)}` when `u` and `v` are adjacent vertices of
equal degree `d` in `G`. -/
theorem degMult_deleteEdge_of_eq_deg {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} {d : ℕ}
    (huv : G.Adj u v) (hu : vertexDeg G u = d) (hv : vertexDeg G v = d) :
    2 ≤ degMult G d ∧
      degMult (G.deleteEdges {s(u, v)}) d = degMult G d - 2 ∧
      degMult (G.deleteEdges {s(u, v)}) (d - 1) = degMult G (d - 1) + 2 ∧
      ∀ x, x ≠ d → x ≠ d - 1 → degMult (G.deleteEdges {s(u, v)}) x = degMult G x := by
  classical
  have hd_pos : 1 ≤ d := hu ▸ one_le_vertexDeg_of_adj huv
  have hudel : vertexDeg (G.deleteEdges {s(u, v)}) u = d - 1 := by
    rw [vertexDeg_deleteEdge_left huv, hu]
  have hvdel : vertexDeg (G.deleteEdges {s(u, v)}) v = d - 1 := by
    rw [vertexDeg_deleteEdge_right huv, hv]
  have hrest_eq : ∀ x,
      ((Finset.univ \ {u, v}).filter fun w ↦ vertexDeg (G.deleteEdges {s(u, v)}) w = x) =
        (Finset.univ \ {u, v}).filter fun w ↦ vertexDeg G w = x := by
    intro x
    refine Finset.filter_congr fun w hw ↦ ?_
    have hnot : w ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [vertexDeg_deleteEdge_of_ne hnot.1 hnot.2]
  have hG : ∀ x, degMult G x =
      ((Finset.univ \ {u, v}).filter fun w ↦ vertexDeg G w = x).card +
        (if d = x then 2 else 0) := fun x ↦ by
    rw [degMult_def]; exact card_filter_eq_rest_add_two huv.ne (vertexDeg G) hu hv
  have hG' : ∀ x, degMult (G.deleteEdges {s(u, v)}) x =
      ((Finset.univ \ {u, v}).filter fun w ↦ vertexDeg G w = x).card +
        (if d - 1 = x then 2 else 0) := fun x ↦ by
    rw [degMult_def, card_filter_eq_rest_add_two huv.ne _ hudel hvdel, hrest_eq]
  refine ⟨by have := hG d; simp at this; omega, ?_, ?_, fun x hxd hxd1 ↦ ?_⟩
  · have := hG d; have := hG' d; split_ifs at * <;> omega
  · have := hG (d - 1); have := hG' (d - 1); split_ifs at * <;> omega
  · rw [hG' x, hG x]; split_ifs <;> omega

/-- Exact compound curling number of `G.deleteEdges {s(u, v)}` for a `k`-regular graph `G` on at
least $4$ vertices: deleting any edge yields $\mathrm{cn}^c(G - uv) = 2(|V(G)| - 2)$. -/
theorem compoundCurlingNumber_deleteEdge_of_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hn : 4 ≤ Fintype.card V) {u v : V} (huv : G.Adj u v) :
    compoundCurlingNumber (G.deleteEdges {s(u, v)}) = 2 * (Fintype.card V - 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hu : vertexDeg G u = k := by rw [vertexDeg_eq_degree, hreg u]
  have hv : vertexDeg G v = k := by rw [vertexDeg_eq_degree, hreg v]
  have hk_pos : 1 ≤ k := hu ▸ one_le_vertexDeg_of_adj huv
  obtain ⟨_, hdk, hdk1, hdother⟩ := degMult_deleteEdge_of_eq_deg huv hu hv
  have hmult_k : degMult G k = Fintype.card V := degMult_eq_card_of_isRegularOfDegree hreg
  have hmult_k1 : degMult G (k - 1) = 0 := by
    apply degMult_eq_zero_of_not_mem_presentDegrees
    rw [presentDegrees_eq_singleton_of_isRegularOfDegree hreg, Finset.mem_singleton]; omega
  have hpres : presentDegrees (G.deleteEdges {s(u, v)}) = {k, k - 1} := by
    ext x; rw [mem_presentDegrees_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hxk : x = k
    · subst hxk; rw [hdk, hmult_k]; omega
    · by_cases hxk1 : x = k - 1
      · subst hxk1; rw [hdk1, hmult_k1]; omega
      · have hnot : x ∉ presentDegrees G := by
          rw [presentDegrees_eq_singleton_of_isRegularOfDegree hreg, Finset.mem_singleton]
          exact hxk
        rw [hdother x hxk hxk1, degMult_eq_zero_of_not_mem_presentDegrees hnot]; simp [hxk, hxk1]
  rw [compoundCurlingNumber_def, hpres, Finset.prod_pair (by omega : k ≠ k - 1),
    hdk, hdk1, hmult_k, hmult_k1]
  omega

/-- Deleting any edge from a `k`-regular graph `G` on $n \ge 4$ vertices weakly increases the
compound curling number: $\mathrm{cn}^c(G) \le \mathrm{cn}^c(G - uv)$. -/
theorem compoundCurlingNumber_le_deleteEdge_of_isRegularOfDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hn : 4 ≤ Fintype.card V) {u v : V} (huv : G.Adj u v) :
    compoundCurlingNumber G ≤ compoundCurlingNumber (G.deleteEdges {s(u, v)}) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [compoundCurlingNumber_eq_card_of_isRegularOfDegree hreg,
    compoundCurlingNumber_deleteEdge_of_isRegularOfDegree hreg hn huv]
  omega

/-- Unified exact formula for `compoundCurlingNumber G` factoring out the multiplicities at `d` and
`d - 1` when `u` and `v` are adjacent vertices of degree `d`. -/
theorem compoundCurlingNumber_eq_mul_max_of_eq_deg {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d) (hv : vertexDeg G v = d) :
    compoundCurlingNumber G =
      (∏ x ∈ presentDegrees G \ {d, d - 1}, degMult G x) *
        degMult G d * max 1 (degMult G (d - 1)) := by
  have hd_pos : 1 ≤ d := hu ▸ one_le_vertexDeg_of_adj huv
  obtain ⟨hmult_ge, _, _, _⟩ := degMult_deleteEdge_of_eq_deg huv hu hv
  have hd_mem : d ∈ presentDegrees G := mem_presentDegrees_iff.mpr (by omega)
  set R := presentDegrees G \ {d, d - 1}
  have hd_not_R : d ∉ R := by simp [R]
  have hd1_not_R : d - 1 ∉ R := by simp [R]
  by_cases hs : 1 ≤ degMult G (d - 1)
  · have hd1_mem : d - 1 ∈ presentDegrees G := mem_presentDegrees_iff.mpr hs
    have hpres : presentDegrees G = insert d (insert (d - 1) R) := by
      ext x; simp only [Finset.mem_insert, R, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hxd : x = d
      · subst hxd; simp [hd_mem]
      · by_cases hxd1 : x = d - 1
        · subst hxd1; simp [hd1_mem]
        · simp [hxd, hxd1]
    have hd_not_ins : d ∉ insert (d - 1) R := by simp [hd_not_R]; omega
    rw [compoundCurlingNumber_def, hpres, Finset.prod_insert hd_not_ins,
      Finset.prod_insert hd1_not_R, max_eq_right hs]
    ring
  · have hs0 : degMult G (d - 1) = 0 := by omega
    have hd1_not_pres : d - 1 ∉ presentDegrees G := by rw [mem_presentDegrees_iff, hs0]; omega
    have hpres : presentDegrees G = insert d R := by
      ext x; simp only [Finset.mem_insert, R, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hxd : x = d
      · subst hxd; simp [hd_mem]
      · by_cases hxd1 : x = d - 1
        · subst hxd1; simp [hd1_not_pres, hxd]
        · simp [hxd, hxd1]
    rw [compoundCurlingNumber_def, hpres, Finset.prod_insert hd_not_R, hs0]; simp [Nat.mul_comm]

/-- Unified exact formula for `compoundCurlingNumber (G.deleteEdges {s(u, v)})` when `u` and `v` are
adjacent vertices of degree `d` in `G`. -/
theorem compoundCurlingNumber_deleteEdge_eq_mul_max {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d) (hv : vertexDeg G v = d) :
    compoundCurlingNumber (G.deleteEdges {s(u, v)}) =
      (∏ x ∈ presentDegrees G \ {d, d - 1}, degMult G x) *
        max 1 (degMult G d - 2) * (degMult G (d - 1) + 2) := by
  have hd_pos : 1 ≤ d := hu ▸ one_le_vertexDeg_of_adj huv
  obtain ⟨_, hdd, hdd1, hdother⟩ := degMult_deleteEdge_of_eq_deg huv hu hv
  set G' := G.deleteEdges {s(u, v)}
  set R := presentDegrees G \ {d, d - 1}
  have hd_not_R : d ∉ R := by simp [R]
  have hd1_not_R : d - 1 ∉ R := by simp [R]
  have hprod_R : ∏ x ∈ R, degMult G' x = ∏ x ∈ R, degMult G x := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hnot : x ∉ ({d, d - 1} : Finset ℕ) := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hdother x hnot.1 hnot.2
  by_cases ht : 1 ≤ degMult G d - 2
  · have hpres : presentDegrees G' = insert d (insert (d - 1) R) := by
      ext x; rw [mem_presentDegrees_iff]
      simp only [Finset.mem_insert, R, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hxd : x = d
      · subst hxd; rw [hdd]; omega
      · by_cases hxd1 : x = d - 1
        · subst hxd1; rw [hdd1]; omega
        · rw [hdother x hxd hxd1, ← mem_presentDegrees_iff]; simp [hxd, hxd1]
    have hd_not_ins : d ∉ insert (d - 1) R := by simp [hd_not_R]; omega
    rw [compoundCurlingNumber_def, hpres, Finset.prod_insert hd_not_ins,
      Finset.prod_insert hd1_not_R, hdd, hdd1, hprod_R, max_eq_right ht]; ring
  · have ht0 : degMult G d - 2 = 0 := by omega
    have hpres : presentDegrees G' = insert (d - 1) R := by
      ext x; rw [mem_presentDegrees_iff]
      simp only [Finset.mem_insert, R, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hxd : x = d
      · subst hxd; rw [hdd, ht0]; omega
      · by_cases hxd1 : x = d - 1
        · subst hxd1; rw [hdd1]; omega
        · rw [hdother x hxd hxd1, ← mem_presentDegrees_iff]; simp [hxd, hxd1]
    rw [compoundCurlingNumber_def, hpres, Finset.prod_insert hd1_not_R, hdd1, hprod_R, ht0]
    simp [Nat.mul_comm]

/-- Compound curling number of `G.deleteEdges {s(u, v)}` when `degMult G d - 2 = 0`. -/
theorem compoundCurlingNumber_deleteEdge_of_degMult_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d)
    (hv : vertexDeg G v = d) (ht0 : degMult G d - 2 = 0) :
    compoundCurlingNumber (G.deleteEdges {s(u, v)}) =
      (∏ x ∈ presentDegrees G \ {d, d - 1}, degMult G x) * (degMult G (d - 1) + 2) := by
  rw [compoundCurlingNumber_deleteEdge_eq_mul_max huv hu hv, ht0]; simp

/-- Compound curling number of `G.deleteEdges {s(u, v)}` when `1 ≤ degMult G d - 2`. -/
theorem compoundCurlingNumber_deleteEdge_of_three_le_degMult {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d)
    (hv : vertexDeg G v = d) (ht : 1 ≤ degMult G d - 2) :
    compoundCurlingNumber (G.deleteEdges {s(u, v)}) =
      (∏ x ∈ presentDegrees G \ {d, d - 1}, degMult G x) *
        (degMult G d - 2) * (degMult G (d - 1) + 2) := by
  rw [compoundCurlingNumber_deleteEdge_eq_mul_max huv hu hv, max_eq_right ht]

/-- Universal sharp criterion comparing `compoundCurlingNumber G` and
`compoundCurlingNumber (G.deleteEdges {s(u, v)})` for adjacent `u, v` of equal degree `d`. -/
theorem compoundCurlingNumber_le_deleteEdge_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d) (hv : vertexDeg G v = d) :
    compoundCurlingNumber G ≤ compoundCurlingNumber (G.deleteEdges {s(u, v)}) ↔
      degMult G d * max 1 (degMult G (d - 1)) ≤
        max 1 (degMult G d - 2) * (degMult G (d - 1) + 2) := by
  have hP_pos : 0 < ∏ x ∈ presentDegrees G \ {d, d - 1}, degMult G x :=
    Finset.prod_pos fun x hx ↦ mem_presentDegrees_iff.mp (Finset.mem_sdiff.mp hx).1
  rw [compoundCurlingNumber_eq_mul_max_of_eq_deg huv hu hv,
    compoundCurlingNumber_deleteEdge_eq_mul_max huv hu hv, mul_assoc, mul_assoc]
  exact mul_le_mul_iff_right₀ hP_pos

/-- Exact dichotomy for weak increase of the compound curling number under edge deletion when
`3 ≤ degMult G d` and `1 ≤ degMult G (d - 1)`. -/
theorem compoundCurlingNumber_le_deleteEdge_iff_of_three_le_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d)
    (hv : vertexDeg G v = d) (ht : 3 ≤ degMult G d) (hs : 1 ≤ degMult G (d - 1)) :
    compoundCurlingNumber G ≤ compoundCurlingNumber (G.deleteEdges {s(u, v)}) ↔
      degMult G (d - 1) ≤ degMult G d - 2 := by
  rw [compoundCurlingNumber_le_deleteEdge_iff huv hu hv,
    max_eq_right hs, max_eq_right (by omega : 1 ≤ degMult G d - 2)]
  set tStar := degMult G d - 2
  rw [show degMult G d = tStar + 2 by omega]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Exact dichotomy for strict decrease of the compound curling number under edge deletion when
`3 ≤ degMult G d` and `1 ≤ degMult G (d - 1)`. -/
theorem compoundCurlingNumber_deleteEdge_lt_iff_of_three_le_of_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} {d : ℕ} (huv : G.Adj u v) (hu : vertexDeg G u = d)
    (hv : vertexDeg G v = d) (ht : 3 ≤ degMult G d) (hs : 1 ≤ degMult G (d - 1)) :
    compoundCurlingNumber (G.deleteEdges {s(u, v)}) < compoundCurlingNumber G ↔
      degMult G d - 2 < degMult G (d - 1) := by
  rw [← not_le, compoundCurlingNumber_le_deleteEdge_iff_of_three_le_of_pos huv hu hv ht hs, not_le]

/-! #### Connected counterexamples on the boundary of the edge-deletion dichotomy -/

private theorem degMult_fin_eq' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ) :
    degMult G d = (Finset.univ.filter fun v : Fin n ↦ G.degree v = d).card := by
  rw [degMult_def]; exact congrArg Finset.card (Finset.filter_congr fun v _ ↦ by simp)

private theorem presentDegrees_fin_eq' {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    presentDegrees G = Finset.univ.image (fun v : Fin n ↦ G.degree v) := by
  ext d; rw [mem_presentDegrees_iff_exists]; simp [vertexDeg_eq_degree]

/-- The 5-vertex bull graph (triangle `0-1-2` together with pendant edges `0-3` and `1-4`). -/
@[expose] def bullGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    ((u == 0 && (v == 1 || v == 2 || v == 3)) || (v == 0 && (u == 1 || u == 2 || u == 3)) ||
     (u == 1 && (v == 2 || v == 4)) || (v == 1 && (u == 2 || u == 4))) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel bullGraph.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

theorem bullGraph_connected : bullGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 5, bullGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

theorem bullGraph_adj_zero_one : bullGraph.Adj 0 1 := by decide

theorem bullGraph_deleteEdge_connected : (bullGraph.deleteEdges {s(0, 1)}).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h2 : ∀ w : Fin 5, (bullGraph.deleteEdges {s(0, 1)}).Reachable 2 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl 2
    · exact (SimpleGraph.Adj.reachable (v := 0) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (v := 1) (by decide)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h2 u).symm.trans (h2 v)

theorem bullGraph_vertexDeg_zero : vertexDeg bullGraph 0 = 3 := by rw [vertexDeg_eq_degree]; decide
theorem bullGraph_vertexDeg_one : vertexDeg bullGraph 1 = 3 := by rw [vertexDeg_eq_degree]; decide
theorem bullGraph_degMult_three : degMult bullGraph 3 = 2 := by rw [degMult_fin_eq']; decide
theorem bullGraph_degMult_two : degMult bullGraph 2 = 1 := by rw [degMult_fin_eq']; decide

theorem compoundCurlingNumber_bullGraph : compoundCurlingNumber bullGraph = 4 := by
  rw [compoundCurlingNumber_def, presentDegrees_fin_eq']
  have hpres : Finset.univ.image (fun v : Fin 5 ↦ bullGraph.degree v) = {3, 2, 1} := by decide
  rw [hpres]
  simp only [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({2, 1} : Finset ℕ)),
    Finset.prod_pair (by decide : (2 : ℕ) ≠ 1), degMult_fin_eq']; decide

theorem compoundCurlingNumber_bullGraph_deleteEdge :
    compoundCurlingNumber (bullGraph.deleteEdges {s(0, 1)}) = 6 := by
  rw [compoundCurlingNumber_deleteEdge_of_degMult_eq_two bullGraph_adj_zero_one
    bullGraph_vertexDeg_zero bullGraph_vertexDeg_one (by rw [bullGraph_degMult_three]),
    bullGraph_degMult_two, presentDegrees_fin_eq']
  have hdiff : Finset.univ.image (fun v : Fin 5 ↦ bullGraph.degree v) \ {3, 2} = {1} := by decide
  rw [hdiff, Finset.prod_singleton, degMult_fin_eq']; decide

/-- On `bullGraph`, `tStar = degMult bullGraph 3 - 2 = 0 < 1 = degMult bullGraph 2`, yet deleting
`s(0, 1)` strictly increases `compoundCurlingNumber` from `4` to `6`. -/
theorem bullGraph_counterexample_tStar_zero :
    degMult bullGraph 3 - 2 < degMult bullGraph 2 ∧
      compoundCurlingNumber bullGraph <
        compoundCurlingNumber (bullGraph.deleteEdges {s(0, 1)}) := by
  rw [bullGraph_degMult_three, bullGraph_degMult_two, compoundCurlingNumber_bullGraph,
    compoundCurlingNumber_bullGraph_deleteEdge]; decide

/-- Both $K_3$ (`⊤ : SimpleGraph (Fin 3)`) and $K_3 - s(0, 1)$ are connected,
`degMult K_3 2 - 2 = 1 ≥ 0 = degMult K_3 1`, yet deleting `s(0, 1)` strictly decreases
`compoundCurlingNumber` from `3` to `2`. -/
theorem top_fin_three_deleteEdge_connected :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Connected := by
  refine ⟨SimpleGraph.connected_top, SimpleGraph.Connected.mk fun u v ↦ ?_⟩
  have h2 : ∀ w : Fin 3, ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}).Reachable 2 w :=
    fun w ↦ by
      fin_cases w <;> [exact SimpleGraph.Adj.reachable (by decide);
        exact SimpleGraph.Adj.reachable (by decide); exact SimpleGraph.Reachable.refl 2]
  exact (h2 u).symm.trans (h2 v)

theorem compoundCurlingNumber_top_fin_three_gt_deleteEdge :
    degMult (⊤ : SimpleGraph (Fin 3)) 1 ≤ degMult (⊤ : SimpleGraph (Fin 3)) 2 - 2 ∧
      compoundCurlingNumber ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}) <
        compoundCurlingNumber (⊤ : SimpleGraph (Fin 3)) := by
  have hm2 : degMult (⊤ : SimpleGraph (Fin 3)) 2 = 3 := by rw [degMult_fin_eq']; decide
  have hm1 : degMult (⊤ : SimpleGraph (Fin 3)) 1 = 0 := by rw [degMult_fin_eq']; decide
  have hcn : compoundCurlingNumber (⊤ : SimpleGraph (Fin 3)) = 3 :=
    compoundCurlingNumber_top_fin (by decide)
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hv0 : vertexDeg (⊤ : SimpleGraph (Fin 3)) 0 = 2 := by rw [vertexDeg_eq_degree]; decide
  have hv1 : vertexDeg (⊤ : SimpleGraph (Fin 3)) 1 = 2 := by rw [vertexDeg_eq_degree]; decide
  have hdel : compoundCurlingNumber ((⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}) = 2 := by
    rw [compoundCurlingNumber_deleteEdge_of_three_le_degMult hadj hv0 hv1 (by rw [hm2]),
      hm2, hm1, presentDegrees_fin_eq']
    have hdiff :
        Finset.univ.image (fun v : Fin 3 ↦ (⊤ : SimpleGraph (Fin 3)).degree v) \ {2, 1} = ∅ := by
      decide
    rw [hdiff]; decide
  rw [hm2, hm1, hcn, hdel]; decide

end Papers.arxiv_1506_00813
