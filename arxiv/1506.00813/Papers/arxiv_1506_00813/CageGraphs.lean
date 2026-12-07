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

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import Papers.arxiv_1506_00813.UnionsAndSubgraphs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic

/-!
# Cage Graphs, the Moore Lower Bound, and the `(4, 5)`-Cage Counterexample

This module formalizes Section 2.1 item 7 (`main.tex` lines 225–232) of Johan Kok, Naduvath Sudev,
and Chithra Sudev, *On the Curling Number of Certain Graphs* (`arXiv:1506.00813v2`), in Lean with
standard axioms:

* The cage predicate `IsCage m n G` and the exact curling/compound-curling identities
  $\mathrm{cn}(G) = |V(G)|$ and $\mathrm{cn}^c(G) = \mathrm{cn}(G)$ for every $(m, n)$-cage.
* The paper's closed-form Moore expression `mooreBound m n`, its identification with the general
  breadth-first Moore numbers `SimpleGraph.mooreBoundOdd` and `SimpleGraph.mooreBoundEven` from
  `PaperLib.Combinatorics.SimpleGraph.MooreBound`, and the universal lower bounds
  `mooreBound m n ≤ Fintype.card V` (`mooreBound_le_card_of_isCage`) and
  `mooreBound m n ≤ curlingNumber G` (`mooreBound_le_curlingNumber_of_isCage`).
* Exact Moore-bound attainment for $(2, n)$-cages ($C_n$), $(m, 3)$-cages ($K_{m+1}$), and
  $(m, 4)$-cages ($K_{m,m}$).
* A self-contained disproof of exact equality $\mathrm{cn}(G) = f(m, n)$ for general $(m, n)$-cages
  at $(m, n) = (4, 5)$: we construct Robertson's connected 19-vertex $4$-regular graph
  `robertsonGraph` of girth $5$, prove via Hermitian spectral theory that no $4$-regular graph of
  girth $5$ exists on `mooreBound 4 5 = 17` vertices
  (`not_exists_four_regular_egirth_five_fin_17`), and obtain a connected $(4, 5)$-cage
  `cageGraph45` satisfying `mooreBound 4 5 < curlingNumber cageGraph45`
  (`mooreBound_lt_curlingNumber_cageGraph45`).

## Main declarations

* `Papers.arxiv_1506_00813.IsCage`, `Papers.arxiv_1506_00813.curlingNumber_eq_card_of_isCage`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_eq_curlingNumber_of_isCage`.
* `Papers.arxiv_1506_00813.mooreBound`,
  `Papers.arxiv_1506_00813.mooreBound_eq_mooreBoundOdd`,
  `Papers.arxiv_1506_00813.mooreBound_eq_mooreBoundEven`,
  `Papers.arxiv_1506_00813.mooreBound_le_card_of_isCage`,
  `Papers.arxiv_1506_00813.mooreBound_le_curlingNumber_of_isCage`.
* `Papers.arxiv_1506_00813.isCage_cycleGraph`, `Papers.arxiv_1506_00813.isCage_top`,
  `Papers.arxiv_1506_00813.isCage_completeBipartiteGraph`, and their exact Moore-bound curling
  number evaluations.
* `Papers.arxiv_1506_00813.robertsonGraph`,
  `Papers.arxiv_1506_00813.not_exists_four_regular_egirth_five_fin_17`,
  `Papers.arxiv_1506_00813.cageGraph45`, `Papers.arxiv_1506_00813.cageGraph45_connected`,
  `Papers.arxiv_1506_00813.isCage_cageGraph45`, and
  `Papers.arxiv_1506_00813.mooreBound_lt_curlingNumber_cageGraph45`.

## Source correspondence

* Section 2.1 item 7 (`main.tex` lines 225–232): `IsCage`, `mooreBound`,
  `curlingNumber_eq_card_of_isCage`, `compoundCurlingNumber_eq_curlingNumber_of_isCage`,
  `mooreBound_le_curlingNumber_of_isCage`, `isCage_cycleGraph`, `isCage_top`, and
  `isCage_completeBipartiteGraph`.

## Formalization Notes

* Section 2.1 item 7 (`main.tex` lines 225–232) equates the order $f(m, n)$ (and hence the curling
  number) of a general $(m, n)$-cage to the Moore formula
  $\frac{m(m-1)^{(n-1)/2} - 2}{m - 2}$ (odd $n$) or $\frac{2(m-1)^{n/2} - 2}{m - 2}$ (even $n$).
  In general this expression is the Moore lower bound (`mooreBound_le_curlingNumber_of_isCage`),
  attained with equality iff an $(m, n)$-Moore graph exists: at $(m, n) = (4, 5)$,
  `mooreBound 4 5 = 17`, whereas no $(4, 5)$-Moore graph exists on $17$ vertices and the connected
  $(4, 5)$-cage `cageGraph45` satisfies `17 < curlingNumber cageGraph45`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1506_00813

/-! ### Cage graphs, regularity parameters, and basic curling identities -/

/-- A finite simple graph `G` is an `(m, n)`-cage if it is `m`-regular of girth `n` (`G.egirth = n`)
and minimizes vertex count among all finite `m`-regular simple graphs of girth `n`. -/
def IsCage (m n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.IsRegularOfDegree m ∧ G.egirth = n ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [H.LocallyFinite],
      H.IsRegularOfDegree m → H.egirth = n → Fintype.card V ≤ Fintype.card W

theorem isCage_def (m n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    IsCage m n G ↔
      G.IsRegularOfDegree m ∧ G.egirth = n ∧
        ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [H.LocallyFinite],
          H.IsRegularOfDegree m → H.egirth = n → Fintype.card V ≤ Fintype.card W := by
  rfl

private theorem nonempty_of_egirth_eq_coe {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (heg : G.egirth = n) : Nonempty V := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hbot : G = ⊥ := Subsingleton.elim G ⊥
  rw [hbot, SimpleGraph.egirth_bot] at heg
  exact ENat.natCast_ne_top n heg.symm

private theorem exists_isCycle_of_egirth_eq_coe {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (heg : G.egirth = n) : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = n := by
  have hnot_acyc : ¬ G.IsAcyclic := by
    rw [← SimpleGraph.egirth_eq_top, heg]
    exact ENat.natCast_ne_top n
  obtain ⟨u, c, hc, hlen⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
  rw [heg] at hlen
  exact ⟨u, c, hc, Nat.cast_injective hlen.symm⟩

/-- Every `(m, n)`-cage has girth `n ≥ 3`. -/
theorem three_le_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) : 3 ≤ n := by
  obtain ⟨_, c, hc, rfl⟩ := exists_isCycle_of_egirth_eq_coe hcage.2.1
  exact hc.three_le_length

/-- Every `(m, n)`-cage has degree `m ≥ 2`. -/
theorem two_le_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) : 2 ≤ m := by
  obtain ⟨u, c, hc, _⟩ := exists_isCycle_of_egirth_eq_coe hcage.2.1
  have hv_u : vertexDeg G u = m := by rw [vertexDeg_eq_degree, hcage.1 u]
  rename_i instLF
  clear hcage instLF
  classical
  have hc_nn : ¬ c.Nil := hc.not_nil
  rw [← c.cons_tail_eq hc_nn] at hc
  let b : V := c.snd
  let p : G.Walk b u := c.tail
  have hab : G.Adj u b := c.adj_snd hc_nn
  have hnot_edges : s(u, b) ∉ p.edges := ((SimpleGraph.Walk.cons_isCycle_iff p hab).mp hc).2
  have hp_nn : ¬ p.Nil := fun hnil ↦ by
    have hlen : p.length = 0 := SimpleGraph.Walk.Nil.length_eq_zero hnil
    have h3 : 3 ≤ (SimpleGraph.Walk.cons hab p).length := hc.three_le_length
    rw [SimpleGraph.Walk.length_cons, hlen] at h3
    omega
  let y : V := p.penultimate
  have hyu : G.Adj y u := p.adj_penultimate hp_nn
  have hmem_p : s(u, y) ∈ p.edges := by
    rw [← p.concat_dropLast hyu, SimpleGraph.Walk.edges_concat]
    simp [y, Sym2.eq_swap]
  have hby : b ≠ y := fun hEq ↦ hnot_edges (by
    have hsym : s(u, b) = s(u, y) := congrArg (fun z ↦ s(u, z)) hEq
    rw [hsym]
    exact hmem_p)
  have hsub : ({b, y} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxb | hx'
    · rw [hxb]; exact (G.mem_neighborFinset u b).mpr hab
    · rw [Finset.mem_singleton.mp hx']; exact (G.mem_neighborFinset u y).mpr hyu.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hby, SimpleGraph.card_neighborFinset_eq_degree, ← vertexDeg_eq_degree,
    hv_u] at hcard
  exact hcard

/-- Every `(m, n)`-cage `G` has curling number equal to its vertex count `Fintype.card V`. -/
theorem curlingNumber_eq_card_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) :
    curlingNumber G = Fintype.card V := by
  have : Nonempty V := nonempty_of_egirth_eq_coe hcage.2.1
  exact curlingNumber_eq_card_of_isRegularOfDegree hcage.1

/-- Every `(m, n)`-cage `G` has compound curling number equal to its curling number. -/
theorem compoundCurlingNumber_eq_curlingNumber_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) :
    compoundCurlingNumber G = curlingNumber G := by
  have : Nonempty V := nonempty_of_egirth_eq_coe hcage.2.1
  exact compoundCurlingNumber_eq_curlingNumber_of_isRegularOfDegree hcage.1

/-! ### The Moore bound and universal lower bounds for `(m, n)`-cages -/

/-- The Moore bound $f(m, n)$ for the order of an $(m, n)$-cage: equal to $n$ when $m = 2$,
$\frac{m(m-1)^{(n-1)/2} - 2}{m - 2}$ for odd $n$, and $\frac{2(m-1)^{n/2} - 2}{m - 2}$ for even
$n$. -/
def mooreBound (m n : ℕ) : ℕ :=
  if m = 2 then n
  else if n % 2 = 1 then (m * (m - 1) ^ ((n - 1) / 2) - 2) / (m - 2)
  else (2 * (m - 1) ^ (n / 2) - 2) / (m - 2)

theorem mooreBound_def (m n : ℕ) :
    mooreBound m n =
      if m = 2 then n
      else if n % 2 = 1 then (m * (m - 1) ^ ((n - 1) / 2) - 2) / (m - 2)
      else (2 * (m - 1) ^ (n / 2) - 2) / (m - 2) := by
  rfl

@[simp, grind =]
theorem mooreBound_two (n : ℕ) : mooreBound 2 n = n := by simp [mooreBound]

private theorem mul_mooreBoundOdd_add_two {m : ℕ} (hm : 3 ≤ m) (r : ℕ) :
    (m - 2) * SimpleGraph.mooreBoundOdd m r + 2 = m * (m - 1) ^ r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  simp only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [SimpleGraph.mooreBoundOdd_succ, show k + 3 - 1 = k + 2 by omega]
    calc
      (k + 1) * (SimpleGraph.mooreBoundOdd (k + 3) r + (k + 3) * (k + 2) ^ r) + 2
        = ((k + 1) * SimpleGraph.mooreBoundOdd (k + 3) r + 2) +
            (k + 1) * (k + 3) * (k + 2) ^ r := by ring
      _ = (k + 3) * (k + 2) ^ r + (k + 1) * (k + 3) * (k + 2) ^ r := by rw [ih]
      _ = (k + 3) * (k + 2) ^ (r + 1) := by ring

private theorem mul_mooreBoundEven_add_two {m : ℕ} (hm : 3 ≤ m) (r : ℕ) :
    (m - 2) * SimpleGraph.mooreBoundEven m r + 2 = 2 * (m - 1) ^ r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  simp only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [SimpleGraph.mooreBoundEven_succ, show k + 3 - 1 = k + 2 by omega]
    calc
      (k + 1) * (SimpleGraph.mooreBoundEven (k + 3) r + 2 * (k + 2) ^ r) + 2
        = ((k + 1) * SimpleGraph.mooreBoundEven (k + 3) r + 2) +
            (k + 1) * 2 * (k + 2) ^ r := by ring
      _ = 2 * (k + 2) ^ r + (k + 1) * 2 * (k + 2) ^ r := by rw [ih]
      _ = 2 * (k + 2) ^ (r + 1) := by ring

/-- For `m ≥ 2` and odd `n = 2r + 1`, `mooreBound m n` agrees with `SimpleGraph.mooreBoundOdd m r`.
-/
theorem mooreBound_eq_mooreBoundOdd {m r : ℕ} (hm : 2 ≤ m) :
    mooreBound m (2 * r + 1) = SimpleGraph.mooreBoundOdd m r := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp [mooreBound, SimpleGraph.mooreBoundOdd_def]; omega
  · have hne : m ≠ 2 := by omega
    have hmod : (2 * r + 1) % 2 = 1 := by omega
    have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
    simp only [mooreBound, hne, hmod, ↓reduceIte, hdiv]
    have hid := mul_mooreBoundOdd_add_two hm3 r
    have hsub : m * (m - 1) ^ r - 2 = SimpleGraph.mooreBoundOdd m r * (m - 2) := by
      rw [mul_comm (SimpleGraph.mooreBoundOdd m r)]; omega
    rw [hsub, Nat.mul_div_cancel _ (by omega)]

/-- For `m ≥ 2` and even `n = 2r`, `mooreBound m n` agrees with `SimpleGraph.mooreBoundEven m r`.
-/
theorem mooreBound_eq_mooreBoundEven {m r : ℕ} (hm : 2 ≤ m) :
    mooreBound m (2 * r) = SimpleGraph.mooreBoundEven m r := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · simp [mooreBound, SimpleGraph.mooreBoundEven_def]
  · have hne : m ≠ 2 := by omega
    have hmod : ¬ ((2 * r) % 2 = 1) := by omega
    have hdiv : (2 * r) / 2 = r := by omega
    simp only [mooreBound, hne, hmod, ↓reduceIte, hdiv]
    have hid := mul_mooreBoundEven_add_two hm3 r
    have hsub : 2 * (m - 1) ^ r - 2 = SimpleGraph.mooreBoundEven m r * (m - 2) := by
      rw [mul_comm (SimpleGraph.mooreBoundEven m r)]; omega
    rw [hsub, Nat.mul_div_cancel _ (by omega)]

@[simp, grind =]
theorem mooreBound_three {m : ℕ} (hm : 2 ≤ m) : mooreBound m 3 = m + 1 := by
  simpa [add_comm] using (mooreBound_eq_mooreBoundOdd (r := 1) hm).trans
    (SimpleGraph.mooreBoundOdd_one_right m)

@[simp, grind =]
theorem mooreBound_four {m : ℕ} (hm : 2 ≤ m) : mooreBound m 4 = 2 * m := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, mooreBound_eq_mooreBoundEven hm,
    SimpleGraph.mooreBoundEven_succ, SimpleGraph.mooreBoundEven_one_right, pow_one]
  omega

@[simp, grind =]
theorem mooreBound_four_five : mooreBound 4 5 = 17 := by decide

/-- **General Moore lower bound for regular graphs**: every non-empty finite `m`-regular simple
graph (`m ≥ 2`) of extended girth at least `n` (`n ≥ 3`) has at least `mooreBound m n` vertices. -/
theorem mooreBound_le_card_of_isRegularOfDegree {m n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hreg : G.IsRegularOfDegree m) (heg : (n : ℕ∞) ≤ G.egirth) :
    mooreBound m n ≤ Fintype.card V := by
  have hv : ∀ v : V, vertexDeg G v = m := fun v ↦ by rw [vertexDeg_eq_degree, hreg v]
  rename_i instLF
  clear hreg instLF
  classical
  have hdeg : ∀ v : V, m ≤ G.degree v := fun v ↦ by rw [← vertexDeg_eq_degree, hv v]
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · rw [mooreBound_eq_mooreBoundEven hm]
    exact SimpleGraph.mooreBoundEven_le_card (G := G) (by omega) (by omega) hdeg
      (by simpa using heg)
  · rw [mooreBound_eq_mooreBoundOdd hm]
    exact SimpleGraph.mooreBoundOdd_le_card (G := G) hdeg (by simpa using heg)

/-- **Universal Moore vertex-count lower bound for `(m, n)`-cages**: every `(m, n)`-cage has at
least `mooreBound m n` vertices. -/
theorem mooreBound_le_card_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) :
    mooreBound m n ≤ Fintype.card V := by
  have : Nonempty V := nonempty_of_egirth_eq_coe hcage.2.1
  exact mooreBound_le_card_of_isRegularOfDegree (two_le_of_isCage hcage) (three_le_of_isCage hcage)
    hcage.1 hcage.2.1.symm.le

/-- **Universal Moore curling-number lower bound for `(m, n)`-cages**: every `(m, n)`-cage satisfies
`mooreBound m n ≤ curlingNumber G`. -/
theorem mooreBound_le_curlingNumber_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) :
    mooreBound m n ≤ curlingNumber G := by
  rw [curlingNumber_eq_card_of_isCage hcage]
  exact mooreBound_le_card_of_isCage hcage

/-- **Universal Moore compound-curling lower bound for `(m, n)`-cages**: every `(m, n)`-cage
satisfies `mooreBound m n ≤ compoundCurlingNumber G`. -/
theorem mooreBound_le_compoundCurlingNumber_of_isCage {m n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcage : IsCage m n G) :
    mooreBound m n ≤ compoundCurlingNumber G := by
  rw [compoundCurlingNumber_eq_curlingNumber_of_isCage hcage]
  exact mooreBound_le_curlingNumber_of_isCage hcage

/-! ### Exact Moore-bound attainment for `(2, n)`-, `(m, 3)`-, and `(m, 4)`-cages -/

/-- For $n \ge 3$, the cycle graph $C_n$ is a $(2, n)$-cage. -/
theorem isCage_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsCage 2 n (SimpleGraph.cycleGraph n) := by
  refine ⟨SimpleGraph.isRegularOfDegree_cycleGraph hn,
    SimpleGraph.egirth_cycleGraph_of_three_le hn, fun W _ H _ _ heg ↦ ?_⟩
  obtain ⟨u, p, hp, hlen⟩ := exists_isCycle_of_egirth_eq_coe heg
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega : 2 < n)).mpr ⟨u, p, hp, hlen⟩
  simpa using Fintype.card_le_of_injective f f.injective

theorem curlingNumber_cycleGraph_eq_mooreBound {n : ℕ} (hn : 3 ≤ n) :
    curlingNumber (SimpleGraph.cycleGraph n) = mooreBound 2 n := by
  rw [curlingNumber_cycleGraph hn, mooreBound_two]

/-- For $m \ge 2$, the complete graph $K_{m+1}$ is an $(m, 3)$-cage. -/
theorem isCage_top {m : ℕ} (hm : 2 ≤ m) : IsCage m 3 (⊤ : SimpleGraph (Fin (m + 1))) := by
  refine ⟨by simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin (m + 1)), ?_, ?_⟩
  · refine SimpleGraph.egirth_top ?_
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : 3 ≤ m + 1)
  · intro W _ H _ hreg heg
    classical
    obtain ⟨w₀⟩ := nonempty_of_egirth_eq_coe heg
    have hlt : m < Fintype.card W := by
      rw [← hreg w₀, ← vertexDeg_eq_degree]; exact vertexDeg_lt_card H w₀
    rw [Fintype.card_fin]; omega

theorem curlingNumber_top_succ_eq_mooreBound {m : ℕ} (hm : 2 ≤ m) :
    curlingNumber (⊤ : SimpleGraph (Fin (m + 1))) = mooreBound m 3 := by
  rw [curlingNumber_top_fin (by omega), mooreBound_three hm]

/-- For $m \ge 2$, `completeBipartiteGraph (Fin m) (Fin m)` has extended girth `4`. -/
theorem egirth_completeBipartiteGraph_self {m : ℕ} (hm : 2 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).egirth = 4 := by
  apply le_antisymm
  · let u₀ : Fin m := ⟨0, by omega⟩
    let u₁ : Fin m := ⟨1, by omega⟩
    have hne : u₀ ≠ u₁ := fun hEq ↦ by
      have := congrArg Fin.val hEq; dsimp [u₀, u₁] at this; omega
    have h00 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl u₀) (.inr u₀) := by simp
    have h01 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr u₀) (.inl u₁) := by simp
    have h11 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inl u₁) (.inr u₁) := by simp
    have h10 : (completeBipartiteGraph (Fin m) (Fin m)).Adj (.inr u₁) (.inl u₀) := by simp
    let p : (completeBipartiteGraph (Fin m) (Fin m)).Walk (.inr u₀) (.inl u₀) :=
      .cons h01 (.cons h11 (.cons h10 .nil))
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff,
        SimpleGraph.Walk.cons_isPath_iff]
      simp [hne, hne.symm]
    have hp_edges : s(Sum.inl u₀, Sum.inr u₀) ∉ p.edges := by simp [p, hne]
    have hcyc : (SimpleGraph.Walk.cons h00 p).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p h00).mpr ⟨hp_path, hp_edges⟩
    simpa [p] using hcyc.egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro hlen
      rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | _⟩⟩⟩
      · simp at hlen
      · simp at hlen
      · simp at hlen
      · rename_i b c
        cases a <;> cases b <;> cases c <;> simp [completeBipartiteGraph_adj] at h₁ h₂ h₃
      · simp [SimpleGraph.Walk.length_cons] at hlen
    exact_mod_cast (by omega : 4 ≤ w.length)

/-- For $m \ge 2$, the balanced complete bipartite graph $K_{m,m}$ is an $(m, 4)$-cage. -/
theorem isCage_completeBipartiteGraph {m : ℕ} (hm : 2 ≤ m) :
    IsCage m 4 (completeBipartiteGraph (Fin m) (Fin m)) := by
  have hreg_kmm : (completeBipartiteGraph (Fin m) (Fin m)).IsRegularOfDegree m := by
    rintro (u | v)
    · rw [← vertexDeg_eq_degree, vertexDeg_completeBipartiteGraph_inl, Fintype.card_fin]
    · rw [← vertexDeg_eq_degree, vertexDeg_completeBipartiteGraph_inr, Fintype.card_fin]
  refine ⟨hreg_kmm, egirth_completeBipartiteGraph_self hm, fun W _ H _ hreg heg ↦ ?_⟩
  have : Nonempty W := nonempty_of_egirth_eq_coe heg
  have hle := mooreBound_le_card_of_isRegularOfDegree hm (by decide) hreg heg.symm.le
  rw [mooreBound_four hm] at hle
  simpa [Nat.two_mul] using hle

theorem curlingNumber_completeBipartiteGraph_self_eq_mooreBound {m : ℕ} (hm : 2 ≤ m) :
    curlingNumber (completeBipartiteGraph (Fin m) (Fin m)) = mooreBound m 4 := by
  rw [curlingNumber_completeBipartiteGraph_self (by omega), mooreBound_four hm]

/-! ### Robertson's 19-vertex `(4, 5)` graph and non-existence of a `(4, 5)`-Moore graph -/

/-- The 19 chord edges of Robertson's 19-vertex `(4, 5)`-graph on `Fin 19` (supplementing the
outer 19-cycle). -/
@[expose] def robertsonChords : List (ℕ × ℕ) :=
  [(0, 4), (0, 7), (1, 9), (1, 12), (2, 6), (2, 14), (3, 8), (3, 11), (4, 15),
   (5, 13), (5, 17), (6, 10), (7, 16), (8, 13), (9, 17), (10, 15), (11, 18),
   (12, 16), (14, 18)]

/-- Boolean adjacency predicate for Robertson's 19-vertex `(4, 5)`-graph on `Fin 19`. -/
@[expose] def robertsonAdjBool (u v : Fin 19) : Bool :=
  ((u.val + 1) % 19 == v.val) || ((v.val + 1) % 19 == u.val) ||
    robertsonChords.any fun p ↦ (u.val == p.1 && v.val == p.2) || (v.val == p.1 && u.val == p.2)

/-- Robertson's 19-vertex $4$-regular simple graph of girth $5$ on `Fin 19`. -/
@[expose] def robertsonGraph : SimpleGraph (Fin 19) where
  Adj u v := robertsonAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel robertsonGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (robertsonAdjBool u v = true))

theorem robertsonGraph_connected : robertsonGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 19, robertsonGraph.Reachable 0 w := fun w ↦ by
    induction w using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ i ih =>
      have hadj : robertsonGraph.Adj i.castSucc i.succ := by
        revert i
        decide
      exact ih.trans hadj.reachable
  exact (h0 u).symm.trans (h0 v)

theorem isRegularOfDegree_robertsonGraph : robertsonGraph.IsRegularOfDegree 4 := by
  intro v
  fin_cases v <;> decide

private theorem robertsonGraph_no_triangle :
    ∀ a b c : Fin 19,
      robertsonGraph.Adj a b → robertsonGraph.Adj b c → ¬ robertsonGraph.Adj c a := by
  decide

private theorem robertsonGraph_common_neighbor_le_one :
    ∀ a c : Fin 19, a ≠ c →
      (robertsonGraph.neighborFinset a ∩ robertsonGraph.neighborFinset c).card ≤ 1 := by
  decide

theorem egirth_robertsonGraph : robertsonGraph.egirth = 5 := by
  apply le_antisymm
  · have h01 : robertsonGraph.Adj 0 1 := by decide
    have h12 : robertsonGraph.Adj 1 2 := by decide
    have h23 : robertsonGraph.Adj 2 3 := by decide
    have h34 : robertsonGraph.Adj 3 4 := by decide
    have h40 : robertsonGraph.Adj 4 0 := by decide
    let p : robertsonGraph.Walk 1 0 := .cons h12 (.cons h23 (.cons h34 (.cons h40 .nil)))
    have hp_path : p.IsPath := by
      simp [p, SimpleGraph.Walk.cons_isPath_iff]
    have hp_edges : s((0 : Fin 19), 1) ∉ p.edges := by simp [p]
    have hcyc : (SimpleGraph.Walk.cons h01 p).IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff p h01).mpr ⟨hp_path, hp_edges⟩
    simpa [p] using hcyc.egirth_le_length
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro hlen
      match w with
      | @SimpleGraph.Walk.cons _ _ _ b _ h₁
          (@SimpleGraph.Walk.cons _ _ _ c _ h₂
            (@SimpleGraph.Walk.cons _ _ _ _ _ h₃ .nil)) =>
        exact robertsonGraph_no_triangle a b c h₁ h₂ h₃
      | .nil => simp at hlen
      | .cons _ .nil => simp at hlen
      | .cons _ (.cons _ .nil) => simp at hlen
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [SimpleGraph.Walk.length_cons] at hlen
    have hne4 : w.length ≠ 4 := by
      intro hlen
      match w, hw with
      | @SimpleGraph.Walk.cons _ _ _ b _ h₁
          (@SimpleGraph.Walk.cons _ _ _ c _ h₂
            (@SimpleGraph.Walk.cons _ _ _ d _ h₃
              (@SimpleGraph.Walk.cons _ _ _ _ _ h₄ .nil))), hw =>
        have hnd : ([b, c, d, a] : List (Fin 19)).Nodup := by simpa using hw.support_nodup
        have hac : a ≠ c := fun hEq ↦ by subst hEq; simp at hnd
        have hbd : b ≠ d := fun hEq ↦ by subst hEq; simp at hnd
        have hsub : ({b, d} : Finset (Fin 19)) ⊆
            robertsonGraph.neighborFinset a ∩ robertsonGraph.neighborFinset c := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxb | hx'
          · rw [hxb]
            exact Finset.mem_inter.mpr ⟨(robertsonGraph.mem_neighborFinset a b).mpr h₁,
              (robertsonGraph.mem_neighborFinset c b).mpr h₂.symm⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_inter.mpr ⟨(robertsonGraph.mem_neighborFinset a d).mpr h₄.symm,
              (robertsonGraph.mem_neighborFinset c d).mpr h₃⟩
        have hcard := (Finset.card_pair hbd ▸ Finset.card_le_card hsub).trans
          (robertsonGraph_common_neighbor_le_one a c hac)
        omega
      | .nil, _ => simp at hlen
      | .cons _ .nil, _ => simp at hlen
      | .cons _ (.cons _ .nil), _ => simp at hlen
      | .cons _ (.cons _ (.cons _ .nil)), _ => simp at hlen
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), _ =>
        simp [SimpleGraph.Walk.length_cons] at hlen
    exact_mod_cast (by omega : 5 ≤ w.length)

private theorem no_triangle_of_five_le_egirth {V : Type*} {H : SimpleGraph V}
    (heg : (5 : ℕ∞) ≤ H.egirth) {a b c : V}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  let p : H.Walk b a := .cons hbc (.cons hca .nil)
  have hp_path : p.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    simp [hab.ne.symm, hbc.ne, hca.ne]
  have hp_edges : s(a, b) ∉ p.edges := by simp [p, hab.ne, hbc.ne, hca.ne.symm]
  have hcyc : (SimpleGraph.Walk.cons hab p).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p hab).mpr ⟨hp_path, hp_edges⟩
  have hle : H.egirth ≤ 3 := by simpa [p] using hcyc.egirth_le_length
  exact absurd (heg.trans hle) (by decide)

private theorem common_neighbor_eq_of_five_le_egirth {V : Type*} {H : SimpleGraph V}
    (heg : (5 : ℕ∞) ≤ H.egirth) {u v w₁ w₂ : V} (huv : u ≠ v)
    (hu₁ : H.Adj u w₁) (hv₁ : H.Adj w₁ v) (hu₂ : H.Adj u w₂) (hv₂ : H.Adj w₂ v) :
    w₁ = w₂ := by
  by_contra hw
  let p : H.Walk w₁ u := .cons hv₁ (.cons hv₂.symm (.cons hu₂.symm .nil))
  have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
    simp [p, hv₁.ne, hw, hu₁.ne.symm, hv₂.ne.symm, huv.symm, hu₂.ne.symm]
  have hp_edges : s(u, w₁) ∉ p.edges := by
    intro hmem
    simp only [p, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff] at hmem
    rcases hmem with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hu₁.ne h1
    · exact huv h1
    · exact huv h1
    · exact hu₂.ne h1
    · exact hu₂.ne h1
    · exact hw h2
  have hcyc : (SimpleGraph.Walk.cons hu₁ p).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p hu₁).mpr ⟨hp_path, hp_edges⟩
  have hle : H.egirth ≤ 4 := by simpa [p] using hcyc.egirth_le_length
  exact absurd (heg.trans hle) (by decide)

private theorem card_inter_neighborFinset_fin_17 {H : SimpleGraph (Fin 17)} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4) (heg : (5 : ℕ∞) ≤ H.egirth)
    {u v : Fin 17} (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    (H.neighborFinset u ∩ H.neighborFinset v).card = 1 := by
  let S1 : Finset (Fin 17) := H.neighborFinset u
  let B : Fin 17 → Finset (Fin 17) := fun w ↦ (H.neighborFinset w).erase u
  let S2 : Finset (Fin 17) := S1.biUnion B
  have hS1_card : S1.card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hB_disj : (S1 : Set (Fin 17)).PairwiseDisjoint B := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have hu₁ : H.Adj u w₁ := (H.mem_neighborFinset u w₁).mp hw₁
    have hu₂ : H.Adj u w₂ := (H.mem_neighborFinset u w₂).mp hw₂
    have hx₁' := Finset.mem_erase.mp hx₁
    have hx₂' := Finset.mem_erase.mp hx₂
    exact common_neighbor_eq_of_five_le_egirth heg hx₁'.1.symm hu₁
      ((H.mem_neighborFinset w₁ x).mp hx₁'.2) hu₂ ((H.mem_neighborFinset w₂ x).mp hx₂'.2)
  have hS2_card : S2.card = 12 := by
    rw [Finset.card_biUnion hB_disj]
    have hB_card : ∀ w ∈ S1, (B w).card = 3 := fun w hw ↦ by
      have huw : u ∈ H.neighborFinset w :=
        (H.mem_neighborFinset w u).mpr ((H.mem_neighborFinset u w).mp hw).symm
      rw [Finset.card_erase_of_mem huw, SimpleGraph.card_neighborFinset_eq_degree, hreg w]
    rw [Finset.sum_congr rfl hB_card, Finset.sum_const, hS1_card]
    rfl
  have hdisj12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx₂
    exact no_triangle_of_five_le_egirth heg ((H.mem_neighborFinset u w).mp hw)
      ((H.mem_neighborFinset w x).mp (Finset.mem_erase.mp hxw).2)
      ((H.mem_neighborFinset u x).mp hx₁).symm
  have hu_not_12 : u ∉ S1 ∪ S2 := by
    intro hu_mem
    rcases Finset.mem_union.mp hu_mem with hu1 | hu2
    · exact H.loopless.irrefl u ((H.mem_neighborFinset u u).mp hu1)
    · obtain ⟨w, _, huw⟩ := Finset.mem_biUnion.mp hu2
      exact (Finset.mem_erase.mp huw).1 rfl
  have huniv : insert u (S1 ∪ S2) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem hu_not_12, Finset.card_union_of_disjoint hdisj12,
      hS1_card, hS2_card, Fintype.card_fin]
  have hv_mem : v ∈ insert u (S1 ∪ S2) := huniv ▸ Finset.mem_univ v
  rcases Finset.mem_insert.mp hv_mem with rfl | hv12
  · exact absurd rfl huv
  · rcases Finset.mem_union.mp hv12 with hv1 | hv2
    · exact absurd ((H.mem_neighborFinset u v).mp hv1) hnadj
    · obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv2
      have hvw_adj : H.Adj w v := (H.mem_neighborFinset w v).mp (Finset.mem_erase.mp hvw).2
      have heq_singleton : H.neighborFinset u ∩ H.neighborFinset v = {w} := by
        ext z
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun ⟨huz, hvz⟩ ↦ common_neighbor_eq_of_five_le_egirth heg huv huz hvz.symm
          ((H.mem_neighborFinset u w).mp hw) hvw_adj, ?_⟩
        intro hzw
        rw [hzw]
        exact ⟨(H.mem_neighborFinset u w).mp hw, hvw_adj.symm⟩
      rw [heq_singleton, Finset.card_singleton]

private theorem no_trace_triple_17 :
    ∀ a b c : Fin 18, a.1 + b.1 + c.1 = 17 →
      (8 * (a.1 : ℤ) - b.1 - c.1) ^ 2 ≠ 13 * ((b.1 : ℤ) - c.1) ^ 2 := by
  decide

/-- **Hoffman–Singleton impossibility at `(4, 5)`**: no `4`-regular simple graph of girth `5` exists
on `17 = mooreBound 4 5` vertices. -/
theorem not_exists_four_regular_egirth_five_fin_17 :
    ¬ ∃ (G : SimpleGraph (Fin 17)) (_ : G.LocallyFinite),
      G.IsRegularOfDegree 4 ∧ G.egirth = 5 := by
  rintro ⟨H, instLF, hreg_orig, heg⟩
  have hv_deg : ∀ v : Fin 17, vertexDeg H v = 4 := fun v ↦ by
    rw [@vertexDeg_eq_degree _ H v (instLF v), hreg_orig v]
  clear hreg_orig instLF
  classical
  have hreg : H.IsRegularOfDegree 4 := fun v ↦ by rw [← vertexDeg_eq_degree, hv_deg v]
  have heg5 : (5 : ℕ∞) ≤ H.egirth := heg.symm.le
  let A : Matrix (Fin 17) (Fin 17) ℝ := H.adjMatrix ℝ
  let J : Matrix (Fin 17) (Fin 17) ℝ := Matrix.of fun _ _ ↦ 1
  have hA2_entry : ∀ u v : Fin 17,
      (A ^ 2) u v = ((H.neighborFinset u ∩ H.neighborFinset v).card : ℝ) := by
    intro u v
    rw [sq, Matrix.mul_apply]
    have hterm : ∀ w : Fin 17, A u w * A w v =
        if w ∈ H.neighborFinset u ∩ H.neighborFinset v then (1 : ℝ) else 0 := fun w ↦ by
      simp only [A, SimpleGraph.adjMatrix_apply, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        H.adj_comm w v]
      by_cases hu : H.Adj u w <;> by_cases hv : H.Adj v w <;> simp [hu, hv]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 2
    ext w
    simp
  have hAJ_eq : A ^ 2 + A - 3 • (1 : Matrix (Fin 17) (Fin 17) ℝ) = J := by
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J,
      Matrix.of_apply]
    rw [hA2_entry u v]
    by_cases huv : u = v
    · subst huv
      have hcard_u : (H.neighborFinset u ∩ H.neighborFinset u).card = 4 := by
        rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
      rw [hcard_u]
      simp [A]
      norm_num
    · by_cases hadj : H.Adj u v
      · have hempty : H.neighborFinset u ∩ H.neighborFinset v = ∅ := by
          ext w
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
            iff_false, not_and]
          intro huw hvw
          exact no_triangle_of_five_le_egirth heg5 huw hvw.symm hadj.symm
        simp [A, huv, hadj, hempty]
      · rw [card_inter_neighborFinset_fin_17 hreg heg5 huv hadj]
        simp [A, huv, hadj]
  have hmulJ : A * J = 4 • J := by
    ext u v
    simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one, Matrix.smul_apply, A,
      SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun w : Fin 17 ↦ H.Adj u w) = H.neighborFinset u := by
      ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    norm_num
  have hpoly_zero :
      (A - 4 • (1 : Matrix (Fin 17) (Fin 17) ℝ)) *
        (A ^ 2 + A - 3 • (1 : Matrix (Fin 17) (Fin 17) ℝ)) = 0 := by
    rw [hAJ_eq, Matrix.sub_mul, hmulJ, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hHerm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact H.isSymm_adjMatrix
  let ev : Fin 17 → ℝ := hHerm.eigenvalues
  let r₁ : ℝ := (-1 + Real.sqrt 13) / 2
  let r₂ : ℝ := (-1 - Real.sqrt 13) / 2
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hpos13 : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have h4_ne_r1 : (4 : ℝ) ≠ r₁ := by
    intro h
    have h9 : Real.sqrt 13 = 9 := by dsimp [r₁] at h; linarith
    nlinarith [hsq13, h9]
  have h4_ne_r2 : (4 : ℝ) ≠ r₂ := by dsimp [r₂]; linarith
  have hr1_ne_r2 : r₁ ≠ r₂ := by dsimp [r₁, r₂]; linarith
  have hev_root : ∀ i : Fin 17, ev i = 4 ∨ ev i = r₁ ∨ ev i = r₂ := by
    intro i
    let x : Fin 17 → ℝ := ⇑(hHerm.eigenvectorBasis i)
    have hx_ne : x ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
    have hAx : A *ᵥ x = ev i • x := hHerm.mulVec_eigenvectorBasis i
    have hA2x : A ^ 2 *ᵥ x = (ev i ^ 2) • x := by
      rw [sq, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, hAx, smul_smul, sq]
    have hquad_x :
        (A ^ 2 + A - 3 • (1 : Matrix (Fin 17) (Fin 17) ℝ)) *ᵥ x =
          (ev i ^ 2 + ev i - 3) • x := by
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, hA2x, hAx, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext j; simp [sub_mul, add_mul]
    have hcub_x :
        ((A - 4 • (1 : Matrix (Fin 17) (Fin 17) ℝ)) *
          (A ^ 2 + A - 3 • (1 : Matrix (Fin 17) (Fin 17) ℝ))) *ᵥ x =
            ((ev i - 4) * (ev i ^ 2 + ev i - 3)) • x := by
      rw [← Matrix.mulVec_mulVec, hquad_x, Matrix.mulVec_smul, Matrix.sub_mulVec, hAx,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      ext j; simp; ring
    rw [hpoly_zero, Matrix.zero_mulVec] at hcub_x
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx_ne
    have hscalar : (ev i - 4) * (ev i ^ 2 + ev i - 3) = 0 := by
      have hcj := congrFun hcub_x.symm j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
      exact (mul_eq_zero.mp hcj).resolve_right hj
    have hfac : ev i ^ 2 + ev i - 3 = (ev i - r₁) * (ev i - r₂) := by
      dsimp [r₁, r₂]; nlinarith [hsq13]
    rw [hfac, ← mul_assoc, mul_eq_zero, mul_eq_zero] at hscalar
    rcases hscalar with (h4 | hr1) | hr2
    · exact Or.inl (sub_eq_zero.mp h4)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hr1))
    · exact Or.inr (Or.inr (sub_eq_zero.mp hr2))
  let F₀ : Finset (Fin 17) := Finset.univ.filter fun i ↦ ev i = 4
  let F₁ : Finset (Fin 17) := Finset.univ.filter fun i ↦ ev i = r₁
  let F₂ : Finset (Fin 17) := Finset.univ.filter fun i ↦ ev i = r₂
  have hd01 : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun i h0 h1 ↦
    h4_ne_r1 ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2)
  have hd02 : Disjoint F₀ F₂ := Finset.disjoint_left.mpr fun i h0 h2 ↦
    h4_ne_r2 ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hd12 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
    hr1_ne_r2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hd0_12 : Disjoint F₀ (F₁ ∪ F₂) := Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩
  have huniv_F : F₀ ∪ (F₁ ∪ F₂) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, F₀, F₁, F₂]
    exact hev_root i
  have hcard_sum : F₀.card + F₁.card + F₂.card = 17 := by
    have hc := congrArg Finset.card huniv_F
    rw [Finset.card_union_of_disjoint hd0_12, Finset.card_union_of_disjoint hd12,
      Finset.card_univ, Fintype.card_fin] at hc
    omega
  have htrace_zero : ∑ i : Fin 17, ev i = 0 := by
    have ht := hHerm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at ht
    rw [← ht, Matrix.trace]
    simp [A]
  have hsum_split : ∑ i : Fin 17, ev i =
      (F₀.card : ℝ) * 4 + (F₁.card : ℝ) * r₁ + (F₂.card : ℝ) * r₂ := by
    have h1 : (∑ i : Fin 17, ev i) = ∑ i ∈ F₀ ∪ (F₁ ∪ F₂), ev i := by
      conv_lhs => rw [← huniv_F]
    rw [h1, Finset.sum_union hd0_12, Finset.sum_union hd12]
    have hs0 : ∑ i ∈ F₀, ev i = (F₀.card : ℝ) * 4 := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    have hs1 : ∑ i ∈ F₁, ev i = (F₁.card : ℝ) * r₁ := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    have hs2 : ∑ i ∈ F₂, ev i = (F₂.card : ℝ) * r₂ := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul]
    rw [hs0, hs1, hs2, add_assoc]
  rw [htrace_zero] at hsum_split
  have hsq_real :
      (8 * (F₀.card : ℝ) - F₁.card - F₂.card) ^ 2 =
        13 * ((F₁.card : ℝ) - F₂.card) ^ 2 := by
    have hlin : 8 * (F₀.card : ℝ) - F₁.card - F₂.card =
        -((F₁.card : ℝ) - F₂.card) * Real.sqrt 13 := by
      dsimp [r₁, r₂] at hsum_split
      linarith
    calc
      (8 * (F₀.card : ℝ) - F₁.card - F₂.card) ^ 2
        = (-((F₁.card : ℝ) - F₂.card) * Real.sqrt 13) ^ 2 := by rw [hlin]
      _ = ((F₁.card : ℝ) - F₂.card) ^ 2 * Real.sqrt 13 ^ 2 := by ring
      _ = 13 * ((F₁.card : ℝ) - F₂.card) ^ 2 := by rw [hsq13]; ring
  have hsq_int :
      (8 * (F₀.card : ℤ) - F₁.card - F₂.card) ^ 2 =
        13 * ((F₁.card : ℤ) - F₂.card) ^ 2 := by
    exact_mod_cast hsq_real
  exact no_trace_triple_17 ⟨F₀.card, by omega⟩ ⟨F₁.card, by omega⟩ ⟨F₂.card, by omega⟩
    hcard_sum hsq_int

/-! ### Existence of a connected `(4, 5)`-cage strictly exceeding the Moore bound -/

private def HasFourRegularGirthFive (k : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin k)) (_ : G.LocallyFinite), G.IsRegularOfDegree 4 ∧ G.egirth = 5

private theorem exists_hasFourRegularGirthFive : ∃ k : ℕ, HasFourRegularGirthFive k :=
  ⟨19, robertsonGraph, inferInstance, isRegularOfDegree_robertsonGraph, egirth_robertsonGraph⟩

/-- The minimum vertex count $f(4, 5)$ of a $4$-regular simple graph of girth $5$. -/
noncomputable def cageOrder45 : ℕ := by
  classical exact Nat.find exists_hasFourRegularGirthFive

/-- A finite simple `(4, 5)`-cage on `Fin cageOrder45`. -/
noncomputable def cageGraph45 : SimpleGraph (Fin cageOrder45) := by
  classical exact Classical.choose (Nat.find_spec exists_hasFourRegularGirthFive)

noncomputable instance : DecidableRel cageGraph45.Adj := Classical.decRel cageGraph45.Adj

private theorem cageGraph45_spec :
    cageGraph45.IsRegularOfDegree 4 ∧ cageGraph45.egirth = 5 := by
  classical
  obtain ⟨instLF, hreg, heg⟩ :=
    Classical.choose_spec (Nat.find_spec exists_hasFourRegularGirthFive)
  refine ⟨fun v ↦ ?_, heg⟩
  rw [← vertexDeg_eq_degree]
  exact (@vertexDeg_eq_degree _ _ v (instLF v)).trans (hreg v)

private def transportGraphEquiv {V W : Type*} (e : V ≃ W) (H : SimpleGraph V) : SimpleGraph W where
  Adj x y := H.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h ↦ H.adj_symm h⟩
  loopless := ⟨fun x h ↦ H.loopless.irrefl (e.symm x) h⟩

private def transportGraphIso {V W : Type*} (e : V ≃ W) (H : SimpleGraph V) :
    H ≃g transportGraphEquiv e H where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b
    simp

/-- `cageGraph45` is a genuine `(4, 5)`-cage (`IsCage 4 5 cageGraph45`). -/
theorem isCage_cageGraph45 : IsCage 4 5 cageGraph45 := by
  classical
  refine ⟨cageGraph45_spec.1, cageGraph45_spec.2, fun W _ H _ hreg heg ↦ ?_⟩
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H' : SimpleGraph (Fin (Fintype.card W)) := transportGraphEquiv e H
  let iso : H ≃g H' := transportGraphIso e H
  have hreg' : H'.IsRegularOfDegree 4 := by
    intro x
    have hx : iso (iso.symm x) = x := iso.apply_symm_apply x
    rw [← vertexDeg_eq_degree, ← hx, ← vertexDeg_congr iso (iso.symm x), vertexDeg_eq_degree,
      hreg (iso.symm x)]
  have heg' : H'.egirth = 5 := iso.egirth_eq.symm.trans heg
  have hmin : cageOrder45 ≤ Fintype.card W :=
    Nat.find_min' exists_hasFourRegularGirthFive ⟨H', inferInstance, hreg', heg'⟩
  simpa using hmin

theorem cageOrder45_le_19 : cageOrder45 ≤ 19 := by
  classical
  exact Nat.find_min' exists_hasFourRegularGirthFive
    ⟨robertsonGraph, inferInstance, isRegularOfDegree_robertsonGraph, egirth_robertsonGraph⟩

theorem eighteen_le_cageOrder45 : 18 ≤ cageOrder45 := by
  have h17_le : 17 ≤ cageOrder45 := by
    simpa [mooreBound_four_five] using mooreBound_le_card_of_isCage isCage_cageGraph45
  have hne17 : cageOrder45 ≠ 17 := by
    intro hEq
    classical
    have hex : HasFourRegularGirthFive cageOrder45 :=
      Nat.find_spec exists_hasFourRegularGirthFive
    rw [hEq] at hex
    exact not_exists_four_regular_egirth_five_fin_17 hex
  omega

private theorem card_ge_17_of_closed_component {U : Set (Fin cageOrder45)}
    [DecidablePred (· ∈ U)] (hne : U.Nonempty)
    (hclosed : ∀ ⦃x y : Fin cageOrder45⦄, cageGraph45.Adj x y → x ∈ U → y ∈ U) :
    17 ≤ Fintype.card U := by
  classical
  let G_U : SimpleGraph U := cageGraph45.induce U
  have : Nonempty U := hne.to_subtype
  have hdeg_U : ∀ x : U, 4 ≤ G_U.degree x := by
    intro x
    have hset : cageGraph45.neighborFinset x.1 = (G_U.neighborFinset x).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hadj ↦ ⟨⟨y, hclosed hadj x.2⟩, hadj, rfl⟩,
        fun ⟨z, hadj, hz⟩ ↦ hz ▸ hadj⟩
    have hcard := congrArg Finset.card hset
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree, cageGraph45_spec.1 x.1] at hcard
    exact hcard.le
  have heg_U : (2 * 2 + 1 : ℕ∞) ≤ G_U.egirth := by
    have h5 : (2 * 2 + 1 : ℕ∞) = 5 := by decide
    rw [h5, ← cageGraph45_spec.2]
    exact SimpleGraph.IsContained.egirth_le ⟨SimpleGraph.Copy.induce cageGraph45 U⟩
  have hm17 : SimpleGraph.mooreBoundOdd 4 2 = 17 := by decide
  rw [← hm17]
  exact SimpleGraph.mooreBoundOdd_le_card (G := G_U) (d := 4) (t := 2) hdeg_U heg_U

/-- Every `(4, 5)`-cage `cageGraph45` is connected. -/
theorem cageGraph45_connected : cageGraph45.Connected := by
  classical
  have : Nonempty (Fin cageOrder45) :=
    Fin.pos_iff_nonempty.mp (lt_of_lt_of_le (by decide : 0 < 18) eighteen_le_cageOrder45)
  refine ⟨fun u v ↦ ?_⟩
  by_contra huv
  let U : Set (Fin cageOrder45) := { x | cageGraph45.Reachable u x }
  have hU_closed : ∀ ⦃x y : Fin cageOrder45⦄, cageGraph45.Adj x y → x ∈ U → y ∈ U :=
    fun _ _ hadj hx ↦ hx.trans hadj.reachable
  have hUc_closed : ∀ ⦃x y : Fin cageOrder45⦄, cageGraph45.Adj x y → x ∈ Uᶜ → y ∈ Uᶜ :=
    fun _ _ hadj hx hy ↦ hx (hy.trans hadj.symm.reachable)
  have h1 : 17 ≤ Fintype.card U :=
    card_ge_17_of_closed_component ⟨u, SimpleGraph.Reachable.refl u⟩ hU_closed
  have h2 : 17 ≤ Fintype.card (Uᶜ : Set (Fin cageOrder45)) :=
    card_ge_17_of_closed_component ⟨v, huv⟩ hUc_closed
  have hsum : Fintype.card U + Fintype.card (Uᶜ : Set (Fin cageOrder45)) = cageOrder45 := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hc : (Finset.univ.filter fun x : Fin cageOrder45 ↦ x ∈ Uᶜ) =
        Finset.univ.filter fun x : Fin cageOrder45 ↦ x ∉ U := rfl
    rw [hc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hle19 := cageOrder45_le_19
  omega

/-- **Counterexample to exact Moore equality for general `(m, n)`-cages**: the simple connected
`(4, 5)`-cage `cageGraph45` strictly exceeds the Moore bound
(`mooreBound 4 5 = 17 < curlingNumber cageGraph45`). -/
theorem mooreBound_lt_curlingNumber_cageGraph45 :
    mooreBound 4 5 < curlingNumber cageGraph45 := by
  rw [curlingNumber_eq_card_of_isCage isCage_cageGraph45, Fintype.card_fin, mooreBound_four_five]
  exact lt_of_lt_of_le (by decide : 17 < 18) eighteen_le_cageOrder45

theorem curlingNumber_cageGraph45_ne_mooreBound :
    curlingNumber cageGraph45 ≠ mooreBound 4 5 :=
  mooreBound_lt_curlingNumber_cageGraph45.ne'

end Papers.arxiv_1506_00813
