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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1506_00813.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Rasta Graphs and Maximal Summand Sets

This module formalizes Rasta graphs, general $l$-term summand tuples, maximal $l$-term summand
tuples, and their compound curling numbers as studied in Section 2.1 of Johan Kok, Naduvath Sudev,
and Chithra Sudev, *On the Curling Number of Certain Graphs* (`arXiv:1506.00813v2`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_1506_00813.IsSummandTuple`: $l$-term summand tuples
  $t_0 > t_1 > \dots > t_{l-1} > 1$ of $n$ with $l \ge 2$, together with the sharp existence
  threshold $\frac{l(l+3)}{2} \le n$ and finiteness of all summand tuples of $n$.
* `Papers.arxiv_1506_00813.rastaDigraph` and `Papers.arxiv_1506_00813.rastaGraph`: the layered
  directed Rasta graph $G^{(l)}$ and its underlying simple graph, with exact vertex count, edge
  count, connectedness, and column degree formulas.
* `Papers.arxiv_1506_00813.rastaGraphTwoIso` and
  `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_two`: explicit graph isomorphism
  $G^{(2)} \simeq K_{a,b}$ and compound curling number $ab$.
* `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_of_two`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_of_three`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_of_four`,
  `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_of_no_collision`, and
  `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_of_collision`: exact closed forms for
  $\mathrm{cn}^c(G^{(l)})$ across all lengths $l \ge 2$.
* `Papers.arxiv_1506_00813.IsMaximalSummandTuple`: maximal $l$-term summand tuples maximizing
  $\prod_i t_i$, their existence, gap bound $t_i - t_{i+1} \le 2$, and exact characterizations for
  $l = 2$ and $l = 3$.
* `Papers.arxiv_1506_00813.exists_max_rasta_compoundCurlingNumber_ge_four` and
  `Papers.arxiv_1506_00813.compoundCurlingNumber_rastaGraph_three_lt_of_isMaximalSummandTuple`:
  extremal comparisons of $\mathrm{cn}^c(G^{(l)})$ across summand lengths, plus complete
  verification of the $n = 30$ benchmark table.

## Source correspondence

* Section 2.1 (`main.tex` lines 252–273, Rasta graph construction and Definition 2.13):
  `IsSummandTuple`, `rastaDigraph`, `rastaGraph`, `rastaGraph_connected`,
  `card_edgeFinset_rastaGraph`, `vertexDeg_rastaGraph`.
* Section 2.1 (`main.tex` lines 276–281, Lemma 2.14 / `Lem-2.14`): `rastaGraphTwoIso`,
  `compoundCurlingNumber_rastaGraph_two`.
* Section 2.1 (`main.tex` lines 286–297, Theorem 2.15):
  `compoundCurlingNumber_rastaGraph_of_two`, `compoundCurlingNumber_rastaGraph_of_three`,
  `compoundCurlingNumber_rastaGraph_of_four`, `compoundCurlingNumber_rastaGraph_of_no_collision`,
  `compoundCurlingNumber_rastaGraph_of_collision`, and counterexamples for $l = 4, 5$.
* Section 2.1 (`main.tex` lines 301–338, Definition 2.16, Lemma 2.17 / `Lem-2.17`, Corollary 2.18,
  Illustration 2.19, Corollary 2.20): `IsMaximalSummandTuple`, `isMaximalSummandTuple_two_iff`,
  `isMaximalSummandTuple_three_iff`, `exists_max_rasta_compoundCurlingNumber_ge_four`,
  `compoundCurlingNumber_rastaGraph_three_lt_of_isMaximalSummandTuple`, and $n = 30$ benchmarks.

## Formalization Notes

* In Theorem 2.15 (`main.tex` lines 286–297), the formula
  $\mathrm{cn}^c(G^{(l)}) = \prod_{i \ne 3} t_i$ for $l \ne 3$ drops $t_3$ even when $l \ge 4$
  (contradicting Illustration 2.19 for $n = 30$, where $t = (9, 8, 7, 6)$ gives $3024$ rather than
  $9 \cdot 8 \cdot 6 = 432$) and overlooks degree collisions between column $1$ (degree $t_2$) and
  interior column $k + 1 \ge 4$ (degree $t_k + t_{k+2}$) for $l \ge 5$, e.g. $t = (7, 6, 4, 3, 2)$
  with $\mathrm{cn}^c = 480$.
* In Lemma 2.17 (`Lem-2.17`, `main.tex` lines 307–312) and lines 314–316 / Illustration 2.19:
  $\{\lfloor n/2 \rfloor + 1, \lfloor n/2 \rfloor\}$ sums to $n + 1 \ne n$ for even $n$ (the unique
  maximizer for all $n \ge 5$ is $(\lfloor n/2 \rfloor + 1, \lfloor (n - 1)/2 \rfloor)$), and
  greedily splitting $t_1$ in $\{16, 14\}$ at $n = 30$ yields $\{14, 9, 7\}$ (product $882$,
  $\mathrm{cn}^c = 189$) rather than the true product-maximizing $3$-term tuple $\{11, 10, 9\}$
  (product $990$, $\mathrm{cn}^c = 200$).
* In Corollary 2.18 (`main.tex` lines 318–324), $4$-term summand tuples require $n \ge 14$, and
  maximizing $l$ need not maximize $\mathrm{cn}^c(G^{(l)})$: at $n = 27$, the unique $6$-term tuple
  $(7, 6, 5, 4, 3, 2)$ has $\mathrm{cn}^c = 2400$ (via $6 = 4 + 2$), whereas $(8, 7, 5, 4, 3)$
  achieves $3360$. For $n \ge 14$, the global maximum is attained at some $l^* \ge 4$ strictly
  exceeding all $l \in \{2, 3\}$ values.
* In Corollary 2.20 (`main.tex` lines 332–337), the statement omits "maximal" (used in its proof):
  at $n = 15$, $(13, 2)$ gives $\mathrm{cn}^c = 26 < 50$ from $(6, 5, 4)$. Restricted to maximal
  $l$-term summand tuples for $n \ge 9$, $l = 3$ is the strict global minimum over all $l \ne 3$.
-/

public section

namespace Papers.arxiv_1506_00813

/-! ### General `l`-term summand tuples -/

/-- An `l`-term summand tuple of `n` is a strictly decreasing tuple `t : Fin l → ℕ` of length
`l ≥ 2` with entries strictly greater than `1` summing to `n`. -/
def IsSummandTuple (n l : ℕ) (t : Fin l → ℕ) : Prop :=
  2 ≤ l ∧ StrictAnti t ∧ (∀ i, 1 < t i) ∧ ∑ i, t i = n

theorem isSummandTuple_def (n l : ℕ) (t : Fin l → ℕ) :
    IsSummandTuple n l t ↔ 2 ≤ l ∧ StrictAnti t ∧ (∀ i, 1 < t i) ∧ ∑ i, t i = n := by
  rfl

/-- Every entry `t i` of a strictly decreasing tuple with `∀ j, 1 < t j` satisfies
`l + 1 - i.val ≤ t i`. -/
theorem IsSummandTuple.entry_ge {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t)
    (i : Fin l) : l + 1 - i.val ≤ t i := by
  obtain ⟨_, hanti, hgt1, _⟩ := ht
  suffices ∀ d : ℕ, ∀ j : Fin l, l - 1 - j.val = d → l + 1 - j.val ≤ t j from
    this (l - 1 - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have hj_lt : j.val < l := j.isLt
    have h1 : 1 < t j := hgt1 j
    omega
  | succ d ih =>
    intro j hj
    have hj_lt : j.val + 1 < l := by omega
    let j' : Fin l := ⟨j.val + 1, hj_lt⟩
    have hj'_step : t j' < t j := hanti (Nat.lt_succ_self j.val)
    have hj'_bound : l + 1 - (j.val + 1) ≤ t j' := ih j' (by dsimp [j']; omega)
    omega

private theorem two_mul_sum_descending_cols :
    ∀ l : ℕ, 2 * (∑ i : Fin l, (l + 1 - i.val)) = l * (l + 3)
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_succ]
    have htail :
        ∑ i : Fin m, (m + 1 + 1 - (i.succ).val) = ∑ i : Fin m, (m + 1 - i.val) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.val_succ]
    rw [htail, Fin.val_zero, Nat.sub_zero, Nat.mul_add, two_mul_sum_descending_cols m]
    ring

private theorem sum_descending_cols (l : ℕ) :
    ∑ i : Fin l, (l + 1 - i.val) = l * (l + 3) / 2 := by
  have h := two_mul_sum_descending_cols l
  omega

/-- Minimum sum bound: every `l`-term summand tuple of `n` satisfies `l * (l + 3) / 2 ≤ n`. -/
theorem IsSummandTuple.lower_bound {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t) :
    l * (l + 3) / 2 ≤ n := by
  rw [← ht.2.2.2, ← sum_descending_cols l]
  exact Finset.sum_le_sum fun i _ ↦ ht.entry_ge i

theorem IsSummandTuple.length_le {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t) :
    l ≤ n := by
  have hlb := ht.lower_bound
  have hl2 := ht.1
  have hle : 2 * l ≤ l * (l + 3) := by nlinarith
  omega

theorem IsSummandTuple.entry_le {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t)
    (i : Fin l) : t i ≤ n := by
  rw [← ht.2.2.2]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Canonical `l`-term summand tuple witnessing nonemptiness whenever `2 ≤ l` and
`l * (l + 3) / 2 ≤ n`, setting `t i = l + 1 - i` for `i > 0` and absorbing the excess in `t 0`. -/
def canonicalSummandTuple (n l : ℕ) : Fin l → ℕ :=
  fun i ↦ if i.val = 0 then n - (l - 1) * (l + 2) / 2 else l + 1 - i.val

theorem isSummandTuple_canonicalSummandTuple {n l : ℕ} (hl : 2 ≤ l)
    (hn : l * (l + 3) / 2 ≤ n) :
    IsSummandTuple n l (canonicalSummandTuple n l) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hn' : (m + 2) * (m + 5) / 2 ≤ n := hn
  have hsum_tail_eq :
      ∑ i : Fin (m + 1), (m + 2 - i.val) = (m + 1) * (m + 4) / 2 := by
    simpa [Nat.add_assoc] using sum_descending_cols (m + 1)
  have hsplit_ident : (m + 1) * (m + 4) / 2 + (m + 3) = (m + 2) * (m + 5) / 2 := by
    have heven1 : ∃ q, (m + 1) * (m + 4) = 2 * q := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * (k + 2), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 5), by ring⟩
    obtain ⟨q, hq⟩ := heven1
    have h2 : (m + 2) * (m + 5) = 2 * (q + (m + 3)) := by linarith
    omega
  have hcanon : ∀ i : Fin (m + 2),
      canonicalSummandTuple n (m + 2) i =
        if i.val = 0 then n - (m + 1) * (m + 4) / 2 else m + 3 - i.val := fun _ ↦ rfl
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hij
    change i.val < j.val at hij
    rw [hcanon i, hcanon j]
    have hj_lt : j.val < m + 2 := j.isLt
    split_ifs <;> omega
  · intro i
    rw [hcanon i]
    have hi_lt : i.val < m + 2 := i.isLt
    split_ifs <;> omega
  · rw [Fin.sum_univ_succ, hcanon 0]
    simp only [Fin.val_zero, ↓reduceIte]
    have htail_simp :
        (∑ x : Fin (m + 1), canonicalSummandTuple n (m + 2) x.succ) =
          ∑ x : Fin (m + 1), (m + 2 - x.val) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hcanon x.succ]
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      omega
    rw [htail_simp, hsum_tail_eq]
    omega

/-- An `l`-term summand tuple of `n` exists if and only if `2 ≤ l` and `l * (l + 3) / 2 ≤ n`. -/
theorem exists_isSummandTuple_iff {n l : ℕ} :
    (∃ t : Fin l → ℕ, IsSummandTuple n l t) ↔ 2 ≤ l ∧ l * (l + 3) / 2 ≤ n :=
  ⟨fun ⟨_, ht⟩ ↦ ⟨ht.1, ht.lower_bound⟩,
    fun ⟨hl, hn⟩ ↦ ⟨canonicalSummandTuple n l, isSummandTuple_canonicalSummandTuple hl hn⟩⟩

/-- For fixed `n` and `l`, the set of `l`-term summand tuples of `n` is finite. -/
theorem finite_isSummandTuple_fixed (n l : ℕ) :
    { t : Fin l → ℕ | IsSummandTuple n l t }.Finite := by
  let f : { t : Fin l → ℕ | IsSummandTuple n l t } → (Fin l → Fin (n + 1)) :=
    fun ⟨t, ht⟩ i ↦ ⟨t i, Nat.lt_succ_of_le (ht.entry_le i)⟩
  have hinj : Function.Injective f := by
    rintro ⟨t₁, _⟩ ⟨t₂, _⟩ hEq
    simp only [Subtype.mk.injEq]
    funext i
    exact congrArg Fin.val (congrFun hEq i)
  have : Finite { t : Fin l → ℕ | IsSummandTuple n l t } := Finite.of_injective f hinj
  exact Set.toFinite _

/-- For fixed `n`, the set of all pairs `⟨l, t⟩` where `t` is an `l`-term summand tuple of `n`
is finite. -/
theorem finite_isSummandTuple (n : ℕ) :
    { p : Σ l : ℕ, (Fin l → ℕ) | IsSummandTuple n p.1 p.2 }.Finite := by
  let f : { p : Σ l : ℕ, (Fin l → ℕ) | IsSummandTuple n p.1 p.2 } →
      Σ l : Fin (n + 1), (Fin l.val → Fin (n + 1)) :=
    fun ⟨⟨l, t⟩, ht⟩ ↦
      ⟨⟨l, Nat.lt_succ_of_le ht.length_le⟩, fun i ↦ ⟨t i, Nat.lt_succ_of_le (ht.entry_le i)⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨l₁, t₁⟩, _⟩ ⟨⟨l₂, t₂⟩, _⟩ hEq
    simp only [f, Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
    rcases hEq with ⟨rfl, htEq⟩
    rw [heq_eq_eq] at htEq
    simp only [Subtype.mk.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq]
    funext i
    exact congrArg Fin.val (congrFun htEq i)
  have : Finite { p : Σ l : ℕ, (Fin l → ℕ) | IsSummandTuple n p.1 p.2 } :=
    Finite.of_injective f hinj
  exact Set.toFinite _

/-! ### Rasta digraphs and underlying Rasta graphs -/

/-- The directed Rasta graph $G^{(l)}$ on vertex set `Σ i : Fin l, Fin (t i)`, with a directed arc
from every vertex in column `i` to every vertex in column `i + 1`. -/
def rastaDigraph {l : ℕ} (t : Fin l → ℕ) : Digraph (Σ i : Fin l, Fin (t i)) where
  Adj u v := u.1.val + 1 = v.1.val

@[simp, grind =]
theorem rastaDigraph_adj {l : ℕ} (t : Fin l → ℕ) (u v : Σ i : Fin l, Fin (t i)) :
    (rastaDigraph t).Adj u v ↔ u.1.val + 1 = v.1.val := by
  rfl

/-- The undirected Rasta graph $G^{(l)}$, defined as the underlying simple graph
`(rastaDigraph t).toSimpleGraphInclusive` of `rastaDigraph t`. -/
def rastaGraph {l : ℕ} (t : Fin l → ℕ) : SimpleGraph (Σ i : Fin l, Fin (t i)) :=
  (rastaDigraph t).toSimpleGraphInclusive

theorem rastaGraph_def {l : ℕ} (t : Fin l → ℕ) :
    rastaGraph t = (rastaDigraph t).toSimpleGraphInclusive := by
  rfl

@[simp, grind =]
theorem rastaGraph_adj {l : ℕ} (t : Fin l → ℕ) (u v : Σ i : Fin l, Fin (t i)) :
    (rastaGraph t).Adj u v ↔ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  change u ≠ v ∧ ((rastaDigraph t).Adj u v ∨ (rastaDigraph t).Adj v u) ↔ _
  rw [rastaDigraph_adj, rastaDigraph_adj]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    intro hEq
    rw [hEq] at h
    omega

instance instDecidableRelRastaGraphAdj {l : ℕ} (t : Fin l → ℕ) :
    DecidableRel (rastaGraph t).Adj :=
  fun u v ↦ decidable_of_iff (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)
    (rastaGraph_adj t u v).symm

private theorem card_rastaVertex {l : ℕ} (t : Fin l → ℕ) :
    Fintype.card (Σ i : Fin l, Fin (t i)) = ∑ i, t i := by
  simp

/-- Whenever `2 ≤ l` and every column has at least one vertex, `rastaGraph t` is connected. -/
theorem rastaGraph_connected {l : ℕ} {t : Fin l → ℕ} (hl : 2 ≤ l) (ht : ∀ i, 0 < t i) :
    (rastaGraph t).Connected := by
  let base : Σ i : Fin l, Fin (t i) := ⟨⟨0, by omega⟩, ⟨0, ht ⟨0, by omega⟩⟩⟩
  have hreach : ∀ k : ℕ, ∀ u : Σ i : Fin l, Fin (t i), u.1.val = k →
      (rastaGraph t).Reachable base u := by
    intro k
    induction k with
    | zero =>
      intro u hu
      let mid : Σ i : Fin l, Fin (t i) := ⟨⟨1, by omega⟩, ⟨0, ht ⟨1, by omega⟩⟩⟩
      have h1 : (rastaGraph t).Adj base mid := by simp [base, mid]
      have h2 : (rastaGraph t).Adj mid u := by simp [mid, hu]
      exact h1.reachable.trans h2.reachable
    | succ k ih =>
      intro u hu
      have hk_lt : k < l := by have := u.1.isLt; omega
      let prev : Σ i : Fin l, Fin (t i) := ⟨⟨k, hk_lt⟩, ⟨0, ht ⟨k, hk_lt⟩⟩⟩
      have hprev : (rastaGraph t).Reachable base prev := ih prev rfl
      have hadj : (rastaGraph t).Adj prev u := by simp [prev, hu]
      exact hprev.trans hadj.reachable
  have : Nonempty (Σ i : Fin l, Fin (t i)) := ⟨base⟩
  exact SimpleGraph.Connected.mk fun u v ↦
    (hreach u.1.val u rfl).symm.trans (hreach v.1.val v rfl)

theorem IsSummandTuple.rastaGraph_connected {n l : ℕ} {t : Fin l → ℕ}
    (ht : IsSummandTuple n l t) : (rastaGraph t).Connected :=
  Papers.arxiv_1506_00813.rastaGraph_connected ht.1 (fun i ↦ by have := ht.2.2.1 i; omega)

/-- Column degree function for `rastaGraph t` when `2 ≤ l`: column `0` has degree `t 1`, column
`l - 1` has degree `t (l - 2)`, and every interior column `i` has degree `t (i - 1) + t (i + 1)`. -/
def rastaColDeg {l : ℕ} (hl : 2 ≤ l) (t : Fin l → ℕ) (i : Fin l) : ℕ :=
  if i.val = 0 then t ⟨1, by omega⟩
  else if _ : i.val = l - 1 then t ⟨l - 2, by omega⟩
  else t ⟨i.val - 1, by omega⟩ + t ⟨i.val + 1, by omega⟩

/-- Exact column degree formula for vertices of `rastaGraph t` when `2 ≤ l`. -/
theorem vertexDeg_rastaGraph {l : ℕ} (hl : 2 ≤ l) (t : Fin l → ℕ)
    (u : Σ i : Fin l, Fin (t i)) :
    vertexDeg (rastaGraph t) u =
      if u.1.val = 0 then t ⟨1, by omega⟩
      else if _ : u.1.val = l - 1 then t ⟨l - 2, by omega⟩
      else t ⟨u.1.val - 1, by omega⟩ + t ⟨u.1.val + 1, by omega⟩ := by
  classical
  rw [vertexDeg_eq_degree, SimpleGraph.degree]
  split_ifs with h0 hlast
  · let i₁ : Fin l := ⟨1, by omega⟩
    let f : Fin (t i₁) → Σ i : Fin l, Fin (t i) := fun m ↦ ⟨i₁, m⟩
    have hset : (rastaGraph t).neighborFinset u =
        Finset.univ.map ⟨f, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := by
      ext ⟨vi, vx⟩
      simp only [SimpleGraph.mem_neighborFinset, rastaGraph_adj, h0, zero_add, Finset.mem_map,
        Finset.mem_univ, true_and, f]
      refine ⟨?_, fun ⟨_, hEq⟩ ↦ by cases hEq; exact Or.inl rfl⟩
      rintro (hv | hv)
      · have hvi : vi = i₁ := Fin.ext hv.symm; subst hvi; exact ⟨vx, rfl⟩
      · omega
    rw [hset, Finset.card_map, Finset.card_fin]
  · let iL : Fin l := ⟨l - 2, by omega⟩
    let f : Fin (t iL) → Σ i : Fin l, Fin (t i) := fun m ↦ ⟨iL, m⟩
    have hset : (rastaGraph t).neighborFinset u =
        Finset.univ.map ⟨f, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := by
      ext ⟨vi, vx⟩; have hv_lt : vi.val < l := vi.isLt
      simp only [SimpleGraph.mem_neighborFinset, rastaGraph_adj, hlast, Finset.mem_map,
        Finset.mem_univ, true_and, f]
      refine ⟨?_, fun ⟨_, hEq⟩ ↦ by cases hEq; right; change (l - 2) + 1 = l - 1; omega⟩
      rintro (hv | hv)
      · omega
      · have hvi : vi = iL := Fin.ext (by change vi.val = l - 2; omega)
        subst hvi; exact ⟨vx, rfl⟩
    rw [hset, Finset.card_map, Finset.card_fin]
  · have hu_lt : u.1.val + 1 < l := by have := u.1.isLt; omega
    let iL : Fin l := ⟨u.1.val - 1, by omega⟩
    let iR : Fin l := ⟨u.1.val + 1, hu_lt⟩
    let f : Fin (t iL) ⊕ Fin (t iR) → Σ i : Fin l, Fin (t i) :=
      Sum.elim (fun m ↦ ⟨iL, m⟩) (fun m ↦ ⟨iR, m⟩)
    have hinj : Function.Injective f := by
      rintro (a | a) (b | b) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Sigma.mk.inj_iff] at h
      · exact congrArg Sum.inl (eq_of_heq h.2)
      · exfalso; have := congrArg Fin.val h.1; change u.1.val - 1 = u.1.val + 1 at this; omega
      · exfalso; have := congrArg Fin.val h.1; change u.1.val + 1 = u.1.val - 1 at this; omega
      · exact congrArg Sum.inr (eq_of_heq h.2)
    have hset : (rastaGraph t).neighborFinset u = Finset.univ.map ⟨f, hinj⟩ := by
      ext ⟨vi, vx⟩
      simp only [SimpleGraph.mem_neighborFinset, rastaGraph_adj, Finset.mem_map, Finset.mem_univ,
        true_and, f]
      constructor
      · rintro (hv | hv)
        · have hvi : vi = iR := Fin.ext hv.symm; subst hvi; exact ⟨Sum.inr vx, rfl⟩
        · have hvi : vi = iL := Fin.ext (by change vi.val = u.1.val - 1; omega)
          subst hvi; exact ⟨Sum.inl vx, rfl⟩
      · rintro ⟨m | m, hEq⟩
        · cases hEq; right; change (u.1.val - 1) + 1 = u.1.val; omega
        · cases hEq; left; rfl
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]

theorem vertexDeg_rastaGraph_eq_rastaColDeg {l : ℕ} (hl : 2 ≤ l) (t : Fin l → ℕ)
    (u : Σ i : Fin l, Fin (t i)) :
    vertexDeg (rastaGraph t) u = rastaColDeg hl t u.1 :=
  vertexDeg_rastaGraph hl t u

theorem IsSummandTuple.two_le {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t) : 2 ≤ l :=
  ht.1

/-- Multiplicity of degree `d` in `rastaGraph t` equals the sum of column sizes `t i` over columns
`i` with `rastaColDeg hl t i = d`. -/
theorem degMult_rastaGraph {l : ℕ} (hl : 2 ≤ l) (t : Fin l → ℕ) (d : ℕ) :
    degMult (rastaGraph t) d =
      ∑ i ∈ Finset.univ.filter (fun i : Fin l ↦ rastaColDeg hl t i = d), t i := by
  classical
  rw [degMult_def]
  have hfilter :
      (Finset.univ.filter fun v : Σ i : Fin l, Fin (t i) ↦ vertexDeg (rastaGraph t) v = d) =
        (Finset.univ.filter fun i : Fin l ↦ rastaColDeg hl t i = d).sigma
          (fun i ↦ (Finset.univ : Finset (Fin (t i)))) := by
    ext ⟨i, x⟩
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, and_true]
    rw [vertexDeg_rastaGraph_eq_rastaColDeg hl]
  rw [hfilter, Finset.card_sigma]; simp

/-- When every column of `rastaGraph t` is non-empty (`2 ≤ l`), the present degrees are precisely
the images of `rastaColDeg hl t`. -/
theorem presentDegrees_rastaGraph {l : ℕ} (hl : 2 ≤ l) {t : Fin l → ℕ} (ht : ∀ i, 0 < t i) :
    presentDegrees (rastaGraph t) = Finset.univ.image (rastaColDeg hl t) := by
  ext d; rw [mem_presentDegrees_iff_exists]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨u, h⟩ ↦ ⟨u.1, (vertexDeg_rastaGraph_eq_rastaColDeg hl t u).symm.trans h⟩,
    fun ⟨i, h⟩ ↦ ⟨⟨i, ⟨0, ht i⟩⟩, (vertexDeg_rastaGraph_eq_rastaColDeg hl t _).trans h⟩⟩

/-- Exact edge count of `rastaGraph t`: the sum of `t i * t (i + 1)` across consecutive columns. -/
theorem card_edgeFinset_rastaGraph {l : ℕ} (t : Fin l → ℕ) :
    (rastaGraph t).edgeFinset.card =
      ∑ i : Fin (l - 1),
        t ⟨i.val, by omega⟩ * t ⟨i.val + 1, by omega⟩ := by
  classical
  rcases Nat.lt_or_ge l 2 with hl | hl
  · have hl0 : l - 1 = 0 := by omega
    have hEmpty : (rastaGraph t).edgeFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, rastaGraph_adj] at he
        have hu := u.1.isLt
        have hv := v.1.isLt
        omega
    rw [hEmpty, Finset.card_empty]
    have : IsEmpty (Fin (l - 1)) := by rw [hl0]; infer_instance
    simp
  · let E := Σ i : Fin (l - 1), Fin (t ⟨i.val, by omega⟩) × Fin (t ⟨i.val + 1, by omega⟩)
    let φ : E → Sym2 (Σ i : Fin l, Fin (t i)) :=
      fun ⟨i, a, b⟩ ↦ s(⟨⟨i.val, by omega⟩, a⟩, ⟨⟨i.val + 1, by omega⟩, b⟩)
    have hinj : Function.Injective φ := by
      rintro ⟨i₁, a₁, b₁⟩ ⟨i₂, a₂, b₂⟩ hEq
      simp only [φ, Sym2.eq_iff, Sigma.mk.inj_iff, Fin.mk.injEq] at hEq
      rcases hEq with ⟨⟨hi, ha⟩, ⟨_, hb⟩⟩ | ⟨⟨hi, _⟩, ⟨hi', _⟩⟩
      · have hi_eq : i₁ = i₂ := Fin.ext hi
        subst hi_eq
        rw [heq_eq_eq] at ha hb
        subst ha hb
        rfl
      · omega
    have hset : (rastaGraph t).edgeFinset = Finset.univ.map ⟨φ, hinj⟩ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with ⟨⟨uiv, huiv⟩, ux⟩
        rcases v with ⟨⟨viv, hviv⟩, vx⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, rastaGraph_adj,
          Finset.mem_map, Finset.mem_univ, true_and]
        change (uiv + 1 = viv ∨ viv + 1 = uiv) ↔
          ∃ a : E, φ a = s(⟨⟨uiv, huiv⟩, ux⟩, ⟨⟨viv, hviv⟩, vx⟩)
        constructor
        · rintro (huv | hvu)
          · subst huv
            exact ⟨⟨⟨uiv, by omega⟩, ux, vx⟩, rfl⟩
          · subst hvu
            exact ⟨⟨⟨viv, by omega⟩, vx, ux⟩, Sym2.eq_swap⟩
        · rintro ⟨⟨i, a, b⟩, hEq⟩
          dsimp [φ] at hEq
          rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu : i.val = uiv := congrArg (fun z ↦ z.1.val) h1
            have hv : i.val + 1 = viv := congrArg (fun z ↦ z.1.val) h2
            omega
          · have hu : i.val = viv := congrArg (fun z ↦ z.1.val) h1
            have hv : i.val + 1 = uiv := congrArg (fun z ↦ z.1.val) h2
            omega
    rw [hset, Finset.card_map, Finset.card_univ]
    simp [E]

/-! ### Complete bipartite specialization for `l = 2` -/

/-- Explicit graph isomorphism between the 2-column Rasta graph `rastaGraph ![a, b]` and the
complete bipartite graph `completeBipartiteGraph (Fin a) (Fin b)`. -/
def rastaGraphTwoIso (a b : ℕ) :
    rastaGraph ![a, b] ≃g completeBipartiteGraph (Fin a) (Fin b) where
  toFun u :=
    match u with
    | ⟨⟨0, _⟩, j⟩ => Sum.inl j
    | ⟨⟨1, _⟩, m⟩ => Sum.inr m
  invFun s :=
    match s with
    | Sum.inl j => ⟨0, j⟩
    | Sum.inr m => ⟨1, m⟩
  left_inv u := by
    rcases u with ⟨⟨i, hi⟩, x⟩
    interval_cases i <;> rfl
  right_inv s := by
    rcases s with j | m <;> rfl
  map_rel_iff' := by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
    interval_cases i <;> interval_cases j <;>
      simp [completeBipartiteGraph_adj, Sum.isLeft, Sum.isRight]

/-- For `2`-column summand tuples, `compoundCurlingNumber (rastaGraph t) = t 0 * t 1`. -/
theorem compoundCurlingNumber_rastaGraph_of_two {n : ℕ} {t : Fin 2 → ℕ}
    (ht : IsSummandTuple n 2 t) :
    compoundCurlingNumber (rastaGraph t) = t 0 * t 1 := by
  have hl : 2 ≤ 2 := le_rfl
  have hpos : ∀ i : Fin 2, 0 < t i := fun i ↦ by have := ht.2.2.1 i; omega
  have h10 : t 1 < t 0 := ht.2.1 (by decide : (0 : Fin 2) < 1)
  have hd0 : rastaColDeg hl t 0 = t 1 := rfl
  have hd1 : rastaColDeg hl t 1 = t 0 := rfl
  have hinj : Function.Injective (rastaColDeg hl t) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change rastaColDeg hl t 0 = rastaColDeg hl t 1 at hij; rw [hd0, hd1] at hij; omega
    · change rastaColDeg hl t 1 = rastaColDeg hl t 0 at hij; rw [hd1, hd0] at hij; omega
    · rfl
  rw [compoundCurlingNumber_def, presentDegrees_rastaGraph hl hpos,
    Finset.prod_image (fun i _ j _ h ↦ hinj h)]
  have hmult : ∀ i : Fin 2, degMult (rastaGraph t) (rastaColDeg hl t i) = t i := fun i ↦ by
    rw [degMult_rastaGraph hl]
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ rastaColDeg hl t j = rastaColDeg hl t i) =
        {i} := by
      ext j; simp [hinj.eq_iff]
    rw [hfilt, Finset.sum_singleton]
  rw [Fin.prod_univ_two, hmult 0, hmult 1]

/-- For `1 < b < a`, the compound curling number of `rastaGraph ![a, b]` equals `a * b`. -/
theorem compoundCurlingNumber_rastaGraph_two {a b : ℕ} (hb : 1 < b) (hab : b < a) :
    compoundCurlingNumber (rastaGraph ![a, b]) = a * b := by
  have ht : IsSummandTuple (a + b) 2 ![a, b] := by
    refine ⟨le_rfl, ?_, ?_, by simp⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [hab] at hij ⊢
    · intro i
      fin_cases i <;> simp [hb, Nat.lt_trans hb hab]
  simpa using compoundCurlingNumber_rastaGraph_of_two ht

/-- The compound curling number of `rastaGraph ![a, b]` coincides with that of the complete
bipartite graph `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem compoundCurlingNumber_rastaGraph_two_eq_completeBipartite (a b : ℕ) :
    compoundCurlingNumber (rastaGraph ![a, b]) =
      compoundCurlingNumber (completeBipartiteGraph (Fin a) (Fin b)) :=
  compoundCurlingNumber_congr (rastaGraphTwoIso a b)

/-! ### Exact compound curling numbers of Rasta graphs for `l = 3`, `l = 4`, and `l ≥ 4` -/

/-- For `3`-term summand tuples, columns `0` and `2` share degree `t 1` while column `1` has degree
`t 0 + t 2`, giving `compoundCurlingNumber (rastaGraph t) = t 1 * (t 0 + t 2)`. -/
theorem compoundCurlingNumber_rastaGraph_of_three {n : ℕ} {t : Fin 3 → ℕ}
    (ht : IsSummandTuple n 3 t) :
    compoundCurlingNumber (rastaGraph t) = t 1 * (t 0 + t 2) := by
  classical
  have hl : 2 ≤ 3 := by decide
  have hpos : ∀ i : Fin 3, 0 < t i := fun i ↦ by have := ht.2.2.1 i; omega
  have h10 : t 1 < t 0 := ht.2.1 (by decide : (0 : Fin 3) < 1)
  have h21 : t 2 < t 1 := ht.2.1 (by decide : (1 : Fin 3) < 2)
  have hgt2 : 1 < t 2 := ht.2.2.1 2
  have hd0 : rastaColDeg hl t 0 = t 1 := rfl
  have hd1 : rastaColDeg hl t 1 = t 0 + t 2 := rfl
  have hd2 : rastaColDeg hl t 2 = t 1 := rfl
  have hpres : presentDegrees (rastaGraph t) = {t 1, t 0 + t 2} := by
    rw [presentDegrees_rastaGraph hl hpos]
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hd0
      · exact Or.inr hd1
      · exact Or.inl hd2
    · rintro (rfl | rfl)
      · exact ⟨0, hd0⟩
      · exact ⟨1, hd1⟩
  have hne : t 1 ≠ t 0 + t 2 := by omega
  have hmult1 : degMult (rastaGraph t) (t 1) = t 0 + t 2 := by
    rw [degMult_rastaGraph hl]
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ rastaColDeg hl t i = t 1) = {0, 2} := by
      ext i
      fin_cases i <;> simp [hd0, hd1, hd2, hne.symm]
    rw [hfilt, Finset.sum_pair (by decide)]
  have hmult2 : degMult (rastaGraph t) (t 0 + t 2) = t 1 := by
    rw [degMult_rastaGraph hl]
    have hfilt :
        (Finset.univ.filter fun i : Fin 3 ↦ rastaColDeg hl t i = t 0 + t 2) = {1} := by
      ext i
      fin_cases i <;> simp [hd0, hd1, hd2, hne]
    rw [hfilt, Finset.sum_singleton]
  rw [compoundCurlingNumber_def, hpres, Finset.prod_pair hne, hmult1, hmult2, Nat.mul_comm]

/-- For `l ≥ 4` and any `l`-term summand tuple `t`, the column degrees `rastaColDeg ht.two_le t`
on columns `1, 2, ..., l - 1` are strictly decreasing. -/
theorem rastaColDeg_strictAnti_tail {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t)
    (hl4 : 4 ≤ l) {i j : Fin l} (hi : 1 ≤ i.val) (hij : i < j) :
    rastaColDeg ht.two_le t j < rastaColDeg ht.two_le t i := by
  change i.val < j.val at hij
  have hilast : i.val ≠ l - 1 := by have := j.isLt; omega
  have hdi : rastaColDeg ht.two_le t i = t ⟨i.val - 1, by omega⟩ + t ⟨i.val + 1, by omega⟩ := by
    unfold rastaColDeg; split_ifs <;> omega
  by_cases hjlast : j.val = l - 1
  · have hdj : rastaColDeg ht.two_le t j = t ⟨l - 2, by omega⟩ := by
      unfold rastaColDeg; split_ifs <;> omega
    rw [hdj, hdi]
    have h1 : t ⟨l - 2, by omega⟩ < t ⟨i.val - 1, by omega⟩ :=
      ht.2.1 (show (⟨i.val - 1, by omega⟩ : Fin l) < ⟨l - 2, by omega⟩ from by
        change i.val - 1 < l - 2; omega)
    have h2 : 1 < t ⟨i.val + 1, by omega⟩ := ht.2.2.1 _
    omega
  · have hdj : rastaColDeg ht.two_le t j = t ⟨j.val - 1, by omega⟩ + t ⟨j.val + 1, by omega⟩ := by
      unfold rastaColDeg; split_ifs <;> omega
    rw [hdj, hdi]
    have h1 : t ⟨j.val - 1, by omega⟩ < t ⟨i.val - 1, by omega⟩ :=
      ht.2.1 (show (⟨i.val - 1, by omega⟩ : Fin l) < ⟨j.val - 1, by omega⟩ from by
        change i.val - 1 < j.val - 1; omega)
    have h2 : t ⟨j.val + 1, by omega⟩ < t ⟨i.val + 1, by omega⟩ :=
      ht.2.1 (show (⟨i.val + 1, by omega⟩ : Fin l) < ⟨j.val + 1, by omega⟩ from by
        change i.val + 1 < j.val + 1; omega)
    omega

/-- For `l ≥ 4`, column `0` can share its degree `t 1` only with an interior column `k` satisfying
`3 ≤ k.val` and `k.val + 1 < l`. -/
theorem rastaColDeg_zero_eq_imp_bounds {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t)
    (hl4 : 4 ≤ l) {k : Fin l} (hk0 : k.val ≠ 0)
    (hEq : rastaColDeg ht.two_le t ⟨0, by omega⟩ = rastaColDeg ht.two_le t k) :
    3 ≤ k.val ∧ k.val + 1 < l := by
  have hd0 : rastaColDeg ht.two_le t ⟨0, by omega⟩ = t ⟨1, by omega⟩ := rfl
  rw [hd0] at hEq
  by_cases hklast : k.val = l - 1
  · have hdk : rastaColDeg ht.two_le t k = t ⟨l - 2, by omega⟩ := by
      unfold rastaColDeg; split_ifs <;> omega
    rw [hdk] at hEq
    have hlt : t ⟨l - 2, by omega⟩ < t ⟨1, by omega⟩ :=
      ht.2.1 (show (⟨1, by omega⟩ : Fin l) < ⟨l - 2, by omega⟩ from by
        change 1 < l - 2; omega)
    omega
  · have hdk : rastaColDeg ht.two_le t k = t ⟨k.val - 1, by omega⟩ + t ⟨k.val + 1, by omega⟩ := by
      unfold rastaColDeg; split_ifs <;> omega
    rw [hdk] at hEq
    have hk_lt : k.val + 1 < l := by have := k.isLt; omega
    refine ⟨?_, hk_lt⟩
    by_contra hk3
    rcases (show k.val = 1 ∨ k.val = 2 by omega) with hk1 | hk2
    · have h01 : t ⟨1, by omega⟩ < t ⟨0, by omega⟩ :=
        ht.2.1 (show (⟨0, by omega⟩ : Fin l) < ⟨1, by omega⟩ from Nat.zero_lt_one)
      have hpos : 1 < t ⟨k.val + 1, by omega⟩ := ht.2.2.1 _
      have heq0 : t ⟨k.val - 1, by omega⟩ = t ⟨0, by omega⟩ :=
        congrArg t (Fin.ext (by change k.val - 1 = 0; omega))
      omega
    · have hpos : 1 < t ⟨k.val + 1, by omega⟩ := ht.2.2.1 _
      have heq1 : t ⟨k.val - 1, by omega⟩ = t ⟨1, by omega⟩ :=
        congrArg t (Fin.ext (by change k.val - 1 = 1; omega))
      omega

/-- General collision-free formula (`l ≥ 4`): if `t 1 ≠ t (k - 1) + t (k + 1)` for every `k` with
`3 ≤ k` and `k + 1 < l`, then all `l` columns have distinct degrees and
`compoundCurlingNumber (rastaGraph t) = ∏ i, t i`. -/
theorem compoundCurlingNumber_rastaGraph_of_no_collision {n l : ℕ} {t : Fin l → ℕ}
    (ht : IsSummandTuple n l t) (hl4 : 4 ≤ l)
    (hnc : ∀ k : Fin l, 3 ≤ k.val → (hk : k.val + 1 < l) →
      t ⟨1, by omega⟩ ≠ t ⟨k.val - 1, by omega⟩ + t ⟨k.val + 1, hk⟩) :
    compoundCurlingNumber (rastaGraph t) = ∏ i, t i := by
  classical
  have hpos : ∀ i : Fin l, 0 < t i := fun i ↦ by have := ht.2.2.1 i; omega
  have hlt_ne : ∀ i j : Fin l, i < j → rastaColDeg ht.two_le t i ≠ rastaColDeg ht.two_le t j := by
    intro i j hlt hij
    by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0] at hij
      have hj0 : j.val ≠ 0 := by have hlt' : i.val < j.val := hlt; omega
      obtain ⟨hj3, hjlt⟩ := rastaColDeg_zero_eq_imp_bounds ht hl4 hj0 hij
      have hdj : rastaColDeg ht.two_le t j = t ⟨j.val - 1, by omega⟩ + t ⟨j.val + 1, hjlt⟩ := by
        unfold rastaColDeg; split_ifs <;> omega
      change t ⟨1, by omega⟩ = rastaColDeg ht.two_le t j at hij
      rw [hdj] at hij; exact hnc j hj3 hjlt hij
    · exact Nat.ne_of_gt (rastaColDeg_strictAnti_tail ht hl4 (by omega) hlt) hij
  have hinj : Function.Injective (rastaColDeg ht.two_le t) := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hlt_ne i j hlt)
    · rfl
    · exact absurd hij.symm (hlt_ne j i hgt)
  rw [compoundCurlingNumber_def, presentDegrees_rastaGraph ht.two_le hpos,
    Finset.prod_image (fun i _ j _ h ↦ hinj h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [degMult_rastaGraph ht.two_le, show (Finset.univ.filter fun j : Fin l ↦
      rastaColDeg ht.two_le t j = rastaColDeg ht.two_le t i) = {i} by ext j; simp [hinj.eq_iff],
    Finset.sum_singleton]

/-- For `l = 4`, no interior column satisfies `3 ≤ k` and `k + 1 < 4`, so all four columns always
have distinct degrees and `compoundCurlingNumber (rastaGraph t) = ∏ i, t i`. -/
theorem compoundCurlingNumber_rastaGraph_of_four {n : ℕ} {t : Fin 4 → ℕ}
    (ht : IsSummandTuple n 4 t) :
    compoundCurlingNumber (rastaGraph t) = ∏ i, t i :=
  compoundCurlingNumber_rastaGraph_of_no_collision ht le_rfl (fun _ hk3 hklt ↦ by omega)

/-- General single-collision formula (`l ≥ 4`): if `t 1 = t (k - 1) + t (k + 1)` for some `k` with
`3 ≤ k.val` and `k.val + 1 < l` (necessarily unique), then columns `0` and `k` merge into a single
identity subsequence of length `t 0 + t k` while all other columns remain distinct. -/
theorem compoundCurlingNumber_rastaGraph_of_collision {n l : ℕ} {t : Fin l → ℕ}
    (ht : IsSummandTuple n l t) (hl4 : 4 ≤ l) {k : Fin l}
    (hk3 : 3 ≤ k.val) (hklt : k.val + 1 < l)
    (hcol : t ⟨1, by omega⟩ = t ⟨k.val - 1, by omega⟩ + t ⟨k.val + 1, hklt⟩) :
    compoundCurlingNumber (rastaGraph t) =
      (t ⟨0, by omega⟩ + t k) *
        ∏ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase k, t i := by
  classical
  have hpos : ∀ i : Fin l, 0 < t i := fun i ↦ by have := ht.2.2.1 i; omega
  let i₀ : Fin l := ⟨0, by omega⟩
  have hk0 : k ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; change k.val = 0 at this; omega
  have hd0 : rastaColDeg ht.two_le t i₀ = t ⟨1, by omega⟩ := rfl
  have hdk : rastaColDeg ht.two_le t k = t ⟨1, by omega⟩ := by
    unfold rastaColDeg; split_ifs <;> omega
  have hinj_tail : Set.InjOn (rastaColDeg ht.two_le t) (Finset.univ.erase i₀ : Set (Fin l)) := by
    intro i hi j hj hij
    have hi1 : 1 ≤ i.val := by
      have : i.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
    have hj1 : 1 ≤ j.val := by
      have : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h); omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := rastaColDeg_strictAnti_tail ht hl4 hi1 hlt; omega
    · rfl
    · have := rastaColDeg_strictAnti_tail ht hl4 hj1 hgt; omega
  have hpres : presentDegrees (rastaGraph t) =
      (Finset.univ.erase i₀).image (rastaColDeg ht.two_le t) := by
    rw [presentDegrees_rastaGraph ht.two_le hpos]
    ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    refine ⟨fun ⟨i, hEq⟩ ↦ ?_, fun ⟨i, _, hEq⟩ ↦ ⟨i, hEq⟩⟩
    by_cases hi : i = i₀
    · exact ⟨k, ⟨hk0, trivial⟩, hEq ▸ hi ▸ hdk.trans hd0.symm⟩
    · exact ⟨i, ⟨hi, trivial⟩, hEq⟩
  have hk_mem : k ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
  rw [compoundCurlingNumber_def, hpres, Finset.prod_image hinj_tail,
    ← Finset.mul_prod_erase _ _ hk_mem]
  congr 1
  · rw [degMult_rastaGraph ht.two_le, hdk]
    have hfilt :
        (Finset.univ.filter fun j : Fin l ↦ rastaColDeg ht.two_le t j = t ⟨1, by omega⟩) =
          {i₀, k} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hj ↦ ?_, by rintro (rfl | rfl); exacts [hd0, hdk]⟩
      by_cases hj0 : j = i₀
      · exact Or.inl hj0
      · exact Or.inr (hinj_tail (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hk_mem
          (hj.trans hdk.symm))
    rw [hfilt, Finset.sum_pair hk0.symm]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hi_erase : i ∈ Finset.univ.erase i₀ := (Finset.mem_erase.mp hi).2
    rw [degMult_rastaGraph ht.two_le]
    have hfilt :
        (Finset.univ.filter fun j : Fin l ↦
          rastaColDeg ht.two_le t j = rastaColDeg ht.two_le t i) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ rfl⟩
      by_cases hj0 : j = i₀
      · subst hj0
        exact absurd (hinj_tail hk_mem hi_erase (hdk.trans (hd0.symm.trans hj))).symm hik
      · exact hinj_tail (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) hi_erase hj
    rw [hfilt, Finset.sum_singleton]

/-! ### Concrete counterexamples to the unadjusted product formula for `l = 4` and `l = 5` -/

/-- `(9, 8, 7, 6)` is a valid 4-term summand tuple of `30`. -/
theorem isSummandTuple_9_8_7_6 : IsSummandTuple 30 4 ![9, 8, 7, 6] :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- On `(9, 8, 7, 6)`, `compoundCurlingNumber (rastaGraph ![9, 8, 7, 6]) = 3024`, rather than
`9 * 8 * 6 = 432`. -/
theorem compoundCurlingNumber_rastaGraph_9_8_7_6 :
    compoundCurlingNumber (rastaGraph ![9, 8, 7, 6]) = 3024 ∧
      compoundCurlingNumber (rastaGraph ![9, 8, 7, 6]) ≠ 9 * 8 * 6 := by
  have h : compoundCurlingNumber (rastaGraph ![9, 8, 7, 6]) = 3024 := by
    rw [compoundCurlingNumber_rastaGraph_of_four isSummandTuple_9_8_7_6]; decide
  exact ⟨h, by rw [h]; decide⟩

/-- `(7, 6, 4, 3, 2)` is a valid 5-term summand tuple of `22` whose Rasta graph is connected. -/
theorem isSummandTuple_7_6_4_3_2 : IsSummandTuple 22 5 ![7, 6, 4, 3, 2] :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- On `(7, 6, 4, 3, 2)`, column `0` (7 vertices) and column `3` (3 vertices) both have degree
`6 = 4 + 2`, so `compoundCurlingNumber (rastaGraph ![7, 6, 4, 3, 2]) = 480`, which differs from
both `7 * 6 * 4 * 3 * 2 = 1008` and `7 * 6 * 3 * 2 = 252`. -/
theorem compoundCurlingNumber_rastaGraph_7_6_4_3_2 :
    compoundCurlingNumber (rastaGraph ![7, 6, 4, 3, 2]) = 480 ∧
      compoundCurlingNumber (rastaGraph ![7, 6, 4, 3, 2]) ≠ 7 * 6 * 4 * 3 * 2 ∧
      compoundCurlingNumber (rastaGraph ![7, 6, 4, 3, 2]) ≠ 7 * 6 * 3 * 2 := by
  have h : compoundCurlingNumber (rastaGraph ![7, 6, 4, 3, 2]) = 480 := by
    rw [compoundCurlingNumber_rastaGraph_of_collision isSummandTuple_7_6_4_3_2 (by decide)
      (k := ⟨3, by decide⟩) (by decide) (by decide) (by decide)]; decide
  exact ⟨h, by rw [h]; decide, by rw [h]; decide⟩

/-! ### Maximal `l`-term summand tuples, smoothing, and `l = 2, 3` characterizations -/

/-- A maximal `l`-term summand tuple of `n` is an `l`-term summand tuple of `n` maximizing the
product `∏ i, t i` among all `l`-term summand tuples of `n`. -/
def IsMaximalSummandTuple (n l : ℕ) (t : Fin l → ℕ) : Prop :=
  IsSummandTuple n l t ∧ ∀ t', IsSummandTuple n l t' → ∏ i, t' i ≤ ∏ i, t i

theorem isMaximalSummandTuple_def (n l : ℕ) (t : Fin l → ℕ) :
    IsMaximalSummandTuple n l t ↔
      IsSummandTuple n l t ∧ ∀ t', IsSummandTuple n l t' → ∏ i, t' i ≤ ∏ i, t i := by
  rfl

/-- Existence of a maximal `l`-term summand tuple whenever `2 ≤ l` and `l * (l + 3) / 2 ≤ n`. -/
theorem exists_isMaximalSummandTuple {n l : ℕ} (hl : 2 ≤ l) (hn : l * (l + 3) / 2 ≤ n) :
    ∃ t : Fin l → ℕ, IsMaximalSummandTuple n l t := by
  classical
  let S := (finite_isSummandTuple_fixed n l).toFinset
  have hne : S.Nonempty :=
    ⟨canonicalSummandTuple n l,
      (Set.Finite.mem_toFinset _).mpr (isSummandTuple_canonicalSummandTuple hl hn)⟩
  obtain ⟨t, htS, hmax⟩ := Finset.exists_max_image S (fun t ↦ ∏ i, t i) hne
  exact ⟨t, (Set.Finite.mem_toFinset _).mp htS,
    fun t' ht' ↦ hmax t' ((Set.Finite.mem_toFinset _).mpr ht')⟩

private theorem strictAnti_fin_iff_succ {l : ℕ} {f : Fin l → ℕ} :
    StrictAnti f ↔ ∀ k (hk : k + 1 < l), f ⟨k + 1, hk⟩ < f ⟨k, by omega⟩ := by
  refine ⟨fun hf k hk ↦ hf (Nat.lt_succ_self k), fun hf i j hij ↦ ?_⟩
  change i.val < j.val at hij
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + 1 + d := ⟨j.val - i.val - 1, by omega⟩
  have hrec : ∀ m (hm : i.val + 1 + m < l), f ⟨i.val + 1 + m, hm⟩ < f i := by
    intro m
    induction m with
    | zero => intro hm; simpa [show (⟨i.val, by omega⟩ : Fin l) = i from Fin.ext rfl] using hf _ hm
    | succ m ih => intro hm; exact (hf (i.val + 1 + m) (by omega)).trans (ih (by omega))
  rw [show j = ⟨i.val + 1 + d, hd ▸ j.isLt⟩ from Fin.ext hd]
  exact hrec d (hd ▸ j.isLt)

/-- Consecutive gap bound by smoothing: in every maximal `l`-term summand tuple `t`, consecutive
entries differ by at most `2` (`t i ≤ t (i + 1) + 2`). -/
theorem IsMaximalSummandTuple.gap_le_two {n l : ℕ} {t : Fin l → ℕ}
    (ht : IsMaximalSummandTuple n l t) (i : Fin l) (hi : i.val + 1 < l) :
    t i ≤ t ⟨i.val + 1, hi⟩ + 2 := by
  classical
  by_contra hgt
  let i' : Fin l := ⟨i.val + 1, hi⟩
  have hne_ii' : i ≠ i' := by simp [i', Fin.ext_iff]
  have hti_gt : t i' + 3 ≤ t i := by change ¬ t i ≤ t i' + 2 at hgt; omega
  have hi'1 : 1 < t i' := ht.1.2.2.1 i'
  let t' : Fin l → ℕ := fun k ↦
    if k.val = i.val then t i - 1 else if k.val = i.val + 1 then t i' + 1 else t k
  have ht'_anti : StrictAnti t' := by
    rw [strictAnti_fin_iff_succ]
    intro k hk
    have hk_step : t ⟨k + 1, hk⟩ < t ⟨k, by omega⟩ := ht.1.2.1 (Nat.lt_succ_self k)
    rcases (show k + 1 = i.val ∨ k = i.val ∨ k = i.val + 1 ∨
        (k + 1 ≠ i.val ∧ k ≠ i.val ∧ k ≠ i.val + 1) by omega) with h | h | h | ⟨h1, h2, h3⟩
    · have hk1 : (⟨k + 1, hk⟩ : Fin l) = i := Fin.ext h
      have hlhs : t' ⟨k + 1, hk⟩ = t i - 1 := by simp [t', h]
      have hrhs : t' ⟨k, by omega⟩ = t ⟨k, by omega⟩ := by
        dsimp [t']; split_ifs <;> omega
      rw [hlhs, hrhs]; rw [hk1] at hk_step; omega
    · have hk0 : (⟨k, by omega⟩ : Fin l) = i := Fin.ext h
      have hk1 : (⟨k + 1, hk⟩ : Fin l) = i' := Fin.ext (by dsimp [i']; omega)
      have hlhs : t' ⟨k + 1, hk⟩ = t i' + 1 := by dsimp [t']; split_ifs <;> omega
      have hrhs : t' ⟨k, by omega⟩ = t i - 1 := by simp [t', h]
      rw [hlhs, hrhs]; omega
    · have hk0 : (⟨k, by omega⟩ : Fin l) = i' := Fin.ext h
      have hlhs : t' ⟨k + 1, hk⟩ = t ⟨k + 1, hk⟩ := by dsimp [t']; split_ifs <;> omega
      have hrhs : t' ⟨k, by omega⟩ = t i' + 1 := by dsimp [t']; split_ifs <;> omega
      rw [hlhs, hrhs]; rw [hk0] at hk_step; omega
    · have hlhs : t' ⟨k + 1, hk⟩ = t ⟨k + 1, hk⟩ := by dsimp [t']; split_ifs <;> omega
      have hrhs : t' ⟨k, by omega⟩ = t ⟨k, by omega⟩ := by dsimp [t']; split_ifs <;> omega
      rw [hlhs, hrhs]; exact hk_step
  have ht'_gt1 : ∀ k, 1 < t' k := fun k ↦ by
    have hk1 := ht.1.2.2.1 k; dsimp only [t']; split_ifs <;> omega
  have hmem_i' : i' ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne_ii'.symm, Finset.mem_univ _⟩
  let R := (Finset.univ.erase i).erase i'
  have ht'_eq_R : ∀ k ∈ R, t' k = t k := fun k hk ↦ by
    have hki' : k.val ≠ i.val + 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    have hki : k.val ≠ i.val :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
    simp [t', hki, hki']
  have hti : t' i = t i - 1 := by simp [t']
  have hti' : t' i' = t i' + 1 := by dsimp [t', i']; split_ifs <;> omega
  have ht'_sum : ∑ k, t' k = n := by
    rw [← ht.1.2.2.2, ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) t hmem_i',
      ← Finset.add_sum_erase Finset.univ t' (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) t' hmem_i', hti, hti']
    have hR : ∑ x ∈ (Finset.univ.erase i).erase i', t' x =
        ∑ x ∈ (Finset.univ.erase i).erase i', t x := Finset.sum_congr rfl ht'_eq_R
    rw [hR]; dsimp only [i'] at *; omega
  have hprod_le : ∏ k, t' k ≤ ∏ k, t k := ht.2 t' ⟨ht.1.1, ht'_anti, ht'_gt1, ht'_sum⟩
  have hR_pos : 0 < ∏ k ∈ R, t k := Finset.prod_pos fun k _ ↦ by have := ht.1.2.2.1 k; omega
  have hpair_lt : t i * t i' < (t i - 1) * (t i' + 1) := by
    obtain ⟨d, hd⟩ : ∃ d, t i = t i' + 3 + d := ⟨t i - t i' - 3, by omega⟩
    rw [hd, show t i' + 3 + d - 1 = t i' + 2 + d by omega]; nlinarith
  have hprod_lt : ∏ k, t k < ∏ k, t' k := by
    rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) t hmem_i',
      ← Finset.mul_prod_erase Finset.univ t' (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) t' hmem_i',
      Finset.prod_congr rfl ht'_eq_R, hti, hti', ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hpair_lt hR_pos
  exact absurd hprod_le (not_le_of_gt hprod_lt)

/-- Sharp characterization of maximal 2-term summand tuples for all `5 ≤ n`: the unique maximizer
is `![n / 2 + 1, (n - 1) / 2]`. -/
theorem isMaximalSummandTuple_two_iff {n : ℕ} (hn : 5 ≤ n) (t : Fin 2 → ℕ) :
    IsMaximalSummandTuple n 2 t ↔ t = ![n / 2 + 1, (n - 1) / 2] := by
  set a := n / 2 + 1
  set b := (n - 1) / 2
  have hab_sum : a + b = n := by omega
  have hab_lt : b < a := by omega
  have hb1 : 1 < b := by omega
  have hopt_valid : IsSummandTuple n 2 ![a, b] := by
    refine ⟨le_rfl, ?_, ?_, by simp [hab_sum]⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [hab_lt] at hij ⊢
    · intro i; fin_cases i <;> simp [hb1, Nat.lt_trans hb1 hab_lt]
  have hbound : ∀ t' : Fin 2 → ℕ, IsSummandTuple n 2 t' →
      t' 0 * t' 1 ≤ a * b ∧ (t' 0 * t' 1 = a * b → t' = ![a, b]) := by
    intro t' ht'
    have hsum' : t' 0 + t' 1 = n := by simpa [Fin.sum_univ_two] using ht'.2.2.2
    have hlt' : t' 1 < t' 0 := ht'.2.1 (by decide : (0 : Fin 2) < 1)
    obtain ⟨d, hd⟩ : ∃ d, b = t' 1 + d := ⟨b - t' 1, by omega⟩
    have ht0_eq : t' 0 = a + d := by omega
    obtain ⟨c, hc⟩ : ∃ c, a = t' 1 + c := ⟨a - t' 1, by omega⟩
    have hc_pos : 0 < c := by omega
    have hprod_id : (a + d) * t' 1 + d * c = a * b := by rw [hd, hc]; ring
    refine ⟨by rw [ht0_eq]; omega, fun hEq ↦ ?_⟩
    have hd0 : d = 0 := by rw [ht0_eq] at hEq; nlinarith
    funext i; fin_cases i <;> simp [ht0_eq, hd, hd0]
  constructor
  · intro ht
    have hge := ht.2 ![a, b] hopt_valid
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hge
    exact (hbound t ht.1).2 (le_antisymm (hbound t ht.1).1 hge)
  · rintro rfl
    refine ⟨hopt_valid, fun t' ht' ↦ ?_⟩
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (hbound t' ht').1

/-- Odd specialization (`5 ≤ n`, `Odd n`): `(n - 1) / 2 = n / 2`, so `![n / 2 + 1, n / 2]` is the
unique maximal 2-term summand tuple of `n`. -/
theorem isMaximalSummandTuple_two_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    IsMaximalSummandTuple n 2 ![n / 2 + 1, n / 2] := by
  rw [isMaximalSummandTuple_two_iff hn]
  rcases hodd with ⟨k, rfl⟩
  rw [show (2 * k + 1 - 1) / 2 = (2 * k + 1) / 2 by omega]

/-- Even specialization (`6 ≤ n`, `Even n`): `![n / 2 + 1, n / 2]` is not a summand tuple of `n`
(its sum is `n + 1`), while `![n / 2 + 1, n / 2 - 1]` is the unique maximal 2-term summand tuple. -/
theorem not_isSummandTuple_two_even {n : ℕ} (heven : Even n) :
    ¬ IsSummandTuple n 2 ![n / 2 + 1, n / 2] := by
  intro ht; rcases heven with ⟨k, rfl⟩
  have hsum := ht.2.2.2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum; omega

theorem isMaximalSummandTuple_two_even {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    IsMaximalSummandTuple n 2 ![n / 2 + 1, n / 2 - 1] := by
  rw [isMaximalSummandTuple_two_iff (by omega)]
  rcases heven with ⟨k, rfl⟩
  rw [show (k + k - 1) / 2 = (k + k) / 2 - 1 by omega]

/-- Canonical maximal 3-term summand tuple of `n` (`9 ≤ n`):
`![q + 1, q, q - 1]` for `n = 3q`, `![q + 2, q, q - 1]` for `n = 3q + 1`, and
`![q + 2, q + 1, q - 1]` for `n = 3q + 2`, where `q = n / 3`. -/
def maxSummandTupleThree (n : ℕ) : Fin 3 → ℕ :=
  ![n / 3 + 1 + (n % 3 + 1) / 2, n / 3 + n % 3 / 2, n / 3 - 1]

/-- Exact characterization of maximal 3-term summand tuples for all `9 ≤ n`. -/
theorem isMaximalSummandTuple_three_iff {n : ℕ} (hn : 9 ≤ n) (t : Fin 3 → ℕ) :
    IsMaximalSummandTuple n 3 t ↔ t = maxSummandTupleThree n := by
  have huniq : ∀ s : Fin 3 → ℕ, IsMaximalSummandTuple n 3 s → s = maxSummandTupleThree n := by
    intro s hs
    have hsum : s 0 + s 1 + s 2 = n := by simpa [Fin.sum_univ_three] using hs.1.2.2.2
    have h01 : s 1 < s 0 := hs.1.2.1 (by decide : (0 : Fin 3) < 1)
    have h12 : s 2 < s 1 := hs.1.2.1 (by decide : (1 : Fin 3) < 2)
    have hs2 : 1 < s 2 := hs.1.2.2.1 2
    have hg0 : s 0 ≤ s 1 + 2 := hs.gap_le_two 0 (by decide)
    have hg1 : s 1 ≤ s 2 + 2 := hs.gap_le_two 1 (by decide)
    have hnot22 : ¬ (s 0 = s 2 + 4 ∧ s 1 = s 2 + 2) := by
      rintro ⟨hs0, hs1⟩
      let alt : Fin 3 → ℕ := ![s 2 + 3, s 2 + 2, s 2 + 1]
      have halt : IsSummandTuple n 3 alt := by
        refine ⟨by decide, ?_, ?_, ?_⟩
        · rw [strictAnti_fin_iff_succ]
          intro k hk; have hk2 : k < 2 := by omega
          interval_cases k <;> simp [alt]
        · intro i; fin_cases i <;> (dsimp [alt]; omega)
        · rw [Fin.sum_univ_three]; change (s 2 + 3) + (s 2 + 2) + (s 2 + 1) = n; omega
      have hle := hs.2 alt halt
      rw [Fin.prod_univ_three, Fin.prod_univ_three] at hle
      change (s 2 + 3) * (s 2 + 2) * (s 2 + 1) ≤ s 0 * s 1 * s 2 at hle
      rw [hs0, hs1] at hle; nlinarith
    funext i
    fin_cases i <;> simp only [maxSummandTupleThree, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    · omega
    · omega
    · change s 2 = n / 3 - 1; omega
  obtain ⟨s₀, hs₀⟩ := exists_isMaximalSummandTuple (n := n) (l := 3) (by decide) (by omega)
  exact ⟨huniq t, fun h ↦ h ▸ (huniq s₀ hs₀) ▸ hs₀⟩

/-! ### Illustration 2.19: complete verification for `n = 30` -/

theorem isMaximalSummandTuple_30_2 : IsMaximalSummandTuple 30 2 ![16, 14] := by
  rw [isMaximalSummandTuple_two_iff (by decide)]

theorem compoundCurlingNumber_rastaGraph_16_14 :
    compoundCurlingNumber (rastaGraph ![16, 14]) = 224 := by
  rw [compoundCurlingNumber_rastaGraph_of_two isMaximalSummandTuple_30_2.1]; decide

theorem isMaximalSummandTuple_30_3 : IsMaximalSummandTuple 30 3 ![11, 10, 9] := by
  rw [isMaximalSummandTuple_three_iff (by decide)]; decide

theorem isSummandTuple_30_3_paper : IsSummandTuple 30 3 ![14, 9, 7] :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem not_isMaximalSummandTuple_30_3_paper : ¬ IsMaximalSummandTuple 30 3 ![14, 9, 7] := by
  rw [isMaximalSummandTuple_three_iff (by decide)]; decide

theorem compoundCurlingNumber_rastaGraph_14_9_7 :
    compoundCurlingNumber (rastaGraph ![14, 9, 7]) = 189 := by
  rw [compoundCurlingNumber_rastaGraph_of_three isSummandTuple_30_3_paper]; decide

theorem compoundCurlingNumber_rastaGraph_11_10_9 :
    compoundCurlingNumber (rastaGraph ![11, 10, 9]) = 200 := by
  rw [compoundCurlingNumber_rastaGraph_of_three isMaximalSummandTuple_30_3.1]; decide

theorem isMaximalSummandTuple_30_4 : IsMaximalSummandTuple 30 4 ![9, 8, 7, 6] := by
  obtain ⟨s, hs⟩ := exists_isMaximalSummandTuple (n := 30) (l := 4) (by decide) (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 30 := by have h := hs.1.2.2.2; rwa [Fin.sum_univ_four] at h
  have h01 := hs.1.2.1 (by decide : (0 : Fin 4) < 1)
  have h12 := hs.1.2.1 (by decide : (1 : Fin 4) < 2)
  have h23 := hs.1.2.1 (by decide : (2 : Fin 4) < 3)
  have hs3 := hs.1.2.2.1 3
  have hg0 : s 0 ≤ s 1 + 2 := hs.gap_le_two 0 (by decide)
  have hg1 : s 1 ≤ s 2 + 2 := hs.gap_le_two 1 (by decide)
  have hg2 : s 2 ≤ s 3 + 2 := hs.gap_le_two 2 (by decide)
  have hcases : (s 0 = 9 ∧ s 1 = 8 ∧ s 2 = 7 ∧ s 3 = 6) ∨
      (s 0 = 10 ∧ s 1 = 8 ∧ s 2 = 7 ∧ s 3 = 5) := by omega
  have hge := hs.2 ![9, 8, 7, 6] isSummandTuple_9_8_7_6
  rw [Fin.prod_univ_four, Fin.prod_univ_four] at hge
  change 9 * 8 * 7 * 6 ≤ s 0 * s 1 * s 2 * s 3 at hge
  rcases hcases with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact (show s = ![9, 8, 7, 6] by funext i; fin_cases i <;> simp [h0, h1, h2, h3]) ▸ hs
  · rw [h0, h1, h2, h3] at hge; omega

theorem isSummandTuple_8_7_6_5_4 : IsSummandTuple 30 5 ![8, 7, 6, 5, 4] :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem isMaximalSummandTuple_30_5 : IsMaximalSummandTuple 30 5 ![8, 7, 6, 5, 4] := by
  obtain ⟨s, hs⟩ := exists_isMaximalSummandTuple (n := 30) (l := 5) (by decide) (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 + s 4 = 30 := by
    have h := hs.1.2.2.2; rwa [Fin.sum_univ_five] at h
  have h01 := hs.1.2.1 (by decide : (0 : Fin 5) < 1)
  have h12 := hs.1.2.1 (by decide : (1 : Fin 5) < 2)
  have h23 := hs.1.2.1 (by decide : (2 : Fin 5) < 3)
  have h34 := hs.1.2.1 (by decide : (3 : Fin 5) < 4)
  have hs4 := hs.1.2.2.1 4
  have hg0 : s 0 ≤ s 1 + 2 := hs.gap_le_two 0 (by decide)
  have hg1 : s 1 ≤ s 2 + 2 := hs.gap_le_two 1 (by decide)
  have hg2 : s 2 ≤ s 3 + 2 := hs.gap_le_two 2 (by decide)
  have hg3 : s 3 ≤ s 4 + 2 := hs.gap_le_two 3 (by decide)
  have hcases : (s 0 = 8 ∧ s 1 = 7 ∧ s 2 = 6 ∧ s 3 = 5 ∧ s 4 = 4) ∨
      (s 0 = 9 ∧ s 1 = 7 ∧ s 2 = 6 ∧ s 3 = 5 ∧ s 4 = 3) ∨
      (s 0 = 9 ∧ s 1 = 8 ∧ s 2 = 6 ∧ s 3 = 4 ∧ s 4 = 3) ∨
      (s 0 = 10 ∧ s 1 = 8 ∧ s 2 = 6 ∧ s 3 = 4 ∧ s 4 = 2) := by omega
  have hge := hs.2 ![8, 7, 6, 5, 4] isSummandTuple_8_7_6_5_4
  rw [Fin.prod_univ_five, Fin.prod_univ_five] at hge
  change 8 * 7 * 6 * 5 * 4 ≤ s 0 * s 1 * s 2 * s 3 * s 4 at hge
  rcases hcases with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · exact (show s = ![8, 7, 6, 5, 4] by funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]) ▸ hs
  all_goals rw [h0, h1, h2, h3, h4] at hge; omega

theorem compoundCurlingNumber_rastaGraph_8_7_6_5_4 :
    compoundCurlingNumber (rastaGraph ![8, 7, 6, 5, 4]) = 6720 := by
  rw [compoundCurlingNumber_rastaGraph_of_no_collision isSummandTuple_8_7_6_5_4 (by decide)]
  · decide
  · intro k hk3 hklt; fin_cases k <;> simp at hk3 hklt ⊢

theorem isSummandTuple_8_7_6_4_3_2 : IsSummandTuple 30 6 ![8, 7, 6, 4, 3, 2] :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem isMaximalSummandTuple_30_6 : IsMaximalSummandTuple 30 6 ![8, 7, 6, 4, 3, 2] := by
  obtain ⟨s, hs⟩ := exists_isMaximalSummandTuple (n := 30) (l := 6) (by decide) (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 + s 4 + s 5 = 30 := by
    have h := hs.1.2.2.2; rwa [Fin.sum_univ_six] at h
  have h01 := hs.1.2.1 (by decide : (0 : Fin 6) < 1)
  have h12 := hs.1.2.1 (by decide : (1 : Fin 6) < 2)
  have h23 := hs.1.2.1 (by decide : (2 : Fin 6) < 3)
  have h34 := hs.1.2.1 (by decide : (3 : Fin 6) < 4)
  have h45 := hs.1.2.1 (by decide : (4 : Fin 6) < 5)
  have hs5 := hs.1.2.2.1 5
  have hg0 : s 0 ≤ s 1 + 2 := hs.gap_le_two 0 (by decide)
  have hg1 : s 1 ≤ s 2 + 2 := hs.gap_le_two 1 (by decide)
  have hg2 : s 2 ≤ s 3 + 2 := hs.gap_le_two 2 (by decide)
  have hg3 : s 3 ≤ s 4 + 2 := hs.gap_le_two 3 (by decide)
  have hg4 : s 4 ≤ s 5 + 2 := hs.gap_le_two 4 (by decide)
  have hcases : (s 0 = 8 ∧ s 1 = 7 ∧ s 2 = 6 ∧ s 3 = 4 ∧ s 4 = 3 ∧ s 5 = 2) ∨
      (s 0 = 9 ∧ s 1 = 7 ∧ s 2 = 5 ∧ s 3 = 4 ∧ s 4 = 3 ∧ s 5 = 2) := by omega
  have hge := hs.2 ![8, 7, 6, 4, 3, 2] isSummandTuple_8_7_6_4_3_2
  rw [Fin.prod_univ_six, Fin.prod_univ_six] at hge
  change 8 * 7 * 6 * 4 * 3 * 2 ≤ s 0 * s 1 * s 2 * s 3 * s 4 * s 5 at hge
  rcases hcases with ⟨h0, h1, h2, h3, h4, h5⟩ | ⟨h0, h1, h2, h3, h4, h5⟩
  · exact (show s = ![8, 7, 6, 4, 3, 2] by
      funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]) ▸ hs
  · rw [h0, h1, h2, h3, h4, h5] at hge; omega

theorem compoundCurlingNumber_rastaGraph_8_7_6_4_3_2 :
    compoundCurlingNumber (rastaGraph ![8, 7, 6, 4, 3, 2]) = 8064 := by
  rw [compoundCurlingNumber_rastaGraph_of_no_collision isSummandTuple_8_7_6_4_3_2 (by decide)]
  · decide
  · intro k hk3 hklt; fin_cases k <;> simp at hk3 hklt ⊢

/-- No summand tuple of `30` has length `l ≥ 7`, since `7 * 10 / 2 = 35 > 30`. -/
theorem not_exists_isSummandTuple_30_of_ge_seven {l : ℕ} (hl : 7 ≤ l) :
    ¬ ∃ t : Fin l → ℕ, IsSummandTuple 30 l t := by
  rintro ⟨t, ht⟩; have hlb := ht.lower_bound; have : 7 * 10 ≤ l * (l + 3) := by nlinarith
  omega

/-! ### Extremal length comparisons (Corollaries 2.18 and 2.20) and counterexamples -/

/-- No summand tuple of length `l ≥ 4` exists when `n ≤ 13`, since `4 * 7 / 2 = 14`. -/
theorem not_exists_isSummandTuple_ge_four_of_le_13 {n : ℕ} (hn : n ≤ 13) :
    ¬ ∃ l ≥ 4, ∃ t : Fin l → ℕ, IsSummandTuple n l t := by
  rintro ⟨l, hl4, t, ht⟩; have hlb := ht.lower_bound; have : 4 * 7 ≤ l * (l + 3) := by nlinarith
  omega

/-- At `n = 27`, the maximum defined summand length is `l = 6` (uniquely `![7, 6, 5, 4, 3, 2]`),
whose Rasta graph has `compoundCurlingNumber = 2400` via the degree collision `6 = 4 + 2`, whereas
the 5-term summand tuple `![8, 7, 5, 4, 3]` achieves `3360 > 2400`. -/
theorem counterexample_max_length_27 :
    (∀ l ≥ 7, ¬ ∃ t : Fin l → ℕ, IsSummandTuple 27 l t) ∧
    (∀ t : Fin 6 → ℕ, IsSummandTuple 27 6 t ↔ t = ![7, 6, 5, 4, 3, 2]) ∧
    compoundCurlingNumber (rastaGraph ![7, 6, 5, 4, 3, 2]) = 2400 ∧
    IsSummandTuple 27 5 ![8, 7, 5, 4, 3] ∧
    compoundCurlingNumber (rastaGraph ![8, 7, 5, 4, 3]) = 3360 := by
  have ht6 : IsSummandTuple 27 6 ![7, 6, 5, 4, 3, 2] :=
    ⟨by decide, by decide, by decide, by decide⟩
  have ht5 : IsSummandTuple 27 5 ![8, 7, 5, 4, 3] := ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ht5, ?_⟩
  · intro l hl7 ⟨t, ht⟩
    have hlb := ht.lower_bound; have : 7 * 10 ≤ l * (l + 3) := by nlinarith
    omega
  · intro t; refine ⟨fun ht ↦ ?_, fun h ↦ h ▸ ht6⟩
    have hsum : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 = 27 := by
      have h := ht.2.2.2; rwa [Fin.sum_univ_six] at h
    have h01 := ht.2.1 (by decide : (0 : Fin 6) < 1)
    have h12 := ht.2.1 (by decide : (1 : Fin 6) < 2)
    have h23 := ht.2.1 (by decide : (2 : Fin 6) < 3)
    have h34 := ht.2.1 (by decide : (3 : Fin 6) < 4)
    have h45 := ht.2.1 (by decide : (4 : Fin 6) < 5)
    have ht5' := ht.2.2.1 5
    funext i; fin_cases i <;> simp <;> omega
  · rw [compoundCurlingNumber_rastaGraph_of_collision ht6 (by decide)
      (k := ⟨4, by decide⟩) (by decide) (by decide) (by decide)]; decide
  · rw [compoundCurlingNumber_rastaGraph_of_no_collision ht5 (by decide)]
    · decide
    · intro k hk3 hklt; fin_cases k <;> simp at hk3 hklt ⊢

private theorem four_mul_le_sq_add (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  rcases le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba; nlinarith

private theorem compoundCurlingNumber_rastaGraph_two_three_four_mul_le_sq
    {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t) (hl : l = 2 ∨ l = 3) :
    4 * compoundCurlingNumber (rastaGraph t) ≤ n ^ 2 := by
  rcases hl with rfl | rfl
  · rw [compoundCurlingNumber_rastaGraph_of_two ht]
    have hsum : t 0 + t 1 = n := by simpa [Fin.sum_univ_two] using ht.2.2.2
    rw [← hsum]; exact four_mul_le_sq_add (t 0) (t 1)
  · rw [compoundCurlingNumber_rastaGraph_of_three ht]
    have hsum : t 1 + (t 0 + t 2) = n := by
      have h := ht.2.2.2; rw [Fin.sum_univ_three] at h; omega
    rw [← hsum]; exact four_mul_le_sq_add (t 1) (t 0 + t 2)

/-- For every `14 ≤ n`, there exists an explicit 4-term summand tuple `t₄` of `n` satisfying
`n ^ 2 < 4 * compoundCurlingNumber (rastaGraph t₄)`. -/
private theorem exists_four_term_sq_lt {n : ℕ} (hn : 14 ≤ n) :
    ∃ t₄ : Fin 4 → ℕ,
      IsSummandTuple n 4 t₄ ∧ n ^ 2 < 4 * compoundCurlingNumber (rastaGraph t₄) := by
  by_cases hn19 : n ≤ 19
  · let t₄ : Fin 4 → ℕ := ![n - 9, 4, 3, 2]
    have ht : IsSummandTuple n 4 t₄ := by
      refine ⟨by decide, ?_, ?_, ?_⟩
      · rw [strictAnti_fin_iff_succ]
        intro k hk; have hk3 : k < 3 := by omega
        interval_cases k <;> (dsimp [t₄]; omega)
      · intro i; fin_cases i <;> (dsimp [t₄]; omega)
      · rw [Fin.sum_univ_four]; change (n - 9) + 4 + 3 + 2 = n; omega
    refine ⟨t₄, ht, ?_⟩
    rw [compoundCurlingNumber_rastaGraph_of_four ht, Fin.prod_univ_four]
    change n ^ 2 < 4 * ((n - 9) * 4 * 3 * 2)
    interval_cases n <;> omega
  · set q := n / 4
    obtain ⟨m, hm⟩ : ∃ m, q = m + 5 := ⟨q - 5, by omega⟩
    let t₄ : Fin 4 → ℕ := ![n - (3 * m + 12), m + 6, m + 4, m + 2]
    have hn_bounds : 4 * m + 20 ≤ n ∧ n ≤ 4 * m + 23 := by omega
    have ht₄ : IsSummandTuple n 4 t₄ := by
      refine ⟨by decide, ?_, ?_, ?_⟩
      · rw [strictAnti_fin_iff_succ]
        intro k hk; have hk3 : k < 3 := by omega
        interval_cases k <;> (dsimp [t₄]; omega)
      · intro i; fin_cases i <;> (dsimp [t₄]; omega)
      · rw [Fin.sum_univ_four]; change (n - (3 * m + 12)) + (m + 6) + (m + 4) + (m + 2) = n; omega
    refine ⟨t₄, ht₄, ?_⟩
    rw [compoundCurlingNumber_rastaGraph_of_four ht₄, Fin.prod_univ_four]
    change n ^ 2 < 4 * ((n - (3 * m + 12)) * (m + 6) * (m + 4) * (m + 2))
    have ha_ge : m + 8 ≤ n - (3 * m + 12) := by omega
    have hsq_le : n ^ 2 ≤ (4 * m + 23) ^ 2 := Nat.pow_le_pow_left hn_bounds.2 2
    have hprod_ge : (m + 8) * (m + 6) * (m + 4) * (m + 2) ≤
        (n - (3 * m + 12)) * (m + 6) * (m + 4) * (m + 2) := by gcongr
    have hf1 : 4 * m + 23 < 2 * (m + 8) * (m + 2) := by nlinarith
    have hf2 : 4 * m + 23 < 2 * (m + 6) * (m + 4) := by nlinarith
    have hpoly : (4 * m + 23) ^ 2 < 4 * ((m + 8) * (m + 6) * (m + 4) * (m + 2)) :=
      calc
        (4 * m + 23) ^ 2 = (4 * m + 23) * (4 * m + 23) := sq _
        _ < (2 * (m + 8) * (m + 2)) * (2 * (m + 6) * (m + 4)) := Nat.mul_lt_mul'' hf1 hf2
        _ = 4 * ((m + 8) * (m + 6) * (m + 4) * (m + 2)) := by ring
    omega

/-- Sharp global maximization theorem for Rasta graphs (`14 ≤ n`): there exists a length `l* ≥ 4`
and an `l*`-term summand tuple `t*` of `n` maximizing `compoundCurlingNumber (rastaGraph t)` over
all defined summand tuples of `n`, and strictly exceeding `compoundCurlingNumber (rastaGraph t)` for
every `2`-term and `3`-term summand tuple of `n`. -/
theorem exists_max_rasta_compoundCurlingNumber_ge_four {n : ℕ} (hn : 14 ≤ n) :
    ∃ lStar ≥ 4, ∃ tStar : Fin lStar → ℕ,
      IsSummandTuple n lStar tStar ∧
      (∀ (l : ℕ) (t : Fin l → ℕ), IsSummandTuple n l t →
        compoundCurlingNumber (rastaGraph t) ≤ compoundCurlingNumber (rastaGraph tStar)) ∧
      (∀ (l : ℕ) (t : Fin l → ℕ), (l = 2 ∨ l = 3) → IsSummandTuple n l t →
        compoundCurlingNumber (rastaGraph t) < compoundCurlingNumber (rastaGraph tStar)) := by
  classical
  obtain ⟨t₄, ht₄, ht₄_gt⟩ := exists_four_term_sq_lt hn
  let S := (finite_isSummandTuple n).toFinset
  have hne : S.Nonempty := ⟨⟨4, t₄⟩, (Set.Finite.mem_toFinset _).mpr ht₄⟩
  obtain ⟨⟨lStar, tStar⟩, hmem, hmax⟩ :=
    Finset.exists_max_image S (fun p ↦ compoundCurlingNumber (rastaGraph p.2)) hne
  have htStar : IsSummandTuple n lStar tStar := (Set.Finite.mem_toFinset _).mp hmem
  have hmax_all : ∀ (l : ℕ) (t : Fin l → ℕ), IsSummandTuple n l t →
      compoundCurlingNumber (rastaGraph t) ≤ compoundCurlingNumber (rastaGraph tStar) :=
    fun l t ht ↦ hmax ⟨l, t⟩ ((Set.Finite.mem_toFinset _).mpr ht)
  have ht₄_le := hmax_all 4 t₄ ht₄
  have hstrict : ∀ (l : ℕ) (t : Fin l → ℕ), (l = 2 ∨ l = 3) → IsSummandTuple n l t →
      compoundCurlingNumber (rastaGraph t) < compoundCurlingNumber (rastaGraph tStar) := by
    intro l t hl23 ht
    have hle := compoundCurlingNumber_rastaGraph_two_three_four_mul_le_sq ht hl23
    omega
  have hlStar_ge4 : 4 ≤ lStar := by
    have hl2 := htStar.1; by_contra hlt4
    exact Nat.lt_irrefl _ (hstrict lStar tStar (by omega) htStar)
  exact ⟨lStar, hlStar_ge4, tStar, htStar, hmax_all, hstrict⟩

/-- Over arbitrary (non-maximal) summand tuples at `n = 15`, `(13, 2)` has
`compoundCurlingNumber = 26`, which is strictly smaller than `50` on `(6, 5, 4)` (and every 3-term
summand tuple of `15` has `compoundCurlingNumber ≥ 36`). -/
theorem counterexample_nonmaximal_three_min_15 :
    IsSummandTuple 15 2 ![13, 2] ∧
    IsSummandTuple 15 3 ![6, 5, 4] ∧
    compoundCurlingNumber (rastaGraph ![13, 2]) = 26 ∧
    compoundCurlingNumber (rastaGraph ![6, 5, 4]) = 50 ∧
    (∀ t : Fin 3 → ℕ, IsSummandTuple 15 3 t → 36 ≤ compoundCurlingNumber (rastaGraph t)) := by
  have ht2 : IsSummandTuple 15 2 ![13, 2] := ⟨by decide, by decide, by decide, by decide⟩
  have ht3 : IsSummandTuple 15 3 ![6, 5, 4] := ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨ht2, ht3, ?_, ?_, ?_⟩
  · rw [compoundCurlingNumber_rastaGraph_of_two ht2]; decide
  · rw [compoundCurlingNumber_rastaGraph_of_three ht3]; decide
  · intro t ht
    rw [compoundCurlingNumber_rastaGraph_of_three ht]
    have hsum : t 0 + t 1 + t 2 = 15 := by simpa [Fin.sum_univ_three] using ht.2.2.2
    have h01 := ht.2.1 (by decide : (0 : Fin 3) < 1)
    have h12 := ht.2.1 (by decide : (1 : Fin 3) < 2)
    have ht2' := ht.2.2.1 2
    rcases (show t 1 = 3 ∨ t 1 = 4 ∨ t 1 = 5 ∨ t 1 = 6 by omega) with h | h | h | h <;>
      (have h02 : t 0 + t 2 = 15 - t 1 := by omega) <;> rw [h02, h] <;> decide

private theorem exp_bound_ge_five :
    ∀ l ≥ 5, (l + 2) ^ 2 ≤ 4 * (l + 3) * 2 ^ (l - 4) := by
  intro l hl
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 5 := ⟨l - 5, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have ih' : (m + 7) ^ 2 ≤ 4 * (m + 8) * 2 ^ (m + 1) := by simpa using ih (by omega)
    rw [show m + 1 + 5 - 4 = (m + 1) + 1 by omega, Nat.pow_succ]
    calc
      (m + 1 + 5 + 2) ^ 2 ≤ 2 * (m + 7) ^ 2 := by nlinarith
      _ ≤ 2 * (4 * (m + 8) * 2 ^ (m + 1)) := Nat.mul_le_mul_left 2 ih'
      _ ≤ 4 * (m + 1 + 5 + 3) * (2 ^ (m + 1) * 2) := by
        have hpos : 0 ≤ 2 ^ (m + 1) := Nat.zero_le _; nlinarith

private theorem prod_erase_two_ge {n l : ℕ} {t : Fin l → ℕ} (ht : IsSummandTuple n l t)
    (hl5 : 5 ≤ l) (k : Fin l) (hk3 : 3 ≤ k.val) :
    t ⟨1, by omega⟩ * t ⟨2, by omega⟩ * 2 ^ (l - 4) ≤
      ∏ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase k, t j := by
  classical
  let i₀ : Fin l := ⟨0, by omega⟩
  let i₁ : Fin l := ⟨1, by omega⟩
  let i₂ : Fin l := ⟨2, by omega⟩
  let S₁ := (Finset.univ.erase i₀).erase k
  have hk_mem0 : k ∈ Finset.univ.erase i₀ := by simp [i₀, Fin.ext_iff]; omega
  have hi₁_mem : i₁ ∈ S₁ := by simp [S₁, i₀, i₁, Fin.ext_iff]; omega
  let S₂ := S₁.erase i₁
  have hi₂_mem : i₂ ∈ S₂ := by simp [S₂, S₁, i₀, i₁, i₂, Fin.ext_iff]; omega
  let S₃ := S₂.erase i₂
  have hcard_S₃ : S₃.card = l - 4 := by
    simp only [S₃, S₂, S₁, Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem hi₁_mem,
      Finset.card_erase_of_mem hk_mem0, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hprod_S₃ : 2 ^ (l - 4) ≤ ∏ j ∈ S₃, t j := by
    rw [← hcard_S₃, ← Finset.prod_const]
    exact Finset.prod_le_prod fun j _ ↦ by have := ht.2.2.1 j; omega
  rw [← Finset.mul_prod_erase S₁ t hi₁_mem, ← Finset.mul_prod_erase S₂ t hi₂_mem, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hprod_S₃

private theorem compoundCurlingNumber_rastaGraph_ge_of_five_le {n l : ℕ} {t : Fin l → ℕ}
    (ht : IsSummandTuple n l t) (hl5 : 5 ≤ l) :
    (t ⟨2, by omega⟩ + 4) * (t ⟨2, by omega⟩) ^ 2 * 2 ^ (l - 4) ≤
      compoundCurlingNumber (rastaGraph t) := by
  classical
  let i₀ : Fin l := ⟨0, by omega⟩
  let i₁ : Fin l := ⟨1, by omega⟩
  let i₂ : Fin l := ⟨2, by omega⟩
  have h01 : t i₁ < t i₀ := ht.2.1 (Fin.mk_lt_mk.mpr (by decide))
  have h12 : t i₂ < t i₁ := ht.2.1 (Fin.mk_lt_mk.mpr (by decide))
  have h2sq : (t i₂) ^ 2 ≤ t i₁ * t i₂ := by nlinarith
  by_cases hcol : ∃ (k : Fin l) (hklt : k.val + 1 < l),
      3 ≤ k.val ∧ t i₁ = t ⟨k.val - 1, by omega⟩ + t ⟨k.val + 1, hklt⟩
  · obtain ⟨k, hklt, hk3, hkeq⟩ := hcol
    rw [compoundCurlingNumber_rastaGraph_of_collision ht (by omega) hk3 hklt hkeq]
    have htk : 2 ≤ t k := by have := ht.2.2.1 k; omega
    have h1 : t i₂ + 4 ≤ t i₀ + t k := by omega
    have hp := prod_erase_two_ge ht hl5 k hk3
    calc
      (t i₂ + 4) * (t i₂) ^ 2 * 2 ^ (l - 4)
        ≤ (t i₀ + t k) * (t i₁ * t i₂ * 2 ^ (l - 4)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2sq)
      _ ≤ (t i₀ + t k) * ∏ j ∈ (Finset.univ.erase i₀).erase k, t j := Nat.mul_le_mul_left _ hp
  · push Not at hcol
    rw [compoundCurlingNumber_rastaGraph_of_no_collision ht (by omega)
      (fun k hk3 hklt ↦ hcol k hklt hk3)]
    let k : Fin l := ⟨3, by omega⟩
    have hk_mem0 : k ∈ Finset.univ.erase i₀ := by simp [k, i₀, Fin.ext_iff]
    rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) t hk_mem0, ← Nat.mul_assoc]
    have htk : 2 ≤ t k := by have := ht.2.2.1 k; omega
    have h1 : t i₂ + 4 ≤ t i₀ * t k := by nlinarith
    have hp := prod_erase_two_ge ht hl5 k le_rfl
    calc
      (t i₂ + 4) * (t i₂) ^ 2 * 2 ^ (l - 4)
        ≤ (t i₀ * t k) * (t i₁ * t i₂ * 2 ^ (l - 4)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2sq)
      _ ≤ (t i₀ * t k) * ∏ j ∈ (Finset.univ.erase i₀).erase k, t j := Nat.mul_le_mul_left _ hp

/-- Sharp minimum theorem for maximal summand tuples (`9 ≤ n`): for every `l ≠ 3`, if `t₃` is a
maximal 3-term summand tuple of `n` and `t_l` is a maximal `l`-term summand tuple of `n`, then
`compoundCurlingNumber (rastaGraph t₃) < compoundCurlingNumber (rastaGraph tl)`. -/
theorem compoundCurlingNumber_rastaGraph_three_lt_of_isMaximalSummandTuple
    {n l : ℕ} {t₃ : Fin 3 → ℕ} {tl : Fin l → ℕ} (hn : 9 ≤ n) (hl_ne : l ≠ 3)
    (ht₃ : IsMaximalSummandTuple n 3 t₃) (htl : IsMaximalSummandTuple n l tl) :
    compoundCurlingNumber (rastaGraph t₃) < compoundCurlingNumber (rastaGraph tl) := by
  have hl2 : 2 ≤ l := htl.1.1
  rcases (show l = 2 ∨ l = 4 ∨ 5 ≤ l by omega) with rfl | rfl | hl5
  · have ht₃_eq := (isMaximalSummandTuple_three_iff hn t₃).mp ht₃
    have htl_eq := (isMaximalSummandTuple_two_iff (by omega) tl).mp htl
    rw [compoundCurlingNumber_rastaGraph_of_three ht₃.1,
      compoundCurlingNumber_rastaGraph_of_two htl.1, ht₃_eq, htl_eq]
    simp only [maxSummandTupleThree, Matrix.cons_val_zero, Matrix.cons_val_one]
    change (n / 3 + n % 3 / 2) * (n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1)) <
      (n / 2 + 1) * ((n - 1) / 2)
    set m := n / 6; set r := n % 6
    have hr : r < 6 := Nat.mod_lt n (by decide)
    have hnm : n = 6 * m + r := (Nat.div_add_mod n 6).symm
    interval_cases r
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [show n / 3 + n % 3 / 2 = 2 * k + 4 by omega,
        show n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1) = 4 * k + 8 by omega,
        show n / 2 + 1 = 3 * k + 7 by omega, show (n - 1) / 2 = 3 * k + 5 by omega]; nlinarith
    · have hm : 2 ≤ m := by omega
      rw [show n / 3 + n % 3 / 2 = 2 * m by omega,
        show n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1) = 4 * m + 1 by omega,
        show n / 2 + 1 = 3 * m + 1 by omega, show (n - 1) / 2 = 3 * m by omega]; nlinarith
    · have hm : 2 ≤ m := by omega
      rw [show n / 3 + n % 3 / 2 = 2 * m + 1 by omega,
        show n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1) = 4 * m + 1 by omega,
        show n / 2 + 1 = 3 * m + 2 by omega, show (n - 1) / 2 = 3 * m by omega]; nlinarith
    · have hm : 1 ≤ m := by omega
      rw [show n / 3 + n % 3 / 2 = 2 * m + 1 by omega,
        show n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1) = 4 * m + 2 by omega,
        show n / 2 + 1 = 3 * m + 2 by omega, show (n - 1) / 2 = 3 * m + 1 by omega]; nlinarith
    · have hm : 1 ≤ m := by omega
      rw [show n / 3 + n % 3 / 2 = 2 * m + 1 by omega,
        show n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1) = 4 * m + 3 by omega,
        show n / 2 + 1 = 3 * m + 3 by omega, show (n - 1) / 2 = 3 * m + 1 by omega]; nlinarith
    · have hm : 1 ≤ m := by omega
      rw [show n / 3 + n % 3 / 2 = 2 * m + 2 by omega,
        show n / 3 + 1 + (n % 3 + 1) / 2 + (n / 3 - 1) = 4 * m + 3 by omega,
        show n / 2 + 1 = 3 * m + 3 by omega, show (n - 1) / 2 = 3 * m + 2 by omega]; nlinarith
  · have hn14 : 14 ≤ n := htl.1.lower_bound
    obtain ⟨t₄, ht₄, ht₄_gt⟩ := exists_four_term_sq_lt hn14
    have hprod_le : ∏ i, t₄ i ≤ ∏ i, tl i := htl.2 t₄ ht₄
    rw [← compoundCurlingNumber_rastaGraph_of_four ht₄,
      ← compoundCurlingNumber_rastaGraph_of_four htl.1] at hprod_le
    have ht₃_le := compoundCurlingNumber_rastaGraph_two_three_four_mul_le_sq ht₃.1 (Or.inr rfl)
    omega
  · let i₀ : Fin l := ⟨0, by omega⟩
    let i₁ : Fin l := ⟨1, by omega⟩
    let i₂ : Fin l := ⟨2, by omega⟩
    have ht₂_ge : l - 1 ≤ tl i₂ := by
      have h := htl.1.entry_ge i₂; change l + 1 - 2 ≤ tl i₂ at h; omega
    have hg0 : tl i₀ ≤ tl i₁ + 2 := htl.gap_le_two i₀ (by dsimp [i₀]; omega)
    have hg1 : tl i₁ ≤ tl i₂ + 2 := htl.gap_le_two i₁ (by dsimp [i₁]; omega)
    have hn_lt : n < (l + 2) * tl i₂ := by
      have hbound_j : ∀ j : Fin l, tl j ≤
          if j = i₀ then tl i₂ + 4 else if j = i₁ then tl i₂ + 2 else tl i₂ := by
        intro j; split_ifs with hj0 hj1
        · subst hj0; omega
        · subst hj1; omega
        · have hj2 : 2 ≤ j.val := by
            have hne0 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hne1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            omega
          rcases eq_or_lt_of_le hj2 with heq | hlt
          · rw [show j = i₂ from Fin.ext heq.symm]
          · exact le_of_lt (htl.1.2.1 (show i₂ < j from hlt))
      have hsum_le : n ≤ ∑ j : Fin l,
          (if j = i₀ then tl i₂ + 4 else if j = i₁ then tl i₂ + 2 else tl i₂) := by
        rw [← htl.1.2.2.2]; exact Finset.sum_le_sum fun j _ ↦ hbound_j j
      have hi₁_ne : i₁ ≠ i₀ := by simp [i₁, i₀, Fin.ext_iff]
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem] at hsum_le
      have hrest :
          ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
            (if j = i₀ then tl i₂ + 4 else if j = i₁ then tl i₂ + 2 else tl i₂) =
          (l - 2) * tl i₂ := by
        have hcongr :
            ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
              (if j = i₀ then tl i₂ + 4 else if j = i₁ then tl i₂ + 2 else tl i₂) =
            ∑ _j ∈ (Finset.univ.erase i₀).erase i₁, tl i₂ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hj0, hj1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hi₁_mem,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, show l - 1 - 1 = l - 2 by omega]
      rw [hrest] at hsum_le
      simp only [↓reduceIte, hi₁_ne] at hsum_le
      obtain ⟨u, hu⟩ : ∃ u, l = u + 5 := ⟨l - 5, by omega⟩
      rw [show l - 2 = u + 3 by omega] at hsum_le
      rw [show l - 1 = u + 4 by omega] at ht₂_ge
      rw [hu]; nlinarith
    have ht₃_le := compoundCurlingNumber_rastaGraph_two_three_four_mul_le_sq ht₃.1 (Or.inr rfl)
    have htl_ge := compoundCurlingNumber_rastaGraph_ge_of_five_le htl.1 hl5
    have hexp := exp_bound_ge_five l hl5
    have hsq_lt : n ^ 2 < ((l + 2) * tl i₂) ^ 2 := Nat.pow_lt_pow_left hn_lt (by decide)
    have hchain : ((l + 2) * tl i₂) ^ 2 ≤ 4 * compoundCurlingNumber (rastaGraph tl) := by
      calc
        ((l + 2) * tl i₂) ^ 2 = (l + 2) ^ 2 * (tl i₂) ^ 2 := by ring
        _ ≤ (4 * (l + 3) * 2 ^ (l - 4)) * (tl i₂) ^ 2 := Nat.mul_le_mul_right _ hexp
        _ ≤ (4 * (tl i₂ + 4) * 2 ^ (l - 4)) * (tl i₂) ^ 2 := by
            have hl3 : l + 3 ≤ tl i₂ + 4 := by omega
            gcongr
        _ = 4 * ((tl i₂ + 4) * (tl i₂) ^ 2 * 2 ^ (l - 4)) := by ring
        _ ≤ 4 * compoundCurlingNumber (rastaGraph tl) := Nat.mul_le_mul_left 4 htl_ge
    omega

end Papers.arxiv_1506_00813
