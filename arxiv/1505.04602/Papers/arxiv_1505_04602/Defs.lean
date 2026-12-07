module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen,
"An introduction to coding sequences of graphs", arXiv:1505.04602 (2015-05-18),
https://arxiv.org/abs/1505.04602v4. Copyright © 2015 Shamik Ghosh, Raibatak Sen Gupta, and M. K.
Sen.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coding Sequences of Simple Graphs: Core Definitions and Incidence Bridge

Foundational definitions and structural lemmas for Shamik Ghosh, Raibatak Sen Gupta, and
M. K. Sen, *An introduction to coding sequences of graphs* (`arXiv:1505.04602v4`), formalized
in Lean 4 under standard Lean axioms.

Given an $n$-vertex simple undirected graph $G = (V, E)$ and a vertex labeling $l : V \simeq
\{0, \ldots, n - 1\}$, assigning $f(v) = 10^{l(v)}$ produces distinct decimal edge differences
$f^*(uv) = |10^{l(u)} - 10^{l(w)}|$ whose $9$-digits encode binary vectors $f^\#(e) \in
\mathbb{Z}_2^{n - 1}$ satisfying the consecutive $1$'s property. Sorting edge differences yields
$\sigma(G, n)$ and the corresponding coding sequence $\beta(G, n)$; minimizing $\sigma(G, n)$
lexicographically yields the isomorphism-complete graph code $\beta_c(G, n)$. A linear incidence
map $\Phi : \mathbb{Z}_2^{n - 1} \to \mathbb{Z}_2^n$ bridges consecutive-$1$ vectors with two-ones
vertex incidence columns over $\mathbb{Z}_2$.

## Main declarations

* `Papers.arxiv_1505_04602.vertexLabel`, `Papers.arxiv_1505_04602.edgeDiff`,
  `Papers.arxiv_1505_04602.pow_ten_sub_inj`, `Papers.arxiv_1505_04602.edgeDiff_injOn_offDiag`:
  power-of-$10$ vertex labels $f(v) = 10^{l(v)}$, absolute edge differences $f^*(e)$, decimal
  digit expansion, and off-diagonal injectivity.
* `Papers.arxiv_1505_04602.edgeCodeVec`, `Papers.arxiv_1505_04602.sigmaSeq`,
  `Papers.arxiv_1505_04602.codingSeq`, `Papers.arxiv_1505_04602.codingFinset`,
  `Papers.arxiv_1505_04602.codingSet`, `Papers.arxiv_1505_04602.IsCodingSequence`:
  binary edge coding vectors $f^\#(e) \in \mathbb{Z}_2^{n - 1}$ and graph coding sequences.
* `Papers.arxiv_1505_04602.canonicalSigma`, `Papers.arxiv_1505_04602.canonicalCode`,
  `Papers.arxiv_1505_04602.canonicalCodeFinset`,
  `Papers.arxiv_1505_04602.nonempty_iso_iff_canonicalCode_eq`:
  lexicographically minimal canonical code $\beta_c(G, n)$ and its completeness as a graph
  isomorphism invariant.
* `Papers.arxiv_1505_04602.pawGraphLeft`, `Papers.arxiv_1505_04602.pawGraphRight`:
  the $4$-vertex paw graph labelings and canonical code computation from Example 1.
* `Papers.arxiv_1505_04602.HasConsecutiveOnes`, `Papers.arxiv_1505_04602.consecutiveOnesSet`,
  `Papers.arxiv_1505_04602.consecutiveOnesFinset`, `Papers.arxiv_1505_04602.pairCodeVec`,
  `Papers.arxiv_1505_04602.offDiagPairCodeEquiv`,
  `Papers.arxiv_1505_04602.card_consecutiveOnesFinset`:
  the consecutive $1$'s set $C(n - 1)$ of cardinality $\binom{n}{2}$.
* `Papers.arxiv_1505_04602.graphOfCode`, `Papers.arxiv_1505_04602.tildeGraph`,
  `Papers.arxiv_1505_04602.IsReduced`, `Papers.arxiv_1505_04602.CorrespondsToDiff`:
  unique $n$-vertex graph $G(S)$ and non-isolated subgraph $\tilde{G}(S)$ realized by $S \subseteq
  C(n - 1)$, reduced subsets over $\mathbb{Z}_2$, and the difference relation $p \sim_n |10^x -
  10^y|$.
* `Papers.arxiv_1505_04602.toIncidenceVec`,
  `Papers.arxiv_1505_04602.sum_eq_zero_iff_forall_even_degree_graphOfCode`:
  injective $\mathbb{Z}_2$-linear incidence map sending each pair vector to its two-endpoint
  indicator and characterizing zero vector sums by even vertex degrees.

## Source correspondence

* Section 2, Definition 1 (`code_sg_lncs.tex`, lines 184–192): `vertexLabel`, `edgeDiff`,
  `edgeCodeVec`, `sigmaSeq`, `codingSeq`, `codingFinset`, `codingSet`, `IsCodingSequence`,
  `canonicalSigma`, `canonicalCode`, `nonempty_iso_iff_canonicalCode_eq`.
* Section 2, Example 1 (`code_sg_lncs.tex`, lines 194–200): `pawGraphLeft`, `pawGraphRight`,
  `sigmaSeq_pawGraphLeft_refl`, `codingSeq_pawGraphLeft_refl`, `canonicalSigma_pawGraphLeft`,
  `canonicalCode_pawGraphLeft`.
* Section 2, Remark 1 (`code_sg_lncs.tex`, lines 209–211): `toIncidenceVec`,
  `toIncidenceVec_injective`, `toIncidenceVec_pairCodeVec`, `range_toIncidenceVec`,
  `mem_consecutiveOnesSet_iff_card_support_toIncidenceVec`,
  `sum_eq_zero_iff_forall_even_degree_graphOfCode`.
* Section 2, Definition 2 (`code_sg_lncs.tex`, lines 216–223) and linear-independence discussion
  (line 226): `HasConsecutiveOnes`, `consecutiveOnesSet`, `consecutiveOnesFinset`,
  `card_consecutiveOnesFinset`, `graphOfCode`, `existsUnique_graph_codingSet_eq`,
  `eq_top_iff_codingFinset_eq`, `codingFinset_compl`, `tildeGraph`,
  `linearIndependent_finset_zmod2_iff`.
* Section 2, Definition 3 (`code_sg_lncs.tex`, lines 259–261): `IsReduced`.
* Section 3, edge-difference correspondence notation (`code_sg_lncs.tex`, line 447):
  `CorrespondsToDiff`.
-/

public section

namespace Papers.arxiv_1505_04602

/-! ### Power-of-10 vertex labeling, edge differences, and decimal digits -/

section VertexAndEdgeDiff

variable {V : Type*} {n : ℕ}

/-- Power-of-$10$ vertex label $f(v) = 10^{l(v)}$ associated with $l : V \simeq \mathrm{Fin}\,n$. -/
@[expose] def vertexLabel (l : V ≃ Fin n) (v : V) : ℕ := 10 ^ (l v : ℕ)

/-- Definitional unfolding of `vertexLabel`. -/
theorem vertexLabel_def (l : V ≃ Fin n) : vertexLabel l = fun v ↦ 10 ^ (l v : ℕ) := rfl

@[grind =]
theorem vertexLabel_apply (l : V ≃ Fin n) (v : V) : vertexLabel l v = 10 ^ (l v : ℕ) := rfl

/-- Every power-of-$10$ vertex label is strictly positive. -/
theorem vertexLabel_pos (l : V ≃ Fin n) (v : V) : 0 < vertexLabel l v := Nat.pow_pos (by norm_num)

/-- The power-of-$10$ vertex labeling $v \mapsto 10^{l(v)}$ is injective. -/
theorem vertexLabel_injective (l : V ≃ Fin n) : Function.Injective (vertexLabel l) :=
  fun _ _ h ↦ l.injective (Fin.ext (Nat.pow_right_injective (by norm_num : 2 ≤ 10) h))

/-- Absolute power-of-$10$ difference $f^*(uv) = |10^{l(u)} - 10^{l(w)}|$ on `Sym2 V`. -/
@[expose] def edgeDiff (l : V ≃ Fin n) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u w ↦ Int.natAbs ((10 : ℤ) ^ (l u : ℕ) - (10 : ℤ) ^ (l w : ℕ)),
    fun u w ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e

/-- Definitional unfolding of `edgeDiff`. -/
theorem edgeDiff_def (l : V ≃ Fin n) (e : Sym2 V) :
    edgeDiff l e = Sym2.lift ⟨fun u w ↦ Int.natAbs ((10 : ℤ) ^ (l u : ℕ) - (10 : ℤ) ^ (l w : ℕ)),
      fun u w ↦ by dsimp only; rw [← Int.natAbs_neg, neg_sub]⟩ e := rfl

@[simp, grind =]
theorem edgeDiff_mk (l : V ≃ Fin n) (u w : V) :
    edgeDiff l s(u, w) = Int.natAbs ((10 : ℤ) ^ (l u : ℕ) - (10 : ℤ) ^ (l w : ℕ)) :=
  Sym2.lift_mk _ u w

/-- Natural-number expression for `edgeDiff`: $|10^a - 10^b| = 10^{\max(a,b)} - 10^{\min(a,b)}$. -/
theorem edgeDiff_mk_eq_max_sub_min (l : V ≃ Fin n) (u w : V) :
    edgeDiff l s(u, w) = 10 ^ max (l u : ℕ) (l w : ℕ) - 10 ^ min (l u : ℕ) (l w : ℕ) := by
  rw [edgeDiff_mk]
  rcases le_total (l u : ℕ) (l w : ℕ) with h | h
  · have hsub : ((10 ^ (l w : ℕ) - 10 ^ (l u : ℕ) : ℕ) : ℤ) =
        (10 : ℤ) ^ (l w : ℕ) - (10 : ℤ) ^ (l u : ℕ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) h)]; simp
    rw [max_eq_right h, min_eq_left h, ← Int.natAbs_neg, neg_sub, ← hsub, Int.natAbs_natCast]
  · have hsub : ((10 ^ (l u : ℕ) - 10 ^ (l w : ℕ) : ℕ) : ℤ) =
        (10 : ℤ) ^ (l u : ℕ) - (10 : ℤ) ^ (l w : ℕ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) h)]; simp
    rw [max_eq_left h, min_eq_right h, ← hsub, Int.natAbs_natCast]

/-- Diagonal pairs have zero `edgeDiff`. -/
@[grind =] theorem edgeDiff_self (l : V ≃ Fin n) (u : V) : edgeDiff l s(u, u) = 0 := by
  rw [edgeDiff_mk, sub_self, Int.natAbs_zero]

/-- `edgeDiff l e` vanishes if and only if `e` is a diagonal pair. -/
theorem edgeDiff_eq_zero_iff (l : V ≃ Fin n) {e : Sym2 V} : edgeDiff l e = 0 ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [Sym2.mk_isDiag_iff, edgeDiff_mk, Int.natAbs_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ vertexLabel_injective l (by exact_mod_cast h), fun h ↦ h ▸ rfl⟩

@[simp] theorem edgeDiff_pos_iff (l : V ≃ Fin n) {e : Sym2 V} : 0 < edgeDiff l e ↔ ¬ e.IsDiag := by
  rw [Nat.pos_iff_ne_zero, ne_eq, edgeDiff_eq_zero_iff]

/-- Decimal expansion of $10^i - 10^j$ for $j < i$ as $9 \sum_{d = j}^{i - 1} 10^d$. -/
theorem pow_ten_sub_eq_nine_mul_sum {i j : ℕ} (hji : j < i) :
    10 ^ i - 10 ^ j = 9 * ∑ d ∈ Finset.Ico j i, 10 ^ d := by
  induction i with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hji) with rfl | hjk
    · have hico : Finset.Ico j (j + 1) = {j} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.sum_singleton, pow_succ]; omega
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt hjk), mul_add, ← ih hjk, pow_succ]
      have := Nat.pow_le_pow_right (by norm_num : 0 < 10) (Nat.le_of_lt hjk)
      omega

/-- The $d$-th base-$10$ digit of $10^i - 10^j$ (for $j < i$) is $9$ when $j \le d < i$ and $0$
otherwise. -/
theorem pow_ten_sub_div_pow_mod_ten {i j : ℕ} (hji : j < i) (d : ℕ) :
    ((10 ^ i - 10 ^ j) / 10 ^ d) % 10 = if j ≤ d ∧ d < i then 9 else 0 := by
  have hd_pos : 0 < 10 ^ d := by positivity
  split_ifs with h
  · rcases h with ⟨hjd, hdi⟩
    set r := i - d - 1; have hi_eq : i = d + 1 + r := by omega
    have := Nat.one_le_pow r 10 (by norm_num)
    have := Nat.pow_le_pow_right (by norm_num : 0 < 10) hjd
    have := Nat.one_le_pow j 10 (by norm_num)
    let q := 10 * (10 ^ r - 1) + 9
    have h1 : 10 ^ i = (q + 1) * 10 ^ d := by
      rw [hi_eq, pow_add, pow_add, pow_one]
      have hq1 : q + 1 = 10 * 10 ^ r := by omega
      rw [hq1]; ring
    have hdecomp : 10 ^ i - 10 ^ j = (10 ^ d - 10 ^ j) + q * 10 ^ d := by
      rw [h1, add_mul, one_mul]; omega
    rw [hdecomp, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt (by omega), zero_add]; omega
  · push Not at h; rcases lt_or_ge d j with hdj | hjd
    · set r₁ := i - d - 1; set r₂ := j - d - 1
      have hj_eq : j = d + 1 + r₂ := by omega
      have hi_eq : i = d + 1 + r₁ := by omega
      have hfactor : 10 ^ i - 10 ^ j = (10 * (10 ^ r₁ - 10 ^ r₂)) * 10 ^ d := by
        rw [hi_eq, hj_eq, pow_add, pow_add, pow_add, pow_add, pow_one]
        calc 10 ^ d * 10 * 10 ^ r₁ - 10 ^ d * 10 * 10 ^ r₂
            = 10 ^ d * 10 * (10 ^ r₁ - 10 ^ r₂) := (Nat.mul_sub_left_distrib _ _ _).symm
          _ = (10 * (10 ^ r₁ - 10 ^ r₂)) * 10 ^ d := by ring
      rw [hfactor, Nat.mul_div_cancel _ hd_pos]; omega
    · have := Nat.one_le_pow j 10 (by norm_num)
      have := Nat.pow_le_pow_right (by norm_num : 0 < 10) (h hjd)
      rw [Nat.div_eq_of_lt (by omega)]

/-- A difference of two powers of $10$ uniquely determines both exponents when $j < i$. -/
theorem pow_ten_sub_inj {i₁ j₁ i₂ j₂ : ℕ} (h₁ : j₁ < i₁) (h₂ : j₂ < i₂)
    (heq : 10 ^ i₁ - 10 ^ j₁ = 10 ^ i₂ - 10 ^ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hdig : ∀ d : ℕ, (j₁ ≤ d ∧ d < i₁) ↔ (j₂ ≤ d ∧ d < i₂) := fun d ↦ by
    have hd := congrArg (fun x ↦ (x / 10 ^ d) % 10) heq
    rw [pow_ten_sub_div_pow_mod_ten h₁ d, pow_ten_sub_div_pow_mod_ten h₂ d] at hd
    constructor <;> intro hc <;> by_contra hc' <;> split_ifs at hd
  have := ((hdig j₁).mp ⟨le_rfl, h₁⟩).1; have := ((hdig j₂).mpr ⟨le_rfl, h₂⟩).1
  have := ((hdig (i₁ - 1)).mp ⟨by omega, by omega⟩).2
  have := ((hdig (i₂ - 1)).mpr ⟨by omega, by omega⟩).2; omega

/-- `edgeDiff l` is injective on non-diagonal unordered pairs. -/
theorem edgeDiff_injOn_offDiag (l : V ≃ Fin n) :
    Set.InjOn (edgeDiff l) {e : Sym2 V | ¬ e.IsDiag} := by
  intro e₁ he₁ e₂ he₂ heq
  induction e₁ using Sym2.ind with
  | _ u₁ w₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ w₂ =>
      simp only [Set.mem_ofPred, Sym2.mk_isDiag_iff] at he₁ he₂
      have hlu₁ : (l u₁ : ℕ) ≠ (l w₁ : ℕ) := fun h ↦ he₁ (l.injective (Fin.ext h))
      have hlu₂ : (l u₂ : ℕ) ≠ (l w₂ : ℕ) := fun h ↦ he₂ (l.injective (Fin.ext h))
      rw [edgeDiff_mk_eq_max_sub_min, edgeDiff_mk_eq_max_sub_min] at heq
      obtain ⟨hmax, hmin⟩ := pow_ten_sub_inj (by omega) (by omega) heq
      rw [Sym2.eq_iff]
      have hpair : ((l u₁ : ℕ) = (l u₂ : ℕ) ∧ (l w₁ : ℕ) = (l w₂ : ℕ)) ∨
          ((l u₁ : ℕ) = (l w₂ : ℕ) ∧ (l w₁ : ℕ) = (l u₂ : ℕ)) := by omega
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨l.injective (Fin.ext ha), l.injective (Fin.ext hb)⟩
      · exact Or.inr ⟨l.injective (Fin.ext ha), l.injective (Fin.ext hb)⟩

/-- `edgeDiff l` is injective on the edge set of any simple graph `G`. -/
theorem edgeDiff_injOn_edgeSet (G : SimpleGraph V) (l : V ≃ Fin n) :
    Set.InjOn (edgeDiff l) G.edgeSet :=
  (edgeDiff_injOn_offDiag l).mono fun _ he ↦ G.not_isDiag_of_mem_edgeSet he

end VertexAndEdgeDiff

/-! ### Binary edge coding vectors, coding sequences, and canonical graph codes -/

section CodingSequences

private def natOfCodeVec (n : ℕ) (v : Fin (n - 1) → ZMod 2) : ℕ :=
  9 * ∑ t : Fin (n - 1), (v t).val * 10 ^ (n - 2 - (t : ℕ))

/-- Binary edge coding map $f^\# : \mathrm{Sym2}\,V \to \mathbb{Z}_2^{n - 1}$, whose $t$-th
coordinate ($0 \le t < n - 1$, corresponding to $i = t + 1$ from the left) is $1$ if the
$(n - 1 - t)$-th decimal digit from the right of `edgeDiff l e` is $9$, and $0$ otherwise. -/
@[expose] def edgeCodeVec {V : Type*} {n : ℕ} (l : V ≃ Fin n) (e : Sym2 V) : Fin (n - 1) → ZMod 2 :=
  fun t : Fin (n - 1) ↦ if (edgeDiff l e / 10 ^ (n - 2 - (t : ℕ))) % 10 = 9 then 1 else 0

/-- Definitional unfolding of `edgeCodeVec`. -/
theorem edgeCodeVec_def {V : Type*} {n : ℕ} (l : V ≃ Fin n) (e : Sym2 V) :
    edgeCodeVec l e =
      fun t : Fin (n - 1) ↦ if (edgeDiff l e / 10 ^ (n - 2 - (t : ℕ))) % 10 = 9 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem edgeCodeVec_mk {V : Type*} {n : ℕ} (l : V ≃ Fin n) (u w : V) (t : Fin (n - 1)) :
    edgeCodeVec l s(u, w) t =
      if min (l u : ℕ) (l w : ℕ) ≤ n - 2 - (t : ℕ) ∧
          n - 2 - (t : ℕ) < max (l u : ℕ) (l w : ℕ) then 1 else 0 := by
  rw [edgeCodeVec_def, edgeDiff_mk_eq_max_sub_min]; dsimp only
  rcases eq_or_ne (l u : ℕ) (l w : ℕ) with heq | hne
  · rw [heq, min_self, max_self, tsub_self, Nat.zero_div, Nat.zero_mod]
    have hfalse : ¬ ((l w : ℕ) ≤ n - 2 - (t : ℕ) ∧ n - 2 - (t : ℕ) < (l w : ℕ)) := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
      ite_eq_right_iff.mpr fun h ↦ (hfalse h).elim]
  · rw [pow_ten_sub_div_pow_mod_ten (by omega)]
    split_ifs <;> first | rfl | contradiction

@[simp]
theorem edgeCodeVec_self {V : Type*} {n : ℕ} (l : V ≃ Fin n) (u : V) :
    edgeCodeVec l s(u, u) = 0 := by ext t; simp

/-- Reconstructs `edgeDiff l s(u, w)` from the decimal weights of `edgeCodeVec l s(u, w)`. -/
theorem edgeDiff_eq_nine_mul_sum_edgeCodeVec {V : Type*} {n : ℕ} (l : V ≃ Fin n) (u w : V) :
    edgeDiff l s(u, w) =
      9 * ∑ t : Fin (n - 1), (edgeCodeVec l s(u, w) t).val * 10 ^ (n - 2 - (t : ℕ)) := by
  rcases eq_or_ne (l u : ℕ) (l w : ℕ) with heq | hne
  · obtain rfl : u = w := l.injective (Fin.ext heq); simp
  · have hlt : min (l u : ℕ) (l w : ℕ) < max (l u : ℕ) (l w : ℕ) := by omega
    have hmax_lt : max (l u : ℕ) (l w : ℕ) < n := max_lt (l u).isLt (l w).isLt
    rw [edgeDiff_mk_eq_max_sub_min, pow_ten_sub_eq_nine_mul_sum hlt]
    congr 1; symm
    have hbij : ∑ t : Fin (n - 1),
        (edgeCodeVec l s(u, w) t).val * 10 ^ (n - 2 - (t : ℕ)) =
        ∑ d ∈ Finset.range (n - 1),
          (if min (l u : ℕ) (l w : ℕ) ≤ d ∧ d < max (l u : ℕ) (l w : ℕ) then 10 ^ d else 0) := by
      refine Finset.sum_bij (fun (t : Fin (n - 1)) _ ↦ n - 2 - (t : ℕ)) ?_ ?_ ?_ ?_
      · intro t _; rw [Finset.mem_range]; have := t.isLt; omega
      · intro t₁ _ t₂ _ h; ext; have := t₁.isLt; have := t₂.isLt; omega
      · intro d hd; rw [Finset.mem_range] at hd
        exact ⟨⟨n - 2 - d, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro t _; rw [edgeCodeVec_mk]; split_ifs
        · exact one_mul (10 ^ (n - 2 - (t : ℕ)))
        · exact zero_mul (10 ^ (n - 2 - (t : ℕ)))
    rw [hbij, ← Finset.sum_filter]; congr 1; ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

/-- `Sym2`-form of `edgeDiff_eq_nine_mul_sum_edgeCodeVec`. -/
theorem edgeDiff_eq_nine_mul_sum_edgeCodeVec_sym2 {V : Type*} {n : ℕ} (l : V ≃ Fin n)
    (e : Sym2 V) :
    edgeDiff l e =
      9 * ∑ t : Fin (n - 1), (edgeCodeVec l e t).val * 10 ^ (n - 2 - (t : ℕ)) :=
  Sym2.ind (edgeDiff_eq_nine_mul_sum_edgeCodeVec l) e

/-- `edgeCodeVec l` is injective on non-diagonal unordered pairs. -/
theorem edgeCodeVec_injOn_offDiag {V : Type*} {n : ℕ} (l : V ≃ Fin n) :
    Set.InjOn (edgeCodeVec l) {e : Sym2 V | ¬ e.IsDiag} := by
  intro e₁ he₁ e₂ he₂ heq
  apply edgeDiff_injOn_offDiag l he₁ he₂
  rw [edgeDiff_eq_nine_mul_sum_edgeCodeVec_sym2, edgeDiff_eq_nine_mul_sum_edgeCodeVec_sym2, heq]

/-- `edgeCodeVec l` is injective on the edge set of any simple graph `G`. -/
theorem edgeCodeVec_injOn_edgeSet {V : Type*} {n : ℕ} (G : SimpleGraph V) (l : V ≃ Fin n) :
    Set.InjOn (edgeCodeVec l) G.edgeSet :=
  (edgeCodeVec_injOn_offDiag l).mono fun _ he ↦ G.not_isDiag_of_mem_edgeSet he

private lemma sum_digits_lt_pow_ten :
    ∀ (m : ℕ) (a : Fin m → ℕ), (∀ t, a t < 10) →
      ∑ t : Fin m, a t * 10 ^ (m - 1 - (t : ℕ)) < 10 ^ m
  | 0, _, _ => by simp
  | m + 1, a, ha => by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, add_tsub_cancel_right, tsub_zero]
    have htail : ∑ i : Fin m, a i.succ * 10 ^ (m - (i.succ : ℕ)) =
        ∑ i : Fin m, a i.succ * 10 ^ (m - 1 - (i : ℕ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ]; congr 2; omega
    rw [htail, pow_succ]
    have := sum_digits_lt_pow_ten m (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
    have := Nat.mul_le_mul_right (10 ^ m) (Nat.le_of_lt_succ (ha 0))
    omega

private lemma sum_digits_lt_iff_ofFn_lt :
    ∀ (m : ℕ) (a b : Fin m → ℕ), (∀ t, a t < 10) → (∀ t, b t < 10) →
      (∑ t : Fin m, a t * 10 ^ (m - 1 - (t : ℕ)) <
          ∑ t : Fin m, b t * 10 ^ (m - 1 - (t : ℕ)) ↔
        List.ofFn a < List.ofFn b)
  | 0, _, _, _, _ => by simp
  | m + 1, a, b, ha, hb => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.val_zero, add_tsub_cancel_right, tsub_zero]
    have htail (c : Fin (m + 1) → ℕ) : ∑ i : Fin m, c i.succ * 10 ^ (m - (i.succ : ℕ)) =
        ∑ i : Fin m, c i.succ * 10 ^ (m - 1 - (i : ℕ)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_succ]; congr 2; omega
    rw [htail a, htail b]
    have hba := sum_digits_lt_pow_ten m (fun i ↦ a i.succ) (fun i ↦ ha i.succ)
    have hbb := sum_digits_lt_pow_ten m (fun i ↦ b i.succ) (fun i ↦ hb i.succ)
    have ih := sum_digits_lt_iff_ofFn_lt m (fun i ↦ a i.succ) (fun i ↦ b i.succ)
      (fun i ↦ ha i.succ) (fun i ↦ hb i.succ)
    change _ ↔ List.Lex (· < ·) _ _
    rcases lt_trichotomy (a 0) (b 0) with hlt | heq | hgt
    · have hle : (a 0 + 1) * 10 ^ m ≤ b 0 * 10 ^ m := Nat.mul_le_mul_right _ hlt
      refine iff_of_true ?_ (List.Lex.rel hlt)
      calc a 0 * 10 ^ m + ∑ i : Fin m, a i.succ * 10 ^ (m - 1 - (i : ℕ))
          < a 0 * 10 ^ m + 10 ^ m := by omega
        _ = (a 0 + 1) * 10 ^ m := by ring
        _ ≤ b 0 * 10 ^ m + ∑ i : Fin m, b i.succ * 10 ^ (m - 1 - (i : ℕ)) :=
            le_trans hle (Nat.le_add_right _ _)
    · rw [heq, add_lt_add_iff_left, ih]
      exact ⟨List.Lex.cons, fun h ↦ by
        cases h with
        | rel h' => exact (lt_irrefl _ h').elim
        | cons h' => exact h'⟩
    · have hle : (b 0 + 1) * 10 ^ m ≤ a 0 * 10 ^ m := Nat.mul_le_mul_right _ hgt
      have hgt_sum : b 0 * 10 ^ m + ∑ i : Fin m, b i.succ * 10 ^ (m - 1 - (i : ℕ)) <
          a 0 * 10 ^ m + ∑ i : Fin m, a i.succ * 10 ^ (m - 1 - (i : ℕ)) := by
        calc b 0 * 10 ^ m + ∑ i : Fin m, b i.succ * 10 ^ (m - 1 - (i : ℕ))
            < b 0 * 10 ^ m + 10 ^ m := by omega
          _ = (b 0 + 1) * 10 ^ m := by ring
          _ ≤ a 0 * 10 ^ m + ∑ i : Fin m, a i.succ * 10 ^ (m - 1 - (i : ℕ)) :=
              le_trans hle (Nat.le_add_right _ _)
      refine iff_of_false (by omega) fun h ↦ ?_
      have := List.head_le_of_lt h; omega

/-- Ordering edge differences coincides with lexicographic ordering of the binary coordinate lists
of `edgeCodeVec`. -/
theorem edgeDiff_lt_iff_ofFn_edgeCodeVec_lt {V W : Type*} {n : ℕ} (l₁ : V ≃ Fin n)
    (l₂ : W ≃ Fin n) (e₁ : Sym2 V) (e₂ : Sym2 W) :
    edgeDiff l₁ e₁ < edgeDiff l₂ e₂ ↔
      List.ofFn (fun t ↦ (edgeCodeVec l₁ e₁ t).val) <
        List.ofFn (fun t ↦ (edgeCodeVec l₂ e₂ t).val) := by
  rw [edgeDiff_eq_nine_mul_sum_edgeCodeVec_sym2 l₁ e₁,
    edgeDiff_eq_nine_mul_sum_edgeCodeVec_sym2 l₂ e₂, Nat.mul_lt_mul_left (by norm_num : 0 < 9)]
  have hsub : ∀ t : Fin (n - 1), n - 2 - (t : ℕ) = n - 1 - 1 - (t : ℕ) := fun _ ↦ by omega
  simp_rw [hsub]
  exact sum_digits_lt_iff_ofFn_lt (n - 1) _ _
    (fun _ ↦ lt_trans (ZMod.val_lt _) (by norm_num))
    (fun _ ↦ lt_trans (ZMod.val_lt _) (by norm_num))

/-- Sorted list $\sigma(G, n)$ of edge differences $\{f^*(e) \mid e \in E\}$ in increasing order. -/
noncomputable def sigmaSeq {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (l : V ≃ Fin n) : List ℕ := by
  classical exact (G.edgeFinset.image (edgeDiff l)).sort (· ≤ ·)

/-- Characterization of `sigmaSeq G l` when `Fintype G.edgeSet` is available. -/
theorem sigmaSeq_eq_sort_image_edgeFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] (l : V ≃ Fin n) :
    sigmaSeq G l = (G.edgeFinset.image (edgeDiff l)).sort (· ≤ ·) := by
  classical dsimp [sigmaSeq]; congr 3; exact Subsingleton.elim _ _

/-- Coding sequence $\beta(G, n)$ of $G$ with respect to vertex labeling $l$. -/
noncomputable def codingSeq {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (l : V ≃ Fin n) : List (Fin (n - 1) → ZMod 2) :=
  (sigmaSeq G l).map
    (fun x (t : Fin (n - 1)) ↦ if (x / 10 ^ (n - 2 - (t : ℕ))) % 10 = 9 then 1 else 0)

/-- Definitional characterization of `codingSeq` via `sigmaSeq`. -/
theorem codingSeq_def {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V] (l : V ≃ Fin n) :
    codingSeq G l = (sigmaSeq G l).map
      (fun x (t : Fin (n - 1)) ↦ if (x / 10 ^ (n - 2 - (t : ℕ))) % 10 = 9 then 1 else 0) := by
  rfl

/-- Unordered finite set of edge coding vectors $\{f^\#(e) \mid e \in E\}$ of a finite graph $G$. -/
noncomputable def codingFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (l : V ≃ Fin n) : Finset (Fin (n - 1) → ZMod 2) := by
  classical exact G.edgeFinset.image (edgeCodeVec l)

/-- Set of edge coding vectors $\{f^\#(e) \mid e \in E\}$ of a graph $G$. -/
@[expose] def codingSet {V : Type*} {n : ℕ} (G : SimpleGraph V) (l : V ≃ Fin n) :
    Set (Fin (n - 1) → ZMod 2) := edgeCodeVec l '' G.edgeSet

/-- Definitional unfolding of `codingSet`. -/
theorem codingSet_def {V : Type*} {n : ℕ} (G : SimpleGraph V) (l : V ≃ Fin n) :
    codingSet G l = edgeCodeVec l '' G.edgeSet := rfl

@[simp, grind =] theorem mem_codingSet {V : Type*} {n : ℕ} {G : SimpleGraph V} {l : V ≃ Fin n}
    {v : Fin (n - 1) → ZMod 2} : v ∈ codingSet G l ↔ ∃ e ∈ G.edgeSet, edgeCodeVec l e = v := Iff.rfl

@[simp, norm_cast] theorem coe_codingFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (l : V ≃ Fin n) : (codingFinset G l : Set (Fin (n - 1) → ZMod 2)) = codingSet G l := by
  classical
  change ((G.edgeFinset.image (edgeCodeVec l) : Finset _) : Set _) = edgeCodeVec l '' G.edgeSet
  rw [Finset.coe_image, G.coe_edgeFinset]

@[simp, grind =] theorem mem_codingFinset {V : Type*} {n : ℕ} {G : SimpleGraph V} [Fintype V]
    {l : V ≃ Fin n} {v : Fin (n - 1) → ZMod 2} :
    v ∈ codingFinset G l ↔ ∃ e ∈ G.edgeSet, edgeCodeVec l e = v := by
  rw [← Finset.mem_coe, coe_codingFinset, mem_codingSet]

@[simp] theorem mem_sigmaSeq {V : Type*} {n : ℕ} {G : SimpleGraph V} [Fintype V] {l : V ≃ Fin n}
    {x : ℕ} : x ∈ sigmaSeq G l ↔ ∃ e ∈ G.edgeSet, edgeDiff l e = x := by
  classical
  change x ∈ (G.edgeFinset.image (edgeDiff l)).sort (· ≤ ·) ↔ ∃ e ∈ G.edgeSet, edgeDiff l e = x
  simp

/-- Converting `codingSeq G l` to a `Finset` yields `codingFinset G l`. -/
@[simp] theorem codingSeq_toFinset_eq_codingFinset {V : Type*} {n : ℕ} (G : SimpleGraph V)
    [Fintype V] (l : V ≃ Fin n) : (codingSeq G l).toFinset = codingFinset G l := by
  ext v; simp only [codingSeq, List.mem_toFinset, List.mem_map, mem_sigmaSeq, mem_codingFinset]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩; exact ⟨edgeDiff l e, ⟨e, he, rfl⟩, rfl⟩

/-- The length of `sigmaSeq G l` equals the number of edges of `G`. -/
theorem length_sigmaSeq {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (l : V ≃ Fin n) : (sigmaSeq G l).length = G.edgeFinset.card := by
  rw [sigmaSeq_eq_sort_image_edgeFinset, Finset.length_sort, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂; rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
  exact edgeDiff_injOn_edgeSet G l he₁ he₂

/-- The length of `codingSeq G l` equals the number of edges of `G`. -/
theorem length_codingSeq {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (l : V ≃ Fin n) : (codingSeq G l).length = G.edgeFinset.card := by
  rw [codingSeq, List.length_map, length_sigmaSeq]

/-- The cardinality of `codingFinset G l` equals the number of edges of `G`. -/
theorem card_codingFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (l : V ≃ Fin n) : (codingFinset G l).card = G.edgeFinset.card := by
  classical
  have hfin : codingFinset G l = G.edgeFinset.image (edgeCodeVec l) := by
    dsimp [codingFinset]; congr 2; exact Subsingleton.elim _ _
  rw [hfin, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂; rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he₁ he₂
  exact edgeCodeVec_injOn_edgeSet G l he₁ he₂

/-- Predicate stating that `B` is the unordered coding sequence $\beta(G, n)$ of $G$. -/
def IsCodingSequence {V : Type*} (G : SimpleGraph V) [Fintype V] (n : ℕ)
    (B : Finset (Fin (n - 1) → ZMod 2)) : Prop := ∃ l : V ≃ Fin n, codingFinset G l = B

/-- Definitional unfolding of `IsCodingSequence`. -/
theorem isCodingSequence_def {V : Type*} (G : SimpleGraph V) [Fintype V] (n : ℕ)
    (B : Finset (Fin (n - 1) → ZMod 2)) :
    IsCodingSequence G n B ↔ ∃ l : V ≃ Fin n, codingFinset G l = B := Iff.rfl

@[grind =] theorem isCodingSequence_iff {V : Type*} {G : SimpleGraph V} [Fintype V] {n : ℕ}
    {B : Finset (Fin (n - 1) → ZMod 2)} :
    IsCodingSequence G n B ↔ ∃ l : V ≃ Fin n, codingFinset G l = B := Iff.rfl

/-- Every `codingFinset G l` satisfies `IsCodingSequence G n`. -/
theorem codingFinset_isCodingSequence {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (l : V ≃ Fin n) : IsCodingSequence G n (codingFinset G l) := ⟨l, rfl⟩

private lemma map_eq_self_of_forall_mem {α : Type*} {f : α → α} :
    ∀ {L : List α}, (∀ x ∈ L, f x = x) → L.map f = L
  | [], _ => rfl
  | a :: _, h => by
    rw [List.map_cons, h a List.mem_cons_self,
      map_eq_self_of_forall_mem fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private lemma map_natOfCodeVec_codingSeq {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (l : V ≃ Fin n) :
    (codingSeq G l).map (natOfCodeVec n) = sigmaSeq G l := by
  rw [codingSeq, List.map_map]
  refine map_eq_self_of_forall_mem fun x hx ↦ ?_
  rcases mem_sigmaSeq.mp hx with ⟨e, _, rfl⟩
  exact (edgeDiff_eq_nine_mul_sum_edgeCodeVec_sym2 l e).symm

/-- Two labelings (possibly on different graphs of order $n$) yield equal difference sequences
$\sigma$ if and only if they yield equal coding sequences $\beta$. -/
theorem sigmaSeq_eq_iff_codingSeq_eq {V W : Type*} {n : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype V] [Fintype W] {l₁ : V ≃ Fin n} {l₂ : W ≃ Fin n} :
    sigmaSeq G l₁ = sigmaSeq H l₂ ↔ codingSeq G l₁ = codingSeq H l₂ :=
  ⟨fun h ↦ by rw [codingSeq, codingSeq, h],
    fun h ↦ by rw [← map_natOfCodeVec_codingSeq G l₁, ← map_natOfCodeVec_codingSeq H l₂, h]⟩

/-- Canonical difference sequence $\sigma_c(G, n)$: the lexicographically minimum `sigmaSeq G l`
across all vertex labelings $l : V \simeq \mathrm{Fin}\,n$. -/
noncomputable def canonicalSigma {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) : List ℕ := by
  classical
  let u : Finset (V ≃ Fin n) := @Finset.univ (V ≃ Fin n) (@Equiv.instFintype V (Fin n) _ _ _ _)
  exact (u.image (sigmaSeq G)).min' ⟨sigmaSeq G (Fintype.equivOfCardEq (by simp [hcard])),
    Finset.mem_image_of_mem _ (@Finset.mem_univ _ (@Equiv.instFintype V (Fin n) _ _ _ _) _)⟩

/-- There exists a vertex labeling $l : V \simeq \mathrm{Fin}\,n$ realizing `canonicalSigma`. -/
theorem exists_sigmaSeq_eq_canonicalSigma {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) :
    ∃ l : V ≃ Fin n, sigmaSeq G l = canonicalSigma G hcard := by
  classical
  let u : Finset (V ≃ Fin n) := @Finset.univ (V ≃ Fin n) (@Equiv.instFintype V (Fin n) _ _ _ _)
  let s := u.image (sigmaSeq G)
  have hne : s.Nonempty := ⟨sigmaSeq G (Fintype.equivOfCardEq (by simp [hcard])),
    Finset.mem_image_of_mem _ (@Finset.mem_univ _ (@Equiv.instFintype V (Fin n) _ _ _ _) _)⟩
  have heq : canonicalSigma G hcard = s.min' hne := rfl
  rcases Finset.mem_image.mp (heq ▸ Finset.min'_mem s hne) with ⟨l, _, hl⟩; exact ⟨l, hl⟩

/-- `canonicalSigma G hcard` is lexicographically at most `sigmaSeq G l` for every labeling `l`. -/
theorem canonicalSigma_le_sigmaSeq {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) (l : V ≃ Fin n) :
    canonicalSigma G hcard ≤ sigmaSeq G l := by
  classical
  let u : Finset (V ≃ Fin n) := @Finset.univ (V ≃ Fin n) (@Equiv.instFintype V (Fin n) _ _ _ _)
  exact Finset.min'_le (u.image (sigmaSeq G)) _
    (Finset.mem_image_of_mem _ (@Finset.mem_univ _ (@Equiv.instFintype V (Fin n) _ _ _ _) l))

/-- Characterization of `canonicalSigma G hcard` as the minimum of `{sigmaSeq G l}`. -/
theorem canonicalSigma_eq_iff {V : Type*} {n : ℕ} {G : SimpleGraph V} [Fintype V]
    {hcard : Fintype.card V = n} {L : List ℕ} :
    canonicalSigma G hcard = L ↔
      (∃ l : V ≃ Fin n, sigmaSeq G l = L) ∧ ∀ l : V ≃ Fin n, L ≤ sigmaSeq G l := by
  refine ⟨fun h ↦ h ▸ ⟨exists_sigmaSeq_eq_canonicalSigma G hcard,
    canonicalSigma_le_sigmaSeq G hcard⟩, ?_⟩
  rintro ⟨⟨l₀, rfl⟩, hle⟩
  exact le_antisymm (canonicalSigma_le_sigmaSeq G hcard l₀)
    (let ⟨l₁, hl₁⟩ := exists_sigmaSeq_eq_canonicalSigma G hcard; hl₁ ▸ hle l₁)

/-- Canonical code $\beta_c(G, n)$ of an $n$-vertex simple graph $G$. -/
noncomputable def canonicalCode {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) : List (Fin (n - 1) → ZMod 2) :=
  (canonicalSigma G hcard).map
    (fun x (t : Fin (n - 1)) ↦ if (x / 10 ^ (n - 2 - (t : ℕ))) % 10 = 9 then 1 else 0)

/-- Definitional characterization of `canonicalCode` via `canonicalSigma`. -/
theorem canonicalCode_def {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) :
    canonicalCode G hcard = (canonicalSigma G hcard).map
      (fun x (t : Fin (n - 1)) ↦ if (x / 10 ^ (n - 2 - (t : ℕ))) % 10 = 9 then 1 else 0) := by
  rfl

/-- Any vertex labeling achieving `canonicalSigma G hcard` also achieves `canonicalCode G hcard`. -/
theorem codingSeq_eq_canonicalCode_of_sigmaSeq_eq {V : Type*} {n : ℕ} {G : SimpleGraph V}
    [Fintype V] {hcard : Fintype.card V = n} {l : V ≃ Fin n}
    (hl : sigmaSeq G l = canonicalSigma G hcard) :
    codingSeq G l = canonicalCode G hcard := by rw [codingSeq, canonicalCode, hl]

/-- Simultaneous witness labeling achieving both `canonicalSigma` and `canonicalCode`. -/
theorem exists_codingSeq_eq_canonicalCode {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) :
    ∃ l : V ≃ Fin n,
      sigmaSeq G l = canonicalSigma G hcard ∧ codingSeq G l = canonicalCode G hcard :=
  let ⟨l, hl⟩ := exists_sigmaSeq_eq_canonicalSigma G hcard
  ⟨l, hl, codingSeq_eq_canonicalCode_of_sigmaSeq_eq hl⟩

/-- Unordered finite set of vectors appearing in `canonicalCode G hcard`. -/
noncomputable def canonicalCodeFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) : Finset (Fin (n - 1) → ZMod 2) :=
  (canonicalCode G hcard).toFinset

/-- Definitional unfolding of `canonicalCodeFinset`. -/
theorem canonicalCodeFinset_def {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) :
    canonicalCodeFinset G hcard = (canonicalCode G hcard).toFinset := by rfl

/-- `canonicalCodeFinset G hcard` is a coding sequence of `G`. -/
theorem canonicalCodeFinset_isCodingSequence {V : Type*} {n : ℕ} (G : SimpleGraph V) [Fintype V]
    (hcard : Fintype.card V = n) : IsCodingSequence G n (canonicalCodeFinset G hcard) :=
  let ⟨l, _, hcode⟩ := exists_codingSeq_eq_canonicalCode G hcard
  ⟨l, by rw [canonicalCodeFinset, ← hcode, codingSeq_toFinset_eq_codingFinset]⟩

/-- Pulling back a vertex labeling along a graph isomorphism preserves `sigmaSeq`. -/
theorem sigmaSeq_comp_iso {V W : Type*} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (φ : G ≃g H) (l : W ≃ Fin n) :
    sigmaSeq G (φ.toEquiv.trans l) = sigmaSeq H l := by
  classical
  rw [sigmaSeq_eq_sort_image_edgeFinset, sigmaSeq_eq_sort_image_edgeFinset]; congr 1; ext x
  simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sym2.map φ e, ?_, Sym2.ind (fun u w ↦ by simp [edgeDiff_mk]) e⟩
    induction e using Sym2.ind with
    | _ u w => simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢; exact φ.map_rel_iff.mpr he
  · rintro ⟨e, he, rfl⟩
    refine ⟨Sym2.map φ.symm e, ?_, Sym2.ind (fun u w ↦ by simp [edgeDiff_mk]) e⟩
    induction e using Sym2.ind with
    | _ u w =>
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at he ⊢; exact φ.symm.map_rel_iff.mpr he

/-- Pulling back a vertex labeling along a graph isomorphism preserves `codingSeq`. -/
theorem codingSeq_comp_iso {V W : Type*} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (φ : G ≃g H) (l : W ≃ Fin n) :
    codingSeq G (φ.toEquiv.trans l) = codingSeq H l := by
  rw [codingSeq, codingSeq, sigmaSeq_comp_iso φ l]

/-- Isomorphic graphs of order $n$ have equal canonical difference sequences $\sigma_c$. -/
theorem Iso.canonicalSigma_eq {V W : Type*} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (φ : G ≃g H) (hG : Fintype.card V = n) (hH : Fintype.card W = n) :
    canonicalSigma G hG = canonicalSigma H hH := by
  apply le_antisymm
  · obtain ⟨lH, hlH⟩ := exists_sigmaSeq_eq_canonicalSigma H hH
    rw [← hlH, ← sigmaSeq_comp_iso φ lH]; exact canonicalSigma_le_sigmaSeq G hG _
  · obtain ⟨lG, hlG⟩ := exists_sigmaSeq_eq_canonicalSigma G hG
    rw [← hlG, ← sigmaSeq_comp_iso φ.symm lG]; exact canonicalSigma_le_sigmaSeq H hH _

/-- Isomorphic graphs of order $n$ have equal canonical codes $\beta_c$. -/
theorem Iso.canonicalCode_eq {V W : Type*} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] (φ : G ≃g H) (hG : Fintype.card V = n) (hH : Fintype.card W = n) :
    canonicalCode G hG = canonicalCode H hH := by
  rw [canonicalCode, canonicalCode, Iso.canonicalSigma_eq φ hG hH]

/-- Explicit graph isomorphism constructed from labelings with identical `codingSet`. -/
def isoOfCodingSetEq {V W : Type*} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    {lG : V ≃ Fin n} {lH : W ≃ Fin n} (hset : codingSet G lG = codingSet H lH) :
    G ≃g H where
  toEquiv := lG.trans lH.symm
  map_rel_iff' {u v} := by
    have hvec : edgeCodeVec lH s(lH.symm (lG u), lH.symm (lG v)) = edgeCodeVec lG s(u, v) := by
      ext t; simp
    constructor
    · intro hadjH
      have hneW : lH.symm (lG u) ≠ lH.symm (lG v) := H.ne_of_adj hadjH
      have hneV : u ≠ v := fun h ↦ hneW (h ▸ rfl)
      have hmemH : edgeCodeVec lG s(u, v) ∈ codingSet G lG := by
        rw [hset, ← hvec]; exact ⟨s(lH.symm (lG u), lH.symm (lG v)), hadjH, rfl⟩
      rcases hmemH with ⟨e, he, he_eq⟩
      have he_eq' := edgeCodeVec_injOn_offDiag lG (Sym2.mk_isDiag_iff.not.mpr hneV)
        (G.not_isDiag_of_mem_edgeSet he) he_eq.symm
      rwa [← G.mem_edgeSet, he_eq']
    · intro hadjG
      have hneW : lH.symm (lG u) ≠ lH.symm (lG v) := fun h ↦
        G.ne_of_adj hadjG ((lG.trans lH.symm).injective h)
      have hmemG : edgeCodeVec lG s(u, v) ∈ codingSet H lH := hset ▸ ⟨s(u, v), hadjG, rfl⟩
      rcases hmemG with ⟨e, he, he_eq⟩
      have he_eq' := edgeCodeVec_injOn_offDiag lH (Sym2.mk_isDiag_iff.not.mpr hneW)
        (H.not_isDiag_of_mem_edgeSet he) (hvec.trans he_eq.symm)
      change s(lH.symm (lG u), lH.symm (lG v)) ∈ H.edgeSet; rwa [he_eq']

/-- Two $n$-vertex simple graphs are isomorphic if and only if their canonical codes $\beta_c$
are equal. -/
theorem nonempty_iso_iff_canonicalCode_eq {V W : Type*} {n : ℕ} (G : SimpleGraph V)
    (H : SimpleGraph W) [Fintype V] [Fintype W] (hG : Fintype.card V = n)
    (hH : Fintype.card W = n) :
    Nonempty (G ≃g H) ↔ canonicalCode G hG = canonicalCode H hH := by
  refine ⟨fun ⟨φ⟩ ↦ Iso.canonicalCode_eq φ hG hH, fun hcode ↦ ?_⟩
  obtain ⟨lG, _, hlG⟩ := exists_codingSeq_eq_canonicalCode G hG
  obtain ⟨lH, _, hlH⟩ := exists_codingSeq_eq_canonicalCode H hH
  have hfin : codingFinset G lG = codingFinset H lH := by
    rw [← codingSeq_toFinset_eq_codingFinset, ← codingSeq_toFinset_eq_codingFinset, hlG, hlH, hcode]
  exact ⟨isoOfCodingSetEq (by rw [← coe_codingFinset, ← coe_codingFinset, hfin])⟩

/-! ### Example 1: 4-vertex paw graph labelings and canonical code -/

/-- Left vertex labeling of the $4$-vertex paw graph on `Fin 4`, with edges
`{0, 1}`, `{1, 2}`, `{2, 3}`, and `{1, 3}`. -/
@[expose] def pawGraphLeft : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  symm := ⟨fun {u v} ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency on `pawGraphLeft`. -/
scoped instance instDecidableRelPawGraphLeftAdj : DecidableRel pawGraphLeft.Adj :=
  fun u v ↦ by unfold pawGraphLeft; exact inferInstance

/-- Right vertex labeling of the $4$-vertex paw graph on `Fin 4`, with edges
`{0, 1}`, `{1, 2}`, `{0, 2}`, and `{2, 3}`. -/
@[expose] def pawGraphRight : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun {u v} ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency on `pawGraphRight`. -/
scoped instance instDecidableRelPawGraphRightAdj : DecidableRel pawGraphRight.Adj :=
  fun u v ↦ by unfold pawGraphRight; exact inferInstance

/-- Explicit graph isomorphism `pawGraphLeft ≃g pawGraphRight` via order reversal `i ↦ 3 - i`. -/
def pawGraphIso : pawGraphLeft ≃g pawGraphRight where
  toEquiv := Fin.revPerm
  map_rel_iff' {u v} := by revert u v; decide

/-- `pawGraphLeft` and `pawGraphRight` are isomorphic. -/
theorem nonempty_pawGraphLeft_iso_pawGraphRight : Nonempty (pawGraphLeft ≃g pawGraphRight) :=
  ⟨pawGraphIso⟩

private lemma edgeFinset_pawGraphLeft :
    pawGraphLeft.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(1, 3)} := by
  ext e; induction e using Sym2.ind with
  | _ u w => rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; revert u w; decide

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insNat x ys

private def insSortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insNat x (insSortNat xs)

private lemma insNat_perm (x : ℕ) : ∀ L : List ℕ, (insNat x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
    dsimp [insNat]; split_ifs; exacts [List.Perm.refl _,
      ((insNat_perm x ys).cons y).trans (List.Perm.swap x y ys)]

private lemma insSortNat_perm : ∀ L : List ℕ, (insSortNat L).Perm L
  | [] => List.Perm.refl _
  | x :: xs => (insNat_perm x (insSortNat xs)).trans ((insSortNat_perm xs).cons x)

private lemma insNat_pairwise {x : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → (insNat x L).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    rw [List.pairwise_cons] at h; dsimp [insNat]; split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hzy; exacts [hxy, le_trans hxy (h.1 z hzy)],
        List.pairwise_cons.mpr h⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, insNat_pairwise h.2⟩
      rcases List.mem_cons.mp ((insNat_perm x ys).mem_iff.mp hz) with rfl | hzy
      · omega
      · exact h.1 z hzy

private lemma insSortNat_pairwise : ∀ L : List ℕ, (insSortNat L).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | _ :: xs => insNat_pairwise (insSortNat_pairwise xs)

private lemma sigmaSeq_pawGraphLeft_eq_insSortNat (l : Fin 4 ≃ Fin 4) :
    sigmaSeq pawGraphLeft l =
      insSortNat [10 ^ max (l 0 : ℕ) (l 1 : ℕ) - 10 ^ min (l 0 : ℕ) (l 1 : ℕ),
        10 ^ max (l 1 : ℕ) (l 2 : ℕ) - 10 ^ min (l 1 : ℕ) (l 2 : ℕ),
        10 ^ max (l 2 : ℕ) (l 3 : ℕ) - 10 ^ min (l 2 : ℕ) (l 3 : ℕ),
        10 ^ max (l 1 : ℕ) (l 3 : ℕ) - 10 ^ min (l 1 : ℕ) (l 3 : ℕ)] := by
  have hnodup_edges : ([s(0, 1), s(1, 2), s(2, 3), s(1, 3)] : List (Sym2 (Fin 4))).Nodup := by
    decide
  have hinj : ∀ e₁ ∈ ([s(0, 1), s(1, 2), s(2, 3), s(1, 3)] : List (Sym2 (Fin 4))),
      ∀ e₂ ∈ ([s(0, 1), s(1, 2), s(2, 3), s(1, 3)] : List (Sym2 (Fin 4))),
      edgeDiff l e₁ = edgeDiff l e₂ → e₁ = e₂ := fun e₁ he₁ e₂ he₂ ↦
    edgeDiff_injOn_offDiag l (by revert e₁ he₁; decide) (by revert e₂ he₂; decide)
  let raw := ([s(0, 1), s(1, 2), s(2, 3), s(1, 3)] : List (Sym2 (Fin 4))).map (edgeDiff l)
  have hraw : [10 ^ max (l 0 : ℕ) (l 1 : ℕ) - 10 ^ min (l 0 : ℕ) (l 1 : ℕ),
      10 ^ max (l 1 : ℕ) (l 2 : ℕ) - 10 ^ min (l 1 : ℕ) (l 2 : ℕ),
      10 ^ max (l 2 : ℕ) (l 3 : ℕ) - 10 ^ min (l 2 : ℕ) (l 3 : ℕ),
      10 ^ max (l 1 : ℕ) (l 3 : ℕ) - 10 ^ min (l 1 : ℕ) (l 3 : ℕ)] = raw := by
    simp only [raw, List.map_cons, List.map_nil, edgeDiff_mk_eq_max_sub_min]
  rw [hraw]
  have hnodup_is := (insSortNat_perm raw).nodup_iff.mpr (hnodup_edges.map_on hinj)
  have htoFinset : (insSortNat raw).toFinset = pawGraphLeft.edgeFinset.image (edgeDiff l) := by
    rw [edgeFinset_pawGraphLeft]; ext x; rw [List.mem_toFinset, (insSortNat_perm raw).mem_iff]
    simp [raw]
  rw [sigmaSeq_eq_sort_image_edgeFinset, ← htoFinset]
  exact (List.toFinset_sort (r := (· ≤ ·)) hnodup_is).mpr (insSortNat_pairwise raw)

private lemma paw_insSortNat_not_lt : ∀ a₀ a₁ a₂ a₃ : Fin 4,
    a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
    ¬ List.Lex (· < ·)
      (insSortNat [10 ^ max (a₀ : ℕ) (a₁ : ℕ) - 10 ^ min (a₀ : ℕ) (a₁ : ℕ),
        10 ^ max (a₁ : ℕ) (a₂ : ℕ) - 10 ^ min (a₁ : ℕ) (a₂ : ℕ),
        10 ^ max (a₂ : ℕ) (a₃ : ℕ) - 10 ^ min (a₂ : ℕ) (a₃ : ℕ),
        10 ^ max (a₁ : ℕ) (a₃ : ℕ) - 10 ^ min (a₁ : ℕ) (a₃ : ℕ)]) [9, 90, 99, 900] := by decide

/-- Under the identity labeling on `Fin 4`, `pawGraphLeft` has difference sequence
`[9, 90, 900, 990]`. -/
theorem sigmaSeq_pawGraphLeft_refl :
    sigmaSeq pawGraphLeft (Equiv.refl (Fin 4)) = [9, 90, 900, 990] := by
  rw [sigmaSeq_pawGraphLeft_eq_insSortNat]; rfl

/-- Under the identity labeling on `Fin 4`, `pawGraphLeft` has coding sequence
`[![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0]]`. -/
theorem codingSeq_pawGraphLeft_refl :
    codingSeq pawGraphLeft (Equiv.refl (Fin 4)) =
      [![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0]] := by
  rw [codingSeq, sigmaSeq_pawGraphLeft_refl]; decide

/-- Under the identity labeling on `Fin 4`, `pawGraphRight` has difference sequence
`[9, 90, 99, 900]`. -/
theorem sigmaSeq_pawGraphRight_refl :
    sigmaSeq pawGraphRight (Equiv.refl (Fin 4)) = [9, 90, 99, 900] := by
  rw [← sigmaSeq_comp_iso pawGraphIso, Equiv.trans_refl, sigmaSeq_pawGraphLeft_eq_insSortNat]; rfl

/-- Canonical difference sequence $\sigma_c$ of the $4$-vertex paw graph is `[9, 90, 99, 900]`. -/
theorem canonicalSigma_pawGraphLeft :
    canonicalSigma pawGraphLeft (Fintype.card_fin 4) = [9, 90, 99, 900] := by
  rw [canonicalSigma_eq_iff]
  refine ⟨⟨pawGraphIso.toEquiv, ?_⟩, fun l ↦ ?_⟩
  · rw [← Equiv.trans_refl pawGraphIso.toEquiv, sigmaSeq_comp_iso pawGraphIso,
      sigmaSeq_pawGraphRight_refl]
  · rw [sigmaSeq_pawGraphLeft_eq_insSortNat]
    have hne : ∀ i j : Fin 4, i ≠ j → l i ≠ l j := fun _ _ hij h ↦ hij (l.injective h)
    by_contra hlt; rw [not_le] at hlt
    exact paw_insSortNat_not_lt (l 0) (l 1) (l 2) (l 3)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 0 3 (by decide))
      (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide)) hlt

/-- Canonical code $\beta_c$ of the $4$-vertex paw graph is
`[![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0]]`. -/
theorem canonicalCode_pawGraphLeft :
    canonicalCode pawGraphLeft (Fintype.card_fin 4) =
      [![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0]] := by
  rw [canonicalCode, canonicalSigma_pawGraphLeft]; decide

end CodingSequences

/-! ### Consecutive 1's property, $C(n - 1)$, $G(S)$, $\tilde{G}(S)$, `IsReduced`, and $\sim_n$ -/

section ConsecutiveOnesAndGraphs

/-- A vector $v \in \mathbb{Z}_2^d$ satisfies the *consecutive $1$'s property* if it is nonzero and
its $1$-entries form an order-convex block of coordinates. -/
@[expose] def HasConsecutiveOnes {d : ℕ} (v : Fin d → ZMod 2) : Prop :=
  v ≠ 0 ∧ ∀ i j k : Fin d, i ≤ j → j ≤ k → v i = 1 → v k = 1 → v j = 1

/-- Definitional unfolding of `HasConsecutiveOnes`. -/
theorem hasConsecutiveOnes_def {d : ℕ} (v : Fin d → ZMod 2) :
    HasConsecutiveOnes v ↔
      v ≠ 0 ∧ ∀ i j k : Fin d, i ≤ j → j ≤ k → v i = 1 → v k = 1 → v j = 1 := Iff.rfl

/-- Decidable instance for `HasConsecutiveOnes`. -/
scoped instance instDecidableHasConsecutiveOnes {d : ℕ} (v : Fin d → ZMod 2) :
    Decidable (HasConsecutiveOnes v) := by
  unfold HasConsecutiveOnes
  infer_instance

@[simp]
theorem not_hasConsecutiveOnes_zero (d : ℕ) : ¬ HasConsecutiveOnes (0 : Fin d → ZMod 2) :=
  fun h ↦ h.1 rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- Interval characterization of `HasConsecutiveOnes`: $v$ has consecutive $1$'s iff it is the
indicator of a nonempty closed coordinate interval $[a, b] \subseteq \mathrm{Fin}\,d$. -/
theorem hasConsecutiveOnes_iff_exists_interval {d : ℕ} {v : Fin d → ZMod 2} :
    HasConsecutiveOnes v ↔
      ∃ a b : Fin d, a ≤ b ∧ ∀ t : Fin d, v t = if a ≤ t ∧ t ≤ b then 1 else 0 := by
  constructor
  · rintro ⟨hne, hconv⟩
    have hex : ∃ t : Fin d, v t = 1 := by
      by_contra hall; push Not at hall; apply hne; ext t
      exact (zmod2_eq_zero_or_one (v t)).resolve_right (hall t)
    let s : Finset (Fin d) := Finset.univ.filter (fun t ↦ v t = 1)
    have hs : s.Nonempty := let ⟨t, ht⟩ := hex; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
    refine ⟨s.min' hs, s.max' hs, Finset.min'_le s _ (Finset.max'_mem s hs), fun t ↦ ?_⟩
    have hmin_one := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hmax_one := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    split_ifs with ht
    · exact hconv _ _ _ ht.1 ht.2 hmin_one hmax_one
    · refine (zmod2_eq_zero_or_one (v t)).resolve_right fun h1 ↦ ?_
      have hmem : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1⟩
      exact ht ⟨Finset.min'_le s t hmem, Finset.le_max' s t hmem⟩
  · rintro ⟨a, b, hab, hv⟩
    refine ⟨fun h0 ↦ ?_, fun i j k hij hjk hi hk ↦ ?_⟩
    · have ha : v a = 1 := by rw [hv a, ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, hab⟩).elim]
      rw [h0, Pi.zero_apply] at ha; exact zero_ne_one ha
    · rw [hv i] at hi; rw [hv k] at hk; rw [hv j]
      have hai : a ≤ i := by
        by_contra hc
        rw [ite_eq_right_iff.mpr fun h ↦ (hc h.1).elim] at hi; exact zero_ne_one hi
      have hkb : k ≤ b := by
        by_contra hc
        rw [ite_eq_right_iff.mpr fun h ↦ (hc h.2).elim] at hk; exact zero_ne_one hk
      exact ite_eq_left_iff.mpr fun hc ↦ (hc ⟨le_trans hai hij, le_trans hjk hkb⟩).elim

/-- Set $C(d) \subseteq \mathbb{Z}_2^d$ of vectors satisfying the consecutive $1$'s property. -/
@[expose] def consecutiveOnesSet (d : ℕ) : Set (Fin d → ZMod 2) := {v | HasConsecutiveOnes v}

/-- Definitional unfolding of `consecutiveOnesSet`. -/
theorem consecutiveOnesSet_def (d : ℕ) : consecutiveOnesSet d = {v | HasConsecutiveOnes v} := rfl

@[simp, grind =] theorem mem_consecutiveOnesSet {d : ℕ} {v : Fin d → ZMod 2} :
    v ∈ consecutiveOnesSet d ↔ HasConsecutiveOnes v := Iff.rfl

/-- Finite set $C(d) \subseteq \mathbb{Z}_2^d$ of vectors satisfying `HasConsecutiveOnes`. -/
@[expose] def consecutiveOnesFinset (d : ℕ) : Finset (Fin d → ZMod 2) :=
  Finset.univ.filter HasConsecutiveOnes

/-- Definitional unfolding of `consecutiveOnesFinset`. -/
theorem consecutiveOnesFinset_def (d : ℕ) :
    consecutiveOnesFinset d = Finset.univ.filter HasConsecutiveOnes := rfl

@[simp, grind =] theorem mem_consecutiveOnesFinset {d : ℕ} {v : Fin d → ZMod 2} :
    v ∈ consecutiveOnesFinset d ↔ HasConsecutiveOnes v := by simp [consecutiveOnesFinset]

@[simp, norm_cast] theorem coe_consecutiveOnesFinset (d : ℕ) :
    (consecutiveOnesFinset d : Set (Fin d → ZMod 2)) = consecutiveOnesSet d := by ext v; simp

/-- Binary coding vector in $\mathbb{Z}_2^{n - 1}$ associated with $(i, j)$ in $\mathrm{Fin}\,n$. -/
@[expose] def pairCodeVec (n : ℕ) (i j : Fin n) : Fin (n - 1) → ZMod 2 :=
  edgeCodeVec (Equiv.refl (Fin n)) s(i, j)

/-- Definitional unfolding of `pairCodeVec`. -/
theorem pairCodeVec_def (n : ℕ) (i j : Fin n) :
    pairCodeVec n i j = edgeCodeVec (Equiv.refl (Fin n)) s(i, j) := rfl

@[simp, grind =] theorem pairCodeVec_apply (n : ℕ) (i j : Fin n) (t : Fin (n - 1)) :
    pairCodeVec n i j t = if min (i : ℕ) (j : ℕ) ≤ n - 2 - (t : ℕ) ∧
        n - 2 - (t : ℕ) < max (i : ℕ) (j : ℕ) then 1 else 0 := by
  rw [pairCodeVec_def, edgeCodeVec_mk]; rfl

/-- Symmetry of `pairCodeVec` in its two vertex indices. -/
theorem pairCodeVec_comm (n : ℕ) (i j : Fin n) : pairCodeVec n i j = pairCodeVec n j i := by
  rw [pairCodeVec_def, pairCodeVec_def, Sym2.eq_swap]

@[simp] theorem pairCodeVec_self_eq_zero (n : ℕ) (i : Fin n) : pairCodeVec n i i = 0 := by
  rw [pairCodeVec_def, edgeCodeVec_self]

/-- Relating `edgeCodeVec l s(u, w)` directly to `pairCodeVec n (l u) (l w)`. -/
theorem edgeCodeVec_mk_eq_pairCodeVec {V : Type*} {n : ℕ} (l : V ≃ Fin n) (u w : V) :
    edgeCodeVec l s(u, w) = pairCodeVec n (l u) (l w) := by
  ext t; rw [edgeCodeVec_mk, pairCodeVec_apply]

/-- For distinct $i \ne j$ in $\mathrm{Fin}\,n$, `pairCodeVec n i j` belongs to $C(n - 1)$. -/
theorem pairCodeVec_mem_consecutiveOnesSet {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pairCodeVec n i j ∈ consecutiveOnesSet (n - 1) := by
  rw [mem_consecutiveOnesSet, hasConsecutiveOnes_iff_exists_interval]
  have hlt : min (i : ℕ) (j : ℕ) < max (i : ℕ) (j : ℕ) := by
    have : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h); omega
  have hmax : max (i : ℕ) (j : ℕ) < n := max_lt i.isLt j.isLt
  let a : Fin (n - 1) := ⟨n - 1 - max (i : ℕ) (j : ℕ), by omega⟩
  let b : Fin (n - 1) := ⟨n - 2 - min (i : ℕ) (j : ℕ), by omega⟩
  refine ⟨a, b, by change n - 1 - _ ≤ n - 2 - _; omega, fun t ↦ ?_⟩
  rw [pairCodeVec_apply]
  have hiff : (min (i : ℕ) (j : ℕ) ≤ n - 2 - (t : ℕ) ∧ n - 2 - (t : ℕ) < max (i : ℕ) (j : ℕ)) ↔
      (a ≤ t ∧ t ≤ b) := by
    change _ ↔ n - 1 - max (i : ℕ) (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) ≤ n - 2 - min (i : ℕ) (j : ℕ)
    have := t.isLt; omega
  exact if_congr hiff rfl rfl

/-- Every edge coding vector of a simple graph has the consecutive $1$'s property. -/
theorem edgeCodeVec_mem_consecutiveOnesSet_of_not_isDiag {V : Type*} {n : ℕ} (l : V ≃ Fin n)
    {e : Sym2 V} (he : ¬ e.IsDiag) : edgeCodeVec l e ∈ consecutiveOnesSet (n - 1) := by
  induction e using Sym2.ind with
  | _ u w =>
    rw [Sym2.mk_isDiag_iff] at he; rw [edgeCodeVec_mk_eq_pairCodeVec]
    exact pairCodeVec_mem_consecutiveOnesSet fun h ↦ he (l.injective h)

/-- Every vector in $C(n - 1)$ arises from a non-diagonal unordered pair in $\mathrm{Fin}\,n$. -/
theorem exists_offDiag_edgeCodeVec_eq {n : ℕ} {v : Fin (n - 1) → ZMod 2}
    (hv : v ∈ consecutiveOnesSet (n - 1)) :
    ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ edgeCodeVec (Equiv.refl (Fin n)) e = v := by
  rcases hasConsecutiveOnes_iff_exists_interval.mp hv with ⟨a, b, hab, hv⟩
  have _ha := a.isLt; have _hb := b.isLt; have _hab_val : (a : ℕ) ≤ (b : ℕ) := hab
  let x : Fin n := ⟨n - 2 - (b : ℕ), by omega⟩; let y : Fin n := ⟨n - 1 - (a : ℕ), by omega⟩
  have hxy_lt : (x : ℕ) < (y : ℕ) := by dsimp [x, y]; omega
  refine ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr fun h ↦ by have := congrArg Fin.val h; omega, ?_⟩
  ext t; rw [edgeCodeVec_mk_eq_pairCodeVec]; dsimp only [Equiv.refl_apply]
  rw [pairCodeVec_apply, hv t, min_eq_left (le_of_lt hxy_lt), max_eq_right (le_of_lt hxy_lt)]
  have hiff : ((x : ℕ) ≤ n - 2 - (t : ℕ) ∧ n - 2 - (t : ℕ) < (y : ℕ)) ↔ (a ≤ t ∧ t ≤ b) := by
    dsimp [x, y]; change _ ↔ (a : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) ≤ (b : ℕ); have := t.isLt; omega
  exact if_congr hiff rfl rfl

/-- Canonical bijection between off-diagonal pairs in $\mathrm{Fin}\,n$ and $C(n - 1)$. -/
noncomputable def offDiagPairCodeEquiv (n : ℕ) :
    {e : Sym2 (Fin n) // ¬ e.IsDiag} ≃ consecutiveOnesSet (n - 1) :=
  Equiv.ofBijective
    (fun e ↦ ⟨edgeCodeVec (Equiv.refl (Fin n)) e.1,
      edgeCodeVec_mem_consecutiveOnesSet_of_not_isDiag (Equiv.refl (Fin n)) e.2⟩)
    ⟨fun e₁ e₂ h ↦ Subtype.ext <|
        edgeCodeVec_injOn_offDiag (Equiv.refl (Fin n)) e₁.2 e₂.2 (congrArg Subtype.val h),
      fun v ↦ let ⟨e, he, hv⟩ := exists_offDiag_edgeCodeVec_eq v.2; ⟨⟨e, he⟩, Subtype.ext hv⟩⟩

@[simp] theorem offDiagPairCodeEquiv_apply_coe (n : ℕ) (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) :
    (offDiagPairCodeEquiv n e : Fin (n - 1) → ZMod 2) = edgeCodeVec (Equiv.refl (Fin n)) e.1 := by
  rfl

/-- $|C(n - 1)| = \binom{n}{2}$ for every $n \in \mathbb{N}$. -/
theorem card_consecutiveOnesFinset (n : ℕ) : (consecutiveOnesFinset (n - 1)).card = n.choose 2 := by
  let eSet : (consecutiveOnesFinset (n - 1) : Type) ≃ consecutiveOnesSet (n - 1) :=
    ⟨fun x ↦ ⟨x.1, mem_consecutiveOnesFinset.mp x.2⟩,
      fun x ↦ ⟨x.1, mem_consecutiveOnesFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcompl : Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} =
      Fintype.card (Sym2.diagSetᶜ : Set (Sym2 (Fin n))) := Fintype.card_congr (Equiv.refl _)
  rw [← Fintype.card_coe, Fintype.card_congr (eSet.trans (offDiagPairCodeEquiv n).symm),
    hcompl, Sym2.card_diagSet_compl, Fintype.card_fin]

/-- Every coding set `codingSet G l` is contained in $C(n - 1)$. -/
theorem codingSet_subset_consecutiveOnesSet {V : Type*} {n : ℕ} (G : SimpleGraph V)
    (l : V ≃ Fin n) : codingSet G l ⊆ consecutiveOnesSet (n - 1) := fun _ ⟨_, he, hv⟩ ↦
  hv ▸ edgeCodeVec_mem_consecutiveOnesSet_of_not_isDiag l (G.not_isDiag_of_mem_edgeSet he)

/-- Every finite coding set `codingFinset G l` is contained in `consecutiveOnesFinset (n - 1)`. -/
theorem codingFinset_subset_consecutiveOnesFinset {V : Type*} {n : ℕ} (G : SimpleGraph V)
    [Fintype V] (l : V ≃ Fin n) : codingFinset G l ⊆ consecutiveOnesFinset (n - 1) := by
  rw [← Finset.coe_subset, coe_codingFinset, coe_consecutiveOnesFinset]
  exact codingSet_subset_consecutiveOnesSet G l

/-- Simple graph $G(S)$ on $\mathrm{Fin}\,n$ determined by $S \subseteq \mathbb{Z}_2^{n - 1}$. -/
@[expose] def graphOfCode (n : ℕ) (S : Set (Fin (n - 1) → ZMod 2)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ pairCodeVec n i j ∈ S
  symm := ⟨fun {_ _} ⟨hne, hmem⟩ ↦ ⟨hne.symm, pairCodeVec_comm n _ _ ▸ hmem⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of adjacency in `graphOfCode`. -/
theorem graphOfCode_def (n : ℕ) (S : Set (Fin (n - 1) → ZMod 2)) (i j : Fin n) :
    (graphOfCode n S).Adj i j ↔ i ≠ j ∧ pairCodeVec n i j ∈ S := Iff.rfl

@[simp, grind =] theorem graphOfCode_adj {n : ℕ} {S : Set (Fin (n - 1) → ZMod 2)} {i j : Fin n} :
    (graphOfCode n S).Adj i j ↔ i ≠ j ∧ pairCodeVec n i j ∈ S := Iff.rfl

@[simp] theorem graphOfCode_empty (n : ℕ) :
    graphOfCode n (∅ : Set (Fin (n - 1) → ZMod 2)) = ⊥ := by ext i j; simp

/-- When $S \subseteq C(n - 1)$, the coding set of `graphOfCode n S` under the identity labeling is
`S`. -/
@[simp]
theorem codingSet_graphOfCode {n : ℕ} {S : Set (Fin (n - 1) → ZMod 2)}
    (hS : S ⊆ consecutiveOnesSet (n - 1)) :
    codingSet (graphOfCode n S) (Equiv.refl (Fin n)) = S := by
  ext v; simp only [mem_codingSet]; constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ i j => rw [SimpleGraph.mem_edgeSet, graphOfCode_adj] at he; exact he.2
  · intro hv
    obtain ⟨e, he_diag, he_eq⟩ := exists_offDiag_edgeCodeVec_eq (hS hv)
    refine ⟨e, ?_, he_eq⟩
    induction e using Sym2.ind with
    | _ i j =>
      rw [Sym2.mk_isDiag_iff] at he_diag
      rw [SimpleGraph.mem_edgeSet, graphOfCode_adj]
      exact ⟨he_diag, by rw [pairCodeVec_def, he_eq]; exact hv⟩

/-- When $S \subseteq C(n - 1)$ as a `Finset`, `codingFinset (graphOfCode n S)` is `S`. -/
@[simp]
theorem codingFinset_graphOfCode {n : ℕ} {S : Finset (Fin (n - 1) → ZMod 2)}
    (hS : S ⊆ consecutiveOnesFinset (n - 1)) :
    codingFinset (graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))) (Equiv.refl (Fin n)) = S := by
  rw [← Finset.coe_inj, coe_codingFinset]
  exact codingSet_graphOfCode (by rwa [← coe_consecutiveOnesFinset, Finset.coe_subset])

/-- Reconstructing `G : SimpleGraph (Fin n)` from its standard `codingSet` returns `G`. -/
@[simp]
theorem graphOfCode_codingSet {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfCode n (codingSet G (Equiv.refl (Fin n))) = G := by
  ext i j; simp only [graphOfCode_adj, mem_codingSet, pairCodeVec_def]
  refine ⟨fun ⟨hij, e, he, he_eq⟩ ↦ ?_, fun hadj ↦ ⟨G.ne_of_adj hadj, s(i, j), hadj, rfl⟩⟩
  have he' := edgeCodeVec_injOn_offDiag (Equiv.refl (Fin n))
    (G.not_isDiag_of_mem_edgeSet he) (Sym2.mk_isDiag_iff.not.mpr hij) he_eq
  rwa [← G.mem_edgeSet, ← he']

/-- Every $S \subseteq C(n - 1)$ is the standard coding set of a unique simple graph on
$\mathrm{Fin}\,n$. -/
theorem existsUnique_graph_codingSet_eq {n : ℕ} {S : Set (Fin (n - 1) → ZMod 2)}
    (hS : S ⊆ consecutiveOnesSet (n - 1)) :
    ∃! G : SimpleGraph (Fin n), codingSet G (Equiv.refl (Fin n)) = S :=
  ⟨graphOfCode n S, codingSet_graphOfCode hS, fun _ hG ↦ hG ▸ (graphOfCode_codingSet _).symm⟩

/-- Coding set of the complete graph $\top$ under any labeling $l : V \simeq \mathrm{Fin}\,n$. -/
@[simp]
theorem codingSet_top {V : Type*} {n : ℕ} (l : V ≃ Fin n) :
    codingSet (⊤ : SimpleGraph V) l = consecutiveOnesSet (n - 1) := by
  refine Set.Subset.antisymm (codingSet_subset_consecutiveOnesSet ⊤ l) fun v hv ↦ ?_
  obtain ⟨e, he_diag, he_eq⟩ := exists_offDiag_edgeCodeVec_eq hv
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.mk_isDiag_iff] at he_diag
    refine ⟨s(l.symm i, l.symm j), ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h ↦ he_diag (l.symm.injective h)
    · rw [edgeCodeVec_mk_eq_pairCodeVec, l.apply_symm_apply, l.apply_symm_apply, pairCodeVec_def,
        he_eq]

/-- Coding finset of the complete graph $\top$ under any labeling $l : V \simeq \mathrm{Fin}\,n$. -/
@[simp]
theorem codingFinset_top {V : Type*} [Fintype V] {n : ℕ} (l : V ≃ Fin n) :
    codingFinset (⊤ : SimpleGraph V) l = consecutiveOnesFinset (n - 1) := by
  rw [← Finset.coe_inj, coe_codingFinset, coe_consecutiveOnesFinset, codingSet_top]

/-- A finite simple graph $G$ with labeling $l : V \simeq \mathrm{Fin}\,n$ is complete if and only
if `codingFinset G l = consecutiveOnesFinset (n - 1)`. -/
theorem eq_top_iff_codingFinset_eq {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V)
    (l : V ≃ Fin n) : G = ⊤ ↔ codingFinset G l = consecutiveOnesFinset (n - 1) := by
  refine ⟨fun h ↦ h ▸ codingFinset_top l, fun h ↦ ?_⟩
  have hset : codingSet G l = codingSet (⊤ : SimpleGraph V) l := by
    rw [← coe_codingFinset, h, coe_consecutiveOnesFinset, codingSet_top]
  ext u w
  refine ⟨fun hadj ↦ by rw [SimpleGraph.top_adj]; exact G.ne_of_adj hadj, fun hadj ↦ ?_⟩
  rw [SimpleGraph.top_adj] at hadj
  have hmem : edgeCodeVec l s(u, w) ∈ codingSet G l := by
    rw [hset]
    exact ⟨s(u, w), by rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hadj, rfl⟩
  rcases hmem with ⟨e, he, he_eq⟩
  have he' := edgeCodeVec_injOn_offDiag l (G.not_isDiag_of_mem_edgeSet he)
    (Sym2.mk_isDiag_iff.not.mpr hadj) he_eq
  rwa [← G.mem_edgeSet, ← he']

/-- Coding set of the complement graph $G^c$ equals $C(n - 1) \setminus \beta(G, n)$. -/
theorem codingSet_compl {V : Type*} {n : ℕ} (G : SimpleGraph V) (l : V ≃ Fin n) :
    codingSet Gᶜ l = consecutiveOnesSet (n - 1) \ codingSet G l := by
  ext v; simp only [Set.mem_sdiff]; constructor
  · intro hv
    refine ⟨codingSet_subset_consecutiveOnesSet Gᶜ l hv, ?_⟩
    rcases hv with ⟨e₁, he₁, rfl⟩; rintro ⟨e₂, he₂, heq⟩
    obtain rfl : e₂ = e₁ := edgeCodeVec_injOn_offDiag l (G.not_isDiag_of_mem_edgeSet he₂)
      (Gᶜ.not_isDiag_of_mem_edgeSet he₁) heq
    induction e₂ using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he₁
      exact he₁.2 he₂
  · rintro ⟨hv, hnot⟩
    rw [← codingSet_top l] at hv; rcases hv with ⟨e, he_top, rfl⟩; refine ⟨e, ?_, rfl⟩
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he_top
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
      exact ⟨he_top, fun hadj ↦ hnot ⟨s(u, w), hadj, rfl⟩⟩

/-- Coding finset of the complement graph $G^c$ equals $C(n - 1) \setminus \beta(G, n)$. -/
theorem codingFinset_compl {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V)
    (l : V ≃ Fin n) : codingFinset Gᶜ l = consecutiveOnesFinset (n - 1) \ codingFinset G l := by
  rw [← Finset.coe_inj, coe_codingFinset, Finset.coe_sdiff, coe_consecutiveOnesFinset,
    coe_codingFinset, codingSet_compl]

/-- Subgraph $\tilde{G}(S)$ obtained from $G(S)$ by removing isolated vertices, modeled as the
induced graph on `(graphOfCode n S).support`. -/
@[expose] def tildeGraph (n : ℕ) (S : Set (Fin (n - 1) → ZMod 2)) :
    SimpleGraph (graphOfCode n S).support :=
  (graphOfCode n S).induce (graphOfCode n S).support

/-- Definitional unfolding of `tildeGraph`. -/
theorem tildeGraph_def (n : ℕ) (S : Set (Fin (n - 1) → ZMod 2)) :
    tildeGraph n S = (graphOfCode n S).induce (graphOfCode n S).support := rfl

@[simp, grind =]
theorem tildeGraph_adj {n : ℕ} {S : Set (Fin (n - 1) → ZMod 2)}
    {u w : (graphOfCode n S).support} :
    (tildeGraph n S).Adj u w ↔ (u : Fin n) ≠ (w : Fin n) ∧ pairCodeVec n u.1 w.1 ∈ S := Iff.rfl

/-- Over $\mathbb{Z}_2$, a finite set $S \subseteq \mathbb{Z}_2^d$ is linearly independent if and
only if no nonempty subset $A \subseteq S$ sums to $0$. -/
theorem linearIndependent_finset_zmod2_iff {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    LinearIndependent (ZMod 2) (fun x : S ↦ (x : Fin d → ZMod 2)) ↔
      ∀ A ⊆ S, A.Nonempty → ∑ e ∈ A, e ≠ 0 := by
  rw [Fintype.linearIndependent_iff]; constructor
  · intro hli A hAS ⟨x₀, hx₀⟩ hsum
    classical
    let g : S → ZMod 2 := fun x ↦ if x.1 ∈ A then 1 else 0
    have hg_sum : ∑ x : S, g x • (x : Fin d → ZMod 2) = ∑ e ∈ A, e := by
      rw [Finset.sum_coe_sort S (fun e ↦ (if e ∈ A then (1 : ZMod 2) else 0) • e)]
      simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAS]
    have hx₀_zero := hli g (hg_sum.trans hsum) ⟨x₀, hAS hx₀⟩
    simp only [g, hx₀, ↓reduceIte] at hx₀_zero
    exact one_ne_zero hx₀_zero
  · intro hno g hg x
    by_contra hx_ne
    classical
    let A : Finset (Fin d → ZMod 2) := S.attach.filter (fun y ↦ g y ≠ 0) |>.map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hAS : A ⊆ S := fun e he ↦ let ⟨y, _, hy⟩ := Finset.mem_map.mp he; hy ▸ y.2
    have hxA : x.1 ∈ A :=
      Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach _ x, hx_ne⟩, rfl⟩
    have hsumA : ∑ e ∈ A, e = ∑ y : S, g y • (y : Fin d → ZMod 2) := by
      rw [Finset.sum_map, Function.Embedding.coeFn_mk]
      change ∑ y ∈ S.attach.filter (fun y ↦ g y ≠ 0), (y : Fin d → ZMod 2) =
        ∑ y ∈ S.attach, g y • (y : Fin d → ZMod 2)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases zmod2_eq_zero_or_one (g y) with h0 | h1
      · simp [h0]
      · simp [h1]
    exact hno A hAS ⟨x.1, hxA⟩ (hsumA.trans hg)

/-- A nonempty finite set $S \subseteq \mathbb{Z}_2^d$ of nonzero vectors is *reduced* if every
nonempty proper subset $A \subsetneq S$ has nonzero sum. -/
def IsReduced {d : ℕ} (S : Finset (Fin d → ZMod 2)) : Prop :=
  S.Nonempty ∧ (∀ e ∈ S, e ≠ 0) ∧
    ∀ A : Finset (Fin d → ZMod 2), A ⊂ S → A.Nonempty → ∑ e ∈ A, e ≠ 0

/-- Definitional unfolding of `IsReduced`. -/
theorem isReduced_def {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    IsReduced S ↔ S.Nonempty ∧ (∀ e ∈ S, e ≠ 0) ∧
      ∀ A : Finset (Fin d → ZMod 2), A ⊂ S → A.Nonempty → ∑ e ∈ A, e ≠ 0 := Iff.rfl

@[grind =] theorem isReduced_iff {d : ℕ} {S : Finset (Fin d → ZMod 2)} :
    IsReduced S ↔ S.Nonempty ∧ (∀ e ∈ S, e ≠ 0) ∧
      ∀ A : Finset (Fin d → ZMod 2), A ⊂ S → A.Nonempty → ∑ e ∈ A, e ≠ 0 := Iff.rfl

/-- Edge-difference correspondence $p \sim_n |10^x - 10^y|$ ($x, y < n$, $x \ne y$). -/
def CorrespondsToDiff (n : ℕ) (p : Fin (n - 1) → ZMod 2) (x y : ℕ) : Prop :=
  ∃ (hx : x < n) (hy : y < n), x ≠ y ∧ p = pairCodeVec n ⟨x, hx⟩ ⟨y, hy⟩

/-- Definitional unfolding of `CorrespondsToDiff`. -/
theorem correspondsToDiff_def (n : ℕ) (p : Fin (n - 1) → ZMod 2) (x y : ℕ) :
    CorrespondsToDiff n p x y ↔
      ∃ (hx : x < n) (hy : y < n), x ≠ y ∧ p = pairCodeVec n ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

@[grind =] theorem correspondsToDiff_iff {n : ℕ} {p : Fin (n - 1) → ZMod 2} {x y : ℕ} :
    CorrespondsToDiff n p x y ↔
      ∃ (hx : x < n) (hy : y < n), x ≠ y ∧ p = pairCodeVec n ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

/-- Symmetry of $p \sim_n |10^x - 10^y|$ in $x$ and $y$. -/
theorem correspondsToDiff_symm {n : ℕ} {p : Fin (n - 1) → ZMod 2} {x y : ℕ}
    (h : CorrespondsToDiff n p x y) : CorrespondsToDiff n p y x :=
  let ⟨hx, hy, hxy, hp⟩ := h; ⟨hy, hx, hxy.symm, hp.trans (pairCodeVec_comm n _ _)⟩

/-- Any vector satisfying $p \sim_n |10^x - 10^y|$ belongs to $C(n - 1)$. -/
theorem correspondsToDiff_mem_consecutiveOnesSet {n : ℕ} {p : Fin (n - 1) → ZMod 2} {x y : ℕ}
    (h : CorrespondsToDiff n p x y) : p ∈ consecutiveOnesSet (n - 1) :=
  let ⟨_, _, hxy, hp⟩ := h
  hp ▸ pairCodeVec_mem_consecutiveOnesSet fun hfin ↦ hxy (congrArg Fin.val hfin)

/-- Edge-difference and coding-vector witness characterization via `CorrespondsToDiff`. -/
theorem exists_edge_edgeDiff_and_edgeCodeVec_iff {V : Type*} {n : ℕ} (G : SimpleGraph V)
    (l : V ≃ Fin n) {p : Fin (n - 1) → ZMod 2} {x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    (∃ e ∈ G.edgeSet,
        edgeDiff l e = Int.natAbs ((10 : ℤ) ^ x - (10 : ℤ) ^ y) ∧ edgeCodeVec l e = p) ↔
      p ∈ codingSet G l ∧ CorrespondsToDiff n p x y := by
  let u₀ : V := l.symm ⟨x, hx⟩; let w₀ : V := l.symm ⟨y, hy⟩
  have hu₀ : (l u₀ : ℕ) = x := by simp [u₀]
  have hw₀ : (l w₀ : ℕ) = y := by simp [w₀]
  have huw_ne : u₀ ≠ w₀ := fun h ↦ hxy (by rw [← hu₀, ← hw₀, h])
  have hdiff₀ : edgeDiff l s(u₀, w₀) = Int.natAbs ((10 : ℤ) ^ x - (10 : ℤ) ^ y) := by
    rw [edgeDiff_mk, hu₀, hw₀]
  have hvec₀ : edgeCodeVec l s(u₀, w₀) = pairCodeVec n ⟨x, hx⟩ ⟨y, hy⟩ := by
    rw [edgeCodeVec_mk_eq_pairCodeVec]; congr 1 <;> exact l.apply_symm_apply _
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, hdiff, rfl⟩
    obtain rfl := edgeDiff_injOn_offDiag l (G.not_isDiag_of_mem_edgeSet he)
      (Sym2.mk_isDiag_iff.not.mpr huw_ne) (hdiff.trans hdiff₀.symm)
    exact ⟨⟨s(u₀, w₀), he, rfl⟩, hx, hy, hxy, hvec₀⟩
  · rintro ⟨⟨e, he, rfl⟩, _, _, _, hp⟩
    obtain rfl := edgeCodeVec_injOn_offDiag l (G.not_isDiag_of_mem_edgeSet he)
      (Sym2.mk_isDiag_iff.not.mpr huw_ne) (hp.trans hvec₀.symm)
    exact ⟨s(u₀, w₀), he, hdiff₀, rfl⟩

end ConsecutiveOnesAndGraphs

/-! ### Remark 1: Linear incidence bridge $\Phi : \mathbb{Z}_2^{n - 1} \to \mathbb{Z}_2^n$ -/

section IncidenceBridge

/-- Linear incidence map $\Phi : \mathbb{Z}_2^{n - 1} \to_{\mathbb{Z}_2} \mathbb{Z}_2^n$ taking
first differences along coordinates so that each pair vector `pairCodeVec n i j` ($i \ne j$) maps
to the two-endpoint vertex incidence vector $e_i + e_j$. -/
@[expose] def toIncidenceVec (n : ℕ) : (Fin (n - 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v k :=
    (if hk : (k : ℕ) < n - 1 then v ⟨n - 2 - (k : ℕ), by omega⟩ else 0) +
      (if (k : ℕ) = 0 then 0
        else if hk' : (k : ℕ) - 1 < n - 1 then v ⟨n - 2 - ((k : ℕ) - 1), by omega⟩ else 0)
  map_add' v w := by ext k; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext k; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring

/-- Definitional evaluation formula for `toIncidenceVec`. -/
theorem toIncidenceVec_apply (n : ℕ) (v : Fin (n - 1) → ZMod 2) (k : Fin n) :
    toIncidenceVec n v k =
      (if hk : (k : ℕ) < n - 1 then v ⟨n - 2 - (k : ℕ), by omega⟩ else 0) +
        (if (k : ℕ) = 0 then 0
          else if hk' : (k : ℕ) - 1 < n - 1 then v ⟨n - 2 - ((k : ℕ) - 1), by omega⟩ else 0) :=
  rfl

private def revCoord (n : ℕ) (v : Fin (n - 1) → ZMod 2) (d : ℕ) : ZMod 2 :=
  if hd : d < n - 1 then v ⟨n - 2 - d, by omega⟩ else 0

private lemma toIncidenceVec_eq_revCoord (n : ℕ) (v : Fin (n - 1) → ZMod 2) (k : Fin n) :
    toIncidenceVec n v k =
      revCoord n v k.val + (if k.val = 0 then 0 else revCoord n v (k.val - 1)) := rfl

private lemma char_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private lemma sum_prefix_toIncidenceVec {n : ℕ} (v : Fin (n - 1) → ZMod 2) :
    ∀ (m : ℕ) (_ : m < n),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ m), toIncidenceVec n v k =
        revCoord n v m
  | 0, hm => by
    have hflt : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ 0) = {⟨0, hm⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton, toIncidenceVec_eq_revCoord]; simp
  | m + 1, hm => by
    have hsplit : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ m + 1) =
        insert (⟨m + 1, hm⟩ : Fin n) (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ m)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ m) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, sum_prefix_toIncidenceVec v m (Nat.lt_of_succ_lt hm),
      toIncidenceVec_eq_revCoord]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_tsub_cancel_right]
    rw [add_assoc, char_two_add_self, add_zero]

/-- `toIncidenceVec n` is injective for every $n \in \mathbb{N}$. -/
theorem toIncidenceVec_injective (n : ℕ) : Function.Injective (toIncidenceVec n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro v hv; ext t
  have ht := t.isLt
  have hsum := sum_prefix_toIncidenceVec v (n - 2 - (t : ℕ)) (by omega)
  rw [hv] at hsum; simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
  have hrev : revCoord n v (n - 2 - (t : ℕ)) = v t := by
    dsimp [revCoord]; split_ifs with h
    · congr 1; ext; dsimp; omega
    · omega
  exact hrev.symm.trans hsum.symm

/-- `toIncidenceVec n` sends `pairCodeVec n i j` (for $i \ne j$) to the two-endpoint indicator
vector on $\mathrm{Fin}\,n$. -/
@[simp]
theorem toIncidenceVec_pairCodeVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    toIncidenceVec n (pairCodeVec n i j) k = if k = i ∨ k = j then 1 else 0 := by
  have hrev_eq : ∀ d : ℕ, revCoord n (pairCodeVec n i j) d =
      if min (i : ℕ) (j : ℕ) ≤ d ∧ d < max (i : ℕ) (j : ℕ) then 1 else 0 := by
    intro d; dsimp [revCoord]; split_ifs with hd hcond hcond
    · rw [pairCodeVec_apply]
      exact ite_eq_left_iff.mpr fun hc ↦ (hc (by dsimp; omega)).elim
    · rw [pairCodeVec_apply]
      exact ite_eq_right_iff.mpr fun hc ↦ (hcond (by dsimp at hc; omega)).elim
    · have := i.isLt; have := j.isLt; omega
    · rfl
  rw [toIncidenceVec_eq_revCoord, hrev_eq]
  have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  have hk_end : (k = i ∨ k = j) ↔
      ((k : ℕ) = min (i : ℕ) (j : ℕ) ∨ (k : ℕ) = max (i : ℕ) (j : ℕ)) := by
    simp only [Fin.ext_iff]; omega
  rw [if_congr hk_end rfl rfl]
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · simp only [hk0, ↓reduceIte, add_zero]; split_ifs <;> first | rfl | omega
  · simp only [hk0, ↓reduceIte, hrev_eq]
    by_cases h1 : min (i : ℕ) (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < max (i : ℕ) (j : ℕ) <;>
      by_cases h2 : min (i : ℕ) (j : ℕ) ≤ (k : ℕ) - 1 ∧ (k : ℕ) - 1 < max (i : ℕ) (j : ℕ) <;>
      by_cases h3 : (k : ℕ) = min (i : ℕ) (j : ℕ) ∨ (k : ℕ) = max (i : ℕ) (j : ℕ)
    all_goals simp only [h1, h2, h3, ↓reduceIte]
    all_goals first | decide | omega

/-- Every vector in the image of `toIncidenceVec n` has coordinate sum $0$ in $\mathbb{Z}_2$. -/
theorem sum_toIncidenceVec_eq_zero {n : ℕ} (v : Fin (n - 1) → ZMod 2) :
    ∑ k : Fin n, toIncidenceVec n v k = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have huniv : (Finset.univ : Finset (Fin n)) =
        Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ n - 1) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
      exact Nat.le_sub_one_of_lt k.isLt
    rw [huniv, sum_prefix_toIncidenceVec v (n - 1) (by omega)]
    dsimp [revCoord]; split_ifs with h; exacts [(lt_irrefl _ h).elim, rfl]

/-- For $n \ge 1$, the range of `toIncidenceVec n` is the even-weight hyperplane
$\{w \in \mathbb{Z}_2^n \mid \sum_k w_k = 0\}$. -/
theorem range_toIncidenceVec {n : ℕ} (hn : 1 ≤ n) :
    (LinearMap.range (toIncidenceVec n) : Set (Fin n → ZMod 2)) =
      {w : Fin n → ZMod 2 | ∑ k : Fin n, w k = 0} := by
  ext w; simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred]
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ sum_toIncidenceVec_eq_zero v, fun hw ↦ ?_⟩
  let pref (d : ℕ) : ZMod 2 := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ d), w k
  let v : Fin (n - 1) → ZMod 2 := fun t ↦ pref (n - 2 - (t : ℕ))
  refine ⟨v, ?_⟩
  have hrev : ∀ d : ℕ, d < n → revCoord n v d = pref d := by
    intro d hd; dsimp [revCoord]; split_ifs with hd'
    · dsimp [v]; congr 1; omega
    · obtain rfl : d = n - 1 := by omega
      have huniv : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) ≤ n - 1) = Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_sub_one_of_lt k.isLt
      dsimp [pref]; rw [huniv, hw]
  ext k; rw [toIncidenceVec_eq_revCoord, hrev k.val k.isLt]
  rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
  · simp only [hk0, ↓reduceIte, add_zero, pref]
    have hflt : Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) ≤ 0) = {k} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton]
  · simp only [hk0, ↓reduceIte]; rw [hrev ((k : ℕ) - 1) (by have := k.isLt; omega)]
    have hsplit : Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) ≤ (k : ℕ)) =
        insert k (Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) ≤ (k : ℕ) - 1)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : k ∉ Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) ≤ (k : ℕ) - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    dsimp [pref]; rw [hsplit, Finset.sum_insert hnotmem, add_assoc, char_two_add_self, add_zero]

/-- A vector $v \in \mathbb{Z}_2^{n - 1}$ belongs to $C(n - 1)$ if and only if its incidence image
`toIncidenceVec n v` has exactly two $1$-entries (Whitney's two-ones column condition). -/
theorem mem_consecutiveOnesSet_iff_card_support_toIncidenceVec {n : ℕ}
    (v : Fin (n - 1) → ZMod 2) :
    v ∈ consecutiveOnesSet (n - 1) ↔
      (Finset.univ.filter (fun k : Fin n ↦ toIncidenceVec n v k = 1)).card = 2 := by
  constructor
  · intro hv
    obtain ⟨e, he_diag, he_eq⟩ := exists_offDiag_edgeCodeVec_eq hv
    induction e using Sym2.ind with
    | _ i j =>
      rw [Sym2.mk_isDiag_iff] at he_diag
      have hv_eq : v = pairCodeVec n i j := he_eq.symm; subst hv_eq
      have hflt : Finset.univ.filter
          (fun k : Fin n ↦ toIncidenceVec n (pairCodeVec n i j) k = 1) = {i, j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          toIncidenceVec_pairCodeVec he_diag, Finset.mem_insert, Finset.mem_singleton]
        split_ifs with h <;> simp [h]
      rw [hflt, Finset.card_pair he_diag]
  · intro hcard
    obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hcard
    have hw_eq : toIncidenceVec n v = toIncidenceVec n (pairCodeVec n i j) := by
      ext k; rw [toIncidenceVec_pairCodeVec hij]
      have hk_mem : (k = i ∨ k = j) ↔ toIncidenceVec n v k = 1 := by
        simpa using (Finset.ext_iff.mp hpair k).symm
      rcases zmod2_eq_zero_or_one (toIncidenceVec n v k) with h0 | h1
      · have hnot : ¬ (k = i ∨ k = j) := fun hc ↦ zero_ne_one (h0.symm.trans (hk_mem.mp hc))
        rw [h0, ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim]
      · simp [h1, hk_mem.mpr h1]
    rw [toIncidenceVec_injective n hw_eq]; exact pairCodeVec_mem_consecutiveOnesSet hij

/-- Decidable adjacency on `graphOfCode n (S : Set _)` for finite `S`. -/
scoped instance instDecidableRelGraphOfCodeFinsetAdj {n : ℕ}
    (S : Finset (Fin (n - 1) → ZMod 2)) :
    DecidableRel (graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))).Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ pairCodeVec n i j ∈ S) Iff.rfl

/-- For any subset $S \subseteq C(n - 1)$, $\sum_{e \in S} e = 0$ in $\mathbb{Z}_2^{n - 1}$ if and
only if every vertex of `graphOfCode n S` has even degree. -/
theorem sum_eq_zero_iff_forall_even_degree_graphOfCode {n : ℕ}
    {S : Finset (Fin (n - 1) → ZMod 2)} (hS : (S : Set (Fin (n - 1) → ZMod 2)) ⊆
      consecutiveOnesSet (n - 1)) :
    ∑ e ∈ S, e = 0 ↔
      ∀ k : Fin n, Even ((graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))).degree k) := by
  rw [← (toIncidenceVec n).map_eq_zero_iff (toIncidenceVec_injective n), map_sum, funext_iff]
  simp only [Finset.sum_apply, Pi.zero_apply]; refine forall_congr' fun k ↦ ?_
  let G := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
  have himg : S = G.edgeFinset.image (edgeCodeVec (Equiv.refl (Fin n))) :=
    (codingFinset_graphOfCode (by rwa [← Finset.coe_subset, coe_consecutiveOnesFinset])).symm.trans
      (by dsimp [codingFinset]; congr 2; exact Subsingleton.elim _ _)
  have hbij : ∑ e ∈ S, toIncidenceVec n e k = ((G.neighborFinset k).card : ZMod 2) := by
    rw [congrArg (fun T ↦ ∑ e ∈ T, toIncidenceVec n e k) himg, Finset.sum_image]
    · have hterm : ∀ e ∈ G.edgeFinset,
          toIncidenceVec n (edgeCodeVec (Equiv.refl (Fin n)) e) k = if k ∈ e then 1 else 0 := by
        intro e he; induction e using Sym2.ind with
        | _ i j =>
          have hij : i ≠ j := Sym2.mk_isDiag_iff.not.mp (G.not_isDiag_of_mem_edgeFinset he)
          rw [edgeCodeVec_mk_eq_pairCodeVec]; dsimp only [Equiv.refl_apply]
          rw [toIncidenceVec_pairCodeVec hij]; exact if_congr Sym2.mem_iff.symm rfl rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun (e : Sym2 (Fin n)) he ↦
          Sym2.Mem.other ((Finset.mem_filter.mp he).2)) ?_ ?_ ?_
      · intro e he
        let hke : k ∈ e := (Finset.mem_filter.mp he).2
        rw [SimpleGraph.mem_neighborFinset, ← G.mem_edgeSet, Sym2.other_spec hke]
        exact G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      · intro e₁ he₁ e₂ he₂ hother
        rw [← Sym2.other_spec (Finset.mem_filter.mp he₁).2,
          ← Sym2.other_spec (Finset.mem_filter.mp he₂).2, hother]
      · intro j hj; rw [SimpleGraph.mem_neighborFinset] at hj
        refine ⟨s(k, j), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hj, Sym2.mem_mk_left k j⟩, ?_⟩
        rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left k j)) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact (G.ne_of_adj hj h1).elim
    · intro e₁ he₁ e₂ he₂; rw [Finset.mem_coe, G.mem_edgeFinset] at he₁ he₂
      exact edgeCodeVec_injOn_edgeSet G (Equiv.refl (Fin n)) he₁ he₂
  rw [hbij, G.card_neighborFinset_eq_degree, ZMod.natCast_eq_zero_iff_even]

end IncidenceBridge

end Papers.arxiv_1505_04602
