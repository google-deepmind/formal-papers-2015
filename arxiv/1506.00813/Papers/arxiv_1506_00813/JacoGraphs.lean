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

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_1506_00813.Basic

import Mathlib.Tactic

/-!
# Curling Number and Identity Curling Subsequences of Jaco Graphs

This module formalizes Section 3 of Johan Kok, Naduvath Sudev, and Chithra Sudev,
*On the Curling Number of Certain Graphs* (`arXiv:1506.00813v2`), studying the order-$1$ infinite
Jaco directed graph $J_\infty(1)$, the finite Jaco directed graphs $J_n(1)$ and their underlying
simple graphs $J^*_n(1)$, the Fisher degree recurrence, and the exact curling numbers and identity
curling subsequences of $J^*_n(1)$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1506_00813.jacoInDeg`, `Papers.arxiv_1506_00813.jacoReach`, and
  `Papers.arxiv_1506_00813.jacoOutDegInf`: the recursive Fisher sequences $d^-(v_i)$,
  $2i - d^-(v_i)$, and $d^+(v_i) = i - d^-(v_i)$ for $J_\infty(1)$.
* `Papers.arxiv_1506_00813.jacoReach_strictMono`,
  `Papers.arxiv_1506_00813.jacoReach_succ_sub`,
  `Papers.arxiv_1506_00813.jacoReach_add_two_ge`, and
  `Papers.arxiv_1506_00813.not_jacoOutDegInf_three_eq`: strict monotonicity, exact $1$-or-$2$
  step increments, consecutive two-step lower bound $+3$, and absence of three equal consecutive
  out-degrees.
* `Papers.arxiv_1506_00813.jacoInfDigraph` and `Papers.arxiv_1506_00813.jacoInfGraph`: the
  infinite order-$1$ Jaco directed graph $J_\infty(1)$ on $\mathbb{N}_+$ and its underlying simple
  graph $J^*_\infty(1)$, together with fundamental properties
  `jacoInfDigraph_lt_of_adj`, `jacoInfDigraph_adj_of_between`, `inDegree_jacoInfDigraph`,
  `outDegree_jacoInfDigraph`, and `vertexDeg_jacoInfGraph`.
* `Papers.arxiv_1506_00813.jacoDigraph`, `Papers.arxiv_1506_00813.jacoGraph`,
  `Papers.arxiv_1506_00813.jacoGraph_connected`, `Papers.arxiv_1506_00813.vertexDeg_jacoGraph`,
  and `Papers.arxiv_1506_00813.jacoDegList`: finite order-$1$ Jaco graphs $J_n(1)$ and
  $J^*_n(1)$, connectedness, closed-form vertex degree formulas, and fast computable degree lists.
* `Papers.arxiv_1506_00813.degMult_jacoGraph_le_three`,
  `Papers.arxiv_1506_00813.curlingNumber_jacoGraph_eq_three`,
  `Papers.arxiv_1506_00813.identityCurlingCount_jacoGraph_mono`,
  `Papers.arxiv_1506_00813.jacoGraph_identityCurlingSubsequences`, and
  `Papers.arxiv_1506_00813.curlingNumber_jacoGraph_bounds`: universal multiplicity cap $3$,
  exact curling number $\mathrm{cn}(J^*_n(1)) = 3$ for $n \ge 5$, monotonicity of
  $\mathrm{ic}(J^*_n(1))$ for $5 \le m \le n$, characterization of identity curling subsequences,
  and sharp bounds $1 \le \mathrm{cn}(J^*_n(1)) \le 3$ for $n \ge 1$.

## Source correspondence

* Section 3 (`main.tex` lines 372–385, Definition 3.1 and properties (i)–(iv)): `jacoInDeg`,
  `jacoReach`, `jacoOutDegInf`, `jacoInfDigraph`, `jacoInfGraph`, `jacoInfDigraph_lt_of_adj`,
  `jacoInfDigraph_adj_of_between`, `inDegree_jacoInfDigraph`, and `vertexDeg_jacoInfGraph`.
* Section 3 (`main.tex` lines 385–460, finite Jaco graphs $J_n(1)$, $J^*_n(1)$, and Illustration
  3.2 / `Ill-2.24`): `jacoDigraph`, `jacoGraph`, `vertexDeg_jacoGraph`, `vertexDeg_jacoGraph_le`,
  `jacoDegList`, benchmark theorems for $n = 1, 2, 3, 4, 5, 13, 18, 19, 22, 24, 25$, and
  `identityCurlingCount_jacoGraph_mono`.
* Section 3 (`main.tex` lines 463–477, Theorem 3.3 / `Thm-3.1` and Corollary 3.4):
  `curlingNumber_jacoGraph_eq_three`, `jacoGraph_identityCurlingSubsequences`, and
  `curlingNumber_jacoGraph_bounds`.

## Formalization Notes

* In Illustration 3.2 (`Ill-2.24`, `main.tex` lines 434–448), rows $18 \le n \le 25$ have
  $\mathrm{ic}(J^*_n(1)) = 3$ and list $\vartheta(J^*_n(1)) = 9$ by applying the incomplete formula
  $\mathrm{ic} + \mathrm{ic}!$ from Theorem 2.6; by `curlingIndex_eq_sum`, the
  actual curling index on rows $18 \le n \le 25$ is $\sum_{m=1}^3 m! \binom{3}{m} = 15$ (verified
  explicitly at $n = 18$ in `curlingIndex_jacoGraph_18`). In addition, row $n = 4$ has
  $\mathrm{ic}(J^*_4(1)) = 2$ while row $n = 5$ has $\mathrm{ic}(J^*_5(1)) = 1$, so monotonicity
  $\mathrm{ic}(J^*_m(1)) \le \mathrm{ic}(J^*_n(1))$ (`main.tex` line 459) holds for $5 \le m \le n$
  rather than across the transition $m = 4, n = 5$; and the printed degree tuple in row $n = 24$
  (`main.tex` line 446) omits its final $24$th entry $9$ (`jacoDegList_24`).
-/

public section

namespace Papers.arxiv_1506_00813

/-! ### Fisher degree recurrence and structural step properties -/

/-- The in-degree sequence $d^-(v_i)$ of the infinite order-$1$ Jaco directed graph $J_\infty(1)$
for $i \ge 1$, extended by `jacoInDeg 0 = 0`. -/
def jacoInDeg : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    ((Finset.Ico 1 (i + 1)).attach.filter fun a ↦
      i + 1 ≤ 2 * a.1 - jacoInDeg a.1).card
termination_by i => i
decreasing_by
  all_goals
    simp_wf
    exact Nat.lt_succ_iff.mp (Finset.mem_Ico.mp a.2).2

@[simp, grind =]
theorem jacoInDeg_zero : jacoInDeg 0 = 0 := by unfold jacoInDeg; rfl

/-- Unfolding characterization of `jacoInDeg i` for $i \ge 1$ as the number of earlier indices
$1 \le k < i$ whose forward reach $2k - d^-(v_k)$ is at least $i$. -/
theorem jacoInDeg_eq_card_filter {i : ℕ} (hi : 1 ≤ i) :
    jacoInDeg i = ((Finset.Ico 1 i).filter fun k ↦ i ≤ 2 * k - jacoInDeg k).card := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  rw [jacoInDeg]
  refine Finset.card_bij (fun k _ ↦ k.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hk
    exact Finset.mem_filter.mpr ⟨k.2, hk⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hk.2⟩, rfl⟩

@[simp, grind =]
theorem jacoInDeg_one : jacoInDeg 1 = 0 := by rw [jacoInDeg_eq_card_filter le_rfl]; simp

/-- The forward reach $2i - d^-(v_i)$ of vertex $v_i$ in $J_\infty(1)$. -/
def jacoReach (i : ℕ) : ℕ := 2 * i - jacoInDeg i

theorem jacoReach_def (i : ℕ) : jacoReach i = 2 * i - jacoInDeg i := by rfl

@[simp, grind =] theorem jacoReach_zero : jacoReach 0 = 0 := by simp [jacoReach]
@[simp, grind =] theorem jacoReach_one : jacoReach 1 = 2 := by simp [jacoReach]

/-- The infinite out-degree $d^+(v_i) = i - d^-(v_i)$ of vertex $v_i$ in $J_\infty(1)$. -/
def jacoOutDegInf (i : ℕ) : ℕ := i - jacoInDeg i

theorem jacoOutDegInf_def (i : ℕ) : jacoOutDegInf i = i - jacoInDeg i := by rfl

@[simp, grind =] theorem jacoOutDegInf_zero : jacoOutDegInf 0 = 0 := by simp [jacoOutDegInf]
@[simp, grind =] theorem jacoOutDegInf_one : jacoOutDegInf 1 = 1 := by simp [jacoOutDegInf]

theorem jacoInDeg_eq_card_jacoReach {i : ℕ} (hi : 1 ≤ i) :
    jacoInDeg i = ((Finset.Ico 1 i).filter fun k ↦ i ≤ jacoReach k).card := by
  rw [jacoInDeg_eq_card_filter hi]; rfl

theorem jacoInDeg_lt_self {i : ℕ} (hi : 1 ≤ i) : jacoInDeg i < i := by
  rw [jacoInDeg_eq_card_jacoReach hi]
  have hle := Finset.card_filter_le (Finset.Ico 1 i) (fun k ↦ i ≤ jacoReach k)
  rw [Nat.card_Ico] at hle; omega

theorem jacoInDeg_le_self (i : ℕ) : jacoInDeg i ≤ i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi; exacts [by simp, (jacoInDeg_lt_self hi).le]

theorem one_le_jacoOutDegInf {i : ℕ} (hi : 1 ≤ i) : 1 ≤ jacoOutDegInf i := by
  have hlt := jacoInDeg_lt_self hi; rw [jacoOutDegInf_def]; omega

theorem jacoReach_eq_add_jacoOutDegInf (i : ℕ) : jacoReach i = i + jacoOutDegInf i := by
  have hle := jacoInDeg_le_self i; rw [jacoReach_def, jacoOutDegInf_def]; omega

theorem succ_le_jacoReach {i : ℕ} (hi : 1 ≤ i) : i + 1 ≤ jacoReach i := by
  have hpos := one_le_jacoOutDegInf hi; rw [jacoReach_eq_add_jacoOutDegInf]; omega

private theorem jacoInDeg_split {i : ℕ} (hi : 1 ≤ i) :
    jacoInDeg i =
      ((Finset.Ico 1 i).filter fun k ↦ i + 1 ≤ jacoReach k).card +
        ((Finset.Ico 1 i).filter fun k ↦ jacoReach k = i).card := by
  rw [jacoInDeg_eq_card_jacoReach hi]
  have hunion :
      ((Finset.Ico 1 i).filter fun k ↦ i ≤ jacoReach k) =
        ((Finset.Ico 1 i).filter fun k ↦ i + 1 ≤ jacoReach k) ∪
          ((Finset.Ico 1 i).filter fun k ↦ jacoReach k = i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hk, hle⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hle with hEq | hlt
      · exact Or.inr ⟨hk, hEq.symm⟩
      · exact Or.inl ⟨hk, hlt⟩
    · rcases h with ⟨hk, _⟩ | ⟨hk, _⟩ <;> exact ⟨hk, by omega⟩
  have hdisj :
      Disjoint ((Finset.Ico 1 i).filter fun k ↦ i + 1 ≤ jacoReach k)
        ((Finset.Ico 1 i).filter fun k ↦ jacoReach k = i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem jacoInDeg_succ_eq_card_add_one {i : ℕ} (hi : 1 ≤ i) :
    jacoInDeg (i + 1) =
      ((Finset.Ico 1 i).filter fun k ↦ i + 1 ≤ jacoReach k).card + 1 := by
  rw [jacoInDeg_eq_card_jacoReach (by omega)]
  have hIco : Finset.Ico 1 (i + 1) = insert i (Finset.Ico 1 i) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.filter_insert]
  split_ifs with hreach
  · exact Finset.card_insert_of_notMem (by simp)
  · exact absurd (succ_le_jacoReach hi) hreach

theorem jacoInDeg_succ_le (i : ℕ) : jacoInDeg (i + 1) ≤ jacoInDeg i + 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [jacoInDeg_succ_eq_card_add_one hi, jacoInDeg_split hi]; omega

/-- Forward reaches $2i - d^-(v_i)$ are strictly increasing for $i \ge 1$. -/
theorem jacoReach_strictMono : StrictMonoOn jacoReach (Set.Ici 1) := by
  have hstep : ∀ i, 1 ≤ i → jacoReach i < jacoReach (i + 1) := fun i hi ↦ by
    have hle := jacoInDeg_succ_le i
    have hlt1 := jacoInDeg_lt_self hi
    have hlt2 := jacoInDeg_lt_self (i := i + 1) (by omega)
    rw [jacoReach_def, jacoReach_def]; omega
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => exact hstep a ha
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (a + d + 1) (by omega))

theorem jacoReach_lt_jacoReach {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    jacoReach a < jacoReach b :=
  jacoReach_strictMono ha (ha.trans hab.le) hab

theorem jacoReach_le_jacoReach {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    jacoReach a ≤ jacoReach b :=
  jacoReach_strictMono.monotoneOn ha (ha.trans hab) hab

theorem jacoOutDegInf_mono : Monotone jacoOutDegInf := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hle := jacoInDeg_succ_le i
    have hlt1 := jacoInDeg_lt_self hi
    have hlt2 := jacoInDeg_lt_self (i := i + 1) (by omega)
    rw [jacoOutDegInf_def, jacoOutDegInf_def]; omega

/-- Exact step dichotomy when $i$ is missed by `jacoReach` on $\{1, \dots, i - 1\}$. -/
theorem jacoStep_of_forall_jacoReach_ne {i : ℕ} (hi : 1 ≤ i)
    (hmiss : ∀ k ∈ Finset.Ico 1 i, jacoReach k ≠ i) :
    jacoInDeg (i + 1) = jacoInDeg i + 1 ∧
      jacoOutDegInf (i + 1) = jacoOutDegInf i ∧
      jacoReach (i + 1) = jacoReach i + 1 := by
  have hempty := Finset.filter_eq_empty_iff.mpr hmiss
  have hin : jacoInDeg (i + 1) = jacoInDeg i + 1 := by
    rw [jacoInDeg_succ_eq_card_add_one hi, jacoInDeg_split hi, hempty, Finset.card_empty,
      Nat.add_zero]
  have hlt1 := jacoInDeg_lt_self hi
  exact ⟨hin, by rw [jacoOutDegInf_def, jacoOutDegInf_def, hin]; omega,
    by rw [jacoReach_def, jacoReach_def, hin]; omega⟩

/-- Exact step dichotomy when $i$ is hit by `jacoReach` on $\{1, \dots, i - 1\}$. -/
theorem jacoStep_of_exists_jacoReach_eq {i : ℕ} (hi : 1 ≤ i)
    (hhit : ∃ k ∈ Finset.Ico 1 i, jacoReach k = i) :
    jacoInDeg (i + 1) = jacoInDeg i ∧
      jacoOutDegInf (i + 1) = jacoOutDegInf i + 1 ∧
      jacoReach (i + 1) = jacoReach i + 2 := by
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := hhit
  have hsing : ((Finset.Ico 1 i).filter fun k ↦ jacoReach k = i) = {k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hk_mem, hk_eq⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨hk₀_mem, hk₀_eq⟩⟩
    exact jacoReach_strictMono.injOn (Finset.mem_Ico.mp hk_mem).1 (Finset.mem_Ico.mp hk₀_mem).1
      (hk_eq.trans hk₀_eq.symm)
  have hin : jacoInDeg (i + 1) = jacoInDeg i := by
    rw [jacoInDeg_succ_eq_card_add_one hi, jacoInDeg_split hi, hsing, Finset.card_singleton]
  have hlt1 := jacoInDeg_lt_self hi
  exact ⟨hin, by rw [jacoOutDegInf_def, jacoOutDegInf_def, hin]; omega,
    by rw [jacoReach_def, jacoReach_def, hin]; omega⟩

/-- Every consecutive difference of `jacoReach` for $i \ge 1$ equals $1$ or $2$. -/
theorem jacoReach_succ_sub {i : ℕ} (hi : 1 ≤ i) :
    jacoReach (i + 1) - jacoReach i = 1 ∨ jacoReach (i + 1) - jacoReach i = 2 := by
  by_cases hhit : ∃ k ∈ Finset.Ico 1 i, jacoReach k = i
  · right; have h := (jacoStep_of_exists_jacoReach_eq hi hhit).2.2; omega
  · left; push Not at hhit; have h := (jacoStep_of_forall_jacoReach_ne hi hhit).2.2; omega

private theorem not_consecutive_jacoReach_missed {i : ℕ} (hi : 1 ≤ i) :
    ¬ ((∀ k ∈ Finset.Ico 1 i, jacoReach k ≠ i) ∧
        (∀ k ∈ Finset.Ico 1 (i + 1), jacoReach k ≠ i + 1)) := by
  rintro ⟨hmiss1, hmiss2⟩
  rcases eq_or_ne i 1 with rfl | hi_ne1
  · exact hmiss2 1 (by simp) (by simp)
  · have hi3 : 3 ≤ i := by
      have h1 : jacoReach 1 ≠ i := hmiss1 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      rw [jacoReach_one] at h1; omega
    have hex : ∃ m, 1 ≤ m ∧ i ≤ jacoReach m := ⟨i, hi, (succ_le_jacoReach hi).trans' (by omega)⟩
    classical
    set m := Nat.find hex
    have hm_spec : 1 ≤ m ∧ i ≤ jacoReach m := Nat.find_spec hex
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by omega
      have hr1 : i ≤ jacoReach 1 := hm1 ▸ hm_spec.2
      rw [jacoReach_one] at hr1; omega
    have hprev_lt : jacoReach (m - 1) < i := by
      by_contra hge
      exact Nat.find_min hex (m := m - 1) (by omega) ⟨by omega, by omega⟩
    have hm_le_i : m ≤ i := by
      by_contra hgt; have := succ_le_jacoReach (i := m - 1) (by omega); omega
    have hne_i1 : jacoReach m ≠ i + 1 := hmiss2 m (Finset.mem_Ico.mpr ⟨hm_spec.1, by omega⟩)
    have hne_i : jacoReach m ≠ i := by
      rcases eq_or_lt_of_le hm_le_i with hm_eq | hlt
      · rw [hm_eq]; have := succ_le_jacoReach hi; omega
      · exact hmiss1 m (Finset.mem_Ico.mpr ⟨hm_spec.1, hlt⟩)
    have hstep := jacoReach_succ_sub (i := m - 1) (by omega)
    have hr_m : jacoReach (m - 1 + 1) = jacoReach m := congrArg jacoReach (by omega)
    omega

/-- Two consecutive steps of `jacoReach` from $i \ge 1$ advance by at least $3$. -/
theorem jacoReach_add_two_ge {i : ℕ} (hi : 1 ≤ i) :
    jacoReach i + 3 ≤ jacoReach (i + 2) := by
  by_cases h1 : ∃ k ∈ Finset.Ico 1 i, jacoReach k = i
  · have hs1 := (jacoStep_of_exists_jacoReach_eq hi h1).2.2
    have hs2 := jacoReach_succ_sub (i := i + 1) (by omega)
    change jacoReach (i + 2) - jacoReach (i + 1) = 1 ∨
      jacoReach (i + 2) - jacoReach (i + 1) = 2 at hs2
    omega
  · push Not at h1
    have hs1 := (jacoStep_of_forall_jacoReach_ne hi h1).2.2
    have h2 : ∃ k ∈ Finset.Ico 1 (i + 1), jacoReach k = i + 1 := by
      by_contra hnot2; push Not at hnot2
      exact not_consecutive_jacoReach_missed hi ⟨h1, hnot2⟩
    have hs2 := (jacoStep_of_exists_jacoReach_eq (by omega) h2).2.2
    change jacoReach (i + 2) = jacoReach (i + 1) + 2 at hs2
    omega

/-- The infinite out-degree sequence `jacoOutDegInf` never takes the same value at three
consecutive positive indices. -/
theorem not_jacoOutDegInf_three_eq {i : ℕ} (hi : 1 ≤ i) :
    ¬ (jacoOutDegInf i = jacoOutDegInf (i + 1) ∧
        jacoOutDegInf (i + 1) = jacoOutDegInf (i + 2)) := by
  rintro ⟨heq1, heq2⟩
  have h1 : ∀ k ∈ Finset.Ico 1 i, jacoReach k ≠ i := fun k hk hEq ↦ by
    have hs := (jacoStep_of_exists_jacoReach_eq hi ⟨k, hk, hEq⟩).2.1; omega
  have h2 : ∀ k ∈ Finset.Ico 1 (i + 1), jacoReach k ≠ i + 1 := fun k hk hEq ↦ by
    have hs := (jacoStep_of_exists_jacoReach_eq (by omega) ⟨k, hk, hEq⟩).2.1
    change jacoOutDegInf (i + 2) = jacoOutDegInf (i + 1) + 1 at hs
    omega
  exact not_consecutive_jacoReach_missed hi ⟨h1, h2⟩

/-! ### Infinite order-$1$ Jaco graph $J_\infty(1)$ and its four fundamental properties -/

/-- The infinite order-$1$ Jaco directed graph $J_\infty(1)$ on vertex set $\mathbb{N}_+$, with an
arc $(i, j)$ whenever $i < j$ and $j \le 2i - d^-(v_i)$. -/
def jacoInfDigraph : Digraph ℕ+ where
  Adj i j := (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ jacoReach (i : ℕ)

/-- The underlying simple graph $J^*_\infty(1)$ of the infinite order-$1$ Jaco directed graph
$J_\infty(1)$. -/
abbrev jacoInfGraph : SimpleGraph ℕ+ := jacoInfDigraph.toSimpleGraphInclusive

@[simp, grind =]
theorem jacoInfDigraph_adj (i j : ℕ+) :
    jacoInfDigraph.Adj i j ↔ (i : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ jacoReach (i : ℕ) := by rfl

/-- Every arc $(i, j)$ in $J_\infty(1)$ is directed from a smaller vertex index $i$ to a strictly
larger vertex index $j$. -/
theorem jacoInfDigraph_lt_of_adj {i j : ℕ+} (h : jacoInfDigraph.Adj i j) : i < j := h.1

/-- Interval tail-closure property of $J_\infty(1)$: if $(k, j)$ is an arc and $k < l < j$, then
$(l, j)$ is also an arc. -/
theorem jacoInfDigraph_adj_of_between {k l j : ℕ+}
    (hkj : jacoInfDigraph.Adj k j) (hkl : k < l) (hlj : l < j) :
    jacoInfDigraph.Adj l j :=
  ⟨hlj, hkj.2.trans (jacoReach_le_jacoReach k.pos hkl.le)⟩

private theorem finite_inNeighbors_jacoInfDigraph (k : ℕ+) :
    { i : ℕ+ | jacoInfDigraph.Adj i k }.Finite := by
  refine ((Finset.Ico 1 (k : ℕ)).finite_toSet.preimage
    (fun _ _ _ _ h ↦ PNat.eq h)).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, jacoInfDigraph_adj] at hi
  exact Finset.mem_Ico.mpr ⟨i.pos, hi.1⟩

private theorem finite_outNeighbors_jacoInfDigraph (k : ℕ+) :
    { j : ℕ+ | jacoInfDigraph.Adj k j }.Finite := by
  refine ((Finset.Ioc (k : ℕ) (jacoReach (k : ℕ))).finite_toSet.preimage
    (fun _ _ _ _ h ↦ PNat.eq h)).subset fun j hj ↦ ?_
  simp only [Set.mem_ofPred_eq, jacoInfDigraph_adj] at hj
  exact Finset.mem_Ioc.mpr ⟨hj.1, hj.2⟩

/-- The graph-theoretic in-degree of vertex $k$ in $J_\infty(1)$ equals `jacoInDeg k`. -/
theorem inDegree_jacoInfDigraph (k : ℕ+) :
    { i : ℕ+ | jacoInfDigraph.Adj i k }.ncard = jacoInDeg (k : ℕ) := by
  let S := (Finset.Ico 1 (k : ℕ)).filter fun m ↦ (k : ℕ) ≤ jacoReach m
  have himg : (PNat.val : ℕ+ → ℕ) '' { i : ℕ+ | jacoInfDigraph.Adj i k } = (S : Set ℕ) := by
    ext m
    simp only [Set.mem_image, jacoInfDigraph_adj, S, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ico]
    exact ⟨fun ⟨i, ⟨hlt, hle⟩, hEq⟩ ↦ hEq ▸ ⟨⟨i.pos, hlt⟩, hle⟩,
      fun ⟨⟨hm1, hlt⟩, hle⟩ ↦ ⟨⟨m, hm1⟩, ⟨hlt, hle⟩, rfl⟩⟩
  rw [jacoInDeg_eq_card_jacoReach k.pos, ← Set.ncard_coe_finset, ← himg,
    Set.ncard_image_of_injective _ PNat.coe_injective]

/-- The graph-theoretic out-degree of vertex $k$ in $J_\infty(1)$ equals `jacoOutDegInf k`. -/
theorem outDegree_jacoInfDigraph (k : ℕ+) :
    { j : ℕ+ | jacoInfDigraph.Adj k j }.ncard = jacoOutDegInf (k : ℕ) := by
  let S := Finset.Ioc (k : ℕ) (jacoReach (k : ℕ))
  have himg : (PNat.val : ℕ+ → ℕ) '' { j : ℕ+ | jacoInfDigraph.Adj k j } = (S : Set ℕ) := by
    ext m
    simp only [Set.mem_image, jacoInfDigraph_adj, S, Finset.mem_coe, Finset.mem_Ioc]
    exact ⟨fun ⟨j, ⟨hlt, hle⟩, hEq⟩ ↦ hEq ▸ ⟨hlt, hle⟩,
      fun ⟨hlt, hle⟩ ↦ ⟨⟨m, lt_trans k.pos hlt⟩, ⟨hlt, hle⟩, rfl⟩⟩
  have hreach := jacoReach_eq_add_jacoOutDegInf (k : ℕ)
  rw [← Set.ncard_image_of_injective _ PNat.coe_injective, himg, Set.ncard_coe_finset]
  simp only [S, Nat.card_Ioc]; omega

/-- Self-referential arc characterization of $J_\infty(1)$ directly in terms of its graph-theoretic
in-degree: $(i, j)$ is an arc if and only if $i < j$ and $j \le 2i - d^-(v_i)$. -/
theorem jacoInfDigraph_adj_iff_inDegree (i j : ℕ+) :
    jacoInfDigraph.Adj i j ↔
      i < j ∧ (j : ℕ) ≤ 2 * (i : ℕ) - { u : ℕ+ | jacoInfDigraph.Adj u i }.ncard := by
  rw [inDegree_jacoInfDigraph, ← jacoReach_def, jacoInfDigraph_adj]; rfl

/-- In the underlying infinite Jaco simple graph $J^*_\infty(1)$, each vertex $k \in \mathbb{N}_+$
has total degree exactly $k$. -/
theorem vertexDeg_jacoInfGraph (k : ℕ+) : vertexDeg jacoInfGraph k = (k : ℕ) := by
  rw [vertexDeg_def]
  have hset :
      jacoInfGraph.neighborSet k =
        { i : ℕ+ | jacoInfDigraph.Adj i k } ∪ { j : ℕ+ | jacoInfDigraph.Adj k j } := by
    ext x
    change (k ≠ x ∧ (jacoInfDigraph.Adj k x ∨ jacoInfDigraph.Adj x k)) ↔ _
    simp only [Set.mem_union, Set.mem_ofPred_eq, jacoInfDigraph_adj]
    refine ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨?_, h.symm⟩⟩
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩
    · exact fun hEq ↦ (ne_of_gt hlt) (congrArg PNat.val hEq)
    · exact fun hEq ↦ (ne_of_lt hlt) (congrArg PNat.val hEq)
  have hdisj :
      Disjoint { i : ℕ+ | jacoInfDigraph.Adj i k } { j : ℕ+ | jacoInfDigraph.Adj k j } := by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [Set.mem_ofPred_eq, jacoInfDigraph_adj] at hx1 hx2; omega
  rw [hset, Set.ncard_union_eq hdisj (finite_inNeighbors_jacoInfDigraph k)
    (finite_outNeighbors_jacoInfDigraph k), inDegree_jacoInfDigraph, outDegree_jacoInfDigraph]
  have hle := jacoInDeg_le_self (k : ℕ); rw [jacoOutDegInf_def]; omega

/-! ### Finite Jaco graphs $J_n(1)$ and $J^*_n(1)$, connectedness, and exact degree formulas -/

/-- The finite order-$1$ Jaco directed graph $J_n(1)$ on `Fin n` (where `u : Fin n` represents
$v_{u + 1}$), obtained by restricting $J_\infty(1)$ to its first $n$ vertices. -/
def jacoDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v := u.val < v.val ∧ v.val + 1 ≤ jacoReach (u.val + 1)

/-- The underlying simple graph $J^*_n(1)$ of the finite order-$1$ Jaco directed graph $J_n(1)$. -/
def jacoGraph (n : ℕ) : SimpleGraph (Fin n) := (jacoDigraph n).toSimpleGraphInclusive

theorem jacoGraph_def (n : ℕ) : jacoGraph n = (jacoDigraph n).toSimpleGraphInclusive := by rfl

@[simp, grind =]
theorem jacoDigraph_adj (n : ℕ) (u v : Fin n) :
    (jacoDigraph n).Adj u v ↔ u.val < v.val ∧ v.val + 1 ≤ jacoReach (u.val + 1) := by rfl

@[simp, grind =]
theorem jacoGraph_adj (n : ℕ) (u v : Fin n) :
    (jacoGraph n).Adj u v ↔
      u ≠ v ∧ ((u.val < v.val ∧ v.val + 1 ≤ jacoReach (u.val + 1)) ∨
        (v.val < u.val ∧ u.val + 1 ≤ jacoReach (v.val + 1))) := by
  change (u ≠ v ∧ ((jacoDigraph n).Adj u v ∨ (jacoDigraph n).Adj v u)) ↔ _
  rw [jacoDigraph_adj, jacoDigraph_adj]

instance instDecidableRelJacoDigraphAdj (n : ℕ) : DecidableRel (jacoDigraph n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.val < v.val ∧ v.val + 1 ≤ jacoReach (u.val + 1)))

instance instDecidableRelJacoGraphAdj (n : ℕ) : DecidableRel (jacoGraph n).Adj :=
  fun u v ↦ decidable_of_iff' _ (jacoGraph_adj n u v)

/-- Restriction equivalence showing that $J_n(1)$ is the induced subdigraph of $J_\infty(1)$ on
$\{1, \dots, n\}$. -/
theorem jacoDigraph_adj_iff_jacoInfDigraph (n : ℕ) (u v : Fin n) :
    (jacoDigraph n).Adj u v ↔
      jacoInfDigraph.Adj ⟨u.val + 1, Nat.succ_pos _⟩ ⟨v.val + 1, Nat.succ_pos _⟩ := by
  change (u.val < v.val ∧ v.val + 1 ≤ jacoReach (u.val + 1)) ↔
    (u.val + 1 < v.val + 1 ∧ v.val + 1 ≤ jacoReach (u.val + 1))
  omega

theorem jacoGraph_adj_succ {n : ℕ} (u v : Fin n) (hv : v.val = u.val + 1) :
    (jacoGraph n).Adj u v := by
  rw [jacoGraph_adj]
  refine ⟨fun hEq ↦ by subst hEq; omega, Or.inl ⟨by omega, ?_⟩⟩
  rw [hv]; exact succ_le_jacoReach (i := u.val + 1) (by omega)

/-- Every non-empty finite Jaco graph $J^*_n(1)$ ($n \ge 1$) is connected. -/
theorem jacoGraph_connected {n : ℕ} (hn : 1 ≤ n) : (jacoGraph n).Connected := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hreach : ∀ k (hk : k < n), (jacoGraph n).Reachable v₀ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl v₀
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans
        (SimpleGraph.Adj.reachable (jacoGraph_adj_succ ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl))
  exact {
    preconnected := fun u v ↦ (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)
    nonempty := ⟨v₀⟩
  }

/-- Exact closed-form degree formula for vertex $u$ (representing $v_{u + 1}$) in $J^*_n(1)$. -/
theorem vertexDeg_jacoGraph (n : ℕ) (u : Fin n) :
    vertexDeg (jacoGraph n) u =
      jacoInDeg (u.val + 1) + (min n (jacoReach (u.val + 1)) - (u.val + 1)) := by
  rw [vertexDeg_eq_degree, SimpleGraph.degree]
  let A := Finset.univ.filter fun v : Fin n ↦ v.val < u.val ∧ u.val + 1 ≤ jacoReach (v.val + 1)
  let B := Finset.univ.filter fun v : Fin n ↦ u.val < v.val ∧ v.val + 1 ≤ jacoReach (u.val + 1)
  have hneig : (jacoGraph n).neighborFinset u = A ∪ B := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, jacoGraph_adj, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, A, B]
    refine ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨?_, h.symm⟩⟩
    rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact fun hEq ↦ by subst hEq; omega
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hcardA : A.card = jacoInDeg (u.val + 1) := by
    rw [jacoInDeg_eq_card_jacoReach (i := u.val + 1) (by omega)]
    refine Finset.card_bij (fun v _ ↦ v.val + 1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hv.2⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk
      refine ⟨⟨k - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      exact ⟨by omega, by simpa [show k - 1 + 1 = k by omega] using hk.2⟩
  have hcardB : B.card = min n (jacoReach (u.val + 1)) - (u.val + 1) := by
    rw [← Nat.card_Ioc]
    refine Finset.card_bij (fun v _ ↦ v.val + 1) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hv
      exact Finset.mem_Ioc.mpr ⟨by omega, le_min (by omega) hv.2⟩
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hkn : k ≤ n := hk.2.trans (min_le_left _ _)
      have hkr : k ≤ jacoReach (u.val + 1) := hk.2.trans (min_le_right _ _)
      refine ⟨⟨k - 1, by omega⟩, ?_, by simp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
      exact ⟨by omega, by simpa [show k - 1 + 1 = k by omega] using hkr⟩
  rw [hneig, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]

/-- Vertices $v_{u + 1}$ whose infinite forward reach stays within $\{1, \dots, n\}$ retain their
full infinite Jaco degree $u + 1$ in $J^*_n(1)$. -/
theorem vertexDeg_jacoGraph_eq_of_jacoReach_le {n : ℕ} {u : Fin n}
    (h : jacoReach (u.val + 1) ≤ n) :
    vertexDeg (jacoGraph n) u = u.val + 1 := by
  rw [vertexDeg_jacoGraph, min_eq_right h]
  have hlt := jacoInDeg_lt_self (i := u.val + 1) (by omega)
  rw [jacoReach_def]; omega

/-- Vertices $v_{u + 1}$ whose infinite forward reach is at least $n$ have degree
$n - d^+(v_{u + 1})$ in $J^*_n(1)$. -/
theorem vertexDeg_jacoGraph_eq_of_le_jacoReach {n : ℕ} {u : Fin n}
    (h : n ≤ jacoReach (u.val + 1)) :
    vertexDeg (jacoGraph n) u = n - jacoOutDegInf (u.val + 1) := by
  rw [vertexDeg_jacoGraph, min_eq_left h]
  have hle := jacoInDeg_le_self (u.val + 1)
  have hu : u.val + 1 ≤ n := u.isLt
  rw [jacoOutDegInf_def]; omega

/-- In every finite Jaco graph $J^*_n(1)$, vertex $v_{u + 1}$ has degree at most $u + 1$. -/
theorem vertexDeg_jacoGraph_le (n : ℕ) (u : Fin n) :
    vertexDeg (jacoGraph n) u ≤ u.val + 1 := by
  rw [vertexDeg_jacoGraph]
  have hle : min n (jacoReach (u.val + 1)) ≤ jacoReach (u.val + 1) := min_le_right _ _
  have hlt := jacoInDeg_lt_self (i := u.val + 1) (by omega)
  have hdef := jacoReach_def (u.val + 1); omega

/-! ### Fast linear-time Fisher degree list computation and concrete benchmarks -/

private def jacoReachRevAux (fuel idx : ℕ) (acc : List ℕ) : List ℕ :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let inDeg := acc.countP (fun r ↦ decide (idx ≤ r))
    jacoReachRevAux fuel' (idx + 1) ((2 * idx - inDeg) :: acc)

private theorem jacoReachRevAux_spec (fuel idx : ℕ) (acc : List ℕ) (hidx : 1 ≤ idx)
    (hacc : acc.reverse = (List.range (idx - 1)).map (fun k ↦ jacoReach (k + 1))) :
    (jacoReachRevAux fuel idx acc).reverse =
      (List.range (idx - 1 + fuel)).map (fun k ↦ jacoReach (k + 1)) := by
  induction fuel generalizing idx acc with
  | zero => simpa [jacoReachRevAux] using hacc
  | succ fuel' ih =>
    simp only [jacoReachRevAux]
    have hinDeg : acc.countP (fun r ↦ decide (idx ≤ r)) = jacoInDeg idx := by
      rw [← List.countP_reverse, hacc, List.countP_map, jacoInDeg_eq_card_jacoReach hidx]
      simp only [Function.comp_def]
      let Lf := (List.range (idx - 1)).filter (fun k ↦ decide (idx ≤ jacoReach (k + 1)))
      have hnd : Lf.Nodup := List.Nodup.filter _ List.nodup_range
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
      · intro k hk
        simp only [Lf, List.mem_toFinset, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hk.2⟩
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ico] at hm
        refine ⟨m - 1, ?_, by omega⟩
        simp only [Lf, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, by simpa [show m - 1 + 1 = m by omega] using hm.2⟩
    rw [hinDeg, ← jacoReach_def]
    have hacc' : (jacoReach idx :: acc).reverse =
        (List.range idx).map (fun k ↦ jacoReach (k + 1)) := by
      rw [List.reverse_cons, hacc, show idx = (idx - 1) + 1 by omega, List.range_succ,
        List.map_append, List.map_singleton, show idx - 1 + 1 = idx by omega]
    simpa [show idx + 1 - 1 = idx by omega, show idx + fuel' = idx - 1 + (fuel' + 1) by omega]
      using ih (idx + 1) (jacoReach idx :: acc) (by omega) hacc'

/-- Computable list `[jacoReach 1, ..., jacoReach n]` running in $O(n^2)$ primitive integer steps
without exponential recursion. -/
def jacoReachList (n : ℕ) : List ℕ := (jacoReachRevAux n 1 []).reverse

theorem jacoReachList_eq_map_range (n : ℕ) :
    jacoReachList n = (List.range n).map (fun k ↦ jacoReach (k + 1)) := by
  simpa [jacoReachList] using jacoReachRevAux_spec n 1 [] le_rfl rfl

private theorem jacoReachList_12 :
    jacoReachList 12 = [2, 3, 5, 7, 8, 10, 11, 13, 15, 16, 18, 20] := rfl

private theorem jacoReach_small :
    jacoReach 2 = 3 ∧ jacoReach 3 = 5 ∧ jacoReach 4 = 7 ∧ jacoReach 5 = 8 ∧
      jacoReach 11 = 18 ∧ jacoReach 12 = 20 := by
  have h :
      [jacoReach 1, jacoReach 2, jacoReach 3, jacoReach 4, jacoReach 5, jacoReach 6,
        jacoReach 7, jacoReach 8, jacoReach 9, jacoReach 10, jacoReach 11, jacoReach 12] =
        [2, 3, 5, 7, 8, 10, 11, 13, 15, 16, 18, 20] :=
    (jacoReachList_eq_map_range 12).symm.trans jacoReachList_12
  simp only [List.cons.injEq, and_true] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Fast computable list of vertex degrees `(d(v_1), ..., d(v_n))` of the finite Jaco graph
$J^*_n(1)$ in natural vertex-index order. -/
def jacoDegList (n : ℕ) : List ℕ :=
  (jacoReachList n).zipIdx.map fun ⟨r, k⟩ ↦ (2 * (k + 1) - r) + (min n r - (k + 1))

theorem jacoDegList_eq_map_finRange (n : ℕ) :
    jacoDegList n = (List.finRange n).map (vertexDeg (jacoGraph n)) := by
  rw [jacoDegList, jacoReachList_eq_map_range]
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_range,
      List.getElem_finRange, Fin.cast_mk, vertexDeg_jacoGraph]
    have hlt := jacoInDeg_lt_self (i := k + 1) (by omega)
    have hsub : 2 * (k + 1) - jacoReach (k + 1) = jacoInDeg (k + 1) := by rw [jacoReach_def]; omega
    rw [hsub]

private theorem count_map_eq_length_filter {α : Type*} (f : α → ℕ) (d : ℕ) :
    ∀ l : List α, (l.map f).count d = (l.filter fun x ↦ f x == d).length
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, List.filter_cons]
    rcases eq_or_ne (f a) d with hEq | hNe
    · simp [hEq, count_map_eq_length_filter f d t]
    · rw [List.count_cons_of_ne hNe, beq_false_of_ne hNe]
      exact count_map_eq_length_filter f d t

theorem count_jacoDegList (n d : ℕ) :
    (jacoDegList n).count d = degMult (jacoGraph n) d := by
  classical
  rw [jacoDegList_eq_map_finRange, degMult_def, count_map_eq_length_filter]
  let Lf := (List.finRange n).filter (fun u : Fin n ↦ vertexDeg (jacoGraph n) u == d)
  have hnd : Lf.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext u; simp [Lf]

private theorem foldr_max_map_eq_toFinset_sup (f : ℕ → ℕ) :
    ∀ l : List ℕ, (l.map f).foldr max 0 = l.toFinset.sup f
  | [] => by simp
  | a :: t => by simp [foldr_max_map_eq_toFinset_sup f t]

private theorem curlingNumber_jacoGraph_eq_foldr_jacoDegList (n : ℕ) :
    curlingNumber (jacoGraph n) =
      ((jacoDegList n).map fun d ↦ (jacoDegList n).count d).foldr max 0 := by
  rw [foldr_max_map_eq_toFinset_sup]
  have hp : presentDegrees (jacoGraph n) = (jacoDegList n).toFinset := by
    ext d; rw [mem_presentDegrees_iff, ← count_jacoDegList, List.mem_toFinset, List.count_pos_iff]
  rw [curlingNumber_eq_sup_degMult, hp]
  exact Finset.sup_congr rfl fun d _ ↦ (count_jacoDegList n d).symm

private theorem identityCurlingCount_jacoGraph_eq_countP_range {n : ℕ} (hn : 1 ≤ n) :
    identityCurlingCount (jacoGraph n) =
      (List.range n).countP
        (fun d ↦ (jacoDegList n).count d == curlingNumber (jacoGraph n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hk_pos : 1 ≤ curlingNumber (jacoGraph n) := one_le_curlingNumber (jacoGraph n)
  let Lf := (List.range n).filter
    (fun d ↦ (jacoDegList n).count d == curlingNumber (jacoGraph n))
  have hnd : Lf.Nodup := List.Nodup.filter _ List.nodup_range
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd,
    identityCurlingCount_eq_card_filter]
  congr 1; ext d
  simp only [Lf, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
    count_jacoDegList, Finset.mem_filter, mem_presentDegrees_iff]
  refine ⟨fun ⟨hpos, hEq⟩ ↦ ⟨?_, hEq⟩, fun ⟨_, hEq⟩ ↦ ⟨by rw [hEq]; exact hk_pos, hEq⟩⟩
  obtain ⟨u, rfl⟩ := mem_presentDegrees_iff_exists.mp (mem_presentDegrees_iff.mpr hpos)
  simpa using vertexDeg_lt_card (jacoGraph n) u

theorem jacoDegList_one : jacoDegList 1 = [0] := by rfl
theorem jacoDegList_two : jacoDegList 2 = [1, 1] := by rfl
theorem jacoDegList_three : jacoDegList 3 = [1, 2, 1] := by rfl
theorem jacoDegList_four : jacoDegList 4 = [1, 2, 2, 1] := by rfl
theorem jacoDegList_five : jacoDegList 5 = [1, 2, 3, 2, 2] := by rfl
theorem jacoDegList_13 : jacoDegList 13 = [1, 2, 3, 4, 5, 6, 7, 8, 7, 7, 6, 5, 5] := by rfl

theorem jacoDegList_18 :
    jacoDegList 18 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 10, 10, 9, 9, 8, 7, 7] := by rfl

theorem jacoDegList_19 :
    jacoDegList 19 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11, 11, 10, 10, 9, 8, 8, 7] := by rfl

theorem jacoDegList_22 :
    jacoDegList 22 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 13, 13, 12, 11, 11, 10, 10, 9, 8] := by rfl

theorem jacoDegList_24 :
    jacoDegList 24 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 14, 13, 13, 12, 12, 11, 10, 10, 9] := by
  rfl

theorem jacoDegList_25 :
    jacoDegList 25 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 15, 14, 14, 13, 13, 12, 11, 11,
        10, 9] := by rfl

theorem curlingNumber_jacoGraph_zero : curlingNumber (jacoGraph 0) = 0 := by
  rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList]; rfl

theorem curlingNumber_jacoGraph_one : curlingNumber (jacoGraph 1) = 1 := by
  rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList, jacoDegList_one]; rfl

theorem curlingNumber_jacoGraph_two : curlingNumber (jacoGraph 2) = 2 := by
  rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList, jacoDegList_two]; rfl

theorem curlingNumber_jacoGraph_three : curlingNumber (jacoGraph 3) = 2 := by
  rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList, jacoDegList_three]; rfl

theorem curlingNumber_jacoGraph_four : curlingNumber (jacoGraph 4) = 2 := by
  rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList, jacoDegList_four]; rfl

theorem identityCurlingCount_jacoGraph_four : identityCurlingCount (jacoGraph 4) = 2 := by
  rw [identityCurlingCount_jacoGraph_eq_countP_range (by omega),
    curlingNumber_jacoGraph_four, jacoDegList_four]; rfl

theorem curlingIndex_jacoGraph_four : curlingIndex (jacoGraph 4) = 4 := by
  have : Nonempty (Fin 4) := ⟨0⟩
  rw [curlingIndex_eq_sum, identityCurlingCount_jacoGraph_four]; decide

theorem identityCurlingCount_jacoGraph_five : identityCurlingCount (jacoGraph 5) = 1 := by
  have hcn : curlingNumber (jacoGraph 5) = 3 := by
    rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList, jacoDegList_five]; rfl
  rw [identityCurlingCount_jacoGraph_eq_countP_range (by omega), hcn, jacoDegList_five]; rfl

theorem curlingNumber_jacoGraph_18 : curlingNumber (jacoGraph 18) = 3 := by
  rw [curlingNumber_jacoGraph_eq_foldr_jacoDegList, jacoDegList_18]; rfl

theorem identityCurlingCount_jacoGraph_18 : identityCurlingCount (jacoGraph 18) = 3 := by
  rw [identityCurlingCount_jacoGraph_eq_countP_range (by omega),
    curlingNumber_jacoGraph_18, jacoDegList_18]; rfl

/-- At $n = 18$, $J^*_{18}(1)$ has $\mathrm{ic}(J^*_{18}(1)) = 3$ and curling index
$\vartheta(J^*_{18}(1)) = 15$ (rather than $3 + 3! = 9$). -/
theorem curlingIndex_jacoGraph_18 : curlingIndex (jacoGraph 18) = 15 := by
  have : Nonempty (Fin 18) := ⟨0⟩
  rw [curlingIndex_eq_sum, identityCurlingCount_jacoGraph_18]; decide

/-! ### Exact curling number, identity curling subsequences, and monotonicity for $n \ge 5$ -/

private theorem jacoOutDegInf_le_pred {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    jacoOutDegInf i ≤ n - 1 := by
  have hmono : jacoOutDegInf i ≤ jacoOutDegInf n := jacoOutDegInf_mono hi
  have hin_pos : 0 < jacoInDeg n := by
    rw [jacoInDeg_eq_card_jacoReach (by omega), Finset.card_pos]
    refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
    have := succ_le_jacoReach (i := n - 1) (by omega); omega
  have hle := jacoInDeg_le_self n
  have hdefn := jacoOutDegInf_def n
  omega

private theorem jacoReach_sub_jacoOutDegInf_le {n i : ℕ}
    (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) (hreach : n + 1 ≤ jacoReach i) :
    1 ≤ n - jacoOutDegInf i ∧
      n - jacoOutDegInf i ≤ n ∧
      jacoReach (n - jacoOutDegInf i) ≤ n := by
  have hout_le : jacoOutDegInf i ≤ n - 1 := jacoOutDegInf_le_pred hn hin
  have hd1 : 1 ≤ n - jacoOutDegInf i := by omega
  refine ⟨hd1, Nat.sub_le _ _, ?_⟩
  have hex : ∃ k, 1 ≤ k ∧ n + 1 ≤ jacoReach k := ⟨i, hi1, hreach⟩
  classical
  set k := Nat.find hex
  have hk_spec : 1 ≤ k ∧ n + 1 ≤ jacoReach k := Nat.find_spec hex
  have hk_le_i : k ≤ i := Nat.find_min' hex ⟨hi1, hreach⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt2
    have hk1 : k = 1 := by omega
    have hr1 : n + 1 ≤ jacoReach 1 := hk1 ▸ hk_spec.2
    rw [jacoReach_one] at hr1; omega
  have hprev_le : jacoReach (k - 1) ≤ n := by
    by_contra hgt; exact Nat.find_min hex (m := k - 1) (by omega) ⟨by omega, by omega⟩
  have hout_k : jacoOutDegInf k ≤ jacoOutDegInf i := jacoOutDegInf_mono hk_le_i
  have hk_eq := jacoReach_eq_add_jacoOutDegInf k
  exact (jacoReach_le_jacoReach hd1 (by omega : n - jacoOutDegInf i ≤ k - 1)).trans hprev_le

private noncomputable def jacoLeftFiber (n d : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u : Fin n ↦
    jacoReach (u.val + 1) ≤ n ∧ vertexDeg (jacoGraph n) u = d

private noncomputable def jacoRightFiber (n d : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u : Fin n ↦
    n + 1 ≤ jacoReach (u.val + 1) ∧ vertexDeg (jacoGraph n) u = d

private theorem mem_jacoLeftFiber_iff {n d : ℕ} {u : Fin n} :
    u ∈ jacoLeftFiber n d ↔ jacoReach (u.val + 1) ≤ n ∧ vertexDeg (jacoGraph n) u = d := by
  classical simp [jacoLeftFiber]

private theorem mem_jacoRightFiber_iff {n d : ℕ} {u : Fin n} :
    u ∈ jacoRightFiber n d ↔ n + 1 ≤ jacoReach (u.val + 1) ∧ vertexDeg (jacoGraph n) u = d := by
  classical simp [jacoRightFiber]

private theorem degMult_jacoGraph_eq_add_fibers (n d : ℕ) :
    degMult (jacoGraph n) d = (jacoLeftFiber n d).card + (jacoRightFiber n d).card := by
  classical
  rw [degMult_def]
  have hunion :
      (Finset.univ.filter fun u : Fin n ↦ vertexDeg (jacoGraph n) u = d) =
        jacoLeftFiber n d ∪ jacoRightFiber n d := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_jacoLeftFiber_iff, mem_jacoRightFiber_iff]
    omega
  have hdisj : Disjoint (jacoLeftFiber n d) (jacoRightFiber n d) := by
    refine Finset.disjoint_left.mpr fun u h1 h2 ↦ ?_
    rw [mem_jacoLeftFiber_iff] at h1; rw [mem_jacoRightFiber_iff] at h2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private theorem card_jacoLeftFiber_le_one (n d : ℕ) : (jacoLeftFiber n d).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [mem_jacoLeftFiber_iff] at hu₁ hu₂
  have h1 := (vertexDeg_jacoGraph_eq_of_jacoReach_le hu₁.1).symm.trans hu₁.2
  have h2 := (vertexDeg_jacoGraph_eq_of_jacoReach_le hu₂.1).symm.trans hu₂.2
  exact Fin.ext (by omega)

private theorem exists_three_lt_of_two_lt_card {α : Type*} [LinearOrder α] {s : Finset α}
    (h : 2 < s.card) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a < b ∧ b < c := by
  let a := s.min' (Finset.card_pos.mp (by omega))
  have ha : a ∈ s := s.min'_mem _
  have hs1 : 1 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  let b := (s.erase a).min' (Finset.card_pos.mp (by omega))
  have hb1 : b ∈ s.erase a := (s.erase a).min'_mem _
  have hb : b ∈ s := Finset.mem_of_mem_erase hb1
  have hab : a < b := lt_of_le_of_ne (s.min'_le b hb) (Finset.ne_of_mem_erase hb1).symm
  have hs2 : 0 < ((s.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb1]; omega
  let c := ((s.erase a).erase b).min' (Finset.card_pos.mp hs2)
  have hc2 : c ∈ (s.erase a).erase b := ((s.erase a).erase b).min'_mem _
  have hc1 : c ∈ s.erase a := Finset.mem_of_mem_erase hc2
  have hc : c ∈ s := Finset.mem_of_mem_erase hc1
  have hbc : b < c :=
    lt_of_le_of_ne ((s.erase a).min'_le c hc1) (Finset.ne_of_mem_erase hc2).symm
  exact ⟨a, b, c, ha, hb, hc, hab, hbc⟩

private theorem card_jacoRightFiber_le_two (n d : ℕ) : (jacoRightFiber n d).card ≤ 2 := by
  rcases le_or_gt n 1 with hn1 | hn2
  · exact (Finset.card_le_univ _).trans (by simp; omega)
  · by_contra hgt
    obtain ⟨a, b, c, ha, _, hc, hab, hbc⟩ :=
      exists_three_lt_of_two_lt_card (s := jacoRightFiber n d) (by omega)
    rw [mem_jacoRightFiber_iff] at ha hc
    have hda :=
      (vertexDeg_jacoGraph_eq_of_le_jacoReach (by omega : n ≤ jacoReach (a.val + 1))).symm
    have hdc :=
      (vertexDeg_jacoGraph_eq_of_le_jacoReach (by omega : n ≤ jacoReach (c.val + 1))).symm
    rw [ha.2] at hda; rw [hc.2] at hdc
    have hoa_le := jacoOutDegInf_le_pred (i := a.val + 1) (by omega) a.isLt
    have hoc_le := jacoOutDegInf_le_pred (i := c.val + 1) (by omega) c.isLt
    have hout_eq : jacoOutDegInf (a.val + 1) = jacoOutDegInf (c.val + 1) := by omega
    have hac_ge : a.val + 3 ≤ c.val + 1 := by
      have : a.val < b.val := hab; have : b.val < c.val := hbc; omega
    have hm1 := jacoOutDegInf_mono (by omega : a.val + 1 ≤ a.val + 1 + 1)
    have hm2 := jacoOutDegInf_mono (by omega : a.val + 1 + 1 ≤ a.val + 1 + 2)
    have hm3 := jacoOutDegInf_mono (by omega : a.val + 1 + 2 ≤ c.val + 1)
    exact not_jacoOutDegInf_three_eq (i := a.val + 1) (by omega) ⟨by omega, by omega⟩

/-- Every degree multiplicity in any finite Jaco graph $J^*_n(1)$ is at most $3$. -/
theorem degMult_jacoGraph_le_three (n d : ℕ) : degMult (jacoGraph n) d ≤ 3 := by
  have := degMult_jacoGraph_eq_add_fibers n d
  have := card_jacoLeftFiber_le_one n d
  have := card_jacoRightFiber_le_two n d
  omega

/-- Every finite Jaco graph $J^*_n(1)$ has curling number at most $3$. -/
theorem curlingNumber_jacoGraph_le_three (n : ℕ) : curlingNumber (jacoGraph n) ≤ 3 := by
  rw [curlingNumber_eq_sup_degMult]
  exact Finset.sup_le fun d _ ↦ degMult_jacoGraph_le_three n d

/-- Asymptotic linear growth lower bound on forward reaches: $2 \cdot \mathrm{jacoReach}(k) \ge
3k + 3$ for all $k \ge 11$. -/
theorem three_mul_add_three_le_two_mul_jacoReach {k : ℕ} (hk : 11 ≤ k) :
    3 * k + 3 ≤ 2 * jacoReach k := by
  have hr11 : jacoReach 11 = 18 := jacoReach_small.2.2.2.2.1
  have hr12 : jacoReach 12 = 20 := jacoReach_small.2.2.2.2.2
  obtain ⟨m, rfl⟩ : ∃ m, k = 11 + m := ⟨k - 11, by omega⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simpa using by omega
    · change 3 * (11 + 1) + 3 ≤ 2 * jacoReach 12; omega
    · have hprev := ih m' (by omega) (by omega)
      have hstep := jacoReach_add_two_ge (i := 11 + m') (by omega)
      have hr_eq : jacoReach (11 + m' + 2) = jacoReach (11 + (m' + 1 + 1)) :=
        congrArg jacoReach (by omega)
      omega

private def jacoTripleSources (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun u ↦
    n + 1 ≤ jacoReach u ∧ jacoOutDegInf u = jacoOutDegInf (u + 1)

private theorem degMult_jacoGraph_eq_three_iff {n d : ℕ} (hn : 2 ≤ n) :
    degMult (jacoGraph n) d = 3 ↔
      ∃ u ∈ jacoTripleSources n, n - jacoOutDegInf u = d := by
  have hsum := degMult_jacoGraph_eq_add_fibers n d
  have hL_le := card_jacoLeftFiber_le_one n d
  have hR_le := card_jacoRightFiber_le_two n d
  constructor
  · intro hdeg3
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (jacoRightFiber n d).card)
    wlog hlt : v₁ < v₂ generalizing v₁ v₂
    · exact this v₂ hv₂ v₁ hv₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    rw [mem_jacoRightFiber_iff] at hv₁ hv₂
    have hd1 :=
      (vertexDeg_jacoGraph_eq_of_le_jacoReach (by omega : n ≤ jacoReach (v₁.val + 1))).symm
    have hd2 :=
      (vertexDeg_jacoGraph_eq_of_le_jacoReach (by omega : n ≤ jacoReach (v₂.val + 1))).symm
    rw [hv₁.2] at hd1; rw [hv₂.2] at hd2
    have ho1 := jacoOutDegInf_le_pred (i := v₁.val + 1) hn v₁.isLt
    have ho2 := jacoOutDegInf_le_pred (i := v₂.val + 1) hn v₂.isLt
    have hout_eq : jacoOutDegInf (v₁.val + 1) = jacoOutDegInf (v₂.val + 1) := by omega
    have hlt_val : v₁.val + 1 < v₂.val + 1 := Nat.add_lt_add_right hlt 1
    have hm1 := jacoOutDegInf_mono (by omega : v₁.val + 1 ≤ v₁.val + 1 + 1)
    have hm2 := jacoOutDegInf_mono (by omega : v₁.val + 1 + 1 ≤ v₂.val + 1)
    refine ⟨v₁.val + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩,
      hv₁.1, by omega⟩, hd1⟩
    exact lt_of_lt_of_le hlt_val v₂.isLt
  · rintro ⟨u, hu, rfl⟩
    simp only [jacoTripleSources, Finset.mem_filter, Finset.mem_Ico] at hu
    rcases hu with ⟨⟨hu1, hun⟩, hreach_u, hout_eq⟩
    have hbounds := jacoReach_sub_jacoOutDegInf_le hn hu1 hun.le hreach_u
    let wL : Fin n := ⟨n - jacoOutDegInf u - 1, by omega⟩
    have hwL_val : wL.val + 1 = n - jacoOutDegInf u := by simp [wL]; omega
    have hvL : wL ∈ jacoLeftFiber n (n - jacoOutDegInf u) := by
      rw [mem_jacoLeftFiber_iff]
      have hr : jacoReach (wL.val + 1) ≤ n := hwL_val ▸ hbounds.2.2
      exact ⟨hr, (vertexDeg_jacoGraph_eq_of_jacoReach_le hr).trans hwL_val⟩
    let wR1 : Fin n := ⟨u - 1, by omega⟩
    have hwR1_val : wR1.val + 1 = u := by simp [wR1]; omega
    have hvR1 : wR1 ∈ jacoRightFiber n (n - jacoOutDegInf u) := by
      rw [mem_jacoRightFiber_iff]
      have hr : n + 1 ≤ jacoReach (wR1.val + 1) := hwR1_val ▸ hreach_u
      exact ⟨hr, (vertexDeg_jacoGraph_eq_of_le_jacoReach (by omega)).trans (by rw [hwR1_val])⟩
    let wR2 : Fin n := ⟨u, hun⟩
    have hwR2_val : wR2.val + 1 = u + 1 := rfl
    have hvR2 : wR2 ∈ jacoRightFiber n (n - jacoOutDegInf u) := by
      rw [mem_jacoRightFiber_iff]
      have hr : n + 1 ≤ jacoReach (wR2.val + 1) := by
        rw [hwR2_val]; exact hreach_u.trans (jacoReach_le_jacoReach hu1 (by omega))
      exact ⟨hr, (vertexDeg_jacoGraph_eq_of_le_jacoReach (by omega)).trans
        (by rw [hwR2_val, ← hout_eq])⟩
    have hneR : wR1 ≠ wR2 := fun hEq ↦ by
      have h := congrArg Fin.val hEq; simp [wR1, wR2] at h; omega
    have hL1 : (jacoLeftFiber n (n - jacoOutDegInf u)).card = 1 :=
      le_antisymm hL_le (Finset.card_pos.mpr ⟨wL, hvL⟩)
    have hR2 : (jacoRightFiber n (n - jacoOutDegInf u)).card = 2 :=
      le_antisymm hR_le (Finset.one_lt_card.mpr ⟨wR1, hvR1, wR2, hvR2, hneR⟩)
    omega

private theorem card_degMult_eq_three_eq_tripleSources {n : ℕ} (hn : 2 ≤ n) :
    ((presentDegrees (jacoGraph n)).filter fun d ↦ degMult (jacoGraph n) d = 3).card =
      (jacoTripleSources n).card := by
  symm
  refine Finset.card_bij (fun u _ ↦ n - jacoOutDegInf u) ?_ ?_ ?_
  · intro u hu
    have hdeg3 : degMult (jacoGraph n) (n - jacoOutDegInf u) = 3 :=
      (degMult_jacoGraph_eq_three_iff hn).mpr ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨mem_presentDegrees_iff.mpr (by omega), hdeg3⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    by_contra hne
    wlog hlt : u₁ < u₂ generalizing u₁ u₂
    · exact this u₂ hu₂ u₁ hu₁ hEq.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    simp only [jacoTripleSources, Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
    have ho1 := jacoOutDegInf_le_pred hn hu₁.1.2.le
    have ho2 := jacoOutDegInf_le_pred hn hu₂.1.2.le
    have hout_eq : jacoOutDegInf u₁ = jacoOutDegInf u₂ := by omega
    have hm1 : jacoOutDegInf (u₁ + 1) ≤ jacoOutDegInf (u₁ + 2) := jacoOutDegInf_mono (by omega)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hlt2
    · rw [← hsucc] at hu₂
      exact not_jacoOutDegInf_three_eq hu₁.1.1 ⟨hu₁.2.2, hu₂.2.2⟩
    · have hm2 : jacoOutDegInf (u₁ + 2) ≤ jacoOutDegInf u₂ := jacoOutDegInf_mono hlt2
      exact not_jacoOutDegInf_three_eq hu₁.1.1 ⟨hu₁.2.2, by omega⟩
  · intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨u, hu, hEq⟩ := (degMult_jacoGraph_eq_three_iff hn).mp hd.2
    exact ⟨u, hu, hEq⟩

private theorem card_jacoTripleSources_le_succ {n : ℕ} (hn : 1 ≤ n) :
    (jacoTripleSources n).card ≤ (jacoTripleSources (n + 1)).card := by
  by_cases hall : ∀ u ∈ jacoTripleSources n, n + 2 ≤ jacoReach u
  · refine Finset.card_le_card fun u hu ↦ ?_
    have hreach := hall u hu
    simp only [jacoTripleSources, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
    exact ⟨⟨hu.1.1, by omega⟩, hreach, hu.2.2⟩
  · push Not at hall
    obtain ⟨u₀, hu₀, hlt_u₀⟩ := hall
    have hu₀_mem := hu₀
    simp only [jacoTripleSources, Finset.mem_filter, Finset.mem_Ico] at hu₀_mem
    rcases hu₀_mem with ⟨⟨hu₀1, hu₀n⟩, hr_ge, hout_u₀⟩
    have hr_u₀ : jacoReach u₀ = n + 1 := by omega
    have hu₀2 : 2 ≤ u₀ := by
      by_contra hlt2
      have hu1 : u₀ = 1 := by omega
      rw [hu1, jacoReach_one] at hr_u₀; omega
    have hu₀3 : 3 ≤ u₀ := by
      by_contra hlt3
      have hu2 : u₀ = 2 := by omega
      subst hu2; have := jacoReach_small.1; omega
    have hprev_hit : ∃ k ∈ Finset.Ico 1 (u₀ - 1), jacoReach k = u₀ - 1 := by
      by_contra hmiss; push Not at hmiss
      have hs := (jacoStep_of_forall_jacoReach_ne (i := u₀ - 1) (by omega) hmiss).2.1
      have hnot := not_jacoOutDegInf_three_eq (i := u₀ - 1) (by omega)
      rw [show u₀ - 1 + 1 = u₀ by omega] at hs hnot
      rw [show u₀ - 1 + 2 = u₀ + 1 by omega] at hnot
      exact hnot ⟨hs.symm, hout_u₀⟩
    have hr_prev : jacoReach (u₀ - 1) = n - 1 := by
      have hs := (jacoStep_of_exists_jacoReach_eq (i := u₀ - 1) (by omega) hprev_hit).2.2
      rw [show u₀ - 1 + 1 = u₀ by omega] at hs; omega
    have hn_miss : ∀ k ∈ Finset.Ico 1 n, jacoReach k ≠ n := by
      intro k hk; rw [Finset.mem_Ico] at hk
      rcases le_or_gt k (u₀ - 1) with hle | hgt
      · have := jacoReach_le_jacoReach hk.1 hle; omega
      · have := jacoReach_le_jacoReach hu₀1 (by omega : u₀ ≤ k); omega
    have hout_n : jacoOutDegInf n = jacoOutDegInf (n + 1) :=
      (jacoStep_of_forall_jacoReach_ne hn hn_miss).2.1.symm
    have hreach_n : n + 2 ≤ jacoReach n := by
      have := jacoReach_small.2.1
      have := jacoReach_eq_add_jacoOutDegInf 3
      have := jacoOutDegInf_mono (by omega : 3 ≤ n)
      have := jacoReach_eq_add_jacoOutDegInf n
      omega
    have hn_in_succ : n ∈ jacoTripleSources (n + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn, by omega⟩, hreach_n, hout_n⟩
    have hsub : insert n ((jacoTripleSources n).erase u₀) ⊆ jacoTripleSources (n + 1) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_erase] at hu
      rcases hu with rfl | ⟨hne_u₀, hu_in⟩
      · exact hn_in_succ
      · simp only [jacoTripleSources, Finset.mem_filter, Finset.mem_Ico] at hu_in ⊢
        have hne_r : jacoReach u ≠ jacoReach u₀ := fun hEq ↦
          hne_u₀ (jacoReach_strictMono.injOn hu_in.1.1 hu₀1 hEq)
        exact ⟨⟨hu_in.1.1, by omega⟩, by omega, hu_in.2.2⟩
    have hn_not_erase : n ∉ (jacoTripleSources n).erase u₀ := by simp [jacoTripleSources]
    have hcard_eq : (insert n ((jacoTripleSources n).erase u₀)).card =
        (jacoTripleSources n).card := by
      rw [Finset.card_insert_of_notMem hn_not_erase, Finset.card_erase_of_mem hu₀]
      have hpos : 1 ≤ (jacoTripleSources n).card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
      omega
    exact hcard_eq ▸ Finset.card_le_card hsub

private theorem card_jacoTripleSources_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (jacoTripleSources m).card ≤ (jacoTripleSources n).card := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (card_jacoTripleSources_le_succ (by omega))

private theorem one_le_card_jacoTripleSources {n : ℕ} (hn : 5 ≤ n) :
    1 ≤ (jacoTripleSources n).card := by
  have h5 : 1 ≤ (jacoTripleSources 5).card := by
    have hr4 : jacoReach 4 = 7 := jacoReach_small.2.2.1
    have hr5 : jacoReach 5 = 8 := jacoReach_small.2.2.2.1
    have he4 := jacoReach_eq_add_jacoOutDegInf 4
    have he5 := jacoReach_eq_add_jacoOutDegInf 5
    refine Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨by decide, by omega, ?_⟩⟩
    change jacoOutDegInf 4 = jacoOutDegInf 5; omega
  exact h5.trans (card_jacoTripleSources_mono (by omega) hn)

/-- For every $n \ge 5$, the finite Jaco graph $J^*_n(1)$ has curling number at least $3$. -/
theorem three_le_curlingNumber_jacoGraph {n : ℕ} (hn : 5 ≤ n) :
    3 ≤ curlingNumber (jacoGraph n) := by
  have hpos : 0 < ((presentDegrees (jacoGraph n)).filter
      fun d ↦ degMult (jacoGraph n) d = 3).card := by
    rw [card_degMult_eq_three_eq_tripleSources (by omega)]
    exact one_le_card_jacoTripleSources hn
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hd
  exact hd.2 ▸ degMult_le_curlingNumber (jacoGraph n) d

/-- For every $n \ge 5$, the finite Jaco graph $J^*_n(1)$ has curling number exactly $3$. -/
theorem curlingNumber_jacoGraph_eq_three {n : ℕ} (hn : 5 ≤ n) :
    curlingNumber (jacoGraph n) = 3 :=
  le_antisymm (curlingNumber_jacoGraph_le_three n) (three_le_curlingNumber_jacoGraph hn)

/-- Monotonicity of the number of identity curling subsequences $\mathrm{ic}(J^*_n(1))$ for
$5 \le m \le n$. -/
theorem identityCurlingCount_jacoGraph_mono {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) :
    identityCurlingCount (jacoGraph m) ≤ identityCurlingCount (jacoGraph n) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [identityCurlingCount_eq_card_filter, identityCurlingCount_eq_card_filter,
    curlingNumber_jacoGraph_eq_three hm, curlingNumber_jacoGraph_eq_three (hm.trans hmn),
    card_degMult_eq_three_eq_tripleSources (by omega),
    card_degMult_eq_three_eq_tripleSources (by omega)]
  exact card_jacoTripleSources_mono (by omega) hmn

/-- Existence and exact length-$3$ characterization of identity curling subsequences for every
finite Jaco graph $J^*_n(1)$ with $n \ge 5$. -/
theorem jacoGraph_identityCurlingSubsequences {n : ℕ} (hn : 5 ≤ n) :
    (∃ c, IsIdentityCurlingSubsequence (jacoGraph n) c) ∧
      ∀ c, IsIdentityCurlingSubsequence (jacoGraph n) c → c.length = 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcn : curlingNumber (jacoGraph n) = 3 := curlingNumber_jacoGraph_eq_three hn
  refine ⟨?_, ?_⟩
  · obtain ⟨d, hd, hmult⟩ := exists_degMult_eq_curlingNumber (jacoGraph n)
    exact ⟨List.replicate (curlingNumber (jacoGraph n)) d,
      isIdentityCurlingSubsequence_iff.mpr ⟨d, hd, hmult, rfl⟩⟩
  · intro c hc
    obtain ⟨d, _, _, rfl⟩ := isIdentityCurlingSubsequence_iff.mp hc
    rw [List.length_replicate, hcn]

/-- Complete piecewise determination of $\mathrm{cn}(J^*_n(1))$ across all $n \in \mathbb{N}$. -/
theorem curlingNumber_jacoGraph_eq (n : ℕ) :
    curlingNumber (jacoGraph n) =
      if n = 0 then 0 else if n = 1 then 1 else if n ≤ 4 then 2 else 3 := by
  rcases n with _ | _ | _ | _ | _ | m
  · exact curlingNumber_jacoGraph_zero
  · exact curlingNumber_jacoGraph_one
  · exact curlingNumber_jacoGraph_two
  · exact curlingNumber_jacoGraph_three
  · exact curlingNumber_jacoGraph_four
  · simpa [show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show ¬ (m + 5 ≤ 4) by omega]
      using curlingNumber_jacoGraph_eq_three (n := m + 5) (by omega)

/-- Every non-empty finite Jaco graph $J^*_n(1)$ ($n \ge 1$) satisfies
$1 \le \mathrm{cn}(J^*_n(1)) \le 3$. -/
theorem curlingNumber_jacoGraph_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ curlingNumber (jacoGraph n) ∧ curlingNumber (jacoGraph n) ≤ 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨one_le_curlingNumber (jacoGraph n), curlingNumber_jacoGraph_le_three n⟩

end Papers.arxiv_1506_00813
