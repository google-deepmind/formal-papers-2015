module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Ramprasad Saptharishi, "An
   exponential lower bound for homogeneous depth-5 circuits over finite fields",
   arXiv:1507.00177v1, https://arxiv.org/abs/1507.00177. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and binomial estimates for shifted partial derivative bounds

This module proves the elementary combinatorial inequalities used in Section 5 and Appendix A of
Kumar and Saptharishi (`arXiv:1507.00177v1`):
* Stronger Inclusion--Exclusion (Lemma A.2 and Corollary A.3) via Cauchy--Schwarz,
* Exponential-factorial ratio bounds `exp (-2 r^2 / N) ≤ N! / ((N - r)! * N^r) ≤ 1`,
* Explicit non-asymptotic and asymptotic binomial ratio bounds (Lemma A.6),
* Standard binomial upper bounds `Nat.choose n k ≤ (exp 1 * n / k) ^ k` and partial sums
  $\sum_{j=0}^t \binom{n}{j} \le (t + 1) \binom{n}{t}$ for $t \le n / 2$.
-/

public section

namespace Papers.arxiv_1507_00177

open Finset Real

/-! ### Stronger Inclusion--Exclusion (Lemma A.2 and Corollary A.3) -/

section InclusionExclusion

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Cauchy--Schwarz lower bound on the cardinality of a finite union of finite sets:
`S₁² ≤ |⋃ i ∈ I, A i| * (S₁ + S₂)`, where `S₁ = ∑ i, |A i|` and
`S₂ = ∑ i ≠ j, |A i ∩ A j|`. -/
theorem sq_sum_card_le_card_biUnion_mul (I : Finset ι) (A : ι → Finset α) :
    ((∑ i ∈ I, (A i).card : ℕ) : ℝ) ^ 2 ≤
      ((I.biUnion A).card : ℝ) *
        (((∑ i ∈ I, (A i).card : ℕ) : ℝ) +
          ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ)) := by
  classical
  set U := I.biUnion A
  let d : α → ℕ := fun x => (I.filter fun i => x ∈ A i).card
  have hS1 : (∑ i ∈ I, (A i).card) = ∑ x ∈ U, d x := by
    simp only [d, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, U, Finset.mem_biUnion]
    exact ⟨fun hx => ⟨⟨i, hi, hx⟩, hx⟩, fun hx => hx.2⟩
  have hS1S2 : (∑ i ∈ I, (A i).card) + (∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card) =
      ∑ x ∈ U, (d x) ^ 2 := by
    have hpair : ∑ x ∈ U, (d x) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, (A i ∩ A j).card := by
      have hd2 : ∀ x, (d x) ^ 2 = ∑ i ∈ I, ∑ j ∈ I, if x ∈ A i ∩ A j then 1 else 0 := by
        intro x
        simp only [d, sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul,
          Finset.mul_sum, Finset.mem_inter]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp_all
      simp_rw [hd2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter, U, Finset.mem_biUnion]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨i, hi, h.1⟩, h⟩⟩
    rw [hpair, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.add_sum_erase I (fun j => (A i ∩ A j).card) hi, Finset.inter_self]
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => (d x : ℝ))
  have hS1R : ((∑ i ∈ I, (A i).card : ℕ) : ℝ) = ∑ x ∈ U, (d x : ℝ) := by
    rw [hS1]; push_cast; rfl
  have hS1S2R : ((∑ i ∈ I, (A i).card : ℕ) : ℝ) +
      ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ) = ∑ x ∈ U, (d x : ℝ) ^ 2 := by
    rw [← Nat.cast_add, hS1S2, Nat.cast_sum]
    simp only [Nat.cast_pow]
  rw [hS1S2R, hS1R]
  exact hcs

/-- **Lemma A.2** (`main.tex:872-881`, Stronger Inclusion--Exclusion): if `λ ≥ 1` and
`∑_{i ≠ j} |A_i ∩ A_j| ≤ λ * ∑_i |A_i|`, then `|⋃_i A_i| ≥ (1 / (4 * λ)) * ∑_i |A_i|`. -/
theorem card_biUnion_ge_of_pairwise_le (I : Finset ι) (A : ι → Finset α) {lam : ℝ}
    (hlam : 1 ≤ lam)
    (hpair : ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ) ≤
      lam * ((∑ i ∈ I, (A i).card : ℕ) : ℝ)) :
    (1 / (4 * lam)) * ((∑ i ∈ I, (A i).card : ℕ) : ℝ) ≤ ((I.biUnion A).card : ℝ) := by
  set S1 : ℝ := ((∑ i ∈ I, (A i).card : ℕ) : ℝ)
  set S2 : ℝ := ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ)
  have hS1_nn : 0 ≤ S1 := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hS1_nn with h0 | hpos
  · rw [← h0, mul_zero]; exact Nat.cast_nonneg _
  have hcs := sq_sum_card_le_card_biUnion_mul I A
  have hle : S1 + S2 ≤ 4 * lam * S1 := by nlinarith
  have hmul : S1 ^ 2 ≤ ((I.biUnion A).card : ℝ) * (4 * lam * S1) :=
    hcs.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  have h4lam : 0 < 4 * lam := by linarith
  rw [one_div, inv_mul_le_iff₀ h4lam]
  have hmul' : S1 * S1 ≤ (4 * lam * ((I.biUnion A).card : ℝ)) * S1 := by
    calc S1 * S1 = S1 ^ 2 := (sq S1).symm
      _ ≤ ((I.biUnion A).card : ℝ) * (4 * lam * S1) := hmul
      _ = (4 * lam * ((I.biUnion A).card : ℝ)) * S1 := by ring
  exact le_of_mul_le_mul_right hmul' hpos

/-- **Corollary A.3** (`main.tex:882-888`): for any finite family of sets with `S₁ = ∑_i |A_i|` and
`S₂ = ∑_{i ≠ j} |A_i ∩ A_j|`, we have `|⋃_i A_i| ≥ (S₁ / 4) * min 1 (S₁ / S₂)` (and when `S₂ = 0`,
`|⋃_i A_i| ≥ S₁ / 4` directly from `S₁² ≤ |⋃ A_i| * (S₁ + S₂)`). -/
theorem card_biUnion_ge_min (I : Finset ι) (A : ι → Finset α)
    (hS2 : 0 < ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ)) :
    ((∑ i ∈ I, (A i).card : ℕ) : ℝ) / 4 *
      min 1 (((∑ i ∈ I, (A i).card : ℕ) : ℝ) /
        ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ)) ≤
      ((I.biUnion A).card : ℝ) := by
  set S1 : ℝ := ((∑ i ∈ I, (A i).card : ℕ) : ℝ)
  set S2 : ℝ := ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ)
  have hS1_nn : 0 ≤ S1 := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hS1_nn with h0 | hpos
  · rw [← h0, zero_div, zero_mul]; exact Nat.cast_nonneg _
  have hcs := sq_sum_card_le_card_biUnion_mul I A
  by_cases hle : S2 ≤ S1
  · have hmin : min 1 (S1 / S2) = 1 := min_eq_left ((one_le_div hS2).mpr hle)
    rw [hmin, mul_one]
    have h1 : S1 ^ 2 ≤ ((I.biUnion A).card : ℝ) * (4 * S1) :=
      hcs.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have h2 : S1 * S1 ≤ (4 * ((I.biUnion A).card : ℝ)) * S1 := by linarith [sq S1]
    have h3 : S1 ≤ 4 * ((I.biUnion A).card : ℝ) := le_of_mul_le_mul_right h2 hpos
    linarith
  · push Not at hle
    have hmin : min 1 (S1 / S2) = S1 / S2 := min_eq_right ((div_le_one hS2).mpr hle.le)
    rw [hmin]
    have h1 : S1 ^ 2 ≤ ((I.biUnion A).card : ℝ) * (4 * S2) :=
      hcs.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have h4S2 : 0 < 4 * S2 := by linarith
    calc S1 / 4 * (S1 / S2) = S1 ^ 2 / (4 * S2) := by ring
      _ ≤ ((I.biUnion A).card : ℝ) := (div_le_iff₀ h4S2).mpr (by linarith)

/-- Division-free form of Corollary A.3 (`main.tex:882-888`): for any finite family of sets with
`S₁ = ∑_i |A_i|` and `S₂ = ∑_{i ≠ j} |A_i ∩ A_j|`, if `S₁ > 0` then
`S₁² / (S₁ + S₂) ≤ |⋃_i A_i|`. -/
theorem sq_div_add_le_card_biUnion (I : Finset ι) (A : ι → Finset α)
    (hS1 : 0 < ((∑ i ∈ I, (A i).card : ℕ) : ℝ)) :
    ((∑ i ∈ I, (A i).card : ℕ) : ℝ) ^ 2 /
      (((∑ i ∈ I, (A i).card : ℕ) : ℝ) +
        ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ)) ≤
      ((I.biUnion A).card : ℝ) := by
  have hden : 0 < ((∑ i ∈ I, (A i).card : ℕ) : ℝ) +
      ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    linarith
  exact (div_le_iff₀ hden).mpr (sq_sum_card_le_card_biUnion_mul I A)

end InclusionExclusion

/-! ### Elementary exponential and factorial ratio bounds -/

section ExpFactorial

/-- For `x ∈ [0, 1/2]`, `exp (-2 * x) ≤ 1 - x`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : 1 + 2 * x + (2 * x) ^ 2 / 2 ≤ Real.exp (2 * x) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have h2 : (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) ≥ 1 := by
    nlinarith [sq_nonneg x]
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 hpos.le)
  rw [show (-2 * x : ℝ) = -(2 * x) by ring, Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)

/-- For `x ∈ [0, 1]`, `exp (x / 2) ≤ 1 + x`. -/
theorem exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have h4 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by linarith [Real.add_one_le_exp (-(x / 2))]
  have h5 : 0 < 1 - x / 2 := by linarith
  have h6 : Real.exp (x / 2) ≤ (1 - x / 2)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) h5, ← Real.exp_neg]
    exact h4
  refine h6.trans ?_
  rw [inv_le_iff_one_le_mul₀ h5]
  nlinarith

/-- For `N ≥ 1` and `r : ℕ` with `2 * r ≤ N`:
`exp (-2 * r^2 / N) ≤ (N! / ((N - r)! * N^r)) ≤ 1`. -/
theorem factorial_falling_ratio_bounds {N r : ℕ} (hN : 0 < N) (hr : 2 * r ≤ N) :
    Real.exp (-2 * (r : ℝ) ^ 2 / (N : ℝ)) ≤
      ((N.factorial : ℝ) / (((N - r).factorial : ℝ) * (N : ℝ) ^ r)) ∧
    ((N.factorial : ℝ) / (((N - r).factorial : ℝ) * (N : ℝ) ^ r)) ≤ 1 := by
  have hNr : r ≤ N := by omega
  have hprod : ((N.factorial : ℝ) / (((N - r).factorial : ℝ) * (N : ℝ) ^ r)) =
      ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (N : ℝ)) := by
    have hdesc : (N.factorial : ℝ) = ((N - r).factorial : ℝ) *
        ∏ j ∈ Finset.range r, ((N : ℝ) - (j : ℝ)) := by
      have hnat : ∀ k ≤ N, N.factorial = (N - k).factorial * ∏ j ∈ Finset.range k, (N - j) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hsub : N - k = (N - (k + 1)) + 1 := by omega
          have hfac : (N - k).factorial = (N - (k + 1)).factorial * (N - k) := by
            rw [hsub, Nat.factorial_succ, mul_comm]
          rw [ih (by omega), hfac, Finset.prod_range_succ]
          ring
      have hcast : ((N.factorial : ℕ) : ℝ) =
          (((N - r).factorial * ∏ j ∈ Finset.range r, (N - j) : ℕ) : ℝ) := by
        exact_mod_cast hnat r hNr
      push_cast at hcast
      rw [hcast]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
      exact Nat.cast_sub hjN
    rw [hdesc]
    have hfac_pos : (0 : ℝ) < ((N - r).factorial : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [mul_div_mul_left _ _ hfac_pos.ne']
    have hpow : (N : ℝ) ^ r = ∏ _j ∈ Finset.range r, (N : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [sub_div, div_self hN_pos.ne']
  rw [hprod]
  constructor
  · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hle : ∀ j ∈ Finset.range r,
        Real.exp (-2 * ((j : ℝ) / (N : ℝ))) ≤ 1 - (j : ℝ) / (N : ℝ) := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      have h1 : (j : ℝ) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNpos zero_lt_two]
        have : 2 * j ≤ N := by omega
        exact_mod_cast (by omega : j * 2 ≤ 1 * N)
      exact exp_neg_two_mul_le_one_sub (by positivity) h1
    have hprod_le : ∏ j ∈ Finset.range r, Real.exp (-2 * ((j : ℝ) / (N : ℝ))) ≤
        ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (N : ℝ)) :=
      Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) hle
    refine le_trans ?_ hprod_le
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ j ∈ Finset.range r, (-2 * ((j : ℝ) / (N : ℝ))) =
        -2 * ((∑ j ∈ Finset.range r, (j : ℝ)) / (N : ℝ)) := by
      rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [hsum]
    have htri : ∑ j ∈ Finset.range r, (j : ℝ) ≤ (r : ℝ) ^ 2 := by
      calc ∑ j ∈ Finset.range r, (j : ℝ)
          ≤ ∑ _j ∈ Finset.range r, (r : ℝ) :=
            Finset.sum_le_sum fun j hj => by exact_mod_cast (Finset.mem_range.mp hj).le
        _ = (r : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
    have hdiv : (∑ j ∈ Finset.range r, (j : ℝ)) / (N : ℝ) ≤ (r : ℝ) ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right htri hNpos.le
    linarith [show -2 * ((r : ℝ) ^ 2 / (N : ℝ)) = -2 * (r : ℝ) ^ 2 / (N : ℝ) by ring]
  · refine Finset.prod_le_one₀ (fun j hj => ?_) (fun j _ => ?_)
    · have hjN : j < N := by have := Finset.mem_range.mp hj; omega
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hjN.le)
      linarith
    · have : (0 : ℝ) ≤ (j : ℝ) / (N : ℝ) := by positivity
      linarith

/-- For `N ≥ 1` and `s : ℕ`:
`exp (-2 * s^2 / N) ≤ ((N! : ℝ) * (N : ℝ)^s / ((N + s)! : ℝ)) ≤ 1`. -/
theorem factorial_rising_ratio_bounds {N s : ℕ} (hN : 0 < N) :
    Real.exp (-2 * (s : ℝ) ^ 2 / (N : ℝ)) ≤
      ((N.factorial : ℝ) * (N : ℝ) ^ s / ((N + s).factorial : ℝ)) ∧
    ((N.factorial : ℝ) * (N : ℝ) ^ s / ((N + s).factorial : ℝ)) ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv : ((N + s).factorial : ℝ) / ((N.factorial : ℝ) * (N : ℝ) ^ s) =
      ∏ j ∈ Finset.range s, (1 + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    have hnat : (N + s).factorial = N.factorial * ∏ j ∈ Finset.range s, (N + (j + 1)) := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc, Nat.factorial_succ,
          mul_comm]
    have hcast : (((N + s).factorial : ℕ) : ℝ) =
        ((N.factorial : ℝ) * ∏ j ∈ Finset.range s, ((N : ℝ) + ((j + 1 : ℕ) : ℝ))) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add] using this
    rw [hcast]
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
    rw [mul_div_mul_left _ _ hfac_pos.ne']
    have hpow : (N : ℝ) ^ s = ∏ _j ∈ Finset.range s, (N : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [add_div, div_self hNpos.ne']
  have hprod_ge : 1 ≤ ∏ j ∈ Finset.range s, (1 + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    have h1 : ∀ j ∈ Finset.range s, (1 : ℝ) ≤ 1 + ((j + 1 : ℕ) : ℝ) / (N : ℝ) := fun j _ => by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
      linarith
    simpa [Finset.prod_const_one] using
      Finset.prod_le_prod₀ (s := Finset.range s) (f := fun _ => (1 : ℝ))
        (fun _ _ => zero_le_one) h1
  have hprod_le : ∏ j ∈ Finset.range s, (1 + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
      Real.exp (2 * (s : ℝ) ^ 2 / (N : ℝ)) := by
    calc ∏ j ∈ Finset.range s, (1 + ((j + 1 : ℕ) : ℝ) / (N : ℝ))
        ≤ ∏ j ∈ Finset.range s, Real.exp (((j + 1 : ℕ) : ℝ) / (N : ℝ)) :=
          Finset.prod_le_prod₀ (fun j _ => by positivity)
            (fun j _ => by linarith [Real.add_one_le_exp (((j + 1 : ℕ) : ℝ) / (N : ℝ))])
      _ = Real.exp (∑ j ∈ Finset.range s, ((j + 1 : ℕ) : ℝ) / (N : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * (s : ℝ) ^ 2 / (N : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          calc ∑ j ∈ Finset.range s, ((j + 1 : ℕ) : ℝ)
              ≤ ∑ _j ∈ Finset.range s, (s : ℝ) :=
                Finset.sum_le_sum fun j hj => by
                  have := Finset.mem_range.mp hj
                  exact_mod_cast (show j + 1 ≤ s by omega)
            _ = (s : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
            _ ≤ 2 * (s : ℝ) ^ 2 := by nlinarith [sq_nonneg (s : ℝ)]
  have hrec : (N.factorial : ℝ) * (N : ℝ) ^ s / ((N + s).factorial : ℝ) =
      (((N + s).factorial : ℝ) / ((N.factorial : ℝ) * (N : ℝ) ^ s))⁻¹ := by
    rw [inv_div]
  rw [hrec, hinv]
  constructor
  · rw [show -2 * (s : ℝ) ^ 2 / (N : ℝ) = -(2 * (s : ℝ) ^ 2 / (N : ℝ)) by ring, Real.exp_neg]
    exact inv_anti₀ (zero_lt_one.trans_le hprod_ge) hprod_le
  · exact inv_le_one_of_one_le₀ hprod_ge

/-- Unified integer-shift factorial ratio: for `N ≥ 1` and `r : ℤ` with `2 * |r| ≤ N`,
`exp (-2 * r^2 / N) ≤ (N! / ((N - r).toNat ! * N^r)) ≤ 1`. -/
theorem factorial_zpow_ratio_bounds {N : ℕ} {r : ℤ} (hN : 0 < N) (hr : 2 * r.natAbs ≤ N) :
    Real.exp (-2 * (r : ℝ) ^ 2 / (N : ℝ)) ≤
      ((N.factorial : ℝ) / ((((N : ℤ) - r).toNat.factorial : ℝ) * (N : ℝ) ^ r)) ∧
    ((N.factorial : ℝ) / ((((N : ℤ) - r).toNat.factorial : ℝ) * (N : ℝ) ^ r)) ≤ 1 := by
  cases r with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast] at hr ⊢
    have htoNat : ((N : ℤ) - (k : ℤ)).toNat = N - k := by omega
    rw [htoNat]
    simpa [zpow_natCast] using factorial_falling_ratio_bounds hN (by simpa using hr)
  | negSucc k =>
    set s := k + 1
    have htoNat : ((N : ℤ) - Int.negSucc k).toNat = N + s := by omega
    have hneg : ((Int.negSucc k : ℤ) : ℝ) = -(s : ℝ) := by
      simp [s, Int.negSucc_eq]
    have hzpow : (N : ℝ) ^ (Int.negSucc k) = ((N : ℝ) ^ s)⁻¹ := by
      rw [zpow_negSucc]
    rw [htoNat, hzpow, show ((N.factorial : ℝ) / (((N + s).factorial : ℝ) * ((N : ℝ) ^ s)⁻¹)) =
        (N.factorial : ℝ) * (N : ℝ) ^ s / ((N + s).factorial : ℝ) by field_simp, hneg, neg_sq]
    exact factorial_rising_ratio_bounds hN

end ExpFactorial

/-! ### Explicit binomial ratio approximation (Lemma A.6) -/

section BinomApprox

/-- **Explicit non-asymptotic Lemma A.6** (`main.tex:944-950`):
Let `n, l : ℕ` with `l ≤ n` and `a, b : ℤ` with `2 * |a| ≤ n`, `2 * |b| ≤ l`, and
`2 * |a - b| ≤ n - l`. Let `n' = (n - a).toNat`, `l' = (l - b).toNat`.
Then the binomial ratio $\binom{n - a}{\ell - b} / \binom{n}{\ell}$ is sandwiched tightly around
$\ell^b (n - \ell)^{a - b} / n^a$:
* upper bound: $\le \exp(2 a^2 / n) \cdot \ell^b (n - \ell)^{a - b} / n^a$,
* lower bound: $\ge \exp(-2 b^2 / \ell - 2 (a - b)^2 / (n - \ell)) \cdot
  \ell^b (n - \ell)^{a - b} / n^a$. -/
theorem choose_sub_sub_ratio_bounds {n l : ℕ} {a b : ℤ}
    (hn : 0 < n) (hl : 0 < l) (hnl : 0 < n - l)
    (ha : 2 * a.natAbs ≤ n) (hb : 2 * b.natAbs ≤ l) (hab : 2 * (a - b).natAbs ≤ n - l) :
    let n' := ((n : ℤ) - a).toNat
    let l' := ((l : ℤ) - b).toNat
    let base : ℝ := (l : ℝ) ^ b * ((n - l : ℕ) : ℝ) ^ (a - b) / (n : ℝ) ^ a
    Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ) - 2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ)) *
        base ≤ ((n'.choose l' : ℕ) : ℝ) / ((n.choose l : ℕ) : ℝ) ∧
    ((n'.choose l' : ℕ) : ℝ) / ((n.choose l : ℕ) : ℝ) ≤
      Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * base := by
  intro n' l' base
  have hln : l ≤ n := by omega
  have hl'n' : l' ≤ n' := by
    have : (a - b).natAbs ≤ n - l := by omega
    have : ((n : ℤ) - a) - ((l : ℤ) - b) = ((n - l : ℕ) : ℤ) - (a - b) := by omega
    omega
  have hn'l' : n' - l' = (((n - l : ℕ) : ℤ) - (a - b)).toNat := by omega
  have hchoose_eq : ((n'.choose l' : ℕ) : ℝ) / ((n.choose l : ℕ) : ℝ) =
      (((n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ)) *
        ((l.factorial : ℝ) / ((l'.factorial : ℝ) * (l : ℝ) ^ b)) *
        (((n - l).factorial : ℝ) / (((n' - l').factorial : ℝ) * ((n - l : ℕ) : ℝ) ^ (a - b)))) *
        base := by
    have hc1 : ((n.choose l : ℕ) : ℝ) =
        (n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - l).factorial : ℝ)) := by
      have h := Nat.choose_mul_factorial_mul_factorial hln
      have hc : ((n.choose l : ℕ) : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast h
      have hden : (l.factorial : ℝ) * ((n - l).factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hden]
      linarith
    have hc2 : ((n'.choose l' : ℕ) : ℝ) =
        (n'.factorial : ℝ) / ((l'.factorial : ℝ) * ((n' - l').factorial : ℝ)) := by
      have h := Nat.choose_mul_factorial_mul_factorial hl'n'
      have hc : ((n'.choose l' : ℕ) : ℝ) * (l'.factorial : ℝ) * ((n' - l').factorial : ℝ) =
          (n'.factorial : ℝ) := by exact_mod_cast h
      have hden : (l'.factorial : ℝ) * ((n' - l').factorial : ℝ) ≠ 0 := by positivity
      rw [eq_div_iff hden]
      linarith
    rw [hc1, hc2]
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((n - l).factorial : ℝ) ≠ 0 := by positivity
    have h4 : (l'.factorial : ℝ) ≠ 0 := by positivity
    have h5 : ((n' - l').factorial : ℝ) ≠ 0 := by positivity
    have h6 : (n : ℝ) ^ a ≠ 0 := by positivity
    have h7 : (l : ℝ) ^ b ≠ 0 := by positivity
    have h8 : ((n - l : ℕ) : ℝ) ^ (a - b) ≠ 0 := by positivity
    dsimp only [base]
    field_simp
  have hfa := factorial_zpow_ratio_bounds (N := n) (r := a) hn ha
  have hfb := factorial_zpow_ratio_bounds (N := l) (r := b) hl hb
  have hfab := factorial_zpow_ratio_bounds (N := n - l) (r := a - b) hnl hab
  have hbase_pos : 0 < base := by
    dsimp only [base]
    have h1 : (0 : ℝ) < (l : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  have hfa_inv : 1 ≤ (n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ) ∧
      (n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ) ≤
        Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) := by
    have hrew : (n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ) =
        ((n.factorial : ℝ) / ((n'.factorial : ℝ) * (n : ℝ) ^ a))⁻¹ := by
      rw [inv_div]
    rw [hrew]
    have hpos : 0 < (n.factorial : ℝ) / ((n'.factorial : ℝ) * (n : ℝ) ^ a) := by
      have : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
    constructor
    · exact one_le_inv₀ hpos |>.mpr hfa.2
    · rw [show 2 * (a : ℝ) ^ 2 / (n : ℝ) = -(-2 * (a : ℝ) ^ 2 / (n : ℝ)) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hfa.1
  rw [hchoose_eq, hn'l']
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hbase_pos.le
    calc Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ) -
            2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ))
        = 1 * Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ)) *
            Real.exp (-2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ)) := by
          rw [one_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ ((n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ)) *
            ((l.factorial : ℝ) / ((l'.factorial : ℝ) * (l : ℝ) ^ b)) *
            (((n - l).factorial : ℝ) /
              (((((n - l : ℕ) : ℤ) - (a - b)).toNat.factorial : ℝ) *
                ((n - l : ℕ) : ℝ) ^ (a - b))) := by
          have h1 : 1 * Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ)) ≤
              ((n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ)) *
                ((l.factorial : ℝ) / ((l'.factorial : ℝ) * (l : ℝ) ^ b)) :=
            mul_le_mul hfa_inv.1 hfb.1 (Real.exp_pos _).le (zero_le_one.trans hfa_inv.1)
          exact mul_le_mul h1 hfab.1 (Real.exp_pos _).le
            (mul_nonneg (zero_le_one.trans hfa_inv.1) (by positivity))
  · refine mul_le_mul_of_nonneg_right ?_ hbase_pos.le
    calc ((n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ)) *
          ((l.factorial : ℝ) / ((l'.factorial : ℝ) * (l : ℝ) ^ b)) *
          (((n - l).factorial : ℝ) /
            (((((n - l : ℕ) : ℤ) - (a - b)).toNat.factorial : ℝ) *
              ((n - l : ℕ) : ℝ) ^ (a - b)))
        ≤ Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * 1 * 1 := by
          have h1 : ((n'.factorial : ℝ) * (n : ℝ) ^ a / (n.factorial : ℝ)) *
              ((l.factorial : ℝ) / ((l'.factorial : ℝ) * (l : ℝ) ^ b)) ≤
              Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) * 1 :=
            mul_le_mul hfa_inv.2 hfb.2 (by positivity) (Real.exp_pos _).le
          exact mul_le_mul h1 hfab.2 (by positivity) (by positivity)
      _ = Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) := by ring

/-- Exact identity relating `(1 - ε)^b * (1 + ε)^(a - b)` to `(1 + ε)^(a - 2b) * (1 - ε²)^b`,
and explicit bounds for `ε ∈ [0, 1/2]`. -/
theorem one_sub_pow_mul_one_add_pow_bounds {ε : ℝ} {a b : ℤ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2) * (1 + ε) ^ (a - 2 * b) ≤
      (1 - ε) ^ b * (1 + ε) ^ (a - b) ∧
    (1 - ε) ^ b * (1 + ε) ^ (a - b) ≤
      Real.exp (2 * (b.natAbs : ℝ) * ε ^ 2) * (1 + ε) ^ (a - 2 * b) := by
  have h1p : (0 : ℝ) < 1 + ε := by linarith
  have h1m : (0 : ℝ) < 1 - ε := by linarith
  have h1s : (0 : ℝ) < 1 - ε ^ 2 := by nlinarith
  have hid : (1 - ε) ^ b * (1 + ε) ^ (a - b) = (1 - ε ^ 2) ^ b * (1 + ε) ^ (a - 2 * b) := by
    have hfac : 1 - ε ^ 2 = (1 - ε) * (1 + ε) := by ring
    rw [hfac, mul_zpow, mul_assoc, ← zpow_add₀ h1p.ne']
    congr 2
    ring
  rw [hid]
  have hsq : ε ^ 2 ≤ 1 / 2 := by nlinarith
  have hlow1 : Real.exp (-2 * ε ^ 2) ≤ 1 - ε ^ 2 :=
    exp_neg_two_mul_le_one_sub (sq_nonneg ε) hsq
  have hhi1 : 1 - ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε]
  have hpos_pow : 0 < (1 + ε) ^ (a - 2 * b) := zpow_pos h1p _
  constructor
  · refine mul_le_mul_of_nonneg_right ?_ hpos_pow.le
    cases b with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast]
      calc Real.exp (-2 * (k : ℝ) * ε ^ 2)
          = (Real.exp (-2 * ε ^ 2)) ^ k := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - ε ^ 2) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le hlow1 k
    | negSucc k =>
      set s := k + 1
      have h1 : 1 ≤ ((1 - ε ^ 2) ^ s)⁻¹ :=
        one_le_inv₀ (pow_pos h1s s) |>.mpr (pow_le_one₀ h1s.le hhi1)
      calc Real.exp (-2 * (Int.negSucc k).natAbs * ε ^ 2)
          ≤ 1 := Real.exp_le_one_iff.mpr
            (by nlinarith [Nat.cast_nonneg (α := ℝ) (Int.negSucc k).natAbs, sq_nonneg ε])
        _ ≤ ((1 - ε ^ 2) ^ s)⁻¹ := h1
        _ = (1 - ε ^ 2) ^ Int.negSucc k := (zpow_negSucc _ _).symm
  · refine mul_le_mul_of_nonneg_right ?_ hpos_pow.le
    cases b with
    | ofNat k =>
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast]
      calc (1 - ε ^ 2) ^ k ≤ 1 := pow_le_one₀ h1s.le hhi1
        _ ≤ Real.exp (2 * (k : ℝ) * ε ^ 2) := Real.one_le_exp (by positivity)
    | negSucc k =>
      set s := k + 1
      have hnatabs : ((Int.negSucc k).natAbs : ℝ) = (s : ℝ) := by simp [s]
      rw [zpow_negSucc, hnatabs]
      have hpow : Real.exp (-2 * (s : ℝ) * ε ^ 2) ≤ (1 - ε ^ 2) ^ s := by
        calc Real.exp (-2 * (s : ℝ) * ε ^ 2)
            = (Real.exp (-2 * ε ^ 2)) ^ s := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - ε ^ 2) ^ s := pow_le_pow_left₀ (Real.exp_pos _).le hlow1 s
      rw [show (2 * (s : ℝ) * ε ^ 2) = -(-2 * (s : ℝ) * ε ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hpow

/-- **Lemma A.6** (`main.tex:944-950`) with explicit `±1` rounding slack on `l ≈ (n/2)(1 - ε)`.
When `|l - (n/2)(1 - ε)| ≤ 1`, `0 ≤ ε ≤ 1/4`, `n ≥ 16`, and `2 * |a|, 2 * |b|, 2 * |a - b|` are
bounded appropriately, the ratio `choose (n - a) (l - b) / choose n l` is bounded above and below
by `2^(-a) * (1 + ε)^(a - 2b)` up to explicit exponential factors. -/
theorem binom_approx_explicit {n l : ℕ} {a b : ℤ} {ε : ℝ}
    (hn : 16 ≤ n) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hl_lo : (n : ℝ) / 2 * (1 - ε) - 1 ≤ (l : ℝ))
    (hl_hi : (l : ℝ) ≤ (n : ℝ) / 2 * (1 - ε) + 1)
    (ha : 2 * a.natAbs ≤ n) (hb : 2 * b.natAbs ≤ l) (hab : 2 * (a - b).natAbs ≤ n - l) :
    let n' := ((n : ℤ) - a).toNat
    let l' := ((l : ℤ) - b).toNat
    let ideal : ℝ := (2 : ℝ) ^ (-a) * (1 + ε) ^ (a - 2 * b)
    let err : ℝ := 2 * (a : ℝ) ^ 2 / (n : ℝ) + 2 * (b : ℝ) ^ 2 / (l : ℝ) +
      2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ) +
      2 * (b.natAbs : ℝ) * ε ^ 2 +
      4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)
    Real.exp (-err) * ideal ≤ ((n'.choose l' : ℕ) : ℝ) / ((n.choose l : ℕ) : ℝ) ∧
    ((n'.choose l' : ℕ) : ℝ) / ((n.choose l : ℕ) : ℝ) ≤ Real.exp err * ideal := by
  intro n' l' ideal err
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hl_pos_R : (n : ℝ) / 4 ≤ (l : ℝ) := by
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hnl_pos_R : (n : ℝ) / 4 ≤ ((n - l : ℕ) : ℝ) := by
    have hln : l ≤ n := by
      have : (l : ℝ) ≤ (n : ℝ) := by
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hln]
    have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hl_pos : 0 < l := by
    have : (0 : ℝ) < (l : ℝ) := by linarith
    exact_mod_cast this
  have hnl_pos : 0 < n - l := by
    have : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hmain := choose_sub_sub_ratio_bounds (by omega) hl_pos hnl_pos ha hb hab
  -- Compare `l` to `(n/2)(1 - ε)` and `n - l` to `(n/2)(1 + ε)`
  have h1m_pos : (0 : ℝ) < (n : ℝ) / 2 * (1 - ε) := by nlinarith
  have h1p_pos : (0 : ℝ) < (n : ℝ) / 2 * (1 + ε) := by nlinarith
  have hln : l ≤ n := by omega
  have hnl_lo : (n : ℝ) / 2 * (1 + ε) - 1 ≤ ((n - l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hln]; linarith
  have hnl_hi : ((n - l : ℕ) : ℝ) ≤ (n : ℝ) / 2 * (1 + ε) + 1 := by
    rw [Nat.cast_sub hln]; linarith
  -- Bound `x / y` when `|x - y| ≤ 1` and `y ≥ n / 3`:
  have hratio_bnd : ∀ {x y : ℝ} {k : ℤ}, (n : ℝ) / 3 ≤ y → y - 1 ≤ x → x ≤ y + 1 →
      Real.exp (-4 * (k.natAbs : ℝ) / (n : ℝ)) ≤ (x / y) ^ k ∧
      (x / y) ^ k ≤ Real.exp (4 * (k.natAbs : ℝ) / (n : ℝ)) := by
    intro x y k hy hlo hhi
    have hy_pos : 0 < y := by linarith
    have hx_pos : 0 < x := by
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : 1 - 3 / (n : ℝ) ≤ x / y := by
      rw [le_div_iff₀ hy_pos]
      have h3y : 1 ≤ (3 : ℝ) / (n : ℝ) * y := by
        rw [div_mul_eq_mul_div, one_le_div hn_pos]; linarith
      linarith
    have h2 : x / y ≤ 1 + 3 / (n : ℝ) := by
      rw [div_le_iff₀ hy_pos]
      have h3y : 1 ≤ (3 : ℝ) / (n : ℝ) * y := by
        rw [div_mul_eq_mul_div, one_le_div hn_pos]; linarith
      linarith
    have h3n_le : (3 : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_le_div_iff₀ hn_pos zero_lt_two]; linarith
    have hlow_step : Real.exp (-4 / (n : ℝ)) ≤ x / y := by
      have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : 1 ≤ (1 - 3 / (n : ℝ)) * Real.exp (4 / (n : ℝ)) := by
        have hstep : 1 + 4 / (n : ℝ) ≤ Real.exp (4 / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (4 / (n : ℝ))]
        have hpos1 : 0 ≤ 1 - 3 / (n : ℝ) := by linarith
        have hprod : 1 ≤ (1 - 3 / (n : ℝ)) * (1 + 4 / (n : ℝ)) := by
          have : (1 - 3 / (n : ℝ)) * (1 + 4 / (n : ℝ)) - 1 =
              ((n : ℝ) - 12) / (n : ℝ) ^ 2 := by field_simp; ring
          have hn12 : (0 : ℝ) ≤ (n : ℝ) - 12 := by linarith
          have hnn : 0 ≤ ((n : ℝ) - 12) / (n : ℝ) ^ 2 := by positivity
          linarith
        exact hprod.trans (mul_le_mul_of_nonneg_left hstep hpos1)
      have hexp : Real.exp (-4 / (n : ℝ)) ≤ 1 - 3 / (n : ℝ) := by
        rw [show (-4 / (n : ℝ)) = -(4 / (n : ℝ)) by ring, Real.exp_neg,
          inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
        linarith
      exact hexp.trans h1
    have hhi_step : x / y ≤ Real.exp (4 / (n : ℝ)) := by
      have : 1 + 3 / (n : ℝ) ≤ Real.exp (3 / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (3 / (n : ℝ))]
      have : Real.exp (3 / (n : ℝ)) ≤ Real.exp (4 / (n : ℝ)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) hn_pos.le)
      linarith
    cases k with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast]
      constructor
      · calc Real.exp (-4 * (m : ℝ) / (n : ℝ))
            = (Real.exp (-4 / (n : ℝ))) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (x / y) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hlow_step m
      · calc (x / y) ^ m ≤ (Real.exp (4 / (n : ℝ))) ^ m :=
              pow_le_pow_left₀ (div_pos hx_pos hy_pos).le hhi_step m
          _ = Real.exp (4 * (m : ℝ) / (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    | negSucc m =>
      set s := m + 1
      have hna : ((Int.negSucc m).natAbs : ℝ) = (s : ℝ) := by simp [s]
      rw [zpow_negSucc, hna]
      constructor
      · rw [show -4 * (s : ℝ) / (n : ℝ) = -(4 * (s : ℝ) / (n : ℝ)) by ring, Real.exp_neg]
        refine inv_anti₀ (pow_pos (div_pos hx_pos hy_pos) s) ?_
        calc (x / y) ^ s ≤ (Real.exp (4 / (n : ℝ))) ^ s :=
              pow_le_pow_left₀ (div_pos hx_pos hy_pos).le hhi_step s
          _ = Real.exp (4 * (s : ℝ) / (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      · rw [show 4 * (s : ℝ) / (n : ℝ) = -(-4 * (s : ℝ) / (n : ℝ)) by ring, Real.exp_neg]
        refine inv_anti₀ (Real.exp_pos _) ?_
        calc Real.exp (-4 * (s : ℝ) / (n : ℝ))
            = (Real.exp (-4 / (n : ℝ))) ^ s := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (x / y) ^ s := pow_le_pow_left₀ (Real.exp_pos _).le hlow_step s
  have hrl := hratio_bnd (x := (l : ℝ)) (y := (n : ℝ) / 2 * (1 - ε)) (k := b)
    (by nlinarith) hl_lo hl_hi
  have hrnl := hratio_bnd (x := ((n - l : ℕ) : ℝ)) (y := (n : ℝ) / 2 * (1 + ε)) (k := a - b)
    (by nlinarith) hnl_lo hnl_hi
  have hbase_eq : (l : ℝ) ^ b * ((n - l : ℕ) : ℝ) ^ (a - b) / (n : ℝ) ^ a =
      ((l : ℝ) / ((n : ℝ) / 2 * (1 - ε))) ^ b *
        (((n - l : ℕ) : ℝ) / ((n : ℝ) / 2 * (1 + ε))) ^ (a - b) *
        ((2 : ℝ) ^ (-a) * ((1 - ε) ^ b * (1 + ε) ^ (a - b))) := by
    have h1m : (0 : ℝ) < 1 - ε := by linarith
    have h1p : (0 : ℝ) < 1 + ε := by linarith
    have h1 : (n : ℝ) ^ b * (n : ℝ) ^ (a - b) = (n : ℝ) ^ a := by
      rw [← zpow_add₀ hn_pos.ne']; congr 1; ring
    have h2 : (2 : ℝ) ^ b * (2 : ℝ) ^ (a - b) = (2 : ℝ) ^ a := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    rw [div_zpow, div_zpow, mul_zpow, mul_zpow, div_zpow, div_zpow, zpow_neg]
    have h3 : (1 - ε) ^ b ≠ 0 := (zpow_pos h1m b).ne'
    have h4 : (1 + ε) ^ (a - b) ≠ 0 := (zpow_pos h1p (a - b)).ne'
    have h5 : (n : ℝ) ^ a ≠ 0 := (zpow_pos hn_pos a).ne'
    have h6 : (2 : ℝ) ^ a ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) a).ne'
    have h7 : (n : ℝ) ^ b ≠ 0 := (zpow_pos hn_pos b).ne'
    have h8 : (n : ℝ) ^ (a - b) ≠ 0 := (zpow_pos hn_pos (a - b)).ne'
    have h9 : (2 : ℝ) ^ b ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) b).ne'
    have h10 : (2 : ℝ) ^ (a - b) ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) (a - b)).ne'
    field_simp
    calc (n : ℝ) ^ b * (n : ℝ) ^ (a - b) * (2 : ℝ) ^ a
        = (n : ℝ) ^ a * ((2 : ℝ) ^ b * (2 : ℝ) ^ (a - b)) := by rw [h1, h2]
      _ = (n : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ (a - b) := by ring
  have h1pm := one_sub_pow_mul_one_add_pow_bounds (a := a) (b := b) hε0 (by linarith)
  have hideal_pos : 0 < ideal := by
    dsimp only [ideal]
    have : (0 : ℝ) < 1 + ε := by linarith
    positivity
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (-a) := zpow_pos (by norm_num) _
  constructor
  · refine le_trans ?_ hmain.1
    rw [hbase_eq]
    have hstep1 : Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2) * ideal ≤
        (2 : ℝ) ^ (-a) * ((1 - ε) ^ b * (1 + ε) ^ (a - b)) := by
      dsimp only [ideal]
      calc Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2) * ((2 : ℝ) ^ (-a) * (1 + ε) ^ (a - 2 * b))
          = (2 : ℝ) ^ (-a) * (Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2) * (1 + ε) ^ (a - 2 * b)) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1pm.1 h2a_pos.le
    have hstep2 : Real.exp (-4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) ≤
        ((l : ℝ) / ((n : ℝ) / 2 * (1 - ε))) ^ b *
          (((n - l : ℕ) : ℝ) / ((n : ℝ) / 2 * (1 + ε))) ^ (a - b) := by
      calc Real.exp (-4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ))
          = Real.exp (-4 * (b.natAbs : ℝ) / (n : ℝ)) *
              Real.exp (-4 * ((a - b).natAbs : ℝ) / (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul hrl.1 hrnl.1 (Real.exp_pos _).le
            (zpow_nonneg (div_nonneg (Nat.cast_nonneg _) h1m_pos.le) _)
    have hstep3 : Real.exp (-err) ≤
        Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ) -
          2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ)) *
        Real.exp (-4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) *
        Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha2 : 0 ≤ 2 * (a : ℝ) ^ 2 / (n : ℝ) := by positivity
      dsimp only [err]
      have hdiff : (-2 * (b : ℝ) ^ 2 / (l : ℝ) -
          2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ) +
          -4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ) +
          -2 * (b.natAbs : ℝ) * ε ^ 2) -
          -(2 * (a : ℝ) ^ 2 / (n : ℝ) + 2 * (b : ℝ) ^ 2 / (l : ℝ) +
            2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ) +
            2 * (b.natAbs : ℝ) * ε ^ 2 +
            4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) =
          2 * (a : ℝ) ^ 2 / (n : ℝ) := by ring
      linarith
    calc Real.exp (-err) * ideal
        ≤ (Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ) -
            2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ)) *
          Real.exp (-4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) *
          Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2)) * ideal :=
          mul_le_mul_of_nonneg_right hstep3 hideal_pos.le
      _ = Real.exp (-2 * (b : ℝ) ^ 2 / (l : ℝ) -
            2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ)) *
          (Real.exp (-4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) *
            (Real.exp (-2 * (b.natAbs : ℝ) * ε ^ 2) * ideal)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul hstep2 hstep1 (by positivity)
            (mul_nonneg (zpow_nonneg (div_nonneg (Nat.cast_nonneg _) h1m_pos.le) _)
              (zpow_nonneg (div_nonneg (Nat.cast_nonneg _) h1p_pos.le) _))
  · refine hmain.2.trans ?_
    rw [hbase_eq]
    have hstep1 : (2 : ℝ) ^ (-a) * ((1 - ε) ^ b * (1 + ε) ^ (a - b)) ≤
        Real.exp (2 * (b.natAbs : ℝ) * ε ^ 2) * ideal := by
      dsimp only [ideal]
      calc (2 : ℝ) ^ (-a) * ((1 - ε) ^ b * (1 + ε) ^ (a - b))
          ≤ (2 : ℝ) ^ (-a) * (Real.exp (2 * (b.natAbs : ℝ) * ε ^ 2) * (1 + ε) ^ (a - 2 * b)) :=
            mul_le_mul_of_nonneg_left h1pm.2 h2a_pos.le
        _ = _ := by ring
    have hstep2 : ((l : ℝ) / ((n : ℝ) / 2 * (1 - ε))) ^ b *
          (((n - l : ℕ) : ℝ) / ((n : ℝ) / 2 * (1 + ε))) ^ (a - b) ≤
        Real.exp (4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) := by
      calc ((l : ℝ) / ((n : ℝ) / 2 * (1 - ε))) ^ b *
            (((n - l : ℕ) : ℝ) / ((n : ℝ) / 2 * (1 + ε))) ^ (a - b)
          ≤ Real.exp (4 * (b.natAbs : ℝ) / (n : ℝ)) *
              Real.exp (4 * ((a - b).natAbs : ℝ) / (n : ℝ)) :=
            mul_le_mul hrl.2 hrnl.2
              (zpow_nonneg (div_nonneg (Nat.cast_nonneg _) h1p_pos.le) _) (Real.exp_pos _).le
        _ = Real.exp (4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hstep3 : Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) *
        Real.exp (4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) *
        Real.exp (2 * (b.natAbs : ℝ) * ε ^ 2) ≤ Real.exp err := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hb2 : 0 ≤ 2 * (b : ℝ) ^ 2 / (l : ℝ) := by positivity
      have hab2 : 0 ≤ 2 * ((a - b : ℤ) : ℝ) ^ 2 / ((n - l : ℕ) : ℝ) := by positivity
      dsimp only [err]
      linarith
    calc Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) *
          (((l : ℝ) / ((n : ℝ) / 2 * (1 - ε))) ^ b *
            (((n - l : ℕ) : ℝ) / ((n : ℝ) / 2 * (1 + ε))) ^ (a - b) *
            ((2 : ℝ) ^ (-a) * ((1 - ε) ^ b * (1 + ε) ^ (a - b))))
        ≤ Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) *
          (Real.exp (4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) *
            (Real.exp (2 * (b.natAbs : ℝ) * ε ^ 2) * ideal)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul hstep2 hstep1
            (mul_nonneg h2a_pos.le (mul_nonneg (zpow_nonneg (by linarith) _)
              (zpow_nonneg (by linarith) _)))
            (Real.exp_pos _).le
      _ = (Real.exp (2 * (a : ℝ) ^ 2 / (n : ℝ)) *
            Real.exp (4 * ((b.natAbs : ℝ) + ((a - b).natAbs : ℝ)) / (n : ℝ)) *
            Real.exp (2 * (b.natAbs : ℝ) * ε ^ 2)) * ideal := by ring
      _ ≤ Real.exp err * ideal := mul_le_mul_of_nonneg_right hstep3 hideal_pos.le

end BinomApprox

/-! ### Standard binomial sum and upper bounds -/

section BinomHelpers

/-- For `j ≤ t` with `2 * t ≤ n`, `n.choose j ≤ n.choose t`. -/
theorem choose_le_choose_of_le_half {n j t : ℕ} (ht : 2 * t ≤ n) (hjt : j ≤ t) :
    n.choose j ≤ n.choose t := by
  have hstep : ∀ k, 2 * (k + 1) ≤ n → n.choose k ≤ n.choose (k + 1) := by
    intro k hk
    have heq := Nat.choose_succ_right_eq n k
    have hmul : (k + 1) * n.choose k ≤ (n - k) * n.choose k :=
      Nat.mul_le_mul_right _ (by omega)
    rw [mul_comm (n.choose (k + 1)) (k + 1), mul_comm (n.choose k) (n - k)] at heq
    have hle : (k + 1) * n.choose k ≤ (k + 1) * n.choose (k + 1) := hmul.trans_eq heq.symm
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjt
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega)).trans (hstep (j + d) (by omega))

/-- For `t ≤ n / 2`, the partial sum of binomial coefficients satisfies
`∑ j ∈ range (t + 1), choose n j ≤ (t + 1) * choose n t`. -/
theorem sum_choose_le_mul_choose {n t : ℕ} (ht : 2 * t ≤ n) :
    ∑ j ∈ Finset.range (t + 1), n.choose j ≤ (t + 1) * n.choose t := by
  have hmono : ∀ j ∈ Finset.range (t + 1), n.choose j ≤ n.choose t := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact choose_le_choose_of_le_half ht hjt
  calc ∑ j ∈ Finset.range (t + 1), n.choose j
      ≤ ∑ _j ∈ Finset.range (t + 1), n.choose t := Finset.sum_le_sum hmono
    _ = (t + 1) * n.choose t := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Standard entropy/Stirling upper bound: for `1 ≤ k`, `(n.choose k : ℝ) ≤ (e * n / k) ^ k`. -/
theorem choose_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ((n.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : n.choose k * k.factorial ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have h3 : (1 : ℝ) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfac_pos (pow_pos hk_pos k), one_mul]
    exact (div_le_iff₀ hfac_pos).mp h2
  calc ((n.choose k : ℕ) : ℝ)
      = ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * (1 / (k.factorial : ℝ)) := by
        field_simp
    _ ≤ (n : ℝ) ^ k * (Real.exp (k : ℝ) / (k : ℝ) ^ k) :=
        mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
        ring

end BinomHelpers

end Papers.arxiv_1507_00177
