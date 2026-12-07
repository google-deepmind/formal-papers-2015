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

public import Papers.arxiv_1507_00177.CircuitUpperBound
public import Papers.arxiv_1507_00177.NisanWigdersonLowerBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1507_00177.BinomialEstimates

/-!
# Fixed-field exponential lower bound for depth-5 circuits

This module proves the fixed-field core of Section 6 (Theorem 6.1 and the refined high-rank /
top-fan-in tradeoff at `main.tex:627`) of Kumar and Saptharishi (`arXiv:1507.00177v1`):
* `card_badPoints_le_highRankTerms` and `evalShiftedPartialMeasure_circuit_le_upper`: refined bad
  set and complexity bounds in terms of `(c.highRankTerms τ).card` and `c.upper`.
* `depthFive_core_lower_bound`: unified Goldilocks-zone comparison between the Nisan--Wigderson
  lower bound (`exists_subset_evalShiftedPartialMeasure_nw_ge`) and the circuit upper bound.
* `depthFive_highRank_or_upper_ge_of_goldilocks` and `depthFive_size_gt_of_goldilocks`:
  Theorem 6.1 and the refined tradeoff at `main.tex:627` over every fixed finite field
  $\mathbb{F}_q$.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Real

/-! ### Elementary real-analytic bounds -/

section AnalyticHelpers

theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have h1 : (2269 / 1800 : ℝ) ≤ Real.exp (7 / 30 : ℝ) := by
    have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 30 by norm_num)
    linarith [show (1 : ℝ) + 7 / 30 + (7 / 30) ^ 2 / 2 = 2269 / 1800 by norm_num]
  have h2 : (2 : ℝ) < Real.exp (7 / 10 : ℝ) := by
    have hcube : Real.exp (7 / 10 : ℝ) = (Real.exp (7 / 30 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hcube]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2269 / 1800) h1 3
    linarith [show (2 : ℝ) < (2269 / 1800 : ℝ) ^ 3 by norm_num]
  have hlog := Real.log_lt_log (by norm_num) h2
  rwa [Real.log_exp] at hlog

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hq : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [show (1 / 4 : ℝ) = -(-(1 / 4 : ℝ)) by norm_num, Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hneg
    linarith [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
  have hsq : Real.exp (1 / 2 : ℝ) < 2 := by
    have heq : Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hq 2
    linarith [show (4 / 3 : ℝ) ^ 2 < 2 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) hsq
  rwa [Real.log_exp] at hlog

theorem two_fifths_lt_log_eight_fifths : (2 / 5 : ℝ) < Real.log (8 / 5 : ℝ) := by
  have hneg : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have h5 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
    rw [show (1 / 5 : ℝ) = -(-(1 / 5 : ℝ)) by norm_num, Real.exp_neg]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) hneg
    linarith [show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]
  have hsq : Real.exp (2 / 5 : ℝ) < 8 / 5 := by
    have heq : Real.exp (2 / 5 : ℝ) = (Real.exp (1 / 5 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq]
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le h5 2
    linarith [show (5 / 4 : ℝ) ^ 2 < 8 / 5 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) hsq
  rwa [Real.log_exp] at hlog

theorem log_le_eight_eighthRoot {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  set y1 := Real.sqrt x
  set y2 := Real.sqrt y1
  set y3 := Real.sqrt y2
  have hy1 : 0 < y1 := Real.sqrt_pos.mpr hx
  have hy2 : 0 < y2 := Real.sqrt_pos.mpr hy1
  have hy3 : 0 < y3 := Real.sqrt_pos.mpr hy2
  have hlog : Real.log x = 8 * Real.log y3 := by
    have h3 : Real.log y3 = Real.log y2 / 2 := Real.log_sqrt hy2.le
    have h2 : Real.log y2 = Real.log y1 / 2 := Real.log_sqrt hy1.le
    have h1 : Real.log y1 = Real.log x / 2 := Real.log_sqrt hx.le
    linarith
  have hle : Real.log y3 ≤ y3 := by linarith [Real.log_le_sub_one_of_pos hy3]
  linarith

private theorem goldilocks_binom_ratio_lower (p : GoldilocksParams) {b₁ b₂ : ℕ}
    (hb₁ : b₁ ≤ p.d) (hb₂ : b₂ ≤ p.d) (h21 : b₂ ≤ b₁) :
    let n := p.m * p.d
    Real.exp (-(8 + 4 * (p.d : ℝ) * p.eps ^ 2)) * (1 + p.eps) ^ (2 * (b₁ - b₂)) *
        ((n.choose (p.l + b₂) : ℕ) : ℝ) ≤
      ((n.choose (p.l + b₁) : ℕ) : ℝ) := by
  intro n
  have hd : 16 ≤ p.d := p.hd
  have hd3 : p.d ^ 3 ≤ n := by
    calc p.d ^ 3 = p.d ^ 2 * p.d := by ring
      _ ≤ p.m * p.d := Nat.mul_le_mul_right p.d p.hdm
  have hn16 : 16 ≤ n := by
    have : 16 ^ 3 ≤ p.d ^ 3 := Nat.pow_le_pow_left hd 3
    omega
  have hdR : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hd
  have hnR : (p.d : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hd3
  have h4096 : (4096 : ℝ) ≤ (n : ℝ) := by
    have : (16 : ℝ) ^ 3 ≤ (p.d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hdR 3
    linarith [show (16 : ℝ) ^ 3 = 4096 by norm_num]
  have h16d2 : (16 : ℝ) * (p.d : ℝ) ^ 2 ≤ (p.d : ℝ) ^ 3 := by
    have hcube : (p.d : ℝ) ^ 3 = (p.d : ℝ) * (p.d : ℝ) ^ 2 := by ring
    nlinarith
  have hl_ge : (n : ℝ) / 4 ≤ (p.l : ℝ) := by nlinarith [p.hl_lo, p.heps_le]
  have hln : p.l ≤ n := by
    have : (p.l : ℝ) ≤ (n : ℝ) := by nlinarith [p.hl_hi, p.heps_pos]
    exact_mod_cast this
  have hnl_ge : (n : ℝ) / 4 ≤ ((n - p.l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hln]; nlinarith [p.hl_hi, p.heps_pos]
  have h4dl : 4 * p.d ≤ p.l := by
    have h16d : (16 : ℝ) * (p.d : ℝ) ≤ (p.d : ℝ) ^ 3 := by nlinarith
    exact_mod_cast (show (4 * p.d : ℝ) ≤ (p.l : ℝ) by linarith)
  have h4dnl : 4 * p.d ≤ n - p.l := by
    have h16d : (16 : ℝ) * (p.d : ℝ) ≤ (p.d : ℝ) ^ 3 := by nlinarith
    exact_mod_cast (show (4 * p.d : ℝ) ≤ ((n - p.l : ℕ) : ℝ) by linarith)
  have hchoose_pos : (0 : ℝ) < ((n.choose p.l : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hln)
  have h1p_pos : (0 : ℝ) < 1 + p.eps := by linarith [p.heps_pos]
  have hsingle : ∀ b : ℕ, b ≤ p.d →
      Real.exp (-(4 + 2 * (p.d : ℝ) * p.eps ^ 2)) * (1 + p.eps) ^ (2 * b) *
          ((n.choose p.l : ℕ) : ℝ) ≤ ((n.choose (p.l + b) : ℕ) : ℝ) ∧
      ((n.choose (p.l + b) : ℕ) : ℝ) ≤
        Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2) * (1 + p.eps) ^ (2 * b) *
          ((n.choose p.l : ℕ) : ℝ) := by
    intro b hb
    have hba := binom_approx_explicit (n := n) (l := p.l) (a := 0) (b := -(b : ℤ)) (ε := p.eps)
      hn16 p.heps_pos.le p.heps_le p.hl_lo p.hl_hi (by omega) (by omega) (by omega)
    have hn' : ((n : ℤ) - 0).toNat = n := by omega
    have hl' : ((p.l : ℤ) - -(b : ℤ)).toNat = p.l + b := by omega
    rw [hn', hl'] at hba
    have hpow : (2 : ℝ) ^ (-(0 : ℤ)) * (1 + p.eps) ^ ((0 : ℤ) - 2 * -(b : ℤ)) =
        (1 + p.eps) ^ (2 * b) := by
      have hexp : (0 : ℤ) - 2 * -(b : ℤ) = ((2 * b : ℕ) : ℤ) := by push_cast; ring
      rw [neg_zero, zpow_zero, one_mul, hexp, zpow_natCast]
    have herr_le : 2 * ((0 : ℤ) : ℝ) ^ 2 / (n : ℝ) +
        2 * ((-(b : ℤ) : ℤ) : ℝ) ^ 2 / (p.l : ℝ) +
        2 * (((0 : ℤ) - -(b : ℤ) : ℤ) : ℝ) ^ 2 / ((n - p.l : ℕ) : ℝ) +
        2 * ((-(b : ℤ)).natAbs : ℝ) * p.eps ^ 2 +
        4 * (((-(b : ℤ)).natAbs : ℝ) + (((0 : ℤ) - -(b : ℤ)).natAbs : ℝ)) / (n : ℝ) ≤
        4 + 2 * (p.d : ℝ) * p.eps ^ 2 := by
      have hbR : (b : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast hb
      have hb2 : (b : ℝ) ^ 2 ≤ (p.d : ℝ) ^ 2 := by nlinarith
      have hna1 : ((-(b : ℤ)).natAbs : ℝ) = (b : ℝ) := by simp
      have hna2 : (((0 : ℤ) - -(b : ℤ)).natAbs : ℝ) = (b : ℝ) := by simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hl_pos : (0 : ℝ) < (p.l : ℝ) := by linarith
      have hnl_pos : (0 : ℝ) < ((n - p.l : ℕ) : ℝ) := by linarith
      have h2 : 2 * (b : ℝ) ^ 2 / (p.l : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hl_pos]; nlinarith
      have h3 : 2 * (b : ℝ) ^ 2 / ((n - p.l : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hnl_pos]; nlinarith
      have h4 : 4 * ((b : ℝ) + (b : ℝ)) / (n : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hn_pos]; nlinarith
      have hcast1 : (((-(b : ℤ)) : ℤ) : ℝ) ^ 2 = (b : ℝ) ^ 2 := by push_cast; ring
      have hcast2 : (((0 : ℤ) - -(b : ℤ) : ℤ) : ℝ) ^ 2 = (b : ℝ) ^ 2 := by push_cast; ring
      rw [hcast1, hcast2, hna1, hna2]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, zero_add]
      nlinarith [sq_nonneg p.eps]
    constructor
    · have hlo := (le_div_iff₀ hchoose_pos).mp hba.1
      rw [hpow] at hlo
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity))
        hchoose_pos.le).trans hlo
    · have hhi := (div_le_iff₀ hchoose_pos).mp hba.2
      rw [hpow] at hhi
      exact hhi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr herr_le) (by positivity))
        hchoose_pos.le)
  have hlo1 := (hsingle b₁ hb₁).1
  have hhi2 := (hsingle b₂ hb₂).2
  set E := Real.exp (4 + 2 * (p.d : ℝ) * p.eps ^ 2)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (-(8 + 4 * (p.d : ℝ) * p.eps ^ 2)) = (E * E)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_add]; congr 2; ring
  have hpow_diff : (1 + p.eps) ^ (2 * (b₁ - b₂)) * (1 + p.eps) ^ (2 * b₂) =
      (1 + p.eps) ^ (2 * b₁) := by
    rw [← pow_add]; congr 1; omega
  have hE_neg : Real.exp (-(4 + 2 * (p.d : ℝ) * p.eps ^ 2)) = E⁻¹ := Real.exp_neg _
  rw [hE_neg] at hlo1
  rw [hE2]
  calc (E * E)⁻¹ * (1 + p.eps) ^ (2 * (b₁ - b₂)) * ((n.choose (p.l + b₂) : ℕ) : ℝ)
      ≤ (E * E)⁻¹ * (1 + p.eps) ^ (2 * (b₁ - b₂)) *
          (E * (1 + p.eps) ^ (2 * b₂) * ((n.choose p.l : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hhi2 (by positivity)
    _ = E⁻¹ * ((1 + p.eps) ^ (2 * (b₁ - b₂)) * (1 + p.eps) ^ (2 * b₂)) *
          ((n.choose p.l : ℕ) : ℝ) := by field_simp
    _ = E⁻¹ * (1 + p.eps) ^ (2 * b₁) * ((n.choose p.l : ℕ) : ℝ) := by rw [hpow_diff]
    _ ≤ ((n.choose (p.l + b₁) : ℕ) : ℝ) := hlo1

end AnalyticHelpers

/-! ### Refined bad-set and top-fan-in bounds -/

section RefinedBounds

variable {K σ : Type*}

/-- Refined union bound on `badPoints` counting only high-rank terms `(c.highRankTerms τ).card`. -/
theorem card_badPoints_le_highRankTerms [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) (τ : ℕ) :
    ((badPoints c τ ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card : ℝ) ≤
      ((c.highRankTerms τ).card : ℝ) *
        Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) *
        (Fintype.card (σ → K) : ℝ) := by
  classical
  have hsub : badPoints c τ ((τ : ℝ) / (2 * (Fintype.card K : ℝ))) ⊆
      (c.highRankTerms τ).biUnion fun i =>
        lowPointMultPoints (c.lowerPoly i) ((τ : ℝ) / (2 * (Fintype.card K : ℝ))) := by
    intro a ha
    obtain ⟨i, hi, hlow⟩ := (mem_badPoints_iff c τ _ a).mp ha
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_lowPointMultPoints.mpr hlow⟩
  have hcard : (badPoints c τ ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card ≤
      ∑ i ∈ c.highRankTerms τ,
        (lowPointMultPoints (c.lowerPoly i) ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hR : ((badPoints c τ ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card : ℝ) ≤
      ∑ i ∈ c.highRankTerms τ,
        ((lowPointMultPoints (c.lowerPoly i)
          ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card : ℝ) := by
    exact_mod_cast hcard
  refine hR.trans ?_
  have hposN : (0 : ℝ) < (Fintype.card (σ → K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc ∑ i ∈ c.highRankTerms τ,
          ((lowPointMultPoints (c.lowerPoly i)
            ((τ : ℝ) / (2 * (Fintype.card K : ℝ)))).card : ℝ)
      ≤ ∑ _i ∈ c.highRankTerms τ,
          Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) * (Fintype.card (σ → K) : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hgt : τ < (c.lowerTerm i).rank := (Finset.mem_filter.mp hi).2
        have hobs := card_hasLowPointMult_le_of_rank_ge (c.lowerTerm i) hgt.le (δ := (1 / 2 : ℝ))
          (by norm_num)
        have hB_eq : (1 - (1 / 2 : ℝ)) * (τ : ℝ) / (Fintype.card K : ℝ) =
            (τ : ℝ) / (2 * (Fintype.card K : ℝ)) := by ring
        have hexp_eq : -((1 / 2 : ℝ) ^ 2 * (τ : ℝ) / (2 * (Fintype.card K : ℝ))) =
            -((τ : ℝ) / (8 * (Fintype.card K : ℝ))) := by ring
        rw [hB_eq, hexp_eq] at hobs
        exact (div_le_iff₀ hposN).mp hobs
    _ = ((c.highRankTerms τ).card : ℝ) *
          Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) *
          (Fintype.card (σ → K) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Monotonicity of `badPoints` in the multiplicity threshold `t`. -/
theorem badPoints_mono [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) (τ : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    badPoints c τ t₁ ⊆ badPoints c τ t₂ := by
  classical
  intro a ha
  rw [mem_badPoints_iff] at ha ⊢
  obtain ⟨i, hi, m, hm, hle⟩ := ha
  exact ⟨i, hi, m, hm, hle.trans ht⟩

/-- Top-fan-in version of `evalShiftedPartialMeasure_circuit_le` (formal degree `≤ 2 * d`). -/
theorem evalShiftedPartialMeasure_circuit_le_upper [Field K] [Fintype K] [Fintype σ] [DecidableEq σ]
    (c : DepthFiveCircuit K σ) {d τ k l : ℕ} (hτ : 0 < τ)
    (hdeg : c.HasFormalDegreeLe (2 * d))
    (hk : k ≤ 4 * d / τ + 1)
    (hl : l + k * τ * Fintype.card K ≤ Fintype.card σ / 2)
    {center : σ → K} {S : Finset (σ → K)}
    (hScube : ∀ a ∈ S, InCubeTranslate center a)
    (hSdisj : Disjoint S (badPoints c τ (k : ℝ))) :
    evalShiftedPartialMeasure k l S c.polynomial ≤
      c.upper * (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
        (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
  rw [DepthFiveCircuit.polynomial_eq_sum]
  refine (evalShiftedPartialMeasure_sum_le Finset.univ k l S _).trans ?_
  have hterm : ∀ t : Fin c.upper,
      evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t) ≤
        (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
    intro t
    by_cases ht : c.outCoeff t = 0
    · simp [ht, evalShiftedPartialMeasure_zero]
    · have hsmul : C (c.outCoeff t) * c.upperPoly t = c.outCoeff t • c.upperPoly t := by
        rw [smul_eq_C_mul]
      rw [hsmul]
      refine (evalShiftedPartialMeasure_smul_le k l S _ _).trans ?_
      rw [evalShiftedPartialMeasure_prune_eq c hSdisj t]
      exact evalShiftedPartialMeasure_prune_upperPoly_le c hτ hdeg hk hl hScube ht
  calc ∑ t : Fin c.upper, evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t)
      ≤ ∑ _t : Fin c.upper, (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = c.upper * (4 * d / τ + 1).choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
        simp [mul_assoc]

/-- Top-fan-in version of `evalShiftedPartialMeasure_circuit_le_of_upperArityLe`. -/
theorem evalShiftedPartialMeasure_circuit_le_upper_of_upperArityLe [Field K] [Fintype K]
    [Fintype σ] [DecidableEq σ] (c : DepthFiveCircuit K σ) {M τ k l : ℕ}
    (hM : c.HasUpperArityLe M) (hk : k ≤ M)
    (hl : l + k * τ * Fintype.card K ≤ Fintype.card σ / 2)
    {center : σ → K} {S : Finset (σ → K)}
    (hScube : ∀ a ∈ S, InCubeTranslate center a)
    (hSdisj : Disjoint S (badPoints c τ (k : ℝ))) :
    evalShiftedPartialMeasure k l S c.polynomial ≤
      c.upper * M.choose k * (Fintype.card σ + 1) *
        (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
  -- Use `evalShiftedPartialMeasure_circuit_le_of_upperArityLe` on a circuit with `upper`
  -- unchanged and `lower/middle` unchanged: wait, simpler to invoke the proof via `sum_le`.
  rw [DepthFiveCircuit.polynomial_eq_sum]
  refine (evalShiftedPartialMeasure_sum_le Finset.univ k l S _).trans ?_
  have hterm : ∀ t : Fin c.upper,
      evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t) ≤
        M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
    intro t
    have hsmul : C (c.outCoeff t) * c.upperPoly t = c.outCoeff t • c.upperPoly t := by
      rw [smul_eq_C_mul]
    rw [hsmul]
    refine (evalShiftedPartialMeasure_smul_le k l S _ _).trans ?_
    rw [evalShiftedPartialMeasure_prune_eq c hSdisj t]
    have hmeas := evalShiftedPartialMeasure_prod_le
      (fun a : Fin (c.upperArity t) => (c.prune τ).middlePoly (c.upperInputs t a))
      (fun a => agreesWithLowDegDerivs_prune_middlePoly c τ (c.upperInputs t a))
      hScube (k := k) (l := l)
    have hmono_deg : l + k * ((Fintype.card K - 1) * τ) ≤ l + k * τ * Fintype.card K := by
      have : k * ((Fintype.card K - 1) * τ) ≤ k * τ * Fintype.card K := by
        calc k * ((Fintype.card K - 1) * τ) = k * τ * (Fintype.card K - 1) := by ring
          _ ≤ k * τ * Fintype.card K := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have hmono_card : (multilinSetsLe σ (l + k * ((Fintype.card K - 1) * τ))).card ≤
        (multilinSetsLe σ (l + k * τ * Fintype.card K)).card :=
      Finset.card_le_card fun A hA => by
        rw [mem_multilinSetsLe] at hA ⊢
        exact hA.trans hmono_deg
    have hch : (c.upperArity t).choose (min k (c.upperArity t)) ≤ M.choose k := by
      by_cases h : k ≤ c.upperArity t
      · rw [min_eq_left h]; exact Nat.choose_le_choose k (hM t)
      · rw [min_eq_right (Nat.le_of_not_ge h), Nat.choose_self]; exact Nat.choose_pos hk
    have hsets : (multilinSetsLe σ (l + k * τ * Fintype.card K)).card ≤
        (Fintype.card σ + 1) * (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
      rw [card_multilinSetsLe]
      exact (sum_choose_le_mul_choose (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
    calc evalShiftedPartialMeasure k l S
            (∏ a : Fin (c.upperArity t), (c.prune τ).middlePoly (c.upperInputs t a))
        ≤ (c.upperArity t).choose (min k (c.upperArity t)) *
            (multilinSetsLe σ (l + k * ((Fintype.card K - 1) * τ))).card := hmeas
      _ ≤ M.choose k * (multilinSetsLe σ (l + k * τ * Fintype.card K)).card :=
          Nat.mul_le_mul hch hmono_card
      _ ≤ M.choose k *
            ((Fintype.card σ + 1) * (Fintype.card σ).choose (l + k * τ * Fintype.card K)) :=
          Nat.mul_le_mul_left _ hsets
      _ = M.choose k * (Fintype.card σ + 1) *
            (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by ring
  calc ∑ t : Fin c.upper, evalShiftedPartialMeasure k l S (C (c.outCoeff t) * c.upperPoly t)
      ≤ ∑ _t : Fin c.upper, M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) :=
        Finset.sum_le_sum fun t _ => hterm t
    _ = c.upper * M.choose k * (Fintype.card σ + 1) *
          (Fintype.card σ).choose (l + k * τ * Fintype.card K) := by
        simp [mul_assoc]

end RefinedBounds

/-! ### Core Goldilocks comparison and Theorem 6.1 -/

section MainTheoremFixedField

variable {K E : Type*}

/-- Unified core Goldilocks lower bound comparing `exists_subset_evalShiftedPartialMeasure_nw_ge`
against a circuit upper bound with upper-product binomial parameter `M` and rank threshold `τ`. -/
theorem depthFive_core_lower_bound [Field K] [Fintype K] [Field E] [Fintype E] [DecidableEq E]
    (p : GoldilocksParams) (hmE : Fintype.card E = p.m) (ι : Fin p.d ↪ E)
    (c : DepthFiveCircuit K (Fin p.d × E)) (hcomp : c.polynomial = nwPoly K ι p.e)
    {M τ : ℕ}
    (hk_le_tau : (p.k : ℝ) ≤ (τ : ℝ) / (2 * (Fintype.card K : ℝ)))
    (hktq_le : p.k * τ * Fintype.card K ≤ p.d - p.k)
    (ht_half : 2 * (p.l + (p.d - p.k)) ≤ p.m * p.d)
    (hbad_small : ((c.highRankTerms τ).card : ℝ) *
        Real.exp (-((τ : ℝ) / (8 * (Fintype.card K : ℝ)))) * ((p.m * p.d + 1 : ℕ) : ℝ) ≤
      1 / (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6))
    (hcirc_ub : ∀ (center : (Fin p.d × E) → K) (S : Finset ((Fin p.d × E) → K)),
      (∀ a ∈ S, InCubeTranslate center a) →
      Disjoint S (badPoints c τ (p.k : ℝ)) →
      evalShiftedPartialMeasure p.k p.l S c.polynomial ≤
        c.upper * M.choose p.k * (p.m * p.d + 1) *
          (p.m * p.d).choose (p.l + p.k * τ * Fintype.card K)) :
    (1 + p.eps) ^ (2 * (p.d - p.k - p.k * τ * Fintype.card K)) ≤
      (c.upper : ℝ) * (32 * Real.exp (44 + 8 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6 *
        ((p.m * p.d + 1 : ℕ) : ℝ) * ((M.choose p.k : ℕ) : ℝ)) := by
  set n := p.m * p.d
  set q := Fintype.card K
  set δ : ℝ := ((c.highRankTerms τ).card : ℝ) * Real.exp (-((τ : ℝ) / (8 * (q : ℝ))))
  have hδ_nn : 0 ≤ δ := by positivity
  have hE : ((badPoints c τ (p.k : ℝ)).card : ℝ) ≤
      δ * (Fintype.card ((Fin p.d × E) → K) : ℝ) := by
    have hsub : badPoints c τ (p.k : ℝ) ⊆ badPoints c τ ((τ : ℝ) / (2 * (q : ℝ))) :=
      badPoints_mono c τ hk_le_tau
    have hle : ((badPoints c τ (p.k : ℝ)).card : ℝ) ≤
        ((badPoints c τ ((τ : ℝ) / (2 * (q : ℝ)))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hle.trans (card_badPoints_le_highRankTerms c τ)
  obtain ⟨center, S, hScube, hSdisj, _, hnw_lb⟩ :=
    exists_subset_evalShiftedPartialMeasure_nw_ge p hmE ι (badPoints c τ (p.k : ℝ))
      hE hδ_nn ht_half hbad_small
  have hub := hcirc_ub center S hScube hSdisj
  rw [hcomp] at hub
  have hubR : (evalShiftedPartialMeasure p.k p.l S (nwPoly K ι p.e) : ℝ) ≤
      (c.upper : ℝ) * ((M.choose p.k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        ((n.choose (p.l + p.k * τ * q) : ℕ) : ℝ) := by
    exact_mod_cast hub
  have hcomb : ((n.choose (p.l + (p.d - p.k)) : ℕ) : ℝ) /
        (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) ≤
      (c.upper : ℝ) * ((M.choose p.k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        ((n.choose (p.l + p.k * τ * q) : ℕ) : ℝ) :=
    hnw_lb.trans hubR
  have hden_pos : 0 < 32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6 := by
    have := p.hslack; positivity
  have hcomb2 : ((n.choose (p.l + (p.d - p.k)) : ℕ) : ℝ) ≤
      ((c.upper : ℝ) * ((M.choose p.k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        ((n.choose (p.l + p.k * τ * q) : ℕ) : ℝ)) *
      (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) :=
    (div_le_iff₀ hden_pos).mp hcomb
  have hratio := goldilocks_binom_ratio_lower p (b₁ := p.d - p.k) (b₂ := p.k * τ * q)
    (Nat.sub_le _ _) (hktq_le.trans (Nat.sub_le _ _)) hktq_le
  have hch_pos : (0 : ℝ) < ((n.choose (p.l + p.k * τ * q) : ℕ) : ℝ) := by
    have hle_n : p.l + p.k * τ * q ≤ n := by omega
    exact Nat.cast_pos.mpr (Nat.choose_pos hle_n)
  have hchain : Real.exp (-(8 + 4 * (p.d : ℝ) * p.eps ^ 2)) *
        (1 + p.eps) ^ (2 * (p.d - p.k - p.k * τ * q)) *
        ((n.choose (p.l + p.k * τ * q) : ℕ) : ℝ) ≤
      ((c.upper : ℝ) * ((M.choose p.k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6)) *
        ((n.choose (p.l + p.k * τ * q) : ℕ) : ℝ) := by
    refine hratio.trans (hcomb2.trans_eq ?_)
    ring
  have hcancel : Real.exp (-(8 + 4 * (p.d : ℝ) * p.eps ^ 2)) *
        (1 + p.eps) ^ (2 * (p.d - p.k - p.k * τ * q)) ≤
      (c.upper : ℝ) * ((M.choose p.k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
        (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) :=
    le_of_mul_le_mul_right hchain hch_pos
  have hexp8_pos : 0 < Real.exp (8 + 4 * (p.d : ℝ) * p.eps ^ 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hcancel hexp8_pos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  refine hmul.trans_eq ?_
  have hexp44 : Real.exp (8 + 4 * (p.d : ℝ) * p.eps ^ 2) *
      Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) =
      Real.exp (44 + 8 * (p.d : ℝ) * p.eps ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (8 + 4 * (p.d : ℝ) * p.eps ^ 2) *
        ((c.upper : ℝ) * ((M.choose p.k : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) *
          (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6))
      = (c.upper : ℝ) * (32 * (Real.exp (8 + 4 * (p.d : ℝ) * p.eps ^ 2) *
          Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2)) * p.slack ^ 6 *
          ((n + 1 : ℕ) : ℝ) * ((M.choose p.k : ℕ) : ℝ)) := by ring
    _ = (c.upper : ℝ) * (32 * Real.exp (44 + 8 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6 *
          ((n + 1 : ℕ) : ℝ) * ((M.choose p.k : ℕ) : ℝ)) := by rw [hexp44]

/-- Pure-real algebraic conclusion of `depthFive_highRank_or_upper_ge_of_goldilocks`: converts the
core exponential inequality into explicit lower bounds on `upper`. -/
private theorem goldilocks_upper_from_core {q B d m k n τ M upper : ℕ} {eps slack r : ℝ}
    (hqR : (2 : ℝ) ≤ (q : ℝ)) (hBR : (1 : ℝ) ≤ (B : ℝ))
    (hr_ge1000 : (1000 : ℝ) ≤ r) (hr_ge_qB : 1000 * (q : ℝ) ^ 3 * ((B : ℝ) + 1) ≤ r)
    (hr4 : r ^ 4 = Real.sqrt (d : ℝ)) (hr8 : r ^ 8 = (d : ℝ))
    (hd_pos : (0 : ℝ) < (d : ℝ))
    (hlogd_ge : 1024 * (q : ℝ) ^ 2 < Real.log (d : ℝ))
    (hlogm_ge : 2 * Real.log (d : ℝ) ≤ Real.log (m : ℝ))
    (heps_pos : 0 < eps) (heps_le : eps ≤ 1 / 4) (hslack : 1 ≤ slack)
    (hk_pos : 1 ≤ k) (hk_lo' : r ^ 4 / (64 * (q : ℝ) ^ 2) ≤ (k : ℝ))
    (hk_hi' : (k : ℝ) ≤ r ^ 4 / (16 * (q : ℝ) ^ 2))
    (hτ_hi : (τ : ℝ) ≤ (q : ℝ) * r ^ 4 / 3)
    (hk_le_d : k ≤ d)
    (hk_le_d48 : (k : ℝ) ≤ (d : ℝ) / 48)
    (hktq_le : k * τ * q ≤ d - k)
    (heps_lo : (k : ℝ) * Real.log (m : ℝ) / (4 * (d : ℝ)) ≤ eps)
    (hdeps2 : (d : ℝ) * eps ^ 2 ≤ 2 * r ^ 2)
    (hpoly_loss_le : 32 * slack ^ 6 * ((n + 1 : ℕ) : ℝ) ≤ Real.exp (150 * r))
    (hM_le : (M : ℝ) ≤ (B : ℝ) * r ^ 4)
    (hcore : (1 + eps) ^ (2 * (d - k - k * τ * q)) ≤
      (upper : ℝ) * (32 * Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * slack ^ 6 *
        ((n + 1 : ℕ) : ℝ) * ((M.choose k : ℕ) : ℝ))) :
    Real.exp (Real.sqrt (d : ℝ) * Real.log (d : ℝ) / (1024 * (q : ℝ) ^ 2)) ≤ (upper : ℝ) ∧
      (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 100) < (upper : ℝ) := by
  have hq2_le_q3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 3)
  have hlhs : Real.exp ((k : ℝ) * Real.log (d : ℝ) / 4) ≤
      (1 + eps) ^ (2 * (d - k - k * τ * q)) := by
    have hhalf_exp : Real.exp (eps / 2) ≤ 1 + eps :=
      exp_half_le_one_add heps_pos.le (by linarith)
    have hpow_lb : Real.exp (((d - k - k * τ * q : ℕ) : ℝ) * eps) ≤
        (1 + eps) ^ (2 * (d - k - k * τ * q)) := by
      calc Real.exp (((d - k - k * τ * q : ℕ) : ℝ) * eps)
          = Real.exp (((2 * (d - k - k * τ * q) : ℕ) : ℝ) * (eps / 2)) := by
            congr 1; push_cast; ring
        _ = (Real.exp (eps / 2)) ^ (2 * (d - k - k * τ * q)) := Real.exp_nat_mul _ _
        _ ≤ (1 + eps) ^ (2 * (d - k - k * τ * q)) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hhalf_exp _
    refine le_trans (Real.exp_le_exp.mpr ?_) hpow_lb
    have hrem : (d : ℝ) / 2 ≤ ((d - k - k * τ * q : ℕ) : ℝ) := by
      have h1 : ((k * τ * q : ℕ) : ℝ) ≤ (d : ℝ) / 48 := by
        push_cast
        calc (k : ℝ) * (τ : ℝ) * (q : ℝ)
            ≤ (r ^ 4 / (16 * (q : ℝ) ^ 2)) * ((q : ℝ) * r ^ 4 / 3) * (q : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hk_hi' hτ_hi (by positivity) (by positivity)) (by positivity)
          _ = (d : ℝ) / 48 := by rw [← hr8]; field_simp; ring
      have hle1 : k + k * τ * q ≤ d := by omega
      have hsub : ((d - k - k * τ * q : ℕ) : ℝ) =
          (d : ℝ) - (k : ℝ) - ((k * τ * q : ℕ) : ℝ) := by
        rw [Nat.sub_sub, Nat.cast_sub hle1, Nat.cast_add]; ring
      rw [hsub]
      linarith
    have hmul : (d : ℝ) / 2 * ((k : ℝ) * Real.log (m : ℝ) / (4 * (d : ℝ))) ≤
        ((d - k - k * τ * q : ℕ) : ℝ) * eps :=
      mul_le_mul hrem heps_lo (by positivity) (by positivity)
    have hsimp : (d : ℝ) / 2 * ((k : ℝ) * Real.log (m : ℝ) / (4 * (d : ℝ))) =
        (k : ℝ) * Real.log (m : ℝ) / 8 := by field_simp; ring
    rw [hsimp] at hmul
    have hlog : (k : ℝ) * Real.log (d : ℝ) / 4 ≤ (k : ℝ) * Real.log (m : ℝ) / 8 := by
      have h1 := mul_le_mul_of_nonneg_left hlogm_ge (Nat.cast_nonneg (α := ℝ) k)
      linarith
    linarith
  have hchoose_le : ((M.choose k : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (d : ℝ) / 8) := by
    have h1 := choose_le_exp_mul_div_pow (n := M) (k := k) hk_pos
    have hexp1_le4 : Real.exp 1 ≤ 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have h1' := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (1 / 2 : ℝ)).le
        linarith
      calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
        _ ≤ 2 * 2 := mul_le_mul he12 he12 (Real.exp_pos _).le (by norm_num)
        _ = 4 := by norm_num
    have hbase_le : Real.exp 1 * (M : ℝ) / (k : ℝ) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      have h256 : 256 * (B : ℝ) * (q : ℝ) ^ 2 ≤ r := by
        have hqB_le : (B : ℝ) * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 * ((B : ℝ) + 1) := by
          calc (B : ℝ) * (q : ℝ) ^ 2 ≤ ((B : ℝ) + 1) * (q : ℝ) ^ 3 :=
                mul_le_mul (by linarith) hq2_le_q3 (by positivity) (by positivity)
            _ = (q : ℝ) ^ 3 * ((B : ℝ) + 1) := by ring
        linarith
      have hk_mul : r ^ 4 ≤ 64 * (q : ℝ) ^ 2 * (k : ℝ) := by
        have := (div_le_iff₀ (show 0 < 64 * (q : ℝ) ^ 2 by positivity)).mp hk_lo'
        linarith
      calc Real.exp 1 * (M : ℝ) ≤ 4 * ((B : ℝ) * r ^ 4) :=
            mul_le_mul hexp1_le4 hM_le (Nat.cast_nonneg _) (by norm_num)
        _ ≤ 4 * ((B : ℝ) * (64 * (q : ℝ) ^ 2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_mul (by positivity))
              (by norm_num)
        _ = (256 * (B : ℝ) * (q : ℝ) ^ 2) * (k : ℝ) := by ring
        _ ≤ r * (k : ℝ) := mul_le_mul_of_nonneg_right h256 (Nat.cast_nonneg _)
    have hlogr : Real.log r = Real.log (d : ℝ) / 8 := by
      have hlog8 : Real.log (d : ℝ) = 8 * Real.log r := by
        rw [← hr8, Real.log_pow]; ring
      linarith
    calc ((M.choose k : ℕ) : ℝ)
        ≤ (Real.exp 1 * (M : ℝ) / (k : ℝ)) ^ k := h1
      _ ≤ r ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
      _ = (Real.exp (Real.log r)) ^ k := by rw [Real.exp_log (by linarith)]
      _ = Real.exp ((k : ℝ) * Real.log r) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((k : ℝ) * Real.log (d : ℝ) / 8) := by rw [hlogr]; ring_nf
  have hloss_le : 32 * Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * slack ^ 6 * ((n + 1 : ℕ) : ℝ) ≤
      Real.exp ((k : ℝ) * Real.log (d : ℝ) / 16) := by
    have hprod1 : 32 * Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * slack ^ 6 * ((n + 1 : ℕ) : ℝ) ≤
        Real.exp (44 + 16 * r ^ 2 + 150 * r) := by
      calc 32 * Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * slack ^ 6 * ((n + 1 : ℕ) : ℝ)
          = Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * (32 * slack ^ 6 * ((n + 1 : ℕ) : ℝ)) := by
            ring
        _ ≤ Real.exp (44 + 16 * r ^ 2) * Real.exp (150 * r) :=
            mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hpoly_loss_le
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (44 + 16 * r ^ 2 + 150 * r) := (Real.exp_add _ _).symm
    refine hprod1.trans (Real.exp_le_exp.mpr ?_)
    have hkl_ge : r ^ 4 ≤ (k : ℝ) * Real.log (d : ℝ) / 16 := by
      have hmul := mul_le_mul hk_lo' hlogd_ge.le (by positivity) (by positivity)
      have hsimp : r ^ 4 / (64 * (q : ℝ) ^ 2) * (1024 * (q : ℝ) ^ 2) = 16 * r ^ 4 := by
        field_simp; ring
      linarith
    have hr2_ge : (1000 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr_ge1000 2
    have h150r : 150 * r ≤ r ^ 2 := by
      calc 150 * r ≤ r * r := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = r ^ 2 := by ring
    have h1000r2 : 1000 * r ^ 2 ≤ r ^ 4 := by
      calc 1000 * r ^ 2 ≤ r ^ 2 * r ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = r ^ 4 := by ring
    linarith
  have hupper_k : Real.exp ((k : ℝ) * Real.log (d : ℝ) / 16) ≤ (upper : ℝ) := by
    have htot : 32 * Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * slack ^ 6 *
          ((n + 1 : ℕ) : ℝ) * ((M.choose k : ℕ) : ℝ) ≤
        Real.exp ((k : ℝ) * Real.log (d : ℝ) * 3 / 16) := by
      calc 32 * Real.exp (44 + 8 * (d : ℝ) * eps ^ 2) * slack ^ 6 *
            ((n + 1 : ℕ) : ℝ) * ((M.choose k : ℕ) : ℝ)
          ≤ Real.exp ((k : ℝ) * Real.log (d : ℝ) / 16) *
            Real.exp ((k : ℝ) * Real.log (d : ℝ) / 8) :=
            mul_le_mul hloss_le hchoose_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * Real.log (d : ℝ) * 3 / 16) := by
            rw [← Real.exp_add]; congr 1; ring
    have hineq : Real.exp ((k : ℝ) * Real.log (d : ℝ) / 4) ≤
        (upper : ℝ) * Real.exp ((k : ℝ) * Real.log (d : ℝ) * 3 / 16) :=
      hlhs.trans (hcore.trans (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)))
    have hsplit : Real.exp ((k : ℝ) * Real.log (d : ℝ) / 4) =
        Real.exp ((k : ℝ) * Real.log (d : ℝ) / 16) *
          Real.exp ((k : ℝ) * Real.log (d : ℝ) * 3 / 16) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit] at hineq
    exact le_of_mul_le_mul_right hineq (Real.exp_pos _)
  have hupper_main : Real.exp (Real.sqrt (d : ℝ) * Real.log (d : ℝ) /
      (1024 * (q : ℝ) ^ 2)) ≤ (upper : ℝ) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hupper_k
    rw [← hr4]
    have hlogd_pos : 0 < Real.log (d : ℝ) := lt_trans (by positivity) hlogd_ge
    have hmul := mul_le_mul_of_nonneg_right hk_lo' hlogd_pos.le
    calc r ^ 4 * Real.log (d : ℝ) / (1024 * (q : ℝ) ^ 2)
        = (r ^ 4 / (64 * (q : ℝ) ^ 2) * Real.log (d : ℝ)) / 16 := by ring
      _ ≤ ((k : ℝ) * Real.log (d : ℝ)) / 16 := by linarith
  refine ⟨hupper_main, lt_of_lt_of_le ?_ hupper_main⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_lt_exp.mpr
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have h1 : Real.sqrt (d : ℝ) < Real.sqrt (d : ℝ) * Real.log (d : ℝ) / (1024 * (q : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hlogd_ge hsd_pos
  have h2 : Real.log 2 * (Real.sqrt (d : ℝ) / 100) < Real.sqrt (d : ℝ) := by
    have hlt := mul_lt_mul_of_pos_right log_two_lt_seven_tenths
      (show 0 < Real.sqrt (d : ℝ) / 100 by positivity)
    linarith
  linarith

/-- Pure-real parameter bounds used inside `depthFive_highRank_or_upper_ge_of_goldilocks`. -/
private theorem goldilocks_eighthRoot_bounds {q B : ℕ} (hq2 : 2 ≤ q) (hB : 1 ≤ B)
    (p : GoldilocksParams)
    (hd_ge : max ((max 1000 (1000 * q ^ 3 * (B + 1))) ^ 8)
      (Nat.ceil (Real.exp (1024 * (q : ℝ) ^ 2)) + 1) ≤ p.d)
    (hm_le : p.m ≤ 8 * p.d ^ 2)
    (hslack_le : p.slack ≤ 2 * (p.m : ℝ))
    (hk_lo : Real.sqrt (p.d : ℝ) / (64 * (q : ℝ) ^ 2) ≤ (p.k : ℝ))
    (hk_hi : (p.k : ℝ) ≤ Real.sqrt (p.d : ℝ) / (16 * (q : ℝ) ^ 2))
    (heps_lo : (p.k : ℝ) * Real.log (p.m : ℝ) / (4 * (p.d : ℝ)) ≤ p.eps)
    (heps_hi : p.eps ≤ (p.k : ℝ) * Real.log (p.m : ℝ) / (p.d : ℝ)) :
    let τ : ℕ := Nat.ceil ((q : ℝ) * Real.sqrt (p.d : ℝ) / 4)
    let r : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (p.d : ℝ)))
    let n : ℕ := p.m * p.d
    (1000 : ℝ) ≤ r ∧
    1000 * (q : ℝ) ^ 3 * ((B : ℝ) + 1) ≤ r ∧
    r ^ 4 = Real.sqrt (p.d : ℝ) ∧
    r ^ 8 = (p.d : ℝ) ∧
    1024 * (q : ℝ) ^ 2 < Real.log (p.d : ℝ) ∧
    2 * Real.log (p.d : ℝ) ≤ Real.log (p.m : ℝ) ∧
    (q : ℝ) * r ^ 4 / 4 ≤ (τ : ℝ) ∧
    (τ : ℝ) ≤ (q : ℝ) * r ^ 4 / 3 ∧
    0 < τ ∧
    1 ≤ p.k ∧
    (p.k : ℝ) ≤ (τ : ℝ) / (2 * (q : ℝ)) ∧
    (p.k : ℝ) ≤ (p.d : ℝ) / 48 ∧
    p.k * τ * q ≤ p.d - p.k ∧
    2 * (p.l + (p.d - p.k)) ≤ n ∧
    p.l + p.k * τ * q ≤ n / 2 ∧
    (p.d : ℝ) * p.eps ^ 2 ≤ 2 * r ^ 2 ∧
    32 * p.slack ^ 6 * ((n + 1 : ℕ) : ℝ) ≤ Real.exp (150 * r) := by
  intro τ r n
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set R₀ : ℕ := max 1000 (1000 * q ^ 3 * (B + 1))
  have hR0_ge : 1000 ≤ R₀ := le_max_left _ _
  have hR0_ge_qB : 1000 * q ^ 3 * (B + 1) ≤ R₀ := le_max_right _ _
  have hd_ge_R8 : R₀ ^ 8 ≤ p.d := (le_max_left _ _).trans hd_ge
  have hd_ge_exp : Real.exp (1024 * (q : ℝ) ^ 2) < (p.d : ℝ) := by
    have h1 : Nat.ceil (Real.exp (1024 * (q : ℝ) ^ 2)) + 1 ≤ p.d := (le_max_right _ _).trans hd_ge
    have h2 := Nat.le_ceil (Real.exp (1024 * (q : ℝ) ^ 2))
    have h3 : (Nat.ceil (Real.exp (1024 * (q : ℝ) ^ 2)) : ℝ) + 1 ≤ (p.d : ℝ) := by
      exact_mod_cast h1
    linarith
  have hd_pos : (0 : ℝ) < (p.d : ℝ) := by have := p.hd; positivity
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ 4 = Real.sqrt (p.d : ℝ) := by
    dsimp only [r]
    calc (Real.sqrt (Real.sqrt (Real.sqrt (p.d : ℝ)))) ^ 4
        = ((Real.sqrt (Real.sqrt (Real.sqrt (p.d : ℝ)))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt (p.d : ℝ))) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = Real.sqrt (p.d : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr8 : r ^ 8 = (p.d : ℝ) := by
    calc r ^ 8 = (r ^ 4) ^ 2 := by ring
      _ = (Real.sqrt (p.d : ℝ)) ^ 2 := by rw [hr4]
      _ = (p.d : ℝ) := Real.sq_sqrt hd_pos.le
  have hr_ge_R0 : (R₀ : ℝ) ≤ r := by
    by_contra hlt
    push Not at hlt
    have hpow : r ^ 8 < (R₀ : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hr_nn (by norm_num)
    have hdR8 : (R₀ : ℝ) ^ 8 ≤ (p.d : ℝ) := by exact_mod_cast hd_ge_R8
    linarith
  have hr_ge1000 : (1000 : ℝ) ≤ r :=
    (show (1000 : ℝ) ≤ (R₀ : ℝ) by exact_mod_cast hR0_ge).trans hr_ge_R0
  have hr_ge_qB : 1000 * (q : ℝ) ^ 3 * ((B : ℝ) + 1) ≤ r :=
    (show 1000 * (q : ℝ) ^ 3 * ((B : ℝ) + 1) ≤ (R₀ : ℝ) by exact_mod_cast hR0_ge_qB).trans hr_ge_R0
  have hlogd_ge : 1024 * (q : ℝ) ^ 2 < Real.log (p.d : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hd_ge_exp
    rwa [Real.log_exp] at this
  have hlogd_le : Real.log (p.d : ℝ) ≤ 8 * r := log_le_eight_eighthRoot hd_pos
  have hlogm_le : Real.log (p.m : ℝ) ≤ 20 * r := by
    have hm_pos : (0 : ℝ) < (p.m : ℝ) := by
      have : 0 < p.m := by have := p.hdm; have := p.hd; nlinarith
      exact_mod_cast this
    have hm_leR : (p.m : ℝ) ≤ 8 * (p.d : ℝ) ^ 2 := by exact_mod_cast hm_le
    calc Real.log (p.m : ℝ) ≤ Real.log (8 * (p.d : ℝ) ^ 2) := Real.log_le_log hm_pos hm_leR
      _ = Real.log 8 + 2 * Real.log (p.d : ℝ) := by
          rw [Real.log_mul (by norm_num) (pow_pos hd_pos 2).ne', Real.log_pow]; ring
      _ ≤ 3 + 2 * (8 * r) := by
          have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
          linarith [log_two_lt_seven_tenths]
      _ ≤ 20 * r := by linarith
  have hlogm_ge : 2 * Real.log (p.d : ℝ) ≤ Real.log (p.m : ℝ) := by
    have h1 : Real.log ((p.d : ℝ) ^ 2) ≤ Real.log (p.m : ℝ) :=
      Real.log_le_log (pow_pos hd_pos 2) (by exact_mod_cast p.hdm)
    rw [Real.log_pow] at h1
    norm_num at h1
    exact h1
  have hτ_lo : (q : ℝ) * r ^ 4 / 4 ≤ (τ : ℝ) := by rw [hr4]; exact Nat.le_ceil _
  have hτ_hi : (τ : ℝ) ≤ (q : ℝ) * r ^ 4 / 3 := by
    have hlt : (τ : ℝ) < (q : ℝ) * r ^ 4 / 4 + 1 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ) * Real.sqrt (p.d : ℝ) / 4 by positivity)
      simpa only [τ, hr4] using h1
    have hr4_ge : (1000 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr_ge1000 4
    have hq_r4 : (12 : ℝ) ≤ (q : ℝ) * r ^ 4 :=
      le_trans (by norm_num) (mul_le_mul hqR hr4_ge (by positivity) (by positivity))
    linarith
  have hτ_pos : 0 < τ := by
    have : (0 : ℝ) < (τ : ℝ) := lt_of_lt_of_le (by positivity) hτ_lo
    exact_mod_cast this
  have hq3_le_r : 1000 * (q : ℝ) ^ 3 ≤ r := by
    have h1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
    have h2 : 1000 * (q : ℝ) ^ 3 * 1 ≤ 1000 * (q : ℝ) ^ 3 * ((B : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hq2_le_q3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 3)
  have hk_lo' : r ^ 4 / (64 * (q : ℝ) ^ 2) ≤ (p.k : ℝ) := by rwa [hr4]
  have hk_hi' : (p.k : ℝ) ≤ r ^ 4 / (16 * (q : ℝ) ^ 2) := by rwa [hr4]
  have hk_pos : 1 ≤ p.k := by
    have h1 : (1 : ℝ) ≤ (p.k : ℝ) := by
      have : 64 * (q : ℝ) ^ 2 ≤ r ^ 4 := by
        have hq3 : 64 * (q : ℝ) ^ 2 ≤ r := by linarith
        have : r ≤ r ^ 4 := le_trans (by simp)
          (pow_le_pow_right₀ (by linarith) (show 1 ≤ 4 by norm_num))
        linarith
      have : 1 ≤ r ^ 4 / (64 * (q : ℝ) ^ 2) := (one_le_div (by positivity)).mpr this
      linarith
    exact_mod_cast h1
  have hk_le_tau : (p.k : ℝ) ≤ (τ : ℝ) / (2 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : (p.k : ℝ) * (2 * (q : ℝ)) ≤ r ^ 4 / (16 * (q : ℝ) ^ 2) * (2 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_hi' (by positivity)
    have hsimp : r ^ 4 / (16 * (q : ℝ) ^ 2) * (2 * (q : ℝ)) = r ^ 4 / (8 * (q : ℝ)) := by
      field_simp; ring
    have hle1 : r ^ 4 / (8 * (q : ℝ)) ≤ (q : ℝ) * r ^ 4 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hq4 : (4 : ℝ) ≤ 8 * (q : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hqR 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      calc r ^ 4 * 4 = 4 * r ^ 4 := by ring
        _ ≤ (8 * (q : ℝ) ^ 2) * r ^ 4 := mul_le_mul_of_nonneg_right hq4 (by positivity)
        _ = (q : ℝ) * r ^ 4 * (8 * (q : ℝ)) := by ring
    exact hmul.trans (hsimp.trans_le (hle1.trans hτ_lo))
  have hk_le_d48 : (p.k : ℝ) ≤ (p.d : ℝ) / 48 := by
    have h1 : r ^ 4 / (16 * (q : ℝ) ^ 2) ≤ r ^ 8 / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hr4_ge : (1000 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr_ge1000 4
      have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hqR 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hmul : (48 : ℝ) ≤ 16 * (q : ℝ) ^ 2 * r ^ 4 :=
        le_trans (by norm_num)
          (mul_le_mul (by linarith : (64 : ℝ) ≤ 16 * (q : ℝ) ^ 2) hr4_ge (by positivity)
            (by positivity))
      calc r ^ 4 * 48 = 48 * r ^ 4 := by ring
        _ ≤ (16 * (q : ℝ) ^ 2 * r ^ 4) * r ^ 4 :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = r ^ 8 * (16 * (q : ℝ) ^ 2) := by ring
    linarith [hr8]
  have hktq_le : p.k * τ * q ≤ p.d - p.k := by
    have h1 : ((p.k * τ * q : ℕ) : ℝ) ≤ (p.d : ℝ) / 48 := by
      push_cast
      calc (p.k : ℝ) * (τ : ℝ) * (q : ℝ)
          ≤ (r ^ 4 / (16 * (q : ℝ) ^ 2)) * ((q : ℝ) * r ^ 4 / 3) * (q : ℝ) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hk_hi' hτ_hi (by positivity) (by positivity)) (by positivity)
        _ = r ^ 8 / 48 := by field_simp; ring
        _ = (p.d : ℝ) / 48 := by rw [hr8]
    have hsum : ((p.k * τ * q + p.k : ℕ) : ℝ) ≤ (p.d : ℝ) := by
      push_cast at h1 ⊢
      linarith
    have hnat : p.k * τ * q + p.k ≤ p.d := by exact_mod_cast hsum
    omega
  have hl_plus_d_le : 2 * (p.l + p.d) ≤ n := by
    have heps_lb : r ^ 4 / (256 * (q : ℝ) ^ 2 * (p.d : ℝ)) ≤ p.eps := by
      refine le_trans ?_ heps_lo
      have hlogm_ge1 : (1 : ℝ) ≤ Real.log (p.m : ℝ) := by
        have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num) hqR 2
          linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
        linarith
      have hmul : r ^ 4 / (64 * (q : ℝ) ^ 2) * 1 ≤ (p.k : ℝ) * Real.log (p.m : ℝ) :=
        mul_le_mul hk_lo' hlogm_ge1 (by norm_num) (by positivity)
      calc r ^ 4 / (256 * (q : ℝ) ^ 2 * (p.d : ℝ))
          = (r ^ 4 / (64 * (q : ℝ) ^ 2) * 1) / (4 * (p.d : ℝ)) := by ring
        _ ≤ ((p.k : ℝ) * Real.log (p.m : ℝ)) / (4 * (p.d : ℝ)) :=
            div_le_div_of_nonneg_right hmul (by positivity)
    have hn_ge_d3 : (p.d : ℝ) ^ 3 ≤ (n : ℝ) := by
      have : p.d ^ 3 ≤ n := by
        calc p.d ^ 3 = p.d ^ 2 * p.d := by ring
          _ ≤ p.m * p.d := Nat.mul_le_mul_right p.d p.hdm
      exact_mod_cast this
    have hneps : (p.d : ℝ) + 2 ≤ (n : ℝ) / 2 * p.eps := by
      have h1 : (p.d : ℝ) ^ 3 / 2 * (r ^ 4 / (256 * (q : ℝ) ^ 2 * (p.d : ℝ))) ≤
          (n : ℝ) / 2 * p.eps :=
        mul_le_mul (by linarith) heps_lb (by positivity) (by positivity)
      refine le_trans ?_ h1
      have hsimp : (p.d : ℝ) ^ 3 / 2 * (r ^ 4 / (256 * (q : ℝ) ^ 2 * (p.d : ℝ))) =
          (p.d : ℝ) * ((p.d : ℝ) * r ^ 4 / (512 * (q : ℝ) ^ 2)) := by field_simp; ring
      rw [hsimp]
      have hbig : (2 : ℝ) ≤ (p.d : ℝ) * r ^ 4 / (512 * (q : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hq2000 : 1024 * (q : ℝ) ^ 2 ≤ 1000 * (q : ℝ) ^ 3 := by
          have h1' : 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by
            calc 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) * (q : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hqR (by positivity)
              _ = (q : ℝ) ^ 3 := by ring
          linarith
        have h1024 : 1024 * (q : ℝ) ^ 2 ≤ r := by linarith
        have h1' : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ (by linarith)
        have h2' : r ≤ r ^ 8 := le_trans (by simp)
          (pow_le_pow_right₀ (by linarith) (show 1 ≤ 8 by norm_num))
        have h3' : r ≤ (p.d : ℝ) := by linarith [hr8]
        calc 2 * (512 * (q : ℝ) ^ 2) = 1024 * (q : ℝ) ^ 2 := by ring
          _ ≤ r := h1024
          _ ≤ (p.d : ℝ) * 1 := by linarith
          _ ≤ (p.d : ℝ) * r ^ 4 := mul_le_mul_of_nonneg_left h1' hd_pos.le
      have hmul2 : (p.d : ℝ) * 2 ≤ (p.d : ℝ) * ((p.d : ℝ) * r ^ 4 / (512 * (q : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbig hd_pos.le
      have hd16 : (16 : ℝ) ≤ (p.d : ℝ) := by exact_mod_cast p.hd
      linarith
    have hl_leR : ((2 * (p.l + p.d) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith [p.hl_hi]
    exact_mod_cast hl_leR
  have ht_half : 2 * (p.l + (p.d - p.k)) ≤ n := by
    have h1 : p.d - p.k ≤ p.d := Nat.sub_le _ _
    linarith
  have hl_half_c : p.l + p.k * τ * q ≤ n / 2 := by
    have h1 : p.k * τ * q ≤ p.d := hktq_le.trans (Nat.sub_le _ _)
    have h2 : (p.l + p.k * τ * q) * 2 ≤ n := by linarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h2
  have hdeps2 : (p.d : ℝ) * p.eps ^ 2 ≤ 2 * r ^ 2 := by
    have heps_ub : p.eps ≤ 20 * r ^ 5 / (16 * (q : ℝ) ^ 2 * (p.d : ℝ)) := by
      refine heps_hi.trans ?_
      rw [div_le_div_iff₀ hd_pos (by positivity)]
      have hmul : (p.k : ℝ) * Real.log (p.m : ℝ) ≤ (r ^ 4 / (16 * (q : ℝ) ^ 2)) * (20 * r) :=
        mul_le_mul hk_hi' hlogm_le (Real.log_nonneg (by
          have : 1 ≤ p.m := (Nat.one_le_pow 2 p.d (by have := p.hd; omega)).trans p.hdm
          exact_mod_cast this)) (by positivity)
      calc (p.k : ℝ) * Real.log (p.m : ℝ) * (16 * (q : ℝ) ^ 2 * (p.d : ℝ))
          ≤ ((r ^ 4 / (16 * (q : ℝ) ^ 2)) * (20 * r)) * (16 * (q : ℝ) ^ 2 * (p.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 20 * r ^ 5 * (p.d : ℝ) := by field_simp
    have hsq := pow_le_pow_left₀ p.heps_pos.le heps_ub 2
    calc (p.d : ℝ) * p.eps ^ 2
        ≤ (p.d : ℝ) * (20 * r ^ 5 / (16 * (q : ℝ) ^ 2 * (p.d : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hd_pos.le
      _ = 400 * r ^ 10 / (256 * (q : ℝ) ^ 4 * (p.d : ℝ)) := by field_simp; ring
      _ = (400 / (256 * (q : ℝ) ^ 4)) * r ^ 2 := by rw [← hr8]; field_simp
      _ ≤ 2 * r ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have : (16 : ℝ) ≤ (q : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hqR 4
            linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
          linarith
  have hpoly_loss_le : 32 * p.slack ^ 6 * ((n + 1 : ℕ) : ℝ) ≤ Real.exp (150 * r) := by
    have hslack_ub : p.slack ≤ 16 * r ^ 16 := by
      have hmR : (p.m : ℝ) ≤ 8 * (p.d : ℝ) ^ 2 := by exact_mod_cast hm_le
      calc p.slack ≤ 2 * (p.m : ℝ) := hslack_le
        _ ≤ 2 * (8 * (p.d : ℝ) ^ 2) := by linarith
        _ = 16 * r ^ 16 := by rw [← hr8]; ring
    have hn1_ub : ((n + 1 : ℕ) : ℝ) ≤ 9 * r ^ 24 := by
      have hmR : (p.m : ℝ) ≤ 8 * (p.d : ℝ) ^ 2 := by exact_mod_cast hm_le
      have h1 : (1 : ℝ) ≤ r ^ 24 := one_le_pow₀ (by linarith)
      have hmul : (p.m : ℝ) * (p.d : ℝ) ≤ 8 * (p.d : ℝ) ^ 2 * (p.d : ℝ) :=
        mul_le_mul_of_nonneg_right hmR hd_pos.le
      have h8r : 8 * (p.d : ℝ) ^ 2 * (p.d : ℝ) = 8 * r ^ 24 := by rw [← hr8]; ring
      dsimp only [n]
      push_cast
      linarith
    have hprod : 32 * p.slack ^ 6 * ((n + 1 : ℕ) : ℝ) ≤ r ^ 150 := by
      have hs6 : p.slack ^ 6 ≤ (16 * r ^ 16) ^ 6 :=
        pow_le_pow_left₀ (by linarith [p.hslack]) hslack_ub 6
      have hc : (32 : ℝ) * 16 ^ 6 * 9 ≤ r ^ 30 := by
        have h1 : (1000 : ℝ) ^ 30 ≤ r ^ 30 := pow_le_pow_left₀ (by norm_num) hr_ge1000 30
        linarith [show (32 : ℝ) * 16 ^ 6 * 9 ≤ (1000 : ℝ) ^ 30 by norm_num]
      calc 32 * p.slack ^ 6 * ((n + 1 : ℕ) : ℝ)
          ≤ 32 * (16 * r ^ 16) ^ 6 * (9 * r ^ 24) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs6 (by norm_num)) hn1_ub (by positivity)
              (by positivity)
        _ = (32 * 16 ^ 6 * 9) * r ^ 120 := by ring
        _ ≤ r ^ 30 * r ^ 120 := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = r ^ 150 := by ring
    refine hprod.trans ?_
    calc r ^ 150 ≤ (Real.exp r) ^ 150 :=
          pow_le_pow_left₀ hr_nn (by linarith [Real.add_one_le_exp r]) 150
      _ = Real.exp (150 * r) := by rw [← Real.exp_nat_mul]; norm_num
  exact ⟨hr_ge1000, hr_ge_qB, hr4, hr8, hlogd_ge, hlogm_ge, hτ_lo, hτ_hi, hτ_pos, hk_pos,
    hk_le_tau, hk_le_d48, hktq_le, ht_half, hl_half_c, hdeps2, hpoly_loss_le⟩

/-- **Quantitative asymptotic engine for Theorem 6.1 (`main.tex:588-596`, `main.tex:627`)**:
for any fixed finite field `K` (`q = |K|`) and upper-arity factor `B ≥ 1`, there exists an explicit
threshold `D₀` such that for any `GoldilocksParams p` with `p.d ≥ D₀`, `p.m ≤ 8 * p.d^2`,
`p.slack ≤ 2 * p.m`, `k ∈ [√d / (64 q^2), √d / (16 q^2)]`, and
`ε ∈ [k log m / (4 d), k log m / d]`, every depth-5 circuit computing `nwPoly K ι p.e` with either
formal degree `≤ 2 * p.d` (when `B ≥ 17`) or upper product fan-in `≤ B * √d` satisfies:
either `(c.highRankTerms τ).card > 2^(√d / 50)` or
`c.upper ≥ exp(√d log d / (1024 q^2)) > 2^(√d / 100)`. -/
theorem depthFive_highRank_or_upper_ge_of_goldilocks [Field K] [Fintype K] (B : ℕ) (hB : 1 ≤ B) :
    ∃ D₀ : ℕ, ∀ {E : Type*} [Field E] [Fintype E] [DecidableEq E]
      (p : GoldilocksParams), Fintype.card E = p.m → ∀ (ι : Fin p.d ↪ E)
      (c : DepthFiveCircuit K (Fin p.d × E)),
      D₀ ≤ p.d →
      p.m ≤ 8 * p.d ^ 2 →
      p.slack ≤ 2 * (p.m : ℝ) →
      Real.sqrt (p.d : ℝ) / (64 * (Fintype.card K : ℝ) ^ 2) ≤ (p.k : ℝ) →
      (p.k : ℝ) ≤ Real.sqrt (p.d : ℝ) / (16 * (Fintype.card K : ℝ) ^ 2) →
      (p.k : ℝ) * Real.log (p.m : ℝ) / (4 * (p.d : ℝ)) ≤ p.eps →
      p.eps ≤ (p.k : ℝ) * Real.log (p.m : ℝ) / (p.d : ℝ) →
      c.polynomial = nwPoly K ι p.e →
      ((17 ≤ B ∧ c.HasFormalDegreeLe (2 * p.d)) ∨
        ∃ M : ℕ, c.HasUpperArityLe M ∧ (M : ℝ) ≤ (B : ℝ) * Real.sqrt (p.d : ℝ)) →
      let τ : ℕ := Nat.ceil ((Fintype.card K : ℝ) * Real.sqrt (p.d : ℝ) / 4)
      (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 50) < ((c.highRankTerms τ).card : ℝ) ∨
        (Real.exp (Real.sqrt (p.d : ℝ) * Real.log (p.d : ℝ) /
            (1024 * (Fintype.card K : ℝ) ^ 2)) ≤ (c.upper : ℝ) ∧
          (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 100) < (c.upper : ℝ)) := by
  set q : ℕ := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  set D₀ : ℕ := max ((max 1000 (1000 * q ^ 3 * (B + 1))) ^ 8)
    (Nat.ceil (Real.exp (1024 * (q : ℝ) ^ 2)) + 1)
  refine ⟨D₀, ?_⟩
  intro E _ _ _ p hmE ι c hd_ge hm_le hslack_le hk_lo hk_hi heps_lo heps_hi hcomp hmode τ
  obtain ⟨hr_ge1000, hr_ge_qB, hr4, hr8, hlogd_ge, hlogm_ge, hτ_lo, hτ_hi, hτ_pos, hk_pos,
    hk_le_tau, hk_le_d48, hktq_le, ht_half, hl_half_c, hdeps2, hpoly_loss_le⟩ :=
    goldilocks_eighthRoot_bounds hq2 hB p hd_ge hm_le hslack_le hk_lo hk_hi heps_lo heps_hi
  set r : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (p.d : ℝ)))
  set n : ℕ := p.m * p.d
  have hd_pos : (0 : ℝ) < (p.d : ℝ) := by have := p.hd; positivity
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hk_lo' : r ^ 4 / (64 * (q : ℝ) ^ 2) ≤ (p.k : ℝ) := by rwa [hr4]
  have hk_hi' : (p.k : ℝ) ≤ r ^ 4 / (16 * (q : ℝ) ^ 2) := by rwa [hr4]
  by_cases hhigh : (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 50) < ((c.highRankTerms τ).card : ℝ)
  · exact Or.inl hhigh
  · right
    push Not at hhigh
    have hbad_small : ((c.highRankTerms τ).card : ℝ) *
        Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) * ((n + 1 : ℕ) : ℝ) ≤
      1 / (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6) := by
      have hexp_tau : (2 : ℝ) ^ (4 * Real.sqrt (p.d : ℝ) / 100) ≤
          Real.exp ((τ : ℝ) / (8 * (q : ℝ))) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        rw [← hr4]
        have hlt : Real.log 2 * (4 * r ^ 4 / 100) ≤ r ^ 4 / 32 := by
          have h1 := mul_le_mul_of_nonneg_right log_two_lt_seven_tenths.le
            (show 0 ≤ 4 * r ^ 4 / 100 by positivity)
          have hr4_nn : 0 ≤ r ^ 4 := by positivity
          linarith
        have htau_div : r ^ 4 / 32 ≤ (τ : ℝ) / (8 * (q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          calc r ^ 4 / 32 * (8 * (q : ℝ)) = (q : ℝ) * r ^ 4 / 4 := by ring
            _ ≤ (τ : ℝ) := hτ_lo
        linarith
      have hbad_exp : ((c.highRankTerms τ).card : ℝ) * Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) ≤
          Real.exp (-(r ^ 4 / 100)) := by
        have hinv : Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) ≤
            (2 : ℝ) ^ (-(4 * Real.sqrt (p.d : ℝ) / 100)) := by
          rw [Real.exp_neg, Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hexp_tau
        calc ((c.highRankTerms τ).card : ℝ) * Real.exp (-((τ : ℝ) / (8 * (q : ℝ))))
            ≤ (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 50) *
                (2 : ℝ) ^ (-(4 * Real.sqrt (p.d : ℝ) / 100)) :=
              mul_le_mul hhigh hinv (Real.exp_pos _).le (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = (2 : ℝ) ^ (-(Real.sqrt (p.d : ℝ) / 50)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ Real.exp (-(r ^ 4 / 100)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← hr4]
              apply Real.exp_le_exp.mpr
              have h1 := mul_le_mul_of_nonneg_right half_lt_log_two.le
                (show 0 ≤ r ^ 4 / 50 by positivity)
              linarith
      rw [le_div_iff₀ (by have := p.hslack; positivity)]
      calc ((c.highRankTerms τ).card : ℝ) * Real.exp (-((τ : ℝ) / (8 * (q : ℝ)))) *
            ((n + 1 : ℕ) : ℝ) * (32 * Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) * p.slack ^ 6)
          = (((c.highRankTerms τ).card : ℝ) * Real.exp (-((τ : ℝ) / (8 * (q : ℝ))))) *
              Real.exp (36 + 4 * (p.d : ℝ) * p.eps ^ 2) *
              (32 * p.slack ^ 6 * ((n + 1 : ℕ) : ℝ)) := by ring
        _ ≤ Real.exp (-(r ^ 4 / 100)) * Real.exp (36 + 8 * r ^ 2) * Real.exp (150 * r) := by
            refine mul_le_mul (mul_le_mul hbad_exp
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le)
              hpoly_loss_le (by have := p.hslack; positivity) (by positivity)
        _ = Real.exp (-(r ^ 4 / 100) + (36 + 8 * r ^ 2) + 150 * r) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            have hr2_ge : (1000 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr_ge1000 2
            have h150r : 150 * r ≤ r ^ 2 := by
              calc 150 * r ≤ r * r := mul_le_mul_of_nonneg_right (by linarith) hr_nn
                _ = r ^ 2 := by ring
            have h1000r2 : 1000 * r ^ 2 ≤ r ^ 4 := by
              calc 1000 * r ^ 2 ≤ r ^ 2 * r ^ 2 :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = r ^ 4 := by ring
            linarith
        _ = 1 := Real.exp_zero
    have hn_card : Fintype.card (Fin p.d × E) = n := by
      rw [Fintype.card_prod, Fintype.card_fin, hmE, mul_comm]
    have hM_ex : ∃ M : ℕ, (M : ℝ) ≤ (B : ℝ) * r ^ 4 ∧
        (∀ (center : (Fin p.d × E) → K) (S : Finset ((Fin p.d × E) → K)),
          (∀ a ∈ S, InCubeTranslate center a) →
          Disjoint S (badPoints c τ (p.k : ℝ)) →
          evalShiftedPartialMeasure p.k p.l S c.polynomial ≤
            c.upper * M.choose p.k * (n + 1) * (n.choose (p.l + p.k * τ * q))) := by
      rcases hmode with ⟨hB17, hdeg⟩ | ⟨M, hM, hM_le⟩
      · refine ⟨4 * p.d / τ + 1, ?_, fun center S hScube hSdisj => ?_⟩
        · have hdiv : ((4 * p.d / τ : ℕ) : ℝ) ≤ 4 * (p.d : ℝ) / (τ : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self (4 * p.d) τ
          have hdiv2 : 4 * (p.d : ℝ) / (τ : ℝ) ≤ 16 * r ^ 4 / (q : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 4 * (p.d : ℝ) * (q : ℝ) = 16 * r ^ 4 * ((q : ℝ) * r ^ 4 / 4) := by
                  rw [← hr8]; ring
              _ ≤ 16 * r ^ 4 * (τ : ℝ) := mul_le_mul_of_nonneg_left hτ_lo (by positivity)
          have hdiv3 : 16 * r ^ 4 / (q : ℝ) ≤ 16 * r ^ 4 :=
            div_le_self (by positivity) (by linarith)
          have h17R : (17 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB17
          have hr4_ge1 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ (by linarith)
          have h17_mul : 17 * r ^ 4 ≤ (B : ℝ) * r ^ 4 :=
            mul_le_mul_of_nonneg_right h17R (by positivity)
          push_cast
          linarith
        · have hk_le_M : p.k ≤ 4 * p.d / τ + 1 := by
            have : (p.k : ℝ) ≤ ((4 * p.d / τ + 1 : ℕ) : ℝ) := by
              have hdiv_ge : 4 * (p.d : ℝ) / (τ : ℝ) - 1 ≤ ((4 * p.d / τ : ℕ) : ℝ) := by
                have hlt := Nat.lt_mul_div_succ (4 * p.d) hτ_pos
                have hltR : (4 * (p.d : ℝ)) < (((4 * p.d / τ : ℕ) : ℝ) + 1) * (τ : ℝ) := by
                  have h1 : 4 * p.d < (4 * p.d / τ + 1) * τ := by
                    simpa [mul_comm] using hlt
                  exact_mod_cast h1
                have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (τ : ℝ))).mpr hltR
                linarith
              have hlow : 12 * r ^ 4 / (q : ℝ) ≤ 4 * (p.d : ℝ) / (τ : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                calc 12 * r ^ 4 * (τ : ℝ) ≤ 12 * r ^ 4 * ((q : ℝ) * r ^ 4 / 3) :=
                      mul_le_mul_of_nonneg_left hτ_hi (by positivity)
                  _ = 4 * (p.d : ℝ) * (q : ℝ) := by rw [← hr8]; ring
              have hcomp' : r ^ 4 / (16 * (q : ℝ) ^ 2) ≤ 12 * r ^ 4 / (q : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have h1 : (q : ℝ) ≤ 192 * (q : ℝ) ^ 2 := by
                  have : (q : ℝ) ≤ (q : ℝ) ^ 2 := le_trans (by simp)
                    (pow_le_pow_right₀ (by linarith) (show 1 ≤ 2 by norm_num))
                  linarith
                calc r ^ 4 * (q : ℝ) ≤ r ^ 4 * (192 * (q : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 12 * r ^ 4 * (16 * (q : ℝ) ^ 2) := by ring
              push_cast
              linarith
            exact_mod_cast this
          have h := evalShiftedPartialMeasure_circuit_le_upper c hτ_pos hdeg hk_le_M
            (by rw [hn_card]; exact hl_half_c) hScube hSdisj
          rwa [hn_card] at h
      · refine ⟨max M p.k, ?_, fun center S hScube hSdisj => ?_⟩
        · rcases le_or_gt M p.k with hMk | hMk
          · rw [max_eq_right hMk]
            have : r ^ 4 / (16 * (q : ℝ) ^ 2) ≤ (B : ℝ) * r ^ 4 := by
              calc r ^ 4 / (16 * (q : ℝ) ^ 2) ≤ r ^ 4 :=
                    div_le_self (by positivity) (by
                      have := pow_le_pow_left₀ (by norm_num) hqR 2
                      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
                _ = 1 * r ^ 4 := (one_mul _).symm
                _ ≤ (B : ℝ) * r ^ 4 := mul_le_mul_of_nonneg_right hBR (by positivity)
            linarith
          · rw [max_eq_left hMk.le, ← hr4] at *
            exact hM_le
        · have hM' : c.HasUpperArityLe (max M p.k) := fun t => (hM t).trans (le_max_left M p.k)
          have h := evalShiftedPartialMeasure_circuit_le_upper_of_upperArityLe c hM'
            (le_max_right M p.k) (by rw [hn_card]; exact hl_half_c) hScube hSdisj
          rwa [hn_card] at h
    obtain ⟨M, hM_le, hcirc_ub⟩ := hM_ex
    have hcore := depthFive_core_lower_bound p hmE ι c hcomp hk_le_tau hktq_le ht_half
      hbad_small hcirc_ub
    exact goldilocks_upper_from_core hqR hBR hr_ge1000 hr_ge_qB hr4 hr8 hd_pos hlogd_ge hlogm_ge
      p.heps_pos p.heps_le p.hslack hk_pos hk_lo' hk_hi' hτ_hi
      (by have := p.hke; have := p.hed; omega)
      hk_le_d48 hktq_le heps_lo hdeps2 hpoly_loss_le hM_le hcore

/-- **Theorem 6.1** (`main.tex:588-596`): for every fixed finite field `K` (`q = |K|`), there is a
threshold `D₀` such that for any Goldilocks-zone parameters `p` with `p.d ≥ D₀`, `p.m ≤ 8 * p.d^2`,
`p.slack ≤ 2 * p.m`, `k ∈ [√d / (64 q^2), √d / (16 q^2)]`, and `ε ∈ [k log m / (4 d), k log m / d]`,
every depth-5 circuit over `K` of formal degree `≤ 2 * p.d` computing `nwPoly K ι p.e` has size
strictly greater than `2 ^ (√d / 100)`. -/
theorem depthFive_size_gt_of_goldilocks [Field K] [Fintype K] :
    ∃ D₀ : ℕ, ∀ {E : Type*} [Field E] [Fintype E] [DecidableEq E]
      (p : GoldilocksParams), Fintype.card E = p.m → ∀ (ι : Fin p.d ↪ E)
      (c : DepthFiveCircuit K (Fin p.d × E)),
      D₀ ≤ p.d →
      p.m ≤ 8 * p.d ^ 2 →
      p.slack ≤ 2 * (p.m : ℝ) →
      Real.sqrt (p.d : ℝ) / (64 * (Fintype.card K : ℝ) ^ 2) ≤ (p.k : ℝ) →
      (p.k : ℝ) ≤ Real.sqrt (p.d : ℝ) / (16 * (Fintype.card K : ℝ) ^ 2) →
      (p.k : ℝ) * Real.log (p.m : ℝ) / (4 * (p.d : ℝ)) ≤ p.eps →
      p.eps ≤ (p.k : ℝ) * Real.log (p.m : ℝ) / (p.d : ℝ) →
      c.polynomial = nwPoly K ι p.e →
      c.HasFormalDegreeLe (2 * p.d) →
      (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 100) < (c.size : ℝ) := by
  obtain ⟨D₀, hD₀⟩ := depthFive_highRank_or_upper_ge_of_goldilocks (K := K) 17 (by norm_num)
  refine ⟨D₀, fun p hmE ι c hd hm hs hkl hkh hel heh hcomp hdeg => ?_⟩
  set τ := Nat.ceil ((Fintype.card K : ℝ) * Real.sqrt (p.d : ℝ) / 4)
  have htr := hD₀ p hmE ι c hd hm hs hkl hkh hel heh hcomp (Or.inl ⟨le_rfl, hdeg⟩)
  rcases htr with hhigh | ⟨_, hup⟩
  · have hcard_le : ((c.highRankTerms τ).card : ℝ) ≤ (c.size : ℝ) := by
      have h1 : (c.highRankTerms τ).card ≤ c.lower := by
        simpa using Finset.card_le_univ (c.highRankTerms τ)
      have h2 : c.lower ≤ c.size := by rw [DepthFiveCircuit.size_eq_add]; omega
      exact_mod_cast h1.trans h2
    have hpow_lt : (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 100) ≤
        (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 50) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
      linarith
    exact lt_of_le_of_lt hpow_lt (lt_of_lt_of_le hhigh hcard_le)
  · have hup_le : (c.upper : ℝ) ≤ (c.size : ℝ) := by
      have : c.upper ≤ c.size := by rw [DepthFiveCircuit.size_eq_add]; omega
      exact_mod_cast this
    exact lt_of_lt_of_le hup hup_le

end MainTheoremFixedField

end Papers.arxiv_1507_00177
