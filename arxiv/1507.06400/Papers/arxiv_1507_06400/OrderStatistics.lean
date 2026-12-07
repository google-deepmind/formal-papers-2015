module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. El-Damcese, Abdelfattah Mustafa, B.
   S. El-Desouky, M. E. Mustafa, "The Odd Generalized Exponential Gompertz Distribution",
   arXiv:1507.06400, https://arxiv.org/abs/1507.06400. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1507_06400.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Order Statistics of the Odd Generalized Exponential Gompertz Distribution

This module formalizes Section 4 of El-Damcese, Mustafa, El-Desouky, and Mustafa
(`arXiv:1507.06400`), establishing the closed-form beta-binomial and linear-mixture representations
for the probability density functions of order statistics from an i.i.d.
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ sample, together with their exact cumulative
distribution functions, pushforward laws, and Lebesgue densities.

## Main definitions

* `Papers.arxiv_1507_06400.ogeGOrderStatBetaPDF` — the classical beta-type order-statistic density
  for the $r$-th smallest of $n$ independent $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$
  variates;
* `Papers.arxiv_1507_06400.ogeGOrderStatWeight` — the alternating combinatorial mixture weight
  associated with index $i \in \{0, \dots, n - r\}$;
* `Papers.arxiv_1507_06400.ogeGOrderStatMixturePDF` — the finite linear mixture of
  $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, (r + i)\beta)$ densities.

## Main results

* `Papers.arxiv_1507_06400.inv_beta_nat_eq` and
  `Papers.arxiv_1507_06400.ogeGPDFReal_mul_ogeGCDF_pow` — reciprocal beta normalization and power
  absorption identities for the $\mathrm{OGE\text{-}G}$ density;
* `Papers.arxiv_1507_06400.one_sub_pow_eq_sum`,
  `Papers.arxiv_1507_06400.ogeGOrderStatBetaPDF_eq_sum`, and
  `Papers.arxiv_1507_06400.ogeGOrderStatBetaPDF_eq_mixturePDF` — equivalence between the
  beta-type order-statistic density and the finite $\mathrm{OGE\text{-}G}$ shape mixture;
* `Papers.arxiv_1507_06400.ogeGOrderStatMixturePDF_nonneg`,
  `Papers.arxiv_1507_06400.sum_ogeGOrderStatWeight_eq_one`, and
  `Papers.arxiv_1507_06400.integral_ogeGOrderStatMixturePDF` — pointwise nonnegativity, weight
  normalization, and unit total integral of the order-statistic mixture density;
* `Papers.arxiv_1507_06400.cdf_orderStatistic_ogeGMeasure`,
  `Papers.arxiv_1507_06400.hasDerivAt_cdf_orderStatistic_ogeGMeasure`,
  `Papers.arxiv_1507_06400.map_orderStatistic_ogeGMeasure`,
  `Papers.arxiv_1507_06400.hasPDF_orderStatistic_ogeG`, and
  `Papers.arxiv_1507_06400.pdf_orderStatistic_ogeG` — exact CDF, derivative, `withDensity`
  measure identification, and Lebesgue density for i.i.d. $\mathrm{OGE\text{-}G}$ order
  statistics.

## Source correspondence

* Section 4, Eqs. (13)–(16) of `OGE-G.tex` (`arXiv:1507.06400v3`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_1507_06400

variable {α lam c β x : ℝ}

/-! ### Order-Statistic Density Definitions and Basic API -/

/-- Beta-type probability density function of the `r`-th order statistic in a sample of size `n`
from the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGOrderStatBetaPDF (α lam c β : ℝ) (n r : ℕ) (x : ℝ) : ℝ :=
  (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
    (ogeGCDF α lam c β x) ^ (r - 1) * (1 - ogeGCDF α lam c β x) ^ (n - r) *
    ogeGPDFReal α lam c β x

/-- Unfolding lemma for `ogeGOrderStatBetaPDF`. -/
theorem ogeGOrderStatBetaPDF_def (α lam c β : ℝ) (n r : ℕ) (x : ℝ) :
    ogeGOrderStatBetaPDF α lam c β n r x =
      (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
        (ogeGCDF α lam c β x) ^ (r - 1) * (1 - ogeGCDF α lam c β x) ^ (n - r) *
        ogeGPDFReal α lam c β x := rfl

/-- Alternating combinatorial weight for the `i`-th component in the $\mathrm{OGE\text{-}G}$
order-statistic mixture representation. -/
@[expose] def ogeGOrderStatWeight (n r i : ℕ) : ℝ :=
  ((-1 : ℝ) ^ i * (Nat.factorial n : ℝ)) /
    ((Nat.factorial i : ℝ) * (Nat.factorial (r - 1) : ℝ) *
      (Nat.factorial (n - r - i) : ℝ) * ((r + i : ℕ) : ℝ))

/-- Unfolding lemma for `ogeGOrderStatWeight`. -/
theorem ogeGOrderStatWeight_def (n r i : ℕ) :
    ogeGOrderStatWeight n r i =
      ((-1 : ℝ) ^ i * (Nat.factorial n : ℝ)) /
        ((Nat.factorial i : ℝ) * (Nat.factorial (r - 1) : ℝ) *
          (Nat.factorial (n - r - i) : ℝ) * ((r + i : ℕ) : ℝ)) := rfl

/-- Linear-mixture probability density function of the `r`-th order statistic in a sample of size
`n` from the $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ distribution. -/
@[expose] def ogeGOrderStatMixturePDF (α lam c β : ℝ) (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n - r + 1),
    ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x

/-- Unfolding lemma for `ogeGOrderStatMixturePDF`. -/
theorem ogeGOrderStatMixturePDF_def (α lam c β : ℝ) (n r : ℕ) (x : ℝ) :
    ogeGOrderStatMixturePDF α lam c β n r x =
      ∑ i ∈ Finset.range (n - r + 1),
        ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x := rfl

/-- On the nonpositive half-line, `ogeGOrderStatBetaPDF` vanishes. -/
@[simp] theorem ogeGOrderStatBetaPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (α lam c β : ℝ)
    (n r : ℕ) :
    ogeGOrderStatBetaPDF α lam c β n r x = 0 := by
  rw [ogeGOrderStatBetaPDF_def, ogeGPDFReal_of_nonpos hx, mul_zero]

/-- Outside the positive parameter octant, `ogeGOrderStatBetaPDF` vanishes. -/
@[simp] theorem ogeGOrderStatBetaPDF_of_not_pos
    (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β)) (n r : ℕ) (x : ℝ) :
    ogeGOrderStatBetaPDF α lam c β n r x = 0 := by
  rw [ogeGOrderStatBetaPDF_def, ogeGPDFReal_of_not_pos h, mul_zero]

/-- At rank zero, `ogeGOrderStatBetaPDF` vanishes. -/
@[simp] theorem ogeGOrderStatBetaPDF_zero_rank (α lam c β : ℝ) (n : ℕ) (x : ℝ) :
    ogeGOrderStatBetaPDF α lam c β n 0 x = 0 := by
  rw [ogeGOrderStatBetaPDF_def, ProbabilityTheory.beta, Nat.cast_zero, Real.Gamma_zero,
    zero_mul, zero_div, div_zero, zero_mul, zero_mul, zero_mul]

/-- On the nonpositive half-line, `ogeGOrderStatMixturePDF` vanishes. -/
@[simp] theorem ogeGOrderStatMixturePDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (α lam c β : ℝ)
    (n r : ℕ) :
    ogeGOrderStatMixturePDF α lam c β n r x = 0 := by
  rw [ogeGOrderStatMixturePDF_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ogeGPDFReal_of_nonpos hx, mul_zero]

/-- Outside the positive parameter octant, `ogeGOrderStatMixturePDF` vanishes. -/
@[simp] theorem ogeGOrderStatMixturePDF_of_not_pos
    (h : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < β)) (n r : ℕ) (x : ℝ) :
    ogeGOrderStatMixturePDF α lam c β n r x = 0 := by
  rw [ogeGOrderStatMixturePDF_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : ¬ (0 < α ∧ 0 < lam ∧ 0 < c ∧ 0 < ((r + i : ℕ) : ℝ) * β) := by
    rintro ⟨hα, hlam, hc, hβ'⟩
    have hβ : 0 < β := by
      by_contra hle
      exact hβ'.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt hle))
    exact h ⟨hα, hlam, hc, hβ⟩
  rw [ogeGPDFReal_of_not_pos hnot, mul_zero]

/-- Everywhere, `ogeGOrderStatBetaPDF` is nonnegative. -/
theorem ogeGOrderStatBetaPDF_nonneg (α lam c β : ℝ) (n r : ℕ) (x : ℝ) :
    0 ≤ ogeGOrderStatBetaPDF α lam c β n r x := by
  rw [ogeGOrderStatBetaPDF_def, ProbabilityTheory.beta]
  have hbeta : 0 ≤ Real.Gamma (r : ℝ) * Real.Gamma ((n - r + 1 : ℕ) : ℝ) /
      Real.Gamma ((r : ℝ) + ((n - r + 1 : ℕ) : ℝ)) :=
    div_nonneg
      (mul_nonneg (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _))
        (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _)))
      (Real.Gamma_nonneg_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr hbeta) (pow_nonneg (ogeGCDF_nonneg α lam c β x) _))
      (pow_nonneg (sub_nonneg.mpr (ogeGCDF_le_one α lam c β x)) _))
    (ogeGPDFReal_nonneg α lam c β x)

/-- The beta-type order-statistic density `ogeGOrderStatBetaPDF` is measurable. -/
@[fun_prop] theorem measurable_ogeGOrderStatBetaPDF (α lam c β : ℝ) (n r : ℕ) :
    Measurable (ogeGOrderStatBetaPDF α lam c β n r) := by
  have hfun : ogeGOrderStatBetaPDF α lam c β n r = fun x : ℝ ↦
      (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
        (ogeGCDF α lam c β x) ^ (r - 1) * (1 - ogeGCDF α lam c β x) ^ (n - r) *
        ogeGPDFReal α lam c β x :=
    funext (ogeGOrderStatBetaPDF_def α lam c β n r)
  rw [hfun]
  have hcdf : Measurable (ogeGCDF α lam c β) := (continuous_ogeGCDF α lam c β).measurable
  have hpdf : Measurable (ogeGPDFReal α lam c β) := measurable_ogeGPDFReal α lam c β
  fun_prop

/-- The mixture order-statistic density `ogeGOrderStatMixturePDF` is measurable. -/
@[fun_prop] theorem measurable_ogeGOrderStatMixturePDF (α lam c β : ℝ) (n r : ℕ) :
    Measurable (ogeGOrderStatMixturePDF α lam c β n r) := by
  have hfun : ogeGOrderStatMixturePDF α lam c β n r = fun x : ℝ ↦
      ∑ i ∈ Finset.range (n - r + 1),
        ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x :=
    funext (ogeGOrderStatMixturePDF_def α lam c β n r)
  rw [hfun]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β)).const_mul _

/-! ### Exact Algebraic and Mixture Identities -/

/-- Reciprocal beta function at positive natural arguments in terms of factorials. -/
theorem inv_beta_nat_eq {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ) =
      (Nat.factorial n : ℝ) /
        ((Nat.factorial (r - 1) : ℝ) * (Nat.factorial (n - r) : ℝ)) := by
  rw [ProbabilityTheory.beta]
  have hr_eq : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hr1, Nat.cast_one, sub_add_cancel]
  have hnr_eq : ((n - r + 1 : ℕ) : ℝ) = ((n - r : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have hsum_eq : (r : ℝ) + ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast (show r + (n - r + 1) = n + 1 by omega)
  rw [hsum_eq, hr_eq, hnr_eq, Real.Gamma_nat_eq_factorial (r - 1),
    Real.Gamma_nat_eq_factorial (n - r), Real.Gamma_nat_eq_factorial n, one_div_div]

/-- Multiplying `ogeGPDFReal` by `(ogeGCDF) ^ (m - 1)` rescales the shape parameter by `m`. -/
theorem ogeGPDFReal_mul_ogeGCDF_pow (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ogeGPDFReal α lam c β x * (ogeGCDF α lam c β x) ^ (m - 1) =
      (1 / (m : ℝ)) * ogeGPDFReal α lam c ((m : ℝ) * β) x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmβ : 0 < (m : ℝ) * β := mul_pos hm_pos hβ
  rcases le_or_gt x 0 with hx | hx
  · rw [ogeGPDFReal_of_nonpos hx, ogeGPDFReal_of_nonpos hx, zero_mul, mul_zero]
  · rw [ogeGPDFReal_of_pos hα hlam hc hβ hx, ogeGCDF_of_pos hα hlam hc hβ hx,
      ogeGPDFReal_of_pos hα hlam hc hmβ hx]
    set u : ℝ := 1 - Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1))
    have hu_pos : 0 < u := by
      have hin : 0 < α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1) :=
        mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr
          (mul_pos (div_pos hlam hc) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc hx))))))
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hrpow : u ^ (β - 1) * (u ^ β) ^ (m - 1) = u ^ ((m : ℝ) * β - 1) := by
      rw [← Real.rpow_natCast (u ^ β) (m - 1), ← Real.rpow_mul hu_pos.le,
        ← Real.rpow_add hu_pos, Nat.cast_sub hm, Nat.cast_one]
      congr 1
      ring
    calc
      α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
          Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
          u ^ (β - 1) * (u ^ β) ^ (m - 1)
        = α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
            Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
            (u ^ (β - 1) * (u ^ β) ^ (m - 1)) := by ring
      _ = α * β * lam * Real.exp (c * x) * Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
            Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
            u ^ ((m : ℝ) * β - 1) := by rw [hrpow]
      _ = (1 / (m : ℝ)) * (α * ((m : ℝ) * β) * lam * Real.exp (c * x) *
            Real.exp ((lam / c) * (Real.exp (c * x) - 1)) *
            Real.exp (-α * (Real.exp ((lam / c) * (Real.exp (c * x) - 1)) - 1)) *
            u ^ ((m : ℝ) * β - 1)) := by
          field_simp [hm_pos.ne']

/-- Binomial expansion of `(1 - ogeGCDF α lam c β x) ^ (n - r)`. -/
theorem one_sub_pow_eq_sum (α lam c β : ℝ) (n r : ℕ) (x : ℝ) :
    (1 - ogeGCDF α lam c β x) ^ (n - r) =
      ∑ i ∈ Finset.range (n - r + 1),
        (Nat.choose (n - r) i : ℝ) * (-1 : ℝ) ^ i * (ogeGCDF α lam c β x) ^ i := by
  rw [sub_eq_neg_add 1 _, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
  ring

/-- Intermediate binomial-sum representation of `ogeGOrderStatBetaPDF`. -/
theorem ogeGOrderStatBetaPDF_eq_sum (α lam c β : ℝ) (n r : ℕ) (x : ℝ) :
    ogeGOrderStatBetaPDF α lam c β n r x =
      (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) * ogeGPDFReal α lam c β x *
        ∑ i ∈ Finset.range (n - r + 1),
          (Nat.choose (n - r) i : ℝ) * (-1 : ℝ) ^ i * (ogeGCDF α lam c β x) ^ (i + r - 1) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [ogeGOrderStatBetaPDF_zero_rank, ProbabilityTheory.beta, Nat.cast_zero, Real.Gamma_zero,
      zero_mul, zero_div, div_zero, zero_mul, zero_mul]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    rw [ogeGOrderStatBetaPDF_def, one_sub_pow_eq_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : r - 1 + i = i + r - 1 := by omega
    calc
      (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
          (ogeGCDF α lam c β x) ^ (r - 1) *
          ((Nat.choose (n - r) i : ℝ) * (-1 : ℝ) ^ i * (ogeGCDF α lam c β x) ^ i) *
          ogeGPDFReal α lam c β x
        = (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) * ogeGPDFReal α lam c β x *
            ((Nat.choose (n - r) i : ℝ) * (-1 : ℝ) ^ i *
              ((ogeGCDF α lam c β x) ^ (r - 1) * (ogeGCDF α lam c β x) ^ i)) := by ring
      _ = (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) * ogeGPDFReal α lam c β x *
            ((Nat.choose (n - r) i : ℝ) * (-1 : ℝ) ^ i *
              (ogeGCDF α lam c β x) ^ (i + r - 1)) := by
          rw [← pow_add, hexp]

private lemma orderStat_poly_identity {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (u : ℝ) :
    (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) * u ^ (r - 1) * (1 - u) ^ (n - r) =
      ∑ i ∈ Finset.range (n - r + 1),
        ogeGOrderStatWeight n r i * (((r + i : ℕ) : ℝ) * u ^ (r - 1 + i)) := by
  rw [inv_beta_nat_eq hr1 hrn, sub_eq_neg_add 1 u, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose : ((Nat.choose (n - r) i : ℕ) : ℝ) * ((Nat.factorial i : ℕ) : ℝ) *
      ((Nat.factorial (n - r - i) : ℕ) : ℝ) = ((Nat.factorial (n - r) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
  have hpow : u ^ (r - 1) * u ^ i = u ^ (r - 1 + i) := (pow_add u (r - 1) i).symm
  have hi_ne : ((Nat.factorial i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hr_ne : ((Nat.factorial (r - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
  have hnri_ne : ((Nat.factorial (n - r - i) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r - i))
  have hri_ne : ((r + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchoose_ne : ((Nat.choose (n - r) i : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
  rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ogeGOrderStatWeight_def]
  calc
    (Nat.factorial n : ℝ) / ((Nat.factorial (r - 1) : ℝ) * (Nat.factorial (n - r) : ℝ)) *
        u ^ (r - 1) * ((-1 : ℝ) ^ i * u ^ i * (Nat.choose (n - r) i : ℝ))
      = ((Nat.factorial n : ℝ) / ((Nat.factorial (r - 1) : ℝ) * (Nat.factorial (n - r) : ℝ)) *
          (Nat.choose (n - r) i : ℝ) * (-1 : ℝ) ^ i) * (u ^ (r - 1) * u ^ i) := by ring
    _ = ((-1 : ℝ) ^ i * (Nat.factorial n : ℝ)) /
          ((Nat.factorial i : ℝ) * (Nat.factorial (r - 1) : ℝ) *
            (Nat.factorial (n - r - i) : ℝ) * ((r + i : ℕ) : ℝ)) *
          (((r + i : ℕ) : ℝ) * u ^ (r - 1 + i)) := by
        rw [hpow, ← hchoose]
        field_simp [hi_ne, hr_ne, hnri_ne, hri_ne, hchoose_ne]

/-- The beta-type order-statistic density equals the finite linear mixture of
$\mathrm{OGE\text{-}G}$ densities with shapes `(r + i) * β`. -/
theorem ogeGOrderStatBetaPDF_eq_mixturePDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (x : ℝ) :
    ogeGOrderStatBetaPDF α lam c β n r x = ogeGOrderStatMixturePDF α lam c β n r x := by
  rw [ogeGOrderStatBetaPDF_def, orderStat_poly_identity hr1 hrn (ogeGCDF α lam c β x),
    Finset.sum_mul, ogeGOrderStatMixturePDF_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hri_pos : 0 < r + i := by omega
  have hexp : r - 1 + i = r + i - 1 := by omega
  have hri_ne : ((r + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hri_pos.ne'
  calc
    ogeGOrderStatWeight n r i * (((r + i : ℕ) : ℝ) * (ogeGCDF α lam c β x) ^ (r - 1 + i)) *
        ogeGPDFReal α lam c β x
      = ogeGOrderStatWeight n r i * ((r + i : ℕ) : ℝ) *
          (ogeGPDFReal α lam c β x * (ogeGCDF α lam c β x) ^ (r + i - 1)) := by
        rw [hexp]; ring
    _ = ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x := by
        rw [ogeGPDFReal_mul_ogeGCDF_pow hα hlam hc hβ hri_pos x]
        field_simp [hri_ne]

/-- At positive parameters and valid order-statistic rank `1 ≤ r ≤ n`,
`ogeGOrderStatMixturePDF` is everywhere nonnegative. -/
theorem ogeGOrderStatMixturePDF_nonneg (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (x : ℝ) :
    0 ≤ ogeGOrderStatMixturePDF α lam c β n r x := by
  rw [← ogeGOrderStatBetaPDF_eq_mixturePDF hα hlam hc hβ hr1 hrn x]
  exact ogeGOrderStatBetaPDF_nonneg α lam c β n r x

/-- For `1 ≤ r ≤ n`, the alternating order-statistic mixture weights sum to `1`. -/
theorem sum_ogeGOrderStatWeight_eq_one {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∑ i ∈ Finset.range (n - r + 1), ogeGOrderStatWeight n r i = 1 := by
  have hint_rhs : ∀ i ∈ Finset.range (n - r + 1), IntervalIntegrable
      (fun u : ℝ ↦ ogeGOrderStatWeight n r i * (((r + i : ℕ) : ℝ) * u ^ (r - 1 + i)))
      volume 0 1 := fun i _ ↦
    (by fun_prop : Continuous fun u : ℝ ↦
      ogeGOrderStatWeight n r i * (((r + i : ℕ) : ℝ) * u ^ (r - 1 + i))).intervalIntegrable 0 1
  have hint_eq :
      (∫ u in (0 : ℝ)..1, (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
        u ^ (r - 1) * (1 - u) ^ (n - r)) =
      ∫ u in (0 : ℝ)..1, ∑ i ∈ Finset.range (n - r + 1),
        ogeGOrderStatWeight n r i * (((r + i : ℕ) : ℝ) * u ^ (r - 1 + i)) :=
    intervalIntegral.integral_congr fun u _ ↦ orderStat_poly_identity hr1 hrn u
  rw [intervalIntegral.integral_finsetSum hint_rhs] at hint_eq
  have hlhs : ∫ u in (0 : ℝ)..1,
      (1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
        u ^ (r - 1) * (1 - u) ^ (n - r) = 1 := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hnr_pos : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hbeta_int : ∫ u in (0 : ℝ)..1, u ^ (r - 1) * (1 - u) ^ (n - r) =
        ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ) := by
      have hfun : (fun u : ℝ ↦ u ^ (r - 1) * (1 - u) ^ (n - r)) =
          fun u : ℝ ↦ u ^ ((r : ℝ) - 1) * (1 - u) ^ (((n - r + 1 : ℕ) : ℝ) - 1) := by
        ext u
        rw [← Real.rpow_natCast u (r - 1), ← Real.rpow_natCast (1 - u) (n - r),
          Nat.cast_sub hr1, Nat.cast_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [hfun, TauCeti.integral_rpow_mul_one_sub_rpow hr_pos hnr_pos]
    rw [hbeta_int, one_div_mul_cancel (ProbabilityTheory.beta_pos hr_pos hnr_pos).ne']
  have hrhs : ∑ i ∈ Finset.range (n - r + 1),
      (∫ u in (0 : ℝ)..1, ogeGOrderStatWeight n r i * (((r + i : ℕ) : ℝ) * u ^ (r - 1 + i))) =
      ∑ i ∈ Finset.range (n - r + 1), ogeGOrderStatWeight n r i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hri_eq : ((r - 1 + i : ℕ) : ℝ) + 1 = ((r + i : ℕ) : ℝ) := by
      exact_mod_cast (show r - 1 + i + 1 = r + i by omega)
    have hri_ne : ((r + i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hri_eq]
    field_simp [hri_ne]
  exact hrhs.symm.trans (hint_eq.symm.trans hlhs)

/-- At positive parameters, `ogeGPDFReal` is Lebesgue integrable on `ℝ`. -/
theorem integrable_ogeGPDFReal (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β) :
    Integrable (ogeGPDFReal α lam c β) := by
  have hprob := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ogeGMeasure α lam c β) := integrable_const 1
  rw [integrable_ogeGMeasure_iff] at h1
  simpa using h1

/-- At positive parameters and positive order-statistic rank `1 ≤ r`,
`ogeGOrderStatMixturePDF` is Lebesgue integrable on `ℝ`. -/
theorem integrable_ogeGOrderStatMixturePDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) (n : ℕ) {r : ℕ} (hr1 : 1 ≤ r) :
    Integrable (ogeGOrderStatMixturePDF α lam c β n r) := by
  have hfun : ogeGOrderStatMixturePDF α lam c β n r = fun x : ℝ ↦
      ∑ i ∈ Finset.range (n - r + 1),
        ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x :=
    funext (ogeGOrderStatMixturePDF_def α lam c β n r)
  rw [hfun]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hri_pos : 0 < r + i := by omega
  exact (integrable_ogeGPDFReal hα hlam hc (mul_pos (Nat.cast_pos.mpr hri_pos) hβ)).const_mul _

/-- At positive parameters and valid order-statistic rank `1 ≤ r ≤ n`, the Bochner integral of
`ogeGOrderStatMixturePDF` over `ℝ` equals `1`. -/
theorem integral_ogeGOrderStatMixturePDF (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    ∫ x, ogeGOrderStatMixturePDF α lam c β n r x = 1 := by
  have hfun : ogeGOrderStatMixturePDF α lam c β n r = fun x : ℝ ↦
      ∑ i ∈ Finset.range (n - r + 1),
        ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x :=
    funext (ogeGOrderStatMixturePDF_def α lam c β n r)
  rw [hfun]
  have hint : ∀ i ∈ Finset.range (n - r + 1),
      Integrable (fun x ↦ ogeGOrderStatWeight n r i *
        ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x) := fun i _ ↦
    (integrable_ogeGPDFReal hα hlam hc (mul_pos (Nat.cast_pos.mpr (by omega)) hβ)).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∑ i ∈ Finset.range (n - r + 1),
      (∫ x, ogeGOrderStatWeight n r i * ogeGPDFReal α lam c (((r + i : ℕ) : ℝ) * β) x) =
      ∑ i ∈ Finset.range (n - r + 1), ogeGOrderStatWeight n r i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul,
      integral_ogeGPDFReal hα hlam hc (mul_pos (Nat.cast_pos.mpr (by omega)) hβ), mul_one]
  rw [hterm, sum_ogeGOrderStatWeight_eq_one hr1 hrn]

/-! ### Probabilistic Order-Statistic Law and Density Theorem -/

/-- Exact cumulative distribution function of the `k`-th order statistic (0-indexed) of `n`
independent $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ variates. -/
theorem cdf_orderStatistic_ogeGMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {n : ℕ} (k : Fin n) (t : ℝ) :
    ProbabilityTheory.cdf
        ((Measure.pi fun _ : Fin n ↦ ogeGMeasure α lam c β).map (TauCeti.orderStatistic k)) t =
      ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n,
        (n.choose j : ℝ) * (ogeGCDF α lam c β t) ^ j * (1 - ogeGCDF α lam c β t) ^ (n - j) := by
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  rw [TauCeti.Probability.cdf_map_orderStatistic_pi, cdf_ogeGMeasure_eq hα hlam hc hβ t]

private lemma choose_mul_sub_eq_choose_succ_mul {n j : ℕ} (hj : j < n) :
    (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) = (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
  have h1 : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hj.le
  have h2 : n.choose (j + 1) * (j + 1).factorial * (n - (j + 1)).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have hsub : (n - j).factorial = (n - j) * (n - (j + 1)).factorial := by
    have hne : n - j ≠ 0 := by omega
    have hpred : n - j - 1 = n - (j + 1) := by omega
    rw [← hpred]
    exact (Nat.mul_factorial_pred hne).symm
  have hnat : n.choose j * (n - j) * (j.factorial * (n - (j + 1)).factorial) =
      n.choose (j + 1) * (j + 1) * (j.factorial * (n - (j + 1)).factorial) := by
    calc
      n.choose j * (n - j) * (j.factorial * (n - (j + 1)).factorial)
        = n.choose j * j.factorial * ((n - j) * (n - (j + 1)).factorial) := by ring
      _ = n.factorial := by rw [← hsub, h1]
      _ = n.choose (j + 1) * (j + 1).factorial * (n - (j + 1)).factorial := h2.symm
      _ = n.choose (j + 1) * (j + 1) * (j.factorial * (n - (j + 1)).factorial) := by
        rw [Nat.factorial_succ]; ring
  have hfac_pos : 0 < j.factorial * (n - (j + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact_mod_cast Nat.eq_of_mul_eq_mul_right hfac_pos hnat

private lemma hasDerivAt_binomialTailPoly {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (u : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑ j ∈ Finset.Icc r n, (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j))
      ((1 / ProbabilityTheory.beta (r : ℝ) ((n - r + 1 : ℕ) : ℝ)) *
        u ^ (r - 1) * (1 - u) ^ (n - r)) u := by
  let A : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * (j : ℝ) * u ^ (j - 1) * (1 - u) ^ (n - j)
  let B : ℕ → ℝ := fun j ↦
    (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) * u ^ j * (1 - u) ^ (n - j - 1)
  have hterm : ∀ j ∈ Finset.Icc r n,
      HasDerivAt (fun y : ℝ ↦ (n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j)) (A j - B j) u := by
    intro j _
    have h1 : HasDerivAt (fun y : ℝ ↦ (n.choose j : ℝ) * y ^ j)
        ((n.choose j : ℝ) * ((j : ℝ) * u ^ (j - 1))) u :=
      (hasDerivAt_pow j u).const_mul (n.choose j : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (n - j))
        (((n - j : ℕ) : ℝ) * (1 - u) ^ (n - j - 1) * (-1)) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).fun_pow (n - j)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [A, B]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  have hB_eq : ∀ j : ℕ, B j = A (j + 1) := by
    intro j
    dsimp only [A, B]
    by_cases hj : j < n
    · have hexp1 : (j + 1) - 1 = j := Nat.succ_sub_one j
      have hexp2 : n - (j + 1) = n - j - 1 := by omega
      rw [hexp1, hexp2]
      have hc := choose_mul_sub_eq_choose_succ_mul hj
      calc
        (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) * u ^ j * (1 - u) ^ (n - j - 1)
          = ((n.choose j : ℝ) * ((n - j : ℕ) : ℝ)) * (u ^ j * (1 - u) ^ (n - j - 1)) := by ring
        _ = ((n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (u ^ j * (1 - u) ^ (n - j - 1)) := by rw [hc]
        _ = (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) * u ^ j *
              (1 - u) ^ (n - j - 1) := by ring
    · have hn1 : n - j = 0 := by omega
      have hn2 : n.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hn1, hn2, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
  have htele : ∑ j ∈ Finset.Icc r n, (A j - B j) = A r := by
    simp_rw [hB_eq, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hshift : ∑ k ∈ Finset.range (n + 1 - r), (A (r + k) - A (r + (k + 1))) =
        A (r + 0) - A (r + (n + 1 - r)) :=
      Finset.sum_range_sub' (fun k ↦ A (r + k)) (n + 1 - r)
    have hidx : r + (n + 1 - r) = n + 1 := by omega
    rw [show (∑ k ∈ Finset.range (n + 1 - r), (A (r + k) - A (r + k + 1))) =
        ∑ k ∈ Finset.range (n + 1 - r), (A (r + k) - A (r + (k + 1))) by
      refine Finset.sum_congr rfl fun k _ ↦ by rw [add_assoc]]
    rw [hshift, add_zero, hidx]
    have hAn : A (n + 1) = 0 := by
      dsimp only [A]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, zero_mul,
        zero_mul]
    rw [hAn, sub_zero]
  refine hsum.congr_deriv ?_
  rw [htele, inv_beta_nat_eq hr1 hrn]
  dsimp only [A]
  have hchoose : n.choose r * r.factorial * (n - r).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hrn
  have hrfac : r * (r - 1).factorial = r.factorial := Nat.mul_factorial_pred (by omega)
  have hnat : n.choose r * r * ((r - 1).factorial * (n - r).factorial) = n.factorial := by
    calc
      n.choose r * r * ((r - 1).factorial * (n - r).factorial)
        = n.choose r * (r * (r - 1).factorial) * (n - r).factorial := by ring
      _ = n.factorial := by rw [hrfac, hchoose]
  have hreal : (n.choose r : ℝ) * (r : ℝ) *
      ((Nat.factorial (r - 1) : ℝ) * (Nat.factorial (n - r) : ℝ)) = (Nat.factorial n : ℝ) := by
    exact_mod_cast hnat
  have hr_ne : (Nat.factorial (r - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - 1))
  have hnr_ne : (Nat.factorial (n - r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
  rw [← hreal]
  field_simp [hr_ne, hnr_ne]

/-- On `(0, ∞)`, the cumulative distribution function of the `k`-th order statistic of `n`
independent $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ variates has derivative
`ogeGOrderStatMixturePDF α lam c β n (k.1 + 1) t`. -/
theorem hasDerivAt_cdf_orderStatistic_ogeGMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {n : ℕ} (k : Fin n) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (ProbabilityTheory.cdf
        ((Measure.pi fun _ : Fin n ↦ ogeGMeasure α lam c β).map (TauCeti.orderStatistic k)))
      (ogeGOrderStatMixturePDF α lam c β n (k.1 + 1) t) t := by
  have hr1 : 1 ≤ k.1 + 1 := Nat.succ_pos _
  have hrn : k.1 + 1 ≤ n := k.isLt
  have hpoly := hasDerivAt_binomialTailPoly hr1 hrn (ogeGCDF α lam c β t)
  have hcomp := hpoly.comp t (hasDerivAt_ogeGCDF hα hlam hc hβ ht)
  have hcongr : (fun y : ℝ ↦ ∑ j ∈ Finset.Icc (k.1 + 1) n,
      (n.choose j : ℝ) * (ogeGCDF α lam c β y) ^ j * (1 - ogeGCDF α lam c β y) ^ (n - j)) =ᶠ[𝓝 t]
      ProbabilityTheory.cdf
        ((Measure.pi fun _ : Fin n ↦ ogeGMeasure α lam c β).map (TauCeti.orderStatistic k)) :=
    Filter.Eventually.of_forall fun y ↦ (cdf_orderStatistic_ogeGMeasure hα hlam hc hβ k y).symm
  refine (hcomp.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [← ogeGOrderStatBetaPDF_eq_mixturePDF hα hlam hc hβ hr1 hrn t, ogeGOrderStatBetaPDF_def]

/-- The law of the `k`-th order statistic of `n` independent
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ variates is Lebesgue measure weighted by
`ENNReal.ofReal ∘ ogeGOrderStatMixturePDF α lam c β n (k.1 + 1)`. -/
theorem map_orderStatistic_ogeGMeasure (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c)
    (hβ : 0 < β) {n : ℕ} (k : Fin n) :
    (Measure.pi fun _ : Fin n ↦ ogeGMeasure α lam c β).map (TauCeti.orderStatistic k) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (ogeGOrderStatMixturePDF α lam c β n (k.1 + 1) x)) := by
  have hr1 : 1 ≤ k.1 + 1 := Nat.succ_pos _
  have hrn : k.1 + 1 ≤ n := k.isLt
  let _ := isProbabilityMeasure_ogeGMeasure hα hlam hc hβ
  set μ : Measure ℝ :=
    (Measure.pi fun _ : Fin n ↦ ogeGMeasure α lam c β).map (TauCeti.orderStatistic k)
  set ρ : ℝ → ℝ := ogeGOrderStatMixturePDF α lam c β n (k.1 + 1)
  set ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hρ_meas : Measurable ρ := measurable_ogeGOrderStatMixturePDF α lam c β n (k.1 + 1)
  have hρ_nn : ∀ x, 0 ≤ ρ x := ogeGOrderStatMixturePDF_nonneg hα hlam hc hβ hr1 hrn
  have hρ_int : Integrable ρ := integrable_ogeGOrderStatMixturePDF hα hlam hc hβ n hr1
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn),
      integral_ogeGOrderStatMixturePDF hα hlam hc hβ hr1 hrn, ENNReal.ofReal_one]
  refine Measure.eq_of_cdf μ ν ?_
  ext t
  have hcdf_nonpos :
      ∀ s : ℝ, s ≤ 0 → ProbabilityTheory.cdf μ s = 0 ∧ ProbabilityTheory.cdf ν s = 0 := by
    intro s hs
    refine ⟨?_, ?_⟩
    · rw [cdf_orderStatistic_ogeGMeasure hα hlam hc hβ k s]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 : j ≠ 0 := by
        have := (Finset.mem_Icc.mp hj).1
        omega
      rw [ogeGCDF_of_nonpos hs, zero_pow hj0, mul_zero, zero_mul]
    · rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic]
      have hzero : ∫⁻ x in Iic s, ENNReal.ofReal (ρ x) = 0 := by
        refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
        change ENNReal.ofReal (ogeGOrderStatMixturePDF α lam c β n (k.1 + 1) x) = 0
        rw [ogeGOrderStatMixturePDF_of_nonpos (hx.trans hs), ENNReal.ofReal_zero]
      rw [hzero, ENNReal.toReal_zero]
  rcases le_or_gt t 0 with ht | ht
  · exact (hcdf_nonpos t ht).1.trans (hcdf_nonpos t ht).2.symm
  · obtain ⟨hμ0, hν0⟩ := hcdf_nonpos 0 le_rfl
    have hν_int : ProbabilityTheory.cdf ν t = ∫ x in (0 : ℝ)..t, ρ x := by
      have hsub := TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
        (μ := ν) (f := ρ) rfl hρ_meas.aemeasurable (ae_of_all _ hρ_nn) 0 t
      linarith
    have hμ_cont : ContinuousOn (ProbabilityTheory.cdf μ) (Icc 0 t) := by
      have hcont : Continuous (ProbabilityTheory.cdf μ) := by
        have hfun : ⇑(ProbabilityTheory.cdf μ) = fun y : ℝ ↦ ∑ j ∈ Finset.Icc (k.1 + 1) n,
            (n.choose j : ℝ) * (ogeGCDF α lam c β y) ^ j *
              (1 - ogeGCDF α lam c β y) ^ (n - j) :=
          funext (cdf_orderStatistic_ogeGMeasure hα hlam hc hβ k)
        rw [hfun]
        have hcdf_cont : Continuous (ogeGCDF α lam c β) := continuous_ogeGCDF α lam c β
        fun_prop
      exact hcont.continuousOn
    have hμ_deriv : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt (ProbabilityTheory.cdf μ) (ρ x) x :=
      fun x hx ↦ hasDerivAt_cdf_orderStatistic_ogeGMeasure hα hlam hc hβ k hx.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hμ_cont hμ_deriv
      hρ_int.intervalIntegrable
    linarith

/-- For an i.i.d. sample of size `n` from $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$, the
`k`-th order statistic has law `volume.withDensity (ENNReal.ofReal ∘ ogeGOrderStatMixturePDF)`. -/
theorem hasLaw_orderStatistic_ogeG (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (ogeGMeasure α lam c β) P)
    (k : Fin n) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω))
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (ogeGOrderStatMixturePDF α lam c β n (k.1 + 1) x))) P := by
  rw [← map_orderStatistic_ogeGMeasure hα hlam hc hβ k]
  exact (hasLaw_map (TauCeti.measurable_orderStatistic k).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)

/-- The `k`-th order statistic of an i.i.d. $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$
sample admits a Lebesgue probability density function. -/
theorem hasPDF_orderStatistic_ogeG (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (ogeGMeasure α lam c β) P)
    (k : Fin n) :
    HasPDF (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_ogeGOrderStatMixturePDF α lam c β n (k.1 + 1)).ennreal_ofReal.aemeasurable
    (hasLaw_orderStatistic_ogeG hα hlam hc hβ hindep hlaw k)

/-- The Lebesgue probability density function of the `k`-th order statistic of an i.i.d.
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ sample equals
`ENNReal.ofReal ∘ ogeGOrderStatMixturePDF α lam c β n (k.1 + 1)` almost everywhere. -/
theorem pdf_orderStatistic_ogeG (hα : 0 < α) (hlam : 0 < lam) (hc : 0 < c) (hβ : 0 < β)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (ogeGMeasure α lam c β) P)
    (k : Fin n) :
    pdf (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (ogeGOrderStatMixturePDF α lam c β n (k.1 + 1) x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_ogeGOrderStatMixturePDF α lam c β n (k.1 + 1)).ennreal_ofReal.aemeasurable
    (hasLaw_orderStatistic_ogeG hα hlam hc hβ hindep hlaw k)

/-- For the sample maximum (`r = n`), the order-statistic mixture reduces to a single
$\mathrm{OGE\text{-}G}(\alpha, \lambda, c, n\beta)$ density. -/
theorem ogeGOrderStatMixturePDF_self (α lam c β : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ogeGOrderStatMixturePDF α lam c β n n x = ogeGPDFReal α lam c ((n : ℝ) * β) x := by
  rw [ogeGOrderStatMixturePDF_def, Nat.sub_self, zero_add, Finset.sum_range_one,
    ogeGOrderStatWeight_def, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, one_mul,
    Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, add_zero]
  have hn_eq : (Nat.factorial n : ℝ) = ((Nat.factorial (n - 1) : ℝ) * (n : ℝ)) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm.trans (mul_comm _ _)
  have hfac_ne : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hn_eq, div_self (mul_ne_zero hfac_ne hn_ne), one_mul]

end Papers.arxiv_1507_06400
