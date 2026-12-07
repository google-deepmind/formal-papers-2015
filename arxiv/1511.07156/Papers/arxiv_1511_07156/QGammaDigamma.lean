module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Mehrez, "Logarithmically completely
   monotontic functions related the $q-$gamma and the $q-$digamma functions with applications",
   arXiv:1511.07156, https://arxiv.org/abs/1511.07156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Papers.arxiv_1511_07156.CompletelyMonotoneLemmas

/-!
# Real $q$-Gamma and $q$-Digamma Functions and Their Unique Positive Zero

This module develops under standard Lean axioms the real $q$-gamma function $\Gamma_q(x)$ and
the real $q$-digamma function $\psi_q(x)$ for all positive parameters $q > 0$ and $x > 0$,
establishing their infinite-product, series, discrete-measure, functional, and regularity
identities together with the existence and uniqueness of the positive zero $x_0(q) \in (1, 2)$ of
$\psi_q$.

## Main declarations

* `Papers.arxiv_1511_07156.qGammaReal`: the real $q$-gamma function $\Gamma_q(x)$ defined across
  $0 < q < 1$, $q = 1$, and $q > 1$, with infinite-product formulas `qGammaReal_eq_tprod_lt_one`
  and `qGammaReal_eq_tprod_gt_one`, inversion identity `qGammaReal_eq_rpow_mul_inv`, classical
  limits `tendsto_qGammaReal_nhdsLT_one` and `tendsto_qGammaReal_nhdsGT_one`, positivity,
  functional equation `qGammaReal_add_one`, evaluations `qGammaReal_natCast_add_one_eq_prod`,
  log-series `log_qGammaReal_lt_one`, smoothness `contDiffOn_log_qGammaReal` and
  `contDiffOn_qGammaReal`, and strict log-convexity `strictConvexOn_log_qGammaReal`.
* `Papers.arxiv_1511_07156.qDigamma` and `Papers.arxiv_1511_07156.qDiscreteMeasure`: the real
  $q$-digamma function $\psi_q(x) = \Gamma_q'(x) / \Gamma_q(x)$ and discrete measure $\gamma_q$,
  with logarithmic derivative lemmas `hasDerivAt_log_qGammaReal`, `deriv_log_qGammaReal`, and
  `iteratedDeriv_succ_log_qGammaReal`, series and discrete-measure representations
  `qDigamma_eq_tsum_shift`, `qDigamma_eq_tsum_pow_mul`, `qDigamma_eq_integral_qDiscreteMeasure`,
  and `qDigamma_eq_tsum_gt_one`, inversion `qDigamma_eq_inv_add`, iterated derivative series
  `iteratedDeriv_qDigamma_lt_one`, complete monotonicity `isCompletelyMonotoneOnIoi_deriv_qDigamma`,
  strict monotonicity `strictMonoOn_qDigamma`, asymptotic limit `tendsto_qDigamma_atTop`, shift
  recurrences `qDigamma_add_one_sub` and `iteratedDeriv_qDigamma_add_one_sub`, and $q$-Legendre
  duplication `qDigamma_two_mul`.
* `Papers.arxiv_1511_07156.qDigammaZero`: the unique positive zero $x_0(q) \in (1, 2)$ of
  $\psi_q$ for $q > 0$, backed by `qDigamma_one_neg`, `qDigamma_two_pos`,
  `existsUnique_qDigamma_zero`, `qDigammaZero_mem_Ioo`, `qDigamma_neg_of_lt_qDigammaZero`, and
  `qDigamma_pos_of_qDigammaZero_lt`.

## Source correspondence

* `main.tex` (`arXiv:1511.07156v2`, Section 1, Eqs. (1)–(4)):
  `qGammaReal`, `qGammaReal_def`, `qGammaReal_one_left`, `qGammaReal_eq_tprod_lt_one`,
  `qGammaReal_eq_tprod_gt_one`, `qGammaReal_eq_rpow_mul_inv`,
  `tendsto_qGammaReal_nhdsLT_one`, `tendsto_qGammaReal_nhdsGT_one`, `qGammaReal_pos`,
  `qGammaReal_ne_zero`, `qGammaReal_one_right`, `qGammaReal_two_right`, `qGammaReal_add_one`,
  `qGammaReal_natCast_add_one_eq_prod`, `log_qGammaReal_lt_one`, `contDiffOn_log_qGammaReal`,
  `contDiffOn_qGammaReal`.
* `main.tex` (`arXiv:1511.07156v2`, Section 1, Eqs. (5)–(6), (8)–(9), and Section 3, Eq. (20)):
  `qDigamma`, `qDigamma_def`, `qDigamma_one_left`, `hasDerivAt_log_qGammaReal`,
  `deriv_log_qGammaReal`, `iteratedDeriv_succ_log_qGammaReal`, `contDiffOn_qDigamma`,
  `qDigamma_eq_tsum_shift`, `qDigamma_eq_tsum_pow_mul`, `qDiscreteMeasure`, `qDiscreteMeasure_def`,
  `integrableOn_exp_div_one_sub_exp_qDiscreteMeasure`, `qDigamma_eq_integral_qDiscreteMeasure`,
  `qDigamma_eq_inv_add`, `qDigamma_eq_tsum_gt_one`, `summable_pow_mul_rpow_div_one_sub_pow`,
  `hasSum_iteratedDeriv_qDigamma_lt_one`, `iteratedDeriv_qDigamma_lt_one`,
  `neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos`, `isCompletelyMonotoneOnIoi_deriv_qDigamma`,
  `deriv_qDigamma_pos`, `strictMonoOn_qDigamma`, `strictConvexOn_log_qGammaReal`,
  `tendsto_qDigamma_atTop`, `qDigamma_add_one_sub`, `iteratedDeriv_qDigamma_add_one_sub`,
  `qDigamma_two_mul`.
* `main.tex` (`arXiv:1511.07156v2`, Section 2, Lemma 3): `qDigamma_one_neg`,
  `qDigamma_two_pos`, `existsUnique_qDigamma_zero`, `qDigammaZero`, `qDigammaZero_def`,
  `qDigammaZero_pos`, `qDigamma_qDigammaZero`, `one_lt_qDigammaZero`, `qDigammaZero_lt_two`,
  `qDigammaZero_mem_Ioo`, `eq_qDigammaZero_of_qDigamma_eq_zero`,
  `qDigamma_neg_of_lt_qDigammaZero`, `qDigamma_pos_of_qDigammaZero_lt`.

## Formalization notes

None for Lemma 3. In the introductory display formulas of Section 1, the discrete measure
$\gamma_q$ carries point masses $-\ln q$ at $-k \ln q$ as stated in the surrounding text
(line 99), the second $q > 1$ display for $\psi_q$ (line 107) has $1 - q^{-k}$ in the denominator,
and the alternating derivative series in Eq. (8) (line 132) sums over $k \ge 1$ up to $\infty$
with prefactor $(-\ln q)^{n+2} = (-1)^n (\ln q)^{n+2}$.
-/

public section

namespace Papers.arxiv_1511_07156

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

/-! ### Section 1: The real $q$-gamma function $\Gamma_q(x)$ -/

section QGammaReal

/-- The real $q$-gamma function $\Gamma_q(x)$ for $q, x \in \mathbb{R}$, given by Jackson's
infinite product for $q < 1$, Euler's classical $\Gamma(x)$ at $q = 1$, and Askey's inverted-base
product for $q > 1$. -/
noncomputable def qGammaReal (q x : ℝ) : ℝ :=
  if q < 1 then
    (1 - q) ^ (1 - x) * ∏' j : ℕ, (1 - q ^ (j + 1)) / (1 - q ^ ((j : ℝ) + x))
  else if q = 1 then
    Real.Gamma x
  else
    (q - 1) ^ (1 - x) * q ^ (x * (x - 1) / 2) *
      ∏' j : ℕ, (1 - q ^ (-((j : ℝ) + 1))) / (1 - q ^ (-((j : ℝ) + x)))

/-- Unconditional piecewise unfolding of `qGammaReal`. -/
theorem qGammaReal_def (q x : ℝ) :
    qGammaReal q x =
      if q < 1 then
        (1 - q) ^ (1 - x) * ∏' j : ℕ, (1 - q ^ (j + 1)) / (1 - q ^ ((j : ℝ) + x))
      else if q = 1 then
        Real.Gamma x
      else
        (q - 1) ^ (1 - x) * q ^ (x * (x - 1) / 2) *
          ∏' j : ℕ, (1 - q ^ (-((j : ℝ) + 1))) / (1 - q ^ (-((j : ℝ) + x))) := by
  rw [qGammaReal]

@[simp, grind =]
theorem qGammaReal_one_left (x : ℝ) : qGammaReal 1 x = Real.Gamma x := by
  simp [qGammaReal_def]

/-- Infinite-product representation $\Gamma_q(x) = (1 - q)^{1 - x} \prod_{j=0}^\infty
\frac{1 - q^{j+1}}{1 - q^{j+x}}$ for $0 < q < 1$ and $x > 0$. -/
theorem qGammaReal_eq_tprod_lt_one {q x : ℝ} (_hq0 : 0 < q) (hq1 : q < 1) (_hx : 0 < x) :
    qGammaReal q x =
      (1 - q) ^ (1 - x) * ∏' j : ℕ, (1 - q ^ (j + 1)) / (1 - q ^ ((j : ℝ) + x)) := by
  rw [qGammaReal_def]; split_ifs; rfl

/-- Infinite-product representation $\Gamma_q(x) = (q - 1)^{1 - x} q^{x(x - 1)/2}
\prod_{j=0}^\infty \frac{1 - q^{-(j+1)}}{1 - q^{-(j+x)}}$ for $q > 1$ and $x > 0$. -/
theorem qGammaReal_eq_tprod_gt_one {q x : ℝ} (hq : 1 < q) (_hx : 0 < x) :
    qGammaReal q x =
      (q - 1) ^ (1 - x) * q ^ (x * (x - 1) / 2) *
        ∏' j : ℕ, (1 - q ^ (-((j : ℝ) + 1))) / (1 - q ^ (-((j : ℝ) + x))) := by
  rw [qGammaReal_def]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

private lemma summable_log_one_sub_mul_pow {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) : Summable fun j : ℕ ↦ Real.log (1 - a * q ^ j) := by
  refine ((summable_geometric_of_lt_one hq0 hq1).mul_left (a / (1 - a))).of_norm_bounded fun j ↦ ?_
  have hu_nn : 0 ≤ a * q ^ j := mul_nonneg ha0 (pow_nonneg hq0 j)
  have hu_le : a * q ^ j ≤ a := mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1.le)
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have h1u_pos : 0 < 1 - a * q ^ j := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos h1u_pos.le (by linarith)), ← Real.log_inv]
  calc
    Real.log (1 - a * q ^ j)⁻¹ ≤ (1 - a * q ^ j)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    _ = (a * q ^ j) / (1 - a * q ^ j) := by field_simp [h1u_pos.ne']; ring
    _ ≤ (a * q ^ j) / (1 - a) := div_le_div_of_nonneg_left hu_nn h1a_pos (by linarith)
    _ = (a / (1 - a)) * q ^ j := by ring

private lemma rpow_natCast_add_eq {q : ℝ} (hq0 : 0 < q) (x : ℝ) (j : ℕ) :
    q ^ ((j : ℝ) + x) = q ^ x * q ^ j := by
  rw [Real.rpow_add hq0, Real.rpow_natCast, mul_comm]

private lemma summable_log_qGamma_term {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Summable fun j : ℕ ↦ Real.log (1 - q ^ (j + 1)) - Real.log (1 - q ^ ((j : ℝ) + x)) := by
  have hs1 : Summable fun j : ℕ ↦ Real.log (1 - q ^ (j + 1)) :=
    (summable_log_one_sub_mul_pow hq0.le hq1 hq0.le hq1).congr fun j ↦ by rw [pow_succ']
  have hs2 : Summable fun j : ℕ ↦ Real.log (1 - q ^ ((j : ℝ) + x)) :=
    (summable_log_one_sub_mul_pow (Real.rpow_pos_of_pos hq0 x).le
      (Real.rpow_lt_one hq0.le hq1 hx) hq0.le hq1).congr fun j ↦ by rw [rpow_natCast_add_eq hq0]
  exact hs1.sub hs2

private lemma hasProd_qGammaReal_factor {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    HasProd (fun j : ℕ ↦ (1 - q ^ (j + 1)) / (1 - q ^ ((j : ℝ) + x)))
      (Real.exp (∑' j : ℕ, (Real.log (1 - q ^ (j + 1)) - Real.log (1 - q ^ ((j : ℝ) + x))))) := by
  refine (summable_log_qGamma_term hq0 hq1 hx).hasSum.rexp.congr fun s ↦
    Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : 0 < 1 - q ^ (j + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))
  have h2 : 0 < 1 - q ^ ((j : ℝ) + x) :=
    sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  dsimp only [Function.comp_apply]
  rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]

private lemma qGammaReal_pos_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < qGammaReal q x := by
  rw [qGammaReal_def]; split_ifs
  rw [(hasProd_qGammaReal_factor hq0 hq1 hx).tprod_eq]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _) (Real.exp_pos _)

/-- Logarithmic series representation of $\Gamma_q(x)$ for $0 < q < 1$ and $x > 0$:
$\ln \Gamma_q(x) = (1 - x) \ln(1 - q) + \sum_{j=0}^\infty \big(\ln(1 - q^{j+1}) -
\ln(1 - q^{j+x})\big)$. -/
theorem log_qGammaReal_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Real.log (qGammaReal q x) =
      (1 - x) * Real.log (1 - q) +
        ∑' j : ℕ, (Real.log (1 - q ^ (j + 1)) - Real.log (1 - q ^ ((j : ℝ) + x))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [qGammaReal_def]; split_ifs
  rw [(hasProd_qGammaReal_factor hq0 hq1 hx).tprod_eq,
    Real.log_mul (Real.rpow_pos_of_pos h1q _).ne' (Real.exp_pos _).ne',
    Real.log_rpow h1q, Real.log_exp]

private lemma qGammaReal_gt_one_eq_rpow_mul_inv {q : ℝ} (hq : 1 < q) (x : ℝ) :
    qGammaReal q x = q ^ ((x - 1) * (x - 2) / 2) * qGammaReal (1 / q) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hinv_lt : 1 / q < 1 := div_lt_one hq0 |>.mpr hq
  have hlhs : qGammaReal q x =
      (q - 1) ^ (1 - x) * q ^ (x * (x - 1) / 2) *
        ∏' j : ℕ, (1 - q ^ (-((j : ℝ) + 1))) / (1 - q ^ (-((j : ℝ) + x))) := by
    rw [qGammaReal_def]; split_ifs with h1 h2 <;> [linarith; linarith; rfl]
  have hrhs : qGammaReal (1 / q) x =
      (1 - 1 / q) ^ (1 - x) *
        ∏' j : ℕ, (1 - (1 / q) ^ (j + 1)) / (1 - (1 / q) ^ ((j : ℝ) + x)) := by
    rw [qGammaReal_def]; split_ifs; rfl
  rw [hlhs, hrhs]
  have hprod :
      (∏' j : ℕ, (1 - q ^ (-((j : ℝ) + 1))) / (1 - q ^ (-((j : ℝ) + x)))) =
        ∏' j : ℕ, (1 - (1 / q) ^ (j + 1)) / (1 - (1 / q) ^ ((j : ℝ) + x)) :=
    tprod_congr fun j ↦ by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le, Nat.cast_add, Nat.cast_one,
        Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le]
  have hpow1 : (1 - 1 / q) ^ (1 - x) = (q - 1) ^ (1 - x) * q ^ (x - 1) := by
    rw [show 1 - 1 / q = (q - 1) * q⁻¹ by field_simp [hq0.ne'],
      Real.mul_rpow hq1_pos.le (inv_pos.mpr hq0).le, Real.inv_rpow hq0.le,
      ← Real.rpow_neg hq0.le, neg_sub]
  have hpow2 :
      q ^ ((x - 1) * (x - 2) / 2) * ((q - 1) ^ (1 - x) * q ^ (x - 1)) =
        (q - 1) ^ (1 - x) * q ^ (x * (x - 1) / 2) := by
    rw [mul_left_comm, ← Real.rpow_add hq0]; congr 2; ring
  rw [hprod, hpow1, ← mul_assoc, hpow2]

/-- Inversion identity $\Gamma_q(x) = q^{(x - 1)(x - 2) / 2} \Gamma_{1/q}(x)$ for all $q > 0$
and $x > 0$. -/
theorem qGammaReal_eq_rpow_mul_inv {q x : ℝ} (hq : 0 < q) (_hx : 0 < x) :
    qGammaReal q x = q ^ ((x - 1) * (x - 2) / 2) * qGammaReal (1 / q) x := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · have h := qGammaReal_gt_one_eq_rpow_mul_inv (one_lt_div hq |>.mpr hq_lt) x
    rw [one_div_one_div, show (1 / q) ^ ((x - 1) * (x - 2) / 2) =
      q ^ (-((x - 1) * (x - 2) / 2)) by
        rw [one_div, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]] at h
    calc
      qGammaReal q x = q ^ ((x - 1) * (x - 2) / 2) *
          (q ^ (-((x - 1) * (x - 2) / 2)) * qGammaReal q x) := by
          rw [← mul_assoc, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = q ^ ((x - 1) * (x - 2) / 2) * qGammaReal (1 / q) x := by rw [← h]
  · simp
  · exact qGammaReal_gt_one_eq_rpow_mul_inv hq_gt x

/-- Strict positivity $\Gamma_q(x) > 0$ for all $q > 0$ and $x > 0$. -/
theorem qGammaReal_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) : 0 < qGammaReal q x := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact qGammaReal_pos_lt_one hq hq_lt hx
  · rw [qGammaReal_one_left]; exact Real.Gamma_pos_of_pos hx
  · rw [qGammaReal_eq_rpow_mul_inv hq hx]
    exact mul_pos (Real.rpow_pos_of_pos hq _)
      (qGammaReal_pos_lt_one (one_div_pos.mpr hq) (div_lt_one hq |>.mpr hq_gt) hx)

/-- Nonvanishing $\Gamma_q(x) \ne 0$ for all $q > 0$ and $x > 0$. -/
theorem qGammaReal_ne_zero {q x : ℝ} (hq : 0 < q) (hx : 0 < x) : qGammaReal q x ≠ 0 :=
  (qGammaReal_pos hq hx).ne'

private lemma qGammaReal_one_right_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    qGammaReal q 1 = 1 := by
  rw [qGammaReal_def]; split_ifs
  have hterm : ∀ j : ℕ, (1 - q ^ (j + 1)) / (1 - q ^ ((j : ℝ) + 1)) = 1 := fun j ↦ by
    have hpos : 0 < 1 - q ^ (j + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))
    rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
      div_self hpos.ne']
  simp [hterm]

/-- Unit evaluation $\Gamma_q(1) = 1$ for all $q > 0$. -/
@[simp, grind =]
theorem qGammaReal_one_right {q : ℝ} (hq : 0 < q) : qGammaReal q 1 = 1 := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact qGammaReal_one_right_lt_one hq hq_lt
  · simp
  · rw [qGammaReal_eq_rpow_mul_inv hq zero_lt_one, sub_self, zero_mul, zero_div, Real.rpow_zero,
      one_mul]
    exact qGammaReal_one_right_lt_one (one_div_pos.mpr hq) (div_lt_one hq |>.mpr hq_gt)

private lemma qGammaReal_add_one_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qGammaReal q (x + 1) = ((1 - q ^ x) / (1 - q)) * qGammaReal q x := by
  have hx1 : 0 < x + 1 := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1qx : 0 < 1 - q ^ x := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)
  have hfac : 0 < (1 - q ^ x) / (1 - q) := div_pos h1qx h1q
  refine Real.log_injOn_pos (qGammaReal_pos_lt_one hq0 hq1 hx1)
    (mul_pos hfac (qGammaReal_pos_lt_one hq0 hq1 hx)) ?_
  rw [Real.log_mul hfac.ne' (qGammaReal_pos_lt_one hq0 hq1 hx).ne', Real.log_div h1qx.ne' h1q.ne',
    log_qGammaReal_lt_one hq0 hq1 hx1, log_qGammaReal_lt_one hq0 hq1 hx]
  have hs1 : Summable fun j : ℕ ↦ Real.log (1 - q ^ (j + 1)) :=
    (summable_log_one_sub_mul_pow hq0.le hq1 hq0.le hq1).congr fun j ↦ by rw [pow_succ']
  have hsx : Summable fun j : ℕ ↦ Real.log (1 - q ^ ((j : ℝ) + x)) :=
    (summable_log_one_sub_mul_pow (Real.rpow_pos_of_pos hq0 x).le
      (Real.rpow_lt_one hq0.le hq1 hx) hq0.le hq1).congr fun j ↦ by rw [rpow_natCast_add_eq hq0]
  have hsx1 : Summable fun j : ℕ ↦ Real.log (1 - q ^ ((j : ℝ) + (x + 1))) :=
    (summable_log_one_sub_mul_pow (Real.rpow_pos_of_pos hq0 (x + 1)).le
      (Real.rpow_lt_one hq0.le hq1 hx1) hq0.le hq1).congr fun j ↦ by rw [rpow_natCast_add_eq hq0]
  rw [hs1.tsum_sub hsx1, hs1.tsum_sub hsx]
  have hshift := hsx.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_add] at hshift
  rw [show (∑' j : ℕ, Real.log (1 - q ^ (((j + 1 : ℕ) : ℝ) + x))) =
    ∑' j : ℕ, Real.log (1 - q ^ ((j : ℝ) + (x + 1))) from
    tsum_congr fun j ↦ by congr 3; push_cast; ring] at hshift
  linarith

/-- Functional equation $\Gamma_q(x + 1) = \frac{1 - q^x}{1 - q} \Gamma_q(x)$ for $q > 0$,
$q \ne 1$, and $x > 0$. -/
theorem qGammaReal_add_one {q x : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hx : 0 < x) :
    qGammaReal q (x + 1) = ((1 - q ^ x) / (1 - q)) * qGammaReal q x := by
  rcases lt_or_gt_of_ne hq1 with hq_lt | hq_gt
  · exact qGammaReal_add_one_lt_one hq hq_lt hx
  · have hlt_eq := qGammaReal_add_one_lt_one (one_div_pos.mpr hq) (div_lt_one hq |>.mpr hq_gt) hx
    have hrat : (1 - (1 / q) ^ x) / (1 - 1 / q) = ((1 - q ^ x) / (1 - q)) * q ^ (1 - x) := by
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      rw [one_div, Real.inv_rpow hq.le, Real.rpow_sub hq, Real.rpow_one]
      field_simp [hq.ne', h1q, (Real.rpow_pos_of_pos hq x).ne']; ring
    have hexp : q ^ ((x + 1 - 1) * (x + 1 - 2) / 2) * q ^ (1 - x) =
        q ^ ((x - 1) * (x - 2) / 2) := by
      rw [← Real.rpow_add hq]; congr 1; ring
    rw [qGammaReal_eq_rpow_mul_inv hq (by linarith : 0 < x + 1), hlt_eq, hrat,
      qGammaReal_eq_rpow_mul_inv hq hx]
    calc
      q ^ ((x + 1 - 1) * (x + 1 - 2) / 2) *
          ((1 - q ^ x) / (1 - q) * q ^ (1 - x) * qGammaReal (1 / q) x)
        = ((1 - q ^ x) / (1 - q)) *
            ((q ^ ((x + 1 - 1) * (x + 1 - 2) / 2) * q ^ (1 - x)) * qGammaReal (1 / q) x) := by ring
      _ = ((1 - q ^ x) / (1 - q)) * (q ^ ((x - 1) * (x - 2) / 2) * qGammaReal (1 / q) x) := by
            rw [hexp]

/-- Evaluation $\Gamma_q(2) = 1$ for all $q > 0$. -/
@[simp, grind =]
theorem qGammaReal_two_right {q : ℝ} (hq : 0 < q) : qGammaReal q 2 = 1 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [show (2 : ℝ) = 1 + 1 by norm_num, qGammaReal_add_one hq hq1 zero_lt_one, Real.rpow_one,
      div_self (sub_ne_zero.mpr (Ne.symm hq1)), one_mul, qGammaReal_one_right hq]

/-- Finite-product evaluation $\Gamma_q(n + 1) = \prod_{k=0}^{n-1} \frac{1 - q^{k+1}}{1 - q}$ for
all $q > 0$ with $q \ne 1$ and $n \in \mathbb{N}$. -/
theorem qGammaReal_natCast_add_one_eq_prod {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    qGammaReal q (n + 1 : ℕ) = ∏ k ∈ Finset.range n, (1 - q ^ (k + 1)) / (1 - q) := by
  induction n with
  | zero => simp [qGammaReal_one_right hq]
  | succ n ih =>
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    rw [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      qGammaReal_add_one hq hq1 hpos, ih, Finset.prod_range_succ, Real.rpow_natCast, mul_comm]

end QGammaReal

/-! ### Section 2: The real $q$-digamma function $\psi_q(x)$, series, and smoothness -/

section QDigamma

/-- The real $q$-digamma function $\psi_q(x) = \Gamma_q'(x) / \Gamma_q(x)$. -/
noncomputable def qDigamma (q x : ℝ) : ℝ :=
  deriv (qGammaReal q) x / qGammaReal q x

/-- Definitional quotient formula for `qDigamma`. -/
theorem qDigamma_def (q x : ℝ) : qDigamma q x = deriv (qGammaReal q) x / qGammaReal q x := by
  rw [qDigamma]

/-- At $q = 1$, `qDigamma 1` coincides with the classical digamma function `Real.digamma`. -/
@[simp, grind =]
theorem qDigamma_one_left (x : ℝ) : qDigamma 1 x = Real.digamma x := by
  rw [qDigamma_def, funext qGammaReal_one_left, Real.digamma_def, logDeriv_apply]

private lemma summable_rpow_div_one_sub_rpow {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Summable fun k : ℕ ↦ q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x)) := by
  have h1qx_pos : 0 < 1 - q ^ x := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hx)
  refine ((summable_geometric_of_lt_one hq0.le hq1).mul_left
    (q ^ x / (1 - q ^ x))).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · exact div_nonneg (Real.rpow_nonneg hq0.le _)
      (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))).le
  · rw [rpow_natCast_add_eq hq0]
    have hqx_nn : 0 ≤ q ^ x := (Real.rpow_pos_of_pos hq0 x).le
    have hden_le : 1 - q ^ x ≤ 1 - q ^ x * q ^ k := by
      linarith [mul_le_of_le_one_right hqx_nn (pow_le_one₀ hq0.le hq1.le (n := k))]
    calc
      (q ^ x * q ^ k) / (1 - q ^ x * q ^ k)
        ≤ (q ^ x * q ^ k) / (1 - q ^ x) :=
          div_le_div_of_nonneg_left (mul_nonneg hqx_nn (pow_nonneg hq0.le k)) h1qx_pos hden_le
      _ = (q ^ x / (1 - q ^ x)) * q ^ k := by ring

private lemma hasDerivAt_log_qGammaReal_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (qGammaReal q t))
      (-Real.log (1 - q) +
        Real.log q * ∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))) x := by
  let δ : ℝ := x / 2
  have hδ : 0 < δ := half_pos hx
  have h1qδ_pos : 0 < 1 - q ^ δ := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hδ)
  let g : ℕ → ℝ → ℝ := fun k y ↦ Real.log (1 - q ^ (k + 1)) - Real.log (1 - q ^ ((k : ℝ) + y))
  let g' : ℕ → ℝ → ℝ := fun k y ↦ Real.log q * (q ^ ((k : ℝ) + y) / (1 - q ^ ((k : ℝ) + y)))
  let u : ℕ → ℝ := fun k ↦ (-Real.log q) * (q ^ δ / (1 - q ^ δ)) * q ^ k
  have hu : Summable u := (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ, HasDerivAt (g k) (g' k y) y := fun k y hy ↦ by
    have hy_pos : 0 < y := hδ.trans hy
    have hky_pos : 0 < (k : ℝ) + y := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1qky_pos : 0 < 1 - q ^ ((k : ℝ) + y) := sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hky_pos)
    have hrpow : HasDerivAt (fun t : ℝ ↦ q ^ ((k : ℝ) + t))
        (Real.log q * q ^ ((k : ℝ) + y)) y := by
      have h1 := ((hasDerivAt_id' y).const_add (k : ℝ)).const_rpow hq0
      simpa using h1
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 - q ^ ((k : ℝ) + t)))
        (-(Real.log q * q ^ ((k : ℝ) + y)) / (1 - q ^ ((k : ℝ) + y))) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub hrpow).log h1qky_pos.ne').congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp; ring)
    exact ((hasDerivAt_const y (Real.log (1 - q ^ (k + 1)))).sub hlog).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [g']; ring)
  have hg_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ, ‖g' k y‖ ≤ u k := fun k y hy ↦ by
    have hy_pos : 0 < y := hδ.trans hy
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    have hky_ge : (k : ℝ) + δ ≤ (k : ℝ) + y := by linarith [Set.mem_Ioi.mp hy]
    have hrpow_le : q ^ ((k : ℝ) + y) ≤ q ^ ((k : ℝ) + δ) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hky_ge
    have hrpow_δ : q ^ ((k : ℝ) + δ) = q ^ δ * q ^ k := rpow_natCast_add_eq hq0 δ k
    have hqk_le : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hden_pos : 0 < 1 - q ^ ((k : ℝ) + y) :=
      sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hden_ge : 1 - q ^ δ ≤ 1 - q ^ ((k : ℝ) + y) := by
      have : q ^ δ * q ^ k ≤ q ^ δ := mul_le_of_le_one_right (Real.rpow_pos_of_pos hq0 δ).le hqk_le
      linarith
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg hlogq_neg,
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg hq0.le _) hden_pos.le)]
    calc
      -Real.log q * (q ^ ((k : ℝ) + y) / (1 - q ^ ((k : ℝ) + y)))
        ≤ -Real.log q * ((q ^ δ * q ^ k) / (1 - q ^ δ)) := by
          gcongr <;> linarith
      _ = (-Real.log q) * (q ^ δ / (1 - q ^ δ)) * q ^ k := by ring
  have hx_mem : x ∈ Set.Ioi δ := Set.mem_Ioi.mpr (half_lt_self hx)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi δ).isPreconnected
    hg_deriv hg_bound hx_mem (summable_log_qGamma_term hq0 hq1 hx) hx_mem
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - q)) (-Real.log (1 - q)) x := by
    simpa using (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const (Real.log (1 - q)))
  have hsum : HasDerivAt
      (fun t : ℝ ↦ (1 - t) * Real.log (1 - q) + ∑' n : ℕ, g n t)
      (-Real.log (1 - q) +
        Real.log q * ∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))) x :=
    (hlin.add htsum).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by dsimp only [g']; rw [tsum_mul_left])
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  exact log_qGammaReal_lt_one hq0 hq1 ht

/-- First series representation of $\psi_q(x)$ for $0 < q < 1$ and $x > 0$:
$\psi_q(x) = -\ln(1 - q) + \ln q \sum_{k=0}^\infty \frac{q^{k + x}}{1 - q^{k + x}}$. -/
theorem qDigamma_eq_tsum_shift {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qDigamma q x =
      -Real.log (1 - q) +
        Real.log q * ∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x)) := by
  set S := -Real.log (1 - q) +
    Real.log q * ∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))
  have hlog := hasDerivAt_log_qGammaReal_series hq0 hq1 hx
  have hexp : HasDerivAt (qGammaReal q) (qGammaReal q x * S) x := by
    have h := hlog.exp
    rw [Real.exp_log (qGammaReal_pos hq0 hx)] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact (Real.exp_log (qGammaReal_pos hq0 ht)).symm
  rw [qDigamma_def, hexp.deriv, mul_div_cancel_left₀ S (qGammaReal_ne_zero hq0 hx)]

/-- Summability of $\sum_{k=0}^\infty \frac{(k + 1)^m q^{(k + 1) x}}{1 - q^{k + 1}}$ for
$0 < q < 1$, $m \in \mathbb{N}$, and $x > 0$. -/
theorem summable_pow_mul_rpow_div_one_sub_pow {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    (hx : 0 < x) :
    Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ m * q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1)) := by
  let r : ℝ := q ^ x
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 x
  have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 hx
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hbase : Summable fun n : ℕ ↦ (n : ℝ) ^ m * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
  have hshift : Summable fun k : ℕ ↦ (1 - q)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ m * r ^ (k + 1)) :=
    (hbase.comp_injective (add_left_injective 1)).mul_left (1 - q)⁻¹
  refine hshift.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · have hden : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
    positivity
  · have hpow_eq : q ^ (((k + 1 : ℕ) : ℝ) * x) = r ^ (k + 1) := by
      dsimp only [r]; rw [mul_comm, Real.rpow_mul hq0.le, Real.rpow_natCast]
    have hden_ge : 1 - q ≤ 1 - q ^ (k + 1) := by
      have : q ^ (k + 1) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_succ k.zero_le)
      linarith [pow_one q]
    rw [hpow_eq]
    calc
      ((k + 1 : ℕ) : ℝ) ^ m * r ^ (k + 1) / (1 - q ^ (k + 1))
        ≤ ((k + 1 : ℕ) : ℝ) ^ m * r ^ (k + 1) / (1 - q) :=
          div_le_div_of_nonneg_left (by positivity) h1q_pos hden_ge
      _ = (1 - q)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ m * r ^ (k + 1)) := by ring

private lemma summable_rpow_mul_div_one_sub_pow {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) :
    Summable fun k : ℕ ↦ q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1)) :=
  (summable_pow_mul_rpow_div_one_sub_pow hq0 hq1 0 hx).congr fun k ↦ by rw [pow_zero, one_mul]

/-- Second series representation of $\psi_q(x)$ for $0 < q < 1$ and $x > 0$:
$\psi_q(x) = -\ln(1 - q) + \ln q \sum_{k=1}^\infty \frac{q^{k x}}{1 - q^k}$. -/
theorem qDigamma_eq_tsum_pow_mul {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qDigamma q x =
      -Real.log (1 - q) +
        Real.log q * ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1)) := by
  rw [qDigamma_eq_tsum_shift hq0 hq1 hx]; congr 2
  let G : ℕ → ℕ → ℝ := fun k m ↦ q ^ (((m + 1 : ℕ) : ℝ) * ((k : ℝ) + x))
  have hG_nn : ∀ k m, 0 ≤ G k m := fun _ _ ↦ Real.rpow_nonneg hq0.le _
  have hrow : ∀ k : ℕ, HasSum (fun m : ℕ ↦ G k m)
      (q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))) := fun k ↦ by
    let rk := q ^ ((k : ℝ) + x)
    have hg := (hasSum_geometric_of_lt_one (Real.rpow_pos_of_pos hq0 ((k : ℝ) + x)).le
      (Real.rpow_lt_one hq0.le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))).mul_left rk
    rw [← div_eq_mul_inv] at hg
    exact hg.congr_fun fun m ↦ by
      dsimp only [G, rk]
      rw [← pow_succ', ← Real.rpow_natCast rk (m + 1), ← Real.rpow_mul hq0.le, mul_comm]
  have hcol : ∀ m : ℕ, HasSum (fun k : ℕ ↦ G k m)
      (q ^ (((m + 1 : ℕ) : ℝ) * x) / (1 - q ^ (m + 1))) := fun m ↦ by
    have hg := (hasSum_geometric_of_lt_one (pow_pos hq0 (m + 1)).le
      (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))).mul_left (q ^ (((m + 1 : ℕ) : ℝ) * x))
    rw [← div_eq_mul_inv] at hg
    exact hg.congr_fun fun k ↦ by
      dsimp only [G]
      rw [mul_add, Real.rpow_add hq0, ← pow_mul, ← Real.rpow_natCast q ((m + 1) * k),
        Nat.cast_mul, mul_comm]
  have hrow_nn : ∀ k : ℕ, 0 ≤ q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x)) := fun k ↦
    div_nonneg (Real.rpow_nonneg hq0.le _)
      (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))).le
  have hcol_nn : ∀ m : ℕ, 0 ≤ q ^ (((m + 1 : ℕ) : ℝ) * x) / (1 - q ^ (m + 1)) := fun m ↦
    div_nonneg (Real.rpow_nonneg hq0.le _)
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))).le
  have henn :
      ENNReal.ofReal (∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))) =
        ENNReal.ofReal (∑' m : ℕ, q ^ (((m + 1 : ℕ) : ℝ) * x) / (1 - q ^ (m + 1))) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hrow_nn (summable_rpow_div_one_sub_rpow hq0 hq1 hx),
      ENNReal.ofReal_tsum_of_nonneg hcol_nn (summable_rpow_mul_div_one_sub_pow hq0 hq1 hx)]
    have h1 : ∀ k : ℕ, ENNReal.ofReal (q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))) =
        ∑' m : ℕ, ENNReal.ofReal (G k m) := fun k ↦ by
      rw [← (hrow k).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (hG_nn k) (hrow k).summable]
    have h2 : ∀ m : ℕ, ENNReal.ofReal (q ^ (((m + 1 : ℕ) : ℝ) * x) / (1 - q ^ (m + 1))) =
        ∑' k : ℕ, ENNReal.ofReal (G k m) := fun m ↦ by
      rw [← (hcol m).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hG_nn k m) (hcol m).summable]
    simp_rw [h1, h2]
    exact tsum_comm
  have h := congrArg ENNReal.toReal henn
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hrow_nn),
    ENNReal.toReal_ofReal (tsum_nonneg hcol_nn)] at h

private noncomputable def qDigammaDerivSeries (q : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (Real.log q) ^ (m + 1) *
    ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1))

private lemma hasDerivAt_qDigammaDerivSeries {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    (hx : 0 < x) :
    HasDerivAt (qDigammaDerivSeries q m) (qDigammaDerivSeries q (m + 1) x) x := by
  let δ : ℝ := x / 2
  have hδ : 0 < δ := half_pos hx
  let g : ℕ → ℝ → ℝ := fun k y ↦
    ((k + 1 : ℕ) : ℝ) ^ m * q ^ (((k + 1 : ℕ) : ℝ) * y) / (1 - q ^ (k + 1))
  let g' : ℕ → ℝ → ℝ := fun k y ↦
    Real.log q * (((k + 1 : ℕ) : ℝ) ^ (m + 1) * q ^ (((k + 1 : ℕ) : ℝ) * y) / (1 - q ^ (k + 1)))
  let u : ℕ → ℝ := fun k ↦
    (-Real.log q) *
      (((k + 1 : ℕ) : ℝ) ^ (m + 1) * q ^ (((k + 1 : ℕ) : ℝ) * δ) / (1 - q ^ (k + 1)))
  have hu : Summable u :=
    (summable_pow_mul_rpow_div_one_sub_pow hq0 hq1 (m + 1) hδ).mul_left (-Real.log q)
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ, HasDerivAt (g k) (g' k y) y := fun k y _ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t) ((k + 1 : ℕ) : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul ((k + 1 : ℕ) : ℝ)
    have hrpow := hlin.const_rpow hq0
    have hmul := (hrpow.const_mul (((k + 1 : ℕ) : ℝ) ^ m)).div_const (1 - q ^ (k + 1))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [g']
    rw [pow_succ (((k + 1 : ℕ) : ℝ)) m]
    ring
  have hg_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioi δ, ‖g' k y‖ ≤ u k := fun k y hy ↦ by
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
    have hden_pos : 0 < 1 - q ^ (k + 1) :=
      sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
    have hexp_ge : ((k + 1 : ℕ) : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * y :=
      mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp hy).le (by positivity)
    have hrpow_le : q ^ (((k + 1 : ℕ) : ℝ) * y) ≤ q ^ (((k + 1 : ℕ) : ℝ) * δ) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp_ge
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg hlogq_neg, abs_of_nonneg (by positivity)]
    gcongr; linarith
  have hx_mem : x ∈ Set.Ioi δ := Set.mem_Ioi.mpr (half_lt_self hx)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi δ).isPreconnected
    hg_deriv hg_bound hx_mem (summable_pow_mul_rpow_div_one_sub_pow hq0 hq1 m hx) hx_mem
  exact (htsum.const_mul ((Real.log q) ^ (m + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by dsimp only [g', qDigammaDerivSeries]; rw [tsum_mul_left, ← mul_assoc, ← pow_succ])

private lemma iteratedDeriv_qDigamma_lt_one_and_hasDerivAt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ m : ℕ,
      (∀ x > 0, HasDerivAt (iteratedDeriv m (qDigamma q)) (qDigammaDerivSeries q (m + 1) x) x) ∧
      (∀ x > 0, 1 ≤ m → iteratedDeriv m (qDigamma q) x = qDigammaDerivSeries q m x) := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun x hx ↦ ?_, fun _ _ hm ↦ absurd hm (by omega)⟩
    rw [iteratedDeriv_zero]
    have hs := (hasDerivAt_const x (-Real.log (1 - q))).add
      (hasDerivAt_qDigammaDerivSeries hq0 hq1 0 hx)
    rw [zero_add] at hs
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simpa [qDigammaDerivSeries] using qDigamma_eq_tsum_pow_mul hq0 hq1 hy
  | succ m ih =>
    have heq : ∀ x > 0, iteratedDeriv (m + 1) (qDigamma q) x = qDigammaDerivSeries q (m + 1) x := by
      intro x hx
      rw [iteratedDeriv_succ, (ih.1 x hx).deriv]
    refine ⟨fun x hx ↦ ?_, fun x hx _ ↦ heq x hx⟩
    refine (hasDerivAt_qDigammaDerivSeries hq0 hq1 (m + 1) hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact heq y hy

/-- Series representation of the $m$-th derivative of $\psi_q$ ($m \ge 1$) for $0 < q < 1$ and
$x > 0$:
$\psi_q^{(m)}(x) = (\ln q)^{m+1} \sum_{k=1}^\infty \frac{k^m q^{k x}}{1 - q^k}$. -/
theorem iteratedDeriv_qDigamma_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ}
    (hm : 1 ≤ m) (hx : 0 < x) :
    iteratedDeriv m (qDigamma q) x =
      (Real.log q) ^ (m + 1) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ m * q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1)) :=
  (iteratedDeriv_qDigamma_lt_one_and_hasDerivAt hq0 hq1 m).2 x hx hm

/-- `HasSum` series representation of the $m$-th derivative of $\psi_q$ ($m \ge 1$) for
$0 < q < 1$ and $x > 0$. -/
theorem hasSum_iteratedDeriv_qDigamma_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ}
    (hm : 1 ≤ m) (hx : 0 < x) :
    HasSum
      (fun k : ℕ ↦
        (Real.log q) ^ (m + 1) *
          (((k + 1 : ℕ) : ℝ) ^ m * q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1))))
      (iteratedDeriv m (qDigamma q) x) := by
  rw [iteratedDeriv_qDigamma_lt_one hq0 hq1 hm hx]
  exact (summable_pow_mul_rpow_div_one_sub_pow hq0 hq1 m hx).hasSum.mul_left
    ((Real.log q) ^ (m + 1))

private lemma contDiffOn_qDigamma_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContDiffOn ℝ ∞ (qDigamma q) (Set.Ioi 0) := by
  refine contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞)) fun m _ x hx ↦ ?_
  have hd : DifferentiableAt ℝ (iteratedDeriv m (qDigamma q)) x :=
    ((iteratedDeriv_qDigamma_lt_one_and_hasDerivAt hq0 hq1 m).1 x hx).differentiableAt
  refine hd.differentiableWithinAt.congr (fun y hy ↦ ?_) ?_
  · exact iteratedDerivWithin_of_isOpen isOpen_Ioi hy
  · exact iteratedDerivWithin_of_isOpen isOpen_Ioi hx

private lemma contDiffOn_Ioi_of_hasDerivAt {f g : ℝ → ℝ}
    (hderiv : ∀ x > 0, HasDerivAt f (g x) x) (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ f (Set.Ioi 0) := by
  have hiter : ∀ m : ℕ, ∀ x ∈ Set.Ioi (0 : ℝ), iteratedDeriv (m + 1) f x = iteratedDeriv m g x := by
    intro m x hx
    have hev : deriv f =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact (hderiv y hy).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m]
  refine contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞)) fun m _ x hx ↦ ?_
  rcases m with _ | m
  · refine (hderiv x hx).differentiableAt.differentiableWithinAt.congr (fun y hy ↦ ?_) ?_
    · exact iteratedDerivWithin_of_isOpen isOpen_Ioi hy
    · exact iteratedDerivWithin_of_isOpen isOpen_Ioi hx
  · have hlt : (m : WithTop ℕ∞) < (∞ : WithTop ℕ∞) := by exact_mod_cast ENat.natCast_lt_top m
    have hgm : DifferentiableWithinAt ℝ (iteratedDerivWithin m g (Set.Ioi 0)) (Set.Ioi 0) x :=
      (hg.differentiableOn_iteratedDerivWithin hlt (uniqueDiffOn_Ioi 0)) x hx
    refine hgm.congr (fun y hy ↦ ?_) ?_
    · rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hy,
        iteratedDerivWithin_of_isOpen isOpen_Ioi hy, hiter m y hy]
    · rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx,
        iteratedDerivWithin_of_isOpen isOpen_Ioi hx, hiter m x hx]

private lemma hasDerivAt_log_qGammaReal_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (qGammaReal q t)) (qDigamma q x) x := by
  rw [qDigamma_eq_tsum_shift hq0 hq1 hx]
  exact hasDerivAt_log_qGammaReal_series hq0 hq1 hx

private lemma log_qGammaReal_eq_add_inv {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    Real.log (qGammaReal q x) =
      ((x - 1) * (x - 2) / 2) * Real.log q + Real.log (qGammaReal (1 / q) x) := by
  rw [qGammaReal_eq_rpow_mul_inv hq hx,
    Real.log_mul (Real.rpow_pos_of_pos hq _).ne' (qGammaReal_ne_zero (one_div_pos.mpr hq) hx),
    Real.log_rpow hq]

/-- Smoothness ($C^\infty$) of $x \mapsto \ln \Gamma_q(x)$ on $(0, \infty)$ for all $q > 0$. -/
theorem contDiffOn_log_qGammaReal {q : ℝ} (hq : 0 < q) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.log (qGammaReal q x)) (Set.Ioi 0) := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact contDiffOn_Ioi_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_log_qGammaReal_lt_one hq hq_lt hx)
      (contDiffOn_qDigamma_lt_one hq hq_lt)
  · refine contDiffOn_Ioi_of_hasDerivAt (g := Real.digamma) (fun x hx ↦ ?_) ?_
    · have hpoles : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
      simpa [Function.comp_def] using Real.hasDerivAt_log_Gamma hpoles
    · exact contDiffOn_digamma_Ioi
  · have hinv0 : 0 < 1 / q := one_div_pos.mpr hq
    have hinv1 : 1 / q < 1 := div_lt_one hq |>.mpr hq_gt
    have hquad : ContDiffOn ℝ ∞ (fun x : ℝ ↦ ((x - 1) * (x - 2) / 2) * Real.log q) (Set.Ioi 0) :=
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ ↦ ((x - 1) * (x - 2) / 2) * Real.log q).contDiffOn
    have hinv_cd : ContDiffOn ℝ ∞ (fun x ↦ Real.log (qGammaReal (1 / q) x)) (Set.Ioi 0) :=
      contDiffOn_Ioi_of_hasDerivAt
        (fun x hx ↦ hasDerivAt_log_qGammaReal_lt_one hinv0 hinv1 hx)
        (contDiffOn_qDigamma_lt_one hinv0 hinv1)
    exact (hquad.add hinv_cd).congr fun x hx ↦ log_qGammaReal_eq_add_inv hq hx

/-- Smoothness ($C^\infty$) of $\Gamma_q$ on $(0, \infty)$ for all $q > 0$. -/
theorem contDiffOn_qGammaReal {q : ℝ} (hq : 0 < q) : ContDiffOn ℝ ∞ (qGammaReal q) (Set.Ioi 0) :=
  (Real.contDiff_exp.comp_contDiffOn (contDiffOn_log_qGammaReal hq)).congr fun _ hx ↦
    (Real.exp_log (qGammaReal_pos hq hx)).symm

/-- For all $q > 0$ and $x > 0$, $t \mapsto \ln \Gamma_q(t)$ has derivative $\psi_q(x)$ at $x$. -/
theorem hasDerivAt_log_qGammaReal {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (qGammaReal q t)) (qDigamma q x) x := by
  have hd : DifferentiableAt ℝ (qGammaReal q) x :=
    ((contDiffOn_qGammaReal hq).contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
  exact hd.hasDerivAt.log (qGammaReal_ne_zero hq hx)

/-- Logarithmic derivative identity $(\ln \Gamma_q)'(x) = \psi_q(x)$ for $q > 0$ and $x > 0$. -/
theorem deriv_log_qGammaReal {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    deriv (fun t ↦ Real.log (qGammaReal q t)) x = qDigamma q x :=
  (hasDerivAt_log_qGammaReal hq hx).deriv

/-- Higher logarithmic derivative identity $(\ln \Gamma_q)^{(n+1)}(x) = \psi_q^{(n)}(x)$ for
$q > 0$, $n \in \mathbb{N}$, and $x > 0$. -/
theorem iteratedDeriv_succ_log_qGammaReal {q : ℝ} (hq : 0 < q) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (n + 1) (fun t ↦ Real.log (qGammaReal q t)) x =
      iteratedDeriv n (qDigamma q) x := by
  have hev : deriv (fun t ↦ Real.log (qGammaReal q t)) =ᶠ[𝓝 x] qDigamma q := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_log_qGammaReal hq hy
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n]

/-- Smoothness ($C^\infty$) of $\psi_q$ on $(0, \infty)$ for all $q > 0$. -/
theorem contDiffOn_qDigamma {q : ℝ} (hq : 0 < q) : ContDiffOn ℝ ∞ (qDigamma q) (Set.Ioi 0) :=
  ((contDiffOn_log_qGammaReal hq).deriv_of_isOpen isOpen_Ioi (by simp)).congr fun _ hx ↦
    (deriv_log_qGammaReal hq hx).symm

/-- Inversion identity $\psi_q(x) = \psi_{1/q}(x) + \frac{2x - 3}{2} \ln q$ for all $q > 0$
and $x > 0$. -/
theorem qDigamma_eq_inv_add {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    qDigamma q x = qDigamma (1 / q) x + (2 * x - 3) / 2 * Real.log q := by
  have hquad : HasDerivAt (fun t : ℝ ↦ ((t - 1) * (t - 2) / 2) * Real.log q)
      ((2 * x - 3) / 2 * Real.log q) x :=
    ((((by simpa using (hasDerivAt_id x).sub_const (1 : ℝ) : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x)
      |>.mul (by simpa using (hasDerivAt_id x).sub_const (2 : ℝ) :
        HasDerivAt (fun t : ℝ ↦ t - 2) 1 x)).div_const
      2).mul_const (Real.log q)).congr_deriv (by ring)
  have hev : (fun t ↦ Real.log (qGammaReal q t)) =ᶠ[𝓝 x]
      fun t ↦ ((t - 1) * (t - 2) / 2) * Real.log q + Real.log (qGammaReal (1 / q) t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact log_qGammaReal_eq_add_inv hq ht
  linarith [(hquad.add (hasDerivAt_log_qGammaReal (one_div_pos.mpr hq) hx)).unique
    ((hasDerivAt_log_qGammaReal hq hx).congr_of_eventuallyEq hev.symm)]

/-- Series representation of $\psi_q(x)$ for $q > 1$ and $x > 0$:
$\psi_q(x) = -\ln(q - 1) + \ln q \left(x - \frac{1}{2} -
\sum_{k=0}^\infty \frac{q^{-(k+x)}}{1 - q^{-(k+x)}}\right)$. -/
theorem qDigamma_eq_tsum_gt_one {q x : ℝ} (hq : 1 < q) (hx : 0 < x) :
    qDigamma q x =
      -Real.log (q - 1) +
        Real.log q *
          (x - 1 / 2 - ∑' k : ℕ, q ^ (-((k : ℝ) + x)) / (1 - q ^ (-((k : ℝ) + x)))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog1 : Real.log (1 - 1 / q) = Real.log (q - 1) - Real.log q := by
    rw [show 1 - 1 / q = (q - 1) / q by field_simp [hq0.ne'],
      Real.log_div (sub_pos.mpr hq).ne' hq0.ne']
  have htsum : (∑' k : ℕ, (1 / q) ^ ((k : ℝ) + x) / (1 - (1 / q) ^ ((k : ℝ) + x))) =
      ∑' k : ℕ, q ^ (-((k : ℝ) + x)) / (1 - q ^ (-((k : ℝ) + x))) :=
    tsum_congr fun k ↦ by rw [one_div, Real.inv_rpow hq0.le, ← Real.rpow_neg hq0.le]
  rw [qDigamma_eq_inv_add hq0 hx,
    qDigamma_eq_tsum_shift (one_div_pos.mpr hq0) (div_lt_one hq0 |>.mpr hq) hx,
    hlog1, htsum, one_div, Real.log_inv]; ring

/-! ### Discrete measure representation of $\psi_q(x)$ -/

/-- The discrete measure $\gamma_q = \sum_{k=1}^\infty (-\ln q)\,\delta_{-k \ln q}$ on
$\mathbb{R}$ associated with the $q$-digamma function for $0 < q < 1$. -/
noncomputable def qDiscreteMeasure (q : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (-Real.log q) • Measure.dirac (-((k + 1 : ℕ) : ℝ) * Real.log q)

/-- Definitional unfolding of `qDiscreteMeasure`. -/
theorem qDiscreteMeasure_def (q : ℝ) :
    qDiscreteMeasure q =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (-Real.log q) • Measure.dirac (-((k + 1 : ℕ) : ℝ) * Real.log q) := by
  rw [qDiscreteMeasure]

private lemma exp_neg_mul_qSupport {q : ℝ} (hq0 : 0 < q) (x : ℝ) (k : ℕ) :
    Real.exp (-x * (-((k + 1 : ℕ) : ℝ) * Real.log q)) = q ^ (((k + 1 : ℕ) : ℝ) * x) := by
  rw [Real.rpow_def_of_pos hq0]; congr 1; ring

private lemma exp_neg_qSupport {q : ℝ} (hq0 : 0 < q) (k : ℕ) :
    Real.exp (-(-((k + 1 : ℕ) : ℝ) * Real.log q)) = q ^ (k + 1) := by
  rw [← Real.rpow_natCast q (k + 1), Real.rpow_def_of_pos hq0]; congr 1; ring

/-- For $0 < q < 1$, `qDiscreteMeasure q` is supported on $(0, \infty)$, so restricting it to
`Set.Ioi 0` leaves it unchanged. -/
theorem qDiscreteMeasure_restrict_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (qDiscreteMeasure q).restrict (Set.Ioi 0) = qDiscreteMeasure q := by
  classical
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  rw [qDiscreteMeasure_def, Measure.restrict_sum_of_countable]
  congr 1; ext k
  have htk : -((k + 1 : ℕ) : ℝ) * Real.log q ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  rw [Measure.restrict_smul, restrict_dirac' measurableSet_Ioi,
    ite_eq_left_iff.mpr fun h ↦ absurd htk h]

/-- Characterization of `IntegrableOn` on `(0, ∞)` with respect to `qDiscreteMeasure q` for
$0 < q < 1$. -/
theorem integrableOn_qDiscreteMeasure_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : ℝ → ℝ} :
    IntegrableOn f (Set.Ioi 0) (qDiscreteMeasure q) ↔
      Summable fun k : ℕ ↦ (-Real.log q) * |f (-((k + 1 : ℕ) : ℝ) * Real.log q)| := by
  have hlogq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  rw [IntegrableOn, qDiscreteMeasure_restrict_Ioi hq0 hq1, qDiscreteMeasure_def,
    integrable_sum_dirac_iff fun _ ↦ ENNReal.ofReal_ne_top]
  exact summable_congr fun _ ↦ by rw [ENNReal.toReal_ofReal hlogq_pos.le, Real.norm_eq_abs]

/-- Evaluation of any set integral over `(0, ∞)` against `qDiscreteMeasure q` ($0 < q < 1$) as a
series over the support points $- (k + 1) \ln q$. -/
theorem setIntegral_qDiscreteMeasure {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℝ → ℝ) :
    ∫ t in Set.Ioi 0, f t ∂(qDiscreteMeasure q) =
      ∑' k : ℕ, (-Real.log q) * f (-((k + 1 : ℕ) : ℝ) * Real.log q) := by
  have hlogq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  rw [qDiscreteMeasure_restrict_Ioi hq0 hq1, qDiscreteMeasure_def,
    integral_sum_dirac fun _ ↦ ENNReal.ofReal_ne_top]
  exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_ofReal hlogq_pos.le, smul_eq_mul]

/-- Integrability of $t \mapsto e^{-x t} / (1 - e^{-t})$ on $(0, \infty)$ with respect to
`qDiscreteMeasure q` for $0 < q < 1$ and $x > 0$. -/
theorem integrableOn_exp_div_one_sub_exp_qDiscreteMeasure {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-x * t) / (1 - Real.exp (-t))) (Set.Ioi 0)
      (qDiscreteMeasure q) := by
  rw [integrableOn_qDiscreteMeasure_iff hq0 hq1]
  refine ((summable_rpow_mul_div_one_sub_pow hq0 hq1 hx).mul_left (-Real.log q)).congr fun k ↦ ?_
  have hden : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
  rw [exp_neg_mul_qSupport hq0, exp_neg_qSupport hq0,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hq0.le _) hden.le)]

/-- Discrete-measure Laplace representation of $\psi_q(x)$ for $0 < q < 1$ and $x > 0$:
$\psi_q(x) = -\ln(1 - q) - \int_0^\infty \frac{e^{-x t}}{1 - e^{-t}}\,d\gamma_q(t)$. -/
theorem qDigamma_eq_integral_qDiscreteMeasure {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qDigamma q x =
      -Real.log (1 - q) -
        ∫ t in Set.Ioi 0, Real.exp (-x * t) / (1 - Real.exp (-t)) ∂(qDiscreteMeasure q) := by
  rw [qDigamma_eq_tsum_pow_mul hq0 hq1 hx, setIntegral_qDiscreteMeasure hq0 hq1]
  have htsum :
      (∑' k : ℕ,
          (-Real.log q) *
            (Real.exp (-x * (-((k + 1 : ℕ) : ℝ) * Real.log q)) /
              (1 - Real.exp (-(-((k + 1 : ℕ) : ℝ) * Real.log q))))) =
        (-Real.log q) * ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [exp_neg_mul_qSupport hq0, exp_neg_qSupport hq0]
  rw [htsum]; ring

/-- Integrability of $t \mapsto t^m e^{-x t} / (1 - e^{-t})$ on $(0, \infty)$ with respect to
`qDiscreteMeasure q` for $0 < q < 1$, $m \in \mathbb{N}$, and $x > 0$. -/
theorem integrableOn_pow_mul_exp_div_one_sub_exp_qDiscreteMeasure {q x : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (m : ℕ) (hx : 0 < x) :
    IntegrableOn (fun t ↦ t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t))) (Set.Ioi 0)
      (qDiscreteMeasure q) := by
  have hlogq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  rw [integrableOn_qDiscreteMeasure_iff hq0 hq1]
  refine ((summable_pow_mul_rpow_div_one_sub_pow hq0 hq1 m hx).mul_left
    ((-Real.log q) ^ (m + 1))).congr fun k ↦ ?_
  have htk_nn : 0 ≤ -((k + 1 : ℕ) : ℝ) * Real.log q := by
    have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hden : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
  rw [exp_neg_mul_qSupport hq0, exp_neg_qSupport hq0,
    abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg htk_nn m) (Real.rpow_nonneg hq0.le _))
      hden.le)]
  ring

/-- Discrete-measure Laplace representation of alternating higher $q$-digamma derivatives
$(-1)^{m+1} \psi_q^{(m)}(x) = \int_0^\infty \frac{t^m e^{-x t}}{1 - e^{-t}}\,d\gamma_q(t)$ for
$0 < q < 1$, $m \ge 1$, and $x > 0$. -/
theorem neg_one_pow_mul_iteratedDeriv_qDigamma_eq_integral_qDiscreteMeasure {q x : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} (hm : 1 ≤ m) (hx : 0 < x) :
    (-1 : ℝ) ^ (m + 1) * iteratedDeriv m (qDigamma q) x =
      ∫ t in Set.Ioi 0, t ^ m * Real.exp (-x * t) / (1 - Real.exp (-t)) ∂(qDiscreteMeasure q) := by
  rw [iteratedDeriv_qDigamma_lt_one hq0 hq1 hm hx, setIntegral_qDiscreteMeasure hq0 hq1,
    ← mul_assoc, ← mul_pow, neg_one_mul, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [exp_neg_mul_qSupport hq0, exp_neg_qSupport hq0]; ring

/-! ### Strict complete monotonicity of $\psi_q'$, strict monotonicity of $\psi_q$, and
log-convexity of $\Gamma_q$ -/

private lemma neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos_lt_one {q x : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) (hx : 0 < x) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n (deriv (qDigamma q)) x := by
  have hlogq_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hsign : (-1 : ℝ) ^ n * (Real.log q) ^ (n + 2) = (-Real.log q) ^ (n + 2) := by
    have hp : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ n := by rw [pow_add]; ring
    rw [← hp, ← mul_pow, neg_one_mul]
  rw [← iteratedDeriv_succ']
  have hs := ((hasSum_iteratedDeriv_qDigamma_lt_one hq0 hq1 (Nat.succ_le_succ n.zero_le) hx)
    |>.mul_left ((-1 : ℝ) ^ n)).congr_fun fun k ↦ by rw [← mul_assoc, hsign]
  have hterm : ∀ k : ℕ,
      0 < (-Real.log q) ^ (n + 2) *
        (((k + 1 : ℕ) : ℝ) ^ (n + 1) * q ^ (((k + 1 : ℕ) : ℝ) * x) / (1 - q ^ (k + 1))) :=
    fun k ↦ by
      have hden : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))
      positivity
  exact hasSum_lt (f := 0) (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hasSum_zero hs

/-- Strict positivity $(-1)^n (\psi_q')^{(n)}(x) > 0$ for all $q > 0$, $n \in \mathbb{N}$,
and $x > 0$. -/
theorem neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos {q x : ℝ} (hq : 0 < q) (n : ℕ)
    (hx : 0 < x) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n (deriv (qDigamma q)) x := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos_lt_one hq hq_lt n hx
  · rw [← iteratedDeriv_succ', funext qDigamma_one_left]
    have hp := neg_one_pow_mul_iteratedDeriv_digamma_pos (m := n + 1) (by omega) hx
    simpa [pow_add] using hp
  · have hinv0 : 0 < 1 / q := one_div_pos.mpr hq
    have hinv1 : 1 / q < 1 := div_lt_one hq |>.mpr hq_gt
    have hev_deriv : deriv (qDigamma q) =ᶠ[𝓝 x]
        fun y ↦ deriv (qDigamma (1 / q)) y + Real.log q := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hev_y : qDigamma q =ᶠ[𝓝 y]
          fun t ↦ qDigamma (1 / q) t + (2 * t - 3) / 2 * Real.log q := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
        exact qDigamma_eq_inv_add hq ht
      have hd1 : DifferentiableAt ℝ (qDigamma (1 / q)) y :=
        ((contDiffOn_qDigamma hinv0).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * t - 3) / 2 * Real.log q) (Real.log q) y := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 3) 2 y := by
          simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 3
        exact ((hlin.div_const 2).mul_const (Real.log q)).congr_deriv (by ring)
      have hsum_y : HasDerivAt (fun t ↦ qDigamma (1 / q) t + (2 * t - 3) / 2 * Real.log q)
          (deriv (qDigamma (1 / q)) y + Real.log q) y :=
        (hd1.hasDerivAt.add hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hev_y.deriv_eq, hsum_y.deriv]
    rcases n with _ | n
    · rw [pow_zero, one_mul, iteratedDeriv_zero, hev_deriv.self_of_nhds]
      have h1 := neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos_lt_one hinv0 hinv1 0 hx
      rw [pow_zero, one_mul, iteratedDeriv_zero] at h1
      exact add_pos h1 (Real.log_pos hq_gt)
    · rw [hev_deriv.iteratedDeriv_eq (n + 1), iteratedDeriv_succ', deriv_add_const',
        ← iteratedDeriv_succ']
      exact neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos_lt_one hinv0 hinv1 (n + 1) hx

/-- Complete monotonicity of $\psi_q'$ on $(0, \infty)$ for all $q > 0$. -/
theorem isCompletelyMonotoneOnIoi_deriv_qDigamma {q : ℝ} (hq : 0 < q) :
    TauCeti.IsCompletelyMonotoneOnIoi (deriv (qDigamma q)) :=
  ⟨(contDiffOn_qDigamma hq).deriv_of_isOpen isOpen_Ioi (by simp),
    fun n _ hx ↦ (neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos hq n hx).le⟩

/-- Strict positivity $\psi_q'(x) > 0$ for all $q > 0$ and $x > 0$. -/
theorem deriv_qDigamma_pos {q x : ℝ} (hq : 0 < q) (hx : 0 < x) : 0 < deriv (qDigamma q) x := by
  simpa using neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos hq 0 hx

/-- Strict monotonicity of $\psi_q$ on $(0, \infty)$ for all $q > 0$. -/
theorem strictMonoOn_qDigamma {q : ℝ} (hq : 0 < q) : StrictMonoOn (qDigamma q) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (contDiffOn_qDigamma hq).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact deriv_qDigamma_pos hq hx

/-- Strict convexity of $x \mapsto \ln \Gamma_q(x)$ on $(0, \infty)$ for all $q > 0$. -/
theorem strictConvexOn_log_qGammaReal {q : ℝ} (hq : 0 < q) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x ↦ Real.log (qGammaReal q x)) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (contDiffOn_log_qGammaReal hq).continuousOn fun x hx ↦ ?_
  have hev : deriv (fun t ↦ Real.log (qGammaReal q t)) =ᶠ[𝓝 x] qDigamma q := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_log_qGammaReal hq hy
  change deriv (deriv fun t ↦ Real.log (qGammaReal q t)) x > 0
  rw [hev.deriv_eq]
  exact deriv_qDigamma_pos hq hx

/-! ### Classical limits $\lim_{q \to 1^\pm} \Gamma_q(x) = \Gamma(x)$ via Bohr–Mollerup -/

private lemma tendsto_qBracket_nhdsLT_one {y : ℝ} (_hy : 0 < y) :
    Tendsto (fun q : ℝ ↦ (1 - q ^ y) / (1 - q)) (𝓝[<] 1) (𝓝 y) := by
  have hderiv : HasDerivAt (fun q : ℝ ↦ q ^ y) y 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := y) (Or.inl one_ne_zero)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono 1 (show Set.Iio (1 : ℝ) ⊆ ({1} : Set ℝ)ᶜ from fun _ hq ↦ ne_of_lt hq))
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : q < 1)
  rw [slope_def_field, Real.one_rpow]
  field_simp [sub_ne_zero.mpr (ne_of_lt hq), sub_ne_zero.mpr (ne_of_gt hq)]; ring

private lemma tendsto_sum_range {α : Type*} {l : Filter α} {f : ℕ → α → ℝ} {c : ℕ → ℝ} :
    ∀ k : ℕ, (∀ m < k, Tendsto (f m) l (𝓝 (c m))) →
      Tendsto (fun a ↦ ∑ m ∈ Finset.range k, f m a) l (𝓝 (∑ m ∈ Finset.range k, c m))
  | 0, _ => by simpa using tendsto_const_nhds
  | k + 1, h => by
    simp_rw [Finset.sum_range_succ]
    exact (tendsto_sum_range k fun m hm ↦ h m (Nat.lt_succ_of_lt hm)).add (h k (Nat.lt_succ_self k))

private lemma tendsto_log_qBracket_nhdsLT_one {y : ℝ} (hy : 0 < y) :
    Tendsto (fun q : ℝ ↦ Real.log ((1 - q ^ y) / (1 - q))) (𝓝[<] 1) (𝓝 (Real.log y)) :=
  (Real.continuousAt_log hy.ne').tendsto.comp (tendsto_qBracket_nhdsLT_one hy)

private lemma log_qGammaReal_add_one_lt_one {q y : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hy : 0 < y) :
    Real.log (qGammaReal q (y + 1)) =
      Real.log (qGammaReal q y) + Real.log ((1 - q ^ y) / (1 - q)) := by
  have hfac : 0 < (1 - q ^ y) / (1 - q) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 hy)) (sub_pos.mpr hq1)
  rw [qGammaReal_add_one hq0 hq1.ne hy, Real.log_mul hfac.ne' (qGammaReal_ne_zero hq0 hy), add_comm]

private lemma log_qGammaReal_add_nat_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (k : ℕ) :
    Real.log (qGammaReal q (x + k)) =
      Real.log (qGammaReal q x) + ∑ m ∈ Finset.range k, Real.log ((1 - q ^ (x + m)) / (1 - q)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc,
      log_qGammaReal_add_one_lt_one hq0 hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]),
      ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_log_nat_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, Real.log ((m : ℝ) + 1) = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Nat.cast_succ, add_comm]

private lemma log_qGammaReal_bounds_lt_one {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (hx1 : x ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    x * Real.log ((1 - q ^ (n : ℝ)) / (1 - q)) +
        ∑ m ∈ Finset.range n, Real.log ((1 - q ^ ((m : ℝ) + 1)) / (1 - q)) -
        ∑ m ∈ Finset.range (n + 1), Real.log ((1 - q ^ (x + m)) / (1 - q)) ≤
      Real.log (qGammaReal q x) ∧
    Real.log (qGammaReal q x) ≤
      x * Real.log ((1 - q ^ ((n : ℝ) + 1)) / (1 - q)) +
        ∑ m ∈ Finset.range n, Real.log ((1 - q ^ ((m : ℝ) + 1)) / (1 - q)) -
        ∑ m ∈ Finset.range (n + 1), Real.log ((1 - q ^ (x + m)) / (1 - q)) := by
  let f : ℝ → ℝ := fun y ↦ Real.log (qGammaReal q y)
  have hconv : ConvexOn ℝ (Set.Ioi 0) f := (strictConvexOn_log_qGammaReal hq0).convexOn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hf_n1 : f ((n : ℝ) + 1) =
      ∑ m ∈ Finset.range n, Real.log ((1 - q ^ ((m : ℝ) + 1)) / (1 - q)) := by
    have h1 := log_qGammaReal_add_nat_lt_one hq0 hq1 zero_lt_one n
    rw [qGammaReal_one_right hq0, Real.log_one, zero_add, add_comm (1 : ℝ) (n : ℝ)] at h1
    exact h1.trans (Finset.sum_congr rfl fun m _ ↦ by rw [add_comm (1 : ℝ) (m : ℝ)])
  have hf_x : f ((n : ℝ) + 1 + x) =
      f x + ∑ m ∈ Finset.range (n + 1), Real.log ((1 - q ^ (x + m)) / (1 - q)) := by
    have h1 := log_qGammaReal_add_nat_lt_one hq0 hq1 hx (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    simpa only [show (n : ℝ) + 1 + x = x + ((n : ℝ) + 1) by ring] using h1
  constructor
  · have hslope := (convexOn_iff_slope_mono_adjacent.mp hconv).2
      (Set.mem_Ioi.mpr hn_pos) (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1 + x))
      (by linarith : (n : ℝ) < (n : ℝ) + 1) (by linarith : (n : ℝ) + 1 < (n : ℝ) + 1 + x)
    rw [show (n : ℝ) + 1 - n = 1 by ring, div_one,
      show (n : ℝ) + 1 + x - ((n : ℝ) + 1) = x by ring, le_div_iff₀ hx] at hslope
    have hstep : Real.log (qGammaReal q ((n : ℝ) + 1)) - Real.log (qGammaReal q n) =
        Real.log ((1 - q ^ (n : ℝ)) / (1 - q)) := by
      linarith [log_qGammaReal_add_one_lt_one hq0 hq1 hn_pos]
    dsimp only [f] at hf_n1 hf_x hslope; rw [hstep, hf_x, hf_n1] at hslope; linarith
  · have hcomb := hconv.2 (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1))
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1 + 1))
      (sub_nonneg.mpr hx1) hx.le (by ring)
    simp only [smul_eq_mul,
      show (1 - x) * ((n : ℝ) + 1) + x * ((n : ℝ) + 1 + 1) = (n : ℝ) + 1 + x by ring] at hcomb
    have hstep := log_qGammaReal_add_one_lt_one hq0 hq1 (by linarith : (0 : ℝ) < (n : ℝ) + 1)
    dsimp only [f] at hf_n1 hf_x hcomb
    rw [hstep, hf_x, hf_n1] at hcomb; nlinarith

private lemma tendsto_qGammaReal_nhdsLT_one_of_le_one {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun q ↦ qGammaReal q x) (𝓝[<] 1) (𝓝 (Real.Gamma x)) := by
  have hlog : Tendsto (fun q ↦ Real.log (qGammaReal q x)) (𝓝[<] 1)
      (𝓝 (Real.log (Real.Gamma x))) := by
    have hbm : Tendsto (Real.BohrMollerup.logGammaSeq x) atTop (𝓝 (Real.log (Real.Gamma x))) := by
      have hfeq : ∀ {y : ℝ}, 0 < y →
          (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := fun hy ↦ by
        simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
          Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
      simpa [Real.Gamma_one, Real.log_one] using
        Real.BohrMollerup.tendsto_logGammaSeq Real.convexOn_log_Gamma hfeq hx
    have hbm_up : Tendsto
        (fun n : ℕ ↦ Real.BohrMollerup.logGammaSeq x n + x * (Real.log ((n : ℝ) + 1) - Real.log n))
        atTop (𝓝 (Real.log (Real.Gamma x))) := by
      simpa using hbm.add (Real.tendsto_log_nat_add_one_sub_log.const_mul x)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, ⟨hn_lo, hn_hi⟩, hn1⟩ := (((Metric.tendsto_nhds.mp hbm (ε / 2) (half_pos hε)).and
      (Metric.tendsto_nhds.mp hbm_up (ε / 2) (half_pos hε))).and (eventually_ge_atTop 1)).exists
    rw [Real.dist_eq, abs_lt] at hn_lo hn_hi
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have h2 : Tendsto
        (fun q : ℝ ↦ ∑ m ∈ Finset.range n, Real.log ((1 - q ^ ((m : ℝ) + 1)) / (1 - q)))
        (𝓝[<] 1) (𝓝 (Real.log (n.factorial : ℝ))) := by
      simpa only [sum_range_log_nat_add_one] using
        tendsto_sum_range n fun m _ ↦
          tendsto_log_qBracket_nhdsLT_one (by positivity : (0 : ℝ) < m + 1)
    have h3 : Tendsto
        (fun q : ℝ ↦ ∑ m ∈ Finset.range (n + 1), Real.log ((1 - q ^ (x + m)) / (1 - q)))
        (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.range (n + 1), Real.log (x + m))) :=
      tendsto_sum_range (n + 1) fun m _ ↦
        tendsto_log_qBracket_nhdsLT_one (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hL_lim := (((tendsto_log_qBracket_nhdsLT_one hn_pos).const_mul x).add h2).sub h3
    have hU_lim :=
      (((tendsto_log_qBracket_nhdsLT_one (by positivity : (0 : ℝ) < n + 1)).const_mul x).add h2).sub
        h3
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      Metric.tendsto_nhds.mp hL_lim (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hU_lim (ε / 2) (half_pos hε)] with q hq hqL hqU
    obtain ⟨hlo, hhi⟩ := log_qGammaReal_bounds_lt_one hq.1 hq.2 hx hx1 hn1
    rw [Real.BohrMollerup.logGammaSeq] at hn_lo hn_hi
    rw [Real.dist_eq, abs_lt] at hqL hqU ⊢
    constructor <;> linarith
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  rw [Real.exp_log (Real.Gamma_pos_of_pos hx)] at hexp
  refine hexp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  exact Real.exp_log (qGammaReal_pos hq.1 hx)

/-- Classical left-hand limit $\lim_{q \to 1^-} \Gamma_q(x) = \Gamma(x)$ for $x > 0$. -/
theorem tendsto_qGammaReal_nhdsLT_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun q ↦ qGammaReal q x) (𝓝[<] 1) (𝓝 (Real.Gamma x)) := by
  suffices h : ∀ m : ℕ, ∀ y : ℝ, (m : ℝ) < y → y ≤ m + 1 →
      Tendsto (fun q ↦ qGammaReal q y) (𝓝[<] 1) (𝓝 (Real.Gamma y)) by
    refine h ⌈x - 1⌉₊ x ?_ (by linarith [Nat.le_ceil (x - 1)])
    rcases lt_or_ge x 1 with hx1 | hx1
    · rwa [Nat.ceil_eq_zero.mpr (by linarith : x - 1 ≤ 0), Nat.cast_zero]
    · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x - 1)]
  intro m
  induction m with
  | zero =>
    intro y hy0 hy1
    exact tendsto_qGammaReal_nhdsLT_one_of_le_one (by simpa using hy0) (by simpa using hy1)
  | succ m ih =>
    intro y hym hym1
    have hy1_pos : (0 : ℝ) < y - 1 := by
      have : (m : ℝ) < y - 1 := by push_cast at hym; linarith
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hprod := (tendsto_qBracket_nhdsLT_one hy1_pos).mul
      (ih (y - 1) (by push_cast at hym; linarith) (by push_cast at hym1; linarith))
    rw [show (y - 1) * Real.Gamma (y - 1) = Real.Gamma y by
      simpa [sub_add_cancel] using (Real.Gamma_add_one hy1_pos.ne').symm] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    simpa [sub_add_cancel] using (qGammaReal_add_one hq.1 hq.2.ne hy1_pos).symm

/-- Classical right-hand limit $\lim_{q \to 1^+} \Gamma_q(x) = \Gamma(x)$ for $x > 0$. -/
theorem tendsto_qGammaReal_nhdsGT_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun q ↦ qGammaReal q x) (𝓝[>] 1) (𝓝 (Real.Gamma x)) := by
  have hinv_nhds : Tendsto (fun q : ℝ ↦ 1 / q) (𝓝[>] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun q : ℝ ↦ 1 / q) (𝓝 1) (𝓝 (1 / 1 : ℝ)) :=
        continuousAt_const.div continuousAt_id one_ne_zero
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
      exact div_lt_one (zero_lt_one.trans hq) |>.mpr hq
  have hrpow : Tendsto (fun q : ℝ ↦ q ^ ((x - 1) * (x - 2) / 2)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Real.continuousAt_rpow_const (1 : ℝ) ((x - 1) * (x - 2) / 2)
      (Or.inl one_ne_zero)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have hprod := hrpow.mul ((tendsto_qGammaReal_nhdsLT_one hx).comp hinv_nhds)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 1 < q)
  exact (qGammaReal_eq_rpow_mul_inv (zero_lt_one.trans hq) hx).symm

/-- For $q > 0$ and $x \in (1, 2)$, the real $q$-gamma function satisfies $\Gamma_q(x) < 1$. -/
theorem qGammaReal_lt_one_of_mem_Ioo {q x : ℝ} (hq : 0 < q) (hx1 : 1 < x) (hx2 : x < 2) :
    qGammaReal q x < 1 := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hconv := (strictConvexOn_log_qGammaReal hq).2 (Set.mem_Ioi.mpr zero_lt_one)
    (Set.mem_Ioi.mpr two_pos) (by norm_num) (sub_pos.mpr hx2) (sub_pos.mpr hx1) (by ring)
  simp only [smul_eq_mul, show (2 - x) * 1 + (x - 1) * 2 = x by ring,
    qGammaReal_one_right hq, qGammaReal_two_right hq, Real.log_one, mul_zero, add_zero] at hconv
  exact (Real.log_lt_log_iff (qGammaReal_pos hq hx0) zero_lt_one).mp (by rwa [Real.log_one])

/-- For $q > 0$ and $x > 0$, $\Gamma_q(x) \le 1$ holds if and only if $1 \le x \le 2$. -/
theorem qGammaReal_le_one_iff {q x : ℝ} (hq : 0 < q) (hx : 0 < x) :
    qGammaReal q x ≤ 1 ↔ 1 ≤ x ∧ x ≤ 2 := by
  have hpos := qGammaReal_pos hq hx
  rw [← Real.log_le_log_iff hpos zero_lt_one, Real.log_one]
  refine ⟨fun hle ↦ ⟨?_, ?_⟩, fun ⟨hx1, hx2⟩ ↦ ?_⟩
  · by_contra hx_lt; push Not at hx_lt
    have h2x : 2 - x ≠ 0 := by linarith
    have ha : 0 < 1 / (2 - x) := div_pos zero_lt_one (by linarith)
    have hb : 0 < (1 - x) / (2 - x) := div_pos (sub_pos.mpr hx_lt) (by linarith)
    have hconv := (strictConvexOn_log_qGammaReal hq).2 (Set.mem_Ioi.mpr hx)
      (Set.mem_Ioi.mpr two_pos) (by linarith) ha hb (by field_simp [h2x]; ring)
    have hpt : (1 / (2 - x)) • x + ((1 - x) / (2 - x)) • (2 : ℝ) = 1 := by
      simp only [smul_eq_mul]; field_simp [h2x]; ring
    dsimp only at hconv
    rw [hpt, smul_eq_mul, smul_eq_mul, qGammaReal_one_right hq, qGammaReal_two_right hq,
      Real.log_one, mul_zero, add_zero] at hconv
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hle]
  · by_contra hx_gt; push Not at hx_gt
    have hx1 : x - 1 ≠ 0 := by linarith
    have ha : 0 < (x - 2) / (x - 1) := div_pos (sub_pos.mpr hx_gt) (by linarith)
    have hb : 0 < 1 / (x - 1) := div_pos zero_lt_one (by linarith)
    have hconv := (strictConvexOn_log_qGammaReal hq).2 (Set.mem_Ioi.mpr zero_lt_one)
      (Set.mem_Ioi.mpr hx) (by linarith) ha hb (by field_simp [hx1]; ring)
    have hpt : ((x - 2) / (x - 1)) • (1 : ℝ) + (1 / (x - 1)) • x = 2 := by
      simp only [smul_eq_mul]; field_simp [hx1]; ring
    dsimp only at hconv
    rw [hpt, smul_eq_mul, smul_eq_mul, qGammaReal_one_right hq, qGammaReal_two_right hq,
      Real.log_one, mul_zero, zero_add] at hconv
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le hle]
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simp [qGammaReal_one_right hq]
    · rcases eq_or_lt_of_le hx2 with rfl | hx2'
      · simp [qGammaReal_two_right hq]
      · exact Real.log_nonpos hpos.le (qGammaReal_lt_one_of_mem_Ioo hq hx1' hx2').le

/-! ### Asymptotic limit, shift recurrence, and $q$-Legendre duplication for $\psi_q$ -/

/-- Asymptotic limit $\lim_{x \to +\infty} \psi_q(x) = -\ln(1 - q)$ for $0 < q < 1$. -/
theorem tendsto_qDigamma_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (qDigamma q) atTop (𝓝 (-Real.log (1 - q))) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hqx_zero : Tendsto (fun x : ℝ ↦ q ^ x) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (Real.log_neg hq0 hq1))).congr
      fun x ↦ (Real.rpow_def_of_pos hq0 x).symm
  have htsum_zero :
      Tendsto (fun x : ℝ ↦ ∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hqx_zero.div_const ((1 - q) ^ 2))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      refine tsum_nonneg fun k ↦ div_nonneg (Real.rpow_nonneg hq0.le _)
        (sub_pos.mpr (Real.rpow_lt_one hq0.le hq1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hs := summable_rpow_div_one_sub_rpow hq0 hq1 (zero_lt_one.trans_le hx)
      have hgeom : Summable fun k : ℕ ↦ (q ^ x / (1 - q)) * q ^ k :=
        (summable_geometric_of_lt_one hq0.le hq1).mul_left _
      calc
        (∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x)))
          ≤ ∑' k : ℕ, (q ^ x / (1 - q)) * q ^ k := hs.tsum_le_tsum (fun k ↦ by
            have hrpow_le : q ^ ((k : ℝ) + x) ≤ q := by
              simpa using Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
                (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + x)
            calc
              q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x))
                ≤ q ^ ((k : ℝ) + x) / (1 - q) :=
                  div_le_div_of_nonneg_left (Real.rpow_nonneg hq0.le _) h1q_pos (by linarith)
              _ = (q ^ x / (1 - q)) * q ^ k := by rw [rpow_natCast_add_eq hq0]; ring) hgeom
        _ = (q ^ x / (1 - q)) * (1 - q)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
        _ = q ^ x / (1 - q) ^ 2 := by field_simp [h1q_pos.ne']
  refine (by simpa using tendsto_const_nhds.add (htsum_zero.const_mul (Real.log q)) :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - q) +
      Real.log q * ∑' k : ℕ, q ^ ((k : ℝ) + x) / (1 - q ^ ((k : ℝ) + x)))
      atTop (𝓝 (-Real.log (1 - q)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (qDigamma_eq_tsum_shift hq0 hq1 hx).symm

/-- First-order shift recurrence $\psi_q(x + 1) - \psi_q(x) = -\frac{q^x}{1 - q^x} \ln q$ for
all $q > 0$, $q \ne 1$, and $x > 0$. -/
theorem qDigamma_add_one_sub {q x : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hx : 0 < x) :
    qDigamma q (x + 1) - qDigamma q x = -(q ^ x / (1 - q ^ x)) * Real.log q := by
  have h1qx_ne : 1 - q ^ x ≠ 0 := by
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · exact (sub_pos.mpr (Real.rpow_lt_one hq.le hlt hx)).ne'
    · exact (sub_neg.mpr (Real.one_lt_rpow hgt hx)).ne
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hlhs : HasDerivAt (fun t : ℝ ↦ Real.log (qGammaReal q (t + 1)) - Real.log (qGammaReal q t))
      (qDigamma q (x + 1) - qDigamma q x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (qGammaReal q (t + 1)))
        (qDigamma q (x + 1)) x := by
      have hc := (hasDerivAt_log_qGammaReal hq (by linarith : 0 < x + 1)).comp x
        ((hasDerivAt_id x).add_const (1 : ℝ))
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact (h1.sub (hasDerivAt_log_qGammaReal hq hx)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hrhs : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - q ^ t) / (1 - q)))
      (-(q ^ x / (1 - q ^ x)) * Real.log q) x := by
    have hqpow : HasDerivAt (fun t : ℝ ↦ q ^ t) (q ^ x * Real.log q) x :=
      ((hasDerivAt_id x).const_rpow hq).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp; ring)
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 - q ^ t) (-q ^ x * Real.log q) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hqpow).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    refine (((hnum.div_const (1 - q)).log (div_ne_zero h1qx_ne h1q_ne)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp [h1qx_ne, h1q_ne]
  have hev : (fun t : ℝ ↦ Real.log (qGammaReal q (t + 1)) - Real.log (qGammaReal q t)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ Real.log ((1 - q ^ t) / (1 - q)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    have hpos_t := qGammaReal_pos hq ht
    have hpos_t1 := qGammaReal_pos hq (by linarith : 0 < t + 1)
    have hquot_pos : 0 < (1 - q ^ t) / (1 - q) := by have := qGammaReal_add_one hq hq1 ht; nlinarith
    rw [qGammaReal_add_one hq hq1 ht, Real.log_mul hquot_pos.ne' hpos_t.ne', add_sub_cancel_right]
  exact (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs

/-- Iterated shift recurrence $\psi_q^{(n-1)}(x + 1) - \psi_q^{(n-1)}(x) =
-\frac{d^{n-1}}{dx^{n-1}}\left(\frac{q^x}{1 - q^x}\right) \ln q$ for $q > 0$, $q \ne 1$,
$n \ge 1$, and $x > 0$. -/
theorem iteratedDeriv_qDigamma_add_one_sub {q x : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ}
    (_hn : 1 ≤ n) (hx : 0 < x) :
    iteratedDeriv (n - 1) (qDigamma q) (x + 1) - iteratedDeriv (n - 1) (qDigamma q) x =
      -iteratedDeriv (n - 1) (fun t ↦ q ^ t / (1 - q ^ t)) x * Real.log q := by
  let k := n - 1
  have hcd_x : ContDiffAt ℝ (k : ℕ∞) (qDigamma q) x :=
    ((contDiffOn_qDigamma hq).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hcd_x1 : ContDiffAt ℝ (k : ℕ∞) (fun t ↦ qDigamma q (t + 1)) x := by
    have hc : ContDiffAt ℝ (k : ℕ∞) (qDigamma q) (x + 1) :=
      ((contDiffOn_qDigamma hq).contDiffAt
        (isOpen_Ioi.mem_nhds (by linarith : 0 < x + 1))).of_le (by exact_mod_cast le_top)
    simpa [Function.comp_def] using hc.comp x
      (by fun_prop : ContDiffAt ℝ (k : ℕ∞) (fun t : ℝ ↦ t + 1) x)
  have hev : ((fun t ↦ qDigamma q (t + 1)) - qDigamma q) =ᶠ[𝓝 x]
      fun t ↦ (-Real.log q) * (q ^ t / (1 - q ^ t)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    dsimp only [Pi.sub_apply]; rw [qDigamma_add_one_sub hq hq1 ht]; ring
  have h := hev.iteratedDeriv_eq k
  rw [iteratedDeriv_sub hcd_x1 hcd_x, iteratedDeriv_comp_add_const,
    iteratedDeriv_const_mul_field] at h
  dsimp only [k] at h; linarith

/-- $q$-Legendre duplication formula for $\psi_q$: for $0 < q < 1$ and $x > 0$,
$\psi_q(2x) = \ln(1 + q) + \frac{1}{2}\psi_{q^2}(x) + \frac{1}{2}\psi_{q^2}(x + 1/2)$. -/
theorem qDigamma_two_mul {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    qDigamma q (2 * x) =
      Real.log (1 + q) + (1 / 2) * qDigamma (q ^ 2) x +
        (1 / 2) * qDigamma (q ^ 2) (x + 1 / 2) := by
  have hq2_0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_1 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
  have hx2 : 0 < 2 * x := by linarith
  have hxhalf : 0 < x + 1 / 2 := by linarith
  have hs_even : HasSum (fun m : ℕ ↦
        q ^ (((2 * m : ℕ) : ℝ) + 2 * x) / (1 - q ^ (((2 * m : ℕ) : ℝ) + 2 * x)))
      (∑' m : ℕ, (q ^ 2) ^ ((m : ℝ) + x) / (1 - (q ^ 2) ^ ((m : ℝ) + x))) :=
    (summable_rpow_div_one_sub_rpow hq2_0 hq2_1 hx).hasSum.congr_fun fun m ↦ by
      rw [show q ^ (((2 * m : ℕ) : ℝ) + 2 * x) = (q ^ 2) ^ ((m : ℝ) + x) by
        rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring]
  have hs_odd : HasSum (fun m : ℕ ↦
        q ^ (((2 * m + 1 : ℕ) : ℝ) + 2 * x) / (1 - q ^ (((2 * m + 1 : ℕ) : ℝ) + 2 * x)))
      (∑' m : ℕ, (q ^ 2) ^ ((m : ℝ) + (x + 1 / 2)) / (1 - (q ^ 2) ^ ((m : ℝ) + (x + 1 / 2)))) :=
    (summable_rpow_div_one_sub_rpow hq2_0 hq2_1 hxhalf).hasSum.congr_fun fun m ↦ by
      rw [show q ^ (((2 * m + 1 : ℕ) : ℝ) + 2 * x) = (q ^ 2) ^ ((m : ℝ) + (x + 1 / 2)) by
        rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring]
  have hsplit := (summable_rpow_div_one_sub_rpow hq0 hq1 hx2).hasSum.unique
    (hs_even.even_add_odd hs_odd)
  have hlog_q2 : Real.log (q ^ 2) = 2 * Real.log q := by simp [Real.log_pow]
  have hlog_1q2 : Real.log (1 - q ^ 2) = Real.log (1 - q) + Real.log (1 + q) := by
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring,
      Real.log_mul (sub_pos.mpr hq1).ne' (by linarith)]
  rw [qDigamma_eq_tsum_shift hq0 hq1 hx2, qDigamma_eq_tsum_shift hq2_0 hq2_1 hx,
    qDigamma_eq_tsum_shift hq2_0 hq2_1 hxhalf, hsplit, hlog_q2, hlog_1q2]; ring

end QDigamma

/-! ### Section 3: Unique positive zero $x_0(q) \in (1, 2)$ of $\psi_q$ -/

section QDigammaZero

private lemma qDigamma_one_neg_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    qDigamma q 1 < 0 := by
  have hlog_sum : HasSum (fun k : ℕ ↦ q ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - q)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hq0]; exact hq1)
  have hpsi_sum : HasSum (fun k : ℕ ↦ (-Real.log q) * q ^ (k + 1) / (1 - q ^ (k + 1)))
      ((-Real.log q) * ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * 1) / (1 - q ^ (k + 1))) :=
    ((summable_rpow_mul_div_one_sub_pow hq0 hq1 zero_lt_one).hasSum.mul_left
      (-Real.log q)).congr_fun fun k ↦ by rw [mul_one, Real.rpow_natCast, mul_div_assoc]
  have hterm_lt : ∀ k : ℕ,
      q ^ (k + 1) / ((k + 1 : ℕ) : ℝ) < (-Real.log q) * q ^ (k + 1) / (1 - q ^ (k + 1)) := by
    intro k; let u := q ^ (k + 1)
    have hu0 : 0 < u := pow_pos hq0 (k + 1)
    have hu1 : u < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
    have hexp := Real.add_one_lt_exp (Real.log_neg hu0 hu1).ne
    rw [Real.exp_log hu0, Real.log_pow q (k + 1)] at hexp
    change u / ((k + 1 : ℕ) : ℝ) < (-Real.log q) * u / (1 - u)
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) (sub_pos.mpr hu1)]
    nlinarith
  have hlt := hasSum_lt (i := 0) (fun k ↦ (hterm_lt k).le) (hterm_lt 0) hlog_sum hpsi_sum
  rw [qDigamma_eq_tsum_pow_mul hq0 hq1 zero_lt_one]; linarith

private lemma qDigamma_two_pos_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < qDigamma q 2 := by
  have hlog_sum : HasSum (fun k : ℕ ↦ q ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - q)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hq0]; exact hq1)
  have hpsi_sum :
      HasSum (fun k : ℕ ↦ (-Real.log q) * q ^ (((k + 1 : ℕ) : ℝ) * 2) / (1 - q ^ (k + 1)))
      ((-Real.log q) * ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * 2) / (1 - q ^ (k + 1))) :=
    ((summable_rpow_mul_div_one_sub_pow hq0 hq1 two_pos).hasSum.mul_left
      (-Real.log q)).congr_fun fun _ ↦ by rw [mul_div_assoc]
  have hterm_lt : ∀ k : ℕ,
      (-Real.log q) * q ^ (((k + 1 : ℕ) : ℝ) * 2) / (1 - q ^ (k + 1)) <
        q ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    intro k; let u := q ^ (k + 1)
    have hu0 : 0 < u := pow_pos hq0 (k + 1)
    have hu1 : u < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
    have hexp := mul_lt_mul_of_pos_right
      (Real.add_one_lt_exp (neg_pos.mpr (Real.log_neg hu0 hu1)).ne') hu0
    rw [Real.exp_neg, Real.exp_log hu0, inv_mul_cancel₀ hu0.ne', Real.log_pow q (k + 1)] at hexp
    have hu2 : q ^ (((k + 1 : ℕ) : ℝ) * 2) = u * u := by
      dsimp only [u]; rw [← pow_two, ← pow_mul, ← Real.rpow_natCast q ((k + 1) * 2)]
      push_cast; rfl
    rw [hu2]; change (-Real.log q) * (u * u) / (1 - u) < u / ((k + 1 : ℕ) : ℝ)
    rw [div_lt_div_iff₀ (sub_pos.mpr hu1) (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    nlinarith
  have hlt := hasSum_lt (i := 0) (fun k ↦ (hterm_lt k).le) (hterm_lt 0) hpsi_sum hlog_sum
  rw [qDigamma_eq_tsum_pow_mul hq0 hq1 two_pos]; linarith

/-- Negativity $\psi_q(1) < 0$ at $x = 1$ for every $q > 0$. -/
theorem qDigamma_one_neg {q : ℝ} (hq : 0 < q) : qDigamma q 1 < 0 := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact qDigamma_one_neg_lt_one hq hq_lt
  · rw [qDigamma_one_left, Real.digamma_one]; linarith [Real.one_half_lt_eulerMascheroniConstant]
  · rw [qDigamma_eq_inv_add hq zero_lt_one]
    linarith [qDigamma_one_neg_lt_one (one_div_pos.mpr hq) (div_lt_one hq |>.mpr hq_gt),
      Real.log_pos hq_gt]

/-- Positivity $\psi_q(2) > 0$ at $x = 2$ for every $q > 0$. -/
theorem qDigamma_two_pos {q : ℝ} (hq : 0 < q) : 0 < qDigamma q 2 := by
  rcases lt_trichotomy q 1 with hq_lt | rfl | hq_gt
  · exact qDigamma_two_pos_lt_one hq hq_lt
  · rw [qDigamma_one_left, show (2 : ℝ) = 1 + 1 by norm_num,
      Real.digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
      Real.digamma_one]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  · rw [qDigamma_eq_inv_add hq two_pos]
    linarith [qDigamma_two_pos_lt_one (one_div_pos.mpr hq) (div_lt_one hq |>.mpr hq_gt),
      Real.log_pos hq_gt]

/-- For every $q > 0$, the $q$-digamma function $\psi_q$ has a unique positive zero on
$(0, \infty)$. -/
theorem existsUnique_qDigamma_zero {q : ℝ} (hq : 0 < q) :
    ∃! x₀ : ℝ, 0 < x₀ ∧ qDigamma q x₀ = 0 := by
  have hcont : ContinuousOn (qDigamma q) (Set.Icc 1 2) :=
    (contDiffOn_qDigamma hq).continuousOn.mono fun x hx ↦ zero_lt_one.trans_le hx.1
  obtain ⟨x₀, hx₀_Icc, hx₀_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont
    ⟨(qDigamma_one_neg hq).le, (qDigamma_two_pos hq).le⟩
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le hx₀_Icc.1
  refine ⟨x₀, ⟨hx₀_pos, hx₀_zero⟩, fun y ⟨hy_pos, hy_zero⟩ ↦ ?_⟩
  exact (strictMonoOn_qDigamma hq).injOn hy_pos hx₀_pos (hy_zero.trans hx₀_zero.symm)

/-- The unique positive zero $x_0(q)$ of $\psi_q$ for $q > 0$ (defaulting to `0` for $q \le 0$). -/
noncomputable def qDigammaZero (q : ℝ) : ℝ :=
  if hq : 0 < q then (existsUnique_qDigamma_zero hq).choose else 0

/-- Definitional unfolding of `qDigammaZero`. -/
theorem qDigammaZero_def (q : ℝ) :
    qDigammaZero q = if hq : 0 < q then (existsUnique_qDigamma_zero hq).choose else 0 := by
  rw [qDigammaZero]

/-- Positivity $x_0(q) > 0$ of the unique positive zero of $\psi_q$ for $q > 0$. -/
theorem qDigammaZero_pos {q : ℝ} (hq : 0 < q) : 0 < qDigammaZero q := by
  rw [qDigammaZero_def]; split_ifs; exact (existsUnique_qDigamma_zero hq).choose_spec.1.1

/-- Vanishing $\psi_q(x_0(q)) = 0$ at the unique positive zero for $q > 0$. -/
@[simp, grind =]
theorem qDigamma_qDigammaZero {q : ℝ} (hq : 0 < q) : qDigamma q (qDigammaZero q) = 0 := by
  rw [qDigammaZero_def]; split_ifs; exact (existsUnique_qDigamma_zero hq).choose_spec.1.2

/-- Any positive zero of $\psi_q$ ($q > 0$) coincides with `qDigammaZero q`. -/
theorem eq_qDigammaZero_of_qDigamma_eq_zero {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (h0 : qDigamma q x = 0) : x = qDigammaZero q := by
  have huniq := (existsUnique_qDigamma_zero hq).choose_spec.2 x ⟨hx, h0⟩
  rw [qDigammaZero_def]; split_ifs; exact huniq

/-- Lower bound $1 < x_0(q)$ for every $q > 0$. -/
theorem one_lt_qDigammaZero {q : ℝ} (hq : 0 < q) : 1 < qDigammaZero q := by
  by_contra hle; push Not at hle
  have hmono := (strictMonoOn_qDigamma hq).monotoneOn (qDigammaZero_pos hq) zero_lt_one hle
  rw [qDigamma_qDigammaZero hq] at hmono; linarith [qDigamma_one_neg hq]

/-- Upper bound $x_0(q) < 2$ for every $q > 0$. -/
theorem qDigammaZero_lt_two {q : ℝ} (hq : 0 < q) : qDigammaZero q < 2 := by
  by_contra hge; push Not at hge
  have hmono := (strictMonoOn_qDigamma hq).monotoneOn two_pos (qDigammaZero_pos hq) hge
  rw [qDigamma_qDigammaZero hq] at hmono; linarith [qDigamma_two_pos hq]

/-- For every $q > 0$, the unique positive zero $x_0(q)$ of $\psi_q$ lies in $(1, 2)$. -/
theorem qDigammaZero_mem_Ioo {q : ℝ} (hq : 0 < q) : qDigammaZero q ∈ Set.Ioo 1 2 :=
  ⟨one_lt_qDigammaZero hq, qDigammaZero_lt_two hq⟩

/-- On $(0, x_0(q))$, the $q$-digamma function is strictly negative: $\psi_q(x) < 0$. -/
theorem qDigamma_neg_of_lt_qDigammaZero {q x : ℝ} (hq : 0 < q) (hx0 : 0 < x)
    (hx : x < qDigammaZero q) : qDigamma q x < 0 := by
  simpa [qDigamma_qDigammaZero hq] using strictMonoOn_qDigamma hq hx0 (qDigammaZero_pos hq) hx

/-- On $(x_0(q), \infty)$, the $q$-digamma function is strictly positive: $\psi_q(x) > 0$. -/
theorem qDigamma_pos_of_qDigammaZero_lt {q x : ℝ} (hq : 0 < q) (hx : qDigammaZero q < x) :
    0 < qDigamma q x := by
  simpa [qDigamma_qDigammaZero hq] using
    strictMonoOn_qDigamma hq (qDigammaZero_pos hq) ((qDigammaZero_pos hq).trans hx) hx

end QDigammaZero

end Papers.arxiv_1511_07156
