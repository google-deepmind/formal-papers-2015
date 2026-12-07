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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_1511_07156.CompletelyMonotoneLemmas
public import Papers.arxiv_1511_07156.QGammaDigamma

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Main Monotonicity Theorems and $q$-Gamma / $q$-Digamma Applications

This module formalizes under standard Lean axioms the remaining main theorems, corollaries, and
remarks from Section 3 of Khaled Mehrez, *"Logarithmically completely monotontic functions related
the $q-$gamma and the $q-$digamma functions with applications"* (`arXiv:1511.07156v2`).

## Main declarations

* `Papers.arxiv_1511_07156.mehrezG`, `Papers.arxiv_1511_07156.mehrezPhi`,
  `Papers.arxiv_1511_07156.log_mehrezG_eq`,
  `Papers.arxiv_1511_07156.neg_one_pow_mul_iteratedDeriv_log_mehrezG_eq_integral`,
  `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_mehrezG`:
  the auxiliary family $g_\beta(q; x)$ and kernel $\Phi_{\beta, q}(t)$, the discrete-measure
  representation of its higher logarithmic derivatives, and logarithmic complete monotonicity on
  $(0, \infty)$ for $\beta \ge -13 \ln q / (6 (1 - q^2))$.
* `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_one_div_qDigamma`:
  logarithmic complete monotonicity of $x \mapsto 1 / \psi_q(x)$ on $(x_0(q), \infty)$ for all
  $q > 0$.
* `Papers.arxiv_1511_07156.rpow_qDigamma_mul_rpow_le`,
  `Papers.arxiv_1511_07156.rpow_qDigamma_two_le_div`,
  `Papers.arxiv_1511_07156.rpow_qDigamma_two_le_div_of_one_le`,
  `Papers.arxiv_1511_07156.not_rpow_qDigamma_two_le_div_of_unamended_domain`,
  `Papers.arxiv_1511_07156.qDigamma_cor3_counterexample_half`:
  weighted geometric-mean inequality for $\psi_q$ on $(x_0(q), \infty)$, the specialized quotient
  inequality on the sharp domain $u > 1 + (x_0(q) - 2) / a$, and counterexamples showing the
  necessity of tightening the unamended domain $u > -2 / a + 1$.
* `Papers.arxiv_1511_07156.qEulerMascheroni`, `Papers.arxiv_1511_07156.qHarmonic`,
  `Papers.arxiv_1511_07156.qDigamma_natCast_add_one`,
  `Papers.arxiv_1511_07156.qDigamma_two_mul_qDigamma_two_mul_le`,
  `Papers.arxiv_1511_07156.not_qDigamma_two_sq_mul_qDigamma_two_mul_le`,
  `Papers.arxiv_1511_07156.qDigamma_rem1_counterexample_eight`:
  the $q$-Euler–Mascheroni constant $\gamma_q$, $q$-harmonic numbers $H_{n, q}$, the identity
  $\psi_q(n + 1) = \frac{\ln q}{1 - q} \gamma_q - \ln q\, H_{n, q}$, the sharp inequality
  $\psi_q(2)\,\psi_q(2 n) \le \left(\frac{\ln q}{1 - q} \gamma_q - \ln q\, H_{n, q}\right)^2$,
  and counterexamples to the squared leading factor $\psi_q(2)^2$ when $q > \mathrm{e}^2$.
* `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero`,
  `Papers.arxiv_1511_07156.completelyMonotoneOn_qGammaReal_Ioo_qDigammaZero`,
  `Papers.arxiv_1511_07156.qGammaReal_add_one_mul_lt`,
  `Papers.arxiv_1511_07156.qGammaReal_add_one_mul_le`:
  logarithmic and ordinary complete monotonicity of $\Gamma_q$ on $(0, x_0(q))$ and the product
  inequality $\Gamma_q(x + 1) \Gamma_q(y + 1) \le \Gamma_q(x + y + 2)$ for $x, y \in (0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:1511.07156v2`), Section 3:
  - Theorem 2 and Eq. (21) (lines 461–498): `mehrezG`, `mehrezG_def`, `mehrezG_pos`,
    `log_mehrezG_eq`, `mehrezPhi`, `mehrezPhi_def`, `hasSum_mehrezPhi`, `mehrezPhi_nonneg`,
    `neg_one_pow_mul_iteratedDeriv_log_mehrezG_eq_integral`, `logCompletelyMonotoneOn_mehrezG`.
  - Theorem 3 (lines 499–502): `logCompletelyMonotoneOn_one_div_qDigamma`.
  - Corollary 3, Eqs. (23)–(24) (lines 503–519):
    `rpow_qDigamma_mul_rpow_le`, `rpow_qDigamma_two_le_div`,
    `rpow_qDigamma_two_le_div_of_one_le`,
    `not_rpow_qDigamma_two_le_div_of_unamended_domain`, `qDigamma_cor3_counterexample_half`.
  - Remark 1, Eq. (25) (lines 520–528): `qEulerMascheroni`, `qEulerMascheroni_def`, `qHarmonic`,
    `qHarmonic_def`, `qHarmonic_zero`, `qHarmonic_succ`, `qDigamma_natCast_add_one`,
    `qDigamma_two_mul_qDigamma_two_mul_le`, `not_qDigamma_two_sq_mul_qDigamma_two_mul_le`,
    `qDigamma_rem1_counterexample_eight`.
  - Theorem 4, Eq. (26) (lines 529–545):
    `logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero`,
    `completelyMonotoneOn_qGammaReal_Ioo_qDigammaZero`, `qGammaReal_add_one_mul_lt`,
    `qGammaReal_add_one_mul_le`.

## Formalization notes

* In Corollary 3, Eq. (24) (`arXiv:1511.07156v2`, lines 509–512), the argument of the
  denominator prints $a(x - 1) + 2$ for $a(u - 1) + 2$, and the stated domain $u > -2/a + 1$
  allows $a(u - 1) + 2 \in (0, x_0(q))$, where $\psi_q(a(u - 1) + 2) < 0$ and the inequality fails
  (witnessed by `qDigamma_cor3_counterexample_half` and
  `not_rpow_qDigamma_two_le_div_of_unamended_domain`). The sharp domain $u > 1 + (x_0(q) - 2) / a$
  is formalized in `rpow_qDigamma_two_le_div`.
* In Remark 1, Eq. (25) (`arXiv:1511.07156v2`, line 526), substituting $a = 2$ and $u = n$ into
  Eq. (24) yields exponent $a - 1 = 1$ on $\psi_q(2)$, giving
  $\psi_q(2)\,\psi_q(2 n) \le \left(\frac{\ln q}{1 - q}\gamma_q - \ln q\,H_{n, q}\right)^2$
  (`qDigamma_two_mul_qDigamma_two_mul_le`). The printed squared factor $\psi_q(2)^2$ fails whenever
  $\psi_q(2) > 1$ (e.g. $q = 8$, $n = 1$, witnessed by `qDigamma_rem1_counterexample_eight` and
  `not_qDigamma_two_sq_mul_qDigamma_two_mul_le`).
* In the proof of Theorem 2 (`arXiv:1511.07156v2`, lines 485 and 497), the integrand display omits
  the factor $t^{n-1}$ and the prose prints a plus sign in $1 / 2^n - 1 / ((n + 1) 2^{n - 1})$; the
  theorem statement itself is unaffected and proved directly here.
-/

public section

namespace Papers.arxiv_1511_07156

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Theorem 2: Logarithmic Complete Monotonicity of $g_\beta(q; x)$ -/

section Theorem2

/-- The auxiliary function
$g_\beta(q; x) = \frac{1}{1 + q} \left(\frac{\Gamma_{q^2}(x + 1/2)}{\Gamma_{q^2}(x + 1)}\right)^2
\exp\left(\frac{\beta (1 - q^2) q^{2 x}}{2 (1 - q^{2 x})} + \psi_q(2 x)\right)$. -/
noncomputable def mehrezG (q β x : ℝ) : ℝ :=
  (1 / (1 + q)) * (qGammaReal (q ^ 2) (x + 1 / 2) / qGammaReal (q ^ 2) (x + 1)) ^ 2 *
    Real.exp (β * (1 - q ^ 2) * q ^ (2 * x) / (2 * (1 - q ^ (2 * x))) + qDigamma q (2 * x))

/-- Definitional unfolding of `mehrezG`. -/
theorem mehrezG_def (q β x : ℝ) :
    mehrezG q β x =
      (1 / (1 + q)) * (qGammaReal (q ^ 2) (x + 1 / 2) / qGammaReal (q ^ 2) (x + 1)) ^ 2 *
        Real.exp
          (β * (1 - q ^ 2) * q ^ (2 * x) / (2 * (1 - q ^ (2 * x))) + qDigamma q (2 * x)) := by
  rw [mehrezG]

/-- Strict positivity $g_\beta(q; x) > 0$ for all $q > 0$, $\beta \in \mathbb{R}$, and $x > 0$. -/
theorem mehrezG_pos {q β x : ℝ} (hq0 : 0 < q) (hx : 0 < x) : 0 < mehrezG q β x := by
  rw [mehrezG_def]
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have h1q : 0 < 1 / (1 + q) := one_div_pos.mpr (by linarith)
  have hnum : 0 < qGammaReal (q ^ 2) (x + 1 / 2) := qGammaReal_pos hq2 (by linarith)
  have hden : 0 < qGammaReal (q ^ 2) (x + 1) := qGammaReal_pos hq2 (by linarith)
  have hsq : 0 < (qGammaReal (q ^ 2) (x + 1 / 2) / qGammaReal (q ^ 2) (x + 1)) ^ 2 :=
    sq_pos_of_pos (div_pos hnum hden)
  exact mul_pos (mul_pos h1q hsq) (Real.exp_pos _)

/-- Logarithmic expansion of $g_\beta(q; x)$ for $0 < q < 1$ and $x > 0$, eliminating $\psi_q(2x)$
via the $q$-Legendre duplication formula. -/
theorem log_mehrezG_eq {q β x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Real.log (mehrezG q β x) =
      2 * Real.log (qGammaReal (q ^ 2) (x + 1 / 2)) -
        2 * Real.log (qGammaReal (q ^ 2) (x + 1)) +
        (1 / 2) * qDigamma (q ^ 2) x +
        (1 / 2) * qDigamma (q ^ 2) (x + 1 / 2) +
        β * (1 - q ^ 2) * (q ^ 2) ^ x / (2 * (1 - (q ^ 2) ^ x)) := by
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have h1q : 0 < 1 + q := by linarith
  have hinv : 0 < 1 / (1 + q) := one_div_pos.mpr h1q
  have hnum : 0 < qGammaReal (q ^ 2) (x + 1 / 2) := qGammaReal_pos hq2 (by linarith)
  have hden : 0 < qGammaReal (q ^ 2) (x + 1) := qGammaReal_pos hq2 (by linarith)
  have hrat : 0 < qGammaReal (q ^ 2) (x + 1 / 2) / qGammaReal (q ^ 2) (x + 1) :=
    div_pos hnum hden
  have hsq : 0 < (qGammaReal (q ^ 2) (x + 1 / 2) / qGammaReal (q ^ 2) (x + 1)) ^ 2 :=
    sq_pos_of_pos hrat
  have hq2x : q ^ (2 * x) = (q ^ 2) ^ x := by
    rw [← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le]
    norm_num
  rw [mehrezG_def, Real.log_mul (mul_pos hinv hsq).ne' (Real.exp_pos _).ne',
    Real.log_mul hinv.ne' hsq.ne', Real.log_exp, one_div, Real.log_inv,
    Real.log_pow, Real.log_div hnum.ne' hden.ne', qDigamma_two_mul hq0 hq1 hx, hq2x]
  push_cast
  ring

/-- The exponential kernel
$\Phi_{\beta, q}(t) = \left(\frac{-\beta (1 - q^2)}{2 \ln q} - 1\right) t \mathrm{e}^t +
(4 - t) \mathrm{e}^{t / 2} + \frac{\beta (1 - q^2)}{2 \ln q} t - 4$
governing the sign of $(-1)^n (\ln g_\beta(q; x))^{(n)}$. -/
noncomputable def mehrezPhi (q β t : ℝ) : ℝ :=
  (-β * (1 - q ^ 2) / (2 * Real.log q) - 1) * t * Real.exp t +
    (4 - t) * Real.exp (t / 2) + (β * (1 - q ^ 2) / (2 * Real.log q)) * t - 4

/-- Definitional unfolding of `mehrezPhi`. -/
theorem mehrezPhi_def (q β t : ℝ) :
    mehrezPhi q β t =
      (-β * (1 - q ^ 2) / (2 * Real.log q) - 1) * t * Real.exp t +
        (4 - t) * Real.exp (t / 2) + (β * (1 - q ^ 2) / (2 * Real.log q)) * t - 4 := by
  rw [mehrezPhi]

private lemma hasSum_exp_real (u : ℝ) :
    HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
  simpa [Real.exp_eq_exp_ℝ] using h

/-- Power-series expansion of `mehrezPhi q β t` around $t = 0$. -/
theorem hasSum_mehrezPhi (q β t : ℝ) :
    HasSum
      (fun m : ℕ ↦
        (t ^ (m + 2) / ((m + 1).factorial : ℝ)) *
          ((-β * (1 - q ^ 2) / (2 * Real.log q)) -
            (1 + 1 / (2 : ℝ) ^ (m + 1) - 1 / (((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m))))
      (mehrezPhi q β t) := by
  set C : ℝ := -β * (1 - q ^ 2) / (2 * Real.log q)
  have h1 : HasSum (fun m : ℕ ↦ t ^ (m + 1) / ((m + 1).factorial : ℝ)) (Real.exp t - 1) := by
    have hs := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ t ^ n / (n.factorial : ℝ))).mpr
      (hasSum_exp_real t)
    simpa [Finset.sum_range_one] using hs
  have h1' : HasSum (fun m : ℕ ↦ ((C - 1) * t) * (t ^ (m + 1) / ((m + 1).factorial : ℝ)))
      (((C - 1) * t) * (Real.exp t - 1)) :=
    h1.mul_left ((C - 1) * t)
  have h2 : HasSum (fun m : ℕ ↦ (t / 2) ^ (m + 2) / ((m + 2).factorial : ℝ))
      (Real.exp (t / 2) - (1 + t / 2)) := by
    have hs := (hasSum_nat_add_iff' 2 (f := fun n : ℕ ↦ (t / 2) ^ n / (n.factorial : ℝ))).mpr
      (hasSum_exp_real (t / 2))
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using hs
  have h2' : HasSum (fun m : ℕ ↦ (4 : ℝ) * ((t / 2) ^ (m + 2) / ((m + 2).factorial : ℝ)))
      ((4 : ℝ) * (Real.exp (t / 2) - (1 + t / 2))) :=
    h2.mul_left 4
  have h3 : HasSum (fun m : ℕ ↦ (t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ))
      (Real.exp (t / 2) - 1) := by
    have hs := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (t / 2) ^ n / (n.factorial : ℝ))).mpr
      (hasSum_exp_real (t / 2))
    simpa [Finset.sum_range_one] using hs
  have h3' : HasSum (fun m : ℕ ↦ (-t) * ((t / 2) ^ (m + 1) / ((m + 1).factorial : ℝ)))
      ((-t) * (Real.exp (t / 2) - 1)) :=
    h3.mul_left (-t)
  have hsum := (h1'.add h2').add h3'
  have hrhs :
      ((C - 1) * t) * (Real.exp t - 1) + (4 : ℝ) * (Real.exp (t / 2) - (1 + t / 2)) +
          (-t) * (Real.exp (t / 2) - 1) =
        mehrezPhi q β t := by
    rw [mehrezPhi_def]
    dsimp only [C]
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hfac_ne : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hfac2 : (((m + 2).factorial : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
    rw [show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  rw [hfac2, div_pow, div_pow, pow_succ (2 : ℝ) m, pow_succ (2 : ℝ) (m + 1),
    pow_succ t (m + 1), pow_succ (2 : ℝ) m]
  field_simp [hfac_ne, hm2_ne, h2m_ne]
  ring

private lemma mehrezPhi_coeff_le (m : ℕ) :
    1 + 1 / (2 : ℝ) ^ (m + 1) - 1 / (((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m) ≤ 13 / 12 := by
  match m with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | k + 3 =>
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
      have hk : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (k + 4) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      norm_num at hk ⊢
      exact hk
    have hdiv : 1 / (2 : ℝ) ^ (k + 4) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hpow
    have hsub_nn : 0 ≤ 1 / (((k + 3 + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 3)) := by positivity
    linarith

/-- Nonnegativity $\Phi_{\beta, q}(t) \ge 0$ for all $t \ge 0$ whenever $0 < q < 1$ and
$\beta \ge -13 \ln q / (6 (1 - q^2))$. -/
theorem mehrezPhi_nonneg {q β t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : -13 * Real.log q / (6 * (1 - q ^ 2)) ≤ β) (ht : 0 ≤ t) :
    0 ≤ mehrezPhi q β t := by
  have h1q2 : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 two_ne_zero)
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hC : (13 : ℝ) / 12 ≤ -β * (1 - q ^ 2) / (2 * Real.log q) := by
    have hneg_log : 0 < -2 * Real.log q := by linarith
    have hmul := mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ 6 * (1 - q ^ 2))
    have hsimp : -13 * Real.log q / (6 * (1 - q ^ 2)) * (6 * (1 - q ^ 2)) = -13 * Real.log q :=
      div_mul_cancel₀ _ (by positivity)
    rw [hsimp] at hmul
    rw [show -β * (1 - q ^ 2) / (2 * Real.log q) = β * (1 - q ^ 2) / (-2 * Real.log q) by ring,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) hneg_log]
    linarith
  have hsum := hasSum_mehrezPhi q β t
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0 := hasSum_zero
  refine hasSum_le (fun m ↦ ?_) hzero hsum
  have hcoeff : 0 ≤ (-β * (1 - q ^ 2) / (2 * Real.log q)) -
      (1 + 1 / (2 : ℝ) ^ (m + 1) - 1 / (((m + 2 : ℕ) : ℝ) * (2 : ℝ) ^ m)) :=
    sub_nonneg.mpr ((mehrezPhi_coeff_le m).trans hC)
  exact mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity)) hcoeff

private lemma log_mehrezG_eq_qDigamma_combo {q β x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    Real.log (mehrezG q β x) =
      2 * Real.log (qGammaReal (q ^ 2) (x + 1 / 2)) -
        2 * Real.log (qGammaReal (q ^ 2) (x + 1)) +
        ((1 - (-β * (1 - q ^ 2) / (2 * Real.log q))) / 2) * qDigamma (q ^ 2) x +
        (1 / 2) * qDigamma (q ^ 2) (x + 1 / 2) +
        ((-β * (1 - q ^ 2) / (2 * Real.log q)) / 2) * qDigamma (q ^ 2) (x + 1) := by
  have hq2_0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hq2_1 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
  have hlogq_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hlogq2 : Real.log (q ^ 2) = 2 * Real.log q := by simp [Real.log_pow]
  have hrec := qDigamma_add_one_sub hq2_0 hq2_1.ne hx
  rw [hlogq2] at hrec
  have hfrac : (q ^ 2) ^ x / (1 - (q ^ 2) ^ x) =
      -(qDigamma (q ^ 2) (x + 1) - qDigamma (q ^ 2) x) / (2 * Real.log q) := by
    rw [eq_div_iff (by positivity : 2 * Real.log q ≠ 0)]
    linarith
  have h1q2x_ne : 1 - (q ^ 2) ^ x ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one hq2_0.le hq2_1 hx)).ne'
  rw [log_mehrezG_eq hq0 hq1 hx,
    show β * (1 - q ^ 2) * (q ^ 2) ^ x / (2 * (1 - (q ^ 2) ^ x)) =
      (β * (1 - q ^ 2) / 2) * ((q ^ 2) ^ x / (1 - (q ^ 2) ^ x)) by
        field_simp [h1q2x_ne], hfrac]
  field_simp [hlogq_ne]
  ring

private lemma contDiffOn_log_mehrezG {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContDiffOn ℝ ∞ (fun t ↦ Real.log (mehrezG q β t)) (Set.Ioi 0) := by
  have hq2_0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hshift : ∀ c : ℝ, 0 ≤ c → MapsTo (fun t : ℝ ↦ t + c) (Set.Ioi 0) (Set.Ioi 0) :=
    fun c hc t (ht : 0 < t) ↦ show 0 < t + c by linarith
  have hlg_half : ContDiffOn ℝ ∞ (fun t ↦ Real.log (qGammaReal (q ^ 2) (t + 1 / 2)))
      (Set.Ioi 0) :=
    (contDiffOn_log_qGammaReal hq2_0).comp (contDiffOn_id.add contDiffOn_const)
      (hshift (1 / 2) (by norm_num))
  have hlg_one : ContDiffOn ℝ ∞ (fun t ↦ Real.log (qGammaReal (q ^ 2) (t + 1))) (Set.Ioi 0) :=
    (contDiffOn_log_qGammaReal hq2_0).comp (contDiffOn_id.add contDiffOn_const)
      (hshift 1 zero_le_one)
  have hpsi_0 : ContDiffOn ℝ ∞ (qDigamma (q ^ 2)) (Set.Ioi 0) := contDiffOn_qDigamma hq2_0
  have hpsi_half : ContDiffOn ℝ ∞ (fun t ↦ qDigamma (q ^ 2) (t + 1 / 2)) (Set.Ioi 0) :=
    (contDiffOn_qDigamma hq2_0).comp (contDiffOn_id.add contDiffOn_const)
      (hshift (1 / 2) (by norm_num))
  have hpsi_one : ContDiffOn ℝ ∞ (fun t ↦ qDigamma (q ^ 2) (t + 1)) (Set.Ioi 0) :=
    (contDiffOn_qDigamma hq2_0).comp (contDiffOn_id.add contDiffOn_const)
      (hshift 1 zero_le_one)
  set C : ℝ := -β * (1 - q ^ 2) / (2 * Real.log q)
  have hcomb : ContDiffOn ℝ ∞
      (fun t ↦
        2 * Real.log (qGammaReal (q ^ 2) (t + 1 / 2)) -
          2 * Real.log (qGammaReal (q ^ 2) (t + 1)) +
          ((1 - C) / 2) * qDigamma (q ^ 2) t +
          (1 / 2) * qDigamma (q ^ 2) (t + 1 / 2) +
          (C / 2) * qDigamma (q ^ 2) (t + 1))
      (Set.Ioi 0) :=
    ((((contDiffOn_const.mul hlg_half).sub (contDiffOn_const.mul hlg_one)).add
      (contDiffOn_const.mul hpsi_0)).add (contDiffOn_const.mul hpsi_half)).add
      (contDiffOn_const.mul hpsi_one)
  exact hcomb.congr fun t ht ↦ log_mehrezG_eq_qDigamma_combo hq0 hq1 ht

private lemma iteratedDeriv_log_mehrezG_eq {q β x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    (hx : 0 < x) :
    iteratedDeriv (m + 1) (fun t ↦ Real.log (mehrezG q β t)) x =
      2 * (iteratedDeriv m (qDigamma (q ^ 2)) (x + 1 / 2) -
          iteratedDeriv m (qDigamma (q ^ 2)) (x + 1)) +
        ((1 - (-β * (1 - q ^ 2) / (2 * Real.log q))) / 2) *
          iteratedDeriv (m + 1) (qDigamma (q ^ 2)) x +
        (1 / 2) * iteratedDeriv (m + 1) (qDigamma (q ^ 2)) (x + 1 / 2) +
        ((-β * (1 - q ^ 2) / (2 * Real.log q)) / 2) *
          iteratedDeriv (m + 1) (qDigamma (q ^ 2)) (x + 1) := by
  have hq2_0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  set C : ℝ := -β * (1 - q ^ 2) / (2 * Real.log q)
  have hshift : ∀ c : ℝ, 0 ≤ c → MapsTo (fun t : ℝ ↦ t + c) (Set.Ioi 0) (Set.Ioi 0) :=
    fun c hc t (ht : 0 < t) ↦ show 0 < t + c by linarith
  let f1 : ℝ → ℝ := fun t ↦ 2 * Real.log (qGammaReal (q ^ 2) (t + 1 / 2))
  let f2 : ℝ → ℝ := fun t ↦ 2 * Real.log (qGammaReal (q ^ 2) (t + 1))
  let f3 : ℝ → ℝ := fun t ↦ ((1 - C) / 2) * qDigamma (q ^ 2) t
  let f4 : ℝ → ℝ := fun t ↦ (1 / 2) * qDigamma (q ^ 2) (t + 1 / 2)
  let f5 : ℝ → ℝ := fun t ↦ (C / 2) * qDigamma (q ^ 2) (t + 1)
  have hcd1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f1 x :=
    ((contDiffOn_const.mul ((contDiffOn_log_qGammaReal hq2_0).comp
      (contDiffOn_id.add contDiffOn_const) (hshift (1 / 2) (by norm_num)))).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hcd2 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f2 x :=
    ((contDiffOn_const.mul ((contDiffOn_log_qGammaReal hq2_0).comp
      (contDiffOn_id.add contDiffOn_const) (hshift 1 zero_le_one))).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hcd3 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f3 x :=
    ((contDiffOn_const.mul (contDiffOn_qDigamma hq2_0)).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hcd4 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f4 x :=
    ((contDiffOn_const.mul ((contDiffOn_qDigamma hq2_0).comp
      (contDiffOn_id.add contDiffOn_const) (hshift (1 / 2) (by norm_num)))).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hcd5 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f5 x :=
    ((contDiffOn_const.mul ((contDiffOn_qDigamma hq2_0).comp
      (contDiffOn_id.add contDiffOn_const) (hshift 1 zero_le_one))).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hev : (fun t ↦ Real.log (mehrezG q β t)) =ᶠ[𝓝 x] (f1 - f2 + f3 + f4 + f5) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact log_mehrezG_eq_qDigamma_combo hq0 hq1 ht
  rw [hev.iteratedDeriv_eq (m + 1),
    iteratedDeriv_add (f := f1 - f2 + f3 + f4) (g := f5) (((hcd1.sub hcd2).add hcd3).add hcd4) hcd5,
    iteratedDeriv_add (f := f1 - f2 + f3) (g := f4) ((hcd1.sub hcd2).add hcd3) hcd4,
    iteratedDeriv_add (f := f1 - f2) (g := f3) (hcd1.sub hcd2) hcd3,
    iteratedDeriv_sub (f := f1) (g := f2) hcd1 hcd2]
  dsimp only [f1, f2, f3, f4, f5]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_add_const (m + 1) (fun t ↦ Real.log (qGammaReal (q ^ 2) t)),
    iteratedDeriv_comp_add_const (m + 1) (fun t ↦ Real.log (qGammaReal (q ^ 2) t)),
    iteratedDeriv_comp_add_const (m + 1) (qDigamma (q ^ 2)),
    iteratedDeriv_comp_add_const (m + 1) (qDigamma (q ^ 2))]
  dsimp only
  rw [iteratedDeriv_succ_log_qGammaReal hq2_0 m (by linarith : 0 < x + 1 / 2),
    iteratedDeriv_succ_log_qGammaReal hq2_0 m (by linarith : 0 < x + 1)]
  ring

private lemma neg_one_pow_mul_sub_iteratedDeriv_qDigamma_eq_integral {p x : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (m : ℕ) (hx : 0 < x) :
    (-1 : ℝ) ^ (m + 1) *
        (iteratedDeriv m (qDigamma p) (x + 1 / 2) - iteratedDeriv m (qDigamma p) (x + 1)) =
      (∫ t in Set.Ioi 0,
          t ^ m * Real.exp (-(x + 1 / 2) * t) / (1 - Real.exp (-t)) ∂(qDiscreteMeasure p)) -
        (∫ t in Set.Ioi 0,
          t ^ m * Real.exp (-(x + 1) * t) / (1 - Real.exp (-t)) ∂(qDiscreteMeasure p)) := by
  rcases m with _ | k
  · simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rw [qDigamma_eq_integral_qDiscreteMeasure hp0 hp1 (by linarith : 0 < x + 1 / 2),
      qDigamma_eq_integral_qDiscreteMeasure hp0 hp1 (by linarith : 0 < x + 1)]
    ring
  · rw [mul_sub,
      neg_one_pow_mul_iteratedDeriv_qDigamma_eq_integral_qDiscreteMeasure hp0 hp1
        (Nat.succ_le_succ k.zero_le) (by linarith : 0 < x + 1 / 2),
      neg_one_pow_mul_iteratedDeriv_qDigamma_eq_integral_qDiscreteMeasure hp0 hp1
        (Nat.succ_le_succ k.zero_le) (by linarith : 0 < x + 1)]

/-- Discrete-measure Laplace representation of $(-1)^n (\ln g_\beta(q; x))^{(n)}$ for $0 < q < 1$,
$n \ge 1$, and $x > 0$:
$$(-1)^n (\ln g_\beta(q; x))^{(n)} = \frac{1}{2} \int_0^\infty
\frac{t^{n - 1} \mathrm{e}^{-x t}}{\mathrm{e}^t - 1} \Phi_{\beta, q}(t)\,d\gamma_{q^2}(t).$$ -/
theorem neg_one_pow_mul_iteratedDeriv_log_mehrezG_eq_integral {q β x : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {n : ℕ} (hn : 1 ≤ n) (hx : 0 < x) :
    (-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ Real.log (mehrezG q β t)) x =
      (1 / 2) *
        ∫ t in Set.Ioi 0,
          (t ^ (n - 1) * Real.exp (-x * t) / (Real.exp t - 1)) * mehrezPhi q β t
          ∂(qDiscreteMeasure (q ^ 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  set p : ℝ := q ^ 2
  have hp0 : 0 < p := sq_pos_of_pos hq0
  have hp1 : p < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
  set C : ℝ := -β * (1 - q ^ 2) / (2 * Real.log q)
  set μ : Measure ℝ := qDiscreteMeasure p
  have hx_half : 0 < x + 1 / 2 := by linarith
  have hx_one : 0 < x + 1 := by linarith
  let f1 : ℝ → ℝ := fun t ↦ t ^ m * Real.exp (-(x + 1 / 2) * t) / (1 - Real.exp (-t))
  let f2 : ℝ → ℝ := fun t ↦ t ^ m * Real.exp (-(x + 1) * t) / (1 - Real.exp (-t))
  let f3 : ℝ → ℝ := fun t ↦ t ^ (m + 1) * Real.exp (-x * t) / (1 - Real.exp (-t))
  let f4 : ℝ → ℝ := fun t ↦ t ^ (m + 1) * Real.exp (-(x + 1 / 2) * t) / (1 - Real.exp (-t))
  let f5 : ℝ → ℝ := fun t ↦ t ^ (m + 1) * Real.exp (-(x + 1) * t) / (1 - Real.exp (-t))
  have hi1 : IntegrableOn f1 (Set.Ioi 0) μ :=
    integrableOn_pow_mul_exp_div_one_sub_exp_qDiscreteMeasure hp0 hp1 m hx_half
  have hi2 : IntegrableOn f2 (Set.Ioi 0) μ :=
    integrableOn_pow_mul_exp_div_one_sub_exp_qDiscreteMeasure hp0 hp1 m hx_one
  have hi3 : IntegrableOn f3 (Set.Ioi 0) μ :=
    integrableOn_pow_mul_exp_div_one_sub_exp_qDiscreteMeasure hp0 hp1 (m + 1) hx
  have hi4 : IntegrableOn f4 (Set.Ioi 0) μ :=
    integrableOn_pow_mul_exp_div_one_sub_exp_qDiscreteMeasure hp0 hp1 (m + 1) hx_half
  have hi5 : IntegrableOn f5 (Set.Ioi 0) μ :=
    integrableOn_pow_mul_exp_div_one_sub_exp_qDiscreteMeasure hp0 hp1 (m + 1) hx_one
  have hneg_step (y : ℝ) (hy : 0 < y) :
      (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (qDigamma p) y =
        -∫ t in Set.Ioi 0, t ^ (m + 1) * Real.exp (-y * t) / (1 - Real.exp (-t)) ∂μ := by
    have h := neg_one_pow_mul_iteratedDeriv_qDigamma_eq_integral_qDiscreteMeasure hp0 hp1
      (Nat.succ_le_succ m.zero_le) hy
    rw [pow_succ] at h
    linarith
  have hdiff := neg_one_pow_mul_sub_iteratedDeriv_qDigamma_eq_integral hp0 hp1 m hx
  have hlhs :
      (-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (fun t ↦ Real.log (mehrezG q β t)) x =
        2 * ((∫ t in Set.Ioi 0, f1 t ∂μ) - (∫ t in Set.Ioi 0, f2 t ∂μ)) +
        ((C - 1) / 2) * (∫ t in Set.Ioi 0, f3 t ∂μ) -
        (1 / 2) * (∫ t in Set.Ioi 0, f4 t ∂μ) -
        (C / 2) * (∫ t in Set.Ioi 0, f5 t ∂μ) := by
    rw [iteratedDeriv_log_mehrezG_eq hq0 hq1 m hx]
    have hsplit :
        (-1 : ℝ) ^ (m + 1) *
            (2 * (iteratedDeriv m (qDigamma p) (x + 1 / 2) -
                iteratedDeriv m (qDigamma p) (x + 1)) +
              ((1 - C) / 2) * iteratedDeriv (m + 1) (qDigamma p) x +
              (1 / 2) * iteratedDeriv (m + 1) (qDigamma p) (x + 1 / 2) +
              (C / 2) * iteratedDeriv (m + 1) (qDigamma p) (x + 1)) =
          2 * ((-1 : ℝ) ^ (m + 1) *
              (iteratedDeriv m (qDigamma p) (x + 1 / 2) -
                iteratedDeriv m (qDigamma p) (x + 1))) +
            ((1 - C) / 2) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (qDigamma p) x) +
            (1 / 2) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (qDigamma p) (x + 1 / 2)) +
            (C / 2) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv (m + 1) (qDigamma p) (x + 1)) := by
      ring
    rw [hsplit, hdiff, hneg_step x hx, hneg_step (x + 1 / 2) hx_half, hneg_step (x + 1) hx_one]
    dsimp only [f1, f2, f3, f4, f5]
    ring
  rw [hlhs]
  have hcomb :
      2 * ((∫ t in Set.Ioi 0, f1 t ∂μ) - (∫ t in Set.Ioi 0, f2 t ∂μ)) +
        ((C - 1) / 2) * (∫ t in Set.Ioi 0, f3 t ∂μ) -
        (1 / 2) * (∫ t in Set.Ioi 0, f4 t ∂μ) -
        (C / 2) * (∫ t in Set.Ioi 0, f5 t ∂μ) =
        ∫ t in Set.Ioi 0,
          (2 * (f1 t - f2 t) + ((C - 1) / 2) * f3 t - (1 / 2) * f4 t - (C / 2) * f5 t) ∂μ := by
    have h12 : (∫ t in Set.Ioi 0, f1 t ∂μ) - (∫ t in Set.Ioi 0, f2 t ∂μ) =
        ∫ t in Set.Ioi 0, (f1 t - f2 t) ∂μ := (integral_sub hi1 hi2).symm
    have hi12 : IntegrableOn (fun t ↦ 2 * (f1 t - f2 t)) (Set.Ioi 0) μ :=
      (hi1.sub hi2).const_mul 2
    have hi3' : IntegrableOn (fun t ↦ ((C - 1) / 2) * f3 t) (Set.Ioi 0) μ :=
      hi3.const_mul ((C - 1) / 2)
    have hi4' : IntegrableOn (fun t ↦ (1 / 2) * f4 t) (Set.Ioi 0) μ := hi4.const_mul (1 / 2)
    have hi5' : IntegrableOn (fun t ↦ (C / 2) * f5 t) (Set.Ioi 0) μ := hi5.const_mul (C / 2)
    have ha1 := integral_add hi12 hi3'
    have hs1 := integral_sub (hi12.add hi3') hi4'
    have hs2 := integral_sub ((hi12.add hi3').sub hi4') hi5'
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 hs1 hs2
    rw [h12, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← ha1, ← hs1, ← hs2]
  rw [hcomb, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  dsimp only [f1, f2, f3, f4, f5]
  have hden1 : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have hden2 : Real.exp t - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  have hexp_half : Real.exp (-(x + 1 / 2) * t) = Real.exp (-x * t) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_one : Real.exp (-(x + 1) * t) = Real.exp (-x * t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_t_mul_neg : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_t_mul_nhalf : Real.exp t * Real.exp (-(t / 2)) = Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden_rel : (1 - Real.exp (-t)) * Real.exp t = Real.exp t - 1 := by
    rw [sub_mul, one_mul, mul_comm (Real.exp (-t)), hexp_t_mul_neg]
  rw [mehrezPhi_def, hexp_half, hexp_one, pow_succ t m]
  dsimp only [C]
  have hcross : ∀ a b : ℝ,
      a / (1 - Real.exp (-t)) = b / (Real.exp t - 1) ↔ a * Real.exp t = b := by
    intro a b
    rw [div_eq_div_iff hden1 hden2, ← hden_rel]
    constructor
    · intro h
      have h' : (a * Real.exp t - b) * (1 - Real.exp (-t)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hden1)
    · intro h; rw [← h]; ring
  have hstep1 :
      2 * (t ^ m * (Real.exp (-x * t) * Real.exp (-(t / 2))) / (1 - Real.exp (-t)) -
          t ^ m * (Real.exp (-x * t) * Real.exp (-t)) / (1 - Real.exp (-t))) +
        ((-β * (1 - q ^ 2) / (2 * Real.log q) - 1) / 2) *
          (t ^ m * t * Real.exp (-x * t) / (1 - Real.exp (-t))) -
        (1 / 2) * (t ^ m * t * (Real.exp (-x * t) * Real.exp (-(t / 2))) / (1 - Real.exp (-t))) -
        (-β * (1 - q ^ 2) / (2 * Real.log q) / 2) *
          (t ^ m * t * (Real.exp (-x * t) * Real.exp (-t)) / (1 - Real.exp (-t))) =
        (2 * (t ^ m * (Real.exp (-x * t) * Real.exp (-(t / 2))) -
            t ^ m * (Real.exp (-x * t) * Real.exp (-t))) +
          ((-β * (1 - q ^ 2) / (2 * Real.log q) - 1) / 2) * (t ^ m * t * Real.exp (-x * t)) -
          (1 / 2) * (t ^ m * t * (Real.exp (-x * t) * Real.exp (-(t / 2)))) -
          (-β * (1 - q ^ 2) / (2 * Real.log q) / 2) *
            (t ^ m * t * (Real.exp (-x * t) * Real.exp (-t)))) / (1 - Real.exp (-t)) := by
    ring
  have hstep2 :
      (1 / 2) * ((t ^ m * Real.exp (-x * t) / (Real.exp t - 1)) *
        ((-β * (1 - q ^ 2) / (2 * Real.log q) - 1) * t * Real.exp t +
          (4 - t) * Real.exp (t / 2) + β * (1 - q ^ 2) / (2 * Real.log q) * t - 4)) =
      ((1 / 2) * (t ^ m * Real.exp (-x * t)) *
        ((-β * (1 - q ^ 2) / (2 * Real.log q) - 1) * t * Real.exp t +
          (4 - t) * Real.exp (t / 2) + β * (1 - q ^ 2) / (2 * Real.log q) * t - 4)) /
        (Real.exp t - 1) := by
    ring
  rw [hstep1, hstep2, hcross]
  linear_combination
    (2 * t ^ m * Real.exp (-x * t) - (1 / 2) * t ^ m * t * Real.exp (-x * t)) * hexp_t_mul_nhalf +
    (-2 * t ^ m * Real.exp (-x * t) -
      (-β * (1 - q ^ 2) / (2 * Real.log q) / 2) * t ^ m * t * Real.exp (-x * t)) *
        hexp_t_mul_neg

/-- For $0 < q < 1$ and $\beta \ge -13 \ln q / (6 (1 - q^2))$, the function
$x \mapsto g_\beta(q; x)$ is logarithmically completely monotonic on $(0, \infty)$. -/
theorem logCompletelyMonotoneOn_mehrezG {q β : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hβ : -13 * Real.log q / (6 * (1 - q ^ 2)) ≤ β) :
    LogCompletelyMonotoneOn (mehrezG q β) (Set.Ioi 0) := by
  refine LogCompletelyMonotoneOn.of_contDiffOn_log isOpen_Ioi
    (fun x hx ↦ mehrezG_pos hq0 hx) (contDiffOn_log_mehrezG hq0 hq1) fun n hn x hx ↦ ?_
  rw [neg_one_pow_mul_iteratedDeriv_log_mehrezG_eq_integral hq0 hq1 hn hx]
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  have hden : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hphi : 0 ≤ mehrezPhi q β t := mehrezPhi_nonneg hq0 hq1 hβ ht.le
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg ht.le _) (Real.exp_nonneg _)) hden.le) hphi

end Theorem2

/-! ### Theorem 3: Logarithmic Complete Monotonicity of $1 / \psi_q$ on $(x_0(q), \infty)$ -/

section Theorem3

/-- For every $q > 0$, the reciprocal $q$-digamma function $x \mapsto 1 / \psi_q(x)$ is
logarithmically completely monotonic on $(x_0(q), \infty)$. -/
theorem logCompletelyMonotoneOn_one_div_qDigamma {q : ℝ} (hq : 0 < q) :
    LogCompletelyMonotoneOn (fun x ↦ 1 / qDigamma q x) (Set.Ioi (qDigammaZero q)) := by
  have hsub : Set.Ioi (qDigammaZero q) ⊆ Set.Ioi (0 : ℝ) :=
    Set.Ioi_subset_Ioi (qDigammaZero_pos hq).le
  have hcm0 : TauCeti.CompletelyMonotoneOn (deriv (qDigamma q)) (Set.Ioi 0) :=
    completelyMonotoneOn_Ioi_iff_isCompletelyMonotoneOnIoi.mpr
      (isCompletelyMonotoneOnIoi_deriv_qDigamma hq)
  have hcm : TauCeti.CompletelyMonotoneOn (deriv (qDigamma q)) (Set.Ioi (qDigammaZero q)) := by
    rw [completelyMonotoneOn_open_iff isOpen_Ioi] at hcm0 ⊢
    exact ⟨hcm0.1.mono hsub, fun n x hx ↦ hcm0.2 n x (hsub hx)⟩
  refine logCompletelyMonotoneOn_one_div_of_completelyMonotoneOn_deriv isOpen_Ioi
    (fun _ hx ↦ qDigamma_pos_of_qDigammaZero_lt hq hx) ?_ hcm
  exact ((contDiffOn_qDigamma hq).differentiableOn (by simp)).mono hsub

end Theorem3

/-! ### Corollary 3: Weighted Geometric-Mean and Quotient Inequalities for $\psi_q$ -/

section Corollary3

/-- Weighted geometric-mean inequality for $\psi_q$ on $(x_0(q), \infty)$: for all $q > 0$,
$a > 1$, and $x, y > x_0(q)$,
$\psi_q(x)^{1 / a} \psi_q(y)^{1 - 1 / a} \le \psi_q(x / a + (1 - 1 / a) y)$. -/
theorem rpow_qDigamma_mul_rpow_le {q a x y : ℝ} (hq : 0 < q) (ha : 1 < a)
    (hx : qDigammaZero q < x) (hy : qDigammaZero q < y) :
    qDigamma q x ^ (1 / a) * qDigamma q y ^ (1 - 1 / a) ≤
      qDigamma q (x / a + (1 - 1 / a) * y) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlam : 1 / a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(one_div_pos.mpr ha0).le, (div_le_one ha0).mpr ha.le⟩
  have hlc := (logCompletelyMonotoneOn_one_div_qDigamma hq).rpow_mul_rpow_ge
    isOpen_Ioi (convex_Ioi _) hx hy hlam
  have hcomb : (1 / a) * x + (1 - 1 / a) * y = x / a + (1 - 1 / a) * y := by ring
  rw [hcomb] at hlc
  have hmem : qDigammaZero q < x / a + (1 - 1 / a) * y := by
    have h1 : 0 < 1 / a := one_div_pos.mpr ha0
    have h2 : 0 < 1 - 1 / a := sub_pos.mpr ((div_lt_one ha0).mpr ha)
    have hmul1 : (1 / a) * qDigammaZero q < (1 / a) * x := mul_lt_mul_of_pos_left hx h1
    have hmul2 : (1 - 1 / a) * qDigammaZero q < (1 - 1 / a) * y := mul_lt_mul_of_pos_left hy h2
    linarith
  have hpx : 0 < qDigamma q x := qDigamma_pos_of_qDigammaZero_lt hq hx
  have hpy : 0 < qDigamma q y := qDigamma_pos_of_qDigammaZero_lt hq hy
  have hpm : 0 < qDigamma q (x / a + (1 - 1 / a) * y) := qDigamma_pos_of_qDigammaZero_lt hq hmem
  have hprod_pos : 0 < qDigamma q x ^ (1 / a) * qDigamma q y ^ (1 - 1 / a) :=
    mul_pos (Real.rpow_pos_of_pos hpx _) (Real.rpow_pos_of_pos hpy _)
  simp only [one_div] at hlc hpm hprod_pos ⊢
  rw [Real.inv_rpow hpx.le, Real.inv_rpow hpy.le, ← mul_inv] at hlc
  exact (inv_le_inv₀ hpm hprod_pos).mp hlc

/-- Sharp quotient inequality for $\psi_q$: for all $q > 0$, $a > 1$, and
$u > 1 + (x_0(q) - 2) / a$,
$\psi_q(2)^{a - 1} \le \psi_q(u + 1)^a / \psi_q(a (u - 1) + 2)$. -/
theorem rpow_qDigamma_two_le_div {q a u : ℝ} (hq : 0 < q) (ha : 1 < a)
    (hu : 1 + (qDigammaZero q - 2) / a < u) :
    qDigamma q 2 ^ (a - 1) ≤ qDigamma q (u + 1) ^ a / qDigamma q (a * (u - 1) + 2) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hx : qDigammaZero q < a * (u - 1) + 2 := by
    have h1 : (qDigammaZero q - 2) / a < u - 1 := by linarith
    have h2 := (div_lt_iff₀ ha0).mp h1
    linarith
  have hy : qDigammaZero q < 2 := qDigammaZero_lt_two hq
  have hbase := rpow_qDigamma_mul_rpow_le hq ha hx hy
  have harg : (a * (u - 1) + 2) / a + (1 - 1 / a) * 2 = u + 1 := by
    field_simp [ha0.ne']
    ring
  rw [harg] at hbase
  have hpx : 0 < qDigamma q (a * (u - 1) + 2) := qDigamma_pos_of_qDigammaZero_lt hq hx
  have hpy : 0 < qDigamma q 2 := qDigamma_two_pos hq
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hpx.le _) (Real.rpow_nonneg hpy.le _)) hbase ha0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hpx.le _) (Real.rpow_nonneg hpy.le _),
    ← Real.rpow_mul hpx.le, ← Real.rpow_mul hpy.le, one_div_mul_cancel ha0.ne',
    Real.rpow_one, show (1 - 1 / a) * a = a - 1 by field_simp [ha0.ne']] at hpow
  rw [le_div_iff₀ hpx, mul_comm]
  exact hpow

/-- Convenience specialization of `rpow_qDigamma_two_le_div` to all $u \ge 1$. -/
theorem rpow_qDigamma_two_le_div_of_one_le {q a u : ℝ} (hq : 0 < q) (ha : 1 < a) (hu : 1 ≤ u) :
    qDigamma q 2 ^ (a - 1) ≤ qDigamma q (u + 1) ^ a / qDigamma q (a * (u - 1) + 2) := by
  have hneg : (qDigammaZero q - 2) / a < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr (qDigammaZero_lt_two hq)) (zero_lt_one.trans ha)
  exact rpow_qDigamma_two_le_div hq ha (by linarith)

/-- Counterexample showing that the unamended domain $u > -2 / a + 1$ does not suffice for the
quotient inequality $\psi_q(2)^{a - 1} \le \psi_q(u + 1)^a / \psi_q(a (u - 1) + 2)$: for every
$q > 0$ there exist $a > 1$ and $u > -2 / a + 1$ (with $\psi_q(u + 1) > 0$ and
$\psi_q(a (u - 1) + 2) = \psi_q(1) < 0$) where the inequality fails. -/
theorem not_rpow_qDigamma_two_le_div_of_unamended_domain {q : ℝ} (hq : 0 < q) :
    ∃ a > (1 : ℝ), ∃ u > -2 / a + 1,
      ¬ qDigamma q 2 ^ (a - 1) ≤ qDigamma q (u + 1) ^ a / qDigamma q (a * (u - 1) + 2) := by
  have hgap : 0 < 2 - qDigammaZero q := sub_pos.mpr (qDigammaZero_lt_two hq)
  set a : ℝ := max 2 (2 / (2 - qDigammaZero q))
  have ha2 : (2 : ℝ) ≤ a := le_max_left _ _
  have ha1 : (1 : ℝ) < a := by linarith
  have ha0 : 0 < a := zero_lt_one.trans ha1
  set u : ℝ := 1 - 1 / a
  refine ⟨a, ha1, u, ?_, ?_⟩
  · have hpos : 0 < 1 / a := one_div_pos.mpr ha0
    have heq : -2 / a + 1 = 1 - 2 * (1 / a) := by ring
    dsimp only [u]
    linarith
  · have hden_arg : a * (u - 1) + 2 = 1 := by
      dsimp only [u]
      field_simp [ha0.ne']
      ring
    have hnum_arg : qDigammaZero q < u + 1 := by
      have ha_ge : 2 / (2 - qDigammaZero q) ≤ a := le_max_right _ _
      have hmul : 2 ≤ a * (2 - qDigammaZero q) := (div_le_iff₀ hgap).mp ha_ge
      have hinv : 1 / a < 2 - qDigammaZero q := by
        rw [div_lt_iff₀ ha0]
        linarith
      dsimp only [u]
      linarith
    have hnum_pos : 0 < qDigamma q (u + 1) ^ a :=
      Real.rpow_pos_of_pos (qDigamma_pos_of_qDigammaZero_lt hq hnum_arg) a
    have hden_neg : qDigamma q (a * (u - 1) + 2) < 0 := by
      rw [hden_arg]
      exact qDigamma_one_neg hq
    have hlhs_pos : 0 < qDigamma q 2 ^ (a - 1) :=
      Real.rpow_pos_of_pos (qDigamma_two_pos hq) (a - 1)
    have hrhs_neg : qDigamma q (u + 1) ^ a / qDigamma q (a * (u - 1) + 2) < 0 :=
      div_neg_of_pos_of_neg hnum_pos hden_neg
    linarith

/-- Explicit concrete counterexample at $q = 1 / 2$, $a = 2$, $u = 1 / 2$ (where
$u > -2 / a + 1 = 0$ yet $a (u - 1) + 2 = 1 < x_0(1 / 2)$). -/
theorem qDigamma_cor3_counterexample_half :
    qDigamma (1 / 2) (1 / 2 + 1) ^ (2 : ℝ) / qDigamma (1 / 2) (2 * (1 / 2 - 1) + 2) <
      qDigamma (1 / 2) 2 ^ ((2 : ℝ) - 1) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hden_arg : (2 : ℝ) * (1 / 2 - 1) + 2 = 1 := by norm_num
  have hnum_nn : 0 ≤ qDigamma (1 / 2) (1 / 2 + 1) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact sq_nonneg _
  have hden_neg : qDigamma (1 / 2) (2 * (1 / 2 - 1) + 2) < 0 := by
    rw [hden_arg]
    exact qDigamma_one_neg hq
  have hlhs_nonpos :
      qDigamma (1 / 2) (1 / 2 + 1) ^ (2 : ℝ) / qDigamma (1 / 2) (2 * (1 / 2 - 1) + 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hnum_nn hden_neg.le
  have hrhs_pos : 0 < qDigamma (1 / 2) 2 ^ ((2 : ℝ) - 1) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact qDigamma_two_pos hq
  linarith

end Corollary3

/-! ### Remark 1: $q$-Euler–Mascheroni Constant, $q$-Harmonic Numbers, and Special Inequality -/

section Remark1

/-- The $q$-analogue of the Euler–Mascheroni constant
$\gamma_q = \frac{1 - q}{\ln q} \psi_q(1)$. -/
noncomputable def qEulerMascheroni (q : ℝ) : ℝ :=
  ((1 - q) / Real.log q) * qDigamma q 1

/-- Definitional unfolding of `qEulerMascheroni`. -/
theorem qEulerMascheroni_def (q : ℝ) :
    qEulerMascheroni q = ((1 - q) / Real.log q) * qDigamma q 1 := by
  rw [qEulerMascheroni]

/-- The $q$-harmonic number $H_{n, q} = \sum_{k = 1}^{n} \frac{q^k}{1 - q^k}$. -/
noncomputable def qHarmonic (q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, q ^ k / (1 - q ^ k)

/-- Definitional unfolding of `qHarmonic`. -/
theorem qHarmonic_def (q : ℝ) (n : ℕ) :
    qHarmonic q n = ∑ k ∈ Finset.Icc 1 n, q ^ k / (1 - q ^ k) := by
  rw [qHarmonic]

/-- Base evaluation $H_{0, q} = 0$. -/
@[simp, grind =]
theorem qHarmonic_zero (q : ℝ) : qHarmonic q 0 = 0 := by
  simp [qHarmonic_def]

/-- Step recurrence $H_{n + 1, q} = H_{n, q} + \frac{q^{n + 1}}{1 - q^{n + 1}}$. -/
theorem qHarmonic_succ (q : ℝ) (n : ℕ) :
    qHarmonic q (n + 1) = qHarmonic q n + q ^ (n + 1) / (1 - q ^ (n + 1)) := by
  rw [qHarmonic_def, qHarmonic_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Representation of $\psi_q(n + 1)$ in terms of the $q$-Euler–Mascheroni constant and
$q$-harmonic numbers:
$\psi_q(n + 1) = \frac{\ln q}{1 - q} \gamma_q - \ln q\, H_{n, q}$ for all $q > 0$, $q \ne 1$, and
$n \in \mathbb{N}$. -/
theorem qDigamma_natCast_add_one {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    qDigamma q ((n : ℝ) + 1) =
      (Real.log q / (1 - q)) * qEulerMascheroni q - Real.log q * qHarmonic q n := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hlogq : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, qHarmonic_zero, mul_zero, sub_zero, qEulerMascheroni_def]
    field_simp [h1q, hlogq]
  | succ n ih =>
    have hstep := qDigamma_add_one_sub hq hq1 (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    have hpow : q ^ ((n : ℝ) + 1) = q ^ (n + 1) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    rw [hpow] at hstep
    rw [Nat.cast_add, Nat.cast_one, qHarmonic_succ]
    linarith

/-- Sharp inequality from specializing $a = 2$ and $u = n \ge 1$ in `rpow_qDigamma_two_le_div`:
$\psi_q(2)\,\psi_q(2 n) \le \left(\frac{\ln q}{1 - q} \gamma_q - \ln q\, H_{n, q}\right)^2$
for all $q > 0$, $q \ne 1$, and $n \ge 1$. -/
theorem qDigamma_two_mul_qDigamma_two_mul_le {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    qDigamma q 2 * qDigamma q (2 * (n : ℝ)) ≤
      ((Real.log q / (1 - q)) * qEulerMascheroni q - Real.log q * qHarmonic q n) ^ 2 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hcor := rpow_qDigamma_two_le_div_of_one_le hq (by norm_num : (1 : ℝ) < 2) hn_real
  have harg : (2 : ℝ) * ((n : ℝ) - 1) + 2 = 2 * (n : ℝ) := by ring
  rw [harg, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] at hcor
  have h2n_gt : qDigammaZero q < 2 * (n : ℝ) :=
    (qDigammaZero_lt_two hq).trans_le (by linarith)
  have hpos : 0 < qDigamma q (2 * (n : ℝ)) := qDigamma_pos_of_qDigammaZero_lt hq h2n_gt
  rw [← qDigamma_natCast_add_one hq hq1 n]
  exact (le_div_iff₀ hpos).mp hcor

/-- Explicit counterexample at $q = 8$, $n = 1$ showing that replacing the leading factor
$\psi_q(2)$ by $\psi_q(2)^2$ fails when $\psi_q(2) > 1$. -/
theorem qDigamma_rem1_counterexample_eight :
    ((Real.log 8 / (1 - 8)) * qEulerMascheroni 8 - Real.log 8 * qHarmonic 8 1) ^ 2 <
      qDigamma 8 2 ^ 2 * qDigamma 8 (2 * ((1 : ℕ) : ℝ)) := by
  have h8 : (0 : ℝ) < 8 := by norm_num
  have h8_ne : (8 : ℝ) ≠ 1 := by norm_num
  have hpsi_id : (Real.log 8 / (1 - 8)) * qEulerMascheroni 8 - Real.log 8 * qHarmonic 8 1 =
      qDigamma 8 2 := by
    have h := (qDigamma_natCast_add_one h8 h8_ne 1).symm
    norm_num at h ⊢
    exact h
  have hinv : qDigamma 8 2 = qDigamma (1 / 8) 2 + (1 / 2) * Real.log 8 := by
    have h := qDigamma_eq_inv_add h8 two_pos
    norm_num at h
    linarith
  have hlog8 : (2 : ℝ) < Real.log 8 := by
    rw [Real.lt_log_iff_exp_lt h8]
    have he := Real.exp_one_lt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [he2]
    nlinarith [Real.exp_pos 1]
  have hpsi_gt_one : (1 : ℝ) < qDigamma 8 2 := by
    have hpos_inv : 0 < qDigamma (1 / 8) 2 := qDigamma_two_pos (by norm_num)
    linarith
  rw [hpsi_id]
  norm_num
  have hsq_pos : 0 < qDigamma 8 2 ^ 2 := sq_pos_of_pos (zero_lt_one.trans hpsi_gt_one)
  nlinarith

/-- Existential counterexample showing that the squared leading-factor form
$\psi_q(2)^2 \psi_q(2 n) \le \left(\frac{\ln q}{1 - q}\gamma_q - \ln q\,H_{n, q}\right)^2$
does not hold for all $q > 0$, $q \ne 1$, and $n \ge 1$. -/
theorem not_qDigamma_two_sq_mul_qDigamma_two_mul_le :
    ∃ q : ℝ, 0 < q ∧ q ≠ 1 ∧ ∃ n : ℕ, 1 ≤ n ∧
      ¬ qDigamma q 2 ^ 2 * qDigamma q (2 * (n : ℝ)) ≤
          ((Real.log q / (1 - q)) * qEulerMascheroni q - Real.log q * qHarmonic q n) ^ 2 :=
  ⟨8, by norm_num, by norm_num, 1, le_refl 1, not_le.mpr qDigamma_rem1_counterexample_eight⟩

end Remark1

/-! ### Theorem 4: Logarithmic Complete Monotonicity of $\Gamma_q$ on $(0, x_0(q))$ and Product
Inequality -/

section Theorem4

/-- For every $q > 0$, the real $q$-gamma function $\Gamma_q$ is logarithmically completely
monotonic on $(0, x_0(q))$. -/
theorem logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero {q : ℝ} (hq : 0 < q) :
    LogCompletelyMonotoneOn (qGammaReal q) (Set.Ioo 0 (qDigammaZero q)) := by
  rw [logCompletelyMonotoneOn_iff]
  refine ⟨fun _ hx ↦ qGammaReal_pos hq hx.1,
    (contDiffOn_qGammaReal hq).mono fun _ hx ↦ hx.1, fun n hn x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDeriv_succ_log_qGammaReal hq k hx.1]
  rcases k with _ | m
  · simp only [zero_add, pow_one, iteratedDeriv_zero]
    linarith [qDigamma_neg_of_lt_qDigammaZero hq hx.1 hx.2]
  · rw [iteratedDeriv_succ', show (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m by
      rw [pow_add]; ring]
    exact (neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos hq m hx.1).le

/-- By Berg's theorem, for every $q > 0$, the real $q$-gamma function $\Gamma_q$ is completely
monotonic on $(0, x_0(q))$. -/
theorem completelyMonotoneOn_qGammaReal_Ioo_qDigammaZero {q : ℝ} (hq : 0 < q) :
    TauCeti.CompletelyMonotoneOn (qGammaReal q) (Set.Ioo 0 (qDigammaZero q)) :=
  (logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero hq).completelyMonotoneOn isOpen_Ioo

/-- Strict product inequality $\Gamma_q(x + 1) \Gamma_q(y + 1) < \Gamma_q(x + y + 2)$ for all
$q > 0$ and $x, y \in (0, 1)$. -/
theorem qGammaReal_add_one_mul_lt {q x y : ℝ} (hq : 0 < q)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    qGammaReal q (x + 1) * qGammaReal q (y + 1) < qGammaReal q (x + y + 2) := by
  have hx0 : 0 < x + 1 := by linarith [hx.1]
  have hy0 : 0 < y + 1 := by linarith [hy.1]
  have hxy0 : 0 < x + y + 2 := by linarith [hx.1, hy.1]
  have hgx_pos : 0 < qGammaReal q (x + 1) := qGammaReal_pos hq hx0
  have hgy_pos : 0 < qGammaReal q (y + 1) := qGammaReal_pos hq hy0
  have hgx_lt : qGammaReal q (x + 1) < 1 :=
    qGammaReal_lt_one_of_mem_Ioo hq (by linarith [hx.1]) (by linarith [hx.2])
  have hgy_lt : qGammaReal q (y + 1) < 1 :=
    qGammaReal_lt_one_of_mem_Ioo hq (by linarith [hy.1]) (by linarith [hy.2])
  have hprod_lt : qGammaReal q (x + 1) * qGammaReal q (y + 1) < 1 := by
    calc
      qGammaReal q (x + 1) * qGammaReal q (y + 1) < 1 * 1 :=
        mul_lt_mul'' hgx_lt hgy_lt hgx_pos.le hgy_pos.le
      _ = 1 := one_mul 1
  have hrhs_gt : 1 < qGammaReal q (x + y + 2) := by
    by_contra hle
    push Not at hle
    have h2 := ((qGammaReal_le_one_iff hq hxy0).mp hle).2
    linarith [hx.1, hy.1]
  exact hprod_lt.trans hrhs_gt

/-- Product inequality $\Gamma_q(x + 1) \Gamma_q(y + 1) \le \Gamma_q(x + y + 2)$ for all $q > 0$
and $x, y \in (0, 1)$. -/
theorem qGammaReal_add_one_mul_le {q x y : ℝ} (hq : 0 < q)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    qGammaReal q (x + 1) * qGammaReal q (y + 1) ≤ qGammaReal q (x + y + 2) :=
  (qGammaReal_add_one_mul_lt hq hx hy).le

end Theorem4

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness at $q = 1 / 2$ instantiating the boundary threshold for
$g_\beta(q; x)$, the logarithmic complete monotonicity of $1 / \psi_q$ and $\Gamma_q$, the
$q$-digamma quotient and $q$-harmonic inequalities, and the $q$-gamma product inequality. -/
theorem mainApplications_witness_half :
    LogCompletelyMonotoneOn
        (mehrezG (1 / 2) (-13 * Real.log (1 / 2) / (6 * (1 - (1 / 2) ^ 2)))) (Set.Ioi 0) ∧
      LogCompletelyMonotoneOn (fun x ↦ 1 / qDigamma (1 / 2) x) (Set.Ioi (qDigammaZero (1 / 2))) ∧
      qDigamma (1 / 2) 2 ^ ((2 : ℝ) - 1) ≤
        qDigamma (1 / 2) (2 + 1) ^ (2 : ℝ) / qDigamma (1 / 2) (2 * (2 - 1) + 2) ∧
      qDigamma (1 / 2) 2 * qDigamma (1 / 2) (2 * (2 : ℕ)) ≤
        ((Real.log (1 / 2) / (1 - 1 / 2)) * qEulerMascheroni (1 / 2) -
          Real.log (1 / 2) * qHarmonic (1 / 2) 2) ^ 2 ∧
      LogCompletelyMonotoneOn (qGammaReal (1 / 2)) (Set.Ioo 0 (qDigammaZero (1 / 2))) ∧
      qGammaReal (1 / 2) (1 / 2 + 1) * qGammaReal (1 / 2) (1 / 2 + 1) ≤
        qGammaReal (1 / 2) (1 / 2 + 1 / 2 + 2) := by
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
  exact ⟨logCompletelyMonotoneOn_mehrezG hq0 hq1 le_rfl,
    logCompletelyMonotoneOn_one_div_qDigamma hq0,
    rpow_qDigamma_two_le_div_of_one_le hq0 (by norm_num) (by norm_num),
    qDigamma_two_mul_qDigamma_two_mul_le hq0 hq1.ne (by omega : 1 ≤ 2),
    logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero hq0,
    qGammaReal_add_one_mul_le hq0 hmem hmem⟩

/-- Concrete non-vacuity witness in the $q > 1$ regime ($q = 2$) instantiating the $q$-digamma and
$q$-gamma monotonicity theorems and inequalities. -/
theorem mainApplications_witness_two :
    LogCompletelyMonotoneOn (fun x ↦ 1 / qDigamma 2 x) (Set.Ioi (qDigammaZero 2)) ∧
      qDigamma 2 2 ^ ((2 : ℝ) - 1) ≤
        qDigamma 2 (2 + 1) ^ (2 : ℝ) / qDigamma 2 (2 * (2 - 1) + 2) ∧
      qDigamma 2 2 * qDigamma 2 (2 * (2 : ℕ)) ≤
        ((Real.log 2 / (1 - 2)) * qEulerMascheroni 2 - Real.log 2 * qHarmonic 2 2) ^ 2 ∧
      LogCompletelyMonotoneOn (qGammaReal 2) (Set.Ioo 0 (qDigammaZero 2)) ∧
      qGammaReal 2 (1 / 2 + 1) * qGammaReal 2 (1 / 2 + 1) ≤
        qGammaReal 2 (1 / 2 + 1 / 2 + 2) := by
  have hq0 : (0 : ℝ) < 2 := two_pos
  have hq_ne : (2 : ℝ) ≠ 1 := by norm_num
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨logCompletelyMonotoneOn_one_div_qDigamma hq0,
    rpow_qDigamma_two_le_div_of_one_le hq0 (by norm_num) (by norm_num),
    qDigamma_two_mul_qDigamma_two_mul_le hq0 hq_ne (by omega : 1 ≤ 2),
    logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero hq0,
    qGammaReal_add_one_mul_le hq0 hmem hmem⟩

end NonVacuity

end Papers.arxiv_1511_07156

end
