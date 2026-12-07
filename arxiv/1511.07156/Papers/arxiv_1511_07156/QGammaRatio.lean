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

public import Papers.arxiv_1511_07156.CompletelyMonotoneLemmas
public import Papers.arxiv_1511_07156.QGammaDigamma

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# $q$-Gamma Power Ratios: Monotonicity, Log-Convexity, Inequalities, and Classification

This module formalizes under standard Lean axioms the strict complete monotonicity of
$\psi_q'$, the classical Alzer–Berg characterization of $\Gamma(ax)^\alpha / \Gamma(bx)^\beta$,
and the monotonicity, log-convexity, sharp two-sided inequalities, all-order classification,
and counterexamples for the $q$-gamma power ratio
$\Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$ from Sections 1 and 3 of Khaled Mehrez,
*"Logarithmically completely monotontic functions related the $q-$gamma and the $q-$digamma
functions with applications"* (`arXiv:1511.07156v2`).

## Main declarations

* `Papers.arxiv_1511_07156.strictlyCompletelyMonotoneOn_deriv_qDigamma`:
  strict complete monotonicity of $\psi_q'$ on $(0, \infty)$ for every $q > 0$.
* `Papers.arxiv_1511_07156.qGammaRatio`: the $q$-gamma power ratio
  $x \mapsto \Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$, with `qGammaRatio_def`,
  `qGammaRatio_pos`, `log_qGammaRatio`, `contDiffOn_log_qGammaRatio`,
  `contDiffOn_qGammaRatio`, `hasDerivAt_log_qGammaRatio`, `deriv_log_qGammaRatio`,
  `iteratedDeriv_succ_log_qGammaRatio`, and `deriv2_log_qGammaRatio`.
* `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_qGammaRatio_one_iff`:
  the classical $q = 1$ Alzer–Berg characterization on $(0, \infty)$.
* `Papers.arxiv_1511_07156.strictAntiOn_mul_deriv_qDigamma_lt_one`:
  strict antitonicity of $y \mapsto y \psi_q'(y)$ on $(0, \infty)$ for $0 < q < 1$.
* `Papers.arxiv_1511_07156.antitoneOn_qGammaRatio`,
  `Papers.arxiv_1511_07156.convexOn_log_qGammaRatio_lt_one`,
  `Papers.arxiv_1511_07156.convexOn_log_qGammaRatio_le_one`:
  repaired first- and second-order monotonicity and log-convexity results for `qGammaRatio`.
* `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_qGammaRatio_lt_one_iff`,
  `Papers.arxiv_1511_07156.not_logCompletelyMonotoneOn_qGammaRatio_half`:
  exact all-order classification showing that for $0 < q < 1$ and $0 < a < b$, `qGammaRatio` is
  logarithmically completely monotonic on $(0, \infty)$ if and only if $\alpha = \beta = 0$,
  together with the explicit counterexample $(q, a, b, \alpha, \beta) = (1/2, 1, 2, 2, 1)$.
* `Papers.arxiv_1511_07156.qGammaRatio_div_le_one`,
  `Papers.arxiv_1511_07156.exp_mul_sub_qDigamma_le_qGammaRatio_and_le_one`,
  `Papers.arxiv_1511_07156.qGammaReal_sq_div_two_mul_le_one`,
  `Papers.arxiv_1511_07156.exp_le_qGammaReal_sq_div_two_mul_and_le_one`:
  two-sided ratio inequalities on $(0, \infty)$ for $0 < q \le 1$ (and upper bounds for all
  $q > 0$).
* `Papers.arxiv_1511_07156.qGammaReal_two_four`,
  `Papers.arxiv_1511_07156.not_cor2_666_lower_bound_two`,
  `Papers.arxiv_1511_07156.not_cor2_555_lower_bound_two`,
  `Papers.arxiv_1511_07156.not_convexOn_log_qGammaRatio_two`,
  `Papers.arxiv_1511_07156.not_logCompletelyMonotoneOn_qGammaRatio_two`:
  explicit $q = 2$ counterexamples showing that log-convexity, logarithmic complete monotonicity,
  and the lower bounds in the $q$-gamma ratio inequalities do not hold for $q > 1$.
* `Papers.arxiv_1511_07156.rpow_mul_qGammaRatio_eq_inv`,
  `Papers.arxiv_1511_07156.antitoneOn_rpow_mul_qGammaRatio_gt_one`,
  `Papers.arxiv_1511_07156.convexOn_log_rpow_mul_qGammaRatio_gt_one`:
  repaired $q > 1$ monotonicity and log-convexity after multiplying by the quadratic inversion
  factor $q^{\alpha a (b - a) x^2 / 2}$.

## Source correspondence

* Section 1 (`main.tex`, `arXiv:1511.07156v2`, lines 134, 138):
  `strictlyCompletelyMonotoneOn_deriv_qDigamma`.
* Section 3 (`main.tex`, `arXiv:1511.07156v2`, lines 190–194, Eq. (10)):
  `qGammaRatio`, `logCompletelyMonotoneOn_qGammaRatio_one_iff`.
* Section 3, Theorem 1 (lines 197–251):
  repaired first- and second-order statements `antitoneOn_qGammaRatio`,
  `convexOn_log_qGammaRatio_lt_one`, `convexOn_log_qGammaRatio_le_one`, all-order
  classification `logCompletelyMonotoneOn_qGammaRatio_lt_one_iff`, and counterexample
  `not_logCompletelyMonotoneOn_qGammaRatio_half`.
* Section 3, Corollary 1 (lines 252–256):
  repaired compensated $q > 1$ statements `rpow_mul_qGammaRatio_eq_inv`,
  `antitoneOn_rpow_mul_qGammaRatio_gt_one`, `convexOn_log_rpow_mul_qGammaRatio_gt_one`, and
  counterexamples `not_convexOn_log_qGammaRatio_two`,
  `not_logCompletelyMonotoneOn_qGammaRatio_two`.
* Section 3, Corollary 2, Eqs. (18)–(19) (lines 257–284):
  upper bounds `qGammaRatio_div_le_one`, `qGammaReal_sq_div_two_mul_le_one`; sharp two-sided
  bounds for $0 < q \le 1$ (`exp_mul_sub_qDigamma_le_qGammaRatio_and_le_one`) and $0 < q < 1$
  (`exp_le_qGammaReal_sq_div_two_mul_and_le_one`); and $q = 2$ counterexamples
  `not_cor2_666_lower_bound_two`, `not_cor2_555_lower_bound_two`.

## Formalization notes

In `arXiv:1511.07156v2`, the proof of Theorem 1 (line 248) applies Alzer's
monotonicity lemma (Lemma 1) for the classical polygamma functions $x \mapsto x^n |\psi^{(n)}(x)|$
to the $q$-polygamma functions $\psi_q^{(n)}$. While $y \mapsto y \psi_q'(y)$ is strictly
decreasing on $(0, \infty)$ for $0 < q < 1$ (giving antitonicity and log-convexity of
`qGammaRatio` under $\alpha \ge 0$ and $\alpha a = \beta b$), logarithmic complete monotonicity of
all orders fails for every $0 < q < 1$ whenever $(\alpha, \beta) \ne (0, 0)$, as established by
`logCompletelyMonotoneOn_qGammaRatio_lt_one_iff` and illustrated at
$(q, a, b, \alpha, \beta) = (1/2, 1, 2, 2, 1)$ in `not_logCompletelyMonotoneOn_qGammaRatio_half`.
Moreover, for $q > 1$ the quadratic term from the inversion identity Eq. (4) introduces a
negative constant $\alpha a (a - b) \ln q$ into $(\ln \mathrm{qGammaRatio})''$, so Corollary 1
and the lower bounds in Corollary 2 (Eqs. (18)–(19)) fail for $q > 1$, as witnessed
at $q = 2$ by `not_cor2_666_lower_bound_two`, `not_cor2_555_lower_bound_two`,
`not_convexOn_log_qGammaRatio_two`, and `not_logCompletelyMonotoneOn_qGammaRatio_two`;
multiplying by $q^{\alpha a (b - a) x^2 / 2}$ restores antitonicity and log-convexity on
$(0, \infty)$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_1511_07156

/-! ### Section 1: Strict Complete Monotonicity of $\psi_q'$ -/

/-- For every $q > 0$, the first derivative $\psi_q'$ of the real $q$-digamma function is
strictly completely monotonic on $(0, \infty)$. -/
theorem strictlyCompletelyMonotoneOn_deriv_qDigamma {q : ℝ} (hq : 0 < q) :
    StrictlyCompletelyMonotoneOn (deriv (qDigamma q)) (Set.Ioi 0) :=
  strictlyCompletelyMonotoneOn_iff.mpr
    ⟨(contDiffOn_qDigamma hq).deriv_of_isOpen isOpen_Ioi (by simp),
      fun n _ hx ↦ neg_one_pow_mul_iteratedDeriv_deriv_qDigamma_pos hq n hx⟩

/-! ### Section 2: The $q$-Gamma Power Ratio `qGammaRatio` and Its Derivatives -/

/-- The $q$-gamma power ratio $x \mapsto \Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$. -/
def qGammaRatio (q a b α β x : ℝ) : ℝ :=
  qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β

/-- Definitional unfolding of `qGammaRatio`. -/
theorem qGammaRatio_def (q a b α β x : ℝ) :
    qGammaRatio q a b α β x = qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β := by
  rw [qGammaRatio]

/-- Strict positivity of `qGammaRatio q a b α β x` for $q, a, b, x > 0$. -/
theorem qGammaRatio_pos {q a b α β x : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < qGammaRatio q a b α β x := by
  rw [qGammaRatio_def]
  exact div_pos (Real.rpow_pos_of_pos (qGammaReal_pos hq (mul_pos ha hx)) α)
    (Real.rpow_pos_of_pos (qGammaReal_pos hq (mul_pos hb hx)) β)

/-- Logarithmic expansion of `qGammaRatio q a b α β x` for $q, a, b, x > 0$. -/
theorem log_qGammaRatio {q a b α β x : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    Real.log (qGammaRatio q a b α β x) =
      α * Real.log (qGammaReal q (a * x)) - β * Real.log (qGammaReal q (b * x)) := by
  have h1 : 0 < qGammaReal q (a * x) := qGammaReal_pos hq (mul_pos ha hx)
  have h2 : 0 < qGammaReal q (b * x) := qGammaReal_pos hq (mul_pos hb hx)
  rw [qGammaRatio_def, Real.log_div (Real.rpow_pos_of_pos h1 α).ne'
    (Real.rpow_pos_of_pos h2 β).ne', Real.log_rpow h1, Real.log_rpow h2]

/-- Smoothness ($C^\infty$) of $x \mapsto \ln \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, x)$ on
$(0, \infty)$ for $q, a, b > 0$. -/
theorem contDiffOn_log_qGammaRatio {q a b α β : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.log (qGammaRatio q a b α β x)) (Set.Ioi 0) := by
  have hma : ContDiffOn ℝ ∞ (fun x : ℝ ↦ a * x) (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hmb : ContDiffOn ℝ ∞ (fun x : ℝ ↦ b * x) (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hfa : ContDiffOn ℝ ∞ (fun x : ℝ ↦ α * Real.log (qGammaReal q (a * x))) (Set.Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_log_qGammaReal hq).comp hma fun _ hx ↦ mul_pos ha hx)
  have hfb : ContDiffOn ℝ ∞ (fun x : ℝ ↦ β * Real.log (qGammaReal q (b * x))) (Set.Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_log_qGammaReal hq).comp hmb fun _ hx ↦ mul_pos hb hx)
  exact (hfa.sub hfb).congr fun _ hx ↦ log_qGammaRatio hq ha hb hx

/-- Smoothness ($C^\infty$) of `qGammaRatio q a b α β` on $(0, \infty)$ for $q, a, b > 0$. -/
theorem contDiffOn_qGammaRatio {q a b α β : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (qGammaRatio q a b α β) (Set.Ioi 0) :=
  (Real.contDiff_exp.comp_contDiffOn (contDiffOn_log_qGammaRatio hq ha hb)).congr fun _ hx ↦
    (Real.exp_log (qGammaRatio_pos hq ha hb hx)).symm

/-- First derivative of $t \mapsto \ln \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, t)$ at $x > 0$
for $q, a, b > 0$. -/
theorem hasDerivAt_log_qGammaRatio {q a b α β x : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (qGammaRatio q a b α β t))
      (α * a * qDigamma q (a * x) - β * b * qDigamma q (b * x)) x := by
  have hda : HasDerivAt (fun t : ℝ ↦ α * Real.log (qGammaReal q (a * t)))
      (α * a * qDigamma q (a * x)) x := by
    have h1 := ((hasDerivAt_log_qGammaReal hq (mul_pos ha hx)).comp x
      ((hasDerivAt_id x).const_mul a)).const_mul α
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdb : HasDerivAt (fun t : ℝ ↦ β * Real.log (qGammaReal q (b * t)))
      (β * b * qDigamma q (b * x)) x := by
    have h1 := ((hasDerivAt_log_qGammaReal hq (mul_pos hb hx)).comp x
      ((hasDerivAt_id x).const_mul b)).const_mul β
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  refine (hda.sub hdb).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  exact log_qGammaRatio hq ha hb ht

/-- Formula for `deriv (fun t ↦ Real.log (qGammaRatio q a b α β t)) x` at $x > 0$. -/
theorem deriv_log_qGammaRatio {q a b α β x : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    deriv (fun t ↦ Real.log (qGammaRatio q a b α β t)) x =
      α * a * qDigamma q (a * x) - β * b * qDigamma q (b * x) :=
  (hasDerivAt_log_qGammaRatio hq ha hb hx).deriv

private lemma contDiffOn_iteratedDeriv_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0))
    (m : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv m g) (Set.Ioi 0) := by
  induction m with
  | zero => exact hg.congr fun _ _ ↦ by simp [iteratedDeriv_zero]
  | succ m ih =>
    exact (ih.deriv_of_isOpen isOpen_Ioi (by simp)).congr fun _ _ ↦ by simp [iteratedDeriv_succ]

private lemma iteratedDeriv_comp_const_mul_Ioi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0))
    {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∀ x > 0, iteratedDeriv m (fun t ↦ g (c * t)) x = c ^ m * iteratedDeriv m g (c * x) := by
  induction m with
  | zero => intro x _; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro x hx
    have hev : iteratedDeriv m (fun t ↦ g (c * t)) =ᶠ[𝓝 x]
        fun t ↦ c ^ m * iteratedDeriv m g (c * t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact ih t ht
    have hd_g : DifferentiableAt ℝ (iteratedDeriv m g) (c * x) :=
      ((contDiffOn_iteratedDeriv_Ioi hg m).contDiffAt
        (isOpen_Ioi.mem_nhds (mul_pos hc hx))).differentiableAt (by simp)
    have hd_comp : HasDerivAt (fun t ↦ c ^ m * iteratedDeriv m g (c * t))
        (c ^ (m + 1) * deriv (iteratedDeriv m g) (c * x)) x := by
      have h1 := (hd_g.hasDerivAt.comp x ((hasDerivAt_id x).const_mul c)).const_mul (c ^ m)
      exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [pow_succ]; ring)
    rw [iteratedDeriv_succ, hev.deriv_eq, hd_comp.deriv, ← iteratedDeriv_succ]

/-- Higher logarithmic derivative formula for `qGammaRatio`: for $q, a, b, x > 0$ and
$m \in \mathbb{N}$, $(\ln \mathrm{qGammaRatio})^{(m+1)}(x) =
\alpha a^{m+1} \psi_q^{(m)}(ax) - \beta b^{m+1} \psi_q^{(m)}(bx)$. -/
theorem iteratedDeriv_succ_log_qGammaRatio {q a b α β : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv (m + 1) (fun t ↦ Real.log (qGammaRatio q a b α β t)) x =
      α * a ^ (m + 1) * iteratedDeriv m (qDigamma q) (a * x) -
        β * b ^ (m + 1) * iteratedDeriv m (qDigamma q) (b * x) := by
  have hev : deriv (fun t ↦ Real.log (qGammaRatio q a b α β t)) =ᶠ[𝓝 x]
      (fun t ↦ α * a * qDigamma q (a * t)) - fun t ↦ β * b * qDigamma q (b * t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact deriv_log_qGammaRatio hq ha hb ht
  have hma : ContDiffOn ℝ ∞ (fun t : ℝ ↦ a * t) (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hmb : ContDiffOn ℝ ∞ (fun t : ℝ ↦ b * t) (Set.Ioi 0) :=
    (contDiff_const.mul contDiff_id).contDiffOn
  have hcda : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t ↦ α * a * qDigamma q (a * t)) x :=
    ((contDiffOn_const.mul ((contDiffOn_qDigamma hq).comp hma fun _ ht ↦ mul_pos ha ht)).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hcdb : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t ↦ β * b * qDigamma q (b * t)) x :=
    ((contDiffOn_const.mul ((contDiffOn_qDigamma hq).comp hmb fun _ ht ↦ mul_pos hb ht)).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, iteratedDeriv_sub hcda hcdb,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul_Ioi (contDiffOn_qDigamma hq) ha m x hx,
    iteratedDeriv_comp_const_mul_Ioi (contDiffOn_qDigamma hq) hb m x hx,
    pow_succ a m, pow_succ b m]
  ring

/-- Second logarithmic derivative formula for `qGammaRatio` at $x > 0$ for $q, a, b > 0$. -/
theorem deriv2_log_qGammaRatio {q a b α β x : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    deriv (deriv (fun t ↦ Real.log (qGammaRatio q a b α β t))) x =
      α * a ^ 2 * deriv (qDigamma q) (a * x) - β * b ^ 2 * deriv (qDigamma q) (b * x) := by
  have h := iteratedDeriv_succ_log_qGammaRatio (α := α) (β := β) hq ha hb 1 hx
  simpa [iteratedDeriv_eq_iterate] using h

/-! ### Section 3: Classical $q = 1$ Alzer–Berg Characterization -/

private lemma div_one_sub_exp_neg_bounds' {s : ℝ} (hs : 0 < s) :
    1 ≤ s / (1 - Real.exp (-s)) ∧ s / (1 - Real.exp (-s)) ≤ 1 + s := by
  have hden : 0 < 1 - Real.exp (-s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hlow : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  have hup : s ≤ (1 + s) * (1 - Real.exp (-s)) := by
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp s) (Real.exp_nonneg (-s))
    rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    nlinarith [Real.exp_pos (-s)]
  exact ⟨(one_le_div hden).mpr hlow, (div_le_iff₀ hden).mpr hup⟩

private lemma polygamma_one_bounds {y : ℝ} (hy : 0 < y) :
    1 / y ≤ deriv Real.digamma y ∧ deriv Real.digamma y ≤ 1 / y + 1 / y ^ 2 := by
  have hrep : deriv Real.digamma y =
      ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-y * t) / (1 - Real.exp (-t)) := by
    have h := neg_one_pow_mul_iteratedDeriv_digamma_eq_integral (le_refl 1) hy
    simpa [iteratedDeriv_one] using h
  have hint_main := integrableOn_pow_mul_exp_div_one_sub_exp_Ioi (le_refl 1) hy
  have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-y * t)) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hy).congr_fun
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  have hint1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-y * t)) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hy).congr_fun
      (fun t _ ↦ by norm_num [neg_mul]) measurableSet_Ioi
  have hval0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y * t) = 1 / y := by
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hy
    simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, Real.rpow_one, mul_one] at he
    exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]).trans he
  have hval1 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-y * t) = 1 / y ^ 2 := by
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hy
    have hgamma2 : Real.Gamma 2 = 1 := by simp
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hgamma2, mul_one,
      Real.rpow_two] at he
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-y * t) =
        ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(y * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [hcongr, he, one_div, inv_pow, one_div]
  rw [hrep]
  constructor
  · rw [← hval0]
    refine setIntegral_mono_on hint0 (hint_main.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
      measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    obtain ⟨h1, _⟩ := div_one_sub_exp_neg_bounds' ht
    calc
      Real.exp (-y * t) = Real.exp (-y * t) * 1 := by ring
      _ ≤ Real.exp (-y * t) * (t / (1 - Real.exp (-t))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = t * Real.exp (-y * t) / (1 - Real.exp (-t)) := by ring
  · rw [← hval0, ← hval1, ← integral_add hint0 hint1]
    refine setIntegral_mono_on (hint_main.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
      (hint0.add hint1) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    obtain ⟨_, h2⟩ := div_one_sub_exp_neg_bounds' ht
    calc
      t * Real.exp (-y * t) / (1 - Real.exp (-t))
          = Real.exp (-y * t) * (t / (1 - Real.exp (-t))) := by ring
      _ ≤ Real.exp (-y * t) * (1 + t) := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = Real.exp (-y * t) + t * Real.exp (-y * t) := by ring

private lemma tendsto_mul_polygamma_one_atTop :
    Tendsto (fun y : ℝ ↦ y * deriv Real.digamma y) atTop (𝓝 1) := by
  have hup : Tendsto (fun y : ℝ ↦ 1 + 1 / y) atTop (𝓝 1) := by
    have hinv : Tendsto (fun y : ℝ ↦ (1 : ℝ) / y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    obtain ⟨h1, _⟩ := polygamma_one_bounds hy
    have := mul_le_mul_of_nonneg_left h1 hy.le
    rwa [mul_one_div_cancel hy.ne'] at this
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    obtain ⟨_, h2⟩ := polygamma_one_bounds hy
    have hmul := mul_le_mul_of_nonneg_left h2 hy.le
    calc
      y * deriv Real.digamma y ≤ y * (1 / y + 1 / y ^ 2) := hmul
      _ = 1 + 1 / y := by field_simp [hy.ne']

private lemma tendsto_digamma_div_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.digamma (c * x) / Real.log x) atTop (𝓝 1) := by
  have hcx : Tendsto (fun x : ℝ ↦ c * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have herr_zero : Tendsto (fun x : ℝ ↦ (Real.digamma (c * x) - Real.log (c * x)) / Real.log x)
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun x : ℝ ↦ (1 / (c * x)) / Real.log x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 / (c * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcx
      have h2 : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      simpa [div_eq_mul_inv] using h1.mul h2
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hlogx : 0 < Real.log x := Real.log_pos hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (Real.abs_digamma_sub_log_le (mul_pos hc hx0)) hlogx.le
  have hlogc_zero : Tendsto (fun x : ℝ ↦ Real.log c / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hcomb := (herr_zero.add hlogc_zero).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx_ne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [Real.log_mul hc.ne' hx0.ne']
  field_simp [hlogx_ne]
  ring

private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hcont : Continuous fun x : ℝ ↦ c * x := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hcont.tendsto 0)
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_pos hc hx

private lemma tendsto_mul_digamma_nhdsGT_zero :
    Tendsto (fun y : ℝ ↦ y * Real.digamma y) (𝓝[>] 0) (𝓝 (-1)) := by
  have hcont : ContinuousAt Real.digamma 1 :=
    contDiffOn_digamma_Ioi.continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
  have hshift : Tendsto (fun y : ℝ ↦ y * Real.digamma (y + 1) - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    have hadd : Tendsto (fun y : ℝ ↦ y + 1) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun y : ℝ ↦ y + 1 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
    have hprod : Tendsto (fun y : ℝ ↦ y * Real.digamma (y + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul
        (hcont.tendsto.comp hadd)
    simpa using hprod.sub tendsto_const_nhds
  refine hshift.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hpoles : ∀ m : ℕ, y ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrec := Real.digamma_apply_add_one hpoles
  have h1 : y * Real.digamma (y + 1) = y * Real.digamma y + 1 := by
    rw [hrec, mul_add, mul_one_div_cancel hy.ne']
  linarith

/-- **Classical Alzer–Berg characterization ($q = 1$)**: for $0 < a < b$ and
$\alpha, \beta \in \mathbb{R}$, the ratio $x \mapsto \Gamma(ax)^\alpha / \Gamma(bx)^\beta$ is
logarithmically completely monotonic on $(0, \infty)$ if and only if $\alpha \ge 0$ and
$\alpha a = \beta b$. -/
theorem logCompletelyMonotoneOn_qGammaRatio_one_iff {a b α β : ℝ} (ha : 0 < a) (hab : a < b) :
    LogCompletelyMonotoneOn (qGammaRatio 1 a b α β) (Set.Ioi 0) ↔ 0 ≤ α ∧ α * a = β * b := by
  have hb : 0 < b := ha.trans hab
  constructor
  · intro hf
    have hderiv1 : ∀ x > 0, α * a * Real.digamma (a * x) - β * b * Real.digamma (b * x) ≤ 0 := by
      intro x hx
      have h := hf.deriv_log_nonpos isOpen_Ioi hx
      rwa [deriv_log_qGammaRatio zero_lt_one ha hb hx, qDigamma_one_left, qDigamma_one_left] at h
    have hderiv2 : ∀ x > 0,
        0 ≤ α * a ^ 2 * deriv Real.digamma (a * x) - β * b ^ 2 * deriv Real.digamma (b * x) := by
      intro x hx
      have h := hf.deriv2_log_nonneg isOpen_Ioi hx
      change 0 ≤ deriv (deriv (fun t ↦ Real.log (qGammaRatio 1 a b α β t))) x at h
      rw [deriv2_log_qGammaRatio zero_lt_one ha hb hx, funext qDigamma_one_left] at h
      exact h
    -- Step 1: divide first derivative by log x and let x → +∞ to obtain α * a ≤ β * b.
    have hle1 : α * a ≤ β * b := by
      have htend : Tendsto
          (fun x : ℝ ↦ (α * a * Real.digamma (a * x) - β * b * Real.digamma (b * x)) / Real.log x)
          atTop (𝓝 (α * a - β * b)) := by
        have h1 := ((tendsto_digamma_div_log_atTop ha).const_mul (α * a)).sub
          ((tendsto_digamma_div_log_atTop hb).const_mul (β * b))
        simp only [mul_one] at h1
        exact h1.congr fun x ↦ by ring
      have hnonpos : ∀ᶠ x : ℝ in atTop,
          (α * a * Real.digamma (a * x) - β * b * Real.digamma (b * x)) / Real.log x ≤ 0 := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_nonpos_of_nonpos_of_nonneg (hderiv1 x (zero_lt_one.trans hx))
          (Real.log_pos hx).le
      linarith [le_of_tendsto htend hnonpos]
    -- Step 2: multiply second derivative by x and let x → +∞ to obtain β * b ≤ α * a.
    have hge1 : β * b ≤ α * a := by
      have ha_top : Tendsto (fun x : ℝ ↦ a * x) atTop atTop := tendsto_id.const_mul_atTop ha
      have hb_top : Tendsto (fun x : ℝ ↦ b * x) atTop atTop := tendsto_id.const_mul_atTop hb
      have htend : Tendsto
          (fun x : ℝ ↦ x * (α * a ^ 2 * deriv Real.digamma (a * x) -
            β * b ^ 2 * deriv Real.digamma (b * x)))
          atTop (𝓝 (α * a - β * b)) := by
        have h1 := ((tendsto_mul_polygamma_one_atTop.comp ha_top).const_mul (α * a)).sub
          ((tendsto_mul_polygamma_one_atTop.comp hb_top).const_mul (β * b))
        simp only [mul_one] at h1
        exact h1.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
      have hnonneg : ∀ᶠ x : ℝ in atTop,
          0 ≤ x * (α * a ^ 2 * deriv Real.digamma (a * x) -
            β * b ^ 2 * deriv Real.digamma (b * x)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact mul_nonneg hx.le (hderiv2 x hx)
      linarith [ge_of_tendsto htend hnonneg]
    have hab_eq : α * a = β * b := le_antisymm hle1 hge1
    -- Step 3: multiply first derivative by x and let x → 0⁺ to obtain β ≤ α, hence 0 ≤ α.
    have hβα : β ≤ α := by
      have htend : Tendsto
          (fun x : ℝ ↦ x * (α * a * Real.digamma (a * x) - β * b * Real.digamma (b * x)))
          (𝓝[>] 0) (𝓝 (-α + β)) := by
        have h1 := ((tendsto_mul_digamma_nhdsGT_zero.comp
            (tendsto_const_mul_nhdsGT_zero ha)).const_mul α).sub
          ((tendsto_mul_digamma_nhdsGT_zero.comp
            (tendsto_const_mul_nhdsGT_zero hb)).const_mul β)
        rw [show α * (-1) - β * (-1) = -α + β by ring] at h1
        exact h1.congr fun x ↦ by dsimp only [Function.comp_apply]; ring
      have hnonpos : ∀ᶠ x : ℝ in 𝓝[>] 0,
          x * (α * a * Real.digamma (a * x) - β * b * Real.digamma (b * x)) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact mul_nonpos_of_nonneg_of_nonpos hx.le (hderiv1 x hx)
      linarith [le_of_tendsto htend hnonpos]
    exact ⟨by nlinarith, hab_eq⟩
  · rintro ⟨hα, hab_eq⟩
    refine logCompletelyMonotoneOn_iff.mpr
      ⟨fun _ hx ↦ qGammaRatio_pos zero_lt_one ha hb hx,
        contDiffOn_qGammaRatio zero_lt_one ha hb, fun n hn x hx ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [iteratedDeriv_succ_log_qGammaRatio zero_lt_one ha hb m hx, funext qDigamma_one_left]
    rcases m with _ | k
    · simp only [zero_add, pow_one, iteratedDeriv_zero]
      have hmono : Real.digamma (a * x) ≤ Real.digamma (b * x) :=
        (strictMonoOn_digamma_Ioi (mul_pos ha hx) (mul_pos hb hx)
          (mul_lt_mul_of_pos_right hab hx)).le
      have hrew : -1 * (α * a * Real.digamma (a * x) - β * b * Real.digamma (b * x)) =
          α * a * (Real.digamma (b * x) - Real.digamma (a * x)) := by
        rw [← hab_eq]; ring
      rw [hrew]
      exact mul_nonneg (mul_nonneg hα ha.le) (sub_nonneg.mpr hmono)
    · let m := k + 1
      have hm : 1 ≤ m := Nat.succ_le_succ k.zero_le
      have habs (y : ℝ) (hy : 0 < y) :
          (-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma y =
            |iteratedDeriv m Real.digamma y| := by
        have hpos := neg_one_pow_mul_iteratedDeriv_digamma_pos hm hy
        rcases neg_one_pow_eq_or ℝ (m + 1) with hp | hneg
        · rw [hp, one_mul] at hpos ⊢; exact (abs_of_pos hpos).symm
        · rw [hneg, neg_one_mul] at hpos ⊢; exact (abs_of_neg (neg_pos.mp hpos)).symm
      have hrew :
          (-1 : ℝ) ^ (m + 1) *
              (α * a ^ (m + 1) * iteratedDeriv m Real.digamma (a * x) -
                β * b ^ (m + 1) * iteratedDeriv m Real.digamma (b * x)) =
            (α * a / x ^ m) *
              ((a * x) ^ m * |iteratedDeriv m Real.digamma (a * x)| -
                (b * x) ^ m * |iteratedDeriv m Real.digamma (b * x)|) := by
        have h1 : (-1 : ℝ) ^ (m + 1) * (α * a ^ (m + 1) * iteratedDeriv m Real.digamma (a * x) -
              β * b ^ (m + 1) * iteratedDeriv m Real.digamma (b * x)) =
            α * a ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma (a * x)) -
              β * b ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * iteratedDeriv m Real.digamma (b * x)) := by
          ring
        rw [h1, habs (a * x) (mul_pos ha hx), habs (b * x) (mul_pos hb hx),
          pow_succ' a m, pow_succ' b m, ← mul_assoc α a, ← mul_assoc β b, ← hab_eq,
          mul_pow, mul_pow]
        have hxm : x ^ m ≠ 0 := (pow_pos hx m).ne'
        field_simp [hxm]
      rw [hrew]
      have hanti := (strictAntiOn_pow_mul_abs_polygamma hm (mul_pos ha hx) (mul_pos hb hx)
        (mul_lt_mul_of_pos_right hab hx)).le
      exact mul_nonneg (div_nonneg (mul_nonneg hα ha.le) (pow_nonneg hx.le m))
        (sub_nonneg.mpr hanti)

/-! ### Section 4: Strict Antitonicity of $y \mapsto y \psi_q'(y)$ and Repaired Monotonicity /
Log-Convexity -/

private lemma strictMonoOn_div_one_sub_exp_neg' :
    StrictMonoOn (fun w : ℝ ↦ w / (1 - Real.exp (-w))) (Set.Ioi 0) := by
  let φ : ℝ → ℝ := fun w ↦ w / (1 - Real.exp (-w))
  have hden_pos : ∀ w > 0, 0 < 1 - Real.exp (-w) := fun w hw ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw))
  have hcont : ContinuousOn φ (Set.Ioi 0) :=
    continuousOn_id.div
      (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
      fun w hw ↦ (hden_pos w hw).ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun w hw ↦ ?_
  rw [interior_Ioi] at hw
  have hds : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (Real.exp (-w)) w :=
    (((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_neg w).exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdφ : HasDerivAt φ
      ((1 * (1 - Real.exp (-w)) - w * Real.exp (-w)) / (1 - Real.exp (-w)) ^ 2) w :=
    (hasDerivAt_id w).div hds (hden_pos w hw).ne'
  rw [hdφ.deriv]
  refine div_pos ?_ (sq_pos_of_pos (hden_pos w hw))
  have hstrict : w + 1 < Real.exp w := Real.add_one_lt_exp hw.ne'
  have hmul := mul_lt_mul_of_pos_right hstrict (Real.exp_pos (-w))
  rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma hasSum_geometric_succ_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  rw [← div_eq_mul_inv] at h
  exact h.congr_fun fun k ↦ by rw [pow_succ']

private lemma hasSum_coe_succ_mul_geometric_of_norm_lt_one {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) (r / (1 - r) ^ 2) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * r ^ n) 1).mpr
    (hasSum_coe_mul_geometric_of_norm_lt_one hr)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at h
  exact h

/-- For every $0 < q < 1$, the function $y \mapsto y \psi_q'(y)$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_mul_deriv_qDigamma_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (fun y : ℝ ↦ y * deriv (qDigamma q) y) (Set.Ioi 0) := by
  let t : ℝ := -Real.log q
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hq0 hq1)
  let φ : ℝ → ℝ := fun w ↦ w / (1 - Real.exp (-w))
  let g : ℕ → ℝ → ℝ := fun k u ↦
    φ (((k + 1 : ℕ) : ℝ) * t) * (u * Real.exp (-(((k + 1 : ℕ) : ℝ) * u)))
  let g' : ℕ → ℝ → ℝ := fun k u ↦
    φ (((k + 1 : ℕ) : ℝ) * t) * (1 - ((k + 1 : ℕ) : ℝ) * u) *
      Real.exp (-(((k + 1 : ℕ) : ℝ) * u))
  let G : ℝ → ℝ := fun u ↦ ∑' k : ℕ, g k u
  have hφ_bounds : ∀ k : ℕ, 1 ≤ φ (((k + 1 : ℕ) : ℝ) * t) ∧
      φ (((k + 1 : ℕ) : ℝ) * t) ≤ 1 + ((k + 1 : ℕ) : ℝ) * t := fun k ↦
    div_one_sub_exp_neg_bounds' (by positivity)
  have hG_deriv : ∀ u > 0, HasDerivAt G (∑' k : ℕ, g' k u) u ∧
      HasSum (fun k : ℕ ↦ g' k u) (∑' k : ℕ, g' k u) := by
    intro u hu
    let r₀ : ℝ := Real.exp (-(u / 2))
    have hr₀0 : 0 < r₀ := Real.exp_pos _
    have hr₀1 : r₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr₀_norm : ‖r₀‖ < 1 := by rw [Real.norm_of_nonneg hr₀0.le]; exact hr₀1
    let B : ℕ → ℝ := fun k ↦
      (1 + ((k + 1 : ℕ) : ℝ) * t) * (1 + 2 * u * ((k + 1 : ℕ) : ℝ)) * r₀ ^ (k + 1)
    have hB_sum : Summable B := by
      have hs (p : ℕ) : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ p * r₀ ^ (k + 1) :=
        (summable_pow_mul_geometric_of_norm_lt_one p hr₀_norm).comp_injective
          (add_left_injective 1)
      have hcomb : Summable fun k : ℕ ↦
          1 * (((k + 1 : ℕ) : ℝ) ^ 0 * r₀ ^ (k + 1)) +
            (t + 2 * u) * (((k + 1 : ℕ) : ℝ) ^ 1 * r₀ ^ (k + 1)) +
            (2 * u * t) * (((k + 1 : ℕ) : ℝ) ^ 2 * r₀ ^ (k + 1)) :=
        (((hs 0).mul_left 1).add ((hs 1).mul_left (t + 2 * u))).add ((hs 2).mul_left (2 * u * t))
      exact hcomb.congr fun k ↦ by dsimp only [B]; ring
    have hg_deriv : ∀ k : ℕ, ∀ v ∈ Set.Ioo (u / 2) (2 * u), HasDerivAt (g k) (g' k v) v := by
      intro k v _
      have hexp : HasDerivAt (fun w : ℝ ↦ Real.exp (-(((k + 1 : ℕ) : ℝ) * w)))
          (-((k + 1 : ℕ) : ℝ) * Real.exp (-(((k + 1 : ℕ) : ℝ) * v))) v := by
        have h1 := (((hasDerivAt_id v).const_mul ((k + 1 : ℕ) : ℝ)).neg).exp
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        dsimp only [id, Pi.neg_apply]
        ring
      have hprod := ((hasDerivAt_id v).mul hexp).const_mul (φ (((k + 1 : ℕ) : ℝ) * t))
      refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [g', id, Pi.mul_apply]
      ring
    have hg_bound : ∀ k : ℕ, ∀ v ∈ Set.Ioo (u / 2) (2 * u), ‖g' k v‖ ≤ B k := by
      intro k v hv
      have hm_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have hφ_nn : 0 ≤ φ (((k + 1 : ℕ) : ℝ) * t) := zero_le_one.trans (hφ_bounds k).1
      have hφ_le : φ (((k + 1 : ℕ) : ℝ) * t) ≤ 1 + ((k + 1 : ℕ) : ℝ) * t := (hφ_bounds k).2
      have hv_pos : 0 < v := (half_pos hu).trans hv.1
      have habs_lin : |1 - ((k + 1 : ℕ) : ℝ) * v| ≤ 1 + 2 * u * ((k + 1 : ℕ) : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith [hv.2]
      have hexp_le : Real.exp (-(((k + 1 : ℕ) : ℝ) * v)) ≤ r₀ ^ (k + 1) := by
        dsimp only [r₀]
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [hv.1])
      dsimp only [g', B]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hφ_nn,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (mul_le_mul hφ_le habs_lin (abs_nonneg _) (by positivity))
        hexp_le (Real.exp_nonneg _) (by positivity)
    have hsum_g : Summable fun k : ℕ ↦ g k u := by
      refine hB_sum.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      · have hφ_nn : 0 ≤ φ (((k + 1 : ℕ) : ℝ) * t) := zero_le_one.trans (hφ_bounds k).1
        dsimp only [g]; positivity
      · have hφ_le : φ (((k + 1 : ℕ) : ℝ) * t) ≤ 1 + ((k + 1 : ℕ) : ℝ) * t := (hφ_bounds k).2
        have hu_le : u ≤ 1 + 2 * u * ((k + 1 : ℕ) : ℝ) := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        have hexp_le : Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) ≤ r₀ ^ (k + 1) := by
          dsimp only [r₀]
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
        dsimp only [g, B]
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul hφ_le hu_le hu.le (by positivity))
          hexp_le (Real.exp_nonneg _) (by positivity)
    have hu_mem : u ∈ Set.Ioo (u / 2) (2 * u) := ⟨half_lt_self hu, by linarith⟩
    have hderiv := hasDerivAt_tsum_of_isPreconnected hB_sum isOpen_Ioo
      (convex_Ioo (u / 2) (2 * u)).isPreconnected hg_deriv hg_bound hu_mem hsum_g hu_mem
    have hsum_g' : Summable fun k : ℕ ↦ g' k u :=
      hB_sum.of_norm_bounded fun k ↦ hg_bound k u hu_mem
    exact ⟨hderiv, hsum_g'.hasSum⟩
  have hG_deriv_neg : ∀ u > 0, deriv G u < 0 := by
    intro u hu
    obtain ⟨hd, hsum_g'⟩ := hG_deriv u hu
    rw [hd.deriv]
    let C : ℝ := φ (t / u)
    have hC_pos : 0 < C := zero_lt_one.trans_le (div_one_sub_exp_neg_bounds' (div_pos ht hu)).1
    let r : ℝ := Real.exp (-u)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have hr_norm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0.le]; exact hr1
    have hs1 : HasSum (fun k : ℕ ↦ r ^ (k + 1)) (r / (1 - r)) :=
      hasSum_geometric_succ_of_lt_one hr0.le hr1
    have hs2 : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) (r / (1 - r) ^ 2) :=
      hasSum_coe_succ_mul_geometric_of_norm_lt_one hr_norm
    have hs_cmp :
        HasSum (fun k : ℕ ↦ C * (1 - ((k + 1 : ℕ) : ℝ) * u) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * u)))
          (C * (r / (1 - r) - u * (r / (1 - r) ^ 2))) := by
      have h := (hs1.sub (hs2.mul_left u)).mul_left C
      refine h.congr_fun fun k ↦ ?_
      have hrk : r ^ (k + 1) = Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrk]; ring
    have hterm_le : ∀ k : ℕ,
        g' k u ≤ C * (1 - ((k + 1 : ℕ) : ℝ) * u) * Real.exp (-(((k + 1 : ℕ) : ℝ) * u)) := by
      intro k
      dsimp only [g', C]
      set m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := by positivity
      have hexp_pos : 0 < Real.exp (-(m * u)) := Real.exp_pos _
      rcases lt_trichotomy (m * u) 1 with hlt | heq | hgt
      · have hmt_lt : m * t < t / u := by
          rw [lt_div_iff₀ hu]; nlinarith
        have hφ_lt : φ (m * t) < φ (t / u) :=
          strictMonoOn_div_one_sub_exp_neg' (mul_pos hm_pos ht) (div_pos ht hu) hmt_lt
        have h1 : 0 < (1 - m * u) * Real.exp (-(m * u)) := mul_pos (by linarith) hexp_pos
        nlinarith
      · rw [heq, sub_self, mul_zero, zero_mul, mul_zero, zero_mul]
      · have hmt_gt : t / u < m * t := by
          rw [div_lt_iff₀ hu]; nlinarith
        have hφ_gt : φ (t / u) < φ (m * t) :=
          strictMonoOn_div_one_sub_exp_neg' (div_pos ht hu) (mul_pos hm_pos ht) hmt_gt
        have h1 : (1 - m * u) * Real.exp (-(m * u)) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hexp_pos
        nlinarith
    let k₀ : ℕ := ⌊1 / u⌋₊ + 1
    have hterm_lt :
        g' k₀ u < C * (1 - ((k₀ + 1 : ℕ) : ℝ) * u) * Real.exp (-(((k₀ + 1 : ℕ) : ℝ) * u)) := by
      dsimp only [g', C]
      set m : ℝ := ((k₀ + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := by positivity
      have hfloor : 1 / u < m := by
        have h1 : 1 / u < (⌊1 / u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / u)
        dsimp only [m, k₀]; push_cast; linarith
      have hmu : 1 < m * u := by rwa [div_lt_iff₀ hu] at hfloor
      have hmt_gt : t / u < m * t := by rw [div_lt_iff₀ hu]; nlinarith
      have hφ_gt : φ (t / u) < φ (m * t) :=
        strictMonoOn_div_one_sub_exp_neg' (div_pos ht hu) (mul_pos hm_pos ht) hmt_gt
      have h1 : (1 - m * u) * Real.exp (-(m * u)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
      nlinarith
    have hsum_lt := hasSum_lt hterm_le hterm_lt hsum_g' hs_cmp
    have hcmp_neg : C * (r / (1 - r) - u * (r / (1 - r) ^ 2)) < 0 := by
      have h1r : 0 < 1 - r := sub_pos.mpr hr1
      have hrew : r / (1 - r) - u * (r / (1 - r) ^ 2) = r * (1 - r - u) / (1 - r) ^ 2 := by
        field_simp [h1r.ne']
      rw [hrew]
      have hexp_gt : -u + 1 < r := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
      have hnum_neg : r * (1 - r - u) < 0 := mul_neg_of_pos_of_neg hr0 (by linarith)
      exact mul_neg_of_pos_of_neg hC_pos (div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos h1r))
    linarith
  have hG_anti : StrictAntiOn G (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun u hu ↦ (hG_deriv u hu).1.continuousAt.continuousWithinAt)
      fun u hu ↦ by rw [interior_Ioi] at hu; exact hG_deriv_neg u hu
  have hrep : ∀ y > 0, y * deriv (qDigamma q) y = G (t * y) := by
    intro y hy
    rw [← iteratedDeriv_one, iteratedDeriv_qDigamma_lt_one hq0 hq1 (le_refl 1) hy,
      ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hqk : q ^ (k + 1) = Real.exp (-(((k + 1 : ℕ) : ℝ) * t)) := by
      rw [← Real.rpow_natCast q (k + 1), Real.rpow_def_of_pos hq0]
      dsimp only [t]; congr 1; ring
    have hqky : q ^ (((k + 1 : ℕ) : ℝ) * y) = Real.exp (-(((k + 1 : ℕ) : ℝ) * (t * y))) := by
      rw [Real.rpow_def_of_pos hq0]
      dsimp only [t]; congr 1; ring
    dsimp only [g, φ]
    rw [hqk, hqky, pow_one, show Real.log q ^ 2 = t ^ 2 by dsimp only [t]; ring]
    ring
  intro x hx y hy hxy
  dsimp only
  rw [hrep x hx, hrep y hy]
  exact hG_anti (mul_pos ht hx) (mul_pos ht hy) (mul_lt_mul_of_pos_left hxy ht)

/-- **Repaired first-order monotonicity**: for every $q > 0$, $0 < a < b$, and $\alpha \ge 0$ with
$\alpha a = \beta b$, the ratio `qGammaRatio q a b α β` is nonincreasing on $(0, \infty)$. -/
theorem antitoneOn_qGammaRatio {q a b α β : ℝ} (hq : 0 < q) (ha : 0 < a) (hab : a < b)
    (hα : 0 ≤ α) (hab_eq : α * a = β * b) :
    AntitoneOn (qGammaRatio q a b α β) (Set.Ioi 0) := by
  have hb : 0 < b := ha.trans hab
  have hlog := contDiffOn_log_qGammaRatio (α := α) (β := β) hq ha hb
  have hanti_log : AntitoneOn (fun x ↦ Real.log (qGammaRatio q a b α β x)) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hlog.continuousOn
      ((hlog.differentiableOn (by simp)).mono interior_subset) fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [deriv_log_qGammaRatio hq ha hb hx, ← hab_eq, ← mul_sub]
    have hmono : qDigamma q (a * x) ≤ qDigamma q (b * x) :=
      (strictMonoOn_qDigamma hq (mul_pos ha hx) (mul_pos hb hx)
        (mul_lt_mul_of_pos_right hab hx)).le
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα ha.le) (sub_nonpos.mpr hmono)
  intro x hx y hy hxy
  exact (Real.log_le_log_iff (qGammaRatio_pos hq ha hb hy) (qGammaRatio_pos hq ha hb hx)).mp
    (hanti_log hx hy hxy)

/-- **Repaired second-order log-convexity ($0 < q < 1$)**: for $0 < q < 1$, $0 < a < b$, and
$\alpha \ge 0$ with $\alpha a = \beta b$, the function
$x \mapsto \ln \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, x)$ is convex on $(0, \infty)$. -/
theorem convexOn_log_qGammaRatio_lt_one {q a b α β : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hab : a < b) (hα : 0 ≤ α) (hab_eq : α * a = β * b) :
    ConvexOn ℝ (Set.Ioi 0) (fun x ↦ Real.log (qGammaRatio q a b α β x)) := by
  have hb : 0 < b := ha.trans hab
  have hlog := contDiffOn_log_qGammaRatio (α := α) (β := β) hq0 ha hb
  have hd1 : DifferentiableOn ℝ (fun x ↦ Real.log (qGammaRatio q a b α β x)) (Set.Ioi 0) :=
    hlog.differentiableOn (by simp)
  have hd2 : DifferentiableOn ℝ (deriv (fun x ↦ Real.log (qGammaRatio q a b α β x))) (Set.Ioi 0) :=
    (hlog.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).differentiableOn (by simp)
  refine convexOn_of_deriv2_nonneg' (convex_Ioi 0) hd1 hd2 fun x hx ↦ ?_
  change 0 ≤ deriv (deriv (fun t ↦ Real.log (qGammaRatio q a b α β t))) x
  rw [deriv2_log_qGammaRatio hq0 ha hb hx]
  have hrew : α * a ^ 2 * deriv (qDigamma q) (a * x) - β * b ^ 2 * deriv (qDigamma q) (b * x) =
      (α * a / x) *
        ((a * x) * deriv (qDigamma q) (a * x) - (b * x) * deriv (qDigamma q) (b * x)) := by
    have h1 : α * a ^ 2 = α * a * a := by ring
    have h2 : β * b ^ 2 = β * b * b := by ring
    rw [h1, h2, ← hab_eq]
    have hxm : x ≠ 0 := hx.ne'
    field_simp [hxm]
  rw [hrew]
  have hanti := (strictAntiOn_mul_deriv_qDigamma_lt_one hq0 hq1 (mul_pos ha hx) (mul_pos hb hx)
    (mul_lt_mul_of_pos_right hab hx)).le
  exact mul_nonneg (div_nonneg (mul_nonneg hα ha.le) hx.le) (sub_nonneg.mpr hanti)

/-- **Repaired second-order log-convexity ($0 < q \le 1$)**: for $0 < q \le 1$, $0 < a < b$, and
$\alpha \ge 0$ with $\alpha a = \beta b$, the function
$x \mapsto \ln \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, x)$ is convex on $(0, \infty)$. -/
theorem convexOn_log_qGammaRatio_le_one {q a b α β : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (ha : 0 < a)
    (hab : a < b) (hα : 0 ≤ α) (hab_eq : α * a = β * b) :
    ConvexOn ℝ (Set.Ioi 0) (fun x ↦ Real.log (qGammaRatio q a b α β x)) := by
  rcases eq_or_lt_of_le hq1 with rfl | hlt
  · exact ((logCompletelyMonotoneOn_qGammaRatio_one_iff ha hab).mpr ⟨hα, hab_eq⟩).convexOn_log
      isOpen_Ioi (convex_Ioi 0)
  · exact convexOn_log_qGammaRatio_lt_one hq0 hlt ha hab hα hab_eq

/-! ### Section 5: All-Order Classification for $0 < q < 1$ and Counterexample -/

private lemma tendsto_mul_qDigamma_nhdsGT_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun y : ℝ ↦ y * qDigamma q y) (𝓝[>] 0) (𝓝 (-1)) := by
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
  have hcont : ContinuousAt (qDigamma q) 1 :=
    (contDiffOn_qDigamma hq0).continuousOn.continuousAt (isOpen_Ioi.mem_nhds zero_lt_one)
  have hterm1 : Tendsto (fun y : ℝ ↦ y * qDigamma q (y + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hadd : Tendsto (fun y : ℝ ↦ y + 1) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun y : ℝ ↦ y + 1 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul
      (hcont.tendsto.comp hadd)
  have hqpow : Tendsto (fun y : ℝ ↦ q ^ y) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun y : ℝ ↦ Real.exp (y * Real.log q) := by fun_prop
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
    simp only [zero_mul, Real.exp_zero] at h
    exact h.congr fun y ↦ (by rw [Real.rpow_def_of_pos hq0]; congr 1; ring)
  have hslope : Tendsto (fun y : ℝ ↦ (1 - Real.exp (y * Real.log q)) / y) (𝓝[>] 0)
      (𝓝 (-Real.log q)) := by
    have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (y * Real.log q)) (-Real.log q) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log q)).exp
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp)
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hy ↦
      Set.mem_compl_singleton_iff.mpr hy.ne'
    have hs := hd.tendsto_slope_zero.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (_hy : 0 < y)
    simp [div_eq_inv_mul]
  have hquot : Tendsto (fun y : ℝ ↦ y * Real.log q / (1 - q ^ y)) (𝓝[>] 0) (𝓝 (-1)) := by
    have h := (tendsto_const_nhds (x := Real.log q)).div hslope (neg_ne_zero.mpr hlogq_neg.ne)
    rw [div_neg_self hlogq_neg.ne] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    dsimp only [Pi.div_apply]
    rw [Real.rpow_def_of_pos hq0, mul_comm (Real.log q) y]
    have hden : 1 - Real.exp (y * Real.log q) ≠ 0 := by
      have : y * Real.log q < 0 := mul_neg_of_pos_of_neg hy hlogq_neg
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr this)).ne'
    field_simp [hy.ne', hden]
  have hcomb := hterm1.add (hqpow.mul hquot)
  rw [one_mul, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hrec := qDigamma_add_one_sub hq0 hq1.ne hy
  have h1 : y * qDigamma q (y + 1) - y * qDigamma q y =
      -(q ^ y * (y * Real.log q / (1 - q ^ y))) := by
    have h2 := congrArg (fun u ↦ y * u) hrec
    rw [mul_sub] at h2
    rw [h2]; ring
  linarith

private noncomputable def qSupportPt {q r : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hr : 0 < r)
    (k : ℕ) : ℝ≥0 :=
  ⟨((k + 1 : ℕ) : ℝ) * r * (-Real.log q),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le)
      (neg_pos.mpr (Real.log_neg hq0 hq1)).le⟩

private lemma representsLaplaceOnIoi_qSeriesMeasure {q c r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 ≤ c) (hr : 0 < r) :
    TauCeti.RepresentsLaplaceOnIoi
      (Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (c * (-Real.log q) / (1 - q ^ (k + 1))) •
          Measure.dirac (qSupportPt hq0 hq1 hr k))
      (fun x ↦ c * (-Real.log q) *
        ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (r * x)) / (1 - q ^ (k + 1))) := by
  have ht0 : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hwt_nn (k : ℕ) : 0 ≤ c * (-Real.log q) / (1 - q ^ (k + 1)) :=
    div_nonneg (mul_nonneg hc ht0.le)
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).le
  have hexp_eq (x : ℝ) (k : ℕ) :
      Real.exp (-(x * (qSupportPt hq0 hq1 hr k : ℝ))) = q ^ (((k + 1 : ℕ) : ℝ) * (r * x)) := by
    rw [Real.rpow_def_of_pos hq0]
    change Real.exp (-(x * (((k + 1 : ℕ) : ℝ) * r * (-Real.log q)))) = _
    congr 1; ring
  refine TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [integrable_sum_dirac_iff fun _ ↦ ENNReal.ofReal_ne_top]
    have hs := (summable_pow_mul_rpow_div_one_sub_pow hq0 hq1 0 (mul_pos hr hx)).mul_left
      (c * (-Real.log q))
    refine hs.congr fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (hwt_nn k), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      hexp_eq x k, pow_zero, one_mul]
    ring
  · rw [TauCeti.laplaceTransform_apply, integral_sum_dirac fun _ ↦ ENNReal.ofReal_ne_top,
      ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.toReal_ofReal (hwt_nn k), smul_eq_mul, hexp_eq x k]
    ring

/-- **All-order classification for $0 < q < 1$**: for $0 < q < 1$, $0 < a < b$, and
$\alpha, \beta \in \mathbb{R}$, the $q$-gamma power ratio
$x \mapsto \Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$ is logarithmically completely monotonic on
$(0, \infty)$ if and only if $\alpha = 0$ and $\beta = 0$. -/
theorem logCompletelyMonotoneOn_qGammaRatio_lt_one_iff {q a b α β : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ha : 0 < a) (hab : a < b) :
    LogCompletelyMonotoneOn (qGammaRatio q a b α β) (Set.Ioi 0) ↔ α = 0 ∧ β = 0 := by
  have hb : 0 < b := ha.trans hab
  constructor
  · intro hf
    let g : ℝ → ℝ := fun x ↦ -deriv (fun t ↦ Real.log (qGammaRatio q a b α β t)) x
    have hg_eq : ∀ x > 0, g x = -α * a * qDigamma q (a * x) + β * b * qDigamma q (b * x) := by
      intro x hx
      dsimp only [g]
      rw [deriv_log_qGammaRatio hq0 ha hb hx]; ring
    have hg_nn : ∀ x > 0, 0 ≤ g x := fun x hx ↦
      neg_nonneg.mpr (hf.deriv_log_nonpos isOpen_Ioi hx)
    have hg_cm : TauCeti.IsCompletelyMonotoneOnIoi g :=
      completelyMonotoneOn_Ioi_iff_isCompletelyMonotoneOnIoi.mp
        ((logCompletelyMonotoneOn_iff_completelyMonotoneOn_neg_deriv_log isOpen_Ioi).mp hf).2.2
    obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hg_cm
    -- Step 1: let x → +∞ to obtain α * a ≤ β * b.
    have hlog1q_pos : 0 < -Real.log (1 - q) :=
      neg_pos.mpr (Real.log_neg (sub_pos.mpr hq1) (by linarith))
    have hab_le : α * a ≤ β * b := by
      have ha_top : Tendsto (fun x : ℝ ↦ a * x) atTop atTop := tendsto_id.const_mul_atTop ha
      have hb_top : Tendsto (fun x : ℝ ↦ b * x) atTop atTop := tendsto_id.const_mul_atTop hb
      have htend : Tendsto g atTop (𝓝 ((β * b - α * a) * (-Real.log (1 - q)))) := by
        have h1 := (((tendsto_qDigamma_atTop hq0 hq1).comp ha_top).const_mul (-α * a)).add
          (((tendsto_qDigamma_atTop hq0 hq1).comp hb_top).const_mul (β * b))
        rw [show -α * a * -Real.log (1 - q) + β * b * -Real.log (1 - q) =
            (β * b - α * a) * (-Real.log (1 - q)) by ring] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (hg_eq x hx).symm
      have hge := ge_of_tendsto htend
        (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hg_nn x hx)
      have hdiff_nn : 0 ≤ β * b - α * a := nonneg_of_mul_nonneg_left hge hlog1q_pos
      linarith
    -- Step 2: multiply g x by x and let x → 0⁺ to obtain β ≤ α.
    have hβα : β ≤ α := by
      have htend : Tendsto (fun x : ℝ ↦ x * g x) (𝓝[>] 0) (𝓝 (α - β)) := by
        have h1 := (((tendsto_mul_qDigamma_nhdsGT_zero hq0 hq1).comp
            (tendsto_const_mul_nhdsGT_zero ha)).const_mul (-α)).add
          (((tendsto_mul_qDigamma_nhdsGT_zero hq0 hq1).comp
            (tendsto_const_mul_nhdsGT_zero hb)).const_mul β)
        rw [show -α * (-1) + β * (-1) = α - β by ring] at h1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        dsimp only [Function.comp_apply]
        rw [hg_eq x hx]; ring
      have hge := ge_of_tendsto htend
        (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
            exact mul_nonneg hx.le (hg_nn x hx))
      linarith
    -- Step 3: deduce either α = β = 0 or 0 < α ∧ 0 < β; eliminate the positive case by Laplace
    -- uniqueness at the first negative atom p₁ = b * (-log q).
    rcases lt_trichotomy β 0 with hβ_neg | rfl | hβ_pos
    · rcases le_or_gt 0 α with hα_nn | hα_neg
      · exfalso; nlinarith
      · exfalso; nlinarith
    · exact ⟨by nlinarith, rfl⟩
    · exfalso
      have hα_pos : 0 < α := hβ_pos.trans_le hβα
      let t₀ : ℝ := -Real.log q
      have ht₀ : 0 < t₀ := neg_pos.mpr (Real.log_neg hq0 hq1)
      let c₀ : ℝ≥0 := ⟨(β * b - α * a) * (-Real.log (1 - q)),
        mul_nonneg (sub_nonneg.mpr hab_le) hlog1q_pos.le⟩
      let ν_pos : Measure ℝ≥0 := Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (α * a * t₀ / (1 - q ^ (k + 1))) •
          Measure.dirac (qSupportPt hq0 hq1 ha k)
      let ν_neg : Measure ℝ≥0 := Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (β * b * t₀ / (1 - q ^ (k + 1))) •
          Measure.dirac (qSupportPt hq0 hq1 hb k)
      have hν_pos := representsLaplaceOnIoi_qSeriesMeasure hq0 hq1 (mul_nonneg hα_pos.le ha.le) ha
      have hν_neg := representsLaplaceOnIoi_qSeriesMeasure hq0 hq1 (mul_nonneg hβ_pos.le hb.le) hb
      have hc₀_rep : TauCeti.RepresentsLaplaceOnIoi ((c₀ : ℝ≥0∞) • Measure.dirac 0)
          (fun _ ↦ (c₀ : ℝ)) := by
        have h := ((TauCeti.representsLaplace_dirac 0).smul c₀).representsLaplaceOnIoi
        exact h.congr fun _ _ ↦ by simp
      have h_lhs := hμ.add hν_neg
      have h_rhs := hc₀_rep.add hν_pos
      have h_eqOn : Set.EqOn
          (g + fun x ↦ β * b * t₀ *
            ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (b * x)) / (1 - q ^ (k + 1)))
          ((fun _ ↦ (c₀ : ℝ)) + fun x ↦ α * a * t₀ *
            ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (a * x)) / (1 - q ^ (k + 1)))
          (Set.Ioi 0) := by
        intro x (hx : 0 < x)
        simp only [Pi.add_apply]
        rw [hg_eq x hx, qDigamma_eq_tsum_pow_mul hq0 hq1 (mul_pos ha hx),
          qDigamma_eq_tsum_pow_mul hq0 hq1 (mul_pos hb hx)]
        change -α * a * (-Real.log (1 - q) + Real.log q *
            ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (a * x)) / (1 - q ^ (k + 1))) +
          β * b * (-Real.log (1 - q) + Real.log q *
            ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (b * x)) / (1 - q ^ (k + 1))) +
          β * b * (-Real.log q) *
            ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (b * x)) / (1 - q ^ (k + 1)) =
          (β * b - α * a) * (-Real.log (1 - q)) +
          α * a * (-Real.log q) *
            ∑' k : ℕ, q ^ (((k + 1 : ℕ) : ℝ) * (a * x)) / (1 - q ^ (k + 1))
        ring
      have hmeas_eq : μ + ν_neg = (c₀ : ℝ≥0∞) • Measure.dirac 0 + ν_pos :=
        (h_lhs.congr h_eqOn.symm).unique h_rhs
      let p₁ : ℝ≥0 := qSupportPt hq0 hq1 hb 0
      have hp₁_ne : p₁ ≠ 0 := by
        intro h0
        have hval : ((0 + 1 : ℕ) : ℝ) * b * (-Real.log q) = 0 :=
          congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) h0
        have hpos : 0 < ((0 + 1 : ℕ) : ℝ) * b * (-Real.log q) := by positivity
        linarith
      have hmeas_p₁ := congrArg (fun m : Measure ℝ≥0 ↦ m {p₁}) hmeas_eq
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (MeasurableSet.singleton p₁), Set.indicator_of_notMem
          (Set.notMem_singleton_iff.mpr hp₁_ne.symm), mul_zero, zero_add] at hmeas_p₁
      have hlhs_ge : ENNReal.ofReal (β * b * t₀ / (1 - q)) ≤ (μ + ν_neg) {p₁} := by
        calc
          ENNReal.ofReal (β * b * t₀ / (1 - q))
              = ENNReal.ofReal (β * b * t₀ / (1 - q ^ (0 + 1))) *
                  Measure.dirac (qSupportPt hq0 hq1 hb 0) {p₁} := by
                simp [p₁]
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (β * b * t₀ / (1 - q ^ (k + 1))) *
                  Measure.dirac (qSupportPt hq0 hq1 hb k) {p₁} :=
                le_tsum (f := fun k : ℕ ↦
                  ENNReal.ofReal (β * b * t₀ / (1 - q ^ (k + 1))) *
                    Measure.dirac (qSupportPt hq0 hq1 hb k) {p₁}) 0
          _ = ν_neg {p₁} := by
                dsimp only [ν_neg]
                rw [Measure.sum_apply _ (MeasurableSet.singleton p₁)]
                rfl
          _ ≤ μ {p₁} + ν_neg {p₁} := le_add_self
          _ = (μ + ν_neg) {p₁} := rfl
      have hν_pos_eval : ν_pos {p₁} =
          ∑' k : ℕ, ENNReal.ofReal (α * a * t₀ / (1 - q ^ (k + 1))) *
            Measure.dirac (qSupportPt hq0 hq1 ha k) {p₁} := by
        dsimp only [ν_pos]
        rw [Measure.sum_apply _ (MeasurableSet.singleton p₁)]
        rfl
      have hrhs_lt : ν_pos {p₁} < ENNReal.ofReal (β * b * t₀ / (1 - q)) := by
        have h1q : 0 < 1 - q := sub_pos.mpr hq1
        have hnum_pos : 0 < β * b * t₀ / (1 - q) := by positivity
        by_cases hhit : ∃ k : ℕ, qSupportPt hq0 hq1 ha k = p₁
        · obtain ⟨k, hk⟩ := hhit
          have htsum_single : ν_pos {p₁} = ENNReal.ofReal (α * a * t₀ / (1 - q ^ (k + 1))) := by
            rw [hν_pos_eval, tsum_eq_single k]
            · simp [hk]
            · intro j hjk
              have hne : qSupportPt hq0 hq1 ha j ≠ p₁ := by
                intro hj
                have heq : qSupportPt hq0 hq1 ha j = qSupportPt hq0 hq1 ha k := hj.trans hk.symm
                have hval : ((j + 1 : ℕ) : ℝ) * a * (-Real.log q) =
                    ((k + 1 : ℕ) : ℝ) * a * (-Real.log q) :=
                  congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) heq
                have hcast : ((j + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) :=
                  mul_right_cancel₀ (mul_pos ha ht₀).ne' (by linarith)
                exact hjk (Nat.succ.inj (by exact_mod_cast hcast))
              simp [Measure.dirac_apply' _ (MeasurableSet.singleton p₁), hne]
          rw [htsum_single]
          have hval_k : ((k + 1 : ℕ) : ℝ) * a * (-Real.log q) =
              ((0 + 1 : ℕ) : ℝ) * b * (-Real.log q) :=
            congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) hk
          have hkb : ((k + 1 : ℕ) : ℝ) * a = b := by
            have h1 := mul_right_cancel₀ ht₀.ne' hval_k
            simpa using h1
          have hk_ge : 1 ≤ k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            simp at hkb
            linarith
          have hqk_lt : q ^ (k + 1) < q := by
            simpa using pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega : 1 < k + 1)
          have hden_lt : 1 - q < 1 - q ^ (k + 1) := by linarith
          have hden_pos : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
          have hval_lt : α * a * t₀ / (1 - q ^ (k + 1)) < β * b * t₀ / (1 - q) := by
            calc
              α * a * t₀ / (1 - q ^ (k + 1))
                  ≤ β * b * t₀ / (1 - q ^ (k + 1)) :=
                    div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
              _ < β * b * t₀ / (1 - q) :=
                  div_lt_div_of_pos_left (by positivity) h1q hden_lt
          exact (ENNReal.ofReal_lt_ofReal_iff hnum_pos).mpr hval_lt
        · push Not at hhit
          have hzero : ν_pos {p₁} = 0 := by
            rw [hν_pos_eval]
            refine tsum_eq_zero_iff.mpr fun k ↦ ?_
            simp [Measure.dirac_apply' _ (MeasurableSet.singleton p₁), hhit k]
          rw [hzero]
          exact ENNReal.ofReal_pos.mpr hnum_pos
      have : (μ + ν_neg) {p₁} = ν_pos {p₁} := by
        simpa [FunLike.coe_add, Pi.add_apply] using hmeas_p₁
      exact (hlhs_ge.trans_lt (this ▸ hrhs_lt)).false
  · rintro ⟨rfl, rfl⟩
    refine (logCompletelyMonotoneOn_const zero_lt_one (Set.Ioi 0)).congr isOpen_Ioi fun x _ ↦ ?_
    simp [qGammaRatio_def]

/-- Explicit counterexample showing that for $q = 1/2$, $a = 1$, $b = 2$, $\alpha = 2$, and
$\beta = 1$ (which satisfy $0 < q < 1$, $0 < a < b$, $\alpha \ge 0$, and $\alpha a = \beta b$),
the function $x \mapsto \Gamma_{1/2}(x)^2 / \Gamma_{1/2}(2x)$ is not logarithmically completely
monotonic on $(0, \infty)$. -/
theorem not_logCompletelyMonotoneOn_qGammaRatio_half :
    ¬ LogCompletelyMonotoneOn (qGammaRatio (1 / 2) 1 2 2 1) (Set.Ioi 0) := by
  rw [logCompletelyMonotoneOn_qGammaRatio_lt_one_iff (by norm_num) (by norm_num)
    zero_lt_one one_lt_two]
  norm_num

/-! ### Section 6: Two-Sided $q$-Gamma Ratio Inequalities -/

/-- Upper bound of the $q$-gamma ratio inequality: for all $q > 0$, $0 < a < b$,
$\alpha, \beta \ge 0$ with $\alpha a = \beta b$, and $0 < x_1 < x$,
$\frac{\Gamma_q(b x_1)^\beta}{\Gamma_q(a x_1)^\alpha}
\frac{\Gamma_q(a x)^\alpha}{\Gamma_q(b x)^\beta} \le 1$. -/
theorem qGammaRatio_div_le_one {q a b α β x₁ x : ℝ} (hq : 0 < q) (ha : 0 < a) (hab : a < b)
    (hα : 0 ≤ α) (_hβ : 0 ≤ β) (hab_eq : α * a = β * b) (hx₁ : 0 < x₁) (hxx₁ : x₁ < x) :
    (qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
      (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β) ≤ 1 := by
  have hb : 0 < b := ha.trans hab
  have hx : 0 < x := hx₁.trans hxx₁
  have hle := antitoneOn_qGammaRatio hq ha hab hα hab_eq hx₁ hx hxx₁.le
  have hpos₁ : 0 < qGammaRatio q a b α β x₁ := qGammaRatio_pos hq ha hb hx₁
  have hdiv : qGammaRatio q a b α β x / qGammaRatio q a b α β x₁ ≤ 1 :=
    (div_le_one hpos₁).mpr hle
  have hrew : (qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
        (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β) =
      qGammaRatio q a b α β x / qGammaRatio q a b α β x₁ := by
    rw [qGammaRatio_def, qGammaRatio_def, div_div_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
    ring
  rwa [hrew]

private lemma exp_mul_sub_qDigamma_le_of_convexOn_log {q a b α β x₁ x : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hab_eq : α * a = β * b) (hx₁ : 0 < x₁) (hxx₁ : x₁ < x)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ Real.log (qGammaRatio q a b α β t))) :
    Real.exp (α * a * (x - x₁) * (qDigamma q (a * x₁) - qDigamma q (b * x₁))) ≤
      (qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
        (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β) := by
  have hx : 0 < x := hx₁.trans hxx₁
  have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hx₁) (Set.mem_Ioi.mpr hx) hxx₁
    (hasDerivAt_log_qGammaRatio hq ha hb hx₁)
  rw [slope_def_field] at hslope
  have hsub_pos : 0 < x - x₁ := sub_pos.mpr hxx₁
  have hmul := mul_le_mul_of_nonneg_right hslope hsub_pos.le
  rw [div_mul_cancel₀ _ hsub_pos.ne'] at hmul
  have hexp_le :
      α * a * (x - x₁) * (qDigamma q (a * x₁) - qDigamma q (b * x₁)) ≤
        Real.log (qGammaRatio q a b α β x) - Real.log (qGammaRatio q a b α β x₁) := by
    have hrew : α * a * (x - x₁) * (qDigamma q (a * x₁) - qDigamma q (b * x₁)) =
        (α * a * qDigamma q (a * x₁) - β * b * qDigamma q (b * x₁)) * (x - x₁) := by
      rw [← hab_eq]; ring
    rwa [hrew]
  have hpos_x := qGammaRatio_pos (α := α) (β := β) hq ha hb hx
  have hpos_x₁ := qGammaRatio_pos (α := α) (β := β) hq ha hb hx₁
  have hlog_eq : Real.log (qGammaRatio q a b α β x) - Real.log (qGammaRatio q a b α β x₁) =
      Real.log ((qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
        (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β)) := by
    rw [← Real.log_div hpos_x.ne' hpos_x₁.ne']
    congr 1
    rw [qGammaRatio_def, qGammaRatio_def, div_div_eq_mul_div]
    ring
  rw [hlog_eq] at hexp_le
  have hquot_pos : 0 < (qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
      (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β) := by
    have h1 := qGammaReal_pos hq (mul_pos hb hx₁)
    have h2 := qGammaReal_pos hq (mul_pos ha hx₁)
    have h3 := qGammaReal_pos hq (mul_pos ha hx)
    have h4 := qGammaReal_pos hq (mul_pos hb hx)
    exact mul_pos (div_pos (Real.rpow_pos_of_pos h1 β) (Real.rpow_pos_of_pos h2 α))
      (div_pos (Real.rpow_pos_of_pos h3 α) (Real.rpow_pos_of_pos h4 β))
  simpa [Real.exp_log hquot_pos] using Real.exp_le_exp.mpr hexp_le

/-- **Sharp two-sided $q$-gamma ratio inequality ($0 < q \le 1$)**: for $0 < q \le 1$,
$0 < a < b$, $\alpha, \beta \ge 0$ with $\alpha a = \beta b$, and $0 < x_1 < x$,
$\exp(\alpha a (x - x_1)(\psi_q(a x_1) - \psi_q(b x_1))) \le
\frac{\Gamma_q(b x_1)^\beta}{\Gamma_q(a x_1)^\alpha}
\frac{\Gamma_q(a x)^\alpha}{\Gamma_q(b x)^\beta} \le 1$. -/
theorem exp_mul_sub_qDigamma_le_qGammaRatio_and_le_one {q a b α β x₁ x : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (ha : 0 < a) (hab : a < b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hab_eq : α * a = β * b) (hx₁ : 0 < x₁) (hxx₁ : x₁ < x) :
    Real.exp (α * a * (x - x₁) * (qDigamma q (a * x₁) - qDigamma q (b * x₁))) ≤
      (qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
        (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β) ∧
      (qGammaReal q (b * x₁) ^ β / qGammaReal q (a * x₁) ^ α) *
        (qGammaReal q (a * x) ^ α / qGammaReal q (b * x) ^ β) ≤ 1 :=
  ⟨exp_mul_sub_qDigamma_le_of_convexOn_log hq0 ha (ha.trans hab) hab_eq hx₁ hxx₁
      (convexOn_log_qGammaRatio_le_one hq0 hq1 ha hab hα hab_eq),
    qGammaRatio_div_le_one hq0 ha hab hα hβ hab_eq hx₁ hxx₁⟩

/-- Upper bound $\Gamma_q(n)^2 / \Gamma_q(2n) \le 1$ for every $q > 0$ and integer $n \ge 1$. -/
theorem qGammaReal_sq_div_two_mul_le_one {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) :
    qGammaReal q (n : ℝ) ^ 2 / qGammaReal q (2 * (n : ℝ)) ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp [qGammaReal_one_right hq, qGammaReal_two_right hq]
  · have h := qGammaRatio_div_le_one hq zero_lt_one one_lt_two (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1) (by ring : (2 : ℝ) * 1 = 1 * 2) zero_lt_one
      (by exact_mod_cast hn1 : (1 : ℝ) < (n : ℝ))
    simpa [qGammaReal_one_right hq, qGammaReal_two_right hq, Real.rpow_two, Real.rpow_one] using h

/-- **Sharp two-sided integer $q$-gamma ratio inequality ($0 < q < 1$)**: for $0 < q < 1$ and
every integer $n \ge 1$,
$\exp\!\left(2 q (n - 1) \frac{\ln q}{1 - q}\right) \le \frac{\Gamma_q(n)^2}{\Gamma_q(2n)} \le 1$.
-/
theorem exp_le_qGammaReal_sq_div_two_mul_and_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    Real.exp (2 * q * ((n : ℝ) - 1) * (Real.log q / (1 - q))) ≤
      qGammaReal q (n : ℝ) ^ 2 / qGammaReal q (2 * (n : ℝ)) ∧
      qGammaReal q (n : ℝ) ^ 2 / qGammaReal q (2 * (n : ℝ)) ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn1
  · simp [qGammaReal_one_right hq0, qGammaReal_two_right hq0]
  · have h := exp_mul_sub_qDigamma_le_qGammaRatio_and_le_one hq0 hq1.le zero_lt_one one_lt_two
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) (by ring : (2 : ℝ) * 1 = 1 * 2)
      zero_lt_one (by exact_mod_cast hn1 : (1 : ℝ) < (n : ℝ))
    have hrec := qDigamma_add_one_sub hq0 hq1.ne zero_lt_one
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_one] at hrec
    have hdiff : qDigamma q 1 - qDigamma q 2 = q / (1 - q) * Real.log q := by linarith
    have hexp : 2 * 1 * ((n : ℝ) - 1) * (qDigamma q (1 * 1) - qDigamma q (2 * 1)) =
        2 * q * ((n : ℝ) - 1) * (Real.log q / (1 - q)) := by
      rw [mul_one, mul_one, hdiff]; ring
    rw [hexp] at h
    simpa [qGammaReal_one_right hq0, qGammaReal_two_right hq0, Real.rpow_two, Real.rpow_one] using h

/-! ### Section 7: Concrete $q = 2$ Counterexamples and Repaired $q > 1$ Monotonicity -/

/-- Exact evaluation $\Gamma_2(4) = 21$. -/
theorem qGammaReal_two_four : qGammaReal 2 4 = 21 := by
  have h := qGammaReal_natCast_add_one_eq_prod two_pos (by norm_num : (2 : ℝ) ≠ 1) 3
  norm_num [Finset.prod_range_succ] at h
  exact h

/-- Explicit $q = 2$, $n = 2$ counterexample refuting the lower bound of the integer $q$-gamma
ratio inequality for $q > 1$: the left-hand side equals $1 / 16$ while
$\Gamma_2(2)^2 / \Gamma_2(4) = 1 / 21 < 1 / 16$. -/
theorem not_cor2_666_lower_bound_two :
    ¬ Real.exp (2 * (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (Real.log 2 / (1 - 2))) ≤
      qGammaReal 2 (2 : ℕ) ^ 2 / qGammaReal 2 (2 * (2 : ℕ)) := by
  have hlhs : Real.exp (2 * (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (Real.log 2 / (1 - 2))) = 1 / 16 := by
    have hexp : 2 * (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (Real.log 2 / (1 - 2)) =
        -((4 : ℕ) * Real.log 2) := by
      push_cast; ring
    rw [hexp, Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
    norm_num
  have hrhs : qGammaReal 2 (2 : ℕ) ^ 2 / qGammaReal 2 (2 * (2 : ℕ)) = 1 / 21 := by
    have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4, Nat.cast_ofNat, qGammaReal_two_right two_pos, qGammaReal_two_four]
    norm_num
  rw [hlhs, hrhs]
  norm_num

/-- Explicit $q = 2$ counterexample refuting the general $q$-gamma ratio lower bound at
$a = 1$, $b = 2$, $\alpha = 2$, $\beta = 1$, $x_1 = 1$, and $x = 2$. -/
theorem not_cor2_555_lower_bound_two :
    ¬ Real.exp ((2 : ℝ) * 1 * (2 - 1) * (qDigamma 2 (1 * 1) - qDigamma 2 (2 * 1))) ≤
      (qGammaReal 2 (2 * 1) ^ (1 : ℝ) / qGammaReal 2 (1 * 1) ^ (2 : ℝ)) *
        (qGammaReal 2 (1 * 2) ^ (2 : ℝ) / qGammaReal 2 (2 * 2) ^ (1 : ℝ)) := by
  have hrec := qDigamma_add_one_sub two_pos (by norm_num : (2 : ℝ) ≠ 1) zero_lt_one
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_one] at hrec
  have hdiff : qDigamma 2 1 - qDigamma 2 2 = -2 * Real.log 2 := by
    have h1 : -((2 : ℝ) / (1 - 2)) * Real.log 2 = 2 * Real.log 2 := by ring
    linarith
  have hlhs : Real.exp ((2 : ℝ) * 1 * (2 - 1) * (qDigamma 2 (1 * 1) - qDigamma 2 (2 * 1))) =
      Real.exp (2 * (2 : ℝ) * (((2 : ℕ) : ℝ) - 1) * (Real.log 2 / (1 - 2))) := by
    rw [mul_one, mul_one, hdiff]
    congr 1; push_cast; ring
  have hrhs : (qGammaReal 2 (2 * 1) ^ (1 : ℝ) / qGammaReal 2 (1 * 1) ^ (2 : ℝ)) *
        (qGammaReal 2 (1 * 2) ^ (2 : ℝ) / qGammaReal 2 (2 * 2) ^ (1 : ℝ)) =
      qGammaReal 2 (2 : ℕ) ^ 2 / qGammaReal 2 (2 * (2 : ℕ)) := by
    simp [qGammaReal_one_right two_pos, qGammaReal_two_right two_pos, Real.rpow_one]
  rw [hlhs, hrhs]
  exact not_cor2_666_lower_bound_two

/-- For $q = 2$, $x \mapsto \ln \mathrm{qGammaRatio}(2, 1, 2, 2, 1, x)$ is not convex on
$(0, \infty)$. -/
theorem not_convexOn_log_qGammaRatio_two :
    ¬ ConvexOn ℝ (Set.Ioi 0) (fun x ↦ Real.log (qGammaRatio 2 1 2 2 1 x)) := fun hconv ↦
  not_cor2_555_lower_bound_two
    (exp_mul_sub_qDigamma_le_of_convexOn_log two_pos zero_lt_one two_pos
      (by ring : (2 : ℝ) * 1 = 1 * 2) zero_lt_one one_lt_two hconv)

/-- For $q = 2$, `qGammaRatio 2 1 2 2 1` is not logarithmically completely monotonic on
$(0, \infty)$. -/
theorem not_logCompletelyMonotoneOn_qGammaRatio_two :
    ¬ LogCompletelyMonotoneOn (qGammaRatio 2 1 2 2 1) (Set.Ioi 0) := fun hcm ↦
  not_convexOn_log_qGammaRatio_two (hcm.convexOn_log isOpen_Ioi (convex_Ioi 0))

/-- Base-inversion compensation identity: for $q, a, b, x > 0$ and $\alpha a = \beta b$,
$q^{\alpha a (b - a) x^2 / 2} \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, x) =
q^{\alpha - \beta} \mathrm{qGammaRatio}(1/q, a, b, \alpha, \beta, x)$. -/
theorem rpow_mul_qGammaRatio_eq_inv {q a b α β x : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hab_eq : α * a = β * b) (hx : 0 < x) :
    q ^ (α * a * (b - a) * x ^ 2 / 2) * qGammaRatio q a b α β x =
      q ^ (α - β) * qGammaRatio (1 / q) a b α β x := by
  have hinv : 0 < 1 / q := one_div_pos.mpr hq
  have hax : 0 < a * x := mul_pos ha hx
  have hbx : 0 < b * x := mul_pos hb hx
  have hga : 0 < qGammaReal (1 / q) (a * x) := qGammaReal_pos hinv hax
  have hgb : 0 < qGammaReal (1 / q) (b * x) := qGammaReal_pos hinv hbx
  rw [qGammaRatio_def, qGammaRatio_def, qGammaReal_eq_rpow_mul_inv hq hax,
    qGammaReal_eq_rpow_mul_inv hq hbx,
    Real.mul_rpow (Real.rpow_pos_of_pos hq _).le hga.le,
    Real.mul_rpow (Real.rpow_pos_of_pos hq _).le hgb.le,
    ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
  have hmul :
      q ^ (α * a * (b - a) * x ^ 2 / 2) *
          (q ^ ((a * x - 1) * (a * x - 2) / 2 * α) * qGammaReal (1 / q) (a * x) ^ α /
            (q ^ ((b * x - 1) * (b * x - 2) / 2 * β) * qGammaReal (1 / q) (b * x) ^ β)) =
        (q ^ (α * a * (b - a) * x ^ 2 / 2) * q ^ ((a * x - 1) * (a * x - 2) / 2 * α) /
            q ^ ((b * x - 1) * (b * x - 2) / 2 * β)) *
          (qGammaReal (1 / q) (a * x) ^ α / qGammaReal (1 / q) (b * x) ^ β) := by
    ring
  rw [hmul, ← Real.rpow_add hq, ← Real.rpow_sub hq]
  congr 2
  have hlin : α * a * x = β * b * x := by rw [hab_eq]
  have hquad : β * b ^ 2 = α * a * b := by rw [sq, ← mul_assoc, ← hab_eq]
  linear_combination (-(3 : ℝ) / 2) * hlin - ((1 : ℝ) / 2 * x ^ 2) * hquad

/-- **Repaired first-order monotonicity ($q > 1$)**: for $q > 1$, $0 < a < b$, and $\alpha \ge 0$
with $\alpha a = \beta b$, the compensated ratio
$x \mapsto q^{\alpha a (b - a) x^2 / 2} \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, x)$ is
nonincreasing on $(0, \infty)$. -/
theorem antitoneOn_rpow_mul_qGammaRatio_gt_one {q a b α β : ℝ} (hq : 1 < q) (ha : 0 < a)
    (hab : a < b) (hα : 0 ≤ α) (hab_eq : α * a = β * b) :
    AntitoneOn
      (fun x ↦ q ^ (α * a * (b - a) * x ^ 2 / 2) * qGammaRatio q a b α β x) (Set.Ioi 0) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hb : 0 < b := ha.trans hab
  intro x hx y hy hxy
  dsimp only
  rw [rpow_mul_qGammaRatio_eq_inv hq0 ha hb hab_eq hx,
    rpow_mul_qGammaRatio_eq_inv hq0 ha hb hab_eq hy]
  exact mul_le_mul_of_nonneg_left
    (antitoneOn_qGammaRatio (one_div_pos.mpr hq0) ha hab hα hab_eq hx hy hxy)
    (Real.rpow_pos_of_pos hq0 _).le

/-- **Repaired second-order log-convexity ($q > 1$)**: for $q > 1$, $0 < a < b$, and $\alpha \ge 0$
with $\alpha a = \beta b$, the function
$x \mapsto \ln(q^{\alpha a (b - a) x^2 / 2} \mathrm{qGammaRatio}(q, a, b, \alpha, \beta, x))$ is
convex on $(0, \infty)$. -/
theorem convexOn_log_rpow_mul_qGammaRatio_gt_one {q a b α β : ℝ} (hq : 1 < q) (ha : 0 < a)
    (hab : a < b) (hα : 0 ≤ α) (hab_eq : α * a = β * b) :
    ConvexOn ℝ (Set.Ioi 0)
      (fun x ↦ Real.log (q ^ (α * a * (b - a) * x ^ 2 / 2) * qGammaRatio q a b α β x)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hinv0 : 0 < 1 / q := one_div_pos.mpr hq0
  have hinv1 : 1 / q < 1 := (div_lt_one hq0).mpr hq
  have hb : 0 < b := ha.trans hab
  have hconv_inv : ConvexOn ℝ (Set.Ioi 0)
      (fun x ↦ (α - β) * Real.log q + Real.log (qGammaRatio (1 / q) a b α β x)) :=
    (convexOn_const ((α - β) * Real.log q) (convex_Ioi 0)).add
      (convexOn_log_qGammaRatio_lt_one hinv0 hinv1 ha hab hα hab_eq)
  refine hconv_inv.congr fun x hx ↦ ?_
  dsimp only
  rw [rpow_mul_qGammaRatio_eq_inv hq0 ha hb hab_eq hx,
    Real.log_mul (Real.rpow_pos_of_pos hq0 _).ne' (qGammaRatio_pos hinv0 ha hb hx).ne',
    Real.log_rpow hq0]

end Papers.arxiv_1511_07156

end
