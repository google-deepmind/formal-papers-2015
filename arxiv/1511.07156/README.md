# Formalization of `arXiv:1511.07156v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khaled Mehrez, *"Logarithmically completely monotontic functions related
the $q-$gamma and the $q-$digamma functions with applications"* (`arXiv:1511.07156v2`, 2015-11-23),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex`
(`arXiv:1511.07156v2`, 2015-11-23).

### 1. Theorem 1 (Section 3, lines 197–251): All-Order vs. First- and Second-Order Monotonicity for $0 < q < 1$

- **Compiled statement**: For $0 < q < 1$ and $0 < a < b$, the function
  $x \mapsto \Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$ is logarithmically completely monotonic on
  $(0, \infty)$ if and only if $\alpha \ge 0$ and $\alpha a = \beta b$.
- **Note**: On line 248 of the proof, Alzer's monotonicity result for the classical
  polygamma functions $x \mapsto x^n |\psi^{(n)}(x)|$ (Lemma 1) is applied to the
  $q$-polygamma functions $\psi_q^{(n)}$. While $y \mapsto y \psi_q'(y)$ is strictly decreasing on
  $(0, \infty)$ for $0 < q < 1$ (`strictAntiOn_mul_deriv_qDigamma_lt_one`), giving first-order
  antitonicity and second-order logarithmic convexity on $(0, \infty)$ whenever $\alpha \ge 0$
  and $\alpha a = \beta b$, logarithmic complete monotonicity of all orders fails for every
  $0 < q < 1$ whenever $(\alpha, \beta) \ne (0, 0)$ (for instance, via uniqueness of the Laplace
  representing measure for $-(\ln \mathrm{qGammaRatio})'$).
- **Counterexample and formalization**:
  - `Papers.arxiv_1511_07156.logCompletelyMonotoneOn_qGammaRatio_lt_one_iff` proves that for
    $0 < q < 1$ and $0 < a < b$, `qGammaRatio q a b α β` is logarithmically completely monotonic
    on $(0, \infty)$ if and only if $\alpha = 0$ and $\beta = 0$.
  - `Papers.arxiv_1511_07156.not_logCompletelyMonotoneOn_qGammaRatio_half` gives an explicit
    counterexample at $(q, a, b, \alpha, \beta) = (1/2, 1, 2, 2, 1)$.
  - `Papers.arxiv_1511_07156.antitoneOn_qGammaRatio` and
    `Papers.arxiv_1511_07156.convexOn_log_qGammaRatio_lt_one` formalize the valid first- and
    second-order consequences under $\alpha \ge 0$ and $\alpha a = \beta b$.

### 2. Corollary 1 and Corollary 2 (Eqs. (18)–(19), Section 3, lines 252–284): Quadratic Inversion Term for $q > 1$

- **Compiled statements**:
  - Corollary 1 states that for $q > 1$, $0 < a < b$, $\alpha \ge 0$, and $\alpha a = \beta b$,
    $\Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$ is logarithmically completely monotonic on
    $(0, \infty)$, citing the inversion formula Eq. (9).
  - Corollary 2 states the two-sided bounds Eq. (18) and Eq. (19) for all $q > 0$.
- **Note**: Under $\alpha a = \beta b$, the base-inversion identity Eq. (4) introduces
  a quadratic factor (`rpow_mul_qGammaRatio_eq_inv`):
  $$q^{\alpha a (b - a) x^2 / 2} \frac{\Gamma_q(ax)^\alpha}{\Gamma_q(bx)^\beta}
    = q^{\alpha - \beta} \frac{\Gamma_{1/q}(ax)^\alpha}{\Gamma_{1/q}(bx)^\beta}.$$
  Differentiating $\ln(\Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta)$ twice adds the negative constant
  $\alpha a (a - b) \ln q < 0$ when $\alpha > 0$, $a < b$, and $q > 1$, so neither log-convexity
  nor logarithmic complete monotonicity holds for $q > 1$, and the lower bounds in Eq. (18)
  and Eq. (19) fail for $q > 1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_1511_07156.not_cor2_666_lower_bound_two` proves that at $q = 2$, $n = 2$, the
    left-hand side of Eq. (19) is $\exp(-4 \ln 2) = 1/16$ while
    $\Gamma_2(2)^2 / \Gamma_2(4) = 1/21 < 1/16$ (`qGammaReal_two_four`).
  - `Papers.arxiv_1511_07156.not_cor2_555_lower_bound_two`,
    `Papers.arxiv_1511_07156.not_convexOn_log_qGammaRatio_two`, and
    `Papers.arxiv_1511_07156.not_logCompletelyMonotoneOn_qGammaRatio_two` establish concrete
    refutations at $(q, a, b, \alpha, \beta) = (2, 1, 2, 2, 1)$.
  - `Papers.arxiv_1511_07156.qGammaRatio_div_le_one` and
    `Papers.arxiv_1511_07156.qGammaReal_sq_div_two_mul_le_one` prove the upper bounds for all
    $q > 0$; `Papers.arxiv_1511_07156.exp_mul_sub_qDigamma_le_qGammaRatio_and_le_one` and
    `Papers.arxiv_1511_07156.exp_le_qGammaReal_sq_div_two_mul_and_le_one` prove the full
    two-sided inequalities for $0 < q \le 1$ (and $0 < q < 1$); and
    `Papers.arxiv_1511_07156.antitoneOn_rpow_mul_qGammaRatio_gt_one` and
    `Papers.arxiv_1511_07156.convexOn_log_rpow_mul_qGammaRatio_gt_one` restore antitonicity and
    log-convexity for $q > 1$ after multiplying by $q^{\alpha a (b - a) x^2 / 2}$.

### 3. Corollary 3 (Eq. (24), Section 3, lines 503–519): Denominator Variable and Domain Lower Bound

- **Compiled statement**: Eq. (24) prints
  $$[\psi_q(2)]^{a-1} \le \frac{[\psi_q(u+1)]^a}{\psi_q(a(x-1)+2)}$$
  for $a > 1$ and $u > -2/a + 1$, whereas line 518 substitutes $x = a(u - 1) + 2$.
- **Note**: First, the denominator argument should be $a(u - 1) + 2$ rather than
  $a(x - 1) + 2$. Second, because Theorem 3 establishes positivity and
  logarithmic complete monotonicity of $1 / \psi_q$ on $(x_0(q), \infty)$ where
  $x_0(q) \in (1, 2)$ is the unique positive zero of $\psi_q$, the domain $u > -2/a + 1$ permits
  $a(u - 1) + 2 \in (0, x_0(q))$, where $\psi_q(a(u - 1) + 2) < 0$ and the inequality fails.
- **Counterexample and formalization**:
  - `Papers.arxiv_1511_07156.qDigamma_cor3_counterexample_half` provides a concrete counterexample
    at $q = 1/2$, $a = 2$, $u = 1/2$ (where $u > 0 = -2/a + 1$ yet $a(u - 1) + 2 = 1 < x_0(1/2)$),
    and `Papers.arxiv_1511_07156.not_rpow_qDigamma_two_le_div_of_unamended_domain` shows that
    such counterexamples exist for every $q > 0$.
  - `Papers.arxiv_1511_07156.rpow_qDigamma_two_le_div` proves the sharp corrected inequality on
    $u > 1 + (x_0(q) - 2) / a$ (with specialization `rpow_qDigamma_two_le_div_of_one_le` to all
    $u \ge 1$).

### 4. Remark 1 (Eq. (25), Section 3, lines 520–528): Exponent on $\psi_q(2)$

- **Compiled statement**: Eq. (25) (line 526) states
  $$\psi_q^2(2)\psi_q(2n) \le \left[\frac{\ln q}{1 - q}\gamma_q - \ln q\,H_{n,q}\right]^2, \quad n \in \mathbb{N}.$$
- **Note**: Setting $a = 2$ and $u = n \ge 1$ in Eq. (24) produces the exponent
  $a - 1 = 1$ on $\psi_q(2)$, not $2$. Whenever $\psi_q(2) > 1$ (for instance, for all $q > e^2$,
  since $\psi_q(2) = \psi_{1/q}(2) + \frac{1}{2}\ln q > 1$), $\psi_q(2)^2 > \psi_q(2)$ and the
  inequality fails.
- **Counterexample and formalization**:
  - `Papers.arxiv_1511_07156.qDigamma_rem1_counterexample_eight` and
    `Papers.arxiv_1511_07156.not_qDigamma_two_sq_mul_qDigamma_two_mul_le` refute the squared
    factor at $q = 8$, $n = 1$.
  - `Papers.arxiv_1511_07156.qDigamma_two_mul_qDigamma_two_mul_le` proves the corrected inequality
    $\psi_q(2)\,\psi_q(2n) \le \left(\frac{\ln q}{1 - q}\gamma_q - \ln q\,H_{n,q}\right)^2$ for
    all $q > 0$, $q \ne 1$, and $n \ge 1$.

### 5. Minor Display Misprints with Unaffected Statements

- **Section 1, line 107**: In the second $q > 1$ series for $\psi_q(x)$, the denominator prints
  $1 - q^{-kx}$ instead of $1 - q^{-k}$ (`qDigamma_eq_tsum_gt_one`).
- **Section 1, line 132 (Eq. (8))**: In the alternating derivative series for $\psi_q^{(n+1)}(x)$
  ($0 < q < 1$), the prefactor prints $(\ln q)^{n+2}$ rather than
  $(-\ln q)^{n+2} = (-1)^n (\ln q)^{n+2}$ and the upper summation limit prints $n$ rather than
  $\infty$ (`iteratedDeriv_qDigamma_lt_one`).
- **Section 3, lines 485 and 497 (proof of Theorem 2)**: The integral display on line 485 omits
  $t^{n-1}$ in the integrand (`neg_one_pow_mul_iteratedDeriv_log_mehrezG_eq_integral`), and line 497
  prints a plus sign in $1/2^n - 1/((n+1)2^{n-1})$; the statement of Theorem 2 itself
  (`logCompletelyMonotoneOn_mehrezG`) holds as stated and is proved directly.

## Source & Attribution

- **Title**: *Logarithmically completely monotontic functions related the $q-$gamma and the $q-$digamma functions with applications*
- **Author(s)**: Khaled Mehrez
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1511.07156 (`arXiv:1511.07156v2`); arXiv math.CA (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

- Every formalizable definition, lemma, theorem, corollary, and remark in the compiled LaTeX source
  (`main.tex`, `arXiv:1511.07156v2`) is formalized inside
  `namespace Papers.arxiv_1511_07156` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- Four mathematical discrepancies in the preprint (all-order logarithmic complete monotonicity of
  $\Gamma_q(ax)^\alpha / \Gamma_q(bx)^\beta$ for $0 < q < 1$, failure of log-convexity and the
  lower ratio bounds for $q > 1$, the denominator variable and lower domain bound in Corollary 3,
  and the exponent on $\psi_q(2)$ in Remark 1) are documented in
  `## Formalization Notes` with compiling counterexamples and adjusted formulations.

## Module Structure

- [Papers/arxiv_1511_07156/CompletelyMonotoneLemmas.lean](Papers/arxiv_1511_07156/CompletelyMonotoneLemmas.lean):
  complete, strictly complete, and logarithmically complete monotonicity (`LogCompletelyMonotoneOn`,
  `StrictlyCompletelyMonotoneOn`), Berg's theorem (`LogCompletelyMonotoneOn.completelyMonotoneOn`),
  Alzer's polygamma monotonicity characterization (`antitoneOn_rpow_mul_abs_polygamma_iff`),
  monotone l'Hôpital rules (`monotoneOn_div_sub_endpoints_of_deriv_div`), logarithmic complete
  monotonicity of $1/f$ (`logCompletelyMonotoneOn_one_div_Ioi`), and Kimberling's
  super-multiplicativity inequality (`kimberling_mul_le`).
- [Papers/arxiv_1511_07156/QGammaDigamma.lean](Papers/arxiv_1511_07156/QGammaDigamma.lean):
  real $q$-gamma function (`qGammaReal`) and real $q$-digamma function (`qDigamma`) for $q > 0$,
  product, series, and discrete-measure (`qDiscreteMeasure`) representations, base-inversion
  identities, $q \to 1^\pm$ limits, $q$-Legendre duplication (`qDigamma_two_mul`), complete
  monotonicity of $\psi_q'$ (`isCompletelyMonotoneOnIoi_deriv_qDigamma`), and the unique positive
  zero $x_0(q) \in (1, 2)$ (`qDigammaZero`, `existsUnique_qDigamma_zero`).
- [Papers/arxiv_1511_07156/QGammaRatio.lean](Papers/arxiv_1511_07156/QGammaRatio.lean):
  strict complete monotonicity of $\psi_q'$ (`strictlyCompletelyMonotoneOn_deriv_qDigamma`),
  classical $q = 1$ Alzer–Berg characterization (`logCompletelyMonotoneOn_qGammaRatio_one_iff`),
  repaired antitonicity and log-convexity of `qGammaRatio` for $0 < q \le 1$
  (`antitoneOn_qGammaRatio`, `convexOn_log_qGammaRatio_le_one`), all-order classification for
  $0 < q < 1$ (`logCompletelyMonotoneOn_qGammaRatio_lt_one_iff`) and counterexample
  (`not_logCompletelyMonotoneOn_qGammaRatio_half`), two-sided ratio bounds
  (`exp_mul_sub_qDigamma_le_qGammaRatio_and_le_one`,
  `exp_le_qGammaReal_sq_div_two_mul_and_le_one`), and $q > 1$ counterexamples and quadratic-factor
  repairs (`rpow_mul_qGammaRatio_eq_inv`, `antitoneOn_rpow_mul_qGammaRatio_gt_one`,
  `convexOn_log_rpow_mul_qGammaRatio_gt_one`).
- [Papers/arxiv_1511_07156/MainApplications.lean](Papers/arxiv_1511_07156/MainApplications.lean):
  logarithmic complete monotonicity of $g_\beta(q; x)$ (`logCompletelyMonotoneOn_mehrezG`) and
  $1/\psi_q(x)$ on $(x_0(q), \infty)$ (`logCompletelyMonotoneOn_one_div_qDigamma`), weighted
  geometric-mean and sharp quotient inequalities for $\psi_q$ (`rpow_qDigamma_mul_rpow_le`,
  `rpow_qDigamma_two_le_div`), $q$-Euler–Mascheroni and $q$-harmonic number inequalities
  (`qDigamma_natCast_add_one`, `qDigamma_two_mul_qDigamma_two_mul_le`), logarithmic complete
  monotonicity of $\Gamma_q$ on $(0, x_0(q))$ (`logCompletelyMonotoneOn_qGammaReal_Ioo_qDigammaZero`),
  and $\Gamma_q(x + 1)\Gamma_q(y + 1) \le \Gamma_q(x + y + 2)$ for $x, y \in (0, 1)$
  (`qGammaReal_add_one_mul_le`).
- `## Formalization Notes`:
  statement discrepancies, counterexamples, and repairs.
