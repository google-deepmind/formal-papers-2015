# Formalization of `arXiv:1504.01964v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No statement discrepancies were found in `robust-lamw-approx.tex` (`arXiv:1504.01964v1`, submitted April 8, 2015). All formalizable mathematical statements, identities, derivative formulas, asymptotic behaviors, and algorithmic error bounds in the paper hold unconditionally as stated and are formalized under standard Lean axioms in `Papers/arxiv_1504_01964/`.

### Scope Notes

- **Strengthened domain on the 4-iteration error bound**: In Section 3 (`robust-lamw-approx.tex`, lines 404–407), the paper states that for arguments in $-10^6 \le x \le 10^6$, four iterations of Halley's method initialized at $y_0(x)$ reduce the absolute error $|y_4(x) - g(x)|$ to less than $10^{-80}$. Our formalization proves the stronger uniform result $|y_4(x) - g(x)| < 10^{-80}$ for **all** $x \in \mathbb{R}$ (`Papers.arxiv_1504_01964.abs_halleyIter_four_sub_lt_ten_pow_neg_eighty`), which immediately implies the bound on $[-10^6, 10^6]$.
- **Machine-arithmetic implementation remarks**: Qualitative remarks concerning language-specific floating-point overflow/underflow thresholds and single-evaluation caching of $e^{y_n}$ per iteration (Section 1, lines 154–167; Section 3, lines 394–396) are software-engineering observations rather than real-analysis theorems; their underlying mathematical properties (bijectivity on $\mathbb{R}$ without exponential overflow in the transformed coordinate $y + e^y = x$, denominator positivity without subtraction cancellation, residual stopping certificate $|y - g(x)| \le |y + e^y - x|$, and Kuki's fixed-iteration non-test) are formalized in `ImplicitModel.lean`, `HalleyIteration.lean`, and `HalleyConvergence.lean`.

## Source & Attribution

- **Title**: *A Robust Approximation to a Lambert-Type Function*
- **Author(s)**: Ken Roberts
- **Copyright**: Copyright © 2015 Ken Roberts (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1504.01964 (`arXiv:1504.01964v1`); arXiv math.NA (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Ken Roberts's note *A Robust Approximation to a Lambert-Type Function* (`arXiv:1504.01964v1`, submitted April 8, 2015), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `PaperLib.Analysis.SpecialFunctions.PrincipalLambertW`.

### Formalized Results

1. **Implicit Diode/Solar-Cell Equation & Coordinate Transformation (`Papers.arxiv_1504_01964.ImplicitModel`)**:
   - Defines $g(x) = \log(W_0(e^x))$ (`logLambertWExp`) on $\mathbb{R}$ and the explicit solution $U = \frac{1}{b}\log\bigl(\frac{1}{a} W_0(a e^V)\bigr)$ (`solarExplicit`) for $a e^{b U} + b U = V$ with $a, b > 0$.
   - Formalizes the real branch classification of $y e^y = x$ across $x < -e^{-1}$, $x = -e^{-1}$, $-e^{-1} < x < 0$, and $x > 0$ (`lambertW_real_branches_classification`).
   - Proves the bijective composition structure $g = \log \circ W_0 \circ \exp \colon \mathbb{R} \xrightarrow{\sim} \mathbb{R}$ (`bijOn_exp_Ioi`, `bijOn_lambertW_Ioi`, `bijOn_log_Ioi`, `bijective_logLambertWExp`), the exact equivalence $g(x) = y \iff y + e^y = x$ (`logLambertWExp_add_exp`, `logLambertWExp_add_exp_self`, `logLambertWExp_eq_iff`, `existsUnique_add_exp_eq`), special values such as $g(1) = 0$ (`logLambertWExp_one`), the coordinate-change equivalence $a e^{b U} + b U = V \iff U = \frac{1}{b}(g(V + \log a) - \log a)$ (`solarExplicit_eq_logLambertWExp`, `solarExplicit_eq_iff`), and joint real analyticity and $C^\infty$-smoothness in $(a, b, V)$ and $V$ (`analyticAt_solarExplicit_uncurry`, `analyticOnNhd_solarExplicit`, `contDiff_solarExplicit`).

2. **Derivatives, Concavity, Kuki Contraction & Asymptotics (`Papers.arxiv_1504_01964.AnalyticProperties`)**:
   - Proves the first and second derivative identities $g'(x) = \frac{1}{1 + e^{g(x)}} \in (0, 1)$ (`hasStrictDerivAt_logLambertWExp`, `deriv_logLambertWExp`, `deriv_logLambertWExp_pos`, `deriv_logLambertWExp_lt_one`) and $g''(x) = -\frac{e^{g(x)} g'(x)}{(1 + e^{g(x)})^2} < 0$ (`hasDerivAt_deriv_logLambertWExp`, `second_deriv_logLambertWExp`, `second_deriv_logLambertWExp_neg`).
   - Establishes strict monotonicity (`strictMono_logLambertWExp`), strict concavity (`strictConcaveOn_logLambertWExp`), and Kuki's global 1-Lipschitz contraction property $|g(x_1) - g(x_2)| \le |x_1 - x_2|$ (`lipschitzWith_one_logLambertWExp`, `abs_logLambertWExp_sub_le`, `abs_logLambertWExp_sub_lt`).
   - Proves the asymptotic behaviors $g(x) - x \to 0$ and $g'(x) \to 1$ as $x \to -\infty$, and $g(x) - \log x \to 0$ and $g'(x) \to 0$ as $x \to +\infty$, together with quantitative upper/lower enclosures (`logLambertWExp_lt_self`, `logLambertWExp_lt_log`, `log_sub_logLambertWExp_le_exp_neg_one`, `tendsto_logLambertWExp_sub_atBot`, `isEquivalent_logLambertWExp_id_atBot`, `tendsto_logLambertWExp_sub_log_atTop`, `isEquivalent_logLambertWExp_log_atTop`, `tendsto_deriv_logLambertWExp_atBot`, `tendsto_deriv_logLambertWExp_atTop`).

3. **Halley Iteration & Piecewise Initial Estimate (`Papers.arxiv_1504_01964.HalleyIteration`)**:
   - Formalizes the target residual $h_x(y) = y + e^y - x$ (`residualLogW`), its derivatives $h_x'(y) = 1 + e^y > 0$ and $h_x''(y) = e^y > 0$, and the a posteriori residual stopping certificate $|y - g(x)| \le |y + e^y - x|$ (`abs_sub_logLambertWExp_le_abs_residualLogW`).
   - Defines the specialized Halley step `halleyStepLogW`, proves positivity of the denominator $D(x, y) = 2(1 + e^y)^2 - (y + e^y - x)e^y > 0$ and absence of subtraction cancellation (`halleyDenomLogW_pos_of_sub_le_four`, `second_term_lt_first_term_of_sub_le_two`, `halleyDenomLogW_ge_of_le_logLambertWExp`), and derives the exact algebraic error recurrence (`halleyStepLogW_sub_logLambertWExp_eq`).
   - Defines the continuous piecewise-linear/logarithmic initial estimate $y_0(x)$ (`initialEstimate`, `lipschitzWith_one_initialEstimate`, `continuous_initialEstimate`) and proves the uniform global initial error bound $|y_0(x) - g(x)| \le \frac{8}{25}$ across all $x \in \mathbb{R}$ (`abs_initialEstimate_sub_logLambertWExp_le`).

4. **Cubic Convergence & Kuki's Non-Test (`Papers.arxiv_1504_01964.HalleyConvergence`)**:
   - Proves fourth-order Taylor remainder bounds (`halley_RA_bound`, `halley_RB_bound`), local and global single-step cubic contractions (`abs_halleyStepLogW_sub_le_two_fifths_cube`, `abs_halleyStepLogW_sub_le_twenty_fifth_cube`, `abs_halleyStepLogW_sub_le_tenth_cube`), super-exponential error decay $|y_n(x) - g(x)| \le (1/60)^{3^{n-1}}$ (`abs_halleyIter_sub_le_pow`), and unconditional convergence $y_n(x) \to g(x)$ as $n \to \infty$ (`tendsto_halleyIter_logLambertWExp`).
   - Formalizes Kuki's fixed-iteration convergence non-test (`kuki_fixed_iteration_non_test`).

5. **Quantitative Four-Iteration $10^{-80}$ Error Bound (`Papers.arxiv_1504_01964.HalleyQuantitativeLower`, `Papers.arxiv_1504_01964.HalleyQuantitative`)**:
   - Proves that four iterations of Halley's method reduce the absolute error $|y_4(x) - g(x)|$ below $10^{-80}$ on $e^{g(x)} \le 4$ (`abs_halleyIter_four_of_le_four`) and for all $x \in \mathbb{R}$ (`abs_halleyIter_four_sub_lt_ten_pow_neg_eighty`), generalizing the paper's bound on $-10^6 \le x \le 10^6$.

## Module Map

- `Papers/arxiv_1504_01964/ImplicitModel.lean`: implicit/explicit equations, real branch classification, bijective composition, and analyticity.
- `Papers/arxiv_1504_01964/AnalyticProperties.lean`: derivatives, concavity, contraction property, and asymptotics.
- `Papers/arxiv_1504_01964/HalleyIteration.lean`: target residual, Halley update, denominator non-cancellation, and piecewise initial estimate.
- `Papers/arxiv_1504_01964/HalleyConvergence.lean`: cubic convergence rates and Kuki's convergence non-test.
- `Papers/arxiv_1504_01964/HalleyQuantitativeLower.lean`: single-step cubic contraction lemmas and quantitative 4-iteration $10^{-80}$ bound on $e^{g(x)} \le 4$.
- `Papers/arxiv_1504_01964/HalleyQuantitative.lean`: upper-regime ($e^{g(x)} > 4$) quantitative 4-iteration bound and global $10^{-80}$ error bound across $\mathbb{R}$.
