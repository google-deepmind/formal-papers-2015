# The Odd Generalized Exponential Gompertz Distribution

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Odd Generalized Exponential Gompertz Distribution* by M. A. El-Damcese, Abdelfattah Mustafa, B. S. El-Desouky, and M. E. Mustafa (`arXiv:1507.06400v3`).

## Source & Attribution

- **Title**: *The Odd Generalized Exponential Gompertz Distribution* (cataloged on arXiv as *The Odd Generalized Exponential Gompertz*)
- **Author(s)**: M. A. El-Damcese, Abdelfattah Mustafa, B. S. El-Desouky, M. E. Mustafa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1507.06400v3 (`arXiv:1507.06400v3`, submitted 2015-07-23, revised 2015-10-27; arXiv math.ST (2015); compiled TeX source `OGE-G.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [`README.md`](README.md) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical mathematical carriers**: The $\mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ model is constructed directly on `ℝ`, `ENNReal`, and `MeasureTheory.Measure ℝ` via `MeasureTheory.Measure.withDensity`, connected to `TauCeti.Probability.gompertzMeasure` (`oddGenExpCDF_gompertz_eq_ogeGCDF`) and `TauCeti.Probability.uniformMeasure` (`ogeGMeasure_eq_map_uniformMeasure`), with measure-theoretic CDFs (`ProbabilityTheory.cdf`), quantile functions (`ProbabilityTheory.quantile`), densities (`MeasureTheory.HasPDF`), order-statistic pushforwards (`TauCeti.Probability.orderStatistic`), exponential moment sets (`ProbabilityTheory.integrableExpSet`), and $4 \times 4$ observed Fisher information matrices (`Matrix (Fin 4) (Fin 4) ℝ`).
- **Scope of empirical data-analysis outputs**: All deductive results across Sections 1–5 and the exact dataset model and algebraic/positivity theorems on the 50-device Aarset (1987) failure-time sample (`Table 1`) in Section 6 are formalized in full. In Section 6, the comparative numerical optimization tables (Tables 2 and 3: numerically fitted MLE point estimates, log-likelihood values, AIC, AICC, BIC, and K-S goodness-of-fit statistics across six distributions), the floating-point covariance matrix inverse and 95% confidence bounds, and the illustrative numerical plots (Figures 1–7; the arXiv source package contains `OGE-G.tex` without separate raster image files) are empirical data-analysis summaries rather than formal mathematical theorems.
- **Source discrepancies repaired**: Three mathematical discrepancies identified in the compiled TeX manuscript (Theorem 3.1's divergent termwise moment integrals and 5-fold series; the sign of $\sum_{i=1}^n \tau(x_i, \lambda, c)$ in the $c$-score equations; and the inner exponent in the reduced $\hat{\lambda}$-normal equation) are accompanied by formal Lean counterexamples on valid intended-domain inputs and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`OGE-G.tex`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Top-level umbrella export | [`Papers/arxiv_1507_06400.lean`](Papers/arxiv_1507_06400/) | Public re-export of all six formalization modules |
| Sections 1–2, Eqs. `(1.1)`–`(1.2)`, `(2.1)`–`(2.4)` | [`Basic.lean`](Papers/arxiv_1507_06400/Basic.lean) | `geCDF`, `oddGenExpCDF`, `ogeGCDF`, `ogeGPDFReal`, `ogeGPDF`, `ogeGMeasure`, `ogeGSurvival`, `ogeGHazard`, `ogeGQuantile`, Gompertz composition (`oddGenExpCDF_gompertz_eq_ogeGCDF`), derivatives (`hasDerivAt_ogeGCDF`), strict monotonicity, tail limits, probability measure (`isProbabilityMeasure_ogeGMeasure`), uniform pushforward, and `HasPDF` characterization |
| Sections 3.1–3.2, Eqs. `(3.1)`–`(3.4)` | [`QuantileAndMode.lean`](Papers/arxiv_1507_06400/QuantileAndMode.lean) | `ogeGMedian`, `ogeGCDF_ogeGMedian`, `quantile_ogeGMeasure`, `median_ogeGMeasure`, strict monotonicity and continuity of quantiles, `ogeGModeEq`, `hasDerivAt_ogeGPDFReal`, `deriv_ogeGPDFReal_eq_zero_iff`, `hasDerivAt_log_ogeGPDFReal`, boundary limits, `exists_isMaxOn_ogeGPDFReal`, and interior mode existence (`exists_mode_of_one_lt_beta`) |
| Section 3.3, Theorem 3.1, Eqs. `(3.5)`–`(3.7)` | [`Moments.lean`](Papers/arxiv_1507_06400/Moments.lean) | Global exponential integrability (`integrable_exp_mul_id_ogeGMeasure`, `integrableExpSet_id_ogeGMeasure`), natural moments (`integrable_pow_ogeGMeasure`, `ogeGMoment`), quantile/exponential integral formulas, convergent binomial-mixture series (`hasSum_ogeGMoment`), and Theorem 3.1 counterexample (`not_integrableOn_paper_moment_integrand`, `ogeGPaperMomentSeries_ne_ogeGMoment`) |
| Section 4, Eqs. `(4.1)`–`(4.4)` | [`OrderStatistics.lean`](Papers/arxiv_1507_06400/OrderStatistics.lean) | `ogeGOrderStatBetaPDF`, `ogeGOrderStatWeight`, `ogeGOrderStatMixturePDF`, algebraic beta-to-mixture expansion (`ogeGOrderStatBetaPDF_eq_mixturePDF`), normalization (`sum_ogeGOrderStatWeight_eq_one`, `integral_ogeGOrderStatMixturePDF`), and i.i.d. order-statistic CDF, pushforward law, and Lebesgue density (`cdf_orderStatistic_ogeGMeasure`, `hasPDF_orderStatistic_ogeG`, `pdf_orderStatistic_ogeG`) |
| Section 5.1, Eqs. `(5.1)`–`(5.14)` | [`Estimation.lean`](Papers/arxiv_1507_06400/Estimation.lean) | `ogeGLikelihood`, `ogeGLogLikelihood`, score vector (`ogeGScoreBeta`, `ogeGScoreAlpha`, `ogeGScoreLam`, `ogeGScoreC`), exact `HasDerivAt`/`deriv` identities, closed-form profile estimator `ogeGBetaHat` (`ogeGBetaHat_pos`), reduced normal equation equivalence (`ogeGNormalEqs_iff_reduced`), and counterexamples (`ogeGScoreCPaper_ne_deriv`, `ogeGReducedLamEqPaper_ne`, `ogeGScoreLam_betaHat_ne_paper`) |
| Sections 5.2 & 6, Eq. `(5.15)` & `Table 1` | [`FisherInformation.lean`](Papers/arxiv_1507_06400/FisherInformation.lean) | All ten second partial derivatives (`ogeGHessBetaBeta`–`ogeGHessCC`), 16 second-order `HasDerivAt`/`deriv` theorems, all 6 mixed-partial symmetry identities, symmetric observed Fisher information matrix `ogeGObservedInfoMatrix` (`ogeGObservedInfoMatrix_isSymm`), `ogeGConfidenceInterval`, and the 50-device Aarset (1987) dataset `aarsetData` (`aarsetData_pos`, `aarsetData_monotone`, `ogeGLikelihood_aarsetData_pos`, `ogeGLogLikelihood_aarsetData_eq`, `ogeGObservedInfoMatrix_aarsetData_transpose`) |
| Source discrepancies | [`## Formalization Notes`](#formalization-notes) | Detailed mathematical analysis, Lean counterexamples, and amended statements for the three source discrepancies |

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled TeX source `OGE-G.tex` of *The Odd Generalized Exponential Gompertz Distribution* by M. A. El-Damcese, Abdelfattah Mustafa, B. S. El-Desouky, and M. E. Mustafa (`arXiv:1507.06400v3`, submitted 2015-07-23, revised 2015-10-27), together with compiling Lean 4 counterexamples on genuine intended-domain inputs and sharp amended statements.

---

### 1. Moment Series Expansion and Termwise Integration (Section 3.3, Theorem 3.1)

- **Source location**: `OGE-G.tex`, Section 3.3 (Theorem 3.1, lines 227–327, `Eqs. (3.5)–(3.7)`).
- **Compiled source statement**: Theorem 3.1 asserts that for $X \sim \mathrm{OGE\text{-}G}(\alpha, \lambda, c, \beta)$ with $\alpha, \lambda, c, \beta > 0$ and $r \ge 0$, the $r$-th raw moment $\mu_r' = \int_0^\infty x^r f(x)\,dx$ is given by the five-fold series
  $$\mu_r' = \sum_{i=0}^\infty \sum_{j=0}^\infty \sum_{k=0}^j \sum_{\ell=0}^\infty \sum_{m=0}^\ell (-1)^{i+j+k+m} \binom{\beta-1}{i}\binom{\ell}{m}\binom{j}{k} \frac{\alpha^{j+1}\beta\lambda^{\ell+1}(i+1)^j (j-k+1)^\ell r!}{c^{\ell+r+1} j! \ell! (\ell - m + 1)^{r+1}}.$$
- **Note**:
  1. Expanding both nested exponentials in the integrand and interchanging summation with Lebesgue integration over $(0, \infty)$ (lines 290–308) produces inner integrals $\int_0^\infty x^r e^{c(\ell - m + 1)x}\,dx$ for integers $0 \le m \le \ell$. Since $c > 0$ and $\ell - m + 1 \ge 1$, the integrand grows exponentially as $x \to \infty$ and is not integrable on $(0, \infty)$ for any $r \in \mathbb{N}$ or $0 \le m \le \ell$.
  2. Lines 314–316 then evaluate that divergent integral via a sign-inverted Gamma formula $\Gamma(z) = x^z \int_0^\infty e^{tx} t^{z-1}\,dt$ (omitting the minus sign in $e^{-tx}$), substituting $r! / (c(\ell - m + 1))^{r+1}$.
  3. Even when summed iteratively in the stated index order, the resulting five-fold series does not equal $\mu_r'$: at the valid positive parameters $\alpha = \lambda = c = \beta = 1$ and order $r = 0$, the series evaluates to $\int_0^1 e^{1 - t - e^{-t}}\,dt = e^{1 - e^{-1}} - 1 < 1$, whereas $\mu_0' = \int d\mathrm{ogeGMeasure}(1, 1, 1, 1) = 1$.
- **Lean counterexamples ([`Moments.lean`](Papers/arxiv_1507_06400/Moments.lean))**:
  - `Papers.arxiv_1507_06400.not_integrableOn_paper_moment_integrand`: proves `¬ IntegrableOn (fun x : ℝ ↦ x ^ r * Real.exp (c * ((l - m + 1 : ℕ) : ℝ) * x)) (Set.Ioi 0) volume` for every $c > 0$, $r \in \mathbb{N}$, and $m \le \ell$.
  - `Papers.arxiv_1507_06400.ogeGPaperMomentSeries_one_zero_eq`, `ogeGPaperMomentSeries_one_zero_eq_exp`, `ogeGPaperMomentSeries_one_zero_lt_one`, and `ogeGPaperMomentSeries_ne_ogeGMoment`: prove that at valid positive parameters `(1, 1, 1, 1)` and `r = 0`, `ogeGPaperMomentSeries 1 1 1 1 0 = Real.exp (1 - Real.exp (-1)) - 1 < 1` and hence `ogeGPaperMomentSeries 1 1 1 1 0 ≠ ogeGMoment 1 1 1 1 0`.
- **Amended formalization ([`Moments.lean`](Papers/arxiv_1507_06400/Moments.lean))**:
  - `integrable_exp_mul_id_ogeGMeasure`, `integrableExpSet_id_ogeGMeasure`, and `integrable_pow_ogeGMeasure` establish finite exponential moments of all orders and finite natural moments `ogeGMoment α lam c β r` for all $\alpha, \lambda, c, \beta > 0$ and $r \in \mathbb{N}$.
  - `ogeGMoment_eq_integral_quantile` and `ogeGMoment_eq_integral_exp` provide exact convergent integral representations, and `hasSum_ogeGMoment` establishes the convergent series expansion
    $$\mu_r' = \sum_{i=0}^\infty \frac{(-1)^i \beta}{i + 1} \binom{\beta - 1}{i} \mu_r'\!\bigl((i+1)\alpha, \lambda, c, 1\bigr)$$
    across all $\alpha, \lambda, c, \beta > 0$ and $r \in \mathbb{N}$.

---

### 2. Sign of $\sum_{i=1}^n \tau(x_i, \lambda, c)$ in the $c$-Score and Normal Equations (Section 5.1, Eqs. (5.6), (5.10), (5.14))

- **Source location**: `OGE-G.tex`, Section 5.1 (`Eqs. (5.6), (5.10), (5.14)`, lines 411–418, 437–441, 465–470).
- **Compiled source statement**: For $\tau(x_i, \lambda, c) = -\frac{\lambda}{c^2}(e^{c x_i} - 1) + \frac{\lambda}{c} x_i e^{c x_i}$, `Eqs. (5.6)`, `(5.10)`, and `(5.14)` write the $c$-partial derivative of the log-likelihood $L$ as
  $$\frac{\partial L}{\partial c} = \sum_{i=1}^n x_i - \sum_{i=1}^n \tau(x_i, \lambda, c) - \alpha \sum_{i=1}^n \tau(x_i, \lambda, c) e^{\frac{\lambda}{c}(e^{c x_i} - 1)} + (\beta - 1)\alpha \sum_{i=1}^n \frac{\tau(x_i, \lambda, c) e^{\frac{\lambda}{c}(e^{c x_i} - 1)}}{e^{\alpha\left[e^{\frac{\lambda}{c}(e^{c x_i} - 1)} - 1\right]} - 1}.$$
- **Note**: In the log-likelihood (`Eq. (5.2)`, line 389), the fifth term is $+\frac{\lambda}{c}\sum_{i=1}^n (e^{c x_i} - 1)$, whose derivative with respect to $c$ is $+\sum_{i=1}^n \tau(x_i, \lambda, c)$ rather than $-\sum_{i=1}^n \tau(x_i, \lambda, c)$. (In Section 5.2, lines 535 and 543, the source differentiates the corrected positive sign $+\sum_{i=1}^n \tau(x_i, \lambda, c)$ to obtain $+\frac{1}{\lambda}\sum_{i=1}^n B_i$ in $\frac{\partial^2 L}{\partial c \partial \lambda}$ and $+\sum_{i=1}^n E_i$ in $\frac{\partial^2 L}{\partial c^2}$.)
- **Lean counterexample ([`Estimation.lean`](Papers/arxiv_1507_06400/Estimation.lean))**:
  - `Papers.arxiv_1507_06400.ogeGScoreCPaper_ne_deriv`: proves that for sample size $n = 1$, observation $x_0 = 1 > 0$, and positive parameters $\alpha = \lambda = c = \beta = 1$, the printed formula `ogeGScoreCPaper` disagrees with `deriv (fun t ↦ ogeGLogLikelihood x 1 1 t 1) 1` (since $\tau(1, 1, 1) = 1 \neq 0$, the two values differ by $2$).
- **Amended formalization ([`Estimation.lean`](Papers/arxiv_1507_06400/Estimation.lean))**:
  - `ogeGScoreC`, `hasDerivAt_ogeGLogLikelihood_c`, `deriv_ogeGLogLikelihood_c`, `ogeGReducedCEq`, and `ogeGNormalEqs_iff_reduced` formalize the exact partial derivative with $+\sum_{i=1}^n \tau(x_i, \lambda, c)$ and verify all second-order partial derivatives in [`FisherInformation.lean`](Papers/arxiv_1507_06400/FisherInformation.lean) (`hasDerivAt_ogeGScoreC_beta`, `hasDerivAt_ogeGScoreC_alpha`, `hasDerivAt_ogeGScoreC_lam`, `hasDerivAt_ogeGScoreC_c`).

---

### 3. Inner Exponent in the Reduced Normal Equation for $\hat{\lambda}$ (Section 5.1, Eq. (5.13))

- **Source location**: `OGE-G.tex`, Section 5.1 (`Eq. (5.13)`, lines 459–463).
- **Compiled source statement**: Substituting the closed-form profile estimator $\hat{\beta}$ from `Eq. (5.11)` into `Eq. (5.9)` yields `Eq. (5.13)`, printed as
  $$\frac{n}{\hat{\lambda}} + \frac{1}{\hat{c}} \sum_{i=1}^n \left(e^{\frac{\hat{\lambda}}{\hat{c}}(e^{\hat{c} x_i} - 1)} - 1\right) - \frac{\hat{\alpha}}{\hat{c}} \sum_{i=1}^n (e^{\hat{c} x_i} - 1) e^{\frac{\hat{\lambda}}{\hat{c}}(e^{\hat{c} x_i} - 1)} + \frac{\hat{\alpha}(\hat{\beta} - 1)}{\hat{c}} \sum_{i=1}^n \frac{(e^{\hat{c} x_i} - 1) e^{\frac{\hat{\lambda}}{\hat{c}}(e^{\hat{c} x_i} - 1)}}{e^{\hat{\alpha}\left[e^{\frac{\hat{\lambda}}{\hat{c}}(e^{\hat{c} x_i} - 1)} - 1\right]} - 1} = 0.$$
- **Note**: Substituting $\beta = \hat{\beta}$ into `Eq. (5.9)` modifies only the fourth term (the coefficient of $\beta - 1$). The second term in `Eq. (5.9)` is $+\frac{1}{\hat{c}} \sum_{i=1}^n (e^{\hat{c} x_i} - 1)$, whereas `Eq. (5.13)` replaces $e^{\hat{c} x_i} - 1$ by $e^{\frac{\hat{\lambda}}{\hat{c}}(e^{\hat{c} x_i} - 1)} - 1$ inside that sum.
- **Lean counterexamples ([`Estimation.lean`](Papers/arxiv_1507_06400/Estimation.lean))**:
  - `Papers.arxiv_1507_06400.ogeGReducedLamEq_lt_ogeGReducedLamEqPaper`: proves that whenever $n > 0$, $0 < c \le \lambda$, and $x_i > 0$ for all $i$, the true reduced residual `ogeGReducedLamEq x α lam c` is strictly less than the printed expression `ogeGReducedLamEqPaper x α lam c`.
  - `Papers.arxiv_1507_06400.ogeGReducedLamEqPaper_ne` and `Papers.arxiv_1507_06400.ogeGScoreLam_betaHat_ne_paper`: prove that at $n = 1$, $x_0 = 1 > 0$, $\alpha = 1$, $\lambda = 2$, and $c = 1$, `ogeGScoreLam x 1 2 1 (ogeGBetaHat x 1 2 1)` equals `ogeGReducedLamEq x 1 2 1` and differs from `ogeGReducedLamEqPaper x 1 2 1`.
- **Amended formalization ([`Estimation.lean`](Papers/arxiv_1507_06400/Estimation.lean))**:
  - `ogeGReducedLamEq`, `ogeGScoreLam_betaHat`, `ogeGNormalEqs_iff_reduced`, and `ogeGNormalEqs_pos_iff_reduced` formalize the exact profile reduction preserving $+\frac{1}{c}\sum_{i=1}^n (e^{c x_i} - 1)$.

---

### 4. Routine Notational Standardization

Two minor typographical conventions in `OGE-G.tex` are standardized routinely during formalization:

1. **Sample index limits and omitted observation subscripts in Section 5**: `Eq. (5.2)` writes $\sum_{i=0}^n$ for an $n$-element sample (`Eq. (5.1)`), and `Eqs. (5.2), (5.3), (5.5)–(5.7), (5.9)–(5.11)` as well as the unnumbered Section 5.2 Hessian denominators (lines 523–548) and $A_i, C_i, D_i$ omit the observation subscript $i$ on $x$ inside the nested Gompertz exponential $e^{\frac{\lambda}{c}(e^{c x} - 1)}$, whereas `Eqs. (5.13)–(5.14)` retain $x_i$. All Lean definitions index observations uniformly over `i : Fin n` as `x i`.
2. **Parameter order in $I_0$ (Section 5.2, Eq. (5.15))**: `Eq. (5.15)` arranges the $4 \times 4$ matrix in parameter order $(\alpha, \lambda, c, \beta)$ (with $\partial^2 L / \partial \beta \partial c$ and $\partial^2 L / \partial c \partial \beta$ transposed in the final row and column), while the explicit component formulas on lines 510–549 begin with $\partial^2 L / \partial \beta^2$. `FisherInformation.lean` proves equality of all six pairs of mixed second partial derivatives (`deriv_ogeGScoreAlpha_beta_eq_deriv_ogeGScoreBeta_alpha`, etc.) and defines `ogeGObservedInfoMatrix` symmetrically in canonical order $(\alpha, \lambda, c, \beta)$.
