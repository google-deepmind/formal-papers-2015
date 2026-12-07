# Unbiasedness and Bayes Estimation (`arXiv:1512.03508v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Siamak Noorbaloochi and Glen Meeden, *Unbiasedness and Bayes Estimation* (`arXiv:1512.03508v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem`s and zero conditional conjecture assumptions.

## Formalization Notes

The notes below record the statement discrepancies encountered while formalizing the compiled TeX source `main.tex` of Siamak Noorbaloochi and Glen Meeden, *Unbiasedness and Bayes Estimation* (`arXiv:1512.03508v1`, submitted 2015-12-10, dated November 2015). Each item cites the exact compiled source lines, states the mathematical discrepancy, points to a compiling Lean 4 counterexample on genuine measure-theoretic statistical carriers satisfying all standing assumptions of the paper, and references the sharp amended theorem(s).

---

### 1. Unclosed Operator Ranges in Orthogonal Decompositions and Theorem 1 (Section 3, lines 206–211, 228–229, 240–241; Section 4, Theorem 1, lines 253–263)

- **Source location**: `main.tex` (`arXiv:1512.03508v1`), Section 3, equations `(2)`–`(3)` (lines 206–211) and lines 228–229, 240–241; Section 4, Theorem 1 (lines 253–263).
- **Note**: For bounded adjoint operators $\mathcal{U} : \Delta_m \to \Gamma_\pi$ and $\mathcal{B}_\pi = \mathcal{U}^\dagger : \Gamma_\pi \to \Delta_m$ between general $L^2$ Hilbert spaces (citing Rudin (1991) on line 203), equations `(2)`–`(3)` write
  $$\Gamma_\pi = \mathcal{R}(\mathcal{U}) \oplus \mathcal{N}(\mathcal{B}_\pi), \qquad \Delta_m = \mathcal{R}(\mathcal{B}_\pi) \oplus \mathcal{N}(\mathcal{U})$$
  without taking topological closures of the ranges $\mathcal{R}(\mathcal{U})$ and $\mathcal{R}(\mathcal{B}_\pi)$. From this, lines 228–229 assert that every $\gamma \in \Gamma_\pi$ admits an unbiased estimator if and only if $\mathcal{N}(\mathcal{B}_\pi) = \{0\}$ (and lines 240–241 assert the dual statement for $\mathcal{B}_\pi$), while Theorem 1 (lines 253–263) asserts that whenever $\mathcal{R}(\mathcal{U}) \subsetneq \Gamma_\pi$ and $\gamma \in \Gamma_\pi \setminus \mathcal{R}(\mathcal{U})$, there exist unique $\gamma_e \in \mathcal{R}(\mathcal{U})$ and $\alpha_0 \in \mathcal{N}(\mathcal{B}_\pi)$ such that $\mathcal{B}_\pi \gamma_e = \mathcal{B}_\pi \gamma$ (with $\gamma = \gamma_e + \alpha_0$ supplied on line 268 of the proof). In infinite-dimensional Hilbert spaces, the orthogonal complement identity is $\mathcal{N}(T^\dagger)^\perp = \overline{\mathcal{R}(T)}$, and $\mathcal{R}(\mathcal{U})$ need not be closed: one can have $\mathcal{N}(\mathcal{B}_\pi) = \{0\}$ (so $\overline{\mathcal{R}(\mathcal{U})} = \Gamma_\pi$) while $\mathcal{R}(\mathcal{U}) \subsetneq \Gamma_\pi$, in which case $\gamma \in \Gamma_\pi \setminus \mathcal{R}(\mathcal{U})$ admits *no* $\gamma_e \in \mathcal{R}(\mathcal{U})$ with $\mathcal{B}_\pi \gamma_e = \mathcal{B}_\pi \gamma$.
- **Lean counterexample**: `Papers.arxiv_1512_03508.exists_nonclosed_dense_range_witness` (`CountableCounterexample.lean`), `Papers.arxiv_1512_03508.exists_counterexample_unclosed_range` (`Operators.lean`), and `Papers.arxiv_1512_03508.theorem1_counterexample_without_closed_range` (`Consequences.lean`). On $\mathcal{X} = \Theta = \mathbb{N}$ (dominated by counting measure, with strictly positive geometric prior $\pi(\{n\}) = 2^{-(n+1)} > 0$ on all of $\Theta$ and bounded square-integrable likelihoods $P_n = (1 - 2^{-(n+1)})\delta_0 + 2^{-(n+1)}\delta_{n+1}$), both $\mathcal{N}(\mathcal{B}_\pi) = \{0\}$ and $\mathcal{N}(\mathcal{U}) = \{0\}$ hold, yet $\gamma_*(n) = (-1)^n \in \Gamma_\pi \setminus \mathcal{R}(\mathcal{U})$ and $\mathbf{1}_{\{0\}} \in \Delta_m \setminus \mathcal{R}(\mathcal{B}_\pi)$, and no $\gamma_e \in \mathcal{R}(\mathcal{U})$ satisfies $\mathcal{B}_\pi \gamma_e = \mathcal{B}_\pi \gamma_*$.
- **Amended statements**:
  - Closure versions (unconditional on all models): `param_orthogonal_decomp`, `data_orthogonal_decomp`, `topologicalClosure_range_unbiasedOp_eq_top_iff_ker_eq_bot`, `topologicalClosure_range_bayesOp_eq_top_iff_ker_eq_bot` (`Operators.lean`), and `theorem1_repaired_closure` (`Consequences.lean`).
  - Closed-range and finite-dimensional specializations (where $\mathcal{R}(\mathcal{U})$ and $\mathcal{R}(\mathcal{B}_\pi)$ are closed, including finite-sample-space models such as Examples 1 and 2 and Section 6): `param_orthogonal_decomp_of_isClosed`, `data_orthogonal_decomp_of_isClosed`, `range_unbiasedOp_eq_top_iff_of_isClosed`, `range_bayesOp_eq_top_iff_of_isClosed` (`Operators.lean`), and `theorem1_repaired_of_isClosed`, `theorem1_repaired_of_finiteDimensional`, `theorem1_repaired_of_finiteDimensional_data` (`Consequences.lean`).

---

### 2. Approximation Error Series in Example 2 (Section 5, lines 458–460)

- **Source location**: `main.tex` (`arXiv:1512.03508v1`), Section 5, Example 2, lines 458–460.
- **Note**: For $X \sim \mathrm{Bernoulli}(\theta)$ under the uniform prior on $(0, 1)$, projecting $\gamma(\theta) = e^\theta = 1 + \theta + \sum_{k=2}^\infty \theta^k / k!$ onto $\Gamma_e = \{a_0 + a_1 \theta\}$ yields $\gamma_e(\theta) = (4e - 10) + (18 - 6e)\theta$ (line 457). Line 460 writes the approximation error as
  $$(4e - 9) + (17 - 6e)\theta + \sum_{k=2}^\infty \frac{\theta^k}{k!}$$
  and states that its Bayes estimator is zero. Because $\sum_{k=2}^\infty \theta^k / k! = e^\theta - 1 - \theta$, the printed expression equals $(4e - 10) + (16 - 6e)\theta + e^\theta$ rather than $e^\theta - \gamma_e(\theta) = (11 - 4e) + (6e - 17)\theta + \sum_{k=2}^\infty \theta^k / k!$ (combining the degree-$\le 1$ terms as $\gamma_e(\theta) + (1 - \theta) = (4e - 9) + (17 - 6e)\theta$ instead of $(1 + \theta) - \gamma_e(\theta) = (11 - 4e) + (6e - 17)\theta$). Consequently, the printed function does not have Bayes estimator zero: at $x = 1$, its Bayes estimate is $2 \int_0^1 \theta \bigl((4e - 10) + (16 - 6e)\theta + e^\theta\bigr)\,d\theta = 8/3 \neq 0$.
- **Lean counterexample**: `Papers.arxiv_1512_03508.ex2_printed_error_series_bayesOp_ne_zero` (`Example2.lean`).
- **Formalized statement**: `Papers.arxiv_1512_03508.ex2_exp_proj_decomp` and `Papers.arxiv_1512_03508.ex2_printed_error_series_bayesOp_ne_zero` (`Example2.lean`), proving that `ex2RepairedExpError` $((11 - 4e) + (6e - 17)\theta + (e^\theta - 1 - \theta))$ equals $e^\theta - \gamma_e(\theta)$ and has Bayes estimator identically zero.

---

### 3. Sign Reversal in the Exact Bayes Risk of $e^\theta$ in Example 2 (Section 5, lines 461–463)

- **Source location**: `main.tex` (`arXiv:1512.03508v1`), Section 5, Example 2, lines 461–463.
- **Note**: Line 462 reports the Bayes risk of the Bayes estimator $\delta_\pi$ (`2(e - 2)` at $x = 0$ and `2` at $x = 1$) for estimating $e^\theta$ under the uniform prior on $(0, 1)$ as $\frac{1}{2}(3e^2 - 16e + 21) \approx 0.1626$. Since $\frac{7}{3} < e < 3$, one has $(3e - 7)(e - 3) < 0$, so $\frac{1}{2}(3e^2 - 16e + 21) \approx -0.1627 < 0$ cannot be a squared-error Bayes risk. Direct computation gives $\|e^\theta\|_\pi^2 = \frac{e^2 - 1}{2}$ and $\|\delta_\pi\|_m^2 = \frac{1}{2} \cdot 4(e - 2)^2 + \frac{1}{2} \cdot 4 = 2e^2 - 8e + 10$, hence
  $$r(\delta_\pi, e^\theta; \pi) = \|e^\theta\|_\pi^2 - \|\delta_\pi\|_m^2 = \frac{-3e^2 + 16e - 21}{2} \approx 0.1627.$$
- **Lean counterexample**: `Papers.arxiv_1512_03508.ex2_printed_exp_risk_neg` (`Example2.lean`), proving `(3 * Real.exp 1 ^ 2 - 16 * Real.exp 1 + 21) / 2 < 0`.
- **Formalized statement**: `Papers.arxiv_1512_03508.ex2_bayesRisk_exp` and `Papers.arxiv_1512_03508.ex2_bayesRisk_exp_proj_lt` (`Example2.lean`), proving $r(\delta_\pi, e^\theta; \pi) = (-3e^2 + 16e - 21)/2$ and $2e^2 - 12e + 18 = r(\delta_\pi, \gamma_e; \pi) < r(\delta_\pi, e^\theta; \pi)$.

---

### Minor Typographical Notes (Handled Silently in Formalization)

- **Section 4, Theorem 3 proof (line 370)**: the displayed Pythagorean decomposition writes $\|U - \delta_{\pi,n}\|_{\pi,n}^2$ in place of $\|U_n - \delta_{\pi,n}\|_{\pi,n}^2$ (formalized with $U_n$ in `theorem3_pythagorean`). Moreover, the hypothesis $\|U_n - \gamma\|_{\pi,n}^2 \to 0$ in Theorem 3 (line 355) already follows unconditionally from $U \in \Delta_m$ and $\mathcal{U}U = \gamma$ via $r_n(U_n, \gamma; \pi) = r_1(U, \gamma; \pi)/n$ (`theorem3_risk_decay_div`, `theorem3_unconditional`).
- **Section 5, Example 1 (line 430)**: the intermediate expansion of $(\delta_\pi, z)_m$ writes $\frac{1}{2}ac - \frac{2(ac - d)}{8} - \frac{3}{8}\frac{2(ac + d)}{3} = 0$, omitting the factor $a$ on $d$ in the second and third terms (both the printed algebraic sum and the true inner product $\frac{1}{2}ac - \frac{2a(c - d)}{8} - \frac{3}{8}\frac{2a(c + d)}{3}$ vanish identically; see `ex1_inner_bayesRule_zeroEstimator_eval` and `ex1_inner_bayesRule_zeroEstimator`).

## Source & Attribution

- **Title**: *Unbiasedness and Bayes Estimation*
- **Authors**: Siamak Noorbaloochi and Glen Meeden
- **Source**: https://arxiv.org/abs/1512.03508v1 (`arXiv:1512.03508v1`, submitted 2015-12-10, dated November 2015; `main.tex`)
- **Public-Domain Dedication / Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under CC0 1.0 "as-is", without warranties or representations of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1512_03508/` and `README.md` are an AI-generated mathematical formalization adapted from the source e-print. No endorsement by, or affiliation with, the original authors is implied.

## Mathematical Scope & Architecture

Every section, theorem, corollary, displayed identity, and concrete example in `main.tex` (Sections 1–6) is formalized on canonical measure-theoretic and functional-analytic carriers (`MeasureTheory.Measure`, `ProbabilityTheory.Kernel`, `MeasureTheory.Lp ℝ 2`, `ContinuousLinearMap.adjoint`, `PaperLib.OrthogonalPolynomials.legendrePoly`, and `Matrix`):

- **Reusable statistical infrastructure (`PaperLib.Statistics.Estimation.EstimatorDuality.{Basic,Density,SampleAsymptotics}`)**:
  - `PaperLib.Statistics.Estimation.EstimatorDuality.Basic`: joint data–parameter measure $P_\pi$, marginal data measure $m = P \circ \pi$, isometric coordinate lifts $\iota_\Gamma : L^2(\pi) \hookrightarrow L^2(P_\pi)$ and $\iota_\Delta : L^2(m) \hookrightarrow L^2(P_\pi)$, squared-error Bayes risk $r(\delta, \gamma; \pi)$, bounded contractions $\mathcal{U} : L^2(m) \to L^2(\pi)$ and $\mathcal{B}_\pi : L^2(\pi) \to L^2(m)$, exact Hilbert-space adjointness $\mathcal{B}_\pi = \mathcal{U}^\dagger$, kernel-integral, conditional-expectation, and posterior-kernel characterizations, variational infimum characterizations, closed-subspace orthogonal decompositions $L^2(\pi) = \overline{\mathcal{R}(\mathcal{U})} \oplus \mathcal{N}(\mathcal{B}_\pi)$ and $L^2(m) = \overline{\mathcal{R}(\mathcal{B}_\pi)} \oplus \mathcal{N}(\mathcal{U})$, closed-range specializations, strict Bayes-risk reduction under orthogonal projection, and the general bias–risk inner-product identity $r(\mathcal{B}_\pi \gamma, \gamma; \pi) = \langle \gamma - \mathcal{U}\mathcal{B}_\pi \gamma, \gamma \rangle_\pi$.
  - `PaperLib.Statistics.Estimation.EstimatorDuality.Density`: dominated likelihood kernels $p_\theta(x)\,d\mu(x)$, prior densities $\pi_d(\theta)\,d\nu(\theta)$, marginal density $m(x)$, posterior density $\pi(\theta \mid x)$, and Fubini integral representations for $\mathcal{U}\delta$ and $\mathcal{B}_\pi \gamma$ without standard Borel assumptions.
  - `PaperLib.Statistics.Estimation.EstimatorDuality.SampleAsymptotics`: $n$-fold conditionally i.i.d.\ product Markov kernel $P^{\otimes n}$, empirical sample-mean lift $U_n \in L^2(m_n)$, exact $1/n$ Bayes-risk decay, and $L^2$ Bayes consistency and asymptotic agreement with $U_n$.
- **Orthogonal polynomials**: `PaperLib.Analysis.OrthogonalPolynomials.LegendreChristoffel` (`PaperLib.OrthogonalPolynomials.legendrePoly`) supplies the Legendre polynomial basis shifted to $(0, 1)$ in `Example2.lean`.
- **Paper modules (`Papers/arxiv_1512_03508/`)**:

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_1512_03508`) |
|:--- |:--- |:--- |
| [`BernoulliUniform.lean`](Papers/arxiv_1512_03508/BernoulliUniform.lean) | Supporting model for Sections 4–5 | `bernoulliLikelihood`, `isProbabilityMeasure_bernoulliUniformPrior`, `isMarkovKernel_bernoulliLikelihood`, `marginalModelMeasure_bernoulliUniform`, `posteriorDensity_bernoulliUniform`, `coeFn_unbiasedOp_bernoulliUniform_ae_eq`, `coeFn_bayesOp_bernoulliUniform`, `bernoulliUniformProj_spec`, `exists_bernoulliUniform_density_witness` |
| [`CountableCounterexample.lean`](Papers/arxiv_1512_03508/CountableCounterexample.lean) | Counterexample for Sections 3–4 | `geomPriorNat`, `sparseAtomKernelNat`, `ker_bayesOp_sparseAtomKernelNat_eq_bot`, `ker_unbiasedOp_sparseAtomKernelNat_eq_bot`, `exists_not_mem_range_unbiasedOp_sparseAtomKernelNat`, `exists_not_mem_range_bayesOp_sparseAtomKernelNat`, `exists_nonclosed_dense_range_witness` |
| [`Operators.lean`](Papers/arxiv_1512_03508/Operators.lean) | Sections 2–3 (lines 85–248) | `jointSpace`, `paramSpace`, `dataSpace`, `ae_memLp_two_of_memLp_marginal`, `integral_unbiasedOp_eq_marginal`, `ae_integrable_mul_likelihood_of_memLp_sq`, `ae_integrable_mul_likelihood`, `unbiasedOp_eq_iff_isMin_bayesRisk`, `bayesOp_eq_iff_isMin_bayesRisk`, `adjoint_relation`, `adjoint_relation_density_integral`, `unbiasedOp_prior_independent`, `param_orthogonal_decomp`, `data_orthogonal_decomp`, `bayesOp_eq_bayesOp_proj`, `param_orthogonal_decomp_of_isClosed`, `data_orthogonal_decomp_of_isClosed`, `exists_counterexample_unclosed_range` |
| [`Consequences.lean`](Papers/arxiv_1512_03508/Consequences.lean) | Section 4 (lines 250–401) | `theorem1_repaired_closure`, `theorem1_repaired_of_isClosed`, `theorem1_repaired_of_finiteDimensional`, `theorem1_repaired_of_finiteDimensional_data`, `theorem1_counterexample_without_closed_range`, `theorem2_general`, `theorem2`, `bayesRisk_eq_zero_of_unbiased_and_bayes`, `theorem3_risk_decay_div`, `theorem3_pythagorean`, `theorem3`, `theorem3_unconditional`, `exists_bernoulliUniform_consequences_witness` |
| [`Example1.lean`](Papers/arxiv_1512_03508/Example1.lean) | Section 5, Example 1 (lines 407–441) | `Ex1Sample`, `ex1One`, `ex1Two`, `ex1Three`, `ex1Prior`, `ex1Likelihood`, `ex1Kernel`, `ex1_marginalDensity_eval`, `ex1_marginalModelMeasure`, `ex1_posteriorDensity_eval`, `ex1_coeFn_unbiasedOp`, `ex1_mem_range_unbiasedOp_iff`, `ex1_mem_ker_unbiasedOp_iff`, `ex1_bayesOp_apply`, `ex1_mem_range_bayesOp_iff`, `ex1_mem_ker_bayesOp_iff`, `ex1_inner_bayesRule_zeroEstimator`, `ex1_inner_kerBayes_linear` |
| [`Example2.lean`](Papers/arxiv_1512_03508/Example2.lean) | Section 5, Example 2 (lines 443–495) | `ex2_bernoulli_range_unbiasedOp_iff`, `ex2_exp_not_mem_range_unbiasedOp`, `ex2_bayesOp_exp`, `ex2_exp_normal_equations`, `ex2_exp_proj_decomp`, `ex2_bayesRisk_exp`, `ex2_bayesRisk_exp_proj`, `ex2_bayesRisk_exp_proj_lt`, `ex2_printed_error_series_bayesOp_ne_zero`, `ex2_printed_exp_risk_neg`, `ex2_bayesOp_one_sub_sq`, `ex2_deg_two_mem_ker_bayesOp_iff`, `ex2_one_sub_sq_decomp`, `binomKernel`, `ex2_binom_range_unbiasedOp_eq_poly`, `ex2OrthonormalLegendrePoly`, `ex2_binom_bayesOp_eq_sum_orthonormal`, `ex2_binom_bayesOp_eq_sum_legendre` |
| [`FiniteModels.lean`](Papers/arxiv_1512_03508/FiniteModels.lean) | Section 6 (lines 496–539) | `mem_topologicalClosure_range_unbiasedOp_iff`, `mem_range_unbiasedOp_iff_of_isClosed`, `mem_topologicalClosure_range_bayesOp_iff`, `mem_range_bayesOp_iff_of_isClosed`, `transitionMatrix`, `posteriorMatrix`, `posteriorMatrix_eq_posterior_kernel`, `diagonal_mul_transitionMatrix_eq_transpose_posteriorMatrix_mul_diagonal`, `unbiasedOp_eq_iff_sum_sub_mul_eq_zero`, `bayesOp_eq_iff_sum_sub_mul_eq_zero`, `rank_transitionMatrix_eq_rank_posteriorMatrix`, `finrank_range_unbiasedOp_eq_rank`, `finrank_range_bayesOp_eq_rank`, `isCompl_range_unbiasedOp_ker_bayesOp_finite`, `isCompl_range_bayesOp_ker_unbiasedOp_finite`, `exists_rectangular_finite_model_witness` |

## Formalization Context

- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only across `PaperLib.Statistics.Estimation.EstimatorDuality.{Basic,Density,SampleAsymptotics}` and `Papers.arxiv_1512_03508`; zero `sorry`s, zero `megatheorem`s, and zero open-conjecture hypotheses.
- **Formalization notes**: See `## Formalization Notes` for the statement discrepancies documented in Sections 3, 4, and 5 (unclosed infinite-dimensional ranges in Equations `(2)`–`(3)` and Theorem 1, negated linear coefficients in the Example 2 approximation error series, and sign reversal in the Example 2 Bayes risk of $e^\theta$), each paired with a compiling Lean counterexample and sharp amended theorems.

## Verification Commands

```bash
lake build --no-ansi -q \
  PaperLib.Statistics.Estimation.EstimatorDuality.Basic \
  PaperLib.Statistics.Estimation.EstimatorDuality.Density \
  PaperLib.Statistics.Estimation.EstimatorDuality.SampleAsymptotics \
  Papers.arxiv_1512_03508.BernoulliUniform \
  Papers.arxiv_1512_03508.CountableCounterexample \
  Papers.arxiv_1512_03508.Operators \
  Papers.arxiv_1512_03508.Consequences \
  Papers.arxiv_1512_03508.Example1 \
  Papers.arxiv_1512_03508.Example2 \
  Papers.arxiv_1512_03508.FiniteModels
```
