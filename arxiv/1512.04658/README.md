# An Improved Global Risk Bound in Concave Regression (`arXiv:1512.04658v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave Regression"* ([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658)).

## Source & Attribution

- **Title**: *An Improved Global Risk Bound in Concave Regression*
- **Author(s)**: Sabyasachi Chatterjee
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1512.04658 (`arXiv:1512.04658v3`); arXiv math.ST (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

All definitions, intermediate lemmas, propositions, and main theorems are proved unconditionally in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Reusable library foundations**:
  - `PaperLib.Statistics.Nonparametric.ConvexProjection`: Hilbert-space lineality-subspace decomposition of metric projections, localized inner-product suprema, strict sub-Gaussian Chernoff bounds, Bellec's localized convex projection oracle inequalities in high probability and expectation, Hsu–Kakade–Zhang subspace projection tails, continuous Euclidean Dudley chaining, and finite sub-Gaussian maximum expectation bounds.
  - `PaperLib.Statistics.Nonparametric.ConcaveEntropy`: canonical $L_2([0, 1])$ class of uniformly bounded concave functions (`MeasureTheory.boundedConcaveL2`), interior Lipschitz regularity, multiscale dyadic Schauder tent quantization, and the Bronshtein–Dryanov $\varepsilon^{-1/2}$ metric entropy bound in $L_2([0, 1])$.
- **Paper formalization (`Papers.arxiv_1512_04658`)**:
  - Complete formalization of the discrete concave sequence cone $K_n$, its characterization via equispaced concave functions, the constrained least squares estimator $\hat{\theta}$, orthogonal decomposition along the 2-dimensional affine sequence subspace $L$, sequence range $V(\theta)$ and misspecified range $H(\theta^*)$, discrete-to-continuous $L_2([0, 1])$ piecewise-linear interpolation, metric entropy of bounded concave and three-piece concave sequences, two-sided sequence truncation and dyadic excursion peeling, localized Gaussian width bounds (Lemma 3.5, Remark 3.3, Lemma 3.6, Proposition 3.1), the main high-probability and expected global risk bounds without logarithmic factors (Theorem 2.1), the full non-equispaced quasi-uniform design extension (Remark 3.2), model misspecification oracle risk and regret bounds (Theorem 4.1), and the two Appendix tail/Lipschitz lemmas.

## Module Map

- [`Papers/arxiv_1512_04658/Defs.lean`](Papers/arxiv_1512_04658/Defs.lean): Discrete concave cone `concaveCone`, equispaced concave evaluation characterization, coordinate reversal `revEquiv`, LSE `lse` and `lseOrthogonal`, affine subspace `affineSeqSubspace` and Pythagorean splitting, `vecRange`, `misspecRange`, `mseRisk`, `gaussSupSet`, `gaussSupFun`, `threePieceConcaveCone`, `modeConcaveCone`, two-sided clamping `truncateSeq`, level-set tail/mode localization, and `piecewiseLinInterp` with its $L_2([0, 1])$ lower bound.
- [`Papers/arxiv_1512_04658/TruncationPeeling.lean`](Papers/arxiv_1512_04658/TruncationPeeling.lean): Truncated candidate set `truncatedCandidateSet`, midpoint-shift inclusion into `boundedThreePieceConcaveCone`, Gaussian absolute coordinate moments, localized supremum splitting, finite-horizon dyadic excursion peeling (`16 * t ^ 2 * σ / L`), Dudley integrand evaluation, and `(4 / 5, 1 / 5)` Young absorption.
- [`Papers/arxiv_1512_04658/EntropyAndChaining.lean`](Papers/arxiv_1512_04658/EntropyAndChaining.lean): Continuous Euclidean chaining (Theorem 3.1), Gaussian Lipschitz concentration (Theorem 3.2), Dryanov's $L_2([0, 1])$ concave metric entropy (Lemma 3.2), covering numbers of $K_{n, B}$ (Lemma 3.3) and bounded three-piece concave sequences $K3_B$ (Lemma 3.4), finite sub-Gaussian maximum expectation (first Appendix lemma), and localized supremum Lipschitzness (second Appendix lemma).
- [`Papers/arxiv_1512_04658/GaussianWidth.lean`](Papers/arxiv_1512_04658/GaussianWidth.lean): Fixed-mode localized Gaussian supremum bound for nondecreasing (Lemma 3.5) and nonincreasing (Remark 3.3) concave sequences, full-cone monotone bound (Lemma 3.6), global localized Gaussian width upper bound for arbitrary $\theta^* \in K_n$ (Proposition 3.1), and fixed-point localization radius selection.
- [`Papers/arxiv_1512_04658/RiskBounds.lean`](Papers/arxiv_1512_04658/RiskBounds.lean): Bellec's localized oracle inequalities on $K_n \cap L^\perp$ (Lemmas 3.1 and 4.1), $\chi^2_2$ subspace tail and expectation bounds, Theorem 2.1 (high-probability and expected global risk bounds), Theorem 4.1 (model misspecification oracle risk and explicit regret bounds), an intended-domain witness, and counterexamples for the typographical inequality direction in Theorem 3.2 and the large-$x$ $\chi^2_2$ subspace tail.
- [`Papers/arxiv_1512_04658/NonEquispacedCone.lean`](Papers/arxiv_1512_04658/NonEquispacedCone.lean): Remark 3.2 quasi-uniform designs (`IsQuasiUniformDesign`), contiguous sub-design and coordinate-reversal invariance, non-equispaced concave sequence cone `nonEquispacedConcaveCone`, evaluation characterization, affine design subspace `affineDesignSubspace`, and exact Pythagorean LSE splitting.
- [`Papers/arxiv_1512_04658/NonEquispacedInterp.lean`](Papers/arxiv_1512_04658/NonEquispacedInterp.lean): Non-equispaced mode/three-piece/bounded cones, unimodality, `[0, 1]` affine grid normalization `normDesign`, piecewise-linear interpolation `nonEquispacedInterp`, and quasi-uniform $L_2([0, 1])$ lower bound.
- [`Papers/arxiv_1512_04658/NonEquispacedEntropy.lean`](Papers/arxiv_1512_04658/NonEquispacedEntropy.lean): Covering-number bounds for bounded and three-piece non-equispaced concave sequences on quasi-uniform designs.
- [`Papers/arxiv_1512_04658/NonEquispacedPeeling.lean`](Papers/arxiv_1512_04658/NonEquispacedPeeling.lean): Truncated candidate set and finite-horizon dyadic excursion peeling over `modeNonEquispacedConcaveCone`.
- [`Papers/arxiv_1512_04658/NonEquispacedWidth.lean`](Papers/arxiv_1512_04658/NonEquispacedWidth.lean): Monotone, antitone, and global localized Gaussian width upper bounds and fixed-point localization radius on quasi-uniform designs.
- [`Papers/arxiv_1512_04658/NonEquispacedRisk.lean`](Papers/arxiv_1512_04658/NonEquispacedRisk.lean): Remark 3.2 high-probability and expected global risk bounds for quasi-uniform designs, `[c₁ / n, c₂ / n]` gap bounds, and arbitrary strictly increasing designs with constant depending only on $\max_i (x_{i+1} - x_i) / \min_i (x_{i+1} - x_i)$, plus an intended-domain witness.
- [Formalization Notes](#formalization-notes): Notes on minor typographical discrepancies in `arXiv:1512.04658v3`.

## Formalization Notes

All main risk bounds, metric entropy bounds, and localized Gaussian width estimates in Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave Regression"* ([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658), `conv7.tex`) hold as stated. The following minor typographical discrepancies in `arXiv:1512.04658v3` were identified and accounted for during formalization:

1. **Inequality direction and missing parenthesis in Theorem 3.2 (`conv7.tex` lines 473–478, echoed at line 810)**:
   - *Compiled text*: Theorem 3.2 states that for an $L$-Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$ ($L > 0$) and $z \sim \mathcal{N}(0, \sigma^2 I_n)$, for any $t \ge 0$,
     $$
       \mathbb{P}\bigl(f(z) \le \mathbb{E}(f(z) + \sigma t\bigr) \le \exp\!\Bigl(-\frac{t^2}{2 L^2}\Bigr),
     $$
     and line 810 in the proof of Lemma 3.6 repeats $P(X_k(t) \le \mathbb{E} X_k(t) + t \sigma x) \le \exp(-x^2 / 2)$.
   - *Discrepancy and repair*: As written with $\le$, the left-hand side approaches $1$ as $t \to \infty$ while the right-hand side approaches $0$ (and at $t = 2$ for $f(z) = z_1$ with $\sigma = L = 1$, the left-hand side exceeds $1/2 > e^{-2}$). The intended upper-tail inequality is
     $$
       \mathbb{P}\bigl(f(z) \ge \mathbb{E}[f(z)] + \sigma t\bigr) \le \exp\!\Bigl(-\frac{t^2}{2 L^2}\Bigr) \qquad (\sigma > 0,\; t \ge 0),
     $$
     matching the citation to Ledoux (2001, equation (2.35)) and the subsequent application via the first Appendix lemma (`conv7.tex` line 912). A counterexample for the literal $\le$ direction on standard Gaussian coordinates is formalized as `Papers.arxiv_1512_04658.gaussianConcentration_le_direction_counterexample` in `Papers/arxiv_1512_04658/RiskBounds.lean`.

2. **Large-$x$ sub-Gaussian term in the intermediate $\chi^2_2$ subspace tail (Eq. (3.2), `conv7.tex` line 427)**:
   - *Compiled text*: Eq. (3.2) (`conv7.tex` line 427) states $\|P_L z\|^2 \le \sigma^2 (2 + x)$ with probability greater than $1 - \exp(-x^2 / 16)$ for all $x > 0$, which is then combined with Eq. (3.3) (`conv7.tex` line 435) to obtain $\sigma^2(2 + 17x)/n$ in Eq. (2.1) (`conv7.tex` line 329).
   - *Discrepancy and repair*: Since $\|P_L z\|^2 / \sigma^2 \sim \chi^2_2 = \mathrm{Exp}(1/2)$, the exact upper-tail probability is $\mathbb{P}(\chi^2_2 > 2 + x) = e^{-(2 + x)/2} = e^{-1 - x/2}$, which stays below $e^{-x^2/16}$ for $0 < x < 4 + 4\sqrt{2} \approx 9.657$ and exceeds $e^{-x^2/16}$ for $x > 4 + 4\sqrt{2}$ (for instance, at $x = 20$, $e^{-11} > e^{-25}$). By the Laurent–Massart / Hsu–Kakade–Zhang $\chi^2_2$ tail inequality ($\mathbb{P}(\chi^2_2 > 2 + 2\sqrt{2 u} + 2 u) \le e^{-u}$ with $u = x^2 / 16$), the corrected intermediate bound $\|P_L z\|^2 \le \sigma^2(2 + x + x^2 / 8)$ holds with probability at least $1 - \exp(-x^2 / 16)$ for all $x > 0$ (`measureReal_norm_starProjection_affineSeqSubspace_gt_le`). A counterexample for Eq. (3.2) at large $x$ ($n = 2$, $\sigma = 1$, $x = 20$) is formalized as `Papers.arxiv_1512_04658.chisq_two_tail_subgaussian_counterexample` in `Papers/arxiv_1512_04658/RiskBounds.lean`. Meanwhile, the headline high-probability risk and regret bounds (Eq. (2.1) in Theorem 2.1 `main_high_prob_risk_bound`, Theorem 4.1 `misspec_high_prob_risk_bound` and `misspec_high_prob_regret_bound`, and Remark 3.2 `nonEquispaced_high_prob_risk_bound*`) remain true as stated with the exact linear term $\sigma^2(2 + 17x)/n$ for all $x > 0$, proved via a regime split balancing Bellec's $4\sigma^2 u$ tail against the Hsu–Kakade–Zhang $\chi^2_2$ tail.

3. **Indicator shorthand in the internal definition of $\theta'_i$ (proof of Lemma 3.5, `conv7.tex` line 578)**:
   - *Compiled text*: Inside the proof of Lemma 3.5 (`conv7.tex` line 578), the clamped sequence $\theta'$ is written $\theta'_i = \theta_i + (\theta^*_1 - L)\mathbb{I}\{i \in S_1\} + (\theta^*_n + L)\mathbb{I}\{i \in S_2\}$ without subtracting $\theta_i$ inside the indicator coefficients.
   - *Formalization note*: As explicitly specified in Figure 1 (`conv7.tex` lines 635–640: *"The tails of $\theta$ are raised to $\theta_1^* - L$ over $S_1 \dots$ In the interval $S_2 \dots$ the sequence is lowered to the level $\theta_n^* + L$"*) and lines 647–651, $\theta'_i = \min(\max(\theta_i, \theta^*_1 - L), \theta^*_n + L)$, formalized as `Papers.arxiv_1512_04658.truncateSeq` in `Papers/arxiv_1512_04658/Defs.lean`.

4. **Duplicated $\sigma$ factor and missing parenthesis in Lemma 3.6 (`conv7.tex` line 793)**:
   - *Compiled text*: Lemma 3.6 (`conv7.tex` lines 790–795) prints
     $$
       \mathbb{E}\Bigl(\sup_{\theta \in K_n:\, \|\theta - \theta^*\| \le t} \langle z, \theta - \theta^* \rangle\Bigr) \le C \sigma \bigl\{V(\theta^*) + \sigma\bigr)^{1/4} n^{1/8} t^{3/4} + \sigma \sqrt{\log n}\, t\bigr\} + \frac{t^2}{8},
     $$
     omitting the opening parenthesis before $V(\theta^*) + \sigma$ and duplicating $\sigma$ inside the braces (which would multiply the outer $\sigma$ to give $C \sigma^2 \sqrt{\log n}\, t$).
   - *Discrepancy and repair*: The proof of Lemma 3.6 (`conv7.tex` line 814) bounds the mode-maximum excess by $C \sigma t \sqrt{\log n}$ (linear in $\sigma$), and the application in Proposition 3.1 (`conv7.tex` lines 407, 830, and 834) uses $C \sigma \bigl\{(V(\theta^*) + \sigma)^{1/4} n^{1/8} t^{3/4} + \sqrt{\log n}\, t\bigr\} + t^2 / 8$. The formalization adopts this intended linear-in-$\sigma$ form in `Papers.arxiv_1512_04658.gaussSupFun_le_of_monotone`, `gaussSupFun_le_of_antitone`, and `gaussSupFun_le_of_monotone_or_antitone` in `Papers/arxiv_1512_04658/GaussianWidth.lean`.
