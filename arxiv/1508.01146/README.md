# Minimizing the CDF Path Length (`arXiv:1508.01146v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimizing the CDF Path Length: A Novel Perspective on Uniformity and Uncertainty of Bounded Distributions*
- **Author(s)**: Michael E. Beyer
- **Copyright**: Copyright © 2015 Michael E. Beyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1508.01146 (`arXiv:1508.01146v2`); arXiv stat.ME (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

This formalization covers all definitions, variational characterizations, optimality theorems, and discretization properties in `SPDLaTeX.tex` (`arXiv:1508.01146v2`):

1. **CDF Path Length and Uniformity Index (`Defs.lean`, `Uniformity.lean`)**:
   - Defines the CDF path length $L[f] = \int_a^b \sqrt{1 + f(t)^2}\,dt$ and uniformity index $\mathcal{U}(f) = \sqrt{1 + (b - a)^2} / L[f]$ for probability densities $f$ on a bounded interval $[a, b]$ ($a < b$).
   - Proves strict convexity of $u \mapsto \sqrt{1 + u^2}$, the sharp lower and upper bounds $\sqrt{1 + (b - a)^2} \le L[f] \le 1 + (b - a)$ and
     $$\frac{1}{\sqrt{2}} \le \frac{\sqrt{1 + (b - a)^2}}{1 + b - a} \le \mathcal{U}(f) \le 1,$$
     the order-reversing equivalence between maximizing $\mathcal{U}$ and minimizing $L$, and unique optimality (almost everywhere, and pointwise for continuous densities) of the uniform density $f_U(x) = 1/(b - a)$ in the unconstrained ($m = 0$) case.

2. **Euler–Lagrange Characterization and Moment-Constrained Optimality (`MomentVariational.lean`)**:
   - Computes the first and second derivatives of the isoperimetric Lagrangian $\phi(x, u, \lambda) = \sqrt{1 + u^2} + \sum_{i=0}^m \lambda_i x^i u$ (Eq. (2)) with respect to $u$, proving strict convexity ($\partial^2 \phi / \partial u^2 = (1 + u^2)^{-3/2} > 0$) and the algebraic inversion equivalence with the Euler–Lagrange stationary density $f(x; \lambda) = P(x) / \sqrt{1 - P(x)^2}$ (Eq. (3)) for $P(x) = \sum_{i=0}^m \lambda_i x^i \in [0, 1)$.
   - Proves via the supporting tangent inequality for $\sqrt{1 + u^2}$ that any feasible Euler–Lagrange density $f(\cdot; \lambda)$ matching raw moments $\mu_0 = 1, \mu_1, \dots, \mu_m$ (Eq. (1)) is a global minimizer of $L[f]$ over all interval-integrable densities with those moments, uniquely up to Lebesgue-null sets.
   - Formalizes the difference ratio $\mathrm{DifferenceRatio}(f_{\mathrm{ME}}, f_{\mathrm{SP}})$ (Eq. (8)), even symmetrization on symmetric intervals $[-b, b]$ with zero first moment ($m = 2$), and divergence of minimum CDF path length as support width grows ($b \to \infty$) as well as non-integrability of $\sqrt{1 + f(x)^2}$ on $(0, \infty)$.

3. **Piecewise-Uniform Discretization and Discrete Optimization Convergence (`Discretization.lean`, `DiscreteConvergence.lean`, `DiscreteKKT.lean`, `DiscretePointwise.lean`)**:
   - Defines the uniform $n$-subinterval partition $x_i = a + i\delta_n$, midpoints $p_i$, monomial quadrature weights $\delta_{n,i}^k = \int_{x_i}^{x_{i+1}} z^k\,dz$, piecewise-constant approximation $f^*$, discrete moment residuals $M_n^k$ (Eq. (4)), least-squares objective (Eq. (5)), and the $n$-variable discrete optimization program Eq. (7).
   - Proves the exact closed-form quadrature identity $\delta_{n,i}^k = (x_{i+1}^{k+1} - x_i^{k+1}) / (k + 1)$, exact moment and discrete path-length formulas $\int_a^b x^k f^*(x)\,dx = \sum_i f_i \delta_{n,i}^k$ (Eq. (4)) and $L[f^*] = \delta_n \sum_i \sqrt{1 + f_i^2}$ (Eq. (7)), convexity of the linear half-space feasibility region $0 \le \sum_{i=0}^m \lambda_i p_j^i < 1$ (Eq. (6)), and pointwise convergence on $[a, b)$ (plus final-cell convergence at $b$) of midpoint interpolants for functions continuous on $[a, b]$.
   - Proves for the discrete optimization problem Eq. (7) that discrete feasible and optimal vectors $(f_1^*, \dots, f_n^*)$ exist for all sufficiently large $n$, and that any sequence of Eq. (7) minimizers satisfies the discrete KKT equations and converges in CDF path length, in $L^1([a, b])$, and pointwise on $[a, b)$ (with the final cell component converging at $b$) to the continuous shortest-path density $f(x; \lambda)$.

## Source-to-Lean Correspondence

The source manuscript `SPDLaTeX.tex` (`arXiv:1508.01146v2`) uses prose and numbered equations without LaTeX theorem environments. The table below maps every section, labeled equation, unlabeled equation/definition, figure, and mathematical claim in `SPDLaTeX.tex` to the corresponding Lean declarations:

| Source item (`SPDLaTeX.tex`) | TeX label | Line span | Lean declarations |
| --- | --- | --- | --- |
| Section 1: Introduction | `sec:intro` | `SPDLaTeX.tex:63-99` | Background motivation (prose only) |
| Section 2: Uniformity & Definition: Uniformity Index | `sec:unif` (def. unlabeled) | `SPDLaTeX.tex:101-125` | `Defs.lean`: `IsDensityOn`, `cdfPathLength`, `uniformDensity`, `uniformityIndex`; `Uniformity.lean`: `strictConvexOn_sqrt_one_add_sq`–`uniformityIndex_lt_iff_cdfPathLength_gt` |
| Section 3, Eq. (1): Raw moment constraints $C^m(f; \vec{\mu})$ | `eqn:C` | `SPDLaTeX.tex:143-146` | `Defs.lean`: `rawMoment`, `rawMomentConstraint` |
| Section 3, Eq. (2): Isoperimetric Lagrangian $\phi$ | `eqn:Lag` | `SPDLaTeX.tex:150-153` | `Defs.lean`: `isoperimetricLagrangian`; `MomentVariational.lean`: `hasDerivAt_isoperimetricLagrangian` |
| Section 3, Eq. (3): Euler–Lagrange SPD density $f(x; \lambda)$ | `eqn:f` | `SPDLaTeX.tex:158-161` | `Defs.lean`: `spdDensity`; `MomentVariational.lean`: `eulerLagrange_spd_iff`, `eulerLagrange_spd_neg_iff`, `spdDensity_isDensityOn`, `spdDensity_isDensityOn_const_witness` |
| Section 3: Second-order condition & global optimality | (unlabeled) | `SPDLaTeX.tex:165-172` | `MomentVariational.lean`: `hasDerivAt_deriv_isoperimetricLagrangian`, `second_deriv_isoperimetricLagrangian_pos`, `sqrt_one_add_sq_sub_ge`, `sqrt_one_add_sq_sub_eq_iff`, `spdDensity_minimizes_cdfPathLength`, `spdDensity_minimizes_cdfPathLength_of_constraint`, `spdDensity_unique_minimizer` |
| Section 4: Uniform partition $\Delta_i$, nodes $x_i$, midpoints $p_i$ | (unlabeled) | `SPDLaTeX.tex:176` | `Defs.lean`: `gridStep`, `gridNode`, `gridMidpoint`, `piecewiseUniform`; `Discretization.lean`: `gridStep_pos`–`Ico_eq_biUnion_gridNode`, `piecewiseUniform_right_eq_zero` |
| Section 4, Eq. (4): Quadrature weights $\delta_{n,i}^k$ and $M_n^k$ | `eqn:M` | `SPDLaTeX.tex:179-183` | `Defs.lean`: `momentWeight`, `discreteMomentResidual`; `Discretization.lean`: `momentWeight_eq_sub_div`, `momentWeight_zero_eq_gridStep`, `rawMoment_piecewiseUniform_eq_sum`, `rawMoment_piecewiseUniform_zero_eq`, `discreteMomentResidual_eq_rawMoment_sub` |
| Section 4, Eq. (5): Least-squares objective | `eqn:obj` | `SPDLaTeX.tex:187-190` | `Defs.lean`: `discreteLeastSquaresObj`; `Discretization.lean`: `discreteLeastSquaresObj_nonneg`, `discreteLeastSquaresObj_eq_zero_iff` |
| Section 4, Eq. (6): Linear half-space barrier | `eqn:barrier` | `SPDLaTeX.tex:201-206` | `Discretization.lean`: `spdFeasiblePolytope_iff`, `convex_spdFeasiblePolytope` |
| Section 4, Eq. (7) & convergence remark | (unlabeled) | `SPDLaTeX.tex:210-218` | `Defs.lean`: `IsDiscreteSPDFullFeasible`, `IsDiscreteSPDMinimizer`; `Discretization.lean`: `cdfPathLength_piecewiseUniform_eq_sum`, `isDiscreteSPDFullFeasible_iff_rawMoment`, `isDiscreteSPDMinimizer_iff_cdfPathLength`, `tendsto_piecewiseUniform_midpoint`, `tendsto_piecewiseUniform_midpoint_at_right`; `DiscreteConvergence.lean`: `eventually_exists_isDiscreteSPDMinimizer`, `tendsto_cdfPathLength_discreteSPDMinimizer`, `tendsto_l1_discreteSPDMinimizer`; `DiscreteKKT.lean`: `discrete_kkt_eq_max`; `DiscretePointwise.lean`: `tendsto_discreteSPDMinimizer_on_Ico`, `tendsto_discreteSPDMinimizer_right` |
| Section 5.1: Uniform ($m = 0$) | (unlabeled) | `SPDLaTeX.tex:224-225` | `Uniformity.lean`: `uniformDensity_isMinOn_cdfPathLength`, `uniformDensity_isMaxOn_uniformityIndex` |
| Section 5.2, Eq. (8): Difference ratio & unbounded divergence | `eqn:diffratio`, `fig:Fig1`, `fig:Fig2` | `SPDLaTeX.tex:227-256` | `Defs.lean`: `differenceRatio`; `MomentVariational.lean`: `differenceRatio_ge_one`, `differenceRatio_gt_one`, `cdfPathLength_ge_width`, `tendsto_uniform_cdfPathLength_atTop`, `not_integrableOn_Ioi_sqrt_one_add_sq` (empirical plot `fig:Fig1` excluded) |
| Section 5.3: Bell and Bowl ($m = 2$), symmetry & unbounded support | `fig:Fig3`, `fig:Fig4`, `fig:Fig5` | `SPDLaTeX.tex:258-286` | `MomentVariational.lean`: `even_symmetrization_cdfPathLength_le`, `cdfPathLength_ge_width`, `tendsto_uniform_cdfPathLength_atTop`, `not_integrableOn_Ioi_sqrt_one_add_sq` (empirical plots `fig:Fig3`, `fig:Fig4` excluded) |
| Section 6: Discussion | (unlabeled) | `SPDLaTeX.tex:289-294` | Qualitative discussion (prose only) |

## Formalization Notes

- **Section 3 (Legendre condition, Eq. (2) `eqn:Lag`, `SPDLaTeX.tex:150-167`)**: In the source preprint, the second-order Legendre check differentiates the isoperimetric Lagrangian $\phi$ with respect to $f'$ rather than the density argument $u = f = F'$, obtaining $\partial^2 \phi / \partial (f')^2 = 0$ and therefore deferring minimality to informal trial comparisons. In `MomentVariational.lean`, `hasDerivAt_deriv_isoperimetricLagrangian` and `second_deriv_isoperimetricLagrangian_pos` differentiate twice with respect to $u = f = F'$, giving $\partial^2 \phi / \partial u^2 = (1 + u^2)^{-3/2} > 0$ for all $u \in \mathbb{R}$. Combined with the strict supporting-tangent inequality (`sqrt_one_add_sq_sub_ge`, `sqrt_one_add_sq_sub_eq_iff`), this establishes global optimality and almost-everywhere uniqueness over all interval-integrable functions sharing raw moments $0, \dots, m$ (`spdDensity_minimizes_cdfPathLength`, `spdDensity_unique_minimizer`).
- **Section 3 (Eqs. (2)–(3) `eqn:Lag`–`eqn:f`, `SPDLaTeX.tex:150-163`, sign convention and domain guard)**: As noted in Section 3 of the preprint, writing the positive sign in Eq. (3) absorbs the overall sign into the undetermined multipliers $\lambda$. For a fixed multiplier vector $\lambda$, `eulerLagrange_spd_neg_iff` records the signed stationarity equivalence $u / \sqrt{1 + u^2} + \sum_{i=0}^m \lambda_i x^i = 0 \iff u = f(x; -\lambda)$ (`spdDensity (fun i => -lam i) x`), while `eulerLagrange_spd_iff` states $u / \sqrt{1 + u^2} - p = 0 \iff u = p / \sqrt{1 - p^2}$. Both results include the explicit real-denominator guard $|\sum_{i=0}^m \lambda_i x^i| < 1$ (resp. $|p| < 1$), and `spdDensity_isDensityOn` pairs $0 \le \sum_{i=0}^m \lambda_i x^i < 1$ on $[a, b]$ with the unit-mass constraint $\mu_0 = 1$.
- **Section 4 (Eq. (6) `eqn:barrier`, `SPDLaTeX.tex:201-206`, linear barrier feasible set)**: The source text describes Eq. (6) ($0 \le \sum_{i=0}^m \lambda_i p_j^i < 1$, $j = 1, \dots, n$) as "two linear half-spaces, which defines a convex polytope in $\mathbb{R}^m$." Because the multiplier vector $\lambda = (\lambda_0, \dots, \lambda_m)$ has $m + 1$ coordinates and Eq. (6) imposes $n$ closed lower and $n$ strict upper linear inequalities ($2n$ half-spaces), `spdFeasiblePolytope_iff` and `convex_spdFeasiblePolytope` formulate the feasible set in $\mathbb{R}^{m+1}$ (`Fin (m + 1) → ℝ`) and prove that it is convex (noting that it need not be closed or bounded).
- **Section 4 (`SPDLaTeX.tex:176, 210-218`, piecewise-uniform endpoint and Eq. (7) optimizer convergence)**: Because each cell $\Delta_i = [x_{i-1}, x_i)$ is half-open on the right (`SPDLaTeX.tex:176`), the right endpoint $b$ does not belong to any cell, so `piecewiseUniform a b vals b = 0` for every $n$ (`piecewiseUniform_right_eq_zero`). Accordingly, `tendsto_piecewiseUniform_midpoint` establishes pointwise convergence of midpoint interpolants on $[a, b)$, while `tendsto_piecewiseUniform_midpoint_at_right` shows convergence of the final-cell midpoint value $f(p_{n-1})$ to $f(b)$. For the discrete optimization problem Eq. (7) (`SPDLaTeX.tex:212-216`), `DiscreteConvergence.lean` proves existence of discrete feasible and optimal solutions (`eventually_exists_isDiscreteSPDMinimizer`) for any admissible continuous SPD `spdDensity lam`, together with CDF path-length convergence (`tendsto_cdfPathLength_discreteSPDMinimizer`) and $L^1([a, b])$ convergence (`tendsto_l1_discreteSPDMinimizer`), while `DiscreteKKT.lean` and `DiscretePointwise.lean` establish discrete KKT stationarity (`discrete_kkt_eq_max`), pointwise convergence on $[a, b)$ (`tendsto_discreteSPDMinimizer_on_Ico`), and convergence of the final cell decision variable at $b$ (`tendsto_discreteSPDMinimizer_right`).

## Module Map

- `Papers/arxiv_1508_01146/Defs.lean` — core definitions, evaluation/unfolding lemmas, and basic integrability/positivity properties.
- `Papers/arxiv_1508_01146/Uniformity.lean` — uniformity index inequalities and unconstrained ($m = 0$) uniform optimality.
- `Papers/arxiv_1508_01146/MomentVariational.lean` — Euler–Lagrange characterization, moment-constrained global optimality, difference ratio, symmetrization, and unbounded-domain divergence.
- `Papers/arxiv_1508_01146/Discretization.lean` — uniform partition quadrature, piecewise-uniform identities, barrier region convexity, and midpoint convergence.
- `Papers/arxiv_1508_01146/DiscreteConvergence.lean` — existence, CDF path-length convergence, and $L^1$ convergence of discrete Eq. (7) optimal solutions.
- `Papers/arxiv_1508_01146/DiscreteKKT.lean` — discrete KKT optimality characterization and Vandermonde nonsingularity for Eq. (7).
- `Papers/arxiv_1508_01146/DiscretePointwise.lean` — pointwise convergence of discrete Eq. (7) optimal solutions on $[a, b)$ and at the right endpoint $b$.

## Scope & Verification

All definitions, theorems, and proofs are formalized in Lean 4 (`namespace Papers.arxiv_1508_01146`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical plots generated via external R packages (`auglag`/`nlminb` in Figures 1–5) are empirical illustrations in the source preprint and are not part of the formal mathematical claims.
