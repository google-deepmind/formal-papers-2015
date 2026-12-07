# $\alpha$-Parameterized Differential Transform Method (`arXiv:1507.03803v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record five mathematical statement discrepancies identified in the compiled LaTeX source of K. Aydemir and O. Sh. Mukhtarov, *$\alpha$-Parameterized Differential Transform Method*, `arXiv:1507.03803v1` (`Submision.tex`, lines 1–843). Each entry provides the compiled source location, a factual explanation, a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and the corresponding amended statement(s) proved in this formalization.

### 1. Classical DTM of $x^m$ at an arbitrary center $x_0$

- **Source location (`arXiv:1507.03803v1`)**: `Submision.tex`, Section 2, item iv (lines 279–284), under the general-center definition Eqs. (1)–(2) (lines 259–267).
- **Note**: Section 2 defines the classical differential transform $F(k) = \frac{1}{k!} f^{(k)}(x_0)$ about an arbitrary expansion point $x_0$, and item iv asserts that for $f(x) = x^m$ one has $F(k) = \delta(k - m)$ (i.e. $1$ for $k = m$ and $0$ for $k \neq m$). That Kronecker-delta formula holds only when $x_0 = 0$ (or for the shifted monomial $(x - x_0)^m$); for $x_0 \neq 0$, the exact transform is the binomial expression $\binom{m}{k} x_0^{m-k}$ for $k < m$, $1$ for $k = m$, and $0$ for $k > m$ (matching the formula the authors themselves derive in Section 3, Theorem 5).
- **Lean counterexample**: `Papers.arxiv_1507_03803.DiffTransform.classicalDTM_pow_ne_kronecker` (`Papers/arxiv_1507_03803/Defs.lean`), showing for the entire analytic function $f(x) = x^1$ at $x_0 = 1, k = 0$ that `classicalDTM (fun x ↦ x ^ 1) 1 0 = 1 ≠ 0`.
- **Amended statements**: `classicalDTM_pow` (general $x_0$), `classicalDTM_pow_zero` ($x_0 = 0$), and `classicalDTM_sub_pow` (shifted monomial $(x - x_0)^m$) in `Papers/arxiv_1507_03803/Defs.lean`.

### 2. Exact recovery $\widetilde{f_\alpha}(x) = f(x)$ at $\alpha = 0, 1$ under $C^\infty$ regularity

- **Source location (`arXiv:1507.03803v1`)**: `Submision.tex`, Section 3, Remark 1 (lines 324–329), under the standing Section 3 assumption that $f : [a, b] \to \mathbb{R}$ is infinitely differentiable (line 293).
- **Note**: Remark 1 states that for $\alpha = 0$ and $\alpha = 1$, the equality $\widetilde{f_\alpha}(x) = f(x)$ holds. Even when the Taylor series at the endpoint converges everywhere on $[a, b]$, $C^\infty$ regularity alone does not imply $\widetilde{f_\alpha}(x) = f(x)$; real analyticity (`HasFPowerSeriesOnBall`) on a ball containing $x$ is required.
- **Lean counterexamples**: `Papers.arxiv_1507_03803.DiffTransform.counterexample_alphaApprox_one_expNegInvGlue` and `exists_smooth_alphaApprox_one_ne` (using `expNegInvGlue` on $[0, 1]$ at $\alpha = 1, x = 1$), together with the symmetric right-endpoint witnesses `counterexample_alphaApprox_zero_expNegInvGlue` and `exists_smooth_alphaApprox_zero_ne` (using `fun t ↦ expNegInvGlue (1 - t)` at $\alpha = 0, x = 0$), in `Papers/arxiv_1507_03803/Defs.lean`. Both functions are $C^\infty$ on $\mathbb{R}$ and $[0, 1]$ with identically zero (hence convergent) endpoint Taylor series, yet take strictly positive values at the opposite endpoint.
- **Amended statements**: `alphaApprox_one_eq` and `alphaApprox_zero_eq` in `Papers/arxiv_1507_03803/Defs.lean`, establishing $\widetilde{f_1}(x) = f(x)$ and $\widetilde{f_0}(x) = f(x)$ under `HasFPowerSeriesOnBall`.

### 3. Sign factor in the boundary derivative series $\widetilde{y'}_\alpha(0)$

- **Source location (`arXiv:1507.03803v1`)**: `Submision.tex`, Section 4, Example 2, Eq. (29) (lines 543–545).
- **Note**: Eq. (29) writes
  $$\widetilde{y'}_\alpha(0) = \sum_{k=0}^\infty k D(y, \alpha; k) (\alpha - 1)^{k-1} = \sum_{k=0}^\infty (-1)^k k D(y, \alpha; k) (1 - \alpha)^{k-1}.$$
  Because $(\alpha - 1)^{k-1} = (-1)^{k-1} (1 - \alpha)^{k-1} = -(-1)^k (1 - \alpha)^{k-1}$ for all $k \ge 1$ (and the $k = 0$ term vanishes), the second series carries the opposite sign from the first. (The next equation, Eq. (30), returns to the first form $(\alpha - 1)^{k-1}$, so the downstream characteristic series $P_{11}, P_{12}$ are unaffected.)
- **Lean counterexample**: `Papers.arxiv_1507_03803.DiffTransform.counterexample_deriv_zero_sign` (`Papers/arxiv_1507_03803/Eigenvalue.lean`), showing for the linear solution $y(x) = x$ of $y'' + 0 \cdot y = 0$ (`helmholtzSeq 0 (1 - α) 1`) that the first sum equals $1$ while the second sum equals $-1 \neq 1$.
- **Formalized statement**: `deriv_alphaInverseDTM_zero_neg_one_pow` in `Papers/arxiv_1507_03803/Eigenvalue.lean`, with the exact sign factor $(-1)^{k-1}$.

### 4. Non-positive spectral regimes ($\lambda \le 0$) omitted by the trigonometric general solution

- **Source location (`arXiv:1507.03803v1`)**: `Submision.tex`, Section 4, Example 2, Eqs. (39)–(45) (lines 621–649) and the specialized Robin problem Eqs. (46)–(51) and Figure 1 (lines 650–678).
- **Note**: In analyzing the exact eigenvalues of $y'' + \lambda y = 0$ on $[0, 1]$ with general separated boundary conditions Eqs. (22)–(23), the text writes the general solution exclusively in the oscillatory trigonometric form $y(x) = C \cos(\mu x) + D \sin(\mu x)$ with $\lambda = \mu^2$ (Eq. (39)), and similarly states that the eigenvalues and eigenfunctions of the specialized problem $y(0) + y'(0) = 0, y(1) - y'(1) = 0$ (Eqs. (46)–(48)) are given by $\lambda_n = \mu_n^2$ and $y_n(x) = C_n \cos(\mu_n x) + D_n \sin(\mu_n x)$ (Eqs. (49) and (51), with Figure 1 plotting the real intersections of Eq. (50)). This omits affine solutions at $\lambda = 0$ (while $\mu = 0$ is a spurious intersection of Eq. (49) and Figure 1) and hyperbolic solutions at $\lambda = -\kappa^2 < 0$. In particular, negative eigenvalues occur both for regular Sturm–Liouville problems and for the paper's own specialized Robin problem (Eqs. (46)–(48)), which admits a negative eigenvalue $\lambda_0 = -\kappa_0^2 \in (-4, -1)$ ($\kappa_0 \approx 1.5434$, $\lambda_0 \approx -2.3821$). Notably, the infinite-order $\alpha$-p DTM determinant `slCharDet` and the paper's own $N = 6, \alpha = 1/2$ quintic (Eq. (57)) remain valid across all real $\lambda$ and capture this negative eigenvalue.
- **Lean counterexamples**:
  - `Papers.arxiv_1507_03803.DiffTransform.exists_neg_eigenvalue_not_trig` (`Papers/arxiv_1507_03803/Eigenvalue.lean`): regular Sturm–Liouville problem $y(0) - y'(0) = 0, y(1) - y'(1) = 0$ with negative eigenvalue $\lambda = -1$ and eigenfunction $y(x) = e^x$, proved not representable as $C \cos(\mu x) + D \sin(\mu x)$ on $[0, 1]$.
  - `Papers.arxiv_1507_03803.DiffTransform.exists_neg_specialSLEigenvalue` (`Papers/arxiv_1507_03803/SpecialEigenvalue.lean`): the paper's specialized problem $y(0) + y'(0) = 0, y(1) - y'(1) = 0$ admits $\kappa \in (1, 2)$ and an eigenfunction $y$ with eigenvalue $\lambda = -\kappa^2 < 0$ that is not representable as $C \cos(\mu x) + D \sin(\mu x)$ on $[0, 1]$.
- **Amended statements**: `eq_cosSeries_add_sinSeries_of_ode`, `eq_affine_of_ode_zero`, and `eq_cosh_add_sinh_of_ode_neg_sq` (`LinearODE.lean`); `isSLEigenvalue_iff_slCharDet_eq_zero` and `slCharDet_neg_sq_eq_zero_iff` (`Eigenvalue.lean`); `not_exists_specialSLEigenpair_zero`, `specialSL_charEq_neg_sq`, and `exists_neg_root_specialApproxCharDet_half_Ioo` (`SpecialEigenvalue.lean`).

### 5. Duplicated coefficient in the right-endpoint trigonometric boundary equation

- **Source location (`arXiv:1507.03803v1`)**: `Submision.tex`, Section 4, Example 2, Eq. (41) (lines 629–630).
- **Note**: Substituting $y(x) = C \cos(\mu x) + D \sin(\mu x)$ into the right boundary condition $A_{21} y(1) + A_{22} y'(1) = 0$, Eq. (41) prints
  $$(A_{21} \cos - \mu A_{22} \sin\mu) C + (A_{21} \cos - \mu A_{22} \sin\mu) D = 0,$$
  duplicating the coefficient of $C$ onto $D$ instead of $(A_{21} \sin\mu + \mu A_{22} \cos\mu)$ (and omitting the argument $\mu$ of $\cos$). (The subsequent determinant equation Eq. (42) matches the corrected coefficient.)
- **Lean counterexample**: `Papers.arxiv_1507_03803.DiffTransform.counterexample_sl_right_bc_typo` (`Papers/arxiv_1507_03803/Eigenvalue.lean`), showing at $A_{21} = 1, A_{22} = 0, \mu = \pi/2, C = 0, D = 1$ (where $y(x) = \sin(\frac{\pi}{2} x)$ solves the ODE with regular boundary conditions) that the duplicated expression evaluates to $0$ whereas $A_{21} y(1) + A_{22} y'(1) = 1 \neq 0$.
- **Formalized statement**: `sl_right_bc_trig_coeffs` in `Papers/arxiv_1507_03803/Eigenvalue.lean`.

## Source & Attribution

- **Title**: *$\alpha$-Parameterized Differential Transform Method*
- **Author(s)**: K. Aydemir, O. Sh. Mukhtarov
- **Copyright**: Copyright © 2015 K. Aydemir, O. Sh. Mukhtarov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.03803 (`arXiv:1507.03803v1`); arXiv math.CA (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a formalization in Lean 4 of K. Aydemir and O. Sh. Mukhtarov, *$\alpha$-Parameterized Differential Transform Method* (`arXiv:1507.03803v1`, `Submision.tex`, Sections 2–4, lines 255–730). Every theorem and definition is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions and no open conjectures assumed. All declarations live inside `namespace Papers.arxiv_1507_03803.DiffTransform` and are built directly on Mathlib's `iteratedDeriv`, `iteratedDerivWithin`, `taylorCoeffWithin`, `FormalMultilinearSeries`, `HasFPowerSeriesOnBall`, and `AnalyticOn`.

Figure 1 (`tanx.eps` in the arXiv source archive, line 669 of `Submision.tex`) plots the real graphical intersections of $y = \tan\mu$ and $y = 2\mu / (1 - \mu^2)$ (Eq. (50)) on $[-10, 10]$; those oscillatory intersections and the corresponding positive eigenvalues are formalized analytically in `SpecialEigenvalue.lean` (`exists_specialSLEigenvalue_in_Ioo` and `specialSL_tan_eq_of_eigenvalue`), alongside the spurious origin root $\mu = 0$ (`not_exists_specialSLEigenpair_zero`) and the negative hyperbolic eigenvalue missed by the real trigonometric plot (`exists_neg_specialSLEigenvalue`). Five statement discrepancies identified in `arXiv:1507.03803v1` are recorded with Lean counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`Submision.tex`, `arXiv:1507.03803v1`) | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(3), items i)–v)) & Section 3 (Eqs. (4)–(7), Definition 1, Remarks 1–2) | `Papers/arxiv_1507_03803/Defs.lean` | Classical DTM (`classicalDTM`, `classicalInverseDTM`), analytic inversion, classical operations i)–v), endpoint and $\alpha$-p transforms (`endpointDTM`, `alphaCenter`, `alphaDTM`, `alphaInverseDTM`, `alphaApprox`), $N$-term truncation (`alphaApproxTrunc`), endpoint specialization at $\alpha = 0, 1$, and $C^\infty$ non-analytic counterexamples. |
| Section 3, Theorems 1–6 (Eqs. (8)–(11)) | `Papers/arxiv_1507_03803/Operations.lean` | Constants, scalar multiplication, additivity/subtractivity, $m$-th iterated derivatives and termwise differentiation of `alphaInverseDTM`/`alphaApprox`, monomial formula and affine/quadratic benchmarks (`alphaApprox_affine`, `alphaApprox_sq`), and the Leibniz product rule (`alphaDTM_mul`). |
| Section 4 ODE engine (Eqs. (16), (25)–(27), (34), (39)) | `Papers/arxiv_1507_03803/LinearODE.lean` | Two-step Helmholtz recurrence (`IsHelmholtzRecurrence`, `helmholtzSeq`, `isHelmholtzRecurrence_alphaDTM_of_ode`), entire basis `cosSeries`/`sinSeries` across all $\lambda \in \mathbb{R}$, inverse-transform and termwise derivative evaluations, and general $C^2$ solution theorems on `[a, b]` and `[0, 1]`. |
| Section 4, Example 1 (Eqs. (12)–(20)) | `Papers/arxiv_1507_03803/BoundaryValue.lean` | Exact Dirichlet problem `y'' + μ^2 y = 0`, `y(0) = 0`, `y(1) = 1` (`IsBVP1Sol`, `bvp1ExactSol`), infinite-order $\alpha$-p DTM recovery (`alphaInverseDTM_bvp1Infinite_eq_exact`), and the $N = 5$ polynomial approximation and exact Cramer coefficients (`bvp1Approx5`, `bvp1DetPoly5`, `bvp1ExactA5`, `bvp1ExactB5`, `bvp1Approx5_bc_unique`). |
| Section 4, Example 2, general Sturm–Liouville problem (Eqs. (21)–(45)) | `Papers/arxiv_1507_03803/Eigenvalue.lean` | Separated regular Sturm–Liouville eigenpairs (`IsSLEigenpair`, `IsRegularSLBC`), characteristic series `slP11`–`slP22` and determinant `slCharDet`, direct boundary evaluation bridges, $\alpha$-independence (`slCharDet_independent_alpha`), master spectral equivalence (`isSLEigenvalue_iff_slCharDet_eq_zero`), oscillatory and hyperbolic characteristic equations, and Example 2 discrepancy witnesses. |
| Section 4, Example 2, specialized Robin problem (Eqs. (46)–(57), Figure 1) | `Papers/arxiv_1507_03803/SpecialEigenvalue.lean` | Robin problem `y(0) + y'(0) = 0, y(1) - y'(1) = 0` (`IsSpecialSLEigenpair`), tangent equation (`specialSL_tan_eq_of_eigenvalue`), infinitely many positive eigenvalues (`exists_specialSLEigenvalue_in_Ioo`), non-eigenvalue `λ = 0`, genuine negative hyperbolic eigenvalue (`exists_neg_specialSLEigenvalue`), $N = 6$ truncated boundary matrix (`specialApproxA11`–`specialApproxA22`, `special_trunc6_left_bc`, `special_trunc6_right_bc`), exact $\alpha = 1 / 2$ quintic (`specialApproxCharDet_half`), and positive/negative root existence in `(5, 6)` and `(-3, -2)`. |

## Verification

To verify compilation of all modules in this package:

```bash
lake build --no-ansi -q Papers_arxiv_1507_03803
```
