# Linear Non-Homogeneous Higher-Order ODEs with Simple Step-Function Coefficients (`arXiv:1505.06247v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, *"On a linear non-homogeneous ordinary differential equation of the higher order whose coefficients are real-valued simple step functions"* (`arXiv:1505.06247v1`, 2015).

## Formalization Notes

Statement discrepancy identified while formalizing Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze, *"On a linear non-homogeneous ordinary differential equation of the higher order whose coefficients are real-valued simple step functions"*, `arXiv:1505.06247v1` (`PanGioCharg.tex`).

---

### 1. Omitted Continuity Hypothesis on $A_n$ in Lemma 3.1

- **Source location**: `arXiv:1505.06247v1` (`PanGioCharg.tex`, Section 3, Lemma 3.1, lines 264–268; operators $L$ and $L_S$ defined at lines 240–261).
- **Statement in `arXiv:1505.06247v1`**:
  For $0 < l$, $m \ge 1$, variable coefficients $A_0, \dots, A_{2m} : \mathbb{R} \to \mathbb{R}$,
  $$L(\Psi)(x) = \sum_{n=0}^{2m} A_n(x) \frac{d^n}{dx^n}\Psi(x), \qquad L_S(\Psi)(x) = \sum_{s=0}^{S-1} \mathrm{Ind}_{\left[\frac{l(2s-S)}{S},\, \frac{l(2s+2-S)}{S}\right[}(x) \sum_{n=0}^{2m} A_n\!\left(\frac{l(2s+1-S)}{S}\right) \frac{d^n}{dx^n}\Psi(x),$$
  Lemma 3.1 states: *"For each $\Psi \in FD^{(2m)}[-l, l[$ we have $L(\Psi) = \lim_{S \to \infty} L_S(\Psi)$."*
- **Note**:
  Section 3 treats variable coefficients that are either continuous or real-valued simple step functions on $[-l, l[$, and the hypothesis $A_n \in C[-l, l]$ is first introduced twenty lines below Lemma 3.1 inside Theorem 3.2 (line 287). Without continuity of $A_n$ at $x \in [-l, l[$, the uniform-grid midpoint $\frac{l(2s+1-S)}{S}$ of the unique cell containing $x$ approaches $x$ from both sides along different residue classes of $S$ whenever $x$ is a rational multiple of $l$ in $(-l, l)$ that is not a dyadic/grid endpoint for those $S$. At an interior jump discontinuity of a simple step-function coefficient, $L_S(\Psi)(x)$ therefore oscillates between the left- and right-hand values of $A_n$ and fails to converge as $S \to \infty$.

  Specifically, let $l = 1$, $m = 1$, $\Psi(x) = 1 \in FD^{(2)}[-1, 1[$, and define simple step-function coefficients on $[-1, 1[$ associated with the two-cell partition $-1 < \frac{1}{3} < 1$:
  $$A_0(x) = \mathrm{Ind}_{[-1, 1/3[}(x) + 2\,\mathrm{Ind}_{[1/3, 1[}(x), \qquad A_1(x) = 0, \qquad A_2(x) = -\mathrm{Ind}_{[-1, 1/3[}(x) - \mathrm{Ind}_{[1/3, 1[}(x).$$
  Every Section 3 standing condition holds simultaneously on $[-1, 1[$: each $A_n$ is a real-valued simple step function, $A_0(x) \ne 0$ and $A_2(x) \ne 0$ for all $x \in [-1, 1[$, and $\sigma_k(x)^2 + \omega_k(x)^2 = (A_0(x) + (k\pi)^2)^2 > 0$ for all $k \ge 1$ and $x \in [-1, 1[$. Since $\Psi^{(0)} = 1$ and $\Psi^{(1)} = \Psi^{(2)} = 0$, we have $L(\Psi)(1/3) = A_0(1/3) = 2$. However, for every $k \ge 1$:
  - when $S = 3k + 1$, $x = \frac{1}{3}$ lies in cell $s = 2k$, whose midpoint is $\frac{4k + 1 - (3k + 1)}{3k + 1} = \frac{k}{3k + 1} < \frac{1}{3}$, so $L_{3k+1}(\Psi)(1/3) = 1$;
  - when $S = 3k + 2$, $x = \frac{1}{3}$ lies in cell $s = 2k + 1$, whose midpoint is $\frac{4k + 3 - (3k + 2)}{3k + 2} = \frac{k + 1}{3k + 2} > \frac{1}{3}$, so $L_{3k+2}(\Psi)(1/3) = 2$.

  Consequently, $\lim_{S \to \infty} L_S(\Psi)(1/3)$ does not exist in $\mathbb{R}$.
- **Lean counterexample**:
  - `Papers.arxiv_1505_06247.lemma31_step_counterexample` (`Papers/arxiv_1505_06247/MainTheorems.lean`), built on `Papers.arxiv_1505_06247.lemma31CounterPartition`, `Papers.arxiv_1505_06247.lemma31CounterCoeff`, and `Papers.arxiv_1505_06247.not_exists_tendsto_gridApproxDiffOp_lemma31Counter` (`Papers/arxiv_1505_06247/FourierDiff.lean`), proves simultaneously that $\Psi = 1 \in FD^{(2)}[-1, 1[$, each $A_n$ ($0 \le n \le 2$) is a simple step function on $[-1, 1[$, $A_0(x) \ne 0$, $A_2(x) \ne 0$, $\sigma_k(x)^2 + \omega_k(x)^2 > 0$ for all $k \ge 1$ and $x \in [-1, 1[$, $L(\Psi)(1/3) = 2$, and there is no real limit $y$ such that $L_S(\Psi)(1/3) \to y$ as $S \to \infty$.
- **Amended Lean statements**:
  - `Papers.arxiv_1505_06247.tendsto_gridApproxDiffOp_of_continuousWithinAt` (`Papers/arxiv_1505_06247/FourierDiff.lean`): for any function $\Psi : \mathbb{R} \to \mathbb{R}$ and any $x \in [-l, l[$ at which each $A_n$ ($0 \le n \le 2m$) is continuous within $[-l, l[$, $\lim_{S \to \infty} L_S(\Psi)(x) = L(\Psi)(x)$ (matching the operator $L$ on $FD^{(2m)}[-l, l[$ without requiring extra differentiability hypotheses on $\Psi$).
  - `Papers.arxiv_1505_06247.tendsto_gridApproxDiffOp_of_continuousOn_Icc` (`Papers/arxiv_1505_06247/FourierDiff.lean`): if $A_n \in C[-l, l]$ for every $0 \le n \le 2m$ (matching the continuity hypothesis of Theorem 3.2 at line 287), then $\lim_{S \to \infty} L_S(\Psi)(x) = L(\Psi)(x)$ for every $\Psi : \mathbb{R} \to \mathbb{R}$ (in particular every $\Psi \in FD^{(2m)}[-l, l[$) and every $x \in [-l, l[$.

## Source & Attribution

- **Title**: *On a linear non-homogeneous ordinary differential equation of the higher order whose coefficients are real-valued simple step functions*
- **Authors**: Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze (I. Vekua Institute of Applied Mathematics, Tbilisi State University; Department of Mathematics, Georgian Technical University)
- **Copyright**: Copyright © 2015 Gogi Pantsulaia, Khatuna Chargazia, and Givi Giorgadze (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1505.06247 — formalized version: `arXiv:1505.06247v1` (submitted 18 May 2015; compiled TeX source `PanGioCharg.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — canonical license deed: https://creativecommons.org/licenses/by/3.0/ ; full legal code: https://creativecommons.org/licenses/by/3.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed and provided by its authors on an "as-is" basis, without warranties or conditions of any kind, as set forth in the Disclaimer of Warranties and Limitation on Liability in Sections 5 and 6 of CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1505_06247/*.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:1505.06247v1`, translating and formalizing its mathematical definitions, theorems, proofs, and concrete differential equation examples in Lean 4 (with a statement discrepancy in Lemma 3.1 documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Axiomatic Status

- **Axiomatic foundation**: Proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorem axioms, and zero open-conjecture hypotheses.
- **Coverage of `arXiv:1505.06247v1`**: Every formalizable mathematical definition, lemma, theorem, remark, and concrete benchmark differential equation in Sections 1–4 of `PanGioCharg.tex` (lines 1–793) is formalized:
  - **Section 2** (lines 160–232): the Fourier-differentiable vector space $FD^{(n)}[-l, l[$, characteristic symbols $\sigma_k$ and $\omega_k$ (2.1)–(2.2), **Theorem 2.1** (proved via Cantor's trigonometric uniqueness theorem), and **Theorem 2.2** (proved via weighted $\ell^1$ decay of resolved harmonic coefficients and term-by-term differentiation).
  - **Section 3** (lines 237–505): uniform $S$-grid decomposition of $[-l, l[$, operators $L$ and $L_S$, **Lemma 3.1** (both the sharp repaired convergence theorems under coefficient continuity and a compiling step-function counterexample at an interior jump discontinuity), **Theorem 3.2** (plus proof of coefficient constancy on $[-l, l[$ and $[-l, l]$ under the quadratic-Hölder condition), **Remark 3.3**, finite partitions and simple step functions on $[-l, l[$, and **Theorem 3.4** on $(-l, l) \setminus G$.
  - **Section 4** (lines 512–743): the explicit 22nd-order step-coefficient ODE (4.1) on $[-\pi, \pi[$, **Definition 4.1** of $FD^{(22)}([-\pi, \pi] \setminus G)$, exact symbolic rational branch formulas and ODE satisfaction for (4.1), **Remark 4.1** for general $2M$-th order step-coefficient ODEs forced by trigonometric polynomials, and **Remark 4.2** together with the 2nd-order constant-coefficient ODE (4.4) and its four-quarter step embedding.
- **Informal prose & numerical scripts**: The closing paragraph of Section 4 (`PanGioCharg.tex`, lines 745–752, numbered `Remark 4.1` by the LaTeX theorem counter) is an informal qualitative comment suggesting that step-function approximations of continuous coefficients should yield good solution approximations under unspecified `"nice restrictions"`, and states no formal mathematical claim. Section 4's numerical MATLAB plotting listings and EPS figures (`IPM1.eps`, `IPM2.eps`) are captured mathematically through exact closed-form trigonometric branch solutions, $FD^{(22)}$ / piecewise-$FD$ membership theorems, and differential equation verification theorems.

## Supporting Trigonometric Uniqueness Theory

Theorem 2.1 equates a formal trigonometric series whose partial sums converge pointwise on $[-l, l[$ to $L(\Psi_p)$ with the forcing series of $f$, requiring Cantor's uniqueness theorem for trigonometric series to conclude coefficientwise equality before algebraically solving for the harmonic coefficients of $L(\Psi_p)$. This general harmonic-analysis theory is developed in `PaperLib.Analysis.Fourier.CantorUniqueness.Basic` and `PaperLib.Analysis.Fourier.CantorUniqueness.Uniqueness`:

- `Fourier.trigPartialSum`, `Fourier.trigSeries`, `Fourier.fourierCosCoeff`, `Fourier.fourierSinCoeff` (`PaperLib/Analysis/Fourier/CantorUniqueness/Basic.lean`): trigonometric partial sums and series on $[-l, l]$, orthogonality on $[-l, l]$, iterated derivatives of harmonics, and Cantor–Lebesgue coefficient decay $c_k \to 0, d_k \to 0$ from pointwise convergence on $(-l, l)$.
- `Fourier.formalSecondIntegral`, `Fourier.hasSchwarzDerivAt_formalSecondIntegral`, `Fourier.eq_zero_of_tendsto_trigPartialSum_Ioo`, `Fourier.eq_zero_of_tendsto_trigPartialSum_Ico`, `Fourier.eq_of_tendsto_trigPartialSum_Ico` (`PaperLib/Analysis/Fourier/CantorUniqueness/Uniqueness.lean`): Riemann's formal second integral $F(x) = \frac{c_0}{4} x^2 - \sum_{k=1}^\infty (\frac{l}{k\pi})^2 (c_k \cos\frac{k\pi x}{l} + d_k \sin\frac{k\pi x}{l})$, Riemann's Localization Lemma $D^2 F(x) = s(x)$ via $\mathrm{sinc}^2$ summation, Schwarz's second symmetric derivative convexity rigidity, and Cantor's uniqueness theorem on $(-l, l)$ and $[-l, l[$.

## Section-to-Module Mapping

| Paper section (`PanGioCharg.tex`) | Mathematical content | Lean 4 module | Key declarations (`namespace Papers.arxiv_1505_06247`) |
|:--- |:--- |:--- |:--- |
| Section 2 (lines 166–171) | Function space $FD^{(n)}[-l, l[$ and $\ell^1$ Fourier sequence predicate | `Papers/arxiv_1505_06247/FourierDiff.lean` | `IsIteratedDifferentiableOn`, `MemFourierDiff`, `fourierDiffSubmodule`, `contDiff_and_memFourierDiff_trigSeries`, `IsFourierSeqInL1` |
| Section 2 (lines 174–177, 198–232) | Characteristic symbols $\sigma_k, \omega_k$ (2.1)–(2.2), resolved series (2.5), (2.7), active differentiation order | `Papers/arxiv_1505_06247/CharacteristicSymbols.lean` | `sigmaConst`, `omegaConst`, `resolvedCosCoeff`, `resolvedSinCoeff`, `constCoeffParticularLimit`, `constCoeffParticularSeries`, `sum_iteratedDeriv_constCoeffParticularPartialSum`, `activeOrder` |
| Section 2, Theorems 2.1 & 2.2 (lines 180–232) | Constant-coefficient particular solutions in $FD^{(2m)}[-l, l[$ and under $\ell^1$ Fourier forcing | `Papers/arxiv_1505_06247/MainTheorems.lean` | `isConstODESolutionOn_constCoeffParticularLimit`, `isConstODESolutionOn_constCoeffParticularLimit_of_memFourierDiff`, `isConstODESolutionOn_constCoeffParticularSeries`, `isConstODESolutionOn_constCoeffParticularSeries_of_continuousOn`, `memFourierDiff_two_mul_and_isConstODESolutionOn_of_leading_ne_zero` |
| Section 3 (lines 240–268, 431–449) | Finite partitions of $[-l, l[$, simple step functions, joint breakpoints, uniform $S$-grid, and operators $L, L_S$ | `Papers/arxiv_1505_06247/StepPartitions.lean`, `Papers/arxiv_1505_06247/FourierDiff.lean` | `IntervalPartition`, `stepFun`, `IsSimpleStepOn`, `jointBreakpoints`, `uniformSubinterval`, `uniformMidpoint`, `varDiffOpWithin`, `gridApproxDiffOp` |
| Section 3, Lemma 3.1 (lines 264–268) | Pointwise limit $L(\Psi) = \lim_{S \to \infty} L_S(\Psi)$ under continuity of $A_n$ and step-function counterexample | `Papers/arxiv_1505_06247/FourierDiff.lean`, `Papers/arxiv_1505_06247/MainTheorems.lean` | `tendsto_gridApproxDiffOp_of_continuousWithinAt`, `tendsto_gridApproxDiffOp_of_continuousOn_Icc`, `not_exists_tendsto_gridApproxDiffOp_lemma31Counter`, `lemma31_step_counterexample` |
| Section 3, Theorem 3.2 & Remark 3.3 (lines 274–429) | Variable-coefficient ODE (3.1) under quadratic-Hölder symbol bounds, coefficient constancy rigidity, and deduction of Theorem 2.2 | `Papers/arxiv_1505_06247/StepPartitions.lean`, `Papers/arxiv_1505_06247/CharacteristicSymbols.lean`, `Papers/arxiv_1505_06247/MainTheorems.lean` | `eq_of_abs_sub_le_mul_sq_on_Ico`, `coeff_eq_at_neg_left_of_quadratic_holder`, `isODESolutionOn_varParticularSeriesUnitA0_of_quadratic_holder`, `isODESolutionOn_and_const_on_Icc_of_quadratic_holder`, `isConstODESolutionOn_via_theorem_3_2` |
| Section 3, Theorem 3.4 (lines 441–505) | Particular solution (3.7) of step-coefficient ODE (3.1)–(3.2) on $(-l, l) \setminus G$ | `Papers/arxiv_1505_06247/MainTheorems.lean` | `isODESolutionOn_stepCoeff_varParticularSeries`, `isODESolutionOn_stepCoeff_of_continuousOn`, `contDiffOn_and_isODESolutionOn_stepCoeff_of_leading_ne_zero` |
| Section 4, Definition 4.1, ODE (4.1), Remarks 4.1 & 4.2, ODE (4.4) (lines 516–743) | Piecewise $FD$ spaces, 22nd-order step-coefficient ODE (4.1), general trigonometric-polynomial forcing, and 2nd-order constant-coefficient ODE (4.4) | `Papers/arxiv_1505_06247/FourierDiff.lean`, `Papers/arxiv_1505_06247/CharacteristicSymbols.lean`, `Papers/arxiv_1505_06247/GraphicalExamples.lean` | `MemPiecewiseFourierDiff`, `MemPiQuarterFourierDiff22`, `ode41Coeff`, `ode41Solution`, `ode41Branch_zero`..`ode41Branch_three`, `memPiQuarterFourierDiff22_ode41Solution`, `ode41Solution_satisfies_eq_4_1`, `memPiecewiseFourierDiff_and_isODESolutionOn_of_trigPartialSum`, `ode44Solution`, `isODESolutionOn_ode44_piQuarter_step`, `ode44Solution_satisfies_eq_4_4`, `degZeroCoeff_sharpness_witness` |

## Verification Commands

From the package root:

```bash
lake build --no-ansi -q Papers_arxiv_1505_06247
```
