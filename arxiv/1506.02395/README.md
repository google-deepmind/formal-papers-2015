# On Statistical Arc Length of the Riemann $Z(t)$-Curve

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Moser's paper *"On statistical arc length of the Riemann $Z(t)$-curve"* (`arXiv:1506.02395v1`, English remake of *Acta Math. Univ. Comen.* 54–55 (1988), 147–163).

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips encountered in `main.tex` (`arXiv:1506.02395v1`, Jan Moser, *"On statistical arc length of the Riemann $Z(t)$-curve"*), together with the corresponding Lean counterexamples and amended formulations proved under standard Lean axioms in `Papers/arxiv_1506_02395/Errata.lean` and `Papers/arxiv_1506_02395/ArcLengthApprox.lean`.

### 1. Missing Interval-Length Factor $U$ in Lemma 1, Eq. `(2.1)`

- **Source location**: Section 2, lines 357–370, Lemma 1, Eq. `(2.1)`.
- **Note**: After establishing the pointwise bound
  $$\sqrt{1 + \{Z'(t)\}^2} = \sqrt{1 + \{Z_1(t)\}^2} + \mathcal{O}\bigl(T^{-1/12}\ln^3 T\bigr), \quad t \in [T, T + U],$$
  Eq. `(2.1)` integrates both sides over $[T, T + U]$ for $U \in (0, \sqrt{T}]$ and states
  $$L(T, U) = \int_T^{T+U} \sqrt{1 + \{Z_1(t)\}^2}\,\mathrm{d}t + \mathcal{O}\bigl(T^{-1/12}\ln^3 T\bigr),$$
  omitting the interval-length factor $U$ produced by integrating a pointwise remainder over an interval of length $U$.
- **Counterexample to the integration step** (`Papers/arxiv_1506_02395/Errata.lean`): The smooth witness functions `errataZ1`, `errataR1`, and `errataZDeriv = errataZ1 + errataR1` satisfy all pointwise hypotheses used in Section 2 (`abs_errataZ1_le`, `abs_errataR1_le`, `abs_errataZDeriv_sq_sub_le`, `abs_sqrt_errataZDeriv_sub_le`), yet at $U = \sqrt{T}$ their integrated square-root difference is bounded below by $\frac{2}{7} T^{1/4} \ln T$ (`two_sevenths_mul_le_integral_errata`) and is not $\mathcal{O}(T^{-1/12} \ln^3 T)$ (`not_isBigO_integral_errata_unscaled`).
- **Amended statements** (`Papers/arxiv_1506_02395/ArcLengthApprox.lean`, `Errata.lean`):
  - Restoring the factor $U$ yields
    $$L(T, U) = \int_T^{T+U} \sqrt{1 + \{Z_1(t)\}^2}\,\mathrm{d}t + \mathcal{O}\bigl(U\,T^{-1/12}\ln^3 T\bigr)$$
    uniformly for $U \in (0, \sqrt{T}]$ (`exists_abs_riemannArcLength_sub_le_scaled`, `abs_integral_sqrt_one_add_sq_sub_le`, `isBigO_integral_errata_scaled`).
  - Using the $1$-Lipschitz property of $x \mapsto \sqrt{1 + x^2}$ sharpens the uniform error on $U \in (0, \sqrt{T}]$ to $\mathcal{O}(U\,T^{-1/4}\ln T)$ (`exists_abs_riemannArcLength_sub_le_sharp`), which recovers the printed unscaled remainder $\mathcal{O}(T^{-1/12}\ln^3 T)$ whenever $U \le T^{1/6} \ln^2 T$ (`exists_abs_riemannArcLength_sub_le_unscaled_of_le`) and in particular for every fixed $U > 0$ (`exists_abs_riemannArcLength_sub_le_fixed_U`).

### 2. Missing Normalization Factor $\sqrt{3 / \pi}$ in Gaussian Density Eq. `(3.2)`

- **Source location**: Section 3.1, line 415, Eq. `(3.2)`, compared with Section 5, line 561, Eq. `(5.1)`.
- **Note**: Eq. `(3.2)` prints the one-dimensional Gaussian density as
  $$w_\infty(\Phi_1) = \frac{1}{2}\frac{1}{\ln^{3/2} P} e^{-\beta \Phi_1^2}, \qquad \beta = \frac{3}{4 \ln^3 P},$$
  omitting the Gaussian normalization constant $\sqrt{3 / \pi}$. In Section 5, Eq. `(5.1)` uses the properly normalized prefactor $\sqrt{3 / \pi}\,(\ln P)^{-3/2} F(\beta)$, which matches the true normal density of variance $\frac{2}{3}\ln^3 P$ from Lemma 2.
- **Counterexample** (`Papers/arxiv_1506_02395/Errata.lean`): For every $P > 1$, the printed expression `printedGaussianDensity` integrates over $\mathbb{R}$ to $\sqrt{\pi / 3} > 1$ rather than $1$ (`integral_printedGaussianDensity_eq`, `one_lt_integral_printedGaussianDensity`, `integral_printedGaussianDensity_ne_one`), disagrees with Eq. `(5.1)` (`printedAsympExpIntegrand_ne_five_one`), and shifts the leading asymptotic constant of $E_\infty(\sqrt{1 + \Phi_1^2})$ from $(6\pi)^{-1/2}$ to $(3\sqrt{2})^{-1}$ (`tendsto_printedAsympExpIntegrand_div`).
- **Amended statement** (`Papers/arxiv_1506_02395/AsymptoticLength.lean`): Restoring $\sqrt{3 / \pi}$ defines `statGaussianDensity`, which equals `ProbabilityTheory.gaussianPDFReal 0 ((2/3) (log P)^3)` (`statGaussianDensity_eq_gaussianPDFReal`), has unit integral (`integral_statGaussianDensity_eq_one`), satisfies Eq. `(5.1)` identically (`statAsympExpIntegrand_eq_moserBesselF`), and yields the exact main Theorem Eq. `(3.8)` (`tendsto_statAsympExpIntegrand_div`).

### 3. Printed Series for $K_0(z)$ and Boundedness Claim $\psi(m + 1) = \mathcal{O}(1)$ in Section 5

- **Source location**: Section 5, lines 589 and 608.
- **Discrepancies**:
  1. Line 589 prints the power series for $K_0(z)$ as
     $$I_0(z)\ln\frac{z}{2} + \sum_{m=1}^\infty \frac{z^{2m}}{2^m (m!)^2}\psi(m + 1),$$
     with a $+$ sign instead of $-$ on $I_0(z)\ln(z/2)$, denominator $2^m$ instead of $2^{2m}$, and summation starting at $m = 1$ (omitting the $m = 0$ term $\psi(1) = -\gamma$).
  2. Line 608 writes $\psi(m + 1), \psi(n + m + 1) = \mathcal{O}(1)$ as a uniform bound in $m$, whereas $\psi(m + 1) = H_m - \gamma \sim \ln(m + 1) \to +\infty$.
- **Counterexamples** (`Papers/arxiv_1506_02395/Errata.lean`):
  1. At $z = 1 / 2$, `printedBesselK0Series (1 / 2) < 0` (`printedBesselK0Series_one_half_neg`), whereas $K_0(1 / 2) > 0$, so `printedBesselK0Series (1 / 2) ≠ Real.besselK 0 (1 / 2)` (`printedBesselK0Series_one_half_ne_besselK`).
  2. From $\psi(m + 1) = H_m - \gamma$ (`digamma_nat_add_one_eq_harmonic`), $\psi(m + 1) \to +\infty$ (`tendsto_digamma_nat_add_one_atTop`), giving a counterexample to $\psi(m + 1) = \mathcal{O}(1)$ (`not_isBigO_digamma_nat_add_one`), while $\psi(m + 1) - \ln(m + 1) = \mathcal{O}((m + 1)^{-1})$ (`isBigO_digamma_nat_add_one_sub_log`).
- **Amended statements** (`Papers/arxiv_1506_02395/Errata.lean`, `AsymptoticLength.lean`):
  - Restoring the minus sign, $2^{2m}$ denominator, and $m = 0$ term yields the exact identity `besselK_zero_eq_repairedBesselK0Series`:
    $$K_0(z) = -I_0(z)\ln\frac{z}{2} + \sum_{m=0}^\infty \frac{(z/2)^{2m}}{(m!)^2}\psi(m + 1) \qquad (z > 0).$$
  - In `AsymptoticLength.lean`, the small-argument asymptotics $K_0(x) = \ln(2/x) + \mathcal{O}(1)$ and $K_1(x) = x^{-1} + \mathcal{O}(x(|\ln x| + 1))$ as $x \to 0^+$ (`besselK_zero_sub_log_isBigO`, `besselK_one_sub_inv_isBigO`) are proved directly from Schläfli's integral and $K_0' = -K_1$, yielding the paper's exact asymptotic $F(\beta) = \frac{2}{3}\ln^3 P + \mathcal{O}(\ln\ln P)$ (`moserBesselF_asymp`) and Theorem Eq. `(3.8)`.

### 4. Minor Typographical Slips Noted During Formalization

- **Section 4.2, line 529 (proof of Lemma 3)**: The intermediate display prints $\ln^3 P$ instead of $\ln^3(P / n)$ before bounding the third absolute moment strictly by $(8 / n^{3/2}) \ln^3(P / n)$ on line 531. `integral_abs_statPhaseSummand_cube_lt` establishes the exact bound with $\ln^3(P / n)$.
- **Section 5, line 580**: Schläfli's integral prints $K_\nu(t)$ instead of $K_\nu(z)$ on the right-hand side; the integration variable is $t$ and the parameter is $z$.

## Source & Attribution

- **Title**: *On statistical arc length of the Riemann $Z(t)$-curve*
- **Author(s)**: Jan Moser
- **Copyright**: Copyright © 2015 Jan Moser (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.02395 (`arXiv:1506.02395v1`); Acta Math. Univ. Comen., 54-55 (1988), 147-163
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Status

Every theorem, lemma, definition, corollary, and proof step in Sections 2–5 of `main.tex` — together with the cited Riemann–Siegel derivative approximation Eq. `(1.3)` (Moser 1981) and van der Corput $(1/6, 2/3)$ exponential-sum estimate (Titchmarsh 1951) underlying Section 2 — is proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or megatheorems. Statement discrepancies encountered in the source are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

Background remarks in Section 1 citing external results not used in the paper's proofs (Remark 1 on the Riemann hypothesis separating zeros of $Z$ and $Z'$, Eq. `(1.2)` from `arXiv:1404.1717`, Remark 2 on the Dirac operator, and Section 1.3 Eqs. `(1.4)`–`(1.6)` / Remark 3 on metamorphoses from `arXiv:1501.07705`) are motivational context and are not formalized.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_1506_02395` across the four modules under `Papers/arxiv_1506_02395/`.

| File | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1506_02395/ArcLengthApprox.lean` | Section 1 Eqs. `(1.1)`, `(1.3)`; Section 2 & Lemma 1 Eqs. `(2.1)`–`(2.2)` | `riemannArcLength`, `approxDerivMain`, `approxDerivRem`, `exists_abs_approxDerivRem_le`, `exists_abs_approxDerivMain_le`, `exists_abs_deriv_hardyZ_sq_sub_le`, `exists_abs_sqrt_deriv_hardyZ_sub_le`, `exists_abs_riemannArcLength_sub_le_scaled`, `exists_abs_riemannArcLength_sub_le_sharp`, `exists_abs_riemannArcLength_sub_le_unscaled_of_le` |
| `Papers/arxiv_1506_02395/StochasticModel.lean` | Section 3.1–3.2 Eqs. `(3.1)`, `(3.3)`–`(3.4)`, Remark 4; Section 4 Lemmas 2–3 Eqs. `(4.1)`–`(4.2)`, Remark 5 | `phaseMeasure`, `phaseSpaceMeasure`, `iIndepFun_coord_phaseSpaceMeasure`, `statPhaseProcess`, `continuous_statPhaseProcess`, `statArcProcess`, `integral_statArcProcess_eq`, `integral_statPhaseProcess_eq_zero`, `tendsto_variance_statPhaseProcess_div_uniform`, `lyapunov_ratio_statPhaseProcess_lt`, `tendsto_lyapunov_ratio_statPhaseProcess_zero`, `tendstoInDistribution_std_statPhaseProcess` |
| `Papers/arxiv_1506_02395/AsymptoticLength.lean` | Section 3 Eqs. `(3.2)`, `(3.5)`–`(3.9)`, Definition, Theorem, Corollary; Section 5 Eqs. `(5.1)`–`(5.3)` and asymptotics | `statGaussianParam`, `statGaussianDensity`, `statGaussianDensity_eq_gaussianPDFReal`, `integral_statGaussianDensity_eq_one`, `statAsympExpIntegrand`, `statAsympExpPhi2`, `statArcLength`, `moserBesselF`, `statAsympExpIntegrand_eq_moserBesselF`, `moserBesselF_eq_besselK`, `besselK_zero_half_beta_asymp`, `besselK_one_half_beta_asymp`, `moserBesselF_asymp`, `tendsto_statAsympExpIntegrand_div`, `tendsto_statArcLength_div_uniform`, `tendsto_statArcLength_div` |
| `Papers/arxiv_1506_02395/Errata.lean` | Counterexamples and repairs for Sections 2, 3, and 5 | `printedGaussianDensity`, `integral_printedGaussianDensity_ne_one`, `printedAsympExpIntegrand_ne_five_one`, `not_isBigO_integral_errata_unscaled`, `isBigO_integral_errata_scaled`, `printedBesselK0Series_one_half_ne_besselK`, `not_isBigO_digamma_nat_add_one`, `besselK_zero_eq_repairedBesselK0Series` |

## Shared Mathematical Infrastructure

The paper is stated directly on canonical shared types and theorems:
- Hardy's $Z$-function `hardyZ` (`Mathlib.NumberTheory.LSeries.HardyZ`), Riemann–Siegel phase `RiemannSiegel.theta` (`PaperLib.NumberTheory.LFunctions.RiemannSiegel`), and the supporting Riemann–Siegel modules `PaperLib.NumberTheory.RiemannSiegel.{Basic,ExponentialSum,OscillatoryIntegral,ApproxFuncEq,HardyZDeriv}` proving smoothness of `hardyZ`, the van der Corput $(1/6, 2/3)$ Dirichlet-polynomial bound, the unsmoothed Hardy–Littlewood approximate functional equation on the critical strip, and Moser's 1981 derivative formula Eq. `(1.3)`.
- Canonical uniform phase probability space `TauCeti.Probability.uniformMeasure` + `Measure.infinitePi`, Gaussian density `ProbabilityTheory.gaussianPDFReal`, and Lyapunov/Lindeberg–Feller central limit theorem `PaperLib.Probability.CentralLimitTheorem.LindebergFeller`.
- Modified Bessel functions `Real.besselK` (`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind`), `Real.besselI` (`TauCeti.Analysis.SpecialFunctions.BesselI`), and real digamma `Real.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`).
