# Formalization of `arXiv:1511.03448v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tao Tao and Liqun Zhang's convex integration construction of continuous
periodic weak solutions to the three-dimensional inviscid Boussinesq equations on $T^3 \times [0, 1]$.

## Formalization Notes

This section records four minor, repairable discrepancies observed in the compiled LaTeX source
`main.tex` of Tao Tao and Liqun Zhang, *On The Continuous Periodic Weak Solutions Of Boussinesq
Equations* (`arXiv:1511.03448v2`, submitted 2015-11-11). Each entry is backed by a verified
counterexample on the canonical periodic carrier `T³ × [0, 1]` under standard Lean axioms in
`ErrataCounterexamples.lean`, together with the sharp repaired formulation proved in the main
formalization.

### 1. Sign of the Buoyancy Term in the Weak Momentum Equation

- **Location**: `main.tex:295` (Section 1, weak formulation of Equation (1.1)).
- **Source statement**: The classical momentum equation (`main.tex:284`, Equation (1.1)) is
  $\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = \theta e_3$,
  whereas the weak momentum identity (`main.tex:295`) writes
  $$\int_0^1 \int_{T^3} \bigl(\partial_t \varphi \cdot v + \nabla \varphi : v \otimes v + p\,\operatorname{div}\varphi - \theta e_3 \cdot \varphi\bigr)\,dx\,dt = 0.$$
- **Issue**: Multiplying the classical equation by a smooth compactly supported test field
  $\varphi \in C_c^\infty(T^3 \times (0, 1); \mathbb{R}^3)$ and integrating by parts flips the
  signs of all three left-hand derivative terms, giving
  $$-\int_0^1 \int_{T^3} \bigl(\partial_t \varphi \cdot v + \nabla \varphi : v \otimes v + p\,\operatorname{div}\varphi\bigr)\,dx\,dt = \int_0^1 \int_{T^3} \theta e_3 \cdot \varphi\,dx\,dt,$$
  so moving the buoyancy term to the left-hand side produces $+\theta e_3 \cdot \varphi$, not
  $-\theta e_3 \cdot \varphi$.
- **Counterexample**: `Papers.arxiv_1511_03448.erratum_weak_momentum_sign` constructs the
  smooth static solution $v \equiv 0$, $p(x, t) = -\cos(x_3)$, $\theta(x, t) = \sin(x_3)$ on
  $T^3 \times [0, 1]$, proving that it solves the classical Boussinesq system and the
  sign-corrected weak formulation (`IsWeakBoussinesqSolution`), yet fails the literal minus-sign
  weak momentum identity (`IsLiteralWeakMomentumSign`).
- **Formalization**: `Papers.arxiv_1511_03448.IsWeakBoussinesqSolution` (`Defs.lean`) uses the
  sign-corrected buoyancy term $+\theta \langle e_3, \varphi \rangle$, which is proved consistent
  with the classical Boussinesq-Reynolds system and uniform limits in `WeakSolutions.lean`
  (`IsBoussinesqReynolds.isWeakBoussinesqSolution_of_zero`,
  `isWeakBoussinesqSolution_of_tendsto`).

### 2. Missing Zero-Mean Condition on $\theta_0 \in \Theta$ in Theorem 1.1

- **Location**: `main.tex:324, 332–340, 440` (definition of $\Theta$, Theorem 1.1,
  and initial pressure $p_0 = \int_0^{x_3} \theta_0(y)\,dy$).
- **Source statement**: $\Theta := \{\theta \in C^\infty(T^3) : \theta(x) = \bar{\theta}(x_3)\}$
  without a zero-mean restriction, and Theorem 1.1 asserts the existence of $M = M(e) > 0$
  (depending only on $e$) and a periodic weak solution $(v, p, \theta)$ with prescribed kinetic
  energy $e(t)$ and $\|\theta - \theta_0\|_0 < 4M$ for every $\theta_0 \in \Theta$.
- **Issue**: First, the proof's initial pressure $p_0(x_3) = \int_0^{x_3} \theta_0(y)\,dy$
  (`main.tex:440`) is $2\pi$-periodic only if $\int_0^{2\pi} \bar{\theta}(y)\,dy = 0$. More
  fundamentally, testing the weak momentum equation against a spatially constant vertical field
  $\varphi(x, t) = \eta(t) e_3$ forces $\int_0^1 \eta'(t) \int_{T^3} v_3\,dx\,dt + \int_0^1 \eta(t) \int_{T^3} \theta\,dx\,dt = 0$.
  For a prescribed energy $e(t) \equiv 1$, the Cauchy–Schwarz bound on $\int_{T^3} v_3\,dx$
  uniformly bounds $\bigl|\int_0^1 \eta(t)\int_{T^3} \theta\,dx\,dt\bigr|$, which is incompatible
  with any sufficiently large constant background temperature $\theta_0 \equiv C \in \Theta$ and
  $\|\theta - \theta_0\|_0 < 4M$.
- **Counterexample**: `Papers.arxiv_1511_03448.erratum_thm1_literal_false` proves that for
  $e(t) \equiv 1$ and every $M > 0$, there exists a constant $\theta_0 \in \Theta$ (`ThetaClass`)
  for which no continuous periodic weak solution $(v, p, \theta)$ satisfies both
  $\int_{T^3} \|v(x, t)\|^2\,dx = 1$ on $[0, 1]$ and $\|\theta - \theta_0\|_0 < 4M$.
- **Formalization**: Restrict $\theta_0$ to the zero-mean subclass
  `ThetaZeroMean` ($\Theta_0 := \{\theta \in \Theta : \int_{T^3} \theta\,dx = 0\}$), on which
  the periodic primitive $p_0$ exists (`exists_boussinesqReynolds_of_mem_ThetaZeroMean`) and
  Theorem 1.1 (`Papers.arxiv_1511_03448.theorem_1_1`) as well as Remark 1.1
  (`Papers.arxiv_1511_03448.remark_1_1_nontrivial_theta`, using
  $\theta_0(x) = 10M \cos(x_3) \in \Theta_0$) hold in full.

### 3. Missing Zero-Mean Condition on $h \in \Xi$ in Theorem 1.2

- **Location**: `main.tex:328, 358–366, 480` (definition of $\Xi$, Theorem 1.2,
  and initial pressure $p_0 = \int_0^t a(s)\,ds \int_0^{x_3} b(y)\,dy$).
- **Source statement**: $\Xi := \{a(t)b(x_3) : a \in C^\infty([0, 1]),\, b \in C^\infty([0, 2\pi])\}$
  without periodicity or zero-mean conditions on $b$, and Theorem 1.2 asserts the existence of a
  periodic weak solution $(v, p, \theta)$ with prescribed kinetic energy $e(t)$ for every
  $h \in \Xi$.
- **Issue**: As in Theorem 1.1, the initial pressure primitive $\int_0^{x_3} b(y)\,dy$ is
  $2\pi$-periodic only when $\int_0^{2\pi} b(y)\,dy = 0$. Moreover, combining the spatially
  constant temperature test $\phi(x, t) = \zeta(t)$ (giving
  $\frac{d}{dt}\int_{T^3}\theta = \int_{T^3} h$) with the spatially constant vertical momentum
  test $\varphi(x, t) = \eta(t) e_3$ forces
  $\int_0^1 \zeta''(t) \int_{T^3} v_3\,dx\,dt = \int_0^1 \zeta(t) \int_{T^3} h\,dx\,dt$
  for every $\zeta \in C_c^\infty(0, 1)$. For $e(t) \equiv 1$, the left-hand side is bounded by
  Cauchy–Schwarz, contradicting any sufficiently large constant heat source $h \equiv C \in \Xi$.
- **Counterexample**: `Papers.arxiv_1511_03448.erratum_thm2_literal_false` proves that for
  $e(t) \equiv 1$, there exists a constant heat source $h \in \Xi$ (`XiClass`) admitting no
  continuous periodic weak solution $(v, p, \theta)$ with $\int_{T^3} \|v(x, t)\|^2\,dx = 1$ on
  $[0, 1]$.
- **Formalization**: Restrict $h$ to the smooth periodic zero-mean subclass `XiZeroMean`
  ($\Xi_0 := \{a(t)b(x_3) : a \in C^\infty([0, 1]),\, b \in C^\infty(S^1),\, \int_{S^1} b = 0\}$),
  on which the initial data exist (`exists_boussinesqReynolds_of_mem_XiZeroMean`) and Theorem 1.2
  (`Papers.arxiv_1511_03448.theorem_1_2`) holds in full.

### 4. Missing Torus Volume Factor $(2\pi)^3$ in Proposition A.1(i)

- **Location**: `main.tex:3320–3323` (Appendix, Proposition A.1(i), Equation (A.1)).
- **Source statement**: For $k \in \mathbb{Z}^3 \setminus \{0\}$, $\lambda \ge 1$,
  $c \in C^\infty(T^3)$, and $m \in \mathbb{N}$,
  $$\left|\int_{T^3} c(x) e^{i\lambda k \cdot x}\,dx\right| \le \frac{[c]_m}{\lambda^m}.$$
- **Issue**: Integration by parts on $T^3 = (\mathbb{R}/2\pi\mathbb{Z})^3$ (which has volume
  $(2\pi)^3$) bounds the integral by $(2\pi)^3 [c]_m / (\lambda |k|)^m \le (2\pi)^3 [c]_m / \lambda^m$.
  The source omits the torus volume factor $(2\pi)^3$ (equivalently, it uses the unnormalized
  integral $\int_{T^3}$ with the constant valid for the normalized average $\fint_{T^3}$).
- **Counterexample**: `Papers.arxiv_1511_03448.erratum_propA1_i_literal_false` and
  `Papers.arxiv_1511_03448.erratum_propA1_i_complex_literal_false` exhibit
  $c(x) = \cos(x_1)$, $k = e_1$, $\lambda = 1$, $m = 1$, for which
  $\bigl|\int_{T^3} c(x) e^{i k \cdot x}\,dx\bigr| = 4\pi^3 > 1 \ge [c]_1 / 1^1$.
- **Formalization**: `Papers.arxiv_1511_03448.prop_A1_i` (`SubstepConstruction.lean`, backed by
  `PeriodicPDE.norm_integral_mul_oscExp_le_div_pow` in
  `PaperLib/Analysis/PDE/PeriodicHolder.lean`) proves the sharp bound
  $$\left\|\int_{T^3} c(x) e^{i\lambda k \cdot x}\,dx\right\| \le (2\pi)^3 \frac{[c]_m}{\lambda^m},$$
  which suffices identically for all downstream stationary-phase estimates in the paper.

## Source & Attribution

- **Title**: *On The Continuous Periodic Weak Solutions Of Boussinesq Equations*
- **Author(s)**: Tao Tao, Liqun Zhang
- **Copyright**: Copyright © 2015 Tao Tao, Liqun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.03448v2 (`arXiv:1511.03448v2`, submitted 2015-11-11); arXiv math.AP (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Main results formalized** (in `namespace Papers.arxiv_1511_03448`):
  - **Theorem 1.1** (`theorem_1_1`): continuous periodic weak Boussinesq
    solutions (`h = 0`) with any prescribed smooth positive kinetic energy `e(t)` on `[0, 1]` and
    `‖θ - θ₀‖₀ < 4M(e)` for every zero-mean background temperature `θ₀ ∈ ThetaZeroMean`.
  - **Remark 1.1** (`remark_1_1_nontrivial_theta`): explicit non-trivial temperature solution
    `θ ≠ 0` obtained from `θ₀(x) = 10 M cos(x₃) ∈ ThetaZeroMean`.
  - **Theorem 1.2** (`theorem_1_2`): continuous periodic weak Boussinesq
    solutions with prescribed kinetic energy `e(t)` for every zero-mean separable heat source
    `h ∈ XiZeroMean`.
  - **Theorem 1.3** (`theorem_1_3`): for every `M > 0` and `λ > 0`,
    continuous periodic weak Boussinesq solutions (`h = 0`) with small initial velocity
    `‖v(·, 0)‖₀ ≤ 4M`, large thermal energy `∫₀¹ ∫_{T³} |θ|² ≥ λ²`, and velocity oscillation
    `sup_x ‖v(x, t)‖ ≥ λ`, `inf_x ‖v(x, t)‖ ≤ 4M` on `[1/2, 1]`.
  - **Propositions 2.1 & 2.2** (`proposition_2_1`, `proposition_2_2`), **Geometric Lemma 3.1**
    (`geometric_lemma`), **Anti-divergence Lemma 3.1 ($\mathcal{R}$)** (`lemma_3_2_antiDivMat`)
    and **Lemma 3.3 ($\mathcal{G}$)** (`lemma_3_4_antiDivGrad`) (using the paper's compiled
    Section 3 counters, where lowercase `lemma` and capitalized `Lemma` maintain separate
    counters), **Beltrami Identity Proposition 5.1** (`beltrami_outer_real_part`),
    **Energy Estimate Lemma 10.1** (`lemma_10_1_energy_estimate`), **Stationary Phase Proposition
    A.1** (`prop_A1_i`, `prop_A1_ii`, `prop_A1_iii_mat`, `prop_A1_ii_iii`), and all substep
    amplitude (`C^m` and fractional `C^{m,α}`), correction (`C^α`), oscillation (`C^α`),
    transport (`C^α`), and error (`C^0`) estimates (Lemmas 6.1–6.9, 9.1–9.9, and 12.1–12.9).
- **Formalization notes**: Four minor, repairable discrepancies in the compiled preprint (`main.tex`)
  — the buoyancy sign in the weak momentum identity, missing zero-mean restrictions on `Θ` and `Ξ`
  in Theorems 1.1 and 1.2, and a missing torus volume factor `(2π)³` in Proposition A.1(i) — are
  recorded in [Formalization Notes](#formalization-notes), backed by explicit counterexamples on `T³ × [0, 1]` in
  `ErrataCounterexamples.lean` and sharp amended statements proved throughout.

## Module Structure

### Reusable Periodic PDE Library (`PaperLib/Analysis/PDE/`, `namespace PeriodicPDE`)
- `PaperLib/Analysis/PDE/PeriodicHolder.lean` — `Torus d = (ℝ/2πℤ)^d`, periodic smoothness,
  `pDeriv`/`pGrad`/`pDiv`/`pMatDiv`/`pCurl`/`pLaplacian`, Hölder seminorms, and integration by parts.
- `PaperLib/Analysis/PDE/PeriodicPoisson.lean` — Fourier-series periodic Poisson solver `pInvLap`
  and elliptic identity `Δ (pInvLap f) = f - torusAvg f`.
- `PaperLib/Analysis/PDE/PeriodicPoissonSchauder.lean` — periodic interior Schauder estimates
  `[pInvLap f]_{2,α} ≤ C [f]_{0,α}` via singular-kernel/scaling analysis.
- `PaperLib/Analysis/PDE/PeriodicAntiDivergence.lean` — symmetric trace-free matrix
  anti-divergence `antiDivMat` (`ℛ`) and scalar gradient anti-divergence `antiDivGrad` (`𝒢`).
- `PaperLib/Analysis/PDE/PeriodicStationaryPhase.lean` — oscillatory stationary-phase estimates
  in `C^{0,α}(T³)` for `antiDivGrad` and `antiDivMat`.

### Paper Formalization (`Papers/arxiv_1511_03448/`, `namespace Papers.arxiv_1511_03448`)
- `GeometricLemma.lean` — Beltrami wave vectors, Proposition 5.1, Geometric Lemma 3.1 (explicit
  6-direction frame `geomDataOne`), and lattice partition of unity / 8-coloring.
- `Defs.lean` — `SpaceTime = T³ × [0, 1]`, space-time smoothness, Hölder norms, periodic test
  functions, `IsWeakBoussinesqSolution`, and `IsBoussinesqReynolds`.
- `WeakSolutions.lean` — consistency of smooth Boussinesq-Reynolds solutions with weak solutions,
  uniform-limit stability (`isWeakBoussinesqSolution_of_tendsto`), and initial data for
  `ThetaZeroMean` and `XiZeroMean`.
- `ErrataCounterexamples.lean` — formal counterexamples on `T³ × [0, 1]` for all four entries in
  `## Formalization Notes`.
- `SubstepPerturbations.lean` — single-direction convex integration perturbations `wMain`, `wCorr`,
  `wTotal`, `chiTotal`, quadratic stress `oscMat`, and heat flux `oscFlux`.
- `SubstepBounds.lean` — transport operator identities, divergence formulas, and 8-color group
  derivative bounds.
- `SubstepErrorBounds.lean` — `C^m` and fractional `C^{m,α}` amplitude and transport estimates
  (Lemmas 6.1, 9.1, 12.1) and `C^0`/`C^{0,α}` estimates for corrections and error terms (`wCorr`,
  `errMat`, `crossErr`, `fluxErr`).
- `SubstepConstruction.lean` — Anti-divergence Lemma 3.1 ($\mathcal{R}$, `lemma_3_2_antiDivMat`)
  and Lemma 3.3 ($\mathcal{G}$, `lemma_3_4_antiDivGrad`), Proposition A.1, generalized
  Boussinesq-Reynolds system, and construction of `(vNext, pNext, thetaNext, RNext, fNext)`.
- `SubstepOscIdentities.lean` — oscillatory representations of `div(oscMat)`, `div(oscFlux)`, and
  the vector/scalar transport remainders.
- `SubstepStressEstimates.lean` — sharp `C^{0,α}` and `C^0` stationary-phase bounds on `oscMat`,
  buoyancy, `transportVec`, `deltaStress`, `vNext - v`, and `pNext - p` (Lemmas 6.3–6.4, 9.3–9.4,
  12.3–12.4).
- `SubstepFluxEstimates.lean` — sharp `C^{0,α}` and `C^0` stationary-phase bounds on `oscFlux`,
  `⟨wTotal, ∇θ⟩`, `transportScalar`, `deltaFlux`, and `thetaNext - θ` (Lemmas 6.7–6.8, 9.7–9.8,
  12.7–12.8).
- `SubstepEnergyEstimates.lean` — single-direction kinetic energy increment estimates.
- `Iteration.lean` — `single_substep_small`, `six_step_iteration`, Lemma 10.1
  (`lemma_10_1_energy_estimate`), Proposition 2.1 (`proposition_2_1`), and Proposition 2.2
  (`proposition_2_2`).
- `MainResults.lean` — geometric-series Cauchy limit engine, `theorem_1_1`,
  `remark_1_1_nontrivial_theta`, `theorem_1_2`, `theorem_1_3`, and non-vacuity witnesses.
