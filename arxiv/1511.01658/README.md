# A Simulation-Based Approach for Solving Optimisation Problems with ODE-Type Steady State Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anna Fiedler, Fabian J. Theis, and Jan Hasenauer, *"A simulation-based approach for solving optimisation problems with ODE-type steady state constraints"*, `arXiv:1511.01658v1` (`SimualtionbasedOptiODE.tex`).

All theorems, definitions, and counterexamples are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record three mathematical and typographical discrepancies identified during the Lean 4 formalization of Anna Fiedler, Fabian J. Theis, and Jan Hasenauer, *"A simulation-based approach for solving optimisation problems with ODE-type steady state constraints"*, `arXiv:1511.01658v1` (`SimualtionbasedOptiODE.tex`), together with the corresponding formal repairs and compiling counterexamples.

---

### 1. Section 2 (line 118): Negative Definiteness vs. Hurwitz Stability of $\nabla_x f|_{(\theta, x_s)}$

- **Source statement**: In Section 2 (line 118), the text writes that local exponential stability of the steady state $x_s(\theta)$ implies that the state Jacobian $\nabla_x f|_{(\theta, x_s)}$ is *negative definite* (and hence invertible).
- **Note**: Local exponential stability of a hyperbolic equilibrium requires all eigenvalues of $M = \nabla_x f|_{(\theta, x_s)}$ to have strictly negative real part (*Hurwitz stability*), which implies invertibility ($\det M \ne 0$), but does not require the symmetric part $\frac{1}{2}(M + M^\top)$ to be negative definite.
- **Formal repair & counterexample**:
  - `isUnit_of_isHurwitzStable` ([`Papers/arxiv_1511_01658/ManifoldGeometry.lean`](Papers/arxiv_1511_01658/ManifoldGeometry.lean)) establishes invertibility directly from `Matrix.IsHurwitzStable`.
  - `neg_nonPosDef_hurwitzStable_twoByTwo_witness` ([`Papers/arxiv_1511_01658/ManifoldGeometry.lean`](Papers/arxiv_1511_01658/ManifoldGeometry.lean)) constructs the upper-triangular matrix
    $$M = \begin{pmatrix} -1 & 4 \\ 0 & -1 \end{pmatrix},$$
    proving that $M$ is Hurwitz stable (both eigenvalues equal $-1 < 0$) and invertible, yet $v^\top (-M) v = -2 < 0$ for $v = (1, 1)^\top$, so $-M$ is not positive definite.

---

### 2. Section 3.2 (Assumption 3.3, Theorem 3.1, lines 183 and 217): Local Strict Convexity vs. Exponential Stability and Positive-Definite Reduced Hessian

- **Source statement**: Assumption 3.3 (Section 3.2, line 183) requires only that the reduced objective $J_{\mathrm{red}}(\theta) = J(\theta, x_s(\theta))$ is *locally strictly convex* in $\theta$, and item (iv) of the proof of Theorem 3.1 (line 217) deduces local exponential stability of the reduced gradient system $d\tilde{\theta}/dr = -\nabla_\theta J_{\mathrm{red}}(\tilde{\theta} + \theta^*)^\top$ at the origin directly from strict local convexity of the reduced objective at $\theta^*$.
- **Note**: Strict convexity of a $C^2$ function on a neighborhood of $\theta^*$ implies positive semidefiniteness of $\nabla^2_\theta J_{\mathrm{red}}(\theta^*)$, not positive definiteness; a degenerate strict minimizer with vanishing Hessian yields algebraic rather than exponential convergence.
- **Formal repair & counterexample**:
  - Theorem 3.1 (`local_exponential_convergence` in [`Papers/arxiv_1511_01658/LocalConvergence.lean`](Papers/arxiv_1511_01658/LocalConvergence.lean)) explicitly assumes `HasPosDefReducedHessian J xMap θStar`, i.e., positive definiteness of $\nabla^2_\theta J_{\mathrm{red}}(\theta^*)$.
  - `quartic_strictlyConvex_not_expStable_witness` ([`Papers/arxiv_1511_01658/LocalConvergence.lean`](Papers/arxiv_1511_01658/LocalConvergence.lean)) constructs the one-dimensional system $J(\theta, x) = \theta^4 + x^2$ and $f(\theta, x) = -x$, proving that $J_{\mathrm{red}}(\theta) = \theta^4$ is strictly convex on all of $\mathbb{R}$ (`StrictConvexOn ℝ Set.univ`) and $(0, 0)$ is the unique constrained global minimum, yet $\nabla^2_\theta J_{\mathrm{red}}(0) = 0$ and trajectories $\theta(t) = c / \sqrt{1 + 8 c^2 t}$ starting arbitrarily close to $(0, 0)$ decay only as $O(t^{-1/2})$ rather than exponentially.

---

### 3. Section 4 (Equation 17, line 343): Typographical $\theta_1^2 + \theta_2$ in the Conversion Reaction Retraction Term

- **Source statement**: In Section 4, Equation 17 (line 343) writes the state update equation as
  $$\frac{dx_s}{dr} = \sum_{i=1}^2 10(\bar{x}_s - x_s) s_i^2 + \sum_{i=1}^2 (\bar{\theta}_i - \theta_i) s_i + \lambda\bigl(\theta_2 \xi - (\theta_1^2 + \theta_2) x_s\bigr).$$
- **Note**: Comparing with the pathway ODE in Equation 14 (line 299), $f(\theta, x) = \theta_2 \xi - (\theta_1 + \theta_2) x$, the retraction term $\lambda f(\theta, x_s)$ has $\theta_1 + \theta_2$ rather than $\theta_1^2 + \theta_2$. With $\theta_1^2 + \theta_2$, the retraction term does not vanish on the true steady-state manifold $x_s = \theta_2 \xi / (\theta_1 + \theta_2)$ whenever $\theta_1 \notin \{0, 1\}$ and $x_s \ne 0$.
- **Formal repair & counterexample**:
  - `optimizerField (crObjective xBar θBar) (crField ξ) lam` ([`Papers/arxiv_1511_01658/ConversionExample.lean`](Papers/arxiv_1511_01658/ConversionExample.lean)) uses the exact pathway vector field `crField ξ` from Equation 14.
  - `crPaperTypoField_snd_sub_optimizerField_snd` and `crPaperTypoField_erratum_witness` ([`Papers/arxiv_1511_01658/ConversionExample.lean`](Papers/arxiv_1511_01658/ConversionExample.lean)) formalize the printed Equation 17 (`crPaperTypoField`), prove that its state-component difference from Equation 11 equals $-\lambda \theta_1 (\theta_1 - 1) x_s$, and verify at the paper's benchmark parameters $\xi = 1$, $\bar{x}_s = 0.2$, $(\bar{\theta}_1, \bar{\theta}_2) = (3.9, 1.5)$, $\lambda = 1$ that at $(\theta_1, \theta_2, x_s) = (4, 1, 0.2)$ on the true steady-state manifold, the printed retraction term evaluates to $-2.4 \ne 0$.

## Source & Attribution

- **Title**: *A simulation-based approach for solving optimisation problems with ODE-type steady state constraints*
- **Author(s)**: Anna Fiedler, Fabian J. Theis, Jan Hasenauer
- **Copyright**: Copyright © 2015 Anna Fiedler, Fabian J. Theis, Jan Hasenauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1511.01658 (`arXiv:1511.01658v1`, 2015-11-05); arXiv math.OC (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All seven modules live under `namespace Papers.arxiv_1511_01658`:

- [`Papers/arxiv_1511_01658/Formulation.lean`](Papers/arxiv_1511_01658/Formulation.lean): ODE trajectories, global Picard–Lindelöf well-posedness, steady-state constraints, constrained optimization problem, partial Jacobians and gradients, exact and Moore–Penrose pseudoinverse steady-state sensitivities, and unretracted/retracted simulation-based optimizer vector fields (Sections 1, 2, and 3.1).
- [`Papers/arxiv_1511_01658/ManifoldGeometry.lean`](Papers/arxiv_1511_01658/ManifoldGeometry.lean): Forward sensitivity ODE, steady-state manifold parametrization via the implicit function theorem, first- and second-order-remainder Taylor expansions along the steady-state manifold, ODE evolution on the steady-state manifold, reduced gradient identity, steady-state manifold invariance and monotone objective descent of the unretracted optimizer field, and the Note 1 counterexample (Sections 2 and 3.1).
- [`Papers/arxiv_1511_01658/SpectralStability.lean`](Papers/arxiv_1511_01658/SpectralStability.lean): Assumptions 3.1–3.4, shifted singular-perturbation system in deviance coordinates, spectral Hurwitz stability lemmas, and block-triangular similarity of the linearized optimizer field via the boundary-layer shear transformation (Section 3.2).
- [`Papers/arxiv_1511_01658/LocalConvergence.lean`](Papers/arxiv_1511_01658/LocalConvergence.lean): Local exponential convergence theorem (Theorem 3.1) and the Note 2 quartic counterexample (Section 3.2).
- [`Papers/arxiv_1511_01658/MultiExperiment.lean`](Papers/arxiv_1511_01658/MultiExperiment.lean): Multi-experiment concatenation of vector fields and additive objectives, block-diagonal Jacobian and Moore–Penrose pseudoinverse decomposition, additive total-gradient decomposition, and block-diagonal characteristic polynomial and Hurwitz stability equivalence (Section 3.3).
- [`Papers/arxiv_1511_01658/ConversionExample.lean`](Papers/arxiv_1511_01658/ConversionExample.lean): Reversible biochemical conversion reaction benchmark, global exponential convergence to the analytical steady state, exact analytical Jacobians, sensitivities, and gradients, joint non-vacuity witness, and the Note 3 retraction discrepancy analysis (Section 4).
- [`Papers/arxiv_1511_01658/NgfErkExample.lean`](Papers/arxiv_1511_01658/NgfErkExample.lean): NGF-induced Erk activation pathway model, unique analytical steady state, single-dose and multi-dose Hurwitz stability of the state Jacobian, 26-to-6 variable reduction equivalence, and translational parameter non-identifiability refuting local strict convexity (Section 5).

## Source-to-Lean Correspondence

| Source Reference (`SimualtionbasedOptiODE.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, Equation 1 | `IsOdeTrajectory`, `existsUnique_isOdeTrajectory_of_lipschitzWith` |
| Section 1, Equation 2 | `IsSteadyState` |
| Section 1, Equation 3 | `IsConstrainedGlobalMin`, `IsConstrainedLocalMin`, `reducedObjective` |
| Section 2, Equations 4–6 | `jacX`, `jacTheta`, `sensitivity`, `hasDerivAt_forwardSensitivity_of_isOdeTrajectory`, `jacX_mul_sensitivity_add_jacTheta`, `isUnit_of_isHurwitzStable`, `neg_nonPosDef_hurwitzStable_twoByTwo_witness` |
| Section 2, Equation 7 | `exists_steadyState_manifold`, `steadyState_taylor_isLittleO`, `steadyState_taylor_isBigO_sq` |
| Section 2, Equation 8 | `hasDerivAt_comp_steadyState_manifold` |
| Section 3.1, Equation 9 | `gradX`, `gradTheta`, `totalGrad`, `coordGrad_reducedObjective_eq_totalGrad` |
| Section 3.1, Equation 10 | `unretractedOptimizerField`, `unretractedOptimizerField_isSteadyState_invariant`, `hasDerivAt_objective_unretractedOptimizerField`, `antitoneOn_objective_unretractedOptimizerField`, `hasDerivAt_lifted_unretractedOptimizerField` |
| Section 3.1, Equations 11–12 | `pseudoSensitivity`, `pseudoTotalGrad`, `optimizerField`, `pseudoSensitivity_eq_sensitivity_of_isUnit`, `pseudoTotalGrad_eq_totalGrad_of_isUnit`, `optimizerField_eq_unretracted_add_of_isUnit`, `optimizerField_eq_zero_of_isSteadyState` |
| Section 3.2, Assumptions 3.1–3.4 | `HasLocalSteadyStateManifold`, `IsUniformlyLocallyExpStable`, `IsLocallyStrictlyConvexOn`, `reducedHessian`, `HasPosDefReducedHessian`, `HasBoundedSecondDerivatives` |
| Section 3.2, Equation 13 | `shiftedSlowField`, `shiftedFastField`, `shiftedOptimizerField`, `shiftedOptimizerField_eq_optimizerField`, `shiftedSlowField_and_shiftedFastField_zero`, `shiftedFastField_zero_eps_eq_zero_iff`, `reducedShiftedSlowField_eq_neg_coordGrad` |
| Section 3.2, Theorem 3.1 | `neg_posDef_isHurwitzStable`, `isHurwitzStable_jacX_of_isUniformlyLocallyExpStable`, `isHurwitzStable_linearizedOptimizerField`, `local_exponential_convergence`, `quartic_strictlyConvex_not_expStable_witness` |
| Section 3.3 (multi-experiment concatenation) | `concatField`, `isSteadyState_concatField_iff`, `concatObj`, `jacX_concatField`, `jacTheta_concatField`, `isUnit_blockDiagonal_iff`, `isMoorePenroseInverse_blockDiagonal`, `pinv_blockDiagonal`, `pseudoSensitivity_concatField`, `gradX_concatObj`, `gradTheta_concatObj`, `pseudoTotalGrad_concatObj`, `charpoly_blockDiagonal`, `isHurwitzStable_blockDiagonal_iff` |
| Section 4, Equations 14–15 | `crField`, `crSteadyState`, `lipschitzWith_crField`, `existsUnique_crTrajectory`, `isSteadyState_crSteadyState_iff`, `crTrajectory_exp_decay` |
| Section 4, Equations 16–17 | `crObjective`, `jacX_crField`, `isUnit_jacX_crField`, `isHurwitzStable_jacX_crField`, `jacTheta_crField`, `sensitivity_crField`, `gradX_crObjective`, `gradTheta_crObjective`, `totalGrad_crObjective`, `cr_rational_globalMin_witness`, `crPaperTypoField`, `crPaperTypoField_snd_sub_optimizerField_snd`, `crPaperTypoField_erratum_witness` |
| Section 5, Equations 18–19 | `ngfErkField`, `ngfErkSteadyState1`, `ngfErkSteadyState`, `isSteadyState_ngfErkSteadyState_iff`, `jacX_ngfErkField`, `isHurwitzStable_jacX_ngfErkField`, `isUnit_jacX_ngfErkField`, `isHurwitzStable_jacX_concat_ngfErkField` |
| Section 5, Equations 20–21 & Section 5.4 | `ngfErkConstrainedObj`, `ngfErkReducedObj`, `ngfErkReducedObj_eq_reducedObjective`, `isConstrainedGlobalMin_ngfErkConstrainedObj_iff`, `ngfErkShift`, `ngfErkSteadyState1_ngfErkShift`, `ngfErkSteadyState_ngfErkShift`, `ngfErkReducedObj_ngfErkShift`, `not_strictConvexOn_ngfErkReducedObj` |
