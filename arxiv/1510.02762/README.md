# Formalization of `arXiv:1510.02762v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. Durán and D. Otero, *"The projective symplectic geometry of higher order variational problems: minimality conditions"* (`arXiv:1510.02762v1`, `math.SG`, 2015-10-09; `main.tex` lines 1–1150, up to `\end{document}`).

All formalizable compiled definitions, constructions, lemmas, propositions, and theorems in Sections 2–4 of the paper are proved inside `namespace Papers.arxiv_1510_02762` with zero `sorry`s, strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and no external axiomatized theorems.

In Section 4.3, the compiled statement of Theorem 4.11 (`main.tex:890-897`) omits the symplectic initial condition (`Φ(a) ∈ Sp(2kn, ℝ)`, or in particular `(Φ(a))ᵀ = -J`) that is introduced inside its proof (`main.tex:946-951`). Both a standard-Lean-axioms counterexample and refutation of the unamended statement (`sympFrame_counterexample_without_symplectic_ic`, `not_sympFrameFlag_without_symplectic_ic`) and the repaired theorem plus existential realization (`sympFrameFlag_of_symplectic`, `sympFrameFlag_of_transpose_at_left_eq_neg_J`, `exists_sympFrameFlag`) are proved; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The projective symplectic geometry of higher order variational problems: minimality conditions*
- **Author(s)**: C. Durán, D. Otero
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1510.02762 (`arXiv:1510.02762v1`, submitted 2015-10-09); arXiv math.SG (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Mathematical Infrastructure

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Grassmannians**: `Grassmannian ℝ k V` (`PaperLib.LinearAlgebra.Grassmannian.Basic`).
- **Symplectic bilinear forms & subspaces**: `TauCeti.SymplecticForm`, `IsIsotropic`, `IsLagrangian`, `IsCoisotropic` (`TauCeti.Geometry.Symplectic.Lagrangian.Basic`), and `TauCeti.stdSymplecticForm` (`TauCeti.Geometry.Symplectic.StandardCompatible`).
- **Symplectic group & Hamiltonian ODEs**: `Matrix.symplecticGroup`, `Matrix.J` (`Mathlib.LinearAlgebra.SymplecticGroup`), `Matrix.IsHamiltonianGenerator`, `Matrix.hamiltonianBlock`, `Matrix.linearPropagator_mem_symplecticGroup`, `Matrix.hasDerivWithinAt_inv` (`PaperLib.Analysis.ODE.HamiltonianRiccati`), and `TauCeti.linearPropagator` / `TauCeti.extendIcc` (`PaperLib.Analysis.ODE.ParametricLinear`).
- **Matrix rank & positive definiteness**: `TauCeti.LinearAlgebra.Matrix.Rank`, `Matrix.PosDef`, `Matrix.PosSemidef`.

## Module Structure & Theorem Map

Package namespace root: `Papers.arxiv_1510_02762` (9 modules below).

1. [`GrassmannianCurves.lean`](Papers/arxiv_1510_02762/GrassmannianCurves.lean) — **§2.2 (Definition 2.1, Proposition 2.2, L247–363)**:
   - `IsAdaptedProjCurve`, `IsDifferentiableGrassmannCurve`, `grassmannCurveDeriv`, `grassmannCurveRank`, `colSpanSubmodule`, `frameGrassmann`, `orthProjMatrix`, `orthProjCLM`.
   - `rank_frameGrassmann_add_eq`, `rank_frameGrassmann_eq_sub` (Proposition 2.2, L278: `rank(ℓ(t)) = rank(A(t) | A'(t)) - k`), and projection identities `projDeriv_mem_ker_of_mem_range`, `projDeriv_mem_range_of_mem_ker`.
   - `IsFanningHalf`, `fanningNilpotent` (nilpotency, kernel, range), `jetProlongMatrix`, `IsFanningDivisible`, `canonicalFlagSubmodule`, `canonicalFlagGrassmann`, right-multiplication gauge invariance (`isDifferentiableGrassmannCurve_gauge`, `grassmannCurveRank_gauge`, `canonicalFlagSubmodule_mul_eq`, `isFanningDivisible_mul_iff`), and concrete witness `exampleCurve` (`isFanningHalf_exampleCurve`, `isFanningDivisible_exampleCurve`).
2. [`QuadraticLagrangian.lean`](Papers/arxiv_1510_02762/QuadraticLagrangian.lean) — **§2.1, §3, §4.0 (L218–233, L372–387, L543–582)**:
   - `QuadraticLagrangian` (`mkOfEntries`), `IsVanishingJetOn`, `QuadraticLagrangian.integrand`, `QuadraticLagrangian.quadFunctional`, `generalQuadFunctional`, `QuadraticLagrangian.partialQ`, `QuadraticLagrangian.jacobiOp` (Eq. (4.1)), and `QuadraticLagrangian.IsJacobiSolOn`.
3. [`IntegrationByParts.lean`](Papers/arxiv_1510_02762/IntegrationByParts.lean) — **§3 & §4.0 reductions (Eq. (3.1), L372–381, L543–563)**:
   - `exists_tridiagonal_eq_generalQuadFunctional` (reducing general smooth `k`-th order `ℝⁿ` quadratic functionals to tridiagonal `QuadraticLagrangian`).
   - `IsVanishingJetOnOneDim`, `oneDimQuadraticLagrangian`, `quadFunctional_oneDimQuadraticLagrangian`, `generalQuadFunctionalOneDim`, and `exists_diagonal_eq_generalQuadFunctional_oneDim` (Eq. (3.1), diagonalizing 1D functionals).
4. [`HamiltonianSystem.lean`](Papers/arxiv_1510_02762/HamiltonianSystem.lean) — **§4.0–4.1 (Eqs. (4.2)–(4.3), L583–713)**:
   - `QuadraticLagrangian.matA`, `matB`, `matC`, `matHam`, `isHamiltonianGenerator_matHam`, and `partialQ_vec_eq_matC_mulVec`.
   - Legendre transform `legendreY`, `legendreZ`, `legendreTransform`, `IsHamiltonianSolOn` (plus `contDiffOn_infty`), and zeroing transform `zeroingY`, `zeroingZ`, `hasDerivWithinAt_zeroingY`, `zeroingTransform_quad_eq_two_mul`, and `integral_zeroingTransform_eq_two_mul_quadFunctional`.
5. [`EulerLagrangeHamiltonian.lean`](Papers/arxiv_1510_02762/EulerLagrangeHamiltonian.lean) — **§4.0–4.3 dynamics (Eqs. (4.1)–(4.2), Eq. (4.7), L570–657, L715–766, L831, L946–956)**:
   - `IsJacobiSolOn.isHamiltonianSolOn`, `IsHamiltonianSolOn.isJacobiSolOn_and_legendreTransform_eq`, and `IsJacobiSolOn.contDiffOn_infty`.
   - `hamPropagator`, `hamPropagator_mem_symplecticGroup`, `IsHamiltonianSolOn.eq_hamPropagator_mulVec`, `symplectic_pairing_const`, `exists_jacobiSolOn_of_initial`, and `exists_symplectic_fundamental_jacobi`.
6. [`LegendreJetMatrix.lean`](Papers/arxiv_1510_02762/LegendreJetMatrix.lean) — **§3.2, §4.2–4.3 jet factorization (Proposition 3.4, Theorem 4.7, Theorem 4.11, L490–499, L835–846, L901–945)**:
   - `legendreZCoeff`, `legendreB1`, `legendreB2`, `legendreMatrix`, `isUnit_legendreB2`, `isUnit_legendreMatrix`, `legendreFrameMatrix_eq_legendreMatrix_mul`, `IsJacobiSolOn.eq_zero_of_jet_at`, `linearIndependent_jetFrameMatrix_col_iff_on`, and `isUnit_jetFrameMatrix_of_linearIndependent`.
7. [`PiconeAndPositivity.lean`](Papers/arxiv_1510_02762/PiconeAndPositivity.lean) — **§4.1 (Definition 4.1, Lemma 4.2, Theorem 4.3, Lemma 4.4, Corollary 4.5, Theorem 4.6, L715–822)**:
   - `subWronskian`, `IsConjugateToLeft`, `IsConjugatePoint`, `isConjugateToLeft_iff_isConjugatePoint` (Lemma 4.2), `isConjugatePoint_iff_isVanishingJetOn`, `exists_vertical_jacobi_basis`.
   - `legendreYMatrix_transpose_mul_legendreZMatrix_sub` (Lemma 4.4) and `legendreZMatrix_mul_inv_isSymm` (Corollary 4.5).
   - `generalizedPiconeIdentity` and `generalizedPiconeIdentity_legendre_zeroing` (Theorem 4.6, Eq. (4.4)).
   - `positivity_any_dimension` (Theorem 4.3) and `positivity_generalQuadFunctional`.
8. [`OneDimensional.lean`](Papers/arxiv_1510_02762/OneDimensional.lean) — **§3.1–3.2 (Definition 3.1, Theorems 3.2–3.3, Proposition 3.4, Definition 3.5, Theorem 3.6, Proposition 3.7, L370–539)**:
   - `jacobiOpOneDim` (Eq. (3.2)), `IsJacobiSolOneDimOn`, `isJacobiSolOneDimOn_iff_isJacobiSolOn`.
   - `subWronskianOneDim`, `subWronskianDetOneDim` (Eq. (3.4)), `IsConjugateOneDim`, `IsConjugatePointOneDim` (Definition 3.1), `positivity_dim1` (Theorem 3.2).
   - `wronskianAugOneDim`, `eswaranRemainderOneDim`, `eswaranRemainderOneDim_eq_zero_of_vanish`, `eswaran_identity` (Theorem 3.3, Eq. (3.5)).
   - Projective/gauge invariance (`subWronskianOneDim_linear_comb`, `subWronskianDetOneDim_linear_comb`, `subWronskianDetOneDim_smul_fun`, `isConjugateOneDim_smul_fun`).
   - 1D Jacobi curve (Proposition 3.4, Definition 3.5, Theorem 3.6, Proposition 3.7, L480–535): `oneDimBaseFrame`, `isFanningDivisible_oneDimBaseFrame` (Proposition 3.4), `oneDimBaseCurve`, `oneDimJacobiFrame`, `oneDimJacobiCurve` (Definition 3.5), `verticalSubspaceOneDim`, `verticalSubspaceOneDim_eq_jacobiCurve_left`, `positivity_dim1_of_jacobiCurve_disjoint` (Theorem 3.6), `grassmannCurveRank_oneDimJacobiCurve_eq_one` (Proposition 3.7), and `exists_symplectic_fundamental_jacobi_oneDim`.
9. [`JacobiCurvesAndSymplecticFlag.lean`](Papers/arxiv_1510_02762/JacobiCurvesAndSymplecticFlag.lean) — **§4.2–4.3 (Theorem 4.7, Definition 4.8, Theorems 4.9–4.11, L823–978)**:
   - §4.2: `jacobiBaseFrame` (Eq. (4.5)), `isFanningDivisible_jacobiBaseFrame` (Theorem 4.7), `jacobiCurveBase`, `jacobiCurve` (Definition 4.8, Eq. (4.6)), `verticalSubspace`, `verticalSubspace_eq_jacobiCurve_left`, `positivity_of_jacobiCurve_disjoint` (Theorem 4.9), and `grassmannCurveRank_jacobiCurve_eq` (Theorem 4.10).
   - §4.3: `canonSymplecticForm`, `legendreFrameMatrix_mem_symplecticGroup_of_at_left`, `symplectic_jet_pairing_eq_zero_lower` (Eq. (4.9)), `symplectic_jet_pairing_eq_zero_upper` (Eq. (4.10)), `orthogonal_jacobiFlagSubmodule_eq`, repaired `sympFrameFlag_of_symplectic` / `sympFrameFlag_of_transpose_at_left_eq_neg_J` (Theorem 4.11), `exists_sympFrameFlag`, and counterexample `sympFrame_counterexample_without_symplectic_ic` / `not_sympFrameFlag_without_symplectic_ic`.

## Typographical Notes

- **Variational domain (§2.1, L182–243)**: The introductory motivating geometry on finite-dimensional coordinate charts and infinite-dimensional manifold Hessians (L182–218) is represented directly in local frame coordinates on `C^k([a, b], ℝⁿ)` with vanishing `(k - 1)`-jets (`QuadraticLagrangian`, `generalQuadFunctional`), matching L219–243 and all theorems in Sections 3–4.
- **Sum lower bound (L225, L374, L549)**: The compiled text writes `1 ≤ i ≤ j ≤ k` instead of `0 ≤ i ≤ j ≤ k` in the display formulas for `Q`; `generalQuadFunctional` and `generalQuadFunctionalOneDim` index over `0 ≤ i ≤ j ≤ k`, encompassing `1 ≤ i ≤ j ≤ k` as the `0`-th vanishing specialization.
- **1D Jacobi frame entry (L506)**: The last row of the first `k`-row block of `𝒜(t)` writes `\dot{\sigma}_1` in place of `\dot{\sigma}_k`; `oneDimJacobiFrame` uses `iteratedDerivWithin j.1 (σ i) (Set.Icc a b) t` uniformly.
- **Block `(k - 2, k - 1)` of `C(t)` (L596)**: The `(k - 2, k - 1)` superdiagonal block of `C(t)` prints `M_{(k-2)(k-1)}^T` instead of `M_{(k-2)(k-1)}`; `QuadraticLagrangian.matC` uses `M_{(k-2)(k-1)}`, matching `C(t)ᵀ = C(t)` and L585.
- **Ambient space of `V_{kn}^{2kn}` (L856)**: The text writes `\mathcal{V}_{kn}^{2kn} \subset \mathbb{R}^{2k}` instead of `\mathbb{R}^{2kn}`; `verticalSubspace k n` sits in the `2kn`-dimensional ambient space.
- **Cross-reference targets (L425, L482)**: Both lines cross-reference the multi-dimensional Jacobi equation Eq. (4.1) instead of the 1D Jacobi equation Eq. (3.2) (L384).
- **Post-`\end{document}` draft material (L1152–1222)**: Excluded as uncompiled text beyond `\end{document}`.

## Formalization Notes

This note documents a statement discrepancy found while formalizing C. Durán and D. Otero, *"The projective symplectic geometry of higher order variational problems: minimality conditions"* (`arXiv:1510.02762v1`, `main.tex`, compiled lines 1–1150 up to `\end{document}`), together with the mechanized counterexample and sharp repair proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`JacobiCurvesAndSymplecticFlag.lean`](Papers/arxiv_1510_02762/JacobiCurvesAndSymplecticFlag.lean).

1. **Omitted symplectic initial condition in Theorem 4.11 (`main.tex:890-897`)**

   - **Discrepancy**: Theorem 4.11 (`main.tex:890-897`) asserts that for the curve `p : [a, b] → Gr(n, 2kn)` defined in Section 4.2 (`main.tex:827-837`) from a fundamental system `{h₁, ..., h₂ₖₙ}` of Jacobi solutions whose first `kn` members vanish up to order `k - 1` at `t = a`, every prolongation `jⁱ p(t)` is isotropic (`0 ≤ i ≤ k - 2`), Lagrangian (`i = k - 1`), and coisotropic (`k ≤ i ≤ 2k - 1`) with respect to the canonical symplectic form `ω_can`. However, Section 4.2 imposes no symplectic normalization on the remaining solutions `h_{kn+1}, ..., h_{2kn}`, and the symplectic initial condition `Φ(a)ᵀ = -J` (in particular, `Φ(a) ∈ Sp(2kn, ℝ)`) is only introduced inside the proof at `main.tex:946-951`.

   - **Counterexample**: Under all standing assumptions of Sections 4.0 and 4.2, taking `k = 2`, `n = 1`, `[a, b] = [0, 1]`, the quadratic Lagrangian `L(h) = (1/2) ∫₀¹ (h''(t))² dt` (`counterexampleLagrangian`), and the fundamental system `h = (t²/2, t³/6, 1, t)` (`counterexampleBasis`), all four functions are linearly independent solutions of the Jacobi equation `h⁽⁴⁾ = 0` on `[0, 1]` with `h₁, h₂` vanishing to order `1` at `t = 0`, yet at `t = 1` the canonical symplectic pairing of the `0`-th and `1`-st jet columns is `ω_can(A(1), A'(1)) = -4 / 3 ≠ 0`. Thus the Jacobi subspace at `t = 1` is neither isotropic nor Lagrangian. This is formalized strictly under standard Lean axioms in [`JacobiCurvesAndSymplecticFlag.lean`](Papers/arxiv_1510_02762/JacobiCurvesAndSymplecticFlag.lean):
     - `Papers.arxiv_1510_02762.sympFrame_counterexample_without_symplectic_ic`
     - `Papers.arxiv_1510_02762.not_sympFrameFlag_without_symplectic_ic`

   - **Repair & non-vacuity**: Adding the hypothesis `L.legendreFrameMatrix h L.a ∈ Matrix.symplecticGroup (Fin k × Fin n) ℝ` — or, in particular, the stronger normalization `(L.legendreFrameMatrix h L.a)ᵀ = -Matrix.J (Fin k × Fin n) ℝ` from `main.tex:948` (which additionally implies the order-`(k - 1)` vanishing at `L.a`) — restores all three parts of Theorem 4.11 across `[L.a, L.b]`, and every `QuadraticLagrangian k n` admits such a symplectic fundamental system:
     - `Papers.arxiv_1510_02762.QuadraticLagrangian.sympFrameFlag_of_symplectic`
     - `Papers.arxiv_1510_02762.QuadraticLagrangian.sympFrameFlag_of_transpose_at_left_eq_neg_J`
     - `Papers.arxiv_1510_02762.QuadraticLagrangian.exists_sympFrameFlag`

For minor typographical slips in indices, matrix display entries, and equation cross-references in `main.tex` that do not affect mathematical statements, see [Typographical Notes](#typographical-notes) above.
