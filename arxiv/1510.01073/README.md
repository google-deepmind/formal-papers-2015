# On the Correction Equation of the Jacobi–Davidson Method (`arXiv:1510.01073v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Gang Wu and Hong-kui Pang,
*"On the correction equation of the Jacobi-Davidson method"*, `arXiv:1510.01073v2` (submitted
2015-11-03, metadata updated 2026-06-04), from `main.tex`.

## Formalization Notes

Formalization notes for Gang Wu and Hong-kui Pang, *"On the correction equation of the
Jacobi-Davidson method"* (`arXiv:1510.01073v2`, submitted 2015-11-03; compiled source
`main.tex`). All Lean declarations below live in `namespace Papers.arxiv_1510_01073`.

### 1. Two-sided Petrov–Galerkin Rayleigh quotient (`main.tex`, lines 142–145)

- **Source location**: Section 1 (`main.tex`, lines 142–145).
- **Note**: Line 142 imposes the Petrov–Galerkin conditions
  $\mathbf{r}_q = A\mathbf{q} - \theta \mathbf{q} \perp \mathcal{P}$ and
  $\mathbf{r}_p = A^{\mathrm{H}}\mathbf{p} - \bar{\theta}\mathbf{p} \perp \mathcal{Q}$ with
  $\mathbf{q} \in \mathcal{Q}$, $\mathbf{p} \in \mathcal{P}$, and
  $\mathbf{q}^{\mathrm{H}}\mathbf{p} \neq 0$, while line 145 writes
  $\theta = \frac{\mathbf{q}^{\mathrm{H}} A \mathbf{p}}{\mathbf{q}^{\mathrm{H}}\mathbf{p}}$.
  From $\mathbf{p}^{\mathrm{H}} \mathbf{r}_q = 0$, the exact quotient is
  $\theta = \frac{\mathbf{p}^{\mathrm{H}} A \mathbf{q}}{\mathbf{p}^{\mathrm{H}}\mathbf{q}}$
  (equivalently, $\bar{\theta} = \frac{\mathbf{q}^{\mathrm{H}} A^{\mathrm{H}} \mathbf{p}}{\mathbf{q}^{\mathrm{H}}\mathbf{p}}$).
  For non-Hermitian $A$, $\frac{\mathbf{q}^{\mathrm{H}} A \mathbf{p}}{\mathbf{q}^{\mathrm{H}}\mathbf{p}}$
  can differ from $\theta$.
- **Lean witness** (`Papers/arxiv_1510_01073/SchurReduction.lean`):
  - `exists_isPetrovGalerkinPair_ne_swapped_quotient_fin_two`: constructs a non-Hermitian
    $2 \times 2$ matrix $A$ with $\mathbf{q} = (1, 0)^{\mathsf{T}}$, $\mathbf{p} = (1, 1)^{\mathsf{T}}$,
    and $\theta = 0$ satisfying `IsPetrovGalerkinPair A Q P 0 q p`, where
    $\frac{\mathbf{q}^{\mathrm{H}} A \mathbf{p}}{\mathbf{q}^{\mathrm{H}}\mathbf{p}} = 1 \neq 0$.
- **Amended statements** (`Papers/arxiv_1510_01073/Defs.lean`):
  - `IsPetrovGalerkinPair.petrovGalerkin_quotient_eq`:
    $\theta = (\mathbf{p}^{\mathrm{H}} A \mathbf{q}) / (\mathbf{p}^{\mathrm{H}}\mathbf{q})$.
  - `IsPetrovGalerkinPair.star_petrovGalerkin_quotient_eq`:
    $\bar{\theta} = (\mathbf{q}^{\mathrm{H}} A^{\mathrm{H}} \mathbf{p}) / (\mathbf{q}^{\mathrm{H}}\mathbf{p})$.

### 2. Scalar multiplier $\alpha$ in the proof of Theorem 3.2 (`main.tex`, lines 612–614)

- **Source location**: Section 3, proof of Theorem 3.2 (`main.tex`, lines 612–614).
- **Note**: Line 612 writes
  $\mathbf{v} = -(A - \widetilde{\lambda}_k I)^{-1}\mathbf{r}_k + \alpha (A - \widetilde{\lambda}_k I)^{-1}\mathbf{u}_k$,
  and line 614 prints
  $\alpha = \frac{\mathbf{u}_k^{\mathrm{H}}(A - \widetilde{\lambda}_k I)^{-1}\mathbf{u}_k}
  {\mathbf{u}_k^{\mathrm{H}}(A - \widetilde{\lambda}_k I)^{-1}\mathbf{u}_k}$
  (which simplifies to $1$), rather than
  $\alpha = \frac{1}{\mathbf{u}_k^{\mathrm{H}}(A - \widetilde{\lambda}_k I)^{-1}\mathbf{u}_k}$
  (obtained from $(A - \widetilde{\lambda}_k I)^{-1}\mathbf{r}_k = \mathbf{u}_k$ and
  $\mathbf{u}_k^{\mathrm{H}}\mathbf{u}_k = 1$).
- **Lean witness** (`Papers/arxiv_1510_01073/Stagnation.lean`):
  - `example2_line614_counterexample`: on Example 2 (`example2A`, `example2V`,
    $\widetilde{\lambda}_2 = 1$, $\mathbf{u}_2 = (1, 0, 0, 0)^{\mathsf{T}}$),
    $\mathbf{u}_2^{\mathrm{H}}(A - I)^{-1}\mathbf{u}_2 = -1/3 \neq 1$, and substituting $\alpha = 1$
    yields $-\mathbf{u}_2 + (A - I)^{-1}\mathbf{u}_2 \neq \mathbf{v} = (0, -3, 0, 0)^{\mathsf{T}}$.
- **Amended statements**:
  - `jd_unique_sol_eq` (`Existence.lean`) gives the exact unique solution formula
    $\mathbf{v} = -\mathbf{u}_k + (\mathbf{u}_k^{\mathrm{H}}(A - \widetilde{\lambda}_k I)^{-1}\mathbf{u}_k)^{-1} (A - \widetilde{\lambda}_k I)^{-1}\mathbf{u}_k$.
  - `jd_notMem_range_iff_notMem_range_mul` (`Stagnation.lean`) proves Theorem 3.2 using this
    multiplier.

### 3. Prose description of defectiveness and stagnation (`main.tex`, lines 177 and 633)

- **Source location**: Section 1 (`main.tex`, line 177) and Section 3 (`main.tex`, line 633).
- **Note**: Both lines informally state that the Ritz value $\widetilde{\lambda}_k$
  being defective is a *"sufficient condition"* for stagnation of the Jacobi–Davidson method,
  immediately preceding Theorem 3.3 (which proves necessity: stagnation implies
  $\widetilde{\lambda}_k$ is defective) and Example 3 (which gives a counterexample to sufficiency).
- **Lean witness & proved direction** (`Papers/arxiv_1510_01073/Stagnation.lean`):
  - `example3_defective_not_sufficient`: verifies on Example 3 (`example3A`, `example3V`,
    $\widetilde{\lambda}_2 = 1$, $\mathbf{u}_2 = (1, 0, 0, 0)^{\mathsf{T}}$) that $1$ is a defective
    eigenvalue of $V_2^{\mathrm{H}} A V_2$ (`upperJordanBlockTwo 1`), yet the correction equation
    has a unique solution $\mathbf{v} = (0, -4/7, -3/7, 1/7)^{\mathsf{T}} \notin \mathrm{span}\{V_2\}$.
  - `isDefectiveEigenvalue_of_jd_mem_range`: proves Theorem 3.3 (stagnation implies defectiveness).

### 4. Unqualified transfer to the preconditioned equation (Section 3, Eq. (3.16), `main.tex`, lines 819–822)

- **Source location**: Section 3, Eq. (3.16) (`main.tex`, lines 819–822).
- **Note**: Line 822 states without qualification that Corollary 2.1 and Theorems 3.1–3.3 apply to
  the preconditioned equation Eq. (3.16),
  $(I - \mathbf{u}_k\mathbf{u}_k^{\mathrm{H}})K(I - \mathbf{u}_k\mathbf{u}_k^{\mathrm{H}})\mathbf{z} =
  (I - \mathbf{u}_k\mathbf{u}_k^{\mathrm{H}})\mathbf{y}$ with
  $\mathbf{y} = (A - \widetilde{\lambda}_k I)\mathbf{w}$.
  Unlike the unpreconditioned equation ($K = A - \widetilde{\lambda}_k I$, $\mathbf{y} = -\mathbf{r}_k$),
  arbitrary nonsingular preconditioners $K$ and right-hand sides $\mathbf{y}$ allow infinitely many
  solutions (when $\mathbf{u}_k^{\mathrm{H}} K^{-1} \mathbf{u}_k = 0$ and
  $\mathbf{u}_k^{\mathrm{H}} K^{-1} \mathbf{y} = 0$, violating Corollary 2.1), and allow unique
  non-zero stagnating solutions even when $V_k^{\mathrm{H}} A V_k$ has no defective eigenvalues
  (violating Theorem 3.3).
- **Lean counterexamples** (`Papers/arxiv_1510_01073/Preconditioned.lean`):
  - `precondJD_line822_infinite_sol_counterexample`: exhibits $3 \times 3$ complex matrices
    $A, K$ with `IsRitzPair A V μ u`, `IsUnit (A - μ • 1).det`, `IsUnit K.det`, and nonzero `w`
    such that Eq. (3.16) has infinitely many solutions.
  - `precondJD_line822_stagnation_without_defective_counterexample`: exhibits $3 \times 3$
    complex matrices $A, K$ with `IsRitzPair A V μ u`, `IsUnit (A - μ • 1).det`, `IsUnit K.det`,
    and $\mathbf{y} = \mathbf{r}_k$ such that Eq. (3.16) has a unique nonzero solution
    $\mathbf{z} \in \mathrm{span}\{V\}$ while $V^{\mathrm{H}} A V$ is Hermitian and has no
    defective eigenvalues.
- **Amended statements** (`Papers/arxiv_1510_01073/Preconditioned.lean`):
  - `precondJD_existsUnique_sol_iff`, `precondJD_no_sol_iff`,
    `precondJD_infinite_sol_iff`: complete solvability trichotomy for Eq. (3.16).
  - `precondJD_notMem_range_iff`, `precondJD_notMem_range_iff_block`,
    `precondJD_notMem_range_iff_block_of_orth`: exact range and block-complement stagnation
    criteria for Eq. (3.16).

### 5. Two-sided orthogonal-basis left equation (Theorem 2.3(iii), Eq. (1.9), `main.tex`, line 443)

- **Source location**: Section 2, Theorem 2.3(iii) (`main.tex`, line 443) and Section 1, Eq. (1.9)
  (`main.tex`, line 169).
- **Note**: The left orthogonal-basis correction equation Eq. (1.9) has right-hand side
  $-\mathbf{r}_p$ and shifted dual operator $A^{\mathrm{H}} - \bar{\theta} I$, so its KKT
  solvability criterion is directly
  $\mathbf{p}^{\mathrm{H}} (A^{\mathrm{H}} - \bar{\theta} I)^{-1} \mathbf{p} \neq 0$,
  which is equivalent to the printed condition
  $\mathbf{p}^{\mathrm{H}} (A - \theta I)^{-1} \mathbf{p} \neq 0$ by conjugate-transpose resolvent
  duality (`star_dotProduct_inv_conjTranspose_sub_star_smul` in `TwoSidedExistence.lean`). Over a
  general commutative star field `[Field 𝕜] [StarRing 𝕜]` allowing isotropic vectors, parts (ii)
  and (iii) also require $\mathbf{q}^{\mathrm{H}}\mathbf{q} \neq 0$ and
  $\mathbf{p}^{\mathrm{H}}\mathbf{p} \neq 0$; over `[RCLike 𝕜]` (including $\mathbb{C}$), both
  follow automatically from $\mathbf{p}^{\mathrm{H}}\mathbf{q} \neq 0$
  (`twoSidedOrthRight_existsUnique_sol_iff_rclike`,
  `twoSidedOrthLeft_existsUnique_sol_iff_rclike`).

### 6. Exact two-sided Petrov–Galerkin non-stagnation (Theorem 3.5, `main.tex`, lines 177, 793–813, 831)

- **Source location**: Section 1 (`main.tex`, line 177), Section 3 Theorem 3.5 (`main.tex`,
  lines 793–813), and Section 4 (`main.tex`, line 831).
- **Note**: Theorem 3.5's four algebraic stagnation equivalences for Eqs. (1.6)–(1.9) are proved
  directly in `VariantStagnation.lean`. In addition,
  `petrovGalerkin_inv_mulVec_notMem_range_right` and
  `petrovGalerkin_inv_mulVec_notMem_range_left` show that whenever the exact Petrov–Galerkin
  conditions of Section 1 hold and $A - \theta I$ is nonsingular,
  $(A - \theta I)^{-1}\mathbf{q} \notin \mathcal{Q}$ and
  $(A^{\mathrm{H}} - \bar{\theta} I)^{-1}\mathbf{p} \notin \mathcal{P}$, so exact two-sided
  Petrov–Galerkin Jacobi–Davidson solves cannot stagnate (while inexact solves may still stagnate
  in practice, as noted at line 831).

## Source & Attribution

- **Title**: *On the correction equation of the Jacobi-Davidson method*
- **Author(s)**: Gang Wu, Hong-kui Pang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1510.01073 (`arXiv:1510.01073v2`, submitted 2015-11-03, metadata updated 2026-06-04); arXiv math.NA (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1510_01073/*.lean`)
  and companion `README.md` are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope & Axiom Status

- **Complete compiled coverage**: Formalizes every formalizable example, theorem, corollary, and
  remark in Sections 1–3 of `main.tex` (Section 4 is an expository conclusion summarizing
  Sections 2–3).
- **Standard Lean axioms**: Every declaration in `Papers.arxiv_1510_01073` (and the companion
  defective-eigenvalue infrastructure in `PaperLib.LinearAlgebra.Eigenspace.Defective`)
  depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s, zero external megatheorems, and zero unproven hypotheses.
- **Formalization notes**: Discrepancies and clarifications in Sections 1–4 are documented with
  compiling Lean witnesses/counterexamples and sharp amended theorems in `## Formalization Notes`.

## Canonical Mathematical Carriers

All paper-specific definitions and theorems live strictly inside `namespace Papers.arxiv_1510_01073`
over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Matrices, unitary bases, and linear maps**: `Matrix`, `Matrix.IsUnitaryCols`,
  `Matrix.unitaryGroup`, `Matrix.mulVecLin`, `LinearMap.range`, `LinearMap.ker`, `Module.End`
  (`Mathlib.LinearAlgebra.Matrix.*`, `Mathlib.LinearAlgebra.Eigenspace.*`).
- **Krylov, Householder, and biorthogonal carriers**: `Matrix.householder`,
  `Matrix.IsBiorthogonalPair` (`PaperLib.NumericalAnalysis.LinearAlgebra.Householder`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos`).
- **Defective, semisimple, and simple eigenvalues**: `Module.End.IsDefectiveEigenvalue`,
  `Matrix.IsDefectiveEigenvalue`, `Matrix.HasSimpleEigenvalue`, `Matrix.upperJordanBlockTwo`,
  `Matrix.IsHermitian.not_isDefectiveEigenvalue` (`PaperLib.LinearAlgebra.Eigenspace.Defective`).

## Section-to-Module Map

| Module | Source coverage (`main.tex`) | Main declarations (`Papers.arxiv_1510_01073.*`) |
|:--- |:--- |:--- |
| [Projectors.lean](Papers/arxiv_1510_01073/Projectors.lean) | Section 1 (`lines 111–171`): shifted residuals and complementary projectors | `jdResidual`, `inv_mulVec_jdResidual`, `conjTranspose_mulVec_eq_zero_iff`, `orthComplProj`, `rankOneOrthComplProj`, `obliqueComplProj` |
| [Defs.lean](Papers/arxiv_1510_01073/Defs.lean) | Section 1 (Eqs. (1.1)–(1.9)) & Section 3 (Eq. (3.16)) | `IsRitzPair`, `IsPetrovGalerkinPair`, `IsJDCorrectionSol`, `IsAltJDCorrectionSol`, `IsTwoSidedObliqueRightSol`, `IsTwoSidedObliqueLeftSol`, `IsTwoSidedBiorthRightSol`, `IsTwoSidedBiorthLeftSol`, `IsTwoSidedOrthRightSol`, `IsTwoSidedOrthLeftSol`, `IsPrecondJDSol` |
| [SchurReduction.lean](Papers/arxiv_1510_01073/SchurReduction.lean) | Section 1 (`lines 142–145`) & Section 2 (Eq. (2.3), `lines 257–314`) | `IsUnitaryCompl`, `altJDCorrectionSolEquivSchur`, `exists_isRitzPair_isUnitaryCompl_isJDCorrectionSol_fin_two`, `exists_isPetrovGalerkinPair_ne_swapped_quotient_fin_two` |
| [FengJia.lean](Papers/arxiv_1510_01073/FengJia.lean) | Section 2: Example 1 & Theorem 2.1 (Eq. (2.1)) | `existsUnique_mulVec_eq_iff_isUnit_det`, `example1_not_exists_isJDCorrectionSol`, `fengJiaSolEquivReduced`, `fengJia_no_sol_of_not_mem_range`, `fengJia_exists_sol_of_mem_range`, `fengJia_existsUnique_sol_iff_not_hasEigenvalue` |
| [Existence.lean](Papers/arxiv_1510_01073/Existence.lean) | Section 2: Theorem 2.2, Remark 2.1, Corollary 2.1, Remark 2.2 | `altJD_existsUnique_sol_iff`, `altJD_no_sol_iff`, `altJD_infinite_sol_iff`, `exists_altJD_full_no_sol`, `exists_altJD_full_infinite_sol`, `jd_existsUnique_sol_iff`, `jd_no_sol_iff`, `jd_existsUnique_or_no_sol`, `jd_unique_sol_eq`, `jdResidual_notMem_range_of_isRitzPair` |
| [TwoSidedExistence.lean](Papers/arxiv_1510_01073/TwoSidedExistence.lean) | Section 2: Theorem 2.3 (Eqs. (1.6)–(1.9)) | `star_dotProduct_inv_conjTranspose_sub_star_smul`, `twoSidedBiorthRight_existsUnique_sol_iff`, `twoSidedBiorthLeft_existsUnique_sol_iff`, `twoSidedOrthRight_existsUnique_sol_iff_rclike`, `twoSidedOrthLeft_existsUnique_sol_iff_rclike`, `exists_twoSided_unique_sol_witness`, `exists_twoSided_no_sol_witness` |
| [BlockStagnation.lean](Papers/arxiv_1510_01073/BlockStagnation.lean) | Section 3 (`lines 503–554`): basis alignment, Eqs. (3.1)–(3.3), Theorem 3.1 (Eq. (3.4)) | `exists_unitary_conjTranspose_mulVec_single_zero`, `exists_isUnitaryCompl_of_isUnitaryCols`, `exists_unitaryBlockDecomp_of_isRitzPair`, `jd_sol_block_eq`, `jd_proj_sol_block_eq`, `jd_notMem_range_iff_notMem_ker_block` |
| [Stagnation.lean](Papers/arxiv_1510_01073/Stagnation.lean) | Section 3 (`lines 556–748`): Example 2, Theorem 3.2 (Eq. (3.5)), Theorem 3.3 (Eqs. (3.6)–(3.8)), Example 3 | `example2_unique_sol`, `example2_stagnates`, `jd_notMem_range_iff_notMem_range_mul`, `example2_line614_counterexample`, `isDefectiveEigenvalue_of_jd_mem_range`, `jd_notMem_range_of_isHermitian`, `jd_notMem_range_of_isSimpleEigenvalue`, `example3_defective_not_sufficient` |
| [VariantStagnation.lean](Papers/arxiv_1510_01073/VariantStagnation.lean) | Section 3 (`lines 750–813`): Theorem 3.4 (Eqs. (3.9)–(3.11)), Remark 3.1, Theorem 3.5 (Eqs. (3.12)–(3.15)) | `altJD_notMem_range_iff`, `altJD_notMem_range_iff_replicateCol`, `altJD_full_notMem_range`, `exists_altJD_strict_subspace_stagnates`, `twoSidedBiorthRight_notMem_range_iff`, `twoSidedOrthRight_notMem_range_iff_rclike`, `petrovGalerkin_inv_mulVec_notMem_range_right`, `exists_twoSidedBiorth_unique_nonstagnating_fin_three`, `exists_twoSidedOrth_unique_nonstagnating_fin_three` |
| [Preconditioned.lean](Papers/arxiv_1510_01073/Preconditioned.lean) | Section 3 (`lines 815–822`): preconditioned JD eq. (Eq. (3.16)) | `precondJD_existsUnique_sol_iff`, `precondJD_no_sol_iff`, `precondJD_infinite_sol_iff`, `precondJD_notMem_range_iff`, `precondJD_notMem_range_iff_block`, `precondJD_line822_infinite_sol_counterexample`, `precondJD_line822_stagnation_without_defective_counterexample` |

## Intended-Domain Non-Vacuity & Benchmark Witnesses

- **Inconsistent and infinite-solution regimes**: `example1_not_exists_isJDCorrectionSol` (`3 × 3`
  complex matrix for standard JD), `exists_altJD_full_no_sol` and `exists_altJD_full_infinite_sol`
  (full-subspace alternative JD), and `exists_twoSided_unique_sol_witness` /
  `exists_twoSided_no_sol_witness` (non-Hermitian two-sided systems with `q ≠ p`).
- **Stagnation and defectiveness benchmarks**: `example2_unique_sol` / `example2_stagnates`
  (`4 × 4` defective stagnating witness), `example3_defective_not_sufficient` (`4 × 4` defective
  non-stagnating witness), and `exists_altJD_strict_subspace_stagnates` (strict intermediate
  subspace stagnation).
- **Non-Hermitian rank-2 two-sided non-stagnation & preconditioned counterexamples**:
  `exists_twoSidedBiorth_unique_nonstagnating_fin_three`,
  `exists_twoSidedOrth_unique_nonstagnating_fin_three`,
  `precondJD_line822_infinite_sol_counterexample`, and
  `precondJD_line822_stagnation_without_defective_counterexample`.

## Verification

- `lake build`
- `lake exe module-system Papers.arxiv_1510_01073`
- `lake exe axioms --module Papers.arxiv_1510_01073.VariantStagnation --module Papers.arxiv_1510_01073.BlockStagnation --module Papers.arxiv_1510_01073.Preconditioned`
