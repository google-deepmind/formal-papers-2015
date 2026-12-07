# Formalization of `arXiv:1505.07102v1` (*A New Lanczos-type Algorithm for Systems of Linear Equations*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three typographical or pseudocode-transcription discrepancies encountered in the compiled LaTeX source `08-Farooq.tex` (`arXiv:1505.07102v1`), along with machine-checked counterexamples satisfying all standing assumptions and the corresponding amended statements.

---

### 1. Auxiliary Matrix-Vector Product Indices in `Algorithm 2` (`Algorithm A_{12}`)

- **Source location (`arXiv:1505.07102v1`)**: `08-Farooq.tex`, Section 3.2 (`Algorithm 2`, lines 473–475, 490, and 492), compared against Section 3.1, Eqs. (37)–(38) (lines 401 and 405).
- **Note**: In Section 3.1, Eqs. (37)–(38) derive the Krylov updates for $k \ge 3$:
  $$\mathbf{r}_k = A_k \left\{ (A^2 + B_k A + C_k I)\mathbf{r}_{k-2} + (F_k A + G_k I)\mathbf{r}_{k-3} \right\},$$
  $$\mathbf{x}_k = A_k \left\{ C_k \mathbf{x}_{k-2} + G_k \mathbf{x}_{k-3} - (A\mathbf{r}_{k-2} + B_k \mathbf{r}_{k-2} + F_k \mathbf{r}_{k-3}) \right\},$$
  which require $\mathbf{q}_1 = A\mathbf{r}_{k-2}$, $\mathbf{q}_2 = A\mathbf{q}_1 = A^2\mathbf{r}_{k-2}$, and $\mathbf{q}_3 = A\mathbf{r}_{k-3}$. When transcribing these updates into `Algorithm 2`, line 475 shifts the indices of $\mathbf{q}_1$ and $\mathbf{q}_3$ upward by one ($\mathbf{q}_1 = A\mathbf{r}_{k-1}$, $\mathbf{q}_2 = A\mathbf{q}_1$, $\mathbf{q}_3 = A\mathbf{r}_{k-2}$), and line 473 writes the loop guard $\|\mathbf{r}_k\| \ge \epsilon$ at $k = 3$ before $\mathbf{r}_3$ has been initialized. Substituting $\mathbf{q}_1 = A\mathbf{r}_{k-1}$ and $\mathbf{q}_3 = A\mathbf{r}_{k-2}$ into lines 490 and 492 breaks both the residual identity $\mathbf{r}_k = \mathbf{b} - A\mathbf{x}_k$ and exact $n$-step termination.
- **Compiled Lean counterexample** (`AlgorithmA12.lean`): `Papers.arxiv_1505_07102.paperAlg2ShiftedStep3` and `Papers.arxiv_1505_07102.erratum_alg2_line475_hilbert_counterexample` evaluate step $k = 3$ on the $3 \times 3$ Hilbert benchmark system from Section 4.2 (`Matrix.hilbertMatrix ℝ 3`, $\mathbf{x}^* = (1, 1, 1)^T$, $\mathbf{b} = A\mathbf{x}^*$, $\mathbf{x}_0 = 0$, $\mathbf{y} = (1, 1, 1)^T$), verifying that $\mathbf{y} \ne 0$, $H_1^{(1)}, H_2^{(1)}, H_3^{(1)} \ne 0$, and all step-3 non-breakdown conditions (`A12NonBreakdown`) hold simultaneously while `paperAlg2ShiftedStep3` yields $\mathbf{r}_3 \ne \mathbf{b} - A\mathbf{x}_3$ and $\mathbf{x}_3 \ne (1, 1, 1)^T$.
- **Repaired Lean formalization** (`AlgorithmA12.lean`): `Papers.arxiv_1505_07102.a12Seq` and `Papers.arxiv_1505_07102.a12Run` use $\mathbf{q}_1 = A\mathbf{r}_{k-2}$, $\mathbf{q}_2 = A\mathbf{q}_1$, and $\mathbf{q}_3 = A\mathbf{r}_{k-3}$ matching Eqs. (37)–(38), establishing `a12Seq_linearResidual`, `a12Seq_isLanczosIterate`, `a12Seq_exact_at_dim`, and `a12Seq_hilbertMatrix_three_exact` ($\mathbf{x}_3 = (1, 1, 1)^T$, $\mathbf{r}_3 = 0$).

---

### 2. Omitted Matrix Factor in Residual Expansion Equation (5)

- **Source location (`arXiv:1505.07102v1`)**: `08-Farooq.tex`, Section 1.1, Eq. (5) (line 133) and polynomial display (line 136).
- **Note**: Starting from Eq. (4), $\mathbf{x}_k - \mathbf{x}_0 = -\alpha_1 \mathbf{r}_0 - \alpha_2 A\mathbf{r}_0 - \dots - \alpha_k A^{k-1}\mathbf{r}_0$, multiplying by $-A$ and adding $\mathbf{r}_0 = \mathbf{b} - A\mathbf{x}_0$ yields $\mathbf{r}_k = \mathbf{r}_0 + \alpha_1 A\mathbf{r}_0 + \alpha_2 A^2\mathbf{r}_0 + \dots + \alpha_k A^k\mathbf{r}_0 = P_k(A)\mathbf{r}_0$ with $P_k(x) = 1 + \alpha_1 x + \dots + \alpha_k x^k$ (as used immediately in Eqs. (6) and (7)). Equation (5) on line 133 omits one factor of $A$ in each $\alpha_j$ term ($\mathbf{r}_0 + \alpha_1 \mathbf{r}_0 + \alpha_2 A\mathbf{r}_0 + \dots + \alpha_k A^{k-1}\mathbf{r}_0$), and line 136 prints $\alpha_k x$ in place of $\alpha_k x^k$.
- **Compiled Lean counterexample** (`FormalOrthogonal.lean`): `Papers.arxiv_1505_07102.erratum_eq5_residual_counterexample` verifies on the $2 \times 2$ invertible diagonal system $A = \mathrm{diag}(2, 3)$, $\mathbf{b} = (2, 3)^T$, $\mathbf{x}_0 = 0$, $\mathbf{y} = (1, 1)^T$ ($\mathbf{y} \ne 0$, $H_1^{(1)} \ne 0$, $H_2^{(1)} \ne 0$) at $k = 1$ that $\mathbf{r}_0 + \alpha_1 \mathbf{r}_0 \ne \mathbf{b} - A\mathbf{x}_1$.
- **Repaired Lean formalization** (`FormalOrthogonal.lean`): `Papers.arxiv_1505_07102.lanczosCandidatePoly`, `Papers.arxiv_1505_07102.linearResidual_sub_krylov_sum`, and `Papers.arxiv_1505_07102.linearResidual_lanczosIterateOfPoly`.

---

### 3. Residual Subscript in Moment Sequence Display

- **Source location (`arXiv:1505.07102v1`)**: `08-Farooq.tex`, Section 1.2 (line 158).
- **Note**: Line 158 defines the moment sequence as $c_i = ((A^T)^i \mathbf{y}, \mathbf{r}_k) = (\mathbf{y}, A^i \mathbf{r}_k)$ instead of $c_i = ((A^T)^i \mathbf{y}, \mathbf{r}_0) = (\mathbf{y}, A^i \mathbf{r}_0)$ (which is written with $\mathbf{r}_0$ on line 440 and required for $c$ to be independent of $k$ in Eqs. (7)–(9) and (15)). For any Petrov–Galerkin iterate at $k \ge 1$, $(\mathbf{y}, A^i \mathbf{r}_k) = 0$ for all $0 \le i < k$.
- **Compiled Lean counterexample** (`FormalOrthogonal.lean`): `Papers.arxiv_1505_07102.erratum_moment_rk_counterexample` shows on the non-degenerate $2 \times 2$ system above that $(\mathbf{y}, \mathbf{r}_1) = 0 \ne c_0 = (\mathbf{y}, \mathbf{r}_0)$.
- **Repaired Lean formalization** (`FormalOrthogonal.lean`): `Papers.arxiv_1505_07102.lanczosMoment` and `Papers.arxiv_1505_07102.lanczosFunctional` define $c_i = \langle (A^T)^i \mathbf{y}, \mathbf{r}_0 \rangle = \langle \mathbf{y}, A^i \mathbf{r}_0 \rangle$.

---

### Notation Note

- **Inner-product notation in Eq. (20)** (`08-Farooq.tex`, Section 2.2, line 253): Eq. (20) prints $B_k^1 = -\frac{C_k^1 c(\mathbf{y}_k, \mathbf{r}_k)}{c(\mathbf{y}_k, \mathbf{z}_{k-1})}$ with a stray $c(\cdot)$ prefix around the Euclidean inner products, whereas `Algorithm 1` (line 291) writes the inner-product ratio directly. `BaheuxAlgorithm.lean` formalizes the functional ratio as `Papers.arxiv_1505_07102.b10CoeffB` and proves its Euclidean inner-product identity in `Papers.arxiv_1505_07102.b10CoeffB_lanczosFunctional`.

## Source & Attribution

- **Title**: *A New Lanczos-type Algorithm for Systems of Linear Equations* (arXiv metadata title: *A new Lanczos type algorithm for system of linear equations*)
- **Authors**: Muhammad Farooq and Abdellah Salhi
- **Copyright**: Copyright © 2015 Muhammad Farooq and Abdellah Salhi (retained under the Creative Commons Attribution 3.0 Unported license)
- **Source**: https://arxiv.org/abs/1505.07102 (`arXiv:1505.07102v1`, submitted 26 May 2015; published in *Journal of Prime Research in Mathematics*, Vol. 10 (2015), pp. 106–121)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind and subject to the disclaimer of warranties and limitation of liability in Sections 5 and 6 of `CC BY 3.0` (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1505_07102/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:1505.07102v1`, translating the paper's mathematical definitions, recurrence derivations, iterative solvers, and benchmark linear systems into machine-checked Lean 4 statements and proofs. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, formal orthogonal polynomial (FOP) characterization, Hankel determinantal formula, recurrence coefficient derivation, Petrov–Galerkin Krylov solver invariant, exact-arithmetic finite termination theorem, and benchmark matrix property in `arXiv:1505.07102v1` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no conditional conjecture hypotheses.

- **Exact-arithmetic theory vs. empirical floating-point tables**: Sections 1–3 and the benchmark matrix definitions of Section 4 are formalized completely. Tables 1–3 in Section 4 record empirical double-precision MATLAB 7.8.0 wall-clock timings and floating-point residuals on Windows XP hardware rather than mathematical theorems; the formalization defines the exact 5-point convection-diffusion (`convDiffBlock`, `convDiffMatrix`, `paperConvDiffMatrix`) and Hilbert (`Matrix.hilbertMatrix`) benchmark families across all dimensions, proves their symmetry characterizations, quadratic coercivity, positive definiteness, and invertibility, and executes multi-step exact-arithmetic runs of both `Algorithm A_8/B_{10}` and `Algorithm A_{12}` on concrete benchmark instances.
- **Compiled-source discrepancies**: Three typographical/transcription discrepancies in `arXiv:1505.07102v1` (the shifted step-$k$ auxiliary vectors in `Algorithm 2` line 475 relative to Eqs. (37)–(38), the omitted factor of $A$ in Eq. (5) line 133, and the $\mathbf{r}_k$ subscript in the moment display on line 158) are documented with concrete counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

All paper declarations reside in `namespace Papers.arxiv_1505_07102`.

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_1505_07102/FormalOrthogonal.lean` | Sections 1.1–1.2 & Section 3.1 ($P_1, P_2$): Petrov–Galerkin Lanczos iterates, unit-normalized FOPs $P_k$, monic adjacent FOPs $P_k^{(1)}$, shifted Hankel determinants $H_k^{(1)}$, determinantal representations, matrix factorization $M_n^{(1)} = Y_n A K_n$, exact-arithmetic termination at dimension $n$ and at the Krylov grade, and Section 1 discrepancy counterexamples |
| `Papers/arxiv_1505_07102/BaheuxAlgorithm.lean` | Section 2: coupled recurrence relations $A_8$ and $B_{10}$, Euclidean inner-product parameter bridges, `Algorithm A_8/B_{10}` (`Algorithm 1`), unconditional residual preservation, stopping soundness, Petrov–Galerkin Krylov realization, exact $n$-step and Krylov-grade convergence, and exact-arithmetic runs on convection-diffusion and Hilbert systems |
| `Papers/arxiv_1505_07102/RecurrenceA12.lean` | Section 3.1: 7-parameter ansatz and coefficient elimination ($D_k = E_k = 0$, $F_k$), $3 \times 3$ Cramer system with determinant $\Delta_k$, reduced recurrence $A_{12}$ synthesis for all $k \ge 3$, exact degree $k$, and Krylov residual/iterate vector recurrences Eqs. (36)–(38) with inner-product coefficient bridges |
| `Papers/arxiv_1505_07102/AlgorithmA12.lean` | Section 3.2 & Section 4 runs: `Algorithm A_{12}` (`Algorithm 2`), residual invariants, stopping soundness, Petrov–Galerkin realization, exact $n$-step and Krylov-grade termination, line-475 transcription counterexample on $H_3$, and multi-step runs on non-symmetric `convDiffBlock 4 (1/5)` ($\delta = 0.2$) and $H_3$ |
| `Papers/arxiv_1505_07102/TestProblems.lean` | Section 4: unit solution vector $\mathbf{x} = (1, \dots, 1)^T$, 5-point convection-diffusion block-tridiagonal matrices $A(\delta)$ and $p = 10$ specialization, $\delta$-independent coercivity, positive definiteness at $\delta = 0$, unconditional nonsingularity for all $\delta \in \mathbb{R}$, and Hilbert matrix positive definiteness and determinant positivity |

## Section-to-Module Correspondence

Unless prefixed by `Matrix.` (for `Matrix.hilbertMatrix` imported from `PaperLib.LinearAlgebra.Determinant.Cauchy`), all listed declarations live in `namespace Papers.arxiv_1505_07102`.

| Source Location (`08-Farooq.tex`, `arXiv:1505.07102v1`) | Mathematical Content | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 1.1 (lines 114–151, Eqs. (1)–(7)) | Linear system $A\mathbf{x} = \mathbf{b}$, Krylov subspaces $\mathcal{K}_k(A, \mathbf{r}_0)$ and $\mathcal{K}_k(A^T, \mathbf{y})$, Petrov–Galerkin orthogonality, residual polynomial $\mathbf{r}_k = P_k(A)\mathbf{r}_0$, moment system | `FormalOrthogonal.lean`: `Papers.arxiv_1505_07102.IsLanczosIterate`, `Papers.arxiv_1505_07102.lanczosIterateOfPoly`, `Papers.arxiv_1505_07102.linearResidual_sub_krylov_sum`, `Papers.arxiv_1505_07102.linearResidual_lanczosIterateOfPoly`, `Papers.arxiv_1505_07102.isFormalOrthogPoly_lanczosCandidatePoly_iff`, `Papers.arxiv_1505_07102.existsUnique_isLanczosIterate` |
| Section 1.2 (lines 152–190, Eqs. (8)–(9)) | Moment functional $c$, shifted Hankel determinant $H_k^{(1)}$, FOP determinantal formula, breakdown criterion, exact-arithmetic termination in $\le n$ steps | `FormalOrthogonal.lean`: `Papers.arxiv_1505_07102.lanczosMoment`, `Papers.arxiv_1505_07102.lanczosFunctional`, `Papers.arxiv_1505_07102.shiftedFunctional`, `Papers.arxiv_1505_07102.hankelDet1`, `Papers.arxiv_1505_07102.IsFormalOrthogPoly`, `Papers.arxiv_1505_07102.formalOrthogPoly`, `Papers.arxiv_1505_07102.existsUnique_isFormalOrthogPoly`, `Papers.arxiv_1505_07102.hankelDet1_lanczosFunctional_eq_det_mul`, `Papers.arxiv_1505_07102.lanczosIterate_exact_at_dim`, `Papers.arxiv_1505_07102.lanczosIterate_exact_at_krylov_finrank` |
| Section 2.1 (lines 214–238, Eqs. (10)–(16)) | Recurrence relation $A_8$ between $P_k$, $P_{k-1}$, and $P_{k-1}^{(1)}$, coefficient $A_k$, inner-product formula | `BaheuxAlgorithm.lean`: `Papers.arxiv_1505_07102.a8GeneralPoly`, `Papers.arxiv_1505_07102.a8Poly`, `Papers.arxiv_1505_07102.a8Coeff`, `Papers.arxiv_1505_07102.a8GeneralPoly_coeffs_of_isFormalOrthogPoly`, `Papers.arxiv_1505_07102.isFormalOrthogPoly_a8Poly`, `Papers.arxiv_1505_07102.coeff_a8Poly_self`, `Papers.arxiv_1505_07102.a8Coeff_lanczosFunctional` |
| Section 2.2 (lines 240–260, Eqs. (17)–(21)) | Recurrence relation $B_{10}$ for $P_k^{(1)}$, coefficients $C_k^1, B_k^1$, auxiliary vector update $\mathbf{z}_k$ | `BaheuxAlgorithm.lean`: `Papers.arxiv_1505_07102.b10GeneralPoly`, `Papers.arxiv_1505_07102.b10Poly`, `Papers.arxiv_1505_07102.b10CoeffB`, `Papers.arxiv_1505_07102.b10GeneralPoly_coeffs_of_isAdjacentMonicFOP`, `Papers.arxiv_1505_07102.isAdjacentMonicFOP_b10Poly`, `Papers.arxiv_1505_07102.b10CoeffB_lanczosFunctional`, `Papers.arxiv_1505_07102.aeval_b10Poly_apply` |
| Section 2.3 (lines 262–298, Algorithm 1) | Baheux's `Algorithm A_8/B_{10}`, residual consistency, stopping test, Petrov–Galerkin realization, $n$-step exactness | `BaheuxAlgorithm.lean`: `Papers.arxiv_1505_07102.BaheuxState`, `Papers.arxiv_1505_07102.baheuxSeq`, `Papers.arxiv_1505_07102.baheuxRun`, `Papers.arxiv_1505_07102.baheuxSeq_linearResidual`, `Papers.arxiv_1505_07102.baheuxRun_norm_linearResidual_lt`, `Papers.arxiv_1505_07102.BaheuxNonBreakdown`, `Papers.arxiv_1505_07102.baheuxSeq_isLanczosIterate`, `Papers.arxiv_1505_07102.baheuxSeq_exact_at_dim`, `Papers.arxiv_1505_07102.baheuxSeq_exact_at_krylov_finrank` |
| Section 3.1 (lines 304–453, Eqs. (22)–(38)) | Recurrence $A_{12}$ ansatz, vanishing of $D_k, E_k$, formula for $F_k$, $3 \times 3$ Cramer system ($\Delta_k, B_k, G_k, C_k, A_k$), FOP synthesis for $k \ge 3$, Krylov updates for $\mathbf{r}_k$ and $\mathbf{x}_k$, degree-1 and degree-2 initializations | `FormalOrthogonal.lean`: `Papers.arxiv_1505_07102.formalOrthogPoly_one`, `Papers.arxiv_1505_07102.formalOrthogPoly_two`; `RecurrenceA12.lean`: `Papers.arxiv_1505_07102.a12GeneralPoly`, `Papers.arxiv_1505_07102.a12GeneralPoly_eq_zero_D`, `Papers.arxiv_1505_07102.a12GeneralPoly_eq_zero_E`, `Papers.arxiv_1505_07102.a12CoeffF`, `Papers.arxiv_1505_07102.a12Matrix`, `Papers.arxiv_1505_07102.a12Delta`, `Papers.arxiv_1505_07102.det_a12Matrix_eq_a12Delta`, `Papers.arxiv_1505_07102.a12Matrix_mulVec_a12Coeffs`, `Papers.arxiv_1505_07102.eq_a12Coeffs_of_mulVec`, `Papers.arxiv_1505_07102.isFormalOrthogPoly_a12NextPoly`, `Papers.arxiv_1505_07102.a12ResidualUpdate`, `Papers.arxiv_1505_07102.a12IterateUpdate`, `Papers.arxiv_1505_07102.linearResidual_a12IterateUpdate` |
| Section 3.2 (lines 454–497, Algorithm 2) | `Algorithm A_{12}` iteration, residual invariant, stopping test, Petrov–Galerkin realization, exact $n$-step termination, line-475 counterexample | `AlgorithmA12.lean`: `Papers.arxiv_1505_07102.a12Seq`, `Papers.arxiv_1505_07102.a12Run`, `Papers.arxiv_1505_07102.A12NonBreakdown`, `Papers.arxiv_1505_07102.a12Seq_linearResidual`, `Papers.arxiv_1505_07102.a12Run_linearResidual`, `Papers.arxiv_1505_07102.a12Run_norm_linearResidual_lt`, `Papers.arxiv_1505_07102.a12Seq_isLanczosIterate`, `Papers.arxiv_1505_07102.a12Seq_exact_at_dim`, `Papers.arxiv_1505_07102.a12Seq_exact_at_krylov_finrank`, `Papers.arxiv_1505_07102.paperAlg2ShiftedStep3`, `Papers.arxiv_1505_07102.erratum_alg2_line475_hilbert_counterexample` |
| Section 4.1–4.2 (lines 503–609, Tables 1–3) | 5-point convection-diffusion matrices ($\delta = 0$ and $\delta = 0.2$) and Hilbert matrices, coercivity, invertibility, and multi-step solver verification | `TestProblems.lean`: `Papers.arxiv_1505_07102.onesVec`, `Papers.arxiv_1505_07102.testProblemRhs`, `Papers.arxiv_1505_07102.convDiffBlock`, `Papers.arxiv_1505_07102.convDiffMatrix`, `Papers.arxiv_1505_07102.paperConvDiffMatrix`, `Papers.arxiv_1505_07102.isUnit_convDiffMatrix`, `Matrix.hilbertMatrix`, `Papers.arxiv_1505_07102.posDef_hilbertMatrix`; `BaheuxAlgorithm.lean`: `Papers.arxiv_1505_07102.baheuxSeq_convDiffBlock_four_exact`, `Papers.arxiv_1505_07102.baheuxSeq_hilbertMatrix_three_exact`; `AlgorithmA12.lean`: `Papers.arxiv_1505_07102.a12Seq_convDiffBlock_four_exact`, `Papers.arxiv_1505_07102.a12Seq_hilbertMatrix_three_exact` |

## Verification

```bash
lake build Papers_arxiv_1505_07102
```
