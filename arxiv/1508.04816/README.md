# Reducing Multi-Qubit Interactions via the "Deduc-Reduc" Method (`arXiv:1508.04816v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Richard Tanburn, Emile Okada, and Nikesh S. Dattani,
*Reducing multi-qubit interactions in adiabatic quantum computation. Part 1: The "deduc-reduc"
method and its application to quantum factorization of numbers* (`arXiv:1508.04816v2`).

## Formalization Notes

This section records two minor mathematical discrepancies between expressions in the compiled
source (`main.tex`, `arXiv:1508.04816v2`) and the exact mathematical identities verified in Lean 4.

### 1. Single-Qubit Pauli Projector Formula in Section II, Eq. (8) (`main.tex`, lines 226–230)

- **Compiled statement**: In Section II, Eq. (8) (`main.tex`, lines 226–230), each binary variable
  $x_i$ is represented as a single-qubit matrix via
  \[
    x_i = \frac{1}{2}\left(1 - \sigma_z^{(i)}\right)^2 = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix},
  \]
  where $\sigma_z = \mathrm{diag}(1, -1)$ is the Pauli-$Z$ matrix.
- **Disproof / counterexample**: Since $I - \sigma_z = \mathrm{diag}(0, 2)$, squaring gives
  $(I - \sigma_z)^2 = \mathrm{diag}(0, 4)$, so $\frac{1}{2}(I - \sigma_z)^2 = \mathrm{diag}(0, 2) = 2\,\Pi_1$,
  whose $(1, 1)$ entry is $2 \neq 1$. This is verified in Lean 4 by
  `Papers.arxiv_1508_04816.eq227_sq_eval` and refuted literally by
  `Papers.arxiv_1508_04816.eq227_literal_ne_pauliZProjector`
  (`Papers/arxiv_1508_04816/PauliHamiltonian.lean`).
- **Resolution**: The intended single-qubit projector $\Pi_1 = \mathrm{diag}(0, 1)$
  (`QuantumInformation.pauliZProjector`) equals either $\frac{1}{2}(I - \sigma_z)$
  (`Papers.arxiv_1508_04816.eq227_repair_linear`) or
  $\left(\frac{1}{2}(I - \sigma_z)\right)^2 = \frac{1}{4}(I - \sigma_z)^2$
  (`Papers.arxiv_1508_04816.pauliZProjector_sq_eq`,
  `Papers.arxiv_1508_04816.eq227_repair_quarter`). All subsequent Kronecker-product matrices in
  Section II (Eqs. (9)–(10), the unnumbered $32 \times 32$ display at `main.tex`, lines 254–256,
  and Eq. (11)) use $\mathrm{diag}(0, 1)$ and agree with the algebraic Hamiltonian.

### 2. Product Binary Lengths in Section II.B, Table I (`main.tex`, lines 434–435)

- **Compiled statement**: Section II.B, Table I (`main.tex`, lines 434–435) lists the "Length of
  product in binary" as `40` for Example 1 ($455937533473 = 524309 \times 869597$) and `60` for
  Example 2 ($292951160076082381 = 539152967 \times 543354443$).
- **Disproof / counterexample**: Because $2^{38} \le 455937533473 < 2^{39}$ and
  $2^{58} \le 292951160076082381 < 2^{59}$, the exact base-2 binary digit length is `39` for
  Example 1 and `59` for Example 2 (whereas `40 = 20 + 20` and `60 = 30 + 30` equal the sum of the
  20-bit and 30-bit lengths of the two factors in each example). Verified in Lean 4 by
  `Papers.arxiv_1508_04816.example1Product_digits_length`,
  `Papers.arxiv_1508_04816.example1Product_digits_length_ne_40`,
  `Papers.arxiv_1508_04816.example2Product_digits_length`, and
  `Papers.arxiv_1508_04816.example2Product_digits_length_ne_60`
  (`Papers/arxiv_1508_04816/FactoringExamples.lean`).
- **Resolution**: General product bit-length bounds `mul_bitLength_bounds` and
  `mul_same_bitLength_bounds` show that the product of two $k$-bit positive integers has binary
  length either $2k - 1$ or $2k$, giving `39` bits for Example 1, `59` bits for Example 2, and
  `80` bits for Example 3 (`example3Product_digits_length`, matching Table I).

## Source & Attribution

- **Title**: *Reducing multi-qubit interactions in adiabatic quantum computation. Part 1: The "deduc-reduc" method and its application to quantum factorization of numbers*
- **Author(s)**: Richard Tanburn, Emile Okada, Nikesh S. Dattani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1508.04816 (`arXiv:1508.04816v2`); arXiv quant-ph (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (including its [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, general deduc-reduc theorems, worked Section II examples, Pauli
Kronecker-product Hamiltonian realizations, and Section II.B benchmark factorizations and binary
encodings from the compiled source (`main.tex`, Sections II–III) are formalized in
`namespace Papers.arxiv_1508_04816` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms. Empirical runtime term counts reported in
Table II from the authors' Python breadth-first search script and the prose outlook in Section IV
are non-theorem experimental statistics/commentary outside the mathematical theorem scope. Two
minor statement discrepancies in the preprint (the factor-of-2 typo in the single-qubit projector
formula in Section II, Eq. (8), `main.tex:226-230`, and the product binary lengths `40` and `60`
in Section II.B, Table I, `main.tex:434-435`) are verified and repaired as documented in
[Formalization Notes](#formalization-notes).

## Module Map & Paper Correspondence

All modules build on canonical `Mathlib` and `PaperLib` carriers (`UnitCommitment.IsBinaryVec`,
`MvPolynomial`, `Optimization.Hobo`, `Optimization.Qubo`, `QuantumInformation`, and
`Matrix.kronecker`).

| Module | Paper Section / Items | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_1508_04816/GeneralTheory.lean` | Sec. III (Sec. III.A–C, Eqs. (17)–(27)) | Binary ground states (`IsGroundState`, `IsZeroGroundState`) and valid deductions (`IsValidDeduction`); `deducReducObj`, `deducReducPoly`, `sqErrorPoly`, and `IsAdmissiblePenalty`; ground-state and zero-ground-state preservation (`deducReducObj_isGroundState_iff_general`, `deducReducPoly_isGroundState_iff`, `deducReducPoly_isZeroGroundState_iff`, `deducReducPoly_formulation`, `deducReducPoly_isHOBOMinSol_iff`); `ℓ₁` upper bounds (`polyL1Norm`, `pseudoBooleanL1Norm`), nonpositive and binary-penalty reductions, splitting/iteration, multilinear degree bounds, and the nontrivial `Fin 3` witness `deducReducPoly_fin3_witness`. |
| `Papers/arxiv_1508_04816/QuickExample.lean` | Sec. II (Eqs. (1)–(7)), Sec. II.A (Eqs. (12)–(16)) | Five-variable binary system `quickSystemHolds` and unique solution `quickSolution` (`![0, 1, 0, 1, 0]`); sum-of-squares (Eqs. (4)–(5)) vs. expanded quartic polynomial `quickExpandedPoly` (Eqs. (6)–(7)), degree-4 QUBO obstruction `not_exists_quboObj_eq_quickExpandedPoly`; deductions `quickDeduction_x1x2`, `quickDeduction_x2x3`, `quickDeduction_x3x1` (Eq. (12)); naive substitution `quickNaivePoly` counterexample (Eq. (13), `-3` and `-2` spurious states); three-step deduc-reduc reduction to `quickReducedPoly` (Eqs. (14)–(15)), quadratic removal to `quickFinalPoly` (Eq. (16)), and canonical `Optimization.Qubo.IsQUBOMinSol` equivalence (`isQUBOMinSol_quickFinal_iff`). |
| `Papers/arxiv_1508_04816/PauliHamiltonian.lean` | Sec. II (Eqs. (8)–(11) & unnumbered `32 × 32` display at `main.tex:254-256`) | Literal disproof `eq227_literal_ne_pauliZProjector` and repairs `eq227_repair_linear`, `eq227_repair_quarter` for Eq. (8); `QuantumInformation.binaryProjectorOp` bridge `singleQubitSpaceEquiv_binaryProjectorOp`; 5-qubit MSB-first index equivalence `fiveQubitIndexEquiv` and `kron5`; leading Kronecker term `two_smul_kron5_term1_eq_diagonal` (`term1Diag`, Eqs. (9)–(10)); full `32 × 32` diagonal Hamiltonian `quickHamiltonianMat_eq_diagonal` matching `quickExpandedPoly` (`main.tex:254-256`); ground-state projector `groundStateProjectorMat` (Eq. (11)) and `QubitSpace 5` eigenspace uniqueness `groundState_unique_of_isNormalizedState`. |
| `Papers/arxiv_1508_04816/FactoringExamples.lean` | Sec. II.B (Tables I–II) | Big-endian `fromMSB` and general bit-length bounds (`digits_two_length_eq_iff`, `mul_bitLength_bounds`, `mul_same_bitLength_bounds`); exact decimal factorizations (`example1Product_eq`, `example2Product_eq`, `example3Product_eq`) and 20-, 30-, and 40-bit binary factor lists; exact product lengths `39`, `59`, and `80` bits with refutations `example1Product_digits_length_ne_40` and `example2Product_digits_length_ne_60`. |
| `## Formalization Notes` | Sec. II (Eq. (8), `main.tex:226-230`), Sec. II.B (Table I, `main.tex:434-435`) | Formal notes on the Eq. (8) Pauli projector factor-of-2 discrepancy and the Table I product bit-length discrepancies. |
