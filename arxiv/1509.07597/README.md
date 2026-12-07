# A Basis for Slicing Birkhoff Polytopes (`arXiv:1509.07597v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Basis for Slicing Birkhoff Polytopes*
- **Author(s)**: Trevor Glynn
- **Copyright**: Copyright © 2015 Trevor Glynn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1509.07597 (`arXiv:1509.07597v1`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Axioms

This directory formalizes the mathematical definitions, lemmas, theorems, worked examples, and
figures of Trevor Glynn, *A Basis for Slicing Birkhoff Polytopes* (`arXiv:1509.07597v1`). Every
declaration lives inside `namespace Papers.arxiv_1509_07597` and is proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
or conditional conjecture hypotheses.

Note on introductory background: Equation `(1.1)` in Section 1 summarizes the general slicing
volume formula from Fu Liu's cited preprint (`arXiv:0911.2051`) as algorithmic motivation; the
concrete instance of `(1.1)` worked out in Example 1 / Figure 1 (`0 + 1 + 4 + 3 + 0 = 8`) is
proved directly in `Slicing.lean`, and invariance of lattice-polytope $0$-integrality, affine
dimension, Ehrhart lattice-point counts, and intrinsic $h^*$-polynomials (including `(hStarPoly _).eval 1`)
under Glynn's unimodular change of basis without coordinate scaling is proved in `Basis.lean`.

## Module Map

- `Papers/arxiv_1509_07597/Slicing.lean`: Section 1 definitions (`projPrefix`, `slicingSpace`,
  `IsIntegralAffineSpace`, `IsGeneralPositionAffineSpace`, `IsAffinelyIntegral`,
  `IsAffinelyGeneralPosition`, `IsKIntegral`, `IsKGeneralPosition`), the $0$-integrality
  equivalence with lattice polytopes (`isKIntegral_zero_iff_isLatticePolytope`), Lemma 2
  (`isKGeneralPosition_one_iff_no_edge_parallel`), and Example 1 / Figure 1 (`example1Polytope`,
  `slice2D`, $1$-integrality, $1$-general position, slice volumes `0, 1, 4, 3, 0`, and total
  volume `8`).
- `Papers/arxiv_1509_07597/GlynnCycle.lean`: Section 2 definitions and proofs (`glynnMatrixInt`,
  `glynnMatrix`, `IsBirkhoffCycleMatrix`, `isBirkhoffCycleMatrix_iff_bipartiteCycle`,
  `BirkhoffCycle`, `maximalPos`, `maximalValue`, `IsPositive`, `IsNegative`, `cycleSum`), worked
  examples in Figure 2a and Figure 2b (`fig2aCycle`, `fig2bCycle` for Examples 7, 9, and 11),
  Lemma 12 (`cycleSum_pos_of_isPositive`, `cycleSum_neg_of_isNegative`), and cycle
  non-orthogonality (`matrixDot_glynnMatrix_ne_zero_of_isCycle`).
- `Papers/arxiv_1509_07597/BirkhoffEdges.lean`: Row-major flattening (`flattenMatrixCLE`), the
  Birkhoff polytope (`birkhoffPolytope`) built on `doublyStochastic ℝ (Fin n)`, $0$-integrality
  of $B_n$, the Brualdi–Gibson characterization of edges of $B_n$ via permutation cycles,
  Theorem 4 (`matrixDot_glynnMatrix_ne_zero_of_isEdge_doublyStochastic`), and the proof that $B_n$
  in standard coordinates is in $1$-general position if and only if $n \le 2$.
- `Papers/arxiv_1509_07597/Basis.lean`: Section 3 unimodular slicing basis (`glynnBasisElem`,
  `glynnBasisVec`), Example 13 / equation `(3.1)` for $B_3$, the unimodular coordinate equivalence
  `glynnSliceEquiv` putting $B_n$ ($n > 0$) into $1$-general position while preserving
  $0$-integrality, affine dimension, Ehrhart counts (`glynnSliceBirkhoff_ehrCount_eq`,
  `glynnSliceBirkhoff_ehrCount_pos`), and intrinsic $h^*$-polynomials (`glynnSliceBirkhoff_hStarPoly_eq`,
  `glynnSliceBirkhoff_eval_one_hStarPoly_eq`), and the exact transformed vertex sets for $B_3$ and
  $B_4$ in Figure 3 (`fig3VerticesB3`, `fig3VerticesB4`).

## Formalization Notes

None.
