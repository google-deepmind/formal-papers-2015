# Classification of Real Solvable Lie Algebras Whose Simply Connected Lie Groups Have Only Zero or Maximal Dimensional Coadjoint Orbits

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of `arXiv:1504.04431v2` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record statement discrepancies and clarified hypotheses noted in the compiled LaTeX
source of `arXiv:1504.04431v2` (*Classification of Real Solvable Lie Algebras Whose Simply
Connected Lie Groups Have Only Zero or Maximal Dimensional Coadjoint Orbits* by Le Anh Vu, Ha Van
Hieu, Nguyen Anh Tuan, Cao Tran Tu Hai, and Nguyen Thi Mong Tuyen, 2015), together with the formal
counterexamples and amended statements proved in this Lean 4 formalization.

1. **Five missing $\mathrm{GL}_4(\mathbb{R})$ proportional-similarity classes in Section 3.2
   (Proposition 3.4)**:
   - **Source location**: `arXiv:1504.04431v2`, `main.tex` Section 3.2 (Proposition 3.4, lines
     367--441).
   - **Note**: Proposition 3.4 states that every $5$-dimensional $\mathrm{MD}(5, 4)$-algebra
     is isomorphic to one of the $14$ families modeled by `CodimOneAbelianMD B` with `B` in
     `InPaperMD54MatrixList`. That list omits five invertible $4 \times 4$ real matrix classes up
     to proportional similarity ($\mathrm{GL}_4(\mathbb{R}) / (\mathbb{R}^\times \cdot \text{conj})$),
     explicitly defined in `InOmittedMD54MatrixList`:
     - `mat54_omitted_1 lam` ($\lambda \in \mathbb{R} \setminus \{0, 1\}$):
       $\mathrm{diag}(\lambda, 1) \oplus J_2(1)$ (two distinct nonzero real eigenvalues $\lambda$
       and $1$, with Jordan block sizes $[1]$ and $[2, 1]$);
     - `mat54_omitted_2`: $\mathrm{diag}(1, 1) \oplus J_2(1)$ (single nonzero real eigenvalue $1$
       with Jordan block sizes $[2, 1, 1]$);
     - `mat54_omitted_3`: $J_2(1) \oplus J_2(1)$ (single nonzero real eigenvalue $1$ with Jordan
       block sizes $[2, 2]$);
     - `mat54_omitted_4`: $[1] \oplus J_3(1)$ (single nonzero real eigenvalue $1$ with Jordan
       block sizes $[3, 1]$);
     - `mat54_omitted_5 φ` ($\varphi \in (0, \pi)$):
       $\begin{pmatrix} R(\varphi) & I_2 \\ 0 & R(\varphi) \end{pmatrix}$ where
       $R(\varphi) = \begin{pmatrix} \cos\varphi & -\sin\varphi \\ \sin\varphi & \cos\varphi \end{pmatrix}$
       (repeated complex-conjugate eigenvalue pair $e^{\pm i\varphi}$ with non-diagonalizable
       $4 \times 4$ real Jordan block).
     All five correspond to indecomposable $\mathrm{MD}(5, 4)$-algebras
     (`isMDnmAlgebra_five_four_of_inOmittedMD54Algebra`).
   - **Lean counterexamples**:
     - Matrix separation: `not_isPropSimilar_inPaperMD54MatrixList_omitted_1`,
       `not_isPropSimilar_inPaperMD54MatrixList_omitted_2`,
       `not_isPropSimilar_inPaperMD54MatrixList_omitted_3`,
       `not_isPropSimilar_inPaperMD54MatrixList_omitted_4`,
       `not_isPropSimilar_inPaperMD54MatrixList_omitted_5`, and
       `not_forall_isUnit_exists_inPaperMD54MatrixList` in
       `Papers/arxiv_1504_04431/GL4Classification.lean`.
     - Algebra separation: `omitted_md54_counterexample_1`, `omitted_md54_counterexample_2`,
       `omitted_md54_counterexample_3`, `omitted_md54_counterexample_4`,
       `omitted_md54_counterexample_5`, and `exists_md54_not_inPaperMD54Algebra` in
       `Papers/arxiv_1504_04431/LowDimCodimOne.lean`.
   - **Formalized statement**: `exists_isPropSimilar_fin_four` (`Papers/arxiv_1504_04431/GL4Exhaustive.lean`)
     and `isMDnmAlgebra_five_four_iff` (`Papers/arxiv_1504_04431/LowDimCodimOne.lean`), showing
     `IsMDnmAlgebra 5 4 L ↔ InPaperMD54Algebra L ∨ InOmittedMD54Algebra L`.

2. **Section 3.2 (Proposition 3.3 / $\mathrm{MD}(5, 1)$) omitting the decomposable case
   $\mathfrak{h}_3 \oplus \mathbb{R}^2$**:
   - **Source location**: `arXiv:1504.04431v2`, `main.tex` Section 3.2 (Proposition 3.3, lines
     357--363).
   - **Note**: Theorem 4.1 proves that every $\mathrm{MD}(*, 1)$-algebra is isomorphic to
     either $\mathfrak{h}_{2m + 1} \oplus \mathbb{R}^k$ or $\mathrm{aff}(\mathbb{R}) \oplus
     \mathbb{R}^k$. In the $5$-dimensional case $\mathrm{MD}(5, 1)$, Proposition 3.3 lists only
     $\mathfrak{h}_5$ (`m = 2, k = 0`) and $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^3$
     (`k = 3`), omitting the decomposable algebra $\mathfrak{h}_3 \oplus \mathbb{R}^2$
     (`HeisenbergOdd 1 × AbelianLie 2`, `m = 1, k = 2`), which satisfies every hypothesis of
     $\mathrm{MD}(5, 1)$. (In contrast, the two-item list holds under the additional hypothesis
     of indecomposability or non-centrality of $[\mathfrak{g}, \mathfrak{g}]$.)
   - **Lean counterexample**: `isMDnmAlgebra_five_one_heisenbergOdd_one_prod_two_counterexample`,
     using `isEmpty_heisenbergOdd_two_lieEquiv_heisenbergOdd_one_prod_two` and
     `isEmpty_heisenbergOdd_one_prod_two_lieEquiv_affineLine_prod_three`, in
     `Papers/arxiv_1504_04431/DerivedDimOne.lean`.
   - **Formalized statement**: `isMDnmAlgebra_five_one_classification` (full three-way classification
     `HeisenbergOdd 2`, `HeisenbergOdd 1 × AbelianLie 2`, `AffineLine ℝ × AbelianLie 3`) and
     `isMDnmAlgebra_five_one_of_indecomposable_or_not_le_center` in
     `Papers/arxiv_1504_04431/DerivedDimOne.lean`.

3. **Section 3.3 (Remark 3.6(ii)) vs. Proposition 3.5(i)**:
   - **Source location**: `arXiv:1504.04431v2`, `main.tex` Section 3.3 (Proposition 3.5 and Remark
     3.6(ii), lines 451--473).
   - **Note**: Remark 3.6(ii) states that $\mathrm{aff}(\mathbb{R})$, $\mathfrak{h}_3$,
     $\mathfrak{h}_3 \oplus \mathbb{R}$, $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^2$, and
     $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^3$ are not included in Proposition 3.5. However,
     in family (i) $\mathbb{R} \cdot T \oplus \mathfrak{a}$ of Proposition 3.5, taking $\mathfrak{a} =
     \mathbb{R}$ with $A = [1]$ gives $\mathrm{aff}(\mathbb{R})$ (and adding a central factor gives
     $\mathrm{aff}(\mathbb{R}) \oplus \mathbb{R}^k$), while taking $\mathfrak{a} = \mathbb{R}^2$
     with the nilpotent singular endomorphism $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
     gives $\mathfrak{h}_3$ (and $\mathfrak{h}_3 \oplus \mathbb{R}^k$ up to a central factor).
     Only when $\mathrm{ad}_T|_{\mathfrak{a}}$ is restricted to invertible endomorphisms
     (`IsUnit A`) is $\mathfrak{h}_3 \oplus \mathbb{R}^k$ excluded from family (i).
   - **Lean verification**: `affR_in_acl_class_one`, `affR_prod_abelian_in_acl_class_one`,
     `heisenbergOdd_one_in_acl_class_one`, `heisenbergOdd_one_prod_abelian_in_acl_class_one`,
     and `isEmpty_heisenbergOdd_one_prod_lieEquiv_codimOneAbelianMD_of_isUnit` in
     `Papers/arxiv_1504_04431/ACLClassification.lean` (alongside the full characterization
     `inACLOrbitDimTwoList_iff` in `Papers/arxiv_1504_04431/ACLTheorem.lean`).

4. **Section 5.1--5.2 (Proposition 5.3 on $\mathcal{G}_{2m + 1}$ for $m \ge 3$, and the
   $2k = n = 4$ boundary in Definition 5.1)**:
   - **Source location**: `arXiv:1504.04431v2`, `main.tex` Section 5.1--5.2 (Definition 5.1, line
     964; Section 5.2, line 975; Definition of $\mathcal{G}_{2m+1}$ and Proposition 5.3, lines
     983--996).
   - **Note**: Proposition 5.3 states that for every integer $m \ge 2$, $\mathcal{G}_{2m+1}$
     is an indecomposable $(2m+1)$-dimensional $\mathrm{MD}^4$-algebra. While this holds for
     $m = 2$ ($\mathcal{G}_5$, where all coadjoint orbits have dimension $0$ or $4$), it does not
     hold for $m \ge 3$: the dual functional $F = X_5^* + X_{2m+1}^*$ (`F u = u.a 1 + u.z`)
     has a coadjoint orbit of dimension $6$, because the $2 \times 2$ Kirillov block on
     $(X_3, X_4)$ decouples from $(X_1, X_2, X_5, X_6, X_{2m+1})$, on which the $4 \times 4$
     submatrix $(X_1, X_2, X_6, X_{2m+1})$ already has determinant $4 \ne 0$. In addition,
     Definition 5.1 writes strict $0 < 2k < n$ for $\mathrm{MD}^{2k}n$, whereas Section 5.2 (line
     975 and Proposition 5.3 at $m = 2$) includes the $4$-dimensional algebras $\mathrm{aff}(\mathbb{C})$
     and $\mathcal{G}_4$ at the $\mathrm{SMD}$ boundary $2k = n = 4$.
   - **Lean counterexample**: `coadjointOrbitDim_md4OddFamily_eq_six_of_three_le` in
     `Papers/arxiv_1504_04431/MD4Examples.lean`.
   - **Amended statements**: `isMD2knAlgebra_affComplexLie` (`aff(ℂ)`),
     `isMD2knAlgebra_md4EvenFamily` ($\mathcal{G}_{2m}$ for all $m \ge 2$, with strict
     `IsMD2knAlgebra 2 (2 * m)` for $m \ge 3$ in `isMD2knAlgebra_md4EvenFamily_of_three_le`),
     `isIndecomposable_md4OddFamily` (indecomposability of $\mathcal{G}_{2m+1}$ for all $m \ge 2$),
     and `isMD2knAlgebra_md4OddFamily_two` (`IsMD2knAlgebra 2 5 (MD4OddFamily 2)` for
     $\mathcal{G}_5$) in `Papers/arxiv_1504_04431/MD4Examples.lean`.

5. **Solvability hypothesis for $3$-dimensional $\mathrm{MD}$-algebras in Section 2.2 (Remark 2.7),
   Section 2.3 (Remark 2.11), and Section 4.1 (Remark 4.4)**:
   - **Source location**: `arXiv:1504.04431v2`, `main.tex` Section 2.2 (Definition 2.5, lines
     173--175; Remark 2.7, lines 183--185), Section 2.3 (Remark 2.11, lines 218--220), and
     Section 4.1 (Remark 4.4, lines 518--520).
   - **Note**: Remarks 2.7, 2.11, and 4.4 state that every real Lie algebra of dimension $n \le 3$
     is an $\mathrm{MD}$-algebra without reiterating solvability. Under Definition 2.5, an
     $\mathrm{MD}$-algebra is required to be solvable. While every real Lie algebra of dimension
     $n \le 2$ is automatically solvable, the $3$-dimensional simple (non-solvable) real Lie
     algebras $\mathfrak{sl}_2(\mathbb{R})$ and $\mathfrak{so}(3)$ are not $\mathrm{MD}$-algebras
     under Definition 2.5 (even though all of their coadjoint orbits have dimension $0$ or $2$).
   - **Formalized statements**: `isSolvable_of_finrank_le_two` and `isMDAlgebra_of_finrank_le_two`
     (unconditional for $n \le 2$), together with `isMDAlgebra_of_finrank_le_three` (explicitly
     carrying `[LieAlgebra.IsSolvable L]` for $n \le 3$), in `Papers/arxiv_1504_04431/Basic.lean`.

## Source & Attribution

- **Title**: *Classification of Real Solvable Lie Algebras Whose Simply Connected Lie Groups Have Only Zero or Maximal Dimensional Coadjoint Orbits*
- **Author(s)**: Le Anh Vu, Ha Van Hieu, Nguyen Anh Tuan, Cao Tran Tu Hai, Nguyen Thi Mong Tuyen
- **Copyright**: Copyright © 2015 Le Anh Vu, Ha Van Hieu, Nguyen Anh Tuan, Cao Tran Tu Hai, Nguyen Thi Mong Tuyen (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1504.04431 (`arXiv:1504.04431v2`); arXiv math.RA (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, theorems, lemmas, and corollaries of
`arXiv:1504.04431v2`, proved under standard Lean axioms:

- **Section 2 (Preliminaries, Kirillov's method, $\mathrm{MD}$-algebras and $\mathrm{MD}$-groups)**:
  coadjoint orbit dimension `coadjointOrbitDim`, maximal orbit dimension `maxCoadjointOrbitDim`,
  agreement with the Lie-group stabilizer codimension (`coadjointOrbitDim_groupLieAlgebra_eq_finrank_sub_stabilizer`),
  subclasses `IsMDAlgebra`, `IsMDnAlgebra`, `IsMDnmAlgebra`, `IsMDStarOne`, `IsMDStarCodimOne`,
  `IsMD2knAlgebra`, `IsMD2kAlgebra` (and Lie-group counterparts), decomposability /
  indecomposability (`IsDecomposable`, `IsIndecomposable`), and structural results
  (`isMDAlgebra_of_finrank_le_three`, `isLieAbelian_derivedSeries_two_of_isMDAlgebra`,
  `coadjointOrbitDim_eq_max_of_apply_ne_zero`, `not_isMDAlgebra_of_finrank_derivedSeries_two_eq_sub_one`).
- **Section 3.1 & Section 4 ($\mathrm{MD}(*, 1)$-algebras)**: Theorem 4.1 (`mdStarOne_classification`)
  classifying all $\mathrm{MD}(*, 1)$-algebras as `HeisenbergOdd m × AbelianLie k` or
  `AffineLine ℝ × AbelianLie k`, Corollary 4.2 (`tfae_isIndecomposable_heisenbergOdd`), along with
  the `MD(4, 1)` (Proposition 3.1) and repaired `MD(5, 1)` (Proposition 3.3) corollaries.
- **Section 3.1–3.2 & Section 4 ($\mathrm{MD}(*, * - 1)$, $\mathrm{MD}(4, 3)$, $\mathrm{MD}(5, 4)$)**:
  Theorem 4.3 and Theorem 4.5 (`CodimOneAbelianMD A` modulo proportional similarity of
  `A ∈ GL_{n-1}(ℝ)` when `n > 4`), the `GL_3(ℝ)` and `GL_4(ℝ)` proportional-similarity normal
  form theorems (`exists_isPropSimilar_fin_three` and `exists_isPropSimilar_fin_four`) covering
  both the $14$ paper families and the $5$ omitted Jordan/complex families (`InOmittedMD54MatrixList`),
  and classifications of `MD(4, 3)` (`Proposition 3.2`) and repaired `MD(5, 4)` (`Proposition 3.4`).
- **Section 3.3 (Arnal–Cahen–Ludwig orbit-dimension-`≤ 2` classification)**: Proposition 3.5
  (`ACLFiveStepTwo`, `ACLSixSo3Semidirect`, `InACLOrbitDimTwoList`, forward classification
  `inACLOrbitDimTwoList_of_coadjointOrbitDim_le_two`, bidirectional characterization
  `inACLOrbitDimTwoList_iff`, and Lie-group lift `inACLOrbitDimTwoList_groupLieAlgebra_iff`) and
  Remark 3.6 analysis.
- **Section 5 ($\mathrm{MD}^4$-algebras)**: Definitions of $\mathrm{MD}^{2k}$ / $\mathrm{MD}^{2k}n$,
  `AffComplexLie` ($\mathrm{aff}(\mathbb{C})$), `MD4EvenFamily m` ($\mathcal{G}_{2m}$, $m \ge 2$),
  and `MD4OddFamily m` ($\mathcal{G}_{2m+1}$, $m \ge 2$), proving Proposition 5.3 for
  $\mathrm{aff}(\mathbb{C})$, $\mathcal{G}_{2m}$ ($m \ge 2$, with strict `IsMD2knAlgebra 2 (2 * m)`
  for $m \ge 3$ in `isMD2knAlgebra_md4EvenFamily_of_three_le`), and $\mathcal{G}_5$ ($m = 2$), and
  disproving the $\mathrm{MD}^4$ claim for $\mathcal{G}_{2m+1}$ when $m \ge 3$ via an explicit
  $6$-dimensional coadjoint orbit (`## Formalization Notes` item 4).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|---|---|---|
| §2 (`§2.1`–`§2.2`), §5.1 | `Papers/arxiv_1504_04431/Basic.lean` | `coadjointOrbitDim`, `IsMDAlgebra`, `IsMDGroup`, `IsIndecomposable`, `isLieAbelian_derivedSeries_two_of_isMDAlgebra`, `not_isMDAlgebra_of_finrank_derivedSeries_two_eq_sub_one` |
| §2.3–§2.5 (Canonical models) | `Papers/arxiv_1504_04431/CanonicalAlgebras.lean` | `affineLineBasis`, `HeisenbergOdd`, `DiamondAlgebra`, `DiamondRot4Algebra`, `isEmpty_diamondRot4_lieEquiv_diamondOne` |
| §3.1, §4.3–§4.4 (`GL_3(ℝ)` normal forms & Pfaffian) | `Papers/arxiv_1504_04431/ProportionalSimilarity.lean` | `det_skewSymmetric_fin_four_eq_zero_iff`, `IsPropSimilar`, `mat43_1`–`mat43_4`, `exists_isPropSimilar_fin_three` |
| §2.3–§2.5, §3.1–§3.2, §4.1–§4.2 (`Theorem 4.1`, `Prop. 3.1`, `Prop. 3.3`) | `Papers/arxiv_1504_04431/DerivedDimOne.lean` | `AbelianLie`, `mdStarOne_classification`, `tfae_isIndecomposable_heisenbergOdd`, `isMDnmAlgebra_four_one_classification`, `isMDnmAlgebra_five_one_classification` |
| §4.1, §4.3–§4.4 (`Theorem 4.3`, `Theorem 4.5`) | `Papers/arxiv_1504_04431/DerivedCodimOne.lean` | `CodimOneAbelianMD`, `isLieAbelian_derivedSeries_one_of_mdnmAlgebra_of_four_lt`, `nonempty_codimOneAbelianMD_lieEquiv_iff_isPropSimilar` |
| §3.2, §4.4 (`GL_4(ℝ)` normal forms) | `Papers/arxiv_1504_04431/GL4Classification.lean`, `Papers/arxiv_1504_04431/GL4Exhaustive.lean` | `InPaperMD54MatrixList`, `InOmittedMD54MatrixList`, `exists_isPropSimilar_fin_four` |
| §3.1–§3.2 (`Proposition 3.2`, `Proposition 3.4`) | `Papers/arxiv_1504_04431/LowDimCodimOne.lean` | `isMDnmAlgebra_four_three_iff`, `isMDnmAlgebra_five_four_iff`, `exists_md54_not_inPaperMD54Algebra` |
| §3.3 (`Proposition 3.5`, `Remark 3.6`) | `Papers/arxiv_1504_04431/ACLClassification.lean`, `Papers/arxiv_1504_04431/ACLTheorem.lean` | `ACLFiveStepTwo`, `ACLSixSo3Semidirect`, `InACLOrbitDimTwoList`, `coadjointOrbitDim_le_two_of_inACLOrbitDimTwoList`, `inACLOrbitDimTwoList_of_coadjointOrbitDim_le_two`, `inACLOrbitDimTwoList_iff` |
| §5.2 (`Proposition 5.3`) | `Papers/arxiv_1504_04431/MD4Examples.lean` | `AffComplexLie`, `MD4EvenFamily`, `MD4OddFamily`, `isMD2knAlgebra_affComplexLie`, `isMD2knAlgebra_md4EvenFamily`, `isMD2knAlgebra_md4EvenFamily_of_three_le`, `isMD2knAlgebra_md4OddFamily_two`, `coadjointOrbitDim_md4OddFamily_eq_six_of_three_le` |
