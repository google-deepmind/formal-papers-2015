# Erasure Codes with Symbol Locality and Group Decodability for Distributed Storage

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Authors**: Wentu Song, Son Hoang Dau, Chau Yuen
- **Title**: *Erasure codes with symbol locality and group decodability for distributed storage*
- **Preprint**: `arXiv:1502.00842v2` (https://arxiv.org/abs/1502.00842; submitted 2015-02-03, updated 2015-07-28)

## Source & Attribution

- **Title**: *Erasure codes with symbol locality and group decodability for distributed storage*
- **Author(s)**: Wentu Song, Son Hoang Dau, Chau Yuen
- **Copyright**: Copyright © 2015 Wentu Song, Son Hoang Dau, Chau Yuen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1502.00842 (`arXiv:1502.00842`, updated 2015-07-28); arXiv cs.IT (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, remarks, examples, lemmas, and theorems of
`arXiv:1502.00842` (2015-07-28 revision) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Group Decodable Codes (Definitions 1 & 2, Remark 3, Properties P1 & P2)**:
   - Coordinate projection $\psi_S : F^k \to F^S$ (`coordProj`) and bucket coordinate blocks
     $J_i \subseteq \mathrm{Fin}(t\beta)$ (`bucketCoords`).
   - Heterogeneous $(\mathcal{N}, \mathcal{S})$-group decodable codes
     (`IsHeteroGroupDecodableCode`) with arbitrary bucket lengths $N_i > |S_i|$ and the exact
     minimum-distance formula $d_{\min}(C) = \min_{i \in [t]}(N_i - |S_i| + 1)$ when the message
     subsets $S_i$ are pairwise disjoint
     (`IsHeteroGroupDecodableCode.hammingMinDist_eq_of_pairwiseDisjoint`).
   - Uniform-bucket $(\mathcal{N}, \mathcal{S})$-group decodable codes
     (`IsGroupDecodableCodeFor`) on `Fin (t * β)` — canonically equivalent via `bucketConcatEquiv`
     to the constant-length heterogeneous definition
     (`isGroupDecodableCodeFor_iff_isHeteroGroupDecodableCode_reindex`) — and parameter-based
     $(\alpha, \beta, k, t)$-group decodable codes (`IsParamGroupDecodableCode`).
   - Property (P1): every $(\alpha, \beta, k, t)$-group decodable code has all-symbol locality
     $(\alpha, \beta - \alpha + 1)$ (`IsParamGroupDecodableCode.hasAllSymbolLocality`) and obeys the
     all-symbol locality distance bound (`IsParamGroupDecodableCode.hammingMinDist_le_localityBound`).
   - Property (P2): for every bucket $i$, any $|S_i|$ coordinates in $J_i$ form an information set
     for the punctured bucket code and admit an explicit linear decoder recovering the bucket
     message $\psi_{S_i}(x)$ (`IsGroupDecodableCodeFor.isInformationSet_puncture_of_subset`,
     `IsGroupDecodableCodeFor.coordProj_eq_of_eq_on_subset_bucketCoords`,
     `IsGroupDecodableCodeFor.exists_bucket_decoder`).
2. **Support Generator Matrices, Edmonds Matrices, and Hall Matching (Section III, Appendices A–B)**:
   - Binary matrix row/column supports, minimum row weight $w_{\min}(A)$, minimal rows $\Phi_A$,
     row repetition numbers $\Gamma_A(i)$, and maximum minimal-row repetition $\Gamma(A)$, verified
     on the $7 \times 8$ benchmark matrix of Example 6 (`exampleMatrixA_properties`).
   - Generator-matrix characterization of $(\mathcal{N}, \mathcal{S})$-group decodable codes
     (Lemma 10, `isGroupDecodableCodeFor_iff_exists_generatorMatrix`) and column-rank
     characterization of minimum Hamming distance (Lemma 11,
     `le_hammingMinDist_iff_forall_rank_submatrixCols`).
   - Symbolic Edmonds polynomial matrix (`edmondsMatrix`), determinant nonvanishing on $k$-column
     subsets with a perfect matching (`det_submatrix_edmondsMatrix_ne_zero`), individual variable
     degree bounds (`degreeOf_det_submatrix_edmondsMatrix_le`), and existence of a universal
     nonvanishing generator matrix over any finite field of cardinality
     $|F| > \binom{n - 1}{k - 1}$ (`exists_supported_matrix_rank_eq_of_card_gt_choose`).
   - Equivalence of the three support generator matrix distance conditions (Lemma 12,
     `supportGeneratorMatrix_dist_exists_field_tfae`, `supportGeneratorMatrix_dist_tfae`) and
     existence of $(\mathcal{N}, \mathcal{S})$-group decodable codes from column-support bounds
     (Lemma 13, `exists_groupDecodableCodeFor_of_hasColSupportBound`), together with the $7 \times 40$
     matching extension benchmark from Appendix B (`appendixB_example_properties`).
3. **Incidence Matrix Combinatorics and Tight Distance Bounds (Sections III–IV, Appendices C–D)**:
   - Minimum column-support union cardinality $\xi_M(\ell)$ (`minColUnionCard`), Appendix C Claims
     1–4, and the indicator threshold
     $\delta_0 = (t - w_{\min}(M_0))\beta - (k - \Gamma(M_0))$ (`indicatorThreshold`).
   - Lemma 14 (`hammingMinDist_le_of_isGroupDecodableCodeFor`,
     `exists_isGroupDecodableCodeFor_hammingMinDist_eq`,
     `hammingMinDist_le_and_exists_eq_of_incidenceMatrix`):
     $d_{\min}(C) \le w_{\min}(M_0)\beta - \Gamma(M_0) + 1$, achieved with equality when
     $|F| > \binom{t\beta - 1}{k - 1}$.
   - Theorem 4 (`hammingMinDist_le_of_isParamGroupDecodableCode`,
     `hammingMinDist_le_of_isParamGroupDecodableCode_div_mod`): for $t\alpha = sk + r$ with
     $s \ge 1$ and $0 \le r < k$,
     $$d_{\min}(C) \le s\beta - \left\lceil \frac{k - r}{\binom{t}{s}} \right\rceil + 1.$$
   - Lemma 15 (`exists_incidenceMatrix_minRowWeight_eq_and_maxMinRowRepetition_eq_one`), optimal
     incidence family construction (`exists_optimal_incidence_family`), and Theorem 5
     (`exists_isParamGroupDecodableCode_hammingMinDist_eq`,
     `exists_isParamGroupDecodableCode_hammingMinDist_eq_div_mod`): existence of an
     $(\alpha, \beta, k, t)$-group decodable code achieving the Theorem 4 bound when
     $|F| > \binom{t\beta - 1}{k - 1}$.
   - Comparison with the all-symbol locality bound (`gdcDistanceBound_le_localityBound`,
     `gdcDistanceBound_lt_localityBound_example`) and concrete code witnesses over $\mathbb{F}_{11}$
     (`exists_gdc_zmod11_witness`) and for Figure 2
     (`exists_fig2_groupDecodableCode_hammingMinDist_eq_eleven`).

## Section-to-Module Correspondence

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I, Properties (P1)–(P2), Eq. (1), Fig. 2 | `Defs.lean`, `DistanceBound.lean` | `IsParamGroupDecodableCode.hasAllSymbolLocality`, `IsGroupDecodableCodeFor.isInformationSet_puncture_of_subset`, `IsGroupDecodableCodeFor.exists_bucket_decoder`, `fig2Buckets`, `exists_fig2_groupDecodableCode_hammingMinDist_eq_eleven` |
| Section II, Eqs. (2)–(3), Definition 1, direct-sum formula | `Defs.lean` | `coordProj`, `IsHeteroGroupDecodableCode`, `IsHeteroGroupDecodableCode.hammingMinDist_eq_of_pairwiseDisjoint`, `IsGroupDecodableCodeFor`, `isGroupDecodableCodeFor_iff_isHeteroGroupDecodableCode_reindex` |
| Section II, Definition 2, Remark 3 | `Defs.lean` | `IsParamGroupDecodableCode`, `IsParamGroupDecodableCode.le_mul_and_one_le_div` |
| Section II, Theorem 4, Eq. (4) | `DistanceBound.lean` | `gdcDistanceBound`, `hammingMinDist_le_of_isParamGroupDecodableCode`, `hammingMinDist_le_of_isParamGroupDecodableCode_div_mod` |
| Section II, Theorem 5 & LRC bound comparison | `DistanceBound.lean` | `exists_isParamGroupDecodableCode_hammingMinDist_eq`, `exists_isParamGroupDecodableCode_hammingMinDist_eq_div_mod`, `gdcDistanceBound_le_localityBound`, `gdcDistanceBound_lt_localityBound_example` |
| Section III, Eqs. (5)–(7), Example 6 | `Defs.lean` | `bucketCoords`, `rowSupport`, `colSupport`, `minRowWeight`, `minimalRows`, `rowRepetition`, `maxMinRowRepetition`, `exampleMatrixA_properties` |
| Section III, Definitions 7–8, Remark 9 | `Defs.lean` | `IsSupportedBy`, `IsSupportGeneratorMatrix`, `incidenceMatrix`, `indicatorMatrix`, `one_le_card_rowSupport_incidenceMatrix`, `card_colSupport_incidenceMatrix`, `le_card_rowSupport_indicatorMatrix` |
| Section III, Lemma 10 & Lemma 11 | `SupportMatrix.lean` | `isGroupDecodableCodeFor_iff_exists_generatorMatrix`, `le_hammingMinDist_iff_forall_rank_submatrixCols` |
| Section III & Appendix A, Lemma 12 | `Defs.lean`, `SupportMatrix.lean` | `HasColSupportBound`, `HasRowSupportBound`, `edmondsMatrix`, `exists_supported_matrix_rank_eq_of_card_gt_choose`, `supportGeneratorMatrix_dist_exists_field_tfae`, `supportGeneratorMatrix_dist_tfae` |
| Section III & Appendix B, Lemma 13 & $7 \times 40$ example | `SupportMatrix.lean` | `exists_hasMatchingIn_superset_of_subset_bucketCoords`, `exists_groupDecodableCodeFor_of_hasColSupportBound`, `appendixB_example_properties` |
| Section III & Appendix C, Lemma 14 (Eq. (8)) & Claims 1–4 | `IncidenceMatrix.lean`, `DistanceBound.lean` | `minColUnionCard`, `indicatorThreshold`, `hasColSupportBound_indicatorThreshold`, `not_hasColSupportBound_of_lt_indicatorThreshold`, `hammingMinDist_le_of_isGroupDecodableCodeFor`, `exists_isGroupDecodableCodeFor_hammingMinDist_eq` |
| Section III, proof of Theorem 4 (Eqs. (9)–(10)) | `IncidenceMatrix.lean`, `DistanceBound.lean` | `minRowWeight_incidenceMatrix_le_s`, `ceil_sub_div_choose_le_alpha`, `incidenceMatrix_distance_bound_le` |
| Section IV & Appendix D, Lemma 15 & proof of Theorem 5 (Eqs. (11)–(12)) | `IncidenceMatrix.lean`, `DistanceBound.lean` | `exists_incidenceMatrix_minRowWeight_eq_and_maxMinRowRepetition_eq_one`, `exists_optimal_incidence_family` |
