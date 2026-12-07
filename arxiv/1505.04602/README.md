# An Introduction to Coding Sequences of Graphs

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen**, *"An introduction to coding sequences of graphs"*, `arXiv:1505.04602v4` (submitted 2015-05-18).

## Source & Attribution

- **Title:** An introduction to coding sequences of graphs
- **Authors:** Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen
- **Copyright:** Copyright © 2015 Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen (retained under the license below).
- **Source:** [https://arxiv.org/abs/1505.04602](https://arxiv.org/abs/1505.04602) (formalized version: `arXiv:1505.04602v4`, 2015-05-18)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work is provided under `CC BY 4.0` without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules under `Papers/arxiv_1505_04602/` and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:1505.04602v4`, translating its mathematical definitions, examples, remarks, propositions, lemmas, corollaries, and theorems into machine-checked Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every definition, example, remark, proposition, lemma, corollary, and theorem of `arXiv:1505.04602v4` (Sections 2 and 3) is formalized completely and unconditionally in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external `megatheorem` assumptions.

All declarations reside in `namespace Papers.arxiv_1505_04602` and operate directly on Mathlib's `SimpleGraph V`, `Matroid α`, `SimpleGraph.graphicMatroid`, `Matrix (Fin r) (Fin m) (ZMod 2)`, and `(Fin (n - 1) → ZMod 2)`. Throughout `arXiv:1505.04602v4`, the authors write $\mathbb{N} = \{1, 2, \ldots\}$ for the positive integers (as indicated by $x_i \in \mathbb{N} \cup \{0\}$ in Section 3 and $\mathbb{Z}_2^{n - 1}$ for $n \in \mathbb{N}$ in Section 2); Lean's `ℕ` starts at `0`, so positivity `1 ≤ n` is stated explicitly wherever positive vertex count is used.

## Formalization Notes

None.

## Section-to-Module Mapping

| Paper Section & Items (`arXiv:1505.04602v4`) | Lean Module | Key Formalized Declarations (`Papers.arxiv_1505_04602`) |
| :--- | :--- | :--- |
| **§2 Coding sequences:** Def. 1, Example 1, Remark 1, Def. 2, Def. 3, and §3 `~_n` notation | `Papers/arxiv_1505_04602/Defs.lean` | `vertexLabel`, `edgeDiff`, `edgeCodeVec`, `sigmaSeq`, `codingSeq`, `codingFinset`, `codingSet`, `IsCodingSequence`, `canonicalSigma`, `canonicalCode`, `nonempty_iso_iff_canonicalCode_eq`, `pawGraphLeft`, `pawGraphRight`, `canonicalCode_pawGraphLeft`, `HasConsecutiveOnes`, `consecutiveOnesSet`, `card_consecutiveOnesFinset`, `graphOfCode`, `existsUnique_graph_codingSet_eq`, `codingFinset_compl`, `tildeGraph`, `IsReduced`, `CorrespondsToDiff`, `toIncidenceVec`, `sum_eq_zero_iff_forall_even_degree_graphOfCode` |
| **§2 Graph characterizations:** Prop. 1, Lemma 1, Corollaries 1–6, and Theorem 1 | `Papers/arxiv_1505_04602/GraphCharacterizations.lean` | `IsCycleGraph`, `isCycleGraph_three_tildeGraph_iff`, `isCycleGraph_tildeGraph_iff`, `isHamiltonian_iff_forall_codingFinset`, `isAcyclic_iff_forall_codingFinset`, `isEulerian_iff_forall_codingFinset_of_subsingleton_nontrivial`, `isEulerian_iff_forall_codingFinset`, `isBipartite_iff_forall_codingFinset`, `isTree_iff_forall_codingFinset_basis`, `connected_iff_forall_codingFinset_span_eq_top`, `isSpanningTree_of_codingFinset_subset_iff_basis`, `isSpanningTree_graphOfCode_iff_basis` |
| **§3 Binary matroid isomorphisms:** column and set binary matroids $M[A]$ and $M[S]$, Theorem 2, Corollary 7, and $\mathbb{Z}_2$ row operations | `Papers/arxiv_1505_04602/BinaryMatroid.lean` | `columnMatroid`, `setBinaryMatroid`, `matrixOfFinset`, `setBinaryMatroid_isIso_iff_exists_linearEquiv`, `columnMatroid_isIso_iff_exists_linearEquiv_image`, `IsPermutationMatrix`, `columnMatroid_isIso_iff_exists_nonsingular_and_perm`, `ElementaryRowOp`, `RowOpReachable`, `rowOpReachable_iff_exists_nonsingular_mul` |
| **§3 Segment binary & graphic matroids:** Def. 4 (segment binary matroid), Remark 2, Lemma 2, Theorem 3, Corollary 8 (nonsingular $P A$ characterization), and Remark 3 | `Papers/arxiv_1505_04602/SegmentMatroid.lean` | `HasConsecutiveOnesCols`, `IsSimpleSegmentMatrix`, `graphicMatroidIsoSetBinaryMatroid`, `graphicMatroid_isIso_setBinaryMatroid`, `IsSimpleGraphic`, `isSimpleGraphic_iff_exists_isSimpleSegmentMatrix`, `isSimpleGraphic_columnMatroid_iff`, `isSimpleGraphic_columnMatroid_iff_rowOpReachable`, `fanoMatrix`, `not_isSimpleGraphic_columnMatroid_fanoMatrix`, `pawScrambledMatrix` |
| **§3 Strong isomorphism & graph isomorphism:** Def. 5, Lemmas 3–6, Corollary 9, and Theorem 4 | `Papers/arxiv_1505_04602/StrongIsomorphism.lean` | `IsStrongIsoOperator`, `IsStronglyIsoSet`, `IsStronglyIsoMatrix`, `IsStrongIsoOperator.setBinaryMatroidIso`, `IsStrongIsoOperator.consecutiveOnesMatroidAut`, `correspondsToDiff_add_of_edgeDiff`, `IsPathGraph`, `isPathGraph_tildeGraph_iff`, `exists_isPath_codingFinset_iff`, `add_mem_consecutiveOnesSet_iff_card_inter_eq_one`, `sum_eq_zero_or_inter_eq_of_pairwise_add_mem_consecutiveOnesSet`, `IsStrongIsoOperator.add_mem_consecutiveOnesSet_iff`, `exists_perm_of_image_consecutiveOnesSet_eq`, `nonempty_iso_iff_isStronglyIsoSet`, `nonempty_iso_iff_forall_codingSequence_isStronglyIsoSet`, `nonempty_iso_iff_isStronglyIsoMatrix`, `starFourGraph`, `not_isStronglyIsoSet_codingSet_starFourGraph_pathGraph_four` |

## Concrete Benchmark & Sharpness Witnesses

- **Example 1 (`pawGraphLeft`, `pawGraphRight`):** Explicitly computes $\sigma(G, 4) = [9, 90, 900, 990]$, $\beta(G, 4)$, and the lexicographically minimal canonical code $\sigma_c(G, 4) = [9, 90, 99, 900]$ and $\beta_c(G, 4) = \{(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0)\}$ across all $4! = 24$ vertex labelings.
- **Non-graphic simple binary matroid (`fanoMatrix`):** Proves that the $3 \times 7$ binary representation of the Fano matroid $F_7$ defines a simple binary matroid that is not simple graphic ($7 > \binom{4}{2} = 6$), while `pawScrambledMatrix` demonstrates recovery of consecutive $1$'s via elementary row operations.
- **Ordinary vs. strong matroid isomorphism (`starFourGraph` vs. `SimpleGraph.pathGraph 4`):** Proves that the $4$-vertex star $K_{1, 3}$ and path $P_4$ are both trees with isomorphic binary cycle matroids $M[\beta(K_{1, 3}, 4)] \cong M[\beta(P_4, 4)]$, yet are non-isomorphic graphs whose coding sequences are not strongly isomorphic ($\neg (M[\beta(K_{1, 3}, 4)] \cong_s M[\beta(P_4, 4)])$).
