# `arxiv-1508.07526`: Some New Methods for Constructing 4-critical Planar Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guofei Zhou, *"Some New Methods for Constructing 4-critical Planar Graphs"* (`arXiv:1508.07526v2`, 2015-08-29). All declarations live in `namespace Papers.arxiv_1508_07526`, build on canonical `Mathlib` and `PaperLib` carriers, and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some New Methods for Constructing 4-critical Planar Graphs*
- **Author(s)**: Guofei Zhou
- **Copyright**: Copyright © 2015 Guofei Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1508.07526 (`arXiv:1508.07526v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Edge-chromatic 4-criticality uses `SimpleGraph.IsEdgeChromaticCritical G 4` (`PaperLib.Combinatorics.SimpleGraph.EdgeCritical`), topological planarity uses `SimpleGraph.IsTopologicallyPlanar` (`PaperLib.Topology.JordanCurve.PlanarGraph.Basic`), and a 2-edge path lying on the boundary of a face in a planar graph is modeled by `SimpleGraph.HasBoundaryDiscDrawing [p₁, p₂, p₃]` (`PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing`).
- **Standard Lean axioms only**: No extra axioms are used. While the paper's proofs remark $\chi(G) \le 4$ by invoking the Four Color Theorem, `SimpleGraph.isEdgeChromaticCritical_succ_iff_colorable` characterizes `IsEdgeChromaticCritical G 4` directly by $\neg G.\mathrm{Colorable}\ 3$ together with 3-colorability of $G - e$ for every edge $e$, from which 4-colorability of $G$ follows elementarily.
- **Completeness**: Every construction ($G_1 \circ G_2 \circ G_3$, $G_1 \circ \cdots \circ G_{2k+1}$, $g_3(G_1, G_2)$, and $g_4(G_1, G_2)$), non-3-colorability lower bound, 4-criticality proof, topological planarity proof, and concrete $K_4$/$W_5$ example (`example1`–`example4`) is formalized in full. In the statements of Theorems 2.3 and 2.4 (`Some_New_Methods_for_Constructing_4-critical_Planar_Graphs.tex:363, 488`), stray copy-paste text (`"and G_{2k+1}"`) is resolved to the two-graph hypotheses matching their proofs.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_1508_07526.lean`](Papers/arxiv_1508_07526/) | Root export module re-exporting all twelve submodules |
| [`JoinGDefs.lean`](Papers/arxiv_1508_07526/JoinGDefs.lean) | Vertex quotients, lifts, and graph definitions for `joinG3`, `joinG4`, and `ringJoin3Literal` |
| [`Defs.lean`](Papers/arxiv_1508_07526/Defs.lean) | Vertex quotients, lifts, and simple-graph definitions for `ringJoin3` and `ringJoinCycle` |
| [`ColoringUtils.lean`](Papers/arxiv_1508_07526/ColoringUtils.lean) | 4-critical forced-color equality, `Fin 3` color permutations, edge-deletion coloring lemmas, and odd-cycle obstruction (`false_of_odd_cycle_fin3_avoiding`) |
| [`JoinQuotients.lean`](Papers/arxiv_1508_07526/JoinQuotients.lean) | Quotient distinctness, injectivity, and explicit adjacency characterizations for `ringJoin3`, `ringJoinCycle`, `joinG3`, and `joinG4` |
| [`JoinIsos.lean`](Papers/arxiv_1508_07526/JoinIsos.lean) | Cyclic shift isomorphism, 3-component ring-join bridge isomorphism, and `joinG3`/`joinG4` commutativity isomorphisms |
| [`DiscHelpers.lean`](Papers/arxiv_1508_07526/DiscHelpers.lean) | Boundary permutation and affine disc rescaling helpers, `twoSegmentPath`, trigonometric ring identities, and base `K₄` verification |
| [`Wheel5.lean`](Papers/arxiv_1508_07526/Wheel5.lean) | 4-edge-chromatic-criticality and closed-disc planar drawing of `W₅` (`SimpleGraph.wheelGraph 5`) |
| [`PlanarityUtils.lean`](Papers/arxiv_1508_07526/PlanarityUtils.lean) | Constructive topological planarity of `ringJoinCycle` (`3 ≤ n`) via tangent sector discs |
| [`RingChain.lean`](Papers/arxiv_1508_07526/RingChain.lean) | Non-3-colorability, planarity, and 4-critical planarity for `ringJoinCycle` (`1 ≤ k`, Theorem 2.2) and `ringJoin3` (Theorem 2.1) |
| [`JoinG3.lean`](Papers/arxiv_1508_07526/JoinG3.lean) | Topological planarity, non-3-colorability, 4-criticality, and planar 4-criticality for `joinG3` (Construction 3 / Theorem 2.3) |
| [`JoinG4.lean`](Papers/arxiv_1508_07526/JoinG4.lean) | Topological planarity, non-3-colorability, 4-criticality, and planar 4-criticality for `joinG4` (Construction 4 / Theorem 2.4) |
| [`Examples.lean`](Papers/arxiv_1508_07526/Examples.lean) | Joint non-vacuity examples (`example1`–`example4`) on `K₄` and `W₅`, and formal counterexamples for the notes below |

## Main Results (`Papers.arxiv_1508_07526`)

| Paper item | Lean declaration(s) |
| :--- | :--- |
| Construction 1 ($G_1 \circ G_2 \circ G_3$) & Theorem 2.1 | `ringJoin3`, `ringJoin3_isTopologicallyPlanar`, `ringJoin3_not_colorable3`, `ringJoin3_isEdgeChromaticCritical`, `ringJoin3_isEdgeChromaticCritical_and_planar` |
| Construction 2 ($G_1 \circ \cdots \circ G_{2k+1}$, $k \ge 1$) & Theorem 2.2 | `ringJoinCycle`, `ringJoinCycle_isTopologicallyPlanar`, `ringJoinCycle_not_colorable3`, `ringJoinCycle_isEdgeChromaticCritical`, `ringJoinCycle_isEdgeChromaticCritical_and_planar` |
| Construction 3 ($g_3(G_1, G_2)$) & Theorem 2.3 | `joinG3`, `joinG3_isTopologicallyPlanar`, `joinG3_not_colorable3`, `joinG3_isEdgeChromaticCritical`, `joinG3_isEdgeChromaticCritical_and_planar` |
| Construction 4 ($g_4(G_1, G_2)$) & Theorem 2.4 | `joinG4`, `joinG4_isTopologicallyPlanar`, `joinG4_not_colorable3`, `joinG4_isEdgeChromaticCritical`, `joinG4_isEdgeChromaticCritical_and_planar` |
| Base graphs & Examples 1–4 ($K_4$, $W_5$) | `completeGraph4_isEdgeChromaticCritical`, `completeGraph4_hasBoundaryDiscDrawing`, `wheelGraph5_isEdgeChromaticCritical`, `wheelGraph5_hasBoundaryDiscDrawing`, `example1_k4_ringJoin3`, `example2_k4_ringJoin5`, `example3_k4_joinG3`, `example4_k4_w5_joinG4` |
| Source discrepancy witnesses | `erratum1_literal_ringJoin3_colorable3`, `erratum1_literal_ringJoin3_not_critical`, `erratum2_ringJoinCycle_zero_colorable3`, `erratum2_ringJoinCycle_zero_not_critical`, `erratum3_joinG4_u3v3_clash`, `erratum4_joinG4_u2u3_clash`, `erratum4_joinG4_other_clash` |

## Formalization Notes

All references below are to the compiled source `Some_New_Methods_for_Constructing_4-critical_Planar_Graphs.tex` (`arXiv:1508.07526v2`, 2015-08-29). Each item is a repairable statement or proof discrepancy backed by a compiling standard-Lean-axioms witness in [`Examples.lean`](Papers/arxiv_1508_07526/Examples.lean) together with a sharp repair and full downstream proof.

1. **Literal vertex identification in Construction 1 (`Some_New_Methods_for_Constructing_4-critical_Planar_Graphs.tex:52`, `arXiv:1508.07526v2`)**:
   - Step (b) of Construction 1 states *"Identifying $u_1$ with $w_3$, $u_3$ with $v_1$ and $v_1$ with $w_1$."* Identifying $v_1$ with $w_1$ instead of $v_3$ with $w_1$ collapses $u_3 = v_1 = w_1$ and leaves $v_3$ unglued; applied to three copies of $K_4$ (satisfying all standing 4-critical planar and boundary-path hypotheses), the literal construction `Papers.arxiv_1508_07526.ringJoin3Literal` is 3-colorable (`Papers.arxiv_1508_07526.erratum1_literal_ringJoin3_colorable3`) and not 4-critical (`Papers.arxiv_1508_07526.erratum1_literal_ringJoin3_not_critical`).
   - **Sharp repair**: Replace $v_1 = w_1$ by $v_3 = w_1$, matching Figure 1, Example 1, the proof at line 225, and Construction 2 (`ringJoin3` in `Defs.lean`, proved 4-critical planar in `ringJoin3_isEdgeChromaticCritical_and_planar`).

2. **Missing lower bound `1 ≤ k` in Construction 2 / Theorem 2.2 (`Some_New_Methods_for_Constructing_4-critical_Planar_Graphs.tex:242–255`, `arXiv:1508.07526v2`)**:
   - Construction 2 and Theorem 2.2 state the $(2k+1)$-fold cyclic join $G_1 \circ \cdots \circ G_{2k+1}$ without explicitly requiring $k \ge 1$ (though the proof at line 270 uses $i \ge 3$ and Figure 2 shows $k = 2$). At $k = 0$ ($2k + 1 = 1$), the cyclic identification $u^1_1 = u^1_3$ makes the join on a single copy of $K_4$ 3-colorable (`Papers.arxiv_1508_07526.erratum2_ringJoinCycle_zero_colorable3`) and not 4-critical (`Papers.arxiv_1508_07526.erratum2_ringJoinCycle_zero_not_critical`).
   - **Sharp repair**: Require `1 ≤ k` (equivalently `3 ≤ n` for `ringJoinCycle_isTopologicallyPlanar`), under which `ringJoinCycle_isEdgeChromaticCritical_and_planar` holds in full generality.

3. **Coloring clash in Case 1 (`e = u₃v₃`) of Theorem 2.4 (`Some_New_Methods_for_Constructing_4-critical_Planar_Graphs.tex:503`, `arXiv:1508.07526v2`)**:
   - In the proof of 4-criticality for $g_4(G_1, G_2)$ with $e = u_3 v_3$, the stated 3-colorings $c_1(u_1) = c_1(u_2) = 1$, $c_1(u_3) = 2$ on $G_1 - u_1 u_2$ and $c_2(v_1) = c_2(v_2) = 1$, $c_2(v_3) = 2$ on $G_2 - v_1 v_2$ clash on the surviving cross-edge $u_1 v_1$ (`Papers.arxiv_1508_07526.erratum3_joinG4_u3v3_clash` on $g_4(K_4, K_4) - u_3 v_3$).
   - **Sharp repair**: Permute colors on $G_2 - v_1 v_2$ to $c_2(v_1) = c_2(v_2) = 3$, $c_2(v_3) = 2$ (0-based `(2, 2, 1)`), keeping $c_1 = (1, 1, 2)$ (0-based `(0, 0, 1)`), proved in `JoinG4.lean`.

4. **Coloring clashes in Case 2 (`e ∈ E(G₁ - u₁u₂)`) of Theorem 2.4 (`Some_New_Methods_for_Constructing_4-critical_Planar_Graphs.tex:511, 513`, `arXiv:1508.07526v2`)**:
   - For $e = u_2 u_3$ (line 511), the stated colorings $c_1 = (2, 1, 1)$ and $c_2 = (1, 1, 2)$ clash on the surviving cross-edge $u_3 v_2$ (`Papers.arxiv_1508_07526.erratum4_joinG4_u2u3_clash`).
   - For $e \ne u_2 u_3$ (line 513), the stated colorings $c_1 = (1, 2, k)$ ($k \in \{1, 3\}$) and $c_2 = (1, 1, 2)$ clash simultaneously on $u_1 v_1$ and $u_2 v_3$ (`Papers.arxiv_1508_07526.erratum4_joinG4_other_clash`).
   - **Sharp repair**: Take $c_1 = (3, 2, 2)$, $c_2 = (1, 1, 3)$ for $e = u_2 u_3$, and $c_2(v_1) = c_2(v_2) = 2$ with $c_2(v_3) \in \{1, 3\} \setminus \{k\}$ for $e \ne u_2 u_3$; both are verified in `JoinG4.lean`, completing `joinG4_isEdgeChromaticCritical_and_planar`.
