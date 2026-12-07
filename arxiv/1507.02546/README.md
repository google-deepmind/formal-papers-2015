# Formalization of *A Study on Edge-Set Graphs of Certain Graphs* (`arXiv:1507.02546v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Formalization and Statement Notes (`arXiv:1507.02546v1`)

This section records verified mathematical discrepancies and adjusted formulations between Johan Kok, N. K. Sudev, and K. P. Chithra, *A Study on Edge-Set Graphs of Certain Graphs* (`Edge_Set_Graphs_Sudev.tex`, `arXiv:1507.02546v1`), and the Lean 4 formalization under **standard Lean axioms**. All counterexamples and disproofs below respect every standing assumption of Section 1 (`Edge_Set_Graphs_Sudev.tex:80`: finite, simple, undirected, connected graphs with nonempty edge set).

### 1. Compiled Claims Refuted as Stated

1. **Proposition 2.15 (`Ppn-3.1(c)`, `Edge_Set_Graphs_Sudev.tex:282-284`, `arXiv:1507.02546v1`)**: States that the connected edge domination index of the complete graph $K_n$ is $\frac{n}{2}(n-1)!$.
   - **Note**: The proof (`Edge_Set_Graphs_Sudev.tex:286`) counts minimum connected edge dominating sets formed by removing two adjacent edges from a Hamiltonian cycle (i.e., paths on $n - 1$ vertices), overlooking non-path spanning trees (such as stars $K_{1, n-2}$) on $(n-1)$-element vertex subsets whenever $n \ge 5$. While the formula agrees for $n = 2, 3, 4$ ($\mathfrak{E}(K_2) = 1$, $\mathfrak{E}(K_3) = 3$, $\mathfrak{E}(K_4) = 12$), every $(n-1)$-vertex tree has $n - 2 = \gamma'_c(K_n)$ edges and edge-dominates $K_n$.
   - **Formalized refutation**: `Papers.arxiv_1507_02546.cedIndex_completeGraph_fin_five` ($\mathfrak{E}(K_5) = 80 \ne 60$), `Papers.arxiv_1507_02546.cedIndex_completeGraph_gt_paper_formula` ($\forall n \ge 5,\ n(n-1)! < 2\,\mathfrak{E}(K_n)$), and `Papers.arxiv_1507_02546.cedIndex_completeGraph_formula_refuted`, paired with standing-hypothesis non-vacuity `Papers.arxiv_1507_02546.nonvacuity_completeGraph_fin_five` (`CompleteCED.lean`).
   - **Downstream results not formalized**: None (referenced only by the already-refuted `L300` result below).

2. **Proposition 2.16 (`Ppn-3.2(a)`, `Edge_Set_Graphs_Sudev.tex:293-295`, `arXiv:1507.02546v1`)**: States that $\mathfrak{M}(\mathscr{G}_{C_n}) = 3n + 1$ for the cycle graph $C_n$.
   - **Note**: For $C_3$, $\mathscr{G}_{C_3} \cong K_7$, so all $7$ vertices have maximum degree ($\ne 10$). For $C_4$ ($\gamma'_c = 2$) and $C_5$ ($\gamma'_c = 3$), all maximum-degree vertices of $\mathscr{G}_{C_4}$ and $\mathscr{G}_{C_5}$ **are** CED sets ($4$ adjacent pairs, $4$ three-edge sets, and $1$ four-edge set for $C_4$; $5$ three-edge paths, $5$ four-edge sets, and $1$ five-edge set for $C_5$); the formula $3n + 1$ fails at $n = 4$ ($9 \ne 13$) and $n = 5$ ($11 \ne 16$) because extending the $n$ minimum $(n-2)$-edge CED sets by one edge double-counts the $\binom{n}{n-1} = n$ sets of size $n - 1$ rather than producing $2n$ distinct sets. Disconnected universal edge subsets appear starting at $C_6$ (the $3$ opposite two-edge omissions `{e_i, e_{i+3}}^c`, giving $13 + 3 = 16 \ne 19$), while for $n \ge 7$ additional disconnected edge-dominating subsets with no isolated line-graph vertices (e.g., omitting $\{e_i, e_{i+3}\}$ or $\{e_i, e_{i+1}, e_{i+4}\}$) also attain $\Delta(\mathscr{G}_{C_n}) = 2^n - 2$.
   - **Formalized refutation**: Exact counts `Papers.arxiv_1507_02546.maxDegCount_cycleGraph_three` ($7 \ne 10$), `Papers.arxiv_1507_02546.maxDegCount_cycleGraph_four` ($9 \ne 13$), `Papers.arxiv_1507_02546.maxDegCount_cycleGraph_five` ($11 \ne 16$), `Papers.arxiv_1507_02546.maxDegCount_cycleGraph_six` ($16 \ne 19$), lower bound `Papers.arxiv_1507_02546.le_maxDegCount_cycleGraph_of_seven_le` ($\ge 4n + 1$ for $n \ge 7$), and universal refutation `Papers.arxiv_1507_02546.maxDegCount_cycleGraph_ne` ($\forall n \ge 3,\ \mathfrak{M}(\mathscr{G}_{C_n}) \ne 3n + 1$), with standing-hypothesis non-vacuity `Papers.arxiv_1507_02546.nonvacuity_cycleGraph_standing` (`CycleMaxDegCount.lean`).
   - **Downstream results not formalized**: None (referenced only by the already-refuted `L300` result below).

3. **Proposition 2.17 (Complete-Graph Maximum-Degree Vertex Count, `Edge_Set_Graphs_Sudev.tex:300-302`, `arXiv:1507.02546v1`)**: States that $\mathfrak{M}(\mathscr{G}_{K_n}) = \frac{1}{2}(3n + 1)(n - 1)!$.
   - **Note**: In addition to inheriting the omissions in `Ppn-3.1(c)` and `Ppn-3.2(a)`, non-Hamiltonian edge subsets (including all supersets of vertex-centered stars $K_{1, n-1}$ and disconnected universal edge subsets) attain the maximum degree $2^{\binom{n}{2}} - 2$. In particular, for $n = 2$, $\frac{1}{2}(3\cdot 2 + 1)(1)! = 7/2$ is non-integral while $\mathfrak{M}(\mathscr{G}_{K_2}) = 1$; for $n = 3$, $\mathfrak{M}(\mathscr{G}_{K_3}) = 7 \ne 10$; for $n = 4$, $\mathfrak{M}(\mathscr{G}_{K_4}) = 54 \ne 39$; for $n = 5$, $\mathfrak{M}(\mathscr{G}_{K_5}) \ge 638 > 192$; and for all $n \ge 5$, $2\,\mathfrak{M}(\mathscr{G}_{K_n}) > (3n+1)(n-1)!$.
   - **Formalized refutation**: `Papers.arxiv_1507_02546.maxDegCount_completeGraph_ne` ($\forall n \ge 2$) and `Papers.arxiv_1507_02546.maxDegCount_completeGraph_gt_paper_formula` ($\forall n \ge 5$), with standing-hypothesis non-vacuity `Papers.arxiv_1507_02546.nonvacuity_completeGraph_standing` (`CompleteMaxDegCount.lean`).
   - **Downstream results not formalized**: None.

4. **Theorem 2.21 (Eulerian Theorem for Edge-Set Graphs, `Edge_Set_Graphs_Sudev.tex:357-359`, `arXiv:1507.02546v1`)**: States that $\mathscr{G}_G$ is Eulerian for any connected graph $G$.
   - **Note**: By `edgeSetGraph_degree_eq`, a vertex $S \subseteq E(G)$ has degree $2^\varepsilon - 2^{\varepsilon - |N(S)|} - \mathbf{1}_{S \cap N(S) \ne \emptyset}$, where $N(S)$ is the set of edges adjacent in $G$ to at least one edge in $S$. Whenever $S$ contains two adjacent edges (so $S \cap N(S) \ne \emptyset$) while $N(S) \ne E(G)$, the degree of $S$ is odd (`even - even - 1`), contradicting `T-EUG`. For `pathGraph 5` ($\varepsilon = 4$), $S = \{s(0,1), s(1,2)\}$ has degree $13$ (and `pathGraph 6` has at least three odd-degree vertices of degrees $27, 27, 29$, admitting neither a closed nor an open Eulerian trail), whereas `pathGraph 4` happens to be Eulerian (`edgeSetGraph_pathGraph_four_eulerian`).
   - **Formalized refutation**: `Papers.arxiv_1507_02546.edgeSetGraph_pathGraph_five_odd_degree`, `Papers.arxiv_1507_02546.edgeSetGraph_pathGraph_five_not_eulerian`, `Papers.arxiv_1507_02546.edgeSetGraph_eulerian_refuted`, and `Papers.arxiv_1507_02546.edgeSetGraph_pathGraph_six_not_eulerian`, with standing-hypothesis non-vacuity `Papers.arxiv_1507_02546.edgeSetGraph_pathGraph_five_standing` (`EulerianAndMaxDegree.lean`).
   - **Downstream results not formalized**: None.

### 2. Amended Statement Discrepancies

1. **Proposition 2.13 (`Ppn-3.1(a)`) and Path Maximum-Degree Count (`Edge_Set_Graphs_Sudev.tex:268-273, 289`, `arXiv:1507.02546v1`)**:
   - `Ppn-3.1(a)` claims $\mathfrak{E}(P_n) = 1$ for paths $P_n$. For $n = 3$, both singleton edge sets $\{s(0,1)\}$ and $\{s(1,2)\}$ are minimum connected edge dominating sets, so $\mathfrak{E}(P_3) = 2 \ne 1$ (`cedIndex_pathGraph_three_ne_one`). The claim holds for $n = 2$ and all $n \ge 4$ (`cedIndex_pathGraph_eq_one_iff`).
   - At `Edge_Set_Graphs_Sudev.tex:289`, the paper states that $P_n$ ($n \ge 3$) has three connected edge dominating sets and $\mathscr{G}_{P_n}$ has four maximum-degree vertices. In fact, $P_3$ has three CED sets and $\mathfrak{M}(\mathscr{G}_{P_3}) = 3 \ne 4$ (`maxDegCount_pathGraph_three_ne_four`), $P_n$ ($n \ge 4$) has four CED sets (including $E(P_n)$ itself), and $\mathscr{G}_{P_6}$ has at least five maximum-degree vertices (`five_le_maxDegCount_pathGraph_six`) because $\{s(0,1), s(1,2), s(3,4), s(4,5)\}$ is disconnected yet universal (`ConnectedEdgeDomination.lean`).

2. **Edge Deletion in Remark (`Edge_Set_Graphs_Sudev.tex:246-248`, `arXiv:1507.02546v1`)**:
   - Claims that for every edge $e \in E(G)$, $E(G) \setminus \{e\}$ is a connected edge dominating set and attains $\Delta(\mathscr{G}_G)$. When $e$ disconnects the line graph $L(G)$, this fails: for `pathGraph 4` and $e = s(1, 2)$, $E(P_4) \setminus \{e\}$ is disconnected and has degree $4 < 6 = \Delta(\mathscr{G}_{P_4})$ (`remark_edgeSet_erase_counterexample_pathGraph_four`).
   - Sharp condition and sufficient bridge-free criterion: `isConnectedEdgeDominatingSet_edgeSet_sdiff_iff` and `isConnectedEdgeDominatingSet_edgeSet_sdiff_of_not_isBridge` (`EdgeSetDegrees.lean`).

3. **Regular-Graph Minimum-Degree Exponent (`Edge_Set_Graphs_Sudev.tex:327`, `arXiv:1507.02546v1`)**:
   - Prints $\delta(\mathscr{G}_G) = 2^{\frac{1}{2}r\nu}\!\left(1 - 2^{-\frac{1}{2}(r-1)}\right)$ for an $r$-regular graph on $\nu$ vertices. Since each edge has $d_G(e) = 2(r - 1)$ (not $\frac{1}{2}(r - 1)$), the true value is $2^\varepsilon - 2^{\varepsilon - 2(r-1)}$ where $2\varepsilon = r\nu$ (`edgeSetGraph_minDegree_of_isRegularOfDegree`), verified against $K_4$ ($r = 3, \nu = 4, \delta = 60 \ne 32$ in `regular_minDegree_paper_formula_counterexample`, `EdgeSetDegrees.lean`).

### 3. Proof & Minor Typographical Discrepancies (Sound Statements)

1. **Proof of `Thm-2.8` (`Edge_Set_Graphs_Sudev.tex:220`)**: The intermediate claim that $d_{\mathscr{G}_{P_{k+2}}}(v_{s,i}) \ge d_{G_{A^{(k+1)}}}(v_{s,i})$ for all $s, i$ fails at `P_4` ($\varepsilon = 3$) on $S = \{s(0,1), s(2,3)\}$, where $\deg_{\mathscr{G}_{P_4}}(S) = 4 < 5 = \deg_{G_{A^{(3)}}}(S)$ (`pathGraph_four_pointwise_degree_counterexample`). The statement of `Thm-2.8` itself is nonetheless true for all connected finite graphs with $\varepsilon \ge 2$ and is proved directly via line-graph edge decomposition (`sum_degrees_setGraph_lt_edgeSetGraph`, `DegreeSumBound.lean`).
2. **Parity of $\delta(G_{A^{(n)}})$ (`Edge_Set_Graphs_Sudev.tex:108`)**: Oddness holds for $n \ge 2$ (`setGraph_minDegree_odd`), whereas for $n = 1$, $\delta(G_{A^{(1)}}) = 2^0 - 1 = 0$ is even (`setGraph_minDegree_unit`, `SetGraph.lean`).
3. **Minor typographical glitches**: In `T-DSG1` (`Edge_Set_Graphs_Sudev.tex:99`), $\emptyset \ne J \subseteq \{0, 1, \dots, k\}$ refers to nonempty subsets of the $k$-element subset (`SetGraph.lean`); in `Figure-2` (`Edge_Set_Graphs_Sudev.tex:175`), $\mathscr{G}_{C_4}$ is a typo for $\mathscr{G}_{C_3}$ (`Edge_Set_Graphs_Sudev.tex:180`, cf. `edgeSetGraph_cycleGraph_ne_top_of_four_le`); and `Edge_Set_Graphs_Sudev.tex:210` writes "Theorem 2.3" in place of `Thm-2.7`.

## Source & Attribution

- **Title**: *A Study on Edge-Set Graphs of Certain Graphs*
- **Author(s)**: Johan Kok, N. K. Sudev, K. P. Chithra
- **Copyright**: Copyright © 2015 Johan Kok, N. K. Sudev, K. P. Chithra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.02546 (`arXiv:1507.02546v1`); DOI: https://doi.org/10.5120/ijca2015906385; arXiv math.GM (2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the compiled mathematical content of `Edge_Set_Graphs_Sudev.tex` (`arXiv:1507.02546v1`, up to `\end{document}`, excluding `%`-commented subsections) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1507_02546`.

- All sound definitions, structural theorems, and degree inequalities in compiled Sections 1–2 are formally proved on canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers (`SimpleGraph.lineGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.IsEdgeDominatingSet`, and `Walk.IsEulerian`). (Line 250 `%\section{On Paths, Cycles and Complete Graphs}` is `%`-commented in the TeX source, so results carrying `\label` keys `Ppn-3.1`–`Ppn-3.4` and `T-EUG` compile inside Section 2.)
- Local statement discrepancies that admit direct adjusted formulations (Proposition 2.13 / `Ppn-3.1(a)` at `P_3`, the `E(G) \ {e}` edge-deletion remark at `L246`, and the $r$-regular minimum-degree exponent at `L327`) are accompanied by both concrete counterexamples and proved sharp theorems.
- Four compiled results that do not hold as stated (Proposition 2.15 / `Ppn-3.1(c)`, Proposition 2.16 / `Ppn-3.2(a)`, Proposition 2.17 at `L300`, and Theorem 2.21 at `L357`) are formally refuted under **standard Lean axioms** under all standing and local hypotheses of the paper, paired with standing-hypothesis non-vacuity witnesses. See [Formalization Notes](#formalization-notes) for full mathematical details.
- Section 3 (`Conclusion and Scope for Further Studies`, `Edge_Set_Graphs_Sudev.tex:367`) contains purely informal prose and open directions with no numbered claims to formalize.

## Module Layout

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_1507_02546.lean](Papers/arxiv_1507_02546/) | Root module re-exporting all nine formalization modules |
| [Defs.lean](Papers/arxiv_1507_02546/Defs.lean) | Core definitions (`NonemptySubset`, `setGraph`, `edgeSetGraph`, edge-degrees, `edgeInducedGraph`, `IsConnectedEdgeDominatingSet`, `cedNumber`, `cedIndex`, `maxDegCount`) and foundational APIs |
| [SetGraph.lean](Papers/arxiv_1507_02546/SetGraph.lean) | Section 1 set-graph degree equality (`Thm1.2`), inclusion-exclusion (`T-DSG1`), min/max degree bounds (`T-DSG2`), unique maximum-degree vertex, and parity remarks |
| [EdgeSetDegrees.lean](Papers/arxiv_1507_02546/EdgeSetDegrees.lean) | Section 2 concrete illustrations (`Figure-1`, `Figure-2`), line-graph isomorphism, degree bounds (`Thm-2.6`), star characterization (`Thm-2.7`), CED universal vertices (`Thm-2.9`), edge deletion (`Remark` L246), and singleton/regular degrees (Theorem 2.18 / `Thm-3.3`, Proposition 2.19 / `Ppn-3.4`, repaired L327) |
| [DegreeSumBound.lean](Papers/arxiv_1507_02546/DegreeSumBound.lean) | `Thm-2.8` strict degree-sum inequality (`setGraph G.edgeSet` vs `edgeSetGraph G`) via line-graph edge decomposition, plus the `P_4` pointwise counterexample (`L220`) |
| [ConnectedEdgeDomination.lean](Papers/arxiv_1507_02546/ConnectedEdgeDomination.lean) | Amended Proposition 2.13 (`Ppn-3.1(a)`) on `pathGraph n`, Proposition 2.14 (`Ppn-3.1(b)`) on `cycleGraph n`, and `L289` path counts |
| [CompleteCED.lean](Papers/arxiv_1507_02546/CompleteCED.lean) | Complete-graph CED-number and universal refutation of Proposition 2.15 (`Ppn-3.1(c)`) on `completeGraph (Fin n)` |
| [EulerianAndMaxDegree.lean](Papers/arxiv_1507_02546/EulerianAndMaxDegree.lean) | Maximum-degree characterization in `edgeSetGraph`, Theorem 2.20 (`T-EUG`, `eulerian_iff_forall_even_degree`), and refutation of Theorem 2.21 (`L357`) |
| [CycleMaxDegCount.lean](Papers/arxiv_1507_02546/CycleMaxDegCount.lean) | Exact cycle-graph `maxDegCount` values and universal refutation of Proposition 2.16 (`Ppn-3.2(a)`, `L293`) |
| [CompleteMaxDegCount.lean](Papers/arxiv_1507_02546/CompleteMaxDegCount.lean) | Complete-graph `maxDegCount` values and universal refutation of Proposition 2.17 (`L300`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1507_02546'
lake exe axioms --module 'Papers.arxiv_1507_02546'
```
