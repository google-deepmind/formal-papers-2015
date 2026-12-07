# Interval Edge-Colorings of Composition of Graphs (`arXiv:1508.00158v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Petros A. Petrosyan and Hayk H. Tepanyan**, *"Interval edge-colorings of
composition of graphs"*, `arXiv:1508.00158v1` (`math.CO`, 2015).

## Formalization Notes

The notes below record minor statement-level boundary and normalization notes encountered when
formalizing Petrosyan and Tepanyan, *"Interval edge-colorings of composition of graphs"*,
`arXiv:1508.00158v1` (`Article.tex`).

1. **Palette-origin normalization in Theorem 5 (`Article.tex:450–459`, `arXiv:1508.00158v1`)**:
   - **Source statement**: Section 2 (`Article.tex:252–256`) defines an interval $t$-coloring using
     arbitrary consecutive integers $c_1, \ldots, c_t$ (a generality used directly in Lemma 4,
     `Article.tex:354–361`, and Figure 2, `Article.tex:349–350`, where palettes start at
     $\underline{L} > 1$). Theorem 5 (`Article.tex:450–459`) then states that for any interval
     coloring $\alpha_H$ of $H$ with continuous $L = \mathrm{USE}(V(H), \alpha_H)$ and
     $|V(H)| = n$, one has $w(G[H]) \le w(G) \cdot n + \overline{L}$ and
     $W(G[H]) \ge W(G) \cdot n + \overline{L}$.
   - **Note**: In the proof of Theorem 5 (`Article.tex:494–548`), $\alpha_H$ is implicitly
     normalized to the palette $\{1, \ldots, t_H\}$ ($c_1 = 1$), under which $\overline{L} = t_H$.
     For unnormalized palettes ($c_1 \neq 1$), $\overline{L} = c_1 + t_H - 1$ varies with the shift
     $c_1$, whereas $w(G[H])$ and $W(G[H])$ are shift-invariant graph invariants. (Similarly, inside
     the proof of Lemma 4 at `Article.tex:416` and `435`, the coloring on $[l_1, l_k + n - 1]$ is
     referred to in prose as an interval $(l_k + n - 1)$-coloring rather than an interval
     $(l_k - l_1 + n)$-coloring, though the statement of Lemma 4 itself holds verbatim.)
   - **Counterexample**: On $G = H = K_2$ (`completeGraph (Fin 2)`), where $w(G) = W(G) = 1$,
     $n = 2$, and $G[H] \cong K_4$ satisfies $w(K_4) = 3$ and $W(K_4) = 4$:
     - coloring the edge of $H$ with $\{5\}$ gives an interval $1$-coloring with continuous
       $L = (5, 5)$ and $\overline{L} = 5$, whereas $W(G) \cdot 2 + \overline{L} = 7 > 4 = W(K_4)$;
     - coloring the edge of $H$ with $\{0\}$ gives an interval $1$-coloring with continuous
       $L = (0, 0)$ and $\overline{L} = 0$, whereas $w(G) \cdot 2 + \overline{L} = 2 < 3 = w(K_4)$.
     Both counterexamples are formalized in
     `Papers.arxiv_1508_00158.not_bounds_seqMax_of_shifted_palette`
     (`Papers/arxiv_1508_00158/Composition.lean`).
   - **Formalized statements**: Both sharp formulations are proved in
     `Papers/arxiv_1508_00158/Composition.lean`:
     `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_isNormalized` establishes the
     verbatim $\overline{L}$ bounds for $1$-normalized interval colorings $\alpha_H$, and
     `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_no_isolated` establishes the
     shift-invariant $t_H$ bounds for arbitrary interval $t_H$-colorings on graphs $H$ without
     isolated vertices.

2. **Positive regularity degree in Theorem 1 (`Article.tex:266–271`, `arXiv:1508.00158v1`)**:
   - **Source statement**: The second sentence of Theorem 1 states that if $G$ is a regular graph,
     then $G \in \mathfrak{N}$ if and only if $\chi'(G) = \Delta(G)$.
   - **Note**: By definition (`Article.tex:256–258`), $G \in \mathfrak{N}$ requires an interval
     $t$-coloring for some *positive* integer $t \ge 1$ in which all $t$ colors are used on $E(G)$.
     For an edgeless $0$-regular graph such as $\overline{K_n}$ (studied in Corollary 7,
     `Article.tex:573–578`), every vertex has degree $0$ and
     $\chi'(\overline{K_n}) = 0 = \Delta(\overline{K_n})$, yet $\overline{K_n} \notin \mathfrak{N}$
     because $E(\overline{K_n}) = \emptyset$.
   - **Counterexample**: Certified on $\overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`) by
     `SimpleGraph.chromaticNumber_lineGraph_eq_maxDegree_bot_fin_two` and
     `SimpleGraph.not_isIntervalColorable_bot_fin_two`
     (`PaperLib/Combinatorics/IntervalEdgeColoring/Basic.lean`).
   - **Formalized statement**: Proved for nonempty finite $r$-regular graphs with $0 < r$ in
     `SimpleGraph.IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree`
     (`PaperLib/Combinatorics/IntervalEdgeColoring/Basic.lean`).

3. **Order bound $|V(T)| \ge 2$ in Theorem 12 (`Article.tex:710–713`, `arXiv:1508.00158v1`)**:
   - **Source statement**: Section 4 (Theorem 12, `Article.tex:710–713`) states *"If $T$ is a tree,
     then it has an interval coloring $\alpha$ such that $\mathrm{USE}(V(T), \alpha)$ is
     continuous"*; the first line of the proof (`Article.tex:715`) explicitly specifies
     $|V(T)| = n$ with $n \ge 2$.
   - **Note**: The single-vertex tree $K_1$ has empty edge set and therefore admits no interval
     $t$-coloring with $t \ge 1$.
   - **Counterexample**: Certified on `⊥ : SimpleGraph (Fin 1)` by
     `Papers.arxiv_1508_00158.isTree_bot_fin_one` and
     `Papers.arxiv_1508_00158.not_isIntervalColorable_tree_fin_one`
     (`Papers/arxiv_1508_00158/Trees.lean`).
   - **Formalized statements**: The tree continuous-$\mathrm{USE}$ theorems
     `Papers.arxiv_1508_00158.IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use` and
     `Papers.arxiv_1508_00158.IsTree.exists_isIntervalEdgeColoring_continuous_use`
     (`Papers/arxiv_1508_00158/Trees.lean`) include `[Nontrivial V]` ($|V(T)| \ge 2$), while
     Corollary 13 (`Article.tex:793–796`,
     `Papers.arxiv_1508_00158.IsIntervalColorable.lexProd_of_isTree` in
     `Papers/arxiv_1508_00158/Applications.lean`) holds unconditionally for all finite trees $T$,
     including $K_1$.

## Source & Attribution

- **Title**: Interval edge-colorings of composition of graphs
- **Authors**: Petros A. Petrosyan and Hayk H. Tepanyan
- **Copyright**: Copyright © 2015 Petros A. Petrosyan and Hayk H. Tepanyan (retained under the
  source license)
- **Source**: https://arxiv.org/abs/1508.00158v1 (formalized version: `arXiv:1508.00158v1`,
  submitted August 1, 2015)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1508_00158/` and the
  companion documentation `README.md` (including `## Formalization Notes`) constitute an
  AI-generated formalization adapted from `arXiv:1508.00158v1` by translating its mathematical
  definitions, statements, examples, and proofs into Lean 4. No endorsement by, or affiliation with,
  the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, auxiliary theorem, lemma, main theorem, corollary, figure example,
and concluding-remark obstruction in `arXiv:1508.00158v1` is proved unconditionally in Lean under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no
additional axioms:

1. **Interval edge-colorings, spectral edges, and auxiliary theorems (Section 2)**:
   - Incident color spectra $S(v, \alpha)$, extrema $\underline{S}(v, \alpha)$ and
     $\overline{S}(v, \alpha)$, interval $t$-colorings, the interval-colorable class $\mathfrak{N}$,
     extremal palette spans $w(G)$ and $W(G)$, and the Asratian–Kamalian theorem (Theorem 1).
   - Ordered and continuous sequences of nonnegative integers, lower and upper spectral edges
     $\mathrm{LSE}(V', \alpha)$ and $\mathrm{USE}(V', \alpha)$, Kamalian's characterization of
     interval colorings of complete bipartite graphs $K_{m,n}$ (Theorem 2), Kőnig's edge-coloring
     theorem for bipartite graphs (Theorem 3), and the prescribed continuous lower spectral edge
     construction on $K_{n,n}$ (Lemma 4).
2. **Main composition theorem and regular/edgeless corollaries (Section 3)**:
   - Interval colorability and extremal span bounds for the lexicographic product (composition)
     $G[H]$ (`SimpleGraph.lexProd`) whenever $G \in \mathfrak{N}$ and $H$ admits an interval
     coloring whose global upper spectral edge $\mathrm{USE}(V(H), \alpha_H)$ is continuous
     (Theorem 5), together with Corollary 6 ($r$-regular $H \in \mathfrak{N}$), Corollary 7
     (edgeless $\overline{K_n}$), and explicit realizations of Figures 1, 2, and 3.
3. **Applications to structured graph families and trees (Section 4)**:
   - Interval colorability and span bounds for $G[K_{m,n}]$ (Theorem 8), Petrosyan's
     paired-spectrum $(3n - 2)$-coloring of $K_{2n}$ (Theorem 9), $G[K_{2n}]$ (Theorem 10), and
     $G[C_{2n}]$ for $n \ge 2$ (Theorem 11).
   - Leaf-peeling construction of normalized interval colorings with continuous upper spectral edge
     for every finite nontrivial tree (Theorem 12) and unconditional interval colorability of $G[T]$
     for every finite tree $T$ (Corollary 13).
4. **Complete tripartite obstruction (Section 5, Concluding Remarks)**:
   - Interval colorability of $K_{1,1,2n}$ for all $n \ge 1$, existence of a continuous-$\mathrm{USE}$
     interval coloring at $n = 1$ ($K_{1,1,2}$), and non-continuity of
     $\mathrm{USE}(V(K_{1,1,2n}), \alpha)$ for every interval coloring $\alpha$ whenever $n \ge 2$.

Statement-level boundary notes (palette-origin normalization in Theorem 5, positive regularity
degree in Theorem 1, and $|V(T)| \ge 2$ in Theorem 12) together with their compiling
counterexamples are documented in `## Formalization Notes`.

## Module Mapping

| Source section (`Article.tex`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Section 2 (Theorem 1) | `PaperLib/Combinatorics/IntervalEdgeColoring/Basic.lean` | `SimpleGraph.IsIntervalEdgeColoring`, `SimpleGraph.IsIntervalColorable`, `SimpleGraph.minIntervalColors`, `SimpleGraph.maxIntervalColors`, `SimpleGraph.IsIntervalColorable.chromaticNumber_lineGraph_eq_maxDegree`, `SimpleGraph.IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree` |
| Section 2 (Theorem 2, Lemma 4) | `PaperLib/Combinatorics/IntervalEdgeColoring/CompleteBipartite.lean` | `List.IsContinuousSeq`, `SimpleGraph.EdgeLabeling.lowerSpectralEdge`, `SimpleGraph.EdgeLabeling.upperSpectralEdge`, `SimpleGraph.exists_isIntervalEdgeColoring_completeBipartiteGraph_lse_eq`, `SimpleGraph.minIntervalColors_completeBipartiteGraph`, `SimpleGraph.maxIntervalColors_completeBipartiteGraph`, `SimpleGraph.exists_isIntervalEdgeColoring_completeBipartiteGraph_of_bounds` |
| Section 2 (Theorem 3) | `PaperLib/Combinatorics/EdgeColoring/KernelListColoring.lean` | `SimpleGraph.IsBipartite.chromaticNumber_lineGraph_eq_maxDegree` |
| Section 3 (Theorem 5, Corollary 6, Corollary 7, Figures 1–3) | `Papers/arxiv_1508_00158/Composition.lean` | `Papers.arxiv_1508_00158.exists_isNormalizedIntervalEdgeColoring_lexProd`, `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_isNormalized`, `Papers.arxiv_1508_00158.lexProd_intervalColorable_and_bounds_of_no_isolated`, `Papers.arxiv_1508_00158.lexProd_regular_intervalColorable_and_bounds`, `Papers.arxiv_1508_00158.lexProd_compl_completeGraph_intervalColorable_and_bounds` |
| Section 4 (Theorem 9) | `PaperLib/Combinatorics/IntervalEdgeColoring/CompleteEven.lean` | `SimpleGraph.exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even`, `SimpleGraph.exists_isNormalizedIntervalEdgeColoring_completeGraph_even` |
| Section 4 (Theorem 12) | `Papers/arxiv_1508_00158/Trees.lean` | `Papers.arxiv_1508_00158.IsTree.exists_isNormalizedIntervalEdgeColoring_continuous_use`, `Papers.arxiv_1508_00158.IsTree.exists_isIntervalEdgeColoring_continuous_use` |
| Section 4 (Theorem 8, Theorem 10, Theorem 11, Corollary 13) | `Papers/arxiv_1508_00158/Applications.lean` | `Papers.arxiv_1508_00158.lexProd_completeBipartiteGraph_intervalColorable_and_bounds`, `Papers.arxiv_1508_00158.lexProd_completeGraph_even_intervalColorable_and_bounds`, `Papers.arxiv_1508_00158.lexProd_cycleGraph_even_intervalColorable_and_bounds`, `Papers.arxiv_1508_00158.IsIntervalColorable.lexProd_of_isTree` |
| Section 5 (Concluding Remarks, $K_{1,1,2n}$) | `Papers/arxiv_1508_00158/Tripartite.lean` | `Papers.arxiv_1508_00158.completeTripartiteGraph`, `Papers.arxiv_1508_00158.isIntervalColorable_completeTripartiteGraph_one_one_two_mul`, `Papers.arxiv_1508_00158.not_isContinuousSeq_upperSpectralEdge_completeTripartiteGraph_one_one_two_mul` |
