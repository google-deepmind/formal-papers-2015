# Sharp Upper and Lower Bounds for the Spectral Radius of a Nonnegative Irreducible Matrix (`arXiv:1507.07059v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`) formalization of Lihua You, Yujie Shu, and Pingzhi Yuan, *Sharp upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and its applications* (`arXiv:1507.07059v1`, `main.tex`).

## Formalization Notes

The inequalities and main equality characterizations of Lihua You, Yujie Shu, and Pingzhi Yuan,
*Sharp upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and its
applications* (`arXiv:1507.07059v1`, `main.tex`), hold as stated.
Formalizing the bipartite equality cases in Lean 4 surfaced three interconnected boundary notes in
the auxiliary `l > 1` / `l < 1` remarks of Section 2 and Subsection 3.2 (and resolved Question 3.6
posed in Subsection 3.2):

1. **Theorem 2.2 (`main.tex` line 340) — bipartition-order dependence of `l > 1` vs. `l < 1`.**
   Condition (ii) of Theorem 2.2 characterizes equality in `(2.1)` on a bipartite block-partitioned
   matrix `B = A + diag(t)` of the form `(2.2)` via a positive parameter `l > 0` satisfying
   `t_i + l s_i / r_i = t_j + s_j / (l r_j)` for `i ∈ U` and `j ∈ W`, followed by the remark:
   *"In fact, `l > 1` when the left equality holds and `l < 1` when the right equality holds."*
   Whenever condition (ii) holds (with any `l > 0`), `f(i, j)` is constant across all pairs `(i, j)`
   with `a_{ij} ≠ 0`, so **both** the left equality and the right equality in `(2.1)` hold
   simultaneously; meanwhile, for a fixed block partition `(U, W)`, the parameter `l > 0` is
   uniquely determined, whereas reversing the block order `(U, W) ↦ (W, U)` maps `l ↦ l⁻¹`.
   - **Counterexample on genuine carriers
     (`Papers.arxiv_1507_07059.bipartite_shift_counterexample_fixed_partition` in
     `Papers/arxiv_1507_07059/Examples.lean`)**: Let `A = A(K_{1,2})` (`starAdjFin3` on `Fin 3`,
     irreducible with zero diagonal) and `t = (4, 0, 0)` (`starShiftVecFin3 ≥ 0`). Condition (i)
     fails (`5 ≠ 2`), both the left and right equalities in `(2.1)` hold simultaneously, and on
     the fixed partition `U = {0}` (`k = 1`), `W = {1, 2}` of `(2.2)` the unique parameter is
     `l = √6 - 2 ∈ (0, 1)` (so `l > 1` fails on `(U, W)` even though the left equality holds;
     symmetrically, on `(W, U)` the unique parameter is `(√6 + 2) / 2 > 1`, so `l < 1` fails on
     `(W, U)` even though the right equality holds).
   - **Amended statement (`Papers.arxiv_1507_07059.realSpectralRadius_eq_max_diagShiftPairBound_iff`
     in `Papers/arxiv_1507_07059/MatrixUpperEquality.lean`, and
     `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_diagShiftPairBound_iff` and
     `Papers.arxiv_1507_07059.exists_hasBipartiteDiagBalance_lt_one_and_gt_one` in
     `Papers/arxiv_1507_07059/MatrixEquality.lean`)**: Condition (ii) with `l > 0` characterizes
     both equalities cleanly; when `l ≠ 1`, one ordering of the bipartition realizes `0 < l₁ < 1`
     and the reversed ordering realizes `1 < l₂`.

2. **Corollary 2.3 (eq. `(2.17)`, `main.tex` lines 633–650) and comparison with Proposition 2.4
   (eq. `(2.18)`, `main.tex` lines 653–668) — collapse of condition (ii) to `l = 1` when
   `t_i = r_i`.**
   Corollary 2.3 specializes Theorem 2.2 to `t_i = r_i` and repeats condition (ii) together with
   *"In fact, `l > 1` when the left equality holds and `l < 1` when the right equality holds"*,
   and lines 665–668 state that the equality condition `r_i + s_i / r_i = const` of Proposition 2.4
   (Hong and You, *Appl. Math. Comput.* 239 (2014), Theorem 2.4) is incomplete. However, when
   `t_i = r_i` on any nonnegative irreducible matrix `A` with `U, W` bipartite, `s_i / r_i` on `U`
   lies in `[min_W r, max_W r]` and `s_j / r_j` on `W` lies in `[min_U r, max_U r]`. Comparing
   `max_U r` with `min_W r` gives `(l - 1)(max_U r + l min_W r) ≤ 0`, hence `l ≤ 1`, and
   symmetrically `(1 - l)(min_U r + l max_W r) ≤ 0`, hence `1 ≤ l`, forcing `l = 1`
   unconditionally.
   - **Disproof and witness (`Papers.arxiv_1507_07059.eq_one_of_hasBipartiteDiagBalance_rowSum`
     in `Papers/arxiv_1507_07059/MatrixEquality.lean` and
     `Papers.arxiv_1507_07059.no_rowSum_bipartite_scale_ne_one` in
     `Papers/arxiv_1507_07059/Examples.lean`)**: No nonnegative irreducible matrix `A` with zero
     diagonal admits `l < 1` or `l > 1` in condition (ii) of Corollary 2.3; on `A(K_{1,2})` both
     equalities in `(2.17)` hold with unique parameter `l = 1`.
   - **Amended statement (`Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSumShiftPairBound_iff`,
     `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSumShiftPairBound_iff`,
     `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_rowSumShiftPairBound_iff_or_bipartite`,
     `Papers.arxiv_1507_07059.realSpectralRadius_eq_min_rowSumShiftPairBound_iff_or_bipartite`,
     and `Papers.arxiv_1507_07059.realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff` in
     `Papers/arxiv_1507_07059/MatrixEquality.lean`)**: Both Corollary 2.3 and Proposition 2.4 attain
     equality if and only if `r_i + s_i / r_i` is constant across all vertices.

3. **Theorem 3.4 (eq. `(3.2)`, `main.tex` lines 744–756), Proposition 3.5 (lines 778–782), and
   Question 3.6 (lines 791–794) — collapse of condition (3) to semi-regularity with `l = 1`.**
   Applying Theorem 2.2 to `Q(G) = diag(G) + A(G)` (`t_i = r_i = d_i`), Theorem 3.4 lists condition
   (3) with *"In fact, `l > 1` when the left equality holds and `l < 1` when the right equality
   holds."* By Item 2, any `l > 0` in condition (3) on a bipartition `(U, W)` of a connected simple
   graph `G` must satisfy `l = 1`, reducing condition (3) to `d_i + m_i = const` and hence (by
   Das's Lemma 3.3) to `G` being regular or semi-regular bipartite. This confirms Proposition 3.5
   (Maden, Das, and Çevik, *Appl. Math. Comput.* 219 (2013), Theorem 6) and resolves Question 3.6
   (lines 791–794) in the affirmative when `(U, W)` is a bipartition of `G` (whereas for an
   arbitrary non-bipartition vertex split `(U, W)` of a connected bipartite graph, `P_4` with
   `U = {0, 3}`, `W = {1, 2}`, and `l = (1 + √13) / 4` shows semi-regularity need not hold).
   - **Disproof and witnesses (`Papers.arxiv_1507_07059.no_graph_signlessLap_bipartite_scale_ne_one`
     and `Papers.arxiv_1507_07059.pathFin4_arbitrary_split_counterexample` in
     `Papers/arxiv_1507_07059/Examples.lean`, and
     `Papers.arxiv_1507_07059.Graph.isSemiRegularBipartite_iff_exists_bipartite_scale` in
     `Papers/arxiv_1507_07059/GraphSignlessLaplacian.lean`)**: Every connected bipartite scaling
     witness on `Q(G)` forces `l = 1`, and `K_{1,2}` (`starFin3`) attains both equalities in `(3.2)`
     with `l = 1`.

## Source & Attribution

- **Title**: Sharp upper and lower bounds for the spectral radius of a nonnegative irreducible matrix and its applications
- **Authors**: Lihua You, Yujie Shu, Pingzhi Yuan
- **Copyright**: Copyright © 2015 Lihua You, Yujie Shu, Pingzhi Yuan (retained under the source license)
- **Source**: https://arxiv.org/abs/1507.07059 (`arXiv:1507.07059v1`, math.CO, 2015-07-24)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind, to the extent permitted under Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all `.lean` modules under `Papers/arxiv_1507_07059/` and `Papers/arxiv_1507_07059.lean`) and accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and mechanizing its mathematical definitions, theorems, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- **Axioms**: Every declaration in `Papers.arxiv_1507_07059` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `megatheorem`s, **zero** open-conjecture hypotheses, **zero** custom axioms, and **zero** `sorry`s.
- **Scope**: Formalizes all theorems, lemmas, propositions, corollaries, remarks, and the open question of Sections 2, 3, and 4 (Lemma 2.1, Theorem 2.2, Corollary 2.3, Proposition 2.4, Theorem 3.1, Lemma 3.3, Theorem 3.4, Proposition 3.5, Question 3.6, Theorem 3.7, Theorem 3.9, Theorem 4.1, Theorem 4.2 with Remark 4.3, Theorem 4.4, and Theorem 4.5), using canonical `Matrix`, `SimpleGraph`, and `Digraph` carriers inside `namespace Papers.arxiv_1507_07059`.
- **Umbrella module**: [`Papers/arxiv_1507_07059.lean`](Papers/arxiv_1507_07059/) (`Papers.arxiv_1507_07059`).

| Module | Source section (`main.tex`) | Key Lean declarations (`Papers.arxiv_1507_07059`) |
|:--- |:--- |:--- |
| [`MatrixDefs.lean`](Papers/arxiv_1507_07059/MatrixDefs.lean) | Section 2 defs & Lemma 2.1 | `secondRowSum`, `diagShiftPairBound`, `HasBipartiteSupport`, `HasBipartiteDiagBalance`, `min_rowSum_le_realSpectralRadius`, `realSpectralRadius_le_max_rowSum`, `realSpectralRadius_eq_max_rowSum_iff`, `realSpectralRadius_eq_min_rowSum_iff` |
| [`MatrixBounds.lean`](Papers/arxiv_1507_07059/MatrixBounds.lean) | Section 2 (Theorem 2.2, eq. `(2.1)`) | `min_diagShiftPairBound_le_realSpectralRadius`, `realSpectralRadius_le_max_diagShiftPairBound`, `diagShiftPairBound_mem_Icc`, `exists_realSpectralRadius_eq_of_const_shift`, `exists_realSpectralRadius_eq_of_hasBipartiteDiagBalance` |
| [`MatrixUpperEquality.lean`](Papers/arxiv_1507_07059/MatrixUpperEquality.lean) | Section 2 (Theorem 2.2 upper equality) | `exists_two_step_exit_of_isIrreducible`, `realSpectralRadius_eq_max_diagShiftPairBound_iff` |
| [`MatrixEquality.lean`](Papers/arxiv_1507_07059/MatrixEquality.lean) | Section 2 (Theorem 2.2, Corollary 2.3, Proposition 2.4) | `realSpectralRadius_eq_min_diagShiftPairBound_iff`, `exists_hasBipartiteDiagBalance_lt_one_and_gt_one`, `eq_one_of_hasBipartiteDiagBalance_rowSum`, `realSpectralRadius_eq_max_rowSumShiftPairBound_iff`, `realSpectralRadius_eq_max_all_rowSumShiftPairBound_iff` |
| [`GraphAdjacency.lean`](Papers/arxiv_1507_07059/GraphAdjacency.lean) | Section 3.1 (Theorem 3.1) | `Graph.secondDistDegree`, `Graph.distSpectralRadius`, `Graph.signlessLapPairBound`, `Graph.distPairBound`, `Graph.distSignlessLapPairBound`, `Graph.adjSpectralRadius_eq_max_sqrt_neighborAvgDegree_iff` |
| [`GraphSignlessLaplacian.lean`](Papers/arxiv_1507_07059/GraphSignlessLaplacian.lean) | Section 3.2 (Lemma 3.3, Theorem 3.4, Proposition 3.5, Question 3.6) | `Graph.degree_add_neighborAvgDegree_const_iff`, `Graph.signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff`, `Graph.signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_three_cases`, `Graph.isSemiRegularBipartite_iff_exists_bipartite_scale` |
| [`GraphDistance.lean`](Papers/arxiv_1507_07059/GraphDistance.lean) | Sections 3.3–3.4 (Theorem 3.7, Theorem 3.9) | `Graph.distSpectralRadius_eq_max_all_distPairBound_iff`, `Graph.distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff` |
| [`DigraphDefs.lean`](Papers/arxiv_1507_07059/DigraphDefs.lean) | Section 4 defs & matrix bridges | `DirectedGraph.outNeighborAvgDegree`, `DirectedGraph.transmission`, `DirectedGraph.secondDistOutDegree`, `DirectedGraph.signlessLapMatrix`, `DirectedGraph.distanceMatrix`, `DirectedGraph.distSignlessLapMatrix` |
| [`DigraphAdjacency.lean`](Papers/arxiv_1507_07059/DigraphAdjacency.lean) | Sections 4.1–4.2 (Theorem 4.1, Theorem 4.2 & Remark 4.3) | `DirectedGraph.adjSpectralRadius_eq_max_sqrt_outNeighborAvgDegree_iff`, `DirectedGraph.signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff`, `DirectedGraph.signlessLapSpectralRadius_eq_max_signlessLapPairBound_iff_or_bipartite` |
| [`DigraphDistance.lean`](Papers/arxiv_1507_07059/DigraphDistance.lean) | Sections 4.3–4.4 (Theorem 4.4, Theorem 4.5) | `DirectedGraph.distSpectralRadius_eq_max_all_distPairBound_iff`, `DirectedGraph.distSignlessLapSpectralRadius_eq_max_all_distSignlessLapPairBound_iff` |
| [`Examples.lean`](Papers/arxiv_1507_07059/Examples.lean) | Sections 2–4 witnesses & formalization notes disproofs | `bipartite_shift_counterexample_fixed_partition`, `no_rowSum_bipartite_scale_ne_one`, `no_graph_signlessLap_bipartite_scale_ne_one`, `pathFin4_arbitrary_split_counterexample`, `cycleFin3_all_equalities_hold` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1507_07059
lake exe axioms --module Papers.arxiv_1507_07059
```
