# Quantum Lower Bound for Graph Collision Implies Lower Bound for Triangle Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaspars Balodis and Jānis Iraids, *"Quantum Lower Bound for Graph
Collision Implies Lower Bound for Triangle Detection"* (`arXiv:1507.03885`), verified completely
and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum Lower Bound for Graph Collision Implies Lower Bound for Triangle Detection*
- **Author(s)**: Kaspars Balodis, Jānis Iraids
- **Copyright**: Copyright © 2015 Kaspars Balodis, Jānis Iraids (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1507.03885 (`arXiv:1507.03885v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

Every compiled definition, intermediate reduction lemma, theorem, and corollary of
`arXiv:1507.03885` (`gc_triangle.tex`) is proved in full under standard Lean axioms in the
controlled phase-oracle quantum query model (`Cslib.Quantum.State`, `Cslib.Quantum.run`), including
a complete proof of the cited external composition theorem of Reichardt (2011, Theorem 1.5) via
strong semidefinite programming duality for the Høyer–Lee–Špalek negative-weight adversary bound
$\mathrm{ADV}^{\pm}(f)$, an alternating-reflection Cesàro-averaging quantum query algorithm proving
$Q_2(f) = \Theta(\mathrm{ADV}^{\pm}(f))$, and exact adversary composition
$\mathrm{ADV}^{\pm}(f \bullet g) = \mathrm{ADV}^{\pm}(f)\,\mathrm{ADV}^{\pm}(g)$.

### Shared `PaperLib` modules

* `PaperLib.Computability.QueryComplexity.QuantumComplexity` — bounded-error quantum query
  complexity $Q_\varepsilon(f)$ and $Q_2(f) = Q_{1/3}(f)$, attainment, zero-overhead literal
  projection reductions $Q_\varepsilon(h \circ \sigma) \le Q_\varepsilon(h)$, the negative-weight
  adversary lower bound $\mathrm{ADV}^{\pm}(f) \le 36\,Q_2(f)$, and the disjunction lower bound
  $\sqrt{N} \le 4\,Q_2(\mathrm{OR}_N)$.
* `PaperLib.Computability.QueryComplexity.AdversaryDuality` — strong semidefinite programming
  duality for $\mathrm{ADV}^{\pm}(P, f)$ and Reichardt's reflection upper bound
  $Q_2(f) \le 3\,\mathrm{ADV}^{\pm}(f)$, establishing $Q_2(f) = \Theta(\mathrm{ADV}^{\pm}(f))$.
* `PaperLib.Computability.QueryComplexity.QuantumComposition` — exact adversary multiplicativity
  $\mathrm{ADV}^{\pm}(f \bullet g) = \mathrm{ADV}^{\pm}(f)\,\mathrm{ADV}^{\pm}(g)$ and Reichardt's
  composition theorem $\frac{1}{324}\,Q_2(f)\,Q_2(g) \le Q_2(f \bullet g) \le 3888\,Q_2(f)\,Q_2(g)$.

### Paper modules (`namespace Papers.arxiv_1507_03885`)

* `Papers/arxiv_1507_03885.lean` — top-level re-export umbrella.
* `Papers/arxiv_1507_03885/Main.lean`:
  * **Definition 1** (`gc_triangle.tex:46-49`): `HasTriangle`, `simpleGraphEquivBitString`,
    `triangleProblem`, `triangleQueryComplexity`, exact query-count equivalence with the symmetric
    irreflexive $n \times n$ ordered-pair adjacency-matrix black box
    (`isTriangleAdjMatrixComputable_iff`, `triangleAdjMatrixQueryComplexity_eq`), and vertex-count
    monotonicity (`triangleQueryComplexity_mono`).
  * **Definition 2** (`gc_triangle.tex:55-61`): `IsMarked`, `HasGraphCollision`, `graphCollision`,
    `graphCollisionQueryComplexity`, and attainment (`exists_graph_eq_graphCollisionQueryComplexity`).
  * **Reduction construction** (`gc_triangle.tex:88-202`, Fig. 1 `gc_triangle.tex:102-193`):
    collision equivalence and triangle-freeness of the bipartite double cover $G_2$
    (`hasGraphCollision_bipartiteDoubleCover_iff`, `cliqueFree_three_bipartiteDoubleCover`), the
    $3n$-vertex graph $G'$ (`reductionGraph`), classification of all triangles in $G'$
    (`triangle_vertices_in_reductionGraph`, `adj_triple_reductionGraph_iff`,
    `hasTriangle_reductionGraph_iff`), the literal projection simulation
    (`triangleProblem_comp_reductionProjection`,
    `boundedQueryComplexity_or_compose_graphCollision_le`), and the 5-vertex Figure 1 example
    (`figure1Graph`, `figure1_properties`).
  * **Theorem 2** (`gc_triangle.tex:204-210`; Reichardt 2011, Theorem 1.5):
    `reichardt_composition`.
  * **Theorem 1** (`gc_triangle.tex:84-86`): `theorem_1`
    ($\frac{1}{1296}\,t\sqrt{n} \le Q_2(\mathrm{TRIANGLE}_{3n})$ whenever
    $Q_2(\mathrm{GRAPH\text{-}COLLISION}_G) = t$), `theorem_1_of_ge` (for all $N \ge 3n$),
    `theorem_1_omega`, and non-degenerate complete-graph witness and baseline search lower bounds
    (`sqrt_sub_one_le_four_mul_graphCollision_top`, `theorem_1_nonvacuity`).
  * **Corollary 1** (`gc_triangle.tex:217-219`): `corollary_1`
    ($\sqrt{n} = o(Q_2(\mathrm{GRAPH\text{-}COLLISION}_n)) \implies
    n = o(Q_2(\mathrm{TRIANGLE}_n))$) and `corollary_1_not_isBigO`
    ($Q_2(\mathrm{GRAPH\text{-}COLLISION}_n) \ne O(\sqrt{n}) \implies
    Q_2(\mathrm{TRIANGLE}_n) \ne O(n)$).

## Formalization Notes

No mathematical discrepancies were encountered in the compiled statements or proofs of
`arXiv:1507.03885`. Both $Q(f)$ (`gc_triangle.tex:43`) and $Q_2(f)$ (`gc_triangle.tex:218`) denote
standard two-sided bounded-error quantum query complexity with error probability at most $1/3$.
For Corollary 1, monotonicity of $Q_2(\mathrm{TRIANGLE}_N)$ under isolated-vertex padding extends
the $3n$-vertex lower bound of Theorem 1 to all graph sizes $N \to \infty$.
