# A Study on the Primitive Holes of Certain Graphs (`arXiv:1503.04526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Johan Kok** and **N. K. Sudev**, *A study on the Primitive Holes of Certain Graphs* (indexed on arXiv as *The Primitive Hole Number of Certain Graphs*, `arXiv:1503.04526v1`, 2015).

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing Johan Kok and
N. K. Sudev, *A study on the Primitive Holes of Certain Graphs* (`arXiv:1503.04526v1`, `main.tex`).
Every item below respects the paper's standing assumption (`main.tex`, line 53: all graphs are
simple, connected, and finite) and pairs a compiling Lean 4 counterexample on canonical carriers
with a sharp amended statement.

---

### 1. Section 2, Lemma 2.5 (`arXiv:1503.04526v1`, `main.tex`, lines 107–112)

- **Source statement**: *"For any simple connected graph $G$ we have that, $h(G) \le |E(G)|$."*
- **Note**: The proof notes that any two distinct triangles share at most one edge and
  infers that a graph with $t$ triangles must have at least $2t + 1$ edges. While adding a second
  triangle to a single triangle requires at least two new edges ($5$ edges for $2$ triangles),
  adding the sixth edge of $K_4$ creates two additional triangles simultaneously ($4$ triangles on
  $6 < 2 \cdot 4 + 1$ edges). On larger dense connected graphs, $h(G)$ exceeds $|E(G)|$: for the
  complete graph $K_6$, $|E(K_6)| = \binom{6}{2} = 15$ whereas $h(K_6) = \binom{6}{3} = 20$.
- **Lean counterexample**:
  `Papers.arxiv_1503_04526.completeGraph_six_connected_and_not_primitiveHoleNum_le_edges`
  (`Papers/arxiv_1503_04526/PrimitiveHole.lean`), verifying `(completeGraph (Fin 6)).Connected` and
  `¬ (primitiveHoleNum (completeGraph (Fin 6)) ≤ #((completeGraph (Fin 6)).edgeFinset))`
  (`primitiveHoleNum_completeGraph_six : ... = 20`, `card_edgeFinset_completeGraph_six : ... = 15`).
- **Amended statements**: Double counting triangle-edge incidences yields $3 h(G) = \sum_{uv \in E(G)} |N(u) \cap N(v)|$, so $h(G) \le |E(G)|$ holds whenever every adjacent pair has at most $3$ common neighbors (`primitiveHoleNum_le_card_edgeSet_of_commonNeighbors_le_three` and `primitiveHoleNum_le_card_edgeFinset_of_commonNeighbors_le_three`), in particular whenever $\Delta(G) \le 4$ (`primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four`) or $|V(G)| \le 5$ (`primitiveHoleNum_le_card_edgeFinset_of_card_le_five`, sharp at $5$), and $3 h(G) \le |E(G)|$ holds when triangles are pairwise edge-disjoint (`three_mul_primitiveHoleNum_le_card_edgeFinset_of_edgeDisjointTriangles`).

---

### 2. Section 3, Theorem 3.3 (`arXiv:1503.04526v1`, `main.tex`, lines 222–240)

- **Source statement**: *"Let $J^\ast_n(1)$ be the underlying graph of a finite Jaco Graph $J_n(1)$ with Jaconian vertex $v_i$, where $n$ is a positive integer greater than or equal to $4$. Then, $h(J^\ast_{n+1}(1)) = h(J^\ast_n(1)) + \sum_{j=1}^{(n-i)-1} (n-i) - j$."*
- **Note**: The abstract (`main.tex`, line 43), the definition of the Hope subgraph (`main.tex`, line 218), and the opening sentence of the proof (`main.tex`, line 226) all specify that $v_i$ is the **prime** (smallest-index) Jaconian vertex of $J_n(1)$, whereas the theorem sentence on line 223 omits the word *"prime"*. When $J_n(1)$ has multiple Jaconian vertices, choosing a non-prime Jaconian vertex changes $n - i$: on the finite connected graph $J_4^\ast(1)$ ($n = 4$), vertex degrees are $(1, 2, 2, 1)$, so $v_3$ is a Jaconian vertex ($\mathbb{J}_4(1) = \{v_2, v_3\}$), yet $h(J_5^\ast(1)) = 1$ while $h(J_4^\ast(1)) + \sum_{j=1}^{(4-3)-1} ((4-3) - j) = 0 + 0 = 0$.
- **Lean counterexample**:
  `Papers.arxiv_1503_04526.jacoGraph_four_nonprime_jaconian_counterexample`
  (`Papers/arxiv_1503_04526/JacoGraph.lean`).
- **Formalized statement**: Restoring the prime-Jaconian hypothesis (`IsPrimeJaconianVertex n v`, matching lines 43, 218, and 226), the recurrence holds for all $n \ge 4$ (`Papers.arxiv_1503_04526.primitiveHoleNum_jacoGraph_succ`, and more generally for all $n \ge 2$ in `Papers.arxiv_1503_04526.primitiveHoleNum_jacoGraph_succ_of_two_le`).

---

### 3. Section 4, Introductory Cycle Remark (`arXiv:1503.04526v1`, `main.tex`, line 250)

- **Source statement**: *"We can also note that the primitive degree of any vertex of a path $P_n$ and primitive degree of any vertex of a cycle $C_n;~n\ge 3$ is $0$."*
- **Note**: For $n = 3$, the cycle $C_3$ is isomorphic to $K_3$ and is itself a primitive hole, so every vertex of $C_3$ has primitive degree $1$ rather than $0$ (as noted in the immediately preceding sentence on line 250 for $K_3$, and on line 124 for $C_3$ vs $C_n$, $n \ge 4$).
- **Lean counterexample**:
  `Papers.arxiv_1503_04526.cycleGraph_three_connected_and_primitiveDegree_eq_one`
  (`Papers/arxiv_1503_04526/PrimitiveDegree.lean`), proving `(cycleGraph 3).Connected` and `primitiveDegree (cycleGraph 3) v = 1 ≠ 0` for every `v : Fin 3`.
- **Formalized statement**: `Papers.arxiv_1503_04526.primitiveDegree_cycleGraph_of_four_le` proves `primitiveDegree (cycleGraph n) v = 0` for all $n \ge 4$ and `v : Fin n`.

---

### 4. Section 4, Theorem 4.5 and Theorem 4.8 (`arXiv:1503.04526v1`, `main.tex`, lines 299–308 and 330–335)

- **Source statements**:
  - Theorem 4.5 (lines 299–301): *"For $n \ge 5$, the primitive hole number of the Jaco graph $J_n(1)$ is $h(J_n(1)) = \sum (d^+_{J_n(1)}(v_j) - 1)$, for all $d^+_{J_n(1)}(v_j) \ge 2$."*
  - Theorem 4.8 (lines 330–332): *"For the Jaco graph $J_n(1), n \ge 5$ having the Jaconian vertex $v_i$, we have $h(J^\ast_n(1)) = \binom{n-i}{3} + \sum (d^+_{J_n(1)}(v_j) - 1)$, where $d^+_{J_n(1)}(v_j) \ge 2; j \le i$."*
- **Note**: In any finite Jaco digraph $J_n(1)$, the out-neighborhood of each vertex $v_j$ induces a clique in $J_n^\ast(1)$ (`isClique_outNeighborSet_jacoDigraph`). Consequently, $v_j$ is the minimum-index vertex of $\binom{d^+_{J_n(1)}(v_j)}{2}$ primitive holes. In the inductive step from $J_k(1)$ to $J_{k+1}(1)$ (`main.tex`, line 307), each neighbor $v_j$ of $v_{k+1}$ gains $d^+_{J_{k+1}(1)}(v_j) - 1$ *additional* triangles containing $v_{k+1}$; replacing the cumulative count for $v_j$ with that single-step increment agrees for $n \in \{5, 6\}$ (where every out-degree is $\le 2$, so $\binom{d^+}{2} = d^+ - 1$), but undercounts as soon as an out-degree reaches $3$. At $n = 7$, the underlying graph $J_7^\ast(1)$ is finite, simple, and connected, with out-degrees $(1, 1, 2, 3, 2, 1, 0)$ and Jaconian vertices $\mathbb{J}_7(1) = \{v_4, v_5\}$. It contains $h(J_7^\ast(1)) = 5$ triangles ($\{v_3, v_4, v_5\}$, $\{v_4, v_5, v_6\}$, $\{v_4, v_5, v_7\}$, $\{v_4, v_6, v_7\}$, $\{v_5, v_6, v_7\}$), whereas $\sum_{d^+ \ge 2} (d^+ - 1) = (2 - 1) + (3 - 1) + (2 - 1) = 4$, and $\binom{7 - i}{3} + \sum_{j \le i,\, d^+ \ge 2} (d^+ - 1)$ evaluates to $1 + 3 = 4$ for $i = 4$ and $0 + 4 = 4$ for $i = 5$.
- **Lean counterexamples**:
  - `Papers.arxiv_1503_04526.jacoGraph_seven_counterexample_sum_outDegree_sub_one` (`Papers/arxiv_1503_04526/JacoGraph.lean`)
  - `Papers.arxiv_1503_04526.jacoGraph_seven_counterexample_choose_add_sum_sub_one` (`Papers/arxiv_1503_04526/JacoGraph.lean`)
- **Amended statements**: Replacing $d^+_{J_n(1)}(v_j) - 1$ by $\binom{d^+_{J_n(1)}(v_j)}{2}$ yields exact identities valid for all $n$ (and for every Jaconian vertex $v_i \in \mathbb{J}_n(1)$ in the second formula):
  - `Papers.arxiv_1503_04526.primitiveHoleNum_jacoGraph_eq_sum_choose_outDegree`
  - `Papers.arxiv_1503_04526.primitiveHoleNum_jacoGraph_eq_choose_add_sum_choose`

## Source & Attribution

- **Title**: *The Primitive Hole Number of Certain Graphs* (typeset in `main.tex` as *A study on the Primitive Holes of Certain Graphs*)
- **Author(s)**: Johan Kok, N. K. Sudev
- **Copyright**: Copyright © 2015 Johan Kok, N. K. Sudev (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1503.04526 (`arXiv:1503.04526v1`, version `arXiv:1503.04526v1`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Summary

All definitions, propositions, lemmas, theorems, and corollaries across Sections 1–4 of `arXiv:1503.04526v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms or external megatheorems. All paper-specific declarations reside in `namespace Papers.arxiv_1503_04526` on canonical `SimpleGraph` and `Digraph` carriers.

Four statement discrepancies in `arXiv:1503.04526v1` (Lemma 2.5 in Section 2, the omission of the word "prime" in the printed header of Theorem 3.3 in Section 3, the $n = 3$ boundary index in the Section 4 cycle remark, and the linear out-degree summand $d^+ - 1$ in place of $\binom{d^+}{2}$ in Theorem 4.5 and Theorem 4.8 in Section 4) are documented in `## Formalization Notes`, each accompanied by a compiling counterexample on a finite simple connected graph and a sharp amended theorem.

## Module Structure

| Module | Paper Section(s) | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_1503_04526/PrimitiveHole.lean` | Sections 1–2 (`main.tex`, lines 51–189) | `IsPrimitiveHole`, `primitiveHoleNum` ($h(G)$), `IsInternalVertex`, disjoint-union additivity, $h(K_n) = \binom{n}{3}$, subgraph/embedding monotonicity, $0 \le h(G) \le \binom{n}{3}$, girth/acyclicity criteria, $K_6$ counterexample and sharp edge-count bounds, $h(G) \le h(L(G)) \le h(T(G))$, $|E(G)| \le h(T(G))$, and internal-vertex characterizations of $h(T(G)) = |E(G)|$ and $|E(G)| < h(T(G))$. |
| `Papers/arxiv_1503_04526/PrimitiveDegree.lean` | Section 4, general graphs (`main.tex`, lines 242–296, 310–327) | `primitiveDegree` ($d^p_G(v)$), `edgeTriangleCount` ($\Lambda$), evaluations on $K_3$, $P_n$, $C_n$ ($n = 3$ and $n \ge 4$), and $K_n$, line-graph formula $d^p_{L(G)}(e) = \Lambda + \binom{d(u)-1}{2} + \binom{d(w)-1}{2}$, complete-graph recurrence and cumulative sum $h(K_n) = \sum_{i=3}^n d^p_{K_i}(v)$, and global double-counting identity $h(G) = \frac{1}{3} \sum_{v \in V(G)} d^p_G(v)$. |
| `Papers/arxiv_1503_04526/JacoGraph.lean` | Section 3 & Section 4 Jaco theorems (`main.tex`, lines 190–241, 299–308, 330–335) | `infiniteJacoDigraph` ($J_\infty(1)$ on `ℕ+`) and self-referential arc law $(v_i, v_j) \in A \iff i < j \le 2i - d^-(v_i)$, fundamental properties 1–3, finite Jaco digraphs `jacoDigraph` ($J_n(1)$) and connected underlying graphs `jacoGraph` ($J_n^\ast(1)$), `jaconianVertices` ($\mathbb{J}_n(1)$), `IsPrimeJaconianVertex`, clique property of `hopeSubgraph` ($\mathbb{H}_n(1)$), recurrence for $h(J_{n+1}^\ast(1))$, out-neighborhood clique structure, $J_4^\ast(1)$ and $J_7^\ast(1)$ counterexamples, sharp binomial out-degree formulas, and an intended-domain witness on $J_7^\ast(1)$. |

## Theorem Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1503_04526`) | Notes |
|:--- |:--- |:--- |
| Definition 2.1 & remarks (lines 61–66) | `IsPrimitiveHole`, `primitiveHoleNum`, `exists_isPrimitiveHole_iff_exists_cycle_length_three`, `primitiveHoleNum_eq_zero_iff_cliqueFree`, `primitiveHoleNum_sum`, `primitiveHoleNum_sigmaGraph` | Triangles ($3$-cliques / $C_3$ cycles) and additivity across disjoint unions. |
| Proposition 2.2 (lines 70–75) | `primitiveHoleNum_completeGraph`, `primitiveHoleNum_top` | $h(K_n) = \binom{n}{3}$ for all $n$. |
| Proposition 2.3 (lines 81–94) | `primitiveHoleNum_subgraph_le`, `primitiveHoleNum_mono`, `primitiveHoleNum_le_of_embedding`, `primitiveHoleNum_le_of_isContained` | Monotonicity across subgraphs and graph embeddings. |
| Theorem 2.4 (lines 98–103) | `primitiveHoleNum_bounds`, `primitiveHoleNum_le_choose_three` | $0 \le h(G) \le \binom{n}{3}$ for all finite simple graphs on $n$ vertices. |
| Girth remarks (line 105) | `primitiveHoleNum_eq_zero_of_isAcyclic`, `primitiveHoleNum_eq_zero_of_four_le_girth`, `primitiveHoleNum_pos_of_girth_eq_three` | Uses Mathlib's `SimpleGraph.girth` (which assigns $0$ to acyclic graphs, matching Section 1). |
| Lemma 2.5 (lines 107–112) | `completeGraph_six_connected_and_not_primitiveHoleNum_le_edges`, `primitiveHoleNum_le_card_edgeSet_of_commonNeighbors_le_three`, `primitiveHoleNum_le_card_edgeFinset_of_maxDegree_le_four`, `primitiveHoleNum_le_card_edgeFinset_of_card_le_five`, `three_mul_primitiveHoleNum_le_card_edgeFinset_of_edgeDisjointTriangles` | Counterexample on $K_6$ ($20 > 15$) and sharp amended bounds; see `## Formalization Notes` §1. |
| Theorem 2.6 (lines 116–132) | `primitiveHoleNum_le_lineGraph` | Proved unconditionally for all finite simple graphs. |
| Lemma 2.7 (lines 138–143) | `primitiveHoleNum_le_lineGraph_le_totalGraph` | $h(G) \le h(L(G)) \le h(T(G))$ for all finite simple graphs. |
| Theorem 2.8 (lines 147–162) | `card_edgeSet_le_primitiveHoleNum_totalGraph`, `card_edgeFinset_le_primitiveHoleNum_totalGraph` | $|E(G)| \le h(T(G))$ for all finite simple graphs. |
| Corollary 2.9 (lines 166–168) | `card_edgeSet_lt_primitiveHoleNum_totalGraph`, `card_edgeFinset_lt_primitiveHoleNum_totalGraph` | $|E(G)| < h(T(G))$ for finite simple connected graphs on $\ge 3$ vertices. |
| Theorem 2.10 (lines 172–179) | `primitiveHoleNum_totalGraph_eq_card_edgeSet_iff`, `primitiveHoleNum_totalGraph_eq_card_edgeFinset_iff` | $h(T(G)) = |E(G)|$ iff $G$ has no internal vertex (degree $\ge 2$). |
| Corollary 2.11 (lines 183–188) | `card_edgeSet_lt_primitiveHoleNum_totalGraph_iff`, `card_edgeFinset_lt_primitiveHoleNum_totalGraph_iff` | $h(T(G)) > |E(G)|$ iff $G$ has at least one internal vertex. |
| Definitions 3.1–3.2 & properties 1–3 (lines 194–218) | `infiniteJacoDigraph`, `infiniteJacoDigraph_adj_iff`, `infiniteJacoDigraph_lt_of_adj`, `infiniteJacoDigraph_adj_of_between`, `ncard_neighborSet_infiniteJacoDigraph`, `jacoDigraph`, `jacoGraph`, `degree_jacoGraph_le`, `jacoGraph_connected`, `jaconianVertices`, `IsPrimeJaconianVertex`, `hopeSubgraph`, `isClique_hopeSet` | Proved from first principles via strict monotonicity of $2i - d^-(v_i)$. |
| Theorem 3.3 (lines 222–240) | `primitiveHoleNum_jacoGraph_succ`, `primitiveHoleNum_jacoGraph_succ_of_two_le`, `jacoGraph_four_nonprime_jaconian_counterexample` | Holds for the prime Jaconian vertex $v_i$; see `## Formalization Notes` §2. |
| Definition 4.1 & remarks (lines 246–250) | `primitiveDegree`, `primitiveDegree_completeGraph_three`, `primitiveDegree_pathGraph`, `primitiveDegree_cycleGraph_of_four_le`, `cycleGraph_three_connected_and_primitiveDegree_eq_one` | Vanishing on $C_n$ holds for $n \ge 4$ ($C_3$ has primitive degree $1$); see `## Formalization Notes` §3. |
| Theorem 4.2 (lines 252–276) | `primitiveDegree_completeGraph`, `primitiveDegree_completeGraph_eq_sum_Icc`, `primitiveDegree_completeGraph_eq_choose` | $d^p_{K_n}(v) = \sum_{i=1}^{n-2} i = \binom{n-1}{2}$. |
| Theorem 4.3 (lines 280–285) | `primitiveDegree_lineGraph`, `primitiveDegree_lineGraph_ncard` | $d^p_{L(G)}(e) = \Lambda + \binom{d(u)-1}{2} + \binom{d(w)-1}{2}$. |
| Proposition 4.4 (lines 289–295) | `primitiveDegree_completeGraph_recurrence`, `primitiveDegree_completeGraph_succ` | $d^p_{K_n}(v) = d^p_{K_{n-1}}(u) + (n - 2)$. |
| Theorem 4.5 (lines 299–308) | `jacoGraph_seven_counterexample_sum_outDegree_sub_one`, `primitiveHoleNum_jacoGraph_eq_sum_choose_outDegree` | Counterexample on $J_7^\ast(1)$ and amended formula $\sum \binom{d^+}{2}$; see `## Formalization Notes` §4. |
| Proposition 4.6 (lines 312–317) | `primitiveHoleNum_completeGraph_eq_sum_primitiveDegree` | $h(K_n) = \sum_{i=3}^n d^p_{K_i}(v_i)$. |
| Theorem 4.7 (lines 321–326) | `primitiveHoleNum_eq_one_third_sum_primitiveDegree`, `three_mul_primitiveHoleNum_eq_sum_primitiveDegree` | $h(G) = \frac{1}{3} \sum_{v \in V(G)} d^p_G(v)$. |
| Theorem 4.8 (lines 330–335) | `jacoGraph_seven_counterexample_choose_add_sum_sub_one`, `primitiveHoleNum_jacoGraph_eq_choose_add_sum_choose` | Counterexample on $J_7^\ast(1)$ and amended formula $\binom{n-i}{3} + \sum_{j \le i} \binom{d^+}{2}$; see `## Formalization Notes` §4. |
