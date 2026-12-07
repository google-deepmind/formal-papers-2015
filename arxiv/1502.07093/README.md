# Formalization of `arXiv:1502.07093`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *A Note on the Gutman Index of Jaco Graphs*
- **Authors**: Johan Kok, Susanth C, and Sunny Joseph Kalayathankal
- **Source**: [`arXiv:1502.07093v2`](https://arxiv.org/abs/1502.07093v2) (initial arXiv posting `2015-02-25`, `v2` updated `2015-11-24`; 2015 LaTeX source `main.tex`, citing June 2015 `[7]`)
- **Umbrella module**: `Papers.arxiv_1502_07093` (`Papers/arxiv_1502_07093.lean`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Paper: Johan Kok, Susanth C, and Sunny Joseph Kalayathankal, *A Note on the Gutman Index of Jaco Graphs*, [`arXiv:1502.07093v2`](https://arxiv.org/abs/1502.07093v2) (2015 LaTeX source `main.tex`, initial posting `2015-02-25`, `v2` updated `2015-11-24`, citing June 2015 `[7]`).

Three compiled mathematical statement and proof discrepancies were identified during formalization; each is documented below with a compiling Lean counterexample on the actual Jaco graph objects and the sharp amended theorem proved under standard Lean axioms.

---

### 1. Finite Truncation Degree Bound for General Linear Jaco Graphs $J_n(mx + c)$

- **Source location**: `main.tex`, Section 2, line 73:
  > The family of finite directed graphs are those limited to $n \in \mathbb{N}$ vertices by lobbing off all vertices (and arcs to vertices) $v_t, t > n$. Hence, trivially $d(v_i) \le i$ for $i \in \mathbb{N}$.
- **Note**:
  In the preceding lines (`main.tex:65–72`), $J_n(f(x))$ is defined for arbitrary $f(x) = mx + c$ ($m, c \in \mathbb{N}_0$) and has infinite-graph total degree $d_{J_\infty(f(x))}(v_i) = f(i) = mi + c$. Truncating to the first $n$ vertices drops only outgoing arcs to $v_t$ ($t > n$), yielding the sharp bound $d_{J_n(mx + c)}(v_i) \le m i + c$. Thus $d(v_i) \le i$ holds for $f(x) = x$ ($m = 1, c = 0$), whereas for general $(m, c)$ with $m \ge 2$ or $c \ge 1$ a vertex $v_i$ can have degree up to $mi + c$. In particular, for $f(x) = 2x$ on $n = 3$ vertices, vertex $v_1$ has out-arcs $(v_1, v_2)$ and $(v_1, v_3)$ (since $f(1) + 1 - d^-(v_1) = 3$), so $d_{J_3(2x)}(v_1) = 2 > 1$.
- **Compiling Lean counterexample (`Papers/arxiv_1502_07093/Defs.lean`)**:
  - `Papers.arxiv_1502_07093.digraphDegree_finiteLinearJaco_two_zero_three`: proves `digraphDegree (finiteLinearJaco 2 0 3) (0 : Fin 3) = 2` and `(0 : Fin 3).1 + 1 < digraphDegree (finiteLinearJaco 2 0 3) (0 : Fin 3)`.
- **Amended theorems (`Papers/arxiv_1502_07093/Defs.lean`)**:
  - `Papers.arxiv_1502_07093.digraphDegree_finiteLinearJaco_le`: `digraphDegree (finiteLinearJaco m c n) u ≤ m * (u.1 + 1) + c` for all `m, c, n : ℕ` and `u : Fin n`.
  - `Papers.arxiv_1502_07093.digraphDegree_finiteLinearJaco_one_zero_le`: `digraphDegree (finiteLinearJaco 1 0 n) u ≤ u.1 + 1` for the specialized case $f(x) = x$.

---

### 2. Recursive Formula for $\mathrm{Gut}(J^*_{n+1}(x))$ (Section 2, Theorem 2.1)

- **Source location**: `main.tex`, Section 2, Theorem 2.1 (`lines 75–105`):
  > For the underlying graph $J^*_n(x)$ of a finitie Jaco Graph $J_n(x), n \in \mathbb{N}, n \ge 2$ with Jaconian vertex $v_i$ we have that recursively:
  > $$
  > \mathrm{Gut}(J^*_{n+1}(x)) = \mathrm{Gut}(J^*_n(x)) + \sum_{k=1}^{i} \sum_{t=i+1}^{n} d_{J^*_n(x)}(v_k) d_{J^*_n(x)}(v_k, v_t) + \sum_{t=i+1}^{n-1} \sum_{q=t+1}^{n} (d_{J^*_n(x)}(v_t) + d_{J^*_n(x)}(v_q)) + (n-i)\left(\sum_{k=1}^{i} d_{J^*_n(x)}(v_k) d_{J^*_n(x)}(v_k, v_n) + \sum_{t=i+1}^{n} d_{J^*_n(x)}(v_t)\right) + (n - i - 1) + i(n - i).
  > $$
- **Mathematical discrepancies**:
  Because $J_n(x)$ can have multiple maximum-degree vertices (for example, both $v_1$ and $v_2$ in $J_2(x)$ have degree $1$), the proof specifies $v_i$ as the *prime* Jaconian vertex (`main.tex:80`). Using `i` for the prime Jaconian vertex (in 1-based indexing; `primeJaconianVertex n _` in 0-based `Fin n`), Steps 1 and 2 are exact, whereas Steps 3–5 introduce four algebraic/graph-metric discrepancies:
  1. **Step 3 (`main.tex:92–93`)**: Summing $1$ over all strictly ordered Hope pairs $i + 1 \le t < q \le n$ produces $\binom{n - i}{2} = \frac{(n - i)(n - i - 1)}{2}$ rather than $n - i - 1$, omitting $\binom{n - i - 1}{2}$ (which is positive whenever $n - i \ge 3$, first occurring at $n = 6$ where $i = 3$, $\binom{6-3}{2} = 3 \ne 2$).
  2. **Step 4a (`main.tex:95–97`)**: Since $v_{n+1}$ is adjacent precisely to the Hope clique $\{v_{i+1}, \dots, v_n\}$ and every $v_k$ ($1 \le k \le i$) reaches the Hope clique at minimum distance through the first Hope vertex $v_{i+1}$ (`dist_jacoGraph_firstHopeVertex_le`), the distance in $J^*_{n+1}(x)$ is $d_{J^*_n(x)}(v_k, v_{i+1}) + 1$ rather than $d_{J^*_n(x)}(v_k, v_n) + 1$. Already at $n = 4$ ($i = 2$), $v_1$ is adjacent to $v_2$ and $v_2$ is adjacent to $v_3$ but not $v_4$, so $d_{J^*_4(x)}(v_1, v_3) = 2 < 3 = d_{J^*_4(x)}(v_1, v_4)$.
  3. **Step 4b (`main.tex:97`)**: Factoring $(n - i)\sum_{k=1}^i d_{J^*_n(x)}(v_k)(d + 1)$ gives $(n - i)\sum_{k=1}^i d_{J^*_n(x)}(v_k) = (n - i)\frac{i(i + 1)}{2} = i(n - i) + \binom{i}{2}(n - i)$ because $d_{J^*_n(x)}(v_k) = k$ for $1 \le k \le i$, rather than $i(n - i)$. This omits $\binom{i}{2}(n - i)$ whenever $i \ge 2$ (all $n \ge 3$).
  4. **Step 5 (`main.tex:99–101`)**: Each Hope vertex $v_t$ ($i + 1 \le t \le n$) gains an edge to $v_{n+1}$, so its degree in $J^*_{n+1}(x)$ is $d_{J^*_n(x)}(v_t) + 1$ rather than $d_{J^*_n(x)}(v_t)$ (and `main.tex:99` transiently writes $d_{J^*_n(x)}(v_t, v_n)$, which vanishes at $t = n$, before replacing it by $1$). This omits $(n - i) \cdot (n - i) = (n - i)^2$.

  Together, `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_sub_printed` establishes for all $n \ge 2$:
  $$
  \mathrm{Gut}(J^*_{n+1}(x)) - \mathrm{printedGutmanSuccRHS}(n)
  = \binom{n - i - 1}{2} + \binom{i}{2}(n - i) + (n - i)^2
    - (n - i)\sum_{k=1}^i d_{J^*_n(x)}(v_k)\bigl(d_{J^*_n(x)}(v_k, v_n) - d_{J^*_n(x)}(v_k, v_{i+1})\bigr).
  $$
- **Compiling Lean counterexamples (`Papers/arxiv_1502_07093/Recursion.lean`)**:
  - `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_two_ne_printed`: at $n = 2$ ($i = 1$), $\mathrm{Gut}(J^*_3(x)) = 6 \ne 5$.
  - `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_three_ne_printed`: at $n = 3$, where $J_3(x)$ has the *unique* Jaconian vertex $\{v_2\}$, $\mathrm{Gut}(J^*_4(x)) = 19 \ne 17$.
  - `Papers.arxiv_1502_07093.dist_jacoGraph_four_last_gt_firstHope`: pointwise distance separation at $n = 4$ ($d_{J^*_4(x)}(v_1, v_3) = 2 < 3 = d_{J^*_4(x)}(v_1, v_4)$; at $n = 4$ the opposing discrepancies $+6$ and $-6$ happen to cancel numerically, `printedGutmanSuccRHS_four`).
  - `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_five_ne_printed`: at $n = 5$, again with unique Jaconian vertex $\{v_3\}$, $\mathrm{Gut}(J^*_6(x)) = 127 \ne 117$.
  - `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_six_ne_printed`: at $n = 6$ ($i = 3$, $n - i = 3$), all four discrepancies are simultaneously nonzero (`(6 - 3).choose 2 = 3 ≠ 2`) and $\mathrm{Gut}(J^*_7(x)) = 263 \ne 262$.
- **Amended theorems (`Papers/arxiv_1502_07093/Recursion.lean`)**:
  - `Papers.arxiv_1502_07093.repairedGutmanSuccRHS`, `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ`, and `Papers.arxiv_1502_07093.gutmanIndex_jacoGraph_succ_expanded`:
    $$
    \mathrm{Gut}(J^*_{n+1}(x)) = \mathrm{Gut}(J^*_n(x))
      + \sum_{k=1}^{i}\sum_{t=i+1}^{n} d_{J^*_n(x)}(v_k)\, d_{J^*_n(x)}(v_k, v_t)
      + \sum_{t=i+1}^{n-1}\sum_{q=t+1}^{n} \bigl(d_{J^*_n(x)}(v_t) + d_{J^*_n(x)}(v_q)\bigr)
      + (n - i)\!\left(\sum_{k=1}^{i} d_{J^*_n(x)}(v_k)\bigl(d_{J^*_n(x)}(v_k, v_{i+1}) + 1\bigr)
        + \sum_{t=i+1}^{n} \bigl(d_{J^*_n(x)}(v_t) + 1\bigr)\right)
      + \frac{(n - i)(n - i - 1)}{2}.
    $$

---

### 3. Trivial Edge-Joint Formula for $J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x)$ (Section 3, Theorem 3.1)

- **Source location**: `main.tex`, Section 3, Theorem 3.1 (`lines 113–145`):
  > For the underlying graphs $J^*_n(x)$ and $J^*_m(x)$ of the finitie Jaco Graphs $J_n(x), J_m(x)$, $n, m \in \mathbb{N}$ and $n \ge m \ge 2$:
  > $$
  > \mathrm{Gut}(J^{\rightsquigarrow_{v_1 u_1}}_{n,m}) = \mathrm{Gut}(J^*_n(x)) + \mathrm{Gut}(J^*_m(x)) + \sum_{\ell=2}^{n} d_{J^*_n(x)}(v_\ell) d_{J^*_n(x)}(v_1, v_\ell) + \sum_{s=2}^{m} d_{J^*_m(x)}(u_s) d_{J^*_m(x)}(u_1, u_s) + \sum_{t=2}^{m} (d_{J^*_n(x)}(v_1) + 1) d_{J^*_m(x)}(u_t) (d_{J^*_m(x)}(u_1, u_t) + 1) + \sum_{k=2}^{n}\sum_{t=2}^{m} d_{J^*_n(x)}(v_k) d_{J^*_m(x)}(u_t) (d_{J^*_n(x)}(v_1, v_k) + d_{J^*_m(x)}(u_1, u_t) + 1) + 4.
  > $$
- **Note**:
  In partitioning the cross-component pairs $\{v_k, u_t\}$ ($1 \le k \le n$, $1 \le t \le m$), the piecewise decomposition on `main.tex:120` writes $\sum_{k=1}^{n} \sum_{t=2}^{m} + (v_1, u_1)$, omitting all pairs $(v_k, u_1)$ with $2 \le k \le n$ (and `main.tex:141` also contains the minor typographical subscript `\sum_{k+2}^{n}` for `\sum_{k=2}^{n}`). Because $d_{J^*_m(x)}(u_1) = 1$ for $m \ge 2$, the linking vertex $u_1$ has degree $d_{J^{\rightsquigarrow_{v_1 u_1}}_{n,m}}(u_1) = d_{J^*_m(x)}(u_1) + 1 = 2$, so each omitted pair $(v_k, u_1)$ ($2 \le k \le n$) contributes
  $$
  d_{J^*_n(x)}(v_k) \cdot 2 \cdot \bigl(d_{J^*_n(x)}(v_1, v_k) + 1\bigr).
  $$
  In particular, the $k = 2$ term already contributes at least $4$, so the printed expression is strictly smaller than $\mathrm{Gut}(J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x))$ by at least $4$ for *every* $n, m \ge 2$. For $n = m = 2$, $J^*_2(x) \rightsquigarrow_{v_1 u_1} J^*_2(x)$ is isomorphic to the path $P_4$ with degree sequence $(1, 2, 2, 1)$ and Gutman index $19$, whereas the printed formula gives $15$.
- **Compiling Lean counterexamples (`Papers/arxiv_1502_07093/EdgeJoint.lean`)**:
  - `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint_jacoGraph_two_two`: `gutmanIndex (edgeJoint (jacoGraph 2) (jacoGraph 2) 0 0) = 19` and `printedEdgeJointRHS 2 2 le_rfl le_rfl = 15`.
  - `Papers.arxiv_1502_07093.printedEdgeJointRHS_add_four_le_gutmanIndex_edgeJoint`: `printedEdgeJointRHS n m hn hm + 4 ≤ gutmanIndex (edgeJoint (jacoGraph n) (jacoGraph m) ⟨0, _⟩ ⟨0, _⟩)` for all `2 ≤ n` and `2 ≤ m`.
  - `Papers.arxiv_1502_07093.printedEdgeJointRHS_lt_gutmanIndex_edgeJoint`: strict inequality for every `n ≥ 2, m ≥ 2`.
- **Amended theorems (`Papers/arxiv_1502_07093/EdgeJoint.lean`)**:
  - `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint`: exact Gutman index formula for the edge-joint $G \rightsquigarrow_{vu} H$ of any two finite connected simple graphs `G` and `H`.
  - `Papers.arxiv_1502_07093.repairedEdgeJointRHS`, `Papers.arxiv_1502_07093.repairedEdgeJointRHS_eq_add_degree_one_sum`, `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint_jacoGraph`, and `Papers.arxiv_1502_07093.gutmanIndex_edgeJoint_jacoGraph_of_le`: adds the omitted cross-sum $\sum_{k=2}^{n} (d_{J^*_m(x)}(u_1) + 1)\, d_{J^*_n(x)}(v_k)\, (d_{J^*_n(x)}(v_1, v_k) + 1) = \sum_{k=2}^{n} 2\, d_{J^*_n(x)}(v_k)\, (d_{J^*_n(x)}(v_1, v_k) + 1)$ to `printedEdgeJointRHS`, proved unconditionally for all `2 ≤ n` and `2 ≤ m`.

## Source & Attribution

- **Title**: *A Note on the Gutman Index of Jaco Graphs*
- **Author(s)**: Johan Kok (Tshwane Metropolitan Police Department), Susanth C (Vidya Academy of Science and Technology), Sunny Joseph Kalayathankal (Kuriakose Elias College)
- **Source**: [https://arxiv.org/abs/1502.07093](https://arxiv.org/abs/1502.07093) (`arXiv:1502.07093`, 2015 LaTeX source)
- **Copyright**: Copyright © 2015 Johan Kok, Susanth C, and Sunny Joseph Kalayathankal (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1502.07093.lean` and `Papers/arxiv-1502.07093/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with statement discrepancies and sharp repairs recorded in `## Formalization Notes`). Original paper source files are not redistributed in the Lean modules. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

This formalization covers all definitions, structural properties, and theorems in Sections 1–3 of the compiled preprint (`main.tex`), built directly on `Mathlib`, `TauCeti`, and reusable combinatorics modules in `PaperLib/Combinatorics/` (`Digraph.{Basic,Acyclic,Tournament}` and `VertexSpan.BridgeMetric`):

- **Section 1**: Total digraph degree $d_{G^\to}(v) = d^+_{G^\to}(v) + d^-_{G^\to}(v)$, orientation degree preservation, and the Gutman index $\mathrm{Gut}(G)$ on unordered pairs, ordered vertex indexings, and graph isomorphism invariance (`Defs.lean`).
- **Section 2**: Computable inductive definitions of the infinite and finite linear Jaco digraphs $J_\infty(mx + c)$ and $J_n(mx + c)$, intrinsic recursive uniqueness theorems, out-/in-degree formulas, the $m = 0$ decomposition into disjoint transitive tournaments, connectedness for all $m \ge 1$ and $n \ge 1$, the Jaconian set $\mathbb{J}(J_n(x))$, prime Jaconian vertex $v_i$, Hope clique $\{v_t : t > i\}$, extension degrees and shortest-path behavior from $J^*_n(x)$ to $J^*_{n+1}(x)$ (`Defs.lean`), and the five-step recursive formula for $\mathrm{Gut}(J^*_{n+1}(x))$ together with the exact stepwise gap analysis and small-order counterexamples (`Recursion.lean`).
- **Section 3**: The general edge-joint construction $G \rightsquigarrow_{vu} H$, trivial vs. non-trivial Jaco edge-joints, bridge-cut and isometric metric decompositions via `SimpleGraph.IsBridgeCut`, the general Gutman index formula `gutmanIndex_edgeJoint` for arbitrary finite connected graphs, the amended formula for $\mathrm{Gut}(J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x))$, and universal separation from the printed formula (`EdgeJoint.lean`).
- **Section 4 (Open Questions)**: The conclusion leaves open closed-form expressions for general $f(x) = mx + c$, non-trivial edge-joints, edge counts $|\mathcal{E}(J_n(x))|$, $|\mathbb{J}(J_n(x))|$, and $d_{J^*_n(x)}(v_1, v_n)$. Here we prove the general handshaking/orientation arc-count identity (`sum_degrees_jacoGraph_eq_twice_card_edges`) and explicit evaluations of `jaconianVertices` at small orders (`jaconianVertices_two`, `jaconianVertices_three`, `jaconianVertices_five`). No open conjectures are assumed as axioms or hypotheses.

Three mathematical discrepancies in the compiled source text were identified during formalization and are documented with Lean counterexamples and amended theorems in `## Formalization Notes`.

## Build

```bash
lake build
```

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Primary Lean Module | Key Declarations (`Papers.arxiv_1502_07093.*`) |
|:--- |:--- |:--- |
| Sec. 1 (line 58): Total digraph degree $d_{G^\to}(v) = d^+ + d^-$ | `Defs.lean` | `digraphDegree`, `digraphDegree_eq_outDegree_add_inDegree`, `digraphDegree_eq_degree_of_isOrientationOf` |
| Sec. 1 (line 59): Gutman index $\mathrm{Gut}(G)$ | `Defs.lean` | `gutmanIndex`, `two_mul_gutmanIndex_eq_sum_univ`, `gutmanIndex_eq_sum_powersetCard_two`, `gutmanIndex_eq_sum_fin_lt`, `gutmanIndex_fin_eq_sum_lt`, `gutmanIndex_congr_iso` |
| Sec. 2, Def. 2.1 & properties (i)–(iv) (lines 62–72): $J_\infty(mx + c)$ | `Defs.lean` | `jacoInDegAux`, `jacoReachAux`, `infiniteLinearJaco`, `isAcyclic_infiniteLinearJaco`, `infiniteLinearJaco_adj_iff`, `eq_infiniteLinearJaco_of_adj_iff`, `infiniteLinearJaco_adj_iff_le_of_isLeast_inNeighborSet`, `digraphDegree_infiniteLinearJaco`, `infiniteLinearJaco_adj_add_one` |
| Sec. 2, Def. 2.2 (lines 65–67): $J_n(mx + c)$ & $J^*_n(mx + c)$ | `Defs.lean` | `finToPNat`, `finiteLinearJaco`, `finiteLinearJacoIsoInduce`, `inDegree_finiteLinearJaco_eq`, `finiteLinearJaco_adj_iff`, `eq_finiteLinearJaco_of_adj_iff`, `linearJacoGraph`, `jacoDigraph`, `jacoGraph` |
| Sec. 2 prose (line 73): General degree bound & $J_3(2x)$ note | `Defs.lean` | `digraphDegree_finiteLinearJaco_eq`, `digraphDegree_finiteLinearJaco_le`, `digraphDegree_finiteLinearJaco_one_zero_le`, `digraphDegree_finiteLinearJaco_two_zero_three` |
| Sec. 2 prose (line 73): $m = 0$ null/tournament decomposition & $m \ge 1$ connectivity | `Defs.lean` | `finiteLinearJaco_zero_zero`, `linearJacoGraph_zero_zero`, `disjointTransitiveTournaments`, `isTournament_and_isTrans_block_disjointTransitiveTournaments`, `isTournament_and_isTrans_remainder_disjointTransitiveTournaments`, `finiteLinearJacoZeroIso`, `not_connected_linearJacoGraph_zero`, `connected_linearJacoGraph`, `connected_jacoGraph` |
| Sec. 2 (lines 68, 80): Jaconian set, prime Jaconian vertex, Hope clique, $J^*_{n+1}(x)$ extension | `Defs.lean` | `jaconianVertices`, `primeJaconianVertex`, `hopeVertices`, `firstHopeVertex`, `degree_jacoGraph_of_le_primeJaconianVertex`, `maxDegree_jacoGraph`, `isClique_hopeVertices_jacoGraph`, `dist_jacoGraph_of_gt_primeJaconianVertex`, `jacoGraph_adj_castSucc_last_iff`, `degree_jacoGraph_succ_castSucc_of_le`, `degree_jacoGraph_succ_castSucc_of_gt`, `degree_jacoGraph_succ_last`, `dist_jacoGraph_succ_castSucc`, `dist_jacoGraph_succ_castSucc_last_of_le`, `dist_jacoGraph_succ_castSucc_last_of_gt` |
| Sec. 2, Theorem 2.1 (lines 75–105): Recursive formula for $\mathrm{Gut}(J^*_{n+1}(x))$ (repaired & gap analysis) | `Recursion.lean` | `printedGutmanSuccRHS`, `repairedGutmanSuccRHS`, `gutmanIndex_jacoGraph_split`, `sum_gutmanTerm_jacoGraph_succ_step1`..`5`, `gutmanIndex_jacoGraph_succ`, `gutmanIndex_jacoGraph_succ_expanded`, `gutmanIndex_jacoGraph_succ_sub_printed`, `gutmanIndex_jacoGraph_succ_{two,three,five,six}_ne_printed`, `dist_jacoGraph_four_last_gt_firstHope` |
| Sec. 3, Def. 3.1 & prose (lines 108–112): Edge-joint $G \rightsquigarrow_{vu} H$ & bridge metric | `EdgeJoint.lean` | `edgeJoint`, `edgeJointSymmIso`, `edgeJointInduceInlIso`, `IsTrivialJacoEdgeJoint`, `not_isTrivialJacoEdgeJoint_iff`, `isBridgeCut_edgeJoint`, `isBridge_edgeJoint`, `bridgeReachSet_edgeJoint_inl`, `bridgeReachSet_edgeJoint_inr`, `connected_edgeJoint`, `degree_edgeJoint_{inl,inr}_{self,of_ne}`, `dist_edgeJoint_{inl_inl,inr_inr,inl_inr,inr_inl}`, `gutmanIndex_edgeJoint` |
| Sec. 3, Theorem 3.1 (lines 113–145): Trivial edge-joint $\mathrm{Gut}(J^*_n(x) \rightsquigarrow_{v_1 u_1} J^*_m(x))$ (repaired & universal inequality) | `EdgeJoint.lean` | `printedEdgeJointRHS`, `repairedEdgeJointRHS`, `repairedEdgeJointRHS_eq_add_degree_one_sum`, `gutmanIndex_edgeJoint_jacoGraph`, `gutmanIndex_edgeJoint_jacoGraph_of_le`, `gutmanIndex_edgeJoint_jacoGraph_two_two`, `printedEdgeJointRHS_add_four_le_gutmanIndex_edgeJoint`, `printedEdgeJointRHS_lt_gutmanIndex_edgeJoint` |
| Sec. 4 (line 147): Handshaking/arc count & Jaconian cardinality context | `Defs.lean`, `Recursion.lean` | `sum_degrees_jacoGraph_eq_twice_card_edges`, `jaconianVertices_two`, `jaconianVertices_three`, `jaconianVertices_five` |

## Module Breakdown

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_1502_07093/Defs.lean` | 1,497 | Digraph degree, Gutman index, infinite/finite Jaco graphs, $m = 0$ tournaments, connectivity, Jaconian/Hope structure, $J^*_{n+1}(x)$ extension |
| `Papers/arxiv_1502_07093/Recursion.lean` | 998 | Five-step recursive Gutman formula (`gutmanIndex_jacoGraph_succ`), exact integer gap theorem, and small-order counterexamples |
| `Papers/arxiv_1502_07093/EdgeJoint.lean` | 684 | General edge-joint construction, bridge-cut metric, `gutmanIndex_edgeJoint`, and repaired Section 3 Jaco edge-joint formula + counterexamples |
| `Papers/arxiv_1502_07093.lean` | 78 | Umbrella module re-exporting `Defs`, `Recursion`, and `EdgeJoint` |
| **Total (Lean)** | **3,257** | — |
