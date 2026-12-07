# On the Curling Number of Certain Graphs (`arXiv:1506.00813v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Curling Number of Certain Graphs* by Johan Kok, Sudev Naduvath, and
Chithra Sudev (`arXiv:1506.00813v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Johan Kok, Sudev Naduvath, and Chithra Sudev, *On the Curling Number of Certain Graphs*,
`arXiv:1506.00813v2` (`main.tex`). Every item below applies to the
compiled text of `arXiv:1506.00813v2` under the paper's standing assumption that graphs are finite,
simple, and connected, and is paired with both a compiling counterexample and a sharp repaired
statement in `Papers.arxiv_1506_00813`.

*(Numbering note: in `main.tex` lines 23–31, `defn`, `ill`, `thm`, `prop`, `lem`, and `cor` share a
single `[thm]` section counter, so e.g. Theorem 2.6 and Definition 2.10 follow the unified section
numbering.)*

---

### 1. Curling Index Formula for $\mathrm{ic}(G) \ge 3$ (`Theorem 2.6`, `main.tex` lines 131–147; `Illustration 3.2`, lines 434–448 and 459)

- **Compiled statement (`arXiv:1506.00813v2`)**: Theorem 2.6 states that the
  number of curling subsequences $\vartheta(G)$ of a simple connected graph $G$ is $1$ if
  $\mathrm{ic}(G) = 1$ and $\mathrm{ic}(G) + \mathrm{ic}(G)!$ otherwise. Rows $18 \le n \le 25$ of
  the Jaco-graph table in Illustration 3.2 (`main.tex` lines 434–448) apply this
  formula to $\mathrm{ic}(J^*_n(1)) = 3$ to list $\vartheta = 3 + 3! = 9$, and line 459 remarks that
  $\mathrm{ic}(J^*_n(1)) \ge \mathrm{ic}(J^*_m(1))$ whenever $n > m$.
- **Note**: In the proof of Theorem 2.6 (`main.tex` lines 144–146), when $G$ has
  $l = \mathrm{ic}(G)$ degrees $\alpha_1, \dots, \alpha_l$ attaining the maximum multiplicity
  $k = \mathrm{cn}(G) \ge 2$, the count includes the $l$ single-degree blocks $(\alpha_i)^k$
  ($m = 1$) and the $l!$ full interleavings $(\alpha_{\sigma(1)}, \dots, \alpha_{\sigma(l)})^k$
  ($m = l$), omitting partial interleavings $(y_1, \dots, y_m)^k$ of $2 \le m \le l - 1$ distinct
  maximum-multiplicity degrees. Placing all remaining vertex degrees before $(y_1, \dots, y_m)^k$
  yields a valid maximal pure-$k$-th-power curling subsequence because all $k$ occurrences of each
  $y_r$ lie inside the suffix $(y_1, \dots, y_m)^k$. Thus the two formulas agree for
  $\mathrm{ic}(G) \in \{1, 2\}$ ($1$ and $2 + 2! = 4$), while for $\mathrm{ic}(G) = 3$ there are
  additionally $3 \times 2 = 6$ two-degree curling subsequences, giving $\vartheta(G) = 15$ rather
  than $9$. Separately, in Illustration 3.2 (`main.tex` lines 406 and 408), $\mathrm{ic}(J^*_4(1)) =
  2$ whereas $\mathrm{ic}(J^*_5(1)) = 1$, so monotonicity of $\mathrm{ic}(J^*_n(1))$ begins at
  $m \ge 5$ (and printed row $n = 24$ on line 446 omits its 24th entry $9$).
- **Lean counterexamples**:
  - `Papers.arxiv_1506_00813.thm26CounterexampleGraph` (`Basic.lean`): simple connected 7-vertex
    graph with degree sequence $(4, 3, 3, 2, 2, 1, 1)$, $\mathrm{cn}(G) = 2$, $\mathrm{ic}(G) = 3$,
    and $\vartheta(G) = 15 \ne 3 + 3!$ (`thm26CounterexampleGraph_connected`,
    `identityCurlingCount_thm26CounterexampleGraph`, `curlingIndex_thm26CounterexampleGraph`,
    `curlingIndex_thm26CounterexampleGraph_ne`).
  - `Papers.arxiv_1506_00813.jacoGraph 18` (`JacoGraphs.lean`): the paper's own simple connected
    18-vertex Jaco graph $J^*_{18}(1)$, satisfying $\mathrm{ic}(J^*_{18}(1)) = 3$ and
    $\vartheta(J^*_{18}(1)) = 15$ (`curlingIndex_jacoGraph_18`), alongside
    `identityCurlingCount_jacoGraph_four` ($= 2$) and `identityCurlingCount_jacoGraph_five` ($= 1$).
- **Amended statements**:
  - `Papers.arxiv_1506_00813.curlingIndex_eq_sum`:
    $\vartheta(G) = \sum_{m=1}^{\mathrm{ic}(G)} m! \binom{\mathrm{ic}(G)}{m}$ for every finite
    non-empty simple graph $G$ (with `curlingIndex_eq_one_of_ic_eq_one` and
    `curlingIndex_eq_ic_add_factorial_of_ic_eq_two` recovering the paper's formula for
    $\mathrm{ic}(G) \le 2$).
  - `Papers.arxiv_1506_00813.identityCurlingCount_jacoGraph_mono`:
    $\mathrm{ic}(J^*_m(1)) \le \mathrm{ic}(J^*_n(1))$ for all $5 \le m \le n$.

---

### 2. Small-Order Thresholds for Wheel and Ladder Examples and the Moore Bound for General Cages (`Section 2.1`, `main.tex` lines 221–232)

- **Compiled text (`arXiv:1506.00813v2`)**:
  1. Item 5 (`main.tex` line 221) writes the degree sequence of the wheel graph
     $W_n = C_{n-1} + K_1$ as $(n-1)^1 \circ (3)^{n-1}$ and concludes
     $\mathrm{cn}(W_n) = \mathrm{cn}^c(W_n) = n - 1$.
  2. Item 6 (`main.tex` line 223) states that for $n > 2$, the ladder graph $L_n = P_n \times P_2$
     has degree sequence $(2)^4 \circ (3)^{2n-4}$ and concludes $\mathrm{cn}(L_n) = 2(n - 2)$ and
     $\mathrm{cn}^c(L_n) = 8(n - 2)$.
  3. Item 7 (`main.tex` lines 225–232) equates the vertex count $f(m, n)$ (and hence the curling
     number) of a general $(m, n)$-cage to the Moore expression
     $\frac{m(m-1)^{(n-1)/2} - 2}{m - 2}$ (odd $n$) or $\frac{2(m-1)^{n/2} - 2}{m - 2}$ (even $n$).
- **Note**:
  1. At $n = 4$, the hub degree $n - 1 = 3$ equals the rim degree $3$, so $W_4 \cong K_4$ is
     $3$-regular on $4$ vertices and $\mathrm{cn}(W_4) = \mathrm{cn}^c(W_4) = 4 \ne 3$; the formula
     $n - 1$ holds for all $n \ge 5$.
  2. At $n = 3$, $L_3$ has degree runs $(2)^4 \circ (3)^2$, so $\mathrm{cn}^c(L_3) = 8(3 - 2) = 8$
     holds, whereas $\mathrm{cn}(L_3) = \max(4, 2) = 4 \ne 2(3 - 2) = 2$; the formula
     $\mathrm{cn}(L_n) = 2(n - 2)$ holds for all $n \ge 4$.
  3. For $(m, n)$-cages, $\mathrm{cn}(G) = \mathrm{cn}^c(G) = |V(G)|$ always holds by regularity,
     and the displayed Moore formula `mooreBound m n` gives a universal lower bound on $|V(G)|$ and
     $\mathrm{cn}(G)$ (attained with equality for $(2, n)$-, $(m, 3)$-, and $(m, 4)$-cages and
     whenever an $(m, n)$-Moore graph exists). For pairs $(m, n)$ with no Moore graph, such as
     $(m, n) = (4, 5)$ where `mooreBound 4 5 = 17` and the $(4, 5)$-cage has $19$ vertices, a
     $(4, 5)$-cage strictly exceeds `mooreBound 4 5`.
- **Lean counterexamples**:
  - `UnionsAndSubgraphs.lean`: `wheelGraph_connected`, `curlingNumber_wheelGraph_four`,
    `compoundCurlingNumber_wheelGraph_four` ($= 4$ at $n = 4$); `ladderGraph_connected`,
    `curlingNumber_ladderGraph_three` ($= 4$ at $n = 3$).
  - `CageGraphs.lean`: `robertsonGraph` (`robertsonGraph_connected`,
    `isRegularOfDegree_robertsonGraph`, `egirth_robertsonGraph`),
    `not_exists_four_regular_egirth_five_fin_17` (spectral disproof of a $4$-regular girth-$5$ graph
    on $17$ vertices), and the simple connected $(4, 5)$-cage `cageGraph45` (`cageGraph45_connected`,
    `isCage_cageGraph45`, `mooreBound_lt_curlingNumber_cageGraph45`,
    `curlingNumber_cageGraph45_ne_mooreBound`) satisfying `17 = mooreBound 4 5 < curlingNumber cageGraph45`.
- **Amended statements**:
  - `UnionsAndSubgraphs.lean`: `curlingNumber_wheelGraph` and `compoundCurlingNumber_wheelGraph`
    ($= n - 1$ for $n \ge 5$); `curlingNumber_ladderGraph_of_three_le` ($= \max(4, 2(n - 2))$ for
    $n \ge 3$) and `curlingNumber_ladderGraph` ($= 2(n - 2)$ for $n \ge 4$).
  - `CageGraphs.lean`: `curlingNumber_eq_card_of_isCage`,
    `compoundCurlingNumber_eq_curlingNumber_of_isCage`, universal Moore lower bounds
    `mooreBound_le_card_of_isCage`, `mooreBound_le_curlingNumber_of_isCage`, and
    `mooreBound_le_compoundCurlingNumber_of_isCage`, and exact Moore-bound evaluations for $C_n$,
    $K_{m+1}$, and $K_{m,m}$ (`curlingNumber_cycleGraph_eq_mooreBound`,
    `curlingNumber_top_succ_eq_mooreBound`,
    `curlingNumber_completeBipartiteGraph_self_eq_mooreBound`).

---

### 3. Boundary Multiplicity Conditions in Single-Edge Deletion (`Theorem 2.22`, `main.tex` lines 350–366)

- **Compiled statement (`arXiv:1506.00813v2`)**: For a graph $G$ with strictly decreasing distinct
  degrees $(d_1)^{t_1} \circ \dots \circ (d_l)^{t_l}$ and adjacent vertices $u, v$ of degree $d_j$
  with $t_j = t^*_j + 2 \ge 2$, Theorem 2.22 asserts $\mathrm{cn}^c(G - uv) \ge \mathrm{cn}^c(G)$ if
  $t^*_j \ge t_{j+1}$ and $\mathrm{cn}^c(G - uv) < \mathrm{cn}^c(G)$ if $t^*_j < t_{j+1}$.
- **Note**: Deleting $uv$ shifts two vertices from degree $d_j$ to degree $d_j - 1$ (which
  need not equal the next present degree $d_{j+1}$ when $m_G(d_j - 1) = 0$). Furthermore, because
  $\mathrm{cn}^c$ multiplies multiplicities only over degrees actually present in the graph, an
  empty run contributes factor $1$ rather than $0$:
  1. When $t_j = 2$ ($t^*_j = 0$), degree $d_j$ disappears completely in $G - uv$, contributing
     factor $1$ instead of $t^*_j = 0$.
  2. When $m_G(d_j - 1) = 0$ and $t^*_j = 1$ ($t_j = 3$), $G$ has factor $3 \cdot 1 = 3$ whereas
     $G - uv$ has factor $1 \cdot 2 = 2 < 3$ even though $t^*_j = 1 \ge 0$.
- **Lean counterexamples** (`UnionsAndSubgraphs.lean`):
  - `Papers.arxiv_1506_00813.bullGraph`: simple connected 5-vertex bull graph (whose edge-deleted
    subgraph `bullGraph - s(0, 1)` is $P_5$, also connected), with degree string
    $(3)^2 \circ (2)^1 \circ (1)^2$; here $t_1 = 2$ gives $t^*_1 = 0 < 1 = t_2$, yet
    $\mathrm{cn}^c(\mathrm{bullGraph}) = 4 < 6 = \mathrm{cn}^c(\mathrm{bullGraph} - s(0, 1))$
    (`bullGraph_connected`, `bullGraph_deleteEdge_connected`, `bullGraph_counterexample_tStar_zero`).
  - `⊤ : SimpleGraph (Fin 3)` ($K_3$, with $K_3 - s(0, 1) \cong P_3$ also connected): $t_1 = 3$
    gives $t^*_1 = 1 \ge 0 = m_{K_3}(1)$, yet $\mathrm{cn}^c(K_3 - s(0, 1)) = 2 < 3 =
    \mathrm{cn}^c(K_3)$ (`top_fin_three_deleteEdge_connected`,
    `compoundCurlingNumber_top_fin_three_gt_deleteEdge`).
- **Amended statements** (`UnionsAndSubgraphs.lean`):
  - `Papers.arxiv_1506_00813.compoundCurlingNumber_le_deleteEdge_iff`: exact universal criterion
    $(m_G(d) - 2 + 2) \max(m_G(d - 1), 1) \le \max(m_G(d) - 2, 1)(m_G(d - 1) + 2)$ valid for all
    multiplicities.
  - `Papers.arxiv_1506_00813.compoundCurlingNumber_le_deleteEdge_iff_of_three_le_of_pos` and
    `compoundCurlingNumber_deleteEdge_lt_iff_of_three_le_of_pos`: exact recovery of the paper's
    $t^*_j \ge s$ vs $t^*_j < s$ dichotomy whenever $m_G(d) \ge 3$ ($t^*_j \ge 1$) and
    $s = m_G(d - 1) \ge 1$ ($d_{j+1} = d_j - 1$).

---

### 4. Rasta Graph Compound Curling Numbers and Maximal Summand Sets (`Theorem 2.15`, `Lemma 2.17`, `Corollary 2.18`, `Illustration 2.19`, `Corollary 2.20`, `main.tex` lines 286–337)

- **Compiled statements (`arXiv:1506.00813v2`)**:
  1. Theorem 2.15 (`main.tex` lines 286–297) writes $\mathrm{cn}^c(G^{(l)}) =
     \prod_{i=1, i \ne 3}^l t_i$ (for $l \ne 3$) and $\mathrm{cn}^c(G^{(3)}) = t_2(t_1 + t_3)$.
  2. Lemma 2.17 (`main.tex` lines 307–312) states that for $n \ge 3$, the
     maximal $2$-term summand set is $\{\lfloor n/2 \rfloor + 1, \lfloor n/2 \rfloor\}$, and lines
     314–316 / Illustration 2.19 (`main.tex` line 329) obtain $\{14, 9, 7\}$ as the maximal $3$-term
     summand set for $n = 30$ by splitting $16 = 9 + 7$.
  3. Corollary 2.18 (`main.tex` lines 318–324) asserts that for every $n \ge 3$, there is a maximum
     defined length $l^* \ge 4$ whose Rasta graph $G^{(l^*)}$ maximizes $\mathrm{cn}^c(G^{(l)})$
     over all defined $l$-term summand sets of $n$.
  4. Corollary 2.20 (`main.tex` lines 332–337) states that $\mathrm{cn}^c(G^{(3)})$ for a $3$-term
     summand set is the minimum among $\mathrm{cn}^c(G^{(l)})$ over all $l$-term summand sets of
     $n$.
- **Discrepancies**:
  1. In Theorem 2.15, the subscript $i \ne 3$ is a typographical slip for the case condition
     $l \ne 3$ (Illustration 2.19 on line 329 multiplies all $l$ entries for $l = 4, 5, 6$, e.g.
     $9 \cdot 8 \cdot 7 \cdot 6 = 3024$). Moreover, while columns $2, \dots, l$ always have strictly
     decreasing degrees, for $l \ge 5$ the first column (degree $t_2$) can equal interior column
     $k + 1 \ge 4$ (degree $t_k + t_{k+2}$), merging their multiplicities into $t_1 + t_{k+1}$.
  2. In Lemma 2.17, $\{\lfloor n/2 \rfloor + 1, \lfloor n/2 \rfloor\}$ sums to $n + 1 \ne n$ when
     $n$ is even (and requires $n \ge 5$ for $t_2 > 1$). At $n = 30$, $\{11, 10, 9\}$ sums to $30$
     with product $990 > 882 = 14 \cdot 9 \cdot 7$, so greedy pairwise splitting does not always
     yield the product-maximizing $3$-term summand set under Definition 2.16.
  3. In Corollary 2.18, an $l$-term summand set with $t_l > 1$ requires $n \ge \frac{l(l+3)}{2}$
     ($n \ge 14$ for $l \ge 4$). Even for $n \ge 14$, the largest defined length need not maximize
     $\mathrm{cn}^c$: at $n = 27$, the unique $6$-term summand set $(7, 6, 5, 4, 3, 2)$ has a
     column-degree collision $6 = 4 + 2$ giving $\mathrm{cn}^c = 2400$, whereas the $5$-term summand
     set $(8, 7, 5, 4, 3)$ is collision-free with $\mathrm{cn}^c = 3360 > 2400$.
  4. In Corollary 2.20, the proof explicitly restricts to *maximal* $l$-term summand sets; over
     arbitrary summand sets at $n = 15$, $(13, 2)$ gives $\mathrm{cn}^c(G^{(2)}) = 26 < 36 \le
     \mathrm{cn}^c(G^{(3)})$ (e.g. $50$ on $(6, 5, 4)$).
- **Lean counterexamples and amended statements** (`RastaGraphs.lean`):
  - Theorem 2.15: counterexamples `compoundCurlingNumber_rastaGraph_9_8_7_6` ($= 3024 \ne 432$) and
    `compoundCurlingNumber_rastaGraph_7_6_4_3_2` ($n = 22, l = 5$, $\mathrm{cn}^c = 480 \ne 1008$
    and $\ne 252$); sharp formulas `compoundCurlingNumber_rastaGraph_of_four`,
    `compoundCurlingNumber_rastaGraph_of_no_collision`, and
    `compoundCurlingNumber_rastaGraph_of_collision`.
  - Lemma 2.17 & Illustration 2.19: `not_isSummandTuple_two_even`, `isMaximalSummandTuple_two_iff`
    (unique maximizer $(\lfloor n/2 \rfloor + 1, \lfloor (n-1)/2 \rfloor)$ for all $n \ge 5$),
    `isMaximalSummandTuple_three_iff` ($n \ge 9$), and `isMaximalSummandTuple_30_3` /
    `not_isMaximalSummandTuple_30_3_paper`.
  - Corollary 2.18: `not_exists_isSummandTuple_ge_four_of_le_13`, `counterexample_max_length_27`,
    and sharp amended theorem `exists_max_rasta_compoundCurlingNumber_ge_four` ($n \ge 14$).
  - Corollary 2.20: `counterexample_nonmaximal_three_min_15` and sharp amended theorem
    `compoundCurlingNumber_rastaGraph_three_lt_of_isMaximalSummandTuple` ($n \ge 9$, $l \ne 3$).

---

### 5. Hyperfactorial Quotient Formula for Set-Graphs (`Proposition 4.5`, `main.tex` lines 510–515)

- **Compiled statement (`arXiv:1506.00813v2`)**: Proposition 4.5 states that for the set-graph
  $G = G_{A^{(n)}}$ on a non-empty $n$-element set,
  $\mathrm{cn}^c(G) = \frac{1}{(n!)^{n+1}} \left(\prod_{i=1}^n i^i\right)^2 - 1$.
- **Note**: By Theorem 4.4, $\mathrm{cn}^c(G_{A^{(n)}}) = \prod_{i=1}^n \binom{n}{i}$, while
  the full Pascal row product satisfies $\prod_{i=0}^n \binom{n}{i} = \frac{H(n)^2}{(n!)^{n+1}}$
  with $H(n) = \prod_{i=1}^n i^i$. Omitting the $i = 0$ factor $\binom{n}{0} = 1$ from the product
  divides by $1$ rather than subtracting $1$, so the $- 1$ offset makes the formula $1$ too small
  for every $n \ge 1$.
- **Lean counterexample** (`SetGraphs.lean`):
  - `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph_fin2_ne_sub_one` (with connectedness
    in `setGraph_fin2_connected`): for $|A| = 2$, $G_A \cong K_3$ is a simple connected 3-vertex
    graph with $\mathrm{cn}^c(G_A) = 2$, whereas $H(2)^2 / (2!)^{2+1} - 1 = 16 / 8 - 1 = 1 \ne 2$
    (and `compoundCurlingNumber_setGraph_ne_hyperfactorial_div_sub_one` /
    `compoundCurlingNumber_setGraph_int_ne_sub_one` establish the disproof for every finite set $A$).
- **Amended statements** (`SetGraphs.lean`):
  - `Papers.arxiv_1506_00813.factorial_pow_mul_compoundCurlingNumber_setGraph`,
    `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph_eq_hyperfactorial_div`, and
    `Papers.arxiv_1506_00813.compoundCurlingNumber_setGraph_eq_prod_pow_div`:
    $\mathrm{cn}^c(G_A) = \frac{H(|A|)^2}{(|A|!)^{|A|+1}} =
    \frac{(\prod_{i=1}^{|A|} i^i)^2}{(|A|!)^{|A|+1}}$.

## Source & Attribution

- **Title**: *On the Curling Number of Certain Graphs*
- **Author(s)**: Johan Kok, Sudev Naduvath, Chithra Sudev
- **Copyright**: Copyright © 2015 Johan Kok, Sudev Naduvath, Chithra Sudev (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.00813 (`arXiv:1506.00813v2`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, illustrations, lemmas, propositions, theorems, and
corollaries in Sections 1–4 of `arXiv:1506.00813v2` under standard Lean axioms, with zero custom
axioms and zero external pillar assumptions. Section 5 of the paper consists solely of three open
research problems (`Problem 5.1`–`5.3`) posed for future work rather than theorem claims.

Where a statement in `arXiv:1506.00813v2` omits an arithmetic boundary condition, degree-collision
branch, Moore-graph existence condition, or partial subsequence interleaving, the formalization
provides both a compiling counterexample on simple finite connected graphs and the sharp repaired
theorem; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 1 (`main.tex` lines 76–99) & Section 2 (`main.tex` lines 101–171, 206–208) | `Papers/arxiv_1506_00813/Basic.lean` | Sequence curling number $\mathrm{cn}(S)$ and string factorizations (Definitions 1.1–1.2); graph curling number $\mathrm{cn}(G)$, curling subsequences, curling index $\vartheta(G)$, identity curling count $\mathrm{ic}(G)$ (Definitions 2.1–2.4), and compound curling number $\mathrm{cn}^c(G)$ (Definition 2.10); 7-vertex realization of Illustration 2.5 (`illustration25Graph`); exact curling-index formula (Theorem 2.6, plus $\mathrm{ic}(G) = 3$ counterexample `thm26CounterexampleGraph`); two-step proof of the Curling Number Conjecture on monotone degree sequences (Theorem 2.7). |
| Section 2 (`main.tex` lines 172–224, 237–250, 339–367) | `Papers/arxiv_1506_00813/UnionsAndSubgraphs.lean` | Similar identity subsequences and mergers (Definition 2.8); curling and compound curling numbers of vertex-disjoint graph unions `SimpleGraph.sigmaGraph` and `G ⊕g H` (Theorem 2.9, Proposition 2.12); regular graphs (Proposition 2.11), complete graphs $K_n$, complete bipartite graphs $K_{m,n}$, paths $P_n$, cycles $C_n$, wheels $W_n$, and ladders $L_n = P_n \square P_2$; single-edge deletion $G - uv$ on regular graphs (Proposition 2.21) and general graphs (Theorem 2.22, plus connected boundary counterexamples). |
| Section 2.1 item 7 (`main.tex` lines 225–232) | `Papers/arxiv_1506_00813/CageGraphs.lean` | $(m,n)$-cages (`IsCage`), universal Moore lower bounds `mooreBound_le_card_of_isCage` and `mooreBound_le_curlingNumber_of_isCage`, exact Moore-bound attainment for $(2, n)$-, $(m, 3)$-, and $(m, 4)$-cages ($C_n$, $K_{m+1}$, $K_{m,m}$), Robertson's 19-vertex $(4, 5)$ graph `robertsonGraph`, spectral impossibility of a $(4, 5)$-Moore graph on $17$ vertices (`not_exists_four_regular_egirth_five_fin_17`), and the connected $(4, 5)$-cage counterexample `mooreBound_lt_curlingNumber_cageGraph45`. |
| Section 2.1 (`main.tex` lines 252–338) | `Papers/arxiv_1506_00813/RastaGraphs.lean` | General $l$-term summand tuples and layered Rasta digraphs/graphs $G^{(l)}$ (Definition 2.13); complete-bipartite isomorphism $G^{(2)} \simeq K_{a,b}$ (Lemma 2.14); exact closed forms for $\mathrm{cn}^c(G^{(l)})$ across collision-free and colliding column degrees (Theorem 2.15); product-maximizing $l$-term summand tuples (Definition 2.16), parity-exact $2$- and $3$-term characterizations (Lemma 2.17), $n = 30$ benchmarks (Illustration 2.19), and extremal comparisons across summand lengths (Corollary 2.18, Corollary 2.20). |
| Section 3 (`main.tex` lines 368–478) | `Papers/arxiv_1506_00813/JacoGraphs.lean` | Fisher in-degree/reach recurrence; infinite order-$1$ Jaco digraph $J_\infty(1)$ on $\mathbb{N}_+$ and properties (i)–(iv) (Definition 3.1); finite Jaco graphs $J_n(1)$ and $J^*_n(1)$, table benchmarks (Illustration 3.2), monotonicity of $\mathrm{ic}(J^*_n(1))$ for $5 \le m \le n$, exact curling number $\mathrm{cn}(J^*_n(1)) = 3$ for $n \ge 5$ (Theorem 3.3), and sharp bounds $1 \le \mathrm{cn}(J^*_n(1)) \le 3$ for $n \ge 1$ (Corollary 3.4). |
| Section 4 (`main.tex` lines 479–526) | `Papers/arxiv_1506_00813/SetGraphs.lean` | Set-graphs $G_A$ on non-empty subsets of a finite set $A$ (Definition 4.1); odd vertex count $2^{|A|} - 1$ (Proposition 4.2); exact degree formula $2^{|A|} - 2^{|A| - |B|} - 1$ and equal-cardinality characterization (Theorem 4.3); exact curling number $\binom{|A|}{\lfloor |A|/2 \rfloor}$ and compound curling number $\prod_{i=1}^{|A|} \binom{|A|}{i}$ (Theorem 4.4); hyperfactorial quotient formula $H(|A|)^2 / (|A|!)^{|A|+1}$ (Proposition 4.5, repairing the $- 1$ offset); perfect-square characterization $\mathrm{IsSquare}(\mathrm{cn}^c(G_A)) \iff \mathrm{Odd}(|A|)$ via Bertrand's postulate (Theorem 4.6). |
| Umbrella | `Papers/arxiv_1506_00813.lean` | Public re-export of all six modules under `namespace Papers.arxiv_1506_00813`. |

## Highlights of Main Formalized Results

- **Equivalence of Sequence Curling Definitions**: `factorCurlingNumber_eq_seqCurlingNumber` proves
  that the maximum trailing exponent in a non-decreasing string factorization (Definition 1.2) coincides
  with the Chaffin–Linderman–Sloane–Wilks suffix curling number on every non-empty finite sequence.
- **Curling Subsequences and Curling Index**: `isCurlingSubsequence_iff` establishes a bijection
  between curling subsequences of a non-empty finite simple graph $G$ and non-empty duplicate-free
  lists over the $\mathrm{ic}(G)$ degrees of maximum multiplicity, yielding
  `curlingIndex_eq_sum` ($\vartheta(G) = \sum_{m=1}^{\mathrm{ic}(G)} m! \binom{\mathrm{ic}(G)}{m}$).
- **Curling Number Conjecture for Degree Sequences**: `satisfiesCurlingConjecture_degreeSeqAsc` and
  `satisfiesCurlingConjecture_degreeSeqDesc` prove that both the non-decreasing and non-increasing
  degree sequences of every finite non-empty graph reach curling number $1$ in at most two steps.
- **Moore Lower Bound and $(4, 5)$-Cages**: `mooreBound_le_curlingNumber_of_isCage` establishes the
  universal Moore lower bound $\mathrm{mooreBound}(m, n) \le \mathrm{cn}(G)$ for every $(m, n)$-cage,
  while `mooreBound_lt_curlingNumber_cageGraph45` combines Robertson's 19-vertex $(4, 5)$ graph with
  a Hermitian eigenvalue proof that no $(4, 5)$-Moore graph exists on $17$ vertices to exhibit a
  connected $(4, 5)$-cage strictly exceeding $\mathrm{mooreBound}(4, 5) = 17$.
- **Jaco Graphs $J^*_n(1)$**: Using the step dichotomy $r(i+1) - r(i) \in \{1, 2\}$ and the
  two-step lower bound $r(i+2) \ge r(i) + 3$ for $r(i) = 2i - d^-(v_i)$, `jacoGraph_identityCurlingSubsequences`
  proves $\mathrm{cn}(J^*_n(1)) = 3$ for every $n \ge 5$.
- **Set-Graphs and Bertrand's Postulate**: `isSquare_compoundCurlingNumber_setGraph_iff` combines
  symmetric Pascal-row pairings with `not_isSquare_centralBinom` (proved from Bertrand's postulate
  by isolating a prime $k < p \le 2k$ of valuation $1$ in $\binom{2k}{k}$) to prove that
  $\mathrm{cn}^c(G_A)$ is a perfect square if and only if $|A|$ is odd.
