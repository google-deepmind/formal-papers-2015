# Context-free Algorithms (`arXiv:1502.02328`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A `sorry`-free Lean 4 (`v4.36.0`) formalization of all compiled definitions, theorems, and
Algorithms 1–5 from Jonathan Graehl, *"Context-free Algorithms"* (`arXiv:1502.02328`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_1502_02328`.

All `\comment{...}` blocks in `main.tex` are compiled away by
`\newcommand\comment[1]{}` (`main.tex:43`) and are excluded from the compiled source scope.

## Source & Attribution

- **Title**: *Context-free Algorithms*
- **Author(s)**: Jonathan Graehl
- **Copyright**: Copyright © 2015 Jonathan Graehl (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1502.02328 (`arXiv:1502.02328v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| File | Scope (`main.tex`) |
| :--- | :--- |
| `Papers/arxiv_1502_02328/Trees.lean` | Sections 2.1–2.3: strings, multisets, labeled trees, paths, frontiers, mass substitution, yields, monadic strings |
| `Papers/arxiv_1502_02328/IndexedTrees.lean` | Section 2.3: indexed trees $T_\Sigma(X)$, `yieldN`, and substitution closure |
| `Papers/arxiv_1502_02328/RegularTreeGrammar.lean` | Section 2.4: wRTGs, leftmost derivations, derivation-tree grammars, and derivation bijection |
| `Papers/arxiv_1502_02328/Hypergraph.lean` | Section 2.5: ordered hypergraphs, restrictions, hyperpath-trees, wRTG equivalence, Mathlib CFG bridge |
| `Papers/arxiv_1502_02328/Reachability.lean` | Section 3 (Algorithms 1 & 3): `reachFrom`, `reachTo` (via `Cslib.Algorithms.Lean.DFS.dfs`), two-pass unweighted pruning |
| `Papers/arxiv_1502_02328/ViterbiInside.lean` | Section 3 (Algorithm 2): Knuth / Viterbi inside shortest hyperpath-tree algorithm and heap bounds |
| `Papers/arxiv_1502_02328/ViterbiOutside.lean` | Section 3 (Algorithm 4): Viterbi outside shortest outside-path algorithm, heap bounds, and complexity witness |
| `Papers/arxiv_1502_02328/BeamPruning.lean` | Section 3 (Algorithm 5): inside-outside utility decomposition and relative beam pruning |
| `Papers/arxiv_1502_02328/Witnesses.lean` | End-to-end intended-domain witnesses across Algorithms 1–5 and compiling `## Formalization Notes` witnesses |

## Upstream Reuse

- **`Mathlib.Computability.ContextFreeGrammar`**: bridged to ordered directed hypergraphs in
  `Papers.arxiv_1502_02328.cfgHypergraph`, `hyperpath_cfgHypergraph_iff_exists_derives`, and
  `hyperpath_cfgHypergraph_initial_iff` (`Hypergraph.lean`, witnessed in `cfgHypergraph_witness`).
- **`CslibFrontier.Algorithms.Lean.DFS.Basic`** (`Cslib.Algorithms.Lean.DFS.dfs`,
  `Cslib.Algorithms.Lean.DFS.mem_dfs_visited_iff`, `Cslib.Algorithms.Lean.DFS.outDegreeSum`):
  reused directly to implement and verify Algorithm 3 (`reachToWithAdj`, `reachTo`,
  `mem_reachToWithAdj_iff`, `reachToWithAdj_outDegreeSum_le` in `Reachability.lean`).

## Main Results

All declarations below reside in `namespace Papers.arxiv_1502_02328`.

### Section 2: Notation, Trees, wRTGs, and Ordered Hypergraphs

- **Strings & multisets (`main.tex:119-175`)**: `indexBySeq`, `length_indexBySeq`,
  `listToMultiset`, `count_listToMultiset`.
- **Labeled trees, paths, frontiers, and mass substitution (`main.tex:197-274`)**: `LabeledTree`,
  `TreePath`, `pathLex`, `LabeledTree.subtree`, `LabeledTree.paths`, `LabeledTree.labelAt`,
  `LabeledTree.rankAt`, `LabeledTree.labelAndRankAt`, `LabeledTree.pathsTo`,
  `LabeledTree.IsFrontier`, `LabeledTree.IsFrontierOf`, `LabeledTree.subst`,
  `LabeledTree.subst_comm`, `LabeledTree.massSubst`, `LabeledTree.massSubst_eq_foldl_subst`,
  `LabeledTree.leaves`, `LabeledTree.yieldFilter`, `LabeledTree.mstring`,
  `LabeledTree.mpathsRel`, `LabeledTree.mstrings`, `LabeledTree.subtreesAlong`,
  `LabeledTree.subtreesAlong_getElem?_eq_mpathsRel`.
- **Indexed trees $T_\Sigma(X)$ (`main.tex:200-206, 316`)**: `LabeledTree.IsIndexedTree`,
  `LabeledTree.indexedEmptyEquiv`, `LabeledTree.nontermPaths`, `LabeledTree.yieldN`,
  `LabeledTree.mem_nontermPaths_iff`, `LabeledTree.pairwise_nontermPaths`,
  `LabeledTree.unwrapTerminal`, `LabeledTree.isIndexedTree_subst`,
  `LabeledTree.nontermPaths_subst_terminal`.
- **Weighted regular tree grammars (`main.tex:276-322`)**: `RTGProduction`, `WeightedRTG`,
  `DerivHistory`, `historyWeight`, `IsLeftmost`, `SingleStepDerives`, `Derives`,
  `LeftmostDerives`, `derivationWeight`, `treeWeight`, `language`, `derivTreeGrammar`,
  `DerivTree`, `DerivTree.eval`, `DerivTree.toLeftmostHistory`,
  `DerivTree.toDerivTreeGrammar`, `DerivTree.weight_toDerivTreeGrammar`,
  `DerivTree.eval_toDerivTreeGrammar`, `DerivTree.leftmostDerives_derivTreeGrammar`,
  `derivTreeEquivLeftmostDerivation`, `derivTreeEquivLeftmostDerivation_weight`,
  `derivTreeEquivLeftmostDerivation_eval`.
- **Ordered hypergraphs, hyperpath-trees, and grammar reductions (`main.tex:353-446`)**:
  `OrderedHypergraph`, `OrderedHypergraph.HasNonemptyTails`, `OrderedHypergraph.restrict`,
  `OrderedHypergraph.IsClosedSub`, `OrderedHypergraph.subhypergraph`,
  `OrderedHypergraph.projectedAdj`, `OrderedHypergraph.revProjectedAdj`, `Hyperpath`,
  `HyperpathTree`, `hyperpath_iff_nonempty_tree`, `HyperpathTree.costGen`,
  `HyperpathTree.exists_minimal_costGen`, `HyperpathTree.additiveCost`,
  `HyperpathTree.UsesVertex`, `HyperpathTree.UsesEdge`,
  `HyperpathTree.edgeMonadicStrings`, `HyperpathTree.edgeMonadicString_to_projectedPath`,
  `wrtgHypergraph`, `wrtgEdgeLength`, `wrtgHypergraphEquivDerivTree`,
  `wrtgHypergraph_cost_eq_neg_log_weight`, `cfgHypergraph`,
  `hyperpath_cfgHypergraph_iff_exists_derives`, `hyperpath_cfgHypergraph_initial_iff`.

### Section 3: Pruning Along a Hyperpath-Tree (Algorithms 1–5)

- **Algorithm 1 (`main.tex:469-522`, `reachFrom`)**:
  - `reachFromWithAdj_mem_iff_hyperpath`, `reachFrom_mem_iff_hyperpath`: exact forward
    hyperpath reachability (`v ∈ (reachFrom H X).reached ↔ Hyperpath H X v`) under
    `H.HasNonemptyTails`.
  - `reachFromWithAdj_steps_le`, `reachFrom_steps_le`: linear $O(t)$ step bound
    (`steps ≤ ∑ e, (H.tails e).toFinset.card ≤ ∑_e |T_e|`).
- **Algorithm 2 (`main.tex:524-628`, `viterbiInside` / Knuth's algorithm)**:
  - `IsSuperior`, `isSuperior_additiveCostFn`, `isSuperior_weightedLinear`, `CostLowerBound`,
    `additiveLowerBound`, `trivialLowerBound`.
  - `viterbiInsideWithAdj_beta_eq_insideCost`, `viterbiInside_beta_eq_insideCost`: exact
    convergence to semantic `insideCost` for all `IsSuperior` cost functions and valid
    `CostLowerBound` oracles under `H.HasNonemptyTails`.
  - `viterbiInsideWithAdj_pred_optimal_tree`, `viterbiInside_pred_optimal_tree`,
    `exists_optimal_hyperpathTree`: every reachable vertex admits an optimal hyperpath-tree
    (unconditionally for finite hypergraphs in `exists_optimal_hyperpathTree`, and following the
    returned predecessor map `pred` ($\pi$) in Algorithm 2 under `HasNonemptyTails`).
  - `viterbiInsideWithAdj_op_bounds`, `viterbiInside_op_bounds`: exact priority-queue
    operation counts (`extractCount ≤ |V|`, `insertCount ≤ |V|`, `decreaseKeyCount ≤ |E|`,
    `edgeTouchCount ≤ ∑ e, (H.tails e).toFinset.card`), giving $O(m \lg n + t)$ with a binary
    heap and $O(n \lg n + t)$ with a Fibonacci heap.
- **Algorithm 3 & Two-Pass Unweighted Pruning (`main.tex:630-694`, `reachTo`)**:
  - `mem_reachToWithAdj_iff`, `mem_reachTo_iff_exists_tree_using`: backward DFS via
    `Cslib.Algorithms.Lean.DFS.dfs` computes the exact set of vertices participating in some
    hyperpath-tree ending at `y`, with linear edge-traversal count `reachToWithAdj_outDegreeSum_le`.
  - `unweightedPruneVertices`, `unweightedPruneEdges`, `unweightedPrune_isClosedSub`,
    `mem_unweightedPruneVertices_iff`, `mem_unweightedPruneEdges_iff`,
    `unweightedPruneEquivTrees`, `unweightedPrune_minimal`, `twoPassUnweightedPrune_eq`:
    forward-then-backward pruning produces the unique smallest closed subhypergraph preserving
    all hyperpath-trees $X \leadsto_H y$.
- **Algorithm 4 (`main.tex:696-820`, `viterbiOutside`)**:
  - `OutsidePath`, `OutsidePath.weight`, `outsideCost`, `costExcept`.
  - `viterbiOutsideWithAdj_alpha_eq_outsideCost`, `viterbiOutside_alpha_eq_outsideCost`: exact
    convergence to `outsideCost H length beta y`.
  - `viterbiOutsideWithAdj_psi_optimal_path`, `viterbiOutside_psi_optimal_path`,
    `exists_optimal_outsidePath`: every outside-reachable vertex admits an optimal `OutsidePath`
    following the returned successor map `psi` ($\psi$).
  - `viterbiOutsideWithAdj_op_bounds`, `viterbiOutside_op_bounds`: exact priority-queue
    operation counts (`extractCount ≤ |V|`, `insertCount ≤ |V|`, `decreaseKeyCount ≤ ∑_e |T_e|`,
    `edgeTouchCount ≤ ∑_e |T_e|`), establishing $O(n \lg n + t)$ with a Fibonacci heap and
    $O(t \lg n)$ with a binary heap.
- **Inside-Outside Decomposition & Algorithm 5 (`main.tex:708-736, 822-874`,
  `pruneRelativelyUseless`)**:
  - `vertexUtility_eq_iInf_cost`, `edgeUtility_eq_iInf_cost`, `exists_optimal_tree_using_vertex`,
    `exists_optimal_tree_using_edge`, `insideCost_le_vertexUtility`,
    `vertexUtility_eq_insideCost_iff`: exact equivalence (unconditional on `HasNonemptyTails`)
    between $\gamma[v] = \beta[v] + \alpha[v]$ (resp.
    $\gamma[e] = l_e + \alpha[h_e] + \sum_j \beta[t_{e,j}]$) and the minimum cost of a
    hyperpath-tree $X \leadsto_H y$ using $v$ (resp. $e$).
  - `beamPrune_isClosedSub`, `beamPrune_preserves_nearShortest`, `beamPrune_minimal`,
    `pruneRelativelyUselessWithLists`, `pruneRelativelyUselessWithLists_spec`,
    `pruneRelativelyUseless_endToEnd`: Algorithm 5 executes the four linear passes over vertices
    and hyperarcs in $O(n + t)$ steps (`steps = 2|V| + 2|E| + ∑_e |T_e|`) and yields the
    unique smallest closed subhypergraph preserving every hyperpath-tree $X \leadsto_H y$ of
    cost $\le \beta[y] + \delta$.
- **Intended-domain witnesses**: `endToEnd_pipeline_witness`, `massSubst_witness`,
  `cfgHypergraph_witness`.

## Formalization Notes

Six minor discrepancies in the compiled text of `main.tex`
(`arXiv:1502.02328`) were identified and resolved during formalization; each note is paired with
a compiling witness under standard Lean axioms:

1. **wRTG hyperpath cost sign (`main.tex:436-437`)**: Line 436 defines each hyperarc length as
   $l_e = -\ln w$, whereas the following sentence (`main.tex:437`) states that the path cost is
   "the $\ln$ of the weight" rather than $-\ln(\text{weight})$. We formalize the exact identity
   `Papers.arxiv_1502_02328.wrtgHypergraph_cost_eq_neg_log_weight` and verify the sign
   distinction on a $w = 1/2$ grammar in
   `Papers.arxiv_1502_02328.neg_log_sign_counterexample`.
2. **Nonempty-tail hyperarcs and the sink-$\omega$ convention (`main.tex:498-505, 599-604`)**:
   Algorithms 1 and 2 trigger hyperarcs exclusively from adjacency lists `Adj[x_j]` indexed by
   tail vertices, so a hyperarc with empty tail list `T_e = []` is never enqueued or relaxed.
   The paper's wRTG/CFG reduction introduces a dedicated source vertex $\omega$ so every hyperarc
   has a nonempty tail (`Papers.arxiv_1502_02328.OrderedHypergraph.HasNonemptyTails`). Without
   that precondition, semantic reachability and inside cost diverge from Algorithms 1 and 2, as
   witnessed in `Papers.arxiv_1502_02328.reachFrom_emptyTail_counterexample`.
3. **Knuth superiority requires monotonicity (`main.tex:553-555`)**: The footnote describing
   Knuth's superior functions states only inflationarity $f(x_1,\dots,x_k) \ge x_i$, omitting
   coordinatewise monotonicity (Knuth 1977). Inflationarity alone fails optimal substructure,
   witnessed in `Papers.arxiv_1502_02328.inflationary_without_monotone_counterexample`. We
   state Algorithm 2 under Knuth's full superiority condition
   `Papers.arxiv_1502_02328.IsSuperior`.
4. **Backward reachability formula, Algorithm 3 loop, and pass ordering
   (`main.tex:642, 646-651, 687`)**: The prose characterization
   $\{ v \in V' \mid \exists F \supseteq \{v\}: F \leadsto_{G'} y \}$ (`main.tex:642`) holds
   trivially for every vertex $v$ via $F = \{v, y\}$ (witnessed in
   `Papers.arxiv_1502_02328.literal_reachTo_formula_counterexample`); the intended condition is
   existence of a hyperpath-tree $F \leadsto_{G'} y$ actually using $v$
   (`Papers.arxiv_1502_02328.mem_reachTo_iff_exists_tree_using`). Algorithm 3's pseudocode
   (`main.tex:687`) also omits the outer iteration over hyperarcs with head $h_i = y$. Moreover,
   running forward reachability before backward reachability is essential: reversing the two
   passes can leave useless vertices reachable, witnessed in
   `Papers.arxiv_1502_02328.unweightedPrune_order_essential`.
5. **`ViterbiOutside` prose, pseudocode, and binary-heap complexity
   (`main.tex:778, 781, 794, 807, 809`)**:
   - Line 778 writes $\alpha[v] = \beta[y] - \beta[v]$; in general
     $\alpha[v] + \beta[v] = \gamma[v] \ge \beta[y]$, with equality iff $v$ lies on a shortest
     hyperpath-tree (`Papers.arxiv_1502_02328.vertexUtility_eq_insideCost_iff`), witnessed in
     `Papers.arxiv_1502_02328.outsideCost_ne_inside_sub_counterexample`.
   - In Algorithm 4's pseudocode, line 794 appends `{x_j}` instead of hyperarc index `{i}` to
     `Adj⁻¹[h_i]`, line 809 checks `α[h_i] = ∞` instead of `α[t] = ∞`, and line 807 computes
     `c - β[t]` (which risks $\infty - \infty$ when a tail has $\beta = \infty$; we avoid
     subtraction via direct sibling summation `Papers.arxiv_1502_02328.costExcept`).
   - Line 781 cites binary-heap complexity $O(m \lg n + t)$ alongside Fibonacci-heap
     $O(n \lg n + t)$. Because relaxing a single hyperarc of arity $k$ can trigger a
     `DECREASE-KEY` for each of its $k$ tail vertices, a hypergraph with constant $m = 2$
     hyperarcs of arity $k$ performs $k$ `DECREASE-KEY` calls (witnessed for all $k \ge 1$ in
     `Papers.arxiv_1502_02328.viterbiOutside_decreaseKey_unbounded_over_m`). Thus the binary
     heap bound is $O(t \lg n)$ while the Fibonacci heap bound remains $O(n \lg n + t)$
     (`Papers.arxiv_1502_02328.viterbiOutside_op_bounds`).
6. **Beam pruning when the target $y$ is unreachable (`main.tex:861, 869`)**: When
   $\beta[y] = \infty$, the literal test $\gamma[x] \le \beta[y] + \delta$ evaluates
   $\infty \le \infty$ to `true` for every vertex and hyperarc. Adding the finiteness guard
   $\gamma[x] < \infty \wedge \gamma[x] \le \beta[y] + \delta$ agrees verbatim whenever
   $X \leadsto_H y$ (`mem_beamPruneVertices_iff_of_lt_top`, `mem_beamPruneEdges_iff_of_lt_top`)
   and returns $\emptyset$ when $y$ is unreachable, witnessed in
   `Papers.arxiv_1502_02328.beamPrune_unreachable_target_counterexample`.
