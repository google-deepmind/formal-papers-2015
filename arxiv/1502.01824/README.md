# Competition Graphs of Jaco Graphs and the Introduction of the Grog Number of a Simple Connected Graph

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Johan Kok, Susanth C, and Sunny Joseph Kalayathankal, *"Competition Graphs of Jaco Graphs and the Introduction of the Grog Number of a Simple Connected Graph"* (`arXiv:1502.01824v2`, [arXiv:1502.01824](https://arxiv.org/abs/1502.01824)), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

> **Status & Refutation Notice**: All sound definitions, constructions, lemmas, propositions, and corollaries from `main.tex` (`arXiv:1502.01824v2`) are formalized in full inside `namespace Papers.arxiv_1502_01824`, together with sharp repairs and verified counterexamples for **Definition 2.2** (greedy-strategy equivalence), **Proposition 2.4** (the vertex-squeezing branch), and **Corollary 2.8**. **Theorem 2.6** (`main.tex:267-269`) is irreparably false under its standing hypotheses (`K_3` and every cycle `C_n` for `n >= 3`, including `C_4` which contains an induced `P_3`, have constant oriented grog number across all orientations and vertex labellings) and is formally disproved in `Papers.arxiv_1502_01824.not_theorem_2_6`; no subsequent result in the paper depends on Theorem 2.6. See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Competition Graphs of Jaco Graphs and the Introduction of the Grog Number of a Simple Connected Graph*
- **Author(s)**: Johan Kok, Susanth C, Sunny Joseph Kalayathankal
- **Copyright**: Copyright © 2015 Johan Kok, Susanth C, Sunny Joseph Kalayathankal (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1502.01824 (`arXiv:1502.01824`, `arXiv:1502.01824v2`); arXiv math.CO (2015)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_1502_01824.lean](Papers/arxiv_1502_01824/) — root export importing all five paper modules.
- [JacoCompetition.lean](Papers/arxiv_1502_01824/JacoCompetition.lean) — competition graphs (`competitionGraph`) on `PaperLib.Combinatorics.Digraph.Basic`, infinite and finite order-`1` Jaco digraphs (`jacoInfDigraph`, `jacoDigraph`), structural degree/indegree/outdegree lemmas, and **Theorem 1.1** (`competitionGraph_jacoDigraph_eq_bot` for `n <= 4`, `competitionGraph_jacoDigraph` for `n >= 5`).
- [GrogAlgorithm.lean](Papers/arxiv_1502_01824/GrogAlgorithm.lean) — formalization of the Grog algorithm (`GrogState`, `initState`, `IsValidMove`, `applyMove`, `IsExitState`, `runMoves`, `IsValidStrategy`), **Observations 1–2** (`grog_terminates`, `exists_validStrategy`, `grog_deterministic`), **Definitions 2.1–2.3** (`residualPop`, `orientedGrogNumber`, `grogNumber`), exact valid-arc-set and degree-bounded subgraph characterizations (`orientedGrogNumber_eq_sub_two_mul_sSup`, `orientedGrogNumber_eq_sub_two_mul_sSup_simpleGraph`), **Lemmas 2.1–2.3** (`exists_zero_and_pos_residualPop`, `residualPop_even_iff`, `predatorArcCount_eq`, `predatorArcCount_eq_div_two`), and the 7-vertex `Gadget 7` counterexample refuting greedy-strategy equivalence (`not_greedyGrogNumber_eq_orientedGrogNumber`).
- [PathsAndCycles.lean](Papers/arxiv_1502_01824/PathsAndCycles.lean) — Grog numbers of paths (`SimpleGraph.pathGraph n`) and cycles (`SimpleGraph.cycleGraph n`): **Proposition 2.4** end-extension branch (`path_end_extension_residualPop`) and sharp squeezing repair (`path_squeeze_extension_residualPop`), **Corollary 2.5** (`grogNumber_pathGraph`, `grogNumber_pathGraph_succ`), **Proposition 2.7** (`cycle_extension_residualPop`, `cycleGraph_orientedGrogNumber`, `grogNumber_cycleGraph`), and **Corollary 2.8** disproof (`not_cycle_from_path_minus_two`) and sharp dichotomy (`cycle_from_path_residualPop_repaired`).
- [ExamplesAndRefutations.lean](Papers/arxiv_1502_01824/ExamplesAndRefutations.lean) — **Proposition 2.4** `+ n` squeezing counterexample and disproof (`path_squeeze_plus_n_counterexample_forall`, `not_path_squeeze_plus_n_three`, `not_path_squeeze_plus_n`), all 12 cases of **Example 1** (`example1_orientedGrogNumber`, `grogNumber_pathGraph_three`), and **Theorem 2.6** refutation and standing-hypothesis non-vacuity (`not_theorem_2_6`, `not_theorem_2_6_on_cycleGraph`, `theorem_2_6_standing_hypotheses_nonvacuous`).
- [JacoGrog.lean](Papers/arxiv_1502_01824/JacoGrog.lean) — Jaconian vertex `jaconianVertex` of `J_n(1)` (`jaconianVertex_add_outDegree_mem`, `jaconianVertex_degree_eq`, `jaconianVertex_is_smallest_maxDegree`), recursive arc-count identity (`jacoDigraph_arcCount_succ`), **Lemma 2.9** (`two_mul_jaconianIdx_ge`), **Proposition 2.10** (`orientedGrogNumber_jacoDigraph`, `grogNumber_jacoGraph`, `orientedGrogNumber_jacoDigraph_succ`, `grogNumber_jacoGraph_succ`), and **Corollary 2.11** (`grogNumber_jacoGraph_lt_succ`, `orientedGrogNumber_jacoDigraph_lt_succ`).
- [Formalization Notes](#formalization-notes) — detailed errata log covering Theorem 2.6 and the three repaired claims.

## Scope, Open Problems, and Canonical Carriers

- **Canonical carriers**: Built directly on Mathlib's `SimpleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, and `Digraph`, together with `PaperLib.Combinatorics.Digraph.Basic` (`Digraph.IsOrientationOf`, `Digraph.outDegree`, `Digraph.inDegree`, `Digraph.arcCount`, `SimpleGraph.exists_isOrientationOf`).
- **Axioms**: Verified exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open Problems 1–4** (`main.tex:335-338`): Open problems 1–3 ask to formalize Observation 1, Observation 2, and the Grog algorithm; all three are directly addressed by `GrogAlgorithm.lean`. Open problem 4 asks for the exact cardinality `|S(G^->)|` and algorithmic complexity of computing it, which is left as an exploratory open question in the source paper.
- **Note on Example 1 symmetry factor** (`main.tex:110, 240`): The prose formula `1/2 * n! * 2^epsilon(G)` in `main.tex:110` reflects the left-right reversal symmetry (`|Aut(P_n)| = 2`) used in Example 1 (`12` distinct labelled orientations of `P_3` up to reversal), whereas a general asymmetric graph has `n! * 2^epsilon(G)` labelled orientations.

## Formalization Notes

This document records mathematical discrepancies found in the compiled source `main.tex` (`arXiv:1502.01824v2`) during Lean 4 formalization, together with their verified counterexamples and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2.6 — Negated as Stated

- **Source location**: Theorem 2.6, `main.tex:267-282` (`arXiv:1502.01824v2`).
- **Claimed statement**: For every finite simple connected graph `G` on `n >= 3` vertices, there exist two distinct pairs `(o_i, G_{o_i}^->)` and `(o_j, G_{o_j}^->)` (over orientations and vertex labellings/indices) with `g(G_{o_i}^->) != g(G_{o_j}^->)`.
- **Mathematical issue**:
  1. Every cycle graph `C_n` (`n >= 3`) is 2-regular. Under any orientation `D` and any vertex indexing `ι`, the vertex `v_1` (initial population `1`) has degree `2`, while every other vertex has initial population at least `2` and degree `2`. Consequently, every valid exit arc set uses exactly `n - 1` arcs, and `orientedGrogNumber D ι = n * (n + 1) / 2 - 2 * (n - 1)` is strictly constant across all orientations and all vertex labellings.
  2. In particular, `K_3 = C_3` has constant `orientedGrogNumber = 2` (and also lacks an induced `P_3`, contrary to line 271 of the proof), and `C_4` has constant `orientedGrogNumber = 4` despite containing an induced `P_3`.
- **Lean verification**:
  - `Papers.arxiv_1502_01824.orientedGrogNumber_completeThree` (`ExamplesAndRefutations.lean`): proves `orientedGrogNumber D ι = 2` for every orientation and indexing of `K_3`.
  - `Papers.arxiv_1502_01824.not_theorem_2_6_on_cycleGraph` (`ExamplesAndRefutations.lean`): proves `orientedGrogNumber D₁ ι₁ = orientedGrogNumber D₂ ι₂` for every `C_n` (`n >= 3`).
  - `Papers.arxiv_1502_01824.theorem_2_6_standing_hypotheses_nonvacuous` (`ExamplesAndRefutations.lean`): establishes joint non-vacuity of all standing hypotheses on both `K_3` and `C_4` (including an induced `P_3` witness in `C_4`).
  - `Papers.arxiv_1502_01824.not_theorem_2_6` (`ExamplesAndRefutations.lean`): disproves the universal statement under standard Lean axioms.
- **Downstream impact**: None. No subsequent definition, lemma, proposition, or corollary in the paper depends on Theorem 2.6; Proposition 2.7, Corollary 2.8, Lemma 2.9, Proposition 2.10, and Corollary 2.11 are all formalized.

### 2. Definition 2.2 — Greedy Equivalence Repaired

- **Source location**: Definition 2.2, `main.tex:104-106` (`arXiv:1502.01824v2`).
- **Claimed statement**: Defines `g(G^->) = min_{s_k in S(G^->)} r_{s_k}(G^->)` and states that this equals `min_{gs_k} r_{gs_k}(G^->)` over greedy strategies alone (where each move at a chosen vertex uses the maximum available number of out-arcs).
- **Mathematical issue**: Greedy moves at an intermediate vertex `u` can exhaust `pop(u)` on arcs entering sinks, blocking incoming arcs into `u` that are needed for a globally maximum valid arc set.
- **Counterexample & resolution**:
  - `Papers.arxiv_1502_01824.gadget7Digraph` (`GrogAlgorithm.lean`): a connected 7-vertex oriented graph with 12 arcs where `orientedGrogNumber = 10` (attained via a 9-arc non-greedy strategy) while `greedyGrogNumber = 12` (every greedy strategy gets at most 8 arcs).
  - `Papers.arxiv_1502_01824.not_greedyGrogNumber_eq_orientedGrogNumber` (`GrogAlgorithm.lean`): disproves the claimed equality over finite connected simple graphs with `2 <= |V|`.
  - **Repair**: Define `orientedGrogNumber` strictly as the minimum over all valid strategies `IsValidStrategy` (`GrogAlgorithm.lean`), matching the primary clause of Definition 2.2; `greedyGrogNumber` is defined separately for comparison. All downstream characterizations (`orientedGrogNumber_eq_sub_two_mul_sSup` and Section 2.2–2.3 results) hold for `orientedGrogNumber`.

### 3. Proposition 2.4 (Squeezing Branch) — Repaired

- **Source location**: Proposition 2.4, second display, `main.tex:146-154` (proof lines `194-230`, `arXiv:1502.01824v2`).
- **Claimed statement**: When extending `P_n^->` (`n >= 3`) to `P_{n+1}^->` by squeezing the new vertex `v_{n+1}` between two adjacent vertices `v_p, v_q`, the residual population satisfies `r_{s_k^*}(P_{n+1}^->) = r_{s_k}(P_n^->) + n` if and only if `v_p = v_1` or `v_q = v_1`, and `+ (n - 1)` otherwise.
- **Mathematical issue**: Inserting `v_{n+1}` between `v_p` and `v_q` preserves the degrees of all original vertices `v_1, ..., v_n` of `P_n`, while `v_{n+1}` itself becomes an internal vertex of degree `2` with `initPop = n + 1 >= 4`. Thus `v_1` is an endpoint of `P_{n+1}` if and only if it was already an endpoint of `P_n`, and the maximum number of usable predator arcs always increases by exactly `1`, regardless of whether `v_1 in {v_p, v_q}`. Consequently, `residualPop` always increases by `(n + 1) - 2 = n - 1`.
- **Lean verification**:
  - `Papers.arxiv_1502_01824.path_squeeze_plus_n_counterexample_forall` and `not_path_squeeze_plus_n_three` (`ExamplesAndRefutations.lean`): construct explicit squeezing extensions with `v_p = v_1` (preserving the original orientation on untouched edges) for every `n >= 3` (and `n = 3` explicitly) where every valid strategy `strat'` increases `residualPop` by `n - 1` rather than `n`.
  - `Papers.arxiv_1502_01824.not_path_squeeze_plus_n` (`ExamplesAndRefutations.lean`): refutes the claimed `+ n` iff branch under all hypotheses (including edge-orientation compatibility and existential quantification over `strat'`).
  - `Papers.arxiv_1502_01824.path_squeeze_extension_residualPop` (`PathsAndCycles.lean`): proves the sharp repaired identity `residualPop D' ι' strat' = residualPop D ι strat + (n - 1)` unconditionally for all valid squeezing extensions.

### 4. Corollary 2.8 — Repaired

- **Source location**: Corollary 2.8, `main.tex:296-301` (`arXiv:1502.01824v2`).
- **Claimed statement**: For a cycle `C_n` (`n >= 3`) obtained from a path `P_n` by orienting the edge `v_p v_q` between the path endpoints `v_p, v_q`, `r_{s_k^*}(C_n^->) = r_{s_k}(P_n^->) - 2`.
- **Mathematical issue**: When `v_1` is an endpoint of `P_n` (`v_1 in {v_p, v_q}`), closing `P_n` into `C_n` raises the degree of `v_1` from `1` to `2`. Because `v_1` has initial population `1`, at most one of its two incident edges can be used in any valid arc set, so the maximum arc count remains `n - 1` (just as on `P_n`) and the residual population does not decrease by `2`—it stays unchanged. Only when `v_1` is an internal vertex of `P_n` does closing the endpoints yield an extra usable predator arc and reduce the residual population by `2`.
- **Lean verification**:
  - `Papers.arxiv_1502_01824.not_cycle_from_path_minus_two` (`PathsAndCycles.lean`): refutes the unrestricted `- 2` formula on `(P_3, C_3)` with `v_1` at an endpoint across all valid strategies `strat_C` (`residualPop = 2` on both, not `2 - 2 = 0`).
  - `Papers.arxiv_1502_01824.cycle_from_path_residualPop_repaired` (`PathsAndCycles.lean`): proves the exact dichotomy `if isPathEndpoint v_1 then residualPop D_P ι strat_P else residualPop D_P ι strat_P - 2`.
