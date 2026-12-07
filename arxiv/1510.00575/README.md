# Construction of Directed Assortative Configuration Graphs (`arXiv:1510.00575v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of *Construction of Directed Assortative Configuration Graphs* by Philippe Deprez and Mario V. Wüthrich (`arXiv:1510.00575v2`).

## Formalization Notes

The notes below record four compiled-source discrepancies identified while formalizing Philippe Deprez and Mario V. Wüthrich, *Construction of Directed Assortative Configuration Graphs* (`arXiv:1510.00575v2`, `Final.tex`). Each item is accompanied by a compiling Lean counterexample on genuine model carriers and a sharp amended theorem in [`Errata.lean`](Papers/arxiv_1510_00575/Errata.lean) (`namespace Papers.arxiv_1510_00575`).

---

### 1. Minimum over all $j \in [J]_1$ vs. positive-marginal support in the proof of Lemma 5.1

- **Source location**: `Final.tex`, Section 5, proof of Lemma 5.1 (lines 1326–1330 and 1382–1386).
- **Note**: After noting that on $A_N$ the number of nodes of in-degree $j_v \in [J]_1$ is at least $\max\{1, p_{j_v}^- N' - p_{j_v}^- N^\delta / 2\}$, the proof bounds the expectations $\mathbb{E}[S_N \mid A_N]$ and $\mathbb{E}[M_N \mid A_N]$ by taking the minimum in the denominator over **all** $j \in [J]_1$:
  $$\frac{N K}{\max\{1, \min_{j \in [J]_1} \{p_j^- N' - p_j^- N^\delta / 2\}\}} \qquad \text{and} \qquad \frac{N^2 K^2}{\max\{1, \min_{j \in [J]_1} \{p_j^- N' - p_j^- N^\delta / 2\}\}^2}.$$
  However, the standing assumptions require only $z = \sum_{j \in [J]_0} j p_j^- > 0$, not $p_j^- > 0$ for every $j \in [J]_1$. Whenever $J \ge 2$ and some $j_0 \in [J]_1$ has $p_{j_0}^- = 0$, the term for $j_0$ vanishes identically, so $\min_{j \in [J]_1}\{p_j^- N' - p_j^- N^\delta / 2\} \le 0$ (and equals $0$ for all large $N$ when $\delta < 1$). Consequently, $\max\{1, \min_{j \in [J]_1}\{\cdots\}\} = 1$, and the stated upper bounds $N K$ and $N^2 K^2$ diverge to $+\infty$ as $N \to \infty$ instead of staying uniformly bounded.
- **Lean counterexample & adjusted formulation (`Errata.lean`)**:
  - Counterexample: `erratum1_all_j_min_eq_zero_and_unbounded` constructs $J = 2, K = 1$ with $P(2, 1) = P(0, 1) = 1/2$ and $Q = \delta_{(1, 2)}$ (so $p_1^- = 0$, $p_2^- = 1/2$, $z = 1$, and `(C1)`–`(C2)` hold), proving that the minimum over all $j \in [2]_1$ is $\le 0$ for all $N$ (and $0$ eventually) and that the stated upper bound diverges to $+\infty$.
  - Repair: Restricting the minimum to the nonempty positive-marginal support $S_P^- = \{j \in [J]_1 : p_j^- > 0\}$ (`erratum1Support P`, nonempty by `erratum1Support_nonempty`) covers every Step 1 sampled edge, since any edge sampled in Step 1 arriving at in-degree $j \in [J]_1$ satisfies $q_j^- = j p_j^- / z > 0$ and hence $p_j^- > 0$. By contrast, Step 2 can add up to $K^2$ artificial edges of type $(k, 1)$ arriving at added $(1, 0)$ nodes even when $p_1^- = 0$; `ErasedGraph.lean` bounds those edges separately via `card_edges_outside_erratum1Support_le` (contributing constant $K^2$ and $2 K^3$ terms to the self-loop and multiple-edge bounds, respectively). Over $S_P^-$, the denominator `erratum1SupportMin` is eventually $\ge c N$ for a constant $c > 0$, giving uniform upper bounds for all large $N$ (`erratum1_support_min_eventually_pos_and_bounded`, used in `ErasedPerturbation.lean` to prove Lemma 5.1).

---

### 2. Non-integer sample-size decomposition in Appendix A

- **Source location**: `Final.tex`, Appendix A (line 1849).
- **Note**: For the out-out edge-type variation $(k_e, k'_e)$, Appendix A specifies choosing $N \in \mathbb{N}$ large enough that there exists $N' \in \mathbb{N}$ satisfying
  $$N = N' + 2(1 + z)\lceil N^\delta \rceil + K^2.$$
  Because the mean degree $z = \sum_{k \in [K]_0} k p_k^+$ is a general positive real number (not necessarily an integer or half-integer), $2(1 + z)\lceil N^\delta \rceil$ need not be an integer, in which case no $N' \in \mathbb{N}$ can satisfy the identity exactly.
- **Lean counterexample & adjusted formulation (`Errata.lean`, `EdgeVariations.lean`)**:
  - Counterexample: `erratum2_non_integer_sample_size_counterexample` takes $J = 1, K = 1$ with $P(1, 1) = 1/3$, $P(0, 0) = 2/3$, and $Q = \delta_{(1, 1)}$ ($z = 1/3$), showing that at $\delta = 3/4$ and $N = 1$, $2(1 + z)\lceil N^\delta \rceil + K^2 = 11/3 \notin \mathbb{Z}$, so no $N' \in \mathbb{N}$ exists.
  - Repair: Combining integer rounding with the corrected factor of $4$ from Note 3 below, replacing $2(1 + z)\lceil N^\delta \rceil$ by the integer expression $2\lceil N^\delta \rceil + 4\lceil z \lceil N^\delta \rceil \rceil$ (`erratumVarNPrime` in `Errata.lean`, `varNPrime` in `EdgeVariations.lean`) dominates the Step 2–3 node buffer $K^2 + 2\lceil N^\delta \rceil + 4 z \lceil N^\delta \rceil$ unconditionally via `Nat.le_ceil` and admits an exact natural-number solution $N' \ge 1$ for all sufficiently large $N$ (`erratum2_integer_sample_size_repaired`, `eventually_varValidGraphSize`).

---

### 3. Factor of $2$ in the Appendix A Step 2–3 added-node upper bound

- **Source location**: `Final.tex`, Appendix A (lines 1932–1936).
- **Note**: On the acceptance event $A_N$, Appendix A bounds the total number of nodes added in Steps 2 and 3 by
  $$\sum_{k=1}^K \bigl(k - 1 + (e_k^l - n_k^l)\bigr) + \sum_{k'=0}^K (e_{k'}^r - n_{k'}^r)(1 + 1) \le K^2 + 2\lceil N^\delta \rceil + 2 z \lceil N^\delta \rceil.$$
  By definition of $A_N$ (lines 1880–1883), $|n_{k'}^r - p_{k'}^r N'| \le p_{k'}^r N^\delta / 2$ and $|e_{k'}^r - p_{k'}^r N''| \le p_{k'}^r N^\delta / 2$ with $N'' = N' + \lceil N^\delta \rceil$, so $e_{k'}^r - n_{k'}^r \le p_{k'}^r(\lceil N^\delta \rceil + N^\delta) \le 2 p_{k'}^r \lceil N^\delta \rceil$, and summing over $k' \in [K]_0$ yields $\sum_{k'=0}^K (e_{k'}^r - n_{k'}^r) \le 2 z \lceil N^\delta \rceil$ (even when restricting to the exact Step 1 sample size $M = \lceil z N'' \rceil$, $\sum_{k'=0}^K (e_{k'}^r - n_{k'}^r) = \lceil z N'' \rceil - \sum_{k'=0}^K n_{k'}^r$ reaches $\frac{3}{2} z \lceil N^\delta \rceil$). Multiplying by $(1 + 1) = 2$ for the pair of added nodes $(1, k')$ and $(k', 0)$ therefore yields up to $4 z \lceil N^\delta \rceil$ (or $3 z \lceil N^\delta \rceil$ at $M = \lceil z N'' \rceil$), strictly exceeding $2 z \lceil N^\delta \rceil$.
- **Lean counterexamples & adjusted formulation (`Errata.lean`, `EdgeVariations.lean`)**:
  - Counterexamples: `erratum3_node_budget_counterexample` constructs $J = 1, K = 1$, $P = \delta_{(1, 1)}$ ($z = 1$), $Q = \delta_{(1, 1)}$, $\delta = 3/4$, and $N = 10000$ ($N' = 3999$, $N'' = 4999$), exhibiting `(nc, ec)` in $A_N$ with `erratumVarStep3BufferCount nc ec = 5500 > 4001 = K^2 + 2\lceil N^\delta \rceil + 2 z \lceil N^\delta \rceil`. Furthermore, `erratum3_4_exact_step1_sample_counterexample` constructs $J = 4, K = 2$, $P(4, 2) = P(0, 2) = 1/2$ ($z = 2$), $Q = \delta_{(2, 2)}$, $\delta = 3/4$, and $N = 160000$ at the exact Step 1 edge sample count $M = \lceil z N'' \rceil = 175992$ with strictly positive Step 1 probability (`P (nc v) ≠ 0`, `Q (ec e) ≠ 0`), where `erratumVarStep3BufferCount nc ec = 56000 > 48004`.
  - Repair: `erratum3_node_budget_repaired` and `VarIsAccepted.step3_node_budget_le` prove the sharp real bound $K^2 + 2\lceil N^\delta \rceil + 4 z \lceil N^\delta \rceil$ and the unconditional integer buffer bound `varStep3BufferCount ≤ N - varNPrime` on $A_N$, allowing `varConstructedMultiDigraph` to branch on `VarIsAccepted` alone.

---

### 4. Factor of $2$ in the Appendix A Step 2–3 added-edge upper bound

- **Source location**: `Final.tex`, Appendix A (line 1947).
- **Note**: By the same missing factor of $2$ in bounding $\sum_{k'=0}^K (e_{k'}^r - n_{k'}^r)$, Appendix A bounds the total number of edges added in Steps 2 and 3 on $A_N$ by
  $$\sum_{k=1}^K (k - 1) + \sum_{k'=0}^K k'(e_{k'}^r - n_{k'}^r) \le K^2 + z K \lceil N^\delta \rceil,$$
  whereas $\sum_{k'=0}^K k'(e_{k'}^r - n_{k'}^r) \le K \sum_{k'=0}^K (e_{k'}^r - n_{k'}^r) \le 2 z K \lceil N^\delta \rceil$.
- **Lean counterexamples & adjusted formulation (`Errata.lean`, `EdgeVariations.lean`)**:
  - Counterexamples: `erratum4_edge_budget_counterexample` exhibits $e_1^r - n_1^r = 2000 > 1001 = K^2 + z K \lceil N^\delta \rceil$ at $J = 1, K = 1, N = 10000$, and `erratum3_4_exact_step1_sample_counterexample` exhibits $48001 > 32004$ at $J = 4, K = 2, N = 160000$ with exact Step 1 edge count $M = \lceil z N'' \rceil$ and positive Step 1 probability.
  - Repair: `erratum4_edge_budget_repaired`, `VarIsAccepted.step3_edge_budget_le_real`, and `VarIsAccepted.step3_edge_budget_le` prove the sharp real upper bound $K^2 + 2 z K \lceil N^\delta \rceil$ and integer bound $K^2 + 2 K \lceil z \lceil N^\delta \rceil \rceil$ on $A_N$.

## Source & Attribution

- **Title**: *Construction of Directed Assortative Configuration Graphs*
- **Author(s)**: Philippe Deprez, Mario V. Wüthrich
- **Copyright**: Copyright © 2015 Philippe Deprez, Mario V. Wüthrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1510.00575v2 (`arXiv:1510.00575v2`); arXiv math.PR (2015, updated 2017-01-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Footprint

Every formalizable definition, proposition, lemma, theorem, analytical example, and appendix construction across Sections 2–5 and Appendix A of `Final.tex` (`arXiv:1510.00575v2`) is formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. (Numerical Monte Carlo simulation plots in Section 4, Figures 2, 4, and 5, are empirical illustrations rather than mathematical theorems; all theoretical claims in Section 4—including the copula construction, Hoeffding covariance representation, Fréchet–Hoeffding extremal bounds, convex-mixture attainment, the $4 \times 4$ diagonal family, and convergence in probability of the empirical assortativity coefficient—are proved formally.)

## Module Overview & Source Correspondence

| Module | Source Section (`Final.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_1510_00575.Model` | Section 2 | Node-type distribution $P$ on $\{0,\ldots,J\} \times \{0,\ldots,K\}$, edge-type distribution $Q$ on $\{1,\ldots,K\} \times \{1,\ldots,J\}$, marginals (`inMarginalP`, `outMarginalP`, `outMarginalQ`, `inMarginalQ`), mean degrees (`meanOutDegree`, `meanInDegree`), consistency `(C1)`–`(C2)` (`IsConsistentDegreeDist`), finite directed multigraphs (`MultiDigraph`), erasure (`MultiDigraph.erase`), and degree/edge-count decompositions. |
| `Papers.arxiv_1510_00575.CopulaAssortativity` | Section 4, Eq. (4.1) | Copula construction `(4.1)` (`copulaEdgeDist`, `isConsistentDegreeDist_copulaEdgeDist`), Pearson assortativity coefficient $\rho_Q \in [-1, 1]$ (`assortativityCoeff`, `assortativityCoeff_mem_Icc`), discrete Hoeffding covariance identity (`edgeCov_eq_hoeffding`), Fréchet–Hoeffding bounds $W, M, \Pi$, convex-mixture attainment (`exists_mix_assortativityCoeff_eq`), and the $J = K = 4$ diagonal family $P_p, Q_q$ (`diagNodeDist`, `diagEdgeDist`, `assortativityCoeff_diagEdgeDist`, `diag_assortativityCoeff_bounds`, `assortativityCoeff_diagEdgeDist_half`). |
| `Papers.arxiv_1510_00575.Algorithm` | Section 3 | Sample-size decomposition $N = N' + 2\lceil N^\delta \rceil + \max(J^2, K^2)$ (`NPrime`, `ValidGraphSize`, `NDoublePrime`), Steps 1–6 randomized graph construction (`IsAccepted`, `step2EdgeCount`, `step3OutDeg`, `step3InDeg`, `step4MultiDigraph`, `fallbackMultiDigraph`, `constructedMultiDigraph`), exact stub-degree balance on $A_N$, and finite product `PMF`/`Measure` space (`AlgoSample`, `algoPMF`, `algoMeasure`). |
| `Papers.arxiv_1510_00575.Acceptance` | Sections 3 & 5, Lemma 3.1 | Finite i.i.d. binomial Chebyshev tail bounds (`prodPMF_measureReal_gt_card_filter_mem_le`) and Lemma 3.1: convergence of the Step 1 acceptance probability $\mathbb{P}[A_N] \to 1$ as $N \to \infty$ for $\delta \in (1/2, 1)$ (`tendsto_prob_isAccepted`, `tendsto_prob_not_isAccepted`). |
| `Papers.arxiv_1510_00575.RandomTypes` | Sections 2 & 5, Theorem 2.3 | Theorem 2.3: convergence in distribution of $s$ uniformly sampled vertex types (`tendsto_expectation_nodeTypes`) and $s$ uniformly sampled edge types (`tendsto_expectation_edgeTypes`) of the constructed multigraph to $s$ i.i.d. draws from $P$ and $Q$, respectively. |
| `Papers.arxiv_1510_00575.EmpiricalDistributions` | Sections 2 & 5, Theorem 2.4 | Theorem 2.4: convergence in probability of the total $L^1$ deviation of the empirical node-type and edge-type distributions of `constructedMultiDigraph` from $(P, Q)$ (`tendsto_prob_empirical_dist_gt`). |
| `Papers.arxiv_1510_00575.Errata` | Section 5 & Appendix A | Compiling Lean counterexamples on genuine carriers and sharp amended theorems for the four compiled-source discrepancies in Lemma 5.1 and Appendix A (see `## Formalization Notes`). |
| `Papers.arxiv_1510_00575.ErasedGraph` | Section 5, Lemma 5.1 | Exact permutation slot-counting and Step 4 conditional expectation bounds for self-loops and excess parallel directed edges (`step4_cond_expected_selfLoop_le`, `step4_cond_expected_multipleEdge_le`). |
| `Papers.arxiv_1510_00575.ErasedPerturbation` | Section 5, Lemma 5.1 & Theorem 2.5 | Lemma 5.1 uniform bounds on $\mathbb{E}[S_N \mid A_N]$ and $\mathbb{E}[M_N \mid A_N]$ (`expected_selfLoopCount_cond_accepted_le`, `expected_multipleEdgeCount_cond_accepted_le`, `exists_expected_selfLoop_add_multipleEdge_le`), Markov convergence $(S_N + M_N)/N \to 0$ and $(S_N + M_N)/\mathcal{E} \to 0$, and deterministic erasure perturbation bounds (`card_modified_nodeType_le`, `sum_abs_erasedNodeTypeCount_sub_le`, `sum_abs_erasedEdgeTypeCount_sub_le`). |
| `Papers.arxiv_1510_00575.ErasedAsymptotics` | Sections 2 & 5, Theorem 2.5 | Theorem 2.5 asymptotic empirical and random-type convergence for the erased configuration digraph (`tendsto_prob_erased_empirical_dist_eq_gt`, `tendsto_prob_erased_empirical_dist_gt`, `tendsto_expectation_erased_nodeTypes`, `tendsto_expectation_erased_edgeTypes`). |
| `Papers.arxiv_1510_00575.EmpiricalAssortativity` | Section 4 | Normalized empirical edge-type distributions (`empiricalEdgePMF`, `erasedEmpiricalEdgePMF`), continuity of `assortativityCoeff` (`continuousAt_assortativityCoeff`, `exists_l1_delta_assortativityCoeff`), and convergence in probability of the empirical assortativity coefficient $\hat{\rho}_q \to \rho_q$ (`tendsto_prob_empiricalAssortativity_gt`, `tendsto_prob_erasedEmpiricalAssortativity_gt`). |
| `Papers.arxiv_1510_00575.EdgeVariations` | Appendix A, Eq. (A.1) | Out-out edge types $(k_e, k'_e) \in \{1,\ldots,K\} \times \{0,\ldots,K\}$, consistency condition `(A.1)` (`SatisfiesVarA1`), repaired integer buffer decomposition (`varNPrime`, `eventually_varValidGraphSize`), unconditional Step 2–3 node and edge budget bounds (`VarIsAccepted.step3_node_budget_le`, `VarIsAccepted.step3_edge_budget_le`), and modified Step 1–4 multigraph construction (`varConstructedMultiDigraph`). |
