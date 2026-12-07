# Tight Size-Degree Bounds for Sums-of-Squares Proofs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Massimo Lauria and Jakob Nordström, *Tight Size-Degree Bounds for Sums-of-Squares Proofs* (`arXiv:1504.01656`).

All definitions, intermediate reductions, probabilistic constructions, and main theorems (including Theorem 1.1, Theorem 3.6, Theorem 3.9, Theorem 4.11, and Theorem 4.12) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, `native_decide`, or external megatheorem axioms. Three edge-case / modeling discrepancies identified in the source preprint are documented with compiling counterexamples and sharp repairs under [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Tight Size-Degree Bounds for Sums-of-Squares Proofs*
- **Author(s)**: Massimo Lauria, Jakob Nordström
- **Copyright**: Copyright © 2015 Massimo Lauria, Jakob Nordström (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1504.01656 (`arXiv:1504.01656v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- [`Papers/arxiv_1504_01656.lean`](Papers/arxiv_1504_01656/): package entry point re-exporting all submodules below.
- [`Multilinear.lean`](Papers/arxiv_1504_01656/Multilinear.lean): real multilinear polynomials (`MultilinPoly`), indicator polynomials (Fact 2.1), unique multilinear representation (Proposition 2.4), domain-degree, monomial count, and CNF clause encodings.
- [`SosProof.lean`](Papers/arxiv_1504_01656/SosProof.lean): sound multilinear sums-of-squares derivations and refutations (Definition 2.2), bridge from `Cslib.Logic.PL.SOS.Refutation` (Remark 2.3), and counterexamples for literal collapsed multilinear SOS.
- [`Resolution.lean`](Papers/arxiv_1504_01656/Resolution.lean): resolution proofs with weakening elimination to `Cslib.Logic.PL.CNF.IsProof`, proof weakening (Fact 2.5), SOS simulation of resolution (Lemma 2.6), brute-force resolution (Lemma 2.7), and edge-case counterexamples.
- [`XorParityBridge.lean`](Papers/arxiv_1504_01656/XorParityBridge.lean): 3-XOR formulas and vertex expansion (Definition 3.5), Schoenebeck's pseudo-expectation bridge, and expansion-based Gaussian-width lower bounds.
- [`RandomXor.lean`](Papers/arxiv_1504_01656/RandomXor.lean): probabilistic existence of hard expanding 3-XOR formulas with linear cubic-degree sum (Theorem 3.6, Schoenebeck 2008).
- [`CliqueFormula.lean`](Papers/arxiv_1504_01656/CliqueFormula.lean): `k`-clique 3-CNF formulas (Definition 3.1), resolution upper bound (Proposition 3.2), and block-encoding equations/inequalities (Definition 3.3).
- [`CliqueBlock.lean`](Papers/arxiv_1504_01656/CliqueBlock.lean): exact domain-degree-preserving reduction from `Clique(k, G)` to `Block(k, G)` (Proposition 3.4).
- [`XorGraph.lean`](Papers/arxiv_1504_01656/XorGraph.lean): unfiltered and locally valid 3-XOR reduction graphs (Definition 3.7), 1-clique counterexample, clique-freeness, and linear non-edge count bound.
- [`CliqueDegree.lean`](Papers/arxiv_1504_01656/CliqueDegree.lean): block-to-XOR SOS degree reduction (Lemma 3.8) and the `k`-clique SOS domain-degree lower bound (Theorem 3.9).
- [`Relativization.lean`](Papers/arxiv_1504_01656/Relativization.lean): symmetric CNF formulas (Definition 4.1, Example 4.2, Observation 4.3), threshold formula `THR_k` (Definition 4.4, Observation 4.5), relativization (Definition 4.6), and relativized resolution upper bound (Proposition 4.7).
- [`SizeLowerBounds.lean`](Papers/arxiv_1504_01656/SizeLowerBounds.lean): random restriction distribution `P` (Definition 4.8), restriction collapse (Observation 4.9), strong restriction lemma (Lemma 4.10), and relativized SOS size lower bounds (Theorem 4.11).
- [`MainTheorem.lean`](Papers/arxiv_1504_01656/MainTheorem.lean): main size-degree trade-off (Theorem 4.12), asymptotic regime (Theorem 1.1), and unconditional non-degenerate witness (`main_theorem_witness`).

## Paper-to-Lean Map

All declarations below live in `namespace Papers.arxiv_1504_01656`.

| Source item (`ArXiv-SizeSumsOfSquares.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1.1 (informal, `th:main-result-informal`, L3267–3289) | `main_result_informal_regime` |
| Theorem 1.2 (informal, `th:degreelowerbound-informal`, L3375–3409) | `clique_sos_degree_lower_bound` |
| Fact 2.1 (`fact:indicators_completeness`, L3645–3657) | `MultilinPoly.sum_indicatorOn_eq_one` |
| Definition 2.2 (`def:sums-of-squares`, L3681–3743) | `SosSummand`, `SosDerivation`, `SosRefutation`, `SosRefutation.not_exists_eval` |
| Remark 2.3 (`rem:sos-multilinearity`, L3748–3787) | `SosRefutation.ofCslibSos` |
| Proposition 2.4 (`stm:multilinear_representation`, L3797–3812) | `MultilinPoly.multilinear_representation_unique`, `MultilinPoly.pow_eq_self_of_eval_zero_or_one` |
| Fact 2.5 (`fact:proofweakening`, L3888–3902) | `resolution_proof_weakening` |
| Lemma 2.6 (`lmm:simulation`, L3925–3943) | `sos_simulation_of_resolution` |
| Lemma 2.7 (`lmm:bruteforce`, L3952–3990) | `bruteforce_resolution_refutation`, `bruteforce_resolution_refutation_ge_two` |
| Definition 3.1 (`def:cliqueformula`, L4097–4150) | `CliqueVar`, `cliqueDom`, `cliqueFormula` |
| Proposition 3.2 (`stm:cliqueupperbound`, L4184–4192) | `clique_resolution_upper_bound` |
| Definition 3.3 (`def:blockformula`, L4222–4245) | `blockEqPoly`, `blockEqs`, `blockIneqs`, `blockDom` |
| Proposition 3.4 (`stm:indexdegreeblock`, L4258–4266) | `clique_to_block_domDegree` |
| Definition 3.5 (`def:randomxor`, L4404–4433) | `ThreeXorConstraint`, `ThreeXorFormula`, `ThreeXorFormula.eqSet`, `IsVertexExpander` |
| Theorem 3.6 (`thm:3XOR`, Schoenebeck 2008, L4439–4453) | `schoenebeck_random_three_xor`, `exists_hard_three_xor` |
| Definition 3.7 (`def:reduction`, L4462–4498) | `xorGraph`, `xorGraphFiltered`, `xorGraphFiltered_cliqueFree`, `card_nonAdj_xorGraphFiltered_le` |
| Lemma 3.8 (`lmm:reduction`, L4506–4512) | `block_to_xor_degree`, `block_to_xor_degree_filtered` |
| Theorem 3.9 (`thm:degreelowerbound`, L4738–4769) | `clique_sos_degree_lower_bound` |
| Definition 4.1 (`def:symmetric_formulas`, L4850–4905) | `IsSymmetricCNF`, `clauseDomIndices`, `subformulaOn` |
| Example 4.2 (`ex:php`, L4912–4931) | `phpFormula`, `phpFormula_isSymmetric` |
| Observation 4.3 (L4940–4948) | `cliqueFormulaPair`, `cliqueFormulaPair_isSymmetric`, `cliqueFormulaPair_copy_mem` |
| Definition 4.4 (`def:threshold_formula`, L5080–5130) | `ThresholdVar`, `thresholdFormula` |
| Observation 4.5 (`obs:thrupperbound`, L5154–5182) | `thresholdFormula_length_le`, `thresholdFormula_eval_witness`, `thresholdFormula_resolution_refutation` |
| Definition 4.6 (`def:relativization`, L5199–5228) | `RelVar`, `relDom`, `guardClause`, `relativize`, `relativize_length_le`, `relativize_width_le` |
| Proposition 4.7 (`stm:relupperbound`, L5242–5250) | `relativized_resolution_upper_bound` |
| Definition 4.8 (`def:restriction`, L5304–5338) | `RelSample`, `canonEmb`, `relRestriction`, `card_relSample` |
| Observation 4.9 (`obs:restriction-yields-Fk`, L5347–5354) | `restrict_relativized_sos`, `restrict_relativized_pure_sos` |
| Lemma 4.10 (`lmm:StrongRestriction`, L5369–5388) | `strong_restriction_lemma` |
| Theorem 4.11 (`thm:size-lower-bounds`, L5412–5424) | `relativized_sos_size_lower_bound`, `relativized_pure_sos_size_lower_bound` |
| Theorem 4.12 (`thm:main-results`, L5467–5491) | `main_size_degree_tradeoff`, `main_theorem_witness` |

## Formalization Notes

Three local discrepancies in the compiled preprint (`arXiv:1504.01656`, `ArXiv-SizeSumsOfSquares.tex`) were found during formalization. Each is witnessed by a compiling theorem under standard Lean axioms and repaired cleanly so that Theorem 4.12 (`main_size_degree_tradeoff`) and Theorem 1.1 (`main_result_informal_regime`) hold verbatim.

1. **Multilinear SOS degree and size accounting (Definition 2.2, `ArXiv-SizeSumsOfSquares.tex:3681-3743`, and Theorem 4.11, `L5412-5424`)**:
   - In Definition 2.2, the preprint writes an SOS proof in the multilinear quotient ring as $\sum_i r_i f_i + \sum_j u_j g_j + u_0 = -1$ with each $u_j$ a sum of squares in the multilinear ring, and defines proof degree and size purely from the collapsed multilinear polynomials $u_j$ rather than from their underlying square factors $q^2$.
   - Taken literally, any unsatisfiable set of indicator equations $p_i = 0$ (such as a 3-XOR system) or any unsatisfiable $w$-CNF admits a literal collapsed multilinear SOS refutation of degree $\max_i \deg(p_i)$ (or $w$) and linear size, because the constant $1$ equals $\sum_{\alpha} \delta_\alpha^2$ in the multilinear ring while its collapsed form has degree $0$ and $1$ monomial. This is formalized in `Papers.arxiv_1504_01656.literal_multilin_sos_of_unsat_indicators` and `Papers.arxiv_1504_01656.literal_multilin_sos_of_unsat_cnf` (`SosProof.lean`).
   - **Repair**: `SosDerivation` / `SosRefutation` tracks each nonnegative summand explicitly as $w \cdot q^2 \cdot \delta_B \cdot h$ (with explicit square factor $q$, Sherali–Adams box indicator $\delta_B$, and optional inequality $h \in I$), measuring degree as $2 \deg(q) + |B| + \deg(h)$ and size from the monomial counts of $q$ and $\delta_B$. Under random restrictions in Theorem 4.11, keeping $q$ and $\delta_B$ each below domain-degree $\ell'$ bounds $2 \deg(q') + |B'| + 1 \le 3\ell' - 2$ (and $2\ell' - 1$ for pure SOS without box indicators), yielding `m ^ ((ℓ + 2) / 3) / (4 * k * log2 m) ^ k < r.size` (`relativized_sos_size_lower_bound`) and `m ^ ((ℓ + 1) / 2) / (4 * k * log2 m) ^ k < r.size` (`relativized_pure_sos_size_lower_bound`). The constant factor $1/3$ is absorbed into the universal constant $\alpha_0$ of Theorem 4.12 (`main_size_degree_tradeoff`), which holds verbatim.

2. **Brute-force resolution boundary cases (Lemma 2.7, `ArXiv-SizeSumsOfSquares.tex:3952-3990`)**:
   - Lemma 2.7 asserts that the brute-force 3-CNF on $k \ge 1$ blocks of sizes $m_1, \dots, m_k \ge 1$ has a resolution refutation of width $k + 1$ and size $O(\prod_{i=1}^k m_i)$.
   - When $k = 1$, every clause $\neg z_{1,j} \vee x_{1,j} \vee z_{1,j+1}$ already has width $3 > k + 1 = 2$, so no resolution refutation can stay within width $k + 1$ (`bruteforce_width_counterexample_k1` in `Resolution.lean`). When $m_i = 1$ for all $i$, $\prod_{i=1}^k m_i = 1$ while any resolution refutation must use all $3k$ axioms plus the empty clause, requiring length $\ge 3k + 1$ (`bruteforce_size_counterexample_ones` in `Resolution.lean`).
   - **Repair**: `bruteforce_resolution_refutation` proves exact width $\max(3, k + 1)$ and size $(9k + 1) \prod_{i=1}^k m_i$ for all $k \ge 1, m_i \ge 1$, and `bruteforce_resolution_refutation_ge_two` proves size $14 \prod_{i=1}^k m_i = O(\prod m_i)$ whenever every $m_i \ge 2$. Downstream in Proposition 3.2 and Proposition 4.7 this gives exact width $k + 1$ (for $k \ge 1$ in `Clique(k, G)`) and exact width $2k + 1$ in Theorem 4.12.

3. **Unfiltered 3-XOR reduction graph at $k = 1$ and non-edge count (Definition 3.7, `ArXiv-SizeSumsOfSquares.tex:4462-4498`)**:
   - In Definition 3.7, the vertex set $V_r$ of $G_\phi$ consists of *all* Boolean assignments to the variables of block $r$, with non-edges placed only between distinct blocks whose union violates a constraint.
   - At $k = 1$, a single vertex has no distinct-block neighbor to contradict, so the unfiltered graph `xorGraph φ 1` always contains a $1$-clique (`unfiltered_xorGraph_has_one_clique` in `XorGraph.lean`), even when $\phi$ is unsatisfiable. Moreover, allowing locally invalid vertices inside a block produces $\Theta(k^2)$ non-adjacent vertex pairs rather than $O(k)$, whereas Theorem 3.9 and Theorem 4.12 require $O(k)$ non-edges to obtain $O(k m^2)$ clauses.
   - **Repair**: We formalize both the literal unfiltered `xorGraph` (proving the exact `24 * d * n / k` Lemma 3.8 bound in `block_to_xor_degree`) and the locally valid filtered graph `xorGraphFiltered` (keeping vertices that satisfy every 3-XOR constraint supported inside their own block). `xorGraphFiltered_cliqueFree` holds for every $k \ge 1$, `card_nonAdj_xorGraphFiltered_le` gives the linear $O(k)$ non-edge bound from the third-moment degree bound $\sum_v d_v^3 \le 62304\,n$ (`exists_hard_three_xor`), and `block_to_xor_degree_filtered` transfers SOS degree with factor $24(d + 1)n / k$, yielding Theorem 3.9 (`clique_sos_degree_lower_bound`) and Theorem 4.12 (`main_size_degree_tradeoff`) verbatim.

4. **Minor index typo in Definition 4.4 (`ArXiv-SizeSumsOfSquares.tex:5109`)**:
   - Clause family `(4.3c)` is typeset as $\overline{y}_{\ell, m}$ for $i \in [m]$ instead of $\ell \in [k]$; `thresholdFormula` uses the intended quantifier $\ell \in \mathrm{Fin}\,k$.
