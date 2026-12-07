# Formalization of Haythorpe & Murray (`arXiv:1503.01815v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Michael Haythorpe and Walter Murray, *"Finding a Hamiltonian
cycle by finding the global minimizer of a linearly constrained problem"* (`arXiv:1503.01815v2`,
2021-10-25, compiled source `dipa_algorithm_revised_final.tex`).

## Scope

All formalizable mathematical definitions, theorems, lemmas, corollaries, LU sparsity properties, null-space/TU constructions, deflation/LP invariants, and rounding/symmetry results in Sections 1–6 are formalized on canonical shared carriers, **subject to the formal refutation and adjusted formulations of the unguarded row-stochastic (`P ∈ S`) leading-minor surrogate claim** in Sections 2 and 3.1–3.2 (`dipa_algorithm_revised_final.tex:263, 425`, cf. `246`; see `## Formalization Notes` below). Section 6 empirical MATLAB R2014b / CPLEX v12.6 numerical benchmarks on 500 random graphs (`Tables 1–10`, `Figures 1–2`, `dipa_algorithm_revised_final.tex:694-899`) and Section 7 concluding remarks are outside formal theorem-proving scope (while Section 6's mathematical single-variable removal symmetry claim at line `719` is formalized in full).

## Formalization Notes

This section records the mathematical nuances, sign conventions, and verified adjusted formulations
identified against the compiled `arXiv:1503.01815v2` source (`dipa_algorithm_revised_final.tex`).
Every counterexample, disproof, non-vacuity witness, and adjusted theorem cited below is proved in
Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` placeholders.

---

### 1. Sections 2 & 3.1–3.2 (`dipa_algorithm_revised_final.tex:246, 263, 425`): Leading-Minor Surrogate for $P \in \mathcal{S}$

After noting that for doubly stochastic matrices $P \in \mathcal{DS}$ the matrix $I - P$ admits an
LU factorization and its leading $(N - 1) \times (N - 1)$ principal minor $M$ is nonsingular even
though $I - P$ is singular, Section 2 (`246`) states that *"a similar property is also true even
when $P \in \mathcal{S}$, so this is not a reason for preferring $P \in \mathcal{DS}$."* Section 3.1
(`263`) adds that *"Since $I - P$ is singular, this result implies that we can dispense with the term
($\frac{1}{N} e e^T$), and require only the determinant of the sparse leading principle submatrix of
$I - P$,"* and Section 3.2 (`425`) writes $\det(\hat{A}) = \gamma \det(A + \alpha e e_n^T)$ for a
positive constant $\gamma$.

While $I - P$ and $I - P^T$ always admit LU factorizations for stochastic $P$ (Theorem 1 and
Corollary 3), and while $\det(A + \alpha e e_n^T) = N \alpha \det(\hat{A})$ holds verbatim when $A$
has zero column sums (`det_rankOneLastColShift_of_sum_col_eq_zero`), the leading-minor surrogate
claim (`263, 425`) fails for reducible **row-stochastic** matrices $P \in \mathcal{S}$ (Section 1
`206-209`, where $I - P$ has property $S_r$), even when $P = P(x)$ is zero-diagonal
graph-supported ($x \in \mathcal{S}(\Gamma)$) and $\operatorname{rank}(I - P) = N - 1$:

Take $\Gamma = K_3$ (`completeGraph (Fin 3)`) and
$$
P = \begin{pmatrix}
0 & 1 & 0 \\
1 & 0 & 0 \\
1/2 & 1/2 & 0
\end{pmatrix}.
$$
Then $P = P(x)$ for $x \in \mathcal{S}(K_3)$, $P \in \mathcal{S}$ (`Matrix.rowStochastic`),
$P_{ii} = 0$, $I - P$ has property $S_r$ and rank $2 = N - 1$, and both $I - P + \alpha e e_n^T$
($\alpha \ne 0$) and $I - P + \frac{1}{N} e e^T$ are nonsingular
(`isUnit_one_sub_rankOneLastColShift_of_mem_rowStochastic_of_rank`), yet the leading $2 \times 2$
principal submatrix $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ has determinant $0$ and is
singular — so no $\gamma \in \mathbb{R}$ satisfies $\det(\hat{A}) = \gamma \det(A + \alpha e e_n^T)$
or `leadingMinorObj P = γ * rankOneShiftDetObj P`
(`refuted_sec3_leadingMinor_ratio_rowStochastic`). More generally, for every $N \ge 2$, reducible
row-stochastic matrices with $\operatorname{rank}(I - P) = N - 1$ can have singular leading minor.

- **Non-vacuity witness** (`Papers/arxiv_1503_01815/ReorderingAndSymmetry.lean`):
  `Papers.arxiv_1503_01815.rowStochastic_rank_sub_one_nonempty`
- **Formal disproofs** (`Papers/arxiv_1503_01815/ReorderingAndSymmetry.lean`):
  - `Papers.arxiv_1503_01815.refuted_sec2_rowStochastic_zero_diag_fin_three`
  - `Papers.arxiv_1503_01815.refuted_sec3_leadingMinor_ratio_rowStochastic`
  - `Papers.arxiv_1503_01815.refuted_sec2_rowStochastic_forall_ge_two`
  - `Papers.arxiv_1503_01815.refuted_sec2_rowStochastic`
  - `Papers.arxiv_1503_01815.refuted_sec2_stochasticFeasible_completeGraph_fin_three`
- **Adjusted formulations** (`Papers/arxiv_1503_01815/ReorderingAndSymmetry.lean`):
  Leading-minor positivity and rank $N - 1$ hold whenever $I - P$ is block-irreducible (in
  particular whenever $\Gamma$ is connected and $x \in \operatorname{Int}(\mathcal{S}(\Gamma))$ has
  strictly positive dart entries, matching Section 1 `211`), or when $P \in \mathcal{DS}$ with
  $\operatorname{rank}(I - P) = N - 1$:
  - `Papers.arxiv_1503_01815.leadingMinor_pos_of_isPropertySr_of_isBlockIrreducible`
  - `Papers.arxiv_1503_01815.isBlockIrreducible_one_sub_dartMatrix_of_pos_of_connected`
  - `Papers.arxiv_1503_01815.leadingMinor_pos_of_interior_stochasticFeasible_of_connected`
- **Downstream results not formalized**: None (Section 3.1's Theorem 1, Corollaries 1–3, Lemma 1,
  Corollary 4, Lemma 2, Section 3.2's rank-one shift equivalences, and Sections 4–6 on doubly
  stochastic / interior stochastic / general `A, Z` hypotheses and the adjusted formulations under
  block irreducibility or interiority are all proved directly under standard Lean axioms).

---

### 2. Section 3.1 (`dipa_algorithm_revised_final.tex:283-397`): Theorem 1 (`U_{n,n} = 0`), Corollaries 1–4, Lemma 1, and Lemma 2

All numbered results in Section 3.1 of `dipa_algorithm_revised_final.tex` (`arXiv:1503.01815v2`) are
formalized (Theorem 1 and Corollaries 1–3 unconditionally for all $S_c$ / $S_r$ matrices, Lemma 1
under off-diagonal nonvanishing, Corollary 4 contextually under Lemma 1's off-diagonal positivity
or block irreducibility, and Lemma 2 under symmetric zero pattern):

- **Theorem 1 (`283-297`)**: In v2, when a zero diagonal pivot $A_{1,1} = 0$ occurs, the proof
  explicitly prescribes the multiplier rule $l = -e_2$ (`287-297`), which preserves property $S_c$
  and $e^T l = -1$ (`schur_step_of_isPropertySc_of_zero`) and yields $A = L U$ with $U_{n,n} = 0$
  (`theorem1_lu_exists_of_isPropertySc_fin`, `theorem1_lu_exists_of_isPropertySc`,
  `theorem1_lu_last_diag_eq_zero`). For comparison, `unpatched_ge_fin_two_violates_last_diag` and
  `unpatched_ge_fin_three_violates_last_diag` verify why naive zero-pivot skipping ($l = 0$, which
  preserves only `IsWeakPropertySc`) does not yield $U_{n,n} = 0$ or $L^T e = e_n$.
- **Corollaries 1–3 (`314-359`)**: `corollary1_lu_col_sum_eq_eLast` ($L^T e = e_n$),
  `corollary2_lu_lower_entries_bounds` / `corollary2_lu_pivot_dominance_and_lower_bounds`
  ($0 \ge L_{i,j} \ge -1$ for $i \ne j$ and pivot magnitude dominance), and
  `corollary3_lu_exists_of_isPropertySr` / `corollary3_lu_exists_of_isPropertySr_general` (Crout
  `IsLowerUnitUpperFactor` for `IsPropertySr`, paired with
  `not_exists_unitLower_lu_of_isPropertySr_fin_two` showing why $A^T$ is needed).
- **Lemma 1 (`365-382`) & Corollary 4 (`384-386`)**: Under no zero off-diagonal entries,
  `schurComplement0_offDiag_ne_zero` and `lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag{_general}`
  prove $\operatorname{rank}(A) = n - 1$, uniqueness of unit-lower LU, and $U_{i,i} > 0$ for all
  $i < n$ (for all $n \ge 1$, sharpening the proof's $n \ge 3$ assumption). Contextual to Lemma 1
  (or Lemma 2, block irreducibility, or $S_c \land S_r$), `corollary4_leadingMinor_nonsingular_of_no_zero_offDiag{_general}` proves leading-minor positivity and invertibility, whereas without
  irreducibility / off-diagonal positivity / symmetric zero pattern, reducible $S_c$ matrices of
  rank $n - 1$ can still have singular leading minor (`singular_leadingMinor_of_isPropertySc_*`,
  `not_leadingMinor_isUnit_of_*`), while some complementary $(n - 1) \times (n - 1)$ principal
  minor is always positive (`exists_perm_leadingMinor_pos_of_isPropertySc_of_rank`).
- **Lemma 2 (`392-395`) & LU sparsity pattern (`397`)**: `lemma2_leadingMinor_pos_of_isPropertySc_of_symm_zero_pattern`
  proves block irreducibility, strict positivity of all proper nonempty principal minors,
  nonsingularity of the leading minor, and LU uniqueness with $U_{i,i} > 0$ ($i < n$) for any $S_c$
  matrix of rank $n - 1$ with symmetric zero pattern (noting $A \ne 0$ is automatic from
  $\operatorname{rank}(A) = n - 1 \ge 1$ for $n \ge 2$ and vacuous at $n = 1$, where property
  $S_c$ forces $A = 0$; see also `lemma2_leadingMinor_nonsingular_of_isPropertySc{_general}` and
  `lemma2_leadingMinor_nonsingular_of_isPropertySr`). Moreover,
  `lu_zero_pattern_symm_of_isPropertySc_of_symm_zero_pattern` proves `397` verbatim: lower
  off-diagonal nonzeros of $A$ remain nonzero in $L$, and $L_{i,j} = 0 \iff U_{j,i} = 0$ for all
  $i \ne j$.

---

### 3. Section 4 (`dipa_algorithm_revised_final.tex:462`): Two-Sided Barrier Parentheses

Line `462` prints $\phi(x) = -\sum_{i=1}^n \ln x_i + \ln(1 - x_i)$ without outer parentheses around
the summand; `ObjectiveAndBarrier.lean` formalizes the intended two-sided barrier
`twoSidedLogBarrier x = -∑ a, (Real.log (x a) + Real.log (1 - x a))` and proves unique minimization
at the uniform simplex point (`barrier_two_sided_min_uniform`).

---

### 4. Section 4.1 (`dipa_algorithm_revised_final.tex:495, 502-506`): Ambient Negative-Curvature Bound $d^T H d \le -\delta d^T d$

When modified Cholesky on $Z^T H Z + \delta I$ (with $\delta > 0$ estimating $-\lambda_{\min}(Z^T H Z)$
in the indefinite regime at `495-498`) yields a vector $d_z$ with
$d_z^T (Z^T H Z + \delta I) d_z \le 0$ and $d = Z d_z$, line `505` writes $d^T H d \le -\delta d^T d$.
For an orthonormal null-space basis ($Z^T Z = I$), $\|d\|_2^2 = \|d_z\|_2^2$ and this holds
literally (`negative_curvature_direction_bound_of_orthonormal`). For non-orthonormal null-space
bases $Z = [-B^{-1} S; I]$ (`blockNullSpace`, `stochasticNullSpace`),
$Z^T Z = I + S^T B^{-T} B^{-1} S \succeq I$ gives $d^T d \ge d_z^T d_z$, so multiplying by
$-\delta < 0$ reverses the inequality: $d^T H d \le -\delta d_z^T d_z$ holds in general
(`negative_curvature_direction_bound`), while the literal ambient inequality can fail — including on
`stochasticNullSpace` for $K_3$ (`counterexample_negative_curvature_direction_bound`,
`counterexample_stochasticNullSpace_negative_curvature_fin_three`). The general ambient bounds are:

- **Generalized $Z^T Z$-metric** ($d_z^T (Z^T H Z + \delta Z^T Z) d_z \le 0$):
  `negative_curvature_direction_bound_metric`.
- **Rayleigh-rescaled ambient bound** ($Z^T Z \preceq C I$ with $C > 0$, $0 \le \delta$):
  $d^T H d \le (-\delta / C) \, d^T d$ (`negative_curvature_direction_bound_of_rayleigh_le`),
  giving $(-\delta / \max_i d_i) \, d^T d$ for `stochasticNullSpace`
  (`stochasticNullSpace_negative_curvature_bound`).

---

### 5. Sections 2, 4.1 & 5 (`dipa_algorithm_revised_final.tex:250, 475, 530`): Full-Rank Null-Space Complement

Lines `475` and `530` write *"such that $AZ = 0$ and $A^T Z$ is full rank"* (and line `250` writes
*"$(AZ)$ is full rank"*). Because $A$ is $r \times n$ and $Z$ is $n \times (n - r)$, the
dimensionally compatible square rank-complementary matrix is $[A^T \mid Z]$ (`Matrix.fromCols Aᵀ Z`),
proved invertible and full rank in `isUnit_fromCols_transpose_blockNullSpace`,
`rank_fromCols_transpose_stochasticNullSpace`, and `exists_reordering_dsConstraintMatrix`.

---

### 6. Section 5 (`dipa_algorithm_revised_final.tex:540, 550`): Condition Numbers of $A_r$ and $Z$

1. **Row-constraint matrix (`540`)**: $A_r A_r^T = \operatorname{diag}(d_1, \dots, d_N)$ gives
   $\kappa_2(A_r A_r^T) = (\kappa_2(A_r))^2 = d_{\max}/d_{\min}$, whereas $\kappa_2(A_r) =
   \sqrt{d_{\max}/d_{\min}}$ (`rowConstraintMatrix_gram_cond_bounds`,
   `rowConstraintMatrix_gram_cond_discrepancy` on $P_3$).
2. **Sparse null-space matrix (`550`)**: $Z^T Z = I + S^T S$ has extremal Rayleigh quotients $1$
   and $\max_i d_i$ whenever $\exists i, d_i \ge 3$ ($\kappa_2(Z^T Z) = \max_i d_i$ and
   $\kappa_2(Z) = \sqrt{\max_i d_i}$,
   `stochasticNullSpace_gram_cond_eq_maxDegree_of_exists_three_le`), whereas on any finite nonempty
   2-regular graph (including $K_3$), $S^T S = I$ gives $Z^T Z = 2 I$ and
   $\kappa_2(Z) = \kappa_2(Z^T Z) = 1 \ne 2 = \max_i d_i$
   (`stochasticNullSpace_gram_eq_two_smul_one_of_regular`,
   `stochasticNullSpace_cond_discrepancy_of_two_regular`,
   `stochasticNullSpace_cond_discrepancy_completeGraph_fin_three`).

---

### 7. Section 5 (`dipa_algorithm_revised_final.tex:565-594`): `Reordering A` Algorithm

The pseudocode at `565-594` omits an explicit tie-breaking rule for selecting linearly independent
rows of $A$ and prints `"positive"` for `"position"` at line `583`;
`exists_reordering_dsConstraintMatrix` formalizes the exact mathematical theorem by extracting an
arbitrary row basis (`exists_linearIndependent'`) and running the combinatorial pivot-elimination
induction (`reordering_dsConstraintMatrix_of_linearIndependent`) to obtain a `0/1`
lower-unitriangular basis $B$ and sparse `{-1, 0, 1}` null space $Z$.

---

### 8. Section 5 (`dipa_algorithm_revised_final.tex:619` vs `626-629`): Rebalancing LP Variable Sign Convention

Line `619` introduces $u, v \ge 0$ with prose formula $x = \bar{x} + v - u$, whereas equations
`eq-LP_scaling2` (`626`, $Au - Av + \gamma s = s$) and `eq-LP_scaling3` (`627`,
$x_{\min} e - \bar{x} \le u - v \le e - \bar{x}$) use $u - v$, corresponding to $x = \bar{x} + u - v$
(`ScalingLPFeasible`, `scalingLP_recovery_of_gamma_zero`, and `scalingLP_sign_discrepancy`).

## Source & Attribution

- **Title**: *Finding a Hamiltonian cycle by finding the global minimizer of a linearly constrained problem*
- **Author(s)**: Michael Haythorpe, Walter Murray
- **Copyright**: Copyright © 2015 Michael Haythorpe, Walter Murray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1503.01815 (`arXiv:1503.01815v2`, 2021-10-25); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map & Source Correspondence

| Module | Source Coverage (`dipa_algorithm_revised_final.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_1503_01815.lean` | Package root | Re-exports all seven formalization modules |
| `Papers/arxiv_1503_01815/Defs.lean` | §1 (`197-240`), §3 (`268-281, 343-359`) | `IsPropertySc`, `IsPropertySr`, `IsWeakPropertySc`, LU predicates, `dartMatrix`, `stochasticFeasible`, `doublyStochasticFeasible`, `rankOneShiftDetObj`, `leadingMinorObj` |
| `Papers/arxiv_1503_01815/PreliminariesLU.lean` | §3.1 (`255-382`) | `theorem1_lu_exists_of_isPropertySc{_fin,}`, `theorem1_lu_last_diag_eq_zero`, `corollary1_lu_col_sum_eq_eLast`, `corollary2_lu_lower_entries_bounds`, `corollary2_lu_pivot_dominance_and_lower_bounds`, `corollary3_lu_exists_of_isPropertySr{_general,}`, `lemma1_rank_and_lu_diag_pos_of_no_zero_offDiag{_general}`, unpatched `l = 0` GE analysis & uniqueness theorems |
| `Papers/arxiv_1503_01815/RefutedRankResults.lean` | §3.1 (`268-395`), §3.2 (`399-426`) | `corollary4_leadingMinor_nonsingular_of_no_zero_offDiag{_general}`, `lemma2_leadingMinor_nonsingular_of_isPropertySc{_general}`, `lemma2_leadingMinor_nonsingular_of_isPropertySr`, `charpoly_add_*`, `det_add_alpha_one_eq_card_mul_det_rankOneLastColShift_of_mulVec_one_eq_zero`, `isUnit_one_sub_rankOneLastColShift_of_mem_rowStochastic_of_rank`, `det_rankOneLastColShift_of_sum_col_eq_zero`, reducible `S_c` boundary counterexamples, and sufficient minor/invertibility theorems |
| `Papers/arxiv_1503_01815/ObjectiveAndBarrier.lean` | §1–2 (`197-253`), §4 (`430-520`) | `det_one_sub_add_const_of_row_col_sum`, `rankOneShiftDetObj_eq_card_mul_leadingMinorObj_of_mem_doublyStochastic`, boundary counterexamples, transpose/reverse symmetry, `exists_doublyStochasticFeasible_hamiltonianCycle_eval`, `le_one_of_*Feasible`, uniform barrier minimizers, Cholesky sufficient descent, negative-curvature counterexample (`counterexample_negative_curvature_direction_bound`) & adjusted formulations (`_of_orthonormal`, `_metric`, `_of_rayleigh_le`) |
| `Papers/arxiv_1503_01815/NullSpace.lean` | §4.1–5 (`475, 495, 502-506, 528-600`) | `blockNullSpace`, `fromCols_mul_blockNullSpace`, `range_blockNullSpace_eq_ker`, `isUnit_fromCols_transpose_blockNullSpace`, `rowConstraintMatrix` Gram/Rayleigh/`κ₂` bounds & `pathGraph 3` discrepancy, `stochasticNullSpace` (`{-1,0,1}` entries, `ZᵀZ = I + SᵀS`, `κ₂` bound for `∃ i, 3 ≤ d_i`, 2-regular & `K₃` discrepancies, `stochasticNullSpace_negative_curvature_bound`, `counterexample_stochasticNullSpace_negative_curvature_fin_three`), `dsConstraintMatrix` rank `< 2N`, Ghouila–Houri TU, Cramer/TU integrality |
| `Papers/arxiv_1503_01815/DeflationAndRounding.lean` | §5 (`606-689`) | `Digraph.deleteArc` helpers, `stochasticRebalance`, `deflateDigraph`, cycle lift/projection (`liftIndexedCycleOfDeflate`, `projectIndexedCycleToDeflate`), `scalingResidual`, `deflateMatrix`, `ScalingLPFeasible`, LP recovery/obstruction/`scalingLP_sign_discrepancy`, binary permutation extraction, `indexedCycle_iff_transitive_of_perm`, `not_single_cycle_fin_four` |
| `Papers/arxiv_1503_01815/ReorderingAndSymmetry.lean` | §2–3 (`246, 263, 397, 425`), §5 (`563-600`), §6 (`719`) | `P ∈ S` leading-minor refutations (`refuted_sec2_*`, `refuted_sec3_leadingMinor_ratio_rowStochastic`) & interior/irreducible adjusted theorems, `lu_zero_pattern_symm_of_isPropertySc_of_symm_zero_pattern`, constructive `Reordering A` row/column basis & null-space theorem (`exists_reordering_dsConstraintMatrix`), §6 single-arc deletion Hamiltonian-cycle equivalence (`isHamiltonian_iff_exists_binary_doublyStochastic_avoiding_dart`) |

## Canonical Shared Carriers Reused

- Graphs, darts, and Hamiltonian cycles: `SimpleGraph`, `SimpleGraph.Dart`, `SimpleGraph.pathGraph`,
  `SimpleGraph.Walk.IsHamiltonianCycle`, `SimpleGraph.IsHamiltonian`,
  `SimpleGraph.IsHamiltonian.of_perm`, `SimpleGraph.isHamiltonian_iff_cycleGraph_isContained`
  (`Mathlib.Combinatorics.SimpleGraph.*`); directed cycles `Digraph`, `Digraph.IndexedCycle`
  (`PaperLib.Combinatorics.Digraph.BipartiteCycle`), and `Digraph.deleteArc`
  (`PaperLib.Combinatorics.Digraph.RootedForest`).
- Stochastic matrices, permutations, and determinants: `Matrix.rowStochastic`,
  `Matrix.colStochastic` (`Mathlib.LinearAlgebra.Matrix.Stochastic`), `doublyStochastic`
  (`Mathlib.Analysis.Convex.DoublyStochasticMatrix`), `Equiv.Perm.permMatrix`
  (`Mathlib.LinearAlgebra.Matrix.Permutation`), `Matrix.IsLowerTriangular`,
  `Matrix.IsUpperTriangular`, `Matrix.PosDef`, `Matrix.adjugate`.
- Triangular unitriangularity, minors, M-matrices, and total unimodularity:
  `Matrix.IsUpperUnitriangular`, `Matrix.principalMinor` (`TauCeti.LinearAlgebra.Matrix.*`),
  `Matrix.IsLowerUnitriangular`, `Matrix.lowerUnitriangularGroup`, `Matrix.IsBlockIrreducible`,
  `Matrix.IsAlmostNonsingularMMatrix` (`PaperLib.LinearAlgebra.Matrix.*`),
  `Matrix.IsZMatrix` (`PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition`), and
  `Matrix.IsTotallyUnimodular`, `Matrix.isTotallyUnimodular_of_int_equitableRowBicoloring`
  (`PaperLib.Optimization.IntegerProgramming.GhouilaHouri`).

## Verification

Verified on a single frozen commit `HEAD` with zero warnings and zero `sorry` placeholders:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_1503_01815'
```
