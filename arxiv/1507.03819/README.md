# Computing the Similarity Between Moving Curves (`arXiv:1507.03819`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Computing the Similarity Between Moving Curves* by Kevin Buchin, Tim Ophelders, and Bettina Speckmann (`arXiv:1507.03819`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

All compiled definitions, lemmas, theorems, corollaries, and remarks of `main.tex` are formalized inside `namespace Papers.arxiv_1507_03819` and exported via [`Papers/arxiv-1507.03819.lean`](Papers/arxiv_1507_03819/). Two minor source discrepancies (`lem:matchIfD` and Section 3.1 Remark 2) are accompanied by compiling counterexamples under standard Lean axioms and sharp repairs proving all downstream theorems unconditionally; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Computing the Similarity Between Moving Curves*
- **Author(s)**: Kevin Buchin, Tim Ophelders, Bettina Speckmann
- **Copyright**: © Kevin Buchin, Tim Ophelders, and Bettina Speckmann
- **Source**: https://arxiv.org/abs/1507.03819v1 (`arXiv:1507.03819v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Architecture

The formalization models moving curves as bilinear quadrilateral meshes `QuadMesh P T E` over a real normed space `E` (inner-product space for Euclidean exact critical-value extraction in Sections 3–4; `ℝ` and `R2LInf := PiLp ⊤ (fun _ : Fin 2 => ℝ)` for the 1D and 2D $L^\infty$ hardness constructions in Section 5). Running times in Sections 2–5 are formalized in Cslib's Real-RAM step-counting monad `TimeM ℕ` and asymptotic complexity predicate `Cslib.CostIsBigO`.

To prove the $O(P^2 T \log(PT))$ and $O((P^3 T + T_{\mathrm{dec}}) \log(PT))$ parametric-search bounds (`thm:fdIC`, `thm:fdID`, `cor:runningtime`) unconditionally under standard Lean axioms with zero external axioms, the formalization includes a complete, self-contained proof of Seiferas's $O(\log n)$-depth sorting network (`ComparatorNet`, `ExpanderHalver`, `NearSeparator`, `SeiferasSchedule`, `SeiferasWires`, `SeiferasPurity`, `SeiferasBalance`, `SeiferasSort`), linear-time weighted median selection (`WeightedMedian`), and Cole's slowed-down parametric search (`ColeDrain`, `ColeParametricSearch`).

For Section 5 (`thm:NP`, `thm:fdApx`, `thm:fdOrient`):
- **Theorem `thm:NP`** is formalized in `AsyncConstNP.lean` via an explicit `O(P² T)` Real-RAM verifier `asyncConstVerifyTimeM` taking a piecewise-linear temporal alignment certificate `τ : PwlGridAlignment T₁ T₂ (T₁ + T₂)` and proving exact soundness and completeness (`thm_NP_iff`) together with `thm_NP_verifier_costIsBigO`.
- **Theorems `thm:fdApx` and `thm:fdOrient`** are formalized using CslibFrontier's `ExactThreeSAT_npHard` and `PromiseProblem.gapMin` / `PromiseProblem.NPHard` / `PromiseProblem.NPHard.notMem_PromiseP` over discrete integer mesh grids (`MeshGrid1D`, `MeshGrid2D`) with standard binary framed-list encodings (`encMeshPair1D`, `encMeshPair2D`) and multi-tape Turing-machine polynomial-time reductions (`computableInPolyTime_reduce1D`, `computableInPolyTime_reduce2D`).

## Formalized Results (1:1 Map with `main.tex`)

| Paper reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_1507_03819.*`) | Module | Notes |
| :--- | :--- | :--- | :--- |
| §2 Eq. (`eq:fdC`, L228–230) | `identityFrechetDist_eq_max_vertices`, `identityFrechetDistTimeM_ret`, `identityFrechetDist_costIsBigO` | `IdentityAndConvexity.lean` | Exact vertex max & `O(P T)` time |
| §2 Realignment (L235–251) | `PwlGridAlignment`, `QuadMesh.subdivide_bilinear_eq`, `bimonotoneAsyncConstCost_pwlGridAlignment` | `IdentityAndConvexity.lean` | Predefined PWL realignment in `O(K L)` |
| §3 Lemma (`thm:convex`, L297) | `freeSpaceCell3D_convex_xy_slice`, `freeSpaceCell3D_convex_xy_line`, `freeSpaceCell3D_convex_t_line` | `IdentityAndConvexity.lean` | Convexity along `xy`-planes and `t`-lines |
| §3 Lemma (`thm:convexSnap`, L307) | `freeSpace2D_eq_iInter_nat` | `IdentityAndConvexity.lean` | Snap of 2D freespace to integer timestamps |
| §3 Lemma (`thm:isctConvexCell`, L319) | `freeSpaceCell2D_convex` | `IdentityAndConvexity.lean` | Convexity of every 2D cell `C_{x,y}` |
| §3 Decision (L330–334) | `syncConstDecideTimeM`, `syncConstDecide_iff`, `syncConstDecide_costIsBigO`, `syncConstDecide_costIsBigO_rect` | `SyncConstDecision.lean`, `SyncConstExact.lean` | `O(P Q T)` / `O(P² T)` Alt–Godau decision |
| §3.1 Theorem (`thm:fdIC`, L353–355) | `syncConstComputeTimeM`, `syncConstComputeTimeM_ret`, `thm_fdIC_costIsBigO` | `SyncConstParametric.lean` | Exact `O(P² T log(P T))` via Cole's search |
| §3.1 Remark 1 (L357–361) | `remark1_costIsBigO` | `SyncConstParametric.lean` | Rectangular `O(P Q T log(P Q T))` bound |
| §3.1 Remark 2 (L363–366) | `remark2_minimum_counterexample`, `remark2_optimal_linear_interp_eq_max`, `remark2ComputeTimeM_ret`, `remark2_costIsBigO` | `SyncConstParametric.lean` | See [Formalization Notes](#formalization-notes) (`min` → `max`) |
| §4.2 Lemma (`lem:witnessIfNoD`, L433–435) | `lem_witnessIfNoD`, `obsRelTrans_imp_lt_syncDynFrechetDist` | `SyncDynPartition.lean` | Soundness of obstacle dependency closure |
| §4.2 Lemma (`lem:matchIfD`, L445–447) | `lem_matchIfD_counterexample`, `lem_matchIfD_repaired` | `SyncDynGrid.lean`, `SyncDynPartition.lean` | See [Formalization Notes](#formalization-notes) |
| §4.2 Theorem (`thm:fdrel`, L465–467) | `thm_fdrel`, `gridObstacleCover` | `SyncDynPartition.lean`, `SyncDynGrid.lean` | `ε < syncDynFrechetDist ↔ (d, u) ∈ R⁺` |
| §4.3 Theorem (`thm:fdID`, L536–538) | `syncDynComputeWithOracleTimeM_ret`, `thm_fdID_costIsBigO` | `SyncDynParametric.lean` | `O((P³ T + T_dec) log(P T))` parametric search |
| §4.4 Theorem (`thm:small`, L579) | `syncDynDecideTimeM_ret`, `thm_small_costIsBigO` | `SyncDynDecision.lean` | `O(P³ T log P)` sparse-graph decision |
| §4.4 Corollary (`cor:runningtime`, L588–590) | `syncDynComputeTimeM_ret`, `cor_runningtime_costIsBigO` | `SyncDynParametric.lean` | `O(P³ T log P log(P T))` exact algorithm |
| §4.5 Pareto Queries (L593–607) | `MinSegTree`, `ParetoGrid.buildTimeM_spec`, `ParetoGrid.queryTimeM_spec` | `ParetoQueries.lean` | `O(n m)` preprocessing, `O(n log m)` queries |
| §5 Theorem (`thm:NP`, L615–617) | `asyncConstVerifyTimeM`, `thm_NP_iff`, `thm_NP_verifier_costIsBigO` | `AsyncConstNP.lean` | `O(P² T)` Real-RAM NP verifier |
| §5 Lemma (`thm:fd3`, L665–667) | `lem_fd3_asyncDyn`, `lem_fd3_asyncConst` | `Hardness1D.lean` | Unsatisfiable 3-CNF ⇒ distance `≥ 3` |
| §5 Lemma (`thm:fd2`, L675–677) | `lem_fd2_asyncConst`, `lem_fd2_asyncDyn` | `Hardness1D.lean` | Satisfiable 3-CNF ⇒ distance `≤ 2` |
| §5 Theorem (`thm:fdApx`, L686–688) | `computableInPolyTime_reduce1D`, `thm_fdApx_asyncConst`, `thm_fdApx_asyncDyn`, `thm_fdApx_asyncConst_notMem_PromiseP`, `thm_fdApx_asyncDyn_notMem_PromiseP` | `HardnessGadget.lean`, `Hardness1D.lean` | NP-hardness of factor-`1.5` 1D approximation |
| §5.1 Theorem (`thm:fdOrient`, L727–729) | `lem_fdOrient_unsat`, `lem_fdOrient_sat`, `computableInPolyTime_reduce2D`, `thm_fdOrient_npHard`, `thm_fdOrient` | `Hardness2D.lean` | NP-hardness of factor-`1.5` 2D `L^∞` approximation |
| Non-vacuity witnesses | `nonvacuity_syncConst_and_syncDyn`, `nonvacuity_asyncConst_verifier`, `nonvacuity_paretoGrid`, `nonvacuity_hardness1D`, `nonvacuity_hardness2D` | `Witnesses.lean` | Non-degenerate joint-hypothesis inhabitation |

## Formalization Notes

1. **Section 3.1, Remark 2 (`main.tex:363–366`, `arXiv:1507.03819`)**: The remark states that for two sequences of $T$ curves without predefined temporal interpolations, *"the Fréchet distance is the minimum Fréchet distance between two curves $A_t$ and $B_t$"*, which is a typographical slip for **maximum** (since any synchronous matching must match $A_t$ with $B_t$ at every timestamp $t$, its cost is at least $\max_t \delta_F(A_t, B_t)$).
   - **Compiling counterexample**: `Papers.arxiv_1507_03819.remark2_minimum_counterexample` (`SyncConstParametric.lean`) exhibits `1 × 1` curves `A, B` in `ℝ` with $\delta_F(A_0, B_0) = 0$ and $\delta_F(A_1, B_1) = 1$, for which every synchronous dynamic (and hence synchronous constant) matching has cost $\ge 1 > 0 = \min_t \delta_F(A_t, B_t)$.
   - **Sharp repair**: `Papers.arxiv_1507_03819.remark2_optimal_linear_interp_eq_max`, `remark2ComputeTimeM_ret`, and `remark2_costIsBigO` prove that the optimal linear-interpolation Fréchet distance equals $\max_t \delta_F(A_t, B_t)$ and is computable in $O(T P^2 \log P)$ time.

2. **Section 4.2, Lemma `lem:matchIfD` (`main.tex:445–463`, `arXiv:1507.03819`)**: The proof of Lemma `lem:matchIfD` constructs a matching $\mu$ of cost $\le \varepsilon$ whenever $(d, u) \notin \mathcal{R}^+$ by taking the tightest slice path $\pi_t$ above the reachable set $D$ at each timestamp $t$, asserting that the slice paths $\pi_t$ glue continuously into a matching $\mu$ avoiding all obstacles. At the exact threshold $\varepsilon = \delta_F^{\mathrm{sync\text{-}dyn}}(A, B)$, however, the open obstacle complement can admit a tight discontinuous jump at an interior time $t^*$ where two obstacles meet along a shared boundary without belonging to $\mathcal{R}^+$, so that no continuous matching attains cost $\le \varepsilon$ even though $(d, u) \notin \mathcal{R}^+$ and the infimum equals $\varepsilon$ (equivalently, Theorem `thm:fdrel`'s strict inequality $\varepsilon < \delta_F \iff (d, u) \in \mathcal{R}^+$ holds exactly).
   - **Compiling counterexample**: `Papers.arxiv_1507_03819.lem_matchIfD_counterexample` (`SyncDynGrid.lean`) exhibits explicit `2 × 2` meshes `lemMatchIfDCounterA` and `lemMatchIfDCounterB` in `ℝ` together with a finite connected `ObstacleCover` at $\varepsilon = 1$ such that $(d, u) \notin \mathcal{R}^+$ and $\delta_F^{\mathrm{sync\text{-}dyn}}(A, B) = 1$, yet every `SyncDynBimonotone` and every `SyncDynMatching` has strictly larger cost $> 1$.
   - **Sharp repair**: `Papers.arxiv_1507_03819.lem_matchIfD_repaired` (`SyncDynPartition.lean`) proves that whenever $(d, u) \notin \mathcal{R}^+$ at threshold $\varepsilon$, for every $\eta > 0$ there exists a continuous `SyncDynMatching` of cost $\le \varepsilon + \eta$. This directly implies Theorem `thm:fdrel` (`thm_fdrel`: $\varepsilon < \delta_F^{\mathrm{sync\text{-}dyn}}(A, B) \iff (d, u) \in \mathcal{R}^+$) and all downstream Section 4 results (`thm_small_costIsBigO`, `thm_fdID_costIsBigO`, `cor_runningtime_costIsBigO`) without any extra hypotheses.

## Module Structure

- `Defs.lean`: Parameter intervals, `QuadMesh`, bilinear evaluation, and all six Fréchet distance definitions.
- `IdentityAndConvexity.lean`: Section 2 (`eq:fdC`, `PwlGridAlignment`) and Section 3 convexity Lemmas `thm:convex`, `thm:convexSnap`, `thm:isctConvexCell`.
- `SyncConstDecision.lean`, `SyncConstExact.lean`, `SyncConstCritical.lean`: Section 3 `O(P Q T)` / `O(P² T)` decision procedure, exact attainment, and critical values.
- `ComparatorNet.lean`, `ExpanderHalver.lean`, `NearSeparator.lean`, `SeiferasSchedule.lean`, `SeiferasWires.lean`, `SeiferasPurity.lean`, `SeiferasBalance.lean`, `SeiferasSort.lean`: Self-contained $O(\log n)$-depth sorting network.
- `WeightedMedian.lean`, `ColeDrain.lean`, `ColeParametricSearch.lean`, `RadicalBranch.lean`: Cole's slowed-down parametric search and radical critical-value branches.
- `SyncConstParametric.lean`: Theorem `thm:fdIC`, Remark 1, and Remark 2 (counterexample + `max` repair).
- `ParetoQueries.lean`: Section 4.5 augmented min-segment-tree `ParetoGrid`.
- `SyncDynBimonotone.lean`, `SyncDynPartition.lean`, `SyncDynGrid.lean`: Section 4.2 bimonotone surfaces, `lem_witnessIfNoD`, `lem_matchIfD_counterexample`, `lem_matchIfD_repaired`, `thm_fdrel`, and `gridObstacleCover`.
- `SyncDynGraphHelpers.lean`, `SyncDynDecision.lean`: Section 4.4 sparse `O(P³ T)` graph and Theorem `thm:small` (`O(P³ T log P)`).
- `SyncDynCritical.lean`, `SyncDynParametric.lean`: Section 4.3 critical values, Theorem `thm:fdID`, and Corollary `cor:runningtime`.
- `AsyncConstNP.lean`: Section 5 Theorem `thm:NP` (`O(P² T)` Real-RAM verifier).
- `HardnessGadget.lean`, `Hardness1D.lean`, `Hardness2D.lean`: Section 5 1D and Section 5.1 2D $L^\infty$ 3-SAT reductions (`thm:fd3`, `thm:fd2`, `thm:fdApx`, `thm:fdOrient`).
- `Witnesses.lean`: Unconditional non-degenerate joint-hypothesis witnesses for all headline theorems.
