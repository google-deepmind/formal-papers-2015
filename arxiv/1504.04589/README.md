# A Two-Level Approach to Large Mixed-Integer Programs (`arXiv:1504.04589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical formulations, algorithms, and theorems
from Fu Lin, Sven Leyffer, and Todd Munson, *A Two-Level Approach to Large Mixed-Integer Programs
with Application to Cogeneration in Energy-Efficient Buildings* (`arXiv:1504.04589v1`).

## Source & Attribution

- **Title**: A Two-Level Approach to Large Mixed-Integer Programs with Application to Cogeneration
  in Energy-Efficient Buildings
- **Authors**: Fu Lin, Sven Leyffer, Todd Munson
- **Source**: <https://arxiv.org/abs/1504.04589> (`arXiv:1504.04589v1`, 2015-04-17; Argonne
  preprint `ANL/MCS-P5332-0415`)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (<https://creativecommons.org/licenses/publicdomain/>; note from `StochMIP.tex`: created by
  UChicago Argonne, LLC, Operator of Argonne National Laboratory under Contract No.
  DE-AC02-06CH11357 with the U.S. Department of Energy, with a retained nonexclusive U.S.
  Government license)
- **Disclaimer of Warranties**: The source preprint is dedicated to the public domain without
  warranties of any kind under the Creative Commons Public Domain Dedication.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1504_04589/` and these documentation
  files are an AI-generated formalization adapted from the source preprint. No endorsement by the
  original authors or Argonne National Laboratory is implied.

## Scope & Module Structure

- **Module root**: `Papers.arxiv_1504_04589` (built via Lake library target
  `Papers_arxiv_1504_04589`).
- **Covered scope**: Sections 1–3, equation `(4.21)` of Section 4.5, Section 5 (LP relaxation
  remark), and Appendices A, C, and D of `arXiv:1504.04589v1`. Section 4 (simulation data
  generation with EnergyPlus 8.2, AMPL/CPLEX runtime comparisons, and empirical gap plots) and
  Appendix B (numerical experiment tables) are empirical benchmarks outside formal mathematical
  scope.
- **Formulation repairs & clarifications**: Three typographical discrepancies in the displayed
  Appendix C/D cogeneration models (`SemiCoarseModel.tex` and `CoarseModel.tex`) and three
  statement/boundary clarifications for Proposition 3.1, Algorithm 2, and equation `(3.19)` are
  documented under [Formalization Notes](#formalization-notes) below.

| Module | Namespace | Source coverage (`arXiv:1504.04589v1`) | Key declarations |
| :--- | :--- | :--- | :--- |
| [`TwoLevel/Defs.lean`](Papers/arxiv_1504_04589/TwoLevel/Defs.lean) | `Papers.arxiv_1504_04589.TwoLevelMILP` | Sections 1, 2.1–2.2 (`intro.tex`, `multilevelMIP.tex`) | `TwoStageMILP`, `ProfileFamily`, `aggB`, `aggB_eq_kronecker`, `liftPoint`, `IsSemiCoarseFeasible`, `rowAggOp`, `hatMatrix_aggB_eq_kronecker`, `IsCoarseFeasible` |
| [`TwoLevel/PrimalCoarsening.lean`](Papers/arxiv_1504_04589/TwoLevel/PrimalCoarsening.lean) | `Papers.arxiv_1504_04589.TwoLevelMILP` | Section 2.1, Propositions 2.1–2.2, §5 (`multilevelMIP.tex`, `concl.tex`) | `isFeasible_liftPoint_of_isSemiCoarseFeasible`, `min_obj_le_semiCoarseObj`, `sInf_milp_le_sInf_semiCoarse`, `IncludesPointProfiles`, `extractProfileFamily`, `exists_optimal_semiCoarse_eq_of_includesPointProfiles`, `TwoStageMILP.IsLPFeasible`, `semiCoarseMixedBinaryProgram`, `exists_strict_gap_primalCoarsening` |
| [`TwoLevel/DualCoarsening.lean`](Papers/arxiv_1504_04589/TwoLevel/DualCoarsening.lean) | `Papers.arxiv_1504_04589.TwoLevelMILP` | Section 2.2, Algorithm 1, Proposition 2.3, §4.5 `(4.21)` (`multilevelMIP.tex`, `results.tex`) | `isCoarseFeasible_of_isSemiCoarseFeasible`, `violatedConstraints`, `IsLPWarmStartTrace`, `IsMILPPhaseTrace`, `exists_lpWarmStartTrace`, `exists_milpPhaseTrace`, `exists_twoPhase_convergence`, `lpWarmStart_finite_termination`, `milpPhase_finite_termination`, `coarseMILP_optimal_of_semiCoarseFeasible`, `coarseRelativeGap` |
| [`Cogeneration/FullModel.lean`](Papers/arxiv_1504_04589/Cogeneration/FullModel.lean) | `Papers.arxiv_1504_04589.Cogeneration` | Section 3.1, Appendix A `(A.22a)`–`(A.22p)` (`FullModel.tex`, `cogen.tex`) | `Tech`, `GenTech`, `FullParams`, `FullPoint`, `FullParams.IsFeasible`, `FullParams.isBinary_w_of_isMinOn`, `FullParams.windowParams`, `FullParams.witness_isFeasible` |
| [`Cogeneration/Profiles.lean`](Papers/arxiv_1504_04589/Cogeneration/Profiles.lean) | `Papers.arxiv_1504_04589.Cogeneration` | Sections 3.2–3.3, Appendices C–D (`cogen.tex`, `SemiCoarseModel.tex`, `CoarseModel.tex`) | `dayHourEquiv`, `CogenProfiles`, `switchProfile`, `hatProfile`, `CogenProfiles.IsValid`, `shiftSuperDiag`, `cornerLastFirst`, `sum_shiftSuperDiag_sub_one_sub_smul`, `CogenCoarsePoint`, `liftFullPoint`, `cogenCoarseObj_le_obj_liftFullPoint` |
| [`Cogeneration/CoarsenedModels.lean`](Papers/arxiv_1504_04589/Cogeneration/CoarsenedModels.lean) | `Papers.arxiv_1504_04589.Cogeneration` | Sections 3.2–3.3, Appendices C–D `(C.23)`, `(D.24)` (`cogen.tex`, `SemiCoarseModel.tex`, `CoarseModel.tex`) | `IsSemiCoarseCogenFeasible`, `IsCoarseCogenFeasible`, `isFeasible_liftFullPoint`, `isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible`, `exists_counterexample_literal_semiCoarse_cap_stor`, `exists_counterexample_literal_semiCoarse_lastDay_storage`, `exists_counterexample_literal_cogenCoarseObj`, `exists_nondegenerate_semiCoarse_witness` |
| [`Cogeneration/MovingHorizon.lean`](Papers/arxiv_1504_04589/Cogeneration/MovingHorizon.lean) | `Papers.arxiv_1504_04589.Cogeneration` | Section 3.4, Algorithm 2, Proposition 3.1 (`cogen.tex`) | `extractSnapshot`, `MovingHorizonRun`, `movingHorizon_snapshot_valid`, `movingHorizonRun_profiles_valid`, `MovingHorizonRun.toCogenProfiles`, `MovingHorizonRun.toCogenProfiles_isValid`, `exists_minMax_totalProd_envelope`, `exists_minLeastSquares_profile`, `witnessMovingHorizonRun` |
| [`Cogeneration/TwoLevelIntegration.lean`](Papers/arxiv_1504_04589/Cogeneration/TwoLevelIntegration.lean) | `Papers.arxiv_1504_04589.Cogeneration` | Sections 2–3, §3.4, §4.5 `(4.21)` (`multilevelMIP.tex`, `cogen.tex`, `results.tex`) | `obj_liftFullPoint_eq_cogenCoarseObj_add_midnightSwitch`, `isFeasible_liftFullPoint_of_movingHorizonRun`, `fullHorizonRun`, `isSemiCoarseCogenFeasible_fullHorizonRun`, `liftFullPoint_fullHorizonRun_eq_tightenSwitch`, `cogenRelativeGap_nonneg`, `movingHorizonRun_prodPool_bounds`, `exists_mostFrequent_onOff_snapshot`, `exists_mostFrequent_onOff_unitSnapshot`, `exists_nearestCentroid_cluster`, `exists_nondegenerate_isMinOn_switch_witness` |

## Formalization Notes

Equation numbers below use the compiled numbering of `arXiv:1504.04589v1` (where the LaTeX
equation counter increments continuously across sections without resetting, so the full,
semi-coarse, and coarse cogeneration models in Appendices A, C, and D compile as `(A.22)`,
`(C.23)`, and `(D.24)`). All formalizations and counterexamples are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Water tank storage capacity variable in Appendix C/D (`SemiCoarseModel.tex`, `CoarseModel.tex`)

- **Compiled source location (`arXiv:1504.04589v1`)**:
  - `SemiCoarseModel.tex:42`, equation `(C.23n)`:
    $\sum_{k \in \mathcal{P}_s} \bar{s}_{dk} \bar{S}_k^{\mathrm{out}} \le S_{\mathrm{stor}}^c y_{\mathrm{stor}} \mathbf{1}$.
  - `CoarseModel.tex:41`, equation `(D.24n)`:
    $\sum_{k \in \mathcal{P}_s} \bar{s}_{dk} \hat{\bar{S}}_k^{\mathrm{out}} \le \delta \cdot S_{\mathrm{stor}}^c y_{\mathrm{stor}}$.
- **Observation**: In the full cogeneration model (`FullModel.tex:72`, equation `(A.22n)`), water
  tank storage satisfies $s_t^{\mathrm{out}} \le s_t \le S_{\mathrm{stor}}^c y_{\mathrm{stor}}$.
  Section 3.2 (`cogen.tex:28-32`, equation `(3.18)`) already enforces $s_t^{\mathrm{out}} \le s_t$
  via $\bar{S}_k^{\mathrm{out}} \le \bar{S}_k$, while noting that the remaining capacity
  constraint is substituted into `(C.23n)`. However, `(C.23n)` and `(D.24n)` as printed bound the
  discharge profile $\bar{S}_k^{\mathrm{out}}$ rather than the storage-level profile $\bar{S}_k$.
  When $y_{\mathrm{stor}} = 0$ and a valid profile satisfies $\bar{S}_k > 0$ with
  $\bar{S}_k^{\mathrm{out}} = 0$, setting $\bar{s}_{dk} = 1$ satisfies `(C.23)` and `(D.24)` as
  written while lifting to $s_t > 0 = S_{\mathrm{stor}}^c y_{\mathrm{stor}}$, violating `(A.22n)`.
- **Counterexample (`Cogeneration/CoarsenedModels.lean`)**:
  `Papers.arxiv_1504_04589.Cogeneration.exists_counterexample_literal_semiCoarse_cap_stor`
  constructs a non-degenerate 2-day, 2-hour/day cogeneration instance with strictly positive
  demands, costs, efficiencies, and capacities, valid profiles (`CogenProfiles.IsValid`), verbatim
  semi-coarse feasibility (`IsLiteralSemiCoarseCogenFeasible`), intra-day last-day thermal balance,
  and verbatim coarse feasibility (`IsLiteralCoarseCogenFeasible`), whose lifted full-model point
  violates `FullParams.IsFeasible` at `s 0`.
- **Repaired formulation**: Replacing $\bar{S}_k^{\mathrm{out}}$ by $\bar{S}_k$ in
  `IsSemiCoarseCogenFeasible` (and $\hat{\bar{S}}_k^{\mathrm{out}}$ by $\hat{\bar{S}}_k$ in
  `IsCoarseCogenFeasible`) restores full-model lifting soundness
  (`Papers.arxiv_1504_04589.Cogeneration.isFeasible_liftFullPoint`) and coarse relaxation soundness
  (`Papers.arxiv_1504_04589.Cogeneration.isCoarseCogenFeasible_of_isSemiCoarseCogenFeasible`).

### 2. Final-day intra-day thermal storage balance in Appendix C (`SemiCoarseModel.tex`)

- **Compiled source location (`arXiv:1504.04589v1`)**:
  - `SemiCoarseModel.tex:36-39`, equation `(C.23l)`: imposes the $\delta$-vector inequality
    $$\sum_{k \in \mathcal{P}_s} \bar{s}_{dk} \big[S_\delta - (1 - L^Q) I_\delta\big] \bar{S}_k + \sum_{k \in \mathcal{P}_s} \bar{s}_{(d+1)k} E_\delta \bar{S}_k + \sum_{k \in \mathcal{P}_s} \bar{s}_{dk} \bar{S}_k^{\mathrm{out}} \le (E_j^Q / E_j^P) \sum_{i,k,l} \bar{p}_{ijdkl} \bar{P}_{jkl}$$
    only for $d < |\mathcal{D}|$.
- **Observation**: In the full model (`FullModel.tex:69-70`, equation `(A.22l)`), the thermal
  storage balance
  $s_{t+1} - (1 - L^Q) s_t + s_t^{\mathrm{out}} \le (E_{\mathrm{chp}}^Q / E_{\mathrm{chp}}^P) p_{\mathrm{chp}, t}$
  applies to every $t < |\mathcal{T}| = |\mathcal{D}|\delta$. Because `(C.23l)` is restricted to
  $d < |\mathcal{D}|$ (so that $\bar{s}_{(d+1)k}$ is defined at row $\delta$), the $\delta - 1$
  intra-day transitions on the final day $d = |\mathcal{D}|$ remain unconstrained whenever
  $\delta \ge 2$, allowing lifted points to violate `(A.22l)` on day $|\mathcal{D}|$.
- **Counterexample (`Cogeneration/CoarsenedModels.lean`)**:
  `Papers.arxiv_1504_04589.Cogeneration.exists_counterexample_literal_semiCoarse_lastDay_storage`
  exhibits a non-degenerate 2-day, 2-hour/day cogeneration instance satisfying all standing
  positivity assumptions, `CogenProfiles.IsValid`, `IsLiteralSemiCoarseCogenFeasible`, and the
  repaired storage capacity bound $\bar{S}_k \le S_{\mathrm{stor}}^c y_{\mathrm{stor}}$, while
  violating `(A.22l)` on the final day (`hourOfDay 1 0`) when CHP generation is turned off on day 2.
- **Repaired formulation**: Adding the intra-day rows $h \in \{1, \dots, \delta - 1\}$ on all days
  $d \in \mathcal{D}$ in `IsSemiCoarseCogenFeasible` restores `(A.22l)` for every
  $t < |\mathcal{D}|\delta$ (`Papers.arxiv_1504_04589.Cogeneration.isFeasible_liftFullPoint`).

### 3. Hourly fuel and electricity price weights and repeated day index in Appendix C/D objectives (`SemiCoarseModel.tex`, `CoarseModel.tex`)

- **Compiled source location (`arXiv:1504.04589v1`)**:
  - `SemiCoarseModel.tex:5-11` (unnumbered objective of `(C.23)`) and `CoarseModel.tex:5-11`
    (unnumbered objective of `(D.24)`).
- **Observation**: In the objective of `(A.22)` (`FullModel.tex:44-48`), hourly boiler heat $q_t$
  and utility electricity purchases $u_t$ are weighted by the gas price $G_t$ and electricity price
  $P_t$, and each daily term inside the outer day sum $\sum_d \bar{Y}_d^T [\cdots]$ is indexed by
  the single day $d$. The displayed objectives of `(C.23)` and `(D.24)` (`SemiCoarseModel.tex:10`,
  `CoarseModel.tex:10`) omit the price weights $G_t, P_t$ and repeat the inner day index $d$ across
  the switching, boiler heat, and utility electricity sums (`literalCogenCoarseObj`).
- **Counterexample (`Cogeneration/CoarsenedModels.lean`)**:
  `Papers.arxiv_1504_04589.Cogeneration.exists_counterexample_literal_cogenCoarseObj` constructs a
  non-degenerate 2-day cogeneration instance with $P_t = 3 \neq 1$ and $G_t = 2 \neq 1$ on which
  `literalCogenCoarseObj` disagrees with `cogenCoarseObj` and strictly exceeds the lifted
  full-model objective `P.obj (liftFullPoint Φ pt)`, violating the inequality
  `cogenCoarseObj P Φ pt ≤ P.obj (liftFullPoint Φ pt)`.
- **Repaired formulation**: Including the hourly price weights `P.gasPrice (hourOfDay d h)` and
  `P.elecPrice (hourOfDay d h)` and single-day indexing in `cogenCoarseObj`
  (`Cogeneration/Profiles.lean`) restores the exact midnight-switching decomposition
  `P.obj (liftFullPoint Φ pt) = cogenCoarseObj P Φ pt + midnightSwitchCost P (liftFullPoint Φ pt)`
  (`Papers.arxiv_1504_04589.Cogeneration.obj_liftFullPoint_eq_cogenCoarseObj_add_midnightSwitch`),
  the lifted-objective upper bound `cogenCoarseObj P Φ pt ≤ P.obj (liftFullPoint Φ pt)`
  (`Papers.arxiv_1504_04589.Cogeneration.cogenCoarseObj_le_obj_liftFullPoint`), and the
  full-horizon bound `cogenCoarseObj P _ (fullHorizonCoarsePoint P pt) ≤ P.obj pt`
  (`Papers.arxiv_1504_04589.Cogeneration.cogenCoarseObj_fullHorizonRun_le`) bounding
  `cogenCoarseObj` above by `P.obj` (see Note 6 regarding the omitted inter-day midnight switching
  term).

### 4. Nonnegative minimum unit generation capacity in Proposition 3.1 (`cogen.tex`, `FullModel.tex`)

- **Compiled source location (`arXiv:1504.04589v1`)**:
  - `cogen.tex:95-101` (Proposition 3.1) and `FullModel.tex:53-55, 74` (equations `(A.22c)` and
    `(A.22p)`).
- **Observation**: Proposition 3.1 asserts entrywise nonnegativity $\bar{P}_{jkl} \ge 0$ for the
  unit-level production profiles extracted from solutions of `(A.22)`. In `(A.22p)`, however,
  nonnegativity is stated only for the aggregate technology output $p_{jt} = \sum_i p_{ijt} \ge 0$,
  while individual unit outputs satisfy $R_j^{\mathrm{min}} x_{ijt} \le p_{ijt} \le R_j^{\mathrm{max}} x_{ijt}$
  in `(A.22c)`. Without $R_j^{\mathrm{min}} \ge 0$, a feasible solution of `(A.22)` can have
  $p_{ijt} < 0$ on one unit offset by another unit of the same technology so that $p_{jt} \ge 0$.
- **Formalization choice**: `movingHorizon_snapshot_valid`, `movingHorizonRun_profiles_valid`, and
  `MovingHorizonRun.toCogenProfiles_isValid` (`Cogeneration/MovingHorizon.lean`), as well as
  `FullParams.IsFeasible.pUnit_nonneg` (`Cogeneration/FullModel.lean`), make the physical standing
  hypothesis `∀ j, 0 ≤ P.minPower j` explicit.

### 5. Terminal-window endpoint notation in Algorithm 2 (`cogen.tex`)

- **Compiled source location (`arXiv:1504.04589v1`)**:
  - `cogen.tex:82` (Algorithm 2, final line of the `while` loop).
- **Observation**: On the terminal window $k + w = D$, Algorithm 2 prints
  $\mathcal{W} = \mathcal{R} = \{\delta k + 1, \dots, \delta H\}$, where $H$ is the technology
  lifetime in hours (`FullModel.tex:23`) whereas the problem horizon specified in Algorithm 2's
  input (`cogen.tex:70`) is $D$ days ($\delta D$ hours).
- **Formalization choice**: `FullParams.movingHorizonWindow`, `movingHorizonScheduleEquiv`, and
  `MovingHorizonRun` (`Cogeneration/MovingHorizon.lean`) use the horizon endpoint $\delta D$
  (`D * δ`) on the terminal window $k + w = D$, bijectively covering all `D` days of the horizon.

### 6. End-of-day switching boundary convention in `(3.19)` and midnight switching cost (`cogen.tex`)

- **Compiled source location (`arXiv:1504.04589v1`)**:
  - `cogen.tex:35-39`, equation `(3.19)`: $\bar{W}_{jk}(h) = |\bar{X}_{jk}(h+1) - \bar{X}_{jk}(h)|$.
- **Observation**: Because a single daily profile $\bar{X}_{jk} \in \{0, 1\}^\delta$ has length
  $\delta$, the expression $\bar{X}_{jk}(h+1)$ is defined on intra-day transitions
  $h \in \{1, \dots, \delta - 1\}$ and does not reference the first hour of day $d + 1$ at the
  boundary hour $h = \delta$.
- **Formalization choice**: `switchProfile` (`Cogeneration/Profiles.lean`) sets the final hourly
  entry (`h.val = δ - 1`) to `0`. Consequently, `cogenCoarseObj` accounts for all intra-day
  switching costs while omitting inter-day midnight switching transitions (`midnightSwitchCost` in
  `Cogeneration/TwoLevelIntegration.lean`), yielding the exact identity
  `P.obj (liftFullPoint Φ pt) = cogenCoarseObj P Φ pt + midnightSwitchCost P (liftFullPoint Φ pt)`
  (`obj_liftFullPoint_eq_cogenCoarseObj_add_midnightSwitch`). Under nonnegative lifetime, discount
  factor, and switching costs, this gives `cogenCoarseObj P Φ pt ≤ P.obj (liftFullPoint Φ pt)`
  (`cogenCoarseObj_le_obj_liftFullPoint`), with strict inequality whenever a unit switches across
  midnight between consecutive days.

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1504_04589
```
