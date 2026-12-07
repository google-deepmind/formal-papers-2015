# A Sum-of-Squares Approach to the Stability and Control of Interconnected Systems using Vector Lyapunov Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soumya Kundu and Marian Anghel, *"A Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector Lyapunov Functions"*, `arXiv:1501.05266v2` (submitted 2015-01-21). All declarations in `Papers/arxiv_1501_05266/` reside in `namespace Papers.arxiv_1501_05266` and are exported through `Papers/arxiv_1501_05266.lean`.

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Soumya Kundu and Marian Anghel, *"A Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector Lyapunov Functions"*, `arXiv:1501.05266v2` (`acc_v7.tex`). For each item, we cite the compiled LaTeX location, explain the discrepancy, identify a verified Lean 4 counterexample satisfying the paper's standing assumptions, and point to the amended theorem statements in `namespace Papers.arxiv_1501_05266`.

---

### 1. Compactness of Initial Subsystem Lyapunov Sublevel Sets in Sections III–IV and Lemma 1

- **Compiled source locations (`arXiv:1501.05266v2`, `acc_v7.tex`)**:
  - Section III, Eqs. (11a)–(11b) and (12) (lines 278–296): characterizes subsystem Lyapunov functions via local sum-of-squares (SOS) conditions on `\mathcal{D}_i = {x_i ∈ ℝ^{n_i} | p_i(x_i) ≤ β_i}` and translates asymptotic stability into `\forall i, \lim_{t \to +\infty} V_i(x_i(t)) = 0`.
  - Section IV-A, Lemma 1 and Eqs. (14a)–(14b) (lines 322–331), Appendix A (lines 643–678), and Putinar SOS translation in Eqs. (15)–(16) (lines 337–345): concludes asymptotic stability of the interconnected system on `\mathcal{D} = {x ∈ ℝ^n | \forall i, V_i(x_i) ≤ ε_i^0}` (invoking `\bar{r}_i^1 := \sup_{x ∈ \mathcal{D}_i^1} \dot{V}_i(x) < 0` in Eq. (30b), line 658, and Eq. (12), line 677) and translates Eqs. (14a)–(14b) via Theorem 2 without assuming compactness of the sublevel sets `{x_i ∈ ℝ^{n_i} | V_i(x_i) ≤ ε_i^0}` (or global radial unboundedness of `V_i`).
- **Mathematical analysis**:
  A positive definite polynomial `V_i` satisfying the local initial SOS conditions in Eqs. (11a)–(11b) on a compact neighborhood `{p_i(x_i) ≤ β_i}` of the origin need not be radially unbounded and can possess unbounded sublevel sets `{x_i | V_i(x_i) ≤ ε_i^0}` along an asymptotic valley where `V_i(x_i) \to 0` as `‖x_i‖ \to +\infty`. Along such a valley, `\sup_{x ∈ \mathcal{D}_i^k} \dot{V}_i(x)` can equal `0` even when `\dot{V}_i(x) < 0` holds pointwise on `\mathcal{D}_i^k`, and a forward solution starting inside `\mathcal{D}` can satisfy `V_i(x_i(t)) \to 0` while `‖x(t)‖ \to +\infty`.
- **Counterexample**:
  - `Papers.arxiv_1501_05266.erratum1_noncompact_polynomial_counterexample` (`InterconnectedStability.lean`) and `Papers.arxiv_1501_05266.erratum1_subsysInitLyapunovSOS` (`VanDerPolControl.lean`) construct the single-subsystem (`m = 1`, `n_1 = 2`, `g_1 = 0`) polynomial system
    `V_1(x_{11}, x_{12}) = x_{11}^2 + x_{12}^2 (1 - x_{11} x_{12})^2`,
    `f_1(x_1) = [-x_{11}, x_{12}(1 + 2(1 - x_{11} x_{12}) - 4(1 - x_{11} x_{12})^2)]^T`,
    with `ε_1^k = (1 / 16) / 2^k`.
  - Every standing hypothesis holds: `V_1` is a globally positive definite polynomial (`V_1(0) = 0` and `V_1(z) > 0` for all `z ≠ 0`), `(V_1, f_1)` satisfies `IsSubsysInitLyapunovSOS` on `{x_1 ∈ ℝ^2 | x_{11}^2 + x_{12}^2 ≤ 1 / 64}`, `f_1(0) = 0`, `ε_1^k` is strictly decreasing with `ε_1^k \to 0`, and `\dot{V}_1(x) < 0` holds strictly on every annular set `\mathcal{D}_1^k`. Nevertheless, `{z ∈ ℝ^2 | V_1(z) ≤ ε_1^0}` is noncompact and the global forward solution `x(t) = ((1/4) e^{-t}, 4 e^t)` starts in `\mathcal{D}` (`V_1(x(0)) = 1 / 16 = ε_1^0`), satisfies `V_1(x(t)) = (1 / 16) e^{-2t} \to 0`, and diverges in norm (`‖x(t)‖ \to +\infty`).
- **Formalized statement**:
  - `tendsto_zero_iff_forall_tendsto_lyap`, `interconnected_asympStable_of_annular_neg`, `exists_forwardSol_in_sublevelDomain`, and `interconnected_poly_asympStable_of_annular_neg` (`InterconnectedStability.lean`) include explicit compactness of the initial subsystem sublevel sets `{z | V_i(z) ≤ ε_i^0}` (which is discharged for quadratic and SOS-coercive subsystem Lyapunov functions in `VanDerPolSubsystems.lean` via `vdpSubsysV_isCompact_sublevel` and `vdpSubsysV_isArchimedean`).
  - `isArchimedean_localAnnularGens_of_subsys_certs` and `condAsymptoticSOS_of_forall_neg_of_isArchimedean` (`InterconnectedStability.lean`) derive Archimedeanity of the local annular quadratic module from Archimedean subsystem sublevel certificates.

---

### 2. Non-Strict Sum-of-Squares Conditions vs. Strict Dissipation in Sections IV-A and V

- **Compiled source locations (`arXiv:1501.05266v2`, `acc_v7.tex`)**:
  - Section IV-A, Eqs. (16) and (17a)–(17b) (lines 340–356): states that Putinar's Positivstellensatz translates the strict annular inequality `\dot{V}_i(x) < 0` on `\mathcal{D}_i^k` (Eqs. (14a)–(14b)) into the equivalent SOS membership
    `-\nabla V_i^T (f_i + g_i) - \sigma_{i0}^k (V_i - \epsilon_i^{k+1}) - \sum_{j \in \mathcal{N}_i} \sigma_{ij}^k (\epsilon_j^k - V_j) \in \Sigma_{\bar{n}_i}`.
  - Section V, Eqs. (19)–(20) and Step 3 (lines 383–395): similarly translates strict boundary dissipation `\nabla V_i^T (f_i + g_i + F_i^k) < 0` on `{V_i = \epsilon_i^k, V_j ≤ \epsilon_j^k \forall j \in \mathcal{N}_i \setminus \{i\}}` into the non-strict SOS identity Eq. (20) without a positive scalar margin, and applies Eq. (16) to the controlled dynamics in Step 3.
- **Mathematical analysis**:
  An SOS decomposition `-\dot{V}_i - \sigma_{i0}^k (V_i - \epsilon_i^{k+1}) - \sum_{j \in \mathcal{N}_i} \sigma_{ij}^k (\epsilon_j^k - V_j) \in \Sigma_{\bar{n}_i}` implies only the non-strict inequality `\dot{V}_i(x) ≤ 0` on `\mathcal{D}_i^k` (and similarly Eq. (20) implies only `\nabla V_i^T (f_i + g_i + F_i^k) ≤ 0` on `{V_i = \epsilon_i^k, V_j ≤ \epsilon_j^k}`). Putinar's Positivstellensatz characterizes strict positivity `p > 0` on a compact basic closed semialgebraic set via existence of a strictly positive scalar margin `\delta > 0` such that `p - \delta` belongs to the quadratic module. Without `\delta > 0`, stationary boundary equilibria on `\mathcal{D}` can satisfy the non-strict SOS conditions for all `i` and all iterations `k` with `\epsilon_i^k \to 0` while preventing asymptotic convergence to the origin.
- **Counterexample**:
  - `Papers.arxiv_1501_05266.not_strict_neg_of_condAsymptoticSOS_witness` (`InterconnectedStability.lean`) and `Papers.arxiv_1501_05266.erratum2_nonstrict_sos_not_asymp_stable_witness` (`VanDerPolControl.lean`) consider the two-subsystem polynomial network (`m = 2`, `n_1 = n_2 = 1`) with `V_i(x_i) = x_i^2`, `f_i(x_i) = -x_i`, `g_1(x) = x_1 x_2^2`, `g_2(x) = x_2 x_1^2`, `\mathcal{N}_i = \{1, 2\}`, and `\epsilon_i^k = 2^{-k}`.
  - Both isolated subsystems satisfy `IsSubsysInitLyapunovSOS` with compact sublevel sets `{z | V_i(z) ≤ \epsilon_i^0}`, `g_i(0) = 0`, `HasNeighborScope g N`, and `\epsilon_i^k` is strictly decreasing to `0`. Taking `\sigma_{i0}^k = 0` and `\sigma_{i, 3-i}^k = 2 x_i^2 \in \Sigma_2` gives the exact SOS identity
    `-\dot{V}_1(x) - 2 x_1^2 (2^{-k} - x_2^2) = 2 (1 - 2^{-k}) x_1^2 \in \Sigma_2`
    for all `k ≥ 0`, so `condAsymptoticSOS`, `IsControlSOSFeasible` (with `F_i^k = 0`), and `IsControlledStepSOSFeasible` (with `F_i^k = 0`) all hold for every `i` and `k`. Yet `x(t) = (1, 1) \in \mathcal{D}` is a stationary global ODE solution (`f_i(1) + g_i(1, 1) = 0`) that never converges to `0`.
- **Formalized statement**:
  - `condAsymptoticSOSWithMargin` and `condAsymptoticSOSWithMargin_iff_of_isArchimedean` (`InterconnectedStability.lean`) incorporate a positive scalar margin `\delta > 0`, yielding an exact bidirectional equivalence with strict negativity `\dot{V}_i < 0` on `\mathcal{D}_i^k` under Archimedeanity.
  - `IsControlStrictFeasible`, `isControlSOSFeasible_of_strictInequality_of_sublevel_compact`, `stagewise_strict_descent`, and `closedLoop_asymptotic_stability_of_annular_descent` (`DecentralizedControl.lean`) formulate strict boundary and annular dissipation explicitly and connect them to SOS feasibility via Putinar's Positivstellensatz.

---

### 3. Positive Limit Sublevel Sets vs. Origin Lyapunov Stability in Lemma 1, Footnote 5

- **Compiled source location (`arXiv:1501.05266v2`, `acc_v7.tex`)**:
  - Section IV-A, Lemma 1, Footnote 5 (line 330): states *"If the limit condition does not hold, we can only guarantee stability in the sense of Lyapunov [20], [1]."*
- **Mathematical analysis**:
  When each strictly decreasing sequence `\epsilon_i^k` converges to a positive limit `\epsilon_i^\infty = \lim_{k \to +\infty} \epsilon_i^k > 0`, the annular negativity hypothesis `\dot{V}_i(x) < 0` on `\mathcal{D}_i^k` constrains the vector field only where `\epsilon_i^{k+1} ≤ V_i(x_i) ≤ \epsilon_i^k` (hence only in the region `{V_i(x_i) > \epsilon_i^\infty}`) and places no sign restriction on `\dot{V}_i` inside the open core `{\forall i, V_i(x_i) < \epsilon_i^\infty}`. Trajectories starting in `\mathcal{D}` remain forward-invariant in `\mathcal{D}` and converge toward the limit sublevel set `{x | \forall i, V_i(x_i) ≤ \epsilon_i^\infty}`, but cross-couplings `g_i(x)` can destabilize the origin inside that core so that Lyapunov stability of `x = 0` fails.
- **Counterexample**:
  - `Papers.arxiv_1501_05266.erratum3_pos_limit_not_lyapunov_stable_witness` (`InterconnectedStability.lean`) constructs the two-subsystem polynomial network (`m = 2`, `n_1 = n_2 = 1`) with `V_i(x_i) = x_i^2`, `f_i(x_i) = -x_i`, `g_1(x) = 2 x_2 (1 - x_1^2)`, `g_2(x) = 2 x_1 (1 - x_2^2)`, and `\epsilon_i^k = 1 + \frac{1}{10 \cdot 2^k} \downarrow 1`.
  - Both isolated subsystems satisfy `IsSubsysInitLyapunovSOS` (`\dot{V}_{i,\mathrm{iso}} = -2 x_i^2`), `{z | V_i(z) ≤ \epsilon_i^0}` is compact, `g_i(0) = 0`, `g_i` vanishes whenever the neighbor state is zero, and `\dot{V}_i(x) < 0` holds strictly on every `\mathcal{D}_i^k` (`k ∈ ℕ`). However, along the diagonal `x_1 = x_2 = u` near the origin, `\dot{u} = u (1 - 2 u^2) > 0` for `0 < u < 1 / \sqrt{2}`, driving trajectories from arbitrarily small initial norms `‖x(0)‖ < \delta` out past `‖x(t)‖ > 1 / 2` and disproving `IsInterconnectedLyapunovStableIn`.
- **Formalized statement**:
  - `interconnected_bounded_and_converge_to_limit_sublevel` (`InterconnectedStability.lean`) establishes the exact valid conclusion for arbitrary limits `\epsilon_i^\infty = \lim_{k \to +\infty} \epsilon_i^k ≥ 0`: every forward solution starting in `\mathcal{D}` remains in `\mathcal{D}` for all `t ≥ 0` and satisfies `\forall i, \forall \eta > 0, \exists T ≥ 0, \forall t ≥ T, V_i(x_i(t)) < \epsilon_i^\infty + \eta`.

## Source & Attribution

- **Title**: *A Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector Lyapunov Functions*
- **Author(s)**: Soumya Kundu, Marian Anghel
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1501.05266v2 (`arXiv:1501.05266v2`, submitted 2015-01-21); arXiv math.DS, math.OC (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axiom footprint**: Every definition, lemma, proposition, theorem, Van der Pol network certification, and counterexample witness compiles with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem` axioms and no unproved conjecture hypotheses are used.
- **Shared mathematical prerequisite**: The compact-certificate formulation of Putinar's Positivstellensatz (Theorem 2 in Section II-B, deducing Archimedeanity of a finitely generated quadratic module from a single element `u ∈ M(g_1, ..., g_m)` with compact basic closed locus `{x | u(x) ≥ 0}`) is developed for general multivariate polynomials `MvPolynomial σ ℝ` in `PaperLib/Algebra/Order/QuadraticModule/CompactCertificate.lean`.
- **Empirical plots and numerical solver tables in Section VI**: Figures 1–5 (`osc_net9.eps`, `ROAcompare.eps`, `dynamics*.eps`) and the decimal SDP solver outputs in Tables I–III (`acc_v7.tex`, lines 443–631) illustrate numerical trajectories and SOSTOOLS/SeDuMi runs on undisclosed random parameter draws `μ_j ∈ (-2, 0)` and `ζ_{jk} ∈ (-0.2, 0.2)` rather than standalone theorem statements. All mathematical content of Section VI is formalized:
  1. The general 18-dimensional nine-oscillator Van der Pol ODE model (Eqs. (22a)–(22b)), isolated oscillator SOS Lyapunov certification and unit-sublevel ROA estimates for arbitrary `μ ∈ (-2, 0)`, the seven-subsystem state decomposition and neighbor graph (Eq. (23)), the exact printed subsystem `S_2` dynamics (Eq. (24)), and the exact printed Section VI-C velocity feedback polynomials (Eq. (27)) (`VanDerPolModel.lean`, `VanDerPolSubsystems.lean`).
  2. A concrete non-symmetric 18-dimensional nine-oscillator seven-subsystem Van der Pol network (`μ_j ∈ (-2, 0)`, `ζ_{jk} ∈ (-0.2, 0.2)`) certified asymptotically stable without control (`controlActivationSet = ∅`) via positive-margin Putinar SOS certificates and global forward ODE convergence, matching Section VI-B (`VanDerPolNetwork.lean`).
  3. A concrete non-symmetric 18-dimensional nine-oscillator seven-subsystem Van der Pol network whose initial uncontrolled activation set is exactly `{0, 1, 4}` (subsystems `{S_1, S_2, S_5}`) and whose velocity-only linear state feedback laws on `{S_1, S_2, S_5}` satisfy all decentralized SOS feasibility conditions and certify unique global closed-loop ODE trajectories converging to the origin, matching Section VI-C (`VanDerPolControl.lean`).
- **Statement discrepancies and formalization notes**: Three mathematical refinements needed for soundness of Sections III–V (compactness of initial subsystem Lyapunov sublevel sets, positive dissipation margins in Putinar SOS translations of strict inequalities, and convergence to the limit sublevel set rather than Lyapunov stability of the origin when `lim_{k→∞} ε_i^k > 0` in Lemma 1, Footnote 5) are documented with compiling polynomial ODE counterexamples in `## Formalization Notes`.

## Module Structure

| File | Lines | Contents |
|:--- | ---: |:--- |
| `PaperLib/Algebra/Order/QuadraticModule/CompactCertificate.lean` | 331 | Finite-generator SOS representations, compact-certificate Archimedeanity via Wörmann's theorem, compact-certificate Putinar Positivstellensatz, and Jacobi–Prestel sharpness witness. |
| `Papers/arxiv_1501_05266/LyapunovROA.lean` | 1,290 | Section II (Sections II-A–II-B): polynomial ODE vector fields and Lie derivatives on `EuclideanSpace ℝ (Fin n)`, Theorem 1 (Lyapunov and asymptotic stability), ROA sublevel invariance and unit normalization, SOS cones, quadratic modules, Theorem 2 (Putinar's Positivstellensatz), and SOS Lyapunov stability. |
| `Papers/arxiv_1501_05266/InterconnectedStability.lean` | 1,487 | Sections III, IV, IV-A, and Appendix A: interconnected subsystem decomposition on `EuclideanSpace ℝ (Σ j, Fin (n j))`, semantic neighbor sets, initial subsystem SOS Lyapunov certification, Lemma 1 and Appendix A proof, local neighborhood Putinar SOS equivalence, `0`-th step to `k`-th step persistence (Footnote 6), and Formalization Notes 1 & 3 counterexamples. |
| `Papers/arxiv_1501_05266/DecentralizedControl.lean` | 1,483 | Section V: control activation set `controlActivationSet`, neighborhood reduction, Putinar SOS characterization of subsystem polynomial feedback synthesis, stagewise controlled dissipation, local Lipschitz regularity, and global closed-loop ODE existence, uniqueness, and asymptotic stability. |
| `Papers/arxiv_1501_05266/VanDerPolModel.lean` | 994 | Section VI-A & Section VI-C printed polynomials: nine-oscillator Van der Pol model (Eqs. (22a)–(22b)), isolated oscillator quadratic Lyapunov SOS certification for all `μ ∈ (-2, 0)`, seven-subsystem decomposition and neighbor graph (Eq. (23)), printed `S_2` dynamics (Eq. (24)), and printed linear velocity controllers (Eq. (27)). |
| `Papers/arxiv_1501_05266/VanDerPolSubsystems.lean` | 1,102 | Sections III–VI bridges: equivalence between Section IV and Section V carriers, isolated product ROA `isolatedProductROA` (`\mathcal{R}_A^0`, Eqs. (13a)–(13b)), seven-subsystem Lyapunov SOS bounds and Archimedean sublevel certificates, and oscillator-level Lie-derivative identity. |
| `Papers/arxiv_1501_05266/VanDerPolNetwork.lean` | 449 | Section VI-B: concrete 18-dimensional nine-oscillator seven-subsystem Van der Pol network certified asymptotically stable without control (`controlActivationSet = ∅`). |
| `Papers/arxiv_1501_05266/VanDerPolControl.lean` | 1,079 | Section V, Section VI-C & Formalization Notes 1–2: Putinar sufficiency for `IsControlledStepSOSFeasible`, concrete 18-dimensional nine-oscillator seven-subsystem Van der Pol network with active control set `{0, 1, 4}` (`{S_1, S_2, S_5}`) stabilized by velocity-only linear feedback, and Formalization Notes 1 & 2 counterexample witnesses. |
| `Papers/arxiv_1501_05266.lean` | 60 | Top-level public export module for `Papers.arxiv_1501_05266`. |

## Source-to-Lean Map

| Source item (`acc_v7.tex`) | Key Lean declarations (`Papers.arxiv_1501_05266`) |
|:--- |:--- |
| Section II-A, Eq. (1) & Definition 1 / Eq. (2) (lines 147–164): equilibrium & asymptotic stability | `IsEquilibriumOrigin`, `IsLyapunovStableOrigin`, `IsAsympStableOrigin`, `isAsympStableOrigin_iff_norm` |
| Section II-A, Theorem 1 & Eqs. (3a)–(3c) (lines 167–176): Lyapunov & asymptotic stability | `lyapunovStability_hasFDerivAt`, `asympStability_hasFDerivAt`, `lyapunovStability_of_contDiffOn`, `asympStability_of_contDiffOn` |
| Section II-A, Eqs. (4a)–(5b) (lines 184–198): ROA estimation & scaling | `roaSublevel`, `normalizedLyapunov`, `trueROA`, `roaEstimate_forwardInvariant_and_subset_trueROA`, `roaEstimate_normalized_unit_sublevel` |
| Section II-B, Definition 2 / Eq. (6) & Eqs. (7a)–(7b) (lines 205–223): SOS polynomials & SOS Lyapunov stability | `IsSOSPoly`, `sosSet`, `asympStability_of_poly_lyapunov`, `asympStability_of_quadraticModuleFin_lyapunov`, `asympStability_of_polySublevelLt_sos` |
| Section II-B, Definition 3 & Theorem 2 / Eqs. (8a)–(8b) (lines 226–243): quadratic modules & Putinar's Positivstellensatz | `quadraticModuleFin`, `putinarPositivstellensatz_compact_certificate`, `putinar_exists_sos_repr` |
| Section III, Eqs. (9a)–(12) (lines 248–296): interconnected decomposition, neighbors, initial SOS Lyapunov, level-set convergence | `subsysProj`, `assembleState`, `fullInterconnectedField`, `fullInterconnectedEval`, `neighborSet`, `HasNeighborScope`, `IsSubsysInitLyapunovSOS`, `isLocalAsympStable_of_isSubsysInitLyapunovSOS`, `tendsto_zero_iff_forall_tendsto_lyap` |
| Section IV, Eqs. (13a)–(13b) (lines 301–309): isolated product ROA `\mathcal{R}_A^0` | `isolatedProductROA`, `mem_isolatedProductROA_iff_roaSublevel`, `isCompact_isolatedProductROA` |
| Section IV-A, Lemma 1 / Eqs. (14a)–(14b), Footnote 5 & Appendix A (lines 322–334, 643–678): vector Lyapunov annular dissipation & asymptotic stability | `annularDomain`, `sublevelDomain`, `interconnected_bounded_and_converge_to_limit_sublevel`, `interconnected_asympStable_of_annular_neg`, `exists_forwardSol_in_sublevelDomain`, `interconnected_poly_asympStable_of_annular_neg`, `erratum3_pos_limit_not_lyapunov_stable_witness` |
| Section IV-A, Eqs. (15)–(17b) & Footnote 6 (lines 337–362): local Putinar SOS reduction & `0`-th step persistence | `condAsymptoticSOS`, `condAsymptoticSOSWithMargin`, `isArchimedean_localAnnularGens_of_subsys_certs`, `condAsymptoticSOSWithMargin_iff_of_isArchimedean`, `condAsymptoticSOS_step_feasible`, `exists_forall_condAsymptoticSOS_of_zero` |
| Section V, Eqs. (18)–(21) (lines 370–403): active set `\mathcal{U}^k`, local SOS control synthesis, closed-loop asymptotic stability | `controlActivationSet`, `mem_controlActivationSet_iff_neighbor`, `IsControlStrictFeasible`, `IsControlSOSFeasible`, `isControlSOSFeasible_of_strictInequality_of_sublevel_compact`, `IsControlledStepSOSFeasible`, `isControlledStepSOSFeasible_of_strict_of_isArchimedean`, `closedLoop_asymptotic_stability_of_annular_descent`, `existsUnique_globalODESol_closedLoopControlledField_tendsto_zero` |
| Section VI-A, Eqs. (22a)–(24) (lines 441–501): 9-oscillator Van der Pol model, isolated ROA, 7-subsystem partition, printed `S_2` dynamics | `vdpOscField`, `vdpFullEval`, `vdpOsc_isSubsysInitLyapunovSOS`, `vdpOsc_roaEstimate_unit_sublevel`, `vdpSubsysF`, `vdpSubsysG`, `vdpFullEval_eq_fullInterconnectedEval`, `hasNeighborScope_vdpPrintedNeighbors`, `vdpSubsysF_one_eq_vdpS2ExactF`, `vdpSubsysG_one_eq_vdpS2ExactG`, `vdpSubsysV_isSubsysInitLyapunovSOS` |
| Section VI-B, Eq. (25) & Table I (lines 504–548): 9-oscillator 7-subsystem Van der Pol network certifiably stable without control | `vdpStableNet_condAsymptoticSOSWithMargin`, `vdpStableNet_controlActivationSet_eq_empty`, `vdpStableNet_asympStable`, `vdpStableNet_exists_forwardSol_tendsto_zero`, `vdpStableNet_exists_fullEval_forwardSol_tendsto_zero`, `vdpStableNet_nontrivial_witness` |
| Section VI-C, Eqs. (26)–(27) & Tables II–III (lines 550–631): 9-oscillator 7-subsystem Van der Pol network certifiably stabilized by velocity feedback on `{S_1, S_2, S_5}` | `vdpPrintedCtrl`, `vdpCtrlNet_controlActivationSet`, `vdpCtrlNet_isControlStrictFeasible`, `vdpCtrlNet_isControlSOSFeasible`, `vdpCtrlNet_isControlledStepSOSFeasible`, `vdpCtrlNet_existsUnique_globalODESol_tendsto_zero` |
