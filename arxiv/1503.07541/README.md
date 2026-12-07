# Stability and Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods (`arXiv:1503.07541v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system, namespace `Papers.arxiv_1503_07541`) formalization of Soumya Kundu and Marian Anghel, *Stability and Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods* (`ecc_v8.tex`, `arXiv:1503.07541v1`).

## Formalization Notes

The notes below record formalization notes and statement discrepancies identified between the compiled preprint `ecc_v8.tex` (`arXiv:1503.07541v1`) and the Lean 4 formalization. Each item below is backed by an explicit counterexample and/or proved repair in [Errata.lean](Papers/arxiv_1503_07541/Errata.lean) and the main modules.

Routine typographical corrections (such as $\mathbb{R}^n$ vs $\mathbb{R}^m$ in the statement of Theorem 2, upper index $m$ vs $S$ in Eq. (16) and Eq. (18), writing $F_i + G_i$ / $\Sigma_{\bar{n}_i}$ in place of $F_i + H_i$ / $\Sigma_{\bar{m}_i}$ in Section V, and $\mathcal{D}_i^1$ in Appendix A) and standard standing assumptions (such as compactness of stage slices and stage sets, strict monotonicity of stage thresholds, and existence of sphere/compactness witnesses for Putinar's Positivstellensatz) are resolved directly in the main modules and are not listed separately below.

---

### 1. Nonzero stage-threshold limit in Lemma 1 (`ecc_v8.tex:428`)

- **Compiled source statement**: Lemma 1 considers strictly monotonically decreasing stage thresholds $\{\epsilon_i^k\}_{k \ge 0}$ satisfying $\dot{V}_i(z_i) < 0$ on every stage slice $\mathcal{D}_i^k$ (Eq. (17b)), concludes asymptotic stability on $\{z \in \mathbb{R}^m \mid \bigcap_{i=1}^S V_i(z_i) \le \epsilon_i^0\}$ when $\lim_{k \to +\infty} \epsilon_i^k = 0$ for all $i$, and adds: *"If the limit condition does not hold, we can only guarantee stability in the sense of Lyapunov [24], [25]."*
- **Note**: Even when every standing assumption of Lemma 1 holds (isolated subsystems locally asymptotically stable, strict monotonicity $\epsilon_i^{k+1} < \epsilon_i^k$ with positive limits $\epsilon_i^k \to \epsilon_i^* > 0$, compact stage slices and stage sets, and $\dot{V}_i < 0$ on $\mathcal{D}_i^k$ for all $i, k$), the slice condition imposes no constraint on the open residual region $\{z \mid \forall i,\, V_i(z_i) < \epsilon_i^*\}$. Consequently, the origin $z = 0$ can fail to be Lyapunov stable.
- **Counterexample ([`Errata.lean`](Papers/arxiv_1503_07541/Errata.lean))**: We construct a 2-subsystem polynomial ODE on $\mathbb{R}^2$ (`erratum1F`, `erratum1Fsub`, `erratum1Hpair`, `erratum1V`, `erratum1Eps`) with isolated stable dynamics $F_i(z_i) = -z_i$, interactions $H_{ij}(z_i, z_j) = 2 z_j (1 - 2 z_i^2)^2$ ($i \ne j$), $V_i(z_i) = z_i^2$, and thresholds $\epsilon_i^k = 1/2 + 1/(16 \cdot 2^k) \to 1/2$.
  - `erratum1_hypotheses` verifies all standing equilibrium, positive-definiteness, isolated stability, strict monotonicity, and compactness hypotheses.
  - `erratum1_slice_neg` proves strict decay $\dot{V}_i < 0$ on every slice $\mathcal{D}_i^k$.
  - `erratum1_instability_traj` shows that for every $\delta > 0$, trajectories starting within $\delta$ of $0$ exit the ball of radius $1/4$ in finite time, yielding `erratum1_not_lyapunovStable` (`¬ ODE.IsLyapunovStableOn (evalVec erratum1F) (daeManifold erratum1G) 0`).
- **Amended guarantee**: What holds unconditionally under Lemma 1 when $\epsilon_i^k \to \epsilon_i^*$ is **set asymptotic stability** toward the compact residual limit set $S^* = \{z \in \mathbb{R}^m \mid G(z) = 0 \text{ and } \forall i,\, V_i(z_i) \le \epsilon_i^*\}$ (`limitResidualSet`), proved in `setAsympStable_of_vectorLyapunov_tendsto_limit` ([VectorLyapunov.lean](Papers/arxiv_1503_07541/VectorLyapunov.lean)) and instantiated in `erratum1_repaired_setAsympStable`.

---

### 2. Non-openness of semi-algebraic domains and ROA containment in Theorem 1 (`ecc_v8.tex:217-222`, Eq. (2), and `ecc_v8.tex:239`, Eq. (4b))

- **Compiled source statement**: Theorem 1 begins: *"If there exists an open set $D \subset \mathbb{R}^m$, with $D$ a semi-algebraic domain defined by $D = \{z \in \mathbb{R}^m \mid \beta - p(z) \ge 0, G(z) = 0\}$, with $p(z)$ a positive definite polynomial and $\beta > 0$..."*. Eq. (4b) then defines $\gamma^{\max} := \arg\max_\gamma \{z \in D \mid V(z) \le \gamma\} \subseteq D$.
- **Discrepancies**:
  1. For any $m > 0$, positive-definite polynomial $p$ with $p(0) = 0$, $G(0) = 0$, and $\beta > 0$, the domain $D = \{z \in \mathbb{R}^m \mid \beta - p(z) \ge 0,\, G(z) = 0\}$ is closed and proper (since $0 \in D$ and $p$ grows unboundedly along nonzero rays), hence never open in connected $\mathbb{R}^m$ (indeed $D$ has empty interior whenever $G$ imposes nontrivial equality constraints).
  2. The condition $\{z \in D \mid V(z) \le \gamma\} \subseteq D$ in Eq. (4b) holds tautologically for every $\gamma \in \mathbb{R}$, so maximizing $\gamma$ subject to that condition does not bound the sublevel set inside $D$; forward invariance and attraction instead require that the constraint-manifold sublevel set $\{z \in \mathbb{R}^m \mid G(z) = 0,\, V(z) \le \gamma\}$ lie inside $D$.
- **Formal witness & repair ([`Errata.lean`](Papers/arxiv_1503_07541/Errata.lean), [`PolyDAE.lean`](Papers/arxiv_1503_07541/PolyDAE.lean))**:
  - `erratum2_semiAlgebraicDomain_not_open` proves `¬ IsOpen (semiAlgebraicDomain G p β)` universally for every $m > 0$, $G$ with $G(0) = 0$, positive-definite $p$ with $p(0) = 0$, and $\beta > 0$.
  - `erratum2_roa_tautology` records `{z ∈ semiAlgebraicDomain G p β | eval z V ≤ γ} ⊆ semiAlgebraicDomain G p β` for all $\gamma : \mathbb{R}$.
  - `asympStableOn_of_polyDAE_lyapunov`, `roaSet_isForwardInvariantOn`, `roaSet_tendsto_zero_of_isCompact`, and `sos_lyap_sound` replace openness of $D$ with $p(0) < \beta$, $G(0) = 0$, and $C^1$ regularity of $V$ on $D$, and require `roaSet G V γ ⊆ semiAlgebraicDomain G p β`.

---

### 3. Zero-margin SOS feasibility in Eq. (19) (`ecc_v8.tex:445-452`) and Eq. (22) (`ecc_v8.tex:512-517`)

- **Compiled source statements**:
  1. Section IV.A writes that Eq. (17a) ($\dot{V}_i < 0$ on $\mathcal{D}_i^k$) *"essentially translates into equivalent SOS feasibility conditions"* Eq. (19):
     $$-\nabla V_i^T (F_i + H_i) - \sigma_i^k (V_i - \epsilon_i^{k+1}) - \sum_{j \in \mathcal{N}_i} \sigma_{ij}^k (\epsilon_j^k - V_j) - \sum_{j \in \mathcal{N}_i} (\lambda_j^k)^T G_j \in \Sigma_{\bar{m}_i}.$$
  2. Section V similarly states that Eq. (21) ($\nabla V_i^T (F_i + H_i + U_i^k) < 0$ on the control boundary $\mathcal{I}_i^k$) produces the equivalent SOS condition Eq. (22):
     $$-\nabla V_i^T (F_i + H_i + U_i^k) - \rho_i^k (\epsilon_i^k - V_i) - \sum_{j \in \mathcal{N}_i \setminus \{i\}} \sigma_{ij}^k (\epsilon_j^k - V_j) - \sum_{j \in \mathcal{N}_i} (\lambda_j^k)^T G_j \in \Sigma_{\bar{m}_i}.$$
- **Note**: Without subtracting a strictly positive margin $\eta > 0$ (analogous to the $\phi_i$ terms in Eq. (8)), membership in the sum-of-squares cone $\Sigma_{\bar{m}_i}$ only certifies the non-strict inequality $\dot{V}_i \le 0$ on $\mathcal{D}_i^k$ (for Eq. (19)) or on $\mathcal{I}_i^k$ (for Eq. (22)), allowing $\dot{V}_i = 0$ on the slice or control boundary and even allowing nonzero equilibria inside the initial stage set $S^0$.
- **Counterexample & repairs ([`Errata.lean`](Papers/arxiv_1503_07541/Errata.lean), [`VectorLyapunov.lean`](Papers/arxiv_1503_07541/VectorLyapunov.lean), [`LocalControl.lean`](Papers/arxiv_1503_07541/LocalControl.lean))**: We construct a 2-subsystem polynomial ODE (`erratum3F`, `erratum3Fsub`, `erratum3Hpair`, `erratum3V`, `erratum3Eps` with $F_i(z_i) = -z_i$, $H_{ij}(z_i, z_j) = z_i z_j^2$, $V_i(z_i) = z_i^2$, $\epsilon_i^k = 2^{-k} \to 0$).
  - `erratum3_hypotheses` verifies all standing hypotheses.
  - `erratum3_sos_zero_margin` proves that zero-margin `stageSliceSOSSynth` (`η = 0`) holds for every subsystem $i$ and every stage $k$ (and via `controlBoundarySOSSynth_of_stageSliceSOSSynth`, zero-margin `controlBoundarySOSSynth` with `U = 0` and `η = 0` holds as well).
  - `erratum3_not_neg_on_slice` shows that $z_1 = (1, 1) \in S^0$ projects into the stage slice $\mathcal{D}_0^0$ (and lies on the control boundary $V_0(1) = \epsilon_0^0 = 1$) with $\dot{V}_0 = 0$, defining a constant global ODE solution failing to converge to $0$.
  - For Eq. (19), `stageSliceSOSSynth` subtracts `MvPolynomial.C η` with `0 < η`, yielding strict negativity (`stageSlice_neg_of_sos`) and Putinar completeness (`exists_sos_of_stageSlice_neg`); `erratum3_no_pos_margin_sos` confirms that no `η > 0` exists for `erratum3`.
  - For Eq. (22), `controlBoundarySOSSynth` likewise subtracts `MvPolynomial.C η` with `0 < η`, yielding strict negativity on $\mathcal{I}_i^k$ (`controlBoundary_neg_of_sos`) and the exact Putinar equivalence between `IsLocalControlOnBoundary` (Eq. (21)) and `∃ η > 0, controlBoundarySOSSynth ... η` (`isLocalControlOnBoundary_iff_exists_pos_sos`).

## Source & Attribution

- **Title**: *Stability and Control of Power Systems using Vector Lyapunov Functions and Sum-of-Squares Methods*
- **Author(s)**: Soumya Kundu, Marian Anghel
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1503.07541 (`arXiv:1503.07541v1`, submitted 2015-03-25); arXiv math.DS (2015)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All Lean 4 modules compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical Scope

This formalization covers the mathematical definitions, analytical theorems, algebraic-geometric SOS relaxations, distributed local control design, power-network ODE/DAE recasting, overlapping power-system decomposition, and formalization-note repairs of `ecc_v8.tex` (`arXiv:1503.07541v1`):

- **Section II (Polynomial DAEs, Lyapunov stability, ROA estimates, and SOS certification)**: polynomial vector fields and Lie derivatives, DAE constraint manifolds, repaired Lyapunov asymptotic stability on semi-algebraic domains, forward invariance and attraction of ROA sublevel sets, finite quadratic modules, Putinar's Positivstellensatz on `EuclideanSpace ℝ (Fin m)`, SOS Lyapunov soundness (Eq. (8)), and an explicit 2D nonlinear circle-damping witness (`circleDamping_sos_witness`).
- **Sections III–IV and Appendix A (Overlapping decompositions & vector Lyapunov stability)**: subsystem coordinate projections, neighbor sets $\mathcal{N}_i$ (Eq. (12)) and lifted neighbor dynamics, stage slices $\mathcal{D}_i^k$ (Eq. (17b)), stage sets $S^k$, global asymptotic stability (`asympStableOn_of_vectorLyapunov`, Lemma 1), repaired set asymptotic stability when stage limits are nonzero (`setAsympStable_of_vectorLyapunov_tendsto_limit`), distributed stage-slice SOS certificates (Eq. (19)) with Putinar completeness (`exists_sos_of_stageSlice_neg`), and an end-to-end 2-subsystem overlapping circle DAE witness (`overlapCircle_asympStableOn`).
- **Section V (Local control and stage-switched closed-loop stability)**: feedback perturbations, control boundaries $\mathcal{I}_i^k$, active control set $\mathcal{U}^k$, boundary SOS control synthesis (Eqs. (21)–(22)) with Putinar completeness (`isLocalControlOnBoundary_iff_exists_pos_sos`), Task 3 threshold continuity (`exists_next_epsilon_of_control`), constructive global existence (`exists_switched_closedLoop_sol`) and asymptotic stability (`switched_closedLoop_asympStable`) of stage-switched closed-loop trajectories, and an active-control overlapping circle witness (`overlapCircle_closedLoop_asympStable`).
- **Section VI (Structure-preserving power networks, polynomial recasting, and WSCC 9-bus model)**: full-node and relative-coordinate power-network ODEs (`PowerNetwork.relField`, Eqs. (23)–(27)), full-to-relative ODE projection (`full_ode_to_rel_ode`), exact trigonometric-to-polynomial recasting `recastMap` (Eqs. (28)–(29)), global forward DAE lifting and local `Real.arcsin` inverse (`recast_ode_to_dae`, `dae_to_rel_ode_local`, `asympStableOn_relField_of_recast`), generic $S = L + G - 1$ overlapping power-network splitting (`powerDecomp_exact_poly`, `powerDecomp_hdecomp`, `powerDecomp_nbrSet_subset`), and an explicit valid nonzero-conductance 9-bus instantiation matching the 3-generator 6-load topology (`wscc9BusNetwork`, `wscc9Bus_isEquilibrium`, `wscc9Bus_hdecomp`, `wscc9Bus_sub7_nbrSet_eq`) together with the local generator-2 feedback controller Eq. (30) (`wscc9Bus_U70`, `wscc9Bus_U70_eval_recastMap`, `wscc9Bus_U70_tangent_full`, `wscc9BusFullCtrl7_hdecomp`; noting Fig. 1's caption prints `"node 3"` while listing `{...,1}` and Eq. (30) relative to generator 1).

### Omitted Numerical Computations

The preprint computes numerical semidefinite-programming (SOSTOOLS/SeDuMi) solutions and time-domain simulations (bisection searches for $\gamma^{\max}$ and $\epsilon_i^{k+1}$, the expanding-interior ROA iteration in Section III, and the WSCC 9-bus quadratic subsystem Lyapunov functions $V_i$, fault simulations, and Table I / Figs. 1–4 in Section VI). Because `ecc_v8.tex` omits the external figure files (`net6.pdf`, `.eps`), numerical Y-bus, inertia, load/generation tables, and numerical $V_i$ matrices, those numerical SDP solver runs and simulations are not replicated in Lean. Instead, SOS feasibility, active local control, and closed-loop stabilization are verified symbolically on explicit 2-subsystem nonlinear circle DAE witnesses (`circleDamping_sos_witness`, `overlapCircle_asympStableOn`, `overlapCircle_closedLoop_asympStable`), while `wscc9BusNetwork` and `wscc9BusEqAngles` construct an explicit valid nonzero-conductance 9-bus instantiation matching the 3-generator 6-load ring topology, $D_{6+r} = 5 M_r$, $D_i \in [1, 2]$, and exact equilibrium alongside its overlapping decomposition, neighbor sparsity, and the exact trigonometric/polynomial control law Eq. (30).

## Module Overview

All modules live under `namespace Papers.arxiv_1503_07541`:

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [PolyDAE.lean](Papers/arxiv_1503_07541/PolyDAE.lean) | Section II (Theorem 1, Theorem 2, Eqs. (1)–(8)) | `evalVec`, `polyLieDeriv`, `daeManifold`, `semiAlgebraicDomain`, `asympStableOn_of_polyDAE_lyapunov`, `roaSet_isForwardInvariantOn`, `putinar_compact_witness_euclidean`, `sos_lyap_sound`, `circleDamping_sos_witness` |
| [VectorLyapunov.lean](Papers/arxiv_1503_07541/VectorLyapunov.lean) | Sections III–IV & App. A (Lemma 1, Eqs. (9)–(20)) | `subProj`, `nbrSet`, `nbrDotV`, `stageSlice`, `stageSet`, `asympStableOn_of_vectorLyapunov`, `setAsympStable_of_vectorLyapunov_tendsto_limit`, `stageSliceSOSSynth`, `exists_sos_of_stageSlice_neg`, `overlapCircle_asympStableOn` |
| [LocalControl.lean](Papers/arxiv_1503_07541/LocalControl.lean) | Section V (Eqs. (21)–(22), Tasks 1–3) | `addFeedbackPoly`, `controlBoundary`, `activeControlSet`, `IsLocalControlOnBoundary`, `controlBoundarySOSSynth`, `isLocalControlOnBoundary_iff_exists_pos_sos`, `exists_next_epsilon_of_control`, `switched_closedLoop_asympStable`, `exists_switched_closedLoop_sol`, `overlapCircle_closedLoop_asympStable` |
| [PowerNetwork.lean](Papers/arxiv_1503_07541/PowerNetwork.lean) | Section VI.A (Eqs. (23)–(27)) | `PowerNetwork`, `IsValidParams`, `HasUniformDamping`, `electricalPower`, `IsEquilibrium`, `fullField`, `projectRelCoords`, `relField`, `full_ode_to_rel_ode`, `locallyLipschitzOn_relField` |
| [PolynomialRecast.lean](Papers/arxiv_1503_07541/PolynomialRecast.lean) | Sections VI.B–C (Eqs. (28)–(29)) | `recastMap`, `recastConstraints`, `recastField`, `recast_ode_to_dae`, `localAngleLift`, `dae_to_rel_ode_local`, `asympStableOn_relField_of_recast`, `wscc9BusNetwork`, `wscc9Bus_isEquilibrium` |
| [PowerDecomp.lean](Papers/arxiv_1503_07541/PowerDecomp.lean) | Sections III & VI.C–D (Eqs. (9), (12), (30)) | `powerDecompIdx`, `powerDecompFsub`, `powerDecompGsub`, `powerDecompHpair`, `powerDecomp_exact_poly`, `powerDecomp_hdecomp`, `powerDecomp_nbrSet_subset`, `wscc9Bus_hdecomp`, `wscc9Bus_sub7_nbrSet_eq`, `wscc9Bus_U70`, `wscc9BusFullCtrl7_hdecomp` |
| [Errata.lean](Papers/arxiv_1503_07541/Errata.lean) | Discrepancies in Lemma 1, Theorem 1, Eq. (4b), Eq. (19) | `erratum1_not_lyapunovStable`, `erratum1_repaired_setAsympStable`, `erratum2_semiAlgebraicDomain_not_open`, `erratum2_roa_tautology`, `erratum3_sos_zero_margin`, `erratum3_not_neg_on_slice`, `erratum3_no_pos_margin_sos` |
