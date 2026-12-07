module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "A
   Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
   Lyapunov Functions", arXiv:1501.05266v2, https://arxiv.org/abs/1501.05266v2. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_05266.VanDerPolSubsystems

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Controlled Nine-Oscillator Van der Pol Network and Sharpness Counterexamples

Establishes Archimedean Putinar sufficiency for `IsControlledStepSOSFeasible`, formalizes the
decentralized-control certification of the eighteen-dimensional nine-oscillator seven-subsystem
Van der Pol network where velocity-only linear feedback activates solely on `{0, 1, 4}`
(`{S_1, S_2, S_5}`), and certifies the initial-Lyapunov and non-strict sum-of-squares
counterexample witnesses (`arXiv:1501.05266v2`, `acc_v7.tex`, Sections III–VI).

## Main declarations

* **Putinar sufficiency**: `isControlledStepSOSFeasible_of_strict_of_isArchimedean`.
* **Controlled 9-oscillator 7-subsystem Van der Pol network**: `vdpCtrlMu`, `vdpCtrlMu_def`,
  `vdpCtrlZeta`, `vdpCtrlZeta_def`, `vdpCtrlZeta_apply`, `vdpCtrlEps`, `vdpCtrlEps_def`,
  `vdpCtrlEps_apply`, `vdpCtrlEps_strictAnti`, `vdpCtrlEps_tendsto_zero`, `vdpCtrlNetK`,
  `vdpCtrlNetK_def`, `vdpCtrlNetK_zero`, `vdpCtrlNetK_one`, `vdpCtrlNetK_four`,
  `vdpCtrlNet_neighborScope_and_initSOS`, `vdpCtrlNet_pos_eq_zero`,
  `vdpCtrlNet_controlActivationSet`, `vdpCtrlNet_effectiveFeedback_eq`,
  `vdpCtrlNet_isControlStrictFeasible`, `vdpCtrlNet_isControlSOSFeasible`,
  `vdpCtrlNet_isControlledStepSOSFeasible`, `vdpCtrlNet_existsUnique_globalODESol_tendsto_zero`.
* **Sharpness & formalization-note witnesses**: `erratum1_subsysInitLyapunovSOS`,
  `erratum2_nonstrict_sos_not_asymp_stable_witness`.

## Source correspondence

Corresponds to `acc_v7.tex`, Section V (Eq. (20), lines 370–408),
Section VI-C (*Example: Certifiably Stable under Control*, Eqs. (26)–(27), Tables II–III, lines
550–631), Section III (Eqs. (11a)–(12)), and Section IV-A (Lemma 1, Eq. (16)).

## Formalization Notes

* `erratum1_subsysInitLyapunovSOS`: certifies that the noncompact polynomial counterexample of
  `erratum1_noncompact_polynomial_counterexample` satisfies `IsSubsysInitLyapunovSOS`.
* `erratum2_nonstrict_sos_not_asymp_stable_witness`: certifies that non-strict SOS identities
  (`condAsymptoticSOS`, `IsControlSOSFeasible`, `IsControlledStepSOSFeasible`) without a strict
  dissipation margin admit nonzero equilibrium trajectories in `sublevelDomain`.
-/

public section

open AddSubmonoid (quadraticModuleClosure isQuadraticModule_quadraticModuleClosure
  subset_quadraticModuleClosure)
open Filter Metric Set Topology
open MvPolynomial (C X eval eval_C eval_X eval_rename pderiv rename rename_C rename_X
  basicClosedSet mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule)

namespace Papers.arxiv_1501_05266

/-! ### 1. Archimedean Putinar Sufficiency for Controlled Step SOS Feasibility -/

section ControlledStepPutinar

variable {m : ℕ} {n : Fin m → ℕ}

private lemma restrictToLocal_eq_ctrlProjNeighbor (N : Fin m → Finset (Fin m)) (i : Fin m) :
    restrictToLocal (n := n) N i = ctrlProjNeighbor (n := n) N i := by
  classical
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun v ↦ ?_
  · change MvPolynomial.eval₂Hom C _ (C r) = MvPolynomial.eval₂Hom C _ (C r)
    rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
  · change MvPolynomial.eval₂Hom C _ (X v) = MvPolynomial.eval₂Hom C _ (X v)
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    by_cases hv : v.1 ∈ N i <;> simp [hv]

private lemma neighborEmbed_localSubsysPoly (N : Fin m → Finset (Fin m)) (i j : Fin m)
    (hj : j ∈ N i) (p : MvPolynomial (Fin (n j)) ℝ) :
    neighborEmbed N i (localSubsysPoly N i j hj p) = ctrlEmbedSubsys j p := by
  rw [neighborEmbed_def, ctrlEmbedSubsys_def]
  change rename (fun v : LocalVars n N i ↦ (⟨v.1.1, v.2⟩ : Σ l, Fin (n l)))
      (rename (fun r : Fin (n j) ↦ (⟨⟨j, hj⟩, r⟩ : LocalVars n N i)) p) =
    rename (fun r : Fin (n j) ↦ (⟨j, r⟩ : Σ l, Fin (n l))) p
  rw [MvPolynomial.rename_rename]; rfl

/-- **Putinar Positivstellensatz sufficiency for `IsControlledStepSOSFeasible`**: when `g` has
neighbor scope `N`, each `{C (ε j k) - V j}` is Archimedean, and `ctrlLieDeriv` under
`effectiveFeedback` is strictly negative on `{ε i (k + 1) ≤ V_i, ∀ j, V_j ≤ ε j k}`, the local
neighborhood SOS decomposition `IsControlledStepSOSFeasible` holds. -/
theorem isControlledStepSOSFeasible_of_strict_of_isArchimedean
    {V : ∀ i, MvPolynomial (Fin (n i)) ℝ} {f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ}
    {g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ} {N : Fin m → Finset (Fin m)}
    {ε : Fin m → ℕ → ℝ} {k : ℕ} {F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ} {i : Fin m}
    (hN : HasNeighborScope g N) (hi : i ∈ N i) (hV0 : ∀ j, eval (0 : Fin (n j) → ℝ) (V j) = 0)
    (hε_nonneg : ∀ j, 0 ≤ ε j k) (hArch : ∀ j : {j : Fin m // j ∈ N i},
      (quadraticModuleClosure {C (ε j.1 k) - V j.1}).IsArchimedeanQuadraticModule)
    (hstrict : ∀ x : EuclideanSpace ℝ (Σ j, Fin (n j)),
      ε i (k + 1) ≤ eval (ctrlSubsys i x : Fin (n i) → ℝ) (V i) →
      (∀ j, eval (ctrlSubsys j x : Fin (n j) → ℝ) (V j) ≤ ε j k) →
      eval (x : (Σ j, Fin (n j)) → ℝ)
        (ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i) < 0) :
    IsControlledStepSOSFeasible V f g N ε k F i := by
  classical
  let f' : ∀ j, Fin (n j) → MvPolynomial (Fin (n j)) ℝ :=
    fun j r ↦ f j r + effectiveFeedback V f g N ε F k j r
  have hlie_eq : subsysLieDeriv V f' g i =
      ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i := by
    rw [subsysLieDeriv_def, ctrlLieDeriv_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ctrlEmbedSubsys_def]
    change rename (Sigma.mk i) (pderiv r (V i)) *
        (rename (Sigma.mk i) (f i r + effectiveFeedback V f g N ε F k i r) + g i r) =
      rename (Sigma.mk i) (pderiv r (V i)) * (rename (Sigma.mk i) (f i r) + g i r +
        rename (Sigma.mk i) (effectiveFeedback V f g N ε F k i r))
    rw [map_add]; ring
  obtain ⟨σ₀, σ_loc, hσ₀, hσ_loc, hs₀⟩ := condAsymptoticSOS_of_forall_neg_of_isArchimedean
    (V := V) (f := f') (g := g) hN hi hV0 hε_nonneg
    (isArchimedean_localAnnularGens_of_subsys_certs N hi (ε i (k + 1)) (fun j ↦ ε j k) hArch)
    fun x hlo hhi ↦ hlie_eq ▸ hstrict x (by simpa only [ctrlSubsys_eq_subsysProj] using hlo)
      fun j ↦ by simpa only [ctrlSubsys_eq_subsysProj] using hhi j
  let s₀ : MvPolynomial (CtrlNeighborVar n N i) ℝ := -localSubsysLieDeriv V f' g N i -
    σ₀ * (localSubsysPoly N i i hi (V i) - C (ε i (k + 1))) -
    ∑ j : {j : Fin m // j ∈ N i}, σ_loc j * (C (ε j.1 k) - localSubsysPoly N i j.1 j.2 (V j.1))
  let σ : Fin m → MvPolynomial (CtrlNeighborVar n N i) ℝ :=
    fun j ↦ if hj : j ∈ N i then σ_loc ⟨j, hj⟩ else 0
  refine isControlledStepSOSFeasible_iff.mpr ⟨σ₀, σ, s₀, hσ₀, hs₀,
    fun j hj ↦ by simp only [σ, hj, ↓reduceDIte]; exact hσ_loc ⟨j, hj⟩, ?_⟩
  have hC_emb (r : ℝ) : neighborEmbed (n := n) N i (C r) = C r := by
    rw [neighborEmbed_def]; exact rename_C _ r
  have hloc_lie : neighborEmbed N i (localSubsysLieDeriv V f' g N i) =
      ctrlLieDeriv V f g (effectiveFeedback V f g N ε F k) i := by
    change neighborEmbed N i (restrictToLocal N i (subsysLieDeriv V f' g i)) = _
    rw [restrictToLocal_eq_ctrlProjNeighbor, hlie_eq]
    exact neighborEmbed_ctrlProjNeighbor_ctrlLieDeriv hi (hasNeighborScope_iff.mp hN i).2
  simp only [s₀, map_sub, map_neg, map_mul, map_sum, hloc_lie, hC_emb,
    neighborEmbed_localSubsysPoly]
  congr 1
  change ∑ j ∈ (N i).attach,
      neighborEmbed N i (σ_loc j) * (C (ε j.1 k) - ctrlEmbedSubsys j.1 (V j.1)) =
    ∑ j ∈ N i, neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j))
  rw [← Finset.sum_attach (N i) (fun j ↦
    neighborEmbed N i (σ j) * (C (ε j k) - ctrlEmbedSubsys j (V j)))]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [σ, j.2, ↓reduceDIte]

end ControlledStepPutinar

/-! ### 2. Controlled Eighteen-Dimensional Nine-Oscillator Seven-Subsystem Van der Pol Network -/

section ControlledVanDerPolNetwork

private lemma fin7_cases :
    ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
private lemma fin9_cases : ∀ j : Fin 9,
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by decide
private lemma fin2_cases : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
private lemma fin4_cases : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide

/-- Damping parameters `μ : Fin 9 → ℝ` for the controlled nine-oscillator Van der Pol network,
with weak damping `-1 / 20` on oscillators `0, 1, 6` and damping `-1` on `2, 3, 4, 5, 7, 8`. -/
noncomputable def vdpCtrlMu : Fin 9 → ℝ
  | 0 => -1 / 20 | 1 => -1 / 20 | 6 => -1 / 20 | _ => -1

/-- Definitional formula for `vdpCtrlMu`. -/
theorem vdpCtrlMu_def : vdpCtrlMu = fun j : Fin 9 ↦ match j with
    | 0 => -1 / 20 | 1 => -1 / 20 | 6 => -1 / 20 | _ => -1 := by rfl

/-- Asymmetric velocity-coupling matrix `ζ : Matrix (Fin 9) (Fin 9) ℝ` in `(-0.2, 0.2)`
respecting `vdpPrintedNeighbors`, with strong couplings `1 / 6` on `(0, 8), (1, 3), (6, 7)` and
weak asymmetric couplings `±1 / 5000` on remaining printed edges. -/
noncomputable def vdpCtrlZeta : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun j k ↦
  if (j, k) = (0, 8) ∨ (j, k) = (1, 3) ∨ (j, k) = (6, 7) then 1 / 6
  else if (j, k) = (1, 2) ∨ (j, k) = (3, 1) ∨ (j, k) = (4, 5) ∨ (j, k) = (7, 1) then 1 / 5000
  else if (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (8, 0) then -1 / 5000
  else 0

/-- Definitional formula for `vdpCtrlZeta`. -/
theorem vdpCtrlZeta_def : vdpCtrlZeta = Matrix.of fun (j k : Fin 9) ↦
    if (j, k) = (0, 8) ∨ (j, k) = (1, 3) ∨ (j, k) = (6, 7) then 1 / 6
    else if (j, k) = (1, 2) ∨ (j, k) = (3, 1) ∨ (j, k) = (4, 5) ∨ (j, k) = (7, 1) then 1 / 5000
    else if (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (8, 0) then -1 / 5000
    else 0 := by rfl

/-- Entrywise evaluation of `vdpCtrlZeta`. -/
@[simp, grind =]
theorem vdpCtrlZeta_apply (j k : Fin 9) : vdpCtrlZeta j k =
    if (j, k) = (0, 8) ∨ (j, k) = (1, 3) ∨ (j, k) = (6, 7) then 1 / 6
    else if (j, k) = (1, 2) ∨ (j, k) = (3, 1) ∨ (j, k) = (4, 5) ∨ (j, k) = (7, 1) then 1 / 5000
    else if (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (8, 0) then -1 / 5000
    else 0 := by rfl

/-- Geometric sublevel schedule `ε_i^k = (1 / 8) / 2^k` for the controlled Van der Pol network. -/
noncomputable def vdpCtrlEps : Fin 7 → ℕ → ℝ := fun _ k ↦ (1 / 8 : ℝ) / (2 ^ k : ℝ)

/-- Definitional formula for `vdpCtrlEps`. -/
theorem vdpCtrlEps_def : vdpCtrlEps = fun (_ : Fin 7) (k : ℕ) ↦ (1 / 8 : ℝ) / (2 ^ k : ℝ) := by
  rfl

/-- Evaluation of `vdpCtrlEps`. -/
@[simp, grind =]
theorem vdpCtrlEps_apply (i : Fin 7) (k : ℕ) : vdpCtrlEps i k = (1 / 8 : ℝ) / (2 ^ k : ℝ) := by
  rfl

/-- Every subsystem threshold sequence `vdpCtrlEps i` is strictly decreasing. -/
theorem vdpCtrlEps_strictAnti (i : Fin 7) : StrictAnti (vdpCtrlEps i) := fun _ _ hab ↦ by
  rw [vdpCtrlEps_apply, vdpCtrlEps_apply]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (pow_lt_pow_right₀ (by norm_num) hab)

/-- Every subsystem threshold sequence `vdpCtrlEps i` converges to `0` as `k → ∞`. -/
theorem vdpCtrlEps_tendsto_zero (i : Fin 7) : Tendsto (vdpCtrlEps i) atTop (𝓝 0) := by
  have heq : vdpCtrlEps i = fun k : ℕ ↦ (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ k) := by
    funext k; rw [vdpCtrlEps_apply, one_div_pow]; ring
  rw [heq, show (0 : ℝ) = (1 / 8 : ℝ) * 0 by norm_num]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 8 : ℝ)

/-- Velocity-only decentralized linear state-feedback controller family `vdpCtrlNetK`, active
solely on subsystems `S_1, S_2, S_5` (`{0, 1, 4}`) and zero on `{2, 3, 5, 6}` as well as on all
oscillator position coordinates. -/
noncomputable def vdpCtrlNetK :
    ∀ i : Fin 7, Fin (vdpNDim i) → MvPolynomial (Fin (vdpNDim i)) ℝ
  | 0 => ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1]
  | 1 => ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1,
      0, -C (200 * ((1 : ℝ) / 5)) * X 2 - C 200 * X 3]
  | 4 => ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1]
  | _ => 0

/-- Definitional formula for `vdpCtrlNetK`. -/
theorem vdpCtrlNetK_def : vdpCtrlNetK = fun i : Fin 7 ↦ match i with
    | 0 => ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1]
    | 1 => ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1,
        0, -C (200 * ((1 : ℝ) / 5)) * X 2 - C 200 * X 3]
    | 4 => ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1]
    | _ => 0 := by rfl

/-- Value of `vdpCtrlNetK` on subsystem `S_1` (index `0`). -/
@[simp, grind =]
theorem vdpCtrlNetK_zero : vdpCtrlNetK 0 =
    ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1] := by rfl

/-- Value of `vdpCtrlNetK` on subsystem `S_2` (index `1`). -/
@[simp, grind =]
theorem vdpCtrlNetK_one : vdpCtrlNetK 1 =
    ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1,
      0, -C (200 * ((1 : ℝ) / 5)) * X 2 - C 200 * X 3] := by rfl

/-- Value of `vdpCtrlNetK` on subsystem `S_5` (index `4`). -/
@[simp, grind =]
theorem vdpCtrlNetK_four : vdpCtrlNetK 4 =
    ![0, -C (200 * ((1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2))) * X 0 - C 200 * X 1] := by rfl

private lemma vdpCtrlZeta_support_of_notMem : ∀ (j k : Fin 9),
    vdpSubsysOf k ∉ vdpPrintedNeighbors (vdpSubsysOf j) →
    ¬((j, k) = (0, 8) ∨ (j, k) = (1, 3) ∨ (j, k) = (6, 7)) ∧
      ¬((j, k) = (1, 2) ∨ (j, k) = (3, 1) ∨ (j, k) = (4, 5) ∨ (j, k) = (7, 1)) ∧
      ¬((j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (8, 0)) := by decide

private lemma vdpCtrlZeta_eq_zero_of_notMem {j k : Fin 9}
    (h : vdpSubsysOf k ∉ vdpPrintedNeighbors (vdpSubsysOf j)) : vdpCtrlZeta j k = 0 := by
  have hs := vdpCtrlZeta_support_of_notMem j k h
  rw [vdpCtrlZeta_apply]; simp only [hs.1, hs.2.1, hs.2.2, ↓reduceIte]

private lemma vdpCtrlMu_mem_Ioo (j : Fin 9) : vdpCtrlMu j ∈ Ioo (-2 : ℝ) 0 := by
  rcases fin9_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [vdpCtrlMu_def]; norm_num)

/-- **Printed neighbor scope and initial isolated SOS Lyapunov certification** for all seven
subsystems of the controlled Van der Pol network `(vdpCtrlMu, vdpCtrlZeta)`. -/
theorem vdpCtrlNet_neighborScope_and_initSOS :
    HasNeighborScope (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors ∧
      ∀ i : Fin 7, IsSubsysInitLyapunovSOS (vdpSubsysV vdpCtrlMu i)
        (vdpSubsysF vdpCtrlMu vdpCtrlZeta i) (C (3 / 8 : ℝ) * ∑ r : Fin (vdpNDim i), X r ^ 2)
        (vdpSubsysPhi2 vdpCtrlMu i) (∑ r : Fin (vdpNDim i), X r ^ 2) (1 / 2) := by
  refine ⟨hasNeighborScope_vdpPrintedNeighbors fun _ _ ↦ vdpCtrlZeta_eq_zero_of_notMem,
    fun i ↦ vdpSubsysV_isSubsysInitLyapunovSOS vdpCtrlMu_mem_Ioo ?_ ?_ ?_ ?_ i⟩ <;>
    (rw [vdpCtrlZeta_apply, vdpCtrlMu_def]; norm_num)

/-- **Equilibrium, support, and velocity-only actuation properties** of `vdpCtrlNetK`. -/
theorem vdpCtrlNet_pos_eq_zero :
    (∀ (i : Fin 7) (r : Fin (vdpNDim i)), eval (0 : Fin (vdpNDim i) → ℝ) (vdpCtrlNetK i r) = 0) ∧
    (∀ i : Fin 7, i ∉ ({0, 1, 4} : Set (Fin 7)) → vdpCtrlNetK i = 0) ∧
    (∀ (i : Fin 7) (r : Fin (vdpNDim i)), (vdpIdxToOsc ⟨i, r⟩).2 = 0 → vdpCtrlNetK i r = 0) := by
  refine ⟨fun i r ↦ ?_, fun i hi ↦ ?_, fun i r hpos ↦ ?_⟩
  · rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by rcases fin2_cases r with rfl | rfl <;> simp [vdpCtrlNetK_zero],
      by rcases fin4_cases r with rfl | rfl | rfl | rfl <;> simp [vdpCtrlNetK_one],
      map_zero _, map_zero _,
      by rcases fin2_cases r with rfl | rfl <;> simp [vdpCtrlNetK_four], map_zero _, map_zero _]
  · rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [False.elim (hi (by simp)), False.elim (hi (by simp)), rfl, rfl,
      False.elim (hi (by simp)), rfl, rfl]
  · rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases fin2_cases r with rfl | rfl; exacts [rfl, absurd hpos (by decide)]
    · rcases fin4_cases r with rfl | rfl | rfl | rfl
      exacts [rfl, absurd hpos (by decide), rfl, absurd hpos (by decide)]
    · rfl
    · rfl
    · rcases fin2_cases r with rfl | rfl; exacts [rfl, absurd hpos (by decide)]
    · rfl
    · rfl

private lemma vdpOscPair_symm (y : Fin 9 × Fin 2 → ℝ) (j : Fin 9) :
    vdpOscPair (vdpStateEquiv.symm (WithLp.toLp 2 y)) j = fun c ↦ y (j, c) := by
  ext c
  have hinv : vdpIdxToOsc (vdpOscToIdx (j, c)) = (j, c) := vdpIdxEquiv.right_inv (j, c)
  rw [vdpOscPair_apply, vdpStateEquiv_symm_apply, hinv]

private lemma osc_sq_le_of_neighbor_sublevels {i : Fin 7}
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpCtrlMu l) ≤ 1 / 8)
    {m : Fin 9} (hm : vdpSubsysOf m ∈ vdpPrintedNeighbors i) :
    vdpOscPair x m 0 ^ 2 + vdpOscPair x m 1 ^ 2 ≤ 1 / 3 := by
  have hlow := vdpSubsysV_lower_bound vdpCtrlMu (vdpSubsysOf m)
    (subsysProj vdpNDim (vdpSubsysOf m) x)
  have hsum := sum_sq_subsysProj_eq_sum_osc (vdpSubsysOf m) x
  have hterm : vdpOscPair x m 0 ^ 2 + vdpOscPair x m 1 ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = vdpSubsysOf m),
        (vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2) :=
    Finset.single_le_sum (f := fun j : Fin 9 ↦ vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2)
      (fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩)
  linarith [hnb (vdpSubsysOf m) hm]

private lemma osc_vel_abs_le_one_of_neighbor {i : Fin 7}
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpCtrlMu l) ≤ 1 / 8)
    {m : Fin 9} (hm : vdpSubsysOf m ∈ vdpPrintedNeighbors i) : |vdpOscPair x m 1| ≤ 1 := by
  have hsq := osc_sq_le_of_neighbor_sublevels hnb hm
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (vdpOscPair x m 0), sq_nonneg (vdpOscPair x m 1 + 1)],
    by nlinarith [sq_nonneg (vdpOscPair x m 0), sq_nonneg (vdpOscPair x m 1 - 1)]⟩

private lemma vdpCtrlZeta_abs_le_weak {j : Fin 9} (hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 6) (m : Fin 9) :
    |vdpCtrlZeta j m| ≤ 1 / 5000 := by
  have hno : ¬((j, m) = (0, 8) ∨ (j, m) = (1, 3) ∨ (j, m) = (6, 7)) := by
    rintro (h | h | h)
    exacts [hj.1 (congrArg Prod.fst h), hj.2.1 (congrArg Prod.fst h),
      hj.2.2 (congrArg Prod.fst h)]
  rw [vdpCtrlZeta_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hno h)]; split_ifs <;> norm_num

private lemma vdpCtrlZeta_abs_le_one_sixth (j m : Fin 9) : |vdpCtrlZeta j m| ≤ 1 / 6 := by
  rw [vdpCtrlZeta_apply]; split_ifs <;> norm_num

private lemma card_erase_fin9 : ∀ j : Fin 9, (Finset.univ.erase j : Finset (Fin 9)).card = 8 := by
  decide

private lemma coupling_sum_abs_le {i : Fin 7} {j : Fin 9} (hji : vdpSubsysOf j = i)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ m : Fin 9, |vdpCtrlZeta j m| ≤ B)
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpCtrlMu l) ≤ 1 / 8) :
    |∑ m ∈ Finset.univ.erase j, vdpCtrlZeta j m * vdpOscPair x m 1| ≤ 8 * B := by
  calc |∑ m ∈ Finset.univ.erase j, vdpCtrlZeta j m * vdpOscPair x m 1|
      ≤ ∑ m ∈ Finset.univ.erase j, |vdpCtrlZeta j m * vdpOscPair x m 1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.univ.erase j, B := Finset.sum_le_sum fun m _ ↦ by
        by_cases hm : vdpSubsysOf m ∈ vdpPrintedNeighbors i
        · rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (hB m)
            (osc_vel_abs_le_one_of_neighbor hnb hm) (abs_nonneg _) hB_nn
        · rw [vdpCtrlZeta_eq_zero_of_notMem (by rwa [hji]), zero_mul, abs_zero]; exact hB_nn
    _ = 8 * B := by rw [Finset.sum_const, card_erase_fin9 j, nsmul_eq_mul]; norm_num

private lemma inactive_osc_props : ∀ (i : Fin 7) (j : Fin 9),
    (i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6) → vdpSubsysOf j = i → j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 6 := by decide

private lemma uncontrolledLieDeriv_neg_of_inactive {i : Fin 7}
    (hi : i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6)
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hpos : 0 < eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpCtrlMu i))
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpCtrlMu l) ≤ 1 / 8) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
      (uncontrolledLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
        (vdpSubsysG vdpCtrlZeta) i) < 0 := by
  rw [← ctrlLieDeriv_zero_eq_uncontrolledLieDeriv, eval_ctrlLieDeriv_vdpSubsys]
  simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i),
      eval (vdpOscPair x j)
        (polyLieDeriv (vdpIsoLyap (vdpCtrlMu j)) (vdpOscField (vdpCtrlMu j))) +
        (vdpOscPair x j 1 + (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) * vdpOscPair x j 0) *
          (vdpOscPair x j 0 * ∑ k ∈ Finset.univ.erase j, vdpCtrlZeta j k * vdpOscPair x k 1) ≤
      -(242 / 5000 : ℝ) * (vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2) := by
    intro j hj
    have hsub : vdpSubsysOf j = i := (Finset.mem_filter.mp hj).2
    have hj_ne := inactive_osc_props i j hi hsub
    have hμj : vdpCtrlMu j = -1 := by
      rcases fin9_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl hj_ne.1 | exact absurd rfl hj_ne.2.1 |
        exact absurd rfl hj_ne.2.2 | rfl
    have hsq_le : vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2 ≤ 1 / 2 := by
      have hm_in : vdpSubsysOf j ∈ vdpPrintedNeighbors i := by
        rw [hsub]; exact vdpPrintedNeighbors_self i
      linarith [osc_sq_le_of_neighbor_sublevels hnb hm_in]
    have hiso := vdpIsoLyap_lieDeriv_le_neg_quad
      (by rw [hμj]; norm_num : vdpCtrlMu j ∈ Ioo (-2 : ℝ) 0) hsq_le
    rw [hμj] at hiso ⊢
    have hS := coupling_sum_abs_le hsub (by norm_num) (vdpCtrlZeta_abs_le_weak hj_ne) hnb
    set z0 := vdpOscPair x j 0; set z1 := vdpOscPair x j 1
    set S := ∑ k ∈ Finset.univ.erase j, vdpCtrlZeta j k * vdpOscPair x k 1
    have hquad_abs : |(z1 + (- -1) / (4 + (- -1) ^ 2) * z0) * z0| ≤ z0 ^ 2 + z1 ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (z1 + (1 / 2 : ℝ) * z0), sq_nonneg z0],
        by nlinarith [sq_nonneg (z1 - (1 / 2 : ℝ) * z0), sq_nonneg z0]⟩
    have hcpl : (z1 + (- -1) / (4 + (- -1) ^ 2) * z0) * (z0 * S) ≤
        (z0 ^ 2 + z1 ^ 2) * (8 * (1 / 5000 : ℝ)) := by
      calc (z1 + (- -1) / (4 + (- -1) ^ 2) * z0) * (z0 * S)
          ≤ |(z1 + (- -1) / (4 + (- -1) ^ 2) * z0) * z0| * |S| := by
            rw [← mul_assoc, ← abs_mul]; exact le_abs_self _
        _ ≤ (z0 ^ 2 + z1 ^ 2) * (8 * (1 / 5000 : ℝ)) :=
            mul_le_mul hquad_abs hS (abs_nonneg _) (by positivity)
    linarith
  have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq ((Finset.mul_sum _ _ _).symm.trans
    (congrArg (-(242 / 5000 : ℝ) * ·) (sum_sq_subsysProj_eq_sum_osc i x).symm))
  linarith [vdpSubsysV_upper_bound vdpCtrlMu i (subsysProj vdpNDim i x)]

private lemma active_witness_mem {i l_nb : Fin 7} {j_act j_nb : Fin 9}
    (hsub_act : vdpSubsysOf j_act = i) (hsub_nb : vdpSubsysOf j_nb = l_nb) (hl_ne : l_nb ≠ i)
    (hl_nb : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = l_nb) = {j_nb})
    (hμ_act : vdpCtrlMu j_act = -1 / 20) (hζ_edge : vdpCtrlZeta j_act j_nb = 1 / 6) :
    i ∈ controlActivationSet (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0 := by
  have hj_nb_ne_act : j_nb ≠ j_act := fun h ↦ hl_ne (by rw [← hsub_nb, h, hsub_act])
  let c₀ : ℝ := (1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let r₀ : ℝ := Real.sqrt ((1 / 8 : ℝ) / (1 + c₀))
  have h1c_r₀ : (1 + c₀) * r₀ ^ 2 = 1 / 8 := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
  let y : Fin 9 × Fin 2 → ℝ := fun p ↦
    if p.1 = j_act then r₀ else if p.1 = j_nb then (if p.2 = 0 then 0 else 1 / 2) else 0
  let x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l)) := vdpStateEquiv.symm (WithLp.toLp 2 y)
  have hy_act : vdpOscPair x j_act = fun _ ↦ r₀ := by rw [vdpOscPair_symm]; ext c; simp [y]
  have hy_nb : vdpOscPair x j_nb = fun c ↦ if c = 0 then 0 else 1 / 2 := by
    rw [vdpOscPair_symm]; ext c; simp [y, hj_nb_ne_act]
  have hy_other (m : Fin 9) (h1 : m ≠ j_act) (h2 : m ≠ j_nb) : vdpOscPair x m = 0 := by
    rw [vdpOscPair_symm]; ext c; simp [y, h1, h2]
  have hc_eq : (-(-1 / 20 : ℝ)) / (4 + (-(-1 / 20 : ℝ)) ^ 2) = c₀ := by dsimp only [c₀]; norm_num
  have hj_mem_i : j_act ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_act⟩
  rw [mem_controlActivationSet_iff]
  refine ⟨x, ?_, ?_, fun l _ hli ↦ ?_⟩
  · rw [← ctrlLieDeriv_zero_eq_uncontrolledLieDeriv, eval_ctrlLieDeriv_vdpSubsys]
    simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero]
    have hS_act : ∑ k ∈ Finset.univ.erase j_act, vdpCtrlZeta j_act k * vdpOscPair x k 1 =
        1 / 12 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj_nb_ne_act, Finset.mem_univ _⟩),
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hy_other k (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            (Finset.mem_erase.mp hk).1]; simp]
      rw [add_zero, hζ_edge, hy_nb]; norm_num
    have hrest : ∑ j ∈ (Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i)).erase j_act,
        (eval (vdpOscPair x j)
          (polyLieDeriv (vdpIsoLyap (vdpCtrlMu j)) (vdpOscField (vdpCtrlMu j))) +
        (vdpOscPair x j 1 + (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) * vdpOscPair x j 0) *
          (vdpOscPair x j 0 * ∑ k ∈ Finset.univ.erase j, vdpCtrlZeta j k * vdpOscPair x k 1)) =
        0 := Finset.sum_eq_zero fun j hj ↦ by
      have hj_sub : vdpSubsysOf j = i := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
      rw [hy_other j (Finset.mem_erase.mp hj).1 (fun h ↦ hl_ne (by rw [← hsub_nb, ← h, hj_sub])),
        eval_polyLieDeriv, Fin.sum_univ_two]; simp [vdpOscField_def]
    rw [← Finset.add_sum_erase _ _ hj_mem_i, hrest, add_zero, hS_act, hy_act, hμ_act,
      eval_polyLieDeriv, Fin.sum_univ_two]
    have hp0 : pderiv (0 : Fin 2) (vdpIsoLyap (-1 / 20 : ℝ)) = X 0 + C c₀ * X 1 := by
      apply MvPolynomial.funext; intro z; rw [vdpIsoLyap_def]; simp [c₀]; ring
    have hp1 : pderiv (1 : Fin 2) (vdpIsoLyap (-1 / 20 : ℝ)) = X 1 + C c₀ * X 0 := by
      apply MvPolynomial.funext; intro z; rw [vdpIsoLyap_def]; simp [c₀]; norm_num
    rw [hp0, hp1, vdpOscField_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_one, map_mul,
      map_pow, eval_C, eval_X, hc_eq]
    have hval : ((r₀ + c₀ * r₀) * r₀ + (r₀ + c₀ * r₀) * (-1 / 20 * r₀ * (1 - r₀ ^ 2) - r₀)) +
        (r₀ + c₀ * r₀) * (r₀ * (1 / 12)) = (1 / 8 : ℝ) * (1 / 30 + (1 / 20 : ℝ) * r₀ ^ 2) := by
      linear_combination (1 / 12 - (1 / 20 : ℝ) * (1 - r₀ ^ 2)) * h1c_r₀
    rw [hval]; positivity
  · rw [ctrlSubsys_eq_subsysProj, eval_vdpSubsysV_eq_sum_osc, vdpCtrlEps_apply, pow_zero, div_one,
      ← Finset.add_sum_erase _ _ hj_mem_i, Finset.sum_eq_zero fun j hj ↦ by
        have hj_sub : vdpSubsysOf j = i := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        rw [hy_other j (Finset.mem_erase.mp hj).1
          (fun h ↦ hl_ne (by rw [← hsub_nb, ← h, hj_sub])), vdpIsoLyap_eval_zero]]
    rw [add_zero, hy_act, hμ_act, vdpIsoLyap_def]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, hc_eq]; linear_combination h1c_r₀
  · rw [ctrlSubsys_eq_subsysProj, eval_vdpSubsysV_eq_sum_osc, vdpCtrlEps_apply, pow_zero, div_one]
    by_cases hll : l = l_nb
    · subst hll; rw [hl_nb, Finset.sum_singleton, hy_nb, vdpIsoLyap_def]; simp; norm_num
    · rw [Finset.sum_eq_zero fun j hj ↦ ?_]; · norm_num
      have hj_sub : vdpSubsysOf j = l := (Finset.mem_filter.mp hj).2
      rw [hy_other j (fun h ↦ hli (by rw [← hj_sub, h, hsub_act]))
        (fun h ↦ hll (by rw [← hj_sub, h, hsub_nb])), vdpIsoLyap_eval_zero]

/-- **Exact decentralized control-activation set** at `k = 0`:
`controlActivationSet ... 0 = {0, 1, 4}` (subsystems `{S_1, S_2, S_5}`). -/
theorem vdpCtrlNet_controlActivationSet :
    controlActivationSet (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0 = ({0, 1, 4} : Set (Fin 7)) := by
  have hinact : ∀ i : Fin 7, (i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6) →
      i ∉ controlActivationSet (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
        (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0 := fun i hi ↦
    notMem_controlActivationSet_of_strict_descent fun x hxi hxj ↦ by
      rw [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] at hxi
      exact uncontrolledLieDeriv_neg_of_inactive hi (by linarith) fun l hl ↦
        (eq_or_ne l i).elim (fun h ↦ h ▸ hxi.le) fun h ↦ by
          simpa only [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] using
            hxj l hl h
  ext i; rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mem_insert_iff, mem_singleton_iff, true_or, iff_true]
    exact active_witness_mem (l_nb := 6) (j_act := 0) (j_nb := 8) rfl rfl (by decide) (by decide)
      rfl (by rw [vdpCtrlZeta_apply]; norm_num)
  · simp only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_true, true_or, iff_true]
    exact active_witness_mem (l_nb := 2) (j_act := 1) (j_nb := 3) rfl rfl (by decide) (by decide)
      rfl (by rw [vdpCtrlZeta_apply]; norm_num)
  · simpa only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_self, iff_false] using
      hinact 2 (Or.inl rfl)
  · simpa only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_self, iff_false] using
      hinact 3 (Or.inr (Or.inl rfl))
  · simp only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_true, iff_true]
    exact active_witness_mem (l_nb := 5) (j_act := 6) (j_nb := 7) rfl rfl (by decide) (by decide)
      rfl (by rw [vdpCtrlZeta_apply]; norm_num)
  · simpa only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_self, iff_false] using
      hinact 5 (Or.inr (Or.inr (Or.inl rfl)))
  · simpa only [mem_insert_iff, mem_singleton_iff, Fin.reduceEq, or_self, iff_false] using
      hinact 6 (Or.inr (Or.inr (Or.inr rfl)))

/-- Because `controlActivationSet ... 0 = {0, 1, 4}` and `vdpCtrlNetK` vanishes outside
`{0, 1, 4}`, `effectiveFeedback` at `k = 0` coincides identically with `vdpCtrlNetK`. -/
theorem vdpCtrlNet_effectiveFeedback_eq :
    effectiveFeedback (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps (fun _ ↦ vdpCtrlNetK) 0 =
      vdpCtrlNetK := by
  funext i
  by_cases hi : i ∈ controlActivationSet (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0
  · exact effectiveFeedback_of_mem hi
  · rw [effectiveFeedback_of_notMem hi]
    rw [vdpCtrlNet_controlActivationSet] at hi
    exact (vdpCtrlNet_pos_eq_zero.2.1 i hi).symm

private lemma active_feedback_sum_eq {i : Fin 7} (hi : i ∈ ({0, 1, 4} : Set (Fin 7)))
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))) :
    ∑ r : Fin (vdpNDim i),
      eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (pderiv r (vdpSubsysV vdpCtrlMu i)) *
      eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpCtrlNetK i r) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i),
      -200 * (vdpOscPair x j 1 +
        (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) * vdpOscPair x j 0) ^ 2 := by
  let c₀ : ℝ := (1 / 20 : ℝ) / (4 + (1 / 20 : ℝ) ^ 2)
  have hc0_eq : (-vdpCtrlMu 0) / (4 + (-vdpCtrlMu 0) ^ 2) = c₀ := by
    rw [vdpCtrlMu_def]; dsimp only [c₀]; norm_num
  have hc1_eq : (-vdpCtrlMu 1) / (4 + (-vdpCtrlMu 1) ^ 2) = c₀ := by
    rw [vdpCtrlMu_def]; dsimp only [c₀]; norm_num
  have hc2_eq : (-vdpCtrlMu 2) / (4 + (-vdpCtrlMu 2) ^ 2) = 1 / 5 := by
    rw [vdpCtrlMu_def]; norm_num
  have hc6_eq : (-vdpCtrlMu 6) / (4 + (-vdpCtrlMu 6) ^ 2) = c₀ := by
    rw [vdpCtrlMu_def]; dsimp only [c₀]; norm_num
  have hp_iso1 (μ : ℝ) :
      pderiv (1 : Fin 2) (vdpIsoLyap μ) = X 1 + C ((-μ) / (4 + (-μ) ^ 2)) * X 0 := by
    apply MvPolynomial.funext; intro z; rw [vdpIsoLyap_def]; simp
  rcases hi with rfl | rfl | rfl
  · rw [show Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 0) = {0} by decide,
      Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_zero, vdpCtrlNetK_zero, hp_iso1, hc0_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, zero_add, map_sub,
      map_neg, map_add, map_mul, eval_C, eval_X, subsysProj_apply, vdpOscPair_apply]
    change _ = -200 * (x ⟨0, 1⟩ + c₀ * x ⟨0, 0⟩) ^ 2; dsimp only [c₀]; ring
  · rw [show Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 1) = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    change ∑ r : Fin 4, _ = _
    rw [Fin.sum_univ_four, vdpCtrlNetK_one, hc1_eq, hc2_eq]
    have hp1 : eval (subsysProj vdpNDim 1 x : Fin 4 → ℝ) (pderiv 1 (vdpSubsysV vdpCtrlMu 1)) =
        x ⟨1, 1⟩ + c₀ * x ⟨1, 0⟩ := by
      rw [vdpSubsysV_one, vdpIsoLyap_def, vdpIsoLyap_def, ← hc1_eq]; simp
    have hp3 : eval (subsysProj vdpNDim 1 x : Fin 4 → ℝ) (pderiv 3 (vdpSubsysV vdpCtrlMu 1)) =
        x ⟨1, 3⟩ + (1 / 5 : ℝ) * x ⟨1, 2⟩ := by
      rw [vdpSubsysV_one, vdpIsoLyap_def, vdpIsoLyap_def, ← hc2_eq]; simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, mul_zero,
      zero_add, add_zero, hp1, hp3, map_sub, map_neg, map_mul, eval_C, eval_X, subsysProj_apply,
      vdpOscPair_apply]
    change _ = -200 * (x ⟨1, 1⟩ + c₀ * x ⟨1, 0⟩) ^ 2 +
      -200 * (x ⟨1, 3⟩ + 1 / 5 * x ⟨1, 2⟩) ^ 2
    dsimp only [c₀]; ring
  · rw [show Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 4) = {6} by decide,
      Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_four, vdpCtrlNetK_four, hp_iso1, hc6_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, mul_zero, zero_add, map_sub,
      map_neg, map_add, map_mul, eval_C, eval_X, subsysProj_apply, vdpOscPair_apply]
    change _ = -200 * (x ⟨4, 1⟩ + c₀ * x ⟨4, 0⟩) ^ 2; dsimp only [c₀]; ring

private lemma vdpCtrlMu_damping_margin (j : Fin 9) :
    (1 / 321 : ℝ) ≤ (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) / 4 := by
  rcases fin9_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [vdpCtrlMu_def]; norm_num)

private lemma ctrlLieDeriv_vdpCtrlNetK_neg_of_active {i : Fin 7}
    (hi : i ∈ ({0, 1, 4} : Set (Fin 7)))
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hpos : 0 < eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpCtrlMu i))
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpCtrlMu l) ≤ 1 / 8) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
      (ctrlLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
        (vdpSubsysG vdpCtrlZeta) vdpCtrlNetK i) < 0 := by
  rw [eval_ctrlLieDeriv_vdpSubsys, active_feedback_sum_eq hi x, ← Finset.sum_add_distrib]
  have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i),
      (eval (vdpOscPair x j)
          (polyLieDeriv (vdpIsoLyap (vdpCtrlMu j)) (vdpOscField (vdpCtrlMu j))) +
        (vdpOscPair x j 1 + (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) * vdpOscPair x j 0) *
          (vdpOscPair x j 0 * ∑ k ∈ Finset.univ.erase j, vdpCtrlZeta j k * vdpOscPair x k 1)) +
        -200 * (vdpOscPair x j 1 +
          (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) * vdpOscPair x j 0) ^ 2 ≤
      (-1 / 321 + 1 / 400 : ℝ) * (vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2) := by
    intro j hj
    have hsub : vdpSubsysOf j = i := (Finset.mem_filter.mp hj).2
    have hm_in : vdpSubsysOf j ∈ vdpPrintedNeighbors i := by
      rw [hsub]; exact vdpPrintedNeighbors_self i
    have hsq_le : vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2 ≤ 1 / 2 := by
      linarith [osc_sq_le_of_neighbor_sublevels hnb hm_in]
    have hiso := vdpIsoLyap_lieDeriv_le_neg_quad (vdpCtrlMu_mem_Ioo j) hsq_le
    have hmarg := vdpCtrlMu_damping_margin j
    have hiso' : eval (vdpOscPair x j)
        (polyLieDeriv (vdpIsoLyap (vdpCtrlMu j)) (vdpOscField (vdpCtrlMu j))) ≤
        -(1 / 321 : ℝ) * (vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2) := by
      nlinarith [sq_nonneg (vdpOscPair x j 0), sq_nonneg (vdpOscPair x j 1)]
    have hS := coupling_sum_abs_le hsub (by norm_num) (vdpCtrlZeta_abs_le_one_sixth j) hnb
    set z0 := vdpOscPair x j 0; set z1 := vdpOscPair x j 1
    set u := z1 + (-vdpCtrlMu j) / (4 + (-vdpCtrlMu j) ^ 2) * z0
    set S := ∑ k ∈ Finset.univ.erase j, vdpCtrlZeta j k * vdpOscPair x k 1
    have hS_sq : S ^ 2 ≤ 16 / 9 := by have habs := abs_le.mp hS; nlinarith
    have h2 : (z0 * S) ^ 2 ≤ z0 ^ 2 * (16 / 9 : ℝ) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hS_sq (sq_nonneg z0)
    nlinarith [sq_nonneg (u - z0 * S / 400), sq_nonneg z0, sq_nonneg z1]
  have hsum_le := (Finset.sum_le_sum hterm_le).trans_eq ((Finset.mul_sum _ _ _).symm.trans
    (congrArg ((-1 / 321 + 1 / 400 : ℝ) * ·) (sum_sq_subsysProj_eq_sum_osc i x).symm))
  linarith [vdpSubsysV_upper_bound vdpCtrlMu i (subsysProj vdpNDim i x)]

private lemma ctrlLieDeriv_vdpCtrlNetK_neg (i : Fin 7)
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hpos : 0 < eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpCtrlMu i))
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpCtrlMu l) ≤ 1 / 8) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
      (ctrlLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
        (vdpSubsysG vdpCtrlZeta) vdpCtrlNetK i) < 0 := by
  by_cases hi : i ∈ ({0, 1, 4} : Set (Fin 7))
  · exact ctrlLieDeriv_vdpCtrlNetK_neg_of_active hi hpos hnb
  · have hinact : i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 := by
      rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [False.elim (hi (by simp)), False.elim (hi (by simp)), Or.inl rfl,
        Or.inr (Or.inl rfl), False.elim (hi (by simp)), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr rfl))]
    rw [show ctrlLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
        (vdpSubsysG vdpCtrlZeta) vdpCtrlNetK i =
      uncontrolledLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
        (vdpSubsysG vdpCtrlZeta) i by
      rw [ctrlLieDeriv_def, uncontrolledLieDeriv_def, vdpCtrlNet_pos_eq_zero.2.1 i hi]; simp]
    exact uncontrolledLieDeriv_neg_of_inactive hinact hpos hnb

/-- **Strict decentralized feedback feasibility (`IsControlStrictFeasible`)** on every active
subsystem `i ∈ {0, 1, 4}` (`{S_1, S_2, S_5}`) at stage `k = 0`. -/
theorem vdpCtrlNet_isControlStrictFeasible {i : Fin 7} (hi : i ∈ ({0, 1, 4} : Set (Fin 7))) :
    IsControlStrictFeasible (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0 i (vdpCtrlNetK i) := by
  rw [isControlStrictFeasible_iff]
  refine ⟨vdpCtrlNet_pos_eq_zero.1 i, fun x hxi hxj ↦ ?_⟩
  rw [show ctrlLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) (singleSubsysFeedback i (vdpCtrlNetK i)) i =
    ctrlLieDeriv (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpCtrlNetK i by
    rw [ctrlLieDeriv_def, ctrlLieDeriv_def, singleSubsysFeedback_self]]
  rw [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] at hxi
  exact ctrlLieDeriv_vdpCtrlNetK_neg_of_active hi (by linarith) fun l hl ↦
    (eq_or_ne l i).elim (fun h ↦ h ▸ hxi.le) fun h ↦ by
      simpa only [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] using hxj l hl h

/-- **Sum-of-squares decentralized feedback certification (`IsControlSOSFeasible`)** on every
active subsystem `i ∈ {0, 1, 4}` (`{S_1, S_2, S_5}`) at stage `k = 0`. -/
theorem vdpCtrlNet_isControlSOSFeasible {i : Fin 7} (hi : i ∈ ({0, 1, 4} : Set (Fin 7))) :
    IsControlSOSFeasible (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0 i (vdpCtrlNetK i) := by
  let φ : ∀ j : Fin 7, MvPolynomial (Fin (vdpNDim j)) ℝ :=
    fun j ↦ C (3 / 8 : ℝ) * ∑ r : Fin (vdpNDim j), X r ^ 2
  refine isControlSOSFeasible_of_strictInequality_of_sublevel_compact (vdpPrintedNeighbors_self i)
    (hasNeighborScope_iff.mp vdpCtrlNet_neighborScope_and_initSOS.1 i).2 (φ := φ)
    (fun j _ ↦ vdpSubsysV_sub_sq_isSumSq vdpCtrlMu j) (fun j _ y ↦ ?_) (fun j _ ↦ ?_)
    (vdpCtrlNet_isControlStrictFeasible hi)
  · simp only [φ, map_mul, map_sum, map_pow, eval_C, eval_X]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ ↦ sq_nonneg (y r))
  · set B := ∑ l ∈ vdpPrintedNeighbors i, vdpCtrlEps l 0
    let R : ℝ := Real.sqrt (max (8 / 3 * B) 0)
    have hsum_cont (s : Finset (Fin (vdpNDim j))) :
        Continuous (fun y : Fin (vdpNDim j) → ℝ ↦ ∑ r ∈ s, y r ^ 2) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]; exact ((continuous_apply a).pow 2).add ih
    have hcont : Continuous (fun y : Fin (vdpNDim j) → ℝ ↦ eval y (φ j)) := by
      have heq : (fun y : Fin (vdpNDim j) → ℝ ↦ eval y (φ j)) =
          fun y ↦ (3 / 8 : ℝ) * ∑ r : Fin (vdpNDim j), y r ^ 2 := by funext y; simp [φ]
      rw [heq]; exact continuous_const.mul (hsum_cont Finset.univ)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin (vdpNDim j) ↦ isCompact_Icc (a := -R) (b := R))
      (isClosed_le hcont continuous_const) fun y hy r _ ↦ ?_
    change eval y (φ j) ≤ B at hy
    simp only [φ, map_mul, map_sum, map_pow, eval_C, eval_X] at hy
    have hr_sq : y r ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (le_max_right _ _)]
      linarith [Finset.single_le_sum (fun s _ ↦ sq_nonneg (y s)) (Finset.mem_univ r),
        le_max_left (8 / 3 * B) 0]
    exact abs_le.mp ((Real.sqrt_sq_eq_abs _).symm.trans_le
      ((Real.sqrt_le_sqrt hr_sq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))))

/-- **Controlled annular sum-of-squares certification (`IsControlledStepSOSFeasible`)** across all
seven subsystems `i : Fin 7` at stage `k = 0`. -/
theorem vdpCtrlNet_isControlledStepSOSFeasible (i : Fin 7) :
    IsControlledStepSOSFeasible (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps 0 (fun _ ↦ vdpCtrlNetK) i := by
  refine isControlledStepSOSFeasible_of_strict_of_isArchimedean
    vdpCtrlNet_neighborScope_and_initSOS.1 (vdpPrintedNeighbors_self i)
    (vdpSubsysV_eval_zero vdpCtrlMu) (fun j ↦ by rw [vdpCtrlEps_apply]; positivity)
    (fun j ↦ vdpSubsysV_isArchimedean vdpCtrlMu j.1 (vdpCtrlEps j.1 0)) fun x hlo hhi ↦ ?_
  rw [vdpCtrlNet_effectiveFeedback_eq]
  rw [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply] at hlo
  refine ctrlLieDeriv_vdpCtrlNetK_neg i
    (by linarith [show (0 : ℝ) < (1 / 8 : ℝ) / (2 ^ 1 : ℝ) by norm_num]) fun l _ ↦ ?_
  simpa only [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] using hhi l

private lemma nonzero_subsys_osc_ne_zero : ∀ (i : Fin 7) (j : Fin 9),
    i ≠ 0 → j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i) → j ≠ 0 := by decide

/-- **Global forward ODE existence, uniqueness, sublevel invariance, and asymptotic convergence**
to `0` on `{∀ i, V_i(x_i) ≤ 1 / 8}` for the closed-loop controlled nine-oscillator Van der Pol
network, together with an explicit nonzero initial state `x₀ ≠ 0` in the certified domain. -/
theorem vdpCtrlNet_existsUnique_globalODESol_tendsto_zero :
    (∃ x₀ : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)),
      x₀ ≠ 0 ∧ ∀ i : Fin 7,
        eval (ctrlSubsys i x₀ : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpCtrlMu i) ≤
          vdpCtrlEps i 0) ∧
    ∀ x₀ : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)),
      (∀ i : Fin 7,
        eval (ctrlSubsys i x₀ : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpCtrlMu i) ≤
          vdpCtrlEps i 0) →
      ∃ x : ℝ → EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)),
        ODE.IsGlobalForwardODESol
          (closedLoopControlledField (vdpSubsysF vdpCtrlMu vdpCtrlZeta) (vdpSubsysG vdpCtrlZeta)
            (effectiveFeedback (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
              (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps (fun _ ↦ vdpCtrlNetK) 0))
          Set.univ x₀ x ∧
        (∀ t ≥ 0, ∀ i : Fin 7,
          eval (ctrlSubsys i (x t) : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpCtrlMu i) ≤
            vdpCtrlEps i 0) ∧
        Tendsto x atTop (𝓝 0) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)),
          ODE.IsGlobalForwardODESol
            (closedLoopControlledField (vdpSubsysF vdpCtrlMu vdpCtrlZeta) (vdpSubsysG vdpCtrlZeta)
              (effectiveFeedback (vdpSubsysV vdpCtrlMu) (vdpSubsysF vdpCtrlMu vdpCtrlZeta)
                (vdpSubsysG vdpCtrlZeta) vdpPrintedNeighbors vdpCtrlEps (fun _ ↦ vdpCtrlNetK) 0))
            Set.univ x₀ y → EqOn y x (Ici 0) := by
  refine ⟨?_, fun x₀ hx₀ ↦ ?_⟩
  · let y₀ : Fin 9 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then (1 / 2 : ℝ) else 0
    let x₀ : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)) :=
      vdpStateEquiv.symm (WithLp.toLp 2 y₀)
    refine ⟨x₀, fun h0 ↦ ?_, fun i ↦ ?_⟩
    · have hval : x₀ ⟨0, 1⟩ = 1 / 2 := by change y₀ (0, 1) = 1 / 2; simp [y₀]
      rw [h0] at hval; norm_num at hval
    · rw [ctrlSubsys_eq_subsysProj, eval_vdpSubsysV_eq_sum_osc, vdpCtrlEps_apply, pow_zero,
        div_one]
      by_cases hi0 : i = 0
      · subst hi0
        rw [show Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 0) = {0} by decide,
          Finset.sum_singleton, vdpOscPair_symm, vdpIsoLyap_def]; simp [y₀]; norm_num
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          have hp : vdpOscPair x₀ j = 0 := by
            rw [vdpOscPair_symm]; ext c; simp [y₀, nonzero_subsys_osc_ne_zero i j hi0 hj]
          rw [hp, vdpIsoLyap_eval_zero]]
        norm_num
  · rw [vdpCtrlNet_effectiveFeedback_eq]
    exact existsUnique_globalODESol_closedLoopControlledField_tendsto_zero
      (V := vdpSubsysV vdpCtrlMu) (f := vdpSubsysF vdpCtrlMu vdpCtrlZeta)
      (g := vdpSubsysG vdpCtrlZeta) vdpCtrlNetK (ε₀ := fun i ↦ vdpCtrlEps i 0)
      (fun i ↦ by rw [vdpCtrlEps_apply]; positivity)
      (fun i y _ hne ↦ vdpSubsysV_pos vdpCtrlMu i y hne)
      (fun i ↦ vdpSubsysV_isCompact_sublevel vdpCtrlMu i (vdpCtrlEps i 0))
      (fun i x hpos hhi hother ↦ by
        rw [ctrlSubsys_eq_subsysProj] at hpos
        refine ctrlLieDeriv_vdpCtrlNetK_neg i hpos fun l _ ↦ ?_
        rcases eq_or_ne l i with rfl | hne
        · simpa only [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] using hhi
        · simpa only [ctrlSubsys_eq_subsysProj, vdpCtrlEps_apply, pow_zero, div_one] using
            hother l hne) hx₀

end ControlledVanDerPolNetwork

/-! ### 3. Initial-Lyapunov and Non-Strict Sum-of-Squares Sharpness Witnesses -/

section ErrataWitnesses

/-- **Initial SOS Lyapunov certificate for the noncompact polynomial counterexample**: the
two-dimensional polynomial system from `erratum1_noncompact_polynomial_counterexample` whose
sublevel set `{V ≤ 1 / 16}` is noncompact and admits an unbounded escape trajectory nevertheless
satisfies `IsSubsysInitLyapunovSOS` on `{x_0^2 + x_1^2 ≤ 1 / 64}`. -/
theorem erratum1_subsysInitLyapunovSOS :
    let V : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 * (1 - X 0 * X 1) ^ 2
    let f : Fin 2 → MvPolynomial (Fin 2) ℝ :=
      ![-X 0, X 1 * (1 + 2 * (1 - X 0 * X 1) - 4 * (1 - X 0 * X 1) ^ 2)]
    let φ₁ : MvPolynomial (Fin 2) ℝ := C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)
    let φ₂ : MvPolynomial (Fin 2) ℝ := V
    let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
    IsSubsysInitLyapunovSOS V f φ₁ φ₂ p (1 / 64) := by
  intro V f φ₁ φ₂ p
  have hf2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
  let Q := quadraticModuleClosure ({C (1 / 64 : ℝ) - p} : Set (MvPolynomial (Fin 2) ℝ))
  have hqm := isQuadraticModule_quadraticModuleClosure
    ({C (1 / 64 : ℝ) - p} : Set (MvPolynomial (Fin 2) ℝ))
  have hArch : Q.IsArchimedeanQuadraticModule := by
    refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr ⟨hqm, 1, ?_⟩
    have hid : (1 : MvPolynomial (Fin 2) ℝ) - ∑ r : Fin 2, X r ^ 2 =
        C (Real.sqrt (63 / 64 : ℝ)) ^ 2 + (C (1 / 64 : ℝ) - p) := by
      apply MvPolynomial.funext; intro y
      simp only [p, Fin.sum_univ_two, map_add, map_sub, map_one, map_pow, eval_C, eval_X,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63 / 64)]; ring
    rw [Nat.cast_one, hid]
    exact AddSubmonoid.add_mem _ (hqm.sq_mem _) (subset_quadraticModuleClosure _ rfl)
  have hp_pos :
      IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval (x : Fin 2 → ℝ) p) := by
    rw [isSubsysPosDefOn_iff]; refine ⟨mem_univ _, by simp [p], fun x _ hne ↦ ?_⟩
    simp only [p, map_add, map_pow, eval_X]; by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    exact hne (by ext r; rcases hf2 r with rfl | rfl <;> simp [hx0, hx1])
  have hφ₁_pos :
      IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval (x : Fin 2 → ℝ) φ₁) := by
    rw [isSubsysPosDefOn_iff]; refine ⟨mem_univ _, by simp [φ₁], fun x _ hne ↦ ?_⟩
    have hpos := (isSubsysPosDefOn_iff.mp hp_pos).2.2 x (mem_univ _) hne
    change 0 < eval (x : Fin 2 → ℝ) (C (1 / 2 : ℝ) * p); rw [map_mul, eval_C]; linarith
  have hV_pos :
      IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval (x : Fin 2 → ℝ) φ₂) := by
    rw [isSubsysPosDefOn_iff]; refine ⟨mem_univ _, by simp [φ₂, V], fun x _ hne ↦ ?_⟩
    simp only [φ₂, V, map_add, map_sub, map_one, map_mul, map_pow, eval_X]
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 * (1 - x 0 * x 1))])
    have hx1 : x 1 = 0 := by
      simpa [hx0] using sq_eq_zero_iff.mp
        (by nlinarith [sq_nonneg (x 1 * (1 - x 0 * x 1))] : (x 1 * (1 - x 0 * x 1)) ^ 2 = 0)
    exact hne (by ext r; rcases hf2 r with rfl | rfl <;> simp [hx0, hx1])
  have hxy_bound {y : Fin 2 → ℝ} (hy : y ∈ basicClosedSet (Q : Set (MvPolynomial (Fin 2) ℝ))) :
      y 0 ^ 2 + y 1 ^ 2 ≤ 1 / 64 := by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hy
    have h := hy (C (1 / 64 : ℝ) - p) rfl
    simp only [p, map_sub, map_add, map_pow, eval_C, eval_X] at h; linarith
  rw [isSubsysInitLyapunovSOS_def]
  refine ⟨by norm_num, by simp [V], fun j ↦ by rcases hf2 j with rfl | rfl <;> simp [f],
    hφ₁_pos, hV_pos, hp_pos, ?_, ?_⟩
  · have hq1_mem : (1 - X (0 : Fin 2) * X 1) ^ 2 - C (1 / 2 : ℝ) ∈ Q :=
      mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun y hy ↦ by
        have hb := hxy_bound hy; simp only [map_sub, map_one, map_mul, map_pow, eval_C, eval_X]
        nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 + y 1)]
    have hid1 : V - φ₁ = (C (Real.sqrt (1 / 2 : ℝ)) * X 0) ^ 2 +
        X 1 ^ 2 * ((1 - X 0 * X 1) ^ 2 - C (1 / 2 : ℝ)) := by
      apply MvPolynomial.funext; intro y
      simp only [V, φ₁, map_add, map_sub, map_one, map_mul, map_pow, eval_C, eval_X]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    rw [hid1]; exact AddSubmonoid.add_mem _ (hqm.sq_mem _) (hqm.sq_mul_mem (X 1) hq1_mem)
  · have hq2_mem : (1 : MvPolynomial (Fin 2) ℝ) - C 16 * X 0 * X 1 * (1 - X 0 * X 1) ∈ Q :=
      mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun y hy ↦ by
        have hb := hxy_bound hy; simp only [map_sub, map_one, map_mul, eval_C, eval_X]
        nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 0 + y 1)]
    have hid2 : (-∑ j : Fin 2, pderiv j V * f j) - φ₂ =
        X 0 ^ 2 + (X 1 * (1 - X 0 * X 1)) ^ 2 * (1 - C 16 * X 0 * X 1 * (1 - X 0 * X 1)) := by
      apply MvPolynomial.funext; intro y
      have hp0 : pderiv (0 : Fin 2) V = 2 * X 0 - 2 * X 1 ^ 3 * (1 - X 0 * X 1) := by
        simp [V]; ring
      have hp1 : pderiv (1 : Fin 2) V = 2 * X 1 * (1 - X 0 * X 1) * (1 - 2 * X 0 * X 1) := by
        simp [V]; ring
      rw [Fin.sum_univ_two, hp0, hp1]
      simp only [f, φ₂, V, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_neg,
        map_one, map_mul, map_pow, map_ofNat, eval_X]; ring
    rw [hid2]; exact AddSubmonoid.add_mem _ (hqm.sq_mem _) (hqm.sq_mul_mem _ hq2_mem)

/-- **Non-strict SOS non-convergence witness**: a two-subsystem polynomial network with compact
quadratic sublevel sets `{V_i ≤ 1}`, isolated `IsSubsysInitLyapunovSOS` certificates,
`ε_i^k = 1 / 2^k ↓ 0`, and exact non-strict SOS feasibility (`condAsymptoticSOS`,
`IsControlSOSFeasible`, and `IsControlledStepSOSFeasible` with zero feedback) for all `i` and all
`k : ℕ`, yet possessing the nonzero equilibrium `(1, 1)` in `sublevelDomain V (ε · 0)` so that
asymptotic stability fails. -/
theorem erratum2_nonstrict_sos_not_asymp_stable_witness :
    let n : Fin 2 → ℕ := fun _ ↦ 1
    let V : ∀ i : Fin 2, MvPolynomial (Fin (n i)) ℝ := fun _ ↦ X 0 ^ 2
    let f : ∀ i : Fin 2, Fin (n i) → MvPolynomial (Fin (n i)) ℝ := fun _ ↦ ![-X 0]
    let g : ∀ i : Fin 2, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ
      | 0 => ![X ⟨0, 0⟩ * X ⟨1, 0⟩ ^ 2]
      | 1 => ![X ⟨1, 0⟩ * X ⟨0, 0⟩ ^ 2]
    let N : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    let ε : Fin 2 → ℕ → ℝ := fun _ k ↦ 1 / (2 ^ k : ℝ)
    (∀ i, IsSubsysInitLyapunovSOS (V i) (f i) (X 0 ^ 2) (2 * X 0 ^ 2) (X 0 ^ 2) 1) ∧
    (∀ i, IsCompact {z : EuclideanSpace ℝ (Fin (n i)) |
      eval (z : Fin (n i) → ℝ) (V i) ≤ ε i 0}) ∧
    (∀ i r, eval (0 : (Σ j, Fin (n j)) → ℝ) (g i r) = 0) ∧
    HasNeighborScope g N ∧
    (∀ i, StrictAnti (ε i)) ∧
    (∀ i, Tendsto (ε i) atTop (𝓝 0)) ∧
    (∀ i k, condAsymptoticSOS V f g N (Finset.mem_univ i) (ε i (k + 1)) (fun j ↦ ε j k)) ∧
    (∀ i k, IsControlSOSFeasible V f g N ε k i 0) ∧
    (∀ i k, IsControlledStepSOSFeasible V f g N ε k (fun _ _ ↦ 0) i) ∧
    ¬ IsInterconnectedAsympStableIn (fullInterconnectedEval f g)
      (sublevelDomain (fun i y ↦ eval (y : Fin (n i) → ℝ) (V i)) (fun i ↦ ε i 0)) ∧
    ∃ x : ℝ → EuclideanSpace ℝ (Σ j, Fin (n j)),
      x 0 ∈ sublevelDomain (fun i y ↦ eval (y : Fin (n i) → ℝ) (V i)) (fun i ↦ ε i 0) ∧
      ODE.IsGlobalForwardODESol (closedLoopControlledField f g 0) Set.univ (x 0) x ∧
      ¬ Tendsto x atTop (𝓝 0) := by
  intro n V f g N ε
  have hf2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hf1 : ∀ r : Fin 1, r = 0 := by decide
  have hpX0 : pderiv (0 : Fin 1) ((X 0 : MvPolynomial (Fin 1) ℝ) ^ 2) = 2 * X 0 := by
    apply MvPolynomial.funext; intro y; simp
  have h1_sub_eps (k : ℕ) : 0 ≤ 1 - 1 / (2 ^ k : ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hp1_pos : IsSubsysPosDefOn univ
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ eval (z : Fin 1 → ℝ) (X (0 : Fin 1) ^ 2)) := by
    rw [isSubsysPosDefOn_iff]; refine ⟨mem_univ _, by simp, fun z _ hne ↦ ?_⟩
    simp only [map_pow, eval_X]
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hne (by ext r; rw [hf1 r]; exact h0)
    positivity
  have hp2_pos : IsSubsysPosDefOn univ
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ eval (z : Fin 1 → ℝ) (2 * X (0 : Fin 1) ^ 2)) := by
    rw [isSubsysPosDefOn_iff]; refine ⟨mem_univ _, by simp, fun z _ hne ↦ ?_⟩
    have h1 := (isSubsysPosDefOn_iff.mp hp1_pos).2.2 z (mem_univ _) hne
    simp only [map_mul, map_ofNat, map_pow, eval_X] at h1 ⊢; linarith
  have hN : HasNeighborScope g N :=
    hasNeighborScope_iff.mpr fun i ↦ ⟨Finset.mem_univ i, fun _ _ _ ↦ Finset.mem_univ _⟩
  let other : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
  let x_eq : EuclideanSpace ℝ (Σ j, Fin (n j)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hfeq : fullInterconnectedEval f g x_eq = 0 := by
    ext ⟨i, r⟩; rw [fullInterconnectedEval_apply, hf1 r]
    rcases hf2 i with rfl | rfl <;> simp [f, g, x_eq]
  have hx_in : x_eq ∈ sublevelDomain (fun i y ↦ eval (y : Fin (n i) → ℝ) (V i))
      (fun i ↦ ε i 0) := by rw [mem_sublevelDomain_iff]; intro i; simp [V, ε, x_eq]
  have hnot_tend : ¬ Tendsto (fun _ : ℝ ↦ x_eq) atTop (𝓝 0) := fun ht ↦ by
    have h1 : x_eq ⟨0, 0⟩ = 1 := rfl
    rw [tendsto_nhds_unique (tendsto_const_nhds (x := x_eq)) ht] at h1; norm_num at h1
  refine ⟨?_, ?_, ?_, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [isSubsysInitLyapunovSOS_def]
    refine ⟨one_pos, by simp [V], fun r ↦ by rw [hf1 r]; simp [f], hp1_pos, hp2_pos, hp1_pos,
      by simp [V], ?_⟩
    have hid : (-∑ j : Fin 1, pderiv j (V i) * f i j) - 2 * X 0 ^ 2 = 0 := by
      apply MvPolynomial.funext; intro y
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; simp [V, f]; ring
    rw [hid]; exact AddSubmonoid.zero_mem _
  · intro i
    refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 1)
      (isClosed_le (continuous_eval_euclidean (V i)) continuous_const) fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    change ∑ r : Fin 1, ‖z r‖ ^ 2 ≤ 1
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
    simpa [V, ε] using hz
  · intro i r; rcases hf2 i with rfl | rfl <;> { rw [hf1 r]; simp [g] }
  · exact fun _ _ _ hab ↦ div_lt_div_of_pos_left one_pos (by positivity)
      (pow_lt_pow_right₀ (by norm_num) hab)
  · intro i
    have heq : ε i = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by funext k; dsimp only [ε]; rw [one_div_pow]
    rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro i k
    let v_i : LocalVars n N i := ⟨⟨i, Finset.mem_univ i⟩, 0⟩
    let s_fac : MvPolynomial (LocalVars n N i) ℝ :=
      C (Real.sqrt (2 * (1 - 1 / (2 ^ k : ℝ)))) * X v_i
    let σ_loc : {j : Fin 2 // j ∈ N i} → MvPolynomial (LocalVars n N i) ℝ :=
      fun j ↦ if j.1 = other i then (C (Real.sqrt 2) * X v_i) ^ 2 else 0
    refine ⟨0, σ_loc, .zero, fun j ↦ by
      dsimp only [σ_loc]; split_ifs <;> [exact (IsSquare.sq _).isSumSq; exact .zero], ?_⟩
    have hid : -localSubsysLieDeriv V f g N i -
        0 * (localSubsysPoly N i i (Finset.mem_univ i) (V i) - C (ε i (k + 1))) -
        ∑ j : {j : Fin 2 // j ∈ N i},
          σ_loc j * (C (ε j.1 k) - localSubsysPoly N i j.1 j.2 (V j.1)) = s_fac ^ 2 := by
      apply MvPolynomial.funext; intro y
      let x : EuclideanSpace ℝ (Σ j, Fin (n j)) :=
        WithLp.toLp 2 (fun p ↦ y ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩)
      have hproj : localProj N i x = y := rfl
      rw [← hproj]
      simp only [map_sub, map_neg, zero_mul, sub_zero, map_sum, map_mul, map_pow, eval_C, eval_X,
        eval_localSubsysLieDeriv_localProj hN, eval_subsysLieDeriv,
        eval_localSubsysPoly_localProj, s_fac, σ_loc]
      conv_rhs => rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (h1_sub_eps k))]
      change -(∑ r : Fin 1, _) - ∑ j ∈ (Finset.univ : Finset (Fin 2)).attach, _ = _
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        show (Finset.univ : Finset (Fin 2)).attach =
          {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} by decide, Finset.sum_pair (by decide)]
      rcases hf2 i with rfl | rfl
      · simp only [V, f, g, ε, other, v_i, ↓reduceIte, Fin.reduceEq, map_zero, zero_mul, zero_add,
          map_pow, map_mul, map_ofNat, map_neg, eval_C, eval_X, Matrix.cons_val_zero, hpX0,
          subsysProj_apply]
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        change -(2 * y ⟨⟨0, _⟩, 0⟩ * (-y ⟨⟨0, _⟩, 0⟩ + y ⟨⟨0, _⟩, 0⟩ * y ⟨⟨1, _⟩, 0⟩ ^ 2)) -
          2 * y ⟨⟨0, _⟩, 0⟩ ^ 2 * (1 / 2 ^ k - y ⟨⟨1, _⟩, 0⟩ ^ 2) =
          2 * (1 - 1 / 2 ^ k) * y ⟨⟨0, _⟩, 0⟩ ^ 2
        ring
      · simp only [V, f, g, ε, other, v_i, Fin.reduceEq, ↓reduceIte, map_zero, zero_mul, add_zero,
          map_pow, map_mul, map_ofNat, map_neg, eval_C, eval_X, Matrix.cons_val_zero, hpX0,
          subsysProj_apply]
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        change -(2 * y ⟨⟨1, _⟩, 0⟩ * (-y ⟨⟨1, _⟩, 0⟩ + y ⟨⟨1, _⟩, 0⟩ * y ⟨⟨0, _⟩, 0⟩ ^ 2)) -
          2 * y ⟨⟨1, _⟩, 0⟩ ^ 2 * (1 / 2 ^ k - y ⟨⟨0, _⟩, 0⟩ ^ 2) =
          2 * (1 - 1 / 2 ^ k) * y ⟨⟨1, _⟩, 0⟩ ^ 2
        ring
    rw [hid]; exact (IsSquare.sq s_fac).isSumSq
  · intro i k
    let v_i : CtrlNeighborVar n N i := ⟨⟨i, Finset.mem_univ i⟩, 0⟩
    let s_fac : MvPolynomial (CtrlNeighborVar n N i) ℝ :=
      C (Real.sqrt (2 * (1 - 1 / (2 ^ k : ℝ)))) * X v_i
    let σ : Fin 2 → MvPolynomial (CtrlNeighborVar n N i) ℝ :=
      fun j ↦ if j = other i then (C (Real.sqrt 2) * X v_i) ^ 2 else 0
    refine isControlSOSFeasible_iff.mpr ⟨0, σ, s_fac ^ 2, (IsSquare.sq _).isSumSq, fun j _ ↦ by
      dsimp only [σ]; split_ifs <;> [exact (IsSquare.sq _).isSumSq; exact .zero], ?_⟩
    apply MvPolynomial.funext; intro z
    let x : EuclideanSpace ℝ (Σ j, Fin (n j)) := WithLp.toLp 2 z
    rw [show z = (x : (Σ j, Fin (n j)) → ℝ) from rfl, eval_neighborEmbed]
    simp only [map_sub, map_neg, map_zero, zero_mul, sub_zero, map_sum, map_mul, map_pow,
      eval_neighborEmbed, eval_C, eval_X, eval_ctrlEmbedSubsys, eval_ctrlLieDeriv,
      singleSubsysFeedback_self, s_fac, σ, v_i, ctrlSubsysNeighbor_apply]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (h1_sub_eps k))]
    rcases hf2 i with rfl | rfl
    · rw [show (N 0).erase 0 = {1} by decide, Finset.sum_singleton]
      change _ = -(∑ r : Fin 1, _) - _
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp only [V, f, g, ε, other, ↓reduceIte, Pi.zero_apply, map_zero, add_zero, map_pow,
        map_mul, map_ofNat, map_neg, eval_C, eval_X, ctrlSubsysNeighbor_apply,
        Matrix.cons_val_zero, hpX0, ctrlSubsys_apply]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    · rw [show (N 1).erase 1 = {0} by decide, Finset.sum_singleton]
      change _ = -(∑ r : Fin 1, _) - _
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp only [V, f, g, ε, other, Fin.reduceEq, ↓reduceIte, Pi.zero_apply, map_zero, add_zero,
        map_pow, map_mul, map_ofNat, map_neg, eval_C, eval_X, ctrlSubsysNeighbor_apply,
        Matrix.cons_val_zero, hpX0, ctrlSubsys_apply]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  · intro i k
    let v_i : CtrlNeighborVar n N i := ⟨⟨i, Finset.mem_univ i⟩, 0⟩
    let s_fac : MvPolynomial (CtrlNeighborVar n N i) ℝ :=
      C (Real.sqrt (2 * (1 - 1 / (2 ^ k : ℝ)))) * X v_i
    let σ : Fin 2 → MvPolynomial (CtrlNeighborVar n N i) ℝ :=
      fun j ↦ if j = other i then (C (Real.sqrt 2) * X v_i) ^ 2 else 0
    have heff : effectiveFeedback V f g N ε (fun _ _ ↦ 0) k = fun _ _ ↦ 0 := by
      funext j; by_cases hj : j ∈ controlActivationSet V f g N ε k
      exacts [effectiveFeedback_of_mem hj, effectiveFeedback_of_notMem hj]
    refine isControlledStepSOSFeasible_iff.mpr ⟨0, σ, s_fac ^ 2, .zero, (IsSquare.sq _).isSumSq,
      fun j _ ↦ by dsimp only [σ]; split_ifs <;> [exact (IsSquare.sq _).isSumSq; exact .zero], ?_⟩
    rw [heff]; apply MvPolynomial.funext; intro z
    let x : EuclideanSpace ℝ (Σ j, Fin (n j)) := WithLp.toLp 2 z
    rw [show z = (x : (Σ j, Fin (n j)) → ℝ) from rfl, eval_neighborEmbed]
    simp only [map_sub, map_neg, map_zero, zero_mul, sub_zero, map_sum, map_mul, map_pow,
      eval_neighborEmbed, eval_C, eval_X, eval_ctrlEmbedSubsys, eval_ctrlLieDeriv, s_fac, σ, v_i,
      ctrlSubsysNeighbor_apply]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (h1_sub_eps k))]
    change _ = -(∑ r : Fin 1, _) - ∑ j : Fin 2, _
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two]
    rcases hf2 i with rfl | rfl
    · simp only [V, f, g, ε, other, ↓reduceIte, Fin.reduceEq, map_zero, zero_mul, zero_add,
        add_zero, map_pow, map_mul, map_ofNat, map_neg, eval_C, eval_X, ctrlSubsysNeighbor_apply,
        Matrix.cons_val_zero, hpX0, ctrlSubsys_apply]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    · simp only [V, f, g, ε, other, Fin.reduceEq, ↓reduceIte, map_zero, zero_mul,
        add_zero, map_pow, map_mul, map_ofNat, map_neg, eval_C, eval_X, ctrlSubsysNeighbor_apply,
        Matrix.cons_val_zero, hpX0, ctrlSubsys_apply]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  · intro hasymp
    refine hnot_tend (hasymp.2 (fun _ ↦ x_eq) ?_ hx_in)
    rw [isInterconnectedForwardSol_def]
    exact ⟨continuousOn_const, fun t _ ↦ by
      rw [hfeq]; exact hasDerivWithinAt_const t (Ici 0) x_eq⟩
  · refine ⟨fun _ ↦ x_eq, hx_in, ?_, hnot_tend⟩
    rw [ODE.isGlobalForwardODESol_iff]
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
    change HasDerivWithinAt (fun _ ↦ x_eq)
      (closedLoopControlledField f g (fun _ _ ↦ 0) x_eq) (Ici 0) t
    rw [closedLoopControlledField_zero_eq_fullInterconnectedEval, hfeq]
    exact hasDerivWithinAt_const t (Ici 0) x_eq

end ErrataWitnesses

end Papers.arxiv_1501_05266
