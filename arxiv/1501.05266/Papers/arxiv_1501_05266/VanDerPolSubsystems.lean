module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "A
   Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
   Lyapunov Functions", arXiv:1501.05266v2, https://arxiv.org/abs/1501.05266v2. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_05266.VanDerPolModel

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interconnected/Control Bridges and Seven-Subsystem Van der Pol Lyapunov Certificates

Connects the interconnected-stability carriers of Section IV (`InterconnectedStability`) with the
decentralized-control carriers of Section V (`DecentralizedControl`), defines the isolated product
region-of-attraction estimate $\mathcal{R}_A^0$, and establishes the quadratic subsystem Lyapunov
polynomials, sum-of-squares bounds, Archimedean sublevel certificates, initial SOS Lyapunov
conditions, and oscillator-level Lie-derivative decomposition for all seven subsystems of the
nine-oscillator Van der Pol network (`arXiv:1501.05266v2`, `acc_v7.tex`, Sections III–VI) under
standard Lean axioms.

## Main declarations

* **Section IV / V carrier bridges and isolated product ROA**: `ctrlSubsys_eq_subsysProj`,
  `ctrlAnnularDomain_eq_annularDomain`, `ctrlSublevelDomain_eq_sublevelDomain`,
  `uncontrolledLieDeriv_eq_subsysLieDeriv`,
  `closedLoopControlledField_zero_eq_fullInterconnectedEval`, `isolatedProductROA`,
  `isolatedProductROA_def`, `mem_isolatedProductROA_iff`,
  `mem_isolatedProductROA_iff_roaSublevel`, `isCompact_isolatedProductROA`.
* **Seven-subsystem Lyapunov polynomials & bounds**: `vdpSubsysV`, `vdpSubsysV_def`,
  `vdpSubsysPhi2`, `vdpSubsysPhi2_def`, `vdpSubsysV_eval_zero`, `vdpSubsysV_sub_sq_isSumSq`,
  `vdpSubsysV_lower_bound`, `vdpSubsysV_upper_bound`, `vdpSubsysV_pos`,
  `vdpSubsysV_isCompact_sublevel`, `vdpSubsysV_isArchimedean`,
  `vdpSubsysV_isSubsysInitLyapunovSOS`.
* **Oscillator-level Lie derivative formula & dissipation bound**: `vdpOscPair`,
  `eval_vdpSubsysV_eq_sum_osc`, `eval_ctrlLieDeriv_vdpSubsys`, `vdpIsoLyap_lieDeriv_le_neg_quad`.

## Source correspondence

Corresponds to `acc_v7.tex`:
* Section IV, Eqs. (13a)–(13b) (lines 304–309): `isolatedProductROA`,
  `mem_isolatedProductROA_iff_roaSublevel`, `isCompact_isolatedProductROA`.
* Section III, Eqs. (11a)–(11b) and Section VI-A (lines 278–285, 466–501): `vdpSubsysV`,
  `vdpSubsysPhi2`, `vdpSubsysV_isSubsysInitLyapunovSOS`, `eval_ctrlLieDeriv_vdpSubsys`.

## Formalization Notes

None in this module.
-/

public section

open AddSubmonoid (quadraticModuleClosure isQuadraticModule_quadraticModuleClosure
  subset_quadraticModuleClosure)
open Filter Metric Set Topology
open MvPolynomial (C X eval eval_C eval_X eval_rename pderiv rename rename_C rename_X
  basicClosedSet)

namespace Papers.arxiv_1501_05266

/-! ### 1. Carrier Bridges Between Sections IV and V and Isolated Product ROA -/

section BridgesAndProductROA

variable {m : ℕ} {n : Fin m → ℕ}

/-- `ctrlSubsys` coincides with `subsysProj`. -/
@[simp, grind =]
theorem ctrlSubsys_eq_subsysProj (i : Fin m) (x : EuclideanSpace ℝ (Σ j, Fin (n j))) :
    ctrlSubsys i x = subsysProj n i x := by rfl

/-- `ctrlAnnularDomain` coincides with `annularDomain` on polynomial Lyapunov functions. -/
@[grind =]
theorem ctrlAnnularDomain_eq_annularDomain (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (ε : Fin m → ℕ → ℝ) (i : Fin m) (k : ℕ) :
    ctrlAnnularDomain V ε i k =
      annularDomain (fun j y ↦ eval (y : Fin (n j) → ℝ) (V j)) ε i k := by rfl

/-- `ctrlSublevelDomain` coincides with `sublevelDomain` on polynomial Lyapunov functions. -/
@[grind =]
theorem ctrlSublevelDomain_eq_sublevelDomain (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (ε : Fin m → ℕ → ℝ) (k : ℕ) :
    ctrlSublevelDomain V ε k =
      sublevelDomain (fun j y ↦ eval (y : Fin (n j) → ℝ) (V j)) (fun j ↦ ε j k) := by rfl

/-- `uncontrolledLieDeriv` coincides with `subsysLieDeriv`. -/
@[simp, grind =]
theorem uncontrolledLieDeriv_eq_subsysLieDeriv (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) (i : Fin m) :
    uncontrolledLieDeriv V f g i = subsysLieDeriv V f g i := by
  rw [uncontrolledLieDeriv_def, subsysLieDeriv_def]
  rfl

/-- With identically zero feedback, `closedLoopControlledField` equals `fullInterconnectedEval`. -/
@[simp, grind =]
theorem closedLoopControlledField_zero_eq_fullInterconnectedEval
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ) :
    closedLoopControlledField f g (fun _ _ ↦ 0) = fullInterconnectedEval f g := by
  ext x ⟨i, r⟩
  simp [closedLoopControlledField_apply, fullInterconnectedEval_apply]

/-- Product of isolated subsystem unit-sublevel ROA estimates
$\mathcal{R}_A^0 = \mathcal{R}_{A,1} \times \dots \times \mathcal{R}_{A,m}$ where
$\mathcal{R}_{A,i} = \{x_i \mid V_i(x_i) \le 1\}$. -/
noncomputable def isolatedProductROA (V : ∀ i, MvPolynomial (Fin (n i)) ℝ) :
    Set (EuclideanSpace ℝ (Σ j, Fin (n j))) :=
  sublevelDomain (fun i y ↦ eval (y : Fin (n i) → ℝ) (V i)) (fun _ ↦ 1)

/-- Definitional equality for `isolatedProductROA`. -/
theorem isolatedProductROA_def (V : ∀ i, MvPolynomial (Fin (n i)) ℝ) :
    isolatedProductROA V =
      sublevelDomain (fun i y ↦ eval (y : Fin (n i) → ℝ) (V i)) (fun _ ↦ 1) := by rfl

/-- Membership characterization for `isolatedProductROA`. -/
@[simp, grind =]
theorem mem_isolatedProductROA_iff {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {x : EuclideanSpace ℝ (Σ j, Fin (n j))} :
    x ∈ isolatedProductROA V ↔ ∀ i : Fin m, eval (subsysProj n i x : Fin (n i) → ℝ) (V i) ≤ 1 := by
  rfl

/-- `x ∈ isolatedProductROA V` iff every subsystem projection `subsysProj n i x` lies in its
unit-sublevel ROA estimate `roaSublevel (eval · (V i)) 1`. -/
theorem mem_isolatedProductROA_iff_roaSublevel {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    {x : EuclideanSpace ℝ (Σ j, Fin (n j))} :
    x ∈ isolatedProductROA V ↔
      ∀ i : Fin m, subsysProj n i x ∈
        roaSublevel (fun y : EuclideanSpace ℝ (Fin (n i)) ↦ eval (y : Fin (n i) → ℝ) (V i)) 1 := by
  rfl

/-- Compactness of `isolatedProductROA V` when each unit sublevel set is compact. -/
theorem isCompact_isolatedProductROA {V : ∀ i, MvPolynomial (Fin (n i)) ℝ}
    (hcomp : ∀ i : Fin m,
      IsCompact {y : EuclideanSpace ℝ (Fin (n i)) | eval (y : Fin (n i) → ℝ) (V i) ≤ 1}) :
    IsCompact (isolatedProductROA V) :=
  isCompact_sublevelDomain hcomp

end BridgesAndProductROA

/-! ### 2. Seven-Subsystem Lyapunov Polynomials, Bounds, and Initial SOS Certificates -/

section SubsystemLyapunov

private lemma fin7_cases :
    ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide

/-- Quadratic subsystem Lyapunov polynomial `V_i` obtained by summing `vdpIsoLyap` over the
oscillators in subsystem `i`. -/
noncomputable def vdpSubsysV (μ : Fin 9 → ℝ) : ∀ i : Fin 7, MvPolynomial (Fin (vdpNDim i)) ℝ
  | 0 => vdpIsoLyap (μ 0)
  | 1 => rename (Fin.castAdd 2) (vdpIsoLyap (μ 1)) + rename (Fin.natAdd 2) (vdpIsoLyap (μ 2))
  | 2 => vdpIsoLyap (μ 3)
  | 3 => rename (Fin.castAdd 2) (vdpIsoLyap (μ 4)) + rename (Fin.natAdd 2) (vdpIsoLyap (μ 5))
  | 4 => vdpIsoLyap (μ 6)
  | 5 => vdpIsoLyap (μ 7)
  | 6 => vdpIsoLyap (μ 8)

/-- Definitional formula for `vdpSubsysV`. -/
theorem vdpSubsysV_def (μ : Fin 9 → ℝ) :
    vdpSubsysV μ = fun i : Fin 7 ↦ match i with
      | 0 => vdpIsoLyap (μ 0)
      | 1 => rename (Fin.castAdd 2) (vdpIsoLyap (μ 1)) + rename (Fin.natAdd 2) (vdpIsoLyap (μ 2))
      | 2 => vdpIsoLyap (μ 3)
      | 3 => rename (Fin.castAdd 2) (vdpIsoLyap (μ 4)) + rename (Fin.natAdd 2) (vdpIsoLyap (μ 5))
      | 4 => vdpIsoLyap (μ 6)
      | 5 => vdpIsoLyap (μ 7)
      | 6 => vdpIsoLyap (μ 8) := by
  funext i; rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

@[simp, grind =]
theorem vdpSubsysV_zero (μ : Fin 9 → ℝ) : vdpSubsysV μ 0 = vdpIsoLyap (μ 0) := by rfl
@[simp, grind =]
theorem vdpSubsysV_one (μ : Fin 9 → ℝ) :
    vdpSubsysV μ 1 =
      rename (Fin.castAdd 2) (vdpIsoLyap (μ 1)) + rename (Fin.natAdd 2) (vdpIsoLyap (μ 2)) := by
  rfl
@[simp, grind =]
theorem vdpSubsysV_two (μ : Fin 9 → ℝ) : vdpSubsysV μ 2 = vdpIsoLyap (μ 3) := by rfl
@[simp, grind =]
theorem vdpSubsysV_three (μ : Fin 9 → ℝ) :
    vdpSubsysV μ 3 =
      rename (Fin.castAdd 2) (vdpIsoLyap (μ 4)) + rename (Fin.natAdd 2) (vdpIsoLyap (μ 5)) := by
  rfl
@[simp, grind =]
theorem vdpSubsysV_four (μ : Fin 9 → ℝ) : vdpSubsysV μ 4 = vdpIsoLyap (μ 6) := by rfl
@[simp, grind =]
theorem vdpSubsysV_five (μ : Fin 9 → ℝ) : vdpSubsysV μ 5 = vdpIsoLyap (μ 7) := by rfl
@[simp, grind =]
theorem vdpSubsysV_six (μ : Fin 9 → ℝ) : vdpSubsysV μ 6 = vdpIsoLyap (μ 8) := by rfl

private lemma isSumSq_rename {α β : Type*} (f : α → β) {p : MvPolynomial α ℝ} (hp : IsSumSq p) :
    IsSumSq (rename f p) := by
  induction hp with
  | zero => simp [IsSumSq.zero]
  | sq_add a b ih =>
    rw [map_add, map_mul]
    exact (IsSumSq.mul_self _).add ih

/-- Every subsystem Lyapunov function `vdpSubsysV μ i` vanishes at `0`. -/
theorem vdpSubsysV_eval_zero (μ : Fin 9 → ℝ) (i : Fin 7) :
    eval (0 : Fin (vdpNDim i) → ℝ) (vdpSubsysV μ i) = 0 := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact vdpIsoLyap_eval_zero (μ 0)
  · rw [vdpSubsysV_one, map_add, eval_rename, eval_rename]
    have h0a : ((0 : Fin 4 → ℝ) ∘ (Fin.castAdd 2 : Fin 2 → Fin 4)) = 0 := rfl
    have h0b : ((0 : Fin 4 → ℝ) ∘ (Fin.natAdd 2 : Fin 2 → Fin 4)) = 0 := rfl
    rw [h0a, h0b, vdpIsoLyap_eval_zero, vdpIsoLyap_eval_zero, add_zero]
  · exact vdpIsoLyap_eval_zero (μ 3)
  · rw [vdpSubsysV_three, map_add, eval_rename, eval_rename]
    have h0a : ((0 : Fin 4 → ℝ) ∘ (Fin.castAdd 2 : Fin 2 → Fin 4)) = 0 := rfl
    have h0b : ((0 : Fin 4 → ℝ) ∘ (Fin.natAdd 2 : Fin 2 → Fin 4)) = 0 := rfl
    rw [h0a, h0b, vdpIsoLyap_eval_zero, vdpIsoLyap_eval_zero, add_zero]
  · exact vdpIsoLyap_eval_zero (μ 6)
  · exact vdpIsoLyap_eval_zero (μ 7)
  · exact vdpIsoLyap_eval_zero (μ 8)

/-- Sum-of-squares certificate `vdpSubsysV μ i - 3 / 8 * ∑ r, X r ^ 2 ∈ Σ` for all `i`. -/
theorem vdpSubsysV_sub_sq_isSumSq (μ : Fin 9 → ℝ) (i : Fin 7) :
    IsSumSq (vdpSubsysV μ i - C (3 / 8 : ℝ) * ∑ r : Fin (vdpNDim i), X r ^ 2) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change IsSumSq (vdpSubsysV μ 0 - C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2)
    simpa only [vdpSubsysV_zero, Fin.sum_univ_two] using vdpIsoLyap_sub_sq_isSumSq (μ 0)
  · have hsplit : vdpSubsysV μ 1 - C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2 =
        rename (Fin.castAdd 2) (vdpIsoLyap (μ 1) - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) +
        rename (Fin.natAdd 2) (vdpIsoLyap (μ 2) - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) := by
      apply MvPolynomial.funext; intro y
      simp only [vdpSubsysV_one, Fin.sum_univ_four, map_add, map_sub, map_mul, map_pow,
        eval_rename, eval_C, eval_X]
      simp [vdpIsoLyap_def, Function.comp_def]; ring
    change IsSumSq (vdpSubsysV μ 1 - C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2)
    rw [hsplit]
    exact (isSumSq_rename _ (vdpIsoLyap_sub_sq_isSumSq (μ 1))).add
      (isSumSq_rename _ (vdpIsoLyap_sub_sq_isSumSq (μ 2)))
  · change IsSumSq (vdpSubsysV μ 2 - C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2)
    simpa only [vdpSubsysV_two, Fin.sum_univ_two] using vdpIsoLyap_sub_sq_isSumSq (μ 3)
  · have hsplit : vdpSubsysV μ 3 - C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2 =
        rename (Fin.castAdd 2) (vdpIsoLyap (μ 4) - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) +
        rename (Fin.natAdd 2) (vdpIsoLyap (μ 5) - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) := by
      apply MvPolynomial.funext; intro y
      simp only [vdpSubsysV_three, Fin.sum_univ_four, map_add, map_sub, map_mul, map_pow,
        eval_rename, eval_C, eval_X]
      simp [vdpIsoLyap_def, Function.comp_def]; ring
    change IsSumSq (vdpSubsysV μ 3 - C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2)
    rw [hsplit]
    exact (isSumSq_rename _ (vdpIsoLyap_sub_sq_isSumSq (μ 4))).add
      (isSumSq_rename _ (vdpIsoLyap_sub_sq_isSumSq (μ 5)))
  · change IsSumSq (vdpSubsysV μ 4 - C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2)
    simpa only [vdpSubsysV_four, Fin.sum_univ_two] using vdpIsoLyap_sub_sq_isSumSq (μ 6)
  · change IsSumSq (vdpSubsysV μ 5 - C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2)
    simpa only [vdpSubsysV_five, Fin.sum_univ_two] using vdpIsoLyap_sub_sq_isSumSq (μ 7)
  · change IsSumSq (vdpSubsysV μ 6 - C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2)
    simpa only [vdpSubsysV_six, Fin.sum_univ_two] using vdpIsoLyap_sub_sq_isSumSq (μ 8)

/-- Uniform quadratic lower bound `3 / 8 * ∑ r, y r ^ 2 ≤ eval y (vdpSubsysV μ i)` for all `i`. -/
theorem vdpSubsysV_lower_bound (μ : Fin 9 → ℝ) (i : Fin 7) (y : Fin (vdpNDim i) → ℝ) :
    3 / 8 * ∑ r : Fin (vdpNDim i), y r ^ 2 ≤ eval y (vdpSubsysV μ i) := by
  have h := MvPolynomial.isSumSq_eval_nonneg (vdpSubsysV_sub_sq_isSumSq μ i) y
  simp only [map_sub, map_mul, map_sum, map_pow, eval_C, eval_X] at h
  linarith

private lemma vdpIsoLyap_upper_bound (μ : ℝ) (z : Fin 2 → ℝ) :
    eval z (vdpIsoLyap μ) ≤ 5 / 8 * (z 0 ^ 2 + z 1 ^ 2) := by
  let c := (-μ) / (4 + (-μ) ^ 2)
  have hc_sq : c ^ 2 ≤ 1 / 16 := by
    have h := vdp_c_sq_bound (-μ)
    dsimp [c]; linarith
  have hev : eval z (vdpIsoLyap μ) = 1 / 2 * (z 0 ^ 2 + z 1 ^ 2) + c * z 0 * z 1 := by
    simp [vdpIsoLyap_def, c]
  rw [hev]
  nlinarith [sq_nonneg (z 0 - 4 * c * z 1), sq_nonneg (z 1),
    mul_nonneg (show 0 ≤ 1 / 16 - c ^ 2 by linarith) (sq_nonneg (z 1))]

/-- Uniform quadratic upper bound `eval y (vdpSubsysV μ i) ≤ 5 / 8 * ∑ r, y r ^ 2` for all `i`. -/
theorem vdpSubsysV_upper_bound (μ : Fin 9 → ℝ) (i : Fin 7) (y : Fin (vdpNDim i) → ℝ) :
    eval y (vdpSubsysV μ i) ≤ 5 / 8 * ∑ r : Fin (vdpNDim i), y r ^ 2 := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change eval y (vdpSubsysV μ 0) ≤ 5 / 8 * ∑ r : Fin 2, y r ^ 2
    simpa only [vdpSubsysV_zero, Fin.sum_univ_two] using vdpIsoLyap_upper_bound (μ 0) y
  · change eval y (vdpSubsysV μ 1) ≤ 5 / 8 * ∑ r : Fin 4, y r ^ 2
    rw [vdpSubsysV_one, map_add, eval_rename, eval_rename, Fin.sum_univ_four]
    have h1 := vdpIsoLyap_upper_bound (μ 1) (y ∘ Fin.castAdd 2)
    have h2 := vdpIsoLyap_upper_bound (μ 2) (y ∘ Fin.natAdd 2)
    dsimp at h1 h2; linarith
  · change eval y (vdpSubsysV μ 2) ≤ 5 / 8 * ∑ r : Fin 2, y r ^ 2
    simpa only [vdpSubsysV_two, Fin.sum_univ_two] using vdpIsoLyap_upper_bound (μ 3) y
  · change eval y (vdpSubsysV μ 3) ≤ 5 / 8 * ∑ r : Fin 4, y r ^ 2
    rw [vdpSubsysV_three, map_add, eval_rename, eval_rename, Fin.sum_univ_four]
    have h1 := vdpIsoLyap_upper_bound (μ 4) (y ∘ Fin.castAdd 2)
    have h2 := vdpIsoLyap_upper_bound (μ 5) (y ∘ Fin.natAdd 2)
    dsimp at h1 h2; linarith
  · change eval y (vdpSubsysV μ 4) ≤ 5 / 8 * ∑ r : Fin 2, y r ^ 2
    simpa only [vdpSubsysV_four, Fin.sum_univ_two] using vdpIsoLyap_upper_bound (μ 6) y
  · change eval y (vdpSubsysV μ 5) ≤ 5 / 8 * ∑ r : Fin 2, y r ^ 2
    simpa only [vdpSubsysV_five, Fin.sum_univ_two] using vdpIsoLyap_upper_bound (μ 7) y
  · change eval y (vdpSubsysV μ 6) ≤ 5 / 8 * ∑ r : Fin 2, y r ^ 2
    simpa only [vdpSubsysV_six, Fin.sum_univ_two] using vdpIsoLyap_upper_bound (μ 8) y

/-- Positive definiteness of every subsystem Lyapunov function `vdpSubsysV μ i`. -/
theorem vdpSubsysV_pos (μ : Fin 9 → ℝ) (i : Fin 7) (y : EuclideanSpace ℝ (Fin (vdpNDim i)))
    (hy : y ≠ 0) : 0 < eval (y : Fin (vdpNDim i) → ℝ) (vdpSubsysV μ i) := by
  have hsq : 0 < ∑ r : Fin (vdpNDim i), (y r) ^ 2 := by
    by_contra hle; push Not at hle
    exact hy (by
      ext r
      have hr := le_antisymm
        ((Finset.single_le_sum (fun s _ ↦ sq_nonneg (y s)) (Finset.mem_univ r)).trans hle)
        (sq_nonneg (y r))
      simpa using sq_eq_zero_iff.mp hr)
  linarith [vdpSubsysV_lower_bound μ i y]

/-- Compactness of every sublevel set `{y | eval y (vdpSubsysV μ i) ≤ γ}`. -/
theorem vdpSubsysV_isCompact_sublevel (μ : Fin 9 → ℝ) (i : Fin 7) (γ : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin (vdpNDim i)) |
      eval (y : Fin (vdpNDim i) → ℝ) (vdpSubsysV μ i) ≤ γ} := by
  let R : ℝ := Real.sqrt (8 / 3 * max γ 0)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 R)
    (isClosed_le (continuous_eval_euclidean (vdpSubsysV μ i)) continuous_const) fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_sqrt_iff (by positivity)]
  have hsq : ∑ r : Fin (vdpNDim i), ‖y r‖ ^ 2 = ∑ r : Fin (vdpNDim i), y r ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hsq]
  have hy' : eval (y : Fin (vdpNDim i) → ℝ) (vdpSubsysV μ i) ≤ γ := hy
  linarith [vdpSubsysV_lower_bound μ i y, le_max_left γ 0]

/-- Archimedeanness of `{C γ - vdpSubsysV μ i}` for every subsystem `i` and parameter `μ, γ`. -/
theorem vdpSubsysV_isArchimedean (μ : Fin 9 → ℝ) (i : Fin 7) (γ : ℝ) :
    (quadraticModuleClosure {C γ - vdpSubsysV μ i}).IsArchimedeanQuadraticModule :=
  isArchimedean_of_lower_sq_sos (vdpSubsysV μ i) γ (vdpSubsysV_sub_sq_isSumSq μ i)

/-- Subsystem negative-Lie-derivative positive-definite polynomial `φ_{i,2}` (`1 / 4` of the sum
of isolated `vdpIsoPhi2` polynomials). -/
noncomputable def vdpSubsysPhi2 (μ : Fin 9 → ℝ) : ∀ i : Fin 7, MvPolynomial (Fin (vdpNDim i)) ℝ
  | 0 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 0)
  | 1 => C (1 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 (μ 1)) +
      rename (Fin.natAdd 2) (vdpIsoPhi2 (μ 2)))
  | 2 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 3)
  | 3 => C (1 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 (μ 4)) +
      rename (Fin.natAdd 2) (vdpIsoPhi2 (μ 5)))
  | 4 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 6)
  | 5 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 7)
  | 6 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 8)

/-- Definitional formula for `vdpSubsysPhi2`. -/
theorem vdpSubsysPhi2_def (μ : Fin 9 → ℝ) :
    vdpSubsysPhi2 μ = fun i : Fin 7 ↦ match i with
      | 0 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 0)
      | 1 => C (1 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 (μ 1)) +
          rename (Fin.natAdd 2) (vdpIsoPhi2 (μ 2)))
      | 2 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 3)
      | 3 => C (1 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 (μ 4)) +
          rename (Fin.natAdd 2) (vdpIsoPhi2 (μ 5)))
      | 4 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 6)
      | 5 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 7)
      | 6 => C (1 / 4 : ℝ) * vdpIsoPhi2 (μ 8) := by
  funext i; rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma vdp_iso_phi2_sub_c_mem_qm {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0)
    {k : ℕ} (f₀ : Fin 2 → Fin k) (p : MvPolynomial (Fin k) ℝ)
    (hp : p = C (1 / 2 : ℝ) - ∑ r : Fin k, X r ^ 2) :
    let a := -μ
    let c := a / (4 + a ^ 2)
    let φ := rename (fun t : Fin 2 ↦ f₀ t) (vdpIsoPhi2 μ)
    φ - C (c / 4) * (X (f₀ 0) ^ 2 + X (f₀ 1) ^ 2) ∈ quadraticModuleClosure {p} := by
  intro a c φ
  have ha_pos : 0 < a := neg_pos.mpr hμ.2
  have ha_lt : a < 2 := by dsimp [a]; linarith [hμ.1]
  have hc_pos : 0 < c := div_pos ha_pos (by positivity)
  have hcoef : 0 ≤ 3 - a ^ 2 / 3 := by nlinarith
  let rem_sq : MvPolynomial (Fin k) ℝ :=
    ∑ r : Fin k, if r = f₀ 0 then 0 else X r ^ 2
  let t₀ := C (Real.sqrt (3 / 4 * c)) * (X (f₀ 0) + C (2 / 3 * a) * (1 - X (f₀ 0) ^ 2) * X (f₀ 1))
  let t₁ := C (Real.sqrt (c / 4 * (3 - a ^ 2 / 3))) * X (f₀ 1)
  let t₂ := C (Real.sqrt (c / 4 * (a ^ 2 / 2))) * X (f₀ 0) * X (f₀ 1)
  let u₁ := C (Real.sqrt (c / 4 * (a ^ 2 / 3))) * X (f₀ 0) * X (f₀ 1)
  have ht_sos : IsSumSq (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2) :=
    ((IsSquare.sq t₀).isSumSq.add (IsSquare.sq t₁).isSumSq).add (IsSquare.sq t₂).isSumSq
  have hrem_sq : IsSumSq rem_sq := by
    refine Finset.sum_induction _ IsSumSq (fun _ _ ha hb ↦ ha.add hb) .zero fun r _ ↦ ?_
    split_ifs <;> [exact .zero; exact (IsSquare.sq (X r)).isSumSq]
  have hs₀ : IsSumSq (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 + u₁ ^ 2 * rem_sq) :=
    ht_sos.add ((IsSquare.sq u₁).isSumSq.mul hrem_sq)
  refine (AddSubmonoid.mem_quadraticModuleClosure_singleton_iff _ _).mpr
    ⟨t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 + u₁ ^ 2 * rem_sq, u₁ ^ 2, hs₀, (IsSquare.sq u₁).isSumSq, ?_⟩
  apply MvPolynomial.funext; intro y
  have hrem_ev : eval y rem_sq + y (f₀ 0) ^ 2 = ∑ r : Fin k, y r ^ 2 := by
    simp only [rem_sq, map_sum, apply_ite, map_zero, map_pow, eval_X]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have hfilt : (Finset.univ.filter (fun r : Fin k ↦ r ≠ f₀ 0)) = Finset.univ.erase (f₀ 0) := by
      ext r; simp
    rw [hfilt, Finset.sum_erase_add _ (fun r ↦ y r ^ 2) (Finset.mem_univ (f₀ 0))]
  simp only [φ, t₀, t₁, t₂, u₁, hp, vdpIsoPhi2_def, map_add, map_sub, map_one, map_mul, map_pow,
    map_sum, eval_rename, eval_C, eval_X, Function.comp_def]
  simp_rw [mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg (by positivity) hcoef),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← hrem_ev]
  dsimp [c, a]; ring

private lemma vdp_2d_init_sos {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) :
    IsSubsysInitLyapunovSOS (vdpIsoLyap μ) (vdpOscField μ)
      (C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) (C (1 / 4 : ℝ) * vdpIsoPhi2 μ)
      (X 0 ^ 2 + X 1 ^ 2) (1 / 2) := by
  have hbase := vdpOsc_isSubsysInitLyapunovSOS hμ
  rw [isSubsysInitLyapunovSOS_def] at hbase ⊢
  rcases hbase with ⟨hβ, hV0, hf0, hφ₁, hφ₂, hp, hV_qm, hdV_qm⟩
  refine ⟨hβ, hV0, hf0, ?_, ?_, hp, ?_, ?_⟩
  · simpa only [vdpIsoPhi1_def] using hφ₁
  · rw [isSubsysPosDefOn_iff]
    refine ⟨mem_univ _, by simp [vdpIsoPhi2_def], fun x _ hne ↦ ?_⟩
    have hpos := (isSubsysPosDefOn_iff.mp hφ₂).2.2 x (mem_univ _) hne
    rw [map_mul, eval_C]; linarith
  · simpa only [vdpIsoPhi1_def] using hV_qm
  · have hqm := isQuadraticModule_quadraticModuleClosure
        ({C (1 / 2 : ℝ) - (X (0 : Fin 2) ^ 2 + X 1 ^ 2)} : Set (MvPolynomial (Fin 2) ℝ))
    have h34 : IsSumSq ((C (3 / 4 : ℝ) : MvPolynomial (Fin 2) ℝ) * vdpIsoPhi2 μ) := by
      have hc : 0 < (-μ) / (4 + (-μ) ^ 2) := div_pos (neg_pos.mpr hμ.2) (by positivity)
      let a := -μ; let c := a / (4 + a ^ 2)
      let p₁ : MvPolynomial (Fin 2) ℝ :=
        C (Real.sqrt (3 / 4 * c)) * (X 0 + C (a / 2) * (1 - X 0 ^ 2) * X 1)
      let p₂ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (3 / 4 * c)) * X 1
      have heq : (C (3 / 4 : ℝ) : MvPolynomial (Fin 2) ℝ) * vdpIsoPhi2 μ = p₁ ^ 2 + p₂ ^ 2 := by
        apply MvPolynomial.funext; intro y
        simp only [vdpIsoPhi2_def, p₁, p₂, map_mul, map_add, map_sub, map_one, map_pow,
          eval_C, eval_X]
        simp_rw [mul_pow]
        rw [Real.sq_sqrt (by positivity)]
        dsimp [a, c]; ring
      rw [heq]; exact (IsSquare.sq p₁).isSumSq.add (IsSquare.sq p₂).isSumSq
    have hsub : (-∑ j : Fin 2, pderiv j (vdpIsoLyap μ) * vdpOscField μ j) -
        C (1 / 4 : ℝ) * vdpIsoPhi2 μ =
        ((-∑ j : Fin 2, pderiv j (vdpIsoLyap μ) * vdpOscField μ j) - vdpIsoPhi2 μ) +
          C (3 / 4 : ℝ) * vdpIsoPhi2 μ := by
      apply MvPolynomial.funext; intro y; simp only [map_add, map_sub, map_mul, eval_C]; ring
    rw [hsub]; exact AddSubmonoid.add_mem _ hdV_qm (hqm.mem_of_isSumSq h34)

private lemma pderiv_vdpIsoLyap_zero (μ : ℝ) :
    pderiv (0 : Fin 2) (vdpIsoLyap μ) = X 0 + C ((-μ) / (4 + (-μ) ^ 2)) * X 1 := by
  apply MvPolynomial.funext; intro z; simp [vdpIsoLyap_def]; ring

private lemma pderiv_vdpIsoLyap_one (μ : ℝ) :
    pderiv (1 : Fin 2) (vdpIsoLyap μ) = X 1 + C ((-μ) / (4 + (-μ) ^ 2)) * X 0 := by
  apply MvPolynomial.funext; intro z; simp [vdpIsoLyap_def]

private lemma vdp_4d_coupled_init_sos {μ₁ μ₂ ζ₁₂ ζ₂₁ : ℝ}
    (hμ₁ : μ₁ ∈ Ioo (-2 : ℝ) 0) (hμ₂ : μ₂ ∈ Ioo (-2 : ℝ) 0)
    (hζ₁₂ : |ζ₁₂| ≤ ((-μ₁) / (4 + (-μ₁) ^ 2) ⊓ (-μ₂) / (4 + (-μ₂) ^ 2)) / 8)
    (hζ₂₁ : |ζ₂₁| ≤ ((-μ₁) / (4 + (-μ₁) ^ 2) ⊓ (-μ₂) / (4 + (-μ₂) ^ 2)) / 8) :
    let V : MvPolynomial (Fin 4) ℝ :=
      rename (Fin.castAdd 2) (vdpIsoLyap μ₁) + rename (Fin.natAdd 2) (vdpIsoLyap μ₂)
    let f : Fin 4 → MvPolynomial (Fin 4) ℝ :=
      ![X 1, C μ₁ * X 1 * (1 - X 0 ^ 2) - X 0 + X 0 * (C ζ₁₂ * X 3),
        X 3, C μ₂ * X 3 * (1 - X 2 ^ 2) - X 2 + X 2 * (C ζ₂₁ * X 1)]
    let φ₁ : MvPolynomial (Fin 4) ℝ := C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2
    let φ₂ : MvPolynomial (Fin 4) ℝ :=
      C (1 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 μ₁) +
        rename (Fin.natAdd 2) (vdpIsoPhi2 μ₂))
    IsSubsysInitLyapunovSOS V f φ₁ φ₂ (∑ r : Fin 4, X r ^ 2) (1 / 2) := by
  intro V f φ₁ φ₂
  let p : MvPolynomial (Fin 4) ℝ := ∑ r : Fin 4, X r ^ 2
  let Q := quadraticModuleClosure {C (1 / 2 : ℝ) - p}
  have hqm := isQuadraticModule_quadraticModuleClosure {C (1 / 2 : ℝ) - p}
  let a₁ := -μ₁; let c₁ := a₁ / (4 + a₁ ^ 2)
  let a₂ := -μ₂; let c₂ := a₂ / (4 + a₂ ^ 2)
  have hc₁ : 0 < c₁ := div_pos (neg_pos.mpr hμ₁.2) (by positivity)
  have hc₂ : 0 < c₂ := div_pos (neg_pos.mpr hμ₂.2) (by positivity)
  have hc_min : 0 < c₁ ⊓ c₂ := lt_min hc₁ hc₂
  have hp_pos :
      IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 4) ↦ eval (x : Fin 4 → ℝ) p) := by
    rw [isSubsysPosDefOn_iff]
    refine ⟨mem_univ _, by simp [p], fun x _ hne ↦ ?_⟩
    simp only [p, map_sum, map_pow, eval_X]
    by_contra hle; push Not at hle
    exact hne (by
      ext r
      have hr : x r ^ 2 = 0 := le_antisymm
        ((Finset.single_le_sum (fun s _ ↦ sq_nonneg (x s)) (Finset.mem_univ r)).trans hle)
        (sq_nonneg (x r))
      simpa using sq_eq_zero_iff.mp hr)
  have hφ₁ :
      IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 4) ↦ eval (x : Fin 4 → ℝ) φ₁) := by
    rw [isSubsysPosDefOn_iff]
    refine ⟨mem_univ _, by simp [φ₁], fun x _ hne ↦ ?_⟩
    have hp := (isSubsysPosDefOn_iff.mp hp_pos).2.2 x (mem_univ _) hne
    rw [show φ₁ = C (3 / 8 : ℝ) * p by rfl, map_mul, eval_C]; linarith
  have hφ₂ :
      IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 4) ↦ eval (x : Fin 4 → ℝ) φ₂) := by
    rw [isSubsysPosDefOn_iff]
    refine ⟨mem_univ _, by simp [φ₂, vdpIsoPhi2_def], fun x _ hne ↦ ?_⟩
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 2, x 3]
    have hne12 : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hne (by
        ext r; fin_cases r
        · exact congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)).toFun hboth.1) 0
        · exact congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)).toFun hboth.1) 1
        · exact congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)).toFun hboth.2) 0
        · exact congrFun (congrArg (WithLp.equiv 2 (Fin 2 → ℝ)).toFun hboth.2) 1)
    have hp1 := vdpIsoPhi2_posDef hμ₁.2
    have hp2 := vdpIsoPhi2_posDef hμ₂.2
    have hnn1 : 0 ≤ eval (x₁ : Fin 2 → ℝ) (vdpIsoPhi2 μ₁) := by
      rcases eq_or_ne x₁ 0 with h0 | hne1
      · simp [h0, vdpIsoPhi2_def]
      · exact ((isSubsysPosDefOn_iff.mp hp1).2.2 x₁ (mem_univ _) hne1).le
    have hnn2 : 0 ≤ eval (x₂ : Fin 2 → ℝ) (vdpIsoPhi2 μ₂) := by
      rcases eq_or_ne x₂ 0 with h0 | hne2
      · simp [h0, vdpIsoPhi2_def]
      · exact ((isSubsysPosDefOn_iff.mp hp2).2.2 x₂ (mem_univ _) hne2).le
    have hev : eval (x : Fin 4 → ℝ) φ₂ =
        (1 / 4 : ℝ) * (eval (x₁ : Fin 2 → ℝ) (vdpIsoPhi2 μ₁) +
          eval (x₂ : Fin 2 → ℝ) (vdpIsoPhi2 μ₂)) := by
      simp only [φ₂, map_mul, map_add, eval_rename, eval_C]
      congr 1; congr 1 <;> refine congrArg (eval · _) (funext fun t ↦ by fin_cases t <;> rfl)
    rw [hev]
    rcases hne12 with h1 | h2
    · linarith [(isSubsysPosDefOn_iff.mp hp1).2.2 x₁ (mem_univ _) h1]
    · linarith [(isSubsysPosDefOn_iff.mp hp2).2.2 x₂ (mem_univ _) h2]
  have hV_qm : V - φ₁ ∈ Q := by
    have hs1 := isSumSq_rename (Fin.castAdd 2) (vdpIsoLyap_sub_sq_isSumSq μ₁)
    have hs2 := isSumSq_rename (Fin.natAdd 2) (vdpIsoLyap_sub_sq_isSumSq μ₂)
    have heq : V - φ₁ =
        rename (Fin.castAdd 2) (vdpIsoLyap μ₁ - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) +
        rename (Fin.natAdd 2) (vdpIsoLyap μ₂ - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) := by
      apply MvPolynomial.funext; intro y
      simp only [V, φ₁, Fin.sum_univ_four, map_add, map_sub, map_mul, map_pow,
        eval_rename, eval_C, eval_X]
      simp [vdpIsoLyap_def, Function.comp_def]; ring
    rw [heq]; exact hqm.mem_of_isSumSq (hs1.add hs2)
  have hlift_iso (g0 : Fin 2 → Fin 4) (hg0 : g0 0 ≠ g0 1) (μ : ℝ) (hμ : μ ∈ Ioo (-2 : ℝ) 0) :
      rename g0 (-polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) - vdpIsoPhi2 μ) ∈ Q := by
    have hsub := vdpOsc_lieDeriv_mem_quadraticModuleClosure hμ
    rw [AddSubmonoid.mem_quadraticModuleClosure_singleton_iff] at hsub
    obtain ⟨s₀, s₁, hs₀, hs₁, heq⟩ := hsub
    rw [heq, map_add, map_mul]
    refine AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq (isSumSq_rename g0 hs₀)) ?_
    rw [map_sub, rename_C, map_add, map_pow, map_pow, rename_X, rename_X]
    have hrem_mem : C (1 / 2 : ℝ) - (X (g0 0) ^ 2 + X (g0 1) ^ 2) ∈ Q := by
      let rem := ∑ r : Fin 4,
        if r = g0 0 ∨ r = g0 1 then (0 : MvPolynomial (Fin 4) ℝ) else X r ^ 2
      have hrem_sos : IsSumSq rem := by
        refine Finset.sum_induction _ IsSumSq (fun _ _ ha hb ↦ ha.add hb) .zero fun r _ ↦ ?_
        split_ifs <;> [exact .zero; exact (IsSquare.sq (X r)).isSumSq]
      have hgen : C (1 / 2 : ℝ) - (X (g0 0) ^ 2 + X (g0 1) ^ 2) = (C (1 / 2 : ℝ) - p) + rem := by
        apply MvPolynomial.funext; intro y
        have hsum_rem : eval y rem + (y (g0 0) ^ 2 + y (g0 1) ^ 2) = ∑ r : Fin 4, y r ^ 2 := by
          simp only [rem, map_sum, apply_ite, map_zero, map_pow, eval_X]
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
          have hfilt : (Finset.univ.filter (fun r : Fin 4 ↦ ¬(r = g0 0 ∨ r = g0 1))) =
              (Finset.univ.erase (g0 0)).erase (g0 1) := by
            ext r; simp [and_comm]
          rw [hfilt, add_comm (y (g0 0) ^ 2) (y (g0 1) ^ 2), ← add_assoc,
            Finset.sum_erase_add _ (fun r ↦ y r ^ 2)
              (Finset.mem_erase.mpr ⟨hg0.symm, Finset.mem_univ _⟩),
            Finset.sum_erase_add _ (fun r ↦ y r ^ 2) (Finset.mem_univ _)]
        simp only [p, map_add, map_sub, map_sum, map_pow, eval_C, eval_X]
        linarith
      rw [hgen]
      exact AddSubmonoid.add_mem _ (subset_quadraticModuleClosure _ rfl)
        (hqm.mem_of_isSumSq hrem_sos)
    have hmul : ∀ a b : MvPolynomial (Fin 4) ℝ, IsSumSq a → b ∈ Q → a * b ∈ Q := by
      intro a b ha hb
      induction ha with
      | zero => simp
      | @sq_add u v _ ih =>
        rw [add_mul, ← sq]; exact AddSubmonoid.add_mem _ (hqm.sq_mul_mem u hb) ih
    exact hmul _ _ (isSumSq_rename g0 hs₁) hrem_mem
  have h1_iso := hlift_iso (Fin.castAdd 2) (by decide) μ₁ hμ₁
  have h2_iso := hlift_iso (Fin.natAdd 2) (by decide) μ₂ hμ₂
  have hlb1 := vdp_iso_phi2_sub_c_mem_qm hμ₁ (Fin.castAdd 2) (C (1 / 2 : ℝ) - p) rfl
  have hlb2 := vdp_iso_phi2_sub_c_mem_qm hμ₂ (Fin.natAdd 2) (C (1 / 2 : ℝ) - p) rfl
  have hmul_c (r : ℝ) (hr : 0 ≤ r) (q : MvPolynomial (Fin 4) ℝ) (hq : q ∈ Q) :
      C r * q ∈ Q := by
    have hr_sq : (C r : MvPolynomial (Fin 4) ℝ) = (C (Real.sqrt r)) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt hr]
    rw [hr_sq]; exact hqm.sq_mul_mem _ hq
  have hcpl (i₀ i₁ j₁ : Fin 4)
      (c_i ζ : ℝ) (hc_i_sq : c_i ^ 2 ≤ 1 / 16) (hζ : |ζ| ≤ (c₁ ⊓ c₂) / 8) :
      let m := c₁ ⊓ c₂
      C (m / 16) * (X i₀ ^ 2 + X i₁ ^ 2) + C (m / 16) * X j₁ ^ 2 +
        (X i₁ + C c_i * X i₀) * (X i₀ * (C ζ * X j₁)) ∈ Q := by
    intro m
    let t := Real.sqrt (m / 32)
    have hm_pos : 0 < m := hc_min
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = m / 32 := Real.sq_sqrt (by positivity)
    have hζ_sq : ζ ^ 2 ≤ m ^ 2 / 64 := by
      have habs : |ζ| ^ 2 ≤ (m / 8) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ζ]) hζ
      rw [sq_abs] at habs; linarith
    have hrem_coef : 0 ≤ m / 16 - ζ ^ 2 / (8 * (m / 32)) := by
      have hdiv : ζ ^ 2 / (8 * (m / 32)) ≤ m / 16 := by
        rw [show 8 * (m / 32) = m / 4 by ring, div_le_iff₀ (by positivity)]; linarith
      linarith
    let s_mix := C t * (X i₁ + C c_i * X i₀) + C (ζ / (2 * t)) * X i₀ * X j₁
    let s_sub := C (Real.sqrt (m / 32)) * (X i₁ - C c_i * X i₀)
    let s_x0 := C (Real.sqrt (m / 16 * (1 - c_i ^ 2))) * X i₀
    let s_j1 := C (Real.sqrt (m / 16 - ζ ^ 2 / (8 * t ^ 2))) * X j₁
    let rem_i₀ : MvPolynomial (Fin 4) ℝ :=
      ∑ r : Fin 4, if r = i₀ then (0 : MvPolynomial (Fin 4) ℝ) else X r ^ 2
    have hrem_sos : IsSumSq rem_i₀ := by
      refine Finset.sum_induction _ IsSumSq (fun _ _ ha hb ↦ ha.add hb) .zero fun r _ ↦ ?_
      split_ifs <;> [exact .zero; exact (IsSquare.sq (X r)).isSumSq]
    let s_fac := C (Real.sqrt (ζ ^ 2 / (4 * t ^ 2))) * X j₁
    have h_sos_sum : IsSumSq (s_mix ^ 2 + s_sub ^ 2 + s_x0 ^ 2 + s_j1 ^ 2 + s_fac ^ 2 * rem_i₀) :=
      ((((IsSquare.sq s_mix).isSumSq.add (IsSquare.sq s_sub).isSumSq).add
        (IsSquare.sq s_x0).isSumSq).add (IsSquare.sq s_j1).isSumSq).add
        ((IsSquare.sq s_fac).isSumSq.mul hrem_sos)
    have h_id : C (m / 16) * (X i₀ ^ 2 + X i₁ ^ 2) + C (m / 16) * X j₁ ^ 2 +
        (X i₁ + C c_i * X i₀) * (X i₀ * (C ζ * X j₁)) =
        (s_mix ^ 2 + s_sub ^ 2 + s_x0 ^ 2 + s_j1 ^ 2 + s_fac ^ 2 * rem_i₀) +
          s_fac ^ 2 * (C (1 / 2 : ℝ) - p) := by
      apply MvPolynomial.funext; intro y
      have hrem_ev : eval y rem_i₀ + y i₀ ^ 2 = ∑ r : Fin 4, y r ^ 2 := by
        simp only [rem_i₀, map_sum, apply_ite, map_zero, map_pow, eval_X]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have hfilt : (Finset.univ.filter (fun r : Fin 4 ↦ r ≠ i₀)) = Finset.univ.erase i₀ := by
          ext r; simp
        rw [hfilt, Finset.sum_erase_add _ (fun r ↦ y r ^ 2) (Finset.mem_univ i₀)]
      simp only [s_mix, s_sub, s_x0, s_j1, s_fac, p, map_add, map_sub, map_mul, map_pow,
        map_sum, eval_C, eval_X]
      simp_rw [mul_pow]
      rw [Real.sq_sqrt (by positivity),
        Real.sq_sqrt (mul_nonneg (by positivity) (by linarith)),
        Real.sq_sqrt hrem_coef,
        Real.sq_sqrt (by positivity), ← hrem_ev]
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hm_ne : m ≠ 0 := hm_pos.ne'
      field_simp [ht_ne, hm_ne]
      rw [ht_sq]; ring
    rw [h_id]
    exact AddSubmonoid.add_mem _ (hqm.mem_of_isSumSq h_sos_sum)
      (hqm.sq_mul_mem s_fac (subset_quadraticModuleClosure _ rfl))
  have hc₁_sq : c₁ ^ 2 ≤ 1 / 16 := by have h := vdp_c_sq_bound a₁; dsimp [c₁]; linarith
  have hc₂_sq : c₂ ^ 2 ≤ 1 / 16 := by have h := vdp_c_sq_bound a₂; dsimp [c₂]; linarith
  have hcpl1 := hcpl 0 1 3 c₁ (-ζ₁₂) hc₁_sq (by simpa only [abs_neg] using hζ₁₂)
  have hcpl2 := hcpl 2 3 1 c₂ (-ζ₂₁) hc₂_sq (by simpa only [abs_neg] using hζ₂₁)
  have hcomb_1 : C (3 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 μ₁) -
      C (c₁ / 4) * (X 0 ^ 2 + X 1 ^ 2)) ∈ Q := hmul_c _ (by norm_num) _ hlb1
  have hcomb_2 : C (3 / 4 : ℝ) * (rename (Fin.natAdd 2) (vdpIsoPhi2 μ₂) -
      C (c₂ / 4) * (X 2 ^ 2 + X 3 ^ 2)) ∈ Q := hmul_c _ (by norm_num) _ hlb2
  have hrem_quad : IsSumSq (C (3 / 16 * c₁ - (c₁ ⊓ c₂) / 16) * (X (0 : Fin 4) ^ 2 + X 1 ^ 2) +
      C (3 / 16 * c₂ - (c₁ ⊓ c₂) / 16) * (X 2 ^ 2 + X 3 ^ 2) -
      C ((c₁ ⊓ c₂) / 16) * X 3 ^ 2 - C ((c₁ ⊓ c₂) / 16) * X 1 ^ 2) := by
    have hcoef1 : 0 ≤ 3 / 16 * c₁ - (c₁ ⊓ c₂) / 8 := by linarith [min_le_left c₁ c₂, hc_min]
    have hcoef2 : 0 ≤ 3 / 16 * c₂ - (c₁ ⊓ c₂) / 8 := by linarith [min_le_right c₁ c₂, hc_min]
    have hcoef1_0 : 0 ≤ 3 / 16 * c₁ - (c₁ ⊓ c₂) / 16 := by linarith
    have hcoef2_0 : 0 ≤ 3 / 16 * c₂ - (c₁ ⊓ c₂) / 16 := by linarith
    let s0 : MvPolynomial (Fin 4) ℝ := C (Real.sqrt (3 / 16 * c₁ - (c₁ ⊓ c₂) / 16)) * X 0
    let s1 : MvPolynomial (Fin 4) ℝ := C (Real.sqrt (3 / 16 * c₁ - (c₁ ⊓ c₂) / 8)) * X 1
    let s2 : MvPolynomial (Fin 4) ℝ := C (Real.sqrt (3 / 16 * c₂ - (c₁ ⊓ c₂) / 16)) * X 2
    let s3 : MvPolynomial (Fin 4) ℝ := C (Real.sqrt (3 / 16 * c₂ - (c₁ ⊓ c₂) / 8)) * X 3
    have heq : C (3 / 16 * c₁ - (c₁ ⊓ c₂) / 16) * (X (0 : Fin 4) ^ 2 + X 1 ^ 2) +
        C (3 / 16 * c₂ - (c₁ ⊓ c₂) / 16) * (X 2 ^ 2 + X 3 ^ 2) -
        C ((c₁ ⊓ c₂) / 16) * X 3 ^ 2 - C ((c₁ ⊓ c₂) / 16) * X 1 ^ 2 =
        s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := by
      apply MvPolynomial.funext; intro y
      simp only [s0, s1, s2, s3, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
      simp_rw [mul_pow]
      rw [Real.sq_sqrt hcoef1_0, Real.sq_sqrt hcoef1, Real.sq_sqrt hcoef2_0, Real.sq_sqrt hcoef2]
      ring
    rw [heq]
    exact (((IsSquare.sq s0).isSumSq.add (IsSquare.sq s1).isSumSq).add
      (IsSquare.sq s2).isSumSq).add (IsSquare.sq s3).isSumSq
  rw [isSubsysInitLyapunovSOS_def]
  refine ⟨by norm_num, by simp [V, vdpIsoLyap_def], ?_, hφ₁, hφ₂, hp_pos, hV_qm, ?_⟩
  · intro r; fin_cases r <;> simp [f]
  · have h_tot : (-∑ r : Fin 4, pderiv r V * f r) - φ₂ =
        (rename (Fin.castAdd 2) (-polyLieDeriv (vdpIsoLyap μ₁) (vdpOscField μ₁) - vdpIsoPhi2 μ₁) +
         rename (Fin.natAdd 2) (-polyLieDeriv (vdpIsoLyap μ₂) (vdpOscField μ₂) - vdpIsoPhi2 μ₂)) +
        (C (3 / 4 : ℝ) * (rename (Fin.castAdd 2) (vdpIsoPhi2 μ₁) -
          C (c₁ / 4) * (X 0 ^ 2 + X 1 ^ 2)) +
         C (3 / 4 : ℝ) * (rename (Fin.natAdd 2) (vdpIsoPhi2 μ₂) -
          C (c₂ / 4) * (X 2 ^ 2 + X 3 ^ 2))) +
        ((C ((c₁ ⊓ c₂) / 16) * (X 0 ^ 2 + X 1 ^ 2) + C ((c₁ ⊓ c₂) / 16) * X 3 ^ 2 +
          (X 1 + C c₁ * X 0) * (X 0 * (C (-ζ₁₂) * X 3))) +
         (C ((c₁ ⊓ c₂) / 16) * (X 2 ^ 2 + X 3 ^ 2) + C ((c₁ ⊓ c₂) / 16) * X 1 ^ 2 +
          (X 3 + C c₂ * X 2) * (X 2 * (C (-ζ₂₁) * X 1)))) +
        (C (3 / 16 * c₁ - (c₁ ⊓ c₂) / 16) * (X 0 ^ 2 + X 1 ^ 2) +
         C (3 / 16 * c₂ - (c₁ ⊓ c₂) / 16) * (X 2 ^ 2 + X 3 ^ 2) -
         C ((c₁ ⊓ c₂) / 16) * X 3 ^ 2 - C ((c₁ ⊓ c₂) / 16) * X 1 ^ 2) := by
      apply MvPolynomial.funext; intro y
      rw [map_sub, map_neg, map_sum, Fin.sum_univ_four]
      have hp0 : eval y (pderiv 0 V) = y 0 + c₁ * y 1 := by
        simp [V, vdpIsoLyap_def, c₁, a₁]; ring
      have hp1 : eval y (pderiv 1 V) = y 1 + c₁ * y 0 := by
        simp [V, vdpIsoLyap_def, c₁, a₁]
      have hp2 : eval y (pderiv 2 V) = y 2 + c₂ * y 3 := by
        simp [V, vdpIsoLyap_def, c₂, a₂]; ring
      have hp3 : eval y (pderiv 3 V) = y 3 + c₂ * y 2 := by
        simp [V, vdpIsoLyap_def, c₂, a₂]
      simp only [map_mul, hp0, hp1, hp2, hp3, f, φ₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_add, map_sub, map_neg, map_one, map_pow, eval_rename, eval_C, eval_X,
        eval_polyLieDeriv, Fin.sum_univ_two]
      rw [pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one,
        pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one]
      simp only [vdpOscField_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
        map_one, map_mul, map_pow, eval_C, eval_X, Function.comp_def]
      dsimp [c₁, a₁, c₂, a₂]; ring
    rw [h_tot]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
      (AddSubmonoid.add_mem _ h1_iso h2_iso) (AddSubmonoid.add_mem _ hcomb_1 hcomb_2))
      (AddSubmonoid.add_mem _ hcpl1 hcpl2)) (hqm.mem_of_isSumSq hrem_quad)

/-- **Initial isolated SOS Lyapunov certification for all seven Van der Pol subsystems**: when
`μ j ∈ (-2, 0)` for all `j` and the internal couplings inside the paired subsystems `S_2` and `S_4`
satisfy the damping margin, every subsystem `i : Fin 7` satisfies `IsSubsysInitLyapunovSOS` on
`{y | ∑ r, y_r^2 ≤ 1 / 2}`. -/
theorem vdpSubsysV_isSubsysInitLyapunovSOS {μ : Fin 9 → ℝ} {ζ : Matrix (Fin 9) (Fin 9) ℝ}
    (hμ : ∀ j : Fin 9, μ j ∈ Ioo (-2 : ℝ) 0)
    (hζ12 : |ζ 1 2| ≤ ((-μ 1) / (4 + (-μ 1) ^ 2) ⊓ (-μ 2) / (4 + (-μ 2) ^ 2)) / 8)
    (hζ21 : |ζ 2 1| ≤ ((-μ 1) / (4 + (-μ 1) ^ 2) ⊓ (-μ 2) / (4 + (-μ 2) ^ 2)) / 8)
    (hζ45 : |ζ 4 5| ≤ ((-μ 4) / (4 + (-μ 4) ^ 2) ⊓ (-μ 5) / (4 + (-μ 5) ^ 2)) / 8)
    (hζ54 : |ζ 5 4| ≤ ((-μ 4) / (4 + (-μ 4) ^ 2) ⊓ (-μ 5) / (4 + (-μ 5) ^ 2)) / 8)
    (i : Fin 7) :
    IsSubsysInitLyapunovSOS (vdpSubsysV μ i) (vdpSubsysF μ ζ i)
      (C (3 / 8 : ℝ) * ∑ r : Fin (vdpNDim i), X r ^ 2)
      (vdpSubsysPhi2 μ i) (∑ r : Fin (vdpNDim i), X r ^ 2) (1 / 2) := by
  have hr2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := by decide
  have hr4 : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf0 : vdpSubsysF μ ζ 0 = vdpOscField (μ 0) := by
      funext r; rcases hr2 r with rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (0 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 0) = ∅ := by
          decide
        rw [vdpSubsysF_def, vdpOscField_def]
        change C (μ 0) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (0 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 0),
              C (ζ 0 k) * X (vdpLocalCoord 0 k 1) = C (μ 0) * X 1 * (1 - X 0 ^ 2) - X 0
        rw [hf, Finset.sum_empty, mul_zero, add_zero]
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 0) (vdpSubsysF μ ζ 0)
      (C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2) (vdpSubsysPhi2 μ 0) (∑ r : Fin 2, X r ^ 2) (1 / 2)
    simpa only [vdpSubsysV_zero, vdpSubsysPhi2_def, hf0, Fin.sum_univ_two] using
      vdp_2d_init_sos (hμ 0)
  · have hf1 : vdpSubsysF μ ζ 1 =
        ![X 1, C (μ 1) * X 1 * (1 - X 0 ^ 2) - X 0 + X 0 * (C (ζ 1 2) * X 3),
          X 3, C (μ 2) * X 3 * (1 - X 2 ^ 2) - X 2 + X 2 * (C (ζ 2 1) * X 1)] := by
      funext r; rcases hr4 r with rfl | rfl | rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (1 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 1) = {2} := by
          decide
        rw [vdpSubsysF_def]
        change C (μ 1) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (1 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 1),
              C (ζ 1 k) * X (vdpLocalCoord 1 k 1) =
          C (μ 1) * X 1 * (1 - X 0 ^ 2) - X 0 + X 0 * (C (ζ 1 2) * X 3)
        rw [hf, Finset.sum_singleton]; rfl
      · rfl
      · have hf : (Finset.univ.erase (2 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 1) = {1} := by
          decide
        rw [vdpSubsysF_def]
        change C (μ 2) * X 3 * (1 - X 2 ^ 2) - X 2 +
            X 2 * ∑ k ∈ (Finset.univ.erase (2 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 1),
              C (ζ 2 k) * X (vdpLocalCoord 1 k 1) =
          C (μ 2) * X 3 * (1 - X 2 ^ 2) - X 2 + X 2 * (C (ζ 2 1) * X 1)
        rw [hf, Finset.sum_singleton]; rfl
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 1) (vdpSubsysF μ ζ 1)
      (C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2) (vdpSubsysPhi2 μ 1) (∑ r : Fin 4, X r ^ 2) (1 / 2)
    rw [hf1]; exact vdp_4d_coupled_init_sos (hμ 1) (hμ 2) hζ12 hζ21
  · have hf2 : vdpSubsysF μ ζ 2 = vdpOscField (μ 3) := by
      funext r; rcases hr2 r with rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (3 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 2) = ∅ := by
          decide
        rw [vdpSubsysF_def, vdpOscField_def]
        change C (μ 3) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (3 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 2),
              C (ζ 3 k) * X (vdpLocalCoord 2 k 1) = C (μ 3) * X 1 * (1 - X 0 ^ 2) - X 0
        rw [hf, Finset.sum_empty, mul_zero, add_zero]
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 2) (vdpSubsysF μ ζ 2)
      (C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2) (vdpSubsysPhi2 μ 2) (∑ r : Fin 2, X r ^ 2) (1 / 2)
    simpa only [vdpSubsysV_two, vdpSubsysPhi2_def, hf2, Fin.sum_univ_two] using
      vdp_2d_init_sos (hμ 3)
  · have hf3 : vdpSubsysF μ ζ 3 =
        ![X 1, C (μ 4) * X 1 * (1 - X 0 ^ 2) - X 0 + X 0 * (C (ζ 4 5) * X 3),
          X 3, C (μ 5) * X 3 * (1 - X 2 ^ 2) - X 2 + X 2 * (C (ζ 5 4) * X 1)] := by
      funext r; rcases hr4 r with rfl | rfl | rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (4 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 3) = {5} := by
          decide
        rw [vdpSubsysF_def]
        change C (μ 4) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (4 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 3),
              C (ζ 4 k) * X (vdpLocalCoord 3 k 1) =
          C (μ 4) * X 1 * (1 - X 0 ^ 2) - X 0 + X 0 * (C (ζ 4 5) * X 3)
        rw [hf, Finset.sum_singleton]; rfl
      · rfl
      · have hf : (Finset.univ.erase (5 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 3) = {4} := by
          decide
        rw [vdpSubsysF_def]
        change C (μ 5) * X 3 * (1 - X 2 ^ 2) - X 2 +
            X 2 * ∑ k ∈ (Finset.univ.erase (5 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 3),
              C (ζ 5 k) * X (vdpLocalCoord 3 k 1) =
          C (μ 5) * X 3 * (1 - X 2 ^ 2) - X 2 + X 2 * (C (ζ 5 4) * X 1)
        rw [hf, Finset.sum_singleton]; rfl
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 3) (vdpSubsysF μ ζ 3)
      (C (3 / 8 : ℝ) * ∑ r : Fin 4, X r ^ 2) (vdpSubsysPhi2 μ 3) (∑ r : Fin 4, X r ^ 2) (1 / 2)
    rw [hf3]; exact vdp_4d_coupled_init_sos (hμ 4) (hμ 5) hζ45 hζ54
  · have hf4 : vdpSubsysF μ ζ 4 = vdpOscField (μ 6) := by
      funext r; rcases hr2 r with rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (6 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 4) = ∅ := by
          decide
        rw [vdpSubsysF_def, vdpOscField_def]
        change C (μ 6) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (6 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 4),
              C (ζ 6 k) * X (vdpLocalCoord 4 k 1) = C (μ 6) * X 1 * (1 - X 0 ^ 2) - X 0
        rw [hf, Finset.sum_empty, mul_zero, add_zero]
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 4) (vdpSubsysF μ ζ 4)
      (C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2) (vdpSubsysPhi2 μ 4) (∑ r : Fin 2, X r ^ 2) (1 / 2)
    simpa only [vdpSubsysV_four, vdpSubsysPhi2_def, hf4, Fin.sum_univ_two] using
      vdp_2d_init_sos (hμ 6)
  · have hf5 : vdpSubsysF μ ζ 5 = vdpOscField (μ 7) := by
      funext r; rcases hr2 r with rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (7 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 5) = ∅ := by
          decide
        rw [vdpSubsysF_def, vdpOscField_def]
        change C (μ 7) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (7 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 5),
              C (ζ 7 k) * X (vdpLocalCoord 5 k 1) = C (μ 7) * X 1 * (1 - X 0 ^ 2) - X 0
        rw [hf, Finset.sum_empty, mul_zero, add_zero]
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 5) (vdpSubsysF μ ζ 5)
      (C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2) (vdpSubsysPhi2 μ 5) (∑ r : Fin 2, X r ^ 2) (1 / 2)
    simpa only [vdpSubsysV_five, vdpSubsysPhi2_def, hf5, Fin.sum_univ_two] using
      vdp_2d_init_sos (hμ 7)
  · have hf6 : vdpSubsysF μ ζ 6 = vdpOscField (μ 8) := by
      funext r; rcases hr2 r with rfl | rfl
      · rfl
      · have hf : (Finset.univ.erase (8 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 6) = ∅ := by
          decide
        rw [vdpSubsysF_def, vdpOscField_def]
        change C (μ 8) * X 1 * (1 - X 0 ^ 2) - X 0 +
            X 0 * ∑ k ∈ (Finset.univ.erase (8 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 6),
              C (ζ 8 k) * X (vdpLocalCoord 6 k 1) = C (μ 8) * X 1 * (1 - X 0 ^ 2) - X 0
        rw [hf, Finset.sum_empty, mul_zero, add_zero]
    change IsSubsysInitLyapunovSOS (vdpSubsysV μ 6) (vdpSubsysF μ ζ 6)
      (C (3 / 8 : ℝ) * ∑ r : Fin 2, X r ^ 2) (vdpSubsysPhi2 μ 6) (∑ r : Fin 2, X r ^ 2) (1 / 2)
    simpa only [vdpSubsysV_six, vdpSubsysPhi2_def, hf6, Fin.sum_univ_two] using
      vdp_2d_init_sos (hμ 8)

end SubsystemLyapunov

/-! ### 3. Oscillator-Level Lie-Derivative Formula and Isolated Dissipation Bound -/

section OscillatorDecomposition

/-- Extract the two-dimensional coordinate pair `(x_{j,0}, x_{j,1})` of oscillator `j` from a
7-subsystem state `x`. -/
noncomputable def vdpOscPair (x : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i))) (j : Fin 9) :
    Fin 2 → ℝ :=
  fun c ↦ vdpStateEquiv x (j, c)

/-- Definitional formula for `vdpOscPair`. -/
theorem vdpOscPair_def (x : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)))
    (j : Fin 9) (c : Fin 2) :
    vdpOscPair x j c = x (vdpOscToIdx (j, c)) := by rfl

@[simp, grind =]
theorem vdpOscPair_apply (x : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)))
    (j : Fin 9) (c : Fin 2) :
    vdpOscPair x j c = x (vdpOscToIdx (j, c)) := by rfl

/-- Evaluating `vdpSubsysV μ i` on `subsysProj vdpNDim i x` equals the sum of `vdpIsoLyap (μ j)`
over the oscillators `j` belonging to subsystem `i`. -/
theorem eval_vdpSubsysV_eq_sum_osc (μ : Fin 9 → ℝ) (i : Fin 7)
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))) :
    eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpSubsysV μ i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i),
        eval (vdpOscPair x j) (vdpIsoLyap (μ j)) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 0) = {0} := by decide
    rw [hf, Finset.sum_singleton, vdpSubsysV_zero]
    exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 1) = {1, 2} := by decide
    rw [hf, Finset.sum_pair (by decide), vdpSubsysV_one, map_add, eval_rename, eval_rename]
    congr 1 <;> exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 2) = {3} := by decide
    rw [hf, Finset.sum_singleton, vdpSubsysV_two]
    exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 3) = {4, 5} := by decide
    rw [hf, Finset.sum_pair (by decide), vdpSubsysV_three, map_add, eval_rename, eval_rename]
    congr 1 <;> exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 4) = {6} := by decide
    rw [hf, Finset.sum_singleton, vdpSubsysV_four]
    exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 5) = {7} := by decide
    rw [hf, Finset.sum_singleton, vdpSubsysV_five]
    exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 6) = {8} := by decide
    rw [hf, Finset.sum_singleton, vdpSubsysV_six]
    exact congrArg (eval · _) (funext fun c ↦ by fin_cases c <;> rfl)

/-- Squared norm of `subsysProj vdpNDim i x` equals the sum of oscillator squared coordinates over
`vdpSubsysOf j = i`. -/
theorem sum_sq_subsysProj_eq_sum_osc (i : Fin 7)
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))) :
    ∑ r : Fin (vdpNDim i), (subsysProj vdpNDim i x r) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i),
        (vdpOscPair x j 0 ^ 2 + vdpOscPair x j 1 ^ 2) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 0) = {0} := by decide
    rw [hf, Finset.sum_singleton]; exact Fin.sum_univ_two _
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 1) = {1, 2} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    change ∑ r : Fin 4, (subsysProj vdpNDim 1 x r) ^ 2 = _
    rw [Fin.sum_univ_four, vdpOscPair_def, vdpOscPair_def, vdpOscPair_def, vdpOscPair_def]
    change x ⟨1, 0⟩ ^ 2 + x ⟨1, 1⟩ ^ 2 + x ⟨1, 2⟩ ^ 2 + x ⟨1, 3⟩ ^ 2 =
      (x ⟨1, 0⟩ ^ 2 + x ⟨1, 1⟩ ^ 2) + (x ⟨1, 2⟩ ^ 2 + x ⟨1, 3⟩ ^ 2)
    ring
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 2) = {3} := by decide
    rw [hf, Finset.sum_singleton]; exact Fin.sum_univ_two _
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 3) = {4, 5} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    change ∑ r : Fin 4, (subsysProj vdpNDim 3 x r) ^ 2 = _
    rw [Fin.sum_univ_four, vdpOscPair_def, vdpOscPair_def, vdpOscPair_def, vdpOscPair_def]
    change x ⟨3, 0⟩ ^ 2 + x ⟨3, 1⟩ ^ 2 + x ⟨3, 2⟩ ^ 2 + x ⟨3, 3⟩ ^ 2 =
      (x ⟨3, 0⟩ ^ 2 + x ⟨3, 1⟩ ^ 2) + (x ⟨3, 2⟩ ^ 2 + x ⟨3, 3⟩ ^ 2)
    ring
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 4) = {6} := by decide
    rw [hf, Finset.sum_singleton]; exact Fin.sum_univ_two _
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 5) = {7} := by decide
    rw [hf, Finset.sum_singleton]; exact Fin.sum_univ_two _
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 6) = {8} := by decide
    rw [hf, Finset.sum_singleton]; exact Fin.sum_univ_two _

/-- Oscillator-level decomposition of `ctrlLieDeriv` on the 7-subsystem Van der Pol network into
isolated Van der Pol Lie derivatives, inter- and intra-oscillator velocity couplings, and local
feedback contributions. -/
theorem eval_ctrlLieDeriv_vdpSubsys (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (K : ∀ i : Fin 7, Fin (vdpNDim i) → MvPolynomial (Fin (vdpNDim i)) ℝ)
    (i : Fin 7) (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
        (ctrlLieDeriv (vdpSubsysV μ) (vdpSubsysF μ ζ) (vdpSubsysG ζ) K i) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = i),
        (eval (vdpOscPair x j) (polyLieDeriv (vdpIsoLyap (μ j)) (vdpOscField (μ j))) +
          (vdpOscPair x j 1 + (-μ j) / (4 + (-μ j) ^ 2) * vdpOscPair x j 0) *
            (vdpOscPair x j 0 * ∑ k ∈ Finset.univ.erase j, ζ j k * vdpOscPair x k 1))) +
      ∑ r : Fin (vdpNDim i),
        eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (pderiv r (vdpSubsysV μ i)) *
          eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (K i r) := by
  rw [eval_ctrlLieDeriv]
  simp only [ctrlSubsys_eq_subsysProj]
  have hsplit : ∑ r : Fin (vdpNDim i),
      eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (pderiv r (vdpSubsysV μ i)) *
        (eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpSubsysF μ ζ i r) +
          eval (x : (Σ l, Fin (vdpNDim l)) → ℝ) (vdpSubsysG ζ i r) +
          eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (K i r)) =
      (∑ r : Fin (vdpNDim i),
        eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (pderiv r (vdpSubsysV μ i)) *
          (vdpFullEval μ ζ (vdpStateEquiv x) (vdpIdxToOsc ⟨i, r⟩))) +
      ∑ r : Fin (vdpNDim i),
        eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (pderiv r (vdpSubsysV μ i)) *
          eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (K i r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq := congrArg (fun z : EuclideanSpace ℝ (Fin 9 × Fin 2) ↦ z (vdpIdxToOsc ⟨i, r⟩))
      (vdpFullEval_eq_fullInterconnectedEval μ ζ x)
    rw [vdpStateEquiv_apply, show vdpOscToIdx (vdpIdxToOsc ⟨i, r⟩) = ⟨i, r⟩ from
      vdpIdxEquiv.left_inv ⟨i, r⟩, fullInterconnectedEval_apply] at heq
    rw [heq]; ring
  rw [hsplit]
  congr 1
  have hiso (j : Fin 9) :
      (vdpOscPair x j 0 + (-μ j) / (4 + (-μ j) ^ 2) * vdpOscPair x j 1) *
        vdpFullEval μ ζ (vdpStateEquiv x) (j, 0) +
      (vdpOscPair x j 1 + (-μ j) / (4 + (-μ j) ^ 2) * vdpOscPair x j 0) *
        vdpFullEval μ ζ (vdpStateEquiv x) (j, 1) =
      eval (vdpOscPair x j) (polyLieDeriv (vdpIsoLyap (μ j)) (vdpOscField (μ j))) +
        (vdpOscPair x j 1 + (-μ j) / (4 + (-μ j) ^ 2) * vdpOscPair x j 0) *
          (vdpOscPair x j 0 * ∑ k ∈ Finset.univ.erase j, ζ j k * vdpOscPair x k 1) := by
    rw [vdpFullEval_apply, vdpFullEval_apply, vdpFullField_zero_comp, vdpFullField_one_comp,
      eval_polyLieDeriv, Fin.sum_univ_two, pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one]
    simp only [vdpOscField_def, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
      map_one, map_mul, map_pow, map_sum, eval_C, eval_X, vdpStateEquiv_apply, vdpOscPair_apply]
    ring
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 0) = {0} := by decide
    rw [hf, Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_zero, pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one,
      show vdpIdxToOsc ⟨0, 0⟩ = (0, 0) from rfl, show vdpIdxToOsc ⟨0, 1⟩ = (0, 1) from rfl]
    have hp : (subsysProj vdpNDim 0 x : Fin 2 → ℝ) = vdpOscPair x 0 :=
      funext fun c ↦ by fin_cases c <;> rfl
    rw [hp]; simp only [map_add, map_mul, eval_C, eval_X]; exact hiso 0
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 1) = {1, 2} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    change ∑ r : Fin 4, _ = _
    rw [Fin.sum_univ_four]
    have hp0 : eval (subsysProj vdpNDim 1 x : Fin 4 → ℝ) (pderiv 0 (vdpSubsysV μ 1)) =
        vdpOscPair x 1 0 + (-μ 1) / (4 + (-μ 1) ^ 2) * vdpOscPair x 1 1 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨1, 0⟩ + (-μ 1) / (4 + (-μ 1) ^ 2) * x ⟨1, 1⟩
      simp [vdpSubsysV_one, vdpIsoLyap_def]; ring
    have hp1 : eval (subsysProj vdpNDim 1 x : Fin 4 → ℝ) (pderiv 1 (vdpSubsysV μ 1)) =
        vdpOscPair x 1 1 + (-μ 1) / (4 + (-μ 1) ^ 2) * vdpOscPair x 1 0 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨1, 1⟩ + (-μ 1) / (4 + (-μ 1) ^ 2) * x ⟨1, 0⟩
      simp [vdpSubsysV_one, vdpIsoLyap_def]
    have hp2 : eval (subsysProj vdpNDim 1 x : Fin 4 → ℝ) (pderiv 2 (vdpSubsysV μ 1)) =
        vdpOscPair x 2 0 + (-μ 2) / (4 + (-μ 2) ^ 2) * vdpOscPair x 2 1 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨1, 2⟩ + (-μ 2) / (4 + (-μ 2) ^ 2) * x ⟨1, 3⟩
      simp [vdpSubsysV_one, vdpIsoLyap_def]; ring
    have hp3 : eval (subsysProj vdpNDim 1 x : Fin 4 → ℝ) (pderiv 3 (vdpSubsysV μ 1)) =
        vdpOscPair x 2 1 + (-μ 2) / (4 + (-μ 2) ^ 2) * vdpOscPair x 2 0 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨1, 3⟩ + (-μ 2) / (4 + (-μ 2) ^ 2) * x ⟨1, 2⟩
      simp [vdpSubsysV_one, vdpIsoLyap_def]
    rw [hp0, hp1, hp2, hp3,
      show vdpIdxToOsc ⟨1, 0⟩ = (1, 0) from rfl, show vdpIdxToOsc ⟨1, 1⟩ = (1, 1) from rfl,
      show vdpIdxToOsc ⟨1, 2⟩ = (2, 0) from rfl, show vdpIdxToOsc ⟨1, 3⟩ = (2, 1) from rfl]
    linarith [hiso 1, hiso 2]
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 2) = {3} := by decide
    rw [hf, Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_two, pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one,
      show vdpIdxToOsc ⟨2, 0⟩ = (3, 0) from rfl, show vdpIdxToOsc ⟨2, 1⟩ = (3, 1) from rfl]
    have hp : (subsysProj vdpNDim 2 x : Fin 2 → ℝ) = vdpOscPair x 3 :=
      funext fun c ↦ by fin_cases c <;> rfl
    rw [hp]; simp only [map_add, map_mul, eval_C, eval_X]; exact hiso 3
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 3) = {4, 5} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    change ∑ r : Fin 4, _ = _
    rw [Fin.sum_univ_four]
    have hp0 : eval (subsysProj vdpNDim 3 x : Fin 4 → ℝ) (pderiv 0 (vdpSubsysV μ 3)) =
        vdpOscPair x 4 0 + (-μ 4) / (4 + (-μ 4) ^ 2) * vdpOscPair x 4 1 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨3, 0⟩ + (-μ 4) / (4 + (-μ 4) ^ 2) * x ⟨3, 1⟩
      simp [vdpSubsysV_three, vdpIsoLyap_def]; ring
    have hp1 : eval (subsysProj vdpNDim 3 x : Fin 4 → ℝ) (pderiv 1 (vdpSubsysV μ 3)) =
        vdpOscPair x 4 1 + (-μ 4) / (4 + (-μ 4) ^ 2) * vdpOscPair x 4 0 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨3, 1⟩ + (-μ 4) / (4 + (-μ 4) ^ 2) * x ⟨3, 0⟩
      simp [vdpSubsysV_three, vdpIsoLyap_def]
    have hp2 : eval (subsysProj vdpNDim 3 x : Fin 4 → ℝ) (pderiv 2 (vdpSubsysV μ 3)) =
        vdpOscPair x 5 0 + (-μ 5) / (4 + (-μ 5) ^ 2) * vdpOscPair x 5 1 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨3, 2⟩ + (-μ 5) / (4 + (-μ 5) ^ 2) * x ⟨3, 3⟩
      simp [vdpSubsysV_three, vdpIsoLyap_def]; ring
    have hp3 : eval (subsysProj vdpNDim 3 x : Fin 4 → ℝ) (pderiv 3 (vdpSubsysV μ 3)) =
        vdpOscPair x 5 1 + (-μ 5) / (4 + (-μ 5) ^ 2) * vdpOscPair x 5 0 := by
      rw [vdpOscPair_def, vdpOscPair_def]
      change _ = x ⟨3, 3⟩ + (-μ 5) / (4 + (-μ 5) ^ 2) * x ⟨3, 2⟩
      simp [vdpSubsysV_three, vdpIsoLyap_def]
    rw [hp0, hp1, hp2, hp3,
      show vdpIdxToOsc ⟨3, 0⟩ = (4, 0) from rfl, show vdpIdxToOsc ⟨3, 1⟩ = (4, 1) from rfl,
      show vdpIdxToOsc ⟨3, 2⟩ = (5, 0) from rfl, show vdpIdxToOsc ⟨3, 3⟩ = (5, 1) from rfl]
    linarith [hiso 4, hiso 5]
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 4) = {6} := by decide
    rw [hf, Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_four, pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one,
      show vdpIdxToOsc ⟨4, 0⟩ = (6, 0) from rfl, show vdpIdxToOsc ⟨4, 1⟩ = (6, 1) from rfl]
    have hp : (subsysProj vdpNDim 4 x : Fin 2 → ℝ) = vdpOscPair x 6 :=
      funext fun c ↦ by fin_cases c <;> rfl
    rw [hp]; simp only [map_add, map_mul, eval_C, eval_X]; exact hiso 6
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 5) = {7} := by decide
    rw [hf, Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_five, pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one,
      show vdpIdxToOsc ⟨5, 0⟩ = (7, 0) from rfl, show vdpIdxToOsc ⟨5, 1⟩ = (7, 1) from rfl]
    have hp : (subsysProj vdpNDim 5 x : Fin 2 → ℝ) = vdpOscPair x 7 :=
      funext fun c ↦ by fin_cases c <;> rfl
    rw [hp]; simp only [map_add, map_mul, eval_C, eval_X]; exact hiso 7
  · have hf : Finset.univ.filter (fun j : Fin 9 ↦ vdpSubsysOf j = 6) = {8} := by decide
    rw [hf, Finset.sum_singleton]
    change ∑ r : Fin 2, _ = _
    rw [Fin.sum_univ_two, vdpSubsysV_six, pderiv_vdpIsoLyap_zero, pderiv_vdpIsoLyap_one,
      show vdpIdxToOsc ⟨6, 0⟩ = (8, 0) from rfl, show vdpIdxToOsc ⟨6, 1⟩ = (8, 1) from rfl]
    have hp : (subsysProj vdpNDim 6 x : Fin 2 → ℝ) = vdpOscPair x 8 :=
      funext fun c ↦ by fin_cases c <;> rfl
    rw [hp]; simp only [map_add, map_mul, eval_C, eval_X]; exact hiso 8

/-- Whenever `μ ∈ (-2, 0)` and `z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 2`, the isolated Van der Pol Lie derivative
satisfies `eval z (polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ)) ≤ -((-μ)/(4 + (-μ)^2)/4) * (z 0^2 +
z 1^2)`. -/
theorem vdpIsoLyap_lieDeriv_le_neg_quad {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) {z : Fin 2 → ℝ}
    (hz : z 0 ^ 2 + z 1 ^ 2 ≤ 1 / 2) :
    eval z (polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ)) ≤
      -((-μ) / (4 + (-μ) ^ 2) / 4) * (z 0 ^ 2 + z 1 ^ 2) := by
  have hqm := vdpOsc_lieDeriv_mem_quadraticModuleClosure hμ
  have hmem : z ∈ basicClosedSet
      (quadraticModuleClosure {C (1 / 2 : ℝ) - (X (0 : Fin 2) ^ 2 + X 1 ^ 2)} :
        Set (MvPolynomial (Fin 2) ℝ)) := by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
    rintro g rfl
    simp only [map_sub, map_add, map_pow, eval_C, eval_X]
    linarith
  have hev := hmem (-polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) - vdpIsoPhi2 μ) hqm
  simp only [map_sub, map_neg] at hev
  have hlb := vdpIsoPhi2_lower_bound hμ (by nlinarith [sq_nonneg (z 1)] : z 0 ^ 2 ≤ 1)
  linarith

end OscillatorDecomposition

end Papers.arxiv_1501_05266
