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

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uncontrolled Nine-Oscillator Van der Pol Network Stability Certification

Formalizes the uncontrolled 18-dimensional nine-oscillator seven-subsystem Van der Pol network
example (*Example: Certifiably Stable without Control*) of Soumya Kundu and Marian Anghel,
"A Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
Lyapunov Functions", `arXiv:1501.05266v2` (`acc_v7.tex`), under
standard Lean axioms.

## Main declarations
* **Concrete network parameters and schedule**: `vdpStableMu`, `vdpStableMu_def`,
  `vdpStableMu_apply`, `vdpStableMu_mem_Ioo`, `vdpStableZeta`, `vdpStableZeta_def`,
  `vdpStableZeta_apply`, `vdpStableZeta_asymmetric`, `vdpStableZeta_abs_le`,
  `vdpStableZeta_mem_Ioo`, `vdpStableZeta_eq_zero_of_notMem_neighbors`, `vdpStableEps`,
  `vdpStableEps_def`, `vdpStableEps_apply`, `vdpStableEps_pos`, `vdpStableEps_strictAnti`,
  `vdpStableEps_tendsto_zero`, `sublevelDomain_vdpStableEps_subset_isolatedProductROA`.
* **Standing hypotheses and dissipation**: `vdpStableNet_neighborScope_and_initSOS`,
  `vdpStableNet_lieDeriv_le_neg_quad_of_neighbor_sublevel`,
  `vdpStableNet_lieDeriv_neg_of_neighbor_sublevel`.
* **Iterative SOS certificates, empty control activation, and asymptotic stability**:
  `vdpStableNet_annular_lieDeriv_neg`, `vdpStableNet_condAsymptoticSOSWithMargin`,
  `vdpStableNet_condAsymptoticSOS`, `vdpStableNet_exists_forall_condAsymptoticSOS`,
  `vdpStableNet_notMem_controlActivationSet`, `vdpStableNet_controlActivationSet_eq_empty`,
  `vdpStableNet_effectiveFeedback_eq_zero`, `vdpStableNet_asympStable`,
  `vdpStableNet_exists_forwardSol_tendsto_zero`,
  `vdpStableNet_exists_fullEval_forwardSol_tendsto_zero`, `vdpStableInit`, `vdpStableInit_def`,
  `vdpStableInit_apply`, `vdpStableInit_mem_sublevelDomain_and_ne_zero`,
  `vdpStableNet_nontrivial_witness`.

## Source correspondence
Corresponds to `acc_v7.tex`, Section VI-B (*Example: Certifiably
Stable without Control*, Eq. (25), Table I, Fig. 3, lines 504–548).

## Formalization Notes
None in this module.
-/

public section

open Filter Metric Set Topology
open MvPolynomial (C X eval)

namespace Papers.arxiv_1501_05266

/-! ### 1. Concrete Nine-Oscillator Parameters and Iterative Level-Set Schedule -/
section ParametersAndSchedule

private lemma fin7_cases :
    ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide

/-- Uniform damping parameter vector `μ_j = -1` in `(-2, 0)` across all nine oscillators. -/
def vdpStableMu : Fin 9 → ℝ := fun _ ↦ -1
/-- Definitional formula for `vdpStableMu`. -/
theorem vdpStableMu_def : vdpStableMu = fun _ ↦ (-1 : ℝ) := by rfl
/-- Evaluation of `vdpStableMu` at oscillator `j`. -/
@[simp, grind =] theorem vdpStableMu_apply (j : Fin 9) : vdpStableMu j = -1 := by rfl
/-- Every oscillator damping parameter `vdpStableMu j` belongs to `(-2, 0)`. -/
theorem vdpStableMu_mem_Ioo (j : Fin 9) : vdpStableMu j ∈ Ioo (-2 : ℝ) 0 := by
  rw [vdpStableMu_apply]; norm_num

/-- Non-symmetric velocity coupling matrix `ζ` on the nine-oscillator Van der Pol network whose
support respects the seven-subsystem neighborhood graph `vdpPrintedNeighbors`. -/
noncomputable def vdpStableZeta : Matrix (Fin 9) (Fin 9) ℝ := fun j k ↦
  if (j, k) = (0, 1) ∨ (j, k) = (1, 2) ∨ (j, k) = (2, 3) ∨ (j, k) = (3, 4) ∨
     (j, k) = (4, 5) ∨ (j, k) = (6, 7) ∨ (j, k) = (8, 0) then (1 / 1000 : ℝ)
  else if (j, k) = (1, 0) ∨ (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (7, 1) ∨
     (j, k) = (0, 6) ∨ (j, k) = (4, 8) then (-1 / 2000 : ℝ)
  else 0
/-- Definitional formula for `vdpStableZeta`. -/
theorem vdpStableZeta_def : vdpStableZeta = fun j k ↦
    if (j, k) = (0, 1) ∨ (j, k) = (1, 2) ∨ (j, k) = (2, 3) ∨ (j, k) = (3, 4) ∨
       (j, k) = (4, 5) ∨ (j, k) = (6, 7) ∨ (j, k) = (8, 0) then (1 / 1000 : ℝ)
    else if (j, k) = (1, 0) ∨ (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (7, 1) ∨
       (j, k) = (0, 6) ∨ (j, k) = (4, 8) then (-1 / 2000 : ℝ)
    else 0 := by rfl
/-- Entrywise formula for `vdpStableZeta`. -/
@[simp, grind =] theorem vdpStableZeta_apply (j k : Fin 9) : vdpStableZeta j k =
    if (j, k) = (0, 1) ∨ (j, k) = (1, 2) ∨ (j, k) = (2, 3) ∨ (j, k) = (3, 4) ∨
       (j, k) = (4, 5) ∨ (j, k) = (6, 7) ∨ (j, k) = (8, 0) then (1 / 1000 : ℝ)
    else if (j, k) = (1, 0) ∨ (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (7, 1) ∨
       (j, k) = (0, 6) ∨ (j, k) = (4, 8) then (-1 / 2000 : ℝ)
    else 0 := by rfl
/-- Witness of non-symmetric coupling: `vdpStableZeta 0 1 ≠ vdpStableZeta 1 0`. -/
theorem vdpStableZeta_asymmetric : vdpStableZeta 0 1 ≠ vdpStableZeta 1 0 := by
  rw [vdpStableZeta_apply, vdpStableZeta_apply]; norm_num
/-- Uniform entrywise magnitude bound `|vdpStableZeta j k| ≤ 1 / 1000`. -/
theorem vdpStableZeta_abs_le (j k : Fin 9) : |vdpStableZeta j k| ≤ 1 / 1000 := by
  rw [vdpStableZeta_apply]; split_ifs <;> norm_num
/-- Every coupling entry `vdpStableZeta j k` lies in `(-0.2, 0.2)`. -/
theorem vdpStableZeta_mem_Ioo (j k : Fin 9) : vdpStableZeta j k ∈ Ioo (-0.2 : ℝ) 0.2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (vdpStableZeta_abs_le j k); exact ⟨by linarith, by linarith⟩

private lemma vdpStableZeta_branch1_mem_neighbors : ∀ j k : Fin 9,
    ((j, k) = (0, 1) ∨ (j, k) = (1, 2) ∨ (j, k) = (2, 3) ∨ (j, k) = (3, 4) ∨
      (j, k) = (4, 5) ∨ (j, k) = (6, 7) ∨ (j, k) = (8, 0)) →
    vdpSubsysOf k ∈ vdpPrintedNeighbors (vdpSubsysOf j) := by decide
private lemma vdpStableZeta_branch2_mem_neighbors : ∀ j k : Fin 9,
    ((j, k) = (1, 0) ∨ (j, k) = (2, 1) ∨ (j, k) = (5, 4) ∨ (j, k) = (7, 1) ∨
      (j, k) = (0, 6) ∨ (j, k) = (4, 8)) →
    vdpSubsysOf k ∈ vdpPrintedNeighbors (vdpSubsysOf j) := by decide
/-- All couplings `vdpStableZeta j k` outside `vdpPrintedNeighbors` vanish identically. -/
theorem vdpStableZeta_eq_zero_of_notMem_neighbors (j k : Fin 9)
    (h : vdpSubsysOf k ∉ vdpPrintedNeighbors (vdpSubsysOf j)) : vdpStableZeta j k = 0 := by
  rw [vdpStableZeta_apply]; split_ifs with h1 h2
  · exact absurd (vdpStableZeta_branch1_mem_neighbors j k h1) h
  · exact absurd (vdpStableZeta_branch2_mem_neighbors j k h2) h
  · rfl

/-- Geometric level-set schedule `ε_i^k = (1 / 8) / 2^k` for all seven subsystems. -/
noncomputable def vdpStableEps : Fin 7 → ℕ → ℝ := fun _ k ↦ (1 / 8 : ℝ) / (2 ^ k : ℝ)
/-- Definitional formula for `vdpStableEps`. -/
theorem vdpStableEps_def : vdpStableEps = fun _ k ↦ (1 / 8 : ℝ) / (2 ^ k : ℝ) := by rfl
/-- Evaluation of `vdpStableEps` at subsystem `i` and stage `k`. -/
@[simp, grind =] theorem vdpStableEps_apply (i : Fin 7) (k : ℕ) :
    vdpStableEps i k = (1 / 8 : ℝ) / (2 ^ k : ℝ) := by rfl
/-- Positivity of `vdpStableEps i k` at every subsystem `i` and stage `k`. -/
theorem vdpStableEps_pos (i : Fin 7) (k : ℕ) : 0 < vdpStableEps i k := by
  rw [vdpStableEps_apply]; positivity
/-- Strict monotonicity (`StrictAnti`) of the level-set sequence `vdpStableEps i`. -/
theorem vdpStableEps_strictAnti (i : Fin 7) : StrictAnti (vdpStableEps i) := fun _ _ hab ↦ by
  rw [vdpStableEps_apply, vdpStableEps_apply]
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (pow_lt_pow_right₀ (by norm_num) hab)
/-- Convergence `vdpStableEps i k → 0` as `k → ∞` for every subsystem `i`. -/
theorem vdpStableEps_tendsto_zero (i : Fin 7) : Tendsto (vdpStableEps i) atTop (𝓝 0) := by
  have heq : vdpStableEps i = fun k : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; rw [vdpStableEps_apply, one_div_pow, div_eq_mul_one_div]
  rw [heq, show (0 : ℝ) = (1 / 8 : ℝ) * 0 by norm_num]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 8 : ℝ)
/-- Initial level-set domain `{x | ∀ i, V_i(x_i) ≤ vdpStableEps i 0}` lies inside the product of
unit-sublevel isolated ROA estimates `isolatedProductROA (vdpSubsysV vdpStableMu)`. -/
theorem sublevelDomain_vdpStableEps_subset_isolatedProductROA :
    sublevelDomain (fun i y ↦ eval (y : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpStableMu i))
      (fun i ↦ vdpStableEps i 0) ⊆ isolatedProductROA (vdpSubsysV vdpStableMu) := fun _ hx ↦ by
  rw [mem_isolatedProductROA_iff]; rw [mem_sublevelDomain_iff] at hx
  intro i; have hi := hx i; rw [vdpStableEps_apply] at hi; linarith
end ParametersAndSchedule
/-! ### 2. Standing Hypotheses and Strict Neighbor-Bounded Dissipation -/
section StandingAndDissipation
/-- Neighborhood scope `HasNeighborScope (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors` and
initial isolated SOS Lyapunov certificates `IsSubsysInitLyapunovSOS` for all seven subsystems. -/
theorem vdpStableNet_neighborScope_and_initSOS :
    HasNeighborScope (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors ∧
      ∀ i : Fin 7, IsSubsysInitLyapunovSOS (vdpSubsysV vdpStableMu i)
        (vdpSubsysF vdpStableMu vdpStableZeta i) (C (3 / 8 : ℝ) * ∑ r : Fin (vdpNDim i), X r ^ 2)
        (vdpSubsysPhi2 vdpStableMu i) (∑ r : Fin (vdpNDim i), X r ^ 2) (1 / 2) := by
  refine ⟨hasNeighborScope_vdpPrintedNeighbors vdpStableZeta_eq_zero_of_notMem_neighbors,
    fun i ↦ vdpSubsysV_isSubsysInitLyapunovSOS vdpStableMu_mem_Ioo ?_ ?_ ?_ ?_ i⟩ <;>
    exact (vdpStableZeta_abs_le _ _).trans
      (by rw [vdpStableMu_apply, vdpStableMu_apply]; norm_num)

private lemma oscPair_sq_le_one_third_of_subsysV_le
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))} {k : Fin 9}
    (hk : eval (subsysProj vdpNDim (vdpSubsysOf k) x : Fin (vdpNDim (vdpSubsysOf k)) → ℝ)
      (vdpSubsysV vdpStableMu (vdpSubsysOf k)) ≤ 1 / 8) :
    vdpOscPair x k 0 ^ 2 + vdpOscPair x k 1 ^ 2 ≤ 1 / 3 := by
  have hlb := vdpSubsysV_lower_bound vdpStableMu (vdpSubsysOf k)
    (subsysProj vdpNDim (vdpSubsysOf k) x)
  rw [sum_sq_subsysProj_eq_sum_osc] at hlb
  have hsingle := Finset.single_le_sum
    (s := Finset.univ.filter (fun m : Fin 9 ↦ vdpSubsysOf m = vdpSubsysOf k))
    (f := fun m : Fin 9 ↦ vdpOscPair x m 0 ^ 2 + vdpOscPair x m 1 ^ 2)
    (fun m _ ↦ by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩)
  linarith

private lemma coupling_sum_abs_le_of_neighbor_sublevel (i : Fin 7)
    {x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpStableMu l) ≤ 1 / 8)
    {j : Fin 9} (hj : vdpSubsysOf j = i) :
    |∑ k ∈ Finset.univ.erase j, vdpStableZeta j k * vdpOscPair x k 1| ≤ 8 / 1000 := by
  have hterm : ∀ k ∈ Finset.univ.erase j, |vdpStableZeta j k * vdpOscPair x k 1| ≤ 1 / 1000 := by
    intro k _
    by_cases hknb : vdpSubsysOf k ∈ vdpPrintedNeighbors i
    · have hsq := oscPair_sq_le_one_third_of_subsysV_le (hnb (vdpSubsysOf k) hknb)
      have habs1 : |vdpOscPair x k 1| ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (vdpOscPair x k 0)], by nlinarith [sq_nonneg (vdpOscPair x k 0)]⟩
      rw [abs_mul]; exact (mul_le_mul (vdpStableZeta_abs_le j k) habs1 (abs_nonneg _)
        (by positivity)).trans_eq (mul_one _)
    · rw [vdpStableZeta_eq_zero_of_notMem_neighbors j k (hj ▸ hknb), zero_mul, abs_zero]; norm_num
  have hc : ∀ m : Fin 9, (Finset.univ.erase m : Finset (Fin 9)).card = 8 := by decide
  have hcard : ((Finset.univ.erase j : Finset (Fin 9)).card : ℝ) = 8 := by exact_mod_cast hc j
  calc |∑ k ∈ Finset.univ.erase j, vdpStableZeta j k * vdpOscPair x k 1|
      ≤ ∑ k ∈ Finset.univ.erase j, |vdpStableZeta j k * vdpOscPair x k 1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase j, (1 / 1000 : ℝ) := Finset.sum_le_sum hterm
    _ = 8 / 1000 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
/-- Quantitative quadratic dissipation bound: whenever every neighbor `l ∈ vdpPrintedNeighbors i`
satisfies `V_l(x_l) ≤ 1 / 8`, the uncontrolled Lie derivative of subsystem `i` is bounded above by
`-(42 / 1000) * ∑ r, x_{i,r}^2`. -/
theorem vdpStableNet_lieDeriv_le_neg_quad_of_neighbor_sublevel (i : Fin 7)
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l)))
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpStableMu l) ≤ 1 / 8) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
      (subsysLieDeriv (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
        (vdpSubsysG vdpStableZeta) i) ≤
      -(42 / 1000 : ℝ) * ∑ r : Fin (vdpNDim i), (subsysProj vdpNDim i x r) ^ 2 := by
  have hlie := eval_ctrlLieDeriv_vdpSubsys vdpStableMu vdpStableZeta (fun _ _ ↦ 0) i x
  rw [ctrlLieDeriv_zero_eq_uncontrolledLieDeriv, uncontrolledLieDeriv_eq_subsysLieDeriv] at hlie
  simp only [map_zero, mul_zero, Finset.sum_const_zero, add_zero] at hlie
  rw [hlie, sum_sq_subsysProj_eq_sum_osc, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_sub : vdpSubsysOf j = i := (Finset.mem_filter.mp hj).2
  have hsq := oscPair_sq_le_one_third_of_subsysV_le
    (by rw [hj_sub]; exact hnb i (vdpPrintedNeighbors_self i))
  have hiso := vdpIsoLyap_lieDeriv_le_neg_quad (z := vdpOscPair x j)
    (vdpStableMu_mem_Ioo j) (by linarith)
  rw [vdpStableMu_apply] at hiso ⊢
  set S := ∑ k ∈ Finset.univ.erase j, vdpStableZeta j k * vdpOscPair x k 1
  obtain ⟨hS_lo, hS_hi⟩ := abs_le.mp (coupling_sum_abs_le_of_neighbor_sublevel i hnb hj_sub)
  set x₀ := vdpOscPair x j 0; set x₁ := vdpOscPair x j 1
  set u := x₁ + (- -1 : ℝ) / (4 + (- -1 : ℝ) ^ 2) * x₀
  have hid : (8 / 1000 : ℝ) * (x₀ ^ 2 + x₁ ^ 2) - u * (x₀ * S) =
      (8 / 1000 - S) / 4 * (u + x₀) ^ 2 + (8 / 1000 + S) / 4 * (u - x₀) ^ 2 +
        (4 / 1000 : ℝ) * ((x₁ - (1 / 5 : ℝ) * x₀) ^ 2 + (23 / 25 : ℝ) * x₀ ^ 2) := by
    dsimp [u]; ring
  have h1 : 0 ≤ (8 / 1000 - S) / 4 * (u + x₀) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by norm_num)) (sq_nonneg _)
  have h2 : 0 ≤ (8 / 1000 + S) / 4 * (u - x₀) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by norm_num)) (sq_nonneg _)
  linarith [sq_nonneg (x₁ - (1 / 5 : ℝ) * x₀), sq_nonneg x₀]
/-- Strict negativity of the uncontrolled subsystem Lie derivative whenever every neighbor
`l ∈ vdpPrintedNeighbors i` satisfies `V_l(x_l) ≤ 1 / 8` and `0 < V_i(x_i)`. -/
theorem vdpStableNet_lieDeriv_neg_of_neighbor_sublevel (i : Fin 7)
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l)))
    (hnb : ∀ l ∈ vdpPrintedNeighbors i,
      eval (subsysProj vdpNDim l x : Fin (vdpNDim l) → ℝ) (vdpSubsysV vdpStableMu l) ≤ 1 / 8)
    (hpos : 0 < eval (subsysProj vdpNDim i x : Fin (vdpNDim i) → ℝ) (vdpSubsysV vdpStableMu i)) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
      (subsysLieDeriv (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
        (vdpSubsysG vdpStableZeta) i) < 0 := by
  linarith [vdpStableNet_lieDeriv_le_neg_quad_of_neighbor_sublevel i x hnb,
    vdpSubsysV_upper_bound vdpStableMu i (subsysProj vdpNDim i x)]
end StandingAndDissipation

/-! ### 3. Iterative SOS Certification, Empty Control Activation, and Asymptotic Stability -/
section StabilityCertification

private lemma vdpStableEps_le_one_eighth (i : Fin 7) (k : ℕ) : vdpStableEps i k ≤ 1 / 8 := by
  have hle := (vdpStableEps_strictAnti i).antitone (Nat.zero_le k)
  rw [vdpStableEps_apply i 0] at hle; linarith

/-- Strict negativity of the uncontrolled Lie derivative on every annular domain
`annularDomain (eval · (vdpSubsysV vdpStableMu ·)) vdpStableEps i k`. -/
theorem vdpStableNet_annular_lieDeriv_neg (i : Fin 7) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l)))
    (hx : x ∈ annularDomain
      (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j)) vdpStableEps i k) :
    eval (x : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ)
      (subsysLieDeriv (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
        (vdpSubsysG vdpStableZeta) i) < 0 := by
  have hsub := annularDomain_subset_sublevelDomain
    (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j)) vdpStableEps i k hx
  rw [mem_sublevelDomain_iff] at hsub; rw [mem_annularDomain_iff] at hx
  exact vdpStableNet_lieDeriv_neg_of_neighbor_sublevel i x
    (fun l _ ↦ (hsub l).trans (vdpStableEps_le_one_eighth l k))
    ((vdpStableEps_pos i (k + 1)).trans_le hx.1)

/-- Strict-margin local Putinar SOS certificate `condAsymptoticSOSWithMargin` for every `i, k`. -/
theorem vdpStableNet_condAsymptoticSOSWithMargin (i : Fin 7) (k : ℕ) :
    ∃ δ > (0 : ℝ), condAsymptoticSOSWithMargin (vdpSubsysV vdpStableMu)
      (vdpSubsysF vdpStableMu vdpStableZeta) (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors
      (vdpPrintedNeighbors_self i) (vdpStableEps i (k + 1)) (fun j ↦ vdpStableEps j k) δ := by
  have hArch := isArchimedean_localAnnularGens_of_subsys_certs vdpPrintedNeighbors
    (vdpPrintedNeighbors_self i) (vdpStableEps i (k + 1)) (fun j ↦ vdpStableEps j k)
    (fun j ↦ vdpSubsysV_isArchimedean vdpStableMu j.1 (vdpStableEps j.1 k))
  exact (condAsymptoticSOSWithMargin_iff_of_isArchimedean
    vdpStableNet_neighborScope_and_initSOS.1 (vdpPrintedNeighbors_self i)
    (vdpSubsysV_eval_zero vdpStableMu) (fun j ↦ (vdpStableEps_pos j k).le) hArch).mpr
    fun x hx_lo hx_hi ↦ vdpStableNet_annular_lieDeriv_neg i k x
      (mem_annularDomain_iff.mpr ⟨hx_lo, hx_hi i, fun j _ ↦ hx_hi j⟩)
/-- Local SOS stability certificate `condAsymptoticSOS` for every subsystem `i` and stage `k`. -/
theorem vdpStableNet_condAsymptoticSOS (i : Fin 7) (k : ℕ) :
    condAsymptoticSOS (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
      (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors (vdpPrintedNeighbors_self i)
      (vdpStableEps i (k + 1)) (fun j ↦ vdpStableEps j k) := by
  obtain ⟨δ, hδ, hsos⟩ := vdpStableNet_condAsymptoticSOSWithMargin i k
  exact condAsymptoticSOS_of_condAsymptoticSOSWithMargin (vdpPrintedNeighbors_self i) hδ.le hsos
/-- Iterative SOS persistence from the initial step `(vdpStableEps · 0, vdpStableEps · 1)`. -/
theorem vdpStableNet_exists_forall_condAsymptoticSOS :
    ∃ ε : Fin 7 → ℕ → ℝ, (∀ i, ε i 0 = vdpStableEps i 0) ∧ (∀ i, ε i 1 = vdpStableEps i 1) ∧
      (∀ i, Antitone (ε i)) ∧ (∀ i k, 0 ≤ ε i k) ∧
      (∀ i k, condAsymptoticSOS (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
        (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors (vdpPrintedNeighbors_self i)
        (ε i (k + 1)) (fun j ↦ ε j k)) :=
  exists_forall_condAsymptoticSOS_of_zero vdpPrintedNeighbors_self
    (fun i ↦ ⟨(vdpStableEps_pos i 1).le, (vdpStableEps_strictAnti i Nat.zero_lt_one).le⟩)
    (fun i ↦ vdpStableNet_condAsymptoticSOS i 0)

/-- No subsystem ever enters `controlActivationSet` at any stage `k : ℕ`. -/
theorem vdpStableNet_notMem_controlActivationSet (i : Fin 7) (k : ℕ) :
    i ∉ controlActivationSet (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
      (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors vdpStableEps k := by
  refine notMem_controlActivationSet_of_strict_descent fun x hxi hxj ↦ ?_
  rw [ctrlSubsys_eq_subsysProj] at hxi; rw [uncontrolledLieDeriv_eq_subsysLieDeriv]
  refine vdpStableNet_lieDeriv_neg_of_neighbor_sublevel i x (fun l hl ↦ ?_)
    (by rw [hxi]; exact vdpStableEps_pos i k)
  rcases eq_or_ne l i with rfl | hne
  · rw [hxi]; exact vdpStableEps_le_one_eighth l k
  · have hlj := hxj l hl hne
    rw [ctrlSubsys_eq_subsysProj] at hlj; exact hlj.trans (vdpStableEps_le_one_eighth l k)
/-- Empty `controlActivationSet` at every iteration `k : ℕ` (stability without control). -/
theorem vdpStableNet_controlActivationSet_eq_empty (k : ℕ) :
    controlActivationSet (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
      (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors vdpStableEps k = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun i ↦ vdpStableNet_notMem_controlActivationSet i k
/-- Identically zero `effectiveFeedback` across all subsystems and stages for any `F`. -/
theorem vdpStableNet_effectiveFeedback_eq_zero
    (F : ℕ → ∀ i : Fin 7, Fin (vdpNDim i) → MvPolynomial (Fin (vdpNDim i)) ℝ)
    (k : ℕ) (i : Fin 7) :
    effectiveFeedback (vdpSubsysV vdpStableMu) (vdpSubsysF vdpStableMu vdpStableZeta)
      (vdpSubsysG vdpStableZeta) vdpPrintedNeighbors vdpStableEps F k i = 0 :=
  effectiveFeedback_of_notMem (vdpStableNet_notMem_controlActivationSet i k)
/-- Asymptotic stability of the full 18-dimensional uncontrolled interconnected Van der Pol
network on `sublevelDomain (eval · (vdpSubsysV vdpStableMu ·)) (vdpStableEps · 0)`. -/
theorem vdpStableNet_asympStable :
    IsInterconnectedAsympStableIn
      (fullInterconnectedEval (vdpSubsysF vdpStableMu vdpStableZeta) (vdpSubsysG vdpStableZeta))
      (sublevelDomain (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
        (fun j ↦ vdpStableEps j 0)) :=
  interconnected_poly_asympStable_of_annular_neg (vdpSubsysV_eval_zero vdpStableMu)
    (fun i xi _ hne ↦ vdpSubsysV_pos vdpStableMu i xi hne)
    (fun i ↦ vdpSubsysV_isCompact_sublevel vdpStableMu i (vdpStableEps i 0))
    vdpStableEps_strictAnti vdpStableEps_tendsto_zero vdpStableNet_annular_lieDeriv_neg
/-- Global forward ODE existence, forward invariance, state convergence `x(t) → 0`, and subsystem
Lyapunov convergence `V_i(x_i(t)) → 0` on the 7-subsystem state space. -/
theorem vdpStableNet_exists_forwardSol_tendsto_zero
    {x₀ : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))}
    (hx₀ : x₀ ∈ sublevelDomain
      (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
      (fun j ↦ vdpStableEps j 0)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l)), x 0 = x₀ ∧
      IsInterconnectedForwardSol
        (fullInterconnectedEval (vdpSubsysF vdpStableMu vdpStableZeta) (vdpSubsysG vdpStableZeta))
        x ∧
      (∀ t ≥ (0 : ℝ), x t ∈ sublevelDomain
        (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
        (fun j ↦ vdpStableEps j 0)) ∧
      Tendsto x atTop (𝓝 0) ∧ ∀ i : Fin 7, Tendsto
        (fun t ↦ eval (subsysProj vdpNDim i (x t) : Fin (vdpNDim i) → ℝ)
          (vdpSubsysV vdpStableMu i)) atTop (𝓝 0) := by
  obtain ⟨x, hx0, hx_sol, hx_inv⟩ := exists_forwardSol_in_sublevelDomain
    (fun i ↦ vdpSubsysV_isCompact_sublevel vdpStableMu i (vdpStableEps i 0))
    vdpStableEps_strictAnti vdpStableNet_annular_lieDeriv_neg hx₀
  have hx_tend := vdpStableNet_asympStable.2 x hx_sol (hx0.symm ▸ hx₀)
  exact ⟨x, hx0, hx_sol, hx_inv, hx_tend, (tendsto_zero_iff_forall_tendsto_lyap
    (fun i ↦ continuous_eval_euclidean (vdpSubsysV vdpStableMu i))
    (vdpSubsysV_eval_zero vdpStableMu) (fun i y _ hne ↦ vdpSubsysV_pos vdpStableMu i y hne)
    (fun i ↦ vdpSubsysV_isCompact_sublevel vdpStableMu i (vdpStableEps i 0))
    (fun i ↦ vdpStableEps_pos i 0) x).mp hx_tend⟩
/-- Global forward ODE existence, forward invariance, state convergence `y(t) → 0`, and subsystem
Lyapunov convergence translated via `vdpStateEquiv` to `vdpFullEval vdpStableMu vdpStableZeta`. -/
theorem vdpStableNet_exists_fullEval_forwardSol_tendsto_zero
    {y₀ : EuclideanSpace ℝ (Fin 9 × Fin 2)}
    (hy₀ : vdpStateEquiv.symm y₀ ∈ sublevelDomain
      (fun j z ↦ eval (z : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
      (fun j ↦ vdpStableEps j 0)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 9 × Fin 2), y 0 = y₀ ∧
      IsInterconnectedForwardSol (vdpFullEval vdpStableMu vdpStableZeta) y ∧
      (∀ t ≥ (0 : ℝ), vdpStateEquiv.symm (y t) ∈ sublevelDomain
        (fun j z ↦ eval (z : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
        (fun j ↦ vdpStableEps j 0)) ∧
      Tendsto y atTop (𝓝 0) ∧ ∀ i : Fin 7, Tendsto
        (fun t ↦ eval (subsysProj vdpNDim i (vdpStateEquiv.symm (y t)) : Fin (vdpNDim i) → ℝ)
          (vdpSubsysV vdpStableMu i)) atTop (𝓝 0) := by
  obtain ⟨x, hx0, hx_sol, hx_inv, hx_tend, hV_tend⟩ :=
    vdpStableNet_exists_forwardSol_tendsto_zero hy₀
  refine ⟨fun t ↦ vdpStateEquiv (x t), by dsimp only; rw [hx0, vdpStateEquiv.apply_symm_apply],
    ?_, fun t ht ↦ by dsimp only; rw [vdpStateEquiv.symm_apply_apply]; exact hx_inv t ht,
    by simpa only [map_zero, Function.comp_def] using
      (vdpStateEquiv.continuous.tendsto 0).comp hx_tend,
    fun i ↦ by simpa only [vdpStateEquiv.symm_apply_apply] using hV_tend i⟩
  rw [isInterconnectedForwardSol_def] at hx_sol ⊢
  refine ⟨vdpStateEquiv.continuous.comp_continuousOn hx_sol.1, fun t ht ↦ ?_⟩
  have hd := (vdpStateEquiv.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt t
    (hx_sol.2 t ht)
  change HasDerivWithinAt (fun s ↦ vdpStateEquiv (x s))
    (vdpStateEquiv (fullInterconnectedEval (vdpSubsysF vdpStableMu vdpStableZeta)
      (vdpSubsysG vdpStableZeta) (x t))) (Ici 0) t at hd
  rwa [← vdpFullEval_eq_fullInterconnectedEval vdpStableMu vdpStableZeta (x t)] at hd

/-- Concrete non-zero initial state setting all 18 oscillator coordinates to `1 / 5`. -/
noncomputable def vdpStableInit : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l)) :=
  WithLp.toLp 2 (fun _ ↦ (1 / 5 : ℝ))
/-- Definitional formula for `vdpStableInit`. -/
theorem vdpStableInit_def :
    vdpStableInit = WithLp.toLp 2 (fun _ : (Σ l : Fin 7, Fin (vdpNDim l)) ↦ (1 / 5 : ℝ)) := by rfl
/-- Coordinatewise evaluation of `vdpStableInit`. -/
@[simp, grind =]
theorem vdpStableInit_apply (q : Σ l : Fin 7, Fin (vdpNDim l)) : vdpStableInit q = 1 / 5 := by rfl
/-- Explicit non-vacuity witness: `vdpStableInit` belongs to `sublevelDomain` and
`isolatedProductROA`, is non-zero, and has non-zero projection in every subsystem. -/
theorem vdpStableInit_mem_sublevelDomain_and_ne_zero :
    vdpStableInit ∈ sublevelDomain
        (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
        (fun j ↦ vdpStableEps j 0) ∧
      vdpStableInit ∈ isolatedProductROA (vdpSubsysV vdpStableMu) ∧
      vdpStableInit ≠ 0 ∧ ∀ i : Fin 7, subsysProj vdpNDim i vdpStableInit ≠ 0 := by
  have hmem : vdpStableInit ∈ sublevelDomain
      (fun j y ↦ eval (y : Fin (vdpNDim j) → ℝ) (vdpSubsysV vdpStableMu j))
      (fun j ↦ vdpStableEps j 0) := by
    rw [mem_sublevelDomain_iff]; intro i
    have hub := vdpSubsysV_upper_bound vdpStableMu i (subsysProj vdpNDim i vdpStableInit)
    rw [vdpStableEps_apply]
    have hn : vdpNDim i ≤ 4 := by
      rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hdim : (vdpNDim i : ℝ) ≤ 4 := by exact_mod_cast hn
    have hsum : ∑ r : Fin (vdpNDim i), (subsysProj vdpNDim i vdpStableInit r) ^ 2 ≤ 4 / 25 := by
      simp only [subsysProj_apply, vdpStableInit_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; nlinarith
    linarith
  have hsub_ne : ∀ i : Fin 7, subsysProj vdpNDim i vdpStableInit ≠ 0 := fun i h0 ↦ by
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin (vdpNDim i)) ↦ z ⟨0, vdpNDim_pos i⟩) h0
    simp only [subsysProj_apply, vdpStableInit_apply, PiLp.zero_apply] at hc; norm_num at hc
  exact ⟨hmem, sublevelDomain_vdpStableEps_subset_isolatedProductROA hmem,
    fun h0 ↦ hsub_ne 0 (by rw [h0, subsysProj_zero]), hsub_ne⟩
/-- End-to-end non-vacuous trajectory witness on the 9-oscillator Van der Pol network starting
from `vdpStateEquiv vdpStableInit ≠ 0`. -/
theorem vdpStableNet_nontrivial_witness :
    ∃ y₀ : EuclideanSpace ℝ (Fin 9 × Fin 2), y₀ ≠ 0 ∧
      vdpStateEquiv.symm y₀ ∈ isolatedProductROA (vdpSubsysV vdpStableMu) ∧
      ∃ y : ℝ → EuclideanSpace ℝ (Fin 9 × Fin 2), y 0 = y₀ ∧
        IsInterconnectedForwardSol (vdpFullEval vdpStableMu vdpStableZeta) y ∧
        Tendsto y atTop (𝓝 0) ∧ ∀ i : Fin 7, Tendsto
          (fun t ↦ eval (subsysProj vdpNDim i (vdpStateEquiv.symm (y t)) : Fin (vdpNDim i) → ℝ)
            (vdpSubsysV vdpStableMu i)) atTop (𝓝 0) := by
  rcases vdpStableInit_mem_sublevelDomain_and_ne_zero with ⟨hmem, hroa, hne, _⟩
  let y₀ := vdpStateEquiv vdpStableInit
  have hsymm : vdpStateEquiv.symm y₀ = vdpStableInit := vdpStateEquiv.symm_apply_apply _
  obtain ⟨y, hy0, hsol, _, htend, hVtend⟩ :=
    vdpStableNet_exists_fullEval_forwardSol_tendsto_zero (y₀ := y₀) (by rwa [hsymm])
  exact ⟨y₀, fun hy0_z ↦ hne (by rw [← hsymm, hy0_z, map_zero]), by rwa [hsymm],
    y, hy0, hsol, htend, hVtend⟩
end StabilityCertification
end Papers.arxiv_1501_05266
