module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumya Kundu, Marian Anghel, "A
   Sum-of-Squares approach to the Stability and Control of Interconnected Systems using Vector
   Lyapunov Functions", arXiv:1501.05266v2, https://arxiv.org/abs/1501.05266v2. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1501_05266.LyapunovROA
public import Papers.arxiv_1501_05266.InterconnectedStability
public import Papers.arxiv_1501_05266.DecentralizedControl

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nine-Oscillator Van der Pol Model, Isolated Oscillator ROA, and Subsystem Decomposition

Formalizes the nine-oscillator Van der Pol network model, isolated oscillator stability and
region-of-attraction certification, seven-subsystem decomposition, exact subsystem `S_2` dynamics,
and printed decentralized feedback controllers (`arXiv:1501.05266v2`, `acc_v7.tex`,
Sections II–VI) under standard Lean axioms.

## Main declarations

* **9-oscillator model**: `vdpOscField`, `vdpOscField_def`, `vdpOscField_eval_zero`,
  `vdpFullField`, `vdpFullField_def`, `vdpFullField_zero_comp`, `vdpFullField_one_comp`,
  `vdpFullField_eval_zero`, `vdpFullEval`, `vdpFullEval_def`, `vdpFullEval_apply`,
  `vdpFullEval_zero`, `contDiff_vdpFullEval`, `locallyLipschitz_vdpFullEval`.
* **Isolated Van der Pol oscillator**: `vdpIsoLyap`, `vdpIsoLyap_def`, `vdpIsoPhi1`,
  `vdpIsoPhi1_def`, `vdpIsoPhi2`, `vdpIsoPhi2_def`, `vdpIsoLyap_eval_zero`,
  `vdpIsoLyap_sub_sq_isSumSq`, `vdpIsoLyap_lower_bound`, `vdpIsoLyap_sublevel_compact`,
  `vdpIsoLyap_isArchimedean`, `vdpIsoLyap_neg_lieDeriv_eq`, `vdpIsoPhi2_posDef`,
  `vdpIsoPhi2_lower_bound`, `vdpOsc_lieDeriv_mem_quadraticModuleClosure`,
  `vdpOsc_isSubsysInitLyapunovSOS`, `vdpOsc_asympStable_of_sos`,
  `vdpOsc_roaEstimate_unit_sublevel`.
* **7-subsystem decomposition and printed models**: `vdpNDim`, `vdpSubsysOf`, `vdpIdxToOsc`,
  `vdpOscToIdx`, `vdpIdxEquiv`, `vdpStateEquiv`, `vdpLocalCoord`, `vdpSubsysF`, `vdpSubsysG`,
  `vdpSubsysF_eval_zero`, `vdpSubsysG_eval_zero`, `vdpFullEval_eq_fullInterconnectedEval`,
  `vdpPrintedNeighbors`, `vdpPrintedNeighbors_self`, `hasNeighborScope_vdpPrintedNeighbors`,
  `vdpS2ExactF`, `vdpS2ExactG`, `vdpSubsysF_one_eq_vdpS2ExactF`, `vdpSubsysG_one_eq_vdpS2ExactG`,
  `vdpCtrl1`, `vdpCtrl2`, `vdpCtrl5`, `vdpPrintedCtrl`, `vdpPrintedCtrl_eval_zero`,
  `vdpPrintedCtrl_pos_eq_zero`, `eval_controlledSubsystemDyn`.

## Source correspondence

Corresponds to `acc_v7.tex`, Section VI-A (Eqs. (22a)–(24),
lines 441–501) and the printed controller specification in Section VI-C, Eq. (27) (lines 612–616).

## Formalization Notes

None in this model module.
-/

@[expose] public section

open AddSubmonoid (quadraticModuleClosure)
open Filter Metric Set Topology
open MvPolynomial (C X eval eval_C eval_X eval_rename pderiv rename basicClosedSet)

namespace Papers.arxiv_1501_05266

/-! ### 1. Nine-Oscillator Van der Pol Network Model -/

section Model9Osc

/-- Isolated two-state Van der Pol oscillator polynomial vector field with parameter `μ`. -/
noncomputable def vdpOscField (μ : ℝ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 1, C μ * X 1 * (1 - X 0 ^ 2) - X 0]

/-- Definitional formula for `vdpOscField`. -/
theorem vdpOscField_def (μ : ℝ) :
    vdpOscField μ = ![X 1, C μ * X 1 * (1 - X 0 ^ 2) - X 0] := rfl

/-- The isolated Van der Pol oscillator vector field vanishes at the origin. -/
theorem vdpOscField_eval_zero (μ : ℝ) (r : Fin 2) :
    eval (0 : Fin 2 → ℝ) (vdpOscField μ r) = 0 := by
  fin_cases r <;> simp [vdpOscField_def]

/-- Full nine-oscillator Van der Pol network polynomial vector field with damping parameters
`μ : Fin 9 → ℝ` and asymmetric velocity coupling matrix `ζ : Matrix (Fin 9) (Fin 9) ℝ`. -/
noncomputable def vdpFullField (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) :
    (Fin 9 × Fin 2) → MvPolynomial (Fin 9 × Fin 2) ℝ :=
  fun p ↦ match p.2 with
  | 0 => X (p.1, 1)
  | 1 =>
    C (μ p.1) * X (p.1, 1) * (1 - X (p.1, 0) ^ 2) - X (p.1, 0) +
      X (p.1, 0) * ∑ k ∈ Finset.univ.erase p.1, C (ζ p.1 k) * X (k, 1)

/-- Definitional equality for `vdpFullField`. -/
theorem vdpFullField_def (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) :
    vdpFullField μ ζ = fun p ↦ match p.2 with
      | 0 => X (p.1, 1)
      | 1 =>
        C (μ p.1) * X (p.1, 1) * (1 - X (p.1, 0) ^ 2) - X (p.1, 0) +
          X (p.1, 0) * ∑ k ∈ Finset.univ.erase p.1, C (ζ p.1 k) * X (k, 1) := rfl

/-- Position component of `vdpFullField`. -/
@[simp, grind =]
theorem vdpFullField_zero_comp (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) (j : Fin 9) :
    vdpFullField μ ζ (j, 0) = X (j, 1) := rfl

/-- Velocity component of `vdpFullField`. -/
@[simp, grind =]
theorem vdpFullField_one_comp (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) (j : Fin 9) :
    vdpFullField μ ζ (j, 1) =
      C (μ j) * X (j, 1) * (1 - X (j, 0) ^ 2) - X (j, 0) +
        X (j, 0) * ∑ k ∈ Finset.univ.erase j, C (ζ j k) * X (k, 1) := rfl

/-- Every coordinate of `vdpFullField μ ζ` vanishes at the origin. -/
theorem vdpFullField_eval_zero (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (p : Fin 9 × Fin 2) :
    eval (0 : (Fin 9 × Fin 2) → ℝ) (vdpFullField μ ζ p) = 0 := by
  rcases p with ⟨j, r⟩
  fin_cases r <;> simp

/-- Evaluation of `vdpFullField μ ζ` on `EuclideanSpace ℝ (Fin 9 × Fin 2)`. -/
noncomputable def vdpFullEval (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (x : EuclideanSpace ℝ (Fin 9 × Fin 2)) : EuclideanSpace ℝ (Fin 9 × Fin 2) :=
  WithLp.toLp 2 (fun p ↦ eval (x : (Fin 9 × Fin 2) → ℝ) (vdpFullField μ ζ p))

/-- Definitional equality for `vdpFullEval`. -/
theorem vdpFullEval_def (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (x : EuclideanSpace ℝ (Fin 9 × Fin 2)) :
    vdpFullEval μ ζ x =
      WithLp.toLp 2 (fun p ↦ eval (x : (Fin 9 × Fin 2) → ℝ) (vdpFullField μ ζ p)) := rfl

/-- Coordinatewise evaluation of `vdpFullEval`. -/
@[simp, grind =]
theorem vdpFullEval_apply (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (x : EuclideanSpace ℝ (Fin 9 × Fin 2)) (p : Fin 9 × Fin 2) :
    vdpFullEval μ ζ x p = eval (x : (Fin 9 × Fin 2) → ℝ) (vdpFullField μ ζ p) := rfl

/-- The origin is an equilibrium of `vdpFullEval μ ζ`. -/
theorem vdpFullEval_zero (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) :
    vdpFullEval μ ζ 0 = 0 := by
  ext p
  rw [vdpFullEval_apply]
  exact vdpFullField_eval_zero μ ζ p

private lemma contDiff_eval_euclidean_gen {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ σ ↦ eval (x : σ → ℝ) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using contDiff_const
  | add q₁ q₂ hq₁ hq₂ => simpa only [map_add] using hq₁.add hq₂
  | mul_X q v hq =>
    have hproj : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ σ ↦ x v) :=
      (EuclideanSpace.proj (𝕜 := ℝ) v).contDiff
    simpa only [map_mul, eval_X] using hq.mul hproj

/-- `vdpFullEval μ ζ` is $C^\infty$ smooth everywhere on `EuclideanSpace ℝ (Fin 9 × Fin 2)`. -/
theorem contDiff_vdpFullEval (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) :
    ContDiff ℝ ⊤ (vdpFullEval μ ζ) := by
  have hpi : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 9 × Fin 2) ↦
      fun p ↦ eval (x : (Fin 9 × Fin 2) → ℝ) (vdpFullField μ ζ p)) :=
    contDiff_pi.mpr fun p ↦ contDiff_eval_euclidean_gen (vdpFullField μ ζ p)
  have heq : vdpFullEval μ ζ = (EuclideanSpace.equiv (Fin 9 × Fin 2) ℝ).symm ∘
      (fun x : EuclideanSpace ℝ (Fin 9 × Fin 2) ↦
        fun p ↦ eval (x : (Fin 9 × Fin 2) → ℝ) (vdpFullField μ ζ p)) := rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 9 × Fin 2) ℝ).symm.contDiff.comp hpi

/-- `vdpFullEval μ ζ` is locally Lipschitz everywhere on `EuclideanSpace ℝ (Fin 9 × Fin 2)`. -/
theorem locallyLipschitz_vdpFullEval (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ) :
    LocallyLipschitz (vdpFullEval μ ζ) :=
  ((contDiff_vdpFullEval μ ζ).of_le (by simp)).locallyLipschitz

end Model9Osc

/-! ### 2. Isolated Van der Pol Oscillator Stability, ROA, and Initial SOS Certification -/

section IsolatedVanDerPol

/-- Quadratic Lyapunov polynomial for an isolated Van der Pol oscillator with parameter `μ`. -/
noncomputable def vdpIsoLyap (μ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) + C ((-μ) / (4 + (-μ) ^ 2)) * X 0 * X 1

/-- Definitional formula for `vdpIsoLyap`. -/
theorem vdpIsoLyap_def (μ : ℝ) :
    vdpIsoLyap μ =
      C (1 / 2 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) + C ((-μ) / (4 + (-μ) ^ 2)) * X 0 * X 1 := rfl

/-- Standard quadratic positive-definite lower bound polynomial `3 / 8 * (x₀² + x₁²)`. -/
noncomputable def vdpIsoPhi1 : MvPolynomial (Fin 2) ℝ :=
  C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)

/-- Definitional formula for `vdpIsoPhi1`. -/
theorem vdpIsoPhi1_def : vdpIsoPhi1 = C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) := rfl

/-- Positive-definite lower bound polynomial for the negative Lie derivative of `vdpIsoLyap`. -/
noncomputable def vdpIsoPhi2 (μ : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C ((-μ) / (4 + (-μ) ^ 2)) *
    ((X 0 + C ((-μ) / 2) * (1 - X 0 ^ 2) * X 1) ^ 2 + X 1 ^ 2)

/-- Definitional formula for `vdpIsoPhi2`. -/
theorem vdpIsoPhi2_def (μ : ℝ) :
    vdpIsoPhi2 μ = C ((-μ) / (4 + (-μ) ^ 2)) *
      ((X 0 + C ((-μ) / 2) * (1 - X 0 ^ 2) * X 1) ^ 2 + X 1 ^ 2) := rfl

/-- `vdpIsoLyap μ` vanishes at the origin. -/
theorem vdpIsoLyap_eval_zero (μ : ℝ) :
    eval (0 : Fin 2 → ℝ) (vdpIsoLyap μ) = 0 := by
  simp [vdpIsoLyap_def]

/-- Algebraic bound `0 ≤ 1 - 16 * (a / (4 + a^2))^2` for every real `a`. -/
theorem vdp_c_sq_bound (a : ℝ) :
    0 ≤ 1 - 16 * (a / (4 + a ^ 2)) ^ 2 := by
  have hden : (4 + a ^ 2) ^ 2 > 0 := by positivity
  have hid : 1 - 16 * (a / (4 + a ^ 2)) ^ 2 =
      ((a - 2) * (a + 2)) ^ 2 / (4 + a ^ 2) ^ 2 := by
    field_simp
    ring
  rw [hid]
  positivity

/-- Explicit sum-of-squares decomposition of `vdpIsoLyap μ - 3 / 8 * (X 0 ^ 2 + X 1 ^ 2)`. -/
theorem vdpIsoLyap_sub_sq_isSumSq (μ : ℝ) :
    IsSumSq (vdpIsoLyap μ - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2)) := by
  let a := -μ
  let c := a / (4 + a ^ 2)
  let s₁ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (1 / 8 : ℝ)) * (X 0 + C (4 * c) * X 1)
  let s₂ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt ((1 / 8 : ℝ) * (1 - 16 * c ^ 2))) * X 1
  have hc_nonneg : 0 ≤ 1 - 16 * c ^ 2 := vdp_c_sq_bound a
  have hsq : vdpIsoLyap μ - C (3 / 8 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) = s₁ ^ 2 + s₂ ^ 2 := by
    apply MvPolynomial.funext
    intro x
    simp only [vdpIsoLyap_def, s₁, s₂, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
    rw [mul_pow, Real.sq_sqrt (by positivity),
      mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hc_nonneg)]
    dsimp [a, c]
    ring
  rw [hsq]
  exact (IsSquare.sq s₁).isSumSq.add (IsSquare.sq s₂).isSumSq

/-- Quadratic lower bound `3 / 8 * (x₀² + x₁²) ≤ vdpIsoLyap μ (x)`. -/
theorem vdpIsoLyap_lower_bound (μ : ℝ) (x : Fin 2 → ℝ) :
    3 / 8 * (x 0 ^ 2 + x 1 ^ 2) ≤ eval x (vdpIsoLyap μ) := by
  have h := MvPolynomial.isSumSq_eval_nonneg (vdpIsoLyap_sub_sq_isSumSq μ) x
  simp only [map_sub, map_mul, map_add, map_pow, eval_C, eval_X] at h
  linarith

/-- Every sublevel set `{x | vdpIsoLyap μ (x) ≤ γ}` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem vdpIsoLyap_sublevel_compact (μ γ : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | eval (x : Fin 2 → ℝ) (vdpIsoLyap μ) ≤ γ} := by
  let R : ℝ := Real.sqrt (8 / 3 * max γ 0)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 R)
    (isClosed_le (continuous_eval_euclidean (vdpIsoLyap μ)) continuous_const) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_sqrt_iff (by positivity)]
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hlb := vdpIsoLyap_lower_bound μ x
  have hx' : eval (x : Fin 2 → ℝ) (vdpIsoLyap μ) ≤ γ := hx
  linarith [le_max_left γ 0]

/-- General Archimedean quadratic-module helper for polynomials dominating
`3 / 8 * ∑ r, X r ^ 2`. -/
theorem isArchimedean_of_lower_sq_sos {n : ℕ} (V : MvPolynomial (Fin n) ℝ) (γ : ℝ)
    (hsos : IsSumSq (V - C (3 / 8 : ℝ) * ∑ r : Fin n, X r ^ 2)) :
    (quadraticModuleClosure {C γ - V}).IsArchimedeanQuadraticModule := by
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, ?_⟩
  let N : ℕ := ⌈max (8 / 3 * γ) 0⌉₊
  refine ⟨N, (AddSubmonoid.mem_quadraticModuleClosure_singleton_iff _ _).mpr ?_⟩
  let s := V - C (3 / 8 : ℝ) * ∑ r : Fin n, X r ^ 2
  let s₀ : MvPolynomial (Fin n) ℝ := C ((N : ℝ) - 8 / 3 * γ) + C (8 / 3 : ℝ) * s
  let s₁ : MvPolynomial (Fin n) ℝ := C (Real.sqrt (8 / 3 : ℝ))
  have hN : 8 / 3 * γ ≤ N := (le_max_left _ _).trans (Nat.le_ceil _)
  have hs₀ : IsSumSq s₀ := by
    have hc1 : IsSumSq (C ((N : ℝ) - 8 / 3 * γ) : MvPolynomial (Fin n) ℝ) := by
      rw [← Real.sq_sqrt (sub_nonneg.mpr hN), map_pow]
      exact (IsSquare.sq _).isSumSq
    have hc2 : IsSumSq (C (8 / 3 : ℝ) : MvPolynomial (Fin n) ℝ) := by
      rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 3), map_pow]
      exact (IsSquare.sq _).isSumSq
    exact hc1.add (hc2.mul hsos)
  refine ⟨s₀, s₁ ^ 2, hs₀, (IsSquare.sq s₁).isSumSq, ?_⟩
  apply MvPolynomial.funext
  intro x
  simp only [s₀, s₁, s, map_add, map_sub, map_mul, map_pow, map_natCast, map_sum, eval_C, eval_X]
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- The quadratic module generated by `C γ - vdpIsoLyap μ` is Archimedean for all `μ, γ`. -/
theorem vdpIsoLyap_isArchimedean (μ γ : ℝ) :
    (quadraticModuleClosure {C γ - vdpIsoLyap μ}).IsArchimedeanQuadraticModule :=
  isArchimedean_of_lower_sq_sos (vdpIsoLyap μ) γ (by
    simpa only [Fin.sum_univ_two] using vdpIsoLyap_sub_sq_isSumSq μ)

/-- Exact polynomial identity for `-polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ)` in terms of
`vdpIsoPhi2 μ`, explicit sum-of-squares terms, and `C (1 / 2) - (X 0 ^ 2 + X 1 ^ 2)`. -/
theorem vdpIsoLyap_neg_lieDeriv_eq (μ : ℝ) :
    -polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) =
      vdpIsoPhi2 μ + C ((-μ) / (4 + (-μ) ^ 2) / 4) * X 1 ^ 2 *
        (C (7 / 4 * (-μ) ^ 2) +
          (C (16 + 5 / 2 * (-μ) ^ 2) + C ((-μ) ^ 2) * X 0 ^ 2) * X 1 ^ 2) +
        C ((-μ) / (4 + (-μ) ^ 2) / 4) * X 1 ^ 2 *
          (C (16 + 5 / 2 * (-μ) ^ 2) + C ((-μ) ^ 2) * X 0 ^ 2) *
          (C (1 / 2 : ℝ) - (X 0 ^ 2 + X 1 ^ 2)) := by
  let a := -μ
  let c := a / (4 + a ^ 2)
  apply MvPolynomial.funext
  intro x
  rw [map_neg, eval_polyLieDeriv, Fin.sum_univ_two]
  have hp0 : pderiv (0 : Fin 2) (vdpIsoLyap μ) = X 0 + C c * X 1 := by
    apply MvPolynomial.funext; intro y; simp [vdpIsoLyap_def, c, a]; ring
  have hp1 : pderiv (1 : Fin 2) (vdpIsoLyap μ) = X 1 + C c * X 0 := by
    apply MvPolynomial.funext; intro y; simp [vdpIsoLyap_def, c, a]
  rw [hp0, hp1]
  simp only [vdpOscField_def, vdpIsoPhi2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, map_sub, map_one, map_mul, map_pow, eval_C, eval_X]
  change -((x 0 + c * x 1) * x 1 + (x 1 + c * x 0) * (μ * x 1 * (1 - x 0 ^ 2) - x 0)) = _
  dsimp [c, a]
  field_simp [show (4 + (-μ) ^ 2 : ℝ) ≠ 0 by positivity]
  ring

private lemma vdp_posDef_quad :
    IsSubsysPosDefOn univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2) := by
  rw [isSubsysPosDefOn_iff]
  refine ⟨mem_univ _, by simp, fun x _ hne ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hne (by ext i; fin_cases i <;> simp [hx0, hx1])

/-- `vdpIsoPhi2 μ` is globally positive definite whenever `μ < 0`. -/
theorem vdpIsoPhi2_posDef {μ : ℝ} (hμ : μ < 0) :
    IsSubsysPosDefOn univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval (x : Fin 2 → ℝ) (vdpIsoPhi2 μ)) := by
  have ha : 0 < -μ := neg_pos.mpr hμ
  have hc : 0 < (-μ) / (4 + (-μ) ^ 2) := div_pos ha (by positivity)
  rw [isSubsysPosDefOn_iff]
  refine ⟨mem_univ _, by simp [vdpIsoPhi2_def], fun x _ hne ↦ ?_⟩
  simp only [vdpIsoPhi2_def, map_mul, map_add, map_sub, map_one, map_pow, eval_C, eval_X]
  by_contra hle
  push Not at hle
  have hsum : (x 0 + -μ / 2 * (1 - x 0 ^ 2) * x 1) ^ 2 + x 1 ^ 2 ≤ 0 := by
    by_contra hgt
    push Not at hgt
    linarith [mul_pos hc hgt]
  have hx1 : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 + -μ / 2 * (1 - x 0 ^ 2) * x 1), sq_nonneg (x 1)]
  have hx0 : x 0 = 0 := by
    have hsq0 : (x 0 + -μ / 2 * (1 - x 0 ^ 2) * x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + -μ / 2 * (1 - x 0 ^ 2) * x 1), sq_nonneg (x 1)]
    simpa [hx1] using sq_eq_zero_iff.mp hsq0
  exact hne (by ext i; fin_cases i <;> simp [hx0, hx1])

/-- For `μ ∈ (-2, 0)` and `x 0 ^ 2 ≤ 1`, `vdpIsoPhi2 μ` satisfies the quadratic lower bound
`((-μ) / (4 + (-μ)^2) / 4) * (x 0 ^ 2 + x 1 ^ 2) ≤ eval x (vdpIsoPhi2 μ)`. -/
theorem vdpIsoPhi2_lower_bound {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) {x : Fin 2 → ℝ}
    (hx0 : x 0 ^ 2 ≤ 1) :
    ((-μ) / (4 + (-μ) ^ 2) / 4) * (x 0 ^ 2 + x 1 ^ 2) ≤ eval x (vdpIsoPhi2 μ) := by
  let a := -μ
  let c := a / (4 + a ^ 2)
  have ha_pos : 0 < a := neg_pos.mpr hμ.2
  have ha_lt : a < 2 := by dsimp [a]; linarith [hμ.1]
  have hc_pos : 0 < c := div_pos ha_pos (by positivity)
  let u := a / 2 * (1 - x 0 ^ 2)
  have hu_le : u ^ 2 ≤ 1 := by
    have hs0 : 0 ≤ 1 - x 0 ^ 2 := sub_nonneg.mpr hx0
    have hs1 : 1 - x 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (x 0)]
    have hu_nn : 0 ≤ u := mul_nonneg (by positivity) hs0
    have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
    nlinarith
  have hquad : (x 0 ^ 2 + x 1 ^ 2) / 4 ≤ (x 0 + u * x 1) ^ 2 + x 1 ^ 2 := by
    nlinarith [sq_nonneg (x 0 + 4 / 3 * u * x 1), sq_nonneg (x 1),
      mul_nonneg (sub_nonneg.mpr hu_le) (sq_nonneg (x 1))]
  have hev : eval x (vdpIsoPhi2 μ) = c * ((x 0 + u * x 1) ^ 2 + x 1 ^ 2) := by
    simp only [vdpIsoPhi2_def, map_mul, map_add, map_sub, map_one, map_pow, eval_C, eval_X]
    dsimp [a, c, u]
  rw [hev]
  nlinarith

/-- Quadratic-module certificate for `-polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) - vdpIsoPhi2 μ`
on `{x | x 0 ^ 2 + x 1 ^ 2 ≤ 1 / 2}` for every `μ ∈ (-2, 0)`. -/
theorem vdpOsc_lieDeriv_mem_quadraticModuleClosure {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) :
    -polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) - vdpIsoPhi2 μ ∈
      quadraticModuleClosure {C (1 / 2 : ℝ) - (X 0 ^ 2 + X 1 ^ 2)} := by
  let a := -μ
  let c := a / (4 + a ^ 2)
  have hc_nn : 0 ≤ c := (div_pos (neg_pos.mpr hμ.2) (by positivity)).le
  let q₁ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (c / 4 * (7 / 4 * a ^ 2))) * X 1
  let q₂ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (c / 4 * (16 + 5 / 2 * a ^ 2))) * X 1 ^ 2
  let q₃ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (c / 4 * a ^ 2)) * X 0 * X 1 ^ 2
  let r₁ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (c / 4 * (16 + 5 / 2 * a ^ 2))) * X 1
  let r₂ : MvPolynomial (Fin 2) ℝ := C (Real.sqrt (c / 4 * a ^ 2)) * X 0 * X 1
  have hs₀ : IsSumSq (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) :=
    ((IsSquare.sq q₁).isSumSq.add (IsSquare.sq q₂).isSumSq).add (IsSquare.sq q₃).isSumSq
  have hs₁ : IsSumSq (r₁ ^ 2 + r₂ ^ 2) :=
    (IsSquare.sq r₁).isSumSq.add (IsSquare.sq r₂).isSumSq
  refine (AddSubmonoid.mem_quadraticModuleClosure_singleton_iff _ _).mpr
    ⟨q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2, r₁ ^ 2 + r₂ ^ 2, hs₀, hs₁, ?_⟩
  apply MvPolynomial.funext
  intro x
  have hid := congrArg (eval x) (vdpIsoLyap_neg_lieDeriv_eq μ)
  have hid' : eval x (-polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) - vdpIsoPhi2 μ) =
      eval x (C (c / 4) * X 1 ^ 2 *
        (C (7 / 4 * a ^ 2) + (C (16 + 5 / 2 * a ^ 2) + C (a ^ 2) * X 0 ^ 2) * X 1 ^ 2) +
        C (c / 4) * X 1 ^ 2 * (C (16 + 5 / 2 * a ^ 2) + C (a ^ 2) * X 0 ^ 2) *
          (C (1 / 2 : ℝ) - (X 0 ^ 2 + X 1 ^ 2))) := by
    rw [map_sub, hid]
    simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
    dsimp [a, c]
    ring
  rw [hid']
  simp only [q₁, q₂, q₃, r₁, r₂, map_add, map_sub, map_mul, map_pow, eval_C, eval_X]
  simp_rw [mul_pow]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  dsimp [a, c]
  ring

private lemma vdp_iso_p_posDef :
    IsSubsysPosDefOn univ
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ eval (x : Fin 2 → ℝ) (X 0 ^ 2 + X 1 ^ 2)) := by
  simpa only [map_add, map_pow, eval_X] using vdp_posDef_quad

/-- Isolated Van der Pol oscillator satisfies `IsSubsysInitLyapunovSOS` for all `μ ∈ (-2, 0)` on
the open disk `{x | x₀² + x₁² < 1 / 2}`. -/
theorem vdpOsc_isSubsysInitLyapunovSOS {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) :
    IsSubsysInitLyapunovSOS (vdpIsoLyap μ) (vdpOscField μ) vdpIsoPhi1 (vdpIsoPhi2 μ)
      (X 0 ^ 2 + X 1 ^ 2) (1 / 2) := by
  refine ⟨by norm_num, vdpIsoLyap_eval_zero μ, vdpOscField_eval_zero μ, ?_,
    vdpIsoPhi2_posDef hμ.2, vdp_iso_p_posDef, ?_, ?_⟩
  · rw [isSubsysPosDefOn_iff]
    refine ⟨mem_univ _, by simp [vdpIsoPhi1_def], fun x _ hne ↦ ?_⟩
    have hpos := (isSubsysPosDefOn_iff.mp vdp_iso_p_posDef).2.2 x (mem_univ _) hne
    simp only [vdpIsoPhi1_def, map_mul, map_add, map_pow, eval_C, eval_X] at hpos ⊢
    linarith
  · rw [vdpIsoPhi1_def]
    exact (AddSubmonoid.isQuadraticModule_quadraticModuleClosure _).mem_of_isSumSq
      (vdpIsoLyap_sub_sq_isSumSq μ)
  · simpa only [polyLieDeriv_def, Fin.sum_univ_two] using
      vdpOsc_lieDeriv_mem_quadraticModuleClosure hμ

private lemma set_range_singleton_vec {α : Type*} (p : α) : Set.range ![p] = {p} := by
  ext q
  simp

/-- Isolated Van der Pol oscillator is asymptotically stable on `polySublevelLt (X 0 ^ 2 + X 1 ^ 2)
(1 / 2)` for every `μ ∈ (-2, 0)`, certified by `asympStability_of_polySublevelLt_sos`. -/
theorem vdpOsc_asympStable_of_sos {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) :
    IsAsympStableOrigin (polyFieldEval (vdpOscField μ))
      (polySublevelLt (X 0 ^ 2 + X 1 ^ 2) (1 / 2)) ∧
      ∃ δ > (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin 2), ‖x₀‖ < δ →
        x₀ ∈ polySublevelLt (X 0 ^ 2 + X 1 ^ 2) (1 / 2) ∧
          ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
            ODE.IsGlobalForwardODESol (polyFieldEval (vdpOscField μ))
              (polySublevelLt (X 0 ^ 2 + X 1 ^ 2) (1 / 2)) x₀ x ∧
            Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧
            ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
              ODE.IsGlobalForwardODESol (polyFieldEval (vdpOscField μ))
                (polySublevelLt (X 0 ^ 2 + X 1 ^ 2) (1 / 2)) x₀ y → EqOn y x (Ici 0) := by
  have hcert := vdpOsc_isSubsysInitLyapunovSOS hμ
  rw [isSubsysInitLyapunovSOS_def] at hcert
  rcases hcert with ⟨_, hV0, hf0, hφ₁, hφ₂, _, hV_qm, hdV_qm⟩
  have hqm_eq : quadraticModuleFin ![C (1 / 2 : ℝ) - (X (0 : Fin 2) ^ 2 + X 1 ^ 2)] =
      quadraticModuleClosure {C (1 / 2 : ℝ) - (X (0 : Fin 2) ^ 2 + X 1 ^ 2)} := by
    rw [quadraticModuleFin_def, set_range_singleton_vec]
  have hf0' : IsEquilibriumOrigin (polyFieldEval (vdpOscField μ)) := by
    rw [isEquilibriumOrigin_iff]
    ext r
    rw [polyFieldEval_apply]
    exact hf0 r
  refine asympStability_of_polySublevelLt_sos (p := X 0 ^ 2 + X 1 ^ 2) (φ₁ := vdpIsoPhi1)
    (φ₂ := vdpIsoPhi2 μ) (β := 1 / 2)
    (by simp)
    hf0' hV0
    (fun x _ hne ↦ (isSubsysPosDefOn_iff.mp hφ₁).2.2 x (mem_univ _) hne)
    (fun x _ hne ↦ (isSubsysPosDefOn_iff.mp hφ₂).2.2 x (mem_univ _) hne) ?_ ?_
  · rwa [hqm_eq]
  · rw [hqm_eq]
    simpa only [polyLieDeriv_def, Fin.sum_univ_two] using hdV_qm

/-- Normalized unit-sublevel ROA estimate for the isolated Van der Pol oscillator at `γ = 1 / 8`:
`roaSublevel (normalizedLyapunov Vtilde (1 / 8)) 1 = roaSublevel Vtilde (1 / 8)` is forward
invariant and contained in `trueROA`. -/
theorem vdpOsc_roaEstimate_unit_sublevel {μ : ℝ} (hμ : μ ∈ Ioo (-2 : ℝ) 0) :
    let D := polySublevelLt (X 0 ^ 2 + X 1 ^ 2) (1 / 2)
    let Vtilde : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ eval (x : Fin 2 → ℝ) (vdpIsoLyap μ)
    roaSublevel (normalizedLyapunov Vtilde (1 / 8)) 1 = roaSublevel Vtilde (1 / 8) ∧
      ODE.IsForwardInvariantOn (polyFieldEval (vdpOscField μ)) D
        (roaSublevel (normalizedLyapunov Vtilde (1 / 8)) 1) ∧
      roaSublevel (normalizedLyapunov Vtilde (1 / 8)) 1 ⊆
        trueROA (polyFieldEval (vdpOscField μ)) D := by
  intro D Vtilde
  let V' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun x ↦ ∑ j : Fin 2, eval (x : Fin 2 → ℝ) (pderiv j (vdpIsoLyap μ)) •
      EuclideanSpace.proj (𝕜 := ℝ) j
  have hf0 : IsEquilibriumOrigin (polyFieldEval (vdpOscField μ)) := by
    rw [isEquilibriumOrigin_iff]
    ext r
    rw [polyFieldEval_apply]
    exact vdpOscField_eval_zero μ r
  have hVpos : ∀ x ∈ interior D, x ≠ 0 → 0 < Vtilde x := fun x _ hne ↦ by
    have hp := (isSubsysPosDefOn_iff.mp vdp_iso_p_posDef).2.2 x (mem_univ _) hne
    have hlb := vdpIsoLyap_lower_bound μ x
    simp only [map_add, map_pow, eval_X] at hp
    change 0 < eval (x : Fin 2 → ℝ) (vdpIsoLyap μ)
    linarith
  have hstrict : ∀ x ∈ interior D, x ≠ 0 → 0 < -V' x (polyFieldEval (vdpOscField μ) x) :=
    fun x hx hne ↦ by
      have hDx : x ∈ D := interior_subset hx
      have hpx : eval (x : Fin 2 → ℝ) (X 0 ^ 2 + X 1 ^ 2) < 1 / 2 :=
        (mem_polySublevelLt_iff).mp hDx
      have hfd : fderiv ℝ Vtilde x = V' x := (hasFDerivAt_eval_euclidean (vdpIsoLyap μ) x).fderiv
      have hlie : V' x (polyFieldEval (vdpOscField μ) x) =
          eval (x : Fin 2 → ℝ) (polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ)) := by
        rw [← hfd, eval_polyLieDeriv_eq_fderiv]
      have hqm := vdpOsc_lieDeriv_mem_quadraticModuleClosure hμ
      let Q : Set (MvPolynomial (Fin 2) ℝ) :=
        ↑(quadraticModuleClosure {C (1 / 2 : ℝ) - (X (0 : Fin 2) ^ 2 + X 1 ^ 2)})
      have hmem : (x : Fin 2 → ℝ) ∈ basicClosedSet Q := by
        rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
        rintro g rfl
        simp only [map_sub, eval_C]
        linarith
      have hev := hmem (-polyLieDeriv (vdpIsoLyap μ) (vdpOscField μ) - vdpIsoPhi2 μ) hqm
      have hφ₂ := (isSubsysPosDefOn_iff.mp (vdpIsoPhi2_posDef hμ.2)).2.2 x (mem_univ _) hne
      simp only [map_sub, map_neg] at hev
      rw [hlie]
      linarith
  have hint : roaSublevel Vtilde (1 / 8) ⊆ interior D := by
    rw [(isOpen_polySublevelLt (X 0 ^ 2 + X 1 ^ 2) (1 / 2)).interior_eq]
    intro x hx
    rw [mem_roaSublevel_iff] at hx
    rw [mem_polySublevelLt_iff]
    have hlb := vdpIsoLyap_lower_bound μ x
    change eval (x : Fin 2 → ℝ) (vdpIsoLyap μ) ≤ 1 / 8 at hx
    simp only [map_add, map_pow, eval_X]
    linarith
  exact roaEstimate_normalized_unit_sublevel (by norm_num : (0 : ℝ) < 1 / 8)
    (locallyLipschitzOn_polyFieldEval (vdpOscField μ) D) hf0
    (fun x _ ↦ hasFDerivAt_eval_euclidean (vdpIsoLyap μ) x)
    (vdpIsoLyap_eval_zero μ) hVpos hstrict (vdpIsoLyap_sublevel_compact μ (1 / 8)) hint

end IsolatedVanDerPol

/-! ### 3. Seven-Subsystem Decomposition, Exact `S_2` Dynamics, and Printed Controllers -/

section SubsystemDecomposition

/-- Subsystem state dimensions `(2, 4, 2, 4, 2, 2, 2)` for the 7-subsystem decomposition. -/
abbrev vdpNDim : Fin 7 → ℕ
  | 1 => 4
  | 3 => 4
  | _ => 2

/-- Positivity of every subsystem dimension `vdpNDim i`. -/
lemma vdpNDim_pos (i : Fin 7) : 0 < vdpNDim i := by
  fin_cases i <;> decide

/-- Assignment of each of the 9 Van der Pol oscillators to its subsystem in `Fin 7`. -/
def vdpSubsysOf : Fin 9 → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => 6

/-- Forward index map from subsystem coordinates `Σ i : Fin 7, Fin (vdpNDim i)` to oscillator
coordinates `Fin 9 × Fin 2`. -/
def vdpIdxToOsc : (Σ i : Fin 7, Fin (vdpNDim i)) → Fin 9 × Fin 2
  | ⟨0, r⟩ => (0, r)
  | ⟨1, ⟨0, _⟩⟩ => (1, 0)
  | ⟨1, ⟨1, _⟩⟩ => (1, 1)
  | ⟨1, ⟨2, _⟩⟩ => (2, 0)
  | ⟨1, ⟨3, _⟩⟩ => (2, 1)
  | ⟨2, r⟩ => (3, r)
  | ⟨3, ⟨0, _⟩⟩ => (4, 0)
  | ⟨3, ⟨1, _⟩⟩ => (4, 1)
  | ⟨3, ⟨2, _⟩⟩ => (5, 0)
  | ⟨3, ⟨3, _⟩⟩ => (5, 1)
  | ⟨4, r⟩ => (6, r)
  | ⟨5, r⟩ => (7, r)
  | ⟨6, r⟩ => (8, r)

/-- Inverse index map from oscillator coordinates `Fin 9 × Fin 2` to subsystem coordinates
`Σ i : Fin 7, Fin (vdpNDim i)`. -/
def vdpOscToIdx : Fin 9 × Fin 2 → Σ i : Fin 7, Fin (vdpNDim i)
  | (0, r) => ⟨0, r⟩
  | (1, ⟨0, _⟩) => ⟨1, 0⟩
  | (1, ⟨1, _⟩) => ⟨1, 1⟩
  | (2, ⟨0, _⟩) => ⟨1, 2⟩
  | (2, ⟨1, _⟩) => ⟨1, 3⟩
  | (3, r) => ⟨2, r⟩
  | (4, ⟨0, _⟩) => ⟨3, 0⟩
  | (4, ⟨1, _⟩) => ⟨3, 1⟩
  | (5, ⟨0, _⟩) => ⟨3, 2⟩
  | (5, ⟨1, _⟩) => ⟨3, 3⟩
  | (6, r) => ⟨4, r⟩
  | (7, r) => ⟨5, r⟩
  | (8, r) => ⟨6, r⟩

/-- Explicit index equivalence between `Σ i : Fin 7, Fin (vdpNDim i)` and `Fin 9 × Fin 2`. -/
def vdpIdxEquiv : (Σ i : Fin 7, Fin (vdpNDim i)) ≃ (Fin 9 × Fin 2) where
  toFun := vdpIdxToOsc
  invFun := vdpOscToIdx
  left_inv q := by rcases q with ⟨i, r⟩; fin_cases i <;> fin_cases r <;> rfl
  right_inv p := by rcases p with ⟨j, c⟩; fin_cases j <;> fin_cases c <;> rfl

private lemma vdpOscToIdx_fst (k : Fin 9) (c : Fin 2) :
    (vdpOscToIdx (k, c)).1 = vdpSubsysOf k := by
  fin_cases k <;> fin_cases c <;> rfl

private lemma vdpIdxToOsc_fst_subsysOf (q : Σ i : Fin 7, Fin (vdpNDim i)) :
    vdpSubsysOf (vdpIdxToOsc q).1 = q.1 := by
  rcases q with ⟨i, r⟩
  fin_cases i <;> fin_cases r <;> rfl

/-- Linear isometry equivalence identifying the 7-subsystem state space with the 9-oscillator
state space `EuclideanSpace ℝ (Fin 9 × Fin 2)`. -/
noncomputable def vdpStateEquiv :
    EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 9 × Fin 2) where
  toFun x := WithLp.toLp 2 (fun p ↦ x (vdpIdxEquiv.symm p))
  invFun y := WithLp.toLp 2 (fun q ↦ y (vdpIdxEquiv q))
  map_add' x y := by ext p; simp
  map_smul' c x := by ext p; simp
  left_inv x := by ext q; simp
  right_inv y := by ext p; simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    change Real.sqrt (∑ p : Fin 9 × Fin 2, ‖x (vdpIdxEquiv.symm p)‖ ^ 2) =
      Real.sqrt (∑ q : Σ i : Fin 7, Fin (vdpNDim i), ‖x q‖ ^ 2)
    exact congrArg Real.sqrt (Fintype.sum_equiv vdpIdxEquiv.symm _ _ fun _ ↦ rfl)

/-- Coordinatewise forward evaluation of `vdpStateEquiv`. -/
@[simp, grind =]
theorem vdpStateEquiv_apply (x : EuclideanSpace ℝ (Σ i : Fin 7, Fin (vdpNDim i)))
    (p : Fin 9 × Fin 2) :
    vdpStateEquiv x p = x (vdpOscToIdx p) := rfl

/-- Coordinatewise inverse evaluation of `vdpStateEquiv`. -/
@[simp, grind =]
theorem vdpStateEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 9 × Fin 2))
    (q : Σ i : Fin 7, Fin (vdpNDim i)) :
    vdpStateEquiv.symm y q = y (vdpIdxToOsc q) := rfl

/-- Local coordinate index in `Fin (vdpNDim i)` for oscillator `k` component `c` when `k` belongs
to subsystem `i` (and `0` otherwise). -/
def vdpLocalCoord (i : Fin 7) (k : Fin 9) (c : Fin 2) : Fin (vdpNDim i) :=
  if h : (vdpOscToIdx (k, c)).1 = i then Fin.cast (congrArg vdpNDim h) (vdpOscToIdx (k, c)).2
  else ⟨0, vdpNDim_pos i⟩

private lemma subsysProj_vdpLocalCoord {i : Fin 7} {k : Fin 9} (hk : vdpSubsysOf k = i)
    (c : Fin 2) (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))) :
    subsysProj vdpNDim i x (vdpLocalCoord i k c) = x (vdpOscToIdx (k, c)) := by
  subst hk
  fin_cases k <;> fin_cases c <;> rfl

/-- Isolated 7-subsystem polynomial vector fields `f_i` containing each oscillator's self-dynamics
and internal couplings inside `S_2` and `S_4`. -/
noncomputable def vdpSubsysF (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (i : Fin 7) (r : Fin (vdpNDim i)) : MvPolynomial (Fin (vdpNDim i)) ℝ :=
  let jc := vdpIdxToOsc ⟨i, r⟩
  let j := jc.1
  if jc.2 = 0 then X (vdpLocalCoord i j 1)
  else
    let x0 := X (vdpLocalCoord i j 0)
    let x1 := X (vdpLocalCoord i j 1)
    C (μ j) * x1 * (1 - x0 ^ 2) - x0 +
      x0 * ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k = i),
        C (ζ j k) * X (vdpLocalCoord i k 1)

/-- Inter-subsystem interaction polynomial vector fields `g_i` containing couplings between
oscillators in distinct subsystems. -/
noncomputable def vdpSubsysG (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (i : Fin 7) (r : Fin (vdpNDim i)) : MvPolynomial (Σ l : Fin 7, Fin (vdpNDim l)) ℝ :=
  let jc := vdpIdxToOsc ⟨i, r⟩
  let j := jc.1
  if jc.2 = 0 then 0
  else
    X (vdpOscToIdx (j, 0)) *
      ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k ≠ i),
        C (ζ j k) * X (vdpOscToIdx (k, 1))

/-- Every isolated subsystem field component `vdpSubsysF μ ζ i r` vanishes at `0`. -/
theorem vdpSubsysF_eval_zero (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (i : Fin 7) (r : Fin (vdpNDim i)) :
    eval (0 : Fin (vdpNDim i) → ℝ) (vdpSubsysF μ ζ i r) = 0 := by
  dsimp [vdpSubsysF]
  split_ifs <;> simp

/-- Every interaction field component `vdpSubsysG ζ i r` vanishes at `0`. -/
theorem vdpSubsysG_eval_zero (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (i : Fin 7) (r : Fin (vdpNDim i)) :
    eval (0 : (Σ l : Fin 7, Fin (vdpNDim l)) → ℝ) (vdpSubsysG ζ i r) = 0 := by
  dsimp [vdpSubsysG]
  split_ifs <;> simp

/-- Exact equality between the 9-oscillator field `vdpFullEval` and the 7-subsystem interconnected
evaluation `fullInterconnectedEval (vdpSubsysF μ ζ) (vdpSubsysG ζ)` via `vdpStateEquiv`. -/
theorem vdpFullEval_eq_fullInterconnectedEval (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (x : EuclideanSpace ℝ (Σ l : Fin 7, Fin (vdpNDim l))) :
    vdpFullEval μ ζ (vdpStateEquiv x) =
      vdpStateEquiv (fullInterconnectedEval (vdpSubsysF μ ζ) (vdpSubsysG ζ) x) := by
  ext p
  rcases p with ⟨j, c⟩
  set q := vdpOscToIdx (j, c)
  have hq : vdpIdxToOsc q = (j, c) := vdpIdxEquiv.right_inv (j, c)
  have hsub : vdpSubsysOf j = q.1 := (vdpOscToIdx_fst j c).symm
  have hrhs : vdpStateEquiv (fullInterconnectedEval (vdpSubsysF μ ζ) (vdpSubsysG ζ) x) (j, c) =
      eval (subsysProj vdpNDim q.1 x) (vdpSubsysF μ ζ q.1 q.2) +
        eval (x : (Σ l, Fin (vdpNDim l)) → ℝ) (vdpSubsysG ζ q.1 q.2) := by
    rw [vdpStateEquiv_apply, fullInterconnectedEval_apply]
  rw [vdpFullEval_apply, hrhs]
  have hc : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
  rcases hc c with rfl | rfl
  · rw [vdpFullField_zero_comp, eval_X]
    have hf0 : vdpSubsysF μ ζ q.1 q.2 = X (vdpLocalCoord q.1 j 1) := by
      dsimp [vdpSubsysF]; rw [hq]; simp
    have hg0 : vdpSubsysG ζ q.1 q.2 = 0 := by
      dsimp [vdpSubsysG]; rw [hq]; simp
    rw [hf0, hg0, map_zero, add_zero, eval_X, subsysProj_vdpLocalCoord hsub 1 x]
    rfl
  · rw [vdpFullField_one_comp]
    have hf1 : vdpSubsysF μ ζ q.1 q.2 =
        C (μ j) * X (vdpLocalCoord q.1 j 1) * (1 - X (vdpLocalCoord q.1 j 0) ^ 2) -
          X (vdpLocalCoord q.1 j 0) +
          X (vdpLocalCoord q.1 j 0) *
            ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k = q.1),
              C (ζ j k) * X (vdpLocalCoord q.1 k 1) := by
      dsimp [vdpSubsysF]; rw [hq]; simp
    have hg1 : vdpSubsysG ζ q.1 q.2 =
        X (vdpOscToIdx (j, 0)) *
          ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k ≠ q.1),
            C (ζ j k) * X (vdpOscToIdx (k, 1)) := by
      dsimp [vdpSubsysG]; rw [hq]; simp
    rw [hf1, hg1]
    simp only [map_add, map_sub, map_one, map_mul, map_pow, map_sum, eval_C, eval_X,
      subsysProj_vdpLocalCoord hsub]
    have hstate : ∀ k d, (vdpStateEquiv x : (Fin 9 × Fin 2) → ℝ) (k, d) =
        x (vdpOscToIdx (k, d)) := fun _ _ ↦ rfl
    simp only [hstate]
    have hsum1 : ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k = q.1),
        ζ j k * subsysProj vdpNDim q.1 x (vdpLocalCoord q.1 k 1) =
        ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k = q.1),
          ζ j k * x (vdpOscToIdx (k, 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [subsysProj_vdpLocalCoord (Finset.mem_filter.mp hk).2 1 x]
    rw [hsum1]
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
      (fun k ↦ vdpSubsysOf k = q.1) (fun k ↦ ζ j k * x (vdpOscToIdx (k, 1)))
    simp only [ne_eq]
    rw [add_assoc]
    congr 1
    rw [← mul_add, hpart]

/-- Printed neighborhood sets `N_i` (including `i` itself) from the 7-subsystem decomposition. -/
def vdpPrintedNeighbors : Fin 7 → Finset (Fin 7)
  | 0 => {0, 1, 4, 6}
  | 1 => {1, 0, 2, 5}
  | 2 => {2, 1, 3}
  | 3 => {3, 2, 6}
  | 4 => {4, 0, 5, 6}
  | 5 => {5, 1, 4}
  | 6 => {6, 0, 3, 4}

/-- Every subsystem belongs to its own printed neighborhood `vdpPrintedNeighbors i`. -/
theorem vdpPrintedNeighbors_self (i : Fin 7) :
    i ∈ vdpPrintedNeighbors i := by
  fin_cases i <;> decide

/-- Whenever all inter-subsystem couplings `ζ j k` vanish outside `vdpPrintedNeighbors`,
`HasNeighborScope (vdpSubsysG ζ) vdpPrintedNeighbors` holds. -/
theorem hasNeighborScope_vdpPrintedNeighbors {ζ : Matrix (Fin 9) (Fin 9) ℝ}
    (hζ : ∀ j k : Fin 9, vdpSubsysOf k ∉ vdpPrintedNeighbors (vdpSubsysOf j) → ζ j k = 0) :
    HasNeighborScope (vdpSubsysG ζ) vdpPrintedNeighbors := by
  rw [hasNeighborScope_iff]
  intro i
  refine ⟨vdpPrintedNeighbors_self i, fun r v hv ↦ ?_⟩
  dsimp [vdpSubsysG] at hv
  by_cases h0 : (vdpIdxToOsc ⟨i, r⟩).2 = 0
  · rw [ite_eq_left h0] at hv
    simp at hv
  · rw [ite_eq_right h0] at hv
    set j := (vdpIdxToOsc ⟨i, r⟩).1
    have hj_sub : vdpSubsysOf j = i := vdpIdxToOsc_fst_subsysOf ⟨i, r⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with hv0 | hvs
    · have hv_eq : v = vdpOscToIdx (j, 0) :=
        Finset.mem_singleton.mp (by rwa [MvPolynomial.vars_X] at hv0)
      rw [hv_eq, vdpOscToIdx_fst, hj_sub]
      exact vdpPrintedNeighbors_self i
    · obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvs)
      have hne : ζ j k ≠ 0 := fun h0' ↦ by simp [h0'] at hvk
      have hk_nb : vdpSubsysOf k ∈ vdpPrintedNeighbors (vdpSubsysOf j) :=
        by_contra fun hnot ↦ hne (hζ j k hnot)
      have hvk_eq : v = vdpOscToIdx (k, 1) := by
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvk) with hvc | hvx
        · simp at hvc
        · exact Finset.mem_singleton.mp (by rwa [MvPolynomial.vars_X] at hvx)
      rwa [hvk_eq, vdpOscToIdx_fst, ← hj_sub]

/-- Printed isolated dynamics `f_2` for subsystem `S_2`. -/
noncomputable def vdpS2ExactF : Fin (vdpNDim 1) → MvPolynomial (Fin (vdpNDim 1)) ℝ :=
  ![X 1, C 0.12 * X 0 * X 3 - X 0 - C 0.41 * X 1 * (1 - X 0 ^ 2),
    X 3, C 0.04 * X 2 * X 1 - X 2 - C 1.44 * X 3 * (1 - X 2 ^ 2)]

/-- Printed interaction dynamics `g_2` for subsystem `S_2`. -/
noncomputable def vdpS2ExactG :
    Fin (vdpNDim 1) → MvPolynomial (Σ l : Fin 7, Fin (vdpNDim l)) ℝ :=
  ![0, -C 0.07 * X ⟨0, 1⟩ * X ⟨1, 0⟩,
    0, C 0.01 * X ⟨0, 1⟩ * X ⟨1, 2⟩ + C 0.06 * X ⟨2, 1⟩ * X ⟨1, 2⟩ +
      C 0.1 * X ⟨5, 1⟩ * X ⟨1, 2⟩]

/-- Exact match of `vdpSubsysF μ ζ 1` with the printed `S_2` dynamics `vdpS2ExactF`. -/
theorem vdpSubsysF_one_eq_vdpS2ExactF {μ : Fin 9 → ℝ} {ζ : Matrix (Fin 9) (Fin 9) ℝ}
    (hμ1 : μ 1 = -0.41) (hμ2 : μ 2 = -1.44) (hζ12 : ζ 1 2 = 0.12) (hζ21 : ζ 2 1 = 0.04) :
    vdpSubsysF μ ζ 1 = vdpS2ExactF := by
  apply funext
  intro r
  apply MvPolynomial.funext
  intro y
  fin_cases r
  · simp [vdpSubsysF, vdpS2ExactF, vdpIdxToOsc, vdpLocalCoord, vdpOscToIdx]
  · have hf : (Finset.univ.erase (1 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 1) = {2} := by
      decide
    dsimp [vdpSubsysF, vdpS2ExactF, vdpIdxToOsc]
    rw [hf]
    simp only [vdpLocalCoord, vdpOscToIdx, hμ1, hζ12, Finset.sum_singleton,
      map_add, map_sub, map_one, map_mul, map_pow, map_neg, eval_C, eval_X]
    norm_num
    ring
  · simp [vdpSubsysF, vdpS2ExactF, vdpIdxToOsc, vdpLocalCoord, vdpOscToIdx]
  · have hf : (Finset.univ.erase (2 : Fin 9)).filter (fun k ↦ vdpSubsysOf k = 1) = {1} := by
      decide
    dsimp [vdpSubsysF, vdpS2ExactF, vdpIdxToOsc]
    rw [hf]
    simp only [vdpLocalCoord, vdpOscToIdx, hμ2, hζ21, Finset.sum_singleton,
      map_add, map_sub, map_one, map_mul, map_pow, map_neg, eval_C, eval_X]
    norm_num
    ring

/-- Exact match of `vdpSubsysG ζ 1` with the printed `S_2` interaction vector `vdpS2ExactG`. -/
theorem vdpSubsysG_one_eq_vdpS2ExactG {ζ : Matrix (Fin 9) (Fin 9) ℝ}
    (hζ10 : ζ 1 0 = -0.07) (hζ1_other : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → ζ 1 k = 0)
    (hζ20 : ζ 2 0 = 0.01) (hζ23 : ζ 2 3 = 0.06) (hζ27 : ζ 2 7 = 0.1)
    (hζ2_other : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 → k ≠ 7 → ζ 2 k = 0) :
    vdpSubsysG ζ 1 = vdpS2ExactG := by
  apply funext
  intro r
  apply MvPolynomial.funext
  intro x
  fin_cases r
  · simp [vdpSubsysG, vdpS2ExactG, vdpIdxToOsc]
  · have hg : (Finset.univ.erase (1 : Fin 9)).filter (fun k ↦ vdpSubsysOf k ≠ 1) =
        {0, 3, 4, 5, 6, 7, 8} := by decide
    dsimp [vdpSubsysG, vdpS2ExactG, vdpIdxToOsc]
    rw [hg]
    simp only [vdpOscToIdx, Fin.isValue, map_mul, map_neg, map_sum, eval_C, eval_X]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hζ10]
    norm_num [hζ1_other 3 (by decide) (by decide) (by decide),
      hζ1_other 4 (by decide) (by decide) (by decide),
      hζ1_other 5 (by decide) (by decide) (by decide),
      hζ1_other 6 (by decide) (by decide) (by decide),
      hζ1_other 7 (by decide) (by decide) (by decide),
      hζ1_other 8 (by decide) (by decide) (by decide)]
    ring
  · simp [vdpSubsysG, vdpS2ExactG, vdpIdxToOsc]
  · have hg : (Finset.univ.erase (2 : Fin 9)).filter (fun k ↦ vdpSubsysOf k ≠ 1) =
        {0, 3, 4, 5, 6, 7, 8} := by decide
    dsimp [vdpSubsysG, vdpS2ExactG, vdpIdxToOsc]
    rw [hg]
    simp only [vdpOscToIdx, Fin.isValue, map_mul, map_sum, eval_C, eval_X]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, not_false_eq_true, Finset.sum_singleton, hζ20, hζ23, hζ27]
    norm_num [hζ2_other 4 (by decide) (by decide) (by decide) (by decide) (by decide),
      hζ2_other 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hζ2_other 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hζ2_other 8 (by decide) (by decide) (by decide) (by decide) (by decide)]
    ring

/-- Printed linear feedback law `F_1^1` for subsystem `S_1`. -/
noncomputable def vdpCtrl1 : Fin (vdpNDim 0) → MvPolynomial (Fin (vdpNDim 0)) ℝ :=
  ![0, -C 0.569 * X 0 - C 2.271 * X 1]

/-- Printed linear feedback law `F_2^1` for subsystem `S_2`. -/
noncomputable def vdpCtrl2 : Fin (vdpNDim 1) → MvPolynomial (Fin (vdpNDim 1)) ℝ :=
  ![0, -C 1.237 * X 1 - C 0.149 * X 0, 0, -C 0.285 * X 2 - C 1.368 * X 3]

/-- Printed linear feedback law `F_5^1` for subsystem `S_5`. -/
noncomputable def vdpCtrl5 : Fin (vdpNDim 4) → MvPolynomial (Fin (vdpNDim 4)) ℝ :=
  ![0, -C 0.504 * X 0 - C 1.539 * X 1]

/-- Printed decentralized feedback controller family across all 7 subsystems. -/
noncomputable def vdpPrintedCtrl : ∀ i : Fin 7, Fin (vdpNDim i) → MvPolynomial (Fin (vdpNDim i)) ℝ
  | 0 => vdpCtrl1
  | 1 => vdpCtrl2
  | 4 => vdpCtrl5
  | _ => 0

/-- Every printed decentralized feedback component vanishes at the origin. -/
theorem vdpPrintedCtrl_eval_zero (i : Fin 7) (r : Fin (vdpNDim i)) :
    eval (0 : Fin (vdpNDim i) → ℝ) (vdpPrintedCtrl i r) = 0 := by
  fin_cases i <;> fin_cases r <;> simp [vdpPrintedCtrl, vdpCtrl1, vdpCtrl2, vdpCtrl5]

/-- Printed decentralized controllers actuate only velocity states (zero on position coords). -/
theorem vdpPrintedCtrl_pos_eq_zero (i : Fin 7) (r : Fin (vdpNDim i))
    (hpos : (vdpIdxToOsc ⟨i, r⟩).2 = 0) :
    vdpPrintedCtrl i r = 0 := by
  fin_cases i <;> fin_cases r <;> simp_all [vdpIdxToOsc, vdpPrintedCtrl, vdpCtrl1, vdpCtrl2,
    vdpCtrl5]

/-- Pointwise bridge relating `controlledSubsystemDyn` to `closedLoopControlledField`. -/
theorem eval_controlledSubsystemDyn {m : ℕ} {n : Fin m → ℕ}
    (V : ∀ i, MvPolynomial (Fin (n i)) ℝ)
    (f : ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ)
    (g : ∀ i, Fin (n i) → MvPolynomial (Σ j, Fin (n j)) ℝ)
    (N : Fin m → Finset (Fin m)) (ε : Fin m → ℕ → ℝ)
    (F : ℕ → ∀ i, Fin (n i) → MvPolynomial (Fin (n i)) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j, Fin (n j))) (v : Σ j, Fin (n j)) :
    eval (x : (Σ j, Fin (n j)) → ℝ) (controlledSubsystemDyn V f g N ε F k v.1 v.2) =
      closedLoopControlledField f g (effectiveFeedback V f g N ε F k) x v := by
  change eval (x : (Σ j, Fin (n j)) → ℝ)
      (ctrlEmbedSubsys v.1 (f v.1 v.2) + g v.1 v.2 +
        ctrlEmbedSubsys v.1 (effectiveFeedback V f g N ε F k v.1 v.2)) = _
  rw [map_add, map_add, eval_ctrlEmbedSubsys, eval_ctrlEmbedSubsys,
    closedLoopControlledField_apply]

/-- Definitional equality for `vdpSubsysF`. -/
theorem vdpSubsysF_def (μ : Fin 9 → ℝ) (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (i : Fin 7) (r : Fin (vdpNDim i)) :
    vdpSubsysF μ ζ i r =
      let jc := vdpIdxToOsc ⟨i, r⟩
      let j := jc.1
      if jc.2 = 0 then X (vdpLocalCoord i j 1)
      else
        let x0 := X (vdpLocalCoord i j 0)
        let x1 := X (vdpLocalCoord i j 1)
        C (μ j) * x1 * (1 - x0 ^ 2) - x0 +
          x0 * ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k = i),
            C (ζ j k) * X (vdpLocalCoord i k 1) := rfl

/-- Definitional equality for `vdpSubsysG`. -/
theorem vdpSubsysG_def (ζ : Matrix (Fin 9) (Fin 9) ℝ)
    (i : Fin 7) (r : Fin (vdpNDim i)) :
    vdpSubsysG ζ i r =
      let jc := vdpIdxToOsc ⟨i, r⟩
      let j := jc.1
      if jc.2 = 0 then 0
      else
        X (vdpOscToIdx (j, 0)) *
          ∑ k ∈ (Finset.univ.erase j).filter (fun k ↦ vdpSubsysOf k ≠ i),
            C (ζ j k) * X (vdpOscToIdx (k, 1)) := rfl

/-- Definitional equality for `vdpPrintedNeighbors`. -/
theorem vdpPrintedNeighbors_def :
    vdpPrintedNeighbors = fun i : Fin 7 ↦ match i with
      | 0 => {0, 1, 4, 6}
      | 1 => {1, 0, 2, 5}
      | 2 => {2, 1, 3}
      | 3 => {3, 2, 6}
      | 4 => {4, 0, 5, 6}
      | 5 => {5, 1, 4}
      | 6 => {6, 0, 3, 4} := by
  funext i; fin_cases i <;> rfl

/-- Definitional equality for `vdpCtrl1`. -/
theorem vdpCtrl1_def : vdpCtrl1 = ![0, -C 0.569 * X 0 - C 2.271 * X 1] := rfl

/-- Definitional equality for `vdpCtrl2`. -/
theorem vdpCtrl2_def :
    vdpCtrl2 = ![0, -C 1.237 * X 1 - C 0.149 * X 0, 0, -C 0.285 * X 2 - C 1.368 * X 3] := rfl

/-- Definitional equality for `vdpCtrl5`. -/
theorem vdpCtrl5_def : vdpCtrl5 = ![0, -C 0.504 * X 0 - C 1.539 * X 1] := rfl

/-- Value of `vdpPrintedCtrl` on subsystem `S_1` (index `0`). -/
@[simp, grind =]
theorem vdpPrintedCtrl_zero : vdpPrintedCtrl 0 = vdpCtrl1 := rfl

/-- Value of `vdpPrintedCtrl` on subsystem `S_2` (index `1`). -/
@[simp, grind =]
theorem vdpPrintedCtrl_one : vdpPrintedCtrl 1 = vdpCtrl2 := rfl

/-- Value of `vdpPrintedCtrl` on subsystem `S_5` (index `4`). -/
@[simp, grind =]
theorem vdpPrintedCtrl_four : vdpPrintedCtrl 4 = vdpCtrl5 := rfl

/-- Value of `vdpPrintedCtrl` on unactuated subsystems `i ∉ {0, 1, 4}`. -/
theorem vdpPrintedCtrl_of_notMem {i : Fin 7} (h0 : i ≠ 0) (h1 : i ≠ 1) (h4 : i ≠ 4) :
    vdpPrintedCtrl i = 0 := by
  fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h4 | rfl

end SubsystemDecomposition

end Papers.arxiv_1501_05266
