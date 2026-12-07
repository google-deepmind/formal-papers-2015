module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Tao, Liqun Zhang, "On The Continuous
   Periodic Weak Solutions Of Boussinesq Equations", arXiv:1511.03448v2 (2015-11-11),
   https://arxiv.org/abs/1511.03448v2. Original paper copyright (c) 2015 Tao Tao, Liqun Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1511_03448.WeakSolutions

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples to Source Discrepancies in the Periodic Boussinesq Formulation

This module proves explicit, non-vacuous counterexamples on the canonical periodic space-time
carrier `T³ × [0, 1]` to four discrepancies in the compiled source statements, all under
standard Lean axioms:

1. **Weak momentum buoyancy sign** (`IsLiteralWeakMomentumSign`, `erratum_weak_momentum_sign`):
   the smooth exact static solution `v = 0`, `p(x, t) = -cos(x₃)`, `θ(x, t) = sin(x₃)` satisfies
   the classical Boussinesq system and the sign-corrected weak formulation, yet fails the literal
   weak momentum identity with the minus sign on the buoyancy term.
2. **Zero-mean obstruction for unguarded background temperatures** (`erratum_thm1_literal_false`):
   without restricting to zero-mean background temperatures, sufficiently large constant
   temperatures in `ThetaClass` preclude any continuous weak solution with prescribed unit
   kinetic energy and bounded uniform temperature deviation.
3. **Zero-mean obstruction for unguarded separable heat sources** (`erratum_thm2_literal_false`):
   without restricting to zero-mean heat sources, a sufficiently large constant heat source in
   `XiClass` precludes any continuous weak solution with prescribed unit kinetic energy.
4. **Missing torus volume factor in the stationary phase bound** (`erratum_propA1_i_literal_false`,
   `erratum_propA1_i_complex_literal_false`): for `c(x) = cos(x₁)`, `k = e₁`, `λ = 1`, `m = 1`,
   the integral norm equals `4π³`, strictly exceeding `[c]₁ / λ¹ ≤ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology
open MeasureTheory Set Filter Topology

/-! ### Section 1: Elementary Smooth Periodic and Bump Helpers -/

private def circleSin (z : AddCircle (2 * Real.pi)) : ℝ :=
  Real.sin (AddCircle.equivIco (2 * Real.pi) 0 z : ℝ)

private def circleCos (z : AddCircle (2 * Real.pi)) : ℝ :=
  Real.cos (AddCircle.equivIco (2 * Real.pi) 0 z : ℝ)

private lemma circleSin_coe (r : ℝ) : circleSin (r : AddCircle (2 * Real.pi)) = Real.sin r := by
  let x₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (r : AddCircle (2 * Real.pi)) : ℝ)
  have hcoe : (x₀ : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIco
  obtain ⟨m, hm⟩ : (r - x₀ : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]; exact hcoe.symm
  have hr : r = x₀ + (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℝ) * (2 * Real.pi) = r - x₀ := by simpa [zsmul_eq_mul] using hm
    linarith
  change Real.sin x₀ = Real.sin r
  rw [hr, Real.sin_periodic.int_mul m x₀]

private lemma circleCos_coe (r : ℝ) : circleCos (r : AddCircle (2 * Real.pi)) = Real.cos r := by
  let x₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (r : AddCircle (2 * Real.pi)) : ℝ)
  have hcoe : (x₀ : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIco
  obtain ⟨m, hm⟩ : (r - x₀ : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]; exact hcoe.symm
  have hr : r = x₀ + (m : ℝ) * (2 * Real.pi) := by
    have : (m : ℝ) * (2 * Real.pi) = r - x₀ := by simpa [zsmul_eq_mul] using hm
    linarith
  change Real.cos x₀ = Real.cos r
  rw [hr, Real.cos_periodic.int_mul m x₀]

private lemma circleSin_sq_add_circleCos_sq (z : AddCircle (2 * Real.pi)) :
    circleSin z ^ 2 + circleCos z ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

private def bumpRaw : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma bumpRaw_integral_pos : 0 < ∫ t in (0 : ℝ)..1, bumpRaw t := by
  refine intervalIntegral.integral_pos zero_lt_one bumpRaw.continuous.continuousOn
    (fun t _ ↦ bumpRaw.nonneg) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have h1 : bumpRaw (1 / 2) = 1 :=
    bumpRaw.one_of_mem_closedBall (Metric.mem_closedBall_self bumpRaw.rIn_pos.le)
  linarith

private def unitBump (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, bumpRaw s)⁻¹ * bumpRaw t

private lemma contDiff_unitBump : ContDiff ℝ ∞ unitBump :=
  contDiff_const.mul bumpRaw.contDiff

private lemma unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t :=
  mul_nonneg (inv_nonneg.mpr bumpRaw_integral_pos.le) bumpRaw.nonneg

private lemma unitBump_eq_zero_of_not_mem {t : ℝ} (ht : t ∉ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    unitBump t = 0 := by
  have hdist : bumpRaw.rOut ≤ dist t (1 / 2) := by
    rw [Real.dist_eq]
    have hlt : t < 1 / 4 ∨ 3 / 4 < t := by
      by_contra h
      push Not at h
      exact ht ⟨h.1, h.2⟩
    rcases hlt with h1 | h2
    · change (1 / 4 : ℝ) ≤ |t - 1 / 2|
      rw [abs_of_neg (by linarith)]; linarith
    · change (1 / 4 : ℝ) ≤ |t - 1 / 2|
      rw [abs_of_pos (by linarith)]; linarith
  simp [unitBump, bumpRaw.zero_of_le_dist hdist]

private lemma integral_unitBump : ∫ t in (0 : ℝ)..1, unitBump t = 1 := by
  simp only [unitBump, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ bumpRaw_integral_pos.ne'

private lemma unitBump_testFun :
    IsPeriodicTestFun (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦ unitBump t) := by
  rw [isPeriodicTestFun_iff]
  exact ⟨contDiff_unitBump.comp contDiff_snd,
    1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num,
    fun _ _ ht ↦ unitBump_eq_zero_of_not_mem ht⟩

private lemma pDiv_zero_torus (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun _ : PeriodicPDE.Torus3 ↦ (0 : Vec3)) x = 0 := by
  rw [PeriodicPDE.pDiv_apply]
  simp only [PiLp.zero_apply, PeriodicPDE.pDeriv_const, Pi.zero_apply, Finset.sum_const_zero]

private lemma pMatDiv_zero_torus (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun _ : PeriodicPDE.Torus3 ↦ (0 : Mat3)) x = 0 := by
  ext i; rw [PeriodicPDE.pMatDiv_apply]
  simp only [Matrix.zero_apply, PeriodicPDE.pDeriv_const, Pi.zero_apply, Finset.sum_const_zero,
    PiLp.zero_apply]

private lemma pJacobian_const_torus (c : Vec3) (x : PeriodicPDE.Torus3) :
    pJacobian (fun _ : PeriodicPDE.Torus3 ↦ c) x = 0 := by
  ext i j
  rw [pJacobian_apply]
  simp only [PeriodicPDE.pDeriv_const, Pi.zero_apply, Matrix.zero_apply]

private lemma pDiv_const_torus (c : Vec3) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun _ : PeriodicPDE.Torus3 ↦ c) x = 0 := by
  rw [PeriodicPDE.pDiv_apply]
  simp only [PeriodicPDE.pDeriv_const, Pi.zero_apply, Finset.sum_const_zero]

private lemma pGrad_const_torus (c : ℝ) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pGrad (fun _ : PeriodicPDE.Torus3 ↦ c) x = 0 := by
  ext i
  rw [PeriodicPDE.pGrad_apply]
  simp only [PeriodicPDE.pDeriv_const, Pi.zero_apply, PiLp.zero_apply]

private lemma inner_e3_self : ⟪e3, e3⟫_ℝ = 1 := by
  change ⟪EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 1
  simp

private lemma norm_e3 : ‖e3‖ = 1 := by
  change ‖EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 1
  simp

private lemma two_pi_cube_gt_one : (1 : ℝ) < (2 * Real.pi) ^ 3 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (6 : ℝ) < 2 * Real.pi := by linarith
  have h2 : (36 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith
  nlinarith

private lemma integrable_torus_of_cont {g : PeriodicPDE.Torus3 → ℝ} (hg : Continuous g) :
    Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma intervalIntegrable_torus_slice_const (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ ∫ _x : PeriodicPDE.Torus3, f t) volume 0 1 := by
  have h : (fun t ↦ ∫ _x : PeriodicPDE.Torus3, f t) = fun t ↦ (2 * Real.pi) ^ 3 * f t := by
    ext t
    rw [MeasureTheory.integral_const, PeriodicPDE.volume_torus_real, smul_eq_mul]
  rw [h]
  exact (continuous_const.mul hf).intervalIntegrable 0 1

private lemma continuous_slice_of_spaceTimeSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : PeriodicPDE.Torus3 → ℝ → E} (hf : IsSpaceTimeSmooth f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun x : PeriodicPDE.Torus3 ↦ f x t) :=
  hf.continuous_uncurry.comp
    (continuous_id.prodMk (continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1))))

private lemma intervalIntegrable_torus_of_continuous {f : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hf : Continuous fun q : SpaceTime ↦ f q.1 q.2) :
    IntervalIntegrable (fun t ↦ ∫ x : PeriodicPDE.Torus3, f x t) volume 0 1 := by
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ ∫ x : PeriodicPDE.Torus3, f x t) :=
    MeasureTheory.continuous_of_dominated
      (bound := fun _ ↦ stSupNorm f)
      (fun t ↦ (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun t ↦ Filter.Eventually.of_forall fun x ↦ norm_le_stSupNorm (F := f) hf x t.2)
      (integrable_torus_of_cont continuous_const)
      (Filter.Eventually.of_forall fun x ↦ hf.comp (continuous_const.prodMk continuous_id))
  exact (ContinuousOn.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦
    (continuousWithinAt_iff_continuousAt_domRestrict _ ht).mpr
      (hcont.continuousAt (x := (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)))

/-- Space-time `L¹` bound for the vertical velocity component against any smooth scalar weight `g`
when the kinetic energy equals `1` at every time `t ∈ [0, 1]`. -/
private lemma abs_integral_mul_v3_le {v : C(SpaceTime, Vec3)}
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2 = 1)
    {g : PeriodicPDE.Torus3 → ℝ → ℝ} (hg : IsSpaceTimeSmooth g) :
    |∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, g x t * ⟪e3, evalST v x t⟫_ℝ| ≤
      stSupNorm g * (((2 * Real.pi) ^ 3 + 1) / 2) := by
  set D := stSupNorm g
  have hD : 0 ≤ D := stSupNorm_nonneg g
  rw [← Real.norm_eq_abs]
  have h1 : ‖∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, g x t * ⟪e3, evalST v x t⟫_ℝ‖ ≤
      (D * (((2 * Real.pi) ^ 3 + 1) / 2)) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hv_cont : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST v x t) :=
      (continuous_evalST v).comp (continuous_id.prodMk continuous_const)
    have hg_cont : Continuous (fun x : PeriodicPDE.Torus3 ↦ g x t) :=
      continuous_slice_of_spaceTimeSmooth hg hmem
    have h_int1 : Integrable (fun x : PeriodicPDE.Torus3 ↦ |g x t * ⟪e3, evalST v x t⟫_ℝ|) :=
      integrable_torus_of_cont ((hg_cont.mul (continuous_const.inner hv_cont)).abs)
    have h_int2 : Integrable (fun x : PeriodicPDE.Torus3 ↦ D * ((1 + ‖evalST v x t‖ ^ 2) / 2)) :=
      integrable_torus_of_cont
        (continuous_const.mul (((continuous_const.add (hv_cont.norm.pow 2)).div_const 2)))
    have hpt : ∀ x : PeriodicPDE.Torus3,
        |g x t * ⟪e3, evalST v x t⟫_ℝ| ≤ D * ((1 + ‖evalST v x t‖ ^ 2) / 2) := fun x ↦ by
      rw [abs_mul]
      have hgb : |g x t| ≤ D := by
        simpa only [Real.norm_eq_abs] using norm_le_stSupNorm hg.continuous_uncurry x hmem
      have hvb : |⟪e3, evalST v x t⟫_ℝ| ≤ (1 + ‖evalST v x t‖ ^ 2) / 2 := by
        have hcs : |⟪e3, evalST v x t⟫_ℝ| ≤ ‖evalST v x t‖ := by
          simpa [norm_e3] using abs_real_inner_le_norm e3 (evalST v x t)
        have ham : ‖evalST v x t‖ ≤ (1 + ‖evalST v x t‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖evalST v x t‖ - 1)]
        exact hcs.trans ham
      exact mul_le_mul hgb hvb (abs_nonneg _) hD
    have hstep1 : ‖∫ x : PeriodicPDE.Torus3, g x t * ⟪e3, evalST v x t⟫_ℝ‖ ≤
        ∫ x : PeriodicPDE.Torus3, |g x t * ⟪e3, evalST v x t⟫_ℝ| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm
          (f := fun x : PeriodicPDE.Torus3 ↦ g x t * ⟪e3, evalST v x t⟫_ℝ)
    have hstep2 : (∫ x : PeriodicPDE.Torus3, |g x t * ⟪e3, evalST v x t⟫_ℝ|) ≤
        ∫ x : PeriodicPDE.Torus3, D * ((1 + ‖evalST v x t‖ ^ 2) / 2) :=
      MeasureTheory.integral_mono h_int1 h_int2 hpt
    have hstep3 : (∫ x : PeriodicPDE.Torus3, D * ((1 + ‖evalST v x t‖ ^ 2) / 2)) =
        D * (((2 * Real.pi) ^ 3 + 1) / 2) := by
      have hi1 : Integrable (fun _ : PeriodicPDE.Torus3 ↦ (1 : ℝ)) :=
        integrable_torus_of_cont continuous_const
      have hi2 : Integrable (fun x : PeriodicPDE.Torus3 ↦ ‖evalST v x t‖ ^ 2) :=
        integrable_torus_of_cont (hv_cont.norm.pow 2)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div,
        MeasureTheory.integral_add hi1 hi2,
        MeasureTheory.integral_const, PeriodicPDE.volume_torus_real, smul_eq_mul, mul_one,
        henergy t hmem]
    exact hstep1.trans (hstep2.trans_eq hstep3)
  simpa using h1

/-! ### Section 2: Erratum 1 — Weak Momentum Buoyancy Sign -/

/-- The literal weak momentum formulation with a minus sign on the buoyancy term
`- θ ⟨e₃, φ⟩`. -/
def IsLiteralWeakMomentumSign (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)) : Prop :=
  ∀ φ : PeriodicPDE.Torus3 → ℝ → Vec3, IsPeriodicTestFun φ →
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, evalST v x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (evalST v x t) (evalST v x t)) +
        evalST p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x -
        evalST θ x t * ⟪e3, φ x t⟫_ℝ) = 0

theorem isLiteralWeakMomentumSign_iff (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)) :
    IsLiteralWeakMomentumSign v p θ ↔
      ∀ φ : PeriodicPDE.Torus3 → ℝ → Vec3, IsPeriodicTestFun φ →
        ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          (⟪timeDeriv φ x t, evalST v x t⟫_ℝ +
            matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (evalST v x t) (evalST v x t)) +
            evalST p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x -
            evalST θ x t * ⟪e3, φ x t⟫_ℝ) = 0 := Iff.rfl

private lemma pDeriv_coord2_fn {B b : AddCircle (2 * Real.pi) → ℝ}
    (hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ B (r : AddCircle (2 * Real.pi))) (b s) s)
    (i : Fin 3) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv i (fun y : PeriodicPDE.Torus3 ↦ B (y 2)) x =
      if i = 2 then b (x 2) else 0 := by
  let x₀ : Vec3 := PeriodicPDE.torusRepr x
  have hlift : PeriodicPDE.lift (fun y : PeriodicPDE.Torus3 ↦ B (y 2)) =
      (fun s : ℝ ↦ B (s : AddCircle (2 * Real.pi))) ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) := by
    ext y; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply]
  have hf : HasFDerivAt (PeriodicPDE.lift fun y : PeriodicPDE.Torus3 ↦ B (y 2))
      ((ContinuousLinearMap.toSpanSingleton ℝ (b (x 2))).comp
        (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ)) x₀ := by
    rw [hlift]
    have hcomp := (hd (x₀ 2)).hasFDerivAt.comp x₀ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).hasFDerivAt
    have hx2 : (x₀ 2 : AddCircle (2 * Real.pi)) = x 2 := by
      have := congrArg (fun y : PeriodicPDE.Torus3 ↦ y 2) (PeriodicPDE.toTorus_torusRepr x)
      simp only [PeriodicPDE.toTorus_apply] at this
      exact this
    simpa [hx2] using hcomp
  rw [PeriodicPDE.pDeriv_apply, hf.fderiv]
  change (EuclideanSpace.single i (1 : ℝ) 2) * b (x 2) = if i = 2 then b (x 2) else 0
  fin_cases i <;> simp

/-- Counterexample refuting the literal weak momentum buoyancy sign: the smooth static field
`(v = 0, p(x, t) = -cos x₃, θ(x, t) = sin x₃)` is an exact smooth solution of the Boussinesq
system (and hence a weak solution under the corrected sign), yet violates
`IsLiteralWeakMomentumSign`. -/
theorem erratum_weak_momentum_sign :
    ∃ (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ),
      ∃ hBR : IsBoussinesqReynolds (fun _ _ ↦ 0) v p θ (fun _ _ ↦ 0) (fun _ _ ↦ 0),
        IsWeakBoussinesqSolution (fun _ _ ↦ 0)
          hBR.smooth_v.toContinuousMap hBR.smooth_p.toContinuousMap
          hBR.smooth_θ.toContinuousMap ∧
        ¬ IsLiteralWeakMomentumSign
          hBR.smooth_v.toContinuousMap hBR.smooth_p.toContinuousMap
          hBR.smooth_θ.toContinuousMap := by
  let v : PeriodicPDE.Torus3 → ℝ → Vec3 := fun _ _ ↦ 0
  let p : PeriodicPDE.Torus3 → ℝ → ℝ := fun x _ ↦ -circleCos (x 2)
  let θ : PeriodicPDE.Torus3 → ℝ → ℝ := fun x _ ↦ circleSin (x 2)
  have hp_sm : IsSpaceTimeSmooth p := by
    rw [isSpaceTimeSmooth_iff]
    have heq : (fun q : Vec3 × ℝ ↦ p (PeriodicPDE.toTorus 3 q.1) q.2) =
        (fun s : ℝ ↦ -Real.cos s) ∘ ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) ∘ Prod.fst) := by
      ext q; simp [p, PeriodicPDE.toTorus_apply, circleCos_coe]
    rw [heq]
    exact (Real.contDiff_cos.neg.comp
      ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst)).contDiffOn
  have hθ_sm : IsSpaceTimeSmooth θ := by
    rw [isSpaceTimeSmooth_iff]
    have heq : (fun q : Vec3 × ℝ ↦ θ (PeriodicPDE.toTorus 3 q.1) q.2) =
        Real.sin ∘ ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) ∘ Prod.fst) := by
      ext q; simp [θ, PeriodicPDE.toTorus_apply, circleSin_coe]
    rw [heq]
    exact (Real.contDiff_sin.comp
      ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst)).contDiffOn
  have hp_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ -circleCos (r : AddCircle (2 * Real.pi)))
        (circleSin (s : AddCircle (2 * Real.pi))) s := fun s ↦ by
    have heq : (fun r : ℝ ↦ -circleCos (r : AddCircle (2 * Real.pi))) = fun r ↦ -Real.cos r := by
      ext r; rw [circleCos_coe]
    rw [heq, circleSin_coe]
    simpa only [neg_neg] using (Real.hasDerivAt_cos s).fun_neg
  have hBR : IsBoussinesqReynolds (fun _ _ ↦ 0) v p θ (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    rw [isBoussinesqReynolds_iff]
    refine ⟨IsSpaceTimeSmooth.const 0, hp_sm, hθ_sm, IsSpaceTimeSmooth.const 0,
      IsSpaceTimeSmooth.const 0, fun _ _ _ ↦ ⟨Matrix.isSymm_zero, Matrix.trace_zero _ _⟩,
      fun x t _ ↦ ?_, fun x _ _ ↦ pDiv_zero_torus x, fun x t _ ↦ ?_⟩
    · have hgrad : PeriodicPDE.pGrad (fun y : PeriodicPDE.Torus3 ↦ -circleCos (y 2)) x =
          circleSin (x 2) • e3 := by
        ext i
        rw [PeriodicPDE.pGrad_apply,
          pDeriv_coord2_fn (B := fun z ↦ -circleCos z) hp_deriv i x, PiLp.smul_apply, smul_eq_mul]
        change (if i = 2 then circleSin (x 2) else 0) =
          circleSin (x 2) * EuclideanSpace.single (2 : Fin 3) (1 : ℝ) i
        fin_cases i <;> simp
      have h0 : (fun _ : PeriodicPDE.Torus3 ↦ outerProd (0 : Vec3) (0 : Vec3)) = fun _ ↦ 0 := by
        ext _ i j; simp [outerProd_apply]
      change timeDeriv (fun _ _ ↦ (0 : Vec3)) x t +
          PeriodicPDE.pMatDiv (fun _ ↦ outerProd (0 : Vec3) (0 : Vec3)) x +
          PeriodicPDE.pGrad (fun y ↦ -circleCos (y 2)) x =
        circleSin (x 2) • e3 + PeriodicPDE.pMatDiv (fun _ ↦ (0 : Mat3)) x
      rw [h0, pMatDiv_zero_torus x, timeDeriv_const, hgrad]; simp
    · have hdt : timeDeriv θ x t = 0 := by simp [θ, timeDeriv_apply]
      have h0 : (fun y : PeriodicPDE.Torus3 ↦ θ y t • (0 : Vec3)) = fun _ ↦ 0 := by
        ext y i; simp
      rw [hdt, h0, pDiv_zero_torus x]
  refine ⟨v, p, θ, hBR, hBR.isWeakBoussinesqSolution_of_zero, fun hlit ↦ ?_⟩
  let φ : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦ (unitBump t * circleSin (x 2)) • e3
  have hφ : IsPeriodicTestFun φ := by
    rw [isPeriodicTestFun_iff]
    refine ⟨?_, 1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, fun x t ht ↦ ?_⟩
    · have heq : (fun q : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 q.1) q.2) =
          fun q : Vec3 × ℝ ↦
            (unitBump q.2 * Real.sin ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) q.1)) • e3 := by
        ext q i; simp [φ, PeriodicPDE.toTorus_apply, circleSin_coe]
      rw [heq]
      exact ((contDiff_unitBump.comp contDiff_snd).mul
        (Real.contDiff_sin.comp ((EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff.comp
          contDiff_fst))).smul contDiff_const
    · simp [φ, unitBump_eq_zero_of_not_mem ht]
  have hsin_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ circleSin (r : AddCircle (2 * Real.pi)))
        (circleCos (s : AddCircle (2 * Real.pi))) s := fun s ↦ by
    have heq : (fun r : ℝ ↦ circleSin (r : AddCircle (2 * Real.pi))) = Real.sin := by
      ext r; rw [circleSin_coe]
    rw [heq, circleCos_coe]
    exact Real.hasDerivAt_sin s
  have hdivφ : ∀ (x : PeriodicPDE.Torus3) (t : ℝ),
      PeriodicPDE.pDiv (fun y ↦ φ y t) x = unitBump t * circleCos (x 2) := fun x t ↦ by
    rw [PeriodicPDE.pDiv_apply, Fin.sum_univ_three]
    have hcomp0 : (fun y : PeriodicPDE.Torus3 ↦ φ y t 0) = fun _ ↦ 0 := by
      ext y; change (unitBump t * circleSin (y 2)) *
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 0 = 0; simp
    have hcomp1 : (fun y : PeriodicPDE.Torus3 ↦ φ y t 1) = fun _ ↦ 0 := by
      ext y; change (unitBump t * circleSin (y 2)) *
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 1 = 0; simp
    have hcomp2 : (fun y : PeriodicPDE.Torus3 ↦ φ y t 2) =
        unitBump t • fun y : PeriodicPDE.Torus3 ↦ circleSin (y 2) := by
      ext y; change (unitBump t * circleSin (y 2)) *
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) 2 = unitBump t * circleSin (y 2); simp
    have hsin_diff : Differentiable ℝ (PeriodicPDE.lift fun y : PeriodicPDE.Torus3 ↦
        circleSin (y 2)) := by
      have heq : PeriodicPDE.lift (fun y : PeriodicPDE.Torus3 ↦ circleSin (y 2)) =
          Real.sin ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) := by
        ext y; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply, circleSin_coe]
      rw [heq]
      exact Real.differentiable_sin.comp (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).differentiable
    rw [hcomp0, hcomp1, hcomp2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const,
      PeriodicPDE.pDeriv_smul 2 (unitBump t) hsin_diff, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      pDeriv_coord2_fn hsin_deriv 2 x]
    simp
  have hzero := (isLiteralWeakMomentumSign_iff _ _ _).mp hlit φ hφ
  have heval : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, evalST hBR.smooth_v.toContinuousMap x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x)
          (outerProd (evalST hBR.smooth_v.toContinuousMap x t)
            (evalST hBR.smooth_v.toContinuousMap x t)) +
        evalST hBR.smooth_p.toContinuousMap x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x -
        evalST hBR.smooth_θ.toContinuousMap x t * ⟪e3, φ x t⟫_ℝ) =
      -((2 * Real.pi) ^ 3) := by
    have hcongr : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        (⟪timeDeriv φ x t, evalST hBR.smooth_v.toContinuousMap x t⟫_ℝ +
          matInner (pJacobian (fun y ↦ φ y t) x)
            (outerProd (evalST hBR.smooth_v.toContinuousMap x t)
              (evalST hBR.smooth_v.toContinuousMap x t)) +
          evalST hBR.smooth_p.toContinuousMap x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x -
          evalST hBR.smooth_θ.toContinuousMap x t * ⟪e3, φ x t⟫_ℝ) =
        ∫ t in (0 : ℝ)..1, ∫ _x : PeriodicPDE.Torus3, (-unitBump t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hv0 : evalST hBR.smooth_v.toContinuousMap x t = 0 := by simp [evalST_of_mem _ _ ht, v]
      have hp0 : evalST hBR.smooth_p.toContinuousMap x t = -circleCos (x 2) := by
        simp [evalST_of_mem _ _ ht, p]
      have hθ0 : evalST hBR.smooth_θ.toContinuousMap x t = circleSin (x 2) := by
        simp [evalST_of_mem _ _ ht, θ]
      have houter0 : outerProd (0 : Vec3) (0 : Vec3) = 0 := by
        ext i j; simp [outerProd_apply]
      have he3φ : ⟪e3, φ x t⟫_ℝ = unitBump t * circleSin (x 2) := by
        simp [φ, inner_smul_right]
      rw [hv0, hp0, hθ0, houter0, hdivφ x t, he3φ, inner_zero_right, matInner_zero_right]
      have hsq := circleSin_sq_add_circleCos_sq (x 2)
      calc 0 + 0 + -circleCos (x 2) * (unitBump t * circleCos (x 2)) -
              circleSin (x 2) * (unitBump t * circleSin (x 2))
          = -unitBump t * (circleSin (x 2) ^ 2 + circleCos (x 2) ^ 2) := by ring
        _ = -unitBump t := by rw [hsq, mul_one]
    rw [hcongr]
    simp_rw [MeasureTheory.integral_const, PeriodicPDE.volume_torus_real, smul_eq_mul, mul_neg]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_unitBump,
      mul_one]
  linarith [two_pi_cube_gt_one]

/-! ### Section 3: Erratum 2 — Unguarded Background Temperature Class `Θ` -/

/-- Counterexample showing that without the zero-mean condition on the background temperature
class `Θ`, there is no positive constant `M` allowing a weak solution with prescribed unit
kinetic energy and uniform temperature deviation `< 4 M` for every `θ₀ ∈ Θ`. -/
theorem erratum_thm1_literal_false :
    ¬ ∃ M : ℝ, 0 < M ∧ ∀ θ₀ ∈ ThetaClass,
      ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
        IsWeakBoussinesqSolution (fun _ _ ↦ 0) v p θ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2 = 1) ∧
        stSupNorm (fun x t ↦ evalST θ x t - θ₀ x) < 4 * M := by
  rintro ⟨M, _hM, hforall⟩
  let η : PeriodicPDE.Torus3 → ℝ → ℝ := fun _ t ↦ unitBump t
  have hη_tf : IsPeriodicTestFun η := unitBump_testFun
  let η' : PeriodicPDE.Torus3 → ℝ → ℝ := timeDeriv η
  have hη'_sm : IsSpaceTimeSmooth η' := hη_tf.timeDeriv.isSpaceTimeSmooth
  set D : ℝ := stSupNorm η'
  set K : ℝ := ((2 * Real.pi) ^ 3 + 1) / 2
  have hD : 0 ≤ D := stSupNorm_nonneg η'
  have hK : 0 ≤ K := by positivity
  let C : ℝ := 4 * M + D * K + 1
  let θ₀ : PeriodicPDE.Torus3 → ℝ := fun _ ↦ C
  have hθ₀_mem : θ₀ ∈ ThetaClass := by
    rw [mem_ThetaClass_iff]
    exact ⟨PeriodicPDE.IsPeriodicSmooth.const C, fun _ ↦ C, fun _ ↦ rfl⟩
  obtain ⟨v, p, θ, hsol, henergy, hclose⟩ := hforall θ₀ hθ₀_mem
  let φ : PeriodicPDE.Torus3 → ℝ → Vec3 := fun _ t ↦ unitBump t • e3
  have hφ_tf : IsPeriodicTestFun φ := by
    rw [isPeriodicTestFun_iff]
    exact ⟨(contDiff_unitBump.comp contDiff_snd).smul contDiff_const,
      1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num,
      fun _ _ ht ↦ by simp [φ, unitBump_eq_zero_of_not_mem ht]⟩
  have hmom := ((isWeakBoussinesqSolution_iff _ _ _ _).mp hsol).1 φ hφ_tf
  have htimeφ : ∀ (x : PeriodicPDE.Torus3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      timeDeriv φ x t = η' x t • e3 := fun x t ht ↦ by
    have hdiff : DifferentiableWithinAt ℝ (fun s ↦ unitBump s) (Set.Icc 0 1) t :=
      (contDiff_unitBump.differentiable (by simp) t).differentiableWithinAt
    rw [timeDeriv_apply,
      show η' x t = derivWithin (fun s ↦ unitBump s) (Set.Icc 0 1) t from timeDeriv_apply η x t]
    exact (hdiff.hasDerivWithinAt.smul_const e3).derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) t ht)
  have hθ_c : Continuous fun q : SpaceTime ↦ evalST θ q.1 q.2 := by
    simpa [evalST_of_mem] using θ.continuous
  have h2_int : IntervalIntegrable
      (fun t ↦ ∫ x : PeriodicPDE.Torus3, evalST θ x t * unitBump t) volume 0 1 :=
    intervalIntegrable_torus_of_continuous (f := fun x t ↦ evalST θ x t * unitBump t)
      (hθ_c.mul (contDiff_unitBump.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hmom_simp : (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      η' x t * ⟪e3, evalST v x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, evalST θ x t * unitBump t) = 0 := by
    have hv_c : Continuous fun q : SpaceTime ↦ evalST v q.1 q.2 := by
      simpa [evalST_of_mem] using v.continuous
    have h1_int : IntervalIntegrable
        (fun t ↦ ∫ x : PeriodicPDE.Torus3, η' x t * ⟪e3, evalST v x t⟫_ℝ) volume 0 1 :=
      intervalIntegrable_torus_of_continuous (f := fun x t ↦ η' x t * ⟪e3, evalST v x t⟫_ℝ)
        (hη'_sm.continuous_uncurry.mul (continuous_const.inner hv_c))
    rw [← intervalIntegral.integral_add h1_int h2_int]
    refine Eq.trans ?_ hmom
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hv_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST v x t) :=
      (continuous_evalST v).comp (continuous_id.prodMk continuous_const)
    have hθ_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST θ x t) :=
      (continuous_evalST θ).comp (continuous_id.prodMk continuous_const)
    have hη'_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ η' x t) :=
      continuous_slice_of_spaceTimeSmooth hη'_sm ht
    rw [← MeasureTheory.integral_add
      (integrable_torus_of_cont (g := fun x ↦ η' x t * ⟪e3, evalST v x t⟫_ℝ)
        (hη'_slice.mul (continuous_const.inner hv_slice)))
      (integrable_torus_of_cont (g := fun x ↦ evalST θ x t * unitBump t)
        (hθ_slice.mul continuous_const))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [htimeφ x t ht, inner_smul_left, conj_trivial, pJacobian_const_torus, matInner_zero_left,
      pDiv_const_torus, mul_zero, add_zero, add_zero]
    simp [φ, inner_smul_right]
  have hvel_bound : |∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      η' x t * ⟪e3, evalST v x t⟫_ℝ| ≤ D * K :=
    abs_integral_mul_v3_le henergy hη'_sm
  have hθ_lower : ∀ (x : PeriodicPDE.Torus3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      D * K + 1 ≤ evalST θ x t := fun x t ht ↦ by
    have hc_diff : Continuous fun q : SpaceTime ↦ evalST θ q.1 q.2 - θ₀ q.1 :=
      hθ_c.sub continuous_const
    have hdist : |evalST θ x t - C| ≤ stSupNorm (fun y s ↦ evalST θ y s - θ₀ y) := by
      simpa only [Real.norm_eq_abs] using
        norm_le_stSupNorm (F := fun y s ↦ evalST θ y s - θ₀ y) hc_diff x ht
    have hlt : |evalST θ x t - C| < 4 * M := hdist.trans_lt hclose
    have h1 := (abs_lt.mp hlt).1
    dsimp only [C] at h1
    linarith
  have hbuoy_lower : (D * K + 1) * (2 * Real.pi) ^ 3 ≤
      ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, evalST θ x t * unitBump t := by
    have hconst : (D * K + 1) * (2 * Real.pi) ^ 3 =
        ∫ t in (0 : ℝ)..1, ∫ _x : PeriodicPDE.Torus3, (D * K + 1) * unitBump t := by
      simp_rw [MeasureTheory.integral_const, PeriodicPDE.volume_torus_real, smul_eq_mul,
        ← mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_unitBump, mul_one, mul_comm]
    rw [hconst]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_torus_slice_const _ (continuous_const.mul contDiff_unitBump.continuous))
      h2_int fun t ht ↦ ?_
    have hθ_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST θ x t) :=
      (continuous_evalST θ).comp (continuous_id.prodMk continuous_const)
    refine MeasureTheory.integral_mono (integrable_torus_of_cont continuous_const)
      (integrable_torus_of_cont (hθ_slice.mul continuous_const)) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_right (hθ_lower x t ht) (unitBump_nonneg t)
  have hneg : -(D * K) ≤ ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      η' x t * ⟪e3, evalST v x t⟫_ℝ := (abs_le.mp hvel_bound).1
  nlinarith [two_pi_cube_gt_one, mul_nonneg hD hK]

/-! ### Section 4: Erratum 3 — Unguarded Separable Heat Source Class `Ξ` -/

/-- Counterexample showing that without the zero-mean condition on the heat source class `Ξ`,
there exists a constant heat source `h ∈ Ξ` admitting no continuous weak Boussinesq solution
with prescribed unit kinetic energy. -/
theorem erratum_thm2_literal_false :
    ∃ h ∈ XiClass, ¬ ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
      IsWeakBoussinesqSolution h v p θ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2 = 1 := by
  let η : PeriodicPDE.Torus3 → ℝ → ℝ := fun _ t ↦ unitBump t
  have hη_tf : IsPeriodicTestFun η := unitBump_testFun
  let η' : PeriodicPDE.Torus3 → ℝ → ℝ := timeDeriv η
  have hη'_tf : IsPeriodicTestFun η' := hη_tf.timeDeriv
  let η'' : PeriodicPDE.Torus3 → ℝ → ℝ := timeDeriv η'
  have hη''_sm : IsSpaceTimeSmooth η'' := hη'_tf.timeDeriv.isSpaceTimeSmooth
  set D₂ : ℝ := stSupNorm η''
  set K : ℝ := ((2 * Real.pi) ^ 3 + 1) / 2
  have hD₂ : 0 ≤ D₂ := stSupNorm_nonneg η''
  have hK : 0 ≤ K := by positivity
  let C : ℝ := D₂ * K + 1
  let h : PeriodicPDE.Torus3 → ℝ → ℝ := fun _ _ ↦ C
  have hh_mem : h ∈ XiClass := by
    rw [mem_XiClass_iff]
    exact ⟨fun _ ↦ C, fun _ ↦ 1, contDiffOn_const, contDiff_const, fun _ _ ↦ (mul_one C).symm⟩
  refine ⟨h, hh_mem, ?_⟩
  rintro ⟨v, p, θ, hsol, henergy⟩
  have hv_c : Continuous fun q : SpaceTime ↦ evalST v q.1 q.2 := by
    simpa [evalST_of_mem] using v.continuous
  have hθ_c : Continuous fun q : SpaceTime ↦ evalST θ q.1 q.2 := by
    simpa [evalST_of_mem] using θ.continuous
  have hη'_const_x : ∀ (x y : PeriodicPDE.Torus3) (t : ℝ), η' x t = η' y t := fun x y t ↦ by
    simp only [η', timeDeriv_apply, η]
  -- Step 1: test temperature equation against ϕ = η
  have htemp := ((isWeakBoussinesqSolution_iff _ _ _ _).mp hsol).2.1 η hη_tf
  have hη'θ_int : IntervalIntegrable
      (fun t ↦ ∫ x : PeriodicPDE.Torus3, η' x t * evalST θ x t) volume 0 1 :=
    intervalIntegrable_torus_of_continuous (f := fun x t ↦ η' x t * evalST θ x t)
      (hη'_tf.continuous_uncurry.mul hθ_c)
  have htemp_eq : (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, η' x t * evalST θ x t) +
      C * (2 * Real.pi) ^ 3 = 0 := by
    have hC_int : C * (2 * Real.pi) ^ 3 =
        ∫ t in (0 : ℝ)..1, ∫ _x : PeriodicPDE.Torus3, C * unitBump t := by
      simp_rw [MeasureTheory.integral_const, PeriodicPDE.volume_torus_real, smul_eq_mul,
        ← mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_unitBump, mul_one, mul_comm]
    rw [hC_int, ← intervalIntegral.integral_add hη'θ_int
      (intervalIntegrable_torus_slice_const (fun t ↦ C * unitBump t)
        (continuous_const.mul contDiff_unitBump.continuous))]
    refine Eq.trans ?_ htemp
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hθ_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST θ x t) :=
      (continuous_evalST θ).comp (continuous_id.prodMk continuous_const)
    have hη'_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ η' x t) :=
      continuous_slice_of_spaceTimeSmooth hη'_tf.isSpaceTimeSmooth ht
    rw [← MeasureTheory.integral_add
      (integrable_torus_of_cont (g := fun x ↦ η' x t * evalST θ x t) (hη'_slice.mul hθ_slice))
      (integrable_torus_of_cont (g := fun _ ↦ C * unitBump t) continuous_const)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hgrad0 : PeriodicPDE.pGrad (fun y ↦ η y t) x = 0 := pGrad_const_torus (unitBump t) x
    rw [hgrad0, inner_zero_right, zero_mul, add_zero]
  -- Step 2: test momentum equation against φ(x, t) = η'(x, t) • e3
  let φ : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦ η' x t • e3
  have hφ_tf : IsPeriodicTestFun φ := by
    rw [isPeriodicTestFun_iff]
    rcases (isPeriodicTestFun_iff η').mp hη'_tf with ⟨hcd, a, b, ha, hab, hb, hsupp⟩
    exact ⟨hcd.smul contDiff_const, a, b, ha, hab, hb,
      fun x t ht ↦ by simp [φ, hsupp x t ht]⟩
  have hmom := ((isWeakBoussinesqSolution_iff _ _ _ _).mp hsol).1 φ hφ_tf
  have htimeφ : ∀ (x : PeriodicPDE.Torus3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      timeDeriv φ x t = η'' x t • e3 := fun x t ht ↦ by
    have hdiff : DifferentiableWithinAt ℝ (fun s ↦ η' x s) (Set.Icc 0 1) t :=
      (((hη'_tf.isSpaceTimeSmooth.contDiffOn_time x).of_le
        (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn one_ne_zero t ht)
    rw [timeDeriv_apply,
      show η'' x t = derivWithin (fun s ↦ η' x s) (Set.Icc 0 1) t from timeDeriv_apply η' x t]
    exact (hdiff.hasDerivWithinAt.smul_const e3).derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) t ht)
  have hη''v_int : IntervalIntegrable
      (fun t ↦ ∫ x : PeriodicPDE.Torus3, η'' x t * ⟪e3, evalST v x t⟫_ℝ) volume 0 1 :=
    intervalIntegrable_torus_of_continuous (f := fun x t ↦ η'' x t * ⟪e3, evalST v x t⟫_ℝ)
      (hη''_sm.continuous_uncurry.mul (continuous_const.inner hv_c))
  have hmom_eq : (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      η'' x t * ⟪e3, evalST v x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, η' x t * evalST θ x t) = 0 := by
    rw [← intervalIntegral.integral_add hη''v_int hη'θ_int]
    refine Eq.trans ?_ hmom
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hv_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST v x t) :=
      (continuous_evalST v).comp (continuous_id.prodMk continuous_const)
    have hθ_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST θ x t) :=
      (continuous_evalST θ).comp (continuous_id.prodMk continuous_const)
    have hη'_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ η' x t) :=
      continuous_slice_of_spaceTimeSmooth hη'_tf.isSpaceTimeSmooth ht
    have hη''_slice : Continuous (fun x : PeriodicPDE.Torus3 ↦ η'' x t) :=
      continuous_slice_of_spaceTimeSmooth hη''_sm ht
    rw [← MeasureTheory.integral_add
      (integrable_torus_of_cont (g := fun x ↦ η'' x t * ⟪e3, evalST v x t⟫_ℝ)
        (hη''_slice.mul (continuous_const.inner hv_slice)))
      (integrable_torus_of_cont (g := fun x ↦ η' x t * evalST θ x t) (hη'_slice.mul hθ_slice))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hφ_const : (fun y : PeriodicPDE.Torus3 ↦ φ y t) = fun _ ↦ η' x t • e3 := by
      ext y i; simp [φ, hη'_const_x y x t]
    rw [htimeφ x t ht, hφ_const, inner_smul_left, conj_trivial, pJacobian_const_torus,
      matInner_zero_left, pDiv_const_torus, mul_zero, add_zero, add_zero]
    simp [φ, inner_smul_right, mul_comm]
  -- Step 3: combine with the L¹ vertical-velocity bound
  have hvel_bound : |∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      η'' x t * ⟪e3, evalST v x t⟫_ℝ| ≤ D₂ * K :=
    abs_integral_mul_v3_le henergy hη''_sm
  have hle : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      η'' x t * ⟪e3, evalST v x t⟫_ℝ ≤ D₂ * K := (abs_le.mp hvel_bound).2
  nlinarith [two_pi_cube_gt_one, mul_nonneg hD₂ hK]

/-! ### Section 5: Erratum 4 — Missing `(2π)³` Volume Factor in Stationary Phase -/

/-- First standard integer frequency vector `e₁ = (1, 0, 0)`. -/
private def freqE1 : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0

private lemma freqE1_ne_zero : freqE1 ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [freqE1] at this

private lemma norm_freqVec_freqE1 : ‖PeriodicPDE.freqVec freqE1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [freqE1]

private lemma circleCos_eq_oscExp (x : PeriodicPDE.Torus3) :
    (circleCos (x 0) : ℂ) =
      (1 / 2 : ℂ) * PeriodicPDE.oscExp freqE1 x +
        (1 / 2 : ℂ) * PeriodicPDE.oscExp (-freqE1) x := by
  obtain ⟨y, rfl⟩ := PeriodicPDE.surjective_toTorus 3 x
  rw [PeriodicPDE.toTorus_apply, circleCos_coe, PeriodicPDE.oscExp_toTorus,
    PeriodicPDE.oscExp_toTorus]
  simp only [Fin.sum_univ_three, freqE1, Pi.neg_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, Fin.reduceEq, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero,
    Int.cast_neg, neg_mul]
  rw [Complex.ofReal_cos, Complex.cos]
  ring_nf

/-- Counterexample showing that the literal stationary phase bound without the `(2π)³` torus
volume factor fails for real-valued smooth periodic amplitudes (`c(x) = cos x₁`, `k = e₁`,
`λ = 1`, `m = 1`). -/
theorem erratum_propA1_i_literal_false :
    ∃ (k : Fin 3 → ℤ) (lam m : ℕ) (c : PeriodicPDE.Torus3 → ℝ),
      k ≠ 0 ∧ 1 ≤ lam ∧ PeriodicPDE.IsPeriodicSmooth c ∧
      PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ m <
        ‖∫ x : PeriodicPDE.Torus3,
          (c x : ℂ) * PeriodicPDE.oscExp (fun i ↦ (lam : ℤ) * k i) x‖ := by
  let c : PeriodicPDE.Torus3 → ℝ := fun x ↦ circleCos (x 0)
  have hc_lift : PeriodicPDE.lift c = Real.cos ∘ (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ) := by
    ext y; simp [c, PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply, circleCos_coe]
  have hc_sm : PeriodicPDE.IsPeriodicSmooth c := by
    rw [PeriodicPDE.isPeriodicSmooth_iff, hc_lift]
    exact Real.contDiff_cos.comp (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).contDiff
  have hsemi : PeriodicPDE.derivSeminorm 1 c ≤ 1 := by
    refine (PeriodicPDE.derivSeminorm_le_iff (hc_sm.contDiff 1)).mpr fun y ↦ ?_
    rw [norm_iteratedFDeriv_one, hc_lift]
    have hfd : HasFDerivAt (Real.cos ∘ (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ))
        ((ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (y 0))).comp
          (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ)) y :=
      (Real.hasDerivAt_cos (y 0)).hasFDerivAt.comp y
        (EuclideanSpace.proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg]
    have hsin : |Real.sin (y 0)| ≤ 1 := Real.abs_sin_le_one (y 0)
    have hv0 : |v 0| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    calc |v 0| * |Real.sin (y 0)| ≤ ‖v‖ * 1 := mul_le_mul hv0 hsin (abs_nonneg _) (norm_nonneg v)
      _ = ‖v‖ := mul_one _
  have hint_eq : ∫ x : PeriodicPDE.Torus3,
      (c x : ℂ) * PeriodicPDE.oscExp (fun i ↦ (1 : ℤ) * freqE1 i) x =
      ((2 * Real.pi) ^ 3 / 2 : ℂ) := by
    have hosc_eq : (fun i ↦ (1 : ℤ) * freqE1 i) = freqE1 := by ext i; simp
    rw [hosc_eq]
    have hprod : ∀ x : PeriodicPDE.Torus3,
        (c x : ℂ) * PeriodicPDE.oscExp freqE1 x =
          (1 / 2 : ℂ) * PeriodicPDE.oscExp (fun i ↦ 2 * freqE1 i) x + (1 / 2 : ℂ) := fun x ↦ by
      change (circleCos (x 0) : ℂ) * PeriodicPDE.oscExp freqE1 x = _
      rw [circleCos_eq_oscExp x]
      obtain ⟨y, rfl⟩ := PeriodicPDE.surjective_toTorus 3 x
      simp only [PeriodicPDE.oscExp_toTorus, Fin.sum_univ_three, freqE1, Pi.neg_apply,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, Fin.reduceEq, Int.cast_one, one_mul,
        Int.cast_zero, zero_mul, neg_zero, add_zero, Int.cast_neg, neg_mul, mul_zero, mul_one,
        Int.cast_ofNat]
      rw [add_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : Complex.I * (y.ofLp 0 : ℂ) + Complex.I * (y.ofLp 0 : ℂ) =
          Complex.I * (2 * (y.ofLp 0 : ℂ)) := by ring
      have h2 : Complex.I * -(y.ofLp 0 : ℂ) + Complex.I * (y.ofLp 0 : ℂ) = 0 := by ring
      rw [h1, h2, Complex.exp_zero, mul_one]
    simp_rw [hprod]
    have h2e1_ne : (fun i ↦ 2 * freqE1 i) ≠ 0 := by
      intro h; have := congrFun h 0; simp [freqE1] at this
    have hi1 : Integrable (fun x : PeriodicPDE.Torus3 ↦
        (1 / 2 : ℂ) * PeriodicPDE.oscExp (fun i ↦ 2 * freqE1 i) x) :=
      (continuous_const.mul
        (PeriodicPDE.isPeriodicSmooth_oscExp _).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun _ : PeriodicPDE.Torus3 ↦ (1 / 2 : ℂ)) :=
      continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
      PeriodicPDE.integral_oscExp_eq_zero h2e1_ne, mul_zero, zero_add,
      MeasureTheory.integral_const, PeriodicPDE.volume_torus_real, Complex.real_smul]
    push_cast; ring
  refine ⟨freqE1, 1, 1, c, freqE1_ne_zero, le_rfl, hc_sm, ?_⟩
  simp only [Nat.cast_one]
  rw [hint_eq]
  have hnorm : ‖((2 * Real.pi) ^ 3 / 2 : ℂ)‖ = (2 * Real.pi) ^ 3 / 2 := by
    rw [show ((2 * Real.pi) ^ 3 / 2 : ℂ) = (((2 * Real.pi) ^ 3 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, pow_one, div_one]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : (6 : ℝ) < 2 * Real.pi := by linarith
  have h2 : (36 : ℝ) < (2 * Real.pi) ^ 2 := by nlinarith
  nlinarith

/-- Complex-valued version of `erratum_propA1_i_literal_false`, using the same smooth periodic
amplitude `c(x) = cos x₁` viewed in `ℂ`. -/
theorem erratum_propA1_i_complex_literal_false :
    ∃ (k : Fin 3 → ℤ) (lam m : ℕ) (c : PeriodicPDE.Torus3 → ℂ),
      k ≠ 0 ∧ 1 ≤ lam ∧ PeriodicPDE.IsPeriodicSmooth c ∧
      PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ m <
        ‖∫ x : PeriodicPDE.Torus3,
          c x * PeriodicPDE.oscExp (fun i ↦ (lam : ℤ) * k i) x‖ := by
  obtain ⟨k, lam, m, c, hk, hlam, hc_sm, hlt⟩ := erratum_propA1_i_literal_false
  refine ⟨k, lam, m, fun x ↦ (c x : ℂ), hk, hlam, hc_sm.comp_smooth Complex.ofRealCLM.contDiff, ?_⟩
  have hsemi_le : PeriodicPDE.derivSeminorm m (fun x ↦ (c x : ℂ)) ≤
      PeriodicPDE.derivSeminorm m c := by
    have hsm_c : PeriodicPDE.IsPeriodicSmooth (Complex.ofRealCLM ∘ c) :=
      hc_sm.comp_smooth Complex.ofRealCLM.contDiff
    refine (PeriodicPDE.derivSeminorm_le_iff (hsm_c.contDiff m)).mpr fun y ↦ ?_
    have hlift : PeriodicPDE.lift (Complex.ofRealCLM ∘ c) =
        Complex.ofRealCLM ∘ PeriodicPDE.lift c := by
      ext z; simp [PeriodicPDE.lift_apply]
    rw [hlift, Complex.ofRealCLM.iteratedFDeriv_comp_left ((hc_sm.contDiff m).contDiffAt) le_rfl]
    calc ‖Complex.ofRealCLM.compContinuousMultilinearMap
            (iteratedFDeriv ℝ m (PeriodicPDE.lift c) y)‖
        ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ m (PeriodicPDE.lift c) y‖ :=
          Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * PeriodicPDE.derivSeminorm m c := by
          have hnorm_ofReal : ‖Complex.ofRealCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
          exact mul_le_mul hnorm_ofReal
            (PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm (hc_sm.contDiff m) y)
            (norm_nonneg _) zero_le_one
      _ = PeriodicPDE.derivSeminorm m c := one_mul _
  exact (div_le_div_of_nonneg_right hsemi_le (by positivity)).trans_lt hlt

end Papers.arxiv_1511_03448
