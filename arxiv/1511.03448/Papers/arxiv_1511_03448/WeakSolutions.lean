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

public import Papers.arxiv_1511_03448.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Weak Boussinesq Solutions, Uniform Limit Theorem, and Admissible Background Classes

This module proves that smooth solutions of the Boussinesq-Reynolds system satisfy the weak
Boussinesq identities up to Reynolds stress and temperature flux error terms, establishes the
uniform limit theorem passing from smooth Boussinesq-Reynolds sequences to continuous periodic
weak solutions of the Boussinesq equations, and defines the admissible background temperature
classes `Θ`, `Θ₀` and heat source classes `Ξ`, `Ξ₀` together with their exact static solutions.
All results are proved under standard Lean axioms.

## Main declarations

- **Weak Boussinesq-Reynolds identities**:
  `Papers.arxiv_1511_03448.IsBoussinesqReynolds.weak_momentum`,
  `Papers.arxiv_1511_03448.IsBoussinesqReynolds.weak_temperature`,
  `Papers.arxiv_1511_03448.IsBoussinesqReynolds.weak_div`,
  `Papers.arxiv_1511_03448.IsBoussinesqReynolds.isWeakBoussinesqSolution_of_zero`.
- **Uniform limit theorem**: `Papers.arxiv_1511_03448.isWeakBoussinesqSolution_of_tendsto`.
- **Admissible classes and exact background solutions**:
  `Papers.arxiv_1511_03448.ThetaClass`, `Papers.arxiv_1511_03448.ThetaZeroMean`,
  `Papers.arxiv_1511_03448.exists_boussinesqReynolds_of_mem_ThetaZeroMean`,
  `Papers.arxiv_1511_03448.XiClass`, `Papers.arxiv_1511_03448.XiZeroMean`,
  `Papers.arxiv_1511_03448.exists_boussinesqReynolds_of_mem_XiZeroMean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology
open MeasureTheory Set Filter Topology

private def mat3EntryCLM (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm M

private lemma integrable_torus_of_cont {g : PeriodicPDE.Torus3 → ℝ} (hg : Continuous g) :
    Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_torus_slice (g : PeriodicPDE.Torus3 → ℝ → ℝ)
    (hg : Continuous fun p : SpaceTime ↦ g p.1 p.2) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : PeriodicPDE.Torus3 ↦ g x t) :=
  integrable_torus_of_cont
    (hg.comp (continuous_id.prodMk (continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)))))

private lemma integrable_uncurry_of_continuous {g : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hg : Continuous fun p : SpaceTime ↦ g p.1 p.2) :
    Integrable (Function.uncurry fun t x ↦ g x t)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod volume) := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  let G : ℝ × PeriodicPDE.Torus3 → ℝ := fun q ↦ g q.2 (clamp q.1).1
  have hclamp : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hG_cont : Continuous G := hg.comp (continuous_snd.prodMk (hclamp.comp continuous_fst))
  obtain ⟨M, hM⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ : IsCompact (Set.univ : Set PeriodicPDE.Torus3))).image hG_cont.norm).bddAbove
  have hae : ∀ᵐ q ∂((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
      (volume : Measure PeriodicPDE.Torus3)), q.1 ∈ Set.uIoc (0 : ℝ) 1 := by
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), t ∈ Set.uIoc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_uIoc
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_uIoc.preimage measurable_fst)]
    exact h1.mono fun _ ht ↦ Filter.Eventually.of_forall fun _ ↦ ht
  have hEq : (Function.uncurry fun t x ↦ g x t) =ᵐ[(volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
      (volume : Measure PeriodicPDE.Torus3)] G := by
    filter_upwards [hae] with q hq
    rw [Set.uIoc_of_le zero_le_one] at hq
    have hm : q.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hq
    simp [Function.uncurry, G, clamp, min_eq_right hm.2, max_eq_right hm.1]
  have hfin : IsFiniteMeasure ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod
      (volume : Measure PeriodicPDE.Torus3)) := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_uIoc, PeriodicPDE.volume_torus_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine Integrable.of_bound (hG_cont.aestronglyMeasurable.congr hEq.symm) (max M 0) ?_
  filter_upwards [hae] with q hq
  rw [Set.uIoc_of_le zero_le_one] at hq
  have hm : q.1 ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hq
  have hqG : (Function.uncurry fun t x ↦ g x t) q = G q := by
    simp [Function.uncurry, G, clamp, min_eq_right hm.2, max_eq_right hm.1]
  rw [hqG]
  exact (hM ⟨q, ⟨hm, Set.mem_univ _⟩, rfl⟩).trans (le_max_left _ _)

private lemma intervalIntegrable_torus_of_cont {g : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hg : Continuous fun p : SpaceTime ↦ g p.1 p.2) :
    IntervalIntegrable (fun t ↦ ∫ x : PeriodicPDE.Torus3, g x t) volume 0 1 := by
  rw [intervalIntegrable_iff]
  exact (integrable_uncurry_of_continuous hg).integral_prod_left

private lemma interval_torus_integral_add (f g : PeriodicPDE.Torus3 → ℝ → ℝ)
    (hf : Continuous fun p : SpaceTime ↦ f p.1 p.2)
    (hg : Continuous fun p : SpaceTime ↦ g p.1 p.2) :
    (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, f x t) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, g x t) =
      ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, (f x t + g x t) := by
  rw [← intervalIntegral.integral_add (intervalIntegrable_torus_of_cont hf)
    (intervalIntegrable_torus_of_cont hg)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact (integral_add (integrable_torus_slice f hf ht) (integrable_torus_slice g hg ht)).symm

private lemma interval_torus_integral_sub (f g : PeriodicPDE.Torus3 → ℝ → ℝ)
    (hf : Continuous fun p : SpaceTime ↦ f p.1 p.2)
    (hg : Continuous fun p : SpaceTime ↦ g p.1 p.2) :
    (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, f x t) -
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, g x t) =
      ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, (f x t - g x t) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_torus_of_cont hf)
    (intervalIntegrable_torus_of_cont hg)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact (integral_sub (integrable_torus_slice f hf ht) (integrable_torus_slice g hg ht)).symm

private lemma integral_time_ibp_vec {v φ : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) (hφ : IsPeriodicTestFun φ) :
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, ⟪timeDeriv v x t, φ x t⟫_ℝ =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, ⟪timeDeriv φ x t, v x t⟫_ℝ := by
  have h1 : Continuous fun p : SpaceTime ↦ ⟪timeDeriv v p.1 p.2, φ p.1 p.2⟫_ℝ :=
    hv.timeDeriv.continuous_uncurry.inner hφ.continuous_uncurry
  have h2 : Continuous fun p : SpaceTime ↦ ⟪timeDeriv φ p.1 p.2, v p.1 p.2⟫_ℝ :=
    hφ.timeDeriv.continuous_uncurry.inner hv.continuous_uncurry
  rw [MeasureTheory.intervalIntegral_integral_swap (integrable_uncurry_of_continuous h1),
    MeasureTheory.intervalIntegral_integral_swap (integrable_uncurry_of_continuous h2),
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc1 : ContinuousOn (fun t ↦ ⟪timeDeriv v x t, φ x t⟫_ℝ) (Set.Icc 0 1) :=
    (hv.timeDeriv.contDiffOn_time x).continuousOn.inner
      (hφ.isSpaceTimeSmooth.contDiffOn_time x).continuousOn
  have hc2 : ContinuousOn (fun t ↦ ⟪v x t, timeDeriv φ x t⟫_ℝ) (Set.Icc 0 1) :=
    (hv.contDiffOn_time x).continuousOn.inner
      (hφ.timeDeriv.isSpaceTimeSmooth.contDiffOn_time x).continuousOn
  have hftc : ∫ t in (0 : ℝ)..1, (⟪v x t, timeDeriv φ x t⟫_ℝ + ⟪timeDeriv v x t, φ x t⟫_ℝ) =
      ⟪v x 1, φ x 1⟫_ℝ - ⟪v x 0, φ x 0⟫_ℝ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((hv.contDiffOn_time x).continuousOn.inner
        (hφ.isSpaceTimeSmooth.contDiffOn_time x).continuousOn)
      (fun _ ht ↦ (hasDerivAt_timeDeriv_of_mem_Ioo hv x ht).inner ℝ
        (hasDerivAt_timeDeriv_of_mem_Ioo hφ.isSpaceTimeSmooth x ht))
      ((hc2.add hc1).intervalIntegrable_of_Icc zero_le_one)
  rw [hφ.eq_zero_at_one x, hφ.eq_zero_at_zero x, inner_zero_right, inner_zero_right, sub_self,
    intervalIntegral.integral_add (hc2.intervalIntegrable_of_Icc zero_le_one)
      (hc1.intervalIntegrable_of_Icc zero_le_one)] at hftc
  have hcomm : ∫ t in (0 : ℝ)..1, ⟪v x t, timeDeriv φ x t⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪timeDeriv φ x t, v x t⟫_ℝ :=
    intervalIntegral.integral_congr fun t _ ↦ real_inner_comm _ _
  linarith

private lemma integral_time_ibp_scalar {θ ϕ : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hθ : IsSpaceTimeSmooth θ) (hϕ : IsPeriodicTestFun ϕ) :
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, timeDeriv θ x t * ϕ x t =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, timeDeriv ϕ x t * θ x t := by
  have h1 : Continuous fun p : SpaceTime ↦ timeDeriv θ p.1 p.2 * ϕ p.1 p.2 :=
    hθ.timeDeriv.continuous_uncurry.mul hϕ.continuous_uncurry
  have h2 : Continuous fun p : SpaceTime ↦ timeDeriv ϕ p.1 p.2 * θ p.1 p.2 :=
    hϕ.timeDeriv.continuous_uncurry.mul hθ.continuous_uncurry
  rw [MeasureTheory.intervalIntegral_integral_swap (integrable_uncurry_of_continuous h1),
    MeasureTheory.intervalIntegral_integral_swap (integrable_uncurry_of_continuous h2),
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc1 : ContinuousOn (fun t ↦ timeDeriv θ x t * ϕ x t) (Set.Icc 0 1) :=
    (hθ.timeDeriv.contDiffOn_time x).continuousOn.mul
      (hϕ.isSpaceTimeSmooth.contDiffOn_time x).continuousOn
  have hc2 : ContinuousOn (fun t ↦ θ x t * timeDeriv ϕ x t) (Set.Icc 0 1) :=
    (hθ.contDiffOn_time x).continuousOn.mul
      (hϕ.timeDeriv.isSpaceTimeSmooth.contDiffOn_time x).continuousOn
  have hftc : ∫ t in (0 : ℝ)..1, (timeDeriv θ x t * ϕ x t + θ x t * timeDeriv ϕ x t) =
      θ x 1 * ϕ x 1 - θ x 0 * ϕ x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((hθ.contDiffOn_time x).continuousOn.mul
        (hϕ.isSpaceTimeSmooth.contDiffOn_time x).continuousOn)
      (fun _ ht ↦ (hasDerivAt_timeDeriv_of_mem_Ioo hθ x ht).mul
        (hasDerivAt_timeDeriv_of_mem_Ioo hϕ.isSpaceTimeSmooth x ht))
      ((hc1.add hc2).intervalIntegrable_of_Icc zero_le_one)
  rw [hϕ.eq_zero_at_one x, hϕ.eq_zero_at_zero x, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one)] at hftc
  have hcomm : ∫ t in (0 : ℝ)..1, θ x t * timeDeriv ϕ x t =
      ∫ t in (0 : ℝ)..1, timeDeriv ϕ x t * θ x t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  linarith

section BoussinesqReynoldsWeak

private lemma isSpaceTimeSmooth_outerProd {v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ outerProd (v x t) (v x t)) := by
  rw [isSpaceTimeSmooth_iff]
  have hbil : ContDiff ℝ ∞ (fun p : Vec3 × Vec3 ↦ outerProd p.1 p.2) := by
    refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
    have heq : (fun p : Vec3 × Vec3 ↦ outerProd p.1 p.2 i j) =
        fun p : Vec3 × Vec3 ↦ p.1 i * p.2 j := by ext p; simp [outerProd_apply]
    rw [heq]
    exact ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst).mul
      ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact hbil.comp_contDiffOn
    (((isSpaceTimeSmooth_iff _).mp hv).prodMk ((isSpaceTimeSmooth_iff _).mp hv))

private lemma isSpaceTimeSmooth_pJacobian {φ : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hφ : IsSpaceTimeSmooth φ) :
    IsSpaceTimeSmooth (fun x t ↦ pJacobian (fun y ↦ φ y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  have hc : IsSpaceTimeSmooth (fun x t ↦ φ x t i) :=
    hφ.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff
  simpa only [pJacobian_apply] using (isSpaceTimeSmooth_iff _).mp (hc.pDeriv j)

private lemma continuous_matInner_st {A B : SpaceTime → Mat3}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous fun q : SpaceTime ↦ matInner (A q) (B q) := by
  simp_rw [matInner_def]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((mat3EntryCLM i j).continuous.comp hA).mul ((mat3EntryCLM i j).continuous.comp hB)

private lemma continuous_outerProd_st {u : SpaceTime → Vec3} (hu : Continuous u) :
    Continuous fun q : SpaceTime ↦ outerProd (u q) (u q) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun q : SpaceTime ↦ outerProd (u q) (u q) i j) =
      fun q : SpaceTime ↦ (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (u q) *
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (u q) := by ext q; simp [outerProd_apply]
  rw [heq]
  exact ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp hu).mul
    ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).continuous.comp hu)

/-- Weak momentum identity for any smooth solution of the Boussinesq-Reynolds system. -/
theorem IsBoussinesqReynolds.weak_momentum {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v : PeriodicPDE.Torus3 → ℝ → Vec3} {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R : PeriodicPDE.Torus3 → ℝ → Mat3} {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsBoussinesqReynolds h v p θ R f)
    {φ : PeriodicPDE.Torus3 → ℝ → Vec3} (hφ : IsPeriodicTestFun φ) :
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, v x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (v x t) (v x t)) +
        p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x +
        θ x t * ⟪e3, φ x t⟫_ℝ) =
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      matInner (pJacobian (fun y ↦ φ y t) x) (R x t) := by
  rcases (isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with ⟨hv, hp, hθ, hR, _, _, hmom, _, _⟩
  have hvv := isSpaceTimeSmooth_outerProd hv
  have hJφ := isSpaceTimeSmooth_pJacobian hφ.isSpaceTimeSmooth
  have hc_vt : Continuous fun q : SpaceTime ↦ ⟪timeDeriv v q.1 q.2, φ q.1 q.2⟫_ℝ :=
    hv.timeDeriv.continuous_uncurry.inner hφ.continuous_uncurry
  have hc_divvv : Continuous fun q : SpaceTime ↦
      ⟪PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y q.2) (v y q.2)) q.1, φ q.1 q.2⟫_ℝ :=
    hvv.pMatDiv.continuous_uncurry.inner hφ.continuous_uncurry
  have hc_gradp : Continuous fun q : SpaceTime ↦
      ⟪PeriodicPDE.pGrad (fun y ↦ p y q.2) q.1, φ q.1 q.2⟫_ℝ :=
    hp.pGrad.continuous_uncurry.inner hφ.continuous_uncurry
  have hc_buoy : Continuous fun q : SpaceTime ↦ θ q.1 q.2 * ⟪e3, φ q.1 q.2⟫_ℝ :=
    hθ.continuous_uncurry.mul (continuous_const.inner hφ.continuous_uncurry)
  have hc_divR : Continuous fun q : SpaceTime ↦
      ⟪PeriodicPDE.pMatDiv (fun y ↦ R y q.2) q.1, φ q.1 q.2⟫_ℝ :=
    hR.pMatDiv.continuous_uncurry.inner hφ.continuous_uncurry
  have hc_φt : Continuous fun q : SpaceTime ↦ ⟪timeDeriv φ q.1 q.2, v q.1 q.2⟫_ℝ :=
    hφ.timeDeriv.continuous_uncurry.inner hv.continuous_uncurry
  have hc_Jvv : Continuous fun q : SpaceTime ↦
      matInner (pJacobian (fun y ↦ φ y q.2) q.1) (outerProd (v q.1 q.2) (v q.1 q.2)) :=
    continuous_matInner_st hJφ.continuous_uncurry hvv.continuous_uncurry
  have hc_pdivφ : Continuous fun q : SpaceTime ↦
      p q.1 q.2 * PeriodicPDE.pDiv (fun y ↦ φ y q.2) q.1 :=
    hp.continuous_uncurry.mul hφ.isSpaceTimeSmooth.pDiv.continuous_uncurry
  have htime : (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, ⟪timeDeriv v x t, φ x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        ⟪PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y t) (v y t)) x, φ x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        ⟪PeriodicPDE.pGrad (fun y ↦ p y t) x, φ x t⟫_ℝ) =
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, θ x t * ⟪e3, φ x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        ⟪PeriodicPDE.pMatDiv (fun y ↦ R y t) x, φ x t⟫_ℝ) := by
    rw [interval_torus_integral_add _ _ hc_vt hc_divvv,
      interval_torus_integral_add _ _ (hc_vt.add hc_divvv) hc_gradp,
      interval_torus_integral_add _ _ hc_buoy hc_divR]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have heq := congrArg (fun w : Vec3 ↦ ⟪w, φ x t⟫_ℝ) (hmom x t ht)
    simp only [inner_add_left, inner_smul_left, conj_trivial] at heq; exact heq
  have hibp_t := integral_time_ibp_vec hv hφ
  have hibp_vv : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y t) (v y t)) x, φ x t⟫_ℝ =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (v x t) (v x t)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact integral_inner_pMatDiv_eq_neg_matInner
      (fun i j ↦ ((hvv.comp_smooth (mat3EntryCLM i j).contDiff).isPeriodicSmooth ht).contDiff 1)
      ((hφ.isSpaceTimeSmooth.isPeriodicSmooth ht).contDiff 1)
  have hibp_p : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪PeriodicPDE.pGrad (fun y ↦ p y t) x, φ x t⟫_ℝ =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact integral_inner_pGrad_eq_neg_pDiv ((hp.isPeriodicSmooth ht).contDiff 1)
      ((hφ.isSpaceTimeSmooth.isPeriodicSmooth ht).contDiff 1)
  have hibp_R : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪PeriodicPDE.pMatDiv (fun y ↦ R y t) x, φ x t⟫_ℝ =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        matInner (pJacobian (fun y ↦ φ y t) x) (R x t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact integral_inner_pMatDiv_eq_neg_matInner
      (fun i j ↦ ((hR.comp_smooth (mat3EntryCLM i j).contDiff).isPeriodicSmooth ht).contDiff 1)
      ((hφ.isSpaceTimeSmooth.isPeriodicSmooth ht).contDiff 1)
  have hsplit : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, v x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (v x t) (v x t)) +
        p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x +
        θ x t * ⟪e3, φ x t⟫_ℝ) =
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, ⟪timeDeriv φ x t, v x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (v x t) (v x t))) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, θ x t * ⟪e3, φ x t⟫_ℝ) := by
    rw [interval_torus_integral_add _ _ hc_φt hc_Jvv,
      interval_torus_integral_add _ _ (hc_φt.add hc_Jvv) hc_pdivφ,
      interval_torus_integral_add _ _ ((hc_φt.add hc_Jvv).add hc_pdivφ) hc_buoy]
  rw [hsplit]; linarith

/-- Weak temperature identity for any smooth solution of the Boussinesq-Reynolds system. -/
theorem IsBoussinesqReynolds.weak_temperature {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v : PeriodicPDE.Torus3 → ℝ → Vec3} {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R : PeriodicPDE.Torus3 → ℝ → Mat3} {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsBoussinesqReynolds h v p θ R f)
    {ϕ : PeriodicPDE.Torus3 → ℝ → ℝ} (hϕ : IsPeriodicTestFun ϕ) :
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (timeDeriv ϕ x t * θ x t +
        ⟪v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ x t +
        h x t * ϕ x t) =
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪PeriodicPDE.pGrad (fun y ↦ ϕ y t) x, f x t⟫_ℝ := by
  rcases (isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with ⟨hv, _, hθ, _, hf, _, _, _, htemp⟩
  have hθv : IsSpaceTimeSmooth (fun x t ↦ θ x t • v x t) := hθ.smul hv
  have hh_cont : Continuous fun q : SpaceTime ↦ h q.1 q.2 := by
    have heq : (fun q : SpaceTime ↦ h q.1 q.2) = fun q : SpaceTime ↦
        timeDeriv θ q.1 q.2 + PeriodicPDE.pDiv (fun y ↦ θ y q.2 • v y q.2) q.1 -
          PeriodicPDE.pDiv (fun y ↦ f y q.2) q.1 := by
      ext q; linarith [htemp q.1 q.2.1 q.2.2]
    rw [heq]
    exact (hθ.timeDeriv.continuous_uncurry.add hθv.pDiv.continuous_uncurry).sub
      hf.pDiv.continuous_uncurry
  have hc_θt : Continuous fun q : SpaceTime ↦ timeDeriv θ q.1 q.2 * ϕ q.1 q.2 :=
    hθ.timeDeriv.continuous_uncurry.mul hϕ.continuous_uncurry
  have hc_divθv : Continuous fun q : SpaceTime ↦
      PeriodicPDE.pDiv (fun y ↦ θ y q.2 • v y q.2) q.1 * ϕ q.1 q.2 :=
    hθv.pDiv.continuous_uncurry.mul hϕ.continuous_uncurry
  have hc_hϕ : Continuous fun q : SpaceTime ↦ h q.1 q.2 * ϕ q.1 q.2 :=
    hh_cont.mul hϕ.continuous_uncurry
  have hc_divf : Continuous fun q : SpaceTime ↦
      PeriodicPDE.pDiv (fun y ↦ f y q.2) q.1 * ϕ q.1 q.2 :=
    hf.pDiv.continuous_uncurry.mul hϕ.continuous_uncurry
  have hc_ϕt : Continuous fun q : SpaceTime ↦ timeDeriv ϕ q.1 q.2 * θ q.1 q.2 :=
    hϕ.timeDeriv.continuous_uncurry.mul hθ.continuous_uncurry
  have hc_adv : Continuous fun q : SpaceTime ↦
      ⟪v q.1 q.2, PeriodicPDE.pGrad (fun y ↦ ϕ y q.2) q.1⟫_ℝ * θ q.1 q.2 :=
    (hv.continuous_uncurry.inner hϕ.isSpaceTimeSmooth.pGrad.continuous_uncurry).mul
      hθ.continuous_uncurry
  have htime : (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, timeDeriv θ x t * ϕ x t) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        PeriodicPDE.pDiv (fun y ↦ θ y t • v y t) x * ϕ x t) =
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, h x t * ϕ x t) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        PeriodicPDE.pDiv (fun y ↦ f y t) x * ϕ x t) := by
    rw [interval_torus_integral_add _ _ hc_θt hc_divθv,
      interval_torus_integral_add _ _ hc_hϕ hc_divf]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have heq := congrArg (fun a : ℝ ↦ a * ϕ x t) (htemp x t ht)
    linarith
  have hibp_t := integral_time_ibp_scalar hθ hϕ
  have hibp_θv : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      PeriodicPDE.pDiv (fun y ↦ θ y t • v y t) x * ϕ x t =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        ⟪v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ x t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [integral_pDiv_mul_eq_neg_inner_pGrad ((hθv.isPeriodicSmooth ht).contDiff 1)
      ((hϕ.isSpaceTimeSmooth.isPeriodicSmooth ht).contDiff 1)]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [inner_smul_left, conj_trivial, mul_comm])
  have hibp_f : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      PeriodicPDE.pDiv (fun y ↦ f y t) x * ϕ x t =
      -∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        ⟪PeriodicPDE.pGrad (fun y ↦ ϕ y t) x, f x t⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [integral_pDiv_mul_eq_neg_inner_pGrad ((hf.isPeriodicSmooth ht).contDiff 1)
      ((hϕ.isSpaceTimeSmooth.isPeriodicSmooth ht).contDiff 1)]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hsplit : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (timeDeriv ϕ x t * θ x t +
        ⟪v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ x t + h x t * ϕ x t) =
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, timeDeriv ϕ x t * θ x t) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
        ⟪v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ x t) +
      (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, h x t * ϕ x t) := by
    rw [interval_torus_integral_add _ _ hc_ϕt hc_adv,
      interval_torus_integral_add _ _ (hc_ϕt.add hc_adv) hc_hϕ]
  rw [hsplit]; linarith

/-- Weak incompressibility identity for any smooth solution of the Boussinesq-Reynolds system. -/
theorem IsBoussinesqReynolds.weak_div {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v : PeriodicPDE.Torus3 → ℝ → Vec3} {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R : PeriodicPDE.Torus3 → ℝ → Mat3} {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsBoussinesqReynolds h v p θ R f)
    {ψ : PeriodicPDE.Torus3 → ℝ → ℝ} (hψ : IsPeriodicTestFun ψ) :
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪v x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ = 0 := by
  rcases (isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with ⟨hv, _, _, _, _, _, _, hdiv, _⟩
  have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ∫ x : PeriodicPDE.Torus3, ⟪v x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ = 0 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hibp := integral_pDiv_mul_eq_neg_inner_pGrad ((hv.isPeriodicSmooth ht).contDiff 1)
      ((hψ.isSpaceTimeSmooth.isPeriodicSmooth ht).contDiff 1)
    have h0 : ∫ x : PeriodicPDE.Torus3, PeriodicPDE.pDiv (fun y ↦ v y t) x * ψ x t = 0 := by
      simp_rw [hdiv _ t ht, zero_mul, integral_zero]
    linarith
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- A smooth Boussinesq-Reynolds solution with `R = 0` and `f = 0` is a weak Boussinesq
solution. -/
theorem IsBoussinesqReynolds.isWeakBoussinesqSolution_of_zero {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v : PeriodicPDE.Torus3 → ℝ → Vec3} {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hBR : IsBoussinesqReynolds h v p θ (fun _ _ ↦ 0) (fun _ _ ↦ 0)) :
    IsWeakBoussinesqSolution h hBR.smooth_v.toContinuousMap hBR.smooth_p.toContinuousMap
      hBR.smooth_θ.toContinuousMap := by
  rw [isWeakBoussinesqSolution_iff]
  refine ⟨fun φ hφ ↦ ?_, fun ϕ hϕ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · have hm := hBR.weak_momentum hφ
    simp only [matInner_zero_right, integral_zero, intervalIntegral.integral_zero] at hm
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hm
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [evalST_of_mem _ _ ht])
  · have ht_eq := hBR.weak_temperature hϕ
    simp only [inner_zero_right, integral_zero, intervalIntegral.integral_zero] at ht_eq
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans ht_eq
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [evalST_of_mem _ _ ht])
  · have hd := hBR.weak_div hψ
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hd
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [evalST_of_mem _ _ ht])

end BoussinesqReynoldsWeak

private lemma abs_interval_torus_integral_le {g : PeriodicPDE.Torus3 → ℝ → ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (hg : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g x t| ≤ C) :
    |∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, g x t| ≤ C * (2 * Real.pi) ^ 3 := by
  rw [← Real.norm_eq_abs]
  have h1 : ‖∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, g x t‖ ≤
      (C * (2 * Real.pi) ^ 3) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := (volume : Measure PeriodicPDE.Torus3)) (C := C)
      (f := fun x : PeriodicPDE.Torus3 ↦ g x t)
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg x t hmem)
    simpa [PeriodicPDE.volume_torus_real] using hnorm
  simpa using h1

private lemma outerProd_sub_norm_le (a b : Vec3) :
    ‖outerProd a a - outerProd b b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  refine (norm_mat3_le_iff (by positivity) _).mpr fun i j ↦ ?_
  simp only [Matrix.sub_apply, outerProd_apply]
  have hsplit : a i * a j - b i * b j = (a i - b i) * a j + b i * (a j - b j) := by ring
  rw [hsplit]
  have ha : ∀ k, |a k| ≤ ‖a‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a k
  have hb : ∀ k, |b k| ≤ ‖b‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b k
  have hab : ∀ k, |a k - b k| ≤ ‖a - b‖ := fun k ↦ by
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (a - b) k
  calc |(a i - b i) * a j + b i * (a j - b j)|
      ≤ |(a i - b i) * a j| + |b i * (a j - b j)| := abs_add_le _ _
    _ = |a i - b i| * |a j| + |b i| * |a j - b j| := by rw [abs_mul, abs_mul]
    _ ≤ ‖a - b‖ * ‖a‖ + ‖b‖ * ‖a - b‖ :=
        add_le_add (mul_le_mul (hab i) (ha j) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (hb i) (hab j) (abs_nonneg _) (norm_nonneg _))
    _ = (‖a‖ + ‖b‖) * ‖a - b‖ := by ring

/-- Uniform limit theorem: if `(vₙ, pₙ, θₙ, Rₙ, fₙ)` are smooth solutions of the
Boussinesq-Reynolds system with heat source `h` converging uniformly on `T³ × [0, 1]` to
`(v, p, θ, 0, 0)`, then `(v, p, θ)` is a continuous weak solution of the Boussinesq equations. -/
theorem isWeakBoussinesqSolution_of_tendsto {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hh : Continuous fun q : SpaceTime ↦ h q.1 q.2)
    {v_n : ℕ → PeriodicPDE.Torus3 → ℝ → Vec3}
    {p_n θ_n : ℕ → PeriodicPDE.Torus3 → ℝ → ℝ}
    {R_n : ℕ → PeriodicPDE.Torus3 → ℝ → Mat3}
    {f_n : ℕ → PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : ∀ n, IsBoussinesqReynolds h (v_n n) (p_n n) (θ_n n) (R_n n) (f_n n))
    {v : C(SpaceTime, Vec3)} {p θ : C(SpaceTime, ℝ)}
    (hv_lim : Tendsto (fun n ↦ (hBR n).smooth_v.toContinuousMap) atTop (𝓝 v))
    (hp_lim : Tendsto (fun n ↦ (hBR n).smooth_p.toContinuousMap) atTop (𝓝 p))
    (hθ_lim : Tendsto (fun n ↦ (hBR n).smooth_θ.toContinuousMap) atTop (𝓝 θ))
    (hR_lim : Tendsto (fun n ↦ (hBR n).smooth_R.toContinuousMap) atTop (𝓝 0))
    (hf_lim : Tendsto (fun n ↦ (hBR n).smooth_f.toContinuousMap) atTop (𝓝 0)) :
    IsWeakBoussinesqSolution h v p θ := by
  have hnv : Tendsto (fun n ↦ ‖(hBR n).smooth_v.toContinuousMap - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv_lim
  have hnp : Tendsto (fun n ↦ ‖(hBR n).smooth_p.toContinuousMap - p‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hp_lim
  have hnθ : Tendsto (fun n ↦ ‖(hBR n).smooth_θ.toContinuousMap - θ‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hθ_lim
  have hnR : Tendsto (fun n ↦ ‖(hBR n).smooth_R.toContinuousMap‖) atTop (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp hR_lim
  have hnf : Tendsto (fun n ↦ ‖(hBR n).smooth_f.toContinuousMap‖) atTop (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp hf_lim
  have hv_c : Continuous fun q : SpaceTime ↦ evalST v q.1 q.2 := by
    simpa [evalST_of_mem] using v.continuous
  have hp_c : Continuous fun q : SpaceTime ↦ evalST p q.1 q.2 := by
    simpa [evalST_of_mem] using p.continuous
  have hθ_c : Continuous fun q : SpaceTime ↦ evalST θ q.1 q.2 := by
    simpa [evalST_of_mem] using θ.continuous
  rw [isWeakBoussinesqSolution_iff]
  refine ⟨fun φ hφ ↦ ?_, fun ϕ hϕ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · set I_lim : ℝ := ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, evalST v x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (evalST v x t) (evalST v x t)) +
        evalST p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x + evalST θ x t * ⟪e3, φ x t⟫_ℝ)
    set I_n : ℕ → ℝ := fun n ↦ ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, v_n n x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (v_n n x t) (v_n n x t)) +
        p_n n x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x + θ_n n x t * ⟪e3, φ x t⟫_ℝ)
    have hJφ := isSpaceTimeSmooth_pJacobian hφ.isSpaceTimeSmooth
    have hdivφ := hφ.isSpaceTimeSmooth.pDiv
    have hφt := hφ.timeDeriv.isSpaceTimeSmooth
    set M₁ := stSupNorm (timeDeriv φ)
    set M₂ := stSupNorm (fun x t ↦ pJacobian (fun y ↦ φ y t) x)
    set M₃ := stSupNorm (fun x t ↦ PeriodicPDE.pDiv (fun y ↦ φ y t) x)
    set M₄ := stSupNorm φ
    have hM₁ : 0 ≤ M₁ := stSupNorm_nonneg _
    have hM₂ : 0 ≤ M₂ := stSupNorm_nonneg _
    have hM₃ : 0 ≤ M₃ := stSupNorm_nonneg _
    have hM₄ : 0 ≤ M₄ := stSupNorm_nonneg _
    have hIn0 : Tendsto I_n atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using (hnR.const_mul (9 * M₂)).mul_const ((2 * Real.pi) ^ 3))
      rw [Real.norm_eq_abs, show I_n n = ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          matInner (pJacobian (fun y ↦ φ y t) x) (R_n n x t) from (hBR n).weak_momentum hφ]
      refine abs_interval_torus_integral_le (by positivity) fun x t ht ↦ ?_
      have hA : ‖pJacobian (fun y ↦ φ y t) x‖ ≤ M₂ :=
        norm_le_stSupNorm (F := fun y s ↦ pJacobian (fun z ↦ φ z s) y) hJφ.continuous_uncurry x ht
      have hB : ‖R_n n x t‖ ≤ ‖(hBR n).smooth_R.toContinuousMap‖ := by
        simpa using ContinuousMap.norm_coe_le_norm (hBR n).smooth_R.toContinuousMap (x, ⟨t, ht⟩)
      exact (abs_matInner_le _ _).trans (by
        calc 9 * ‖pJacobian (fun y ↦ φ y t) x‖ * ‖R_n n x t‖
            ≤ 9 * M₂ * ‖(hBR n).smooth_R.toContinuousMap‖ := by gcongr)
    have hc_lim : Continuous fun q : SpaceTime ↦
        ⟪timeDeriv φ q.1 q.2, evalST v q.1 q.2⟫_ℝ +
          matInner (pJacobian (fun y ↦ φ y q.2) q.1)
            (outerProd (evalST v q.1 q.2) (evalST v q.1 q.2)) +
          evalST p q.1 q.2 * PeriodicPDE.pDiv (fun y ↦ φ y q.2) q.1 +
          evalST θ q.1 q.2 * ⟪e3, φ q.1 q.2⟫_ℝ :=
      (((hφt.continuous_uncurry.inner hv_c).add
        (continuous_matInner_st hJφ.continuous_uncurry (continuous_outerProd_st hv_c))).add
        (hp_c.mul hdivφ.continuous_uncurry)).add
        (hθ_c.mul (continuous_const.inner hφ.continuous_uncurry))
    have hInL : Tendsto I_n atTop (𝓝 I_lim) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (g := fun n ↦ (M₁ * ‖(hBR n).smooth_v.toContinuousMap - v‖ +
          9 * M₂ * (‖(hBR n).smooth_v.toContinuousMap‖ + ‖v‖) *
            ‖(hBR n).smooth_v.toContinuousMap - v‖ +
          M₃ * ‖(hBR n).smooth_p.toContinuousMap - p‖ +
          M₄ * ‖(hBR n).smooth_θ.toContinuousMap - θ‖) * (2 * Real.pi) ^ 3)
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
      · rw [Real.norm_eq_abs]
        have hc_n : Continuous fun q : SpaceTime ↦
            ⟪timeDeriv φ q.1 q.2, v_n n q.1 q.2⟫_ℝ +
              matInner (pJacobian (fun y ↦ φ y q.2) q.1)
                (outerProd (v_n n q.1 q.2) (v_n n q.1 q.2)) +
              p_n n q.1 q.2 * PeriodicPDE.pDiv (fun y ↦ φ y q.2) q.1 +
              θ_n n q.1 q.2 * ⟪e3, φ q.1 q.2⟫_ℝ :=
          (((hφt.continuous_uncurry.inner (hBR n).smooth_v.continuous_uncurry).add
            (continuous_matInner_st hJφ.continuous_uncurry
              (continuous_outerProd_st (hBR n).smooth_v.continuous_uncurry))).add
            ((hBR n).smooth_p.continuous_uncurry.mul hdivφ.continuous_uncurry)).add
            ((hBR n).smooth_θ.continuous_uncurry.mul
              (continuous_const.inner hφ.continuous_uncurry))
        rw [show I_n n - I_lim = _ from interval_torus_integral_sub _ _ hc_n hc_lim]
        refine abs_interval_torus_integral_le (by positivity) fun x t ht ↦ ?_
        have hdv : ‖v_n n x t - evalST v x t‖ ≤ ‖(hBR n).smooth_v.toContinuousMap - v‖ := by
          simpa [evalST_of_mem _ _ ht] using
            ContinuousMap.norm_coe_le_norm ((hBR n).smooth_v.toContinuousMap - v) (x, ⟨t, ht⟩)
        have hdp : |p_n n x t - evalST p x t| ≤ ‖(hBR n).smooth_p.toContinuousMap - p‖ := by
          simpa [evalST_of_mem _ _ ht, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm ((hBR n).smooth_p.toContinuousMap - p) (x, ⟨t, ht⟩)
        have hdθ : |θ_n n x t - evalST θ x t| ≤ ‖(hBR n).smooth_θ.toContinuousMap - θ‖ := by
          simpa [evalST_of_mem _ _ ht, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm ((hBR n).smooth_θ.toContinuousMap - θ) (x, ⟨t, ht⟩)
        have hvnb : ‖v_n n x t‖ ≤ ‖(hBR n).smooth_v.toContinuousMap‖ := by
          simpa using ContinuousMap.norm_coe_le_norm (hBR n).smooth_v.toContinuousMap (x, ⟨t, ht⟩)
        have hJ : ‖pJacobian (fun y ↦ φ y t) x‖ ≤ M₂ :=
          norm_le_stSupNorm (F := fun y s ↦ pJacobian (fun z ↦ φ z s) y) hJφ.continuous_uncurry x ht
        have hdivb : |PeriodicPDE.pDiv (fun y ↦ φ y t) x| ≤ M₃ := by
          simpa only [Real.norm_eq_abs] using
            norm_le_stSupNorm (F := fun y s ↦ PeriodicPDE.pDiv (fun z ↦ φ z s) y)
              hdivφ.continuous_uncurry x ht
        have hφtb : ‖timeDeriv φ x t‖ ≤ M₁ :=
          norm_le_stSupNorm (F := timeDeriv φ) hφt.continuous_uncurry x ht
        have he3φ : |⟪e3, φ x t⟫_ℝ| ≤ M₄ :=
          (abs_real_inner_le_norm e3 (φ x t)).trans (by
            have he3_norm : ‖e3‖ = 1 := by simp
            rw [he3_norm, one_mul]
            exact norm_le_stSupNorm (F := φ) hφ.continuous_uncurry x ht)
        have ht1 : |⟪timeDeriv φ x t, v_n n x t - evalST v x t⟫_ℝ| ≤
            M₁ * ‖(hBR n).smooth_v.toContinuousMap - v‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul hφtb hdv (norm_nonneg _) hM₁)
        have ht2 : |matInner (pJacobian (fun y ↦ φ y t) x)
            (outerProd (v_n n x t) (v_n n x t) - outerProd (evalST v x t) (evalST v x t))| ≤
            9 * M₂ * (‖(hBR n).smooth_v.toContinuousMap‖ + ‖v‖) *
              ‖(hBR n).smooth_v.toContinuousMap - v‖ := by
          have ho := (outerProd_sub_norm_le (v_n n x t) (evalST v x t)).trans
            (mul_le_mul (add_le_add hvnb (norm_evalST_le v x t)) hdv
              (norm_nonneg _) (by positivity))
          exact (abs_matInner_le _ _).trans (by
            calc 9 * ‖pJacobian (fun y ↦ φ y t) x‖ *
                    ‖outerProd (v_n n x t) (v_n n x t) -
                      outerProd (evalST v x t) (evalST v x t)‖
                ≤ 9 * M₂ * ((‖(hBR n).smooth_v.toContinuousMap‖ + ‖v‖) *
                    ‖(hBR n).smooth_v.toContinuousMap - v‖) := by gcongr
              _ = _ := by ring)
        have ht3 : |(p_n n x t - evalST p x t) * PeriodicPDE.pDiv (fun y ↦ φ y t) x| ≤
            M₃ * ‖(hBR n).smooth_p.toContinuousMap - p‖ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul hdivb hdp (abs_nonneg _) hM₃
        have ht4 : |(θ_n n x t - evalST θ x t) * ⟪e3, φ x t⟫_ℝ| ≤
            M₄ * ‖(hBR n).smooth_θ.toContinuousMap - θ‖ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul he3φ hdθ (abs_nonneg _) hM₄
        have hrw : (⟪timeDeriv φ x t, v_n n x t⟫_ℝ +
              matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (v_n n x t) (v_n n x t)) +
              p_n n x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x + θ_n n x t * ⟪e3, φ x t⟫_ℝ) -
            (⟪timeDeriv φ x t, evalST v x t⟫_ℝ +
              matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (evalST v x t) (evalST v x t)) +
              evalST p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x +
              evalST θ x t * ⟪e3, φ x t⟫_ℝ) =
            ⟪timeDeriv φ x t, v_n n x t - evalST v x t⟫_ℝ +
            matInner (pJacobian (fun y ↦ φ y t) x)
              (outerProd (v_n n x t) (v_n n x t) - outerProd (evalST v x t) (evalST v x t)) +
            (p_n n x t - evalST p x t) * PeriodicPDE.pDiv (fun y ↦ φ y t) x +
            (θ_n n x t - evalST θ x t) * ⟪e3, φ x t⟫_ℝ := by
          rw [inner_sub_right, matInner_sub_right]; ring
        rw [hrw]
        refine (abs_add_le _ _).trans <| (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
        linarith
      · have hvn_norm : Tendsto (fun n ↦ ‖(hBR n).smooth_v.toContinuousMap‖) atTop (𝓝 ‖v‖) :=
          hv_lim.norm
        simpa using ((((hnv.const_mul M₁).add
          (((hvn_norm.add_const ‖v‖).const_mul (9 * M₂)).mul hnv)).add
          (hnp.const_mul M₃)).add (hnθ.const_mul M₄)).mul_const ((2 * Real.pi) ^ 3)
    exact tendsto_nhds_unique hInL hIn0
  · set I_lim : ℝ := ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (timeDeriv ϕ x t * evalST θ x t +
        ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * evalST θ x t + h x t * ϕ x t)
    set I_n : ℕ → ℝ := fun n ↦ ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (timeDeriv ϕ x t * θ_n n x t +
        ⟪v_n n x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ_n n x t + h x t * ϕ x t)
    have hϕt := hϕ.timeDeriv.isSpaceTimeSmooth
    have hgradϕ := hϕ.isSpaceTimeSmooth.pGrad
    set M₁ := stSupNorm (timeDeriv ϕ)
    set M₂ := stSupNorm (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ ϕ y t) x)
    have hM₁ : 0 ≤ M₁ := stSupNorm_nonneg _
    have hM₂ : 0 ≤ M₂ := stSupNorm_nonneg _
    have hIn0 : Tendsto I_n atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using (hnf.const_mul M₂).mul_const ((2 * Real.pi) ^ 3))
      rw [Real.norm_eq_abs, show I_n n = ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          ⟪PeriodicPDE.pGrad (fun y ↦ ϕ y t) x, f_n n x t⟫_ℝ from (hBR n).weak_temperature hϕ]
      refine abs_interval_torus_integral_le (by positivity) fun x t ht ↦ ?_
      have hfb : ‖f_n n x t‖ ≤ ‖(hBR n).smooth_f.toContinuousMap‖ := by
        simpa using ContinuousMap.norm_coe_le_norm (hBR n).smooth_f.toContinuousMap (x, ⟨t, ht⟩)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (norm_le_stSupNorm (F := fun y s ↦ PeriodicPDE.pGrad (fun z ↦ ϕ z s) y)
          hgradϕ.continuous_uncurry x ht)
        hfb (norm_nonneg _) hM₂)
    have hc_lim : Continuous fun q : SpaceTime ↦
        timeDeriv ϕ q.1 q.2 * evalST θ q.1 q.2 +
          ⟪evalST v q.1 q.2, PeriodicPDE.pGrad (fun y ↦ ϕ y q.2) q.1⟫_ℝ * evalST θ q.1 q.2 +
          h q.1 q.2 * ϕ q.1 q.2 :=
      ((hϕt.continuous_uncurry.mul hθ_c).add
        ((hv_c.inner hgradϕ.continuous_uncurry).mul hθ_c)).add (hh.mul hϕ.continuous_uncurry)
    have hInL : Tendsto I_n atTop (𝓝 I_lim) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (g := fun n ↦ (M₁ * ‖(hBR n).smooth_θ.toContinuousMap - θ‖ +
          M₂ * ‖(hBR n).smooth_θ.toContinuousMap‖ * ‖(hBR n).smooth_v.toContinuousMap - v‖ +
          M₂ * ‖v‖ * ‖(hBR n).smooth_θ.toContinuousMap - θ‖) * (2 * Real.pi) ^ 3)
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
      · rw [Real.norm_eq_abs]
        have hc_n : Continuous fun q : SpaceTime ↦
            timeDeriv ϕ q.1 q.2 * θ_n n q.1 q.2 +
              ⟪v_n n q.1 q.2, PeriodicPDE.pGrad (fun y ↦ ϕ y q.2) q.1⟫_ℝ * θ_n n q.1 q.2 +
              h q.1 q.2 * ϕ q.1 q.2 :=
          ((hϕt.continuous_uncurry.mul (hBR n).smooth_θ.continuous_uncurry).add
            (((hBR n).smooth_v.continuous_uncurry.inner hgradϕ.continuous_uncurry).mul
              (hBR n).smooth_θ.continuous_uncurry)).add (hh.mul hϕ.continuous_uncurry)
        rw [show I_n n - I_lim = _ from interval_torus_integral_sub _ _ hc_n hc_lim]
        refine abs_interval_torus_integral_le (by positivity) fun x t ht ↦ ?_
        have hdv : ‖v_n n x t - evalST v x t‖ ≤ ‖(hBR n).smooth_v.toContinuousMap - v‖ := by
          simpa [evalST_of_mem _ _ ht] using
            ContinuousMap.norm_coe_le_norm ((hBR n).smooth_v.toContinuousMap - v) (x, ⟨t, ht⟩)
        have hdθ : |θ_n n x t - evalST θ x t| ≤ ‖(hBR n).smooth_θ.toContinuousMap - θ‖ := by
          simpa [evalST_of_mem _ _ ht, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm ((hBR n).smooth_θ.toContinuousMap - θ) (x, ⟨t, ht⟩)
        have hθnb : |θ_n n x t| ≤ ‖(hBR n).smooth_θ.toContinuousMap‖ := by
          simpa [Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (hBR n).smooth_θ.toContinuousMap (x, ⟨t, ht⟩)
        have hgb : ‖PeriodicPDE.pGrad (fun y ↦ ϕ y t) x‖ ≤ M₂ :=
          norm_le_stSupNorm (F := fun y s ↦ PeriodicPDE.pGrad (fun z ↦ ϕ z s) y)
            hgradϕ.continuous_uncurry x ht
        have hϕtb : |timeDeriv ϕ x t| ≤ M₁ := by
          simpa only [Real.norm_eq_abs] using
            norm_le_stSupNorm (F := timeDeriv ϕ) hϕt.continuous_uncurry x ht
        have hrw : (timeDeriv ϕ x t * θ_n n x t +
              ⟪v_n n x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ_n n x t + h x t * ϕ x t) -
            (timeDeriv ϕ x t * evalST θ x t +
              ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * evalST θ x t +
              h x t * ϕ x t) =
            timeDeriv ϕ x t * (θ_n n x t - evalST θ x t) +
            ⟪v_n n x t - evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * θ_n n x t +
            ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * (θ_n n x t - evalST θ x t) := by
          rw [inner_sub_left]; ring
        rw [hrw]
        have ht1 : |timeDeriv ϕ x t * (θ_n n x t - evalST θ x t)| ≤
            M₁ * ‖(hBR n).smooth_θ.toContinuousMap - θ‖ := by
          rw [abs_mul]; exact mul_le_mul hϕtb hdθ (abs_nonneg _) hM₁
        have ht2 : |⟪v_n n x t - evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ *
            θ_n n x t| ≤ M₂ * ‖(hBR n).smooth_θ.toContinuousMap‖ *
              ‖(hBR n).smooth_v.toContinuousMap - v‖ := by
          rw [abs_mul]
          calc |⟪v_n n x t - evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ| * |θ_n n x t|
              ≤ (‖v_n n x t - evalST v x t‖ * ‖PeriodicPDE.pGrad (fun y ↦ ϕ y t) x‖) *
                  |θ_n n x t| :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ (‖(hBR n).smooth_v.toContinuousMap - v‖ * M₂) *
                  ‖(hBR n).smooth_θ.toContinuousMap‖ := by gcongr
            _ = _ := by ring
        have ht3 : |⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ *
            (θ_n n x t - evalST θ x t)| ≤
            M₂ * ‖v‖ * ‖(hBR n).smooth_θ.toContinuousMap - θ‖ := by
          rw [abs_mul]
          calc |⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ| *
                  |θ_n n x t - evalST θ x t|
              ≤ (‖evalST v x t‖ * ‖PeriodicPDE.pGrad (fun y ↦ ϕ y t) x‖) *
                  |θ_n n x t - evalST θ x t| :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ (‖v‖ * M₂) * ‖(hBR n).smooth_θ.toContinuousMap - θ‖ := by
                have := norm_evalST_le v x t; gcongr
            _ = _ := by ring
        refine (abs_add_le _ _).trans <| (add_le_add (abs_add_le _ _) le_rfl).trans ?_
        linarith
      · have hθn_norm : Tendsto (fun n ↦ ‖(hBR n).smooth_θ.toContinuousMap‖) atTop (𝓝 ‖θ‖) :=
          hθ_lim.norm
        simpa using (((hnθ.const_mul M₁).add ((hθn_norm.const_mul M₂).mul hnv)).add
          (hnθ.const_mul (M₂ * ‖v‖))).mul_const ((2 * Real.pi) ^ 3)
    exact tendsto_nhds_unique hInL hIn0
  · set I_lim : ℝ := ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ
    have hgradψ := hψ.isSpaceTimeSmooth.pGrad
    set M := stSupNorm (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ ψ y t) x)
    have hM : 0 ≤ M := stSupNorm_nonneg _
    have hc_lim : Continuous fun q : SpaceTime ↦
        ⟪evalST v q.1 q.2, PeriodicPDE.pGrad (fun y ↦ ψ y q.2) q.1⟫_ℝ :=
      hv_c.inner hgradψ.continuous_uncurry
    have hbound : ∀ n,
        |I_lim| ≤ (M * ‖(hBR n).smooth_v.toContinuousMap - v‖) * (2 * Real.pi) ^ 3 := by
      intro n
      have h0 : ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          ⟪v_n n x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ = 0 := (hBR n).weak_div hψ
      have hc_n : Continuous fun q : SpaceTime ↦
          ⟪v_n n q.1 q.2, PeriodicPDE.pGrad (fun y ↦ ψ y q.2) q.1⟫_ℝ :=
        (hBR n).smooth_v.continuous_uncurry.inner hgradψ.continuous_uncurry
      have heq : -I_lim = ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          ⟪v_n n x t - evalST v x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ := by
        rw [show -I_lim = (∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
            ⟪v_n n x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ) - I_lim by rw [h0, zero_sub]]
        rw [interval_torus_integral_sub _ _ hc_n hc_lim]
        refine intervalIntegral.integral_congr fun t _ ↦
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)
      rw [← abs_neg, heq]
      refine abs_interval_torus_integral_le (by positivity) fun x t ht ↦ ?_
      have hdv : ‖v_n n x t - evalST v x t‖ ≤ ‖(hBR n).smooth_v.toContinuousMap - v‖ := by
        simpa [evalST_of_mem _ _ ht] using
          ContinuousMap.norm_coe_le_norm ((hBR n).smooth_v.toContinuousMap - v) (x, ⟨t, ht⟩)
      have hg := norm_le_stSupNorm (F := fun y s ↦ PeriodicPDE.pGrad (fun z ↦ ψ z s) y)
        hgradψ.continuous_uncurry x ht
      exact (abs_real_inner_le_norm _ _).trans (by
        calc ‖v_n n x t - evalST v x t‖ * ‖PeriodicPDE.pGrad (fun y ↦ ψ y t) x‖
            ≤ ‖(hBR n).smooth_v.toContinuousMap - v‖ * M :=
              mul_le_mul hdv hg (norm_nonneg _) (norm_nonneg _)
          _ = M * ‖(hBR n).smooth_v.toContinuousMap - v‖ := mul_comm _ _)
    exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
      (squeeze_zero (fun _ ↦ abs_nonneg _) hbound
        (by simpa using (hnv.const_mul M).mul_const ((2 * Real.pi) ^ 3))))

/-! ### Section 4: Temperature and Heat Source Classes `Θ`, `Θ₀`, `Ξ`, `Ξ₀` -/

private lemma periodic_primitive_of_zero_mean {b : AddCircle (2 * Real.pi) → ℝ}
    (hb : ContDiff ℝ ∞ (fun s : ℝ ↦ b (s : AddCircle (2 * Real.pi))))
    (hmean : ∫ s : AddCircle (2 * Real.pi), b s = 0) :
    ∃ B : AddCircle (2 * Real.pi) → ℝ,
      ContDiff ℝ ∞ (fun s : ℝ ↦ B (s : AddCircle (2 * Real.pi))) ∧
      ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ B (r : AddCircle (2 * Real.pi))) (b s) s := by
  let B : AddCircle (2 * Real.pi) → ℝ := fun z ↦
    ∫ r in (0 : ℝ)..(AddCircle.equivIco (2 * Real.pi) 0 z : ℝ), b (r : AddCircle (2 * Real.pi))
  let F : ℝ → ℝ := fun s ↦ b (s : AddCircle (2 * Real.pi))
  have hF_per : Function.Periodic F (2 * Real.pi) := fun s ↦ by
    change b ((s + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = b (s : AddCircle (2 * Real.pi))
    rw [AddCircle.coe_add_period]
  have hF_int : ∀ a c : ℝ, IntervalIntegrable F volume a c :=
    fun a c ↦ hb.continuous.intervalIntegrable a c
  have hF_2pi : ∫ r in (0 : ℝ)..(0 + 2 * Real.pi), F r = 0 := by
    rw [zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simpa [F, zero_add] using
      (AddCircle.integral_preimage (2 * Real.pi) (0 : ℝ) b).trans hmean
  have hF_zsmul : ∀ (k : ℤ) (a : ℝ), ∫ r in a..(a + k • (2 * Real.pi)), F r = 0 := fun k a ↦ by
    rw [hF_per.intervalIntegral_add_zsmul_eq k a (fun t₁ t₂ ↦ hF_int t₁ t₂),
      hF_per.intervalIntegral_add_eq a 0, hF_2pi, smul_zero]
  have hB_eq : ∀ s : ℝ, B (s : AddCircle (2 * Real.pi)) = ∫ r in (0 : ℝ)..s, F r := fun s ↦ by
    let x₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (s : AddCircle (2 * Real.pi)) : ℝ)
    have hcoe : (x₀ : AddCircle (2 * Real.pi)) = (s : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_equivIco
    have hdiff : (s - x₀ : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
      rw [← QuotientAddGroup.eq_iff_sub_mem]; exact hcoe.symm
    obtain ⟨m, hm⟩ := hdiff
    have hs_eq : s = x₀ + m • (2 * Real.pi) := by linarith
    change ∫ r in (0 : ℝ)..x₀, F r = ∫ r in (0 : ℝ)..s, F r
    rw [hs_eq, ← intervalIntegral.integral_add_adjacent_intervals (hF_int 0 x₀)
        (hF_int x₀ (x₀ + m • (2 * Real.pi))), hF_zsmul m x₀, add_zero]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ B (r : AddCircle (2 * Real.pi))) (b s) s :=
    fun s ↦ by
      have heq : (fun r : ℝ ↦ B (r : AddCircle (2 * Real.pi))) =
          fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, F u :=
        funext hB_eq
      rw [heq]
      exact intervalIntegral.integral_hasDerivAt_right (hF_int 0 s)
        (hb.continuous.stronglyMeasurableAtFilter volume (𝓝 s)) hb.continuous.continuousAt
  have hCD : ∀ n : ℕ, ContDiff ℝ n (fun s : ℝ ↦ B (s : AddCircle (2 * Real.pi))) := by
    intro n
    induction n with
    | zero =>
      rw [show ((0 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) from rfl, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt
    | succ n _ =>
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hderiv s).differentiableAt, fun htop ↦ absurd htop (by simp), ?_⟩
      have hdeq : deriv (fun r : ℝ ↦ B (r : AddCircle (2 * Real.pi))) = F :=
        funext fun s ↦ (hderiv s).deriv
      rw [hdeq]
      exact hb.of_le (by exact_mod_cast le_top)
  exact ⟨B, contDiff_infty.mpr hCD, hderiv⟩

private lemma contDiffOn_intervalIntegral_Icc {a : ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, a s) (Set.Icc (0 : ℝ) 1) := by
  have hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable a volume 0 t := fun t ht ↦
    (ha.continuousOn.mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)).intervalIntegrable
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, a s) (a t) (Set.Icc 0 1) t := by
    intro t ht
    have : Fact (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right (hint t ht)
      (ha.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (ha.continuousOn t ht)
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = (0 : WithTop ℕ∞) from rfl, contDiffOn_zero]
    exact fun t ht ↦ (hderiv t ht).continuousWithinAt
  | succ n _ =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, fun htop ↦ absurd htop (by simp), ?_⟩
    refine (ha.of_le (by exact_mod_cast le_top)).congr fun t ht ↦ ?_
    exact (hderiv t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)

/-- Admissible class `Θ` of smooth periodic background temperatures depending only on `x₃`. -/
def ThetaClass : Set (PeriodicPDE.Torus3 → ℝ) :=
  {θ₀ | PeriodicPDE.IsPeriodicSmooth θ₀ ∧
    ∃ θbar : AddCircle (2 * Real.pi) → ℝ, ∀ x, θ₀ x = θbar (x 2)}

theorem mem_ThetaClass_iff (θ₀ : PeriodicPDE.Torus3 → ℝ) :
    θ₀ ∈ ThetaClass ↔
      PeriodicPDE.IsPeriodicSmooth θ₀ ∧
      ∃ θbar : AddCircle (2 * Real.pi) → ℝ, ∀ x, θ₀ x = θbar (x 2) := Iff.rfl

/-- Zero-mean subclass `Θ₀` of `Θ`. -/
def ThetaZeroMean : Set (PeriodicPDE.Torus3 → ℝ) :=
  {θ₀ | θ₀ ∈ ThetaClass ∧ ∫ x : PeriodicPDE.Torus3, θ₀ x = 0}

theorem mem_ThetaZeroMean_iff (θ₀ : PeriodicPDE.Torus3 → ℝ) :
    θ₀ ∈ ThetaZeroMean ↔ θ₀ ∈ ThetaClass ∧ ∫ x : PeriodicPDE.Torus3, θ₀ x = 0 := Iff.rfl

private lemma integral_circle_of_torus3_eq {b : AddCircle (2 * Real.pi) → ℝ}
    (hzero : ∫ x : PeriodicPDE.Torus3, b (x 2) = 0) :
    ∫ s : AddCircle (2 * Real.pi), b s = 0 := by
  let e : (Fin 3 → AddCircle (2 * Real.pi)) ≃ᵐ
      (AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi))) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ AddCircle (2 * Real.pi)) 2
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ AddCircle (2 * Real.pi)) 2
  have hprod : (∫ x : PeriodicPDE.Torus3, b (x 2)) =
      (∫ s : AddCircle (2 * Real.pi), b s) * ((2 * Real.pi) ^ 2) := by
    have hcomp := hmp.integral_comp'
      (fun p : AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi)) ↦ b p.1)
    have h1 : (fun x : Fin 3 → AddCircle (2 * Real.pi) ↦ b (e x).1) = fun x ↦ b (x 2) := by
      funext x; rfl
    rw [h1] at hcomp
    have h2 : (∫ y : AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi)), b y.1) =
        ∫ z : AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi)),
          b z.1 * (fun _ : Fin 2 → AddCircle (2 * Real.pi) ↦ (1 : ℝ)) z.2 := by
      simp
    rw [hcomp, h2, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (f := b) (g := fun _ ↦ (1 : ℝ)),
      MeasureTheory.integral_const, smul_eq_mul, mul_one]
    have hvol2 : (volume : Measure (Fin 2 → AddCircle (2 * Real.pi))).real Set.univ =
        (2 * Real.pi) ^ 2 :=
      PeriodicPDE.volume_torus_real 2
    rw [hvol2]
  rw [hprod] at hzero
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 Real.two_pi_pos.ne')

private lemma isPeriodicSmooth_coord2 {B : AddCircle (2 * Real.pi) → ℝ}
    (hB : ContDiff ℝ ∞ (fun s : ℝ ↦ B (s : AddCircle (2 * Real.pi)))) :
    PeriodicPDE.IsPeriodicSmooth (fun x : PeriodicPDE.Torus3 ↦ B (x 2)) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff]
  have heq : PeriodicPDE.lift (fun x : PeriodicPDE.Torus3 ↦ B (x 2)) =
      (fun s : ℝ ↦ B (s : AddCircle (2 * Real.pi))) ∘ (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) := by
    ext x; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply]
  rw [heq]
  exact hB.comp (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff

private lemma pDeriv_coord2 {B b : AddCircle (2 * Real.pi) → ℝ}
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

private lemma pDiv_zero_torus (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun _ : PeriodicPDE.Torus3 ↦ (0 : Vec3)) x = 0 := by
  rw [PeriodicPDE.pDiv_apply]
  simp only [PiLp.zero_apply, PeriodicPDE.pDeriv_const, Pi.zero_apply, Finset.sum_const_zero]

private lemma pMatDiv_zero_torus (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun _ : PeriodicPDE.Torus3 ↦ (0 : Mat3)) x = 0 := by
  ext i; rw [PeriodicPDE.pMatDiv_apply]
  simp only [Matrix.zero_apply, PeriodicPDE.pDeriv_const, Pi.zero_apply, Finset.sum_const_zero,
    PiLp.zero_apply]

/-- For every `θ₀ ∈ Θ₀`, the static pair `(v = 0, p₀, θ₀)` solves the exact Boussinesq system
(`R = 0`, `f = 0`, `h = 0`). -/
theorem exists_boussinesqReynolds_of_mem_ThetaZeroMean {θ₀ : PeriodicPDE.Torus3 → ℝ}
    (hθ : θ₀ ∈ ThetaZeroMean) :
    ∃ p₀ : PeriodicPDE.Torus3 → ℝ,
      IsBoussinesqReynolds (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun x _ ↦ p₀ x) (fun x _ ↦ θ₀ x)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rcases hθ with ⟨⟨hθ_sm, θbar, hθ_eq⟩, hmean⟩
  have hθ_bar_sm : ContDiff ℝ ∞ (fun s : ℝ ↦ θbar (s : AddCircle (2 * Real.pi))) := by
    have heq : (fun s : ℝ ↦ θbar (s : AddCircle (2 * Real.pi))) =
        PeriodicPDE.lift θ₀ ∘ fun s : ℝ ↦ EuclideanSpace.single (2 : Fin 3) s := by
      ext s; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply, hθ_eq]
    rw [heq]
    let L : ℝ →L[ℝ] Vec3 := (ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hL : (fun s : ℝ ↦ EuclideanSpace.single (2 : Fin 3) s) = L := by
      ext s i; simp [L, PiLp.single_apply]
    rw [hL]
    exact ((PeriodicPDE.isPeriodicSmooth_iff θ₀).mp hθ_sm).comp L.contDiff
  have hmean_bar : ∫ s : AddCircle (2 * Real.pi), θbar s = 0 :=
    integral_circle_of_torus3_eq (by simpa [hθ_eq] using hmean)
  obtain ⟨pbar, hpbar_sm, hpbar_deriv⟩ := periodic_primitive_of_zero_mean hθ_bar_sm hmean_bar
  refine ⟨fun x ↦ pbar (x 2), ?_⟩
  rw [isBoussinesqReynolds_iff]
  have hp_sm : PeriodicPDE.IsPeriodicSmooth (fun x : PeriodicPDE.Torus3 ↦ pbar (x 2)) :=
    isPeriodicSmooth_coord2 hpbar_sm
  have hp_st : IsSpaceTimeSmooth (fun (x : PeriodicPDE.Torus3) (_ : ℝ) ↦ pbar (x 2)) := by
    rw [isSpaceTimeSmooth_iff]
    simpa only [Function.comp_def, PeriodicPDE.lift_apply] using
      (((PeriodicPDE.isPeriodicSmooth_iff _).mp hp_sm).comp contDiff_fst).contDiffOn
  have hθ_st : IsSpaceTimeSmooth (fun (x : PeriodicPDE.Torus3) (_ : ℝ) ↦ θ₀ x) := by
    rw [isSpaceTimeSmooth_iff]
    simpa only [Function.comp_def, PeriodicPDE.lift_apply] using
      (((PeriodicPDE.isPeriodicSmooth_iff _).mp hθ_sm).comp contDiff_fst).contDiffOn
  refine ⟨IsSpaceTimeSmooth.const 0, hp_st, hθ_st, IsSpaceTimeSmooth.const 0,
    IsSpaceTimeSmooth.const 0, fun _ _ _ ↦ ⟨Matrix.isSymm_zero, Matrix.trace_zero _ _⟩,
    fun x t _ ↦ ?_, fun x _ _ ↦ pDiv_zero_torus x, fun x t _ ↦ ?_⟩
  · have hgrad : PeriodicPDE.pGrad (fun y : PeriodicPDE.Torus3 ↦ pbar (y 2)) x = θ₀ x • e3 := by
      ext i
      rw [PeriodicPDE.pGrad_apply, pDeriv_coord2 hpbar_deriv i x, PiLp.smul_apply, smul_eq_mul,
        hθ_eq]
      change (if i = 2 then θbar (x 2) else 0) =
        θbar (x 2) * EuclideanSpace.single (2 : Fin 3) (1 : ℝ) i
      fin_cases i <;> simp
    have h0 : (fun y : PeriodicPDE.Torus3 ↦ outerProd (0 : Vec3) (0 : Vec3)) = fun _ ↦ 0 := by
      ext y i j; simp [outerProd_apply]
    rw [h0, pMatDiv_zero_torus x, timeDeriv_const, hgrad]
    simp
  · have hdt : timeDeriv (fun y _ ↦ θ₀ y) x t = 0 := by simp [timeDeriv_apply]
    have h0 : (fun y : PeriodicPDE.Torus3 ↦ θ₀ y • (0 : Vec3)) = fun _ ↦ 0 := by
      ext y i; simp
    rw [hdt, h0, pDiv_zero_torus x]

/-- Admissible class `Ξ` of separable smooth heat sources `h(x, t) = a(t) b(x₃)`. -/
def XiClass : Set (PeriodicPDE.Torus3 → ℝ → ℝ) :=
  {h | ∃ (a : ℝ → ℝ) (b : AddCircle (2 * Real.pi) → ℝ),
    ContDiffOn ℝ ∞ a (Set.Icc 0 1) ∧
    ContDiff ℝ ∞ (fun s : ℝ ↦ b (s : AddCircle (2 * Real.pi))) ∧
    ∀ x t, h x t = a t * b (x 2)}

theorem mem_XiClass_iff (h : PeriodicPDE.Torus3 → ℝ → ℝ) :
    h ∈ XiClass ↔ ∃ (a : ℝ → ℝ) (b : AddCircle (2 * Real.pi) → ℝ),
      ContDiffOn ℝ ∞ a (Set.Icc 0 1) ∧
      ContDiff ℝ ∞ (fun s : ℝ ↦ b (s : AddCircle (2 * Real.pi))) ∧
      ∀ x t, h x t = a t * b (x 2) := Iff.rfl

/-- Zero-mean subclass `Ξ₀` of `Ξ`. -/
def XiZeroMean : Set (PeriodicPDE.Torus3 → ℝ → ℝ) :=
  {h | ∃ (a : ℝ → ℝ) (b : AddCircle (2 * Real.pi) → ℝ),
    ContDiffOn ℝ ∞ a (Set.Icc 0 1) ∧
    ContDiff ℝ ∞ (fun s : ℝ ↦ b (s : AddCircle (2 * Real.pi))) ∧
    (∫ s : AddCircle (2 * Real.pi), b s = 0) ∧
    ∀ x t, h x t = a t * b (x 2)}

theorem mem_XiZeroMean_iff (h : PeriodicPDE.Torus3 → ℝ → ℝ) :
    h ∈ XiZeroMean ↔ ∃ (a : ℝ → ℝ) (b : AddCircle (2 * Real.pi) → ℝ),
      ContDiffOn ℝ ∞ a (Set.Icc 0 1) ∧
      ContDiff ℝ ∞ (fun s : ℝ ↦ b (s : AddCircle (2 * Real.pi))) ∧
      (∫ s : AddCircle (2 * Real.pi), b s = 0) ∧
      ∀ x t, h x t = a t * b (x 2) := Iff.rfl

/-- For every `h ∈ Ξ₀`, there exist smooth `(p₀, θ₀)` such that `(v = 0, p₀, θ₀)` solves the
exact Boussinesq system with heat source `h` (`R = 0`, `f = 0`). -/
theorem exists_boussinesqReynolds_of_mem_XiZeroMean {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hh : h ∈ XiZeroMean) :
    ∃ (p₀ θ₀ : PeriodicPDE.Torus3 → ℝ → ℝ),
      IsBoussinesqReynolds h (fun _ _ ↦ 0) p₀ θ₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  rcases hh with ⟨a, b, ha, hb, hmean, hh_eq⟩
  obtain ⟨B, hB_sm, hB_deriv⟩ := periodic_primitive_of_zero_mean hb hmean
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a s
  have hA_sm : ContDiffOn ℝ ∞ A (Set.Icc (0 : ℝ) 1) := contDiffOn_intervalIntegral_Icc ha
  have hA_st : IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦ A t) := by
    rw [isSpaceTimeSmooth_iff]
    exact hA_sm.comp contDiffOn_snd (fun _ hq ↦ hq.2)
  have hb_st : IsSpaceTimeSmooth (fun (x : PeriodicPDE.Torus3) (_ : ℝ) ↦ b (x 2)) := by
    rw [isSpaceTimeSmooth_iff]
    simpa only [Function.comp_def, PeriodicPDE.lift_apply] using
      (((PeriodicPDE.isPeriodicSmooth_iff _).mp (isPeriodicSmooth_coord2 hb)).comp
        contDiff_fst).contDiffOn
  have hB_st : IsSpaceTimeSmooth (fun (x : PeriodicPDE.Torus3) (_ : ℝ) ↦ B (x 2)) := by
    rw [isSpaceTimeSmooth_iff]
    simpa only [Function.comp_def, PeriodicPDE.lift_apply] using
      (((PeriodicPDE.isPeriodicSmooth_iff _).mp (isPeriodicSmooth_coord2 hB_sm)).comp
        contDiff_fst).contDiffOn
  refine ⟨fun x t ↦ A t * B (x 2), fun x t ↦ A t * b (x 2), ?_⟩
  rw [isBoussinesqReynolds_iff]
  refine ⟨IsSpaceTimeSmooth.const 0, hA_st.mul hB_st, hA_st.mul hb_st,
    IsSpaceTimeSmooth.const 0, IsSpaceTimeSmooth.const 0,
    fun _ _ _ ↦ ⟨Matrix.isSymm_zero, Matrix.trace_zero _ _⟩, fun x t _ ↦ ?_,
    fun x _ _ ↦ pDiv_zero_torus x, fun x t ht ↦ ?_⟩
  · have hgrad : PeriodicPDE.pGrad (fun y : PeriodicPDE.Torus3 ↦ A t * B (y 2)) x =
        (A t * b (x 2)) • e3 := by
      ext i
      have hsm : (fun y : PeriodicPDE.Torus3 ↦ A t * B (y 2)) =
          A t • fun y : PeriodicPDE.Torus3 ↦ B (y 2) := rfl
      rw [PeriodicPDE.pGrad_apply, hsm,
        PeriodicPDE.pDeriv_smul i (A t)
          (((isPeriodicSmooth_coord2 hB_sm).contDiff 1).differentiable one_ne_zero),
        Pi.smul_apply, smul_eq_mul, pDeriv_coord2 hB_deriv i x, PiLp.smul_apply, smul_eq_mul]
      change A t * (if i = 2 then b (x 2) else 0) =
        A t * b (x 2) * EuclideanSpace.single (2 : Fin 3) (1 : ℝ) i
      fin_cases i <;> simp
    have h0 : (fun y : PeriodicPDE.Torus3 ↦ outerProd (0 : Vec3) (0 : Vec3)) = fun _ ↦ 0 := by
      ext y i j; simp [outerProd_apply]
    rw [h0, pMatDiv_zero_torus x, timeDeriv_const, hgrad]
    simp
  · have : Fact (t ∈ Set.Icc (0 : ℝ) 1) := ⟨ht⟩
    have hint : IntervalIntegrable a volume 0 t :=
      (ha.continuousOn.mono (Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)).intervalIntegrable
    have hAd : HasDerivWithinAt A (a t) (Set.Icc 0 1) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        (ha.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (ha.continuousOn t ht)
    have hdt : timeDeriv (fun y s ↦ A s * b (y 2)) x t = a t * b (x 2) := by
      rw [timeDeriv_apply]
      exact (hAd.mul_const (b (x 2))).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
    have h0 : (fun y : PeriodicPDE.Torus3 ↦ (A t * b (y 2)) • (0 : Vec3)) = fun _ ↦ 0 := by
      ext y i; simp
    rw [hdt, h0, pDiv_zero_torus x, hh_eq, add_zero]

end Papers.arxiv_1511_03448
