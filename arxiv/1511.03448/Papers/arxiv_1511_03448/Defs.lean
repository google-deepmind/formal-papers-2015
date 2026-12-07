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

public import PaperLib.Analysis.PDE.PeriodicHolder
public import Papers.arxiv_1511_03448.GeometricLemma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Boussinesq Weak Solutions, Boussinesq-Reynolds System, and Space-Time Norms

This module defines the space-time carriers, spatial and temporal differential operators,
space-time Hölder norms, integration-by-parts identities, periodic test functions, weak
solutions of the three-dimensional periodic Boussinesq equations, and smooth solutions of
the Boussinesq-Reynolds system, all under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology
open MeasureTheory Set Filter Topology

/-! ### Section 1: Space-Time Carriers, Smoothness, and Differential Operators -/

/-- Canonical periodic space-time domain `T³ × [0, 1]`. -/
abbrev SpaceTime := PeriodicPDE.Torus3 × Set.Icc (0 : ℝ) 1

/-- Standard third coordinate basis vector `e₃ = (0, 0, 1)` in `ℝ³`. -/
abbrev e3 : Vec3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem e3_apply (i : Fin 3) : e3 i = if i = 2 then 1 else 0 := by
  simp [e3, PiLp.single_apply]

@[simp] theorem e3_apply_zero : e3 0 = 0 := by simp
@[simp] theorem e3_apply_one : e3 1 = 0 := by simp
@[simp] theorem e3_apply_two : e3 2 = 1 := by simp

/-- Space-time smoothness of a periodic field on `T³ × [0, 1]`. -/
def IsSpaceTimeSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PeriodicPDE.Torus3 → ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 q.1) q.2) (Set.univ ×ˢ Set.Icc 0 1)

@[simp] theorem isSpaceTimeSmooth_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : PeriodicPDE.Torus3 → ℝ → E) :
    IsSpaceTimeSmooth F ↔
      ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 q.1) q.2)
        (Set.univ ×ˢ Set.Icc 0 1) := Iff.rfl

private theorem uniqueDiffOn_univ_prod_Icc :
    UniqueDiffOn ℝ ((Set.univ : Set Vec3) ×ˢ Set.Icc (0 : ℝ) 1) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

private theorem isOpenQuotientMap_toTorus_prod_id :
    IsOpenQuotientMap (fun q : Vec3 × Set.Icc (0 : ℝ) 1 ↦ (PeriodicPDE.toTorus 3 q.1, q.2)) :=
  (PeriodicPDE.isOpenQuotientMap_toTorus 3).prodMap IsOpenQuotientMap.id

section SpaceTimeSmooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsSpaceTimeSmooth.contDiffOn {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    (n : ℕ) :
    ContDiffOn ℝ n (fun q : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 q.1) q.2)
      (Set.univ ×ˢ Set.Icc 0 1) :=
  hF.of_le (by exact_mod_cast le_top)

theorem IsSpaceTimeSmooth.continuousOn {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) :
    ContinuousOn (fun q : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 q.1) q.2)
      (Set.univ ×ˢ Set.Icc 0 1) :=
  ContDiffOn.continuousOn hF

theorem IsSpaceTimeSmooth.isPeriodicSmooth {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.IsPeriodicSmooth (fun x ↦ F x t) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff, PeriodicPDE.lift_def]
  exact contDiffOn_univ.mp (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun x _ ↦ ⟨Set.mem_univ x, ht⟩)

theorem IsSpaceTimeSmooth.contDiffOn_time {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (x : PeriodicPDE.Torus3) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ F x t) (Set.Icc 0 1) := by
  simpa [Function.comp_def, PeriodicPDE.toTorus_torusRepr] using
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun t ht ↦ ⟨Set.mem_univ (PeriodicPDE.torusRepr x), ht⟩)

theorem IsSpaceTimeSmooth.const (c : E) :
    IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (_ : ℝ) ↦ c) := contDiffOn_const
theorem IsSpaceTimeSmooth.add {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    IsSpaceTimeSmooth (fun x t ↦ F x t + G x t) := ContDiffOn.add hF hG
theorem IsSpaceTimeSmooth.sub {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    IsSpaceTimeSmooth (fun x t ↦ F x t - G x t) := ContDiffOn.sub hF hG
theorem IsSpaceTimeSmooth.neg {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ -F x t) := ContDiffOn.neg hF
theorem IsSpaceTimeSmooth.smul {a : PeriodicPDE.Torus3 → ℝ → ℝ}
    {F : PeriodicPDE.Torus3 → ℝ → E} (ha : IsSpaceTimeSmooth a) (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ a x t • F x t) := ContDiffOn.smul ha hF
theorem IsSpaceTimeSmooth.const_smul (c : ℝ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) : IsSpaceTimeSmooth (fun x t ↦ c • F x t) :=
  contDiffOn_const.smul hF
theorem IsSpaceTimeSmooth.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {F G : PeriodicPDE.Torus3 → ℝ → A} (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    IsSpaceTimeSmooth (fun x t ↦ F x t * G x t) := ContDiffOn.mul hF hG
theorem IsSpaceTimeSmooth.comp_smooth {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : PeriodicPDE.Torus3 → ℝ → E} {Φ : E → G} (hΦ : ContDiff ℝ ∞ Φ)
    (hF : IsSpaceTimeSmooth F) : IsSpaceTimeSmooth (fun x t ↦ Φ (F x t)) :=
  hΦ.comp_contDiffOn hF

theorem IsSpaceTimeSmooth.continuous_uncurry {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) : Continuous (fun p : SpaceTime ↦ F p.1 p.2) :=
  isOpenQuotientMap_toTorus_prod_id.isQuotientMap.continuous_iff.mpr <|
    hF.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun q ↦ ⟨Set.mem_univ q.1, q.2.2⟩

/-- View a space-time smooth field as a continuous map on `T³ × [0, 1]`. -/
def IsSpaceTimeSmooth.toContinuousMap {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) : C(SpaceTime, E) :=
  ⟨fun p ↦ F p.1 p.2, hF.continuous_uncurry⟩

@[simp] theorem IsSpaceTimeSmooth.toContinuousMap_apply {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (p : SpaceTime) : hF.toContinuousMap p = F p.1 p.2 := by rfl

/-- Time derivative of a periodic space-time field within `[0, 1]`. -/
def timeDeriv (F : PeriodicPDE.Torus3 → ℝ → E) (x : PeriodicPDE.Torus3) (t : ℝ) : E :=
  derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t
theorem timeDeriv_def (F : PeriodicPDE.Torus3 → ℝ → E) :
    timeDeriv F = fun x t ↦ derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t := by rfl
@[simp] theorem timeDeriv_apply (F : PeriodicPDE.Torus3 → ℝ → E) (x : PeriodicPDE.Torus3)
    (t : ℝ) : timeDeriv F x t = derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t := by rfl
theorem timeDeriv_const (c : E) (x : PeriodicPDE.Torus3) (t : ℝ) :
    timeDeriv (fun _ _ ↦ c) x t = 0 := by simp [timeDeriv_apply]
theorem timeDeriv_add {F G : PeriodicPDE.Torus3 → ℝ → E} {x : PeriodicPDE.Torus3}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hF : DifferentiableWithinAt ℝ (fun s ↦ F x s) (Set.Icc 0 1) t)
    (hG : DifferentiableWithinAt ℝ (fun s ↦ G x s) (Set.Icc 0 1) t) :
    timeDeriv (fun y s ↦ F y s + G y s) x t = timeDeriv F x t + timeDeriv G x t :=
  (hF.hasDerivWithinAt.add hG.hasDerivWithinAt).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
theorem timeDeriv_sub {F G : PeriodicPDE.Torus3 → ℝ → E} {x : PeriodicPDE.Torus3}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hF : DifferentiableWithinAt ℝ (fun s ↦ F x s) (Set.Icc 0 1) t)
    (hG : DifferentiableWithinAt ℝ (fun s ↦ G x s) (Set.Icc 0 1) t) :
    timeDeriv (fun y s ↦ F y s - G y s) x t = timeDeriv F x t - timeDeriv G x t :=
  (hF.hasDerivWithinAt.sub hG.hasDerivWithinAt).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
theorem timeDeriv_smul (c : ℝ) {F : PeriodicPDE.Torus3 → ℝ → E} {x : PeriodicPDE.Torus3}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hF : DifferentiableWithinAt ℝ (fun s ↦ F x s) (Set.Icc 0 1) t) :
    timeDeriv (fun y s ↦ c • F y s) x t = c • timeDeriv F x t :=
  (hF.hasDerivWithinAt.const_smul c).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
theorem timeDeriv_eq_deriv_of_mem_Ioo (F : PeriodicPDE.Torus3 → ℝ → E)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    timeDeriv F x t = deriv (fun s ↦ F x s) t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-- At any interior time `t ∈ (0, 1)`, a space-time smooth field has classical time derivative
`timeDeriv F x t`. -/
theorem hasDerivAt_timeDeriv_of_mem_Ioo {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ F x s) (timeDeriv F x t) t := by
  have h1 : ContDiffOn ℝ 1 (fun s ↦ F x s) (Set.Icc 0 1) :=
    (hF.contDiffOn_time x).of_le (by exact_mod_cast le_top)
  exact (h1.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

theorem IsSpaceTimeSmooth.timeDeriv {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) : IsSpaceTimeSmooth (timeDeriv F) := by
  rw [isSpaceTimeSmooth_iff]
  have hdf := hF.fderivWithin uniqueDiffOn_univ_prod_Icc (m := (⊤ : ℕ∞)) (by simp)
  refine ((ContinuousLinearMap.apply ℝ E ((0 : Vec3), (1 : ℝ))).contDiff.comp_contDiffOn
    hdf).congr fun q hq ↦ ?_
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (q.1, s)) ((0 : Vec3), (1 : ℝ)) (Set.Icc 0 1) q.2 :=
    (hasDerivWithinAt_const q.2 (Set.Icc 0 1) q.1).prodMk (hasDerivWithinAt_id q.2 (Set.Icc 0 1))
  have hdiff := ((hF.contDiffOn 1).differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (q.1, s)) (Set.Icc 0 1) (Set.univ ×ˢ Set.Icc 0 1) :=
    fun s hs ↦ ⟨Set.mem_univ q.1, hs⟩
  exact (hdiff.comp_hasDerivWithinAt q.2 hline hmaps).derivWithin
    ((uniqueDiffOn_Icc zero_lt_one) q.2 hq.2)

theorem IsSpaceTimeSmooth.pDeriv (i : Fin 3) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.pDeriv i (fun y ↦ F y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  have hdf := hF.fderivWithin uniqueDiffOn_univ_prod_Icc (m := (⊤ : ℕ∞)) (by simp)
  refine ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).contDiff
    |>.comp_contDiffOn hdf).congr fun q hq ↦ ?_
  have hlift := congrFun (PeriodicPDE.lift_pDeriv i (fun y ↦ F y q.2)) q.1
  rw [PeriodicPDE.lift_apply] at hlift; rw [hlift]
  have hdiff := ((hF.contDiffOn 1).differentiableOn one_ne_zero q hq).hasFDerivWithinAt
  have hinj : HasFDerivWithinAt (fun y : Vec3 ↦ (y, q.2))
      (ContinuousLinearMap.inl ℝ Vec3 ℝ) Set.univ q.1 :=
    ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)).hasFDerivWithinAt
  have hmaps : Set.MapsTo (fun y : Vec3 ↦ (y, q.2)) Set.univ (Set.univ ×ˢ Set.Icc 0 1) :=
    fun y _ ↦ ⟨Set.mem_univ y, hq.2⟩
  have hfderiv : fderiv ℝ (PeriodicPDE.lift fun y ↦ F y q.2) q.1 =
      (fderivWithin ℝ (fun p : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 p.1) p.2)
        (Set.univ ×ˢ Set.Icc 0 1) q).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ) := by
    rw [PeriodicPDE.lift_def]
    exact ((hdiff.comp q.1 hinj hmaps).hasFDerivAt Filter.univ_mem).fderiv
  rw [hfderiv]; rfl

theorem IsSpaceTimeSmooth.pGrad {F : PeriodicPDE.Torus3 → ℝ → ℝ} (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ F y t) x) := by
  rw [isSpaceTimeSmooth_iff, show (fun q : Vec3 × ℝ ↦
      PeriodicPDE.pGrad (fun y ↦ F y q.2) (PeriodicPDE.toTorus 3 q.1)) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        fun q i ↦ PeriodicPDE.pDeriv i (fun y ↦ F y q.2) (PeriodicPDE.toTorus 3 q.1) by
    ext q i; simp [PeriodicPDE.pGrad_apply]]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ hF.pDeriv i)

theorem IsSpaceTimeSmooth.pDiv {v : PeriodicPDE.Torus3 → ℝ → Vec3} (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.pDiv (fun y ↦ v y t) x) := by
  rw [isSpaceTimeSmooth_iff, show (fun q : Vec3 × ℝ ↦
      PeriodicPDE.pDiv (fun y ↦ v y q.2) (PeriodicPDE.toTorus 3 q.1)) =
      fun q ↦ ∑ i : Fin 3, PeriodicPDE.pDeriv i (fun y ↦ v y q.2 i) (PeriodicPDE.toTorus 3 q.1) by
    ext q; simp [PeriodicPDE.pDiv_apply]]
  exact ContDiffOn.sum fun i _ ↦
    (hv.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).pDeriv i

private def mat3EntryCLM (i j : Fin 3) : Mat3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm M

theorem IsSpaceTimeSmooth.pMatDiv {R : PeriodicPDE.Torus3 → ℝ → Mat3}
    (hR : IsSpaceTimeSmooth R) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.pMatDiv (fun y ↦ R y t) x) := by
  rw [isSpaceTimeSmooth_iff, show (fun q : Vec3 × ℝ ↦
      PeriodicPDE.pMatDiv (fun y ↦ R y q.2) (PeriodicPDE.toTorus 3 q.1)) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun q i ↦
        ∑ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ R y q.2 i j) (PeriodicPDE.toTorus 3 q.1) by
    ext q i; simp [PeriodicPDE.pMatDiv_apply]]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ContDiffOn.sum fun j _ ↦
      (hR.comp_smooth (mat3EntryCLM i j).contDiff).pDeriv j)

theorem IsSpaceTimeSmooth.pCurl {v : PeriodicPDE.Torus3 → ℝ → Vec3} (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.pCurl (fun y ↦ v y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  have hc : ∀ j : Fin 3, IsSpaceTimeSmooth (fun x t ↦ v x t j) :=
    fun j ↦ hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff
  rw [show (fun q : Vec3 × ℝ ↦ PeriodicPDE.pCurl (fun y ↦ v y q.2) (PeriodicPDE.toTorus 3 q.1)) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun q i ↦
        PeriodicPDE.pCurl (fun y ↦ v y q.2) (PeriodicPDE.toTorus 3 q.1) i by ext q i; rfl]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa only [Fin.zero_eta, PeriodicPDE.pCurl_apply_zero] using
      (isSpaceTimeSmooth_iff _).mp (((hc 2).pDeriv 1).sub ((hc 1).pDeriv 2))
  · simpa only [Fin.mk_one, PeriodicPDE.pCurl_apply_one] using
      (isSpaceTimeSmooth_iff _).mp (((hc 0).pDeriv 2).sub ((hc 2).pDeriv 0))
  · simpa only [Fin.reduceFinMk, PeriodicPDE.pCurl_apply_two] using
      (isSpaceTimeSmooth_iff _).mp (((hc 1).pDeriv 0).sub ((hc 0).pDeriv 1))

end SpaceTimeSmooth

/-! ### Space-Time Supremum and Spatial Hölder Norms on `T³ × [0, 1]` -/

section SpaceTimeNorms
variable {E : Type*} [NormedAddCommGroup E]

/-- Space-time supremum norm `‖F‖₀ = sup_{T³ × [0, 1]} ‖F(x, t)‖`. -/
def stSupNorm (F : PeriodicPDE.Torus3 → ℝ → E) : ℝ := ⨆ p : SpaceTime, ‖F p.1 p.2‖
theorem stSupNorm_def (F : PeriodicPDE.Torus3 → ℝ → E) :
    stSupNorm F = ⨆ p : SpaceTime, ‖F p.1 p.2‖ := by rfl
theorem bddAbove_stNorm_range {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : Continuous (fun p : SpaceTime ↦ F p.1 p.2)) :
    BddAbove (Set.range fun p : SpaceTime ↦ ‖F p.1 p.2‖) := (isCompact_range hF.norm).bddAbove
theorem stSupNorm_nonneg (F : PeriodicPDE.Torus3 → ℝ → E) : 0 ≤ stSupNorm F :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _
theorem norm_le_stSupNorm {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : Continuous (fun p : SpaceTime ↦ F p.1 p.2)) (x : PeriodicPDE.Torus3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖F x t‖ ≤ stSupNorm F :=
  le_ciSup (bddAbove_stNorm_range hF) (x, ⟨t, ht⟩)
theorem stSupNorm_le_iff {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : Continuous (fun p : SpaceTime ↦ F p.1 p.2)) {C : ℝ} :
    stSupNorm F ≤ C ↔ ∀ (x : PeriodicPDE.Torus3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ‖F x t‖ ≤ C :=
  ⟨fun h x _ ht ↦ (norm_le_stSupNorm hF x ht).trans h, fun h ↦ ciSup_le fun p ↦ h p.1 p.2.1 p.2.2⟩
theorem stSupNorm_eq_norm_toContinuousMap [NormedSpace ℝ E] {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) : stSupNorm F = ‖hF.toContinuousMap‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm, stSupNorm_def]; rfl
theorem stSupNorm_add_le {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : Continuous (fun p : SpaceTime ↦ F p.1 p.2))
    (hG : Continuous (fun p : SpaceTime ↦ G p.1 p.2)) :
    stSupNorm (fun x t ↦ F x t + G x t) ≤ stSupNorm F + stSupNorm G :=
  (stSupNorm_le_iff (hF.add hG)).mpr fun x _ ht ↦
    (norm_add_le (F x _) (G x _)).trans
      (add_le_add (norm_le_stSupNorm hF x ht) (norm_le_stSupNorm hG x ht))
theorem stSupNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (F : PeriodicPDE.Torus3 → ℝ → E) :
    stSupNorm (fun x t ↦ c • F x t) = ‖c‖ * stSupNorm F := by
  simp_rw [stSupNorm_def, norm_smul]; rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

variable [NormedSpace ℝ E]

/-- Order-`m` space-time derivative seminorm `[F]_m = sup_{t ∈ [0, 1]} [F(·, t)]_m`. -/
def stDerivSeminorm (m : ℕ) (F : PeriodicPDE.Torus3 → ℝ → E) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, PeriodicPDE.derivSeminorm m (fun x ↦ F x t)
theorem stDerivSeminorm_def (m : ℕ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    stDerivSeminorm m F =
      ⨆ t : Set.Icc (0 : ℝ) 1, PeriodicPDE.derivSeminorm m (fun x ↦ F x t) := by rfl
/-- Order-`m` spatial `α`-Hölder seminorm on `T³ × [0, 1]`. -/
def stHolderSeminorm (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, PeriodicPDE.holderSeminorm m α (fun x ↦ F x t)
theorem stHolderSeminorm_def (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    stHolderSeminorm m α F =
      ⨆ t : Set.Icc (0 : ℝ) 1, PeriodicPDE.holderSeminorm m α (fun x ↦ F x t) := by rfl
/-- Full spatial `C^m` norm over `T³ × [0, 1]`. -/
def stCmNorm (m : ℕ) (F : PeriodicPDE.Torus3 → ℝ → E) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), stDerivSeminorm j F
theorem stCmNorm_def (m : ℕ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    stCmNorm m F = ∑ j ∈ Finset.range (m + 1), stDerivSeminorm j F := by rfl
/-- Full spatial `C^{m,α}` Hölder norm over `T³ × [0, 1]`. -/
def stHolderNorm (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) : ℝ :=
  stCmNorm m F + stHolderSeminorm m α F
theorem stHolderNorm_def (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    stHolderNorm m α F = stCmNorm m F + stHolderSeminorm m α F := by rfl

theorem stDerivSeminorm_nonneg (m : ℕ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    0 ≤ stDerivSeminorm m F := Real.iSup_nonneg fun _ ↦ PeriodicPDE.derivSeminorm_nonneg m _
theorem stHolderSeminorm_nonneg (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    0 ≤ stHolderSeminorm m α F := Real.iSup_nonneg fun _ ↦ PeriodicPDE.holderSeminorm_nonneg m α _
theorem stCmNorm_nonneg (m : ℕ) (F : PeriodicPDE.Torus3 → ℝ → E) : 0 ≤ stCmNorm m F :=
  Finset.sum_nonneg fun j _ ↦ stDerivSeminorm_nonneg j F
theorem stHolderNorm_nonneg (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    0 ≤ stHolderNorm m α F := add_nonneg (stCmNorm_nonneg m F) (stHolderSeminorm_nonneg m α F)

theorem stDerivSeminorm_zero_eq_stSupNorm {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : Continuous (fun p : SpaceTime ↦ F p.1 p.2)) :
    stDerivSeminorm 0 F = stSupNorm F := by
  rw [stDerivSeminorm_def, stSupNorm_def]
  simp_rw [PeriodicPDE.derivSeminorm_zero_eq_supNorm, PeriodicPDE.supNorm_def]
  apply le_antisymm
  · exact ciSup_le fun t ↦ ciSup_le fun x ↦ le_ciSup (bddAbove_stNorm_range hF) (x, t)
  · refine ciSup_le fun p ↦ ?_
    have ht_bdd : BddAbove
        (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦ ⨆ x : PeriodicPDE.Torus3, ‖F x t‖) :=
      ⟨stSupNorm F, by
        rintro _ ⟨t, rfl⟩
        exact ciSup_le fun x ↦ le_ciSup (bddAbove_stNorm_range hF) (x, t)⟩
    have hslice : Continuous (fun x : PeriodicPDE.Torus3 ↦ F x p.2) :=
      hF.comp (continuous_id.prodMk (continuous_const (y := p.2)))
    have hx_bdd := PeriodicPDE.bddAbove_norm_range hslice
    exact (le_ciSup hx_bdd p.1).trans (le_ciSup ht_bdd p.2)

theorem stDerivSeminorm_le_stCmNorm {j m : ℕ} (hjm : j ≤ m) (F : PeriodicPDE.Torus3 → ℝ → E) :
    stDerivSeminorm j F ≤ stCmNorm m F :=
  Finset.single_le_sum (fun k _ ↦ stDerivSeminorm_nonneg k F)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))
theorem stCmNorm_le_stHolderNorm (m : ℕ) (α : ℝ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    stCmNorm m F ≤ stHolderNorm m α F := le_add_of_nonneg_right (stHolderSeminorm_nonneg m α F)
theorem stSupNorm_le_stHolderNorm (m : ℕ) (α : ℝ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : Continuous (fun p : SpaceTime ↦ F p.1 p.2)) :
    stSupNorm F ≤ stHolderNorm m α F := by
  rw [← stDerivSeminorm_zero_eq_stSupNorm hF]
  exact (stDerivSeminorm_le_stCmNorm (Nat.zero_le m) F).trans (stCmNorm_le_stHolderNorm m α F)

private lemma norm_iteratedFDeriv_slice_le (m : ℕ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Vec3 × ℝ → F}
    (hg : ContDiffOn ℝ ∞ g (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))
    {x : Vec3} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ m (fun y : Vec3 ↦ g (y, t)) x‖ ≤
      ‖iteratedFDerivWithin ℝ m g (Set.univ ×ˢ Set.Icc 0 1) (x, t)‖ := by
  induction m generalizing F g with
  | zero => simp
  | succ m ih =>
    let G := fderivWithin ℝ g (Set.univ ×ˢ Set.Icc 0 1)
    have hG : ContDiffOn ℝ ∞ G (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
      hg.fderivWithin uniqueDiffOn_univ_prod_Icc (by simp)
    have hfd : fderiv ℝ (fun y : Vec3 ↦ g (y, t)) =
        fun y ↦ (G (y, t)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ) := by
      ext y v
      have hdiff := ((hg.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn
        one_ne_zero (y, t) ⟨Set.mem_univ y, ht⟩).hasFDerivWithinAt
      have hinj : HasFDerivWithinAt (fun z : Vec3 ↦ (z, t))
          (ContinuousLinearMap.inl ℝ Vec3 ℝ) Set.univ y :=
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)).hasFDerivWithinAt
      have hmaps : Set.MapsTo (fun z : Vec3 ↦ (z, t)) Set.univ (Set.univ ×ˢ Set.Icc 0 1) :=
        fun z _ ↦ ⟨Set.mem_univ z, ht⟩
      exact congrArg (fun L : Vec3 →L[ℝ] F ↦ L v)
        ((hdiff.comp y hinj hmaps).hasFDerivAt Filter.univ_mem).fderiv
    let compInl : ((Vec3 × ℝ) →L[ℝ] F) →L[ℝ] (Vec3 →L[ℝ] F) :=
      ContinuousLinearMap.compL ℝ Vec3 (Vec3 × ℝ) F |>.flip (ContinuousLinearMap.inl ℝ Vec3 ℝ)
    have hcompInl_norm : ‖compInl‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
        rw [one_mul]; refine (L.opNorm_comp_le _).trans ?_
        have hinl : ‖ContinuousLinearMap.inl ℝ Vec3 ℝ‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
        simpa using mul_le_mul_of_nonneg_left hinl (norm_nonneg L)
    have hslice_smooth : ContDiff ℝ m (fun y : Vec3 ↦ G (y, t)) :=
      (contDiffOn_univ.mp (hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun y _ ↦ ⟨Set.mem_univ y, ht⟩)).of_le (by exact_mod_cast le_top)
    calc ‖iteratedFDeriv ℝ (m + 1) (fun y : Vec3 ↦ g (y, t)) x‖
        = ‖iteratedFDeriv ℝ m (compInl ∘ fun y : Vec3 ↦ G (y, t)) x‖ := by
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
            LinearIsometryEquiv.norm_map, hfd]; rfl
      _ ≤ ‖compInl‖ * ‖iteratedFDeriv ℝ m (fun y : Vec3 ↦ G (y, t)) x‖ := by
          rw [compInl.iteratedFDeriv_comp_left hslice_smooth.contDiffAt le_rfl]
          exact compInl.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ m (fun y : Vec3 ↦ G (y, t)) x‖ :=
          mul_le_mul_of_nonneg_right hcompInl_norm (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ m (fun y : Vec3 ↦ G (y, t)) x‖ := one_mul _
      _ ≤ ‖iteratedFDerivWithin ℝ m G (Set.univ ×ˢ Set.Icc 0 1) (x, t)‖ := ih hG
      _ = ‖iteratedFDerivWithin ℝ (m + 1) g (Set.univ ×ˢ Set.Icc 0 1) (x, t)‖ := by
          rw [iteratedFDerivWithin_succ_eq_comp_right uniqueDiffOn_univ_prod_Icc
            ⟨Set.mem_univ x, ht⟩, Function.comp_apply, LinearIsometryEquiv.norm_map]

private lemma bddAbove_derivSeminorm_of_smooth (m : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
      PeriodicPDE.derivSeminorm m (fun x ↦ F x t)) := by
  have hcm := (hF.contDiffOn m).continuousOn_iteratedFDerivWithin le_rfl uniqueDiffOn_univ_prod_Icc
  let K : Set (Vec3 × ℝ) :=
    ({x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := by
    have hcube : IsCompact {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)} := by
      rw [show {x : Vec3 | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) (2 * Real.pi)} =
          (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
            Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)) by
        ext x; exact ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin 3) ℝ x, fun i _ ↦ hx i, by ext i; rfl⟩,
          by rintro ⟨y, hy, rfl⟩ i; exact hy i (Set.mem_univ i)⟩]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    exact hcube.prod isCompact_Icc
  obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn
    (hcm.norm.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl))).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  refine (PeriodicPDE.derivSeminorm_le_iff ((hF.isPeriodicSmooth ht).contDiff m)).mpr fun x ↦ ?_
  let xr : Vec3 := PeriodicPDE.torusRepr (PeriodicPDE.toTorus 3 x)
  have hxr_mem : (xr, t) ∈ K := ⟨fun i ↦ by
    rw [PeriodicPDE.torusRepr_apply]
    have hmem := (AddCircle.equivIco (2 * Real.pi) 0 (PeriodicPDE.toTorus 3 x i)).2
    exact ⟨hmem.1, by linarith [hmem.2]⟩, ht⟩
  have hshift : ‖iteratedFDeriv ℝ m (PeriodicPDE.lift fun y ↦ F y t) x‖ =
      ‖iteratedFDeriv ℝ m (PeriodicPDE.lift fun y ↦ F y t) xr‖ := by
    obtain ⟨k, hk⟩ := (PeriodicPDE.toTorus_eq_iff 3).mp
      (PeriodicPDE.toTorus_torusRepr (PeriodicPDE.toTorus 3 x))
    have hper : Function.Periodic (PeriodicPDE.lift fun y ↦ F y t)
        (WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)) :=
      fun z ↦ PeriodicPDE.lift_periodic_int _ k z
    rw [hk, hper.iteratedFDeriv m xr]
  rw [hshift, show PeriodicPDE.lift (fun y ↦ F y t) =
      fun y : Vec3 ↦ F (PeriodicPDE.toTorus 3 y) t by ext y; simp [PeriodicPDE.lift_apply]]
  exact (norm_iteratedFDeriv_slice_le m hF ht).trans
    ((hM ⟨(xr, t), hxr_mem, rfl⟩).trans (le_max_left _ _))

private lemma bddAbove_holderSeminorm_of_smooth (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
      PeriodicPDE.holderSeminorm m α (fun x ↦ F x t)) := by
  obtain ⟨M₀, hM₀⟩ := bddAbove_derivSeminorm_of_smooth m hF
  obtain ⟨M₁, hM₁⟩ := bddAbove_derivSeminorm_of_smooth (m + 1) hF
  refine ⟨2 * max M₀ 0 + max M₁ 0, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  linarith [PeriodicPDE.holderSeminorm_le_two_mul_add hα0 hα1
      ((hF.isPeriodicSmooth ht).contDiff (m + 1)),
    (hM₀ ⟨⟨t, ht⟩, rfl⟩).trans (le_max_left M₀ 0), (hM₁ ⟨⟨t, ht⟩, rfl⟩).trans (le_max_left M₁ 0)]

theorem derivSeminorm_le_stDerivSeminorm (m : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.derivSeminorm m (fun x ↦ F x t) ≤ stDerivSeminorm m F :=
  le_ciSup (bddAbove_derivSeminorm_of_smooth m hF) ⟨t, ht⟩
theorem holderSeminorm_le_stHolderSeminorm (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.holderSeminorm m α (fun x ↦ F x t) ≤ stHolderSeminorm m α F :=
  le_ciSup (bddAbove_holderSeminorm_of_smooth m hα0 hα1 hF) ⟨t, ht⟩
theorem cmNorm_le_stCmNorm (m : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.cmNorm m (fun x ↦ F x t) ≤ stCmNorm m F := by
  rw [PeriodicPDE.cmNorm_def, stCmNorm_def]
  exact Finset.sum_le_sum fun j _ ↦ derivSeminorm_le_stDerivSeminorm j hF ht
theorem holderNorm_le_stHolderNorm (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.holderNorm m α (fun x ↦ F x t) ≤ stHolderNorm m α F := by
  rw [PeriodicPDE.holderNorm_def, stHolderNorm_def]
  exact add_le_add (cmNorm_le_stCmNorm m hF ht) (holderSeminorm_le_stHolderSeminorm m hα0 hα1 hF ht)
theorem stDerivSeminorm_le_iff (m : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) {C : ℝ} :
    stDerivSeminorm m F ≤ C ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.derivSeminorm m (fun x ↦ F x t) ≤ C :=
  ⟨fun h _ ht ↦ (derivSeminorm_le_stDerivSeminorm m hF ht).trans h,
    fun h ↦ ciSup_le fun t ↦ h t.1 t.2⟩
theorem stHolderSeminorm_le_iff (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) {C : ℝ} :
    stHolderSeminorm m α F ≤ C ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.holderSeminorm m α (fun x ↦ F x t) ≤ C :=
  ⟨fun h _ ht ↦ (holderSeminorm_le_stHolderSeminorm m hα0 hα1 hF ht).trans h,
    fun h ↦ ciSup_le fun t ↦ h t.1 t.2⟩
theorem stHolderNorm_le_of_forall (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) {C₁ C₂ : ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.cmNorm m (fun x ↦ F x t) ≤ C₁)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.holderSeminorm m α (fun x ↦ F x t) ≤ C₂) :
    stHolderNorm m α F ≤ (m + 1 : ℝ) * max C₁ 0 + C₂ := by
  have hcm : stCmNorm m F ≤ (m + 1 : ℝ) * max C₁ 0 := by
    rw [stCmNorm_def]
    calc ∑ j ∈ Finset.range (m + 1), stDerivSeminorm j F
        ≤ ∑ _j ∈ Finset.range (m + 1), max C₁ 0 := Finset.sum_le_sum fun j hj ↦
          (stDerivSeminorm_le_iff j hF).mpr fun t ht ↦ by
            have hj_le : PeriodicPDE.derivSeminorm j (fun x ↦ F x t) ≤
                PeriodicPDE.cmNorm m (fun x ↦ F x t) :=
              PeriodicPDE.derivSeminorm_le_cmNorm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) _
            exact hj_le.trans ((h1 t ht).trans (le_max_left _ _))
      _ = (m + 1 : ℝ) * max C₁ 0 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact add_le_add hcm ((stHolderSeminorm_le_iff m hα0 hα1 hF).mpr h2)

theorem stHolderNorm_zero_le_of_forall {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.holderNorm 0 α (fun x ↦ F x t) ≤ C) :
    stHolderNorm 0 α F ≤ 2 * C := by
  have h1 := stHolderNorm_le_of_forall 0 hα0 hα1 hF
    (fun t ht ↦ (PeriodicPDE.cmNorm_le_holderNorm 0 α _).trans (h t ht))
    (fun t ht ↦ by
      have ht' := h t ht
      rw [PeriodicPDE.holderNorm_def] at ht'
      exact (le_add_of_nonneg_left (PeriodicPDE.cmNorm_nonneg 0 _)).trans ht')
  rw [max_eq_left hC, Nat.cast_zero] at h1
  linarith

theorem stDerivSeminorm_add_le (m : ℕ) {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    stDerivSeminorm m (fun x t ↦ F x t + G x t) ≤ stDerivSeminorm m F + stDerivSeminorm m G :=
  (stDerivSeminorm_le_iff m (hF.add hG)).mpr fun _ ht ↦
    (PeriodicPDE.derivSeminorm_add_le ((hF.isPeriodicSmooth ht).contDiff m)
      ((hG.isPeriodicSmooth ht).contDiff m)).trans
      (add_le_add (derivSeminorm_le_stDerivSeminorm m hF ht)
        (derivSeminorm_le_stDerivSeminorm m hG ht))
theorem stDerivSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (m : ℕ) (c : 𝕜) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) :
    stDerivSeminorm m (fun x t ↦ c • F x t) = ‖c‖ * stDerivSeminorm m F := by
  rw [stDerivSeminorm_def, stDerivSeminorm_def]
  simp_rw [show ∀ t : Set.Icc (0 : ℝ) 1, PeriodicPDE.derivSeminorm m (fun x ↦ c • F x t) =
      ‖c‖ * PeriodicPDE.derivSeminorm m (fun x ↦ F x t) from
    fun t ↦ PeriodicPDE.derivSeminorm_smul c ((hF.isPeriodicSmooth t.2).contDiff m)]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
theorem stHolderSeminorm_add_le (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F G : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    stHolderSeminorm m α (fun x t ↦ F x t + G x t) ≤
      stHolderSeminorm m α F + stHolderSeminorm m α G :=
  (stHolderSeminorm_le_iff m hα0 hα1 (hF.add hG)).mpr fun _ ht ↦
    (PeriodicPDE.holderSeminorm_add_le hα0 hα1 ((hF.isPeriodicSmooth ht).contDiff (m + 1))
      ((hG.isPeriodicSmooth ht).contDiff (m + 1))).trans
      (add_le_add (holderSeminorm_le_stHolderSeminorm m hα0 hα1 hF ht)
        (holderSeminorm_le_stHolderSeminorm m hα0 hα1 hG ht))
theorem stHolderSeminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : 𝕜)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    stHolderSeminorm m α (fun x t ↦ c • F x t) = ‖c‖ * stHolderSeminorm m α F := by
  rw [stHolderSeminorm_def, stHolderSeminorm_def]
  simp_rw [show ∀ t : Set.Icc (0 : ℝ) 1, PeriodicPDE.holderSeminorm m α (fun x ↦ c • F x t) =
      ‖c‖ * PeriodicPDE.holderSeminorm m α (fun x ↦ F x t) from
    fun t ↦ PeriodicPDE.holderSeminorm_smul hα0 hα1 c ((hF.isPeriodicSmooth t.2).contDiff (m + 1))]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
theorem stCmNorm_add_le (m : ℕ) {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    stCmNorm m (fun x t ↦ F x t + G x t) ≤ stCmNorm m F + stCmNorm m G := by
  rw [stCmNorm_def, stCmNorm_def, stCmNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ stDerivSeminorm_add_le j hF hG
theorem stCmNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (m : ℕ) (c : 𝕜) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) : stCmNorm m (fun x t ↦ c • F x t) = ‖c‖ * stCmNorm m F := by
  rw [stCmNorm_def, stCmNorm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ stDerivSeminorm_smul j c hF
theorem stHolderNorm_add_le (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F G : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    stHolderNorm m α (fun x t ↦ F x t + G x t) ≤ stHolderNorm m α F + stHolderNorm m α G := by
  rw [stHolderNorm_def, stHolderNorm_def, stHolderNorm_def]
  linarith [stCmNorm_add_le m hF hG, stHolderSeminorm_add_le m hα0 hα1 hF hG]
theorem stHolderNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (c : 𝕜)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    stHolderNorm m α (fun x t ↦ c • F x t) = ‖c‖ * stHolderNorm m α F := by
  rw [stHolderNorm_def, stHolderNorm_def, stCmNorm_smul m c hF,
    stHolderSeminorm_smul m hα0 hα1 c hF, mul_add]

theorem stDerivSeminorm_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) (m : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E₁}
    {H : PeriodicPDE.Torus3 → ℝ → E₂} (hF : IsSpaceTimeSmooth F) (hH : IsSpaceTimeSmooth H) :
    stDerivSeminorm m (fun x t ↦ B (F x t) (H x t)) ≤
      ‖B‖ * ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * stDerivSeminorm k F * stDerivSeminorm (m - k) H := by
  have hBH : IsSpaceTimeSmooth (fun x t ↦ B (F x t) (H x t)) :=
    B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hF.prodMk hH)
  refine (stDerivSeminorm_le_iff m hBH).mpr fun t ht ↦
    (PeriodicPDE.derivSeminorm_bilin_le B m ((hF.isPeriodicSmooth ht).contDiff m)
      ((hH.isPeriodicSmooth ht).contDiff m)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (norm_nonneg B))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (derivSeminorm_le_stDerivSeminorm k hF ht) (Nat.cast_nonneg _))
    (derivSeminorm_le_stDerivSeminorm (m - k) hH ht)
    (PeriodicPDE.derivSeminorm_nonneg (m - k) _)
    (mul_nonneg (Nat.cast_nonneg _) (stDerivSeminorm_nonneg k F))

theorem stHolderNorm_zero_bilin_le {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E₁} {H : PeriodicPDE.Torus3 → ℝ → E₂}
    (hF : IsSpaceTimeSmooth F) (hH : IsSpaceTimeSmooth H) :
    stHolderNorm 0 α (fun x t ↦ B (F x t) (H x t)) ≤
      ‖B‖ * (stHolderNorm 0 α F * stSupNorm H + stSupNorm F * stHolderNorm 0 α H) := by
  have hBH : IsSpaceTimeSmooth (fun x t ↦ B (F x t) (H x t)) :=
    B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hF.prodMk hH)
  have hsup : stSupNorm (fun x t ↦ B (F x t) (H x t)) ≤ ‖B‖ * stSupNorm F * stSupNorm H :=
    (stSupNorm_le_iff hBH.continuous_uncurry).mpr fun x _ ht ↦ (B.le_opNorm₂ _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left
        (norm_le_stSupNorm hF.continuous_uncurry x ht) (norm_nonneg B))
        (norm_le_stSupNorm hH.continuous_uncurry x ht) (norm_nonneg _)
        (mul_nonneg (norm_nonneg B) (stSupNorm_nonneg F))
  have hsemi : stHolderSeminorm 0 α (fun x t ↦ B (F x t) (H x t)) ≤
      ‖B‖ * (stHolderSeminorm 0 α F * stSupNorm H + stSupNorm F * stHolderSeminorm 0 α H) := by
    refine (stHolderSeminorm_le_iff 0 hα0 hα1 hBH).mpr fun t ht ↦
      (PeriodicPDE.holderSeminorm_zero_bilin_le B hα0 hα1 ((hF.isPeriodicSmooth ht).contDiff 1)
        ((hH.isPeriodicSmooth ht).contDiff 1)).trans ?_
    have hFs : PeriodicPDE.supNorm (fun x ↦ F x t) ≤ stSupNorm F := by
      rw [← PeriodicPDE.derivSeminorm_zero_eq_supNorm,
        ← stDerivSeminorm_zero_eq_stSupNorm hF.continuous_uncurry]
      exact derivSeminorm_le_stDerivSeminorm 0 hF ht
    have hHs : PeriodicPDE.supNorm (fun x ↦ H x t) ≤ stSupNorm H := by
      rw [← PeriodicPDE.derivSeminorm_zero_eq_supNorm,
        ← stDerivSeminorm_zero_eq_stSupNorm hH.continuous_uncurry]
      exact derivSeminorm_le_stDerivSeminorm 0 hH ht
    have hFh := holderSeminorm_le_stHolderSeminorm 0 hα0 hα1 hF ht
    have hHh := holderSeminorm_le_stHolderSeminorm 0 hα0 hα1 hH ht
    have := PeriodicPDE.holderSeminorm_nonneg 0 α (fun x ↦ F x t)
    have := PeriodicPDE.holderSeminorm_nonneg 0 α (fun x ↦ H x t)
    have := PeriodicPDE.supNorm_nonneg (fun x ↦ F x t)
    have := PeriodicPDE.supNorm_nonneg (fun x ↦ H x t)
    have := stHolderSeminorm_nonneg 0 α F; have := stHolderSeminorm_nonneg 0 α H
    have := stSupNorm_nonneg F; have := stSupNorm_nonneg H; gcongr
  have h0F : stHolderNorm 0 α F = stSupNorm F + stHolderSeminorm 0 α F := by
    rw [stHolderNorm_def, stCmNorm_def, Finset.sum_range_one,
      stDerivSeminorm_zero_eq_stSupNorm hF.continuous_uncurry]
  have h0H : stHolderNorm 0 α H = stSupNorm H + stHolderSeminorm 0 α H := by
    rw [stHolderNorm_def, stCmNorm_def, Finset.sum_range_one,
      stDerivSeminorm_zero_eq_stSupNorm hH.continuous_uncurry]
  have h0BH : stHolderNorm 0 α (fun x t ↦ B (F x t) (H x t)) =
      stSupNorm (fun x t ↦ B (F x t) (H x t)) +
        stHolderSeminorm 0 α (fun x t ↦ B (F x t) (H x t)) := by
    rw [stHolderNorm_def, stCmNorm_def, Finset.sum_range_one,
      stDerivSeminorm_zero_eq_stSupNorm hBH.continuous_uncurry]
  rw [h0BH, h0F, h0H]
  linarith [mul_nonneg (norm_nonneg B) (mul_nonneg (stSupNorm_nonneg F) (stSupNorm_nonneg H))]

end SpaceTimeNorms

/-! ### Matrix Double Contraction and Spatial Integration by Parts -/

/-- Frobenius double contraction `A : B = ∑_{i,j} A_{ij} B_{ij}` on `3 × 3` matrices. -/
def matInner (A B : Mat3) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
theorem matInner_def (A B : Mat3) :
    matInner A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by rfl
@[simp] theorem matInner_zero_left (B : Mat3) : matInner 0 B = 0 := by simp [matInner_def]
@[simp] theorem matInner_zero_right (A : Mat3) : matInner A 0 = 0 := by simp [matInner_def]
theorem matInner_comm (A B : Mat3) : matInner A B = matInner B A := by
  simp only [matInner_def, mul_comm]
theorem matInner_add_right (A B C : Mat3) : matInner A (B + C) = matInner A B + matInner A C := by
  simp only [matInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem matInner_sub_right (A B C : Mat3) : matInner A (B - C) = matInner A B - matInner A C := by
  simp only [matInner_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem matInner_smul_right (c : ℝ) (A B : Mat3) : matInner A (c • B) = c * matInner A B := by
  simp only [matInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem abs_matInner_le (A B : Mat3) : |matInner A B| ≤ 9 * ‖A‖ * ‖B‖ := by
  rw [matInner_def]
  have h1 : |∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j| ≤
      ∑ _i : Fin 3, ∑ _j : Fin 3, ‖A‖ * ‖B‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le_norm_mat3 A i j) (abs_apply_le_norm_mat3 B i j)
          (abs_nonneg _) (norm_nonneg A)
  exact h1.trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Spatial Jacobian matrix `(pJacobian φ x)_{ij} = ∂_j φ_i(x)` on `T³`. -/
def pJacobian (φ : PeriodicPDE.Torus3 → Vec3) (x : PeriodicPDE.Torus3) : Mat3 :=
  Matrix.of fun i j ↦ PeriodicPDE.pDeriv j (fun y ↦ φ y i) x
theorem pJacobian_def (φ : PeriodicPDE.Torus3 → Vec3) :
    pJacobian φ = fun x ↦ Matrix.of fun i j ↦ PeriodicPDE.pDeriv j (fun y ↦ φ y i) x := by rfl
@[simp] theorem pJacobian_apply (φ : PeriodicPDE.Torus3 → Vec3) (x : PeriodicPDE.Torus3)
    (i j : Fin 3) : pJacobian φ x i j = PeriodicPDE.pDeriv j (fun y ↦ φ y i) x := by rfl

private lemma continuous_pDeriv_torus {f : PeriodicPDE.Torus3 → ℝ}
    (hf : ContDiff ℝ 1 (PeriodicPDE.lift f)) (j : Fin 3) : Continuous (PeriodicPDE.pDeriv j f) := by
  rw [← PeriodicPDE.continuous_lift_iff, PeriodicPDE.lift_pDeriv]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private lemma integrable_torus_of_cont {g : PeriodicPDE.Torus3 → ℝ} (hg : Continuous g) :
    Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Spatial integration by parts for matrix divergence: `∫ ⟨div R, φ⟩ = - ∫ ∇φ : R`. -/
theorem integral_inner_pMatDiv_eq_neg_matInner
    {R : PeriodicPDE.Torus3 → Mat3} {φ : PeriodicPDE.Torus3 → Vec3}
    (hR : ∀ i j : Fin 3, ContDiff ℝ 1 (PeriodicPDE.lift fun y ↦ R y i j))
    (hφ : ContDiff ℝ 1 (PeriodicPDE.lift φ)) :
    ∫ x : PeriodicPDE.Torus3, ⟪PeriodicPDE.pMatDiv R x, φ x⟫_ℝ =
      -∫ x : PeriodicPDE.Torus3, matInner (pJacobian φ x) (R x) := by
  have hφc : ∀ i : Fin 3, ContDiff ℝ 1 (PeriodicPDE.lift fun y ↦ φ y i) := fun i ↦ by
    rw [show PeriodicPDE.lift (fun y ↦ φ y i) =
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ PeriodicPDE.lift φ
      by ext x; simp [PeriodicPDE.lift_apply]]
    exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hφ
  have hlhs : (fun x ↦ ⟪PeriodicPDE.pMatDiv R x, φ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, φ x i * PeriodicPDE.pDeriv j (fun y ↦ R y i j) x := by
    ext x; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PeriodicPDE.pMatDiv_apply, Finset.mul_sum]
  have hrhs : (fun x ↦ matInner (pJacobian φ x) (R x)) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ φ y i) x * R x i j := by
    ext x; simp [matInner_def, pJacobian_apply]
  have hcφ : ∀ i, Continuous (fun y ↦ φ y i) :=
    fun i ↦ (PeriodicPDE.continuous_lift_iff _).mp (hφc i).continuous
  have hcR : ∀ i j, Continuous (fun y ↦ R y i j) :=
    fun i j ↦ (PeriodicPDE.continuous_lift_iff _).mp (hR i j).continuous
  rw [hlhs, hrhs,
    integral_finsetSum (f := fun i x ↦ ∑ j : Fin 3,
      φ x i * PeriodicPDE.pDeriv j (fun y ↦ R y i j) x) _
      fun i _ ↦ integrable_torus_of_cont
        (continuous_finsetSum _ fun j _ ↦ (hcφ i).mul (continuous_pDeriv_torus (hR i j) j)),
    integral_finsetSum (f := fun i x ↦ ∑ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ φ y i) x * R x i j) _
      fun i _ ↦ integrable_torus_of_cont
        (continuous_finsetSum _ fun j _ ↦ (continuous_pDeriv_torus (hφc i) j).mul (hcR i j)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum (f := fun j x ↦ φ x i * PeriodicPDE.pDeriv j (fun y ↦ R y i j) x) _
      fun j _ ↦ integrable_torus_of_cont ((hcφ i).mul (continuous_pDeriv_torus (hR i j) j)),
    integral_finsetSum (f := fun j x ↦ PeriodicPDE.pDeriv j (fun y ↦ φ y i) x * R x i j) _
      fun j _ ↦ integrable_torus_of_cont ((continuous_pDeriv_torus (hφc i) j).mul (hcR i j)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ PeriodicPDE.integral_mul_pDeriv_eq_neg j (hφc i) (hR i j)

/-- Spatial integration by parts for gradient and divergence: `∫ ⟨∇p, φ⟩ = - ∫ p * div φ`. -/
theorem integral_inner_pGrad_eq_neg_pDiv
    {p : PeriodicPDE.Torus3 → ℝ} {φ : PeriodicPDE.Torus3 → Vec3}
    (hp : ContDiff ℝ 1 (PeriodicPDE.lift p)) (hφ : ContDiff ℝ 1 (PeriodicPDE.lift φ)) :
    ∫ x : PeriodicPDE.Torus3, ⟪PeriodicPDE.pGrad p x, φ x⟫_ℝ =
      -∫ x : PeriodicPDE.Torus3, p x * PeriodicPDE.pDiv φ x := by
  have hφc : ∀ i : Fin 3, ContDiff ℝ 1 (PeriodicPDE.lift fun y ↦ φ y i) := fun i ↦ by
    rw [show PeriodicPDE.lift (fun y ↦ φ y i) =
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘ PeriodicPDE.lift φ
      by ext x; simp [PeriodicPDE.lift_apply]]
    exact (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hφ
  have hlhs : (fun x ↦ ⟪PeriodicPDE.pGrad p x, φ x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, φ x i * PeriodicPDE.pDeriv i p x := by
    ext x; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, PeriodicPDE.pGrad_apply]
  have hrhs : (fun x ↦ p x * PeriodicPDE.pDiv φ x) =
      fun x ↦ ∑ i : Fin 3, PeriodicPDE.pDeriv i (fun y ↦ φ y i) x * p x := by
    ext x; simp only [PeriodicPDE.pDiv_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hlhs, hrhs,
    integral_finsetSum (f := fun i x ↦ φ x i * PeriodicPDE.pDeriv i p x) _ fun i _ ↦
      integrable_torus_of_cont (((PeriodicPDE.continuous_lift_iff _).mp (hφc i).continuous).mul
        (continuous_pDeriv_torus hp i)),
    integral_finsetSum (f := fun i x ↦ PeriodicPDE.pDeriv i (fun y ↦ φ y i) x * p x) _ fun i _ ↦
      integrable_torus_of_cont ((continuous_pDeriv_torus (hφc i) i).mul
        ((PeriodicPDE.continuous_lift_iff p).mp hp.continuous)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ PeriodicPDE.integral_mul_pDeriv_eq_neg i (hφc i) hp

/-- Spatial integration by parts for divergence against a scalar test function:
`∫ div(u) * ϕ = - ∫ ⟨u, ∇ϕ⟩`. -/
theorem integral_pDiv_mul_eq_neg_inner_pGrad
    {u : PeriodicPDE.Torus3 → Vec3} {ϕ : PeriodicPDE.Torus3 → ℝ}
    (hu : ContDiff ℝ 1 (PeriodicPDE.lift u)) (hϕ : ContDiff ℝ 1 (PeriodicPDE.lift ϕ)) :
    ∫ x : PeriodicPDE.Torus3, PeriodicPDE.pDiv u x * ϕ x =
      -∫ x : PeriodicPDE.Torus3, ⟪u x, PeriodicPDE.pGrad ϕ x⟫_ℝ := by
  have h := integral_inner_pGrad_eq_neg_pDiv hϕ hu
  rw [show (fun x ↦ ⟪PeriodicPDE.pGrad ϕ x, u x⟫_ℝ) = fun x ↦ ⟪u x, PeriodicPDE.pGrad ϕ x⟫_ℝ from
      funext fun x ↦ real_inner_comm _ _,
    show (fun x ↦ ϕ x * PeriodicPDE.pDiv u x) = fun x ↦ PeriodicPDE.pDiv u x * ϕ x from
      funext fun x ↦ mul_comm _ _] at h
  linarith

/-! ### Section 2: Test Functions and Weak Boussinesq Solutions -/

/-- Smooth space-time periodic test function supported in `T³ × [a, b]` with `0 < a < b < 1`. -/
def IsPeriodicTestFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : PeriodicPDE.Torus3 → ℝ → E) : Prop :=
  ContDiff ℝ ∞ (fun q : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 q.1) q.2) ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ x t, t ∉ Set.Icc a b → φ x t = 0

theorem isPeriodicTestFun_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : PeriodicPDE.Torus3 → ℝ → E) :
    IsPeriodicTestFun φ ↔
      ContDiff ℝ ∞ (fun q : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 q.1) q.2) ∧
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ x t, t ∉ Set.Icc a b → φ x t = 0 := Iff.rfl

section TestFun
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPeriodicTestFun.isSpaceTimeSmooth {φ : PeriodicPDE.Torus3 → ℝ → E}
    (hφ : IsPeriodicTestFun φ) : IsSpaceTimeSmooth φ := hφ.1.contDiffOn
theorem IsPeriodicTestFun.eq_zero_at_zero {φ : PeriodicPDE.Torus3 → ℝ → E}
    (hφ : IsPeriodicTestFun φ) (x : PeriodicPDE.Torus3) : φ x 0 = 0 := by
  rcases hφ.2 with ⟨a, _, ha, _, _, hz⟩; exact hz x 0 fun h ↦ by linarith [h.1]
theorem IsPeriodicTestFun.eq_zero_at_one {φ : PeriodicPDE.Torus3 → ℝ → E}
    (hφ : IsPeriodicTestFun φ) (x : PeriodicPDE.Torus3) : φ x 1 = 0 := by
  rcases hφ.2 with ⟨_, b, _, _, hb, hz⟩; exact hz x 1 fun h ↦ by linarith [h.2]
theorem IsPeriodicTestFun.continuous_uncurry {φ : PeriodicPDE.Torus3 → ℝ → E}
    (hφ : IsPeriodicTestFun φ) : Continuous (fun p : SpaceTime ↦ φ p.1 p.2) :=
  hφ.isSpaceTimeSmooth.continuous_uncurry

theorem IsPeriodicTestFun.pDeriv (i : Fin 3) {φ : PeriodicPDE.Torus3 → ℝ → E}
    (hφ : IsPeriodicTestFun φ) :
    IsPeriodicTestFun (fun x t ↦ PeriodicPDE.pDeriv i (fun y ↦ φ y t) x) := by
  refine ⟨?_, ?_⟩
  · rw [show (fun q : Vec3 × ℝ ↦
        PeriodicPDE.pDeriv i (fun y ↦ φ y q.2) (PeriodicPDE.toTorus 3 q.1)) =
        fun q : Vec3 × ℝ ↦ fderiv ℝ (fun p : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 p.1) p.2) q
          (EuclideanSpace.single i (1 : ℝ), 0) by
      funext q
      have hlift := congrFun (PeriodicPDE.lift_pDeriv i (fun y ↦ φ y q.2)) q.1
      rw [PeriodicPDE.lift_apply] at hlift; rw [hlift]
      have hinj : HasFDerivAt (fun y : Vec3 ↦ (y, q.2)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) q.1 :=
        (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
      have hdiff := ((hφ.1.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
        one_ne_zero (q.1, q.2)).hasFDerivAt
      rw [show fderiv ℝ (PeriodicPDE.lift fun y ↦ φ y q.2) q.1 =
          (fderiv ℝ (fun p : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 p.1) p.2) q).comp
            (ContinuousLinearMap.inl ℝ Vec3 ℝ) by
        rw [PeriodicPDE.lift_def]; exact (hdiff.comp q.1 hinj).fderiv]; rfl]
    exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).contDiff.comp
      (hφ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  · rcases hφ.2 with ⟨a, b, ha, hab, hb, hzero⟩
    refine ⟨a, b, ha, hab, hb, fun x t ht ↦ ?_⟩
    dsimp only; rw [show (fun y ↦ φ y t) = fun _ ↦ (0 : E) from funext fun y ↦ hzero y t ht,
      PeriodicPDE.pDeriv_const]; rfl

theorem IsPeriodicTestFun.timeDeriv {φ : PeriodicPDE.Torus3 → ℝ → E}
    (hφ : IsPeriodicTestFun φ) : IsPeriodicTestFun (Papers.arxiv_1511_03448.timeDeriv φ) := by
  rcases hφ.2 with ⟨a, b, ha, hab, hb, hzero⟩
  have hslice : ∀ x t, HasDerivAt (fun s : ℝ ↦ φ x s)
      (fderiv ℝ (fun p : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 p.1) p.2)
        (PeriodicPDE.torusRepr x, t) ((0 : Vec3), (1 : ℝ))) t := fun x t ↦ by
    have hdiff := ((hφ.1.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
      one_ne_zero (PeriodicPDE.torusRepr x, t)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (PeriodicPDE.torusRepr x, s)) ((0 : Vec3), (1 : ℝ)) t :=
      (hasDerivAt_const t (PeriodicPDE.torusRepr x)).prodMk (hasDerivAt_id t)
    simpa [Function.comp_def, PeriodicPDE.toTorus_torusRepr] using hdiff.comp_hasDerivAt t hline
  have heq : ∀ x t, Papers.arxiv_1511_03448.timeDeriv φ x t =
      fderiv ℝ (fun p : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 p.1) p.2)
        (PeriodicPDE.torusRepr x, t) ((0 : Vec3), (1 : ℝ)) := fun x t ↦ by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (hslice x t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
    · have hzero_nhds : (fun s : ℝ ↦ φ x s) =ᶠ[𝓝 t] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds
          (show t ∈ (Set.Icc a b)ᶜ from fun h ↦ ht ⟨ha.le.trans h.1, h.2.trans hb.le⟩)] with s hs
        exact hzero x s hs
      have hacc : ¬AccPt t (𝓟 (Set.Icc (0 : ℝ) 1)) := fun h ↦
        ht (isClosed_Icc.closure_subset h.clusterPt.mem_closure)
      rw [timeDeriv_apply, derivWithin_zero_of_not_accPt hacc,
        (hslice x t).unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hzero_nhds)]
  refine ⟨?_, a, b, ha, hab, hb, fun x t ht ↦ ?_⟩
  · rw [show (fun q : Vec3 × ℝ ↦
        Papers.arxiv_1511_03448.timeDeriv φ (PeriodicPDE.toTorus 3 q.1) q.2) =
        fun q : Vec3 × ℝ ↦ fderiv ℝ (fun p : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 p.1) p.2) q
          ((0 : Vec3), (1 : ℝ)) by
      funext q; rw [heq]
      obtain ⟨k, hk⟩ := (PeriodicPDE.toTorus_eq_iff 3).mp
        (PeriodicPDE.toTorus_torusRepr (PeriodicPDE.toTorus 3 q.1))
      have hper : Function.Periodic (fun p : Vec3 × ℝ ↦ φ (PeriodicPDE.toTorus 3 p.1) p.2)
          (WithLp.toLp 2 (fun i ↦ (k i : ℝ) * (2 * Real.pi)), (0 : ℝ)) := fun p ↦ by
        change φ (PeriodicPDE.toTorus 3 (p.1 + WithLp.toLp 2 fun i ↦ (k i : ℝ) * (2 * Real.pi)))
          (p.2 + 0) = φ (PeriodicPDE.toTorus 3 p.1) p.2
        rw [PeriodicPDE.toTorus_add_two_pi_int, add_zero]
      have hq_eq : q = (PeriodicPDE.torusRepr (PeriodicPDE.toTorus 3 q.1), q.2) +
          (WithLp.toLp 2 (fun i ↦ (k i : ℝ) * (2 * Real.pi)), (0 : ℝ)) :=
        Prod.ext hk (add_zero q.2).symm
      conv_rhs => rw [hq_eq, hper.fderiv]]
    exact (ContinuousLinearMap.apply ℝ E ((0 : Vec3), (1 : ℝ))).contDiff.comp
      (hφ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  · rw [heq]
    have hzero_nhds : (fun s : ℝ ↦ φ x s) =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs; exact hzero x s hs
    exact (hslice x t).unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hzero_nhds)

end TestFun

/-- Evaluate `u : C(SpaceTime, E)` at `(x, t) ∈ T³ × ℝ` by clamping `t` into `[0, 1]`. -/
def evalST {E : Type*} [TopologicalSpace E] (u : C(SpaceTime, E))
    (x : PeriodicPDE.Torus3) (t : ℝ) : E :=
  u (x, ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩)

theorem evalST_def {E : Type*} [TopologicalSpace E] (u : C(SpaceTime, E))
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    evalST u x t =
      u (x, ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩) := by rfl

@[simp] theorem evalST_of_mem {E : Type*} [TopologicalSpace E] (u : C(SpaceTime, E))
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    evalST u x t = u (x, ⟨t, ht⟩) := by
  rw [evalST_def]; congr 1; ext
  · rfl
  · simp [min_eq_right ht.2, max_eq_right ht.1]

theorem norm_evalST_le {E : Type*} [SeminormedAddCommGroup E] (u : C(SpaceTime, E))
    (x : PeriodicPDE.Torus3) (t : ℝ) : ‖evalST u x t‖ ≤ ‖u‖ :=
  ContinuousMap.norm_coe_le_norm u _

theorem continuous_evalST {E : Type*} [TopologicalSpace E] (u : C(SpaceTime, E)) :
    Continuous (fun q : PeriodicPDE.Torus3 × ℝ ↦ evalST u q.1 q.2) :=
  u.continuous.comp (continuous_fst.prodMk
    (((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _).comp
      continuous_snd))

/-- Weak solution predicate for the three-dimensional periodic Boussinesq equations on
`T³ × [0, 1]` (with the sign-corrected buoyancy term `+ θ ⟨e₃, φ⟩` matching
`∂_t v + div(v ⊗ v) + ∇p = θ e₃`). -/
def IsWeakBoussinesqSolution (h : PeriodicPDE.Torus3 → ℝ → ℝ)
    (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)) : Prop :=
  (∀ φ : PeriodicPDE.Torus3 → ℝ → Vec3, IsPeriodicTestFun φ →
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (⟪timeDeriv φ x t, evalST v x t⟫_ℝ +
        matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (evalST v x t) (evalST v x t)) +
        evalST p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x +
        evalST θ x t * ⟪e3, φ x t⟫_ℝ) = 0) ∧
  (∀ ϕ : PeriodicPDE.Torus3 → ℝ → ℝ, IsPeriodicTestFun ϕ →
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      (timeDeriv ϕ x t * evalST θ x t +
        ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * evalST θ x t +
        h x t * ϕ x t) = 0) ∧
  (∀ ψ : PeriodicPDE.Torus3 → ℝ → ℝ, IsPeriodicTestFun ψ →
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
      ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ = 0)

theorem isWeakBoussinesqSolution_iff (h : PeriodicPDE.Torus3 → ℝ → ℝ)
    (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)) :
    IsWeakBoussinesqSolution h v p θ ↔
      (∀ φ : PeriodicPDE.Torus3 → ℝ → Vec3, IsPeriodicTestFun φ →
        ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          (⟪timeDeriv φ x t, evalST v x t⟫_ℝ +
            matInner (pJacobian (fun y ↦ φ y t) x) (outerProd (evalST v x t) (evalST v x t)) +
            evalST p x t * PeriodicPDE.pDiv (fun y ↦ φ y t) x +
            evalST θ x t * ⟪e3, φ x t⟫_ℝ) = 0) ∧
      (∀ ϕ : PeriodicPDE.Torus3 → ℝ → ℝ, IsPeriodicTestFun ϕ →
        ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          (timeDeriv ϕ x t * evalST θ x t +
            ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ϕ y t) x⟫_ℝ * evalST θ x t +
            h x t * ϕ x t) = 0) ∧
      (∀ ψ : PeriodicPDE.Torus3 → ℝ → ℝ, IsPeriodicTestFun ψ →
        ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3,
          ⟪evalST v x t, PeriodicPDE.pGrad (fun y ↦ ψ y t) x⟫_ℝ = 0) := Iff.rfl

/-! ### Section 3: Smooth Boussinesq-Reynolds System and Uniform Limit Theorem -/

/-- Smooth solution `(v, p, θ, R, f)` of the three-dimensional periodic Boussinesq-Reynolds
system with heat source `h`, symmetric trace-free Reynolds stress `R`, and temperature flux
error `f`. -/
def IsBoussinesqReynolds (h : PeriodicPDE.Torus3 → ℝ → ℝ)
    (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3) : Prop :=
  IsSpaceTimeSmooth v ∧ IsSpaceTimeSmooth p ∧ IsSpaceTimeSmooth θ ∧
    IsSpaceTimeSmooth R ∧ IsSpaceTimeSmooth f ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (R x t).IsSymm ∧ (R x t).trace = 0) ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    timeDeriv v x t + PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y t) (v y t)) x +
      PeriodicPDE.pGrad (fun y ↦ p y t) x =
    θ x t • e3 + PeriodicPDE.pMatDiv (fun y ↦ R y t) x) ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.pDiv (fun y ↦ v y t) x = 0) ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    timeDeriv θ x t + PeriodicPDE.pDiv (fun y ↦ θ y t • v y t) x =
      h x t + PeriodicPDE.pDiv (fun y ↦ f y t) x)

theorem isBoussinesqReynolds_iff (h : PeriodicPDE.Torus3 → ℝ → ℝ)
    (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3) :
    IsBoussinesqReynolds h v p θ R f ↔
      IsSpaceTimeSmooth v ∧ IsSpaceTimeSmooth p ∧ IsSpaceTimeSmooth θ ∧
        IsSpaceTimeSmooth R ∧ IsSpaceTimeSmooth f ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (R x t).IsSymm ∧ (R x t).trace = 0) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDeriv v x t + PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y t) (v y t)) x +
          PeriodicPDE.pGrad (fun y ↦ p y t) x =
        θ x t • e3 + PeriodicPDE.pMatDiv (fun y ↦ R y t) x) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.pDiv (fun y ↦ v y t) x = 0) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDeriv θ x t + PeriodicPDE.pDiv (fun y ↦ θ y t • v y t) x =
          h x t + PeriodicPDE.pDiv (fun y ↦ f y t) x) := Iff.rfl

section ReynoldsAccessors
variable {h : PeriodicPDE.Torus3 → ℝ → ℝ} {v : PeriodicPDE.Torus3 → ℝ → Vec3}
  {p θ : PeriodicPDE.Torus3 → ℝ → ℝ} {R : PeriodicPDE.Torus3 → ℝ → Mat3}
  {f : PeriodicPDE.Torus3 → ℝ → Vec3}

theorem IsBoussinesqReynolds.smooth_v (hBR : IsBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth v := ((isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).1
theorem IsBoussinesqReynolds.smooth_p (hBR : IsBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth p := ((isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.1
theorem IsBoussinesqReynolds.smooth_θ (hBR : IsBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth θ := ((isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.1
theorem IsBoussinesqReynolds.smooth_R (hBR : IsBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth R := ((isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.2.1
theorem IsBoussinesqReynolds.smooth_f (hBR : IsBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth f := ((isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.2.2.1
end ReynoldsAccessors

end Papers.arxiv_1511_03448
