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

public import Papers.arxiv_1511_03448.SubstepPerturbations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generic Single-Direction Convex Integration Substep: Transport, Divergence, and Color Grouping

This module establishes the first half of the analytic toolkit for a single-direction convex
integration substep:

1. **Transport and divergence eliminations**: exact formulas for `(∂_t + (l / μ) · ∇)` applied to
   `wMode` and `chiMode`, together with `pMatDiv (oscMat)` and `pDiv (oscFlux)`, showing complete
   cancellation of all `λ`-proportional phase derivatives via `k · B_k = 0` and
   `(∂_t + (l / μ) · ∇) modeWave = 0`.
2. **Color-grouping seminorm estimates**: exact `C^r` derivative seminorm bounds for disjointly
   supported single-color and color-pair lattice sums.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Topology

/-! ### Part 1: Transport Operator and Exact Divergence/Transport Eliminations -/

/-- Constant-coefficient advection operator `(∂_t + (l / μ) · ∇) F` on `T³ × [0, 1]`. -/
def transportOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) (F : PeriodicPDE.Torus3 → ℝ → E)
    (x : PeriodicPDE.Torus3) (t : ℝ) : E :=
  timeDeriv F x t +
    ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ F y t) x

theorem transportOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) (F : PeriodicPDE.Torus3 → ℝ → E) :
    transportOp μ l F = fun x t ↦
      timeDeriv F x t +
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ F y t) x := by
  rfl

@[simp] theorem transportOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) (F : PeriodicPDE.Torus3 → ℝ → E)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    transportOp μ l F x t =
      timeDeriv F x t +
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ F y t) x := by
  rfl

theorem isSpaceTimeSmooth_transportOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (transportOp μ l F) := by
  rw [transportOp_def]
  exact hF.timeDeriv.add
    (isSpaceTimeSmooth_sum Finset.univ fun j _ ↦ (hF.pDeriv j).const_smul _)

theorem transportOp_modeWave_eq_zero (k : Fin 3 → ℤ) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (modeWave k μ lam l) x t = 0 :=
  transport_modeWave_eq_zero k hμ lam l x ht

theorem diffWithin_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableWithinAt ℝ (fun s ↦ F x s) (Set.Icc 0 1) t :=
  ((hF.contDiffOn_time x).of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn one_ne_zero t ht

private theorem lift_finset_sum {ι E : Type*} [AddCommMonoid E]
    (s : Finset ι) (F : ι → PeriodicPDE.Torus3 → E) :
    PeriodicPDE.lift (fun y ↦ ∑ i ∈ s, F i y) = fun y ↦ ∑ i ∈ s, PeriodicPDE.lift (F i) y := by
  ext y; simp [PeriodicPDE.lift_apply]

theorem isPeriodicSmooth_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {F : ι → PeriodicPDE.Torus3 → E}
    (hF : ∀ i ∈ s, PeriodicPDE.IsPeriodicSmooth (F i)) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ i ∈ s, F i y) :=
  (PeriodicPDE.isPeriodicSmooth_iff _).mpr <| by
    rw [lift_finset_sum]
    exact ContDiff.sum fun i hi ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hF i hi)

private theorem pDeriv_clm_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (j : Fin 3)
    {f : PeriodicPDE.Torus3 → E} (hf : Differentiable ℝ (PeriodicPDE.lift f))
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ L (f y)) x = L (PeriodicPDE.pDeriv j f x) := by
  rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
  have hcomp : PeriodicPDE.lift (fun y ↦ L (f y)) = L ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hcomp, (L.hasFDerivAt.comp (PeriodicPDE.torusRepr x) (hf _).hasFDerivAt).fderiv]; rfl

private theorem pDeriv_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (j : Fin 3) {F : ι → PeriodicPDE.Torus3 → E}
    (hF : ∀ i ∈ s, Differentiable ℝ (PeriodicPDE.lift (F i))) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, PeriodicPDE.pDeriv j (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_apply] using
      congrFun (PeriodicPDE.pDeriv_const j (0 : E)) x
  | @insert a s ha ih =>
    have hs' : Differentiable ℝ (PeriodicPDE.lift fun y ↦ ∑ i ∈ s, F i y) := by
      rw [lift_finset_sum]
      exact Differentiable.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, PeriodicPDE.pDeriv_add j (hF a (Finset.mem_insert_self a s)) hs', Pi.add_apply,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem transportOp_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) (c : E) (x : PeriodicPDE.Torus3) (t : ℝ) :
    transportOp μ l (fun _ _ ↦ c) x t = 0 := by
  rw [transportOp_apply, timeDeriv_const, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [congrFun (PeriodicPDE.pDeriv_const j c) x, Pi.zero_apply, smul_zero]

theorem transportOp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ F y s + G y s) x t =
      transportOp μ l F x t + transportOp μ l G x t := by
  simp only [transportOp_apply,
    timeDeriv_add ht (diffWithin_time hF x ht) (diffWithin_time hG x ht)]
  have hsp : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ F y t + G y t) x =
      PeriodicPDE.pDeriv j (fun y ↦ F y t) x + PeriodicPDE.pDeriv j (fun y ↦ G y t) x := fun j ↦
    congrFun (PeriodicPDE.pDeriv_add j (hF.isPeriodicSmooth ht).differentiable
      (hG.isPeriodicSmooth ht).differentiable) x
  simp_rw [hsp, smul_add, Finset.sum_add_distrib]; abel

theorem transportOp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) (c : ℝ) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ c • F y s) x t = c • transportOp μ l F x t := by
  simp only [transportOp_apply, timeDeriv_smul c ht (diffWithin_time hF x ht), smul_add,
    Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ c • F y t) = c • fun y ↦ F y t := rfl
  rw [hfun, congrFun (PeriodicPDE.pDeriv_smul j c (hF.isPeriodicSmooth ht).differentiable) x,
    Pi.smul_apply, smul_comm]

theorem transportOp_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (μ : ℕ) (l : Fin 3 → ℤ) {F G : PeriodicPDE.Torus3 → ℝ → A}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ F y s * G y s) x t =
      transportOp μ l F x t * G x t + F x t * transportOp μ l G x t := by
  have htd : timeDeriv (fun y s ↦ F y s * G y s) x t =
      timeDeriv F x t * G x t + F x t * timeDeriv G x t := by
    simp only [timeDeriv_apply]
    exact ((diffWithin_time hF x ht).hasDerivWithinAt.mul
      (diffWithin_time hG x ht).hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) t ht)
  simp only [transportOp_apply, htd]
  have hsp : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ F y t * G y t) x =
      PeriodicPDE.pDeriv j (fun y ↦ F y t) x * G x t +
        F x t * PeriodicPDE.pDeriv j (fun y ↦ G y t) x := fun j ↦
    PeriodicPDE.pDeriv_mul j (hF.isPeriodicSmooth ht).differentiable
      (hG.isPeriodicSmooth ht).differentiable x
  simp_rw [hsp, smul_add, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
      (PeriodicPDE.pDeriv j (fun y ↦ F y t) x * G x t) =
      (∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ F y t) x) * G x t := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_assoc _ _ _).symm
  have h2 : ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
      (F x t * PeriodicPDE.pDeriv j (fun y ↦ G y t) x) =
      F x t * ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ G y t) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (mul_smul_comm _ _ _).symm
  rw [h1, h2, add_mul, mul_add]; abel

theorem transportOp_clm_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (μ : ℕ) (l : Fin 3 → ℤ)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ L (F y s)) x t = L (transportOp μ l F x t) := by
  have htd : timeDeriv (fun y s ↦ L (F y s)) x t = L (timeDeriv F x t) := by
    simp only [timeDeriv_apply]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt t
      (diffWithin_time hF x ht).hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_Icc zero_lt_one) t ht)
  simp only [transportOp_apply, htd, map_add, map_sum, map_smul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pDeriv_clm_comp L j (hF.isPeriodicSmooth ht).differentiable x]

private theorem timeDeriv_pDeriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (fun y s ↦ PeriodicPDE.pDeriv i (fun z ↦ F z s) y) x t =
      PeriodicPDE.pDeriv i (fun y ↦ timeDeriv F y t) x := by
  set L : ℝ → E := fun s ↦ timeDeriv (fun y r ↦ PeriodicPDE.pDeriv i (fun z ↦ F z r) y) x s
  set R : ℝ → E := fun s ↦ PeriodicPDE.pDeriv i (fun y ↦ timeDeriv F y s) x
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, L s = R s := by
    intro s hs
    set g : Vec3 × ℝ → E := fun q ↦ F (PeriodicPDE.toTorus 3 q.1) q.2
    set xr : Vec3 := PeriodicPDE.torusRepr x
    have hcd : ContDiffAt ℝ ∞ g (xr, s) := ((isSpaceTimeSmooth_iff F).mp hF).contDiffAt
      (prod_mem_nhds Filter.univ_mem (Icc_mem_nhds hs.1 hs.2))
    have hopen : IsOpen ((Set.univ : Set Vec3) ×ˢ Set.Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
    have hsub : (Set.univ : Set Vec3) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        (Set.univ : Set Vec3) ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono Set.Subset.rfl Set.Ioo_subset_Icc_self
    have hg_diff : ∀ q ∈ (Set.univ : Set Vec3) ×ˢ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g q :=
      fun q hq ↦ (((hF.contDiffOn 1).differentiableOn one_ne_zero q (hsub hq)).differentiableAt
        (Filter.mem_of_superset (hopen.mem_nhds hq) hsub))
    have hfg_diff : DifferentiableAt ℝ (fderiv ℝ g) (xr, s) :=
      (((((isSpaceTimeSmooth_iff F).mp hF).mono hsub).fderiv_of_isOpen hopen (m := (⊤ : ℕ∞))
        (by simp) |>.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn
          one_ne_zero (xr, s) ⟨Set.mem_univ _, hs⟩).differentiableAt
        (hopen.mem_nhds ⟨Set.mem_univ _, hs⟩)
    have hL : L s = fderiv ℝ (fderiv ℝ g) (xr, s) ((0 : Vec3), (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) := by
      dsimp only [L]; rw [timeDeriv_eq_deriv_of_mem_Ioo _ x hs]
      have hev : (fun r ↦ PeriodicPDE.pDeriv i (fun z ↦ F z r) x) =ᶠ[𝓝 s]
          (fun r ↦ fderiv ℝ g (xr, r) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ ?_
        dsimp only; rw [PeriodicPDE.pDeriv_apply]
        have hlift : PeriodicPDE.lift (fun z ↦ F z r) = g ∘ fun y ↦ (y, r) := by
          ext y; simp [g, PeriodicPDE.lift_apply]
        have hinj : HasFDerivAt (fun y : Vec3 ↦ (y, r)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) xr :=
          (hasFDerivAt_id xr).prodMk (hasFDerivAt_const r xr)
        rw [hlift, ((hg_diff (xr, r) ⟨Set.mem_univ _, hr⟩).hasFDerivAt.comp xr hinj).fderiv]; rfl
      rw [hev.deriv_eq]
      have hline : HasDerivAt (fun r : ℝ ↦ (xr, r)) ((0 : Vec3), (1 : ℝ)) s :=
        (hasDerivAt_const s xr).prodMk (hasDerivAt_id s)
      exact ((ContinuousLinearMap.apply ℝ E
        (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt s
          (hfg_diff.hasFDerivAt.comp_hasDerivAt s hline)).deriv
    have hR : R s = fderiv ℝ (fderiv ℝ g) (xr, s) (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
        ((0 : Vec3), (1 : ℝ)) := by
      dsimp only [R]; rw [PeriodicPDE.pDeriv_apply]
      have hev : PeriodicPDE.lift (fun y ↦ timeDeriv F y s) =ᶠ[𝓝 xr]
          (fun y ↦ fderiv ℝ g (y, s) ((0 : Vec3), (1 : ℝ))) :=
        Filter.Eventually.of_forall fun y ↦ by
          rw [PeriodicPDE.lift_apply, timeDeriv_eq_deriv_of_mem_Ioo F _ hs]
          have hline : HasDerivAt (fun r : ℝ ↦ (y, r)) ((0 : Vec3), (1 : ℝ)) s :=
            (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
          exact ((hg_diff (y, s) ⟨Set.mem_univ _, hs⟩).hasFDerivAt.comp_hasDerivAt s hline).deriv
      rw [hev.fderiv_eq]
      have hinj : HasFDerivAt (fun y : Vec3 ↦ (y, s)) (ContinuousLinearMap.inl ℝ Vec3 ℝ) xr :=
        (hasFDerivAt_id xr).prodMk (hasFDerivAt_const s xr)
      have hcomp : HasFDerivAt (fun y : Vec3 ↦ fderiv ℝ g (y, s) ((0 : Vec3), (1 : ℝ))) _ xr :=
        (ContinuousLinearMap.apply ℝ E ((0 : Vec3), (1 : ℝ))).hasFDerivAt.comp xr
          (hfg_diff.hasFDerivAt.comp xr hinj)
      rw [hcomp.fderiv]; rfl
    rw [hL, hR, hcd.isSymmSndFDerivAt (by simp)]
  have hne : (𝓝[Set.Ioo (0 : ℝ) 1] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo zero_ne_one])
  exact tendsto_nhds_unique (((hF.pDeriv i).timeDeriv.contDiffOn_time x).continuousOn t ht |>.mono
      Set.Ioo_subset_Icc_self)
    ((((hF.timeDeriv.pDeriv i).contDiffOn_time x).continuousOn t ht |>.mono
      Set.Ioo_subset_Icc_self).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoo s hs).symm))

theorem transportOp_pDeriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ) (l : Fin 3 → ℤ) (i : Fin 3) {F : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ PeriodicPDE.pDeriv i (fun z ↦ F z s) y) x t =
      PeriodicPDE.pDeriv i (fun y ↦ transportOp μ l F y t) x := by
  have hd1 := (hF.timeDeriv.isPeriodicSmooth ht).differentiable
  have hsm_d : ∀ j : Fin 3, Differentiable ℝ (PeriodicPDE.lift fun y ↦
      ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun z ↦ F z t) y) := fun j ↦
    (((hF.isPeriodicSmooth ht).pDeriv j).smul _).differentiable
  have hd2 : Differentiable ℝ (PeriodicPDE.lift fun y ↦ ∑ j : Fin 3,
      ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun z ↦ F z t) y) := by
    rw [lift_finset_sum]; exact Differentiable.fun_sum fun j _ ↦ hsm_d j
  have htr : (fun y ↦ transportOp μ l F y t) =
      (fun y ↦ timeDeriv F y t) + (fun y ↦ ∑ j : Fin 3,
        ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun z ↦ F z t) y) := rfl
  rw [htr, congrFun (PeriodicPDE.pDeriv_add i hd1 hd2) x, Pi.add_apply,
    pDeriv_finset_sum Finset.univ i (fun j _ ↦ hsm_d j) x,
    transportOp_apply, timeDeriv_pDeriv_comm i hF x ht]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun z ↦ F z t) y) =
      ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun z ↦ F z t) := rfl
  rw [hfun, congrFun (PeriodicPDE.pDeriv_smul i ((μ : ℝ)⁻¹ * (l j : ℝ))
    ((hF.isPeriodicSmooth ht).pDeriv j).differentiable) x, Pi.smul_apply,
    PeriodicPDE.pDeriv_comm i j ((hF.isPeriodicSmooth ht).contDiff 2)]

/-- Transport operator applied to `2 Re(c · modeWave)` differentiates only the amplitude `c`. -/
theorem transportOp_two_mul_re_modeWave (k : Fin 3 → ℤ) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) {c : PeriodicPDE.Torus3 → ℝ → ℂ} (hc : IsSpaceTimeSmooth c)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ (2 : ℝ) * (c y s * modeWave k μ lam l y s).re) x t =
      (2 : ℝ) * (transportOp μ l c x t * modeWave k μ lam l x t).re := by
  have hw := isSpaceTimeSmooth_modeWave k μ lam l
  have hre : IsSpaceTimeSmooth (fun y s ↦ (c y s * modeWave k μ lam l y s).re) :=
    (hc.mul hw).comp_smooth Complex.reCLM.contDiff
  have h2 := transportOp_smul μ l (2 : ℝ) hre x ht
  simp only [smul_eq_mul] at h2
  have hclm : (fun y s ↦ (c y s * modeWave k μ lam l y s).re) =
      fun y s ↦ Complex.reCLM (c y s * modeWave k μ lam l y s) := rfl
  rw [h2, hclm, transportOp_clm_comp Complex.reCLM μ l (hc.mul hw) x ht,
    transportOp_mul μ l hc hw x ht, transportOp_modeWave_eq_zero k hμ lam l x ht,
    mul_zero, add_zero]; rfl

/-- Transport of `wMainMode l` eliminates all `λ`-proportional phase derivatives. -/
theorem transport_wMainMode_eq (cfg : SubstepConfig) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (wMainMode cfg μ lam l) x t =
      WithLp.toLp 2 fun j ↦
        (2 : ℝ) * (((transportOp μ l (bAmp cfg μ l) x t : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t)).re := by
  ext j
  have hproj := transportOp_clm_comp (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) μ l
    (isSpaceTimeSmooth_wMainMode cfg μ lam l) x ht
  change (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (transportOp μ l (wMainMode cfg μ lam l) x t) = _
  rw [← hproj]
  have hb := isSpaceTimeSmooth_bAmp cfg μ l
  have hbC : IsSpaceTimeSmooth (fun y s ↦ Complex.ofRealCLM (bAmp cfg μ l y s)) :=
    hb.comp_smooth Complex.ofRealCLM.contDiff
  have hfun : (fun y s ↦ (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (wMainMode cfg μ lam l y s)) =
      fun y s ↦ (2 : ℝ) * ((Complex.ofRealCLM (bAmp cfg μ l y s) * beltramiVec cfg.k cfg.A j) *
        modeWave cfg.k μ lam l y s).re := by
    ext y s; simp [wMainMode_apply, mul_assoc]
  rw [hfun, transportOp_two_mul_re_modeWave cfg.k hμ lam l
      (hbC.mul (IsSpaceTimeSmooth.const _)) x ht,
    transportOp_mul μ l hbC (IsSpaceTimeSmooth.const _) x ht, transportOp_const, mul_zero, add_zero,
    transportOp_clm_comp Complex.ofRealCLM μ l hb x ht]
  simp [mul_assoc]

/-- Transport of `wCorrMode l` eliminates all `λ`-proportional phase derivatives. -/
theorem transport_wCorrMode_eq (cfg : SubstepConfig) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (wCorrMode cfg μ lam l) x t =
      WithLp.toLp 2 fun j ↦
        invModeFreqNorm cfg.k lam l * (2 : ℝ) *
          (cCross (PeriodicPDE.pGrad (fun y ↦ transportOp μ l (bAmp cfg μ l) y t) x)
            (beltramiVec cfg.k cfg.A) j * modeWave cfg.k μ lam l x t).re := by
  ext j
  have hproj := transportOp_clm_comp (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) μ l
    (isSpaceTimeSmooth_wCorrMode cfg μ lam l) x ht
  change (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (transportOp μ l (wCorrMode cfg μ lam l) x t) = _
  rw [← hproj]
  have hb := isSpaceTimeSmooth_bAmp cfg μ l
  have hL_j : ∃ L : Vec3 →L[ℝ] ℂ, ∀ u : Vec3,
      L u = cCross u (beltramiVec cfg.k cfg.A) j := by
    let lm : Vec3 →ₗ[ℝ] ℂ :=
      { toFun := fun u ↦ cCross u (beltramiVec cfg.k cfg.A) j
        map_add' := fun u v ↦ by fin_cases j <;> simp [cCross_apply_zero, cCross_apply_one,
          cCross_apply_two] <;> ring
        map_smul' := fun r u ↦ by fin_cases j <;> simp [cCross_apply_zero, cCross_apply_one,
          cCross_apply_two, Algebra.smul_def] <;> ring }
    exact ⟨LinearMap.toContinuousLinearMap lm, fun _ ↦ rfl⟩
  obtain ⟨L, hL⟩ := hL_j
  have hcc : IsSpaceTimeSmooth (fun y s ↦ L (PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y)) :=
    hb.pGrad.comp_smooth L.contDiff
  have hfun : (fun y s ↦ (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (wCorrMode cfg μ lam l y s)) =
      fun y s ↦ invModeFreqNorm cfg.k lam l •
        ((2 : ℝ) * (L (PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y) *
          modeWave cfg.k μ lam l y s).re) := by
    ext y s; simp [wCorrMode_apply, hL, mul_assoc]
  have hinner : IsSpaceTimeSmooth (fun y s ↦
      (2 : ℝ) * (L (PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y) *
        modeWave cfg.k μ lam l y s).re) :=
    ((hcc.mul (isSpaceTimeSmooth_modeWave cfg.k μ lam l)).comp_smooth
      Complex.reCLM.contDiff).const_smul (2 : ℝ)
  rw [hfun, transportOp_smul μ l _ hinner x ht,
    transportOp_two_mul_re_modeWave cfg.k hμ lam l hcc x ht,
    transportOp_clm_comp L μ l hb.pGrad x ht]
  have hgrad : transportOp μ l (fun y s ↦ PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y) x t =
      PeriodicPDE.pGrad (fun y ↦ transportOp μ l (bAmp cfg μ l) y t) x := by
    ext i
    have hp := transportOp_clm_comp (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) μ l hb.pGrad x ht
    change (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
      (transportOp μ l (fun y s ↦ PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y) x t) = _
    rw [← hp, show (fun y s ↦ (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ)
        (PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y)) =
      fun y s ↦ PeriodicPDE.pDeriv i (fun z ↦ bAmp cfg μ l z s) y by
        ext y s; simp [PeriodicPDE.pGrad_apply]]
    rw [transportOp_pDeriv_comm μ l i hb x ht, PeriodicPDE.pGrad_apply]
  rw [hgrad, hL]; simp [mul_assoc]

/-- Transport of `wMode l = wMainMode l + wCorrMode l` has zero `λ`-proportional loss. -/
theorem transport_wMode_eq (cfg : SubstepConfig) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (wMode cfg μ lam l) x t =
      (WithLp.toLp 2 fun j ↦
        (2 : ℝ) * (((transportOp μ l (bAmp cfg μ l) x t : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t)).re) +
      WithLp.toLp 2 fun j ↦
        invModeFreqNorm cfg.k lam l * (2 : ℝ) *
          (cCross (PeriodicPDE.pGrad (fun y ↦ transportOp μ l (bAmp cfg μ l) y t) x)
            (beltramiVec cfg.k cfg.A) j * modeWave cfg.k μ lam l x t).re := by
  rw [wMode_def, transportOp_add μ l (isSpaceTimeSmooth_wMainMode cfg μ lam l)
    (isSpaceTimeSmooth_wCorrMode cfg μ lam l) x ht,
    transport_wMainMode_eq cfg hμ lam l x ht, transport_wCorrMode_eq cfg hμ lam l x ht]

/-- Transport of `chiMode l` differentiates only the temperature amplitude `betaAmp l`. -/
theorem transport_chiMode_eq (cfg : SubstepConfig) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (chiMode cfg μ lam l) x t =
      (2 : ℝ) * (transportOp μ l (betaAmp cfg μ l) x t * (modeWave cfg.k μ lam l x t).re) := by
  have hβ := isSpaceTimeSmooth_betaAmp cfg μ l
  have hfun : chiMode cfg μ lam l = fun y s ↦
      (2 : ℝ) * (Complex.ofRealCLM (betaAmp cfg μ l y s) * modeWave cfg.k μ lam l y s).re := by
    ext y s; simp [chiMode_apply]
  rw [hfun, transportOp_two_mul_re_modeWave cfg.k hμ lam l
    (hβ.comp_smooth Complex.ofRealCLM.contDiff) x ht,
    transportOp_clm_comp Complex.ofRealCLM μ l hβ x ht]
  simp

/-! ### Phase Product Identities and Divergence Eliminations -/

theorem oscExp_mul_oscExp (k₁ k₂ : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.oscExp k₁ x * PeriodicPDE.oscExp k₂ x =
      PeriodicPDE.oscExp (fun i ↦ k₁ i + k₂ i) x := by
  obtain ⟨y, rfl⟩ := PeriodicPDE.surjective_toTorus 3 x
  simp only [PeriodicPDE.oscExp_toTorus, ← Complex.exp_add]
  congr 1; rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring

theorem conj_oscExp (k : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) :
    conj (PeriodicPDE.oscExp k x) = PeriodicPDE.oscExp (-k) x := by
  obtain ⟨y, rfl⟩ := PeriodicPDE.surjective_toTorus 3 x
  simp only [PeriodicPDE.oscExp_toTorus, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal, map_intCast, Pi.neg_apply,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring

theorem modeWave_sq_eq (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    modeWave k μ lam l x t ^ 2 =
      timePhase k μ lam l t ^ 2 *
        PeriodicPDE.oscExp (fun i ↦ ((2 * (lam * freqMult l) : ℕ) : ℤ) * k i) x := by
  rw [modeWave_apply, mul_pow, sq, sq, oscExp_mul_oscExp]
  congr 2; ext i; simp only [modeFreq_apply]; push_cast; ring

theorem modeWave_mul_modeWave_eq (k : Fin 3 → ℤ) (μ lam : ℕ) (l l' : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    modeWave k μ lam l x t * modeWave k μ lam l' x t =
      (timePhase k μ lam l t * timePhase k μ lam l' t) *
        PeriodicPDE.oscExp (fun i ↦ ((lam * (freqMult l + freqMult l') : ℕ) : ℤ) * k i) x := by
  rw [modeWave_apply, modeWave_apply,
    show timePhase k μ lam l t * PeriodicPDE.oscExp (modeFreq k lam l) x *
        (timePhase k μ lam l' t * PeriodicPDE.oscExp (modeFreq k lam l') x) =
      (timePhase k μ lam l t * timePhase k μ lam l' t) *
        (PeriodicPDE.oscExp (modeFreq k lam l) x * PeriodicPDE.oscExp (modeFreq k lam l') x) by
      ring,
    oscExp_mul_oscExp]
  congr 2; ext i; simp only [modeFreq_apply]; push_cast; ring

theorem modeWave_mul_conj_modeWave_eq (k : Fin 3 → ℤ) (μ lam : ℕ) (l l' : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    modeWave k μ lam l x t * conj (modeWave k μ lam l' x t) =
      (timePhase k μ lam l t * conj (timePhase k μ lam l' t)) *
        PeriodicPDE.oscExp (fun i ↦ (lam : ℤ) * ((freqMult l : ℤ) - (freqMult l' : ℤ)) * k i)
          x := by
  rw [modeWave_apply, modeWave_apply, map_mul, conj_oscExp,
    show timePhase k μ lam l t * PeriodicPDE.oscExp (modeFreq k lam l) x *
        (conj (timePhase k μ lam l' t) * PeriodicPDE.oscExp (-modeFreq k lam l') x) =
      (timePhase k μ lam l t * conj (timePhase k μ lam l' t)) *
        (PeriodicPDE.oscExp (modeFreq k lam l) x * PeriodicPDE.oscExp (-modeFreq k lam l') x) by
      ring,
    oscExp_mul_oscExp]
  congr 2; ext i; simp only [modeFreq_apply, Pi.neg_apply]; push_cast; ring

private theorem isPeriodicSmooth_two_re_osc {c : PeriodicPDE.Torus3 → ℝ}
    (hc : PeriodicPDE.IsPeriodicSmooth c) (a φ : ℂ) (ξ : Fin 3 → ℤ) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦
      (2 : ℝ) * ((c y : ℂ) * (a * (φ * PeriodicPDE.oscExp ξ y))).re) :=
  (((hc.comp_smooth Complex.ofRealCLM.contDiff).mul
    ((PeriodicPDE.IsPeriodicSmooth.const a).mul
      ((PeriodicPDE.IsPeriodicSmooth.const φ).mul
        (PeriodicPDE.isPeriodicSmooth_oscExp ξ)))).comp_smooth
    Complex.reCLM.contDiff).smul (2 : ℝ)

private theorem sum_pDeriv_osc_elim {k : Fin 3 → ℤ} {c : PeriodicPDE.Torus3 → ℝ}
    (hc : PeriodicPDE.IsPeriodicSmooth c) (a : Fin 3 → ℂ) (ha : ∑ j : Fin 3, (k j : ℂ) * a j = 0)
    (m : ℤ) (φ : ℂ) (x : PeriodicPDE.Torus3) :
    ∑ j : Fin 3, PeriodicPDE.pDeriv j
        (fun y ↦ (2 : ℝ) * ((c y : ℂ) * (a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y))).re)
        x =
      (2 : ℝ) * ((∑ j : Fin 3, ((PeriodicPDE.pDeriv (F := ℝ) j c x : ℝ) : ℂ) * a j) *
        (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) x)).re := by
  have he_sm := PeriodicPDE.isPeriodicSmooth_oscExp (fun n ↦ m * k n)
  have hcC : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (c y : ℂ)) :=
    hc.comp_smooth Complex.ofRealCLM.contDiff
  have hterm : ∀ j : Fin 3, PeriodicPDE.pDeriv j
      (fun y ↦ (2 : ℝ) * ((c y : ℂ) * (a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y))).re)
      x =
      (2 : ℝ) * ((((PeriodicPDE.pDeriv (F := ℝ) j c x : ℝ) : ℂ) * a j +
        ((c x : ℂ) * Complex.I * (m : ℂ)) * ((k j : ℂ) * a j)) *
        (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) x)).re := fun j ↦ by
    have hae : PeriodicPDE.IsPeriodicSmooth
        (fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) :=
      (PeriodicPDE.IsPeriodicSmooth.const _).mul ((PeriodicPDE.IsPeriodicSmooth.const _).mul he_sm)
    have hprod := hcC.mul hae
    have hre := hprod.comp_smooth Complex.reCLM.contDiff
    have hfun : (fun y ↦ (2 : ℝ) * ((c y : ℂ) *
        (a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y))).re) =
        (2 : ℝ) • (Complex.reCLM ∘ ((fun y ↦ (c y : ℂ)) *
          fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y))) := rfl
    rw [hfun, congrFun (PeriodicPDE.pDeriv_smul j (2 : ℝ) hre.differentiable) x, Pi.smul_apply,
      smul_eq_mul]
    have hre' : PeriodicPDE.pDeriv j
        (Complex.reCLM ∘ ((fun y ↦ (c y : ℂ)) *
          fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y))) x =
        Complex.reCLM (PeriodicPDE.pDeriv j
          ((fun y ↦ (c y : ℂ)) *
            fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) x) :=
      pDeriv_clm_comp Complex.reCLM j hprod.differentiable x
    have hmul : ((fun y ↦ (c y : ℂ)) *
        fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) =
        fun y ↦ (c y : ℂ) * (a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) := rfl
    rw [hre', hmul, PeriodicPDE.pDeriv_mul j hcC.differentiable hae.differentiable x]
    have hofR := pDeriv_clm_comp Complex.ofRealCLM j hc.differentiable x
    have hde : PeriodicPDE.pDeriv j
        (fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) x =
        a j * (φ * (Complex.I * ((m * k j : ℤ) : ℂ) *
          PeriodicPDE.oscExp (fun n ↦ m * k n) x)) := by
      have h1 : (fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) =
          (a j * φ) • PeriodicPDE.oscExp (fun n ↦ m * k n) := by ext y; simp [mul_assoc]
      rw [h1, PeriodicPDE.pDeriv_smul j (a j * φ) he_sm.differentiable, Pi.smul_apply,
        smul_eq_mul, PeriodicPDE.pDeriv_oscExp]; ring
    change (2 : ℝ) * (PeriodicPDE.pDeriv j (fun y ↦ Complex.ofRealCLM (c y)) x *
        (a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) x)) +
      (c x : ℂ) * PeriodicPDE.pDeriv j
        (fun y ↦ a j * (φ * PeriodicPDE.oscExp (fun n ↦ m * k n) y)) x).re = _
    rw [hofR, hde]; congr 2; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ha, mul_zero, add_zero]

private theorem two_re_mul_two_re (z₁ z₂ : ℂ) :
    (2 * z₁.re) * (2 * z₂.re) = 2 * (z₁ * z₂).re + 2 * (z₁ * conj z₂).re := by
  have hC : ((z₁ + conj z₁) * (z₂ + conj z₂)).re = (2 * z₁.re) * (2 * z₂.re) := by
    simp only [Complex.add_conj, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
  have hexp : (z₁ + conj z₁) * (z₂ + conj z₂) =
      (z₁ * z₂ + conj (z₁ * z₂)) + (z₁ * conj z₂ + conj (z₁ * conj z₂)) := by
    simp only [map_mul, starRingEnd_self_apply]; ring
  rw [← hC, hexp, Complex.add_re, Complex.add_conj, Complex.add_conj]; simp

private theorem outerProd_wMainMode_eq_re (cfg : SubstepConfig) (μ lam : ℕ) (l l' : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) (i j : Fin 3) :
    outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l' x t) i j =
      (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
        ((beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) *
          (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t))).re +
      (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
        ((beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j)) *
          (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t)))).re := by
  simp only [outerProd_apply, wMainMode_apply, Complex.re_ofReal_mul]
  have hprod := two_re_mul_two_re
    (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t)
    (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l' x t)
  have h1 : (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t) *
      (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l' x t) =
      (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) *
        (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t) := by ring
  have h2 : (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t) *
      conj (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l' x t) =
      (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j)) *
        (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t)) := by
    rw [map_mul]; ring
  rw [h1, h2] at hprod
  linear_combination (bAmp cfg μ l x t * bAmp cfg μ l' x t) * hprod

private theorem chiMode_smul_wMainMode_eq_re (cfg : SubstepConfig) (μ lam : ℕ) (l l' : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) (j : Fin 3) :
    (chiMode cfg μ lam l' x t • wMainMode cfg μ lam l x t) j =
      (2 : ℝ) * (((betaAmp cfg μ l' x t * bAmp cfg μ l x t : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t))).re +
      (2 : ℝ) * (((betaAmp cfg μ l' x t * bAmp cfg μ l x t : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t)))).re := by
  simp only [PiLp.smul_apply, smul_eq_mul, chiMode_apply, wMainMode_apply, Complex.re_ofReal_mul]
  have hprod := two_re_mul_two_re
    (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t)
    (modeWave cfg.k μ lam l' x t)
  simp only [mul_assoc] at hprod ⊢
  linear_combination (betaAmp cfg μ l' x t * bAmp cfg μ l x t) * hprod

private theorem bAmp_mul_eq_zero_of_same_color (cfg : SubstepConfig) (μ : ℕ)
    {l l' : Fin 3 → ℤ} (hne : l ≠ l') (hcol : latticeColor l = latticeColor l')
    (x : PeriodicPDE.Torus3) (t : ℝ) : bAmp cfg μ l x t * bAmp cfg μ l' x t = 0 := by
  by_contra h0; rw [bAmp_apply, bAmp_apply] at h0
  exact latticeColor_ne_of_overlap hne (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
    (left_ne_zero_of_mul (right_ne_zero_of_mul h0)) hcol

private theorem betaAmp_mul_bAmp_eq_zero_of_same_color (cfg : SubstepConfig) (μ : ℕ)
    {l l' : Fin 3 → ℤ} (hne : l ≠ l') (hcol : latticeColor l = latticeColor l')
    (x : PeriodicPDE.Torus3) (t : ℝ) : betaAmp cfg μ l' x t * bAmp cfg μ l x t = 0 := by
  by_contra h0; rw [betaAmp_apply, bAmp_apply] at h0
  exact latticeColor_ne_of_overlap hne (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
    (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) hcol

private theorem sum_pDeriv_osc_decomp (S : Finset (Fin 3 → ℤ))
    {F : Fin 3 → PeriodicPDE.Torus3 → ℝ}
    {D : (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ}
    {P₁ P₂ : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ}
    (hD : ∀ l j, PeriodicPDE.IsPeriodicSmooth (D l j))
    (hP₁ : ∀ l l' j, PeriodicPDE.IsPeriodicSmooth (P₁ l l' j))
    (hP₂ : ∀ l l' j, PeriodicPDE.IsPeriodicSmooth (P₂ l l' j))
    (hF : ∀ j, F j = (fun y ↦ ∑ l ∈ S, D l j y) +
      fun y ↦ ∑ l ∈ S, ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
        (P₁ l l' j y + P₂ l l' j y)) (x : PeriodicPDE.Torus3) :
    ∑ j : Fin 3, PeriodicPDE.pDeriv j (F j) x =
      (∑ l ∈ S, ∑ j : Fin 3, PeriodicPDE.pDeriv j (D l j) x) +
      ∑ l ∈ S, ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
        ((∑ j : Fin 3, PeriodicPDE.pDeriv j (P₁ l l' j) x) +
         ∑ j : Fin 3, PeriodicPDE.pDeriv j (P₂ l l' j) x) := by
  classical
  have hP_sm : ∀ l l' j, PeriodicPDE.IsPeriodicSmooth (fun y ↦ P₁ l l' j y + P₂ l l' j y) :=
    fun l l' j ↦ (hP₁ l l' j).add (hP₂ l l' j)
  have hinner_sm : ∀ l j, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l), (P₁ l l' j y + P₂ l l' j y)) :=
    fun l j ↦ isPeriodicSmooth_finset_sum _ fun l' _ ↦ hP_sm l l' j
  have hstep : ∀ j : Fin 3, PeriodicPDE.pDeriv j (F j) x =
      (∑ l ∈ S, PeriodicPDE.pDeriv j (D l j) x) +
      ∑ l ∈ S, ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
        (PeriodicPDE.pDeriv j (P₁ l l' j) x + PeriodicPDE.pDeriv j (P₂ l l' j) x) := fun j ↦ by
    rw [hF j, PeriodicPDE.pDeriv_add j
        (isPeriodicSmooth_finset_sum S fun l _ ↦ hD l j).differentiable
        (isPeriodicSmooth_finset_sum S fun l _ ↦ hinner_sm l j).differentiable, Pi.add_apply,
      pDeriv_finset_sum S j (fun l _ ↦ (hD l j).differentiable) x,
      pDeriv_finset_sum S j (fun l _ ↦ (hinner_sm l j).differentiable) x]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [pDeriv_finset_sum _ j (fun l' _ ↦ (hP_sm l l' j).differentiable) x]
    exact Finset.sum_congr rfl fun l' _ ↦
      congrFun (PeriodicPDE.pDeriv_add j (hP₁ l l' j).differentiable (hP₂ l l' j).differentiable) x
  simp_rw [hstep]; rw [Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l' _ ↦ Finset.sum_add_distrib

/-- Exact divergence of the oscillatory stress `oscMat = M_n`: all `λ`-proportional phase
derivatives cancel via `k · B_k = 0`, and all remaining off-diagonal pairs have distinct colors. -/
theorem pMatDiv_oscMat_eq (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    PeriodicPDE.pMatDiv (fun y ↦ oscMat cfg μ lam y t) x i =
      (∑ l ∈ activeBox cfg μ,
        (2 : ℝ) * (((∑ j : Fin 3,
          ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ (bAmp cfg μ l y t) ^ 2) x : ℝ) : ℂ) *
            beltramiVec cfg.k cfg.A j) *
          beltramiVec cfg.k cfg.A i) * modeWave cfg.k μ lam l x t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
          ((2 : ℝ) * (((∑ j : Fin 3,
            ((PeriodicPDE.pDeriv (F := ℝ) j
                (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) x : ℝ) : ℂ) *
              beltramiVec cfg.k cfg.A j) *
            beltramiVec cfg.k cfg.A i) *
            (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
          (2 : ℝ) * (((∑ j : Fin 3,
            ((PeriodicPDE.pDeriv (F := ℝ) j
                (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) x : ℝ) : ℂ) *
              conj (beltramiVec cfg.k cfg.A j)) *
            beltramiVec cfg.k cfg.A i) *
            (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re) := by
  classical
  have hdot : ∑ j : Fin 3, (cfg.k j : ℂ) * beltramiVec cfg.k cfg.A j = 0 := by
    simpa [dotProduct] using dot_beltramiVec_eq_zero cfg.hA_orth
  have hdot_conj : ∑ j : Fin 3, (cfg.k j : ℂ) * conj (beltramiVec cfg.k cfg.A j) = 0 := by
    simpa [map_sum, map_mul, map_intCast] using congrArg conj hdot
  have ha1 : ∑ j : Fin 3, (cfg.k j : ℂ) * (beltramiVec cfg.k cfg.A i *
      beltramiVec cfg.k cfg.A j) = 0 := by
    rw [show (∑ j : Fin 3, (cfg.k j : ℂ) * (beltramiVec cfg.k cfg.A i *
        beltramiVec cfg.k cfg.A j)) = beltramiVec cfg.k cfg.A i * ∑ j : Fin 3,
        (cfg.k j : ℂ) * beltramiVec cfg.k cfg.A j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hdot, mul_zero]
  have ha2 : ∑ j : Fin 3, (cfg.k j : ℂ) * (beltramiVec cfg.k cfg.A i *
      conj (beltramiVec cfg.k cfg.A j)) = 0 := by
    rw [show (∑ j : Fin 3, (cfg.k j : ℂ) * (beltramiVec cfg.k cfg.A i *
        conj (beltramiVec cfg.k cfg.A j))) = beltramiVec cfg.k cfg.A i * ∑ j : Fin 3,
        (cfg.k j : ℂ) * conj (beltramiVec cfg.k cfg.A j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hdot_conj, mul_zero]
  have hbb_sm : ∀ l l', PeriodicPDE.IsPeriodicSmooth
      (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) := fun l l' ↦
    ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht).mul
      ((isSpaceTimeSmooth_bAmp cfg μ l').isPeriodicSmooth ht)
  have hb2_sm : ∀ l, PeriodicPDE.IsPeriodicSmooth (fun y ↦ (bAmp cfg μ l y t) ^ 2) := fun l ↦ by
    simpa only [sq] using hbb_sm l l
  let D : (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ := fun l j y ↦
    (2 : ℝ) * ((((bAmp cfg μ l y t) ^ 2 : ℝ) : ℂ) *
      ((beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) *
        (timePhase cfg.k μ lam l t ^ 2 *
          PeriodicPDE.oscExp (fun n ↦ ((2 * (lam * freqMult l) : ℕ) : ℤ) * cfg.k n) y))).re
  let P₁ : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ := fun l l' j y ↦
    (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
      ((beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) *
        ((timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t) *
          PeriodicPDE.oscExp
            (fun n ↦ ((lam * (freqMult l + freqMult l') : ℕ) : ℤ) * cfg.k n) y))).re
  let P₂ : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ := fun l l' j y ↦
    (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
      ((beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j)) *
        ((timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t)) *
          PeriodicPDE.oscExp
            (fun n ↦ ((lam : ℤ) * ((freqMult l : ℤ) - (freqMult l' : ℤ))) * cfg.k n) y))).re
  have hfun : ∀ j : Fin 3, (fun y ↦ oscMat cfg μ lam y t i j) =
      (fun y ↦ ∑ l ∈ activeBox cfg μ, D l j y) +
      (fun y ↦ ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
          (P₁ l l' j y + P₂ l l' j y)) := fun j ↦ by
    ext y
    have hosc := congrArg (fun M : Mat3 ↦ M i j) (oscMat_eq_sum cfg μ lam y ht)
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, complexOuterProd_apply, smul_eq_mul] at hosc ⊢
    rw [hosc]; congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [D, ← modeWave_sq_eq, Complex.re_ofReal_mul]
      rw [show (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) *
          modeWave cfg.k μ lam l y t ^ 2 =
          modeWave cfg.k μ lam l y t ^ 2 *
            (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) by ring]; ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine (Finset.sum_subset
          (s₁ := (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l))
          (fun l' hl' ↦ ?_) (fun l' hl' hnot ↦ ?_)).symm.trans ?_
      · rw [Finset.mem_filter] at hl'
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hl'.2 (congrArg latticeColor heq), hl'.1⟩
      · rw [Finset.mem_erase] at hl'
        have hcol : latticeColor l' = latticeColor l := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hl'.2, hne⟩)
        rw [outerProd_wMainMode_eq_re,
          bAmp_mul_eq_zero_of_same_color cfg μ hl'.1.symm hcol.symm y t]; simp
      · refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [outerProd_wMainMode_eq_re]
        simp only [P₁, P₂, ← modeWave_mul_modeWave_eq, ← modeWave_mul_conj_modeWave_eq]
  rw [PeriodicPDE.pMatDiv_apply, sum_pDeriv_osc_decomp (activeBox cfg μ)
    (fun l j ↦ isPeriodicSmooth_two_re_osc (hb2_sm l) _ _ _)
    (fun l l' j ↦ isPeriodicSmooth_two_re_osc (hbb_sm l l') _ _ _)
    (fun l l' j ↦ isPeriodicSmooth_two_re_osc (hbb_sm l l') _ _ _) hfun x]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sum_pDeriv_osc_elim (hb2_sm l) _ ha1 ((2 * (lam * freqMult l) : ℕ) : ℤ) _ x,
      ← modeWave_sq_eq]
    congr 2; congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [sum_pDeriv_osc_elim (hbb_sm l l') _ ha1 ((lam * (freqMult l + freqMult l') : ℕ) : ℤ) _ x,
      sum_pDeriv_osc_elim (hbb_sm l l') _ ha2 ((lam : ℤ) * ((freqMult l : ℤ) - (freqMult l' : ℤ)))
        _ x,
      ← modeWave_mul_modeWave_eq, ← modeWave_mul_conj_modeWave_eq]
    congr 1
    · congr 2; congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · congr 2; congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact divergence of the oscillatory temperature flux `oscFlux = K_n`: all `λ`-proportional
phase derivatives cancel via `k · B_k = 0`, and all remaining off-diagonal pairs have distinct
colors. -/
theorem pDiv_oscFlux_eq (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDiv (fun y ↦ oscFlux cfg μ lam y t) x =
      (∑ l ∈ activeBox cfg μ,
        (2 : ℝ) * ((∑ j : Fin 3,
          ((PeriodicPDE.pDeriv (F := ℝ) j
              (fun y ↦ betaAmp cfg μ l y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
            beltramiVec cfg.k cfg.A j) * modeWave cfg.k μ lam l x t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
          ((2 : ℝ) * ((∑ j : Fin 3,
            ((PeriodicPDE.pDeriv (F := ℝ) j
                (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
              beltramiVec cfg.k cfg.A j) *
            (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
          (2 : ℝ) * ((∑ j : Fin 3,
            ((PeriodicPDE.pDeriv (F := ℝ) j
                (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
              beltramiVec cfg.k cfg.A j) *
            (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re) := by
  classical
  have hdot : ∑ j : Fin 3, (cfg.k j : ℂ) * beltramiVec cfg.k cfg.A j = 0 := by
    simpa [dotProduct] using dot_beltramiVec_eq_zero cfg.hA_orth
  have hβb_sm : ∀ l l', PeriodicPDE.IsPeriodicSmooth
      (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) := fun l l' ↦
    ((isSpaceTimeSmooth_betaAmp cfg μ l').isPeriodicSmooth ht).mul
      ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht)
  let D : (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ := fun l j y ↦
    (2 : ℝ) * (((betaAmp cfg μ l y t * bAmp cfg μ l y t : ℝ) : ℂ) *
      (beltramiVec cfg.k cfg.A j * (timePhase cfg.k μ lam l t ^ 2 *
        PeriodicPDE.oscExp (fun n ↦ ((2 * (lam * freqMult l) : ℕ) : ℤ) * cfg.k n) y))).re
  let P₁ : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ := fun l l' j y ↦
    (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
      (beltramiVec cfg.k cfg.A j *
        ((timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t) *
          PeriodicPDE.oscExp
            (fun n ↦ ((lam * (freqMult l + freqMult l') : ℕ) : ℤ) * cfg.k n) y))).re
  let P₂ : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Fin 3 → PeriodicPDE.Torus3 → ℝ := fun l l' j y ↦
    (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
      (beltramiVec cfg.k cfg.A j *
        ((timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t)) *
          PeriodicPDE.oscExp
            (fun n ↦ ((lam : ℤ) * ((freqMult l : ℤ) - (freqMult l' : ℤ))) * cfg.k n) y))).re
  have hfun : ∀ j : Fin 3, (fun y ↦ oscFlux cfg μ lam y t j) =
      (fun y ↦ ∑ l ∈ activeBox cfg μ, D l j y) +
      (fun y ↦ ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
          (P₁ l l' j y + P₂ l l' j y)) := fun j ↦ by
    ext y
    have hosc := congrArg (fun v : Vec3 ↦ v j) (oscFlux_eq_sum cfg μ lam y ht)
    simp only [Pi.add_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul] at hosc ⊢
    rw [hosc]; congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [D, ← modeWave_sq_eq, Complex.re_ofReal_mul]; ring
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine (Finset.sum_subset
          (s₁ := (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l))
          (fun l' hl' ↦ ?_) (fun l' hl' hnot ↦ ?_)).symm.trans ?_
      · rw [Finset.mem_filter] at hl'
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hl'.2 (congrArg latticeColor heq), hl'.1⟩
      · rw [Finset.mem_erase] at hl'
        have hcol : latticeColor l' = latticeColor l := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hl'.2, hne⟩)
        have hre := chiMode_smul_wMainMode_eq_re cfg μ lam l l' y t j
        simp only [PiLp.smul_apply, smul_eq_mul] at hre
        rw [hre, betaAmp_mul_bAmp_eq_zero_of_same_color cfg μ hl'.1.symm hcol.symm y t]; simp
      · refine Finset.sum_congr rfl fun l' _ ↦ ?_
        have hre := chiMode_smul_wMainMode_eq_re cfg μ lam l l' y t j
        simp only [PiLp.smul_apply, smul_eq_mul] at hre
        rw [hre]; simp only [P₁, P₂, ← modeWave_mul_modeWave_eq, ← modeWave_mul_conj_modeWave_eq]
  rw [PeriodicPDE.pDiv_apply, sum_pDeriv_osc_decomp (activeBox cfg μ)
    (fun l j ↦ isPeriodicSmooth_two_re_osc (hβb_sm l l) _ _ _)
    (fun l l' j ↦ isPeriodicSmooth_two_re_osc (hβb_sm l l') _ _ _)
    (fun l l' j ↦ isPeriodicSmooth_two_re_osc (hβb_sm l l') _ _ _) hfun x]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sum_pDeriv_osc_elim (hβb_sm l l) _ hdot ((2 * (lam * freqMult l) : ℕ) : ℤ) _ x,
      ← modeWave_sq_eq]
  · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [sum_pDeriv_osc_elim (hβb_sm l l') _ hdot ((lam * (freqMult l + freqMult l') : ℕ) : ℤ) _ x,
      sum_pDeriv_osc_elim (hβb_sm l l') _ hdot ((lam : ℤ) * ((freqMult l : ℤ) - (freqMult l' : ℤ)))
        _ x,
      ← modeWave_mul_modeWave_eq, ← modeWave_mul_conj_modeWave_eq]

/-! ### Part 2: Color-Grouping Derivative Seminorm Lemmas -/

private theorem eq_of_latticeColor_eq_of_norm_lt_two {l₁ l₂ : Fin 3 → ℤ}
    (hcol : latticeColor l₁ = latticeColor l₂)
    (hdist : ‖intVecToReal l₁ - intVecToReal l₂‖ < 2) : l₁ = l₂ := by
  have hval := (latticeColor_val l₁).symm.trans
    ((congrArg Fin.val hcol).trans (latticeColor_val l₂))
  have hlt : ∀ z : ℤ, (z % 2).toNat < 2 := fun z ↦ by
    have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 2); omega
  have h0 := hlt (l₁ 0); have h0' := hlt (l₂ 0)
  have h1 := hlt (l₁ 1); have h1' := hlt (l₂ 1)
  have h2 := hlt (l₁ 2); have h2' := hlt (l₂ 2)
  have hmod : ∀ j : Fin 3, (l₁ j % 2).toNat = (l₂ j % 2).toNat := fun j ↦ by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  funext j
  have hle : |(l₁ j : ℝ) - (l₂ j : ℝ)| ≤ ‖intVecToReal l₁ - intVecToReal l₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intVecToReal l₁ - intVecToReal l₂) j
  have hjZ : |l₁ j - l₂ j| < 2 :=
    (Int.cast_lt (R := ℝ)).mp (by simpa [Int.cast_abs, Int.cast_sub] using hle.trans_lt hdist)
  have ha := Int.emod_nonneg (l₁ j) (by decide : (2 : ℤ) ≠ 0)
  have hb := Int.emod_nonneg (l₂ j) (by decide : (2 : ℤ) ≠ 0)
  have hmZ : l₁ j % 2 = l₂ j % 2 := by
    have hZ := congrArg (fun n : ℕ ↦ (n : ℤ)) (hmod j)
    rwa [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb] at hZ
  have habs := abs_le.mp (by omega : |l₁ j - l₂ j| ≤ 1)
  omega

private theorem nhds_scaled_v_ball {v : PeriodicPDE.Torus3 → Vec3} (hv : Continuous v)
    (μ : ℕ) (x₀ : Vec3) :
    {y : Vec3 | ‖(μ : ℝ) • v (PeriodicPDE.toTorus 3 y) -
      (μ : ℝ) • v (PeriodicPDE.toTorus 3 x₀)‖ < 1 / 20} ∈ 𝓝 x₀ := by
  have hcont : Continuous (fun y : Vec3 ↦ (μ : ℝ) • v (PeriodicPDE.toTorus 3 y)) :=
    (hv.comp (PeriodicPDE.continuous_toTorus 3)).const_smul (μ : ℝ)
  simpa [Metric.ball, dist_eq_norm] using hcont.continuousAt.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20)))

private theorem one_le_dist_of_same_color_ne {w₀ : Vec3} {l l₀ : Fin 3 → ℤ}
    (hne : l ≠ l₀) (hcol : latticeColor l = latticeColor l₀) (hlt₀ : ‖w₀ - intVecToReal l₀‖ < 1) :
    1 ≤ ‖w₀ - intVecToReal l‖ := by
  by_contra hlt; push Not at hlt
  have hdist : ‖intVecToReal l - intVecToReal l₀‖ < 2 := by
    rw [show intVecToReal l - intVecToReal l₀ = (w₀ - intVecToReal l₀) - (w₀ - intVecToReal l)
      by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  exact hne (eq_of_latticeColor_eq_of_norm_lt_two hcol hdist)

private theorem not_supp_of_dist_ge_one {w w₀ : Vec3} {l : Fin 3 → ℤ}
    (hge : 1 ≤ ‖w₀ - intVecToReal l‖) (hy : ‖w - w₀‖ < 1 / 20) :
    ¬(‖w - intVecToReal l‖ ≤ 19 / 20) := fun hs ↦ by
  have htri := norm_sub_le (w - intVecToReal l) (w - w₀)
  rw [show (w - intVecToReal l) - (w - w₀) = w₀ - intVecToReal l by abel] at htri
  linarith

theorem derivSeminorm_finset_sum_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (t : Finset ι) {g : ι → PeriodicPDE.Torus3 → E}
    (hg : ∀ i ∈ t, ContDiff ℝ r (PeriodicPDE.lift (g i))) :
    PeriodicPDE.derivSeminorm r (fun x ↦ ∑ i ∈ t, g i x) ≤
      ∑ i ∈ t, PeriodicPDE.derivSeminorm r (g i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h0 : PeriodicPDE.derivSeminorm r (fun _ : PeriodicPDE.Torus3 ↦ (0 : E)) ≤ 0 :=
      (PeriodicPDE.derivSeminorm_le_iff
        ((PeriodicPDE.IsPeriodicSmooth.const (0 : E)).contDiff r)).mpr fun x ↦ by
        have hl : PeriodicPDE.lift (fun _ : PeriodicPDE.Torus3 ↦ (0 : E)) = (0 : Vec3 → E) := by
          ext y; simp [PeriodicPDE.lift_apply]
        rw [hl, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    simpa using h0
  | @insert a s ha ih =>
    have hs' : ContDiff ℝ r (PeriodicPDE.lift fun x ↦ ∑ i ∈ s, g i x) := by
      rw [lift_finset_sum]; exact ContDiff.sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    linarith [PeriodicPDE.derivSeminorm_add_le (hg a (Finset.mem_insert_self a s)) hs',
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Exact `C^r` derivative seminorm bound for a single-color lattice sum of disjointly supported
periodic fields. -/
theorem derivSeminorm_colorGroup_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (S : Finset (Fin 3 → ℤ)) {v : PeriodicPDE.Torus3 → Vec3} (hv : Continuous v)
    (μ : ℕ) (c : Fin 8) {f : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → E}
    (hf : ∀ l ∈ S, ContDiff ℝ r (PeriodicPDE.lift (f l)))
    (hsupp : ∀ l ∈ S, ∀ x : PeriodicPDE.Torus3,
      f l x ≠ 0 → ‖(μ : ℝ) • v x - intVecToReal l‖ ≤ 19 / 20)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ S, latticeColor l = c → PeriodicPDE.derivSeminorm r (f l) ≤ M) :
    PeriodicPDE.derivSeminorm r
        (fun x ↦ ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), f l x) ≤ M := by
  classical
  set Sc := S.filter (fun l ↦ latticeColor l = c)
  have hsum_cd : ContDiff ℝ r (PeriodicPDE.lift fun x ↦ ∑ l ∈ Sc, f l x) := by
    rw [lift_finset_sum]; exact ContDiff.sum fun l hl ↦ hf l (Finset.mem_filter.mp hl).1
  refine (PeriodicPDE.derivSeminorm_le_iff hsum_cd).mpr fun x₀ ↦ ?_
  set w₀ : Vec3 := (μ : ℝ) • v (PeriodicPDE.toTorus 3 x₀)
  have hvanish : ∀ l ∈ Sc, 1 ≤ ‖w₀ - intVecToReal l‖ →
      ∀ y : Vec3, ‖(μ : ℝ) • v (PeriodicPDE.toTorus 3 y) - w₀‖ < 1 / 20 →
        f l (PeriodicPDE.toTorus 3 y) = 0 := fun l hl hge y hy ↦ by
    by_contra hne
    exact not_supp_of_dist_ge_one hge hy (hsupp l (Finset.mem_filter.mp hl).1 _ hne)
  by_cases hex : ∃ l₀ ∈ Sc, ‖w₀ - intVecToReal l₀‖ < 1
  · obtain ⟨l₀, hl₀, hlt₀⟩ := hex
    have hev : PeriodicPDE.lift (fun x ↦ ∑ l ∈ Sc, f l x) =ᶠ[𝓝 x₀] PeriodicPDE.lift (f l₀) :=
      Filter.eventually_of_mem (nhds_scaled_v_ball hv μ x₀) fun y hy ↦ by
        simp only [PeriodicPDE.lift_apply]
        exact Finset.sum_eq_single l₀
          (fun l hl hne ↦ hvanish l hl (one_le_dist_of_same_color_ne hne
            ((Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hl₀).2.symm) hlt₀) y hy)
          (fun hnot ↦ (hnot hl₀).elim)
    rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
    exact (PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm
      (hf l₀ (Finset.mem_filter.mp hl₀).1) x₀).trans
      (hM l₀ (Finset.mem_filter.mp hl₀).1 (Finset.mem_filter.mp hl₀).2)
  · push Not at hex
    have hev : PeriodicPDE.lift (fun x ↦ ∑ l ∈ Sc, f l x) =ᶠ[𝓝 x₀] (0 : Vec3 → E) :=
      Filter.eventually_of_mem (nhds_scaled_v_ball hv μ x₀) fun y hy ↦ by
        simp only [PeriodicPDE.lift_apply, Pi.zero_apply]
        exact Finset.sum_eq_zero fun l hl ↦ hvanish l hl (hex l hl) y hy
    rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hM0

/-- Summing over all 8 colors bounds the `C^r` derivative seminorm of a locally supported lattice
sum by `8 * M`, independent of `S.card`. -/
theorem derivSeminorm_latticeSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (S : Finset (Fin 3 → ℤ)) {v : PeriodicPDE.Torus3 → Vec3} (hv : Continuous v)
    (μ : ℕ) {f : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → E}
    (hf : ∀ l ∈ S, ContDiff ℝ r (PeriodicPDE.lift (f l)))
    (hsupp : ∀ l ∈ S, ∀ x : PeriodicPDE.Torus3,
      f l x ≠ 0 → ‖(μ : ℝ) • v x - intVecToReal l‖ ≤ 19 / 20)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ S, PeriodicPDE.derivSeminorm r (f l) ≤ M) :
    PeriodicPDE.derivSeminorm r (fun x ↦ ∑ l ∈ S, f l x) ≤ 8 * M := by
  classical
  have hpart : (fun x ↦ ∑ l ∈ S, f l x) =
      fun x ↦ ∑ c : Fin 8, ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), f l x := by
    ext x
    exact (Finset.sum_fiberwise_of_maps_to (fun l _ ↦ Finset.mem_univ (latticeColor l))
      (fun l ↦ f l x)).symm
  rw [hpart]
  calc PeriodicPDE.derivSeminorm r
        (fun x ↦ ∑ c : Fin 8, ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), f l x)
      ≤ ∑ c : Fin 8, PeriodicPDE.derivSeminorm r
          (fun x ↦ ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), f l x) :=
        derivSeminorm_finset_sum_le r Finset.univ fun c _ ↦ by
          rw [lift_finset_sum]; exact ContDiff.sum fun l hl ↦ hf l (Finset.mem_filter.mp hl).1
    _ ≤ ∑ _c : Fin 8, M := Finset.sum_le_sum fun c _ ↦
        derivSeminorm_colorGroup_le r S hv μ c hf hsupp hM0 (fun l hl _ ↦ hM l hl)
    _ = 8 * M := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact `C^r` derivative seminorm bound for a fixed color-pair `(c₁, c₂)` double lattice sum
of disjointly supported interactions. -/
theorem derivSeminorm_colorPairGroup_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (S : Finset (Fin 3 → ℤ)) {v : PeriodicPDE.Torus3 → Vec3} (hv : Continuous v)
    (μ : ℕ) (c₁ c₂ : Fin 8) {g : (Fin 3 → ℤ) → (Fin 3 → ℤ) → PeriodicPDE.Torus3 → E}
    (hg : ∀ l ∈ S, ∀ l' ∈ S, ContDiff ℝ r (PeriodicPDE.lift (g l l')))
    (hsupp : ∀ l ∈ S, ∀ l' ∈ S, ∀ x : PeriodicPDE.Torus3,
      g l l' x ≠ 0 →
        ‖(μ : ℝ) • v x - intVecToReal l‖ ≤ 19 / 20 ∧
        ‖(μ : ℝ) • v x - intVecToReal l'‖ ≤ 19 / 20)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ S, ∀ l' ∈ S, latticeColor l = c₁ → latticeColor l' = c₂ →
      PeriodicPDE.derivSeminorm r (g l l') ≤ M) :
    PeriodicPDE.derivSeminorm r (fun x ↦
        ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
          ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), g l l' x) ≤ M := by
  classical
  set S₁ := S.filter (fun l ↦ latticeColor l = c₁)
  set S₂ := S.filter (fun l' ↦ latticeColor l' = c₂)
  have hsum_cd : ContDiff ℝ r (PeriodicPDE.lift fun x ↦ ∑ l ∈ S₁, ∑ l' ∈ S₂, g l l' x) := by
    rw [lift_finset_sum]
    exact ContDiff.sum fun l hl ↦ by
      rw [lift_finset_sum]
      exact ContDiff.sum fun l' hl' ↦
        hg l (Finset.mem_filter.mp hl).1 l' (Finset.mem_filter.mp hl').1
  refine (PeriodicPDE.derivSeminorm_le_iff hsum_cd).mpr fun x₀ ↦ ?_
  set w₀ : Vec3 := (μ : ℝ) • v (PeriodicPDE.toTorus 3 x₀)
  have hvanish : ∀ l ∈ S₁, ∀ l' ∈ S₂,
      (1 ≤ ‖w₀ - intVecToReal l‖ ∨ 1 ≤ ‖w₀ - intVecToReal l'‖) →
      ∀ y : Vec3, ‖(μ : ℝ) • v (PeriodicPDE.toTorus 3 y) - w₀‖ < 1 / 20 →
        g l l' (PeriodicPDE.toTorus 3 y) = 0 := fun l hl l' hl' hor y hy ↦ by
    by_contra hne
    have hs := hsupp l (Finset.mem_filter.mp hl).1 l' (Finset.mem_filter.mp hl').1 _ hne
    exact hor.elim (fun hge ↦ not_supp_of_dist_ge_one hge hy hs.1)
      (fun hge ↦ not_supp_of_dist_ge_one hge hy hs.2)
  by_cases hex : (∃ l₁ ∈ S₁, ‖w₀ - intVecToReal l₁‖ < 1) ∧
      (∃ l₂ ∈ S₂, ‖w₀ - intVecToReal l₂‖ < 1)
  · obtain ⟨⟨l₁, hl₁, hlt₁⟩, ⟨l₂, hl₂, hlt₂⟩⟩ := hex
    have hev : PeriodicPDE.lift (fun x ↦ ∑ l ∈ S₁, ∑ l' ∈ S₂, g l l' x) =ᶠ[𝓝 x₀]
        PeriodicPDE.lift (g l₁ l₂) :=
      Filter.eventually_of_mem (nhds_scaled_v_ball hv μ x₀) fun y hy ↦ by
        simp only [PeriodicPDE.lift_apply]
        refine (Finset.sum_eq_single l₁ (fun l hl hne ↦ Finset.sum_eq_zero fun l' hl' ↦
            hvanish l hl l' hl' (Or.inl (one_le_dist_of_same_color_ne hne
              ((Finset.mem_filter.mp hl).2.trans (Finset.mem_filter.mp hl₁).2.symm) hlt₁)) y hy)
            (fun hnot ↦ (hnot hl₁).elim)).trans ?_
        exact Finset.sum_eq_single l₂ (fun l' hl' hne ↦ hvanish l₁ hl₁ l' hl' (Or.inr
            (one_le_dist_of_same_color_ne hne
              ((Finset.mem_filter.mp hl').2.trans (Finset.mem_filter.mp hl₂).2.symm) hlt₂)) y hy)
          (fun hnot ↦ (hnot hl₂).elim)
    rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds]
    exact (PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm
      (hg l₁ (Finset.mem_filter.mp hl₁).1 l₂ (Finset.mem_filter.mp hl₂).1) x₀).trans
      (hM l₁ (Finset.mem_filter.mp hl₁).1 l₂ (Finset.mem_filter.mp hl₂).1
        (Finset.mem_filter.mp hl₁).2 (Finset.mem_filter.mp hl₂).2)
  · have hev : PeriodicPDE.lift (fun x ↦ ∑ l ∈ S₁, ∑ l' ∈ S₂, g l l' x) =ᶠ[𝓝 x₀]
        (0 : Vec3 → E) :=
      Filter.eventually_of_mem (nhds_scaled_v_ball hv μ x₀) fun y hy ↦ by
        simp only [PeriodicPDE.lift_apply, Pi.zero_apply]
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun l' hl' ↦
          hvanish l hl l' hl' ?_ y hy
        by_contra hboth; push Not at hboth; exact hex ⟨⟨l, hl, hboth.1⟩, ⟨l', hl', hboth.2⟩⟩
    rw [(hev.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact hM0

/-- Space-time version of `derivSeminorm_colorGroup_le`. -/
theorem stDerivSeminorm_colorGroup_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (S : Finset (Fin 3 → ℤ)) {v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) (μ : ℕ) (c : Fin 8)
    {F : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℝ → E}
    (hF : ∀ l ∈ S, IsSpaceTimeSmooth (F l))
    (hsupp : ∀ l ∈ S, ∀ x : PeriodicPDE.Torus3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F l x t ≠ 0 → ‖(μ : ℝ) • v x t - intVecToReal l‖ ≤ 19 / 20)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ S, latticeColor l = c → stDerivSeminorm r (F l) ≤ M) :
    stDerivSeminorm r
        (fun x t ↦ ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), F l x t) ≤ M := by
  classical
  have hsm : IsSpaceTimeSmooth (fun x t ↦
      ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), F l x t) :=
    isSpaceTimeSmooth_sum _ fun l hl ↦ hF l (Finset.mem_filter.mp hl).1
  refine (stDerivSeminorm_le_iff r hsm).mpr fun t ht ↦
    derivSeminorm_colorGroup_le r S (hv.isPeriodicSmooth ht).continuous μ c
      (fun l hl ↦ ((hF l hl).isPeriodicSmooth ht).contDiff r)
      (fun l hl x hne ↦ hsupp l hl x t ht hne) hM0
      (fun l hl hc ↦ (derivSeminorm_le_stDerivSeminorm r (hF l hl) ht).trans (hM l hl hc))

/-- Space-time version of `derivSeminorm_latticeSum_le`. -/
theorem stDerivSeminorm_latticeSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (S : Finset (Fin 3 → ℤ)) {v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) (μ : ℕ)
    {F : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℝ → E}
    (hF : ∀ l ∈ S, IsSpaceTimeSmooth (F l))
    (hsupp : ∀ l ∈ S, ∀ x : PeriodicPDE.Torus3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F l x t ≠ 0 → ‖(μ : ℝ) • v x t - intVecToReal l‖ ≤ 19 / 20)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ S, stDerivSeminorm r (F l) ≤ M) :
    stDerivSeminorm r (fun x t ↦ ∑ l ∈ S, F l x t) ≤ 8 * M :=
  (stDerivSeminorm_le_iff r (isSpaceTimeSmooth_sum S hF)).mpr fun t ht ↦
    derivSeminorm_latticeSum_le r S (hv.isPeriodicSmooth ht).continuous μ
      (fun l hl ↦ ((hF l hl).isPeriodicSmooth ht).contDiff r)
      (fun l hl x hne ↦ hsupp l hl x t ht hne) hM0
      (fun l hl ↦ (derivSeminorm_le_stDerivSeminorm r (hF l hl) ht).trans (hM l hl))

/-- Space-time version of `derivSeminorm_colorPairGroup_le`. -/
theorem stDerivSeminorm_colorPairGroup_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (S : Finset (Fin 3 → ℤ)) {v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) (μ : ℕ) (c₁ c₂ : Fin 8)
    {G : (Fin 3 → ℤ) → (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℝ → E}
    (hG : ∀ l ∈ S, ∀ l' ∈ S, IsSpaceTimeSmooth (G l l'))
    (hsupp : ∀ l ∈ S, ∀ l' ∈ S, ∀ x : PeriodicPDE.Torus3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G l l' x t ≠ 0 →
        ‖(μ : ℝ) • v x t - intVecToReal l‖ ≤ 19 / 20 ∧
        ‖(μ : ℝ) • v x t - intVecToReal l'‖ ≤ 19 / 20)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l ∈ S, ∀ l' ∈ S, latticeColor l = c₁ → latticeColor l' = c₂ →
      stDerivSeminorm r (G l l') ≤ M) :
    stDerivSeminorm r (fun x t ↦
        ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
          ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), G l l' x t) ≤ M := by
  classical
  have hsm : IsSpaceTimeSmooth (fun x t ↦
      ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
        ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), G l l' x t) :=
    isSpaceTimeSmooth_sum _ fun l hl ↦ isSpaceTimeSmooth_sum _ fun l' hl' ↦
      hG l (Finset.mem_filter.mp hl).1 l' (Finset.mem_filter.mp hl').1
  refine (stDerivSeminorm_le_iff r hsm).mpr fun t ht ↦
    derivSeminorm_colorPairGroup_le r S (hv.isPeriodicSmooth ht).continuous μ c₁ c₂
      (fun l hl l' hl' ↦ ((hG l hl l' hl').isPeriodicSmooth ht).contDiff r)
      (fun l hl l' hl' x hne ↦ hsupp l hl l' hl' x t ht hne) hM0
      (fun l hl l' hl' hc₁ hc₂ ↦
        (derivSeminorm_le_stDerivSeminorm r (hG l hl l' hl') ht).trans (hM l hl l' hl' hc₁ hc₂))

end Papers.arxiv_1511_03448
