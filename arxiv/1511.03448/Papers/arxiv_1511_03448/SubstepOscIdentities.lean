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

public import Papers.arxiv_1511_03448.SubstepConstruction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Single-Direction Substep: Oscillatory Divergence and Transport Identities

This module proves the oscillatory divergence and transport identities for a single-direction
convex integration substep (`oscMat`, `oscFlux`, `transportVec`, `transportScalar`) with complete
cancellation of high-frequency `λ`-factors using `dot_beltramiVec_eq_zero` and
`transport_modeWave_eq_zero`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Topology

/-! ### Part 5: Oscillatory Divergence and Transport Identities (Zero `λ`-Loss) -/

private theorem isPeriodicSmooth_mat3_entry {M : PeriodicPDE.Torus3 → Mat3}
    (hM : PeriodicPDE.IsPeriodicSmooth M) (i j : Fin 3) :
    PeriodicPDE.IsPeriodicSmooth (fun x ↦ M x i j) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff] at hM ⊢
  have h : PeriodicPDE.lift (fun x ↦ M x i j) = fun y ↦ PeriodicPDE.lift M y i j := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [h]
  exact contDiff_pi.mp (contDiff_pi.mp hM i) j

private theorem isPeriodicSmooth_vec3_coord {u : PeriodicPDE.Torus3 → Vec3}
    (hu : PeriodicPDE.IsPeriodicSmooth u) (i : Fin 3) :
    PeriodicPDE.IsPeriodicSmooth (fun x ↦ u x i) :=
  hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff

private theorem isPeriodicSmooth_mul_real {f g : PeriodicPDE.Torus3 → ℝ}
    (hf : PeriodicPDE.IsPeriodicSmooth f) (hg : PeriodicPDE.IsPeriodicSmooth g) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ f y * g y) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff] at hf hg ⊢
  have h : PeriodicPDE.lift (fun y ↦ f y * g y) =
      fun y ↦ PeriodicPDE.lift f y * PeriodicPDE.lift g y := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [h]
  exact hf.mul hg

private theorem isPeriodicSmooth_mul_complex {f g : PeriodicPDE.Torus3 → ℂ}
    (hf : PeriodicPDE.IsPeriodicSmooth f) (hg : PeriodicPDE.IsPeriodicSmooth g) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ f y * g y) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff] at hf hg ⊢
  have h : PeriodicPDE.lift (fun y ↦ f y * g y) =
      fun y ↦ PeriodicPDE.lift f y * PeriodicPDE.lift g y := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [h]
  exact hf.mul hg

private theorem isSpaceTimeSmooth_outerProd_local {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ outerProd (u x t) (v x t)) := by
  rw [isSpaceTimeSmooth_iff]
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  simpa [outerProd_apply] using ((isSpaceTimeSmooth_iff _).mp
    (hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff)).mul
    ((isSpaceTimeSmooth_iff _).mp
      (hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff))

private theorem pMatDiv_const (M : Mat3) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun _ : PeriodicPDE.Torus3 ↦ M) x = 0 := by
  ext i
  simp only [PeriodicPDE.pMatDiv_apply, PiLp.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ congrFun (PeriodicPDE.pDeriv_const j (M i j)) x

private theorem pMatDiv_add {A B : PeriodicPDE.Torus3 → Mat3}
    (hA : PeriodicPDE.IsPeriodicSmooth A) (hB : PeriodicPDE.IsPeriodicSmooth B)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun y ↦ A y + B y) x =
      PeriodicPDE.pMatDiv A x + PeriodicPDE.pMatDiv B x := by
  ext i
  simp only [PeriodicPDE.pMatDiv_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ (A y + B y) i j) = (fun y ↦ A y i j) + (fun y ↦ B y i j) := rfl
  rw [hfun, PeriodicPDE.pDeriv_add j (isPeriodicSmooth_mat3_entry hA i j).differentiable
    (isPeriodicSmooth_mat3_entry hB i j).differentiable]; rfl

private theorem pDiv_add {u v : PeriodicPDE.Torus3 → Vec3}
    (hu : PeriodicPDE.IsPeriodicSmooth u) (hv : PeriodicPDE.IsPeriodicSmooth v)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ u y + v y) x = PeriodicPDE.pDiv u x + PeriodicPDE.pDiv v x := by
  simp only [PeriodicPDE.pDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (u y + v y) i) = (fun y ↦ u y i) + (fun y ↦ v y i) := rfl
  rw [hfun, PeriodicPDE.pDeriv_add i (isPeriodicSmooth_vec3_coord hu i).differentiable
    (isPeriodicSmooth_vec3_coord hv i).differentiable]; rfl

private theorem pDiv_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → PeriodicPDE.Torus3 → Vec3}
    (hF : ∀ l ∈ s, PeriodicPDE.IsPeriodicSmooth (F l)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ s, F l y) x = ∑ l ∈ s, PeriodicPDE.pDiv (F l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, PeriodicPDE.pDiv_apply]
    exact Finset.sum_eq_zero fun i _ ↦ congrFun (PeriodicPDE.pDeriv_const i (0 : ℝ)) x
  | @insert a s ha ih =>
    have ha_sm := hF a (Finset.mem_insert_self a s)
    have hs_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ s, F l y) := by
      rw [PeriodicPDE.isPeriodicSmooth_iff]
      have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ s, F l y) =
          fun y ↦ ∑ l ∈ s, PeriodicPDE.lift (F l) y := by
        ext y; simp [PeriodicPDE.lift_apply]
      rw [hlift]
      exact ContDiff.sum fun l hl ↦
        (PeriodicPDE.isPeriodicSmooth_iff _).mp (hF l (Finset.mem_insert_of_mem hl))
    have hfun : (fun y ↦ ∑ l ∈ insert a s, F l y) = fun y ↦ F a y + ∑ l ∈ s, F l y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, pDiv_add ha_sm hs_sm, Finset.sum_insert ha,
      ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)]

private theorem pDeriv_re_local (j : Fin 3) {f : PeriodicPDE.Torus3 → ℂ}
    (hf : Differentiable ℝ (PeriodicPDE.lift f)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ (f y).re) x = (PeriodicPDE.pDeriv j f x).re := by
  rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
  have hcomp : PeriodicPDE.lift (fun y ↦ (f y).re) = Complex.reCLM ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hcomp,
    (Complex.reCLM.hasFDerivAt.comp (PeriodicPDE.torusRepr x) (hf _).hasFDerivAt).fderiv]
  rfl

private theorem pDeriv_ofReal_local (j : Fin 3) {f : PeriodicPDE.Torus3 → ℝ}
    (hf : Differentiable ℝ (PeriodicPDE.lift f)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ (f y : ℂ)) x =
      ((PeriodicPDE.pDeriv (F := ℝ) j f x : ℝ) : ℂ) := by
  rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
  have hcomp : PeriodicPDE.lift (fun y ↦ (f y : ℂ)) = Complex.ofRealCLM ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hcomp,
    (Complex.ofRealCLM.hasFDerivAt.comp (PeriodicPDE.torusRepr x) (hf _).hasFDerivAt).fderiv]
  rfl

private theorem pDeriv_conj_local (j : Fin 3) {f : PeriodicPDE.Torus3 → ℂ}
    (hf : Differentiable ℝ (PeriodicPDE.lift f)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ conj (f y)) x = conj (PeriodicPDE.pDeriv j f x) := by
  rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
  have hcomp : PeriodicPDE.lift (fun y ↦ conj (f y)) =
      Complex.conjCLE.toContinuousLinearMap ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hcomp,
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (PeriodicPDE.torusRepr x)
      (hf _).hasFDerivAt).fderiv]
  rfl

private theorem pDeriv_modeWave_conj (j : Fin 3) (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    PeriodicPDE.pDeriv j (fun y ↦ conj (modeWave k μ lam l y t)) x =
      -Complex.I * ((modeFreq k lam l j : ℝ) : ℂ) * conj (modeWave k μ lam l x t) := by
  have hsm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ modeWave k μ lam l y t) :=
    (isSpaceTimeSmooth_modeWave k μ lam l).isPeriodicSmooth ⟨le_rfl, zero_le_one⟩ |> fun _ ↦ by
      have heq : (fun y ↦ modeWave k μ lam l y t) =
          timePhase k μ lam l t • PeriodicPDE.oscExp (modeFreq k lam l) := by
        ext y; simp [modeWave_apply]
      rw [heq]; exact (PeriodicPDE.isPeriodicSmooth_oscExp _).smul _
  rw [pDeriv_conj_local j hsm.differentiable x, pDeriv_modeWave]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private theorem dot_conj_beltramiVec_eq_zero {k : Fin 3 → ℤ} {A : Vec3}
    (horth : inner ℝ (intVecToReal k) A = 0) :
    ∑ j : Fin 3, (k j : ℂ) * conj (beltramiVec k A j) = 0 := by
  have h := congrArg (starRingEnd ℂ) (dot_beltramiVec_eq_zero horth)
  simp only [dotProduct, map_sum, map_mul, map_zero] at h
  simpa using h

private theorem pMatDiv_finset_sum {ι : Type*} (s : Finset ι)
    {M : ι → PeriodicPDE.Torus3 → Mat3}
    (hM : ∀ l ∈ s, PeriodicPDE.IsPeriodicSmooth (M l)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun y ↦ ∑ l ∈ s, M l y) x = ∑ l ∈ s, PeriodicPDE.pMatDiv (M l) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact pMatDiv_const 0 x
  | @insert a s ha ih =>
    have ha_sm := hM a (Finset.mem_insert_self a s)
    have hs_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ s, M l y) := by
      rw [PeriodicPDE.isPeriodicSmooth_iff]
      have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ s, M l y) =
          fun y ↦ ∑ l ∈ s, PeriodicPDE.lift (M l) y := by ext y; simp [PeriodicPDE.lift_apply]
      rw [hlift]
      exact ContDiff.sum fun l hl ↦
        (PeriodicPDE.isPeriodicSmooth_iff _).mp (hM l (Finset.mem_insert_of_mem hl))
    have hfun : (fun y ↦ ∑ l ∈ insert a s, M l y) = fun y ↦ M a y + ∑ l ∈ s, M l y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, pMatDiv_add ha_sm hs_sm, Finset.sum_insert ha,
      ih fun l hl ↦ hM l (Finset.mem_insert_of_mem hl)]

private theorem div_re_osc_cancel {g : PeriodicPDE.Torus3 → ℝ} (hg : PeriodicPDE.IsPeriodicSmooth g)
    {B : CVec3} {w : PeriodicPDE.Torus3 → ℂ} (hw : PeriodicPDE.IsPeriodicSmooth w)
    {c : ℂ} {k : Fin 3 → ℤ} {x : PeriodicPDE.Torus3}
    (hkw : ∀ j : Fin 3, PeriodicPDE.pDeriv j w x = c * (k j : ℂ) * w x)
    (hdot : ∑ j : Fin 3, (k j : ℂ) * B j = 0) (α : ℂ) :
    ∑ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) * ((g y : ℂ) * (α * B j * w y)).re) x =
      (2 : ℝ) * ((∑ j : Fin 3, ((PeriodicPDE.pDeriv (F := ℝ) j g x : ℝ) : ℂ) * (α * B j)) *
        w x).re := by
  have hgC : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (g y : ℂ)) :=
    hg.comp_smooth Complex.ofRealCLM.contDiff
  have hterm : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) * ((g y : ℂ) * (α * B j * w y)).re) x =
        (2 : ℝ) * (((((PeriodicPDE.pDeriv (F := ℝ) j g x : ℝ) : ℂ) * (α * B j)) +
          (g x : ℂ) * (α * c * ((k j : ℂ) * B j))) * w x).re := fun j ↦ by
    have hBw_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ α * B j * w y) :=
      isPeriodicSmooth_mul_complex (PeriodicPDE.IsPeriodicSmooth.const _) hw
    have hprod_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (g y : ℂ) * (α * B j * w y)) :=
      isPeriodicSmooth_mul_complex hgC hBw_sm
    have hre_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ((g y : ℂ) * (α * B j * w y)).re) :=
      hprod_sm.comp_smooth Complex.reCLM.contDiff
    have hsm : (fun y ↦ (2 : ℝ) * ((g y : ℂ) * (α * B j * w y)).re) =
        (2 : ℝ) • fun y ↦ ((g y : ℂ) * (α * B j * w y)).re := rfl
    rw [hsm, PeriodicPDE.pDeriv_smul j (2 : ℝ) hre_sm.differentiable, Pi.smul_apply, smul_eq_mul,
      pDeriv_re_local j hprod_sm.differentiable x,
      PeriodicPDE.pDeriv_mul j hgC.differentiable hBw_sm.differentiable x,
      pDeriv_ofReal_local j hg.differentiable x]
    have hBw : PeriodicPDE.pDeriv j (fun y ↦ α * B j * w y) x = α * B j * (c * (k j : ℂ) * w x) :=
      by
        have hsm2 : (fun y ↦ α * B j * w y) = (α * B j) • w := rfl
        rw [hsm2, PeriodicPDE.pDeriv_smul j _ hw.differentiable, Pi.smul_apply, smul_eq_mul, hkw j]
    rw [hBw]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
  have hzero : ∑ j : Fin 3, (g x : ℂ) * (α * c * ((k j : ℂ) * B j)) = 0 := by
    simp_rw [← Finset.mul_sum, hdot, mul_zero]
  rw [hzero, add_zero]

/-- Divergence of a diagonal oscillatory matrix term `b_l² • 2 Re((B_k ⊗ B_k) e^{2 i Φ_l})`:
the `λ`-proportional phase derivative vanishes identically via `k · B_k = 0`. -/
theorem pMatDiv_outerProd_wMainMode_self_eq (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    PeriodicPDE.pMatDiv (fun y ↦ (bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) •
      ((modeWave cfg.k μ lam l y t ^ 2 •
        complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
          Complex.re))) x i =
      (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ (bAmp cfg μ l y t) ^ 2) x : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j)) *
        modeWave cfg.k μ lam l x t ^ 2).re := by
  have hb_sm := (isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht
  have hb2_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (bAmp cfg μ l y t) ^ 2) := by
    simpa only [sq] using isPeriodicSmooth_mul_real hb_sm hb_sm
  have hw_sm := (isSpaceTimeSmooth_modeWave cfg.k μ lam l).isPeriodicSmooth ht
  have hw2_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ modeWave cfg.k μ lam l y t ^ 2) := by
    simpa only [sq] using isPeriodicSmooth_mul_complex hw_sm hw_sm
  have hkw2 : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ modeWave cfg.k μ lam l y t ^ 2) x =
      (2 * Complex.I * ((lam * freqMult l : ℕ) : ℂ)) * (cfg.k j : ℂ) *
        modeWave cfg.k μ lam l x t ^ 2 := fun j ↦ by
    have hsq : (fun y ↦ modeWave cfg.k μ lam l y t ^ 2) =
        fun y ↦ modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l y t := by ext y; ring
    rw [hsq, PeriodicPDE.pDeriv_mul j hw_sm.differentiable hw_sm.differentiable x,
      pDeriv_modeWave, modeFreq_apply]
    simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    ring
  have hdot : ∑ j : Fin 3, (cfg.k j : ℂ) * beltramiVec cfg.k cfg.A j = 0 :=
    dot_beltramiVec_eq_zero cfg.hA_orth
  have hentry : ∀ j : Fin 3,
      (fun y ↦ ((bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) •
        ((modeWave cfg.k μ lam l y t ^ 2 •
          complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
            Complex.re))) i j) =
      fun y ↦ (2 : ℝ) * ((((bAmp cfg μ l y t) ^ 2 : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j *
          modeWave cfg.k μ lam l y t ^ 2)).re := fun j ↦ by
    ext y
    simp only [Matrix.smul_apply, Matrix.map_apply, complexOuterProd_apply, smul_eq_mul,
      Complex.re_ofReal_mul]
    rw [show modeWave cfg.k μ lam l y t ^ 2 *
        (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j) =
        beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j *
          modeWave cfg.k μ lam l y t ^ 2 by ring]
    ring
  rw [PeriodicPDE.pMatDiv_apply]
  simp_rw [hentry]
  exact div_re_osc_cancel hb2_sm hw2_sm hkw2 hdot (beltramiVec cfg.k cfg.A i)

/-- Divergence of an off-diagonal oscillatory matrix term `w_{main, l} ⊗ w_{main, l'}`:
all `λ`-proportional phase derivatives vanish identically via `k · B_k = 0`. -/
theorem pMatDiv_outerProd_wMainMode_eq (cfg : SubstepConfig) (μ lam : ℕ)
    (l l' : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 3) :
    PeriodicPDE.pMatDiv
        (fun y ↦ outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t)) x i =
      (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) x : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j)) *
        (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
      (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) x : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j))) *
        (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re := by
  have hb_sm := ((isSpaceTimeSmooth_bAmp cfg μ l).mul
    (isSpaceTimeSmooth_bAmp cfg μ l')).isPeriodicSmooth ht
  have hw_l := (isSpaceTimeSmooth_modeWave cfg.k μ lam l).isPeriodicSmooth ht
  have hw_l' := (isSpaceTimeSmooth_modeWave cfg.k μ lam l').isPeriodicSmooth ht
  have hwc_l' : PeriodicPDE.IsPeriodicSmooth (fun y ↦ conj (modeWave cfg.k μ lam l' y t)) :=
    hw_l'.comp_smooth Complex.conjCLE.toContinuousLinearMap.contDiff
  have hww_sm := isPeriodicSmooth_mul_complex hw_l hw_l'
  have hwwc_sm := isPeriodicSmooth_mul_complex hw_l hwc_l'
  have hkw1 : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t) x =
        (Complex.I * (((lam * freqMult l : ℕ) : ℂ) + ((lam * freqMult l' : ℕ) : ℂ))) *
          (cfg.k j : ℂ) * (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t) := fun j ↦ by
    rw [PeriodicPDE.pDeriv_mul j hw_l.differentiable hw_l'.differentiable x,
      pDeriv_modeWave, pDeriv_modeWave, modeFreq_apply, modeFreq_apply]
    simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    ring
  have hkw2 : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j
        (fun y ↦ modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)) x =
        (Complex.I * (((lam * freqMult l : ℕ) : ℂ) - ((lam * freqMult l' : ℕ) : ℂ))) *
          (cfg.k j : ℂ) * (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t)) :=
    fun j ↦ by
      rw [PeriodicPDE.pDeriv_mul j hw_l.differentiable hwc_l'.differentiable x,
        pDeriv_modeWave, pDeriv_modeWave_conj, modeFreq_apply, modeFreq_apply]
      simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_intCast]
      ring
  have hentry : ∀ j : Fin 3,
      (fun y ↦ outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t) i j) =
        (fun y ↦ (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j *
            (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t))).re) +
        (fun y ↦ (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j) *
            (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)))).re) := fun j ↦ by
    ext y
    simp only [outerProd_apply, wMainMode_apply, Pi.add_apply, Complex.re_ofReal_mul]
    set z₁ : ℂ := beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l y t
    set z₂ : ℂ := beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l' y t
    have hre : (2 * z₁.re) * (2 * z₂.re) = 2 * (z₁ * z₂).re + 2 * (z₁ * conj z₂).re := by
      have hC : ((z₁ + conj z₁) * (z₂ + conj z₂)).re = (2 * z₁.re) * (2 * z₂.re) := by
        simp only [Complex.add_conj, ← Complex.ofReal_mul]
        exact Complex.ofReal_re _
      have hexp : (z₁ + conj z₁) * (z₂ + conj z₂) =
          (z₁ * z₂ + conj (z₁ * z₂)) + (z₁ * conj z₂ + conj (z₁ * conj z₂)) := by
        simp only [map_mul, starRingEnd_self_apply]; ring
      rw [← hC, hexp, Complex.add_re, Complex.add_conj, Complex.add_conj]; simp
    have hmul1 : z₁ * z₂ = beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j *
        (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t) := by simp only [z₁, z₂]; ring
    have hmul2 : z₁ * conj z₂ = beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j) *
        (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)) := by
      simp only [z₁, z₂, map_mul]; ring
    rw [← hmul1, ← hmul2]
    calc 2 * (bAmp cfg μ l y t * z₁.re) * (2 * (bAmp cfg μ l' y t * z₂.re))
        = (bAmp cfg μ l y t * bAmp cfg μ l' y t) * ((2 * z₁.re) * (2 * z₂.re)) := by ring
      _ = (bAmp cfg μ l y t * bAmp cfg μ l' y t) *
          (2 * (z₁ * z₂).re + 2 * (z₁ * conj z₂).re) := by rw [hre]
      _ = _ := by ring
  have hsm1 : ∀ j : Fin 3, Differentiable ℝ (PeriodicPDE.lift fun y ↦
      (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t))).re) := fun j ↦
    ((isPeriodicSmooth_mul_complex (hb_sm.comp_smooth Complex.ofRealCLM.contDiff)
      (isPeriodicSmooth_mul_complex (PeriodicPDE.IsPeriodicSmooth.const _) hww_sm)).comp_smooth
        Complex.reCLM.contDiff).smul (2 : ℝ) |>.differentiable
  have hsm2 : ∀ j : Fin 3, Differentiable ℝ (PeriodicPDE.lift fun y ↦
      (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j) *
          (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)))).re) := fun j ↦
    ((isPeriodicSmooth_mul_complex (hb_sm.comp_smooth Complex.ofRealCLM.contDiff)
      (isPeriodicSmooth_mul_complex (PeriodicPDE.IsPeriodicSmooth.const _) hwwc_sm)).comp_smooth
        Complex.reCLM.contDiff).smul (2 : ℝ) |>.differentiable
  rw [PeriodicPDE.pMatDiv_apply]
  have hsplit : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ outerProd (wMainMode cfg μ lam l y t)
        (wMainMode cfg μ lam l' y t) i j) x =
      PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t))).re) x +
      PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) * (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) *
        (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j) *
          (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)))).re) x := fun j ↦ by
    rw [hentry j, PeriodicPDE.pDeriv_add j (hsm1 j) (hsm2 j)]; rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · exact div_re_osc_cancel hb_sm hww_sm hkw1 (dot_beltramiVec_eq_zero cfg.hA_orth)
      (beltramiVec cfg.k cfg.A i)
  · exact div_re_osc_cancel hb_sm hwwc_sm hkw2 (dot_conj_beltramiVec_eq_zero cfg.hA_orth)
      (beltramiVec cfg.k cfg.A i)

/-- Complete oscillatory divergence decomposition of `oscMat`: every term is a smooth spatial
gradient amplitude multiplying an oscillatory wave with no `λ`-factor. -/
theorem pMatDiv_oscMat_oscillatory (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    PeriodicPDE.pMatDiv (fun y ↦ oscMat cfg μ lam y t) x i =
      (∑ l ∈ activeBox cfg μ, (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ (bAmp cfg μ l y t) ^ 2) x : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j)) *
        modeWave cfg.k μ lam l x t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        ((2 : ℝ) * ((∑ j : Fin 3,
          ((PeriodicPDE.pDeriv (F := ℝ) j
            (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) x : ℝ) : ℂ) *
            (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A j)) *
          (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
        (2 : ℝ) * ((∑ j : Fin 3,
          ((PeriodicPDE.pDeriv (F := ℝ) j
            (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) x : ℝ) : ℂ) *
            (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A j))) *
          (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re) := by
  classical
  have hdiag_sm : ∀ l ∈ activeBox cfg μ, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      (bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) • ((modeWave cfg.k μ lam l y t ^ 2 •
        complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
          Complex.re))) := fun l _ ↦ by
    have h1 := (isSpaceTimeSmooth_outerProd_local (isSpaceTimeSmooth_wMainMode cfg μ lam l)
      (isSpaceTimeSmooth_wMainMode cfg μ lam l)).isPeriodicSmooth ht
    have h2 : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (bAmp cfg μ l y t) ^ 2 • projOrtho cfg.k) := by
      have hb_s := (isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht
      have hsq : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (bAmp cfg μ l y t) ^ 2) := by
        simpa only [sq] using isPeriodicSmooth_mul_real hb_s hb_s
      exact hsq.comp_smooth
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (projOrtho cfg.k)).contDiff
    have heq : (fun y ↦ (bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) • ((modeWave cfg.k μ lam l y t ^ 2 •
        complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map Complex.re))) =
        fun y ↦ outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l y t) -
          (bAmp cfg μ l y t) ^ 2 • projOrtho cfg.k := by
      funext y; rw [outerProd_wMainMode_self]; abel
    rw [heq]; exact h1.sub h2
  have hoff_sm : ∀ l ∈ activeBox cfg μ, ∀ l' ∈ (activeBox cfg μ).erase l,
      PeriodicPDE.IsPeriodicSmooth (fun y ↦
        outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t)) := fun l _ l' _ ↦
    (isSpaceTimeSmooth_outerProd_local (isSpaceTimeSmooth_wMainMode cfg μ lam l)
      (isSpaceTimeSmooth_wMainMode cfg μ lam l')).isPeriodicSmooth ht
  have hsum_diag_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
      (bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) • ((modeWave cfg.k μ lam l y t ^ 2 •
        complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
          Complex.re))) := by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ activeBox cfg μ,
        (bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) • ((modeWave cfg.k μ lam l y t ^ 2 •
          complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
            Complex.re))) =
        fun y ↦ ∑ l ∈ activeBox cfg μ, PeriodicPDE.lift (fun z ↦ (bAmp cfg μ l z t) ^ 2 •
          ((2 : ℝ) • ((modeWave cfg.k μ lam l z t ^ 2 •
            complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
              Complex.re))) y := by ext y; simp [PeriodicPDE.lift_apply]
    rw [hlift]
    exact ContDiff.sum fun l hl ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hdiag_sm l hl)
  have hsum_off_l_sm : ∀ l ∈ activeBox cfg μ, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ∑ l' ∈ (activeBox cfg μ).erase l,
        outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t)) := fun l hl ↦ by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have hlift : PeriodicPDE.lift (fun y ↦ ∑ l' ∈ (activeBox cfg μ).erase l,
        outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t)) =
        fun y ↦ ∑ l' ∈ (activeBox cfg μ).erase l, PeriodicPDE.lift (fun z ↦
          outerProd (wMainMode cfg μ lam l z t) (wMainMode cfg μ lam l' z t)) y := by
      ext y; simp [PeriodicPDE.lift_apply]
    rw [hlift]
    exact ContDiff.sum fun l' hl' ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hoff_sm l hl l' hl')
  have hsum_off_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
      ∑ l' ∈ (activeBox cfg μ).erase l,
        outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t)) := by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).erase l,
          outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t)) =
        fun y ↦ ∑ l ∈ activeBox cfg μ, PeriodicPDE.lift (fun z ↦ ∑ l' ∈ (activeBox cfg μ).erase l,
          outerProd (wMainMode cfg μ lam l z t) (wMainMode cfg μ lam l' z t)) y := by
      ext y; simp [PeriodicPDE.lift_apply]
    rw [hlift]
    exact ContDiff.sum fun l hl ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hsum_off_l_sm l hl)
  have heq : (fun y ↦ oscMat cfg μ lam y t) =
      fun y ↦ (∑ l ∈ activeBox cfg μ, (bAmp cfg μ l y t) ^ 2 • ((2 : ℝ) •
        ((modeWave cfg.k μ lam l y t ^ 2 •
          complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
            Complex.re))) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        outerProd (wMainMode cfg μ lam l y t) (wMainMode cfg μ lam l' y t) :=
    funext fun y ↦ oscMat_eq_sum cfg μ lam y ht
  rw [heq, pMatDiv_add hsum_diag_sm hsum_off_sm, pMatDiv_finset_sum (activeBox cfg μ) hdiag_sm,
    pMatDiv_finset_sum (activeBox cfg μ) hsum_off_l_sm]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ pMatDiv_outerProd_wMainMode_self_eq cfg μ lam l x ht i
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [pMatDiv_finset_sum ((activeBox cfg μ).erase l) (hoff_sm l hl)]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l' _ ↦ pMatDiv_outerProd_wMainMode_eq cfg μ lam l l' x ht i

/-- Divergence of a diagonal oscillatory flux term `(β_l b_l) • 2 Re(B_k e^{2 i Φ_l})`:
the `λ`-proportional phase derivative vanishes identically via `k · B_k = 0`. -/
theorem pDiv_chiMode_smul_wMainMode_self_eq (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDiv (fun y ↦ (betaAmp cfg μ l y t * bAmp cfg μ l y t) •
      WithLp.toLp 2 fun j ↦
        (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2).re) x =
      (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun y ↦ betaAmp cfg μ l y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j) * modeWave cfg.k μ lam l x t ^ 2).re := by
  have hβb_sm := ((isSpaceTimeSmooth_betaAmp cfg μ l).mul
    (isSpaceTimeSmooth_bAmp cfg μ l)).isPeriodicSmooth ht
  have hw_sm := (isSpaceTimeSmooth_modeWave cfg.k μ lam l).isPeriodicSmooth ht
  have hw2_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ modeWave cfg.k μ lam l y t ^ 2) := by
    simpa only [sq] using isPeriodicSmooth_mul_complex hw_sm hw_sm
  have hkw2 : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ modeWave cfg.k μ lam l y t ^ 2) x =
      (2 * Complex.I * ((lam * freqMult l : ℕ) : ℂ)) * (cfg.k j : ℂ) *
        modeWave cfg.k μ lam l x t ^ 2 := fun j ↦ by
    have hsq : (fun y ↦ modeWave cfg.k μ lam l y t ^ 2) =
        fun y ↦ modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l y t := by ext y; ring
    rw [hsq, PeriodicPDE.pDeriv_mul j hw_sm.differentiable hw_sm.differentiable x,
      pDeriv_modeWave, modeFreq_apply]
    simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    ring
  have hentry : ∀ j : Fin 3,
      (fun y ↦ ((betaAmp cfg μ l y t * bAmp cfg μ l y t) • WithLp.toLp 2 fun r ↦
        (2 : ℝ) * (beltramiVec cfg.k cfg.A r * modeWave cfg.k μ lam l y t ^ 2).re) j) =
      fun y ↦ (2 : ℝ) * (((betaAmp cfg μ l y t * bAmp cfg μ l y t : ℝ) : ℂ) *
        (1 * beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2)).re := fun j ↦ by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, one_mul, Complex.re_ofReal_mul]
    ring
  rw [PeriodicPDE.pDiv_apply]
  simp_rw [hentry]
  simpa only [one_mul] using
    div_re_osc_cancel hβb_sm hw2_sm hkw2 (dot_beltramiVec_eq_zero cfg.hA_orth) 1

/-- Divergence of an off-diagonal oscillatory flux term `χ_{l'} • w_{main, l}`:
all `λ`-proportional phase derivatives vanish identically via `k · B_k = 0`. -/
theorem pDiv_chiMode_smul_wMainMode_eq (cfg : SubstepConfig) (μ lam : ℕ) (l l' : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDiv
        (fun y ↦ chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) x =
      (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j) *
        (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
      (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j) *
        (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re := by
  have hβb_sm := ((isSpaceTimeSmooth_betaAmp cfg μ l').mul
    (isSpaceTimeSmooth_bAmp cfg μ l)).isPeriodicSmooth ht
  have hw_l := (isSpaceTimeSmooth_modeWave cfg.k μ lam l).isPeriodicSmooth ht
  have hw_l' := (isSpaceTimeSmooth_modeWave cfg.k μ lam l').isPeriodicSmooth ht
  have hwc_l' : PeriodicPDE.IsPeriodicSmooth (fun y ↦ conj (modeWave cfg.k μ lam l' y t)) :=
    hw_l'.comp_smooth Complex.conjCLE.toContinuousLinearMap.contDiff
  have hww_sm := isPeriodicSmooth_mul_complex hw_l hw_l'
  have hwwc_sm := isPeriodicSmooth_mul_complex hw_l hwc_l'
  have hkw1 : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t) x =
        (Complex.I * (((lam * freqMult l : ℕ) : ℂ) + ((lam * freqMult l' : ℕ) : ℂ))) *
          (cfg.k j : ℂ) * (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t) := fun j ↦ by
    rw [PeriodicPDE.pDeriv_mul j hw_l.differentiable hw_l'.differentiable x,
      pDeriv_modeWave, pDeriv_modeWave, modeFreq_apply, modeFreq_apply]
    simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_intCast]
    ring
  have hkw2 : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j
        (fun y ↦ modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)) x =
        (Complex.I * (((lam * freqMult l : ℕ) : ℂ) - ((lam * freqMult l' : ℕ) : ℂ))) *
          (cfg.k j : ℂ) * (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t)) :=
    fun j ↦ by
      rw [PeriodicPDE.pDeriv_mul j hw_l.differentiable hwc_l'.differentiable x,
        pDeriv_modeWave, pDeriv_modeWave_conj, modeFreq_apply, modeFreq_apply]
      simp only [Int.cast_mul, Int.cast_natCast, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_intCast]
      ring
  have hentry : ∀ j : Fin 3,
      (fun y ↦ (chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) j) =
        (fun y ↦ (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
          (1 * beltramiVec cfg.k cfg.A j *
            (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t))).re) +
        (fun y ↦ (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
          (1 * beltramiVec cfg.k cfg.A j *
            (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)))).re) := fun j ↦ by
    ext y
    simp only [PiLp.smul_apply, chiMode_apply, wMainMode_apply, smul_eq_mul, Pi.add_apply,
      one_mul, Complex.re_ofReal_mul]
    set z₁ : ℂ := beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t
    set w₂ : ℂ := modeWave cfg.k μ lam l' y t
    have hre : (2 * w₂.re) * (2 * z₁.re) = 2 * (z₁ * w₂).re + 2 * (z₁ * conj w₂).re := by
      have hC : ((w₂ + conj w₂) * (z₁ + conj z₁)).re = (2 * w₂.re) * (2 * z₁.re) := by
        simp only [Complex.add_conj, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
      have hexp : (w₂ + conj w₂) * (z₁ + conj z₁) =
          (z₁ * w₂ + conj (z₁ * w₂)) + (z₁ * conj w₂ + conj (z₁ * conj w₂)) := by
        simp only [map_mul, starRingEnd_self_apply]; ring
      rw [← hC, hexp, Complex.add_re, Complex.add_conj, Complex.add_conj]; simp
    have hm1 : z₁ * w₂ = beltramiVec cfg.k cfg.A j *
        (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t) := by simp only [z₁, w₂]; ring
    have hm2 : z₁ * conj w₂ = beltramiVec cfg.k cfg.A j *
        (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)) := by
      simp only [z₁, w₂]; ring
    rw [← hm1, ← hm2]
    calc 2 * (betaAmp cfg μ l' y t * w₂.re) * (2 * (bAmp cfg μ l y t * z₁.re))
        = (betaAmp cfg μ l' y t * bAmp cfg μ l y t) * ((2 * w₂.re) * (2 * z₁.re)) := by ring
      _ = (betaAmp cfg μ l' y t * bAmp cfg μ l y t) *
          (2 * (z₁ * w₂).re + 2 * (z₁ * conj w₂).re) := by rw [hre]
      _ = _ := by ring
  have hsm1 : ∀ j : Fin 3, Differentiable ℝ (PeriodicPDE.lift fun y ↦
      (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
        (1 * beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t))).re) := fun j ↦
    ((isPeriodicSmooth_mul_complex (hβb_sm.comp_smooth Complex.ofRealCLM.contDiff)
      (isPeriodicSmooth_mul_complex (PeriodicPDE.IsPeriodicSmooth.const _) hww_sm)).comp_smooth
        Complex.reCLM.contDiff).smul (2 : ℝ) |>.differentiable
  have hsm2 : ∀ j : Fin 3, Differentiable ℝ (PeriodicPDE.lift fun y ↦
      (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
        (1 * beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)))).re) := fun j ↦
    ((isPeriodicSmooth_mul_complex (hβb_sm.comp_smooth Complex.ofRealCLM.contDiff)
      (isPeriodicSmooth_mul_complex (PeriodicPDE.IsPeriodicSmooth.const _) hwwc_sm)).comp_smooth
        Complex.reCLM.contDiff).smul (2 : ℝ) |>.differentiable
  rw [PeriodicPDE.pDiv_apply]
  have hsplit : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ (chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) j) x =
      PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
        (1 * beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l y t * modeWave cfg.k μ lam l' y t))).re) x +
      PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) * (((betaAmp cfg μ l' y t * bAmp cfg μ l y t : ℝ) : ℂ) *
        (1 * beltramiVec cfg.k cfg.A j *
          (modeWave cfg.k μ lam l y t * conj (modeWave cfg.k μ lam l' y t)))).re) x := fun j ↦ by
    rw [hentry j, PeriodicPDE.pDeriv_add j (hsm1 j) (hsm2 j)]; rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · simpa only [one_mul] using
      div_re_osc_cancel hβb_sm hww_sm hkw1 (dot_beltramiVec_eq_zero cfg.hA_orth) 1
  · simpa only [one_mul] using
      div_re_osc_cancel hβb_sm hwwc_sm hkw2 (dot_beltramiVec_eq_zero cfg.hA_orth) 1

/-- Complete oscillatory divergence decomposition of `oscFlux`: every term is a smooth spatial
gradient amplitude multiplying an oscillatory wave with no `λ`-factor. -/
theorem pDiv_oscFlux_oscillatory (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDiv (fun y ↦ oscFlux cfg μ lam y t) x =
      (∑ l ∈ activeBox cfg μ, (2 : ℝ) * ((∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun y ↦ betaAmp cfg μ l y t * bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j) * modeWave cfg.k μ lam l x t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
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
  have hdiag_sm : ∀ l ∈ activeBox cfg μ, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      (betaAmp cfg μ l y t * bAmp cfg μ l y t) • WithLp.toLp 2 fun j ↦
        (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2).re) := fun l _ ↦ by
    have h1 := ((isSpaceTimeSmooth_chiMode cfg μ lam l).smul
      (isSpaceTimeSmooth_wMainMode cfg μ lam l)).isPeriodicSmooth ht
    have h2 : PeriodicPDE.IsPeriodicSmooth (fun y ↦
        (2 * betaAmp cfg μ l y t * bAmp cfg μ l y t) • cfg.A) := by
      have hst : IsSpaceTimeSmooth (fun y s ↦ (2 * betaAmp cfg μ l y s * bAmp cfg μ l y s) •
          cfg.A) := by
        simpa only [smul_eq_mul, mul_assoc] using
          (((isSpaceTimeSmooth_betaAmp cfg μ l).const_smul (2 : ℝ)).mul
            (isSpaceTimeSmooth_bAmp cfg μ l)).smul (IsSpaceTimeSmooth.const cfg.A)
      exact hst.isPeriodicSmooth ht
    have heq : (fun y ↦ (betaAmp cfg μ l y t * bAmp cfg μ l y t) • WithLp.toLp 2 fun j ↦
          (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2).re) =
        fun y ↦ chiMode cfg μ lam l y t • wMainMode cfg μ lam l y t -
          (2 * betaAmp cfg μ l y t * bAmp cfg μ l y t) • cfg.A := by
      ext y; rw [chiMode_smul_wMainMode_self]; abel
    rw [heq]; exact h1.sub h2
  have hoff_sm : ∀ l ∈ activeBox cfg μ, ∀ l' ∈ (activeBox cfg μ).erase l,
      PeriodicPDE.IsPeriodicSmooth
        (fun y ↦ chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) := fun l _ l' _ ↦
    ((isSpaceTimeSmooth_chiMode cfg μ lam l').smul
      (isSpaceTimeSmooth_wMainMode cfg μ lam l)).isPeriodicSmooth ht
  have hsum_diag_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
      (betaAmp cfg μ l y t * bAmp cfg μ l y t) • WithLp.toLp 2 fun j ↦
        (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2).re) := by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ activeBox cfg μ,
        (betaAmp cfg μ l y t * bAmp cfg μ l y t) • WithLp.toLp 2 fun j ↦
          (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2).re) =
        fun y ↦ ∑ l ∈ activeBox cfg μ, PeriodicPDE.lift (fun z ↦
          (betaAmp cfg μ l z t * bAmp cfg μ l z t) • WithLp.toLp 2 fun j ↦
            (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l z t ^ 2).re) y := by
      ext y; simp [PeriodicPDE.lift_apply]
    rw [hlift]
    exact ContDiff.sum fun l hl ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hdiag_sm l hl)
  have hsum_off_l_sm : ∀ l ∈ activeBox cfg μ, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ∑ l' ∈ (activeBox cfg μ).erase l,
        chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) := fun l hl ↦ by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have hlift : PeriodicPDE.lift (fun y ↦ ∑ l' ∈ (activeBox cfg μ).erase l,
        chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) =
        fun y ↦ ∑ l' ∈ (activeBox cfg μ).erase l, PeriodicPDE.lift (fun z ↦
          chiMode cfg μ lam l' z t • wMainMode cfg μ lam l z t) y := by
      ext y; simp [PeriodicPDE.lift_apply]
    rw [hlift]
    exact ContDiff.sum fun l' hl' ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hoff_sm l hl l' hl')
  have hsum_off_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
      ∑ l' ∈ (activeBox cfg μ).erase l,
        chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) := by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).erase l,
          chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t) =
        fun y ↦ ∑ l ∈ activeBox cfg μ, PeriodicPDE.lift (fun z ↦ ∑ l' ∈ (activeBox cfg μ).erase l,
          chiMode cfg μ lam l' z t • wMainMode cfg μ lam l z t) y := by
      ext y; simp [PeriodicPDE.lift_apply]
    rw [hlift]
    exact ContDiff.sum fun l hl ↦ (PeriodicPDE.isPeriodicSmooth_iff _).mp (hsum_off_l_sm l hl)
  have heq : (fun y ↦ oscFlux cfg μ lam y t) =
      fun y ↦ (∑ l ∈ activeBox cfg μ, (betaAmp cfg μ l y t * bAmp cfg μ l y t) •
        WithLp.toLp 2 fun j ↦
          (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        chiMode cfg μ lam l' y t • wMainMode cfg μ lam l y t :=
    funext fun y ↦ oscFlux_eq_sum cfg μ lam y ht
  rw [heq, pDiv_add hsum_diag_sm hsum_off_sm, pDiv_finset_sum (activeBox cfg μ) hdiag_sm,
    pDiv_finset_sum (activeBox cfg μ) hsum_off_l_sm]
  congr 1
  · exact Finset.sum_congr rfl fun l _ ↦ pDiv_chiMode_smul_wMainMode_self_eq cfg μ lam l x ht
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [pDiv_finset_sum ((activeBox cfg μ).erase l) (hoff_sm l hl)]
    exact Finset.sum_congr rfl fun l' _ ↦ pDiv_chiMode_smul_wMainMode_eq cfg μ lam l l' x ht

private theorem timeDeriv_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {F : ι → PeriodicPDE.Torus3 → ℝ → E} (x : PeriodicPDE.Torus3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hF : ∀ i ∈ s, DifferentiableWithinAt ℝ (fun r ↦ F i x r) (Set.Icc 0 1) t) :
    timeDeriv (fun y r ↦ ∑ i ∈ s, F i y r) x t = ∑ i ∈ s, timeDeriv (F i) x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, timeDeriv_const]
  | @insert a s ha ih =>
    have ha_d := hF a (Finset.mem_insert_self a s)
    have hs_d : DifferentiableWithinAt ℝ (fun r ↦ ∑ i ∈ s, F i x r) (Set.Icc 0 1) t :=
      DifferentiableWithinAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y r ↦ ∑ i ∈ insert a s, F i y r) =
        fun y r ↦ F a y r + ∑ i ∈ s, F i y r := by ext y r; simp [Finset.sum_insert ha]
    rw [hfun, timeDeriv_add ht ha_d hs_d, Finset.sum_insert ha,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private theorem timeDeriv_re_local {F : PeriodicPDE.Torus3 → ℝ → ℂ} (hF : IsSpaceTimeSmooth F)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (fun y s ↦ (F y s).re) x t = (timeDeriv F x t).re := by
  simp only [timeDeriv_apply]
  have hd : HasDerivWithinAt (fun s ↦ F x s) (derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t)
      (Set.Icc 0 1) t :=
    ((hF.contDiffOn_time x).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd)
  exact hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private theorem timeDeriv_ofReal_local {F : PeriodicPDE.Torus3 → ℝ → ℝ} (hF : IsSpaceTimeSmooth F)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (fun y s ↦ (F y s : ℂ)) x t = ((timeDeriv F x t : ℝ) : ℂ) := by
  simp only [timeDeriv_apply]
  have hd : HasDerivWithinAt (fun s ↦ F x s) (derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t)
      (Set.Icc 0 1) t :=
    ((hF.contDiffOn_time x).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hd)
  exact hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private theorem timeDeriv_mul_local {F G : PeriodicPDE.Torus3 → ℝ → ℂ}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (fun y s ↦ F y s * G y s) x t =
      timeDeriv F x t * G x t + F x t * timeDeriv G x t := by
  simp only [timeDeriv_apply]
  have hdF : HasDerivWithinAt (fun s ↦ F x s) (derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t)
      (Set.Icc 0 1) t :=
    ((hF.contDiffOn_time x).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hdG : HasDerivWithinAt (fun s ↦ G x s) (derivWithin (fun s ↦ G x s) (Set.Icc 0 1) t)
      (Set.Icc 0 1) t :=
    ((hG.contDiffOn_time x).differentiableOn (by simp) t ht).hasDerivWithinAt
  exact (hdF.mul hdG).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private theorem timeDeriv_coord_local {F : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hF : IsSpaceTimeSmooth F) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 3) :
    timeDeriv F x t i = timeDeriv (fun y s ↦ F y s i) x t := by
  simp only [timeDeriv_apply]
  have hd : HasDerivWithinAt (fun s ↦ F x s) (derivWithin (fun s ↦ F x s) (Set.Icc 0 1) t)
      (Set.Icc 0 1) t :=
    ((hF.contDiffOn_time x).differentiableOn (by simp) t ht).hasDerivWithinAt
  have hcomp := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd)
  exact (hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)).symm

private theorem transport_re_modeWave_cancel {A : PeriodicPDE.Torus3 → ℝ → ℂ}
    (hA : IsSpaceTimeSmooth A) (k : Fin 3 → ℤ) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (fun y s ↦ (A y s * modeWave k μ lam l y s).re) x t +
      ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
        PeriodicPDE.pDeriv j (fun y ↦ (A y t * modeWave k μ lam l y t).re) x =
      ((timeDeriv A x t +
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ A y t) x) *
          modeWave k μ lam l x t).re := by
  have hw := isSpaceTimeSmooth_modeWave k μ lam l
  have hAw := hA.mul hw
  have hA_sm := hA.isPeriodicSmooth ht
  have hw_sm := hw.isPeriodicSmooth ht
  rw [timeDeriv_re_local hAw x ht, timeDeriv_mul_local hA hw x ht]
  have hsp : ∀ j : Fin 3,
      ((μ : ℝ)⁻¹ * (l j : ℝ)) *
        PeriodicPDE.pDeriv j (fun y ↦ (A y t * modeWave k μ lam l y t).re) x =
      ((((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ A y t) x) *
          modeWave k μ lam l x t +
        A x t * (((μ : ℝ)⁻¹ * (l j : ℝ)) •
          PeriodicPDE.pDeriv j (fun y ↦ modeWave k μ lam l y t) x)).re := fun j ↦ by
    rw [pDeriv_re_local j (hAw.isPeriodicSmooth ht).differentiable x,
      PeriodicPDE.pDeriv_mul j hA_sm.differentiable hw_sm.differentiable x]
    rw [← Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.real_smul]; ring
  simp_rw [hsp, ← Complex.re_sum, ← Complex.add_re, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have htr0 := transport_modeWave_eq_zero k hμ lam l x ht
  have hcancel :
      timeDeriv A x t * modeWave k μ lam l x t + A x t * timeDeriv (modeWave k μ lam l) x t +
        ((∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) • PeriodicPDE.pDeriv j (fun y ↦ A y t) x) *
          modeWave k μ lam l x t +
        A x t * ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
          PeriodicPDE.pDeriv j (fun y ↦ modeWave k μ lam l y t) x) =
      (timeDeriv A x t + ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
          PeriodicPDE.pDeriv j (fun y ↦ A y t) x) * modeWave k μ lam l x t +
        A x t * (timeDeriv (modeWave k μ lam l) x t +
          ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
            PeriodicPDE.pDeriv j (fun y ↦ modeWave k μ lam l y t) x) := by ring
  rw [hcancel, htr0, mul_zero, add_zero]

/-- Rewriting `transportVec` as the lattice sum of individual mode transport derivatives, using
`pDiv_wMode_eq_zero` to eliminate the `l / μ • div(w_l)` terms. -/
theorem transportVec_eq_sum (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportVec cfg μ lam x t =
      ∑ l ∈ activeBox cfg μ,
        (timeDeriv (wMode cfg μ lam l) x t +
          ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
            PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t) x) := by
  have htd_sum : timeDeriv (wTotal cfg μ lam) x t =
      ∑ l ∈ activeBox cfg μ, timeDeriv (wMode cfg μ lam l) x t := by
    have hfun : wTotal cfg μ lam = fun y s ↦ ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y s := by
      ext y s; exact congrArg (fun u : Vec3 ↦ u _) (wTotal_eq_sum_wMode cfg μ lam y s)
    rw [hfun]
    exact timeDeriv_finset_sum (activeBox cfg μ) x ht fun l _ ↦
      ((isSpaceTimeSmooth_wMode cfg μ lam l).contDiffOn_time x).differentiableOn (by simp) t ht
  have hmat_sm : ∀ l ∈ activeBox cfg μ, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
        outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t)) := fun l _ ↦
    ((isSpaceTimeSmooth_outerProd_local (isSpaceTimeSmooth_wMode cfg μ lam l)
      (IsSpaceTimeSmooth.const _)).add
      (isSpaceTimeSmooth_outerProd_local (IsSpaceTimeSmooth.const _)
        (isSpaceTimeSmooth_wMode cfg μ lam l))).isPeriodicSmooth ht
  have hdiv_mode : ∀ l ∈ activeBox cfg μ,
      PeriodicPDE.pMatDiv (fun y ↦
        outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
          outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t)) x =
      ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
        PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t) x := fun l _ ↦ by
    have hwl_sm := (isSpaceTimeSmooth_wMode cfg μ lam l).isPeriodicSmooth ht
    ext i
    simp only [PeriodicPDE.pMatDiv_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hcoord : ∀ j : Fin 3,
        PeriodicPDE.pDeriv j (fun y ↦
          (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
            outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t)) i j) x =
        ((μ : ℝ)⁻¹ * (l j : ℝ)) * PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t i) x +
          ((μ : ℝ)⁻¹ * (l i : ℝ)) * PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t j) x :=
      fun j ↦ by
        have h1 : PeriodicPDE.IsPeriodicSmooth (fun y ↦ wMode cfg μ lam l y t i) :=
          hwl_sm.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff
        have h2 : PeriodicPDE.IsPeriodicSmooth (fun y ↦ wMode cfg μ lam l y t j) :=
          hwl_sm.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff
        have hfun : (fun y ↦ (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
            outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t)) i j) =
            (((μ : ℝ)⁻¹ * (l j : ℝ)) • fun y ↦ wMode cfg μ lam l y t i) +
              (((μ : ℝ)⁻¹ * (l i : ℝ)) • fun y ↦ wMode cfg μ lam l y t j) := by
          ext y
          simp only [Matrix.add_apply, outerProd_apply, PiLp.smul_apply, intVecToReal_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hfun, PeriodicPDE.pDeriv_add j (h1.smul _).differentiable (h2.smul _).differentiable,
          Pi.add_apply, PeriodicPDE.pDeriv_smul j _ h1.differentiable,
          PeriodicPDE.pDeriv_smul j _ h2.differentiable, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
    have hpderiv_proj : ∀ j : Fin 3,
        PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t) x i =
          PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t i) x := fun j ↦ by
      rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
      have hcomp : PeriodicPDE.lift (fun y ↦ wMode cfg μ lam l y t i) =
          (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘
            PeriodicPDE.lift (fun y ↦ wMode cfg μ lam l y t) := by
        ext y; simp [PeriodicPDE.lift_apply]
      rw [hcomp,
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp (PeriodicPDE.torusRepr x)
          (hwl_sm.differentiable _).hasFDerivAt).fderiv]
      rfl
    simp_rw [hcoord, hpderiv_proj, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiv0 : ∑ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t j) x = 0 := by
      simpa [PeriodicPDE.pDiv_apply] using pDiv_wMode_eq_zero cfg μ hlam l x ht
    rw [hdiv0, mul_zero, add_zero]
  rw [transportVec_apply, htd_sum, pMatDiv_finset_sum (activeBox cfg μ) hmat_sm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ by rw [hdiv_mode l hl]

/-- Exact oscillatory transport representation of `transportVec`: all `λ`-proportional phase
derivatives vanish identically via `transport_modeWave_eq_zero`. -/
theorem transportVec_eq (cfg : SubstepConfig) {μ lam : ℕ} (hμ : 1 ≤ μ) (hlam : 1 ≤ lam)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    transportVec cfg μ lam x t i =
      ∑ l ∈ activeBox cfg μ,
        ((2 : ℝ) * (((timeDeriv (bAmp cfg μ l) x t +
          ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
            PeriodicPDE.pDeriv j (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
            beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t).re +
        invModeFreqNorm cfg.k lam l * (2 : ℝ) *
          (cCross (WithLp.toLp 2 fun r ↦
              timeDeriv (fun y s ↦ PeriodicPDE.pDeriv r (fun z ↦ bAmp cfg μ l z s) y) x t +
                ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
                  PeriodicPDE.pDeriv j (fun y ↦
                    PeriodicPDE.pDeriv r (fun z ↦ bAmp cfg μ l z t) y) x)
            (beltramiVec cfg.k cfg.A) i * modeWave cfg.k μ lam l x t).re) := by
  rw [transportVec_eq_sum cfg μ hlam x ht]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hwm := isSpaceTimeSmooth_wMainMode cfg μ lam l
  have hwc := isSpaceTimeSmooth_wCorrMode cfg μ lam l
  have hwl := isSpaceTimeSmooth_wMode cfg μ lam l
  have htd_i : timeDeriv (wMode cfg μ lam l) x t i =
      timeDeriv (fun y s ↦ wMainMode cfg μ lam l y s i) x t +
        timeDeriv (fun y s ↦ wCorrMode cfg μ lam l y s i) x t := by
    rw [timeDeriv_coord_local hwl x ht i]
    have hfun : (fun y s ↦ wMode cfg μ lam l y s i) =
        fun y s ↦ wMainMode cfg μ lam l y s i + wCorrMode cfg μ lam l y s i := by
      ext y s; simp [wMode_apply]
    rw [hfun]
    exact timeDeriv_add ht
      (((hwm.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).contDiffOn_time
        x).differentiableOn (by simp) t ht)
      (((hwc.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).contDiffOn_time
        x).differentiableOn (by simp) t ht)
  have hsp_i : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t) x i =
        PeriodicPDE.pDeriv j (fun y ↦ wMainMode cfg μ lam l y t i) x +
          PeriodicPDE.pDeriv j (fun y ↦ wCorrMode cfg μ lam l y t i) x := fun j ↦ by
    have hproj : PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t) x i =
        PeriodicPDE.pDeriv j (fun y ↦ wMode cfg μ lam l y t i) x := by
      rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
      have hcomp : PeriodicPDE.lift (fun y ↦ wMode cfg μ lam l y t i) =
          (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) ∘
            PeriodicPDE.lift (fun y ↦ wMode cfg μ lam l y t) := by
        ext y; simp [PeriodicPDE.lift_apply]
      rw [hcomp, ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp (PeriodicPDE.torusRepr x)
        ((hwl.isPeriodicSmooth ht).differentiable _).hasFDerivAt).fderiv]; rfl
    rw [hproj]
    have hfun : (fun y ↦ wMode cfg μ lam l y t i) =
        (fun y ↦ wMainMode cfg μ lam l y t i) + (fun y ↦ wCorrMode cfg μ lam l y t i) := by
      ext y; simp [wMode_apply]
    rw [hfun, PeriodicPDE.pDeriv_add j
      (isPeriodicSmooth_vec3_coord (hwm.isPeriodicSmooth ht) i).differentiable
      (isPeriodicSmooth_vec3_coord (hwc.isPeriodicSmooth ht) i).differentiable]; rfl
  have hmain :
      timeDeriv (fun y s ↦ wMainMode cfg μ lam l y s i) x t +
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
          PeriodicPDE.pDeriv j (fun y ↦ wMainMode cfg μ lam l y t i) x =
      (2 : ℝ) * (((timeDeriv (bAmp cfg μ l) x t +
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
          PeriodicPDE.pDeriv j (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t).re := by
    let A : PeriodicPDE.Torus3 → ℝ → ℂ :=
      fun y s ↦ (bAmp cfg μ l y s : ℂ) * beltramiVec cfg.k cfg.A i
    have hbC_st : IsSpaceTimeSmooth (fun y s ↦ (bAmp cfg μ l y s : ℂ)) :=
      (isSpaceTimeSmooth_bAmp cfg μ l).comp_smooth Complex.ofRealCLM.contDiff
    have hA : IsSpaceTimeSmooth A := hbC_st.mul (IsSpaceTimeSmooth.const _)
    have hA_w : (fun y s ↦ wMainMode cfg μ lam l y s i) =
        fun y s ↦ (2 : ℝ) • (A y s * modeWave cfg.k μ lam l y s).re := by
      ext y s; simp only [wMainMode_apply, smul_eq_mul, A, mul_assoc]
    have hA_wt : (fun y ↦ wMainMode cfg μ lam l y t i) =
        fun y ↦ (2 : ℝ) • (A y t * modeWave cfg.k μ lam l y t).re :=
      funext fun y ↦ congrFun (congrFun hA_w y) t
    have hre_st : IsSpaceTimeSmooth (fun y s ↦ (A y s * modeWave cfg.k μ lam l y s).re) :=
      (hA.mul (isSpaceTimeSmooth_modeWave cfg.k μ lam l)).comp_smooth Complex.reCLM.contDiff
    have htrA := transport_re_modeWave_cancel hA cfg.k hμ lam l x ht
    have htdA : timeDeriv A x t = ((timeDeriv (bAmp cfg μ l) x t : ℝ) : ℂ) *
        beltramiVec cfg.k cfg.A i := by
      have hmul := timeDeriv_mul_local hbC_st
        (IsSpaceTimeSmooth.const (beltramiVec cfg.k cfg.A i)) x ht
      rw [timeDeriv_const, mul_zero, add_zero,
        timeDeriv_ofReal_local (isSpaceTimeSmooth_bAmp cfg μ l) x ht] at hmul
      exact hmul
    have hpdA : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ A y t) x =
        ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A i := fun j ↦ by
      have hbC_x : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (bAmp cfg μ l y t : ℂ)) :=
        hbC_st.isPeriodicSmooth ht
      have hmul := PeriodicPDE.pDeriv_mul j hbC_x.differentiable
        (PeriodicPDE.IsPeriodicSmooth.const (beltramiVec cfg.k cfg.A i)).differentiable x
      rw [congrFun (PeriodicPDE.pDeriv_const j (beltramiVec cfg.k cfg.A i)) x,
        Pi.zero_apply, mul_zero, add_zero,
        pDeriv_ofReal_local j
          ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht).differentiable x] at hmul
      exact hmul
    rw [hA_w, hA_wt,
      timeDeriv_smul (2 : ℝ) ht ((hre_st.contDiffOn_time x).differentiableOn (by simp) t ht)]
    have hsp2 : ∀ j : Fin 3,
        PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) • (A y t * modeWave cfg.k μ lam l y t).re) x =
          (2 : ℝ) * PeriodicPDE.pDeriv j (fun y ↦ (A y t * modeWave cfg.k μ lam l y t).re) x :=
      fun j ↦ by
        have hsm : (fun y ↦ (2 : ℝ) • (A y t * modeWave cfg.k μ lam l y t).re) =
            (2 : ℝ) • fun y ↦ (A y t * modeWave cfg.k μ lam l y t).re := rfl
        rw [hsm, PeriodicPDE.pDeriv_smul j (2 : ℝ) (hre_st.isPeriodicSmooth ht).differentiable]; rfl
    have hmul2 : ∀ a b : ℝ, a * ((2 : ℝ) * b) = (2 : ℝ) * (a * b) := fun _ _ ↦ by ring
    simp_rw [hsp2, smul_eq_mul, hmul2, ← Finset.mul_sum, ← mul_add, htrA, htdA, hpdA]
    congr 3
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [add_mul, Finset.sum_mul]; simp only [mul_assoc]
  have hcorr :
      timeDeriv (fun y s ↦ wCorrMode cfg μ lam l y s i) x t +
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
          PeriodicPDE.pDeriv j (fun y ↦ wCorrMode cfg μ lam l y t i) x =
      invModeFreqNorm cfg.k lam l * (2 : ℝ) *
        (cCross (WithLp.toLp 2 fun r ↦
            timeDeriv (fun y s ↦ PeriodicPDE.pDeriv r (fun z ↦ bAmp cfg μ l z s) y) x t +
              ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
                PeriodicPDE.pDeriv j (fun y ↦
                  PeriodicPDE.pDeriv r (fun z ↦ bAmp cfg μ l z t) y) x)
          (beltramiVec cfg.k cfg.A) i * modeWave cfg.k μ lam l x t).re := by
    let D : Fin 3 → PeriodicPDE.Torus3 → ℝ → ℝ :=
      fun r y s ↦ PeriodicPDE.pDeriv r (fun z ↦ bAmp cfg μ l z s) y
    have hD : ∀ r : Fin 3, IsSpaceTimeSmooth (D r) :=
      fun r ↦ (isSpaceTimeSmooth_bAmp cfg μ l).pDeriv r
    let C : PeriodicPDE.Torus3 → ℝ → ℂ := fun y s ↦
      cCross (PeriodicPDE.pGrad (fun z ↦ bAmp cfg μ l z s) y) (beltramiVec cfg.k cfg.A) i
    have hC_step : ∀ (a b : Fin 3),
        (∀ y s, C y s = (D a y s : ℂ) * beltramiVec cfg.k cfg.A b -
          (D b y s : ℂ) * beltramiVec cfg.k cfg.A a) →
        IsSpaceTimeSmooth C ∧
        timeDeriv C x t + ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
          PeriodicPDE.pDeriv j (fun y ↦ C y t) x =
        ((timeDeriv (D a) x t + ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
            PeriodicPDE.pDeriv j (fun y ↦ D a y t) x : ℝ) : ℂ) * beltramiVec cfg.k cfg.A b -
        ((timeDeriv (D b) x t + ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
            PeriodicPDE.pDeriv j (fun y ↦ D b y t) x : ℝ) : ℂ) * beltramiVec cfg.k cfg.A a :=
      fun a b hCab ↦ by
        have hDa_ofR : IsSpaceTimeSmooth (fun y s ↦ (D a y s : ℂ)) :=
          (hD a).comp_smooth Complex.ofRealCLM.contDiff
        have hDb_ofR : IsSpaceTimeSmooth (fun y s ↦ (D b y s : ℂ)) :=
          (hD b).comp_smooth Complex.ofRealCLM.contDiff
        have hDaC : IsSpaceTimeSmooth (fun y s ↦ (D a y s : ℂ) * beltramiVec cfg.k cfg.A b) :=
          hDa_ofR.mul (IsSpaceTimeSmooth.const _)
        have hDbC : IsSpaceTimeSmooth (fun y s ↦ (D b y s : ℂ) * beltramiVec cfg.k cfg.A a) :=
          hDb_ofR.mul (IsSpaceTimeSmooth.const _)
        have hCeq : C = fun y s ↦ (D a y s : ℂ) * beltramiVec cfg.k cfg.A b -
            (D b y s : ℂ) * beltramiVec cfg.k cfg.A a := by ext y s; exact hCab y s
        refine ⟨hCeq ▸ hDaC.sub hDbC, ?_⟩
        rw [hCeq, timeDeriv_sub ht
          ((hDaC.contDiffOn_time x).differentiableOn (by simp) t ht)
          ((hDbC.contDiffOn_time x).differentiableOn (by simp) t ht),
          timeDeriv_mul_local hDa_ofR (IsSpaceTimeSmooth.const _) x ht,
          timeDeriv_mul_local hDb_ofR (IsSpaceTimeSmooth.const _) x ht,
          timeDeriv_const, timeDeriv_const, mul_zero, mul_zero, add_zero, add_zero,
          timeDeriv_ofReal_local (hD a) x ht, timeDeriv_ofReal_local (hD b) x ht]
        have hpd : ∀ j : Fin 3,
            PeriodicPDE.pDeriv j (fun y ↦ (D a y t : ℂ) * beltramiVec cfg.k cfg.A b -
              (D b y t : ℂ) * beltramiVec cfg.k cfg.A a) x =
            ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ D a y t) x : ℝ) : ℂ) *
              beltramiVec cfg.k cfg.A b -
            ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ D b y t) x : ℝ) : ℂ) *
              beltramiVec cfg.k cfg.A a := fun j ↦ by
          have hsub : (fun y ↦ (D a y t : ℂ) * beltramiVec cfg.k cfg.A b -
                (D b y t : ℂ) * beltramiVec cfg.k cfg.A a) =
              (fun y ↦ (D a y t : ℂ) * beltramiVec cfg.k cfg.A b) -
                (fun y ↦ (D b y t : ℂ) * beltramiVec cfg.k cfg.A a) := rfl
          rw [hsub, PeriodicPDE.pDeriv_sub j (hDaC.isPeriodicSmooth ht).differentiable
            (hDbC.isPeriodicSmooth ht).differentiable, Pi.sub_apply,
            PeriodicPDE.pDeriv_mul j (hDa_ofR.isPeriodicSmooth ht).differentiable
              (PeriodicPDE.IsPeriodicSmooth.const _).differentiable x,
            PeriodicPDE.pDeriv_mul j (hDb_ofR.isPeriodicSmooth ht).differentiable
              (PeriodicPDE.IsPeriodicSmooth.const _).differentiable x,
            congrFun (PeriodicPDE.pDeriv_const j _) x, congrFun (PeriodicPDE.pDeriv_const j _) x,
            Pi.zero_apply, mul_zero, mul_zero, add_zero, add_zero,
            pDeriv_ofReal_local j ((hD a).isPeriodicSmooth ht).differentiable x,
            pDeriv_ofReal_local j ((hD b).isPeriodicSmooth ht).differentiable x]
        simp_rw [hpd, Complex.real_smul, mul_sub, Finset.sum_sub_distrib]
        simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        simp only [mul_assoc]; ring
    have hC_props : IsSpaceTimeSmooth C ∧
        timeDeriv C x t + ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
          PeriodicPDE.pDeriv j (fun y ↦ C y t) x =
        cCross (WithLp.toLp 2 fun r ↦
            timeDeriv (D r) x t + ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
              PeriodicPDE.pDeriv j (fun y ↦ D r y t) x)
          (beltramiVec cfg.k cfg.A) i := by
      fin_cases i
      · dsimp only
        rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, cCross_apply_zero]
        exact hC_step 1 2 fun y s ↦ by simp [C, D, cCross_apply_zero, PeriodicPDE.pGrad_apply]
      · dsimp only
        rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, cCross_apply_one]
        exact hC_step 2 0 fun y s ↦ by simp [C, D, cCross_apply_one, PeriodicPDE.pGrad_apply]
      · dsimp only
        rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, cCross_apply_two]
        exact hC_step 0 1 fun y s ↦ by simp [C, D, cCross_apply_two, PeriodicPDE.pGrad_apply]
    obtain ⟨hC_sm, hC_tr⟩ := hC_props
    have hre_st : IsSpaceTimeSmooth (fun y s ↦ (C y s * modeWave cfg.k μ lam l y s).re) :=
      (hC_sm.mul (isSpaceTimeSmooth_modeWave cfg.k μ lam l)).comp_smooth Complex.reCLM.contDiff
    have hwc_eq : (fun y s ↦ wCorrMode cfg μ lam l y s i) =
        fun y s ↦ (invModeFreqNorm cfg.k lam l * (2 : ℝ)) •
          (C y s * modeWave cfg.k μ lam l y s).re := by
      ext y s; simp only [wCorrMode_apply, smul_eq_mul, C, mul_assoc]
    have hwc_eq_t : (fun y ↦ wCorrMode cfg μ lam l y t i) =
        fun y ↦ (invModeFreqNorm cfg.k lam l * (2 : ℝ)) •
          (C y t * modeWave cfg.k μ lam l y t).re :=
      funext fun y ↦ congrFun (congrFun hwc_eq y) t
    rw [hwc_eq, hwc_eq_t,
      timeDeriv_smul _ ht ((hre_st.contDiffOn_time x).differentiableOn (by simp) t ht)]
    have hsp2 : ∀ j : Fin 3,
        PeriodicPDE.pDeriv j (fun y ↦ (invModeFreqNorm cfg.k lam l * (2 : ℝ)) •
          (C y t * modeWave cfg.k μ lam l y t).re) x =
        (invModeFreqNorm cfg.k lam l * (2 : ℝ)) *
          PeriodicPDE.pDeriv j (fun y ↦ (C y t * modeWave cfg.k μ lam l y t).re) x := fun j ↦ by
      have hsm : (fun y ↦ (invModeFreqNorm cfg.k lam l * (2 : ℝ)) •
            (C y t * modeWave cfg.k μ lam l y t).re) =
          (invModeFreqNorm cfg.k lam l * (2 : ℝ)) •
            fun y ↦ (C y t * modeWave cfg.k μ lam l y t).re := rfl
      rw [hsm, PeriodicPDE.pDeriv_smul j _ (hre_st.isPeriodicSmooth ht).differentiable]; rfl
    have hmul_c : ∀ a b : ℝ, a * (invModeFreqNorm cfg.k lam l * (2 : ℝ) * b) =
        invModeFreqNorm cfg.k lam l * (2 : ℝ) * (a * b) := fun _ _ ↦ by ring
    simp_rw [hsp2, smul_eq_mul, hmul_c, ← Finset.mul_sum, ← mul_add,
      transport_re_modeWave_cancel hC_sm cfg.k hμ lam l x ht, hC_tr]
    rfl
  rw [htd_i]
  simp_rw [hsp_i, mul_add, Finset.sum_add_distrib]
  linarith [hmain, hcorr]

/-- Exact oscillatory transport representation of `transportScalar`: all `λ`-proportional phase
derivatives vanish identically via `transport_modeWave_eq_zero`. -/
theorem transportScalar_eq (cfg : SubstepConfig) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportScalar cfg μ lam x t =
      ∑ l ∈ activeBox cfg μ,
        (2 : ℝ) * ((timeDeriv (betaAmp cfg μ l) x t +
          ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
            PeriodicPDE.pDeriv j (fun y ↦ betaAmp cfg μ l y t) x) *
          (modeWave cfg.k μ lam l x t).re) := by
  have htd_sum : timeDeriv (chiTotal cfg μ lam) x t =
      ∑ l ∈ activeBox cfg μ, timeDeriv (chiMode cfg μ lam l) x t := by
    rw [chiTotal_def]
    exact timeDeriv_finset_sum (activeBox cfg μ) x ht fun l _ ↦
      ((isSpaceTimeSmooth_chiMode cfg μ lam l).contDiffOn_time x).differentiableOn (by simp) t ht
  rw [transportScalar_apply, htd_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hinner :
      inner ℝ ((μ : ℝ)⁻¹ • intVecToReal l) (PeriodicPDE.pGrad (fun y ↦ chiMode cfg μ lam l y t) x) =
        ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) *
          PeriodicPDE.pDeriv j (fun y ↦ chiMode cfg μ lam l y t) x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, PeriodicPDE.pGrad_apply, mul_comm]
  rw [hinner]
  let A : PeriodicPDE.Torus3 → ℝ → ℂ := fun y s ↦ (betaAmp cfg μ l y s : ℂ)
  have hA : IsSpaceTimeSmooth A :=
    (isSpaceTimeSmooth_betaAmp cfg μ l).comp_smooth Complex.ofRealCLM.contDiff
  have hre_st : IsSpaceTimeSmooth (fun y s ↦ (A y s * modeWave cfg.k μ lam l y s).re) :=
    (hA.mul (isSpaceTimeSmooth_modeWave cfg.k μ lam l)).comp_smooth Complex.reCLM.contDiff
  have hchi_eq : chiMode cfg μ lam l =
      fun y s ↦ (2 : ℝ) • (A y s * modeWave cfg.k μ lam l y s).re := by
    ext y s; simp only [chiMode_apply, smul_eq_mul, A, Complex.re_ofReal_mul]
  rw [hchi_eq,
    timeDeriv_smul (2 : ℝ) ht ((hre_st.contDiffOn_time x).differentiableOn (by simp) t ht)]
  dsimp only
  have hsp2 : ∀ j : Fin 3,
      PeriodicPDE.pDeriv j (fun y ↦ (2 : ℝ) • (A y t * modeWave cfg.k μ lam l y t).re) x =
        (2 : ℝ) * PeriodicPDE.pDeriv j (fun y ↦ (A y t * modeWave cfg.k μ lam l y t).re) x :=
    fun j ↦ by
      have hsm : (fun y ↦ (2 : ℝ) • (A y t * modeWave cfg.k μ lam l y t).re) =
          (2 : ℝ) • fun y ↦ (A y t * modeWave cfg.k μ lam l y t).re := rfl
      rw [hsm, PeriodicPDE.pDeriv_smul j (2 : ℝ) (hre_st.isPeriodicSmooth ht).differentiable]; rfl
  have hmul2 : ∀ a b : ℝ, a * ((2 : ℝ) * b) = (2 : ℝ) * (a * b) := fun _ _ ↦ by ring
  simp_rw [hsp2, smul_eq_mul, hmul2, ← Finset.mul_sum, ← mul_add,
    transport_re_modeWave_cancel hA cfg.k hμ lam l x ht]
  congr 1
  rw [timeDeriv_ofReal_local (isSpaceTimeSmooth_betaAmp cfg μ l) x ht]
  have hpdA : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ A y t) x =
      ((PeriodicPDE.pDeriv (F := ℝ) j (fun y ↦ betaAmp cfg μ l y t) x : ℝ) : ℂ) := fun j ↦
    pDeriv_ofReal_local j ((isSpaceTimeSmooth_betaAmp cfg μ l).isPeriodicSmooth ht).differentiable x
  simp_rw [hpdA, Complex.real_smul, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_add, Complex.re_ofReal_mul]

end Papers.arxiv_1511_03448
