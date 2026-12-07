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

public import Papers.arxiv_1511_03448.SubstepBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generic Single-Direction Convex Integration Substep: Amplitude, Correction, and Error Bounds

This module completes the uniform `C^m`, fractional `C^{m,α}`, `C^0`, and `C^{0,α}` estimates for
a single-direction convex integration substep on top of `SubstepBounds`:

1. **Amplitude and transport bounds**: `C^m` and Hölder-interpolated `C^{m,α}` bounds on composed
   lattice cutoffs `latticeCutoff l (μ • v)`, velocity and temperature amplitudes `bAmp`,
   `betaAmp`, and their transport derivatives `(∂_t + (l / μ) · ∇) bAmp`,
   `(∂_t + (l / μ) · ∇) betaAmp` (Lemmas 6.1, 9.1, and 12.1).
2. **Perturbation and correction bounds**: sharp supremum bounds on `wMain` and `chiTotal`,
   together with `C^0` and `C^{0,α}` bounds on the divergence-free correction `wCorr`
   (Lemmas 6.2, 9.2, and 12.2).
3. **Non-Schauder stress and flux error bounds**: supremum bounds on `errMat`, the cross stress
   error, and the flux error (Lemmas 6.5–6.6, 6.9, 9.5–9.6, 9.9, 12.5–12.6, and 12.9).

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Topology

/-! ### Part 1: Uniform `C^r` Amplitude and Transport Bounds -/

private theorem stDerivSeminorm_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {F G : PeriodicPDE.Torus3 → ℝ → E}
    (h : ∀ x : PeriodicPDE.Torus3, ∀ t ∈ Set.Icc (0 : ℝ) 1, F x t = G x t) :
    stDerivSeminorm m F = stDerivSeminorm m G := by
  rw [stDerivSeminorm_def, stDerivSeminorm_def]
  congr 1; funext ⟨t, ht⟩; congr 1; funext x; exact h x t ht

private theorem isSpaceTimeSmooth_bilin {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : E₁ →L[ℝ] E₂ →L[ℝ] G) {F : PeriodicPDE.Torus3 → ℝ → E₁}
    {H : PeriodicPDE.Torus3 → ℝ → E₂} (hF : IsSpaceTimeSmooth F) (hH : IsSpaceTimeSmooth H) :
    IsSpaceTimeSmooth (fun x t ↦ B (F x t) (H x t)) :=
  (isSpaceTimeSmooth_iff _).mpr <| B.isBoundedBilinearMap.contDiff.comp_contDiffOn
    (((isSpaceTimeSmooth_iff _).mp hF).prodMk ((isSpaceTimeSmooth_iff _).mp hH))

private theorem isSpaceTimeSmooth_outerProd {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ outerProd (u x t) (v x t)) :=
  (isSpaceTimeSmooth_iff _).mpr <| contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ by
    simpa [outerProd_apply] using (isSpaceTimeSmooth_iff _).mp
      ((hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).mul
        (hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff))

private theorem stDerivSeminorm_bilin_bound {E₁ E₂ G : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (B : E₁ →L[ℝ] E₂ →L[ℝ] G) (j : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E₁}
    {H : PeriodicPDE.Torus3 → ℝ → E₂} (hF : IsSpaceTimeSmooth F) (hH : IsSpaceTimeSmooth H)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hFA : ∀ k ≤ j, stDerivSeminorm k F ≤ A) (hHM : ∀ k ≤ j, stDerivSeminorm k H ≤ M) :
    stDerivSeminorm j (fun x t ↦ B (F x t) (H x t)) ≤ (1 + ‖B‖) * (2 ^ j : ℝ) * A * M := by
  have hsum : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
      stDerivSeminorm k F * stDerivSeminorm (j - k) H ≤ (2 ^ j : ℝ) * A * M := by
    calc _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * A * M :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hFA k hkj) (Nat.cast_nonneg _))
              (hHM (j - k) (Nat.sub_le j k)) (stDerivSeminorm_nonneg _ _) (by positivity)
      _ = (∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ)) * (A * M) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (2 ^ j : ℝ) * A * M := by
          have hbin : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) = (2 ^ j : ℝ) := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hbin]; ring
  exact (stDerivSeminorm_bilin_le B j hF hH).trans
    ((mul_le_mul_of_nonneg_left hsum (norm_nonneg B)).trans <| by
      nlinarith [norm_nonneg B, show 0 ≤ (2 ^ j : ℝ) * A * M by positivity])

private theorem stDerivSeminorm_comp_scaled_v_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (cfg : SubstepConfig) (r : ℕ) {g : Vec3 → E} (hg : ContDiff ℝ ∞ g)
    {C_g : ℝ} (hCg : ∀ i ≤ r, ∀ w : Vec3, ‖iteratedFDeriv ℝ i g w‖ ≤ C_g)
    {μ : ℕ} (hμ : 1 ≤ μ) :
    stDerivSeminorm r (fun x t ↦ g ((μ : ℝ) • cfg.v x t)) ≤
      (r.factorial : ℝ) * C_g * (1 + stCmNorm r cfg.v) ^ r * (μ : ℝ) ^ r := by
  set M : ℝ := 1 + stCmNorm r cfg.v
  set D : ℝ := (μ : ℝ) * M
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hM1 : 1 ≤ M := by linarith [stCmNorm_nonneg r cfg.v]
  have hD1 : 1 ≤ D := by nlinarith
  have hsm : IsSpaceTimeSmooth (fun x t ↦ g ((μ : ℝ) • cfg.v x t)) :=
    (cfg.hv.const_smul (μ : ℝ)).comp_smooth hg
  refine (stDerivSeminorm_le_iff r hsm).mpr fun t ht ↦
    (PeriodicPDE.derivSeminorm_le_iff ((hsm.isPeriodicSmooth ht).contDiff r)).mpr fun x ↦ ?_
  have hlift : PeriodicPDE.lift (fun y ↦ g ((μ : ℝ) • cfg.v y t)) =
      g ∘ PeriodicPDE.lift (fun y ↦ (μ : ℝ) • cfg.v y t) := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hlift]
  have hf_cd : ContDiff ℝ ∞ (PeriodicPDE.lift fun y ↦ (μ : ℝ) • cfg.v y t) :=
    (PeriodicPDE.isPeriodicSmooth_iff _).mp ((cfg.hv.const_smul (μ : ℝ)).isPeriodicSmooth ht)
  have hD_bound : ∀ i : ℕ, 1 ≤ i → i ≤ r →
      ‖iteratedFDeriv ℝ i (PeriodicPDE.lift fun y ↦ (μ : ℝ) • cfg.v y t) x‖ ≤ D ^ i :=
    fun i hi1 hir ↦ by
      have h1 := PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm
        (((cfg.hv.const_smul (μ : ℝ)).isPeriodicSmooth ht).contDiff i) x
      have h2 := PeriodicPDE.derivSeminorm_smul (μ : ℝ) ((cfg.hv.isPeriodicSmooth ht).contDiff i)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg μ)] at h2
      have h3 : PeriodicPDE.derivSeminorm i (fun y ↦ cfg.v y t) ≤ M :=
        ((derivSeminorm_le_stDerivSeminorm i cfg.hv ht).trans
          (stDerivSeminorm_le_stCmNorm hir cfg.v)).trans (by linarith)
      exact (h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg μ)))).trans
        (le_self_pow₀ hD1 (by omega))
  have hcomp := norm_iteratedFDeriv_comp_le hg hf_cd (by exact_mod_cast le_top) x
    (fun i hi ↦ hCg i hi _) hD_bound
  rw [show D ^ r = M ^ r * (μ : ℝ) ^ r by simp only [D, mul_pow]; ring] at hcomp; linarith

/-- Uniform `C^r` derivative seminorm bound on the composed lattice cutoffs `α_l(μ v)`. -/
theorem exists_stDerivSeminorm_latticeCutoff_comp_le (cfg : SubstepConfig) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stDerivSeminorm r (fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t)) ≤ C * (μ : ℝ) ^ r := by
  choose c hc0 hc using exists_bound_iteratedFDeriv_latticeCutoff
  set Cg : ℝ := 1 + ∑ i ∈ Finset.range (r + 1), c i
  have hCg_pos : 0 < Cg := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (r + 1)) ↦ hc0 i]
  have hM_pos : 0 < 1 + stCmNorm r cfg.v := by linarith [stCmNorm_nonneg r cfg.v]
  refine ⟨(r.factorial : ℝ) * Cg * (1 + stCmNorm r cfg.v) ^ r, by positivity, fun μ hμ l ↦
    stDerivSeminorm_comp_scaled_v_le cfg r (contDiff_latticeCutoff l) (fun i hi w ↦
      (hc i l w).trans <| (Finset.single_le_sum (fun j _ ↦ hc0 j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (by linarith)) hμ⟩

private theorem exists_stDerivSeminorm_fderiv_latticeCutoff_comp_le (cfg : SubstepConfig) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stDerivSeminorm r (fun x t ↦ fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t)) ≤
        C * (μ : ℝ) ^ r := by
  choose c hc0 hc using exists_bound_iteratedFDeriv_latticeCutoff
  set Cg : ℝ := 1 + ∑ i ∈ Finset.range (r + 1), c (i + 1)
  have hCg_pos : 0 < Cg := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (r + 1)) ↦ hc0 (i + 1)]
  have hM_pos : 0 < 1 + stCmNorm r cfg.v := by linarith [stCmNorm_nonneg r cfg.v]
  refine ⟨(r.factorial : ℝ) * Cg * (1 + stCmNorm r cfg.v) ^ r, by positivity, fun μ hμ l ↦
    stDerivSeminorm_comp_scaled_v_le cfg r
      ((contDiff_latticeCutoff l).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
      (fun i hi w ↦ by
        rw [show ‖iteratedFDeriv ℝ i (fderiv ℝ (latticeCutoff l)) w‖ =
            ‖iteratedFDeriv ℝ (i + 1) (latticeCutoff l) w‖ by
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]]
        exact (hc (i + 1) l w).trans <| (Finset.single_le_sum (fun j _ ↦ hc0 (j + 1))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans (by linarith)) hμ⟩

private theorem exists_stCmNorm_cutoff_mul_le (cfg : SubstepConfig)
    {f : PeriodicPDE.Torus3 → ℝ → ℝ} (hf : IsSpaceTimeSmooth f) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stCmNorm r (fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t) * f x t) ≤ C * (μ : ℝ) ^ r := by
  choose c hc_pos hc using exists_stDerivSeminorm_latticeCutoff_comp_le cfg
  set Cα : ℝ := ∑ k ∈ Finset.range (r + 1), c k
  have hCα_pos : 0 < Cα :=
    Finset.sum_pos (fun k _ ↦ hc_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  set Mf : ℝ := 1 + stCmNorm r f
  have hMf_pos : 0 < Mf := by linarith [stCmNorm_nonneg r f]
  set B : ℝ := 1 + ‖ContinuousLinearMap.mul ℝ ℝ‖
  refine ⟨(r + 1 : ℝ) * B * (2 ^ r : ℝ) * Cα * Mf, by positivity, fun μ hμ l ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hα_sm : IsSpaceTimeSmooth (fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t)) :=
    (cfg.hv.const_smul (μ : ℝ)).comp_smooth (contDiff_latticeCutoff l)
  rw [stCmNorm_def]
  calc ∑ j ∈ Finset.range (r + 1),
        stDerivSeminorm j (fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t) * f x t)
      ≤ ∑ _j ∈ Finset.range (r + 1), B * (2 ^ r : ℝ) * Cα * Mf * (μ : ℝ) ^ r :=
        Finset.sum_le_sum fun j hj ↦ by
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h := stDerivSeminorm_bilin_bound (ContinuousLinearMap.mul ℝ ℝ) j hα_sm hf
            (by positivity : 0 ≤ Cα * (μ : ℝ) ^ r) hMf_pos.le
            (fun k hk ↦ (hc k μ hμ l).trans <| mul_le_mul
              (Finset.single_le_sum (fun m _ ↦ (hc_pos m).le)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hjr))))
              (pow_le_pow_right₀ hμ1 (hk.trans hjr)) (by positivity) hCα_pos.le)
            (fun k hk ↦ (stDerivSeminorm_le_stCmNorm (hk.trans hjr) f).trans (by linarith))
          have h2 : (2 ^ j : ℝ) ≤ (2 ^ r : ℝ) := pow_le_pow_right₀ (by norm_num) hjr
          calc _ ≤ B * (2 ^ j : ℝ) * (Cα * (μ : ℝ) ^ r) * Mf := h
            _ ≤ B * (2 ^ r : ℝ) * (Cα * (μ : ℝ) ^ r) * Mf := by gcongr
            _ = B * (2 ^ r : ℝ) * Cα * Mf * (μ : ℝ) ^ r := by ring
    _ = (r + 1 : ℝ) * B * (2 ^ r : ℝ) * Cα * Mf * (μ : ℝ) ^ r := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform `C^r` bound on velocity amplitudes `bAmp cfg μ l`. -/
theorem exists_stCmNorm_bAmp_le (cfg : SubstepConfig) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stCmNorm r (bAmp cfg μ l) ≤ C * (μ : ℝ) ^ r := by
  simpa only [bAmp_def] using exists_stCmNorm_cutoff_mul_le cfg cfg.ha r

/-- Uniform `C^r` bound on temperature amplitudes `betaAmp cfg μ l`. -/
theorem exists_stCmNorm_betaAmp_le (cfg : SubstepConfig) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stCmNorm r (betaAmp cfg μ l) ≤ C * (μ : ℝ) ^ r := by
  simpa only [betaAmp_def] using exists_stCmNorm_cutoff_mul_le cfg cfg.hβ r

private theorem abs_inv_mul_coord_le_of_mem_activeBox (cfg : SubstepConfig) {μ : ℕ} (hμ : 1 ≤ μ)
    {l : Fin 3 → ℤ} (hl : l ∈ activeBox cfg μ) (j : Fin 3) :
    |(μ : ℝ)⁻¹ * (l j : ℝ)| ≤ stSupNorm cfg.v + 2 := by
  rw [activeBox_def, mem_latticeBox_iff] at hl
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (μ : ℝ) * stSupNorm cfg.v + 1 by
    linarith [mul_nonneg hμ_pos.le (stSupNorm_nonneg cfg.v)])
  have h1 : -((⌈(μ : ℝ) * stSupNorm cfg.v + 1⌉₊ : ℕ) : ℝ) ≤ (l j : ℝ) := by
    exact_mod_cast (hl j).1
  have h2 : (l j : ℝ) ≤ ((⌈(μ : ℝ) * stSupNorm cfg.v + 1⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (hl j).2
  have hlj : |(l j : ℝ)| ≤ (μ : ℝ) * stSupNorm cfg.v + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_inv, abs_of_pos hμ_pos]
  calc (μ : ℝ)⁻¹ * |(l j : ℝ)| ≤ (μ : ℝ)⁻¹ * ((μ : ℝ) * stSupNorm cfg.v + 2) :=
        mul_le_mul_of_nonneg_left hlj (inv_nonneg.mpr hμ_pos.le)
    _ = stSupNorm cfg.v + 2 * (μ : ℝ)⁻¹ := by field_simp [hμ_pos.ne']
    _ ≤ stSupNorm cfg.v + 2 := by linarith [inv_le_one_of_one_le₀ hμ1]

private theorem stDerivSeminorm_transportOp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cfg : SubstepConfig) (j : ℕ) {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    {μ : ℕ} (hμ : 1 ≤ μ) {l : Fin 3 → ℤ} (hl : l ∈ activeBox cfg μ) :
    stDerivSeminorm j (transportOp μ l F) ≤
      stDerivSeminorm j (timeDeriv F) +
        3 * (stSupNorm cfg.v + 2) * stDerivSeminorm (j + 1) F := by
  refine (stDerivSeminorm_le_iff j (isSpaceTimeSmooth_transportOp μ l hF)).mpr fun t ht ↦ ?_
  have h1 := (hF.timeDeriv.isPeriodicSmooth ht).contDiff j
  have h2 : ContDiff ℝ j (PeriodicPDE.lift fun x ↦
      ∑ i : Fin 3, ((μ : ℝ)⁻¹ * (l i : ℝ)) • PeriodicPDE.pDeriv i (fun y ↦ F y t) x) :=
    (isPeriodicSmooth_finset_sum Finset.univ fun i _ ↦
      ((hF.isPeriodicSmooth ht).pDeriv i).smul _).contDiff j
  have hfun : (fun x ↦ transportOp μ l F x t) =
      (fun x ↦ timeDeriv F x t) +
        fun x ↦ ∑ i : Fin 3, ((μ : ℝ)⁻¹ * (l i : ℝ)) • PeriodicPDE.pDeriv i (fun y ↦ F y t) x := by
    ext x; exact transportOp_apply μ l F x t
  rw [hfun]
  refine (PeriodicPDE.derivSeminorm_add_le h1 h2).trans (add_le_add
    (derivSeminorm_le_stDerivSeminorm j hF.timeDeriv ht) ?_)
  refine (derivSeminorm_finset_sum_le j Finset.univ fun i _ ↦
    (((hF.isPeriodicSmooth ht).pDeriv i).smul _).contDiff j).trans ?_
  calc ∑ i : Fin 3, PeriodicPDE.derivSeminorm j
        (((μ : ℝ)⁻¹ * (l i : ℝ)) • PeriodicPDE.pDeriv i (fun y ↦ F y t))
      ≤ ∑ _i : Fin 3, (stSupNorm cfg.v + 2) * stDerivSeminorm (j + 1) F :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [PeriodicPDE.derivSeminorm_smul _ (((hF.isPeriodicSmooth ht).pDeriv i).contDiff j),
            Real.norm_eq_abs]
          exact mul_le_mul (abs_inv_mul_coord_le_of_mem_activeBox cfg hμ hl i)
            ((PeriodicPDE.derivSeminorm_pDeriv_le j i
              ((hF.isPeriodicSmooth ht).contDiff (j + 1))).trans
              (derivSeminorm_le_stDerivSeminorm (j + 1) hF ht))
            (PeriodicPDE.derivSeminorm_nonneg _ _) (by linarith [stSupNorm_nonneg cfg.v])
    _ = 3 * (stSupNorm cfg.v + 2) * stDerivSeminorm (j + 1) F := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem transportOp_latticeCutoff_comp_eq (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    transportOp μ l (fun y s ↦ latticeCutoff l ((μ : ℝ) • cfg.v y s)) x t =
      (μ : ℝ) * fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t)
        (transportOp μ l cfg.v x t) := by
  have hcd := (contDiff_latticeCutoff l).differentiable (by simp)
  have htd : timeDeriv (fun y s ↦ latticeCutoff l ((μ : ℝ) • cfg.v y s)) x t =
      fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t) ((μ : ℝ) • timeDeriv cfg.v x t) := by
    simp only [timeDeriv_apply]
    exact ((hcd _).hasFDerivAt.comp_hasDerivWithinAt t
      ((diffWithin_time cfg.hv x ht).hasDerivWithinAt.const_smul (μ : ℝ))).derivWithin
      ((uniqueDiffOn_Icc zero_lt_one) t ht)
  have hsp : ∀ j : Fin 3, PeriodicPDE.pDeriv j
      (fun y ↦ latticeCutoff l ((μ : ℝ) • cfg.v y t)) x =
      fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t)
        ((μ : ℝ) • PeriodicPDE.pDeriv j (fun y ↦ cfg.v y t) x) := fun j ↦ by
    rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
    have hlift : PeriodicPDE.lift (fun y ↦ latticeCutoff l ((μ : ℝ) • cfg.v y t)) =
        latticeCutoff l ∘ ((μ : ℝ) • PeriodicPDE.lift (fun y ↦ cfg.v y t)) := by
      ext y; simp [PeriodicPDE.lift_apply]
    have hcomp := (hcd _).hasFDerivAt.comp (PeriodicPDE.torusRepr x)
      (((cfg.hv.isPeriodicSmooth ht).differentiable _).hasFDerivAt.const_smul (μ : ℝ))
    rw [hlift, hcomp.fderiv]; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_torusRepr]
  rw [transportOp_apply, htd, transportOp_apply, map_add, map_sum, mul_add, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul, hsp]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem exists_stDerivSeminorm_transportOp_cutoff_le (cfg : SubstepConfig) (j : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l ∈ activeBox cfg μ,
      stDerivSeminorm j (transportOp μ l fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t)) ≤
        C * (μ : ℝ) ^ (j + 1) := by
  choose c hc_pos hc using exists_stDerivSeminorm_fderiv_latticeCutoff_comp_le cfg
  set Cα : ℝ := ∑ k ∈ Finset.range (j + 1), c k
  have hCα_pos : 0 < Cα :=
    Finset.sum_pos (fun k _ ↦ hc_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
  set Mv : ℝ := 1 + stCmNorm j (timeDeriv cfg.v) +
    3 * (stSupNorm cfg.v + 2) * stCmNorm (j + 1) cfg.v
  have hMv_pos : 0 < Mv := by
    have := stCmNorm_nonneg j (timeDeriv cfg.v); have := stCmNorm_nonneg (j + 1) cfg.v
    have := stSupNorm_nonneg cfg.v; nlinarith
  set ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] Vec3 →L[ℝ] ℝ := ContinuousLinearMap.id ℝ (Vec3 →L[ℝ] ℝ)
  set C : ℝ := (1 + ‖ev‖) * (2 ^ j : ℝ) * Cα * Mv
  refine ⟨C, by positivity, fun μ hμ l hl ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  rw [stDerivSeminorm_congr_Icc j fun x t ht ↦ transportOp_latticeCutoff_comp_eq cfg μ l x ht]
  have hD_sm : IsSpaceTimeSmooth (fun x t ↦ fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t)) :=
    (cfg.hv.const_smul (μ : ℝ)).comp_smooth
      ((contDiff_latticeCutoff l).fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hV_sm := isSpaceTimeSmooth_transportOp μ l cfg.hv
  have hprod_sm := isSpaceTimeSmooth_bilin ev hD_sm hV_sm
  have hsmul := stDerivSeminorm_smul j (μ : ℝ) hprod_sm
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) μ)] at hsmul
  rw [show (fun x t ↦ (μ : ℝ) * fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t)
      (transportOp μ l cfg.v x t)) = fun x t ↦ (μ : ℝ) •
      ev (fderiv ℝ (latticeCutoff l) ((μ : ℝ) • cfg.v x t)) (transportOp μ l cfg.v x t) from rfl,
    hsmul, pow_succ', show C * ((μ : ℝ) * (μ : ℝ) ^ j) = (μ : ℝ) * (C * (μ : ℝ) ^ j) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg μ)
  have hb := stDerivSeminorm_bilin_bound ev j hD_sm hV_sm (by positivity : 0 ≤ Cα * (μ : ℝ) ^ j)
    hMv_pos.le
    (fun k hk ↦ (hc k μ hμ l).trans <| mul_le_mul
      (Finset.single_le_sum (fun m _ ↦ (hc_pos m).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      (pow_le_pow_right₀ hμ1 hk) (by positivity) hCα_pos.le)
    (fun k hk ↦ by
      have := stDerivSeminorm_transportOp_le cfg k cfg.hv hμ hl
      have := stDerivSeminorm_le_stCmNorm hk (timeDeriv cfg.v)
      have := stDerivSeminorm_le_stCmNorm (Nat.add_le_add_right hk 1) cfg.v
      have := stSupNorm_nonneg cfg.v; nlinarith)
  linarith [show (1 + ‖ev‖) * (2 ^ j : ℝ) * (Cα * (μ : ℝ) ^ j) * Mv = C * (μ : ℝ) ^ j by
    simp only [C]; ring]

private theorem exists_stCmNorm_transportOp_cutoff_mul_le (cfg : SubstepConfig)
    {f : PeriodicPDE.Torus3 → ℝ → ℝ} (hf : IsSpaceTimeSmooth f) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l ∈ activeBox cfg μ,
      stCmNorm r (transportOp μ l fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t) * f x t) ≤
        C * (μ : ℝ) ^ (r + 1) := by
  choose cα hcα_pos hcα using exists_stDerivSeminorm_latticeCutoff_comp_le cfg
  choose ct hct_pos hct using exists_stDerivSeminorm_transportOp_cutoff_le cfg
  set Cα : ℝ := ∑ k ∈ Finset.range (r + 1), cα k
  set Ct : ℝ := ∑ k ∈ Finset.range (r + 1), ct k
  have hCα_pos : 0 < Cα :=
    Finset.sum_pos (fun k _ ↦ hcα_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  have hCt_pos : 0 < Ct :=
    Finset.sum_pos (fun k _ ↦ hct_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  set Mf : ℝ := 1 + stCmNorm r f + stCmNorm r (timeDeriv f) +
    3 * (stSupNorm cfg.v + 2) * stCmNorm (r + 1) f
  have hMf_pos : 0 < Mf := by
    have := stCmNorm_nonneg r f; have := stCmNorm_nonneg r (timeDeriv f)
    have := stCmNorm_nonneg (r + 1) f; have := stSupNorm_nonneg cfg.v; nlinarith
  set B : ℝ := 1 + ‖ContinuousLinearMap.mul ℝ ℝ‖
  set C : ℝ := (r + 1 : ℝ) * B * (2 ^ r : ℝ) * (Ct + Cα) * Mf
  refine ⟨C, by positivity, fun μ hμ l hl ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hα_sm : IsSpaceTimeSmooth (fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t)) :=
    (cfg.hv.const_smul (μ : ℝ)).comp_smooth (contDiff_latticeCutoff l)
  have htα_sm := isSpaceTimeSmooth_transportOp μ l hα_sm
  have htf_sm := isSpaceTimeSmooth_transportOp μ l hf
  rw [stCmNorm_def]
  calc ∑ j ∈ Finset.range (r + 1),
        stDerivSeminorm j (transportOp μ l fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t) * f x t)
      ≤ ∑ _j ∈ Finset.range (r + 1), B * (2 ^ r : ℝ) * (Ct + Cα) * Mf * (μ : ℝ) ^ (r + 1) :=
        Finset.sum_le_sum fun j hj ↦ by
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h2 : (2 ^ j : ℝ) ≤ (2 ^ r : ℝ) := pow_le_pow_right₀ (by norm_num) hjr
          rw [stDerivSeminorm_congr_Icc j fun x t ht ↦ transportOp_mul μ l hα_sm hf x ht]
          refine (stDerivSeminorm_add_le j (htα_sm.mul hf) (hα_sm.mul htf_sm)).trans ?_
          have hb1 : stDerivSeminorm j (fun x t ↦
                transportOp μ l (fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t)) x t * f x t) ≤
              B * (2 ^ j : ℝ) * (Ct * (μ : ℝ) ^ (r + 1)) * Mf :=
            stDerivSeminorm_bilin_bound (ContinuousLinearMap.mul ℝ ℝ) j htα_sm hf
              (by positivity : 0 ≤ Ct * (μ : ℝ) ^ (r + 1)) hMf_pos.le
              (fun k hk ↦ (hct k μ hμ l hl).trans <| mul_le_mul
                (Finset.single_le_sum (fun m _ ↦ (hct_pos m).le)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hjr))))
                (pow_le_pow_right₀ hμ1 (Nat.add_le_add_right (hk.trans hjr) 1))
                (by positivity) hCt_pos.le)
              (fun k hk ↦ by
                have := stDerivSeminorm_le_stCmNorm (hk.trans hjr) f
                have := stCmNorm_nonneg r (timeDeriv f); have := stCmNorm_nonneg (r + 1) f
                have := stSupNorm_nonneg cfg.v; nlinarith)
          have hb2 : stDerivSeminorm j (fun x t ↦
                latticeCutoff l ((μ : ℝ) • cfg.v x t) * transportOp μ l f x t) ≤
              B * (2 ^ j : ℝ) * (Cα * (μ : ℝ) ^ (r + 1)) * Mf :=
            stDerivSeminorm_bilin_bound (ContinuousLinearMap.mul ℝ ℝ) j hα_sm htf_sm
              (by positivity : 0 ≤ Cα * (μ : ℝ) ^ (r + 1)) hMf_pos.le
              (fun k hk ↦ (hcα k μ hμ l).trans <| mul_le_mul
                (Finset.single_le_sum (fun m _ ↦ (hcα_pos m).le)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hjr))))
                (pow_le_pow_right₀ hμ1 ((hk.trans hjr).trans (Nat.le_succ r)))
                (by positivity) hCα_pos.le)
              (fun k hk ↦ by
                have := stDerivSeminorm_transportOp_le cfg k hf hμ hl
                have := stDerivSeminorm_le_stCmNorm (hk.trans hjr) (timeDeriv f)
                have := stDerivSeminorm_le_stCmNorm (Nat.add_le_add_right (hk.trans hjr) 1) f
                have := stCmNorm_nonneg r f; have := stSupNorm_nonneg cfg.v; nlinarith)
          have h1' : B * (2 ^ j : ℝ) * (Ct * (μ : ℝ) ^ (r + 1)) * Mf ≤
              B * (2 ^ r : ℝ) * Ct * Mf * (μ : ℝ) ^ (r + 1) := by
            calc _ ≤ B * (2 ^ r : ℝ) * (Ct * (μ : ℝ) ^ (r + 1)) * Mf := by gcongr
              _ = _ := by ring
          have h2' : B * (2 ^ j : ℝ) * (Cα * (μ : ℝ) ^ (r + 1)) * Mf ≤
              B * (2 ^ r : ℝ) * Cα * Mf * (μ : ℝ) ^ (r + 1) := by
            calc _ ≤ B * (2 ^ r : ℝ) * (Cα * (μ : ℝ) ^ (r + 1)) * Mf := by gcongr
              _ = _ := by ring
          have hsum_eq : B * (2 ^ r : ℝ) * Ct * Mf * (μ : ℝ) ^ (r + 1) +
              B * (2 ^ r : ℝ) * Cα * Mf * (μ : ℝ) ^ (r + 1) =
              B * (2 ^ r : ℝ) * (Ct + Cα) * Mf * (μ : ℝ) ^ (r + 1) := by ring
          linarith
    _ = C * (μ : ℝ) ^ (r + 1) := by simp [C, Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform `C^r` bound on transported velocity amplitudes `(∂_t + (l/μ)·∇) bAmp`. -/
theorem exists_stCmNorm_transport_bAmp_le (cfg : SubstepConfig) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l ∈ activeBox cfg μ,
      stCmNorm r (transportOp μ l (bAmp cfg μ l)) ≤ C * (μ : ℝ) ^ (r + 1) := by
  simpa only [bAmp_def] using exists_stCmNorm_transportOp_cutoff_mul_le cfg cfg.ha r

/-- Uniform `C^r` bound on transported temperature amplitudes `(∂_t + (l/μ)·∇) betaAmp`. -/
theorem exists_stCmNorm_transport_betaAmp_le (cfg : SubstepConfig) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l ∈ activeBox cfg μ,
      stCmNorm r (transportOp μ l (betaAmp cfg μ l)) ≤ C * (μ : ℝ) ^ (r + 1) := by
  simpa only [betaAmp_def] using exists_stCmNorm_transportOp_cutoff_mul_le cfg cfg.hβ r

private theorem stHolderNorm_le_of_stCmNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    {C₀ C₁ R p : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hR : 1 ≤ R)
    (h0 : stCmNorm m F ≤ C₀ * R ^ p)
    (h1 : stDerivSeminorm (m + 1) F ≤ C₁ * R ^ (p + 1)) :
    stHolderNorm m α F ≤ (C₀ + (2 * C₀) ^ (1 - α) * C₁ ^ α) * R ^ (p + α) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcm : stCmNorm m F ≤ C₀ * R ^ (p + α) :=
    h0.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hC₀)
  have hsemi : stHolderSeminorm m α F ≤ (2 * C₀) ^ (1 - α) * C₁ ^ α * R ^ (p + α) :=
    (stHolderSeminorm_le_iff m hα0 hα1 hF).mpr fun t ht ↦ by
      have hint := PeriodicPDE.holderSeminorm_le_rpow_mul_rpow (m := m) hα0 hα1
        ((hF.isPeriodicSmooth ht).contDiff (m + 1))
      have hm_le : 2 * PeriodicPDE.derivSeminorm m (fun x ↦ F x t) ≤ (2 * C₀) * R ^ p := by
        have hdm := (derivSeminorm_le_stDerivSeminorm m hF ht).trans
          ((stDerivSeminorm_le_stCmNorm le_rfl F).trans h0)
        linarith
      have hm1_le : PeriodicPDE.derivSeminorm (m + 1) (fun x ↦ F x t) ≤ C₁ * R ^ (p + 1) :=
        (derivSeminorm_le_stDerivSeminorm (m + 1) hF ht).trans h1
      calc PeriodicPDE.holderSeminorm m α (fun x ↦ F x t)
          ≤ ((2 * C₀) * R ^ p) ^ (1 - α) * (C₁ * R ^ (p + 1)) ^ α :=
            hint.trans <| mul_le_mul
              (Real.rpow_le_rpow (mul_nonneg zero_le_two (PeriodicPDE.derivSeminorm_nonneg m _))
                hm_le (by linarith))
              (Real.rpow_le_rpow (PeriodicPDE.derivSeminorm_nonneg (m + 1) _) hm1_le hα0)
              (Real.rpow_nonneg (PeriodicPDE.derivSeminorm_nonneg (m + 1) _) α)
              (Real.rpow_nonneg (by positivity) (1 - α))
        _ = (2 * C₀) ^ (1 - α) * C₁ ^ α * ((R ^ p) ^ (1 - α) * (R ^ (p + 1)) ^ α) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
              Real.mul_rpow hC₁ (Real.rpow_nonneg hR_pos.le _)]; ring
        _ = (2 * C₀) ^ (1 - α) * C₁ ^ α * R ^ (p + α) := by
            rw [← Real.rpow_mul hR_pos.le, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos]
            congr 2; ring
  rw [stHolderNorm_def]
  exact (add_le_add hcm hsemi).trans_eq (by ring)

/-- Uniform fractional `C^{m,α}` Hölder bound on velocity amplitudes `bAmp cfg μ l`
(Lemmas 6.1, 9.1, and 12.1): `‖bAmp‖_{m+α} ≤ C μ^{m+α}`. -/
theorem exists_stHolderNorm_bAmp_le (cfg : SubstepConfig) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stHolderNorm m α (bAmp cfg μ l) ≤ C * (μ : ℝ) ^ ((m : ℝ) + α) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_stCmNorm_bAmp_le cfg m
  obtain ⟨C₁, hC₁, h1⟩ := exists_stCmNorm_bAmp_le cfg (m + 1)
  refine ⟨C₀ + (2 * C₀) ^ (1 - α) * C₁ ^ α, by positivity, fun μ hμ l ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  exact stHolderNorm_le_of_stCmNorm_le m hα0 hα1 (isSpaceTimeSmooth_bAmp cfg μ l)
    hC₀.le hC₁.le hμ1
    (by simpa only [Real.rpow_natCast] using h0 μ hμ l)
    ((stDerivSeminorm_le_stCmNorm le_rfl _).trans (by
      have := h1 μ hμ l
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this))

/-- Uniform fractional `C^{m,α}` Hölder bound on temperature amplitudes `betaAmp cfg μ l`
(Lemmas 6.1, 9.1, and 12.1): `‖betaAmp‖_{m+α} ≤ C μ^{m+α}`. -/
theorem exists_stHolderNorm_betaAmp_le (cfg : SubstepConfig) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stHolderNorm m α (betaAmp cfg μ l) ≤ C * (μ : ℝ) ^ ((m : ℝ) + α) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_stCmNorm_betaAmp_le cfg m
  obtain ⟨C₁, hC₁, h1⟩ := exists_stCmNorm_betaAmp_le cfg (m + 1)
  refine ⟨C₀ + (2 * C₀) ^ (1 - α) * C₁ ^ α, by positivity, fun μ hμ l ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  exact stHolderNorm_le_of_stCmNorm_le m hα0 hα1 (isSpaceTimeSmooth_betaAmp cfg μ l)
    hC₀.le hC₁.le hμ1
    (by simpa only [Real.rpow_natCast] using h0 μ hμ l)
    ((stDerivSeminorm_le_stCmNorm le_rfl _).trans (by
      have := h1 μ hμ l
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this))

/-- Uniform fractional `C^{m,α}` Hölder bound on transported velocity amplitudes
`(∂_t + (l/μ)·∇) bAmp` (Lemmas 6.1, 9.1, and 12.1): `‖(∂_t + (l/μ)·∇) bAmp‖_{m+α} ≤ C μ^{m+α+1}`. -/
theorem exists_stHolderNorm_transport_bAmp_le (cfg : SubstepConfig) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l ∈ activeBox cfg μ,
      stHolderNorm m α (transportOp μ l (bAmp cfg μ l)) ≤ C * (μ : ℝ) ^ ((m : ℝ) + α + 1) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_stCmNorm_transport_bAmp_le cfg m
  obtain ⟨C₁, hC₁, h1⟩ := exists_stCmNorm_transport_bAmp_le cfg (m + 1)
  refine ⟨C₀ + (2 * C₀) ^ (1 - α) * C₁ ^ α, by positivity, fun μ hμ l hl ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hres := stHolderNorm_le_of_stCmNorm_le m hα0 hα1
    (isSpaceTimeSmooth_transportOp μ l (isSpaceTimeSmooth_bAmp cfg μ l))
    hC₀.le hC₁.le hμ1 (p := (m : ℝ) + 1)
    (by
      have := h0 μ hμ l hl
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this)
    ((stDerivSeminorm_le_stCmNorm le_rfl _).trans (by
      have := h1 μ hμ l hl
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one] at this))
  rwa [show (m : ℝ) + 1 + α = (m : ℝ) + α + 1 by ring] at hres

/-- Uniform fractional `C^{m,α}` Hölder bound on transported temperature amplitudes
`(∂_t + (l/μ)·∇) betaAmp` (Lemmas 6.1, 9.1, and 12.1):
`‖(∂_t + (l/μ)·∇) betaAmp‖_{m+α} ≤ C μ^{m+α+1}`. -/
theorem exists_stHolderNorm_transport_betaAmp_le (cfg : SubstepConfig) (m : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l ∈ activeBox cfg μ,
      stHolderNorm m α (transportOp μ l (betaAmp cfg μ l)) ≤ C * (μ : ℝ) ^ ((m : ℝ) + α + 1) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_stCmNorm_transport_betaAmp_le cfg m
  obtain ⟨C₁, hC₁, h1⟩ := exists_stCmNorm_transport_betaAmp_le cfg (m + 1)
  refine ⟨C₀ + (2 * C₀) ^ (1 - α) * C₁ ^ α, by positivity, fun μ hμ l hl ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hres := stHolderNorm_le_of_stCmNorm_le m hα0 hα1
    (isSpaceTimeSmooth_transportOp μ l (isSpaceTimeSmooth_betaAmp cfg μ l))
    hC₀.le hC₁.le hμ1 (p := (m : ℝ) + 1)
    (by
      have := h0 μ hμ l hl
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this)
    ((stDerivSeminorm_le_stCmNorm le_rfl _).trans (by
      have := h1 μ hμ l hl
      rwa [← Real.rpow_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one] at this))
  rwa [show (m : ℝ) + 1 + α = (m : ℝ) + α + 1 by ring] at hres

/-! ### Part 2: Supremum and Hölder Bounds on Perturbations and Corrections -/

private theorem sum_latticeCutoff_le_three (cfg : SubstepConfig) (μ : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ l ∈ activeBox cfg μ, latticeCutoff l ((μ : ℝ) • cfg.v x t) ≤ 3 := by
  set w : Vec3 := (μ : ℝ) • cfg.v x t
  have heq : ∑ l ∈ activeBox cfg μ, latticeCutoff l w =
      ∑ l ∈ activeLatticeCube w, latticeCutoff l w :=
    (Finset.sum_subset (activeLatticeCube_subset_activeBox cfg μ (x := x) ht) fun l _ hnot ↦ by
      by_contra hne; exact hnot (mem_activeLatticeCube_of_latticeCutoff_ne_zero hne)).symm
  rw [heq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (activeLatticeCube w) (fun _ ↦ (1 : ℝ))
    (fun l ↦ latticeCutoff l w)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_activeLatticeCube w, latticeCutoff_finset_sum_sq w (Finset.Subset.refl _)] at hcs
  have hnn : 0 ≤ ∑ l ∈ activeLatticeCube w, latticeCutoff l w :=
    Finset.sum_nonneg fun l _ ↦ latticeCutoff_nonneg l w
  norm_num at hcs
  nlinarith

private theorem norm_wMainMode_le (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    ‖wMainMode cfg μ lam l x t‖ ≤ 2 * |bAmp cfg μ l x t| := by
  have hsq : ‖wMainMode cfg μ lam l x t‖ ^ 2 ≤ (2 * |bAmp cfg μ l x t|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin 3, ‖wMainMode cfg μ lam l x t j‖ ^ 2
        ≤ ∑ j : Fin 3, 4 * (bAmp cfg μ l x t) ^ 2 *
            Complex.normSq (beltramiVec cfg.k cfg.A j) := Finset.sum_le_sum fun j _ ↦ by
          rw [wMainMode_apply, Complex.re_ofReal_mul, Real.norm_eq_abs, sq_abs]
          have hre : ((beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t).re) ^ 2 ≤
              Complex.normSq (beltramiVec cfg.k cfg.A j) := by
            have h1 : ((beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t).re) ^ 2 ≤
                Complex.normSq (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t) := by
              rw [Complex.normSq_apply]; nlinarith [sq_nonneg (beltramiVec cfg.k cfg.A j *
                modeWave cfg.k μ lam l x t).im]
            rwa [map_mul, Complex.normSq_eq_norm_sq (modeWave cfg.k μ lam l x t),
              norm_modeWave, one_pow, mul_one] at h1
          nlinarith [sq_nonneg (bAmp cfg μ l x t)]
      _ = 4 * (bAmp cfg μ l x t) ^ 2 * (2 * ‖cfg.A‖ ^ 2) := by
          rw [← Finset.mul_sum, normSq_beltramiVec cfg.hk cfg.hA_orth]
      _ = (2 * |bAmp cfg μ l x t|) ^ 2 := by
          rw [cfg.hA_norm, inv_pow, Real.sq_sqrt (by norm_num), mul_pow, sq_abs]; ring
  nlinarith [norm_nonneg (wMainMode cfg μ lam l x t), abs_nonneg (bAmp cfg μ l x t)]

private theorem norm_chiMode_le (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    ‖chiMode cfg μ lam l x t‖ ≤ 2 * (latticeCutoff l ((μ : ℝ) • cfg.v x t) * |cfg.β x t|) := by
  rw [chiMode_apply, betaAmp_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num),
    abs_mul, abs_mul, abs_of_nonneg (latticeCutoff_nonneg l _)]
  have hre : |(modeWave cfg.k μ lam l x t).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_modeWave _ _ _ _ _ _).le
  have hnn : 0 ≤ latticeCutoff l ((μ : ℝ) • cfg.v x t) * |cfg.β x t| :=
    mul_nonneg (latticeCutoff_nonneg l _) (abs_nonneg _)
  nlinarith

/-- Sharp supremum bound `‖wMain‖₀ ≤ 6 ‖a‖₀` (using `∑ α_l ≤ √8 < 3`). -/
theorem stSupNorm_wMain_le (cfg : SubstepConfig) (μ lam : ℕ) :
    stSupNorm (wMain cfg μ lam) ≤ 6 * stSupNorm cfg.a :=
  (stSupNorm_le_iff (isSpaceTimeSmooth_wMain cfg μ lam).continuous_uncurry).mpr fun x t ht ↦ by
    rw [wMain_apply]
    calc ‖∑ l ∈ activeBox cfg μ, wMainMode cfg μ lam l x t‖
        ≤ ∑ l ∈ activeBox cfg μ, 2 * (latticeCutoff l ((μ : ℝ) • cfg.v x t) * |cfg.a x t|) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ ↦
            (norm_wMainMode_le cfg μ lam l x t).trans <| by
              rw [bAmp_apply, abs_mul, abs_of_nonneg (latticeCutoff_nonneg l _)]
      _ = (2 * |cfg.a x t|) * ∑ l ∈ activeBox cfg μ, latticeCutoff l ((μ : ℝ) • cfg.v x t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (2 * stSupNorm cfg.a) * 3 := by
          have ha : |cfg.a x t| ≤ stSupNorm cfg.a := by
            simpa [Real.norm_eq_abs] using norm_le_stSupNorm cfg.ha.continuous_uncurry x ht
          exact mul_le_mul (by linarith) (sum_latticeCutoff_le_three cfg μ x ht)
            (Finset.sum_nonneg fun l _ ↦ latticeCutoff_nonneg l _)
            (by linarith [stSupNorm_nonneg cfg.a])
      _ = 6 * stSupNorm cfg.a := by ring

/-- Sharp supremum bound `‖chiTotal‖₀ ≤ 6 ‖β‖₀` (using `∑ α_l ≤ √8 < 3`). -/
theorem stSupNorm_chiTotal_le (cfg : SubstepConfig) (μ lam : ℕ) :
    stSupNorm (chiTotal cfg μ lam) ≤ 6 * stSupNorm cfg.β :=
  (stSupNorm_le_iff (isSpaceTimeSmooth_chiTotal cfg μ lam).continuous_uncurry).mpr fun x t ht ↦ by
    rw [chiTotal_apply]
    calc ‖∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t‖
        ≤ ∑ l ∈ activeBox cfg μ, 2 * (latticeCutoff l ((μ : ℝ) • cfg.v x t) * |cfg.β x t|) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ ↦ norm_chiMode_le cfg μ lam l x t
      _ = (2 * |cfg.β x t|) * ∑ l ∈ activeBox cfg μ, latticeCutoff l ((μ : ℝ) • cfg.v x t) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ (2 * stSupNorm cfg.β) * 3 := by
          have hβ : |cfg.β x t| ≤ stSupNorm cfg.β := by
            simpa [Real.norm_eq_abs] using norm_le_stSupNorm cfg.hβ.continuous_uncurry x ht
          exact mul_le_mul (by linarith) (sum_latticeCutoff_le_three cfg μ x ht)
            (Finset.sum_nonneg fun l _ ↦ latticeCutoff_nonneg l _)
            (by linarith [stSupNorm_nonneg cfg.β])
      _ = 6 * stSupNorm cfg.β := by ring

private theorem wCorrMode_supp (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hne : wCorrMode cfg μ lam l x t ≠ 0) :
    ‖(μ : ℝ) • cfg.v x t - intVecToReal l‖ ≤ 19 / 20 := by
  by_contra hgt; push Not at hgt
  have hopen : IsOpen {y : Vec3 | 19 / 20 <
      ‖(μ : ℝ) • cfg.v (PeriodicPDE.toTorus 3 y) t - intVecToReal l‖} :=
    isOpen_lt continuous_const (((((cfg.hv.isPeriodicSmooth ht).continuous.comp
      (PeriodicPDE.continuous_toTorus 3)).const_smul (μ : ℝ)).sub continuous_const).norm)
  have hev : PeriodicPDE.lift (fun y ↦ bAmp cfg μ l y t) =ᶠ[𝓝 (PeriodicPDE.torusRepr x)]
      (fun _ : Vec3 ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds (by simpa [PeriodicPDE.toTorus_torusRepr] using hgt))
      fun y hy ↦ by
        simp only [PeriodicPDE.lift_apply, bAmp_apply]
        rw [latticeCutoff_eq_zero_of_le (le_of_lt hy), zero_mul]
  have hg0 : PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x = 0 := by
    ext i
    simp only [PeriodicPDE.pGrad_apply, PeriodicPDE.pDeriv_apply, hev.fderiv_eq,
      fderiv_const_apply, zero_apply, PiLp.zero_apply]
  refine hne ?_; ext j; rw [wCorrMode_apply, hg0]
  fin_cases j <;> simp [cCross_apply_zero, cCross_apply_one, cCross_apply_two]

private theorem invModeFreqNorm_bounds (cfg : SubstepConfig) {lam : ℕ} (hlam : 1 ≤ lam)
    (l : Fin 3 → ℤ) :
    0 ≤ invModeFreqNorm cfg.k lam l ∧ invModeFreqNorm cfg.k lam l ≤ (lam : ℝ)⁻¹ := by
  have hk_ge : 1 ≤ ‖intVecToReal cfg.k‖ := by
    have hex : ∃ j : Fin 3, cfg.k j ≠ 0 := by
      by_contra h; push Not at h; exact cfg.hk (funext h)
    obtain ⟨j, hj⟩ := hex
    have h1 : (1 : ℝ) ≤ |(cfg.k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intVecToReal cfg.k) j)
  have hfm : (1 : ℝ) ≤ (freqMult l : ℝ) := by exact_mod_cast one_le_freqMult l
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [invModeFreqNorm_def]
  refine ⟨inv_nonneg.mpr (by positivity), inv_anti₀ hlam_pos ?_⟩
  calc (lam : ℝ) = (lam : ℝ) * 1 * 1 := by ring
    _ ≤ (lam : ℝ) * ‖intVecToReal cfg.k‖ * (freqMult l : ℝ) := by gcongr

private def corrBilin (cfg : SubstepConfig) : Vec3 →L[ℝ] ℂ →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun z ↦ WithLp.toLp 2 fun j ↦
            (2 : ℝ) * (cCross u (beltramiVec cfg.k cfg.A) j * z).re
          map_add' := fun z₁ z₂ ↦ by ext j; simp [mul_add]
          map_smul' := fun r z ↦ by
            ext j
            simp only [Complex.real_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
              show ∀ w : ℂ, w * ((r : ℂ) * z) = (r : ℂ) * (w * z) from fun _ ↦ by ring,
              Complex.re_ofReal_mul]
            ring }
      map_add' := fun u v ↦ by
        ext z j
        have hcc : cCross (u + v) (beltramiVec cfg.k cfg.A) j =
            cCross u (beltramiVec cfg.k cfg.A) j + cCross v (beltramiVec cfg.k cfg.A) j := by
          fin_cases j <;> simp [cCross_apply_zero, cCross_apply_one, cCross_apply_two] <;> ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap',
          add_apply, PiLp.add_apply, hcc, add_mul, Complex.add_re]; ring
      map_smul' := fun r u ↦ by
        ext z j
        have hcc : cCross (r • u) (beltramiVec cfg.k cfg.A) j =
            (r : ℂ) * cCross u (beltramiVec cfg.k cfg.A) j := by
          fin_cases j <;> simp [cCross_apply_zero, cCross_apply_one, cCross_apply_two] <;> ring
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_toContinuousLinearMap',
          smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, hcc,
          mul_assoc, Complex.re_ofReal_mul]; ring }

private theorem stDerivSeminorm_pGrad_le (m : ℕ) {F : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hF : IsSpaceTimeSmooth F) :
    stDerivSeminorm m (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ F y t) x) ≤
      3 * stDerivSeminorm (m + 1) F :=
  (stDerivSeminorm_le_iff m hF.pGrad).mpr fun t ht ↦ by
    have hdecomp : (fun x ↦ PeriodicPDE.pGrad (fun y ↦ F y t) x) =
        fun x ↦ ∑ i : Fin 3, PeriodicPDE.pDeriv i (fun y ↦ F y t) x •
          EuclideanSpace.single i (1 : ℝ) := by
      ext x j
      simp [PeriodicPDE.pGrad_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hdecomp]
    have hterm : ∀ i : Fin 3, ContDiff ℝ m (PeriodicPDE.lift fun x ↦
        PeriodicPDE.pDeriv i (fun y ↦ F y t) x • EuclideanSpace.single i (1 : ℝ)) := fun i ↦
      (((hF.isPeriodicSmooth ht).pDeriv i).comp_smooth
        (ContinuousLinearMap.toSpanSingleton ℝ
          (EuclideanSpace.single i (1 : ℝ))).contDiff).contDiff m
    refine (derivSeminorm_finset_sum_le m Finset.univ fun i _ ↦ hterm i).trans ?_
    calc _ ≤ ∑ _i : Fin 3, stDerivSeminorm (m + 1) F := Finset.sum_le_sum fun i _ ↦ by
          let L : ℝ →L[ℝ] Vec3 :=
            ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))
          have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
            simp [L, norm_smul]
          refine (PeriodicPDE.derivSeminorm_le_iff (hterm i)).mpr fun x ↦ ?_
          have hlift : PeriodicPDE.lift (fun y ↦ PeriodicPDE.pDeriv i (fun z ↦ F z t) y •
              EuclideanSpace.single i (1 : ℝ)) =
              L ∘ PeriodicPDE.lift (PeriodicPDE.pDeriv i (fun z ↦ F z t)) := by
            ext y; simp [L, PeriodicPDE.lift_apply]
          rw [hlift, L.iteratedFDeriv_comp_left
            (((hF.isPeriodicSmooth ht).pDeriv i).contDiff m).contDiffAt le_rfl]
          exact (L.norm_compContinuousMultilinearMap_le _).trans <|
            (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _)).trans <| by
              rw [one_mul]
              exact (PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm
                (((hF.isPeriodicSmooth ht).pDeriv i).contDiff m) x).trans
                ((PeriodicPDE.derivSeminorm_pDeriv_le m i
                  ((hF.isPeriodicSmooth ht).contDiff (m + 1))).trans
                  (derivSeminorm_le_stDerivSeminorm (m + 1) hF ht))
      _ = 3 * stDerivSeminorm (m + 1) F := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem stDerivSeminorm_modeWave_le (cfg : SubstepConfig) (m : ℕ) (μ lam : ℕ)
    (l : Fin 3 → ℤ) :
    stDerivSeminorm m (modeWave cfg.k μ lam l) ≤
      (128 * ‖intVecToReal cfg.k‖ * (lam : ℝ)) ^ m :=
  (stDerivSeminorm_le_iff m (isSpaceTimeSmooth_modeWave cfg.k μ lam l)).mpr fun t _ ↦ by
    have hfun : (fun x ↦ modeWave cfg.k μ lam l x t) =
        timePhase cfg.k μ lam l t • PeriodicPDE.oscExp (modeFreq cfg.k lam l) := by
      ext x; simp [modeWave_apply, smul_eq_mul]
    rw [hfun, PeriodicPDE.derivSeminorm_smul _
      ((PeriodicPDE.isPeriodicSmooth_oscExp _).contDiff m), norm_timePhase, one_mul]
    refine (PeriodicPDE.derivSeminorm_oscExp_le _ m).trans ?_
    have hfv : PeriodicPDE.freqVec (modeFreq cfg.k lam l) =
        ((lam * freqMult l : ℕ) : ℝ) • intVecToReal cfg.k := by
      ext i; simp [PeriodicPDE.freqVec_apply, modeFreq_apply, intVecToReal_apply]
    rw [hfv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hfm : (freqMult l : ℝ) ≤ 128 := by exact_mod_cast freqMult_le l
    refine pow_le_pow_left₀ (by positivity) ?_ m
    push_cast
    have h1 : (lam : ℝ) * (freqMult l : ℝ) ≤ (lam : ℝ) * 128 :=
      mul_le_mul_of_nonneg_left hfm (Nat.cast_nonneg _)
    calc (lam : ℝ) * (freqMult l : ℝ) * ‖intVecToReal cfg.k‖
        ≤ ((lam : ℝ) * 128) * ‖intVecToReal cfg.k‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = 128 * ‖intVecToReal cfg.k‖ * (lam : ℝ) := by ring

private theorem exists_stDerivSeminorm_wCorrMode_le (cfg : SubstepConfig) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      (∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → ∀ l : Fin 3 → ℤ,
        stDerivSeminorm 0 (wCorrMode cfg μ lam l) ≤ C₀ * (μ : ℝ) / (lam : ℝ)) ∧
      (∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → μ ≤ lam → ∀ l : Fin 3 → ℤ,
        stDerivSeminorm 1 (wCorrMode cfg μ lam l) ≤ C₁ * (μ : ℝ)) := by
  obtain ⟨Cb1, hCb1_pos, hCb1⟩ := exists_stCmNorm_bAmp_le cfg 1
  obtain ⟨Cb2, hCb2_pos, hCb2⟩ := exists_stCmNorm_bAmp_le cfg 2
  set B := 1 + ‖corrBilin cfg‖
  set K := 128 * ‖intVecToReal cfg.k‖
  set C₀ := B * (3 * Cb1)
  set C₁ := B * (3 * Cb1 * K + 3 * Cb2)
  have hK0 : 0 ≤ K := by positivity
  have hsetup : ∀ (m μ lam : ℕ) (l : Fin 3 → ℤ), 1 ≤ lam →
      stDerivSeminorm m (wCorrMode cfg μ lam l) ≤
        (lam : ℝ)⁻¹ * stDerivSeminorm m (fun x t ↦
          corrBilin cfg (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
            (modeWave cfg.k μ lam l x t)) := fun m μ lam l hlam ↦ by
    have hEq : wCorrMode cfg μ lam l = fun x t ↦ invModeFreqNorm cfg.k lam l •
        corrBilin cfg (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
          (modeWave cfg.k μ lam l x t) := by
      ext x t j; simp [wCorrMode_apply, corrBilin, mul_assoc]
    have hprod_sm := isSpaceTimeSmooth_bilin (corrBilin cfg)
      (isSpaceTimeSmooth_bAmp cfg μ l).pGrad (isSpaceTimeSmooth_modeWave cfg.k μ lam l)
    rw [hEq, stDerivSeminorm_smul m _ hprod_sm, Real.norm_eq_abs,
      abs_of_nonneg (invModeFreqNorm_bounds cfg hlam l).1]
    exact mul_le_mul_of_nonneg_right (invModeFreqNorm_bounds cfg hlam l).2
      (stDerivSeminorm_nonneg _ _)
  have hgrad0 : ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ,
      stDerivSeminorm 0 (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) ≤
        3 * Cb1 * (μ : ℝ) := fun μ hμ l ↦ by
    have := stDerivSeminorm_pGrad_le 0 (isSpaceTimeSmooth_bAmp cfg μ l)
    have := (stDerivSeminorm_le_stCmNorm (le_refl 1) (bAmp cfg μ l)).trans (hCb1 μ hμ l)
    linarith [pow_one (μ : ℝ)]
  refine ⟨C₀, C₁, by positivity, by positivity, fun μ lam hμ hlam l ↦ ?_,
    fun μ lam hμ hlam hle l ↦ ?_⟩
  · have hbil := stDerivSeminorm_bilin_le (corrBilin cfg) 0
      (isSpaceTimeSmooth_bAmp cfg μ l).pGrad (isSpaceTimeSmooth_modeWave cfg.k μ lam l)
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero] at hbil
    have hw0 : stDerivSeminorm 0 (modeWave cfg.k μ lam l) ≤ 1 := by
      simpa using stDerivSeminorm_modeWave_le cfg 0 μ lam l
    have hcore : stDerivSeminorm 0 (fun x t ↦
        corrBilin cfg (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
          (modeWave cfg.k μ lam l x t)) ≤ C₀ * (μ : ℝ) :=
      hbil.trans <| (mul_le_mul_of_nonneg_left
        (mul_le_mul (hgrad0 μ hμ l) hw0 (stDerivSeminorm_nonneg _ _) (by positivity))
        (norm_nonneg _)).trans (by
          change ‖corrBilin cfg‖ * (3 * Cb1 * (μ : ℝ) * 1) ≤
            (1 + ‖corrBilin cfg‖) * (3 * Cb1) * (μ : ℝ)
          nlinarith [norm_nonneg (corrBilin cfg), show 0 ≤ 3 * Cb1 * (μ : ℝ) by positivity])
    exact (hsetup 0 μ lam l hlam).trans <|
      (mul_le_mul_of_nonneg_left hcore (by positivity)).trans (by ring_nf; rfl)
  · have hbil := stDerivSeminorm_bilin_le (corrBilin cfg) 1
      (isSpaceTimeSmooth_bAmp cfg μ l).pGrad (isSpaceTimeSmooth_modeWave cfg.k μ lam l)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hbil
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.sub_self] at hbil
    have hg1 : stDerivSeminorm 1 (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) ≤
        3 * Cb2 * (μ : ℝ) ^ 2 := by
      have := stDerivSeminorm_pGrad_le 1 (isSpaceTimeSmooth_bAmp cfg μ l)
      have := (stDerivSeminorm_le_stCmNorm (le_refl 2) (bAmp cfg μ l)).trans (hCb2 μ hμ l)
      linarith
    have hw0 : stDerivSeminorm 0 (modeWave cfg.k μ lam l) ≤ 1 := by
      simpa using stDerivSeminorm_modeWave_le cfg 0 μ lam l
    have hw1 : stDerivSeminorm 1 (modeWave cfg.k μ lam l) ≤ K * (lam : ℝ) := by
      simpa [K] using stDerivSeminorm_modeWave_le cfg 1 μ lam l
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ_le_lam : (μ : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hle
    have hsq : (μ : ℝ) ^ 2 ≤ (μ : ℝ) * (lam : ℝ) := by nlinarith
    have hterm1 : stDerivSeminorm 0 (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) *
        stDerivSeminorm 1 (modeWave cfg.k μ lam l) ≤ 3 * Cb1 * K * (μ : ℝ) * (lam : ℝ) :=
      (mul_le_mul (hgrad0 μ hμ l) hw1 (stDerivSeminorm_nonneg _ _) (by positivity)).trans
        (by ring_nf; rfl)
    have hterm2 : stDerivSeminorm 1 (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) *
        stDerivSeminorm 0 (modeWave cfg.k μ lam l) ≤ 3 * Cb2 * (μ : ℝ) * (lam : ℝ) :=
      (mul_le_mul hg1 hw0 (stDerivSeminorm_nonneg _ _) (by positivity)).trans (by nlinarith)
    have hcore : stDerivSeminorm 1 (fun x t ↦
        corrBilin cfg (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
          (modeWave cfg.k μ lam l x t)) ≤ C₁ * (μ : ℝ) * (lam : ℝ) :=
      hbil.trans <| (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (norm_nonneg _)).trans <|
        by
          change ‖corrBilin cfg‖ * (3 * Cb1 * K * (μ : ℝ) * (lam : ℝ) +
            3 * Cb2 * (μ : ℝ) * (lam : ℝ)) ≤
            (1 + ‖corrBilin cfg‖) * (3 * Cb1 * K + 3 * Cb2) * (μ : ℝ) * (lam : ℝ)
          nlinarith [norm_nonneg (corrBilin cfg),
            show 0 ≤ (3 * Cb1 * K + 3 * Cb2) * (μ : ℝ) * (lam : ℝ) by positivity]
    exact (hsetup 1 μ lam l hlam).trans <|
      (mul_le_mul_of_nonneg_left hcore (by positivity)).trans <| by
        rw [show (lam : ℝ)⁻¹ * (C₁ * (μ : ℝ) * (lam : ℝ)) = C₁ * (μ : ℝ) by
          field_simp [hlam_pos.ne']]

/-- Uniform supremum bound `‖wCorr‖₀ ≤ C μ / λ`. -/
theorem exists_stSupNorm_wCorr_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stSupNorm (wCorr cfg μ lam) ≤ C * (μ : ℝ) / (lam : ℝ) := by
  obtain ⟨C₀, _, hC₀_pos, _, h0, _⟩ := exists_stDerivSeminorm_wCorrMode_le cfg
  refine ⟨8 * C₀, by positivity, fun μ lam hμ hlam ↦ ?_⟩
  rw [← stDerivSeminorm_zero_eq_stSupNorm (isSpaceTimeSmooth_wCorr cfg μ lam).continuous_uncurry,
    wCorr_def]
  exact (stDerivSeminorm_latticeSum_le 0 (activeBox cfg μ) cfg.hv μ
    (fun l _ ↦ isSpaceTimeSmooth_wCorrMode cfg μ lam l)
    (fun l _ x t ht hne ↦ wCorrMode_supp cfg μ lam l x ht hne)
    (by positivity) (fun l _ ↦ h0 μ lam hμ hlam l)).trans (by ring_nf; rfl)

/-- Uniform `C^{0,α}` Hölder bound `‖wCorr‖_{0,α} ≤ C μ / λ^{1-α}`. -/
theorem exists_stHolderNorm_wCorr_le (cfg : SubstepConfig) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → μ ≤ lam →
      stHolderNorm 0 α (wCorr cfg μ lam) ≤ C * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, h0, h1⟩ := exists_stDerivSeminorm_wCorrMode_le cfg
  set C : ℝ := 8 * C₀ + (16 * C₀) ^ (1 - α) * (8 * C₁) ^ α
  refine ⟨C, by positivity, fun μ lam hμ hlam hle ↦ ?_⟩
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd0 : stDerivSeminorm 0 (wCorr cfg μ lam) ≤ 8 * C₀ * (μ : ℝ) / (lam : ℝ) := by
    rw [wCorr_def]
    exact (stDerivSeminorm_latticeSum_le 0 (activeBox cfg μ) cfg.hv μ
      (fun l _ ↦ isSpaceTimeSmooth_wCorrMode cfg μ lam l)
      (fun l _ x t ht hne ↦ wCorrMode_supp cfg μ lam l x ht hne)
      (by positivity) (fun l _ ↦ h0 μ lam hμ hlam l)).trans (by ring_nf; rfl)
  have hd1 : stDerivSeminorm 1 (wCorr cfg μ lam) ≤ 8 * C₁ * (μ : ℝ) := by
    rw [wCorr_def]
    exact (stDerivSeminorm_latticeSum_le 1 (activeBox cfg μ) cfg.hv μ
      (fun l _ ↦ isSpaceTimeSmooth_wCorrMode cfg μ lam l)
      (fun l _ x t ht hne ↦ wCorrMode_supp cfg μ lam l x ht hne)
      (by positivity) (fun l _ ↦ h1 μ lam hμ hlam hle l)).trans (by ring_nf; rfl)
  have hsemi : stHolderSeminorm 0 α (wCorr cfg μ lam) ≤
      (16 * C₀) ^ (1 - α) * (8 * C₁) ^ α * (μ : ℝ) / (lam : ℝ) ^ (1 - α) :=
    (stHolderSeminorm_le_iff 0 hα0 hα1.le (isSpaceTimeSmooth_wCorr cfg μ lam)).mpr fun t ht ↦ by
      have hint := PeriodicPDE.holderSeminorm_le_rpow_mul_rpow (m := 0) hα0 hα1.le
        (((isSpaceTimeSmooth_wCorr cfg μ lam).isPeriodicSmooth ht).contDiff 1)
      have h0t : 2 * PeriodicPDE.derivSeminorm 0 (fun x ↦ wCorr cfg μ lam x t) ≤
          (16 * C₀) * ((μ : ℝ) / (lam : ℝ)) := by
        have := (derivSeminorm_le_stDerivSeminorm 0
          (isSpaceTimeSmooth_wCorr cfg μ lam) ht).trans hd0
        linarith [show 2 * (8 * C₀ * (μ : ℝ) / (lam : ℝ)) =
          16 * C₀ * ((μ : ℝ) / (lam : ℝ)) by ring]
      have h1t : PeriodicPDE.derivSeminorm 1 (fun x ↦ wCorr cfg μ lam x t) ≤ (8 * C₁) * (μ : ℝ) :=
        (derivSeminorm_le_stDerivSeminorm 1 (isSpaceTimeSmooth_wCorr cfg μ lam) ht).trans hd1
      calc PeriodicPDE.holderSeminorm 0 α (fun x ↦ wCorr cfg μ lam x t)
          ≤ ((16 * C₀) * ((μ : ℝ) / (lam : ℝ))) ^ (1 - α) * ((8 * C₁) * (μ : ℝ)) ^ α :=
            hint.trans <| mul_le_mul
              (Real.rpow_le_rpow (mul_nonneg zero_le_two (PeriodicPDE.derivSeminorm_nonneg 0 _))
                h0t (by linarith))
              (Real.rpow_le_rpow (PeriodicPDE.derivSeminorm_nonneg 1 _) h1t hα0)
              (Real.rpow_nonneg (PeriodicPDE.derivSeminorm_nonneg 1 _) α)
              (Real.rpow_nonneg (by positivity) (1 - α))
        _ = (16 * C₀) ^ (1 - α) * (8 * C₁) ^ α * ((μ : ℝ) ^ (1 - α) * (μ : ℝ) ^ α) /
              (lam : ℝ) ^ (1 - α) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.div_rpow hμ_pos.le hlam_pos.le, Real.mul_rpow (by positivity) hμ_pos.le]; ring
        _ = (16 * C₀) ^ (1 - α) * (8 * C₁) ^ α * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
            rw [← Real.rpow_add hμ_pos, sub_add_cancel, Real.rpow_one]
  rw [stHolderNorm_def, stCmNorm_def, Finset.sum_range_one]
  have hrpow_le : (lam : ℝ) ^ (1 - α) ≤ (lam : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith : 1 - α ≤ 1)
  have hd0' := hd0.trans (div_le_div_of_nonneg_left (by positivity)
    (Real.rpow_pos_of_pos hlam_pos _) hrpow_le)
  exact (add_le_add hd0' hsemi).trans (by simp only [C]; ring_nf; rfl)

/-! ### Part 3: Non-Schauder Stress and Flux Error Bounds -/

private theorem norm_outerProd_le (u w : Vec3) : ‖outerProd u w‖ ≤ ‖u‖ * ‖w‖ :=
  (Matrix.norm_le_iff (mul_nonneg (norm_nonneg u) (norm_nonneg w))).mpr fun i j ↦ by
    rw [outerProd_apply, norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le w j)
      (norm_nonneg _) (norm_nonneg _)

private theorem norm_v_sub_inv_l_le {μ : ℕ} (hμ : 1 ≤ μ) {v : Vec3} {l : Fin 3 → ℤ}
    (hs : ‖(μ : ℝ) • v - intVecToReal l‖ ≤ 19 / 20) :
    ‖v - (μ : ℝ)⁻¹ • intVecToReal l‖ ≤ (μ : ℝ)⁻¹ := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : v - (μ : ℝ)⁻¹ • intVecToReal l = (μ : ℝ)⁻¹ • ((μ : ℝ) • v - intVecToReal l) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hμ_pos]
  nlinarith [mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hμ_pos.le), inv_nonneg.mpr hμ_pos.le]

/-- Uniform supremum bound on the advection-discretization stress error:
`‖errMat‖₀ ≤ C / μ`. -/
theorem exists_stSupNorm_errMat_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → μ ≤ lam →
      stSupNorm (errMat cfg μ lam) ≤ C / (μ : ℝ) := by
  obtain ⟨C₀, _, hC₀_pos, _, h0, _⟩ := exists_stDerivSeminorm_wCorrMode_le cfg
  set Cw : ℝ := 2 * stSupNorm cfg.a + C₀
  have hCw_pos : 0 < Cw := by linarith [stSupNorm_nonneg cfg.a]
  refine ⟨16 * Cw, by positivity, fun μ lam hμ hlam hle ↦ ?_⟩
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_le_lam : (μ : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hle
  rw [← stDerivSeminorm_zero_eq_stSupNorm (isSpaceTimeSmooth_errMat cfg μ lam).continuous_uncurry,
    errMat_def]
  let F : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℝ → Mat3 := fun l x t ↦
    outerProd (wMode cfg μ lam l x t) (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) +
    outerProd (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l x t)
  have hF_sm : ∀ l, IsSpaceTimeSmooth (F l) := fun l ↦
    (isSpaceTimeSmooth_outerProd (isSpaceTimeSmooth_wMode cfg μ lam l)
      (cfg.hv.sub (IsSpaceTimeSmooth.const _))).add
      (isSpaceTimeSmooth_outerProd (cfg.hv.sub (IsSpaceTimeSmooth.const _))
        (isSpaceTimeSmooth_wMode cfg μ lam l))
  have hsupp : ∀ l ∈ activeBox cfg μ, ∀ x : PeriodicPDE.Torus3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F l x t ≠ 0 → ‖(μ : ℝ) • cfg.v x t - intVecToReal l‖ ≤ 19 / 20 := fun l _ x t ht hne ↦ by
    have hw_ne : wMode cfg μ lam l x t ≠ 0 := fun h0' ↦ hne (by
      ext i j; simp only [F, Matrix.add_apply, outerProd_apply, h0', PiLp.zero_apply,
        zero_mul, mul_zero, add_zero]; rfl)
    rw [wMode_apply] at hw_ne
    by_cases hm : wMainMode cfg μ lam l x t = 0
    · rw [hm, zero_add] at hw_ne; exact wCorrMode_supp cfg μ lam l x ht hw_ne
    · exact (latticeCutoff_support fun h0' ↦ hm (by
        ext j; simp [wMainMode_apply, bAmp_apply, h0'])).le
  have hM : ∀ l ∈ activeBox cfg μ, stDerivSeminorm 0 (F l) ≤ 2 * Cw / (μ : ℝ) := fun l hl ↦ by
    rw [stDerivSeminorm_zero_eq_stSupNorm (hF_sm l).continuous_uncurry]
    refine (stSupNorm_le_iff (hF_sm l).continuous_uncurry).mpr fun x t ht ↦ ?_
    by_cases h0' : F l x t = 0
    · rw [h0', norm_zero]; positivity
    · have hdiff := norm_v_sub_inv_l_le hμ (hsupp l hl x t ht h0')
      have hw : ‖wMode cfg μ lam l x t‖ ≤ Cw := by
        rw [wMode_apply]
        have hm : ‖wMainMode cfg μ lam l x t‖ ≤ 2 * stSupNorm cfg.a :=
          (norm_wMainMode_le cfg μ lam l x t).trans <| by
            rw [bAmp_apply, abs_mul, abs_of_nonneg (latticeCutoff_nonneg l _)]
            have ha : |cfg.a x t| ≤ stSupNorm cfg.a := by
              simpa [Real.norm_eq_abs] using norm_le_stSupNorm cfg.ha.continuous_uncurry x ht
            nlinarith [latticeCutoff_le_one l ((μ : ℝ) • cfg.v x t), abs_nonneg (cfg.a x t)]
        have hc : ‖wCorrMode cfg μ lam l x t‖ ≤ C₀ := by
          have h1 := norm_le_stSupNorm
            (isSpaceTimeSmooth_wCorrMode cfg μ lam l).continuous_uncurry x ht
          rw [← stDerivSeminorm_zero_eq_stSupNorm
            (isSpaceTimeSmooth_wCorrMode cfg μ lam l).continuous_uncurry] at h1
          exact (h1.trans (h0 μ lam hμ hlam l)).trans <| (div_le_iff₀ hlam_pos).mpr (by nlinarith)
        exact (norm_add_le _ _).trans (by linarith)
      exact (norm_add_le _ _).trans <| (add_le_add
        ((norm_outerProd_le _ _).trans (mul_le_mul hw hdiff (norm_nonneg _) hCw_pos.le))
        ((norm_outerProd_le _ _).trans (mul_le_mul hdiff hw (norm_nonneg _) (by positivity)))).trans
        (by ring_nf; rfl)
  exact (stDerivSeminorm_latticeSum_le 0 (activeBox cfg μ) cfg.hv μ (fun l _ ↦ hF_sm l) hsupp
    (by positivity) hM).trans (by ring_nf; rfl)

/-- Uniform supremum bound on the cross stress error:
`‖wMain ⊗ wCorr + wCorr ⊗ wMain + wCorr ⊗ wCorr‖₀ ≤ C μ / λ`. -/
theorem exists_stSupNorm_crossErr_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → μ ≤ lam →
      stSupNorm (fun x t ↦
        outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
        outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t) +
        outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t)) ≤ C * (μ : ℝ) / (lam : ℝ) := by
  obtain ⟨Cc, hCc_pos, hCc⟩ := exists_stSupNorm_wCorr_le cfg
  set C : ℝ := 12 * stSupNorm cfg.a * Cc + Cc ^ 2
  refine ⟨C, by nlinarith [stSupNorm_nonneg cfg.a, sq_pos_of_pos hCc_pos],
    fun μ lam hμ hlam hle ↦ ?_⟩
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (μ : ℝ) / (lam : ℝ) ≤ 1 := (div_le_one hlam_pos).mpr (by exact_mod_cast hle)
  have hsm : IsSpaceTimeSmooth (fun x t ↦
      outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
      outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t) +
      outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t)) :=
    ((isSpaceTimeSmooth_outerProd (isSpaceTimeSmooth_wMain cfg μ lam)
      (isSpaceTimeSmooth_wCorr cfg μ lam)).add
      (isSpaceTimeSmooth_outerProd (isSpaceTimeSmooth_wCorr cfg μ lam)
        (isSpaceTimeSmooth_wMain cfg μ lam))).add
      (isSpaceTimeSmooth_outerProd (isSpaceTimeSmooth_wCorr cfg μ lam)
        (isSpaceTimeSmooth_wCorr cfg μ lam))
  refine (stSupNorm_le_iff hsm.continuous_uncurry).mpr fun x t ht ↦ ?_
  have hm := (norm_le_stSupNorm (isSpaceTimeSmooth_wMain cfg μ lam).continuous_uncurry x ht).trans
    (stSupNorm_wMain_le cfg μ lam)
  have hc := (norm_le_stSupNorm (isSpaceTimeSmooth_wCorr cfg μ lam).continuous_uncurry x ht).trans
    (hCc μ lam hμ hlam)
  have h1 := (norm_outerProd_le _ _).trans
    (mul_le_mul hm hc (norm_nonneg _) (by linarith [stSupNorm_nonneg cfg.a]))
  have h2 := (norm_outerProd_le _ _).trans (mul_le_mul hc hm (norm_nonneg _) (by positivity))
  have h3 : ‖outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t)‖ ≤
      Cc ^ 2 * ((μ : ℝ) / (lam : ℝ)) :=
    (norm_outerProd_le _ _).trans <| (mul_le_mul hc hc (norm_nonneg _) (by positivity)).trans <| by
      rw [show (Cc * (μ : ℝ) / (lam : ℝ)) * (Cc * (μ : ℝ) / (lam : ℝ)) =
        Cc ^ 2 * ((μ : ℝ) / (lam : ℝ)) * ((μ : ℝ) / (lam : ℝ)) by ring]
      nlinarith [show 0 ≤ Cc ^ 2 * ((μ : ℝ) / (lam : ℝ)) by positivity]
  have htri : ‖outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
      outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t) +
      outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t)‖ ≤
      ‖outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t)‖ +
      ‖outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t)‖ +
      ‖outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [show 6 * stSupNorm cfg.a * (Cc * (μ : ℝ) / (lam : ℝ)) +
      Cc * (μ : ℝ) / (lam : ℝ) * (6 * stSupNorm cfg.a) + Cc ^ 2 * ((μ : ℝ) / (lam : ℝ)) =
      C * (μ : ℝ) / (lam : ℝ) by simp only [C]; ring]

/-- Uniform supremum bound on the non-Schauder flux error:
`‖chiTotal • wCorr + ∑ l, chiMode l • (v - l/μ)‖₀ ≤ C (μ⁻¹ + μ / λ)`. -/
theorem exists_stSupNorm_fluxErr_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → μ ≤ lam →
      stSupNorm (fun x t ↦
        chiTotal cfg μ lam x t • wCorr cfg μ lam x t +
        ∑ l ∈ activeBox cfg μ,
          chiMode cfg μ lam l x t • (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)) ≤
      C * ((μ : ℝ)⁻¹ + (μ : ℝ) / (lam : ℝ)) := by
  obtain ⟨Cc, hCc_pos, hCc⟩ := exists_stSupNorm_wCorr_le cfg
  set C : ℝ := 1 + 16 * stSupNorm cfg.β + 6 * stSupNorm cfg.β * Cc
  have hβ0 := stSupNorm_nonneg cfg.β
  refine ⟨C, by nlinarith, fun μ lam hμ hlam _ ↦ ?_⟩
  let G : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℝ → Vec3 := fun l x t ↦
    chiMode cfg μ lam l x t • (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)
  have hG_sm : ∀ l, IsSpaceTimeSmooth (G l) := fun l ↦
    (isSpaceTimeSmooth_chiMode cfg μ lam l).smul (cfg.hv.sub (IsSpaceTimeSmooth.const _))
  have h1_sm := (isSpaceTimeSmooth_chiTotal cfg μ lam).smul (isSpaceTimeSmooth_wCorr cfg μ lam)
  have h2_sm := isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ hG_sm l
  refine (stSupNorm_add_le h1_sm.continuous_uncurry h2_sm.continuous_uncurry).trans ?_
  have hb1 : stSupNorm (fun x t ↦ chiTotal cfg μ lam x t • wCorr cfg μ lam x t) ≤
      6 * stSupNorm cfg.β * Cc * ((μ : ℝ) / (lam : ℝ)) :=
    (stSupNorm_le_iff h1_sm.continuous_uncurry).mpr fun x t ht ↦ by
      rw [norm_smul]
      have hχ := (norm_le_stSupNorm (isSpaceTimeSmooth_chiTotal cfg μ lam).continuous_uncurry
        x ht).trans (stSupNorm_chiTotal_le cfg μ lam)
      have hc := (norm_le_stSupNorm (isSpaceTimeSmooth_wCorr cfg μ lam).continuous_uncurry
        x ht).trans (hCc μ lam hμ hlam)
      exact (mul_le_mul hχ hc (norm_nonneg _) (by linarith)).trans (by ring_nf; rfl)
  have hsupp : ∀ l ∈ activeBox cfg μ, ∀ x : PeriodicPDE.Torus3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G l x t ≠ 0 → ‖(μ : ℝ) • cfg.v x t - intVecToReal l‖ ≤ 19 / 20 := fun l _ x t _ hne ↦
    (latticeCutoff_support fun h0' ↦ hne (by simp [G, chiMode_apply, betaAmp_apply, h0'])).le
  have hM : ∀ l ∈ activeBox cfg μ, stDerivSeminorm 0 (G l) ≤ 2 * stSupNorm cfg.β * (μ : ℝ)⁻¹ :=
    fun l hl ↦ by
      rw [stDerivSeminorm_zero_eq_stSupNorm (hG_sm l).continuous_uncurry]
      refine (stSupNorm_le_iff (hG_sm l).continuous_uncurry).mpr fun x t ht ↦ ?_
      by_cases h0' : G l x t = 0
      · rw [h0', norm_zero]; positivity
      · have hdiff := norm_v_sub_inv_l_le hμ (hsupp l hl x t ht h0')
        have hχ : ‖chiMode cfg μ lam l x t‖ ≤ 2 * stSupNorm cfg.β :=
          (norm_chiMode_le cfg μ lam l x t).trans <| by
            have hβ : |cfg.β x t| ≤ stSupNorm cfg.β := by
              simpa [Real.norm_eq_abs] using norm_le_stSupNorm cfg.hβ.continuous_uncurry x ht
            have := mul_le_mul (latticeCutoff_le_one l ((μ : ℝ) • cfg.v x t)) hβ
              (abs_nonneg _) zero_le_one
            linarith
        exact (by rw [show G l x t = chiMode cfg μ lam l x t •
          (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) from rfl, norm_smul] :
          ‖G l x t‖ = ‖chiMode cfg μ lam l x t‖ * ‖cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l‖).le.trans
          (mul_le_mul hχ hdiff (norm_nonneg _) (by linarith))
  have hb2 : stSupNorm (fun x t ↦ ∑ l ∈ activeBox cfg μ, G l x t) ≤
      16 * stSupNorm cfg.β * (μ : ℝ)⁻¹ := by
    rw [← stDerivSeminorm_zero_eq_stSupNorm h2_sm.continuous_uncurry]
    exact (stDerivSeminorm_latticeSum_le 0 (activeBox cfg μ) cfg.hv μ (fun l _ ↦ hG_sm l) hsupp
      (by positivity) hM).trans (by ring_nf; rfl)
  have hinv0 : (0 : ℝ) ≤ (μ : ℝ)⁻¹ := by positivity
  have hdiv0 : (0 : ℝ) ≤ (μ : ℝ) / (lam : ℝ) := by positivity
  have h1 : 0 ≤ 16 * stSupNorm cfg.β * ((μ : ℝ) / (lam : ℝ)) := by positivity
  have h2 : 0 ≤ 6 * stSupNorm cfg.β * Cc * (μ : ℝ)⁻¹ := by positivity
  have h3 : 0 ≤ (μ : ℝ)⁻¹ + (μ : ℝ) / (lam : ℝ) := by positivity
  have hsum := add_le_add hb1 hb2
  linarith [show C * ((μ : ℝ)⁻¹ + (μ : ℝ) / (lam : ℝ)) =
    6 * stSupNorm cfg.β * Cc * ((μ : ℝ) / (lam : ℝ)) + 16 * stSupNorm cfg.β * (μ : ℝ)⁻¹ +
    16 * stSupNorm cfg.β * ((μ : ℝ) / (lam : ℝ)) + 6 * stSupNorm cfg.β * Cc * (μ : ℝ)⁻¹ +
    ((μ : ℝ)⁻¹ + (μ : ℝ) / (lam : ℝ)) by simp only [C]; ring]

end Papers.arxiv_1511_03448
