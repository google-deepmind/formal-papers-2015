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
public import Papers.arxiv_1511_03448.SubstepOscIdentities
public import Papers.arxiv_1511_03448.SubstepErrorBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Single-Direction Substep: Kinetic Energy Integral Estimates

This module establishes the per-substep kinetic energy integral estimates for a single-direction
convex integration substep:

1. **Oscillatory inner-product cancellation**: `|∫ ⟪u, wTotal⟫| ≤ C μ / λ` for any smooth
   periodic velocity field `u`.
2. **Perturbation energy estimate**:
   `|∫ ‖wTotal‖² - ∫ a² tr(Id - (k/|k|)⊗(k/|k|))| ≤ C μ² / λ` for `1 ≤ μ ≤ λ`.
3. **Updated kinetic energy increment**:
   `|∫ ‖vNext‖² - (∫ ‖v‖² + ∫ a² tr(Id - (k/|k|)⊗(k/|k|)))| ≤ C μ² / λ` for `1 ≤ μ ≤ λ`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Topology

/-! ### Part 1: Stationary-Phase, Linearity, Support, and Seminorm Helpers -/

private theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : PeriodicPDE.Torus3 → E} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem isSpaceTimeSmooth_inner_vec_local {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ inner ℝ (u x t) (v x t)) := by
  have heq : (fun x t ↦ inner ℝ (u x t) (v x t)) =
      fun x t ↦ ∑ i : Fin 3, u x t i * v x t i := by
    ext x t; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [heq]
  exact isSpaceTimeSmooth_sum Finset.univ fun i _ ↦
    (hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).mul
      (hv.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff)

private theorem isPeriodicSmooth_two_re_osc {c : PeriodicPDE.Torus3 → ℂ}
    (hc : PeriodicPDE.IsPeriodicSmooth c) (ξ : Fin 3 → ℤ) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ (2 : ℝ) * (c y * PeriodicPDE.oscExp ξ y).re) :=
  ((hc.mul (PeriodicPDE.isPeriodicSmooth_oscExp ξ)).comp_smooth Complex.reCLM.contDiff).smul
    (2 : ℝ)

private theorem isPeriodicSmooth_colorPair_sum (k : Fin 3 → ℤ) (lam : ℕ)
    {P1 P2 : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ}
    (hP1 : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P1 c₁ c₂))
    (hP2 : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P2 c₁ c₂)) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.erase c₁,
      ((2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
      (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re)) :=
  isPeriodicSmooth_finset_sum Finset.univ fun c₁ _ ↦
    isPeriodicSmooth_finset_sum (Finset.univ.erase c₁) fun c₂ _ ↦
      (isPeriodicSmooth_two_re_osc (hP1 c₁ c₂) _).add (isPeriodicSmooth_two_re_osc (hP2 c₁ c₂) _)

private theorem isPeriodicSmooth_ofReal {g : PeriodicPDE.Torus3 → ℝ}
    (hg : PeriodicPDE.IsPeriodicSmooth g) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ (g y : ℂ)) :=
  hg.comp_smooth Complex.ofRealCLM.contDiff

private theorem isPeriodicSmooth_mul_const_complex {g : PeriodicPDE.Torus3 → ℂ}
    (hg : PeriodicPDE.IsPeriodicSmooth g) (z : ℂ) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ g y * z) :=
  hg.mul (PeriodicPDE.IsPeriodicSmooth.const z)

private theorem int_mul_vec_ne_zero {k : Fin 3 → ℤ} (hk : k ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    (fun j : Fin 3 ↦ m * k j) ≠ 0 := by
  intro h; apply hk; funext j; exact (mul_eq_zero.mp (congrFun h j)).resolve_left hm

private theorem two_pow_sub_ne_zero {c₁ c₂ : Fin 8} (hne : c₁ ≠ c₂) :
    ((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ) ≠ 0 := by
  intro h
  have heq : (2 ^ (c₁ : ℕ) : ℕ) = 2 ^ (c₂ : ℕ) := by omega
  exact hne (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) heq))

private theorem freq_two_mul_color_eq (k : Fin 3 → ℤ) (lam : ℕ) (c : Fin 8) :
    (fun n : Fin 3 ↦ ((2 * (lam * 2 ^ (c : ℕ)) : ℕ) : ℤ) * k n) =
      fun n ↦ ((lam : ℤ) * ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ)) * k n := by
  ext n; push_cast; ring

private theorem freq_add_color_eq (k : Fin 3 → ℤ) (lam : ℕ) (c₁ c₂ : Fin 8) :
    (fun n : Fin 3 ↦ ((lam * (2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ)) : ℕ) : ℤ) * k n) =
      fun n ↦ ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n := by
  ext n; push_cast; ring

private theorem modeFreq_eq_color_mul (k : Fin 3 → ℤ) (lam : ℕ) {l : Fin 3 → ℤ} {c : Fin 8}
    (hc : latticeColor l = c) :
    modeFreq k lam l = fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * k n := by
  ext n; simp [modeFreq_apply, freqMult_def, hc]

private theorem sum_choose_mul_const_le {j r : ℕ} (hj : j ≤ r) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * c ≤ (2 ^ r : ℝ) * c := by
  rw [← Finset.sum_mul]
  have hbin : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) = (2 ^ j : ℝ) := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hbin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hc

private theorem derivSeminorm_clm_comp_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (r : ℕ)
    {f : PeriodicPDE.Torus3 → E} (hf : ContDiff ℝ r (PeriodicPDE.lift f)) :
    PeriodicPDE.derivSeminorm r (fun x ↦ L (f x)) ≤ ‖L‖ * PeriodicPDE.derivSeminorm r f := by
  have hlift : PeriodicPDE.lift (fun x ↦ L (f x)) = L ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  have hcd : ContDiff ℝ r (PeriodicPDE.lift fun x ↦ L (f x)) := by
    rw [hlift]; exact L.contDiff.comp hf
  refine (PeriodicPDE.derivSeminorm_le_iff hcd).mpr fun x ↦ ?_
  rw [hlift, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm hf x)
      (norm_nonneg L))

private theorem derivSeminorm_ofReal_le (r : ℕ) {f : PeriodicPDE.Torus3 → ℝ}
    (hf : ContDiff ℝ r (PeriodicPDE.lift f)) :
    PeriodicPDE.derivSeminorm r (fun x ↦ (f x : ℂ)) ≤ PeriodicPDE.derivSeminorm r f := by
  have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  exact (derivSeminorm_clm_comp_le Complex.ofRealCLM r hf).trans
    ((mul_le_mul_of_nonneg_right h1 (PeriodicPDE.derivSeminorm_nonneg r f)).trans_eq (one_mul _))

private theorem derivSeminorm_mul_const_complex (r : ℕ) (z : ℂ) {f : PeriodicPDE.Torus3 → ℂ}
    (hf : ContDiff ℝ r (PeriodicPDE.lift f)) :
    PeriodicPDE.derivSeminorm r (fun x ↦ f x * z) = ‖z‖ * PeriodicPDE.derivSeminorm r f := by
  have hfun : (fun x ↦ f x * z) = z • f := by ext x; simp [mul_comm]
  rw [hfun, PeriodicPDE.derivSeminorm_smul z hf]

private theorem abs_integral_two_re_osc_le {k : Fin 3 → ℤ} (hk : k ≠ 0) {m : ℤ} (hm : m ≠ 0)
    {lam : ℕ} (hlam : 1 ≤ lam) {c : PeriodicPDE.Torus3 → ℂ} (hc : PeriodicPDE.IsPeriodicSmooth c) :
    |∫ x : PeriodicPDE.Torus3, (2 : ℝ) *
        (c x * PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m) * k j) x).re| ≤
      2 * (2 * Real.pi) ^ 3 * PeriodicPDE.derivSeminorm 1 c / (lam : ℝ) := by
  let k' : Fin 3 → ℤ := fun j ↦ m * k j
  have hk' : k' ≠ 0 := int_mul_vec_ne_zero hk hm
  have hfreq : (fun j : Fin 3 ↦ ((lam : ℤ) * m) * k j) = fun j ↦ (lam : ℤ) * k' j := by
    ext j; simp [k', mul_assoc]
  rw [hfreq, integral_const_mul]
  have hint : Integrable (fun x : PeriodicPDE.Torus3 ↦
      c x * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) x) :=
    integrable_of_continuous
      (hc.mul (PeriodicPDE.isPeriodicSmooth_oscExp (fun j ↦ (lam : ℤ) * k' j))).continuous
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [hre, abs_mul, abs_of_nonneg zero_le_two]
  have hsp := prop_A1_i hk' hlam hc 1; rw [pow_one] at hsp
  calc 2 * |(∫ x : PeriodicPDE.Torus3,
          c x * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) x).re|
      ≤ 2 * ‖∫ x : PeriodicPDE.Torus3,
          c x * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) x‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
    _ ≤ 2 * ((2 * Real.pi) ^ 3 * PeriodicPDE.derivSeminorm 1 c / (lam : ℝ)) :=
        mul_le_mul_of_nonneg_left hsp zero_le_two
    _ = 2 * (2 * Real.pi) ^ 3 * PeriodicPDE.derivSeminorm 1 c / (lam : ℝ) := by ring

private theorem abs_integral_sum_color8_le {k : Fin 3 → ℤ} (hk : k ≠ 0)
    {m : Fin 8 → ℤ} (hm : ∀ c, m c ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ} (hFc : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c))
    (M : ℝ) (hM : ∀ c, PeriodicPDE.derivSeminorm 1 (Fc c) ≤ M) :
    |∫ y : PeriodicPDE.Torus3, ∑ c : Fin 8, (2 : ℝ) * (Fc c y *
        PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re| ≤
      16 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) := by
  rw [integral_finsetSum Finset.univ fun c _ ↦
    integrable_of_continuous (isPeriodicSmooth_two_re_osc (hFc c) _).continuous]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c : Fin 8, |∫ y : PeriodicPDE.Torus3, (2 : ℝ) * (Fc c y *
          PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re|
      ≤ ∑ _c : Fin 8, 2 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) :=
        Finset.sum_le_sum fun c _ ↦ (abs_integral_two_re_osc_le hk (hm c) hlam (hFc c)).trans <|
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM c) (by positivity))
            (Nat.cast_nonneg lam)
    _ = 16 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem abs_integral_sum_colorPair_le {k : Fin 3 → ℤ} (hk : k ≠ 0)
    {lam : ℕ} (hlam : 1 ≤ lam)
    {P1 P2 : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ}
    (hP1 : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P1 c₁ c₂))
    (hP2 : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P2 c₁ c₂))
    (M : ℝ)
    (hM1 : ∀ c₁ c₂, c₁ ≠ c₂ → PeriodicPDE.derivSeminorm 1 (P1 c₁ c₂) ≤ M)
    (hM2 : ∀ c₁ c₂, c₁ ≠ c₂ → PeriodicPDE.derivSeminorm 1 (P2 c₁ c₂) ≤ M) :
    |∫ y : PeriodicPDE.Torus3, ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.erase c₁,
        ((2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
          ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
        (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
          ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re)| ≤
      224 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) := by
  have hpair_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      (2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
      (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re) :=
    fun c₁ c₂ ↦ (isPeriodicSmooth_two_re_osc (hP1 c₁ c₂) _).add
      (isPeriodicSmooth_two_re_osc (hP2 c₁ c₂) _)
  rw [integral_finsetSum Finset.univ fun c₁ _ ↦
    integrable_of_continuous (isPeriodicSmooth_finset_sum _ fun c₂ _ ↦ hpair_sm c₁ c₂).continuous]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c₁ : Fin 8, 28 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) :=
        Finset.sum_le_sum fun c₁ _ ↦ by
          rw [integral_finsetSum (Finset.univ.erase c₁) fun c₂ _ ↦
            integrable_of_continuous (hpair_sm c₁ c₂).continuous]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ _c₂ ∈ Finset.univ.erase c₁, 4 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) :=
                Finset.sum_le_sum fun c₂ hc₂ ↦ by
                  have hne : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂).symm
                  rw [integral_add (integrable_of_continuous (isPeriodicSmooth_two_re_osc
                    (hP1 c₁ c₂) _).continuous) (integrable_of_continuous
                    (isPeriodicSmooth_two_re_osc (hP2 c₁ c₂) _).continuous)]
                  have h1 := (abs_integral_two_re_osc_le hk
                    (by positivity : ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ) ≠ 0) hlam
                    (hP1 c₁ c₂)).trans <| div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hM1 c₁ c₂ hne) (by positivity))
                      (Nat.cast_nonneg lam)
                  have h2 := (abs_integral_two_re_osc_le hk (two_pow_sub_ne_zero hne) hlam
                    (hP2 c₁ c₂)).trans <| div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hM2 c₁ c₂ hne) (by positivity))
                      (Nat.cast_nonneg lam)
                  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
            _ = 28 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) := by
                simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₁),
                  nsmul_eq_mul]; ring
    _ = 224 * (2 * Real.pi) ^ 3 * M / (lam : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem exists_stDerivSeminorm_amp_mul_le (r : ℕ)
    (F G : ℕ → (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℝ → ℝ)
    (hF_sm : ∀ μ l, IsSpaceTimeSmooth (F μ l)) (hG_sm : ∀ μ l, IsSpaceTimeSmooth (G μ l))
    (hFb : ∀ k : ℕ, ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l, stCmNorm k (F μ l) ≤ C * (μ : ℝ) ^ k)
    (hGb : ∀ k : ℕ, ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l, stCmNorm k (G μ l) ≤ C * (μ : ℝ) ^ k) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l l' : Fin 3 → ℤ, ∀ j ≤ r,
      stDerivSeminorm j (fun x t ↦ F μ l x t * G μ l' x t) ≤ C * (μ : ℝ) ^ j := by
  choose cF hcF_pos hcF using hFb
  choose cG hcG_pos hcG using hGb
  let CF : ℝ := ∑ k ∈ Finset.range (r + 1), cF k
  let CG : ℝ := ∑ k ∈ Finset.range (r + 1), cG k
  have hCF_pos : 0 < CF :=
    Finset.sum_pos (fun k _ ↦ hcF_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  have hCG_pos : 0 < CG :=
    Finset.sum_pos (fun k _ ↦ hcG_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  let B : ℝ := 1 + ‖ContinuousLinearMap.mul ℝ ℝ‖
  refine ⟨B * (2 ^ r : ℝ) * CF * CG, by positivity, fun μ hμ l l' j hj ↦ ?_⟩
  have hbil := stDerivSeminorm_bilin_le (ContinuousLinearMap.mul ℝ ℝ) j (hF_sm μ l) (hG_sm μ l')
  have hsum : ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) *
      stDerivSeminorm k (F μ l) * stDerivSeminorm (j - k) (G μ l') ≤
      (2 ^ r : ℝ) * (CF * CG * (μ : ℝ) ^ j) :=
    (Finset.sum_le_sum fun k hk ↦ by
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : stDerivSeminorm k (F μ l) ≤ CF * (μ : ℝ) ^ k :=
        ((stDerivSeminorm_le_stCmNorm le_rfl _).trans (hcF k μ hμ l)).trans <|
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ ↦ (hcF_pos m).le)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkj.trans hj)))) (by positivity)
      have h2 : stDerivSeminorm (j - k) (G μ l') ≤ CG * (μ : ℝ) ^ (j - k) :=
        ((stDerivSeminorm_le_stCmNorm le_rfl _).trans (hcG (j - k) μ hμ l')).trans <|
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ ↦ (hcG_pos m).le)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le j k).trans hj)))) (by positivity)
      have hpow : (μ : ℝ) ^ k * (μ : ℝ) ^ (j - k) = (μ : ℝ) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hkj]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (stDerivSeminorm_nonneg _ _) (by positivity)).trans_eq (by rw [← hpow]; ring)).trans
      (sum_choose_mul_const_le hj (by positivity))
  exact hbil.trans <| (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans <| by
    have hnn : 0 ≤ (2 ^ r : ℝ) * (CF * CG * (μ : ℝ) ^ j) := by positivity
    have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ B := by simp only [B]; linarith
    nlinarith

private theorem color_pair_sum_eq {α : Type*} [AddCommMonoid α]
    (S : Finset (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → (Fin 3 → ℤ) → α) :
    ∑ l ∈ S, ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l), F l l' =
      ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.erase c₁,
        ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
          ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), F l l' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  have hinner : ∀ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l), F l l' =
        ∑ c₂ ∈ Finset.univ.erase c₁,
          ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), F l l' := fun l hl ↦ by
    have hcol : latticeColor l = c₁ := (Finset.mem_filter.mp hl).2
    have hfilt : S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l) =
        S.filter (fun l' ↦ latticeColor l' ∈ Finset.univ.erase c₁) := by ext l'; simp [hcol]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ.erase c₁)
      (fun l' hl' ↦ (Finset.mem_filter.mp hl').2)]
    refine Finset.sum_congr rfl fun c₂ hc₂ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l'; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hc₂⟩, h2⟩⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

private theorem inner_wMainMode_eq (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (u : Vec3) (x : PeriodicPDE.Torus3) (t : ℝ) :
    inner ℝ (wMainMode cfg μ lam l x t) u =
      (2 : ℝ) * (((bAmp cfg μ l x t : ℂ) *
        (∑ j : Fin 3, (u j : ℂ) * beltramiVec cfg.k cfg.A j) *
        timePhase cfg.k μ lam l t) * PeriodicPDE.oscExp (modeFreq cfg.k lam l) x).re := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, wMainMode_apply, modeWave_apply]
  have hsum : ∑ j : Fin 3, (u j : ℂ) * beltramiVec cfg.k cfg.A j *
      ((bAmp cfg μ l x t : ℂ) * timePhase cfg.k μ lam l t *
        PeriodicPDE.oscExp (modeFreq cfg.k lam l) x) =
      ((bAmp cfg μ l x t : ℂ) * (∑ j : Fin 3, (u j : ℂ) * beltramiVec cfg.k cfg.A j) *
        timePhase cfg.k μ lam l t) * PeriodicPDE.oscExp (modeFreq cfg.k lam l) x := by
    rw [← Finset.sum_mul]; ring
  rw [← hsum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (u j : ℝ) * ((2 : ℝ) * ((bAmp cfg μ l x t : ℂ) *
      (beltramiVec cfg.k cfg.A j *
        (timePhase cfg.k μ lam l t * PeriodicPDE.oscExp (modeFreq cfg.k lam l) x))).re) =
      (2 : ℝ) * ((u j : ℝ) * ((bAmp cfg μ l x t : ℂ) *
      (beltramiVec cfg.k cfg.A j *
        (timePhase cfg.k μ lam l t * PeriodicPDE.oscExp (modeFreq cfg.k lam l) x))).re) := by ring
  rw [h1, ← Complex.re_ofReal_mul]; congr 2; ring

private theorem exists_derivSeminorm_bAmp_inner_beltrami_le (cfg : SubstepConfig)
    {u : PeriodicPDE.Torus3 → ℝ → Vec3} (hu : IsSpaceTimeSmooth u) (r : ℕ) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l : Fin 3 → ℤ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m ≤ r,
      PeriodicPDE.derivSeminorm m (fun y ↦
        (bAmp cfg μ l y t : ℂ) * ∑ j : Fin 3, (u y t j : ℂ) * beltramiVec cfg.k cfg.A j) ≤
      C * (μ : ℝ) ^ m := by
  let U : PeriodicPDE.Torus3 → ℝ → ℂ := fun y s ↦
    ∑ j : Fin 3, (u y s j : ℂ) * beltramiVec cfg.k cfg.A j
  have hU_sm : IsSpaceTimeSmooth U :=
    isSpaceTimeSmooth_sum Finset.univ fun j _ ↦
      ((hu.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff).comp_smooth
        Complex.ofRealCLM.contDiff).mul (IsSpaceTimeSmooth.const _)
  choose cb hcb_pos hcb using fun k ↦ exists_stCmNorm_bAmp_le cfg k
  let Cb : ℝ := ∑ k ∈ Finset.range (r + 1), cb k
  have hCb_pos : 0 < Cb :=
    Finset.sum_pos (fun k _ ↦ hcb_pos k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
  let MU : ℝ := 1 + stCmNorm r U
  have hMU_pos : 0 < MU := by dsimp only [MU]; linarith [stCmNorm_nonneg r U]
  let B : ℝ := 1 + ‖ContinuousLinearMap.mul ℝ ℂ‖
  refine ⟨B * (2 ^ r : ℝ) * Cb * MU, by positivity, fun μ hμ l t ht m hm ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hbC_sm := isPeriodicSmooth_ofReal ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht)
  have hbil := PeriodicPDE.derivSeminorm_bilin_le (ContinuousLinearMap.mul ℝ ℂ) m
    (hbC_sm.contDiff m) ((hU_sm.isPeriodicSmooth ht).contDiff m)
  have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
      PeriodicPDE.derivSeminorm k (fun y ↦ (bAmp cfg μ l y t : ℂ)) *
      PeriodicPDE.derivSeminorm (m - k) (fun y ↦ U y t) ≤
      (2 ^ r : ℝ) * (Cb * MU * (μ : ℝ) ^ m) :=
    (Finset.sum_le_sum fun k hk ↦ by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : PeriodicPDE.derivSeminorm k (fun y ↦ (bAmp cfg μ l y t : ℂ)) ≤ Cb * (μ : ℝ) ^ m :=
        ((derivSeminorm_ofReal_le k
          (((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht).contDiff k)).trans <|
          (derivSeminorm_le_stDerivSeminorm k (isSpaceTimeSmooth_bAmp cfg μ l) ht).trans <|
          (stDerivSeminorm_le_stCmNorm le_rfl _).trans (hcb k μ hμ l)).trans <| mul_le_mul
            (Finset.single_le_sum (fun n _ ↦ (hcb_pos n).le)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le (hkm.trans hm))))
            (pow_le_pow_right₀ hμ1 hkm) (by positivity) hCb_pos.le
      have h2 : PeriodicPDE.derivSeminorm (m - k) (fun y ↦ U y t) ≤ MU :=
        ((derivSeminorm_le_stDerivSeminorm (m - k) hU_sm ht).trans
          (stDerivSeminorm_le_stCmNorm ((Nat.sub_le m k).trans hm) U)).trans (by
            dsimp only [MU]; linarith)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
        (PeriodicPDE.derivSeminorm_nonneg _ _) (by positivity)).trans_eq (by ring)).trans
      (sum_choose_mul_const_le hm (by positivity))
  exact hbil.trans <| (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans <| by
    have hnn : 0 ≤ (2 ^ r : ℝ) * (Cb * MU * (μ : ℝ) ^ m) := by positivity
    have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ B := by simp only [B]; linarith
    nlinarith

/-! ### Part 6: Per-Substep Kinetic Energy Integral Estimates -/

private theorem abs_integral_le_vol_mul {f : PeriodicPDE.Torus3 → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x : PeriodicPDE.Torus3, |f x| ≤ M) :
    |∫ x : PeriodicPDE.Torus3, f x| ≤ (2 * Real.pi) ^ 3 * M := by
  have hint := integrable_of_continuous hf
  have h1 : |∫ x : PeriodicPDE.Torus3, f x| ≤ ∫ x : PeriodicPDE.Torus3, |f x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have h2 := integral_mono hint.abs (integrable_const M) hM
  have h3 : ∫ _x : PeriodicPDE.Torus3, M = (2 * Real.pi) ^ 3 * M := by
    rw [integral_const, smul_eq_mul, PeriodicPDE.volume_torus_real 3]
  linarith

/-- Stationary-phase cancellation of the cross energy integral between any smooth periodic vector
field `u` and the velocity perturbation `wTotal`:
`|∫_{T³} ⟪u(x, t), wTotal(x, t)⟫ dx| ≤ C μ / λ`. -/
theorem exists_abs_integral_inner_wTotal_le (cfg : SubstepConfig)
    {u : PeriodicPDE.Torus3 → ℝ → Vec3} (hu : IsSpaceTimeSmooth u) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ x : PeriodicPDE.Torus3, inner ℝ (u x t) (wTotal cfg μ lam x t)| ≤
        C * (μ : ℝ) / (lam : ℝ) := by
  classical
  obtain ⟨Cm, hCm_pos, hm⟩ := exists_derivSeminorm_bAmp_inner_beltrami_le cfg hu 1
  obtain ⟨Cc, hCc_pos, hCc⟩ := exists_stSupNorm_wCorr_le cfg
  set V : ℝ := (2 * Real.pi) ^ 3
  have hV_pos : 0 < V := pow_pos Real.two_pi_pos 3
  refine ⟨16 * V * Cm + V * (1 + stSupNorm u) * Cc, by
      have := stSupNorm_nonneg u; positivity, fun μ lam hμ hlam t ht ↦ ?_⟩
  have hsm_m := (isSpaceTimeSmooth_inner_vec_local hu
    (isSpaceTimeSmooth_wMain cfg μ lam)).isPeriodicSmooth ht
  have hsm_c := (isSpaceTimeSmooth_inner_vec_local hu
    (isSpaceTimeSmooth_wCorr cfg μ lam)).isPeriodicSmooth ht
  have hsplit : (fun x ↦ inner ℝ (u x t) (wTotal cfg μ lam x t)) =
      fun x ↦ inner ℝ (u x t) (wMain cfg μ lam x t) + inner ℝ (u x t) (wCorr cfg μ lam x t) := by
    ext x; simp [wTotal_apply, inner_add_right]
  rw [hsplit, integral_add (integrable_of_continuous hsm_m.continuous)
    (integrable_of_continuous hsm_c.continuous)]
  let G : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℂ := fun l y ↦
    (bAmp cfg μ l y t : ℂ) * ∑ j : Fin 3, (u y t j : ℂ) * beltramiVec cfg.k cfg.A j
  have hG_sm : ∀ l, PeriodicPDE.IsPeriodicSmooth (G l) := fun l ↦
    (isPeriodicSmooth_ofReal ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht)).mul
      (isPeriodicSmooth_finset_sum Finset.univ fun j _ ↦
        isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
          ((hu.isPeriodicSmooth ht).comp_smooth
            (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff)) _)
  let Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c),
      G l y * timePhase cfg.k μ lam l t
  have hFc_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c) := fun c ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ isPeriodicSmooth_mul_const_complex (hG_sm l) _
  have hmain_eq : (fun y ↦ inner ℝ (u y t) (wMain cfg μ lam y t)) =
      fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Fc c y * PeriodicPDE.oscExp
        (fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re := by
    ext y
    rw [real_inner_comm, wMain_apply, sum_inner,
      ← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [Fc]; rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [inner_wMainMode_eq, modeFreq_eq_color_mul cfg.k lam (Finset.mem_filter.mp hl).2]
  have hB1 : |∫ x : PeriodicPDE.Torus3, inner ℝ (u x t) (wMain cfg μ lam x t)| ≤
      16 * V * Cm * (μ : ℝ) / (lam : ℝ) := by
    rw [hmain_eq]
    refine (abs_integral_sum_color8_le cfg.hk (m := fun c ↦ ((2 ^ (c : ℕ) : ℕ) : ℤ))
      (fun c ↦ by positivity) hlam hFc_sm (Cm * (μ : ℝ)) fun c ↦
      derivSeminorm_colorGroup_le 1 (activeBox cfg μ) (cfg.hv.isPeriodicSmooth ht).continuous μ c
        (f := fun l y ↦ G l y * timePhase cfg.k μ lam l t)
        (fun l _ ↦ (isPeriodicSmooth_mul_const_complex (hG_sm l) _).contDiff 1)
        (fun l _ y hne ↦ (latticeCutoff_support fun h0 ↦ hne (by simp [G, bAmp_apply, h0])).le)
        (by positivity)
        (fun l _ _ ↦ by
          rw [derivSeminorm_mul_const_complex 1 _ ((hG_sm l).contDiff 1), norm_timePhase, one_mul]
          exact (hm μ hμ l t ht 1 le_rfl).trans_eq (by rw [pow_one]))).trans_eq
      (by simp only [V]; ring)
  have hB2 : |∫ x : PeriodicPDE.Torus3, inner ℝ (u x t) (wCorr cfg μ lam x t)| ≤
      V * (1 + stSupNorm u) * Cc * (μ : ℝ) / (lam : ℝ) := by
    refine (abs_integral_le_vol_mul hsm_c.continuous
      (M := (1 + stSupNorm u) * (Cc * (μ : ℝ) / (lam : ℝ))) fun x ↦ ?_).trans_eq (by ring)
    have hu_le : ‖u x t‖ ≤ 1 + stSupNorm u :=
      (norm_le_stSupNorm hu.continuous_uncurry x ht).trans (by linarith)
    have hc_le : ‖wCorr cfg μ lam x t‖ ≤ Cc * (μ : ℝ) / (lam : ℝ) :=
      (norm_le_stSupNorm (isSpaceTimeSmooth_wCorr cfg μ lam).continuous_uncurry x ht).trans
        (hCc μ lam hμ hlam)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hu_le hc_le (norm_nonneg _) (by linarith [stSupNorm_nonneg u]))
  exact (abs_add_le _ _).trans <| (add_le_add hB1 hB2).trans_eq (by ring)

private theorem trace_oscMat_eq (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (oscMat cfg μ lam x t).trace =
      (∑ l ∈ activeBox cfg μ, (2 : ℝ) *
        ((((bAmp cfg μ l x t) ^ 2 : ℝ) : ℂ) *
          (∑ i : Fin 3, beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i) *
          modeWave cfg.k μ lam l x t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ,
        ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l),
          ((2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
            (∑ i : Fin 3, beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i) *
            (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
          (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
            (∑ i : Fin 3, beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A i)) *
            (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re) := by
  classical
  have htwo_re : ∀ z₁ z₂ : ℂ, (2 * z₁.re) * (2 * z₂.re) =
      2 * (z₁ * z₂).re + 2 * (z₁ * conj z₂).re := fun z₁ z₂ ↦ by
    have hC : ((z₁ + conj z₁) * (z₂ + conj z₂)).re = (2 * z₁.re) * (2 * z₂.re) := by
      simp only [Complex.add_conj, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
    have hexp : (z₁ + conj z₁) * (z₂ + conj z₂) =
        (z₁ * z₂ + conj (z₁ * z₂)) + (z₁ * conj z₂ + conj (z₁ * conj z₂)) := by
      simp only [map_mul, starRingEnd_self_apply]; ring
    rw [← hC, hexp, Complex.add_re, Complex.add_conj, Complex.add_conj]; simp
  have htr_off : ∀ l l' : Fin 3 → ℤ,
      (outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l' x t)).trace =
        (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
          (∑ i : Fin 3, beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i) *
          (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
        (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
          (∑ i : Fin 3, beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A i)) *
          (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re := fun l l' ↦ by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, outerProd_apply, wMainMode_apply, Complex.re_ofReal_mul]
    have hterm : ∀ i : Fin 3,
        2 * (bAmp cfg μ l x t * (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t).re) *
          (2 * (bAmp cfg μ l' x t *
            (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l' x t).re)) =
        (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i) *
          (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t)).re +
        (2 : ℝ) * (((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ) *
          (beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A i)) *
          (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t))).re := fun i ↦ by
      have hp := htwo_re (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t)
        (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l' x t)
      have h1 : (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t) *
          (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l' x t) =
          beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i *
            (modeWave cfg.k μ lam l x t * modeWave cfg.k μ lam l' x t) := by ring
      have h2 : (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l x t) *
          conj (beltramiVec cfg.k cfg.A i * modeWave cfg.k μ lam l' x t) =
          beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A i) *
            (modeWave cfg.k μ lam l x t * conj (modeWave cfg.k μ lam l' x t)) := by
        rw [map_mul]; ring
      rw [h1, h2] at hp
      rw [mul_assoc ((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_assoc ((bAmp cfg μ l x t * bAmp cfg μ l' x t : ℝ) : ℂ), Complex.re_ofReal_mul]
      linear_combination (bAmp cfg μ l x t * bAmp cfg μ l' x t) * hp
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
  rw [oscMat_eq_sum cfg μ lam x ht, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace, smul_eq_mul, smul_eq_mul]
    simp only [Matrix.diag_apply, Matrix.map_apply, Matrix.smul_apply, complexOuterProd_apply,
      smul_eq_mul, ← Complex.re_sum, ← Finset.mul_sum]
    have hsw : bAmp cfg μ l x t ^ 2 * (2 * (modeWave cfg.k μ lam l x t ^ 2 *
          ∑ i : Fin 3, beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i).re) =
        2 * (bAmp cfg μ l x t ^ 2 * (modeWave cfg.k μ lam l x t ^ 2 *
          ∑ i : Fin 3, beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i).re) := by ring
    rw [hsw, ← Complex.re_ofReal_mul]; congr 2; ring
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.trace_sum]
    refine (Finset.sum_subset
      (s₁ := (activeBox cfg μ).filter (fun l' ↦ latticeColor l' ≠ latticeColor l))
      (fun l' hl' ↦ by
        rw [Finset.mem_filter] at hl'
        exact Finset.mem_erase.mpr ⟨fun h ↦ hl'.2 (congrArg latticeColor h), hl'.1⟩)
      (fun l' hl' hnot ↦ by
        rw [Finset.mem_erase] at hl'
        have hcol : latticeColor l' = latticeColor l := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hl'.2, hne⟩)
        have hzero : bAmp cfg μ l x t * bAmp cfg μ l' x t = 0 := by
          by_contra h0; rw [bAmp_apply, bAmp_apply] at h0
          exact latticeColor_ne_of_overlap hl'.1.symm
            (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
            (left_ne_zero_of_mul (right_ne_zero_of_mul h0)) hcol.symm
        rw [htr_off, hzero]; simp)).symm.trans (Finset.sum_congr rfl fun l' _ ↦ htr_off l l')

private theorem norm_sq_wMain_sub_eq_trace_oscMat (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    ‖wMain cfg μ lam x t‖ ^ 2 - cfg.a x t ^ 2 * (projOrtho cfg.k).trace =
      (oscMat cfg μ lam x t).trace := by
  rw [oscMat_apply, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  congr 1; rw [EuclideanSpace.norm_sq_eq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag_apply, outerProd_apply, Real.norm_eq_abs, sq]

/-- Per-substep kinetic energy estimate for the velocity perturbation `wTotal`:
`|∫ ‖wTotal‖² - ∫ a² tr(Id - (k/|k|)⊗(k/|k|))| ≤ C μ² / λ` for `1 ≤ μ ≤ λ`. -/
theorem exists_abs_integral_norm_sq_wTotal_sub_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(∫ x : PeriodicPDE.Torus3, ‖wTotal cfg μ lam x t‖ ^ 2) -
        ∫ x : PeriodicPDE.Torus3, cfg.a x t ^ 2 * (projOrtho cfg.k).trace| ≤
        C * (μ : ℝ) ^ 2 / (lam : ℝ) := by
  classical
  obtain ⟨Cbb, hCbb_pos, hbb⟩ := exists_stDerivSeminorm_amp_mul_le 1
    (bAmp cfg) (bAmp cfg) (isSpaceTimeSmooth_bAmp cfg) (isSpaceTimeSmooth_bAmp cfg)
    (exists_stCmNorm_bAmp_le cfg) (exists_stCmNorm_bAmp_le cfg)
  obtain ⟨Cc, hCc_pos, hCc⟩ := exists_stSupNorm_wCorr_le cfg
  set V : ℝ := (2 * Real.pi) ^ 3
  have hV_pos : 0 < V := pow_pos Real.two_pi_pos 3
  set ζ₁ : ℂ := ∑ i : Fin 3, beltramiVec cfg.k cfg.A i * beltramiVec cfg.k cfg.A i
  set ζ₂ : ℂ := ∑ i : Fin 3, beltramiVec cfg.k cfg.A i * conj (beltramiVec cfg.k cfg.A i)
  set Kζ : ℝ := 1 + ‖ζ₁‖ + ‖ζ₂‖
  have hKζ_pos : 0 < Kζ := by linarith [norm_nonneg ζ₁, norm_nonneg ζ₂]
  set Cosc : ℝ := 240 * V * Kζ * Cbb
  set Ccr : ℝ := V * (12 * stSupNorm cfg.a * Cc + Cc ^ 2)
  have hCcr_nn : 0 ≤ Ccr := by have := stSupNorm_nonneg cfg.a; positivity
  refine ⟨Cosc + Ccr, by positivity, fun μ lam hμ hle t ht ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_sq : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (μ : ℝ) / (lam : ℝ) ≤ 1 := (div_le_one hlam_pos).mpr (by exact_mod_cast hle)
  have hw_cont : Continuous (fun x ↦ ‖wTotal cfg μ lam x t‖ ^ 2) :=
    (((isSpaceTimeSmooth_wTotal cfg μ lam).isPeriodicSmooth ht).continuous.norm).pow 2
  have ha_cont : Continuous (fun x ↦ cfg.a x t ^ 2 * (projOrtho cfg.k).trace) :=
    (((cfg.ha.isPeriodicSmooth ht).continuous).pow 2).mul continuous_const
  have hosc_cont : Continuous (fun x ↦ (oscMat cfg μ lam x t).trace) := by
    have heq : (fun x ↦ (oscMat cfg μ lam x t).trace) = fun x ↦
        oscMat cfg μ lam x t 0 0 + oscMat cfg μ lam x t 1 1 + oscMat cfg μ lam x t 2 2 := by
      ext x; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    rw [heq]
    have hM := ((isSpaceTimeSmooth_oscMat cfg μ lam).isPeriodicSmooth ht).continuous
    exact ((hM.matrix_elem 0 0).add (hM.matrix_elem 1 1)).add (hM.matrix_elem 2 2)
  have hcr_cont : Continuous (fun x ↦ 2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
      ‖wCorr cfg μ lam x t‖ ^ 2) :=
    (continuous_const.mul
      (((isSpaceTimeSmooth_wMain cfg μ lam).isPeriodicSmooth ht).continuous.inner
        ((isSpaceTimeSmooth_wCorr cfg μ lam).isPeriodicSmooth ht).continuous)).add
      ((((isSpaceTimeSmooth_wCorr cfg μ lam).isPeriodicSmooth ht).continuous.norm).pow 2)
  have hpt : (fun x ↦ ‖wTotal cfg μ lam x t‖ ^ 2 - cfg.a x t ^ 2 * (projOrtho cfg.k).trace) =
      fun x ↦ (oscMat cfg μ lam x t).trace +
        (2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t) + ‖wCorr cfg μ lam x t‖ ^ 2) := by
    ext x; rw [wTotal_apply, norm_add_sq_real, ← norm_sq_wMain_sub_eq_trace_oscMat]; ring
  rw [← integral_sub (integrable_of_continuous hw_cont) (integrable_of_continuous ha_cont),
    hpt, integral_add (integrable_of_continuous hosc_cont) (integrable_of_continuous hcr_cont)]
  have hbb_sm : ∀ l l' : Fin 3 → ℤ, ∀ ζ φ : ℂ, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ * φ) := fun l l' ζ φ ↦
    isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
      (((isSpaceTimeSmooth_bAmp cfg μ l).mul (isSpaceTimeSmooth_bAmp cfg μ l')).isPeriodicSmooth
        ht)) ζ) φ
  have hbb_bd : ∀ l l' : Fin 3 → ℤ, ∀ (ζ φ : ℂ), ‖ζ‖ ≤ Kζ → ‖φ‖ = 1 →
      PeriodicPDE.derivSeminorm 1 (fun y ↦
        ((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ * φ) ≤ Kζ * Cbb * (μ : ℝ) :=
    fun l l' ζ φ hζ hφ ↦ by
      have hsm_r := ((isSpaceTimeSmooth_bAmp cfg μ l).mul
        (isSpaceTimeSmooth_bAmp cfg μ l')).isPeriodicSmooth ht
      have hsm_c := isPeriodicSmooth_ofReal hsm_r
      rw [derivSeminorm_mul_const_complex 1 φ
        ((isPeriodicSmooth_mul_const_complex hsm_c ζ).contDiff 1), hφ, one_mul,
        derivSeminorm_mul_const_complex 1 ζ (hsm_c.contDiff 1)]
      have h1 : PeriodicPDE.derivSeminorm 1 (fun y ↦ bAmp cfg μ l y t * bAmp cfg μ l' y t) ≤
          Cbb * (μ : ℝ) :=
        (derivSeminorm_le_stDerivSeminorm 1
          ((isSpaceTimeSmooth_bAmp cfg μ l).mul (isSpaceTimeSmooth_bAmp cfg μ l')) ht).trans
          (by simpa [pow_one] using hbb μ hμ l l' 1 le_rfl)
      exact (mul_le_mul hζ ((derivSeminorm_ofReal_le 1 (hsm_r.contDiff 1)).trans h1)
        (PeriodicPDE.derivSeminorm_nonneg _ _) hKζ_pos.le).trans_eq (by ring)
  let Dc : Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c),
      ((bAmp cfg μ l y t * bAmp cfg μ l y t : ℝ) : ℂ) * ζ₁ * timePhase cfg.k μ lam l t ^ 2
  let P1c : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c₁ c₂ y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' = c₂),
        ((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ₁ *
          (timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t)
  let P2c : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c₁ c₂ y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' = c₂),
        ((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ₂ *
          (timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t))
  have hDc_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (Dc c) := fun c ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ hbb_sm l l ζ₁ _
  have hP1c_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P1c c₁ c₂) := fun c₁ c₂ ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦
      isPeriodicSmooth_finset_sum _ fun l' _ ↦ hbb_sm l l' ζ₁ _
  have hP2c_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P2c c₁ c₂) := fun c₁ c₂ ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦
      isPeriodicSmooth_finset_sum _ fun l' _ ↦ hbb_sm l l' ζ₂ _
  have htr_eq : (fun y ↦ (oscMat cfg μ lam y t).trace) =
      fun y ↦ (∑ c : Fin 8, (2 : ℝ) * (Dc c y * PeriodicPDE.oscExp
          (fun n ↦ ((lam : ℤ) * ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re) +
        ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.erase c₁,
          ((2 : ℝ) * (P1c c₁ c₂ y * PeriodicPDE.oscExp
            (fun n ↦ ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re +
          (2 : ℝ) * (P2c c₁ c₂ y * PeriodicPDE.oscExp
            (fun n ↦ ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) *
              cfg.k n) y).re) := by
    ext y; rw [trace_oscMat_eq cfg μ lam y ht]; congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [Dc]; rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [modeWave_sq_eq, freqMult_def, (Finset.mem_filter.mp hl).2, freq_two_mul_color_eq]
      congr 2; rw [sq]; ring
    · rw [color_pair_sum_eq (activeBox cfg μ)]
      refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
      dsimp only [P1c, P2c]
      rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, Complex.re_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul, Complex.re_sum, Complex.re_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l' hl' ↦ ?_
      rw [modeWave_mul_modeWave_eq, modeWave_mul_conj_modeWave_eq, freqMult_def, freqMult_def,
        (Finset.mem_filter.mp hl).2, (Finset.mem_filter.mp hl').2, freq_add_color_eq]
      congr 1
      · congr 2; change _ = (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ₁ *
          (timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t)) * _; ring
      · congr 2; change _ = (((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ₂ *
          (timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t))) * _; ring
  have hB_osc : |∫ x : PeriodicPDE.Torus3, (oscMat cfg μ lam x t).trace| ≤
      Cosc * (μ : ℝ) ^ 2 / (lam : ℝ) := by
    have hdiag_int := integrable_of_continuous (isPeriodicSmooth_finset_sum Finset.univ fun c _ ↦
      isPeriodicSmooth_two_re_osc (hDc_sm c)
        (fun n ↦ ((lam : ℤ) * ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n)).continuous
    have hoff_int := integrable_of_continuous
      (isPeriodicSmooth_colorPair_sum cfg.k lam hP1c_sm hP2c_sm).continuous
    rw [htr_eq, integral_add hdiag_int hoff_int]
    have hD_le := abs_integral_sum_color8_le cfg.hk (m := fun c ↦ ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ))
      (fun c ↦ by positivity) hlam hDc_sm (Kζ * Cbb * (μ : ℝ)) fun c ↦
      derivSeminorm_colorGroup_le 1 (activeBox cfg μ) (cfg.hv.isPeriodicSmooth ht).continuous μ c
        (f := fun l y ↦
          ((bAmp cfg μ l y t * bAmp cfg μ l y t : ℝ) : ℂ) * ζ₁ * timePhase cfg.k μ lam l t ^ 2)
        (fun l _ ↦ (hbb_sm l l ζ₁ _).contDiff 1)
        (fun l _ y hne ↦ (latticeCutoff_support fun h0 ↦ hne (by simp [bAmp_apply, h0])).le)
        (by positivity)
        (fun l _ _ ↦ hbb_bd l l ζ₁ _ (by linarith [norm_nonneg ζ₂])
          (by rw [norm_pow, norm_timePhase]; norm_num))
    have hO_le := abs_integral_sum_colorPair_le cfg.hk hlam hP1c_sm hP2c_sm (Kζ * Cbb * (μ : ℝ))
      (fun c₁ c₂ _ ↦ derivSeminorm_colorPairGroup_le 1 (activeBox cfg μ)
        (cfg.hv.isPeriodicSmooth ht).continuous μ c₁ c₂
        (g := fun l l' y ↦ ((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ₁ *
          (timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t))
        (fun l _ l' _ ↦ (hbb_sm l l' ζ₁ _).contDiff 1)
        (fun l _ l' _ y hne' ↦
          ⟨(latticeCutoff_support fun h0 ↦ hne' (by simp [bAmp_apply, h0])).le,
           (latticeCutoff_support fun h0 ↦ hne' (by simp [bAmp_apply, h0])).le⟩)
        (by positivity)
        (fun l _ l' _ _ _ ↦ hbb_bd l l' ζ₁ _ (by linarith [norm_nonneg ζ₂])
          (by rw [norm_mul, norm_timePhase, norm_timePhase, mul_one])))
      (fun c₁ c₂ _ ↦ derivSeminorm_colorPairGroup_le 1 (activeBox cfg μ)
        (cfg.hv.isPeriodicSmooth ht).continuous μ c₁ c₂
        (g := fun l l' y ↦ ((bAmp cfg μ l y t * bAmp cfg μ l' y t : ℝ) : ℂ) * ζ₂ *
          (timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t)))
        (fun l _ l' _ ↦ (hbb_sm l l' ζ₂ _).contDiff 1)
        (fun l _ l' _ y hne' ↦
          ⟨(latticeCutoff_support fun h0 ↦ hne' (by simp [bAmp_apply, h0])).le,
           (latticeCutoff_support fun h0 ↦ hne' (by simp [bAmp_apply, h0])).le⟩)
        (by positivity)
        (fun l _ l' _ _ _ ↦ hbb_bd l l' ζ₂ _ (by linarith [norm_nonneg ζ₁])
          (by rw [norm_mul, RCLike.norm_conj, norm_timePhase, norm_timePhase, mul_one])))
    exact (abs_add_le _ _).trans <| (add_le_add hD_le hO_le).trans <| by
      have hEq : 16 * (2 * Real.pi) ^ 3 * (Kζ * Cbb * (μ : ℝ)) / (lam : ℝ) +
          224 * (2 * Real.pi) ^ 3 * (Kζ * Cbb * (μ : ℝ)) / (lam : ℝ) =
          Cosc * (μ : ℝ) / (lam : ℝ) := by simp only [Cosc, V]; ring
      rw [hEq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_sq (by positivity))
        hlam_pos.le
  have hB_cr : |∫ x : PeriodicPDE.Torus3,
        (2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
          ‖wCorr cfg μ lam x t‖ ^ 2)| ≤ Ccr * (μ : ℝ) ^ 2 / (lam : ℝ) := by
    refine (abs_integral_le_vol_mul hcr_cont (M := (12 * stSupNorm cfg.a * Cc + Cc ^ 2) *
      (μ : ℝ) ^ 2 / (lam : ℝ)) fun x ↦ ?_).trans_eq (by simp only [Ccr]; ring)
    have hm_le := (norm_le_stSupNorm (isSpaceTimeSmooth_wMain cfg μ lam).continuous_uncurry x
      ht).trans (stSupNorm_wMain_le cfg μ lam)
    have hc_le := (norm_le_stSupNorm (isSpaceTimeSmooth_wCorr cfg μ lam).continuous_uncurry x
      ht).trans (hCc μ lam hμ hlam)
    have h1 : |2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t)| ≤
        12 * stSupNorm cfg.a * Cc * (μ : ℝ) / (lam : ℝ) := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      have hcs := (abs_real_inner_le_norm (wMain cfg μ lam x t) (wCorr cfg μ lam x t)).trans
        (mul_le_mul hm_le hc_le (norm_nonneg _) (by linarith [stSupNorm_nonneg cfg.a]))
      linarith [show 2 * (6 * stSupNorm cfg.a * (Cc * (μ : ℝ) / (lam : ℝ))) =
        12 * stSupNorm cfg.a * Cc * (μ : ℝ) / (lam : ℝ) by ring]
    have h2 : |‖wCorr cfg μ lam x t‖ ^ 2| ≤ Cc ^ 2 * (μ : ℝ) / (lam : ℝ) := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : ‖wCorr cfg μ lam x t‖ ^ 2 ≤
          (Cc ^ 2 * (μ : ℝ) / (lam : ℝ)) * ((μ : ℝ) / (lam : ℝ)) :=
        (pow_le_pow_left₀ (norm_nonneg _) hc_le 2).trans_eq (by ring)
      nlinarith [show 0 ≤ Cc ^ 2 * (μ : ℝ) / (lam : ℝ) by positivity]
    have hsum := ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq
      (show 12 * stSupNorm cfg.a * Cc * (μ : ℝ) / (lam : ℝ) + Cc ^ 2 * (μ : ℝ) / (lam : ℝ) =
        (12 * stSupNorm cfg.a * Cc + Cc ^ 2) * (μ : ℝ) / (lam : ℝ) by ring)
    exact hsum.trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμ_sq (by have := stSupNorm_nonneg cfg.a; positivity)) hlam_pos.le
  exact (abs_add_le _ _).trans <| (add_le_add hB_osc hB_cr).trans_eq (by ring)

/-- Per-substep kinetic energy increment estimate for the updated velocity field `vNext = v + w`:
`|∫ ‖vNext‖² - (∫ ‖v‖² + ∫ a² tr(Id - (k/|k|)⊗(k/|k|)))| ≤ C μ² / λ` for `1 ≤ μ ≤ λ`. -/
theorem exists_abs_integral_norm_sq_vNext_sub_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(∫ x : PeriodicPDE.Torus3, ‖vNext cfg μ lam x t‖ ^ 2) -
        ((∫ x : PeriodicPDE.Torus3, ‖cfg.v x t‖ ^ 2) +
          ∫ x : PeriodicPDE.Torus3, cfg.a x t ^ 2 * (projOrtho cfg.k).trace)| ≤
        C * (μ : ℝ) ^ 2 / (lam : ℝ) := by
  obtain ⟨C1, hC1_pos, h1⟩ := exists_abs_integral_inner_wTotal_le cfg cfg.hv
  obtain ⟨C2, hC2_pos, h2⟩ := exists_abs_integral_norm_sq_wTotal_sub_le cfg
  refine ⟨2 * C1 + C2, by positivity, fun μ lam hμ hle t ht ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_sq : (μ : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
  have hv_int : Integrable (fun x : PeriodicPDE.Torus3 ↦ ‖cfg.v x t‖ ^ 2) :=
    integrable_of_continuous (((cfg.hv.isPeriodicSmooth ht).continuous.norm).pow 2)
  have hw_int : Integrable (fun x : PeriodicPDE.Torus3 ↦ ‖wTotal cfg μ lam x t‖ ^ 2) :=
    integrable_of_continuous
      ((((isSpaceTimeSmooth_wTotal cfg μ lam).isPeriodicSmooth ht).continuous.norm).pow 2)
  have hc_int : Integrable (fun x : PeriodicPDE.Torus3 ↦
      2 * inner ℝ (cfg.v x t) (wTotal cfg μ lam x t)) :=
    integrable_of_continuous (continuous_const.mul
      ((cfg.hv.isPeriodicSmooth ht).continuous.inner
        ((isSpaceTimeSmooth_wTotal cfg μ lam).isPeriodicSmooth ht).continuous))
  have hvhc_int : Integrable (fun x : PeriodicPDE.Torus3 ↦
      ‖cfg.v x t‖ ^ 2 + 2 * inner ℝ (cfg.v x t) (wTotal cfg μ lam x t)) := hv_int.add hc_int
  have hexp : (fun x : PeriodicPDE.Torus3 ↦ ‖vNext cfg μ lam x t‖ ^ 2) =
      fun x ↦ (‖cfg.v x t‖ ^ 2 + 2 * inner ℝ (cfg.v x t) (wTotal cfg μ lam x t)) +
        ‖wTotal cfg μ lam x t‖ ^ 2 := by ext x; rw [vNext_apply, norm_add_sq_real]
  rw [hexp, integral_add hvhc_int hw_int, integral_add hv_int hc_int, integral_const_mul]
  have hrew : (∫ x, ‖cfg.v x t‖ ^ 2) + 2 * (∫ x, inner ℝ (cfg.v x t) (wTotal cfg μ lam x t)) +
      (∫ x, ‖wTotal cfg μ lam x t‖ ^ 2) -
      ((∫ x, ‖cfg.v x t‖ ^ 2) + ∫ x, cfg.a x t ^ 2 * (projOrtho cfg.k).trace) =
      2 * (∫ x, inner ℝ (cfg.v x t) (wTotal cfg μ lam x t)) +
      ((∫ x, ‖wTotal cfg μ lam x t‖ ^ 2) -
        ∫ x, cfg.a x t ^ 2 * (projOrtho cfg.k).trace) := by ring
  rw [hrew]
  have hb1 : |2 * ∫ x, inner ℝ (cfg.v x t) (wTotal cfg μ lam x t)| ≤
      2 * C1 * (μ : ℝ) ^ 2 / (lam : ℝ) := by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    have h1' := (h1 μ lam hμ hlam t ht).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμ_sq hC1_pos.le) (Nat.cast_nonneg lam)
    linarith [show 2 * (C1 * (μ : ℝ) ^ 2 / (lam : ℝ)) = 2 * C1 * (μ : ℝ) ^ 2 / (lam : ℝ) by ring]
  exact (abs_add_le _ _).trans <| (add_le_add hb1 (h2 μ lam hμ hle t ht)).trans_eq (by ring)

end Papers.arxiv_1511_03448
