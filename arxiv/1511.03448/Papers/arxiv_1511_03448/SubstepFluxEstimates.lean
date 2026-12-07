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
# Single-Direction Substep: Temperature Flux and Temperature Increment Estimates

This module establishes the stationary-phase and Schauder `C^{0,α}` Hölder and `C^0` supremum
estimates for the temperature flux increment `deltaFlux` and the temperature increment
`thetaNext - θ` across a single-direction convex integration substep:

1. **Oscillatory flux estimate (Lemmas 6.7, 9.7, and 12.7)**:
   `‖G(div(oscFlux))‖_{0,α} ≤ C μ³ / λ^{1 - α}` via color and color-pair grouping with stationary
   phase.
2. **Temperature-gradient advection estimate (Lemmas 6.7, 9.7, and 12.7)**:
   `‖G(⟪wTotal, ∇θ⟫)‖_{0,α} ≤ C μ / λ^{1 - α}` for `1 ≤ μ ≤ λ`, splitting `wTotal = wMain + wCorr`,
   and combining with `oscFlux` to give `‖G(div(oscFlux) + ⟪wTotal, ∇θ⟫)‖_{0,α} ≤ C μ³ / λ^{1 - α}`.
3. **Scalar transport estimate (Lemmas 6.8, 9.8, and 12.8)**:
   `‖G(transportScalar)‖_{0,α} ≤ C μ² / λ^{1 - α}` for `1 ≤ μ ≤ λ` via graded Hölder interpolation.
4. **Total flux increment estimate**: `‖deltaFlux‖₀ ≤ C (μ³ / λ^{1 - α} + 1 / μ)`.
5. **Temperature torus-average and increment bounds**: `|⨍ χ| ≤ C μ / λ` and
   `‖thetaNext - θ‖₀ ≤ 6 ‖β‖₀ + C μ / λ`.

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

private theorem isSpaceTimeSmooth_antiDivGrad_local {F : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.antiDivGrad (fun y ↦ F y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  exact PeriodicPDE.contDiffOn_antiDivGrad_param zero_lt_one ((isSpaceTimeSmooth_iff _).mp hF)

private theorem isSpaceTimeSmooth_inner_vec_local {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ inner ℝ (u x t) (v x t)) := by
  have heq : (fun x t ↦ inner ℝ (u x t) (v x t)) = fun x t ↦ ∑ i : Fin 3, u x t i * v x t i := by
    ext x t; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [heq]
  exact isSpaceTimeSmooth_sum Finset.univ fun i _ ↦
    (hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).mul
      (hv.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff)

private theorem antiDivGrad_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → PeriodicPDE.Torus3 → ℝ}
    (hF : ∀ i ∈ s, PeriodicPDE.IsPeriodicSmooth (F i)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.antiDivGrad (fun y ↦ ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, PeriodicPDE.antiDivGrad (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact congrFun PeriodicPDE.antiDivGrad_zero x
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, PeriodicPDE.antiDivGrad_add (hF a (Finset.mem_insert_self a s))
      (isPeriodicSmooth_finset_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      Pi.add_apply, Finset.sum_insert ha, ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private theorem holderNorm_antiDivGrad_finset_sum_le {ι : Type*} (s : Finset ι) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {F : ι → PeriodicPDE.Torus3 → ℝ}
    (hF : ∀ i ∈ s, PeriodicPDE.IsPeriodicSmooth (F i)) :
    PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ ∑ i ∈ s, F i y)) ≤
      ∑ i ∈ s, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (F i)) := by
  have hfun : PeriodicPDE.antiDivGrad (fun y ↦ ∑ i ∈ s, F i y) =
      ∑ i ∈ s, PeriodicPDE.antiDivGrad (F i) := by
    ext x
    rw [antiDivGrad_finset_sum s hF x, Finset.sum_apply]
  rw [hfun]
  exact PeriodicPDE.holderNorm_sum_le s 0 hα0 hα1 (fun i ↦ PeriodicPDE.antiDivGrad (F i))
    fun i hi ↦ (PeriodicPDE.isPeriodicSmooth_antiDivGrad (hF i hi)).contDiff 1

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

private theorem exists_holderNorm_antiDivGrad_two_re_osc_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (m : ℤ), m ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ M : ℝ, 0 ≤ M →
        (∀ r ≤ 2, PeriodicPDE.derivSeminorm r c ≤ M) →
          PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (c y *
            PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m) * k j) y).re)) ≤
          C * M / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨Csp, hCsp_pos, hsp⟩ := prop_A1_ii 1 le_rfl hα0 hα1
  refine ⟨10 * Csp, by positivity, fun k hk m hm lam hlam c hc M hM0 hM ↦ ?_⟩
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hrpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlam_pos _
  have hrpow_le : (lam : ℝ) ^ (1 - α) ≤ (lam : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith : 1 - α ≤ 1)
  let k' : Fin 3 → ℤ := fun j ↦ m * k j
  have hk' : k' ≠ 0 := int_mul_vec_ne_zero hk hm
  have hfreq : (fun j : Fin 3 ↦ ((lam : ℤ) * m) * k j) = fun j ↦ (lam : ℤ) * k' j := by
    ext j; simp [k', mul_assoc]
  have hsm_osc : PeriodicPDE.IsPeriodicSmooth
      (fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re) :=
    (hc.mul (PeriodicPDE.isPeriodicSmooth_oscExp _)).comp_smooth Complex.reCLM.contDiff
  have hsmul : (fun y ↦ (2 : ℝ) * (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re) =
      (2 : ℝ) • fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re := rfl
  rw [hfreq, hsmul, PeriodicPDE.antiDivGrad_smul 2 hsm_osc,
    PeriodicPDE.holderNorm_smul hα0.le hα1.le (2 : ℝ)
      ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hsm_osc).contDiff 1),
    Real.norm_eq_abs, abs_of_nonneg zero_le_two]
  have h0 : PeriodicPDE.supNorm c ≤ M := by
    rw [← PeriodicPDE.derivSeminorm_zero_eq_supNorm]; exact hM 0 (by omega)
  have h1 : PeriodicPDE.derivSeminorm 1 c ≤ M := hM 1 (by omega)
  have h2 : PeriodicPDE.derivSeminorm 2 c ≤ M := hM 2 (by omega)
  have hhold : PeriodicPDE.holderSeminorm 1 α c ≤ 3 * M :=
    (PeriodicPDE.holderSeminorm_le_two_mul_add hα0.le hα1.le (hc.contDiff 2)).trans (by linarith)
  have hdiv1 : PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) ≤ M / (lam : ℝ) ^ (1 - α) :=
    div_le_div_of_nonneg_right h0 hrpow_pos.le
  have hdiv2 : PeriodicPDE.derivSeminorm 1 c / (lam : ℝ) ^ ((1 : ℕ) - α) ≤
      M / (lam : ℝ) ^ (1 - α) := by
    simpa only [Nat.cast_one] using div_le_div_of_nonneg_right h1 hrpow_pos.le
  have hdiv3 : PeriodicPDE.holderSeminorm 1 α c / (lam : ℝ) ^ (1 : ℕ) ≤
      3 * M / (lam : ℝ) ^ (1 - α) := by
    rw [pow_one]
    exact (div_le_div_of_nonneg_right hhold hlam_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le)
  calc 2 * PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad
          (fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re))
      ≤ 2 * (Csp * (PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) +
          PeriodicPDE.derivSeminorm 1 c / (lam : ℝ) ^ ((1 : ℕ) - α) +
          PeriodicPDE.holderSeminorm 1 α c / (lam : ℝ) ^ (1 : ℕ))) :=
        mul_le_mul_of_nonneg_left (hsp k' hk' lam hlam c hc) zero_le_two
    _ ≤ 2 * (Csp * (M / (lam : ℝ) ^ (1 - α) + M / (lam : ℝ) ^ (1 - α) +
          3 * M / (lam : ℝ) ^ (1 - α))) := by gcongr
    _ = 10 * Csp * M / (lam : ℝ) ^ (1 - α) := by ring

private theorem exists_holderNorm_antiDivGrad_two_re_osc_le_graded {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (m : ℤ), m ≠ 0 → ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ A : ℝ, 0 ≤ A →
        (∀ r ≤ 2, PeriodicPDE.derivSeminorm r c ≤ A * (μ : ℝ) ^ r) →
          PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (c y *
            PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m) * k j) y).re)) ≤
          C * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨Csp, hCsp_pos, hsp⟩ := prop_A1_ii 1 le_rfl hα0 hα1
  refine ⟨8 * Csp, by positivity, fun k hk m hm μ lam hμ hle c hc A hA0 hA ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_le_lam : (μ : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hle
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hrpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlam_pos _
  have hlamα_pos : 0 < (lam : ℝ) ^ α := Real.rpow_pos_of_pos hlam_pos _
  have hlam_split : (lam : ℝ) ^ (1 : ℕ) = (lam : ℝ) ^ (1 - α) * (lam : ℝ) ^ α := by
    rw [pow_one, ← Real.rpow_add hlam_pos, sub_add_cancel, Real.rpow_one]
  have hrpow_self : ∀ {z : ℝ}, 0 ≤ z → z ^ (1 - α) * z ^ α = z := fun {z} hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hzpos
    · rw [Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_add hzpos, sub_add_cancel, Real.rpow_one]
  have h2rpow : (2 : ℝ) ^ (1 - α) ≤ 2 := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - α ≤ 1)
  have hμα_le : (μ : ℝ) ^ α ≤ (lam : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hμ_le_lam hα0.le
  let k' : Fin 3 → ℤ := fun j ↦ m * k j
  have hk' : k' ≠ 0 := int_mul_vec_ne_zero hk hm
  have hfreq : (fun j : Fin 3 ↦ ((lam : ℤ) * m) * k j) = fun j ↦ (lam : ℤ) * k' j := by
    ext j; simp [k', mul_assoc]
  have hsm_osc : PeriodicPDE.IsPeriodicSmooth
      (fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re) :=
    (hc.mul (PeriodicPDE.isPeriodicSmooth_oscExp _)).comp_smooth Complex.reCLM.contDiff
  have hsmul : (fun y ↦ (2 : ℝ) * (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re) =
      (2 : ℝ) • fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re := rfl
  rw [hfreq, hsmul, PeriodicPDE.antiDivGrad_smul 2 hsm_osc,
    PeriodicPDE.holderNorm_smul hα0.le hα1.le (2 : ℝ)
      ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hsm_osc).contDiff 1),
    Real.norm_eq_abs, abs_of_nonneg zero_le_two]
  have h0 : PeriodicPDE.supNorm c ≤ A * (μ : ℝ) := by
    rw [← PeriodicPDE.derivSeminorm_zero_eq_supNorm]
    have := hA 0 (by omega)
    rw [pow_zero, mul_one] at this
    exact this.trans (by nlinarith)
  have h1 : PeriodicPDE.derivSeminorm 1 c ≤ A * (μ : ℝ) := by
    simpa [pow_one] using hA 1 (by omega)
  have h2 : PeriodicPDE.derivSeminorm 2 c ≤ A * (μ : ℝ) * (μ : ℝ) := by
    simpa [sq, mul_assoc] using hA 2 (by omega)
  have hhold : PeriodicPDE.holderSeminorm 1 α c ≤ 2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α := by
    have hint := PeriodicPDE.holderSeminorm_le_rpow_mul_rpow (m := 1) hα0.le hα1.le (hc.contDiff 2)
    have hbase : (2 * PeriodicPDE.derivSeminorm 1 c) ^ (1 - α) *
          (PeriodicPDE.derivSeminorm 2 c) ^ α ≤
        (2 * (A * (μ : ℝ))) ^ (1 - α) * (A * (μ : ℝ) * (μ : ℝ)) ^ α :=
      mul_le_mul
        (Real.rpow_le_rpow (mul_nonneg zero_le_two (PeriodicPDE.derivSeminorm_nonneg 1 _))
          (by linarith) (by linarith))
        (Real.rpow_le_rpow (PeriodicPDE.derivSeminorm_nonneg 2 _) h2 hα0.le)
        (Real.rpow_nonneg (PeriodicPDE.derivSeminorm_nonneg 2 _) α)
        (Real.rpow_nonneg (by positivity) (1 - α))
    have hrew : (2 * (A * (μ : ℝ))) ^ (1 - α) * (A * (μ : ℝ) * (μ : ℝ)) ^ α =
        (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α := by
      rw [Real.mul_rpow zero_le_two (by positivity),
        Real.mul_rpow (x := A * (μ : ℝ)) (y := (μ : ℝ)) (by positivity) (by positivity)]
      have hself := hrpow_self (by positivity : 0 ≤ A * (μ : ℝ))
      calc (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) ^ (1 - α) * ((A * (μ : ℝ)) ^ α * (μ : ℝ) ^ α)
          = (2 : ℝ) ^ (1 - α) * ((A * (μ : ℝ)) ^ (1 - α) * (A * (μ : ℝ)) ^ α) * (μ : ℝ) ^ α := by
            ring
        _ = (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α := by rw [hself]
    have hfin : (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α ≤
        2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α := by
      calc (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α
          ≤ 2 * (A * (μ : ℝ)) * (μ : ℝ) ^ α := by gcongr
        _ ≤ 2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α := by gcongr
    exact hint.trans (hbase.trans (hrew.le.trans hfin))
  have hdiv1 : PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) ≤
      A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) :=
    div_le_div_of_nonneg_right h0 hrpow_pos.le
  have hdiv2 : PeriodicPDE.derivSeminorm 1 c / (lam : ℝ) ^ ((1 : ℕ) - α) ≤
      A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
    simpa only [Nat.cast_one] using div_le_div_of_nonneg_right h1 hrpow_pos.le
  have hdiv3 : PeriodicPDE.holderSeminorm 1 α c / (lam : ℝ) ^ (1 : ℕ) ≤
      2 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
    rw [hlam_split]
    calc PeriodicPDE.holderSeminorm 1 α c / ((lam : ℝ) ^ (1 - α) * (lam : ℝ) ^ α)
        ≤ (2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α) / ((lam : ℝ) ^ (1 - α) * (lam : ℝ) ^ α) :=
          div_le_div_of_nonneg_right hhold (by positivity)
      _ = 2 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
          field_simp [hrpow_pos.ne', hlamα_pos.ne']
  calc 2 * PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad
          (fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k' j) y).re))
      ≤ 2 * (Csp * (PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) +
          PeriodicPDE.derivSeminorm 1 c / (lam : ℝ) ^ ((1 : ℕ) - α) +
          PeriodicPDE.holderSeminorm 1 α c / (lam : ℝ) ^ (1 : ℕ))) :=
        mul_le_mul_of_nonneg_left (hsp k' hk' lam hlam c hc) zero_le_two
    _ ≤ 2 * (Csp * (A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) + A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) +
          2 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α))) := by gcongr
    _ = 8 * Csp * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by ring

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

private theorem holderNorm_antiDivGrad_sum_color8_le {Csp α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsp : ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (m : ℤ), m ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ M : ℝ, 0 ≤ M →
        (∀ r ≤ 2, PeriodicPDE.derivSeminorm r c ≤ M) →
          PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (c y *
            PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m) * k j) y).re)) ≤
          Csp * M / (lam : ℝ) ^ (1 - α))
    {k : Fin 3 → ℤ} (hk : k ≠ 0) {m : Fin 8 → ℤ} (hm : ∀ c, m c ≠ 0)
    {lam : ℕ} (hlam : 1 ≤ lam) {Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ}
    (hFc : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ c, ∀ r ≤ 2, PeriodicPDE.derivSeminorm r (Fc c) ≤ M) :
    PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Fc c y *
        PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re)) ≤
      8 * (Csp * M / (lam : ℝ) ^ (1 - α)) := by
  refine (holderNorm_antiDivGrad_finset_sum_le Finset.univ hα0 hα1
    (F := fun c y ↦ (2 : ℝ) * (Fc c y *
      PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re)
    fun c _ ↦ isPeriodicSmooth_two_re_osc (hFc c) _).trans ?_
  calc ∑ c : Fin 8, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (Fc c y *
          PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re))
      ≤ ∑ _c : Fin 8, Csp * M / (lam : ℝ) ^ (1 - α) :=
        Finset.sum_le_sum fun c _ ↦ hsp k hk (m c) (hm c) lam hlam (Fc c) (hFc c) M hM0 (hM c)
    _ = 8 * (Csp * M / (lam : ℝ) ^ (1 - α)) := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem holderNorm_antiDivGrad_sum_color8_le_graded {Csp α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsp : ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (m : ℤ), m ≠ 0 → ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ A : ℝ, 0 ≤ A →
        (∀ r ≤ 2, PeriodicPDE.derivSeminorm r c ≤ A * (μ : ℝ) ^ r) →
          PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (c y *
            PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m) * k j) y).re)) ≤
          Csp * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α))
    {k : Fin 3 → ℤ} (hk : k ≠ 0) {m : Fin 8 → ℤ} (hm : ∀ c, m c ≠ 0)
    {μ lam : ℕ} (hμ : 1 ≤ μ) (hle : μ ≤ lam) {Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ}
    (hFc : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c)) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ c, ∀ r ≤ 2, PeriodicPDE.derivSeminorm r (Fc c) ≤ A * (μ : ℝ) ^ r) :
    PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Fc c y *
        PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re)) ≤
      8 * (Csp * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α)) := by
  refine (holderNorm_antiDivGrad_finset_sum_le Finset.univ hα0 hα1
    (F := fun c y ↦ (2 : ℝ) * (Fc c y *
      PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re)
    fun c _ ↦ isPeriodicSmooth_two_re_osc (hFc c) _).trans ?_
  calc ∑ c : Fin 8, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (Fc c y *
          PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m c) * k j) y).re))
      ≤ ∑ _c : Fin 8, Csp * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) :=
        Finset.sum_le_sum fun c _ ↦ hsp k hk (m c) (hm c) μ lam hμ hle (Fc c) (hFc c) A hA0 (hA c)
    _ = 8 * (Csp * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α)) := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem holderNorm_antiDivGrad_sum_colorPair_le {Csp α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hsp : ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (m : ℤ), m ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ M : ℝ, 0 ≤ M →
        (∀ r ≤ 2, PeriodicPDE.derivSeminorm r c ≤ M) →
          PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ (2 : ℝ) * (c y *
            PeriodicPDE.oscExp (fun j ↦ ((lam : ℤ) * m) * k j) y).re)) ≤
          Csp * M / (lam : ℝ) ^ (1 - α))
    {k : Fin 3 → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {P1 P2 : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ}
    (hP1 : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P1 c₁ c₂))
    (hP2 : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P2 c₁ c₂))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM1 : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ r ≤ 2, PeriodicPDE.derivSeminorm r (P1 c₁ c₂) ≤ M)
    (hM2 : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ r ≤ 2, PeriodicPDE.derivSeminorm r (P2 c₁ c₂) ≤ M) :
    PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦
        ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.erase c₁,
          ((2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
            ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
          (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
            ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re))) ≤
      112 * (Csp * M / (lam : ℝ) ^ (1 - α)) := by
  set B : ℝ := Csp * M / (lam : ℝ) ^ (1 - α)
  have hpair_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      (2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
      (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re) :=
    fun c₁ c₂ ↦ (isPeriodicSmooth_two_re_osc (hP1 c₁ c₂) _).add
      (isPeriodicSmooth_two_re_osc (hP2 c₁ c₂) _)
  have hterm : ∀ c₁ : Fin 8, ∀ c₂ ∈ Finset.univ.erase c₁,
      PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦
        (2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
          ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
        (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
          ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re)) ≤
        2 * B := by
    intro c₁ c₂ hc₂
    have hne : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂).symm
    let f1 : PeriodicPDE.Torus3 → ℝ := fun y ↦ (2 : ℝ) * (P1 c₁ c₂ y *
      PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re
    let f2 : PeriodicPDE.Torus3 → ℝ := fun y ↦ (2 : ℝ) * (P2 c₁ c₂ y *
      PeriodicPDE.oscExp (fun n ↦
        ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re
    have hf1 : PeriodicPDE.IsPeriodicSmooth f1 := isPeriodicSmooth_two_re_osc (hP1 c₁ c₂) _
    have hf2 : PeriodicPDE.IsPeriodicSmooth f2 := isPeriodicSmooth_two_re_osc (hP2 c₁ c₂) _
    have hsum_eq : (fun y ↦ f1 y + f2 y) = f1 + f2 := rfl
    change PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦ f1 y + f2 y)) ≤ 2 * B
    rw [hsum_eq, PeriodicPDE.antiDivGrad_add hf1 hf2]
    have hb1 : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad f1) ≤ B :=
      hsp k hk ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ) (by positivity)
        lam hlam (P1 c₁ c₂) (hP1 c₁ c₂) M hM0 (hM1 c₁ c₂ hne)
    have hb2 : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad f2) ≤ B :=
      hsp k hk (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))
        (two_pow_sub_ne_zero hne) lam hlam (P2 c₁ c₂) (hP2 c₁ c₂) M hM0 (hM2 c₁ c₂ hne)
    exact (PeriodicPDE.holderNorm_add_le hα0 hα1
      ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hf1).contDiff 1)
      ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hf2).contDiff 1)).trans (by linarith)
  refine (holderNorm_antiDivGrad_finset_sum_le Finset.univ hα0 hα1 fun c₁ _ ↦
    isPeriodicSmooth_finset_sum _ fun c₂ _ ↦ hpair_sm c₁ c₂).trans ?_
  have h1 : ∀ c₁ : Fin 8,
      PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad (fun y ↦
        ∑ c₂ ∈ Finset.univ.erase c₁,
          ((2 : ℝ) * (P1 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
            ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * k n) y).re +
          (2 : ℝ) * (P2 c₁ c₂ y * PeriodicPDE.oscExp (fun n ↦
            ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * k n) y).re))) ≤
        14 * B := fun c₁ ↦ by
    refine (holderNorm_antiDivGrad_finset_sum_le (Finset.univ.erase c₁) hα0 hα1
      fun c₂ _ ↦ hpair_sm c₁ c₂).trans ?_
    refine (Finset.sum_le_sum fun c₂ hc₂ ↦ hterm c₁ c₂ hc₂).trans_eq ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  refine (Finset.sum_le_sum fun c₁ _ ↦ h1 c₁).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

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

private theorem pDeriv_supp_of_cutoff {v : PeriodicPDE.Torus3 → Vec3} (hv : Continuous v)
    (μ : ℕ) (l : Fin 3 → ℤ) {g : PeriodicPDE.Torus3 → ℝ}
    (hg : ∀ y : PeriodicPDE.Torus3, 19 / 20 < ‖(μ : ℝ) • v y - intVecToReal l‖ → g y = 0)
    (j : Fin 3) {x : PeriodicPDE.Torus3} (hne : PeriodicPDE.pDeriv j g x ≠ 0) :
    ‖(μ : ℝ) • v x - intVecToReal l‖ ≤ 19 / 20 := by
  by_contra hgt; push Not at hgt
  have hopen : IsOpen {y : Vec3 | 19 / 20 <
      ‖(μ : ℝ) • v (PeriodicPDE.toTorus 3 y) - intVecToReal l‖} :=
    isOpen_lt continuous_const
      ((((hv.comp (PeriodicPDE.continuous_toTorus 3)).const_smul (μ : ℝ)).sub
        continuous_const).norm)
  have hev : PeriodicPDE.lift g =ᶠ[𝓝 (PeriodicPDE.torusRepr x)] (fun _ : Vec3 ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds (by simpa [PeriodicPDE.toTorus_torusRepr] using hgt))
      fun y hy ↦ by simpa [PeriodicPDE.lift_apply] using hg (PeriodicPDE.toTorus 3 y) hy
  exact hne (by simp [PeriodicPDE.pDeriv_apply, hev.fderiv_eq])

private theorem transportOp_betaAmp_supp (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hne : transportOp μ l (betaAmp cfg μ l) x t ≠ 0) :
    ‖(μ : ℝ) • cfg.v x t - intVecToReal l‖ ≤ 19 / 20 := by
  by_contra hgt; push Not at hgt
  have hsp : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ betaAmp cfg μ l y t) x = 0 := fun j ↦ by
    by_contra hj
    have hle := pDeriv_supp_of_cutoff (cfg.hv.isPeriodicSmooth ht).continuous μ l
      (fun y hy ↦ by rw [betaAmp_apply, latticeCutoff_eq_zero_of_le hy.le, zero_mul]) j hj
    linarith
  have htd : timeDeriv (betaAmp cfg μ l) x t = 0 := by
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖(μ : ℝ) • cfg.v x s - intVecToReal l‖)
        (Set.Icc 0 1) :=
      (((cfg.hv.contDiffOn_time x).continuousOn.const_smul (μ : ℝ)).sub continuousOn_const).norm
    have hmem : {s : ℝ | 19 / 20 < ‖(μ : ℝ) • cfg.v x s - intVecToReal l‖} ∈
        𝓝[Set.Icc (0 : ℝ) 1] t :=
      hcont.continuousWithinAt ht (isOpen_Ioi.mem_nhds hgt)
    have hev : (fun s ↦ betaAmp cfg μ l x s) =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun s hs ↦ by
        dsimp only; rw [betaAmp_apply, latticeCutoff_eq_zero_of_le hs.le, zero_mul]
    have h0 : betaAmp cfg μ l x t = 0 := by
      rw [betaAmp_apply, latticeCutoff_eq_zero_of_le hgt.le, zero_mul]
    rw [timeDeriv_apply, hev.derivWithin_eq h0]
    exact (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  apply hne
  rw [transportOp_apply, htd]; simp only [hsp, smul_zero, Finset.sum_const_zero, add_zero]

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

private theorem sum_color8_two_re_osc (S : Finset (Fin 3 → ℤ)) (k : Fin 3 → ℤ) (lam : ℕ)
    (g : (Fin 3 → ℤ) → ℝ) (F : (Fin 3 → ℤ) → ℂ) (y : PeriodicPDE.Torus3)
    (hg : ∀ l ∈ S, g l = (2 : ℝ) * (F l * PeriodicPDE.oscExp (modeFreq k lam l) y).re) :
    ∑ l ∈ S, g l = ∑ c : Fin 8, (2 : ℝ) *
      ((∑ l ∈ S.filter (fun l ↦ latticeColor l = c), F l) *
        PeriodicPDE.oscExp (fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * k n) y).re := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [hg l (Finset.mem_filter.mp hl).1,
    modeFreq_eq_color_mul k lam (Finset.mem_filter.mp hl).2]

/-! ### Part 2: Oscillatory Temperature Flux Estimate -/

private theorem derivSeminorm_grad_beltrami_le (cfg : SubstepConfig) (r : ℕ)
    {g : PeriodicPDE.Torus3 → ℝ} (hg : PeriodicPDE.IsPeriodicSmooth g) (φ : ℂ) (hφ : ‖φ‖ = 1) :
    PeriodicPDE.derivSeminorm r (fun y ↦
        (∑ j : Fin 3, ((PeriodicPDE.pDeriv (F := ℝ) j g y : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j) * φ) ≤
      (∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖) * PeriodicPDE.derivSeminorm (r + 1) g := by
  have hterm_sm : ∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ((PeriodicPDE.pDeriv (F := ℝ) j g y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A j) := fun j ↦
    isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal (hg.pDeriv j)) _
  have hsum_sm := isPeriodicSmooth_finset_sum Finset.univ fun j _ ↦ hterm_sm j
  rw [derivSeminorm_mul_const_complex r φ (hsum_sm.contDiff r), hφ, one_mul]
  refine (derivSeminorm_finset_sum_le r Finset.univ fun j _ ↦ (hterm_sm j).contDiff r).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [derivSeminorm_mul_const_complex r (beltramiVec cfg.k cfg.A j)
    ((isPeriodicSmooth_ofReal (hg.pDeriv j)).contDiff r)]
  exact mul_le_mul_of_nonneg_left
    ((derivSeminorm_ofReal_le r ((hg.pDeriv j).contDiff r)).trans
      (PeriodicPDE.derivSeminorm_pDeriv_le r j (hg.contDiff (r + 1)))) (norm_nonneg _)

/-- Uniform `C^{0,α}` Hölder estimate for the scalar anti-divergence of the oscillatory flux
divergence (Lemmas 6.7, 9.7, and 12.7): `‖G(div(oscFlux))‖_{0,α} ≤ C μ³ / λ^{1 - α}`. -/
theorem exists_stHolderNorm_antiDivGrad_oscFlux_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stHolderNorm 0 α (fun x t ↦ PeriodicPDE.antiDivGrad
        (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) x) ≤
        C * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
  classical
  obtain ⟨Csp, hCsp_pos, hsp⟩ := exists_holderNorm_antiDivGrad_two_re_osc_le hα0 hα1
  obtain ⟨Cβb, hCβb_pos, hβb⟩ := exists_stDerivSeminorm_amp_mul_le 3
    (betaAmp cfg) (bAmp cfg) (isSpaceTimeSmooth_betaAmp cfg) (isSpaceTimeSmooth_bAmp cfg)
    (exists_stCmNorm_betaAmp_le cfg) (exists_stCmNorm_bAmp_le cfg)
  set KB : ℝ := 1 + ∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖
  have hKB_pos : 0 < KB := by
    have hnn : 0 ≤ ∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    linarith
  set M0 : ℝ := KB * Cβb
  refine ⟨240 * (Csp * M0), by positivity, fun μ lam hμ hlam ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hsm_all := isSpaceTimeSmooth_antiDivGrad_local (isSpaceTimeSmooth_oscFlux cfg μ lam).pDiv
  have h2eq : 2 * (120 * (Csp * M0) * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α)) =
      240 * (Csp * M0) * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le hsm_all (by positivity)
    fun t ht ↦ ?_).trans_eq h2eq
  have hβb_sm : ∀ l l', PeriodicPDE.IsPeriodicSmooth
      (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) := fun l l' ↦
    ((isSpaceTimeSmooth_betaAmp cfg μ l').isPeriodicSmooth ht).mul
      ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht)
  let G : (Fin 3 → ℤ) → (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℂ := fun l l' y ↦
    ∑ j : Fin 3, ((PeriodicPDE.pDeriv (F := ℝ) j
      (fun z ↦ betaAmp cfg μ l' z t * bAmp cfg μ l z t) y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A j
  have hG_sm : ∀ l l', PeriodicPDE.IsPeriodicSmooth (G l l') := fun l l' ↦
    isPeriodicSmooth_finset_sum Finset.univ fun j _ ↦
      isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal ((hβb_sm l l').pDeriv j)) _
  have hG_bd : ∀ (r : ℕ), r ≤ 2 → ∀ l l' : Fin 3 → ℤ, ∀ φ : ℂ, ‖φ‖ = 1 →
      PeriodicPDE.derivSeminorm r (fun y ↦ G l l' y * φ) ≤ M0 * (μ : ℝ) ^ 3 :=
    fun r hr l l' φ hφ ↦ by
      have h1 := derivSeminorm_grad_beltrami_le cfg r (hβb_sm l l') φ hφ
      have h2 : PeriodicPDE.derivSeminorm (r + 1)
            (fun y ↦ betaAmp cfg μ l' y t * bAmp cfg μ l y t) ≤ Cβb * (μ : ℝ) ^ 3 :=
        ((derivSeminorm_le_stDerivSeminorm (r + 1)
          ((isSpaceTimeSmooth_betaAmp cfg μ l').mul (isSpaceTimeSmooth_bAmp cfg μ l)) ht).trans
          (hβb μ hμ l' l (r + 1) (by omega))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ1 (by omega)) hCβb_pos.le)
      exact h1.trans <| (mul_le_mul (by linarith) h2 (PeriodicPDE.derivSeminorm_nonneg _ _)
        hKB_pos.le).trans_eq (by simp only [M0]; ring)
  have hG_supp : ∀ l l' y, G l l' y ≠ 0 →
      ‖(μ : ℝ) • cfg.v y t - intVecToReal l‖ ≤ 19 / 20 ∧
      ‖(μ : ℝ) • cfg.v y t - intVecToReal l'‖ ≤ 19 / 20 := fun l l' y hne ↦ by
    have hex : ∃ j : Fin 3, PeriodicPDE.pDeriv j
        (fun z ↦ betaAmp cfg μ l' z t * bAmp cfg μ l z t) y ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Finset.sum_eq_zero fun j _ ↦ by
        simp only [hall j, Complex.ofReal_zero, zero_mul])
    obtain ⟨j, hj⟩ := hex
    exact ⟨pDeriv_supp_of_cutoff (cfg.hv.isPeriodicSmooth ht).continuous μ l
        (fun z hz ↦ by rw [bAmp_apply, latticeCutoff_eq_zero_of_le hz.le, zero_mul, mul_zero]) j hj,
      pDeriv_supp_of_cutoff (cfg.hv.isPeriodicSmooth ht).continuous μ l'
        (fun z hz ↦ by rw [betaAmp_apply, latticeCutoff_eq_zero_of_le hz.le, zero_mul, zero_mul])
        j hj⟩
  let Dc : Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c),
      G l l y * timePhase cfg.k μ lam l t ^ 2
  let P1c : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c₁ c₂ y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' = c₂),
        G l l' y * (timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t)
  let P2c : Fin 8 → Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c₁ c₂ y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ (activeBox cfg μ).filter (fun l' ↦ latticeColor l' = c₂),
        G l l' y * (timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t))
  have hDc_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (Dc c) := fun c ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ isPeriodicSmooth_mul_const_complex (hG_sm l l) _
  have hP1c_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P1c c₁ c₂) := fun c₁ c₂ ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ isPeriodicSmooth_finset_sum _ fun l' _ ↦
      isPeriodicSmooth_mul_const_complex (hG_sm l l') _
  have hP2c_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (P2c c₁ c₂) := fun c₁ c₂ ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ isPeriodicSmooth_finset_sum _ fun l' _ ↦
      isPeriodicSmooth_mul_const_complex (hG_sm l l') _
  have hdecomp : (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) =
      (fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Dc c y * PeriodicPDE.oscExp
        (fun n ↦ ((lam : ℤ) * ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re) +
      (fun y ↦ ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.erase c₁,
        ((2 : ℝ) * (P1c c₁ c₂ y * PeriodicPDE.oscExp
          (fun n ↦ ((lam : ℤ) * ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re +
        (2 : ℝ) * (P2c c₁ c₂ y * PeriodicPDE.oscExp
          (fun n ↦ ((lam : ℤ) * (((2 ^ (c₁ : ℕ) : ℕ) : ℤ) - ((2 ^ (c₂ : ℕ) : ℕ) : ℤ))) * cfg.k n)
            y).re)) := by
    ext y; rw [pDiv_oscFlux_eq cfg μ lam y ht, Pi.add_apply]; congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [Dc]; rw [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [modeWave_sq_eq, freqMult_def, (Finset.mem_filter.mp hl).2, freq_two_mul_color_eq]
      congr 2; simp only [G]; ring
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
      congr 1 <;> (congr 2; simp only [G]; ring)
  have hdiag_sm := isPeriodicSmooth_finset_sum Finset.univ fun c _ ↦
    isPeriodicSmooth_two_re_osc (hDc_sm c)
      (fun n ↦ ((lam : ℤ) * ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n)
  have hoff_sm := isPeriodicSmooth_colorPair_sum cfg.k lam hP1c_sm hP2c_sm
  change PeriodicPDE.holderNorm 0 α
      (PeriodicPDE.antiDivGrad (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y)) ≤ _
  rw [hdecomp, PeriodicPDE.antiDivGrad_add hdiag_sm hoff_sm]
  have hB1 := holderNorm_antiDivGrad_sum_color8_le hα0.le hα1.le hsp cfg.hk
    (m := fun c ↦ ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ))
    (fun c ↦ by positivity) hlam hDc_sm (M0 * (μ : ℝ) ^ 3) (by positivity)
    (fun c r hr ↦ derivSeminorm_colorGroup_le r (activeBox cfg μ)
      (cfg.hv.isPeriodicSmooth ht).continuous μ c
      (f := fun l y ↦ G l l y * timePhase cfg.k μ lam l t ^ 2)
      (fun l _ ↦ (isPeriodicSmooth_mul_const_complex (hG_sm l l) _).contDiff r)
      (fun l _ y hne ↦ (hG_supp l l y (left_ne_zero_of_mul hne)).1) (by positivity)
      (fun l _ _ ↦ hG_bd r hr l l _ (by rw [norm_pow, norm_timePhase]; norm_num)))
  have hB2 := holderNorm_antiDivGrad_sum_colorPair_le hα0.le hα1.le hsp cfg.hk hlam hP1c_sm hP2c_sm
    (M0 * (μ : ℝ) ^ 3) (by positivity)
    (fun c₁ c₂ _ r hr ↦ derivSeminorm_colorPairGroup_le r (activeBox cfg μ)
      (cfg.hv.isPeriodicSmooth ht).continuous μ c₁ c₂
      (g := fun l l' y ↦ G l l' y * (timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t))
      (fun l _ l' _ ↦ (isPeriodicSmooth_mul_const_complex (hG_sm l l') _).contDiff r)
      (fun l _ l' _ y hne' ↦ hG_supp l l' y (left_ne_zero_of_mul hne')) (by positivity)
      (fun l _ l' _ _ _ ↦ hG_bd r hr l l' _
        (by rw [norm_mul, norm_timePhase, norm_timePhase, mul_one])))
    (fun c₁ c₂ _ r hr ↦ derivSeminorm_colorPairGroup_le r (activeBox cfg μ)
      (cfg.hv.isPeriodicSmooth ht).continuous μ c₁ c₂
      (g := fun l l' y ↦
        G l l' y * (timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t)))
      (fun l _ l' _ ↦ (isPeriodicSmooth_mul_const_complex (hG_sm l l') _).contDiff r)
      (fun l _ l' _ y hne' ↦ hG_supp l l' y (left_ne_zero_of_mul hne')) (by positivity)
      (fun l _ l' _ _ _ ↦ hG_bd r hr l l' _
        (by rw [norm_mul, RCLike.norm_conj, norm_timePhase, norm_timePhase, mul_one])))
  exact (PeriodicPDE.holderNorm_add_le hα0.le hα1.le
    ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hdiag_sm).contDiff 1)
    ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hoff_sm).contDiff 1)).trans <|
    (add_le_add hB1 hB2).trans_eq (by ring)

/-- Uniform supremum estimate for the scalar anti-divergence of the oscillatory flux divergence:
`‖G(div(oscFlux))‖₀ ≤ C μ³ / λ^{1 - α}`. -/
theorem exists_stSupNorm_antiDivGrad_oscFlux_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stSupNorm (fun x t ↦ PeriodicPDE.antiDivGrad
        (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) x) ≤
        C * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C, hC, h⟩ := exists_stHolderNorm_antiDivGrad_oscFlux_le cfg hα0 hα1
  exact ⟨C, hC, fun μ lam hμ hlam ↦
    (stSupNorm_le_stHolderNorm 0 α (isSpaceTimeSmooth_antiDivGrad_local
      (isSpaceTimeSmooth_oscFlux cfg μ lam).pDiv).continuous_uncurry).trans (h μ lam hμ hlam)⟩

/-! ### Part 3: Temperature-Gradient Advection and Scalar Transport Estimates -/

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

/-- Uniform `C^{0,α}` Hölder estimate for the scalar anti-divergence of the temperature-gradient
advection term `⟪wTotal, ∇θ⟫` (Lemmas 6.7, 9.7, and 12.7):
`‖G(⟪wTotal, ∇θ⟫)‖_{0,α} ≤ C μ / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stHolderNorm_antiDivGrad_wGradTheta_le (cfg : SubstepConfig)
    {θ : PeriodicPDE.Torus3 → ℝ → ℝ} (hθ : IsSpaceTimeSmooth θ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stHolderNorm 0 α (fun x t ↦ PeriodicPDE.antiDivGrad
        (fun y ↦ inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x) ≤
        C * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
  classical
  obtain ⟨Csp, hCsp_pos, hsp⟩ := exists_holderNorm_antiDivGrad_two_re_osc_le_graded hα0 hα1
  obtain ⟨Cm, hCm_pos, hm⟩ := exists_derivSeminorm_bAmp_inner_beltrami_le cfg hθ.pGrad 2
  obtain ⟨Cadg, hCadg_pos, hadg⟩ := PeriodicPDE.exists_holderNorm_antiDivGrad_le 2 hα0 hα1
  obtain ⟨Cc0, hCc0_pos, hCc0⟩ := exists_stSupNorm_wCorr_le cfg
  obtain ⟨Ccα, hCcα_pos, hCcα⟩ := exists_stHolderNorm_wCorr_le cfg hα0.le hα1
  set Mθ : ℝ := 1 + stHolderNorm 0 α (fun x t ↦ PeriodicPDE.pGrad (fun z ↦ θ z t) x)
  have hMθ_pos : 0 < Mθ := by
    have hnn := stHolderNorm_nonneg 0 α (fun x t ↦ PeriodicPDE.pGrad (fun z ↦ θ z t) x)
    linarith
  set Binn : ℝ := 1 + ‖innerSL ℝ (E := Vec3)‖
  set Ccorr : ℝ := Cadg * Binn * (Ccα + Cc0) * Mθ
  set C₀ : ℝ := 8 * Csp * Cm + Ccorr
  refine ⟨2 * C₀, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hrpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by linarith) _
  have hrpow_le : (lam : ℝ) ^ (1 - α) ≤ (lam : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith : 1 - α ≤ 1)
  have hsm_all := isSpaceTimeSmooth_antiDivGrad_local
    (isSpaceTimeSmooth_inner_vec_local (isSpaceTimeSmooth_wTotal cfg μ lam) hθ.pGrad)
  have h2eq : 2 * (C₀ * (μ : ℝ) / (lam : ℝ) ^ (1 - α)) =
      2 * C₀ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le hsm_all (by positivity)
    fun t ht ↦ ?_).trans_eq h2eq
  have hsplit : (fun y ↦ inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) =
      (fun y ↦ inner ℝ (wMain cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) +
      (fun y ↦ inner ℝ (wCorr cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) := by
    ext y; simp [wTotal_apply, inner_add_left]
  have hsm_m := (isSpaceTimeSmooth_inner_vec_local
    (isSpaceTimeSmooth_wMain cfg μ lam) hθ.pGrad).isPeriodicSmooth ht
  have hsm_c := (isSpaceTimeSmooth_inner_vec_local
    (isSpaceTimeSmooth_wCorr cfg μ lam) hθ.pGrad).isPeriodicSmooth ht
  change PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad
    (fun y ↦ inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y))) ≤ _
  rw [hsplit, PeriodicPDE.antiDivGrad_add hsm_m hsm_c]
  let G : (Fin 3 → ℤ) → PeriodicPDE.Torus3 → ℂ := fun l y ↦
    (bAmp cfg μ l y t : ℂ) *
      ∑ j : Fin 3, (PeriodicPDE.pGrad (fun z ↦ θ z t) y j : ℂ) * beltramiVec cfg.k cfg.A j
  have hG_sm : ∀ l, PeriodicPDE.IsPeriodicSmooth (G l) := fun l ↦
    (isPeriodicSmooth_ofReal ((isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht)).mul
      (isPeriodicSmooth_finset_sum Finset.univ fun j _ ↦
        isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
          ((hθ.pGrad.isPeriodicSmooth ht).comp_smooth
            (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff)) _)
  let Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c),
      G l y * timePhase cfg.k μ lam l t
  have hFc_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c) := fun c ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ isPeriodicSmooth_mul_const_complex (hG_sm l) _
  have hmain_eq : (fun y ↦ inner ℝ (wMain cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) =
      fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Fc c y * PeriodicPDE.oscExp
        (fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re := by
    ext y; rw [wMain_apply, sum_inner]
    exact sum_color8_two_re_osc (activeBox cfg μ) cfg.k lam _ _ y fun l _ ↦
      inner_wMainMode_eq cfg μ lam l _ y t
  have hB_main : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad
        (fun y ↦ inner ℝ (wMain cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y))) ≤
      8 * Csp * Cm * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
    rw [hmain_eq]
    refine (holderNorm_antiDivGrad_sum_color8_le_graded hα0.le hα1.le hsp cfg.hk
      (m := fun c ↦ ((2 ^ (c : ℕ) : ℕ) : ℤ))
      (fun c ↦ by positivity) hμ hle hFc_sm Cm hCm_pos.le
      (fun c r hr ↦ derivSeminorm_colorGroup_le r (activeBox cfg μ)
        (cfg.hv.isPeriodicSmooth ht).continuous μ c
        (f := fun l y ↦ G l y * timePhase cfg.k μ lam l t)
        (fun l _ ↦ (isPeriodicSmooth_mul_const_complex (hG_sm l) _).contDiff r)
        (fun l _ y hne ↦ (latticeCutoff_support fun h0 ↦ hne (by simp [G, bAmp_apply, h0])).le)
        (by positivity)
        (fun l _ _ ↦ by
          rw [derivSeminorm_mul_const_complex r _ ((hG_sm l).contDiff r), norm_timePhase, one_mul]
          exact hm μ hμ l t ht r hr))).trans_eq (by ring)
  have hB_corr : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad
        (fun y ↦ inner ℝ (wCorr cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y))) ≤
      Ccorr * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
    have hhold_le : PeriodicPDE.holderNorm 0 α
          (fun y ↦ inner ℝ (wCorr cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) ≤
        stHolderNorm 0 α
          (fun y s ↦ innerSL ℝ (wCorr cfg μ lam y s) (PeriodicPDE.pGrad (fun z ↦ θ z s) y)) :=
      holderNorm_le_stHolderNorm 0 hα0.le hα1.le
        (isSpaceTimeSmooth_inner_vec_local (isSpaceTimeSmooth_wCorr cfg μ lam) hθ.pGrad) ht
    have hwc_0 : stSupNorm (wCorr cfg μ lam) ≤ Cc0 * (μ : ℝ) / (lam : ℝ) ^ (1 - α) :=
      (hCc0 μ lam hμ hlam).trans (div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le)
    have hθ_sup : stSupNorm (fun y s ↦ PeriodicPDE.pGrad (fun z ↦ θ z s) y) ≤ Mθ :=
      (stSupNorm_le_stHolderNorm 0 α hθ.pGrad.continuous_uncurry).trans (by linarith)
    have hprod : stHolderNorm 0 α (wCorr cfg μ lam) *
          stSupNorm (fun y s ↦ PeriodicPDE.pGrad (fun z ↦ θ z s) y) +
        stSupNorm (wCorr cfg μ lam) *
          stHolderNorm 0 α (fun y s ↦ PeriodicPDE.pGrad (fun z ↦ θ z s) y) ≤
        (Ccα + Cc0) * Mθ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
      have h1 := mul_le_mul (hCcα μ lam hμ hlam hle) hθ_sup (stSupNorm_nonneg _) (by positivity)
      have h2 := mul_le_mul hwc_0 (by linarith :
        stHolderNorm 0 α (fun y s ↦ PeriodicPDE.pGrad (fun z ↦ θ z s) y) ≤ Mθ)
        (stHolderNorm_nonneg 0 α _) (by positivity)
      linarith [show Ccα * (μ : ℝ) / (lam : ℝ) ^ (1 - α) * Mθ +
          Cc0 * (μ : ℝ) / (lam : ℝ) ^ (1 - α) * Mθ =
        (Ccα + Cc0) * Mθ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) by ring]
    have hcore : PeriodicPDE.holderNorm 0 α
          (fun y ↦ inner ℝ (wCorr cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) ≤
        Binn * (Ccα + Cc0) * Mθ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
      have hbil := stHolderNorm_zero_bilin_le (innerSL ℝ (E := Vec3)) hα0.le hα1.le
        (isSpaceTimeSmooth_wCorr cfg μ lam) hθ.pGrad
      calc _ ≤ ‖innerSL ℝ (E := Vec3)‖ * ((Ccα + Cc0) * Mθ * (μ : ℝ) / (lam : ℝ) ^ (1 - α)) :=
            hhold_le.trans (hbil.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)))
        _ ≤ Binn * ((Ccα + Cc0) * Mθ * (μ : ℝ) / (lam : ℝ) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Binn * (Ccα + Cc0) * Mθ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by ring
    exact (hadg _ hsm_c).trans <|
      (mul_le_mul_of_nonneg_left hcore hCadg_pos.le).trans_eq (by simp only [Ccorr]; ring)
  exact (PeriodicPDE.holderNorm_add_le hα0.le hα1.le
    ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hsm_m).contDiff 1)
    ((PeriodicPDE.isPeriodicSmooth_antiDivGrad hsm_c).contDiff 1)).trans <|
    (add_le_add hB_main hB_corr).trans_eq (by simp only [C₀]; ring)

/-- Uniform supremum estimate for the scalar anti-divergence of the temperature-gradient
advection term `⟪wTotal, ∇θ⟫`: `‖G(⟪wTotal, ∇θ⟫)‖₀ ≤ C μ / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_antiDivGrad_wGradTheta_le (cfg : SubstepConfig)
    {θ : PeriodicPDE.Torus3 → ℝ → ℝ} (hθ : IsSpaceTimeSmooth θ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (fun x t ↦ PeriodicPDE.antiDivGrad
        (fun y ↦ inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x) ≤
        C * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C, hC, h⟩ := exists_stHolderNorm_antiDivGrad_wGradTheta_le cfg hθ hα0 hα1
  exact ⟨C, hC, fun μ lam hμ hle ↦
    (stSupNorm_le_stHolderNorm 0 α (isSpaceTimeSmooth_antiDivGrad_local
      (isSpaceTimeSmooth_inner_vec_local (isSpaceTimeSmooth_wTotal cfg μ lam)
        hθ.pGrad)).continuous_uncurry).trans (h μ lam hμ hle)⟩

/-- Combined `C^{0,α}` Hölder estimate for the oscillatory flux divergence and temperature-gradient
advection terms (Lemmas 6.7, 9.7, and 12.7):
`‖G(div(oscFlux) + ⟪wTotal, ∇θ⟫)‖_{0,α} ≤ C μ³ / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stHolderNorm_antiDivGrad_oscFlux_add_wGradTheta_le (cfg : SubstepConfig)
    {θ : PeriodicPDE.Torus3 → ℝ → ℝ} (hθ : IsSpaceTimeSmooth θ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stHolderNorm 0 α (fun x t ↦ PeriodicPDE.antiDivGrad
        (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y +
          inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x) ≤
        C * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C1, hC1, h1⟩ := exists_stHolderNorm_antiDivGrad_oscFlux_le cfg hα0 hα1
  obtain ⟨C2, hC2, h2⟩ := exists_stHolderNorm_antiDivGrad_wGradTheta_le cfg hθ hα0 hα1
  refine ⟨2 * (C1 + C2), by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hrpow_pos : 0 < (lam : ℝ) ^ (1 - α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hsm_osc := (isSpaceTimeSmooth_oscFlux cfg μ lam).pDiv
  have hsm_grad := isSpaceTimeSmooth_inner_vec_local (isSpaceTimeSmooth_wTotal cfg μ lam) hθ.pGrad
  have hsm1 := isSpaceTimeSmooth_antiDivGrad_local hsm_osc
  have hsm2 := isSpaceTimeSmooth_antiDivGrad_local hsm_grad
  have hsm_tot := isSpaceTimeSmooth_antiDivGrad_local (hsm_osc.add hsm_grad)
  have h2eq : 2 * ((C1 + C2) * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α)) =
      2 * (C1 + C2) * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le hsm_tot (by positivity)
    fun t ht ↦ ?_).trans_eq h2eq
  have hadd : (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y +
        inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) =
      (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) +
      (fun y ↦ inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) := rfl
  change PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivGrad _) ≤ _
  rw [hadd, PeriodicPDE.antiDivGrad_add (hsm_osc.isPeriodicSmooth ht)
    (hsm_grad.isPeriodicSmooth ht)]
  have hb1 : PeriodicPDE.holderNorm 0 α
        (PeriodicPDE.antiDivGrad (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y)) ≤
      C1 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
    (holderNorm_le_stHolderNorm 0 hα0.le hα1.le hsm1 ht).trans (h1 μ lam hμ hlam)
  have hb2 : PeriodicPDE.holderNorm 0 α
        (PeriodicPDE.antiDivGrad (fun y ↦
          inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y))) ≤
      C2 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
    ((holderNorm_le_stHolderNorm 0 hα0.le hα1.le hsm2 ht).trans (h2 μ lam hμ hle)).trans <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hμ1 (by norm_num)) hC2.le) hrpow_pos.le
  exact (PeriodicPDE.holderNorm_add_le hα0.le hα1.le
    ((PeriodicPDE.isPeriodicSmooth_antiDivGrad (hsm_osc.isPeriodicSmooth ht)).contDiff 1)
    ((PeriodicPDE.isPeriodicSmooth_antiDivGrad (hsm_grad.isPeriodicSmooth ht)).contDiff 1)).trans <|
    (add_le_add hb1 hb2).trans_eq (by ring)

/-- Uniform `C^{0,α}` Hölder estimate for the scalar anti-divergence of the transported temperature
perturbation (Lemmas 6.8, 9.8, and 12.8):
`‖G(transportScalar)‖_{0,α} ≤ C μ² / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stHolderNorm_antiDivGrad_transportScalar_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stHolderNorm 0 α
        (fun x t ↦ PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t) x) ≤
        C * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α) := by
  classical
  obtain ⟨Csp, hCsp_pos, hsp⟩ := exists_holderNorm_antiDivGrad_two_re_osc_le_graded hα0 hα1
  choose ct hct_pos hct using exists_stCmNorm_transport_betaAmp_le cfg
  set Ctr : ℝ := ∑ r ∈ Finset.range 3, ct r
  have hCtr_pos : 0 < Ctr :=
    Finset.sum_pos (fun r _ ↦ hct_pos r) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨16 * Csp * Ctr, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hsm_all := isSpaceTimeSmooth_antiDivGrad_local (isSpaceTimeSmooth_transportScalar cfg μ lam)
  have h2eq : 2 * (8 * Csp * Ctr * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α)) =
      16 * Csp * Ctr * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le hsm_all (by positivity)
    fun t ht ↦ ?_).trans_eq h2eq
  let Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c),
      ((transportOp μ l (betaAmp cfg μ l) y t : ℝ) : ℂ) * timePhase cfg.k μ lam l t
  have hFc_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c) := fun c ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦
      isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
        ((isSpaceTimeSmooth_transportOp μ l (isSpaceTimeSmooth_betaAmp cfg μ l)).isPeriodicSmooth
          ht)) _
  have hdecomp : (fun y ↦ transportScalar cfg μ lam y t) =
      fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Fc c y * PeriodicPDE.oscExp
        (fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re := by
    ext y; rw [transportScalar_eq cfg hμ lam y ht]
    refine sum_color8_two_re_osc (activeBox cfg μ) cfg.k lam _ _ y fun l _ ↦ ?_
    rw [modeWave_apply, ← Complex.re_ofReal_mul]
    simp only [transportOp_apply, smul_eq_mul]; ring
  change PeriodicPDE.holderNorm 0 α
    (PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t)) ≤ _
  rw [hdecomp]
  refine (holderNorm_antiDivGrad_sum_color8_le_graded hα0.le hα1.le hsp cfg.hk
    (m := fun c ↦ ((2 ^ (c : ℕ) : ℕ) : ℤ))
    (fun c ↦ by positivity) hμ hle hFc_sm (Ctr * (μ : ℝ)) (by positivity)
    (fun c r hr ↦ derivSeminorm_colorGroup_le r (activeBox cfg μ)
      (cfg.hv.isPeriodicSmooth ht).continuous μ c
      (f := fun l y ↦
        ((transportOp μ l (betaAmp cfg μ l) y t : ℝ) : ℂ) * timePhase cfg.k μ lam l t)
      (fun l _ ↦ (isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
        ((isSpaceTimeSmooth_transportOp μ l
          (isSpaceTimeSmooth_betaAmp cfg μ l)).isPeriodicSmooth ht)) _).contDiff r)
      (fun l _ y hne ↦ transportOp_betaAmp_supp cfg μ l y ht
        (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hne)))
      (by positivity)
      (fun l hl _ ↦ by
        have hsm_l := (isSpaceTimeSmooth_transportOp μ l
          (isSpaceTimeSmooth_betaAmp cfg μ l)).isPeriodicSmooth ht
        have hct_r : ct r ≤ Ctr := Finset.single_le_sum (fun m _ ↦ (hct_pos m).le)
          (Finset.mem_range.mpr (by omega))
        rw [derivSeminorm_mul_const_complex r _
          ((isPeriodicSmooth_ofReal hsm_l).contDiff r), norm_timePhase, one_mul]
        exact ((derivSeminorm_ofReal_le r (hsm_l.contDiff r)).trans <|
          (derivSeminorm_le_stDerivSeminorm r
            (isSpaceTimeSmooth_transportOp μ l (isSpaceTimeSmooth_betaAmp cfg μ l)) ht).trans
          <| (stDerivSeminorm_le_stCmNorm le_rfl _).trans
            ((hct r μ hμ l hl).trans (mul_le_mul_of_nonneg_right hct_r (by positivity)))).trans_eq
              (by rw [pow_succ']; ring)))).trans_eq (by ring)

/-- Uniform supremum estimate for the scalar anti-divergence of the transported temperature
perturbation: `‖G(transportScalar)‖₀ ≤ C μ² / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_antiDivGrad_transportScalar_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (fun x t ↦ PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t) x) ≤
        C * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C, hC, h⟩ := exists_stHolderNorm_antiDivGrad_transportScalar_le cfg hα0 hα1
  exact ⟨C, hC, fun μ lam hμ hle ↦
    (stSupNorm_le_stHolderNorm 0 α (isSpaceTimeSmooth_antiDivGrad_local
      (isSpaceTimeSmooth_transportScalar cfg μ lam)).continuous_uncurry).trans (h μ lam hμ hle)⟩

/-! ### Part 4: Total Temperature Flux Increment Estimate -/

/-- Combined uniform supremum estimate on the total temperature flux increment `deltaFlux`:
`‖deltaFlux‖₀ ≤ C (μ³ / λ^{1 - α} + 1 / μ)` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_deltaFlux_le (cfg : SubstepConfig)
    {θ : PeriodicPDE.Torus3 → ℝ → ℝ} (hθ : IsSpaceTimeSmooth θ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (deltaFlux cfg θ μ lam) ≤
        C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 1 / (μ : ℝ)) := by
  obtain ⟨C1, hC1_pos, h1⟩ := exists_stSupNorm_antiDivGrad_oscFlux_le cfg hα0 hα1
  obtain ⟨C2, hC2_pos, h2⟩ := exists_stSupNorm_antiDivGrad_wGradTheta_le cfg hθ hα0 hα1
  obtain ⟨C3, hC3_pos, h3⟩ := exists_stSupNorm_antiDivGrad_transportScalar_le cfg hα0 hα1
  obtain ⟨C4, hC4_pos, h4⟩ := exists_stSupNorm_fluxErr_le cfg
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hrpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlam_pos _
  have hrpow_le : (lam : ℝ) ^ (1 - α) ≤ (lam : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith : 1 - α ≤ 1)
  let F1 : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦
    PeriodicPDE.antiDivGrad (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) x
  let F2 : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦ PeriodicPDE.antiDivGrad
    (fun y ↦ inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x
  let F3 : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦
    PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t) x
  let F4 : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦
    chiTotal cfg μ lam x t • wCorr cfg μ lam x t +
      ∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t • (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)
  have hsm1 : IsSpaceTimeSmooth F1 :=
    isSpaceTimeSmooth_antiDivGrad_local (isSpaceTimeSmooth_oscFlux cfg μ lam).pDiv
  have hsm2 : IsSpaceTimeSmooth F2 := isSpaceTimeSmooth_antiDivGrad_local
    (isSpaceTimeSmooth_inner_vec_local (isSpaceTimeSmooth_wTotal cfg μ lam) hθ.pGrad)
  have hsm3 : IsSpaceTimeSmooth F3 :=
    isSpaceTimeSmooth_antiDivGrad_local (isSpaceTimeSmooth_transportScalar cfg μ lam)
  have hsm4 : IsSpaceTimeSmooth F4 :=
    ((isSpaceTimeSmooth_chiTotal cfg μ lam).smul (isSpaceTimeSmooth_wCorr cfg μ lam)).add
      (isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦
        (isSpaceTimeSmooth_chiMode cfg μ lam l).smul (cfg.hv.sub (IsSpaceTimeSmooth.const _)))
  refine (stSupNorm_le_iff (isSpaceTimeSmooth_deltaFlux cfg hθ μ lam).continuous_uncurry).mpr
    fun x t ht ↦ ?_
  have hrearr : deltaFlux cfg θ μ lam x t = F1 x t + F2 x t + F3 x t + F4 x t := by
    rw [deltaFlux_apply]; dsimp only [F1, F2, F3, F4]; abel
  rw [hrearr]
  have hb1 : ‖F1 x t‖ ≤ C1 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
    (norm_le_stSupNorm hsm1.continuous_uncurry x ht).trans (h1 μ lam hμ hlam)
  have hb2 : ‖F2 x t‖ ≤ C2 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
    ((norm_le_stSupNorm hsm2.continuous_uncurry x ht).trans (h2 μ lam hμ hle)).trans <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hμ1 (by norm_num)) hC2_pos.le)
        hrpow_pos.le
  have hb3 : ‖F3 x t‖ ≤ C3 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
    ((norm_le_stSupNorm hsm3.continuous_uncurry x ht).trans (h3 μ lam hμ hle)).trans <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ1 (by omega : 2 ≤ 3)) hC3_pos.le)
        hrpow_pos.le
  have hb4 : ‖F4 x t‖ ≤ C4 * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 1 / (μ : ℝ)) := by
    have hraw := (norm_le_stSupNorm hsm4.continuous_uncurry x ht).trans (h4 μ lam hμ hlam hle)
    have hμ_le3 : (μ : ℝ) ≤ (μ : ℝ) ^ 3 := by
      simpa only [pow_one] using pow_le_pow_right₀ hμ1 (by omega : 1 ≤ 3)
    have hdiv : (μ : ℝ) / (lam : ℝ) ≤ (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
      (div_le_div_of_nonneg_right hμ_le3 hlam_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hrpow_pos hrpow_le)
    have hinv : (μ : ℝ)⁻¹ = 1 / (μ : ℝ) := by rw [one_div]
    exact hraw.trans (mul_le_mul_of_nonneg_left (by linarith) hC4_pos.le)
  have htri : ‖F1 x t + F2 x t + F3 x t + F4 x t‖ ≤ ‖F1 x t‖ + ‖F2 x t‖ + ‖F3 x t‖ + ‖F4 x t‖ :=
    (norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
  have hmul : (C1 + C2 + C3 + C4) * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 1 / (μ : ℝ)) =
      C1 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + C2 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) +
      C3 * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) +
      C4 * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 1 / (μ : ℝ)) +
      (C1 + C2 + C3) * (1 / (μ : ℝ)) := by ring
  have hrem_nn : 0 ≤ (C1 + C2 + C3) * (1 / (μ : ℝ)) := by positivity
  linarith

/-! ### Part 5: Temperature Torus-Average and Increment Estimates -/

/-- Stationary-phase bound on the spatial average of the temperature perturbation:
`|⨍_{T³} χ(·, t)| ≤ C μ / λ`. -/
theorem exists_abs_torusAvg_chiTotal_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y t)| ≤ C * (μ : ℝ) / (lam : ℝ) := by
  classical
  obtain ⟨Cβ, hCβ_pos, hβ⟩ := exists_stCmNorm_betaAmp_le cfg 1
  refine ⟨16 * Cβ, by positivity, fun μ lam hμ hlam t ht ↦ ?_⟩
  let Fc : Fin 8 → PeriodicPDE.Torus3 → ℂ := fun c y ↦
    ∑ l ∈ (activeBox cfg μ).filter (fun l ↦ latticeColor l = c),
      (betaAmp cfg μ l y t : ℂ) * timePhase cfg.k μ lam l t
  have hFc_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (Fc c) := fun c ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦
      isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
        ((isSpaceTimeSmooth_betaAmp cfg μ l).isPeriodicSmooth ht)) _
  have hdecomp : (fun y ↦ chiTotal cfg μ lam y t) =
      fun y ↦ ∑ c : Fin 8, (2 : ℝ) * (Fc c y * PeriodicPDE.oscExp
        (fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re := by
    ext y; rw [chiTotal_apply]
    refine sum_color8_two_re_osc (activeBox cfg μ) cfg.k lam _ _ y fun l _ ↦ ?_
    rw [chiMode_apply, modeWave_apply, ← Complex.re_ofReal_mul]
    congr 2; ring
  have hvol_pos : (0 : ℝ) < (2 * Real.pi) ^ 3 := pow_pos Real.two_pi_pos 3
  rw [PeriodicPDE.torusAvg_def, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hvol_pos, hdecomp]
  have hint_le : |∫ y : PeriodicPDE.Torus3, ∑ c : Fin 8, (2 : ℝ) * (Fc c y *
        PeriodicPDE.oscExp (fun n ↦ ((lam : ℤ) * ((2 ^ (c : ℕ) : ℕ) : ℤ)) * cfg.k n) y).re| ≤
      16 * (2 * Real.pi) ^ 3 * (Cβ * (μ : ℝ)) / (lam : ℝ) :=
    abs_integral_sum_color8_le cfg.hk (m := fun c ↦ ((2 ^ (c : ℕ) : ℕ) : ℤ))
      (fun c ↦ by positivity) hlam hFc_sm (Cβ * (μ : ℝ)) fun c ↦
      derivSeminorm_colorGroup_le 1 (activeBox cfg μ) (cfg.hv.isPeriodicSmooth ht).continuous μ c
        (f := fun l y ↦ (betaAmp cfg μ l y t : ℂ) * timePhase cfg.k μ lam l t)
        (fun l _ ↦ (isPeriodicSmooth_mul_const_complex (isPeriodicSmooth_ofReal
          ((isSpaceTimeSmooth_betaAmp cfg μ l).isPeriodicSmooth ht)) _).contDiff 1)
        (fun l _ y hne ↦ (latticeCutoff_support fun h0 ↦ hne (by simp [betaAmp_apply, h0])).le)
        (by positivity)
        (fun l _ _ ↦ by
          have hsm_l := (isSpaceTimeSmooth_betaAmp cfg μ l).isPeriodicSmooth ht
          rw [derivSeminorm_mul_const_complex 1 _
            ((isPeriodicSmooth_ofReal hsm_l).contDiff 1), norm_timePhase, one_mul]
          exact (derivSeminorm_ofReal_le 1 (hsm_l.contDiff 1)).trans <|
            (derivSeminorm_le_stDerivSeminorm 1 (isSpaceTimeSmooth_betaAmp cfg μ l) ht).trans <|
              (stDerivSeminorm_le_stCmNorm le_rfl _).trans (by simpa [pow_one] using hβ μ hμ l))
  calc ((2 * Real.pi) ^ 3)⁻¹ * |∫ y : PeriodicPDE.Torus3, _|
      ≤ ((2 * Real.pi) ^ 3)⁻¹ * (16 * (2 * Real.pi) ^ 3 * (Cβ * (μ : ℝ)) / (lam : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
    _ = 16 * Cβ * (μ : ℝ) / (lam : ℝ) := by field_simp [hvol_pos.ne']

/-- Sharp supremum estimate on the temperature increment `thetaNext - θ`:
`‖thetaNext - θ‖₀ ≤ 6 ‖β‖₀ + C μ / λ`. -/
theorem exists_stSupNorm_thetaNext_sub_le (θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stSupNorm (fun x t ↦ thetaNext θ cfg μ lam x t - θ x t) ≤
        6 * stSupNorm cfg.β + C * (μ : ℝ) / (lam : ℝ) := by
  obtain ⟨C, hC_pos, havg⟩ := exists_abs_torusAvg_chiTotal_le cfg
  refine ⟨C, hC_pos, fun μ lam hμ hlam ↦ ?_⟩
  have heq : (fun x t ↦ thetaNext θ cfg μ lam x t - θ x t) =
      fun x t ↦ chiTotal cfg μ lam x t -
        PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y t) := by
    ext x t; rw [thetaNext_apply]; ring
  have hsm := (isSpaceTimeSmooth_chiTotal cfg μ lam).sub
    (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))
  rw [heq]
  refine (stSupNorm_le_iff hsm.continuous_uncurry).mpr fun x t ht ↦ ?_
  have hχ := (norm_le_stSupNorm (isSpaceTimeSmooth_chiTotal cfg μ lam).continuous_uncurry x ht
    ).trans (stSupNorm_chiTotal_le cfg μ lam)
  have ha : ‖PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y t)‖ ≤ C * (μ : ℝ) / (lam : ℝ) := by
    rw [Real.norm_eq_abs]; exact havg μ lam hμ hlam t ht
  exact (norm_sub_le _ _).trans (add_le_add hχ ha)


end Papers.arxiv_1511_03448
