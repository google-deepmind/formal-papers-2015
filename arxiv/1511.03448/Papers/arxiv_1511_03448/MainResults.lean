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

public import Papers.arxiv_1511_03448.Iteration
public import Papers.arxiv_1511_03448.WeakSolutions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Main Theorems: Continuous Periodic Weak Solutions of the 3D Boussinesq Equations

This module proves the main results of Tao and Zhang (*On The Continuous Periodic Weak Solutions
Of Boussinesq Equations*, `arXiv:1511.03448v2`) from the iterative convex integration propositions
in `Iteration.lean` and the weak-solution limit machinery in `WeakSolutions.lean`:

1. **Theorem 1.1** (`theorem_1_1`): for every smooth positive kinetic energy
   profile `e : [0, 1] → (0, ∞)`, there exists `M = M(e) > 0` such that for every zero-mean
   background temperature `θ₀ ∈ ThetaZeroMean`, there is a continuous periodic weak Boussinesq
   solution `(v, p, θ)` with `h = 0`, kinetic energy `e(t)`, and `‖θ - θ₀‖₀ < 4M`.
2. **Remark 1.1** (`remark_1_1_nontrivial_theta`): choosing `θ₀(x) = 10 M cos(x₃) ∈ ThetaZeroMean`
   produces a non-trivial temperature `θ ≠ 0`.
3. **Theorem 1.2** (`theorem_1_2`): for every smooth positive kinetic energy
   profile `e` and every zero-mean separable heat source `h ∈ XiZeroMean`, there is a continuous
   periodic weak Boussinesq solution `(v, p, θ)` with heat source `h` and kinetic energy `e(t)`.
4. **Theorem 1.3** (`theorem_1_3`): for every `M > 0` and every `λ > 0`,
   there is a continuous periodic weak Boussinesq solution `(v, p, θ)` with `h = 0`, small initial
   velocity `‖v(·, 0)‖₀ ≤ 4M`, large thermal `L²` norm `∫₀¹ ∫_{T³} |θ|² ≥ λ²`, and velocity
   oscillation `sup_x ‖v(x, t)‖ ≥ λ` and `inf_x ‖v(x, t)‖ ≤ 4M` for all `t ∈ [1/2, 1]`.
5. **Non-vacuity witnesses** verifying that all theorem hypotheses are jointly inhabited on
   concrete non-degenerate periodic fields.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology
open MeasureTheory Set Filter Topology

/-! ### Part 1: Geometric-Series Cauchy Limit Engine -/

private theorem inv_one_sub_inv_sqrt_two_lt_four :
    (1 - (Real.sqrt 2)⁻¹)⁻¹ < (4 : ℝ) := by
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsq_gt
  have hden_pos : 0 < 1 - (Real.sqrt 2)⁻¹ := sub_pos.mpr hinv_lt
  rw [inv_lt_comm₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
  have hmul : 1 < 4 * (1 - (Real.sqrt 2)⁻¹) := by
    have hinv_le : (Real.sqrt 2)⁻¹ < 3 / 4 := by
      rw [inv_lt_comm₀ hsq_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      have h43 : (4 / 3 : ℝ) ^ 2 < 2 := by norm_num
      have h1 : Real.sqrt ((4 / 3 : ℝ) ^ 2) < Real.sqrt 2 :=
        Real.sqrt_lt_sqrt (by positivity) h43
      rw [Real.sqrt_sq (by norm_num)] at h1
      linarith
    linarith
  linarith

private theorem sqrt_div_two_pow (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (n : ℕ) :
    Real.sqrt (δ₀ / (2 : ℝ) ^ n) = Real.sqrt δ₀ * ((Real.sqrt 2)⁻¹) ^ n := by
  have h2n : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [Real.sqrt_div hδ₀, h2n, inv_pow, div_eq_mul_inv]

private theorem norm_toContinuousMap_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : PeriodicPDE.Torus3 → ℝ → E}
    (hF : IsSpaceTimeSmooth F) (hG : IsSpaceTimeSmooth G) :
    ‖hF.toContinuousMap - hG.toContinuousMap‖ ≤ stSupNorm (fun x t ↦ F x t - G x t) := by
  refine (ContinuousMap.norm_le _ (stSupNorm_nonneg _)).mpr fun p ↦ ?_
  simpa using norm_le_stSupNorm (F := fun x t ↦ F x t - G x t)
    (hF.sub hG).continuous_uncurry p.1 p.2.2

private theorem norm_toContinuousMap_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    ‖hF.toContinuousMap‖ ≤ stSupNorm F := by
  refine (ContinuousMap.norm_le _ (stSupNorm_nonneg _)).mpr fun p ↦ ?_
  simpa using norm_le_stSupNorm hF.continuous_uncurry p.1 p.2.2

private theorem cauchy_limit_of_geometric {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → C(SpaceTime, E)} {C : ℝ} (hC : 0 < C)
    (hstep : ∀ n : ℕ, ‖u (n + 1) - u n‖ ≤ C * ((Real.sqrt 2)⁻¹) ^ n) :
    ∃ uLim : C(SpaceTime, E),
      Tendsto u atTop (𝓝 uLim) ∧
      ‖uLim - u 0‖ < 4 * C := by
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by
    rw [show (1 : ℝ) = Real.sqrt (1 ^ 2) by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hcauchy : CauchySeq u :=
    cauchySeq_of_le_geometric r C hr1 fun n ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact hstep n
  obtain ⟨uLim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hdist_le : ∀ n : ℕ, ‖u n - u 0‖ ≤ C * (1 - r)⁻¹ := by
    intro n
    have hsum : ‖u n - u 0‖ ≤ ∑ k ∈ Finset.range n, C * r ^ k := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have htri : ‖u (k + 1) - u 0‖ ≤ ‖u (k + 1) - u k‖ + ‖u k - u 0‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (u (k + 1)) (u k) (u 0)
        linarith [hstep k]
    refine hsum.trans ?_
    rw [← Finset.mul_sum, geom_sum_eq hr1.ne, div_eq_mul_inv]
    have hden : 0 < 1 - r := sub_pos.mpr hr1
    have hnum : r ^ n - 1 ≤ 0 := by
      have : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
      linarith
    have hrew : (r ^ n - 1) * (r - 1)⁻¹ = (1 - r ^ n) * (1 - r)⁻¹ := by
      field_simp [hden.ne', (sub_ne_zero.mpr hr1.ne)]
      ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    simpa using mul_le_mul_of_nonneg_right
      (by linarith [pow_nonneg hr0 n] : 1 - r ^ n ≤ 1) (inv_nonneg.mpr hden.le)
  have hnorm_lim : ‖uLim - u 0‖ ≤ C * (1 - r)⁻¹ := by
    have ht : Tendsto (fun n ↦ ‖u n - u 0‖) atTop (𝓝 ‖uLim - u 0‖) :=
      (hlim.sub tendsto_const_nhds).norm
    exact le_of_tendsto ht (Eventually.of_forall hdist_le)
  refine ⟨uLim, hlim, lt_of_le_of_lt hnorm_lim ?_⟩
  calc C * (1 - r)⁻¹ < C * 4 :=
        mul_lt_mul_of_pos_left inv_one_sub_inv_sqrt_two_lt_four hC
    _ = 4 * C := mul_comm C 4

private theorem tendsto_zero_of_geometric {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → C(SpaceTime, E)} {A : ℝ} (_hA : 0 ≤ A)
    (hbd : ∀ n : ℕ, ‖u n‖ ≤ A / (2 : ℝ) ^ n) :
    Tendsto u atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  have hpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun n : ℕ ↦ A / (2 : ℝ) ^ n) = fun n ↦ A * (1 / 2 : ℝ) ^ n := by
    ext n; rw [one_div, inv_pow, div_eq_mul_inv]
  rw [heq]
  simpa using hpow.const_mul A

private theorem tendsto_kinetic_energy
    {v_n : ℕ → PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv_sm : ∀ n, IsSpaceTimeSmooth (v_n n))
    {v : C(SpaceTime, Vec3)}
    (hv_lim : Tendsto (fun n ↦ (hv_sm n).toContinuousMap) atTop (𝓝 v))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ ∫ x : PeriodicPDE.Torus3, ‖v_n n x t‖ ^ 2) atTop
      (𝓝 (∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2)) := by
  have hnv : Tendsto (fun n ↦ ‖(hv_sm n).toContinuousMap - v‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv_lim
  have hnv_n : Tendsto (fun n ↦ ‖(hv_sm n).toContinuousMap‖) atTop (𝓝 ‖v‖) := hv_lim.norm
  have hbd_tendsto : Tendsto (fun n ↦ (2 * Real.pi) ^ 3 *
      ((‖(hv_sm n).toContinuousMap‖ + ‖v‖) * ‖(hv_sm n).toContinuousMap - v‖)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ‖(hv_sm n).toContinuousMap‖ + ‖v‖) atTop (𝓝 (‖v‖ + ‖v‖)) :=
      hnv_n.add tendsto_const_nhds
    simpa using ((hsum.mul hnv).const_mul ((2 * Real.pi) ^ 3))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    hbd_tendsto)
  rw [Real.norm_eq_abs]
  have hint_n : Integrable (fun x : PeriodicPDE.Torus3 ↦ ‖v_n n x t‖ ^ 2) :=
    ((((hv_sm n).isPeriodicSmooth ht).continuous.norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_v : Integrable (fun x : PeriodicPDE.Torus3 ↦ ‖evalST v x t‖ ^ 2) := by
    have hc : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST v x t) :=
      (continuous_evalST v).comp (continuous_id.prodMk continuous_const)
    exact (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hint_n hint_v]
  calc |∫ x : PeriodicPDE.Torus3, (‖v_n n x t‖ ^ 2 - ‖evalST v x t‖ ^ 2)|
      ≤ ∫ x : PeriodicPDE.Torus3, |‖v_n n x t‖ ^ 2 - ‖evalST v x t‖ ^ 2| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun x : PeriodicPDE.Torus3 ↦ ‖v_n n x t‖ ^ 2 - ‖evalST v x t‖ ^ 2)
    _ ≤ ∫ _ : PeriodicPDE.Torus3,
          (‖(hv_sm n).toContinuousMap‖ + ‖v‖) * ‖(hv_sm n).toContinuousMap - v‖ := by
        refine integral_mono (hint_n.sub hint_v).abs
          (integrable_const _) fun x ↦ ?_
        have hdiff : |‖v_n n x t‖ ^ 2 - ‖evalST v x t‖ ^ 2| =
            (‖v_n n x t‖ + ‖evalST v x t‖) * |‖v_n n x t‖ - ‖evalST v x t‖| := by
          rw [show ‖v_n n x t‖ ^ 2 - ‖evalST v x t‖ ^ 2 =
            (‖v_n n x t‖ + ‖evalST v x t‖) * (‖v_n n x t‖ - ‖evalST v x t‖) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
        rw [hdiff]
        have h1 : ‖v_n n x t‖ ≤ ‖(hv_sm n).toContinuousMap‖ := by
          simpa using ContinuousMap.norm_coe_le_norm (hv_sm n).toContinuousMap (x, ⟨t, ht⟩)
        have h2 : ‖evalST v x t‖ ≤ ‖v‖ := norm_evalST_le v x t
        have h3 : |‖v_n n x t‖ - ‖evalST v x t‖| ≤ ‖(hv_sm n).toContinuousMap - v‖ :=
          (abs_norm_sub_norm_le _ _).trans (by
            simpa [evalST_of_mem _ _ ht] using
              ContinuousMap.norm_coe_le_norm ((hv_sm n).toContinuousMap - v) (x, ⟨t, ht⟩))
        exact mul_le_mul (add_le_add h1 h2) h3 (abs_nonneg _) (by positivity)
    _ = (2 * Real.pi) ^ 3 *
          ((‖(hv_sm n).toContinuousMap‖ + ‖v‖) * ‖(hv_sm n).toContinuousMap - v‖) := by
        rw [integral_const, smul_eq_mul, PeriodicPDE.volume_torus_real 3]

private theorem limit_of_boussinesq_seq
    {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hh : Continuous fun q : SpaceTime ↦ h q.1 q.2)
    {δ₀ η M : ℝ} (hδ₀ : 0 < δ₀) (hη : 0 < η) (hM : 0 < M)
    {v_n : ℕ → PeriodicPDE.Torus3 → ℝ → Vec3}
    {p_n θ_n : ℕ → PeriodicPDE.Torus3 → ℝ → ℝ}
    {R_n : ℕ → PeriodicPDE.Torus3 → ℝ → Mat3}
    {f_n : ℕ → PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : ∀ n, IsBoussinesqReynolds h (v_n n) (p_n n) (θ_n n) (R_n n) (f_n n))
    (hR : ∀ n, stSupNorm (R_n n) ≤ η * (δ₀ / (2 : ℝ) ^ n))
    (hf : ∀ n, stSupNorm (f_n n) ≤ η * (δ₀ / (2 : ℝ) ^ n))
    (hv : ∀ n, stSupNorm (fun x t ↦ v_n (n + 1) x t - v_n n x t) ≤ M * Real.sqrt (δ₀ / 2 ^ n))
    (hθ : ∀ n, stSupNorm (fun x t ↦ θ_n (n + 1) x t - θ_n n x t) ≤ M * Real.sqrt (δ₀ / 2 ^ n))
    (hp : ∀ n, stSupNorm (fun x t ↦ p_n (n + 1) x t - p_n n x t) ≤ M * Real.sqrt (δ₀ / 2 ^ n)) :
    ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
      IsWeakBoussinesqSolution h v p θ ∧
      ‖v - (hBR 0).smooth_v.toContinuousMap‖ < 4 * M * Real.sqrt δ₀ ∧
      ‖θ - (hBR 0).smooth_θ.toContinuousMap‖ < 4 * M * Real.sqrt δ₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun n ↦ ∫ x : PeriodicPDE.Torus3, ‖v_n n x t‖ ^ 2) atTop
          (𝓝 (∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2)) := by
  have hC : 0 < M * Real.sqrt δ₀ := mul_pos hM (Real.sqrt_pos.mpr hδ₀)
  obtain ⟨v, hv_lim, hv_dist⟩ := cauchy_limit_of_geometric hC
    (u := fun n ↦ (hBR n).smooth_v.toContinuousMap) fun n ↦
      (norm_toContinuousMap_sub_le (hBR (n + 1)).smooth_v (hBR n).smooth_v).trans
        ((hv n).trans_eq (by rw [sqrt_div_two_pow δ₀ hδ₀.le n, ← mul_assoc]))
  obtain ⟨θ, hθ_lim, hθ_dist⟩ := cauchy_limit_of_geometric hC
    (u := fun n ↦ (hBR n).smooth_θ.toContinuousMap) fun n ↦
      (norm_toContinuousMap_sub_le (hBR (n + 1)).smooth_θ (hBR n).smooth_θ).trans
        ((hθ n).trans_eq (by rw [sqrt_div_two_pow δ₀ hδ₀.le n, ← mul_assoc]))
  obtain ⟨p, hp_lim, _⟩ := cauchy_limit_of_geometric hC
    (u := fun n ↦ (hBR n).smooth_p.toContinuousMap) fun n ↦
      (norm_toContinuousMap_sub_le (hBR (n + 1)).smooth_p (hBR n).smooth_p).trans
        ((hp n).trans_eq (by rw [sqrt_div_two_pow δ₀ hδ₀.le n, ← mul_assoc]))
  have hR_lim : Tendsto (fun n ↦ (hBR n).smooth_R.toContinuousMap) atTop (𝓝 0) :=
    tendsto_zero_of_geometric (A := η * δ₀) (by positivity) fun n ↦
      (norm_toContinuousMap_le (hBR n).smooth_R).trans (by
        rw [mul_div_assoc]; exact hR n)
  have hf_lim : Tendsto (fun n ↦ (hBR n).smooth_f.toContinuousMap) atTop (𝓝 0) :=
    tendsto_zero_of_geometric (A := η * δ₀) (by positivity) fun n ↦
      (norm_toContinuousMap_le (hBR n).smooth_f).trans (by
        rw [mul_div_assoc]; exact hf n)
  refine ⟨v, p, θ,
    isWeakBoussinesqSolution_of_tendsto hh hBR hv_lim hp_lim hθ_lim hR_lim hf_lim,
    by linarith [show 4 * (M * Real.sqrt δ₀) = 4 * M * Real.sqrt δ₀ by ring],
    by linarith [show 4 * (M * Real.sqrt δ₀) = 4 * M * Real.sqrt δ₀ by ring],
    fun t ht ↦ tendsto_kinetic_energy (fun n ↦ (hBR n).smooth_v) hv_lim ht⟩

/-! ### Part 2: Periodic Trigonometric Helpers on `AddCircle (2π)` -/

private def circleSinN (m : ℕ) (z : AddCircle (2 * Real.pi)) : ℝ :=
  Real.sin ((m : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 z : ℝ))

private def circleCosN (m : ℕ) (z : AddCircle (2 * Real.pi)) : ℝ :=
  Real.cos ((m : ℝ) * (AddCircle.equivIco (2 * Real.pi) 0 z : ℝ))

private lemma circleSinN_coe (m : ℕ) (r : ℝ) :
    circleSinN m (r : AddCircle (2 * Real.pi)) = Real.sin ((m : ℝ) * r) := by
  let x₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (r : AddCircle (2 * Real.pi)) : ℝ)
  have hcoe : (x₀ : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ : (r - x₀ : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]; exact hcoe.symm
  have hr : (m : ℝ) * r = (m : ℝ) * x₀ + ((m : ℤ) * k : ℤ) * (2 * Real.pi) := by
    have hk' : (k : ℝ) * (2 * Real.pi) = r - x₀ := by simpa [zsmul_eq_mul] using hk
    push_cast; nlinarith
  change Real.sin ((m : ℝ) * x₀) = Real.sin ((m : ℝ) * r)
  rw [hr, Real.sin_periodic.int_mul ((m : ℤ) * k) ((m : ℝ) * x₀)]

private lemma circleCosN_coe (m : ℕ) (r : ℝ) :
    circleCosN m (r : AddCircle (2 * Real.pi)) = Real.cos ((m : ℝ) * r) := by
  let x₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 (r : AddCircle (2 * Real.pi)) : ℝ)
  have hcoe : (x₀ : AddCircle (2 * Real.pi)) = (r : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ : (r - x₀ : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]; exact hcoe.symm
  have hr : (m : ℝ) * r = (m : ℝ) * x₀ + ((m : ℤ) * k : ℤ) * (2 * Real.pi) := by
    have hk' : (k : ℝ) * (2 * Real.pi) = r - x₀ := by simpa [zsmul_eq_mul] using hk
    push_cast; nlinarith
  change Real.cos ((m : ℝ) * x₀) = Real.cos ((m : ℝ) * r)
  rw [hr, Real.cos_periodic.int_mul ((m : ℤ) * k) ((m : ℝ) * x₀)]

private lemma integral_circleCosN_eq_zero {m : ℕ} (hm : m ≠ 0) :
    ∫ s : AddCircle (2 * Real.pi), circleCosN m s = 0 := by
  rw [← AddCircle.integral_preimage (2 * Real.pi) (0 : ℝ) (circleCosN m), zero_add,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have heq : ∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      circleCosN m (r : AddCircle (2 * Real.pi)) = Real.cos ((m : ℝ) * r) :=
    fun r _ ↦ circleCosN_coe m r
  rw [intervalIntegral.integral_congr heq]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ Real.sin ((m : ℝ) * s) / (m : ℝ)) (Real.cos ((m : ℝ) * r)) r := by
    intro r _
    have h1 := ((Real.hasDerivAt_sin ((m : ℝ) * r)).comp r
      ((hasDerivAt_id r).const_mul (m : ℝ))).div_const (m : ℝ)
    simpa [hm_ne, mul_comm] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have := Real.sin_periodic.int_mul (m : ℤ) (0 : ℝ)
    simpa [zero_add] using this
  simp [hsin]

private lemma integral_torus3_of_coord2 (b : AddCircle (2 * Real.pi) → ℝ) :
    (∫ x : PeriodicPDE.Torus3, b (x 2)) =
      (∫ s : AddCircle (2 * Real.pi), b s) * (2 * Real.pi) ^ 2 := by
  let e : (Fin 3 → AddCircle (2 * Real.pi)) ≃ᵐ
      (AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi))) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ AddCircle (2 * Real.pi)) 2
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ AddCircle (2 * Real.pi)) 2
  have hcomp := hmp.integral_comp'
    (fun p : AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi)) ↦ b p.1)
  have h1 : (fun x : Fin 3 → AddCircle (2 * Real.pi) ↦ b (e x).1) = fun x ↦ b (x 2) := rfl
  rw [h1] at hcomp
  have h2 : (∫ y : AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi)), b y.1) =
      ∫ z : AddCircle (2 * Real.pi) × (Fin 2 → AddCircle (2 * Real.pi)),
        b z.1 * (fun _ : Fin 2 → AddCircle (2 * Real.pi) ↦ (1 : ℝ)) z.2 := by simp
  rw [hcomp, h2, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (f := b) (g := fun _ ↦ (1 : ℝ)),
    MeasureTheory.integral_const, smul_eq_mul, mul_one, PeriodicPDE.volume_torus_real 2]

private lemma integral_circleSinN_sq {m : ℕ} (hm : m ≠ 0) :
    ∫ s : AddCircle (2 * Real.pi), (circleSinN m s) ^ 2 = Real.pi := by
  rw [← AddCircle.integral_preimage (2 * Real.pi) (0 : ℝ) (fun s ↦ (circleSinN m s) ^ 2),
    zero_add, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have heq : ∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      (circleSinN m (r : AddCircle (2 * Real.pi))) ^ 2 =
        1 / 2 - Real.cos ((2 * m : ℕ) * r) / 2 := fun r _ ↦ by
    rw [circleSinN_coe, Real.sin_sq_eq_half_sub]
    push_cast; ring_nf
  rw [intervalIntegral.integral_congr heq]
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun r : ℝ ↦ Real.cos ((2 * m : ℕ) * r) / 2) volume 0
      (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, intervalIntegral.integral_div]
  have hcos0 : ∫ r in (0 : ℝ)..(2 * Real.pi), Real.cos ((2 * m : ℕ) * r) = 0 := by
    have h2m : (2 * m : ℕ) ≠ 0 := Nat.mul_ne_zero (by norm_num) hm
    have hI' : ∫ r in (0 : ℝ)..(2 * Real.pi),
        circleCosN (2 * m) (r : AddCircle (2 * Real.pi)) = 0 := by
      have hI := integral_circleCosN_eq_zero h2m
      rw [← AddCircle.integral_preimage (2 * Real.pi) (0 : ℝ) (circleCosN (2 * m)), zero_add,
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hI
      exact hI
    calc ∫ r in (0 : ℝ)..(2 * Real.pi), Real.cos ((2 * m : ℕ) * r)
        = ∫ r in (0 : ℝ)..(2 * Real.pi), circleCosN (2 * m) (r : AddCircle (2 * Real.pi)) :=
          intervalIntegral.integral_congr fun r _ ↦ (circleCosN_coe (2 * m) r).symm
      _ = 0 := hI'
  rw [hcos0]; ring

/-! ### Part 3: Iteration Engine for Proposition 2.1 (Theorems 1.1 and 1.2) -/

private structure IterState1 (h : PeriodicPDE.Torus3 → ℝ → ℝ) (e : ℝ → ℝ) (η : ℝ) (n : ℕ) where
  v : PeriodicPDE.Torus3 → ℝ → Vec3
  p : PeriodicPDE.Torus3 → ℝ → ℝ
  θ : PeriodicPDE.Torus3 → ℝ → ℝ
  R : PeriodicPDE.Torus3 → ℝ → Mat3
  f : PeriodicPDE.Torus3 → ℝ → Vec3
  hBR : IsBoussinesqReynolds h v p θ R f
  hen : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    3 * (1 / (2 : ℝ) ^ n) / 4 * e t ≤ e t - ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2 ∧
    e t - ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2 ≤ 5 * (1 / (2 : ℝ) ^ n) / 4 * e t
  hR : stSupNorm R ≤ η * (1 / (2 : ℝ) ^ n)
  hf : stSupNorm f ≤ η * (1 / (2 : ℝ) ^ n)

private theorem iterate_proposition_2_1 {e : ℝ → ℝ}
    (he_sm : ContDiffOn ℝ ∞ e (Set.Icc 0 1))
    (he_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {h : PeriodicPDE.Torus3 → ℝ → ℝ}
        (_ : Continuous fun q : SpaceTime ↦ h q.1 q.2)
        {p₀ θ₀ : PeriodicPDE.Torus3 → ℝ → ℝ}
        (_hBR₀ : IsBoussinesqReynolds h (fun _ _ ↦ 0) p₀ θ₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0)),
        ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
          IsWeakBoussinesqSolution h v p θ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, e t = ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2) ∧
          stSupNorm (fun x t ↦ evalST θ x t - θ₀ x t) < 4 * M := by
  obtain ⟨η, M, hη, hM, hprop⟩ := proposition_2_1 he_sm he_pos
  refine ⟨M, hM, fun {h} hh {p₀ θ₀} hBR₀ ↦ ?_⟩
  have hstep : ∀ (n : ℕ) (s : IterState1 h e η n),
      ∃ s' : IterState1 h e η (n + 1),
        stSupNorm (fun x t ↦ s'.v x t - s.v x t) ≤ M * Real.sqrt (1 / (2 : ℝ) ^ n) ∧
        stSupNorm (fun x t ↦ s'.θ x t - s.θ x t) ≤ M * Real.sqrt (1 / (2 : ℝ) ^ n) ∧
        stSupNorm (fun x t ↦ s'.p x t - s.p x t) ≤ M * Real.sqrt (1 / (2 : ℝ) ^ n) := by
    intro n s
    have hδ0 : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    have hδ1 : (1 / (2 : ℝ) ^ n : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    obtain ⟨v', p', θ', R', f', hBR', hen', hR', hf', hv', hθ', hp'⟩ :=
      hprop h (1 / (2 : ℝ) ^ n) hδ0 hδ1 s.v s.p s.θ s.R s.f s.hBR s.hen s.hR s.hf
    have hpow : (1 / (2 : ℝ) ^ (n + 1) : ℝ) = (1 / (2 : ℝ) ^ n) / 2 := by
      rw [pow_succ]; ring
    refine ⟨⟨v', p', θ', R', f', hBR', fun t ht ↦ ?_, ?_, ?_⟩, hv', hθ', hp'⟩
    · have h1 := (hen' t ht).1
      have h2 := (hen' t ht).2
      rw [hpow]; constructor <;> linarith
    · rw [hpow]; linarith
    · rw [hpow]; linarith
  let s₀ : IterState1 h e η 0 := {
    v := fun _ _ ↦ 0, p := p₀, θ := θ₀, R := fun _ _ ↦ 0, f := fun _ _ ↦ 0,
    hBR := hBR₀,
    hen := fun t ht ↦ by
      have he0 := he_pos t ht
      simp only [pow_zero, div_one, norm_zero, zero_pow two_ne_zero, integral_zero, sub_zero]
      constructor <;> linarith,
    hR := (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by
      simp [hη.le],
    hf := (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by
      simp [hη.le]
  }
  let seq : (n : ℕ) → IterState1 h e η n := Nat.rec s₀ fun n s ↦ (hstep n s).choose
  have hseq_step : ∀ n : ℕ,
      stSupNorm (fun x t ↦ (seq (n + 1)).v x t - (seq n).v x t) ≤
        M * Real.sqrt (1 / (2 : ℝ) ^ n) ∧
      stSupNorm (fun x t ↦ (seq (n + 1)).θ x t - (seq n).θ x t) ≤
        M * Real.sqrt (1 / (2 : ℝ) ^ n) ∧
      stSupNorm (fun x t ↦ (seq (n + 1)).p x t - (seq n).p x t) ≤
        M * Real.sqrt (1 / (2 : ℝ) ^ n) :=
    fun n ↦ (hstep n (seq n)).choose_spec
  obtain ⟨v, p, θ, hweak, _, hθ_dist, hkin⟩ := limit_of_boussinesq_seq hh zero_lt_one hη hM
    (fun n ↦ (seq n).hBR) (fun n ↦ (seq n).hR) (fun n ↦ (seq n).hf)
    (fun n ↦ (hseq_step n).1) (fun n ↦ (hseq_step n).2.1) (fun n ↦ (hseq_step n).2.2)
  refine ⟨v, p, θ, hweak, fun t ht ↦ ?_, ?_⟩
  · have hlim_sub : Tendsto (fun n ↦ e t - ∫ x : PeriodicPDE.Torus3, ‖(seq n).v x t‖ ^ 2)
        atTop (𝓝 (e t - ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2)) :=
      tendsto_const_nhds.sub (hkin t ht)
    have hzero : Tendsto (fun n ↦ e t - ∫ x : PeriodicPDE.Torus3, ‖(seq n).v x t‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ((seq n).hen t ht).2) ?_
      · have h1 := ((seq n).hen t ht).1
        have he0 := (he_pos t ht).le
        have hpos : (0 : ℝ) ≤ 3 * (1 / (2 : ℝ) ^ n) / 4 * e t := by positivity
        linarith
      · have hpow : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have heq : (fun n : ℕ ↦ 5 * (1 / (2 : ℝ) ^ n) / 4 * e t) =
            fun n ↦ (5 / 4 * e t) * (1 / 2 : ℝ) ^ n := by
          ext n; rw [one_div, one_div, inv_pow]; ring
        rw [heq]
        simpa using hpow.const_mul (5 / 4 * e t)
    have heq0 : e t - ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2 = 0 :=
      tendsto_nhds_unique hlim_sub hzero
    linarith
  · have hcont : Continuous (fun q : SpaceTime ↦ evalST θ q.1 q.2 - θ₀ q.1 q.2) := by
      have hc1 : Continuous (fun q : SpaceTime ↦ evalST θ q.1 q.2) := by
        simpa [evalST_of_mem] using θ.continuous
      exact hc1.sub hBR₀.smooth_θ.continuous_uncurry
    have hle : stSupNorm (fun x t ↦ evalST θ x t - θ₀ x t) ≤
        ‖θ - (seq 0).hBR.smooth_θ.toContinuousMap‖ := by
      refine (stSupNorm_le_iff hcont).mpr fun x t ht ↦ ?_
      simpa [evalST_of_mem _ _ ht, s₀, seq] using
        ContinuousMap.norm_coe_le_norm (θ - (seq 0).hBR.smooth_θ.toContinuousMap) (x, ⟨t, ht⟩)
    exact lt_of_le_of_lt hle (by simpa using hθ_dist)

/-! ### Part 4: Theorem 1.1, Remark 1.1, and Theorem 1.2 -/

/-- Theorem 1.1 (repaired with zero-mean background temperature `θ₀ ∈ Θ₀`):
for every smooth positive kinetic energy profile `e : [0, 1] → (0, ∞)`, there exists a constant
`M = M(e) > 0` independent of `θ₀` such that for every `θ₀ ∈ ThetaZeroMean`, there is a
continuous periodic weak solution `(v, p, θ)` of the 3D Boussinesq equations (`h = 0`) with
kinetic energy `e(t)` and uniform temperature bound `‖θ - θ₀‖₀ < 4M`. -/
theorem theorem_1_1 {e : ℝ → ℝ}
    (he_sm : ContDiffOn ℝ ∞ e (Set.Icc 0 1))
    (he_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {θ₀ : PeriodicPDE.Torus3 → ℝ}, θ₀ ∈ ThetaZeroMean →
        ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
          IsWeakBoussinesqSolution (fun _ _ ↦ 0) v p θ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, e t = ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2) ∧
          stSupNorm (fun x t ↦ evalST θ x t - θ₀ x) < 4 * M := by
  obtain ⟨M, hM, hiter⟩ := iterate_proposition_2_1 he_sm he_pos
  refine ⟨M, hM, fun {θ₀} hθ₀ ↦ ?_⟩
  obtain ⟨p₀, hBR₀⟩ := exists_boussinesqReynolds_of_mem_ThetaZeroMean hθ₀
  exact hiter continuous_const hBR₀

/-- Remark 1.1 (Section 1): taking the zero-mean background temperature
`θ₀(x) = 10 M cos(x₃) ∈ ThetaZeroMean` in Theorem 1.1 yields a continuous periodic weak
Boussinesq solution with prescribed kinetic energy `e(t)` and non-zero temperature `θ ≠ 0`. -/
theorem remark_1_1_nontrivial_theta {e : ℝ → ℝ}
    (he_sm : ContDiffOn ℝ ∞ e (Set.Icc 0 1))
    (he_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t) :
    ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
      IsWeakBoussinesqSolution (fun _ _ ↦ 0) v p θ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, e t = ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2) ∧
      θ ≠ 0 := by
  obtain ⟨M, hM, hthm⟩ := theorem_1_1 he_sm he_pos
  let θ₀ : PeriodicPDE.Torus3 → ℝ := fun x ↦ 10 * M * circleCosN 1 (x 2)
  have hθ₀_sm : PeriodicPDE.IsPeriodicSmooth θ₀ := by
    rw [PeriodicPDE.isPeriodicSmooth_iff]
    have heq : PeriodicPDE.lift θ₀ = fun y : Vec3 ↦ 10 * M * Real.cos (y 2) := by
      ext y; simp [θ₀, PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply, circleCosN_coe]
    rw [heq]
    exact contDiff_const.mul
      (Real.contDiff_cos.comp (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff)
  have hθ₀_mem : θ₀ ∈ ThetaZeroMean := by
    rw [mem_ThetaZeroMean_iff, mem_ThetaClass_iff]
    refine ⟨⟨hθ₀_sm, ⟨fun s ↦ 10 * M * circleCosN 1 s, fun _ ↦ rfl⟩⟩, ?_⟩
    rw [show (∫ x : PeriodicPDE.Torus3, θ₀ x) =
        (∫ s : AddCircle (2 * Real.pi), 10 * M * circleCosN 1 s) * (2 * Real.pi) ^ 2 from
      integral_torus3_of_coord2 (fun s ↦ 10 * M * circleCosN 1 s)]
    rw [integral_const_mul, integral_circleCosN_eq_zero one_ne_zero, mul_zero, zero_mul]
  obtain ⟨v, p, θ, hweak, hen, hdev⟩ := hthm hθ₀_mem
  refine ⟨v, p, θ, hweak, hen, ?_⟩
  intro hzero
  have hcont : Continuous (fun q : SpaceTime ↦ evalST θ q.1 q.2 - θ₀ q.1) := by
    have hc1 : Continuous (fun q : SpaceTime ↦ evalST θ q.1 q.2) := by
      simpa [evalST_of_mem] using θ.continuous
    exact hc1.sub (hθ₀_sm.continuous.comp continuous_fst)
  have hpt := (norm_le_stSupNorm hcont 0 ⟨le_rfl, zero_le_one⟩).trans_lt hdev
  have hθ₀_zero : θ₀ 0 = 10 * M := by
    change 10 * M * circleCosN 1 ((0 : ℝ) : AddCircle (2 * Real.pi)) = 10 * M
    rw [circleCosN_coe]; simp
  rw [hzero] at hpt
  have hev0 : evalST (0 : C(SpaceTime, ℝ)) 0 0 = 0 := by simp [evalST_of_mem]
  rw [hev0, hθ₀_zero, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith)] at hpt
  linarith

/-- Theorem 1.2 (repaired with smooth periodic zero-mean separable heat source
`h ∈ Ξ₀`): for every smooth positive kinetic energy profile `e : [0, 1] → (0, ∞)` and every
`h ∈ XiZeroMean`, there is a continuous periodic weak solution `(v, p, θ)` of the 3D Boussinesq
equations with heat source `h` and kinetic energy `e(t)`. -/
theorem theorem_1_2 {e : ℝ → ℝ}
    (he_sm : ContDiffOn ℝ ∞ e (Set.Icc 0 1))
    (he_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t)
    {h : PeriodicPDE.Torus3 → ℝ → ℝ} (hh : h ∈ XiZeroMean) :
    ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
      IsWeakBoussinesqSolution h v p θ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, e t = ∫ x : PeriodicPDE.Torus3, ‖evalST v x t‖ ^ 2 := by
  obtain ⟨M, _, hiter⟩ := iterate_proposition_2_1 he_sm he_pos
  obtain ⟨p₀, θ₀, hBR₀⟩ := exists_boussinesqReynolds_of_mem_XiZeroMean hh
  have hh_cont : Continuous (fun q : SpaceTime ↦ h q.1 q.2) := by
    rw [mem_XiZeroMean_iff] at hh
    rcases hh with ⟨a, b, ha, hb, _, hh_eq⟩
    have hb_sm : PeriodicPDE.IsPeriodicSmooth (fun x : PeriodicPDE.Torus3 ↦ b (x 2)) := by
      rw [PeriodicPDE.isPeriodicSmooth_iff]
      have heq : PeriodicPDE.lift (fun x : PeriodicPDE.Torus3 ↦ b (x 2)) =
          (fun s : ℝ ↦ b (s : AddCircle (2 * Real.pi))) ∘
            (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ) := by
        ext x; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply]
      rw [heq]
      exact hb.comp (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff
    have ha_cont : Continuous (fun q : SpaceTime ↦ a q.2) :=
      ha.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd) fun q ↦ q.2.2
    have heq : (fun q : SpaceTime ↦ h q.1 q.2) = fun q ↦ a q.2 * b (q.1 2) := by
      ext q; exact hh_eq q.1 q.2
    rw [heq]
    exact ha_cont.mul (hb_sm.continuous.comp continuous_fst)
  obtain ⟨v, p, θ, hweak, hen, _⟩ := hiter hh_cont hBR₀
  exact ⟨v, p, θ, hweak, hen⟩

/-! ### Part 5: Initial Data and Iteration for Theorem 1.3 -/

private lemma pDeriv_coord_fun (j : Fin 3) {B b : AddCircle (2 * Real.pi) → ℝ}
    (hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ B (r : AddCircle (2 * Real.pi))) (b s) s)
    (i : Fin 3) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv i (fun y : PeriodicPDE.Torus3 ↦ B (y j)) x =
      if i = j then b (x j) else 0 := by
  let x₀ : Vec3 := PeriodicPDE.torusRepr x
  have hlift : PeriodicPDE.lift (fun y : PeriodicPDE.Torus3 ↦ B (y j)) =
      (fun s : ℝ ↦ B (s : AddCircle (2 * Real.pi))) ∘ (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) := by
    ext y; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply]
  have hf : HasFDerivAt (PeriodicPDE.lift fun y : PeriodicPDE.Torus3 ↦ B (y j))
      ((ContinuousLinearMap.toSpanSingleton ℝ (b (x j))).comp
        (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ)) x₀ := by
    rw [hlift]
    have hcomp := (hd (x₀ j)).hasFDerivAt.comp x₀ (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt
    have hxj : (x₀ j : AddCircle (2 * Real.pi)) = x j := by
      simp [x₀]
    simpa [hxj] using hcomp
  rw [PeriodicPDE.pDeriv_apply, hf.fderiv]
  change (EuclideanSpace.single i (1 : ℝ) j) * b (x j) = if i = j then b (x j) else 0
  fin_cases i <;> fin_cases j <;> simp

private lemma isSpaceTimeSmooth_circleSinN (m : ℕ) (j : Fin 3) :
    IsSpaceTimeSmooth (fun (x : PeriodicPDE.Torus3) (_ : ℝ) ↦ circleSinN m (x j)) := by
  rw [isSpaceTimeSmooth_iff]
  have heq : (fun q : Vec3 × ℝ ↦ circleSinN m (PeriodicPDE.toTorus 3 q.1 j)) =
      fun q ↦ Real.sin ((m : ℝ) * (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) q.1) := by
    ext q; simp [PeriodicPDE.toTorus_apply, circleSinN_coe]
  rw [heq]
  exact (Real.contDiff_sin.comp
    (contDiff_const.mul ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst))
    ).contDiffOn

private lemma isSpaceTimeSmooth_circleCosN (m : ℕ) (j : Fin 3) :
    IsSpaceTimeSmooth (fun (x : PeriodicPDE.Torus3) (_ : ℝ) ↦ circleCosN m (x j)) := by
  rw [isSpaceTimeSmooth_iff]
  have heq : (fun q : Vec3 × ℝ ↦ circleCosN m (PeriodicPDE.toTorus 3 q.1 j)) =
      fun q ↦ Real.cos ((m : ℝ) * (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) q.1) := by
    ext q; simp [PeriodicPDE.toTorus_apply, circleCosN_coe]
  rw [heq]
  exact (Real.contDiff_cos.comp
    (contDiff_const.mul ((EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst))
    ).contDiffOn

private def initV3 (N : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![t * (N : ℝ) * circleSinN (N ^ 2) (x 1), 0, 0]

private def initP3 (N : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  -(1 - t) * circleCosN (N ^ 2) (x 2) / (N : ℝ)

private def initTheta3 (N : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  (1 - t) * (N : ℝ) * circleSinN (N ^ 2) (x 2)

private def initR3 (N : ℕ) (x : PeriodicPDE.Torus3) (_ : ℝ) : Mat3 :=
  !![0, -circleCosN (N ^ 2) (x 1) / (N : ℝ), 0;
     -circleCosN (N ^ 2) (x 1) / (N : ℝ), 0, 0;
     0, 0, 0]

private def initF3 (N : ℕ) (x : PeriodicPDE.Torus3) (_ : ℝ) : Vec3 :=
  WithLp.toLp 2 ![0, 0, circleCosN (N ^ 2) (x 2) / (N : ℝ)]

private lemma isBoussinesqReynolds_init3 {N : ℕ} (hN : 1 ≤ N) :
    IsBoussinesqReynolds (fun _ _ ↦ 0) (initV3 N) (initP3 N) (initTheta3 N) (initR3 N)
      (initF3 N) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have ht_sm : IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦ t) := by
    rw [isSpaceTimeSmooth_iff]; exact contDiff_snd.contDiffOn
  have h1mt_sm : IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦ 1 - t) :=
    (IsSpaceTimeSmooth.const 1).sub ht_sm
  have hsin1 := isSpaceTimeSmooth_circleSinN (N ^ 2) 1
  have hcos1 := isSpaceTimeSmooth_circleCosN (N ^ 2) 1
  have hsin2 := isSpaceTimeSmooth_circleSinN (N ^ 2) 2
  have hcos2 := isSpaceTimeSmooth_circleCosN (N ^ 2) 2
  have hv_sm : IsSpaceTimeSmooth (initV3 N) := by
    have hcomp : IsSpaceTimeSmooth (fun x t ↦ t * (N : ℝ) * circleSinN (N ^ 2) (x 1)) :=
      (ht_sm.mul (IsSpaceTimeSmooth.const (N : ℝ))).mul hsin1
    have heq : initV3 N = fun x t ↦
        (t * (N : ℝ) * circleSinN (N ^ 2) (x 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext x t i; fin_cases i <;> simp [initV3]
    rw [heq]
    exact hcomp.smul (IsSpaceTimeSmooth.const _)
  have hp_sm : IsSpaceTimeSmooth (initP3 N) := by
    have heq : initP3 N =
      fun x t ↦ (-(1 : ℝ) / (N : ℝ)) * ((1 - t) * circleCosN (N ^ 2) (x 2)) := by
      ext x t; simp only [initP3]; ring
    rw [heq]
    exact (IsSpaceTimeSmooth.const _).mul (h1mt_sm.mul hcos2)
  have hθ_sm : IsSpaceTimeSmooth (initTheta3 N) :=
    (h1mt_sm.mul (IsSpaceTimeSmooth.const (N : ℝ))).mul hsin2
  have hR_sm : IsSpaceTimeSmooth (initR3 N) := by
    let E01 : Mat3 := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    have heq : initR3 N = fun x t ↦ (-(1 : ℝ) / (N : ℝ) * circleCosN (N ^ 2) (x 1)) • E01 := by
      ext x t i j; fin_cases i <;> fin_cases j <;> simp [initR3, E01] <;> ring
    rw [heq]
    exact ((IsSpaceTimeSmooth.const _).mul hcos1).smul (IsSpaceTimeSmooth.const E01)
  have hf_sm : IsSpaceTimeSmooth (initF3 N) := by
    have heq : initF3 N = fun x t ↦ ((1 : ℝ) / (N : ℝ) * circleCosN (N ^ 2) (x 2)) • e3 := by
      ext x t i; fin_cases i <;> simp [initF3]; ring
    rw [heq]
    exact ((IsSpaceTimeSmooth.const _).mul hcos2).smul (IsSpaceTimeSmooth.const e3)
  have hd_cos : ∀ (c : ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ c * circleCosN (N ^ 2) (r : AddCircle (2 * Real.pi)))
        (-c * (N ^ 2 : ℕ) * circleSinN (N ^ 2) (s : AddCircle (2 * Real.pi))) s := fun c s ↦ by
    have heq : (fun r : ℝ ↦ c * circleCosN (N ^ 2) (r : AddCircle (2 * Real.pi))) =
        fun r ↦ c * Real.cos ((N ^ 2 : ℕ) * r) := by ext r; rw [circleCosN_coe]
    rw [heq, circleSinN_coe]
    have h1 := ((Real.hasDerivAt_cos ((N ^ 2 : ℕ) * s)).comp s
      ((hasDerivAt_id s).const_mul ((N ^ 2 : ℕ) : ℝ))).const_mul c
    simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h1
  have hd_sin : ∀ (c : ℝ) (s : ℝ),
      HasDerivAt (fun r : ℝ ↦ c * circleSinN (N ^ 2) (r : AddCircle (2 * Real.pi)))
        (c * (N ^ 2 : ℕ) * circleCosN (N ^ 2) (s : AddCircle (2 * Real.pi))) s := fun c s ↦ by
    have heq : (fun r : ℝ ↦ c * circleSinN (N ^ 2) (r : AddCircle (2 * Real.pi))) =
        fun r ↦ c * Real.sin ((N ^ 2 : ℕ) * r) := by ext r; rw [circleSinN_coe]
    rw [heq, circleCosN_coe]
    have h1 := ((Real.hasDerivAt_sin ((N ^ 2 : ℕ) * s)).comp s
      ((hasDerivAt_id s).const_mul ((N ^ 2 : ℕ) : ℝ))).const_mul c
    simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using h1
  have hpDeriv_indep0 : ∀ {g : PeriodicPDE.Torus3 → ℝ},
      (∀ x y : PeriodicPDE.Torus3, x 1 = y 1 → x 2 = y 2 → g x = g y) →
      ∀ x : PeriodicPDE.Torus3, PeriodicPDE.pDeriv 0 g x = 0 := by
    intro g hg x
    have hconst : ∀ s : ℝ, PeriodicPDE.lift g (PeriodicPDE.torusRepr x +
        s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = g x := fun s ↦ by
      rw [PeriodicPDE.lift_apply]
      refine hg _ x ?_ ?_
      · simp [PeriodicPDE.toTorus_apply]
      · simp [PeriodicPDE.toTorus_apply]
    rw [PeriodicPDE.pDeriv_apply]
    have hline : HasDerivAt (fun s : ℝ ↦ PeriodicPDE.lift g (PeriodicPDE.torusRepr x +
        s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 0 := by
      have : (fun s : ℝ ↦ PeriodicPDE.lift g (PeriodicPDE.torusRepr x +
          s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = fun _ ↦ g x := funext hconst
      rw [this]; exact hasDerivAt_const 0 (g x)
    by_cases hdiff : DifferentiableAt ℝ (PeriodicPDE.lift g) (PeriodicPDE.torusRepr x)
    · have hchain : HasDerivAt (fun s : ℝ ↦ PeriodicPDE.lift g (PeriodicPDE.torusRepr x +
          s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          (fderiv ℝ (PeriodicPDE.lift g) (PeriodicPDE.torusRepr x)
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
        have hl : HasDerivAt (fun s : ℝ ↦ PeriodicPDE.torusRepr x +
            s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
          have h1 := (hasDerivAt_const (0 : ℝ) (PeriodicPDE.torusRepr x)).add
            ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          convert h1 using 1
          · ext s i; simp
          · simp
        have hdiff' : HasFDerivAt (PeriodicPDE.lift g)
            (fderiv ℝ (PeriodicPDE.lift g) (PeriodicPDE.torusRepr x))
            (PeriodicPDE.torusRepr x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
          simpa using hdiff.hasFDerivAt
        exact hdiff'.comp_hasDerivAt 0 hl
      exact hchain.unique hline
    · simp [fderiv_zero_of_not_differentiableAt hdiff]
  rw [isBoussinesqReynolds_iff]
  refine ⟨hv_sm, hp_sm, hθ_sm, hR_sm, hf_sm, fun x t _ ↦ ⟨?_, ?_⟩, fun x t ht ↦ ?_,
    fun x t _ ↦ ?_, fun x t ht ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [initR3]
  · simp [Matrix.trace, Fin.sum_univ_three, initR3]
  · have hdt : timeDeriv (initV3 N) x t =
        WithLp.toLp 2 ![(N : ℝ) * circleSinN (N ^ 2) (x 1), 0, 0] := by
      rw [timeDeriv_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ initV3 N x s)
          (WithLp.toLp 2 ![(N : ℝ) * circleSinN (N ^ 2) (x 1), 0, 0]) t := by
        have heq : (fun s : ℝ ↦ initV3 N x s) = fun s ↦
            (s * ((N : ℝ) * circleSinN (N ^ 2) (x 1))) •
              EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
          ext s i; fin_cases i <;> simp [initV3, mul_assoc]
        rw [heq]
        have h1 := (((hasDerivAt_id t).mul_const ((N : ℝ) * circleSinN (N ^ 2) (x 1))).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
        convert h1 using 1
        · ext s; simp
        · refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp
      exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
    have hdiv_vv : PeriodicPDE.pMatDiv (fun y ↦ outerProd (initV3 N y t) (initV3 N y t)) x = 0 := by
      ext i
      rw [PeriodicPDE.pMatDiv_apply, Fin.sum_univ_three, PiLp.zero_apply]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have h00 : PeriodicPDE.pDeriv 0
            (fun y ↦ outerProd (initV3 N y t) (initV3 N y t) 0 0) x = 0 :=
          hpDeriv_indep0 (fun a b h1 _ ↦ by simp [outerProd_apply, initV3, h1]) x
        have h01 : (fun y ↦ outerProd (initV3 N y t) (initV3 N y t) 0 1) = fun _ ↦ 0 := by
          ext y; simp [outerProd_apply, initV3]
        have h02 : (fun y ↦ outerProd (initV3 N y t) (initV3 N y t) 0 2) = fun _ ↦ 0 := by
          ext y; simp [outerProd_apply, initV3]
        rw [h00, h01, h02, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const]; simp
      · have h1j : ∀ j : Fin 3, (fun y ↦ outerProd (initV3 N y t) (initV3 N y t) 1 j) =
            fun _ ↦ 0 := fun j ↦ by ext y; simp [outerProd_apply, initV3]
        rw [h1j 0, h1j 1, h1j 2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const,
          PeriodicPDE.pDeriv_const]; simp
      · have h2j : ∀ j : Fin 3, (fun y ↦ outerProd (initV3 N y t) (initV3 N y t) 2 j) =
            fun _ ↦ 0 := fun j ↦ by ext y; simp [outerProd_apply, initV3]
        rw [h2j 0, h2j 1, h2j 2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const,
          PeriodicPDE.pDeriv_const]; simp
    have hgrad_p : PeriodicPDE.pGrad (fun y ↦ initP3 N y t) x = initTheta3 N x t • e3 := by
      ext i
      rw [PeriodicPDE.pGrad_apply]
      have hrew : (fun y ↦ initP3 N y t) =
          fun y ↦ (-(1 - t) / (N : ℝ)) * circleCosN (N ^ 2) (y 2) := by
        ext y; simp only [initP3]; ring
      rw [hrew, pDeriv_coord_fun 2
        (B := fun z ↦ (-(1 - t) / (N : ℝ)) * circleCosN (N ^ 2) z)
        (b := fun z ↦ -(-(1 - t) / (N : ℝ)) * (N ^ 2 : ℕ) * circleSinN (N ^ 2) z)
        (hd_cos (-(1 - t) / (N : ℝ))) i x]
      fin_cases i
      · simp
      · simp
      · simp only [Fin.reduceFinMk, ↓reduceIte, initTheta3, PiLp.smul_apply, e3_apply_two,
          smul_eq_mul, mul_one]
        push_cast; field_simp [hN_ne]
    have hdiv_R : PeriodicPDE.pMatDiv (fun y ↦ initR3 N y t) x =
        WithLp.toLp 2 ![(N : ℝ) * circleSinN (N ^ 2) (x 1), 0, 0] := by
      ext i
      rw [PeriodicPDE.pMatDiv_apply, Fin.sum_univ_three]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have h00 : (fun y ↦ initR3 N y t 0 0) = fun _ ↦ 0 := by ext y; simp [initR3]
        have h02 : (fun y ↦ initR3 N y t 0 2) = fun _ ↦ 0 := by ext y; simp [initR3]
        have h01 : (fun y ↦ initR3 N y t 0 1) =
            fun y ↦ (-(1 : ℝ) / (N : ℝ)) * circleCosN (N ^ 2) (y 1) := by
          ext y; simp only [initR3, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]; ring
        rw [h00, h01, h02, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const,
          pDeriv_coord_fun 1
            (B := fun z ↦ (-(1 : ℝ) / (N : ℝ)) * circleCosN (N ^ 2) z)
            (b := fun z ↦ -(-(1 : ℝ) / (N : ℝ)) * (N ^ 2 : ℕ) * circleSinN (N ^ 2) z)
            (hd_cos (-(1 : ℝ) / (N : ℝ))) 1 x]
        simp only [Pi.zero_apply, zero_add, add_zero, ↓reduceIte, Matrix.cons_val_zero]
        push_cast; field_simp [hN_ne]
      · have h11 : (fun y ↦ initR3 N y t 1 1) = fun _ ↦ 0 := by ext y; simp [initR3]
        have h12 : (fun y ↦ initR3 N y t 1 2) = fun _ ↦ 0 := by ext y; simp [initR3]
        have h10 : PeriodicPDE.pDeriv 0 (fun y ↦ initR3 N y t 1 0) x = 0 :=
          hpDeriv_indep0 (fun a b h1 _ ↦ by simp [initR3, h1]) x
        rw [h10, h11, h12, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const]; simp
      · have h2j : ∀ j : Fin 3, (fun y ↦ initR3 N y t 2 j) = fun _ ↦ 0 := fun j ↦ by
          fin_cases j <;> (ext y; simp [initR3])
        rw [h2j 0, h2j 1, h2j 2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const,
          PeriodicPDE.pDeriv_const]; simp
    rw [hdt, hdiv_vv, hgrad_p, hdiv_R]; abel
  · rw [PeriodicPDE.pDiv_apply, Fin.sum_univ_three]
    have h0 : PeriodicPDE.pDeriv 0 (fun y ↦ initV3 N y t 0) x = 0 :=
      hpDeriv_indep0 (fun a b h1 _ ↦ by simp [initV3, h1]) x
    have h1 : (fun y ↦ initV3 N y t 1) = fun _ ↦ 0 := by ext y; simp [initV3]
    have h2 : (fun y ↦ initV3 N y t 2) = fun _ ↦ 0 := by ext y; simp [initV3]
    rw [h0, h1, h2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const]; simp
  · have hdt : timeDeriv (initTheta3 N) x t = -(N : ℝ) * circleSinN (N ^ 2) (x 2) := by
      rw [timeDeriv_apply]
      have hd : HasDerivAt (fun s : ℝ ↦ initTheta3 N x s)
          (-(N : ℝ) * circleSinN (N ^ 2) (x 2)) t := by
        have heq : (fun s : ℝ ↦ initTheta3 N x s) =
            fun s ↦ (1 - s) * ((N : ℝ) * circleSinN (N ^ 2) (x 2)) := by
          ext s; simp only [initTheta3]; ring
        rw [heq]
        have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
          ((N : ℝ) * circleSinN (N ^ 2) (x 2)))
        simpa using h1
      exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)
    have hdiv_θv : PeriodicPDE.pDiv (fun y ↦ initTheta3 N y t • initV3 N y t) x = 0 := by
      rw [PeriodicPDE.pDiv_apply, Fin.sum_univ_three]
      have h0 : PeriodicPDE.pDeriv 0 (fun y ↦ (initTheta3 N y t • initV3 N y t) 0) x = 0 :=
        hpDeriv_indep0 (fun a b h1 h2 ↦ by simp [initTheta3, initV3, h1, h2]) x
      have h1 : (fun y ↦ (initTheta3 N y t • initV3 N y t) 1) = fun _ ↦ 0 := by
        ext y; simp [initV3]
      have h2 : (fun y ↦ (initTheta3 N y t • initV3 N y t) 2) = fun _ ↦ 0 := by
        ext y; simp [initV3]
      rw [h0, h1, h2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const]; simp
    have hdiv_f : PeriodicPDE.pDiv (fun y ↦ initF3 N y t) x =
        -(N : ℝ) * circleSinN (N ^ 2) (x 2) := by
      rw [PeriodicPDE.pDiv_apply, Fin.sum_univ_three]
      have h0 : (fun y ↦ initF3 N y t 0) = fun _ ↦ 0 := by ext y; simp [initF3]
      have h1 : (fun y ↦ initF3 N y t 1) = fun _ ↦ 0 := by ext y; simp [initF3]
      have h2 : (fun y ↦ initF3 N y t 2) =
          fun y ↦ ((1 : ℝ) / (N : ℝ)) * circleCosN (N ^ 2) (y 2) := by
        ext y; simp only [initF3, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]; ring
      rw [h0, h1, h2, PeriodicPDE.pDeriv_const, PeriodicPDE.pDeriv_const,
        pDeriv_coord_fun 2
          (B := fun z ↦ ((1 : ℝ) / (N : ℝ)) * circleCosN (N ^ 2) z)
          (b := fun z ↦ -((1 : ℝ) / (N : ℝ)) * (N ^ 2 : ℕ) * circleSinN (N ^ 2) z)
          (hd_cos ((1 : ℝ) / (N : ℝ))) 2 x]
      simp only [Pi.zero_apply, zero_add, ↓reduceIte]
      push_cast; field_simp [hN_ne]
    rw [hdt, hdiv_θv, hdiv_f, add_zero, zero_add]

private lemma stSupNorm_initR3_le {N : ℕ} (hN : 1 ≤ N) :
    stSupNorm (initR3 N) ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  refine (stSupNorm_le_iff (isBoussinesqReynolds_init3 hN).smooth_R.continuous_uncurry).mpr
    fun x t _ ↦ ?_
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [initR3] <;> norm_num
  · rw [← one_div]; exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hN_pos.le
  · rw [← one_div]; exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hN_pos.le

private lemma stSupNorm_initF3_le {N : ℕ} (hN : 1 ≤ N) :
    stSupNorm (initF3 N) ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  refine (stSupNorm_le_iff (isBoussinesqReynolds_init3 hN).smooth_f.continuous_uncurry).mpr
    fun x t _ ↦ ?_
  have hnorm : ‖initF3 N x t‖ = |circleCosN (N ^ 2) (x 2) / (N : ℝ)| := by
    rw [EuclideanSpace.norm_eq]
    simp [initF3, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
  rw [hnorm, abs_div, abs_of_pos hN_pos]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hN_pos.le

private lemma integral_initTheta3_sq {N : ℕ} (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2 =
      (4 * Real.pi ^ 3 / 3) * (N : ℝ) ^ 2 := by
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp hN)
  have hinner : ∀ t : ℝ, ∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2 =
      (1 - t) ^ 2 * (N : ℝ) ^ 2 * (4 * Real.pi ^ 3) := fun t ↦ by
    have hpt : (fun x : PeriodicPDE.Torus3 ↦ |initTheta3 N x t| ^ 2) =
        fun x ↦ ((1 - t) ^ 2 * (N : ℝ) ^ 2) * (circleSinN (N ^ 2) (x 2)) ^ 2 := by
      ext x; simp only [initTheta3, sq_abs]; ring
    rw [hpt, integral_const_mul,
      integral_torus3_of_coord2 (fun s ↦ (circleSinN (N ^ 2) s) ^ 2),
      integral_circleSinN_sq hN2]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have ht : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - t) ^ 2) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -((1 : ℝ) - s) ^ 3 / 3)
          (-(3 * ((1 : ℝ) - t) ^ (3 - 1) * (0 - 1)) / 3) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3).neg.div_const 3
      convert h1 using 1; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _)]
    norm_num
  rw [ht]; ring

private structure IterState2 (h : PeriodicPDE.Torus3 → ℝ → ℝ) (η δ₀ : ℝ) (n : ℕ) where
  v : PeriodicPDE.Torus3 → ℝ → Vec3
  p : PeriodicPDE.Torus3 → ℝ → ℝ
  θ : PeriodicPDE.Torus3 → ℝ → ℝ
  R : PeriodicPDE.Torus3 → ℝ → Mat3
  f : PeriodicPDE.Torus3 → ℝ → Vec3
  hBR : IsBoussinesqReynolds h v p θ R f
  hR : stSupNorm R ≤ η * (δ₀ / (2 : ℝ) ^ n)
  hf : stSupNorm f ≤ η * (δ₀ / (2 : ℝ) ^ n)

/-- Theorem 1.3: for every `M > 0` and every `λ > 0`, there exists a
continuous periodic weak solution `(v, p, θ)` of the 3D Boussinesq equations (`h = 0`) with
small initial velocity `‖v(·, 0)‖₀ ≤ 4M`, large thermal energy `∫₀¹ ∫_{T³} |θ|² ≥ λ²`, and
velocity oscillation `sup_{x ∈ T³} ‖v(x, t)‖ ≥ λ` and `inf_{x ∈ T³} ‖v(x, t)‖ ≤ 4M` for all
`t ∈ [1/2, 1]`. -/
theorem theorem_1_3 {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
      IsWeakBoussinesqSolution (fun _ _ ↦ 0) v p θ ∧
      PeriodicPDE.supNorm (fun x ↦ evalST v x 0) ≤ 4 * M ∧
      lam ^ 2 ≤ ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, |evalST θ x t| ^ 2 ∧
      ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
        lam ≤ sSup (Set.range fun x : PeriodicPDE.Torus3 ↦ ‖evalST v x t‖) ∧
        sInf (Set.range fun x : PeriodicPDE.Torus3 ↦ ‖evalST v x t‖) ≤ 4 * M := by
  obtain ⟨η, Mabs, hη, hMabs, hprop⟩ := proposition_2_2
  set δ₀ : ℝ := min 1 ((M / Mabs) ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hM hMabs))
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hMsqrt : Mabs * Real.sqrt δ₀ ≤ M := by
    have h1 : Real.sqrt δ₀ ≤ M / Mabs := by
      calc Real.sqrt δ₀ ≤ Real.sqrt ((M / Mabs) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = M / Mabs := Real.sqrt_sq (div_pos hM hMabs).le
    calc Mabs * Real.sqrt δ₀ ≤ Mabs * (M / Mabs) := mul_le_mul_of_nonneg_left h1 hMabs.le
      _ = M := mul_div_cancel₀ M hMabs.ne'
  set B1 : ℝ := (η * δ₀)⁻¹
  set B2 : ℝ := 2 * (lam + 4 * M)
  set B3 : ℝ := Real.sqrt ((lam ^ 2 + (2 * Real.pi) ^ 3 * (4 * M) ^ 2) / (2 * Real.pi ^ 3 / 3))
  let N : ℕ := max 1 (max ⌈B1⌉₊ (max ⌈B2⌉₊ ⌈B3⌉₊))
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN1)
  have hN_B1 : B1 ≤ (N : ℝ) :=
    (Nat.le_ceil B1).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hN_B2 : B2 ≤ (N : ℝ) :=
    (Nat.le_ceil B2).trans (Nat.cast_le.mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
  have hN_B3 : B3 ≤ (N : ℝ) :=
    (Nat.le_ceil B3).trans (Nat.cast_le.mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
  have h1N_le : 1 / (N : ℝ) ≤ η * δ₀ := by
    rw [one_div]
    exact (inv_le_comm₀ (mul_pos hη hδ₀_pos) hN_pos).mp hN_B1
  have hstep : ∀ (n : ℕ) (s : IterState2 (fun _ _ ↦ 0) η δ₀ n),
      ∃ s' : IterState2 (fun _ _ ↦ 0) η δ₀ (n + 1),
        stSupNorm (fun x t ↦ s'.v x t - s.v x t) ≤ Mabs * Real.sqrt (δ₀ / (2 : ℝ) ^ n) ∧
        stSupNorm (fun x t ↦ s'.θ x t - s.θ x t) ≤ Mabs * Real.sqrt (δ₀ / (2 : ℝ) ^ n) ∧
        stSupNorm (fun x t ↦ s'.p x t - s.p x t) ≤ Mabs * Real.sqrt (δ₀ / (2 : ℝ) ^ n) := by
    intro n s
    have hδn0 : 0 < δ₀ / (2 : ℝ) ^ n := by positivity
    have hδn1 : δ₀ / (2 : ℝ) ^ n ≤ 1 :=
      div_le_one_of_le₀ (hδ₀_le1.trans (one_le_pow₀ (by norm_num))) (by positivity)
    obtain ⟨v', p', θ', R', f', hBR', hR', hf', hv', hθ', hp'⟩ :=
      hprop (fun _ _ ↦ 0) (δ₀ / (2 : ℝ) ^ n) hδn0 hδn1 s.v s.p s.θ s.R s.f s.hBR s.hR s.hf
    have hpow : η * (δ₀ / (2 : ℝ) ^ (n + 1)) = η * (δ₀ / (2 : ℝ) ^ n) / 2 := by
      rw [pow_succ]; ring
    refine ⟨⟨v', p', θ', R', f', hBR', by rw [hpow]; exact hR', by rw [hpow]; exact hf'⟩,
      hv', hθ', hp'⟩
  let s₀ : IterState2 (fun _ _ ↦ 0) η δ₀ 0 := {
    v := initV3 N, p := initP3 N, θ := initTheta3 N, R := initR3 N, f := initF3 N,
    hBR := isBoussinesqReynolds_init3 hN1,
    hR := by simpa using (stSupNorm_initR3_le hN1).trans h1N_le,
    hf := by simpa using (stSupNorm_initF3_le hN1).trans h1N_le
  }
  let seq : (n : ℕ) → IterState2 (fun _ _ ↦ 0) η δ₀ n := Nat.rec s₀ fun n s ↦ (hstep n s).choose
  have hseq_step : ∀ n : ℕ,
      stSupNorm (fun x t ↦ (seq (n + 1)).v x t - (seq n).v x t) ≤
        Mabs * Real.sqrt (δ₀ / (2 : ℝ) ^ n) ∧
      stSupNorm (fun x t ↦ (seq (n + 1)).θ x t - (seq n).θ x t) ≤
        Mabs * Real.sqrt (δ₀ / (2 : ℝ) ^ n) ∧
      stSupNorm (fun x t ↦ (seq (n + 1)).p x t - (seq n).p x t) ≤
        Mabs * Real.sqrt (δ₀ / (2 : ℝ) ^ n) :=
    fun n ↦ (hstep n (seq n)).choose_spec
  obtain ⟨v, p, θ, hweak, hv_dist, hθ_dist, _⟩ :=
    limit_of_boussinesq_seq continuous_const hδ₀_pos hη hMabs
      (fun n ↦ (seq n).hBR) (fun n ↦ (seq n).hR) (fun n ↦ (seq n).hf)
      (fun n ↦ (hseq_step n).1) (fun n ↦ (hseq_step n).2.1) (fun n ↦ (hseq_step n).2.2)
  have hv_4M : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖evalST v x t - initV3 N x t‖ ≤ 4 * M :=
    fun x t ht ↦ by
      have h1 : ‖evalST v x t - initV3 N x t‖ ≤ ‖v - (seq 0).hBR.smooth_v.toContinuousMap‖ := by
        simpa [evalST_of_mem _ _ ht, s₀, seq] using
          ContinuousMap.norm_coe_le_norm (v - (seq 0).hBR.smooth_v.toContinuousMap) (x, ⟨t, ht⟩)
      linarith [hv_dist, hMsqrt]
  have hθ_4M : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, |evalST θ x t - initTheta3 N x t| ≤ 4 * M :=
    fun x t ht ↦ by
      have h1 : |evalST θ x t - initTheta3 N x t| ≤
          ‖θ - (seq 0).hBR.smooth_θ.toContinuousMap‖ := by
        simpa [evalST_of_mem _ _ ht, Real.norm_eq_abs, s₀, seq] using
          ContinuousMap.norm_coe_le_norm (θ - (seq 0).hBR.smooth_θ.toContinuousMap) (x, ⟨t, ht⟩)
      linarith [hθ_dist, hMsqrt]
  refine ⟨v, p, θ, hweak, ?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hvc0 : Continuous (fun x : PeriodicPDE.Torus3 ↦ evalST v x 0) :=
      (continuous_evalST v).comp (continuous_id.prodMk continuous_const)
    refine (PeriodicPDE.supNorm_le_iff hvc0).mpr fun x ↦ ?_
    have hv0 : initV3 N x 0 = 0 := by ext i; fin_cases i <;> simp [initV3]
    simpa [hv0] using hv_4M x 0 ⟨le_rfl, zero_le_one⟩
  · have hθ_int_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2) / 2 -
          (2 * Real.pi) ^ 3 * (4 * M) ^ 2 ≤
          ∫ x : PeriodicPDE.Torus3, |evalST θ x t| ^ 2 := by
      intro t ht
      have hint1 : Integrable (fun x : PeriodicPDE.Torus3 ↦ |evalST θ x t| ^ 2) :=
        (((continuous_evalST θ).comp (continuous_id.prodMk continuous_const)).abs.pow
          2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint0 : Integrable (fun x : PeriodicPDE.Torus3 ↦ |initTheta3 N x t| ^ 2 / 2) :=
        ((((isBoussinesqReynolds_init3 hN1).smooth_θ.isPeriodicSmooth ht).continuous.abs.pow
          2).div_const 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub : ∫ x : PeriodicPDE.Torus3, (|initTheta3 N x t| ^ 2 / 2 - (4 * M) ^ 2) ≤
          ∫ x : PeriodicPDE.Torus3, |evalST θ x t| ^ 2 := by
        refine integral_mono (hint0.sub (integrable_const _)) hint1 fun x ↦ ?_
        have hd := hθ_4M x t ht
        have hsq : (evalST θ x t - initTheta3 N x t) ^ 2 ≤ (4 * M) ^ 2 := by
          rw [← sq_abs (evalST θ x t - initTheta3 N x t)]
          exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        have htri : |initTheta3 N x t| ^ 2 ≤
            2 * |evalST θ x t| ^ 2 + 2 * (evalST θ x t - initTheta3 N x t) ^ 2 := by
          simp only [sq_abs]
          nlinarith [sq_nonneg (2 * evalST θ x t - initTheta3 N x t)]
        linarith
      rw [integral_sub hint0 (integrable_const _), integral_div, integral_const, smul_eq_mul,
        PeriodicPDE.volume_torus_real 3] at hsub
      exact hsub
    have hcont_lhs : ContinuousOn
        (fun t : ℝ ↦ (∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2) / 2 -
          (2 * Real.pi) ^ 3 * (4 * M) ^ 2) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun t : ℝ ↦ ∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2)
          (Set.Icc 0 1) := by
        have heq : (fun t : ℝ ↦ ∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2) =
            fun t ↦ (2 * Real.pi) ^ 3 *
              PeriodicPDE.torusAvg (fun x ↦ |initTheta3 N x t| ^ 2) := by
          ext t
          have hvol : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 Real.two_pi_pos.ne'
          rw [PeriodicPDE.torusAvg_def, smul_eq_mul]; field_simp [hvol]
        rw [heq]
        have hsq : (fun x t ↦ |initTheta3 N x t| ^ 2) =
            fun x t ↦ initTheta3 N x t * initTheta3 N x t := by
          ext x t; rw [sq_abs, sq]
        have hsm_sq : IsSpaceTimeSmooth (fun x t ↦ |initTheta3 N x t| ^ 2) := by
          rw [hsq]
          exact (isBoussinesqReynolds_init3 hN1).smooth_θ.mul
            (isBoussinesqReynolds_init3 hN1).smooth_θ
        exact continuousOn_const.mul
          ((isSpaceTimeSmooth_torusAvg hsm_sq).contDiffOn_time 0).continuousOn
      exact (h1.div_const 2).sub continuousOn_const
    have hcont_rhs : ContinuousOn
        (fun t : ℝ ↦ ∫ x : PeriodicPDE.Torus3, |evalST θ x t| ^ 2) (Set.Icc 0 1) := by
      have hg_ucont : UniformContinuous (fun q : SpaceTime ↦ |θ q| ^ 2) :=
        CompactSpace.uniformContinuous_of_continuous (θ.continuous.abs.pow 2)
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε hε
      have hvol_pos : (0 : ℝ) < (2 * Real.pi) ^ 3 + 1 := by
        have := Real.pi_pos; positivity
      set ε' : ℝ := ε / ((2 * Real.pi) ^ 3 + 1)
      have hε' : 0 < ε' := div_pos hε hvol_pos
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp hg_ucont ε' hε'
      refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
      have hslice_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Integrable (fun x : PeriodicPDE.Torus3 ↦ |evalST θ x s| ^ 2) := fun s _ ↦
        (((continuous_evalST θ).comp (continuous_id.prodMk continuous_const)).abs.pow
          2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Real.dist_eq, ← integral_sub (hslice_int t ht) (hslice_int t₀ ht₀)]
      have hpt : ∀ x : PeriodicPDE.Torus3,
          ‖|evalST θ x t| ^ 2 - |evalST θ x t₀| ^ 2‖ ≤ ε' := fun x ↦ by
        have hd_st : dist (x, (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)) (x, ⟨t₀, ht₀⟩) < δ := by
          simpa [Prod.dist_eq, Subtype.dist_eq] using hdist
        have h1 := hδ_spec hd_st
        rw [Real.dist_eq] at h1
        simpa [evalST_of_mem _ _ ht, evalST_of_mem _ _ ht₀, Real.norm_eq_abs] using h1.le
      have hdiff_int : Integrable
          (fun x : PeriodicPDE.Torus3 ↦ ‖|evalST θ x t| ^ 2 - |evalST θ x t₀| ^ 2‖)
          (volume : Measure PeriodicPDE.Torus3) :=
        ((hslice_int t ht).sub (hslice_int t₀ ht₀)).norm
      calc ‖∫ x : PeriodicPDE.Torus3, (|evalST θ x t| ^ 2 - |evalST θ x t₀| ^ 2)‖
          ≤ ∫ x : PeriodicPDE.Torus3, ‖|evalST θ x t| ^ 2 - |evalST θ x t₀| ^ 2‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : PeriodicPDE.Torus3, ε' :=
            integral_mono hdiff_int
              (integrable_const (μ := (volume : Measure PeriodicPDE.Torus3)) ε') hpt
        _ = ε' * (2 * Real.pi) ^ 3 := by
            rw [integral_const (μ := (volume : Measure PeriodicPDE.Torus3)),
              smul_eq_mul, PeriodicPDE.volume_torus_real 3, mul_comm]
        _ < ε' * ((2 * Real.pi) ^ 3 + 1) := mul_lt_mul_of_pos_left (by linarith) hε'
        _ = ε := div_mul_cancel₀ ε hvol_pos.ne'
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hθ_int_eq
    have hlhs_eval : ∫ t in (0 : ℝ)..1,
        ((∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2) / 2 -
          (2 * Real.pi) ^ 3 * (4 * M) ^ 2) =
        (2 * Real.pi ^ 3 / 3) * (N : ℝ) ^ 2 - (2 * Real.pi) ^ 3 * (4 * M) ^ 2 := by
      have hint_a : IntervalIntegrable
          (fun t : ℝ ↦ (∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2) / 2) volume 0 1 := by
        have hsub : ContinuousOn
            (fun t : ℝ ↦ (∫ x : PeriodicPDE.Torus3, |initTheta3 N x t| ^ 2) / 2) (Set.Icc 0 1) := by
          convert hcont_lhs.add (continuousOn_const (c := (2 * Real.pi) ^ 3 * (4 * M) ^ 2)) using 1
          ext t; simp only [Pi.add_apply]; ring
        exact hsub.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      rw [intervalIntegral.integral_sub hint_a (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_div, integral_initTheta3_sq hN1,
        intervalIntegral.integral_const]
      simp; ring
    rw [hlhs_eval] at hmono
    have hB3_sq : (lam ^ 2 + (2 * Real.pi) ^ 3 * (4 * M) ^ 2) / (2 * Real.pi ^ 3 / 3) ≤
        (N : ℝ) ^ 2 := by
      have hnn : 0 ≤ (lam ^ 2 + (2 * Real.pi) ^ 3 * (4 * M) ^ 2) / (2 * Real.pi ^ 3 / 3) := by
        have := Real.pi_pos; positivity
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hN_B3 2
    have hden_pos : 0 < 2 * Real.pi ^ 3 / 3 := by have := Real.pi_pos; positivity
    have hN_ineq : lam ^ 2 ≤ (2 * Real.pi ^ 3 / 3) * (N : ℝ) ^ 2 -
        (2 * Real.pi) ^ 3 * (4 * M) ^ 2 := by
      have hmul := (div_le_iff₀ hden_pos).mp hB3_sq
      linarith
    exact hN_ineq.trans hmono
  · have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    let x₁ : PeriodicPDE.Torus3 :=
      PeriodicPDE.toTorus 3 (WithLp.toLp 2 ![0, Real.pi / (2 * (N ^ 2 : ℕ)), 0])
    have hsin1 : circleSinN (N ^ 2) (x₁ 1) = 1 := by
      have hN2_ne : ((N ^ 2 : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero 2 (Nat.one_le_iff_ne_zero.mp hN1))
      simp only [x₁, PeriodicPDE.toTorus_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, circleSinN_coe]
      rw [show ((N ^ 2 : ℕ) : ℝ) * (Real.pi / (2 * ((N ^ 2 : ℕ) : ℝ))) = Real.pi / 2 by
        field_simp [hN2_ne]]
      exact Real.sin_pi_div_two
    have hv0_norm : ‖initV3 N x₁ t‖ = t * (N : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      simp only [initV3, hsin1, mul_one, Fin.sum_univ_three, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (mul_nonneg (by linarith [ht.1]) hN_pos.le)
    have hv1_ge : lam ≤ ‖evalST v x₁ t‖ := by
      have htri := norm_sub_norm_le (initV3 N x₁ t) (evalST v x₁ t)
      have hd : ‖initV3 N x₁ t - evalST v x₁ t‖ ≤ 4 * M := by
        rw [norm_sub_rev]; exact hv_4M x₁ t ht_Icc
      have htN : (N : ℝ) / 2 ≤ t * (N : ℝ) := by nlinarith [ht.1, hN_pos]
      linarith [hN_B2]
    have hbdd : BddAbove (Set.range fun x : PeriodicPDE.Torus3 ↦ ‖evalST v x t‖) :=
      PeriodicPDE.bddAbove_norm_range
        ((continuous_evalST v).comp (continuous_id.prodMk continuous_const))
    exact hv1_ge.trans (le_csSup hbdd ⟨x₁, rfl⟩)
  · have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hv0_zero : initV3 N 0 t = 0 := by
      ext i; fin_cases i
      · change t * (N : ℝ) * circleSinN (N ^ 2) ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0
        rw [circleSinN_coe]; simp
      · rfl
      · rfl
    have hv0_le : ‖evalST v 0 t‖ ≤ 4 * M := by
      simpa [hv0_zero] using hv_4M 0 t ht_Icc
    have hbdd : BddBelow (Set.range fun x : PeriodicPDE.Torus3 ↦ ‖evalST v x t‖) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    exact (csInf_le hbdd ⟨0, rfl⟩).trans hv0_le

/-! ### Part 6: Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `theorem_1_1` (`e(t) = 1`, `θ₀(x) = cos(x₃) ∈ ThetaZeroMean`). -/
theorem nonvacuity_theorem_1_1 :
    ∃ (e : ℝ → ℝ) (θ₀ : PeriodicPDE.Torus3 → ℝ),
      ContDiffOn ℝ ∞ e (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t) ∧
      θ₀ ∈ ThetaZeroMean ∧
      θ₀ ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun x ↦ circleCosN 1 (x 2), contDiffOn_const, fun _ _ ↦ zero_lt_one,
    ?_, ?_⟩
  · rw [mem_ThetaZeroMean_iff, mem_ThetaClass_iff]
    have hsm : PeriodicPDE.IsPeriodicSmooth (fun x : PeriodicPDE.Torus3 ↦ circleCosN 1 (x 2)) := by
      rw [PeriodicPDE.isPeriodicSmooth_iff]
      have heq : PeriodicPDE.lift (fun x : PeriodicPDE.Torus3 ↦ circleCosN 1 (x 2)) =
          fun y : Vec3 ↦ Real.cos (y 2) := by
        ext y; simp [PeriodicPDE.lift_apply, PeriodicPDE.toTorus_apply, circleCosN_coe]
      rw [heq]
      exact Real.contDiff_cos.comp (EuclideanSpace.proj 2 : Vec3 →L[ℝ] ℝ).contDiff
    refine ⟨⟨hsm, ⟨circleCosN 1, fun _ ↦ rfl⟩⟩, ?_⟩
    rw [integral_torus3_of_coord2 (circleCosN 1), integral_circleCosN_eq_zero one_ne_zero, zero_mul]
  · intro h0
    have hval := congrFun h0 0
    change circleCosN 1 ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 at hval
    rw [circleCosN_coe] at hval
    simp at hval

/-- Non-vacuity witness for `theorem_1_2` (`e(t) = 1`, `h(x, t) = cos(x₃) ∈ XiZeroMean`). -/
theorem nonvacuity_theorem_1_2 :
    ∃ (e : ℝ → ℝ) (h : PeriodicPDE.Torus3 → ℝ → ℝ),
      ContDiffOn ℝ ∞ e (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t) ∧
      h ∈ XiZeroMean ∧
      h 0 0 ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun x _ ↦ circleCosN 1 (x 2), contDiffOn_const, fun _ _ ↦ zero_lt_one,
    ?_, ?_⟩
  · rw [mem_XiZeroMean_iff]
    refine ⟨fun _ ↦ 1, circleCosN 1, contDiffOn_const, ?_, integral_circleCosN_eq_zero one_ne_zero,
      fun x _ ↦ by simp⟩
    have heq : (fun s : ℝ ↦ circleCosN 1 (s : AddCircle (2 * Real.pi))) = Real.cos := by
      ext s; simp [circleCosN_coe]
    rw [heq]; exact Real.contDiff_cos
  · change circleCosN 1 ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠ 0
    rw [circleCosN_coe]; simp

/-- Non-vacuity witness for `theorem_1_3` (`M = 1`, `λ = 1`). -/
theorem nonvacuity_theorem_1_3 :
    ∃ (v : C(SpaceTime, Vec3)) (p θ : C(SpaceTime, ℝ)),
      IsWeakBoussinesqSolution (fun _ _ ↦ 0) v p θ ∧
      PeriodicPDE.supNorm (fun x ↦ evalST v x 0) ≤ 4 ∧
      (1 : ℝ) ≤ ∫ t in (0 : ℝ)..1, ∫ x : PeriodicPDE.Torus3, |evalST θ x t| ^ 2 := by
  obtain ⟨v, p, θ, hweak, hv0, hθ, _⟩ := theorem_1_3 zero_lt_one zero_lt_one
  exact ⟨v, p, θ, hweak, by simpa using hv0, by simpa using hθ⟩

end Papers.arxiv_1511_03448
