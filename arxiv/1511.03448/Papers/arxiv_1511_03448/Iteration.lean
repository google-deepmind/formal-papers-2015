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

public import Papers.arxiv_1511_03448.SubstepStressEstimates
public import Papers.arxiv_1511_03448.SubstepFluxEstimates
public import Papers.arxiv_1511_03448.SubstepEnergyEstimates

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Six-Step Iterative Engine and Main Iterative Propositions (Propositions 2.1 and 2.2)

This module combines the single-direction convex integration substep estimates from
`SubstepStressEstimates`, `SubstepFluxEstimates`, and `SubstepEnergyEstimates` across the six
wave directions of the geometric frame `geomDataOne` (`L = 6`), establishing:

1. **Single-substep parameter selection** (`single_substep_small`): choosing `1 ≤ μ ≤ λ` to make
   all error residuals (`deltaStress`, `deltaFlux`, pressure increment, and energy residual)
   smaller than any prescribed `ε > 0`.
2. **Six-step iterative engine and Lemma 10.1** (`six_step_iteration`,
   `lemma_10_1_energy_estimate`): eliminating `ρ(t) • Id - R₀` and `f₀` across the six modes of
   `geomDataOne`, preserving the trace-free Boussinesq-Reynolds system and tracking the kinetic
   energy increment `3 (2π)³ ρ(t)`.
3. **Proposition 2.1** (`proposition_2_1`): iterative convex
   integration step for a prescribed smooth positive kinetic energy profile `e(t)` on `[0, 1]`.
4. **Proposition 2.2** (`proposition_2_2`): iterative convex
   integration step with absolute constants `η, M > 0` without prescribed energy constraint.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology
open MeasureTheory Set Filter Topology

/-! ### Part 1: Elementary Smoothness and Bound Helpers -/

private theorem isSpaceTimeSmooth_of_time {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1)) :
    IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦ g t) := by
  rw [isSpaceTimeSmooth_iff]
  exact hg.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2

private theorem isSpaceTimeSmooth_norm_sq {v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ ‖v x t‖ ^ 2) := by
  have heq : (fun x t ↦ ‖v x t‖ ^ 2) = fun x t ↦ ∑ j : Fin 3, (v x t j) ^ 2 := by
    ext x t
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact isSpaceTimeSmooth_sum Finset.univ fun j _ ↦ by
    have hj : IsSpaceTimeSmooth (fun x t ↦ v x t j) :=
      hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff
    simpa only [sq] using hj.mul hj

private theorem contDiffOn_integral_norm_sq {v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hv : IsSpaceTimeSmooth v) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) (Set.Icc 0 1) := by
  have havg : ContDiffOn ℝ ∞
      (fun t ↦ PeriodicPDE.torusAvg (fun x ↦ ‖v x t‖ ^ 2)) (Set.Icc 0 1) :=
    (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_norm_sq hv)).contDiffOn_time 0
  have heq : (fun t ↦ ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) =
      fun t ↦ (2 * Real.pi) ^ 3 * PeriodicPDE.torusAvg (fun x ↦ ‖v x t‖ ^ 2) := by
    ext t
    have hvol : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 Real.two_pi_pos.ne'
    rw [PeriodicPDE.torusAvg_def, smul_eq_mul]
    field_simp [hvol]
  rw [heq]
  exact contDiffOn_const.mul havg

private theorem abs_geomG_le (i : Fin 6) (f : Vec3) :
    |geomG i f| ≤ Real.sqrt 2 * ‖f‖ := by
  fin_cases i
  · change |geomG 0 f| ≤ _
    rw [geomG_apply_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le f 0) (Real.sqrt_nonneg 2)
  · change |geomG 1 f| ≤ _
    rw [geomG_apply_one, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le f 1) (Real.sqrt_nonneg 2)
  · change |geomG 2 f| ≤ _
    rw [geomG_apply_two, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le f 2) (Real.sqrt_nonneg 2)
  · rw [geomG_eq_zero_of_three_le (by decide)]; simp
  · rw [geomG_eq_zero_of_three_le (by decide)]; simp
  · rw [geomG_eq_zero_of_three_le (by decide)]; simp

private theorem exists_mu_lam_small {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ μ lam : ℕ, 1 ≤ μ ∧ μ ≤ lam ∧
      C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) + 1 / (μ : ℝ)) ≤ ε := by
  let μ : ℕ := max 1 ⌈2 * C / ε⌉₊
  have hμ : 1 ≤ μ := le_max_left 1 _
  have hμ_ge : 2 * C / ε ≤ (μ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * C / ε⌉₊)
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hμ
  let lam : ℕ := max μ ⌈(2 * C * (μ : ℝ) ^ 3 / ε) ^ 2⌉₊
  have hle : μ ≤ lam := le_max_left μ _
  have hlam : 1 ≤ lam := hμ.trans hle
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hlam_ge : (2 * C * (μ : ℝ) ^ 3 / ε) ^ 2 ≤ (lam : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right μ _))
  have hsqrt_le : 2 * C * (μ : ℝ) ^ 3 / ε ≤ Real.sqrt (lam : ℝ) := by
    have hnn : 0 ≤ 2 * C * (μ : ℝ) ^ 3 / ε := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hlam_ge
  have hpow_ge : Real.sqrt (lam : ℝ) ≤ (lam : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)
  have hpow_ge' : 2 * C * (μ : ℝ) ^ 3 / ε ≤ (lam : ℝ) ^ ((9 : ℝ) / 10) :=
    hsqrt_le.trans hpow_ge
  have hpow_pos : 0 < (lam : ℝ) ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos hlam_pos _
  refine ⟨μ, lam, hμ, hle, ?_⟩
  have ht1 : C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10)) ≤ ε / 2 := by
    rw [show C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10)) =
        C * (μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) by ring, div_le_iff₀ hpow_pos]
    have hmul := (div_le_iff₀ hε).mp hpow_ge'
    linarith
  have ht2 : C * (1 / (μ : ℝ)) ≤ ε / 2 := by
    rw [show C * (1 / (μ : ℝ)) = C / (μ : ℝ) by ring, div_le_iff₀ hμ_pos]
    have hmul := (div_le_iff₀ hε).mp hμ_ge
    linarith
  linarith [show C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) + 1 / (μ : ℝ)) =
      C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10)) + C * (1 / (μ : ℝ)) by ring]

/-! ### Part 2: Single-Substep Parameter Selection -/

/-- Choosing `1 ≤ μ ≤ λ` large enough for a single-direction substep makes every error residual
(`deltaStress`, `deltaFlux`, pressure increment, and kinetic energy error) at most `ε`, while
preserving the generalized Boussinesq-Reynolds system. -/
theorem single_substep_small {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    (cfg : SubstepConfig) {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R : PeriodicPDE.Torus3 → ℝ → Mat3} {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsGenBoussinesqReynolds h cfg.v p θ R f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ lam : ℕ), 1 ≤ μ ∧ μ ≤ lam ∧
      IsGenBoussinesqReynolds h (vNext cfg μ lam) (pNext p cfg μ lam)
        (thetaNext θ cfg μ lam) (RNext R cfg μ lam) (fNext f θ cfg μ lam) ∧
      stSupNorm (deltaStress cfg μ lam) ≤ ε ∧
      stSupNorm (deltaFlux cfg θ μ lam) ≤ ε ∧
      stSupNorm (fun x t ↦ vNext cfg μ lam x t - cfg.v x t) ≤ 6 * stSupNorm cfg.a + ε ∧
      stSupNorm (fun x t ↦ pNext p cfg μ lam x t - p x t) ≤ ε ∧
      stSupNorm (fun x t ↦ thetaNext θ cfg μ lam x t - θ x t) ≤ 6 * stSupNorm cfg.β + ε ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∫ x : PeriodicPDE.Torus3, ‖vNext cfg μ lam x t‖ ^ 2) -
          ((∫ x : PeriodicPDE.Torus3, ‖cfg.v x t‖ ^ 2) +
            ∫ x : PeriodicPDE.Torus3, cfg.a x t ^ 2 * (projOrtho cfg.k).trace)| ≤ ε := by
  have hθ : IsSpaceTimeSmooth θ := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.1
  have hα0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hα1 : (1 / 10 : ℝ) < 1 := by norm_num
  obtain ⟨C1, hC1_pos, h1⟩ := exists_stSupNorm_deltaStress_le cfg hα0 hα1
  obtain ⟨C2, hC2_pos, h2⟩ := exists_stSupNorm_deltaFlux_le cfg hθ hα0 hα1
  obtain ⟨C3, hC3_pos, h3⟩ := exists_stSupNorm_vNext_sub_le cfg
  obtain ⟨C4, hC4_pos, h4⟩ := exists_stSupNorm_pNext_sub_le p cfg
  obtain ⟨C5, hC5_pos, h5⟩ := exists_stSupNorm_thetaNext_sub_le θ cfg
  obtain ⟨C6, hC6_pos, h6⟩ := exists_abs_integral_norm_sq_vNext_sub_le cfg
  set C : ℝ := max C1 (max C2 (max C3 (max C4 (max C5 C6))))
  have hC1 : C1 ≤ C := le_max_left _ _
  have hC2 : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : C3 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC4 : C4 ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC5 : C5 ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hC6 : C6 ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos hC1
  obtain ⟨μ, lam, hμ, hle, hsmall⟩ := exists_mu_lam_small hC_pos hε
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hpow_pos : 0 < (lam : ℝ) ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos hlam_pos _
  have hpow_le : (lam : ℝ) ^ ((9 : ℝ) / 10) ≤ (lam : ℝ) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num : (9 : ℝ) / 10 ≤ 1)
  have h1sub : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  have hterm_nn : 0 ≤ (μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) + 1 / (μ : ℝ) := by positivity
  have hμ13 : (μ : ℝ) ≤ (μ : ℝ) ^ 3 := le_self_pow₀ hμ1 (by norm_num)
  have hμ23 : (μ : ℝ) ^ 2 ≤ (μ : ℝ) ^ 3 := by nlinarith
  have hdiv1 : (μ : ℝ) / (lam : ℝ) ≤ (μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) :=
    (div_le_div_of_nonneg_right hμ13 hlam_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le)
  have hdiv2 : (μ : ℝ) ^ 2 / (lam : ℝ) ≤ (μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) :=
    (div_le_div_of_nonneg_right hμ23 hlam_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le)
  have hinv_nn : 0 ≤ 1 / (μ : ℝ) := by positivity
  refine ⟨μ, lam, hμ, hle, substep_preserves_genBoussinesqReynolds cfg hBR hlam, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine (h1 μ lam hμ hle).trans ?_
    rw [h1sub]
    exact (mul_le_mul_of_nonneg_right hC1 hterm_nn).trans hsmall
  · refine (h2 μ lam hμ hle).trans ?_
    rw [h1sub]
    exact (mul_le_mul_of_nonneg_right hC2 hterm_nn).trans hsmall
  · refine (h3 μ lam hμ hlam).trans ?_
    have hrem : C3 * (μ : ℝ) / (lam : ℝ) ≤ ε := by
      rw [mul_div_assoc]
      exact (mul_le_mul hC3 (hdiv1.trans (by linarith)) (by positivity) hC_pos.le).trans hsmall
    linarith
  · refine (h4 μ lam hμ hle).trans ?_
    have hsum : 1 / (μ : ℝ) + (μ : ℝ) / (lam : ℝ) ≤
        (μ : ℝ) ^ 3 / (lam : ℝ) ^ ((9 : ℝ) / 10) + 1 / (μ : ℝ) := by linarith
    exact (mul_le_mul hC4 hsum (by positivity) hC_pos.le).trans hsmall
  · refine (h5 μ lam hμ hlam).trans ?_
    have hrem : C5 * (μ : ℝ) / (lam : ℝ) ≤ ε := by
      rw [mul_div_assoc]
      exact (mul_le_mul hC5 (hdiv1.trans (by linarith)) (by positivity) hC_pos.le).trans hsmall
    linarith
  · intro t ht
    refine (h6 μ lam hμ hle t ht).trans ?_
    rw [mul_div_assoc]
    exact (mul_le_mul hC6 (hdiv2.trans (by linarith)) (by positivity) hC_pos.le).trans hsmall

/-! ### Part 3: Six-Step Iterative Engine and Lemma 10.1 -/

private theorem induction_six_substeps {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v₀ : PeriodicPDE.Torus3 → ℝ → Vec3} {p₀ θ₀ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {Rinit : PeriodicPDE.Torus3 → ℝ → Mat3} {f₀ : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR0 : IsGenBoussinesqReynolds h v₀ p₀ θ₀ Rinit f₀)
    (a β : Fin 6 → PeriodicPDE.Torus3 → ℝ → ℝ)
    (ha : ∀ i, IsSpaceTimeSmooth (a i)) (hβ : ∀ i, IsSpaceTimeSmooth (β i))
    {ε' : ℝ} (hε' : 0 < ε')
    {A_bd B_bd : ℝ}
    (ha_bd : ∀ i, stSupNorm (a i) ≤ A_bd) (hβ_bd : ∀ i, stSupNorm (β i) ≤ B_bd) :
    ∀ n : ℕ, n ≤ 6 →
      ∃ (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
        (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3)
        (δR : PeriodicPDE.Torus3 → ℝ → Mat3) (δf : PeriodicPDE.Torus3 → ℝ → Vec3),
        IsGenBoussinesqReynolds h v p θ R f ∧
        IsSpaceTimeSmooth δR ∧ IsSpaceTimeSmooth δf ∧
        (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (δR x t).trace = 0) ∧
        (∀ x t, R x t = Rinit x t +
          (∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < n),
            (a i x t) ^ 2 • projOrtho (geomK i)) + δR x t) ∧
        (∀ x t, f x t = f₀ x t +
          (∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < n),
            (2 * β i x t * a i x t) • geomA i) + δf x t) ∧
        stSupNorm δR ≤ (n : ℝ) * ε' ∧
        stSupNorm δf ≤ (n : ℝ) * ε' ∧
        stSupNorm (fun x t ↦ v x t - v₀ x t) ≤ (n : ℝ) * (6 * A_bd + ε') ∧
        stSupNorm (fun x t ↦ θ x t - θ₀ x t) ≤ (n : ℝ) * (6 * B_bd + ε') ∧
        stSupNorm (fun x t ↦ p x t - p₀ x t) ≤ (n : ℝ) * ε' ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |(∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) -
            ((∫ x : PeriodicPDE.Torus3, ‖v₀ x t‖ ^ 2) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < n),
                ∫ x : PeriodicPDE.Torus3, (a i x t) ^ 2 * (projOrtho (geomK i)).trace)| ≤
            (n : ℝ) * ε' := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨v₀, p₀, θ₀, Rinit, f₀, fun _ _ ↦ 0, fun _ _ ↦ 0, hBR0,
      IsSpaceTimeSmooth.const 0, IsSpaceTimeSmooth.const 0,
      fun _ _ _ ↦ Matrix.trace_zero _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t; simp
    · intro x t; simp
    · exact (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by simp
    · exact (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by simp
    · simp only [sub_self]; exact (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by simp
    · simp only [sub_self]; exact (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by simp
    · simp only [sub_self]; exact (stSupNorm_le_iff continuous_const).mpr fun _ _ _ ↦ by simp
    · intro t _; simp
  | succ k ih =>
    intro hk6
    obtain ⟨v, p, θ, R, f, δR, δf, hBR, hδR_sm, hδf_sm, hδR_tr, hR_eq, hf_eq,
      hδR_bd, hδf_bd, hv_bd, hθ_bd, hp_bd, hen_bd⟩ := ih (Nat.le_of_succ_le hk6)
    let j : Fin 6 := ⟨k, hk6⟩
    have hv_sm : IsSpaceTimeSmooth v := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).1
    have hp_sm : IsSpaceTimeSmooth p := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.1
    have hθ_sm : IsSpaceTimeSmooth θ := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.1
    have hv0_sm : IsSpaceTimeSmooth v₀ := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR0).1
    have hp0_sm : IsSpaceTimeSmooth p₀ := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR0).2.1
    have hθ0_sm : IsSpaceTimeSmooth θ₀ := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR0).2.2.1
    let cfg : SubstepConfig := {
      v := v, hv := hv_sm, a := a j, ha := ha j, β := β j, hβ := hβ j,
      k := geomK j, hk := geomK_ne_zero j, A := geomA j,
      hA_orth := geomA_orth j, hA_norm := geomA_norm j
    }
    obtain ⟨μ, lam, hμ, hle, hBR', hds_bd, hdf_bd, hdv_bd, hdp_bd, hdθ_bd, hen'⟩ :=
      single_substep_small cfg hBR hε'
    have hfilt : Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k + 1) =
        insert j (Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j]; omega
    have hj_not : j ∉ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k) := by
      simp [j]
    let δR' : PeriodicPDE.Torus3 → ℝ → Mat3 := fun x t ↦ δR x t + deltaStress cfg μ lam x t
    let δf' : PeriodicPDE.Torus3 → ℝ → Vec3 := fun x t ↦ δf x t + deltaFlux cfg θ μ lam x t
    refine ⟨vNext cfg μ lam, pNext p cfg μ lam, thetaNext θ cfg μ lam,
      RNext R cfg μ lam, fNext f θ cfg μ lam, δR', δf', hBR',
      hδR_sm.add (isSpaceTimeSmooth_deltaStress cfg μ lam),
      hδf_sm.add (isSpaceTimeSmooth_deltaFlux cfg hθ_sm μ lam), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x t ht
      rw [Matrix.trace_add, hδR_tr x t ht, deltaStress_trace_zero cfg μ lam x ht, add_zero]
    · intro x t
      rw [RNext_apply, hR_eq x t, hfilt, Finset.sum_insert hj_not]
      dsimp only [δR']
      abel
    · intro x t
      rw [fNext_apply, hf_eq x t, hfilt, Finset.sum_insert hj_not]
      dsimp only [δf']
      abel
    · refine (stSupNorm_add_le hδR_sm.continuous_uncurry
        (isSpaceTimeSmooth_deltaStress cfg μ lam).continuous_uncurry).trans ?_
      push_cast; linarith
    · refine (stSupNorm_add_le hδf_sm.continuous_uncurry
        (isSpaceTimeSmooth_deltaFlux cfg hθ_sm μ lam).continuous_uncurry).trans ?_
      push_cast; linarith
    · have hsplit : (fun x t ↦ vNext cfg μ lam x t - v₀ x t) =
          fun x t ↦ (vNext cfg μ lam x t - cfg.v x t) + (v x t - v₀ x t) := by
        funext x t; change vNext cfg μ lam x t - v₀ x t =
          (vNext cfg μ lam x t - v x t) + (v x t - v₀ x t); abel
      rw [hsplit]
      refine (stSupNorm_add_le ((isSpaceTimeSmooth_vNext cfg μ lam).sub hv_sm).continuous_uncurry
        (hv_sm.sub hv0_sm).continuous_uncurry).trans ?_
      have ha_j : stSupNorm cfg.a ≤ A_bd := ha_bd j
      push_cast; linarith
    · have hsplit : (fun x t ↦ thetaNext θ cfg μ lam x t - θ₀ x t) =
          fun x t ↦ (thetaNext θ cfg μ lam x t - θ x t) + (θ x t - θ₀ x t) := by
        ext x t; ring
      rw [hsplit]
      refine (stSupNorm_add_le
        ((isSpaceTimeSmooth_thetaNext hθ_sm cfg μ lam).sub hθ_sm).continuous_uncurry
        (hθ_sm.sub hθ0_sm).continuous_uncurry).trans ?_
      have hβ_j : stSupNorm cfg.β ≤ B_bd := hβ_bd j
      push_cast; linarith
    · have hsplit : (fun x t ↦ pNext p cfg μ lam x t - p₀ x t) =
          fun x t ↦ (pNext p cfg μ lam x t - p x t) + (p x t - p₀ x t) := by
        ext x t; ring
      rw [hsplit]
      refine (stSupNorm_add_le
        ((isSpaceTimeSmooth_pNext hp_sm cfg μ lam).sub hp_sm).continuous_uncurry
        (hp_sm.sub hp0_sm).continuous_uncurry).trans ?_
      push_cast; linarith
    · intro t ht
      rw [hfilt, Finset.sum_insert hj_not]
      have h1 := hen' t ht
      have h2 := hen_bd t ht
      have hrew : (∫ x : PeriodicPDE.Torus3, ‖vNext cfg μ lam x t‖ ^ 2) -
          ((∫ x : PeriodicPDE.Torus3, ‖v₀ x t‖ ^ 2) +
            ((∫ x : PeriodicPDE.Torus3, (a j x t) ^ 2 * (projOrtho (geomK j)).trace) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k),
                ∫ x : PeriodicPDE.Torus3, (a i x t) ^ 2 * (projOrtho (geomK i)).trace)) =
          ((∫ x : PeriodicPDE.Torus3, ‖vNext cfg μ lam x t‖ ^ 2) -
            ((∫ x : PeriodicPDE.Torus3, ‖cfg.v x t‖ ^ 2) +
              ∫ x : PeriodicPDE.Torus3, cfg.a x t ^ 2 * (projOrtho cfg.k).trace)) +
          ((∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) -
            ((∫ x : PeriodicPDE.Torus3, ‖v₀ x t‖ ^ 2) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < k),
                ∫ x : PeriodicPDE.Torus3, (a i x t) ^ 2 * (projOrtho (geomK i)).trace)) := by
        ring
      rw [hrew]
      refine (abs_add_le _ _).trans ?_
      push_cast; linarith

/-- Six-step iterative convex integration engine (incorporating Lemma 10.1):
given a smooth Boussinesq-Reynolds solution `(v₀, p₀, θ₀, R₀, f₀)` and a smooth
positive energy-density increment `ρ : [0, 1] → (0, ∞)` with `‖R₀(x, t)‖ < geomRadius · ρ(t)`,
applying six directional substeps across `geomDataOne` yields a new smooth trace-free
Boussinesq-Reynolds solution `(v₁, p₁, θ₁, R₁, f₁)` with arbitrary error tolerance `ε > 0`. -/
theorem six_step_iteration
    {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v₀ : PeriodicPDE.Torus3 → ℝ → Vec3} {p₀ θ₀ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R₀ : PeriodicPDE.Torus3 → ℝ → Mat3} {f₀ : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsBoussinesqReynolds h v₀ p₀ θ₀ R₀ f₀)
    {ρ : ℝ → ℝ} (hρ_sm : ContDiffOn ℝ ∞ ρ (Set.Icc 0 1))
    (hρ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ρ t)
    (hR_small : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖R₀ x t‖ < geomRadius * ρ t)
    {ε : ℝ} (hε : 0 < ε)
    {A_bd B_bd : ℝ} (hA_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (ρ t) ≤ A_bd)
    (hB_bd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * Real.sqrt 2 * ‖f₀ x t‖ / Real.sqrt (ρ t) ≤ B_bd) :
    ∃ (v₁ : PeriodicPDE.Torus3 → ℝ → Vec3) (p₁ θ₁ : PeriodicPDE.Torus3 → ℝ → ℝ)
      (R₁ : PeriodicPDE.Torus3 → ℝ → Mat3) (f₁ : PeriodicPDE.Torus3 → ℝ → Vec3),
      IsBoussinesqReynolds h v₁ p₁ θ₁ R₁ f₁ ∧
      stSupNorm R₁ ≤ ε ∧
      stSupNorm f₁ ≤ ε ∧
      stSupNorm (fun x t ↦ v₁ x t - v₀ x t) ≤ 36 * A_bd + ε ∧
      stSupNorm (fun x t ↦ θ₁ x t - θ₀ x t) ≤ 36 * B_bd + ε ∧
      stSupNorm (fun x t ↦ p₁ x t - p₀ x t) ≤ ε ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∫ x : PeriodicPDE.Torus3, ‖v₁ x t‖ ^ 2) -
          ((∫ x : PeriodicPDE.Torus3, ‖v₀ x t‖ ^ 2) + 3 * (2 * Real.pi) ^ 3 * ρ t)| ≤ ε := by
  rcases (isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with
    ⟨hv₀, _, _, hR₀, hf₀, hsymm₀, _, _, _⟩
  let Mmat : PeriodicPDE.Torus3 → ℝ → Mat3 := fun x t ↦ (1 : Mat3) - (ρ t)⁻¹ • R₀ x t
  have hρ_inv_sm : ContDiffOn ℝ ∞ (fun t ↦ (ρ t)⁻¹) (Set.Icc 0 1) :=
    hρ_sm.inv fun t ht ↦ (hρ_pos t ht).ne'
  have hM_sm : IsSpaceTimeSmooth Mmat :=
    (IsSpaceTimeSmooth.const (1 : Mat3)).sub ((isSpaceTimeSmooth_of_time hρ_inv_sm).smul hR₀)
  have hM_ball : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, Mmat x t ∈ Metric.ball (1 : Mat3) geomRadius := by
    intro x t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Mmat x t - (1 : Mat3) = -((ρ t)⁻¹ • R₀ x t) := by
      simp only [Mmat]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hρ_pos t ht),
      inv_mul_lt_iff₀ (hρ_pos t ht)]
    linarith [hR_small x t ht]
  have hM_symm : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (Mmat x t).IsSymm := fun x t ht ↦ by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      (hsymm₀ x t ht).1.eq]
  let a : Fin 6 → PeriodicPDE.Torus3 → ℝ → ℝ := fun i x t ↦
    Real.sqrt (ρ t) * geomGamma i (Mmat x t)
  have hsqrtρ_sm : ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt (ρ t)) (Set.Icc 0 1) :=
    hρ_sm.sqrt fun t ht ↦ (hρ_pos t ht).ne'
  have ha_sm : ∀ i : Fin 6, IsSpaceTimeSmooth (a i) := fun i ↦ by
    have hγ : IsSpaceTimeSmooth (fun x t ↦ geomGamma i (Mmat x t)) := by
      rw [isSpaceTimeSmooth_iff]
      exact (geomGamma_contDiffOn i).comp ((isSpaceTimeSmooth_iff _).mp hM_sm)
        fun q hq ↦ hM_ball (PeriodicPDE.toTorus 3 q.1) q.2 hq.2
    exact (isSpaceTimeSmooth_of_time hsqrtρ_sm).mul hγ
  have ha_lo : ∀ i x, ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (ρ t) / 4 ≤ a i x t := fun i x t ht ↦ by
    have hb := (geomGamma_bounds_ball i (hM_ball x t ht)).1
    have hnn := Real.sqrt_nonneg (ρ t)
    dsimp only [a]; nlinarith
  have ha_hi : ∀ i x, ∀ t ∈ Set.Icc (0 : ℝ) 1, a i x t ≤ Real.sqrt (ρ t) := fun i x t ht ↦ by
    have hb := (geomGamma_bounds_ball i (hM_ball x t ht)).2
    have hnn := Real.sqrt_nonneg (ρ t)
    dsimp only [a]; nlinarith
  have ha_pos : ∀ i x, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a i x t := fun i x t ht ↦
    lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr (hρ_pos t ht)) (by norm_num)) (ha_lo i x t ht)
  let β : Fin 6 → PeriodicPDE.Torus3 → ℝ → ℝ := fun i x t ↦
    -(geomG i (f₀ x t)) / (2 * a i x t)
  have hβ_sm : ∀ i : Fin 6, IsSpaceTimeSmooth (β i) := fun i ↦ by
    have hnum : IsSpaceTimeSmooth (fun x t ↦ -(geomG i (f₀ x t))) :=
      (hf₀.comp_smooth (geomG i).contDiff).neg
    have hden : IsSpaceTimeSmooth (fun x t ↦ 2 * a i x t) :=
      (IsSpaceTimeSmooth.const (2 : ℝ)).mul (ha_sm i)
    rw [isSpaceTimeSmooth_iff]
    exact ((isSpaceTimeSmooth_iff _).mp hnum).div ((isSpaceTimeSmooth_iff _).mp hden)
      fun q hq ↦ mul_ne_zero two_ne_zero (ha_pos i (PeriodicPDE.toTorus 3 q.1) q.2 hq.2).ne'
  have ha_bd : ∀ i : Fin 6, stSupNorm (a i) ≤ A_bd := fun i ↦
    (stSupNorm_le_iff (ha_sm i).continuous_uncurry).mpr fun x t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (ha_pos i x t ht)]
      exact (ha_hi i x t ht).trans (hA_bd t ht)
  have hβ_bd : ∀ i : Fin 6, stSupNorm (β i) ≤ B_bd := fun i ↦
    (stSupNorm_le_iff (hβ_sm i).continuous_uncurry).mpr fun x t ht ↦ by
      rw [Real.norm_eq_abs]
      have hpos2a : 0 < 2 * a i x t := mul_pos two_pos (ha_pos i x t ht)
      have hsq_pos : 0 < Real.sqrt (ρ t) := Real.sqrt_pos.mpr (hρ_pos t ht)
      have h2a_ge : Real.sqrt (ρ t) / 2 ≤ 2 * a i x t := by linarith [ha_lo i x t ht]
      dsimp only [β]
      rw [abs_div, abs_neg, abs_of_pos hpos2a]
      calc |geomG i (f₀ x t)| / (2 * a i x t)
          ≤ (Real.sqrt 2 * ‖f₀ x t‖) / (Real.sqrt (ρ t) / 2) :=
            div_le_div₀ (by positivity) (abs_geomG_le i (f₀ x t)) (by positivity) h2a_ge
        _ = 2 * Real.sqrt 2 * ‖f₀ x t‖ / Real.sqrt (ρ t) := by field_simp [hsq_pos.ne']
        _ ≤ B_bd := hB_bd x t ht
  have hε6 : 0 < ε / 6 := div_pos hε (by norm_num)
  obtain ⟨v₁, p₁, θ₁, R₁, f₁, δR, δf, hBR1, hδR_sm, hδf_sm, hδR_tr, hR_eq, hf_eq,
    hδR_bd, hδf_bd, hv_bd, hθ_bd, hp_bd, hen_bd⟩ :=
    induction_six_substeps (hBR.toGen_sub_rho hρ_sm) a β ha_sm hβ_sm hε6 ha_bd hβ_bd 6 le_rfl
  have hall : Finset.univ.filter (fun i : Fin 6 ↦ (i : ℕ) < 6) = Finset.univ := by
    ext i; simp
  have hR_sum : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin 6, (a i x t) ^ 2 • projOrtho (geomK i) = ρ t • (1 : Mat3) - R₀ x t := by
    intro x t ht
    have hsq : ∀ i : Fin 6, (a i x t) ^ 2 = ρ t * (geomGamma i (Mmat x t)) ^ 2 := fun i ↦ by
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hρ_pos t ht).le]
    simp_rw [hsq, mul_smul, ← Finset.smul_sum,
      ← geomGamma_decomp (hM_ball x t ht) (hM_symm x t ht)]
    simp only [Mmat, smul_sub, smul_smul, mul_inv_cancel₀ (hρ_pos t ht).ne', one_smul]
  have hf_sum : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin 6, (2 * β i x t * a i x t) • geomA i = -f₀ x t := by
    intro x t ht
    have hcoef : ∀ i : Fin 6, 2 * β i x t * a i x t = -geomG i (f₀ x t) := fun i ↦ by
      dsimp only [β]
      have hne : a i x t ≠ 0 := (ha_pos i x t ht).ne'
      field_simp [hne]
    simp_rw [hcoef, neg_smul, Finset.sum_neg_distrib, ← geomG_decomp_six (f₀ x t)]
  have hR1_eq : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, R₁ x t = δR x t := fun x t ht ↦ by
    rw [hR_eq x t, hall, hR_sum x t ht]; abel
  have hf1_eq : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, f₁ x t = δf x t := fun x t ht ↦ by
    rw [hf_eq x t, hall, hf_sum x t ht]; abel
  have hBR_final : IsBoussinesqReynolds h v₁ p₁ θ₁ R₁ f₁ :=
    hBR1.toBoussinesqReynolds fun x t ht ↦ by rw [hR1_eq x t ht]; exact hδR_tr x t ht
  refine ⟨v₁, p₁, θ₁, R₁, f₁, hBR_final, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (stSupNorm_le_iff hBR_final.smooth_R.continuous_uncurry).mpr fun x t ht ↦ ?_
    rw [hR1_eq x t ht]
    exact (norm_le_stSupNorm hδR_sm.continuous_uncurry x ht).trans (by linarith)
  · refine (stSupNorm_le_iff hBR_final.smooth_f.continuous_uncurry).mpr fun x t ht ↦ ?_
    rw [hf1_eq x t ht]
    exact (norm_le_stSupNorm hδf_sm.continuous_uncurry x ht).trans (by linarith)
  · linarith
  · linarith
  · linarith
  · intro t ht
    have hen := hen_bd t ht
    rw [hall] at hen
    have htr_sum : ∑ i : Fin 6, ∫ x : PeriodicPDE.Torus3,
        (a i x t) ^ 2 * (projOrtho (geomK i)).trace = 3 * (2 * Real.pi) ^ 3 * ρ t := by
      have hint : ∀ i ∈ (Finset.univ : Finset (Fin 6)), Integrable
          (fun x : PeriodicPDE.Torus3 ↦ (a i x t) ^ 2 * (projOrtho (geomK i)).trace) :=
        fun i _ ↦ ((((ha_sm i).isPeriodicSmooth ht).continuous.pow 2).mul
          continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum _ hint]
      have hpt : (fun x : PeriodicPDE.Torus3 ↦
            ∑ i : Fin 6, (a i x t) ^ 2 * (projOrtho (geomK i)).trace) =
          fun _ ↦ 3 * ρ t := by
        ext x
        have htr := congrArg Matrix.trace (hR_sum x t ht)
        rw [Matrix.trace_sum, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, (hsymm₀ x t ht).2, sub_zero, smul_eq_mul] at htr
        simpa [Matrix.trace_smul, smul_eq_mul, mul_comm] using htr
      rw [hpt, integral_const, smul_eq_mul, PeriodicPDE.volume_torus_real 3]; ring
    rw [htr_sum] at hen
    linarith

/-- Lemma 10.1: kinetic energy increment across one six-mode
iteration stage equals `3 (2π)³ ρ(t)` up to an arbitrary tolerance `ε > 0`. -/
theorem lemma_10_1_energy_estimate
    {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v₀ : PeriodicPDE.Torus3 → ℝ → Vec3} {p₀ θ₀ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R₀ : PeriodicPDE.Torus3 → ℝ → Mat3} {f₀ : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsBoussinesqReynolds h v₀ p₀ θ₀ R₀ f₀)
    {ρ : ℝ → ℝ} (hρ_sm : ContDiffOn ℝ ∞ ρ (Set.Icc 0 1))
    (hρ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ρ t)
    (hR_small : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖R₀ x t‖ < geomRadius * ρ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v₁ : PeriodicPDE.Torus3 → ℝ → Vec3) (p₁ θ₁ : PeriodicPDE.Torus3 → ℝ → ℝ)
      (R₁ : PeriodicPDE.Torus3 → ℝ → Mat3) (f₁ : PeriodicPDE.Torus3 → ℝ → Vec3),
      IsBoussinesqReynolds h v₁ p₁ θ₁ R₁ f₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(∫ x : PeriodicPDE.Torus3, ‖v₁ x t‖ ^ 2) -
          ((∫ x : PeriodicPDE.Torus3, ‖v₀ x t‖ ^ 2) + 3 * (2 * Real.pi) ^ 3 * ρ t)| ≤ ε := by
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (hρ_sm.continuousOn.sqrt)
  obtain ⟨t₀, ht₀_mem, ht₀⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hρ_sm.continuousOn
  have hρ_min_pos : 0 < Real.sqrt (ρ t₀) := Real.sqrt_pos.mpr (hρ_pos t₀ ht₀_mem)
  have hf0_nn : 0 ≤ stSupNorm f₀ :=
    (norm_nonneg _).trans
      (norm_le_stSupNorm hBR.smooth_f.continuous_uncurry 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨v₁, p₁, θ₁, R₁, f₁, hBR1, _, _, _, _, _, hen⟩ :=
    six_step_iteration hBR hρ_sm hρ_pos hR_small hε
      (A_bd := Real.sqrt (ρ t₁)) (B_bd := 2 * Real.sqrt 2 * stSupNorm f₀ / Real.sqrt (ρ t₀))
      (fun t ht ↦ ht₁ ht)
      (fun x t ht ↦ div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (norm_le_stSupNorm hBR.smooth_f.continuous_uncurry x ht)
          (by positivity))
        hρ_min_pos (Real.sqrt_le_sqrt (ht₀ ht)))
  exact ⟨v₁, p₁, θ₁, R₁, f₁, hBR1, hen⟩

/-! ### Part 4: Proposition 2.1 -/

/-- Proposition 2.1: Iterative convex integration step with a
prescribed smooth positive kinetic energy profile `e` on `[0, 1]`. -/
theorem proposition_2_1 {e : ℝ → ℝ}
    (he_sm : ContDiffOn ℝ ∞ e (Set.Icc 0 1))
    (he_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e t) :
    ∃ (η M : ℝ), 0 < η ∧ 0 < M ∧
      ∀ (h : PeriodicPDE.Torus3 → ℝ → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
          (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3),
          IsBoussinesqReynolds h v p θ R f →
          (∀ t ∈ Set.Icc (0 : ℝ) 1,
            3 * δ / 4 * e t ≤ e t - ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2 ∧
            e t - ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2 ≤ 5 * δ / 4 * e t) →
          stSupNorm R ≤ η * δ →
          stSupNorm f ≤ η * δ →
          ∃ (v' : PeriodicPDE.Torus3 → ℝ → Vec3) (p' θ' : PeriodicPDE.Torus3 → ℝ → ℝ)
            (R' : PeriodicPDE.Torus3 → ℝ → Mat3) (f' : PeriodicPDE.Torus3 → ℝ → Vec3),
            IsBoussinesqReynolds h v' p' θ' R' f' ∧
            (∀ t ∈ Set.Icc (0 : ℝ) 1,
              3 * δ / 8 * e t ≤ e t - ∫ x : PeriodicPDE.Torus3, ‖v' x t‖ ^ 2 ∧
              e t - ∫ x : PeriodicPDE.Torus3, ‖v' x t‖ ^ 2 ≤ 5 * δ / 8 * e t) ∧
            stSupNorm R' ≤ η * δ / 2 ∧
            stSupNorm f' ≤ η * δ / 2 ∧
            stSupNorm (fun x t ↦ v' x t - v x t) ≤ M * Real.sqrt δ ∧
            stSupNorm (fun x t ↦ θ' x t - θ x t) ≤ M * Real.sqrt δ ∧
            stSupNorm (fun x t ↦ p' x t - p x t) ≤ M * Real.sqrt δ := by
  obtain ⟨t_min, ht_min, he_min_le⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) he_sm.continuousOn
  obtain ⟨t_max, ht_max, he_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) he_sm.continuousOn
  set e_min : ℝ := e t_min
  set e_max : ℝ := e t_max
  have he_min_pos : 0 < e_min := he_pos t_min ht_min
  have he_max_pos : 0 < e_max := he_pos t_max ht_max
  set V : ℝ := (2 * Real.pi) ^ 3
  have hV_pos : 0 < V := pow_pos Real.two_pi_pos 3
  set η : ℝ := geomRadius * e_min / (24 * V)
  have hη_pos : 0 < η := div_pos (mul_pos geomRadius_pos he_min_pos) (by positivity)
  set M_v : ℝ := 36 * Real.sqrt (e_max / (4 * V))
  set M_θ : ℝ := 72 * Real.sqrt 2 * η / Real.sqrt (e_min / (12 * V))
  set M : ℝ := max M_v M_θ + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ M_v := by positivity
    linarith [le_max_left M_v M_θ]
  refine ⟨η, M, hη_pos, hM_pos, fun h δ hδ0 _ v p θ R f hBR hen hR hf ↦ ?_⟩
  let ρ : ℝ → ℝ := fun t ↦
    (e t * (1 - δ / 2) - ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) / (3 * V)
  have hρ_sm : ContDiffOn ℝ ∞ ρ (Set.Icc 0 1) :=
    ((he_sm.mul contDiffOn_const).sub (contDiffOn_integral_norm_sq hBR.smooth_v)).div_const _
  have hρ_lo : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ * e_min / (12 * V) ≤ ρ t := fun t ht ↦ by
    have h1 := (hen t ht).1
    have h2 : e_min ≤ e t := he_min_le ht
    have hδV : 0 < δ * V := mul_pos hδ0 hV_pos
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hρ_hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ≤ δ * e_max / (4 * V) := fun t ht ↦ by
    have h1 := (hen t ht).2
    have h2 : e t ≤ e_max := he_max_ge ht
    have hδV : 0 < δ * V := mul_pos hδ0 hV_pos
    dsimp only [ρ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hρ_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ρ t := fun t ht ↦
    lt_of_lt_of_le (by positivity) (hρ_lo t ht)
  have hR_small : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖R x t‖ < geomRadius * ρ t := fun x t ht ↦ by
    have h1 : ‖R x t‖ ≤ η * δ :=
      (norm_le_stSupNorm hBR.smooth_R.continuous_uncurry x ht).trans hR
    have h2 : η * δ < geomRadius * (δ * e_min / (12 * V)) := by
      have hpos : 0 < geomRadius * e_min * δ / (24 * V) := by
        have := geomRadius_pos; positivity
      have hEq1 : η * δ = geomRadius * e_min * δ / (24 * V) := by simp only [η]; ring
      have hEq2 : geomRadius * (δ * e_min / (12 * V)) =
          2 * (geomRadius * e_min * δ / (24 * V)) := by ring
      linarith
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2
      (mul_le_mul_of_nonneg_left (hρ_lo t ht) geomRadius_pos.le))
  set ε : ℝ := min (η * δ / 2) (min (δ * e_min / 8) (Real.sqrt δ))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr hδ0))
  have hA_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (ρ t) ≤ Real.sqrt (e_max / (4 * V)) * Real.sqrt δ := fun t ht ↦ by
    calc Real.sqrt (ρ t) ≤ Real.sqrt (δ * e_max / (4 * V)) := Real.sqrt_le_sqrt (hρ_hi t ht)
      _ = Real.sqrt (e_max / (4 * V) * δ) := by ring_nf
      _ = Real.sqrt (e_max / (4 * V)) * Real.sqrt δ := Real.sqrt_mul (by positivity) δ
  have hB_bd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * Real.sqrt 2 * ‖f x t‖ / Real.sqrt (ρ t) ≤
        2 * Real.sqrt 2 * η / Real.sqrt (e_min / (12 * V)) * Real.sqrt δ := fun x t ht ↦ by
    have hf_le : ‖f x t‖ ≤ η * δ :=
      (norm_le_stSupNorm hBR.smooth_f.continuous_uncurry x ht).trans hf
    have hlo_sq : Real.sqrt (e_min / (12 * V)) * Real.sqrt δ ≤ Real.sqrt (ρ t) := by
      rw [← Real.sqrt_mul (by positivity) δ]
      exact Real.sqrt_le_sqrt (by linarith [hρ_lo t ht,
        show e_min / (12 * V) * δ = δ * e_min / (12 * V) by ring])
    have hden_pos : 0 < Real.sqrt (e_min / (12 * V)) * Real.sqrt δ :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hδ0)
    have hsqδ : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
    have hsqe : Real.sqrt (e_min / (12 * V)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    calc 2 * Real.sqrt 2 * ‖f x t‖ / Real.sqrt (ρ t)
        ≤ 2 * Real.sqrt 2 * (η * δ) / (Real.sqrt (e_min / (12 * V)) * Real.sqrt δ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hf_le (by positivity)) hden_pos hlo_sq
      _ = 2 * Real.sqrt 2 * η / Real.sqrt (e_min / (12 * V)) * Real.sqrt δ := by
          have hηδ : η * δ = η * (Real.sqrt δ * Real.sqrt δ) := by
            rw [Real.mul_self_sqrt hδ0.le]
          rw [hηδ]
          field_simp [hsqδ, hsqe]
  obtain ⟨v', p', θ', R', f', hBR', hR', hf', hv', hθ', hp', hen'⟩ :=
    six_step_iteration hBR hρ_sm hρ_pos hR_small hε_pos hA_bd hB_bd
  have hε1 : ε ≤ η * δ / 2 := min_le_left _ _
  have hε2 : ε ≤ δ * e_min / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ Real.sqrt δ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨v', p', θ', R', f', hBR', fun t ht ↦ ?_, hR'.trans hε1, hf'.trans hε1, ?_, ?_, ?_⟩
  · have hstep := abs_le.mp ((hen' t ht).trans hε2)
    have htarget : (∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) + 3 * (2 * Real.pi) ^ 3 * ρ t =
        e t * (1 - δ / 2) := by
      dsimp only [ρ]
      change (∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) + 3 * V *
        ((e t * (1 - δ / 2) - ∫ x : PeriodicPDE.Torus3, ‖v x t‖ ^ 2) / (3 * V)) = _
      have h3V : 3 * V ≠ 0 := by positivity
      field_simp [h3V]; ring
    rw [htarget] at hstep
    have he_le : e_min ≤ e t := he_min_le ht
    constructor <;> nlinarith
  · have hMv : M_v ≤ M - 1 := by simp only [M]; linarith [le_max_left M_v M_θ]
    have hsq_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    nlinarith [show 36 * (Real.sqrt (e_max / (4 * V)) * Real.sqrt δ) = M_v * Real.sqrt δ by
      simp only [M_v]; ring]
  · have hMθ : M_θ ≤ M - 1 := by simp only [M]; linarith [le_max_right M_v M_θ]
    have hsq_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    nlinarith [show 36 * (2 * Real.sqrt 2 * η / Real.sqrt (e_min / (12 * V)) * Real.sqrt δ) =
      M_θ * Real.sqrt δ by simp only [M_θ]; ring]
  · have hM1 : 1 ≤ M := by
      have : 0 ≤ M_v := by positivity
      simp only [M]; linarith [le_max_left M_v M_θ]
    nlinarith [Real.sqrt_nonneg δ]

/-! ### Part 5: Proposition 2.2 -/

/-- Proposition 2.2: Iterative convex integration step with absolute
constants `η, M > 0` independent of any prescribed kinetic energy profile. -/
theorem proposition_2_2 :
    ∃ (η M : ℝ), 0 < η ∧ 0 < M ∧
      ∀ (h : PeriodicPDE.Torus3 → ℝ → ℝ) (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∀ (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
          (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3),
          IsBoussinesqReynolds h v p θ R f →
          stSupNorm R ≤ η * δ →
          stSupNorm f ≤ η * δ →
          ∃ (v' : PeriodicPDE.Torus3 → ℝ → Vec3) (p' θ' : PeriodicPDE.Torus3 → ℝ → ℝ)
            (R' : PeriodicPDE.Torus3 → ℝ → Mat3) (f' : PeriodicPDE.Torus3 → ℝ → Vec3),
            IsBoussinesqReynolds h v' p' θ' R' f' ∧
            stSupNorm R' ≤ η * δ / 2 ∧
            stSupNorm f' ≤ η * δ / 2 ∧
            stSupNorm (fun x t ↦ v' x t - v x t) ≤ M * Real.sqrt δ ∧
            stSupNorm (fun x t ↦ θ' x t - θ x t) ≤ M * Real.sqrt δ ∧
            stSupNorm (fun x t ↦ p' x t - p x t) ≤ M * Real.sqrt δ := by
  set η : ℝ := geomRadius / 2
  set M : ℝ := 37
  have hη_pos : 0 < η := half_pos geomRadius_pos
  refine ⟨η, M, hη_pos, by norm_num [M], fun h δ hδ0 _ v p θ R f hBR hR hf ↦ ?_⟩
  set ε : ℝ := min (η * δ / 2) (Real.sqrt δ)
  have hε_pos : 0 < ε := lt_min (by positivity) (Real.sqrt_pos.mpr hδ0)
  have hR_small : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖R x t‖ < geomRadius * δ := fun x t ht ↦ by
    have h1 : ‖R x t‖ ≤ η * δ :=
      (norm_le_stSupNorm hBR.smooth_R.continuous_uncurry x ht).trans hR
    have hpos : 0 < geomRadius * δ := mul_pos geomRadius_pos hδ0
    linarith [show η * δ = geomRadius * δ / 2 by simp only [η]; ring]
  have hB_bd : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * Real.sqrt 2 * ‖f x t‖ / Real.sqrt δ ≤ Real.sqrt δ := fun x t ht ↦ by
    have hf_le : ‖f x t‖ ≤ η * δ :=
      (norm_le_stSupNorm hBR.smooth_f.continuous_uncurry x ht).trans hf
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
    have hcoef : 2 * Real.sqrt 2 * η ≤ 1 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hη_val : η = 1 / 32 := by simp only [η, geomRadius_def]; norm_num
      rw [hη_val]; linarith
    rw [div_le_iff₀ hsq_pos, Real.mul_self_sqrt hδ0.le]
    calc 2 * Real.sqrt 2 * ‖f x t‖
        ≤ 2 * Real.sqrt 2 * (η * δ) := mul_le_mul_of_nonneg_left hf_le (by positivity)
      _ = (2 * Real.sqrt 2 * η) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hcoef hδ0.le
      _ = δ := one_mul δ
  obtain ⟨v', p', θ', R', f', hBR', hR', hf', hv', hθ', hp', _⟩ :=
    six_step_iteration hBR (ρ := fun _ ↦ δ) contDiffOn_const (fun _ _ ↦ hδ0) hR_small hε_pos
      (A_bd := Real.sqrt δ) (B_bd := Real.sqrt δ) (fun _ _ ↦ le_rfl) hB_bd
  have hε1 : ε ≤ η * δ / 2 := min_le_left _ _
  have hε2 : ε ≤ Real.sqrt δ := min_le_right _ _
  refine ⟨v', p', θ', R', f', hBR', hR'.trans hε1, hf'.trans hε1, ?_, ?_, ?_⟩
  · simp only [M]; linarith
  · simp only [M]; linarith
  · simp only [M]; linarith [Real.sqrt_nonneg δ]

end Papers.arxiv_1511_03448
