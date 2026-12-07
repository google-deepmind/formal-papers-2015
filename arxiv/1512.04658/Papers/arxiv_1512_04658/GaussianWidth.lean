module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "An Improved Global
   Risk Bound in Concave Regression", arXiv:1512.04658, https://arxiv.org/abs/1512.04658. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1512_04658.Defs

import PaperLib.Statistics.Nonparametric.ConvexProjection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1512_04658.EntropyAndChaining
import Papers.arxiv_1512_04658.TruncationPeeling

/-!
# Localized Gaussian Width Bounds for Concave Sequences

Localized Gaussian supremum bounds for monotone and general discrete concave sequences in
Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave Regression"*
([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658)):

1. **Fixed-mode localized Gaussian supremum for monotone concave sequences** (Lemma 3.5 and
   Remark 3.3): combining the truncation residual bound (`t ^ 2 / 8`) with Dudley chaining on
   `truncatedCandidateSet`, the three-piece concave metric entropy bound (Lemma 3.4), and
   polynomial Young absorption yields the uniform-in-mode bound
   `C σ (V(θ^*) + σ)^{1/4} n^{1/8} t^{3/4} + 2 σ √(2 log(n + 2)) t + t^2 / 8` for both
   nondecreasing and nonincreasing concave `θ^*`.
2. **Full-cone localized Gaussian supremum for monotone concave sequences** (Lemma 3.6): taking the
   maximum over the `n` mode cones `modeConcaveCone n k` via Gaussian Lipschitz concentration
   (Theorem 3.2, second Appendix lemma), the sub-Gaussian finite-maximum bound (first Appendix
   lemma), and Young absorption of the `σ √(log(n + 2)) t` term eliminates the mode-index
   restriction for both nondecreasing and nonincreasing concave `θ^*`.
3. **Global localized Gaussian width for arbitrary concave sequences** (Proposition 3.1) and
   **localization fixed-point radius** (`conv7.tex` line 433): splitting any
   `θ^* ∈ concaveCone n` at a mode index `k` into a nondecreasing prefix and nonincreasing suffix
   yields `f_{θ^*}(t) ≤ C σ ((V(θ^*) + σ)^{1/4} n^{1/8} t^{3/4} + √(log n) t) + t^2 / 4`, which
   is bounded by `s^2 / 2` at `s = (C₀ σ (V(θ^*) + σ)^{1/4} n^{1/8})^{4/5}`.

## Main declarations

- `Papers.arxiv_1512_04658.gaussSupSet_modeConcaveCone_le_of_monotone`
- `Papers.arxiv_1512_04658.gaussSupSet_modeConcaveCone_le_of_antitone`
- `Papers.arxiv_1512_04658.gaussSupFun_le_of_monotone`
- `Papers.arxiv_1512_04658.gaussSupFun_le_of_antitone`
- `Papers.arxiv_1512_04658.gaussSupFun_le_of_monotone_or_antitone`
- `Papers.arxiv_1512_04658.gaussSupFun_le`
- `Papers.arxiv_1512_04658.exists_const_gaussSupFun_le_half_sq`

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`):
- Subsection 3.1: Proposition 3.1 (lines 404--409) and localization radius `s` (line 433).
- Subsection 3.2: Lemma 3.5 (lines 541--546), Remark 3.3 (lines 553--555), Lemma 3.6
  (lines 790--817; linear-in-`σ` form matching line 814 and Proposition 3.1 documented in
  `README.md`), and Proof of Proposition 3.1 (lines 821--837).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_1512_04658

/-! ### 1. Fixed-mode localized Gaussian supremum for monotone concave sequences -/

section FixedModeGaussianWidth

private lemma integrable_sSup_inner_sub_modeConcaveCone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (k : Fin n) (θstar : EuclideanSpace ℝ (Fin n)) {t σ : ℝ}
    (ht : 0 ≤ t) (hσ : 0 ≤ σ) {z : Ω → EuclideanSpace ℝ (Fin n)}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Integrable (fun ω ↦ sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) ''
      (modeConcaveCone n k ∩ Metric.closedBall θstar t))) P := by
  have hl := lipschitzWith_localizedSup_closed (modeConcaveCone n k) θstar ht
  exact ProbabilityTheory.integrable_of_lipschitzWith_gaussianCoord hσ hindep hlaw hl

private theorem gaussSupSet_modeConcaveCone_le_of_monotone_sixteen.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (k : Fin n)
      {θstar : EuclideanSpace ℝ (Fin n)}, θstar ∈ concaveCone n → Monotone θstar.ofLp →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupSet P z (modeConcaveCone n k) θstar t ≤
          C * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t + t ^ 2 / 16 := by
  obtain ⟨C₃, hC₃_pos, hent⟩ := exists_log_coveringNumber_boundedThreePieceConcaveCone_le
  refine ⟨144 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ), by positivity,
    fun n hn k θstar hθstar hmono t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hV_nn : 0 ≤ vecRange θstar := vecRange_nonneg θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_coord : ∀ i : Fin n, ∀ᵐ ω ∂P, (z ω).ofLp i = 0 := fun i ↦ by
      have habs := integral_abs_coord_le le_rfl hlaw i
      have heq0 : ∫ ω, |(z ω).ofLp i| ∂P = 0 :=
        le_antisymm habs.2 (integral_nonneg fun _ ↦ abs_nonneg _)
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) habs.1).mp heq0).mono
        fun ω hω ↦ abs_eq_zero.mp hω
    have hae_z : ∀ᵐ ω ∂P, z ω = 0 :=
      (ae_all_iff.mpr hae_coord).mono fun ω hω ↦ by ext i; exact hω i
    have hzero_sSup : ∀ S : Set (EuclideanSpace ℝ (Fin n)),
        sSup ((fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) '' S) = 0 := fun S ↦ by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Set.Nonempty.image_const hne, csSup_singleton]
    rw [gaussSupSet_def,
      integral_congr_ae (hae_z.mono fun ω hω ↦ by
        simp only [hω, inner_zero_left]
        exact hzero_sSup _),
      integral_zero]
    positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L : ℝ := 256 * σ
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hsplit := gaussSupSet_modeConcaveCone_le_add_truncatedCandidateSet hn k hθstar hmono
    hL_nn ht hσ_pos.le hindep hlaw
  have hterm1 : ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
      (modeConcaveCone n k ∩ Metric.closedBall θstar t)) ∂P ≤ t ^ 2 / 16 :=
    integral_sSup_inner_sub_truncateSeq_le_div_sixteen hn k hmono ht hσ_pos hindep hlaw
  set A' := truncatedCandidateSet hn θstar L t
  have hterm2 : ∫ ω, sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A') ∂P ≤
      144 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) *
        (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
      24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hsub0 : A' ⊆ {θstar} := fun θ hθ ↦ by
        rw [Set.mem_singleton_iff, ← sub_eq_zero]
        exact norm_le_zero_iff.mp hθ.2.2.2
      have hpt0 : ∀ ω, sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A') = 0 := fun ω ↦ by
        have himg : (fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A' ⊆ {(0 : ℝ)} := by
          rintro _ ⟨θ', hθ', rfl⟩
          dsimp only
          rw [hsub0 hθ', sub_self, inner_zero_right, Set.mem_singleton_iff]
        exact le_antisymm
          (csSup_le ⟨0, ⟨θstar, self_mem_truncatedCandidateSet hn hθstar hmono hL_nn le_rfl,
            by simp⟩⟩ fun y hy ↦ by rw [Set.mem_singleton_iff.mp (himg hy)])
          (le_csSup ⟨0, fun y hy ↦ by rw [Set.mem_singleton_iff.mp (himg hy)]⟩
            ⟨θstar, self_mem_truncatedCandidateSet hn hθstar hmono hL_nn le_rfl, by simp⟩)
      simp [hpt0]
    · have hL_pos : 0 < L := by dsimp only [L]; positivity
      set B : ℝ := vecRange θstar / 2 + L
      have hB_pos : 0 < B := by dsimp only [B]; linarith
      set c : EuclideanSpace ℝ (Fin n) :=
        ((θstar.ofLp ⟨0, hn⟩ + θstar.ofLp ⟨n - 1, by omega⟩) / 2) • onesVec n
      have hA'_sub : A' ⊆ (fun u ↦ u + c) '' boundedThreePieceConcaveCone n B :=
        truncatedCandidateSet_subset_shift_boundedThreePieceConcaveCone hn hmono L t
      have hdiam : Metric.diam A' ≤ 2 * t := diam_truncatedCandidateSet_le hn θstar L ht
      have hdud := expected_sSup_inner_sub_le_dudley
        (isBounded_truncatedCandidateSet hn θstar L t)
        (self_mem_truncatedCandidateSet hn hθstar hmono hL_nn ht) hσ_pos.le hindep hlaw
      let intFn : ℝ → ℝ := fun ε ↦
        √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) A').toNat : ℝ))
      set A_coef : ℝ := √2 * C₃ * (n : ℝ) ^ (1 / 4 : ℝ) * √B
      set B_coef : ℝ := 2 * Real.log ((n : ℝ) + 2)
      have hA_nn : 0 ≤ A_coef := by dsimp only [A_coef]; positivity
      have hB_nn : 0 ≤ B_coef := by
        dsimp only [B_coef]
        exact mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
      let domFn : ℝ → ℝ := fun ε ↦ √(A_coef / √ε + B_coef)
      have hpt_le : ∀ ε ∈ Set.Ioc (0 : ℝ) (2 * t), intFn ε ≤ domFn ε := fun ε hε ↦ by
        have hε_pos : 0 < ε := hε.1
        have hnn_eq : Real.toNNReal ε = (⟨ε, hε_pos.le⟩ : ℝ≥0) :=
          Subtype.ext (Real.coe_toNNReal ε hε_pos.le)
        have hhalf_eq : Real.toNNReal ε / 2 = ⟨ε / 2, (half_pos hε_pos).le⟩ := by
          ext; simp [Real.coe_toNNReal ε hε_pos.le]; rfl
        obtain ⟨hfin_K3, hlog_K3⟩ := hent n hn B (ε / 2) hB_pos (half_pos hε_pos)
        have hcov_mono : Metric.coveringNumber (⟨ε, hε_pos.le⟩ : ℝ≥0) A' ≤
            Metric.coveringNumber ⟨ε / 2, (half_pos hε_pos).le⟩
              (boundedThreePieceConcaveCone n B) := by
          calc Metric.coveringNumber (⟨ε, hε_pos.le⟩ : ℝ≥0) A'
              = Metric.coveringNumber (Real.toNNReal ε) A' := by rw [← hnn_eq]
            _ ≤ Metric.coveringNumber (Real.toNNReal ε / 2)
                  ((fun u ↦ u + c) '' boundedThreePieceConcaveCone n B) :=
                Metric.coveringNumber_subset_le hA'_sub
            _ = Metric.coveringNumber (Real.toNNReal ε / 2)
                  (boundedThreePieceConcaveCone n B) :=
                (isometry_add_right c).coveringNumber_image
            _ = Metric.coveringNumber ⟨ε / 2, (half_pos hε_pos).le⟩
                  (boundedThreePieceConcaveCone n B) := by rw [hhalf_eq]
        have hto_le : ((Metric.coveringNumber (⟨ε, hε_pos.le⟩ : ℝ≥0) A').toNat : ℝ) ≤
            ((Metric.coveringNumber ⟨ε / 2, (half_pos hε_pos).le⟩
              (boundedThreePieceConcaveCone n B)).toNat : ℝ) := by
          exact_mod_cast ENat.toNat_le_toNat hcov_mono hfin_K3.ne
        have hlog_le : Real.log ((Metric.coveringNumber (⟨ε, hε_pos.le⟩ : ℝ≥0) A').toNat : ℝ) ≤
            A_coef / √ε + B_coef := by
          have hlog_nonpos_or :
              Real.log ((Metric.coveringNumber (⟨ε, hε_pos.le⟩ : ℝ≥0) A').toNat : ℝ) ≤
                Real.log ((Metric.coveringNumber ⟨ε / 2, (half_pos hε_pos).le⟩
                  (boundedThreePieceConcaveCone n B)).toNat : ℝ) := by
            rcases Nat.eq_zero_or_pos
                (Metric.coveringNumber (⟨ε, hε_pos.le⟩ : ℝ≥0) A').toNat with h0 | hp
            · rw [h0, Nat.cast_zero, Real.log_zero]
              exact Real.log_natCast_nonneg _
            · exact Real.log_le_log (by exact_mod_cast hp) hto_le
          have hdiv_eq : C₃ * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / (ε / 2)) = A_coef / √ε := by
            dsimp only [A_coef]
            rw [show B / (ε / 2) = 2 * (B / ε) by ring, Real.sqrt_mul (by norm_num),
              Real.sqrt_div hB_pos.le]
            ring
          linarith
        dsimp only [intFn, domFn]
        rw [hnn_eq]
        exact Real.sqrt_le_sqrt hlog_le
      have hint_int : IntegrableOn intFn (Set.Ioc (0 : ℝ) (2 * t)) :=
        ProbabilityTheory.integrableOn_dudleyEntropyIntegrand_of_isBounded
          (isBounded_truncatedCandidateSet hn θstar L t) (2 * t)
      have hdom_int : IntegrableOn domFn (Set.Ioc (0 : ℝ) (2 * t)) := by
        have hr1 : IntegrableOn (fun ε : ℝ ↦ √A_coef * ε ^ (-(1 / 4 : ℝ))) (Set.Ioc 0 (2 * t)) :=
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * t)
            (by norm_num : (-1 : ℝ) < -(1 / 4))).1).const_mul _
        have hr2 : IntegrableOn (fun _ : ℝ ↦ √B_coef) (Set.Ioc 0 (2 * t)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        refine Integrable.mono' (hr1.add hr2)
          (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
          ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
        · refine ContinuousOn.sqrt (ContinuousOn.add ?_ continuousOn_const)
          exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun ε hε ↦
            (Real.sqrt_pos.mpr hε.1).ne'
        · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hsubadd : √(A_coef / √ε + B_coef) ≤ √(A_coef / √ε) + √B_coef := by
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt hB_nn]
            nlinarith [mul_nonneg (Real.sqrt_nonneg (A_coef / √ε)) (Real.sqrt_nonneg B_coef)]
          have hsq_rt : √(A_coef / √ε) = √A_coef * ε ^ (-(1 / 4 : ℝ)) := by
            rw [Real.sqrt_div hA_nn, Real.sqrt_eq_rpow (√ε), Real.sqrt_eq_rpow ε,
              ← Real.rpow_mul hε.1.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
              div_eq_mul_inv, ← Real.rpow_neg hε.1.le]
          exact hsubadd.trans (by rw [hsq_rt]; rfl)
      have hint_le_dom : ∫ ε in Set.Ioc (0 : ℝ) (Metric.diam A'), intFn ε ≤
          ∫ ε in Set.Ioc (0 : ℝ) (2 * t), domFn ε :=
        (setIntegral_mono_set hint_int (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
          (MeasureTheory.ae_subset.mpr (by
            rw [Set.sdiff_eq_empty.mpr (Set.Ioc_subset_Ioc_right hdiam), measure_empty]))).trans
          (setIntegral_mono_on hint_int hdom_int measurableSet_Ioc hpt_le)
      have heval_dom : ∫ ε in Set.Ioc (0 : ℝ) (2 * t), domFn ε ≤
          6 * √A_coef * t ^ (3 / 4 : ℝ) + 2 * √B_coef * t := by
        have hraw := setIntegral_sqrt_div_sqrt_add_le hA_nn hB_nn ht_pos.le
        have h2rpow : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_one] at h2rpow
        have hfac_nn : 0 ≤ √A_coef * t ^ (3 / 4 : ℝ) := by positivity
        nlinarith
      have hsqrtA : √A_coef ≤ 2 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) *
          (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
        dsimp only [A_coef]
        have hrt2_le : √(√2) ≤ 2 := by
          rw [Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          have h2 : √2 ≤ 2 := by
            rw [Real.sqrt_le_iff]; norm_num
          linarith
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity),
          Real.sqrt_eq_rpow ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hn_pos.le,
          show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num,
          Real.sqrt_eq_rpow (√B), Real.sqrt_eq_rpow B, ← Real.rpow_mul hB_pos.le,
          show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
        have hB_le : B ≤ 256 * (vecRange θstar + σ) := by
          dsimp only [B, L]; linarith
        have hBrpow : B ^ (1 / 4 : ℝ) ≤ (256 : ℝ) ^ (1 / 4 : ℝ) *
            (vecRange θstar + σ) ^ (1 / 4 : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by linarith)]
          exact Real.rpow_le_rpow hB_pos.le hB_le (by norm_num)
        have hfac1 : 0 ≤ √(√2) * √C₃ * (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
        have hfac2 : 0 ≤ √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) *
            (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
        calc √(√2) * √C₃ * (n : ℝ) ^ (1 / 8 : ℝ) * B ^ (1 / 4 : ℝ)
            ≤ (√(√2) * √C₃ * (n : ℝ) ^ (1 / 8 : ℝ)) *
                ((256 : ℝ) ^ (1 / 4 : ℝ) * (vecRange θstar + σ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hBrpow hfac1
          _ = √(√2) * (√C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) *
                (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ ≤ 2 * (√C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) *
                (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right hrt2_le hfac2
          _ = 2 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) *
                (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by ring
      have hfac2 : 0 ≤ 72 * σ * t ^ (3 / 4 : ℝ) := by positivity
      have h12_le : 12 * σ * ∫ ε in Set.Ioc (0 : ℝ) (Metric.diam A'), intFn ε ≤
          144 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) *
            (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by
        calc 12 * σ * ∫ ε in Set.Ioc (0 : ℝ) (Metric.diam A'), intFn ε
            ≤ 12 * σ * (6 * √A_coef * t ^ (3 / 4 : ℝ) + 2 * √B_coef * t) :=
              mul_le_mul_of_nonneg_left (hint_le_dom.trans heval_dom) (by positivity)
          _ = 72 * σ * t ^ (3 / 4 : ℝ) * √A_coef +
                24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by dsimp only [B_coef]; ring
          _ ≤ 72 * σ * t ^ (3 / 4 : ℝ) *
                (2 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) *
                  (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) +
                24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by
              gcongr
          _ = 144 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) *
                (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
              24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by ring
      exact hdud.trans h12_le
  calc gaussSupSet P z (modeConcaveCone n k) θstar t
      ≤ ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - truncateSeq hn θstar L θ⟫_ℝ) ''
            (modeConcaveCone n k ∩ Metric.closedBall θstar t)) ∂P +
          ∫ ω, sSup ((fun θ' ↦ ⟪z ω, θ' - θstar⟫_ℝ) '' A') ∂P := hsplit
    _ ≤ t ^ 2 / 16 +
          (144 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) *
            (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t) := add_le_add hterm1 hterm2
    _ = 144 * √C₃ * (256 : ℝ) ^ (1 / 4 : ℝ) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) *
          (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
        24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t + t ^ 2 / 16 := by ring

/-- **Fixed-mode localized Gaussian supremum for nondecreasing concave sequences (Lemma 3.5):**
There exists a universal constant `C > 0` such that for every `0 < n`, `k : Fin n`, nondecreasing
`θstar ∈ concaveCone n`, `0 ≤ t`, `0 ≤ σ`, and Gaussian vector `z` with independent `N(0, σ ^ 2)`
coordinates,
`gaussSupSet P z (modeConcaveCone n k) θstar t ≤`
`C * σ * (vecRange θstar + σ) ^ (1 / 4) * n ^ (1 / 8) * t ^ (3 / 4) +`
`2 * σ * √(2 * log (n + 2)) * t + t ^ 2 / 8`. -/
theorem gaussSupSet_modeConcaveCone_le_of_monotone.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (k : Fin n)
      {θstar : EuclideanSpace ℝ (Fin n)}, θstar ∈ concaveCone n → Monotone θstar.ofLp →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupSet P z (modeConcaveCone n k) θstar t ≤
          C * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            2 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t + t ^ 2 / 8 := by
  obtain ⟨C₁, hC₁_pos, h16⟩ := gaussSupSet_modeConcaveCone_le_of_monotone_sixteen.{u}
  obtain ⟨C₂, hC₂_pos, habs⟩ := exists_mul_sqrt_log_add_two_mul_le (K := 22) (by norm_num)
  refine ⟨C₁ + C₂, by positivity,
    fun n hn k θstar hθstar hmono t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have h1 := h16 n hn k hθstar hmono ht hσ hindep hlaw
  have h2 := habs n hn (vecRange θstar) σ t (vecRange_nonneg θstar) hσ ht
  have hdist : (C₁ + C₂) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
      t ^ (3 / 4 : ℝ) =
      C₁ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
      C₂ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) := by
    ring
  linarith

private lemma gaussSupSet_revEquiv_modeConcaveCone_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (z : Ω → EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gaussSupSet P (fun ω ↦ revEquiv n (z ω)) (modeConcaveCone n (Fin.rev k)) (revEquiv n θstar)
        t =
      gaussSupSet P z (modeConcaveCone n k) θstar t := by
  simp only [gaussSupSet_def]
  refine integral_congr_ae (.of_forall fun ω ↦ congrArg sSup ?_)
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, ⟨hφ_cone, hφ_ball⟩, rfl⟩
    refine ⟨revEquiv n φ, ⟨?_, ?_⟩, ?_⟩
    · exact revEquiv_mem_modeConcaveCone_iff.mpr hφ_cone
    · rw [← LinearIsometryEquiv.norm_map (revEquiv n), LinearIsometryEquiv.map_sub,
        revEquiv_revEquiv]
      exact hφ_ball
    · calc ⟪z ω, revEquiv n φ - θstar⟫_ℝ
          = ⟪revEquiv n (z ω), revEquiv n (revEquiv n φ - θstar)⟫_ℝ :=
            (LinearIsometryEquiv.inner_map_map (revEquiv n) _ _).symm
        _ = ⟪revEquiv n (z ω), φ - revEquiv n θstar⟫_ℝ := by
            rw [LinearIsometryEquiv.map_sub, revEquiv_revEquiv]
  · rintro ⟨θ, ⟨hθ_cone, hθ_ball⟩, rfl⟩
    refine ⟨revEquiv n θ, ⟨revEquiv_mem_modeConcaveCone_iff.mpr (by simpa using hθ_cone), ?_⟩, ?_⟩
    · rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      exact hθ_ball
    · rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.inner_map_map]

/-- **Fixed-mode localized Gaussian supremum for nonincreasing concave sequences (Remark 3.3):**
By coordinate reversal symmetry (`revEquiv n`), the fixed-mode localized bound in Lemma 3.5
holds verbatim when `θstar` is concave and nonincreasing. -/
theorem gaussSupSet_modeConcaveCone_le_of_antitone.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (k : Fin n)
      {θstar : EuclideanSpace ℝ (Fin n)}, θstar ∈ concaveCone n → Antitone θstar.ofLp →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupSet P z (modeConcaveCone n k) θstar t ≤
          C * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            2 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t + t ^ 2 / 8 := by
  obtain ⟨C, hC_pos, hmono_bd⟩ := gaussSupSet_modeConcaveCone_le_of_monotone.{u}
  refine ⟨C, hC_pos, fun n hn k θstar hθstar hanti t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hindep_rev : ProbabilityTheory.iIndepFun (fun i ω ↦ (revEquiv n (z ω)).ofLp i) P := by
    simpa [revEquiv_ofLp] using hindep.precomp Fin.rev_injective
  have hlaw_rev : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (revEquiv n (z ω)).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := fun i ↦ hlaw (Fin.rev i)
  rw [← gaussSupSet_revEquiv_modeConcaveCone_eq z k θstar t, ← vecRange_revEquiv θstar]
  exact hmono_bd n hn (Fin.rev k) (revEquiv_mem_concaveCone_iff.mpr hθstar)
    (monotone_revEquiv_ofLp_iff.mpr hanti) ht hσ hindep_rev hlaw_rev

end FixedModeGaussianWidth

/-! ### 2. Full-cone localized Gaussian supremum for monotone and general concave sequences -/

section FullConeGaussianWidth

private lemma sqrt_two_log_add_sqrt_two_pi_le {n : ℕ} (hn : 0 < n) :
    √(2 * Real.log (n : ℝ)) + √(2 * Real.pi) ≤ 3 * √(2 * Real.log ((n : ℝ) + 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq1 : √(2 * Real.log (n : ℝ)) ≤ √(2 * Real.log ((n : ℝ) + 2)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hexp2 : Real.exp 2 < 9 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ < 3 * 3 := mul_lt_mul'' he1 he1 (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = 9 := by norm_num
  have hlog3 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h2 : (2 : ℝ) ≤ Real.log 9 := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp2.le
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 : Real.log 3 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hpi : 2 * Real.pi ≤ 4 * (2 * Real.log ((n : ℝ) + 2)) := by
    linarith [Real.pi_lt_four]
  have hsq2 : √(2 * Real.pi) ≤ 2 * √(2 * Real.log ((n : ℝ) + 2)) := by
    calc √(2 * Real.pi) ≤ √(4 * (2 * Real.log ((n : ℝ) + 2))) := Real.sqrt_le_sqrt hpi
      _ = √4 * √(2 * Real.log ((n : ℝ) + 2)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * √(2 * Real.log ((n : ℝ) + 2)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma gaussSupFun_revEquiv_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (z : Ω → EuclideanSpace ℝ (Fin n)) (θstar : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gaussSupFun P (fun ω ↦ revEquiv n (z ω)) (revEquiv n θstar) t =
      gaussSupFun P z θstar t := by
  have hrev2 : ∀ u : EuclideanSpace ℝ (Fin n), revEquiv n (revEquiv n u) = u := fun u ↦ by
    ext i; simp
  simp only [gaussSupFun_def, gaussSupSet_def]
  refine integral_congr_ae (.of_forall fun ω ↦ congrArg sSup ?_)
  ext y
  simp only [Set.mem_image, Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, ⟨hφ_cone, hφ_ball⟩, rfl⟩
    refine ⟨revEquiv n φ, ⟨revEquiv_mem_concaveCone_iff.mpr hφ_cone, ?_⟩, ?_⟩
    · rw [← LinearIsometryEquiv.norm_map (revEquiv n), LinearIsometryEquiv.map_sub, hrev2]
      exact hφ_ball
    · calc ⟪z ω, revEquiv n φ - θstar⟫_ℝ
          = ⟪revEquiv n (z ω), revEquiv n (revEquiv n φ - θstar)⟫_ℝ :=
            (LinearIsometryEquiv.inner_map_map (revEquiv n) _ _).symm
        _ = ⟪revEquiv n (z ω), φ - revEquiv n θstar⟫_ℝ := by
            rw [LinearIsometryEquiv.map_sub, hrev2]
  · rintro ⟨θ, ⟨hθ_cone, hθ_ball⟩, rfl⟩
    refine ⟨revEquiv n θ, ⟨revEquiv_mem_concaveCone_iff.mpr (by simpa using hθ_cone), ?_⟩, ?_⟩
    · rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      exact hθ_ball
    · rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.inner_map_map]

/-- **Full-cone localized Gaussian supremum for nondecreasing concave sequences (Lemma 3.6):**
There exists a universal constant `C > 0` such that for all `0 < n`, nondecreasing
`θstar ∈ concaveCone n`, `0 ≤ t`, `0 ≤ σ`, and Gaussian vector `z` with independent `N(0, σ ^ 2)`
coordinates,
`gaussSupFun P z θstar t ≤`
`C * σ * ((vecRange θstar + σ) ^ (1 / 4) * n ^ (1 / 8) * t ^ (3 / 4) + √(log n) * t)`
`  + t ^ 2 / 8`. -/
theorem gaussSupFun_le_of_monotone.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n → Monotone θstar.ofLp →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupFun P z θstar t ≤
          C * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
            t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) + t ^ 2 / 8 := by
  obtain ⟨C₁, hC₁_pos, hmode⟩ := gaussSupSet_modeConcaveCone_le_of_monotone_sixteen.{u}
  obtain ⟨C₂, hC₂_pos, habs⟩ := exists_mul_sqrt_log_add_two_mul_le (K := 30) (by norm_num)
  refine ⟨C₁ + C₂, by positivity,
    fun n hn θstar hθstar hmono t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hV_nn : 0 ≤ vecRange θstar := vecRange_nonneg θstar
  have hlog_nn : 0 ≤ √(Real.log (n : ℝ)) := Real.sqrt_nonneg _
  suffices hpure : gaussSupFun P z θstar t ≤
      (C₁ + C₂) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + t ^ 2 / 8 by
    have hextra : 0 ≤ (C₁ + C₂) * σ * (√(Real.log (n : ℝ)) * t) := by positivity
    calc gaussSupFun P z θstar t
        ≤ (C₁ + C₂) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
            t ^ (3 / 4 : ℝ) + t ^ 2 / 8 := hpure
      _ ≤ (C₁ + C₂) * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
            t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) + t ^ 2 / 8 := by
          have hmul : (C₁ + C₂) * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) *
              (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) =
              (C₁ + C₂) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
                t ^ (3 / 4 : ℝ) + (C₁ + C₂) * σ * (√(Real.log (n : ℝ)) * t) := by ring
          linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hsub0 : concaveCone n ∩ Metric.closedBall θstar 0 ⊆ {θstar} := fun θ hθ ↦ by
      rw [Set.mem_singleton_iff, ← sub_eq_zero, ← norm_le_zero_iff, ← dist_eq_norm,
        ← Metric.mem_closedBall]
      exact hθ.2
    have hpt0 : ∀ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) ''
        (concaveCone n ∩ Metric.closedBall θstar 0)) = 0 := fun ω ↦ by
      have himg : (fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) ''
          (concaveCone n ∩ Metric.closedBall θstar 0) ⊆ {(0 : ℝ)} := by
        rintro _ ⟨θ, hθ, rfl⟩
        dsimp only
        rw [hsub0 hθ, sub_self, inner_zero_right, Set.mem_singleton_iff]
      exact le_antisymm
        (csSup_le ⟨0, ⟨θstar, ⟨hθstar, Metric.mem_closedBall_self le_rfl⟩, by simp⟩⟩
          fun y hy ↦ by rw [Set.mem_singleton_iff.mp (himg hy)])
        (le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
          ⟨θstar, ⟨hθstar, Metric.mem_closedBall_self le_rfl⟩, by simp⟩)
    rw [gaussSupFun_def, gaussSupSet_def, integral_congr_ae (.of_forall hpt0), integral_zero]
    positivity
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · have hdud := expected_sSup_inner_sub_le_dudley
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        (⟨hθstar, Metric.mem_closedBall_self ht_pos.le⟩ :
          θstar ∈ concaveCone n ∩ Metric.closedBall θstar t)
        le_rfl hindep hlaw
      rw [gaussSupFun_def, gaussSupSet_def]
      calc ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) ''
            (concaveCone n ∩ Metric.closedBall θstar t)) ∂P
          ≤ 0 := by simpa using hdud
        _ ≤ _ := by positivity
    · let X : Fin n → Ω → ℝ := fun k ω ↦
        sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' (modeConcaveCone n k ∩ Metric.closedBall θstar t))
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hpt_eq : ∀ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) ''
          (concaveCone n ∩ Metric.closedBall θstar t)) =
          Finset.univ.sup' hne_fin (fun k ↦ X k ω) := fun ω ↦ by
        refine le_antisymm (csSup_le
            ⟨0, ⟨θstar, ⟨hθstar, Metric.mem_closedBall_self ht_pos.le⟩, by simp⟩⟩ ?_)
          (Finset.sup'_le _ _ fun k _ ↦ ?_)
        · rintro _ ⟨θ, ⟨hθ_cone, hθ_ball⟩, rfl⟩
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ((iUnion_modeConcaveCone hn).symm ▸ hθ_cone)
          have hle_k : ⟪z ω, θ - θstar⟫_ℝ ≤ X k ω :=
            le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _) ⟨θ, ⟨hk, hθ_ball⟩, rfl⟩
          exact hle_k.trans (Finset.le_sup' (fun j ↦ X j ω) (Finset.mem_univ k))
        · set Sk := modeConcaveCone n k ∩ Metric.closedBall θstar t
          rcases Sk.eq_empty_or_nonempty with he | hne_k
          · dsimp only [X, Sk] at *
            rw [he, Set.image_empty, Real.sSup_empty]
            exact le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
              ⟨θstar, ⟨hθstar, Metric.mem_closedBall_self ht_pos.le⟩, by simp⟩
          · exact csSup_le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _) (hne_k.image _)
              (Set.image_mono (Set.inter_subset_inter_left _ fun _ h ↦ h.1))
      have hInt : ∀ k : Fin n, Integrable (X k) P := fun k ↦
        integrable_sSup_inner_sub_modeConcaveCone k θstar ht_pos.le hσ_pos.le hindep hlaw
      have htail : ∀ k : Fin n, ∀ x : ℝ, 0 ≤ x →
          P.real {ω | ∫ ω', X k ω' ∂P + (σ * t) * x ≤ X k ω} ≤ Real.exp (-x ^ 2 / 2) := by
        intro k x hx
        have hlip := lipschitzWith_localizedSup_closed (modeConcaveCone n k) θstar ht_pos.le
        have hL_pos : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht_pos
        have hg := measureReal_sub_integral_ge_le_gaussian hσ_pos hindep hlaw hL_pos hlip
          (mul_nonneg ht_pos.le hx)
        have hcoe : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht_pos.le
        rw [hcoe] at hg
        have hexp_eq : -(t * x) ^ 2 / (2 * t ^ 2) = -x ^ 2 / 2 := by
          field_simp [ht_pos.ne']
        rw [hexp_eq] at hg
        simpa [X, mul_assoc] using hg
      have hmax_le := integral_sup'_fin_le_of_subgaussian_tail hn hInt (a := σ * t)
        (by positivity) htail
      change ∫ ω, Finset.univ.sup' hne_fin (fun k ↦ X k ω) ∂P ≤
        Finset.univ.sup' hne_fin (fun k ↦ ∫ ω, X k ω ∂P) +
          2 * (σ * t) * (√(2 * Real.log (n : ℝ)) + √(2 * Real.pi)) at hmax_le
      have hsup_mean : Finset.univ.sup' hne_fin (fun k ↦ ∫ ω, X k ω ∂P) ≤
          C₁ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t + t ^ 2 / 16 :=
        Finset.sup'_le _ _ fun k _ ↦ hmode n hn k hθstar hmono ht_pos.le hσ_pos.le hindep hlaw
      have hlog_term : 2 * (σ * t) * (√(2 * Real.log (n : ℝ)) + √(2 * Real.pi)) ≤
          6 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by
        have hsq := sqrt_two_log_add_sqrt_two_pi_le hn
        have hst : 0 ≤ 2 * (σ * t) := by positivity
        calc 2 * (σ * t) * (√(2 * Real.log (n : ℝ)) + √(2 * Real.pi))
            ≤ 2 * (σ * t) * (3 * √(2 * Real.log ((n : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left hsq hst
          _ = 6 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by ring
      have hyoung := habs n hn (vecRange θstar) σ t hV_nn hσ_pos.le ht_pos.le
      rw [gaussSupFun_def, gaussSupSet_def, integral_congr_ae (.of_forall hpt_eq)]
      have hsum30 : 24 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t +
          6 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t =
          30 * σ * √(2 * Real.log ((n : ℝ) + 2)) * t := by ring
      have ht_eighth : t ^ 2 / 16 + t ^ 2 / 16 = t ^ 2 / 8 := by ring
      have hdist_c : (C₁ + C₂) * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
          t ^ (3 / 4 : ℝ) =
          C₁ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
            t ^ (3 / 4 : ℝ) +
          C₂ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
            t ^ (3 / 4 : ℝ) := by
        ring
      linarith

/-- **Full-cone localized Gaussian supremum for nonincreasing concave sequences (Lemma 3.6):**
By coordinate reversal symmetry (`revEquiv n`), `gaussSupFun_le_of_monotone` applies verbatim with
the same universal constant when `θstar` is nonincreasing and concave. -/
theorem gaussSupFun_le_of_antitone.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n → Antitone θstar.ofLp →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupFun P z θstar t ≤
          C * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            √(Real.log (n : ℝ)) * t) + t ^ 2 / 8 := by
  obtain ⟨C, hC_pos, hmono_bd⟩ := gaussSupFun_le_of_monotone.{u}
  refine ⟨C, hC_pos, fun n hn θstar hθstar hanti t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hindep_rev : ProbabilityTheory.iIndepFun (fun i ω ↦ (revEquiv n (z ω)).ofLp i) P := by
    simpa [revEquiv_ofLp] using hindep.precomp Fin.rev_injective
  have hlaw_rev : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (revEquiv n (z ω)).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := fun i ↦ hlaw (Fin.rev i)
  rw [← gaussSupFun_revEquiv_eq z θstar t, ← vecRange_revEquiv θstar]
  exact hmono_bd n hn (revEquiv_mem_concaveCone_iff.mpr hθstar)
    (monotone_revEquiv_ofLp_iff.mpr hanti) ht hσ hindep_rev hlaw_rev

/-- **Full-cone localized Gaussian supremum for monotone concave sequences (Lemma 3.6):**
Combined statement covering any `θstar ∈ concaveCone n` that is either nondecreasing or
nonincreasing (`conv7.tex:790–795`). -/
theorem gaussSupFun_le_of_monotone_or_antitone.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n →
      (Monotone θstar.ofLp ∨ Antitone θstar.ofLp) →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupFun P z θstar t ≤
          C * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            √(Real.log (n : ℝ)) * t) + t ^ 2 / 8 := by
  obtain ⟨C₁, hC₁_pos, hmono⟩ := gaussSupFun_le_of_monotone.{u}
  obtain ⟨C₂, hC₂_pos, hanti⟩ := gaussSupFun_le_of_antitone.{u}
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂),
    fun n hn θstar hθstar hma t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  set X : ℝ := σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
    √(Real.log (n : ℝ)) * t)
  have hX_nn : 0 ≤ X := by
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hV : 0 ≤ vecRange θstar := vecRange_nonneg θstar
    dsimp only [X]; positivity
  rcases hma with hm | ha
  · have h := hmono n hn hθstar hm ht hσ hindep hlaw
    have hmul : C₁ * X ≤ max C₁ C₂ * X := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hX_nn
    linarith [show C₁ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) = C₁ * X by dsimp only [X]; ring,
      show max C₁ C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) = max C₁ C₂ * X by dsimp only [X]; ring]
  · have h := hanti n hn hθstar ha ht hσ hindep hlaw
    have hmul : C₂ * X ≤ max C₁ C₂ * X := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hX_nn
    linarith [show C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) = C₂ * X by dsimp only [X]; ring,
      show max C₁ C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) = max C₁ C₂ * X by dsimp only [X]; ring]

/-- **Global localized Gaussian width upper bound for concave sequences (Proposition 3.1):**
There exists a universal constant `C > 0` such that for every `0 < n`, `θstar ∈ concaveCone n`,
`0 ≤ t`, `0 ≤ σ`, and Gaussian vector `z` with independent `N(0, σ ^ 2)` coordinates,
`gaussSupFun P z θstar t ≤`
`C * σ * ((vecRange θstar + σ) ^ (1 / 4) * n ^ (1 / 8) * t ^ (3 / 4) + √(log n) * t)`
`  + t ^ 2 / 4`. -/
theorem gaussSupFun_le.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n →
      ∀ {t σ : ℝ}, 0 ≤ t → 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        gaussSupFun P z θstar t ≤
          C * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
            √(Real.log (n : ℝ)) * t) + t ^ 2 / 4 := by
  obtain ⟨C₁, hC₁_pos, hmono_bd⟩ := gaussSupFun_le_of_monotone.{u}
  obtain ⟨C₂, hC₂_pos, hanti_bd⟩ := gaussSupFun_le_of_antitone.{u}
  refine ⟨C₁ + C₂, by positivity,
    fun n hn θstar hθstar t σ ht hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hV_nn : 0 ≤ vecRange θstar := vecRange_nonneg θstar
  obtain ⟨k, hk_mode⟩ := Set.mem_iUnion.mp ((iUnion_modeConcaveCone hn).symm ▸ hθstar)
  obtain ⟨hup, hdown⟩ := unimodal_of_mem_modeConcaveCone hk_mode
  set m₁ : ℕ := k.1 + 1
  have hm₁_pos : 0 < m₁ := by dsimp only [m₁]; omega
  have hm₁_le : m₁ ≤ n := by dsimp only [m₁]; omega
  let θstar₁ : EuclideanSpace ℝ (Fin m₁) := subvec 0 m₁ (by omega) θstar
  have hθstar₁_cone : θstar₁ ∈ concaveCone m₁ := subvec_mem_concaveCone _ hθstar
  have hθstar₁_mono : Monotone θstar₁.ofLp := fun i j hij ↦
    hup (Fin.le_def.mpr (by simpa using hij)) (Fin.le_def.mpr (by dsimp [m₁] at *; omega))
  have hV₁ : vecRange θstar₁ ≤ vecRange θstar := vecRange_subvec_le 0 m₁ (by omega) θstar
  have hm₁_rpow : (m₁ : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m₁) (by exact_mod_cast hm₁_le) (by norm_num)
  have hlog₁ : √(Real.log (m₁ : ℝ)) ≤ √(Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hm₁_pos) (by exact_mod_cast hm₁_le))
  let z₁ : Ω → EuclideanSpace ℝ (Fin m₁) := fun ω ↦ subvec 0 m₁ (by omega) (z ω)
  have hindep₁ : ProbabilityTheory.iIndepFun (fun j ω ↦ (z₁ ω).ofLp j) P := by
    let emb : Fin m₁ → Fin n := fun j ↦ ⟨j.1, by omega⟩
    have hemb : Function.Injective emb := fun _ _ h ↦
      Fin.ext (by simpa [emb] using Fin.ext_iff.mp h)
    simpa [z₁, subvec_ofLp, emb] using hindep.precomp hemb
  have hlaw₁ : ∀ j : Fin m₁, ProbabilityTheory.HasLaw (fun ω ↦ (z₁ ω).ofLp j)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := fun j ↦ by
    simpa [z₁, subvec_ofLp] using hlaw ⟨j.1, by omega⟩
  have hbd₁ : gaussSupFun P z₁ θstar₁ t ≤
      C₁ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
        √(Real.log (n : ℝ)) * t) + t ^ 2 / 8 := by
    have hraw := hmono_bd m₁ hm₁_pos hθstar₁_cone hθstar₁_mono ht hσ hindep₁ hlaw₁
    have hVr : (vecRange θstar₁ + σ) ^ (1 / 4 : ℝ) ≤ (vecRange θstar + σ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith [vecRange_nonneg θstar₁]) (by linarith) (by norm_num)
    have hprod_le : (vecRange θstar₁ + σ) ^ (1 / 4 : ℝ) * (m₁ : ℝ) ^ (1 / 8 : ℝ) ≤
        (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
      mul_le_mul hVr hm₁_rpow (by positivity) (by positivity)
    have h1 : (vecRange θstar₁ + σ) ^ (1 / 4 : ℝ) * (m₁ : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) ≤
        (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hprod_le (by positivity)
    have h2 : √(Real.log (m₁ : ℝ)) * t ≤ √(Real.log (n : ℝ)) * t :=
      mul_le_mul_of_nonneg_right hlog₁ ht
    have hCσ : 0 ≤ C₁ * σ := by positivity
    linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCσ]
  rcases Nat.eq_zero_or_pos (n - m₁) with hm₂0 | hm₂_pos
  · have hsplit_le : gaussSupFun P z θstar t ≤ gaussSupFun P z₁ θstar₁ t := by
      simp only [gaussSupFun_def, gaussSupSet_def]
      refine integral_mono
        (ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
          (F := concaveCone n ∩ Metric.closedBall θstar t)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)
          ⟨hθstar, Metric.mem_closedBall_self ht⟩ hσ hindep hlaw)
        (ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
          (F := concaveCone m₁ ∩ Metric.closedBall θstar₁ t)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)
          ⟨hθstar₁_cone, Metric.mem_closedBall_self ht⟩ hσ hindep₁ hlaw₁) fun ω ↦ ?_
      refine csSup_le
        ⟨0, ⟨θstar, ⟨hθstar, Metric.mem_closedBall_self ht⟩, by simp⟩⟩ ?_
      rintro _ ⟨θ, ⟨hθ_cone, hθ_ball⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hθ_ball
      have h0_tail : subvec m₁ (n - m₁) (by omega) (θ - θstar) = 0 := by
        ext j; exact Fin.elim0 (hm₂0 ▸ j)
      have hinner_eq : ⟪z ω, θ - θstar⟫_ℝ = ⟪z₁ ω, subvec 0 m₁ (by omega) θ - θstar₁⟫_ℝ := by
        rw [inner_eq_inner_subvec_add m₁ hm₁_le, subvec_sub, h0_tail, inner_zero_right, add_zero]
      dsimp only
      rw [hinner_eq]
      refine le_csSup (bddAbove_inner_image_inter_closedBall (z₁ ω) (concaveCone m₁) θstar₁ t)
        ⟨subvec 0 m₁ (by omega) θ, ⟨subvec_mem_concaveCone _ hθ_cone, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖subvec 0 m₁ (by omega) θ - θstar₁‖
          = ‖subvec 0 m₁ (by omega) (θ - θstar)‖ := by rw [subvec_sub]
        _ ≤ ‖θ - θstar‖ := norm_subvec_le _ _ _ _
        _ ≤ t := hθ_ball
    have hC₂_nn : 0 ≤ C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) := by positivity
    have ht_nn : 0 ≤ t ^ 2 / 8 := by positivity
    have hdist : (C₁ + C₂) * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) =
        C₁ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          √(Real.log (n : ℝ)) * t) +
        C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          √(Real.log (n : ℝ)) * t) := by ring
    linarith
  · set m₂ : ℕ := n - m₁
    let θstar₂ : EuclideanSpace ℝ (Fin m₂) := subvec m₁ m₂ (by omega) θstar
    have hθstar₂_cone : θstar₂ ∈ concaveCone m₂ := subvec_mem_concaveCone _ hθstar
    have hθstar₂_anti : Antitone θstar₂.ofLp := fun i j hij ↦
      hdown (Fin.le_def.mpr (by dsimp [m₁]; omega)) (Fin.le_def.mpr (by simpa using hij))
    have hV₂ : vecRange θstar₂ ≤ vecRange θstar := vecRange_subvec_le m₁ m₂ (by omega) θstar
    have hm₂_le : m₂ ≤ n := by dsimp only [m₂]; omega
    have hm₂_rpow : (m₂ : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m₂) (by exact_mod_cast hm₂_le) (by norm_num)
    have hlog₂ : √(Real.log (m₂ : ℝ)) ≤ √(Real.log (n : ℝ)) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by exact_mod_cast hm₂_pos) (by exact_mod_cast hm₂_le))
    let z₂ : Ω → EuclideanSpace ℝ (Fin m₂) := fun ω ↦ subvec m₁ m₂ (by omega) (z ω)
    have hindep₂ : ProbabilityTheory.iIndepFun (fun j ω ↦ (z₂ ω).ofLp j) P := by
      let emb : Fin m₂ → Fin n := fun j ↦ ⟨m₁ + j.1, by omega⟩
      have hemb : Function.Injective emb := fun _ _ h ↦ by
        have hval := Fin.ext_iff.mp h
        dsimp [emb] at hval
        exact Fin.ext (by omega)
      simpa [z₂, subvec_ofLp, emb] using hindep.precomp hemb
    have hlaw₂ : ∀ j : Fin m₂, ProbabilityTheory.HasLaw (fun ω ↦ (z₂ ω).ofLp j)
        (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := fun j ↦ by
      simpa [z₂, subvec_ofLp] using hlaw ⟨m₁ + j.1, by omega⟩
    have hbd₂ : gaussSupFun P z₂ θstar₂ t ≤
        C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          √(Real.log (n : ℝ)) * t) + t ^ 2 / 8 := by
      have hraw := hanti_bd m₂ hm₂_pos hθstar₂_cone hθstar₂_anti ht hσ hindep₂ hlaw₂
      have hVr : (vecRange θstar₂ + σ) ^ (1 / 4 : ℝ) ≤ (vecRange θstar + σ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith [vecRange_nonneg θstar₂]) (by linarith) (by norm_num)
      have hprod_le : (vecRange θstar₂ + σ) ^ (1 / 4 : ℝ) * (m₂ : ℝ) ^ (1 / 8 : ℝ) ≤
          (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul hVr hm₂_rpow (by positivity) (by positivity)
      have h1 : (vecRange θstar₂ + σ) ^ (1 / 4 : ℝ) * (m₂ : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) ≤
          (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
      have h2 : √(Real.log (m₂ : ℝ)) * t ≤ √(Real.log (n : ℝ)) * t :=
        mul_le_mul_of_nonneg_right hlog₂ ht
      have hCσ : 0 ≤ C₂ * σ := by positivity
      linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCσ]
    have hint1 := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
      (F := concaveCone m₁ ∩ Metric.closedBall θstar₁ t)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      ⟨hθstar₁_cone, Metric.mem_closedBall_self ht⟩ hσ hindep₁ hlaw₁
    have hint2 := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
      (F := concaveCone m₂ ∩ Metric.closedBall θstar₂ t)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      ⟨hθstar₂_cone, Metric.mem_closedBall_self ht⟩ hσ hindep₂ hlaw₂
    have hsplit_le : gaussSupFun P z θstar t ≤
        gaussSupFun P z₁ θstar₁ t + gaussSupFun P z₂ θstar₂ t := by
      simp only [gaussSupFun_def, gaussSupSet_def]
      rw [← integral_add hint1 hint2]
      refine integral_mono
        (ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
          (F := concaveCone n ∩ Metric.closedBall θstar t)
          (Metric.isBounded_closedBall.subset Set.inter_subset_right)
          ⟨hθstar, Metric.mem_closedBall_self ht⟩ hσ hindep hlaw)
        (hint1.add hint2) fun ω ↦ ?_
      refine csSup_le
        ⟨0, ⟨θstar, ⟨hθstar, Metric.mem_closedBall_self ht⟩, by simp⟩⟩ ?_
      rintro _ ⟨θ, ⟨hθ_cone, hθ_ball⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hθ_ball
      have h1_mem : subvec 0 m₁ (by omega) θ ∈ concaveCone m₁ ∩ Metric.closedBall θstar₁ t := by
        refine ⟨subvec_mem_concaveCone _ hθ_cone, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← subvec_sub]
        exact (norm_subvec_le _ _ _ _).trans hθ_ball
      have h2_mem : subvec m₁ m₂ (by omega) θ ∈ concaveCone m₂ ∩ Metric.closedBall θstar₂ t := by
        refine ⟨subvec_mem_concaveCone _ hθ_cone, ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← subvec_sub]
        exact (norm_subvec_le _ _ _ _).trans hθ_ball
      have hinner : ⟪z ω, θ - θstar⟫_ℝ =
          ⟪z₁ ω, subvec 0 m₁ (by omega) θ - θstar₁⟫_ℝ +
            ⟪z₂ ω, subvec m₁ m₂ (by omega) θ - θstar₂⟫_ℝ := by
        rw [inner_eq_inner_subvec_add m₁ hm₁_le, subvec_sub, subvec_sub]
      dsimp only
      rw [hinner]
      exact add_le_add
        (le_csSup (bddAbove_inner_image_inter_closedBall (z₁ ω) (concaveCone m₁) θstar₁ t)
          ⟨_, h1_mem, rfl⟩)
        (le_csSup (bddAbove_inner_image_inter_closedBall (z₂ ω) (concaveCone m₂) θstar₂ t)
          ⟨_, h2_mem, rfl⟩)
    have hdist : (C₁ + C₂) * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        t ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * t) =
        C₁ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          √(Real.log (n : ℝ)) * t) +
        C₂ * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * t ^ (3 / 4 : ℝ) +
          √(Real.log (n : ℝ)) * t) := by ring
    linarith

/-- **Localization fixed-point radius (`conv7.tex` line 433)**:
There exists a universal constant `C₀ > 0` such that for all `0 < n`, `θstar ∈ concaveCone n`,
`0 < σ`, and Gaussian vector `z` with independent `N(0, σ ^ 2)` coordinates, setting
`s := (C₀ * σ * (vecRange θstar + σ) ^ (1 / 4) * n ^ (1 / 8)) ^ (4 / 5)` yields
`0 < s`, `s ^ 2 = C₀ ^ (8 / 5) * σ ^ (8 / 5) * (vecRange θstar + σ) ^ (2 / 5) * n ^ (1 / 5)`,
and `gaussSupFun P z θstar s ≤ s ^ 2 / 2`. -/
theorem exists_const_gaussSupFun_le_half_sq.{u} :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n →
      ∀ {σ : ℝ}, 0 < σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        let s : ℝ := (C₀ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) *
          (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
        0 < s ∧
        s ^ 2 = C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) * (vecRange θstar + σ) ^ (2 / 5 : ℝ) *
          (n : ℝ) ^ (1 / 5 : ℝ) ∧
        gaussSupFun P z θstar s ≤ s ^ 2 / 2 := by
  obtain ⟨C, hC_pos, hprop⟩ := gaussSupFun_le.{u}
  obtain ⟨C_abs, hC_abs_pos, habs⟩ := exists_mul_sqrt_log_add_two_mul_le hC_pos.le
  set C_tot : ℝ := C + C_abs
  have hC_tot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  set C₀ : ℝ := (16 / 3 : ℝ) * C_tot
  refine ⟨C₀, by dsimp only [C₀]; positivity,
    fun n hn θstar hθstar σ hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hV_nn : 0 ≤ vecRange θstar := vecRange_nonneg θstar
  have hVσ_pos : 0 < vecRange θstar + σ := by linarith
  set M : ℝ := C₀ * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)
  have hM_pos : 0 < M := by dsimp only [M, C₀]; positivity
  set s : ℝ := M ^ (4 / 5 : ℝ)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hM_pos _
  have hs_sq : s ^ 2 = C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
      (vecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 : s ^ 2 = M ^ (8 / 5 : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      norm_num
    rw [h1]
    dsimp only [M]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hVσ_pos.le, ← Real.rpow_mul hn_pos.le]
    norm_num
  refine ⟨hs_pos, hs_sq, ?_⟩
  have hlog_le : C * σ * (√(Real.log (n : ℝ)) * s) ≤
      C_abs * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        s ^ (3 / 4 : ℝ) + s ^ 2 / 16 := by
    have hlog1 : √(Real.log (n : ℝ)) ≤ √(2 * Real.log ((n : ℝ) + 2)) :=
      Real.sqrt_le_sqrt (by
        have := Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ (n : ℝ) + 2)
        have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
        linarith)
    have hmul1 : C * σ * (√(Real.log (n : ℝ)) * s) ≤
        C * σ * √(2 * Real.log ((n : ℝ) + 2)) * s := by
      have : C * σ * (√(Real.log (n : ℝ)) * s) = (C * σ * s) * √(Real.log (n : ℝ)) := by ring
      have : C * σ * √(2 * Real.log ((n : ℝ) + 2)) * s =
          (C * σ * s) * √(2 * Real.log ((n : ℝ) + 2)) := by ring
      nlinarith [show 0 ≤ C * σ * s by positivity]
    exact hmul1.trans (habs n hn (vecRange θstar) σ s hV_nn hσ.le hs_pos.le)
  have hbase := hprop n hn hθstar hs_pos.le hσ.le hindep hlaw
  have hcombined : gaussSupFun P z θstar s ≤
      C_tot * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        s ^ (3 / 4 : ℝ) + (5 / 16 : ℝ) * s ^ 2 := by
    have hdist1 : C * σ * ((vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        s ^ (3 / 4 : ℝ) + √(Real.log (n : ℝ)) * s) =
        C * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * s ^ (3 / 4 : ℝ) +
        C * σ * (√(Real.log (n : ℝ)) * s) := by ring
    have hdist2 : C_tot * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
        s ^ (3 / 4 : ℝ) =
        C * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) * s ^ (3 / 4 : ℝ) +
        C_abs * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
          s ^ (3 / 4 : ℝ) := by
      dsimp only [C_tot]; ring
    linarith
  have hmain_term : C_tot * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) *
      s ^ (3 / 4 : ℝ) = (3 / 16 : ℝ) * s ^ 2 := by
    have hs34 : s ^ (3 / 4 : ℝ) = M ^ (3 / 5 : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_mul hM_pos.le]
      norm_num
    have hs2 : s ^ 2 = M ^ (8 / 5 : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      norm_num
    have hC_rel : C_tot * σ * (vecRange θstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) =
        (3 / 16 : ℝ) * M := by
      dsimp only [M, C₀]; ring
    rw [hC_rel, hs34, hs2]
    calc (3 / 16 : ℝ) * M * M ^ (3 / 5 : ℝ)
        = (3 / 16 : ℝ) * (M ^ (1 : ℝ) * M ^ (3 / 5 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = (3 / 16 : ℝ) * M ^ ((1 : ℝ) + 3 / 5) := by rw [← Real.rpow_add hM_pos]
      _ = (3 / 16 : ℝ) * M ^ (8 / 5 : ℝ) := by norm_num
  linarith

end FullConeGaussianWidth

end Papers.arxiv_1512_04658
