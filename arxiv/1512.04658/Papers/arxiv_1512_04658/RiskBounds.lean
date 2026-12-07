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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Nonparametric.ConvexProjection
public import Papers.arxiv_1512_04658.Defs
public import Papers.arxiv_1512_04658.GaussianWidth

/-!
# Global High-Probability and Expected Risk Bounds in Concave Regression

This module formalizes the main equispaced risk bounds of Sabyasachi Chatterjee,
*"An Improved Global Risk Bound in Concave Regression"* (`arXiv:1512.04658v3`,
Sections 2, 3.1, and 4; see `Papers.arxiv_1512_04658.NonEquispacedCone` and
`Papers.arxiv_1512_04658.NonEquispacedRisk` for the full Remark 3.2 extension to non-equispaced
designs):

1. `bellec_lseOrthogonal_prob_gt` (**Lemma 3.1**): Bellec's localized
   high-probability oracle bound for the least squares estimator `lseOrthogonal n` constrained to
   `concaveCone n ∩ (affineSeqSubspace n)ᗮ`.
2. `measureReal_norm_starProjection_affineSeqSubspace_gt_le` and
   `integral_norm_starProjection_affineSeqSubspace_le` (Eq. (3.2) and `conv7.tex` line 448): tail
   and expectation bounds for `‖(affineSeqSubspace n).starProjection z‖ ^ 2` via `finrank ≤ 2`.
3. `main_high_prob_risk_bound` and `main_expected_risk_bound` (**Theorem 2.1**, Eqs. (2.1) and
   (2.2)): the `n ^ (-4 / 5)` global risk bounds without logarithmic factors for well-specified
   concave sequences `θstar ∈ concaveCone n`.
4. `bellec_misspec_lseOrthogonal_prob_gt` (**Lemma 4.1**),
   `misspec_high_prob_risk_bound`, `misspec_expected_risk_bound` (**Theorem 4.1**), and explicit
   regret equivalents `norm_lseOrthogonal_starProjection_sq_eq`, `norm_lse_sub_sq_le_of_mem`,
   `norm_lse_sub_sq_eq_sInf`, `misspec_high_prob_regret_bound`, and
   `misspec_expected_regret_bound` (Section 4): sharp oracle risk and regret bounds under model
   misspecification (`θstar : ℝ^n` arbitrary).
5. `exists_concaveRegression_nonvacuity_witness`,
   `gaussianConcentration_le_direction_counterexample`, and
   `chisq_two_tail_subgaussian_counterexample`: non-vacuity witness on a non-affine concave
   sequence and formal counterexamples to the reversed Gaussian concentration inequality in
   Theorem 3.2 and the large-`x` `\chi^2_2` tail in Eq. (3.2).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_1512_04658

/-! ### 1. Subspace projection bounds and Bellec's localized oracle inequality (Lemma 3.1) -/

section WellSpecifiedRisk

private lemma probReal_inter_gt_of_compl_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} (hE₁ : NullMeasurableSet E₁ P)
    (hE₂ : NullMeasurableSet E₂ P) {p₁ p₂ : ℝ} (hp₁ : 1 - p₁ < P.real E₁)
    (hp₂ : 1 - p₂ ≤ P.real E₂) :
    1 - p₁ - p₂ < P.real (E₁ ∩ E₂) := by
  have hcompl_eq : (E₁ ∩ E₂)ᶜ = E₁ᶜ ∪ E₂ᶜ := Set.compl_inter E₁ E₂
  have hc_inter := probReal_compl_eq_one_sub₀ (hE₁.inter hE₂)
  have hc_1 := probReal_compl_eq_one_sub₀ hE₁
  have hc_2 := probReal_compl_eq_one_sub₀ hE₂
  have hunion_le : P.real (E₁ᶜ ∪ E₂ᶜ) ≤ P.real E₁ᶜ + P.real E₂ᶜ := measureReal_union_le E₁ᶜ E₂ᶜ
  rw [hcompl_eq] at hc_inter
  linarith

private lemma bellec_add_subspace_finrank_two_prob_gt {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hfin : Module.finrank ℝ L ≤ 2)
    (μstar : EuclideanSpace ℝ (Fin n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ_pos : 0 < σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : ∫ ω, Optimization.localizedInnerSup K (Optimization.metricProj K μstar) s (z ω) ∂P ≤
      s ^ 2 / 2)
    {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) - Real.exp (-x ^ 2 / 16) < P.real {ω |
      ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 +
          ‖L.starProjection (z ω)‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj K μstar‖ ^ 2 +
          2 * s ^ 2 + σ ^ 2 * (2 + 17 * x)} := by
  let u : ℝ := if x ≤ 1 then 3 * x else if x ≤ 12 then 2 * x else (3 / 2 : ℝ) * x
  let t : ℝ := if x ≤ 1 then x ^ 2 / 16 else if x ≤ 12 then x else 2 * x
  have hu_pos : 0 < u := by dsimp only [u]; split_ifs <;> linarith
  have ht_nn : 0 ≤ t := by dsimp only [t]; split_ifs <;> positivity
  have hlin : 4 * u + 2 * (1 + 2 * √t + 2 * t) ≤ 2 + 17 * x := by
    by_cases hx1 : x ≤ 1
    · simp only [u, t, hx1, ↓reduceIte]
      have hrt : √(x ^ 2 / 16) = x / 4 := by
        rw [show x ^ 2 / 16 = (x / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hrt]
      nlinarith
    · by_cases hx12 : x ≤ 12
      · simp only [u, t, hx1, ↓reduceIte, hx12]
        have hx_gt : 1 < x := not_le.mp hx1
        have hrt : √x ≤ x := by rw [Real.sqrt_le_iff]; refine ⟨hx.le, ?_⟩; nlinarith
        linarith
      · simp only [u, t, hx1, ↓reduceIte, hx12]
        have hx_gt12 : 12 < x := not_le.mp hx12
        have hrt : 2 * √(2 * x) ≤ x := by
          calc 2 * √(2 * x) = √(2 ^ 2) * √(2 * x) := by rw [Real.sqrt_sq (by norm_num)]
            _ = √(2 ^ 2 * (2 * x)) := (Real.sqrt_mul (by positivity) _).symm
            _ ≤ √(x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = x := Real.sqrt_sq hx.le
        linarith
  have htail : Real.exp (-u) + Real.exp (-t) ≤ Real.exp (-x) + Real.exp (-x ^ 2 / 16) := by
    by_cases hx1 : x ≤ 1
    · simp only [u, t, hx1, ↓reduceIte]
      have h1 : Real.exp (-(3 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(x ^ 2 / 16)) = Real.exp (-x ^ 2 / 16) := by ring_nf
      linarith
    · by_cases hx12 : x ≤ 12
      · simp only [u, t, hx1, ↓reduceIte, hx12]
        have h1 : Real.exp (-(2 * x)) ≤ Real.exp (-x ^ 2 / 16) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      · simp only [u, t, hx1, ↓reduceIte, hx12]
        have hx_gt12 : 12 < x := not_le.mp hx12
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he_neg1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        have he_half : Real.exp (-x / 2) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith)).trans he_neg1
        have he_full : Real.exp (-x) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith)).trans he_neg1
        have hp1 : Real.exp (-((3 / 2 : ℝ) * x)) = Real.exp (-x) * Real.exp (-x / 2) := by
          rw [← Real.exp_add]; ring_nf
        have hp2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
          rw [← Real.exp_add]; ring_nf
        have hs1 : Real.exp (-((3 / 2 : ℝ) * x)) ≤ (1 / 2 : ℝ) * Real.exp (-x) := by
          rw [hp1]
          exact (mul_le_mul_of_nonneg_left he_half (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
        have hs2 : Real.exp (-(2 * x)) ≤ (1 / 2 : ℝ) * Real.exp (-x) := by
          rw [hp2]
          exact (mul_le_mul_of_nonneg_left he_full (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
        linarith [Real.exp_pos (-x ^ 2 / 16)]
  have hprob1 := ProbabilityTheory.bellec_localized_metricProj_prob_gt
    hne hcl hcv μstar hσ_pos.le hindep hlaw hs hloc hu_pos
  have hprob2 := ProbabilityTheory.measureReal_norm_starProjection_sq_gt_gaussianCoord_le
    hfin hσ_pos.le hindep hlaw ht_nn
  set E₁ : Set Ω := {ω |
    ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤
      ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2 * u}
  set E₂ : Set Ω := {ω |
    ‖L.starProjection (z ω)‖ ^ 2 ≤ ((2 : ℕ) : ℝ) * σ ^ 2 * (1 + 2 * √t + 2 * t)}
  set E : Set Ω := {ω |
    ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 + ‖L.starProjection (z ω)‖ ^ 2 ≤
      ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + 2 * s ^ 2 + σ ^ 2 * (2 + 17 * x)}
  have hE₁_meas : NullMeasurableSet E₁ P :=
    (ProbabilityTheory.integrable_norm_metricProj_add_sub_sq_gaussianCoord
      K μstar hσ_pos.le hindep hlaw).aemeasurable.nullMeasurable measurableSet_Iic
  have hE₂_compl : E₂ᶜ = {ω | ((2 : ℕ) : ℝ) * σ ^ 2 * (1 + 2 * √t + 2 * t) <
      ‖L.starProjection (z ω)‖ ^ 2} := by ext ω; simp [E₂]
  have hE₂_meas : NullMeasurableSet E₂ P :=
    (ProbabilityTheory.integrable_norm_starProjection_sq_gaussianCoord
      L hσ_pos.le hindep hlaw).aemeasurable.nullMeasurable measurableSet_Iic
  have hP_E₂ : 1 - Real.exp (-t) ≤ P.real E₂ := by
    have hc := probReal_compl_eq_one_sub₀ hE₂_meas
    rw [hE₂_compl] at hc; linarith
  have hsub : E₁ ∩ E₂ ⊆ E := by
    rintro ω ⟨h1, h2⟩
    change ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 ≤ _ at h1
    change ‖L.starProjection (z ω)‖ ^ 2 ≤ _ at h2
    change ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 +
        ‖L.starProjection (z ω)‖ ^ 2 ≤ _
    have hσ_mul : σ ^ 2 * (4 * u + 2 * (1 + 2 * √t + 2 * t)) ≤ σ ^ 2 * (2 + 17 * x) :=
      mul_le_mul_of_nonneg_left hlin (sq_nonneg σ)
    have h2nat : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2nat] at h2
    nlinarith [sq_nonneg s]
  have hinter := probReal_inter_gt_of_compl_lt hE₁_meas hE₂_meas hprob1 hP_E₂
  exact (by linarith : 1 - Real.exp (-x) - Real.exp (-x ^ 2 / 16) ≤
    1 - Real.exp (-u) - Real.exp (-t)).trans_lt (hinter.trans_le (measureReal_mono hsub))

/-- **Localized high-probability risk bound on `concaveCone n ∩ (affineSeqSubspace n)ᗮ`
(Lemma 3.1):**
If `θstar ∈ concaveCone n ∩ (affineSeqSubspace n)ᗮ` and `s > 0` satisfies
`𝔼 sup_{ν ∈ concaveCone n ∩ (affineSeqSubspace n)ᗮ : ‖ν - θstar‖ ≤ s} ⟪z, ν - θstar⟫ ≤ s ^ 2 / 2`,
then for every `x > 0`,
`1 - exp (-x) < P.real {ω | ‖lseOrthogonal n (θstar + z ω) - θstar‖ ^ 2 ≤`
`  2 * max (s ^ 2) (8 * σ ^ 2 * x)}`. -/
theorem bellec_lseOrthogonal_prob_gt {n : ℕ}
    {θstar : EuclideanSpace ℝ (Fin n)}
    (hθstar : θstar ∈ concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : ∫ ω, sSup ((fun ν ↦ ⟪z ω, ν - θstar⟫_ℝ) ''
      ((concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) ∩
        Metric.closedBall θstar s)) ∂P ≤ s ^ 2 / 2)
    {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) < P.real {ω |
      ‖lseOrthogonal n (θstar + z ω) - θstar‖ ^ 2 ≤ 2 * max (s ^ 2) (8 * σ ^ 2 * x)} := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
  have hproj_self : Optimization.metricProj K θstar = θstar :=
    Optimization.metricProj_eq_self hθstar
  have hloc' : ∫ ω, Optimization.localizedInnerSup K (Optimization.metricProj K θstar) s (z ω) ∂P ≤
      s ^ 2 / 2 := by
    simpa only [hproj_self, Optimization.localizedInnerSup_def] using hloc
  have hb := ProbabilityTheory.bellec_localized_metricProj_max_prob_gt
    (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
    (convex_concaveCone_inter_orthogonal n) θstar hσ hindep hlaw hs hloc' hx
  dsimp only [K] at hproj_self
  simpa only [hproj_self, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, lseOrthogonal_def] using hb

/-- **Subspace projection tail bound (Eq. (3.2), `conv7.tex:427`)**:
Since `Module.finrank ℝ (affineSeqSubspace n) ≤ 2`, for every `x > 0`,
`P.real {ω | σ ^ 2 * (2 + x + x ^ 2 / 8) < ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2} ≤`
`  exp (-x ^ 2 / 16)`. -/
theorem measureReal_norm_starProjection_affineSeqSubspace_gt_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {x : ℝ} (hx : 0 < x) :
    P.real {ω | σ ^ 2 * (2 + x + x ^ 2 / 8) <
      ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2} ≤ Real.exp (-x ^ 2 / 16) := by
  have ht : 0 ≤ x ^ 2 / 16 := by positivity
  have htail := ProbabilityTheory.measureReal_norm_starProjection_sq_gt_finrank_gaussianCoord_le
    (affineSeqSubspace n) hσ hindep hlaw ht
  have hd : (Module.finrank ℝ (affineSeqSubspace n) : ℝ) ≤ 2 := by
    exact_mod_cast finrank_affineSeqSubspace_le_two n
  have hsqrt_le : 2 * √((Module.finrank ℝ (affineSeqSubspace n) : ℝ) * (x ^ 2 / 16)) ≤ x := by
    have h1 : (Module.finrank ℝ (affineSeqSubspace n) : ℝ) * (x ^ 2 / 16) ≤ 2 * (x ^ 2 / 16) :=
      mul_le_mul_of_nonneg_right hd ht
    have h2 : √((Module.finrank ℝ (affineSeqSubspace n) : ℝ) * (x ^ 2 / 16)) ≤
        √(2 * (x ^ 2 / 16)) := Real.sqrt_le_sqrt h1
    have h3 : √(2 * (x ^ 2 / 16)) = √2 * (x / 4) := by
      rw [show 2 * (x ^ 2 / 16) = 2 * (x / 4) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hrt2 : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith
  have hthresh : σ ^ 2 * ((Module.finrank ℝ (affineSeqSubspace n) : ℝ) +
      2 * √((Module.finrank ℝ (affineSeqSubspace n) : ℝ) * (x ^ 2 / 16)) + 2 * (x ^ 2 / 16)) ≤
      σ ^ 2 * (2 + x + x ^ 2 / 8) := by
    nlinarith [sq_nonneg σ]
  have hsub : {ω | σ ^ 2 * (2 + x + x ^ 2 / 8) <
      ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2} ⊆
      {ω | σ ^ 2 * ((Module.finrank ℝ (affineSeqSubspace n) : ℝ) +
        2 * √((Module.finrank ℝ (affineSeqSubspace n) : ℝ) * (x ^ 2 / 16)) + 2 * (x ^ 2 / 16)) <
        ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2} :=
    fun _ (hω : _ < _) ↦ hthresh.trans_lt hω
  exact (measureReal_mono hsub).trans (htail.trans (le_of_eq (by ring_nf)))

/-- **Subspace projection second-moment bound (`conv7.tex:448`)**:
`∫ ω, ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ∂P ≤ 2 * σ ^ 2`. -/
theorem integral_norm_starProjection_affineSeqSubspace_le {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ∂P ≤ 2 * σ ^ 2 := by
  rw [ProbabilityTheory.integral_norm_starProjection_sq_gaussianCoord
    (affineSeqSubspace n) hσ hindep hlaw]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast finrank_affineSeqSubspace_le_two n)
    (sq_nonneg σ)

/-- **High-probability global risk bound in concave regression (Theorem 2.1, Eq. (2.1)):**
There exists a universal constant `C > 0` such that for every `0 < n`, `θstar ∈ concaveCone n`,
`0 ≤ σ`, and `0 < x`, with probability strictly greater than `1 - exp (-x) - exp (-x ^ 2 / 16)`,
`(1 / n) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤`
`(1 / n) * σ ^ 2 * (2 + 17 * x) +`
`C * σ ^ (8 / 5) * (vecRange ((affineSeqSubspace n)ᗮ.starProjection θstar) + σ) ^ (2 / 5) *`
`  n ^ (-(4 / 5))`. -/
theorem main_high_prob_risk_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n →
      ∀ {σ x : ℝ}, 0 ≤ σ → 0 < x →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        1 - Real.exp (-x) - Real.exp (-x ^ 2 / 16) < P.real {ω |
          (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤
            (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * x) +
              C * σ ^ (8 / 5 : ℝ) *
                (vecRange ((affineSeqSubspace n)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
                (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hrad⟩ := exists_const_gaussSupFun_le_half_sq.{u}
  refine ⟨2 * C₀ ^ (8 / 5 : ℝ), by positivity,
    fun n hn θstar hθstar σ x hσ hx Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L := affineSeqSubspace n
  set μstar := Lᗮ.starProjection θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_zero := ProbabilityTheory.ae_eq_zero_of_gaussianCoord_zero hlaw
    have hae_ev : ({ω | (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤
        (1 / (n : ℝ)) * (0 : ℝ) ^ 2 * (2 + 17 * x) +
          2 * C₀ ^ (8 / 5 : ℝ) * (0 : ℝ) ^ (8 / 5 : ℝ) *
            (vecRange μstar + 0) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))} : Set Ω) =ᵐ[P]
        Set.univ :=
      hae_zero.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤ _
        rw [hω, add_zero, lse_eq_self hθstar, sub_self, norm_zero]
        simp⟩
    rw [measureReal_congr hae_ev, probReal_univ]
    linarith [Real.exp_pos (-x), Real.exp_pos (-x ^ 2 / 16)]
  · have hμ_mem := starProjection_orthogonal_mem_concaveCone hθstar
    obtain ⟨hs_pos, hs_sq, hloc_full⟩ := hrad n hn hμ_mem.1 hσ_pos hindep hlaw
    set s : ℝ := (C₀ * σ * (vecRange μstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
    let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
      concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
    have hproj_self : Optimization.metricProj Korth μstar = μstar :=
      Optimization.metricProj_eq_self hμ_mem
    have hloc_orth : ∫ ω, Optimization.localizedInnerSup Korth
        (Optimization.metricProj Korth μstar) s (z ω) ∂P ≤ s ^ 2 / 2 := by
      have hint_orth := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := Korth ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hint_full := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := concaveCone n ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem.1, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hmono := integral_mono hint_orth hint_full fun ω ↦
        csSup_le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
          ⟨0, ⟨μstar, ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩, by
            dsimp only; rw [sub_self, inner_zero_right]⟩⟩
          (Set.image_mono (Set.inter_subset_inter_left _ fun _ h ↦ h.1))
      simpa only [hproj_self, Optimization.localizedInnerSup_def, gaussSupFun_def,
        gaussSupSet_def] using hmono.trans hloc_full
    have hcomb := bellec_add_subspace_finrank_two_prob_gt
      (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
      (convex_concaveCone_inter_orthogonal n) (finrank_affineSeqSubspace_le_two n) μstar hσ_pos
      hindep hlaw hs_pos hloc_orth hx
    have hsub : {ω | ‖Optimization.metricProj Korth (μstar + z ω) - μstar‖ ^ 2 +
          ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj Korth μstar‖ ^ 2 +
          2 * s ^ 2 + σ ^ 2 * (2 + 17 * x)} ⊆
        {ω | (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤
          (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * x) +
            2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
      intro ω hω
      change ‖Optimization.metricProj Korth (μstar + z ω) - μstar‖ ^ 2 +
          ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ≤ _ at hω
      change (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤ _
      rw [hproj_self, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
        ← lseOrthogonal_def, ← norm_lse_add_sub_sq n θstar (z ω)] at hω
      have hdiv_n : (1 / (n : ℝ)) * (2 * s ^ 2) =
          2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [hs_sq]
        have hnrpow : (1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
        calc (1 / (n : ℝ)) * (2 * (C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
            = 2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * ((1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
              ring
          _ = 2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [hnrpow]
      have hmul_le := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith
    exact hcomb.trans_le (measureReal_mono hsub)

/-- **Expected global risk bound in concave regression (Theorem 2.1, Eq. (2.2)):**
There exists a universal constant `C > 0` such that for every `0 < n`, `θstar ∈ concaveCone n`,
and `0 ≤ σ`,
`mseRisk P (fun ω ↦ lse n (θstar + z ω)) θstar ≤`
`C * σ ^ (8 / 5) * (vecRange ((affineSeqSubspace n)ᗮ.starProjection θstar) + σ) ^ (2 / 5) *`
`  n ^ (-(4 / 5)) + 2 * σ ^ 2 / n`. -/
theorem main_expected_risk_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ concaveCone n →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        mseRisk P (fun ω ↦ lse n (θstar + z ω)) θstar ≤
          C * σ ^ (8 / 5 : ℝ) *
            (vecRange ((affineSeqSubspace n)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) + 2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hrad⟩ := exists_const_gaussSupFun_le_half_sq.{u}
  refine ⟨(3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4, by positivity,
    fun n hn θstar hθstar σ hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set μstar := (affineSeqSubspace n)ᗮ.starProjection θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_zero := ProbabilityTheory.ae_eq_zero_of_gaussianCoord_zero hlaw
    have hae_integrand : (fun ω ↦ (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2) =ᵐ[P]
        fun _ ↦ (0 : ℝ) :=
      hae_zero.mono fun ω hω ↦ by
        simp only [hω, add_zero, lse_eq_self hθstar, sub_self, norm_zero]
        norm_num
    rw [mseRisk_def, integral_congr_ae hae_integrand, integral_zero,
      Real.zero_rpow (by norm_num : (8 / 5 : ℝ) ≠ 0)]
    simp
  · have hμ_mem := starProjection_orthogonal_mem_concaveCone hθstar
    obtain ⟨hs_pos, hs_sq, hloc_full⟩ := hrad n hn hμ_mem.1 hσ_pos hindep hlaw
    set s : ℝ := (C₀ * σ * (vecRange μstar + σ) ^ (1 / 4 : ℝ) *
      (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
    let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
      concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
    have hloc_orth : ∫ ω, Optimization.localizedInnerSup Korth
        (Optimization.metricProj Korth μstar) s (z ω) ∂P ≤ s ^ 2 / 2 := by
      have hproj_self : Optimization.metricProj Korth μstar = μstar :=
        Optimization.metricProj_eq_self hμ_mem
      have hint_orth := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := Korth ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hint_full := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := concaveCone n ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem.1, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hmono := integral_mono hint_orth hint_full fun ω ↦
        csSup_le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
          ⟨0, ⟨μstar, ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩, by
            dsimp only; rw [sub_self, inner_zero_right]⟩⟩
          (Set.image_mono (Set.inter_subset_inter_left _ fun _ h ↦ h.1))
      simpa only [hproj_self, Optimization.localizedInnerSup_def, gaussSupFun_def,
        gaussSupSet_def] using hmono.trans hloc_full
    have horth_int := ProbabilityTheory.bellec_localized_metricProj_integral_le
      (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
      (convex_concaveCone_inter_orthogonal n) μstar hσ_pos.le hindep hlaw hs_pos hloc_orth
    rw [Optimization.metricProj_eq_self hμ_mem, sub_self, norm_zero] at horth_int
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at horth_int
    have hsub_int := integral_norm_starProjection_affineSeqSubspace_le hσ_pos.le hindep hlaw
    have hi1 : Integrable (fun ω ↦ ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2) P :=
      ProbabilityTheory.integrable_norm_metricProj_add_sub_sq_gaussianCoord
        Korth μstar hσ_pos.le hindep hlaw
    have hi2 := ProbabilityTheory.integrable_norm_starProjection_sq_gaussianCoord
      (affineSeqSubspace n) hσ_pos.le hindep hlaw
    rw [mseRisk_def, integral_const_mul]
    simp_rw [norm_lse_add_sub_sq n θstar]
    rw [integral_add hi1 hi2]
    have htot_le : (1 / (n : ℝ)) *
        (∫ ω, ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2 ∂P +
          ∫ ω, ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ∂P) ≤
        (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) + 2 * σ ^ 2 / (n : ℝ) := by
      have h1 : ∫ ω, ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2 ∂P +
          ∫ ω, ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ∂P ≤
          ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) + 2 * σ ^ 2 := add_le_add horth_int hsub_int
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith [show (1 / (n : ℝ)) * (2 * σ ^ 2) = 2 * σ ^ 2 / (n : ℝ) by ring]
    have habsorb : (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) ≤
        ((3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4) * σ ^ (8 / 5 : ℝ) *
          (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      have hV_nn : 0 ≤ vecRange μstar := vecRange_nonneg μstar
      have hnrpow : (1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]
        norm_num
      have hs_term : (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2) =
          (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [hs_sq]
        calc (1 / (n : ℝ)) * ((3 / 2 : ℝ) * (C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
            = (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * ((1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
              ring
          _ = (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [hnrpow]
      have hσ_rpow : σ ^ (2 / 5 : ℝ) ≤ (vecRange μstar + σ) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow hσ_pos.le (by linarith) (by norm_num)
      have hn_neg : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h4_term : (1 / (n : ℝ)) * (4 * σ ^ 2) ≤
          4 * σ ^ (8 / 5 : ℝ) * (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        have hσ2 : σ ^ 2 = σ ^ (8 / 5 : ℝ) * σ ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hσ_pos, show (8 / 5 : ℝ) + 2 / 5 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        rw [hσ2, one_div, ← Real.rpow_neg_one]
        have hfac : 0 ≤ 4 * σ ^ (8 / 5 : ℝ) := by positivity
        calc (n : ℝ) ^ (-(1 : ℝ)) * (4 * (σ ^ (8 / 5 : ℝ) * σ ^ (2 / 5 : ℝ)))
            = (4 * σ ^ (8 / 5 : ℝ)) * (σ ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by ring
          _ ≤ (4 * σ ^ (8 / 5 : ℝ)) *
                ((vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hσ_rpow hn_neg (by positivity) (by positivity))
                hfac
          _ = 4 * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by ring
      have hdist : ((3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4) * σ ^ (8 / 5 : ℝ) *
          (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) =
          (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
          4 * σ ^ (8 / 5 : ℝ) * (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        ring
      linarith
    linarith

end WellSpecifiedRisk

/-! ### 2. Model misspecification oracle risk bounds (Lemma 4.1 & Theorem 4.1) -/

section ModelMisspecification

private lemma localizedInnerSup_misspec_le_half_sq {n : ℕ}
    (θstar : EuclideanSpace ℝ (Fin n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : gaussSupFun P z (lse n ((affineSeqSubspace n)ᗮ.starProjection θstar)) s ≤ s ^ 2 / 2) :
    ∫ ω, Optimization.localizedInnerSup
        (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
        (Optimization.metricProj
          (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
          ((affineSeqSubspace n)ᗮ.starProjection θstar)) s (z ω) ∂P ≤ s ^ 2 / 2 := by
  set μstar := (affineSeqSubspace n)ᗮ.starProjection θstar
  let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
    concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
  have hproj_eq : Optimization.metricProj Korth μstar = lse n μstar := by
    rw [← lseOrthogonal_def,
      lse_eq_lseOrthogonal_of_mem_orthogonal (Submodule.starProjection_apply_mem _ θstar)]
  rw [hproj_eq]
  have hmem_lse := lse_mem_concaveCone n μstar
  have hproj_mem : lse n μstar ∈ Korth := by
    rw [← hproj_eq]
    exact Optimization.metricProj_mem (nonempty_concaveCone_inter_orthogonal n)
      (isClosed_concaveCone_inter_orthogonal n) (convex_concaveCone_inter_orthogonal n) μstar
  have hint_orth := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
    (F := Korth ∩ Metric.closedBall (lse n μstar) s)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    ⟨hproj_mem, Metric.mem_closedBall_self hs.le⟩ hσ hindep hlaw
  have hint_full := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
    (F := concaveCone n ∩ Metric.closedBall (lse n μstar) s)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    ⟨hmem_lse, Metric.mem_closedBall_self hs.le⟩ hσ hindep hlaw
  have hmono := integral_mono hint_orth hint_full fun ω ↦
    csSup_le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
      ⟨0, ⟨lse n μstar, ⟨hproj_mem, Metric.mem_closedBall_self hs.le⟩, by
        dsimp only; rw [sub_self, inner_zero_right]⟩⟩
      (Set.image_mono (Set.inter_subset_inter_left _ fun _ h ↦ h.1))
  simp only [Optimization.localizedInnerSup_def]
  exact hmono.trans (by simpa only [gaussSupFun_def, gaussSupSet_def] using hloc)

/-- **Localized high-probability oracle bound under model misspecification (Lemma 4.1):**
On `concaveCone n ∩ (affineSeqSubspace n)ᗮ` around an arbitrary `θstar : EuclideanSpace ℝ (Fin n)`,
setting `μstar := (affineSeqSubspace n)ᗮ.starProjection θstar`, if `s > 0` satisfies
`gaussSupFun P z (lse n μstar) s ≤ s ^ 2 / 2`, then for every `x > 0`,
`1 - exp (-x) < P.real {ω | ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2 ≤`
`‖μstar - lseOrthogonal n μstar‖ ^ 2 + 2 * max (s ^ 2) (8 * σ ^ 2 * x)}`. -/
theorem bellec_misspec_lseOrthogonal_prob_gt {n : ℕ}
    (θstar : EuclideanSpace ℝ (Fin n))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : gaussSupFun P z (lse n ((affineSeqSubspace n)ᗮ.starProjection θstar)) s ≤ s ^ 2 / 2)
    {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) < P.real {ω |
      ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar + z ω) -
        (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 ≤
      ‖(affineSeqSubspace n)ᗮ.starProjection θstar -
        lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar)‖ ^ 2 +
        2 * max (s ^ 2) (8 * σ ^ 2 * x)} := by
  set μstar := (affineSeqSubspace n)ᗮ.starProjection θstar
  have hloc' : ∫ ω, Optimization.localizedInnerSup
      (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
      (Optimization.metricProj
        (concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
        μstar) s (z ω) ∂P ≤ s ^ 2 / 2 :=
    localizedInnerSup_misspec_le_half_sq θstar hσ hindep hlaw hs hloc
  have hb := ProbabilityTheory.bellec_localized_metricProj_max_prob_gt
    (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
    (convex_concaveCone_inter_orthogonal n) μstar hσ hindep hlaw hs hloc' hx
  simpa only [lseOrthogonal_def] using hb

/-- **High-probability oracle risk bound under model misspecification (Theorem 4.1):**
There exists a universal constant `C > 0` such that for every `0 < n`,
`θstar : EuclideanSpace ℝ (Fin n)`, `0 ≤ σ`, and `0 < x`, with probability strictly greater than
`1 - exp (-x) - exp (-x ^ 2 / 16)`,
`(1 / n) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤`
`(1 / n) * ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar) -`
`  (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 +`
`(1 / n) * σ ^ 2 * (2 + 17 * x) +`
`C * σ ^ (8 / 5) * (misspecRange θstar + σ) ^ (2 / 5) * n ^ (-(4 / 5))`. -/
theorem misspec_high_prob_risk_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      (θstar : EuclideanSpace ℝ (Fin n)) →
      ∀ {σ x : ℝ}, 0 ≤ σ → 0 < x →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        1 - Real.exp (-x) - Real.exp (-x ^ 2 / 16) < P.real {ω |
          (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤
            (1 / (n : ℝ)) * ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar) -
                (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 +
              (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * x) +
              C * σ ^ (8 / 5 : ℝ) * (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
                (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hrad⟩ := exists_const_gaussSupFun_le_half_sq.{u}
  refine ⟨2 * C₀ ^ (8 / 5 : ℝ), by positivity,
    fun n hn θstar σ x hσ hx Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set μstar := (affineSeqSubspace n)ᗮ.starProjection θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_zero := ProbabilityTheory.ae_eq_zero_of_gaussianCoord_zero hlaw
    have hae_ev : ({ω | (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤
        (1 / (n : ℝ)) * ‖lseOrthogonal n μstar - μstar‖ ^ 2 +
          (1 / (n : ℝ)) * (0 : ℝ) ^ 2 * (2 + 17 * x) +
          2 * C₀ ^ (8 / 5 : ℝ) * (0 : ℝ) ^ (8 / 5 : ℝ) *
            (misspecRange θstar + 0) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))} : Set Ω) =ᵐ[P]
        Set.univ :=
      hae_zero.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤ _
        have h0 := norm_lse_add_sub_sq n θstar 0
        simp only [add_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] at h0
        rw [hω, add_zero, h0]
        have hnn : 0 ≤ (1 / (n : ℝ)) * (0 : ℝ) ^ 2 * (2 + 17 * x) +
            2 * C₀ ^ (8 / 5 : ℝ) * (0 : ℝ) ^ (8 / 5 : ℝ) *
              (misspecRange θstar + 0) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
          simp [Real.zero_rpow (by norm_num : (8 / 5 : ℝ) ≠ 0)]
        linarith⟩
    rw [measureReal_congr hae_ev, probReal_univ]
    linarith [Real.exp_pos (-x), Real.exp_pos (-x ^ 2 / 16)]
  · obtain ⟨hs_pos, hs_sq, hloc⟩ := hrad n hn (lse_mem_concaveCone n μstar) hσ_pos hindep hlaw
    have hmiss_eq : vecRange (lse n μstar) = misspecRange θstar := by
      rw [misspecRange_def, lse_def]
    rw [hmiss_eq] at hs_sq hloc
    set s : ℝ := (C₀ * σ * (misspecRange θstar + σ) ^ (1 / 4 : ℝ) *
      (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
    let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
      concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
    have hloc_orth : ∫ ω, Optimization.localizedInnerSup Korth
        (Optimization.metricProj Korth μstar) s (z ω) ∂P ≤ s ^ 2 / 2 :=
      localizedInnerSup_misspec_le_half_sq θstar hσ_pos.le hindep hlaw hs_pos hloc
    have hcomb := bellec_add_subspace_finrank_two_prob_gt
      (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
      (convex_concaveCone_inter_orthogonal n) (finrank_affineSeqSubspace_le_two n) μstar hσ_pos
      hindep hlaw hs_pos hloc_orth hx
    have hsub : {ω | ‖Optimization.metricProj Korth (μstar + z ω) - μstar‖ ^ 2 +
          ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj Korth μstar‖ ^ 2 +
          2 * s ^ 2 + σ ^ 2 * (2 + 17 * x)} ⊆
        {ω | (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤
          (1 / (n : ℝ)) * ‖lseOrthogonal n μstar - μstar‖ ^ 2 +
            (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * x) +
            2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
      intro ω hω
      change ‖Optimization.metricProj Korth (μstar + z ω) - μstar‖ ^ 2 +
          ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ≤ _ at hω
      change (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 ≤ _
      have hk1 : Optimization.metricProj Korth (μstar + z ω) =
          lseOrthogonal n (μstar + z ω) := (lseOrthogonal_def n _).symm
      have hk2 : Optimization.metricProj Korth μstar = lseOrthogonal n μstar :=
        (lseOrthogonal_def n _).symm
      rw [hk1, hk2, norm_sub_rev μstar (lseOrthogonal n μstar),
        ← norm_lse_add_sub_sq n θstar (z ω)] at hω
      have hdiv_n : (1 / (n : ℝ)) * (2 * s ^ 2) =
          2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [hs_sq]
        have hnrpow : (1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
        calc (1 / (n : ℝ)) * (2 * (C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
            = 2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
                ((1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) := by ring
          _ = 2 * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [hnrpow]
      have hmul_le := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith
    exact hcomb.trans_le (measureReal_mono hsub)

/-- **Expected oracle risk bound under model misspecification (Theorem 4.1):**
There exists a universal constant `C > 0` such that for every `0 < n`,
`θstar : EuclideanSpace ℝ (Fin n)`, and `0 ≤ σ`,
`mseRisk P (fun ω ↦ lse n (θstar + z ω)) θstar ≤`
`(1 / n) * ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar) -`
`  (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 +`
`C * σ ^ (8 / 5) * (misspecRange θstar + σ) ^ (2 / 5) * n ^ (-(4 / 5)) + 2 * σ ^ 2 / n`. -/
theorem misspec_expected_risk_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      (θstar : EuclideanSpace ℝ (Fin n)) →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        mseRisk P (fun ω ↦ lse n (θstar + z ω)) θstar ≤
          (1 / (n : ℝ)) * ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar) -
              (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 +
            C * σ ^ (8 / 5 : ℝ) * (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
              (n : ℝ) ^ (-(4 / 5 : ℝ)) + 2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hrad⟩ := exists_const_gaussSupFun_le_half_sq.{u}
  refine ⟨(3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4, by positivity,
    fun n hn θstar σ hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set μstar := (affineSeqSubspace n)ᗮ.starProjection θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_zero := ProbabilityTheory.ae_eq_zero_of_gaussianCoord_zero hlaw
    have h0 := norm_lse_add_sub_sq n θstar 0
    simp only [add_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    rw [mseRisk_def,
      integral_congr_ae (hae_zero.mono fun ω hω ↦ by
        simp only [hω, add_zero, h0, add_zero]
        rfl),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hnn : 0 ≤ ((3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4) * (0 : ℝ) ^ (8 / 5 : ℝ) *
        (misspecRange θstar + 0) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
        2 * (0 : ℝ) ^ 2 / (n : ℝ) := by
      simp [Real.zero_rpow (by norm_num : (8 / 5 : ℝ) ≠ 0)]
    linarith
  · obtain ⟨hs_pos, hs_sq, hloc⟩ := hrad n hn (lse_mem_concaveCone n μstar) hσ_pos hindep hlaw
    have hmiss_eq : vecRange (lse n μstar) = misspecRange θstar := by
      rw [misspecRange_def, lse_def]
    rw [hmiss_eq] at hs_sq hloc
    set s : ℝ := (C₀ * σ * (misspecRange θstar + σ) ^ (1 / 4 : ℝ) *
      (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
    let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
      concaveCone n ∩ ((affineSeqSubspace n)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
    have hloc_orth : ∫ ω, Optimization.localizedInnerSup Korth
        (Optimization.metricProj Korth μstar) s (z ω) ∂P ≤ s ^ 2 / 2 :=
      localizedInnerSup_misspec_le_half_sq θstar hσ_pos.le hindep hlaw hs_pos hloc
    have horth_int := ProbabilityTheory.bellec_localized_metricProj_integral_le
      (nonempty_concaveCone_inter_orthogonal n) (isClosed_concaveCone_inter_orthogonal n)
      (convex_concaveCone_inter_orthogonal n) μstar hσ_pos.le hindep hlaw hs_pos hloc_orth
    rw [norm_sub_rev μstar (Optimization.metricProj Korth μstar), ← lseOrthogonal_def]
      at horth_int
    have hsub_int := integral_norm_starProjection_affineSeqSubspace_le hσ_pos.le hindep hlaw
    have hi1 : Integrable (fun ω ↦ ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2) P :=
      ProbabilityTheory.integrable_norm_metricProj_add_sub_sq_gaussianCoord
        Korth μstar hσ_pos.le hindep hlaw
    have hi2 := ProbabilityTheory.integrable_norm_starProjection_sq_gaussianCoord
      (affineSeqSubspace n) hσ_pos.le hindep hlaw
    rw [mseRisk_def, integral_const_mul]
    simp_rw [norm_lse_add_sub_sq n θstar]
    rw [integral_add hi1 hi2]
    have htot_le : (1 / (n : ℝ)) *
        (∫ ω, ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2 ∂P +
          ∫ ω, ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ∂P) ≤
        (1 / (n : ℝ)) * ‖lseOrthogonal n μstar - μstar‖ ^ 2 +
          (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) + 2 * σ ^ 2 / (n : ℝ) := by
      have h1 : ∫ ω, ‖lseOrthogonal n (μstar + z ω) - μstar‖ ^ 2 ∂P +
          ∫ ω, ‖(affineSeqSubspace n).starProjection (z ω)‖ ^ 2 ∂P ≤
          (‖lseOrthogonal n μstar - μstar‖ ^ 2 + (3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) +
            2 * σ ^ 2 := add_le_add horth_int hsub_int
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith [show (1 / (n : ℝ)) * (2 * σ ^ 2) = 2 * σ ^ 2 / (n : ℝ) by ring]
    have habsorb : (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) ≤
        ((3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4) * σ ^ (8 / 5 : ℝ) *
          (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      have hV_nn : 0 ≤ misspecRange θstar := misspecRange_nonneg θstar
      have hnrpow : (1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      have hs_term : (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2) =
          (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [hs_sq]
        calc (1 / (n : ℝ)) * ((3 / 2 : ℝ) * (C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
            = (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
                ((1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) := by ring
          _ = (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [hnrpow]
      have hσ_rpow : σ ^ (2 / 5 : ℝ) ≤ (misspecRange θstar + σ) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow hσ_pos.le (by linarith) (by norm_num)
      have hn_neg : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-(4 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h4_term : (1 / (n : ℝ)) * (4 * σ ^ 2) ≤
          4 * σ ^ (8 / 5 : ℝ) * (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        have hσ2 : σ ^ 2 = σ ^ (8 / 5 : ℝ) * σ ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hσ_pos, show (8 / 5 : ℝ) + 2 / 5 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        rw [hσ2, one_div, ← Real.rpow_neg_one]
        have hfac : 0 ≤ 4 * σ ^ (8 / 5 : ℝ) := by positivity
        calc (n : ℝ) ^ (-(1 : ℝ)) * (4 * (σ ^ (8 / 5 : ℝ) * σ ^ (2 / 5 : ℝ)))
            = (4 * σ ^ (8 / 5 : ℝ)) * (σ ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(1 : ℝ))) := by ring
          _ ≤ (4 * σ ^ (8 / 5 : ℝ)) *
                ((misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hσ_rpow hn_neg (by positivity) (by positivity))
                hfac
          _ = 4 * σ ^ (8 / 5 : ℝ) *
                (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by ring
      have hdist : ((3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) + 4) * σ ^ (8 / 5 : ℝ) *
          (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) =
          (3 / 2 : ℝ) * C₀ ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (misspecRange θstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
          4 * σ ^ (8 / 5 : ℝ) * (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        ring
      linarith
    linarith

/-- **Misspecification oracle distance equals LSE distance (Section 4):**
For every `θstar : EuclideanSpace ℝ (Fin n)`, setting
`μstar := (affineSeqSubspace n)ᗮ.starProjection θstar`,
`‖lseOrthogonal n μstar - μstar‖ ^ 2 = ‖lse n θstar - θstar‖ ^ 2`. -/
theorem norm_lseOrthogonal_starProjection_sq_eq (n : ℕ) (θstar : EuclideanSpace ℝ (Fin n)) :
    ‖lseOrthogonal n ((affineSeqSubspace n)ᗮ.starProjection θstar) -
        (affineSeqSubspace n)ᗮ.starProjection θstar‖ ^ 2 =
      ‖lse n θstar - θstar‖ ^ 2 := by
  have h0 := norm_lse_add_sub_sq n θstar 0
  simp only [add_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h0
  exact h0.symm

/-- Best concave approximation property: `‖lse n θstar - θstar‖ ^ 2 ≤ ‖θ - θstar‖ ^ 2` for every
`θ ∈ concaveCone n`. -/
theorem norm_lse_sub_sq_le_of_mem {n : ℕ} (θstar : EuclideanSpace ℝ (Fin n))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ concaveCone n) :
    ‖lse n θstar - θstar‖ ^ 2 ≤ ‖θ - θstar‖ ^ 2 := by
  rw [norm_sub_rev (lse n θstar) θstar, norm_sub_rev θ θstar]
  exact norm_sub_lse_sq_le n θstar hθ

/-- Exact minimum squared approximation error over `concaveCone n`:
`‖lse n θstar - θstar‖ ^ 2 = sInf ((fun θ ↦ ‖θ - θstar‖ ^ 2) '' concaveCone n)`. -/
theorem norm_lse_sub_sq_eq_sInf (n : ℕ) (θstar : EuclideanSpace ℝ (Fin n)) :
    ‖lse n θstar - θstar‖ ^ 2 =
      sInf ((fun θ : EuclideanSpace ℝ (Fin n) ↦ ‖θ - θstar‖ ^ 2) '' concaveCone n) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖lse n θstar - θstar‖ ^ 2,
        ⟨lse n θstar, lse_mem_concaveCone n θstar, rfl⟩⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact norm_lse_sub_sq_le_of_mem θstar hθ
  · refine csInf_le ⟨0, ?_⟩ ⟨lse n θstar, lse_mem_concaveCone n θstar, rfl⟩
    rintro _ ⟨θ, _, rfl⟩
    exact sq_nonneg _

/-- **High-probability oracle regret bound (Section 4, `conv7.tex:853–860`):**
For any `θstar`, with probability strictly greater than `1 - exp (-x) - exp (-x ^ 2 / 16)`, the
normalized regret `(1 / n) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 -`
`(1 / n) * ‖lse n θstar - θstar‖ ^ 2` satisfies the `n ^ (-4 / 5)` oracle regret bound. -/
theorem misspec_high_prob_regret_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      (θstar : EuclideanSpace ℝ (Fin n)) →
      ∀ {σ x : ℝ}, 0 ≤ σ → 0 < x →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        1 - Real.exp (-x) - Real.exp (-x ^ 2 / 16) < P.real {ω |
          (1 / (n : ℝ)) * ‖lse n (θstar + z ω) - θstar‖ ^ 2 -
              (1 / (n : ℝ)) * ‖lse n θstar - θstar‖ ^ 2 ≤
            (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * x) +
            C * σ ^ (8 / 5 : ℝ) * (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
              (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
  obtain ⟨C, hC_pos, hbd⟩ := misspec_high_prob_risk_bound.{u}
  refine ⟨C, hC_pos, fun n hn θstar σ x hσ hx Ω _ P _ z hindep hlaw ↦ ?_⟩
  have h1 := hbd n hn θstar hσ hx hindep hlaw
  rw [norm_lseOrthogonal_starProjection_sq_eq n θstar] at h1
  convert h1 using 2
  ext ω
  simp only [Set.mem_ofPred_eq, sub_le_iff_le_add', add_assoc]

/-- **Expected oracle regret bound (Section 4, `conv7.tex:853–869`):**
For any `θstar`, the expected normalized regret
`mseRisk P (fun ω ↦ lse n (θstar + z ω)) θstar - (1 / n) * ‖lse n θstar - θstar‖ ^ 2` is at most
`C * σ ^ (8 / 5) * (misspecRange θstar + σ) ^ (2 / 5) * n ^ (-(4 / 5)) + 2 * σ ^ 2 / n`. -/
theorem misspec_expected_regret_bound.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
      (θstar : EuclideanSpace ℝ (Fin n)) →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        mseRisk P (fun ω ↦ lse n (θstar + z ω)) θstar -
            (1 / (n : ℝ)) * ‖lse n θstar - θstar‖ ^ 2 ≤
          C * σ ^ (8 / 5 : ℝ) * (misspecRange θstar + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) + 2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := misspec_expected_risk_bound.{u}
  refine ⟨C, hC_pos, fun n hn θstar σ hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have h1 := hbd n hn θstar hσ hindep hlaw
  rw [norm_lseOrthogonal_starProjection_sq_eq n θstar] at h1
  linarith

end ModelMisspecification

/-! ### 3. Non-vacuity witness and errata counterexample -/

section NonVacuityAndErrata

/-- **Joint non-vacuity witness**: the 4-point sequence `(0, 2, 2, 0)` belongs to `concaveCone 4`,
does not lie in `affineSeqSubspace 4`, and has strictly positive orthogonal-projection range
`0 < vecRange ((affineSeqSubspace 4)ᗮ.starProjection θstar)`. -/
theorem exists_concaveRegression_nonvacuity_witness :
    ∃ θstar : EuclideanSpace ℝ (Fin 4),
      θstar ∈ concaveCone 4 ∧
      θstar ∉ affineSeqSubspace 4 ∧
      0 < vecRange ((affineSeqSubspace 4)ᗮ.starProjection θstar) := by
  let θstar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 2, 2, 0]
  have hcone : θstar ∈ concaveCone 4 := by
    intro i hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl <;> norm_num [θstar]
  have hnot_aff : θstar ∉ affineSeqSubspace 4 := by
    rw [mem_affineSeqSubspace_iff]
    rintro ⟨a, b, hab⟩
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, mul_one, Fin.val_one, Nat.cast_one,
      Fin.val_two, Nat.cast_ofNat, θstar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] at h0 h1 h2
    linarith
  have hrange_pos : 0 < vecRange ((affineSeqSubspace 4)ᗮ.starProjection θstar) := by
    have hnn := vecRange_nonneg ((affineSeqSubspace 4)ᗮ.starProjection θstar)
    refine lt_of_le_of_ne hnn fun hzero ↦ hnot_aff ?_
    set μ := (affineSeqSubspace 4)ᗮ.starProjection θstar
    have hmax : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ μ.ofLp i) =
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ μ.ofLp i) := by
      have hv := vecRange_def μ
      simp only [Nat.ofNat_pos, ↓reduceDIte] at hv
      linarith [hzero.symm]
    set c : ℝ := μ.ofLp 0
    have hconst : μ = c • onesVec 4 := by
      ext i
      have hle : μ.ofLp i ≤ c := by
        calc μ.ofLp i ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ μ.ofLp j) :=
              Finset.le_sup' (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ i)
          _ = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ μ.ofLp j) := hmax
          _ ≤ μ.ofLp 0 := Finset.inf'_le (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ 0)
      have hge : c ≤ μ.ofLp i := by
        calc μ.ofLp 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 4 ↦ μ.ofLp j) :=
              Finset.le_sup' (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ 0)
          _ = Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 4 ↦ μ.ofLp j) := hmax
          _ ≤ μ.ofLp i := Finset.inf'_le (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ i)
      simp [c, le_antisymm hle hge]
    have hμ_in_L : μ ∈ affineSeqSubspace 4 := by
      rw [hconst]; exact (affineSeqSubspace 4).smul_mem c (onesVec_mem_affineSeqSubspace 4)
    have hμ_in_orth : μ ∈ (affineSeqSubspace 4)ᗮ := Submodule.starProjection_apply_mem _ θstar
    have hμ0 : μ = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hμ_in_orth μ hμ_in_L)
    have hdecomp := Submodule.starProjection_orthogonal_val (K := affineSeqSubspace 4) θstar
    change μ = θstar - (affineSeqSubspace 4).starProjection θstar at hdecomp
    rw [hμ0] at hdecomp
    rw [sub_eq_zero.mp hdecomp.symm]
    exact Submodule.starProjection_apply_mem _ θstar
  exact ⟨θstar, hcone, hnot_aff, hrange_pos⟩

/-- **Counterexample (Theorem 3.2, `conv7.tex:473`):**
In `conv7.tex:476`, Gaussian Lipschitz concentration is printed with `≤` inside the event
(`P(f(z) ≤ 𝔼 f(z) + σ t) ≤ exp(-t ^ 2 / (2 L ^ 2))` for all `t ≥ 0`). For `n = 1`, `σ = 1`,
`L = 1`, `z ~ N(0, 1)`, and `f(x) = x_0`, at `t = 2` the left-hand side is `P(z_0 ≤ 2) > 1 / 2`
while the right-hand side is `exp(-2) < 1 / 2`, whereas the upper-tail
`P(f(z) ≥ 𝔼 f(z) + σ t) ≤ exp(-t ^ 2 / (2 L ^ 2))` holds. -/
theorem gaussianConcentration_le_direction_counterexample :
    let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let z : ℝ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 ![ω]
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0
    LipschitzWith 1 f ∧
    ¬ (∀ t : ℝ, 0 ≤ t →
      P.real {ω | f (z ω) ≤ ∫ ω', f (z ω') ∂P + 1 * t} ≤ Real.exp (-t ^ 2 / (2 * 1 ^ 2))) := by
  intro P z f
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun hbad ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    simpa [f] using PiLp.norm_apply_le (x - y) 0
  · have h2 := hbad 2 (by norm_num)
    have hmean : ∫ ω', f (z ω') ∂P = 0 := by
      have hid_sg : ProbabilityTheory.HasSubgaussianMGF id 1 P :=
        ⟨fun t ↦ ProbabilityTheory.integrable_exp_mul_gaussianReal t,
          fun t ↦ by rw [ProbabilityTheory.mgf_id_gaussianReal]; simp⟩
      have hfn : (fun ω' : ℝ ↦ f (z ω')) = id := by ext ω'; simp [f, z]
      rw [hfn]
      exact hid_sg.integral_eq_zero
    have hset_ge : (1 / 2 : ℝ) ≤ P.real {ω | f (z ω) ≤ 0 + 1 * 2} := by
      have hsub : Set.Iic (0 : ℝ) ⊆ {ω | f (z ω) ≤ 0 + 1 * 2} := fun ω (hω : ω ≤ 0) ↦ by
        change (WithLp.toLp 2 ![ω]).ofLp 0 ≤ 0 + 1 * 2
        simp only [Matrix.cons_val_zero]
        linarith
      have hsymm : P.real (Set.Iic (0 : ℝ)) = P.real (Set.Ici (0 : ℝ)) := by
        have hmap : P.map (fun ω : ℝ ↦ -1 * ω) = P := by
          simpa using ProbabilityTheory.gaussianReal_map_const_mul (-1 : ℝ) (μ := 0) (v := 1)
        have hpre : (fun ω : ℝ ↦ -1 * ω) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
          ext ω; simp
        calc P.real (Set.Iic (0 : ℝ))
            = (P.map (fun ω : ℝ ↦ -1 * ω)).real (Set.Iic (0 : ℝ)) := by rw [hmap]
          _ = P.real ((fun ω : ℝ ↦ -1 * ω) ⁻¹' Set.Iic (0 : ℝ)) := by
              have hmeas : Measurable (fun ω : ℝ ↦ -1 * ω) := by fun_prop
              simp only [Measure.real, Measure.map_apply hmeas measurableSet_Iic]
          _ = P.real (Set.Ici (0 : ℝ)) := by rw [hpre]
      have hunion_inter := measureReal_union_add_inter (μ := P) (s := Set.Iic (0 : ℝ))
        (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ)))
      rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, probReal_univ] at hunion_inter
      have hzero_pt : P.real ({0} : Set ℝ) = 0 := by
        have : NullSingletonClass P :=
          ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
        simp [Measure.real]
      have hhalf : P.real (Set.Iic (0 : ℝ)) = 1 / 2 := by linarith
      exact hhalf.symm.trans_le (measureReal_mono hsub)
    rw [hmean] at h2
    have hexp_lt : Real.exp (-(2 : ℝ) ^ 2 / (2 * 1 ^ 2)) < 1 / 2 := by
      rw [show -(2 : ℝ) ^ 2 / (2 * 1 ^ 2) = -2 by norm_num, Real.exp_neg]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 (by norm_num) (Real.exp_nonneg _)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith

/-- **Counterexample (Eq. (3.2), `conv7.tex:427`):**
In `conv7.tex:427`, the `\chi^2_2` subspace tail is written
`P(‖(affineSeqSubspace n).starProjection z‖ ^ 2 > σ ^ 2 * (2 + x)) ≤ exp (-x ^ 2 / 16)` for all
`x > 0`. For `n = 2` (where `affineSeqSubspace 2 = ⊤`), `σ = 1`, and `z ~ N(0, I_2)`, at `x = 20`
the upper-tail probability `P(‖z‖ ^ 2 > 22) = exp (-11)` exceeds
`exp (-20 ^ 2 / 16) = exp (-25)`. -/
theorem chisq_two_tail_subgaussian_counterexample :
    let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    let P : Measure (ℝ × ℝ) := μ.prod μ
    let z : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![ω.1, ω.2]
    ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P ∧
    (∀ i : Fin 2, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩) P) ∧
    ¬ (∀ x : ℝ, 0 < x →
      P.real {ω | 1 ^ 2 * (2 + x) <
        ‖(affineSeqSubspace 2).starProjection (z ω)‖ ^ 2} ≤ Real.exp (-x ^ 2 / 16)) := by
  intro μ P z
  have hv1 : (⟨1 ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := Subtype.ext (by norm_num)
  have hz0 : (fun ω : ℝ × ℝ ↦ (z ω).ofLp 0) = Prod.fst := by
    ext ω; simp [z]
  have hz1 : (fun ω : ℝ × ℝ ↦ (z ω).ofLp 1) = Prod.snd := by
    ext ω; simp [z]
  have hlaw0 : ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp 0) μ P := by
    rw [hz0]
    exact ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hlaw1 : ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp 1) μ P := by
    rw [hz1]
    exact ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hlaw : ∀ i : Fin 2, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩) P := by
    intro i
    rw [hv1]
    fin_cases i
    · exact hlaw0
    · exact hlaw1
  have hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let A0 : Set ℝ := if (0 : Fin 2) ∈ S then sets 0 else Set.univ
    let A1 : Set ℝ := if (1 : Fin 2) ∈ S then sets 1 else Set.univ
    have hinter_eq : (⋂ i ∈ S, (fun ω : ℝ × ℝ ↦ (z ω).ofLp i) ⁻¹' sets i) = A0 ×ˢ A1 := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A0, A1]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · split_ifs with h0
          · simpa [z] using h 0 h0
          · trivial
        · split_ifs with h1
          · simpa [z] using h 1 h1
          · trivial
      · rintro ⟨h0, h1⟩ i hi
        fin_cases i
        · change (0 : Fin 2) ∈ S at hi
          simp only [hi, ↓reduceIte] at h0
          simpa [z] using h0
        · change (1 : Fin 2) ∈ S at hi
          simp only [hi, ↓reduceIte] at h1
          simpa [z] using h1
    have hprod_eq : (∏ i ∈ S, P ((fun ω ↦ (z ω).ofLp i) ⁻¹' sets i)) = μ A0 * μ A1 := by
      have hp0 : P ((fun ω : ℝ × ℝ ↦ (z ω).ofLp 0) ⁻¹' sets 0) = μ (sets 0) := by
        have hpre0 : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' sets 0 = sets 0 ×ˢ Set.univ := by
          ext ⟨a, b⟩; simp
        rw [hz0, hpre0]
        simp [P, Measure.prod_prod]
      have hp1 : P ((fun ω : ℝ × ℝ ↦ (z ω).ofLp 1) ⁻¹' sets 1) = μ (sets 1) := by
        have hpre1 : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' sets 1 = Set.univ ×ˢ sets 1 := by
          ext ⟨a, b⟩; simp
        rw [hz1, hpre1]
        simp [P, Measure.prod_prod]
      have hsplit : (∏ i ∈ S, P ((fun ω ↦ (z ω).ofLp i) ⁻¹' sets i)) =
          ∏ i : Fin 2, if i ∈ S then P ((fun ω ↦ (z ω).ofLp i) ⁻¹' sets i) else 1 := by
        calc (∏ i ∈ S, P ((fun ω ↦ (z ω).ofLp i) ⁻¹' sets i))
            = ∏ i ∈ S, if i ∈ S then P ((fun ω ↦ (z ω).ofLp i) ⁻¹' sets i) else 1 :=
              Finset.prod_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
          _ = ∏ i : Fin 2, if i ∈ S then P ((fun ω ↦ (z ω).ofLp i) ⁻¹' sets i) else 1 :=
              Finset.prod_subset (Finset.subset_univ S) fun i _ hi ↦ by
                simp only [hi, ↓reduceIte]
      rw [hsplit, Fin.prod_univ_two]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
        simp [A0, A1, h0, h1, hp0, hp1]
    rw [hinter_eq, hprod_eq, Measure.prod_prod]
  refine ⟨hindep, hlaw, fun hbad ↦ ?_⟩
  have h20 := hbad 20 (by norm_num)
  have htop : affineSeqSubspace 2 = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_eq : v = (2 * v.ofLp 0 - v.ofLp 1) • onesVec 2 +
        (v.ofLp 1 - v.ofLp 0) • indexVec 2 := by
      ext i
      fin_cases i <;> simp [onesVec_ofLp, indexVec_ofLp] <;> ring
    rw [hv_eq]
    exact (affineSeqSubspace 2).add_mem
      ((affineSeqSubspace 2).smul_mem _ (onesVec_mem_affineSeqSubspace 2))
      ((affineSeqSubspace 2).smul_mem _ (indexVec_mem_affineSeqSubspace 2))
  have hsub_ev : Set.Ioo (47 / 10 : ℝ) 5 ×ˢ Set.univ ⊆
      {ω : ℝ × ℝ | 1 ^ 2 * (2 + 20) < ‖(affineSeqSubspace 2).starProjection (z ω)‖ ^ 2} := by
    rintro ⟨ω1, ω2⟩ ⟨⟨hlo, _⟩, _⟩
    change 1 ^ 2 * (2 + 20) < ‖(affineSeqSubspace 2).starProjection (z (ω1, ω2))‖ ^ 2
    rw [htop, Submodule.starProjection_top, ContinuousLinearMap.id_apply,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ω2]
  have hprob_prod : P.real (Set.Ioo (47 / 10 : ℝ) 5 ×ˢ Set.univ) =
      μ.real (Set.Ioo (47 / 10 : ℝ) 5) := by
    simp only [P, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  have hmu_ge : (3 / 40 : ℝ) * Real.exp (-25 / 2) ≤ μ.real (Set.Ioo (47 / 10 : ℝ) 5) := by
    have happly := ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero
      (Set.Ioo (47 / 10 : ℝ) 5)
    have hnonneg_int : 0 ≤ ∫ t in Set.Ioo (47 / 10 : ℝ) 5,
        ProbabilityTheory.gaussianPDFReal 0 1 t :=
      setIntegral_nonneg measurableSet_Ioo fun t _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t
    have hreal_eq : μ.real (Set.Ioo (47 / 10 : ℝ) 5) =
        ∫ t in Set.Ioo (47 / 10 : ℝ) 5, ProbabilityTheory.gaussianPDFReal 0 1 t := by
      simp only [μ, Measure.real, happly, ENNReal.toReal_ofReal hnonneg_int]
    rw [hreal_eq]
    have hsqrt_le : √(2 * Real.pi) ≤ 4 := by
      calc √(2 * Real.pi) ≤ √16 := Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
        _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-25 / 2))
        (Set.Ioo (47 / 10 : ℝ) 5) volume :=
      integrableOn_const (μ := volume) (hs := measure_Ioo_lt_top.ne)
    have hmono_int :
        (∫ _ in Set.Ioo (47 / 10 : ℝ) 5, (1 / 4 : ℝ) * Real.exp (-25 / 2)) ≤
          ∫ t in Set.Ioo (47 / 10 : ℝ) 5, ProbabilityTheory.gaussianPDFReal 0 1 t := by
      refine setIntegral_mono_on hconst_int
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
        measurableSet_Ioo fun t ⟨ht_lo, ht_hi⟩ ↦ ?_
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_one, sub_zero, mul_one, one_div]
      have hexp_ge : Real.exp (-25 / 2) ≤ Real.exp (-t ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hinv_ge : (1 / 4 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (by positivity) hsqrt_le
      rw [one_div] at hinv_ge
      exact mul_le_mul hinv_ge hexp_ge (Real.exp_nonneg _) (by positivity)
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hmono_int
    linarith
  have hexp_lt : Real.exp (-(20 : ℝ) ^ 2 / 16) < (3 / 40 : ℝ) * Real.exp (-25 / 2) := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he12 : (4096 : ℝ) ≤ Real.exp 12 := by
      have : (2 : ℝ) ^ 12 ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) he1 12
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      exact this
    have he25 : (4096 : ℝ) ≤ Real.exp (25 / 2) :=
      he12.trans (Real.exp_le_exp.mpr (by norm_num))
    have hsmall : Real.exp (-25 / 2) < 3 / 40 := by
      rw [show (-25 / 2 : ℝ) = -(25 / 2) by norm_num, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hsq_exp : Real.exp (-(20 : ℝ) ^ 2 / 16) = Real.exp (-25 / 2) * Real.exp (-25 / 2) := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    rw [hsq_exp]
    exact mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
  have hmono_p := (hprob_prod.symm.trans_le (measureReal_mono hsub_ev)).trans h20
  linarith

end NonVacuityAndErrata

end Papers.arxiv_1512_04658
