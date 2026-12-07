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
public import Papers.arxiv_1512_04658.NonEquispacedCone
public import Papers.arxiv_1512_04658.NonEquispacedWidth

/-!
# Global Risk Bounds for Non-Equispaced Designs (Remark 3.2)

High-probability and expected global risk bounds for the concave LSE on non-equispaced
quasi-uniform designs in Sabyasachi Chatterjee, *"An Improved Global Risk Bound in Concave
Regression"* ([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658), Remark 3.2):

1. `bellec_nonEquispacedLseOrthogonal_prob_gt`,
   `measureReal_norm_starProjection_affineDesignSubspace_gt_le`, and
   `integral_norm_starProjection_affineDesignSubspace_le`: localized Bellec oracle bound and
   `\chi^2_2` subspace tail/expectation bounds over `affineDesignSubspace x`.
2. `nonEquispaced_high_prob_risk_bound` and `nonEquispaced_expected_risk_bound`: global
   `n ^ (-4 / 5)` risk bounds for `IsQuasiUniformDesign x h_lo κ` with constant `C κ` depending
   solely on the gap ratio `κ`.
3. `nonEquispaced_high_prob_risk_bound_of_gap_bounds`,
   `nonEquispaced_expected_risk_bound_of_gap_bounds`,
   `nonEquispaced_high_prob_risk_bound_of_strictMono`, and
   `nonEquispaced_expected_risk_bound_of_strictMono`: explicit specializations to `[c₁ / n, c₂ / n]`
   gap bounds and arbitrary strictly increasing designs via `max_gap / min_gap`.
4. `exists_nonEquispacedConcave_nonvacuity_witness`: non-degenerate witness on the genuinely
   non-equispaced quasi-uniform grid `![0, 1, 3, 4]`.

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`, Remark 3.2, lines 454--456). The headline
high-probability risk bounds hold with the exact `2 + 17 * v` linear factor; the auxiliary
`\chi^2_2` tail bound `measureReal_norm_starProjection_affineDesignSubspace_gt_le` uses the
Laurent–Massart / Hsu–Kakade–Zhang `x ^ 2 / 8` term (see `README.md`).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_1512_04658

private lemma probReal_inter_gt_of_compl_lt_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

private lemma bellec_add_subspace_finrank_two_prob_gt_ne {n : ℕ}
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
    {v : ℝ} (hv : 0 < v) :
    1 - Real.exp (-v) - Real.exp (-v ^ 2 / 16) < P.real {ω |
      ‖Optimization.metricProj K (μstar + z ω) - μstar‖ ^ 2 +
          ‖L.starProjection (z ω)‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj K μstar‖ ^ 2 +
          2 * s ^ 2 + σ ^ 2 * (2 + 17 * v)} := by
  let u : ℝ := if v ≤ 1 then 3 * v else if v ≤ 12 then 2 * v else (3 / 2 : ℝ) * v
  let t : ℝ := if v ≤ 1 then v ^ 2 / 16 else if v ≤ 12 then v else 2 * v
  have hu_pos : 0 < u := by dsimp only [u]; split_ifs <;> linarith
  have ht_nn : 0 ≤ t := by dsimp only [t]; split_ifs <;> positivity
  have hlin : 4 * u + 2 * (1 + 2 * √t + 2 * t) ≤ 2 + 17 * v := by
    by_cases hv1 : v ≤ 1
    · simp only [u, t, hv1, ↓reduceIte]
      have hrt : √(v ^ 2 / 16) = v / 4 := by
        rw [show v ^ 2 / 16 = (v / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hrt]
      nlinarith
    · by_cases hv12 : v ≤ 12
      · simp only [u, t, hv1, ↓reduceIte, hv12]
        have hv_gt : 1 < v := not_le.mp hv1
        have hrt : √v ≤ v := by rw [Real.sqrt_le_iff]; refine ⟨hv.le, ?_⟩; nlinarith
        linarith
      · simp only [u, t, hv1, ↓reduceIte, hv12]
        have hv_gt12 : 12 < v := not_le.mp hv12
        have hrt : 2 * √(2 * v) ≤ v := by
          calc 2 * √(2 * v) = √(2 ^ 2) * √(2 * v) := by rw [Real.sqrt_sq (by norm_num)]
            _ = √(2 ^ 2 * (2 * v)) := (Real.sqrt_mul (by positivity) _).symm
            _ ≤ √(v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = v := Real.sqrt_sq hv.le
        linarith
  have htail : Real.exp (-u) + Real.exp (-t) ≤ Real.exp (-v) + Real.exp (-v ^ 2 / 16) := by
    by_cases hv1 : v ≤ 1
    · simp only [u, t, hv1, ↓reduceIte]
      have h1 : Real.exp (-(3 * v)) ≤ Real.exp (-v) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(v ^ 2 / 16)) = Real.exp (-v ^ 2 / 16) := by ring_nf
      linarith
    · by_cases hv12 : v ≤ 12
      · simp only [u, t, hv1, ↓reduceIte, hv12]
        have h1 : Real.exp (-(2 * v)) ≤ Real.exp (-v ^ 2 / 16) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith
      · simp only [u, t, hv1, ↓reduceIte, hv12]
        have hv_gt12 : 12 < v := not_le.mp hv12
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he_neg1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
        have he_half : Real.exp (-v / 2) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith)).trans he_neg1
        have he_full : Real.exp (-v) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith)).trans he_neg1
        have hp1 : Real.exp (-((3 / 2 : ℝ) * v)) = Real.exp (-v) * Real.exp (-v / 2) := by
          rw [← Real.exp_add]; ring_nf
        have hp2 : Real.exp (-(2 * v)) = Real.exp (-v) * Real.exp (-v) := by
          rw [← Real.exp_add]; ring_nf
        have hs1 : Real.exp (-((3 / 2 : ℝ) * v)) ≤ (1 / 2 : ℝ) * Real.exp (-v) := by
          rw [hp1]
          exact (mul_le_mul_of_nonneg_left he_half (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
        have hs2 : Real.exp (-(2 * v)) ≤ (1 / 2 : ℝ) * Real.exp (-v) := by
          rw [hp2]
          exact (mul_le_mul_of_nonneg_left he_full (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
        linarith [Real.exp_pos (-v ^ 2 / 16)]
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
      ‖μstar - Optimization.metricProj K μstar‖ ^ 2 + 2 * s ^ 2 + σ ^ 2 * (2 + 17 * v)}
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
    have hσ_mul : σ ^ 2 * (4 * u + 2 * (1 + 2 * √t + 2 * t)) ≤ σ ^ 2 * (2 + 17 * v) :=
      mul_le_mul_of_nonneg_left hlin (sq_nonneg σ)
    have h2nat : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2nat] at h2
    nlinarith [sq_nonneg s]
  have hinter := probReal_inter_gt_of_compl_lt_ne hE₁_meas hE₂_meas hprob1 hP_E₂
  exact (by linarith : 1 - Real.exp (-v) - Real.exp (-v ^ 2 / 16) ≤
    1 - Real.exp (-u) - Real.exp (-t)).trans_lt (hinter.trans_le (measureReal_mono hsub))

/-- Localized high-probability Bellec oracle inequality on
`nonEquispacedConcaveCone x ∩ (affineDesignSubspace x)ᗮ`. -/
theorem bellec_nonEquispacedLseOrthogonal_prob_gt {n : ℕ} (x : Fin n → ℝ)
    {θstar : EuclideanSpace ℝ (Fin n)}
    (hθstar : θstar ∈ nonEquispacedConcaveCone x ∩
      ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {s : ℝ} (hs : 0 < s)
    (hloc : ∫ ω, sSup ((fun ν ↦ ⟪z ω, ν - θstar⟫_ℝ) ''
      ((nonEquispacedConcaveCone x ∩
        ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) ∩
        Metric.closedBall θstar s)) ∂P ≤ s ^ 2 / 2)
    {u : ℝ} (hu : 0 < u) :
    1 - Real.exp (-u) < P.real {ω |
      ‖nonEquispacedLseOrthogonal x (θstar + z ω) - θstar‖ ^ 2 ≤
        2 * max (s ^ 2) (8 * σ ^ 2 * u)} := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    nonEquispacedConcaveCone x ∩ ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
  have hne : K.Nonempty := Optimization.nonempty_inter_orthogonal_of_add_mem
    (nonempty_nonEquispacedConcaveCone x) (affineDesignSubspace x)
    fun _ hθ _ hv ↦ add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace hθ hv
  have hcl : IsClosed K :=
    Optimization.isClosed_inter_orthogonal (isClosed_nonEquispacedConcaveCone x) _
  have hcv : Convex ℝ K :=
    Optimization.convex_inter_orthogonal (convex_nonEquispacedConcaveCone x) _
  have hproj_self : Optimization.metricProj K θstar = θstar :=
    Optimization.metricProj_eq_self hθstar
  have hloc' : ∫ ω, Optimization.localizedInnerSup K (Optimization.metricProj K θstar) s (z ω) ∂P ≤
      s ^ 2 / 2 := by
    simpa only [hproj_self, Optimization.localizedInnerSup_def] using hloc
  have hb := ProbabilityTheory.bellec_localized_metricProj_max_prob_gt
    hne hcl hcv θstar hσ hindep hlaw hs hloc' hu
  dsimp only [K] at hproj_self hb
  simpa only [hproj_self, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, nonEquispacedLseOrthogonal_def] using hb

/-- Subspace projection tail bound for `affineDesignSubspace x` (`finrank ≤ 2`). -/
theorem measureReal_norm_starProjection_affineDesignSubspace_gt_le {n : ℕ} (x : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {u : ℝ} (hu : 0 < u) :
    P.real {ω | σ ^ 2 * (2 + u + u ^ 2 / 8) <
      ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2} ≤ Real.exp (-u ^ 2 / 16) := by
  have ht : 0 ≤ u ^ 2 / 16 := by positivity
  have htail := ProbabilityTheory.measureReal_norm_starProjection_sq_gt_finrank_gaussianCoord_le
    (affineDesignSubspace x) hσ hindep hlaw ht
  have hd : (Module.finrank ℝ (affineDesignSubspace x) : ℝ) ≤ 2 := by
    exact_mod_cast finrank_affineDesignSubspace_le_two x
  have hsqrt_le : 2 * √((Module.finrank ℝ (affineDesignSubspace x) : ℝ) * (u ^ 2 / 16)) ≤ u := by
    have h1 : (Module.finrank ℝ (affineDesignSubspace x) : ℝ) * (u ^ 2 / 16) ≤ 2 * (u ^ 2 / 16) :=
      mul_le_mul_of_nonneg_right hd ht
    have h2 : √((Module.finrank ℝ (affineDesignSubspace x) : ℝ) * (u ^ 2 / 16)) ≤
        √(2 * (u ^ 2 / 16)) := Real.sqrt_le_sqrt h1
    have h3 : √(2 * (u ^ 2 / 16)) = √2 * (u / 4) := by
      rw [show 2 * (u ^ 2 / 16) = 2 * (u / 4) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hrt2 : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    nlinarith
  have hthresh : σ ^ 2 * ((Module.finrank ℝ (affineDesignSubspace x) : ℝ) +
      2 * √((Module.finrank ℝ (affineDesignSubspace x) : ℝ) * (u ^ 2 / 16)) + 2 * (u ^ 2 / 16)) ≤
      σ ^ 2 * (2 + u + u ^ 2 / 8) := by
    nlinarith [sq_nonneg σ]
  have hsub : {ω | σ ^ 2 * (2 + u + u ^ 2 / 8) <
      ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2} ⊆
      {ω | σ ^ 2 * ((Module.finrank ℝ (affineDesignSubspace x) : ℝ) +
        2 * √((Module.finrank ℝ (affineDesignSubspace x) : ℝ) * (u ^ 2 / 16)) + 2 * (u ^ 2 / 16)) <
        ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2} :=
    fun _ (hω : _ < _) ↦ hthresh.trans_lt hω
  exact (measureReal_mono hsub).trans (htail.trans (le_of_eq (by ring_nf)))

/-- Second-moment bound for `‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2`. -/
theorem integral_norm_starProjection_affineDesignSubspace_le {n : ℕ} (x : Fin n → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2 ∂P ≤ 2 * σ ^ 2 := by
  rw [ProbabilityTheory.integral_norm_starProjection_sq_gaussianCoord
    (affineDesignSubspace x) hσ hindep hlaw]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast finrank_affineDesignSubspace_le_two x)
    (sq_nonneg σ)

/-- **Non-equispaced high-probability global risk bound (Remark 3.2):**
There exists a function `C : ℝ → ℝ` (`0 < C κ` for `1 ≤ κ`) depending solely on `κ` such that for
any quasi-uniform design `IsQuasiUniformDesign x h_lo κ` (`0 < n`),
`θstar ∈ nonEquispacedConcaveCone x`, `0 ≤ σ`, and `0 < v`, with probability strictly greater than
`1 - exp (-v) - exp (-v ^ 2 / 16)`,
`(1 / n) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤`
`(1 / n) * σ ^ 2 * (2 + 17 * v) +`
`C κ * σ ^ (8 / 5) * (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5) *`
`  n ^ (-(4 / 5))`. -/
theorem nonEquispaced_high_prob_risk_bound.{u} :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {x : Fin n → ℝ} {h_lo κ : ℝ}, IsQuasiUniformDesign x h_lo κ →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ nonEquispacedConcaveCone x →
      ∀ {σ v : ℝ}, 0 ≤ σ → 0 < v →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        1 - Real.exp (-v) - Real.exp (-v ^ 2 / 16) < P.real {ω |
          (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤
            (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * v) +
              C κ * σ ^ (8 / 5 : ℝ) *
                (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
                (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hrad⟩ := exists_const_gaussSupFunNonEquispaced_le_half_sq.{u}
  refine ⟨fun κ ↦ 2 * (C₀ κ) ^ (8 / 5 : ℝ),
    fun κ hκ ↦ mul_pos two_pos (Real.rpow_pos_of_pos (hC₀_pos κ hκ) _),
    fun {n} hn {x} {h_lo κ} hx θstar hθstar σ v hσ hv Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set L := affineDesignSubspace x
  set μstar := Lᗮ.starProjection θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_zero := ProbabilityTheory.ae_eq_zero_of_gaussianCoord_zero hlaw
    have hae_ev : ({ω | (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤
        (1 / (n : ℝ)) * (0 : ℝ) ^ 2 * (2 + 17 * v) +
          2 * (C₀ κ) ^ (8 / 5 : ℝ) * (0 : ℝ) ^ (8 / 5 : ℝ) *
            (vecRange μstar + 0) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))} : Set Ω) =ᵐ[P]
        Set.univ :=
      hae_zero.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        change (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤ _
        rw [hω, add_zero, nonEquispacedLse_def, Optimization.metricProj_eq_self hθstar,
          sub_self, norm_zero]
        simp⟩
    rw [measureReal_congr hae_ev, probReal_univ]
    linarith [Real.exp_pos (-v), Real.exp_pos (-v ^ 2 / 16)]
  · have hμ_mem : μstar ∈ nonEquispacedConcaveCone x ∩ (Lᗮ : Set (EuclideanSpace ℝ (Fin n))) :=
      Optimization.starProjection_orthogonal_mem_inter
        (fun _ hθ _ hw ↦ add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace hθ hw)
        hθstar
    obtain ⟨hs_pos, hs_sq, hloc_full⟩ := hrad hn hx hμ_mem.1 hσ_pos hindep hlaw
    set s : ℝ :=
      (C₀ κ * σ * (vecRange μstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
    let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
      nonEquispacedConcaveCone x ∩ (Lᗮ : Set (EuclideanSpace ℝ (Fin n)))
    have hne : Korth.Nonempty := Optimization.nonempty_inter_orthogonal_of_add_mem
      (nonempty_nonEquispacedConcaveCone x) (affineDesignSubspace x)
      fun _ hθ _ hv ↦ add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace hθ hv
    have hcl : IsClosed Korth :=
      Optimization.isClosed_inter_orthogonal (isClosed_nonEquispacedConcaveCone x) _
    have hcv : Convex ℝ Korth :=
      Optimization.convex_inter_orthogonal (convex_nonEquispacedConcaveCone x) _
    have hproj_self : Optimization.metricProj Korth μstar = μstar :=
      Optimization.metricProj_eq_self hμ_mem
    have hloc_orth : ∫ ω, Optimization.localizedInnerSup Korth
        (Optimization.metricProj Korth μstar) s (z ω) ∂P ≤ s ^ 2 / 2 := by
      have hint_orth := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := Korth ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hint_full := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := nonEquispacedConcaveCone x ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem.1, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hmono := integral_mono hint_orth hint_full fun ω ↦
        csSup_le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
          ⟨0, ⟨μstar, ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩, by
            dsimp only; rw [sub_self, inner_zero_right]⟩⟩
          (Set.image_mono (Set.inter_subset_inter_left _ fun _ h ↦ h.1))
      simpa only [hproj_self, Optimization.localizedInnerSup_def, gaussSupFunNonEquispaced_def,
        gaussSupSet_def] using hmono.trans hloc_full
    have hcomb := bellec_add_subspace_finrank_two_prob_gt_ne hne hcl hcv
      (finrank_affineDesignSubspace_le_two x) μstar hσ_pos hindep hlaw hs_pos hloc_orth hv
    have hsub : {ω | ‖Optimization.metricProj Korth (μstar + z ω) - μstar‖ ^ 2 +
          ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2 ≤
        ‖μstar - Optimization.metricProj Korth μstar‖ ^ 2 +
          2 * s ^ 2 + σ ^ 2 * (2 + 17 * v)} ⊆
        {ω | (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤
          (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * v) +
            2 * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
      intro ω hω
      change ‖Optimization.metricProj Korth (μstar + z ω) - μstar‖ ^ 2 +
          ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2 ≤ _ at hω
      change (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤ _
      rw [hproj_self, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
        ← nonEquispacedLseOrthogonal_def, ← norm_nonEquispacedLse_add_sub_sq x θstar (z ω)] at hω
      have hdiv_n : (1 / (n : ℝ)) * (2 * s ^ 2) =
          2 * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [hs_sq]
        have hnrpow : (1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
        calc (1 / (n : ℝ)) * (2 * ((C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
            = 2 * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * ((1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
              ring
          _ = 2 * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by rw [hnrpow]
      have hmul_le := mul_le_mul_of_nonneg_left hω (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith
    exact hcomb.trans_le (measureReal_mono hsub)

/-- **Non-equispaced expected global risk bound (Remark 3.2):**
There exists a function `C : ℝ → ℝ` (`0 < C κ` for `1 ≤ κ`) depending solely on `κ` such that for
any quasi-uniform design `IsQuasiUniformDesign x h_lo κ` (`0 < n`),
`θstar ∈ nonEquispacedConcaveCone x`, and `0 ≤ σ`,
`mseRisk P (fun ω ↦ nonEquispacedLse x (θstar + z ω)) θstar ≤`
`C κ * σ ^ (8 / 5) * (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5) *`
`  n ^ (-(4 / 5)) + 2 * σ ^ 2 / n`. -/
theorem nonEquispaced_expected_risk_bound.{u} :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {x : Fin n → ℝ} {h_lo κ : ℝ}, IsQuasiUniformDesign x h_lo κ →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ nonEquispacedConcaveCone x →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        mseRisk P (fun ω ↦ nonEquispacedLse x (θstar + z ω)) θstar ≤
          C κ * σ ^ (8 / 5 : ℝ) *
            (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) + 2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hrad⟩ := exists_const_gaussSupFunNonEquispaced_le_half_sq.{u}
  refine ⟨fun κ ↦ (3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) + 4,
    fun κ hκ ↦ by have := Real.rpow_pos_of_pos (hC₀_pos κ hκ) (8 / 5 : ℝ); positivity,
    fun {n} hn {x} {h_lo κ} hx θstar hθstar σ hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set μstar := (affineDesignSubspace x)ᗮ.starProjection θstar
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hae_zero := ProbabilityTheory.ae_eq_zero_of_gaussianCoord_zero hlaw
    have hae_integrand :
        (fun ω ↦ (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2) =ᵐ[P]
          fun _ ↦ (0 : ℝ) :=
      hae_zero.mono fun ω hω ↦ by
        simp only [hω, add_zero, nonEquispacedLse_def, Optimization.metricProj_eq_self hθstar,
          sub_self, norm_zero]
        norm_num
    rw [mseRisk_def, integral_congr_ae hae_integrand, integral_zero,
      Real.zero_rpow (by norm_num : (8 / 5 : ℝ) ≠ 0)]
    simp
  · have hμ_mem : μstar ∈ nonEquispacedConcaveCone x ∩
        ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n))) :=
      Optimization.starProjection_orthogonal_mem_inter
        (fun _ hθ _ hw ↦ add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace hθ hw)
        hθstar
    obtain ⟨hs_pos, hs_sq, hloc_full⟩ := hrad hn hx hμ_mem.1 hσ_pos hindep hlaw
    set s : ℝ :=
      (C₀ κ * σ * (vecRange μstar + σ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) ^ (4 / 5 : ℝ)
    let Korth : Set (EuclideanSpace ℝ (Fin n)) :=
      nonEquispacedConcaveCone x ∩ ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n)))
    have hne : Korth.Nonempty := Optimization.nonempty_inter_orthogonal_of_add_mem
      (nonempty_nonEquispacedConcaveCone x) (affineDesignSubspace x)
      fun _ hθ _ hw ↦ add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace hθ hw
    have hcl : IsClosed Korth :=
      Optimization.isClosed_inter_orthogonal (isClosed_nonEquispacedConcaveCone x) _
    have hcv : Convex ℝ Korth :=
      Optimization.convex_inter_orthogonal (convex_nonEquispacedConcaveCone x) _
    have hloc_orth : ∫ ω, Optimization.localizedInnerSup Korth
        (Optimization.metricProj Korth μstar) s (z ω) ∂P ≤ s ^ 2 / 2 := by
      have hproj_self : Optimization.metricProj Korth μstar = μstar :=
        Optimization.metricProj_eq_self hμ_mem
      have hint_orth := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := Korth ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hint_full := ProbabilityTheory.integrable_sSup_inner_sub_gaussianCoord
        (F := nonEquispacedConcaveCone x ∩ Metric.closedBall μstar s)
        (Metric.isBounded_closedBall.subset Set.inter_subset_right)
        ⟨hμ_mem.1, Metric.mem_closedBall_self hs_pos.le⟩ hσ_pos.le hindep hlaw
      have hmono := integral_mono hint_orth hint_full fun ω ↦
        csSup_le_csSup (bddAbove_inner_image_inter_closedBall _ _ _ _)
          ⟨0, ⟨μstar, ⟨hμ_mem, Metric.mem_closedBall_self hs_pos.le⟩, by
            dsimp only; rw [sub_self, inner_zero_right]⟩⟩
          (Set.image_mono (Set.inter_subset_inter_left _ fun _ h ↦ h.1))
      simpa only [hproj_self, Optimization.localizedInnerSup_def, gaussSupFunNonEquispaced_def,
        gaussSupSet_def] using hmono.trans hloc_full
    have horth_int := ProbabilityTheory.bellec_localized_metricProj_integral_le
      hne hcl hcv μstar hσ_pos.le hindep hlaw hs_pos hloc_orth
    rw [Optimization.metricProj_eq_self hμ_mem, sub_self, norm_zero] at horth_int
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at horth_int
    have hsub_int := integral_norm_starProjection_affineDesignSubspace_le x hσ_pos.le hindep hlaw
    have hi1 : Integrable (fun ω ↦ ‖nonEquispacedLseOrthogonal x (μstar + z ω) - μstar‖ ^ 2) P :=
      ProbabilityTheory.integrable_norm_metricProj_add_sub_sq_gaussianCoord
        Korth μstar hσ_pos.le hindep hlaw
    have hi2 := ProbabilityTheory.integrable_norm_starProjection_sq_gaussianCoord
      (affineDesignSubspace x) hσ_pos.le hindep hlaw
    rw [mseRisk_def, integral_const_mul]
    simp_rw [norm_nonEquispacedLse_add_sub_sq x θstar]
    rw [integral_add hi1 hi2]
    have htot_le : (1 / (n : ℝ)) *
        (∫ ω, ‖nonEquispacedLseOrthogonal x (μstar + z ω) - μstar‖ ^ 2 ∂P +
          ∫ ω, ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2 ∂P) ≤
        (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) + 2 * σ ^ 2 / (n : ℝ) := by
      have h1 : ∫ ω, ‖nonEquispacedLseOrthogonal x (μstar + z ω) - μstar‖ ^ 2 ∂P +
          ∫ ω, ‖(affineDesignSubspace x).starProjection (z ω)‖ ^ 2 ∂P ≤
          ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) + 2 * σ ^ 2 := add_le_add horth_int hsub_int
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (n : ℝ))
      linarith [show (1 / (n : ℝ)) * (2 * σ ^ 2) = 2 * σ ^ 2 / (n : ℝ) by ring]
    have habsorb : (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2 + 4 * σ ^ 2) ≤
        ((3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) + 4) * σ ^ (8 / 5 : ℝ) *
          (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      have hV_nn : 0 ≤ vecRange μstar := vecRange_nonneg μstar
      have hnrpow : (1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ) = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      have hs_term : (1 / (n : ℝ)) * ((3 / 2 : ℝ) * s ^ 2) =
          (3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        rw [hs_sq]
        calc (1 / (n : ℝ)) * ((3 / 2 : ℝ) * ((C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
              (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ)))
            = (3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
                (vecRange μstar + σ) ^ (2 / 5 : ℝ) * ((1 / (n : ℝ)) * (n : ℝ) ^ (1 / 5 : ℝ)) := by
              ring
          _ = (3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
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
      have hdist : ((3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) + 4) * σ ^ (8 / 5 : ℝ) *
          (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) =
          (3 / 2 : ℝ) * (C₀ κ) ^ (8 / 5 : ℝ) * σ ^ (8 / 5 : ℝ) *
            (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
          4 * σ ^ (8 / 5 : ℝ) * (vecRange μstar + σ) ^ (2 / 5 : ℝ) * (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
        ring
      linarith
    linarith

/-- **Remark 3.2 high-probability risk bound for `[c₁ / n, c₂ / n]` gap bounds:**
For any `0 < c₁ ≤ c₂`, any design with `c₁ / n ≤ x_{i+1} - x_i ≤ c₂ / n` enjoys the global
`n ^ (-4 / 5)` high-probability bound with constant `C (c₂ / c₁)`. -/
theorem nonEquispaced_high_prob_risk_bound_of_gap_bounds.{u} :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {x : Fin n → ℝ} {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ →
      (∀ (i : ℕ) (hi : i + 1 < n),
        c₁ / (n : ℝ) ≤ x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ∧
          x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ≤ c₂ / (n : ℝ)) →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ nonEquispacedConcaveCone x →
      ∀ {σ v : ℝ}, 0 ≤ σ → 0 < v →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        1 - Real.exp (-v) - Real.exp (-v ^ 2 / 16) < P.real {ω |
          (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤
            (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * v) +
              C (c₂ / c₁) * σ ^ (8 / 5 : ℝ) *
                (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
                (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
  obtain ⟨C, hC_pos, hbd⟩ := nonEquispaced_high_prob_risk_bound.{u}
  exact ⟨C, hC_pos, fun hn x c₁ c₂ hc₁ hc hgap θstar hθstar σ v hσ hv Ω _ P _ z hindep hlaw ↦
    hbd hn (isQuasiUniformDesign_of_gap_bounds hn hc₁ hc hgap) hθstar hσ hv hindep hlaw⟩

/-- **Remark 3.2 expected risk bound for `[c₁ / n, c₂ / n]` gap bounds:**
For any `0 < c₁ ≤ c₂`, any design with `c₁ / n ≤ x_{i+1} - x_i ≤ c₂ / n` enjoys the global
`n ^ (-4 / 5)` expected risk bound with constant `C (c₂ / c₁)`. -/
theorem nonEquispaced_expected_risk_bound_of_gap_bounds.{u} :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {x : Fin n → ℝ} {c₁ c₂ : ℝ}, 0 < c₁ → c₁ ≤ c₂ →
      (∀ (i : ℕ) (hi : i + 1 < n),
        c₁ / (n : ℝ) ≤ x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ∧
          x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ≤ c₂ / (n : ℝ)) →
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ nonEquispacedConcaveCone x →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        mseRisk P (fun ω ↦ nonEquispacedLse x (θstar + z ω)) θstar ≤
          C (c₂ / c₁) * σ ^ (8 / 5 : ℝ) *
            (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) + 2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := nonEquispaced_expected_risk_bound.{u}
  exact ⟨C, hC_pos, fun hn x c₁ c₂ hc₁ hc hgap θstar hθstar σ hσ Ω _ P _ z hindep hlaw ↦
    hbd hn (isQuasiUniformDesign_of_gap_bounds hn hc₁ hc hgap) hθstar hσ hindep hlaw⟩

/-- **Remark 3.2 high-probability risk bound for arbitrary `StrictMono x` (`2 ≤ n`):**
For any strictly increasing design `x` (`2 ≤ n`), the global `n ^ (-4 / 5)` high-probability bound
holds with constant `C (max_gap / min_gap)`. -/
theorem nonEquispaced_high_prob_risk_bound_of_strictMono.{u} :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧ ∀ {n : ℕ} (hn : 2 ≤ n)
      {x : Fin n → ℝ}, StrictMono x →
      let hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      let gap : Fin (n - 1) → ℝ := fun j ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩
      let κ : ℝ := Finset.univ.sup' hne gap / Finset.univ.inf' hne gap
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ nonEquispacedConcaveCone x →
      ∀ {σ v : ℝ}, 0 ≤ σ → 0 < v →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        1 - Real.exp (-v) - Real.exp (-v ^ 2 / 16) < P.real {ω |
          (1 / (n : ℝ)) * ‖nonEquispacedLse x (θstar + z ω) - θstar‖ ^ 2 ≤
            (1 / (n : ℝ)) * σ ^ 2 * (2 + 17 * v) +
              C κ * σ ^ (8 / 5 : ℝ) *
                (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
                (n : ℝ) ^ (-(4 / 5 : ℝ))} := by
  obtain ⟨C, hC_pos, hbd⟩ := nonEquispaced_high_prob_risk_bound.{u}
  refine ⟨C, hC_pos, fun {n} hn x hx θstar hθstar σ v hσ hv Ω _ P _ z hindep hlaw ↦ ?_⟩
  let hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let gap : Fin (n - 1) → ℝ := fun j ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩
  set h_lo : ℝ := Finset.univ.inf' hne gap
  set h_hi : ℝ := Finset.univ.sup' hne gap
  set κ : ℝ := h_hi / h_lo
  have hgap_pos : ∀ j : Fin (n - 1), 0 < gap j := fun j ↦
    sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne gap
  have hlo_pos : 0 < h_lo := (hgap_pos i₀).trans_eq hi₀.symm
  have hlo_le_hi : h_lo ≤ h_hi :=
    (Finset.inf'_le gap (Finset.mem_univ i₀)).trans (Finset.le_sup' gap (Finset.mem_univ i₀))
  have hx_qu : IsQuasiUniformDesign x h_lo κ := by
    refine ⟨hlo_pos, (one_le_div hlo_pos).mpr hlo_le_hi, fun i hi ↦ ?_⟩
    have hm1 := Finset.inf'_le gap (Finset.mem_univ (⟨i, by omega⟩ : Fin (n - 1)))
    have hm2 := Finset.le_sup' gap (Finset.mem_univ (⟨i, by omega⟩ : Fin (n - 1)))
    have hmul : κ * h_lo = h_hi := div_mul_cancel₀ h_hi hlo_pos.ne'
    exact ⟨hm1, hm2.trans_eq hmul.symm⟩
  exact hbd (by omega) hx_qu hθstar hσ hv hindep hlaw

/-- **Remark 3.2 expected risk bound for arbitrary `StrictMono x` (`2 ≤ n`):**
For any strictly increasing design `x` (`2 ≤ n`), the global `n ^ (-4 / 5)` expected risk bound
holds with constant `C (max_gap / min_gap)`. -/
theorem nonEquispaced_expected_risk_bound_of_strictMono.{u} :
    ∃ C : ℝ → ℝ, (∀ κ : ℝ, 1 ≤ κ → 0 < C κ) ∧ ∀ {n : ℕ} (hn : 2 ≤ n)
      {x : Fin n → ℝ}, StrictMono x →
      let hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      let gap : Fin (n - 1) → ℝ := fun j ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩
      let κ : ℝ := Finset.univ.sup' hne gap / Finset.univ.inf' hne gap
      {θstar : EuclideanSpace ℝ (Fin n)} → θstar ∈ nonEquispacedConcaveCone x →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {z : Ω → EuclideanSpace ℝ (Fin n)},
        ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P →
        (∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
          (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) →
        mseRisk P (fun ω ↦ nonEquispacedLse x (θstar + z ω)) θstar ≤
          C κ * σ ^ (8 / 5 : ℝ) *
            (vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) + σ) ^ (2 / 5 : ℝ) *
            (n : ℝ) ^ (-(4 / 5 : ℝ)) + 2 * σ ^ 2 / (n : ℝ) := by
  obtain ⟨C, hC_pos, hbd⟩ := nonEquispaced_expected_risk_bound.{u}
  refine ⟨C, hC_pos, fun {n} hn x hx θstar hθstar σ hσ Ω _ P _ z hindep hlaw ↦ ?_⟩
  let hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let gap : Fin (n - 1) → ℝ := fun j ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩
  set h_lo : ℝ := Finset.univ.inf' hne gap
  set h_hi : ℝ := Finset.univ.sup' hne gap
  set κ : ℝ := h_hi / h_lo
  have hgap_pos : ∀ j : Fin (n - 1), 0 < gap j := fun j ↦
    sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne gap
  have hlo_pos : 0 < h_lo := (hgap_pos i₀).trans_eq hi₀.symm
  have hlo_le_hi : h_lo ≤ h_hi :=
    (Finset.inf'_le gap (Finset.mem_univ i₀)).trans (Finset.le_sup' gap (Finset.mem_univ i₀))
  have hx_qu : IsQuasiUniformDesign x h_lo κ := by
    refine ⟨hlo_pos, (one_le_div hlo_pos).mpr hlo_le_hi, fun i hi ↦ ?_⟩
    have hm1 := Finset.inf'_le gap (Finset.mem_univ (⟨i, by omega⟩ : Fin (n - 1)))
    have hm2 := Finset.le_sup' gap (Finset.mem_univ (⟨i, by omega⟩ : Fin (n - 1)))
    have hmul : κ * h_lo = h_hi := div_mul_cancel₀ h_hi hlo_pos.ne'
    exact ⟨hm1, hm2.trans_eq hmul.symm⟩
  exact hbd (by omega) hx_qu hθstar hσ hindep hlaw

/-- **Non-equispaced non-vacuity witness**: the genuinely non-equispaced quasi-uniform grid
`x = ![0, 1, 3, 4]` (`h_lo = 1`, `κ = 2`, gaps `(1, 2, 1)`) and the non-affine sequence
`θstar = ![0, 3, 3, 0]` jointly satisfy `IsQuasiUniformDesign`, membership in
`nonEquispacedConcaveCone x`, non-membership in `affineDesignSubspace x`, and strictly positive
orthogonal-projection range `0 < vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar)`. -/
theorem exists_nonEquispacedConcave_nonvacuity_witness :
    let x : Fin 4 → ℝ := ![0, 1, 3, 4]
    IsQuasiUniformDesign x 1 2 ∧
    ∃ θstar : EuclideanSpace ℝ (Fin 4),
      θstar ∈ nonEquispacedConcaveCone x ∧
      θstar ∉ affineDesignSubspace x ∧
      0 < vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) := by
  let x : Fin 4 → ℝ := ![0, 1, 3, 4]
  have hx : IsQuasiUniformDesign x 1 2 := by
    refine ⟨by norm_num, by norm_num, fun i hi ↦ ?_⟩
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi012 with rfl | rfl | rfl <;> norm_num [x]
  refine ⟨hx, ?_⟩
  let θstar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 3, 3, 0]
  have hcone : θstar ∈ nonEquispacedConcaveCone x := by
    intro i hi
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl <;> norm_num [x, θstar]
  have hnot_aff : θstar ∉ affineDesignSubspace x := by
    rw [mem_affineDesignSubspace_iff]
    rintro ⟨a, b, hab⟩
    have h0 := hab 0; have h1 := hab 1; have h2 := hab 2
    simp only [x, θstar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h0 h1 h2
    linarith
  have hrange_pos : 0 < vecRange ((affineDesignSubspace x)ᗮ.starProjection θstar) := by
    have hnn := vecRange_nonneg ((affineDesignSubspace x)ᗮ.starProjection θstar)
    refine lt_of_le_of_ne hnn fun hzero ↦ hnot_aff ?_
    set μ := (affineDesignSubspace x)ᗮ.starProjection θstar
    have hmax : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 ↦ μ.ofLp i) =
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 4 ↦ μ.ofLp i) := by
      have hv := vecRange_def μ
      simp only [Nat.ofNat_pos, ↓reduceDIte] at hv
      linarith [hzero.symm]
    set c : ℝ := μ.ofLp 0
    have hconst : μ = c • onesVec 4 := by
      ext i
      have hle : μ.ofLp i ≤ c :=
        (Finset.le_sup' (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ i)).trans_eq hmax |>.trans
          (Finset.inf'_le (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ 0))
      have hge : c ≤ μ.ofLp i :=
        (Finset.le_sup' (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ 0)).trans_eq hmax |>.trans
          (Finset.inf'_le (fun j : Fin 4 ↦ μ.ofLp j) (Finset.mem_univ i))
      simp [c, le_antisymm hle hge]
    have hμ_in_L : μ ∈ affineDesignSubspace x := by
      rw [hconst]
      exact (affineDesignSubspace x).smul_mem c (Submodule.subset_span (by simp))
    have hμ_in_orth : μ ∈ (affineDesignSubspace x)ᗮ := Submodule.starProjection_apply_mem _ θstar
    have hμ0 : μ = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp hμ_in_orth μ hμ_in_L)
    have hdecomp := Submodule.starProjection_orthogonal_val (K := affineDesignSubspace x) θstar
    change μ = θstar - (affineDesignSubspace x).starProjection θstar at hdecomp
    rw [hμ0] at hdecomp
    rw [sub_eq_zero.mp hdecomp.symm]
    exact Submodule.starProjection_apply_mem _ θstar
  exact ⟨θstar, hcone, hnot_aff, hrange_pos⟩

end Papers.arxiv_1512_04658
