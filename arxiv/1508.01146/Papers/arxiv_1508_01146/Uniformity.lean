module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael E. Beyer, "Minimizing the CDF Path
   Length: A Novel Perspective on Uniformity and Uncertainty of Bounded Distributions",
   arXiv:1508.01146 (v2), https://arxiv.org/abs/1508.01146. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1508_01146.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Uniformity Index Bounds and Unconstrained Shortest-Path Optimality

This module establishes the strict convexity of the cumulative distribution function (CDF)
arc-length integrand `u ↦ √(1 + u²)` and proves the foundational properties of the CDF path
length `L[f]` and uniformity index `U(f)` on bounded intervals `[a, b]` (`a < b`).

## Main declarations

* `strictConvexOn_sqrt_one_add_sq`: strict convexity of `u ↦ √(1 + u²)` on `ℝ`.
* `cdfPathLength_ge_diag`, `cdfPathLength_eq_diag_iff`,
  `cdfPathLength_eq_diag_iff_of_continuousOn`: Jensen lower bound
  `√(1 + (b - a)²) ≤ cdfPathLength a b f` for every probability density `f` on `[a, b]`, with
  equality if and only if `f` agrees a.e. (or everywhere when continuous on `[a, b]`) with
  `uniformDensity a b`.
* `cdfPathLength_le_one_add_sub`: degenerate step-function upper bound
  `cdfPathLength a b f ≤ 1 + (b - a)`.
* `inv_sqrt_two_le_diag_div_one_add`, `uniformityIndex_bounds`: double-sided bounds
  `1 / √2 ≤ √(1 + (b - a)²) / (1 + b - a) ≤ uniformityIndex a b f ≤ 1`.
* `uniformityIndex_eq_one_iff`, `uniformityIndex_eq_one_iff_of_continuousOn`: characterization of
  maximum uniformity `uniformityIndex a b f = 1`.
* `uniformityIndex_le_iff_cdfPathLength_ge`, `uniformityIndex_lt_iff_cdfPathLength_gt`:
  order-reversing equivalence between maximizing `uniformityIndex a b` and minimizing
  `cdfPathLength a b`.
* `uniformDensity_isMinOn_cdfPathLength`, `uniformDensity_isMaxOn_uniformityIndex`: unconstrained
  (`m = 0`) shortest-path optimality of the uniform density on `[a, b]`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v2`):
  - Section 2 (`sec:unif`, Definition: Uniformity Index, `SPDLaTeX.tex:101-125`):
    `strictConvexOn_sqrt_one_add_sq`–`uniformityIndex_lt_iff_cdfPathLength_gt`.
  - Section 5.1 (`Uniform (m=0)`, `SPDLaTeX.tex:224-225`):
    `uniformDensity_isMinOn_cdfPathLength`, `uniformDensity_isMaxOn_uniformityIndex`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_1508_01146

/-- The CDF arc-length integrand `u ↦ √(1 + u²)` is strictly convex on `ℝ`. -/
theorem strictConvexOn_sqrt_one_add_sq :
    StrictConvexOn ℝ Set.univ (fun u : ℝ => Real.sqrt (1 + u ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hR_pos : 0 < a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) :=
    add_pos (mul_pos ha (Real.sqrt_pos.mpr (by positivity)))
      (mul_pos hb (Real.sqrt_pos.mpr (by positivity)))
  rw [Real.sqrt_lt' hR_pos]
  have hxy_diff : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hcs_sq : (1 + x * y) ^ 2 < (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith
  have hcs : 1 + x * y < Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    by_cases h1 : 1 + x * y ≤ 0
    · exact h1.trans_lt (Real.sqrt_pos.mpr (by positivity))
    · push Not at h1
      calc
        1 + x * y = Real.sqrt ((1 + x * y) ^ 2) := (Real.sqrt_sq h1.le).symm
        _ < Real.sqrt ((1 + x ^ 2) * (1 + y ^ 2)) := Real.sqrt_lt_sqrt (sq_nonneg _) hcs_sq
  have h2ab : 0 < 2 * a * b := by positivity
  have h_cross :
      2 * a * b * (1 + x * y) < 2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) :=
    mul_lt_mul_of_pos_left hcs h2ab
  have h_id :
      1 + (a * x + b * y) ^ 2 =
        a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) + 2 * a * b * (1 + x * y) := by
    have hab1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    linear_combination -hab1
  have hR_sq :
      (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 =
        a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
          2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by
    calc
      (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2
          = a ^ 2 * (Real.sqrt (1 + x ^ 2)) ^ 2 + b ^ 2 * (Real.sqrt (1 + y ^ 2)) ^ 2 +
              2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by ring
      _ = a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
            2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

/-- The CDF arc-length integrand `u ↦ √(1 + u²)` is convex on `ℝ`. -/
lemma convexOn_sqrt_one_add_sq :
    ConvexOn ℝ Set.univ (fun u : ℝ => Real.sqrt (1 + u ^ 2)) :=
  strictConvexOn_sqrt_one_add_sq.convexOn

private noncomputable def intervalProbMeasure (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioc a b)

private lemma intervalProbMeasure_weight_ne_top {a b : ℝ} (hab : a < b) :
    (ENNReal.ofReal (b - a))⁻¹ ≠ ⊤ :=
  ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab))

private lemma isProbabilityMeasure_intervalProbMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalProbMeasure a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_⟩
  simp only [intervalProbMeasure, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hba) ENNReal.ofReal_ne_top

private lemma integrable_intervalProbMeasure_of_intervalIntegrable {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    Integrable g (intervalProbMeasure a b) := by
  have hg_ioc : IntegrableOn g (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hg
  exact hg_ioc.smul_measure (intervalProbMeasure_weight_ne_top hab)

private lemma integral_intervalProbMeasure {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂(intervalProbMeasure a b) = (b - a)⁻¹ * ∫ x in a..b, g x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [intervalProbMeasure, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hba.le, intervalIntegral.integral_of_le hab.le]

private lemma ae_intervalProbMeasure_iff {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} :
    f =ᵐ[intervalProbMeasure a b] g ↔ f =ᵐ[volume.restrict (Set.Ioc a b)] g := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h0 : ENNReal.ofReal (b - a) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hba
  refine ⟨fun h => ?_, fun h => Measure.ae_smul_measure h _⟩
  have h' := Measure.ae_smul_measure h (ENNReal.ofReal (b - a))
  rwa [intervalProbMeasure, smul_smul, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top,
    one_smul] at h'

private lemma continuousOn_sqrt_one_add_sq :
    ContinuousOn (fun u : ℝ => Real.sqrt (1 + u ^ 2)) Set.univ :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).continuousOn

/-- For every probability density `f` on `[a, b]`, the CDF path length is bounded below by the
straight-line diagonal distance `√(1 + (b - a)²)` between `(a, 0)` and `(b, 1)`. -/
theorem cdfPathLength_ge_diag {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    Real.sqrt (1 + (b - a) ^ 2) ≤ cdfPathLength a b f := by
  have hab : a < b := hf.lt
  have hba : 0 < b - a := sub_pos.mpr hab
  let μ := intervalProbMeasure a b
  have : IsProbabilityMeasure μ := isProbabilityMeasure_intervalProbMeasure hab
  have hf_int : Integrable f μ :=
    integrable_intervalProbMeasure_of_intervalIntegrable hab hf.intervalIntegrable
  have hsqrt_int : Integrable (fun t => Real.sqrt (1 + f t ^ 2)) μ :=
    integrable_intervalProbMeasure_of_intervalIntegrable hab
      (intervalIntegrable_sqrt_one_add_sq hf.intervalIntegrable)
  have hjen := convexOn_sqrt_one_add_sq.map_integral_le continuousOn_sqrt_one_add_sq
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf_int hsqrt_int
  have hmean : ∫ t, f t ∂μ = (b - a)⁻¹ := by
    rw [integral_intervalProbMeasure hab f, hf.integral_eq_one, mul_one]
  have havg_len : ∫ t, Real.sqrt (1 + f t ^ 2) ∂μ = (b - a)⁻¹ * cdfPathLength a b f := by
    rw [integral_intervalProbMeasure hab, cdfPathLength_def]
  have hdiag : Real.sqrt (1 + (b - a)⁻¹ ^ 2) = (b - a)⁻¹ * Real.sqrt (1 + (b - a) ^ 2) := by
    have hsq : 1 + (b - a)⁻¹ ^ 2 = (1 + (b - a) ^ 2) / (b - a) ^ 2 := by
      field_simp [hba.ne']
      ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hba.le, div_eq_inv_mul]
  rw [hmean, hdiag, havg_len] at hjen
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hba)).mp hjen

/-- A probability density `f` on `[a, b]` achieves the minimal CDF path length `√(1 + (b - a)²)`
if and only if `f` agrees Lebesgue-a.e. on `(a, b]` with `uniformDensity a b`. -/
theorem cdfPathLength_eq_diag_iff {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    cdfPathLength a b f = Real.sqrt (1 + (b - a) ^ 2) ↔
      f =ᵐ[volume.restrict (Set.Ioc a b)] uniformDensity a b := by
  have hab : a < b := hf.lt
  have hba : 0 < b - a := sub_pos.mpr hab
  let μ := intervalProbMeasure a b
  have : IsProbabilityMeasure μ := isProbabilityMeasure_intervalProbMeasure hab
  have hf_int : Integrable f μ :=
    integrable_intervalProbMeasure_of_intervalIntegrable hab hf.intervalIntegrable
  have hsqrt_int : Integrable (fun t => Real.sqrt (1 + f t ^ 2)) μ :=
    integrable_intervalProbMeasure_of_intervalIntegrable hab
      (intervalIntegrable_sqrt_one_add_sq hf.intervalIntegrable)
  have hjen_iff :
      ∫ t, Real.sqrt (1 + f t ^ 2) ∂μ = Real.sqrt (1 + (∫ t, f t ∂μ) ^ 2) ↔
        f =ᵐ[μ] Function.const ℝ (∫ t, f t ∂μ) := by
    constructor
    · intro heq
      have hstrict := strictConvexOn_sqrt_one_add_sq.ae_eq_const_or_map_average_lt
        continuousOn_sqrt_one_add_sq isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf_int hsqrt_int
      simp only [average_eq_integral] at hstrict
      exact hstrict.resolve_right (by linarith)
    · intro hae
      have hcomp :
          (fun t => Real.sqrt (1 + f t ^ 2)) =ᵐ[μ]
            fun _ => Real.sqrt (1 + (∫ t, f t ∂μ) ^ 2) :=
        hae.mono fun t ht => by
          dsimp only
          rw [ht, Function.const_apply]
      rw [integral_congr_ae hcomp, integral_const, probReal_univ, one_smul]
  have hmean : ∫ t, f t ∂μ = (b - a)⁻¹ := by
    rw [integral_intervalProbMeasure hab f, hf.integral_eq_one, mul_one]
  have havg_len : ∫ t, Real.sqrt (1 + f t ^ 2) ∂μ = (b - a)⁻¹ * cdfPathLength a b f := by
    rw [integral_intervalProbMeasure hab, cdfPathLength_def]
  have hdiag : Real.sqrt (1 + (b - a)⁻¹ ^ 2) = (b - a)⁻¹ * Real.sqrt (1 + (b - a) ^ 2) := by
    have hsq : 1 + (b - a)⁻¹ ^ 2 = (1 + (b - a) ^ 2) / (b - a) ^ 2 := by
      field_simp [hba.ne']
      ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hba.le, div_eq_inv_mul]
  rw [havg_len, hmean, hdiag, mul_right_inj' (inv_ne_zero hba.ne')] at hjen_iff
  have hconst_eq : Function.const ℝ (b - a)⁻¹ = uniformDensity a b := by
    funext x
    simp [uniformDensity_apply]
  rw [hconst_eq] at hjen_iff
  exact hjen_iff.trans (ae_intervalProbMeasure_iff hab)

/-- When `f` is continuous on `[a, b]`, its CDF path length equals `√(1 + (b - a)²)` if and only
if `f x = uniformDensity a b x` for every `x ∈ [a, b]`. -/
theorem cdfPathLength_eq_diag_iff_of_continuousOn {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f)
    (hf_cont : ContinuousOn f (Set.Icc a b)) :
    cdfPathLength a b f = Real.sqrt (1 + (b - a) ^ 2) ↔
      ∀ x ∈ Set.Icc a b, f x = uniformDensity a b x := by
  rw [cdfPathLength_eq_diag_iff hf]
  constructor
  · intro h_ae
    have h_ae_icc : f =ᵐ[volume.restrict (Set.Icc a b)] uniformDensity a b := by
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact Measure.eqOn_Icc_of_ae_eq (μ := volume) hf.lt.ne h_ae_icc hf_cont continuousOn_const
  · intro h_eq
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      h_eq x (Ioc_subset_Icc_self hx)

/-- For every probability density `f` on `[a, b]`, the CDF path length is bounded above by
`1 + (b - a)`, corresponding to the degenerate step-function limit. -/
theorem cdfPathLength_le_one_add_sub {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    cdfPathLength a b f ≤ 1 + (b - a) := by
  rw [cdfPathLength_def]
  calc
    ∫ t in a..b, Real.sqrt (1 + f t ^ 2)
        ≤ ∫ t in a..b, (1 + f t) := by
          refine intervalIntegral.integral_mono_on hf.lt.le
            (intervalIntegrable_sqrt_one_add_sq hf.intervalIntegrable)
            (intervalIntegrable_const.add hf.intervalIntegrable) fun t ht => ?_
          have hft : 0 ≤ f t := hf.nonneg ht
          calc
            Real.sqrt (1 + f t ^ 2) ≤ Real.sqrt ((1 + f t) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
            _ = 1 + f t := Real.sqrt_sq (by linarith)
    _ = (∫ _t in a..b, (1 : ℝ)) + ∫ t in a..b, f t :=
          intervalIntegral.integral_add intervalIntegrable_const hf.intervalIntegrable
    _ = (b - a) + 1 := by simp [hf.integral_eq_one]
    _ = 1 + (b - a) := add_comm _ _

/-- For any bounded interval `[a, b]` with `a < b`, the degenerate uniformity ratio satisfies
`1 / √2 ≤ √(1 + (b - a)²) / (1 + b - a)`. -/
theorem inv_sqrt_two_le_diag_div_one_add {a b : ℝ} (hab : a < b) :
    1 / Real.sqrt 2 ≤ Real.sqrt (1 + (b - a) ^ 2) / (1 + b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by linarith), one_mul,
    ← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (b - a - 1)]

/-- Every probability density `f` on `[a, b]` satisfies the uniformity index bounds
`1 / √2 ≤ √(1 + (b - a)²) / (1 + b - a) ≤ U(f) ≤ 1`. -/
theorem uniformityIndex_bounds {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    1 / Real.sqrt 2 ≤ Real.sqrt (1 + (b - a) ^ 2) / (1 + b - a) ∧
      Real.sqrt (1 + (b - a) ^ 2) / (1 + b - a) ≤ uniformityIndex a b f ∧
      uniformityIndex a b f ≤ 1 := by
  have hL_pos : 0 < cdfPathLength a b f := cdfPathLength_pos hf.lt hf.intervalIntegrable
  refine ⟨inv_sqrt_two_le_diag_div_one_add hf.lt, ?_, ?_⟩
  · rw [uniformityIndex_def]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hL_pos
      (by linarith [cdfPathLength_le_one_add_sub hf])
  · rw [uniformityIndex_def, div_le_one hL_pos]
    exact cdfPathLength_ge_diag hf

/-- A probability density `f` on `[a, b]` has uniformity index `U(f) = 1` if and only if `f`
agrees Lebesgue-a.e. on `(a, b]` with `uniformDensity a b`. -/
theorem uniformityIndex_eq_one_iff {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    uniformityIndex a b f = 1 ↔ f =ᵐ[volume.restrict (Set.Ioc a b)] uniformDensity a b := by
  have hL_pos : 0 < cdfPathLength a b f := cdfPathLength_pos hf.lt hf.intervalIntegrable
  rw [uniformityIndex_def, div_eq_one_iff_eq hL_pos.ne', eq_comm]
  exact cdfPathLength_eq_diag_iff hf

/-- When `f` is continuous on `[a, b]`, its uniformity index equals `1` if and only if
`f x = uniformDensity a b x` for every `x ∈ [a, b]`. -/
theorem uniformityIndex_eq_one_iff_of_continuousOn {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f)
    (hf_cont : ContinuousOn f (Set.Icc a b)) :
    uniformityIndex a b f = 1 ↔ ∀ x ∈ Set.Icc a b, f x = uniformDensity a b x := by
  have hL_pos : 0 < cdfPathLength a b f := cdfPathLength_pos hf.lt hf.intervalIntegrable
  rw [uniformityIndex_def, div_eq_one_iff_eq hL_pos.ne', eq_comm]
  exact cdfPathLength_eq_diag_iff_of_continuousOn hf hf_cont

/-- For fixed `[a, b]`, comparing uniformity indices of two densities is equivalent to comparing
their CDF path lengths in reverse: `U(f₂) ≤ U(f₁) ↔ L[f₁] ≤ L[f₂]`. -/
theorem uniformityIndex_le_iff_cdfPathLength_ge {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsDensityOn a b f₁) (hf₂ : IsDensityOn a b f₂) :
    uniformityIndex a b f₂ ≤ uniformityIndex a b f₁ ↔
      cdfPathLength a b f₁ ≤ cdfPathLength a b f₂ := by
  have hc : 0 < Real.sqrt (1 + (b - a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hL₁ : 0 < cdfPathLength a b f₁ := cdfPathLength_pos hf₁.lt hf₁.intervalIntegrable
  have hL₂ : 0 < cdfPathLength a b f₂ := cdfPathLength_pos hf₂.lt hf₂.intervalIntegrable
  rw [uniformityIndex_def, uniformityIndex_def, div_le_div_iff₀ hL₂ hL₁,
    mul_le_mul_iff_right₀ hc]

/-- For fixed `[a, b]`, strict inequality of uniformity indices is equivalent to strict reverse
inequality of CDF path lengths: `U(f₂) < U(f₁) ↔ L[f₁] < L[f₂]`. -/
theorem uniformityIndex_lt_iff_cdfPathLength_gt {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IsDensityOn a b f₁) (hf₂ : IsDensityOn a b f₂) :
    uniformityIndex a b f₂ < uniformityIndex a b f₁ ↔
      cdfPathLength a b f₁ < cdfPathLength a b f₂ := by
  have hc : 0 < Real.sqrt (1 + (b - a) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hL₁ : 0 < cdfPathLength a b f₁ := cdfPathLength_pos hf₁.lt hf₁.intervalIntegrable
  have hL₂ : 0 < cdfPathLength a b f₂ := cdfPathLength_pos hf₂.lt hf₂.intervalIntegrable
  rw [uniformityIndex_def, uniformityIndex_def, div_lt_div_iff₀ hL₂ hL₁,
    mul_lt_mul_iff_right₀ hc]

/-- Unconstrained (`m = 0`) shortest-path optimality: among all probability densities `f` on
`[a, b]`, `uniformDensity a b` minimizes `cdfPathLength a b`. -/
theorem uniformDensity_isMinOn_cdfPathLength {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    cdfPathLength a b (uniformDensity a b) ≤ cdfPathLength a b f := by
  rw [cdfPathLength_uniformDensity hf.lt]
  exact cdfPathLength_ge_diag hf

/-- Unconstrained (`m = 0`) maximum-uniformity optimality: among all probability densities `f` on
`[a, b]`, `uniformDensity a b` maximizes `uniformityIndex a b`. -/
theorem uniformDensity_isMaxOn_uniformityIndex {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    uniformityIndex a b f ≤ uniformityIndex a b (uniformDensity a b) := by
  rw [uniformityIndex_uniformDensity hf.lt]
  exact (uniformityIndex_bounds hf).2.2

end Papers.arxiv_1508_01146
