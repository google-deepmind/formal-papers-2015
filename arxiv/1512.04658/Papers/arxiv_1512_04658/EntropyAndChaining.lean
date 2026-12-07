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

public import PaperLib.Statistics.Nonparametric.ConcaveEntropy
public import PaperLib.Statistics.Nonparametric.ConvexProjection
public import Papers.arxiv_1512_04658.Defs

/-!
# Metric Entropy of Bounded Concave Sequences, Dudley Chaining, and Concentration Helpers

Metric entropy bounds and concentration/chaining ingredients for Sabyasachi Chatterjee,
*"An Improved Global Risk Bound in Concave Regression"*
([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658)):

1. **Continuous Euclidean chaining and Gaussian concentration** (Theorem 3.1 and Theorem 3.2):
   Dudley's entropy integral upper bound for expected Gaussian inner-product suprema and Gaussian
   Lipschitz concentration.
2. **Metric entropy of bounded concave and three-piece concave sequences** (Lemma 3.2, Lemma 3.3,
   and Lemma 3.4): Dryanov's `L₂([0, 1])` entropy bound, discrete `L₂([0, 1])` transfer to
   `boundedConcaveCone n B` yielding `log N(ε, K_{n, B}) ≤ C * n ^ (1 / 4) * √(B / ε)`, and
   block-product assembly yielding
   `log N(ε, K3_B) ≤ C * n ^ (1 / 4) * √(B / ε) + 2 * log (n + 2)`.
3. **Appendix sub-Gaussian maximum and localized Lipschitz lemmas** (first and second Appendix
   lemmas): expectation upper bound for finite maxima with sub-Gaussian upper tails and
   `t`-Lipschitz regularity of localized inner-product suprema.

## Main declarations

- `Papers.arxiv_1512_04658.expected_sSup_inner_sub_le_dudley`
- `Papers.arxiv_1512_04658.measureReal_sub_integral_gt_le_gaussian`
- `Papers.arxiv_1512_04658.measureReal_sub_integral_ge_le_gaussian`
- `Papers.arxiv_1512_04658.exists_log_coveringNumber_boundedConcaveL2_le`
- `Papers.arxiv_1512_04658.exists_log_coveringNumber_boundedConcaveCone_le`
- `Papers.arxiv_1512_04658.exists_log_coveringNumber_boundedConcaveCone_le_of_three_le`
- `Papers.arxiv_1512_04658.exists_log_coveringNumber_boundedThreePieceConcaveCone_le`
- `Papers.arxiv_1512_04658.integral_sup'_fin_le_of_subgaussian_tail`
- `Papers.arxiv_1512_04658.lipschitzWith_localizedSup_closed`

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`):
- Subsection 3.2: Theorem 3.1 (lines 463--470), Theorem 3.2 (lines 473--478; upper-tail inequality
  direction clarified in `README.md`), Lemma 3.2 (lines 481--486), Lemma 3.3 (lines 489--513), and
  Lemma 3.4 (lines 521--530).
- Appendix (unnumbered): first Appendix lemma (lines 909--937) and second Appendix lemma
  (lines 939--957).
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_1512_04658

/-! ### 1. Continuous Euclidean chaining and Gaussian Lipschitz concentration -/

section ChainingAndConcentration

/-- **Continuous Euclidean Dudley chaining bound (Theorem 3.1):**
For any bounded subset `F ⊆ EuclideanSpace ℝ (Fin n)` with anchor `θstar ∈ F`, `0 ≤ σ`, and a
Gaussian vector `z` with independent `N(0, σ ^ 2)` coordinates, the expected localized supremum
is bounded by `12 * σ * ∫ ε in Ioc 0 (diam F), √(log N(ε, F))`. -/
theorem expected_sSup_inner_sub_le_dudley {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} (hF : Bornology.IsBounded F)
    {θstar : EuclideanSpace ℝ (Fin n)} (hθ : θstar ∈ F) {z : Ω → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, sSup ((fun θ ↦ ⟪z ω, θ - θstar⟫_ℝ) '' F) ∂P ≤
      12 * σ * ∫ ε in Set.Ioc 0 (Metric.diam F),
        √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ)) :=
  ProbabilityTheory.integral_sSup_inner_sub_le_dudleyEntropyIntegral hF hθ hσ hindep hlaw

/-- **Gaussian concentration inequality (Theorem 3.2, strict upper tail):**
For `0 ≤ σ`, `0 < L`, an `L`-Lipschitz function `f : EuclideanSpace ℝ (Fin n) → ℝ`, and `0 ≤ t`,
`P.real {ω | ∫ ω', f (z ω') ∂P + σ * t < f (z ω)} ≤ exp (-t ^ 2 / (2 * L ^ 2))`. -/
theorem measureReal_sub_integral_gt_le_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 ≤ σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', f (z ω') ∂P + σ * t < f (z ω)} ≤
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) :=
  ProbabilityTheory.measureReal_sub_integral_gt_le_of_lipschitzWith_gaussianCoord
    hσ hindep hlaw hL hf ht

/-- **Gaussian concentration inequality (Theorem 3.2, non-strict upper tail):**
For `0 < σ`, `0 < L`, an `L`-Lipschitz function `f : EuclideanSpace ℝ (Fin n) → ℝ`, and `0 ≤ t`,
`P.real {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} ≤ exp (-t ^ 2 / (2 * L ^ 2))`. -/
theorem measureReal_sub_integral_ge_le_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {z : Ω → EuclideanSpace ℝ (Fin n)} {σ : ℝ} (hσ : 0 < σ)
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (z ω).ofLp i) P)
    (hlaw : ∀ i : Fin n, ProbabilityTheory.HasLaw (fun ω ↦ (z ω).ofLp i)
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {L : ℝ≥0} (hL : 0 < L) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∫ ω', f (z ω') ∂P + σ * t ≤ f (z ω)} ≤
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) :=
  ProbabilityTheory.measureReal_sub_integral_ge_le_of_lipschitzWith_gaussianCoord
    hσ hindep hlaw hL hf ht

end ChainingAndConcentration

/-! ### 2. Metric entropy of bounded concave and three-piece concave sequences -/

section ConcaveMetricEntropy

/-- **Bronshtein–Dryanov `L₂([0, 1])` metric entropy bound (Lemma 3.2):**
There exists an absolute constant `C > 0` such that for all `B > 0` and `ε > 0`,
`log N(ε, boundedConcaveL2 B, L₂([0, 1])) ≤ C * √(B / ε)`. -/
theorem exists_log_coveringNumber_boundedConcaveL2_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (MeasureTheory.boundedConcaveL2 B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
          (MeasureTheory.boundedConcaveL2 B)).toNat : ℝ) ≤
          C * √(B / ε) :=
  MeasureTheory.exists_log_coveringNumber_boundedConcaveL2_le

private lemma log_le_two_mul_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * √u := by
  have hhalf : (1 / 2 : ℝ) * Real.log u ≤ u ^ (1 / 2 : ℝ) := by
    rw [← Real.log_rpow hu (1 / 2 : ℝ), Real.log_le_iff_le_exp (Real.rpow_pos_of_pos hu _)]
    linarith [Real.add_one_le_exp (u ^ (1 / 2 : ℝ))]
  rw [← Real.sqrt_eq_rpow] at hhalf
  linarith

private lemma coveringNumber_boundedConcaveCone_one {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B) < ⊤,
      Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B)).toNat : ℝ) ≤
        8 * (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
  classical
  rw [Real.one_rpow, mul_one]
  by_cases hbig : 2 * B ≤ ε
  · have hcov : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) (boundedConcaveCone 1 B)
        ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro θ hθ
      refine ⟨0, Set.mem_singleton 0, ?_⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := (⟨ε, hε.le⟩ : ℝ≥0))]
      refine ENNReal.ofReal_le_ofReal ?_
      change dist θ 0 ≤ ε
      have hnorm : dist θ 0 ≤ B := by
        rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _)]
        exact hθ.2 0
      linarith
    have hsub : ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        boundedConcaveCone 1 B := by
      rintro _ rfl
      exact ⟨zero_mem_concaveCone 1, fun _ : Fin 1 ↦ by simpa using hB.le⟩
    have hle : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B) ≤ 1 :=
      (hcov.coveringNumber_le_encard hsub).trans (by simp)
    have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B) < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top 1)
    refine ⟨hfin, ?_⟩
    have hto : (Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B)).toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast hle
    have hlog : Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedConcaveCone 1 B)).toNat : ℝ) ≤ 0 := by
      rcases Nat.eq_zero_or_pos
          (Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B)).toNat with h0 | hpos
      · simp [h0]
      · exact Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hto)
    exact hlog.trans (by positivity)
  · push Not at hbig
    set M : ℕ := ⌈B / ε⌉₊ + 1
    let clampPt : ℕ → EuclideanSpace ℝ (Fin 1) := fun m ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ min B (max (-B) (-B + (m : ℝ) * ε)))
    let G : Finset (EuclideanSpace ℝ (Fin 1)) := (Finset.range (2 * M + 1)).image clampPt
    have hG_sub : (G : Set (EuclideanSpace ℝ (Fin 1))) ⊆ boundedConcaveCone 1 B := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨m, _, rfl⟩
      refine ⟨const_mem_concaveCone 1 _, fun i ↦ ?_⟩
      fin_cases i
      simp only [clampPt, abs_le]
      exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
    have hG_cov : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) (boundedConcaveCone 1 B)
        (G : Set (EuclideanSpace ℝ (Fin 1))) := by
      intro θ hθ
      have habs : |θ.ofLp 0| ≤ B := hθ.2 0
      rw [abs_le] at habs
      let m : ℕ := ⌊(θ.ofLp 0 + B) / ε⌋₊
      have hm_lt : m < 2 * M + 1 := by
        have h1 : (m : ℝ) ≤ (θ.ofLp 0 + B) / ε := Nat.floor_le (div_nonneg (by linarith) hε.le)
        have h2 : (θ.ofLp 0 + B) / ε ≤ 2 * (B / ε) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hε.le
        have h3 : B / ε ≤ (⌈B / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hcast : (m : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by
          dsimp only [M]; push_cast; linarith
        exact Nat.cast_lt.mp hcast
      refine ⟨clampPt m, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨m, Finset.mem_range.mpr hm_lt, rfl⟩), ?_⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := (⟨ε, hε.le⟩ : ℝ≥0))]
      refine ENNReal.ofReal_le_ofReal ?_
      change dist θ (clampPt m) ≤ ε
      have hdist_eq : dist θ (clampPt m) =
          |θ.ofLp 0 - min B (max (-B) (-B + (m : ℝ) * ε))| := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [clampPt, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
      rw [hdist_eq]
      have hfl_le : (m : ℝ) * ε ≤ θ.ofLp 0 + B :=
        (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (by linarith) hε.le))
      have hlt_fl : θ.ofLp 0 + B < ((m : ℝ) + 1) * ε := by
        have h := Nat.lt_floor_add_one ((θ.ofLp 0 + B) / ε)
        dsimp only [m] at *
        have hdiv := (div_lt_iff₀ hε).mp h
        linarith
      have hclamp_lo : -B ≤ min B (max (-B) (-B + (m : ℝ) * ε)) :=
        le_min (by linarith) (le_max_left _ _)
      have hclamp_le_x : min B (max (-B) (-B + (m : ℝ) * ε)) ≤ θ.ofLp 0 := by
        refine (min_le_right _ _).trans (max_le habs.1 ?_)
        linarith
      rw [abs_of_nonneg (by linarith)]
      rcases le_total (-B) (-B + (m : ℝ) * ε) with hge | hlt
      · rw [max_eq_right hge, min_eq_right (by linarith)]; linarith
      · rw [max_eq_left hlt, min_eq_right (by linarith)]; linarith
    have hle : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B) ≤ (G.card : ℕ∞) :=
      (hG_cov.coveringNumber_le_encard hG_sub).trans (by simp)
    have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B) < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top _)
    refine ⟨hfin, ?_⟩
    have hpos : 0 < Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B) :=
      Metric.coveringNumber_pos_iff.mpr
        ⟨0, zero_mem_concaveCone 1, fun _ : Fin 1 ↦ by simpa using hB.le⟩
    have hto_pos : 0 < ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedConcaveCone 1 B)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_pos hpos.ne' hfin.ne
    have hto_le : ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B)).toNat : ℝ) ≤
        (G.card : ℝ) := by exact_mod_cast ENat.toNat_le_of_le_natCast hle
    have hx_gt : (1 / 2 : ℝ) < B / ε := (div_lt_div_iff₀ (by norm_num) hε).mpr (by linarith)
    have hG_le : (G.card : ℝ) ≤ 12 * (B / ε) := by
      have hc1 : G.card ≤ 2 * M + 1 := Finset.card_image_le.trans (by simp)
      have hc2 : (G.card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast hc1
      have hceil : (⌈B / ε⌉₊ : ℝ) < B / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      dsimp only [M] at hc2
      push_cast at hc2
      linarith
    calc Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone 1 B)).toNat : ℝ)
        ≤ Real.log (G.card : ℝ) := Real.log_le_log hto_pos hto_le
      _ ≤ Real.log (12 * (B / ε)) := Real.log_le_log (by positivity) hG_le
      _ ≤ 2 * √(12 * (B / ε)) := log_le_two_mul_sqrt (by positivity)
      _ = (2 * √12) * √(B / ε) := by rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 8 * √(B / ε) := by
          have h12 : √(12 : ℝ) ≤ 4 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
            exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [Real.sqrt_nonneg (B / ε)]

private lemma coveringNumber_boundedConcaveCone_two_le {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hdry : ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (MeasureTheory.boundedConcaveL2 B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
          (MeasureTheory.boundedConcaveL2 B)).toNat : ℝ) ≤ C₀ * √(B / ε))
    {n : ℕ} (hn : 2 ≤ n) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) < ⊤,
      Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat : ℝ) ≤
        (C₀ * 3) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hbig : 2 * B * √(n : ℝ) ≤ ε
  · have hcov : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) (boundedConcaveCone n B)
        ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) := by
      intro θ hθ
      refine ⟨0, Set.mem_singleton 0, ?_⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := (⟨ε, hε.le⟩ : ℝ≥0))]
      refine ENNReal.ofReal_le_ofReal ?_
      change dist θ 0 ≤ ε
      have hsq : dist θ 0 ^ 2 ≤ (B * √(n : ℝ)) ^ 2 := by
        rw [dist_zero_right, PiLp.norm_sq_eq_of_L2]
        calc ∑ i : Fin n, ‖θ.ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa [abs_of_pos hB] using hθ.2 i)
          _ = (n : ℝ) * B ^ 2 := by simp
          _ = (B * √(n : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
      have hle_b : dist θ 0 ≤ B * √(n : ℝ) :=
        (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq
      linarith [show 0 ≤ B * √(n : ℝ) by positivity]
    have hsub : ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) ⊆
        boundedConcaveCone n B := by
      rintro _ rfl
      exact ⟨zero_mem_concaveCone n, fun _ : Fin n ↦ by simpa using hB.le⟩
    have hle : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) ≤ 1 :=
      (hcov.coveringNumber_le_encard hsub).trans (by simp)
    have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top 1)
    refine ⟨hfin, ?_⟩
    have hto : (Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast hle
    have hlog : Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedConcaveCone n B)).toNat : ℝ) ≤ 0 := by
      rcases Nat.eq_zero_or_pos
          (Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat with h0 | hpos
      · simp [h0]
      · exact Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hto)
    exact hlog.trans (by positivity)
  · push Not at hbig
    set τ : ℝ := ε / (2 * √(6 * (n : ℝ)))
    have hτ_pos : 0 < τ := by positivity
    obtain ⟨hfinL2, hlogL2⟩ := hdry B τ hB hτ_pos
    obtain ⟨G₀, _, hG₀_fin, hG₀_cov, hG₀_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber hfinL2.ne
    let G := hG₀_fin.toFinset
    have hG_card : (G.card : ℕ∞) =
        Metric.coveringNumber ⟨τ, hτ_pos.le⟩ (MeasureTheory.boundedConcaveL2 B) := by
      rw [← Set.encard_coe_eq_coe_finsetCard G]
      simpa [G] using hG₀_card
    have hG_toNat : G.card =
        (Metric.coveringNumber ⟨τ, hτ_pos.le⟩ (MeasureTheory.boundedConcaveL2 B)).toNat := by
      rw [← hG_card, ENat.toNat_natCast]
    let embed : {θ : EuclideanSpace ℝ (Fin n) // θ ∈ boundedConcaveCone n B} →
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := fun x ↦
      (MeasureTheory.memLp_two_restrict_Icc_of_concaveOn
        (concaveOn_Icc_piecewiseLinInterp hn x.2.1)
        (fun t ht ↦ abs_piecewiseLinInterp_le hn x.2.2 ht)).toLp (piecewiseLinInterp hn x.1)
    have hembed_mem : ∀ x, embed x ∈ MeasureTheory.boundedConcaveL2 B := fun x ↦
      MeasureTheory.toLp_mem_boundedConcaveL2 (concaveOn_Icc_piecewiseLinInterp hn x.2.1)
        (fun t ht ↦ abs_piecewiseLinInterp_le hn x.2.2 ht) _
    let nearPred :
        MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) → Prop :=
      fun g ↦ ∃ x : {θ : EuclideanSpace ℝ (Fin n) // θ ∈ boundedConcaveCone n B},
        dist (embed x) g ≤ τ
    let G_cand := G.filter nearPred
    let pick : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
        EuclideanSpace ℝ (Fin n) := fun g ↦
      if hg : nearPred g then (Classical.choose hg).1 else 0
    let G' : Finset (EuclideanSpace ℝ (Fin n)) := G_cand.image pick
    have hG'_sub : (G' : Set (EuclideanSpace ℝ (Fin n))) ⊆ boundedConcaveCone n B := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨g, hg, rfl⟩
      have hnear : nearPred g := (Finset.mem_filter.mp hg).2
      dsimp only [pick]
      rw [dite_eq_left hnear]
      exact (Classical.choose hnear).2
    have hG'_cov : Metric.IsCover (⟨ε, hε.le⟩ : ℝ≥0) (boundedConcaveCone n B)
        (G' : Set (EuclideanSpace ℝ (Fin n))) := by
      intro θ hθ
      obtain ⟨g, hg0, hdist_g⟩ := hG₀_cov (hembed_mem ⟨θ, hθ⟩)
      have hg : g ∈ G := hG₀_fin.mem_toFinset.mpr hg0
      have hd1 : dist (embed ⟨θ, hθ⟩) g ≤ τ := by
        dsimp only [Set.mem_ofPred_eq] at hdist_g
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal (p := ⟨τ, hτ_pos.le⟩)] at hdist_g
        exact (ENNReal.ofReal_le_ofReal_iff hτ_pos.le).mp hdist_g
      have hnear : nearPred g := ⟨⟨θ, hθ⟩, hd1⟩
      have hg_cand : g ∈ G_cand := Finset.mem_filter.mpr ⟨hg, hnear⟩
      refine ⟨pick g, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, hg_cand, rfl⟩), ?_⟩
      have hpick_eq : pick g = (Classical.choose hnear).1 := dite_eq_left hnear
      have hd2 : dist (embed (Classical.choose hnear)) g ≤ τ := Classical.choose_spec hnear
      have hdist_lp : dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear)) ≤ 2 * τ := by
        calc dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear))
            ≤ dist (embed ⟨θ, hθ⟩) g + dist g (embed (Classical.choose hnear)) :=
              dist_triangle _ _ _
          _ = dist (embed ⟨θ, hθ⟩) g + dist (embed (Classical.choose hnear)) g := by
              rw [dist_comm g]
          _ ≤ 2 * τ := by linarith
      have hnorm_sq : ‖θ - pick g‖ ^ 2 ≤ ε ^ 2 := by
        rw [hpick_eq]
        have h1 := norm_sub_sq_div_six_le_integral_piecewiseLinInterp_sq hn θ
          (Classical.choose hnear).1
        have h2 := MeasureTheory.dist_toLp_sq_eq_setIntegral
          (MeasureTheory.memLp_two_restrict_Icc_of_concaveOn
            (concaveOn_Icc_piecewiseLinInterp hn hθ.1)
            (fun t ht ↦ abs_piecewiseLinInterp_le hn hθ.2 ht))
          (MeasureTheory.memLp_two_restrict_Icc_of_concaveOn
            (concaveOn_Icc_piecewiseLinInterp hn (Classical.choose hnear).2.1)
            (fun t ht ↦ abs_piecewiseLinInterp_le hn (Classical.choose hnear).2.2 ht))
        change dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear)) ^ 2 = _ at h2
        have h3 : dist (embed ⟨θ, hθ⟩) (embed (Classical.choose hnear)) ^ 2 ≤ (2 * τ) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hdist_lp 2
        have h4 : (2 * τ) ^ 2 = ε ^ 2 / (6 * (n : ℝ)) := by
          dsimp only [τ]
          rw [show 2 * (ε / (2 * √(6 * (n : ℝ)))) = ε / √(6 * (n : ℝ)) by ring,
            div_pow, Real.sq_sqrt (by positivity)]
        have h5 : (1 / (6 * (n : ℝ))) * ‖θ - (Classical.choose hnear).1‖ ^ 2 ≤
            ε ^ 2 / (6 * (n : ℝ)) := by linarith
        rw [one_div_mul_eq_div] at h5
        exact (div_le_div_iff_of_pos_right (by positivity)).mp h5
      dsimp only [Set.mem_ofPred_eq]
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal (p := ⟨ε, hε.le⟩)]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hε.le).mp hnorm_sq)
    have hle : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) ≤ (G'.card : ℕ∞) :=
      (hG'_cov.coveringNumber_le_encard hG'_sub).trans (by simp)
    have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) < ⊤ :=
      hle.trans_lt (ENat.natCast_lt_top _)
    refine ⟨hfin, ?_⟩
    have hpos : 0 < Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) :=
      Metric.coveringNumber_pos_iff.mpr
        ⟨0, zero_mem_concaveCone n, fun _ : Fin n ↦ by simpa using hB.le⟩
    have hto_pos : 0 < ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedConcaveCone n B)).toNat : ℝ) := by
      exact_mod_cast ENat.toNat_pos hpos.ne' hfin.ne
    have hG'_le_G : (G'.card : ℝ) ≤ (G.card : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    have hto_le : ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat : ℝ) ≤
        (G.card : ℝ) :=
      (by exact_mod_cast ENat.toNat_le_of_le_natCast hle :
        ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat : ℝ) ≤
          (G'.card : ℝ)).trans hG'_le_G
    have hsqrt_tau : √(B / τ) ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
      have hdiv_eq : B / τ = (2 * √6) * (√(n : ℝ) * (B / ε)) := by
        dsimp only [τ]
        rw [Real.sqrt_mul (by norm_num)]
        field_simp [hε.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [hdiv_eq, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (Real.sqrt_nonneg (n : ℝ)),
        Real.sqrt_eq_rpow (√(n : ℝ)), Real.sqrt_eq_rpow (n : ℝ), ← Real.rpow_mul hn_pos.le,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
      have hconst : √(2 * √6) ≤ 3 := by
        have h6 : √(6 : ℝ) ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by norm_num at *; linarith)
      have hfac : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by positivity
      calc √(2 * √6) * ((n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε))
          ≤ 3 * ((n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) := mul_le_mul_of_nonneg_right hconst hfac
        _ = 3 * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring
    calc Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat : ℝ)
        ≤ Real.log (G.card : ℝ) := Real.log_le_log hto_pos hto_le
      _ ≤ C₀ * √(B / τ) := by rw [hG_toNat]; exact hlogL2
      _ ≤ C₀ * (3 * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
          mul_le_mul_of_nonneg_left hsqrt_tau hC₀_pos.le
      _ = (C₀ * 3) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring

/-- **Metric entropy of uniformly bounded concave sequences (Lemma 3.3):**
There exists a universal constant `C > 0` such that for all `0 < n`, `0 < B`, and `0 < ε`,
`log N(ε, boundedConcaveCone n B) ≤ C * n ^ (1 / 4) * √(B / ε)`. -/
theorem exists_log_coveringNumber_boundedConcaveCone_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat : ℝ) ≤
          C * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
  obtain ⟨C₀, hC₀_pos, hdry⟩ := MeasureTheory.exists_log_coveringNumber_boundedConcaveL2_le
  refine ⟨max (C₀ * 3) 8, by positivity, fun n hn B ε hB hε ↦ ?_⟩
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨hfin, hlog⟩ := coveringNumber_boundedConcaveCone_one hB hε
    have hfac : 0 ≤ (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by positivity
    refine ⟨hfin, hlog.trans ?_⟩
    simp only [Nat.cast_one]
    calc 8 * (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)
        = 8 * ((1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) := by ring
      _ ≤ max (C₀ * 3) 8 * ((1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
          mul_le_mul_of_nonneg_right (le_max_right (C₀ * 3) 8) hfac
      _ = max (C₀ * 3) 8 * (1 : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring
  · obtain ⟨hfin, hlog⟩ := coveringNumber_boundedConcaveCone_two_le hC₀_pos hdry hn2 hB hε
    have hfac : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by positivity
    refine ⟨hfin, hlog.trans ?_⟩
    calc (C₀ * 3) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)
        = (C₀ * 3) * ((n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) := by ring
      _ ≤ max (C₀ * 3) 8 * ((n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)) :=
          mul_le_mul_of_nonneg_right (le_max_left (C₀ * 3) 8) hfac
      _ = max (C₀ * 3) 8 * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring

/-- **Metric entropy of uniformly bounded concave sequences (Lemma 3.3, `3 ≤ n`):**
Specialization of `exists_log_coveringNumber_boundedConcaveCone_le` to `3 ≤ n` as stated in the
source preprint. -/
theorem exists_log_coveringNumber_boundedConcaveCone_le_of_three_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩ (boundedConcaveCone n B)).toNat : ℝ) ≤
          C * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
  obtain ⟨C, hC_pos, h⟩ := exists_log_coveringNumber_boundedConcaveCone_le
  exact ⟨C, hC_pos, fun n hn ↦ h n (by omega)⟩

private def assembleThreeBlocks {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (u₁ : EuclideanSpace ℝ (Fin a)) (u₂ : EuclideanSpace ℝ (Fin (b - a)))
    (u₃ : EuclideanSpace ℝ (Fin (n - b))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if hi1 : i.1 < a then u₁.ofLp ⟨i.1, hi1⟩
    else if hi2 : i.1 < b then u₂.ofLp ⟨i.1 - a, by omega⟩
    else u₃.ofLp ⟨i.1 - b, by omega⟩

private lemma norm_sub_assembleThreeBlocks_sq {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (θ : EuclideanSpace ℝ (Fin n)) (u₁ : EuclideanSpace ℝ (Fin a))
    (u₂ : EuclideanSpace ℝ (Fin (b - a))) (u₃ : EuclideanSpace ℝ (Fin (n - b))) :
    ‖θ - assembleThreeBlocks a b hab hbn u₁ u₂ u₃‖ ^ 2 =
      ‖subvec 0 a (by omega) θ - u₁‖ ^ 2 +
        ‖subvec a (b - a) (by omega) θ - u₂‖ ^ 2 +
        ‖subvec b (n - b) (by omega) θ - u₃‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  let f : ℕ → ℝ := fun m ↦
    if hm : m < n then
      (θ.ofLp ⟨m, hm⟩ - (assembleThreeBlocks a b hab hbn u₁ u₂ u₃).ofLp ⟨m, hm⟩) ^ 2
    else 0
  have hfull : (∑ i : Fin n,
      (θ.ofLp i - (assembleThreeBlocks a b hab hbn u₁ u₂ u₃).ofLp i) ^ 2) =
      ∑ m ∈ Finset.Ico 0 n, f m := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range f n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [f]; rw [dite_eq_left i.2]
  have h1 : (∑ j : Fin a, ((subvec 0 a (by omega) θ).ofLp j - u₁.ofLp j) ^ 2) =
      ∑ m ∈ Finset.Ico 0 a, f m := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range f a]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, assembleThreeBlocks]
    rw [dite_eq_left (by omega)]
    simp [subvec_ofLp]
  have h2 : (∑ j : Fin (b - a), ((subvec a (b - a) (by omega) θ).ofLp j - u₂.ofLp j) ^ 2) =
      ∑ m ∈ Finset.Ico a b, f m := by
    rw [Finset.sum_Ico_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ f (a + r)) (b - a)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, assembleThreeBlocks]
    rw [dite_eq_left (by omega)]
    have hnot1 : ¬ (a + j.1 < a) := by omega
    have hlt2 : a + j.1 < b := by omega
    simp [subvec_ofLp, dite_eq_left hlt2]
  have h3 : (∑ j : Fin (n - b), ((subvec b (n - b) (by omega) θ).ofLp j - u₃.ofLp j) ^ 2) =
      ∑ m ∈ Finset.Ico b n, f m := by
    rw [Finset.sum_Ico_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun r ↦ f (b + r)) (n - b)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f, assembleThreeBlocks]
    rw [dite_eq_left (by omega)]
    have hnot1 : ¬ (b + j.1 < a) := by omega
    have hnot2 : ¬ (b + j.1 < b) := by omega
    simp [subvec_ofLp, dite_eq_right hnot1]
  rw [hfull, h1, h2, h3, Finset.sum_Ico_consecutive f (Nat.zero_le a) hab,
    Finset.sum_Ico_consecutive f (Nat.zero_le b) hbn]

/-- **Metric entropy of bounded three-piece concave sequences (Lemma 3.4):**
There exists a universal constant `C > 0` such that for all `0 < n`, `0 < B`, and `0 < ε`,
`log N(ε, boundedThreePieceConcaveCone n B) ≤ C * n ^ (1 / 4) * √(B / ε) + 2 * log (n + 2)`. -/
theorem exists_log_coveringNumber_boundedThreePieceConcaveCone_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (B ε : ℝ), 0 < B → (hε : 0 < ε) →
      ∃ _hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedThreePieceConcaveCone n B) < ⊤,
        Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
          (boundedThreePieceConcaveCone n B)).toNat : ℝ) ≤
          C * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) + 2 * Real.log ((n : ℝ) + 2) := by
  classical
  obtain ⟨C₁, hC₁_pos, hconv⟩ := exists_log_coveringNumber_boundedConcaveCone_le
  refine ⟨6 * C₁, by positivity, fun n hn B ε hB hε ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set δ : ℝ := ε / (2 * √3)
  have hδ_pos : 0 < δ := by positivity
  have hblock : ∀ m : ℕ, m ≤ n →
      ∃ C : Finset (EuclideanSpace ℝ (Fin m)),
        (∀ u ∈ boundedConcaveCone m B, ∃ c ∈ C, ‖u - c‖ ≤ δ) ∧
        1 ≤ C.card ∧
        Real.log (C.card : ℝ) ≤ (2 * C₁) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨{0}, fun u _ ↦ ⟨0, Finset.mem_singleton_self 0, ?_⟩, by simp, ?_⟩
      · have hu0 : u = 0 := Subsingleton.elim u 0
        simp [hu0, hδ_pos.le]
      · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; positivity
    · obtain ⟨hfin_m, hlog_m⟩ := hconv m hm_pos B δ hB hδ_pos
      obtain ⟨C₀, _, hC₀_fin, hC₀_cov, hC₀_card⟩ :=
        Metric.exists_set_encard_eq_coveringNumber hfin_m.ne
      let C := hC₀_fin.toFinset
      have hC_card : (C.card : ℕ∞) =
          Metric.coveringNumber ⟨δ, hδ_pos.le⟩ (boundedConcaveCone m B) := by
        rw [← Set.encard_coe_eq_coe_finsetCard C]
        simpa [C] using hC₀_card
      have hC_toNat : C.card =
          (Metric.coveringNumber ⟨δ, hδ_pos.le⟩ (boundedConcaveCone m B)).toNat := by
        rw [← hC_card, ENat.toNat_natCast]
      have hC_pos : 0 < C.card := by
        rw [hC_toNat]
        have hpos_cov : 0 < Metric.coveringNumber ⟨δ, hδ_pos.le⟩ (boundedConcaveCone m B) :=
          Metric.coveringNumber_pos_iff.mpr
            ⟨0, zero_mem_concaveCone m, fun _ : Fin m ↦ by simpa using hB.le⟩
        exact ENat.toNat_pos hpos_cov.ne' hfin_m.ne
      refine ⟨C, fun u hu ↦ ?_, hC_pos, ?_⟩
      · obtain ⟨c, hc0, hdist⟩ := hC₀_cov hu
        refine ⟨c, hC₀_fin.mem_toFinset.mpr hc0, ?_⟩
        dsimp only [Set.mem_ofPred_eq] at hdist
        rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal (p := ⟨δ, hδ_pos.le⟩)] at hdist
        exact (ENNReal.ofReal_le_ofReal_iff hδ_pos.le).mp hdist
      · have hm_rpow : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm) (by norm_num)
        have hsqrt_δ : √(B / δ) ≤ 2 * √(B / ε) := by
          have hdiv : B / δ = (2 * √3) * (B / ε) := by
            dsimp only [δ]; field_simp [hε.ne']
          rw [hdiv, Real.sqrt_mul (by positivity)]
          have h23 : √(2 * √3) ≤ 2 := by
            have h3 : √(3 : ℝ) ≤ 2 := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
            calc √(2 * √3) ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
              _ = 2 := Real.sqrt_sq (by norm_num)
          exact mul_le_mul_of_nonneg_right h23 (Real.sqrt_nonneg _)
        rw [hC_toNat]
        have h1 : 0 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have h3 : 0 ≤ √(B / δ) := by positivity
        calc Real.log ((Metric.coveringNumber ⟨δ, hδ_pos.le⟩
              (boundedConcaveCone m B)).toNat : ℝ)
            ≤ C₁ * (m : ℝ) ^ (1 / 4 : ℝ) * √(B / δ) := hlog_m
          _ ≤ (C₁ * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 * √(B / ε)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_rpow hC₁_pos.le) hsqrt_δ h3 (by positivity)
          _ = (2 * C₁) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) := by ring
  choose cov cov_spec cov_pos cov_log using hblock
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 ≤ p.2)
  let pieceNet : ℕ × ℕ → Finset (EuclideanSpace ℝ (Fin n)) := fun p ↦
    if hp : p.1 ≤ p.2 ∧ p.2 ≤ n then
      ((cov p.1 (by omega)) ×ˢ (cov (p.2 - p.1) (by omega)) ×ˢ
        (cov (n - p.2) (by omega))).image
          (fun t ↦ assembleThreeBlocks p.1 p.2 hp.1 hp.2 t.1 t.2.1 t.2.2)
    else ∅
  let allNet : Finset (EuclideanSpace ℝ (Fin n)) := pairs.biUnion pieceNet
  have hall_cov : Metric.IsCover (⟨ε / 2, by positivity⟩ : ℝ≥0)
      (boundedThreePieceConcaveCone n B)
      (allNet : Set (EuclideanSpace ℝ (Fin n))) := by
    intro θ hθ
    obtain ⟨a, b, hab, hbn, h1, h2, h3⟩ := mem_threePieceConcaveCone_iff_blocks.mp hθ.1
    have hb1 : subvec 0 a (by omega) θ ∈ boundedConcaveCone a B :=
      ⟨h1, fun j ↦ hθ.2 _⟩
    have hb2 : subvec a (b - a) (by omega) θ ∈ boundedConcaveCone (b - a) B :=
      ⟨h2, fun j ↦ hθ.2 _⟩
    have hb3 : subvec b (n - b) (by omega) θ ∈ boundedConcaveCone (n - b) B :=
      ⟨h3, fun j ↦ hθ.2 _⟩
    obtain ⟨u₁, hu₁_mem, hu₁_d⟩ := cov_spec a (by omega) _ hb1
    obtain ⟨u₂, hu₂_mem, hu₂_d⟩ := cov_spec (b - a) (by omega) _ hb2
    obtain ⟨u₃, hu₃_mem, hu₃_d⟩ := cov_spec (n - b) (by omega) _ hb3
    have hp_mem : (a, b) ∈ pairs := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hab⟩
    let w := assembleThreeBlocks a b hab hbn u₁ u₂ u₃
    have hw_piece : w ∈ pieceNet (a, b) := by
      dsimp only [pieceNet]
      rw [dite_eq_left ⟨hab, hbn⟩]
      exact Finset.mem_image.mpr ⟨(u₁, u₂, u₃),
        Finset.mem_product.mpr ⟨hu₁_mem, Finset.mem_product.mpr ⟨hu₂_mem, hu₃_mem⟩⟩, rfl⟩
    refine ⟨w, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(a, b), hp_mem, hw_piece⟩), ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [edist_dist, dist_eq_norm,
      ← ENNReal.ofReal_coe_nnreal (p := (⟨ε / 2, by positivity⟩ : ℝ≥0))]
    refine ENNReal.ofReal_le_ofReal ?_
    change ‖θ - w‖ ≤ ε / 2
    have hnorm_sq : ‖θ - w‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      dsimp only [w]
      rw [norm_sub_assembleThreeBlocks_sq]
      have hs1 : ‖subvec 0 a (by omega) θ - u₁‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu₁_d 2
      have hs2 : ‖subvec a (b - a) (by omega) θ - u₂‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu₂_d 2
      have hs3 : ‖subvec b (n - b) (by omega) θ - u₃‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu₃_d 2
      have h3δ : 3 * δ ^ 2 = (ε / 2) ^ 2 := by
        dsimp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  let r_half : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hr2 : 2 * r_half = ⟨ε, hε.le⟩ := by apply Subtype.ext; change (2 : ℝ) * (ε / 2) = ε; ring
  have hcov_le : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedThreePieceConcaveCone n B) ≤
      (allNet.card : ℕ∞) :=
    calc Metric.coveringNumber ⟨ε, hε.le⟩ (boundedThreePieceConcaveCone n B)
        = Metric.coveringNumber (2 * r_half) (boundedThreePieceConcaveCone n B) := by rw [hr2]
      _ ≤ Metric.externalCoveringNumber r_half (boundedThreePieceConcaveCone n B) :=
          Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ (allNet : Set (EuclideanSpace ℝ (Fin n))).encard :=
          hall_cov.externalCoveringNumber_le_encard
      _ = (allNet.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard allNet
  have hfin : Metric.coveringNumber ⟨ε, hε.le⟩ (boundedThreePieceConcaveCone n B) < ⊤ :=
    hcov_le.trans_lt (ENat.natCast_lt_top _)
  refine ⟨hfin, ?_⟩
  have hpos : 0 < Metric.coveringNumber ⟨ε, hε.le⟩ (boundedThreePieceConcaveCone n B) :=
    Metric.coveringNumber_pos_iff.mpr
      ⟨0, concaveCone_subset_threePieceConcaveCone n (zero_mem_concaveCone n),
        fun _ : Fin n ↦ by simpa using hB.le⟩
  have hto_pos : 0 < ((Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceConcaveCone n B)).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_pos hpos.ne' hfin.ne
  have hto_le : ((Metric.coveringNumber ⟨ε, hε.le⟩
      (boundedThreePieceConcaveCone n B)).toNat : ℝ) ≤ (allNet.card : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hcov_le
  set E : ℝ := (2 * C₁) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε)
  have hpiece_card : ∀ p ∈ pairs, (pieceNet p).card ≤ Real.exp (3 * E) := fun p hp ↦ by
    have hp_cond := (Finset.mem_filter.mp hp).2
    have hp_prod := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have ha_le : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_prod.1)
    have hb_le : p.2 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_prod.2)
    have hp_ok : p.1 ≤ p.2 ∧ p.2 ≤ n := ⟨hp_cond, hb_le⟩
    dsimp only [pieceNet]
    rw [dite_eq_left hp_ok]
    have hc_nat : (((cov p.1 (by omega)) ×ˢ (cov (p.2 - p.1) (by omega)) ×ˢ
        (cov (n - p.2) (by omega))).image
          (fun t ↦ assembleThreeBlocks p.1 p.2 hp_ok.1 hp_ok.2 t.1 t.2.1 t.2.2)).card ≤
        (cov p.1 (by omega)).card * (cov (p.2 - p.1) (by omega)).card *
          (cov (n - p.2) (by omega)).card := by
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_product, Nat.mul_assoc]
    have hc_real : ((((cov p.1 (by omega)) ×ˢ (cov (p.2 - p.1) (by omega)) ×ˢ
        (cov (n - p.2) (by omega))).image
          (fun t ↦ assembleThreeBlocks p.1 p.2 hp_ok.1 hp_ok.2 t.1 t.2.1 t.2.2)).card : ℝ) ≤
        ((cov p.1 (by omega)).card : ℝ) * ((cov (p.2 - p.1) (by omega)).card : ℝ) *
          ((cov (n - p.2) (by omega)).card : ℝ) := by exact_mod_cast hc_nat
    have hl1 : ((cov p.1 (by omega)).card : ℝ) ≤ Real.exp E :=
      (Real.log_le_iff_le_exp (by exact_mod_cast cov_pos p.1 (by omega))).mp
        (cov_log p.1 (by omega))
    have hl2 : ((cov (p.2 - p.1) (by omega)).card : ℝ) ≤ Real.exp E :=
      (Real.log_le_iff_le_exp (by exact_mod_cast cov_pos (p.2 - p.1) (by omega))).mp
        (cov_log (p.2 - p.1) (by omega))
    have hl3 : ((cov (n - p.2) (by omega)).card : ℝ) ≤ Real.exp E :=
      (Real.log_le_iff_le_exp (by exact_mod_cast cov_pos (n - p.2) (by omega))).mp
        (cov_log (n - p.2) (by omega))
    have hprod12 : ((cov p.1 (by omega)).card : ℝ) * ((cov (p.2 - p.1) (by omega)).card : ℝ) ≤
        Real.exp E * Real.exp E :=
      mul_le_mul hl1 hl2 (Nat.cast_nonneg _) (Real.exp_nonneg _)
    calc ((((cov p.1 (by omega)) ×ˢ (cov (p.2 - p.1) (by omega)) ×ˢ
          (cov (n - p.2) (by omega))).image
            (fun t ↦ assembleThreeBlocks p.1 p.2 hp_ok.1 hp_ok.2 t.1 t.2.1 t.2.2)).card : ℝ)
        ≤ ((cov p.1 (by omega)).card : ℝ) * ((cov (p.2 - p.1) (by omega)).card : ℝ) *
            ((cov (n - p.2) (by omega)).card : ℝ) := hc_real
      _ ≤ (Real.exp E * Real.exp E) * Real.exp E :=
          mul_le_mul hprod12 hl3 (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (3 * E) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hall_le : (allNet.card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * Real.exp (3 * E) := by
    have hbu : (allNet.card : ℝ) ≤ ∑ p ∈ pairs, ((pieceNet p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hpairs : (pairs.card : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
      have hc : pairs.card ≤ (n + 1) * (n + 1) :=
        (Finset.card_filter_le _ _).trans (by simp [Finset.card_product])
      have hcr : (pairs.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hc
      push_cast at hcr
      nlinarith
    calc (allNet.card : ℝ)
        ≤ ∑ p ∈ pairs, ((pieceNet p).card : ℝ) := hbu
      _ ≤ ∑ _p ∈ pairs, Real.exp (3 * E) := Finset.sum_le_sum hpiece_card
      _ = (pairs.card : ℝ) * Real.exp (3 * E) := by simp
      _ ≤ ((n : ℝ) + 2) ^ 2 * Real.exp (3 * E) :=
          mul_le_mul_of_nonneg_right hpairs (Real.exp_nonneg _)
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ boundedThreePieceConcaveCone n B :=
    ⟨concaveCone_subset_threePieceConcaveCone n (zero_mem_concaveCone n),
      fun _ : Fin n ↦ by simpa using hB.le⟩
  calc Real.log ((Metric.coveringNumber ⟨ε, hε.le⟩
        (boundedThreePieceConcaveCone n B)).toNat : ℝ)
      ≤ Real.log (allNet.card : ℝ) := Real.log_le_log hto_pos hto_le
    _ ≤ Real.log (((n : ℝ) + 2) ^ 2 * Real.exp (3 * E)) :=
        Real.log_le_log (by exact_mod_cast (Finset.card_pos.mpr (by
          obtain ⟨w, hw, _⟩ := hall_cov hzero_mem; exact ⟨w, hw⟩))) hall_le
    _ = 2 * Real.log ((n : ℝ) + 2) + 3 * E := by
        rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp]
        push_cast; ring
    _ = (6 * C₁) * (n : ℝ) ^ (1 / 4 : ℝ) * √(B / ε) + 2 * Real.log ((n : ℝ) + 2) := by
        dsimp only [E]; ring

end ConcaveMetricEntropy

/-! ### 3. Appendix sub-Gaussian maximum and localized Lipschitz lemmas -/

section AppendixHelpers

/-- **Expectation of maximum of finitely many sub-Gaussian variables (first Appendix lemma):**
For `0 < n`, integrable random variables `X : Fin n → Ω → ℝ`, and `0 < a` satisfying
`P.real {ω | ∫ ω', X i ω' ∂P + a * x ≤ X i ω} ≤ exp (-x ^ 2 / 2)` for all `i : Fin n` and `0 ≤ x`,
the expected maximum is bounded by `max_i 𝔼[X_i] + 2 * a * (√(2 * log n) + √(2 * π))`. -/
theorem integral_sup'_fin_le_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hInt : ∀ i : Fin n, Integrable (X i) P) {a : ℝ} (ha : 0 < a)
    (htail : ∀ i : Fin n, ∀ x : ℝ, 0 ≤ x →
      P.real {ω | ∫ ω', X i ω' ∂P + a * x ≤ X i ω} ≤ Real.exp (-x ^ 2 / 2)) :
    ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω) ∂P ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ∫ ω, X i ω ∂P) +
        2 * a * (√(2 * Real.log (n : ℝ)) + √(2 * Real.pi)) :=
  ProbabilityTheory.integral_sup'_univ_fin_le_add_of_tail hn hInt ha htail

/-- **Lipschitz regularity of localized inner-product suprema (second Appendix lemma):**
For any subset `A ⊆ EuclideanSpace ℝ (Fin n)`, anchor `θstar : EuclideanSpace ℝ (Fin n)`, and
radius `0 ≤ t`, the map `w ↦ sSup ((fun θ ↦ ⟪w, θ - θstar⟫_ℝ) '' (A ∩ closedBall θstar t))`
is `Real.toNNReal t`-Lipschitz. -/
theorem lipschitzWith_localizedSup_closed {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (θstar : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith (Real.toNNReal t) (fun w : EuclideanSpace ℝ (Fin n) ↦
      sSup ((fun θ ↦ ⟪w, θ - θstar⟫_ℝ) '' (A ∩ Metric.closedBall θstar t))) :=
  Optimization.lipschitzWith_localizedInnerSup A θstar ht

end AppendixHelpers

end Papers.arxiv_1512_04658
