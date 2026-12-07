module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Taylor, "Alan M. Turing: The
   Applications of Probability to Cryptography", arXiv:1505.04714 (v2),
   https://arxiv.org/abs/1505.04714. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ConditionalProbability

/-!
# Odds, Bayes' Factor Principle, and Decibanage

Formalizes Chapter 1 of Alan M. Turing's *The Applications of Probability to Cryptography*
(`arXiv:1505.04714v2`), covering odds and their inverse relation with probabilities, Bayes'
factor principle on probability spaces, decibanage (`10 log₁₀`), additivity of decibanage under
conditionally independent evidence, and Turing's worked illustrative examples.

## Main declarations

- `Papers.arxiv_1505_04714.odds`: the odds `p / (1 - p)` associated with a probability `p`.
- `Papers.arxiv_1505_04714.probOfOdds`: the probability `o / (1 + o)` associated with odds `o`.
- `Papers.arxiv_1505_04714.bayesFactor`: the likelihood ratio `p₁ / p₀` in favour of a theory.
- `Papers.arxiv_1505_04714.deciban`: evidence measured in decibans `10 * Real.logb 10 f`.
- `Papers.arxiv_1505_04714.factor_principle_real`: algebraic Bayes factor principle for odds.
- `Papers.arxiv_1505_04714.factor_principle_measure`: measure-theoretic factor principle on any
  probability space using `ProbabilityTheory.cond`.
- `Papers.arxiv_1505_04714.deciban_mul`, `Papers.arxiv_1505_04714.deciban_prod`: logarithmic
  additivity of decibanage over products of independent Bayes factors.
- `Papers.arxiv_1505_04714.posterior_deciban_condIndep`: posterior log-odds in decibans for a
  finite family of conditionally independent pieces of evidence.

## Source correspondence

- `ApplicationsOfProbability.tex` Chapter 1, Sections 1.2, 1.4, 1.5, and 1.6 (lines 112–231).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1505_04714

/-- The odds `p / (1 - p)` corresponding to probability `p`. -/
noncomputable def odds (p : ℝ) : ℝ :=
  p / (1 - p)

/-- The probability `o / (1 + o)` corresponding to odds `o`. -/
noncomputable def probOfOdds (o : ℝ) : ℝ :=
  o / (1 + o)

/-- The Bayes factor `pTrue / pFalse` in favour of a theory given observed data. -/
noncomputable def bayesFactor (pTrue pFalse : ℝ) : ℝ :=
  pTrue / pFalse

/-- Evidence measured in decibans (`10 log₁₀ f`), where one deciban corresponds to a factor of
`10 ^ (1 / 10)`. -/
noncomputable def deciban (f : ℝ) : ℝ :=
  10 * Real.logb 10 f

lemma odds_def (p : ℝ) : odds p = p / (1 - p) := rfl

lemma probOfOdds_def (o : ℝ) : probOfOdds o = o / (1 + o) := rfl

lemma bayesFactor_def (pTrue pFalse : ℝ) : bayesFactor pTrue pFalse = pTrue / pFalse := rfl

lemma deciban_def (f : ℝ) : deciban f = 10 * Real.logb 10 f := rfl

@[simp]
lemma odds_inv_two : odds 2⁻¹ = 1 := by
  unfold odds
  norm_num

lemma odds_half : odds (1 / 2) = 1 := by
  unfold odds
  norm_num

@[simp]
lemma probOfOdds_one : probOfOdds 1 = 1 / 2 := by
  unfold probOfOdds
  norm_num

/-- Converting a probability `p ≠ 1` to odds and back recovers `p`. -/
@[simp]
lemma probOfOdds_odds {p : ℝ} (hp : p ≠ 1) : probOfOdds (odds p) = p := by
  unfold probOfOdds odds
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  field_simp [h1]
  ring

/-- Converting odds `o ≠ -1` to a probability and back recovers `o`. -/
@[simp]
lemma odds_probOfOdds {o : ℝ} (ho : o ≠ -1) : odds (probOfOdds o) = o := by
  unfold odds probOfOdds
  have h1 : 1 + o ≠ 0 := by
    intro h
    apply ho
    linarith
  field_simp [h1]
  ring

/-- Odds are non-negative for `0 ≤ p < 1`. -/
lemma odds_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : 0 ≤ odds p := by
  unfold odds
  exact div_nonneg hp0 (sub_pos.mpr hp1).le

/-- Odds are strictly positive for `0 < p < 1`. -/
lemma odds_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < odds p := by
  unfold odds
  exact div_pos hp0 (sub_pos.mpr hp1)

/-- Odds are strictly increasing on `[0, 1)`. -/
lemma odds_strictMonoOn : StrictMonoOn odds (Set.Ico 0 1) := by
  intro p hp q hq hpq
  unfold odds
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  rw [div_lt_div_iff₀ hp1 hq1]
  nlinarith

/-- Algebraic form of Turing's factor principle: posterior odds equal prior odds multiplied by
the Bayes factor `pDataGivenTrue / pDataGivenFalse`. -/
theorem factor_principle_real {pPrior pDataGivenTrue pDataGivenFalse : ℝ}
    (hp0 : 0 ≤ pPrior) (hp1 : pPrior < 1)
    (ht : 0 ≤ pDataGivenTrue) (hf : 0 < pDataGivenFalse) :
    let pEvidence := pPrior * pDataGivenTrue + (1 - pPrior) * pDataGivenFalse
    let pPost := (pPrior * pDataGivenTrue) / pEvidence
    odds pPost = odds pPrior * bayesFactor pDataGivenTrue pDataGivenFalse := by
  dsimp only
  have h1p : 0 < 1 - pPrior := sub_pos.mpr hp1
  have hEv : 0 < pPrior * pDataGivenTrue + (1 - pPrior) * pDataGivenFalse := by
    have hterm1 : 0 ≤ pPrior * pDataGivenTrue := mul_nonneg hp0 ht
    have hterm2 : 0 < (1 - pPrior) * pDataGivenFalse := mul_pos h1p hf
    linarith
  have hEv_ne : pPrior * pDataGivenTrue + (1 - pPrior) * pDataGivenFalse ≠ 0 := hEv.ne'
  have h1p_ne : 1 - pPrior ≠ 0 := h1p.ne'
  have hf_ne : pDataGivenFalse ≠ 0 := hf.ne'
  unfold odds bayesFactor
  have hsub : 1 - pPrior * pDataGivenTrue /
      (pPrior * pDataGivenTrue + (1 - pPrior) * pDataGivenFalse) =
      ((1 - pPrior) * pDataGivenFalse) /
      (pPrior * pDataGivenTrue + (1 - pPrior) * pDataGivenFalse) := by
    field_simp [hEv_ne]
    ring
  rw [hsub]
  field_simp [hEv_ne, h1p_ne, hf_ne]

/-- Measure-theoretic form of Turing's factor principle on a probability space `(Ω, μ)`: for
measurable events `T` (theory) and `D` (data), the conditional odds of `T` given `D` equal the
prior odds of `T` multiplied by `μ.real (D ∣ T) / μ.real (D ∣ Tᶜ)`. -/
theorem factor_principle_measure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T D : Set Ω} (hT : MeasurableSet T) (hD : MeasurableSet D)
    (hT0 : μ T ≠ 0) (hT1 : μ T ≠ 1) (hDTc : μ (D ∩ Tᶜ) ≠ 0) :
    odds (μ[|D].real T) =
      odds (μ.real T) * bayesFactor (μ[|T].real D) (μ[|Tᶜ].real D) := by
  have hTc : MeasurableSet Tᶜ := hT.compl
  have hTc0 : μ Tᶜ ≠ 0 := by
    intro h0
    have hsum := measure_add_measure_compl (μ := μ) hT
    rw [h0, add_zero, measure_univ] at hsum
    exact hT1 hsum
  have hD_pos : μ D ≠ 0 := by
    intro h0
    apply hDTc
    exact measure_mono_null Set.inter_subset_left h0
  have h_bayes_T : μ[|D].real T = μ.real T * μ[|T].real D / μ.real D := by
    simp only [Measure.real, cond_apply hD, cond_apply hT, ENNReal.toReal_mul,
      ENNReal.toReal_inv, Set.inter_comm D T]
    have hμT_ne : (μ T).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hT0, measure_ne_top μ T⟩
    have hμD_ne : (μ D).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hD_pos, measure_ne_top μ D⟩
    field_simp [hμT_ne, hμD_ne]
  have h_bayes_Tc : μ[|D].real Tᶜ = μ.real Tᶜ * μ[|Tᶜ].real D / μ.real D := by
    simp only [Measure.real, cond_apply hD, cond_apply hTc, ENNReal.toReal_mul,
      ENNReal.toReal_inv, Set.inter_comm D Tᶜ]
    have hμTc_ne : (μ Tᶜ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hTc0, measure_ne_top μ Tᶜ⟩
    have hμD_ne : (μ D).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hD_pos, measure_ne_top μ D⟩
    field_simp [hμTc_ne, hμD_ne]
  have : IsProbabilityMeasure μ[|D] := cond_isProbabilityMeasure hD_pos
  have h1_post : 1 - μ[|D].real T = μ[|D].real Tᶜ := by
    have hsum := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ[|D]) hT)
    rw [ENNReal.toReal_add (measure_ne_top μ[|D] T) (measure_ne_top μ[|D] Tᶜ),
      measure_univ, ENNReal.toReal_one] at hsum
    change μ[|D].real T + μ[|D].real Tᶜ = 1 at hsum
    linarith
  have h1_prior : 1 - μ.real T = μ.real Tᶜ := by
    have hsum := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hT)
    rw [ENNReal.toReal_add (measure_ne_top μ T) (measure_ne_top μ Tᶜ),
      measure_univ, ENNReal.toReal_one] at hsum
    change μ.real T + μ.real Tᶜ = 1 at hsum
    linarith
  have hDTc_real : μ[|Tᶜ].real D ≠ 0 := by
    simp only [Measure.real, cond_apply hTc, ENNReal.toReal_mul, ENNReal.toReal_inv]
    apply mul_ne_zero
    · exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hTc0, measure_ne_top μ Tᶜ⟩)
    · rw [Set.inter_comm]
      exact ENNReal.toReal_ne_zero.mpr ⟨hDTc, measure_ne_top μ (D ∩ Tᶜ)⟩
  have hTc_real : μ.real Tᶜ ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hTc0, measure_ne_top μ Tᶜ⟩
  have hD_real : μ.real D ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hD_pos, measure_ne_top μ D⟩
  unfold odds bayesFactor
  rw [h1_post, h1_prior, h_bayes_T, h_bayes_Tc]
  field_simp [hD_real, hTc_real, hDTc_real]

/-- Zero evidence (factor `1`, i.e. evens) has `0` decibanage. -/
@[simp]
lemma deciban_one : deciban 1 = 0 := by
  simp [deciban]

/-- A factor of `10 ^ (1 / 10)` has decibanage equal to `1` deciban. -/
lemma deciban_unit : deciban ((10 : ℝ) ^ ((1 : ℝ) / 10)) = 1 := by
  unfold deciban
  rw [Real.logb_rpow (by norm_num) (by norm_num)]
  norm_num

/-- A factor of `10` (one ban) equals `10` decibans. -/
lemma deciban_ten : deciban 10 = 10 := by
  unfold deciban
  rw [Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Decibanage converts multiplication of positive factors into addition. -/
lemma deciban_mul {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    deciban (f₁ * f₂) = deciban f₁ + deciban f₂ := by
  unfold deciban
  rw [Real.logb_mul hf₁.ne' hf₂.ne', mul_add]

/-- Decibanage converts inversion of a factor into negation. -/
lemma deciban_inv (f : ℝ) : deciban f⁻¹ = -deciban f := by
  unfold deciban
  rw [Real.logb_inv, mul_neg]

/-- Decibanage converts division of positive factors into subtraction. -/
lemma deciban_div {f₁ f₂ : ℝ} (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    deciban (f₁ / f₂) = deciban f₁ - deciban f₂ := by
  rw [div_eq_mul_inv, deciban_mul hf₁ (inv_pos.mpr hf₂), deciban_inv f₂, sub_eq_add_neg]

/-- Decibanage converts finite products of positive factors into sums. -/
lemma deciban_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) :
    deciban (∏ i ∈ s, f i) = ∑ i ∈ s, deciban (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, deciban_mul, ih]
    · intro i hi
      exact hf i (Finset.mem_insert_of_mem hi)
    · exact hf a (Finset.mem_insert_self a s)
    · exact Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- When a family of evidence events `{D_j}_{j ∈ s}` is conditionally independent under both `T`
and `Tᶜ`, the combined Bayes factor is the product of individual Bayes factors, and the
posterior log-odds in decibans equals prior decibans plus the sum of evidence decibans. -/
theorem posterior_deciban_condIndep {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Set Ω} (hT : MeasurableSet T)
    (hT0 : μ T ≠ 0) (hT1 : μ T ≠ 1)
    (s : Finset ι) (D : ι → Set Ω) (hD : ∀ j ∈ s, MeasurableSet (D j))
    (hIndT : μ[|T].real (⋂ j ∈ s, D j) = ∏ j ∈ s, μ[|T].real (D j))
    (hIndTc : μ[|Tᶜ].real (⋂ j ∈ s, D j) = ∏ j ∈ s, μ[|Tᶜ].real (D j))
    (hPosT : ∀ j ∈ s, 0 < μ[|T].real (D j))
    (hPosTc : ∀ j ∈ s, 0 < μ[|Tᶜ].real (D j)) :
    deciban (odds (μ[|⋂ j ∈ s, D j].real T)) =
      deciban (odds (μ.real T)) +
        ∑ j ∈ s, deciban (bayesFactor (μ[|T].real (D j)) (μ[|Tᶜ].real (D j))) := by
  have hTc : MeasurableSet Tᶜ := hT.compl
  have hTc0 : μ Tᶜ ≠ 0 := by
    intro h0
    have hsum := measure_add_measure_compl (μ := μ) hT
    rw [h0, add_zero, measure_univ] at hsum
    exact hT1 hsum
  have hInter : MeasurableSet (⋂ j ∈ s, D j) :=
    Finset.measurableSet_biInter s hD
  have hDTc_real_pos : 0 < μ[|Tᶜ].real (⋂ j ∈ s, D j) := by
    rw [hIndTc]
    exact Finset.prod_pos hPosTc
  have hDTc_ne : μ ((⋂ j ∈ s, D j) ∩ Tᶜ) ≠ 0 := by
    intro h0
    rw [Set.inter_comm] at h0
    apply hDTc_real_pos.ne'
    simp [Measure.real, cond_apply hTc, h0]
  have hfp := factor_principle_measure μ hT hInter hT0 hT1 hDTc_ne
  have hT_real_pos : 0 < μ.real T :=
    ENNReal.toReal_pos hT0 (measure_ne_top μ T)
  have hTc_real_pos : 0 < μ.real Tᶜ :=
    ENNReal.toReal_pos hTc0 (measure_ne_top μ Tᶜ)
  have hT_real_lt1 : μ.real T < 1 := by
    have hsum := congrArg ENNReal.toReal (measure_add_measure_compl (μ := μ) hT)
    rw [ENNReal.toReal_add (measure_ne_top μ T) (measure_ne_top μ Tᶜ),
      measure_univ, ENNReal.toReal_one] at hsum
    change μ.real T + μ.real Tᶜ = 1 at hsum
    linarith
  have hPrior_pos : 0 < odds (μ.real T) := odds_pos hT_real_pos hT_real_lt1
  have hBF_eq : bayesFactor (μ[|T].real (⋂ j ∈ s, D j)) (μ[|Tᶜ].real (⋂ j ∈ s, D j)) =
      ∏ j ∈ s, bayesFactor (μ[|T].real (D j)) (μ[|Tᶜ].real (D j)) := by
    unfold bayesFactor
    rw [hIndT, hIndTc, Finset.prod_div_distrib]
  have hBF_pos : 0 < ∏ j ∈ s, bayesFactor (μ[|T].real (D j)) (μ[|Tᶜ].real (D j)) :=
    Finset.prod_pos fun j hj ↦ div_pos (hPosT j hj) (hPosTc j hj)
  rw [hfp, hBF_eq, deciban_mul hPrior_pos hBF_pos, deciban_prod]
  intro j hj
  exact div_pos (hPosT j hj) (hPosTc j hj)

/-- Turing's Section 1.2 example: probability `0.2` gives odds `1/4`, probability `0.5` gives odds
`1`, and odds `5 : 2` on correspond to probability `5/7`. -/
theorem turing_odds_examples :
    odds (1 / 5) = 1 / 4 ∧ odds (1 / 2) = 1 ∧ probOfOdds (5 / 2) = 5 / 7 := by
  unfold odds probOfOdds
  norm_num

/-- Turing's Section 1.4 three-message `VG` bigramme example: prior probability `1 / 5000000`,
likelihood `1` under the rule, and `(1 / 676) ^ 3` under uniform randomness give posterior odds
`676 ^ 3 / 4999999`. -/
theorem turing_vg_bigram_example :
    odds (1 / 5000000) * bayesFactor 1 ((1 / 676) ^ 3) = (676 : ℝ) ^ 3 / 4999999 := by
  unfold odds bayesFactor
  norm_num

/-- Turing's Section 1.5–1.6 heart-failure example: single-evidence posterior odds equal `2/3`,
and combining the three conditionally independent factors `(2/3)/(1/4)`, `(2/5)/(1/6)`, and
`(1/2)/(1/20)` with prior odds `1/4` yields posterior odds `16 : 1` on (`16`). -/
theorem turing_heart_failure_example :
    odds (1 / 5) * bayesFactor (2 / 3) (1 / 4) = 2 / 3 ∧
    odds (1 / 5) * (bayesFactor (2 / 3) (1 / 4) *
      bayesFactor (2 / 5) (1 / 6) * bayesFactor (1 / 2) (1 / 20)) = 16 := by
  unfold odds bayesFactor
  norm_num

end Papers.arxiv_1505_04714
