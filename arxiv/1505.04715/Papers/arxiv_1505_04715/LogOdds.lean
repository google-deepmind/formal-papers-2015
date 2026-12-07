module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Turing (typeset by Ian Taylor),
   "Paper On Statistics Of Repetitions", arXiv:1505.04715 (v2),
   https://arxiv.org/abs/1505.04715. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1505_04715.BayesianHatted
public import Papers.arxiv_1505_04715.UrnRenewal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posterior Odds, Log-Odds Weights, and Overlap-Zero Discrepancy

This module formalizes the concluding odds and log-odds scoring formulas of Alan M. Turing's
*Paper On Statistics Of Repetitions* (`arXiv:1505.04715v2`, pp. VII–VIII), proved under standard
Lean axioms:

1. **Draw and comparison probabilities**: the i.i.d. urn draw probability `cardsDrawProb` of a
   concrete card sequence, its equality with `rightDrawProb α L k`
   (`A^(L + 1 - ∑ (r + 1) k_r) * ∏ r, α_r^{k_r}`), the exact finite-overlap conditional comparison
   probability `exactRightComparisonProb`, and the large-overlap asymptotic comparison
   probabilities `rightComparisonProb` and `wrongComparisonProb`.
2. **Exact hatted consistency**: `wrongComparisonProb L k` coincides with both
   `rightComparisonProb hattedAlpha L k` and `exactRightComparisonProb hattedAlpha L k`, and
   simplifies identically to the repaired Page II ratio `(1 / 26)^R * (25 / 26)^(L - R)`.
3. **Posterior odds and log-odds**: derivation of Turing's odds formula `q` and its logarithmic
   form `log q = log λ + ∑ μ_r k_r - ν L + log [(1 - ∑ α_r)(1 + ∑ r α_r)]` with weights
   `weightMu` (`μ_r`) and `weightNu` (`ν`).
4. **Approximation of `ν` and overlap-zero discrepancy**: quantitative two-sided bounds verifying
   `ν = log (25 / (26 A)) ≈ ∑ α_r - 2 / 51`, exact evaluation of the overlap-zero discrepancy
   `log [(1 - ∑ α_r)(1 + ∑ r α_r)]` contrasting the asymptotic formula with the exact finite-`L`
   ratio at `L = 0, k = 0`, hatted specialization (`μ_r = 0`, `ν = 0`, `q = λ`), and a non-vacuity
   witness instantiated on Turing's Page I overlap-105 example.
-/

public section

namespace Papers.arxiv_1505_04715

open Filter Topology
open scoped BigOperators

/-! ### Urn draw probabilities and right/wrong comparison probabilities -/

/-- The i.i.d. probability of drawing a concrete sequence of cards `cards : List ℕ` from an urn
with `r`-gramme proportions `α r` (`r ≥ 1`) and no-repeat proportion `noRepeatProb α`. -/
noncomputable def cardsDrawProb (α : ℕ → ℝ) (cards : List ℕ) : ℝ :=
  (cards.map fun c ↦ if c = 0 then noRepeatProb α else α c).prod

/-- Definitional equation for `cardsDrawProb`. -/
theorem cardsDrawProb_def :
    cardsDrawProb = fun α cards ↦
      (cards.map fun c ↦ if c = 0 then noRepeatProb α else α c).prod := by
  rfl

/-- Evaluation of `cardsDrawProb`. -/
@[simp]
theorem cardsDrawProb_apply (α : ℕ → ℝ) (cards : List ℕ) :
    cardsDrawProb α cards = (cards.map fun c ↦ if c = 0 then noRepeatProb α else α c).prod := by
  rfl

/-- The total number of repeated letters `R = ∑ r, r * k_r` encoded by a multiplicity map
`k : ℕ →₀ ℕ`. -/
def repeatLetters (k : ℕ →₀ ℕ) : ℕ :=
  ∑ r ∈ k.support, r * k r

/-- Definitional equation for `repeatLetters`. -/
theorem repeatLetters_def : repeatLetters = fun k ↦ ∑ r ∈ k.support, r * k r := by
  rfl

/-- Evaluation of `repeatLetters`. -/
@[simp]
theorem repeatLetters_apply (k : ℕ →₀ ℕ) : repeatLetters k = ∑ r ∈ k.support, r * k r := by
  rfl

/-- The number of positions occupied by positive-length `r`-gramme cards:
`∑ r, (r + 1) * k_r`. -/
def occupiedPositions (k : ℕ →₀ ℕ) : ℕ :=
  ∑ r ∈ k.support, (r + 1) * k r

/-- Definitional equation for `occupiedPositions`. -/
theorem occupiedPositions_def :
    occupiedPositions = fun k ↦ ∑ r ∈ k.support, (r + 1) * k r := by
  rfl

/-- Evaluation of `occupiedPositions`. -/
@[simp]
theorem occupiedPositions_apply (k : ℕ →₀ ℕ) :
    occupiedPositions k = ∑ r ∈ k.support, (r + 1) * k r := by
  rfl

/-- The number of no-repeat cards `L + 1 - ∑ (r + 1) * k_r` in a repetition figure of overlap `L`
with `r`-gramme multiplicities `k`. -/
def noRepeatCardCount (L : ℕ) (k : ℕ →₀ ℕ) : ℕ :=
  L + 1 - occupiedPositions k

/-- Definitional equation for `noRepeatCardCount`. -/
theorem noRepeatCardCount_def :
    noRepeatCardCount = fun L k ↦ L + 1 - occupiedPositions k := by
  rfl

/-- Evaluation of `noRepeatCardCount`. -/
@[simp]
theorem noRepeatCardCount_apply (L : ℕ) (k : ℕ →₀ ℕ) :
    noRepeatCardCount L k = L + 1 - occupiedPositions k := by
  rfl

/-- A repetition figure of overlap `L` with `r`-gramme multiplicities `k` is admissible if `k 0 = 0`
and all `r`-gramme cards fit within the `L + 1` positions (including the trailing `O`). -/
def IsAdmissibleFigure (L : ℕ) (k : ℕ →₀ ℕ) : Prop :=
  k 0 = 0 ∧ occupiedPositions k ≤ L + 1

/-- Unfolding equivalence for `IsAdmissibleFigure`. -/
@[simp]
theorem isAdmissibleFigure_iff {L : ℕ} {k : ℕ →₀ ℕ} :
    IsAdmissibleFigure L k ↔ k 0 = 0 ∧ occupiedPositions k ≤ L + 1 := Iff.rfl

/-- The total number of repeated letters in an admissible figure of overlap `L` is at most `L`. -/
theorem IsAdmissibleFigure.repeatLetters_le {L : ℕ} {k : ℕ →₀ ℕ}
    (hk : IsAdmissibleFigure L k) : repeatLetters k ≤ L := by
  rcases eq_or_ne k.support ∅ with h0 | hne
  · rw [repeatLetters_apply, h0, Finset.sum_empty]
    exact Nat.zero_le L
  · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hkr₀ : 1 ≤ k r₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr₀)
    have hsplit : occupiedPositions k = repeatLetters k + ∑ r ∈ k.support, k r := by
      rw [occupiedPositions_apply, repeatLetters_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have hsum_pos : 1 ≤ ∑ r ∈ k.support, k r := by
      calc
        1 ≤ k r₀ := hkr₀
        _ ≤ ∑ r ∈ k.support, k r := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr₀
    have hle := hk.2
    omega

/-- The proportion of right urn draws producing a given repetition figure of overlap `L` and
`r`-gramme multiplicities `k`: `A^(L + 1 - ∑ (r + 1) k_r) * ∏ r, α_r^{k_r}`. -/
noncomputable def rightDrawProb (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) : ℝ :=
  (noRepeatProb α) ^ (noRepeatCardCount L k) * ∏ r ∈ k.support, (α r) ^ (k r)

/-- Definitional equation for `rightDrawProb`. -/
theorem rightDrawProb_def :
    rightDrawProb = fun α L k ↦
      (noRepeatProb α) ^ (noRepeatCardCount L k) * ∏ r ∈ k.support, (α r) ^ (k r) := by
  rfl

/-- Evaluation of `rightDrawProb`. -/
@[simp]
theorem rightDrawProb_apply (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) :
    rightDrawProb α L k =
      (noRepeatProb α) ^ (noRepeatCardCount L k) * ∏ r ∈ k.support, (α r) ^ (k r) := by
  rfl

/-- The finite-support product in `rightDrawProb` agrees with the infinite product over `r : ℕ`. -/
theorem tprod_alpha_pow_eq_prod (α : ℕ → ℝ) (k : ℕ →₀ ℕ) :
    ∏' r : ℕ, (α r) ^ (k r) = ∏ r ∈ k.support, (α r) ^ (k r) := by
  refine tprod_eq_prod fun r hr ↦ ?_
  have hzero : k r = 0 := Finsupp.notMem_support_iff.mp hr
  rw [hzero, pow_zero]

private theorem cardsDrawProb_eq_pow_mul_prod (α : ℕ → ℝ) (cards : List ℕ) :
    cardsDrawProb α cards =
      (noRepeatProb α) ^ (cards.count 0) *
        ∏ r ∈ (cardCounts cards).support, (α r) ^ (cardCounts cards r) := by
  induction cards with
  | nil =>
    have hsupp : (cardCounts ([] : List ℕ)).support = ∅ := by
      ext r
      simp [Finsupp.mem_support_iff, cardCounts_apply]
    simp [cardsDrawProb_apply, hsupp]
  | cons c cs ih =>
    simp only [cardsDrawProb_apply, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    by_cases hc : c = 0
    · subst hc
      have hcc : cardCounts (0 :: cs) = cardCounts cs := by
        ext r
        cases r with
        | zero => simp
        | succ m =>
          simp only [cardCounts_succ, List.count_cons, beq_iff_eq]
          simp
      rw [hcc]
      simp only [↓reduceIte, List.count_cons_self, pow_succ]
      ring
    · have hcnt0 : (c :: cs).count 0 = cs.count 0 := by
        simp [hc]
      have hcc_eq : cardCounts (c :: cs) = cardCounts cs + Finsupp.single c 1 := by
        ext r
        cases r with
        | zero =>
          simp [hc]
        | succ m =>
          simp only [cardCounts_succ, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
            List.count_cons, beq_iff_eq]
      have hprod_eq :
          ∏ r ∈ (cardCounts (c :: cs)).support, (α r) ^ (cardCounts (c :: cs) r) =
            α c * ∏ r ∈ (cardCounts cs).support, (α r) ^ (cardCounts cs r) := by
        rw [← tprod_alpha_pow_eq_prod, ← tprod_alpha_pow_eq_prod]
        have hS : (cardCounts (c :: cs)).support ⊆ insert c (cardCounts cs).support := by
          intro r hr
          rw [hcc_eq] at hr
          have hsub := Finsupp.support_add (g₁ := cardCounts cs) (g₂ := Finsupp.single c 1) hr
          rw [Finset.mem_union] at hsub
          rcases hsub with h1 | h2
          · exact Finset.mem_insert_of_mem h1
          · have hrc : r = c := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
            subst hrc
            exact Finset.mem_insert_self r _
        have hS2 : (cardCounts cs).support ⊆ insert c (cardCounts cs).support :=
          Finset.subset_insert _ _
        rw [tprod_eq_prod (s := insert c (cardCounts cs).support) (fun r hr ↦ by
              have hnot : r ∉ (cardCounts (c :: cs)).support := fun h ↦ hr (hS h)
              rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]),
            tprod_eq_prod (s := insert c (cardCounts cs).support) (fun r hr ↦ by
              have hnot : r ∉ (cardCounts cs).support := fun h ↦ hr (hS2 h)
              rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])]
        rw [← Finset.mul_prod_erase (insert c (cardCounts cs).support)
              (fun r ↦ (α r) ^ (cardCounts (c :: cs) r)) (Finset.mem_insert_self c _),
            ← Finset.mul_prod_erase (insert c (cardCounts cs).support)
              (fun r ↦ (α r) ^ (cardCounts cs r)) (Finset.mem_insert_self c _)]
        have hval_c : cardCounts (c :: cs) c = cardCounts cs c + 1 := by
          rw [hcc_eq, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        rw [hval_c, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hrc : r ≠ c := (Finset.mem_erase.mp hr).1
        rw [hcc_eq, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hrc, add_zero]
      rw [hcnt0, hprod_eq]
      simp only [hc, ↓reduceIte]
      ring

/-- Every concrete card sequence `cards` whose drawn repetition figure has length `L + 1` has
i.i.d. draw probability equal to `rightDrawProb α L (cardCounts cards)`. -/
theorem cardsDrawProb_eq_rightDrawProb (α : ℕ → ℝ) {cards : List ℕ} {L : ℕ}
    (h : (drawFigure cards).length = L + 1) :
    cardsDrawProb α cards = rightDrawProb α L (cardCounts cards) := by
  rw [cardsDrawProb_eq_pow_mul_prod, rightDrawProb_apply, noRepeatCardCount_apply,
    occupiedPositions_apply, count_zero_eq_sub_sum_cardCounts h]

/-- The exact conditional probability of a repetition figure among accepted comparisons of overlap
`L`: the draw probability divided by the finite-length acceptance probability at `L + 1`. -/
noncomputable def exactRightComparisonProb (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) : ℝ :=
  rightDrawProb α L k / acceptanceProb α (L + 1)

/-- Definitional equation for `exactRightComparisonProb`. -/
theorem exactRightComparisonProb_def :
    exactRightComparisonProb =
      fun α L k ↦ rightDrawProb α L k / acceptanceProb α (L + 1) := by
  rfl

/-- Evaluation of `exactRightComparisonProb`. -/
@[simp]
theorem exactRightComparisonProb_apply (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) :
    exactRightComparisonProb α L k = rightDrawProb α L k / acceptanceProb α (L + 1) := by
  rfl

/-- Turing's large-overlap asymptotic proportion of relevant right comparisons:
`(1 + ∑' r, r * α r) * A^(L + 1 - ∑ (r + 1) k_r) * ∏ r, α_r^{k_r}`. -/
noncomputable def rightComparisonProb (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) : ℝ :=
  meanCardLength α * rightDrawProb α L k

/-- Definitional equation for `rightComparisonProb`. -/
theorem rightComparisonProb_def :
    rightComparisonProb = fun α L k ↦ meanCardLength α * rightDrawProb α L k := by
  rfl

/-- Evaluation of `rightComparisonProb`. -/
@[simp]
theorem rightComparisonProb_apply (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) :
    rightComparisonProb α L k = meanCardLength α * rightDrawProb α L k := by
  rfl

/-- As the overlap `L` tends to infinity, the inverse acceptance-probability factor
`(acceptanceProb α (L + 1))⁻¹` scaling `rightDrawProb` to `exactRightComparisonProb` converges to
`meanCardLength α = 1 + ∑' r, r * α r`. -/
theorem tendsto_inv_acceptanceProb_succ {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    Tendsto (fun L : ℕ ↦ (acceptanceProb α (L + 1))⁻¹) atTop (𝓝 (meanCardLength α)) := by
  have hmean_pos : 0 < meanCardLength α := lt_of_lt_of_le zero_lt_one hα.one_le_meanCardLength
  have hlim : Tendsto (fun L : ℕ ↦ acceptanceProb α (L + 1)) atTop
      (𝓝 (1 / meanCardLength α)) :=
    (tendsto_acceptanceProb hα).comp (tendsto_add_atTop_nat 1)
  have hne : (1 / meanCardLength α : ℝ) ≠ 0 := one_div_ne_zero hmean_pos.ne'
  have hinv := hlim.inv₀ hne
  simpa [one_div, inv_inv] using hinv

/-- Turing's urn-derived proportion of relevant wrong comparisons (hatted 26-letter alphabet):
`(26 / 25) * (25 / 26)^(L + 1 - ∑ (r + 1) k_r) * ∏ r, (25 / 26^(r + 1))^{k_r}`. -/
noncomputable def wrongComparisonProb (L : ℕ) (k : ℕ →₀ ℕ) : ℝ :=
  (26 / 25 : ℝ) * (25 / 26 : ℝ) ^ (noRepeatCardCount L k) *
    ∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r)

/-- Definitional equation for `wrongComparisonProb`. -/
theorem wrongComparisonProb_def :
    wrongComparisonProb = fun L k ↦
      (26 / 25 : ℝ) * (25 / 26 : ℝ) ^ (noRepeatCardCount L k) *
        ∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r) := by
  rfl

/-- Evaluation of `wrongComparisonProb`. -/
@[simp]
theorem wrongComparisonProb_apply (L : ℕ) (k : ℕ →₀ ℕ) :
    wrongComparisonProb L k =
      (26 / 25 : ℝ) * (25 / 26 : ℝ) ^ (noRepeatCardCount L k) *
        ∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r) := by
  rfl

/-- Specializing `rightComparisonProb` to the hatted urn distribution recovers
`wrongComparisonProb`. -/
theorem rightComparisonProb_hattedAlpha {L : ℕ} {k : ℕ →₀ ℕ} (hk0 : k 0 = 0) :
    rightComparisonProb hattedAlpha L k = wrongComparisonProb L k := by
  rw [rightComparisonProb_apply, rightDrawProb_apply, meanCardLength_hattedAlpha,
    noRepeatProb_hattedAlpha, wrongComparisonProb_apply, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr0 : r ≠ 0 := by
    intro h0
    subst h0
    exact Finsupp.mem_support_iff.mp hr hk0
  cases r with
  | zero => exact absurd rfl hr0
  | succ m => simp [hattedAlpha_succ]

/-- For hatted material, the exact finite-overlap comparison probability equals
`wrongComparisonProb` for every overlap `L : ℕ` (no large-`L` error). -/
theorem exactRightComparisonProb_hattedAlpha {L : ℕ} {k : ℕ →₀ ℕ} (hk0 : k 0 = 0) :
    exactRightComparisonProb hattedAlpha L k = wrongComparisonProb L k := by
  rw [exactRightComparisonProb_apply, acceptanceProb_hattedAlpha_eq (L + 1) (by omega),
    ← rightComparisonProb_hattedAlpha hk0, rightComparisonProb_apply, meanCardLength_hattedAlpha]
  ring

/-- The urn-derived wrong-comparison proportion `wrongComparisonProb L k` is strictly positive. -/
theorem wrongComparisonProb_pos (L : ℕ) (k : ℕ →₀ ℕ) : 0 < wrongComparisonProb L k := by
  rw [wrongComparisonProb_apply]
  positivity

/-- **Hatted Equivalence Theorem**: for any admissible repetition figure of overlap `L` and
`r`-gramme multiplicities `k`, the urn-derived wrong-comparison proportion `wrongComparisonProb`
simplifies identically to Turing's repaired Page II formula
`(1 / 26)^(repeatLetters k) * (25 / 26)^(L - repeatLetters k)`. -/
theorem wrongComparisonProb_eq_repaired_hatted_ratio {L : ℕ} {k : ℕ →₀ ℕ}
    (hk : IsAdmissibleFigure L k) :
    wrongComparisonProb L k =
      (1 / 26 : ℝ) ^ (repeatLetters k) * (25 / 26 : ℝ) ^ (L - repeatLetters k) := by
  rw [wrongComparisonProb_apply]
  have hprod :
      ∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r) =
        (25 : ℝ) ^ (∑ r ∈ k.support, k r) / (26 : ℝ) ^ (occupiedPositions k) := by
    rw [occupiedPositions_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [div_pow, ← pow_mul]
  rw [hprod, noRepeatCardCount_apply]
  have hocc_split : occupiedPositions k = repeatLetters k + ∑ r ∈ k.support, k r := by
    rw [occupiedPositions_apply, repeatLetters_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hR_le : repeatLetters k ≤ L := hk.repeatLetters_le
  have hocc_le : occupiedPositions k ≤ L + 1 := hk.2
  have hpow25_add :
      (25 : ℝ) ^ (L + 1 - occupiedPositions k) * (25 : ℝ) ^ (∑ r ∈ k.support, k r) =
        (25 : ℝ) * (25 : ℝ) ^ (L - repeatLetters k) := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hpow26_add :
      (26 : ℝ) ^ (L + 1 - occupiedPositions k) * (26 : ℝ) ^ (occupiedPositions k) =
        (26 : ℝ) * (26 : ℝ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hocc_le, pow_succ']
  have hpow26_L :
      (26 : ℝ) ^ (repeatLetters k) * (26 : ℝ) ^ (L - repeatLetters k) = (26 : ℝ) ^ L := by
    rw [← pow_add, Nat.add_sub_of_le hR_le]
  rw [div_pow, div_pow, div_pow, one_pow]
  have h1 : (26 : ℝ) ^ (L + 1 - occupiedPositions k) ≠ 0 := by positivity
  have h2 : (26 : ℝ) ^ (occupiedPositions k) ≠ 0 := by positivity
  have h3 : (26 : ℝ) ^ (repeatLetters k) ≠ 0 := by positivity
  have h4 : (26 : ℝ) ^ (L - repeatLetters k) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]
  calc
    (26 * (25 : ℝ) ^ (L + 1 - occupiedPositions k) * (25 : ℝ) ^ (∑ r ∈ k.support, k r)) *
        (26 : ℝ) ^ (repeatLetters k) * (26 : ℝ) ^ (L - repeatLetters k)
      = 26 * ((25 : ℝ) ^ (L + 1 - occupiedPositions k) * (25 : ℝ) ^ (∑ r ∈ k.support, k r)) *
          ((26 : ℝ) ^ (repeatLetters k) * (26 : ℝ) ^ (L - repeatLetters k)) := by ring
    _ = 26 * (25 * (25 : ℝ) ^ (L - repeatLetters k)) * (26 : ℝ) ^ L := by
          rw [hpow25_add, hpow26_L]
    _ = 25 * (25 : ℝ) ^ (L - repeatLetters k) * (26 * (26 : ℝ) ^ L) := by ring
    _ = 25 * (25 : ℝ) ^ (L - repeatLetters k) *
          ((26 : ℝ) ^ (L + 1 - occupiedPositions k) * (26 : ℝ) ^ (occupiedPositions k)) := by
          rw [hpow26_add]
    _ = 25 * (26 : ℝ) ^ (L + 1 - occupiedPositions k) * (26 : ℝ) ^ (occupiedPositions k) *
          (25 : ℝ) ^ (L - repeatLetters k) := by ring

/-- Direct bridge to `BayesianHatted.hatted_wrong_ratio_eq`: for any length-`L` Boolean repetition
figure `w` whose `r`-gramme multiplicities `k` satisfy `repeatLetters k = repeatCount w`,
`wrongComparisonProb L k` equals the exact finite-alphabet uniform proportion of pairs in
`Fin 26` producing `w`. -/
theorem wrongComparisonProb_eq_hatted_wrong_ratio {L : ℕ} {w : Fin L → Bool} {k : ℕ →₀ ℕ}
    (hk : IsAdmissibleFigure L k) (hR : repeatLetters k = repeatCount w) :
    wrongComparisonProb L k =
      ((matchingPairs (α := Fin 26) w).card : ℝ) /
        (Fintype.card ((Fin L → Fin 26) × (Fin L → Fin 26)) : ℝ) := by
  rw [wrongComparisonProb_eq_repaired_hatted_ratio hk, hR, hatted_wrong_ratio_eq]

/-! ### Posterior odds `q` and log-odds weights `μ_r`, `ν` -/

/-- The posterior odds `q` on a fit with prior odds `lam`, urn distribution `α`, overlap `L`, and
`r`-gramme multiplicities `k`, defined as
`lam * rightComparisonProb α L k / wrongComparisonProb L k`. -/
noncomputable def posteriorOdds (lam : ℝ) (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) : ℝ :=
  lam * (rightComparisonProb α L k / wrongComparisonProb L k)

/-- Definitional equation for `posteriorOdds`. -/
theorem posteriorOdds_def :
    posteriorOdds = fun lam α L k ↦
      lam * (rightComparisonProb α L k / wrongComparisonProb L k) := by
  rfl

/-- Evaluation of `posteriorOdds`. -/
@[simp]
theorem posteriorOdds_apply (lam : ℝ) (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) :
    posteriorOdds lam α L k = lam * (rightComparisonProb α L k / wrongComparisonProb L k) := by
  rfl

/-- **Turing's Posterior Odds Formula** (`arXiv:1505.04715v2`, p. VII):
`q = lam * (25 * (1 + ∑ r α_r) / 26) * (26 A / 25)^(L + 1 - ∑ (r + 1) k_r)`
times `∏ (26^(r + 1) α_r / 25)^k_r`. -/
theorem posteriorOdds_eq (lam : ℝ) (α : ℕ → ℝ) (L : ℕ) (k : ℕ →₀ ℕ) :
    posteriorOdds lam α L k =
      lam * (25 * meanCardLength α / 26) *
        (26 * noRepeatProb α / 25) ^ (noRepeatCardCount L k) *
        ∏ r ∈ k.support, ((26 : ℝ) ^ (r + 1) * α r / 25) ^ (k r) := by
  rw [posteriorOdds_apply, rightComparisonProb_apply, rightDrawProb_apply,
    wrongComparisonProb_apply]
  have hprod_div :
      (∏ r ∈ k.support, (α r) ^ (k r)) /
          (∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r)) =
        ∏ r ∈ k.support, ((26 : ℝ) ^ (r + 1) * α r / 25) ^ (k r) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← div_pow]
    congr 1
    field_simp
  have hA_div :
      (noRepeatProb α) ^ (noRepeatCardCount L k) /
          (25 / 26 : ℝ) ^ (noRepeatCardCount L k) =
        (26 * noRepeatProb α / 25) ^ (noRepeatCardCount L k) := by
    rw [← div_pow]
    congr 1
    ring
  have hcoeff : meanCardLength α / (26 / 25 : ℝ) = 25 * meanCardLength α / 26 := by ring
  have hne1 : (26 / 25 : ℝ) ≠ 0 := by norm_num
  have hne2 : (25 / 26 : ℝ) ^ (noRepeatCardCount L k) ≠ 0 := by positivity
  have hne3 : (∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    positivity
  calc
    lam * (meanCardLength α *
        ((noRepeatProb α) ^ (noRepeatCardCount L k) * ∏ r ∈ k.support, (α r) ^ (k r)) /
        ((26 / 25 : ℝ) * (25 / 26 : ℝ) ^ (noRepeatCardCount L k) *
          ∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r)))
      = lam * (meanCardLength α / (26 / 25 : ℝ)) *
          ((noRepeatProb α) ^ (noRepeatCardCount L k) /
            (25 / 26 : ℝ) ^ (noRepeatCardCount L k)) *
          ((∏ r ∈ k.support, (α r) ^ (k r)) /
            (∏ r ∈ k.support, (25 / (26 : ℝ) ^ (r + 1)) ^ (k r))) := by
          field_simp [hne1, hne2, hne3]
    _ = lam * (25 * meanCardLength α / 26) *
          (26 * noRepeatProb α / 25) ^ (noRepeatCardCount L k) *
          ∏ r ∈ k.support, ((26 : ℝ) ^ (r + 1) * α r / 25) ^ (k r) := by
          rw [hcoeff, hA_div, hprod_div]

/-- Positivity of the posterior odds `q` whenever prior odds `lam > 0`, `α` is an urn distribution,
and every occurring `r`-gramme has strictly positive probability `α r > 0`. -/
theorem posteriorOdds_pos {lam : ℝ} {α : ℕ → ℝ} {L : ℕ} {k : ℕ →₀ ℕ}
    (hlam : 0 < lam) (hα : IsUrnDistribution α) (hk_pos : ∀ r ∈ k.support, 0 < α r) :
    0 < posteriorOdds lam α L k := by
  rw [posteriorOdds_apply, rightComparisonProb_apply, rightDrawProb_apply]
  have hmean : 0 < meanCardLength α := lt_of_lt_of_le zero_lt_one hα.one_le_meanCardLength
  have hA : 0 < noRepeatProb α := hα.noRepeatProb_pos
  have hprod : 0 < ∏ r ∈ k.support, (α r) ^ (k r) :=
    Finset.prod_pos fun r hr ↦ pow_pos (hk_pos r hr) _
  have hwrong : 0 < wrongComparisonProb L k := wrongComparisonProb_pos L k
  positivity

/-- The log-odds weight `μ_r` assigned to each `r`-gramme repeat (`arXiv:1505.04715v2`, p. VII):
`μ_r = log (α_r * 26^(r + 1) / 25) - (r + 1) * log (26 A / 25)`. -/
noncomputable def weightMu (α : ℕ → ℝ) (r : ℕ) : ℝ :=
  Real.log (α r * (26 : ℝ) ^ (r + 1) / 25) - ((r + 1 : ℕ) : ℝ) * Real.log (26 * noRepeatProb α / 25)

/-- Definitional equation for `weightMu`. -/
theorem weightMu_def :
    weightMu = fun α r ↦
      Real.log (α r * (26 : ℝ) ^ (r + 1) / 25) -
        ((r + 1 : ℕ) : ℝ) * Real.log (26 * noRepeatProb α / 25) := by
  rfl

/-- Evaluation of `weightMu`. -/
@[simp]
theorem weightMu_apply (α : ℕ → ℝ) (r : ℕ) :
    weightMu α r =
      Real.log (α r * (26 : ℝ) ^ (r + 1) / 25) -
        ((r + 1 : ℕ) : ℝ) * Real.log (26 * noRepeatProb α / 25) := by
  rfl

/-- The per-letter overlap penalty `ν = log (25 / (26 A))` (`arXiv:1505.04715v2`, p. VII). -/
noncomputable def weightNu (α : ℕ → ℝ) : ℝ :=
  Real.log (25 / (26 * noRepeatProb α))

/-- Definitional equation for `weightNu`. -/
theorem weightNu_def :
    weightNu = fun α ↦ Real.log (25 / (26 * noRepeatProb α)) := by
  rfl

/-- Evaluation of `weightNu`. -/
@[simp]
theorem weightNu_apply (α : ℕ → ℝ) :
    weightNu α = Real.log (25 / (26 * noRepeatProb α)) := by
  rfl

/-- The constant end-effect discrepancy `log [(1 - ∑ α_r)(1 + ∑ r α_r)]` appearing in Turing's
asymptotic log-odds formula (`arXiv:1505.04715v2`, pp. VII–VIII). -/
noncomputable def overlapZeroDiscrepancy (α : ℕ → ℝ) : ℝ :=
  Real.log (noRepeatProb α * meanCardLength α)

/-- Definitional equation for `overlapZeroDiscrepancy`. -/
theorem overlapZeroDiscrepancy_def :
    overlapZeroDiscrepancy = fun α ↦ Real.log (noRepeatProb α * meanCardLength α) := by
  rfl

/-- Evaluation of `overlapZeroDiscrepancy`. -/
@[simp]
theorem overlapZeroDiscrepancy_apply (α : ℕ → ℝ) :
    overlapZeroDiscrepancy α = Real.log (noRepeatProb α * meanCardLength α) := by
  rfl

/-- **Turing's Log-Odds Formula** (`arXiv:1505.04715v2`, p. VII):
`log q = log lam + ∑ μ_r k_r - ν L + log [(1 - ∑ α_r)(1 + ∑ r α_r)]`. -/
theorem log_posteriorOdds_eq {lam : ℝ} {α : ℕ → ℝ} {L : ℕ} {k : ℕ →₀ ℕ}
    (hlam : 0 < lam) (hα : IsUrnDistribution α) (hk : IsAdmissibleFigure L k)
    (hk_pos : ∀ r ∈ k.support, 0 < α r) :
    Real.log (posteriorOdds lam α L k) =
      Real.log lam + (∑ r ∈ k.support, weightMu α r * (k r : ℝ)) - weightNu α * (L : ℝ) +
        overlapZeroDiscrepancy α := by
  rw [posteriorOdds_eq]
  have hmean_pos : 0 < meanCardLength α := lt_of_lt_of_le zero_lt_one hα.one_le_meanCardLength
  have hA_pos : 0 < noRepeatProb α := hα.noRepeatProb_pos
  have hc1_pos : 0 < 25 * meanCardLength α / 26 := by positivity
  have hA26_pos : 0 < 26 * noRepeatProb α / 25 := by positivity
  have hpow_pos : 0 < (26 * noRepeatProb α / 25) ^ (noRepeatCardCount L k) := by positivity
  have hterm_pos : ∀ r ∈ k.support, 0 < ((26 : ℝ) ^ (r + 1) * α r / 25) ^ (k r) := fun r hr ↦
    pow_pos (by have := hk_pos r hr; positivity) _
  have hprod_pos : 0 < ∏ r ∈ k.support, ((26 : ℝ) ^ (r + 1) * α r / 25) ^ (k r) :=
    Finset.prod_pos hterm_pos
  rw [Real.log_mul (by positivity) hprod_pos.ne',
    Real.log_mul (by positivity) hpow_pos.ne',
    Real.log_mul hlam.ne' hc1_pos.ne',
    Real.log_pow,
    Real.log_prod (fun r hr ↦ (hterm_pos r hr).ne')]
  have hsum_log :
      ∑ r ∈ k.support, Real.log (((26 : ℝ) ^ (r + 1) * α r / 25) ^ (k r)) =
        ∑ r ∈ k.support, (k r : ℝ) * Real.log (α r * (26 : ℝ) ^ (r + 1) / 25) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Real.log_pow]
    ring_nf
  rw [hsum_log]
  have hcount_cast :
      (noRepeatCardCount L k : ℝ) =
        (L : ℝ) + 1 - ∑ r ∈ k.support, ((r + 1 : ℕ) : ℝ) * (k r : ℝ) := by
    rw [noRepeatCardCount_apply, Nat.cast_sub hk.2, Nat.cast_add, Nat.cast_one,
      occupiedPositions_apply, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_mul]
  have hnu_neg : -weightNu α = Real.log (26 * noRepeatProb α / 25) := by
    rw [weightNu_apply, ← Real.log_inv]
    congr 1
    field_simp [hA_pos.ne']
  have hdisc :
      overlapZeroDiscrepancy α =
        Real.log (25 * meanCardLength α / 26) + Real.log (26 * noRepeatProb α / 25) := by
    rw [overlapZeroDiscrepancy_apply, ← Real.log_mul hc1_pos.ne' hA26_pos.ne']
    congr 1
    ring
  have hmu_sum :
      ∑ r ∈ k.support, weightMu α r * (k r : ℝ) =
        (∑ r ∈ k.support, (k r : ℝ) * Real.log (α r * (26 : ℝ) ^ (r + 1) / 25)) -
          (∑ r ∈ k.support, ((r + 1 : ℕ) : ℝ) * (k r : ℝ)) *
            Real.log (26 * noRepeatProb α / 25) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [weightMu_apply]
    ring
  rw [hcount_cast, hmu_sum, hdisc]
  have hnu : weightNu α = -Real.log (26 * noRepeatProb α / 25) := by linarith
  rw [hnu]
  ring

/-! ### Approximation of `ν`, overlap-zero discrepancy, and hatted specialization -/

/-- Exact decomposition of `ν`: `ν = -log (1 - ∑ α_r) - log (26 / 25)`. -/
theorem weightNu_eq_neg_log_sub {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    weightNu α = -Real.log (noRepeatProb α) - Real.log (26 / 25) := by
  have hA : 0 < noRepeatProb α := hα.noRepeatProb_pos
  rw [weightNu_apply, ← Real.log_inv (noRepeatProb α), ← Real.log_div (inv_ne_zero hA.ne')
    (by norm_num : (26 / 25 : ℝ) ≠ 0)]
  congr 1
  field_simp [hA.ne']

/-- Sharp lower bound on `log (26 / 25)`: `2 / 51 < log (26 / 25)`. -/
theorem two_div_fiftyOne_lt_log_26_div_25 : (2 / 51 : ℝ) < Real.log (26 / 25) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hbd := Real.exp_bound' (x := (2 / 51 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by omega)
  have hnum :
      (∑ m ∈ Finset.range 3, (2 / 51 : ℝ) ^ m / (Nat.factorial m : ℝ)) +
          (2 / 51 : ℝ) ^ 3 * ((3 : ℕ) + 1) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) <
        (26 / 25 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

/-- Sharp upper bound on `log (26 / 25)`: `log (26 / 25) < 2 / 51 + 6 / 10^6`. -/
theorem log_26_div_25_lt_two_div_fiftyOne_add :
    Real.log (26 / 25) < (2 / 51 : ℝ) + 6 / 10 ^ 6 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hbd := Real.sum_le_exp_of_nonneg (x := (2 / 51 : ℝ) + 6 / 10 ^ 6) (by norm_num) 4
  have hnum :
      (26 / 25 : ℝ) <
        ∑ i ∈ Finset.range 4, ((2 / 51 : ℝ) + 6 / 10 ^ 6) ^ i / (Nat.factorial i : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  linarith

/-- Quantitative two-sided error bound justifying Turing's approximation
`ν = log (25 / (26 A)) ≈ ∑ α_r - 2 / 51` (`arXiv:1505.04715v2`, p. VII): letting `S = ∑' r, α r`,
the error satisfies `-6 / 10^6 < ν - (S - 2 / 51) < S^2 / (1 - S)`. -/
theorem weightNu_approx_bounds {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    -(6 / 10 ^ 6 : ℝ) < weightNu α - ((∑' r, α r) - 2 / 51) ∧
      weightNu α - ((∑' r, α r) - 2 / 51) < (∑' r, α r) ^ 2 / noRepeatProb α := by
  set S := ∑' r, α r
  have hA : 0 < noRepeatProb α := hα.noRepeatProb_pos
  have hA_eq : noRepeatProb α = 1 - S := noRepeatProb_apply α
  have h1S : (1 : ℝ) - S ≠ 0 := by linarith [hA, hA_eq]
  have hlog_lower : S ≤ -Real.log (noRepeatProb α) := by
    have h := Real.log_le_sub_one_of_pos hA
    rw [hA_eq] at h ⊢
    linarith
  have hlog_upper : -Real.log (noRepeatProb α) ≤ S / noRepeatProb α := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hA)
    rw [Real.log_inv] at h
    have hident : (noRepeatProb α)⁻¹ - 1 = S / noRepeatProb α := by
      rw [hA_eq]
      field_simp [h1S]
      ring
    linarith
  have hS_split : S / noRepeatProb α - S = S ^ 2 / noRepeatProb α := by
    rw [hA_eq]
    field_simp [h1S]
    ring
  have h26_lo := two_div_fiftyOne_lt_log_26_div_25
  have h26_hi := log_26_div_25_lt_two_div_fiftyOne_add
  rw [weightNu_eq_neg_log_sub hα]
  constructor
  · linarith
  · linarith

/-- Absolute error bound for Turing's approximation `ν ≈ ∑ α_r - 2 / 51`:
`|ν - (∑ α_r - 2 / 51)| ≤ (∑ α_r)^2 / (1 - ∑ α_r) + 6 / 10^6`. -/
theorem abs_weightNu_sub_approx_le {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    |weightNu α - ((∑' r, α r) - 2 / 51)| ≤ (∑' r, α r) ^ 2 / noRepeatProb α + 6 / 10 ^ 6 := by
  obtain ⟨hlo, hhi⟩ := weightNu_approx_bounds hα
  have hnn : 0 ≤ (∑' r, α r) ^ 2 / noRepeatProb α := by
    have hA := hα.noRepeatProb_pos
    positivity
  rw [abs_le]
  constructor <;> linarith

/-- **Overlap-Zero Discrepancy** (`arXiv:1505.04715v2`, p. VIII): at overlap `L = 0` with no
repeats (`k = 0`), Turing's asymptotic log-odds formula evaluates to
`log lam + log [(1 - ∑ α_r)(1 + ∑ r α_r)]`, differing from `log lam` by
`overlapZeroDiscrepancy α`. -/
theorem log_posteriorOdds_overlap_zero {lam : ℝ} {α : ℕ → ℝ}
    (hlam : 0 < lam) (hα : IsUrnDistribution α) :
    Real.log (posteriorOdds lam α 0 0) - Real.log lam = overlapZeroDiscrepancy α := by
  have hk : IsAdmissibleFigure 0 0 := by simp [IsAdmissibleFigure]
  have hlog := log_posteriorOdds_eq hlam hα hk (by simp)
  simp only [Finsupp.support_zero, Finset.sum_empty, Nat.cast_zero, mul_zero, add_zero,
    sub_zero] at hlog
  linarith

/-- By contrast, using the exact finite-overlap acceptance probability `acceptanceProb α 1 = A`,
both exact right and wrong comparison probabilities equal `1` at `L = 0, k = 0`, so the exact
finite-`L` odds equal the prior odds `lam` with zero discrepancy. -/
theorem exact_overlap_zero_no_discrepancy {lam : ℝ} {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    exactRightComparisonProb α 0 0 = 1 ∧ wrongComparisonProb 0 0 = 1 ∧
      lam * (exactRightComparisonProb α 0 0 / wrongComparisonProb 0 0) = lam := by
  have hacc1 : acceptanceProb α 1 = noRepeatProb α := by
    have h := acceptanceProb_succ hα 0
    simp only [acceptanceProb_zero hα, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at h
    exact h
  have hright1 : exactRightComparisonProb α 0 0 = 1 := by
    rw [exactRightComparisonProb_apply, rightDrawProb_apply, hacc1]
    simp only [noRepeatCardCount_apply, occupiedPositions_apply, Finsupp.support_zero,
      Finset.sum_empty, zero_add, Nat.sub_zero, pow_one, Finset.prod_empty, mul_one]
    exact div_self hα.noRepeatProb_pos.ne'
  have hwrong1 : wrongComparisonProb 0 0 = 1 := by
    rw [wrongComparisonProb_apply]
    simp
  refine ⟨hright1, hwrong1, ?_⟩
  rw [hright1, hwrong1, div_one, mul_one]

/-- Algebraic cancellation explaining why the overlap-zero discrepancy is second-order: the linear
term in `α 1` cancels identically in `(1 - ∑ α_r)(1 + ∑ r α_r) - 1`. -/
theorem overlapZeroDiscrepancy_argument_sub_one (α : ℕ → ℝ) :
    noRepeatProb α * meanCardLength α - 1 =
      ((∑' r : ℕ, (r : ℝ) * α r) - ∑' r : ℕ, α r) -
        (∑' r : ℕ, α r) * (∑' r : ℕ, (r : ℝ) * α r) := by
  rw [noRepeatProb_apply, meanCardLength_apply]
  ring

/-- For hatted material, all scoring weights and the overlap-zero discrepancy vanish identically,
and the posterior odds equal the prior odds `lam` for every admissible repetition figure. -/
theorem hattedAlpha_weights_and_odds {lam : ℝ} {L : ℕ} {k : ℕ →₀ ℕ} (hk0 : k 0 = 0) :
    weightNu hattedAlpha = 0 ∧
      (∀ r : ℕ, 1 ≤ r → weightMu hattedAlpha r = 0) ∧
      overlapZeroDiscrepancy hattedAlpha = 0 ∧
      posteriorOdds lam hattedAlpha L k = lam := by
  have hnu : weightNu hattedAlpha = 0 := by
    rw [weightNu_apply, noRepeatProb_hattedAlpha]
    norm_num
  have hmu : ∀ r : ℕ, 1 ≤ r → weightMu hattedAlpha r = 0 := by
    intro r hr
    rcases Nat.exists_eq_add_of_le' hr with ⟨m, rfl⟩
    rw [weightMu_apply, hattedAlpha_succ, noRepeatProb_hattedAlpha]
    have h1 : (25 / (26 : ℝ) ^ (m + 2)) * (26 : ℝ) ^ (m + 1 + 1) / 25 = 1 := by
      have hpow : (26 : ℝ) ^ (m + 2) ≠ 0 := by positivity
      field_simp [hpow]
    have h2 : (26 : ℝ) * (25 / 26) / 25 = 1 := by norm_num
    rw [h1, h2]
    simp
  have hdisc : overlapZeroDiscrepancy hattedAlpha = 0 := by
    rw [overlapZeroDiscrepancy_apply, noRepeatProb_hattedAlpha, meanCardLength_hattedAlpha]
    norm_num
  have hodds : posteriorOdds lam hattedAlpha L k = lam := by
    rw [posteriorOdds_apply, rightComparisonProb_hattedAlpha hk0,
      div_self (wrongComparisonProb_pos L k).ne', mul_one]
  exact ⟨hnu, hmu, hdisc, hodds⟩

/-! ### Non-vacuity witness on Turing's Page I overlap-105 example -/

/-- Non-vacuity witness: an explicit non-hatted urn distribution and Turing's Page I comparison
example (overlap `L = 105`, one tetragramme, two bigrammes, and fifteen single-letter repeats)
jointly satisfying every hypothesis of `posteriorOdds_eq` and `log_posteriorOdds_eq`. -/
theorem exists_nonHatted_turing_example :
    ∃ (lam : ℝ) (α : ℕ → ℝ) (k : ℕ →₀ ℕ),
      0 < lam ∧
      IsUrnDistribution α ∧
      α ≠ hattedAlpha ∧
      IsAdmissibleFigure 105 k ∧
      k 1 = 15 ∧ k 2 = 2 ∧ k 4 = 1 ∧
      repeatLetters k = 23 ∧
      noRepeatCardCount 105 k = 65 ∧
      (∀ r ∈ k.support, 0 < α r) ∧
      0 < posteriorOdds lam α 105 k := by
  let α : ℕ → ℝ := fun r ↦ if r = 0 then 0 else (1 / 20 : ℝ) * (1 / 5 : ℝ) ^ r
  let k : ℕ →₀ ℕ := Finsupp.single 1 15 + Finsupp.single 2 2 + Finsupp.single 4 1
  have hgeom : HasSum (fun r : ℕ ↦ (1 / 5 : ℝ) ^ r) (1 - 1 / 5 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_full : HasSum (fun r : ℕ ↦ (1 / 20 : ℝ) * (1 / 5 : ℝ) ^ r) (1 / 16) := by
    convert hgeom.mul_left (1 / 20 : ℝ) using 1
    norm_num
  have hsum_α : HasSum α (1 / 80) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum_full
    have hshift : HasSum (fun n : ℕ ↦ α (n + 1)) (1 / 16 - 1 / 20) := by
      simpa [α, Finset.sum_range_one] using h1
    have h2 : HasSum (fun n : ℕ ↦ α (n + 1)) (1 / 80 - α 0) := by
      convert hshift using 1
      simp [α]
      norm_num
    exact (hasSum_nat_add_iff' 1).1 (by simpa [Finset.sum_range_one] using h2)
  have hmul_geom : HasSum (fun r : ℕ ↦ (r : ℝ) * (1 / 5 : ℝ) ^ r)
      ((1 / 5 : ℝ) / (1 - 1 / 5 : ℝ) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  have hsum_mul : Summable (fun r : ℕ ↦ (r : ℝ) * α r) := by
    have h := (hmul_geom.mul_left (1 / 20 : ℝ)).summable
    convert h using 1
    ext r
    cases r with
    | zero => simp [α]
    | succ m =>
      simp only [α, Nat.succ_ne_zero, ↓reduceIte]
      ring
  have hα : IsUrnDistribution α := by
    rw [isUrnDistribution_iff]
    refine ⟨by simp [α], fun r ↦ ?_, hsum_α.summable, ?_, hsum_mul⟩
    · by_cases hr : r = 0
      · simp [α, hr]
      · simp only [α, hr, ↓reduceIte]; positivity
    · rw [hsum_α.tsum_eq]
      norm_num
  have hne_hat : α ≠ hattedAlpha := by
    intro h
    have h1 := congrFun h 1
    simp only [α, hattedAlpha_succ, one_ne_zero, ↓reduceIte, pow_one] at h1
    norm_num at h1
  have hk0 : k 0 = 0 := by simp [k]
  have hk1 : k 1 = 15 := by simp [k]
  have hk2 : k 2 = 2 := by simp [k]
  have hk4 : k 4 = 1 := by simp [k]
  have hsupp : k.support = {1, 2, 4} := by
    ext r
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : r = 1
    · subst h1; simp [hk1]
    · by_cases h2 : r = 2
      · subst h2; simp [hk2]
      · by_cases h4 : r = 4
        · subst h4; simp [hk4]
        · simp [k, h1, h2, h4]
  have hR : repeatLetters k = 23 := by
    rw [repeatLetters_apply, hsupp]
    simp [hk1, hk2, hk4]
  have hocc : occupiedPositions k = 41 := by
    rw [occupiedPositions_apply, hsupp]
    simp [hk1, hk2, hk4]
  have hadm : IsAdmissibleFigure 105 k := ⟨hk0, by omega⟩
  have hn0 : noRepeatCardCount 105 k = 65 := by
    rw [noRepeatCardCount_apply, hocc]
  have hk_pos : ∀ r ∈ k.support, 0 < α r := by
    intro r hr
    rw [hsupp] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> simp [α]
  exact ⟨1, α, k, zero_lt_one, hα, hne_hat, hadm, hk1, hk2, hk4, hR, hn0, hk_pos,
    posteriorOdds_pos zero_lt_one hα hk_pos⟩

end Papers.arxiv_1505_04715

end
