module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Turing (typeset by Ian Taylor),
   "Paper On Statistics Of Repetitions", arXiv:1505.04715 (v2),
   https://arxiv.org/abs/1505.04715. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Fit Odds and Hatted Wrong-Comparison Ratios

This module formalizes the opening Bayesian formulation and hatted wrong-comparison calculation of
Alan M. Turing's *Paper on Statistics of Repetitions* (`arXiv:1505.04715v2`), proved under standard
Lean axioms:

* Odds `odds p = p / (1 - p)` and Bayes' rule in odds form, both for finite universes of message
  comparisons and for arbitrary probability measures.
* Repetition figures `repFigure`, repeat counts `repeatCount`, and exact counting of uniform
  ("hatted") message pairs producing a prescribed repetition figure over any finite alphabet and
  over the 26-letter alphabet `Fin 26`, together with invariance under uniform additive
  encipherment keys in `ZMod 26`.
* Disproofs of the two typesetting errors in the printed wrong-comparison ratio formula of
  `arXiv:1505.04715v2`, together with the sharp repaired formula `(1 / 26)^R * (25 / 26)^(L - R)`.
-/

public section

namespace Papers.arxiv_1505_04715

open scoped BigOperators
open MeasureTheory

/-! ## Odds and Bayesian Fit Probability -/

/-- The odds on an event of probability `p`, defined as `p / (1 - p)`. -/
noncomputable def odds (p : ℝ) : ℝ :=
  p / (1 - p)

/-- Definitional equation for `odds`. -/
theorem odds_def : odds = fun p ↦ p / (1 - p) := by
  rfl

/-- Evaluation of `odds` at a probability `p`. -/
@[simp]
theorem odds_apply (p : ℝ) : odds p = p / (1 - p) := by
  rfl

/-- The odds of an event with probability strictly between `0` and `1` are strictly positive. -/
theorem odds_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < odds p := by
  rw [odds_apply]
  exact div_pos hp0 (sub_pos.mpr hp1)

/-- The odds of an event with probability in `[0, 1]` are nonnegative. -/
theorem odds_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ odds p := by
  rw [odds_apply]
  exact div_nonneg hp0 (sub_nonneg.mpr hp1)

/-- Recovering probability `p` from its odds `odds p` whenever `p ≠ 1`. -/
theorem prob_eq_odds_div_one_add_odds {p : ℝ} (hp1 : p ≠ 1) :
    p = odds p / (1 + odds p) := by
  rw [odds_apply]
  have h1 : (1 : ℝ) - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  field_simp [h1]
  ring

/-- The posterior fit probability on a finite comparison set: the ratio of right relevant
comparisons to total relevant comparisons. -/
noncomputable def fitProbability {Ω : Type*} [DecidableEq Ω] (right relevant : Finset Ω) : ℝ :=
  ((right ∩ relevant).card : ℝ) / (relevant.card : ℝ)

/-- Definitional equation for `fitProbability`. -/
theorem fitProbability_def {Ω : Type*} [DecidableEq Ω] :
    fitProbability (Ω := Ω) =
      fun right relevant ↦ ((right ∩ relevant).card : ℝ) / (relevant.card : ℝ) := by
  rfl

/-- Evaluation of `fitProbability`. -/
@[simp]
theorem fitProbability_apply {Ω : Type*} [DecidableEq Ω] (right relevant : Finset Ω) :
    fitProbability right relevant = ((right ∩ relevant).card : ℝ) / (relevant.card : ℝ) := by
  rfl

/-- The finite-comparison fit probability is nonnegative. -/
theorem fitProbability_nonneg {Ω : Type*} [DecidableEq Ω] (right relevant : Finset Ω) :
    0 ≤ fitProbability right relevant := by
  rw [fitProbability_apply]
  positivity

/-- The finite-comparison fit probability is at most `1`. -/
theorem fitProbability_le_one {Ω : Type*} [DecidableEq Ω] (right relevant : Finset Ω) :
    fitProbability right relevant ≤ 1 := by
  rw [fitProbability_apply]
  rcases Nat.eq_zero_or_pos relevant.card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- The posterior odds on a finite comparison universe equal the ratio of right relevant
comparisons to wrong relevant comparisons. -/
theorem odds_fitProbability_eq_card_div {Ω : Type*} [DecidableEq Ω]
    (right relevant : Finset Ω) (hwrong : 0 < (relevant \ right).card) :
    odds (fitProbability right relevant) =
      ((right ∩ relevant).card : ℝ) / ((relevant \ right).card : ℝ) := by
  have hpart : (right ∩ relevant).card + (relevant \ right).card = relevant.card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff relevant right
  have hpartR : ((right ∩ relevant).card : ℝ) + ((relevant \ right).card : ℝ) =
      (relevant.card : ℝ) := by
    exact_mod_cast hpart
  have hrel_pos : (0 : ℝ) < (relevant.card : ℝ) := by
    have : 0 < relevant.card := lt_of_lt_of_le hwrong (Finset.card_le_card Finset.sdiff_subset)
    exact_mod_cast this
  have hwrong_pos : (0 : ℝ) < ((relevant \ right).card : ℝ) := by
    exact_mod_cast hwrong
  rw [odds_apply, fitProbability_apply]
  have hsub : 1 - ((right ∩ relevant).card : ℝ) / (relevant.card : ℝ) =
      ((relevant \ right).card : ℝ) / (relevant.card : ℝ) := by
    field_simp [hrel_pos.ne']
    linarith
  rw [hsub]
  field_simp [hrel_pos.ne', hwrong_pos.ne']

/-- Bayes' rule in odds form on a finite comparison universe: the posterior odds equal the prior
odds of a right comparison multiplied by the likelihood ratio of relevant right comparisons to
relevant wrong comparisons. -/
theorem odds_fitProbability_bayes {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (right relevant : Finset Ω) (hright : 0 < right.card)
    (hwrong : 0 < (relevant \ right).card) :
    odds (fitProbability right relevant) =
      odds ((right.card : ℝ) / (Fintype.card Ω : ℝ)) *
        ((((right ∩ relevant).card : ℝ) / (right.card : ℝ)) /
          (((relevant \ right).card : ℝ) / ((Finset.univ \ right).card : ℝ))) := by
  have hcompl_sub : relevant \ right ⊆ Finset.univ \ right :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ relevant) (Finset.Subset.refl right)
  have hcompl_pos_nat : 0 < (Finset.univ \ right).card :=
    lt_of_lt_of_le hwrong (Finset.card_le_card hcompl_sub)
  have hpart_univ : right.card + (Finset.univ \ right).card = Fintype.card Ω := by
    simpa [Finset.inter_univ] using Finset.card_inter_add_card_sdiff Finset.univ right
  have hpart_univR : (right.card : ℝ) + ((Finset.univ \ right).card : ℝ) =
      (Fintype.card Ω : ℝ) := by
    exact_mod_cast hpart_univ
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by omega
    exact_mod_cast this
  have hright_pos : (0 : ℝ) < (right.card : ℝ) := by exact_mod_cast hright
  have hwrong_pos : (0 : ℝ) < ((relevant \ right).card : ℝ) := by exact_mod_cast hwrong
  have hcompl_pos : (0 : ℝ) < ((Finset.univ \ right).card : ℝ) := by
    exact_mod_cast hcompl_pos_nat
  rw [odds_fitProbability_eq_card_div right relevant hwrong, odds_apply]
  have hprior_sub : 1 - (right.card : ℝ) / (Fintype.card Ω : ℝ) =
      ((Finset.univ \ right).card : ℝ) / (Fintype.card Ω : ℝ) := by
    field_simp [hcard_pos.ne']
    linarith
  rw [hprior_sub]
  field_simp [hcard_pos.ne', hright_pos.ne', hwrong_pos.ne', hcompl_pos.ne']

/-- Measure-theoretic Bayes' rule in odds form: for a probability measure `P` and events `R`
(right comparisons, measurable) and `E` (relevant comparisons), the posterior odds of `R` given `E`
equal the prior odds of `R` times the likelihood ratio `P(E | R) / P(E | Rᶜ)`. -/
theorem odds_condProb_bayes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {R E : Set Ω} (hR : MeasurableSet R)
    (hR_pos : 0 < P.real R) (hRc_pos : 0 < P.real Rᶜ) (hRcE_pos : 0 < P.real (Rᶜ ∩ E)) :
    odds (P.real (R ∩ E) / P.real E) =
      odds (P.real R) *
        ((P.real (R ∩ E) / P.real R) / (P.real (Rᶜ ∩ E) / P.real Rᶜ)) := by
  have hE_split : P.real (R ∩ E) + P.real (Rᶜ ∩ E) = P.real E := by
    have h1 : P.real (E ∩ R) + P.real (E \ R) = P.real E := by
      have h := measure_inter_add_sdiff E hR (μ := P)
      have hfin1 : P (E ∩ R) ≠ ⊤ := measure_ne_top P _
      have hfin2 : P (E \ R) ≠ ⊤ := measure_ne_top P _
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hfin1 hfin2, h]
    simpa [Set.inter_comm, Set.sdiff_eq] using h1
  have hR_compl : P.real R + P.real Rᶜ = 1 := by
    have h1 := probReal_compl_eq_one_sub (μ := P) hR
    linarith
  have hE_pos : 0 < P.real E := by
    have hnn : 0 ≤ P.real (R ∩ E) := measureReal_nonneg
    linarith
  rw [odds_apply, odds_apply]
  have hsubE : 1 - P.real (R ∩ E) / P.real E = P.real (Rᶜ ∩ E) / P.real E := by
    field_simp [hE_pos.ne']
    linarith
  have hsubR : 1 - P.real R = P.real Rᶜ := by linarith
  rw [hsubE, hsubR]
  field_simp [hE_pos.ne', hR_pos.ne', hRc_pos.ne', hRcE_pos.ne']

/-! ## Repetition Figures and Hatted Wrong-Comparison Ratios -/

/-- The repetition figure of two aligned message segments `x, y : Fin L → α`, recording `true` at
positions where `x i = y i` and `false` otherwise. -/
def repFigure {L : ℕ} {α : Type*} [DecidableEq α] (x y : Fin L → α) : Fin L → Bool :=
  fun i ↦ decide (x i = y i)

/-- Definitional equation for `repFigure`. -/
theorem repFigure_def {L : ℕ} {α : Type*} [DecidableEq α] :
    repFigure (L := L) (α := α) = fun x y i ↦ decide (x i = y i) := by
  rfl

/-- Coordinatewise evaluation of `repFigure`. -/
@[simp]
theorem repFigure_apply {L : ℕ} {α : Type*} [DecidableEq α] (x y : Fin L → α) (i : Fin L) :
    repFigure x y i = decide (x i = y i) := by
  rfl

/-- Symmetry of repetition figures under swapping the two compared messages. -/
theorem repFigure_symm {L : ℕ} {α : Type*} [DecidableEq α] (x y : Fin L → α) :
    repFigure x y = repFigure y x := by
  funext i
  simp [eq_comm]

/-- The number of repeating positions (`true` entries) in a repetition figure `w : Fin L → Bool`. -/
def repeatCount {L : ℕ} (w : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = true).card

/-- Definitional equation for `repeatCount`. -/
theorem repeatCount_def {L : ℕ} :
    repeatCount (L := L) = fun w ↦ (Finset.univ.filter fun i ↦ w i = true).card := by
  rfl

/-- Evaluation of `repeatCount`. -/
@[simp]
theorem repeatCount_apply {L : ℕ} (w : Fin L → Bool) :
    repeatCount w = (Finset.univ.filter fun i ↦ w i = true).card := by
  rfl

/-- The repeat count of a figure of length `L` never exceeds `L`. -/
theorem repeatCount_le {L : ℕ} (w : Fin L → Bool) : repeatCount w ≤ L := by
  rw [repeatCount_apply]
  calc
    (Finset.univ.filter fun i ↦ w i = true).card ≤ (Finset.univ : Finset (Fin L)).card :=
      Finset.card_filter_le _ _
    _ = L := by simp

/-- The finite set of all pairs `(x, y)` of length-`L` messages over `α` whose repetition figure
equals `w`. -/
def matchingPairs {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : Fin L → Bool) :
    Finset ((Fin L → α) × (Fin L → α)) :=
  Finset.univ.filter fun p ↦ repFigure p.1 p.2 = w

/-- Definitional equation for `matchingPairs`. -/
theorem matchingPairs_def {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α] :
    matchingPairs (L := L) (α := α) =
      fun w ↦ Finset.univ.filter fun p ↦ repFigure p.1 p.2 = w := by
  rfl

/-- Membership characterization for `matchingPairs`. -/
@[simp]
theorem mem_matchingPairs {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {w : Fin L → Bool} {p : (Fin L → α) × (Fin L → α)} :
    p ∈ matchingPairs w ↔ repFigure p.1 p.2 = w := by
  simp [matchingPairs]

private def pairSlice (α : Type*) [Fintype α] [DecidableEq α] (b : Bool) : Finset (α × α) :=
  Finset.univ.filter fun q ↦ decide (q.1 = q.2) = b

private theorem card_pairSlice_true (α : Type*) [Fintype α] [DecidableEq α] :
    (pairSlice α true).card = Fintype.card α := by
  refine Finset.card_bij (fun q _ ↦ q.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro q₁ h₁ q₂ h₂ hEq
    simp only [pairSlice, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h₁ h₂
    exact Prod.ext hEq (h₁.symm.trans (hEq.trans h₂))
  · intro a _
    refine ⟨(a, a), ?_, rfl⟩
    simp [pairSlice]

private theorem card_pairSlice_false (α : Type*) [Fintype α] [DecidableEq α] :
    (pairSlice α false).card = Fintype.card α * (Fintype.card α - 1) := by
  have hsum : (pairSlice α true).card + (pairSlice α false).card = Fintype.card (α × α) := by
    have hdisj : Disjoint (pairSlice α true) (pairSlice α false) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [pairSlice, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : pairSlice α true ∪ pairSlice α false = Finset.univ := by
      ext q
      simp only [pairSlice, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases h : decide (q.1 = q.2) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [card_pairSlice_true, Fintype.card_prod] at hsum
  have hmul : Fintype.card α * (Fintype.card α - 1) + Fintype.card α =
      Fintype.card α * Fintype.card α := by
    cases h : Fintype.card α with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Exact count of pairs `(x, y)` of length-`L` messages over a finite alphabet `α` having
repetition figure `w`: there are `|α|^L * (|α| - 1)^(L - repeatCount w)` such pairs. -/
theorem card_matchingPairs {L : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (w : Fin L → Bool) :
    (matchingPairs (α := α) w).card =
      (Fintype.card α) ^ L * (Fintype.card α - 1) ^ (L - repeatCount w) := by
  have hcard_eq : (matchingPairs (α := α) w).card =
      (Fintype.piFinset fun i : Fin L ↦ pairSlice α (w i)).card := by
    refine Finset.card_bij (fun p _ i ↦ (p.1 i, p.2 i)) ?_ ?_ ?_
    · intro p hp
      rw [mem_matchingPairs] at hp
      rw [Fintype.mem_piFinset]
      intro i
      simp only [pairSlice, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [repFigure_apply] using congrFun hp i
    · intro p₁ _ p₂ _ hEq
      ext i
      · exact congrArg Prod.fst (congrFun hEq i)
      · exact congrArg Prod.snd (congrFun hEq i)
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨(fun i ↦ (f i).1, fun i ↦ (f i).2), ?_, rfl⟩
      rw [mem_matchingPairs]
      funext i
      have hi := hf i
      simp only [pairSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
  rw [hcard_eq, Fintype.card_piFinset]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin L ↦ w i = true)]
  have hprod_true :
      (∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ w i = true), (pairSlice α (w i)).card) =
        (Fintype.card α) ^ repeatCount w := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ w i = true), (pairSlice α (w i)).card)
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin L ↦ w i = true), Fintype.card α := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hi, card_pairSlice_true]
      _ = (Fintype.card α) ^ repeatCount w := by
            rw [Finset.prod_const, repeatCount_apply]
  have hcard_false :
      (Finset.univ.filter fun i : Fin L ↦ ¬ w i = true).card = L - repeatCount w := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun i ↦ w i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    rw [repeatCount_apply]
    omega
  have hprod_false :
      (∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ ¬ w i = true), (pairSlice α (w i)).card) =
        (Fintype.card α * (Fintype.card α - 1)) ^ (L - repeatCount w) := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : Fin L ↦ ¬ w i = true), (pairSlice α (w i)).card)
          = ∏ _i ∈ Finset.univ.filter (fun i : Fin L ↦ ¬ w i = true),
              (Fintype.card α * (Fintype.card α - 1)) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hi
            rw [hi, card_pairSlice_false]
      _ = (Fintype.card α * (Fintype.card α - 1)) ^ (L - repeatCount w) := by
            rw [Finset.prod_const, hcard_false]
  rw [hprod_true, hprod_false, mul_pow, ← mul_assoc, ← pow_add,
    Nat.add_sub_of_le (repeatCount_le w)]

/-- For any finite nonempty alphabet `α`, the proportion of all message pairs of length `L`
producing repetition figure `w` equals `(1 / |α|)^(repeatCount w) * ((|α| - 1) / |α|)^(L - R)`. -/
theorem hatted_wrong_ratio_general {L : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] (w : Fin L → Bool) :
    ((matchingPairs (α := α) w).card : ℝ) /
      (Fintype.card ((Fin L → α) × (Fin L → α)) : ℝ) =
    (1 / (Fintype.card α : ℝ)) ^ (repeatCount w) *
      (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) ^ (L - repeatCount w) := by
  rw [card_matchingPairs]
  have hM_pos : 1 ≤ Fintype.card α := Fintype.card_pos (α := α)
  have hM_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by omega : Fintype.card α ≠ 0)).ne'
  have htot : (Fintype.card ((Fin L → α) × (Fin L → α)) : ℝ) =
      (Fintype.card α : ℝ) ^ L * (Fintype.card α : ℝ) ^ L := by
    rw [Fintype.card_prod, Fintype.card_pi_const]
    push_cast
    rfl
  rw [htot]
  push_cast [Nat.cast_sub hM_pos]
  rw [div_pow, div_pow, one_pow]
  have hpow : (Fintype.card α : ℝ) ^ (repeatCount w) *
      (Fintype.card α : ℝ) ^ (L - repeatCount w) = (Fintype.card α : ℝ) ^ L := by
    rw [← pow_add, Nat.add_sub_of_le (repeatCount_le w)]
  have hpowL_ne : (Fintype.card α : ℝ) ^ L ≠ 0 := pow_ne_zero L hM_ne
  have hpowR_ne : (Fintype.card α : ℝ) ^ repeatCount w ≠ 0 := pow_ne_zero _ hM_ne
  have hpowLR_ne : (Fintype.card α : ℝ) ^ (L - repeatCount w) ≠ 0 := pow_ne_zero _ hM_ne
  field_simp [hpowL_ne, hpowR_ne, hpowLR_ne]
  rw [mul_assoc, hpow, mul_comm]

/-- Exact repaired wrong-comparison ratio for the 26-letter alphabet `Fin 26`: the proportion of
pairs of length-`L` messages over `Fin 26` producing repetition figure `w` equals
`(1 / 26)^(repeatCount w) * (25 / 26)^(L - repeatCount w)`. -/
theorem hatted_wrong_ratio_eq {L : ℕ} (w : Fin L → Bool) :
    ((matchingPairs (α := Fin 26) w).card : ℝ) /
      (Fintype.card ((Fin L → Fin 26) × (Fin L → Fin 26)) : ℝ) =
    (1 / 26 : ℝ) ^ (repeatCount w) * (25 / 26 : ℝ) ^ (L - repeatCount w) := by
  rw [hatted_wrong_ratio_general (α := Fin 26) w, Fintype.card_fin]
  norm_num

/-- The finite set of key pairs `(k₁, k₂)` over an additive alphabet `α` for which
additively enciphering fixed plaintexts `p₁, p₂` yields repetition figure `w`. -/
def encipherMatchingKeys {L : ℕ} {α : Type*} [Add α] [Fintype α] [DecidableEq α]
    (p₁ p₂ : Fin L → α) (w : Fin L → Bool) :
    Finset ((Fin L → α) × (Fin L → α)) :=
  Finset.univ.filter fun k ↦ repFigure (fun i ↦ p₁ i + k.1 i) (fun i ↦ p₂ i + k.2 i) = w

/-- Definitional equation for `encipherMatchingKeys`. -/
theorem encipherMatchingKeys_def {L : ℕ} {α : Type*} [Add α] [Fintype α] [DecidableEq α] :
    encipherMatchingKeys (L := L) (α := α) =
      fun p₁ p₂ w ↦
        Finset.univ.filter fun k ↦
          repFigure (fun i ↦ p₁ i + k.1 i) (fun i ↦ p₂ i + k.2 i) = w := by
  rfl

/-- Membership characterization for `encipherMatchingKeys`. -/
@[simp]
theorem mem_encipherMatchingKeys {L : ℕ} {α : Type*} [Add α] [Fintype α] [DecidableEq α]
    {p₁ p₂ : Fin L → α} {w : Fin L → Bool} {k : (Fin L → α) × (Fin L → α)} :
    k ∈ encipherMatchingKeys p₁ p₂ w ↔
      repFigure (fun i ↦ p₁ i + k.1 i) (fun i ↦ p₂ i + k.2 i) = w := by
  simp [encipherMatchingKeys]

/-- Uniform additive key encipherment preserves the exact count of pairs producing any repetition
figure `w`, independently of the fixed plaintexts `p₁` and `p₂`. -/
theorem card_encipherMatchingKeys {L : ℕ} {α : Type*} [AddGroup α] [Fintype α] [DecidableEq α]
    (p₁ p₂ : Fin L → α) (w : Fin L → Bool) :
    (encipherMatchingKeys p₁ p₂ w).card = (matchingPairs (α := α) w).card := by
  refine Finset.card_bij (fun k _ ↦ (fun i ↦ p₁ i + k.1 i, fun i ↦ p₂ i + k.2 i)) ?_ ?_ ?_
  · intro k hk
    rw [mem_encipherMatchingKeys] at hk
    rw [mem_matchingPairs]
    exact hk
  · intro k₁ _ k₂ _ hEq
    ext i
    · exact add_left_cancel (congrFun (congrArg Prod.fst hEq) i)
    · exact add_left_cancel (congrFun (congrArg Prod.snd hEq) i)
  · intro q hq
    rw [mem_matchingPairs] at hq
    refine ⟨(fun i ↦ -p₁ i + q.1 i, fun i ↦ -p₂ i + q.2 i), ?_, ?_⟩
    · rw [mem_encipherMatchingKeys]
      simpa [add_neg_cancel_left] using hq
    · ext i <;> simp [add_neg_cancel_left]

/-- Uniform-key encipherment invariance over any finite additive group alphabet `α`: the proportion
of key pairs `(k₁, k₂)` yielding repetition figure `w` equals
`(1 / |α|)^(repeatCount w) * ((|α| - 1) / |α|)^(L - repeatCount w)` for any plaintexts `p₁, p₂`. -/
theorem hatted_encipher_wrong_ratio_general {L : ℕ} {α : Type*} [AddGroup α] [Fintype α]
    [DecidableEq α] (p₁ p₂ : Fin L → α) (w : Fin L → Bool) :
    ((encipherMatchingKeys p₁ p₂ w).card : ℝ) /
      (Fintype.card ((Fin L → α) × (Fin L → α)) : ℝ) =
    (1 / (Fintype.card α : ℝ)) ^ (repeatCount w) *
      (((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) ^ (L - repeatCount w) := by
  rw [card_encipherMatchingKeys]
  exact hatted_wrong_ratio_general (α := α) w

/-- Uniform-key encipherment invariance on `ZMod 26`: for any fixed plaintexts
`p₁, p₂ : Fin L → ZMod 26`, enciphering with independent uniform additive keys
`k₁, k₂ : Fin L → ZMod 26` produces repetition figure `w` with exact proportion
`(1 / 26)^(repeatCount w) * (25 / 26)^(L - repeatCount w)`. -/
theorem hatted_encipher_wrong_ratio_zmod26 {L : ℕ} (p₁ p₂ : Fin L → ZMod 26)
    (w : Fin L → Bool) :
    ((encipherMatchingKeys p₁ p₂ w).card : ℝ) /
      (Fintype.card ((Fin L → ZMod 26) × (Fin L → ZMod 26)) : ℝ) =
    (1 / 26 : ℝ) ^ (repeatCount w) * (25 / 26 : ℝ) ^ (L - repeatCount w) := by
  rw [hatted_encipher_wrong_ratio_general (α := ZMod 26) p₁ p₂ w, ZMod.card]
  norm_num

/-! ## Counterexamples to the Printed Wrong-Comparison Formula -/

/-- The formula literally printed in `arXiv:1505.04715v2` for the wrong-comparison ratio,
`(L / 26)^R * (25 / 26!)^(L - R)`, containing two typesetting errors relative to the true
expression `(1 / 26)^R * (25 / 26)^(L - R)`. -/
noncomputable def printedWrongRatio (L R : ℕ) : ℝ :=
  ((L : ℝ) / 26) ^ R * (25 / (Nat.factorial 26 : ℝ)) ^ (L - R)

/-- Definitional equation for `printedWrongRatio`. -/
theorem printedWrongRatio_def :
    printedWrongRatio =
      fun (L R : ℕ) ↦ ((L : ℝ) / 26) ^ R * (25 / (Nat.factorial 26 : ℝ)) ^ (L - R) := by
  rfl

/-- Evaluation of `printedWrongRatio`. -/
@[simp]
theorem printedWrongRatio_apply (L R : ℕ) :
    printedWrongRatio L R = ((L : ℝ) / 26) ^ R * (25 / (Nat.factorial 26 : ℝ)) ^ (L - R) := by
  rfl

private theorem fiftyTwo_lt_factorial26 : (52 : ℝ) < (Nat.factorial 26 : ℝ) := by
  have h5 : Nat.factorial 5 ≤ Nat.factorial 26 := Nat.factorial_le (by omega)
  have h5_val : Nat.factorial 5 = 120 := by decide
  have h52 : 52 < Nat.factorial 26 := by omega
  exact_mod_cast h52

/-- Counterexample refuting the printed wrong-comparison formula at overlap `L = 2` with
repetition figure `![true, false]` (`R = 1`): the true proportion is `25 / 676`, whereas the
printed expression evaluates to `(2 / 26) * (25 / 26!) ≠ 25 / 676`. -/
theorem hatted_wrong_ratio_printed_counterexample :
    repeatCount (![true, false] : Fin 2 → Bool) = 1 ∧
      ((matchingPairs (α := Fin 26) (![true, false] : Fin 2 → Bool)).card : ℝ) /
        (Fintype.card ((Fin 2 → Fin 26) × (Fin 2 → Fin 26)) : ℝ) = 25 / 676 ∧
      printedWrongRatio 2 (repeatCount (![true, false] : Fin 2 → Bool)) ≠
        ((matchingPairs (α := Fin 26) (![true, false] : Fin 2 → Bool)).card : ℝ) /
          (Fintype.card ((Fin 2 → Fin 26) × (Fin 2 → Fin 26)) : ℝ) := by
  have hrc : repeatCount (![true, false] : Fin 2 → Bool) = 1 := by decide
  have htrue :
      ((matchingPairs (α := Fin 26) (![true, false] : Fin 2 → Bool)).card : ℝ) /
        (Fintype.card ((Fin 2 → Fin 26) × (Fin 2 → Fin 26)) : ℝ) = 25 / 676 := by
    rw [hatted_wrong_ratio_eq, hrc]
    norm_num
  refine ⟨hrc, htrue, ?_⟩
  rw [hrc, htrue, printedWrongRatio_apply]
  have hfac : (52 : ℝ) < (Nat.factorial 26 : ℝ) := fiftyTwo_lt_factorial26
  have hfac_pos : (0 : ℝ) < (Nat.factorial 26 : ℝ) := by linarith
  intro hEq
  have hEq' : (2 : ℝ) / 26 * (25 / (Nat.factorial 26 : ℝ)) = 25 / 676 := by
    simpa using hEq
  have hmul : (2 : ℝ) * 25 * 676 = 25 * (26 * (Nat.factorial 26 : ℝ)) := by
    field_simp [hfac_pos.ne'] at hEq'
    linarith
  linarith

/-- Counterexample isolating the `L` vs `1` typesetting error at overlap `L = 2`,
`w = ![true, true]` (`R = 2`): the `(25 / 26!)^0` factor equals `1`, yet the printed formula gives
`(2 / 26)^2 = 4 / 676` while the true proportion is `(1 / 26)^2 = 1 / 676`. -/
theorem hatted_wrong_ratio_printed_counterexample_L_mismatch :
    repeatCount (![true, true] : Fin 2 → Bool) = 2 ∧
      ((matchingPairs (α := Fin 26) (![true, true] : Fin 2 → Bool)).card : ℝ) /
        (Fintype.card ((Fin 2 → Fin 26) × (Fin 2 → Fin 26)) : ℝ) = 1 / 676 ∧
      printedWrongRatio 2 (repeatCount (![true, true] : Fin 2 → Bool)) ≠
        ((matchingPairs (α := Fin 26) (![true, true] : Fin 2 → Bool)).card : ℝ) /
          (Fintype.card ((Fin 2 → Fin 26) × (Fin 2 → Fin 26)) : ℝ) := by
  have hrc : repeatCount (![true, true] : Fin 2 → Bool) = 2 := by decide
  have htrue :
      ((matchingPairs (α := Fin 26) (![true, true] : Fin 2 → Bool)).card : ℝ) /
        (Fintype.card ((Fin 2 → Fin 26) × (Fin 2 → Fin 26)) : ℝ) = 1 / 676 := by
    rw [hatted_wrong_ratio_eq, hrc]
    norm_num
  refine ⟨hrc, htrue, ?_⟩
  rw [hrc, htrue, printedWrongRatio_apply]
  norm_num

/-- Counterexample isolating the `26!` vs `26` typesetting error at overlap `L = 1`,
`w = ![false]` (`R = 0`): the `(L / 26)^0` factor equals `1`, yet the printed formula gives
`25 / 26!` while the true proportion is `25 / 26`. -/
theorem hatted_wrong_ratio_printed_counterexample_factorial_mismatch :
    repeatCount (![false] : Fin 1 → Bool) = 0 ∧
      ((matchingPairs (α := Fin 26) (![false] : Fin 1 → Bool)).card : ℝ) /
        (Fintype.card ((Fin 1 → Fin 26) × (Fin 1 → Fin 26)) : ℝ) = 25 / 26 ∧
      printedWrongRatio 1 (repeatCount (![false] : Fin 1 → Bool)) ≠
        ((matchingPairs (α := Fin 26) (![false] : Fin 1 → Bool)).card : ℝ) /
          (Fintype.card ((Fin 1 → Fin 26) × (Fin 1 → Fin 26)) : ℝ) := by
  have hrc : repeatCount (![false] : Fin 1 → Bool) = 0 := by decide
  have htrue :
      ((matchingPairs (α := Fin 26) (![false] : Fin 1 → Bool)).card : ℝ) /
        (Fintype.card ((Fin 1 → Fin 26) × (Fin 1 → Fin 26)) : ℝ) = 25 / 26 := by
    rw [hatted_wrong_ratio_eq, hrc]
    norm_num
  refine ⟨hrc, htrue, ?_⟩
  rw [hrc, htrue, printedWrongRatio_apply]
  have hfac : (52 : ℝ) < (Nat.factorial 26 : ℝ) := fiftyTwo_lt_factorial26
  have hfac_pos : (0 : ℝ) < (Nat.factorial 26 : ℝ) := by linarith
  intro hEq
  have hEq' : (25 : ℝ) / (Nat.factorial 26 : ℝ) = 25 / 26 := by
    simpa using hEq
  have hmul : (25 : ℝ) * 26 = 25 * (Nat.factorial 26 : ℝ) := by
    field_simp [hfac_pos.ne'] at hEq'
    linarith
  linarith

end Papers.arxiv_1505_04715

end
