module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Turing (typeset by Ian Taylor),
   "Paper On Statistics Of Repetitions", arXiv:1505.04715 (v2),
   https://arxiv.org/abs/1505.04715. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Renewal.DiscreteKernel
public import TauCeti.Probability.Renewal.Measure
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
import TauCeti.Probability.Renewal.Countdown.Mass
import TauCeti.Probability.Renewal.Countdown.Convergence
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Urn Model and Renewal Theory for Repetition Figures

This module formalizes Alan Turing's urn model for repetition figures and its discrete renewal
analysis under standard Lean axioms:

1. **Cards, repetition figures, and card-count identities**: encoding an `r`-gramme card as
   `X^r O` (`r` copies of `true` followed by `false`), draw-count and no-repeat card-count
   identities, and unique decomposition of repetition figures into card sequences.
2. **Greedy comparison extraction**: constructing fixed-length comparison figures from a stream
   of urn draws by discarding overshoots, verified on Turing's overlap-12 example.
3. **Urn distributions and Turing's Renewal Limit Theorem**: associating a proper discrete
   renewal kernel to any urn distribution `α` with finite mean card length `1 + ∑' r, r * α r`,
   deriving the acceptance-probability renewal recurrence, and proving convergence of the
   non-overshooting acceptance probability to `1 / (1 + ∑' r, r * α r)`.
4. **Hatted urn specialization**: verifying the geometric distribution `α_r = 25 / 26^(r + 1)`
   with no-repeat probability `25 / 26`, mean card length `26 / 25`, and exact acceptance
   probability `25 / 26` for every positive target length.
-/

public section

namespace Papers.arxiv_1505_04715

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

/-! ### Urn cards, repetition figures, and card-count identities -/

/-- The Boolean repetition word `X^r O` associated to a card with repeat run length `r`:
`r` repeating positions (`true`) followed by a terminating non-repeat (`false`). -/
def cardWord (r : ℕ) : List Bool :=
  List.replicate r true ++ [false]

/-- Definitional equation for `cardWord`. -/
theorem cardWord_def : cardWord = fun r ↦ List.replicate r true ++ [false] := by
  rfl

/-- Evaluation of `cardWord` at run length `r`. -/
@[simp]
theorem cardWord_apply (r : ℕ) : cardWord r = List.replicate r true ++ [false] := by
  rfl

/-- The repetition figure produced by concatenating the card words of a sequence of draws. -/
def drawFigure (cards : List ℕ) : List Bool :=
  cards.flatMap cardWord

/-- Definitional equation for `drawFigure`. -/
theorem drawFigure_def : drawFigure = fun cards ↦ cards.flatMap cardWord := by
  rfl

/-- Evaluation of `drawFigure` on a card sequence. -/
@[simp]
theorem drawFigure_apply (cards : List ℕ) : drawFigure cards = cards.flatMap cardWord := by
  rfl

/-- The total number of repeated letters in a sequence of drawn cards. -/
def figureRepeats (cards : List ℕ) : ℕ :=
  cards.sum

/-- Definitional equation for `figureRepeats`. -/
theorem figureRepeats_def : figureRepeats = List.sum := by
  rfl

/-- Evaluation of `figureRepeats` on a card sequence. -/
@[simp]
theorem figureRepeats_apply (cards : List ℕ) : figureRepeats cards = cards.sum := by
  rfl

/-- Each card with repeat run length `r` contributes `r + 1` positions to the figure. -/
theorem cardWord_length (r : ℕ) : (cardWord r).length = r + 1 := by
  simp [cardWord]

/-- The total length of a drawn figure equals the sum of repeat runs plus the number of draws. -/
theorem drawFigure_length (cards : List ℕ) :
    (drawFigure cards).length = cards.sum + cards.length := by
  induction cards with
  | nil => simp
  | cons c cs ih =>
    simp only [drawFigure_apply, List.flatMap_cons, List.length_append, List.sum_cons,
      List.length_cons] at ih ⊢
    rw [cardWord_length, ih]
    omega

/-- The number of repeated letters (`true`) in a drawn figure equals `cards.sum`. -/
theorem drawFigure_count_true (cards : List ℕ) :
    (drawFigure cards).count true = cards.sum := by
  induction cards with
  | nil => simp
  | cons c cs ih =>
    simp only [drawFigure_apply, List.flatMap_cons, List.count_append, List.sum_cons] at ih ⊢
    rw [cardWord_apply, List.count_append, List.count_replicate_self, ih]
    simp

/-- The number of non-repeating letters (`false`) in a drawn figure equals `cards.length`. -/
theorem drawFigure_count_false (cards : List ℕ) :
    (drawFigure cards).count false = cards.length := by
  induction cards with
  | nil => simp
  | cons c cs ih =>
    simp only [drawFigure_apply, List.flatMap_cons, List.count_append, List.length_cons] at ih ⊢
    rw [cardWord_apply, List.count_append, ih]
    simp [List.count_replicate]
    omega

/-- Draw count identity: producing a figure of length `L + 1` requires `L + 1 - cards.sum`
draws. -/
theorem draw_count_eq {cards : List ℕ} {L : ℕ} (h : (drawFigure cards).length = L + 1) :
    cards.length = L + 1 - cards.sum := by
  have hlen := drawFigure_length cards
  omega

/-- A figure of length `L + 1` has at most `L` repeated letters, because its last card
contributes at least one non-repeat. -/
theorem figureRepeats_le {cards : List ℕ} {L : ℕ} (h : (drawFigure cards).length = L + 1) :
    cards.sum ≤ L := by
  have hlen := drawFigure_length cards
  cases cards with
  | nil => simp at h
  | cons c cs =>
    simp only [List.length_cons] at hlen
    omega

/-- Multiplicity map of positive-length (`r ≥ 1`) `r`-gramme cards in a sequence of draws,
assigning `0` to `r = 0` (no-repeat cards). -/
noncomputable def cardCounts (cards : List ℕ) : ℕ →₀ ℕ :=
  (cards.map (fun c ↦ if c = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single c 1)).sum

/-- Definitional equation for `cardCounts`. -/
theorem cardCounts_def :
    cardCounts = fun cards ↦
      (cards.map (fun c ↦ if c = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single c 1)).sum := by
  rfl

/-- Evaluation of `cardCounts` at any run length `r`. -/
theorem cardCounts_apply (cards : List ℕ) (r : ℕ) :
    cardCounts cards r = if r = 0 then 0 else cards.count r := by
  induction cards with
  | nil =>
    simp [cardCounts]
  | cons c cs ih =>
    simp only [cardCounts, List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply] at ih ⊢
    rw [ih]
    by_cases hc : c = 0
    · subst hc
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr, Ne.symm hr]
    · by_cases hr : r = 0
      · subst hr
        simp [hc]
      · simp only [hc, ↓reduceIte, hr, Finsupp.single_apply, List.count_cons, beq_iff_eq]
        by_cases hcr : c = r
        · subst hcr
          simp [Nat.add_comm]
        · simp [hcr]

/-- No-repeat cards (`r = 0`) have zero entry in `cardCounts`. -/
@[simp]
theorem cardCounts_zero (cards : List ℕ) : cardCounts cards 0 = 0 := by
  simp [cardCounts_apply]

/-- For every positive run length `r + 1`, `cardCounts` records `cards.count (r + 1)`. -/
@[simp]
theorem cardCounts_succ (cards : List ℕ) (r : ℕ) :
    cardCounts cards (r + 1) = cards.count (r + 1) := by
  simp [cardCounts_apply]

private theorem sum_mul_cardCounts_general (cards : List ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ (cardCounts cards).support, g r * cardCounts cards r =
      (cards.map (fun c ↦ if c = 0 then 0 else g c)).sum := by
  have hsum : ∀ f : ℕ →₀ ℕ,
      ∑ r ∈ f.support, g r * f r = f.sum (fun r k ↦ g r * k) := fun _ ↦ rfl
  rw [hsum]
  induction cards with
  | nil =>
    simp [cardCounts]
  | cons c cs ih =>
    simp only [cardCounts, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), ih]
    by_cases hc : c = 0
    · simp [hc]
    · simp [hc, Finsupp.sum_single_index]

/-- The total number of repeated letters equals `∑ r, r * k_r` over positive `r`-grammes. -/
theorem sum_mul_cardCounts (cards : List ℕ) :
    cards.sum = ∑ r ∈ (cardCounts cards).support, r * cardCounts cards r := by
  rw [sum_mul_cardCounts_general]
  have hmap : cards.map (fun c ↦ if c = 0 then 0 else c) = cards := by
    induction cards with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, ih]
      by_cases hc : c = 0 <;> simp [hc]
  rw [hmap]

private theorem count_zero_add_sum_succ_mul_cardCounts (cards : List ℕ) :
    cards.count 0 + ∑ r ∈ (cardCounts cards).support, (r + 1) * cardCounts cards r =
      (drawFigure cards).length := by
  rw [sum_mul_cardCounts_general, drawFigure_length]
  induction cards with
  | nil => simp
  | cons c cs ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, List.length_cons, beq_iff_eq]
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte]
      omega
    · simp only [hc, ↓reduceIte]
      omega

/-- The positions occupied by positive-length `r`-gramme cards cannot exceed the figure length. -/
theorem sum_succ_mul_cardCounts_le {cards : List ℕ} {L : ℕ}
    (h : (drawFigure cards).length = L + 1) :
    ∑ r ∈ (cardCounts cards).support, (r + 1) * cardCounts cards r ≤ L + 1 := by
  have htot := count_zero_add_sum_succ_mul_cardCounts cards
  omega

/-- No-repeat card count identity: in a figure of length `L + 1` with `k_r` occurrences of each
`r`-gramme (`r ≥ 1`), the number of no-repeat cards is `L + 1 - ∑ (r + 1) * k_r`. -/
theorem count_zero_eq_sub_sum_cardCounts {cards : List ℕ} {L : ℕ}
    (h : (drawFigure cards).length = L + 1) :
    cards.count 0 = L + 1 - ∑ r ∈ (cardCounts cards).support, (r + 1) * cardCounts cards r := by
  have htot := count_zero_add_sum_succ_mul_cardCounts cards
  omega

private def encodeFigureAux (run : ℕ) : List Bool → List ℕ
  | [] => [run]
  | true :: bs => encodeFigureAux (run + 1) bs
  | false :: bs => run :: encodeFigureAux 0 bs

private theorem drawFigure_encodeFigureAux (run : ℕ) (w : List Bool) :
    drawFigure (encodeFigureAux run w) = List.replicate run true ++ w ++ [false] := by
  induction w generalizing run with
  | nil =>
    simp [encodeFigureAux]
  | cons b bs ih =>
    cases b with
    | false =>
      rw [encodeFigureAux, drawFigure_apply, List.flatMap_cons, cardWord_apply,
        ← drawFigure_apply, ih 0]
      simp [List.append_assoc]
    | true =>
      simp only [encodeFigureAux]
      rw [ih (run + 1), List.replicate_succ']
      simp [List.append_assoc]

/-- Decompose a Boolean repetition word `w` into the unique sequence of urn cards whose drawn
figure is `w ++ [false]`. -/
def encodeFigure (w : List Bool) : List ℕ :=
  encodeFigureAux 0 w

/-- Drawing the cards encoded from `w` reproduces `w ++ [false]`. -/
theorem drawFigure_encodeFigure (w : List Bool) :
    drawFigure (encodeFigure w) = w ++ [false] := by
  simpa [encodeFigure] using drawFigure_encodeFigureAux 0 w

private theorem cardWord_append_injective {a b : ℕ} {xs ys : List Bool}
    (h : cardWord a ++ xs = cardWord b ++ ys) : a = b ∧ xs = ys := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      simpa [cardWord] using h
    | succ b' =>
      simp [cardWord, List.replicate_succ] at h
  | succ a' ih =>
    cases b with
    | zero =>
      simp [cardWord, List.replicate_succ] at h
    | succ b' =>
      simp only [cardWord_apply, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hab, hxy⟩ := ih h
      exact ⟨congrArg Nat.succ hab, hxy⟩

/-- Distinct card sequences produce distinct repetition figures. -/
theorem drawFigure_injective : Function.Injective drawFigure := by
  intro cs₁
  induction cs₁ with
  | nil =>
    intro cs₂ h
    cases cs₂ with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length h
      simp at hlen
  | cons a as ih =>
    intro cs₂ h
    cases cs₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
    | cons b bs =>
      simp only [drawFigure_apply, List.flatMap_cons] at h
      obtain ⟨hab, htail⟩ := cardWord_append_injective h
      rw [hab, ih htail]

/-! ### Greedy urn comparison extraction and Turing's overlap-12 example -/

private def extractComparisonsAux (targetLen : ℕ) (accRev : List ℕ) (curLen : ℕ) :
    List ℕ → List (List Bool)
  | [] => []
  | c :: rest =>
    let nextLen := curLen + (c + 1)
    if nextLen = targetLen then
      drawFigure (c :: accRev).reverse :: extractComparisonsAux targetLen [] 0 rest
    else if targetLen < nextLen then
      extractComparisonsAux targetLen [] 0 rest
    else
      extractComparisonsAux targetLen (c :: accRev) nextLen rest

/-- Greedily extract repetition figures of exact length `targetLen` from a stream of urn draws,
emitting a figure whenever the cumulative length hits `targetLen` and discarding the current
attempt whenever a draw overshoots `targetLen`. -/
def extractComparisons (targetLen : ℕ) (stream : List ℕ) : List (List Bool) :=
  extractComparisonsAux targetLen [] 0 stream

private theorem extractComparisonsAux_mem_length (targetLen : ℕ) (accRev : List ℕ) (curLen : ℕ)
    (stream : List ℕ) (hacc : curLen = (drawFigure accRev.reverse).length)
    {w : List Bool} (hw : w ∈ extractComparisonsAux targetLen accRev curLen stream) :
    w.length = targetLen := by
  induction stream generalizing accRev curLen with
  | nil =>
    simp [extractComparisonsAux] at hw
  | cons c rest ih =>
    simp only [extractComparisonsAux] at hw
    have hstep : (drawFigure (c :: accRev).reverse).length = curLen + (c + 1) := by
      rw [List.reverse_cons, drawFigure_apply, List.flatMap_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, cardWord_length, ← drawFigure_apply,
        ← hacc]
    split_ifs at hw with hEq hGt
    · simp only [List.mem_cons] at hw
      rcases hw with rfl | hrest
      · exact hstep.trans hEq
      · exact ih [] 0 (by simp) hrest
    · exact ih [] 0 (by simp) hw
    · exact ih (c :: accRev) (curLen + (c + 1)) hstep.symm hw

/-- Every repetition figure emitted by `extractComparisons targetLen` has exact length
`targetLen`. -/
theorem extractComparisons_mem_length {targetLen : ℕ} {stream : List ℕ} {w : List Bool}
    (hw : w ∈ extractComparisons targetLen stream) : w.length = targetLen :=
  extractComparisonsAux_mem_length targetLen [] 0 stream (by simp) hw

/-- The concrete stream of draws in Turing's overlap-12 example: a tetragramme, three no-repeats,
a bigramme, a no-repeat, a trigramme, a 13-gramme, and thirteen no-repeats. -/
def turingExampleStream : List ℕ :=
  [4, 0, 0, 0, 2, 0, 3, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Definitional equation for `turingExampleStream`. -/
theorem turingExampleStream_def :
    turingExampleStream = [4, 0, 0, 0, 2, 0, 3, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rfl

/-- Verification of Turing's overlap-12 extraction example: the attempt starting with the
trigramme followed by the 13-gramme overshoots 12 and is discarded, leaving the two figures
corresponding to `[4, 0, 0, 0, 2, 0]` and twelve no-repeat draws. -/
theorem turing_overlap12_example :
    extractComparisons 12 turingExampleStream =
      [drawFigure [4, 0, 0, 0, 2, 0], drawFigure (List.replicate 12 0)] := by
  decide

/-- The first figure in Turing's overlap-12 example is `XXXXOOOOXXOO`. -/
theorem turing_overlap12_first :
    drawFigure [4, 0, 0, 0, 2, 0] =
      [true, true, true, true, false, false, false, false, true, true, false, false] := by
  decide

/-- The second figure in Turing's overlap-12 example is `OOOOOOOOOOOO`. -/
theorem turing_overlap12_second :
    drawFigure (List.replicate 12 0) = List.replicate 12 false := by
  decide

/-! ### Urn distributions, renewal kernel, and Turing's Renewal Limit Theorem -/

/-- An urn distribution specifies the nonnegative proportions `α r` of `r`-gramme cards (`r ≥ 1`),
with `α 0 = 0`, total positive-gramme mass `∑' r, α r < 1` (leaving positive no-repeat card mass),
and finite first moment `∑' r, r * α r`. -/
def IsUrnDistribution (α : ℕ → ℝ) : Prop :=
  α 0 = 0 ∧ (∀ r, 0 ≤ α r) ∧ Summable α ∧ ∑' r, α r < 1 ∧ Summable (fun r : ℕ ↦ (r : ℝ) * α r)

/-- Unfolding equivalence for `IsUrnDistribution`. -/
@[simp]
theorem isUrnDistribution_iff {α : ℕ → ℝ} :
    IsUrnDistribution α ↔
      α 0 = 0 ∧ (∀ r, 0 ≤ α r) ∧ Summable α ∧ ∑' r, α r < 1 ∧
        Summable (fun r : ℕ ↦ (r : ℝ) * α r) := Iff.rfl

/-- An urn distribution vanishes at `0`. -/
theorem IsUrnDistribution.zero_eq {α : ℕ → ℝ} (hα : IsUrnDistribution α) : α 0 = 0 :=
  hα.1

/-- An urn distribution is everywhere nonnegative. -/
theorem IsUrnDistribution.nonneg {α : ℕ → ℝ} (hα : IsUrnDistribution α) (r : ℕ) : 0 ≤ α r :=
  hα.2.1 r

/-- An urn distribution is summable. -/
theorem IsUrnDistribution.summable {α : ℕ → ℝ} (hα : IsUrnDistribution α) : Summable α :=
  hα.2.2.1

/-- The sum of `r`-gramme probabilities in an urn distribution is strictly less than `1`. -/
theorem IsUrnDistribution.tsum_lt_one {α : ℕ → ℝ} (hα : IsUrnDistribution α) : ∑' r, α r < 1 :=
  hα.2.2.2.1

/-- An urn distribution has summable first moment `fun r ↦ (r : ℝ) * α r`. -/
theorem IsUrnDistribution.summable_mul {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    Summable (fun r : ℕ ↦ (r : ℝ) * α r) :=
  hα.2.2.2.2

/-- The proportion `A = 1 - ∑' r, α r` of no-repeat cards in the urn. -/
noncomputable def noRepeatProb (α : ℕ → ℝ) : ℝ :=
  1 - ∑' r, α r

/-- Definitional equation for `noRepeatProb`. -/
theorem noRepeatProb_def : noRepeatProb = fun α ↦ 1 - ∑' r, α r := by
  rfl

/-- Evaluation of `noRepeatProb`. -/
@[simp]
theorem noRepeatProb_apply (α : ℕ → ℝ) : noRepeatProb α = 1 - ∑' r, α r := by
  rfl

/-- Every urn distribution has strictly positive no-repeat card probability. -/
theorem IsUrnDistribution.noRepeatProb_pos {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    0 < noRepeatProb α := by
  simp only [noRepeatProb_apply]
  linarith [hα.tsum_lt_one]

/-- The expected length `1 + ∑' r, r * α r` of a single drawn card word. -/
noncomputable def meanCardLength (α : ℕ → ℝ) : ℝ :=
  1 + ∑' r : ℕ, (r : ℝ) * α r

/-- Definitional equation for `meanCardLength`. -/
theorem meanCardLength_def : meanCardLength = fun α ↦ 1 + ∑' r : ℕ, (r : ℝ) * α r := by
  rfl

/-- Evaluation of `meanCardLength`. -/
@[simp]
theorem meanCardLength_apply (α : ℕ → ℝ) : meanCardLength α = 1 + ∑' r : ℕ, (r : ℝ) * α r := by
  rfl

/-- The mean card length of an urn distribution is at least `1`. -/
theorem IsUrnDistribution.one_le_meanCardLength {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    1 ≤ meanCardLength α := by
  simp only [meanCardLength_apply]
  have hnn : 0 ≤ ∑' r : ℕ, (r : ℝ) * α r :=
    tsum_nonneg (fun r ↦ mul_nonneg (Nat.cast_nonneg r) (hα.nonneg r))
  linarith

/-- The step-length distribution on `ℕ` induced by an urn distribution `α`:
length `0` has probability `0`, length `1` (no-repeat card) has probability `noRepeatProb α`,
and length `n + 2` (`(n + 1)`-gramme card) has probability `α (n + 1)`. -/
noncomputable def urnStepKernel (α : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => noRepeatProb α
  | n + 2 => α (n + 1)

/-- The urn step kernel assigns probability `0` to step length `0`. -/
@[simp]
theorem urnStepKernel_zero (α : ℕ → ℝ) : urnStepKernel α 0 = 0 := by
  rfl

/-- The urn step kernel assigns `noRepeatProb α` to step length `1`. -/
@[simp]
theorem urnStepKernel_one (α : ℕ → ℝ) : urnStepKernel α 1 = noRepeatProb α := by
  rfl

/-- The urn step kernel assigns `α (n + 1)` to step length `n + 2`. -/
@[simp]
theorem urnStepKernel_add_two (α : ℕ → ℝ) (n : ℕ) : urnStepKernel α (n + 2) = α (n + 1) := by
  rfl

/-- The step-length distribution of an urn distribution is a proper discrete renewal kernel. -/
theorem IsUrnDistribution.isProperDiscreteRenewalKernel {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    IsProperDiscreteRenewalKernel (urnStepKernel α) := by
  have hnonneg : ∀ n, 0 ≤ urnStepKernel α n := by
    rintro (_ | _ | n)
    · simp
    · exact hα.noRepeatProb_pos.le
    · exact hα.nonneg (n + 1)
  have hshift : Summable (fun n ↦ urnStepKernel α (n + 2)) := by
    simpa [urnStepKernel] using (summable_nat_add_iff 1).2 hα.summable
  have hsum : Summable (urnStepKernel α) := (summable_nat_add_iff 2).1 hshift
  have htsum_tail : ∑' n, α (n + 1) = ∑' r, α r := by
    have h0 := hα.summable.tsum_eq_zero_add
    rw [hα.zero_eq, zero_add] at h0
    exact h0.symm
  have htsum : ∑' n, urnStepKernel α n = 1 := by
    have h1 := hsum.tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).2 hsum).tsum_eq_zero_add
    rw [h1, h2]
    simp only [urnStepKernel_zero, zero_add, urnStepKernel_one, noRepeatProb_apply]
    have htail : (∑' n, urnStepKernel α (n + 1 + 1)) = ∑' r, α r := by
      simpa [urnStepKernel] using htsum_tail
    rw [htail]
    ring
  rw [isProperDiscreteRenewalKernel_iff]
  refine ⟨?_, htsum⟩
  rw [isDiscreteRenewalKernel_iff]
  exact ⟨urnStepKernel_zero α, hnonneg, hsum, htsum.le⟩

/-- The discrete renewal measure associated to an urn distribution is a probability measure. -/
theorem IsUrnDistribution.isProbabilityMeasure_urnMeasure {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    IsProbabilityMeasure (discreteRenewalMeasure (urnStepKernel α)) := by
  have hp := hα.isProperDiscreteRenewalKernel
  refine ⟨?_⟩
  rw [discreteRenewalMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp.nonneg hp.summable, hp.tsum_eq_one, ENNReal.ofReal_one]

/-- Because no-repeat cards have strictly positive probability, the support of the urn step
measure has greatest common divisor `1` (aperiodicity). -/
theorem IsUrnDistribution.setGcd_urnMeasure {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    Nat.setGcd {n | 0 < discreteRenewalMeasure (urnStepKernel α) {n}} = 1 := by
  have h1 : 1 ∈ {n | 0 < discreteRenewalMeasure (urnStepKernel α) {n}} := by
    simp only [Set.mem_ofPred_eq, discreteRenewalMeasure_singleton, urnStepKernel_one]
    exact ENNReal.ofReal_pos.mpr hα.noRepeatProb_pos
  exact Nat.eq_one_of_dvd_one (Nat.setGcd_dvd_of_mem h1)

/-- The Lebesgue integral of the step length under the urn step measure equals
`ENNReal.ofReal (meanCardLength α)`. -/
theorem IsUrnDistribution.lintegral_id_urnMeasure {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂(discreteRenewalMeasure (urnStepKernel α)) =
      ENNReal.ofReal (meanCardLength α) := by
  have hp := hα.isProperDiscreteRenewalKernel
  have hshift_mul : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * urnStepKernel α (n + 2)) := by
    have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * α (n + 1)) :=
      (summable_nat_add_iff 1).2 hα.summable_mul
    have h2 : Summable (fun n : ℕ ↦ α (n + 1)) :=
      (summable_nat_add_iff 1).2 hα.summable
    convert h1.add h2 using 1
    ext n
    simp only [urnStepKernel_add_two, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hsum_mul : Summable (fun n : ℕ ↦ (n : ℝ) * urnStepKernel α n) :=
    (summable_nat_add_iff 2).1 hshift_mul
  have hnonneg_mul : ∀ n : ℕ, 0 ≤ (n : ℝ) * urnStepKernel α n :=
    fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hp.nonneg n)
  have htsum_mul : ∑' n : ℕ, (n : ℝ) * urnStepKernel α n = meanCardLength α := by
    have h1 := hsum_mul.tsum_eq_zero_add
    have h2 := ((summable_nat_add_iff 1).2 hsum_mul).tsum_eq_zero_add
    rw [h1, h2]
    have hsplit : (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * urnStepKernel α (n + 1 + 1)) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * α (n + 1) + α (n + 1) := by
      ext n
      simp only [urnStepKernel_add_two, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, Summable.tsum_add ((summable_nat_add_iff 1).2 hα.summable_mul)
      ((summable_nat_add_iff 1).2 hα.summable)]
    have hmul_tail : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * α (n + 1)) = ∑' r : ℕ, (r : ℝ) * α r := by
      have hz := hα.summable_mul.tsum_eq_zero_add
      simp only [Nat.cast_zero, zero_mul, zero_add] at hz
      exact hz.symm
    have hα_tail : (∑' n : ℕ, α (n + 1)) = ∑' r : ℕ, α r := by
      have hz := hα.summable.tsum_eq_zero_add
      rw [hα.zero_eq, zero_add] at hz
      exact hz.symm
    rw [hmul_tail, hα_tail]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
      urnStepKernel_one, noRepeatProb_apply, meanCardLength_apply]
    ring
  rw [discreteRenewalMeasure_def, lintegral_sum_measure]
  have hterm : ∀ n : ℕ,
      ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂(ENNReal.ofReal (urnStepKernel α n) • Measure.dirac n) =
        ENNReal.ofReal ((n : ℝ) * urnStepKernel α n) := by
    intro n
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_from_top), smul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_comm, ENNReal.ofReal_natCast]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_mul hsum_mul, htsum_mul]

/-- The non-overshooting acceptance probability at target length `n`: the renewal mass at `n`
of the urn step-length measure. -/
noncomputable def acceptanceProb (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  (discreteRenewalMeasure (urnStepKernel α)).renewalMeasure.real {n}

/-- Definitional equation for `acceptanceProb`. -/
theorem acceptanceProb_def :
    acceptanceProb =
      fun α n ↦ (discreteRenewalMeasure (urnStepKernel α)).renewalMeasure.real {n} := by
  rfl

/-- Evaluation of `acceptanceProb`. -/
@[simp]
theorem acceptanceProb_apply (α : ℕ → ℝ) (n : ℕ) :
    acceptanceProb α n = (discreteRenewalMeasure (urnStepKernel α)).renewalMeasure.real {n} := by
  rfl

private theorem urnMeasure_map_pred_map_succ {α : ℕ → ℝ} :
    ((discreteRenewalMeasure (urnStepKernel α)).map Nat.pred).map Nat.succ =
      discreteRenewalMeasure (urnStepKernel α) := by
  set ν := discreteRenewalMeasure (urnStepKernel α)
  rw [Measure.map_map measurable_from_top measurable_from_top]
  have hae : (Nat.succ ∘ Nat.pred) =ᵐ[ν] id := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {n : ℕ | ¬ (Nat.succ ∘ Nat.pred) n = id n} ⊆ ({0} : Set ℕ) := by
      intro n hn
      cases n with
      | zero => exact Set.mem_singleton 0
      | succ k => simp at hn
    exact measure_mono_null hsub (by simp [ν, discreteRenewalMeasure_singleton])
  rw [Measure.map_congr hae, Measure.map_id]

private theorem urnMeasure_map_pred_singleton_zero {α : ℕ → ℝ} :
    (discreteRenewalMeasure (urnStepKernel α)).map Nat.pred {0} =
      ENNReal.ofReal (noRepeatProb α) := by
  set ν := discreteRenewalMeasure (urnStepKernel α)
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton 0)]
  have hpre : Nat.pred ⁻¹' {0} = {0, 1} := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ m => simp
  rw [hpre, Set.insert_eq, measure_union (by simp) (measurableSet_singleton 1)]
  simp [ν, discreteRenewalMeasure_singleton]

private theorem urnMeasure_map_pred_singleton_succ {α : ℕ → ℝ} (r : ℕ) :
    (discreteRenewalMeasure (urnStepKernel α)).map Nat.pred {r + 1} =
      ENNReal.ofReal (α (r + 1)) := by
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton (r + 1))]
  have hpre : Nat.pred ⁻¹' {r + 1} = {r + 2} := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      simp only [Set.mem_preimage, Nat.pred_succ, Set.mem_singleton_iff]
      omega
  rw [hpre, discreteRenewalMeasure_singleton, urnStepKernel_add_two]

private theorem urnMeasure_renewal_ne_top {α : ℕ → ℝ} (hα : IsUrnDistribution α) (n : ℕ) :
    (discreteRenewalMeasure (urnStepKernel α)).renewalMeasure {n} ≠ ∞ := by
  set ν := discreteRenewalMeasure (urnStepKernel α)
  have : IsProbabilityMeasure ν := hα.isProbabilityMeasure_urnMeasure
  have h0 : ν {0} = 0 := by simp [ν, discreteRenewalMeasure_singleton]
  rw [Measure.renewalMeasure_apply_singleton_eq_countdownKernel_pow ν h0 n]
  exact measure_ne_top _ _

/-- At target length `0`, the acceptance probability is `1` (the empty draw hits `0`). -/
theorem acceptanceProb_zero {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    acceptanceProb α 0 = 1 := by
  rw [acceptanceProb_apply, Measure.real]
  set ν := discreteRenewalMeasure (urnStepKernel α)
  have : IsProbabilityMeasure ν := hα.isProbabilityMeasure_urnMeasure
  have hmap : (ν.map Nat.pred).map Nat.succ = ν := urnMeasure_map_pred_map_succ
  rw [← hmap, Measure.renewalMeasure_map_succ_apply_zero, ENNReal.toReal_one]

/-- Renewal recurrence for the acceptance probability at target length `n + 1`, conditioning on
the first drawn card (no-repeat or `(r + 1)`-gramme). -/
theorem acceptanceProb_succ {α : ℕ → ℝ} (hα : IsUrnDistribution α) (n : ℕ) :
    acceptanceProb α (n + 1) =
      noRepeatProb α * acceptanceProb α n +
        ∑ r ∈ Finset.range n, α (r + 1) * acceptanceProb α (n - 1 - r) := by
  set ν := discreteRenewalMeasure (urnStepKernel α)
  have : IsProbabilityMeasure ν := hα.isProbabilityMeasure_urnMeasure
  have hmap : (ν.map Nat.pred).map Nat.succ = ν := urnMeasure_map_pred_map_succ
  have hrec : ν.renewalMeasure {n + 1} =
      ∑ j ∈ Finset.range (n + 1), (ν.map Nat.pred) {j} * ν.renewalMeasure {n - j} := by
    have h := Measure.renewalMeasure_map_succ_apply_succ (ν.map Nat.pred) n
    simpa [hmap] using h
  rw [acceptanceProb_apply, Measure.real, hrec, Finset.sum_range_succ', add_comm]
  have h0_ne : (ν.map Nat.pred) {0} * ν.renewalMeasure {n - 0} ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (urnMeasure_renewal_ne_top hα _)
  have hsum_ne :
      (∑ r ∈ Finset.range n, (ν.map Nat.pred) {r + 1} * ν.renewalMeasure {n - (r + 1)}) ≠ ∞ := by
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun r _ ↦ ?_)
    exact (ENNReal.mul_ne_top (measure_ne_top _ _) (urnMeasure_renewal_ne_top hα _)).lt_top
  rw [ENNReal.toReal_add h0_ne hsum_ne, ENNReal.toReal_mul, Nat.sub_zero,
    urnMeasure_map_pred_singleton_zero, ENNReal.toReal_ofReal hα.noRepeatProb_pos.le]
  rw [ENNReal.toReal_sum fun r _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (urnMeasure_renewal_ne_top hα _)]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsub : n - (r + 1) = n - 1 - r := by omega
  rw [ENNReal.toReal_mul, urnMeasure_map_pred_singleton_succ r,
    ENNReal.toReal_ofReal (hα.nonneg (r + 1)), hsub]
  rfl

/-- Series expansion of the acceptance probability as the sum over all draw counts `k` of the
`k`-fold discrete renewal convolution. -/
theorem acceptanceProb_eq_tsum_conv {α : ℕ → ℝ} (hα : IsUrnDistribution α) (n : ℕ) :
    acceptanceProb α n = ∑' k, discreteRenewalConv (urnStepKernel α) k n := by
  set ν := discreteRenewalMeasure (urnStepKernel α)
  have hp := hα.isProperDiscreteRenewalKernel
  have hne : ν.renewalMeasure {n} ≠ ∞ := urnMeasure_renewal_ne_top hα n
  have hconv_ne : ∀ k, ν.convolutionPower k {n} ≠ ∞ := fun k ↦
    ne_top_of_le_ne_top hne (Measure.convolutionPower_le_renewalMeasure ν k {n})
  rw [acceptanceProb_apply, Measure.real, Measure.renewalMeasure_apply,
    ENNReal.tsum_toReal_eq hconv_ne]
  refine tsum_congr fun k ↦ ?_
  exact convolutionPower_discreteRenewalMeasure_real_singleton hp.zero_eq hp.nonneg k n

/-- **Turing's Renewal Limit Theorem**: as the target overlap length tends to infinity, the
proportion of urn draws that hit the target without overshooting converges to
`1 / (1 + ∑' r, r * α r)`. -/
theorem tendsto_acceptanceProb {α : ℕ → ℝ} (hα : IsUrnDistribution α) :
    Tendsto (acceptanceProb α) atTop (𝓝 (1 / meanCardLength α)) := by
  set ν := discreteRenewalMeasure (urnStepKernel α)
  have : IsProbabilityMeasure ν := hα.isProbabilityMeasure_urnMeasure
  have h0 : ν {0} = 0 := by simp [ν, discreteRenewalMeasure_singleton]
  have hgcd : Nat.setGcd {n | 0 < ν {n}} = 1 := hα.setGcd_urnMeasure
  have hlim := Measure.tendsto_countdownKernel_map_pred_pow_apply_zero ν h0 hgcd
  have heq : acceptanceProb α =
      fun n : ℕ ↦ (((ν.map Nat.pred).countdownKernel ^ n) 0).real {0} := by
    ext n
    rw [acceptanceProb_apply, Measure.real, Measure.real,
      Measure.renewalMeasure_apply_singleton_eq_countdownKernel_pow ν h0 n]
  have hmean_pos : 0 < meanCardLength α := lt_of_lt_of_le zero_lt_one hα.one_le_meanCardLength
  have hval : ((∫⁻ j : ℕ, (j : ℝ≥0∞) ∂ν)⁻¹).toReal = 1 / meanCardLength α := by
    rw [hα.lintegral_id_urnMeasure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hmean_pos.le,
      one_div]
  rw [heq, ← hval]
  exact hlim

/-! ### Hatted urn specialization -/

/-- The `r`-gramme card proportions `25 / 26^(r + 1)` (`r ≥ 1`) for a hatted 26-letter
alphabet. -/
noncomputable def hattedAlpha (r : ℕ) : ℝ :=
  if r = 0 then 0 else 25 / (26 : ℝ) ^ (r + 1)

/-- Definitional equation for `hattedAlpha`. -/
theorem hattedAlpha_def :
    hattedAlpha = fun r ↦ if r = 0 then 0 else 25 / (26 : ℝ) ^ (r + 1) := by
  rfl

/-- The hatted urn proportion vanishes at `r = 0`. -/
@[simp]
theorem hattedAlpha_zero : hattedAlpha 0 = 0 := by
  rfl

/-- For `r ≥ 1`, the hatted urn proportion of `(r + 1)`-grammes is `25 / 26^(r + 2)`. -/
@[simp]
theorem hattedAlpha_succ (r : ℕ) : hattedAlpha (r + 1) = 25 / (26 : ℝ) ^ (r + 2) := by
  rfl

private theorem hasSum_hattedAlpha : HasSum hattedAlpha (1 / 26) := by
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 26 : ℝ) ^ k) (1 - 1 / 26)⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have hmul : HasSum (fun k : ℕ ↦ (25 / 26 ^ 2 : ℝ) * (1 / 26 : ℝ) ^ k)
      ((25 / 26 ^ 2 : ℝ) * (1 - 1 / 26)⁻¹) := hgeom.mul_left _
  have hshift : HasSum (fun k : ℕ ↦ hattedAlpha (k + 1)) (1 / 26) := by
    convert hmul using 1
    · ext k
      rw [hattedAlpha_succ, one_div, inv_pow]
      ring
    · norm_num
  have h0 : HasSum (fun k : ℕ ↦ hattedAlpha (k + 1)) (1 / 26 - hattedAlpha 0) := by
    simpa [hattedAlpha_zero] using hshift
  exact (hasSum_nat_add_iff' 1).1 (by simpa [Finset.sum_range_one] using h0)

/-- The total positive-gramme probability in the hatted urn is `1 / 26`. -/
theorem tsum_hattedAlpha : ∑' r, hattedAlpha r = 1 / 26 :=
  hasSum_hattedAlpha.tsum_eq

/-- The no-repeat card probability in the hatted urn is `25 / 26`. -/
theorem noRepeatProb_hattedAlpha : noRepeatProb hattedAlpha = 25 / 26 := by
  rw [noRepeatProb_apply, tsum_hattedAlpha]
  norm_num

private theorem hasSum_mul_hattedAlpha :
    HasSum (fun r : ℕ ↦ (r : ℝ) * hattedAlpha r) (1 / 25) := by
  have hgeom : HasSum (fun r : ℕ ↦ (r : ℝ) * (1 / 26 : ℝ) ^ r)
      ((1 / 26 : ℝ) / (1 - 1 / 26) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num)
  have hmul := hgeom.mul_left (25 / 26 : ℝ)
  convert hmul using 1
  · ext r
    cases r with
    | zero => simp
    | succ k =>
      rw [hattedAlpha_succ, one_div, inv_pow]
      ring
  · norm_num

/-- The expected number of repeated letters per drawn card in the hatted urn is `1 / 25`. -/
theorem tsum_mul_hattedAlpha : ∑' r : ℕ, (r : ℝ) * hattedAlpha r = 1 / 25 :=
  hasSum_mul_hattedAlpha.tsum_eq

/-- The mean card length in the hatted urn is `26 / 25`. -/
theorem meanCardLength_hattedAlpha : meanCardLength hattedAlpha = 26 / 25 := by
  rw [meanCardLength_apply, tsum_mul_hattedAlpha]
  norm_num

/-- The hatted card proportions form a valid urn distribution. -/
theorem isUrnDistribution_hattedAlpha : IsUrnDistribution hattedAlpha := by
  refine ⟨hattedAlpha_zero, ?_, hasSum_hattedAlpha.summable, ?_,
    hasSum_mul_hattedAlpha.summable⟩
  · intro r
    cases r with
    | zero => simp
    | succ k =>
      rw [hattedAlpha_succ]
      positivity
  · rw [tsum_hattedAlpha]
    norm_num

private theorem sum_hattedAlpha_range (m : ℕ) :
    ∑ r ∈ Finset.range m, (25 : ℝ) / 26 ^ (r + 2) = 1 / 26 - 1 / 26 ^ (m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- In the hatted urn, the acceptance probability is identically `25 / 26` for every positive
target length `n ≥ 1`. -/
theorem acceptanceProb_hattedAlpha_eq (n : ℕ) (hn : 1 ≤ n) :
    acceptanceProb hattedAlpha n = 25 / 26 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · omega
    · rw [acceptanceProb_succ isUrnDistribution_hattedAlpha m, noRepeatProb_hattedAlpha]
      rcases m with _ | k
      · rw [acceptanceProb_zero isUrnDistribution_hattedAlpha]
        simp
      · have hk1 : acceptanceProb hattedAlpha (k + 1) = 25 / 26 :=
          ih (k + 1) (by omega) (by omega)
        rw [hk1, Finset.sum_range_succ]
        have hlast : k + 1 - 1 - k = 0 := by omega
        rw [hlast, acceptanceProb_zero isUrnDistribution_hattedAlpha, hattedAlpha_succ, mul_one]
        have hsum :
            ∑ r ∈ Finset.range k,
                hattedAlpha (r + 1) * acceptanceProb hattedAlpha (k + 1 - 1 - r) =
              (∑ r ∈ Finset.range k, (25 : ℝ) / 26 ^ (r + 2)) * (25 / 26) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rw [hattedAlpha_succ, ih (k + 1 - 1 - r) (by omega) (by omega)]
        rw [hsum, sum_hattedAlpha_range k]
        ring

/-- For hatted material, the non-overshooting acceptance probability converges to `25 / 26`. -/
theorem tendsto_acceptanceProb_hattedAlpha :
    Tendsto (acceptanceProb hattedAlpha) atTop (𝓝 (25 / 26)) := by
  have h := tendsto_acceptanceProb isUrnDistribution_hattedAlpha
  rw [meanCardLength_hattedAlpha] at h
  norm_num at h
  exact h

end Papers.arxiv_1505_04715

end
