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
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Circular Text Repetitions and Urn Proportions

This module formalizes the circular-comparison model of Alan M. Turing's
*Paper On Statistics Of Repetitions* (`arXiv:1505.04715v2`).

## Main results

- **Circular text & rotational orbits**: `distinctPairs`, `card_distinctPairs_eq_div_two`,
  `rotationPairs`, `card_rotationPairs_lt_half`, `card_rotationPairs_half`, and
  `sum_card_rotationPairs`.
- **Apparent vs. actual $r$-gramme repeats**: `isApparentRepeat`, `apparentRepeats`,
  `isLeftMaximalRepeat`, `leftMaximalCount`, `isActualRepeat`, `actualRepeats`, the Hollerith
  frequency formula `apparentRepeats_eq_sum_choose_two`, second-difference inversion
  `actualRepeats_eq_second_diff_nat` and `actualRepeats_eq_second_diff_int`, and the
  decomposition `apparentRepeats_eq_apparentRepeats_N_add_sum_actualRepeats`.
- **Aperiodic circles & urn card counts**: `IsAperiodicCircle`,
  `IsAperiodicCircle.apparentRepeats_eq_sum_mul_actualRepeats`,
  `IsAperiodicCircle.apparentRepeats_eq_sum_Ico`, `heptagramme_contribution_to_tetragramme`,
  `totalCircularCards`, `IsAperiodicCircle.totalCircularCards_eq`,
  `totalCircularCards_eq_sum_actualRepeats_zero`, `IsAperiodicCircle.noRepeatCards_eq`, and the
  non-vacuity witness `exists_aperiodicCircle`.
- **Hatted material urn derivation**: `hattedApparent`, `hattedActual`, `hattedActual_eq`,
  `tsum_mul_hattedActual`, `hattedTotalCards_eq`, `hatted_rgramme_proportion`, and
  `hatted_noRepeat_proportion`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_1505_04715

/-! ### Circular text and rotational orbit decomposition -/

/-- The finite set of unordered distinct pairs of positions on the cyclic circle `ZMod N`. -/
def distinctPairs (N : ℕ) [NeZero N] : Finset (Finset (ZMod N)) :=
  Finset.powersetCard 2 (Finset.univ : Finset (ZMod N))

theorem distinctPairs_def (N : ℕ) [NeZero N] :
    distinctPairs N = Finset.powersetCard 2 (Finset.univ : Finset (ZMod N)) := by
  rfl

@[simp]
theorem mem_distinctPairs {N : ℕ} [NeZero N] {p : Finset (ZMod N)} :
    p ∈ distinctPairs N ↔ p.card = 2 := by
  simp [distinctPairs_def]

/-- The number of unordered distinct pairs of positions on the `N`-circle is `N.choose 2`. -/
theorem card_distinctPairs (N : ℕ) [NeZero N] :
    (distinctPairs N).card = N.choose 2 := by
  rw [distinctPairs_def, Finset.card_powersetCard, Finset.card_univ, ZMod.card]

/-- The total overlap of all circular comparisons is `N * (N - 1) / 2`. -/
theorem card_distinctPairs_eq_div_two (N : ℕ) [NeZero N] :
    (distinctPairs N).card = N * (N - 1) / 2 := by
  rw [card_distinctPairs, Nat.choose_two_right]

/-- Unordered distinct pairs of positions on the `N`-circle separated by rotation `d`. -/
def rotationPairs (N : ℕ) [NeZero N] (d : ℕ) : Finset (Finset (ZMod N)) :=
  (distinctPairs N).filter fun p ↦ ∃ i : ZMod N, p = {i, i + (d : ZMod N)}

theorem rotationPairs_def (N : ℕ) [NeZero N] (d : ℕ) :
    rotationPairs N d =
      (distinctPairs N).filter fun p ↦ ∃ i : ZMod N, p = {i, i + (d : ZMod N)} := by
  rfl

@[simp]
theorem mem_rotationPairs {N : ℕ} [NeZero N] {d : ℕ} {p : Finset (ZMod N)} :
    p ∈ rotationPairs N d ↔ p.card = 2 ∧ ∃ i : ZMod N, p = {i, i + (d : ZMod N)} := by
  simp [rotationPairs_def]

private theorem natCast_zmod_ne_zero_of_pos_of_lt {N : ℕ} {k : ℕ}
    (hk0 : 0 < k) (hkN : k < N) : (k : ZMod N) ≠ 0 := by
  intro h
  have hdvd : N ∣ k := (ZMod.natCast_eq_zero_iff k N).mp h
  exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le.mpr hkN)

private theorem pair_eq_pair_iff {α : Type*} [DecidableEq α] {a b c d : α} :
    ({a, b} : Finset α) = {c, d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a ∈ ({c, d} : Finset α) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset α) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hc : c ∈ ({a, b} : Finset α) := h.symm ▸ Finset.mem_insert_self c {d}
    have hd : d ∈ ({a, b} : Finset α) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · rcases hd with rfl | rfl <;> simp
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hb with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases hc with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm a b

/-- A rotation strictly smaller than half the circle produces `N` distinct unordered pairs. -/
theorem card_rotationPairs_lt_half {N d : ℕ} [NeZero N] (hd1 : 1 ≤ d) (hd2 : 2 * d < N) :
    (rotationPairs N d).card = N := by
  have hdN : d < N := by omega
  have hd0 : (d : ZMod N) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) hdN
  have h2d0 : ((2 * d : ℕ) : ZMod N) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) hd2
  let f : ZMod N → Finset (ZMod N) := fun i ↦ {i, i + (d : ZMod N)}
  have himg : Finset.univ.image f = rotationPairs N d := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_rotationPairs]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨Finset.card_pair (by intro h; exact hd0 (by simpa using h.symm)), i, rfl⟩
    · rintro ⟨_, i, rfl⟩
      exact ⟨i, rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    rcases pair_eq_pair_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      apply h2d0
      have hdd : (d : ZMod N) + (d : ZMod N) = 0 := by
        have hsum : j + ((d : ZMod N) + (d : ZMod N)) = j := by
          calc
            j + ((d : ZMod N) + (d : ZMod N)) = (j + (d : ZMod N)) + (d : ZMod N) := by ring
            _ = i + (d : ZMod N) := by rw [← h1]
            _ = j := h2
        simpa using hsum
      push_cast
      rw [two_mul]
      exact hdd
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

/-- An exact half-circle (`180°`) rotation produces `N / 2` unordered pairs. -/
theorem card_rotationPairs_half {N d : ℕ} [NeZero N] (hd : 2 * d = N) :
    (rotationPairs N d).card = N / 2 := by
  have hNpos : 0 < N := NeZero.pos N
  have hd1 : 1 ≤ d := by omega
  have hdN : d < N := by omega
  have hd0 : (d : ZMod N) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) hdN
  have h2d : (d : ZMod N) + (d : ZMod N) = 0 := by
    have h0 : ((2 * d : ℕ) : ZMod N) = 0 := by rw [hd, ZMod.natCast_self]
    push_cast at h0
    rw [← two_mul]
    exact h0
  let f : ZMod N → Finset (ZMod N) := fun i ↦ {i, i + (d : ZMod N)}
  have hmaps : ∀ i ∈ (Finset.univ : Finset (ZMod N)), f i ∈ rotationPairs N d := by
    intro i _
    rw [mem_rotationPairs]
    exact ⟨Finset.card_pair (by intro h; exact hd0 (by simpa using h.symm)), i, rfl⟩
  have hcard :
      (Finset.univ : Finset (ZMod N)).card =
        ∑ p ∈ rotationPairs N d, ((Finset.univ : Finset (ZMod N)).filter (f · = p)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ p ∈ rotationPairs N d,
      ((Finset.univ : Finset (ZMod N)).filter (f · = p)).card = 2 := by
    intro p hp
    rcases (mem_rotationPairs.mp hp).2 with ⟨i, rfl⟩
    have hset :
        (Finset.univ : Finset (ZMod N)).filter (f · = f i) = {i, i + (d : ZMod N)} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, f]
      constructor
      · intro hj
        rcases pair_eq_pair_iff.mp hj with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · rfl
        · have hadd : i + (d : ZMod N) + (d : ZMod N) = i := by
            calc
              i + (d : ZMod N) + (d : ZMod N) = i + ((d : ZMod N) + (d : ZMod N)) := by ring
              _ = i + 0 := by rw [h2d]
              _ = i := add_zero i
          rw [hadd, Finset.pair_comm]
    rw [hset]
    exact Finset.card_pair (by intro h; exact hd0 (by simpa using h.symm))
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ZMod.card] at hcard
  omega

/-- Distinct rotational shifts `1 ≤ d ≤ N / 2` partition disjoint sets of unordered pairs. -/
theorem pairwiseDisjoint_rotationPairs (N : ℕ) [NeZero N] :
    ((Finset.Icc 1 (N / 2) : Finset ℕ) : Set ℕ).PairwiseDisjoint (rotationPairs N) := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
  change Disjoint (rotationPairs N d₁) (rotationPairs N d₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  rcases mem_rotationPairs.mp hp₁ with ⟨_, i, rfl⟩
  rcases mem_rotationPairs.mp hp₂ with ⟨_, j, hj⟩
  have hd₁N : d₁ < N := by omega
  have hd₂N : d₂ < N := by omega
  rcases pair_eq_pair_iff.mp hj with ⟨rfl, h2⟩ | ⟨h1, h2⟩
  · have hcast : (d₁ : ZMod N) = (d₂ : ZMod N) := add_left_cancel h2
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hd₁N, ZMod.val_natCast_of_lt hd₂N] at hv
  · have hsum0 : ((d₁ + d₂ : ℕ) : ZMod N) = 0 := by
      have hadd : j + ((d₁ : ZMod N) + (d₂ : ZMod N)) = j := by
        calc
          j + ((d₁ : ZMod N) + (d₂ : ZMod N)) = (j + (d₂ : ZMod N)) + (d₁ : ZMod N) := by ring
          _ = i + (d₁ : ZMod N) := by rw [← h1]
          _ = j := h2
      push_cast
      simpa using hadd
    have hdvd : N ∣ d₁ + d₂ := (ZMod.natCast_eq_zero_iff (d₁ + d₂) N).mp hsum0
    have hle : N ≤ d₁ + d₂ := Nat.le_of_dvd (by omega) hdvd
    omega

/-- The rotational orbits for `1 ≤ d ≤ N / 2` cover all unordered distinct pairs. -/
theorem biUnion_rotationPairs (N : ℕ) [NeZero N] :
    (Finset.Icc 1 (N / 2)).biUnion (rotationPairs N) = distinctPairs N := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_rotationPairs, mem_distinctPairs]
  constructor
  · rintro ⟨_, _, hcard, _⟩
    exact hcard
  · intro hcard
    rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
    have hdiff : j - i ≠ 0 := sub_ne_zero.mpr hij.symm
    set x : ℕ := (j - i).val with hx_def
    have hx_pos : 0 < x := Nat.pos_of_ne_zero fun hx ↦ hdiff (by
      rw [← ZMod.natCast_zmod_val (j - i), ← hx_def, hx]; simp)
    have hx_lt : x < N := ZMod.val_lt (j - i)
    by_cases hle : x ≤ N / 2
    · refine ⟨x, ⟨hx_pos, hle⟩, hcard, i, ?_⟩
      have hxcast : (x : ZMod N) = j - i := ZMod.natCast_zmod_val (j - i)
      rw [hxcast, add_sub_cancel]
    · refine ⟨N - x, ⟨by omega, by omega⟩, hcard, j, ?_⟩
      have hcast : ((N - x : ℕ) : ZMod N) = i - j := by
        rw [Nat.cast_sub (le_of_lt hx_lt), ZMod.natCast_self, zero_sub,
          ZMod.natCast_zmod_val, neg_sub]
      rw [hcast, add_sub_cancel, Finset.pair_comm]

/-- Summing pair counts over rotations `1 ≤ d ≤ N / 2` gives `N * (N - 1) / 2`. -/
theorem sum_card_rotationPairs (N : ℕ) [NeZero N] :
    ∑ d ∈ Finset.Icc 1 (N / 2), (rotationPairs N d).card = N * (N - 1) / 2 := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_rotationPairs N), biUnion_rotationPairs,
    card_distinctPairs_eq_div_two]

/-! ### Apparent repeats, left-maximal repeats, actual repeats, and Hollerith formula -/

/-- A subset `p` of positions on the `N`-circle is an apparent `r`-gramme repeat of `s` if all
positions in `p` agree on their length-`r` cyclic substrings. -/
def isApparentRepeat {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ)
    (p : Finset (ZMod N)) : Prop :=
  ∀ i ∈ p, ∀ j ∈ p, ∀ k : Fin r, s (i + k.1) = s (j + k.1)

theorem isApparentRepeat_iff {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ)
    (p : Finset (ZMod N)) :
    isApparentRepeat s r p ↔ ∀ i ∈ p, ∀ j ∈ p, ∀ k : Fin r, s (i + k.1) = s (j + k.1) := by
  rfl

instance instDecidableIsApparentRepeat {N : ℕ} {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) (p : Finset (ZMod N)) :
    Decidable (isApparentRepeat s r p) :=
  inferInstanceAs (Decidable (∀ i ∈ p, ∀ j ∈ p, ∀ k : Fin r, s (i + k.1) = s (j + k.1)))

@[simp]
theorem isApparentRepeat_zero {N : ℕ} {α : Type*} (s : ZMod N → α)
    (p : Finset (ZMod N)) : isApparentRepeat s 0 p := by
  intro _ _ _ _ k
  exact Fin.elim0 k

/-- The count `M_r` of apparent `r`-gramme repeats among unordered distinct pairs on the
`N`-circle. -/
def apparentRepeats {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α)
    (r : ℕ) : ℕ :=
  ((distinctPairs N).filter fun p ↦ isApparentRepeat s r p).card

theorem apparentRepeats_def {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α)
    (r : ℕ) :
    apparentRepeats s r = ((distinctPairs N).filter fun p ↦ isApparentRepeat s r p).card := by
  rfl

/-- An apparent `r`-gramme repeat is left-maximal if the immediately preceding letters differ. -/
def isLeftMaximalRepeat {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ)
    (p : Finset (ZMod N)) : Prop :=
  isApparentRepeat s r p ∧ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s (i - 1) ≠ s (j - 1)

theorem isLeftMaximalRepeat_iff {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ)
    (p : Finset (ZMod N)) :
    isLeftMaximalRepeat s r p ↔
      isApparentRepeat s r p ∧ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s (i - 1) ≠ s (j - 1) := by
  rfl

instance instDecidableIsLeftMaximalRepeat {N : ℕ} {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) (p : Finset (ZMod N)) :
    Decidable (isLeftMaximalRepeat s r p) :=
  inferInstanceAs
    (Decidable (isApparentRepeat s r p ∧ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s (i - 1) ≠ s (j - 1)))

/-- The count of left-maximal apparent `r`-gramme repeats on the `N`-circle. -/
def leftMaximalCount {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α)
    (r : ℕ) : ℕ :=
  ((distinctPairs N).filter fun p ↦ isLeftMaximalRepeat s r p).card

theorem leftMaximalCount_def {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α)
    (r : ℕ) :
    leftMaximalCount s r =
      ((distinctPairs N).filter fun p ↦ isLeftMaximalRepeat s r p).card := by
  rfl

/-- An unordered pair of positions is an actual `r`-gramme repeat if its length-`r` substrings
agree while both immediately flanking letters differ. -/
def isActualRepeat {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ)
    (p : Finset (ZMod N)) : Prop :=
  isApparentRepeat s r p ∧
    ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s (i - 1) ≠ s (j - 1) ∧ s (i + r) ≠ s (j + r)

theorem isActualRepeat_iff {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ)
    (p : Finset (ZMod N)) :
    isActualRepeat s r p ↔
      isApparentRepeat s r p ∧
        ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s (i - 1) ≠ s (j - 1) ∧ s (i + r) ≠ s (j + r) := by
  rfl

instance instDecidableIsActualRepeat {N : ℕ} {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) (p : Finset (ZMod N)) :
    Decidable (isActualRepeat s r p) :=
  inferInstanceAs
    (Decidable
      (isApparentRepeat s r p ∧
        ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s (i - 1) ≠ s (j - 1) ∧ s (i + r) ≠ s (j + r)))

/-- The count `N_r` of actual `r`-gramme repeats among unordered distinct pairs on the
`N`-circle. -/
def actualRepeats {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α)
    (r : ℕ) : ℕ :=
  ((distinctPairs N).filter fun p ↦ isActualRepeat s r p).card

theorem actualRepeats_def {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α)
    (r : ℕ) :
    actualRepeats s r = ((distinctPairs N).filter fun p ↦ isActualRepeat s r p).card := by
  rfl

/-- The length-`r` cyclic `r`-gramme starting at position `i` on the `N`-circle. -/
def ngram {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ) (i : ZMod N) : Fin r → α :=
  fun k ↦ s (i + k.1)

theorem ngram_def {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ) :
    ngram s r = fun i k ↦ s (i + k.1) := by
  rfl

@[simp]
theorem ngram_apply {N : ℕ} {α : Type*} (s : ZMod N → α) (r : ℕ) (i : ZMod N)
    (k : Fin r) : ngram s r i k = s (i + k.1) := by
  rfl

/-- The number of occurrences `n_w` of the `r`-gramme `w` around the `N`-circle. -/
def ngramCount {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α) (r : ℕ)
    (w : Fin r → α) : ℕ :=
  (Finset.univ.filter fun i : ZMod N ↦ ngram s r i = w).card

theorem ngramCount_def {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α) (r : ℕ)
    (w : Fin r → α) :
    ngramCount s r w = (Finset.univ.filter fun i : ZMod N ↦ ngram s r i = w).card := by
  rfl

/-- Every unordered distinct pair is an apparent `0`-gramme repeat, so
`M_0 = N * (N - 1) / 2`. -/
@[simp]
theorem apparentRepeats_zero {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) : apparentRepeats s 0 = N * (N - 1) / 2 := by
  rw [apparentRepeats_def]
  simp [card_distinctPairs_eq_div_two]

/-- Hollerith frequency formula in binomial form: `M_r = ∑ w, (ngramCount s r w).choose 2`. -/
theorem apparentRepeats_eq_sum_choose_two_bin {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] [Fintype α] (s : ZMod N → α) (r : ℕ) :
    apparentRepeats s r = ∑ w : Fin r → α, (ngramCount s r w).choose 2 := by
  rw [apparentRepeats_def]
  let fiber : (Fin r → α) → Finset (ZMod N) := fun w ↦
    Finset.univ.filter fun i : ZMod N ↦ ngram s r i = w
  have hdisj :
      ((Finset.univ : Finset (Fin r → α)) : Set (Fin r → α)).PairwiseDisjoint
        (fun w ↦ Finset.powersetCard 2 (fiber w)) := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_powersetCard] at hp₁ hp₂
    rcases Finset.card_pos.mp (by omega : 0 < p.card) with ⟨i, hi⟩
    have h1 := (Finset.mem_filter.mp (hp₁.1 hi)).2
    have h2 := (Finset.mem_filter.mp (hp₂.1 hi)).2
    exact hne (h1.symm.trans h2)
  have hunion :
      (distinctPairs N).filter (fun p ↦ isApparentRepeat s r p) =
        Finset.univ.biUnion (fun w ↦ Finset.powersetCard 2 (fiber w)) := by
    ext p
    simp only [Finset.mem_filter, mem_distinctPairs, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_powersetCard, Finset.subset_iff, fiber]
    constructor
    · rintro ⟨hcard, happ⟩
      rcases Finset.card_pos.mp (by omega : 0 < p.card) with ⟨i₀, hi₀⟩
      refine ⟨ngram s r i₀, ?_, hcard⟩
      intro j hj
      exact funext fun k ↦ (isApparentRepeat_iff s r p).mp happ j hj i₀ hi₀ k
    · rintro ⟨w, hsub, hcard⟩
      refine ⟨hcard, (isApparentRepeat_iff s r p).mpr fun i hi j hj k ↦ ?_⟩
      exact congrFun ((hsub hi).trans (hsub hj).symm) k
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.card_powersetCard, ngramCount_def]

/-- Hollerith frequency formula: `M_r = ∑ w, n_w * (n_w - 1) / 2`. -/
theorem apparentRepeats_eq_sum_choose_two {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] [Fintype α] (s : ZMod N → α) (r : ℕ) :
    apparentRepeats s r =
      ∑ w : Fin r → α, ngramCount s r w * (ngramCount s r w - 1) / 2 := by
  rw [apparentRepeats_eq_sum_choose_two_bin]
  exact Finset.sum_congr rfl fun w _ ↦ Nat.choose_two_right (ngramCount s r w)

/-! ### Left-maximal repeats, shift bijection, and second-difference inversion -/

private def shiftPair {N : ℕ} (p : Finset (ZMod N)) : Finset (ZMod N) :=
  p.image (· + 1)

private theorem shiftPair_injective (N : ℕ) :
    Function.Injective (shiftPair (N := N)) := by
  intro p q hpq
  ext x
  have h1 : x + 1 ∈ shiftPair p ↔ x + 1 ∈ shiftPair q := by rw [hpq]
  simp only [shiftPair, Finset.mem_image, add_left_inj, exists_eq_right] at h1
  exact h1

private theorem shiftPair_mem_distinctPairs {N : ℕ} [NeZero N] {p : Finset (ZMod N)}
    (hp : p ∈ distinctPairs N) : shiftPair p ∈ distinctPairs N := by
  rw [mem_distinctPairs] at hp ⊢
  rw [shiftPair, Finset.card_image_of_injective _ (add_left_injective 1), hp]

private theorem isApparentRepeat_succ_iff_shift {N : ℕ} {α : Type*}
    (s : ZMod N → α) (r : ℕ) (p : Finset (ZMod N)) :
    isApparentRepeat s (r + 1) p ↔
      isApparentRepeat s r (shiftPair p) ∧ ∀ i ∈ p, ∀ j ∈ p, s i = s j := by
  rw [isApparentRepeat_iff, isApparentRepeat_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi j hj ↦ by simpa using h i hi j hj ⟨0, Nat.succ_pos r⟩⟩
    intro i' hi' j' hj' k
    rcases Finset.mem_image.mp hi' with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
    have hk := h i hi j hj ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
    simpa [add_assoc, add_comm, add_left_comm] using hk
  · rintro ⟨hshift, h0⟩ i hi j hj k
    cases k using Fin.cases with
    | zero => simpa using h0 i hi j hj
    | succ k' =>
      have hk := hshift (i + 1) (Finset.mem_image_of_mem _ hi)
        (j + 1) (Finset.mem_image_of_mem _ hj) k'
      simpa [add_assoc, add_comm, add_left_comm] using hk

private theorem isApparentRepeat_succ_iff_right {N : ℕ} {α : Type*}
    (s : ZMod N → α) (r : ℕ) (p : Finset (ZMod N)) :
    isApparentRepeat s (r + 1) p ↔
      isApparentRepeat s r p ∧ ∀ i ∈ p, ∀ j ∈ p, s (i + r) = s (j + r) := by
  rw [isApparentRepeat_iff, isApparentRepeat_iff]
  constructor
  · intro h
    refine ⟨fun i hi j hj k ↦ h i hi j hj ⟨k.1, Nat.lt_succ_of_lt k.2⟩,
      fun i hi j hj ↦ h i hi j hj ⟨r, Nat.lt_succ_self r⟩⟩
  · rintro ⟨hr, hend⟩ i hi j hj k
    by_cases hk : k.1 < r
    · exact hr i hi j hj ⟨k.1, hk⟩
    · have hkr : k.1 = r := by omega
      simpa [hkr] using hend i hi j hj

private theorem apparentRepeats_eq_leftMaximal_add_succ {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) (r : ℕ) :
    apparentRepeats s r = leftMaximalCount s r + apparentRepeats s (r + 1) := by
  rw [apparentRepeats_def, leftMaximalCount_def, apparentRepeats_def]
  let A_r := (distinctPairs N).filter fun p ↦ isApparentRepeat s r p
  let A_succ := (distinctPairs N).filter fun p ↦ isApparentRepeat s (r + 1) p
  let L_r := (distinctPairs N).filter fun p ↦ isLeftMaximalRepeat s r p
  let B := A_succ.image (shiftPair (N := N))
  have hcardB : B.card = A_succ.card :=
    Finset.card_image_of_injective _ (shiftPair_injective N)
  have hdisj : Disjoint L_r B := by
    rw [Finset.disjoint_left]
    intro q hqL hqB
    rcases Finset.mem_filter.mp hqL with ⟨_, hqLM⟩
    rcases Finset.mem_image.mp hqB with ⟨p, hpS, rfl⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpD, hpA⟩
    rcases Finset.card_eq_two.mp (mem_distinctPairs.mp hpD) with ⟨i, j, hij, rfl⟩
    have hsij : s i = s j := ((isApparentRepeat_succ_iff_shift s r _).mp hpA).2
      i (Finset.mem_insert_self i {j}) j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hneq := ((isLeftMaximalRepeat_iff s r _).mp hqLM).2
      (i + 1) (Finset.mem_image_of_mem _ (Finset.mem_insert_self i {j}))
      (j + 1) (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
      (by intro h; exact hij (add_right_cancel h))
    simp only [add_sub_cancel_right] at hneq
    exact hneq hsij
  have hunion : A_r = L_r ∪ B := by
    ext q
    simp only [A_r, L_r, B, A_succ, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hqD, hqA⟩
      by_cases hlm : isLeftMaximalRepeat s r q
      · exact Or.inl ⟨hqD, hlm⟩
      · right
        refine ⟨q.image (· - 1), ⟨?_, ?_⟩, by ext x; simp [shiftPair, sub_eq_add_neg]⟩
        · rw [mem_distinctPairs] at hqD ⊢
          rw [Finset.card_image_of_injective _ (sub_left_injective (b := (1 : ZMod N))), hqD]
        · rw [isApparentRepeat_succ_iff_shift]
          have hsh : shiftPair (q.image (· - 1)) = q := by
            ext x; simp [shiftPair, sub_eq_add_neg]
          rw [hsh]
          refine ⟨hqA, ?_⟩
          rcases Finset.card_eq_two.mp (mem_distinctPairs.mp hqD) with ⟨a, b, hab, rfl⟩
          have hnot : ¬ ∀ i ∈ ({a, b} : Finset (ZMod N)), ∀ j ∈ ({a, b} : Finset (ZMod N)),
              i ≠ j → s (i - 1) ≠ s (j - 1) :=
            fun h ↦ hlm ((isLeftMaximalRepeat_iff s r {a, b}).mpr ⟨hqA, h⟩)
          push Not at hnot
          rcases hnot with ⟨i, hi, j, hj, hij, hseq⟩
          have heq_ab : s (a - 1) = s (b - 1) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
            rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
              first | exact absurd rfl hij | exact hseq | exact hseq.symm
          intro x hx y hy
          rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
            first | rfl | exact heq_ab | exact heq_ab.symm
    · rintro (⟨hqD, hqLM⟩ | ⟨p, ⟨hpD, hpA⟩, rfl⟩)
      · exact ⟨hqD, ((isLeftMaximalRepeat_iff s r q).mp hqLM).1⟩
      · exact ⟨shiftPair_mem_distinctPairs hpD,
          ((isApparentRepeat_succ_iff_shift s r p).mp hpA).1⟩
  change A_r.card = L_r.card + A_succ.card
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB]

private theorem leftMaximalCount_eq_actual_add_succ {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) (r : ℕ) :
    leftMaximalCount s r = actualRepeats s r + leftMaximalCount s (r + 1) := by
  rw [leftMaximalCount_def, actualRepeats_def, leftMaximalCount_def]
  let L_r := (distinctPairs N).filter fun p ↦ isLeftMaximalRepeat s r p
  let N_r := (distinctPairs N).filter fun p ↦ isActualRepeat s r p
  let L_succ := (distinctPairs N).filter fun p ↦ isLeftMaximalRepeat s (r + 1) p
  have hdisj : Disjoint N_r L_succ := by
    rw [Finset.disjoint_left]
    intro p hpN hpL
    rcases Finset.mem_filter.mp hpN with ⟨hpD, hpAct⟩
    rcases Finset.mem_filter.mp hpL with ⟨_, hpLM⟩
    rcases Finset.card_eq_two.mp (mem_distinctPairs.mp hpD) with ⟨i, j, hij, rfl⟩
    have hneq := (((isActualRepeat_iff s r _).mp hpAct).2
      i (Finset.mem_insert_self i {j})
      j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hij).2
    have heq := ((isApparentRepeat_succ_iff_right s r _).mp
      ((isLeftMaximalRepeat_iff s (r + 1) _).mp hpLM).1).2
      i (Finset.mem_insert_self i {j})
      j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    exact hneq heq
  have hunion : L_r = N_r ∪ L_succ := by
    ext p
    simp only [L_r, N_r, L_succ, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpD, hpLM⟩
      rcases (isLeftMaximalRepeat_iff s r p).mp hpLM with ⟨hpApp, hpLeft⟩
      rcases Finset.card_eq_two.mp (mem_distinctPairs.mp hpD) with ⟨a, b, hab, rfl⟩
      by_cases hright : s (a + r) = s (b + r)
      · right
        refine ⟨hpD, (isLeftMaximalRepeat_iff s (r + 1) {a, b}).mpr ⟨?_, hpLeft⟩⟩
        rw [isApparentRepeat_succ_iff_right]
        refine ⟨hpApp, fun i hi j hj ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | rfl | exact hright | exact hright.symm
      · left
        refine ⟨hpD, (isActualRepeat_iff s r {a, b}).mpr ⟨hpApp, fun i hi j hj hij ↦ ?_⟩⟩
        refine ⟨hpLeft i hi j hj hij, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | exact absurd rfl hij | exact hright | exact fun h ↦ hright h.symm
    · rintro (⟨hpD, hpAct⟩ | ⟨hpD, hpLM⟩)
      · rcases (isActualRepeat_iff s r p).mp hpAct with ⟨hpApp, hflank⟩
        exact ⟨hpD, (isLeftMaximalRepeat_iff s r p).mpr
          ⟨hpApp, fun i hi j hj hij ↦ (hflank i hi j hj hij).1⟩⟩
      · rcases (isLeftMaximalRepeat_iff s (r + 1) p).mp hpLM with ⟨hpApp, hpLeft⟩
        exact ⟨hpD, (isLeftMaximalRepeat_iff s r p).mpr
          ⟨((isApparentRepeat_succ_iff_right s r p).mp hpApp).1, hpLeft⟩⟩
  change L_r.card = N_r.card + L_succ.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- The apparent repeat counts `M_r` are antitone in `r`. -/
theorem apparentRepeats_antitone {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) : Antitone (apparentRepeats s) :=
  antitone_nat_of_succ_le fun r ↦ by
    have h := apparentRepeats_eq_leftMaximal_add_succ s r
    omega

/-- The number of left-maximal apparent `r`-gramme repeats equals `M_r - M_{r+1}`. -/
theorem card_leftMaximal_eq_sub {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) :
    leftMaximalCount s r = apparentRepeats s r - apparentRepeats s (r + 1) := by
  have h := apparentRepeats_eq_leftMaximal_add_succ s r
  omega

/-- The number of actual `r`-gramme repeats equals the first difference of left-maximal counts. -/
theorem actualRepeats_eq_sub_leftMaximal {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) :
    actualRepeats s r = leftMaximalCount s r - leftMaximalCount s (r + 1) := by
  have h := leftMaximalCount_eq_actual_add_succ s r
  omega

/-- Second-difference inversion in `ℕ`: `N_r + 2 * M_{r+1} = M_r + M_{r+2}`. -/
theorem actualRepeats_eq_second_diff_nat {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) :
    actualRepeats s r + 2 * apparentRepeats s (r + 1) =
      apparentRepeats s r + apparentRepeats s (r + 2) := by
  have h1 := apparentRepeats_eq_leftMaximal_add_succ s r
  have h2 := apparentRepeats_eq_leftMaximal_add_succ s (r + 1)
  have h3 := leftMaximalCount_eq_actual_add_succ s r
  have hidx : r + 1 + 1 = r + 2 := by omega
  rw [hidx] at h2
  omega

/-- Second-difference inversion in `ℤ`: `N_r = M_r - 2 * M_{r+1} + M_{r+2}`. -/
theorem actualRepeats_eq_second_diff_int {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) (r : ℕ) :
    (actualRepeats s r : ℤ) =
      (apparentRepeats s r : ℤ) - 2 * (apparentRepeats s (r + 1) : ℤ) +
        (apparentRepeats s (r + 2) : ℤ) := by
  have h := actualRepeats_eq_second_diff_nat s r
  omega

/-- No left-maximal repeat can have length `r ≥ N` on the `N`-circle. -/
theorem leftMaximalCount_eq_zero_of_ge {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) {r : ℕ} (hr : N ≤ r) : leftMaximalCount s r = 0 := by
  rw [leftMaximalCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hlm
  rcases Finset.card_eq_two.mp (mem_distinctPairs.mp hp) with ⟨i, j, hij, rfl⟩
  rcases (isLeftMaximalRepeat_iff s r {i, j}).mp hlm with ⟨happ, hleft⟩
  have hNpos : 0 < N := NeZero.pos N
  have hcast : ((N - 1 : ℕ) : ZMod N) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), ZMod.natCast_self, zero_sub, Nat.cast_one]
  have hmatch := (isApparentRepeat_iff s r {i, j}).mp happ
    i (Finset.mem_insert_self i {j})
    j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    ⟨N - 1, by omega⟩
  rw [hcast, ← sub_eq_add_neg, ← sub_eq_add_neg] at hmatch
  exact hleft i (Finset.mem_insert_self i {j})
    j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) hij hmatch

/-- No actual repeat can have length `r ≥ N` on the `N`-circle. -/
theorem actualRepeats_eq_zero_of_ge {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) {r : ℕ} (hr : N ≤ r) : actualRepeats s r = 0 := by
  have h := leftMaximalCount_eq_actual_add_succ s r
  have hz := leftMaximalCount_eq_zero_of_ge s hr
  omega

private theorem leftMaximalCount_eq_sum_actualRepeats_add {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) (r m : ℕ) :
    leftMaximalCount s r =
      leftMaximalCount s (r + m) + ∑ k ∈ Finset.range m, actualRepeats s (r + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have h := leftMaximalCount_eq_actual_add_succ s (r + m)
    have hidx : r + (m + 1) = r + m + 1 := by omega
    rw [hidx]
    omega

private theorem leftMaximalCount_eq_sum_actualRepeats {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) (r : ℕ) :
    leftMaximalCount s r = ∑ k ∈ Finset.range (N - r), actualRepeats s (r + k) := by
  by_cases hr : r ≤ N
  · have h := leftMaximalCount_eq_sum_actualRepeats_add s r (N - r)
    rw [Nat.add_sub_cancel' hr, leftMaximalCount_eq_zero_of_ge s le_rfl, zero_add] at h
    exact h
  · have hge : N ≤ r := by omega
    rw [Nat.sub_eq_zero_of_le hge, Finset.range_zero, Finset.sum_empty]
    exact leftMaximalCount_eq_zero_of_ge s hge

/-- First difference of apparent repeat counts as a tail sum of actual repeat counts:
`M_r - M_{r+1} = ∑_{k < N - r} N_{r+k}`. -/
theorem apparentRepeats_sub_succ_eq_sum_actualRepeats {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) (r : ℕ) :
    apparentRepeats s r - apparentRepeats s (r + 1) =
      ∑ k ∈ Finset.range (N - r), actualRepeats s (r + k) := by
  rw [← card_leftMaximal_eq_sub, leftMaximalCount_eq_sum_actualRepeats]

private theorem apparentRepeats_eq_of_ge {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) {r : ℕ} (hr : N ≤ r) : apparentRepeats s r = apparentRepeats s N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := apparentRepeats_eq_leftMaximal_add_succ s (N + m)
    have h2 := leftMaximalCount_eq_zero_of_ge s (Nat.le_add_right N m)
    rw [← add_assoc]
    omega

/-- General decomposition of apparent repeat counts into periodic tail `M_N` plus weighted actual
repeat counts: `M_r = M_N + ∑_{k < N - r} (k + 1) * N_{r+k}`. -/
theorem apparentRepeats_eq_apparentRepeats_N_add_sum_actualRepeats {N : ℕ} [NeZero N]
    {α : Type*} [DecidableEq α] (s : ZMod N → α) (r : ℕ) :
    apparentRepeats s r =
      apparentRepeats s N + ∑ k ∈ Finset.range (N - r), (k + 1) * actualRepeats s (r + k) := by
  by_cases hr : r ≤ N
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hr
    induction m generalizing r with
    | zero =>
      have hrN : r = N := by omega
      subst hrN
      simp
    | succ m ih =>
      have hih := ih (r + 1) (by omega) (by omega)
      have hstep := apparentRepeats_eq_leftMaximal_add_succ s r
      have hlm := leftMaximalCount_eq_sum_actualRepeats s r
      have hsub : N - r = m + 1 := by omega
      have hsub1 : N - (r + 1) = m := by omega
      rw [hstep, hlm, hih, hsub, hsub1]
      rw [Finset.sum_range_succ' (fun k ↦ actualRepeats s (r + k)) m]
      rw [Finset.sum_range_succ' (fun k ↦ (k + 1) * actualRepeats s (r + k)) m]
      have hcomb :
          ∑ k ∈ Finset.range m, actualRepeats s (r + (k + 1)) +
              ∑ k ∈ Finset.range m, (k + 1) * actualRepeats s (r + 1 + k) =
            ∑ k ∈ Finset.range m, (k + 1 + 1) * actualRepeats s (r + (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx : r + 1 + k = r + (k + 1) := by omega
        rw [hidx]
        ring
      simp only [add_zero, zero_add, one_mul]
      linarith
  · have hge : N ≤ r := by omega
    rw [Nat.sub_eq_zero_of_le hge, Finset.range_zero, Finset.sum_empty, add_zero]
    exact apparentRepeats_eq_of_ge s hge

/-! ### Aperiodic circular text and urn card counts -/

/-- A circular text `s : ZMod N → α` is aperiodic if no nonzero rotation preserves `s`. -/
def IsAperiodicCircle {N : ℕ} {α : Type*} (s : ZMod N → α) : Prop :=
  ∀ d : ZMod N, d ≠ 0 → ∃ i : ZMod N, s i ≠ s (i + d)

theorem IsAperiodicCircle_iff {N : ℕ} {α : Type*} (s : ZMod N → α) :
    IsAperiodicCircle s ↔ ∀ d : ZMod N, d ≠ 0 → ∃ i : ZMod N, s i ≠ s (i + d) := by
  rfl

/-- An aperiodic circular text has no full-circle apparent repeat (`M_N = 0`). -/
theorem IsAperiodicCircle.apparentRepeats_N_eq_zero {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] {s : ZMod N → α} (hs : IsAperiodicCircle s) :
    apparentRepeats s N = 0 := by
  rw [apparentRepeats_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp happ
  rcases Finset.card_eq_two.mp (mem_distinctPairs.mp hp) with ⟨i, j, hij, rfl⟩
  rcases (IsAperiodicCircle_iff s).mp hs (j - i) (sub_ne_zero.mpr hij.symm) with ⟨x, hx⟩
  set k : ℕ := (x - i).val
  have hmatch := (isApparentRepeat_iff s N {i, j}).mp happ
    i (Finset.mem_insert_self i {j})
    j (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    ⟨k, ZMod.val_lt (x - i)⟩
  have h1 : i + (k : ZMod N) = x := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have h2 : j + (k : ZMod N) = x + (j - i) := by rw [ZMod.natCast_zmod_val]; ring
  rw [h1, h2] at hmatch
  exact hx hmatch

/-- For an aperiodic circular text, `M_r = ∑_{k < N - r} (k + 1) * N_{r+k}`. -/
theorem IsAperiodicCircle.apparentRepeats_eq_sum_mul_actualRepeats {N : ℕ} [NeZero N]
    {α : Type*} [DecidableEq α] {s : ZMod N → α} (hs : IsAperiodicCircle s) (r : ℕ) :
    apparentRepeats s r =
      ∑ k ∈ Finset.range (N - r), (k + 1) * actualRepeats s (r + k) := by
  rw [apparentRepeats_eq_apparentRepeats_N_add_sum_actualRepeats,
    hs.apparentRepeats_N_eq_zero, zero_add]

/-- Reindexed form of the repeat expansion: `M_r = ∑ m ∈ Ico r N, (m - r + 1) * N_m`, showing
that every actual `m`-gramme repeat (`r ≤ m < N`) contributes `m - r + 1` apparent
`r`-grammes. -/
theorem IsAperiodicCircle.apparentRepeats_eq_sum_Ico {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] {s : ZMod N → α} (hs : IsAperiodicCircle s) (r : ℕ) :
    apparentRepeats s r =
      ∑ m ∈ Finset.Ico r N, (m - r + 1) * actualRepeats s m := by
  rw [hs.apparentRepeats_eq_sum_mul_actualRepeats]
  refine Finset.sum_nbij (fun k ↦ r + k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    omega
  · intro k₁ _ k₂ _ h
    dsimp only at h
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Ico] at hm
    refine ⟨m - r, ?_, by dsimp only; omega⟩
    rw [Finset.mem_coe, Finset.mem_range]
    omega
  · intro k _
    rw [Nat.add_sub_cancel_left]

/-- Heptagramme example: in the expansion of apparent tetragrammes (`r = 4`), each actual
heptagramme (`m = 7`) contributes `7 - 4 + 1 = 4` apparent tetragrammes. -/
theorem heptagramme_contribution_to_tetragramme {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] {s : ZMod N → α} (hs : IsAperiodicCircle s) (hN : 7 < N) :
    apparentRepeats s 4 =
      4 * actualRepeats s 7 +
        ∑ m ∈ (Finset.Ico 4 N).erase 7, (m - 4 + 1) * actualRepeats s m := by
  rw [hs.apparentRepeats_eq_sum_Ico 4]
  have hmem : (7 : ℕ) ∈ Finset.Ico 4 N := Finset.mem_Ico.mpr ⟨by omega, hN⟩
  rw [← Finset.add_sum_erase _ _ hmem]

/-- The total number of urn cards produced by all circular comparisons: unordered distinct pairs
at which the compared letters disagree. -/
def totalCircularCards {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α] (s : ZMod N → α) : ℕ :=
  ((distinctPairs N).filter fun p ↦ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s i ≠ s j).card

theorem totalCircularCards_def {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) :
    totalCircularCards s =
      ((distinctPairs N).filter fun p ↦ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s i ≠ s j).card := by
  rfl

private theorem totalCircularCards_eq_leftMaximal_zero {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) :
    totalCircularCards s = leftMaximalCount s 0 := by
  rw [totalCircularCards_def, leftMaximalCount_def]
  let C := (distinctPairs N).filter fun p ↦ ∀ i ∈ p, ∀ j ∈ p, i ≠ j → s i ≠ s j
  let L0 := (distinctPairs N).filter fun p ↦ isLeftMaximalRepeat s 0 p
  have himg : C.image (shiftPair (N := N)) = L0 := by
    ext q
    simp only [C, L0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpD, hpNeq⟩, rfl⟩
      refine ⟨shiftPair_mem_distinctPairs hpD, (isLeftMaximalRepeat_iff s 0 _).mpr ?_⟩
      refine ⟨isApparentRepeat_zero s _, fun i' hi' j' hj' hij' ↦ ?_⟩
      rcases Finset.mem_image.mp hi' with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
      simp only [add_sub_cancel_right]
      exact hpNeq i hi j hj (fun h ↦ hij' (congrArg (· + 1) h))
    · rintro ⟨hqD, hqLM⟩
      refine ⟨q.image (· - 1), ⟨?_, ?_⟩, by ext x; simp [shiftPair, sub_eq_add_neg]⟩
      · rw [mem_distinctPairs] at hqD ⊢
        rw [Finset.card_image_of_injective _ (sub_left_injective (b := (1 : ZMod N))), hqD]
      · intro i hi j hj hij
        rcases Finset.mem_image.mp hi with ⟨i', hi', rfl⟩
        rcases Finset.mem_image.mp hj with ⟨j', hj', rfl⟩
        exact ((isLeftMaximalRepeat_iff s 0 q).mp hqLM).2 i' hi' j' hj'
          (fun h ↦ hij (congrArg (· - 1) h))
  change C.card = L0.card
  rw [← himg, Finset.card_image_of_injective _ (shiftPair_injective N)]

/-- The total number of circular urn cards is `N * (N - 1) / 2 - M_1`. -/
theorem totalCircularCards_eq_overlap_sub_M1 {N : ℕ} [NeZero N] {α : Type*} [DecidableEq α]
    (s : ZMod N → α) :
    totalCircularCards s = N * (N - 1) / 2 - apparentRepeats s 1 := by
  rw [totalCircularCards_eq_leftMaximal_zero, card_leftMaximal_eq_sub, apparentRepeats_zero]

/-- For an aperiodic circular text, the total number of urn cards is
`N * (N - 1) / 2 - ∑_{r=1}^{N-1} r * N_r`. -/
theorem IsAperiodicCircle.totalCircularCards_eq {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] {s : ZMod N → α} (hs : IsAperiodicCircle s) :
    totalCircularCards s =
      N * (N - 1) / 2 - ∑ r ∈ Finset.Icc 1 (N - 1), r * actualRepeats s r := by
  rw [totalCircularCards_eq_overlap_sub_M1, hs.apparentRepeats_eq_sum_Ico 1]
  have hIco : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    have hNpos : 0 < N := NeZero.pos N
    omega
  rw [hIco]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hsub : r - 1 + 1 = r := by omega
  rw [hsub]

/-- The total number of circular urn cards decomposes into `no repeat` (`N_0`) plus all actual
`r`-gramme repeats (`1 ≤ r < N`). -/
theorem totalCircularCards_eq_sum_actualRepeats_zero {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] (s : ZMod N → α) :
    totalCircularCards s = ∑ r ∈ Finset.range N, actualRepeats s r := by
  rw [totalCircularCards_eq_leftMaximal_zero, leftMaximalCount_eq_sum_actualRepeats]
  simp

/-- For an aperiodic circular text, the number of `no repeat` cards `N_0` satisfies
`N_0 = N * (N - 1) / 2 - ∑_{r=1}^{N-1} (r + 1) * N_r`. -/
theorem IsAperiodicCircle.noRepeatCards_eq {N : ℕ} [NeZero N] {α : Type*}
    [DecidableEq α] {s : ZMod N → α} (hs : IsAperiodicCircle s) :
    actualRepeats s 0 =
      N * (N - 1) / 2 - ∑ r ∈ Finset.Icc 1 (N - 1), (r + 1) * actualRepeats s r := by
  have hNpos : 0 < N := NeZero.pos N
  have hcards := totalCircularCards_eq_sum_actualRepeats_zero s
  have hrange :
      ∑ r ∈ Finset.range N, actualRepeats s r =
        actualRepeats s 0 + ∑ r ∈ Finset.Icc 1 (N - 1), actualRepeats s r := by
    have hrange_eq : Finset.range N = Finset.range ((N - 1) + 1) := by congr 1; omega
    rw [hrange_eq, Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      dsimp only at h
      omega
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_Icc] at hr
      refine ⟨r - 1, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_range]
      omega
    · intro k _
      rfl
  have htot := hs.totalCircularCards_eq
  have hM1le :
      ∑ r ∈ Finset.Icc 1 (N - 1), r * actualRepeats s r ≤ N * (N - 1) / 2 := by
    have hM1 : apparentRepeats s 1 = ∑ r ∈ Finset.Icc 1 (N - 1), r * actualRepeats s r := by
      rw [hs.apparentRepeats_eq_sum_Ico 1]
      have hIco : Finset.Ico 1 N = Finset.Icc 1 (N - 1) := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [hIco]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hsub : r - 1 + 1 = r := by omega
      rw [hsub]
    rw [← hM1, ← apparentRepeats_zero s]
    exact apparentRepeats_antitone s (by omega : 0 ≤ 1)
  have hsum_split :
      ∑ r ∈ Finset.Icc 1 (N - 1), (r + 1) * actualRepeats s r =
        ∑ r ∈ Finset.Icc 1 (N - 1), r * actualRepeats s r +
          ∑ r ∈ Finset.Icc 1 (N - 1), actualRepeats s r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  omega

/-- Non-vacuity witness: an explicit aperiodic circular text of length `5` over a 26-letter
alphabet. -/
theorem exists_aperiodicCircle : ∃ s : ZMod 5 → Fin 26, IsAperiodicCircle s := by
  refine ⟨fun i ↦ if i = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  intro d hd
  refine ⟨0, ?_⟩
  simp [hd]

/-! ### Hatted material urn derivation -/

/-- Apparent `r`-gramme expectation `T * (1 / 26)^r` for hatted (uniform 26-letter) material
with total overlap `T`. -/
noncomputable def hattedApparent (T : ℝ) (r : ℕ) : ℝ :=
  T * (1 / 26 : ℝ) ^ r

theorem hattedApparent_def :
    hattedApparent = fun (T : ℝ) (r : ℕ) ↦ T * (1 / 26 : ℝ) ^ r := by
  rfl

@[simp]
theorem hattedApparent_apply (T : ℝ) (r : ℕ) :
    hattedApparent T r = T * (1 / 26 : ℝ) ^ r := by
  rfl

/-- Actual `r`-gramme expectation derived by second differencing of `hattedApparent`. -/
noncomputable def hattedActual (T : ℝ) (r : ℕ) : ℝ :=
  hattedApparent T r - 2 * hattedApparent T (r + 1) + hattedApparent T (r + 2)

theorem hattedActual_def :
    hattedActual = fun (T : ℝ) (r : ℕ) ↦
      hattedApparent T r - 2 * hattedApparent T (r + 1) + hattedApparent T (r + 2) := by
  rfl

@[simp]
theorem hattedActual_apply (T : ℝ) (r : ℕ) :
    hattedActual T r =
      hattedApparent T r - 2 * hattedApparent T (r + 1) + hattedApparent T (r + 2) := by
  rfl

/-- Closed form of `hattedActual`: `T * (25 ^ 2 / 26 ^ (r + 2))`. -/
theorem hattedActual_eq (T : ℝ) (r : ℕ) :
    hattedActual T r = T * (25 ^ 2 / (26 : ℝ) ^ (r + 2)) := by
  simp only [hattedActual_apply, hattedApparent_apply, one_div_pow]
  field_simp
  ring

/-- Weighted sum of positive-length actual repeats in hatted material:
`∑_{r=1}^∞ r * N_r = T / 26`. -/
theorem tsum_mul_hattedActual (T : ℝ) :
    ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * hattedActual T (r + 1) = T / 26 := by
  have hnorm : ‖(1 / 26 : ℝ)‖ < 1 := by norm_num
  have hsum : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 / 26 : ℝ) ^ n)
      ((1 / 26 : ℝ) / (1 - (1 / 26 : ℝ)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hshift :
      HasSum (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * (1 / 26 : ℝ) ^ (r + 1))
        ((1 / 26 : ℝ) / (1 - (1 / 26 : ℝ)) ^ 2) := by
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * (1 / 26 : ℝ) ^ n) 1).mpr hsum
    simpa using h0
  have hmul :
      HasSum (fun r : ℕ ↦
        (T * (25 : ℝ) ^ 2 / (26 : ℝ) ^ 2) *
          (((r + 1 : ℕ) : ℝ) * (1 / 26 : ℝ) ^ (r + 1)))
        ((T * (25 : ℝ) ^ 2 / (26 : ℝ) ^ 2) * ((1 / 26 : ℝ) / (1 - (1 / 26 : ℝ)) ^ 2)) :=
    hshift.mul_left _
  have hcongr :
      (fun r : ℕ ↦ ((r + 1 : ℕ) : ℝ) * hattedActual T (r + 1)) =
        fun r : ℕ ↦
          (T * (25 : ℝ) ^ 2 / (26 : ℝ) ^ 2) *
            (((r + 1 : ℕ) : ℝ) * (1 / 26 : ℝ) ^ (r + 1)) := by
    funext r
    rw [hattedActual_eq]
    simp only [one_div_pow]
    field_simp
    ring
  rw [hcongr, hmul.tsum_eq]
  ring

/-- Total expected urn cards in hatted material:
`T - ∑_{r=1}^∞ r * N_r = T * (25 / 26)`. -/
theorem hattedTotalCards_eq (T : ℝ) :
    T - ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * hattedActual T (r + 1) = T * (25 / 26) := by
  rw [tsum_mul_hattedActual]
  ring

/-- In hatted material with nonzero total overlap `T`, the proportion of `r`-gramme cards in the
urn is `25 / 26^(r + 1)`. -/
theorem hatted_rgramme_proportion {T : ℝ} (hT : T ≠ 0) (r : ℕ) :
    hattedActual T r / (T * (25 / 26)) = 25 / (26 : ℝ) ^ (r + 1) := by
  rw [hattedActual_eq]
  field_simp [hT]
  ring

/-- In hatted material, the proportion of `no repeat` cards is
`1 - ∑_{r=1}^∞ 25 / 26^(r + 1) = 25 / 26`. -/
theorem hatted_noRepeat_proportion :
    1 - ∑' r : ℕ, (25 / (26 : ℝ) ^ (r + 2)) = 25 / 26 := by
  have hgeom : HasSum (fun r : ℕ ↦ (1 / 26 : ℝ) ^ r) (1 - (1 / 26 : ℝ))⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul :
      HasSum (fun r : ℕ ↦ (25 / (26 : ℝ) ^ 2) * (1 / 26 : ℝ) ^ r)
        ((25 / (26 : ℝ) ^ 2) * (1 - (1 / 26 : ℝ))⁻¹) :=
    hgeom.mul_left _
  have hcongr :
      (fun r : ℕ ↦ (25 / (26 : ℝ) ^ (r + 2))) =
        fun r : ℕ ↦ (25 / (26 : ℝ) ^ 2) * (1 / 26 : ℝ) ^ r := by
    funext r
    simp only [one_div_pow]
    field_simp
    ring
  rw [hcongr, hmul.tsum_eq]
  norm_num

end Papers.arxiv_1505_04715

end
