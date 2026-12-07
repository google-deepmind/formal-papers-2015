module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Taylor, "Alan M. Turing: The
   Applications of Probability to Cryptography", arXiv:1505.04714 (v2),
   https://arxiv.org/abs/1505.04714. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs

/-!
# Generating-Function Distribution for the Letter Subtractor Problem

Formalizes Chapter 2, Section 2.2 (*A letter subtractor problem*) of Alan M. Turing's
*The Applications of Probability to Cryptography* (`arXiv:1505.04714v2`):

- Three superimposed Vigenère substitutions of periods `91`, `95`, and `99` have overall period
  `lcm(91, 95, 99) = 91 * 95 * 99 = 855855`.
- Each component contributes an independent uniform slide in `{0, 1, ..., 9}`. The generating
  polynomial `f(X) = (1 + X + ... + X^9)^3` satisfies `(1 - X)^3 * f(X) = (1 - X^10)^3`.
- The coefficient `C_n = [X^n] f(X)` counts the triples `(m₁, m₂, m₃) ∈ {0, ..., 9}^3` with
  `m₁ + m₂ + m₃ = n`, admits Turing's alternating binomial closed form, is symmetric under
  `n ↦ 27 - n`, sums to `1000`, and determines the exact modulo-`26` slide distribution and
  Bayes factors `26 * C_{s mod 26} / 1000`.

## Main declarations

- `Papers.arxiv_1505_04714.subtractorPeriod_eq`: `Nat.lcm (Nat.lcm 91 95) 99 = 91 * 95 * 99`.
- `Papers.arxiv_1505_04714.subtractorGenPoly`: the generating polynomial `(∑ k ∈ Finset.range 10,
  Polynomial.X ^ k) ^ 3 : Polynomial ℤ`.
- `Papers.arxiv_1505_04714.one_sub_X_cubed_mul_subtractorGenPoly`: the rational generating
  identity `(1 - X) ^ 3 * f(X) = (1 - X ^ 10) ^ 3`.
- `Papers.arxiv_1505_04714.subtractorSlideCount`: the count `C_n` of triples in `{0,...,9}^3`
  summing to `n`.
- `Papers.arxiv_1505_04714.subtractorSlideCount_eq_coeff`: `(subtractorSlideCount n : ℤ) =
  subtractorGenPoly.coeff n`.
- `Papers.arxiv_1505_04714.subtractorSlideCount_eq_closedForm`: closed-form alternating binomial
  formula for `subtractorSlideCount n`.
- `Papers.arxiv_1505_04714.subtractorResidueCount`: count of triples whose sum is congruent to `r`
  modulo `26`.

## Source correspondence

- `ApplicationsOfProbability.tex` Chapter 2, Section 2.2 (lines 418–533).
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_1505_04714

/-- The three component periods `91`, `95`, and `99` are pairwise coprime, so the superimposed
cipher has exact period `91 * 95 * 99 = 855855`. -/
theorem subtractorPeriod_eq : Nat.lcm (Nat.lcm 91 95) 99 = 91 * 95 * 99 := by
  decide

/-- The generating polynomial `f(X) = (1 + X + X^2 + ... + X^9)^3` over `ℤ`. -/
noncomputable def subtractorGenPoly : Polynomial ℤ :=
  (∑ k ∈ Finset.range 10, (X : Polynomial ℤ) ^ k) ^ 3

/-- Algebraic identity `(1 - X)^3 * f(X) = (1 - X^10)^3 = 1 - 3 X^10 + 3 X^20 - X^30`. -/
theorem one_sub_X_cubed_mul_subtractorGenPoly :
    ((1 : Polynomial ℤ) - X) ^ 3 * subtractorGenPoly =
      1 - 3 * X ^ 10 + 3 * X ^ 20 - X ^ 30 := by
  unfold subtractorGenPoly
  have hgeom : ((1 : Polynomial ℤ) - X) * (∑ k ∈ Finset.range 10, (X : Polynomial ℤ) ^ k) =
      1 - X ^ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  calc
    ((1 : Polynomial ℤ) - X) ^ 3 * (∑ k ∈ Finset.range 10, (X : Polynomial ℤ) ^ k) ^ 3
      = (((1 : Polynomial ℤ) - X) * (∑ k ∈ Finset.range 10, (X : Polynomial ℤ) ^ k)) ^ 3 := by
        rw [← mul_pow]
    _ = ((1 : Polynomial ℤ) - X ^ 10) ^ 3 := by rw [hgeom]
    _ = 1 - 3 * X ^ 10 + 3 * X ^ 20 - X ^ 30 := by ring

/-- The number of triples `(m₁, m₂, m₃) ∈ {0, ..., 9}^3` with `m₁ + m₂ + m₃ = n`. -/
def subtractorSlideCount (n : ℕ) : ℕ :=
  ((Finset.range 10 ×ˢ Finset.range 10 ×ˢ Finset.range 10).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = n)).card

/-- Fast two-variable formula for `subtractorSlideCount n` summing over `(a, b) ∈ {0,...,9}^2`. -/
private def fastSlideCount (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10,
    if a + b ≤ n ∧ n - a - b < 10 then 1 else 0

private lemma subtractorSlideCount_eq_fast (n : ℕ) :
    subtractorSlideCount n = fastSlideCount n := by
  unfold subtractorSlideCount fastSlideCount
  rw [Finset.card_filter]
  simp_rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : a + b ≤ n ∧ n - a - b < 10
  · simp only [h, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (n - a - b)]
    · have heq : a + b + (n - a - b) = n := by omega
      simp [heq]
    · intro c _ hc
      have hne : a + b + c ≠ n := by omega
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr h.2))
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro c hc
    have hc' := Finset.mem_range.mp hc
    have hne : a + b + c ≠ n := by omega
    simp [hne]

/-- Closed-form alternating binomial expression for the coefficient `[X^n] f(X)`:
`C(n + 2, 2) - 3 C(n - 8, 2) + 3 C(n - 18, 2) - C(n - 28, 2)` (with `C(m, 2) = 0` for `m < 2`). -/
def subtractorClosedForm (n : ℕ) : ℤ :=
  (Nat.choose (n + 2) 2 : ℤ)
    - 3 * (Nat.choose (n - 8) 2 : ℤ)
    + 3 * (Nat.choose (n - 18) 2 : ℤ)
    - (Nat.choose (n - 28) 2 : ℤ)

private lemma coeff_single_factor (k : ℕ) :
    (∑ i ∈ Finset.range 10, (X : Polynomial ℤ) ^ i).coeff k = if k < 10 then 1 else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_zero, coeff_X_pow]
  split_ifs <;> omega

/-- The coefficient `[X^n] f(X)` equals `subtractorSlideCount n`. -/
theorem subtractorSlideCount_eq_coeff (n : ℕ) :
    (subtractorSlideCount n : ℤ) = subtractorGenPoly.coeff n := by
  unfold subtractorSlideCount subtractorGenPoly
  set P : Polynomial ℤ := ∑ k ∈ Finset.range 10, (X : Polynomial ℤ) ^ k
  have hpow : P ^ 3 = P * (P * P) := by ring
  rw [hpow, coeff_mul]
  have hcard :
      (((Finset.range 10 ×ˢ Finset.range 10 ×ˢ Finset.range 10).filter
        (fun t ↦ t.1 + t.2.1 + t.2.2 = n)).card : ℤ) =
      ∑ ab ∈ Finset.antidiagonal n,
        (if ab.1 < 10 then (1 : ℤ) else 0) *
          ∑ cd ∈ Finset.antidiagonal ab.2,
            (if cd.1 < 10 then (1 : ℤ) else 0) * (if cd.2 < 10 then (1 : ℤ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    have hsplit : ∀ x : ℕ × ℕ × ℕ,
        (if x.1 + x.2.1 + x.2.2 = n then (1 : ℤ) else 0) =
        ∑ ab ∈ Finset.antidiagonal n,
          (if x.1 = ab.1 then (1 : ℤ) else 0) *
            ∑ cd ∈ Finset.antidiagonal ab.2,
              (if x.2.1 = cd.1 then (1 : ℤ) else 0) *
                (if x.2.2 = cd.2 then (1 : ℤ) else 0) := by
      intro ⟨a, b, c⟩
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        (if a = i then (1 : ℤ) else 0) *
          ∑ cd ∈ Finset.antidiagonal j,
            (if b = cd.1 then (1 : ℤ) else 0) * (if c = cd.2 then (1 : ℤ) else 0))]
      by_cases ha : a ≤ n
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
            (if b = i then (1 : ℤ) else 0) * (if c = j then (1 : ℤ) else 0))]
          by_cases hb : b ≤ n - a
          · rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, one_mul]
              by_cases hc : c = n - a - b
              · subst hc
                have habc : a + b + (n - a - b) = n := by omega
                simp [habc]
              · have habc : a + b + c ≠ n := by omega
                simp [hc, habc]
            · intro i _ hib
              simp [hib.symm]
            · intro hb'
              exfalso
              apply hb'
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
          · have habc : a + b + c ≠ n := by omega
            simp only [habc, ↓reduceIte]
            symm
            apply Finset.sum_eq_zero
            intro i hi
            have hib : b ≠ i := by
              have hi' := Finset.mem_range.mp hi
              omega
            simp [hib]
        · intro i _ hia
          simp [hia.symm]
        · intro ha'
          exfalso
          apply ha'
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le ha)
      · have habc : a + b + c ≠ n := by omega
        simp only [habc, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        have hia : a ≠ i := by
          have hi' := Finset.mem_range.mp hi
          omega
        simp [hia]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun cd _ ↦ ?_
    have h1 : ∑ x ∈ Finset.range 10 ×ˢ Finset.range 10 ×ˢ Finset.range 10,
        (if x.1 = ab.1 then (1 : ℤ) else 0) *
          ((if x.2.1 = cd.1 then (1 : ℤ) else 0) * (if x.2.2 = cd.2 then (1 : ℤ) else 0)) =
        (∑ a ∈ Finset.range 10, if a = ab.1 then (1 : ℤ) else 0) *
          ((∑ b ∈ Finset.range 10, if b = cd.1 then (1 : ℤ) else 0) *
            (∑ c ∈ Finset.range 10, if c = cd.2 then (1 : ℤ) else 0)) := by
      simp_rw [Finset.sum_product]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1]
    have hsum10 : ∀ m : ℕ, (∑ k ∈ Finset.range 10, if k = m then (1 : ℤ) else 0) =
        if m < 10 then 1 else 0 := by
      intro m
      by_cases hm : m < 10
      · rw [Finset.sum_eq_single m]
        · simp [hm]
        · intro k _ hkm
          simp [hkm]
        · intro hm'
          exact False.elim (hm' (Finset.mem_range.mpr hm))
      · simp only [hm, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k hk
        have hkm : k ≠ m := by
          have hk' := Finset.mem_range.mp hk
          omega
        simp [hkm]
    rw [hsum10 ab.1, hsum10 cd.1, hsum10 cd.2]
  rw [hcard]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_single_factor ab.1, coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun cd _ ↦ ?_
  rw [coeff_single_factor cd.1, coeff_single_factor cd.2]

private lemma fastSlideCount_table :
    List.map fastSlideCount (List.range 28) =
      [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 63, 69, 73, 75,
       75, 73, 69, 63, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1] := by
  decide

/-- The 28 nonzero coefficients `C_0, C_1, ..., C_{27}` of `f(X)` match Turing's table
`(1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 63, 69, 73, 75, 75, 73, 69, 63, 55, 45, 36, 28, 21, 15,
10, 6, 3, 1)`. -/
theorem subtractorSlideCount_table :
    List.map subtractorSlideCount (List.range 28) =
      [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 63, 69, 73, 75,
       75, 73, 69, 63, 55, 45, 36, 28, 21, 15, 10, 6, 3, 1] := by
  have hfn : subtractorSlideCount = fastSlideCount := funext subtractorSlideCount_eq_fast
  rw [hfn]
  exact fastSlideCount_table

/-- Every slide total `n ≥ 28` has coefficient `0`. -/
lemma subtractorSlideCount_eq_zero_of_ge {n : ℕ} (hn : 28 ≤ n) :
    subtractorSlideCount n = 0 := by
  unfold subtractorSlideCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  simp only [Finset.mem_product, Finset.mem_range] at ht
  omega

private lemma two_mul_choose_two (m : ℕ) :
    2 * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  have hdvd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  have hnat : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' hdvd
  have hint : ((2 * Nat.choose m 2 : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) :=
    congrArg Nat.cast hnat
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    push_cast [Nat.cast_sub hm1] at hint
    exact hint

private lemma fastSlideCount_eq_closedForm_lt28 :
    ∀ n ∈ List.range 28, (fastSlideCount n : ℤ) = subtractorClosedForm n := by
  decide

/-- Closed-form binomial identity `subtractorSlideCount n = subtractorClosedForm n` for all `n`. -/
theorem subtractorSlideCount_eq_closedForm (n : ℕ) :
    (subtractorSlideCount n : ℤ) = subtractorClosedForm n := by
  by_cases hn : n < 28
  · rw [subtractorSlideCount_eq_fast]
    exact fastSlideCount_eq_closedForm_lt28 n (List.mem_range.mpr hn)
  · have hge : 28 ≤ n := Nat.not_lt.mp hn
    rw [subtractorSlideCount_eq_zero_of_ge hge]
    suffices h2 : 2 * subtractorClosedForm n = 0 by omega
    unfold subtractorClosedForm
    have h1 := two_mul_choose_two (n + 2)
    have h2 := two_mul_choose_two (n - 8)
    have h3 := two_mul_choose_two (n - 18)
    have h4 := two_mul_choose_two (n - 28)
    have hs1 : ((n - 8 : ℕ) : ℤ) = (n : ℤ) - 8 := Nat.cast_sub (by omega)
    have hs2 : ((n - 18 : ℕ) : ℤ) = (n : ℤ) - 18 := Nat.cast_sub (by omega)
    have hs3 : ((n - 28 : ℕ) : ℤ) = (n : ℤ) - 28 := Nat.cast_sub (by omega)
    push_cast at h1
    rw [hs1] at h2
    rw [hs2] at h3
    rw [hs3] at h4
    linarith

/-- Symmetry of the slide distribution: `C_{27 - n} = C_n` for all `n ≤ 27`. -/
theorem subtractorSlideCount_symm {n : ℕ} (hn : n ≤ 27) :
    subtractorSlideCount (27 - n) = subtractorSlideCount n := by
  rw [subtractorSlideCount_eq_fast, subtractorSlideCount_eq_fast]
  have hmem : n ∈ List.range 28 := List.mem_range.mpr (by omega)
  revert n
  decide

/-- The total count of slide triples across `0 ≤ n ≤ 27` is `1000`. -/
theorem subtractorSlideCount_sum :
    ∑ n ∈ Finset.range 28, subtractorSlideCount n = 1000 := by
  simp_rw [subtractorSlideCount_eq_fast]
  decide

/-- Number of slide triples `(m₁, m₂, m₃) ∈ {0, ..., 9}^3` whose sum has remainder `r` modulo
`26`. -/
def subtractorResidueCount (r : ℕ) : ℕ :=
  ((Finset.range 10 ×ˢ Finset.range 10 ×ˢ Finset.range 10).filter
    (fun t ↦ (t.1 + t.2.1 + t.2.2) % 26 = r)).card

private def fastResidueCount (r : ℕ) : ℕ :=
  ∑ a ∈ Finset.range 10, ∑ b ∈ Finset.range 10, ∑ c ∈ Finset.range 10,
    if (a + b + c) % 26 = r then 1 else 0

private lemma subtractorResidueCount_eq_fast (r : ℕ) :
    subtractorResidueCount r = fastResidueCount r := by
  unfold subtractorResidueCount fastResidueCount
  rw [Finset.card_filter]
  simp_rw [Finset.sum_product]

private lemma fastResidueCount_table :
    List.map fastResidueCount (List.range 26) =
      [4, 4, 6, 10, 15, 21, 28, 36, 45, 55, 63, 69, 73,
       75, 75, 73, 69, 63, 55, 45, 36, 28, 21, 15, 10, 6] := by
  decide

private lemma sum_range_eq_list_map_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = (List.map f (List.range n)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

/-- Exact residue counts modulo `26` for `r = 0, 1, ..., 25`: remainders `0` and `1` occur `4`
times each (`C_0 + C_{26} = 1 + 3` and `C_1 + C_{27} = 3 + 1`), and remainders `2 ≤ r ≤ 25`
occur `C_r` times, summing to `1000`. -/
theorem subtractorResidueCount_table :
    List.map subtractorResidueCount (List.range 26) =
      [4, 4, 6, 10, 15, 21, 28, 36, 45, 55, 63, 69, 73,
       75, 75, 73, 69, 63, 55, 45, 36, 28, 21, 15, 10, 6] ∧
    ∑ r ∈ Finset.range 26, subtractorResidueCount r = 1000 := by
  have hfn : subtractorResidueCount = fastResidueCount := funext subtractorResidueCount_eq_fast
  have hlist : List.map subtractorResidueCount (List.range 26) =
      [4, 4, 6, 10, 15, 21, 28, 36, 45, 55, 63, 69, 73,
       75, 75, 73, 69, 63, 55, 45, 36, 28, 21, 15, 10, 6] := by
    rw [hfn]
    exact fastResidueCount_table
  refine ⟨hlist, ?_⟩
  rw [sum_range_eq_list_map_sum, hlist]
  norm_num

/-- Bayes factor `26 * (subtractorResidueCount r / 1000)` in favour of a true crib requiring a
modulo-`26` slide `r`. -/
def subtractorCribFactor (r : ℕ) : ℚ :=
  26 * ((subtractorResidueCount r : ℚ) / 1000)

/-- Turing's Section 2.2 crib evaluation for slide `12`: frequency `0.073` gives Bayes factor
`26 * 73 / 1000 = 1.898`. -/
theorem turing_slide_12_factor :
    subtractorCribFactor 12 = 1898 / 1000 := by
  unfold subtractorCribFactor
  rw [subtractorResidueCount_eq_fast]
  have h12 : fastResidueCount 12 = 73 := by decide
  rw [h12]
  norm_num

end Papers.arxiv_1505_04714
