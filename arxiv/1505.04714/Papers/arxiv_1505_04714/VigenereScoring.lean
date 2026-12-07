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
public import Mathlib.Data.ZMod.Basic

/-!
# Vigenère Key Scoring by Bayes' Factor Principle

Formalizes Chapter 2, Section 2.1 (*Vigenère*) of Alan M. Turing's
*The Applications of Probability to Cryptography* (`arXiv:1505.04714v2`):

- Polyalphabetic Vigenère encryption and decryption over `ZMod 26`, and equivalence with
  Turing's 1-indexed alphabet convention (`A = 1, ..., Z = 26 ≡ 0`, where
  `(c - k + 1) - 1 = c - k`).
- Single-letter approximate Bayes factor `(25 * P (α - β)) / (1 - P (α - β))` and approximate
  column odds `(1 / 25) * ∏ i, (25 * P (col i - β)) / (1 - P (col i - β))` arising from prior
  odds `1 / 25` and the two-hypothesis likelihood ratio `P α / ((1 - P α) / 25)`.
- Multi-hypothesis Bayes theorem for 26 rival keys with arbitrary priors `q : ZMod 26 → ℝ`,
  normalization (`∑ β, vigenerePosterior P q col β = 1`), Turing's `26^m`-rescaled posterior
  formula under a uniform prior, and the denominator-free pairwise posterior ratio
  `∏ i, P (col i - β₁) / P (col i - β₂)`.
- Turing's 1000-letter English plain-language frequency count table (Figure 2) and numerical
  worked checks.

## Main declarations

- `Papers.arxiv_1505_04714.vigenereEncrypt`, `Papers.arxiv_1505_04714.vigenereDecrypt`:
  Vigenère encryption and decryption on `ZMod 26`.
- `Papers.arxiv_1505_04714.toOneBased_vigenereDecrypt`: equivalence with Turing's 1-indexed
  shift formula `α - β + 1`.
- `Papers.arxiv_1505_04714.vigenereApproxLetterFactor`,
  `Papers.arxiv_1505_04714.vigenereApproxOdds`: Turing's two-hypothesis approximate Bayes factor
  and column odds.
- `Papers.arxiv_1505_04714.vigenerePosterior`: exact 26-hypothesis posterior probability for a
  Vigenère column.
- `Papers.arxiv_1505_04714.sum_vigenerePosterior_eq_one`: normalization of the 26-key posterior.
- `Papers.arxiv_1505_04714.vigenerePosterior_uniform_rescaled`: Turing's `26^m`-rescaled
  posterior formula under a uniform prior.
- `Papers.arxiv_1505_04714.vigenerePosterior_ratio_uniform`: pairwise posterior odds ratio
  `∏ i, P (col i - β₁) / P (col i - β₂)`.

## Source correspondence

- `ApplicationsOfProbability.tex` Chapter 2, Section 2.1 (lines 236–415).
-/

public section

open Finset

namespace Papers.arxiv_1505_04714

/-! ### Vigenère Cipher Operations on `ZMod 26` -/

/-- Vigenère encryption on the 26-letter alphabet `ZMod 26` (`0 = A, ..., 25 = Z`):
shifting plaintext letter `plain` by key letter `key`. -/
def vigenereEncrypt (plain key : ZMod 26) : ZMod 26 :=
  plain + key

/-- Vigenère decryption on `ZMod 26`: recovering the plaintext letter `cipher - key` from
ciphertext letter `cipher` and key letter `key`. -/
def vigenereDecrypt (cipher key : ZMod 26) : ZMod 26 :=
  cipher - key

/-- Turing's 1-indexed letter encoding (`A ↦ 1, B ↦ 2, ..., Z ↦ 26 ≡ 0` in `ZMod 26`). -/
def toOneBased (x : ZMod 26) : ZMod 26 :=
  x + 1

/-- Inverse conversion from Turing's 1-indexed letter encoding back to `0`-indexed `ZMod 26`. -/
def fromOneBased (y : ZMod 26) : ZMod 26 :=
  y - 1

lemma vigenereEncrypt_def (plain key : ZMod 26) :
    vigenereEncrypt plain key = plain + key := by
  unfold vigenereEncrypt; rfl

lemma vigenereDecrypt_def (cipher key : ZMod 26) :
    vigenereDecrypt cipher key = cipher - key := by
  unfold vigenereDecrypt; rfl

lemma toOneBased_def (x : ZMod 26) : toOneBased x = x + 1 := by
  unfold toOneBased; rfl

lemma fromOneBased_def (y : ZMod 26) : fromOneBased y = y - 1 := by
  unfold fromOneBased; rfl

@[simp]
theorem vigenereDecrypt_vigenereEncrypt (plain key : ZMod 26) :
    vigenereDecrypt (vigenereEncrypt plain key) key = plain := by
  rw [vigenereDecrypt_def, vigenereEncrypt_def]
  exact add_sub_cancel_right plain key

@[simp]
theorem vigenereEncrypt_vigenereDecrypt (cipher key : ZMod 26) :
    vigenereEncrypt (vigenereDecrypt cipher key) key = cipher := by
  rw [vigenereEncrypt_def, vigenereDecrypt_def]
  exact sub_add_cancel cipher key

@[simp]
theorem fromOneBased_toOneBased (x : ZMod 26) :
    fromOneBased (toOneBased x) = x := by
  rw [fromOneBased_def, toOneBased_def]
  exact add_sub_cancel_right x 1

@[simp]
theorem toOneBased_fromOneBased (y : ZMod 26) :
    toOneBased (fromOneBased y) = y := by
  rw [toOneBased_def, fromOneBased_def]
  exact sub_add_cancel y 1

/-- Equivalence between `0`-indexed decryption `cipher - key` and Turing's 1-indexed convention
(`A = 1, ..., Z = 26 ≡ 0`), where plaintext index is `c - k + 1` and `(c - k + 1) - 1 = c - k`. -/
theorem toOneBased_vigenereDecrypt (cipher key : ZMod 26) :
    toOneBased (vigenereDecrypt cipher key) = toOneBased cipher - toOneBased key + 1 := by
  simp only [toOneBased_def, vigenereDecrypt_def]
  ring

/-- Converting 1-indexed ciphertext `c` and key `k` via Turing's formula `c - k + 1` and
returning to `0`-indexed `ZMod 26` yields `(c - k + 1) - 1 = c - k`. -/
theorem fromOneBased_oneBased_decrypt (c k : ZMod 26) :
    fromOneBased (c - k + 1) = vigenereDecrypt c k := by
  simp only [fromOneBased_def, vigenereDecrypt_def]
  ring

/-! ### Plain-Language Frequency Distributions -/

/-- Any strictly positive probability distribution on `ZMod 26` assigns every single letter a
probability strictly less than `1`. -/
theorem letter_prob_lt_one {P : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hP_sum : ∑ α : ZMod 26, P α = 1) (α : ZMod 26) :
    P α < 1 := by
  have hsplit : P α + ∑ β ∈ Finset.univ.erase α, P β = 1 := by
    rw [Finset.add_sum_erase Finset.univ P (Finset.mem_univ α)]
    exact hP_sum
  have hne : (Finset.univ.erase α).Nonempty := by
    refine ⟨α + 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro h
    have h1 : (1 : ZMod 26) = 0 := by simpa using h
    exact absurd h1 (by decide)
  have hrest_pos : 0 < ∑ β ∈ Finset.univ.erase α, P β :=
    Finset.sum_pos (fun β _ ↦ hP_pos β) hne
  linarith

/-- For a strictly positive distribution `P` on `ZMod 26`, `0 < 1 - P α`. -/
theorem one_sub_letter_prob_pos {P : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hP_sum : ∑ α : ZMod 26, P α = 1) (α : ZMod 26) :
    0 < 1 - P α :=
  sub_pos.mpr (letter_prob_lt_one hP_pos hP_sum α)

/-- The average plain-language probability across the `25` letters other than `α` equals
`(1 - P α) / 25`, matching Turing's alternative-hypothesis probability `(1 - P_α) / 25`. -/
theorem avg_other_letter_prob {P : ZMod 26 → ℝ}
    (hP_sum : ∑ α : ZMod 26, P α = 1) (α : ZMod 26) :
    (∑ β ∈ Finset.univ.erase α, P β) / 25 = (1 - P α) / 25 := by
  have hsplit : P α + ∑ β ∈ Finset.univ.erase α, P β = 1 := by
    rw [Finset.add_sum_erase Finset.univ P (Finset.mem_univ α)]
    exact hP_sum
  have herase : ∑ β ∈ Finset.univ.erase α, P β = 1 - P α := by linarith
  rw [herase]

/-! ### Two-Hypothesis Approximate Bayes Factor and Column Odds -/

/-- Turing's single-letter approximate Bayes factor `(25 * P α) / (1 - P α)` comparing the
hypothesis that the deciphered letter is `α` against the 25 rival keys pooled uniformly. -/
noncomputable def vigenereApproxLetterFactor (P : ZMod 26 → ℝ) (α : ZMod 26) : ℝ :=
  (25 * P α) / (1 - P α)

/-- Turing's approximate odds in favour of key `β` for an `m`-letter column `col`:
`(1 / 25) * ∏ i, (25 * P (col i - β)) / (1 - P (col i - β))`. -/
noncomputable def vigenereApproxOdds (P : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) : ℝ :=
  (1 / 25) * ∏ i, (25 * P (col i - β)) / (1 - P (col i - β))

lemma vigenereApproxLetterFactor_def (P : ZMod 26 → ℝ) (α : ZMod 26) :
    vigenereApproxLetterFactor P α = (25 * P α) / (1 - P α) := by
  unfold vigenereApproxLetterFactor; rfl

lemma vigenereApproxOdds_def (P : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) :
    vigenereApproxOdds P col β =
      (1 / 25) * ∏ i, (25 * P (col i - β)) / (1 - P (col i - β)) := by
  unfold vigenereApproxOdds; rfl

/-- The single-letter approximate Bayes factor equals the likelihood ratio
`P α / ((1 - P α) / 25)` between the target key and the average over the 25 rival keys. -/
theorem vigenereApproxLetterFactor_eq_likelihoodRatio (P : ZMod 26 → ℝ) (α : ZMod 26) :
    vigenereApproxLetterFactor P α = P α / ((1 - P α) / 25) := by
  rw [vigenereApproxLetterFactor_def, div_div_eq_mul_div, mul_comm (P α) 25]

/-- Turing's approximate column odds arise directly from *a priori* odds `1 / 25` multiplied by
the independent two-hypothesis likelihood ratios `P (col i - β) / ((1 - P (col i - β)) / 25)`. -/
theorem vigenereApproxOdds_eq_likelihoodRatio_prod (P : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) :
    vigenereApproxOdds P col β =
      (1 / 25) * ∏ i, P (col i - β) / ((1 - P (col i - β)) / 25) := by
  rw [vigenereApproxOdds_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact vigenereApproxLetterFactor_eq_likelihoodRatio P (col i - β)

/-- With zero observed letters (`m = 0`), the approximate odds equal the *a priori* odds
`1 / 25`. -/
@[simp]
theorem vigenereApproxOdds_zero (P : ZMod 26 → ℝ) (col : Fin 0 → ZMod 26) (β : ZMod 26) :
    vigenereApproxOdds P col β = 1 / 25 := by
  simp [vigenereApproxOdds_def]

/-- Adjoining a new ciphertext letter `c` to a column multiplies the approximate odds by the
single-letter Bayes factor `vigenereApproxLetterFactor P (c - β)`. -/
theorem vigenereApproxOdds_cons (P : ZMod 26 → ℝ) {m : ℕ}
    (c : ZMod 26) (col : Fin m → ZMod 26) (β : ZMod 26) :
    vigenereApproxOdds P (Fin.cons c col) β =
      vigenereApproxLetterFactor P (c - β) * vigenereApproxOdds P col β := by
  rw [vigenereApproxOdds_def, vigenereApproxOdds_def, vigenereApproxLetterFactor_def,
    Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- For a strictly positive plain-language distribution `P`, the approximate odds for every key
`β` are strictly positive. -/
theorem vigenereApproxOdds_pos {P : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hP_sum : ∑ α : ZMod 26, P α = 1)
    {m : ℕ} (col : Fin m → ZMod 26) (β : ZMod 26) :
    0 < vigenereApproxOdds P col β := by
  rw [vigenereApproxOdds_def]
  refine mul_pos (by norm_num) (Finset.prod_pos fun i _ ↦ ?_)
  exact div_pos (mul_pos (by norm_num) (hP_pos _)) (one_sub_letter_prob_pos hP_pos hP_sum _)

/-- Half-deciban score `20 * log₁₀ (25 * P α / (1 - P α))` of a decrypted letter `α` (Turing,
Chapter 2, Section 2.1, p. 10). -/
noncomputable def vigenereHalfDeciban (P : ZMod 26 → ℝ) (α : ZMod 26) : ℝ :=
  20 * Real.logb 10 (vigenereApproxLetterFactor P α)

lemma vigenereHalfDeciban_def (P : ZMod 26 → ℝ) (α : ZMod 26) :
    vigenereHalfDeciban P α = 20 * Real.logb 10 (vigenereApproxLetterFactor P α) := by
  unfold vigenereHalfDeciban; rfl

/-- Total half-deciban weight of column `col` under key `β` equals the sum of individual
letter half-deciban scores. -/
theorem vigenereHalfDeciban_sum {P : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hP_sum : ∑ α : ZMod 26, P α = 1)
    {m : ℕ} (col : Fin m → ZMod 26) (β : ZMod 26) :
    20 * Real.logb 10 (∏ i, vigenereApproxLetterFactor P (col i - β)) =
      ∑ i, vigenereHalfDeciban P (col i - β) := by
  rw [Real.logb_prod, Finset.mul_sum]
  · rfl
  · intro i _
    rw [vigenereApproxLetterFactor_def]
    exact (div_pos (mul_pos (by norm_num) (hP_pos _))
      (one_sub_letter_prob_pos hP_pos hP_sum _)).ne'

/-! ### Exact 26-Hypothesis Posterior Probability -/

/-- Exact column likelihood `∏ i, P (col i - β)` of observing `col` under candidate key `β`. -/
noncomputable def vigenereColumnLikelihood (P : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) : ℝ :=
  ∏ i, P (col i - β)

/-- Exact posterior probability of key `β` among the 26 rival keys with prior distribution `q`
and plain-language letter distribution `P`:
`(q β * ∏ i, P (col i - β)) / ∑ β', q β' * ∏ i, P (col i - β')`. -/
noncomputable def vigenerePosterior (P q : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) : ℝ :=
  (q β * ∏ i, P (col i - β)) / ∑ β', q β' * ∏ i, P (col i - β')

lemma vigenereColumnLikelihood_def (P : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) :
    vigenereColumnLikelihood P col β = ∏ i, P (col i - β) := by
  unfold vigenereColumnLikelihood; rfl

lemma vigenerePosterior_def (P q : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) :
    vigenerePosterior P q col β =
      (q β * ∏ i, P (col i - β)) / ∑ β', q β' * ∏ i, P (col i - β') := by
  unfold vigenerePosterior; rfl

private lemma posterior_denom_pos {P q : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hq_nonneg : ∀ β, 0 ≤ q β) (hq_sum : ∑ β : ZMod 26, q β = 1)
    {m : ℕ} (col : Fin m → ZMod 26) :
    0 < ∑ β' : ZMod 26, q β' * ∏ i, P (col i - β') := by
  have hex : ∃ β₀ ∈ (Finset.univ : Finset (ZMod 26)), 0 < q β₀ := by
    by_contra! hall
    have hle : ∑ β : ZMod 26, q β ≤ 0 :=
      Finset.sum_nonpos fun β _ ↦ hall β (Finset.mem_univ β)
    linarith
  obtain ⟨β₀, _, hq0⟩ := hex
  refine Finset.sum_pos' (fun β _ ↦ ?_) ⟨β₀, Finset.mem_univ β₀, ?_⟩
  · exact mul_nonneg (hq_nonneg β) (Finset.prod_nonneg fun i _ ↦ (hP_pos _).le)
  · exact mul_pos hq0 (Finset.prod_pos fun i _ ↦ hP_pos _)

/-- The 26-hypothesis posterior probabilities are non-negative whenever `P` is positive and `q`
is a probability distribution on `ZMod 26`. -/
theorem vigenerePosterior_nonneg {P q : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hq_nonneg : ∀ β, 0 ≤ q β) (hq_sum : ∑ β : ZMod 26, q β = 1)
    {m : ℕ} (col : Fin m → ZMod 26) (β : ZMod 26) :
    0 ≤ vigenerePosterior P q col β := by
  rw [vigenerePosterior_def]
  exact div_nonneg
    (mul_nonneg (hq_nonneg β) (Finset.prod_nonneg fun i _ ↦ (hP_pos _).le))
    (posterior_denom_pos hP_pos hq_nonneg hq_sum col).le

/-- The 26-hypothesis posterior probabilities sum to `1` over all `β : ZMod 26`. -/
theorem sum_vigenerePosterior_eq_one {P q : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hq_nonneg : ∀ β, 0 ≤ q β) (hq_sum : ∑ β : ZMod 26, q β = 1)
    {m : ℕ} (col : Fin m → ZMod 26) :
    ∑ β : ZMod 26, vigenerePosterior P q col β = 1 := by
  simp only [vigenerePosterior_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (posterior_denom_pos hP_pos hq_nonneg hq_sum col).ne'

/-- Multi-hypothesis factor principle: the ratio of `vigenerePosterior P q col β` to
`q β * ∏ i, P (col i - β)` is independent of the key `β`. -/
theorem vigenerePosterior_proportionality {P q : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hq_pos : ∀ β, 0 < q β)
    {m : ℕ} (col : Fin m → ZMod 26) (β₁ β₂ : ZMod 26) :
    vigenerePosterior P q col β₁ / (q β₁ * ∏ i, P (col i - β₁)) =
      vigenerePosterior P q col β₂ / (q β₂ * ∏ i, P (col i - β₂)) := by
  have h1 : q β₁ * ∏ i, P (col i - β₁) ≠ 0 :=
    (mul_pos (hq_pos β₁) (Finset.prod_pos fun i _ ↦ hP_pos _)).ne'
  have h2 : q β₂ * ∏ i, P (col i - β₂) ≠ 0 :=
    (mul_pos (hq_pos β₂) (Finset.prod_pos fun i _ ↦ hP_pos _)).ne'
  simp only [vigenerePosterior_def]
  rw [div_div_cancel_left₀ h1, div_div_cancel_left₀ h2]

/-- Under the uniform prior `q = fun _ ↦ 1 / 26`, the posterior probability equals Turing's
rescaled formula `(∏ i, 26 * P (col i - β)) / (∑ β', ∏ i, 26 * P (col i - β'))` (lines 390–394). -/
theorem vigenerePosterior_uniform_rescaled (P : ZMod 26 → ℝ) {m : ℕ}
    (col : Fin m → ZMod 26) (β : ZMod 26) :
    vigenerePosterior P (fun _ ↦ (1 : ℝ) / 26) col β =
      (∏ i, 26 * P (col i - β)) / (∑ β', ∏ i, 26 * P (col i - β')) := by
  have hscale : ∀ γ : ZMod 26,
      (∏ i : Fin m, (26 : ℝ) * P (col i - γ)) = (26 : ℝ) ^ m * ∏ i, P (col i - γ) := by
    intro γ
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp only [vigenerePosterior_def, hscale]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hq : ((1 : ℝ) / 26) ≠ 0 := by norm_num
  have h26m : (26 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [mul_div_mul_left _ _ hq, mul_div_mul_left _ _ h26m]

/-- Pairwise posterior odds ratio for general priors `q`: the normalizing sum over all 26 keys
cancels, leaving `(q β₁ / q β₂) * ∏ i, P (col i - β₁) / P (col i - β₂)`. -/
theorem vigenerePosterior_ratio {P q : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) (hq_nonneg : ∀ β, 0 ≤ q β) (hq_sum : ∑ β : ZMod 26, q β = 1)
    {m : ℕ} (col : Fin m → ZMod 26) (β₁ β₂ : ZMod 26) :
    vigenerePosterior P q col β₁ / vigenerePosterior P q col β₂ =
      (q β₁ / q β₂) * ∏ i, P (col i - β₁) / P (col i - β₂) := by
  have hdenom : ∑ β' : ZMod 26, q β' * ∏ i, P (col i - β') ≠ 0 :=
    (posterior_denom_pos hP_pos hq_nonneg hq_sum col).ne'
  simp only [vigenerePosterior_def]
  rw [div_div_div_cancel_right₀ hdenom, Finset.prod_div_distrib, mul_div_mul_comm]

/-- Under a uniform prior `q = fun _ ↦ 1 / 26`, the ratio of posterior probabilities for keys
`β₁` and `β₂` equals `∏ i, P (col i - β₁) / P (col i - β₂)` (line 410). -/
theorem vigenerePosterior_ratio_uniform {P : ZMod 26 → ℝ}
    (hP_pos : ∀ α, 0 < P α) {m : ℕ} (col : Fin m → ZMod 26) (β₁ β₂ : ZMod 26) :
    vigenerePosterior P (fun _ ↦ (1 : ℝ) / 26) col β₁ /
      vigenerePosterior P (fun _ ↦ (1 : ℝ) / 26) col β₂ =
        ∏ i, P (col i - β₁) / P (col i - β₂) := by
  have hq_nonneg : ∀ _ : ZMod 26, 0 ≤ ((1 : ℝ) / 26) := fun _ ↦ by norm_num
  have hq_sum : ∑ _ : ZMod 26, ((1 : ℝ) / 26) = 1 := by norm_num
  rw [vigenerePosterior_ratio hP_pos hq_nonneg hq_sum col β₁ β₂, div_self (by norm_num), one_mul]

/-! ### Turing's Figure 2 English Frequency Table -/

/-- Turing's count on `1000` English letters (`A = 0, B = 1, ..., Z = 25`), from Figure 2
(`ApplicationsOfProbability.tex` lines 292–302). -/
def turingEnglishCount (α : ZMod 26) : ℕ :=
  match α.val with
  | 0 => 84   | 1 => 23   | 2 => 21   | 3 => 46   | 4 => 116
  | 5 => 20   | 6 => 25   | 7 => 49   | 8 => 76   | 9 => 2
  | 10 => 5   | 11 => 38  | 12 => 34  | 13 => 66  | 14 => 66
  | 15 => 15  | 16 => 2   | 17 => 64  | 18 => 73  | 19 => 81
  | 20 => 19  | 21 => 11  | 22 => 21  | 23 => 16  | 24 => 24
  | _ => 3

/-- Turing's empirical plain-language frequency distribution `P_α = turingEnglishCount α / 1000`. -/
noncomputable def turingEnglishFreq (α : ZMod 26) : ℝ :=
  (turingEnglishCount α : ℝ) / 1000

theorem sum_turingEnglishCount : ∑ α : ZMod 26, turingEnglishCount α = 1000 := by
  decide

theorem turingEnglishFreq_pos (α : ZMod 26) : 0 < turingEnglishFreq α := by
  unfold turingEnglishFreq
  have h : 0 < turingEnglishCount α := by
    fin_cases α <;> decide
  exact div_pos (Nat.cast_pos.mpr h) (by norm_num)

theorem sum_turingEnglishFreq : ∑ α : ZMod 26, turingEnglishFreq α = 1 := by
  unfold turingEnglishFreq
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  norm_cast
  rw [sum_turingEnglishCount]
  norm_num

/-- Worked check from Section 2.1 (line 269–271): decrypting `D` (`3`) with key `B` (`1`) yields
`C` (`2`) with frequency `0.021`, giving single-letter Bayes factor `525 / 979`. -/
theorem turing_worked_letter_D_key_B :
    vigenereDecrypt 3 1 = 2 ∧
      vigenereApproxLetterFactor turingEnglishFreq (vigenereDecrypt 3 1) = 525 / 979 := by
  refine ⟨by decide, ?_⟩
  have h2 : vigenereDecrypt 3 1 = 2 := by decide
  have hc : turingEnglishCount 2 = 21 := by decide
  rw [h2, vigenereApproxLetterFactor_def, turingEnglishFreq, hc]
  norm_num

end Papers.arxiv_1505_04714
