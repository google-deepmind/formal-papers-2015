module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Tanburn, Emile Okada,
   Nikesh S. Dattani, "Reducing multi-qubit interactions in adiabatic quantum computation.
   Part 1: The "deduc-reduc" method and its application to quantum factorization of numbers",
   arXiv:1508.04816 (v2), https://arxiv.org/abs/1508.04816. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Large Integer Factorization Examples and Binary Lengths

This module formalizes the three benchmark integer factorizations, exact binary factor
representations, factor bit lengths, and product bit-length bounds from Section II.B
(Tables I–II) of Tanburn–Okada–Dattani (`arXiv:1508.04816v2`), under standard Lean axioms.

## Main declarations

- `fromMSB`, `fromMSB_def`, `fromMSB_apply`, `fromMSB_eq_foldl`, `digits_fromMSB`:
  big-endian (most-significant-bit first) binary evaluation via `Nat.ofDigits 2` and recovery
  of `Nat.digits 2`.
- `digits_two_length_eq_iff`, `mul_bitLength_bounds`, `mul_digits_length_bounds`,
  `mul_same_bitLength_bounds`: general characterization of base-2 bit lengths and the
  `(a + b - 1)` to `(a + b)` bit-length range for products of `a`-bit and `b`-bit integers.
- `example1Product_eq`, `example2Product_eq`, `example3Product_eq`,
  `example1Factors_nontrivial`, `example2Factors_nontrivial`, `example3Factors_nontrivial`:
  exact integer factorizations and nontriviality (`1 < p`, `1 < q`) for the three examples.
- `example1Factor1Bits` .. `example3Factor2Bits` (with `_def`, `_fromMSB`, `_length`, `_digits`,
  and `_bitLength_sum` lemmas): exact 20-, 30-, and 40-bit binary expansions of the factors.
- `example1Product_bitLength_bounds`, `example1Product_digits_length`,
  `example1Product_digits_length_ne_40`, `example2Product_bitLength_bounds`,
  `example2Product_digits_length`, `example2Product_digits_length_ne_60`,
  `example3Product_bitLength_bounds`, `example3Product_digits_length`: exact binary-length
  verifications (`39`, `59`, and `80` bits respectively), refuting the `40` and `60` product
  binary lengths listed in Table I for Examples 1 and 2.

## Source correspondence

- Section II.B, Table I (`main.tex:417-442`): the three benchmark products and reported binary
  lengths.
- Section II.B, Table II (`main.tex:484-540`, lines 492, 507, 522–523): decimal factorizations
  and exact MSB-first binary factor strings.

## Formalization notes

- Section II.B, Table I (`main.tex:434-435`, `arXiv:1508.04816v2`) lists the binary length of the
  product as `40` for Example 1 (`455937533473`) and `60` for Example 2 (`292951160076082381`).
  In fact, `2 ^ 38 ≤ 455937533473 < 2 ^ 39` (39 bits, verified by
  `example1Product_digits_length_ne_40`) and `2 ^ 58 ≤ 292951160076082381 < 2 ^ 59` (59 bits,
  verified by `example2Product_digits_length_ne_60`). Here `40 = 20 + 20` and `60 = 30 + 30`
  equal the sums of the bit lengths of the two factors in each example. Table I's reported binary
  length `80` for Example 3 (`1208925727750433490141601`) is exact.
-/

namespace Papers.arxiv_1508_04816

public section

/-! ### Big-Endian Binary Representation and General Product Bit-Length Bounds -/

/-- Natural number represented by a big-endian (most-significant-bit first) list of binary
digits, defined via Mathlib's little-endian `Nat.ofDigits 2`. -/
def fromMSB (bits : List ℕ) : ℕ :=
  Nat.ofDigits 2 bits.reverse

/-- Unapplied definitional equality for `fromMSB`. -/
theorem fromMSB_def : fromMSB = fun bits ↦ Nat.ofDigits 2 bits.reverse := by rfl

/-- Evaluates `fromMSB` on a bit list as `Nat.ofDigits 2` on the reversed list. -/
@[simp]
theorem fromMSB_apply (bits : List ℕ) : fromMSB bits = Nat.ofDigits 2 bits.reverse := by rfl

private theorem foldl_bit_eq (bits : List ℕ) (acc : ℕ) :
    bits.foldl (fun a b ↦ 2 * a + b) acc =
      Nat.ofDigits 2 bits.reverse + 2 ^ bits.length * acc := by
  induction bits generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.length_cons]
    rw [ih (2 * acc + b), Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
    ring

/-- Left-fold Horner evaluation equals `fromMSB`. -/
theorem fromMSB_eq_foldl (bits : List ℕ) :
    fromMSB bits = bits.foldl (fun acc b ↦ 2 * acc + b) 0 := by
  rw [fromMSB_apply, foldl_bit_eq, mul_zero, add_zero]

/-- Recovers the little-endian `Nat.digits 2` list from a big-endian binary list with leading
bit `1`. -/
theorem digits_fromMSB (bs : List ℕ) (hbs : ∀ b ∈ bs, b < 2) :
    Nat.digits 2 (fromMSB (1 :: bs)) = bs.reverse ++ [1] := by
  rw [fromMSB_apply, List.reverse_cons]
  apply Nat.digits_ofDigits 2 (by decide)
  · intro d hd
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hd
    rcases hd with h | rfl
    · exact hbs d h
    · norm_num
  · intro hne
    simp

/-- A positive bit length `k` characterizes the exact power-of-two interval
`2 ^ (k - 1) ≤ n < 2 ^ k`. -/
theorem digits_two_length_eq_iff {k n : ℕ} (hk : 1 ≤ k) :
    (Nat.digits 2 n).length = k ↔ 2 ^ (k - 1) ≤ n ∧ n < 2 ^ k := by
  rw [← Nat.lt_digits_length_iff (by decide : 1 < 2) n,
    ← Nat.digits_length_le_iff (by decide : 1 < 2) n]
  omega

/-- Product of an `a`-bit positive integer (`2 ^ (a - 1) ≤ p < 2 ^ a`) and a `b`-bit positive
integer (`2 ^ (b - 1) ≤ q < 2 ^ b`) lies in `[2 ^ (a + b - 2), 2 ^ (a + b))`. -/
theorem mul_bitLength_bounds {a b p q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : 2 ^ (a - 1) ≤ p ∧ p < 2 ^ a) (hq : 2 ^ (b - 1) ≤ q ∧ q < 2 ^ b) :
    2 ^ (a + b - 2) ≤ p * q ∧ p * q < 2 ^ (a + b) := by
  refine ⟨?_, ?_⟩
  · have hexp : a + b - 2 = (a - 1) + (b - 1) := by omega
    rw [hexp, pow_add]
    exact Nat.mul_le_mul hp.1 hq.1
  · rw [pow_add]
    exact Nat.mul_lt_mul'' hp.2 hq.2

/-- Product of an `a`-bit integer and a `b`-bit integer has binary length either `a + b - 1`
or `a + b`. -/
theorem mul_digits_length_bounds {a b p q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : (Nat.digits 2 p).length = a) (hq : (Nat.digits 2 q).length = b) :
    a + b - 1 ≤ (Nat.digits 2 (p * q)).length ∧ (Nat.digits 2 (p * q)).length ≤ a + b := by
  rw [digits_two_length_eq_iff ha] at hp
  rw [digits_two_length_eq_iff hb] at hq
  have hmul := mul_bitLength_bounds ha hb hp hq
  have h1 : 2 ^ (a + b - 1 - 1) ≤ p * q := by
    have : a + b - 1 - 1 = a + b - 2 := by omega
    rw [this]
    exact hmul.1
  rw [← Nat.lt_digits_length_iff (by decide : 1 < 2) (p * q)] at h1
  have h2 : (Nat.digits 2 (p * q)).length ≤ a + b :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) (p * q)).mpr hmul.2
  omega

/-- Product of two `k`-bit integers (`1 ≤ k`) has binary length either `2 * k - 1` or
`2 * k`. -/
theorem mul_same_bitLength_bounds {k p q : ℕ} (hk : 1 ≤ k)
    (hp : (Nat.digits 2 p).length = k) (hq : (Nat.digits 2 q).length = k) :
    2 * k - 1 ≤ (Nat.digits 2 (p * q)).length ∧ (Nat.digits 2 (p * q)).length ≤ 2 * k := by
  have h := mul_digits_length_bounds hk hk hp hq
  omega

/-! ### First Benchmark Factorization (`455937533473 = 524309 * 869597`) -/

/-- Big-endian binary digits of `524309`. -/
def example1Factor1Bits : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1]

/-- Definitional equality for `example1Factor1Bits`. -/
theorem example1Factor1Bits_def :
    example1Factor1Bits = [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1] := by rfl

/-- Big-endian binary digits of `869597`. -/
def example1Factor2Bits : List ℕ :=
  [1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1]

/-- Definitional equality for `example1Factor2Bits`. -/
theorem example1Factor2Bits_def :
    example1Factor2Bits = [1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1] := by rfl

/-- Value of `example1Factor1Bits` under `fromMSB` is `524309`. -/
theorem example1Factor1_fromMSB : fromMSB example1Factor1Bits = 524309 := by
  rw [fromMSB_eq_foldl, example1Factor1Bits_def]
  decide

/-- Value of `example1Factor2Bits` under `fromMSB` is `869597`. -/
theorem example1Factor2_fromMSB : fromMSB example1Factor2Bits = 869597 := by
  rw [fromMSB_eq_foldl, example1Factor2Bits_def]
  decide

/-- `example1Factor1Bits` has length `20`. -/
theorem example1Factor1Bits_length : example1Factor1Bits.length = 20 := by rfl

/-- `example1Factor2Bits` has length `20`. -/
theorem example1Factor2Bits_length : example1Factor2Bits.length = 20 := by rfl

/-- Sum of the binary lengths of `example1Factor1Bits` and `example1Factor2Bits` is `40`. -/
theorem example1Factors_bitLength_sum :
    example1Factor1Bits.length + example1Factor2Bits.length = 40 := by rfl

/-- Exact `Nat.digits 2` list for `524309`. -/
theorem example1Factor1_digits : Nat.digits 2 524309 = example1Factor1Bits.reverse := by
  rw [← example1Factor1_fromMSB, example1Factor1Bits_def]
  exact digits_fromMSB _ (by decide)

/-- Exact `Nat.digits 2` list for `869597`. -/
theorem example1Factor2_digits : Nat.digits 2 869597 = example1Factor2Bits.reverse := by
  rw [← example1Factor2_fromMSB, example1Factor2Bits_def]
  exact digits_fromMSB _ (by decide)

/-- Both `524309` and `869597` have 20 binary digits. -/
theorem example1Factors_digits_length :
    (Nat.digits 2 524309).length = 20 ∧ (Nat.digits 2 869597).length = 20 := by
  rw [example1Factor1_digits, example1Factor2_digits, List.length_reverse, List.length_reverse]
  exact ⟨example1Factor1Bits_length, example1Factor2Bits_length⟩

/-- Both `524309` and `869597` are nontrivial factors (`> 1`). -/
theorem example1Factors_nontrivial : 1 < (524309 : ℕ) ∧ 1 < (869597 : ℕ) := by
  omega

/-- Exact factorization identity `524309 * 869597 = 455937533473`. -/
theorem example1Product_eq : (524309 : ℕ) * 869597 = 455937533473 := by
  norm_num

/-- Exact power-of-two bounds showing `455937533473` has 39 bits. -/
theorem example1Product_bitLength_bounds :
    2 ^ 38 ≤ (455937533473 : ℕ) ∧ (455937533473 : ℕ) < 2 ^ 39 := by
  norm_num

/-- Exact binary digit length of `455937533473` is `39`. -/
theorem example1Product_digits_length : (Nat.digits 2 455937533473).length = 39 :=
  (digits_two_length_eq_iff (by omega)).mpr example1Product_bitLength_bounds

/-- The binary digit length of `455937533473` is not `40`. -/
theorem example1Product_digits_length_ne_40 : (Nat.digits 2 455937533473).length ≠ 40 := by
  rw [example1Product_digits_length]
  omega

/-! ### Second Benchmark Factorization (`292951160076082381 = 539152967 * 543354443`) -/

/-- Big-endian binary digits of `539152967`. -/
def example2Factor1Bits : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1,
    1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1]

/-- Definitional equality for `example2Factor1Bits`. -/
theorem example2Factor1Bits_def :
    example2Factor1Bits =
      [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1,
        1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1] := by rfl

/-- Big-endian binary digits of `543354443`. -/
def example2Factor2Bits : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1,
    1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1]

/-- Definitional equality for `example2Factor2Bits`. -/
theorem example2Factor2Bits_def :
    example2Factor2Bits =
      [1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1,
        1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1] := by rfl

/-- Value of `example2Factor1Bits` under `fromMSB` is `539152967`. -/
theorem example2Factor1_fromMSB : fromMSB example2Factor1Bits = 539152967 := by
  rw [fromMSB_eq_foldl, example2Factor1Bits_def]
  decide

/-- Value of `example2Factor2Bits` under `fromMSB` is `543354443`. -/
theorem example2Factor2_fromMSB : fromMSB example2Factor2Bits = 543354443 := by
  rw [fromMSB_eq_foldl, example2Factor2Bits_def]
  decide

/-- `example2Factor1Bits` has length `30`. -/
theorem example2Factor1Bits_length : example2Factor1Bits.length = 30 := by rfl

/-- `example2Factor2Bits` has length `30`. -/
theorem example2Factor2Bits_length : example2Factor2Bits.length = 30 := by rfl

/-- Sum of the binary lengths of `example2Factor1Bits` and `example2Factor2Bits` is `60`. -/
theorem example2Factors_bitLength_sum :
    example2Factor1Bits.length + example2Factor2Bits.length = 60 := by rfl

/-- Exact `Nat.digits 2` list for `539152967`. -/
theorem example2Factor1_digits : Nat.digits 2 539152967 = example2Factor1Bits.reverse := by
  rw [← example2Factor1_fromMSB, example2Factor1Bits_def]
  exact digits_fromMSB _ (by decide)

/-- Exact `Nat.digits 2` list for `543354443`. -/
theorem example2Factor2_digits : Nat.digits 2 543354443 = example2Factor2Bits.reverse := by
  rw [← example2Factor2_fromMSB, example2Factor2Bits_def]
  exact digits_fromMSB _ (by decide)

/-- Both `539152967` and `543354443` have 30 binary digits. -/
theorem example2Factors_digits_length :
    (Nat.digits 2 539152967).length = 30 ∧ (Nat.digits 2 543354443).length = 30 := by
  rw [example2Factor1_digits, example2Factor2_digits, List.length_reverse, List.length_reverse]
  exact ⟨example2Factor1Bits_length, example2Factor2Bits_length⟩

/-- Both `539152967` and `543354443` are nontrivial factors (`> 1`). -/
theorem example2Factors_nontrivial : 1 < (539152967 : ℕ) ∧ 1 < (543354443 : ℕ) := by
  omega

/-- Exact factorization identity `539152967 * 543354443 = 292951160076082381`. -/
theorem example2Product_eq : (539152967 : ℕ) * 543354443 = 292951160076082381 := by
  norm_num

/-- Exact power-of-two bounds showing `292951160076082381` has 59 bits. -/
theorem example2Product_bitLength_bounds :
    2 ^ 58 ≤ (292951160076082381 : ℕ) ∧ (292951160076082381 : ℕ) < 2 ^ 59 := by
  norm_num

/-- Exact binary digit length of `292951160076082381` is `59`. -/
theorem example2Product_digits_length : (Nat.digits 2 292951160076082381).length = 59 :=
  (digits_two_length_eq_iff (by omega)).mpr example2Product_bitLength_bounds

/-- The binary digit length of `292951160076082381` is not `60`. -/
theorem example2Product_digits_length_ne_60 :
    (Nat.digits 2 292951160076082381).length ≠ 60 := by
  rw [example2Product_digits_length]
  omega

/-! ### Third Benchmark Factorization (40-bit factors, 80-bit product) -/

/-- Big-endian binary digits of `1099511555521`. -/
def example3Factor1Bits : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1]

/-- Definitional equality for `example3Factor1Bits`. -/
theorem example3Factor1Bits_def :
    example3Factor1Bits =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1] := by rfl

/-- Big-endian binary digits of `1099511616481`. -/
def example3Factor2Bits : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1]

/-- Definitional equality for `example3Factor2Bits`. -/
theorem example3Factor2Bits_def :
    example3Factor2Bits =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
        1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1] := by rfl

/-- Value of `example3Factor1Bits` under `fromMSB` is `1099511555521`. -/
theorem example3Factor1_fromMSB : fromMSB example3Factor1Bits = 1099511555521 := by
  rw [fromMSB_eq_foldl, example3Factor1Bits_def]
  decide

/-- Value of `example3Factor2Bits` under `fromMSB` is `1099511616481`. -/
theorem example3Factor2_fromMSB : fromMSB example3Factor2Bits = 1099511616481 := by
  rw [fromMSB_eq_foldl, example3Factor2Bits_def]
  decide

/-- `example3Factor1Bits` has length `40`. -/
theorem example3Factor1Bits_length : example3Factor1Bits.length = 40 := by rfl

/-- `example3Factor2Bits` has length `40`. -/
theorem example3Factor2Bits_length : example3Factor2Bits.length = 40 := by rfl

/-- Sum of the binary lengths of `example3Factor1Bits` and `example3Factor2Bits` is `80`. -/
theorem example3Factors_bitLength_sum :
    example3Factor1Bits.length + example3Factor2Bits.length = 80 := by rfl

/-- Exact `Nat.digits 2` list for `1099511555521`. -/
theorem example3Factor1_digits :
    Nat.digits 2 1099511555521 = example3Factor1Bits.reverse := by
  rw [← example3Factor1_fromMSB, example3Factor1Bits_def]
  exact digits_fromMSB _ (by decide)

/-- Exact `Nat.digits 2` list for `1099511616481`. -/
theorem example3Factor2_digits :
    Nat.digits 2 1099511616481 = example3Factor2Bits.reverse := by
  rw [← example3Factor2_fromMSB, example3Factor2Bits_def]
  exact digits_fromMSB _ (by decide)

/-- Both `1099511555521` and `1099511616481` have 40 binary digits. -/
theorem example3Factors_digits_length :
    (Nat.digits 2 1099511555521).length = 40 ∧
      (Nat.digits 2 1099511616481).length = 40 := by
  rw [example3Factor1_digits, example3Factor2_digits, List.length_reverse, List.length_reverse]
  exact ⟨example3Factor1Bits_length, example3Factor2Bits_length⟩

/-- Both `1099511555521` and `1099511616481` are nontrivial factors (`> 1`). -/
theorem example3Factors_nontrivial :
    1 < (1099511555521 : ℕ) ∧ 1 < (1099511616481 : ℕ) := by
  omega

/-- Exact factorization identity `1099511555521 * 1099511616481 = 1208925727750433490141601`. -/
theorem example3Product_eq :
    (1099511555521 : ℕ) * 1099511616481 = 1208925727750433490141601 := by
  norm_num

/-- Exact power-of-two bounds showing `1208925727750433490141601` has 80 bits. -/
theorem example3Product_bitLength_bounds :
    2 ^ 79 ≤ (1208925727750433490141601 : ℕ) ∧
      (1208925727750433490141601 : ℕ) < 2 ^ 80 := by
  norm_num

/-- Exact binary digit length of `1208925727750433490141601` is `80`. -/
theorem example3Product_digits_length :
    (Nat.digits 2 1208925727750433490141601).length = 80 :=
  (digits_two_length_eq_iff (by omega)).mpr example3Product_bitLength_bounds

end

end Papers.arxiv_1508_04816
