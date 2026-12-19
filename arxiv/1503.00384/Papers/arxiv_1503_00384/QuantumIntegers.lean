/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, "A Formula for the
Jones-Wenzl Projections", arXiv:1503.00384 (v1), https://arxiv.org/abs/1503.00384. Original
paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Quantum integers (Section 1)

The paper works over `ℂ(q)` with the quantum integers `[n] = (qⁿ - q⁻ⁿ) / (q - q⁻¹)`. All of its
arguments only use the recurrence `[n + 2] = [2] [n + 1] - [n]` and the invertibility of the
quantum integers that appear as denominators, so we work throughout with `TauCeti.qInt R δ n`,
the quantum integer `[n]` at `[2] = δ` in an arbitrary commutative ring `R`, and specialise to
`ℂ(q)` at the end.

## Main results

* `qInt_lemma`: **Lemma 1.1**, `[m - a] + [m + 1] [a] = [m] [a + 1]` for `a ≤ m`.
* `quantumInteger_lemma`: the same identity for `TauCeti.quantumInteger q` in a field.
* `qFactorial`: the quantum factorial `[n]! = [n] [n - 1] ⋯ [1]`.
* `isUnit_qInt_ratFunc`: every `[k]` with `k ≥ 1` is invertible in `K(q)`.
-/

public section

open TauCeti

namespace Papers.arxiv_1503_00384

section CommRing

variable {R : Type*} [CommRing R]

/-- **Lemma 1.1**: if `a ≤ m` then `[m - a] + [m + 1] [a] = [m] [a + 1]`. -/
theorem qInt_lemma (δ : R) {m a : ℕ} (h : a ≤ m) :
    qInt R δ (m - a) + qInt R δ (m + 1) * qInt R δ a = qInt R δ m * qInt R δ (a + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_sub_cancel_left]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a + 1 + d + 1 = (a + d) + 2 by omega, show a + 1 + d = a + d + 1 by omega,
      show a + 1 + 1 = a + 2 from rfl, qInt_add_two, qInt_add_two]
    linear_combination ih

/-- The quantum integer recurrence in the form `[m] + [m - 2] = [2] [m - 1]`, for `2 ≤ m`. -/
theorem qInt_add_qInt_sub_two (δ : R) {m : ℕ} (hm : 2 ≤ m) :
    qInt R δ m + qInt R δ (m - 2) = qInt R δ 2 * qInt R δ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, qInt_two, show k + 2 - 1 = k + 1 by omega]
  linear_combination qInt_add_two δ k

variable (R) in
/-- The quantum factorial `[n]! = [n] [n - 1] ⋯ [1]` at `[2] = δ`. -/
noncomputable def qFactorial (δ : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, qInt R δ (j + 1)

/-- The empty quantum factorial is `[0]! = 1`. -/
@[simp]
theorem qFactorial_zero (δ : R) : qFactorial R δ 0 = 1 := by
  simp [qFactorial]

/-- Recurrence for the quantum factorial: `[n + 1]! = [n]! * [n + 1]`. -/
theorem qFactorial_succ (δ : R) (n : ℕ) :
    qFactorial R δ (n + 1) = qFactorial R δ n * qInt R δ (n + 1) := by
  simp [qFactorial, Finset.prod_range_succ]

/-- If `[1], …, [n]` are units then so is `[n]!`. -/
theorem isUnit_qFactorial (δ : R) {n : ℕ} (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) :
    IsUnit (qFactorial R δ n) :=
  (IsUnit.prod_iff (f := fun j ↦ qInt R δ (j + 1))).mpr fun j hj ↦
    h _ (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)

/-- `1 / [n + 1]! = (1 / [n + 1]) (1 / [n]!)`. -/
theorem inverse_qFactorial_succ (δ : R) {n : ℕ} :
    Ring.inverse (qFactorial R δ (n + 1)) =
      Ring.inverse (qInt R δ (n + 1)) * Ring.inverse (qFactorial R δ n) := by
  rw [qFactorial_succ, Ring.mul_inverse_rev]

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Lemma 1.1** for the quantum integers `[n] = (qⁿ - q⁻ⁿ) / (q - q⁻¹)` in a field:
if `a ≤ m` then `[m - a] + [m + 1] [a] = [m] [a + 1]`. -/
theorem quantumInteger_lemma (q : K) {m a : ℕ} (h : a ≤ m) :
    quantumInteger q (m - a : ℕ) + quantumInteger q (m + 1 : ℕ) * quantumInteger q a =
      quantumInteger q m * quantumInteger q (a + 1 : ℕ) := by
  rw [Int.ofNat_sub h, quantumInteger_sub]
  push_cast
  ring

/-- At a generic quantum parameter `q`, every quantum integer `[k]` with `k ≥ 1` is a unit. -/
theorem isUnit_qInt_of_isGeneric {q : K} (hq : IsGenericQuantumParameter q) {k : ℕ}
    (hk : 1 ≤ k) : IsUnit (qInt K (q + q⁻¹) k) := by
  rw [qInt_add_inv_eq_quantumInteger hq.sub_inv_ne_zero]
  exact (quantumInteger_ne_zero hq (by omega)).isUnit

/-- The formal variable of `K(q)` is a generic quantum parameter: it is not a root of unity. -/
theorem isGenericQuantumParameter_ratFuncX :
    IsGenericQuantumParameter (RatFunc.X : RatFunc K) := by
  refine isGenericQuantumParameter_iff.mpr ⟨RatFunc.X_ne_zero, fun n hn hpow ↦ ?_⟩
  have hpoly : (Polynomial.X : Polynomial K) ^ n = 1 :=
    RatFunc.algebraMap_injective K (by rw [map_pow, RatFunc.algebraMap_X, hpow, map_one])
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega

/-- Every quantum integer `[k]` with `k ≥ 1` is a unit in `K(q)`. -/
theorem isUnit_qInt_ratFunc {k : ℕ} (hk : 1 ≤ k) :
    IsUnit (qInt (RatFunc K) (RatFunc.X + RatFunc.X⁻¹) k) :=
  isUnit_qInt_of_isGeneric isGenericQuantumParameter_ratFuncX hk

end Field

end Papers.arxiv_1503_00384
