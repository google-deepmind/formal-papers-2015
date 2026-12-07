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

public import PaperLib.Optimization.FirstOrder.Hobo.Quadratization
public import Papers.arxiv_1508_04816.GeneralTheory

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quick Example of the Deduc-Reduc Method

Formalization of Section II and Section II.A of Tanburn, Okada, and Dattani (`arXiv:1508.04816v2`),
*Reducing multi-qubit interactions in adiabatic quantum computation. Part 1: The "deduc-reduc"
method and its application to quantum factorization of numbers*, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Binary system and unique solution**: `quickSystemHolds`, `quickSolution`,
  `isBinaryVec_quickSolution`, `quickSystemHolds_iff_eq_quickSolution`.
- **Sum-of-squares and expanded quartic Hamiltonian**: `quickSosPoly`, `quickExpandedPoly`,
  `eval_quickExpandedPoly_eq_sos`, `mvPolyToPseudoBoolean_quickExpandedPoly_eq_sos`,
  `eval_quickExpandedPoly_nonneg`, `eval_quickExpandedPoly_eq_zero_iff`,
  `isGroundState_quickExpandedPoly_iff`, `isZeroGroundState_quickExpandedPoly_iff`,
  `pseudoBooleanDeg_quickExpandedPoly`, `not_exists_quboObj_eq_quickExpandedPoly`.
- **Valid deductions**: `binary_sum_three_eq_one_imp_pairwise_mul_zero`,
  `quickDeduction_x1x2`, `quickDeduction_x2x3`, `quickDeduction_x3x1`.
- **Naive substitution counterexample**: `quickNaivePoly`, `eval_quickNaivePoly_quickSolution`,
  `eval_quickNaivePoly_negThree`, `eval_quickNaivePoly_negTwo`,
  `not_isGroundState_quickNaivePoly_quickSolution`, `isGroundState_quickNaivePoly_iff`.
- **Three-step deduc-reduc reduction**: `quickStep1Poly`, `quickStep2Poly`, `quickReducedPoly`,
  `quickStep1_isGroundState_iff`, `quickStep2_isGroundState_iff`, `quickStep3_isGroundState_iff`,
  `isGroundState_quickReducedPoly_iff`, `eval_quickReducedPoly_eq_zero_iff`,
  `pseudoBooleanDeg_quickReducedPoly_le_two`, `pseudoBooleanDeg_quickReducedPoly`.
- **Quadratic term removal and QUBO realization**: `quickFinalPoly`,
  `quickStep4_isGroundState_iff`, `isGroundState_quickFinalPoly_iff`,
  `eval_quickFinalPoly_eq_zero_iff`, `pseudoBooleanDeg_quickFinalPoly`,
  `quickFinalQuboMatrix`, `quickFinalQuboLinear`, `quboObj_quickFinal_eq_eval`,
  `quboObj_quickFinal_eq_evalPseudoBoolean`, `isQUBOMinSol_quickFinal_iff`.

## Source correspondence

- Section II, Eqs. (1)–(3) (`main.tex:203-207`): `quickSystemHolds`, `quickSolution`,
  `quickSystemHolds_iff_eq_quickSolution`.
- Section II, Eqs. (4)–(5) (sum-of-squares) and Eqs. (6)–(7) (expanded quartic Hamiltonian,
  `main.tex:215-220`): `quickSosPoly`, `quickExpandedPoly`, `eval_quickExpandedPoly_eq_sos`,
  `isGroundState_quickExpandedPoly_iff`, `pseudoBooleanDeg_quickExpandedPoly`,
  `not_exists_quboObj_eq_quickExpandedPoly`.
- Section II.A, Eq. (12) (`main.tex:300-305`): `binary_sum_three_eq_one_imp_pairwise_mul_zero`,
  `quickDeduction_x1x2`, `quickDeduction_x2x3`, `quickDeduction_x3x1`.
- Section II.A, Eq. (13) (naive substitution, `main.tex:308-320`): `quickNaivePoly`,
  `eval_quickNaivePoly_quickSolution`, `eval_quickNaivePoly_negThree`,
  `eval_quickNaivePoly_negTwo`, `not_isGroundState_quickNaivePoly_quickSolution`,
  `isGroundState_quickNaivePoly_iff`.
- Section II.A, Eqs. (14)–(15) (deduc-reduc three-step reduction, `main.tex:323-380`):
  `quickStep1Poly`, `quickStep2Poly`, `quickReducedPoly`, `quickStep1_isGroundState_iff`,
  `quickStep2_isGroundState_iff`, `quickStep3_isGroundState_iff`,
  `isGroundState_quickReducedPoly_iff`, `eval_quickReducedPoly_eq_zero_iff`,
  `pseudoBooleanDeg_quickReducedPoly`.
- Section II.A, Eq. (16) (removing quadratic terms, `main.tex:386-405`): `quickFinalPoly`,
  `quickStep4_isGroundState_iff`, `isGroundState_quickFinalPoly_iff`,
  `eval_quickFinalPoly_eq_zero_iff`, `pseudoBooleanDeg_quickFinalPoly`,
  `quickFinalQuboMatrix`, `quickFinalQuboLinear`, `quboObj_quickFinal_eq_evalPseudoBoolean`,
  `isQUBOMinSol_quickFinal_iff`.
-/

public section

namespace Papers.arxiv_1508_04816

open PaperLib.UnitCommitment Optimization.Hobo Optimization.Qubo
open MvPolynomial (X)

/-! ### Five-Variable Binary System and Unique Solution -/

section BinarySystem

/-- Five-variable polynomial system defining the example factoring instance. -/
def quickSystemHolds {R : Type*} [Ring R] (x : Fin 5 → R) : Prop :=
  x 0 + x 1 + x 2 = 1 ∧ x 0 * x 3 + x 1 * x 4 = x 2 ∧ x 0 + 2 * x 1 = x 2 + 2 * x 3

/-- Definitional equality for `quickSystemHolds`. -/
theorem quickSystemHolds_def {R : Type*} [Ring R] (x : Fin 5 → R) : quickSystemHolds x =
    (x 0 + x 1 + x 2 = 1 ∧ x 0 * x 3 + x 1 * x 4 = x 2 ∧ x 0 + 2 * x 1 = x 2 + 2 * x 3) := by
  rfl

/-- Characterization of `quickSystemHolds`. -/
@[simp, grind =] theorem quickSystemHolds_iff {R : Type*} [Ring R] (x : Fin 5 → R) :
    quickSystemHolds x ↔
      (x 0 + x 1 + x 2 = 1 ∧ x 0 * x 3 + x 1 * x 4 = x 2 ∧ x 0 + 2 * x 1 = x 2 + 2 * x 3) := by
  rfl

/-- Unique binary solution `![0, 1, 0, 1, 0]` to `quickSystemHolds`. -/
def quickSolution : Fin 5 → ℤ := ![0, 1, 0, 1, 0]
/-- Definitional equality for `quickSolution`. -/
theorem quickSolution_def : quickSolution = ![0, 1, 0, 1, 0] := by rfl
/-- Coordinate `0` of `quickSolution` is `0`. -/
@[simp] theorem quickSolution_zero : quickSolution 0 = 0 := by rfl
/-- Coordinate `1` of `quickSolution` is `1`. -/
@[simp] theorem quickSolution_one : quickSolution 1 = 1 := by rfl
/-- Coordinate `2` of `quickSolution` is `0`. -/
@[simp] theorem quickSolution_two : quickSolution 2 = 0 := by rfl
/-- Coordinate `3` of `quickSolution` is `1`. -/
@[simp] theorem quickSolution_three : quickSolution 3 = 1 := by rfl
/-- Coordinate `4` of `quickSolution` is `0`. -/
@[simp] theorem quickSolution_four : quickSolution 4 = 0 := by rfl

/-- `quickSolution` is a binary vector. -/
theorem isBinaryVec_quickSolution : IsBinaryVec quickSolution :=
  (isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp

/-- `quickSolution` satisfies `quickSystemHolds`. -/
theorem quickSystemHolds_quickSolution : quickSystemHolds quickSolution := by
  rw [quickSystemHolds_iff]; decide

/-- A binary vector `x : Fin 5 → ℤ` satisfies `quickSystemHolds` iff `x = quickSolution`. -/
theorem quickSystemHolds_iff_eq_quickSolution {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    quickSystemHolds x ↔ x = quickSolution := by
  refine ⟨fun hsys ↦ ?_, fun h ↦ h ▸ quickSystemHolds_quickSolution⟩
  rw [quickSystemHolds_iff] at hsys
  rcases hsys with ⟨he1, he2, he3⟩
  have hbin := (isBinaryVec_iff x).mp hx
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
    rcases hbin 2 with h2 | h2 <;> rcases hbin 3 with h3 | h3 <;> rcases hbin 4 with h4 | h4
  all_goals try (simp only [h0, h1, h2, h3, h4] at he1 he2 he3; omega)
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

end BinarySystem

/-! ### Sum-of-Squares and Expanded Quartic Hamiltonian -/

section ExpandedHamiltonian

/-- Sum-of-squares objective polynomial for `quickSystemHolds`. -/
noncomputable def quickSosPoly : MvPolynomial (Fin 5) ℤ :=
  (X 0 + X 1 + X 2 - 1) ^ 2 + (X 0 * X 3 + X 1 * X 4 - X 2) ^ 2 +
    (X 0 + 2 * X 1 - X 2 - 2 * X 3) ^ 2

/-- Definitional equality for `quickSosPoly`. -/
theorem quickSosPoly_def : quickSosPoly =
    (X 0 + X 1 + X 2 - 1) ^ 2 + (X 0 * X 3 + X 1 * X 4 - X 2) ^ 2 +
      (X 0 + 2 * X 1 - X 2 - 2 * X 3) ^ 2 := by rfl

/-- Evaluation formula for `quickSosPoly`. -/
@[simp, grind =] theorem eval_quickSosPoly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickSosPoly =
      (x 0 + x 1 + x 2 - 1) ^ 2 + (x 0 * x 3 + x 1 * x 4 - x 2) ^ 2 +
        (x 0 + 2 * x 1 - x 2 - 2 * x 3) ^ 2 := by
  rw [quickSosPoly_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, MvPolynomial.eval_X]

/-- Multilinear expanded quartic Hamiltonian polynomial. -/
noncomputable def quickExpandedPoly : MvPolynomial (Fin 5) ℤ :=
  2 * X 0 * X 1 * X 3 * X 4 - 2 * X 0 * X 2 * X 3 - 2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 +
    6 * X 0 * X 1 - 3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 +
    X 2 + 4 * X 3 + 1

/-- Definitional equality for `quickExpandedPoly`. -/
theorem quickExpandedPoly_def : quickExpandedPoly =
    2 * X 0 * X 1 * X 3 * X 4 - 2 * X 0 * X 2 * X 3 - 2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 +
      6 * X 0 * X 1 - 3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 +
      X 2 + 4 * X 3 + 1 := by rfl

/-- Evaluation formula for `quickExpandedPoly`. -/
@[simp, grind =] theorem eval_quickExpandedPoly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickExpandedPoly =
      2 * x 0 * x 1 * x 3 * x 4 - 2 * x 0 * x 2 * x 3 - 2 * x 1 * x 2 * x 4 - 2 * x 1 * x 2 +
        6 * x 0 * x 1 - 3 * x 0 * x 3 - 8 * x 1 * x 3 + x 1 * x 4 + 3 * x 1 + 4 * x 2 * x 3 +
        x 2 + 4 * x 3 + 1 := by
  rw [quickExpandedPoly_def]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.eval_X]

/-- On every binary vector, `quickExpandedPoly` agrees with `quickSosPoly`. -/
theorem eval_quickExpandedPoly_eq_sos {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    MvPolynomial.eval x quickExpandedPoly = MvPolynomial.eval x quickSosPoly := by
  have hsos : MvPolynomial.eval x quickSosPoly =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * x 0 * x 1 + 2 * x 0 * x 2 + 2 * x 1 * x 2 -
        2 * x 0 - 2 * x 1 - 2 * x 2 + 1) +
      (x 0 ^ 2 * x 3 ^ 2 + x 1 ^ 2 * x 4 ^ 2 + x 2 ^ 2 + 2 * x 0 * x 1 * x 3 * x 4 -
        2 * x 0 * x 2 * x 3 - 2 * x 1 * x 2 * x 4) +
      (x 0 ^ 2 + 4 * x 1 ^ 2 + x 2 ^ 2 + 4 * x 3 ^ 2 + 4 * x 0 * x 1 - 2 * x 0 * x 2 -
        4 * x 0 * x 3 - 4 * x 1 * x 2 - 8 * x 1 * x 3 + 4 * x 2 * x 3) := by
    rw [eval_quickSosPoly]; ring
  rw [hsos, hx.sq_eq 0, hx.sq_eq 1, hx.sq_eq 2, hx.sq_eq 3, hx.sq_eq 4, eval_quickExpandedPoly]
  ring

/-- `quickExpandedPoly` and `quickSosPoly` induce identical pseudo-Boolean coefficients. -/
theorem mvPolyToPseudoBoolean_quickExpandedPoly_eq_sos :
    mvPolyToPseudoBoolean quickExpandedPoly = mvPolyToPseudoBoolean quickSosPoly := by
  rw [← evalPseudoBoolean_eq_on_binary_iff]
  exact fun x hx ↦ by
    rw [evalPseudoBoolean_mvPolyToPseudoBoolean _ hx,
      evalPseudoBoolean_mvPolyToPseudoBoolean _ hx, eval_quickExpandedPoly_eq_sos hx]

/-- `quickExpandedPoly` is nonnegative on all binary vectors. -/
theorem eval_quickExpandedPoly_nonneg {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    0 ≤ MvPolynomial.eval x quickExpandedPoly := by
  rw [eval_quickExpandedPoly_eq_sos hx, eval_quickSosPoly]
  linarith [sq_nonneg (x 0 + x 1 + x 2 - 1), sq_nonneg (x 0 * x 3 + x 1 * x 4 - x 2),
    sq_nonneg (x 0 + 2 * x 1 - x 2 - 2 * x 3)]

/-- `quickExpandedPoly` evaluates to `0` at `quickSolution`. -/
theorem eval_quickExpandedPoly_quickSolution :
    MvPolynomial.eval quickSolution quickExpandedPoly = 0 := by
  rw [eval_quickExpandedPoly_eq_sos isBinaryVec_quickSolution, eval_quickSosPoly]; simp

/-- A binary vector zeroes `quickExpandedPoly` iff it equals `quickSolution`. -/
theorem eval_quickExpandedPoly_eq_zero_iff {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    MvPolynomial.eval x quickExpandedPoly = 0 ↔ x = quickSolution := by
  rw [eval_quickExpandedPoly_eq_sos hx, eval_quickSosPoly,
    ← quickSystemHolds_iff_eq_quickSolution hx, quickSystemHolds_iff]
  have ha : 0 ≤ (x 0 + x 1 + x 2 - 1) ^ 2 := sq_nonneg _
  have hb : 0 ≤ (x 0 * x 3 + x 1 * x 4 - x 2) ^ 2 := sq_nonneg _
  have hc : 0 ≤ (x 0 + 2 * x 1 - x 2 - 2 * x 3) ^ 2 := sq_nonneg _
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]; norm_num⟩
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · linarith [sq_eq_zero_iff.mp (by linarith : (x 0 + 2 * x 1 - x 2 - 2 * x 3) ^ 2 = 0)]

/-- Zero ground states of `quickExpandedPoly` coincide with `{quickSolution}`. -/
theorem isZeroGroundState_quickExpandedPoly_iff (x : Fin 5 → ℤ) :
    IsZeroGroundState (fun y ↦ MvPolynomial.eval y quickExpandedPoly) x ↔ x = quickSolution := by
  rw [isZeroGroundState_iff]
  exact ⟨fun ⟨hx, hz⟩ ↦ (eval_quickExpandedPoly_eq_zero_iff hx).mp hz,
    fun h ↦ h ▸ ⟨isBinaryVec_quickSolution, eval_quickExpandedPoly_quickSolution⟩⟩

/-- Ground states of `quickExpandedPoly` coincide with `{quickSolution}`. -/
theorem isGroundState_quickExpandedPoly_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickExpandedPoly) x ↔ x = quickSolution := by
  rw [isGroundState_iff_isZeroGroundState (fun _ hy ↦ eval_quickExpandedPoly_nonneg hy)
    ⟨quickSolution, isBinaryVec_quickSolution, eval_quickExpandedPoly_quickSolution⟩]
  exact isZeroGroundState_quickExpandedPoly_iff x

private lemma td_add {p q : MvPolynomial (Fin 5) ℤ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)
private lemma td_sub {p q : MvPolynomial (Fin 5) ℤ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d := by
  rw [sub_eq_add_neg, ← neg_one_smul ℤ q]
  exact td_add hp ((MvPolynomial.totalDegree_smul_le _ _).trans hq)
private lemma td_neg {p : MvPolynomial (Fin 5) ℤ} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (-p).totalDegree ≤ d := by
  rw [← neg_one_smul ℤ p]; exact (MvPolynomial.totalDegree_smul_le _ _).trans hp
private lemma td_X (i : Fin 5) {d : ℕ} (hd : 1 ≤ d) :
    (X i : MvPolynomial (Fin 5) ℤ).totalDegree ≤ d := by
  simpa [MvPolynomial.totalDegree_X] using hd
private lemma td_nat_X (n : ℕ) [n.AtLeastTwo] (i : Fin 5) {d : ℕ} (hd : 1 ≤ d) :
    ((OfNat.ofNat n : MvPolynomial (Fin 5) ℤ) * X i).totalDegree ≤ d := by
  have hC : (OfNat.ofNat n : MvPolynomial (Fin 5) ℤ).totalDegree = 0 := by
    rw [show (OfNat.ofNat n : MvPolynomial (Fin 5) ℤ) =
      MvPolynomial.C (OfNat.ofNat n) from (map_ofNat MvPolynomial.C n).symm,
      MvPolynomial.totalDegree_C]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC, zero_add]; exact td_X i hd)
private lemma td_X_mul {p : MvPolynomial (Fin 5) ℤ} {d : ℕ} (hp : p.totalDegree ≤ d) (i : Fin 5) :
    (p * X i).totalDegree ≤ d + 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp (td_X i (le_refl 1)))
private lemma td_XX (i j : Fin 5) {d : ℕ} (hd : 2 ≤ d) :
    (X i * X j : MvPolynomial (Fin 5) ℤ).totalDegree ≤ d :=
  (td_X_mul (td_X i (le_refl 1)) j).trans hd
private lemma td_nat_XX (n : ℕ) [n.AtLeastTwo] (i j : Fin 5) {d : ℕ} (hd : 2 ≤ d) :
    ((OfNat.ofNat n : MvPolynomial (Fin 5) ℤ) * X i * X j).totalDegree ≤ d :=
  (td_X_mul (td_nat_X n i (le_refl 1)) j).trans hd
private lemma td_nat_XXX (n : ℕ) [n.AtLeastTwo] (i j k : Fin 5) :
    ((OfNat.ofNat n : MvPolynomial (Fin 5) ℤ) * X i * X j * X k).totalDegree ≤ 3 :=
  td_X_mul (td_nat_XX n i j (le_refl 2)) k

private lemma totalDegree_quickExpandedRest_le :
    (quickExpandedPoly - 2 * X 0 * X 1 * X 3 * X 4).totalDegree ≤ 3 := by
  have heq : quickExpandedPoly - 2 * X 0 * X 1 * X 3 * X 4 =
      -(2 * X 0 * X 2 * X 3) - 2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 + 6 * X 0 * X 1 -
        3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 +
        4 * X 3 + 1 := by
    rw [quickExpandedPoly_def]; ring
  rw [heq]
  refine td_add (td_add (td_add (td_add (td_add (td_add (td_sub (td_sub (td_add (td_sub (td_sub
    (td_neg (td_nat_XXX 2 0 2 3)) (td_nat_XXX 2 1 2 4)) (td_nat_XX 2 1 2 (by omega)))
    (td_nat_XX 6 0 1 (by omega))) (td_nat_XX 3 0 3 (by omega))) (td_nat_XX 8 1 3 (by omega)))
    (td_XX 1 4 (by omega))) (td_nat_X 3 1 (by omega))) (td_nat_XX 4 2 3 (by omega)))
    (td_X 2 (by omega))) (td_nat_X 4 3 (by omega))) (by simp)

private lemma mvPolyToPseudoBoolean_quickExpandedPoly_S4 :
    mvPolyToPseudoBoolean quickExpandedPoly ({0, 1, 3, 4} : Finset (Fin 5)) = 2 := by
  let lead : MvPolynomial (Fin 5) ℤ := 2 * X 0 * X 1 * X 3 * X 4
  let rest : MvPolynomial (Fin 5) ℤ := quickExpandedPoly - lead
  have hlead : mvPolyToPseudoBoolean lead =
      fun S ↦ if S = ({0, 1, 3, 4} : Finset (Fin 5)) then 2 else 0 := by
    symm; rw [← eq_mvPolyToPseudoBoolean_iff]; intro x _
    rw [evalPseudoBoolean_ite_eq]
    have hprod : (∏ v ∈ ({0, 1, 3, 4} : Finset (Fin 5)), x v) = x 0 * x 1 * x 3 * x 4 := by
      simp [Finset.prod_insert]; ring
    rw [hprod]; simp only [lead, map_mul, map_ofNat, MvPolynomial.eval_X]; ring
  have hrest : mvPolyToPseudoBoolean rest ({0, 1, 3, 4} : Finset (Fin 5)) = 0 :=
    isOrderBounded_mvPolyToPseudoBoolean_of_totalDegree_le totalDegree_quickExpandedRest_le
      ({0, 1, 3, 4} : Finset (Fin 5)) (by decide)
  rw [show quickExpandedPoly = lead + rest by simp [rest], mvPolyToPseudoBoolean_add,
    Pi.add_apply, hlead, hrest]; simp

/-- The multilinear degree of `quickExpandedPoly` is `4`. -/
theorem pseudoBooleanDeg_quickExpandedPoly :
    pseudoBooleanDeg (mvPolyToPseudoBoolean quickExpandedPoly) = 4 := by
  have hdeg4 : quickExpandedPoly.totalDegree ≤ 4 := by
    have hsplit : quickExpandedPoly =
        (quickExpandedPoly - 2 * X 0 * X 1 * X 3 * X 4) + 2 * X 0 * X 1 * X 3 * X 4 := by ring
    rw [hsplit]
    exact td_add (totalDegree_quickExpandedRest_le.trans (by omega))
      (td_X_mul (td_nat_XXX 2 0 1 3) 4)
  have hb := isOrderBounded_mvPolyToPseudoBoolean_of_totalDegree_le hdeg4
  rw [show (4 : ℕ) = ({0, 1, 3, 4} : Finset (Fin 5)).card by decide] at hb ⊢
  exact pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded hb (by
    rw [mvPolyToPseudoBoolean_quickExpandedPoly_S4]; decide)

private lemma mvPolyToPseudoBoolean_map_intCast {V : Type*} (p : MvPolynomial V ℤ)
    (S : Finset V) : mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) p) S =
      ((mvPolyToPseudoBoolean p S : ℤ) : ℝ) := by
  classical
  rw [mvPolyToPseudoBoolean_def, mvPolyToPseudoBoolean_def,
    MvPolynomial.support_map_of_injective p (Int.cast_injective (α := ℝ)), Int.cast_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [MvPolynomial.coeff_map]; rfl

/-- No 5-variable QUBO objective agrees with `quickExpandedPoly` on `{0, 1}^5`. -/
theorem not_exists_quboObj_eq_quickExpandedPoly :
    ¬ ∃ (A : Matrix (Fin 5) (Fin 5) ℝ) (b : Fin 5 → ℝ) (c₀ : ℝ),
      ∀ x : Fin 5 → ℝ, IsBinaryVec x →
        evalPseudoBoolean
          (mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) quickExpandedPoly)) x =
          quboObj A b c₀ x := by
  have hne : mvPolyToPseudoBoolean
      (MvPolynomial.map (Int.castRingHom ℝ) quickExpandedPoly)
      ({0, 1, 3, 4} : Finset (Fin 5)) ≠ 0 := by
    rw [mvPolyToPseudoBoolean_map_intCast, mvPolyToPseudoBoolean_quickExpandedPoly_S4]; norm_num
  have hge4 : 4 ≤ pseudoBooleanDeg
      (mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) quickExpandedPoly)) := by
    simpa [show ({0, 1, 3, 4} : Finset (Fin 5)).card = 4 by decide] using
      le_pseudoBooleanDeg_of_ne_zero hne
  exact not_exists_quboObj_eq_on_binary_of_two_lt_deg (by omega)

end ExpandedHamiltonian

/-! ### Valid Binary Deductions -/

section ValidDeductions

/-- From `x 0 + x 1 + x 2 = 1` on a binary vector, every pairwise product among `x 0, x 1, x 2`
is zero. -/
theorem binary_sum_three_eq_one_imp_pairwise_mul_zero {R : Type*}
    [Ring R] [PartialOrder R] [IsOrderedRing R] [Nontrivial R]
    {x : Fin 5 → R} (hx : IsBinaryVec x) (hsum : x 0 + x 1 + x 2 = 1) :
    x 0 * x 1 = 0 ∧ x 1 * x 2 = 0 ∧ x 2 * x 0 = 0 := by
  have hbin := (isBinaryVec_iff x).mp hx
  have h2ne1 : (1 : R) + 1 ≠ 1 := (lt_add_of_pos_right 1 (zero_lt_one (α := R))).ne'
  have h3ne1 : (1 : R) + 1 + 1 ≠ 1 := fun h ↦
    (lt_add_of_pos_right (1 : R) (add_pos zero_lt_one zero_lt_one)).ne'
      (by rw [← add_assoc]; exact h)
  rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;> rcases hbin 2 with h2 | h2
  all_goals simp only [h0, h1, h2, zero_add, add_zero] at hsum
  all_goals first | (simp [h0, h1, h2]; done) | exact absurd hsum h2ne1 | exact absurd hsum h3ne1

/-- Valid deduction `x 0 * x 1 = 0` for `quickExpandedPoly`. -/
theorem quickDeduction_x1x2 :
    IsValidDeduction (fun y ↦ MvPolynomial.eval y quickExpandedPoly) (fun y ↦ y 0 * y 1) 0 := by
  rw [isValidDeduction_iff]; intro x hx
  have hsol := (isGroundState_quickExpandedPoly_iff x).mp hx; subst hsol; simp

/-- Valid deduction `x 1 * x 2 = 0` for `quickExpandedPoly`. -/
theorem quickDeduction_x2x3 :
    IsValidDeduction (fun y ↦ MvPolynomial.eval y quickExpandedPoly) (fun y ↦ y 1 * y 2) 0 := by
  rw [isValidDeduction_iff]; intro x hx
  have hsol := (isGroundState_quickExpandedPoly_iff x).mp hx; subst hsol; simp

/-- Valid deduction `x 2 * x 0 = 0` for `quickExpandedPoly`. -/
theorem quickDeduction_x3x1 :
    IsValidDeduction (fun y ↦ MvPolynomial.eval y quickExpandedPoly) (fun y ↦ y 2 * y 0) 0 := by
  rw [isValidDeduction_iff]; intro x hx
  have hsol := (isGroundState_quickExpandedPoly_iff x).mp hx; subst hsol; simp

end ValidDeductions

/-! ### Naive Substitution Counterexample -/

section NaiveSubstitution

/-- Polynomial obtained by naively substituting `x₁ x₂ = x₂ x₃ = x₃ x₁ = 0` into
`quickExpandedPoly`. -/
noncomputable def quickNaivePoly : MvPolynomial (Fin 5) ℤ :=
  -3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 + 4 * X 3 + 1

/-- Definitional equality for `quickNaivePoly`. -/
theorem quickNaivePoly_def : quickNaivePoly =
    -3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 + 4 * X 3 + 1 := by
  rfl

/-- Evaluation formula for `quickNaivePoly`. -/
@[simp, grind =] theorem eval_quickNaivePoly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickNaivePoly =
      -3 * x 0 * x 3 - 8 * x 1 * x 3 + x 1 * x 4 + 3 * x 1 + 4 * x 2 * x 3 + x 2 + 4 * x 3 + 1 := by
  rw [quickNaivePoly_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, MvPolynomial.eval_X]

/-- `quickNaivePoly` still evaluates to `0` at `quickSolution`. -/
theorem eval_quickNaivePoly_quickSolution : MvPolynomial.eval quickSolution quickNaivePoly = 0 := by
  simp
/-- `quickNaivePoly` attains `-3` at `![1, 1, 0, 1, 0]`. -/
theorem eval_quickNaivePoly_negThree : MvPolynomial.eval ![1, 1, 0, 1, 0] quickNaivePoly = -3 := by
  simp
/-- `quickNaivePoly` attains `-2` at `![1, 1, 0, 1, 1]`. -/
theorem eval_quickNaivePoly_negTwo : MvPolynomial.eval ![1, 1, 0, 1, 1] quickNaivePoly = -2 := by
  simp

/-- `quickSolution` is not a ground state of `quickNaivePoly`. -/
theorem not_isGroundState_quickNaivePoly_quickSolution :
    ¬ IsGroundState (fun y ↦ MvPolynomial.eval y quickNaivePoly) quickSolution := by
  intro hgs
  have hx1 : IsBinaryVec (![1, 1, 0, 1, 0] : Fin 5 → ℤ) :=
    (isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp
  have hle := hgs.le_of_isBinaryVec hx1
  rw [eval_quickNaivePoly_quickSolution, eval_quickNaivePoly_negThree] at hle; omega

/-- Ground states of `quickNaivePoly` coincide with `{![1, 1, 0, 1, 0]}`. -/
theorem isGroundState_quickNaivePoly_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickNaivePoly) x ↔ x = ![1, 1, 0, 1, 0] := by
  have hx1 : IsBinaryVec (![1, 1, 0, 1, 0] : Fin 5 → ℤ) :=
    (isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp
  have hmin : ∀ y : Fin 5 → ℤ, IsBinaryVec y → -3 ≤ MvPolynomial.eval y quickNaivePoly := by
    intro y hy; rw [eval_quickNaivePoly]
    rcases (isBinaryVec_iff y).mp hy 3 with h3 | h3
    · have h14 : 0 ≤ y 1 * y 4 := mul_nonneg (hy.nonneg 1) (hy.nonneg 4)
      rw [h3]; linarith [hy.nonneg 1, hy.nonneg 2]
    · have h0 : -3 ≤ -3 * y 0 := by linarith [hy.le_one 0]
      have h1 : -5 ≤ -5 * y 1 + y 1 * y 4 := by
        linarith [hy.le_one 1, mul_nonneg (hy.nonneg 1) (hy.nonneg 4)]
      have h2 : 0 ≤ 5 * y 2 := by linarith [hy.nonneg 2]
      rw [h3]; linarith
  refine ⟨fun hgs ↦ ?_, fun h ↦ ?_⟩
  · have hle := hgs.le_of_isBinaryVec hx1
    rw [eval_quickNaivePoly_negThree] at hle
    have heq : MvPolynomial.eval x quickNaivePoly = -3 := le_antisymm hle (hmin x hgs.isBinaryVec)
    rw [eval_quickNaivePoly] at heq
    have hx := (isBinaryVec_iff x).mp hgs.isBinaryVec
    rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;>
      rcases hx 2 with h2 | h2 <;> rcases hx 3 with h3 | h3 <;> rcases hx 4 with h4 | h4
    all_goals try (simp only [h0, h1, h2, h3, h4] at heq; omega)
    ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
  · subst h; rw [isGroundState_iff]
    exact ⟨hx1, fun y hy ↦ by rw [eval_quickNaivePoly_negThree]; exact hmin y hy⟩

end NaiveSubstitution

/-! ### Three-Step Deduc-Reduc Reduction to Quadratic Polynomial -/

section DeducReducSteps

/-- Polynomial after reducing `2 x₁ x₂ x₄ x₅ → 2 x₁ x₂`. -/
noncomputable def quickStep1Poly : MvPolynomial (Fin 5) ℤ :=
  -2 * X 0 * X 2 * X 3 - 2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 + 8 * X 0 * X 1 - 3 * X 0 * X 3 -
    8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 + 4 * X 3 + 1

/-- Definitional equality for `quickStep1Poly`. -/
theorem quickStep1Poly_def : quickStep1Poly =
    -2 * X 0 * X 2 * X 3 - 2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 + 8 * X 0 * X 1 - 3 * X 0 * X 3 -
      8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 + 4 * X 3 + 1 := by rfl

/-- Evaluation formula for `quickStep1Poly`. -/
@[simp, grind =] theorem eval_quickStep1Poly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickStep1Poly =
      -2 * x 0 * x 2 * x 3 - 2 * x 1 * x 2 * x 4 - 2 * x 1 * x 2 + 8 * x 0 * x 1 - 3 * x 0 * x 3 -
        8 * x 1 * x 3 + x 1 * x 4 + 3 * x 1 + 4 * x 2 * x 3 + x 2 + 4 * x 3 + 1 := by
  rw [quickStep1Poly_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, MvPolynomial.eval_X]

/-- Polynomial after also reducing `-2 x₁ x₃ x₄ → 0`. -/
noncomputable def quickStep2Poly : MvPolynomial (Fin 5) ℤ :=
  -2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 + 8 * X 0 * X 1 - 3 * X 0 * X 3 - 8 * X 1 * X 3 +
    X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 + 4 * X 3 + 1

/-- Definitional equality for `quickStep2Poly`. -/
theorem quickStep2Poly_def : quickStep2Poly =
    -2 * X 1 * X 2 * X 4 - 2 * X 1 * X 2 + 8 * X 0 * X 1 - 3 * X 0 * X 3 - 8 * X 1 * X 3 +
      X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 + X 2 + 4 * X 3 + 1 := by rfl

/-- Evaluation formula for `quickStep2Poly`. -/
@[simp, grind =] theorem eval_quickStep2Poly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickStep2Poly =
      -2 * x 1 * x 2 * x 4 - 2 * x 1 * x 2 + 8 * x 0 * x 1 - 3 * x 0 * x 3 - 8 * x 1 * x 3 +
        x 1 * x 4 + 3 * x 1 + 4 * x 2 * x 3 + x 2 + 4 * x 3 + 1 := by
  rw [quickStep2Poly_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, MvPolynomial.eval_X]

/-- Reduced quadratic polynomial with `-2 x₂ x₃` retained. -/
noncomputable def quickReducedPoly : MvPolynomial (Fin 5) ℤ :=
  8 * X 0 * X 1 - 2 * X 1 * X 2 - 3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 +
    4 * X 2 * X 3 + X 2 + 4 * X 3 + 1

/-- Definitional equality for `quickReducedPoly`. -/
theorem quickReducedPoly_def : quickReducedPoly =
    8 * X 0 * X 1 - 2 * X 1 * X 2 - 3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 +
      4 * X 2 * X 3 + X 2 + 4 * X 3 + 1 := by rfl

/-- Evaluation formula for `quickReducedPoly`. -/
@[simp, grind =] theorem eval_quickReducedPoly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickReducedPoly =
      8 * x 0 * x 1 - 2 * x 1 * x 2 - 3 * x 0 * x 3 - 8 * x 1 * x 3 + x 1 * x 4 + 3 * x 1 +
        4 * x 2 * x 3 + x 2 + 4 * x 3 + 1 := by
  rw [quickReducedPoly_def]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.eval_X]

/-- First deduc-reduc step (`2 x₁ x₂ x₄ x₅ → 2 x₁ x₂`) preserving binary ground states. -/
theorem quickStep1_isGroundState_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickStep1Poly) x ↔
      IsGroundState (fun y ↦ MvPolynomial.eval y quickExpandedPoly) x := by
  have hobj : (fun y ↦ MvPolynomial.eval y quickStep1Poly) =
      deducReducObj (fun y : Fin 5 → ℤ ↦ 2 * y 3 * y 4) 0
        (fun y ↦ MvPolynomial.eval y quickExpandedPoly - 2 * y 0 * y 1 * y 3 * y 4)
        (fun y ↦ y 0 * y 1) 2 := funext fun y ↦ by
    simp only [deducReducObj_apply, Pi.zero_apply, eval_quickExpandedPoly, eval_quickStep1Poly]
    ring
  rw [hobj]
  refine deducReducObj_isGroundState_iff_of_binary_penalty
    (fun y _ ↦ by ring) quickDeduction_x1x2 (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
  · rcases (isBinaryVec_iff y).mp hy 0 with h0 | h0 <;>
      rcases (isBinaryVec_iff y).mp hy 1 with h1 | h1 <;> simp [h0, h1]
  · nlinarith [hy.nonneg 3, hy.le_one 3, hy.nonneg 4, hy.le_one 4]

/-- Second deduc-reduc step (`-2 x₁ x₃ x₄ → 0`) preserving binary ground states. -/
theorem quickStep2_isGroundState_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickStep2Poly) x ↔
      IsGroundState (fun y ↦ MvPolynomial.eval y quickStep1Poly) x := by
  have hobj : (fun y ↦ MvPolynomial.eval y quickStep2Poly) =
      deducReducObj (fun y : Fin 5 → ℤ ↦ -2 * y 3) 0
        (fun y ↦ MvPolynomial.eval y quickStep2Poly) 0 0 := funext fun y ↦ by
    simp only [deducReducObj_apply, Pi.zero_apply, mul_zero, zero_add, add_zero]
  have hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y quickStep1Poly)
      (fun y ↦ y 0 * y 2) 0 := by
    rw [isValidDeduction_iff]; intro y hy
    simpa [mul_comm] using (isValidDeduction_iff _ _ _).mp quickDeduction_x3x1 y
      ((quickStep1_isGroundState_iff y).mp hy)
  rw [hobj]
  exact deducReducObj_isGroundState_iff_of_nonpos
    (fun y _ ↦ by simp only [eval_quickStep1Poly, eval_quickStep2Poly]; ring)
    hded (fun y hy ↦ by linarith [hy.nonneg 3])
    (fun y hy ↦ mul_nonneg (hy.nonneg 0) (hy.nonneg 2)) x

/-- Third deduc-reduc step (`-2 x₂ x₃ x₅ → 0`) preserving binary ground states. -/
theorem quickStep3_isGroundState_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickReducedPoly) x ↔
      IsGroundState (fun y ↦ MvPolynomial.eval y quickStep2Poly) x := by
  have hobj : (fun y ↦ MvPolynomial.eval y quickReducedPoly) =
      deducReducObj (fun y : Fin 5 → ℤ ↦ -2 * y 4) 0
        (fun y ↦ MvPolynomial.eval y quickReducedPoly) 0 0 := funext fun y ↦ by
    simp only [deducReducObj_apply, Pi.zero_apply, mul_zero, zero_add, add_zero]
  have hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y quickStep2Poly)
      (fun y ↦ y 1 * y 2) 0 := by
    rw [isValidDeduction_iff]; intro y hy
    exact (isValidDeduction_iff _ _ _).mp quickDeduction_x2x3 y
      ((quickStep1_isGroundState_iff y).mp ((quickStep2_isGroundState_iff y).mp hy))
  rw [hobj]
  exact deducReducObj_isGroundState_iff_of_nonpos
    (fun y _ ↦ by simp only [eval_quickStep2Poly, eval_quickReducedPoly]; ring)
    hded (fun y hy ↦ by linarith [hy.nonneg 4])
    (fun y hy ↦ mul_nonneg (hy.nonneg 1) (hy.nonneg 2)) x

/-- Ground states of `quickReducedPoly` coincide with `{quickSolution}`. -/
theorem isGroundState_quickReducedPoly_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickReducedPoly) x ↔ x = quickSolution :=
  (quickStep3_isGroundState_iff x).trans ((quickStep2_isGroundState_iff x).trans
    ((quickStep1_isGroundState_iff x).trans (isGroundState_quickExpandedPoly_iff x)))

/-- `quickReducedPoly` is nonnegative on all binary vectors. -/
theorem eval_quickReducedPoly_nonneg {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    0 ≤ MvPolynomial.eval x quickReducedPoly := by
  have h0 := eval_quickExpandedPoly_nonneg hx
  have h123 : MvPolynomial.eval x quickExpandedPoly ≤ MvPolynomial.eval x quickReducedPoly := by
    simp only [eval_quickExpandedPoly, eval_quickReducedPoly]
    have hmul : 2 * x 0 * x 1 * x 3 * x 4 ≤ 2 * x 0 * x 1 := by
      have hp : 0 ≤ 2 * x 0 * x 1 := by linarith [mul_nonneg (hx.nonneg 0) (hx.nonneg 1)]
      have h34 : x 3 * x 4 ≤ 1 := by
        nlinarith [hx.nonneg 3, hx.le_one 3, hx.nonneg 4, hx.le_one 4]
      nlinarith
    have ha : 0 ≤ 2 * x 0 * x 2 * x 3 :=
      mul_nonneg (mul_nonneg (by linarith [hx.nonneg 0]) (hx.nonneg 2)) (hx.nonneg 3)
    have hb : 0 ≤ 2 * x 1 * x 2 * x 4 :=
      mul_nonneg (mul_nonneg (by linarith [hx.nonneg 1]) (hx.nonneg 2)) (hx.nonneg 4)
    linarith
  exact h0.trans h123

/-- `quickReducedPoly` evaluates to `0` at `quickSolution`. -/
theorem eval_quickReducedPoly_quickSolution :
    MvPolynomial.eval quickSolution quickReducedPoly = 0 := by simp

/-- A binary vector zeroes `quickReducedPoly` iff it equals `quickSolution`. -/
theorem eval_quickReducedPoly_eq_zero_iff {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    MvPolynomial.eval x quickReducedPoly = 0 ↔ x = quickSolution := by
  rw [← isGroundState_quickReducedPoly_iff x, isGroundState_iff_isZeroGroundState
    (fun _ hy ↦ eval_quickReducedPoly_nonneg hy)
    ⟨quickSolution, isBinaryVec_quickSolution, eval_quickReducedPoly_quickSolution⟩,
    isZeroGroundState_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- `quickReducedPoly` has multilinear degree at most `2`. -/
theorem pseudoBooleanDeg_quickReducedPoly_le_two :
    pseudoBooleanDeg (mvPolyToPseudoBoolean quickReducedPoly) ≤ 2 := by
  have hdeg : quickReducedPoly.totalDegree ≤ 2 := by
    rw [quickReducedPoly_def]
    exact td_add (td_add (td_add (td_add (td_add (td_add (td_sub (td_sub (td_sub
      (td_nat_XX 8 0 1 (by omega)) (td_nat_XX 2 1 2 (by omega)))
      (td_nat_XX 3 0 3 (by omega))) (td_nat_XX 8 1 3 (by omega)))
      (td_XX 1 4 (by omega))) (td_nat_X 3 1 (by omega))) (td_nat_XX 4 2 3 (by omega)))
      (td_X 2 (by omega))) (td_nat_X 4 3 (by omega))) (by simp)
  exact (pseudoBooleanDeg_mvPolyToPseudoBoolean_le_totalDegree _).trans hdeg

private lemma mvPolyToPseudoBoolean_pair_zero_one (p : MvPolynomial (Fin 5) ℤ) :
    mvPolyToPseudoBoolean p ({0, 1} : Finset (Fin 5)) =
      MvPolynomial.eval (binaryIndicator ({0, 1} : Finset (Fin 5))) p -
        MvPolynomial.eval (binaryIndicator ({0} : Finset (Fin 5))) p -
        MvPolynomial.eval (binaryIndicator ({1} : Finset (Fin 5))) p +
        MvPolynomial.eval (binaryIndicator (∅ : Finset (Fin 5))) p := by
  have h01 := evalPseudoBoolean_mvPolyToPseudoBoolean p
    (isBinaryVec_binaryIndicator (R := ℤ) ({0, 1} : Finset (Fin 5)))
  have h0 := evalPseudoBoolean_mvPolyToPseudoBoolean p
    (isBinaryVec_binaryIndicator (R := ℤ) ({0} : Finset (Fin 5)))
  have h1 := evalPseudoBoolean_mvPolyToPseudoBoolean p
    (isBinaryVec_binaryIndicator (R := ℤ) ({1} : Finset (Fin 5)))
  have he := evalPseudoBoolean_mvPolyToPseudoBoolean p
    (isBinaryVec_binaryIndicator (R := ℤ) (∅ : Finset (Fin 5)))
  rw [evalPseudoBoolean_binaryIndicator] at h01 h0 h1 he
  have hp01 : ({0, 1} : Finset (Fin 5)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
  have hp0 : ({0} : Finset (Fin 5)).powerset = {∅, {0}} := by decide
  have hp1 : ({1} : Finset (Fin 5)).powerset = {∅, {1}} := by decide
  have hpe : (∅ : Finset (Fin 5)).powerset = {∅} := by decide
  rw [hp01, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h01
  rw [hp0, Finset.sum_insert (by decide), Finset.sum_singleton] at h0
  rw [hp1, Finset.sum_insert (by decide), Finset.sum_singleton] at h1
  rw [hpe, Finset.sum_singleton] at he
  linarith

/-- The multilinear degree of `quickReducedPoly` is `2`. -/
theorem pseudoBooleanDeg_quickReducedPoly :
    pseudoBooleanDeg (mvPolyToPseudoBoolean quickReducedPoly) = 2 := by
  have hle := pseudoBooleanDeg_quickReducedPoly_le_two
  have hc01 : mvPolyToPseudoBoolean quickReducedPoly ({0, 1} : Finset (Fin 5)) = 8 := by
    rw [mvPolyToPseudoBoolean_pair_zero_one]
    simp only [eval_quickReducedPoly, binaryIndicator_def]; decide
  have hne : mvPolyToPseudoBoolean quickReducedPoly ({0, 1} : Finset (Fin 5)) ≠ 0 := by
    rw [hc01]; decide
  have hge : 2 ≤ pseudoBooleanDeg (mvPolyToPseudoBoolean quickReducedPoly) := by
    simpa [show ({0, 1} : Finset (Fin 5)).card = 2 by decide] using
      le_pseudoBooleanDeg_of_ne_zero hne
  omega

end DeducReducSteps

/-! ### Quadratic Term Removal and Canonical QUBO Realization -/

section FinalQubo

/-- Final quadratic Hamiltonian after removing `-2 x₂ x₃ → 0`. -/
noncomputable def quickFinalPoly : MvPolynomial (Fin 5) ℤ :=
  8 * X 0 * X 1 - 3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 +
    X 2 + 4 * X 3 + 1

/-- Definitional equality for `quickFinalPoly`. -/
theorem quickFinalPoly_def : quickFinalPoly =
    8 * X 0 * X 1 - 3 * X 0 * X 3 - 8 * X 1 * X 3 + X 1 * X 4 + 3 * X 1 + 4 * X 2 * X 3 +
      X 2 + 4 * X 3 + 1 := by rfl

/-- Evaluation formula for `quickFinalPoly`. -/
@[simp, grind =] theorem eval_quickFinalPoly (x : Fin 5 → ℤ) :
    MvPolynomial.eval x quickFinalPoly =
      8 * x 0 * x 1 - 3 * x 0 * x 3 - 8 * x 1 * x 3 + x 1 * x 4 + 3 * x 1 + 4 * x 2 * x 3 +
        x 2 + 4 * x 3 + 1 := by
  rw [quickFinalPoly_def]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.eval_X]

/-- Removing the nonpositive quadratic term `-2 x₂ x₃ → 0` preserves binary ground states. -/
theorem quickStep4_isGroundState_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickFinalPoly) x ↔
      IsGroundState (fun y ↦ MvPolynomial.eval y quickReducedPoly) x := by
  have hobj : (fun y ↦ MvPolynomial.eval y quickFinalPoly) =
      deducReducObj (fun _ : Fin 5 → ℤ ↦ (-2 : ℤ)) 0
        (fun y ↦ MvPolynomial.eval y quickFinalPoly) 0 0 := funext fun y ↦ by
    simp only [deducReducObj_apply, Pi.zero_apply, mul_zero, zero_add, add_zero]
  have hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y quickReducedPoly)
      (fun y ↦ y 1 * y 2) 0 := by
    rw [isValidDeduction_iff]; intro y hy
    have hsol := (isGroundState_quickReducedPoly_iff y).mp hy; subst hsol; simp
  rw [hobj]
  exact deducReducObj_isGroundState_iff_of_nonpos
    (fun y _ ↦ by simp only [eval_quickReducedPoly, eval_quickFinalPoly]; ring)
    hded (fun _ _ ↦ by omega) (fun y hy ↦ mul_nonneg (hy.nonneg 1) (hy.nonneg 2)) x

/-- Ground states of `quickFinalPoly` coincide with `{quickSolution}`. -/
theorem isGroundState_quickFinalPoly_iff (x : Fin 5 → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y quickFinalPoly) x ↔ x = quickSolution :=
  (quickStep4_isGroundState_iff x).trans (isGroundState_quickReducedPoly_iff x)

/-- `quickFinalPoly` is nonnegative on all binary vectors. -/
theorem eval_quickFinalPoly_nonneg {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    0 ≤ MvPolynomial.eval x quickFinalPoly := by
  have hred := eval_quickReducedPoly_nonneg hx
  have hle : MvPolynomial.eval x quickReducedPoly ≤ MvPolynomial.eval x quickFinalPoly := by
    simp only [eval_quickReducedPoly, eval_quickFinalPoly]
    linarith [mul_nonneg (hx.nonneg 1) (hx.nonneg 2)]
  exact hred.trans hle

/-- `quickFinalPoly` evaluates to `0` at `quickSolution`. -/
theorem eval_quickFinalPoly_quickSolution :
    MvPolynomial.eval quickSolution quickFinalPoly = 0 := by simp

/-- A binary vector zeroes `quickFinalPoly` iff it equals `quickSolution`. -/
theorem eval_quickFinalPoly_eq_zero_iff {x : Fin 5 → ℤ} (hx : IsBinaryVec x) :
    MvPolynomial.eval x quickFinalPoly = 0 ↔ x = quickSolution := by
  rw [← isGroundState_quickFinalPoly_iff x, isGroundState_iff_isZeroGroundState
    (fun _ hy ↦ eval_quickFinalPoly_nonneg hy)
    ⟨quickSolution, isBinaryVec_quickSolution, eval_quickFinalPoly_quickSolution⟩,
    isZeroGroundState_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- The multilinear degree of `quickFinalPoly` is `2`. -/
theorem pseudoBooleanDeg_quickFinalPoly :
    pseudoBooleanDeg (mvPolyToPseudoBoolean quickFinalPoly) = 2 := by
  have hdeg : quickFinalPoly.totalDegree ≤ 2 := by
    rw [quickFinalPoly_def]
    exact td_add (td_add (td_add (td_add (td_add (td_add (td_sub (td_sub
      (td_nat_XX 8 0 1 (by omega)) (td_nat_XX 3 0 3 (by omega)))
      (td_nat_XX 8 1 3 (by omega))) (td_XX 1 4 (by omega)))
      (td_nat_X 3 1 (by omega))) (td_nat_XX 4 2 3 (by omega)))
      (td_X 2 (by omega))) (td_nat_X 4 3 (by omega))) (by simp)
  have hle := (pseudoBooleanDeg_mvPolyToPseudoBoolean_le_totalDegree quickFinalPoly).trans hdeg
  have hc01 : mvPolyToPseudoBoolean quickFinalPoly ({0, 1} : Finset (Fin 5)) = 8 := by
    rw [mvPolyToPseudoBoolean_pair_zero_one]
    simp only [eval_quickFinalPoly, binaryIndicator_def]; decide
  have hne : mvPolyToPseudoBoolean quickFinalPoly ({0, 1} : Finset (Fin 5)) ≠ 0 := by
    rw [hc01]; decide
  have hge : 2 ≤ pseudoBooleanDeg (mvPolyToPseudoBoolean quickFinalPoly) := by
    simpa [show ({0, 1} : Finset (Fin 5)).card = 2 by decide] using
      le_pseudoBooleanDeg_of_ne_zero hne
  omega

/-- Upper-triangular quadratic coupling matrix for the final QUBO realization. -/
def quickFinalQuboMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 8 else if i = 0 ∧ j = 3 then -3
    else if i = 1 ∧ j = 3 then -8 else if i = 1 ∧ j = 4 then 1
    else if i = 2 ∧ j = 3 then 4 else 0

/-- Definitional equality for `quickFinalQuboMatrix`. -/
theorem quickFinalQuboMatrix_def : quickFinalQuboMatrix =
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 8 else if i = 0 ∧ j = 3 then -3
      else if i = 1 ∧ j = 3 then -8 else if i = 1 ∧ j = 4 then 1
      else if i = 2 ∧ j = 3 then 4 else 0 := by rfl

/-- Entrywise evaluation of `quickFinalQuboMatrix`. -/
@[simp, grind =] theorem quickFinalQuboMatrix_apply (i j : Fin 5) :
    quickFinalQuboMatrix i j =
      if i = 0 ∧ j = 1 then 8 else if i = 0 ∧ j = 3 then -3
      else if i = 1 ∧ j = 3 then -8 else if i = 1 ∧ j = 4 then 1
      else if i = 2 ∧ j = 3 then 4 else 0 := by rfl

/-- Linear field vector `![0, 3, 1, 4, 0]` for the final QUBO realization. -/
def quickFinalQuboLinear : Fin 5 → ℝ := ![0, 3, 1, 4, 0]
/-- Definitional equality for `quickFinalQuboLinear`. -/
theorem quickFinalQuboLinear_def : quickFinalQuboLinear = ![0, 3, 1, 4, 0] := by rfl
/-- Entrywise evaluation of `quickFinalQuboLinear`. -/
@[simp, grind =] theorem quickFinalQuboLinear_apply (i : Fin 5) :
    quickFinalQuboLinear i = (![0, 3, 1, 4, 0] : Fin 5 → ℝ) i := by rfl

/-- `quboObj` on `(quickFinalQuboMatrix, quickFinalQuboLinear, 1)` matches `quickFinalPoly`
on all vectors in `Fin 5 → ℝ`. -/
theorem quboObj_quickFinal_eq_eval (x : Fin 5 → ℝ) :
    quboObj quickFinalQuboMatrix quickFinalQuboLinear 1 x =
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom ℝ) quickFinalPoly) := by
  rw [quboObj_eq_sum, quickFinalPoly_def]
  simp only [Fin.sum_univ_five, quickFinalQuboMatrix_apply, quickFinalQuboLinear_apply,
    map_add, map_sub, map_mul, map_one, map_ofNat, MvPolynomial.map_X, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

/-- On `{0, 1}^5`, `quboObj` on `(quickFinalQuboMatrix, quickFinalQuboLinear, 1)` matches
the multilinearized pseudo-Boolean evaluation of `quickFinalPoly`. -/
theorem quboObj_quickFinal_eq_evalPseudoBoolean {x : Fin 5 → ℝ} (hx : IsBinaryVec x) :
    quboObj quickFinalQuboMatrix quickFinalQuboLinear 1 x =
      evalPseudoBoolean
        (mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) quickFinalPoly)) x := by
  rw [quboObj_quickFinal_eq_eval, evalPseudoBoolean_mvPolyToPseudoBoolean _ hx]

private lemma eval_map_intCast_five (p : MvPolynomial (Fin 5) ℤ) (x : Fin 5 → ℤ) :
    MvPolynomial.eval (fun v ↦ (x v : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) p) =
      ((MvPolynomial.eval x p : ℤ) : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | mul_X p₁ i hp₁ => simp [hp₁]

private lemma exists_int_lift_of_isBinaryVec_five {x : Fin 5 → ℝ} (hx : IsBinaryVec x) :
    ∃ xZ : Fin 5 → ℤ, IsBinaryVec xZ ∧ x = fun v ↦ (xZ v : ℝ) := by
  classical
  refine ⟨fun v ↦ if x v = 1 then 1 else 0, (isBinaryVec_iff _).mpr fun v ↦ by
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], funext fun v ↦ ?_⟩
  dsimp only; split_ifs with hv
  · simp [hv]
  · rw [Int.cast_zero, ((isBinaryVec_iff x).mp hx v).resolve_right hv]

/-- Unique global QUBO minimizer characterization for `(quickFinalQuboMatrix,
quickFinalQuboLinear, 1)`. -/
theorem isQUBOMinSol_quickFinal_iff (x : Fin 5 → ℝ) :
    IsQUBOMinSol quickFinalQuboMatrix quickFinalQuboLinear 1 x ↔
      x = fun i ↦ (quickSolution i : ℝ) := by
  let xSol : Fin 5 → ℝ := fun i ↦ (quickSolution i : ℝ)
  have hxSol_bin : IsBinaryVec xSol := (isBinaryVec_iff _).mpr fun i ↦ by
    rcases (isBinaryVec_iff quickSolution).mp isBinaryVec_quickSolution i with h | h <;>
      simp [xSol, h]
  have hxSol_val : quboObj quickFinalQuboMatrix quickFinalQuboLinear 1 xSol = 0 := by
    rw [quboObj_quickFinal_eq_eval, eval_map_intCast_five, eval_quickFinalPoly_quickSolution,
      Int.cast_zero]
  have hnonneg : ∀ y : Fin 5 → ℝ, IsBinaryVec y →
      0 ≤ quboObj quickFinalQuboMatrix quickFinalQuboLinear 1 y := by
    intro y hy
    obtain ⟨yZ, hyZ, rfl⟩ := exists_int_lift_of_isBinaryVec_five hy
    rw [quboObj_quickFinal_eq_eval, eval_map_intCast_five]
    exact Int.cast_nonneg (eval_quickFinalPoly_nonneg hyZ)
  rw [isQUBOMinSol_iff]
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨hxSol_bin, fun y hy ↦ hxSol_val ▸ hnonneg y hy⟩⟩
  have heq0 : quboObj quickFinalQuboMatrix quickFinalQuboLinear 1 x = 0 :=
    le_antisymm (hxSol_val ▸ hmin xSol hxSol_bin) (hnonneg x hx)
  obtain ⟨xZ, hxZ, rfl⟩ := exists_int_lift_of_isBinaryVec_five hx
  rw [quboObj_quickFinal_eq_eval, eval_map_intCast_five, Int.cast_eq_zero] at heq0
  have hxZ_eq : xZ = quickSolution := (eval_quickFinalPoly_eq_zero_iff hxZ).mp heq0
  subst hxZ_eq; rfl

end FinalQubo

end Papers.arxiv_1508_04816
