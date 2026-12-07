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

public import PaperLib.Optimization.FirstOrder.Hobo.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Treatment of the Deduc-Reduc Method

Formalization of Section III ("General treatment") of Tanburn, Okada, and Dattani
(`arXiv:1508.04816v2`), *Reducing multi-qubit interactions in adiabatic quantum computation.
Part 1: The "deduc-reduc" method and its application to quantum factorization of numbers*, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Ground states and deductions**: `IsGroundState`, `exists_isGroundState`,
  `isGroundState_evalPseudoBoolean_iff_isHOBOMinSol`, `IsZeroGroundState`,
  `isGroundState_iff_isZeroGroundState`, `IsValidDeduction`,
  `isValidDeduction_of_zeroGroundState`.
- **Deduc-reduc transformations & admissibility**: `deducReducObj`, `deducReducPoly`, `sqErrorPoly`,
  `IsAdmissiblePenalty`, `abs_le_sq_int`, `zero_le_mul_add_sq_of_abs_le`,
  `isAdmissiblePenalty_sqError`.
- **Core preservation theorems**: `deducReducObj_eq_of_isGroundState`,
  `le_deducReducObj_of_admissible`, `deducReducObj_isGroundState_iff_general`,
  `deducReducObj_isZeroGroundState_iff_general`, `deducReducPoly_isGroundState_iff`,
  `deducReducPoly_eval_eq_zero_iff`, `deducReducPoly_isZeroGroundState_iff`,
  `deducReducPoly_formulation`, `deducReducPoly_isHOBOMinSol_iff`.
- **Penalty bounds, splitting, and degree reduction**: `polyL1Norm`, `abs_eval_le_polyL1Norm`,
  `pseudoBooleanL1Norm`, `pseudoBooleanL1Norm_mvPolyToPseudoBoolean_le_polyL1Norm`,
  `deducReducObj_isGroundState_iff_of_nonpos`, `deducReducObj_isGroundState_iff_of_binary_penalty`,
  `deducReducObj_iterate_isGroundState_iff`, `deducReducObj_split_isGroundState_iff`,
  `pseudoBooleanDeg_sqErrorPoly_le_of_support_subset`, `pseudoBooleanDeg_deducReducPoly_le`,
  `pseudoBooleanDeg_deducReducPoly_sqError_le`, and the nontrivial `Fin 3` witness
  `deducReducPoly_fin3_witness`.

## Source correspondence

- Section III.A (`main.tex:559-586`, Eqs. (17)–(18)): `deducReducPoly`, `sqErrorPoly`,
  `deducReducPoly_formulation`.
- Section III.B (`main.tex:588-621`, Eqs. (19)–(26)): `abs_le_sq_int`,
  `isAdmissiblePenalty_sqError`, `deducReducObj_isZeroGroundState_iff_general`,
  `deducReducPoly_eval_eq_zero_iff`, `deducReducPoly_isZeroGroundState_iff`.
- Section III.C (`main.tex:625-640`, Eq. (27)): `IsAdmissiblePenalty`, `polyL1Norm`,
  `pseudoBooleanL1Norm`, `deducReducObj_iterate_isGroundState_iff`,
  `deducReducObj_split_isGroundState_iff`, `deducReducObj_isGroundState_iff_general`.
-/

public section

namespace Papers.arxiv_1508_04816

open PaperLib.UnitCommitment Optimization.Hobo

/-! ### Ground states, zero ground states, and valid deductions -/

section GroundStatesAndDeductions
variable {V R : Type*}

/-- `x : V → R` is a ground state of `H` if it is binary and minimizes `H` on `{0, 1}^V`. -/
def IsGroundState [Zero R] [One R] [LE R] (H : (V → R) → R) (x : V → R) : Prop :=
  IsBinaryVec x ∧ ∀ x', IsBinaryVec x' → H x ≤ H x'
theorem isGroundState_def [Zero R] [One R] [LE R] (H : (V → R) → R) (x : V → R) :
    IsGroundState H x = (IsBinaryVec x ∧ ∀ x', IsBinaryVec x' → H x ≤ H x') := by rfl
@[simp, grind =] theorem isGroundState_iff [Zero R] [One R] [LE R]
    (H : (V → R) → R) (x : V → R) :
    IsGroundState H x ↔ IsBinaryVec x ∧ ∀ x', IsBinaryVec x' → H x ≤ H x' := by rfl
/-- Every ground state is a binary vector. -/
theorem IsGroundState.isBinaryVec [Zero R] [One R] [LE R]
    {H : (V → R) → R} {x : V → R} (h : IsGroundState H x) : IsBinaryVec x := h.1
/-- A ground state minimizes `H` over all binary vectors. -/
theorem IsGroundState.le_of_isBinaryVec [Zero R] [One R] [LE R]
    {H : (V → R) → R} {x x' : V → R} (h : IsGroundState H x) (hx' : IsBinaryVec x') :
    H x ≤ H x' := h.2 x' hx'

/-- Over a finite variable type and a linearly ordered carrier, every `H` has a ground state. -/
theorem exists_isGroundState [Finite V] [Zero R] [One R] [LinearOrder R] (H : (V → R) → R) :
    ∃ x : V → R, IsGroundState H x := by
  have hfin : {x : V → R | IsBinaryVec x}.Finite := finite_isBinaryVec
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset H
    (hfin.toFinset_nonempty.mpr ⟨0, isBinaryVec_zero⟩)
  exact ⟨x, hfin.mem_toFinset.mp hx, fun x' hx' ↦ hmin x' (hfin.mem_toFinset.mpr hx')⟩

/-- Over `ℝ`, ground states of `evalPseudoBoolean c` coincide with `IsHOBOMinSol c`. -/
theorem isGroundState_evalPseudoBoolean_iff_isHOBOMinSol [Fintype V]
    (c : Finset V → ℝ) (x : V → ℝ) :
    IsGroundState (evalPseudoBoolean c) x ↔ IsHOBOMinSol c x := by
  rw [isGroundState_iff, isHOBOMinSol_iff]

/-- `x : V → R` is a zero ground state of `H` if it is binary and satisfies `H x = 0`. -/
def IsZeroGroundState [Zero R] [One R] (H : (V → R) → R) (x : V → R) : Prop :=
  IsBinaryVec x ∧ H x = 0
theorem isZeroGroundState_def [Zero R] [One R] (H : (V → R) → R) (x : V → R) :
    IsZeroGroundState H x = (IsBinaryVec x ∧ H x = 0) := by rfl
@[simp, grind =] theorem isZeroGroundState_iff [Zero R] [One R] (H : (V → R) → R) (x : V → R) :
    IsZeroGroundState H x ↔ IsBinaryVec x ∧ H x = 0 := by rfl
/-- Every zero ground state is a binary vector. -/
theorem IsZeroGroundState.isBinaryVec [Zero R] [One R]
    {H : (V → R) → R} {x : V → R} (h : IsZeroGroundState H x) : IsBinaryVec x := h.1
/-- Every zero ground state evaluates to zero under `H`. -/
theorem IsZeroGroundState.eq_zero [Zero R] [One R]
    {H : (V → R) → R} {x : V → R} (h : IsZeroGroundState H x) : H x = 0 := h.2

/-- When `0 ≤ H` on binary vectors and some binary vector achieves `0`, ground states coincide
with zero ground states. -/
theorem isGroundState_iff_isZeroGroundState [Zero R] [One R] [PartialOrder R]
    {H : (V → R) → R} (hnonneg : ∀ y, IsBinaryVec y → 0 ≤ H y)
    (hex : ∃ x₀, IsBinaryVec x₀ ∧ H x₀ = 0) (x : V → R) :
    IsGroundState H x ↔ IsZeroGroundState H x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨hx.isBinaryVec, fun y hy ↦ hx.eq_zero ▸ hnonneg y hy⟩⟩
  obtain ⟨x₀, hx₀, hH0⟩ := hex
  exact ⟨hx.isBinaryVec, le_antisymm (hH0 ▸ hx.le_of_isBinaryVec hx₀) (hnonneg x hx.1)⟩

/-- `f = g` is a valid deduction for `H` if `f x = g x` holds at every ground state of `H`. -/
def IsValidDeduction [Zero R] [One R] [LE R] (H f g : (V → R) → R) : Prop :=
  ∀ x, IsGroundState H x → f x = g x
theorem isValidDeduction_def [Zero R] [One R] [LE R] (H f g : (V → R) → R) :
    IsValidDeduction H f g = (∀ x, IsGroundState H x → f x = g x) := by rfl
@[simp, grind =] theorem isValidDeduction_iff [Zero R] [One R] [LE R] (H f g : (V → R) → R) :
    IsValidDeduction H f g ↔ ∀ x, IsGroundState H x → f x = g x := by rfl

/-- For nonnegative `H` attaining `0`, an identity on zero ground states is a valid deduction. -/
theorem isValidDeduction_of_zeroGroundState [Zero R] [One R] [PartialOrder R]
    {H f g : (V → R) → R} (hnonneg : ∀ y, IsBinaryVec y → 0 ≤ H y)
    (hex : ∃ x₀, IsBinaryVec x₀ ∧ H x₀ = 0)
    (hzero : ∀ x, IsZeroGroundState H x → f x = g x) : IsValidDeduction H f g :=
  fun x hx ↦ hzero x ((isGroundState_iff_isZeroGroundState hnonneg hex x).mp hx)

end GroundStatesAndDeductions

/-! ### Deduc-reduc transformations and penalty admissibility -/

section DeducReducDefs
variable {V R : Type*}

/-- The deduc-reduc transformed objective `H'(x) = q(x) g(x) + r(x) + λ C(x)`. -/
def deducReducObj [Add R] [Mul R] (q g r C : (V → R) → R) (lam : R) (x : V → R) : R :=
  q x * g x + r x + lam * C x
theorem deducReducObj_def [Add R] [Mul R] (q g r C : (V → R) → R) (lam : R) :
    deducReducObj q g r C lam = fun x ↦ q x * g x + r x + lam * C x := by rfl
@[simp, grind =] theorem deducReducObj_apply [Add R] [Mul R]
    (q g r C : (V → R) → R) (lam : R) (x : V → R) :
    deducReducObj q g r C lam x = q x * g x + r x + lam * C x := by rfl

/-- Algebraic identity `H'(x) = (q(x) f(x) + r(x)) + (q(x)(g(x) - f(x)) + λ C(x))`. -/
theorem deducReducObj_eq_add_correction [CommRing R]
    (q f g r C : (V → R) → R) (lam : R) (x : V → R) :
    deducReducObj q g r C lam x = (q x * f x + r x) + (q x * (g x - f x) + lam * C x) := by
  rw [deducReducObj_apply]; ring

/-- The polynomial deduc-reduc transformation `q * g + r + C(λ) * C`. -/
noncomputable def deducReducPoly [CommRing R] (q g r C : MvPolynomial V R) (lam : R) :
    MvPolynomial V R :=
  q * g + r + MvPolynomial.C lam * C
theorem deducReducPoly_def [CommRing R] (q g r C : MvPolynomial V R) (lam : R) :
    deducReducPoly q g r C lam = q * g + r + MvPolynomial.C lam * C := by rfl
@[simp, grind =] theorem eval_deducReducPoly [CommRing R]
    (q g r C : MvPolynomial V R) (lam : R) (x : V → R) :
    MvPolynomial.eval x (deducReducPoly q g r C lam) =
      MvPolynomial.eval x q * MvPolynomial.eval x g + MvPolynomial.eval x r +
        lam * MvPolynomial.eval x C := by
  rw [deducReducPoly_def]; simp only [map_add, map_mul, MvPolynomial.eval_C]

/-- The quadratic error polynomial `(f - g)^2`. -/
noncomputable def sqErrorPoly [CommRing R] (f g : MvPolynomial V R) : MvPolynomial V R :=
  (f - g) ^ 2
theorem sqErrorPoly_def [CommRing R] (f g : MvPolynomial V R) :
    sqErrorPoly f g = (f - g) ^ 2 := by rfl
@[simp, grind =] theorem eval_sqErrorPoly [CommRing R] (f g : MvPolynomial V R) (x : V → R) :
    MvPolynomial.eval x (sqErrorPoly f g) =
      (MvPolynomial.eval x f - MvPolynomial.eval x g) ^ 2 := by
  rw [sqErrorPoly_def, map_pow, map_sub]

/-- General penalty admissibility (Section III.C, Eq. (27)): `C = 0` when `f = g` on binary
vectors, and `0 ≤ q(x)(g(x) - f(x)) + λ C(x)` for all binary `x`. -/
def IsAdmissiblePenalty [Zero R] [One R] [Add R] [Sub R] [Mul R] [LE R]
    (q f g C : (V → R) → R) (lam : R) : Prop :=
  (∀ x, IsBinaryVec x → f x = g x → C x = 0) ∧
    ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x
theorem isAdmissiblePenalty_def [Zero R] [One R] [Add R] [Sub R] [Mul R] [LE R]
    (q f g C : (V → R) → R) (lam : R) :
    IsAdmissiblePenalty q f g C lam =
      ((∀ x, IsBinaryVec x → f x = g x → C x = 0) ∧
        ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x) := by rfl
@[simp, grind =] theorem isAdmissiblePenalty_iff [Zero R] [One R]
    [Add R] [Sub R] [Mul R] [LE R] (q f g C : (V → R) → R) (lam : R) :
    IsAdmissiblePenalty q f g C lam ↔
      ((∀ x, IsBinaryVec x → f x = g x → C x = 0) ∧
        ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x) := by rfl
/-- An admissible penalty vanishes on binary vectors where `f x = g x`. -/
theorem IsAdmissiblePenalty.eq_zero_of_eq [Zero R] [One R] [Add R] [Sub R] [Mul R] [LE R]
    {q f g C : (V → R) → R} {lam : R} (h : IsAdmissiblePenalty q f g C lam)
    {x : V → R} (hx : IsBinaryVec x) (hfg : f x = g x) : C x = 0 := h.1 x hx hfg
/-- An admissible penalty satisfies `0 ≤ q(x)(g(x) - f(x)) + λ C(x)` on binary vectors. -/
theorem IsAdmissiblePenalty.nonneg [Zero R] [One R] [Add R] [Sub R] [Mul R] [LE R]
    {q f g C : (V → R) → R} {lam : R} (h : IsAdmissiblePenalty q f g C lam)
    {x : V → R} (hx : IsBinaryVec x) : 0 ≤ q x * (g x - f x) + lam * C x := h.2 x hx

end DeducReducDefs

/-! ### Section III.A–C core theorems and `IsHOBOMinSol` bridge -/

section CoreTheorems
variable {V R : Type*}

/-- Every integer satisfies `|d| ≤ d ^ 2`. -/
theorem abs_le_sq_int (d : ℤ) : |d| ≤ d ^ 2 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · calc |d| = |d| * 1 := (mul_one _).symm
      _ ≤ |d| * |d| := mul_le_mul_of_nonneg_left (Int.one_le_abs hd) (abs_nonneg d)
      _ = d ^ 2 := by rw [← sq, sq_abs]

/-- Integer-cast variant of `zero_le_mul_add_sq_of_abs_le` over an ordered commutative ring. -/
theorem zero_le_mul_add_sq_of_intCast [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {q lam d : R} (hlam : |q| ≤ lam) (hd : ∃ k : ℤ, (k : R) = d) :
    0 ≤ q * d + lam * d ^ 2 := by
  obtain ⟨k, rfl⟩ := hd
  have hsq : |(k : R)| ≤ (k : R) ^ 2 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h1 : (1 : R) ≤ |(k : R)| := by
        rcases lt_or_gt_of_ne hk with _ | _
        · refine le_trans ?_ (neg_le_abs _)
          rw [← Int.cast_one (R := R), ← Int.cast_neg]; exact Int.cast_mono (by omega)
        · refine le_trans ?_ (le_abs_self _)
          rw [← Int.cast_one (R := R)]; exact Int.cast_mono (by omega)
      calc |(k : R)| = |(k : R)| * 1 := (mul_one _).symm
        _ ≤ |(k : R)| * |(k : R)| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (k : R) ^ 2 := by rw [← sq, sq_abs]
  have h1 : -(q * (k : R)) ≤ lam * (k : R) ^ 2 := calc
    -(q * (k : R)) ≤ |q * (k : R)| := neg_le_abs _
    _ = |q| * |(k : R)| := abs_mul q _
    _ ≤ lam * |(k : R)| := mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
    _ ≤ lam * (k : R) ^ 2 := mul_le_mul_of_nonneg_left hsq ((abs_nonneg q).trans hlam)
  rw [add_comm]; exact neg_le_iff_add_nonneg.mp h1

/-- For integers with `|q| ≤ λ`, the quadratic compensation `q * d + λ * d^2` is nonnegative. -/
theorem zero_le_mul_add_sq_of_abs_le {q lam d : ℤ} (hlam : |q| ≤ lam) :
    0 ≤ q * d + lam * d ^ 2 :=
  zero_le_mul_add_sq_of_intCast hlam ⟨d, rfl⟩

/-- `(f - g)^2` is an admissible penalty for `ℤ`-valued `q, f, g` when `|q(x)| ≤ λ`. -/
theorem isAdmissiblePenalty_sqError (q f g : (V → ℤ) → ℤ) (lam : ℤ)
    (hlam : ∀ x, IsBinaryVec x → |q x| ≤ lam) :
    IsAdmissiblePenalty q f g (fun x ↦ (f x - g x) ^ 2) lam := by
  refine ⟨fun x _ hfg ↦ by simp [hfg], fun x hx ↦ ?_⟩
  dsimp only; rw [show (f x - g x) ^ 2 = (g x - f x) ^ 2 by ring]
  exact zero_le_mul_add_sq_of_abs_le (hlam x hx)

/-- Integer-cast variant of `isAdmissiblePenalty_sqError` over an ordered commutative ring. -/
theorem isAdmissiblePenalty_sqError_intCast [CommRing R] [LinearOrder R] [IsOrderedRing R]
    (q f g : (V → R) → R) (lam : R)
    (hint : ∀ x, IsBinaryVec x → ∃ k : ℤ, (k : R) = g x - f x)
    (hlam : ∀ x, IsBinaryVec x → |q x| ≤ lam) :
    IsAdmissiblePenalty q f g (fun x ↦ (f x - g x) ^ 2) lam := by
  refine ⟨fun x _ hfg ↦ by simp [hfg], fun x hx ↦ ?_⟩
  dsimp only; rw [show (f x - g x) ^ 2 = (g x - f x) ^ 2 by ring]
  exact zero_le_mul_add_sq_of_intCast (hlam x hx) (hint x hx)

/-- On any ground state of `H`, `deducReducObj` preserves the exact objective value of `H`. -/
theorem deducReducObj_eq_of_isGroundState [CommRing R] [LE R]
    {H q f g r C : (V → R) → R} {lam : R}
    (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x) (hded : IsValidDeduction H f g)
    (hC : ∀ x, IsGroundState H x → C x = 0) {x : V → R} (hx : IsGroundState H x) :
    deducReducObj q g r C lam x = H x := by
  rw [deducReducObj_apply, hH x hx.isBinaryVec, hded x hx, hC x hx, mul_zero, add_zero]

/-- On every binary vector, an admissible penalty ensures `H(x) ≤ H'(x)`. -/
theorem le_deducReducObj_of_admissible [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {H q f g r C : (V → R) → R} {lam : R} (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x)
    (hpen : ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x)
    {x : V → R} (hx : IsBinaryVec x) : H x ≤ deducReducObj q g r C lam x := by
  rw [deducReducObj_eq_add_correction q f g r C lam x, ← hH x hx]
  exact le_add_of_nonneg_right (hpen x hx)

/-- General deduc-reduc preservation theorem (Section III.C, Eq. (27)). -/
theorem deducReducObj_isGroundState_iff_general [Finite V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] {H q f g r C : (V → R) → R} {lam : R}
    (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x) (hded : IsValidDeduction H f g)
    (hC : ∀ x, IsGroundState H x → C x = 0)
    (hpen : ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x) :
    (∀ x, IsBinaryVec x → H x ≤ deducReducObj q g r C lam x) ∧
      (∀ x, IsGroundState H x → deducReducObj q g r C lam x = H x) ∧
      (∀ x, IsGroundState (deducReducObj q g r C lam) x ↔ IsGroundState H x) := by
  have hle : ∀ x, IsBinaryVec x → H x ≤ deducReducObj q g r C lam x :=
    fun x hx ↦ le_deducReducObj_of_admissible hH hpen hx
  have heq : ∀ x, IsGroundState H x → deducReducObj q g r C lam x = H x :=
    fun x hx ↦ deducReducObj_eq_of_isGroundState hH hded hC hx
  refine ⟨hle, heq, fun x ↦ ⟨fun hx' ↦ ?_, fun hx ↦ ?_⟩⟩
  · obtain ⟨x₀, hx₀⟩ := exists_isGroundState H
    refine ⟨hx'.isBinaryVec, fun y hy ↦ ?_⟩
    calc H x ≤ deducReducObj q g r C lam x := hle x hx'.isBinaryVec
      _ ≤ deducReducObj q g r C lam x₀ := hx'.le_of_isBinaryVec hx₀.isBinaryVec
      _ = H x₀ := heq x₀ hx₀
      _ ≤ H y := hx₀.le_of_isBinaryVec hy
  · refine ⟨hx.isBinaryVec, fun y hy ↦ ?_⟩
    calc deducReducObj q g r C lam x = H x := heq x hx
      _ ≤ H y := hx.le_of_isBinaryVec hy
      _ ≤ deducReducObj q g r C lam y := hle y hy

/-- Zero-ground-state preservation without an existing zero witness when `0 ≤ H`. -/
theorem deducReducObj_isZeroGroundState_iff_of_nonneg
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {H q f g r C : (V → R) → R} {lam : R}
    (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x)
    (hnonneg : ∀ x, IsBinaryVec x → 0 ≤ H x) (hded : IsValidDeduction H f g)
    (hC : ∀ x, IsGroundState H x → C x = 0)
    (hpen : ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x) (x : V → R) :
    IsZeroGroundState (deducReducObj q g r C lam) x ↔ IsZeroGroundState H x := by
  refine ⟨fun hx' ↦ ?_, fun hx ↦ ?_⟩
  · have hle := le_deducReducObj_of_admissible hH hpen hx'.isBinaryVec
    rw [hx'.eq_zero] at hle
    exact ⟨hx'.isBinaryVec, le_antisymm hle (hnonneg x hx'.isBinaryVec)⟩
  · have hgs : IsGroundState H x := ⟨hx.isBinaryVec, fun y hy ↦ hx.eq_zero ▸ hnonneg y hy⟩
    exact ⟨hx.isBinaryVec, (deducReducObj_eq_of_isGroundState hH hded hC hgs).trans hx.eq_zero⟩

/-- Section III.B zero-ground-state theorem for nonnegative `H` attaining `0`. -/
theorem deducReducObj_isZeroGroundState_iff_general
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {H q f g r C : (V → R) → R} {lam : R}
    (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x)
    (hnonneg : ∀ x, IsBinaryVec x → 0 ≤ H x) (hex : ∃ x₀, IsBinaryVec x₀ ∧ H x₀ = 0)
    (hded : IsValidDeduction H f g) (hC : ∀ x, IsGroundState H x → C x = 0)
    (hpen : ∀ x, IsBinaryVec x → 0 ≤ q x * (g x - f x) + lam * C x) :
    (∀ x, IsZeroGroundState (deducReducObj q g r C lam) x ↔ IsZeroGroundState H x) ∧
      (∀ x, IsGroundState (deducReducObj q g r C lam) x ↔ IsZeroGroundState H x) := by
  have hzero := fun x ↦ deducReducObj_isZeroGroundState_iff_of_nonneg hH hnonneg hded hC hpen x
  have hnonneg' : ∀ x, IsBinaryVec x → 0 ≤ deducReducObj q g r C lam x :=
    fun x hx ↦ (hnonneg x hx).trans (le_deducReducObj_of_admissible hH hpen hx)
  obtain ⟨x₀, hx₀, hH0⟩ := hex
  have hex' : ∃ x₀, IsBinaryVec x₀ ∧ deducReducObj q g r C lam x₀ = 0 :=
    ⟨x₀, hx₀, ((hzero x₀).mpr ⟨hx₀, hH0⟩).eq_zero⟩
  exact ⟨hzero, fun x ↦ (isGroundState_iff_isZeroGroundState hnonneg' hex' x).trans (hzero x)⟩

private lemma eval_deducReducPoly_eq_obj (q f g r : MvPolynomial V ℤ) (lam : ℤ) (y : V → ℤ) :
    MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) lam) =
      deducReducObj (fun z ↦ MvPolynomial.eval z q) (fun z ↦ MvPolynomial.eval z g)
        (fun z ↦ MvPolynomial.eval z r)
        (fun z ↦ (MvPolynomial.eval z f - MvPolynomial.eval z g) ^ 2) lam y := by simp

private lemma deducReducPoly_general_aux [Finite V]
    (H f g q r : MvPolynomial V ℤ) (lam : ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g))
    (hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ lam) :
    (∀ x, IsBinaryVec x → MvPolynomial.eval x H ≤
      MvPolynomial.eval x (deducReducPoly q g r (sqErrorPoly f g) lam)) ∧
    (∀ x, IsGroundState (fun y ↦ MvPolynomial.eval y H) x →
      MvPolynomial.eval x (deducReducPoly q g r (sqErrorPoly f g) lam) = MvPolynomial.eval x H) ∧
    (∀ x, IsGroundState (fun y ↦ MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) lam))
        x ↔ IsGroundState (fun y ↦ MvPolynomial.eval y H) x) := by
  have hpen := isAdmissiblePenalty_sqError (fun y ↦ MvPolynomial.eval y q)
    (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g) lam hlam
  simp_rw [eval_deducReducPoly_eq_obj]
  exact deducReducObj_isGroundState_iff_general
    (fun x hx ↦ by simpa [map_add, map_mul] using hH x hx) hded
    (fun x hx ↦ hpen.eq_zero_of_eq hx.isBinaryVec (hded x hx)) hpen.2

/-- Section III.A–B polynomial ground-state equivalence for `deducReducPoly`. -/
theorem deducReducPoly_isGroundState_iff [Finite V]
    (H f g q r : MvPolynomial V ℤ) (lam : ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g))
    (hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ lam) (x : V → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) lam)) x ↔
      IsGroundState (fun y ↦ MvPolynomial.eval y H) x :=
  (deducReducPoly_general_aux H f g q r lam hH hded hlam).2.2 x

/-- Zero-value equivalence for `deducReducPoly` on binary vectors when `0 ≤ H`. -/
theorem deducReducPoly_eval_eq_zero_iff (H f g q r : MvPolynomial V ℤ) (lam : ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hnonneg : ∀ x, IsBinaryVec x → 0 ≤ MvPolynomial.eval x H)
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g))
    (hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ lam)
    {x : V → ℤ} (hx : IsBinaryVec x) :
    MvPolynomial.eval x (deducReducPoly q g r (sqErrorPoly f g) lam) = 0 ↔
      MvPolynomial.eval x H = 0 := by
  have hpen := isAdmissiblePenalty_sqError (fun y ↦ MvPolynomial.eval y q)
    (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g) lam hlam
  have hz := deducReducObj_isZeroGroundState_iff_of_nonneg
    (fun y hy ↦ by simpa [map_add, map_mul] using hH y hy) hnonneg hded
    (fun y hy ↦ hpen.eq_zero_of_eq hy.isBinaryVec (hded y hy)) hpen.2 x
  simp only [isZeroGroundState_iff, ← eval_deducReducPoly_eq_obj] at hz
  exact ⟨fun h ↦ (hz.mp ⟨hx, h⟩).2, fun h ↦ (hz.mpr ⟨hx, h⟩).2⟩

/-- Section III.B polynomial zero-ground-state theorem when `0 ≤ H` and a zero exists. -/
theorem deducReducPoly_isZeroGroundState_iff (H f g q r : MvPolynomial V ℤ) (lam : ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hnonneg : ∀ x, IsBinaryVec x → 0 ≤ MvPolynomial.eval x H)
    (hex : ∃ x₀, IsBinaryVec x₀ ∧ MvPolynomial.eval x₀ H = 0)
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g))
    (hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ lam) :
    (∀ x, IsZeroGroundState
        (fun y ↦ MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) lam)) x ↔
      IsZeroGroundState (fun y ↦ MvPolynomial.eval y H) x) ∧
    (∀ x, IsGroundState
        (fun y ↦ MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) lam)) x ↔
      IsZeroGroundState (fun y ↦ MvPolynomial.eval y H) x) := by
  have hpen := isAdmissiblePenalty_sqError (fun y ↦ MvPolynomial.eval y q)
    (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g) lam hlam
  simp_rw [eval_deducReducPoly_eq_obj]
  exact deducReducObj_isZeroGroundState_iff_general
    (fun x hx ↦ by simpa [map_add, map_mul] using hH x hx) hnonneg hex hded
    (fun x hx ↦ hpen.eq_zero_of_eq hx.isBinaryVec (hded x hx)) hpen.2

/-- Section III.A formulation: under `q ≠ 0` and `g.totalDegree < f.totalDegree`, replacing `f`
by `g` in `q * f` strictly lowers polynomial degree while preserving all binary ground states. -/
theorem deducReducPoly_formulation [Finite V] (H f g q r : MvPolynomial V ℤ) (lam : ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hq_ne : q ≠ 0) (hdeg : g.totalDegree < f.totalDegree)
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g))
    (hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ lam) :
    (q * g).totalDegree < (q * f).totalDegree ∧
      (∀ x, IsBinaryVec x → MvPolynomial.eval x H ≤
        MvPolynomial.eval x (deducReducPoly q g r (sqErrorPoly f g) lam)) ∧
      (∀ x, IsGroundState (fun y ↦ MvPolynomial.eval y H) x →
        MvPolynomial.eval x (deducReducPoly q g r (sqErrorPoly f g) lam) =
          MvPolynomial.eval x H) ∧
      (∀ x, IsGroundState
          (fun y ↦ MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) lam)) x ↔
        IsGroundState (fun y ↦ MvPolynomial.eval y H) x) := by
  have hf_ne : f ≠ 0 := fun hf0 ↦
    Nat.not_lt_zero _ (by rwa [hf0, MvPolynomial.totalDegree_zero] at hdeg)
  have hdeg_lt : (q * g).totalDegree < (q * f).totalDegree := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hq_ne hf_ne]
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero, MvPolynomial.totalDegree_zero]; omega
    · rw [MvPolynomial.totalDegree_mul_of_isDomain hq_ne hg0]; omega
  exact ⟨hdeg_lt, deducReducPoly_general_aux H f g q r lam hH hded hlam⟩

private lemma eval_map_intCast (p : MvPolynomial V ℤ) (x : V → ℤ) :
    MvPolynomial.eval (fun v ↦ (x v : ℝ)) (MvPolynomial.map (Int.castRingHom ℝ) p) =
      ((MvPolynomial.eval x p : ℤ) : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | mul_X p₁ i hp₁ => simp [hp₁]

private lemma exists_int_lift_of_isBinaryVec {x : V → ℝ} (hx : IsBinaryVec x) :
    ∃ xZ : V → ℤ, IsBinaryVec xZ ∧ ∀ v, (xZ v : ℝ) = x v := by
  classical
  refine ⟨fun v ↦ if x v = 1 then 1 else 0, (isBinaryVec_iff _).mpr fun v ↦ by
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], fun v ↦ ?_⟩
  dsimp only; split_ifs with hv
  · simp [hv]
  · rw [Int.cast_zero, ((isBinaryVec_iff x).mp hx v).resolve_right hv]

private lemma isBinaryVec_intCast_real {xZ : V → ℤ} (hxZ : IsBinaryVec xZ) :
    IsBinaryVec (fun v ↦ (xZ v : ℝ)) :=
  (isBinaryVec_iff _).mpr fun v ↦ by rcases (isBinaryVec_iff xZ).mp hxZ v with h | h <;> simp [h]

private lemma isHOBOMinSol_mvPolyToPseudoBoolean_map_iff [Fintype V]
    (p : MvPolynomial V ℤ) (x : V → ℝ) :
    IsHOBOMinSol (mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) p)) x ↔
      ∃ xZ : V → ℤ, (∀ v, (xZ v : ℝ) = x v) ∧
        IsGroundState (fun y ↦ MvPolynomial.eval y p) xZ := by
  have eval_eq : ∀ {y : V → ℝ} {yZ : V → ℤ}, (∀ v, (yZ v : ℝ) = y v) → IsBinaryVec yZ →
      evalPseudoBoolean (mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) p)) y =
        (MvPolynomial.eval yZ p : ℝ) := fun {y} {yZ} h hyZ ↦ by
    have hy : y = fun v ↦ (yZ v : ℝ) := funext fun v ↦ (h v).symm
    rw [hy, evalPseudoBoolean_mvPolyToPseudoBoolean _ (isBinaryVec_intCast_real hyZ),
      eval_map_intCast]
  constructor
  · rintro ⟨hx, hmin⟩
    obtain ⟨xZ, hxZ, hcast⟩ := exists_int_lift_of_isBinaryVec hx
    refine ⟨xZ, hcast, hxZ, fun yZ hyZ ↦ ?_⟩
    have hle := hmin _ (isBinaryVec_intCast_real hyZ)
    rwa [eval_eq hcast hxZ, eval_eq (fun _ ↦ rfl) hyZ, Int.cast_le] at hle
  · rintro ⟨xZ, hcast, hxZ, hmin⟩
    refine ⟨(funext fun v ↦ (hcast v).symm) ▸ isBinaryVec_intCast_real hxZ, fun y hy ↦ ?_⟩
    obtain ⟨yZ, hyZ, hycast⟩ := exists_int_lift_of_isBinaryVec hy
    rw [eval_eq hcast hxZ, eval_eq hycast hyZ, Int.cast_le]; exact hmin yZ hyZ

/-- Bridge to `Optimization.Hobo.IsHOBOMinSol` over `ℝ`. -/
theorem deducReducPoly_isHOBOMinSol_iff [Fintype V] (H f g q r : MvPolynomial V ℤ) (lam : ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g))
    (hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ lam) (x : V → ℝ) :
    IsHOBOMinSol
        (mvPolyToPseudoBoolean
          (MvPolynomial.map (Int.castRingHom ℝ) (deducReducPoly q g r (sqErrorPoly f g) lam)))
        x ↔
      IsHOBOMinSol (mvPolyToPseudoBoolean (MvPolynomial.map (Int.castRingHom ℝ) H)) x := by
  rw [isHOBOMinSol_mvPolyToPseudoBoolean_map_iff, isHOBOMinSol_mvPolyToPseudoBoolean_map_iff]
  exact exists_congr fun xZ ↦ and_congr_right fun _ ↦
    deducReducPoly_isGroundState_iff H f g q r lam hH hded hlam xZ

end CoreTheorems

/-! ### Calculation of `λ`, special cases, splitting, and degree reduction -/

section BoundsSplittingAndDegree
variable {V R : Type*}

private lemma abs_prod_le_one_of_isBinaryVec {x : V → ℤ} (hx : IsBinaryVec x) (S : Finset V) :
    |∏ v ∈ S, x v| ≤ 1 := by
  have h0 : 0 ≤ ∏ v ∈ S, x v := Finset.prod_nonneg fun v _ ↦ hx.nonneg v
  have h1 : ∏ v ∈ S, x v ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ hx.nonneg v) (fun v _ ↦ hx.le_one v)
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Polynomial `ℓ₁`-norm `∑ m ∈ q.support, |q.coeff m|` of an integer multivariate polynomial. -/
noncomputable def polyL1Norm (q : MvPolynomial V ℤ) : ℤ := ∑ m ∈ q.support, |q.coeff m|
theorem polyL1Norm_def (q : MvPolynomial V ℤ) :
    polyL1Norm q = ∑ m ∈ q.support, |q.coeff m| := by rfl
@[simp, grind =] theorem polyL1Norm_apply (q : MvPolynomial V ℤ) :
    polyL1Norm q = ∑ m ∈ q.support, |q.coeff m| := by rfl

/-- On every binary vector, `|eval x q| ≤ polyL1Norm q` (Section III.C triangle inequality). -/
theorem abs_eval_le_polyL1Norm (q : MvPolynomial V ℤ) {x : V → ℤ} (hx : IsBinaryVec x) :
    |MvPolynomial.eval x q| ≤ polyL1Norm q := by
  rw [MvPolynomial.eval_eq, polyL1Norm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, prod_pow_eq_prod_support_of_isBinaryVec hx m]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (abs_prod_le_one_of_isBinaryVec hx m.support) (abs_nonneg _)

/-- Ground-state equivalence for `deducReducPoly` using `λ = polyL1Norm q`. -/
theorem deducReducPoly_isGroundState_iff_of_polyL1Norm [Finite V] (H f g q r : MvPolynomial V ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g)) (x : V → ℤ) :
    IsGroundState
        (fun y ↦ MvPolynomial.eval y (deducReducPoly q g r (sqErrorPoly f g) (polyL1Norm q)))
        x ↔ IsGroundState (fun y ↦ MvPolynomial.eval y H) x :=
  deducReducPoly_isGroundState_iff H f g q r (polyL1Norm q) hH hded
    (fun _ hy ↦ abs_eval_le_polyL1Norm q hy) x

/-- Pseudo-Boolean `ℓ₁`-norm `∑ S, |c S|` of an integer coefficient family. -/
def pseudoBooleanL1Norm [Fintype V] (c : Finset V → ℤ) : ℤ := ∑ S : Finset V, |c S|
theorem pseudoBooleanL1Norm_def [Fintype V] (c : Finset V → ℤ) :
    pseudoBooleanL1Norm c = ∑ S : Finset V, |c S| := by rfl
@[simp, grind =] theorem pseudoBooleanL1Norm_apply [Fintype V] (c : Finset V → ℤ) :
    pseudoBooleanL1Norm c = ∑ S : Finset V, |c S| := by rfl

/-- On every binary vector, `|evalPseudoBoolean c x| ≤ pseudoBooleanL1Norm c`. -/
theorem abs_evalPseudoBoolean_le_pseudoBooleanL1Norm [Fintype V]
    (c : Finset V → ℤ) {x : V → ℤ} (hx : IsBinaryVec x) :
    |evalPseudoBoolean c x| ≤ pseudoBooleanL1Norm c := by
  rw [evalPseudoBoolean_def, pseudoBooleanL1Norm_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  rw [abs_mul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (abs_prod_le_one_of_isBinaryVec hx S) (abs_nonneg (c S))

/-- Multilinearizing `q` never increases the `ℓ₁`-norm bound. -/
theorem pseudoBooleanL1Norm_mvPolyToPseudoBoolean_le_polyL1Norm [Fintype V]
    (q : MvPolynomial V ℤ) : pseudoBooleanL1Norm (mvPolyToPseudoBoolean q) ≤ polyL1Norm q := by
  classical
  rw [pseudoBooleanL1Norm_apply, polyL1Norm_apply]
  calc ∑ S : Finset V, |mvPolyToPseudoBoolean q S|
      = ∑ S : Finset V, |∑ m ∈ q.support.filter (fun m ↦ m.support = S), q.coeff m| :=
        Finset.sum_congr rfl fun S _ ↦ by rw [mvPolyToPseudoBoolean_def]
    _ ≤ ∑ S : Finset V, ∑ m ∈ q.support.filter (fun m ↦ m.support = S), |q.coeff m| :=
        Finset.sum_le_sum fun S _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ q.support, |q.coeff m| :=
        Finset.sum_fiberwise_of_maps_to (g := Finsupp.support)
          (fun _ _ ↦ Finset.mem_univ _) (f := fun m ↦ |q.coeff m|)

/-- Ground-state equivalence for `deducReducPoly` using the multilinearized `ℓ₁` bound. -/
theorem deducReducPoly_isGroundState_iff_of_pseudoBooleanL1Norm [Fintype V]
    (H f g q r : MvPolynomial V ℤ)
    (hH : ∀ x, IsBinaryVec x → MvPolynomial.eval x H = MvPolynomial.eval x (q * f + r))
    (hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g)) (x : V → ℤ) :
    IsGroundState (fun y ↦ MvPolynomial.eval y
      (deducReducPoly q g r (sqErrorPoly f g) (pseudoBooleanL1Norm (mvPolyToPseudoBoolean q))))
      x ↔ IsGroundState (fun y ↦ MvPolynomial.eval y H) x := by
  refine deducReducPoly_isGroundState_iff H f g q r _ hH hded (fun y hy ↦ ?_) x
  rw [← evalPseudoBoolean_mvPolyToPseudoBoolean q hy]
  exact abs_evalPseudoBoolean_le_pseudoBooleanL1Norm _ hy

/-- Straight substitution (`λ = 0`, `C = 0`) when `q(x) ≤ 0` and `g(x) ≤ f(x)` on `{0, 1}^V`. -/
theorem deducReducObj_isGroundState_iff_of_nonpos [Finite V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] {H q f g r : (V → R) → R}
    (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x) (hded : IsValidDeduction H f g)
    (hq : ∀ x, IsBinaryVec x → q x ≤ 0) (hgf : ∀ x, IsBinaryVec x → g x ≤ f x) (x : V → R) :
    IsGroundState (deducReducObj q g r 0 0) x ↔ IsGroundState H x := by
  refine (deducReducObj_isGroundState_iff_general hH hded (fun _ _ ↦ rfl) fun y hy ↦ ?_).2.2 x
  simpa using mul_nonneg_of_nonpos_of_nonpos (hq y hy) (sub_nonpos.mpr (hgf y hy))

/-- Linear binary-penalty reduction (`C = f`, `g = 0`) when `f(x) ∈ {0, 1}` and `q(x) ≤ λ`. -/
theorem deducReducObj_isGroundState_iff_of_binary_penalty [Finite V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R] {H q f r : (V → R) → R} {lam : R}
    (hH : ∀ x, IsBinaryVec x → H x = q x * f x + r x) (hded : IsValidDeduction H f 0)
    (hf01 : ∀ x, IsBinaryVec x → f x = 0 ∨ f x = 1)
    (hq : ∀ x, IsBinaryVec x → q x ≤ lam) (x : V → R) :
    IsGroundState (deducReducObj q 0 r f lam) x ↔ IsGroundState H x := by
  refine (deducReducObj_isGroundState_iff_general hH hded hded fun y hy ↦ ?_).2.2 x
  simp only [Pi.zero_apply]
  rw [show q y * (0 - f y) + lam * f y = (lam - q y) * f y by ring]
  rcases hf01 y hy with h0 | h1
  · simp [h0]
  · rw [h1, mul_one, sub_nonneg]; exact hq y hy

/-- General two-step iteration of `deducReducObj` preserves binary ground states. -/
theorem deducReducObj_iterate_isGroundState_iff [Finite V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {H q₁ f₁ g₁ r₁ C₁ q₂ f₂ g₂ r₂ C₂ : (V → R) → R} {lam₁ lam₂ : R}
    (hH₁ : ∀ x, IsBinaryVec x → H x = q₁ x * f₁ x + r₁ x) (hded₁ : IsValidDeduction H f₁ g₁)
    (hC₁ : ∀ x, IsGroundState H x → C₁ x = 0)
    (hpen₁ : ∀ x, IsBinaryVec x → 0 ≤ q₁ x * (g₁ x - f₁ x) + lam₁ * C₁ x)
    (hH₂ : ∀ x, IsBinaryVec x → deducReducObj q₁ g₁ r₁ C₁ lam₁ x = q₂ x * f₂ x + r₂ x)
    (hded₂ : IsValidDeduction (deducReducObj q₁ g₁ r₁ C₁ lam₁) f₂ g₂)
    (hC₂ : ∀ x, IsGroundState (deducReducObj q₁ g₁ r₁ C₁ lam₁) x → C₂ x = 0)
    (hpen₂ : ∀ x, IsBinaryVec x → 0 ≤ q₂ x * (g₂ x - f₂ x) + lam₂ * C₂ x) (x : V → R) :
    IsGroundState (deducReducObj q₂ g₂ r₂ C₂ lam₂) x ↔ IsGroundState H x :=
  ((deducReducObj_isGroundState_iff_general hH₂ hded₂ hC₂ hpen₂).2.2 x).trans
    ((deducReducObj_isGroundState_iff_general hH₁ hded₁ hC₁ hpen₁).2.2 x)

/-- Splitting `q = q₁ + q₂` (Section III.C) with separate penalties `(C₁, λ₁)` and `(C₂, λ₂)`. -/
theorem deducReducObj_split_isGroundState_iff [Finite V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {H q₁ q₂ f g r C₁ C₂ : (V → R) → R} {lam₁ lam₂ : R}
    (hH : ∀ x, IsBinaryVec x → H x = (q₁ x + q₂ x) * f x + r x) (hded : IsValidDeduction H f g)
    (hC₁ : ∀ x, IsGroundState H x → C₁ x = 0)
    (hpen₁ : ∀ x, IsBinaryVec x → 0 ≤ q₁ x * (g x - f x) + lam₁ * C₁ x)
    (hC₂ : ∀ x, IsGroundState H x → C₂ x = 0)
    (hpen₂ : ∀ x, IsBinaryVec x → 0 ≤ q₂ x * (g x - f x) + lam₂ * C₂ x) (x : V → R) :
    IsGroundState (fun y ↦ (q₁ y + q₂ y) * g y + r y + (lam₁ * C₁ y + lam₂ * C₂ y)) x ↔
      IsGroundState H x := by
  let H₁ := deducReducObj q₁ g (fun y ↦ q₂ y * f y + r y) C₁ lam₁
  have hH₁ : ∀ y, IsBinaryVec y → H y = q₁ y * f y + (q₂ y * f y + r y) :=
    fun y hy ↦ by rw [hH y hy]; ring
  have step1 := (deducReducObj_isGroundState_iff_general hH₁ hded hC₁ hpen₁).2.2
  have hH₂ : ∀ y, IsBinaryVec y → H₁ y = q₂ y * f y + (q₁ y * g y + r y + lam₁ * C₁ y) :=
    fun y _ ↦ by simp only [H₁, deducReducObj_apply]; ring
  have hiter := deducReducObj_iterate_isGroundState_iff hH₁ hded hC₁ hpen₁ hH₂
    (fun y hy ↦ hded y ((step1 y).mp hy)) (fun y hy ↦ hC₂ y ((step1 y).mp hy)) hpen₂ x
  have heq : (fun y ↦ (q₁ y + q₂ y) * g y + r y + (lam₁ * C₁ y + lam₂ * C₂ y)) =
      deducReducObj q₂ g (fun y ↦ q₁ y * g y + r y + lam₁ * C₁ y) C₂ lam₂ := by
    ext y; simp only [deducReducObj_apply]; ring
  simpa only [heq] using hiter

/-- Same-penalty specialization of `deducReducObj_split_isGroundState_iff`. -/
theorem deducReducObj_split_samePenalty_isGroundState_iff [Finite V]
    [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {H q₁ q₂ f g r C : (V → R) → R} {lam₁ lam₂ : R}
    (hH : ∀ x, IsBinaryVec x → H x = (q₁ x + q₂ x) * f x + r x) (hded : IsValidDeduction H f g)
    (hC : ∀ x, IsGroundState H x → C x = 0)
    (hpen₁ : ∀ x, IsBinaryVec x → 0 ≤ q₁ x * (g x - f x) + lam₁ * C x)
    (hpen₂ : ∀ x, IsBinaryVec x → 0 ≤ q₂ x * (g x - f x) + lam₂ * C x) (x : V → R) :
    IsGroundState (deducReducObj (q₁ + q₂) g r C (lam₁ + lam₂)) x ↔ IsGroundState H x := by
  have heq : deducReducObj (q₁ + q₂) g r C (lam₁ + lam₂) =
      fun y ↦ (q₁ y + q₂ y) * g y + r y + (lam₁ * C y + lam₂ * C y) := by
    ext y; simp only [deducReducObj_apply, Pi.add_apply]; ring
  rw [heq]; exact deducReducObj_split_isGroundState_iff hH hded hC hpen₁ hC hpen₂ x

/-- If every monomial of `p` has support in `S`, `mvPolyToPseudoBoolean p` is `S.card`-bounded. -/
theorem isOrderBounded_mvPolyToPseudoBoolean_of_support_subset [CommRing R]
    {p : MvPolynomial V R} {S : Finset V} (hsupp : ∀ m ∈ p.support, m.support ⊆ S) :
    IsOrderBounded S.card (mvPolyToPseudoBoolean p) := by
  classical
  intro T hT; rw [mvPolyToPseudoBoolean_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨hmp, hmT⟩ := Finset.mem_filter.mp hm
  exact absurd (Finset.card_le_card (hmT ▸ hsupp m hmp)) (not_le_of_gt hT)

/-- If every monomial of `p` has support in `S`, its multilinear degree is at most `S.card`. -/
theorem pseudoBooleanDeg_mvPolyToPseudoBoolean_le_of_support_subset [Fintype V] [CommRing R]
    {p : MvPolynomial V R} {S : Finset V} (hsupp : ∀ m ∈ p.support, m.support ⊆ S) :
    pseudoBooleanDeg (mvPolyToPseudoBoolean p) ≤ S.card :=
  pseudoBooleanDeg_le_iff.mpr (isOrderBounded_mvPolyToPseudoBoolean_of_support_subset hsupp)

private lemma support_subset_sub [CommRing R] {f g : MvPolynomial V R} {S : Finset V}
    (hf : ∀ m ∈ f.support, m.support ⊆ S) (hg : ∀ m ∈ g.support, m.support ⊆ S) :
    ∀ m ∈ (f - g).support, m.support ⊆ S := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub _ f g hm) with h | h <;>
    [exact hf m h; exact hg m h]

private lemma support_subset_mul [CommRing R] {p₁ p₂ : MvPolynomial V R} {S : Finset V}
    (hp₁ : ∀ m ∈ p₁.support, m.support ⊆ S) (hp₂ : ∀ m ∈ p₂.support, m.support ⊆ S) :
    ∀ m ∈ (p₁ * p₂).support, m.support ⊆ S := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p₁ p₂ hm)
  exact (Finsupp.support_add).trans (Finset.union_subset (hp₁ a ha) (hp₂ b hb))

/-- When variables of `f, g` lie in `S`, `sqErrorPoly f g` has multilinear degree `≤ S.card`. -/
theorem pseudoBooleanDeg_sqErrorPoly_le_of_support_subset [Fintype V] [CommRing R]
    {f g : MvPolynomial V R} {S : Finset V}
    (hf : ∀ m ∈ f.support, m.support ⊆ S) (hg : ∀ m ∈ g.support, m.support ⊆ S) :
    pseudoBooleanDeg (mvPolyToPseudoBoolean (sqErrorPoly f g)) ≤ S.card := by
  have hsub := support_subset_sub hf hg
  have hsq : ∀ m ∈ (sqErrorPoly f g).support, m.support ⊆ S := by
    rw [sqErrorPoly_def, sq]; exact support_subset_mul hsub hsub
  exact pseudoBooleanDeg_mvPolyToPseudoBoolean_le_of_support_subset hsq

/-- Multilinear degree bound for `deducReducPoly`. -/
theorem pseudoBooleanDeg_deducReducPoly_le [Fintype V] [CommRing R]
    (q g r C : MvPolynomial V R) (lam : R) :
    pseudoBooleanDeg (mvPolyToPseudoBoolean (deducReducPoly q g r C lam)) ≤
      max (max (pseudoBooleanDeg (mvPolyToPseudoBoolean (q * g)))
        (pseudoBooleanDeg (mvPolyToPseudoBoolean r)))
        (pseudoBooleanDeg (mvPolyToPseudoBoolean C)) := by
  rw [deducReducPoly_def, mvPolyToPseudoBoolean_add, mvPolyToPseudoBoolean_add,
    ← MvPolynomial.smul_eq_C_mul, mvPolyToPseudoBoolean_smul]
  have hC : pseudoBooleanDeg (lam • mvPolyToPseudoBoolean C) ≤
      pseudoBooleanDeg (mvPolyToPseudoBoolean C) :=
    pseudoBooleanDeg_le_iff.mpr ((pseudoBooleanDeg_le_iff.mp le_rfl).smul lam)
  exact (pseudoBooleanDeg_add_le _ _).trans (max_le_max (pseudoBooleanDeg_add_le _ _) hC)

/-- Combined multilinear degree bound for `deducReducPoly q g r (sqErrorPoly f g) lam`. -/
theorem pseudoBooleanDeg_deducReducPoly_sqError_le [Fintype V] [CommRing R]
    (q f g r : MvPolynomial V R) (lam : R) {S : Finset V}
    (hf : ∀ m ∈ f.support, m.support ⊆ S) (hg : ∀ m ∈ g.support, m.support ⊆ S) :
    pseudoBooleanDeg (mvPolyToPseudoBoolean (deducReducPoly q g r (sqErrorPoly f g) lam)) ≤
      max (max (q.totalDegree + g.totalDegree) r.totalDegree) S.card := by
  have hqg : pseudoBooleanDeg (mvPolyToPseudoBoolean (q * g)) ≤ q.totalDegree + g.totalDegree :=
    (pseudoBooleanDeg_mvPolyToPseudoBoolean_le_totalDegree _).trans
      (MvPolynomial.totalDegree_mul q g)
  have hr := pseudoBooleanDeg_mvPolyToPseudoBoolean_le_totalDegree r
  have hC := pseudoBooleanDeg_sqErrorPoly_le_of_support_subset hf hg
  exact (pseudoBooleanDeg_deducReducPoly_le q g r (sqErrorPoly f g) lam).trans
    (max_le_max (max_le_max hqg hr) hC)

end BoundsSplittingAndDegree

/-! ### Nontrivial `Fin 3` polynomial non-vacuity witness -/

section NonVacuityWitness

private lemma support_subset_X {V R : Type*} [CommRing R] [Nontrivial R] {v : V} {S : Finset V}
    (hv : v ∈ S) : ∀ m ∈ (MvPolynomial.X v : MvPolynomial V R).support, m.support ⊆ S := by
  classical
  intro m hm; rw [MvPolynomial.support_X] at hm
  obtain rfl := Finset.mem_singleton.mp hm; simpa using hv

private lemma support_subset_one {V R : Type*} [CommRing R] [Nontrivial R] {S : Finset V} :
    ∀ m ∈ (1 : MvPolynomial V R).support, m.support ⊆ S := by
  intro m hm; rw [MvPolynomial.support_one] at hm; obtain rfl := Finset.mem_singleton.mp hm; simp

/-- Concrete nontrivial `Fin 3` witness instantiating `deducReducPoly_formulation`, with
ground states, non-ground states, and strict multilinear degree drop from `3` to `≤ 2`. -/
theorem deducReducPoly_fin3_witness :
    let q : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2
    let f : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0 * MvPolynomial.X 1
    let g : MvPolynomial (Fin 3) ℤ := 0
    let r : MvPolynomial (Fin 3) ℤ := (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) ^ 2
    let H : MvPolynomial (Fin 3) ℤ := q * f + r
    let H' := deducReducPoly q g r (sqErrorPoly f g) 1
    H = q * f + r ∧ q ≠ 0 ∧ g.totalDegree < f.totalDegree ∧
      IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
        (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g) ∧
      (∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ 1) ∧
      (q * g).totalDegree < (q * f).totalDegree ∧
      (∃ x₁, IsGroundState (fun y ↦ MvPolynomial.eval y H) x₁ ∧
        IsGroundState (fun y ↦ MvPolynomial.eval y H') x₁) ∧
      (∃ x₂, IsBinaryVec x₂ ∧ ¬ IsGroundState (fun y ↦ MvPolynomial.eval y H) x₂ ∧
        ¬ IsGroundState (fun y ↦ MvPolynomial.eval y H') x₂) ∧
      pseudoBooleanDeg (mvPolyToPseudoBoolean H) = 3 ∧
      pseudoBooleanDeg (mvPolyToPseudoBoolean H') ≤ 2 := by
  intro q f g r H H'
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have hev := congrArg (MvPolynomial.eval (1 : Fin 3 → ℤ)) hq0; simp [q] at hev
  have hf_deg : f.totalDegree = 2 := by
    simpa [f] using MvPolynomial.totalDegree_mul_of_isDomain
      (MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 3))
      (MvPolynomial.X_ne_zero (R := ℤ) (1 : Fin 3))
  have hdeg : g.totalDegree < f.totalDegree := by
    rw [MvPolynomial.totalDegree_zero, hf_deg]; omega
  let x₀ : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
  have hx₀_bin : IsBinaryVec x₀ := (isBinaryVec_iff _).mpr fun i ↦ by fin_cases i <;> simp [x₀]
  have hx₀_eval : MvPolynomial.eval x₀ H = 0 := by simp [H, q, f, r, x₀]
  have hded : IsValidDeduction (fun y ↦ MvPolynomial.eval y H)
      (fun y ↦ MvPolynomial.eval y f) (fun y ↦ MvPolynomial.eval y g) := by
    intro x hx; have hle := hx.le_of_isBinaryVec hx₀_bin; rw [hx₀_eval] at hle
    simp only [H, q, f, g, r, map_add, map_mul, map_pow, map_sub, map_one,
      MvPolynomial.eval_X] at hle ⊢
    rcases (isBinaryVec_iff x).mp hx.isBinaryVec 0 with h0 | h0 <;>
      rcases (isBinaryVec_iff x).mp hx.isBinaryVec 1 with h1 | h1 <;>
      rcases (isBinaryVec_iff x).mp hx.isBinaryVec 2 with h2 | h2 <;> simp_all
  have hlam : ∀ x, IsBinaryVec x → |MvPolynomial.eval x q| ≤ 1 := fun x hx ↦ by
    rcases (isBinaryVec_iff x).mp hx 2 with h2 | h2 <;> simp [q, h2]
  have hform := deducReducPoly_formulation H f g q r 1 (fun _ _ ↦ rfl) hq_ne hdeg hded hlam
  have hx₀_gs : IsGroundState (fun y ↦ MvPolynomial.eval y H) x₀ := by
    refine ⟨hx₀_bin, fun y hy ↦ ?_⟩
    change MvPolynomial.eval x₀ H ≤ MvPolynomial.eval y H; rw [hx₀_eval]
    simp only [H, q, f, r, map_add, map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_X]
    linarith [mul_nonneg (hy.nonneg 2) (mul_nonneg (hy.nonneg 0) (hy.nonneg 1)),
      sq_nonneg (y 0 + y 1 - 1)]
  have hx₀_gs' : IsGroundState (fun y ↦ MvPolynomial.eval y H') x₀ := (hform.2.2.2 x₀).mpr hx₀_gs
  have hx1_ngs : ¬ IsGroundState (fun y ↦ MvPolynomial.eval y H) 1 := fun hgs ↦ by
    have hle := hgs.le_of_isBinaryVec hx₀_bin
    change MvPolynomial.eval 1 H ≤ MvPolynomial.eval x₀ H at hle
    rw [hx₀_eval] at hle; simp [H, q, f, r] at hle
  have hx1_ngs' : ¬ IsGroundState (fun y ↦ MvPolynomial.eval y H') 1 :=
    fun h ↦ hx1_ngs ((hform.2.2.2 1).mp h)
  have hS0 := support_subset_X (R := ℤ) (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
  have hS1 := support_subset_X (R := ℤ) (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
  have hSf : ∀ m ∈ f.support, m.support ⊆ ({0, 1} : Finset (Fin 3)) := support_subset_mul hS0 hS1
  have hSg : ∀ m ∈ g.support, m.support ⊆ ({0, 1} : Finset (Fin 3)) :=
    fun m hm ↦ by simp [g] at hm
  have hSr : ∀ m ∈ r.support, m.support ⊆ ({0, 1} : Finset (Fin 3)) := by
    have hadd : ∀ m ∈
        (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1 : MvPolynomial (Fin 3) ℤ).support,
        m.support ⊆ ({0, 1} : Finset (Fin 3)) := fun m hm ↦ by
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h <;>
        [exact hS0 m h; exact hS1 m h]
    have hbase := support_subset_sub hadd support_subset_one
    rw [show r = (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) by simp [r, sq]]
    exact support_subset_mul hbase hbase
  have hdeg_H' : pseudoBooleanDeg (mvPolyToPseudoBoolean H') ≤ 2 := by
    dsimp only [H']
    have hqg_deg : pseudoBooleanDeg (mvPolyToPseudoBoolean (q * g)) = 0 := by simp [g]
    have hr_deg := pseudoBooleanDeg_mvPolyToPseudoBoolean_le_of_support_subset hSr
    have hC_deg := pseudoBooleanDeg_sqErrorPoly_le_of_support_subset hSf hSg
    have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hgen := pseudoBooleanDeg_deducReducPoly_le q g r (sqErrorPoly f g) 1
    rw [hqg_deg] at hgen; rw [hcard] at hr_deg hC_deg; omega
  have hdeg_H : pseudoBooleanDeg (mvPolyToPseudoBoolean H) = 3 := by
    have hle3 : pseudoBooleanDeg (mvPolyToPseudoBoolean H) ≤ 3 := by
      simpa using pseudoBooleanDeg_le_card_univ (mvPolyToPseudoBoolean H)
    have hne : mvPolyToPseudoBoolean H (Finset.univ : Finset (Fin 3)) ≠ 0 := by
      have hr0 : mvPolyToPseudoBoolean r (Finset.univ : Finset (Fin 3)) = 0 :=
        (isOrderBounded_mvPolyToPseudoBoolean_of_support_subset hSr) Finset.univ (by decide)
      have hqf : mvPolyToPseudoBoolean (q * f) = fun S : Finset (Fin 3) ↦
          if S = Finset.univ then 1 else 0 := by
        symm; rw [← eq_mvPolyToPseudoBoolean_iff]; intro y _
        rw [evalPseudoBoolean_ite_eq, one_mul, Fin.prod_univ_three]; simp [q, f]; ring
      rw [show H = q * f + r by rfl, mvPolyToPseudoBoolean_add, Pi.add_apply, hqf, hr0]; simp
    have hge3 : 3 ≤ pseudoBooleanDeg (mvPolyToPseudoBoolean H) := by
      simpa using le_pseudoBooleanDeg_of_ne_zero hne
    omega
  exact ⟨rfl, hq_ne, hdeg, hded, hlam, hform.1, ⟨x₀, hx₀_gs, hx₀_gs'⟩,
    ⟨1, isBinaryVec_one, hx1_ngs, hx1_ngs'⟩, hdeg_H, hdeg_H'⟩

end NonVacuityWitness

end Papers.arxiv_1508_04816
