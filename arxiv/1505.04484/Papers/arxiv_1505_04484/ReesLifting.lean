/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hilary Hunt, Hannah Keese, Anthony Licata,
   Kim Morrison, "Computing annular Khovanov homology", arXiv:1505.04484 (v1),
   https://arxiv.org/abs/1505.04484. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1505_04484.GradedPolyComplex
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-!
# The deformed differential `d^0 + β d^{-2}` and Lemma 1.1

Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) observes that the Khovanov differential of an annular link diagram splits
as `d_Kh = d_Kh^0 + d_Kh^{-2}` according to the annular grading, and Lemma 1.1 states that
`d̃ = d_Kh^0 + β d_Kh^{-2}` is the differential of a graded complex of free `K[β]`-modules whose
homotopy type is an annular link invariant. This module contains the algebra behind that lemma,
for an arbitrary complex whose differential splits in this way.

## Main definitions

* `AnnularFilteredComplex K`: a finite-rank triply graded complex over `K` in which every
  nonzero entry of the differential has annular degree `0` or `-2`.
* `AnnularFilteredComplex.dZero`, `dMinusTwo` and `dDeformed`: the parts `d^0` and `d^{-2}` of
  the differential, and the deformed differential `d̃ = d^0 + β d^{-2}` over `K[β]`.
* `AnnularFilteredComplex.deformToPolyComplex`: the `GradedFreePolyComplex K` with differential
  `d̃`. This is the first assertion of Lemma 1.1.
* `AnnularFilteredComplex.IsEvenFiltered` and `homogenizeMat`: a matrix `M` over `K` is even
  filtered if each nonzero entry preserves `q` and lowers `a` by an even amount `2 m ≥ 0`. Its
  homogenization multiplies that entry by `β^m`, so that it becomes homogeneous over `K[β]`.
* `AnnularFilteredComplex.liftHomotopyEquiv`: a homotopy equivalence over `K` all of whose maps
  and homotopies are even filtered lifts to a homotopy equivalence of deformed complexes.

## Main results

* `AnnularFilteredComplex.homogenizeMat_mul`: homogenization is multiplicative on even filtered
  matrices. Together with `homogenizeMat_d`, which identifies the homogenization of `d` with
  `d̃`, this is the source of every identity in this module: an identity between even filtered
  matrices over `K` homogenizes to the corresponding identity over `K[β]`.
* `AnnularFilteredComplex.dZero_sq`, `dZero_dMinusTwo_add_dMinusTwo_dZero` and `dMinusTwo_sq`:
  the components of `d * d = 0` in annular degrees `0`, `-2` and `-4`. They are obtained as the
  coefficients of `1`, `β` and `β^2` in `d̃ * d̃ = 0`.
* `AnnularFilteredComplex.comm_deformed_of_aDeg_preserving`: the argument in the paper's proof
  of Lemma 1.1. A chain map that preserves the annular grading commutes with `d^0` and with
  `d^{-2}` separately, hence with `d̃`.

The chain maps of the Reidemeister moves used later do not all preserve the annular grading,
but they are even filtered, which is why `liftHomotopyEquiv` is stated in that generality.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open Polynomial Matrix

/-- A finite-rank triply graded cochain complex over `K`, presented by a homogeneous basis and
the matrix of its differential `d`. The differential raises the homological grading by `1`,
preserves the quantum grading, and each of its nonzero entries has annular degree `0` or `-2`,
so that `d = d^0 + d^{-2}`. -/
structure AnnularFilteredComplex (K : Type) [CommRing K] where
  /-- The homogeneous basis, in all homological degrees together. -/
  Basis : Type
  [fintypeBasis : Fintype Basis]
  [decEqBasis : DecidableEq Basis]
  /-- Homological grading `s`. -/
  hDeg : Basis → ℤ
  /-- Quantum (Euler) grading `q`. -/
  qDeg : Basis → ℤ
  /-- Annular grading `a`. -/
  aDeg : Basis → ℤ
  /-- Matrix of the differential `d = d^0 + d^{-2}` over `K`. -/
  d : Matrix Basis Basis K
  /-- `d` has homological degree `+1`. -/
  d_hDeg : ∀ b₂ b₁, d b₂ b₁ ≠ 0 → hDeg b₂ = hDeg b₁ + 1
  /-- `d` preserves the quantum grading. -/
  d_qDeg : ∀ b₂ b₁, d b₂ b₁ ≠ 0 → qDeg b₂ = qDeg b₁
  /-- Every nonzero entry of `d` has annular degree `0` or `-2`. -/
  d_aDeg : ∀ b₂ b₁, d b₂ b₁ ≠ 0 → aDeg b₂ = aDeg b₁ ∨ aDeg b₂ = aDeg b₁ - 2
  /-- `d ∘ d = 0`. -/
  d_sq : d * d = 0

attribute [instance] AnnularFilteredComplex.fintypeBasis AnnularFilteredComplex.decEqBasis

namespace AnnularFilteredComplex

variable {K : Type} [CommRing K]

/-! ### The decomposition `d = d^0 + d^{-2}` and the deformed differential -/

/-- The part `d^0` of the differential of annular degree `0`. For the annular Khovanov complex
this is the differential of sutured annular Khovanov homology. -/
@[expose] def dZero (A : AnnularFilteredComplex K) : Matrix A.Basis A.Basis K :=
  Matrix.of fun b₂ b₁ => if A.aDeg b₂ = A.aDeg b₁ then A.d b₂ b₁ else 0

/-- The part `d^{-2}` of the differential of annular degree `-2`. -/
@[expose] def dMinusTwo (A : AnnularFilteredComplex K) : Matrix A.Basis A.Basis K :=
  Matrix.of fun b₂ b₁ => if A.aDeg b₂ = A.aDeg b₁ - 2 then A.d b₂ b₁ else 0

/-- The differential decomposes as `d = d^0 + d^{-2}`. -/
theorem d_eq_dZero_add_dMinusTwo (A : AnnularFilteredComplex K) :
    A.d = A.dZero + A.dMinusTwo := by
  apply Matrix.ext
  intro b₂ b₁
  simp only [Matrix.add_apply, dZero, dMinusTwo, Matrix.of_apply]
  by_cases h0 : A.d b₂ b₁ = 0
  · simp [h0]
  · rcases A.d_aDeg b₂ b₁ h0 with ha | ha
    · rw [ha]
      have hne : ¬(A.aDeg b₁ = A.aDeg b₁ - 2) := by omega
      simp [hne]
    · rw [ha]
      have hne : ¬(A.aDeg b₁ - 2 = A.aDeg b₁) := by omega
      simp [hne]

/-- The deformed differential `d̃ = d^0 + β d^{-2}` over `K[β]`. -/
@[expose] def dDeformed (A : AnnularFilteredComplex K) : Matrix A.Basis A.Basis K[X] :=
  Matrix.of fun b₂ b₁ => Polynomial.C (A.dZero b₂ b₁) + X * Polynomial.C (A.dMinusTwo b₂ b₁)

/-- Setting `β = 1` in `d̃ = d^0 + β d^{-2}` recovers the original differential `d`. -/
theorem dDeformed_eval_one (A : AnnularFilteredComplex K) (b₂ b₁ : A.Basis) :
    (A.dDeformed b₂ b₁).eval 1 = A.d b₂ b₁ := by
  dsimp only [dDeformed, Matrix.of_apply]
  rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, one_mul]
  exact (congrFun (congrFun A.d_eq_dZero_add_dMinusTwo b₂) b₁).symm

/-! ### Homogenization of even filtered matrices -/

/-- A matrix over `K` between two annularly filtered complexes is even filtered if each of its
nonzero entries `M b₂ b₁` preserves the quantum grading and lowers the annular grading by an
even amount: `aDeg b₂ ≤ aDeg b₁` and `2 ∣ aDeg b₁ - aDeg b₂`. -/
def IsEvenFiltered {C₁ C₂ : AnnularFilteredComplex K} (M : Matrix C₂.Basis C₁.Basis K) : Prop :=
  ∀ b₂ b₁, M b₂ b₁ ≠ 0 →
    C₂.qDeg b₂ = C₁.qDeg b₁ ∧ C₂.aDeg b₂ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₂.aDeg b₂)

/-- The homogenization of a matrix `M` over `K`: the entry `M b₂ b₁`, which lowers the annular
grading by `2 m`, is multiplied by `β^m`. Entries that do not lower the annular grading by an
even amount are discarded; an even filtered matrix has no such nonzero entries. Writing
`M = ∑_m M^{-2m}` for the decomposition by annular degree, the homogenization is
`∑_m β^m M^{-2m}`. -/
def homogenizeMat {C₁ C₂ : AnnularFilteredComplex K} (M : Matrix C₂.Basis C₁.Basis K) :
    Matrix C₂.Basis C₁.Basis K[X] :=
  Matrix.of fun b₂ b₁ =>
    if C₂.aDeg b₂ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₂.aDeg b₂) then
      Polynomial.C (M b₂ b₁) * X ^ ((C₁.aDeg b₁ - C₂.aDeg b₂) / 2).toNat
    else 0

/-- A nonzero entry of an even filtered matrix lowers the annular grading by `2 m` for some
natural number `m`. -/
private theorem IsEvenFiltered.exists_shift {C₁ C₂ : AnnularFilteredComplex K}
    {M : Matrix C₂.Basis C₁.Basis K} (hM : IsEvenFiltered M) {b₂ : C₂.Basis} {b₁ : C₁.Basis}
    (h : M b₂ b₁ ≠ 0) : ∃ m : ℕ, C₁.aDeg b₁ = C₂.aDeg b₂ + 2 * (m : ℤ) := by
  obtain ⟨-, hle, k, hk⟩ := hM b₂ b₁ h
  exact ⟨k.toNat, by omega⟩

/-- The homogenization of an entry that lowers the annular grading by `2 m` is that entry
times `β^m`. -/
private theorem homogenizeMat_apply_of_shift {C₁ C₂ : AnnularFilteredComplex K}
    (M : Matrix C₂.Basis C₁.Basis K) {b₂ : C₂.Basis} {b₁ : C₁.Basis} {m : ℕ}
    (hm : C₁.aDeg b₁ = C₂.aDeg b₂ + 2 * (m : ℤ)) :
    homogenizeMat M b₂ b₁ = Polynomial.C (M b₂ b₁) * X ^ m := by
  have hcond : C₂.aDeg b₂ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₂.aDeg b₂) :=
    ⟨by omega, m, by omega⟩
  have hexp : ((C₁.aDeg b₁ - C₂.aDeg b₂) / 2).toNat = m := by omega
  dsimp only [homogenizeMat, Matrix.of_apply]
  rw [ite_eq_left hcond, hexp]

/-- The homogenization of a zero entry is zero. -/
private theorem homogenizeMat_apply_of_eq_zero {C₁ C₂ : AnnularFilteredComplex K}
    {M : Matrix C₂.Basis C₁.Basis K} {b₂ : C₂.Basis} {b₁ : C₁.Basis} (h : M b₂ b₁ = 0) :
    homogenizeMat M b₂ b₁ = 0 := by
  simp [homogenizeMat, h]

/-- The homogenization of an even filtered matrix has homogeneous entries. -/
theorem homogenizeMat_homog {C₁ C₂ : AnnularFilteredComplex K} {M : Matrix C₂.Basis C₁.Basis K}
    (hM : IsEvenFiltered M) (b₂ : C₂.Basis) (b₁ : C₁.Basis) :
    IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (homogenizeMat M b₂ b₁) := by
  by_cases h0 : M b₂ b₁ = 0
  · rw [homogenizeMat_apply_of_eq_zero h0]
    exact isHomogEntry_zero _ _ _ _
  · obtain ⟨m, hm⟩ := hM.exists_shift h0
    rw [homogenizeMat_apply_of_shift M hm]
    exact isHomogEntry_C_mul_X_pow (M b₂ b₁) m (hM b₂ b₁ h0).left.symm hm

/-- The differential of an annularly filtered complex is even filtered. -/
theorem isEvenFiltered_d (A : AnnularFilteredComplex K) : IsEvenFiltered A.d := by
  intro b₂ b₁ hne
  refine ⟨A.d_qDeg b₂ b₁ hne, ?_⟩
  rcases A.d_aDeg b₂ b₁ hne with ha | ha
  · exact ⟨by omega, ⟨0, by omega⟩⟩
  · exact ⟨by omega, ⟨1, by omega⟩⟩

/-- The homogenization of `d = d^0 + d^{-2}` is the deformed differential
`d̃ = d^0 + β d^{-2}`. -/
theorem homogenizeMat_d (A : AnnularFilteredComplex K) :
    homogenizeMat A.d = A.dDeformed := by
  apply Matrix.ext
  intro b₂ b₁
  by_cases h0 : A.d b₂ b₁ = 0
  · simp [homogenizeMat_apply_of_eq_zero h0, dDeformed, dZero, dMinusTwo, h0]
  · rcases A.d_aDeg b₂ b₁ h0 with ha | ha
    · -- An entry of annular degree `0` belongs to `d^0`.
      have hne : ¬(A.aDeg b₁ = A.aDeg b₁ - 2) := by omega
      rw [homogenizeMat_apply_of_shift A.d (m := 0) (by omega)]
      simp [dDeformed, dZero, dMinusTwo, ha, hne]
    · -- An entry of annular degree `-2` belongs to `d^{-2}`.
      have hne : ¬(A.aDeg b₁ - 2 = A.aDeg b₁) := by omega
      rw [homogenizeMat_apply_of_shift A.d (m := 1) (by omega)]
      simp [dDeformed, dZero, dMinusTwo, ha, hne]

/-- Homogenization is additive. -/
theorem homogenizeMat_add {C₁ C₂ : AnnularFilteredComplex K}
    (M N : Matrix C₂.Basis C₁.Basis K) :
    homogenizeMat (M + N) = homogenizeMat M + homogenizeMat N := by
  apply Matrix.ext
  intro b₂ b₁
  dsimp only [homogenizeMat, Matrix.add_apply, Matrix.of_apply]
  split_ifs <;> simp [add_mul]

/-- Homogenization commutes with subtraction. -/
theorem homogenizeMat_sub {C₁ C₂ : AnnularFilteredComplex K}
    (M N : Matrix C₂.Basis C₁.Basis K) :
    homogenizeMat (M - N) = homogenizeMat M - homogenizeMat N := by
  apply Matrix.ext
  intro b₂ b₁
  dsimp only [homogenizeMat, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp [sub_mul]

/-- The homogenization of the zero matrix is zero. -/
private theorem homogenizeMat_zero {C₁ C₂ : AnnularFilteredComplex K} :
    homogenizeMat (0 : Matrix C₂.Basis C₁.Basis K) = 0 := by
  apply Matrix.ext
  intro b₂ b₁
  exact homogenizeMat_apply_of_eq_zero rfl

/-- The homogenization of the identity matrix is the identity matrix. -/
theorem homogenizeMat_one (A : AnnularFilteredComplex K) :
    homogenizeMat (1 : Matrix A.Basis A.Basis K) = 1 := by
  apply Matrix.ext
  intro b₂ b₁
  by_cases hEq : b₂ = b₁
  · subst hEq
    simp [homogenizeMat]
  · simp [homogenizeMat, Matrix.one_apply_ne hEq]

/-- Homogenization is multiplicative on each summand of a matrix product. If `M b₃ b₂` and
`N b₂ b₁` are both nonzero, they lower the annular grading by `2 m₁` and `2 m₂`, and
`β^{m₁} β^{m₂} = β^{m₁ + m₂}`. -/
private theorem homogenizeMat_apply_mul_apply {C₁ C₂ C₃ : AnnularFilteredComplex K}
    {M : Matrix C₃.Basis C₂.Basis K} {N : Matrix C₂.Basis C₁.Basis K}
    (hM : IsEvenFiltered M) (hN : IsEvenFiltered N) (b₃ : C₃.Basis) (b₂ : C₂.Basis)
    (b₁ : C₁.Basis) :
    homogenizeMat M b₃ b₂ * homogenizeMat N b₂ b₁ =
      if C₃.aDeg b₃ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₃.aDeg b₃) then
        Polynomial.C (M b₃ b₂ * N b₂ b₁) * X ^ ((C₁.aDeg b₁ - C₃.aDeg b₃) / 2).toNat
      else 0 := by
  by_cases h1 : M b₃ b₂ = 0
  · simp [homogenizeMat_apply_of_eq_zero h1, h1]
  by_cases h2 : N b₂ b₁ = 0
  · simp [homogenizeMat_apply_of_eq_zero h2, h2]
  obtain ⟨m₁, hm₁⟩ := hM.exists_shift h1
  obtain ⟨m₂, hm₂⟩ := hN.exists_shift h2
  have hcond : C₃.aDeg b₃ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₃.aDeg b₃) :=
    ⟨by omega, m₁ + m₂, by omega⟩
  have hexp : ((C₁.aDeg b₁ - C₃.aDeg b₃) / 2).toNat = m₁ + m₂ := by omega
  rw [homogenizeMat_apply_of_shift M hm₁, homogenizeMat_apply_of_shift N hm₂,
    ite_eq_left hcond, hexp, map_mul, pow_add]
  ring

/-- Homogenization is multiplicative on even filtered matrices. -/
theorem homogenizeMat_mul {C₁ C₂ C₃ : AnnularFilteredComplex K}
    {M : Matrix C₃.Basis C₂.Basis K} {N : Matrix C₂.Basis C₁.Basis K}
    (hM : IsEvenFiltered M) (hN : IsEvenFiltered N) :
    homogenizeMat (M * N) = homogenizeMat M * homogenizeMat N := by
  apply Matrix.ext
  intro b₃ b₁
  simp only [Matrix.mul_apply, homogenizeMat_apply_mul_apply hM hN]
  dsimp only [homogenizeMat, Matrix.of_apply]
  split_ifs with hcond
  · rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  · rw [Finset.sum_const_zero]

/-- The homogenization of an even filtered chain map commutes with the deformed
differentials. -/
private theorem dDeformed_mul_homogenizeMat {C₁ C₂ : AnnularFilteredComplex K}
    {f : Matrix C₂.Basis C₁.Basis K} (hf : IsEvenFiltered f) (hcomm : C₂.d * f = f * C₁.d) :
    C₂.dDeformed * homogenizeMat f = homogenizeMat f * C₁.dDeformed := by
  rw [← homogenizeMat_d, ← homogenizeMat_d, ← homogenizeMat_mul (isEvenFiltered_d C₂) hf,
    ← homogenizeMat_mul hf (isEvenFiltered_d C₁), hcomm]

/-- The homogenization of an even filtered homotopy from `g * f` to the identity is a homotopy
from the product of the homogenizations to the identity, for the deformed differential. -/
private theorem homogenizeMat_mul_sub_one {C₁ C₂ : AnnularFilteredComplex K}
    {f : Matrix C₂.Basis C₁.Basis K} {g : Matrix C₁.Basis C₂.Basis K}
    {h : Matrix C₁.Basis C₁.Basis K} (hf : IsEvenFiltered f) (hg : IsEvenFiltered g)
    (hh : IsEvenFiltered h) (hgf : g * f - 1 = C₁.d * h + h * C₁.d) :
    homogenizeMat g * homogenizeMat f - 1 =
      C₁.dDeformed * homogenizeMat h + homogenizeMat h * C₁.dDeformed := by
  rw [← homogenizeMat_mul hg hf, ← homogenizeMat_one C₁, ← homogenizeMat_sub, hgf,
    homogenizeMat_add, homogenizeMat_mul (isEvenFiltered_d C₁) hh,
    homogenizeMat_mul hh (isEvenFiltered_d C₁), homogenizeMat_d]

/-! ### The deformed complex -/

/-- The deformed differential squares to zero: `d̃ * d̃` is the homogenization of
`d * d = 0`. -/
private theorem dDeformed_sq (A : AnnularFilteredComplex K) : A.dDeformed * A.dDeformed = 0 := by
  rw [← homogenizeMat_d, ← homogenizeMat_mul (isEvenFiltered_d A) (isEvenFiltered_d A), A.d_sq,
    homogenizeMat_zero]

/-- The expansion of an entry of `d̃ * d̃` in powers of `β`. -/
private theorem dDeformed_mul_dDeformed_apply (A : AnnularFilteredComplex K) (b₃ b₁ : A.Basis) :
    (A.dDeformed * A.dDeformed) b₃ b₁ =
      Polynomial.C ((A.dZero * A.dZero) b₃ b₁) +
        X * Polynomial.C ((A.dZero * A.dMinusTwo + A.dMinusTwo * A.dZero) b₃ b₁) +
        X ^ 2 * Polynomial.C ((A.dMinusTwo * A.dMinusTwo) b₃ b₁) := by
  simp only [Matrix.mul_apply, Matrix.add_apply, dDeformed, Matrix.of_apply, map_sum, map_mul,
    map_add, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  ring

/-- A polynomial `a + b β + c β^2` vanishes only if `a = b = c = 0`. -/
private theorem eq_zero_of_quadratic_eq_zero {a b c : K}
    (h : Polynomial.C a + X * Polynomial.C b + X ^ 2 * Polynomial.C c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C] using
      congrArg (fun p => p.coeff 0) h
  · simpa [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C] using
      congrArg (fun p => p.coeff 1) h
  · simpa [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C] using
      congrArg (fun p => p.coeff 2) h

/-- The components of `d * d = 0` in annular degrees `0`, `-2` and `-4`, read off as the
coefficients of `1`, `β` and `β^2` in `d̃ * d̃ = 0`. -/
private theorem dSq_components (A : AnnularFilteredComplex K) (b₃ b₁ : A.Basis) :
    (A.dZero * A.dZero) b₃ b₁ = 0 ∧
      (A.dZero * A.dMinusTwo + A.dMinusTwo * A.dZero) b₃ b₁ = 0 ∧
      (A.dMinusTwo * A.dMinusTwo) b₃ b₁ = 0 := by
  apply eq_zero_of_quadratic_eq_zero
  rw [← A.dDeformed_mul_dDeformed_apply, A.dDeformed_sq, Matrix.zero_apply]

/-- `d^0 ∘ d^0 = 0`: the component of `d ∘ d = 0` in annular degree `0`. -/
theorem dZero_sq (A : AnnularFilteredComplex K) : A.dZero * A.dZero = 0 :=
  Matrix.ext fun b₃ b₁ => (A.dSq_components b₃ b₁).left

/-- `d^0 ∘ d^{-2} + d^{-2} ∘ d^0 = 0`: the component of `d ∘ d = 0` in annular degree `-2`. -/
theorem dZero_dMinusTwo_add_dMinusTwo_dZero (A : AnnularFilteredComplex K) :
    A.dZero * A.dMinusTwo + A.dMinusTwo * A.dZero = 0 :=
  Matrix.ext fun b₃ b₁ => (A.dSq_components b₃ b₁).right.left

/-- `d^{-2} ∘ d^{-2} = 0`: the component of `d ∘ d = 0` in annular degree `-4`. -/
theorem dMinusTwo_sq (A : AnnularFilteredComplex K) : A.dMinusTwo * A.dMinusTwo = 0 :=
  Matrix.ext fun b₃ b₁ => (A.dSq_components b₃ b₁).right.right

/-- **Lemma 1.1, the complex**: the differential `d̃ = d^0 + β d^{-2}` gives a graded complex of
free `K[β]`-modules. Its differential has degree `(1, 0, 0)`, where `β` has annular grading
`+2`. -/
@[expose] def deformToPolyComplex (A : AnnularFilteredComplex K) : GradedFreePolyComplex K where
  Basis := A.Basis
  hDeg := A.hDeg
  qDeg := A.qDeg
  aDeg := A.aDeg
  d := A.dDeformed
  d_hDeg b₂ b₁ hne := by
    rw [← homogenizeMat_d] at hne
    exact A.d_hDeg b₂ b₁ (mt homogenizeMat_apply_of_eq_zero hne)
  d_homog b₂ b₁ := by
    rw [← homogenizeMat_d]
    exact homogenizeMat_homog (isEvenFiltered_d A) b₂ b₁
  d_sq := by
    exact A.dDeformed_sq

/-! ### Lifting chain maps and homotopy equivalences -/

/-- The expansion of an entry of `d̃ * f` in powers of `β`, for a matrix `f` over `K`. -/
private theorem dDeformed_mul_map_C_apply (A : AnnularFilteredComplex K) {Y : Type}
    (f : Matrix A.Basis Y K) (b : A.Basis) (y : Y) :
    (A.dDeformed * f.map Polynomial.C) b y =
      Polynomial.C ((A.dZero * f) b y) + X * Polynomial.C ((A.dMinusTwo * f) b y) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, dDeformed, Matrix.of_apply, map_sum, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The expansion of an entry of `f * d̃` in powers of `β`, for a matrix `f` over `K`. -/
private theorem map_C_mul_dDeformed_apply (A : AnnularFilteredComplex K) {Y : Type}
    (f : Matrix Y A.Basis K) (y : Y) (b : A.Basis) :
    (f.map Polynomial.C * A.dDeformed) y b =
      Polynomial.C ((f * A.dZero) y b) + X * Polynomial.C ((f * A.dMinusTwo) y b) := by
  simp only [Matrix.mul_apply, Matrix.map_apply, dDeformed, Matrix.of_apply, map_sum, map_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Two polynomials `a + b β` and `a' + b' β` agree only if `a = a'` and `b = b'`. -/
private theorem eq_of_linear_eq_linear {a b a' b' : K}
    (h : Polynomial.C a + X * Polynomial.C b = Polynomial.C a' + X * Polynomial.C b') :
    a = a' ∧ b = b' := by
  refine ⟨?_, ?_⟩
  · simpa [Polynomial.coeff_C] using congrArg (fun p => p.coeff 0) h
  · simpa [Polynomial.coeff_C] using congrArg (fun p => p.coeff 1) h

/-- **Lemma 1.1, the argument of the paper's proof**: if a chain map `f` commutes with
`d = d^0 + d^{-2}` and preserves the annular grading, then `f` commutes with `d^0` and with
`d^{-2}` separately, and hence with `d̃ = d^0 + β d^{-2}`.

The chain maps of Reidemeister moves do not all preserve the annular grading, so this covers
only part of Lemma 1.1; `liftHomotopyEquiv` treats maps that preserve the annular filtration. -/
theorem comm_deformed_of_aDeg_preserving {C₁ C₂ : AnnularFilteredComplex K}
    (f : Matrix C₂.Basis C₁.Basis K)
    (hf_h : ∀ b₂ b₁, f b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁)
    (hf_q : ∀ b₂ b₁, f b₂ b₁ ≠ 0 → C₂.qDeg b₂ = C₁.qDeg b₁)
    (hf_a : ∀ b₂ b₁, f b₂ b₁ ≠ 0 → C₂.aDeg b₂ = C₁.aDeg b₁)
    (hcomm : C₂.d * f = f * C₁.d) :
    C₂.dZero * f = f * C₁.dZero ∧
    C₂.dMinusTwo * f = f * C₁.dMinusTwo ∧
    ∃ fTil : GradedFreePolyComplex.Hom C₁.deformToPolyComplex C₂.deformToPolyComplex,
      fTil.mat = f.map Polynomial.C := by
  have hfe : IsEvenFiltered f := fun b₂ b₁ hne =>
    ⟨hf_q b₂ b₁ hne, (hf_a b₂ b₁ hne).le, 0, by rw [hf_a b₂ b₁ hne]; ring⟩
  -- Since `f` preserves the annular grading, its homogenization is `f` itself.
  have hhom : homogenizeMat f = f.map Polynomial.C := by
    apply Matrix.ext
    intro b₂ b₁
    by_cases h0 : f b₂ b₁ = 0
    · simp [homogenizeMat_apply_of_eq_zero h0, h0]
    · have ha := hf_a b₂ b₁ h0
      rw [homogenizeMat_apply_of_shift f (m := 0) (by omega), pow_zero, mul_one,
        Matrix.map_apply]
  -- Hence `f` commutes with the deformed differentials.
  have hcomm_hom : C₂.dDeformed * f.map Polynomial.C = f.map Polynomial.C * C₁.dDeformed := by
    rw [← hhom]
    exact dDeformed_mul_homogenizeMat hfe hcomm
  -- Comparing the coefficients of `1` and `β` gives the two separate identities.
  have hcoeff : ∀ b₂ b₁, (C₂.dZero * f) b₂ b₁ = (f * C₁.dZero) b₂ b₁ ∧
      (C₂.dMinusTwo * f) b₂ b₁ = (f * C₁.dMinusTwo) b₂ b₁ := by
    intro b₂ b₁
    apply eq_of_linear_eq_linear
    rw [← C₂.dDeformed_mul_map_C_apply, ← C₁.map_C_mul_dDeformed_apply, hcomm_hom]
  refine ⟨Matrix.ext fun b₂ b₁ => (hcoeff b₂ b₁).left,
    Matrix.ext fun b₂ b₁ => (hcoeff b₂ b₁).right, ?_⟩
  exact ⟨{
      mat := f.map Polynomial.C
      hDeg_eq := fun b₂ b₁ hne =>
        hf_h b₂ b₁ fun h0 => hne ((congrArg Polynomial.C h0).trans (map_zero _))
      homog := fun b₂ b₁ => hhom ▸ homogenizeMat_homog hfe b₂ b₁
      comm := hcomm_hom
    }, rfl⟩

/-- **Lemma 1.1, for filtered maps**: a chain homotopy equivalence `(f, g, h₁, h₂)` between
annularly filtered complexes, all of whose maps and homotopies lower the annular grading by an
even amount `2m ≥ 0`, lifts to a homotopy equivalence between the complexes with differential
`d̃ = d^0 + β d^{-2}`. The lift of `f` is `∑_m β^m f^{-2m}`, where `f^{-2m}` is the part of `f`
of annular degree `-2m`. -/
def liftHomotopyEquiv {C₁ C₂ : AnnularFilteredComplex K}
    (f : Matrix C₂.Basis C₁.Basis K) (g : Matrix C₁.Basis C₂.Basis K)
    (h₁ : Matrix C₁.Basis C₁.Basis K) (h₂ : Matrix C₂.Basis C₂.Basis K)
    (hf_h : ∀ b₂ b₁, f b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁)
    (hg_h : ∀ b₁ b₂, g b₁ b₂ ≠ 0 → C₁.hDeg b₁ = C₂.hDeg b₂)
    (hh₁_h : ∀ b₂ b₁, h₁ b₂ b₁ ≠ 0 → C₁.hDeg b₂ = C₁.hDeg b₁ - 1)
    (hh₂_h : ∀ b₂ b₁, h₂ b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₂.hDeg b₁ - 1)
    (hf_f : IsEvenFiltered f) (hg_f : IsEvenFiltered g)
    (hh₁_f : IsEvenFiltered h₁) (hh₂_f : IsEvenFiltered h₂)
    (hcomm_f : C₂.d * f = f * C₁.d) (hcomm_g : C₁.d * g = g * C₂.d)
    (hleft : g * f - 1 = C₁.d * h₁ + h₁ * C₁.d)
    (hright : f * g - 1 = C₂.d * h₂ + h₂ * C₂.d) :
    GradedFreePolyComplex.HomotopyEquiv C₁.deformToPolyComplex C₂.deformToPolyComplex where
  hom := {
    mat := homogenizeMat f
    hDeg_eq := fun b₂ b₁ hne => hf_h b₂ b₁ (mt homogenizeMat_apply_of_eq_zero hne)
    homog := homogenizeMat_homog hf_f
    comm := dDeformed_mul_homogenizeMat hf_f hcomm_f
  }
  inv := {
    mat := homogenizeMat g
    hDeg_eq := fun b₁ b₂ hne => hg_h b₁ b₂ (mt homogenizeMat_apply_of_eq_zero hne)
    homog := homogenizeMat_homog hg_f
    comm := dDeformed_mul_homogenizeMat hg_f hcomm_g
  }
  leftInv := {
    mat := homogenizeMat h₁
    hDeg_eq := fun b₂ b₁ hne => hh₁_h b₂ b₁ (mt homogenizeMat_apply_of_eq_zero hne)
    homog := homogenizeMat_homog hh₁_f
    eq_diff := by
      rw [GradedFreePolyComplex.Hom.comp_mat, GradedFreePolyComplex.Hom.id_mat]
      exact homogenizeMat_mul_sub_one hf_f hg_f hh₁_f hleft
  }
  rightInv := {
    mat := homogenizeMat h₂
    hDeg_eq := fun b₂ b₁ hne => hh₂_h b₂ b₁ (mt homogenizeMat_apply_of_eq_zero hne)
    homog := homogenizeMat_homog hh₂_f
    eq_diff := by
      rw [GradedFreePolyComplex.Hom.comp_mat, GradedFreePolyComplex.Hom.id_mat]
      exact homogenizeMat_mul_sub_one hg_f hf_f hh₂_f hright
  }

end AnnularFilteredComplex

end Papers.arxiv_1505_04484
