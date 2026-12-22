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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The normal form of a complex of free graded `K[β]`-modules (Lemma 1.2 and Corollary 1.3)

Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) describes complexes of free graded `K[β]`-modules up to isomorphism and
up to homotopy. This module proves both descriptions for a finite-rank triply graded complex over
a field `K`.

## Main results

* `GradedFreePolyComplex.exists_iso_normalForm` (Lemma 1.2): the complex is isomorphic to a direct
  sum of shifted copies of `0 → K[β] → 0` and `0 → K[β] --(β^k)--> K[β] → 0` with `k ≥ 0`.
* `GradedFreePolyComplex.exists_homotopyEquiv_reducedNormalForm` (Corollary 1.3): the complex is
  homotopy equivalent to such a direct sum in which every `k` is positive.

## Main definitions

* `GradedFreePolyComplex.conjComplex` and `GradedFreePolyComplex.isoConj`: the complex obtained
  from `C` by a change of basis that preserves the three gradings, and the isomorphism from `C`
  to it.
* `GradedFreePolyComplex.reduceNormalFormList` and
  `GradedFreePolyComplex.normalFormReduceHomotopyEquiv`: the list of summands with the copies of
  `0 → K[β] --(β^0)--> K[β] → 0` removed, and the homotopy equivalence that removes them.

## The proof of Lemma 1.2

The proof is the Gaussian elimination of the paper, by induction on the rank of the complex.

If the differential `d` is zero, every basis element spans a summand `0 → K[β] → 0`.

Otherwise choose a nonzero entry `d b₂ b₁ = a β^k` of lowest degree `k`. Every entry of `d` is
homogeneous, hence a monomial, so `β^k` divides every entry of `d`; write `d = β^k d'`. Order the
basis so that `b₁` and `b₂` come first, and write, as in the paper,
`d = (a β^k, γ; κ, ω)` with `γ = β^k γ'` and `κ = β^k κ'`. Three changes of basis follow.

1. Replace each `y ≠ b₁` by `y - a⁻¹ γ'_y b₁`. This removes `γ`. Because `d ∘ d = 0`, the same
   change of basis removes the row of `d` indexed by `b₁`.
2. Replace `b₂` by `b₂ + a⁻¹ ∑ κ'_x x`. This removes `κ`, and again by `d ∘ d = 0` it removes
   the column of `d` indexed by `b₂`. The entry `ω` becomes `ω - a⁻¹ κ' γ`.
3. Rescale `b₁` by `a⁻¹`, so that the pivot becomes `β^k`.

Now `b₁` and `b₂` span a summand `0 → K[β] --(β^k)--> K[β] → 0`, the remaining basis elements
span a complementary subcomplex of rank two less, and the induction continues. In the Lean
source the pivot is a `Pivot C`, the two shears are `1 + Pivot.gammaMat` and
`1 - Pivot.kappaMat`, and the differential after each change of basis is `Pivot.d1`, `Pivot.d2`
and `Pivot.d3`.

## The proof of Corollary 1.3

The map `β^0` is invertible, so each summand with `k = 0` is contractible
(`elemStepZeroContractible`). Removing these summands one at a time gives the homotopy
equivalence `normalFormReduceHomotopyEquiv`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484.GradedFreePolyComplex

open Polynomial Matrix

/-! ### Changes of basis -/

section Conjugation

variable {K : Type} [CommRing K]

/-- The complex obtained from `C` by the change of basis `P`, with inverse `Pinv`: it has the
same basis and gradings as `C`, and differential `P * d * Pinv`. The matrices `P` and `Pinv` must
preserve the three gradings. -/
@[expose] def conjComplex (C : GradedFreePolyComplex K)
    (P Pinv : Matrix C.Basis C.Basis K[X])
    (hP_h : ∀ x y, P x y ≠ 0 → C.hDeg x = C.hDeg y)
    (hP_hom : ∀ x y, IsHomogEntry (C.qDeg y) (C.aDeg y) (C.qDeg x) (C.aDeg x) (P x y))
    (hPi_h : ∀ x y, Pinv x y ≠ 0 → C.hDeg x = C.hDeg y)
    (hPi_hom : ∀ x y, IsHomogEntry (C.qDeg y) (C.aDeg y) (C.qDeg x) (C.aDeg x) (Pinv x y))
    (hPiP : Pinv * P = 1) : GradedFreePolyComplex K where
  Basis := C.Basis
  hDeg := C.hDeg
  qDeg := C.qDeg
  aDeg := C.aDeg
  d := P * C.d * Pinv
  d_hDeg x y hne := by
    rw [Matrix.mul_apply] at hne
    obtain ⟨z, -, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hL := left_ne_zero_of_mul hne1
    have hR := hPi_h z y (right_ne_zero_of_mul hne1)
    rw [Matrix.mul_apply] at hL
    obtain ⟨w, -, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hL
    have h1 := hP_h x w (left_ne_zero_of_mul hne2)
    have h2 := C.d_hDeg w z (right_ne_zero_of_mul hne2)
    omega
  d_homog x y := by
    rw [Matrix.mul_apply]
    refine IsHomogEntry.sum fun z _ => ?_
    refine IsHomogEntry.mul ?_ (hPi_hom z y)
    rw [Matrix.mul_apply]
    exact IsHomogEntry.sum fun w _ => (hP_hom x w).mul (C.d_homog w z)
  d_sq := by
    calc (P * C.d * Pinv) * (P * C.d * Pinv)
        = P * C.d * (Pinv * P) * C.d * Pinv := by simp only [Matrix.mul_assoc]
      _ = P * (C.d * C.d) * Pinv := by rw [hPiP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [C.d_sq, Matrix.mul_zero, Matrix.zero_mul]

/-- The change of basis `P` is an isomorphism from `C` to `conjComplex C P Pinv`. -/
def isoConj (C : GradedFreePolyComplex K)
    (P Pinv : Matrix C.Basis C.Basis K[X])
    (hP_h : ∀ x y, P x y ≠ 0 → C.hDeg x = C.hDeg y)
    (hP_hom : ∀ x y, IsHomogEntry (C.qDeg y) (C.aDeg y) (C.qDeg x) (C.aDeg x) (P x y))
    (hPi_h : ∀ x y, Pinv x y ≠ 0 → C.hDeg x = C.hDeg y)
    (hPi_hom : ∀ x y, IsHomogEntry (C.qDeg y) (C.aDeg y) (C.qDeg x) (C.aDeg x) (Pinv x y))
    (hPiP : Pinv * P = 1) (hPPi : P * Pinv = 1) :
    Iso C (conjComplex C P Pinv hP_h hP_hom hPi_h hPi_hom hPiP) where
  hom := {
    mat := P
    hDeg_eq := hP_h
    homog := hP_hom
    comm := by
      -- Unfold `conjComplex.d` and identify `(conjComplex ...).Basis` with `C.Basis`.
      change (P * C.d * Pinv) * P = P * C.d
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPiP, Matrix.mul_one]
  }
  inv := {
    mat := Pinv
    hDeg_eq := hPi_h
    homog := hPi_hom
    comm := by
      -- Unfold `conjComplex.d` and identify `(conjComplex ...).Basis` with `C.Basis`.
      change C.d * Pinv = Pinv * (P * C.d * Pinv)
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPiP, Matrix.one_mul]
  }
  inv_comp_hom := by
    apply Hom.ext
    rw [Hom.comp_mat, Hom.id_mat]
    exact hPiP
  hom_comp_inv := by
    apply Hom.ext
    rw [Hom.comp_mat, Hom.id_mat]
    exact hPPi

end Conjugation

/-! ### Matrices that preserve the gradings -/

section GradedMatrices

variable {K : Type} [CommRing K]

/-- A square matrix on the basis of `C` preserves the three gradings: a nonzero entry relates
basis elements of the same homological degree, and every entry is homogeneous for the quantum and
annular gradings. These are the matrices allowed as changes of basis in `conjComplex`. -/
private structure IsGradedMat (C : GradedFreePolyComplex K)
    (M : Matrix C.Basis C.Basis K[X]) : Prop where
  hDeg_eq : ∀ x y, M x y ≠ 0 → C.hDeg x = C.hDeg y
  homog : ∀ x y, IsHomogEntry (C.qDeg y) (C.aDeg y) (C.qDeg x) (C.aDeg x) (M x y)

/-- A constant is homogeneous of degree zero. -/
private theorem isHomogEntry_C (c : K) (q a : ℤ) : IsHomogEntry q a q a (Polynomial.C c) := by
  simpa using isHomogEntry_C_mul_X_pow c 0 (q₁ := q) (a₁ := a) rfl (by omega)

private theorem IsGradedMat.one (C : GradedFreePolyComplex K) : IsGradedMat C 1 where
  hDeg_eq x y hne := (Hom.id C).hDeg_eq x y (by rwa [Hom.id_mat])
  homog x y := by simpa only [Hom.id_mat] using (Hom.id C).homog x y

/-- A diagonal matrix of constants preserves the gradings. -/
private theorem IsGradedMat.diagonal_C (C : GradedFreePolyComplex K) (c : C.Basis → K) :
    IsGradedMat C (Matrix.diagonal fun x => Polynomial.C (c x)) where
  hDeg_eq x y hne := by
    by_cases hxy : x = y
    · rw [hxy]
    · exact absurd (Matrix.diagonal_apply_ne _ hxy) hne
  homog x y := by
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.diagonal_apply_eq]
      exact isHomogEntry_C _ _ _
    · rw [Matrix.diagonal_apply_ne _ hxy]
      exact isHomogEntry_zero _ _ _ _

variable {C : GradedFreePolyComplex K} {M N : Matrix C.Basis C.Basis K[X]}

private theorem IsGradedMat.add (hM : IsGradedMat C M) (hN : IsGradedMat C N) :
    IsGradedMat C (M + N) where
  hDeg_eq x y hne := by
    by_cases h : M x y = 0
    · exact hN.hDeg_eq x y (by rwa [Matrix.add_apply, h, zero_add] at hne)
    · exact hM.hDeg_eq x y h
  homog x y := (hM.homog x y).add (hN.homog x y)

private theorem IsGradedMat.sub (hM : IsGradedMat C M) (hN : IsGradedMat C N) :
    IsGradedMat C (M - N) where
  hDeg_eq x y hne := by
    by_cases h : M x y = 0
    · exact hN.hDeg_eq x y (by rwa [Matrix.sub_apply, h, zero_sub, neg_ne_zero] at hne)
    · exact hM.hDeg_eq x y h
  homog x y := (hM.homog x y).sub (hN.homog x y)

private theorem IsGradedMat.mul (hM : IsGradedMat C M) (hN : IsGradedMat C N) :
    IsGradedMat C (M * N) where
  hDeg_eq x y hne := by
    rw [Matrix.mul_apply] at hne
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hM.hDeg_eq x z (left_ne_zero_of_mul hz)).trans
      (hN.hDeg_eq z y (right_ne_zero_of_mul hz))
  homog x y := by
    rw [Matrix.mul_apply]
    exact IsHomogEntry.sum fun z _ => (hM.homog x z).mul (hN.homog z y)

/-- The differential has no diagonal entries, because it raises the homological degree. -/
private theorem d_apply_self (C : GradedFreePolyComplex K) (x : C.Basis) : C.d x x = 0 := by
  by_contra h
  have := C.d_hDeg x x h
  omega

/-- The entries of the equation `M * M = 0`. -/
private theorem sum_mul_eq_zero_of_sq {n : Type*} [Fintype n] {M : Matrix n n K[X]}
    (h : M * M = 0) (x z : n) : ∑ w, M x w * M w z = 0 := by
  rw [← Matrix.mul_apply, h, Matrix.zero_apply]

/-- If `E * E = 0` then `1 - E` is a left inverse of `1 + E`. -/
private theorem one_sub_mul_one_add {R : Type*} [Ring R] {E : R} (hE : E * E = 0) :
    (1 - E) * (1 + E) = 1 := by
  simp only [sub_mul, mul_add, one_mul, mul_one, hE, sub_zero, sub_add_cancel]

/-- If `E * E = 0` then `1 - E` is a right inverse of `1 + E`. -/
private theorem one_add_mul_one_sub {R : Type*} [Ring R] {E : R} (hE : E * E = 0) :
    (1 + E) * (1 - E) = 1 := by
  simp only [add_mul, mul_sub, one_mul, mul_one, hE, add_zero, add_sub_cancel_right]

/-- The inverse of a product is the product of the inverses in the opposite order. -/
private theorem mul_mul_eq_one {R : Type*} [Monoid R] {A A' B B' : R}
    (hA : A' * A = 1) (hB : B' * B = 1) : (A' * B') * (B * A) = 1 := by
  rw [mul_assoc, ← mul_assoc B', hB, one_mul, hA]

/-- Conjugation preserves the equation `d * d = 0`. -/
private theorem conj_mul_conj {R : Type*} [Ring R] {A A' d : R}
    (hA : A' * A = 1) (hd : d * d = 0) : (A * d * A') * (A * d * A') = 0 := by
  calc (A * d * A') * (A * d * A') = A * (d * (A' * A) * d) * A' := by simp only [mul_assoc]
    _ = 0 := by rw [hA, mul_one, hd, mul_zero, zero_mul]

/-- Removing one element `b₀` from a type: `α` is the disjoint union of `{b₀}` and its
complement. -/
private def sumSubtypeNeEquiv {α : Type} [DecidableEq α] (b₀ : α) :
    Unit ⊕ {b : α // b ≠ b₀} ≃ α where
  toFun := Sum.elim (fun _ => b₀) Subtype.val
  invFun b := if h : b = b₀ then Sum.inl () else Sum.inr ⟨b, h⟩
  left_inv := by
    rintro (u | ⟨b, hb⟩)
    · simp
    · simp [hb]
  right_inv b := by
    by_cases h : b = b₀
    · simp [h]
    · simp [h]

end GradedMatrices

section Lemma12

variable {K : Type} [Field K]

/-! ### The case of a zero differential -/

/-- A complex with no basis elements is isomorphic to the empty direct sum. -/
private def isoNormalFormNil (C : GradedFreePolyComplex K) [IsEmpty C.Basis] :
    Iso C (normalFormComplex []) :=
  (isoOfBasisEquiv (C₂ := zeroComplex) (Equiv.equivPEmpty C.Basis)
    isEmptyElim isEmptyElim isEmptyElim isEmptyElim).trans normalFormComplexNilIso.symm

/-- If the differential of `C` is zero, a basis element `b₀` spans a summand `0 → K[β] → 0`, and
the other basis elements span a complement of smaller rank. -/
private theorem exists_iso_elemZero_directSum (C : GradedFreePolyComplex K) (hd : C.d = 0)
    (b₀ : C.Basis) :
    ∃ C' : GradedFreePolyComplex K, C'.totalRank < C.totalRank ∧
      Nonempty (Iso C ((elemZero (C.hDeg b₀) (C.qDeg b₀) (C.aDeg b₀)).directSum C')) := by
  -- The complement: the basis elements other than `b₀`, with zero differential.
  let C' : GradedFreePolyComplex K :=
    { Basis := {b : C.Basis // b ≠ b₀}
      hDeg := fun b => C.hDeg b.val
      qDeg := fun b => C.qDeg b.val
      aDeg := fun b => C.aDeg b.val
      d := 0
      d_hDeg := fun _ _ h => (h rfl).elim
      d_homog := fun _ _ => isHomogEntry_zero _ _ _ _
      d_sq := by simp }
  have hlt : C'.totalRank < C.totalRank := Fintype.card_subtype_lt (x := b₀) fun h => h rfl
  have hdiff : ∀ u v : Unit ⊕ C'.Basis,
      C.d (sumSubtypeNeEquiv b₀ u) (sumSubtypeNeEquiv b₀ v) =
        ((elemZero (C.hDeg b₀) (C.qDeg b₀) (C.aDeg b₀)).directSum C').d u v := by
    intro u v
    rw [hd]
    rcases u with u | u <;> rcases v with v | v <;> rfl
  exact ⟨C', hlt, ⟨(isoOfBasisEquiv (sumSubtypeNeEquiv b₀)
    (by rintro (u | u) <;> rfl) (by rintro (u | u) <;> rfl) (by rintro (u | u) <;> rfl)
    hdiff).symm⟩⟩

/-! ### The pivot

From here to `exists_iso_elemStep_directSum` the differential of `C` is nonzero. -/

/-- A pivot of `C`: a nonzero entry `d b₂ b₁ = a β^k` of the differential whose degree `k` is
lowest among the nonzero entries. -/
private structure Pivot (C : GradedFreePolyComplex K) where
  /-- The basis element on which the pivot is the coefficient of `d b₁`. -/
  b₁ : C.Basis
  /-- The basis element whose coefficient in `d b₁` is the pivot. -/
  b₂ : C.Basis
  /-- The degree of the pivot. -/
  k : ℕ
  /-- The coefficient of the pivot. -/
  a : K
  ha : a ≠ 0
  hpiv : C.d b₂ b₁ = Polynomial.C a * X ^ k
  h_hDeg : C.hDeg b₂ = C.hDeg b₁ + 1
  hb_ne : b₂ ≠ b₁
  h_qDeg : C.qDeg b₁ = C.qDeg b₂
  h_aDeg : C.aDeg b₁ = C.aDeg b₂ + 2 * (k : ℤ)
  /-- No nonzero entry of the differential has degree lower than `k`. -/
  hk_le : ∀ x y, C.d x y ≠ 0 → k ≤ (C.d x y).natDegree

/-- A nonzero differential has a pivot. -/
private theorem exists_pivot (C : GradedFreePolyComplex K) (hd : C.d ≠ 0) :
    Nonempty (Pivot C) := by
  classical
  -- The positions of the nonzero entries form a nonempty finite set.
  let nz : Finset (C.Basis × C.Basis) := Finset.univ.filter fun e => C.d e.fst e.snd ≠ 0
  have hnz : nz.Nonempty := by
    obtain ⟨x, y, hxy⟩ : ∃ x y, C.d x y ≠ 0 := by
      by_contra h
      exact hd (Matrix.ext fun x y => not_not.mp fun hxy => h ⟨x, y, hxy⟩)
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
  -- Choose a position where the degree is lowest.
  obtain ⟨⟨b₂, b₁⟩, hmem, hmin⟩ :=
    Finset.exists_min_image nz (fun e => (C.d e.fst e.snd).natDegree) hnz
  have hne : C.d b₂ b₁ ≠ 0 := (Finset.mem_filter.mp hmem).right
  have h_hDeg : C.hDeg b₂ = C.hDeg b₁ + 1 := C.d_hDeg b₂ b₁ hne
  obtain ⟨h_qDeg, h_aDeg⟩ := (C.d_homog b₂ b₁).deg_of_ne_zero hne
  exact ⟨{
    b₁ := b₁
    b₂ := b₂
    k := (C.d b₂ b₁).natDegree
    a := (C.d b₂ b₁).coeff (C.d b₂ b₁).natDegree
    ha := Polynomial.leadingCoeff_ne_zero.mpr hne
    hpiv := (C.d_homog b₂ b₁).eq_C_mul_X_pow
    h_hDeg := h_hDeg
    hb_ne := fun hEq => by rw [hEq] at h_hDeg; omega
    h_qDeg := h_qDeg
    h_aDeg := h_aDeg
    hk_le := fun x y hxy => hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩) }⟩

namespace Pivot

variable {C : GradedFreePolyComplex K}

private theorem C_inv_mul_C (p : Pivot C) : Polynomial.C p.a⁻¹ * Polynomial.C p.a = 1 := by
  rw [← Polynomial.C_mul, inv_mul_cancel₀ p.ha, Polynomial.C_1]

/-- The differential divided by `β^k`: the matrix `d'` with `d = β^k d'`. It exists because
every entry of `d` is a monomial of degree at least `k`. -/
private def quot (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  Matrix.of fun x y =>
    Polynomial.C (C.d x y).leadingCoeff * X ^ ((C.d x y).natDegree - p.k)

private theorem quot_apply (p : Pivot C) (x y : C.Basis) :
    p.quot x y = Polynomial.C (C.d x y).leadingCoeff * X ^ ((C.d x y).natDegree - p.k) :=
  rfl

private theorem quot_eq_zero (p : Pivot C) {x y : C.Basis} (h : C.d x y = 0) : p.quot x y = 0 := by
  rw [p.quot_apply, h, leadingCoeff_zero, Polynomial.C_0, zero_mul]

private theorem X_pow_mul_quot (p : Pivot C) (x y : C.Basis) : X ^ p.k * p.quot x y = C.d x y := by
  by_cases h : C.d x y = 0
  · rw [p.quot_eq_zero h, mul_zero, h]
  · rw [p.quot_apply, mul_left_comm, ← pow_add, Nat.add_sub_of_le (p.hk_le x y h)]
    exact (C.d_homog x y).eq_C_mul_X_pow.symm

/-- The pivot entry of `d'` is the constant `a`. -/
private theorem quot_pivot (p : Pivot C) : p.quot p.b₂ p.b₁ = Polynomial.C p.a :=
  mul_left_cancel₀ (pow_ne_zero p.k X_ne_zero)
    ((p.X_pow_mul_quot p.b₂ p.b₁).trans (p.hpiv.trans (mul_comm _ _)))

/-- `d' * d = 0`, because `β^k (d' * d) = d * d = 0`. -/
private theorem quot_mul_d (p : Pivot C) : p.quot * C.d = 0 := by
  refine Matrix.ext fun x z => ?_
  apply mul_left_cancel₀ (pow_ne_zero p.k (X_ne_zero (R := K)))
  rw [Matrix.zero_apply, mul_zero, Matrix.mul_apply, Finset.mul_sum,
    ← sum_mul_eq_zero_of_sq C.d_sq x z]
  exact Finset.sum_congr rfl fun w _ => by rw [← mul_assoc, p.X_pow_mul_quot]

/-- An entry of `d'` is homogeneous, with the annular grading of its source lowered by `2 k`. -/
private theorem quot_homog (p : Pivot C) (x y : C.Basis) :
    IsHomogEntry (C.qDeg y) (C.aDeg y - 2 * (p.k : ℤ)) (C.qDeg x) (C.aDeg x) (p.quot x y) := by
  by_cases h : C.d x y = 0
  · rw [p.quot_eq_zero h]
    exact isHomogEntry_zero _ _ _ _
  · obtain ⟨hq, ha⟩ := (C.d_homog x y).deg_of_ne_zero h
    have hle := p.hk_le x y h
    rw [p.quot_apply]
    exact isHomogEntry_C_mul_X_pow _ _ hq (by omega)

/-- The row `γ'` of `d'` indexed by `b₂` is homogeneous as a map to `b₁`. -/
private theorem quot_row_homog (p : Pivot C) (y : C.Basis) :
    IsHomogEntry (C.qDeg y) (C.aDeg y) (C.qDeg p.b₁) (C.aDeg p.b₁) (p.quot p.b₂ y) := by
  intro n hn
  obtain ⟨hq, ha⟩ := p.quot_homog p.b₂ y n hn
  have := p.h_aDeg
  exact ⟨hq.trans p.h_qDeg.symm, by omega⟩

/-- The column `κ'` of `d'` indexed by `b₁` is homogeneous as a map from `b₂`. -/
private theorem quot_col_homog (p : Pivot C) (x : C.Basis) :
    IsHomogEntry (C.qDeg p.b₂) (C.aDeg p.b₂) (C.qDeg x) (C.aDeg x) (p.quot x p.b₁) := by
  intro n hn
  obtain ⟨hq, ha⟩ := p.quot_homog x p.b₁ n hn
  have := p.h_aDeg
  exact ⟨p.h_qDeg.symm.trans hq, by omega⟩

/-! ### First change of basis: removing `γ` -/

/-- The matrix whose only nonzero entries are `a⁻¹ γ'_y`, in row `b₁` and column `y ≠ b₁`. -/
private def gammaMat (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  Matrix.of fun x y =>
    if x = p.b₁ ∧ y ≠ p.b₁ then Polynomial.C p.a⁻¹ * p.quot p.b₂ y else 0

private theorem gammaMat_apply_of_ne (p : Pivot C) {x : C.Basis} (hx : x ≠ p.b₁) (y : C.Basis) :
    p.gammaMat x y = 0 := by
  simp [gammaMat, hx]

private theorem gammaMat_apply_col (p : Pivot C) (x : C.Basis) : p.gammaMat x p.b₁ = 0 := by
  simp [gammaMat]

private theorem gammaMat_apply_row (p : Pivot C) {y : C.Basis} (hy : y ≠ p.b₁) :
    p.gammaMat p.b₁ y = Polynomial.C p.a⁻¹ * p.quot p.b₂ y := by
  simp [gammaMat, hy]

/-- Row `b₁` of `gammaMat` is `a⁻¹` times row `b₂` of `d'`, with the pivot entry removed. -/
private theorem gammaMat_row_eq (p : Pivot C) (w : C.Basis) :
    p.gammaMat p.b₁ w =
      Polynomial.C p.a⁻¹ * p.quot p.b₂ w - (1 : Matrix C.Basis C.Basis K[X]) p.b₁ w := by
  by_cases hw : w = p.b₁
  · rw [hw, p.gammaMat_apply_col, p.quot_pivot, p.C_inv_mul_C, Matrix.one_apply_eq, sub_self]
  · rw [p.gammaMat_apply_row hw, Matrix.one_apply_ne (Ne.symm hw), sub_zero]

private theorem mul_gammaMat (p : Pivot C) (M : Matrix C.Basis C.Basis K[X]) (x y : C.Basis) :
    (M * p.gammaMat) x y = M x p.b₁ * p.gammaMat p.b₁ y := by
  rw [Matrix.mul_apply]
  exact Fintype.sum_eq_single p.b₁ fun z hz => by rw [p.gammaMat_apply_of_ne hz, mul_zero]

private theorem gammaMat_mul_of_ne (p : Pivot C) (M : Matrix C.Basis C.Basis K[X]) {x : C.Basis}
    (hx : x ≠ p.b₁) (z : C.Basis) : (p.gammaMat * M) x z = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun w _ => by rw [p.gammaMat_apply_of_ne hx, zero_mul]

private theorem gammaMat_sq (p : Pivot C) : p.gammaMat * p.gammaMat = 0 := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.zero_apply, p.mul_gammaMat, p.gammaMat_apply_col, zero_mul]

private theorem gammaMat_graded (p : Pivot C) : IsGradedMat C p.gammaMat where
  hDeg_eq x y hne := by
    by_cases hx : x = p.b₁
    · by_cases hy : y = p.b₁
      · rw [hx, hy]
      · rw [hx, p.gammaMat_apply_row hy] at hne
        have h1 := C.d_hDeg p.b₂ y (mt p.quot_eq_zero (right_ne_zero_of_mul hne))
        have h2 := p.h_hDeg
        rw [hx]
        omega
    · exact absurd (p.gammaMat_apply_of_ne hx y) hne
  homog x y := by
    by_cases hx : x = p.b₁
    · by_cases hy : y = p.b₁
      · rw [hy, p.gammaMat_apply_col]
        exact isHomogEntry_zero _ _ _ _
      · rw [hx, p.gammaMat_apply_row hy]
        exact (isHomogEntry_C _ _ _).mul (p.quot_row_homog y)
    · rw [p.gammaMat_apply_of_ne hx]
      exact isHomogEntry_zero _ _ _ _

/-- Row `b₁` of `gammaMat * d` is minus row `b₁` of `d`. This is where `d * d = 0` enters. -/
private theorem gammaMat_mul_d (p : Pivot C) (z : C.Basis) :
    (p.gammaMat * C.d) p.b₁ z = -C.d p.b₁ z := by
  calc (p.gammaMat * C.d) p.b₁ z
      = ∑ w, (Polynomial.C p.a⁻¹ * (p.quot p.b₂ w * C.d w z) -
          (1 : Matrix C.Basis C.Basis K[X]) p.b₁ w * C.d w z) := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun w _ => by rw [p.gammaMat_row_eq]; ring
    _ = Polynomial.C p.a⁻¹ * (p.quot * C.d) p.b₂ z -
          ((1 : Matrix C.Basis C.Basis K[X]) * C.d) p.b₁ z := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.mul_apply, Matrix.mul_apply]
    _ = -C.d p.b₁ z := by rw [p.quot_mul_d, Matrix.one_mul, Matrix.zero_apply, mul_zero, zero_sub]

/-- The differential after the first change of basis. -/
private def d1 (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  (1 + p.gammaMat) * C.d * (1 - p.gammaMat)

private theorem one_add_gammaMat_mul_d_row_b1 (p : Pivot C) (z : C.Basis) :
    ((1 + p.gammaMat) * C.d) p.b₁ z = 0 := by
  rw [add_mul, one_mul, Matrix.add_apply, p.gammaMat_mul_d, add_neg_cancel]

private theorem one_add_gammaMat_mul_d_of_ne (p : Pivot C) {x :
    C.Basis} (hx : x ≠ p.b₁) (z : C.Basis) :
    ((1 + p.gammaMat) * C.d) x z = C.d x z := by
  rw [add_mul, one_mul, Matrix.add_apply, p.gammaMat_mul_of_ne _ hx, add_zero]

private theorem d1_apply (p : Pivot C) (x y : C.Basis) :
    p.d1 x y = ((1 + p.gammaMat) * C.d) x y -
      ((1 + p.gammaMat) * C.d) x p.b₁ * p.gammaMat p.b₁ y := by
  rw [d1, mul_sub, mul_one, Matrix.sub_apply, p.mul_gammaMat]

private theorem d1_sq (p : Pivot C) : p.d1 * p.d1 = 0 :=
  conj_mul_conj (one_sub_mul_one_add p.gammaMat_sq) C.d_sq

/-- After the first change of basis, row `b₁` is zero. -/
private theorem d1_row_b1 (p : Pivot C) (y : C.Basis) : p.d1 p.b₁ y = 0 := by
  rw [p.d1_apply, p.one_add_gammaMat_mul_d_row_b1, p.one_add_gammaMat_mul_d_row_b1, zero_mul,
    sub_zero]

/-- The first change of basis does not alter column `b₁`. -/
private theorem d1_col_b1 (p : Pivot C) (x : C.Basis) : p.d1 x p.b₁ = C.d x p.b₁ := by
  rw [p.d1_apply, p.gammaMat_apply_col, mul_zero, sub_zero]
  by_cases hx : x = p.b₁
  · rw [hx, p.one_add_gammaMat_mul_d_row_b1, d_apply_self]
  · exact p.one_add_gammaMat_mul_d_of_ne hx p.b₁

/-- After the first change of basis, row `b₂` is zero away from the pivot: `γ` is removed. -/
private theorem d1_row_b2 (p : Pivot C) {y : C.Basis} (hy : y ≠ p.b₁) : p.d1 p.b₂ y = 0 := by
  rw [p.d1_apply, p.one_add_gammaMat_mul_d_of_ne p.hb_ne, p.one_add_gammaMat_mul_d_of_ne p.hb_ne,
    p.gammaMat_apply_row hy, p.hpiv, ← p.X_pow_mul_quot p.b₂ y]
  linear_combination (-(X ^ p.k * p.quot p.b₂ y)) * p.C_inv_mul_C

/-! ### Second change of basis: removing `κ` -/

/-- The matrix whose only nonzero entries are `a⁻¹ κ'_x`, in column `b₂` and row `x ≠ b₂`. -/
private def kappaMat (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  Matrix.of fun x y =>
    if x ≠ p.b₂ ∧ y = p.b₂ then Polynomial.C p.a⁻¹ * p.quot x p.b₁ else 0

private theorem kappaMat_apply_of_ne (p : Pivot C) (x : C.Basis) {y : C.Basis} (hy : y ≠ p.b₂) :
    p.kappaMat x y = 0 := by
  simp [kappaMat, hy]

private theorem kappaMat_apply_row (p : Pivot C) (y : C.Basis) : p.kappaMat p.b₂ y = 0 := by
  simp [kappaMat]

private theorem kappaMat_apply_col (p : Pivot C) {x : C.Basis} (hx : x ≠ p.b₂) :
    p.kappaMat x p.b₂ = Polynomial.C p.a⁻¹ * p.quot x p.b₁ := by
  simp [kappaMat, hx]

/-- Column `b₂` of `kappaMat` is `a⁻¹` times column `b₁` of `d'`, with the pivot entry
removed. -/
private theorem kappaMat_col_eq (p : Pivot C) (w : C.Basis) :
    p.kappaMat w p.b₂ =
      Polynomial.C p.a⁻¹ * p.quot w p.b₁ - (1 : Matrix C.Basis C.Basis K[X]) w p.b₂ := by
  by_cases hw : w = p.b₂
  · rw [hw, p.kappaMat_apply_row, p.quot_pivot, p.C_inv_mul_C, Matrix.one_apply_eq, sub_self]
  · rw [p.kappaMat_apply_col hw, Matrix.one_apply_ne hw, sub_zero]

private theorem kappaMat_mul (p : Pivot C) (M : Matrix C.Basis C.Basis K[X]) (x y : C.Basis) :
    (p.kappaMat * M) x y = p.kappaMat x p.b₂ * M p.b₂ y := by
  rw [Matrix.mul_apply]
  exact Fintype.sum_eq_single p.b₂ fun z hz => by rw [p.kappaMat_apply_of_ne x hz, zero_mul]

private theorem mul_kappaMat_of_ne (p : Pivot C) (M : Matrix C.Basis C.Basis K[X]) (x : C.Basis)
    {y : C.Basis} (hy : y ≠ p.b₂) : (M * p.kappaMat) x y = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun w _ => by rw [p.kappaMat_apply_of_ne w hy, mul_zero]

private theorem kappaMat_sq (p : Pivot C) : p.kappaMat * p.kappaMat = 0 := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.zero_apply, p.kappaMat_mul, p.kappaMat_apply_row, mul_zero]

private theorem kappaMat_graded (p : Pivot C) : IsGradedMat C p.kappaMat where
  hDeg_eq x y hne := by
    by_cases hy : y = p.b₂
    · by_cases hx : x = p.b₂
      · rw [hx, hy]
      · rw [hy, p.kappaMat_apply_col hx] at hne
        have h1 := C.d_hDeg x p.b₁ (mt p.quot_eq_zero (right_ne_zero_of_mul hne))
        have h2 := p.h_hDeg
        rw [hy]
        omega
    · exact absurd (p.kappaMat_apply_of_ne x hy) hne
  homog x y := by
    by_cases hy : y = p.b₂
    · by_cases hx : x = p.b₂
      · rw [hx, p.kappaMat_apply_row]
        exact isHomogEntry_zero _ _ _ _
      · rw [hy, p.kappaMat_apply_col hx]
        exact (isHomogEntry_C _ _ _).mul (p.quot_col_homog x)
    · rw [p.kappaMat_apply_of_ne x hy]
      exact isHomogEntry_zero _ _ _ _

/-- `d1 * d'` vanishes in column `b₁`, because column `b₁` of `β^k d'` is column `b₁` of `d1`
and `d1 * d1 = 0`. -/
private theorem d1_mul_quot_col_b1 (p : Pivot C) (x : C.Basis) : (p.d1 * p.quot) x p.b₁ = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero p.k (X_ne_zero (R := K)))
  rw [mul_zero, Matrix.mul_apply, Finset.mul_sum, ← sum_mul_eq_zero_of_sq p.d1_sq x p.b₁]
  exact Finset.sum_congr rfl fun w _ => by rw [mul_left_comm, p.X_pow_mul_quot, p.d1_col_b1]

/-- Column `b₂` of `d1 * kappaMat` is minus column `b₂` of `d1`. -/
private theorem d1_mul_kappaMat (p : Pivot C) (x : C.Basis) :
    (p.d1 * p.kappaMat) x p.b₂ = -p.d1 x p.b₂ := by
  calc (p.d1 * p.kappaMat) x p.b₂
      = ∑ w, (Polynomial.C p.a⁻¹ * (p.d1 x w * p.quot w p.b₁) -
          p.d1 x w * (1 : Matrix C.Basis C.Basis K[X]) w p.b₂) := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun w _ => by rw [p.kappaMat_col_eq]; ring
    _ = Polynomial.C p.a⁻¹ * (p.d1 * p.quot) x p.b₁ -
          (p.d1 * (1 : Matrix C.Basis C.Basis K[X])) x p.b₂ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Matrix.mul_apply, Matrix.mul_apply]
    _ = -p.d1 x p.b₂ := by rw [p.d1_mul_quot_col_b1, Matrix.mul_one, mul_zero, zero_sub]

/-- The differential after the second change of basis. -/
private def d2 (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  (1 - p.kappaMat) * p.d1 * (1 + p.kappaMat)

private theorem d1_mul_one_add_kappaMat_col_b2 (p : Pivot C) (x : C.Basis) :
    (p.d1 * (1 + p.kappaMat)) x p.b₂ = 0 := by
  rw [mul_add, mul_one, Matrix.add_apply, p.d1_mul_kappaMat, add_neg_cancel]

private theorem d1_mul_one_add_kappaMat_of_ne (p : Pivot C) (x :
    C.Basis) {y : C.Basis} (hy : y ≠ p.b₂) :
    (p.d1 * (1 + p.kappaMat)) x y = p.d1 x y := by
  rw [mul_add, mul_one, Matrix.add_apply, p.mul_kappaMat_of_ne _ x hy, add_zero]

private theorem d2_apply (p : Pivot C) (x y : C.Basis) :
    p.d2 x y = (p.d1 * (1 + p.kappaMat)) x y -
      p.kappaMat x p.b₂ * (p.d1 * (1 + p.kappaMat)) p.b₂ y := by
  rw [d2, Matrix.mul_assoc, sub_mul, one_mul, Matrix.sub_apply, p.kappaMat_mul]

/-- After the second change of basis, column `b₂` is zero. -/
private theorem d2_col_b2 (p : Pivot C) (x : C.Basis) : p.d2 x p.b₂ = 0 := by
  rw [p.d2_apply, p.d1_mul_one_add_kappaMat_col_b2, p.d1_mul_one_add_kappaMat_col_b2, mul_zero,
    sub_zero]

/-- The second change of basis does not alter the pivot. -/
private theorem d2_pivot (p : Pivot C) : p.d2 p.b₂ p.b₁ = Polynomial.C p.a * X ^ p.k := by
  rw [p.d2_apply, p.kappaMat_apply_row, zero_mul, sub_zero,
    p.d1_mul_one_add_kappaMat_of_ne _ p.hb_ne.symm, p.d1_col_b1, p.hpiv]

/-- After the second change of basis, row `b₁` is still zero. -/
private theorem d2_row_b1 (p : Pivot C) (y : C.Basis) : p.d2 p.b₁ y = 0 := by
  have hrow : (p.d1 * (1 + p.kappaMat)) p.b₁ y = 0 := by
    by_cases hy : y = p.b₂
    · rw [hy, p.d1_mul_one_add_kappaMat_col_b2]
    · rw [p.d1_mul_one_add_kappaMat_of_ne _ hy, p.d1_row_b1]
  rw [p.d2_apply, hrow, p.kappaMat_apply_col p.hb_ne.symm,
    p.quot_eq_zero (d_apply_self C p.b₁), mul_zero, zero_mul, sub_zero]

/-- After the second change of basis, row `b₂` is still zero away from the pivot. -/
private theorem d2_row_b2 (p : Pivot C) {y : C.Basis} (hy : y ≠ p.b₁) : p.d2 p.b₂ y = 0 := by
  rw [p.d2_apply, p.kappaMat_apply_row, zero_mul, sub_zero]
  by_cases hy2 : y = p.b₂
  · rw [hy2, p.d1_mul_one_add_kappaMat_col_b2]
  · rw [p.d1_mul_one_add_kappaMat_of_ne _ hy2, p.d1_row_b2 hy]

/-- After the second change of basis, column `b₁` is zero away from the pivot: `κ` is
removed. -/
private theorem d2_col_b1 (p : Pivot C) {x : C.Basis} (hx : x ≠ p.b₂) : p.d2 x p.b₁ = 0 := by
  rw [p.d2_apply, p.d1_mul_one_add_kappaMat_of_ne _ p.hb_ne.symm,
    p.d1_mul_one_add_kappaMat_of_ne _ p.hb_ne.symm, p.d1_col_b1, p.d1_col_b1,
    p.kappaMat_apply_col hx, p.hpiv, ← p.X_pow_mul_quot x p.b₁]
  linear_combination (-(X ^ p.k * p.quot x p.b₁)) * p.C_inv_mul_C

/-! ### Third change of basis: normalising the pivot -/

/-- The diagonal matrix that multiplies `b₁` by `a`. -/
private def scaleMat (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  Matrix.diagonal fun x => Polynomial.C (if x = p.b₁ then p.a else 1)

/-- The diagonal matrix that multiplies `b₁` by `a⁻¹`. -/
private def scaleMatInv (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  Matrix.diagonal fun x => Polynomial.C (if x = p.b₁ then p.a⁻¹ else 1)

private theorem scaleMatInv_mul_scaleMat (p : Pivot C) : p.scaleMatInv * p.scaleMat = 1 := by
  rw [scaleMatInv, scaleMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Polynomial.C_mul, ← Polynomial.C_1]
  congr 1
  split_ifs
  · exact inv_mul_cancel₀ p.ha
  · exact one_mul 1

private theorem scaleMat_mul_scaleMatInv (p : Pivot C) : p.scaleMat * p.scaleMatInv = 1 := by
  rw [scaleMatInv, scaleMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  rw [← Polynomial.C_mul, ← Polynomial.C_1]
  congr 1
  split_ifs
  · exact mul_inv_cancel₀ p.ha
  · exact one_mul 1

/-! ### The three changes of basis together -/

/-- The composite of the three changes of basis. -/
private def basisChange (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  p.scaleMat * (1 - p.kappaMat) * (1 + p.gammaMat)

/-- The inverse of `basisChange`. -/
private def basisChangeInv (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  (1 - p.gammaMat) * ((1 + p.kappaMat) * p.scaleMatInv)

private theorem basisChange_graded (p : Pivot C) : IsGradedMat C p.basisChange :=
  ((IsGradedMat.diagonal_C C _).mul ((IsGradedMat.one C).sub p.kappaMat_graded)).mul
    ((IsGradedMat.one C).add p.gammaMat_graded)

private theorem basisChangeInv_graded (p : Pivot C) : IsGradedMat C p.basisChangeInv :=
  ((IsGradedMat.one C).sub p.gammaMat_graded).mul
    (((IsGradedMat.one C).add p.kappaMat_graded).mul (IsGradedMat.diagonal_C C _))

private theorem basisChangeInv_mul_basisChange (p : Pivot C) :
    p.basisChangeInv * p.basisChange = 1 :=
  mul_mul_eq_one (one_sub_mul_one_add p.gammaMat_sq)
    (mul_mul_eq_one (one_add_mul_one_sub p.kappaMat_sq) p.scaleMatInv_mul_scaleMat)

private theorem basisChange_mul_basisChangeInv (p : Pivot C) :
    p.basisChange * p.basisChangeInv = 1 :=
  mul_mul_eq_one (mul_mul_eq_one p.scaleMat_mul_scaleMatInv (one_sub_mul_one_add p.kappaMat_sq))
    (one_add_mul_one_sub p.gammaMat_sq)

/-- The complex `C` in the new basis. -/
private def elimComplex (p : Pivot C) : GradedFreePolyComplex K :=
  conjComplex C p.basisChange p.basisChangeInv p.basisChange_graded.hDeg_eq
    p.basisChange_graded.homog p.basisChangeInv_graded.hDeg_eq p.basisChangeInv_graded.homog
    p.basisChangeInv_mul_basisChange

private def elimIso (p : Pivot C) : Iso C p.elimComplex :=
  isoConj C p.basisChange p.basisChangeInv p.basisChange_graded.hDeg_eq
    p.basisChange_graded.homog p.basisChangeInv_graded.hDeg_eq p.basisChangeInv_graded.homog
    p.basisChangeInv_mul_basisChange p.basisChange_mul_basisChangeInv

/-- The differential after all three changes of basis. -/
private def d3 (p : Pivot C) : Matrix C.Basis C.Basis K[X] :=
  p.basisChange * C.d * p.basisChangeInv

private theorem d3_apply (p : Pivot C) (x y : C.Basis) :
    p.d3 x y = Polynomial.C (if x = p.b₁ then p.a else 1) * p.d2 x y *
      Polynomial.C (if y = p.b₁ then p.a⁻¹ else 1) := by
  have h : p.d3 = p.scaleMat * p.d2 * p.scaleMatInv := by
    simp only [d3, basisChange, basisChangeInv, d2, d1, Matrix.mul_assoc]
  rw [h, scaleMat, scaleMatInv, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem d3_eq_zero (p : Pivot C) {x y : C.Basis} (h : p.d2 x y = 0) : p.d3 x y = 0 := by
  rw [p.d3_apply, h, mul_zero, zero_mul]

/-- In the new basis the pivot is `β^k`. -/
private theorem d3_pivot (p : Pivot C) : p.d3 p.b₂ p.b₁ = X ^ p.k := by
  rw [p.d3_apply, p.d2_pivot]
  simp only [p.hb_ne, ↓reduceIte, Polynomial.C_1, one_mul]
  linear_combination (X ^ p.k) * p.C_inv_mul_C

/-! ### Splitting off the summand spanned by `b₁` and `b₂` -/

/-- The complement of the pivot: the basis elements other than `b₁` and `b₂`, with the
differential `ω - a⁻¹ κ' γ` induced by `d3`. -/
private def remComplex (p : Pivot C) : GradedFreePolyComplex K where
  Basis := {x : C.Basis // x ≠ p.b₁ ∧ x ≠ p.b₂}
  hDeg := fun x => C.hDeg x.val
  qDeg := fun x => C.qDeg x.val
  aDeg := fun x => C.aDeg x.val
  d := Matrix.of fun x y => p.d3 x.val y.val
  d_hDeg := fun x y hne => p.elimComplex.d_hDeg x.val y.val hne
  d_homog := fun x y => p.elimComplex.d_homog x.val y.val
  d_sq := by
    refine Matrix.ext fun x y => ?_
    have hsq : ∑ z, p.d3 x.val z * p.d3 z y.val = 0 := by
      rw [← Matrix.mul_apply]
      exact congrFun (congrFun p.elimComplex.d_sq x.val) y.val
    rw [Matrix.mul_apply, Matrix.zero_apply, ← hsq]
    -- The summands of `d3 * d3` indexed by `b₁` and `b₂` vanish.
    calc ∑ z : {z : C.Basis // z ≠ p.b₁ ∧ z ≠ p.b₂}, p.d3 x.val z.val * p.d3 z.val y.val
        = ∑ z ∈ Finset.univ.filter (fun z : C.Basis => z ≠ p.b₁ ∧ z ≠ p.b₂),
            p.d3 x.val z * p.d3 z y.val :=
          (Finset.sum_subtype _ (fun z => by simp) fun z => p.d3 x.val z * p.d3 z y.val).symm
      _ = ∑ z, p.d3 x.val z * p.d3 z y.val := by
          refine Finset.sum_filter_of_ne fun z _ hz => ⟨fun h1 => hz ?_, fun h2 => hz ?_⟩
          · rw [h1, p.d3_eq_zero (p.d2_col_b1 x.property.right), zero_mul]
          · rw [h2, p.d3_eq_zero (p.d2_col_b2 x.val), zero_mul]

private theorem remComplex_totalRank_lt (p : Pivot C) : p.remComplex.totalRank < C.totalRank :=
  Fintype.card_subtype_lt (x := p.b₁) fun h => h.left rfl

/-- The basis of `C` consists of `b₁`, `b₂` and the basis of the complement. -/
private def splitEquiv (p : Pivot C) : Bool ⊕ p.remComplex.Basis ≃ C.Basis where
  toFun u :=
    match u with
    | Sum.inl false => p.b₁
    | Sum.inl true => p.b₂
    | Sum.inr x => x.val
  invFun x :=
    if h1 : x = p.b₁ then Sum.inl false
    else if h2 : x = p.b₂ then Sum.inl true
    else Sum.inr ⟨x, h1, h2⟩
  left_inv u := by
    rcases u with b | ⟨x, hx1, hx2⟩
    · cases b
      · simp
      · simp [p.hb_ne]
    · simp [hx1, hx2]
  right_inv x := by
    by_cases h1 : x = p.b₁
    · subst h1
      simp
    · by_cases h2 : x = p.b₂
      · subst h2
        simp [p.hb_ne]
      · simp [h1, h2]

/-- In the new basis the differential is the direct sum of `β^k`, from `b₁` to `b₂`, and the
differential of the complement. -/
private theorem d3_splitEquiv (p : Pivot C) : ∀ u v : Bool ⊕ p.remComplex.Basis,
    p.elimComplex.d (p.splitEquiv u) (p.splitEquiv v) =
      ((elemStep (C.hDeg p.b₁) (C.qDeg p.b₁) (C.aDeg p.b₁) p.k).directSum p.remComplex).d u v
  | .inl false, .inl false => p.d3_eq_zero (p.d2_row_b1 _)
  | .inl false, .inl true => p.d3_eq_zero (p.d2_row_b1 _)
  | .inl false, .inr _ => p.d3_eq_zero (p.d2_row_b1 _)
  | .inl true, .inl false => p.d3_pivot
  | .inl true, .inl true => p.d3_eq_zero (p.d2_col_b2 _)
  | .inl true, .inr y => p.d3_eq_zero (p.d2_row_b2 y.property.left)
  | .inr x, .inl false => p.d3_eq_zero (p.d2_col_b1 x.property.right)
  | .inr _, .inl true => p.d3_eq_zero (p.d2_col_b2 _)
  | .inr _, .inr _ => rfl

/-- In the new basis, `C` is the direct sum of `0 → K[β] --(β^k)--> K[β] → 0` and the
complement of the pivot. -/
private def splitIso (p : Pivot C) :
    Iso p.elimComplex
      ((elemStep (C.hDeg p.b₁) (C.qDeg p.b₁) (C.aDeg p.b₁) p.k).directSum p.remComplex) :=
  (isoOfBasisEquiv (C₂ := p.elimComplex)
    (C₁ := (elemStep (C.hDeg p.b₁) (C.qDeg p.b₁) (C.aDeg p.b₁) p.k).directSum p.remComplex)
    p.splitEquiv
    (fun u => match u with
      | Sum.inl false => rfl
      | Sum.inl true => p.h_hDeg
      | Sum.inr _ => rfl)
    (fun u => match u with
      | Sum.inl false => rfl
      | Sum.inl true => p.h_qDeg.symm
      | Sum.inr _ => rfl)
    (fun u => match u with
      | Sum.inl false => rfl
      | Sum.inl true => eq_sub_of_add_eq p.h_aDeg.symm
      | Sum.inr _ => rfl)
    p.d3_splitEquiv).symm

end Pivot

/-- One step of Gaussian elimination: a complex with nonzero differential is the direct sum of a
shifted copy of `0 → K[β] --(β^k)--> K[β] → 0` and a complex of smaller rank. -/
private theorem exists_iso_elemStep_directSum (C : GradedFreePolyComplex K) (hd : C.d ≠ 0) :
    ∃ (s q a : ℤ) (k : ℕ) (C' : GradedFreePolyComplex K),
      C'.totalRank < C.totalRank ∧ Nonempty (Iso C ((elemStep s q a k).directSum C')) := by
  obtain ⟨p⟩ := exists_pivot C hd
  exact ⟨C.hDeg p.b₁, C.qDeg p.b₁, C.aDeg p.b₁, p.k, p.remComplex, p.remComplex_totalRank_lt,
    ⟨p.elimIso.trans p.splitIso⟩⟩

/-- A nonzero complex has an elementary direct summand whose complement has smaller rank. -/
private theorem exists_iso_elemSummand_directSum (C : GradedFreePolyComplex K)
    [Nonempty C.Basis] :
    ∃ (e : ElemSummand) (C' : GradedFreePolyComplex K),
      C'.totalRank < C.totalRank ∧ Nonempty (Iso C (e.toComplex.directSum C')) := by
  by_cases hd : C.d = 0
  · obtain ⟨b₀⟩ := ‹Nonempty C.Basis›
    obtain ⟨C', hlt, hiso⟩ := exists_iso_elemZero_directSum C hd b₀
    exact ⟨.zero (C.hDeg b₀) (C.qDeg b₀) (C.aDeg b₀), C', hlt, hiso⟩
  · obtain ⟨s, q, a, k, C', hlt, hiso⟩ := exists_iso_elemStep_directSum C hd
    exact ⟨.step s q a k, C', hlt, hiso⟩

/-! ### Lemma 1.2 -/

/-- **Lemma 1.2**: a complex of free graded `K[β]`-modules is isomorphic to a direct sum of
shifted copies of `0 → K[β] → 0` and `0 → K[β] --(β^k)--> K[β] → 0` for `k ≥ 0`.

The list `L` records the summands with their shifts in all three gradings, and
`normalFormComplex L` is their direct sum. As in the paper, `K` is a field and the complex has
finite rank. -/
theorem exists_iso_normalForm (C : GradedFreePolyComplex K) :
    ∃ L : List ElemSummand, Nonempty (Iso C (normalFormComplex L)) := by
  -- Induction on the rank of `C`.
  suffices h : ∀ n : ℕ, ∀ C : GradedFreePolyComplex K, C.totalRank = n →
      ∃ L : List ElemSummand, Nonempty (Iso C (normalFormComplex L)) from
    h C.totalRank C rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hrank
    rcases isEmpty_or_nonempty C.Basis with hempty | hnonempty
    · exact ⟨[], ⟨isoNormalFormNil C⟩⟩
    · -- Split off one elementary summand `e` and apply the induction hypothesis to the rest.
      obtain ⟨e, C', hlt, ⟨eSplit⟩⟩ := exists_iso_elemSummand_directSum C
      obtain ⟨L', ⟨eRem⟩⟩ := ih C'.totalRank (hrank ▸ hlt) C' rfl
      exact ⟨e :: L', ⟨(eSplit.trans ((Iso.refl _).directSum eRem)).trans
        (normalFormComplexConsIso e L').symm⟩⟩

/-! ### Corollary 1.3 -/

/-- The list of summands of a normal form with every copy of `0 → K[β] --(β^0)--> K[β] → 0`
removed. -/
def reduceNormalFormList (L : List ElemSummand) : List ElemSummand :=
  L.filter fun e => match e with
    | .step _ _ _ 0 => false
    | _ => true

/-- After the summands with `k = 0` are removed, the normal form is reduced. -/
theorem isReducedNormalForm_reduceNormalFormList (L : List ElemSummand) :
    IsReducedNormalForm (reduceNormalFormList L) := by
  intro e he
  simp only [reduceNormalFormList, List.mem_filter] at he
  cases e with
  | zero _ _ _ => trivial
  | step s q a k =>
    cases k with
    | zero => simp at he
    | succ k' => exact Nat.succ_pos k'

/-- A normal form is homotopy equivalent to the normal form with the summands `k = 0` removed,
because each such summand is contractible. -/
def normalFormReduceHomotopyEquiv (L : List ElemSummand) :
    HomotopyEquiv (normalFormComplex (K := K) L)
      (normalFormComplex (K := K) (reduceNormalFormList L)) :=
  match L with
  | [] => HomotopyEquiv.refl _
  | .zero s q a :: L' =>
    have hEq : reduceNormalFormList (.zero s q a :: L') =
        .zero s q a :: reduceNormalFormList L' := rfl
    hEq ▸ (((normalFormComplexConsIso (.zero s q a) L').toHomotopyEquiv.trans
      ((HomotopyEquiv.refl _).directSum (normalFormReduceHomotopyEquiv L'))).trans
      (normalFormComplexConsIso (.zero s q a) (reduceNormalFormList L')).symm.toHomotopyEquiv)
  | .step s q a 0 :: L' =>
    have hEq : reduceNormalFormList (.step s q a 0 :: L') = reduceNormalFormList L' := rfl
    hEq ▸ (((normalFormComplexConsIso (.step s q a 0) L').toHomotopyEquiv.trans
      ((elemStepZeroContractible s q a).directSum (normalFormReduceHomotopyEquiv L'))).trans
      (zeroDirectSumIso (normalFormComplex (K := K) (reduceNormalFormList L'))).toHomotopyEquiv)
  | .step s q a (k + 1) :: L' =>
    have hEq : reduceNormalFormList (.step s q a (k + 1) :: L') =
        .step s q a (k + 1) :: reduceNormalFormList L' := rfl
    hEq ▸ (((normalFormComplexConsIso (.step s q a (k + 1)) L').toHomotopyEquiv.trans
      ((HomotopyEquiv.refl _).directSum (normalFormReduceHomotopyEquiv L'))).trans
      (normalFormComplexConsIso (.step s q a (k + 1))
        (reduceNormalFormList L')).symm.toHomotopyEquiv)

/-- **Corollary 1.3**: a complex of free graded `K[β]`-modules is homotopy equivalent to a direct
sum of shifted copies of `0 → K[β] → 0` and `0 → K[β] --(β^k)--> K[β] → 0` for `k > 0`.

The summands with `k = 0` in Lemma 1.2 are contractible, because `β^0` is invertible, and are
discarded; `IsReducedNormalForm L` says that none is left. -/
theorem exists_homotopyEquiv_reducedNormalForm (C : GradedFreePolyComplex K) :
    ∃ L : List ElemSummand, IsReducedNormalForm L ∧
      Nonempty (HomotopyEquiv C (normalFormComplex L)) := by
  obtain ⟨L, ⟨eIso⟩⟩ := exists_iso_normalForm C
  exact ⟨reduceNormalFormList L, isReducedNormalForm_reduceNormalFormList L,
    ⟨eIso.toHomotopyEquiv.trans (normalFormReduceHomotopyEquiv L)⟩⟩

end Lemma12

end Papers.arxiv_1505_04484.GradedFreePolyComplex
