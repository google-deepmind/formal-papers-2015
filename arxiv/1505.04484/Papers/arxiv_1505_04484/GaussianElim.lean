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

public import Papers.arxiv_1505_04484.AnnularComplex
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gaussian elimination for triply graded complexes of free `K[β]`-modules

This module provides the two algebraic tools with which the later modules simplify the deformed
annular Khovanov complex of a braid closure, in order to prove that its homotopy type is
invariant under the braid moves (the invariance statement of Lemma 1.1 of Hunt, Keese, Licata
and Morrison, *Computing annular Khovanov homology*, `arXiv:1505.04484v1`).

## Main definitions

* `GradedFreePolyComplex.isoOfSignedBasisEquiv`: a bijection of bases that preserves the three
  gradings and intertwines the differentials up to signs `σ b = ±1` gives an isomorphism of
  complexes.
* `GradedFreePolyComplex.elimBlockMat`: the blocks of the differential with respect to a
  partition `e : C.Basis ≃ (A ⊕ B) ⊕ R` of the basis into three parts.
* `GradedFreePolyComplex.gaussianElimComplex`: the complex on the part `R` with differential
  `d_RR - d_RA Ψ d_BR`, where `Ψ` is a two-sided inverse of the block `d_BA`.
* `GradedFreePolyComplex.gaussianElimHomotopyEquiv`: Gaussian elimination. The complex `C` is
  homotopy equivalent to `gaussianElimComplex`.

## Gaussian elimination

This is Bar-Natan's Gaussian elimination lemma (Lemma 4.2 of *Fast Khovanov homology
computations*), which the paper cites in the proof of Lemma 1.2. Here it is needed in a second
place: the later modules use it to prove invariance under the braid moves.
Write the differential in block form with respect to the three parts `A`, `B`, `R`, with `d_XY`
the block with rows in `X` and columns in `Y`, and suppose that `d_BA` is invertible with inverse
`Ψ`. Then `C` retracts onto `R` by the maps

* `F : C → R`, equal to `0` on `A`, to `-d_RA Ψ` on `B` and to the identity on `R`;
* `G : R → C`, with components `-Ψ d_BR` in `A`, `0` in `B` and the identity in `R`;
* the homotopy `H : C → C`, whose only nonzero block is `-Ψ` from `B` to `A`.

They satisfy `F G = 1` and `G F - 1 = d H + H d`. The proofs compare the blocks of the two sides,
using the blocks of the equation `d * d = 0` and the identity
`d_AA Ψ + Ψ d_BB + Ψ d_BR d_RA Ψ = 0`, which follows from the block `(B, A)`. The differential of
the reduced complex squares to zero because it equals `F d G`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

/-! ### Isomorphisms from signed bijections of bases -/

namespace GradedFreePolyComplex

section SignedBasisEquiv

variable {K : Type} [CommRing K]

/-- An integer sign `s` with `s * s = 1` squares to `1` in `K[β]`. -/
private theorem intCast_mul_self {s : ℤ} (hs : s * s = 1) :
    ((s : ℤ) : K[X]) * ((s : ℤ) : K[X]) = 1 := by
  rw [← Int.cast_mul, hs, Int.cast_one]

/-- The chain map of `isoOfSignedBasisEquiv`. It sends a basis element `b` to `σ b` times
`e b`. -/
private def signedBasisHom {C₁ C₂ : GradedFreePolyComplex K}
    (e : C₁.Basis ≃ C₂.Basis) (σ : C₁.Basis → ℤ) (hσ : ∀ b, σ b * σ b = 1)
    (hh : ∀ b, C₂.hDeg (e b) = C₁.hDeg b)
    (hq : ∀ b, C₂.qDeg (e b) = C₁.qDeg b)
    (ha : ∀ b, C₂.aDeg (e b) = C₁.aDeg b)
    (hd : ∀ b₂ b₁, C₂.d (e b₂) (e b₁) = ((σ b₂ * σ b₁ : ℤ) : K[X]) * C₁.d b₂ b₁) :
    Hom C₁ C₂ where
  mat := Matrix.of fun b₂ b₁ => if b₂ = e b₁ then ((σ b₁ : ℤ) : K[X]) else 0
  hDeg_eq := fun b₂ b₁ hne => by
    dsimp only [Matrix.of_apply] at hne
    split_ifs at hne with h
    · rw [h, hh]
    · exact absurd rfl hne
  homog := fun b₂ b₁ => by
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · rw [h, hq, ha]
      simpa using isHomogEntry_C_mul_X_pow (K := K) (σ b₁ : K) 0 rfl (by ring)
    · exact isHomogEntry_zero _ _ _ _
  comm := by
    -- The entry `(e b₂, b₁)` of both sides: `d₂ (e b₂) (e b₁) * σ b₁ = σ b₂ * d₁ b₂ b₁`.
    apply Matrix.ext
    intro b₂ b₁
    obtain ⟨b₂, rfl⟩ := e.surjective b₂
    simp only [Matrix.mul_apply, Matrix.of_apply, e.apply_eq_iff_eq, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hd, Int.cast_mul]
    linear_combination (((σ b₂ : ℤ) : K[X]) * C₁.d b₂ b₁) * intCast_mul_self (K := K) (hσ b₁)

/-- The inverse chain map of `isoOfSignedBasisEquiv`. It sends `e b` to `σ b` times `b`. -/
private def signedBasisInv {C₁ C₂ : GradedFreePolyComplex K}
    (e : C₁.Basis ≃ C₂.Basis) (σ : C₁.Basis → ℤ) (hσ : ∀ b, σ b * σ b = 1)
    (hh : ∀ b, C₂.hDeg (e b) = C₁.hDeg b)
    (hq : ∀ b, C₂.qDeg (e b) = C₁.qDeg b)
    (ha : ∀ b, C₂.aDeg (e b) = C₁.aDeg b)
    (hd : ∀ b₂ b₁, C₂.d (e b₂) (e b₁) = ((σ b₂ * σ b₁ : ℤ) : K[X]) * C₁.d b₂ b₁) :
    Hom C₂ C₁ where
  mat := Matrix.of fun b₁ b₂ => if b₂ = e b₁ then ((σ b₁ : ℤ) : K[X]) else 0
  hDeg_eq := fun b₁ b₂ hne => by
    dsimp only [Matrix.of_apply] at hne
    split_ifs at hne with h
    · rw [h, hh]
    · exact absurd rfl hne
  homog := fun b₁ b₂ => by
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · rw [h, hq, ha]
      simpa using isHomogEntry_C_mul_X_pow (K := K) (σ b₁ : K) 0 rfl (by ring)
    · exact isHomogEntry_zero _ _ _ _
  comm := by
    -- The entry `(b₁, e b₂)` of both sides: `d₁ b₁ b₂ * σ b₂ = σ b₁ * d₂ (e b₁) (e b₂)`.
    apply Matrix.ext
    intro b₁ b₂
    obtain ⟨b₂, rfl⟩ := e.surjective b₂
    simp only [Matrix.mul_apply, Matrix.of_apply, e.apply_eq_iff_eq, mul_ite, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hd, Int.cast_mul]
    linear_combination
      (-(((σ b₂ : ℤ) : K[X]) * C₁.d b₁ b₂)) * intCast_mul_self (K := K) (hσ b₁)

/-- A grading-preserving basis bijection `e : C₁.Basis ≃ C₂.Basis` with `±1` diagonal signs
`σ : C₁.Basis → ℤ` (`σ b * σ b = 1`) intertwining the differentials induces a triply graded
isomorphism `Iso C₁ C₂`. -/
def isoOfSignedBasisEquiv {C₁ C₂ : GradedFreePolyComplex K}
    (e : C₁.Basis ≃ C₂.Basis) (σ : C₁.Basis → ℤ) (hσ : ∀ b, σ b * σ b = 1)
    (hh : ∀ b, C₂.hDeg (e b) = C₁.hDeg b)
    (hq : ∀ b, C₂.qDeg (e b) = C₁.qDeg b)
    (ha : ∀ b, C₂.aDeg (e b) = C₁.aDeg b)
    (hd : ∀ b₂ b₁, C₂.d (e b₂) (e b₁) = ((σ b₂ * σ b₁ : ℤ) : K[X]) * C₁.d b₂ b₁) :
    Iso C₁ C₂ where
  hom := signedBasisHom e σ hσ hh hq ha hd
  inv := signedBasisInv e σ hσ hh hq ha hd
  inv_comp_hom := by
    -- The entry `(b₁, b₁')` of the composite is `σ b₁ * σ b₁'` if `b₁ = b₁'` and `0` otherwise.
    apply Hom.ext
    apply Matrix.ext
    intro b₁ b₁'
    rw [Hom.comp_mat, Matrix.mul_apply, Hom.id_mat]
    dsimp only [signedBasisHom, signedBasisInv, Matrix.of_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      e.apply_eq_iff_eq, Matrix.one_apply]
    split_ifs with hEq
    · subst hEq
      exact intCast_mul_self (hσ b₁)
    · exact mul_zero _
  hom_comp_inv := by
    -- The same computation at the entry `(e b₂, e b₂')`.
    apply Hom.ext
    apply Matrix.ext
    intro b₂ b₂'
    obtain ⟨b₂, rfl⟩ := e.surjective b₂
    obtain ⟨b₂', rfl⟩ := e.surjective b₂'
    rw [Hom.comp_mat, Matrix.mul_apply, Hom.id_mat]
    dsimp only [signedBasisHom, signedBasisInv, Matrix.of_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      e.apply_eq_iff_eq, Matrix.one_apply]
    split_ifs with hEq hEq' hEq'
    · subst hEq
      exact intCast_mul_self (hσ b₂')
    · exact (hEq' hEq.symm).elim
    · exact (hEq hEq'.symm).elim
    · exact mul_zero _

end SignedBasisEquiv

/-! ### Bar-Natan Gaussian elimination -/

section GaussianElim

variable {K : Type} [CommRing K]
variable (C : GradedFreePolyComplex K) {A B R : Type}

/-- A block of the differential of `C` with respect to a partition `e : C.Basis ≃ (A ⊕ B) ⊕ R`
of the basis: the rows are indexed through `iX` and the columns through `iY`, which are usually
among the inclusions `elimInA`, `elimInB`, `elimInR` of the three parts. -/
@[expose] def elimBlockMat (e : C.Basis ≃ (A ⊕ B) ⊕ R) {X Y : Type}
    (iX : X → (A ⊕ B) ⊕ R) (iY : Y → (A ⊕ B) ⊕ R) : Matrix X Y K[X] :=
  Matrix.of fun x y => C.d (e.symm (iX x)) (e.symm (iY y))

/-- The inclusion of the part `A` into `(A ⊕ B) ⊕ R`. -/
@[expose] def elimInA : A → (A ⊕ B) ⊕ R := fun a => Sum.inl (Sum.inl a)

/-- The inclusion of the part `B` into `(A ⊕ B) ⊕ R`. -/
@[expose] def elimInB : B → (A ⊕ B) ⊕ R := fun b => Sum.inl (Sum.inr b)

/-- The inclusion of the part `R` into `(A ⊕ B) ⊕ R`. -/
@[expose] def elimInR : R → (A ⊕ B) ⊕ R := fun r => Sum.inr r

/-! ### Blocks of matrices along a partition of the basis

A partition `e : C.Basis ≃ (A ⊕ B) ⊕ R` cuts a matrix with rows or columns indexed by `C.Basis`
into blocks. Two such matrices are equal when their blocks agree (`ext_rowBlock`,
`ext_colBlock`), and a product over `C.Basis` is the sum of the three products of blocks
(`mul_eq_sum_blocks`). -/

section Blocks

variable (e : C.Basis ≃ (A ⊕ B) ⊕ R)

/-- The rows of `M` that belong to one part of the partition `e`, indexed through `iX`. -/
private def rowBlock {X Y : Type} (iX : X → (A ⊕ B) ⊕ R) (M : Matrix C.Basis Y K[X]) :
    Matrix X Y K[X] :=
  Matrix.of fun x y => M (e.symm (iX x)) y

/-- The columns of `M` that belong to one part of the partition `e`, indexed through `iY`. -/
private def colBlock {X Y : Type} (iY : Y → (A ⊕ B) ⊕ R) (M : Matrix X C.Basis K[X]) :
    Matrix X Y K[X] :=
  Matrix.of fun x y => M x (e.symm (iY y))

/-- Every basis element lies in one of the three parts `A`, `B`, `R`. -/
private theorem basis_cases (c : C.Basis) :
    (∃ a, c = e.symm (elimInA a)) ∨ (∃ b, c = e.symm (elimInB b)) ∨
      ∃ r, c = e.symm (elimInR r) := by
  obtain ⟨x, rfl⟩ := e.symm.surjective c
  rcases x with (a | b) | r
  exacts [Or.inl ⟨a, rfl⟩, Or.inr (Or.inl ⟨b, rfl⟩), Or.inr (Or.inr ⟨r, rfl⟩)]

/-- Two matrices are equal if their three row blocks agree. -/
private theorem ext_rowBlock {Y : Type} {M N : Matrix C.Basis Y K[X]}
    (hA : C.rowBlock e elimInA M = C.rowBlock e elimInA N)
    (hB : C.rowBlock e elimInB M = C.rowBlock e elimInB N)
    (hR : C.rowBlock e elimInR M = C.rowBlock e elimInR N) : M = N := by
  refine Matrix.ext fun c y => ?_
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨r, rfl⟩ := C.basis_cases e c
  exacts [congrFun (congrFun hA a) y, congrFun (congrFun hB b) y, congrFun (congrFun hR r) y]

/-- Two matrices are equal if their three column blocks agree. -/
private theorem ext_colBlock {X : Type} {M N : Matrix X C.Basis K[X]}
    (hA : C.colBlock e elimInA M = C.colBlock e elimInA N)
    (hB : C.colBlock e elimInB M = C.colBlock e elimInB N)
    (hR : C.colBlock e elimInR M = C.colBlock e elimInR N) : M = N := by
  refine Matrix.ext fun x c => ?_
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨r, rfl⟩ := C.basis_cases e c
  exacts [congrFun (congrFun hA x) a, congrFun (congrFun hB x) b, congrFun (congrFun hR x) r]

private theorem rowBlock_zero {X Y : Type} (iX : X → (A ⊕ B) ⊕ R) :
    C.rowBlock e iX (0 : Matrix C.Basis Y K[X]) = 0 := rfl

private theorem rowBlock_neg {X Y : Type} (iX : X → (A ⊕ B) ⊕ R) (M : Matrix C.Basis Y K[X]) :
    C.rowBlock e iX (-M) = -C.rowBlock e iX M := rfl

private theorem rowBlock_add {X Y : Type} (iX : X → (A ⊕ B) ⊕ R)
    (M N : Matrix C.Basis Y K[X]) :
    C.rowBlock e iX (M + N) = C.rowBlock e iX M + C.rowBlock e iX N := rfl

private theorem rowBlock_sub {X Y : Type} (iX : X → (A ⊕ B) ⊕ R)
    (M N : Matrix C.Basis Y K[X]) :
    C.rowBlock e iX (M - N) = C.rowBlock e iX M - C.rowBlock e iX N := rfl

private theorem rowBlock_mul {X Y Z : Type} [Fintype Y] (iX : X → (A ⊕ B) ⊕ R)
    (M : Matrix C.Basis Y K[X]) (N : Matrix Y Z K[X]) :
    C.rowBlock e iX (M * N) = C.rowBlock e iX M * N := rfl

private theorem colBlock_zero {X Y : Type} (iY : Y → (A ⊕ B) ⊕ R) :
    C.colBlock e iY (0 : Matrix X C.Basis K[X]) = 0 := rfl

private theorem colBlock_neg {X Y : Type} (iY : Y → (A ⊕ B) ⊕ R) (M : Matrix X C.Basis K[X]) :
    C.colBlock e iY (-M) = -C.colBlock e iY M := rfl

private theorem colBlock_add {X Y : Type} (iY : Y → (A ⊕ B) ⊕ R)
    (M N : Matrix X C.Basis K[X]) :
    C.colBlock e iY (M + N) = C.colBlock e iY M + C.colBlock e iY N := rfl

private theorem colBlock_sub {X Y : Type} (iY : Y → (A ⊕ B) ⊕ R)
    (M N : Matrix X C.Basis K[X]) :
    C.colBlock e iY (M - N) = C.colBlock e iY M - C.colBlock e iY N := rfl

private theorem colBlock_mul {X Y Z : Type} [Fintype Y] (iZ : Z → (A ⊕ B) ⊕ R)
    (M : Matrix X Y K[X]) (N : Matrix Y C.Basis K[X]) :
    C.colBlock e iZ (M * N) = M * C.colBlock e iZ N := rfl

/-- Taking a row block and a column block commute. The lemmas below are stated with the row
block outermost. -/
private theorem colBlock_rowBlock {X Y : Type} (iX : X → (A ⊕ B) ⊕ R) (iY : Y → (A ⊕ B) ⊕ R)
    (M : Matrix C.Basis C.Basis K[X]) :
    C.colBlock e iY (C.rowBlock e iX M) = C.rowBlock e iX (C.colBlock e iY M) := rfl

/-- The blocks of the differential are the matrices `elimBlockMat`. -/
private theorem rowBlock_colBlock_d {X Y : Type} (iX : X → (A ⊕ B) ⊕ R)
    (iY : Y → (A ⊕ B) ⊕ R) :
    C.rowBlock e iX (C.colBlock e iY C.d) = C.elimBlockMat e iX iY := rfl

/-- A diagonal block of the identity matrix is an identity matrix. -/
private theorem rowBlock_colBlock_one_of_injective {X : Type} [DecidableEq X]
    {i : X → (A ⊕ B) ⊕ R} (hi : Function.Injective i) :
    C.rowBlock e i (C.colBlock e i (1 : Matrix C.Basis C.Basis K[X])) = 1 := by
  refine Matrix.ext fun x y => ?_
  simp [rowBlock, colBlock, Matrix.one_apply, hi.eq_iff]

/-- An off-diagonal block of the identity matrix vanishes. -/
private theorem rowBlock_colBlock_one_of_ne {X Y : Type} {iX : X → (A ⊕ B) ⊕ R}
    {iY : Y → (A ⊕ B) ⊕ R} (h : ∀ x y, iX x ≠ iY y) :
    C.rowBlock e iX (C.colBlock e iY (1 : Matrix C.Basis C.Basis K[X])) = 0 := by
  refine Matrix.ext fun x y => ?_
  simp [rowBlock, colBlock, Matrix.one_apply, h]

end Blocks

private theorem elimInA_injective : Function.Injective (elimInA : A → (A ⊕ B) ⊕ R) :=
  Sum.inl_injective.comp Sum.inl_injective

private theorem elimInB_injective : Function.Injective (elimInB : B → (A ⊕ B) ⊕ R) :=
  Sum.inl_injective.comp Sum.inr_injective

private theorem elimInR_injective : Function.Injective (elimInR : R → (A ⊕ B) ⊕ R) :=
  Sum.inr_injective

private theorem elimInA_ne_elimInB (a : A) (b : B) : (elimInA a : (A ⊕ B) ⊕ R) ≠ elimInB b := by
  simp [elimInA, elimInB]

private theorem elimInA_ne_elimInR (a : A) (r : R) : (elimInA a : (A ⊕ B) ⊕ R) ≠ elimInR r := by
  simp [elimInA, elimInR]

private theorem elimInB_ne_elimInR (b : B) (r : R) : (elimInB b : (A ⊕ B) ⊕ R) ≠ elimInR r := by
  simp [elimInB, elimInR]

/-! ### The homotopy `H` -/

section HMat

variable (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])

/-- The matrix of the homotopy `H`: its only nonzero block is `-Ψ`, from `B` to `A`. -/
private def gaussianElimHMat (e : C.Basis ≃ (A ⊕ B) ⊕ R)
    (Ψ : Matrix A B K[X]) : Matrix C.Basis C.Basis K[X] :=
  Matrix.of fun c₂ c₁ =>
    match e c₂, e c₁ with
    | .inl (.inl a), .inl (.inr b) => -Ψ a b
    | _, _ => 0

private theorem gaussianElimHMat_inA_inB (a : A) (b : B) :
    C.gaussianElimHMat e Ψ (e.symm (elimInA a)) (e.symm (elimInB b)) = -Ψ a b := by
  simp [gaussianElimHMat, elimInA, elimInB]

/-- An entry of `H` vanishes unless its row lies in `A` and its column in `B`. -/
private theorem gaussianElimHMat_cases (c₂ c₁ : C.Basis) :
    C.gaussianElimHMat e Ψ c₂ c₁ = 0 ∨
      ∃ a b, c₂ = e.symm (elimInA a) ∧ c₁ = e.symm (elimInB b) := by
  obtain ⟨x, rfl⟩ := e.symm.surjective c₂
  obtain ⟨y, rfl⟩ := e.symm.surjective c₁
  rcases x with (a | b) | r <;> rcases y with (a' | b' ) | r' <;>
    first
    | exact Or.inr ⟨_, _, rfl, rfl⟩
    | exact Or.inl (by simp [gaussianElimHMat])

private theorem colBlock_inA_gaussianElimHMat :
    C.colBlock e (elimInA : A → (A ⊕ B) ⊕ R) (C.gaussianElimHMat e Ψ) = 0 := by
  refine Matrix.ext fun c a => ?_
  obtain h | ⟨a', b, -, h⟩ := C.gaussianElimHMat_cases e Ψ c (e.symm (elimInA a))
  · exact h
  · simp [elimInA, elimInB] at h

private theorem colBlock_inR_gaussianElimHMat :
    C.colBlock e (elimInR : R → (A ⊕ B) ⊕ R) (C.gaussianElimHMat e Ψ) = 0 := by
  refine Matrix.ext fun c r => ?_
  obtain h | ⟨a', b, -, h⟩ := C.gaussianElimHMat_cases e Ψ c (e.symm (elimInR r))
  · exact h
  · simp [elimInR, elimInB] at h

private theorem rowBlock_inA_colBlock_inB_gaussianElimHMat :
    C.rowBlock e elimInA (C.colBlock e elimInB (C.gaussianElimHMat e Ψ)) = -Ψ :=
  Matrix.ext fun a b => C.gaussianElimHMat_inA_inB e Ψ a b

private theorem rowBlock_inB_colBlock_gaussianElimHMat {Y : Type} (iY : Y → (A ⊕ B) ⊕ R) :
    C.rowBlock e (elimInB : B → (A ⊕ B) ⊕ R) (C.colBlock e iY (C.gaussianElimHMat e Ψ)) = 0 := by
  refine Matrix.ext fun b y => ?_
  obtain h | ⟨a, b', h, -⟩ :=
    C.gaussianElimHMat_cases e Ψ (e.symm (elimInB b)) (e.symm (iY y))
  · exact h
  · simp [elimInA, elimInB] at h

private theorem rowBlock_inR_colBlock_gaussianElimHMat {Y : Type} (iY : Y → (A ⊕ B) ⊕ R) :
    C.rowBlock e (elimInR : R → (A ⊕ B) ⊕ R) (C.colBlock e iY (C.gaussianElimHMat e Ψ)) = 0 := by
  refine Matrix.ext fun r y => ?_
  obtain h | ⟨a, b', h, -⟩ :=
    C.gaussianElimHMat_cases e Ψ (e.symm (elimInR r)) (e.symm (iY y))
  · exact h
  · simp [elimInA, elimInR] at h

end HMat

/-! ### The chain maps `F` and `G` -/

section FMat

variable [Fintype A]

/-- The matrix of the projection `F` onto the reduced complex: `0` on `A`, `-d_RA Ψ` on `B` and
the identity on `R`. -/
private def gaussianElimFMat [DecidableEq R] (e : C.Basis ≃ (A ⊕ B) ⊕ R)
    (Ψ : Matrix A B K[X]) : Matrix R C.Basis K[X] :=
  Matrix.of fun r c =>
    match e c with
    | .inl (.inl _) => 0
    | .inl (.inr b) => -(C.elimBlockMat e elimInR elimInA * Ψ) r b
    | .inr r' => if r = r' then 1 else 0

variable [DecidableEq R] (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])

private theorem gaussianElimFMat_inA (r : R) (a : A) :
    C.gaussianElimFMat e Ψ r (e.symm (elimInA a)) = 0 := by
  simp [gaussianElimFMat, elimInA]

private theorem gaussianElimFMat_inB (r : R) (b : B) :
    C.gaussianElimFMat e Ψ r (e.symm (elimInB b)) =
      -(C.elimBlockMat e elimInR elimInA * Ψ) r b := by
  simp [gaussianElimFMat, elimInB]

private theorem gaussianElimFMat_inR (r r' : R) :
    C.gaussianElimFMat e Ψ r (e.symm (elimInR r')) = (1 : Matrix R R K[X]) r r' := by
  simp [gaussianElimFMat, elimInR, Matrix.one_apply]

private theorem colBlock_inA_gaussianElimFMat :
    C.colBlock e elimInA (C.gaussianElimFMat e Ψ) = 0 :=
  Matrix.ext fun r a => C.gaussianElimFMat_inA e Ψ r a

private theorem colBlock_inB_gaussianElimFMat :
    C.colBlock e elimInB (C.gaussianElimFMat e Ψ) = -(C.elimBlockMat e elimInR elimInA * Ψ) :=
  Matrix.ext fun r b => C.gaussianElimFMat_inB e Ψ r b

private theorem colBlock_inR_gaussianElimFMat :
    C.colBlock e elimInR (C.gaussianElimFMat e Ψ) = 1 :=
  Matrix.ext fun r r' => C.gaussianElimFMat_inR e Ψ r r'

end FMat

section GMat

variable [Fintype B]

/-- The matrix of the inclusion `G` of the reduced complex: its components are `-Ψ d_BR` in `A`,
`0` in `B` and the identity in `R`. -/
private def gaussianElimGMat [DecidableEq R] (e : C.Basis ≃ (A ⊕ B) ⊕ R)
    (Ψ : Matrix A B K[X]) : Matrix C.Basis R K[X] :=
  Matrix.of fun c r =>
    match e c with
    | .inl (.inl a) => -(Ψ * C.elimBlockMat e elimInB elimInR) a r
    | .inl (.inr _) => 0
    | .inr r' => if r' = r then 1 else 0

variable [DecidableEq R] (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])

private theorem gaussianElimGMat_inA (a : A) (r : R) :
    C.gaussianElimGMat e Ψ (e.symm (elimInA a)) r =
      -(Ψ * C.elimBlockMat e elimInB elimInR) a r := by
  simp [gaussianElimGMat, elimInA]

private theorem gaussianElimGMat_inB (b : B) (r : R) :
    C.gaussianElimGMat e Ψ (e.symm (elimInB b)) r = 0 := by
  simp [gaussianElimGMat, elimInB]

private theorem gaussianElimGMat_inR (r' r : R) :
    C.gaussianElimGMat e Ψ (e.symm (elimInR r')) r = (1 : Matrix R R K[X]) r' r := by
  simp [gaussianElimGMat, elimInR, Matrix.one_apply]

private theorem rowBlock_inA_gaussianElimGMat :
    C.rowBlock e elimInA (C.gaussianElimGMat e Ψ) = -(Ψ * C.elimBlockMat e elimInB elimInR) :=
  Matrix.ext fun a r => C.gaussianElimGMat_inA e Ψ a r

private theorem rowBlock_inB_gaussianElimGMat :
    C.rowBlock e elimInB (C.gaussianElimGMat e Ψ) = 0 :=
  Matrix.ext fun b r => C.gaussianElimGMat_inB e Ψ b r

private theorem rowBlock_inR_gaussianElimGMat :
    C.rowBlock e elimInR (C.gaussianElimGMat e Ψ) = 1 :=
  Matrix.ext fun r' r => C.gaussianElimGMat_inR e Ψ r' r

end GMat

/-! ### Block identities

The identities between the blocks of `d`, `Ψ`, `F`, `G` and `H` behind Gaussian elimination. -/

section BlockIdentities

variable [Fintype A] [Fintype B] [Fintype R]
variable (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])

/-- A product over `C.Basis` is the sum of the products of the blocks of the two factors. -/
private theorem mul_eq_sum_blocks {X Y : Type} (M : Matrix X C.Basis K[X])
    (N : Matrix C.Basis Y K[X]) :
    M * N = C.colBlock e elimInA M * C.rowBlock e elimInA N +
      C.colBlock e elimInB M * C.rowBlock e elimInB N +
      C.colBlock e elimInR M * C.rowBlock e elimInR N := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply, Fintype.sum_equiv e
    (fun j => M x j * N j y) (fun z => M x (e.symm z) * N (e.symm z) y) (fun b => by simp),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

/-- The block `(X, Z)` of the equation `d * d = 0`. -/
private theorem block_sq_eq_zero {X Z : Type}
    (iX : X → (A ⊕ B) ⊕ R) (iZ : Z → (A ⊕ B) ⊕ R) :
    C.elimBlockMat e iX elimInA * C.elimBlockMat e elimInA iZ +
      C.elimBlockMat e iX elimInB * C.elimBlockMat e elimInB iZ +
      C.elimBlockMat e iX elimInR * C.elimBlockMat e elimInR iZ = 0 := by
  have h0 : C.rowBlock e iX C.d * C.colBlock e iZ C.d = 0 :=
    Matrix.ext fun x z => congrFun (congrFun C.d_sq (e.symm (iX x))) (e.symm (iZ z))
  exact (C.mul_eq_sum_blocks e (C.rowBlock e iX C.d) (C.colBlock e iZ C.d)).symm.trans h0

/-- Rewrites an equation between matrices into an equation between their blocks along `e`, and
evaluates the blocks of `d`, `1`, `F`, `G` and `H`. -/
local macro "block_simp" C:term:max e:term:max : tactic =>
  `(tactic| simp only [rowBlock_zero, rowBlock_neg, rowBlock_add, rowBlock_sub, rowBlock_mul,
    colBlock_zero, colBlock_neg, colBlock_add, colBlock_sub, colBlock_mul, colBlock_rowBlock,
    mul_eq_sum_blocks $C $e, rowBlock_colBlock_d,
    rowBlock_colBlock_one_of_injective $C $e elimInA_injective,
    rowBlock_colBlock_one_of_injective $C $e elimInB_injective,
    rowBlock_colBlock_one_of_injective $C $e elimInR_injective,
    rowBlock_colBlock_one_of_ne $C $e elimInA_ne_elimInB,
    rowBlock_colBlock_one_of_ne $C $e elimInA_ne_elimInR,
    rowBlock_colBlock_one_of_ne $C $e elimInB_ne_elimInR,
    rowBlock_colBlock_one_of_ne $C $e fun b a => (elimInA_ne_elimInB a b).symm,
    rowBlock_colBlock_one_of_ne $C $e fun r a => (elimInA_ne_elimInR a r).symm,
    rowBlock_colBlock_one_of_ne $C $e fun r b => (elimInB_ne_elimInR b r).symm,
    colBlock_inA_gaussianElimFMat, colBlock_inB_gaussianElimFMat, colBlock_inR_gaussianElimFMat,
    rowBlock_inA_gaussianElimGMat, rowBlock_inB_gaussianElimGMat, rowBlock_inR_gaussianElimGMat,
    colBlock_inA_gaussianElimHMat, colBlock_inR_gaussianElimHMat,
    rowBlock_inA_colBlock_inB_gaussianElimHMat, rowBlock_inB_colBlock_gaussianElimHMat,
    rowBlock_inR_colBlock_gaussianElimHMat,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_neg, sub_self])

local notation "dAA" => elimBlockMat C e elimInA elimInA
local notation "dAR" => elimBlockMat C e elimInA elimInR
local notation "dBA" => elimBlockMat C e elimInB elimInA
local notation "dBB" => elimBlockMat C e elimInB elimInB
local notation "dBR" => elimBlockMat C e elimInB elimInR
local notation "dRA" => elimBlockMat C e elimInR elimInA
local notation "dRB" => elimBlockMat C e elimInR elimInB
local notation "dRR" => elimBlockMat C e elimInR elimInR

/-- The identity `d_AA Ψ + Ψ d_BB + Ψ d_BR d_RA Ψ = 0`, obtained from the block `(B, A)` of
`d * d = 0` by multiplying with `Ψ` on both sides. -/
private theorem gaussianElim_mid_eq_zero [DecidableEq A] [DecidableEq B]
    (hΨ_left : Ψ * dBA = 1) (hΨ_right : dBA * Ψ = 1) :
    dAA * Ψ + Ψ * dBB + Ψ * dBR * dRA * Ψ = 0 := by
  have hBA : dBA * dAA + dBB * dBA + dBR * dRA = 0 := C.block_sq_eq_zero e elimInB elimInA
  calc dAA * Ψ + Ψ * dBB + Ψ * dBR * dRA * Ψ
      = (Ψ * dBA) * dAA * Ψ + Ψ * dBB * (dBA * Ψ) + Ψ * dBR * dRA * Ψ := by
          rw [hΨ_left, hΨ_right, Matrix.one_mul, Matrix.mul_one]
    _ = Ψ * (dBA * dAA + dBB * dBA + dBR * dRA) * Ψ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hBA, Matrix.mul_zero, Matrix.zero_mul]

/-- `F` is a chain map: `(d_RR - d_RA Ψ d_BR) F = F d`. -/
private theorem gaussianElimF_comm [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (hΨ_left : Ψ * dBA = 1) (hΨ_right : dBA * Ψ = 1) :
    (dRR - dRA * Ψ * dBR) * C.gaussianElimFMat e Ψ = C.gaussianElimFMat e Ψ * C.d := by
  -- Compare the three column blocks of the two sides.
  apply C.ext_colBlock e <;> block_simp C e
  · rw [Matrix.mul_assoc, hΨ_left, Matrix.mul_one, neg_add_cancel]
  · -- The block `(R, A)` of `d * d = 0` expresses `d_RB` through the other blocks.
    have hdRB : dRB = -(dRA * dAA * Ψ + dRR * dRA * Ψ) := by
      have h1 : (dRA * dAA + dRB * dBA + dRR * dRA) * Ψ = 0 := by
        rw [C.block_sq_eq_zero e elimInR elimInA, Matrix.zero_mul]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc dRB dBA Ψ, hΨ_right,
        Matrix.mul_one] at h1
      exact eq_neg_of_add_eq_zero_left (by
        calc dRB + (dRA * dAA * Ψ + dRR * dRA * Ψ)
            = dRA * dAA * Ψ + dRB + dRR * dRA * Ψ := by abel
          _ = 0 := h1)
    rw [hdRB]
    have h0 : dRA * (dAA * Ψ + Ψ * dBB + Ψ * dBR * dRA * Ψ) = 0 := by
      rw [C.gaussianElim_mid_eq_zero e Ψ hΨ_left hΨ_right, Matrix.mul_zero]
    exact sub_eq_zero.mp (by
      calc -((dRR - dRA * Ψ * dBR) * (dRA * Ψ)) - (-(dRA * Ψ * dBB) +
            -(dRA * dAA * Ψ + dRR * dRA * Ψ))
          = dRA * (dAA * Ψ + Ψ * dBB + Ψ * dBR * dRA * Ψ) := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc,
                neg_sub, neg_add_rev]
              abel
        _ = 0 := h0)
  · rw [sub_eq_neg_add]

/-- `G` is a chain map: `d G = G (d_RR - d_RA Ψ d_BR)`. -/
private theorem gaussianElimG_comm [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (hΨ_left : Ψ * dBA = 1) (hΨ_right : dBA * Ψ = 1) :
    C.d * C.gaussianElimGMat e Ψ = C.gaussianElimGMat e Ψ * (dRR - dRA * Ψ * dBR) := by
  -- Compare the three row blocks of the two sides.
  apply C.ext_rowBlock e <;> block_simp C e
  · -- The block `(B, R)` of `d * d = 0` expresses `d_AR` through the other blocks.
    have hdAR : dAR = -(Ψ * dBB * dBR + Ψ * dBR * dRR) := by
      have h1 : Ψ * (dBA * dAR + dBB * dBR + dBR * dRR) = 0 := by
        rw [C.block_sq_eq_zero e elimInB elimInR, Matrix.mul_zero]
      rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc Ψ dBA dAR, hΨ_left,
        Matrix.one_mul, ← Matrix.mul_assoc Ψ dBB dBR, ← Matrix.mul_assoc Ψ dBR dRR] at h1
      exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h1)
    rw [hdAR]
    have h0 : (dAA * Ψ + Ψ * dBB + Ψ * dBR * dRA * Ψ) * dBR = 0 := by
      rw [C.gaussianElim_mid_eq_zero e Ψ hΨ_left hΨ_right, Matrix.zero_mul]
    exact sub_eq_zero.mp (by
      calc -(dAA * (Ψ * dBR)) + -(Ψ * dBB * dBR + Ψ * dBR * dRR) -
            -((Ψ * dBR) * (dRR - dRA * Ψ * dBR))
          = -((dAA * Ψ + Ψ * dBB + Ψ * dBR * dRA * Ψ) * dBR) := by
              simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc, neg_add_rev]
              abel
        _ = 0 := by rw [h0, neg_zero])
  · rw [← Matrix.mul_assoc, hΨ_right, Matrix.one_mul, neg_add_cancel]
  · rw [← Matrix.mul_assoc, sub_eq_neg_add]

omit [Fintype R] in
/-- `F G` is the identity of the reduced complex. -/
private theorem gaussianElimFMat_mul_gaussianElimGMat [Finite R] [DecidableEq R] :
    C.gaussianElimFMat e Ψ * C.gaussianElimGMat e Ψ = 1 := by
  have := Fintype.ofFinite R
  rw [C.mul_eq_sum_blocks e, C.colBlock_inA_gaussianElimFMat, C.rowBlock_inB_gaussianElimGMat,
    C.colBlock_inR_gaussianElimFMat, C.rowBlock_inR_gaussianElimGMat, Matrix.zero_mul,
    Matrix.mul_zero, zero_add, zero_add, Matrix.mul_one]

/-- The differential `d_RR - d_RA Ψ d_BR` of the reduced complex squares to zero, because it
equals `F d G`. -/
private theorem gaussianElim_d_sq [DecidableEq A] [DecidableEq B]
    (hΨ_left : Ψ * dBA = 1) (hΨ_right : dBA * Ψ = 1) :
    (dRR - dRA * Ψ * dBR) * (dRR - dRA * Ψ * dBR) = 0 := by
  classical
  have hG := C.gaussianElimG_comm e Ψ hΨ_left hΨ_right
  calc (dRR - dRA * Ψ * dBR) * (dRR - dRA * Ψ * dBR)
      = C.gaussianElimFMat e Ψ * C.gaussianElimGMat e Ψ *
          ((dRR - dRA * Ψ * dBR) * (dRR - dRA * Ψ * dBR)) := by
        rw [C.gaussianElimFMat_mul_gaussianElimGMat e Ψ, Matrix.one_mul]
    _ = C.gaussianElimFMat e Ψ * (C.d * C.d) * C.gaussianElimGMat e Ψ := by
        rw [Matrix.mul_assoc (C.gaussianElimFMat e Ψ), ← Matrix.mul_assoc (C.gaussianElimGMat e Ψ),
          ← hG, Matrix.mul_assoc C.d, ← hG, ← Matrix.mul_assoc C.d,
          ← Matrix.mul_assoc (C.gaussianElimFMat e Ψ)]
    _ = 0 := by rw [C.d_sq, Matrix.mul_zero, Matrix.zero_mul]

/-- `H` is a homotopy from `G F` to the identity: `G F - 1 = d H + H d`. -/
private theorem gaussianElim_homotopy [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (hΨ_left : Ψ * dBA = 1) (hΨ_right : dBA * Ψ = 1) :
    C.gaussianElimGMat e Ψ * C.gaussianElimFMat e Ψ - 1 =
      C.d * C.gaussianElimHMat e Ψ + C.gaussianElimHMat e Ψ * C.d := by
  -- Compare the nine blocks of the two sides. Six of them hold by evaluating the blocks.
  apply C.ext_rowBlock e <;> apply C.ext_colBlock e <;> block_simp C e
  · -- Block `(A, A)`: `-1 = -(Ψ d_BA)`.
    rw [hΨ_left]
  · -- Block `(A, B)`: `Ψ d_BR d_RA Ψ = -(d_AA Ψ) - Ψ d_BB`.
    rw [← Matrix.mul_assoc, ← neg_add, eq_neg_iff_add_eq_zero, add_comm]
    exact C.gaussianElim_mid_eq_zero e Ψ hΨ_left hΨ_right
  · -- Block `(B, B)`: `-1 = -(d_BA Ψ)`.
    rw [hΨ_right]

end BlockIdentities

/-! ### The reduced complex and the homotopy equivalence -/

variable [Fintype A] [Fintype B] [Fintype R]

/-- The reduced complex of Gaussian elimination. If the block `d_BA` of the differential of `C`
is invertible with inverse `Ψ : Matrix A B K[β]`, where `Ψ` lowers the homological degree by `1`
and has homogeneous entries, then the reduced complex has basis `R`, with the gradings of `C`,
and differential `d_RR - d_RA Ψ d_BR`. -/
@[expose] def gaussianElimComplex [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])
    (hΨ_left : Ψ * C.elimBlockMat e elimInB elimInA = 1)
    (hΨ_right : C.elimBlockMat e elimInB elimInA * Ψ = 1)
    (hΨ_hDeg : ∀ a b, Ψ a b ≠ 0 → C.hDeg (e.symm (elimInA a)) = C.hDeg (e.symm (elimInB b)) - 1)
    (hΨ_homog : ∀ a b,
      IsHomogEntry (C.qDeg (e.symm (elimInB b))) (C.aDeg (e.symm (elimInB b)))
        (C.qDeg (e.symm (elimInA a))) (C.aDeg (e.symm (elimInA a))) (Ψ a b)) :
    GradedFreePolyComplex K where
  Basis := R
  hDeg r := C.hDeg (e.symm (elimInR r))
  qDeg r := C.qDeg (e.symm (elimInR r))
  aDeg r := C.aDeg (e.symm (elimInR r))
  d := C.elimBlockMat e elimInR elimInR -
    C.elimBlockMat e elimInR elimInA * Ψ * C.elimBlockMat e elimInB elimInR
  d_hDeg r₂ r₁ hne := by
    rw [Matrix.sub_apply] at hne
    by_cases h1 : C.elimBlockMat e elimInR elimInR r₂ r₁ = 0
    · -- The entry comes from `d_RA Ψ d_BR`, which passes through some `a : A` and `b : B`.
      rw [h1, zero_sub, neg_ne_zero] at hne
      obtain ⟨b, hrb, hbr⟩ := exists_ne_zero_of_mul_apply_ne_zero hne
      obtain ⟨a, hra, hab⟩ := exists_ne_zero_of_mul_apply_ne_zero hrb
      have h2 := C.d_hDeg _ _ hra
      have h3 := hΨ_hDeg a b hab
      have h4 := C.d_hDeg _ _ hbr
      omega
    · exact C.d_hDeg _ _ h1
  d_homog r₂ r₁ := by
    rw [Matrix.sub_apply]
    exact (C.d_homog _ _).sub (isHomogEntry_matrix_mul
      (fun r b => isHomogEntry_matrix_mul (fun r a => C.d_homog _ _) hΨ_homog r b)
      (fun b r => C.d_homog _ _) r₂ r₁)
  d_sq := by exact C.gaussianElim_d_sq e Ψ hΨ_left hΨ_right

/-- The projection `F` from `C` onto the reduced complex. -/
private def gaussianElimF [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])
    (hΨ_left : Ψ * C.elimBlockMat e elimInB elimInA = 1)
    (hΨ_right : C.elimBlockMat e elimInB elimInA * Ψ = 1)
    (hΨ_hDeg : ∀ a b, Ψ a b ≠ 0 → C.hDeg (e.symm (elimInA a)) = C.hDeg (e.symm (elimInB b)) - 1)
    (hΨ_homog : ∀ a b,
      IsHomogEntry (C.qDeg (e.symm (elimInB b))) (C.aDeg (e.symm (elimInB b)))
        (C.qDeg (e.symm (elimInA a))) (C.aDeg (e.symm (elimInA a))) (Ψ a b)) :
    Hom C (C.gaussianElimComplex e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog) where
  mat := C.gaussianElimFMat e Ψ
  hDeg_eq := fun (r : R) c hne => by
    -- Restate the hypothesis with `r` in the index type `R` of the reduced complex.
    change C.gaussianElimFMat e Ψ r c ≠ 0 at hne
    -- The degree of `r` in the reduced complex is the degree of `e.symm (elimInR r)` in `C`.
    change C.hDeg (e.symm (elimInR r)) = C.hDeg c
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨r', rfl⟩ := C.basis_cases e c
    · exact absurd (C.gaussianElimFMat_inA e Ψ r a) hne
    · rw [C.gaussianElimFMat_inB e Ψ r b, neg_ne_zero] at hne
      obtain ⟨a, hra, hab⟩ := exists_ne_zero_of_mul_apply_ne_zero hne
      have h1 := C.d_hDeg _ _ hra
      have h2 := hΨ_hDeg a b hab
      omega
    · rw [C.gaussianElimFMat_inR e Ψ r r'] at hne
      obtain rfl : r = r' := by_contra fun h => hne (Matrix.one_apply_ne h)
      rfl
  homog := fun (r : R) c => by
    -- The bidegree of `r` in the reduced complex is that of `e.symm (elimInR r)` in `C`.
    change IsHomogEntry (C.qDeg c) (C.aDeg c) (C.qDeg (e.symm (elimInR r)))
      (C.aDeg (e.symm (elimInR r))) (C.gaussianElimFMat e Ψ r c)
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨r', rfl⟩ := C.basis_cases e c
    · rw [C.gaussianElimFMat_inA e Ψ r a]
      exact isHomogEntry_zero _ _ _ _
    · rw [C.gaussianElimFMat_inB e Ψ r b]
      exact (isHomogEntry_matrix_mul (fun r a => C.d_homog _ _) hΨ_homog r b).neg
    · rw [C.gaussianElimFMat_inR e Ψ r r']
      exact isHomogEntry_one_apply (fun r => C.qDeg (e.symm (elimInR r)))
        (fun r => C.aDeg (e.symm (elimInR r))) r r'
  comm := C.gaussianElimF_comm e Ψ hΨ_left hΨ_right

/-- The inclusion `G` of the reduced complex into `C`. -/
private def gaussianElimG [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])
    (hΨ_left : Ψ * C.elimBlockMat e elimInB elimInA = 1)
    (hΨ_right : C.elimBlockMat e elimInB elimInA * Ψ = 1)
    (hΨ_hDeg : ∀ a b, Ψ a b ≠ 0 → C.hDeg (e.symm (elimInA a)) = C.hDeg (e.symm (elimInB b)) - 1)
    (hΨ_homog : ∀ a b,
      IsHomogEntry (C.qDeg (e.symm (elimInB b))) (C.aDeg (e.symm (elimInB b)))
        (C.qDeg (e.symm (elimInA a))) (C.aDeg (e.symm (elimInA a))) (Ψ a b)) :
    Hom (C.gaussianElimComplex e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog) C where
  mat := C.gaussianElimGMat e Ψ
  hDeg_eq := fun c (r : R) hne => by
    -- Restate the hypothesis with `r` in the index type `R` of the reduced complex.
    change C.gaussianElimGMat e Ψ c r ≠ 0 at hne
    -- The degree of `r` in the reduced complex is the degree of `e.symm (elimInR r)` in `C`.
    change C.hDeg c = C.hDeg (e.symm (elimInR r))
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨r', rfl⟩ := C.basis_cases e c
    · rw [C.gaussianElimGMat_inA e Ψ a r, neg_ne_zero] at hne
      obtain ⟨b, hab, hbr⟩ := exists_ne_zero_of_mul_apply_ne_zero hne
      have h1 := hΨ_hDeg a b hab
      have h2 := C.d_hDeg _ _ hbr
      omega
    · exact absurd (C.gaussianElimGMat_inB e Ψ b r) hne
    · rw [C.gaussianElimGMat_inR e Ψ r' r] at hne
      obtain rfl : r' = r := by_contra fun h => hne (Matrix.one_apply_ne h)
      rfl
  homog := fun c (r : R) => by
    -- The bidegree of `r` in the reduced complex is that of `e.symm (elimInR r)` in `C`.
    change IsHomogEntry (C.qDeg (e.symm (elimInR r))) (C.aDeg (e.symm (elimInR r)))
      (C.qDeg c) (C.aDeg c) (C.gaussianElimGMat e Ψ c r)
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨r', rfl⟩ := C.basis_cases e c
    · rw [C.gaussianElimGMat_inA e Ψ a r]
      exact (isHomogEntry_matrix_mul hΨ_homog (fun b r => C.d_homog _ _) a r).neg
    · rw [C.gaussianElimGMat_inB e Ψ b r]
      exact isHomogEntry_zero _ _ _ _
    · rw [C.gaussianElimGMat_inR e Ψ r' r]
      exact isHomogEntry_one_apply (fun r => C.qDeg (e.symm (elimInR r)))
        (fun r => C.aDeg (e.symm (elimInR r))) r' r
  comm := C.gaussianElimG_comm e Ψ hΨ_left hΨ_right

/-- The composite `F ∘ G` is the identity of the reduced complex. -/
private theorem gaussianElim_fg_eq_id [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])
    (hΨ_left : Ψ * C.elimBlockMat e elimInB elimInA = 1)
    (hΨ_right : C.elimBlockMat e elimInB elimInA * Ψ = 1)
    (hΨ_hDeg : ∀ a b, Ψ a b ≠ 0 → C.hDeg (e.symm (elimInA a)) = C.hDeg (e.symm (elimInB b)) - 1)
    (hΨ_homog : ∀ a b,
      IsHomogEntry (C.qDeg (e.symm (elimInB b))) (C.aDeg (e.symm (elimInB b)))
        (C.qDeg (e.symm (elimInA a))) (C.aDeg (e.symm (elimInA a))) (Ψ a b)) :
    (C.gaussianElimF e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog).comp
        (C.gaussianElimG e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog) =
      Hom.id (C.gaussianElimComplex e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog) := by
  apply Hom.ext
  rw [Hom.comp_mat, Hom.id_mat]
  exact C.gaussianElimFMat_mul_gaussianElimGMat e Ψ

/-- The homotopy `H` from `G ∘ F` to the identity of `C`. -/
private def gaussianElimH [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])
    (hΨ_left : Ψ * C.elimBlockMat e elimInB elimInA = 1)
    (hΨ_right : C.elimBlockMat e elimInB elimInA * Ψ = 1)
    (hΨ_hDeg : ∀ a b, Ψ a b ≠ 0 → C.hDeg (e.symm (elimInA a)) = C.hDeg (e.symm (elimInB b)) - 1)
    (hΨ_homog : ∀ a b,
      IsHomogEntry (C.qDeg (e.symm (elimInB b))) (C.aDeg (e.symm (elimInB b)))
        (C.qDeg (e.symm (elimInA a))) (C.aDeg (e.symm (elimInA a))) (Ψ a b)) :
    Homotopy ((C.gaussianElimG e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog).comp
        (C.gaussianElimF e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog))
      (Hom.id C) where
  mat := C.gaussianElimHMat e Ψ
  hDeg_eq := fun c₂ c₁ hne => by
    obtain h | ⟨a, b, rfl, rfl⟩ := C.gaussianElimHMat_cases e Ψ c₂ c₁
    · exact absurd h hne
    · rw [C.gaussianElimHMat_inA_inB e Ψ a b, neg_ne_zero] at hne
      exact hΨ_hDeg a b hne
  homog := fun c₂ c₁ => by
    obtain h | ⟨a, b, rfl, rfl⟩ := C.gaussianElimHMat_cases e Ψ c₂ c₁
    · rw [h]
      exact isHomogEntry_zero _ _ _ _
    · rw [C.gaussianElimHMat_inA_inB e Ψ a b]
      exact (hΨ_homog a b).neg
  eq_diff := by
    rw [Hom.comp_mat, Hom.id_mat]
    exact C.gaussianElim_homotopy e Ψ hΨ_left hΨ_right

/-- **Bar-Natan Gaussian Elimination**: cancelling an invertible homogeneous `B × A` block of
`C.d` (with homogeneous inverse `Ψ : Matrix A B K[β]`) gives a triply graded homotopy equivalence
between `C` and its Schur-complement reduced complex `gaussianElimComplex`. -/
def gaussianElimHomotopyEquiv [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (Ψ : Matrix A B K[X])
    (hΨ_left : Ψ * C.elimBlockMat e elimInB elimInA = 1)
    (hΨ_right : C.elimBlockMat e elimInB elimInA * Ψ = 1)
    (hΨ_hDeg : ∀ a b, Ψ a b ≠ 0 → C.hDeg (e.symm (elimInA a)) = C.hDeg (e.symm (elimInB b)) - 1)
    (hΨ_homog : ∀ a b,
      IsHomogEntry (C.qDeg (e.symm (elimInB b))) (C.aDeg (e.symm (elimInB b)))
        (C.qDeg (e.symm (elimInA a))) (C.aDeg (e.symm (elimInA a))) (Ψ a b)) :
    HomotopyEquiv C (C.gaussianElimComplex e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog) where
  hom := C.gaussianElimF e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog
  inv := C.gaussianElimG e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog
  rightInv :=
    C.gaussianElim_fg_eq_id e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog ▸
      Homotopy.refl (Hom.id (C.gaussianElimComplex e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog))
  leftInv := C.gaussianElimH e Ψ hΨ_left hΨ_right hΨ_hDeg hΨ_homog

end GaussianElim

end GradedFreePolyComplex

end Papers.arxiv_1505_04484
