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

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel

/-!
# Triply graded complexes of free `K[β]`-modules

Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) replaces the annular Khovanov complex by a complex of free modules over
the polynomial ring `K[β]`. Such a complex carries three gradings: the homological grading `s`,
the quantum (Euler) grading `q` and the annular grading `a`. The variable `β` has tridegree
`(0, 0, 2)` and differentials have tridegree `(1, 0, 0)`. This module sets up these complexes in
the form used throughout the formalization: a finite homogeneous basis together with the matrix
of the differential over `K[β] = Polynomial K`.

## Main definitions

* `IsHomogEntry q₁ a₁ q₂ a₂ p`: the polynomial `p` is a homogeneous matrix entry from a
  generator of bidegree `(q₁, a₁)` to a generator of bidegree `(q₂, a₂)`. Concretely, `p` is
  zero or a monomial `c β^d` with `q₁ = q₂` and `a₁ = a₂ + 2 d`.
* `GradedFreePolyComplex K`: a finite-rank triply graded complex of free `K[β]`-modules.
* `GradedFreePolyComplex.Hom`, `Iso`, `Homotopy`, `HomotopyEquiv`: chain maps of tridegree
  `(0, 0, 0)`, isomorphisms, chain homotopies and homotopy equivalences, all given by matrices
  with homogeneous entries.
* `GradedFreePolyComplex.elemZero` and `elemStep`: the elementary complexes `0 → K[β] → 0` and
  `0 → K[β] --β^k--> K[β] → 0` of Lemma 1.2, with an arbitrary shift in all three gradings.
* `GradedFreePolyComplex.directSum`, `directSumFamily` and `normalFormComplex`: direct sums, and
  the direct sum of a list of elementary summands (`ElemSummand`). Lemma 1.2 states that every
  complex is isomorphic to some `normalFormComplex L`.
* `GradedFreePolyComplex.toCochainComplex`, `Hom.toCochainMap` and
  `Homotopy.toCochainHomotopy`: the passage to Mathlib's `CochainComplex (ModuleCat K[X]) ℤ`,
  which forgets the gradings `q` and `a`.

## Main results

* `IsHomogEntry.eq_C_mul_X_pow`: a homogeneous entry is a monomial.
* `isHomogEntry_matrix_mul` and `isHomogEntry_one_apply`: products of homogeneous matrices
  and identity matrices are homogeneous.
* `GradedFreePolyComplex.isoOfBasisEquiv`: a bijection of bases that respects the gradings and
  the differentials is an isomorphism of complexes.
* `GradedFreePolyComplex.normalFormComplexConsIso`: the normal form complex of `e :: L` is the
  direct sum of `e.toComplex` and the normal form complex of `L`.
* `GradedFreePolyComplex.elemStepZeroContractible`: the summand `0 → K[β] --1--> K[β] → 0` is
  contractible, so only summands with `k > 0` matter up to homotopy (`IsReducedNormalForm`).

## Conventions

Matrices act on the left on column vectors: the entry `M b₂ b₁` is the coefficient of the basis
element `b₂` of the target in the image of the basis element `b₁` of the source. Accordingly the
composite `g ∘ f` has matrix `g.mat * f.mat`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open Polynomial Matrix

/-! ### Entries of matrix products -/

/-- If an entry of a matrix product `M * N` is nonzero, then for some middle index `y` both
`M x y` and `N y z` are nonzero. -/
theorem exists_ne_zero_of_mul_apply_ne_zero {α X Y Z : Type*} [NonUnitalNonAssocSemiring α]
    [Fintype Y] {M : Matrix X Y α} {N : Matrix Y Z α} {x : X} {z : Z} (h : (M * N) x z ≠ 0) :
    ∃ y, M x y ≠ 0 ∧ N y z ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

/-! ### Homogeneous `K[β]` matrix entries -/

section HomogEntry

variable {K : Type} [CommRing K]

/-- The polynomial `p ∈ K[β]` is a homogeneous map of bidegree `(0, 0)` from a free module
generated in bidegree `(q₁, a₁)` to one generated in bidegree `(q₂, a₂)`, where `β` has
bidegree `(0, 2)`: every monomial `c β^d` of `p` with `c ≠ 0` satisfies `q₁ = q₂` and
`a₁ = a₂ + 2 d`. -/
@[expose] def IsHomogEntry (q₁ a₁ q₂ a₂ : ℤ) (p : K[X]) : Prop :=
  ∀ d : ℕ, p.coeff d ≠ 0 → q₁ = q₂ ∧ a₁ = a₂ + 2 * (d : ℤ)

/-- The zero polynomial is a homogeneous entry between any two bidegrees. -/
theorem isHomogEntry_zero (q₁ a₁ q₂ a₂ : ℤ) :
    IsHomogEntry q₁ a₁ q₂ a₂ (0 : K[X]) := by
  intro d hd
  simp at hd

/-- The constant `1` is a homogeneous entry between equal bidegrees. -/
theorem isHomogEntry_one_of_eq {q₁ a₁ q₂ a₂ : ℤ} (hq : q₁ = q₂) (ha : a₁ = a₂) :
    IsHomogEntry q₁ a₁ q₂ a₂ (1 : K[X]) := by
  intro d hd
  rw [Polynomial.coeff_one] at hd
  split_ifs at hd with h
  · subst h
    exact ⟨hq, by omega⟩
  · exact (hd rfl).elim

/-- The monomial `c β^k` is a homogeneous entry from annular degree `a₂ + 2 k` to annular
degree `a₂`. -/
theorem isHomogEntry_C_mul_X_pow {q₁ a₁ q₂ a₂ : ℤ} (c : K) (k : ℕ)
    (hq : q₁ = q₂) (ha : a₁ = a₂ + 2 * (k : ℤ)) :
    IsHomogEntry q₁ a₁ q₂ a₂ (Polynomial.C c * X ^ k) := by
  intro d hd
  rw [Polynomial.coeff_C_mul_X_pow] at hd
  split_ifs at hd with h
  · subst h
    exact ⟨hq, ha⟩
  · exact (hd rfl).elim

/-- The power `β^k` is a homogeneous entry from annular degree `a₂ + 2 k` to annular degree
`a₂`. -/
theorem isHomogEntry_X_pow {q₁ a₁ q₂ a₂ : ℤ} (k : ℕ)
    (hq : q₁ = q₂) (ha : a₁ = a₂ + 2 * (k : ℤ)) :
    IsHomogEntry q₁ a₁ q₂ a₂ (X ^ k : K[X]) := by
  simpa using isHomogEntry_C_mul_X_pow (1 : K) k hq ha

/-- Homogeneous entries between two fixed bidegrees are closed under negation. -/
theorem IsHomogEntry.neg {q₁ a₁ q₂ a₂ : ℤ} {p : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) :
    IsHomogEntry q₁ a₁ q₂ a₂ (-p) := by
  intro d hd
  rw [Polynomial.coeff_neg, neg_ne_zero] at hd
  exact hp d hd

/-- Homogeneous entries between two fixed bidegrees are closed under addition. -/
theorem IsHomogEntry.add {q₁ a₁ q₂ a₂ : ℤ} {p p' : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) (hp' : IsHomogEntry q₁ a₁ q₂ a₂ p') :
    IsHomogEntry q₁ a₁ q₂ a₂ (p + p') := by
  intro d hd
  rw [Polynomial.coeff_add] at hd
  by_cases h1 : p.coeff d = 0
  · rw [h1, zero_add] at hd
    exact hp' d hd
  · exact hp d h1

/-- Homogeneous entries between two fixed bidegrees are closed under subtraction. -/
theorem IsHomogEntry.sub {q₁ a₁ q₂ a₂ : ℤ} {p p' : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) (hp' : IsHomogEntry q₁ a₁ q₂ a₂ p') :
    IsHomogEntry q₁ a₁ q₂ a₂ (p - p') := by
  rw [sub_eq_add_neg]
  exact hp.add hp'.neg

/-- Homogeneous entries between two fixed bidegrees are closed under finite sums. -/
theorem IsHomogEntry.sum {ι : Type*} {s : Finset ι} {q₁ a₁ q₂ a₂ : ℤ} {f : ι → K[X]}
    (hf : ∀ i ∈ s, IsHomogEntry q₁ a₁ q₂ a₂ (f i)) :
    IsHomogEntry q₁ a₁ q₂ a₂ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogEntry_zero q₁ a₁ q₂ a₂
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Homogeneous entries compose: the product of an entry from `(q₂, a₂)` to `(q₃, a₃)` with an
entry from `(q₁, a₁)` to `(q₂, a₂)` is an entry from `(q₁, a₁)` to `(q₃, a₃)`. -/
theorem IsHomogEntry.mul {q₁ a₁ q₂ a₂ q₃ a₃ : ℤ} {p₂ : K[X]} {p₁ : K[X]}
    (hp₂ : IsHomogEntry q₂ a₂ q₃ a₃ p₂) (hp₁ : IsHomogEntry q₁ a₁ q₂ a₂ p₁) :
    IsHomogEntry q₁ a₁ q₃ a₃ (p₂ * p₁) := by
  intro d hd
  -- A nonzero coefficient of `p₂ * p₁` in degree `d` comes from nonzero coefficients of `p₂`
  -- and `p₁` in degrees `u` and `v` with `u + v = d`.
  rw [Polynomial.coeff_mul] at hd
  obtain ⟨⟨u, v⟩, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hadd : u + v = d := Finset.mem_antidiagonal.mp huv
  obtain ⟨hq₂, ha₂⟩ := hp₂ u (left_ne_zero_of_mul hne)
  obtain ⟨hq₁, ha₁⟩ := hp₁ v (right_ne_zero_of_mul hne)
  exact ⟨hq₁.trans hq₂, by omega⟩

/-- The product of two matrices with homogeneous entries has homogeneous entries. Here the
rows and columns of the matrices are indexed by generators with the indicated bidegrees. -/
theorem isHomogEntry_matrix_mul {X Y Z : Type*} [Fintype Y]
    {qX aX : X → ℤ} {qY aY : Y → ℤ} {qZ aZ : Z → ℤ}
    {M : Matrix X Y K[X]} {N : Matrix Y Z K[X]}
    (hM : ∀ x y, IsHomogEntry (qY y) (aY y) (qX x) (aX x) (M x y))
    (hN : ∀ y z, IsHomogEntry (qZ z) (aZ z) (qY y) (aY y) (N y z)) (x : X) (z : Z) :
    IsHomogEntry (qZ z) (aZ z) (qX x) (aX x) ((M * N) x z) := by
  rw [Matrix.mul_apply]
  exact IsHomogEntry.sum fun y _ => (hM x y).mul (hN y z)

/-- The entries of an identity matrix are homogeneous, for any bidegrees of the generators. -/
theorem isHomogEntry_one_apply {X : Type*} [DecidableEq X] (q a : X → ℤ) (x y : X) :
    IsHomogEntry (q y) (a y) (q x) (a x) ((1 : Matrix X X K[X]) x y) := by
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.one_apply_eq]
    exact isHomogEntry_one_of_eq rfl rfl
  · rw [Matrix.one_apply_ne hxy]
    exact isHomogEntry_zero _ _ _ _

/-- Every homogeneous entry is a monomial `c β^d`, with `d = p.natDegree`: all nonzero
coefficients of `p` sit in the degree determined by the two annular degrees. -/
theorem IsHomogEntry.eq_C_mul_X_pow {q₁ a₁ q₂ a₂ : ℤ} {p : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) :
    p = Polynomial.C (p.coeff p.natDegree) * X ^ p.natDegree := by
  ext d
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [h]
  · -- A nonzero coefficient in degree `d` would force `d = p.natDegree`.
    by_contra hne
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact hne (Polynomial.coeff_zero d)
    have hd := (hp d hne).right
    have htop := (hp p.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hp0)).right
    exact h (by omega)

/-- A nonzero homogeneous entry determines the difference of the two bidegrees: `q₁ = q₂` and
`a₁ - a₂` is twice the degree of the entry. -/
theorem IsHomogEntry.deg_of_ne_zero {q₁ a₁ q₂ a₂ : ℤ} {p : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) (hne : p ≠ 0) :
    q₁ = q₂ ∧ a₁ = a₂ + 2 * (p.natDegree : ℤ) :=
  hp p.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hne)

/-- If `β^n` divides a homogeneous entry `p`, then the quotient `p / β^n` is a homogeneous
entry into annular degree `a₂ + 2 n`. -/
theorem IsHomogEntry.divByMonic_X_pow {q₁ a₁ q₂ a₂ : ℤ} {p : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) {n : ℕ} (hdvd : (X : K[X]) ^ n ∣ p) :
    ∃ r : K[X], p = X ^ n * r ∧ IsHomogEntry q₁ a₁ q₂ (a₂ + 2 * (n : ℤ)) r := by
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨r, rfl, fun d hd => ?_⟩
  -- The coefficient of `β^d` in `r` is the coefficient of `β^(d + n)` in `β^n r`.
  have hne : ((X : K[X]) ^ n * r).coeff (d + n) ≠ 0 := by
    rwa [Polynomial.coeff_X_pow_mul]
  obtain ⟨hq, ha⟩ := hp (d + n) hne
  exact ⟨hq, by omega⟩

/-- If `β^n` divides a homogeneous entry `p`, then the quotient `p / β^n` is a homogeneous
entry out of annular degree `a₁ - 2 n`. -/
theorem IsHomogEntry.div_X_pow_dom {q₁ a₁ q₂ a₂ : ℤ} {p : K[X]}
    (hp : IsHomogEntry q₁ a₁ q₂ a₂ p) {n : ℕ} (hdvd : (X : K[X]) ^ n ∣ p) :
    ∃ r : K[X], p = X ^ n * r ∧ IsHomogEntry q₁ (a₁ - 2 * (n : ℤ)) q₂ a₂ r := by
  obtain ⟨r, hr, hhom⟩ := hp.divByMonic_X_pow hdvd
  refine ⟨r, hr, fun d hd => ?_⟩
  obtain ⟨hq, ha⟩ := hhom d hd
  exact ⟨hq, by omega⟩

end HomogEntry

/-! ### Finite-rank triply graded free `K[β]`-module complexes -/

/-- A finite-rank triply graded cochain complex of free `K[β]`-modules, presented by a
homogeneous basis and the matrix of its differential. The variable `β = Polynomial.X` has
tridegree `(0, 0, 2)` and the differential has tridegree `(1, 0, 0)`. -/
structure GradedFreePolyComplex (K : Type) [CommRing K] where
  /-- The homogeneous free generators, in all homological degrees together. -/
  Basis : Type
  [fintypeBasis : Fintype Basis]
  [decEqBasis : DecidableEq Basis]
  /-- Homological grading `s`. -/
  hDeg : Basis → ℤ
  /-- Quantum (Euler) grading `q`. -/
  qDeg : Basis → ℤ
  /-- Annular grading `a`. -/
  aDeg : Basis → ℤ
  /-- Matrix of the differential: `d b₂ b₁` is the coefficient of `b₂` in `d(b₁)`. -/
  d : Matrix Basis Basis K[X]
  /-- `d` has homological degree `+1`. -/
  d_hDeg : ∀ b₂ b₁, d b₂ b₁ ≠ 0 → hDeg b₂ = hDeg b₁ + 1
  /-- `d` preserves the quantum and annular gradings, where `β` has annular degree `2`. -/
  d_homog : ∀ b₂ b₁, IsHomogEntry (qDeg b₁) (aDeg b₁) (qDeg b₂) (aDeg b₂) (d b₂ b₁)
  /-- `d ∘ d = 0`. -/
  d_sq : d * d = 0

attribute [instance] GradedFreePolyComplex.fintypeBasis GradedFreePolyComplex.decEqBasis

namespace GradedFreePolyComplex

variable {K : Type} [CommRing K]

/-- The total rank of `C`: the number of free generators in all degrees together. -/
@[expose] def totalRank (C : GradedFreePolyComplex K) : ℕ :=
  Fintype.card C.Basis

/-! ### Chain maps -/

/-- A chain map of tridegree `(0, 0, 0)` between triply graded complexes, given by its
matrix. -/
structure Hom (C₁ C₂ : GradedFreePolyComplex K) where
  /-- Matrix representation: `mat b₂ b₁` is the coefficient of `b₂` in `f(b₁)`. -/
  mat : Matrix C₂.Basis C₁.Basis K[X]
  /-- Preserves homological degree. -/
  hDeg_eq : ∀ b₂ b₁, mat b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁
  /-- Preserves the quantum and annular gradings. -/
  homog : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (mat b₂ b₁)
  /-- Chain map condition `d₂ ∘ f = f ∘ d₁`. -/
  comm : C₂.d * mat = mat * C₁.d

/-- Two graded chain maps with the same matrix are equal. -/
@[ext]
theorem Hom.ext {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂} (h : f.mat = g.mat) :
    f = g := by
  cases f
  cases g
  congr

/-- The identity chain map, with matrix `1`. -/
def Hom.id (C : GradedFreePolyComplex K) : Hom C C where
  mat := 1
  hDeg_eq b₂ b₁ h := by
    by_cases hEq : b₂ = b₁
    · rw [hEq]
    · exact (h (Matrix.one_apply_ne hEq)).elim
  homog := isHomogEntry_one_apply C.qDeg C.aDeg
  comm := by rw [Matrix.mul_one, Matrix.one_mul]

/-- The matrix of the identity chain map is the identity matrix. -/
@[simp]
theorem Hom.id_mat (C : GradedFreePolyComplex K) : (Hom.id C).mat = 1 := by rfl

/-- The composite `g ∘ f` of two graded chain maps, with matrix `g.mat * f.mat`. -/
def Hom.comp {C₁ C₂ C₃ : GradedFreePolyComplex K} (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    Hom C₁ C₃ where
  mat := g.mat * f.mat
  hDeg_eq b₃ b₁ h := by
    obtain ⟨b₂, hg, hf⟩ := exists_ne_zero_of_mul_apply_ne_zero h
    exact (g.hDeg_eq b₃ b₂ hg).trans (f.hDeg_eq b₂ b₁ hf)
  homog := isHomogEntry_matrix_mul g.homog f.homog
  comm := by
    calc C₃.d * (g.mat * f.mat) = (C₃.d * g.mat) * f.mat := (Matrix.mul_assoc _ _ _).symm
      _ = (g.mat * C₂.d) * f.mat := by rw [g.comm]
      _ = g.mat * (C₂.d * f.mat) := Matrix.mul_assoc _ _ _
      _ = g.mat * (f.mat * C₁.d) := by rw [f.comm]
      _ = (g.mat * f.mat) * C₁.d := (Matrix.mul_assoc _ _ _).symm

/-- The matrix of a composite is the product of the matrices. -/
@[simp]
theorem Hom.comp_mat {C₁ C₂ C₃ : GradedFreePolyComplex K} (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (g.comp f).mat = g.mat * f.mat := by rfl

/-- The identity is a left unit for composition. -/
@[simp]
theorem Hom.id_comp {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) :
    (Hom.id C₂).comp f = f :=
  Hom.ext (Matrix.one_mul f.mat)

/-- The identity is a right unit for composition. -/
@[simp]
theorem Hom.comp_id {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) :
    f.comp (Hom.id C₁) = f :=
  Hom.ext (Matrix.mul_one f.mat)

/-- Composition of graded chain maps is associative. -/
theorem Hom.comp_assoc {C₁ C₂ C₃ C₄ : GradedFreePolyComplex K}
    (h : Hom C₃ C₄) (g : Hom C₂ C₃) (f : Hom C₁ C₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext (Matrix.mul_assoc h.mat g.mat f.mat)

/-! ### Isomorphisms -/

/-- An isomorphism of triply graded complexes: a pair of mutually inverse graded chain maps. -/
structure Iso (C₁ C₂ : GradedFreePolyComplex K) where
  /-- Forward graded chain map. -/
  hom : Hom C₁ C₂
  /-- Inverse graded chain map. -/
  inv : Hom C₂ C₁
  /-- `inv ∘ hom` is the identity of `C₁`. -/
  inv_comp_hom : inv.comp hom = Hom.id C₁
  /-- `hom ∘ inv` is the identity of `C₂`. -/
  hom_comp_inv : hom.comp inv = Hom.id C₂

/-- The identity isomorphism. -/
def Iso.refl (C : GradedFreePolyComplex K) : Iso C C where
  hom := Hom.id C
  inv := Hom.id C
  inv_comp_hom := Hom.id_comp _
  hom_comp_inv := Hom.id_comp _

/-- The inverse of an isomorphism. -/
def Iso.symm {C₁ C₂ : GradedFreePolyComplex K} (e : Iso C₁ C₂) : Iso C₂ C₁ where
  hom := e.inv
  inv := e.hom
  inv_comp_hom := e.hom_comp_inv
  hom_comp_inv := e.inv_comp_hom

/-- The composite of two isomorphisms. -/
def Iso.trans {C₁ C₂ C₃ : GradedFreePolyComplex K} (e₁ : Iso C₁ C₂) (e₂ : Iso C₂ C₃) :
    Iso C₁ C₃ where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  inv_comp_hom := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₂.inv, e₂.inv_comp_hom, Hom.id_comp, e₁.inv_comp_hom]
  hom_comp_inv := by
    rw [Hom.comp_assoc, ← Hom.comp_assoc e₁.hom, e₁.hom_comp_inv, Hom.id_comp, e₂.hom_comp_inv]

/-! ### Chain homotopies -/

/-- A chain homotopy from `f` to `g`: a matrix `h` of tridegree `(-1, 0, 0)` with
`f - g = d h + h d`. -/
structure Homotopy {C₁ C₂ : GradedFreePolyComplex K} (f g : Hom C₁ C₂) where
  /-- The matrix of the homotopy. -/
  mat : Matrix C₂.Basis C₁.Basis K[X]
  /-- Lowers homological degree by `1`. -/
  hDeg_eq : ∀ b₂ b₁, mat b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁ - 1
  /-- Preserves the quantum and annular gradings. -/
  homog : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (mat b₂ b₁)
  /-- Chain homotopy relation `f - g = d₂ h + h d₁`. -/
  eq_diff : f.mat - g.mat = C₂.d * mat + mat * C₁.d

/-- The zero homotopy from `f` to itself. -/
def Homotopy.refl {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) : Homotopy f f where
  mat := 0
  hDeg_eq _ _ h := (h rfl).elim
  homog b₂ b₁ := isHomogEntry_zero (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂)
  eq_diff := by rw [sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- The negative of a homotopy from `f` to `g` is a homotopy from `g` to `f`. -/
def Homotopy.symm {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂} (h : Homotopy f g) :
    Homotopy g f where
  mat := -h.mat
  hDeg_eq b₂ b₁ hne := h.hDeg_eq b₂ b₁ (by simpa using hne)
  homog b₂ b₁ := (h.homog b₂ b₁).neg
  eq_diff := by
    calc g.mat - f.mat = -(f.mat - g.mat) := (neg_sub f.mat g.mat).symm
      _ = -(C₂.d * h.mat + h.mat * C₁.d) := by rw [h.eq_diff]
      _ = C₂.d * -h.mat + -h.mat * C₁.d := by rw [Matrix.mul_neg, Matrix.neg_mul, neg_add]

/-- The sum of a homotopy from `f` to `g` and a homotopy from `g` to `k` is a homotopy from `f`
to `k`. -/
def Homotopy.trans {C₁ C₂ : GradedFreePolyComplex K} {f g k : Hom C₁ C₂}
    (h₁ : Homotopy f g) (h₂ : Homotopy g k) : Homotopy f k where
  mat := h₁.mat + h₂.mat
  hDeg_eq b₂ b₁ hne := by
    rw [Matrix.add_apply] at hne
    by_cases h1 : h₁.mat b₂ b₁ = 0
    · rw [h1, zero_add] at hne
      exact h₂.hDeg_eq b₂ b₁ hne
    · exact h₁.hDeg_eq b₂ b₁ h1
  homog b₂ b₁ := (h₁.homog b₂ b₁).add (h₂.homog b₂ b₁)
  eq_diff := by
    calc f.mat - k.mat = (f.mat - g.mat) + (g.mat - k.mat) := by abel
      _ = (C₂.d * h₁.mat + h₁.mat * C₁.d) + (C₂.d * h₂.mat + h₂.mat * C₁.d) := by
          rw [h₁.eq_diff, h₂.eq_diff]
      _ = C₂.d * (h₁.mat + h₂.mat) + (h₁.mat + h₂.mat) * C₁.d := by
          rw [Matrix.mul_add, Matrix.add_mul]
          abel

/-- Composing a homotopy from `f` to `g` with a chain map `k` on the left gives a homotopy from
`k ∘ f` to `k ∘ g`. -/
def Homotopy.compLeft {C₁ C₂ C₃ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (k : Hom C₂ C₃) (h : Homotopy f g) : Homotopy (k.comp f) (k.comp g) where
  mat := k.mat * h.mat
  hDeg_eq b₃ b₁ hne := by
    obtain ⟨b₂, hk, hh⟩ := exists_ne_zero_of_mul_apply_ne_zero hne
    rw [k.hDeg_eq b₃ b₂ hk, h.hDeg_eq b₂ b₁ hh]
  homog := isHomogEntry_matrix_mul k.homog h.homog
  eq_diff := by
    calc k.mat * f.mat - k.mat * g.mat = k.mat * (f.mat - g.mat) := (Matrix.mul_sub _ _ _).symm
      _ = k.mat * (C₂.d * h.mat + h.mat * C₁.d) := by rw [h.eq_diff]
      _ = (k.mat * C₂.d) * h.mat + (k.mat * h.mat) * C₁.d := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = C₃.d * (k.mat * h.mat) + (k.mat * h.mat) * C₁.d := by
          rw [← k.comm, Matrix.mul_assoc]

/-- Composing a homotopy from `f` to `g` with a chain map `k` on the right gives a homotopy
from `f ∘ k` to `g ∘ k`. -/
def Homotopy.compRight {C₁ C₂ C₃ : GradedFreePolyComplex K} {f g : Hom C₂ C₃}
    (h : Homotopy f g) (k : Hom C₁ C₂) : Homotopy (f.comp k) (g.comp k) where
  mat := h.mat * k.mat
  hDeg_eq b₃ b₁ hne := by
    obtain ⟨b₂, hh, hk⟩ := exists_ne_zero_of_mul_apply_ne_zero hne
    rw [h.hDeg_eq b₃ b₂ hh, k.hDeg_eq b₂ b₁ hk]
  homog := isHomogEntry_matrix_mul h.homog k.homog
  eq_diff := by
    calc f.mat * k.mat - g.mat * k.mat = (f.mat - g.mat) * k.mat := (Matrix.sub_mul _ _ _).symm
      _ = (C₃.d * h.mat + h.mat * C₂.d) * k.mat := by rw [h.eq_diff]
      _ = C₃.d * (h.mat * k.mat) + h.mat * (C₂.d * k.mat) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = C₃.d * (h.mat * k.mat) + (h.mat * k.mat) * C₁.d := by
          rw [k.comm, Matrix.mul_assoc]

/-! ### Homotopy equivalences -/

/-- A homotopy equivalence of triply graded complexes: graded chain maps in both directions
whose two composites are homotopic to the identities. -/
structure HomotopyEquiv (C₁ C₂ : GradedFreePolyComplex K) where
  /-- Forward graded chain map. -/
  hom : Hom C₁ C₂
  /-- Homotopy inverse graded chain map. -/
  inv : Hom C₂ C₁
  /-- A homotopy from `inv ∘ hom` to the identity of `C₁`. -/
  leftInv : Homotopy (inv.comp hom) (Hom.id C₁)
  /-- A homotopy from `hom ∘ inv` to the identity of `C₂`. -/
  rightInv : Homotopy (hom.comp inv) (Hom.id C₂)

/-- An isomorphism is a homotopy equivalence, with zero homotopies. -/
def Iso.toHomotopyEquiv {C₁ C₂ : GradedFreePolyComplex K} (e : Iso C₁ C₂) :
    HomotopyEquiv C₁ C₂ where
  hom := e.hom
  inv := e.inv
  leftInv := e.inv_comp_hom ▸ Homotopy.refl (Hom.id C₁)
  rightInv := e.hom_comp_inv ▸ Homotopy.refl (Hom.id C₂)

/-- The identity homotopy equivalence. -/
def HomotopyEquiv.refl (C : GradedFreePolyComplex K) : HomotopyEquiv C C :=
  (Iso.refl C).toHomotopyEquiv

/-- The inverse of a homotopy equivalence. -/
def HomotopyEquiv.symm {C₁ C₂ : GradedFreePolyComplex K} (e : HomotopyEquiv C₁ C₂) :
    HomotopyEquiv C₂ C₁ where
  hom := e.inv
  inv := e.hom
  leftInv := e.rightInv
  rightInv := e.leftInv

/-- The composite of two homotopy equivalences. For the homotopy `inv ∘ hom ~ id`, the middle
factor `e₂.inv ∘ e₂.hom` of `e₁.inv ∘ e₂.inv ∘ e₂.hom ∘ e₁.hom` is first contracted to the
identity by `e₂.leftInv`, and then `e₁.leftInv` applies; the other composite is symmetric. -/
def HomotopyEquiv.trans {C₁ C₂ C₃ : GradedFreePolyComplex K}
    (e₁ : HomotopyEquiv C₁ C₂) (e₂ : HomotopyEquiv C₂ C₃) : HomotopyEquiv C₁ C₃ where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  leftInv := by
    have h1 : Homotopy ((e₁.inv.comp e₂.inv).comp (e₂.hom.comp e₁.hom))
        (e₁.inv.comp e₁.hom) := by
      have ha : (e₁.inv.comp e₂.inv).comp (e₂.hom.comp e₁.hom) =
          e₁.inv.comp ((e₂.inv.comp e₂.hom).comp e₁.hom) := by
        simp [Hom.comp_assoc]
      have hb : e₁.inv.comp ((Hom.id C₂).comp e₁.hom) = e₁.inv.comp e₁.hom := by
        simp
      rw [ha, ← hb]
      exact (e₂.leftInv.compRight e₁.hom).compLeft e₁.inv
    exact h1.trans e₁.leftInv
  rightInv := by
    have h1 : Homotopy ((e₂.hom.comp e₁.hom).comp (e₁.inv.comp e₂.inv))
        (e₂.hom.comp e₂.inv) := by
      have ha : (e₂.hom.comp e₁.hom).comp (e₁.inv.comp e₂.inv) =
          e₂.hom.comp ((e₁.hom.comp e₁.inv).comp e₂.inv) := by
        simp [Hom.comp_assoc]
      have hb : e₂.hom.comp ((Hom.id C₂).comp e₂.inv) = e₂.hom.comp e₂.inv := by
        simp
      rw [ha, ← hb]
      exact (e₁.rightInv.compRight e₂.inv).compLeft e₂.hom
    exact h1.trans e₂.rightInv

/-! ### The zero complex and the elementary complexes -/

/-- The zero complex, with empty basis. -/
@[expose] def zeroComplex : GradedFreePolyComplex K where
  Basis := PEmpty
  hDeg := PEmpty.elim
  qDeg := PEmpty.elim
  aDeg := PEmpty.elim
  d := 0
  d_hDeg b₂ := PEmpty.elim b₂
  d_homog b₂ := PEmpty.elim b₂
  d_sq := by
    ext b₂
    exact PEmpty.elim b₂

/-- The complex `0 → K[β] → 0` with its generator in tridegree `(s, q, a)`. -/
@[expose] def elemZero (s q a : ℤ) : GradedFreePolyComplex K where
  Basis := Unit
  hDeg _ := s
  qDeg _ := q
  aDeg _ := a
  d := 0
  d_hDeg _ _ h := (h rfl).elim
  d_homog _ _ := isHomogEntry_zero q a q a
  d_sq := by simp

/-- The complex `0 → K[β] --β^k--> K[β] → 0`, with the generator `false` of the source in
tridegree `(s, q, a)` and the generator `true` of the target in tridegree
`(s + 1, q, a - 2 k)`. -/
@[expose] def elemStep (s q a : ℤ) (k : ℕ) : GradedFreePolyComplex K where
  Basis := Bool
  hDeg b := bif b then s + 1 else s
  qDeg _ := q
  aDeg b := bif b then a - 2 * (k : ℤ) else a
  d := Matrix.of fun b₂ b₁ => if b₂ = true ∧ b₁ = false then X ^ k else 0
  d_hDeg b₂ b₁ h := by
    cases b₂ <;> cases b₁ <;> simp at h ⊢
  d_homog b₂ b₁ := by
    cases b₂ <;> cases b₁
    · simpa using isHomogEntry_zero (K := K) q a q a
    · simpa using isHomogEntry_zero (K := K) q (a - 2 * k) q a
    · simpa using isHomogEntry_X_pow (K := K) k rfl (by omega : a = a - 2 * (k : ℤ) + 2 * k)
    · simpa using isHomogEntry_zero (K := K) q (a - 2 * k) q (a - 2 * k)
  d_sq := by
    apply Matrix.ext
    intro b₂ b₁
    rw [Matrix.mul_apply, Fintype.sum_bool]
    cases b₂ <;> cases b₁ <;> simp

/-! ### Direct sums -/

/-- A nonzero entry of a block diagonal matrix lies in one of the two diagonal blocks. -/
private theorem fromBlocks_diag_ne_zero {X₁ X₂ Y₁ Y₂ : Type}
    {M : Matrix X₁ Y₁ K[X]} {N : Matrix X₂ Y₂ K[X]} {x : X₁ ⊕ X₂} {y : Y₁ ⊕ Y₂}
    (h : Matrix.fromBlocks M 0 0 N x y ≠ 0) :
    (∃ x₁ y₁, x = Sum.inl x₁ ∧ y = Sum.inl y₁ ∧ M x₁ y₁ ≠ 0) ∨
      (∃ x₂ y₂, x = Sum.inr x₂ ∧ y = Sum.inr y₂ ∧ N x₂ y₂ ≠ 0) := by
  rcases x with x | x <;> rcases y with y | y
  · exact Or.inl ⟨x, y, rfl, rfl, h⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact Or.inr ⟨x, y, rfl, rfl, h⟩

/-- A block diagonal matrix has homogeneous entries when its two diagonal blocks do. -/
private theorem isHomogEntry_fromBlocks_diag {X₁ X₂ Y₁ Y₂ : Type}
    {qX₁ aX₁ : X₁ → ℤ} {qX₂ aX₂ : X₂ → ℤ} {qY₁ aY₁ : Y₁ → ℤ} {qY₂ aY₂ : Y₂ → ℤ}
    {M : Matrix X₁ Y₁ K[X]} {N : Matrix X₂ Y₂ K[X]}
    (hM : ∀ x y, IsHomogEntry (qY₁ y) (aY₁ y) (qX₁ x) (aX₁ x) (M x y))
    (hN : ∀ x y, IsHomogEntry (qY₂ y) (aY₂ y) (qX₂ x) (aX₂ x) (N x y))
    (x : X₁ ⊕ X₂) (y : Y₁ ⊕ Y₂) :
    IsHomogEntry (Sum.elim qY₁ qY₂ y) (Sum.elim aY₁ aY₂ y) (Sum.elim qX₁ qX₂ x)
      (Sum.elim aX₁ aX₂ x) (Matrix.fromBlocks M 0 0 N x y) := by
  rcases x with x | x <;> rcases y with y | y
  · exact hM x y
  · exact isHomogEntry_zero _ _ _ _
  · exact isHomogEntry_zero _ _ _ _
  · exact hN x y

/-- The direct sum `C₁ ⊕ C₂`, with block diagonal differential. -/
@[expose] def directSum (C₁ C₂ : GradedFreePolyComplex K) : GradedFreePolyComplex K where
  Basis := C₁.Basis ⊕ C₂.Basis
  hDeg := Sum.elim C₁.hDeg C₂.hDeg
  qDeg := Sum.elim C₁.qDeg C₂.qDeg
  aDeg := Sum.elim C₁.aDeg C₂.aDeg
  d := Matrix.fromBlocks C₁.d 0 0 C₂.d
  d_hDeg b₂ b₁ h := by
    obtain ⟨b₂, b₁, rfl, rfl, h⟩ | ⟨b₂, b₁, rfl, rfl, h⟩ := fromBlocks_diag_ne_zero h
    · exact C₁.d_hDeg b₂ b₁ h
    · exact C₂.d_hDeg b₂ b₁ h
  d_homog b₂ b₁ := by
    exact isHomogEntry_fromBlocks_diag C₁.d_homog C₂.d_homog b₂ b₁
  d_sq := by
    rw [Matrix.fromBlocks_multiply]
    simp [C₁.d_sq, C₂.d_sq, Matrix.fromBlocks_zero]

/-- The direct sum `f₁ ⊕ f₂` of two graded chain maps, with block diagonal matrix. -/
def Hom.directSum {C₁ C₂ D₁ D₂ : GradedFreePolyComplex K}
    (f₁ : Hom C₁ D₁) (f₂ : Hom C₂ D₂) : Hom (C₁.directSum C₂) (D₁.directSum D₂) where
  mat := Matrix.fromBlocks f₁.mat 0 0 f₂.mat
  hDeg_eq b₂ b₁ h := by
    obtain ⟨b₂, b₁, rfl, rfl, h⟩ | ⟨b₂, b₁, rfl, rfl, h⟩ := fromBlocks_diag_ne_zero h
    · exact f₁.hDeg_eq b₂ b₁ h
    · exact f₂.hDeg_eq b₂ b₁ h
  homog := isHomogEntry_fromBlocks_diag f₁.homog f₂.homog
  comm := by
    -- Unfold the differentials of the direct sums and the matrix of `f₁ ⊕ f₂` to block form.
    change Matrix.fromBlocks D₁.d 0 0 D₂.d * Matrix.fromBlocks f₁.mat 0 0 f₂.mat =
      Matrix.fromBlocks f₁.mat 0 0 f₂.mat * Matrix.fromBlocks C₁.d 0 0 C₂.d
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [f₁.comm, f₂.comm]

/-- Direct sums of chain maps compose blockwise. -/
private theorem Hom.directSum_comp {C₁ C₂ D₁ D₂ E₁ E₂ : GradedFreePolyComplex K}
    (g₁ : Hom D₁ E₁) (g₂ : Hom D₂ E₂) (f₁ : Hom C₁ D₁) (f₂ : Hom C₂ D₂) :
    (g₁.directSum g₂).comp (f₁.directSum f₂) = (g₁.comp f₁).directSum (g₂.comp f₂) := by
  apply Hom.ext
  -- Unfold the matrices of both sides to block form.
  change Matrix.fromBlocks g₁.mat 0 0 g₂.mat * Matrix.fromBlocks f₁.mat 0 0 f₂.mat =
    Matrix.fromBlocks (g₁.mat * f₁.mat) 0 0 (g₂.mat * f₂.mat)
  rw [Matrix.fromBlocks_multiply]
  simp

/-- The direct sum of two identity maps is the identity map of the direct sum. -/
private theorem Hom.directSum_id (C₁ C₂ : GradedFreePolyComplex K) :
    (Hom.id C₁).directSum (Hom.id C₂) = Hom.id (C₁.directSum C₂) := by
  apply Hom.ext
  -- Unfold the matrices of both sides: a block diagonal matrix and an identity matrix.
  change Matrix.fromBlocks 1 0 0 1 =
    (1 : Matrix (C₁.Basis ⊕ C₂.Basis) (C₁.Basis ⊕ C₂.Basis) K[X])
  exact Matrix.fromBlocks_one

/-- The direct sum of two isomorphisms. -/
def Iso.directSum {C₁ C₂ D₁ D₂ : GradedFreePolyComplex K}
    (e₁ : Iso C₁ D₁) (e₂ : Iso C₂ D₂) : Iso (C₁.directSum C₂) (D₁.directSum D₂) where
  hom := e₁.hom.directSum e₂.hom
  inv := e₁.inv.directSum e₂.inv
  inv_comp_hom := by
    rw [Hom.directSum_comp, e₁.inv_comp_hom, e₂.inv_comp_hom, Hom.directSum_id]
  hom_comp_inv := by
    rw [Hom.directSum_comp, e₁.hom_comp_inv, e₂.hom_comp_inv, Hom.directSum_id]

/-- The direct sum of two chain homotopies, with block diagonal matrix. -/
def Homotopy.directSum {C₁ C₂ D₁ D₂ : GradedFreePolyComplex K}
    {f₁ g₁ : Hom C₁ D₁} {f₂ g₂ : Hom C₂ D₂}
    (h₁ : Homotopy f₁ g₁) (h₂ : Homotopy f₂ g₂) :
    Homotopy (f₁.directSum f₂) (g₁.directSum g₂) where
  mat := Matrix.fromBlocks h₁.mat 0 0 h₂.mat
  hDeg_eq b₂ b₁ hne := by
    obtain ⟨b₂, b₁, rfl, rfl, hne⟩ | ⟨b₂, b₁, rfl, rfl, hne⟩ := fromBlocks_diag_ne_zero hne
    · exact h₁.hDeg_eq b₂ b₁ hne
    · exact h₂.hDeg_eq b₂ b₁ hne
  homog := isHomogEntry_fromBlocks_diag h₁.homog h₂.homog
  eq_diff := by
    -- Unfold the differentials and all four matrices to block form.
    change Matrix.fromBlocks f₁.mat 0 0 f₂.mat - Matrix.fromBlocks g₁.mat 0 0 g₂.mat =
      Matrix.fromBlocks D₁.d 0 0 D₂.d * Matrix.fromBlocks h₁.mat 0 0 h₂.mat +
      Matrix.fromBlocks h₁.mat 0 0 h₂.mat * Matrix.fromBlocks C₁.d 0 0 C₂.d
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    -- Compare the four blocks: the diagonal ones are the relations for `h₁` and `h₂`.
    apply Matrix.ext
    rintro (b₂ | b₂) (b₁ | b₁)
    · simpa [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁] using
        congrFun (congrFun h₁.eq_diff b₂) b₁
    · simp [Matrix.sub_apply, Matrix.fromBlocks_apply₁₂]
    · simp [Matrix.sub_apply, Matrix.fromBlocks_apply₂₁]
    · simpa [Matrix.sub_apply, Matrix.fromBlocks_apply₂₂] using
        congrFun (congrFun h₂.eq_diff b₂) b₁

/-- The direct sum of two homotopy equivalences. -/
def HomotopyEquiv.directSum {C₁ C₂ D₁ D₂ : GradedFreePolyComplex K}
    (e₁ : HomotopyEquiv C₁ D₁) (e₂ : HomotopyEquiv C₂ D₂) :
    HomotopyEquiv (C₁.directSum C₂) (D₁.directSum D₂) where
  hom := e₁.hom.directSum e₂.hom
  inv := e₁.inv.directSum e₂.inv
  leftInv := by
    rw [Hom.directSum_comp, ← Hom.directSum_id]
    exact e₁.leftInv.directSum e₂.leftInv
  rightInv := by
    rw [Hom.directSum_comp, ← Hom.directSum_id]
    exact e₁.rightInv.directSum e₂.rightInv

/-- The direct sum of a finite family of complexes. Its basis is the disjoint union of the
bases, and its differential is block diagonal. -/
@[expose] def directSumFamily {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → GradedFreePolyComplex K) : GradedFreePolyComplex K where
  Basis := Σ i : ι, (F i).Basis
  hDeg p := (F p.fst).hDeg p.snd
  qDeg p := (F p.fst).qDeg p.snd
  aDeg p := (F p.fst).aDeg p.snd
  d := Matrix.of fun p₂ p₁ =>
    if h : p₂.fst = p₁.fst then (F p₁.fst).d (h ▸ p₂.snd) p₁.snd else 0
  d_hDeg p₂ p₁ hne := by
    rcases p₂ with ⟨i₂, b₂⟩
    rcases p₁ with ⟨i₁, b₁⟩
    dsimp only [Matrix.of_apply] at hne ⊢
    split_ifs at hne with h
    · subst h
      exact (F i₂).d_hDeg b₂ b₁ hne
    · exact (hne rfl).elim
  d_homog p₂ p₁ := by
    rcases p₂ with ⟨i₂, b₂⟩
    rcases p₁ with ⟨i₁, b₁⟩
    dsimp only [Matrix.of_apply]
    split_ifs with h
    · subst h
      exact (F i₂).d_homog b₂ b₁
    · exact isHomogEntry_zero _ _ _ _
  d_sq := by
    apply Matrix.ext
    intro ⟨i₃, b₃⟩ ⟨i₁, b₁⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [Matrix.of_apply, Matrix.zero_apply]
    by_cases h13 : i₃ = i₁
    · -- Within one summand only the middle index `i₂ = i₃` contributes, and there the sum is
      -- an entry of `(F i₃).d * (F i₃).d = 0`.
      subst h13
      rw [Finset.sum_eq_single i₃]
      · simp only [↓reduceDIte]
        simpa [Matrix.mul_apply] using congrFun (congrFun (F i₃).d_sq b₃) b₁
      · intro i₂ _ hi₂
        have hne : i₃ ≠ i₂ := hi₂.symm
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · -- Between different summands every term vanishes.
      apply Finset.sum_eq_zero
      intro i₂ _
      apply Finset.sum_eq_zero
      intro b₂ _
      by_cases h1 : i₃ = i₂
      · subst h1
        simp [h13]
      · simp [h1]

/-! ### Normal form complexes -/

/-- A label for an elementary summand of Lemma 1.2: `zero s q a` stands for `0 → K[β] → 0` in
tridegree `(s, q, a)`, and `step s q a k` stands for `0 → K[β] --β^k--> K[β] → 0` from tridegree
`(s, q, a)` to tridegree `(s + 1, q, a - 2 k)`. -/
inductive ElemSummand where
  | zero (s q a : ℤ) : ElemSummand
  | step (s q a : ℤ) (k : ℕ) : ElemSummand
  deriving DecidableEq, Repr

/-- The elementary complex named by an `ElemSummand`. -/
@[expose] def ElemSummand.toComplex (e : ElemSummand) : GradedFreePolyComplex K :=
  match e with
  | .zero s q a => elemZero s q a
  | .step s q a k => elemStep s q a k

/-- The direct sum of the elementary complexes named by a list `L`. By Lemma 1.2 every triply
graded complex of free `K[β]`-modules is isomorphic to a complex of this form. -/
@[expose] def normalFormComplex (L : List ElemSummand) : GradedFreePolyComplex K :=
  directSumFamily (K := K) (fun i : Fin L.length => (L.get i).toComplex)

/-- A list of elementary summands is reduced when every `step` summand has `k > 0`, that is,
when it has no contractible summand `0 → K[β] --1--> K[β] → 0`. -/
@[expose] def IsReducedNormalForm (L : List ElemSummand) : Prop :=
  ∀ e ∈ L, match e with
    | .zero _ _ _ => True
    | .step _ _ _ k => 0 < k

/-- The multiplicity in `L` of the summand `0 → K[β] → 0` in tridegree `(s, q, a)`. -/
@[expose] def normalFormZeroCount (L : List ElemSummand) (s q a : ℤ) : ℕ :=
  L.count (ElemSummand.zero s q a)

/-- The multiplicity in `L` of the summand `0 → K[β] --β^k--> K[β] → 0` starting in tridegree
`(s, q, a)`. -/
@[expose] def normalFormStepCount (L : List ElemSummand) (k : ℕ) (s q a : ℤ) : ℕ :=
  L.count (ElemSummand.step s q a k)

/-- The normal form complex of the empty list is the zero complex. -/
def normalFormComplexNilIso : Iso (normalFormComplex (K := K) []) zeroComplex where
  hom := {
    mat := Matrix.of fun b₂ _ => PEmpty.elim b₂
    hDeg_eq := fun b₂ _ => PEmpty.elim b₂
    homog := fun b₂ _ => PEmpty.elim b₂
    comm := by apply Matrix.ext; intro b₂; exact PEmpty.elim b₂
  }
  inv := {
    mat := Matrix.of fun b₂ _ => Fin.elim0 b₂.fst
    hDeg_eq := fun b₂ _ => Fin.elim0 b₂.fst
    homog := fun b₂ _ => Fin.elim0 b₂.fst
    comm := by apply Matrix.ext; intro b₂; exact Fin.elim0 b₂.fst
  }
  inv_comp_hom := by apply Hom.ext; apply Matrix.ext; intro b₂; exact Fin.elim0 b₂.fst
  hom_comp_inv := by apply Hom.ext; apply Matrix.ext; intro b₂; exact PEmpty.elim b₂

/-- A bijection `e` between the bases of two complexes that preserves the three gradings and
the entries of the differentials is an isomorphism of complexes. Its matrix is the permutation
matrix of `e`. -/
def isoOfBasisEquiv {C₁ C₂ : GradedFreePolyComplex K} (e : C₁.Basis ≃ C₂.Basis)
    (hh : ∀ b, C₂.hDeg (e b) = C₁.hDeg b)
    (hq : ∀ b, C₂.qDeg (e b) = C₁.qDeg b)
    (ha : ∀ b, C₂.aDeg (e b) = C₁.aDeg b)
    (hd : ∀ b₂ b₁, C₂.d (e b₂) (e b₁) = C₁.d b₂ b₁) : Iso C₁ C₂ where
  hom := {
    mat := Matrix.of fun b₂ b₁ => if b₂ = e b₁ then 1 else 0
    hDeg_eq := fun b₂ b₁ h => by
      dsimp only [Matrix.of_apply] at h
      split_ifs at h with hEq
      · subst hEq
        exact hh b₁
      · exact (h rfl).elim
    homog := fun b₂ b₁ => by
      dsimp only [Matrix.of_apply]
      split_ifs with hEq
      · subst hEq
        exact isHomogEntry_one_of_eq (hq b₁).symm (ha b₁).symm
      · exact isHomogEntry_zero _ _ _ _
    comm := by
      -- Entry `(e b₂, b₁)` of both sides is `C₂.d (e b₂) (e b₁) = C₁.d b₂ b₁`.
      apply Matrix.ext
      intro b₂ b₁
      obtain ⟨b₂, rfl⟩ := e.surjective b₂
      simpa [Matrix.mul_apply] using hd b₂ b₁
  }
  inv := {
    mat := Matrix.of fun b₁ b₂ => if e b₁ = b₂ then 1 else 0
    hDeg_eq := fun b₁ b₂ h => by
      dsimp only [Matrix.of_apply] at h
      split_ifs at h with hEq
      · subst hEq
        exact (hh b₁).symm
      · exact (h rfl).elim
    homog := fun b₁ b₂ => by
      dsimp only [Matrix.of_apply]
      split_ifs with hEq
      · subst hEq
        exact isHomogEntry_one_of_eq (hq b₁) (ha b₁)
      · exact isHomogEntry_zero _ _ _ _
    comm := by
      -- Entry `(b₁, e b₂)` of both sides is `C₁.d b₁ b₂ = C₂.d (e b₁) (e b₂)`.
      apply Matrix.ext
      intro b₁ b₂
      obtain ⟨b₂, rfl⟩ := e.surjective b₂
      simpa [Matrix.mul_apply] using (hd b₁ b₂).symm
  }
  inv_comp_hom := by
    apply Hom.ext
    apply Matrix.ext
    intro b₂ b₁
    dsimp only [Hom.comp, Hom.id]
    rw [Matrix.mul_apply]
    simp [Matrix.one_apply, eq_comm]
  hom_comp_inv := by
    apply Hom.ext
    apply Matrix.ext
    intro b₂ b₁
    obtain ⟨b₁, rfl⟩ := e.surjective b₁
    dsimp only [Hom.comp, Hom.id]
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, e.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]

/-- The normal form complex of `e :: L` is the direct sum of the elementary complex of `e` and
the normal form complex of `L`. The isomorphism reindexes the basis: the summand with index `0`
goes to the left summand, and the summand with index `j + 1` goes to the summand with index
`j` on the right. -/
def normalFormComplexConsIso (e : ElemSummand) (L : List ElemSummand) :
    Iso (normalFormComplex (K := K) (e :: L)) (e.toComplex.directSum (normalFormComplex L)) :=
  isoOfBasisEquiv
    { toFun := fun ⟨i, b⟩ =>
        Fin.cases (motive := fun i => (((e :: L).get i).toComplex (K := K)).Basis →
            (e.toComplex (K := K)).Basis ⊕ (normalFormComplex (K := K) L).Basis)
          (fun b => Sum.inl b)
          (fun j b => Sum.inr ⟨j, b⟩) i b
      invFun := Sum.elim (fun b => ⟨0, b⟩) (fun ⟨j, b⟩ => ⟨j.succ, b⟩)
      left_inv := fun ⟨i, b⟩ => by
        induction i using Fin.cases <;> rfl
      right_inv := fun x => by
        rcases x with b | ⟨j, b⟩ <;> rfl }
    (fun ⟨i, b⟩ => by induction i using Fin.cases <;> rfl)
    (fun ⟨i, b⟩ => by induction i using Fin.cases <;> rfl)
    (fun ⟨i, b⟩ => by induction i using Fin.cases <;> rfl)
    (fun ⟨i₂, b₂⟩ ⟨i₁, b₁⟩ => by
      -- Compare the entries of the two differentials in each of the four blocks.
      induction i₂ using Fin.cases with
      | zero =>
        induction i₁ using Fin.cases with
        | zero => rfl
        | succ j₁ =>
          -- Unfold the entry: it lies in an off-diagonal block on both sides.
          change (0 : K[X]) =
            if h : (0 : Fin (e :: L).length) = j₁.succ then
              ((e :: L).get j₁.succ).toComplex.d (h ▸ b₂) b₁
            else 0
          rw [dite_eq_right (Fin.succ_ne_zero j₁).symm]
      | succ j₂ =>
        induction i₁ using Fin.cases with
        | zero =>
          -- Unfold the entry: it lies in an off-diagonal block on both sides.
          change (0 : K[X]) =
            if h : j₂.succ = (0 : Fin (e :: L).length) then
              ((e :: L).get 0).toComplex.d (h ▸ b₂) b₁
            else 0
          rw [dite_eq_right (Fin.succ_ne_zero j₂)]
        | succ j₁ =>
          -- Unfold the entry: both sides are entries of the differential of the tail.
          change (if h : j₂ = j₁ then (L.get j₁).toComplex.d (h ▸ b₂) b₁ else 0) =
            (if h : j₂.succ = j₁.succ then ((e :: L).get j₁.succ).toComplex.d (h ▸ b₂) b₁ else 0)
          by_cases h : j₂ = j₁
          · subst h; simp
          · have hs : j₂.succ ≠ j₁.succ := fun hs => h (Fin.succ_injective _ hs)
            simp [h, hs])

/-- The direct sum of the zero complex and `C` is isomorphic to `C`. -/
def zeroDirectSumIso (C : GradedFreePolyComplex K) : Iso (zeroComplex.directSum C) C :=
  isoOfBasisEquiv
    (Equiv.emptySum PEmpty C.Basis)
    (fun b => by cases b with | inl h => exact PEmpty.elim h | inr _ => rfl)
    (fun b => by cases b with | inl h => exact PEmpty.elim h | inr _ => rfl)
    (fun b => by cases b with | inl h => exact PEmpty.elim h | inr _ => rfl)
    (fun b₂ b₁ => by
      cases b₂ with
      | inl h => exact PEmpty.elim h
      | inr b₂ =>
        cases b₁ with
        | inl h => exact PEmpty.elim h
        | inr b₁ => rfl)

/-- The complex `0 → K[β] --1--> K[β] → 0` is contractible. The contracting homotopy sends the
generator of the target to minus the generator of the source. -/
def elemStepZeroContractible (s q a : ℤ) :
    HomotopyEquiv (elemStep (K := K) s q a 0) zeroComplex where
  hom := {
    mat := Matrix.of fun b₂ _ => PEmpty.elim b₂
    hDeg_eq := fun b₂ _ => PEmpty.elim b₂
    homog := fun b₂ _ => PEmpty.elim b₂
    comm := by apply Matrix.ext; intro b₂; exact PEmpty.elim b₂
  }
  inv := {
    mat := Matrix.of fun _ b₁ => PEmpty.elim b₁
    hDeg_eq := fun _ b₁ => PEmpty.elim b₁
    homog := fun _ b₁ => PEmpty.elim b₁
    comm := by apply Matrix.ext; intro _ b₁; exact PEmpty.elim b₁
  }
  leftInv := {
    mat := Matrix.of fun (b₂ b₁ : Bool) => match b₂, b₁ with
      | false, true => (-1 : K[X])
      | _, _ => 0
    hDeg_eq := fun (b₂ b₁ : Bool) hne => by
      cases b₂ <;> cases b₁
      · exact (hne rfl).elim
      · -- Unfold the homological degrees of the two generators of `elemStep`.
        change s = s + 1 - 1
        omega
      · exact (hne rfl).elim
      · exact (hne rfl).elim
    homog := fun (b₂ b₁ : Bool) => by
      cases b₂ <;> cases b₁
      · exact isHomogEntry_zero (K := K) q a q a
      · exact (isHomogEntry_one_of_eq (K := K) (q₁ := q) (a₁ := a - 2 * (0 : ℕ))
          (q₂ := q) (a₂ := a) rfl (by omega)).neg
      · exact isHomogEntry_zero (K := K) q a q (a - 2 * (0 : ℕ))
      · exact isHomogEntry_zero (K := K) q (a - 2 * (0 : ℕ)) q (a - 2 * (0 : ℕ))
    eq_diff := by
      let m1 : Matrix Bool PEmpty K[X] := Matrix.of fun _ b₁ => PEmpty.elim b₁
      let m2 : Matrix PEmpty Bool K[X] := Matrix.of fun b₂ _ => PEmpty.elim b₂
      let hM : Matrix Bool Bool K[X] := Matrix.of fun b₂ b₁ => match b₂, b₁ with
        | false, true => (-1 : K[X])
        | _, _ => 0
      let dM : Matrix Bool Bool K[X] :=
        Matrix.of fun b₂ b₁ => if b₂ = true ∧ b₁ = false then (1 : K[X]) else 0
      -- Unfold the homotopy relation: both composites through the zero complex vanish.
      change m1 * m2 - (1 : Matrix Bool Bool K[X]) = dM * hM + hM * dM
      apply Matrix.ext
      intro b₂ b₁
      rw [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fintype.sum_empty, Fintype.sum_bool, Fintype.sum_bool]
      cases b₂ <;> cases b₁ <;> simp [hM, dM]
  }
  rightInv := {
    mat := Matrix.of fun b₂ _ => PEmpty.elim b₂
    hDeg_eq := fun b₂ _ => PEmpty.elim b₂
    homog := fun b₂ _ => PEmpty.elim b₂
    eq_diff := by apply Matrix.ext; intro b₂; exact PEmpty.elim b₂
  }

/-! ### Conversion to Mathlib cochain complexes

Forgetting the quantum and annular gradings, a `GradedFreePolyComplex K` becomes a cochain
complex of `K[β]`-modules in the sense of Mathlib. In homological degree `s` it is the free
module on the basis elements of degree `s`, and its differential is the corresponding block of
the matrix `d`. -/

/-- The basis elements of `C` in homological degree `s`. -/
abbrev DegBasis (C : GradedFreePolyComplex K) (s : ℤ) : Type :=
  {b : C.Basis // C.hDeg b = s}

/-- The block of a matrix `M` with rows in homological degree `s₂` and columns in homological
degree `s₁`. -/
def blockMat {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ : ℤ) : Matrix (C₂.DegBasis s₂) (C₁.DegBasis s₁) K[X] :=
  Matrix.of fun b₂ b₁ => M b₂.val b₁.val

/-- A sum over the basis elements of homological degree `s` agrees with the sum over the whole
basis when the summand vanishes outside degree `s`. -/
private theorem sum_degBasis_eq {C : GradedFreePolyComplex K} (s : ℤ) (g : C.Basis → K[X])
    (hg : ∀ b : C.Basis, C.hDeg b ≠ s → g b = 0) :
    ∑ x : C.DegBasis s, g x.val = ∑ x : C.Basis, g x := by
  have h1 : ∑ x : C.DegBasis s, g x.val =
      ∑ x ∈ Finset.univ.filter (fun b : C.Basis => C.hDeg b = s), g x := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun b : C.Basis => C.hDeg b = s)
      (fun b => by simp)]
  rw [h1]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro b _ hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact hg b hb

/-- Blocks of a product. Suppose that every nonzero entry of `N` in a column of homological
degree `s₁` lies in a row of degree `s₂`. Then the block of `M * N` with rows in degree `s₃` and
columns in degree `s₁` is the product of the corresponding blocks of `M` and `N` through
degree `s₂`. -/
private theorem blockMat_mul_blockMat {C₁ C₂ C₃ : GradedFreePolyComplex K}
    (M : Matrix C₃.Basis C₂.Basis K[X]) (N : Matrix C₂.Basis C₁.Basis K[X]) (s₃ s₂ s₁ : ℤ)
    (hN : ∀ b₂ b₁, N b₂ b₁ ≠ 0 → C₁.hDeg b₁ = s₁ → C₂.hDeg b₂ = s₂) :
    blockMat M s₃ s₂ * blockMat N s₂ s₁ = blockMat (M * N) s₃ s₁ := by
  apply Matrix.ext
  intro c₃ c₁
  simp only [Matrix.mul_apply, blockMat, Matrix.of_apply]
  refine sum_degBasis_eq s₂ (fun b => M c₃.val b * N b c₁.val) fun b hb => ?_
  have h0 : N b c₁.val = 0 := by
    by_contra hne
    exact hb (hN b c₁.val hne c₁.property)
  rw [h0, mul_zero]

/-- Taking blocks is additive. -/
private theorem blockMat_add {C₁ C₂ : GradedFreePolyComplex K}
    (M N : Matrix C₂.Basis C₁.Basis K[X]) (s₂ s₁ : ℤ) :
    blockMat (M + N) s₂ s₁ = blockMat M s₂ s₁ + blockMat N s₂ s₁ :=
  rfl

/-- The entries of the differential in the columns of homological degree `s` lie in the rows of
degree `s + 1`. -/
private theorem d_hDeg_of_eq (C : GradedFreePolyComplex K) (s : ℤ) (b₂ b₁ : C.Basis)
    (hne : C.d b₂ b₁ ≠ 0) (hb : C.hDeg b₁ = s) : C.hDeg b₂ = s + 1 := by
  rw [C.d_hDeg b₂ b₁ hne, hb]

/-- The cochain complex of `K[β]`-modules underlying `C`, as a Mathlib
`CochainComplex (ModuleCat K[X]) ℤ`. -/
def toCochainComplex (C : GradedFreePolyComplex K) :
    CochainComplex (ModuleCat K[X]) ℤ where
  X s := ModuleCat.of K[X] (C.DegBasis s → K[X])
  d s t :=
    if s + 1 = t then
      ModuleCat.ofHom (Matrix.mulVecLin (blockMat C.d t s))
    else 0
  shape s t h := by
    have hne : s + 1 ≠ t := h
    simp [hne]
  d_comp_d' i j k hij hjk := by
    have hij' : i + 1 = j := hij
    have hjk' : j + 1 = k := hjk
    subst hij' hjk'
    -- The product of two consecutive blocks of `d` is a block of `d * d = 0`.
    have hzero : blockMat C.d (i + 1 + 1) (i + 1) * blockMat C.d (i + 1) i = 0 := by
      rw [blockMat_mul_blockMat C.d C.d (i + 1 + 1) (i + 1) i (C.d_hDeg_of_eq i), C.d_sq]
      rfl
    simp only [↓reduceIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext b₃
    -- Unfold the composite of the two linear maps to an iterated matrix-vector product.
    change (Matrix.mulVec (blockMat C.d (i + 1 + 1) (i + 1))
      (Matrix.mulVec (blockMat C.d (i + 1) i) v)) b₃ = 0
    rw [Matrix.mulVec_mulVec]
    simp [hzero]

/-- The morphism of Mathlib cochain complexes underlying a graded chain map. -/
def Hom.toCochainMap {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) :
    C₁.toCochainComplex ⟶ C₂.toCochainComplex where
  f s := ModuleCat.ofHom (Matrix.mulVecLin (blockMat f.mat s s))
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    subst hij'
    -- Both composites are blocks of `C₂.d * f.mat = f.mat * C₁.d`.
    have hmat : blockMat C₂.d (i + 1) i * blockMat f.mat i i =
        blockMat f.mat (i + 1) (i + 1) * blockMat C₁.d (i + 1) i := by
      rw [blockMat_mul_blockMat C₂.d f.mat (i + 1) i i
          fun b₂ b₁ hne hb => by rw [f.hDeg_eq b₂ b₁ hne, hb],
        blockMat_mul_blockMat f.mat C₁.d (i + 1) (i + 1) i (C₁.d_hDeg_of_eq i), f.comm]
    simp only [toCochainComplex, ↓reduceIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext b₂
    -- Unfold both composites of linear maps to iterated matrix-vector products.
    change (Matrix.mulVec (blockMat C₂.d (i + 1) i)
        (Matrix.mulVec (blockMat f.mat i i) v)) b₂ =
      (Matrix.mulVec (blockMat f.mat (i + 1) (i + 1))
        (Matrix.mulVec (blockMat C₁.d (i + 1) i) v)) b₂
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat]

/-- The Mathlib chain homotopy underlying a graded chain homotopy. -/
def Homotopy.toCochainHomotopy {C₁ C₂ : GradedFreePolyComplex K}
    {f g : Hom C₁ C₂} (h : Homotopy f g) :
    _root_.Homotopy f.toCochainMap g.toCochainMap where
  hom i j :=
    if j + 1 = i then
      ModuleCat.ofHom (Matrix.mulVecLin (blockMat h.mat j i))
    else 0
  zero i j hrel := by
    have hne : j + 1 ≠ i := hrel
    simp [hne]
  comm i := by
    -- The blocks of the relation `f - g = d h + h d` in homological degree `i`.
    have hmat : blockMat f.mat i i =
        blockMat h.mat i (i + 1) * blockMat C₁.d (i + 1) i +
          blockMat C₂.d i (i - 1) * blockMat h.mat (i - 1) i +
          blockMat g.mat i i := by
      rw [blockMat_mul_blockMat h.mat C₁.d i (i + 1) i (C₁.d_hDeg_of_eq i),
        blockMat_mul_blockMat C₂.d h.mat i (i - 1) i
          fun b₂ b₁ hne hb => by rw [h.hDeg_eq b₂ b₁ hne, hb],
        ← blockMat_add, ← blockMat_add]
      congr 1
      rw [add_comm (h.mat * C₁.d), ← h.eq_diff, sub_add_cancel]
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from by simp)]
    simp only [Hom.toCochainMap, toCochainComplex, sub_add_cancel, ↓reduceIte]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext b₂
    -- Unfold the homotopy relation on vectors to matrix-vector products.
    change (Matrix.mulVec (blockMat f.mat i i) v) b₂ =
      (Matrix.mulVec (blockMat h.mat i (i + 1))
          (Matrix.mulVec (blockMat C₁.d (i + 1) i) v)) b₂ +
        (Matrix.mulVec (blockMat C₂.d i (i - 1))
          (Matrix.mulVec (blockMat h.mat (i - 1) i) v)) b₂ +
        (Matrix.mulVec (blockMat g.mat i i) v) b₂
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.add_mulVec, Matrix.add_mulVec]
    rfl

end GradedFreePolyComplex

end Papers.arxiv_1505_04484
