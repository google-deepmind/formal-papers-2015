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

public import Papers.arxiv_1505_04484.NormalForm
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The homology of a complex of free graded `K[β]`-modules in each tridegree

Let `C` be a finite-rank triply graded complex of free `K[β]`-modules, as in Section 1 of Hunt,
Keese, Licata and Morrison, *Computing annular Khovanov homology* (`arXiv:1505.04484v1`). Since
`β` has tridegree `(0, 0, 2)`, the homogeneous elements of `C` of tridegree `(s, q, a)` are the
`K`-linear combinations of the monomials `β^d b`, where `b` is a basis element of tridegree
`(s, q, a - 2 d)`. They form a finite-dimensional vector space over `K`, the differential of `C`
restricts to a differential on these spaces, and multiplication by `β` maps tridegree `(s, q, a)`
to tridegree `(s, q, a + 2)`.

This module constructs the homology of `C` in each tridegree as a vector space over `K`, together
with multiplication by `β` on it. In other words it constructs the homology of `C` as a triply
graded `K[β]`-module, one graded piece at a time. The proof of Lemma 1.4 in `Uniqueness.lean`
reads the invariants `W_i` off this graded module. The differential raises the homological
degree, so the Lean names say `Cohom`.

## Main definitions

* `GradedFreePolyComplex.PieceIdx C s q a`: the basis elements `b` with a monomial `β^d b` of
  tridegree `(s, q, a)`.
* `GradedFreePolyComplex.Piece C s q a`: the space of homogeneous elements of tridegree
  `(s, q, a)`, as the space of functions on `PieceIdx C s q a`.
* `GradedFreePolyComplex.pieceMat` and `GradedFreePolyComplex.pieceLin`: the matrix over `K`, and
  the `K`-linear map, induced on these spaces by a homogeneous matrix over `K[β]`.
* `GradedFreePolyComplex.pieceD` and `GradedFreePolyComplex.pieceMulBeta`: the differential and
  multiplication by `β` on homogeneous elements.
* `GradedFreePolyComplex.Cohom C s q a`: the homology of `C` in tridegree `(s, q, a)`.
* `GradedFreePolyComplex.cohomMulBeta` and `GradedFreePolyComplex.cohomMulBetaPow`:
  multiplication by `β` and by `β^r` on homology.
* `GradedFreePolyComplex.Hom.cohomMap`: the map induced on homology by a chain map.
* `GradedFreePolyComplex.HomotopyEquiv.cohomEquiv`: the isomorphism induced on homology by a
  homotopy equivalence.

## Main results

* `GradedFreePolyComplex.pieceMat_mul`: passing to homogeneous elements is compatible with the
  product of homogeneous matrices.
* `GradedFreePolyComplex.Homotopy.cohomMap_eq`: homotopic chain maps induce the same map on
  homology.
* `GradedFreePolyComplex.HomotopyEquiv.cohomEquiv_cohomMulBeta` and
  `GradedFreePolyComplex.HomotopyEquiv.cohomEquiv_cohomMulBetaPow`: the isomorphism induced by a
  homotopy equivalence commutes with multiplication by `β` and by `β^r`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484.GradedFreePolyComplex

open Polynomial Matrix

section HomogeneousPiece

variable {K : Type} [CommRing K]

/-! ### Homogeneous elements and homogeneous matrices -/

/-- The basis elements `b` of `C` such that some monomial `β^d b` has tridegree `(s, q, a)`. -/
abbrev PieceIdx (C : GradedFreePolyComplex K) (s q a : ℤ) : Type :=
  {b : C.Basis // C.hDeg b = s ∧ C.qDeg b = q ∧ C.aDeg b ≤ a ∧ 2 ∣ (a - C.aDeg b)}

/-- The homogeneous elements of `C` of tridegree `(s, q, a)`, as a finite-dimensional vector
space over `K`: a function `v` stands for the sum of the monomials `v b β^d b`. -/
abbrev Piece (C : GradedFreePolyComplex K) (s q a : ℤ) : Type :=
  C.PieceIdx s q a → K

/-- The coefficient of `β^((a₁ - a₂) / 2)` in the matrix entry `M b₂ b₁`, where `a₁` and `a₂` are
the annular degrees of `b₁` and `b₂`. If the entry is homogeneous this is its only coefficient. -/
@[expose] def pieceEntry {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (b₂ : C₂.Basis) (b₁ : C₁.Basis) : K :=
  if C₂.aDeg b₂ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₂.aDeg b₂) then
    (M b₂ b₁).coeff ((C₁.aDeg b₁ - C₂.aDeg b₂) / 2).toNat
  else 0

/-- The matrix over `K` induced by a homogeneous matrix `M` over `K[β]`, from the homogeneous
elements of tridegree `(s₁, q, a)` to those of tridegree `(s₂, q, a)`. -/
@[expose] def pieceMat {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) : Matrix (C₂.PieceIdx s₂ q a) (C₁.PieceIdx s₁ q a) K :=
  Matrix.of fun b₂ b₁ => pieceEntry M b₂.val b₁.val

/-- The `K`-linear map induced by a homogeneous matrix `M` over `K[β]`, from the homogeneous
elements of tridegree `(s₁, q, a)` to those of tridegree `(s₂, q, a)`. -/
@[expose] def pieceLin {C₁ C₂ : GradedFreePolyComplex K} (M : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) : C₁.Piece s₁ q a →ₗ[K] C₂.Piece s₂ q a :=
  Matrix.mulVecLin (pieceMat M s₂ s₁ q a)

/-- A homogeneous matrix entry is the monomial with coefficient `pieceEntry`. -/
theorem coeff_eq_pieceEntry_of_homog {C₁ C₂ : GradedFreePolyComplex K}
    {M : Matrix C₂.Basis C₁.Basis K[X]}
    (hM : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (M b₂ b₁))
    (b₂ : C₂.Basis) (b₁ : C₁.Basis) :
    M b₂ b₁ = Polynomial.C (pieceEntry M b₂ b₁) *
      X ^ ((C₁.aDeg b₁ - C₂.aDeg b₂) / 2).toNat := by
  by_cases h0 : M b₂ b₁ = 0
  · simp [h0, pieceEntry]
  · have hdeg := (hM b₂ b₁).deg_of_ne_zero h0
    have hcond : C₂.aDeg b₂ ≤ C₁.aDeg b₁ ∧ 2 ∣ (C₁.aDeg b₁ - C₂.aDeg b₂) :=
      ⟨by omega, ⟨(M b₂ b₁).natDegree, by omega⟩⟩
    have hnat : ((C₁.aDeg b₁ - C₂.aDeg b₂) / 2).toNat = (M b₂ b₁).natDegree := by omega
    simp only [pieceEntry, hcond, hnat]
    exact (hM b₂ b₁).eq_C_mul_X_pow

/-- The coefficient of `β^((a₁ - a₂) / 2)` in `p`, and zero unless `a₁ - a₂` is even and
nonnegative. This is `pieceEntry` for a single polynomial. -/
private def monomialCoeff (a₁ a₂ : ℤ) (p : K[X]) : K :=
  if a₂ ≤ a₁ ∧ 2 ∣ (a₁ - a₂) then p.coeff ((a₁ - a₂) / 2).toNat else 0

private theorem pieceEntry_eq {C₁ C₂ : GradedFreePolyComplex K}
    (M : Matrix C₂.Basis C₁.Basis K[X]) (b₂ : C₂.Basis) (b₁ : C₁.Basis) :
    pieceEntry M b₂ b₁ = monomialCoeff (C₁.aDeg b₁) (C₂.aDeg b₂) (M b₂ b₁) :=
  rfl

private theorem monomialCoeff_zero (a₁ a₂ : ℤ) : monomialCoeff a₁ a₂ (0 : K[X]) = 0 := by
  simp [monomialCoeff]

private theorem monomialCoeff_of_not_le {a₁ a₂ : ℤ} (h : ¬a₂ ≤ a₁) (p : K[X]) :
    monomialCoeff a₁ a₂ p = 0 := by
  simp [monomialCoeff, h]

private theorem monomialCoeff_sum {ι : Type*} (t : Finset ι) (f : ι → K[X]) (a₁ a₂ : ℤ) :
    monomialCoeff a₁ a₂ (∑ i ∈ t, f i) = ∑ i ∈ t, monomialCoeff a₁ a₂ (f i) := by
  unfold monomialCoeff
  split_ifs
  · exact map_sum (Polynomial.lcoeff K _) f t
  · exact Finset.sum_const_zero.symm

private theorem monomialCoeff_eq_coeff {a₁ a₂ : ℤ} {d : ℕ} (h : a₁ = a₂ + 2 * (d : ℤ))
    (p : K[X]) : monomialCoeff a₁ a₂ p = p.coeff d := by
  have hc : a₂ ≤ a₁ ∧ 2 ∣ (a₁ - a₂) := ⟨by omega, ⟨d, by omega⟩⟩
  have hd : ((a₁ - a₂) / 2).toNat = d := by omega
  rw [monomialCoeff, hd]
  exact ite_eq_left hc

/-- For homogeneous polynomials the coefficient extracted by `monomialCoeff` is
multiplicative. -/
private theorem monomialCoeff_mul {q₁ a₁ q₂ a₂ q₃ a₃ : ℤ} {m n : K[X]}
    (hm : IsHomogEntry q₂ a₂ q₃ a₃ m) (hn : IsHomogEntry q₁ a₁ q₂ a₂ n) :
    monomialCoeff a₁ a₃ (m * n) = monomialCoeff a₂ a₃ m * monomialCoeff a₁ a₂ n := by
  by_cases hm0 : m = 0
  · rw [hm0, zero_mul, monomialCoeff_zero, monomialCoeff_zero, zero_mul]
  by_cases hn0 : n = 0
  · rw [hn0, mul_zero, monomialCoeff_zero, monomialCoeff_zero, mul_zero]
  -- Both are monomials, of degrees `m.natDegree` and `n.natDegree`.
  obtain ⟨-, hma⟩ := hm.deg_of_ne_zero hm0
  obtain ⟨-, hna⟩ := hn.deg_of_ne_zero hn0
  rw [monomialCoeff_eq_coeff hma, monomialCoeff_eq_coeff hna,
    monomialCoeff_eq_coeff (d := m.natDegree + n.natDegree) (by push_cast; omega)]
  exact Polynomial.coeff_mul_degree_add_degree m n

/-- Passing to homogeneous elements is compatible with the product of homogeneous matrices `M`
and `N`, where `N` maps homological degree `s₁` to `s₂` and `M` maps `s₂` to `s₃`. -/
theorem pieceMat_mul {C₁ C₂ C₃ : GradedFreePolyComplex K}
    {M : Matrix C₃.Basis C₂.Basis K[X]} {N : Matrix C₂.Basis C₁.Basis K[X]}
    (s₃ s₂ s₁ q a : ℤ)
    (_hM_h : ∀ b₃ b₂, M b₃ b₂ ≠ 0 → C₃.hDeg b₃ = C₂.hDeg b₂ + (s₃ - s₂))
    (hN_h : ∀ b₂ b₁, N b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁ + (s₂ - s₁))
    (hM_hom : ∀ b₃ b₂, IsHomogEntry (C₂.qDeg b₂) (C₂.aDeg b₂) (C₃.qDeg b₃) (C₃.aDeg b₃) (M b₃ b₂))
    (hN_hom : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (N b₂ b₁)) :
    pieceMat (C₁ := C₁) (C₂ := C₃) (M * N) s₃ s₁ q a =
      pieceMat M s₃ s₂ q a * pieceMat N s₂ s₁ q a := by
  refine Matrix.ext fun b₃ b₁ => ?_
  -- A basis element `x` of `C₂` contributes to the product only if `N x b₁ ≠ 0`, and then `x`
  -- has a monomial in tridegree `(s₂, q, a)` because `b₁` has one in tridegree `(s₁, q, a)`.
  have hsupp : ∀ x : C₂.Basis, pieceEntry M b₃.val x * pieceEntry N x b₁.val ≠ 0 →
      C₂.hDeg x = s₂ ∧ C₂.qDeg x = q ∧ C₂.aDeg x ≤ a ∧ 2 ∣ (a - C₂.aDeg x) := by
    intro x hx
    have hN0 : N x b₁.val ≠ 0 := by
      intro h0
      apply hx
      rw [pieceEntry_eq N, h0, monomialCoeff_zero, mul_zero]
    have hh := hN_h x b₁.val hN0
    obtain ⟨hq, ha⟩ := (hN_hom x b₁.val).deg_of_ne_zero hN0
    obtain ⟨hb_h, hb_q, hb_a, m, hm⟩ := b₁.property
    exact ⟨by omega, by omega, by omega, ⟨m + (N x b₁.val).natDegree, by omega⟩⟩
  calc pieceMat (M * N) s₃ s₁ q a b₃ b₁
      = monomialCoeff (C₁.aDeg b₁.val) (C₃.aDeg b₃.val) (∑ x, M b₃.val x * N x b₁.val) := by
        rw [← Matrix.mul_apply]
        rfl
    _ = ∑ x : C₂.Basis, pieceEntry M b₃.val x * pieceEntry N x b₁.val := by
        rw [monomialCoeff_sum]
        exact Finset.sum_congr rfl fun x _ =>
          monomialCoeff_mul (hM_hom b₃.val x) (hN_hom x b₁.val)
    _ = ∑ x ∈ Finset.univ.filter (fun x : C₂.Basis =>
          C₂.hDeg x = s₂ ∧ C₂.qDeg x = q ∧ C₂.aDeg x ≤ a ∧ 2 ∣ (a - C₂.aDeg x)),
          pieceEntry M b₃.val x * pieceEntry N x b₁.val :=
        (Finset.sum_filter_of_ne fun x _ hx => hsupp x hx).symm
    _ = ∑ x : C₂.PieceIdx s₂ q a, pieceEntry M b₃.val x.val * pieceEntry N x.val b₁.val :=
        Finset.sum_subtype _ (fun x => by simp) _
    _ = (pieceMat M s₃ s₂ q a * pieceMat N s₂ s₁ q a) b₃ b₁ := by
        rw [Matrix.mul_apply]
        rfl

/-- The identity matrix induces the identity matrix on homogeneous elements. -/
theorem pieceMat_one (C : GradedFreePolyComplex K) (s q a : ℤ) :
    pieceMat (C₁ := C) (C₂ := C) 1 s s q a = 1 := by
  apply Matrix.ext
  intro b₂ b₁
  dsimp only [pieceMat, Matrix.of_apply, pieceEntry]
  by_cases hEq : b₂ = b₁
  · subst hEq
    simp [Matrix.one_apply_eq]
  · have hval : b₂.val ≠ b₁.val := fun h => hEq (Subtype.ext h)
    simp [Matrix.one_apply_ne hEq, Matrix.one_apply_ne hval]

/-- Passing to homogeneous elements is additive. -/
theorem pieceMat_add {C₁ C₂ : GradedFreePolyComplex K} (M N : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) :
    pieceMat (M + N) s₂ s₁ q a = pieceMat M s₂ s₁ q a + pieceMat N s₂ s₁ q a := by
  apply Matrix.ext
  intro b₂ b₁
  dsimp only [pieceMat, Matrix.of_apply, Matrix.add_apply, pieceEntry]
  split_ifs <;> simp

/-- Passing to homogeneous elements is compatible with subtraction. -/
theorem pieceMat_sub {C₁ C₂ : GradedFreePolyComplex K} (M N : Matrix C₂.Basis C₁.Basis K[X])
    (s₂ s₁ q a : ℤ) :
    pieceMat (M - N) s₂ s₁ q a = pieceMat M s₂ s₁ q a - pieceMat N s₂ s₁ q a := by
  apply Matrix.ext
  intro b₂ b₁
  dsimp only [pieceMat, Matrix.of_apply, Matrix.sub_apply, pieceEntry]
  split_ifs <;> simp

/-! ### The induced linear maps -/

/-- The induced linear map in coordinates. -/
theorem pieceLin_apply {C₁ C₂ : GradedFreePolyComplex K}
    (M : Matrix C₂.Basis C₁.Basis K[X]) (s₂ s₁ q a : ℤ) (v : C₁.Piece s₁ q a)
    (b₂ : C₂.PieceIdx s₂ q a) :
    pieceLin M s₂ s₁ q a v b₂ = ∑ x : C₁.PieceIdx s₁ q a, pieceEntry M b₂.val x.val * v x :=
  rfl

private theorem pieceLin_zero {C₁ C₂ : GradedFreePolyComplex K} (s₂ s₁ q a : ℤ) :
    pieceLin (0 : Matrix C₂.Basis C₁.Basis K[X]) s₂ s₁ q a = 0 := by
  have h : pieceMat (0 : Matrix C₂.Basis C₁.Basis K[X]) s₂ s₁ q a = 0 :=
    Matrix.ext fun b₂ b₁ => by simp [pieceMat, pieceEntry]
  rw [pieceLin, h, Matrix.mulVecLin_zero]

private theorem pieceLin_one (C : GradedFreePolyComplex K) (s q a : ℤ) :
    pieceLin (C₁ := C) (C₂ := C) 1 s s q a = LinearMap.id := by
  rw [pieceLin, pieceMat_one, Matrix.mulVecLin_one]

private theorem pieceLin_add {C₁ C₂ : GradedFreePolyComplex K}
    (M N : Matrix C₂.Basis C₁.Basis K[X]) (s₂ s₁ q a : ℤ) :
    pieceLin (M + N) s₂ s₁ q a = pieceLin M s₂ s₁ q a + pieceLin N s₂ s₁ q a := by
  refine LinearMap.ext fun v => ?_
  simp only [pieceLin, LinearMap.add_apply, Matrix.mulVecLin_apply, pieceMat_add,
    Matrix.add_mulVec]

private theorem pieceLin_sub {C₁ C₂ : GradedFreePolyComplex K}
    (M N : Matrix C₂.Basis C₁.Basis K[X]) (s₂ s₁ q a : ℤ) :
    pieceLin (M - N) s₂ s₁ q a = pieceLin M s₂ s₁ q a - pieceLin N s₂ s₁ q a := by
  refine LinearMap.ext fun v => ?_
  simp only [pieceLin, LinearMap.sub_apply, Matrix.mulVecLin_apply, pieceMat_sub,
    Matrix.sub_mulVec]

/-- The linear form of `pieceMat_mul`: the map induced by a product of homogeneous matrices is
the composite of the induced maps. -/
private theorem pieceLin_comp {C₁ C₂ C₃ : GradedFreePolyComplex K}
    {M : Matrix C₃.Basis C₂.Basis K[X]} {N : Matrix C₂.Basis C₁.Basis K[X]}
    (s₃ s₂ s₁ q a : ℤ)
    (hM_h : ∀ b₃ b₂, M b₃ b₂ ≠ 0 → C₃.hDeg b₃ = C₂.hDeg b₂ + (s₃ - s₂))
    (hN_h : ∀ b₂ b₁, N b₂ b₁ ≠ 0 → C₂.hDeg b₂ = C₁.hDeg b₁ + (s₂ - s₁))
    (hM_hom : ∀ b₃ b₂, IsHomogEntry (C₂.qDeg b₂) (C₂.aDeg b₂) (C₃.qDeg b₃) (C₃.aDeg b₃) (M b₃ b₂))
    (hN_hom : ∀ b₂ b₁, IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (N b₂ b₁)) :
    (pieceLin M s₃ s₂ q a).comp (pieceLin N s₂ s₁ q a) =
      pieceLin (C₁ := C₁) (C₂ := C₃) (M * N) s₃ s₁ q a := by
  rw [pieceLin, pieceLin, pieceLin, pieceMat_mul s₃ s₂ s₁ q a hM_h hN_h hM_hom hN_hom,
    Matrix.mulVecLin_mul]

/-- The differential raises the homological degree by one. -/
private theorem d_hDeg_shift (C : GradedFreePolyComplex K) {s' s : ℤ} (h : s' = s + 1)
    (x y : C.Basis) (hne : C.d x y ≠ 0) : C.hDeg x = C.hDeg y + (s' - s) := by
  have := C.d_hDeg x y hne
  omega

/-- A chain map preserves the homological degree. -/
private theorem Hom.hDeg_shift {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (s : ℤ)
    (x : C₂.Basis) (y : C₁.Basis) (hne : f.mat x y ≠ 0) : C₂.hDeg x = C₁.hDeg y + (s - s) := by
  have := f.hDeg_eq x y hne
  omega

/-- A chain homotopy lowers the homological degree by one. -/
private theorem Homotopy.hDeg_shift {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) {s' s : ℤ} (hs : s' = s - 1) (x : C₂.Basis) (y : C₁.Basis)
    (hne : h.mat x y ≠ 0) : C₂.hDeg x = C₁.hDeg y + (s' - s) := by
  have := h.hDeg_eq x y hne
  omega

/-- The differential on homogeneous elements squares to zero. -/
private theorem pieceLin_d_comp_pieceLin_d (C : GradedFreePolyComplex K) {s₃ s₂ s₁ : ℤ}
    (h₃ : s₃ = s₂ + 1) (h₂ : s₂ = s₁ + 1) (q a : ℤ) :
    (pieceLin C.d s₃ s₂ q a).comp (pieceLin C.d s₂ s₁ q a) = 0 := by
  rw [pieceLin_comp s₃ s₂ s₁ q a (C.d_hDeg_shift h₃) (C.d_hDeg_shift h₂) C.d_homog C.d_homog,
    C.d_sq, pieceLin_zero]

/-- A chain map commutes with the differentials on homogeneous elements. -/
private theorem Hom.pieceLin_d_comp {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂)
    {s' s : ℤ} (h : s' = s + 1) (q a : ℤ) :
    (pieceLin C₂.d s' s q a).comp (pieceLin f.mat s s q a) =
      (pieceLin f.mat s' s' q a).comp (pieceLin C₁.d s' s q a) := by
  rw [pieceLin_comp s' s s q a (C₂.d_hDeg_shift h) (f.hDeg_shift s) C₂.d_homog f.homog,
    pieceLin_comp s' s' s q a (f.hDeg_shift s') (C₁.d_hDeg_shift h) f.homog C₁.d_homog, f.comm]

/-! ### The differential and multiplication by `β` on homogeneous elements -/

/-- The differential of `C` on homogeneous elements, from tridegree `(s, q, a)` to
`(s + 1, q, a)`. -/
@[expose] def pieceD (C : GradedFreePolyComplex K) (s q a : ℤ) :
    C.Piece s q a →ₗ[K] C.Piece (s + 1) q a :=
  pieceLin C.d (s + 1) s q a

/-- The differential of `C` on homogeneous elements, from tridegree `(s - 1, q, a)` to
`(s, q, a)`. -/
@[expose] def pieceDPrev (C : GradedFreePolyComplex K) (s q a : ℤ) :
    C.Piece (s - 1) q a →ₗ[K] C.Piece s q a :=
  pieceLin C.d s (s - 1) q a

/-- The differential on homogeneous elements squares to zero. -/
theorem pieceD_comp_pieceD (C : GradedFreePolyComplex K) (s q a : ℤ) :
    (C.pieceD (s + 1) q a).comp (C.pieceD s q a) = 0 :=
  C.pieceLin_d_comp_pieceLin_d rfl rfl q a

/-- The differential out of tridegree `(s, q, a)` vanishes on the image of the differential into
it. -/
theorem pieceD_comp_pieceDPrev (C : GradedFreePolyComplex K) (s q a : ℤ) :
    (C.pieceD s q a).comp (C.pieceDPrev s q a) = 0 :=
  C.pieceLin_d_comp_pieceLin_d rfl (by omega) q a

/-- Multiplication by `β` on homogeneous elements, from tridegree `(s, q, a)` to
`(s, q, a + 2)`: the monomial `β^d b` is sent to `β^(d + 1) b`. -/
@[expose] def pieceMulBeta (C : GradedFreePolyComplex K) (s q a : ℤ) :
    C.Piece s q a →ₗ[K] C.Piece s q (a + 2) where
  toFun v b :=
    if h : C.aDeg b.val ≤ a then
      v ⟨b.val, b.property.left, b.property.right.left, h, by
        rcases b.property.right.right.right with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩⟩
    else 0
  map_add' u v := by
    funext b
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext b
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- A basis element with a monomial `β^d b` in tridegree `(s, q, a)` has the monomial
`β^(d + 1) b` in tridegree `(s, q, a + 2)`. -/
private def pieceRaise {C : GradedFreePolyComplex K} {s q a : ℤ} (x : C.PieceIdx s q a) :
    C.PieceIdx s q (a + 2) :=
  ⟨x.val, x.property.left, x.property.right.left, by
    have := x.property.right.right.left
    omega, by
    obtain ⟨m, hm⟩ := x.property.right.right.right
    exact ⟨m + 1, by omega⟩⟩

private theorem pieceRaise_injective {C : GradedFreePolyComplex K} {s q a : ℤ} :
    Function.Injective (pieceRaise (C := C) (s := s) (q := q) (a := a)) := by
  intro x y h
  have hval : (pieceRaise x).val = (pieceRaise y).val := congrArg Subtype.val h
  exact Subtype.ext hval

/-- The monomials of tridegree `(s, q, a + 2)` divisible by `β` are those on a basis element of
annular degree at most `a`. -/
private theorem exists_pieceRaise_eq {C : GradedFreePolyComplex K} {s q a : ℤ}
    (b : C.PieceIdx s q (a + 2)) (h : C.aDeg b.val ≤ a) :
    ∃ x : C.PieceIdx s q a, pieceRaise x = b :=
  ⟨⟨b.val, b.property.left, b.property.right.left, h, by
    obtain ⟨m, hm⟩ := b.property.right.right.right
    exact ⟨m - 1, by omega⟩⟩, Subtype.ext rfl⟩

private theorem pieceMulBeta_pieceRaise {C : GradedFreePolyComplex K} {s q a : ℤ}
    (v : C.Piece s q a) (x : C.PieceIdx s q a) : C.pieceMulBeta s q a v (pieceRaise x) = v x :=
  dite_eq_left x.property.right.right.left

private theorem pieceMulBeta_of_not_le {C : GradedFreePolyComplex K} {s q a : ℤ}
    (v : C.Piece s q a) (b : C.PieceIdx s q (a + 2)) (h : ¬C.aDeg b.val ≤ a) :
    C.pieceMulBeta s q a v b = 0 :=
  dite_eq_right h

/-- Multiplication by `β` on homogeneous elements is injective. -/
theorem pieceMulBeta_injective (C : GradedFreePolyComplex K) (s q a : ℤ) :
    Function.Injective (C.pieceMulBeta s q a) := by
  intro u v h
  funext x
  rw [← pieceMulBeta_pieceRaise u x, h, pieceMulBeta_pieceRaise]

/-- Multiplication by `β` on homogeneous elements is surjective onto tridegree `(s, q, a + 2)`
if no basis element lies in that tridegree, that is, if every monomial of that tridegree is
divisible by `β`. -/
theorem pieceMulBeta_surjective (C : GradedFreePolyComplex K) (s q a : ℤ)
    (h : ∀ b : C.PieceIdx s q (a + 2), C.aDeg b.val ≤ a) :
    Function.Surjective (C.pieceMulBeta s q a) := by
  intro w
  refine ⟨fun x => w (pieceRaise x), funext fun b => ?_⟩
  obtain ⟨x, rfl⟩ := exists_pieceRaise_eq b (h b)
  rw [pieceMulBeta_pieceRaise]

/-- Multiplication by `β` commutes with the map induced by a homogeneous matrix. -/
theorem pieceMulBeta_comp_pieceLin {C₁ C₂ : GradedFreePolyComplex K}
    {M : Matrix C₂.Basis C₁.Basis K[X]}
    (s₂ s₁ q a : ℤ)
    (_hM_hom : ∀ b₂ b₁,
      IsHomogEntry (C₁.qDeg b₁) (C₁.aDeg b₁) (C₂.qDeg b₂) (C₂.aDeg b₂) (M b₂ b₁)) :
    (C₂.pieceMulBeta s₂ q a).comp (pieceLin M s₂ s₁ q a) =
      (pieceLin M s₂ s₁ q (a + 2)).comp (C₁.pieceMulBeta s₁ q a) := by
  refine LinearMap.ext fun v => funext fun b₂ => ?_
  -- The sum computing `M (β v)` runs over more basis elements than the sum computing `M v`, but
  -- `β v` vanishes on the additional ones.
  have hsum : ∑ x : C₁.PieceIdx s₁ q a, pieceEntry M b₂.val x.val * v x =
      pieceLin M s₂ s₁ q (a + 2) (C₁.pieceMulBeta s₁ q a v) b₂ := by
    rw [pieceLin_apply]
    refine Fintype.sum_of_injective pieceRaise pieceRaise_injective _ _ (fun y hy => ?_)
      (fun x => ?_)
    · have hya : ¬C₁.aDeg y.val ≤ a := fun h => hy (exists_pieceRaise_eq y h)
      rw [pieceMulBeta_of_not_le v y hya, mul_zero]
    · rw [pieceMulBeta_pieceRaise]
      rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hsum]
  by_cases hle : C₂.aDeg b₂.val ≤ a
  · obtain ⟨y, rfl⟩ := exists_pieceRaise_eq b₂ hle
    rw [pieceMulBeta_pieceRaise, pieceLin_apply]
    rfl
  · -- Here `β (M v)` vanishes at `b₂`, and no basis element in the sum has a nonzero entry
    -- to `b₂`, because its annular degree is too low.
    rw [pieceMulBeta_of_not_le _ b₂ hle]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    have hx := x.property.right.right.left
    have h0 : monomialCoeff (C₁.aDeg x.val) (C₂.aDeg b₂.val) (M b₂.val x.val) = 0 :=
      monomialCoeff_of_not_le (by omega) _
    rw [pieceEntry_eq, h0, zero_mul]

/-! ### Homology in a tridegree -/

/-- The cycles of tridegree `(s, q, a)`: the kernel of the differential on homogeneous
elements. -/
@[expose] def Cycles (C : GradedFreePolyComplex K) (s q a : ℤ) : Submodule K (C.Piece s q a) :=
  LinearMap.ker (C.pieceD s q a)

/-- The boundaries of tridegree `(s, q, a)`, as a subspace of the cycles. -/
@[expose] def BoundariesInCycles (C : GradedFreePolyComplex K) (s q a : ℤ) :
    Submodule K (C.Cycles s q a) :=
  (LinearMap.range (C.pieceDPrev s q a)).comap (C.Cycles s q a).subtype

/-- The homology of `C` in tridegree `(s, q, a)`, as a vector space over `K`: cycles modulo
boundaries. -/
@[expose] def Cohom (C : GradedFreePolyComplex K) (s q a : ℤ) : Type :=
  C.Cycles s q a ⧸ C.BoundariesInCycles s q a

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : AddCommGroup (C.Cohom s q a) :=
  inferInstanceAs (AddCommGroup (C.Cycles s q a ⧸ C.BoundariesInCycles s q a))

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : Module K (C.Cohom s q a) :=
  inferInstanceAs (Module K (C.Cycles s q a ⧸ C.BoundariesInCycles s q a))

/-- Every boundary is a cycle. -/
theorem range_pieceDPrev_le_ker_pieceD (C : GradedFreePolyComplex K) (s q a : ℤ) :
    LinearMap.range (C.pieceDPrev s q a) ≤ LinearMap.ker (C.pieceD s q a) := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  have hv := LinearMap.congr_fun (C.pieceD_comp_pieceDPrev s q a) v
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hv
  exact hv

/-- The map induced on homology by a linear map `φ` of homogeneous elements that commutes with
the differentials; `φ_prev` and `φ_next` are the same map in the neighbouring homological
degrees. -/
@[expose] def cohomLift {C₁ C₂ : GradedFreePolyComplex K} {s q a₁ a₂ : ℤ}
    (φ : C₁.Piece s q a₁ →ₗ[K] C₂.Piece s q a₂)
    (φ_prev : C₁.Piece (s - 1) q a₁ →ₗ[K] C₂.Piece (s - 1) q a₂)
    (φ_next : C₁.Piece (s + 1) q a₁ →ₗ[K] C₂.Piece (s + 1) q a₂)
    (hnext : (C₂.pieceD s q a₂).comp φ = φ_next.comp (C₁.pieceD s q a₁))
    (hprev : (C₂.pieceDPrev s q a₂).comp φ_prev = φ.comp (C₁.pieceDPrev s q a₁)) :
    C₁.Cohom s q a₁ →ₗ[K] C₂.Cohom s q a₂ :=
  Submodule.mapQ (C₁.BoundariesInCycles s q a₁) (C₂.BoundariesInCycles s q a₂)
    (LinearMap.codRestrict (C₂.Cycles s q a₂) (φ.comp (C₁.Cycles s q a₁).subtype) fun x => by
      rw [Cycles, LinearMap.mem_ker, LinearMap.comp_apply]
      have hx : C₁.pieceD s q a₁ x.val = 0 := x.property
      have := LinearMap.congr_fun hnext x.val
      simp only [LinearMap.comp_apply, hx, map_zero] at this
      exact this)
    (by
      rintro ⟨x, hx⟩ ⟨u, hu⟩
      rw [Submodule.mem_comap, BoundariesInCycles, Submodule.mem_comap]
      -- Unfold subtype coercion of the restricted cycle map on `⟨x, hx⟩`.
      change φ x ∈ LinearMap.range (C₂.pieceDPrev s q a₂)
      refine ⟨φ_prev u, ?_⟩
      have h1 := LinearMap.congr_fun hprev u
      simp only [LinearMap.comp_apply] at h1
      rw [h1, hu]
      rfl)

/-- The identification of the homology in two equal annular degrees. -/
@[expose] def cohomCast (C : GradedFreePolyComplex K) (s q : ℤ) {a₁ a₂ : ℤ} (h : a₁ = a₂) :
    C.Cohom s q a₁ ≃ₗ[K] C.Cohom s q a₂ := by
  subst h
  exact LinearEquiv.refl K _

/-! ### Multiplication by `β` and induced maps on homology -/

/-- Multiplication by `β` on homology, from tridegree `(s, q, a)` to `(s, q, a + 2)`. -/
@[expose] def cohomMulBeta (C : GradedFreePolyComplex K) (s q a : ℤ) :
    C.Cohom s q a →ₗ[K] C.Cohom s q (a + 2) :=
  cohomLift (C.pieceMulBeta s q a) (C.pieceMulBeta (s - 1) q a) (C.pieceMulBeta (s + 1) q a)
    (pieceMulBeta_comp_pieceLin (s + 1) s q a C.d_homog).symm
    (pieceMulBeta_comp_pieceLin s (s - 1) q a C.d_homog).symm

/-- Multiplication by `β^r` on homology, from tridegree `(s, q, a)` to `(s, q, a + 2 r)`. -/
@[expose] def cohomMulBetaPow (C : GradedFreePolyComplex K) (s q a : ℤ) :
    (r : ℕ) → (C.Cohom s q a →ₗ[K] C.Cohom s q (a + 2 * (r : ℤ)))
  | 0 => (C.cohomCast s q (by omega)).toLinearMap
  | r + 1 =>
    let step : C.Cohom s q (a + 2 * (r : ℤ)) →ₗ[K] C.Cohom s q (a + 2 * ((r + 1 : ℕ) : ℤ)) :=
      (C.cohomCast s q (by omega)).toLinearMap.comp (C.cohomMulBeta s q (a + 2 * (r : ℤ)))
    step.comp (C.cohomMulBetaPow s q a r)

/-- The map induced on homology in tridegree `(s, q, a)` by a chain map. -/
def Hom.cohomMap {C₁ C₂ : GradedFreePolyComplex K} (f : Hom C₁ C₂) (s q a : ℤ) :
    C₁.Cohom s q a →ₗ[K] C₂.Cohom s q a :=
  cohomLift (pieceLin f.mat s s q a) (pieceLin f.mat (s - 1) (s - 1) q a)
    (pieceLin f.mat (s + 1) (s + 1) q a) (f.pieceLin_d_comp rfl q a)
    (f.pieceLin_d_comp (by omega) q a)

/-- The induced map on homology is compatible with the identification of equal annular
degrees. -/
theorem Hom.cohomMap_cohomCast {C₁ C₂ : GradedFreePolyComplex K}
    (f : Hom C₁ C₂) (s q : ℤ) {a₁ a₂ : ℤ} (h : a₁ = a₂) (x : C₁.Cohom s q a₁) :
    f.cohomMap s q a₂ (C₁.cohomCast s q h x) = C₂.cohomCast s q h (f.cohomMap s q a₁ x) := by
  subst h
  rfl

/-- The identity chain map induces the identity on homology. -/
theorem Hom.cohomMap_id (C : GradedFreePolyComplex K) (s q a : ℤ) :
    (Hom.id C).cohomMap s q a = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  induction x using Quotient.inductionOn' with
  | h y =>
    -- Unfold `cohomMap` on the class of the cycle `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
    congr 1
    apply Subtype.ext
    -- On cycles, `cohomMap` is the map induced by the identity matrix.
    change pieceLin (Hom.id C).mat s s q a y.val = y.val
    rw [Hom.id_mat, pieceLin_one, LinearMap.id_apply]

/-- The map induced on homology by a composite is the composite of the induced maps. -/
theorem Hom.cohomMap_comp {C₁ C₂ C₃ : GradedFreePolyComplex K}
    (g : Hom C₂ C₃) (f : Hom C₁ C₂) (s q a : ℤ) :
    (g.comp f).cohomMap s q a = (g.cohomMap s q a).comp (f.cohomMap s q a) := by
  refine LinearMap.ext fun x => ?_
  induction x using Quotient.inductionOn' with
  | h y =>
    -- Unfold `cohomMap` on the class of the cycle `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    -- On cycles, `cohomMap` is the map induced by the matrix of the chain map.
    change pieceLin (g.comp f).mat s s q a y.val =
      pieceLin g.mat s s q a (pieceLin f.mat s s q a y.val)
    rw [Hom.comp_mat, ← pieceLin_comp s s s q a (g.hDeg_shift s) (f.hDeg_shift s) g.homog f.homog,
      LinearMap.comp_apply]

/-- Homotopic chain maps induce the same map on homology. -/
theorem Homotopy.cohomMap_eq {C₁ C₂ : GradedFreePolyComplex K} {f g : Hom C₁ C₂}
    (h : Homotopy f g) (s q a : ℤ) :
    f.cohomMap s q a = g.cohomMap s q a := by
  -- On homogeneous elements, `f - g = d h + h d`.
  have hdecomp : pieceLin f.mat s s q a - pieceLin g.mat s s q a =
      (C₂.pieceDPrev s q a).comp (pieceLin h.mat (s - 1) s q a) +
        (pieceLin h.mat s (s + 1) q a).comp (C₁.pieceD s q a) := by
    rw [pieceDPrev, pieceD,
      pieceLin_comp s (s - 1) s q a (C₂.d_hDeg_shift (by omega)) (h.hDeg_shift rfl) C₂.d_homog
        h.homog,
      pieceLin_comp s (s + 1) s q a (h.hDeg_shift (by omega)) (C₁.d_hDeg_shift rfl) h.homog
        C₁.d_homog,
      ← pieceLin_add, ← pieceLin_sub, h.eq_diff]
  refine LinearMap.ext fun x => ?_
  induction x using Quotient.inductionOn' with
  | h y =>
    -- Unfold `cohomMap` on the class of the cycle `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, BoundariesInCycles, Submodule.mem_comap]
    -- It remains to see that `f y - g y` is a boundary.
    change pieceLin f.mat s s q a y.val - pieceLin g.mat s s q a y.val ∈
      LinearMap.range (C₂.pieceDPrev s q a)
    -- Since `d y = 0`, it is the boundary of `h y`.
    have hy : C₁.pieceD s q a y.val = 0 := y.property
    have hval := LinearMap.congr_fun hdecomp y.val
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hy,
      map_zero, add_zero] at hval
    exact ⟨pieceLin h.mat (s - 1) s q a y.val, hval.symm⟩

/-- The map induced on homology by a chain map commutes with multiplication by `β`. -/
theorem Hom.cohomMap_comp_cohomMulBeta {C₁ C₂ : GradedFreePolyComplex K}
    (f : Hom C₁ C₂) (s q a : ℤ) :
    (f.cohomMap s q (a + 2)).comp (C₁.cohomMulBeta s q a) =
      (C₂.cohomMulBeta s q a).comp (f.cohomMap s q a) := by
  refine LinearMap.ext fun x => ?_
  induction x using Quotient.inductionOn' with
  | h y =>
    -- Unfold `cohomMap` and `cohomMulBeta` on the class of the cycle `y`.
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact (LinearMap.congr_fun (pieceMulBeta_comp_pieceLin s s q a f.homog) y.val).symm

/-- The map induced on homology by a chain map commutes with multiplication by `β^r`. -/
theorem Hom.cohomMap_comp_cohomMulBetaPow {C₁ C₂ : GradedFreePolyComplex K}
    (f : Hom C₁ C₂) (s q a : ℤ) (r : ℕ) :
    (f.cohomMap s q (a + 2 * (r : ℤ))).comp (C₁.cohomMulBetaPow s q a r) =
      (C₂.cohomMulBetaPow s q a r).comp (f.cohomMap s q a) := by
  induction r with
  | zero =>
    apply LinearMap.ext
    intro x
    exact f.cohomMap_cohomCast s q (by omega) x
  | succ r ih =>
    apply LinearMap.ext
    intro x
    have h1 := LinearMap.congr_fun ih x
    have h2 := LinearMap.congr_fun (f.cohomMap_comp_cohomMulBeta s q (a + 2 * (r : ℤ)))
      (C₁.cohomMulBetaPow s q a r x)
    dsimp only [LinearMap.comp_apply, cohomMulBetaPow] at h1 h2 ⊢
    simp only [LinearEquiv.coe_coe, f.cohomMap_cohomCast, h2, h1]

/-- A homotopy equivalence induces an isomorphism on homology in each tridegree. -/
def HomotopyEquiv.cohomEquiv {C₁ C₂ : GradedFreePolyComplex K} (e : HomotopyEquiv C₁ C₂)
    (s q a : ℤ) : C₁.Cohom s q a ≃ₗ[K] C₂.Cohom s q a :=
  LinearEquiv.ofLinearMap (e.hom.cohomMap s q a) (e.inv.cohomMap s q a)
    (by rw [← Hom.cohomMap_comp, e.rightInv.cohomMap_eq, Hom.cohomMap_id])
    (by rw [← Hom.cohomMap_comp, e.leftInv.cohomMap_eq, Hom.cohomMap_id])

/-- The isomorphism induced by a homotopy equivalence is compatible with the identification of
equal annular degrees. -/
theorem HomotopyEquiv.cohomEquiv_cohomCast {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (s q : ℤ) {a₁ a₂ : ℤ} (h : a₁ = a₂) (x : C₁.Cohom s q a₁) :
    e.cohomEquiv s q a₂ (C₁.cohomCast s q h x) = C₂.cohomCast s q h (e.cohomEquiv s q a₁ x) :=
  e.hom.cohomMap_cohomCast s q h x

/-- The isomorphism induced by a homotopy equivalence commutes with multiplication by `β`. -/
theorem HomotopyEquiv.cohomEquiv_cohomMulBeta {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (s q a : ℤ) (x : C₁.Cohom s q a) :
    e.cohomEquiv s q (a + 2) (C₁.cohomMulBeta s q a x) =
      C₂.cohomMulBeta s q a (e.cohomEquiv s q a x) :=
  LinearMap.congr_fun (e.hom.cohomMap_comp_cohomMulBeta s q a) x

/-- The isomorphism induced by a homotopy equivalence commutes with multiplication by `β^r`. -/
theorem HomotopyEquiv.cohomEquiv_cohomMulBetaPow {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (s q a : ℤ) (r : ℕ) (x : C₁.Cohom s q a) :
    e.cohomEquiv s q (a + 2 * (r : ℤ)) (C₁.cohomMulBetaPow s q a r x) =
      C₂.cohomMulBetaPow s q a r (e.cohomEquiv s q a x) :=
  LinearMap.congr_fun (e.hom.cohomMap_comp_cohomMulBetaPow s q a r) x

end HomogeneousPiece

end Papers.arxiv_1505_04484.GradedFreePolyComplex
