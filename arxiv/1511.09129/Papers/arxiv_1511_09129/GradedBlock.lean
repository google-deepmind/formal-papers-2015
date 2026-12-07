module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Ariznabarreta, Manuel Mañas,
   "Linear spectral transformations for multivariate orthogonal polynomials and multispectral
   Toda hierarchies", arXiv:1511.09129 (v5), https://arxiv.org/abs/1511.09129. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_1511_09129.GradedIndex

/-!
# Semi-Infinite Graded Block Matrices and Constructive Unitriangular Inversion

This module formalizes the semi-infinite graded block matrix and block vector algebra used
throughout Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for
multivariate orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1511.09129».GradedBlockVec`, `Papers.«arxiv-1511.09129».GradedBlockMat`:
  semi-infinite block column vectors and block matrices partitioned by homogeneous multi-index
  grades `GradeIdx D k`.
* `Papers.«arxiv-1511.09129».GradedBlockMat.mul`,
  `Papers.«arxiv-1511.09129».GradedBlockMat.mulVec`,
  `Papers.«arxiv-1511.09129».GradedBlockMat.commutator`: semi-infinite block matrix product,
  module action on graded block vectors, associativity under row/column finiteness, and matrix
  commutator.
* `Papers.«arxiv-1511.09129».GradedBlockMat.unitriInv`,
  `Papers.«arxiv-1511.09129».GradedBlockMat.blockDiagInv`: constructive forward-substitution
  inverse of block lower unitriangular matrices (`mul_unitriInv`, `unitriInv_mul`,
  `unitriInv_succ_self`) and block-diagonal inverse.
* `Papers.«arxiv-1511.09129».GradedBlockMat.upperPart`,
  `Papers.«arxiv-1511.09129».GradedBlockMat.strictLowerPart`,
  `Papers.«arxiv-1511.09129».GradedBlockMat.trunc`: unique `A = A_+ + A_-` splitting and finite
  `[l]`-truncations `A^{[l]}` with triangular determinant formulas.

## Source correspondence

* `main.tex`, Subsection 1.3 (`\label{MV}`, lines 390–521) and
  Subsection 4.2 (lines 1998–2163).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

open scoped Matrix

/-- Semi-infinite block matrix partitioned by total degree (`A_{[k],[l]} ∈ R^{|[k]| × |[l]|}`). -/
def GradedBlockMat (D : ℕ) (R : Type*) : Type _ := ∀ k l : ℕ, Matrix (GradeIdx D k) (GradeIdx D l) R

/-- Semi-infinite block column vector partitioned by total degree (`v_{[k]} ∈ M^{|[k]|}`). -/
def GradedBlockVec (D : ℕ) (M : Type*) : Type _ := ∀ k : ℕ, GradeIdx D k → M

namespace GradedBlockVec

@[ext] theorem ext {D : ℕ} {M : Type*} {v w : GradedBlockVec D M} (h : ∀ k α, v k α = w k α) :
    v = w := funext₂ h

instance instZero {D : ℕ} {M : Type*} [Zero M] : Zero (GradedBlockVec D M) := ⟨fun _ _ ↦ 0⟩
instance instAdd {D : ℕ} {M : Type*} [Add M] : Add (GradedBlockVec D M) :=
  ⟨fun v w k α ↦ v k α + w k α⟩
instance instNeg {D : ℕ} {M : Type*} [Neg M] : Neg (GradedBlockVec D M) := ⟨fun v k α ↦ -v k α⟩
instance instSub {D : ℕ} {M : Type*} [Sub M] : Sub (GradedBlockVec D M) :=
  ⟨fun v w k α ↦ v k α - w k α⟩
instance instSMul {D : ℕ} {S M : Type*} [SMul S M] : SMul S (GradedBlockVec D M) :=
  ⟨fun c v k α ↦ c • v k α⟩

@[simp] theorem zero_apply {D : ℕ} {M : Type*} [Zero M] (k : ℕ) (α : GradeIdx D k) :
    (0 : GradedBlockVec D M) k α = 0 := rfl
@[simp, grind =] theorem add_apply {D : ℕ} {M : Type*} [Add M] (v w : GradedBlockVec D M)
    (k : ℕ) (α : GradeIdx D k) : (v + w) k α = v k α + w k α := rfl
@[simp, grind =] theorem neg_apply {D : ℕ} {M : Type*} [Neg M] (v : GradedBlockVec D M)
    (k : ℕ) (α : GradeIdx D k) : (-v) k α = -v k α := rfl
@[simp, grind =] theorem sub_apply {D : ℕ} {M : Type*} [Sub M] (v w : GradedBlockVec D M)
    (k : ℕ) (α : GradeIdx D k) : (v - w) k α = v k α - w k α := rfl
@[simp, grind =] theorem smul_apply {D : ℕ} {S M : Type*} [SMul S M] (c : S)
    (v : GradedBlockVec D M) (k : ℕ) (α : GradeIdx D k) : (c • v) k α = c • v k α := rfl

instance instAddCommMonoid {D : ℕ} {M : Type*} [AddCommMonoid M] :
    AddCommMonoid (GradedBlockVec D M) :=
  inferInstanceAs (AddCommMonoid (∀ k : ℕ, GradeIdx D k → M))
instance instAddCommGroup {D : ℕ} {M : Type*} [AddCommGroup M] :
    AddCommGroup (GradedBlockVec D M) :=
  inferInstanceAs (AddCommGroup (∀ k : ℕ, GradeIdx D k → M))
instance instModule {D : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    Module R (GradedBlockVec D M) :=
  inferInstanceAs (Module R (∀ k : ℕ, GradeIdx D k → M))

/-- `[l]`-truncation `v^{[l]}` of a graded semi-infinite block vector. -/
def trunc {D : ℕ} {M : Type*} (v : GradedBlockVec D M) (l : ℕ) : TruncIdx D l → M :=
  fun i ↦ v i.grade.1 i.idx

@[simp, grind =] theorem trunc_apply {D : ℕ} {M : Type*} (v : GradedBlockVec D M) (l : ℕ)
    (i : TruncIdx D l) : v.trunc l i = v i.grade.1 i.idx := rfl

end GradedBlockVec

namespace GradedBlockMat

@[ext] theorem ext {D : ℕ} {R : Type*} {A B : GradedBlockMat D R} (h : ∀ k l, A k l = B k l) :
    A = B := funext₂ h

theorem ext_entry {D : ℕ} {R : Type*} {A B : GradedBlockMat D R}
    (h : ∀ k l α β, A k l α β = B k l α β) : A = B := ext fun k l ↦ Matrix.ext (h k l)

instance instZero {D : ℕ} {R : Type*} [Zero R] : Zero (GradedBlockMat D R) := ⟨fun _ _ ↦ 0⟩
/-- Semi-infinite identity block matrix (`(1)_{[k],[k]} = I_{|[k]|}`, `0` off-diagonal). -/
instance instOne {D : ℕ} {R : Type*} [Zero R] [One R] : One (GradedBlockMat D R) :=
  ⟨fun k l ↦ if h : k = l then h ▸ 1 else 0⟩
instance instAdd {D : ℕ} {R : Type*} [Add R] : Add (GradedBlockMat D R) :=
  ⟨fun A B k l ↦ A k l + B k l⟩
instance instNeg {D : ℕ} {R : Type*} [Neg R] : Neg (GradedBlockMat D R) :=
  ⟨fun A k l ↦ -A k l⟩
instance instSub {D : ℕ} {R : Type*} [Sub R] : Sub (GradedBlockMat D R) :=
  ⟨fun A B k l ↦ A k l - B k l⟩
instance instSMul {D : ℕ} {S R : Type*} [SMul S R] : SMul S (GradedBlockMat D R) :=
  ⟨fun c A k l ↦ c • A k l⟩

@[simp] theorem zero_apply {D : ℕ} {R : Type*} [Zero R] (k l : ℕ) :
    (0 : GradedBlockMat D R) k l = 0 := rfl
theorem one_def {D : ℕ} {R : Type*} [Zero R] [One R] (k l : ℕ) :
    (1 : GradedBlockMat D R) k l = if h : k = l then h ▸ 1 else 0 := rfl
@[simp] theorem one_apply_diag {D : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ) :
    (1 : GradedBlockMat D R) k k = 1 := dite_eq_left rfl
theorem one_apply_of_ne {D : ℕ} {R : Type*} [Zero R] [One R] {k l : ℕ} (h : k ≠ l) :
    (1 : GradedBlockMat D R) k l = 0 := dite_eq_right h
@[simp, grind =] theorem add_apply {D : ℕ} {R : Type*} [Add R] (A B : GradedBlockMat D R)
    (k l : ℕ) : (A + B) k l = A k l + B k l := rfl
@[simp, grind =] theorem neg_apply {D : ℕ} {R : Type*} [Neg R] (A : GradedBlockMat D R)
    (k l : ℕ) : (-A) k l = -A k l := rfl
@[simp, grind =] theorem sub_apply {D : ℕ} {R : Type*} [Sub R] (A B : GradedBlockMat D R)
    (k l : ℕ) : (A - B) k l = A k l - B k l := rfl
@[simp, grind =] theorem smul_apply {D : ℕ} {S R : Type*} [SMul S R] (c : S)
    (A : GradedBlockMat D R) (k l : ℕ) : (c • A) k l = c • A k l := rfl

instance instAddCommMonoid {D : ℕ} {R : Type*} [AddCommMonoid R] :
    AddCommMonoid (GradedBlockMat D R) :=
  inferInstanceAs (AddCommMonoid (∀ k l : ℕ, Matrix (GradeIdx D k) (GradeIdx D l) R))
instance instAddCommGroup {D : ℕ} {R : Type*} [AddCommGroup R] :
    AddCommGroup (GradedBlockMat D R) :=
  inferInstanceAs (AddCommGroup (∀ k l : ℕ, Matrix (GradeIdx D k) (GradeIdx D l) R))
instance instModule {D : ℕ} {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (GradedBlockMat D R) :=
  inferInstanceAs (Module S (∀ k l : ℕ, Matrix (GradeIdx D k) (GradeIdx D l) R))

/-- Block-matrix transpose `(Aᵀ)_{[k],[l]} = (A_{[l],[k]})ᵀ`. -/
def transpose {D : ℕ} {R : Type*} (A : GradedBlockMat D R) : GradedBlockMat D R :=
  fun k l ↦ (A l k)ᵀ

theorem transpose_def {D : ℕ} {R : Type*} (A : GradedBlockMat D R) :
    A.transpose = fun k l ↦ (A l k)ᵀ := rfl
@[simp, grind =] theorem transpose_apply {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (k l : ℕ) :
    A.transpose k l = (A l k)ᵀ := rfl
@[simp, grind =] theorem transpose_transpose {D : ℕ} {R : Type*} (A : GradedBlockMat D R) :
    A.transpose.transpose = A := ext fun k l ↦ Matrix.transpose_transpose (A k l)
@[simp, grind =] theorem transpose_zero {D : ℕ} {R : Type*} [Zero R] :
    (0 : GradedBlockMat D R).transpose = 0 := ext fun _ _ ↦ Matrix.transpose_zero
@[simp, grind =] theorem transpose_one {D : ℕ} {R : Type*} [Zero R] [One R] :
    (1 : GradedBlockMat D R).transpose = 1 := ext fun k l ↦ by
  by_cases h : k = l
  · subst h; simp
  · rw [transpose_apply, one_apply_of_ne (Ne.symm h), one_apply_of_ne h, Matrix.transpose_zero]
@[simp, grind =] theorem transpose_add {D : ℕ} {R : Type*} [Add R] (A B : GradedBlockMat D R) :
    (A + B).transpose = A.transpose + B.transpose :=
  ext fun k l ↦ Matrix.transpose_add (A l k) (B l k)
@[simp, grind =] theorem transpose_sub {D : ℕ} {R : Type*} [Sub R] (A B : GradedBlockMat D R) :
    (A - B).transpose = A.transpose - B.transpose :=
  ext fun k l ↦ Matrix.transpose_sub (A l k) (B l k)
@[simp, grind =] theorem transpose_neg {D : ℕ} {R : Type*} [Neg R] (A : GradedBlockMat D R) :
    (-A).transpose = -A.transpose := ext fun k l ↦ Matrix.transpose_neg (A l k)
@[simp, grind =] theorem transpose_smul {D : ℕ} {S R : Type*} [SMul S R] (c : S)
    (A : GradedBlockMat D R) : (c • A).transpose = c • A.transpose :=
  ext fun k l ↦ Matrix.transpose_smul c (A l k)

/-- Semi-infinite block matrix multiplication `(A B)_{[k],[l]} = ∑'_m A_{[k],[m]} B_{[m],[l]}`. -/
noncomputable def mul {D : ℕ} (A B : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  fun k l ↦ ∑' m : ℕ, A k m * B m l

theorem mul_def {D : ℕ} (A B : GradedBlockMat D ℂ) (k l : ℕ) :
    A.mul B k l = ∑' m : ℕ, A k m * B m l := rfl

/-- Commutator `[A, B] = A B - B A` of semi-infinite graded block matrices. -/
noncomputable def commutator {D : ℕ} (A B : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  A.mul B - B.mul A

theorem commutator_def {D : ℕ} (A B : GradedBlockMat D ℂ) :
    commutator A B = A.mul B - B.mul A := rfl

@[simp] theorem commutator_self {D : ℕ} (A : GradedBlockMat D ℂ) : commutator A A = 0 :=
  sub_self _

/-- Semi-infinite graded block matrix action on `v : GradedBlockVec D M` via `∑ᶠ m : ℕ`. -/
noncomputable def mulVec {D : ℕ} (A : GradedBlockMat D ℂ) {M : Type*} [AddCommMonoid M]
    [Module ℂ M] (v : GradedBlockVec D M) : GradedBlockVec D M :=
  fun k α ↦ ∑ᶠ m : ℕ, ∑ β : GradeIdx D m, A k m α β • v m β

theorem mulVec_def {D : ℕ} (A : GradedBlockMat D ℂ) {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (v : GradedBlockVec D M) (k : ℕ) (α : GradeIdx D k) :
    A.mulVec v k α = ∑ᶠ m : ℕ, ∑ β : GradeIdx D m, A k m α β • v m β := rfl

/-- `A` is block row-finite if each row `k` has finitely many nonzero blocks. -/
def IsRowFinite {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → A k m = 0
/-- `A` is block column-finite if each column `l` has finitely many nonzero blocks. -/
def IsColFinite {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : Prop :=
  ∀ l : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → A m l = 0
/-- `A` is block lower triangular if `A_{[k],[l]} = 0` for `k < l`. -/
def IsLowerTriangular {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : Prop :=
  ∀ k l : ℕ, k < l → A k l = 0
/-- `A` is strictly block lower triangular (`A_-`) if `A_{[k],[l]} = 0` for `k ≤ l`. -/
def IsStrictlyLowerTriangular {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : Prop :=
  ∀ k l : ℕ, k ≤ l → A k l = 0
/-- `A` is block lower unitriangular if `IsLowerTriangular A` and `∀ k, A k k = 1`. -/
def IsLowerUnitriangular {D : ℕ} {R : Type*} [Zero R] [One R] (A : GradedBlockMat D R) : Prop :=
  IsLowerTriangular A ∧ ∀ k : ℕ, A k k = 1
/-- `A` is block upper triangular (`A_+`) if `A_{[k],[l]} = 0` for `l < k`. -/
def IsUpperTriangular {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : Prop :=
  ∀ k l : ℕ, l < k → A k l = 0
/-- `A` is block diagonal if `A_{[k],[l]} = 0` for `k ≠ l`. -/
def IsBlockDiag {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : Prop :=
  ∀ k l : ℕ, k ≠ l → A k l = 0
/-- `A` is block `(m₁, m₂)`-banded if `A_{[k],[l]} = 0` for `k + m₁ < l` or `l + m₂ < k`. -/
def IsBanded {D : ℕ} {R : Type*} [Zero R] (m₁ m₂ : ℕ) (A : GradedBlockMat D R) : Prop :=
  (∀ k l : ℕ, k + m₁ < l → A k l = 0) ∧ (∀ k l : ℕ, l + m₂ < k → A k l = 0)

theorem IsStrictlyLowerTriangular.isLowerTriangular {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} (h : IsStrictlyLowerTriangular A) : IsLowerTriangular A :=
  fun k l hkl ↦ h k l (Nat.le_of_lt hkl)
theorem IsLowerUnitriangular.isLowerTriangular {D : ℕ} {R : Type*} [Zero R] [One R]
    {A : GradedBlockMat D R} (h : IsLowerUnitriangular A) : IsLowerTriangular A := h.1
theorem IsLowerUnitriangular.diag {D : ℕ} {R : Type*} [Zero R] [One R]
    {A : GradedBlockMat D R} (h : IsLowerUnitriangular A) (k : ℕ) : A k k = 1 := h.2 k
theorem IsBlockDiag.isLowerTriangular {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} (h : IsBlockDiag A) : IsLowerTriangular A :=
  fun k l hkl ↦ h k l (Nat.ne_of_lt hkl)
theorem IsBlockDiag.isUpperTriangular {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} (h : IsBlockDiag A) : IsUpperTriangular A :=
  fun k l hlk ↦ h k l (Nat.ne_of_gt hlk)
theorem IsBlockDiag.isBanded_zero {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} (h : IsBlockDiag A) : IsBanded 0 0 A :=
  ⟨fun k l hkl ↦ h k l (by omega), fun k l hlk ↦ h k l (by omega)⟩
theorem IsLowerTriangular.isRowFinite {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} (h : IsLowerTriangular A) : IsRowFinite A :=
  fun k ↦ ⟨k + 1, fun m hm ↦ h k m (by omega)⟩
theorem IsUpperTriangular.isColFinite {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} (h : IsUpperTriangular A) : IsColFinite A :=
  fun l ↦ ⟨l + 1, fun m hm ↦ h m l (by omega)⟩
theorem IsBanded.isRowFinite {D : ℕ} {R : Type*} [Zero R] {m₁ m₂ : ℕ}
    {A : GradedBlockMat D R} (h : IsBanded m₁ m₂ A) : IsRowFinite A :=
  fun k ↦ ⟨k + m₁ + 1, fun m hm ↦ h.1 k m (by omega)⟩
theorem IsBanded.isColFinite {D : ℕ} {R : Type*} [Zero R] {m₁ m₂ : ℕ}
    {A : GradedBlockMat D R} (h : IsBanded m₁ m₂ A) : IsColFinite A :=
  fun l ↦ ⟨l + m₂ + 1, fun m hm ↦ h.2 m l (by omega)⟩

@[simp] theorem isBlockDiag_one {D : ℕ} {R : Type*} [Zero R] [One R] :
    IsBlockDiag (1 : GradedBlockMat D R) := fun _ _ h ↦ one_apply_of_ne h
@[simp] theorem isLowerUnitriangular_one {D : ℕ} {R : Type*} [Zero R] [One R] :
    IsLowerUnitriangular (1 : GradedBlockMat D R) :=
  ⟨isBlockDiag_one.isLowerTriangular, one_apply_diag⟩

@[simp] theorem isRowFinite_transpose_iff {D : ℕ} {R : Type*} [Zero R] {A : GradedBlockMat D R} :
    IsRowFinite A.transpose ↔ IsColFinite A :=
  ⟨fun h l ↦ let ⟨N, hN⟩ := h l
    ⟨N, fun m hm ↦ by simpa [transpose_apply] using congrArg Matrix.transpose (hN m hm)⟩,
   fun h k ↦ let ⟨N, hN⟩ := h k
    ⟨N, fun m hm ↦ by rw [transpose_apply, hN m hm, Matrix.transpose_zero]⟩⟩

@[simp] theorem isColFinite_transpose_iff {D : ℕ} {R : Type*} [Zero R] {A : GradedBlockMat D R} :
    IsColFinite A.transpose ↔ IsRowFinite A := by
  rw [← isRowFinite_transpose_iff, transpose_transpose]

@[simp] theorem isUpperTriangular_transpose_iff {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} : IsUpperTriangular A.transpose ↔ IsLowerTriangular A :=
  ⟨fun h k l hkl ↦ by simpa [transpose_apply] using congrArg Matrix.transpose (h l k hkl),
   fun h k l hlk ↦ by rw [transpose_apply, h l k hlk, Matrix.transpose_zero]⟩

@[simp] theorem isLowerTriangular_transpose_iff {D : ℕ} {R : Type*} [Zero R]
    {A : GradedBlockMat D R} : IsLowerTriangular A.transpose ↔ IsUpperTriangular A := by
  rw [← isUpperTriangular_transpose_iff, transpose_transpose]

@[simp] theorem isBlockDiag_transpose_iff {D : ℕ} {R : Type*} [Zero R] {A : GradedBlockMat D R} :
    IsBlockDiag A.transpose ↔ IsBlockDiag A :=
  ⟨fun h k l hkl ↦ by simpa [transpose_apply] using congrArg Matrix.transpose (h l k hkl.symm),
   fun h k l hkl ↦ by rw [transpose_apply, h l k hkl.symm, Matrix.transpose_zero]⟩

@[simp] theorem isBanded_transpose_iff {D : ℕ} {R : Type*} [Zero R] {m₁ m₂ : ℕ}
    {A : GradedBlockMat D R} : IsBanded m₁ m₂ A.transpose ↔ IsBanded m₂ m₁ A :=
  ⟨fun h ↦ ⟨fun k l hkl ↦ by simpa [transpose_apply] using congrArg Matrix.transpose (h.2 l k hkl),
    fun k l hlk ↦ by simpa [transpose_apply] using congrArg Matrix.transpose (h.1 l k hlk)⟩,
   fun h ↦ ⟨fun k l hkl ↦ by rw [transpose_apply, h.2 l k hkl, Matrix.transpose_zero],
    fun k l hlk ↦ by rw [transpose_apply, h.1 l k hlk, Matrix.transpose_zero]⟩⟩

/-- Finite-sum reduction for `A.mul B` when `A k m * B m l = 0` for `m ≥ N`. -/
theorem mul_apply_eq_sum_range_of_vanish {D : ℕ} (A B : GradedBlockMat D ℂ) {k l N : ℕ}
    (hvan : ∀ m : ℕ, N ≤ m → A k m * B m l = 0) :
    A.mul B k l = ∑ m ∈ Finset.range N, A k m * B m l :=
  tsum_eq_sum fun m hm ↦ hvan m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))

/-- Finite-sum formula for `A.mul B` when `A` vanishes on row `k` from `N` onwards. -/
theorem mul_apply_eq_sum_of_row_vanish {D : ℕ} (A B : GradedBlockMat D ℂ) {k l N : ℕ}
    (hA : ∀ m : ℕ, N ≤ m → A k m = 0) :
    A.mul B k l = ∑ m ∈ Finset.range N, A k m * B m l :=
  mul_apply_eq_sum_range_of_vanish A B fun m hm ↦ by rw [hA m hm, Matrix.zero_mul]

/-- Finite-sum formula for `A.mul B` when `B` vanishes on column `l` from `N` onwards. -/
theorem mul_apply_eq_sum_of_col_vanish {D : ℕ} (A B : GradedBlockMat D ℂ) {k l N : ℕ}
    (hB : ∀ m : ℕ, N ≤ m → B m l = 0) :
    A.mul B k l = ∑ m ∈ Finset.range N, A k m * B m l :=
  mul_apply_eq_sum_range_of_vanish A B fun m hm ↦ by rw [hB m hm, Matrix.mul_zero]

/-- Finite-sum formula for `A.mul B` when `A` is block lower triangular. -/
theorem mul_apply_of_isLowerTriangular_left {D : ℕ} {A : GradedBlockMat D ℂ}
    (hA : IsLowerTriangular A) (B : GradedBlockMat D ℂ) (k l : ℕ) :
    A.mul B k l = ∑ m ∈ Finset.range (k + 1), A k m * B m l :=
  mul_apply_eq_sum_of_row_vanish A B fun m hm ↦ hA k m (by omega)

/-- Finite-sum formula for `A.mul B` when `B` is block upper triangular. -/
theorem mul_apply_of_isUpperTriangular_right {D : ℕ} (A : GradedBlockMat D ℂ)
    {B : GradedBlockMat D ℂ} (hB : IsUpperTriangular B) (k l : ℕ) :
    A.mul B k l = ∑ m ∈ Finset.range (l + 1), A k m * B m l :=
  mul_apply_eq_sum_of_col_vanish A B fun m hm ↦ hB m l (by omega)

/-- Left multiplication by a block-diagonal matrix `H`. -/
theorem mul_of_isBlockDiag_left {D : ℕ} {H : GradedBlockMat D ℂ} (hH : IsBlockDiag H)
    (B : GradedBlockMat D ℂ) (k l : ℕ) : H.mul B k l = H k k * B k l :=
  tsum_eq_single k fun m hmk ↦ by rw [hH k m hmk.symm, Matrix.zero_mul]

/-- Right multiplication by a block-diagonal matrix `H`. -/
theorem mul_of_isBlockDiag_right {D : ℕ} (A : GradedBlockMat D ℂ) {H : GradedBlockMat D ℂ}
    (hH : IsBlockDiag H) (k l : ℕ) : A.mul H k l = A k l * H l l :=
  tsum_eq_single l fun m hml ↦ by rw [hH m l hml, Matrix.mul_zero]

@[simp, grind =] theorem one_mul {D : ℕ} (A : GradedBlockMat D ℂ) :
    (1 : GradedBlockMat D ℂ).mul A = A :=
  ext fun _ _ ↦ by simp [mul_of_isBlockDiag_left isBlockDiag_one]
@[simp, grind =] theorem mul_one {D : ℕ} (A : GradedBlockMat D ℂ) : A.mul 1 = A :=
  ext fun _ _ ↦ by simp [mul_of_isBlockDiag_right A isBlockDiag_one]
@[simp, grind =] theorem zero_mul {D : ℕ} (A : GradedBlockMat D ℂ) :
    (0 : GradedBlockMat D ℂ).mul A = 0 := ext fun _ _ ↦ by simp [mul_def]
@[simp, grind =] theorem mul_zero {D : ℕ} (A : GradedBlockMat D ℂ) : A.mul 0 = 0 :=
  ext fun _ _ ↦ by simp [mul_def]
@[simp, grind =] theorem neg_mul {D : ℕ} (A B : GradedBlockMat D ℂ) :
    (-A).mul B = -(A.mul B) := ext fun _ _ ↦ by simp [mul_def, tsum_neg]
@[simp, grind =] theorem mul_neg {D : ℕ} (A B : GradedBlockMat D ℂ) :
    A.mul (-B) = -(A.mul B) := ext fun _ _ ↦ by simp [mul_def, tsum_neg]
@[simp, grind =] theorem smul_mul {D : ℕ} (c : ℂ) (A B : GradedBlockMat D ℂ) :
    (c • A).mul B = c • (A.mul B) := ext fun _ _ ↦ by simp [mul_def, ← tsum_const_smul'']
@[simp, grind =] theorem mul_smul {D : ℕ} (c : ℂ) (A B : GradedBlockMat D ℂ) :
    A.mul (c • B) = c • (A.mul B) := ext fun _ _ ↦ by simp [mul_def, ← tsum_const_smul'']

@[simp] theorem transpose_mul {D : ℕ} (A B : GradedBlockMat D ℂ) :
    (A.mul B).transpose = B.transpose.mul A.transpose :=
  ext fun k l ↦ by
    rw [transpose_apply, mul_def, mul_def, Matrix.transpose_tsum]
    exact tsum_congr fun m ↦ Matrix.transpose_mul (A l m) (B m k)

private theorem IsRowFinite.common_vanish {D : ℕ} {R : Type*} [Zero R] {A B : GradedBlockMat D R}
    (hA : IsRowFinite A) (hB : IsRowFinite B) (k : ℕ) :
    ∃ N : ℕ, (∀ m, N ≤ m → A k m = 0) ∧ (∀ m, N ≤ m → B k m = 0) :=
  let ⟨N₁, hN₁⟩ := hA k; let ⟨N₂, hN₂⟩ := hB k
  ⟨max N₁ N₂, fun m hm ↦ hN₁ m (le_trans (le_max_left _ _) hm),
    fun m hm ↦ hN₂ m (le_trans (le_max_right _ _) hm)⟩

theorem mul_add_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ} (hA : IsRowFinite A)
    (B C : GradedBlockMat D ℂ) : A.mul (B + C) = A.mul B + A.mul C := ext fun k l ↦ by
  obtain ⟨N, hN⟩ := hA k
  rw [add_apply, mul_apply_eq_sum_of_row_vanish A (B + C) hN,
    mul_apply_eq_sum_of_row_vanish A B hN, mul_apply_eq_sum_of_row_vanish A C hN,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ Matrix.mul_add (A k m) (B m l) (C m l)

theorem add_mul_of_isColFinite {D : ℕ} (A B : GradedBlockMat D ℂ) {C : GradedBlockMat D ℂ}
    (hC : IsColFinite C) : (A + B).mul C = A.mul C + B.mul C := ext fun k l ↦ by
  obtain ⟨N, hN⟩ := hC l
  rw [add_apply, mul_apply_eq_sum_of_col_vanish (A + B) C hN,
    mul_apply_eq_sum_of_col_vanish A C hN, mul_apply_eq_sum_of_col_vanish B C hN,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ Matrix.add_mul (A k m) (B k m) (C m l)

theorem add_mul_of_isRowFinite {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsRowFinite A) (hB : IsRowFinite B) (C : GradedBlockMat D ℂ) :
    (A + B).mul C = A.mul C + B.mul C := ext fun k l ↦ by
  obtain ⟨N, hN₁, hN₂⟩ := hA.common_vanish hB k
  have hAB : ∀ m, N ≤ m → (A + B) k m = 0 := fun m hm ↦ by simp [hN₁ m hm, hN₂ m hm]
  rw [add_apply, mul_apply_eq_sum_of_row_vanish (A + B) C hAB,
    mul_apply_eq_sum_of_row_vanish A C hN₁, mul_apply_eq_sum_of_row_vanish B C hN₂,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ Matrix.add_mul (A k m) (B k m) (C m l)

theorem mul_sub_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ} (hA : IsRowFinite A)
    (B C : GradedBlockMat D ℂ) : A.mul (B - C) = A.mul B - A.mul C := by
  rw [sub_eq_add_neg, mul_add_of_isRowFinite hA, mul_neg, ← sub_eq_add_neg]

theorem sub_mul_of_isRowFinite {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsRowFinite A) (hB : IsRowFinite B) (C : GradedBlockMat D ℂ) :
    (A - B).mul C = A.mul C - B.mul C := by
  have hBn : IsRowFinite (-B) := fun k ↦ let ⟨N, hN⟩ := hB k
    ⟨N, fun m hm ↦ by simp [hN m hm]⟩
  rw [sub_eq_add_neg, add_mul_of_isRowFinite hA hBn, neg_mul, ← sub_eq_add_neg]

theorem IsRowFinite.mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsRowFinite A) (hB : IsRowFinite B) : IsRowFinite (A.mul B) := fun k ↦ by
  obtain ⟨N₁, hN₁⟩ := hA k
  refine ⟨(Finset.range N₁).sup fun m ↦ Classical.choose (hB m), fun l hl ↦ ?_⟩
  rw [mul_apply_eq_sum_of_row_vanish A B hN₁]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Classical.choose_spec (hB m) l
    (le_trans (Finset.le_sup (f := fun m ↦ Classical.choose (hB m)) hm) hl), Matrix.mul_zero]

theorem IsColFinite.mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsColFinite A) (hB : IsColFinite B) : IsColFinite (A.mul B) := by
  rw [← isRowFinite_transpose_iff, transpose_mul]
  exact (isRowFinite_transpose_iff.mpr hB).mul (isRowFinite_transpose_iff.mpr hA)

private theorem mul_assoc_of_isRowFinite {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsRowFinite A) (hB : IsRowFinite B) (C : GradedBlockMat D ℂ) :
    (A.mul B).mul C = A.mul (B.mul C) := ext fun k l ↦ by
  obtain ⟨N₁, hN₁⟩ := hA k
  obtain ⟨N₂, hN₂⟩ := (hA.mul hB) k
  let M : ℕ := max N₂ ((Finset.range N₁).sup fun m ↦ Classical.choose (hB m))
  have hAB_M : ∀ n, M ≤ n → A.mul B k n = 0 := fun n hn ↦ hN₂ n (le_trans (le_max_left _ _) hn)
  rw [mul_apply_eq_sum_of_row_vanish (A.mul B) C hAB_M,
    mul_apply_eq_sum_of_row_vanish A (B.mul C) hN₁]
  calc
    ∑ n ∈ Finset.range M, A.mul B k n * C n l
        = ∑ n ∈ Finset.range M, ∑ m ∈ Finset.range N₁, A k m * B m n * C n l :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [mul_apply_eq_sum_of_row_vanish A B hN₁, Matrix.sum_mul]
    _ = ∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range M, A k m * (B m n * C n l) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_assoc _ _ _
    _ = ∑ m ∈ Finset.range N₁, A k m * B.mul C m l :=
          Finset.sum_congr rfl fun m hm ↦ by
            have hBm : ∀ n, M ≤ n → B m n = 0 := fun n hn ↦
              Classical.choose_spec (hB m) n (le_trans
                (le_trans (Finset.le_sup (f := fun j ↦ Classical.choose (hB j)) hm)
                  (le_max_right _ _)) hn)
            rw [mul_apply_eq_sum_of_row_vanish B C hBm, Matrix.mul_sum]

/-- Associativity of semi-infinite graded block matrix multiplication under row/column finiteness.
-/
theorem mul_assoc {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (h : (IsRowFinite A ∧ IsRowFinite B) ∨ (IsColFinite B ∧ IsColFinite C) ∨
      (IsRowFinite A ∧ IsColFinite C)) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  rcases h with ⟨hA, hB⟩ | ⟨hB, hC⟩ | ⟨hA, hC⟩
  · exact mul_assoc_of_isRowFinite hA hB C
  · rw [← transpose_transpose ((A.mul B).mul C), ← transpose_transpose (A.mul (B.mul C))]
    congr 1; simp only [transpose_mul]
    exact (mul_assoc_of_isRowFinite (isRowFinite_transpose_iff.mpr hC)
      (isRowFinite_transpose_iff.mpr hB) A.transpose).symm
  · refine ext fun k l ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hA k; obtain ⟨N₂, hN₂⟩ := hC l
    rw [mul_apply_eq_sum_of_col_vanish (A.mul B) C hN₂,
      mul_apply_eq_sum_of_row_vanish A (B.mul C) hN₁]
    calc
      ∑ n ∈ Finset.range N₂, A.mul B k n * C n l
          = ∑ n ∈ Finset.range N₂, ∑ m ∈ Finset.range N₁, A k m * B m n * C n l :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_apply_eq_sum_of_row_vanish A B hN₁, Matrix.sum_mul]
      _ = ∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range N₂, A k m * (B m n * C n l) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_assoc _ _ _
      _ = ∑ m ∈ Finset.range N₁, A k m * B.mul C m l :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [mul_apply_eq_sum_of_col_vanish B C hN₂, Matrix.mul_sum]

theorem IsLowerTriangular.mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) : IsLowerTriangular (A.mul B) :=
  fun k l hkl ↦ by
    rw [mul_apply_of_isLowerTriangular_left hA]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [hB m l (by omega), Matrix.mul_zero]

theorem IsLowerUnitriangular.mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsLowerUnitriangular A) (hB : IsLowerUnitriangular B) :
    IsLowerUnitriangular (A.mul B) := by
  refine ⟨hA.1.mul hB.1, fun k ↦ ?_⟩
  rw [mul_apply_of_isLowerTriangular_left hA.1, Finset.sum_range_succ, hA.2 k, hB.2 k,
    Matrix.mul_one, Finset.sum_eq_zero fun m hm ↦ by
      rw [hB.1 m k (Finset.mem_range.mp hm), Matrix.mul_zero], zero_add]

theorem IsUpperTriangular.mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsUpperTriangular A) (hB : IsUpperTriangular B) : IsUpperTriangular (A.mul B) := by
  rw [← isLowerTriangular_transpose_iff, transpose_mul]
  exact (isLowerTriangular_transpose_iff.mpr hB).mul (isLowerTriangular_transpose_iff.mpr hA)

theorem IsBlockDiag.mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsBlockDiag A) (hB : IsBlockDiag B) : IsBlockDiag (A.mul B) :=
  fun k l hkl ↦ by rw [mul_of_isBlockDiag_left hA, hB k l hkl, Matrix.mul_zero]

theorem IsBanded.mul {D : ℕ} {a₁ a₂ b₁ b₂ : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsBanded a₁ a₂ A) (hB : IsBanded b₁ b₂ B) : IsBanded (a₁ + b₁) (a₂ + b₂) (A.mul B) :=
  ⟨fun k l hkl ↦ by
    rw [mul_apply_eq_sum_of_row_vanish A B (N := k + a₁ + 1) (fun m hm ↦ hA.1 k m (by omega))]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [hB.1 m l (by omega), Matrix.mul_zero],
   fun k l hlk ↦ by
    rw [mul_apply_eq_sum_of_col_vanish A B (N := l + b₂ + 1) (fun m hm ↦ hB.2 m l (by omega))]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [hA.2 k m (by omega), Matrix.zero_mul]⟩

/-- Finite-sum reduction for `A.mulVec v` when `A` vanishes on row `k` from `N` onwards. -/
theorem mulVec_apply_eq_sum_of_row_vanish {D : ℕ} (A : GradedBlockMat D ℂ) {M : Type*}
    [AddCommMonoid M] [Module ℂ M] (v : GradedBlockVec D M) {k N : ℕ}
    (hA : ∀ m : ℕ, N ≤ m → A k m = 0) (α : GradeIdx D k) :
    A.mulVec v k α = ∑ m ∈ Finset.range N, ∑ β : GradeIdx D m, A k m α β • v m β := by
  rw [mulVec_def]
  refine finsum_eq_finsetSum_of_support_subset _ fun m hm ↦ ?_
  rw [Function.mem_support] at hm; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge; exact hm (by simp [hA m (Nat.le_of_not_lt hge)])

/-- Finite-sum formula for `S.mulVec v` when `S` is block lower triangular. -/
theorem mulVec_apply_of_isLowerTriangular {D : ℕ} {S : GradedBlockMat D ℂ}
    (hS : IsLowerTriangular S) {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (v : GradedBlockVec D M) (k : ℕ) (α : GradeIdx D k) :
    S.mulVec v k α = ∑ l ∈ Finset.range (k + 1), ∑ β : GradeIdx D l, S k l α β • v l β :=
  mulVec_apply_eq_sum_of_row_vanish S v (fun l hl ↦ hS k l (by omega)) α

@[simp, grind =] theorem one_mulVec {D : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (v : GradedBlockVec D M) : (1 : GradedBlockMat D ℂ).mulVec v = v :=
  GradedBlockVec.ext fun k α ↦ by
    rw [mulVec_apply_of_isLowerTriangular isBlockDiag_one.isLowerTriangular, Finset.sum_range_succ,
      Finset.sum_eq_zero fun l hl ↦ by
        simp [one_apply_of_ne (Nat.ne_of_gt (Finset.mem_range.mp hl))],
      zero_add, one_apply_diag]
    simp [Matrix.one_apply]

@[simp, grind =] theorem zero_mulVec {D : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (v : GradedBlockVec D M) : (0 : GradedBlockMat D ℂ).mulVec v = 0 :=
  GradedBlockVec.ext fun _ _ ↦ by simp [mulVec_def]

@[simp] theorem mulVec_zero {D : ℕ} (A : GradedBlockMat D ℂ) {M : Type*} [AddCommMonoid M]
    [Module ℂ M] : A.mulVec (0 : GradedBlockVec D M) = 0 :=
  GradedBlockVec.ext fun _ _ ↦ by simp [mulVec_def]

theorem mulVec_add_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ} (hA : IsRowFinite A)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (v w : GradedBlockVec D M) :
    A.mulVec (v + w) = A.mulVec v + A.mulVec w := GradedBlockVec.ext fun k α ↦ by
  obtain ⟨N, hN⟩ := hA k
  rw [GradedBlockVec.add_apply, mulVec_apply_eq_sum_of_row_vanish A (v + w) hN,
    mulVec_apply_eq_sum_of_row_vanish A v hN, mulVec_apply_eq_sum_of_row_vanish A w hN,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ smul_add _ _ _

theorem mulVec_smul_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ} (hA : IsRowFinite A)
    {M : Type*} [AddCommMonoid M] [Module ℂ M] (c : ℂ) (v : GradedBlockVec D M) :
    A.mulVec (c • v) = c • A.mulVec v := GradedBlockVec.ext fun k α ↦ by
  obtain ⟨N, hN⟩ := hA k
  rw [GradedBlockVec.smul_apply, mulVec_apply_eq_sum_of_row_vanish A (c • v) hN,
    mulVec_apply_eq_sum_of_row_vanish A v hN, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

theorem add_mulVec_of_isRowFinite {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsRowFinite A) (hB : IsRowFinite B) {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (v : GradedBlockVec D M) : (A + B).mulVec v = A.mulVec v + B.mulVec v :=
  GradedBlockVec.ext fun k α ↦ by
    obtain ⟨N, hN₁, hN₂⟩ := hA.common_vanish hB k
    have hAB : ∀ m, N ≤ m → (A + B) k m = 0 := fun m hm ↦ by simp [hN₁ m hm, hN₂ m hm]
    rw [GradedBlockVec.add_apply, mulVec_apply_eq_sum_of_row_vanish (A + B) v hAB,
      mulVec_apply_eq_sum_of_row_vanish A v hN₁, mulVec_apply_eq_sum_of_row_vanish B v hN₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ add_smul _ _ _

/-- Action compatibility `(A.mul B).mulVec v = A.mulVec (B.mulVec v)` for row-finite `A, B`. -/
theorem mulVec_mulVec {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : IsRowFinite A) (hB : IsRowFinite B) {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (v : GradedBlockVec D M) : (A.mul B).mulVec v = A.mulVec (B.mulVec v) :=
  GradedBlockVec.ext fun k α ↦ by
    obtain ⟨N₁, hN₁⟩ := hA k; obtain ⟨N₂, hN₂⟩ := (hA.mul hB) k
    let K : ℕ := max N₂ ((Finset.range N₁).sup fun m ↦ Classical.choose (hB m))
    have hAB_K : ∀ n, K ≤ n → A.mul B k n = 0 := fun n hn ↦ hN₂ n (le_trans (le_max_left _ _) hn)
    rw [mulVec_apply_eq_sum_of_row_vanish (A.mul B) v hAB_K,
      mulVec_apply_eq_sum_of_row_vanish A (B.mulVec v) hN₁]
    calc
      ∑ n ∈ Finset.range K, ∑ γ : GradeIdx D n, A.mul B k n α γ • v n γ
          = ∑ n ∈ Finset.range K, ∑ m ∈ Finset.range N₁,
              ∑ γ : GradeIdx D n, ∑ β : GradeIdx D m, A k m α β • (B m n β γ • v n γ) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [mul_apply_eq_sum_of_row_vanish A B hN₁, Matrix.sum_apply, Finset.sum_smul]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Matrix.mul_apply, Finset.sum_smul]
                exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
      _ = ∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range K,
            ∑ β : GradeIdx D m, ∑ γ : GradeIdx D n, A k m α β • (B m n β γ • v n γ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ m ∈ Finset.range N₁, ∑ β : GradeIdx D m,
            A k m α β • ∑ n ∈ Finset.range K, ∑ γ : GradeIdx D n, B m n β γ • v n γ :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.smul_sum]
      _ = ∑ m ∈ Finset.range N₁, ∑ β : GradeIdx D m, A k m α β • B.mulVec v m β :=
            Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun _ _ ↦ by
              have hBm : ∀ n, K ≤ n → B m n = 0 := fun n hn ↦
                Classical.choose_spec (hB m) n (le_trans
                  (le_trans (Finset.le_sup (f := fun j ↦ Classical.choose (hB j)) hm)
                    (le_max_right _ _)) hn)
              rw [mulVec_apply_eq_sum_of_row_vanish B v hBm]

/-- Auxiliary forward-substitution recursion for `(S⁻¹)_{[l + d],[l]}`. -/
noncomputable def unitriInvAux {D : ℕ} (S : GradedBlockMat D ℂ) (l : ℕ) :
    ∀ d : ℕ, Matrix (GradeIdx D (l + d)) (GradeIdx D l) ℂ
  | 0 => 1
  | d + 1 => -∑ j : Fin (d + 1), S (l + (d + 1)) (l + j.1) * unitriInvAux S l j.1

/-- Constructive semi-infinite inverse `S⁻¹` of a block lower unitriangular matrix `S`. -/
noncomputable def unitriInv {D : ℕ} (S : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  fun k l ↦
    if h : l ≤ k then (Nat.add_sub_of_le h : l + (k - l) = k) ▸ unitriInvAux S l (k - l) else 0

private theorem cast_unitriInvAux {D : ℕ} (S : GradedBlockMat D ℂ) {l d d' k : ℕ}
    (h' : l + d' = k) (hd : d' = d) (h : l + d = k) :
    (h' ▸ unitriInvAux S l d') = (h ▸ unitriInvAux S l d) := by subst hd; subst h; rfl

private theorem unitriInv_eq_aux {D : ℕ} (S : GradedBlockMat D ℂ) (l d : ℕ) :
    S.unitriInv (l + d) l = unitriInvAux S l d := by
  have hle : l ≤ l + d := Nat.le_add_right l d
  rw [unitriInv, dite_eq_left hle]
  exact cast_unitriInvAux S (Nat.add_sub_of_le hle) (Nat.add_sub_cancel_left l d) rfl

theorem isLowerUnitriangular_unitriInv {D : ℕ} (S : GradedBlockMat D ℂ) :
    IsLowerUnitriangular S.unitriInv :=
  ⟨fun _ _ hkl ↦ by simp [unitriInv, Nat.not_le_of_gt hkl],
   fun k ↦ by simpa [unitriInvAux] using unitriInv_eq_aux S k 0⟩

@[simp, grind =] theorem unitriInv_diag {D : ℕ} (S : GradedBlockMat D ℂ) (k : ℕ) :
    S.unitriInv k k = 1 := (isLowerUnitriangular_unitriInv S).2 k

/-- First block subdiagonal of `S.unitriInv` equals `-S (k + 1) k`. -/
@[simp, grind =] theorem unitriInv_succ_self {D : ℕ} (S : GradedBlockMat D ℂ) (k : ℕ) :
    S.unitriInv (k + 1) k = -S (k + 1) k := by
  simpa [unitriInvAux, Fin.sum_univ_one] using unitriInv_eq_aux S k 1

/-- Right inverse identity `S S⁻¹ = 1` for any block lower unitriangular matrix `S`. -/
theorem mul_unitriInv {D : ℕ} {S : GradedBlockMat D ℂ} (hS : IsLowerUnitriangular S) :
    S.mul S.unitriInv = 1 := by
  have hInv := isLowerUnitriangular_unitriInv S
  refine ext fun k l ↦ ?_
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [(hS.1.mul hInv.1) k l hkl, one_apply_of_ne (Nat.ne_of_lt hkl)]
  · rw [(hS.mul hInv).2 k, one_apply_diag]
  · obtain ⟨d, rfl⟩ : ∃ d, k = l + (d + 1) := ⟨k - l - 1, by omega⟩
    rw [one_apply_of_ne (by omega), mul_apply_of_isLowerTriangular_left hS.1]
    have hsplit : ∑ m ∈ Finset.range (l + (d + 1) + 1), S (l + (d + 1)) m * S.unitriInv m l =
        ∑ m ∈ Finset.Icc l (l + (d + 1)), S (l + (d + 1)) m * S.unitriInv m l :=
      (Finset.sum_subset (fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega)
        fun m hm hnot ↦ by
          rw [Finset.mem_range] at hm; rw [Finset.mem_Icc, not_and_or] at hnot
          rcases hnot with hlt | hgt
          · rw [hInv.1 m l (by omega), Matrix.mul_zero]
          · omega).symm
    have hbij : ∑ m ∈ Finset.Icc l (l + (d + 1)), S (l + (d + 1)) m * S.unitriInv m l =
        ∑ j : Fin (d + 2), S (l + (d + 1)) (l + j.1) * S.unitriInv (l + j.1) l :=
      (Finset.sum_bij (fun (j : Fin (d + 2)) _ ↦ l + j.1)
        (fun _ _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun m hm ↦ ⟨⟨m - l, by rw [Finset.mem_Icc] at hm; omega⟩, Finset.mem_univ _,
          by dsimp only; rw [Finset.mem_Icc] at hm; omega⟩)
        fun _ _ ↦ rfl).symm
    rw [hsplit, hbij, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, hS.2 (l + (d + 1)), Matrix.one_mul, unitriInv_eq_aux]
    rw [unitriInvAux]; abel

/-- Left inverse identity `S⁻¹ S = 1` for any block lower unitriangular matrix `S`. -/
theorem unitriInv_mul {D : ℕ} {S : GradedBlockMat D ℂ} (hS : IsLowerUnitriangular S) :
    S.unitriInv.mul S = 1 := by
  have hInv := isLowerUnitriangular_unitriInv S
  have h1 := mul_assoc (C := S.unitriInv.mul S.unitriInv.unitriInv)
    (Or.inl ⟨hInv.1.isRowFinite, hS.1.isRowFinite⟩)
  have h2 := (mul_assoc (C := S.unitriInv.unitriInv)
    (Or.inl ⟨hS.1.isRowFinite, hInv.1.isRowFinite⟩)).symm
  calc
    S.unitriInv.mul S = (S.unitriInv.mul S).mul (S.unitriInv.mul S.unitriInv.unitriInv) := by
      rw [mul_unitriInv hInv, mul_one]
    _ = S.unitriInv.mul ((S.mul S.unitriInv).mul S.unitriInv.unitriInv) := by rw [h1, h2]
    _ = 1 := by rw [mul_unitriInv hS, one_mul, mul_unitriInv hInv]

/-- Involution `(S.unitriInv).unitriInv = S` for block lower unitriangular `S`. -/
theorem unitriInv_unitriInv {D : ℕ} {S : GradedBlockMat D ℂ} (hS : IsLowerUnitriangular S) :
    S.unitriInv.unitriInv = S := by
  have hInv := isLowerUnitriangular_unitriInv S
  have hInv₂ := isLowerUnitriangular_unitriInv S.unitriInv
  calc
    S.unitriInv.unitriInv = (S.mul S.unitriInv).mul S.unitriInv.unitriInv := by
      rw [mul_unitriInv hS, one_mul]
    _ = S.mul (S.unitriInv.mul S.unitriInv.unitriInv) :=
      mul_assoc (Or.inl ⟨hS.1.isRowFinite, hInv.1.isRowFinite⟩)
    _ = S := by rw [mul_unitriInv hInv, mul_one]

/-- Semi-infinite inverse of a block-diagonal matrix `H` formed by inverting each `H k k`. -/
noncomputable def blockDiagInv {D : ℕ} (H : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  fun k l ↦ if h : k = l then h ▸ (H k k)⁻¹ else 0

theorem blockDiagInv_def {D : ℕ} (H : GradedBlockMat D ℂ) (k l : ℕ) :
    H.blockDiagInv k l = if h : k = l then h ▸ (H k k)⁻¹ else 0 := rfl
@[simp, grind =] theorem blockDiagInv_apply_diag {D : ℕ} (H : GradedBlockMat D ℂ) (k : ℕ) :
    H.blockDiagInv k k = (H k k)⁻¹ := dite_eq_left rfl
theorem blockDiagInv_apply_of_ne {D : ℕ} (H : GradedBlockMat D ℂ) {k l : ℕ} (h : k ≠ l) :
    H.blockDiagInv k l = 0 := dite_eq_right h
@[simp] theorem isBlockDiag_blockDiagInv {D : ℕ} (H : GradedBlockMat D ℂ) :
    IsBlockDiag H.blockDiagInv := fun _ _ h ↦ blockDiagInv_apply_of_ne H h

theorem mul_blockDiagInv {D : ℕ} {H : GradedBlockMat D ℂ} (hH : IsBlockDiag H)
    (hdet : ∀ k : ℕ, IsUnit (H k k).det) : H.mul H.blockDiagInv = 1 := ext fun k l ↦ by
  rw [mul_of_isBlockDiag_left hH]
  by_cases hkl : k = l
  · subst hkl; rw [blockDiagInv_apply_diag, one_apply_diag, Matrix.mul_nonsing_inv _ (hdet k)]
  · rw [blockDiagInv_apply_of_ne H hkl, one_apply_of_ne hkl, Matrix.mul_zero]

theorem blockDiagInv_mul {D : ℕ} {H : GradedBlockMat D ℂ} (hH : IsBlockDiag H)
    (hdet : ∀ k : ℕ, IsUnit (H k k).det) : H.blockDiagInv.mul H = 1 := ext fun k l ↦ by
  rw [mul_of_isBlockDiag_right _ hH]
  by_cases hkl : k = l
  · subst hkl; rw [blockDiagInv_apply_diag, one_apply_diag, Matrix.nonsing_inv_mul _ (hdet k)]
  · rw [blockDiagInv_apply_of_ne H hkl, one_apply_of_ne hkl, Matrix.zero_mul]

/-- Upper-triangular part `A_+` (`(A_+)_{[k],[l]} = A_{[k],[l]}` for `k ≤ l`, `0` else). -/
def upperPart {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : GradedBlockMat D R :=
  fun k l ↦ if k ≤ l then A k l else 0
/-- Strictly lower-triangular part `A_-` (`(A_-)_{[k],[l]} = A_{[k],[l]}` for `l < k`, `0` else). -/
def strictLowerPart {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) : GradedBlockMat D R :=
  fun k l ↦ if l < k then A k l else 0

@[simp, grind =] theorem upperPart_apply {D : ℕ} {R : Type*} [Zero R]
    (A : GradedBlockMat D R) (k l : ℕ) : A.upperPart k l = if k ≤ l then A k l else 0 := rfl
@[simp, grind =] theorem strictLowerPart_apply {D : ℕ} {R : Type*} [Zero R]
    (A : GradedBlockMat D R) (k l : ℕ) : A.strictLowerPart k l = if l < k then A k l else 0 := rfl
theorem isUpperTriangular_upperPart {D : ℕ} {R : Type*} [Zero R] (A : GradedBlockMat D R) :
    IsUpperTriangular A.upperPart := fun _ _ hlk ↦ by simp [Nat.not_le_of_gt hlk]
theorem isStrictlyLowerTriangular_strictLowerPart {D : ℕ} {R : Type*} [Zero R]
    (A : GradedBlockMat D R) : IsStrictlyLowerTriangular A.strictLowerPart :=
  fun _ _ hkl ↦ by simp [Nat.not_lt_of_ge hkl]

/-- Decomposition `A = A_+ + A_-` into block upper-triangular and strictly lower-triangular parts.
-/
theorem eq_upperPart_add_strictLowerPart {D : ℕ} {R : Type*} [AddCommMonoid R]
    (A : GradedBlockMat D R) : A = A.upperPart + A.strictLowerPart := ext fun k l ↦ by
  by_cases hkl : k ≤ l <;> simp [hkl, Nat.not_lt_of_ge, Nat.lt_of_not_ge]

/-- Uniqueness of the splitting `A = U + L` into upper and strictly lower triangular blocks. -/
theorem eq_upperPart_and_strictLowerPart_of_add {D : ℕ} {R : Type*} [AddCommMonoid R]
    {A U L : GradedBlockMat D R} (hU : IsUpperTriangular U) (hL : IsStrictlyLowerTriangular L)
    (hsum : A = U + L) : U = A.upperPart ∧ L = A.strictLowerPart := by
  subst hsum; refine ⟨ext fun k l ↦ ?_, ext fun k l ↦ ?_⟩
  · by_cases hkl : k ≤ l
    · simp [hkl, hL k l hkl]
    · simp [hkl, hU k l (Nat.lt_of_not_ge hkl)]
  · by_cases hlk : l < k
    · simp [hlk, hU k l hlk]
    · simp [hlk, hL k l (Nat.le_of_not_gt hlk)]

/-- First block subdiagonal `β_{[k + 1]} := S_{[k + 1],[k]}`. -/
def firstSubdiag {D : ℕ} {R : Type*} (S : GradedBlockMat D R) (k : ℕ) :
    Matrix (GradeIdx D (k + 1)) (GradeIdx D k) R := S (k + 1) k

@[simp, grind =] theorem firstSubdiag_apply {D : ℕ} {R : Type*} (S : GradedBlockMat D R) (k : ℕ) :
    S.firstSubdiag k = S (k + 1) k := rfl

/-- `[l]`-truncation `A^{[l]}` on `TruncIdx D l`. -/
def trunc {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (l : ℕ) :
    Matrix (TruncIdx D l) (TruncIdx D l) R := Matrix.of fun i j ↦ A i.grade.1 j.grade.1 i.idx j.idx

theorem trunc_def {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (l : ℕ) :
    A.trunc l = Matrix.of fun i j ↦ A i.grade.1 j.grade.1 i.idx j.idx := rfl
@[simp, grind =] theorem trunc_apply {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (l : ℕ)
    (i j : TruncIdx D l) : A.trunc l i j = A i.grade.1 j.grade.1 i.idx j.idx := rfl
@[simp] theorem trunc_zero_mat {D : ℕ} {R : Type*} [Zero R] (l : ℕ) :
    (0 : GradedBlockMat D R).trunc l = 0 := rfl

@[simp] theorem trunc_one {D : ℕ} {R : Type*} [Zero R] [One R] (l : ℕ) :
    (1 : GradedBlockMat D R).trunc l = 1 := Matrix.ext fun i j ↦ by
  rw [trunc_apply, Matrix.one_apply]
  by_cases hk : i.grade = j.grade
  · rcases i with ⟨k₁, α₁⟩; rcases j with ⟨k₂, α₂⟩
    change k₁ = k₂ at hk; subst hk
    change (1 : GradedBlockMat D R) k₁.1 k₁.1 α₁ α₂ =
      if (⟨k₁, α₁⟩ : TruncIdx D l) = ⟨k₁, α₂⟩ then 1 else 0
    simp [Matrix.one_apply]
  · have hne : i ≠ j := fun h ↦ hk (congrArg TruncIdx.grade h)
    rw [one_apply_of_ne (Fin.val_ne_of_ne hk), Matrix.zero_apply, ite_eq_right hne]

@[simp, grind =] theorem trunc_transpose {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (l : ℕ) :
    A.transpose.trunc l = (A.trunc l)ᵀ := rfl
@[simp, grind =] theorem trunc_add {D : ℕ} {R : Type*} [Add R] (A B : GradedBlockMat D R) (l : ℕ) :
    (A + B).trunc l = A.trunc l + B.trunc l := rfl

/-- `[l]`-truncation commutes with multiplication when `A` is lower or `B` is upper triangular. -/
theorem trunc_mul {D : ℕ} {A B : GradedBlockMat D ℂ}
    (h : IsLowerTriangular A ∨ IsUpperTriangular B) (l : ℕ) :
    (A.mul B).trunc l = A.trunc l * B.trunc l := Matrix.ext fun i j ↦ by
  have hvan : ∀ m : ℕ, l ≤ m → A i.grade.1 m * B m j.grade.1 = 0 := fun m hm ↦ by
    rcases h with hA | hB
    · rw [hA i.grade.1 m (lt_of_lt_of_le i.grade.2 hm), Matrix.zero_mul]
    · rw [hB m j.grade.1 (lt_of_lt_of_le j.grade.2 hm), Matrix.mul_zero]
  have hsigma : ∑ r : TruncIdx D l, A.trunc l i r * B.trunc l r j =
      ∑ m : Fin l, ∑ γ : GradeIdx D m.1, A i.grade.1 m.1 i.idx γ * B m.1 j.grade.1 γ j.idx :=
    Fintype.sum_sigma (f := fun r : Σ m : Fin l, GradeIdx D m.1 ↦
      A i.grade.1 r.1.1 i.idx r.2 * B r.1.1 j.grade.1 r.2 j.idx)
  rw [trunc_apply, mul_apply_eq_sum_range_of_vanish A B hvan, Matrix.sum_apply, Matrix.mul_apply,
    hsigma, ← Fin.sum_univ_eq_sum_range (fun m ↦ (A i.grade.1 m * B m j.grade.1) i.idx j.idx) l]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply

/-- Column block `(A_{[r],[m]})_{r < k}` on `TruncIdx D k × GradeIdx D m`. -/
def colBlock {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (k m : ℕ) :
    Matrix (TruncIdx D k) (GradeIdx D m) R := Matrix.of fun i β ↦ A i.grade.1 m i.idx β
/-- Row block `(A_{[m],[c]})_{c < k}` on `GradeIdx D m × TruncIdx D k`. -/
def rowBlock {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (m k : ℕ) :
    Matrix (GradeIdx D m) (TruncIdx D k) R := Matrix.of fun α j ↦ A m j.grade.1 α j.idx

@[simp, grind =] theorem colBlock_apply {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (k m : ℕ)
    (i : TruncIdx D k) (β : GradeIdx D m) : A.colBlock k m i β = A i.grade.1 m i.idx β := rfl
@[simp, grind =] theorem rowBlock_apply {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (m k : ℕ)
    (α : GradeIdx D m) (j : TruncIdx D k) : A.rowBlock m k α j = A m j.grade.1 α j.idx := rfl
@[simp, grind =] theorem transpose_colBlock {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (k m : ℕ) :
    (A.colBlock k m)ᵀ = A.transpose.rowBlock m k := rfl
@[simp, grind =] theorem transpose_rowBlock {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (m k : ℕ) :
    (A.rowBlock m k)ᵀ = A.transpose.colBlock k m := rfl

/-- Partitioning `A^{[k + 1]}` along `TruncIdx.splitSuccEquiv D k`. -/
theorem reindex_trunc_succ {D : ℕ} {R : Type*} (A : GradedBlockMat D R) (k : ℕ) :
    Matrix.reindex (TruncIdx.splitSuccEquiv D k) (TruncIdx.splitSuccEquiv D k) (A.trunc (k + 1)) =
      Matrix.fromBlocks (A.trunc k) (A.colBlock k k) (A.rowBlock k k) (A k k) := by
  ext (i | α) (j | β) <;> rfl

/-- Determinant of `[l]`-truncation of a block lower-triangular matrix. -/
theorem det_trunc_of_isLowerTriangular {D : ℕ} {R : Type*} [CommRing R]
    {A : GradedBlockMat D R} (hA : IsLowerTriangular A) (l : ℕ) :
    (A.trunc l).det = ∏ m : Fin l, (A m.1 m.1).det := by
  induction l with
  | zero => have _ : IsEmpty (TruncIdx D 0) := ⟨fun i ↦ Fin.elim0 i.grade⟩; simp
  | succ k ih =>
    have hdet := Matrix.det_reindex_self (TruncIdx.splitSuccEquiv D k) (A.trunc (k + 1))
    have hzero : A.colBlock k k = 0 := Matrix.ext fun i β ↦ by
      rw [colBlock_apply, hA i.grade.1 k i.grade.2]; rfl
    rw [reindex_trunc_succ] at hdet
    rw [← hdet, hzero, Matrix.det_fromBlocks_zero₁₂, ih, Fin.prod_univ_castSucc]; rfl

/-- Determinant of `[l]`-truncation of a block upper-triangular matrix. -/
theorem det_trunc_of_isUpperTriangular {D : ℕ} {R : Type*} [CommRing R]
    {A : GradedBlockMat D R} (hA : IsUpperTriangular A) (l : ℕ) :
    (A.trunc l).det = ∏ m : Fin l, (A m.1 m.1).det :=
  ((Matrix.det_transpose (A.trunc l)).symm.trans
    (det_trunc_of_isLowerTriangular (isLowerTriangular_transpose_iff.mpr hA) l)).trans
    (Finset.prod_congr rfl fun m _ ↦ Matrix.det_transpose (A m.1 m.1))

@[simp] theorem det_trunc_of_isLowerUnitriangular {D : ℕ} {R : Type*} [CommRing R]
    {S : GradedBlockMat D R} (hS : IsLowerUnitriangular S) (l : ℕ) : (S.trunc l).det = 1 := by
  rw [det_trunc_of_isLowerTriangular hS.1]
  exact Finset.prod_eq_one fun m _ ↦ by rw [hS.2 m.1, Matrix.det_one]

end GradedBlockMat

end Papers.arxiv_1511_09129
