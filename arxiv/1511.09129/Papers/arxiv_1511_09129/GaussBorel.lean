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

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_1511_09129.GradedBlock

/-!
# Last-Block Quasideterminants and Non-Symmetric Gauss–Borel / Cholesky Factorization

This module formalizes last-block Olver–Gel'fand quasideterminants `Θ_*`, Schur determinant
ratios, and the non-symmetric Gauss–Borel and symmetric Cholesky factorizations of semi-infinite
graded block matrices from Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral
transformations for multivariate orthogonal polynomials and multispectral Toda hierarchies*
(`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1511.09129».quasiDetLast`,
  `Papers.«arxiv-1511.09129».det_fromBlocks_eq_det_mul_det_quasiDetLast`,
  `Papers.«arxiv-1511.09129».quasiDetLast_unit_eq_det_div`: last-block quasideterminant
  `Θ_*(fromBlocks A B C D) = D - C A⁻¹ B` over arbitrary `ℂ`-modules on the right column,
  Schur determinant factorization, and `1 × 1` determinant ratio.
* `Papers.«arxiv-1511.09129».IsGaussBorelFactorization`,
  `Papers.«arxiv-1511.09129».IsQuasiDefiniteMat`: Gauss–Borel factorization
  `G = S₁⁻¹ H (S₂⁻¹)ᵀ` and block-principal-minor quasidefiniteness `∀ k, (G.trunc k).det ≠ 0`.
* `Papers.«arxiv-1511.09129».gaussBorelS₁`, `Papers.«arxiv-1511.09129».gaussBorelH`,
  `Papers.«arxiv-1511.09129».gaussBorelS₂`,
  `Papers.«arxiv-1511.09129».exists_gaussBorel_iff_isQuasiDefiniteMat`,
  `Papers.«arxiv-1511.09129».IsGaussBorelFactorization.unique`: constructive existence,
  uniqueness, explicit block formulas, symmetric Cholesky specialization (`symm_factors_eq`), and
  quasideterminant formula `(S₁⁻¹)_{[k],[l]} = Θ_*(G^{[l+1]}_k) Θ_*(G^{[l+1]})⁻¹`
  (`unitriInv_block_eq_quasiDetLast_mul_inv`).

## Source correspondence

* `main.tex`, Subsection 1.3 (`\label{qd1}`, `\label{cholesky}`,
  lines 478–504) and Section 4 (lines 1881–1886, 1967–1970).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

open scoped Matrix

/-- Last-block Olver–Gel'fand quasideterminant `Θ_*(fromBlocks A B C D) = D - C A⁻¹ B`,
accepting matrix blocks valued in any `ℂ`-module `V` along the right column. -/
noncomputable def quasiDetLast {m n p : Type*} {V : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V]
    (A : Matrix m m ℂ) (B : Matrix m p V) (C : Matrix n m ℂ) (D_blk : Matrix n p V) :
    Matrix n p V :=
  Matrix.of fun i j ↦ D_blk i j - ∑ r : m, (C * A⁻¹) i r • B r j

theorem quasiDetLast_def {m n p : Type*} {V : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V]
    (A : Matrix m m ℂ) (B : Matrix m p V) (C : Matrix n m ℂ) (D_blk : Matrix n p V) :
    quasiDetLast A B C D_blk =
      Matrix.of fun i j ↦ D_blk i j - ∑ r : m, (C * A⁻¹) i r • B r j := rfl

@[simp, grind =] theorem quasiDetLast_apply {m n p : Type*} {V : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V]
    (A : Matrix m m ℂ) (B : Matrix m p V) (C : Matrix n m ℂ) (D_blk : Matrix n p V) (i : n)
    (j : p) : quasiDetLast A B C D_blk i j = D_blk i j - ∑ r : m, (C * A⁻¹) i r • B r j := rfl

/-- Over `ℂ`, `quasiDetLast A B C D_blk = D_blk - C * A⁻¹ * B`. -/
theorem quasiDetLast_eq_sub_mul {m n p : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix m p ℂ) (C : Matrix n m ℂ) (D_blk : Matrix n p ℂ) :
    quasiDetLast A B C D_blk = D_blk - C * A⁻¹ * B :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply]

/-- Right-column invariance of `quasiDetLast` under invertible right column transformations `T`:
`Θ_*(A T, B, C T, D_blk) = Θ_*(A, B, C, D_blk)`. -/
theorem quasiDetLast_mul_right_inv {m n p : Type*} {V : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V]
    (A T : Matrix m m ℂ) (B : Matrix m p V) (C : Matrix n m ℂ) (D_blk : Matrix n p V)
    (hT : IsUnit T.det) :
    quasiDetLast (A * T) B (C * T) D_blk = quasiDetLast A B C D_blk := by
  have hinv : (A * T)⁻¹ = T⁻¹ * A⁻¹ := Matrix.mul_inv_rev A T
  have hcancel : C * T * (T⁻¹ * A⁻¹) = C * A⁻¹ := by
    calc
      C * T * (T⁻¹ * A⁻¹) = (C * T * T⁻¹) * A⁻¹ := by simp [Matrix.mul_assoc]
      _ = C * A⁻¹ := by rw [Matrix.mul_nonsing_inv_cancel_right T C hT]
  ext i j
  simp only [quasiDetLast_apply, hinv, hcancel]

/-- Schur determinant factorization `det (fromBlocks A B C D) = det A * det (Θ_* M)` when
`IsUnit A.det`. -/
theorem det_fromBlocks_eq_det_mul_det_quasiDetLast {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (D_blk : Matrix n n ℂ) (hA : IsUnit A.det) :
    (Matrix.fromBlocks A B C D_blk).det = A.det * (quasiDetLast A B C D_blk).det := by
  rw [quasiDetLast_eq_sub_mul]
  exact Matrix.det_fromBlocks_of_mul_eq_left B D_blk (Matrix.nonsing_inv_mul_cancel_right A C hA)

/-- Scalar `1 × 1` bottom-right quasideterminant as ratio of determinants (`det M / det A`). -/
theorem quasiDetLast_unit_eq_det_div {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (B : Matrix m Unit ℂ) (C : Matrix Unit m ℂ) (D_blk : Matrix Unit Unit ℂ)
    (hA : A.det ≠ 0) :
    quasiDetLast A B C D_blk () () = (Matrix.fromBlocks A B C D_blk).det / A.det := by
  have hdet := det_fromBlocks_eq_det_mul_det_quasiDetLast A B C D_blk (Ne.isUnit hA)
  rw [Matrix.det_unique (quasiDetLast A B C D_blk)] at hdet
  exact eq_div_of_mul_eq hA (by simpa [mul_comm] using hdet.symm)

/-- Non-symmetric Gauss–Borel factorization `G = S₁⁻¹ H (S₂⁻¹)ᵀ`. -/
structure IsGaussBorelFactorization {D : ℕ} (G S₁ H S₂ : GradedBlockMat D ℂ) : Prop where
  /-- `S₁` is block lower unitriangular. -/
  lowerUnitri₁ : S₁.IsLowerUnitriangular
  /-- `S₂` is block lower unitriangular. -/
  lowerUnitri₂ : S₂.IsLowerUnitriangular
  /-- `H` is block diagonal. -/
  blockDiag : H.IsBlockDiag
  /-- Every diagonal block `H_{[k]}` is nonsingular. -/
  regularH : ∀ k : ℕ, IsUnit (H k k).det
  /-- Factorization identity `G = S₁⁻¹ H (S₂⁻¹)ᵀ`. -/
  eq_factor : G = S₁.unitriInv.mul (H.mul S₂.unitriInv.transpose)

/-- Quasidefiniteness of `G`: every principal block truncation `G^{[k]}` is nonsingular. -/
def IsQuasiDefiniteMat {D : ℕ} (G : GradedBlockMat D ℂ) : Prop :=
  ∀ k : ℕ, (G.trunc k).det ≠ 0

theorem isQuasiDefiniteMat_def {D : ℕ} (G : GradedBlockMat D ℂ) :
    IsQuasiDefiniteMat G ↔ ∀ k : ℕ, (G.trunc k).det ≠ 0 := Iff.rfl

private theorem sum_range_mul_eq_rowBlock_mul_trunc {D : ℕ} (A G : GradedBlockMat D ℂ)
    {k m : ℕ} (hmk : m < k) (α : GradeIdx D k) (β : GradeIdx D m) :
    (∑ r ∈ Finset.range k, (A k r * G r m) α β) =
      (A.rowBlock k k * G.trunc k) α (⟨⟨m, hmk⟩, β⟩ : TruncIdx D k) := by
  let j₀ : TruncIdx D k := ⟨⟨m, hmk⟩, β⟩
  let f : ℕ → ℂ := fun r ↦ (A k r * G r m) α β
  change (∑ r ∈ Finset.range k, f r) = (A.rowBlock k k * G.trunc k) α j₀
  rw [← Fin.sum_univ_eq_sum_range f k, Matrix.mul_apply]
  exact ((Fintype.sum_sigma (f := fun j : Σ r : Fin k, GradeIdx D r.1 ↦
    A k j.1.1 α j.2 * G j.1.1 m j.2 β)).trans
    (Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_apply (M := A k r.1) (N := G r.1 m)).symm)).symm

private theorem sum_range_mul_eq_rowBlock_mul_colBlock {D : ℕ} (A G : GradedBlockMat D ℂ)
    (m k : ℕ) (α : GradeIdx D m) (β : GradeIdx D k) :
    (∑ r ∈ Finset.range k, (A m r * G r k) α β) = (A.rowBlock m k * G.colBlock k k) α β := by
  let f : ℕ → ℂ := fun r ↦ (A m r * G r k) α β
  change (∑ r ∈ Finset.range k, f r) = (A.rowBlock m k * G.colBlock k k) α β
  rw [← Fin.sum_univ_eq_sum_range f k, Matrix.mul_apply]
  exact ((Fintype.sum_sigma (f := fun j : Σ r : Fin k, GradeIdx D r.1 ↦
    A m j.1.1 α j.2 * G j.1.1 k j.2 β)).trans
    (Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_apply (M := A m r.1) (N := G r.1 k)).symm)).symm

namespace IsGaussBorelFactorization

/-- Equivalent form `S₁ G = H (S₂⁻¹)ᵀ`. -/
theorem left_mul_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) : S₁.mul G = H.mul S₂.unitriInv.transpose := by
  rw [hf.eq_factor, ← GradedBlockMat.mul_assoc (Or.inl ⟨hf.lowerUnitri₁.1.isRowFinite,
    (GradedBlockMat.isLowerUnitriangular_unitriInv S₁).1.isRowFinite⟩),
    GradedBlockMat.mul_unitriInv hf.lowerUnitri₁, GradedBlockMat.one_mul]

/-- Right-multiplied form `G S₂ᵀ = S₁⁻¹ H`. -/
theorem right_mul_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) : G.mul S₂.transpose = S₁.unitriInv.mul H := by
  have hL₁ := (GradedBlockMat.isLowerUnitriangular_unitriInv S₁).1
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv S₂).1
  have hS₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hf.lowerUnitri₂.1
  rw [hf.eq_factor,
    GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hL₁.isRowFinite, hS₂T.isColFinite⟩)),
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hS₂T.isColFinite⟩)),
    ← GradedBlockMat.transpose_mul, GradedBlockMat.mul_unitriInv hf.lowerUnitri₂,
    GradedBlockMat.transpose_one, GradedBlockMat.mul_one]

/-- Cleared-denominator form `S₁ G S₂ᵀ = H`. -/
theorem cleared_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) : (S₁.mul G).mul S₂.transpose = H := by
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv S₂).1
  have hS₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hf.lowerUnitri₂.1
  rw [hf.left_mul_eq,
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hS₂T.isColFinite⟩)),
    ← GradedBlockMat.transpose_mul, GradedBlockMat.mul_unitriInv hf.lowerUnitri₂,
    GradedBlockMat.transpose_one, GradedBlockMat.mul_one]

/-- Truncation identity `G^{[l]} = (S₁⁻¹)^{[l]} H^{[l]} ((S₂⁻¹)ᵀ)^{[l]}`. -/
theorem trunc_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (l : ℕ) :
    G.trunc l = S₁.unitriInv.trunc l * (H.trunc l * S₂.unitriInv.transpose.trunc l) := by
  have hL₁ := (GradedBlockMat.isLowerUnitriangular_unitriInv S₁).1
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv S₂).1
  rw [hf.eq_factor, GradedBlockMat.trunc_mul (Or.inl hL₁) l,
    GradedBlockMat.trunc_mul (Or.inr hU₂) l]

/-- Determinant identity `det G^{[l]} = ∏_{m < l} det H_{[m]}`. -/
theorem det_trunc_eq_prod {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (l : ℕ) :
    (G.trunc l).det = ∏ m : Fin l, (H m.1 m.1).det := by
  have hdet₂ : (S₂.unitriInv.transpose.trunc l).det = 1 := by
    rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]
    exact GradedBlockMat.det_trunc_of_isLowerUnitriangular
      (GradedBlockMat.isLowerUnitriangular_unitriInv S₂) l
  rw [hf.trunc_eq l, Matrix.det_mul, Matrix.det_mul,
    GradedBlockMat.det_trunc_of_isLowerUnitriangular
      (GradedBlockMat.isLowerUnitriangular_unitriInv S₁),
    GradedBlockMat.det_trunc_of_isLowerTriangular hf.blockDiag.isLowerTriangular, hdet₂,
    one_mul, mul_one]

/-- Gauss–Borel factorizability implies `IsQuasiDefiniteMat G`. -/
theorem isQuasiDefiniteMat {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) : IsQuasiDefiniteMat G := fun k ↦ by
  rw [hf.det_trunc_eq_prod k]
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ IsUnit.ne_zero (hf.regularH m.1)

/-- Explicit row-block formula `(S₁)_{[k],[0..k-1]} = - G_{[k],[0..k-1]} (G^{[k]})⁻¹`. -/
theorem rowBlock_S₁_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (k : ℕ) :
    S₁.rowBlock k k = -G.rowBlock k k * (G.trunc k)⁻¹ := by
  have hdetG : IsUnit (G.trunc k).det := Ne.isUnit (hf.isQuasiDefiniteMat k)
  suffices hmul : S₁.rowBlock k k * G.trunc k = -G.rowBlock k k by
    calc
      S₁.rowBlock k k = S₁.rowBlock k k * G.trunc k * (G.trunc k)⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right (G.trunc k) (S₁.rowBlock k k) hdetG).symm
      _ = -G.rowBlock k k * (G.trunc k)⁻¹ := by rw [hmul]
  refine Matrix.ext fun α j ↦ ?_
  have hentry : (S₁.mul G) k j.grade.1 α j.idx = 0 := by
    rw [hf.left_mul_eq, GradedBlockMat.mul_of_isBlockDiag_left hf.blockDiag,
      GradedBlockMat.transpose_apply,
      (GradedBlockMat.isLowerUnitriangular_unitriInv S₂).1 j.grade.1 k j.grade.2,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_apply]
  have hj : (⟨⟨j.grade.1, j.grade.2⟩, j.idx⟩ : TruncIdx D k) = j := by
    rcases j with ⟨⟨m, hmk⟩, β⟩; rfl
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hf.lowerUnitri₁.1, Finset.sum_range_succ,
    hf.lowerUnitri₁.2 k, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply,
    sum_range_mul_eq_rowBlock_mul_trunc S₁ G j.grade.2 α j.idx, hj] at hentry
  rw [Matrix.neg_apply, GradedBlockMat.rowBlock_apply]; linear_combination hentry

/-- Explicit quasideterminant formula `H_{[k]} = Θ_*(G^{[k + 1]})`. -/
theorem diag_H_eq_quasiDetLast {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (k : ℕ) :
    H k k = quasiDetLast (G.trunc k) (G.colBlock k k) (G.rowBlock k k) (G k k) := by
  rw [quasiDetLast_eq_sub_mul]
  refine Matrix.ext fun α β ↦ ?_
  have hentry : (S₁.mul G) k k α β = H k k α β := by
    rw [hf.left_mul_eq, GradedBlockMat.mul_of_isBlockDiag_left hf.blockDiag,
      GradedBlockMat.transpose_apply, (GradedBlockMat.isLowerUnitriangular_unitriInv S₂).2 k,
      Matrix.transpose_one, Matrix.mul_one]
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hf.lowerUnitri₁.1, Finset.sum_range_succ,
    hf.lowerUnitri₁.2 k, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply,
    sum_range_mul_eq_rowBlock_mul_colBlock S₁ G k k α β, hf.rowBlock_S₁_eq k] at hentry
  simpa [sub_eq_add_neg, add_comm, Matrix.neg_mul] using hentry.symm

/-- Transpose symmetry: `(S₂, Hᵀ, S₁)` is a Gauss–Borel factorization of `Gᵀ`. -/
theorem transpose {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) :
    IsGaussBorelFactorization G.transpose S₂ H.transpose S₁ where
  lowerUnitri₁ := hf.lowerUnitri₂
  lowerUnitri₂ := hf.lowerUnitri₁
  blockDiag := GradedBlockMat.isBlockDiag_transpose_iff.mpr hf.blockDiag
  regularH k := by rw [GradedBlockMat.transpose_apply, Matrix.det_transpose]; exact hf.regularH k
  eq_factor := by
    have hL₂ := (GradedBlockMat.isLowerUnitriangular_unitriInv S₂).1
    have hHT := (GradedBlockMat.isBlockDiag_transpose_iff.mpr hf.blockDiag).isLowerTriangular
    conv_lhs => rw [hf.eq_factor]
    rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose]
    exact GradedBlockMat.mul_assoc (Or.inl ⟨hL₂.isRowFinite, hHT.isRowFinite⟩)

/-- Explicit row-block formula `((S₂)_{[k],[0..k-1]})ᵀ = - (G^{[k]})⁻¹ G_{[0..k-1],[k]}`. -/
theorem transpose_rowBlock_S₂_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (k : ℕ) :
    (S₂.rowBlock k k)ᵀ = -(G.trunc k)⁻¹ * G.colBlock k k := by
  have htr := congrArg Matrix.transpose (hf.transpose.rowBlock_S₁_eq k)
  have hinvT : ((G.trunc k)ᵀ)⁻¹ = ((G.trunc k)⁻¹)ᵀ :=
    Matrix.inv_eq_left_inv (by
      rw [← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ (Ne.isUnit (hf.isQuasiDefiniteMat k)), Matrix.transpose_one])
  simpa [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.neg_mul, hinvT] using htr

/-- Quasideterminant formula for rectangular blocks of `S₁⁻¹`: for every `l ≤ k`,
`(S₁⁻¹)_{[k],[l]} = Θ_*(G^{[l + 1]}_k) Θ_*(G^{[l + 1]})⁻¹`. -/
theorem unitriInv_block_eq_quasiDetLast_mul_inv {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) {k l : ℕ} :
    S₁.unitriInv k l = if l ≤ k then
      quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock k l) (G k l) *
        (quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock l l) (G l l))⁻¹
      else 0 := by
  split_ifs with hlk
  · have hU₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hf.lowerUnitri₂.1
    have hprod : (G.mul S₂.transpose) k l = S₁.unitriInv k l * H l l := by
      rw [hf.right_mul_eq, GradedBlockMat.mul_of_isBlockDiag_right _ hf.blockDiag]
    have hexpand : (G.mul S₂.transpose) k l =
        quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock k l) (G k l) := by
      rw [quasiDetLast_eq_sub_mul]
      refine Matrix.ext fun α β ↦ ?_
      have hcol : ∀ r, (G k r * (S₂ l r)ᵀ) α β = (S₂ l r * (G k r)ᵀ)ᵀ α β := fun r ↦ by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right G hU₂T, Finset.sum_range_succ,
        GradedBlockMat.transpose_apply, hf.lowerUnitri₂.2 l, Matrix.transpose_one, Matrix.mul_one,
        Matrix.add_apply, Matrix.sum_apply]
      have hsum : (∑ r ∈ Finset.range l, (G k r * S₂.transpose r l) α β) =
          (G.rowBlock k l * (S₂.rowBlock l l)ᵀ) α β := by
        have h1 := sum_range_mul_eq_rowBlock_mul_colBlock G S₂.transpose k l α β
        simpa [GradedBlockMat.transpose_rowBlock] using h1
      rw [hsum, hf.transpose_rowBlock_S₂_eq l]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    rw [hexpand] at hprod
    calc
      S₁.unitriInv k l = S₁.unitriInv k l * H l l * (H l l)⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right (H l l) (S₁.unitriInv k l) (hf.regularH l)).symm
      _ = quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock k l) (G k l) *
            (quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock l l) (G l l))⁻¹ := by
        rw [← hprod, hf.diag_H_eq_quasiDetLast l]
  · exact (GradedBlockMat.isLowerUnitriangular_unitriInv S₁).1 k l (Nat.lt_of_not_ge hlk)

/-- Uniqueness of the Gauss–Borel factorization `(S₁, H, S₂)`. -/
theorem unique {D : ℕ} {G S₁ H S₂ S₁' H' S₂' : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (hf' : IsGaussBorelFactorization G S₁' H' S₂') :
    S₁ = S₁' ∧ H = H' ∧ S₂ = S₂' := by
  refine ⟨GradedBlockMat.ext fun k l ↦ ?_, GradedBlockMat.ext fun k l ↦ ?_,
    GradedBlockMat.ext fun k l ↦ ?_⟩
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [hf.lowerUnitri₁.1 k l hkl, hf'.lowerUnitri₁.1 k l hkl]
    · rw [hf.lowerUnitri₁.2 k, hf'.lowerUnitri₁.2 k]
    · exact Matrix.ext fun α β ↦ congrArg (fun M ↦ M α ⟨⟨l, hlk⟩, β⟩)
        ((hf.rowBlock_S₁_eq k).trans (hf'.rowBlock_S₁_eq k).symm)
  · by_cases hkl : k = l
    · subst hkl; rw [hf.diag_H_eq_quasiDetLast k, hf'.diag_H_eq_quasiDetLast k]
    · rw [hf.blockDiag k l hkl, hf'.blockDiag k l hkl]
  · rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [hf.lowerUnitri₂.1 k l hkl, hf'.lowerUnitri₂.1 k l hkl]
    · rw [hf.lowerUnitri₂.2 k, hf'.lowerUnitri₂.2 k]
    · exact Matrix.ext fun α β ↦ congrArg (fun M ↦ M ⟨⟨l, hlk⟩, β⟩ α)
        ((hf.transpose_rowBlock_S₂_eq k).trans (hf'.transpose_rowBlock_S₂_eq k).symm)

/-- Symmetric Cholesky specialization: if `Gᵀ = G`, then `S₁ = S₂` and `Hᵀ = H`. -/
theorem symm_factors_eq {D : ℕ} {G S₁ H S₂ : GradedBlockMat D ℂ}
    (hf : IsGaussBorelFactorization G S₁ H S₂) (hsym : G.transpose = G) :
    S₁ = S₂ ∧ H.transpose = H := by
  obtain ⟨hS, hH, _⟩ := hf.unique (hsym ▸ hf.transpose)
  exact ⟨hS, hH.symm⟩

end IsGaussBorelFactorization

/-- Explicit `S₁` factor constructed from `G` via `-G_{[k],[0..k-1]} (G^{[k]})⁻¹`. -/
noncomputable def gaussBorelS₁ {D : ℕ} (G : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  fun k l ↦
    if hlt : l < k then Matrix.of fun α β ↦ (-G.rowBlock k k * (G.trunc k)⁻¹) α ⟨⟨l, hlt⟩, β⟩
    else if heq : k = l then heq ▸ 1 else 0

/-- Explicit diagonal `H` factor constructed from `G` via `Θ_*(G^{[k + 1]})`. -/
noncomputable def gaussBorelH {D : ℕ} (G : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  fun k l ↦
    if h : k = l then h ▸ quasiDetLast (G.trunc k) (G.colBlock k k) (G.rowBlock k k) (G k k) else 0

/-- Explicit `S₂` factor constructed from `G` as `gaussBorelS₁ Gᵀ`. -/
noncomputable def gaussBorelS₂ {D : ℕ} (G : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  gaussBorelS₁ G.transpose

theorem isLowerUnitriangular_gaussBorelS₁ {D : ℕ} (G : GradedBlockMat D ℂ) :
    (gaussBorelS₁ G).IsLowerUnitriangular :=
  ⟨fun _ _ hkl ↦ by simp [gaussBorelS₁, Nat.not_lt_of_gt hkl, Nat.ne_of_lt hkl],
   fun _ ↦ by simp [gaussBorelS₁]⟩

theorem isBlockDiag_gaussBorelH {D : ℕ} (G : GradedBlockMat D ℂ) : (gaussBorelH G).IsBlockDiag :=
  fun _ _ hkl ↦ by simp [gaussBorelH, hkl]

@[simp, grind =] theorem gaussBorelH_diag {D : ℕ} (G : GradedBlockMat D ℂ) (k : ℕ) :
    gaussBorelH G k k = quasiDetLast (G.trunc k) (G.colBlock k k) (G.rowBlock k k) (G k k) :=
  dite_eq_left rfl

theorem gaussBorelS₁_rowBlock {D : ℕ} (G : GradedBlockMat D ℂ) (k : ℕ) :
    (gaussBorelS₁ G).rowBlock k k = -G.rowBlock k k * (G.trunc k)⁻¹ :=
  Matrix.ext fun α ⟨⟨l, hl⟩, β⟩ ↦ by
    change gaussBorelS₁ G k l α β = (-G.rowBlock k k * (G.trunc k)⁻¹) α ⟨⟨l, hl⟩, β⟩
    simp [gaussBorelS₁, hl]

private theorem gaussBorelS₁_mul_lt {D : ℕ} {G : GradedBlockMat D ℂ} (hqd : IsQuasiDefiniteMat G)
    {k m : ℕ} (hmk : m < k) : ((gaussBorelS₁ G).mul G) k m = 0 := by
  have hL₁ := isLowerUnitriangular_gaussBorelS₁ G
  refine Matrix.ext fun α β ↦ ?_
  let j₀ : TruncIdx D k := ⟨⟨m, hmk⟩, β⟩
  have hcancel : (-G.rowBlock k k * (G.trunc k)⁻¹) * G.trunc k = -G.rowBlock k k :=
    Matrix.nonsing_inv_mul_cancel_right (G.trunc k) (-G.rowBlock k k) (Ne.isUnit (hqd k))
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1, Finset.sum_range_succ,
    hL₁.2 k, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
    sum_range_mul_eq_rowBlock_mul_trunc _ G hmk α β, gaussBorelS₁_rowBlock, hcancel]
  change (-G.rowBlock k k) α j₀ + G k m α β = 0
  rw [Matrix.neg_apply, GradedBlockMat.rowBlock_apply]
  exact neg_add_cancel (G k m α β)

private theorem gaussBorel_cleared_entry {D : ℕ} {G : GradedBlockMat D ℂ}
    (hqd : IsQuasiDefiniteMat G) :
    ((gaussBorelS₁ G).mul G).mul (gaussBorelS₂ G).transpose = gaussBorelH G := by
  have hL₁ := isLowerUnitriangular_gaussBorelS₁ G
  have hL₂ : (gaussBorelS₂ G).IsLowerUnitriangular :=
    isLowerUnitriangular_gaussBorelS₁ G.transpose
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hL₂.1
  have hqdT : IsQuasiDefiniteMat G.transpose := fun r ↦ by
    rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]; exact hqd r
  have hleft_diag : ∀ k : ℕ, ((gaussBorelS₁ G).mul G) k k = gaussBorelH G k k := fun k ↦
    Matrix.ext fun α β ↦ by
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1, Finset.sum_range_succ,
        hL₁.2 k, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, gaussBorelH_diag,
        quasiDetLast_eq_sub_mul, sum_range_mul_eq_rowBlock_mul_colBlock _ G k k α β,
        gaussBorelS₁_rowBlock]
      simp [sub_eq_add_neg, add_comm, Matrix.neg_mul]
  have hright_lt : ∀ m l : ℕ, m < l → (G.mul (gaussBorelS₂ G).transpose) m l = 0 := fun m l hml ↦ by
    have htr := congrArg Matrix.transpose (gaussBorelS₁_mul_lt hqdT hml)
    rw [Matrix.transpose_zero, ← GradedBlockMat.transpose_apply, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose] at htr
    exact htr
  refine GradedBlockMat.ext fun k l ↦ ?_
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rw [GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hL₁.1.isRowFinite, hU₂.isColFinite⟩)),
      GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1,
      isBlockDiag_gaussBorelH G k l (Nat.ne_of_lt hkl)]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [hright_lt m l (lt_of_lt_of_le (Finset.mem_range.mp hm) hkl), Matrix.mul_zero]
  · rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂, Finset.sum_range_succ,
      GradedBlockMat.transpose_apply, hL₂.2 k, Matrix.transpose_one, Matrix.mul_one, hleft_diag k,
      Finset.sum_eq_zero fun m hm ↦ by
        rw [gaussBorelS₁_mul_lt hqd (Finset.mem_range.mp hm), Matrix.zero_mul], zero_add]
  · rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂,
      isBlockDiag_gaussBorelH G k l (Nat.ne_of_gt hlk)]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [gaussBorelS₁_mul_lt hqd (lt_of_lt_of_le (Finset.mem_range.mp hm) hlk), Matrix.zero_mul]

/-- Constructive Gauss–Borel factorization from quasidefiniteness (`IsQuasiDefiniteMat G`). -/
theorem isGaussBorelFactorization_of_isQuasiDefiniteMat {D : ℕ} {G : GradedBlockMat D ℂ}
    (hqd : IsQuasiDefiniteMat G) :
    IsGaussBorelFactorization G (gaussBorelS₁ G) (gaussBorelH G) (gaussBorelS₂ G) where
  lowerUnitri₁ := isLowerUnitriangular_gaussBorelS₁ G
  lowerUnitri₂ := isLowerUnitriangular_gaussBorelS₁ G.transpose
  blockDiag := isBlockDiag_gaussBorelH G
  regularH k := by
    rw [gaussBorelH_diag]
    have hdet := Matrix.det_reindex_self (TruncIdx.splitSuccEquiv D k) (G.trunc (k + 1))
    rw [GradedBlockMat.reindex_trunc_succ,
      det_fromBlocks_eq_det_mul_det_quasiDetLast _ _ _ _ (Ne.isUnit (hqd k))] at hdet
    exact Ne.isUnit fun h0 ↦ hqd (k + 1) (by rw [← hdet, h0, mul_zero])
  eq_factor := by
    have hcleared := gaussBorel_cleared_entry hqd
    have hL₁ := isLowerUnitriangular_gaussBorelS₁ G
    have hL₂ : (gaussBorelS₂ G).IsLowerUnitriangular :=
      isLowerUnitriangular_gaussBorelS₁ G.transpose
    have hU₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hL₂.1
    have hU₂InvT := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
      (GradedBlockMat.isLowerUnitriangular_unitriInv (gaussBorelS₂ G)).1
    have hstep₁ : (gaussBorelS₁ G).mul G =
        (gaussBorelH G).mul (gaussBorelS₂ G).unitriInv.transpose := by
      calc
        (gaussBorelS₁ G).mul G
            = ((gaussBorelS₁ G).mul G).mul
                ((gaussBorelS₂ G).transpose.mul (gaussBorelS₂ G).unitriInv.transpose) := by
              rw [← GradedBlockMat.transpose_mul, GradedBlockMat.unitriInv_mul hL₂,
                GradedBlockMat.transpose_one, GradedBlockMat.mul_one]
        _ = (((gaussBorelS₁ G).mul G).mul (gaussBorelS₂ G).transpose).mul
              (gaussBorelS₂ G).unitriInv.transpose :=
              (GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂T.isColFinite,
                hU₂InvT.isColFinite⟩))).symm
        _ = (gaussBorelH G).mul (gaussBorelS₂ G).unitriInv.transpose := by rw [hcleared]
    calc
      G = ((gaussBorelS₁ G).unitriInv.mul (gaussBorelS₁ G)).mul G := by
            rw [GradedBlockMat.unitriInv_mul hL₁, GradedBlockMat.one_mul]
      _ = (gaussBorelS₁ G).unitriInv.mul ((gaussBorelS₁ G).mul G) :=
            GradedBlockMat.mul_assoc (Or.inl
              ⟨(GradedBlockMat.isLowerUnitriangular_unitriInv _).1.isRowFinite, hL₁.1.isRowFinite⟩)
      _ = (gaussBorelS₁ G).unitriInv.mul
            ((gaussBorelH G).mul (gaussBorelS₂ G).unitriInv.transpose) := by rw [hstep₁]

/-- Quasidefiniteness is equivalent to invertibility of all last-block quasideterminants
`Θ_*(G^{[k + 1]})`. -/
theorem isQuasiDefiniteMat_iff_forall_isUnit_quasiDetLast {D : ℕ} (G : GradedBlockMat D ℂ) :
    IsQuasiDefiniteMat G ↔ ∀ k : ℕ, IsUnit
      (quasiDetLast (G.trunc k) (G.colBlock k k) (G.rowBlock k k) (G k k)).det := by
  refine ⟨fun hqd k ↦ by
      simpa [gaussBorelH_diag] using
        (isGaussBorelFactorization_of_isQuasiDefiniteMat hqd).regularH k,
    fun hreg k ↦ ?_⟩
  induction k with
  | zero =>
    have _ : IsEmpty (TruncIdx D 0) := ⟨fun i ↦ Fin.elim0 i.grade⟩
    simp
  | succ k ih =>
    have hdet := Matrix.det_reindex_self (TruncIdx.splitSuccEquiv D k) (G.trunc (k + 1))
    rw [GradedBlockMat.reindex_trunc_succ,
      det_fromBlocks_eq_det_mul_det_quasiDetLast _ _ _ _ (Ne.isUnit ih)] at hdet
    rw [← hdet]
    exact mul_ne_zero ih (IsUnit.ne_zero (hreg k))

/-- `G` admits a Gauss–Borel factorization iff all block principal minors `det G^{[k]}` are
nonzero. -/
theorem exists_gaussBorel_iff_isQuasiDefiniteMat {D : ℕ} (G : GradedBlockMat D ℂ) :
    (∃ S₁ H S₂ : GradedBlockMat D ℂ, IsGaussBorelFactorization G S₁ H S₂) ↔
      IsQuasiDefiniteMat G :=
  ⟨fun ⟨_, _, _, hf⟩ ↦ hf.isQuasiDefiniteMat,
   fun hqd ↦ ⟨_, _, _, isGaussBorelFactorization_of_isQuasiDefiniteMat hqd⟩⟩

/-- Symmetric Cholesky factorization `G = S⁻¹ H (S⁻¹)ᵀ` for symmetric quasidefinite `G`:
invertibility of all last-block quasideterminants `Θ_*(G^{[k + 1]})` yields `S₁ = S₂ = S` with
symmetric diagonal blocks `H_{[k]}ᵀ = H_{[k]}` and explicit quasideterminant formulas for `H_{[k]}`
and `(S⁻¹)_{[k],[l]}`. -/
theorem cholesky_of_transpose_eq_of_quasiDetLast {D : ℕ} {G : GradedBlockMat D ℂ}
    (hsym : G.transpose = G)
    (hreg : ∀ k : ℕ, IsUnit
      (quasiDetLast (G.trunc k) (G.colBlock k k) (G.rowBlock k k) (G k k)).det) :
    let S := gaussBorelS₁ G
    let H := gaussBorelH G
    IsGaussBorelFactorization G S H S ∧
      (∀ k : ℕ, (H k k)ᵀ = H k k) ∧
      (∀ k : ℕ, H k k = quasiDetLast (G.trunc k) (G.colBlock k k) (G.rowBlock k k) (G k k)) ∧
      (∀ k l : ℕ, l ≤ k → S.unitriInv k l =
        quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock k l) (G k l) *
          (quasiDetLast (G.trunc l) (G.colBlock l l) (G.rowBlock l l) (G l l))⁻¹) := by
  have hqd := (isQuasiDefiniteMat_iff_forall_isUnit_quasiDetLast G).mpr hreg
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  obtain ⟨hS, hHT⟩ := hf.symm_factors_eq hsym
  have hf_sym : IsGaussBorelFactorization G (gaussBorelS₁ G) (gaussBorelH G) (gaussBorelS₁ G) :=
    hS ▸ hf
  refine ⟨hf_sym, fun k ↦ congrArg (fun M ↦ M k k) hHT, fun k ↦ gaussBorelH_diag G k,
    fun k l hlk ↦ ?_⟩
  have hblk := hf_sym.unitriInv_block_eq_quasiDetLast_mul_inv (k := k) (l := l)
  simpa [hlk] using hblk

end Papers.arxiv_1511_09129
