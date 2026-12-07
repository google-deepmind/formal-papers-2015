module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Anh Vu, Ha Van Hieu, Nguyen Anh Tuan,
   Cao Tran Tu Hai, Nguyen Thi Mong Tuyen, "Classification of Real Solvable Lie Algebras Whose
   Simply Connected Lie Groups Have Only Zero or Maximal Dimensional Coadjoint Orbits",
   arXiv:1504.04431 (v2), https://arxiv.org/abs/1504.04431. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1504_04431.ProportionalSimilarity

import PaperLib.LinearAlgebra.Charpoly.RealFactorization
import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# `GL_4(ℝ)` Canonical Forms and Omitted Invertible Real Jordan Families

This module formalizes under standard Lean axioms the `GL_4(ℝ)` matrix families and omitted
Jordan-family counterexamples associated with Proposition 3.4(4.1--4.14) of `arXiv:1504.04431v2`:

1. **Paper canonical families (`mat54_1`--`mat54_14`) and `InPaperMD54MatrixList`**:
   the fourteen matrix families listed in Proposition 3.4(4.1--4.14) of `arXiv:1504.04431v2`,
   together with invertibility proofs under their parameter constraints.
2. **Omitted invertible real Jordan families (`mat54_omitted_1`--`mat54_omitted_5`) and
   `InOmittedMD54MatrixList`**:
   the five additional invertible `4 × 4` real Jordan canonical families absent from
   Proposition 3.4(4.1--4.14), together with invertibility proofs and formal counterexample
   theorems (`not_isPropSimilar_inPaperMD54MatrixList_omitted_1` through
   `not_isPropSimilar_inPaperMD54MatrixList_omitted_5`) proving that none of these five families
   is proportionally similar to any matrix in `InPaperMD54MatrixList`, yielding
   `not_forall_isUnit_exists_inPaperMD54MatrixList`.

## Main declarations

* `Papers.arxiv_1504_04431.mat54_1` .. `Papers.arxiv_1504_04431.mat54_14`,
  `Papers.arxiv_1504_04431.InPaperMD54MatrixList`,
  `Papers.arxiv_1504_04431.isUnit_of_inPaperMD54MatrixList`
* `Papers.arxiv_1504_04431.mat54_omitted_1` .. `Papers.arxiv_1504_04431.mat54_omitted_5`,
  `Papers.arxiv_1504_04431.InOmittedMD54MatrixList`,
  `Papers.arxiv_1504_04431.isUnit_of_inOmittedMD54MatrixList`
* `Papers.arxiv_1504_04431.not_isPropSimilar_inPaperMD54MatrixList_omitted_1` ..
  `Papers.arxiv_1504_04431.not_isPropSimilar_inPaperMD54MatrixList_omitted_5`,
  `Papers.arxiv_1504_04431.not_forall_isUnit_exists_inPaperMD54MatrixList`

## Source correspondence

* Proposition 3.4(4.1--4.14): `mat54_1`--`mat54_14`, `InPaperMD54MatrixList`,
  `mat54_omitted_1`--`mat54_omitted_5`, `InOmittedMD54MatrixList`,
  `not_isPropSimilar_inPaperMD54MatrixList_omitted_1`--
  `not_isPropSimilar_inPaperMD54MatrixList_omitted_5`,
  `not_forall_isUnit_exists_inPaperMD54MatrixList`.

## Formalization notes

In `arXiv:1504.04431v2`, Proposition 3.4(4.1--4.14) lists fourteen families of invertible
`4 × 4` real matrices as canonical `GL_4(ℝ)` representatives up to proportional similarity. Five
invertible real Jordan canonical types in `GL_4(ℝ)` are absent from `4.1`--`4.14`:
`mat54_omitted_1` (two distinct nonzero real eigenvalues with Jordan block sizes `[1]` and
`[2, 1]`), `mat54_omitted_2` (a single nonzero real eigenvalue with Jordan block sizes
`[2, 1, 1]`), `mat54_omitted_3` (a single nonzero real eigenvalue with Jordan block sizes
`[2, 2]`), `mat54_omitted_4` (a single nonzero real eigenvalue with Jordan block sizes `[3, 1]`),
and `mat54_omitted_5` (a repeated complex-conjugate pair `e^{± i φ}` with non-diagonalizable
`4 × 4` real Jordan block). Each of these five invertible families is proved not proportionally
similar to any matrix in `InPaperMD54MatrixList`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1504_04431

/-! ### 1. The fourteen paper matrix families (`4.1`--`4.14`) and five omitted families -/

/-- Family `4.1`: `diag(λ₁, λ₂, λ₃, 1)` (`λ₁, λ₂, λ₃ ∈ ℝ \ {0, 1}` pairwise distinct). -/
def mat54_1 (lam₁ lam₂ lam₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam₁, 0, 0, 0;
     0, lam₂, 0, 0;
     0, 0, lam₃, 0;
     0, 0, 0, 1]

/-- Family `4.2`: `diag(λ₁, λ₂, 1, 1)` (`λ₁, λ₂ ∈ ℝ \ {0, 1}`, `λ₁ ≠ λ₂`). -/
def mat54_2 (lam₁ lam₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam₁, 0, 0, 0;
     0, lam₂, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Family `4.3`: `diag(λ, λ, 1, 1)` (`λ ∈ ℝ \ {0, 1}`). -/
def mat54_3 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 0, 0, 0;
     0, lam, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Family `4.4`: `diag(λ, 1, 1, 1)` (`λ ∈ ℝ \ {0, 1}`). -/
def mat54_4 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Family `4.5`: `I₄ = diag(1, 1, 1, 1)`. -/
def mat54_5 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Family `4.6`: `diag(λ₁, λ₂) ⊕ J₂(1)` (`λ₁, λ₂ ∈ ℝ \ {0, 1}`, `λ₁ ≠ λ₂`). -/
def mat54_6 (lam₁ lam₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam₁, 0, 0, 0;
     0, lam₂, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Family `4.7`: `diag(λ, λ) ⊕ J₂(1)` (`λ ∈ ℝ \ {0, 1}`). -/
def mat54_7 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 0, 0, 0;
     0, lam, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Family `4.8`: `J₂(λ) ⊕ J₂(1)` (`λ ∈ ℝ \ {0, 1}`). -/
def mat54_8 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 1, 0, 0;
     0, lam, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Family `4.9`: `[λ] ⊕ J₃(1)` (`λ ∈ ℝ \ {0, 1}`). -/
def mat54_9 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 0, 0, 0;
     0, 1, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Family `4.10`: `J₄(1)`. -/
def mat54_10 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     0, 1, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Family `4.11`: `R(φ) ⊕ diag(λ₁, λ₂)` (`λ₁, λ₂ ∈ ℝ \ {0}`, `λ₁ ≠ λ₂`, `φ ∈ (0, π)`). -/
noncomputable def mat54_11 (lam₁ lam₂ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0, 0;
     Real.sin φ, Real.cos φ, 0, 0;
     0, 0, lam₁, 0;
     0, 0, 0, lam₂]

/-- Family `4.12`: `R(φ) ⊕ diag(λ, λ)` (`λ ∈ ℝ \ {0}`, `φ ∈ (0, π)`). -/
noncomputable def mat54_12 (lam φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0, 0;
     Real.sin φ, Real.cos φ, 0, 0;
     0, 0, lam, 0;
     0, 0, 0, lam]

/-- Family `4.13`: `R(φ) ⊕ J₂(λ)` (`λ ∈ ℝ \ {0}`, `φ ∈ (0, π)`). -/
noncomputable def mat54_13 (lam φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0, 0;
     Real.sin φ, Real.cos φ, 0, 0;
     0, 0, lam, 1;
     0, 0, 0, lam]

/-- Family `4.14`: `R(φ) ⊕ [[λ, -μ], [μ, λ]]` (`λ ∈ ℝ`, `μ > 0`, `φ ∈ (0, π)`). -/
noncomputable def mat54_14 (lam μ φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0, 0;
     Real.sin φ, Real.cos φ, 0, 0;
     0, 0, lam, -μ;
     0, 0, μ, lam]

/-- Membership in the fourteen canonical `4 × 4` matrix normal-form families of `GL_4(ℝ)`
from `arXiv:1504.04431v2`, with the exact parameter conditions stated in the compiled source. -/
def InPaperMD54MatrixList (B : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∃ lam₁ lam₂ lam₃ : ℝ, lam₁ ≠ 0 ∧ lam₁ ≠ 1 ∧ lam₂ ≠ 0 ∧ lam₂ ≠ 1 ∧ lam₃ ≠ 0 ∧ lam₃ ≠ 1 ∧
    lam₁ ≠ lam₂ ∧ lam₂ ≠ lam₃ ∧ lam₃ ≠ lam₁ ∧ B = mat54_1 lam₁ lam₂ lam₃) ∨
  (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₁ ≠ 1 ∧ lam₂ ≠ 0 ∧ lam₂ ≠ 1 ∧ lam₁ ≠ lam₂ ∧
    B = mat54_2 lam₁ lam₂) ∨
  (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_3 lam) ∨
  (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_4 lam) ∨
  B = mat54_5 ∨
  (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₁ ≠ 1 ∧ lam₂ ≠ 0 ∧ lam₂ ≠ 1 ∧ lam₁ ≠ lam₂ ∧
    B = mat54_6 lam₁ lam₂) ∨
  (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_7 lam) ∨
  (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_8 lam) ∨
  (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_9 lam) ∨
  B = mat54_10 ∨
  (∃ lam₁ lam₂ φ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ lam₁ ≠ lam₂ ∧ φ ∈ Set.Ioo 0 Real.pi ∧
    B = mat54_11 lam₁ lam₂ φ) ∨
  (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_12 lam φ) ∨
  (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_13 lam φ) ∨
  (∃ lam μ φ : ℝ, 0 < μ ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_14 lam μ φ)

/-- Omitted `GL_4(ℝ)` Jordan family 1: `diag(λ, 1) ⊕ J₂(1)` with `λ ∈ ℝ \ {0, 1}` (two distinct
nonzero real eigenvalues, with Jordan block sizes `[1]` and `[2, 1]`). -/
def mat54_omitted_1 (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![lam, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Omitted `GL_4(ℝ)` Jordan family 2: `diag(1, 1) ⊕ J₂(1)` (single nonzero real eigenvalue with
Jordan block sizes `[2, 1, 1]`). -/
def mat54_omitted_2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Omitted `GL_4(ℝ)` Jordan family 3: `J₂(1) ⊕ J₂(1)` (single nonzero real eigenvalue with
Jordan block sizes `[2, 2]`). -/
def mat54_omitted_3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Omitted `GL_4(ℝ)` Jordan family 4: `[1] ⊕ J₃(1)` (single nonzero real eigenvalue with Jordan
block sizes `[3, 1]`). -/
def mat54_omitted_4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

/-- Omitted `GL_4(ℝ)` Jordan family 5: `[[R(φ), I₂], [0, R(φ)]]` with `φ ∈ (0, π)` (repeated
complex-conjugate eigenvalue pair `e^{± i φ}` with non-diagonalizable `4 × 4` real Jordan block). -/
noncomputable def mat54_omitted_5 (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos φ, -Real.sin φ, 1, 0;
     Real.sin φ, Real.cos φ, 0, 1;
     0, 0, Real.cos φ, -Real.sin φ;
     0, 0, Real.sin φ, Real.cos φ]

/-- Membership in the five omitted `GL_4(ℝ)` canonical families needed to complete the
fourteen-family matrix classification. -/
def InOmittedMD54MatrixList (B : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_omitted_1 lam) ∨
  B = mat54_omitted_2 ∨
  B = mat54_omitted_3 ∨
  B = mat54_omitted_4 ∨
  (∃ φ ∈ Set.Ioo 0 Real.pi, B = mat54_omitted_5 φ)

theorem mat54_1_def (lam₁ lam₂ lam₃ : ℝ) :
    mat54_1 lam₁ lam₂ lam₃ =
      !![lam₁, 0, 0, 0; 0, lam₂, 0, 0; 0, 0, lam₃, 0; 0, 0, 0, 1] := rfl
theorem mat54_10_def :
    mat54_10 = !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1] := rfl
theorem mat54_14_def (lam μ φ : ℝ) :
    mat54_14 lam μ φ =
      !![Real.cos φ, -Real.sin φ, 0, 0; Real.sin φ, Real.cos φ, 0, 0;
         0, 0, lam, -μ; 0, 0, μ, lam] := rfl
theorem mat54_omitted_5_def (φ : ℝ) :
    mat54_omitted_5 φ =
      !![Real.cos φ, -Real.sin φ, 1, 0; Real.sin φ, Real.cos φ, 0, 1;
         0, 0, Real.cos φ, -Real.sin φ; 0, 0, Real.sin φ, Real.cos φ] := rfl

theorem inPaperMD54MatrixList_def (B : Matrix (Fin 4) (Fin 4) ℝ) :
    InPaperMD54MatrixList B ↔
      (∃ lam₁ lam₂ lam₃ : ℝ, lam₁ ≠ 0 ∧ lam₁ ≠ 1 ∧ lam₂ ≠ 0 ∧ lam₂ ≠ 1 ∧
        lam₃ ≠ 0 ∧ lam₃ ≠ 1 ∧ lam₁ ≠ lam₂ ∧ lam₂ ≠ lam₃ ∧ lam₃ ≠ lam₁ ∧
        B = mat54_1 lam₁ lam₂ lam₃) ∨
      (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₁ ≠ 1 ∧ lam₂ ≠ 0 ∧ lam₂ ≠ 1 ∧ lam₁ ≠ lam₂ ∧
        B = mat54_2 lam₁ lam₂) ∨
      (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_3 lam) ∨
      (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_4 lam) ∨
      B = mat54_5 ∨
      (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₁ ≠ 1 ∧ lam₂ ≠ 0 ∧ lam₂ ≠ 1 ∧ lam₁ ≠ lam₂ ∧
        B = mat54_6 lam₁ lam₂) ∨
      (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_7 lam) ∨
      (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_8 lam) ∨
      (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_9 lam) ∨
      B = mat54_10 ∨
      (∃ lam₁ lam₂ φ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ lam₁ ≠ lam₂ ∧ φ ∈ Set.Ioo 0 Real.pi ∧
        B = mat54_11 lam₁ lam₂ φ) ∨
      (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_12 lam φ) ∨
      (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_13 lam φ) ∨
      (∃ lam μ φ : ℝ, 0 < μ ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_14 lam μ φ) := Iff.rfl

theorem inOmittedMD54MatrixList_def (B : Matrix (Fin 4) (Fin 4) ℝ) :
    InOmittedMD54MatrixList B ↔
      (∃ lam : ℝ, lam ≠ 0 ∧ lam ≠ 1 ∧ B = mat54_omitted_1 lam) ∨
      B = mat54_omitted_2 ∨
      B = mat54_omitted_3 ∨
      B = mat54_omitted_4 ∨
      (∃ φ ∈ Set.Ioo 0 Real.pi, B = mat54_omitted_5 φ) := Iff.rfl

/-! ### 2. Invertibility of paper and omitted `4 × 4` canonical matrices -/

private theorem det_fin_four_fromBlocks_22 (A B D : Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M = (Matrix.fromBlocks A B 0 D).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) :
    M.det = A.det * D.det := by
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

/-- Every matrix in `InPaperMD54MatrixList` is invertible (`IsUnit`). -/
theorem isUnit_of_inPaperMD54MatrixList {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : InPaperMD54MatrixList B) : IsUnit B := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rcases hB with
    ⟨lam₁, lam₂, lam₃, h1, -, h2, -, h3, -, -, -, -, rfl⟩ |
    ⟨lam₁, lam₂, h1, -, h2, -, -, rfl⟩ |
    ⟨lam, h1, -, rfl⟩ |
    ⟨lam, h1, -, rfl⟩ |
    rfl |
    ⟨lam₁, lam₂, h1, -, h2, -, -, rfl⟩ |
    ⟨lam, h1, -, rfl⟩ |
    ⟨lam, h1, -, rfl⟩ |
    ⟨lam, h1, -, rfl⟩ |
    rfl |
    ⟨lam₁, lam₂, φ, h1, h2, -, -, rfl⟩ |
    ⟨lam, φ, h1, -, rfl⟩ |
    ⟨lam, φ, h1, -, rfl⟩ |
    ⟨lam, μ, φ, hμ, -, rfl⟩
  · rw [det_fin_four_fromBlocks_22 !![lam₁, 0; 0, lam₂] 0 !![lam₃, 0; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1, h2, h3]
  · rw [det_fin_four_fromBlocks_22 !![lam₁, 0; 0, lam₂] 0 !![1, 0; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1, h2]
  · rw [det_fin_four_fromBlocks_22 !![lam, 0; 0, lam] 0 !![1, 0; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1]
  · rw [det_fin_four_fromBlocks_22 !![lam, 0; 0, 1] 0 !![1, 0; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1]
  · rw [det_fin_four_fromBlocks_22 !![1, 0; 0, 1] 0 !![1, 0; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two]
  · rw [det_fin_four_fromBlocks_22 !![lam₁, 0; 0, lam₂] 0 !![1, 1; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1, h2]
  · rw [det_fin_four_fromBlocks_22 !![lam, 0; 0, lam] 0 !![1, 1; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1]
  · rw [det_fin_four_fromBlocks_22 !![lam, 1; 0, lam] 0 !![1, 1; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1]
  · rw [det_fin_four_fromBlocks_22 !![lam, 0; 0, 1] !![0, 0; 1, 0] !![1, 1; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two, h1]
  · rw [det_fin_four_fromBlocks_22 !![1, 1; 0, 1] !![0, 0; 1, 0] !![1, 1; 0, 1] _
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [Matrix.det_fin_two]
  · rw [det_fin_four_fromBlocks_22 !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0
      !![lam₁, 0; 0, lam₂] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    have hrot : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two]
      have h00 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 0 = Real.cos φ := rfl
      have h01 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 1 = -Real.sin φ := rfl
      have h10 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 0 = Real.sin φ := rfl
      have h11 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 1 = Real.cos φ := rfl
      rw [h00, h01, h10, h11]
      linear_combination Real.cos_sq_add_sin_sq φ
    rw [hrot, one_mul, Matrix.det_fin_two]
    simp [h1, h2]
  · rw [det_fin_four_fromBlocks_22 !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0
      !![lam, 0; 0, lam] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    have hrot : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two]
      have h00 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 0 = Real.cos φ := rfl
      have h01 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 1 = -Real.sin φ := rfl
      have h10 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 0 = Real.sin φ := rfl
      have h11 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 1 = Real.cos φ := rfl
      rw [h00, h01, h10, h11]
      linear_combination Real.cos_sq_add_sin_sq φ
    rw [hrot, one_mul, Matrix.det_fin_two]
    simp [h1]
  · rw [det_fin_four_fromBlocks_22 !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0
      !![lam, 1; 0, lam] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    have hrot : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two]
      have h00 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 0 = Real.cos φ := rfl
      have h01 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 1 = -Real.sin φ := rfl
      have h10 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 0 = Real.sin φ := rfl
      have h11 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 1 = Real.cos φ := rfl
      rw [h00, h01, h10, h11]
      linear_combination Real.cos_sq_add_sin_sq φ
    rw [hrot, one_mul, Matrix.det_fin_two]
    simp [h1]
  · rw [det_fin_four_fromBlocks_22 !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0
      !![lam, -μ; μ, lam] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    have hrot : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two]
      have h00 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 0 = Real.cos φ := rfl
      have h01 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 1 = -Real.sin φ := rfl
      have h10 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 0 = Real.sin φ := rfl
      have h11 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 1 = Real.cos φ := rfl
      rw [h00, h01, h10, h11]
      linear_combination Real.cos_sq_add_sin_sq φ
    rw [hrot, one_mul, Matrix.det_fin_two]
    have d00 : !![lam, -μ; μ, lam] 0 0 = lam := rfl
    have d01 : !![lam, -μ; μ, lam] 0 1 = -μ := rfl
    have d10 : !![lam, -μ; μ, lam] 1 0 = μ := rfl
    have d11 : !![lam, -μ; μ, lam] 1 1 = lam := rfl
    rw [d00, d01, d10, d11]
    nlinarith [sq_nonneg lam, sq_pos_of_pos hμ]

/-- `mat54_omitted_1 lam` is invertible whenever `lam ≠ 0`. -/
theorem isUnit_mat54_omitted_1 {lam : ℝ} (h : lam ≠ 0) : IsUnit (mat54_omitted_1 lam) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [det_fin_four_fromBlocks_22 !![lam, 0; 0, 1] 0 !![1, 1; 0, 1] _
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  simp [Matrix.det_fin_two, h]

/-- `mat54_omitted_2` is invertible. -/
theorem isUnit_mat54_omitted_2 : IsUnit mat54_omitted_2 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [det_fin_four_fromBlocks_22 !![1, 0; 0, 1] 0 !![1, 1; 0, 1] _
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  simp [Matrix.det_fin_two]

/-- `mat54_omitted_3` is invertible. -/
theorem isUnit_mat54_omitted_3 : IsUnit mat54_omitted_3 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [det_fin_four_fromBlocks_22 !![1, 1; 0, 1] 0 !![1, 1; 0, 1] _
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  simp [Matrix.det_fin_two]

/-- `mat54_omitted_4` is invertible. -/
theorem isUnit_mat54_omitted_4 : IsUnit mat54_omitted_4 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [det_fin_four_fromBlocks_22 !![1, 0; 0, 1] !![0, 0; 1, 0] !![1, 1; 0, 1] _
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  simp [Matrix.det_fin_two]

/-- `mat54_omitted_5 φ` is invertible for every `φ : ℝ`. -/
theorem isUnit_mat54_omitted_5 (φ : ℝ) : IsUnit (mat54_omitted_5 φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [det_fin_four_fromBlocks_22 !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
    !![1, 0; 0, 1] !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] _
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
  have hrot : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] :
      Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two]
    have h00 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 0 = Real.cos φ := rfl
    have h01 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 0 1 = -Real.sin φ := rfl
    have h10 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 0 = Real.sin φ := rfl
    have h11 : !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] 1 1 = Real.cos φ := rfl
    rw [h00, h01, h10, h11]
    linear_combination Real.cos_sq_add_sin_sq φ
  rw [hrot, one_mul]
  exact one_ne_zero

/-- Every matrix in `InOmittedMD54MatrixList` is invertible (`IsUnit`). -/
theorem isUnit_of_inOmittedMD54MatrixList {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : InOmittedMD54MatrixList B) : IsUnit B := by
  rcases hB with ⟨lam, h0, -, rfl⟩ | rfl | rfl | rfl | ⟨φ, -, rfl⟩
  · exact isUnit_mat54_omitted_1 h0
  · exact isUnit_mat54_omitted_2
  · exact isUnit_mat54_omitted_3
  · exact isUnit_mat54_omitted_4
  · exact isUnit_mat54_omitted_5 φ

/-! ### 3. Separation of the five omitted families from `InPaperMD54MatrixList` -/

private theorem eval_sigmaBlockDiag_entry {K : Type*} [Semiring K] {p n : ℕ}
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) K)
    (k₁ k₂ : Fin p) (i : Fin (r k₁)) (j : Fin (r k₂)) (a b : Fin n)
    (ha : a = Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i⟩))
    (hb : b = Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j⟩)) :
    Matrix.sigmaBlockDiag r hsum B a b =
      if hk : k₁ = k₂ then B k₁ i (Fin.cast (congrArg r hk.symm) j) else 0 := by
  subst ha hb
  by_cases hk : k₁ = k₂
  · subst hk
    simp [Matrix.sigmaBlockDiag_apply_same]
  · simp [hk, Matrix.sigmaBlockDiag_apply_ne r hsum B hk]

private theorem finrank_ker_blockDiag22_field {K : Type*} [Field K]
    (A D : Matrix (Fin 2) (Fin 2) K) (M : Matrix (Fin 4) (Fin 4) K)
    (hM : M = (Matrix.fromBlocks A 0 0 D).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) :
    Module.finrank K (LinearMap.ker M.mulVecLin) =
      Module.finrank K (LinearMap.ker A.mulVecLin) +
        Module.finrank K (LinearMap.ker D.mulVecLin) := by
  let hsum : ∑ _i : Fin 2, 2 = 4 := by decide
  let Blk : Fin 2 → Matrix (Fin 2) (Fin 2) K := ![A, D]
  have e00 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 0 0 0 0 0 (by decide) (by decide)
  have e01 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 0 0 1 0 1 (by decide) (by decide)
  have e02 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 1 0 0 0 2 (by decide) (by decide)
  have e03 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 1 0 1 0 3 (by decide) (by decide)
  have e10 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 0 1 0 1 0 (by decide) (by decide)
  have e11 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 0 1 1 1 1 (by decide) (by decide)
  have e12 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 1 1 0 1 2 (by decide) (by decide)
  have e13 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 0 1 1 1 1 3 (by decide) (by decide)
  have e20 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 0 0 0 2 0 (by decide) (by decide)
  have e21 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 0 0 1 2 1 (by decide) (by decide)
  have e22 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 1 0 0 2 2 (by decide) (by decide)
  have e23 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 1 0 1 2 3 (by decide) (by decide)
  have e30 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 0 1 0 3 0 (by decide) (by decide)
  have e31 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 0 1 1 3 1 (by decide) (by decide)
  have e32 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 1 1 0 3 2 (by decide) (by decide)
  have e33 := eval_sigmaBlockDiag_entry (fun _ ↦ 2) hsum Blk 1 1 1 1 3 3 (by decide) (by decide)
  have fs0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin (2 + 2)) = Sum.inl 0 := by decide
  have fs1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin (2 + 2)) = Sum.inl 1 := by decide
  have fs2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin (2 + 2)) = Sum.inr 0 := by decide
  have fs3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin (2 + 2)) = Sum.inr 1 := by decide
  have heq : M = Matrix.sigmaBlockDiag (fun _ : Fin 2 ↦ 2) hsum Blk := by
    rw [hM]
    ext i j
    fin_cases i <;> fin_cases j
    · symm; simpa [Blk, fs0] using e00
    · symm; simpa [Blk, fs0, fs1] using e01
    · symm; simpa [Blk, fs0, fs2] using e02
    · symm; simpa [Blk, fs0, fs3] using e03
    · symm; simpa [Blk, fs1, fs0] using e10
    · symm; simpa [Blk, fs1] using e11
    · symm; simpa [Blk, fs1, fs2] using e12
    · symm; simpa [Blk, fs1, fs3] using e13
    · symm; simpa [Blk, fs2, fs0] using e20
    · symm; simpa [Blk, fs2, fs1] using e21
    · symm; simpa [Blk, fs2] using e22
    · symm; simpa [Blk, fs2, fs3] using e23
    · symm; simpa [Blk, fs3, fs0] using e30
    · symm; simpa [Blk, fs3, fs1] using e31
    · symm; simpa [Blk, fs3, fs2] using e32
    · symm; simpa [Blk, fs3] using e33
  rw [heq, Matrix.finrank_ker_sigmaBlockDiag, Fin.sum_univ_two]
  rfl

private theorem finrank_ker_blockDiag22_sub_pow {K : Type*} [Field K]
    (A D : Matrix (Fin 2) (Fin 2) K) (M : Matrix (Fin 4) (Fin 4) K)
    (hM : M = (Matrix.fromBlocks A 0 0 D).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (ν : K) (r : ℕ) :
    Module.finrank K (LinearMap.ker (((M - Matrix.scalar (Fin 4) ν) ^ r).mulVecLin)) =
      Module.finrank K (LinearMap.ker (((A - Matrix.scalar (Fin 2) ν) ^ r).mulVecLin)) +
        Module.finrank K (LinearMap.ker (((D - Matrix.scalar (Fin 2) ν) ^ r).mulVecLin)) := by
  have fs0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin (2 + 2)) = Sum.inl 0 := by decide
  have fs1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin (2 + 2)) = Sum.inl 1 := by decide
  have fs2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin (2 + 2)) = Sum.inr 0 := by decide
  have fs3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin (2 + 2)) = Sum.inr 1 := by decide
  have hsub : M - Matrix.scalar (Fin 4) ν =
      (Matrix.fromBlocks (A - Matrix.scalar (Fin 2) ν) 0 0
        (D - Matrix.scalar (Fin 2) ν)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hM]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, fs0, fs1, fs2, fs3]
  have hpow : (M - Matrix.scalar (Fin 4) ν) ^ r =
      (Matrix.fromBlocks ((A - Matrix.scalar (Fin 2) ν) ^ r) 0 0
        ((D - Matrix.scalar (Fin 2) ν) ^ r)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hsub]
    induction r with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [fs0, fs1, fs2, fs3]
    | succ r ih =>
      rw [pow_succ, ih, pow_succ, pow_succ]
      let X := (A - Matrix.scalar (Fin 2) ν) ^ r
      let Y := A - Matrix.scalar (Fin 2) ν
      let U := (D - Matrix.scalar (Fin 2) ν) ^ r
      let W := D - Matrix.scalar (Fin 2) ν
      have hmul := Matrix.submatrix_mul_equiv (Matrix.fromBlocks X 0 0 U)
        (Matrix.fromBlocks Y 0 0 W) finSumFinEquiv.symm finSumFinEquiv.symm
        finSumFinEquiv.symm
      change (Matrix.fromBlocks X 0 0 U).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
          (Matrix.fromBlocks Y 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
        (Matrix.fromBlocks (X * Y) 0 0 (U * W)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      rw [hmul, Matrix.fromBlocks_multiply]
      simp
  exact finrank_ker_blockDiag22_field _ _ _ hpow

private theorem ker_rot2_unit_sub_pow_eq_zero {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi)
    (ν : ℝ) (r : ℕ) :
    Module.finrank ℝ (LinearMap.ker (((!![Real.cos φ, -Real.sin φ;
      Real.sin φ, Real.cos φ] - Matrix.scalar (Fin 2) ν) ^ r).mulVecLin)) = 0 := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ
  have hdet_ne : ((!![Real.cos φ, -Real.sin φ;
      Real.sin φ, Real.cos φ] - Matrix.scalar (Fin 2) ν) ^ r).det ≠ 0 := by
    rw [Matrix.det_pow]
    apply pow_ne_zero r
    rw [Matrix.det_fin_two]
    have e00 : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] -
        Matrix.scalar (Fin 2) ν) 0 0 = Real.cos φ - ν := rfl
    have e01 : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] -
        Matrix.scalar (Fin 2) ν) 0 1 = -Real.sin φ := by simp [Matrix.scalar_apply]
    have e10 : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] -
        Matrix.scalar (Fin 2) ν) 1 0 = Real.sin φ := by simp [Matrix.scalar_apply]
    have e11 : (!![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] -
        Matrix.scalar (Fin 2) ν) 1 1 = Real.cos φ - ν := rfl
    rw [e00, e01, e10, e11]
    nlinarith [sq_nonneg (Real.cos φ - ν), sq_pos_of_pos hsin_pos]
  have hunit : IsUnit ((!![Real.cos φ, -Real.sin φ;
      Real.sin φ, Real.cos φ] - Matrix.scalar (Fin 2) ν) ^ r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  rw [LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hunit), finrank_bot]

private theorem ker_simRot2_sub_pow_eq_zero {lam μ : ℝ} (hμ : 0 < μ) (ν : ℝ) (r : ℕ) :
    Module.finrank ℝ (LinearMap.ker (((!![lam, -μ; μ, lam] -
      Matrix.scalar (Fin 2) ν) ^ r).mulVecLin)) = 0 := by
  have hdet_ne : ((!![lam, -μ; μ, lam] - Matrix.scalar (Fin 2) ν) ^ r).det ≠ 0 := by
    rw [Matrix.det_pow]
    apply pow_ne_zero r
    rw [Matrix.det_fin_two]
    have e00 : (!![lam, -μ; μ, lam] - Matrix.scalar (Fin 2) ν) 0 0 = lam - ν := rfl
    have e01 : (!![lam, -μ; μ, lam] - Matrix.scalar (Fin 2) ν) 0 1 = -μ := by
      simp [Matrix.scalar_apply]
    have e10 : (!![lam, -μ; μ, lam] - Matrix.scalar (Fin 2) ν) 1 0 = μ := by
      simp [Matrix.scalar_apply]
    have e11 : (!![lam, -μ; μ, lam] - Matrix.scalar (Fin 2) ν) 1 1 = lam - ν := rfl
    rw [e00, e01, e10, e11]
    nlinarith [sq_nonneg (lam - ν), sq_pos_of_pos hμ]
  have hunit : IsUnit ((!![lam, -μ; μ, lam] - Matrix.scalar (Fin 2) ν) ^ r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  rw [LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hunit), finrank_bot]

private theorem ker_diag2_sub_pow (a b ν : ℝ) (r : ℕ) (hr : 0 < r) :
    Module.finrank ℝ (LinearMap.ker (((!![a, 0; 0, b] -
      Matrix.scalar (Fin 2) ν) ^ r).mulVecLin)) =
      (if a = ν then 1 else 0) + (if b = ν then 1 else 0) := by
  classical
  let hsum : ∑ i : Fin 2, (![1, 1] i) = 2 := by decide
  have heq : (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.jordanNormalMatrix ![1, 1] ![a, b] hsum := by
    ext i j
    fin_cases i <;> fin_cases j
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 1] ![a, b] hsum 0 0
        ⟨0, by decide⟩ ⟨0, by decide⟩ 0 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 1] ![a, b] hsum 0 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ 0 1 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 1] ![a, b] hsum 1 0
        ⟨0, by decide⟩ ⟨0, by decide⟩ 1 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 1] ![a, b] hsum 1 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ 1 1 (by decide) (by decide)
  have hsc : Matrix.scalar (Fin 2) ν = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) ν := rfl
  rw [heq, hsc, Matrix.finrank_ker_jordanNormalMatrix_sub_pow, Finset.sum_filter,
    Fin.sum_univ_two]
  have hmin : min r 1 = 1 := by omega
  simp [hmin]

private theorem ker_jordan2_sub_pow (a ν : ℝ) (r : ℕ) :
    Module.finrank ℝ (LinearMap.ker (((!![a, 1; 0, a] -
      Matrix.scalar (Fin 2) ν) ^ r).mulVecLin)) =
      if a = ν then min r 2 else 0 := by
  classical
  have heq : (!![a, 1; 0, a] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.upperJordanBlock 2 a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.upperJordanBlock_apply]
  have hsc : Matrix.scalar (Fin 2) ν = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) ν := rfl
  rw [heq, hsc, Matrix.finrank_ker_upperJordanBlock_sub_pow]

private theorem ker_diag4_eq_pow (a b d e : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M = !![a, 0, 0, 0; 0, b, 0, 0; 0, 0, d, 0; 0, 0, 0, e])
    (ν : ℝ) (r : ℕ) (hr : 0 < r) :
    Module.finrank ℝ (LinearMap.ker (((M - Matrix.scalar (Fin 4) ν) ^ r).mulVecLin)) =
      (if a = ν then 1 else 0) + (if b = ν then 1 else 0) +
        (if d = ν then 1 else 0) + (if e = ν then 1 else 0) := by
  rw [finrank_ker_blockDiag22_sub_pow !![a, 0; 0, b] !![d, 0; 0, e] M
      (by rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> rfl),
    ker_diag2_sub_pow a b ν r hr, ker_diag2_sub_pow d e ν r hr]
  omega

private theorem ker_mat54_9_sub_pow (lam ν : ℝ) (r : ℕ) (hr : 0 < r) :
    Module.finrank ℝ (LinearMap.ker (((mat54_9 lam -
      Matrix.scalar (Fin 4) ν) ^ r).mulVecLin)) =
      (if lam = ν then 1 else 0) + (if 1 = ν then min r 3 else 0) := by
  classical
  let hsum : ∑ i : Fin 2, (![1, 3] i) = 4 := by decide
  have heq : mat54_9 lam = Matrix.jordanNormalMatrix ![1, 3] ![lam, 1] hsum := by
    rw [mat54_9]
    ext i j
    fin_cases i <;> fin_cases j
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 0 0
        ⟨0, by decide⟩ ⟨0, by decide⟩ 0 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 0 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ 0 1 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 0 1
        ⟨0, by decide⟩ ⟨1, by decide⟩ 0 2 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 0 1
        ⟨0, by decide⟩ ⟨2, by decide⟩ 0 3 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 0
        ⟨0, by decide⟩ ⟨0, by decide⟩ 1 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ 1 1 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨0, by decide⟩ ⟨1, by decide⟩ 1 2 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨0, by decide⟩ ⟨2, by decide⟩ 1 3 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 0
        ⟨1, by decide⟩ ⟨0, by decide⟩ 2 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨1, by decide⟩ ⟨0, by decide⟩ 2 1 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨1, by decide⟩ ⟨1, by decide⟩ 2 2 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨1, by decide⟩ ⟨2, by decide⟩ 2 3 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 0
        ⟨2, by decide⟩ ⟨0, by decide⟩ 3 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨2, by decide⟩ ⟨0, by decide⟩ 3 1 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨2, by decide⟩ ⟨1, by decide⟩ 3 2 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry ![1, 3] ![lam, 1] hsum 1 1
        ⟨2, by decide⟩ ⟨2, by decide⟩ 3 3 (by decide) (by decide)
  have hsc : Matrix.scalar (Fin 4) ν = algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) ν := rfl
  rw [heq, hsc, Matrix.finrank_ker_jordanNormalMatrix_sub_pow, Finset.sum_filter,
    Fin.sum_univ_two]
  have hmin : min r 1 = 1 := by omega
  simp [hmin]

private theorem ker_mat54_10_sub_pow (ν : ℝ) (r : ℕ) :
    Module.finrank ℝ (LinearMap.ker (((mat54_10 -
      Matrix.scalar (Fin 4) ν) ^ r).mulVecLin)) =
      if 1 = ν then min r 4 else 0 := by
  classical
  have heq : mat54_10 = Matrix.upperJordanBlock 4 (1 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat54_10, Matrix.upperJordanBlock_apply]
  have hsc : Matrix.scalar (Fin 4) ν = algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) ν := rfl
  rw [heq, hsc, Matrix.finrank_ker_upperJordanBlock_sub_pow]

private theorem ker_inPaper_le_two_of_rot {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hrot :
      (∃ lam₁ lam₂ φ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ lam₁ ≠ lam₂ ∧ φ ∈ Set.Ioo 0 Real.pi ∧
        B = mat54_11 lam₁ lam₂ φ) ∨
      (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_12 lam φ) ∨
      (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_13 lam φ) ∨
      (∃ lam μ φ : ℝ, 0 < μ ∧ φ ∈ Set.Ioo 0 Real.pi ∧ B = mat54_14 lam μ φ))
    (ν : ℝ) (r : ℕ) (hr : 0 < r) :
    Module.finrank ℝ (LinearMap.ker (((B - Matrix.scalar (Fin 4) ν) ^ r).mulVecLin)) ≤ 2 := by
  rcases hrot with
    ⟨lam₁, lam₂, φ, -, -, -, hφ, rfl⟩ |
    ⟨lam, φ, -, hφ, rfl⟩ |
    ⟨lam, φ, -, hφ, rfl⟩ |
    ⟨lam, μ, φ, hμ, hφ, rfl⟩
  · rw [finrank_ker_blockDiag22_sub_pow !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
        !![lam₁, 0; 0, lam₂] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_rot2_unit_sub_pow_eq_zero hφ ν r, ker_diag2_sub_pow lam₁ lam₂ ν r hr]
    split_ifs <;> omega
  · rw [finrank_ker_blockDiag22_sub_pow !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
        !![lam, 0; 0, lam] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_rot2_unit_sub_pow_eq_zero hφ ν r, ker_diag2_sub_pow lam lam ν r hr]
    split_ifs <;> omega
  · rw [finrank_ker_blockDiag22_sub_pow !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
        !![lam, 1; 0, lam] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_rot2_unit_sub_pow_eq_zero hφ ν r, ker_jordan2_sub_pow lam ν r]
    split_ifs <;> omega
  · rw [finrank_ker_blockDiag22_sub_pow !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]
        !![lam, -μ; μ, lam] _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_rot2_unit_sub_pow_eq_zero hφ ν r, ker_simRot2_sub_pow_eq_zero hμ ν r]
    omega

private theorem inPaperMD54MatrixList_impossible {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : InPaperMD54MatrixList B) (r : ℕ) (ν : ℝ) (hr : 0 < r)
    (h1 : ∀ l₁ l₂ l₃ : ℝ, l₁ ≠ l₂ → l₂ ≠ l₃ → l₃ ≠ l₁ → B = mat54_1 l₁ l₂ l₃ → False)
    (h2 : ∀ l₁ l₂ : ℝ, l₁ ≠ 1 → l₂ ≠ 1 → l₁ ≠ l₂ → B = mat54_2 l₁ l₂ → False)
    (h3 : ∀ l : ℝ, l ≠ 1 → B = mat54_3 l → False)
    (h4 : ∀ l : ℝ, l ≠ 1 → B = mat54_4 l → False)
    (h5 : B = mat54_5 → False)
    (h6 : ∀ l₁ l₂ : ℝ, l₁ ≠ 1 → l₂ ≠ 1 → l₁ ≠ l₂ → B = mat54_6 l₁ l₂ → False)
    (h7 : ∀ l : ℝ, l ≠ 1 → B = mat54_7 l → False)
    (h8 : ∀ l : ℝ, l ≠ 1 → B = mat54_8 l → False)
    (h9 : ∀ l : ℝ, l ≠ 1 → B = mat54_9 l → False)
    (h10 : B = mat54_10 → False)
    (hrot :
      Module.finrank ℝ (LinearMap.ker (((B - Matrix.scalar (Fin 4) ν) ^ r).mulVecLin)) ≤ 2 →
      False) : False := by
  rcases hB with
    ⟨l1, l2, l3, -, -, -, -, -, -, h12, h23, h31, rfl⟩ |
    ⟨l1, l2, -, hl1_1, -, hl2_1, h12, rfl⟩ |
    ⟨l, -, hl_1, rfl⟩ |
    ⟨l, -, hl_1, rfl⟩ |
    rfl |
    ⟨l1, l2, -, hl1_1, -, hl2_1, h12, rfl⟩ |
    ⟨l, -, hl_1, rfl⟩ |
    ⟨l, -, hl_1, rfl⟩ |
    ⟨l, -, hl_1, rfl⟩ |
    rfl |
    hrot11 | hrot12 | hrot13 | hrot14
  · exact h1 l1 l2 l3 h12 h23 h31 rfl
  · exact h2 l1 l2 hl1_1 hl2_1 h12 rfl
  · exact h3 l hl_1 rfl
  · exact h4 l hl_1 rfl
  · exact h5 rfl
  · exact h6 l1 l2 hl1_1 hl2_1 h12 rfl
  · exact h7 l hl_1 rfl
  · exact h8 l hl_1 rfl
  · exact h9 l hl_1 rfl
  · exact h10 rfl
  · exact hrot (ker_inPaper_le_two_of_rot (Or.inl hrot11) ν r hr)
  · exact hrot (ker_inPaper_le_two_of_rot (Or.inr (Or.inl hrot12)) ν r hr)
  · exact hrot (ker_inPaper_le_two_of_rot (Or.inr (Or.inr (Or.inl hrot13))) ν r hr)
  · exact hrot (ker_inPaper_le_two_of_rot (Or.inr (Or.inr (Or.inr hrot14))) ν r hr)

/-- Omitted family 1 (`mat54_omitted_1 lam`, `lam ≠ 0`, `lam ≠ 1`) is not proportionally similar to
any matrix in `InPaperMD54MatrixList`. -/
theorem not_isPropSimilar_inPaperMD54MatrixList_omitted_1 {lam : ℝ} (_h0 : lam ≠ 0) (h1 : lam ≠ 1)
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : InPaperMD54MatrixList B) :
    ¬ IsPropSimilar (mat54_omitted_1 lam) B := by
  intro hsim
  obtain ⟨c, -, hker⟩ := hsim.exists_finrank_ker_sub_pow_eq
  have ha1_1 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_1 lam - Matrix.scalar (Fin 4) 1) ^ 1).mulVecLin)) = 2 := by
    rw [finrank_ker_blockDiag22_sub_pow !![lam, 0; 0, 1] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow lam 1 1 1 (by decide), ker_jordan2_sub_pow 1 1 1]
    simp [h1]
  have ha1_2 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_1 lam - Matrix.scalar (Fin 4) 1) ^ 2).mulVecLin)) = 3 := by
    rw [finrank_ker_blockDiag22_sub_pow !![lam, 0; 0, 1] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow lam 1 1 2 (by decide), ker_jordan2_sub_pow 1 1 2]
    simp [h1]
  have hB_c1 := (hker 1 1).symm.trans ha1_1
  have hB_c2 := (hker 1 2).symm.trans ha1_2
  rw [mul_one] at hB_c1 hB_c2
  refine inPaperMD54MatrixList_impossible hB 2 c (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro l1 l2 l3 - - - rfl
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l1 l2 - - - rfl
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l - rfl
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l - rfl
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro rfl
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l1 l2 hl1_1 hl2_1 - rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l1, 0; 0, l2] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l1 l2 c 2 (by decide), ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm2 : min 2 2 = 2 := rfl; rw [hm2] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl1_1; linarith) |
      (exfalso; apply hl2_1; linarith)
  · rintro l - rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 0; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l l c 2 (by decide), ker_jordan2_sub_pow 1 c 2] at hB_c2
    split_ifs at hB_c2 <;> omega
  · rintro l - rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 1; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_jordan2_sub_pow l c 2, ker_jordan2_sub_pow 1 c 2] at hB_c2
    split_ifs at hB_c2 <;> omega
  · rintro l hl_1 rfl
    rw [ker_mat54_9_sub_pow l c 1 (by decide)] at hB_c1
    rw [ker_mat54_9_sub_pow l c 2 (by decide)] at hB_c2
    have hm1 : min 1 3 = 1 := rfl; have hm2 : min 2 3 = 2 := rfl
    rw [hm1] at hB_c1; rw [hm2] at hB_c2
    split_ifs at hB_c1 hB_c2
    · exact hl_1 (by linarith)
    · omega
    · omega
    · omega
  · rintro rfl
    rw [ker_mat54_10_sub_pow c 1] at hB_c1
    split_ifs at hB_c1; omega
  · intro hle; omega

/-- Omitted family 2 (`mat54_omitted_2`) is not proportionally similar to any matrix in
`InPaperMD54MatrixList`. -/
theorem not_isPropSimilar_inPaperMD54MatrixList_omitted_2
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : InPaperMD54MatrixList B) :
    ¬ IsPropSimilar mat54_omitted_2 B := by
  intro hsim
  obtain ⟨c, -, hker⟩ := hsim.exists_finrank_ker_sub_pow_eq
  have ha1 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_2 - Matrix.scalar (Fin 4) 1) ^ 1).mulVecLin)) = 3 := by
    rw [finrank_ker_blockDiag22_sub_pow !![1, 0; 0, 1] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow 1 1 1 1 (by decide), ker_jordan2_sub_pow 1 1 1]
    simp
  have ha2 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_2 - Matrix.scalar (Fin 4) 1) ^ 2).mulVecLin)) = 4 := by
    rw [finrank_ker_blockDiag22_sub_pow !![1, 0; 0, 1] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow 1 1 1 2 (by decide), ker_jordan2_sub_pow 1 1 2]
    simp
  have hB_c1 := (hker 1 1).symm.trans ha1
  have hB_c2 := (hker 1 2).symm.trans ha2
  rw [mul_one] at hB_c1 hB_c2
  refine inPaperMD54MatrixList_impossible hB 1 c (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro l1 l2 l3 h12 - - rfl
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 2 (by decide)] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply h12; linarith)
  · rintro l1 l2 hl1_1 - - rfl
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 2 (by decide)] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl1_1; linarith)
  · rintro l hl_1 rfl
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 2 (by decide)] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l - rfl
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 2 (by decide)] at hB_c2
    split_ifs at hB_c1 hB_c2 <;> omega
  · rintro rfl
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 1 (by decide)] at hB_c1
    split_ifs at hB_c1 <;> omega
  · rintro l1 l2 hl1_1 - - rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l1, 0; 0, l2] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l1 l2 c 2 (by decide), ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm : min 2 2 = 2 := rfl; rw [hm] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl1_1; linarith)
  · rintro l hl_1 rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 0; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l l c 2 (by decide), ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm : min 2 2 = 2 := rfl; rw [hm] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l hl_1 rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 1; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_jordan2_sub_pow l c 2, ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm : min 2 2 = 2 := rfl; rw [hm] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l - rfl
    rw [ker_mat54_9_sub_pow l c 2 (by decide)] at hB_c2
    split_ifs at hB_c2 <;> omega
  · rintro rfl
    rw [ker_mat54_10_sub_pow c 1] at hB_c1
    split_ifs at hB_c1; omega
  · intro hle; omega

/-- Omitted family 3 (`mat54_omitted_3`) is not proportionally similar to any matrix in
`InPaperMD54MatrixList`. -/
theorem not_isPropSimilar_inPaperMD54MatrixList_omitted_3
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : InPaperMD54MatrixList B) :
    ¬ IsPropSimilar mat54_omitted_3 B := by
  intro hsim
  obtain ⟨c, -, hker⟩ := hsim.exists_finrank_ker_sub_pow_eq
  have ha1 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_3 - Matrix.scalar (Fin 4) 1) ^ 1).mulVecLin)) = 2 := by
    rw [finrank_ker_blockDiag22_sub_pow !![1, 1; 0, 1] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_jordan2_sub_pow 1 1 1]
    simp
  have ha2 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_3 - Matrix.scalar (Fin 4) 1) ^ 2).mulVecLin)) = 4 := by
    rw [finrank_ker_blockDiag22_sub_pow !![1, 1; 0, 1] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_jordan2_sub_pow 1 1 2]
    simp
  have hB_c1 := (hker 1 1).symm.trans ha1
  have hB_c2 := (hker 1 2).symm.trans ha2
  rw [mul_one] at hB_c1 hB_c2
  refine inPaperMD54MatrixList_impossible hB 2 c (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro l1 l2 l3 - - - rfl
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l1 l2 - - - rfl
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l - rfl
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l - rfl
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 2 (by decide)] at hB_c2
    omega
  · rintro rfl
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 1 (by decide)] at hB_c1
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 2 (by decide)] at hB_c2
    omega
  · rintro l1 l2 hl1_1 - - rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l1, 0; 0, l2] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l1 l2 c 2 (by decide), ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm : min 2 2 = 2 := rfl; rw [hm] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl1_1; linarith)
  · rintro l hl_1 rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 0; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l l c 2 (by decide), ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm : min 2 2 = 2 := rfl; rw [hm] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l hl_1 rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 1; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_jordan2_sub_pow l c 2, ker_jordan2_sub_pow 1 c 2] at hB_c2
    have hm : min 2 2 = 2 := rfl; rw [hm] at hB_c2
    split_ifs at hB_c2 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l - rfl
    rw [ker_mat54_9_sub_pow l c 2 (by decide)] at hB_c2
    split_ifs at hB_c2 <;> omega
  · rintro rfl
    rw [ker_mat54_10_sub_pow c 1] at hB_c1
    split_ifs at hB_c1; omega
  · intro hle; omega

/-- Omitted family 4 (`mat54_omitted_4`) is not proportionally similar to any matrix in
`InPaperMD54MatrixList`. -/
theorem not_isPropSimilar_inPaperMD54MatrixList_omitted_4
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : InPaperMD54MatrixList B) :
    ¬ IsPropSimilar mat54_omitted_4 B := by
  intro hsim
  obtain ⟨c, -, hker⟩ := hsim.exists_finrank_ker_sub_pow_eq
  have hm4_eq : mat54_omitted_4 = mat54_9 1 := rfl
  have ha2 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_4 - Matrix.scalar (Fin 4) 1) ^ 2).mulVecLin)) = 3 := by
    rw [hm4_eq, ker_mat54_9_sub_pow 1 1 2 (by decide)]
    simp
  have ha3 : Module.finrank ℝ
      (LinearMap.ker (((mat54_omitted_4 - Matrix.scalar (Fin 4) 1) ^ 3).mulVecLin)) = 4 := by
    rw [hm4_eq, ker_mat54_9_sub_pow 1 1 3 (by decide)]
    simp
  have hB_c2 := (hker 1 2).symm.trans ha2
  have hB_c3 := (hker 1 3).symm.trans ha3
  rw [mul_one] at hB_c2 hB_c3
  refine inPaperMD54MatrixList_impossible hB 3 c (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro l1 l2 l3 - - - rfl
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 2 (by decide)] at hB_c2
    rw [ker_diag4_eq_pow l1 l2 l3 1 (mat54_1 l1 l2 l3) rfl c 3 (by decide)] at hB_c3
    omega
  · rintro l1 l2 - - - rfl
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 2 (by decide)] at hB_c2
    rw [ker_diag4_eq_pow l1 l2 1 1 (mat54_2 l1 l2) rfl c 3 (by decide)] at hB_c3
    omega
  · rintro l - rfl
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 2 (by decide)] at hB_c2
    rw [ker_diag4_eq_pow l l 1 1 (mat54_3 l) rfl c 3 (by decide)] at hB_c3
    omega
  · rintro l - rfl
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 2 (by decide)] at hB_c2
    rw [ker_diag4_eq_pow l 1 1 1 (mat54_4 l) rfl c 3 (by decide)] at hB_c3
    omega
  · rintro rfl
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 2 (by decide)] at hB_c2
    rw [ker_diag4_eq_pow 1 1 1 1 mat54_5 rfl c 3 (by decide)] at hB_c3
    omega
  · rintro l1 l2 hl1_1 - - rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l1, 0; 0, l2] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l1 l2 c 3 (by decide), ker_jordan2_sub_pow 1 c 3] at hB_c3
    have hm : min 3 2 = 2 := rfl; rw [hm] at hB_c3
    split_ifs at hB_c3 <;> first | omega | (exfalso; apply hl1_1; linarith)
  · rintro l hl_1 rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 0; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_diag2_sub_pow l l c 3 (by decide), ker_jordan2_sub_pow 1 c 3] at hB_c3
    have hm : min 3 2 = 2 := rfl; rw [hm] at hB_c3
    split_ifs at hB_c3 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l hl_1 rfl
    rw [finrank_ker_blockDiag22_sub_pow !![l, 1; 0, l] !![1, 1; 0, 1] _
        (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      ker_jordan2_sub_pow l c 3, ker_jordan2_sub_pow 1 c 3] at hB_c3
    have hm : min 3 2 = 2 := rfl; rw [hm] at hB_c3
    split_ifs at hB_c3 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro l hl_1 rfl
    rw [ker_mat54_9_sub_pow l c 3 (by decide)] at hB_c3
    have hm : min 3 3 = 3 := rfl; rw [hm] at hB_c3
    split_ifs at hB_c3 <;> first | omega | (exfalso; apply hl_1; linarith)
  · rintro rfl
    rw [ker_mat54_10_sub_pow c 2] at hB_c2
    split_ifs at hB_c2; omega
  · intro hle; omega


private theorem ker_complex_upper_tri_eq_zero_of_im_ne_zero {M : Matrix (Fin 4) (Fin 4) ℝ}
    (htri : M.IsUpperTriangular) {z : ℂ} (hz : z.im ≠ 0) (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((M.map Complex.ofReal -
      Matrix.scalar (Fin 4) z) ^ r).mulVecLin)) = 0 := by
  have htriℂ : (M.map Complex.ofReal - Matrix.scalar (Fin 4) z).IsUpperTriangular := by
    intro i j hij
    have hij_ne : i ≠ j := hij.ne'
    simp [Matrix.scalar_apply, hij_ne, htri hij]
  have hdet_ne : ((M.map Complex.ofReal - Matrix.scalar (Fin 4) z) ^ r).det ≠ 0 := by
    rw [Matrix.det_pow]
    apply pow_ne_zero r
    rw [Matrix.det_of_isUpperTriangular htriℂ]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have him := congrArg Complex.im h0
    have him_eq : ((M.map Complex.ofReal - Matrix.scalar (Fin 4) z) i i).im = -z.im := by
      simp [Matrix.scalar_apply]
    rw [him_eq, Complex.zero_im, neg_eq_zero] at him
    exact hz him
  have hunit : IsUnit ((M.map Complex.ofReal - Matrix.scalar (Fin 4) z) ^ r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  rw [LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hunit), finrank_bot]

private theorem ker_complex_real2_eq_zero_of_im_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htri : M.IsUpperTriangular) {z : ℂ} (hz : z.im ≠ 0) (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (((M.map Complex.ofReal -
      Matrix.scalar (Fin 2) z) ^ r).mulVecLin)) = 0 := by
  have htriℂ : (M.map Complex.ofReal - Matrix.scalar (Fin 2) z).IsUpperTriangular := by
    intro i j hij
    have hij_ne : i ≠ j := hij.ne'
    simp [Matrix.scalar_apply, hij_ne, htri hij]
  have hdet_ne : ((M.map Complex.ofReal - Matrix.scalar (Fin 2) z) ^ r).det ≠ 0 := by
    rw [Matrix.det_pow]
    apply pow_ne_zero r
    rw [Matrix.det_of_isUpperTriangular htriℂ]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦ ?_
    have him := congrArg Complex.im h0
    have him_eq : ((M.map Complex.ofReal - Matrix.scalar (Fin 2) z) i i).im = -z.im := by
      simp [Matrix.scalar_apply]
    rw [him_eq, Complex.zero_im, neg_eq_zero] at him
    exact hz him
  have hunit : IsUnit ((M.map Complex.ofReal - Matrix.scalar (Fin 2) z) ^ r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  rw [LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_of_isUnit hunit), finrank_bot]

private theorem eval_jordanNormalMatrix_entry_complex {p n : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℂ)
    (hsum : ∑ i, r i = n) (k₁ k₂ : Fin p) (i : Fin (r k₁)) (j : Fin (r k₂)) (a b : Fin n)
    (ha : a = Fin.cast hsum (finSigmaFinEquiv ⟨k₁, i⟩))
    (hb : b = Fin.cast hsum (finSigmaFinEquiv ⟨k₂, j⟩)) :
    Matrix.jordanNormalMatrix r μ hsum a b =
      if hk : k₁ = k₂ then
        Matrix.upperJordanBlock (r k₁) (μ k₁) i (Fin.cast (congrArg r hk.symm) j)
      else 0 := by
  subst ha hb
  by_cases hk : k₁ = k₂
  · subst hk
    simp [Matrix.jordanNormalMatrix_apply_same]
  · simp [hk, Matrix.jordanNormalMatrix_apply_ne r μ hsum hk]

private theorem ker_complex_simRot2_eq (a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : ℂ) (r : ℕ) (hr : 0 < r) :
    Module.finrank ℂ (LinearMap.ker (((!![a, -b; b, a].map Complex.ofReal -
      Matrix.scalar (Fin 2) z) ^ r).mulVecLin)) =
      (if (a : ℂ) - Complex.I * (b : ℂ) = z then 1 else 0) +
        (if (a : ℂ) + Complex.I * (b : ℂ) = z then 1 else 0) ∧
    Module.finrank ℂ (LinearMap.ker (((!![a, -b; b, a].map Complex.ofReal -
      Matrix.scalar (Fin 2) z) ^ r).mulVecLin)) ≤ 1 := by
  classical
  let S : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), -(b : ℂ); (b : ℂ), (a : ℂ)]
  have hmap : !![a, -b; b, a].map Complex.ofReal = S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, -Complex.I; 1, Complex.I]
  let Q : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(2 : ℂ)⁻¹, (2 : ℂ)⁻¹; (2⁻¹ : ℂ) * Complex.I, -(2⁻¹ : ℂ) * Complex.I]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]; norm_num
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]; norm_num
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq]
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  let z₁ : ℂ := (a : ℂ) - Complex.I * (b : ℂ)
  let z₂ : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hsim : Matrix.IsSimilar S !![z₁, 0; 0, z₂] := by
    refine ⟨u, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, P, Q, S, z₁, z₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  let hsum : ∑ i : Fin 2, (![1, 1] i) = 2 := by decide
  have hd : (!![z₁, 0; 0, z₂] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.jordanNormalMatrix ![1, 1] ![z₁, z₂] hsum := by
    ext i j
    fin_cases i <;> fin_cases j
    · symm; simpa using eval_jordanNormalMatrix_entry_complex ![1, 1] ![z₁, z₂] hsum 0 0
        ⟨0, by decide⟩ ⟨0, by decide⟩ 0 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry_complex ![1, 1] ![z₁, z₂] hsum 0 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ 0 1 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry_complex ![1, 1] ![z₁, z₂] hsum 1 0
        ⟨0, by decide⟩ ⟨0, by decide⟩ 1 0 (by decide) (by decide)
    · symm; simpa using eval_jordanNormalMatrix_entry_complex ![1, 1] ![z₁, z₂] hsum 1 1
        ⟨0, by decide⟩ ⟨0, by decide⟩ 1 1 (by decide) (by decide)
  have hsc : Matrix.scalar (Fin 2) z = algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z := rfl
  have hval : Module.finrank ℂ (LinearMap.ker (((!![a, -b; b, a].map Complex.ofReal -
      Matrix.scalar (Fin 2) z) ^ r).mulVecLin)) =
      (if z₁ = z then 1 else 0) + (if z₂ = z then 1 else 0) := by
    rw [hmap, hsc, hsim.finrank_ker_sub_pow_eq z r, hd,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow, Finset.sum_filter, Fin.sum_univ_two]
    have hmin : min r 1 = 1 := by omega
    simp [hmin]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hne : z₁ ≠ z₂ := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [z₁, z₂, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
    exact hb (by linarith)
  split_ifs with h1 h2
  · exact False.elim (hne (h1.trans h2.symm))
  · omega
  · omega
  · omega

/-- Omitted family 5 (`mat54_omitted_5 φ`, `φ ∈ Set.Ioo 0 Real.pi`) is not proportionally similar
to any matrix in `InPaperMD54MatrixList`. -/
theorem not_isPropSimilar_inPaperMD54MatrixList_omitted_5 {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi)
    {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : InPaperMD54MatrixList B) :
    ¬ IsPropSimilar (mat54_omitted_5 φ) B := by
  intro hsim
  obtain ⟨c, hc, hker⟩ := hsim.exists_finrank_ker_complex_sub_pow_eq
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ
  have hsin_ne : Real.sin φ ≠ 0 := hsin_pos.ne'
  let z₀ : ℂ := (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)
  have hcz_im : ((c : ℂ) * z₀).im ≠ 0 := by
    have him : ((c : ℂ) * z₀).im = c * Real.sin φ := by
      simp only [z₀, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him]
    exact mul_ne_zero hc hsin_ne
  let Mℂ : Matrix (Fin 4) (Fin 4) ℂ := (mat54_omitted_5 φ).map Complex.ofReal -
    Matrix.scalar (Fin 4) z₀
  let w₁ : Fin 4 → ℂ := ![1, -Complex.I, 0, 0]
  let w₂ : Fin 4 → ℂ := ![0, 0, 1, -Complex.I]
  have hw₁_ker1 : Mℂ.mulVec w₁ = 0 := by
    ext i; fin_cases i
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]; ring_nf
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]; ring_nf; simp [Complex.I_sq]
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]
  have hw₂_step : Mℂ.mulVec w₂ = w₁ := by
    ext i; fin_cases i
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, w₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, w₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, w₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]; ring_nf
    · simp [Mℂ, mat54_omitted_5, z₀, w₁, w₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.scalar_apply]; ring_nf; simp [Complex.I_sq]
  have hw₁_ker2 : w₁ ∈ LinearMap.ker ((Mℂ ^ 2).mulVecLin) := by
    rw [LinearMap.mem_ker, sq, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hw₁_ker1,
      Matrix.mulVec_zero]
  have hw₂_ker2 : w₂ ∈ LinearMap.ker ((Mℂ ^ 2).mulVecLin) := by
    rw [LinearMap.mem_ker, sq, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hw₂_step, hw₁_ker1]
  have hw_ind : LinearIndependent ℂ ![(⟨w₁, hw₁_ker2⟩ : LinearMap.ker (Mℂ ^ 2).mulVecLin),
      ⟨w₂, hw₂_ker2⟩] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_two] at ha
    have hval := congrArg Subtype.val ha
    have h0 := congrFun hval 0
    have h2 := congrFun hval 2
    simp [w₁, w₂] at h0 h2
    intro i; fin_cases i <;> assumption
  have ha_ge2 : 2 ≤ Module.finrank ℂ (LinearMap.ker ((Mℂ ^ 2).mulVecLin)) := by
    simpa using hw_ind.fintype_card_le_finrank
  have hB_ge2 : 2 ≤ Module.finrank ℂ
      (LinearMap.ker (((B.map Complex.ofReal -
        Matrix.scalar (Fin 4) ((c : ℂ) * z₀)) ^ 2).mulVecLin)) := by
    rwa [← hker z₀ 2]
  have hut4 : ∀ A : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, j < i → A i j = 0) → A.IsUpperTriangular := fun _ h ↦ h
  have hut2 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i j : Fin 2, j < i → A i j = 0) → A.IsUpperTriangular := fun _ h ↦ h
  have hmap_bd : ∀ (A D : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ),
      M = (Matrix.fromBlocks A 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm →
      M.map Complex.ofReal =
        (Matrix.fromBlocks (A.map Complex.ofReal) 0 0 (D.map Complex.ofReal)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    intro A D M hM
    rw [hM]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rcases hB with
    ⟨l1, l2, l3, -, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨l1, l2, -, -, -, -, -, rfl⟩ |
    ⟨l, -, -, rfl⟩ |
    ⟨l, -, -, rfl⟩ |
    rfl |
    ⟨l1, l2, -, -, -, -, -, rfl⟩ |
    ⟨l, -, -, rfl⟩ |
    ⟨l, -, -, rfl⟩ |
    ⟨l, -, -, rfl⟩ |
    rfl |
    ⟨l1, l2, ψ, -, -, -, hψ, rfl⟩ |
    ⟨l, ψ, -, hψ, rfl⟩ |
    ⟨l, ψ, -, hψ, rfl⟩ |
    ⟨l, μ, ψ, hμ, hψ, rfl⟩
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_1] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_2] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_3] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_4] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_5] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_6] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_7] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_8] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_9] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [ker_complex_upper_tri_eq_zero_of_im_ne_zero
      (hut4 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [mat54_10] at hij ⊢)
      hcz_im 2] at hB_ge2
    omega
  · rw [finrank_ker_blockDiag22_sub_pow
        (!![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ].map Complex.ofReal)
        (!![l1, 0; 0, l2].map Complex.ofReal) _
        (hmap_bd _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)),
      ker_complex_real2_eq_zero_of_im_ne_zero (M := !![l1, 0; 0, l2])
        (hut2 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hcz_im 2,
      add_zero] at hB_ge2
    have hle1 := (ker_complex_simRot2_eq (Real.cos ψ) (Real.sin_pos_of_mem_Ioo hψ).ne'
      ((c : ℂ) * z₀) 2 (by decide)).2
    omega
  · rw [finrank_ker_blockDiag22_sub_pow
        (!![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ].map Complex.ofReal)
        (!![l, 0; 0, l].map Complex.ofReal) _
        (hmap_bd _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)),
      ker_complex_real2_eq_zero_of_im_ne_zero (M := !![l, 0; 0, l])
        (hut2 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hcz_im 2,
      add_zero] at hB_ge2
    have hle1 := (ker_complex_simRot2_eq (Real.cos ψ) (Real.sin_pos_of_mem_Ioo hψ).ne'
      ((c : ℂ) * z₀) 2 (by decide)).2
    omega
  · rw [finrank_ker_blockDiag22_sub_pow
        (!![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ].map Complex.ofReal)
        (!![l, 1; 0, l].map Complex.ofReal) _
        (hmap_bd _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)),
      ker_complex_real2_eq_zero_of_im_ne_zero (M := !![l, 1; 0, l])
        (hut2 _ fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) hcz_im 2,
      add_zero] at hB_ge2
    have hle1 := (ker_complex_simRot2_eq (Real.cos ψ) (Real.sin_pos_of_mem_Ioo hψ).ne'
      ((c : ℂ) * z₀) 2 (by decide)).2
    omega
  · have hB_eq12 :
        Module.finrank ℂ (LinearMap.ker ((((mat54_14 l μ ψ).map Complex.ofReal -
          Matrix.scalar (Fin 4) ((c : ℂ) * z₀)) ^ 2).mulVecLin)) =
        Module.finrank ℂ (LinearMap.ker ((((mat54_14 l μ ψ).map Complex.ofReal -
          Matrix.scalar (Fin 4) ((c : ℂ) * z₀)) ^ 1).mulVecLin)) := by
      rw [finrank_ker_blockDiag22_sub_pow
          (!![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ].map Complex.ofReal)
          (!![l, -μ; μ, l].map Complex.ofReal) _
          (hmap_bd _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) _ 2,
        finrank_ker_blockDiag22_sub_pow
          (!![Real.cos ψ, -Real.sin ψ; Real.sin ψ, Real.cos ψ].map Complex.ofReal)
          (!![l, -μ; μ, l].map Complex.ofReal) _
          (hmap_bd _ _ _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl)) _ 1,
        (ker_complex_simRot2_eq (Real.cos ψ) (Real.sin_pos_of_mem_Ioo hψ).ne' _ 2 (by decide)).1,
        (ker_complex_simRot2_eq (Real.cos ψ) (Real.sin_pos_of_mem_Ioo hψ).ne' _ 1 (by decide)).1,
        (ker_complex_simRot2_eq l hμ.ne' _ 2 (by decide)).1,
        (ker_complex_simRot2_eq l hμ.ne' _ 1 (by decide)).1]
    have ha_ge2_1 : 2 ≤ Module.finrank ℂ (LinearMap.ker ((Mℂ ^ 1).mulVecLin)) := by
      rw [hker z₀ 1, ← hB_eq12]
      exact hB_ge2
    let r₁ : Fin 4 → ℂ := Mℂ.mulVec w₂
    let r₂ : Fin 4 → ℂ := Mℂ.mulVec ![1, 0, 0, 0]
    let r₃ : Fin 4 → ℂ := Mℂ.mulVec ![0, 0, 1, 0]
    have hr₁_mem : r₁ ∈ LinearMap.range Mℂ.mulVecLin := ⟨w₂, rfl⟩
    have hr₂_mem : r₂ ∈ LinearMap.range Mℂ.mulVecLin := ⟨![1, 0, 0, 0], rfl⟩
    have hr₃_mem : r₃ ∈ LinearMap.range Mℂ.mulVecLin := ⟨![0, 0, 1, 0], rfl⟩
    have hr_ind : LinearIndependent ℂ
        ![(⟨r₁, hr₁_mem⟩ : LinearMap.range Mℂ.mulVecLin), ⟨r₂, hr₂_mem⟩, ⟨r₃, hr₃_mem⟩] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_three] at ha
      have hval := congrArg Subtype.val ha
      have eq3 : a 2 * (Real.sin φ : ℂ) = 0 := by
        have h3 := congrFun hval 3
        have hr1_3 : r₁ 3 = 0 := by rw [show r₁ = w₁ from hw₂_step]; rfl
        have hr2_3 : r₂ 3 = 0 := by
          simp [r₂, Mℂ, mat54_omitted_5, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.scalar_apply]
        have hr3_3 : r₃ 3 = (Real.sin φ : ℂ) := by
          simp [r₃, Mℂ, mat54_omitted_5, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.scalar_apply]
        simpa [hr1_3, hr2_3, hr3_3] using h3
      have hsinℂ_ne : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
      have ha2 : a 2 = 0 := (mul_eq_zero.mp eq3).resolve_right hsinℂ_ne
      have eq0 : a 0 + a 1 * (-Complex.I * (Real.sin φ : ℂ)) = 0 := by
        have h0 := congrFun hval 0
        have hr1_0 : r₁ 0 = 1 := by rw [show r₁ = w₁ from hw₂_step]; rfl
        have hr2_0 : r₂ 0 = -Complex.I * (Real.sin φ : ℂ) := by
          simp [r₂, Mℂ, mat54_omitted_5, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.scalar_apply]
        have hr3_0 : r₃ 0 = 1 := by
          simp [r₃, Mℂ, mat54_omitted_5, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.scalar_apply]
        simpa [hr1_0, hr2_0, hr3_0, ha2] using h0
      have eq1 : a 0 * (-Complex.I) + a 1 * (Real.sin φ : ℂ) = 0 := by
        have h1 := congrFun hval 1
        have hr1_1 : r₁ 1 = -Complex.I := by rw [show r₁ = w₁ from hw₂_step]; rfl
        have hr2_1 : r₂ 1 = (Real.sin φ : ℂ) := by
          simp [r₂, Mℂ, mat54_omitted_5, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.scalar_apply]
        have hr3_1 : r₃ 1 = 0 := by
          simp [r₃, Mℂ, mat54_omitted_5, z₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.scalar_apply]
        simpa [hr1_1, hr2_1, hr3_1, ha2] using h1
      have hcomb : a 1 * ((2 : ℂ) * (Real.sin φ : ℂ)) = 0 := by
        have hlhs :
            Complex.I * (a 0 + a 1 * (-Complex.I * (Real.sin φ : ℂ))) +
              (a 0 * (-Complex.I) + a 1 * (Real.sin φ : ℂ)) =
            a 1 * ((2 : ℂ) * (Real.sin φ : ℂ)) := by
          ring_nf
          simp [Complex.I_sq]
          ring
        have h0 := congrArg (Complex.I * ·) eq0
        have hsum0 := congrArg₂ (· + ·) h0 eq1
        rw [mul_zero, add_zero] at hsum0
        rwa [hlhs] at hsum0
      have ha1 : a 1 = 0 :=
        (mul_eq_zero.mp hcomb).resolve_right (mul_ne_zero two_ne_zero hsinℂ_ne)
      have ha0 : a 0 = 0 := by simpa [ha1] using eq0
      intro i; fin_cases i
      · exact ha0
      · exact ha1
      · exact ha2
    have hrange_ge3 : 3 ≤ Module.finrank ℂ (LinearMap.range Mℂ.mulVecLin) := by
      simpa using hr_ind.fintype_card_le_finrank
    have hrn := LinearMap.finrank_range_add_finrank_ker Mℂ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    rw [pow_one] at ha_ge2_1
    omega

/-- There exists an invertible `4 × 4` real matrix that is not proportionally similar to any
matrix in `InPaperMD54MatrixList` (witnessed by every omitted family). -/
theorem not_forall_isUnit_exists_inPaperMD54MatrixList :
    ¬ ∀ A : Matrix (Fin 4) (Fin 4) ℝ, IsUnit A →
      ∃ B : Matrix (Fin 4) (Fin 4) ℝ, InPaperMD54MatrixList B ∧ IsPropSimilar A B := by
  intro hall
  obtain ⟨B, hB, hsim⟩ := hall mat54_omitted_2 isUnit_mat54_omitted_2
  exact not_isPropSimilar_inPaperMD54MatrixList_omitted_2 hB hsim

end Papers.arxiv_1504_04431
