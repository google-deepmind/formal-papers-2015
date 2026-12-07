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

public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.LinearAlgebra.Charpoly.RealFactorization
import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Proportional Similarity, Pfaffian Determinant Formula, and Real Canonical Forms

This module formalizes under standard Lean axioms the linear-algebraic foundations and
proportional-similarity classifications of invertible real matrices in dimensions $3$ and $4$
associated with `arXiv:1504.04431`:

1. **Skew-symmetric $4 \times 4$ determinant and Pfaffian identity**:
   `det_skewSymmetric_fin_four` and `det_skewSymmetric_fin_four_eq_zero_iff` proving
   $\det A = (A_{01} A_{23} - A_{02} A_{13} + A_{03} A_{12})^2$ and the vanishing criterion for
   any real skew-symmetric $4 \times 4$ matrix $A^\top = -A$.
2. **Proportional similarity of square real matrices**:
   `IsPropSimilar`, equivalence with scalar-rescaled matrix similarity
   `isPropSimilar_iff_isSimilar_smul`, equivalence-relation properties (`IsPropSimilar.refl`,
   `IsPropSimilar.symm`, `IsPropSimilar.trans`), unit invariance (`IsPropSimilar.isUnit_iff`),
   and shifted power kernel-dimension invariants over both $\mathbb{R}$ and $\mathbb{C}$.
3. **$\mathrm{GL}_3(\mathbb{R})$ proportional-similarity canonical forms**:
   the four canonical families `mat43_1`, `mat43_2`, `mat43_3`, and `mat43_4`, their invertibility
   under parameter constraints, and the exhaustive classification `exists_isPropSimilar_fin_three`
   of every $A \in \mathrm{GL}_3(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_1504_04431.det_skewSymmetric_fin_four`,
  `Papers.arxiv_1504_04431.det_skewSymmetric_fin_four_eq_zero_iff`
* `Papers.arxiv_1504_04431.IsPropSimilar`,
  `Papers.arxiv_1504_04431.isPropSimilar_iff_isSimilar_smul`,
  `Papers.arxiv_1504_04431.IsPropSimilar.refl`,
  `Papers.arxiv_1504_04431.IsPropSimilar.symm`,
  `Papers.arxiv_1504_04431.IsPropSimilar.trans`,
  `Papers.arxiv_1504_04431.IsPropSimilar.isUnit_iff`,
  `Papers.arxiv_1504_04431.IsPropSimilar.exists_finrank_ker_sub_pow_eq`,
  `Papers.arxiv_1504_04431.IsPropSimilar.exists_finrank_ker_complex_sub_pow_eq`
* `Papers.arxiv_1504_04431.mat43_1`, `Papers.arxiv_1504_04431.mat43_2`,
  `Papers.arxiv_1504_04431.mat43_3`, `Papers.arxiv_1504_04431.mat43_4`,
  `Papers.arxiv_1504_04431.exists_isPropSimilar_fin_three`

## Source correspondence

* Proposition 3.2(1.1--1.4): `mat43_1`, `mat43_2`, `mat43_3`, `mat43_4`,
  `exists_isPropSimilar_fin_three`.
* Theorem 4.5(ii) and Remark 4.6(i): `IsPropSimilar`, `isPropSimilar_iff_isSimilar_smul`.
* Lemma 4.15: `det_skewSymmetric_fin_four`, `det_skewSymmetric_fin_four_eq_zero_iff`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1504_04431

/-! ### 1. Skew-symmetric `4 × 4` determinant and Pfaffian identity -/

/-- The determinant of any skew-symmetric `4 × 4` real matrix `A` (`Aᵀ = -A`) equals the square of
its Pfaffian `A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2`. -/
theorem det_skewSymmetric_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) (hskew : Aᵀ = -A) :
    A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 := by
  have entry : ∀ i j : Fin 4, A j i = -A i j := fun i j ↦ by
    have h := congrFun (congrFun hskew i) j
    simpa [Matrix.transpose_apply] using h
  have h00 : A 0 0 = 0 := by linarith [entry 0 0]
  have h11 : A 1 1 = 0 := by linarith [entry 1 1]
  have h22 : A 2 2 = 0 := by linarith [entry 2 2]
  have h33 : A 3 3 = 0 := by linarith [entry 3 3]
  have h10 : A 1 0 = -A 0 1 := entry 0 1
  have h20 : A 2 0 = -A 0 2 := entry 0 2
  have h30 : A 3 0 = -A 0 3 := entry 0 3
  have h21 : A 2 1 = -A 1 2 := entry 1 2
  have h31 : A 3 1 = -A 1 3 := entry 1 3
  have h32 : A 3 2 = -A 2 3 := entry 2 3
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue]
  norm_num [Fin.ext_iff, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

/-- A skew-symmetric `4 × 4` real matrix `A` (`Aᵀ = -A`) has determinant zero if and only if
`A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 = 0`. -/
theorem det_skewSymmetric_fin_four_eq_zero_iff (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hskew : Aᵀ = -A) :
    A.det = 0 ↔ A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 = 0 := by
  rw [det_skewSymmetric_fin_four A hskew, sq_eq_zero_iff]

/-! ### 2. Proportional similarity of square real matrices -/

/-- Two `n × n` real matrices `A` and `B` are *proportionally similar* if there exist a nonzero
real scalar `c ≠ 0` and an invertible `n × n` real matrix `C` such that `c • A = C * B * C⁻¹`. -/
def IsPropSimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∃ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C ∧ c • A = C * B * C⁻¹

/-- Definitional expansion of `IsPropSimilar`. -/
theorem isPropSimilar_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    IsPropSimilar A B =
      (∃ c : ℝ, c ≠ 0 ∧ ∃ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C ∧ c • A = C * B * C⁻¹) :=
  rfl

/-- Characterization of `IsPropSimilar A B` via `Matrix.IsSimilar (c • A) B`. -/
@[simp, grind =]
theorem isPropSimilar_iff_isSimilar_smul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} :
    IsPropSimilar A B ↔ ∃ c : ℝ, c ≠ 0 ∧ Matrix.IsSimilar (c • A) B := by
  constructor
  · rintro ⟨c, hc, C, hC, hCB⟩
    obtain ⟨u, rfl⟩ := hC
    refine ⟨c, hc, u⁻¹, ?_⟩
    have huinv : (u.val : Matrix (Fin n) (Fin n) ℝ)⁻¹ = u.inv :=
      Matrix.inv_eq_right_inv u.val_inv
    rw [huinv] at hCB
    calc
      u⁻¹.val * (c • A) * u⁻¹.inv = u.inv * (u.val * B * u.inv) * u.val := by
        rw [hCB]; rfl
      _ = B := by simp [mul_assoc]
  · rintro ⟨c, hc, P, hP⟩
    refine ⟨c, hc, P.inv, P⁻¹.isUnit, ?_⟩
    have hPinv : (P.inv : Matrix (Fin n) (Fin n) ℝ)⁻¹ = P.val :=
      Matrix.inv_eq_right_inv P.inv_val
    rw [hPinv, ← hP]
    simp [mul_assoc]

/-- Proportional similarity is reflexive. -/
@[refl]
theorem IsPropSimilar.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : IsPropSimilar A A := by
  rw [isPropSimilar_iff_isSimilar_smul]
  exact ⟨1, one_ne_zero, by simpa using Matrix.IsSimilar.refl A⟩

/-- Proportional similarity is symmetric. -/
@[symm]
theorem IsPropSimilar.symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : IsPropSimilar A B) :
    IsPropSimilar B A := by
  rw [isPropSimilar_iff_isSimilar_smul] at h ⊢
  obtain ⟨c, hc, P, rfl⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, P⁻¹, ?_⟩
  simp [mul_assoc, inv_smul_smul₀ hc]

/-- Proportional similarity is transitive. -/
@[trans]
theorem IsPropSimilar.trans {n : ℕ} {A B D : Matrix (Fin n) (Fin n) ℝ}
    (hAB : IsPropSimilar A B) (hBD : IsPropSimilar B D) : IsPropSimilar A D := by
  rw [isPropSimilar_iff_isSimilar_smul] at hAB hBD ⊢
  obtain ⟨c₁, hc₁, P₁, hP₁⟩ := hAB
  obtain ⟨c₂, hc₂, P₂, hP₂⟩ := hBD
  refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, P₂ * P₁, ?_⟩
  calc
    (P₂ * P₁).val * ((c₂ * c₁) • A) * (P₂ * P₁).inv
      = P₂.val * (c₂ • (P₁.val * (c₁ • A) * P₁.inv)) * P₂.inv := by
        simp [mul_smul, mul_assoc]
    _ = P₂.val * (c₂ • B) * P₂.inv := by rw [hP₁]
    _ = D := hP₂

/-- Ordinary matrix similarity implies proportional similarity (with scalar `c = 1`). -/
theorem IsPropSimilar.of_isSimilar {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : Matrix.IsSimilar A B) : IsPropSimilar A B := by
  rw [isPropSimilar_iff_isSimilar_smul]
  exact ⟨1, one_ne_zero, by simpa using h⟩

/-- Scaling a matrix by a nonzero real scalar produces a proportionally similar matrix. -/
theorem isPropSimilar_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : c ≠ 0) :
    IsPropSimilar (c • A) A := by
  rw [isPropSimilar_iff_isSimilar_smul]
  exact ⟨c⁻¹, inv_ne_zero hc, by simpa [inv_smul_smul₀ hc] using Matrix.IsSimilar.refl A⟩

/-- Proportional similarity preserves matrix invertibility (`IsUnit`). -/
theorem IsPropSimilar.isUnit_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPropSimilar A B) : IsUnit A ↔ IsUnit B := by
  rw [isPropSimilar_iff_isSimilar_smul] at h
  obtain ⟨c, hc, hsim⟩ := h
  rw [← hsim.isUnit_iff]
  have hc_unit : IsUnit (Matrix.scalar (Fin n) c) := by
    refine ⟨⟨Matrix.scalar (Fin n) c, Matrix.scalar (Fin n) c⁻¹, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hsmul : c • A = Matrix.scalar (Fin n) c * A := by
    ext i j; simp [Matrix.scalar_apply]
  rw [hsmul]
  exact ⟨fun hA ↦ hc_unit.mul hA, fun hprod ↦ by
    have h' : IsUnit (Matrix.scalar (Fin n) c⁻¹ * (Matrix.scalar (Fin n) c * A)) := by
      have hinv : IsUnit (Matrix.scalar (Fin n) c⁻¹) := by
        refine ⟨⟨Matrix.scalar (Fin n) c⁻¹, Matrix.scalar (Fin n) c, ?_, ?_⟩, rfl⟩
        · rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        · rw [← map_mul, mul_inv_cancel₀ hc, map_one]
      exact hinv.mul hprod
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h'⟩

private theorem isSimilar_map_ringHom {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {A B : Matrix (Fin n) (Fin n) R} (h : Matrix.IsSimilar A B) :
    Matrix.IsSimilar (A.map f) (B.map f) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨Units.map f.mapMatrix.toMonoidHom P, ?_⟩
  change f.mapMatrix P.val * f.mapMatrix A * f.mapMatrix P.inv =
    f.mapMatrix (P.val * A * P.inv)
  rw [map_mul, map_mul]

private theorem finrank_ker_smul_sub_pow_eq {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) {c : K} (hc : c ≠ 0) (z : K) (r : ℕ) :
    Module.finrank K (LinearMap.ker (((M - Matrix.scalar (Fin n) z) ^ r).mulVecLin)) =
      Module.finrank K
        (LinearMap.ker (((c • M - Matrix.scalar (Fin n) (c * z)) ^ r).mulVecLin)) := by
  have hpow : (c • M - Matrix.scalar (Fin n) (c * z)) ^ r =
      (c ^ r) • ((M - Matrix.scalar (Fin n) z) ^ r) := by
    have hsub : c • M - Matrix.scalar (Fin n) (c * z) = c • (M - Matrix.scalar (Fin n) z) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, mul_sub]
    rw [hsub, smul_pow]
  rw [hpow]
  have hcr : c ^ r ≠ 0 := pow_ne_zero r hc
  have hker :
      LinearMap.ker (((c ^ r) • (M - Matrix.scalar (Fin n) z) ^ r).mulVecLin) =
        LinearMap.ker (((M - Matrix.scalar (Fin n) z) ^ r).mulVecLin) := by
    ext v
    simp [hcr]
  rw [hker]

/-- Real shifted-power kernel-dimension invariant of proportional similarity: if
`IsPropSimilar A B`, there exists `c ≠ 0` matching the kernel dimensions of `(A - μ I)^r` and
`(B - (c * μ) I)^r` for all `μ : ℝ` and `r : ℕ`. -/
theorem IsPropSimilar.exists_finrank_ker_sub_pow_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : IsPropSimilar A B) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (μ : ℝ) (r : ℕ),
      Module.finrank ℝ (LinearMap.ker (((A - Matrix.scalar (Fin n) μ) ^ r).mulVecLin)) =
        Module.finrank ℝ
          (LinearMap.ker (((B - Matrix.scalar (Fin n) (c * μ)) ^ r).mulVecLin)) := by
  obtain ⟨c, hc, hsim⟩ := isPropSimilar_iff_isSimilar_smul.mp h
  refine ⟨c, hc, fun μ r ↦ ?_⟩
  rw [finrank_ker_smul_sub_pow_eq A hc μ r]
  exact hsim.finrank_ker_sub_pow_eq (c * μ) r

/-- Complexified shifted-power kernel-dimension invariant of proportional similarity: if
`IsPropSimilar A B`, there exists `c ≠ 0` matching the complex kernel dimensions of
`(A_ℂ - z I)^r` and `(B_ℂ - (c * z) I)^r` for all `z : ℂ` and `r : ℕ`. -/
theorem IsPropSimilar.exists_finrank_ker_complex_sub_pow_eq {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (h : IsPropSimilar A B) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (z : ℂ) (r : ℕ),
      Module.finrank ℂ
        (LinearMap.ker (((A.map Complex.ofReal - Matrix.scalar (Fin n) z) ^ r).mulVecLin)) =
      Module.finrank ℂ
        (LinearMap.ker
          (((B.map Complex.ofReal - Matrix.scalar (Fin n) ((c : ℂ) * z)) ^ r).mulVecLin)) := by
  obtain ⟨c, hc, hsim⟩ := isPropSimilar_iff_isSimilar_smul.mp h
  have hcℂ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsimℂ : Matrix.IsSimilar ((c : ℂ) • A.map Complex.ofReal) (B.map Complex.ofReal) := by
    have hmap := isSimilar_map_ringHom Complex.ofRealHom hsim
    have hsmul : (c • A).map Complex.ofRealHom = (c : ℂ) • A.map Complex.ofReal := by
      ext i j; simp
    rwa [← hsmul]
  refine ⟨c, hc, fun z r ↦ ?_⟩
  rw [finrank_ker_smul_sub_pow_eq (A.map Complex.ofReal) hcℂ z r]
  exact hsimℂ.finrank_ker_sub_pow_eq ((c : ℂ) * z) r

/-! ### 3. `GL_3(ℝ)` canonical forms and classification -/

/-- First `GL_3(ℝ)` canonical matrix family `diag(λ₁, λ₂, 1)`. -/
def mat43_1 (lam₁ lam₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam₁, 0, 0;
     0, lam₂, 0;
     0, 0, 1]

/-- Second `GL_3(ℝ)` canonical matrix family `fromBlocks [[λ, 1], [0, λ]] 0 0 [[1]]`. -/
def mat43_2 (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam, 1, 0;
     0, lam, 0;
     0, 0, 1]

/-- Third `GL_3(ℝ)` canonical matrix `upperJordanBlock 3 1`. -/
def mat43_3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0;
     0, 1, 1;
     0, 0, 1]

/-- Fourth `GL_3(ℝ)` canonical matrix family with a `2 × 2` rotation block of angle `φ` and a
`1 × 1` scalar block `λ`. -/
noncomputable def mat43_4 (lam φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, -Real.sin φ, 0;
     Real.sin φ, Real.cos φ, 0;
     0, 0, lam]

/-- `mat43_1 lam₁ lam₂` is invertible whenever `lam₁ ≠ 0` and `lam₂ ≠ 0`. -/
theorem isUnit_mat43_1 {lam₁ lam₂ : ℝ} (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    IsUnit (mat43_1 lam₁ lam₂) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (mat43_1 lam₁ lam₂).det = lam₁ * lam₂ := by
    rw [mat43_1, Matrix.det_fin_three]
    simp
  rw [hdet]
  exact mul_ne_zero h₁ h₂

/-- `mat43_2 lam` is invertible whenever `lam ≠ 0`. -/
theorem isUnit_mat43_2 {lam : ℝ} (h : lam ≠ 0) : IsUnit (mat43_2 lam) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (mat43_2 lam).det = lam ^ 2 := by
    rw [mat43_2, Matrix.det_fin_three]
    simp [sq]
  rw [hdet]
  exact pow_ne_zero 2 h

/-- `mat43_3` is invertible. -/
theorem isUnit_mat43_3 : IsUnit mat43_3 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : mat43_3.det = 1 := by
    rw [mat43_3, Matrix.det_fin_three]
    simp
  rw [hdet]
  exact one_ne_zero

/-- `mat43_4 lam φ` is invertible whenever `lam ≠ 0`. -/
theorem isUnit_mat43_4 {lam φ : ℝ} (h : lam ≠ 0) : IsUnit (mat43_4 lam φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (mat43_4 lam φ).det = lam := by
    rw [mat43_4, Matrix.det_fin_three]
    have h00 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 0 0 =
        Real.cos φ := rfl
    have h01 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 0 1 =
        -Real.sin φ := rfl
    have h02 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 0 2 = 0 := rfl
    have h10 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 1 0 =
        Real.sin φ := rfl
    have h11 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 1 1 =
        Real.cos φ := rfl
    have h12 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 1 2 = 0 := rfl
    have h20 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 2 0 = 0 := rfl
    have h21 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 2 1 = 0 := rfl
    have h22 : !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, lam] 2 2 =
        lam := rfl
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    linear_combination lam * Real.cos_sq_add_sin_sq φ
  rw [hdet]
  exact h

/-- Polar decomposition of the coefficients of a monic real quadratic `X^2 + b X + c` with negative
discriminant `b^2 - 4 c < 0`: `c = r^2` (`r > 0`) and `b = -2 r cos φ` (`φ ∈ (0, π)`). -/
theorem exists_polar_of_discriminant_neg {b c : ℝ} (hdisc : b ^ 2 - 4 * c < 0) :
    ∃ r > 0, ∃ φ ∈ Set.Ioo 0 Real.pi, b = -2 * r * Real.cos φ ∧ c = r ^ 2 := by
  have hc_pos : 0 < c := by nlinarith [sq_nonneg b]
  let r : ℝ := Real.sqrt c
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
  have hr_sq : r ^ 2 = c := Real.sq_sqrt hc_pos.le
  have habs_sq : (-b / (2 * r)) ^ 2 < 1 := by
    rw [div_pow, neg_sq, mul_pow, hr_sq]
    have h4c : 0 < 2 ^ 2 * c := by positivity
    rw [div_lt_one h4c]
    linarith
  have hlt1 : -b / (2 * r) < 1 := by nlinarith [sq_nonneg (-b / (2 * r) - 1)]
  have hgt_neg1 : -1 < -b / (2 * r) := by nlinarith [sq_nonneg (-b / (2 * r) + 1)]
  let φ : ℝ := Real.arccos (-b / (2 * r))
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hlt1
  have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hgt_neg1
  have hcos : Real.cos φ = -b / (2 * r) := Real.cos_arccos hgt_neg1.le hlt1.le
  refine ⟨r, hr_pos, φ, ⟨hφ_pos, hφ_lt⟩, ?_, hr_sq.symm⟩
  have hr2_ne : 2 * r ≠ 0 := by positivity
  rw [hcos]
  field_simp [hr2_ne]

/-- Every endomorphism `f` of a `2`-dimensional real vector space satisfying
`(f - cos φ • 1)^2 + sin^2 φ • 1 = 0` (`φ ∈ (0, π)`) admits a basis in which its matrix is the
plane rotation `[[cos φ, -sin φ], [sin φ, cos φ]]`. -/
theorem exists_basis_plane_rotation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hdim : Module.finrank ℝ V = 2) (f : Module.End ℝ V)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi)
    (hquad : ((f - Real.cos φ • (1 : Module.End ℝ V)) ^ 2 +
      (Real.sin φ ^ 2) • (1 : Module.End ℝ V)) = 0) :
    ∃ b : Module.Basis (Fin 2) ℝ V,
      LinearMap.toMatrix b b f = !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ
  have hsin_ne : Real.sin φ ≠ 0 := hsin_pos.ne'
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let g : Module.End ℝ V := f - Real.cos φ • (1 : Module.End ℝ V)
  let v₁ : V := (Real.sin φ)⁻¹ • (g v₀)
  have hg_sq : ∀ x : V, g (g x) = -(Real.sin φ ^ 2 • x) := fun x ↦ by
    have hx := LinearMap.congr_fun hquad x
    change g (g x) + (Real.sin φ ^ 2) • x = 0 at hx
    exact eq_neg_of_add_eq_zero_left hx
  have hfv₀ : f v₀ = Real.cos φ • v₀ + Real.sin φ • v₁ := by
    have hgv₀ : Real.sin φ • v₁ = g v₀ := by
      dsimp only [v₁]
      rw [smul_smul, mul_inv_cancel₀ hsin_ne, one_smul]
    rw [hgv₀]
    dsimp only [g]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, add_sub_cancel]
  have hfv₁ : f v₁ = -Real.sin φ • v₀ + Real.cos φ • v₁ := by
    have hgv₁ : g v₁ = -Real.sin φ • v₀ := by
      dsimp only [v₁]
      rw [map_smul, hg_sq v₀, smul_neg, smul_smul, sq, inv_mul_cancel_left₀ hsin_ne, neg_smul]
    have hf_eq : f v₁ = g v₁ + Real.cos φ • v₁ := by
      dsimp only [g]
      rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_add_cancel]
    rw [hf_eq, hgv₁]
  have hind : LinearIndependent ℝ ![v₀, v₁] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_two] at ha
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    by_cases ha1 : a 1 = 0
    · rw [ha1, zero_smul, add_zero] at ha
      have ha0 : a 0 = 0 := (smul_eq_zero.mp ha).resolve_right hv₀
      intro i; fin_cases i <;> assumption
    · exfalso
      have hgv₀_span : g v₀ = (-(a 0 * Real.sin φ / a 1)) • v₀ := by
        have h1 : a 1 • v₁ = -(a 0 • v₀) := eq_neg_of_add_eq_zero_right ha
        dsimp only [v₁] at h1
        have h2 := congrArg ((Real.sin φ * (a 1)⁻¹) • ·) h1
        simp only [smul_smul, smul_neg] at h2
        have hcoeff : Real.sin φ * (a 1)⁻¹ * (a 1 * (Real.sin φ)⁻¹) = 1 := by
          field_simp [ha1, hsin_ne]
        rw [hcoeff, one_smul, ← neg_smul] at h2
        rw [h2]
        congr 1
        field_simp [ha1]
      let μ := -(a 0 * Real.sin φ / a 1)
      have hgg : g (g v₀) = (μ ^ 2) • v₀ := by
        rw [hgv₀_span, map_smul, hgv₀_span, smul_smul, sq]
      rw [hg_sq v₀] at hgg
      have hdiff : (μ ^ 2 + Real.sin φ ^ 2) • v₀ = 0 := by
        rw [add_smul, ← hgg, neg_add_cancel]
      have hcoeff0 : μ ^ 2 + Real.sin φ ^ 2 = 0 := (smul_eq_zero.mp hdiff).resolve_right hv₀
      nlinarith [sq_nonneg μ, sq_pos_of_pos hsin_pos]
  let b : Module.Basis (Fin 2) ℝ V :=
    basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin, hdim])
  have hb0 : b 0 = v₀ := by simp [b]
  have hb1 : b 1 = v₁ := by simp [b]
  refine ⟨b, ?_⟩
  have hcol0 : (b.repr (f (b 0))) 0 = Real.cos φ ∧ (b.repr (f (b 0))) 1 = Real.sin φ := by
    rw [hb0, hfv₀, ← hb0, ← hb1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  have hcol1 : (b.repr (f (b 1))) 0 = -Real.sin φ ∧ (b.repr (f (b 1))) 1 = Real.cos φ := by
    rw [hb1, hfv₁, ← hb0, ← hb1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  ext i j
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases j
  · exact hcol0.1
  · exact hcol1.1
  · exact hcol0.2
  · exact hcol1.2

/-- If `A : Matrix (Fin n) (Fin n) ℝ` has a completely split characteristic polynomial over `ℝ`,
then the maximal generalized eigenspaces of `A.mulVecLin` span `Fin n → ℝ`. -/
theorem iSup_maxGenEigenspace_eq_top_of_splits {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsplit : A.charpoly.Splits) :
    ⨆ lam : ℝ, Module.End.maxGenEigenspace
      (A.mulVecLin : Module.End ℝ (Fin n → ℝ)) lam = ⊤ := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := A.mulVecLin
  have hf_char : f.charpoly = A.charpoly := Matrix.charpoly_mulVecLin A
  have hsplit_f : f.charpoly.Splits := hf_char ▸ hsplit
  have hprod : f.charpoly =
      ∏ μ ∈ f.charpoly.roots.toFinset,
        (Polynomial.X - Polynomial.C μ) ^ f.charpoly.roots.count μ := by
    conv_lhs => rw [hsplit_f.eq_prod_roots_of_monic f.charpoly_monic]
    exact Finset.prod_multiset_map_count f.charpoly.roots (fun μ ↦ Polynomial.X - Polynomial.C μ)
  have hsep : ∀ μ ∈ f.charpoly.roots.toFinset, ∀ ν ∈ f.charpoly.roots.toFinset,
      μ ≠ ν → IsUnit (μ - ν) :=
    fun _ _ _ _ hne ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  have haeval : Polynomial.aeval f f.charpoly = 0 := f.aeval_self_charpoly
  rw [hprod] at haeval
  have hker := f.ker_aeval_prod_X_sub_C_pow_eq_biSup f.charpoly.roots.toFinset hsep
    (fun μ ↦ f.charpoly.roots.count μ)
  rw [haeval, LinearMap.ker_zero] at hker
  change ⨆ lam : ℝ, f.maxGenEigenspace lam = ⊤
  rw [eq_top_iff, hker]
  exact iSup₂_le fun μ _ ↦ le_iSup_of_le μ (f.genEigenspace_le_maximal μ _)

/-- Scaling an upper Jordan block `upperJordanBlock r μ` by `c ≠ 0` produces a matrix similar to
`upperJordanBlock r (c * μ)`. -/
theorem isSimilar_smul_upperJordanBlock {r : ℕ} {c : ℝ} (hc : c ≠ 0) (μ : ℝ) :
    Matrix.IsSimilar (c • Matrix.upperJordanBlock r μ) (Matrix.upperJordanBlock r (c * μ)) := by
  have htri : (c • Matrix.upperJordanBlock r μ).IsUpperTriangular := by
    intro i j hij
    change c * Matrix.upperJordanBlock r μ i j = 0
    rw [Matrix.upperJordanBlock_isUpperTriangular r μ hij, mul_zero]
  have hdiag : ∀ i : Fin r, (c • Matrix.upperJordanBlock r μ) i i = c * μ := fun i ↦ by
    simp
  have hsuper : ∀ i j : Fin r, (j : ℕ) = (i : ℕ) + 1 →
      (c • Matrix.upperJordanBlock r μ) i j = c := fun i j hij ↦ by
    change c * Matrix.upperJordanBlock r μ i j = c
    rw [Matrix.upperJordanBlock_apply_superdiag r μ hij, mul_one]
  exact Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero _ htri (c * μ) c hdiag hsuper hc

/-- Scaling a Jordan normal matrix `jordanNormalMatrix r μ hsum` by `c ≠ 0` produces a matrix
similar to `jordanNormalMatrix r (fun i ↦ c * μ i) hsum`. -/
theorem isSimilar_smul_jordanNormalMatrix {p n : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℝ)
    (hsum : ∑ i, r i = n) {c : ℝ} (hc : c ≠ 0) :
    Matrix.IsSimilar (c • Matrix.jordanNormalMatrix r μ hsum)
      (Matrix.jordanNormalMatrix r (fun i ↦ c * μ i) hsum) := by
  rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_smul, Matrix.jordanNormalMatrix_def]
  exact Matrix.isSimilar_sigmaBlockDiag r hsum fun i ↦ isSimilar_smul_upperJordanBlock hc (μ i)

/-- Every eigenvalue `μ i` of an invertible Jordan normal matrix with positive block sizes is
nonzero. -/
theorem jordanNormalMatrix_ne_zero {p n : ℕ} {r : Fin p → ℕ} {μ : Fin p → ℝ}
    (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i)
    (hunit : IsUnit (Matrix.jordanNormalMatrix r μ hsum)) (i : Fin p) :
    μ i ≠ 0 := by
  intro h0
  have hdet0 : (Matrix.jordanNormalMatrix r μ hsum).det = 0 := by
    rw [Matrix.det_of_isUpperTriangular (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum)]
    refine Finset.prod_eq_zero (Finset.mem_univ (Fin.cast hsum (finSigmaFinEquiv ⟨i, ⟨0, hr i⟩⟩)))
      ?_
    rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag, h0]
  have hdet_unit : IsUnit (Matrix.jordanNormalMatrix r μ hsum).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp hunit
  exact isUnit_iff_ne_zero.mp hdet_unit hdet0

/-- Entry evaluation helper for concrete `Matrix.jordanNormalMatrix` blocks. -/
theorem eval_jordanNormalMatrix_entry {p n : ℕ} (r : Fin p → ℕ) (μ : Fin p → ℝ)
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

private theorem isSimilar_fin_three_blocks_111 (μ : Fin 3 → ℝ) :
    Matrix.IsSimilar
      (Matrix.jordanNormalMatrix ![1, 1, 1] μ (by decide : ∑ i : Fin 3, (![1, 1, 1] i) = 3))
      !![μ 0, 0, 0; 0, μ 1, 0; 0, 0, μ 2] := by
  let hsum : ∑ i : Fin 3, (![1, 1, 1] i) = 3 := by decide
  have e00 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩
    0 0 (by decide) (by decide)
  have e01 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩
    0 1 (by decide) (by decide)
  have e02 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 0 2 ⟨0, by decide⟩ ⟨0, by decide⟩
    0 2 (by decide) (by decide)
  have e10 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 1 0 ⟨0, by decide⟩ ⟨0, by decide⟩
    1 0 (by decide) (by decide)
  have e11 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩
    1 1 (by decide) (by decide)
  have e12 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩
    1 2 (by decide) (by decide)
  have e20 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 2 0 ⟨0, by decide⟩ ⟨0, by decide⟩
    2 0 (by decide) (by decide)
  have e21 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩
    2 1 (by decide) (by decide)
  have e22 := eval_jordanNormalMatrix_entry ![1, 1, 1] μ hsum 2 2 ⟨0, by decide⟩ ⟨0, by decide⟩
    2 2 (by decide) (by decide)
  have heq : Matrix.jordanNormalMatrix ![1, 1, 1] μ hsum =
      !![μ 0, 0, 0; 0, μ 1, 0; 0, 0, μ 2] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using e00
    · simpa using e01
    · simpa using e02
    · simpa using e10
    · simpa using e11
    · simpa using e12
    · simpa using e20
    · simpa using e21
    · simpa using e22
  rw [heq]

private theorem isSimilar_fin_three_blocks_21 (a b : ℝ) :
    Matrix.IsSimilar
      (Matrix.jordanNormalMatrix ![2, 1] ![a, b] (by decide : ∑ i : Fin 2, (![2, 1] i) = 3))
      !![a, 1, 0; 0, a, 0; 0, 0, b] := by
  let hsum : ∑ i : Fin 2, (![2, 1] i) = 3 := by decide
  have e00 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩
    0 0 (by decide) (by decide)
  have e01 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 0 0 ⟨0, by decide⟩ ⟨1, by decide⟩
    0 1 (by decide) (by decide)
  have e02 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩
    0 2 (by decide) (by decide)
  have e10 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 0 0 ⟨1, by decide⟩ ⟨0, by decide⟩
    1 0 (by decide) (by decide)
  have e11 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 0 0 ⟨1, by decide⟩ ⟨1, by decide⟩
    1 1 (by decide) (by decide)
  have e12 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 0 1 ⟨1, by decide⟩ ⟨0, by decide⟩
    1 2 (by decide) (by decide)
  have e20 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 1 0 ⟨0, by decide⟩ ⟨0, by decide⟩
    2 0 (by decide) (by decide)
  have e21 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 1 0 ⟨0, by decide⟩ ⟨1, by decide⟩
    2 1 (by decide) (by decide)
  have e22 := eval_jordanNormalMatrix_entry ![2, 1] ![a, b] hsum 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩
    2 2 (by decide) (by decide)
  have heq : Matrix.jordanNormalMatrix ![2, 1] ![a, b] hsum =
      !![a, 1, 0; 0, a, 0; 0, 0, b] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using e00
    · simpa using e01
    · simpa using e02
    · simpa using e10
    · simpa using e11
    · simpa using e12
    · simpa using e20
    · simpa using e21
    · simpa using e22
  rw [heq]

/-- **Classification of `GL_3(ℝ)` up to proportional similarity.** Every invertible `3 × 3` real
matrix `A` is proportionally similar to at least one of `mat43_1 lam₁ lam₂` (`lam₁ ≠ 0`,
`lam₂ ≠ 0`), `mat43_2 lam` (`lam ≠ 0`), `mat43_3`, or `mat43_4 lam φ` (`lam ≠ 0`,
`φ ∈ Set.Ioo 0 Real.pi`). -/
theorem exists_isPropSimilar_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsUnit A) :
    (∃ lam₁ lam₂ : ℝ, lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ IsPropSimilar A (mat43_1 lam₁ lam₂)) ∨
    (∃ lam : ℝ, lam ≠ 0 ∧ IsPropSimilar A (mat43_2 lam)) ∨
    IsPropSimilar A mat43_3 ∨
    (∃ lam φ : ℝ, lam ≠ 0 ∧ φ ∈ Set.Ioo 0 Real.pi ∧ IsPropSimilar A (mat43_4 lam φ)) := by
  classical
  let f : Module.End ℝ (Fin 3 → ℝ) := A.mulVecLin
  obtain ⟨Q, hQ_irr, hQ_fac⟩ := LinearMap.exists_charpoly_eq_prod_linear_mul_quadratics f
  have hdeg_sum : f.charpoly.roots.card + 2 * Q.card = 3 := by
    have hdeg := congrArg Polynomial.natDegree hQ_fac
    have hprod1_ne : (f.charpoly.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod ≠ 0 :=
      (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r).ne_zero
    have hprod2_monic : Q.prod.Monic := by
      simpa using Polynomial.monic_multiset_prod_of_monic Q id (fun q hq ↦ (hQ_irr q hq).1)
    rw [f.charpoly_natDegree, Module.finrank_fin_fun,
      Polynomial.natDegree_mul hprod1_ne hprod2_monic.ne_zero,
      Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hdeg
    have hQ_deg : Q.prod.natDegree = 2 * Q.card := by
      rw [Polynomial.natDegree_multiset_prod_of_monic (t := Q) (fun q hq ↦ (hQ_irr q hq).1)]
      have hmap : Q.map Polynomial.natDegree = Multiset.replicate Q.card 2 :=
        Multiset.eq_replicate.mpr ⟨by simp, fun d hd ↦ by
          obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
          exact (hQ_irr q hq).2.2⟩
      rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm]
    omega
  rcases Nat.eq_zero_or_pos Q.card with hQ0 | hQpos
  · have hQ_emp : Q = 0 := Multiset.card_eq_zero.mp hQ0
    rw [hQ_emp, Multiset.prod_zero, mul_one] at hQ_fac
    have hsplit : A.charpoly.Splits := by
      rw [← Matrix.charpoly_mulVecLin A]
      change f.charpoly.Splits
      rw [hQ_fac]
      exact Polynomial.Splits.multisetProd fun p hp ↦ by
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.Splits.X_sub_C r
    obtain ⟨p, r, μ, hsum, hr_pos, hsim⟩ :=
      Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top A
        (iSup_maxGenEigenspace_eq_top_of_splits A hsplit)
    have hJ_unit : IsUnit (Matrix.jordanNormalMatrix r μ hsum) := hsim.isUnit_iff.mp hA
    have hμ_ne : ∀ i, μ i ≠ 0 := jordanNormalMatrix_ne_zero hsum hr_pos hJ_unit
    have hp_le : p ≤ 3 := by
      have h1 : p = ∑ _i : Fin p, 1 := by simp
      have h2 : ∑ _i : Fin p, 1 ≤ ∑ i : Fin p, r i :=
        Finset.sum_le_sum fun i _ ↦ hr_pos i
      omega
    have hp_pos : 0 < p := by
      by_contra hp0
      have hpz : p = 0 := by omega
      subst hpz
      simp at hsum
    interval_cases p
    · right; right; left
      have hJ : Matrix.jordanNormalMatrix r μ hsum = Matrix.upperJordanBlock 3 (μ 0) :=
        Matrix.jordanNormalMatrix_fin_one r μ hsum
      have hc : (μ 0)⁻¹ ≠ 0 := inv_ne_zero (hμ_ne 0)
      have hsim_c : Matrix.IsSimilar ((μ 0)⁻¹ • A) (Matrix.upperJordanBlock 3 1) := by
        have h1 : Matrix.IsSimilar ((μ 0)⁻¹ • A) ((μ 0)⁻¹ • Matrix.upperJordanBlock 3 (μ 0)) := by
          obtain ⟨P, hP⟩ := hsim
          refine ⟨P, ?_⟩
          rw [← hJ, ← hP]
          simp [mul_assoc]
        exact h1.trans (by
          simpa [inv_mul_cancel₀ (hμ_ne 0)] using isSimilar_smul_upperJordanBlock hc (μ 0))
      have hm3 : Matrix.upperJordanBlock 3 (1 : ℝ) = mat43_3 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mat43_3, Matrix.upperJordanBlock_apply]
      rw [hm3] at hsim_c
      exact isPropSimilar_iff_isSimilar_smul.mpr ⟨(μ 0)⁻¹, hc, hsim_c⟩
    · right; left
      have hsum2 : r 0 + r 1 = 3 := by simpa [Fin.sum_univ_two] using hsum
      have hr0_pos := hr_pos 0
      have hr1_pos := hr_pos 1
      have hperm : ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧
          Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
            (Matrix.jordanNormalMatrix ![2, 1] ![a, b] (by decide)) := by
        rcases (by omega : r 0 = 2 ∧ r 1 = 1 ∨ r 0 = 1 ∧ r 1 = 2) with ⟨hr0, hr1⟩ | ⟨hr0, hr1⟩
        · refine ⟨μ 0, μ 1, hμ_ne 0, hμ_ne 1,
            Matrix.isSimilar_jordanNormalMatrix_equiv hsum (by decide) (Equiv.refl (Fin 2))
              (fun i ↦ by fin_cases i <;> simp [hr0, hr1])
              (fun i ↦ by fin_cases i <;> simp)⟩
        · refine ⟨μ 1, μ 0, hμ_ne 1, hμ_ne 0,
            Matrix.isSimilar_jordanNormalMatrix_equiv hsum (by decide) (Equiv.swap 0 1)
              (fun i ↦ by fin_cases i <;> simp [hr0, hr1])
              (fun i ↦ by fin_cases i <;> simp)⟩
      obtain ⟨a, b, ha, hb, hsimJ⟩ := hperm
      have hsimA := hsim.trans hsimJ
      have hbinv : b⁻¹ ≠ 0 := inv_ne_zero hb
      refine ⟨b⁻¹ * a, mul_ne_zero hbinv ha, isPropSimilar_iff_isSimilar_smul.mpr ⟨b⁻¹, hbinv, ?_⟩⟩
      have h1 : Matrix.IsSimilar (b⁻¹ • A)
          (b⁻¹ • Matrix.jordanNormalMatrix ![2, 1] ![a, b] (by decide)) := by
        obtain ⟨P, hP⟩ := hsimA
        exact ⟨P, by rw [← hP]; simp [mul_assoc]⟩
      have h2 := h1.trans (isSimilar_smul_jordanNormalMatrix ![2, 1] ![a, b] (by decide) hbinv)
      have h3 : (fun i : Fin 2 ↦ b⁻¹ * (![a, b] i)) = ![b⁻¹ * a, 1] := by
        ext i; fin_cases i <;> simp [inv_mul_cancel₀ hb]
      rw [h3] at h2
      have h4 := h2.trans (isSimilar_fin_three_blocks_21 (b⁻¹ * a) 1)
      simpa [mat43_2] using h4
    · left
      have hsum3 : r 0 + r 1 + r 2 = 3 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum
      have hr0 : r 0 = 1 := by have := hr_pos 0; have := hr_pos 1; have := hr_pos 2; omega
      have hr1 : r 1 = 1 := by have := hr_pos 0; have := hr_pos 1; have := hr_pos 2; omega
      have hr2 : r 2 = 1 := by have := hr_pos 0; have := hr_pos 1; have := hr_pos 2; omega
      have hsimJ : Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
          (Matrix.jordanNormalMatrix ![1, 1, 1] μ (by decide)) :=
        Matrix.isSimilar_jordanNormalMatrix_equiv hsum (by decide) (Equiv.refl (Fin 3))
          (fun i ↦ by fin_cases i <;> simp [hr0, hr1, hr2]) (fun _ ↦ rfl)
      have hsimA := hsim.trans hsimJ
      have hc : (μ 2)⁻¹ ≠ 0 := inv_ne_zero (hμ_ne 2)
      refine ⟨(μ 2)⁻¹ * μ 0, (μ 2)⁻¹ * μ 1, mul_ne_zero hc (hμ_ne 0), mul_ne_zero hc (hμ_ne 1),
        isPropSimilar_iff_isSimilar_smul.mpr ⟨(μ 2)⁻¹, hc, ?_⟩⟩
      have h1 : Matrix.IsSimilar ((μ 2)⁻¹ • A)
          ((μ 2)⁻¹ • Matrix.jordanNormalMatrix ![1, 1, 1] μ (by decide)) := by
        obtain ⟨P, hP⟩ := hsimA
        exact ⟨P, by rw [← hP]; simp [mul_assoc]⟩
      have h2 := h1.trans (isSimilar_smul_jordanNormalMatrix ![1, 1, 1] μ (by decide) hc)
      have h3 := h2.trans (isSimilar_fin_three_blocks_111 (fun i ↦ (μ 2)⁻¹ * μ i))
      simpa [mat43_1, inv_mul_cancel₀ (hμ_ne 2)] using h3
  · right; right; right
    have hQ1 : Q.card = 1 := by omega
    have hroots1 : f.charpoly.roots.card = 1 := by omega
    obtain ⟨q, rfl⟩ := Multiset.card_eq_one.mp hQ1
    obtain ⟨μ, hμ_eq⟩ := Multiset.card_eq_one.mp hroots1
    have hq_info := hQ_irr q (Multiset.mem_singleton_self q)
    have hfac : f.charpoly = (Polynomial.X - Polynomial.C μ) * q := by
      simpa [hμ_eq] using hQ_fac
    have hμ_ne : μ ≠ 0 := by
      intro h0
      subst h0
      have hev := congrArg (Polynomial.eval 0) hfac
      rw [Matrix.charpoly_mulVecLin A, ← Polynomial.coeff_zero_eq_eval_zero] at hev
      have hev0 : A.charpoly.coeff 0 = 0 := by simpa using hev
      have hdet0 : A.det = 0 := by
        rw [Matrix.det_eq_sign_charpoly_coeff, hev0, mul_zero]
      exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det A |>.mp hA) hdet0
    have hq_quad : q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
        Polynomial.C (q.coeff 0) := by
      ext k
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · have hc2 : q.coeff 2 = 1 := by
          simpa only [Polynomial.Monic.def, Polynomial.leadingCoeff, hq_info.2.2] using hq_info.1
        simp [hc2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_info.2.2]; omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Polynomial.natDegree_quadratic_add]; omega)]
    have hdisc : q.coeff 1 ^ 2 - 4 * q.coeff 0 < 0 :=
      Polynomial.irreducible_quadratic_iff_discriminant_neg.mp (hq_quad ▸ hq_info.2.1)
    obtain ⟨rad, hrad_pos, φ, hφ_mem, hb_eq, hc_eq⟩ := exists_polar_of_discriminant_neg hdisc
    have hrad_ne : rad ≠ 0 := hrad_pos.ne'
    have hrad_inv_ne : rad⁻¹ ≠ 0 := inv_ne_zero hrad_ne
    let g : Module.End ℝ (Fin 3 → ℝ) := rad⁻¹ • f
    let lam : ℝ := rad⁻¹ * μ
    have hlam_ne : lam ≠ 0 := mul_ne_zero hrad_inv_ne hμ_ne
    let q₁ : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C (2 * Real.cos φ) * Polynomial.X + 1
    have haeval_lin : ∀ x, (Polynomial.aeval g (Polynomial.X - Polynomial.C lam)) x =
        g x - lam • x := fun x ↦ by
      simp [Algebra.algebraMap_eq_smul_one]
    have haeval_q₁ : ∀ x, (Polynomial.aeval g q₁) x =
        g (g x) - (2 * Real.cos φ) • g x + x := fun x ↦ by
      have hq₁_eq : q₁ = Polynomial.X ^ 2 - (2 * Real.cos φ) • Polynomial.X + 1 := by
        simp [q₁, Polynomial.smul_eq_C_mul]
      rw [hq₁_eq, map_add, map_sub, map_pow, map_smul, map_one, Polynomial.aeval_X]
      simp [sq]
    have hg_ann : Polynomial.aeval g ((Polynomial.X - Polynomial.C lam) * q₁) = 0 := by
      have hch := f.aeval_self_charpoly
      rw [hfac, hq_quad, hb_eq, hc_eq] at hch
      have hf_eq : ∀ x, f x = rad • g x := fun x ↦ by
        simp [g, smul_smul, mul_inv_cancel₀ hrad_ne]
      have hμ_eq' : μ = rad * lam := by
        dsimp only [lam]; field_simp [hrad_ne]
      apply LinearMap.ext; intro v
      have hv0 := LinearMap.congr_fun hch v
      have hpoly_f :
          (Polynomial.aeval f ((Polynomial.X - Polynomial.C μ) *
            (Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
              Polynomial.C (rad ^ 2)))) v =
          (rad ^ 3) • ((Polynomial.aeval g ((Polynomial.X - Polynomial.C lam) * q₁)) v) := by
        have hl : (Polynomial.aeval f ((Polynomial.X - Polynomial.C μ) *
            (Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
              Polynomial.C (rad ^ 2)))) v =
            (Polynomial.aeval f (Polynomial.X - Polynomial.C μ))
              ((Polynomial.aeval f
                (Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
                  Polynomial.C (rad ^ 2))) v) := by
          rw [map_mul, mul_apply_eq_comp]
        have hr : (Polynomial.aeval g ((Polynomial.X - Polynomial.C lam) * q₁)) v =
            g (g (g v) - (2 * Real.cos φ) • g v + v) -
              lam • (g (g v) - (2 * Real.cos φ) • g v + v) := by
          rw [map_mul, mul_apply_eq_comp]
          change (Polynomial.aeval g (Polynomial.X - Polynomial.C lam))
            ((Polynomial.aeval g q₁) v) = _
          rw [haeval_q₁, haeval_lin]
        rw [hl, hr]
        have hqf : (Polynomial.aeval f
            (Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
              Polynomial.C (rad ^ 2))) v =
            (rad ^ 2) • (g (g v) - (2 * Real.cos φ) • g v + v) := by
          have hp_eq : Polynomial.X ^ 2 + Polynomial.C (-2 * rad * Real.cos φ) * Polynomial.X +
              Polynomial.C (rad ^ 2) =
              Polynomial.X ^ 2 - (2 * rad * Real.cos φ) • Polynomial.X +
                (rad ^ 2) • (1 : ℝ[X]) := by
            simp [Polynomial.smul_eq_C_mul, sub_eq_add_neg]
          rw [hp_eq, map_add, map_sub, map_pow, map_smul, map_smul, map_one, Polynomial.aeval_X]
          simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, sq, mul_apply_eq_comp, hf_eq, map_smul, smul_smul]
          module
        have hlinf : ∀ w, (Polynomial.aeval f (Polynomial.X - Polynomial.C μ)) w =
            rad • (g w - lam • w) := fun w ↦ by
          simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, LinearMap.smul_apply,
            one_apply_eq_self, hf_eq, hμ_eq', smul_sub, smul_smul]
        rw [hqf, LinearMap.map_smul, hlinf, smul_smul, ← pow_succ]
      rw [hpoly_f] at hv0
      exact (smul_eq_zero.mp hv0).resolve_left (pow_ne_zero 3 hrad_ne)
    have hcop : IsCoprime (Polynomial.X - Polynomial.C lam) q₁ := by
      refine (Irreducible.coprime_iff_not_dvd (Polynomial.irreducible_X_sub_C lam)).mpr ?_
      intro hdvd
      have h0 := Polynomial.dvd_iff_isRoot.mp hdvd
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ_mem
      have hval : q₁.eval lam = (lam - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
        simp only [q₁, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        linear_combination -(Real.cos_sq_add_sin_sq φ)
      rw [Polynomial.IsRoot.def, hval] at h0
      nlinarith [sq_nonneg (lam - Real.cos φ), sq_pos_of_pos hsin_pos]
    let W₁ := LinearMap.ker (Polynomial.aeval g (Polynomial.X - Polynomial.C lam))
    let W₂ := LinearMap.ker (Polynomial.aeval g q₁)
    have hcompl : IsCompl W₁ W₂ := g.isCompl_ker_aeval_of_isCoprime_of_aeval_mul_eq_zero hcop hg_ann
    have hdim_sum : Module.finrank ℝ W₁ + Module.finrank ℝ W₂ = 3 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun] at h1
      exact h1.symm
    have hW₁_pos : 0 < Module.finrank ℝ W₁ := by
      have hμ_eig : f.HasEigenvalue μ := by
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hfac]
        simp
      obtain ⟨v, hv_eig, hv_ne⟩ := hμ_eig.exists_hasEigenvector
      have hfv := Module.End.mem_eigenspace_iff.mp hv_eig
      have hvW₁ : v ∈ W₁ := by
        rw [LinearMap.mem_ker, haeval_lin]
        simp [g, lam, hfv, smul_smul]
      have : Nontrivial W₁ := ⟨⟨v, hvW₁⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
      exact Module.finrank_pos
    have hgW₂_inv : ∀ x ∈ W₂, g x ∈ W₂ := fun x hx ↦ by
      rw [LinearMap.mem_ker] at hx ⊢
      have hcomm := g.commute_aeval_left (Commute.refl g) q₁
      have happ := LinearMap.congr_fun hcomm.eq x
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at happ
      change (Polynomial.aeval g q₁) (g x) = g ((Polynomial.aeval g q₁) x) at happ
      rw [happ, hx, map_zero]
    have hW₂_ge2 : 2 ≤ Module.finrank ℝ W₂ := by
      have hW₂_pos : 0 < Module.finrank ℝ W₂ := by
        by_contra h0
        have hW₂_bot : W₂ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        have hW₁_top : W₁ = ⊤ := by
          have := hcompl.sup_eq_top
          rwa [hW₂_bot, sup_bot_eq] at this
        have hg_scalar : ∀ v : Fin 3 → ℝ, g v = lam • v := fun v ↦ by
          have hv : v ∈ W₁ := hW₁_top ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, haeval_lin, sub_eq_zero] at hv
          exact hv
        have hf_scalar : ∀ v : Fin 3 → ℝ, f v = μ • v := fun v ↦ by
          have hfg : f v = rad • g v := by simp [g, smul_smul, mul_inv_cancel₀ hrad_ne]
          rw [hfg, hg_scalar v]
          simp [lam, smul_smul, mul_inv_cancel_left₀ hrad_ne]
        have hf_cp : f.charpoly = (Polynomial.X - Polynomial.C μ) ^ 3 := by
          have hmat : A = Matrix.diagonal (fun _ : Fin 3 ↦ μ) := by
            ext i j
            have hj := congrFun (hf_scalar (Pi.single j 1)) i
            simpa [f, Matrix.mulVec_single_one, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
              using hj
          rw [Matrix.charpoly_mulVecLin A, hmat,
            Matrix.charpoly_of_isUpperTriangular _ (Matrix.blockTriangular_diagonal _)]
          simp [pow_three]
        have hdeg_q : q = (Polynomial.X - Polynomial.C μ) ^ 2 := by
          apply mul_left_cancel₀ (Polynomial.monic_X_sub_C μ).ne_zero
          rw [← hfac, hf_cp]
          ring
        exact not_irreducible_pow (by decide : 2 ≠ 1) (hdeg_q ▸ hq_info.2.1)
      by_contra hlt2
      have hdim1 : Module.finrank ℝ W₂ = 1 := by omega
      obtain ⟨w, hw_ne, hw_span⟩ := (finrank_eq_one_iff' (K := ℝ) (V := W₂)).mp hdim1
      obtain ⟨t, ht⟩ := hw_span ⟨g w.1, hgW₂_inv w.1 w.2⟩
      have hgw : g w.1 = t • w.1 := (congrArg Subtype.val ht).symm
      have hqw : (Polynomial.aeval g q₁) w.1 = (q₁.eval t) • w.1 := by
        have h2 : q₁.eval t = t ^ 2 - 2 * Real.cos φ * t + 1 := by simp [q₁]
        rw [haeval_q₁, h2, hgw, map_smul, hgw, smul_smul, sq]
        module
      have hw0 : (Polynomial.aeval g q₁) w.1 = 0 := LinearMap.mem_ker.mp w.2
      rw [hqw] at hw0
      have hroot : q₁.eval t = 0 :=
        (smul_eq_zero.mp hw0).resolve_right (fun h ↦ hw_ne (Subtype.ext h))
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ_mem
      have hval : q₁.eval t = (t - Real.cos φ) ^ 2 + Real.sin φ ^ 2 := by
        simp only [q₁, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        linear_combination -(Real.cos_sq_add_sin_sq φ)
      rw [hval] at hroot
      nlinarith [sq_nonneg (t - Real.cos φ), sq_pos_of_pos hsin_pos]
    have hdim_W₁ : Module.finrank ℝ W₁ = 1 := by omega
    have hdim_W₂ : Module.finrank ℝ W₂ = 2 := by omega
    let g₂ : Module.End ℝ W₂ := g.restrict hgW₂_inv
    have hg₂_quad : ((g₂ - Real.cos φ • (1 : Module.End ℝ W₂)) ^ 2 +
        (Real.sin φ ^ 2) • (1 : Module.End ℝ W₂)) = 0 := by
      apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
      have hqx : g (g x) - (2 * Real.cos φ) • g x + x = 0 := by
        have h0 := LinearMap.mem_ker.mp hx
        rwa [haeval_q₁] at h0
      have htrig := Real.cos_sq_add_sin_sq φ
      have hlhs :
          (((g₂ - Real.cos φ • (1 : Module.End ℝ W₂)) ^ 2 +
            (Real.sin φ ^ 2) • (1 : Module.End ℝ W₂)) ⟨x, hx⟩ : Fin 3 → ℝ) =
          (g (g x) - Real.cos φ • g x - (Real.cos φ • g x - Real.cos φ • Real.cos φ • x)) +
            (Real.sin φ ^ 2) • x := by
        simp [sq, g₂, smul_sub]
      rw [hlhs]
      have h2 : (g (g x) - Real.cos φ • g x - (Real.cos φ • g x - Real.cos φ • Real.cos φ • x)) +
          (Real.sin φ ^ 2) • x =
          g (g x) - (2 * Real.cos φ) • g x + (Real.cos φ ^ 2 + Real.sin φ ^ 2) • x := by
        rw [sq (Real.cos φ)]
        module
      rw [h2, htrig, one_smul]
      exact hqx
    obtain ⟨b₂, hb₂⟩ := exists_basis_plane_rotation hdim_W₂ g₂ hφ_mem hg₂_quad
    obtain ⟨w₁, hw₁_ne, -⟩ := (finrank_eq_one_iff' (K := ℝ) (V := W₁)).mp hdim_W₁
    have hgw₁ : g w₁.1 = lam • w₁.1 := by
      have hker := LinearMap.mem_ker.mp w₁.2
      rwa [haeval_lin, sub_eq_zero] at hker
    let v : Fin 3 → (Fin 3 → ℝ) := ![(b₂ 0).1, (b₂ 1).1, w₁.1]
    have hv_ind : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      rw [Fin.sum_univ_three] at ha
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at ha
      have hmem₂ : a 0 • (b₂ 0).1 + a 1 • (b₂ 1).1 ∈ W₂ :=
        W₂.add_mem (W₂.smul_mem _ (b₂ 0).2) (W₂.smul_mem _ (b₂ 1).2)
      have hmem₁ : a 2 • w₁.1 ∈ W₁ := W₁.smul_mem _ w₁.2
      have heq_neg : a 2 • w₁.1 = -(a 0 • (b₂ 0).1 + a 1 • (b₂ 1).1) :=
        eq_neg_of_add_eq_zero_right ha
      have hinf : a 2 • w₁.1 ∈ W₁ ⊓ W₂ := ⟨hmem₁, heq_neg ▸ W₂.neg_mem hmem₂⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hinf
      have hw₁0 : w₁.1 ≠ 0 := fun h ↦ hw₁_ne (Subtype.ext h)
      have ha2 : a 2 = 0 := (smul_eq_zero.mp hinf).resolve_right hw₁0
      rw [ha2, zero_smul, add_zero] at ha
      have hb₂_eq : a 0 • b₂ 0 + a 1 • b₂ 1 = 0 := Subtype.ext ha
      have hb₂_ind := Fintype.linearIndependent_iff.mp b₂.linearIndependent ![a 0, a 1]
        (by simpa [Fin.sum_univ_two] using hb₂_eq)
      intro i
      fin_cases i
      · exact hb₂_ind 0
      · exact hb₂_ind 1
      · exact ha2
    let b : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) :=
      basisOfLinearIndependentOfCardEqFinrank hv_ind
        (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hb_apply : ∀ i, b i = v i := fun i ↦ by simp [b]
    have hgv0 : g (b 0) = Real.cos φ • b 0 + Real.sin φ • b 1 := by
      have hm0 := LinearMap.toMatrix_mulVec_repr b₂ b₂ g₂ (b₂ 0)
      rw [hb₂, b₂.repr_self] at hm0
      have hsum_b₂ := b₂.sum_repr (g₂ (b₂ 0))
      rw [Fin.sum_univ_two] at hsum_b₂
      have hc0 : (b₂.repr (g₂ (b₂ 0))) 0 = Real.cos φ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hm0 0).symm
      have hc1 : (b₂.repr (g₂ (b₂ 0))) 1 = Real.sin φ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hm0 1).symm
      rw [hc0, hc1] at hsum_b₂
      have hval := congrArg Subtype.val hsum_b₂.symm
      simpa [hb_apply, v, g₂] using hval
    have hgv1 : g (b 1) = -Real.sin φ • b 0 + Real.cos φ • b 1 := by
      have hm1 := LinearMap.toMatrix_mulVec_repr b₂ b₂ g₂ (b₂ 1)
      rw [hb₂, b₂.repr_self] at hm1
      have hsum_b₂ := b₂.sum_repr (g₂ (b₂ 1))
      rw [Fin.sum_univ_two] at hsum_b₂
      have hc0 : (b₂.repr (g₂ (b₂ 1))) 0 = -Real.sin φ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hm1 0).symm
      have hc1 : (b₂.repr (g₂ (b₂ 1))) 1 = Real.cos φ := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using (congrFun hm1 1).symm
      rw [hc0, hc1] at hsum_b₂
      have hval := congrArg Subtype.val hsum_b₂.symm
      simpa [hb_apply, v, g₂] using hval
    have hgv2 : g (b 2) = lam • b 2 := by
      simpa [hb_apply, v] using hgw₁
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := b.equiv (Pi.basisFun ℝ (Fin 3)) (Equiv.refl _)
    have he_b : ∀ k, e (b k) = Pi.basisFun ℝ (Fin 3) k := fun k ↦ by
      simp [e]
    have he_symm : ∀ k, e.symm (Pi.basisFun ℝ (Fin 3) k) = b k := fun k ↦
      e.symm_apply_eq.mpr (he_b k).symm
    have he_conj : e.conj (rad⁻¹ • A).mulVecLin = (mat43_4 lam φ).mulVecLin := by
      have hmul : (rad⁻¹ • A).mulVecLin = g := by
        ext x i; simp [g, f]
      rw [hmul]
      have h0 : e.conj g (Pi.basisFun ℝ (Fin 3) 0) =
          (mat43_4 lam φ).mulVecLin (Pi.basisFun ℝ (Fin 3) 0) := by
        rw [LinearEquiv.conj_apply_apply, he_symm 0, hgv0, map_add, map_smul, map_smul, he_b, he_b]
        ext i; fin_cases i <;> simp [mat43_4, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.basisFun_apply]
      have h1 : e.conj g (Pi.basisFun ℝ (Fin 3) 1) =
          (mat43_4 lam φ).mulVecLin (Pi.basisFun ℝ (Fin 3) 1) := by
        rw [LinearEquiv.conj_apply_apply, he_symm 1, hgv1, map_add, map_smul, map_smul, he_b, he_b]
        ext i; fin_cases i <;> simp [mat43_4, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.basisFun_apply]
      have h2 : e.conj g (Pi.basisFun ℝ (Fin 3) 2) =
          (mat43_4 lam φ).mulVecLin (Pi.basisFun ℝ (Fin 3) 2) := by
        rw [LinearEquiv.conj_apply_apply, he_symm 2, hgv2, map_smul, he_b]
        ext i; fin_cases i <;> simp [mat43_4, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.basisFun_apply]
      apply (Pi.basisFun ℝ (Fin 3)).ext
      intro j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    refine ⟨lam, φ, hlam_ne, hφ_mem,
      isPropSimilar_iff_isSimilar_smul.mpr ⟨rad⁻¹, hrad_inv_ne,
        Matrix.IsSimilar.linearEquiv_conj.mpr ⟨e, he_conj⟩⟩⟩

end Papers.arxiv_1504_04431
