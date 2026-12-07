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

public import Papers.arxiv_1511_09129.TodaHierarchy

/-!
# Multispectral 2D Toda Wave Matrices, Lax Operators, and Baker Functions

This module formalizes time-dependent Gauss–Borel factorizations, biorthogonal polynomials,
dressed wave matrices, central wave factorizations (Proposition 4.3), Lax and Zakharov–Shabat
definitions (Definition 4.3), Baker and adjoint Baker polynomial representations (Theorem 4.1,
Eqs. `\eqref{eq:Baker1}`–`\eqref{eq:Baker2*}`), and Toda linear spectral predicates (Definition 4.7)
from Section 4 of Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for
multivariate orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`),
under standard Lean axioms.

## Main declarations

* `todaS₁`, `todaH`, `todaS₂`, `tildeS₂`, `tildeS₂Inv`, `todaPoly₁`, `todaPoly₂`, `todaEval₁`,
  `todaEval₂`, `gramMatVec_todaPoly`: time-dependent Gauss–Borel factors and biorthogonal
  polynomials (`main.tex`, lines 1967–1988).
* `waveMat₁`, `waveMat₂`, `waveMat₁Inv`, `waveMat₂Inv`, `waveMat₁_mul_gram`,
  `waveMat₁Inv_mul_waveMat₂`: dressed wave matrices and central wave factorizations (Proposition
  4.3, `\label{eq:central}`).
* `laxPow₁`, `laxPow₂`, `laxMat₁`, `laxMat₂`, `evalLax₁`, `evalLax₂`, `zsMat₁`, `zsMat₂`,
  `baker₁`, `baker₂`, `adjBaker₁`, `adjBaker₂`, `cauchyKernel`, `cauchySeries`,
  `baker₁_eq_exp_smul_todaEval₁`, `adjBaker₂_eq_exp_smul_todaEval₂`: Lax/Zakharov–Shabat matrices,
  Baker/adjoint-Baker functions, Cauchy kernel, and exponential polynomial formulas (Definition 4.3
  and Theorem 4.1(1)–(2)).
* `IsTodaLinearSpectral`, `IsTodaGeronimus`: Toda linear spectral and Geronimus matrix relations
  (Definition 4.7, `\label{eq:GhatG}`).

## Source correspondence

* `main.tex`, Subsections 4.2 and 4.5 (lines 1967–1997, 2045–2111,
  2358–2372).

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

private theorem gaussBorelS₂_eq {D : ℕ} (G : GradedBlockMat D ℂ) :
    gaussBorelS₂ G = gaussBorelS₁ G.transpose := rfl

private theorem matrix_tsum_apply' {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

private theorem matrix_mul_tsum_of_summable {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (f : ℕ → Matrix J K ℂ) (hf : ∀ j k, Summable fun m : ℕ ↦ f m j k) :
    A * ∑' m : ℕ, f m = ∑' m : ℕ, A * f m := by
  ext i k
  have hts : ∀ j, (∑' m : ℕ, f m) j k = ∑' m : ℕ, f m j k := fun j ↦
    matrix_tsum_apply' (Pi.summable.mpr fun j' ↦ Pi.summable.mpr fun k' ↦ hf j' k') j k
  have hts2 : (∑' m : ℕ, A * f m) i k = ∑' m : ℕ, (A * f m) i k :=
    matrix_tsum_apply' (Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun k' ↦ by
      simp_rw [Matrix.mul_apply]; exact summable_sum fun j _ ↦ (hf j k').mul_left _) i k
  rw [Matrix.mul_apply, hts2]; simp_rw [hts, ← tsum_mul_left, Matrix.mul_apply]
  exact (Summable.tsum_finsetSum fun j _ ↦ (hf j k).mul_left _).symm

/-! ### Time-dependent Gauss–Borel factors, biorthogonal polynomials, and wave matrices -/

/-- Time-dependent lower unitriangular Gauss–Borel factor `S₁(t)` of `G(t)` (Eq. (4.5)). -/
noncomputable def todaS₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := gaussBorelS₁ (todaGram G t₁ t₂)
theorem todaS₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaS₁ G t₁ t₂ = gaussBorelS₁ (todaGram G t₁ t₂) := rfl

/-- Time-dependent block diagonal Gauss–Borel factor `H(t)` of `G(t)` (Eq. (4.5)). -/
noncomputable def todaH {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := gaussBorelH (todaGram G t₁ t₂)
theorem todaH_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaH G t₁ t₂ = gaussBorelH (todaGram G t₁ t₂) := rfl

/-- Time-dependent lower unitriangular Gauss–Borel factor `S₂(t)` of `G(t)` (Eq. (4.5)). -/
noncomputable def todaS₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := gaussBorelS₂ (todaGram G t₁ t₂)
theorem todaS₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaS₂ G t₁ t₂ = gaussBorelS₂ (todaGram G t₁ t₂) := rfl

/-- Dressed right-factor matrix `S̃₂(t) = H(t) (S₂(t))^{-⊤}`. -/
noncomputable def tildeS₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := (todaH G t₁ t₂).mul (todaS₂ G t₁ t₂).unitriInv.transpose
theorem tildeS₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    tildeS₂ G t₁ t₂ = (todaH G t₁ t₂).mul (todaS₂ G t₁ t₂).unitriInv.transpose := rfl

/-- Inverse of `S̃₂(t)`, given explicitly by `(S₂(t))ᵀ (H(t))⁻¹`. -/
noncomputable def tildeS₂Inv {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := (todaS₂ G t₁ t₂).transpose.mul (todaH G t₁ t₂).blockDiagInv
theorem tildeS₂Inv_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    tildeS₂Inv G t₁ t₂ = (todaS₂ G t₁ t₂).transpose.mul (todaH G t₁ t₂).blockDiagInv := rfl

/-- `S₁(t)` is block lower unitriangular. -/
theorem isLowerUnitriangular_todaS₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    (todaS₁ G t₁ t₂).IsLowerUnitriangular := isLowerUnitriangular_gaussBorelS₁ _

/-- `S₂(t)` is block lower unitriangular. -/
theorem isLowerUnitriangular_todaS₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    (todaS₂ G t₁ t₂).IsLowerUnitriangular := isLowerUnitriangular_gaussBorelS₁ _

/-- `H(t)` is block diagonal. -/
theorem isBlockDiag_todaH {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    (todaH G t₁ t₂).IsBlockDiag := isBlockDiag_gaussBorelH _

/-- `S̃₂(t)` is block upper triangular. -/
theorem isUpperTriangular_tildeS₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    (tildeS₂ G t₁ t₂).IsUpperTriangular :=
  (isBlockDiag_todaH G t₁ t₂).isUpperTriangular.mul
    (GradedBlockMat.isUpperTriangular_transpose_iff.mpr
      (GradedBlockMat.isLowerUnitriangular_unitriInv _).1)

/-- `S̃₂(t)⁻¹` is block upper triangular. -/
theorem isUpperTriangular_tildeS₂Inv {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    (tildeS₂Inv G t₁ t₂).IsUpperTriangular :=
  (GradedBlockMat.isUpperTriangular_transpose_iff.mpr (isLowerUnitriangular_todaS₂ G t₁ t₂).1).mul
    (GradedBlockMat.isBlockDiag_blockDiagInv _).isUpperTriangular

/-- Diagonal block equality `S̃₂(t)_{[m],[m]} = H(t)_{[m]}`. -/
theorem tildeS₂_diag_eq {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (m : ℕ) :
    tildeS₂ G t₁ t₂ m m = todaH G t₁ t₂ m m := by
  rw [tildeS₂_def, GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_todaH G t₁ t₂),
    GradedBlockMat.transpose_apply, (GradedBlockMat.isLowerUnitriangular_unitriInv _).2 m,
    Matrix.transpose_one, Matrix.mul_one]

/-- Diagonal block equality `(S̃₂(t)⁻¹)_{[m],[m]} = H(t)_{[m]}⁻¹`. -/
theorem tildeS₂Inv_diag_eq {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (m : ℕ) :
    tildeS₂Inv G t₁ t₂ m m = (todaH G t₁ t₂ m m)⁻¹ := by
  rw [tildeS₂Inv_def,
    GradedBlockMat.mul_of_isBlockDiag_right _ (GradedBlockMat.isBlockDiag_blockDiagInv _),
    GradedBlockMat.transpose_apply, (isLowerUnitriangular_todaS₂ G t₁ t₂).2 m,
    Matrix.transpose_one, GradedBlockMat.blockDiagInv_apply_diag, Matrix.one_mul]

/-- Right-inverse identity `S̃₂(t) S̃₂(t)⁻¹ = 1` when `G(t)` is quasidefinite. -/
theorem tildeS₂_mul_tildeS₂Inv {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    (tildeS₂ G t₁ t₂).mul (tildeS₂Inv G t₁ t₂) = 1 := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hH := isBlockDiag_todaH G t₁ t₂
  have hS₂ := isLowerUnitriangular_todaS₂ G t₁ t₂
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₂ G t₁ t₂)).1
  have hS₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hS₂.1
  have hHi := (GradedBlockMat.isBlockDiag_blockDiagInv (todaH G t₁ t₂)).isUpperTriangular
  rw [tildeS₂_def, tildeS₂Inv_def,
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, (hS₂T.mul hHi).isColFinite⟩)),
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hS₂T.isColFinite, hHi.isColFinite⟩)),
    ← GradedBlockMat.transpose_mul, GradedBlockMat.mul_unitriInv hS₂,
    GradedBlockMat.transpose_one, GradedBlockMat.one_mul,
    GradedBlockMat.mul_blockDiagInv hH hf.regularH]

/-- Left-inverse identity `S̃₂(t)⁻¹ S̃₂(t) = 1` when `G(t)` is quasidefinite. -/
theorem tildeS₂Inv_mul_tildeS₂ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    (tildeS₂Inv G t₁ t₂).mul (tildeS₂ G t₁ t₂) = 1 := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hH := isBlockDiag_todaH G t₁ t₂
  have hS₂ := isLowerUnitriangular_todaS₂ G t₁ t₂
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₂ G t₁ t₂)).1
  have hHi := (GradedBlockMat.isBlockDiag_blockDiagInv (todaH G t₁ t₂)).isUpperTriangular
  rw [tildeS₂Inv_def, tildeS₂_def,
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hHi.isColFinite,
      (hH.isUpperTriangular.mul hU₂).isColFinite⟩)),
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inl
      ⟨hH.isUpperTriangular.isColFinite, hU₂.isColFinite⟩)),
    GradedBlockMat.blockDiagInv_mul hH hf.regularH, GradedBlockMat.one_mul,
    ← GradedBlockMat.transpose_mul, GradedBlockMat.unitriInv_mul hS₂, GradedBlockMat.transpose_one]

/-- First time-dependent biorthogonal polynomial vector `P₁(t, x) = S₁(t) χ(x)` (Eq. (4.6)). -/
noncomputable def todaPoly₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockVec D (MvPolynomial (Fin D) ℂ) := (todaS₁ G t₁ t₂).mulVec (monomialPolyVec D)
theorem todaPoly₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaPoly₁ G t₁ t₂ = (todaS₁ G t₁ t₂).mulVec (monomialPolyVec D) := rfl

/-- Second time-dependent biorthogonal polynomial vector `P₂(t, x) = S₂(t) χ(x)` (Eq. (4.6)). -/
noncomputable def todaPoly₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockVec D (MvPolynomial (Fin D) ℂ) := (todaS₂ G t₁ t₂).mulVec (monomialPolyVec D)
theorem todaPoly₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaPoly₂ G t₁ t₂ = (todaS₂ G t₁ t₂).mulVec (monomialPolyVec D) := rfl

/-- Evaluated `P₁(t, z)` at `z ∈ ℂ^D`. -/
noncomputable def todaEval₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (z : Fin D → ℂ) : GradedBlockVec D ℂ := evalPolyVec z (todaPoly₁ G t₁ t₂)
theorem todaEval₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (z : Fin D → ℂ) :
    todaEval₁ G t₁ t₂ z = evalPolyVec z (todaPoly₁ G t₁ t₂) := rfl

/-- Evaluated `P₂(t, z)` at `z ∈ ℂ^D`. -/
noncomputable def todaEval₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (z : Fin D → ℂ) : GradedBlockVec D ℂ := evalPolyVec z (todaPoly₂ G t₁ t₂)
theorem todaEval₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (z : Fin D → ℂ) :
    todaEval₂ G t₁ t₂ z = evalPolyVec z (todaPoly₂ G t₁ t₂) := rfl

/-- Biorthogonality `⟨P₁(t, x), P₂(t, x)ᵀ⟩_{G(t)} = H(t)` (`main.tex`, lines 1978–1981). -/
theorem gramMatVec_todaPoly {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    gramMatVec (todaGram G t₁ t₂) (todaPoly₁ G t₁ t₂) (todaPoly₂ G t₁ t₂) = todaH G t₁ t₂ := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  rw [todaPoly₁_def, todaPoly₂_def,
    gramMatVec_mulVec_left _ (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite,
    gramMatVec_mulVec_right _ (isLowerUnitriangular_todaS₂ G t₁ t₂).1.isRowFinite,
    gramMatVec_monomialPolyVec, ← GradedBlockMat.mul_assoc
      (Or.inr (Or.inr ⟨(isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite,
        (GradedBlockMat.isUpperTriangular_transpose_iff.mpr
          (isLowerUnitriangular_todaS₂ G t₁ t₂).1).isColFinite⟩))]
  exact hf.cleared_eq

/-- First dressed wave matrix `W₁(t) = S₁(t) W₁^{(0)}(t₁)` (Eq. (4.7)). -/
noncomputable def waveMat₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := (todaS₁ G t₁ t₂).mul (vacuumWave t₁)
theorem waveMat₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    waveMat₁ G t₁ t₂ = (todaS₁ G t₁ t₂).mul (vacuumWave t₁) := rfl

/-- Second dressed wave matrix `W₂(t) = S̃₂(t) (W₂^{(0)}(t₂))ᵀ` (Eq. (4.7)). -/
noncomputable def waveMat₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := (tildeS₂ G t₁ t₂).mul (vacuumWave t₂).transpose
theorem waveMat₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    waveMat₂ G t₁ t₂ = (tildeS₂ G t₁ t₂).mul (vacuumWave t₂).transpose := rfl

/-- Inverse `W₁(t)⁻¹ = W₁^{(0)}(-t₁) S₁(t)⁻¹` of the first wave matrix. -/
noncomputable def waveMat₁Inv {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := (vacuumWave (-t₁)).mul (todaS₁ G t₁ t₂).unitriInv
theorem waveMat₁Inv_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    waveMat₁Inv G t₁ t₂ = (vacuumWave (-t₁)).mul (todaS₁ G t₁ t₂).unitriInv := rfl

/-- Inverse `W₂(t)⁻¹ = W₂^{(0)}(-t₂)ᵀ S̃₂(t)⁻¹` of the second wave matrix. -/
noncomputable def waveMat₂Inv {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ := (vacuumWave (-t₂)).transpose.mul (tildeS₂Inv G t₁ t₂)
theorem waveMat₂Inv_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    waveMat₂Inv G t₁ t₂ = (vacuumWave (-t₂)).transpose.mul (tildeS₂Inv G t₁ t₂) := rfl

/-- Columnwise exponential bound on `(todaS₁ G t₁ t₂).unitriInv` for fixed right block `l`. -/
theorem unitriInv_todaS₁_col_expBounded {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (l : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k α β, ‖(todaS₁ G t₁ t₂).unitriInv k l α β‖ ≤ C * R ^ k := by
  let Gt := todaGram G t₁ t₂
  obtain ⟨Cg, R, hCg, hR, hbg⟩ := isExpBoundedMat_todaGram hG ht₁ ht₂
  have hR0 : 0 ≤ R := by linarith
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  let B := ((Gt.trunc l)⁻¹ * Gt.colBlock l l) *
    (quasiDetLast (Gt.trunc l) (Gt.colBlock l l) (Gt.rowBlock l l) (Gt l l))⁻¹
  let Hinv := (quasiDetLast (Gt.trunc l) (Gt.colBlock l l) (Gt.rowBlock l l) (Gt l l))⁻¹
  let C_B : ℝ := ∑ r : TruncIdx D l, ∑ β : GradeIdx D l, ‖B r β‖
  let C_H : ℝ := ∑ γ : GradeIdx D l, ∑ β : GradeIdx D l, ‖Hinv γ β‖
  let C : ℝ := Cg * R ^ l * C_H + ∑ r : TruncIdx D l, Cg * R ^ r.grade.1 * C_B
  refine ⟨C, R, by positivity, hR, fun k α β ↦ ?_⟩
  rw [todaS₁_def,
    show (gaussBorelS₁ Gt).unitriInv k l = _ from hf.unitriInv_block_eq_quasiDetLast_mul_inv]
  split_ifs with hlk
  · have hsub : ((todaGram G t₁ t₂ k l - (todaGram G t₁ t₂).rowBlock k l *
          ((todaGram G t₁ t₂).trunc l)⁻¹ * (todaGram G t₁ t₂).colBlock l l) * Hinv) =
        todaGram G t₁ t₂ k l * Hinv - (todaGram G t₁ t₂).rowBlock k l * B := by
      dsimp only [Gt, B, Hinv]
      exact (Matrix.sub_mul _ _ _).trans (by simp only [Matrix.mul_assoc])
    rw [quasiDetLast_eq_sub_mul, hsub, Matrix.sub_apply]
    have h1 : ‖(todaGram G t₁ t₂ k l * Hinv) α β‖ ≤ Cg * R ^ l * C_H * R ^ k := by
      rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
      calc ∑ γ : GradeIdx D l, ‖todaGram G t₁ t₂ k l α γ * Hinv γ β‖
          ≤ ∑ γ : GradeIdx D l, Cg * R ^ (k + l) * ∑ β' : GradeIdx D l, ‖Hinv γ β'‖ :=
            Finset.sum_le_sum fun γ _ ↦ by
              rw [norm_mul]; exact mul_le_mul (hbg k l α γ)
                (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ β))
                (norm_nonneg _) (by positivity)
        _ = _ := by rw [← Finset.mul_sum, pow_add]; dsimp [C_H]; ring
    have h2 : ‖((todaGram G t₁ t₂).rowBlock k l * B) α β‖ ≤
        (∑ r : TruncIdx D l, Cg * R ^ r.grade.1 * C_B) * R ^ k := by
      rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
      calc ∑ r : TruncIdx D l, ‖(todaGram G t₁ t₂).rowBlock k l α r * B r β‖
          ≤ ∑ r : TruncIdx D l, Cg * R ^ (k + r.grade.1) * C_B :=
            Finset.sum_le_sum fun r _ ↦ by
              rw [norm_mul, GradedBlockMat.rowBlock_apply]
              exact mul_le_mul (hbg k r.grade.1 α r.idx)
                ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ β)).trans
                  (Finset.single_le_sum (f := fun r' ↦ ∑ β', ‖B r' β'‖)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)))
                (norm_nonneg _) (by positivity)
        _ = _ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [pow_add]; ring
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [C]; ring))
  · simp only [Matrix.zero_apply, norm_zero]; positivity

/-- Rowwise exponential bound on `tildeS₂ G t₁ t₂` for fixed left block `k`. -/
theorem tildeS₂_row_expBounded {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (k : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ r α β, ‖tildeS₂ G t₁ t₂ k r α β‖ ≤ C * R ^ r := by
  have hqdT : IsQuasiDefiniteMat (todaGram G.transpose (-t₂) (-t₁)) := by
    rw [← todaGram_transpose hG ht₁ ht₂]
    intro m; rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]; exact hqd m
  obtain ⟨C₀, R, hC₀, hR, hb₀⟩ :=
    unitriInv_todaS₁_col_expBounded hG.transpose ht₂.neg ht₁.neg hqdT k
  have hR0 : 0 ≤ R := by linarith
  let CH : ℝ := ∑ α : GradeIdx D k, ∑ γ : GradeIdx D k, ‖todaH G t₁ t₂ k k α γ‖
  refine ⟨CH * C₀, R, by positivity, hR, fun r α β ↦ ?_⟩
  have hS₂_eq : todaS₂ G t₁ t₂ = todaS₁ G.transpose (-t₂) (-t₁) := by
    rw [todaS₂_def, gaussBorelS₂_eq, todaS₁_def, todaGram_transpose hG ht₁ ht₂]
  rw [tildeS₂_def, GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_todaH G t₁ t₂),
    GradedBlockMat.transpose_apply, Matrix.mul_apply, hS₂_eq]
  calc ‖∑ γ : GradeIdx D k, todaH G t₁ t₂ k k α γ *
        ((todaS₁ G.transpose (-t₂) (-t₁)).unitriInv r k)ᵀ γ β‖
      ≤ ∑ γ : GradeIdx D k, ‖todaH G t₁ t₂ k k α γ‖ * (C₀ * R ^ r) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
          rw [norm_mul, Matrix.transpose_apply]
          exact mul_le_mul_of_nonneg_left (hb₀ r β γ) (norm_nonneg _))
    _ = (∑ γ : GradeIdx D k, ‖todaH G t₁ t₂ k k α γ‖) * C₀ * R ^ r := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ CH * C₀ * R ^ r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun α' ↦ ∑ γ : GradeIdx D k, ‖todaH G t₁ t₂ k k α' γ‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α)) hC₀)
        (by positivity)

private theorem mul_assoc_of_isRowFinite_summable {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite)
    (hBC : ∀ r l, ∀ α β, Summable fun m : ℕ ↦ (B r m * C m l) α β) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  GradedBlockMat.ext fun k l ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [GradedBlockMat.mul_def, GradedBlockMat.mul_apply_eq_sum_of_row_vanish A (B.mul C) hN]
    simp_rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish A B hN, Matrix.sum_mul]
    have hsum : ∀ r ∈ Finset.range N, Summable fun m : ℕ ↦ A k r * B r m * C m l := fun r _ ↦
      Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ by
        simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact summable_sum fun γ _ ↦ (hBC r l γ β).mul_left (A k r α γ)
    rw [Summable.tsum_finsetSum hsum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [GradedBlockMat.mul_def, matrix_mul_tsum_of_summable (A k r) _ (hBC r l)]
    exact tsum_congr fun m ↦ Matrix.mul_assoc _ _ _

private theorem isExpBoundedMat_vacuumWave {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t) :
    IsExpBoundedMat (vacuumWave t) := by
  let C : ℝ := Real.exp (‖t 0‖ + ∑' γ : Fin D →₀ ℕ, ‖t γ‖ * (1 : ℝ) ^ γ.degree)
  refine ⟨C, 1, Real.exp_nonneg _, le_rfl, fun k l α β ↦ ?_⟩
  obtain ⟨hsum, hle⟩ :=
    vacuumWave_row_norm_summable t le_rfl (fun _ ↦ le_rfl) (ht 1 zero_le_one) k α
  have h1 : ‖vacuumWave t k l α β‖ ≤
      (∑ β' : GradeIdx D l, ‖vacuumWave t k l α β'‖) * (1 : ℝ) ^ l := by
    rw [one_pow, mul_one]
    exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ β)
  exact h1.trans ((hsum.le_tsum l fun m _ ↦ by positivity).trans (by simpa [C] using hle))

private theorem card_gradeIdx_le_two_pow (D m : ℕ) :
    Fintype.card (GradeIdx D m) ≤ (2 ^ D) ^ m := by
  let emb : GradeIdx D m ↪ (Fin D → Fin (m + 1)) :=
    ⟨fun α i ↦ ⟨α.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans α.sum_val.le)⟩,
     fun α β h ↦ GradeIdx.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))⟩
  calc Fintype.card (GradeIdx D m) ≤ Fintype.card (Fin D → Fin (m + 1)) :=
        Fintype.card_le_of_injective emb emb.injective
    _ = (m + 1) ^ D := by simp
    _ ≤ (2 ^ m) ^ D := Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) D
    _ = (2 ^ D) ^ m := by rw [← pow_mul, mul_comm, pow_mul]

private theorem lower_mul_expBounded {D : ℕ} {L M : GradedBlockMat D ℂ}
    (hL_lt : L.IsLowerTriangular) (hL : IsExpBoundedMat L) (hM : IsExpBoundedMat M) :
    IsExpBoundedMat (L.mul M) := by
  obtain ⟨CL, RL, hCL, hRL, hbL⟩ := hL
  obtain ⟨CM, RM, hCM, hRM, hbM⟩ := hM
  let R₀ := max RL RM
  have hR₀ : 1 ≤ R₀ := le_trans hRL (le_max_left RL RM)
  let R₂ := 2 * (2 : ℝ) ^ D * R₀ ^ 3
  have hR₂ : 1 ≤ R₂ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ R₀ ^ 3 := one_le_pow₀ hR₀
    dsimp [R₂]; nlinarith
  refine ⟨CL * CM, R₂, by positivity, hR₂, fun k l α β ↦ ?_⟩
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL_lt, Matrix.sum_apply]
  calc ‖∑ r ∈ Finset.range (k + 1), ∑ γ : GradeIdx D r, L k r α γ * M r l γ β‖
      ≤ ∑ r ∈ Finset.range (k + 1), (CL * CM * ((2 : ℝ) ^ D) ^ k) * (R₀ ^ 3) ^ (k + l) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ by
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 : (Fintype.card (GradeIdx D r) : ℝ) ≤ ((2 ^ D) ^ r : ℕ) :=
            Nat.cast_le.mpr (card_gradeIdx_le_two_pow D r)
          push_cast at h1
          have hp : R₀ ^ (k + r) * R₀ ^ (r + l) ≤ (R₀ ^ 3) ^ (k + l) := by
            rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ hR₀ (by omega)
          calc ‖∑ γ : GradeIdx D r, L k r α γ * M r l γ β‖
              ≤ ∑ _ : GradeIdx D r, (CL * CM) * (R₀ ^ (k + r) * R₀ ^ (r + l)) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                  rw [norm_mul]
                  exact (mul_le_mul ((hbL k r α γ).trans (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hCL)) ((hbM r l γ β).trans
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith)
                      (le_max_right _ _) _) hCM))
                    (norm_nonneg _) (by positivity)).trans_eq (by ring))
            _ ≤ ((2 : ℝ) ^ D) ^ k * ((CL * CM) * (R₀ ^ 3) ^ (k + l)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                exact mul_le_mul (h1.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hrk))
                  (mul_le_mul_of_nonneg_left hp (by positivity))
                  (by positivity) (by positivity)
            _ = _ := by ring)
    _ ≤ (CL * CM) * R₂ ^ (k + l) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
        have hp : (2 : ℝ) ^ k * ((2 : ℝ) ^ D) ^ k * (R₀ ^ 3) ^ (k + l) ≤ R₂ ^ (k + l) := by
          calc (2 : ℝ) ^ k * ((2 : ℝ) ^ D) ^ k * (R₀ ^ 3) ^ (k + l)
              ≤ (2 : ℝ) ^ (k + l) * ((2 : ℝ) ^ D) ^ (k + l) * (R₀ ^ 3) ^ (k + l) := by
                gcongr; exacts [by norm_num, Nat.le_add_right k l, one_le_pow₀ (by norm_num),
                  Nat.le_add_right k l]
            _ = R₂ ^ (k + l) := by dsimp [R₂]; rw [mul_pow, mul_pow]
        calc (((k + 1 : ℕ) : ℝ) * (CL * CM * ((2 : ℝ) ^ D) ^ k * (R₀ ^ 3) ^ (k + l)))
            = (CL * CM) * (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ D) ^ k * (R₀ ^ 3) ^ (k + l)) := by ring
          _ ≤ (CL * CM) * R₂ ^ (k + l) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hk1 (by positivity)) (by positivity)).trans hp)
              (by positivity)

private theorem vacuumWave_mul_lower_mul_expBounded {D : ℕ} {s : TimeSeq D} (hs : IsEntireTime s)
    {L M : GradedBlockMat D ℂ} (hL_lt : L.IsLowerTriangular)
    (hL : IsExpBoundedMat L) (hM : IsExpBoundedMat M) :
    ((vacuumWave s).mul L).mul M = (vacuumWave s).mul (L.mul M) := by
  obtain ⟨CL, RL, hCL, hRL, hbL⟩ := hL
  obtain ⟨CM, RM, hCM, hRM, hbM⟩ := hM
  let R₀ := max RL RM
  have hR₀ : 1 ≤ R₀ := le_trans hRL (le_max_left RL RM)
  let R₁ := 2 * (2 : ℝ) ^ D * R₀ ^ 3
  have hR₁ : 1 ≤ R₁ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ R₀ ^ 3 := one_le_pow₀ hR₀
    dsimp [R₁]; nlinarith
  have hSL := norm_vacuumWave_mul_le hCL hR₀ (fun a b c d ↦ (hbL a b c d).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hCL))
    (fun _ ↦ le_rfl) (hs R₀ (by linarith))
  have hentry : ∀ (k l : ℕ) (a : GradeIdx D k) (b : GradeIdx D l),
      (Summable fun m : ℕ ↦ (((vacuumWave s).mul L) k m * M m l) a b) ∧
      (Summable fun r : ℕ ↦ (vacuumWave s k r * (L.mul M) r l) a b) ∧
      (∑' m : ℕ, (((vacuumWave s).mul L) k m * M m l) a b) =
        ∑' r : ℕ, (vacuumWave s k r * (L.mul M) r l) a b := fun k l a b ↦ by
    obtain ⟨hs_sum, _⟩ :=
      vacuumWave_row_norm_summable s hR₁ (fun _ ↦ le_rfl) (hs R₁ (by linarith)) k a
    let f : ℕ → ℕ → ℂ := fun r m ↦ ∑ γ : GradeIdx D r, ∑ δ : GradeIdx D m,
      vacuumWave s k r a γ * L r m γ δ * M m l δ b
    let g : ℕ → ℕ → ℝ := fun r m ↦ if m ≤ r then CL * CM * R₀ ^ l * ((2 : ℝ) ^ D) ^ r *
      ((∑ γ : GradeIdx D r, ‖vacuumWave s k r a γ‖) * (R₀ ^ 3) ^ r) else 0
    have hfg : ∀ r m, ‖f r m‖ ≤ g r m := fun r m ↦ by
      dsimp [f, g]; split_ifs with hmr
      · have h1 : (Fintype.card (GradeIdx D m) : ℝ) ≤ ((2 ^ D) ^ m : ℕ) :=
          Nat.cast_le.mpr (card_gradeIdx_le_two_pow D m)
        push_cast at h1
        have hp : R₀ ^ (r + m) * R₀ ^ (m + l) ≤ R₀ ^ l * (R₀ ^ 3) ^ r := by
          have : r + m + (m + l) ≤ l + 3 * r := by omega
          rw [← pow_add, ← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hR₀ this
        calc ‖∑ γ : GradeIdx D r, ∑ δ : GradeIdx D m, vacuumWave s k r a γ * L r m γ δ * M m l δ b‖
            ≤ ∑ γ : GradeIdx D r, ∑ _ : GradeIdx D m,
                ‖vacuumWave s k r a γ‖ * (CL * CM * R₀ ^ l * (R₀ ^ 3) ^ r) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun δ _ ↦ by
                  rw [norm_mul, norm_mul]
                  have hLM : ‖L r m γ δ‖ * ‖M m l δ b‖ ≤ CL * CM * (R₀ ^ (r + m) * R₀ ^ (m + l)) :=
                    (mul_le_mul ((hbL r m γ δ).trans (mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hCL))
                      ((hbM m l δ b).trans (mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hCM))
                      (norm_nonneg _) (by positivity)).trans_eq (by ring)
                  calc ‖vacuumWave s k r a γ‖ * ‖L r m γ δ‖ * ‖M m l δ b‖
                      = ‖vacuumWave s k r a γ‖ * (‖L r m γ δ‖ * ‖M m l δ b‖) := mul_assoc _ _ _
                    _ ≤ ‖vacuumWave s k r a γ‖ * (CL * CM * (R₀ ^ l * (R₀ ^ 3) ^ r)) :=
                        mul_le_mul_of_nonneg_left
                          (hLM.trans (mul_le_mul_of_nonneg_left hp (by positivity))) (norm_nonneg _)
                    _ = ‖vacuumWave s k r a γ‖ * (CL * CM * R₀ ^ l * (R₀ ^ 3) ^ r) := by ring))
          _ ≤ CL * CM * R₀ ^ l * ((2 : ℝ) ^ D) ^ r *
                ((∑ γ : GradeIdx D r, ‖vacuumWave s k r a γ‖) * (R₀ ^ 3) ^ r) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
                ← Finset.sum_mul]
              exact (mul_le_mul_of_nonneg_right
                (h1.trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hmr))
                (by positivity)).trans_eq (by ring)
      · rw [hL_lt r m (Nat.lt_of_not_ge hmr)]; simp
    have hg_row : ∀ r, Summable (g r) := fun r ↦
      summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun m hm ↦ by
        dsimp [g]; exact ite_eq_right fun h ↦ hm (Finset.mem_range.mpr (by omega))
    have hg_outer : Summable fun r ↦ ∑' m, g r m := by
      refine Summable.of_nonneg_of_le
        (fun r ↦ tsum_nonneg fun m ↦ by dsimp [g]; split_ifs <;> positivity)
        (fun r ↦ ?_) (hs_sum.mul_left (CL * CM * R₀ ^ l))
      rw [tsum_eq_sum (s := Finset.range (r + 1)) fun m hm ↦ by
        dsimp [g]; exact ite_eq_right fun h ↦ hm (Finset.mem_range.mpr (by omega))]
      calc (∑ m ∈ Finset.range (r + 1), g r m)
          = ((r + 1 : ℕ) : ℝ) * (CL * CM * R₀ ^ l * ((2 : ℝ) ^ D) ^ r *
              ((∑ γ : GradeIdx D r, ‖vacuumWave s k r a γ‖) * (R₀ ^ 3) ^ r)) := by
            have heq : ∀ m ∈ Finset.range (r + 1), g r m = CL * CM * R₀ ^ l * ((2 : ℝ) ^ D) ^ r *
                ((∑ γ : GradeIdx D r, ‖vacuumWave s k r a γ‖) * (R₀ ^ 3) ^ r) := fun m hm ↦ by
              dsimp [g]; exact ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
            rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ r * (CL * CM * R₀ ^ l * ((2 : ℝ) ^ D) ^ r *
              ((∑ γ : GradeIdx D r, ‖vacuumWave s k r a γ‖) * (R₀ ^ 3) ^ r)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self) (by positivity)
        _ = CL * CM * R₀ ^ l * ((∑ γ : GradeIdx D r, ‖vacuumWave s k r a γ‖) * R₁ ^ r) := by
            dsimp [R₁]; rw [mul_pow, mul_pow]; ring
    obtain ⟨_, hcol_sum_f, hcomm⟩ := tsum_comm_of_norm_le
      (fun r m ↦ by dsimp [g]; split_ifs <;> positivity) hfg hg_row hg_outer
    have hL_eq : ∀ m : ℕ, (((vacuumWave s).mul L) k m * M m l) a b = ∑' r, f r m := fun m ↦ by
      rw [Matrix.mul_apply]
      have h1 : ∀ δ : GradeIdx D m, ((vacuumWave s).mul L) k m a δ * M m l δ b =
          ∑' r : ℕ, ∑ γ : GradeIdx D r, vacuumWave s k r a γ * L r m γ δ * M m l δ b := fun δ ↦ by
        rw [((hSL k m).2 a δ).1, ← tsum_mul_right]
        exact tsum_congr fun r ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum fun δ _ ↦
        ((Pi.summable.mp (Pi.summable.mp (hSL k m).1 a) δ).mul_right (M m l δ b)).congr
          fun r ↦ by rw [Matrix.mul_apply, Finset.sum_mul]]
      exact tsum_congr fun _ ↦ Finset.sum_comm
    have hR_eq : ∀ r : ℕ, (vacuumWave s k r * (L.mul M) r l) a b = ∑' m, f r m := fun r ↦ by
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL_lt, Matrix.mul_apply,
        tsum_eq_sum (s := Finset.range (r + 1)) fun m hm ↦ by
          dsimp [f]; rw [hL_lt r m (Nat.lt_of_not_ge (by simpa using hm))]; simp]
      exact (Finset.sum_congr rfl fun γ _ ↦ by
        rw [Matrix.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun δ _ ↦ by ring).trans Finset.sum_comm
    refine ⟨hcol_sum_f.congr fun m ↦ (hL_eq m).symm,
      Summable.of_norm_bounded hg_outer fun r ↦ by
        have hf_norm : Summable fun m ↦ ‖f r m‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfg r) (hg_row r)
        rw [hR_eq r]
        exact (norm_tsum_le_tsum_norm hf_norm).trans (hf_norm.tsum_le_tsum (hfg r) (hg_row r)), ?_⟩
    simp_rw [hL_eq, hR_eq]; exact hcomm
  refine GradedBlockMat.ext_entry fun k l a b ↦ ?_
  rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def,
    matrix_tsum_apply' (Pi.summable.mpr fun a' ↦ Pi.summable.mpr fun b' ↦ (hentry k l a' b').1),
    matrix_tsum_apply' (Pi.summable.mpr fun a' ↦ Pi.summable.mpr fun b' ↦ (hentry k l a' b').2.1)]
  exact (hentry k l a b).2.2

private theorem wave_mul_inv_helper {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : A.IsLowerTriangular) {s : TimeSeq D} (hs : IsEntireTime s)
    (hB_col : ∀ l, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k α β, ‖B k l α β‖ ≤ C * R ^ k)
    (hAB : A.mul B = 1) : ((A.mul (vacuumWave s)).mul ((vacuumWave (-s)).mul B)) = 1 := by
  refine GradedBlockMat.ext fun k l ↦ ?_
  obtain ⟨C, R, hC, hR, hb⟩ := hB_col l
  have hR0 : 0 ≤ R := by linarith
  let Col : GradedBlockMat D ℂ := fun m r ↦ if h : r = l then h ▸ B m l else 0
  have hCol_eq : ∀ p : ℕ, Col p l = B p l := fun _ ↦ dite_eq_left rfl
  have hCol_b : ∀ m q α β, ‖Col m q α β‖ ≤ C * R ^ (m + q) := fun m q α β ↦ by
    dsimp [Col]; split_ifs with hql
    · subst hql; exact (hb m α β).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right m q)) hC)
    · simp only [Matrix.zero_apply, norm_zero]; positivity
  have hW_Col : (vacuumWave s).mul ((vacuumWave (-s)).mul Col) = Col := by
    rw [vacuumWave_mul_assoc_expBounded ⟨C, R, hC, hR, hCol_b⟩ hs hs.neg, add_neg_cancel,
      vacuumWave_zero, GradedBlockMat.one_mul]
  have hcol_inv : ∀ m, ((vacuumWave (-s)).mul B) m l = ((vacuumWave (-s)).mul Col) m l := fun m ↦ by
    rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def]
    exact tsum_congr fun p ↦ by rw [hCol_eq]
  obtain ⟨C', hC', hb'⟩ := vacuumWave_mul_expBounded hC hR hCol_b hs.neg
  have hsum_Col : ∀ (r : ℕ) (α : GradeIdx D r) (β : GradeIdx D l),
      Summable fun m : ℕ ↦ (vacuumWave s r m * (vacuumWave (-s)).mul B m l) α β := fun r α β ↦
    (Pi.summable.mp (Pi.summable.mp
      (norm_vacuumWave_mul_le hC' hR hb' (fun _ ↦ le_rfl) (hs R hR0) r l).1 α) β).congr
      fun m ↦ by rw [hcol_inv m]
  have hL : ((A.mul (vacuumWave s)).mul ((vacuumWave (-s)).mul B)) k l =
      (A.mul ((vacuumWave s).mul ((vacuumWave (-s)).mul Col))) k l := by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hA, GradedBlockMat.mul_def]
    simp_rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hA]
    have hsum_m : ∀ r ∈ Finset.range (k + 1), Summable fun m : ℕ ↦
        (A k r * vacuumWave s r m) * ((vacuumWave (-s)).mul B m l) := fun r _ ↦
      Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ by
        simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact summable_sum fun γ _ ↦ (hsum_Col r γ β).mul_left (A k r α γ)
    rw [tsum_congr fun m ↦ Matrix.sum_mul _ _ _, Summable.tsum_finsetSum hsum_m]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [GradedBlockMat.mul_def, matrix_mul_tsum_of_summable _ _ fun α β ↦
      Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC' hR hb' (fun _ ↦ le_rfl)
        (hs R hR0) r l).1 α) β]
    exact tsum_congr fun m ↦ by rw [← hcol_inv m, Matrix.mul_assoc]
  have hAC : (A.mul Col) k l = (A.mul B) k l := by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hA,
      GradedBlockMat.mul_apply_of_isLowerTriangular_left hA]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hCol_eq]
  rw [hL, hW_Col, hAC, hAB]

/-- Right-inverse identity `W₁(t) W₁(t)⁻¹ = 1` (Eq. (4.7) / Proposition 4.3). -/
theorem waveMat₁_mul_waveMat₁Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    (waveMat₁ G t₁ t₂).mul (waveMat₁Inv G t₁ t₂) = 1 :=
  wave_mul_inv_helper (isLowerUnitriangular_todaS₁ G t₁ t₂).1 ht₁
    (unitriInv_todaS₁_col_expBounded hG ht₁ ht₂ hqd)
    (GradedBlockMat.mul_unitriInv (isLowerUnitriangular_todaS₁ G t₁ t₂))

/-- Left-inverse identity `W₁(t)⁻¹ W₁(t) = 1` (Eq. (4.7) / Proposition 4.3). -/
theorem waveMat₁Inv_mul_waveMat₁ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (hS₁_exp : IsExpBoundedMat (todaS₁ G t₁ t₂))
    (hS₁i_exp : IsExpBoundedMat (todaS₁ G t₁ t₂).unitriInv) :
    (waveMat₁Inv G t₁ t₂).mul (waveMat₁ G t₁ t₂) = 1 := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  rw [waveMat₁Inv_def, waveMat₁_def,
    vacuumWave_mul_lower_mul_expBounded ht₁.neg hS₁i.1 hS₁i_exp
      (lower_mul_expBounded hS₁.1 hS₁_exp (isExpBoundedMat_vacuumWave ht₁)),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
    GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.one_mul, vacuumWave_neg_mul]

/-- Right-inverse identity `W₂(t) W₂(t)⁻¹ = 1` (Eq. (4.7) / Proposition 4.3). -/
theorem waveMat₂_mul_waveMat₂Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    (waveMat₂ G t₁ t₂).mul (waveMat₂Inv G t₁ t₂) = 1 := by
  have htr : ((waveMat₂ G t₁ t₂).mul (waveMat₂Inv G t₁ t₂)).transpose = 1 := by
    rw [waveMat₂_def, waveMat₂Inv_def]
    simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
    conv in vacuumWave t₂ => rw [← neg_neg t₂]
    refine wave_mul_inv_helper
      (GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_tildeS₂Inv G t₁ t₂))
      ht₂.neg (fun l ↦ ?_) ?_
    · obtain ⟨C, R, hC, hR, hb⟩ := tildeS₂_row_expBounded hG ht₁ ht₂ hqd l
      exact ⟨C, R, hC, hR, fun k α β ↦ hb k β α⟩
    · rw [← GradedBlockMat.transpose_mul, tildeS₂_mul_tildeS₂Inv hqd, GradedBlockMat.transpose_one]
  rw [← GradedBlockMat.transpose_transpose ((waveMat₂ G t₁ t₂).mul (waveMat₂Inv G t₁ t₂)),
    htr, GradedBlockMat.transpose_one]

/-- Left-inverse identity `W₂(t)⁻¹ W₂(t) = 1` (Eq. (4.7) / Proposition 4.3). -/
theorem waveMat₂Inv_mul_waveMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (ht₂ : IsEntireTime t₂) (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hS₂_exp : IsExpBoundedMat (tildeS₂ G t₁ t₂))
    (hS₂i_exp : IsExpBoundedMat (tildeS₂Inv G t₁ t₂)) :
    (waveMat₂Inv G t₁ t₂).mul (waveMat₂ G t₁ t₂) = 1 := by
  have htr : ((waveMat₂Inv G t₁ t₂).mul (waveMat₂ G t₁ t₂)).transpose = 1 := by
    have hL := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂ G t₁ t₂)
    have hLi := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv G t₁ t₂)
    rw [waveMat₂_def, waveMat₂Inv_def]
    simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
    rw [vacuumWave_mul_lower_mul_expBounded ht₂ hL hS₂_exp.transpose
      (lower_mul_expBounded hLi hS₂i_exp.transpose (isExpBoundedMat_vacuumWave ht₂.neg)),
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hL.isRowFinite, hLi.isRowFinite⟩),
      ← GradedBlockMat.transpose_mul, tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.transpose_one,
      GradedBlockMat.one_mul, ← vacuumWave_neg_mul (-t₂), neg_neg]
  rw [← GradedBlockMat.transpose_transpose ((waveMat₂Inv G t₁ t₂).mul (waveMat₂ G t₁ t₂)),
    htr, GradedBlockMat.transpose_one]

/-- Cleared central wave relation `W₁(t) G = W₂(t)` (Proposition 4.3, Eq. (4.8)). -/
theorem waveMat₁_mul_gram {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) :
    (waveMat₁ G t₁ t₂).mul G = waveMat₂ G t₁ t₂ := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hS₁ := (isLowerUnitriangular_todaS₁ G t₁ t₂).1
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht₁
  obtain ⟨Cg, Rg, hCg, hRg, hbg⟩ := (isExpBoundedMat_todaGram hG ht₁ ht₂).transpose
  have hRg0 : 0 ≤ Rg := by linarith
  have hcancel : (todaGram G t₁ t₂).mul (vacuumWave t₂).transpose = (vacuumWave t₁).mul G := by
    have htr : ((todaGram G t₁ t₂).mul (vacuumWave t₂).transpose).transpose =
        ((vacuumWave t₁).mul G).transpose := by
      rw [todaGram_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
        GradedBlockMat.transpose_transpose, GradedBlockMat.transpose_transpose,
        vacuumWave_mul_assoc_expBounded (IsExpBoundedMat.transpose ⟨C₁, R, hC₁, hR, hb₁⟩)
          ht₂ ht₂.neg, add_neg_cancel, vacuumWave_zero, GradedBlockMat.one_mul]
    rw [← GradedBlockMat.transpose_transpose ((todaGram G t₁ t₂).mul (vacuumWave t₂).transpose),
      htr, GradedBlockMat.transpose_transpose]
  have hsum_Gt : ∀ r l α β,
      Summable fun m : ℕ ↦ (todaGram G t₁ t₂ r m * (vacuumWave t₂).transpose m l) α β :=
    fun r l α β ↦
      (Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hCg hRg hbg (fun _ ↦ le_rfl)
        (ht₂ Rg hRg0) l r).1 β) α).congr fun m ↦ by
          have h := congrFun (congrFun (Matrix.transpose_mul (todaGram G t₁ t₂ r m)
            ((vacuumWave t₂).transpose m l)) β) α
          simpa [GradedBlockMat.transpose_apply] using h.symm
  rw [waveMat₂_def, tildeS₂_def, todaH_def, todaS₂_def, ← hf.left_mul_eq, ← todaS₁_def,
    mul_assoc_of_isRowFinite_summable hS₁.isRowFinite hsum_Gt, hcancel, waveMat₁_def,
    mul_assoc_of_isRowFinite_summable hS₁.isRowFinite fun r l α β ↦
      Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
        (ht₁ R hR0) r l).1 α) β]

/-- Central wave factorization `(W₁(t))⁻¹ W₂(t) = G` (Proposition 4.3, Eq. (4.8)). -/
theorem waveMat₁Inv_mul_waveMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hS₁_exp : IsExpBoundedMat (todaS₁ G t₁ t₂))
    (hS₁i_exp : IsExpBoundedMat (todaS₁ G t₁ t₂).unitriInv) :
    (waveMat₁Inv G t₁ t₂).mul (waveMat₂ G t₁ t₂) = G := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht₁
  rw [← waveMat₁_mul_gram hG ht₁ ht₂ hqd, waveMat₁_def, waveMat₁Inv_def,
    mul_assoc_of_isRowFinite_summable hS₁.1.isRowFinite (fun r l α β ↦
      Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
        (ht₁ R hR0) r l).1 α) β),
    vacuumWave_mul_lower_mul_expBounded ht₁.neg hS₁i.1 hS₁i_exp
      (lower_mul_expBounded hS₁.1 hS₁_exp ⟨C₁, R, hC₁, hR, hb₁⟩),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
    GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.one_mul,
    vacuumWave_mul_assoc_expBounded hG ht₁.neg ht₁, neg_add_cancel, vacuumWave_zero,
    GradedBlockMat.one_mul]

/-! ### Lax/Zakharov–Shabat matrices, Baker functions, Cauchy kernel, and Toda spectral relations -/

/-- Multi-index first Lax power `(L₁)^α = S₁(t) Λ^α S₁(t)⁻¹` (Definition 4.3). -/
noncomputable def laxPow₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : GradedBlockMat D ℂ :=
  ((todaS₁ G t₁ t₂).mul (spectralPow D α)).mul (todaS₁ G t₁ t₂).unitriInv
theorem laxPow₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) :
    laxPow₁ G t₁ t₂ α =
      ((todaS₁ G t₁ t₂).mul (spectralPow D α)).mul (todaS₁ G t₁ t₂).unitriInv := rfl

/-- Multi-index second Lax power `(L₂)^α = S̃₂(t) (Λ^α)ᵀ S̃₂(t)⁻¹` (Definition 4.3). -/
noncomputable def laxPow₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : GradedBlockMat D ℂ :=
  ((tildeS₂ G t₁ t₂).mul (spectralPow D α).transpose).mul (tildeS₂Inv G t₁ t₂)
theorem laxPow₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) :
    laxPow₂ G t₁ t₂ α =
      ((tildeS₂ G t₁ t₂).mul (spectralPow D α).transpose).mul (tildeS₂Inv G t₁ t₂) := rfl

/-- Coordinate first Lax matrix `L_{1,a}(t) = S₁(t) Λ_a S₁(t)⁻¹` (Definition 4.3). -/
noncomputable def laxMat₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a : Fin D) :
    GradedBlockMat D ℂ := laxPow₁ G t₁ t₂ (Finsupp.single a 1)
theorem laxMat₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a : Fin D) :
    laxMat₁ G t₁ t₂ a =
      ((todaS₁ G t₁ t₂).mul (spectralMat D a)).mul (todaS₁ G t₁ t₂).unitriInv := rfl

/-- Coordinate second Lax matrix `L_{2,a}(t) = S̃₂(t) Λ_aᵀ S̃₂(t)⁻¹` (Definition 4.3). -/
noncomputable def laxMat₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a : Fin D) :
    GradedBlockMat D ℂ := laxPow₂ G t₁ t₂ (Finsupp.single a 1)
theorem laxMat₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a : Fin D) :
    laxMat₂ G t₁ t₂ a =
      ((tildeS₂ G t₁ t₂).mul (spectralMat D a).transpose).mul (tildeS₂Inv G t₁ t₂) := rfl

/-- Polynomial functional calculus `Q(L₁) = S₁(t) Q(Λ) S₁(t)⁻¹` (Subsection 4.4). -/
noncomputable def evalLax₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q : MvPolynomial (Fin D) ℂ) : GradedBlockMat D ℂ :=
  ((todaS₁ G t₁ t₂).mul (evalSpectral Q)).mul (todaS₁ G t₁ t₂).unitriInv
theorem evalLax₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q : MvPolynomial (Fin D) ℂ) :
    evalLax₁ G t₁ t₂ Q =
      ((todaS₁ G t₁ t₂).mul (evalSpectral Q)).mul (todaS₁ G t₁ t₂).unitriInv := rfl

/-- Polynomial functional calculus `Q(L₂) = S̃₂(t) Q(Λ)ᵀ S̃₂(t)⁻¹` (Subsection 4.4). -/
noncomputable def evalLax₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q : MvPolynomial (Fin D) ℂ) : GradedBlockMat D ℂ :=
  ((tildeS₂ G t₁ t₂).mul (evalSpectral Q).transpose).mul (tildeS₂Inv G t₁ t₂)
theorem evalLax₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q : MvPolynomial (Fin D) ℂ) :
    evalLax₂ G t₁ t₂ Q =
      ((tildeS₂ G t₁ t₂).mul (evalSpectral Q).transpose).mul (tildeS₂Inv G t₁ t₂) := rfl

/-- First Zakharov–Shabat matrix `B_{1,α}(t) = ((L₁)^α)_+` (Definition 4.3). -/
noncomputable def zsMat₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : GradedBlockMat D ℂ := (laxPow₁ G t₁ t₂ α).upperPart
theorem zsMat₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) :
    zsMat₁ G t₁ t₂ α = (laxPow₁ G t₁ t₂ α).upperPart := rfl

/-- Second Zakharov–Shabat matrix `B_{2,α}(t) = ((L₂)^α)_-` (Definition 4.3). -/
noncomputable def zsMat₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : GradedBlockMat D ℂ := (laxPow₂ G t₁ t₂ α).strictLowerPart
theorem zsMat₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) :
    zsMat₂ G t₁ t₂ α = (laxPow₂ G t₁ t₂ α).strictLowerPart := rfl

/-- `B_{1,α}(t)` is block `(α.degree, 0)`-banded (hence both row-finite and column-finite). -/
theorem isBanded_zsMat₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : (zsMat₁ G t₁ t₂ α).IsBanded α.degree 0 := by
  refine ⟨fun k l hkl ↦ ?_, fun k l hlk ↦
    GradedBlockMat.isUpperTriangular_upperPart _ k l hlk⟩
  rw [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_left (by omega), laxPow₁_def]
  have hSL : ∀ m, k + α.degree < m → ((todaS₁ G t₁ t₂).mul (spectralPow D α)) k m = 0 :=
    fun m hm ↦ by
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left
        (isLowerUnitriangular_todaS₁ G t₁ t₂).1]
      exact Finset.sum_eq_zero fun r hr ↦ by
        rw [(isBanded_spectralPow D α).1 r m
          (by have := Finset.mem_range.mp hr; omega), Matrix.mul_zero]
  rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + α.degree + 1)
    (fun m hm ↦ hSL m (by omega))]
  exact Finset.sum_eq_zero fun m hm ↦ by
    rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 m l
      (by have := Finset.mem_range.mp hm; omega), Matrix.mul_zero]

/-- `B_{2,α}(t)` is block `(0, α.degree)`-banded (hence both row-finite and column-finite). -/
theorem isBanded_zsMat₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (α : Fin D →₀ ℕ) : (zsMat₂ G t₁ t₂ α).IsBanded 0 α.degree := by
  refine ⟨fun k l hkl ↦
    (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart _).isLowerTriangular k l (by omega),
    fun k l hlk ↦ ?_⟩
  rw [zsMat₂_def, GradedBlockMat.strictLowerPart_apply, ite_eq_left (by omega), laxPow₂_def]
  have hSU : ∀ m, m < k - α.degree → ((tildeS₂ G t₁ t₂).mul (spectralPow D α).transpose) k m = 0 :=
    fun m hm ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := m + α.degree + 1)
        (fun r hr ↦ (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).2 r m
          (by omega))]
      exact Finset.sum_eq_zero fun r hr ↦ by
        rw [isUpperTriangular_tildeS₂ G t₁ t₂ k r
          (by have := Finset.mem_range.mp hr; omega), Matrix.zero_mul]
  rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_tildeS₂Inv G t₁ t₂)]
  exact Finset.sum_eq_zero fun m hm ↦ by
    rw [hSU m (by have := Finset.mem_range.mp hm; omega), Matrix.zero_mul]

/-- First Baker function `Ψ₁(t, z) = W₁(t) χ(z)` (Definition 4.3). -/
noncomputable def baker₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (z : Fin D → ℂ) : GradedBlockVec D ℂ := (waveMat₁ G t₁ t₂).tsumVec (monomialEvalVec z)
theorem baker₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (z : Fin D → ℂ) :
    baker₁ G t₁ t₂ z = (waveMat₁ G t₁ t₂).tsumVec (monomialEvalVec z) := rfl

/-- Second Baker function `Ψ₂(t, z) = W₂(t) χ*(z)` (Definition 4.3). -/
noncomputable def baker₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (z : Fin D → ℂ) : GradedBlockVec D ℂ := (waveMat₂ G t₁ t₂).tsumVec (monomialStarVec z)
theorem baker₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (z : Fin D → ℂ) :
    baker₂ G t₁ t₂ z = (waveMat₂ G t₁ t₂).tsumVec (monomialStarVec z) := rfl

/-- First adjoint Baker function `Ψ₁*(t, z) = (W₁(t))^{-⊤} χ*(z)` (Definition 4.3). -/
noncomputable def adjBaker₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (z : Fin D → ℂ) : GradedBlockVec D ℂ :=
  (waveMat₁Inv G t₁ t₂).transpose.tsumVec (monomialStarVec z)
theorem adjBaker₁_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (z : Fin D → ℂ) :
    adjBaker₁ G t₁ t₂ z = (waveMat₁Inv G t₁ t₂).transpose.tsumVec (monomialStarVec z) := rfl

/-- Second adjoint Baker function `Ψ₂*(t, z) = (W₂(t))^{-⊤} χ(z)` (Definition 4.3). -/
noncomputable def adjBaker₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (z : Fin D → ℂ) : GradedBlockVec D ℂ :=
  (waveMat₂Inv G t₁ t₂).transpose.tsumVec (monomialEvalVec z)
theorem adjBaker₂_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (z : Fin D → ℂ) :
    adjBaker₂ G t₁ t₂ z = (waveMat₂Inv G t₁ t₂).transpose.tsumVec (monomialEvalVec z) := rfl

/-- Multivariate Cauchy kernel `C(z, x) = (∏_{i=1}^D (z_i - x_i))⁻¹` (Definition 4.3). -/
noncomputable def cauchyKernel {D : ℕ} (z x : Fin D → ℂ) : ℂ := (∏ i : Fin D, (z i - x i))⁻¹
theorem cauchyKernel_def {D : ℕ} (z x : Fin D → ℂ) :
    cauchyKernel z x = (∏ i : Fin D, (z i - x i))⁻¹ := rfl

/-- Formal power-series expansion `∑_α χ*(z)_α x^α` of `cauchyKernel z` in `x`. -/
noncomputable def cauchySeries {D : ℕ} (z : Fin D → ℂ) : MvPowerSeries (Fin D) ℂ :=
  fun α ↦ monomialStarVec z α.degree ⟨α, (Finsupp.degree_eq_sum α).symm⟩
@[simp] theorem coeff_cauchySeries {D : ℕ} (z : Fin D → ℂ) (k : ℕ) (α : GradeIdx D k) :
    MvPowerSeries.coeff α.val (cauchySeries z) = monomialStarVec z k α := by
  change monomialStarVec z α.val.degree ⟨α.val, (Finsupp.degree_eq_sum α.val).symm⟩ = _
  rcases α with ⟨v, hv⟩
  have hk : v.degree = k := (Finsupp.degree_eq_sum v).trans hv
  subst hk; rfl

private noncomputable def evalRadius {D : ℕ} (z : Fin D → ℂ) : ℝ := 1 + ∑ a : Fin D, ‖z a‖

private theorem evalRadius_bound {D : ℕ} (z : Fin D → ℂ) :
    1 ≤ evalRadius z ∧ 0 ≤ evalRadius z ∧
      ∀ (m : ℕ) (β : GradeIdx D m), ‖monomialEvalVec z m β‖ ≤ evalRadius z ^ m := by
  have hR : 1 ≤ evalRadius z := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hzR : ∀ a : Fin D, ‖z a‖ ≤ evalRadius z := fun a ↦
    le_trans (Finset.single_le_sum (f := fun b ↦ ‖z b‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ a)) (by dsimp [evalRadius]; linarith)
  refine ⟨hR, by linarith, fun m β ↦ ?_⟩
  have hp : (∏ a : Fin D, evalRadius z ^ β.val a) = evalRadius z ^ m := by
    rw [Finset.prod_pow_eq_pow_sum, β.sum_val]
  rw [monomialEvalVec_eq_prod, norm_prod, ← hp]
  gcongr with a; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hzR a) _

private theorem tsum_genCoeff_mul_eval {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (z : Fin D → ℂ) :
    ∀ n : ℕ, (∑' γ : Fin D →₀ ℕ,
        genCoeff t n γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1)) =
      (evalTimeSeries t z - t 0) ^ n
  | 0 => by
    rw [pow_zero, tsum_eq_single 0 fun γ hγ ↦ by simp [hγ]]
    simp
  | n + 1 => by
    let R := evalRadius z
    obtain ⟨hR, hR0, hz_mon'⟩ := evalRadius_bound z
    have hz_mon : ∀ γ : Fin D →₀ ℕ,
        ‖MvPolynomial.eval z (MvPolynomial.monomial γ (1 : ℂ))‖ ≤ R ^ γ.degree := fun γ ↦
      hz_mon' γ.degree ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩
    obtain ⟨hgen_sum, _⟩ := genCoeff_norm_summable t hR (fun _ ↦ le_rfl) (ht R hR0) n
    obtain ⟨hgnn, hrow, houter, _, _⟩ := tsum_lt_conv_bound
      (a := fun δ ↦ ‖genCoeff t n δ‖ * R ^ δ.degree)
      (b := fun η ↦ ‖t η‖ * R ^ η.degree)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _))
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) hgen_sum (ht R hR0)
    let f : (Fin D →₀ ℕ) → (Fin D →₀ ℕ) → ℂ := fun δ γ ↦
      if δ < γ then (genCoeff t n δ * MvPolynomial.eval z (MvPolynomial.monomial δ 1)) *
        (t (γ - δ) * MvPolynomial.eval z (MvPolynomial.monomial (γ - δ) 1)) else 0
    have hfg : ∀ δ γ, ‖f δ γ‖ ≤ if δ < γ then (‖genCoeff t n δ‖ * R ^ δ.degree) *
        (‖t (γ - δ)‖ * R ^ (γ - δ).degree) else 0 := fun δ γ ↦ by
      dsimp only [f]; split_ifs with hlt
      · rw [norm_mul, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hz_mon δ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hz_mon _) (norm_nonneg _)) (by positivity) (by positivity)
      · simp
    obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le hgnn hfg (fun δ ↦ (hrow δ).1) houter
    have hLHS : (∑' γ : Fin D →₀ ℕ,
        genCoeff t (n + 1) γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1)) =
        ∑' γ, ∑' δ, f δ γ := tsum_congr fun γ ↦ by
      rw [genCoeff_succ, Finset.sum_mul, tsum_eq_sum (s := Finset.Iio γ) fun δ hδ ↦ by
        dsimp [f]; exact ite_eq_right fun h ↦ hδ (Finset.mem_Iio.mpr h)]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hlt := Finset.mem_Iio.mp hδ
      have hadd : δ + (γ - δ) = γ := add_tsub_cancel_of_le hlt.le
      have hmon : MvPolynomial.eval z (MvPolynomial.monomial γ 1) =
          MvPolynomial.eval z (MvPolynomial.monomial δ 1) *
            MvPolynomial.eval z (MvPolynomial.monomial (γ - δ) 1) := by
        conv_lhs => rw [← hadd]
        rw [← map_mul, MvPolynomial.monomial_mul_monomial, one_mul]
      dsimp [f]; rw [ite_eq_left hlt, hmon]; ring
    have htail : (∑' η : Fin D →₀ ℕ,
        if η = 0 then (0 : ℂ) else t η * MvPolynomial.eval z (MvPolynomial.monomial η 1)) =
        evalTimeSeries t z - t 0 := by
      have hs := summable_evalTimeSeries ht z
      have h0 : Summable fun η : Fin D →₀ ℕ ↦ if η = 0 then t 0 else 0 :=
        summable_of_ne_finset_zero (s := {0}) fun η hη ↦
          ite_eq_right (Finset.mem_singleton.not.mp hη)
      have heq : (fun η : Fin D →₀ ℕ ↦
          if η = 0 then (0 : ℂ) else t η * MvPolynomial.eval z (MvPolynomial.monomial η 1)) =
          fun η ↦ t η * MvPolynomial.eval z (MvPolynomial.monomial η 1) -
            if η = 0 then t 0 else 0 := funext fun η ↦ by
        by_cases h : η = 0
        · subst h; simp
        · simp [h]
      rw [heq, hs.tsum_sub h0, ← evalTimeSeries_def,
        tsum_eq_single 0 fun η hη ↦ ite_eq_right hη, ite_eq_left rfl]
    rw [hLHS, hcomm, pow_succ, ← tsum_genCoeff_mul_eval ht z n, ← tsum_mul_right]
    refine tsum_congr fun δ ↦ ?_
    rw [← htail, ← tsum_mul_left]
    have hsupp : ∀ γ ∉ Set.range (fun η ↦ δ + η), f δ γ = 0 := fun γ hnot ↦ by
      dsimp [f]; exact ite_eq_right fun hlt ↦ hnot ⟨γ - δ, add_tsub_cancel_of_le hlt.le⟩
    rw [← (add_right_injective δ).tsum_eq (Function.support_subset_iff'.mpr hsupp)]
    refine tsum_congr fun η ↦ ?_
    by_cases hη : η = 0
    · subst hη; simp [f]
    · have hlt : δ < δ + η := lt_of_le_of_ne le_self_add fun h ↦ hη (by
        have h1 : δ + 0 = δ + η := (add_zero δ).trans h
        exact (add_left_cancel h1).symm)
      dsimp [f]; rw [ite_eq_left hlt, ite_eq_right hη, add_tsub_cancel_left]

/-- Eigenvalue series `W^{(0)}(t) χ(z) = exp(t(z)) χ(z)` for entire `t`. -/
theorem vacuumWave_tsumVec_monomialEvalVec {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (z : Fin D → ℂ) :
    (vacuumWave t).tsumVec (monomialEvalVec z) =
      Complex.exp (evalTimeSeries t z) • monomialEvalVec z := by
  let R := evalRadius z
  obtain ⟨hR, hR0, hz_mon⟩ := evalRadius_bound z
  have hw_tsum : (∑' γ : Fin D →₀ ℕ,
      waveCoeff t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1)) =
      Complex.exp (evalTimeSeries t z) := by
    let U := ∑' γ : Fin D →₀ ℕ, ‖t γ‖ * R ^ γ.degree
    let f : ℕ → (Fin D →₀ ℕ) → ℂ := fun n γ ↦
      (n.factorial : ℂ)⁻¹ * (genCoeff t n γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1))
    let g : ℕ → (Fin D →₀ ℕ) → ℝ := fun n γ ↦
      (n.factorial : ℝ)⁻¹ * (‖genCoeff t n γ‖ * R ^ γ.degree)
    have hgnn : ∀ n γ, 0 ≤ g n γ := fun _ _ ↦ by dsimp [g]; positivity
    have hfg : ∀ n γ, ‖f n γ‖ ≤ g n γ := fun n γ ↦ by
      dsimp [f, g]; rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hz_mon γ.degree ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩) (norm_nonneg _)) (by positivity)
    have hU_sum : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * U ^ n :=
      (Real.summable_pow_div_factorial U).congr fun n ↦ div_eq_inv_mul (U ^ n) (n.factorial : ℝ)
    have hg_outer : Summable fun n : ℕ ↦ ∑' γ, g n γ :=
      Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun γ ↦ hgnn n γ)
        (fun n ↦ by
          dsimp [g]; rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left
            (genCoeff_norm_summable t hR (fun _ ↦ le_rfl) (ht R hR0) n).2 (by positivity))
        hU_sum
    obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le hgnn hfg
      (fun n ↦ (genCoeff_norm_summable t hR (fun _ ↦ le_rfl) (ht R hR0) n).1.mul_left _) hg_outer
    have h1 : (∑' γ : Fin D →₀ ℕ,
        waveCoeff t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1)) =
        Complex.exp (t 0) * ∑' γ, ∑' n, f n γ := by
      rw [← tsum_mul_left]; refine tsum_congr fun γ ↦ ?_
      rw [waveCoeff_def, mul_assoc]; congr 1
      rw [Finset.sum_mul, tsum_eq_sum (s := Finset.range (γ.degree + 1)) fun n hn ↦ by
        dsimp [f]; rw [genCoeff_eq_zero_of_lt t n γ
          (Nat.lt_of_not_ge (by simpa using hn)), zero_mul, mul_zero]]
      exact Finset.sum_congr rfl fun n _ ↦ by dsimp [f]; ring
    rw [h1, hcomm]
    have h2 : (∑' n : ℕ, ∑' γ, f n γ) = Complex.exp (evalTimeSeries t z - t 0) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      refine tsum_congr fun n ↦ ?_
      dsimp [f]; rw [tsum_mul_left, tsum_genCoeff_mul_eval ht z n, div_eq_mul_inv, mul_comm]
    rw [h2, ← Complex.exp_add, add_sub_cancel]
  refine GradedBlockVec.ext fun k α ↦ ?_
  rw [GradedBlockMat.tsumVec_apply, GradedBlockVec.smul_apply, smul_eq_mul]
  let sigEquiv : (Σ m : ℕ, GradeIdx D m) ≃ (Fin D →₀ ℕ) :=
    ⟨fun p ↦ p.2.val, fun γ ↦ ⟨γ.degree, ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩⟩,
     fun ⟨m, ⟨γ, hγ⟩⟩ ↦ by
       have hm : γ.degree = m := (Finsupp.degree_eq_sum γ).trans hγ; subst hm; rfl,
     fun _ ↦ rfl⟩
  obtain ⟨hw_sum, _⟩ := waveCoeff_norm_summable t hR (fun _ ↦ le_rfl) (ht R hR0)
  let F : (Fin D →₀ ℕ) → ℂ := fun β ↦
    if α.val ≤ β then waveCoeff t (β - α.val) * MvPolynomial.eval z (MvPolynomial.monomial β 1)
    else 0
  have hF_supp : ∀ β ∉ Set.range (fun γ ↦ α.val + γ), F β = 0 := fun β hnot ↦
    ite_eq_right fun hle ↦ hnot ⟨β - α.val, add_tsub_cancel_of_le hle⟩
  have hF_app : ∀ γ, F (α.val + γ) =
      (waveCoeff t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1)) *
        monomialEvalVec z k α := fun γ ↦ by
    have hmon : MvPolynomial.eval z (MvPolynomial.monomial (α.val + γ) (1 : ℂ)) =
        MvPolynomial.eval z (MvPolynomial.monomial γ 1) * monomialEvalVec z k α := by
      rw [monomialEvalVec_apply, ← map_mul, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    dsimp only [F]; rw [ite_eq_left le_self_add, add_tsub_cancel_left, hmon, mul_assoc]
  have hF_norm : Summable fun β ↦ ‖F β‖ := by
    have hc : Summable fun γ ↦ ‖F (α.val + γ)‖ := Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _)
      (fun γ ↦ by
        rw [hF_app, norm_mul, norm_mul]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left
          (hz_mon γ.degree ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩) (norm_nonneg _))
          (hz_mon k α) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      (hw_sum.mul_right (R ^ k))
    exact ((add_right_injective α.val).summable_iff fun β hnot ↦ by
      rw [hF_supp β hnot, norm_zero]).mp hc
  have hsig_eq : ∀ p : Σ m : ℕ, GradeIdx D m,
      vacuumWave t k p.1 α p.2 * monomialEvalVec z p.1 p.2 = F (sigEquiv p) := fun ⟨m, β⟩ ↦ by
    change vacuumWave t k m α β * monomialEvalVec z m β = F β.val
    rw [vacuumWave_apply, monomialEvalVec_apply]; dsimp [F]; split_ifs <;> simp
  have hsig_sum : Summable fun p : Σ m : ℕ, GradeIdx D m ↦
      vacuumWave t k p.1 α p.2 * monomialEvalVec z p.1 p.2 :=
    (sigEquiv.summable_iff.mpr (Summable.of_norm hF_norm)).congr fun p ↦ (hsig_eq p).symm
  have hrow_eq : (fun m : ℕ ↦ ∑ β : GradeIdx D m,
      vacuumWave t k m α β * monomialEvalVec z m β) =
      fun m : ℕ ↦ ∑' β : GradeIdx D m, vacuumWave t k m α β * monomialEvalVec z m β :=
    funext fun _ ↦ (tsum_fintype _).symm
  rw [hrow_eq, ← hsig_sum.tsum_sigma' fun m ↦ Summable.of_finite, tsum_congr hsig_eq,
    sigEquiv.tsum_eq,
    ← (add_right_injective α.val).tsum_eq (Function.support_subset_iff'.mpr hF_supp)]
  simp_rw [hF_app]; rw [tsum_mul_right, hw_tsum]

private theorem lower_mul_vacuumWave_tsumVec_monomialEvalVec {D : ℕ} {L : GradedBlockMat D ℂ}
    (hL_lt : L.IsLowerTriangular) {s : TimeSeq D} (hs : IsEntireTime s) (z : Fin D → ℂ) :
    (L.mul (vacuumWave s)).tsumVec (monomialEvalVec z) =
      Complex.exp (evalTimeSeries s z) • L.mulVec (monomialEvalVec z) := by
  obtain ⟨hR, hR0, hz_mon⟩ := evalRadius_bound z
  have hsum_r : ∀ (r : ℕ) (γ : GradeIdx D r), Summable fun m : ℕ ↦
      ∑ β : GradeIdx D m, vacuumWave s r m γ β * monomialEvalVec z m β := fun r γ ↦
    Summable.of_norm_bounded (vacuumWave_row_norm_summable s hR (fun _ ↦ le_rfl)
      (hs _ hR0) r γ).1 fun m ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hz_mon m β) (norm_nonneg _)) |>.trans_eq
        (Finset.sum_mul _ _ _).symm
  refine GradedBlockVec.ext fun k α ↦ ?_
  rw [GradedBlockMat.tsumVec_apply, GradedBlockVec.smul_apply,
    GradedBlockMat.mulVec_apply_of_isLowerTriangular hL_lt, smul_eq_mul]
  have hterm : ∀ m : ℕ, (∑ β : GradeIdx D m,
      (L.mul (vacuumWave s)) k m α β * monomialEvalVec z m β) =
      ∑ r ∈ Finset.range (k + 1), ∑ γ : GradeIdx D r, L k r α γ *
        (∑ β : GradeIdx D m, vacuumWave s r m γ β * monomialEvalVec z m β) := fun m ↦ by
    simp_rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL_lt,
      Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ mul_assoc _ _ _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun r _ ↦ summable_sum fun γ _ ↦ (hsum_r r γ).mul_left _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Summable.tsum_finsetSum fun γ _ ↦ (hsum_r r γ).mul_left _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [tsum_mul_left, ← GradedBlockMat.tsumVec_apply, vacuumWave_tsumVec_monomialEvalVec hs z,
    GradedBlockVec.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Polynomial exponential formula `Ψ₁(t, z) = exp(t₁(z)) P₁(t, z)` (Theorem 4.1, Eq. (4.10),
`\label{eq:Baker1}`). -/
theorem baker₁_eq_exp_smul_todaEval₁ {D : ℕ} (G : GradedBlockMat D ℂ) {t₁ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (t₂ : TimeSeq D) (z : Fin D → ℂ) :
    baker₁ G t₁ t₂ z = Complex.exp (evalTimeSeries t₁ z) • todaEval₁ G t₁ t₂ z := by
  rw [baker₁_def, waveMat₁_def,
    lower_mul_vacuumWave_tsumVec_monomialEvalVec (isLowerUnitriangular_todaS₁ G t₁ t₂).1 ht₁ z,
    todaEval₁_def, todaPoly₁_def,
    evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite,
    evalPolyVec_monomialPolyVec]

/-- Polynomial exponential formula `Ψ₂*(t, z) = exp(-t₂(z)) H(t)^{-⊤} P₂(t, z)` (Theorem 4.1,
Eq. (4.11), `\label{eq:Baker2*}`). -/
theorem adjBaker₂_eq_exp_smul_todaEval₂ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ : TimeSeq D)
    {t₂ : TimeSeq D} (ht₂ : IsEntireTime t₂) (z : Fin D → ℂ) :
    adjBaker₂ G t₁ t₂ z = Complex.exp (-evalTimeSeries t₂ z) •
      (todaH G t₁ t₂).blockDiagInv.transpose.mulVec (todaEval₂ G t₁ t₂ z) := by
  let L : GradedBlockMat D ℂ := (todaH G t₁ t₂).blockDiagInv.transpose.mul (todaS₂ G t₁ t₂)
  have hL_lt : L.IsLowerTriangular :=
    (GradedBlockMat.isBlockDiag_transpose_iff.mpr
      (GradedBlockMat.isBlockDiag_blockDiagInv _)).isLowerTriangular.mul
      (isLowerUnitriangular_todaS₂ G t₁ t₂).1
  have htr : (waveMat₂Inv G t₁ t₂).transpose = L.mul (vacuumWave (-t₂)) := by
    rw [waveMat₂Inv_def, tildeS₂Inv_def, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose,
      GradedBlockMat.transpose_transpose]
  rw [adjBaker₂_def, htr, lower_mul_vacuumWave_tsumVec_monomialEvalVec hL_lt ht₂.neg z,
    evalTimeSeries_neg, todaEval₂_def, todaPoly₂_def,
    evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₂ G t₁ t₂).1.isRowFinite,
    evalPolyVec_monomialPolyVec, ← GradedBlockMat.mulVec_mulVec
      (GradedBlockMat.isBlockDiag_transpose_iff.mpr
        (GradedBlockMat.isBlockDiag_blockDiagInv _)).isLowerTriangular.isRowFinite
      (isLowerUnitriangular_todaS₂ G t₁ t₂).1.isRowFinite]

/-- Toda Geronimus matrix relation `Ǧ Q₂(Λ)ᵀ = G` (Definition 4.7, `\label{eq:GhatG1}`). -/
def IsTodaGeronimus {D : ℕ} (Q₂ : MvPolynomial (Fin D) ℂ)
    (G GCheck : GradedBlockMat D ℂ) : Prop :=
  GCheck.mul (evalSpectral Q₂).transpose = G

@[simp, grind =] theorem isTodaGeronimus_iff {D : ℕ} (Q₂ : MvPolynomial (Fin D) ℂ)
    (G GCheck : GradedBlockMat D ℂ) :
    IsTodaGeronimus Q₂ G GCheck ↔ GCheck.mul (evalSpectral Q₂).transpose = G := Iff.rfl

/-- Toda linear spectral transformation `Ĝ Q₂(Λ)ᵀ = Q₁(Λ) G` (Definition 4.7,
`\label{eq:GhatG}`). -/
def IsTodaLinearSpectral {D : ℕ} (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
    (G GHat : GradedBlockMat D ℂ) : Prop :=
  GHat.mul (evalSpectral Q₂).transpose = (evalSpectral Q₁).mul G

@[simp, grind =] theorem isTodaLinearSpectral_iff {D : ℕ} (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
    (G GHat : GradedBlockMat D ℂ) :
    IsTodaLinearSpectral Q₁ Q₂ G GHat ↔
      GHat.mul (evalSpectral Q₂).transpose = (evalSpectral Q₁).mul G := Iff.rfl

end Papers.arxiv_1511_09129
