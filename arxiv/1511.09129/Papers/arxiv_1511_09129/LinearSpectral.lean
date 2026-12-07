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
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_1511_09129.Geronimus
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Polynomial.UniqueFactorization
/-!
# Multivariate Linear Spectral Transformations and the Christoffel–Geronimus–Uvarov Formula
Formalizes Section 3 (§3 intro and Subsections 3.1–3.2, `\label{S:3}`, lines 1221–1605; Defs.
3.1–3.5, Props. 3.1–3.9, Thm. 3.1) of Gerardo Ariznabarreta and Manuel Mañas (`arXiv:1511.09129v5`)
under standard Lean axioms: linear spectral transformations `Q₂ û = Q₁ u`, UFD factorization,
Borel rational and multipolar hypersurface jet functionals, `(m₁, m₂)`-banded resolvents `ω₁, ω₂`,
Jacobi factorizations, connection formulas, poised sets, and all five multivariate CGU formulas.
## Formalization Notes
* In Theorem 3.1, fourth display (`main.tex`, line 1511), setting the bottom-right block
  `H_{[k + m₁],[k - m₂]}` to `0` requires `1 ≤ m₁ + m₂` (when `m₁ = m₂ = 0`, it equals `H_{[k]}`);
  `cgu_choleskyH_mul_evalSpectral_reduced` proves both the general form and the zero-block form
  under `1 ≤ m₁ + m₂`.
* In Theorem 3.1, fifth display (`\label{the:linear_spectral}`, `main.tex`, line 1524,
  `arXiv:1511.09129v5`), the bottom-right block on row `[k + m_1]` is written `R_{[k],[k]}` rather
  than `R_{[k + m_1],[k]}` (cf. lines 1487, 1597, and Thm. 4.2, line 2543); `cgu_choleskyH_reduced`
  proves the repaired formula with `geronimusR u uCheck (k + m₁) k` (see `README.md`). -/
@[expose] public section
namespace Papers.arxiv_1511_09129
open MvPolynomial MeasureTheory
open GradedBlockMat (IsBanded IsRowFinite isBanded_transpose_iff isLowerUnitriangular_unitriInv
  isUpperTriangular_transpose_iff isColFinite_transpose_iff mul_unitriInv unitriInv_mul
  mul_of_isBlockDiag_left mul_of_isBlockDiag_right mul_apply_eq_sum_of_row_vanish
  mul_apply_of_isLowerTriangular_left mulVec_apply_eq_sum_of_row_vanish
  det_trunc_of_isLowerUnitriangular trunc_mul trunc_transpose)
open scoped Matrix
variable {D N : ℕ} {Q₁ Q₂ Q P : MvPolynomial (Fin D) ℂ}
  {u uDiv v vDiv uCheck uPart uHat : MomentFunctional D}
/-! ### Section 3 (intro): Linear spectral transformations and UFD factorization -/
/-- `uHat` is a linear spectral transformation of `u` for `(Q₁, Q₂)` when `Q₂ uHat = Q₁ u`. -/
def IsLinearSpectralTransform (Q₁ Q₂ : MvPolynomial (Fin D) ℂ) (u uHat : MomentFunctional D) :
    Prop := polyMulFunctional Q₂ uHat = polyMulFunctional Q₁ u
@[simp, grind =] theorem isLinearSpectralTransform_iff (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
    (u uHat : MomentFunctional D) : IsLinearSpectralTransform Q₁ Q₂ u uHat ↔
      polyMulFunctional Q₂ uHat = polyMulFunctional Q₁ u := Iff.rfl
theorem IsLinearSpectralTransform.symm (h : IsLinearSpectralTransform Q₁ Q₂ u uHat) :
    IsLinearSpectralTransform Q₂ Q₁ uHat u := Eq.symm h
theorem IsLinearSpectralTransform.apply (h : IsLinearSpectralTransform Q₁ Q₂ u uHat)
    (P : MvPolynomial (Fin D) ℂ) : uHat (Q₂ * P) = u (Q₁ * P) := by
  simpa [polyMulFunctional_apply] using LinearMap.congr_fun h P
theorem isLinearSpectralTransform_iff_exists_ker (hPart : IsLinearSpectralTransform Q₁ Q₂ u uPart)
    (uHat : MomentFunctional D) : IsLinearSpectralTransform Q₁ Q₂ u uHat ↔
      ∃ v : MomentFunctional D, polyMulFunctional Q₂ v = 0 ∧ uHat = uPart + v :=
  ⟨fun h ↦ ⟨uHat - uPart, LinearMap.ext fun P ↦ by simp [h.apply P, hPart.apply P],
    (add_sub_cancel uPart uHat).symm⟩, fun ⟨_, hv, hsum⟩ ↦ by
    rw [hsum, isLinearSpectralTransform_iff]; exact LinearMap.ext fun P ↦ by
      simpa [polyMulFunctional_apply, hPart.apply P] using LinearMap.congr_fun hv P⟩
theorem isLinearSpectralTransform_of_geronimus (hG : IsGeronimusTransform Q₂ u uCheck)
    (hC : uHat = polyMulFunctional Q₁ uCheck) : IsLinearSpectralTransform Q₁ Q₂ u uHat := by
  rw [isLinearSpectralTransform_iff, hC, ← polyMulFunctional_mul, mul_comm, polyMulFunctional_mul,
    (isGeronimusTransform_iff Q₂ u uCheck).mp hG]
/-- Proposition 3.1: UFD Geronimus–Christoffel factorization of `Q₂ uHat = Q₁ u`. -/
theorem exists_geronimus_of_isLinearSpectralTransform (hrel : IsRelPrime Q₁ Q₂)
    (h : IsLinearSpectralTransform Q₁ Q₂ u uHat) :
    ∃ uCheck, IsGeronimusTransform Q₂ u uCheck ∧ uHat = polyMulFunctional Q₁ uCheck := by
  by_cases hQ₂ : Q₂ = 0
  · subst hQ₂; obtain ⟨q₁, hq₁⟩ := hrel dvd_rfl (dvd_zero Q₁); subst hq₁
    exact ⟨polyMulFunctional (↑q₁⁻¹) uHat, (isGeronimusTransform_iff 0 u _).mpr (LinearMap.ext
      fun P ↦ by simpa [polyMulFunctional_apply, ← mul_assoc] using h.apply (↑q₁⁻¹ * P)),
      LinearMap.ext fun P ↦ by simp [polyMulFunctional_apply]⟩
  · let R₀ := MvPolynomial (Fin D) ℂ
    let φ : (R₀ × R₀) →ₗ[ℂ] R₀ :=
      (LinearMap.mulLeft ℂ Q₁).comp (.fst ℂ R₀ R₀) + (LinearMap.mulLeft ℂ Q₂).comp (.snd ℂ R₀ R₀)
    let ψ : (R₀ × R₀) →ₗ[ℂ] ℂ := uHat.comp (.fst ℂ R₀ R₀) + u.comp (.snd ℂ R₀ R₀)
    have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := fun ⟨P₁, P₂⟩ hφ ↦ by
      rw [LinearMap.mem_ker] at hφ ⊢; change Q₁ * P₁ + Q₂ * P₂ = 0 at hφ; change uHat P₁ + u P₂ = 0
      obtain ⟨R, rfl⟩ := hrel.symm.dvd_of_dvd_mul_left (⟨-P₂, by linear_combination hφ⟩ :
        Q₂ ∣ Q₁ * P₁)
      have hP₂ : P₂ = -(Q₁ * R) := (mul_eq_zero.mp (show Q₂ * (Q₁ * R + P₂) = 0 by
        linear_combination hφ)).elim (fun h0 ↦ absurd h0 hQ₂) fun hR ↦ by linear_combination hR
      rw [hP₂, map_neg, h.apply R, add_neg_cancel]
    let f₀ := (Submodule.liftQ (LinearMap.ker φ) ψ hker).comp φ.quotKerEquivRange.symm.toLinearMap
    obtain ⟨uCheck, huCheck⟩ := f₀.exists_extend
    have happ (p) : uCheck (φ p) = ψ p :=
      (LinearMap.congr_fun huCheck ⟨φ p, LinearMap.mem_range_self φ p⟩).trans (by simp [f₀])
    exact ⟨uCheck, (isGeronimusTransform_iff Q₂ u uCheck).mpr (LinearMap.ext fun P ↦ by
      simpa [polyMulFunctional_apply, φ, ψ] using happ (0, P)), LinearMap.ext fun P ↦ by
      simpa [polyMulFunctional_apply, φ, ψ] using (happ (P, 0)).symm⟩
theorem isLinearSpectralTransform_iff_exists_geronimus (hrel : IsRelPrime Q₁ Q₂)
    (u uHat : MomentFunctional D) : IsLinearSpectralTransform Q₁ Q₂ u uHat ↔
      ∃ uCheck, IsGeronimusTransform Q₂ u uCheck ∧ uHat = polyMulFunctional Q₁ uCheck :=
  ⟨exists_geronimus_of_isLinearSpectralTransform hrel,
   fun ⟨_, hG, hC⟩ ↦ isLinearSpectralTransform_of_geronimus hG hC⟩
/-- Proposition 3.2: `Q₂(Λ) Ĝ = Ĝ Q₂(Λ)ᵀ = Q₁(Λ) G = G Q₁(Λ)ᵀ`. -/
theorem momentMat_of_isLinearSpectralTransform (h : IsLinearSpectralTransform Q₁ Q₂ u uHat) :
    (evalSpectral Q₂).mul (momentMat uHat) = (momentMat uHat).mul (evalSpectral Q₂).transpose ∧
      (evalSpectral Q₂).mul (momentMat uHat) = (evalSpectral Q₁).mul (momentMat u) ∧
      (evalSpectral Q₁).mul (momentMat u) = (momentMat u).mul (evalSpectral Q₁).transpose := by
  have hm₁ := momentMat_polyMulFunctional Q₁ u; have hm₂ := momentMat_polyMulFunctional Q₂ uHat
  rw [(isLinearSpectralTransform_iff Q₁ Q₂ u uHat).mp h] at hm₂
  exact ⟨hm₂.1.symm.trans hm₂.2, hm₂.1.symm.trans hm₁.1, hm₁.1.symm.trans hm₁.2⟩
section BorelRational
variable (μ : Measure (Fin D → ℝ)) (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
  (hμ : ∀ P, Integrable (fun x ↦ eval (realToComplexVec x) P) μ)
  (hdiv : ∀ P, Integrable (fun x ↦ eval (realToComplexVec x) P / eval (realToComplexVec x) Q₂) μ)
/-- Particular rational Borel moment functional `P ↦ ∫ P(x) (Q₁(x) / Q₂(x)) dμ(x)` on `ℝ^D`. -/
noncomputable def borelRationalFunctional : MomentFunctional D :=
  polyMulFunctional Q₁ (borelDivFunctional μ Q₂ hdiv)
theorem borelRationalFunctional_def : borelRationalFunctional μ Q₁ Q₂ hdiv =
    polyMulFunctional Q₁ (borelDivFunctional μ Q₂ hdiv) := rfl
@[simp, grind =] theorem borelRationalFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    borelRationalFunctional μ Q₁ Q₂ hdiv P = ∫ x, eval (realToComplexVec x) P *
      (eval (realToComplexVec x) Q₁ / eval (realToComplexVec x) Q₂) ∂μ := by
  rw [borelRationalFunctional_def, polyMulFunctional_apply, borelDivFunctional_apply]; congr 1
  ext x; rw [map_mul, mul_comm (eval (realToComplexVec x) Q₁), mul_div_assoc]
theorem isLinearSpectralTransform_borelRationalFunctional
    (hQ₂ : ∀ᵐ x ∂μ, realToComplexVec x ∉ zeroLocus Q₂) : IsLinearSpectralTransform Q₁ Q₂
      (borelMomentFunctional μ hμ) (borelRationalFunctional μ Q₁ Q₂ hdiv) :=
  isLinearSpectralTransform_of_geronimus
    (isGeronimusTransform_borelDivFunctional μ Q₂ hμ hdiv hQ₂) rfl
end BorelRational
/-! ### Subsection 3.1: Banded resolvents, Jacobi factorizations, and connection formulas -/
section Subsec32Defs
variable (u uHat : MomentFunctional D) (Q₁ Q₂ : MvPolynomial (Fin D) ℂ)
/-- First linear-spectral resolvent matrix `ω₁ := Ŝ Q₁(Λ) S⁻¹`. -/
noncomputable def spectralOmega₁ : GradedBlockMat D ℂ :=
  ((choleskyS uHat).mul (evalSpectral Q₁)).mul (choleskyS u).unitriInv
theorem spectralOmega₁_def : spectralOmega₁ u uHat Q₁ =
    ((choleskyS uHat).mul (evalSpectral Q₁)).mul (choleskyS u).unitriInv := rfl
/-- Second linear-spectral resolvent matrix `ω₂`, characterized by `ω₂ᵀ = S Q₂(Λ) Ŝ⁻¹`. -/
noncomputable def spectralOmega₂ : GradedBlockMat D ℂ :=
  (((choleskyS u).mul (evalSpectral Q₂)).mul (choleskyS uHat).unitriInv).transpose
theorem spectralOmega₂_def : spectralOmega₂ u uHat Q₂ =
    (((choleskyS u).mul (evalSpectral Q₂)).mul (choleskyS uHat).unitriInv).transpose := rfl
@[simp] theorem transpose_spectralOmega₂ : (spectralOmega₂ u uHat Q₂).transpose =
    ((choleskyS u).mul (evalSpectral Q₂)).mul (choleskyS uHat).unitriInv := rfl
theorem transpose_spectralOmega₂_eq_spectralOmega₁ :
    (spectralOmega₂ u uHat Q₂).transpose = spectralOmega₁ uHat u Q₂ := rfl
private theorem choleskyS_rf' : (choleskyS u).IsRowFinite :=
  (isLowerUnitriangular_choleskyS u).1.isRowFinite
private theorem choleskyS_inv_rf' : (choleskyS u).unitriInv.IsRowFinite :=
  (isLowerUnitriangular_unitriInv (choleskyS u)).1.isRowFinite
theorem isRowFinite_spectralOmega₁ : (spectralOmega₁ u uHat Q₁).IsRowFinite :=
  ((choleskyS_rf' uHat).mul (isRowFinite_evalSpectral Q₁)).mul (choleskyS_inv_rf' u)
private theorem geronimusOmega₁_mul_swap :
    (geronimusOmega₁ u uHat).mul (geronimusOmega₁ uHat u) = 1 := by
  rw [geronimusOmega₁_def, geronimusOmega₁_def, GradedBlockMat.mul_assoc (Or.inl
    ⟨choleskyS_rf' uHat, choleskyS_inv_rf' u⟩), ← GradedBlockMat.mul_assoc (Or.inl
    ⟨choleskyS_inv_rf' u, choleskyS_rf' u⟩), unitriInv_mul (isLowerUnitriangular_choleskyS u),
    GradedBlockMat.one_mul, mul_unitriInv (isLowerUnitriangular_choleskyS uHat)]
private theorem spectralOmega₁_eq_mul_evalJacobi :
    spectralOmega₁ u uHat Q₁ = (geronimusOmega₁ u uHat).mul (evalJacobi u Q₁) := by
  have hJ := (evalJacobi_eq_geronimusOmega uHat u Q₁).2.1
  rw [transpose_geronimusOmega₂, ← spectralOmega₁_def] at hJ
  rw [hJ, ← GradedBlockMat.mul_assoc (Or.inl ⟨(isLowerUnitriangular_geronimusOmega₁ u
    uHat).1.isRowFinite, (isLowerUnitriangular_geronimusOmega₁ uHat u).1.isRowFinite⟩),
    geronimusOmega₁_mul_swap u uHat, GradedBlockMat.one_mul]
theorem spectralOmega₁_eq_zero_of_gt {Q₁ : MvPolynomial (Fin D) ℂ} {m₁ k l : ℕ}
    (hdeg₁ : Q₁.totalDegree ≤ m₁) (hkl : k + m₁ < l) : spectralOmega₁ u uHat Q₁ k l = 0 := by
  rw [spectralOmega₁_eq_mul_evalJacobi,
    mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_geronimusOmega₁ u uHat).1]
  exact Finset.sum_eq_zero fun r hr ↦ by
    rw [Finset.mem_range] at hr; rw [evalJacobi_eq_zero_of_gt u hdeg₁ (by omega), Matrix.mul_zero]
theorem spectralOmega₁_top_superdiag {Q₁ : MvPolynomial (Fin D) ℂ} {m₁ : ℕ}
    (hdeg₁ : Q₁.totalDegree ≤ m₁) (k : ℕ) :
    spectralOmega₁ u uHat Q₁ k (k + m₁) = evalSpectral Q₁ k (k + m₁) ∧
      spectralOmega₁ u uHat Q₁ k (k + m₁) =
        evalSpectral (homogeneousComponent m₁ Q₁) k (k + m₁) := by
  have hG := isLowerUnitriangular_geronimusOmega₁ u uHat
  suffices htop : spectralOmega₁ u uHat Q₁ k (k + m₁) = evalSpectral Q₁ k (k + m₁) from
    ⟨htop, htop.trans (evalSpectral_homogeneousComponent_apply Q₁ rfl).symm⟩
  rw [spectralOmega₁_eq_mul_evalJacobi, mul_apply_of_isLowerTriangular_left hG.1,
    Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [evalJacobi_eq_zero_of_gt u hdeg₁ (by omega), Matrix.mul_zero],
    zero_add, hG.2 k, Matrix.one_mul, evalJacobi_top_superdiag u hdeg₁ k]
/-- Proposition 3.5 (part 1): Jacobi product factorizations via linear-spectral resolvents. -/
theorem evalJacobi_mul_eq_spectralOmega :
    (evalJacobi u Q₁).mul (evalJacobi u Q₂) = (evalJacobi u Q₂).mul (evalJacobi u Q₁) ∧
      (evalJacobi u Q₁).mul (evalJacobi u Q₂) =
        (spectralOmega₂ u uHat Q₂).transpose.mul (spectralOmega₁ u uHat Q₁) ∧
      (evalJacobi uHat Q₁).mul (evalJacobi uHat Q₂) =
        (evalJacobi uHat Q₂).mul (evalJacobi uHat Q₁) ∧
      (evalJacobi uHat Q₁).mul (evalJacobi uHat Q₂) =
        (spectralOmega₁ u uHat Q₁).mul (spectralOmega₂ u uHat Q₂).transpose := by
  have hcomm (v : MomentFunctional D) (A B) : (evalJacobi v A).mul (evalJacobi v B) =
      (evalJacobi v B).mul (evalJacobi v A) := by rw [← evalJacobi_mul, ← evalJacobi_mul, mul_comm]
  have hfac (v w : MomentFunctional D) (A B) : (evalJacobi v A).mul (evalJacobi v B) =
      (spectralOmega₁ w v B).mul (spectralOmega₁ v w A) := by
    have h₁ := (evalJacobi_eq_geronimusOmega w v A).2.1
    have h₂ := (evalJacobi_eq_geronimusOmega v w B).1
    rw [transpose_geronimusOmega₂, ← spectralOmega₁_def] at h₁ h₂
    have r₁ := (isLowerUnitriangular_geronimusOmega₁ v w).1.isRowFinite
    have r₂ := (isLowerUnitriangular_geronimusOmega₁ w v).1.isRowFinite
    rw [hcomm v A B, h₂, h₁, GradedBlockMat.mul_assoc (Or.inl ⟨isRowFinite_spectralOmega₁ w v B,
      r₁⟩), ← GradedBlockMat.mul_assoc (Or.inl ⟨r₁, r₂⟩), geronimusOmega₁_mul_swap v w,
      GradedBlockMat.one_mul]
  exact ⟨hcomm u Q₁ Q₂, hfac u uHat Q₁ Q₂, hcomm uHat Q₁ Q₂,
    (hcomm uHat Q₁ Q₂).trans (hfac uHat u Q₂ Q₁)⟩
/-- Proposition 3.5 (part 2): truncation determinant identities for `Q₁(J)` and `Q₂(Ĵ)`. -/
theorem det_trunc_evalJacobi_eq_spectralOmega (k : ℕ) :
    ((evalJacobi u Q₁).trunc k).det = ((spectralOmega₁ u uHat Q₁).trunc k).det ∧
      ((evalJacobi uHat Q₂).trunc k).det = ((spectralOmega₂ u uHat Q₂).trunc k).det := by
  have hdet (v w : MomentFunctional D) (P) :
      ((evalJacobi v P).trunc k).det = ((spectralOmega₁ v w P).trunc k).det := by
    have h₁ := (evalJacobi_eq_geronimusOmega w v P).2.1
    rw [transpose_geronimusOmega₂, ← spectralOmega₁_def] at h₁
    have hG := isLowerUnitriangular_geronimusOmega₁ w v
    rw [h₁, trunc_mul (Or.inl hG.1) k, Matrix.det_mul, det_trunc_of_isLowerUnitriangular hG,
      one_mul]
  exact ⟨hdet u uHat Q₁, (hdet uHat u Q₂).trans <| by
    rw [← transpose_spectralOmega₂_eq_spectralOmega₁, trunc_transpose, Matrix.det_transpose]⟩
/-- Proposition 3.6: connection formulas `ω₂ᵀ P̂(x) = Q₂(x) P(x)` and `ω₁ P(x) = Q₁(x) P̂(x)`. -/
theorem transpose_spectralOmega₂_mulVec_mvopr :
    (spectralOmega₂ u uHat Q₂).transpose.mulVec (mvoprPoly uHat) = polyVecMul Q₂ (mvoprPoly u) ∧
      ∀ x : Fin D → ℂ, (spectralOmega₂ u uHat Q₂).transpose.mulVec (mvoprEval uHat x) =
        eval x Q₂ • mvoprEval u x := by
  have h := transpose_geronimusOmega₂_mulVec_mvopr u uHat Q₂
  rwa [transpose_geronimusOmega₂, ← transpose_spectralOmega₂] at h
theorem spectralOmega₁_mulVec_mvopr :
    (spectralOmega₁ u uHat Q₁).mulVec (mvoprPoly u) = polyVecMul Q₁ (mvoprPoly uHat) ∧
      (∀ x, (spectralOmega₁ u uHat Q₁).mulVec (mvoprEval u x) = eval x Q₁ • mvoprEval uHat x) ∧
      ∀ x, x ∈ zeroLocus Q₁ → (spectralOmega₁ u uHat Q₁).mulVec (mvoprEval u x) = 0 := by
  have h := transpose_geronimusOmega₂_mulVec_mvopr uHat u Q₁
  rw [transpose_geronimusOmega₂, ← spectralOmega₁_def] at h
  exact ⟨h.1, h.2, fun x hx ↦ by rw [h.2 x, mem_zeroLocus_iff.mp hx, zero_smul]⟩
end Subsec32Defs
section QuasiDefSpectralResolvents
variable {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {u uHat : MomentFunctional D}
  (h : IsLinearSpectralTransform Q₁ Q₂ u uHat)
  (hu : IsQuasiDefiniteFunctional u) (huHat : IsQuasiDefiniteFunctional uHat)
include h hu huHat
/-- Proposition 3.3: quasi-tau intertwining `Ĥ ω₂ = ω₁ H`. -/
theorem choleskyH_mul_spectralOmega₂ : (choleskyH uHat).mul (spectralOmega₂ u uHat Q₂) =
    (spectralOmega₁ u uHat Q₁).mul (choleskyH u) := by
  let rS := choleskyS_rf' u; have hQ₂ := isRowFinite_evalSpectral Q₂
  have hQ₁cT := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₁)
  have hmom := momentMat_of_isLinearSpectralTransform h
  have hShT := (isUpperTriangular_transpose_iff.mpr
    (isLowerUnitriangular_choleskyS uHat).1).isColFinite
  have hSiT := (isUpperTriangular_transpose_iff.mpr
    (isLowerUnitriangular_unitriInv (choleskyS u)).1).isColFinite
  have htr : (spectralOmega₂ u uHat Q₂).transpose.mul (choleskyH uHat) =
      (choleskyH u).mul (spectralOmega₁ u uHat Q₁).transpose := by
    rw [transpose_spectralOmega₂, GradedBlockMat.mul_assoc (Or.inl ⟨rS.mul hQ₂, choleskyS_inv_rf'
      uHat⟩), ← huHat.isGaussBorel.right_mul_eq, ← GradedBlockMat.mul_assoc (Or.inr (Or.inr
      ⟨rS.mul hQ₂, hShT⟩)), GradedBlockMat.mul_assoc (Or.inl ⟨rS, hQ₂⟩), hmom.2.1, hmom.2.2,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨rS, hQ₁cT⟩)), hu.isGaussBorel.left_mul_eq,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hQ₁cT, hShT⟩)), GradedBlockMat.mul_assoc (Or.inr
      (Or.inl ⟨hSiT, hQ₁cT.mul hShT⟩)), ← GradedBlockMat.transpose_mul,
      ← GradedBlockMat.transpose_mul, ← spectralOmega₁_def]
  have htr' := congrArg GradedBlockMat.transpose htr
  rwa [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul, transpose_spectralOmega₂,
    ← spectralOmega₂_def, GradedBlockMat.transpose_transpose, hu.transpose_choleskyH,
    huHat.transpose_choleskyH] at htr'
private theorem spectralOmega₁_block_eq_omega₂ (l k : ℕ) : spectralOmega₁ u uHat Q₁ l k =
    choleskyH uHat l l * ((spectralOmega₂ u uHat Q₂).transpose k l)ᵀ * (choleskyH u k k)⁻¹ := by
  have hrel := congrArg (fun M ↦ M l k) (choleskyH_mul_spectralOmega₂ h hu huHat)
  rw [mul_of_isBlockDiag_left (isBlockDiag_choleskyH uHat),
    mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u)] at hrel
  rw [← Matrix.mul_nonsing_inv_cancel_right _ (spectralOmega₁ u uHat Q₁ l k)
    (hu.isUnit_choleskyH k), ← hrel]; rfl
private theorem isBanded_spectralOmega₁ {m₁ m₂ : ℕ} (hdeg₁ : Q₁.totalDegree ≤ m₁)
    (hdeg₂ : Q₂.totalDegree ≤ m₂) : (spectralOmega₁ u uHat Q₁).IsBanded m₁ m₂ :=
  ⟨fun _ _ ↦ spectralOmega₁_eq_zero_of_gt u uHat hdeg₁, fun k l hlk ↦ by
    rw [spectralOmega₁_block_eq_omega₂ h hu huHat k l, transpose_spectralOmega₂_eq_spectralOmega₁,
      spectralOmega₁_eq_zero_of_gt uHat u hdeg₂ hlk, Matrix.transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul]⟩
/-- Proposition 3.4: `(m₁, m₂)`-bandedness of `ω₁` and `ω₂`. -/
theorem isBanded_spectralOmega {m₁ m₂ : ℕ} (hdeg₁ : Q₁.totalDegree ≤ m₁)
    (hdeg₂ : Q₂.totalDegree ≤ m₂) :
    (spectralOmega₁ u uHat Q₁).IsBanded m₁ m₂ ∧ (spectralOmega₂ u uHat Q₂).IsBanded m₁ m₂ :=
  ⟨isBanded_spectralOmega₁ h hu huHat hdeg₁ hdeg₂,
   isBanded_transpose_iff.mp (isBanded_spectralOmega₁ h.symm huHat hu hdeg₂ hdeg₁)⟩
theorem spectralOmega₁_top_subdiag {m₂ : ℕ} (hdeg₂ : Q₂.totalDegree ≤ m₂) (k : ℕ) :
    spectralOmega₁ u uHat Q₁ (k + m₂) k =
      choleskyH uHat (k + m₂) (k + m₂) * (evalSpectral Q₂ k (k + m₂))ᵀ * (choleskyH u k k)⁻¹ ∧
    spectralOmega₁ u uHat Q₁ (k + m₂) k = choleskyH uHat (k + m₂) (k + m₂) *
      (evalSpectral (homogeneousComponent m₂ Q₂)).transpose (k + m₂) k * (choleskyH u k k)⁻¹ := by
  have hsub : spectralOmega₁ u uHat Q₁ (k + m₂) k =
      choleskyH uHat (k + m₂) (k + m₂) * (evalSpectral Q₂ k (k + m₂))ᵀ * (choleskyH u k k)⁻¹ := by
    rw [spectralOmega₁_block_eq_omega₂ h hu huHat (k + m₂) k,
      transpose_spectralOmega₂_eq_spectralOmega₁, (spectralOmega₁_top_superdiag uHat u hdeg₂ k).1]
  exact ⟨hsub, hsub.trans <| by
    rw [GradedBlockMat.transpose_apply, evalSpectral_homogeneousComponent_apply Q₂ rfl]⟩
end QuasiDefSpectralResolvents
/-! ### Subsection 3.2: `R = ρ + θ`, rational jets, and the multivariate CGU formula -/
/-- Proposition 3.7: additive decomposition `R = ρ + θ` when `uCheck = uDiv + vDiv`. -/
theorem geronimusR_linearSpectral_decomp (huDiv : IsGeronimusTransform Q₂ u uDiv)
    (hvDiv : IsGeronimusTransform Q₁ v vDiv) (hker : polyMulFunctional Q₂ vDiv = 0) :
    IsGeronimusTransform Q₂ u (uDiv + vDiv) ∧
      polyMulFunctional Q₁ uDiv + v = polyMulFunctional Q₁ (uDiv + vDiv) ∧
      IsLinearSpectralTransform Q₁ Q₂ u (polyMulFunctional Q₁ uDiv + v) ∧
      geronimusR u (uDiv + vDiv) = geronimusR u uDiv + geronimusR u vDiv := by
  have hG := (isGeronimusTransform_iff_exists_ker huDiv (uDiv + vDiv)).mpr ⟨vDiv, hker, rfl⟩
  have hC : polyMulFunctional Q₁ uDiv + v = polyMulFunctional Q₁ (uDiv + vDiv) :=
    LinearMap.ext fun P ↦ by simp [polyMulFunctional_apply, hvDiv.apply P]
  exact ⟨hG, hC, isLinearSpectralTransform_of_geronimus hG hC, geronimusR_add_right u uDiv vDiv⟩
/-- Ordinary multi-index rational partial derivative `(∂^q / ∂x^q)(P / Q₁)(x)` via Taylor jets. -/
noncomputable def rationalPartialDerivAt (Q₁ : MvPolynomial (Fin D) ℂ) (q : Fin D →₀ ℕ)
    (x : Fin D → ℂ) : MvPolynomial (Fin D) ℂ →ₗ[ℂ] ℂ where
  toFun P := (∏ a : Fin D, (q a).factorial) *
    MvPowerSeries.coeff q (hasseJetAtHom x P * (hasseJetAtHom x Q₁)⁻¹)
  map_add' _ _ := by simp [map_add, add_mul, mul_add]
  map_smul' _ _ := by
    rw [RingHom.id_apply, AlgHom.map_smul_of_tower, smul_mul_assoc, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul]; ring
@[simp, grind =] theorem rationalPartialDerivAt_apply (Q₁ : MvPolynomial (Fin D) ℂ)
    (q : Fin D →₀ ℕ) (x : Fin D → ℂ) (P : MvPolynomial (Fin D) ℂ) :
    rationalPartialDerivAt Q₁ q x P = (∏ a : Fin D, (q a).factorial) *
      MvPowerSeries.coeff q (hasseJetAtHom x P * (hasseJetAtHom x Q₁)⁻¹) := rfl
theorem rationalPartialDerivAt_mul_self {x : Fin D → ℂ} (hx : x ∉ zeroLocus Q₁) (q : Fin D →₀ ℕ)
    (P : MvPolynomial (Fin D) ℂ) :
    rationalPartialDerivAt Q₁ q x (Q₁ * P) = eval x (partialDerivPoly q P) := by
  have hc : MvPowerSeries.constantCoeff (hasseJetAtHom x Q₁) ≠ 0 := by
    rw [constantCoeff_hasseJetAtHom]; exact mt mem_zeroLocus_iff.mpr hx
  rw [rationalPartialDerivAt_apply, map_mul (hasseJetAtHom x), mul_comm (hasseJetAtHom x Q₁),
    mul_assoc, MvPowerSeries.mul_inv_cancel _ hc, mul_one, coeff_hasseJetAtHom,
    partialDerivPoly_apply, map_nsmul, nsmul_eq_mul]
theorem rationalPartialDerivAt_eq_zero_of_dvd_pow {x : Fin D → ℂ} {d : ℕ} {q : Fin D →₀ ℕ}
    (hx : x ∈ zeroLocus Q) (hdvd : Q ^ d ∣ P) (hq : q.degree < d) :
    rationalPartialDerivAt Q₁ q x P = 0 := by
  rw [rationalPartialDerivAt_apply, MvPowerSeries.coeff_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp ↦ ?_)
  have hadd := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hadd
  have h0 := eval_partialDerivPoly_eq_zero_of_dvd_pow hx hdvd (show p.1.degree < d by omega)
  rw [partialDerivPoly_apply, map_nsmul, nsmul_eq_mul] at h0
  have hfac : ((∏ a : Fin D, (p.1 a).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _)
  rw [coeff_hasseJetAtHom, (mul_eq_zero.mp h0).resolve_left hfac, zero_mul]
private theorem continuous_eval_realToComplexVec (P : MvPolynomial (Fin D) ℂ) :
    Continuous (fun x : Fin D → ℝ ↦ eval (realToComplexVec x) P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp only [eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ a hp =>
    simp only [map_mul, eval_X, realToComplexVec_apply]
    exact hp.mul (Complex.continuous_ofReal.comp (continuous_apply a))
/-- Proposition 3.9: `(ω₁ R)_{[k],[l]} = 0` for `l < k` and `(ω₁ R)_{[k],[k]} = Ĥ_{[k]}`. -/
theorem spectralOmega₁_mul_geronimusR (u : MomentFunctional D)
    (huHat : IsQuasiDefiniteFunctional uHat) (hHat : uHat = polyMulFunctional Q₁ uCheck) :
    (spectralOmega₁ u uHat Q₁).mul (geronimusR u uCheck) =
        (choleskyH uHat).mul (choleskyS uHat).unitriInv.transpose ∧
      (∀ k l, l < k → (spectralOmega₁ u uHat Q₁).mul (geronimusR u uCheck) k l = 0) ∧
      ∀ k, (spectralOmega₁ u uHat Q₁).mul (geronimusR u uCheck) k k = choleskyH uHat k k := by
  have heq : (spectralOmega₁ u uHat Q₁).mul (geronimusR u uCheck) =
      pairPolyVec uHat (mvoprPoly uHat) (monomialPolyVec D) := by
    rw [geronimusR_def, ← pairPolyVec_mulVec_left uCheck (isRowFinite_spectralOmega₁ u uHat Q₁),
      (spectralOmega₁_mulVec_mvopr u uHat Q₁).1]
    exact GradedBlockMat.ext_entry fun _ _ _ _ ↦ by
      rw [pairPolyVec_apply, polyVecMul_apply, mul_assoc, ← polyMulFunctional_apply, ← hHat,
        pairPolyVec_apply]
  rw [heq]; exact ⟨pairPolyVec_mvoprPoly_monomialPolyVec huHat,
    fun _ _ ↦ pairPolyVec_mvoprPoly_monomial_of_lt huHat,
    pairPolyVec_mvoprPoly_monomial_diag huHat⟩
section RationalJets
variable (Q₁ : MvPolynomial (Fin D) ℂ) (Q : Fin N → MvPolynomial (Fin D) ℂ) (d : Fin N → ℕ)
  (ξ : Fin N → (Fin D →₀ ℕ) → Measure (Fin D → ℝ)) (hξ_rat : ∀ i (s : TruncIdx D (d i)) P,
    IntegrableOn (fun x ↦ rationalPartialDerivAt Q₁ s.idx.val (realToComplexVec x) P)
      { x | realToComplexVec x ∈ zeroLocus (Q i) } (ξ i s.idx.val))
/-- Divided multipolar hypersurface jet functional representing `v / Q₁`. -/
noncomputable def hypersurfaceRationalJetFunctional : MomentFunctional D where
  toFun P := ∑ i, ∑ s : TruncIdx D (d i), ∫ x in { x | realToComplexVec x ∈ zeroLocus (Q i) },
    rationalPartialDerivAt Q₁ s.idx.val (realToComplexVec x) P ∂(ξ i s.idx.val)
  map_add' P₁ P₂ := by
    simp_rw [← Finset.sum_add_distrib, map_add]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun s _ ↦ integral_add (hξ_rat i s P₁) (hξ_rat i s P₂)
  map_smul' _ _ := by
    simp_rw [RingHom.id_apply, LinearMap.map_smul, smul_eq_mul, integral_const_mul, Finset.mul_sum]
@[simp, grind =] theorem hypersurfaceRationalJetFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    hypersurfaceRationalJetFunctional Q₁ Q d ξ hξ_rat P = ∑ i, ∑ s : TruncIdx D (d i),
      ∫ x in { x | realToComplexVec x ∈ zeroLocus (Q i) },
        rationalPartialDerivAt Q₁ s.idx.val (realToComplexVec x) P ∂(ξ i s.idx.val) := rfl
theorem polyMulFunctional_Q₂_hypersurfaceRationalJetFunctional {Q₂ : MvPolynomial (Fin D) ℂ}
    {c : ℂ} (hQ₂ : Q₂ = C c * ∏ i, Q i ^ d i) :
    polyMulFunctional Q₂ (hypersurfaceRationalJetFunctional Q₁ Q d ξ hξ_rat) = 0 :=
  LinearMap.ext fun P ↦ by
    rw [polyMulFunctional_apply, hypersurfaceRationalJetFunctional_apply, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦
      setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ rationalPartialDerivAt_eq_zero_of_dvd_pow hx
        (hQ₂ ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
          (fun j ↦ Q j ^ d j) (Finset.mem_univ i)) _) P) (by
            rw [s.idx.degree_val]; exact s.grade.2)
theorem isGeronimusTransform_Q₁_hypersurfaceRationalJetFunctional
    (hξ : ∀ i (s : TruncIdx D (d i)) P, IntegrableOn (fun x ↦ eval (realToComplexVec x) P)
      { x | realToComplexVec x ∈ zeroLocus (Q i) } (ξ i s.idx.val))
    (hdisj : ∀ i x, realToComplexVec x ∈ zeroLocus (Q i) → realToComplexVec x ∉ zeroLocus Q₁) :
    IsGeronimusTransform Q₁ (hypersurfaceJetFunctional Q d ξ hξ)
      (hypersurfaceRationalJetFunctional Q₁ Q d ξ hξ_rat) := by
  rw [isGeronimusTransform_iff]; refine LinearMap.ext fun P ↦ by
    rw [polyMulFunctional_apply, hypersurfaceRationalJetFunctional_apply,
      hypersurfaceJetFunctional_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ setIntegral_congr_fun
      (isClosed_eq (continuous_eval_realToComplexVec (Q i)) continuous_const).measurableSet
      fun x hx ↦ rationalPartialDerivAt_mul_self (hdisj i x hx) s.idx.val P
/-- Proposition 3.8: integral representations of `ρ` and `θ` for Borel and hypersurface jets. -/
theorem geronimusR_borel_and_rationalHypersurface (u : MomentFunctional D)
    (μ : Measure (Fin D → ℝ)) (Q₂ : MvPolynomial (Fin D) ℂ) (hdiv : ∀ P, Integrable (fun x ↦
      eval (realToComplexVec x) P / eval (realToComplexVec x) Q₂) μ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    geronimusR u (borelDivFunctional μ Q₂ hdiv) k l α β =
        (∫ x, (mvoprEval u (realToComplexVec x) k α * monomialEvalVec (realToComplexVec x) l β) /
          eval (realToComplexVec x) Q₂ ∂μ) ∧
      geronimusR u (hypersurfaceRationalJetFunctional Q₁ Q d ξ hξ_rat) k l α β =
        ∑ i, ∑ s : TruncIdx D (d i), ∫ x in { x | realToComplexVec x ∈ zeroLocus (Q i) },
          rationalPartialDerivAt Q₁ s.idx.val (realToComplexVec x)
            (mvoprPoly u k α * monomialPolyVec D l β) ∂(ξ i s.idx.val) := by
  refine ⟨?_, by rw [geronimusR_apply, hypersurfaceRationalJetFunctional_apply]⟩
  rw [geronimusR_apply, borelDivFunctional_apply]; congr 1
  ext x; rw [map_mul, mvoprEval_apply, monomialEvalVec_apply, monomialPolyVec_apply]
end RationalJets
/-! ### Half-open grade-band indices and poised CGU multi-index/node configurations -/
/-- Multi-indices of total degree in `[a, b)`, indexing graded bands of width `b - a`. -/
def HalfBandIdx (D a b : ℕ) : Type := { i : TruncIdx D b // a ≤ i.1.1 }
namespace HalfBandIdx
variable {a b k : ℕ}
instance instDecidableEq (D a b : ℕ) : DecidableEq (HalfBandIdx D a b) := Subtype.instDecidableEq
instance instFintype (D a b : ℕ) : Fintype (HalfBandIdx D a b) := Subtype.fintype _
/-- Grade `m ∈ [a, b)` of `i : HalfBandIdx D a b`. -/
abbrev grade (i : HalfBandIdx D a b) : ℕ := i.1.1.1
/-- Multi-index component `α : GradeIdx D i.grade` of `i : HalfBandIdx D a b`. -/
abbrev idx (i : HalfBandIdx D a b) : GradeIdx D i.grade := i.1.2
/-- Equivalence identifying `HalfBandIdx D 0 k` with `TruncIdx D k`. -/
def equivTruncIdx (D k : ℕ) : HalfBandIdx D 0 k ≃ TruncIdx D k :=
  Equiv.subtypeUnivEquiv fun _ ↦ Nat.zero_le _
@[simp, grind =] theorem equivTruncIdx_apply (i : HalfBandIdx D 0 k) : equivTruncIdx D k i = i.1 :=
  rfl
@[simp, grind =] theorem equivTruncIdx_symm_apply (i : TruncIdx D k) :
    (equivTruncIdx D k).symm i = ⟨i, Nat.zero_le _⟩ := rfl
/-- Equivalence identifying `HalfBandIdx D a (b + 1)` with inclusive `BandIdx D a b`. -/
def equivBandIdx (D a b : ℕ) : HalfBandIdx D a (b + 1) ≃ BandIdx D a b :=
  ⟨fun ⟨⟨⟨m, hm⟩, α⟩, ha⟩ ↦ ⟨⟨m, ha, Nat.lt_succ_iff.mp hm⟩, α⟩,
   fun ⟨⟨m, ha, hb⟩, α⟩ ↦ ⟨⟨⟨m, Nat.lt_succ_iff.mpr hb⟩, α⟩, ha⟩,
   fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl⟩
@[simp, grind =] theorem equivBandIdx_apply (i : HalfBandIdx D a (b + 1)) :
    equivBandIdx D a b i = ⟨⟨i.1.1.1, i.2, Nat.lt_succ_iff.mp i.1.1.2⟩, i.1.2⟩ := rfl
@[simp, grind =] theorem equivBandIdx_symm_apply (i : BandIdx D a b) :
    (equivBandIdx D a b).symm i = ⟨⟨⟨i.1.1, Nat.lt_succ_iff.mpr i.1.2.2⟩, i.2⟩, i.1.2.1⟩ := rfl
/-- Interval-splitting equivalence `HalfBandIdx D a c ≃ HalfBandIdx D a b ⊕ HalfBandIdx D b c`. -/
def splitEquiv (D a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    HalfBandIdx D a c ≃ HalfBandIdx D a b ⊕ HalfBandIdx D b c where
  toFun := fun ⟨⟨⟨m, hm⟩, α⟩, hi⟩ ↦ if h : m < b then Sum.inl ⟨⟨⟨m, h⟩, α⟩, hi⟩
    else Sum.inr ⟨⟨⟨m, hm⟩, α⟩, Nat.le_of_not_lt h⟩
  invFun | Sum.inl ⟨⟨⟨m, hm⟩, α⟩, ha⟩ => ⟨⟨⟨m, lt_of_lt_of_le hm hbc⟩, α⟩, ha⟩
         | Sum.inr ⟨⟨⟨m, hm⟩, α⟩, hb⟩ => ⟨⟨⟨m, hm⟩, α⟩, le_trans hab hb⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by dsimp only; split_ifs <;> rfl
  right_inv | Sum.inl ⟨⟨⟨_, hm⟩, _⟩, _⟩ => dite_eq_left hm
            | Sum.inr ⟨⟨⟨_, _⟩, _⟩, hb⟩ => dite_eq_right (not_lt_of_ge hb)
/-- Splitting `HalfBandIdx D a (k + m₁) ≃ HalfBandIdx D a k ⊕ HalfBandIdx D k (k + m₁)`. -/
abbrev splitAddEquiv (D a k m₁ : ℕ) (ha : a ≤ k) :
    HalfBandIdx D a (k + m₁) ≃ HalfBandIdx D a k ⊕ HalfBandIdx D k (k + m₁) :=
  splitEquiv D a k (k + m₁) ha (Nat.le_add_right k m₁)
end HalfBandIdx
private theorem card_truncIdx_pos {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (TruncIdx D n) = polyDim D (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, card_truncIdx_succ_eq_polyDim]
private theorem card_halfBandIdx_pos {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Fintype.card (HalfBandIdx D a b) = polyDim D (b - 1) - polyDim D (a - 1) := by
  have h := Fintype.card_congr (HalfBandIdx.splitEquiv D 0 a b (Nat.zero_le a) hab)
  rw [Fintype.card_congr (HalfBandIdx.equivTruncIdx D b), Fintype.card_sum,
    Fintype.card_congr (HalfBandIdx.equivTruncIdx D a), card_truncIdx_pos (le_trans ha hab),
    card_truncIdx_pos ha] at h; omega
/-- Definition 3.4 cardinalities `r_{1|k,m₁}`, `r_{2|k,m₂}`, and `r_{k,m}`. -/
theorem card_cgu_index_sets (D k m₁ m₂ : ℕ) :
    Fintype.card (HalfBandIdx D (k - m₂) (k + m₁)) =
        Fintype.card (HalfBandIdx D (k - m₂) k) + Fintype.card (HalfBandIdx D k (k + m₁)) ∧
      (1 ≤ k → 1 ≤ m₁ → Fintype.card (HalfBandIdx D k (k + m₁)) =
        polyDim D (k + m₁ - 1) - polyDim D (k - 1)) ∧
      (k < m₂ → Fintype.card (HalfBandIdx D (k - m₂) k) = Fintype.card (TruncIdx D k)) ∧
      (m₂ < k → Fintype.card (HalfBandIdx D (k - m₂) k) =
        polyDim D (k - 1) - polyDim D (k - m₂ - 1)) ∧
      (k ≤ m₂ → 1 ≤ k + m₁ → Fintype.card (HalfBandIdx D (k - m₂) (k + m₁)) =
        polyDim D (k + m₁ - 1)) ∧
      (m₂ < k → Fintype.card (HalfBandIdx D (k - m₂) (k + m₁)) =
        polyDim D (k + m₁ - 1) - polyDim D (k - m₂ - 1)) :=
  ⟨(Fintype.card_congr (HalfBandIdx.splitAddEquiv D (k - m₂) k m₁ (Nat.sub_le k m₂))).trans
      Fintype.card_sum, fun hk _ ↦ card_halfBandIdx_pos hk (Nat.le_add_right k m₁),
   fun hlt ↦ Nat.sub_eq_zero_of_le (le_of_lt hlt) ▸ Fintype.card_congr (HalfBandIdx.equivTruncIdx
      D k), fun _ ↦ card_halfBandIdx_pos (by omega) (by omega),
   fun hle _ ↦ by rw [Nat.sub_eq_zero_of_le hle,
      Fintype.card_congr (HalfBandIdx.equivTruncIdx D (k + m₁)), card_truncIdx_pos (by omega)],
   fun _ ↦ card_halfBandIdx_pos (by omega) (by omega)⟩
/-- Half-open band row block `(A_{[k],[a]}, …, A_{[k],[b - 1]})`. -/
def halfBandRowBlock {R : Type*} (A : GradedBlockMat D R) (a b k : ℕ) :
    Matrix (GradeIdx D k) (HalfBandIdx D a b) R := Matrix.of fun α i ↦ A k i.grade α i.idx
@[simp, grind =] theorem halfBandRowBlock_apply {R : Type*} {a b k : ℕ} (A : GradedBlockMat D R)
    (α : GradeIdx D k) (i : HalfBandIdx D a b) :
    halfBandRowBlock A a b k α i = A k i.grade α i.idx := rfl
/-- Half-open band column block `(A_{[r],[m]})_{a ≤ r < b}`. -/
def halfBandColBlock {R : Type*} (A : GradedBlockMat D R) (a b m : ℕ) :
    Matrix (HalfBandIdx D a b) (GradeIdx D m) R := Matrix.of fun i β ↦ A i.grade m i.idx β
@[simp, grind =] theorem halfBandColBlock_apply {R : Type*} {a b m : ℕ} (A : GradedBlockMat D R)
    (i : HalfBandIdx D a b) (β : GradeIdx D m) :
    halfBandColBlock A a b m i β = A i.grade m i.idx β := rfl
/-- Half-open band restriction `(W_{[a]}, …, W_{[b - 1]})` of a graded block vector. -/
def GradedBlockVec.halfBand {V : Type*} (W : GradedBlockVec D V) (a b : ℕ) :
    HalfBandIdx D a b → V := fun i ↦ W i.grade i.idx
@[simp, grind =] theorem GradedBlockVec.halfBand_apply {V : Type*} (W : GradedBlockVec D V)
    (a b : ℕ) (i : HalfBandIdx D a b) : W.halfBand a b i = W i.grade i.idx := rfl
private theorem sum_range_halfBand_eq {V : Type*} [AddCommMonoid V] {a b : ℕ}
    (f : ∀ r : ℕ, GradeIdx D r → V) (hzero : ∀ r < a, ∀ γ, f r γ = 0) :
    (∑ r ∈ Finset.range b, ∑ γ : GradeIdx D r, f r γ) =
      ∑ i : HalfBandIdx D a b, f i.grade i.idx := by
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ ∑ γ : GradeIdx D r, f r γ) b,
    ← Fintype.sum_sigma (f := fun i : Σ r : Fin b, GradeIdx D r.1 ↦ f i.1.1 i.2)]
  change (∑ i : TruncIdx D b, f i.1.1 i.2) =
    ∑ i : { i : TruncIdx D b // a ≤ i.1.1 }, f i.1.1.1 i.1.2
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : TruncIdx D b ↦ a ≤ i.1.1)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) (fun i ↦ f i.1.1 i.2)]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ hzero i.1.1
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega) i.2).symm
private theorem banded_mul_eq_halfBandRowBlock_add {ω B : GradedBlockMat D ℂ} {a m₁ k m : ℕ}
    (hup : ∀ l, k + m₁ < l → ω k l = 0) (hlow : ∀ r < a, ω k r = 0) : ω.mul B k m =
      halfBandRowBlock ω a (k + m₁) k * halfBandColBlock B a (k + m₁) m +
        ω k (k + m₁) * B (k + m₁) m := by
  ext α β; rw [mul_apply_eq_sum_of_row_vanish ω B (N := k + m₁ + 1) (fun l _ ↦ hup l (by omega)),
    Finset.sum_range_succ, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply]; congr 1
  simp_rw [Matrix.mul_apply, halfBandRowBlock_apply, halfBandColBlock_apply]
  exact sum_range_halfBand_eq (a := a) (b := k + m₁) (fun r γ ↦ ω k r α γ * B r m γ β)
    fun r hr _ ↦ by rw [hlow r hr, Matrix.zero_apply, zero_mul]
private theorem banded_mulVec_eq_halfBand_add {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {ω : GradedBlockMat D ℂ} {W : GradedBlockVec D V} {a m₁ k : ℕ}
    (hup : ∀ l, k + m₁ < l → ω k l = 0) (hlow : ∀ r < a, ω k r = 0) (α : GradeIdx D k) :
    ω.mulVec W k α = (∑ i : HalfBandIdx D a (k + m₁),
        halfBandRowBlock ω a (k + m₁) k α i • W.halfBand a (k + m₁) i) +
      ∑ γ : GradeIdx D (k + m₁), ω k (k + m₁) α γ • W (k + m₁) γ := by
  rw [mulVec_apply_eq_sum_of_row_vanish ω W (N := k + m₁ + 1) (fun l _ ↦ hup l (by omega)) α,
    Finset.sum_range_succ]; congr 1
  exact sum_range_halfBand_eq (a := a) (b := k + m₁) (fun r γ ↦ ω k r α γ • W r γ)
    fun r hr _ ↦ by rw [hlow r hr, Matrix.zero_apply, zero_smul]
private theorem low_vanish_of_isBanded {m₁ m₂ k : ℕ} {ω : GradedBlockMat D ℂ}
    (hb : ω.IsBanded m₁ m₂) : ∀ r < k - m₂, ω k r = 0 := fun r hr ↦ hb.2 k r (by omega)
section CGUBlocks
variable (R : GradedBlockMat D ℂ) (Ψ : (Fin D → ℂ) → GradedBlockVec D ℂ)
  (u uCheck : MomentFunctional D) (a m₁ m₂ k : ℕ) (ha : a ≤ k)
  (M_a : HalfBandIdx D a k → TruncIdx D k) (M : HalfBandIdx D (k - m₂) k → TruncIdx D k)
  (pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ)
/-- Parametric CGU square matrix `[R_{[a..k+m₁-1], M_a} | Ψ(pts)]` on `HalfBandIdx`. -/
def cguBandSub : Matrix (HalfBandIdx D a (k + m₁)) (HalfBandIdx D a (k + m₁)) ℂ :=
  Matrix.of fun r c ↦ (HalfBandIdx.splitAddEquiv D a k m₁ ha c).elim
    (fun j ↦ R r.grade (M_a j).grade.1 r.idx (M_a j).idx) (fun j ↦ Ψ (pts j) r.grade r.idx)
theorem cguBandSub_def (r c : HalfBandIdx D a (k + m₁)) : cguBandSub R Ψ a m₁ k ha M_a pts r c =
    (HalfBandIdx.splitAddEquiv D a k m₁ ha c).elim
      (fun j ↦ R r.grade (M_a j).grade.1 r.idx (M_a j).idx)
      (fun j ↦ Ψ (pts j) r.grade r.idx) := rfl
@[simp, grind =] theorem cguBandSub_inl (r : HalfBandIdx D a (k + m₁)) (j : HalfBandIdx D a k) :
    cguBandSub R Ψ a m₁ k ha M_a pts r ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm (Sum.inl j)) =
      R r.grade (M_a j).grade.1 r.idx (M_a j).idx := by simp [cguBandSub_def]
@[simp, grind =] theorem cguBandSub_inr (r : HalfBandIdx D a (k + m₁))
    (j : HalfBandIdx D k (k + m₁)) :
    cguBandSub R Ψ a m₁ k ha M_a pts r ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm (Sum.inr j)) =
      Ψ (pts j) r.grade r.idx := by simp [cguBandSub_def]
/-- Parametric CGU grade-`(k + m₁)` row `[R_{[k+m₁], M_a} | Ψ_{[k+m₁]}(pts)]`. -/
def cguBandRow : Matrix (GradeIdx D (k + m₁)) (HalfBandIdx D a (k + m₁)) ℂ :=
  Matrix.of fun γ c ↦ (HalfBandIdx.splitAddEquiv D a k m₁ ha c).elim
    (fun j ↦ R (k + m₁) (M_a j).grade.1 γ (M_a j).idx) (fun j ↦ Ψ (pts j) (k + m₁) γ)
theorem cguBandRow_def (γ : GradeIdx D (k + m₁)) (c : HalfBandIdx D a (k + m₁)) :
    cguBandRow R Ψ a m₁ k ha M_a pts γ c = (HalfBandIdx.splitAddEquiv D a k m₁ ha c).elim
      (fun j ↦ R (k + m₁) (M_a j).grade.1 γ (M_a j).idx) (fun j ↦ Ψ (pts j) (k + m₁) γ) := rfl
@[simp, grind =] theorem cguBandRow_inl (γ : GradeIdx D (k + m₁)) (j : HalfBandIdx D a k) :
    cguBandRow R Ψ a m₁ k ha M_a pts γ ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm (Sum.inl j)) =
      R (k + m₁) (M_a j).grade.1 γ (M_a j).idx := by simp [cguBandRow_def]
@[simp, grind =] theorem cguBandRow_inr (γ : GradeIdx D (k + m₁)) (j : HalfBandIdx D k (k + m₁)) :
    cguBandRow R Ψ a m₁ k ha M_a pts γ ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm (Sum.inr j)) =
      Ψ (pts j) (k + m₁) γ := by simp [cguBandRow_def]
/-- Unreduced CGU square matrix `[R_{[0..k+m₁-1],[0..k-1]} | P(pts)]`. -/
noncomputable abbrev cguFullSub : Matrix (HalfBandIdx D 0 (k + m₁)) (HalfBandIdx D 0 (k + m₁)) ℂ :=
  cguBandSub (geronimusR u uCheck) (mvoprEval u) 0 m₁ k (Nat.zero_le k)
    (HalfBandIdx.equivTruncIdx D k) pts
/-- Unreduced CGU grade-`(k + m₁)` row `[R_{[k+m₁],[0..k-1]} | P_{[k+m₁]}(pts)]`. -/
noncomputable abbrev cguFullRow : Matrix (GradeIdx D (k + m₁)) (HalfBandIdx D 0 (k + m₁)) ℂ :=
  cguBandRow (geronimusR u uCheck) (mvoprEval u) 0 m₁ k (Nat.zero_le k)
    (HalfBandIdx.equivTruncIdx D k) pts
/-- Reduced CGU square matrix `[R_{[k-m₂..k+m₁-1], M} | P(pts)]`. -/
noncomputable abbrev cguRedSub :
    Matrix (HalfBandIdx D (k - m₂) (k + m₁)) (HalfBandIdx D (k - m₂) (k + m₁)) ℂ :=
  cguBandSub (geronimusR u uCheck) (mvoprEval u) (k - m₂) m₁ k (Nat.sub_le k m₂) M pts
/-- Reduced CGU grade-`(k + m₁)` row `[R_{[k+m₁], M} | P_{[k+m₁]}(pts)]`. -/
noncomputable abbrev cguRedRow :
    Matrix (GradeIdx D (k + m₁)) (HalfBandIdx D (k - m₂) (k + m₁)) ℂ :=
  cguBandRow (geronimusR u uCheck) (mvoprEval u) (k - m₂) m₁ k (Nat.sub_le k m₂) M pts
/-- Definition 3.5 (part 1): unreduced poisedness `det (cguFullSub u uCheck m₁ k pts) ≠ 0`. -/
def IsPoisedCGUFull : Prop := (cguFullSub u uCheck m₁ k pts).det ≠ 0
@[simp, grind =] theorem isPoisedCGUFull_iff : IsPoisedCGUFull u uCheck m₁ k pts ↔
    (cguFullSub u uCheck m₁ k pts).det ≠ 0 := Iff.rfl
/-- Definition 3.5 (part 2): reduced poisedness `det (cguRedSub u uCheck m₁ m₂ k M pts) ≠ 0`. -/
def IsPoisedCGUReduced : Prop := (cguRedSub u uCheck m₁ m₂ k M pts).det ≠ 0
@[simp, grind =] theorem isPoisedCGUReduced_iff : IsPoisedCGUReduced u uCheck m₁ m₂ k M pts ↔
    (cguRedSub u uCheck m₁ m₂ k M pts).det ≠ 0 := Iff.rfl
end CGUBlocks
private theorem mat_eq_mul_quasiDetLast {I J : Type*} [Fintype I] [DecidableEq I] {k n : ℕ}
    {Λ₁ : Matrix (GradeIdx D k) (GradeIdx D n) ℂ} {A : Matrix I I ℂ} {B : Matrix I J ℂ}
    {C_row : Matrix (GradeIdx D n) I ℂ} {W : Matrix (GradeIdx D k) I ℂ}
    {D_blk : Matrix (GradeIdx D n) J ℂ} {target : Matrix (GradeIdx D k) J ℂ}
    (hW : W = -Λ₁ * C_row * A⁻¹) (hsum : target = W * B + Λ₁ * D_blk) :
    target = Λ₁ * quasiDetLast A B C_row D_blk := by
  rw [hsum, hW, quasiDetLast_eq_sub_mul, Matrix.mul_sub, sub_eq_add_neg, add_comm,
    show (-Λ₁ * C_row * A⁻¹) * B = -(Λ₁ * (C_row * A⁻¹ * B)) by simp [Matrix.mul_assoc]]
/-! ### Theorem 3.1: The five multivariate Christoffel–Geronimus–Uvarov formulas -/
variable {ω R : GradedBlockMat D ℂ} {Ψ : (Fin D → ℂ) → GradedBlockVec D ℂ}
  {a m₁ m₂ k : ℕ} {ha : a ≤ k} {M_a : HalfBandIdx D a k → TruncIdx D k}
  {M : HalfBandIdx D (k - m₂) k → TruncIdx D k} {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
theorem halfBandRowBlock_eq_neg_mul_cguBandSub_inv (hup : ∀ l, k + m₁ < l → ω k l = 0)
    (hlow : ∀ r < a, ω k r = 0) (hR_lt : ∀ l < k, ω.mul R k l = 0)
    (hΨ_zero : ∀ j, ω.mulVec (Ψ (pts j)) k = 0)
    (hdet : (cguBandSub R Ψ a m₁ k ha M_a pts).det ≠ 0) : halfBandRowBlock ω a (k + m₁) k =
      -ω k (k + m₁) * cguBandRow R Ψ a m₁ k ha M_a pts * (cguBandSub R Ψ a m₁ k ha M_a pts)⁻¹ := by
  suffices hmul : halfBandRowBlock ω a (k + m₁) k *
      cguBandSub R Ψ a m₁ k ha M_a pts = -ω k (k + m₁) * cguBandRow R Ψ a m₁ k ha M_a pts by
    rw [← hmul]; exact (Matrix.mul_nonsing_inv_cancel_right _ _ (Ne.isUnit hdet)).symm
  ext α c; obtain ⟨j | j, rfl⟩ := (HalfBandIdx.splitAddEquiv D a k m₁ ha).symm.surjective c
  · have h0 := congrArg (fun N ↦ N α (M_a j).idx) (hR_lt (M_a j).grade.1 (M_a j).grade.2)
    rw [banded_mul_eq_halfBandRowBlock_add hup hlow] at h0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, halfBandColBlock_apply,
      Matrix.neg_apply, cguBandSub_inl, cguBandRow_inl, neg_mul, Finset.sum_neg_distrib] at h0 ⊢
    linear_combination h0
  · have h0 := congrFun (hΨ_zero j) α
    rw [banded_mulVec_eq_halfBand_add hup hlow α, Pi.zero_apply] at h0
    simp only [smul_eq_mul, GradedBlockVec.halfBand_apply, Matrix.mul_apply, Matrix.neg_apply,
      cguBandSub_inr, cguBandRow_inr, neg_mul, Finset.sum_neg_distrib] at h0 ⊢
    linear_combination h0
private theorem cguBandSub_injective (hdet : (cguBandSub R Ψ a m₁ k ha M_a pts).det ≠ 0) :
    Function.Injective M_a ∧ Function.Injective pts :=
  ⟨fun _ _ heq ↦ by by_contra hne; exact hdet (Matrix.det_zero_of_column_eq
      (fun h ↦ hne (Sum.inl_injective ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm.injective h)))
      fun _ ↦ by rw [cguBandSub_inl, cguBandSub_inl, heq]),
   fun _ _ heq ↦ by by_contra hne; exact hdet (Matrix.det_zero_of_column_eq
      (fun h ↦ hne (Sum.inr_injective ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm.injective h)))
      fun _ ↦ by rw [cguBandSub_inr, cguBandSub_inr, heq])⟩
theorem IsPoisedCGUFull.isUnit_det (hp : IsPoisedCGUFull u uCheck m₁ k pts) :
    IsUnit (cguFullSub u uCheck m₁ k pts).det := Ne.isUnit hp
theorem IsPoisedCGUFull.pts_injective (hp : IsPoisedCGUFull u uCheck m₁ k pts) :
    Function.Injective pts := (cguBandSub_injective hp).2
theorem IsPoisedCGUReduced.isUnit_det (hp : IsPoisedCGUReduced u uCheck m₁ m₂ k M pts) :
    IsUnit (cguRedSub u uCheck m₁ m₂ k M pts).det := Ne.isUnit hp
theorem IsPoisedCGUReduced.injective (hp : IsPoisedCGUReduced u uCheck m₁ m₂ k M pts) :
    Function.Injective M ∧ Function.Injective pts := cguBandSub_injective hp
private theorem cgu_mvopr_of_band {A : Matrix (HalfBandIdx D a (k + m₁))
    (HalfBandIdx D a (k + m₁)) ℂ} {C_row : Matrix (GradeIdx D (k + m₁))
    (HalfBandIdx D a (k + m₁)) ℂ} (hdeg₁ : Q₁.totalDegree ≤ m₁)
    (hlow : ∀ r < a, spectralOmega₁ u uHat Q₁ k r = 0)
    (hW : halfBandRowBlock (spectralOmega₁ u uHat Q₁) a (k + m₁) k =
      -evalSpectral Q₁ k (k + m₁) * C_row * A⁻¹) :
    colMat (polyVecMul Q₁ (mvoprPoly uHat) k) = (evalSpectral Q₁ k (k + m₁)).map C *
        quasiDetLast A (colMat ((mvoprPoly u).halfBand a (k + m₁))) C_row
          (colMat (mvoprPoly u (k + m₁))) ∧
      (∀ x, eval x Q₁ • colMat (mvoprEval uHat x k) = evalSpectral Q₁ k (k + m₁) *
        quasiDetLast A (colMat ((mvoprEval u x).halfBand a (k + m₁))) C_row
          (colMat (mvoprEval u x (k + m₁)))) ∧
      ∀ x, x ∉ zeroLocus Q₁ → colMat (mvoprEval uHat x k) = (eval x Q₁)⁻¹ •
        (evalSpectral Q₁ k (k + m₁) * quasiDetLast A (colMat ((mvoprEval u x).halfBand a
          (k + m₁))) C_row (colMat (mvoprEval u x (k + m₁)))) := by
  let B := colMat ((mvoprPoly u).halfBand a (k + m₁)); let D_m := colMat (mvoprPoly u (k + m₁))
  let Λ₁ : Matrix (GradeIdx D k) (GradeIdx D (k + m₁)) ℂ := evalSpectral Q₁ k (k + m₁)
  have hW' : halfBandRowBlock (spectralOmega₁ u uHat Q₁) a (k + m₁) k = -(Λ₁ * (C_row * A⁻¹)) := by
    change _ = -Λ₁ * C_row * A⁻¹ at hW; rw [hW, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  have hpoly : colMat (polyVecMul Q₁ (mvoprPoly uHat) k) =
      Λ₁.map C * quasiDetLast A B C_row D_m := Matrix.ext fun β ⟨⟩ ↦ by
    have hβ := congrFun (congrFun (spectralOmega₁_mulVec_mvopr u uHat Q₁).1 k) β
    rw [banded_mulVec_eq_halfBand_add (fun _ ↦ spectralOmega₁_eq_zero_of_gt u uHat hdeg₁) hlow β,
      (spectralOmega₁_top_superdiag u uHat hdeg₁ k).1, hW'] at hβ
    rw [colMat_apply, ← hβ]
    simp only [B, D_m, Λ₁, Matrix.mul_apply, Matrix.neg_apply, Matrix.map_apply, colMat_apply,
      quasiDetLast_apply, smul_eq_C_mul, map_neg, map_sum, map_mul, sub_eq_add_neg, mul_add,
      mul_neg, neg_mul, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]; rw [Finset.sum_comm]; exact add_comm _ _
  have heval (x : Fin D → ℂ) : eval x Q₁ • colMat (mvoprEval uHat x k) =
      evalSpectral Q₁ k (k + m₁) * quasiDetLast A (colMat ((mvoprEval u x).halfBand a (k + m₁)))
        C_row (colMat (mvoprEval u x (k + m₁))) := Matrix.ext fun α ⟨⟩ ↦ by
    simpa [B, D_m, Λ₁, Matrix.mul_apply, colMat_apply, quasiDetLast_apply, mvoprEval_apply,
      GradedBlockVec.halfBand_apply, smul_eq_C_mul, map_sum, map_sub] using
      congrArg (fun N ↦ eval x (N α ())) hpoly
  exact ⟨hpoly, heval, fun x hx ↦ by rw [← heval x, inv_smul_smul₀ (mt mem_zeroLocus_iff.mpr hx)]⟩
section CGUUnreduced
variable (huHat : IsQuasiDefiniteFunctional uHat) (hHat : uHat = polyMulFunctional Q₁ uCheck)
  (hdeg₁ : Q₁.totalDegree ≤ m₁) (hpts : ∀ j, pts j ∈ zeroLocus Q₁)
  (hpoised : IsPoisedCGUFull u uCheck m₁ k pts)
include huHat hHat hdeg₁ hpts hpoised
theorem halfBandRowBlock_spectralOmega₁_cgu_full :
    halfBandRowBlock (spectralOmega₁ u uHat Q₁) 0 (k + m₁) k = -evalSpectral Q₁ k (k + m₁) *
      cguFullRow u uCheck m₁ k pts * (cguFullSub u uCheck m₁ k pts)⁻¹ := by
  rw [← (spectralOmega₁_top_superdiag u uHat hdeg₁ k).1]
  exact halfBandRowBlock_eq_neg_mul_cguBandSub_inv
    (fun _ ↦ spectralOmega₁_eq_zero_of_gt u uHat hdeg₁) (fun _ hr ↦ absurd hr (Nat.not_lt_zero _))
    (fun l hl ↦ (spectralOmega₁_mul_geronimusR u huHat hHat).2.1 k l hl)
    (fun j ↦ by rw [(spectralOmega₁_mulVec_mvopr u uHat Q₁).2.2 (pts j) (hpts j)]; rfl) hpoised
/-- Theorem 3.1 (display 1, unreduced): quasideterminantal CGU formula for `P̂_{[k]}`. -/
theorem cgu_mvopr_full :
    colMat (polyVecMul Q₁ (mvoprPoly uHat) k) = (evalSpectral Q₁ k (k + m₁)).map C *
        quasiDetLast (cguFullSub u uCheck m₁ k pts) (colMat ((mvoprPoly u).halfBand 0 (k + m₁)))
          (cguFullRow u uCheck m₁ k pts) (colMat (mvoprPoly u (k + m₁))) ∧
      (∀ x, eval x Q₁ • colMat (mvoprEval uHat x k) = evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (cguFullSub u uCheck m₁ k pts) (colMat ((mvoprEval u x).halfBand 0 (k + m₁)))
          (cguFullRow u uCheck m₁ k pts) (colMat (mvoprEval u x (k + m₁)))) ∧
      ∀ x, x ∉ zeroLocus Q₁ → colMat (mvoprEval uHat x k) = (eval x Q₁)⁻¹ •
        (evalSpectral Q₁ k (k + m₁) * quasiDetLast (cguFullSub u uCheck m₁ k pts)
          (colMat ((mvoprEval u x).halfBand 0 (k + m₁))) (cguFullRow u uCheck m₁ k pts)
          (colMat (mvoprEval u x (k + m₁)))) :=
  cgu_mvopr_of_band hdeg₁ (fun _ hr ↦ absurd hr (Nat.not_lt_zero _))
    (halfBandRowBlock_spectralOmega₁_cgu_full huHat hHat hdeg₁ hpts hpoised)
/-- Theorem 3.1 (display 2, unreduced): quasideterminantal CGU formula for `Ĥ_{[k]}`. -/
theorem cgu_choleskyH_full : choleskyH uHat k k = evalSpectral Q₁ k (k + m₁) *
    quasiDetLast (cguFullSub u uCheck m₁ k pts) (halfBandColBlock (geronimusR u uCheck) 0 (k + m₁)
      k) (cguFullRow u uCheck m₁ k pts) (geronimusR u uCheck (k + m₁) k) := by
  have hd := (spectralOmega₁_mul_geronimusR u huHat hHat).2.2 k
  rw [banded_mul_eq_halfBandRowBlock_add (fun _ ↦ spectralOmega₁_eq_zero_of_gt u uHat hdeg₁)
    (fun _ hr ↦ absurd hr (Nat.not_lt_zero _)), (spectralOmega₁_top_superdiag u uHat hdeg₁ k).1]
    at hd
  exact mat_eq_mul_quasiDetLast
    (halfBandRowBlock_spectralOmega₁_cgu_full huHat hHat hdeg₁ hpts hpoised) hd.symm
end CGUUnreduced
section CGUReduced
variable (h : IsLinearSpectralTransform Q₁ Q₂ u uHat) (hu : IsQuasiDefiniteFunctional u)
  (huHat : IsQuasiDefiniteFunctional uHat) (hHat : uHat = polyMulFunctional Q₁ uCheck)
  (hdeg₁ : Q₁.totalDegree ≤ m₁) (hdeg₂ : Q₂.totalDegree ≤ m₂)
  (hpts : ∀ j, pts j ∈ zeroLocus Q₁) (hpoised : IsPoisedCGUReduced u uCheck m₁ m₂ k M pts)
include h hu huHat hHat hdeg₁ hdeg₂ hpts hpoised
theorem halfBandRowBlock_spectralOmega₁_cgu_reduced :
    halfBandRowBlock (spectralOmega₁ u uHat Q₁) (k - m₂) (k + m₁) k = -evalSpectral Q₁ k (k + m₁) *
      cguRedRow u uCheck m₁ m₂ k M pts * (cguRedSub u uCheck m₁ m₂ k M pts)⁻¹ := by
  have hb := (isBanded_spectralOmega h hu huHat hdeg₁ hdeg₂).1
  rw [← (spectralOmega₁_top_superdiag u uHat hdeg₁ k).1]
  exact halfBandRowBlock_eq_neg_mul_cguBandSub_inv (hb.1 k) (low_vanish_of_isBanded hb)
    (fun l hl ↦ (spectralOmega₁_mul_geronimusR u huHat hHat).2.1 k l hl)
    (fun j ↦ by rw [(spectralOmega₁_mulVec_mvopr u uHat Q₁).2.2 (pts j) (hpts j)]; rfl) hpoised
/-- Theorem 3.1 (display 3, reduced): quasideterminantal CGU formula for `P̂_{[k]}`. -/
theorem cgu_mvopr_reduced :
    colMat (polyVecMul Q₁ (mvoprPoly uHat) k) = (evalSpectral Q₁ k (k + m₁)).map C *
        quasiDetLast (cguRedSub u uCheck m₁ m₂ k M pts) (colMat ((mvoprPoly u).halfBand (k - m₂)
          (k + m₁))) (cguRedRow u uCheck m₁ m₂ k M pts) (colMat (mvoprPoly u (k + m₁))) ∧
      (∀ x, eval x Q₁ • colMat (mvoprEval uHat x k) = evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (cguRedSub u uCheck m₁ m₂ k M pts) (colMat ((mvoprEval u x).halfBand (k - m₂)
          (k + m₁))) (cguRedRow u uCheck m₁ m₂ k M pts) (colMat (mvoprEval u x (k + m₁)))) ∧
      ∀ x, x ∉ zeroLocus Q₁ → colMat (mvoprEval uHat x k) = (eval x Q₁)⁻¹ •
        (evalSpectral Q₁ k (k + m₁) * quasiDetLast (cguRedSub u uCheck m₁ m₂ k M pts)
          (colMat ((mvoprEval u x).halfBand (k - m₂) (k + m₁)))
          (cguRedRow u uCheck m₁ m₂ k M pts) (colMat (mvoprEval u x (k + m₁)))) :=
  cgu_mvopr_of_band hdeg₁
    (low_vanish_of_isBanded (isBanded_spectralOmega h hu huHat hdeg₁ hdeg₂).1)
    (halfBandRowBlock_spectralOmega₁_cgu_reduced h hu huHat hHat hdeg₁ hdeg₂ hpts hpoised)
/-- Theorem 3.1 (display 4, reduced, `m₂ ≤ k`): quasideterminantal CGU formula for
`Ĥ_{[k]} ((Q₂(Λ))_{[k - m₂],[k]})ᵀ`, with bottom-right block `0` when `1 ≤ m₁ + m₂`. -/
theorem cgu_choleskyH_mul_evalSpectral_reduced (hm₂k : m₂ ≤ k) :
    choleskyH uHat k k * (evalSpectral Q₂ (k - m₂) k)ᵀ = evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (cguRedSub u uCheck m₁ m₂ k M pts)
          (halfBandColBlock (choleskyH u) (k - m₂) (k + m₁) (k - m₂))
          (cguRedRow u uCheck m₁ m₂ k M pts) (choleskyH u (k + m₁) (k - m₂)) ∧
      (1 ≤ m₁ + m₂ → choleskyH uHat k k * (evalSpectral Q₂ (k - m₂) k)ᵀ =
        evalSpectral Q₁ k (k + m₁) * quasiDetLast (cguRedSub u uCheck m₁ m₂ k M pts)
          (halfBandColBlock (choleskyH u) (k - m₂) (k + m₁) (k - m₂))
          (cguRedRow u uCheck m₁ m₂ k M pts) 0) := by
  have hb := (isBanded_spectralOmega h hu huHat hdeg₁ hdeg₂).1
  have hsub := (spectralOmega₁_top_subdiag h hu huHat hdeg₂ (k - m₂)).1
  rw [Nat.sub_add_cancel hm₂k] at hsub
  have hd : (spectralOmega₁ u uHat Q₁).mul (choleskyH u) k (k - m₂) =
      choleskyH uHat k k * (evalSpectral Q₂ (k - m₂) k)ᵀ := by
    rw [mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u), hsub,
      Matrix.nonsing_inv_mul_cancel_right _ _ (hu.isUnit_choleskyH (k - m₂))]
  rw [banded_mul_eq_halfBandRowBlock_add (hb.1 k) (low_vanish_of_isBanded hb),
    (spectralOmega₁_top_superdiag u uHat hdeg₁ k).1] at hd
  have hgen := mat_eq_mul_quasiDetLast
    (halfBandRowBlock_spectralOmega₁_cgu_reduced h hu huHat hHat hdeg₁ hdeg₂ hpts hpoised) hd.symm
  exact ⟨hgen, fun _ ↦ by rwa [(isBlockDiag_choleskyH u) (k + m₁) (k - m₂) (by omega)] at hgen⟩
/-- Theorem 3.1 (display 5, reduced): quasideterminantal CGU formula for `Ĥ_{[k]}` with repaired
bottom-right block `geronimusR u uCheck (k + m₁) k`. -/
theorem cgu_choleskyH_reduced : choleskyH uHat k k = evalSpectral Q₁ k (k + m₁) *
    quasiDetLast (cguRedSub u uCheck m₁ m₂ k M pts)
      (halfBandColBlock (geronimusR u uCheck) (k - m₂) (k + m₁) k)
      (cguRedRow u uCheck m₁ m₂ k M pts) (geronimusR u uCheck (k + m₁) k) := by
  have hb := (isBanded_spectralOmega h hu huHat hdeg₁ hdeg₂).1
  have hd := (spectralOmega₁_mul_geronimusR u huHat hHat).2.2 k
  rw [banded_mul_eq_halfBandRowBlock_add (hb.1 k) (low_vanish_of_isBanded hb),
    (spectralOmega₁_top_superdiag u uHat hdeg₁ k).1] at hd
  exact mat_eq_mul_quasiDetLast
    (halfBandRowBlock_spectralOmega₁_cgu_reduced h hu huHat hHat hdeg₁ hdeg₂ hpts hpoised) hd.symm
end CGUReduced
end Papers.arxiv_1511_09129
