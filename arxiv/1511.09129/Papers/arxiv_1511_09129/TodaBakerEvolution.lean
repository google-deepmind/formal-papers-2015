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

public import Papers.arxiv_1511_09129.TodaWaveEvolution
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Integrable Toda Hierarchy: Baker and Adjoint Baker Evolutionary Linear Systems

This module formalizes the Baker and adjoint Baker evolutionary linear systems from Subsection 4.2
of Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for multivariate
orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`), under standard
Lean axioms.

## Main declarations

* `pderivBlockVec₁_baker₁`, `pderivBlockVec₂_baker₁`, `pderivBlockVec₁_adjBaker₂`,
  `pderivBlockVec₂_adjBaker₂`, `pderivBlockVec₁_baker₂`, `pderivBlockVec₂_baker₂`,
  `pderivBlockVec₁_adjBaker₁`, `pderivBlockVec₂_adjBaker₁`: evolutionary linear systems for the
  Baker and adjoint Baker functions `Ψ₁, Ψ₂, Ψ₁*, Ψ₂*`.

## Source correspondence

* `main.tex`, Subsection 4.2, Proposition 4.7
  (`\label{pro:integrable}`, lines 2137–2163).

## Formalization Notes

* Proposition 4.7 (`main.tex`, line 2147) omits two `*` superscripts in the adjoint Baker system:
  `∂Ψ₁*/∂t_{1,α} = -(B_{1,α})ᵀ Ψ₁` (missing `*` on RHS) and `∂Ψ₁/∂t_{2,α} = -(B_{2,α})ᵀ Ψ₁*`
  (missing `*` on LHS; line 2145 already states `∂Ψ₁/∂t_{2,α} = B_{2,α} Ψ₁`). Both equations
  govern `adjBaker₁` (`pderivBlockVec₁_adjBaker₁`, `pderivBlockVec₂_adjBaker₁`); see
  `Papers/arxiv-1511.09129/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Internal vector-matrix and series differentiation helpers -/

private theorem neg_mulVec_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ} (hA : A.IsRowFinite)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (v : GradedBlockVec D M) :
    (-A).mulVec v = -(A.mulVec v) := GradedBlockVec.ext fun k α ↦ by
  obtain ⟨N, hN⟩ := hA k
  have hAn : ∀ m, N ≤ m → (-A) k m = 0 := fun m hm ↦ by
    rw [GradedBlockMat.neg_apply, hN m hm, neg_zero]
  rw [GradedBlockVec.neg_apply, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish (-A) v hAn,
    GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A v hN, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [GradedBlockMat.neg_apply, Matrix.neg_apply, neg_smul]

private theorem mulVec_neg_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ} (hA : A.IsRowFinite)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (v : GradedBlockVec D M) :
    A.mulVec (-v) = -(A.mulVec v) := by
  have h1 : (-v : GradedBlockVec D M) = (-1 : ℂ) • v :=
    GradedBlockVec.ext fun _ _ ↦ (neg_one_smul ℂ _).symm
  have h2 : -(A.mulVec v) = (-1 : ℂ) • A.mulVec v :=
    GradedBlockVec.ext fun _ _ ↦ (neg_one_smul ℂ _).symm
  rw [h1, h2, GradedBlockMat.mulVec_smul_of_isRowFinite hA]

private theorem sub_mulVec_of_isRowFinite {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : GradedBlockVec D M) : (A - B).mulVec v = A.mulVec v - B.mulVec v := by
  have hBn : (-B).IsRowFinite := fun k ↦ by
    obtain ⟨N, hN⟩ := hB k
    exact ⟨N, fun m hm ↦ by rw [GradedBlockMat.neg_apply, hN m hm, neg_zero]⟩
  rw [sub_eq_add_neg, GradedBlockMat.add_mulVec_of_isRowFinite hA hBn,
    neg_mulVec_of_isRowFinite hB, sub_eq_add_neg]

private theorem deriv_mulVec_of_row_vanish {D : ℕ} {A : ℂ → GradedBlockMat D ℂ}
    {v : ℂ → GradedBlockVec D ℂ} {A' : GradedBlockMat D ℂ} {v' : GradedBlockVec D ℂ}
    {k N : ℕ} (hvan : ∀ s m, N ≤ m → A s k m = 0) (hvan' : ∀ m, N ≤ m → A' k m = 0)
    (hA : ∀ r < N, ∀ β γ, HasDerivAt (fun s ↦ A s k r β γ) (A' k r β γ) 0)
    (hv : ∀ r < N, ∀ γ, HasDerivAt (fun s ↦ v s r γ) (v' r γ) 0)
    (β : GradeIdx D k) :
    HasDerivAt (fun s ↦ (A s).mulVec (v s) k β)
      ((A'.mulVec (v 0) + (A 0).mulVec v') k β) 0 := by
  have hfn : (fun s ↦ (A s).mulVec (v s) k β) =
      fun s ↦ ∑ r ∈ Finset.range N, ∑ γ : GradeIdx D r, A s k r β γ * v s r γ :=
    funext fun s ↦ by
      rw [GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish (A s) (v s) (hvan s)]
      simp_rw [smul_eq_mul]
  rw [hfn, GradedBlockVec.add_apply,
    GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A' (v 0) hvan',
    GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish (A 0) v' (hvan 0)]
  simp_rw [smul_eq_mul]
  refine (HasDerivAt.fun_sum fun r hr ↦ HasDerivAt.fun_sum fun γ _ ↦
    (hA r (Finset.mem_range.mp hr) β γ).mul (hv r (Finset.mem_range.mp hr) γ)).congr_deriv ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_add_distrib

private theorem isRowFinite_transpose_zsMat₁ {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) : (zsMat₁ G t₁ t₂ α).transpose.IsRowFinite :=
  GradedBlockMat.isRowFinite_transpose_iff.mpr (isBanded_zsMat₁ G t₁ t₂ α).isColFinite

private theorem isRowFinite_transpose_zsMat₂ {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) : (zsMat₂ G t₁ t₂ α).transpose.IsRowFinite :=
  GradedBlockMat.isRowFinite_transpose_iff.mpr (isBanded_zsMat₂ G t₁ t₂ α).isColFinite

private theorem tsumVec_neg_eq {D : ℕ} (A : GradedBlockMat D ℂ) (v : GradedBlockVec D ℂ) :
    (-A).tsumVec v = -(A.tsumVec v) :=
  GradedBlockVec.ext fun k α ↦ by
    simp only [GradedBlockMat.tsumVec_apply, GradedBlockMat.neg_apply, Matrix.neg_apply,
      neg_mul, Finset.sum_neg_distrib, tsum_neg, GradedBlockVec.neg_apply]

/-! ### First Baker and second adjoint Baker evolutionary linear systems -/

private theorem hasDerivAt_baker₁_dir₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (z : Fin D → ℂ)
    (k : ℕ) (β : GradeIdx D k) :
    HasDerivAt (fun s : ℂ ↦ baker₁ G (Function.update t₁ α (t₁ α + s)) t₂ z k β)
      ((zsMat₁ G t₁ t₂ α).tsumVec (baker₁ G t₁ t₂ z) k β) 0 := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₁_todaS₁ G α t₁ t₂
  have hexp_fn : ∀ s : ℂ, baker₁ G (Function.update t₁ α (t₁ α + s)) t₂ z =
      (todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂).mulVec
        (Complex.exp (evalTimeSeries (Function.update t₁ α (t₁ α + s)) z) •
          monomialEvalVec z) := fun s ↦ by
    rw [baker₁_eq_exp_smul_todaEval₁ G (isEntireTime_update ht₁ α (t₁ α + s)) t₂ z,
      todaEval₁_def, todaPoly₁_def,
      evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite,
      evalPolyVec_monomialPolyVec,
      GradedBlockMat.mulVec_smul_of_isRowFinite (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite]
  have hv_hd : ∀ r (γ : GradeIdx D r), HasDerivAt (fun s : ℂ ↦
      (Complex.exp (evalTimeSeries (Function.update t₁ α (t₁ α + s)) z) •
        monomialEvalVec z) r γ)
      ((Complex.exp (evalTimeSeries t₁ z) •
        (spectralPow D α).mulVec (monomialEvalVec z)) r γ) 0 := fun r γ ↦ by
    have h1 := ((hasDerivAt_evalTimeSeries ht₁ α z).cexp).mul_const (monomialEvalVec z r γ)
    refine h1.congr_deriv ?_
    have hev : (spectralPow D α).mulVec (monomialEvalVec z) =
        MvPolynomial.eval z (MvPolynomial.monomial α (1 : ℂ)) • monomialEvalVec z := by
      have h := evalSpectral_mulVec_monomialEvalVec (MvPolynomial.monomial α (1 : ℂ)) z
      rwa [evalSpectral_monomial, one_smul] at h
    rw [update_add_zero, hev, GradedBlockVec.smul_apply, GradedBlockVec.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂)
    (v := fun s ↦ Complex.exp (evalTimeSeries (Function.update t₁ α (t₁ α + s)) z) •
      monomialEvalVec z)
    (A' := pderivBlockMat₁ α (todaS₁ G) t₁ t₂)
    (v' := Complex.exp (evalTimeSeries t₁ z) • (spectralPow D α).mulVec (monomialEvalVec z))
    (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
    (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_todaS₁₁ hG ht₁ ht₂ hqd α k r β' γ').hasDerivAt)
    (fun r _ γ' ↦ hv_hd r γ') β
  simp_rw [← hexp_fn] at hhd
  rw [update_add_zero] at hhd
  refine hhd.congr_deriv ?_
  have hB := isBanded_zsMat₁ G t₁ t₂ α
  have hsp := isBanded_spectralPow D α
  have hP₁ : Complex.exp (evalTimeSeries t₁ z) • (todaS₁ G t₁ t₂).mulVec (monomialEvalVec z) =
      baker₁ G t₁ t₂ z := by
    rw [baker₁_eq_exp_smul_todaEval₁ G ht₁ t₂ z, todaEval₁_def, todaPoly₁_def,
      evalPolyVec_mulVec_of_isRowFinite hS₁.1.isRowFinite, evalPolyVec_monomialPolyVec]
  rw [GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hB.isRowFinite,
    GradedBlockMat.mulVec_smul_of_isRowFinite hS₁.1.isRowFinite,
    GradedBlockMat.mulVec_smul_of_isRowFinite hdS₁.isLowerTriangular.isRowFinite,
    ← smul_add,
    ← GradedBlockMat.mulVec_mulVec hS₁.1.isRowFinite hsp.isRowFinite,
    ← GradedBlockMat.add_mulVec_of_isRowFinite hdS₁.isLowerTriangular.isRowFinite
      (hS₁.1.isRowFinite.mul hsp.isRowFinite),
    pderivBlockMat₁_todaS₁_add_mul_spectralPow hG ht₁ ht₂ hqd α,
    GradedBlockMat.mulVec_mulVec hB.isRowFinite hS₁.1.isRowFinite,
    ← GradedBlockMat.mulVec_smul_of_isRowFinite hB.isRowFinite, hP₁]

/-- First-time Baker evolutionary linear system `∂Ψ₁(t, z)/∂t_{1,α} = B_{1,α}(t) Ψ₁(t, z)`. -/
theorem pderivBlockVec₁_baker₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    pderivBlockVec₁ α (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ =
      (zsMat₁ G t₁ t₂ α).tsumVec (baker₁ G t₁ t₂ z) :=
  GradedBlockVec.ext fun k β ↦ (hasDerivAt_baker₁_dir₁ hG ht₁ ht₂ hqd α z k β).deriv

/-- Second-time Baker evolutionary linear system `∂Ψ₁(t, z)/∂t_{2,α} = B_{2,α}(t) Ψ₁(t, z)`. -/
theorem pderivBlockVec₂_baker₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    pderivBlockVec₂ α (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ =
      (zsMat₂ G t₁ t₂ α).tsumVec (baker₁ G t₁ t₂ z) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₂_todaS₁ G α t₁ t₂
  have hB := isBanded_zsMat₂ G t₁ t₂ α
  refine GradedBlockVec.ext fun k β ↦ ?_
  have hexp_fn : ∀ s : ℂ, baker₁ G t₁ (Function.update t₂ α (t₂ α + s)) z =
      (todaS₁ G t₁ (Function.update t₂ α (t₂ α + s))).mulVec
        (Complex.exp (evalTimeSeries t₁ z) • monomialEvalVec z) := fun s ↦ by
    rw [baker₁_eq_exp_smul_todaEval₁ G ht₁ (Function.update t₂ α (t₂ α + s)) z,
      todaEval₁_def, todaPoly₁_def,
      evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite,
      evalPolyVec_monomialPolyVec,
      GradedBlockMat.mulVec_smul_of_isRowFinite (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite]
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)))
    (v := fun _ ↦ Complex.exp (evalTimeSeries t₁ z) • monomialEvalVec z)
    (A' := pderivBlockMat₂ α (todaS₁ G) t₁ t₂) (v' := 0)
    (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
    (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd α k r β' γ').hasDerivAt)
    (fun r _ γ' ↦ hasDerivAt_const (0 : ℂ) _) β
  simp_rw [← hexp_fn] at hhd
  rw [update_add_zero, GradedBlockMat.mulVec_zero, add_zero] at hhd
  have hrhs : ((zsMat₂ G t₁ t₂ α).mul (todaS₁ G t₁ t₂)).mulVec
      (Complex.exp (evalTimeSeries t₁ z) • monomialEvalVec z) =
      (zsMat₂ G t₁ t₂ α).mulVec (baker₁ G t₁ t₂ z) := by
    rw [GradedBlockMat.mulVec_mulVec hB.isRowFinite hS₁.1.isRowFinite,
      baker₁_eq_exp_smul_todaEval₁ G ht₁ t₂ z, todaEval₁_def, todaPoly₁_def,
      evalPolyVec_mulVec_of_isRowFinite hS₁.1.isRowFinite, evalPolyVec_monomialPolyVec,
      GradedBlockMat.mulVec_smul_of_isRowFinite hS₁.1.isRowFinite]
  rw [pderivBlockVec₂_apply, hhd.deriv,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hB.isRowFinite,
    pderivBlockMat₂_todaS₁_eq hG ht₁ ht₂ hqd α, hrhs]

private theorem pderivBlockMat₁_tildeS₂Inv_transpose_eq {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂ =
      -((zsMat₁ G t₁ t₂ α).transpose.mul (tildeS₂Inv G t₁ t₂).transpose) := by
  have heq : pderivBlockMat₁ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂ =
      (pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂).transpose := rfl
  rw [heq, pderivBlockMat₁_tildeS₂Inv_eq hG ht₁ ht₂ hqd α, GradedBlockMat.transpose_neg,
    GradedBlockMat.transpose_mul]

private theorem pderivBlockMat₂_tildeS₂Inv_transpose_sub_spectralPow {D : ℕ}
    {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂ -
        (tildeS₂Inv G t₁ t₂).transpose.mul (spectralPow D α) =
      -((zsMat₂ G t₁ t₂ α).transpose.mul (tildeS₂Inv G t₁ t₂).transpose) := by
  have heq : pderivBlockMat₂ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂ -
      (tildeS₂Inv G t₁ t₂).transpose.mul (spectralPow D α) =
      (pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂ -
        (spectralPow D α).transpose.mul (tildeS₂Inv G t₁ t₂)).transpose := by
    rw [GradedBlockMat.transpose_sub, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose]; rfl
  rw [heq, pderivBlockMat₂_tildeS₂Inv_sub_spectralPow_transpose hG ht₁ ht₂ hqd α,
    GradedBlockMat.transpose_neg, GradedBlockMat.transpose_mul]

private theorem adjBaker₂_eq_tildeS₂Inv_transpose_mulVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ : TimeSeq D) {t₂ : TimeSeq D} (ht₂ : IsEntireTime t₂) (z : Fin D → ℂ) :
    adjBaker₂ G t₁ t₂ z = (tildeS₂Inv G t₁ t₂).transpose.mulVec
      (Complex.exp (-evalTimeSeries t₂ z) • monomialEvalVec z) := by
  have hS₂ := isLowerUnitriangular_todaS₂ G t₁ t₂
  have hHi := (GradedBlockMat.isBlockDiag_blockDiagInv (todaH G t₁ t₂)).isUpperTriangular
  have hU₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr
    (isUpperTriangular_tildeS₂Inv G t₁ t₂).isColFinite
  rw [adjBaker₂_eq_exp_smul_todaEval₂ G t₁ ht₂ z, todaEval₂_def, todaPoly₂_def,
    evalPolyVec_mulVec_of_isRowFinite hS₂.1.isRowFinite, evalPolyVec_monomialPolyVec,
    ← GradedBlockMat.mulVec_mulVec (GradedBlockMat.isRowFinite_transpose_iff.mpr hHi.isColFinite)
      hS₂.1.isRowFinite,
    ← GradedBlockMat.transpose_transpose (todaS₂ G t₁ t₂), ← GradedBlockMat.transpose_mul,
    ← tildeS₂Inv_def, GradedBlockMat.mulVec_smul_of_isRowFinite hU₂iT]

/-- First-time adjoint Baker evolutionary linear system
`∂Ψ₂*(t, z)/∂t_{1,α} = -(B_{1,α}(t))ᵀ Ψ₂*(t, z)`. -/
theorem pderivBlockVec₁_adjBaker₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    pderivBlockVec₁ α (fun s₁ s₂ ↦ adjBaker₂ G s₁ s₂ z) t₁ t₂ =
      (-(zsMat₁ G t₁ t₂ α).transpose).tsumVec (adjBaker₂ G t₁ t₂ z) := by
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hU₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr hU₂i.isColFinite
  have hdU₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr
    (isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂).isColFinite
  have hBT := isRowFinite_transpose_zsMat₁ G t₁ t₂ α
  refine GradedBlockVec.ext fun k β ↦ ?_
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ (tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂).transpose)
    (v := fun _ ↦ Complex.exp (-evalTimeSeries t₂ z) • monomialEvalVec z)
    (A' := pderivBlockMat₁ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂) (v' := 0)
    (fun s m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv _ _ _)) k m (by omega))
    (fun m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂)) k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd α r k γ' β').hasDerivAt)
    (fun r _ γ' ↦ hasDerivAt_const (0 : ℂ) _) β
  simp_rw [← adjBaker₂_eq_tildeS₂Inv_transpose_mulVec G _ ht₂ z] at hhd
  rw [update_add_zero, GradedBlockMat.mulVec_zero, add_zero] at hhd
  rw [pderivBlockVec₁_apply, hhd.deriv, tsumVec_neg_eq,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hBT,
    pderivBlockMat₁_tildeS₂Inv_transpose_eq hG ht₁ ht₂ hqd α,
    neg_mulVec_of_isRowFinite (hBT.mul hU₂iT), GradedBlockMat.mulVec_mulVec hBT hU₂iT,
    ← adjBaker₂_eq_tildeS₂Inv_transpose_mulVec G t₁ ht₂ z]

/-- Second-time adjoint Baker evolutionary linear system
`∂Ψ₂*(t, z)/∂t_{2,α} = -(B_{2,α}(t))ᵀ Ψ₂*(t, z)`. -/
theorem pderivBlockVec₂_adjBaker₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    pderivBlockVec₂ α (fun s₁ s₂ ↦ adjBaker₂ G s₁ s₂ z) t₁ t₂ =
      (-(zsMat₂ G t₁ t₂ α).transpose).tsumVec (adjBaker₂ G t₁ t₂ z) := by
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hU₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr hU₂i.isColFinite
  have hdU₂iT :
      (pderivBlockMat₂ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂).IsRowFinite :=
    GradedBlockMat.isRowFinite_transpose_iff.mpr
      (isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂).isColFinite
  have hBT := isRowFinite_transpose_zsMat₂ G t₁ t₂ α
  have hsp := isBanded_spectralPow D α
  refine GradedBlockVec.ext fun k β ↦ ?_
  have hv_hd : ∀ r (γ : GradeIdx D r), HasDerivAt (fun s : ℂ ↦
      (Complex.exp (-evalTimeSeries (Function.update t₂ α (t₂ α + s)) z) •
        monomialEvalVec z) r γ)
      ((-(Complex.exp (-evalTimeSeries t₂ z) •
        (spectralPow D α).mulVec (monomialEvalVec z))) r γ) 0 := fun r γ ↦ by
    have h1 := ((hasDerivAt_evalTimeSeries ht₂ α z).neg.cexp).mul_const (monomialEvalVec z r γ)
    dsimp only [Pi.neg_apply] at h1
    rw [update_add_zero] at h1
    refine h1.congr_deriv ?_
    have hev : (spectralPow D α).mulVec (monomialEvalVec z) =
        MvPolynomial.eval z (MvPolynomial.monomial α (1 : ℂ)) • monomialEvalVec z := by
      have h := evalSpectral_mulVec_monomialEvalVec (MvPolynomial.monomial α (1 : ℂ)) z
      rwa [evalSpectral_monomial, one_smul] at h
    rw [hev, GradedBlockVec.neg_apply, GradedBlockVec.smul_apply,
      GradedBlockVec.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ (tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s))).transpose)
    (v := fun s ↦ Complex.exp (-evalTimeSeries (Function.update t₂ α (t₂ α + s)) z) •
      monomialEvalVec z)
    (A' := pderivBlockMat₂ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂)
    (v' := -(Complex.exp (-evalTimeSeries t₂ z) • (spectralPow D α).mulVec (monomialEvalVec z)))
    (fun s m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv _ _ _)) k m (by omega))
    (fun m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂)) k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_tildeS₂Inv₂ hG ht₁ ht₂ hqd α r k γ' β').hasDerivAt)
    (fun r _ γ' ↦ hv_hd r γ') β
  have hexp_fn : ∀ s : ℂ, adjBaker₂ G t₁ (Function.update t₂ α (t₂ α + s)) z =
      (tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s))).transpose.mulVec
        (Complex.exp (-evalTimeSeries (Function.update t₂ α (t₂ α + s)) z) •
          monomialEvalVec z) := fun s ↦
    adjBaker₂_eq_tildeS₂Inv_transpose_mulVec G t₁ (isEntireTime_update ht₂ α (t₂ α + s)) z
  simp_rw [← hexp_fn] at hhd
  rw [update_add_zero] at hhd
  rw [pderivBlockVec₂_apply, hhd.deriv, tsumVec_neg_eq,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hBT,
    mulVec_neg_of_isRowFinite hU₂iT, GradedBlockMat.mulVec_smul_of_isRowFinite hU₂iT,
    GradedBlockMat.mulVec_smul_of_isRowFinite hdU₂iT, ← smul_neg, ← smul_add,
    ← GradedBlockMat.mulVec_mulVec hU₂iT hsp.isRowFinite, ← sub_eq_add_neg,
    ← sub_mulVec_of_isRowFinite hdU₂iT (hU₂iT.mul hsp.isRowFinite),
    pderivBlockMat₂_tildeS₂Inv_transpose_sub_spectralPow hG ht₁ ht₂ hqd α,
    neg_mulVec_of_isRowFinite (hBT.mul hU₂iT), GradedBlockMat.mulVec_mulVec hBT hU₂iT,
    smul_neg, ← GradedBlockMat.mulVec_smul_of_isRowFinite hBT,
    ← GradedBlockMat.mulVec_smul_of_isRowFinite hU₂iT,
    ← adjBaker₂_eq_tildeS₂Inv_transpose_mulVec G t₁ ht₂ z]

/-! ### Exterior convergence, series differentiation, and second Baker / first adjoint Baker -/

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

private theorem norm_monomialStarVec_le_of_exterior {D : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, R₀ < ‖z i‖) (l : ℕ) (β : GradeIdx D l) :
    ‖monomialStarVec z l β‖ ≤ R₀⁻¹ ^ D * R₀⁻¹ ^ l := by
  have hp : (∏ i : Fin D, (R₀⁻¹ * R₀⁻¹ ^ β.val i)) = R₀⁻¹ ^ D * R₀⁻¹ ^ l := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Finset.prod_pow_eq_pow_sum, β.sum_val]
  have hstar : monomialStarVec z l β = ∏ i : Fin D, z i ^ (-(β.val i : ℤ) - 1) := by
    change (∏ i : Fin D, (z i)⁻¹) * monomialEvalVec (fun i ↦ (z i)⁻¹) l β = _
    rw [monomialEvalVec_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hexp : (-(β.val i : ℤ) - 1) = -((β.val i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, inv_pow]
  rw [hstar, norm_prod, ← hp]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have hinv_le : ‖z i‖⁻¹ ≤ R₀⁻¹ := inv_anti₀ hR₀ (hz i).le
  have hexp : (-(β.val i : ℤ) - 1) = -((β.val i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [norm_zpow, hexp, zpow_neg, zpow_natCast, pow_succ, mul_inv_rev, ← inv_pow]
  exact mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hinv_le _) (by positivity)
    (by positivity)

private theorem expBounded_tsumVec_monomialStarVec_bound' {D : ℕ} {M : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbM : ∀ m l γ β, ‖M m l γ β‖ ≤ C * R ^ (m + l))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖)
    (m : ℕ) (γ : GradeIdx D m) :
    (Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖) ∧
    ‖M.tsumVec (monomialStarVec z) m γ‖ ≤
      (2 * C * (2 * (2 : ℝ) ^ D * R)⁻¹ ^ D) * R ^ m := by
  let R₀ := 2 * (2 : ℝ) ^ D * R
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR0 : 0 ≤ R := by linarith
  have hhalf : (2 : ℝ) ^ D * R * R₀⁻¹ = 2⁻¹ := by
    have hne : (2 : ℝ) ^ D * R ≠ 0 := by positivity
    dsimp only [R₀]; field_simp
  have hrow : ∀ l : ℕ, (∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖) ≤
      (C * R₀⁻¹ ^ D * R ^ m) * (2⁻¹ : ℝ) ^ l := fun l ↦ by
    have hcard : (Fintype.card (GradeIdx D l) : ℝ) ≤ ((2 : ℝ) ^ D) ^ l := by
      exact_mod_cast card_gradeIdx_le_two_pow D l
    calc ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖
        ≤ ∑ _ : GradeIdx D l, (C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l) :=
          Finset.sum_le_sum fun β _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hbM m l γ β)
              (norm_monomialStarVec_le_of_exterior hR₀ hz l β) (norm_nonneg _) (by positivity)
      _ ≤ ((2 : ℝ) ^ D) ^ l * ((C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C * R₀⁻¹ ^ D * R ^ m) * (((2 : ℝ) ^ D * R * R₀⁻¹) ^ l) := by
          rw [pow_add, mul_pow, mul_pow]; ring
      _ = _ := by rw [hhalf]
  have hsum_norm : Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hrow
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hsum_c : Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β :=
    Summable.of_norm_bounded hsum_norm fun _ ↦ norm_sum_le _ _
  refine ⟨hsum_norm, ?_⟩
  rw [GradedBlockMat.tsumVec_apply]
  calc ‖∑' l : ℕ, ∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β‖
      ≤ ∑' l : ℕ, ‖∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β‖ :=
        norm_tsum_le_tsum_norm hsum_c.norm
    _ ≤ ∑' l : ℕ, ∑ β : GradeIdx D l, ‖M m l γ β * monomialStarVec z l β‖ :=
        hsum_c.norm.tsum_le_tsum (fun _ ↦ norm_sum_le _ _) hsum_norm
    _ ≤ ∑' l : ℕ, (C * R₀⁻¹ ^ D * R ^ m) * (2⁻¹ : ℝ) ^ l :=
        hsum_norm.tsum_le_tsum hrow
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    _ = (C * R₀⁻¹ ^ D * R ^ m) * (1 - (2⁻¹ : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (2 * C * R₀⁻¹ ^ D) * R ^ m := by norm_num; ring

private theorem tsumVec_mul_monomialStarVec' {D : ℕ} {A M : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbM : ∀ m l γ β, ‖M m l γ β‖ ≤ C * R ^ (m + l))
    {k : ℕ} {α : GradeIdx D k}
    (hA : ∀ α' : GradeIdx D k, Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖A k m α' γ‖) * R ^ m)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) :
    (A.mul M).tsumVec (monomialStarVec z) k α =
      A.tsumVec (M.tsumVec (monomialStarVec z)) k α := by
  let R₀ := 2 * (2 : ℝ) ^ D * R
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  have hR0 : 0 ≤ R := by linarith
  have hhalf : (2 : ℝ) ^ D * R * R₀⁻¹ = 2⁻¹ := by
    have hne : (2 : ℝ) ^ D * R ≠ 0 := by positivity
    dsimp only [R₀]; field_simp
  let f : ℕ → ℕ → ℂ := fun m l ↦ ∑ γ : GradeIdx D m, ∑ β : GradeIdx D l,
    A k m α γ * M m l γ β * monomialStarVec z l β
  let g : ℕ → ℕ → ℝ := fun m l ↦
    (C * R₀⁻¹ ^ D) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) * (2⁻¹ : ℝ) ^ l
  have hgnn : ∀ m l, 0 ≤ g m l := fun _ _ ↦ by dsimp only [g]; positivity
  have hfg : ∀ m l, ‖f m l‖ ≤ g m l := fun m l ↦ by
    have hcard : (Fintype.card (GradeIdx D l) : ℝ) ≤ ((2 : ℝ) ^ D) ^ l := by
      exact_mod_cast card_gradeIdx_le_two_pow D l
    dsimp only [f, g]
    calc ‖∑ γ : GradeIdx D m, ∑ β : GradeIdx D l, A k m α γ * M m l γ β * monomialStarVec z l β‖
        ≤ ∑ γ : GradeIdx D m, ∑ _ : GradeIdx D l,
            ‖A k m α γ‖ * (C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun β _ ↦ by
              rw [norm_mul, norm_mul]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hbM m l γ β) (norm_nonneg _))
                (norm_monomialStarVec_le_of_exterior hR₀ hz l β) (norm_nonneg _) (by positivity)))
      _ = (∑ γ : GradeIdx D m, ‖A k m α γ‖) *
            ((Fintype.card (GradeIdx D l) : ℝ) * ((C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l))) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ ↦ by ring
      _ ≤ (∑ γ : GradeIdx D m, ‖A k m α γ‖) *
            (((2 : ℝ) ^ D) ^ l * ((C * R ^ (m + l)) * (R₀⁻¹ ^ D * R₀⁻¹ ^ l))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (C * R₀⁻¹ ^ D) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) *
            (((2 : ℝ) ^ D * R * R₀⁻¹) ^ l) := by
          rw [pow_add, mul_pow, mul_pow]; ring
      _ = _ := by rw [hhalf]
  have hg_row : ∀ m, Summable (g m) := fun _ ↦
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg_outer : Summable fun m ↦ ∑' l, g m l := by
    have heq : (fun m ↦ ∑' l, g m l) = fun m ↦
        (2 * C * R₀⁻¹ ^ D) * ((∑ γ : GradeIdx D m, ‖A k m α γ‖) * R ^ m) := by
      ext m; dsimp only [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    rw [heq]; exact (hA α).mul_left _
  obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le hgnn hfg hg_row hg_outer
  have hAM_mat : ∀ l : ℕ, Summable fun m : ℕ ↦ A k m * M m l := fun l ↦
    Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦
      Summable.of_norm_bounded ((hA α').mul_left (C * R ^ l)) fun m ↦ by
        rw [Matrix.mul_apply]
        calc ‖∑ γ : GradeIdx D m, A k m α' γ * M m l γ β'‖
            ≤ ∑ γ : GradeIdx D m, ‖A k m α' γ‖ * (C * R ^ (m + l)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbM m l γ β') (norm_nonneg _))
          _ = (C * R ^ l) * ((∑ γ : GradeIdx D m, ‖A k m α' γ‖) * R ^ m) := by
              rw [← Finset.sum_mul, pow_add]; ring
  have hL_eq : (A.mul M).tsumVec (monomialStarVec z) k α = ∑' l, ∑' m, f m l := by
    rw [GradedBlockMat.tsumVec_apply]
    refine tsum_congr fun l ↦ ?_
    have h1 : ∀ β : GradeIdx D l, (A.mul M) k l α β * monomialStarVec z l β =
        ∑' m : ℕ, ∑ γ : GradeIdx D m, A k m α γ * M m l γ β * monomialStarVec z l β := fun β ↦ by
      rw [GradedBlockMat.mul_def, matrix_tsum_apply' (hAM_mat l) α β, ← tsum_mul_right]
      exact tsum_congr fun m ↦ by rw [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [h1]
    rw [← Summable.tsum_finsetSum fun β _ ↦
      ((Pi.summable.mp (Pi.summable.mp (hAM_mat l) α) β).mul_right
        (monomialStarVec z l β)).congr fun m ↦ by rw [Matrix.mul_apply, Finset.sum_mul]]
    exact tsum_congr fun m ↦ Finset.sum_comm
  have hR_eq : A.tsumVec (M.tsumVec (monomialStarVec z)) k α = ∑' m, ∑' l, f m l := by
    rw [GradedBlockMat.tsumVec_apply]
    refine tsum_congr fun m ↦ ?_
    have hsum_l : ∀ γ : GradeIdx D m,
        Summable fun l : ℕ ↦ ∑ β : GradeIdx D l, M m l γ β * monomialStarVec z l β := fun γ ↦
      Summable.of_norm_bounded (expBounded_tsumVec_monomialStarVec_bound' hC hR hbM hz m γ).1
        fun _ ↦ norm_sum_le _ _
    have h1 : (∑ γ : GradeIdx D m, A k m α γ * M.tsumVec (monomialStarVec z) m γ) =
        ∑ γ : GradeIdx D m, ∑' l : ℕ, ∑ β : GradeIdx D l,
          A k m α γ * M m l γ β * monomialStarVec z l β := Finset.sum_congr rfl fun γ _ ↦ by
      rw [GradedBlockMat.tsumVec_apply, ← tsum_mul_left]
      exact tsum_congr fun l ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ (mul_assoc _ _ _).symm
    rw [h1, ← Summable.tsum_finsetSum fun γ _ ↦
      ((hsum_l γ).mul_left (A k m α γ)).congr fun l ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ (mul_assoc _ _ _).symm]
  exact hL_eq.trans (hcomm.trans hR_eq.symm)

private theorem hasDerivAt_tsum_of_ball {α : Type*} {u : α → ℝ} {g g' : α → ℂ → ℂ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hu : Summable u)
    (hg : ∀ n : α, ∀ y ∈ Metric.ball (0 : ℂ) r₀, HasDerivAt (g n) (g' n y) y)
    (hg' : ∀ n : α, ∀ y ∈ Metric.ball (0 : ℂ) r₀, ‖g' n y‖ ≤ u n)
    (hg0 : Summable fun n ↦ g n 0) :
    HasDerivAt (fun y ↦ ∑' n : α, g n y) (∑' n : α, g' n 0) 0 :=
  hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball (0 : ℂ) r₀).isPreconnected
    hg hg' (Metric.mem_ball_self hr₀) hg0 (Metric.mem_ball_self hr₀)

private theorem hasDerivAt_vacuumWave_stepTime_single {D : ℕ} (t : TimeSeq D) (α : Fin D →₀ ℕ)
    (s : ℂ) (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    HasDerivAt (fun y : ℂ ↦ vacuumWave (Function.update t α (t α + y)) k l β γ)
      (((spectralPow D α).mul (vacuumWave (Function.update t α (t α + s)))) k l β γ) s := by
  have hfn : (fun y : ℂ ↦ vacuumWave (Function.update t α (t α + y)) k l β γ) =ᶠ[𝓝 s]
      fun y : ℂ ↦ vacuumWave (Function.update (Function.update t α (t α + s)) α
        ((Function.update t α (t α + s)) α + (y - s))) k l β γ := by
    refine Filter.Eventually.of_forall fun y ↦ congrArg (fun u ↦ vacuumWave u k l β γ)
      (funext fun ξ ↦ ?_)
    by_cases h : ξ = α <;> simp [h]
  have hd := (hasDerivAt_vacuumWave (Function.update t α (t α + s)) α k l β γ).comp_of_eq s
    ((hasDerivAt_id s).sub_const s) (by simp)
  simpa using hd.congr_of_eventuallyEq hfn

private theorem hasDerivAt_tsumVec_of_unif {D : ℕ}
    {M : ℂ → GradedBlockMat D ℂ} {M' : ℂ → GradedBlockMat D ℂ}
    {w : GradedBlockVec D ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hM_hd : ∀ (s : ℂ) (m : ℕ) (k : ℕ) (α : GradeIdx D k) (β : GradeIdx D m),
      ‖s‖ < r₀ → HasDerivAt (fun y : ℂ ↦ M y k m α β) (M' s k m α β) s)
    (k : ℕ) (α : GradeIdx D k)
    (hmaj : ∃ u : ℕ → ℝ, Summable u ∧
      (∀ (s : ℂ) (m : ℕ), ‖s‖ < r₀ →
        (∑ β : GradeIdx D m, ‖M' s k m α β * w m β‖) ≤ u m))
    (hm0 : Summable fun m : ℕ ↦ ∑ β : GradeIdx D m, M 0 k m α β * w m β) :
    HasDerivAt (fun y : ℂ ↦ (M y).tsumVec w k α) ((M' 0).tsumVec w k α) 0 := by
  obtain ⟨u, hu_sum, hu_b⟩ := hmaj
  let g : ℕ → ℂ → ℂ := fun m y ↦ ∑ β : GradeIdx D m, M y k m α β * w m β
  let g' : ℕ → ℂ → ℂ := fun m y ↦ ∑ β : GradeIdx D m, M' y k m α β * w m β
  have hg : ∀ m : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r₀, HasDerivAt (g m) (g' m y) y :=
    fun m y hy ↦ HasDerivAt.fun_sum fun β _ ↦
      (hM_hd y m k α β (by simpa only [Metric.mem_ball, dist_zero_right] using hy)).mul_const
        (w m β)
  have hg' : ∀ m : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) r₀, ‖g' m y‖ ≤ u m := fun m y hy ↦
    (norm_sum_le _ _).trans
      (hu_b y m (by simpa only [Metric.mem_ball, dist_zero_right] using hy))
  simpa only [g, g', GradedBlockMat.tsumVec_apply] using
    hasDerivAt_tsum_of_ball hr₀ hu_sum hg hg' hm0

private noncomputable def genCoeffReal {D : ℕ} (u : (Fin D →₀ ℕ) → ℝ) :
    ℕ → (Fin D →₀ ℕ) → ℝ
  | 0, γ => if γ = 0 then 1 else 0
  | n + 1, γ => ∑ δ ∈ Finset.Iio γ, genCoeffReal u n δ * u (γ - δ)

private theorem genCoeffReal_nonneg {D : ℕ} {u : (Fin D →₀ ℕ) → ℝ} (hu0 : ∀ γ, 0 ≤ u γ) :
    ∀ (n : ℕ) (γ : Fin D →₀ ℕ), 0 ≤ genCoeffReal u n γ
  | 0, γ => by dsimp only [genCoeffReal]; split_ifs <;> positivity
  | n + 1, γ => Finset.sum_nonneg fun δ _ ↦ mul_nonneg (genCoeffReal_nonneg hu0 n δ) (hu0 _)

private theorem norm_genCoeff_le {D : ℕ} (t : TimeSeq D) {u : (Fin D →₀ ℕ) → ℝ}
    (hu0 : ∀ γ, 0 ≤ u γ) (hu : ∀ γ, ‖t γ‖ ≤ u γ) :
    ∀ (n : ℕ) (γ : Fin D →₀ ℕ), ‖genCoeff t n γ‖ ≤ genCoeffReal u n γ
  | 0, γ => by rw [genCoeff_zero]; dsimp only [genCoeffReal]; split_ifs <;> simp
  | n + 1, γ => by
    rw [genCoeff_succ]; dsimp only [genCoeffReal]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
      rw [norm_mul]; exact mul_le_mul (norm_genCoeff_le t hu0 hu n δ) (hu _) (norm_nonneg _)
        (genCoeffReal_nonneg hu0 n δ))

private theorem norm_vacuumWave_update_le {D : ℕ} (t : TimeSeq D) (α : Fin D →₀ ℕ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {s : ℂ} (hs : ‖s‖ ≤ r₀) (k l : ℕ)
    (β : GradeIdx D k) (γ : GradeIdx D l) :
    ‖vacuumWave (Function.update t α (t α + s)) k l β γ‖ ≤
      ‖vacuumWave (D := D) (fun ξ ↦ ((‖t ξ‖ + if ξ = α then r₀ else 0 : ℝ) : ℂ)) k l β γ‖ := by
  let u : (Fin D →₀ ℕ) → ℝ := fun ξ ↦ ‖t ξ‖ + if ξ = α then r₀ else 0
  have hu0 : ∀ ξ, 0 ≤ u ξ := fun ξ ↦ by dsimp only [u]; split_ifs <;> positivity
  have hu : ∀ ξ, ‖Function.update t α (t α + s) ξ‖ ≤ u ξ := fun ξ ↦ by
    dsimp only [u]; by_cases h : ξ = α
    · subst h; rw [Function.update_self, ite_eq_left rfl]; exact (norm_add_le _ _).trans (by gcongr)
    · rw [Function.update_of_ne h, ite_eq_right h, add_zero]
  have hgc : ∀ (n : ℕ) (δ : Fin D →₀ ℕ),
      genCoeff (fun ξ ↦ (u ξ : ℂ)) n δ = (genCoeffReal u n δ : ℂ) := by
    intro n; induction n with
    | zero => intro δ; rw [genCoeff_zero]; dsimp only [genCoeffReal]; split_ifs <;> simp
    | succ n ih =>
      intro δ; rw [genCoeff_succ]; dsimp only [genCoeffReal]
      rw [Finset.sum_congr rfl fun η _ ↦ by rw [ih η, ← Complex.ofReal_mul]]
      exact (Complex.ofReal_sum _ _).symm
  rw [vacuumWave_apply, vacuumWave_apply]
  by_cases hle : β.val ≤ γ.val
  · rw [ite_eq_left hle, ite_eq_left hle, waveCoeff_def, waveCoeff_def, norm_mul, norm_mul,
      Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re]
    have hrhs : ‖∑ n ∈ Finset.range ((γ.val - β.val).degree + 1),
          (n.factorial : ℂ)⁻¹ * genCoeff (fun ξ ↦ (u ξ : ℂ)) n (γ.val - β.val)‖ =
        ∑ n ∈ Finset.range ((γ.val - β.val).degree + 1),
          (n.factorial : ℝ)⁻¹ * genCoeffReal u n (γ.val - β.val) := by
      have hcast : (∑ n ∈ Finset.range ((γ.val - β.val).degree + 1),
            (n.factorial : ℂ)⁻¹ * genCoeff (fun ξ ↦ (u ξ : ℂ)) n (γ.val - β.val)) =
          ((∑ n ∈ Finset.range ((γ.val - β.val).degree + 1),
            (n.factorial : ℝ)⁻¹ * genCoeffReal u n (γ.val - β.val) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hgc n, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦
        mul_nonneg (by positivity) (genCoeffReal_nonneg hu0 n _))]
    rw [hrhs]
    refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hu 0)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)) (norm_nonneg _)
      (Real.exp_nonneg _)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_genCoeff_le _ hu0 hu n _) (by positivity)
  · rw [ite_eq_right hle, ite_eq_right hle]

private theorem isEntireTime_majorant {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (α : Fin D →₀ ℕ) (r₀ : ℝ) :
    IsEntireTime (D := D) (fun ξ ↦ ((‖t ξ‖ + if ξ = α then r₀ else 0 : ℝ) : ℂ)) := by
  intro R hR
  have h1 : Summable fun ξ : Fin D →₀ ℕ ↦ ‖t ξ‖ * R ^ ξ.degree := ht R hR
  have h2 : Summable fun ξ : Fin D →₀ ℕ ↦ (if ξ = α then |r₀| else 0) * R ^ ξ.degree :=
    summable_of_ne_finset_zero (s := {α}) fun ξ hξ ↦ by
      rw [ite_eq_right (Finset.mem_singleton.not.mp hξ), zero_mul]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    (fun ξ ↦ ?_) (h1.add h2)
  rw [Complex.norm_real, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR _)
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_norm (t ξ))) ?_)
  split_ifs <;> simp

private theorem spectralPow_mul_entry' {D : ℕ} (γ : Fin D →₀ ℕ) (B : GradedBlockMat D ℂ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ((spectralPow D γ).mul B) k l α β =
      B (k + γ.degree) l ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩ β := by
  let δ : GradeIdx D (k + γ.degree) :=
    ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
  have hδ : (if α.val + γ = δ.val then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + γ.degree + 1)
    (fun q hq ↦ spectralPow_eq_zero_of_ne (by omega)), Matrix.sum_apply,
    Finset.sum_eq_single (k + γ.degree)
      (fun q _ hq ↦ by rw [spectralPow_eq_zero_of_ne hq, Matrix.zero_mul, Matrix.zero_apply])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
    Matrix.mul_apply, Fintype.sum_eq_single δ (fun η hη ↦ by
      rw [spectralPow_apply, ite_eq_right fun h ↦ hη (GradeIdx.ext h.symm), zero_mul]),
    spectralPow_apply, hδ, one_mul]

private theorem spectralPow_tsumVec_eq {D : ℕ} (γ : Fin D →₀ ℕ) (M : GradedBlockMat D ℂ)
    (w : GradedBlockVec D ℂ) :
    ((spectralPow D γ).mul M).tsumVec w = (spectralPow D γ).tsumVec (M.tsumVec w) := by
  refine GradedBlockVec.ext fun k α ↦ ?_
  rw [GradedBlockMat.tsumVec_apply,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite (isBanded_spectralPow D γ).isRowFinite]
  let δ : GradeIdx D (k + γ.degree) :=
    ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
  have hδ : (if α.val + γ = δ.val then (1 : ℂ) else 0) = 1 := ite_eq_left rfl
  rw [GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish _ _ (N := k + γ.degree + 1)
    (fun q hq ↦ spectralPow_eq_zero_of_ne (by omega)),
    Finset.sum_eq_single (k + γ.degree)
      (fun q _ hq ↦ by rw [spectralPow_eq_zero_of_ne hq]; simp)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
    Fintype.sum_eq_single δ (fun η hη ↦ by
      rw [spectralPow_apply, ite_eq_right fun h ↦ hη (GradeIdx.ext h.symm), zero_smul]),
    spectralPow_apply, hδ, one_smul, GradedBlockMat.tsumVec_apply]
  refine tsum_congr fun m ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [spectralPow_mul_entry']

private theorem lower_mul_vacuumWave_tsumVec_eq_mulVec {D : ℕ} {L : GradedBlockMat D ℂ}
    (hL : L.IsLowerTriangular) (s : TimeSeq D) (w : GradedBlockVec D ℂ)
    (hw : ∀ r (γ : GradeIdx D r), Summable fun m : ℕ ↦ ∑ β : GradeIdx D m,
      ‖vacuumWave s r m γ β * w m β‖) :
    (L.mul (vacuumWave s)).tsumVec w = L.mulVec ((vacuumWave s).tsumVec w) :=
  GradedBlockVec.ext fun k α ↦ by
    have hsum_c : ∀ r (γ : GradeIdx D r),
        Summable fun m : ℕ ↦ ∑ β : GradeIdx D m, vacuumWave s r m γ β * w m β := fun r γ ↦
      Summable.of_norm_bounded (hw r γ) fun _ ↦ norm_sum_le _ _
    have hterm : ∀ m : ℕ, (∑ β : GradeIdx D m, (L.mul (vacuumWave s)) k m α β * w m β) =
        ∑ r ∈ Finset.range (k + 1), ∑ γ : GradeIdx D r, L k r α γ *
          (∑ β : GradeIdx D m, vacuumWave s r m γ β * w m β) := fun m ↦ by
      simp_rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL, Matrix.sum_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ mul_assoc _ _ _
    rw [GradedBlockMat.tsumVec_apply, GradedBlockMat.mulVec_apply_of_isLowerTriangular hL]
    simp_rw [hterm, smul_eq_mul]
    rw [Summable.tsum_finsetSum fun r _ ↦ summable_sum fun γ _ ↦ (hsum_c r γ).mul_left _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Summable.tsum_finsetSum fun γ _ ↦ (hsum_c r γ).mul_left _]
    refine Finset.sum_congr rfl fun γ _ ↦ by rw [tsum_mul_left, ← GradedBlockMat.tsumVec_apply]

private theorem hasDerivAt_vacuumWave_tsumVec {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (α : Fin D →₀ ℕ) {w : GradedBlockVec D ℂ} {Cw R : ℝ} (hR : 1 ≤ R)
    (hw_b : ∀ m (γ : GradeIdx D m), ‖w m γ‖ ≤ Cw * R ^ m) (k : ℕ) (β : GradeIdx D k) :
    HasDerivAt (fun s : ℂ ↦ (vacuumWave (Function.update t α (t α + s))).tsumVec w k β)
      (((spectralPow D α).mul (vacuumWave t)).tsumVec w k β) 0 := by
  have hR0 : 0 ≤ R := by linarith
  let t_maj : TimeSeq D := fun ξ ↦ ((‖t ξ‖ + if ξ = α then (1 : ℝ) else 0 : ℝ) : ℂ)
  have ht_maj : IsEntireTime t_maj := isEntireTime_majorant ht α 1
  let β' : GradeIdx D (k + α.degree) :=
    ⟨β.val + α, by rw [← Finsupp.degree_eq_sum, map_add, β.degree_val]⟩
  have hrow_maj := vacuumWave_row_norm_summable t_maj hR (fun _ ↦ le_rfl)
    (ht_maj R hR0) (k + α.degree) β'
  refine (hasDerivAt_tsumVec_of_unif (r₀ := 1) zero_lt_one
    (fun s m k' α' γ' _ ↦ hasDerivAt_vacuumWave_stepTime_single t α s k' m α' γ') k β
    ⟨fun m ↦ Cw * ((∑ γ : GradeIdx D m, ‖vacuumWave t_maj (k + α.degree) m β' γ‖) * R ^ m),
      hrow_maj.1.mul_left Cw, fun s m hs ↦ ?_⟩ ?_).congr_deriv (by rw [update_add_zero])
  · calc ∑ γ : GradeIdx D m,
          ‖((spectralPow D α).mul (vacuumWave (Function.update t α (t α + s)))) k m β γ * w m γ‖
        = ∑ γ : GradeIdx D m,
            ‖vacuumWave (Function.update t α (t α + s)) (k + α.degree) m β' γ‖ * ‖w m γ‖ :=
          Finset.sum_congr rfl fun γ _ ↦ by
            rw [norm_mul, spectralPow_mul_entry']
      _ ≤ ∑ γ : GradeIdx D m, ‖vacuumWave t_maj (k + α.degree) m β' γ‖ * (Cw * R ^ m) :=
          Finset.sum_le_sum fun γ _ ↦ mul_le_mul
            (norm_vacuumWave_update_le t α zero_le_one hs.le (k + α.degree) m β' γ)
            (hw_b m γ) (norm_nonneg _) (norm_nonneg _)
      _ = Cw * ((∑ γ : GradeIdx D m, ‖vacuumWave t_maj (k + α.degree) m β' γ‖) * R ^ m) := by
          rw [← Finset.sum_mul]; ring
  · rw [update_add_zero]
    have hrow0 := vacuumWave_row_norm_summable t hR (fun _ ↦ le_rfl) (ht R hR0) k β
    refine Summable.of_norm_bounded (hrow0.1.mul_left Cw) fun m ↦ ?_
    calc ‖∑ γ : GradeIdx D m, vacuumWave t k m β γ * w m γ‖
        ≤ ∑ γ : GradeIdx D m, ‖vacuumWave t k m β γ‖ * (Cw * R ^ m) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw_b m γ) (norm_nonneg _))
      _ = Cw * ((∑ γ : GradeIdx D m, ‖vacuumWave t k m β γ‖) * R ^ m) := by
          rw [← Finset.sum_mul]; ring

private theorem isQuasiDefiniteMat_of_nhds_update₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {α : Fin D →₀ ℕ}
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ),
      IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α + s)) t₂)) :
    IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
  simpa [update_add_zero] using hqd.self_of_nhds

private theorem isQuasiDefiniteMat_of_nhds_update₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {α : Fin D →₀ ℕ}
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ),
      IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α + s)))) :
    IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
  simpa [update_add_zero] using hqd.self_of_nhds

private theorem summable_vacuumWave_mul_expBoundedVec {D : ℕ} {s : TimeSeq D}
    (hs : IsEntireTime s) {w : GradedBlockVec D ℂ} {Cw R : ℝ} (hR : 1 ≤ R)
    (hw : ∀ m (γ : GradeIdx D m), ‖w m γ‖ ≤ Cw * R ^ m) (r : ℕ) (γ : GradeIdx D r) :
    Summable fun m : ℕ ↦ ∑ β' : GradeIdx D m, ‖vacuumWave s r m γ β' * w m β'‖ := by
  have hrow := vacuumWave_row_norm_summable s hR (fun _ ↦ le_rfl) (hs R (by linarith)) r γ
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (fun m ↦ ?_) (hrow.1.mul_left Cw)
  calc ∑ β' : GradeIdx D m, ‖vacuumWave s r m γ β' * w m β'‖
      ≤ ∑ β' : GradeIdx D m, ‖vacuumWave s r m γ β'‖ * (Cw * R ^ m) :=
        Finset.sum_le_sum fun β' _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hw m β') (norm_nonneg _)
    _ = Cw * ((∑ β' : GradeIdx D m, ‖vacuumWave s r m γ β'‖) * R ^ m) := by
        rw [← Finset.sum_mul]; ring

private theorem lower_mul_vacuumWave_row_norm_summable {D : ℕ} {L : GradedBlockMat D ℂ}
    (hL : L.IsLowerTriangular) {s : TimeSeq D} (hs : IsEntireTime s) {R : ℝ} (hR : 1 ≤ R)
    (r : ℕ) (α' : GradeIdx D r) :
    Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖(L.mul (vacuumWave s)) r m α' γ‖) * R ^ m := by
  have hR0 : 0 ≤ R := by linarith
  have hrow_v := vacuumWave_row_norm_summable s hR (fun _ ↦ le_rfl) (hs R hR0)
  have hmaj : Summable fun m : ℕ ↦ ∑ q ∈ Finset.range (r + 1), ∑ δ : GradeIdx D q,
      ‖L r q α' δ‖ * ((∑ γ : GradeIdx D m, ‖vacuumWave s q m δ γ‖) * R ^ m) :=
    summable_sum fun q _ ↦ summable_sum fun δ _ ↦ (hrow_v q δ).1.mul_left _
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (pow_nonneg hR0 _))
    (fun m ↦ ?_) hmaj
  rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL]
  calc (∑ γ : GradeIdx D m,
        ‖(∑ q ∈ Finset.range (r + 1), L r q * vacuumWave s q m) α' γ‖) * R ^ m
      ≤ (∑ γ : GradeIdx D m, ∑ q ∈ Finset.range (r + 1), ∑ δ : GradeIdx D q,
          ‖L r q α' δ‖ * ‖vacuumWave s q m δ γ‖) * R ^ m := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun γ _ ↦ ?_) (pow_nonneg hR0 _)
        rw [Matrix.sum_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ norm_mul_le _ _))
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [← Finset.mul_sum, mul_assoc]

private theorem baker₂_eq_todaS₁_mulVec {D : ℕ} {G : GradedBlockMat D ℂ} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {s₁ s₂ : TimeSeq D} (hs₁ : IsEntireTime s₁) (hs₂ : IsEntireTime s₂)
    (hqds : IsQuasiDefiniteMat (todaGram G s₁ s₂))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) :
    baker₂ G s₁ s₂ z =
      (todaS₁ G s₁ s₂).mulVec ((vacuumWave s₁).tsumVec (G.tsumVec (monomialStarVec z))) := by
  have hG : IsExpBoundedMat G := ⟨C, R, hC, hR, hb⟩
  have hw_b : ∀ m γ, ‖G.tsumVec (monomialStarVec z) m γ‖ ≤
      (2 * C * (2 * (2 : ℝ) ^ D * R)⁻¹ ^ D) * R ^ m := fun m γ ↦
    (expBounded_tsumVec_monomialStarVec_bound' hC hR hb hz m γ).2
  have hrow : ∀ r (α' : GradeIdx D r),
      Summable fun m : ℕ ↦ (∑ γ : GradeIdx D m, ‖waveMat₁ G s₁ s₂ r m α' γ‖) * R ^ m := fun r α' ↦
    by rw [waveMat₁_def]
       exact lower_mul_vacuumWave_row_norm_summable (isLowerUnitriangular_todaS₁ G s₁ s₂).1 hs₁ hR
         r α'
  rw [baker₂_def, ← waveMat₁_mul_gram hG hs₁ hs₂ hqds]
  exact GradedBlockVec.ext fun r α' ↦
    (tsumVec_mul_monomialStarVec' hC hR hb (hrow r) hz).trans
      (congrArg (fun v : GradedBlockVec D ℂ ↦ v r α')
        (by rw [waveMat₁_def]
            exact lower_mul_vacuumWave_tsumVec_eq_mulVec (isLowerUnitriangular_todaS₁ G s₁ s₂).1
              s₁ _ (summable_vacuumWave_mul_expBoundedVec hs₁ hR hw_b)))

private theorem adjBaker₁_eq_tildeS₂Inv_transpose_mulVec {D : ℕ} {G : GradedBlockMat D ℂ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {s₁ s₂ : TimeSeq D} (hs₁ : IsEntireTime s₁) (hs₂ : IsEntireTime s₂)
    (hqds : IsQuasiDefiniteMat (todaGram G s₁ s₂))
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, 2 * (2 : ℝ) ^ D * R < ‖z i‖) :
    adjBaker₁ G s₁ s₂ z =
      (tildeS₂Inv G s₁ s₂).transpose.mulVec
        ((vacuumWave (-s₂)).tsumVec (G.transpose.tsumVec (monomialStarVec z))) := by
  have hG : IsExpBoundedMat G := ⟨C, R, hC, hR, hb⟩
  have hbT : ∀ m l γ β', ‖G.transpose m l γ β'‖ ≤ C * R ^ (m + l) := fun m l γ β' ↦ by
    rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, add_comm m l]; exact hb l m β' γ
  have hw_b : ∀ m γ, ‖G.transpose.tsumVec (monomialStarVec z) m γ‖ ≤
      (2 * C * (2 * (2 : ℝ) ^ D * R)⁻¹ ^ D) * R ^ m := fun m γ ↦
    (expBounded_tsumVec_monomialStarVec_bound' hC hR hbT hz m γ).2
  have hU₂iT := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
    (isUpperTriangular_tildeS₂Inv G s₁ s₂)
  have htr : (waveMat₂Inv G s₁ s₂).transpose =
      (tildeS₂Inv G s₁ s₂).transpose.mul (vacuumWave (-s₂)) := by
    rw [waveMat₂Inv_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  have hrow : ∀ r (α' : GradeIdx D r),
      Summable fun m : ℕ ↦
        (∑ γ : GradeIdx D m, ‖(waveMat₂Inv G s₁ s₂).transpose r m α' γ‖) * R ^ m := fun r α' ↦ by
    rw [htr]
    exact lower_mul_vacuumWave_row_norm_summable hU₂iT hs₂.neg hR r α'
  have hfac : (waveMat₂Inv G s₁ s₂).transpose.mul G.transpose =
      (waveMat₁Inv G s₁ s₂).transpose := by
    rw [← GradedBlockMat.transpose_mul, gram_mul_waveMat₂Inv hG hs₁ hs₂ hqds]
  rw [adjBaker₁_def, ← hfac]
  exact GradedBlockVec.ext fun r α' ↦
    (tsumVec_mul_monomialStarVec' hC hR hbT (hrow r) hz).trans
      (congrArg (fun v : GradedBlockVec D ℂ ↦ v r α')
        (by rw [htr]
            exact lower_mul_vacuumWave_tsumVec_eq_mulVec hU₂iT (-s₂) _
              (summable_vacuumWave_mul_expBoundedVec hs₂.neg hR hw_b)))

/-- First-time second Baker evolutionary linear system
`∂Ψ₂(t, z)/∂t_{1,α} = B_{1,α}(t) Ψ₂(t, z)` for exterior `z`. -/
theorem pderivBlockVec₁_baker₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α +
      s)) t₂)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (z : Fin D → ℂ), (∀ i : Fin D, R₀ < ‖z i‖) →
      pderivBlockVec₁ α (fun s₁ s₂ ↦ baker₂ G s₁ s₂ z) t₁ t₂ =
        (zsMat₁ G t₁ t₂ α).tsumVec (baker₂ G t₁ t₂ z) := by
  have hqd0 := isQuasiDefiniteMat_of_nhds_update₁ hqd
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  refine ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun z hz ↦ GradedBlockVec.ext fun k β ↦ ?_⟩
  let w : GradedBlockVec D ℂ := G.tsumVec (monomialStarVec z)
  have hw_b : ∀ m γ, ‖w m γ‖ ≤ (2 * C * (2 * (2 : ℝ) ^ D * R)⁻¹ ^ D) * R ^ m := fun m γ ↦
    (expBounded_tsumVec_monomialStarVec_bound' hC hR hb hz m γ).2
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₁_todaS₁ G α t₁ t₂
  have hB := isBanded_zsMat₁ G t₁ t₂ α
  have hsp := isBanded_spectralPow D α
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂)
    (v := fun s ↦ (vacuumWave (Function.update t₁ α (t₁ α + s))).tsumVec w)
    (A' := pderivBlockMat₁ α (todaS₁ G) t₁ t₂)
    (v' := ((spectralPow D α).mul (vacuumWave t₁)).tsumVec w)
    (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
    (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_todaS₁₁ hG ht₁ ht₂ hqd0 α k r β' γ').hasDerivAt)
    (fun r _ γ' ↦ hasDerivAt_vacuumWave_tsumVec ht₁ α hR hw_b r γ') β
  rw [update_add_zero] at hhd
  have hev : (fun s : ℂ ↦ baker₂ G (Function.update t₁ α (t₁ α + s)) t₂ z k β) =ᶠ[𝓝 0]
      fun s ↦ ((todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂).mulVec
        ((vacuumWave (Function.update t₁ α (t₁ α + s))).tsumVec w)) k β :=
    hqd.mono fun s hs ↦ congrArg (fun v : GradedBlockVec D ℂ ↦ v k β)
      (baker₂_eq_todaS₁_mulVec hC hR hb (isEntireTime_update ht₁ α (t₁ α + s)) ht₂ hs hz)
  rw [pderivBlockVec₁_apply, hev.deriv_eq, hhd.deriv,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hB.isRowFinite,
    baker₂_eq_todaS₁_mulVec hC hR hb ht₁ ht₂ hqd0 hz,
    spectralPow_tsumVec_eq,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hsp.isRowFinite,
    ← GradedBlockMat.mulVec_mulVec hS₁.1.isRowFinite hsp.isRowFinite,
    ← GradedBlockMat.add_mulVec_of_isRowFinite hdS₁.isLowerTriangular.isRowFinite
      (hS₁.1.isRowFinite.mul hsp.isRowFinite),
    pderivBlockMat₁_todaS₁_add_mul_spectralPow hG ht₁ ht₂ hqd0 α,
    GradedBlockMat.mulVec_mulVec hB.isRowFinite hS₁.1.isRowFinite]

/-- Second-time second Baker evolutionary linear system
`∂Ψ₂(t, z)/∂t_{2,α} = B_{2,α}(t) Ψ₂(t, z)` for exterior `z`. -/
theorem pderivBlockVec₂_baker₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α +
      s)))) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (z : Fin D → ℂ), (∀ i : Fin D, R₀ < ‖z i‖) →
      pderivBlockVec₂ α (fun s₁ s₂ ↦ baker₂ G s₁ s₂ z) t₁ t₂ =
        (zsMat₂ G t₁ t₂ α).tsumVec (baker₂ G t₁ t₂ z) := by
  have hqd0 := isQuasiDefiniteMat_of_nhds_update₂ hqd
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  refine ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun z hz ↦ GradedBlockVec.ext fun k β ↦ ?_⟩
  let w : GradedBlockVec D ℂ := G.tsumVec (monomialStarVec z)
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₂_todaS₁ G α t₁ t₂
  have hB := isBanded_zsMat₂ G t₁ t₂ α
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)))
    (v := fun _ ↦ (vacuumWave t₁).tsumVec w)
    (A' := pderivBlockMat₂ α (todaS₁ G) t₁ t₂) (v' := 0)
    (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
    (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd0 α k r β' γ').hasDerivAt)
    (fun r _ γ' ↦ hasDerivAt_const (0 : ℂ) _) β
  rw [update_add_zero, GradedBlockMat.mulVec_zero, add_zero] at hhd
  have hev : (fun s : ℂ ↦ baker₂ G t₁ (Function.update t₂ α (t₂ α + s)) z k β) =ᶠ[𝓝 0]
      fun s ↦ ((todaS₁ G t₁ (Function.update t₂ α (t₂ α + s))).mulVec
        ((vacuumWave t₁).tsumVec w)) k β :=
    hqd.mono fun s hs ↦ congrArg (fun v : GradedBlockVec D ℂ ↦ v k β)
      (baker₂_eq_todaS₁_mulVec hC hR hb ht₁ (isEntireTime_update ht₂ α (t₂ α + s)) hs hz)
  rw [pderivBlockVec₂_apply, hev.deriv_eq, hhd.deriv,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hB.isRowFinite,
    baker₂_eq_todaS₁_mulVec hC hR hb ht₁ ht₂ hqd0 hz,
    pderivBlockMat₂_todaS₁_eq hG ht₁ ht₂ hqd0 α,
    GradedBlockMat.mulVec_mulVec hB.isRowFinite hS₁.1.isRowFinite]

/-- First-time first adjoint Baker evolutionary linear system
`∂Ψ₁*(t, z)/∂t_{1,α} = -(B_{1,α}(t))ᵀ Ψ₁*(t, z)` for exterior `z`. -/
theorem pderivBlockVec₁_adjBaker₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α +
      s)) t₂)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (z : Fin D → ℂ), (∀ i : Fin D, R₀ < ‖z i‖) →
      pderivBlockVec₁ α (fun s₁ s₂ ↦ adjBaker₁ G s₁ s₂ z) t₁ t₂ =
        (-(zsMat₁ G t₁ t₂ α).transpose).tsumVec (adjBaker₁ G t₁ t₂ z) := by
  have hqd0 := isQuasiDefiniteMat_of_nhds_update₁ hqd
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  refine ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun z hz ↦ GradedBlockVec.ext fun k β ↦ ?_⟩
  let w : GradedBlockVec D ℂ := G.transpose.tsumVec (monomialStarVec z)
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hU₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr hU₂i.isColFinite
  have hBT := isRowFinite_transpose_zsMat₁ G t₁ t₂ α
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ (tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂).transpose)
    (v := fun _ ↦ (vacuumWave (-t₂)).tsumVec w)
    (A' := pderivBlockMat₁ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂) (v' := 0)
    (fun s m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv _ _ _)) k m (by omega))
    (fun m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂)) k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd0 α r k γ' β').hasDerivAt)
    (fun r _ γ' ↦ hasDerivAt_const (0 : ℂ) _) β
  rw [update_add_zero, GradedBlockMat.mulVec_zero, add_zero] at hhd
  have hev : (fun s : ℂ ↦ adjBaker₁ G (Function.update t₁ α (t₁ α + s)) t₂ z k β) =ᶠ[𝓝 0]
      fun s ↦ ((tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂).transpose.mulVec
        ((vacuumWave (-t₂)).tsumVec w)) k β :=
    hqd.mono fun s hs ↦ congrArg (fun v : GradedBlockVec D ℂ ↦ v k β)
      (adjBaker₁_eq_tildeS₂Inv_transpose_mulVec hC hR hb (isEntireTime_update ht₁ α (t₁ α + s)) ht₂
        hs hz)
  rw [pderivBlockVec₁_apply, hev.deriv_eq, hhd.deriv, tsumVec_neg_eq,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hBT,
    adjBaker₁_eq_tildeS₂Inv_transpose_mulVec hC hR hb ht₁ ht₂ hqd0 hz,
    pderivBlockMat₁_tildeS₂Inv_transpose_eq hG ht₁ ht₂ hqd0 α,
    neg_mulVec_of_isRowFinite (hBT.mul hU₂iT), GradedBlockMat.mulVec_mulVec hBT hU₂iT]

/-- Second-time first adjoint Baker evolutionary linear system
`∂Ψ₁*(t, z)/∂t_{2,α} = -(B_{2,α}(t))ᵀ Ψ₁*(t, z)` for exterior `z`. -/
theorem pderivBlockVec₂_adjBaker₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α +
      s)))) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (z : Fin D → ℂ), (∀ i : Fin D, R₀ < ‖z i‖) →
      pderivBlockVec₂ α (fun s₁ s₂ ↦ adjBaker₁ G s₁ s₂ z) t₁ t₂ =
        (-(zsMat₂ G t₁ t₂ α).transpose).tsumVec (adjBaker₁ G t₁ t₂ z) := by
  have hqd0 := isQuasiDefiniteMat_of_nhds_update₂ hqd
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  refine ⟨2 * (2 : ℝ) ^ D * R, by positivity, fun z hz ↦ GradedBlockVec.ext fun k β ↦ ?_⟩
  let w : GradedBlockVec D ℂ := G.transpose.tsumVec (monomialStarVec z)
  have hbT : ∀ m l γ β', ‖G.transpose m l γ β'‖ ≤ C * R ^ (m + l) := fun m l γ β' ↦ by
    rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, add_comm m l]; exact hb l m β' γ
  have hw_b : ∀ m γ, ‖w m γ‖ ≤ (2 * C * (2 * (2 : ℝ) ^ D * R)⁻¹ ^ D) * R ^ m := fun m γ ↦
    (expBounded_tsumVec_monomialStarVec_bound' hC hR hbT hz m γ).2
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hU₂iT := GradedBlockMat.isRowFinite_transpose_iff.mpr hU₂i.isColFinite
  have hdU₂iT :
      (pderivBlockMat₂ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂).IsRowFinite :=
    GradedBlockMat.isRowFinite_transpose_iff.mpr
      (isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂).isColFinite
  have hBT := isRowFinite_transpose_zsMat₂ G t₁ t₂ α
  have hsp := isBanded_spectralPow D α
  have hv_hd : ∀ r (γ : GradeIdx D r), HasDerivAt (fun s : ℂ ↦
      (vacuumWave (-(Function.update t₂ α (t₂ α + s)))).tsumVec w r γ)
      (-(((spectralPow D α).mul (vacuumWave (-t₂))).tsumVec w r γ)) 0 := fun r γ ↦ by
    have hupd : ∀ s : ℂ, -(Function.update t₂ α (t₂ α + s)) =
        Function.update (-t₂) α ((-t₂) α + (-s)) :=
      fun s ↦ by ext ξ; by_cases h : ξ = α <;> simp [h, neg_add_rev, add_comm]
    have hfn : (fun s : ℂ ↦ (vacuumWave (-(Function.update t₂ α (t₂ α + s)))).tsumVec w r γ) =
        fun s ↦ (vacuumWave (Function.update (-t₂) α ((-t₂) α + (-s)))).tsumVec w r γ :=
      funext fun s ↦ by rw [hupd]
    rw [hfn]
    have hd := (hasDerivAt_vacuumWave_tsumVec ht₂.neg α hR hw_b r γ).comp_of_eq
      (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
    exact hd.congr_deriv (mul_neg_one _)
  have hhd := deriv_mulVec_of_row_vanish (N := k + 1)
    (A := fun s ↦ (tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s))).transpose)
    (v := fun s ↦ (vacuumWave (-(Function.update t₂ α (t₂ α + s)))).tsumVec w)
    (A' := pderivBlockMat₂ α (fun s₁ s₂ ↦ (tildeS₂Inv G s₁ s₂).transpose) t₁ t₂)
    (v' := -(((spectralPow D α).mul (vacuumWave (-t₂))).tsumVec w))
    (fun s m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_tildeS₂Inv _ _ _)) k m (by omega))
    (fun m hm ↦ (GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂)) k m (by omega))
    (fun r _ β' γ' ↦ (differentiableAt_tildeS₂Inv₂ hG ht₁ ht₂ hqd0 α r k γ' β').hasDerivAt)
    (fun r _ γ' ↦ hv_hd r γ') β
  rw [update_add_zero] at hhd
  have hev : (fun s : ℂ ↦ adjBaker₁ G t₁ (Function.update t₂ α (t₂ α + s)) z k β) =ᶠ[𝓝 0]
      fun s ↦ ((tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s))).transpose.mulVec
        ((vacuumWave (-(Function.update t₂ α (t₂ α + s)))).tsumVec w)) k β :=
    hqd.mono fun s hs ↦ congrArg (fun v : GradedBlockVec D ℂ ↦ v k β)
      (adjBaker₁_eq_tildeS₂Inv_transpose_mulVec hC hR hb ht₁ (isEntireTime_update ht₂ α (t₂ α + s))
        hs hz)
  rw [pderivBlockVec₂_apply, hev.deriv_eq, hhd.deriv, tsumVec_neg_eq,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hBT,
    adjBaker₁_eq_tildeS₂Inv_transpose_mulVec hC hR hb ht₁ ht₂ hqd0 hz,
    mulVec_neg_of_isRowFinite hU₂iT, spectralPow_tsumVec_eq,
    GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hsp.isRowFinite,
    ← GradedBlockMat.mulVec_mulVec hU₂iT hsp.isRowFinite, ← sub_eq_add_neg,
    ← sub_mulVec_of_isRowFinite hdU₂iT (hU₂iT.mul hsp.isRowFinite),
    pderivBlockMat₂_tildeS₂Inv_transpose_sub_spectralPow hG ht₁ ht₂ hqd0 α,
    neg_mulVec_of_isRowFinite (hBT.mul hU₂iT), GradedBlockMat.mulVec_mulVec hBT hU₂iT]

end Papers.arxiv_1511_09129
