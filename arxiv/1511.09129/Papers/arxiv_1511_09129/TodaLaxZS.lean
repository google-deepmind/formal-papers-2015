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
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Integrable Toda Hierarchy: Lax and Zakharov–Shabat Equations

This module formalizes the Lax evolution equations and Zakharov–Shabat zero-curvature equations
from Subsection 4.2 of Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations
for multivariate orthogonal polynomials and multispectral Toda hierarchies*
(`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `pderivBlockMat₁_laxPow₁`, `pderivBlockMat₂_laxPow₁`, `pderivBlockMat₁_laxPow₂`,
  `pderivBlockMat₂_laxPow₂`, `pderivBlockMat₁_laxMat₁`, `pderivBlockMat₂_laxMat₁`,
  `pderivBlockMat₁_laxMat₂`, `pderivBlockMat₂_laxMat₂`: Lax evolution equations.
* `zakharov_shabat₁₁`, `zakharov_shabat₂₂`, `zakharov_shabat₁₂`, `zakharov_shabat₂₁`,
  `zakharov_shabat_printed_sign_ne_zero`: Zakharov–Shabat zero-curvature equations and concrete
  witness refuting the printed `+` sign.

## Source correspondence

* `main.tex`, Subsection 4.2, Proposition 4.7
  (`\label{pro:integrable}`, lines 2137–2163).

## Formalization Notes

* Proposition 4.7 (`main.tex`, line 2156) prints `+ [B_{i,α}, B_{i',α'}]` instead of
  `- [B_{i,α}, B_{i',α'}]` in `∂_{i,α} B_{i',α'} - ∂_{i',α'} B_{i,α} - [B_{i,α}, B_{i',α'}] = 0`,
  proved in `zakharov_shabat₁₁`–`zakharov_shabat₂₁` and witnessed nonzero with `+` at
  `D = 1, G = 1, t = 0` in `zakharov_shabat_printed_sign_ne_zero`; see
  `Papers/arxiv-1511.09129/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Part 2: Lax evolution equations -/

private theorem pderiv_unitriInv_todaS₁_of_pderiv {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {f₁ f₂ : ℂ → TimeSeq D} (hf₁ : f₁ 0 = t₁) (hf₂ : f₂ 0 = t₂)
    {dS₁ dS₁i : GradedBlockMat D ℂ} (hdS₁ : dS₁.IsLowerTriangular)
    (hS₁_hd : ∀ k r β γ, HasDerivAt (fun s ↦ todaS₁ G (f₁ s) (f₂ s) k r β γ) (dS₁ k r β γ) 0)
    (hS₁i_hd : ∀ r l γ δ,
      HasDerivAt (fun s ↦ (todaS₁ G (f₁ s) (f₂ s)).unitriInv r l γ δ) (dS₁i r l γ δ) 0) :
    dS₁i = -((todaS₁ G t₁ t₂).unitriInv.mul (dS₁.mul (todaS₁ G t₁ t₂).unitriInv)) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hprod : dS₁.mul (todaS₁ G t₁ t₂).unitriInv + (todaS₁ G t₁ t₂).mul dS₁i = 0 :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_row_vanish (N := k + 1)
        (A := fun s ↦ todaS₁ G (f₁ s) (f₂ s))
        (B := fun s ↦ (todaS₁ G (f₁ s) (f₂ s)).unitriInv)
        (A' := dS₁) (B' := dS₁i)
        (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
        (fun m hm ↦ hdS₁ k m (by omega))
        (fun r _ ↦ hS₁_hd k r) (fun r _ ↦ hS₁i_hd r l) β δ
      rw [hf₁, hf₂] at hhd
      have hconst : (fun s : ℂ ↦
          ((todaS₁ G (f₁ s) (f₂ s)).mul (todaS₁ G (f₁ s) (f₂ s)).unitriInv) k l β δ) =
          fun _ ↦ (1 : GradedBlockMat D ℂ) k l β δ :=
        funext fun s ↦ by rw [GradedBlockMat.mul_unitriInv (isLowerUnitriangular_todaS₁ _ _ _)]
      exact hhd.deriv.symm.trans (by rw [hconst, deriv_const]; rfl)
  have hmul := congrArg (fun M : GradedBlockMat D ℂ ↦ (todaS₁ G t₁ t₂).unitriInv.mul M) hprod
  rw [GradedBlockMat.mul_zero, GradedBlockMat.mul_add_of_isRowFinite hS₁i.1.isRowFinite,
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i.1.isRowFinite, hS₁.1.isRowFinite⟩),
    GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.one_mul] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

private theorem pderiv_laxPow₁_of_pderiv_todaS₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {f₁ f₂ : ℂ → TimeSeq D} (hf₁ : f₁ 0 = t₁) (hf₂ : f₂ 0 = t₂)
    {dS₁ dS₁i X : GradedBlockMat D ℂ} (hdS₁ : dS₁.IsLowerTriangular) (hX : X.IsRowFinite)
    (hS₁_eq : dS₁ = X.mul (todaS₁ G t₁ t₂))
    (hS₁i_eq : dS₁i = -((todaS₁ G t₁ t₂).unitriInv.mul X))
    (hS₁_hd : ∀ k r β γ, HasDerivAt (fun s ↦ todaS₁ G (f₁ s) (f₂ s) k r β γ) (dS₁ k r β γ) 0)
    (hS₁i_hd : ∀ r l γ δ,
      HasDerivAt (fun s ↦ (todaS₁ G (f₁ s) (f₂ s)).unitriInv r l γ δ) (dS₁i r l γ δ) 0)
    (β : Fin D →₀ ℕ) (k l : ℕ) (δ : GradeIdx D k) (η : GradeIdx D l) :
    HasDerivAt (fun s ↦ laxPow₁ G (f₁ s) (f₂ s) β k l δ η)
      (GradedBlockMat.commutator X (laxPow₁ G t₁ t₂ β) k l δ η) 0 := by
  let d := β.degree
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hsp := isBanded_spectralPow D β
  have hvan_inner : ∀ (A : GradedBlockMat D ℂ), A.IsLowerTriangular →
      ∀ m, k + d + 1 ≤ m → (A.mul (spectralPow D β)) k m = 0 := fun A hA m hm ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hA]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hrk := Finset.mem_range.mp hr
      rw [hsp.1 r m (show r + β.degree < m by dsimp only [d] at hm; omega), Matrix.mul_zero]
  have hhd := deriv_mul_of_row_vanish (N := k + d + 1)
    (A := fun s ↦ (todaS₁ G (f₁ s) (f₂ s)).mul (spectralPow D β))
    (B := fun s ↦ (todaS₁ G (f₁ s) (f₂ s)).unitriInv)
    (A' := dS₁.mul (spectralPow D β)) (B' := dS₁i)
    (fun s m hm ↦ hvan_inner _ (isLowerUnitriangular_todaS₁ _ _ _).1 m hm)
    (fun m hm ↦ hvan_inner _ hdS₁ m hm)
    (fun r _ δ' γ' ↦ by
      have hi := deriv_mul_of_row_vanish (N := k + 1)
        (A := fun s ↦ todaS₁ G (f₁ s) (f₂ s)) (B := fun _ ↦ spectralPow D β)
        (A' := dS₁) (B' := 0)
        (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
        (fun m hm ↦ hdS₁ k m (by omega))
        (fun m _ ↦ hS₁_hd k m) (fun m _ a b ↦ hasDerivAt_const (0 : ℂ) _) δ' γ'
      rw [hf₁, hf₂, GradedBlockMat.mul_zero, add_zero] at hi; exact hi)
    (fun r _ ↦ hS₁i_hd r l) δ η
  rw [hf₁, hf₂] at hhd
  refine hhd.congr_deriv ?_
  refine congrArg (fun M : GradedBlockMat D ℂ ↦ M k l δ η) ?_
  rw [hS₁_eq, hS₁i_eq, GradedBlockMat.mul_neg, GradedBlockMat.commutator_def, ← sub_eq_add_neg,
    GradedBlockMat.mul_assoc (Or.inl ⟨hX, hS₁.1.isRowFinite⟩),
    GradedBlockMat.mul_assoc (Or.inl ⟨hX, hS₁.1.isRowFinite.mul hsp.isRowFinite⟩), ← laxPow₁_def,
    ← GradedBlockMat.mul_assoc
      (Or.inl ⟨hS₁.1.isRowFinite.mul hsp.isRowFinite,
        (GradedBlockMat.isLowerUnitriangular_unitriInv _).1.isRowFinite⟩),
    ← laxPow₁_def]

private theorem pderiv_laxPow₂_of_pderiv_tildeS₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {f₁ f₂ : ℂ → TimeSeq D} (hf₁ : f₁ 0 = t₁) (hf₂ : f₂ 0 = t₂)
    {dU₂ dU₂i Y : GradedBlockMat D ℂ} (hdU₂i : dU₂i.IsUpperTriangular) (hY : Y.IsColFinite)
    (hU₂_eq : dU₂ = Y.mul (tildeS₂ G t₁ t₂))
    (hU₂i_eq : dU₂i = -((tildeS₂Inv G t₁ t₂).mul Y))
    (hU₂_hd : ∀ k r β γ, HasDerivAt (fun s ↦ tildeS₂ G (f₁ s) (f₂ s) k r β γ) (dU₂ k r β γ) 0)
    (hU₂i_hd : ∀ r l γ δ, HasDerivAt (fun s ↦ tildeS₂Inv G (f₁ s) (f₂ s) r l γ δ) (dU₂i r l γ δ) 0)
    (β : Fin D →₀ ℕ) (k l : ℕ) (δ : GradeIdx D k) (η : GradeIdx D l) :
    HasDerivAt (fun s ↦ laxPow₂ G (f₁ s) (f₂ s) β k l δ η)
      (GradedBlockMat.commutator Y (laxPow₂ G t₁ t₂ β) k l δ η) 0 := by
  let d := β.degree
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hspT := GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D β)
  have hhd := deriv_mul_of_col_vanish (N := l + d + 1)
    (A := fun s ↦ (tildeS₂ G (f₁ s) (f₂ s)).mul (spectralPow D β).transpose)
    (B := fun s ↦ tildeS₂Inv G (f₁ s) (f₂ s))
    (A' := dU₂.mul (spectralPow D β).transpose) (B' := dU₂i)
    (fun _ m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m l (by dsimp only [d] at hm; omega))
    (fun m hm ↦ hdU₂i m l (by dsimp only [d] at hm; omega))
    (fun r _ δ' γ' ↦ by
      have hi := deriv_mul_of_col_vanish (N := r + d + 1)
        (A := fun s ↦ tildeS₂ G (f₁ s) (f₂ s)) (B := fun _ ↦ (spectralPow D β).transpose)
        (A' := dU₂) (B' := 0)
        (fun _ m hm ↦ hspT.2 m r (show r + β.degree < m by dsimp only [d] at hm; omega))
        (fun m _ ↦ GradedBlockMat.zero_apply m r)
        (fun m _ ↦ hU₂_hd k m) (fun m _ a b ↦ hasDerivAt_const (0 : ℂ) _) δ' γ'
      rw [hf₁, hf₂, GradedBlockMat.mul_zero, add_zero] at hi; exact hi)
    (fun r _ ↦ hU₂i_hd r l) δ η
  rw [hf₁, hf₂] at hhd
  refine hhd.congr_deriv ?_
  refine congrArg (fun M : GradedBlockMat D ℂ ↦ M k l δ η) ?_
  rw [hU₂_eq, hU₂i_eq, GradedBlockMat.mul_neg, GradedBlockMat.commutator_def, ← sub_eq_add_neg,
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hspT.isColFinite⟩)),
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite.mul hspT.isColFinite,
      hU₂i.isColFinite⟩)), ← laxPow₂_def,
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂i.isColFinite, hY⟩)), ← laxPow₂_def]

private theorem commutator_sub_left_of_isRowFinite {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) (hC : C.IsRowFinite) :
    GradedBlockMat.commutator (A - B) C =
      GradedBlockMat.commutator A C - GradedBlockMat.commutator B C := by
  simp only [GradedBlockMat.commutator_def]
  rw [GradedBlockMat.sub_mul_of_isRowFinite hA hB C, GradedBlockMat.mul_sub_of_isRowFinite hC A B]
  abel

private theorem commutator_sub_left_of_isColFinite {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hA : A.IsColFinite) (hB : B.IsColFinite) (hC : C.IsColFinite) :
    GradedBlockMat.commutator (A - B) C =
      GradedBlockMat.commutator A C - GradedBlockMat.commutator B C := by
  simp only [GradedBlockMat.commutator_def]
  rw [sub_eq_add_neg A B, GradedBlockMat.add_mul_of_isColFinite A (-B) hC,
    GradedBlockMat.neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg A B,
    mul_sub_of_isColFinite C hA hB]
  abel

/-- First-time Lax evolution equation `∂(L₁)^β/∂t_{1,α} = [B_{1,α}, (L₁)^β]`. -/
theorem pderivBlockMat₁_laxPow₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ laxPow₁ G s₁ s₂ β) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₁ G t₁ t₂ α) (laxPow₁ G t₁ t₂ β) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hdS₁ := isStrictlyLowerTriangular_pderiv₁_todaS₁ G α t₁ t₂
  let X : GradedBlockMat D ℂ := -(laxPow₁ G t₁ t₂ α).strictLowerPart
  have hX_rf : X.IsRowFinite := fun k ↦ ⟨k + 1, fun l hl ↦ by
    dsimp only [X]; rw [GradedBlockMat.neg_apply,
      (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart _).isLowerTriangular k l (by omega),
      neg_zero]⟩
  have hdS₁_eq : pderivBlockMat₁ α (todaS₁ G) t₁ t₂ = X.mul (todaS₁ G t₁ t₂) := by
    dsimp only [X]
    rw [← (sato_wilson hG ht₁ ht₂ hqd α).1,
      GradedBlockMat.mul_assoc (Or.inl ⟨hdS₁.isLowerTriangular.isRowFinite, hS₁i.1.isRowFinite⟩),
      GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.mul_one]
  have hdS₁_hd : ∀ k r γ η,
      HasDerivAt (fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂ k r γ η)
        (pderivBlockMat₁ α (todaS₁ G) t₁ t₂ k r γ η) 0 := fun k r γ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply]
    exact (differentiableAt_todaS₁₁ hG ht₁ ht₂ hqd α k r γ η).hasDerivAt
  have hdS₁i_hd : ∀ r l γ η,
      HasDerivAt (fun s ↦ (todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂).unitriInv r l γ η)
        (pderivBlockMat₁ α (fun s₁ s₂ ↦ (todaS₁ G s₁ s₂).unitriInv) t₁ t₂ r l γ η) 0 :=
    fun r l γ η ↦ by
      rw [pderivBlockMat₁_apply, pderivTime₁_apply]
      exact (differentiableAt_unitriInv_todaS₁₁ hG ht₁ ht₂ hqd α r l γ η).hasDerivAt
  have hdS₁i_eq := pderiv_unitriInv_todaS₁_of_pderiv (G := G) (update_add_zero t₁ α) rfl
    (dS₁ := pderivBlockMat₁ α (todaS₁ G) t₁ t₂)
    (dS₁i := pderivBlockMat₁ α (fun s₁ s₂ ↦ (todaS₁ G s₁ s₂).unitriInv) t₁ t₂)
    hdS₁.isLowerTriangular hdS₁_hd hdS₁i_hd
  rw [(sato_wilson hG ht₁ ht₂ hqd α).1] at hdS₁i_eq
  have hmain : pderivBlockMat₁ α (fun s₁ s₂ ↦ laxPow₁ G s₁ s₂ β) t₁ t₂ =
      GradedBlockMat.commutator X (laxPow₁ G t₁ t₂ β) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
      rw [pderivBlockMat₁_apply, pderivTime₁_apply]
      exact (pderiv_laxPow₁_of_pderiv_todaS₁ (G := G) (t₁ := t₁) (t₂ := t₂)
        (f₁ := fun s ↦ Function.update t₁ α (t₁ α + s)) (f₂ := fun _ ↦ t₂)
        (update_add_zero t₁ α) rfl hdS₁.isLowerTriangular
        hX_rf hdS₁_eq hdS₁i_eq hdS₁_hd hdS₁i_hd β k l δ η).deriv
  have hX_split : X = zsMat₁ G t₁ t₂ α - laxPow₁ G t₁ t₂ α := by
    have heq := GradedBlockMat.eq_upperPart_add_strictLowerPart (laxPow₁ G t₁ t₂ α)
    dsimp only [X]; rw [zsMat₁_def]
    calc -(laxPow₁ G t₁ t₂ α).strictLowerPart
        = (laxPow₁ G t₁ t₂ α).upperPart -
            ((laxPow₁ G t₁ t₂ α).upperPart + (laxPow₁ G t₁ t₂ α).strictLowerPart) := by abel
      _ = (laxPow₁ G t₁ t₂ α).upperPart - laxPow₁ G t₁ t₂ α := by rw [← heq]
  rw [hmain, hX_split,
    commutator_sub_left_of_isRowFinite (isBanded_zsMat₁ G t₁ t₂ α).isRowFinite
      (isRowFinite_laxPow₁ G t₁ t₂ α) (isRowFinite_laxPow₁ G t₁ t₂ β),
    commutator_laxPow₁, sub_zero]

/-- Second-time Lax evolution equation `∂(L₁)^β/∂t_{2,α} = [B_{2,α}, (L₁)^β]`. -/
theorem pderivBlockMat₂_laxPow₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ laxPow₁ G s₁ s₂ β) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₂ G t₁ t₂ α) (laxPow₁ G t₁ t₂ β) := by
  have hdS₁ := isStrictlyLowerTriangular_pderiv₂_todaS₁ G α t₁ t₂
  have hdS₁_hd : ∀ k r γ η,
      HasDerivAt (fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)) k r γ η)
        (pderivBlockMat₂ α (todaS₁ G) t₁ t₂ k r γ η) 0 := fun k r γ η ↦ by
    rw [pderivBlockMat₂_apply, pderivTime₂_apply]
    exact (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd α k r γ η).hasDerivAt
  have hdS₁i_hd : ∀ r l γ η,
      HasDerivAt (fun s ↦ (todaS₁ G t₁ (Function.update t₂ α (t₂ α + s))).unitriInv r l γ η)
        (pderivBlockMat₂ α (fun s₁ s₂ ↦ (todaS₁ G s₁ s₂).unitriInv) t₁ t₂ r l γ η) 0 :=
    fun r l γ η ↦ by
      rw [pderivBlockMat₂_apply, pderivTime₂_apply]
      exact (differentiableAt_unitriInv_todaS₁₂ hG ht₁ ht₂ hqd α r l γ η).hasDerivAt
  have hdS₁i_eq := pderiv_unitriInv_todaS₁_of_pderiv (G := G) (t₁ := t₁) (t₂ := t₂)
    (f₁ := fun _ ↦ t₁) (f₂ := fun s ↦ Function.update t₂ α (t₂ α + s))
    rfl (update_add_zero t₂ α)
    (dS₁ := pderivBlockMat₂ α (todaS₁ G) t₁ t₂)
    (dS₁i := pderivBlockMat₂ α (fun s₁ s₂ ↦ (todaS₁ G s₁ s₂).unitriInv) t₁ t₂)
    hdS₁.isLowerTriangular hdS₁_hd hdS₁i_hd
  rw [(sato_wilson hG ht₁ ht₂ hqd α).2.1] at hdS₁i_eq
  exact GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₂_apply, pderivTime₂_apply]
    exact (pderiv_laxPow₁_of_pderiv_todaS₁ (G := G) (t₁ := t₁) (t₂ := t₂)
      (f₁ := fun _ ↦ t₁) (f₂ := fun s ↦ Function.update t₂ α (t₂ α + s))
      rfl (update_add_zero t₂ α) hdS₁.isLowerTriangular
      (isBanded_zsMat₂ G t₁ t₂ α).isRowFinite (pderivBlockMat₂_todaS₁_eq hG ht₁ ht₂ hqd α)
      hdS₁i_eq hdS₁_hd hdS₁i_hd β k l δ η).deriv

/-- First-time Lax evolution equation `∂(L₂)^β/∂t_{1,α} = [B_{1,α}, (L₂)^β]`. -/
theorem pderivBlockMat₁_laxPow₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ laxPow₂ G s₁ s₂ β) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₁ G t₁ t₂ α) (laxPow₂ G t₁ t₂ β) := by
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hdU₂_eq : pderivBlockMat₁ α (tildeS₂ G) t₁ t₂ =
      (zsMat₁ G t₁ t₂ α).mul (tildeS₂ G t₁ t₂) := by
    rw [← (sato_wilson hG ht₁ ht₂ hqd α).2.2.1,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂i.isColFinite, hU₂.isColFinite⟩)),
      tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.mul_one]
  have hdU₂_hd : ∀ k r γ η,
      HasDerivAt (fun s ↦ tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂ k r γ η)
        (pderivBlockMat₁ α (tildeS₂ G) t₁ t₂ k r γ η) 0 := fun k r γ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply]
    exact (differentiableAt_tildeS₂₁ hG ht₁ ht₂ hqd α k r γ η).hasDerivAt
  have hdU₂i_hd : ∀ r l γ η,
      HasDerivAt (fun s ↦ tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂ r l γ η)
        (pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂ r l γ η) 0 := fun r l γ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply]
    exact (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd α r l γ η).hasDerivAt
  exact GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply]
    exact (pderiv_laxPow₂_of_pderiv_tildeS₂ (G := G) (t₁ := t₁) (t₂ := t₂)
      (f₁ := fun s ↦ Function.update t₁ α (t₁ α + s)) (f₂ := fun _ ↦ t₂)
      (update_add_zero t₁ α) rfl
      (isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂) (isBanded_zsMat₁ G t₁ t₂ α).isColFinite
      hdU₂_eq (pderivBlockMat₁_tildeS₂Inv_eq hG ht₁ ht₂ hqd α) hdU₂_hd hdU₂i_hd β k l δ η).deriv

/-- Second-time Lax evolution equation `∂(L₂)^β/∂t_{2,α} = [B_{2,α}, (L₂)^β]`. -/
theorem pderivBlockMat₂_laxPow₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ laxPow₂ G s₁ s₂ β) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₂ G t₁ t₂ α) (laxPow₂ G t₁ t₂ β) := by
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  let Y : GradedBlockMat D ℂ := -(laxPow₂ G t₁ t₂ α).upperPart
  have hY_cf : Y.IsColFinite := fun l ↦ ⟨l + 1, fun k hk ↦ by
    dsimp only [Y]; rw [GradedBlockMat.neg_apply, GradedBlockMat.upperPart_apply]
    simp only [show ¬k ≤ l by omega, ↓reduceIte, neg_zero]⟩
  have hdU₂_eq : pderivBlockMat₂ α (tildeS₂ G) t₁ t₂ = Y.mul (tildeS₂ G t₁ t₂) := by
    dsimp only [Y]
    rw [← (sato_wilson hG ht₁ ht₂ hqd α).2.2.2,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂i.isColFinite, hU₂.isColFinite⟩)),
      tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.mul_one]
  have hdU₂i_eq : pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂ = -((tildeS₂Inv G t₁ t₂).mul Y) := by
    dsimp only [Y]
    rw [pderivBlockMat₂_tildeS₂Inv_eq hG ht₁ ht₂ hqd α, GradedBlockMat.mul_neg, neg_neg]
  have hdU₂_hd : ∀ k r γ η,
      HasDerivAt (fun s ↦ tildeS₂ G t₁ (Function.update t₂ α (t₂ α + s)) k r γ η)
        (pderivBlockMat₂ α (tildeS₂ G) t₁ t₂ k r γ η) 0 := fun k r γ η ↦ by
    rw [pderivBlockMat₂_apply, pderivTime₂_apply]
    exact (differentiableAt_tildeS₂₂ hG ht₁ ht₂ hqd α k r γ η).hasDerivAt
  have hdU₂i_hd : ∀ r l γ η,
      HasDerivAt (fun s ↦ tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s)) r l γ η)
        (pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂ r l γ η) 0 := fun r l γ η ↦ by
    rw [pderivBlockMat₂_apply, pderivTime₂_apply]
    exact (differentiableAt_tildeS₂Inv₂ hG ht₁ ht₂ hqd α r l γ η).hasDerivAt
  have hmain : pderivBlockMat₂ α (fun s₁ s₂ ↦ laxPow₂ G s₁ s₂ β) t₁ t₂ =
      GradedBlockMat.commutator Y (laxPow₂ G t₁ t₂ β) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
      rw [pderivBlockMat₂_apply, pderivTime₂_apply]
      exact (pderiv_laxPow₂_of_pderiv_tildeS₂ (G := G) (t₁ := t₁) (t₂ := t₂)
        (f₁ := fun _ ↦ t₁) (f₂ := fun s ↦ Function.update t₂ α (t₂ α + s))
        rfl (update_add_zero t₂ α)
        (isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂) hY_cf hdU₂_eq hdU₂i_eq
        hdU₂_hd hdU₂i_hd β k l δ η).deriv
  have hY_split : Y = zsMat₂ G t₁ t₂ α - laxPow₂ G t₁ t₂ α := by
    have heq := GradedBlockMat.eq_upperPart_add_strictLowerPart (laxPow₂ G t₁ t₂ α)
    dsimp only [Y]; rw [zsMat₂_def]
    calc -(laxPow₂ G t₁ t₂ α).upperPart
        = (laxPow₂ G t₁ t₂ α).strictLowerPart -
            ((laxPow₂ G t₁ t₂ α).upperPart + (laxPow₂ G t₁ t₂ α).strictLowerPart) := by abel
      _ = (laxPow₂ G t₁ t₂ α).strictLowerPart - laxPow₂ G t₁ t₂ α := by rw [← heq]
  rw [hmain, hY_split,
    commutator_sub_left_of_isColFinite (isBanded_zsMat₂ G t₁ t₂ α).isColFinite
      (isColFinite_laxPow₂ G t₁ t₂ α) (isColFinite_laxPow₂ G t₁ t₂ β),
    commutator_laxPow₂ hqd, sub_zero]

/-- Coordinate first-time first Lax equation `∂L_{1,a}/∂t_{1,α} = [B_{1,α}, L_{1,a}]`. -/
theorem pderivBlockMat₁_laxMat₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (a : Fin D) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ laxMat₁ G s₁ s₂ a) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₁ G t₁ t₂ α) (laxMat₁ G t₁ t₂ a) :=
  pderivBlockMat₁_laxPow₁ hG ht₁ ht₂ hqd α (Finsupp.single a 1)

/-- Coordinate second-time first Lax equation `∂L_{1,a}/∂t_{2,α} = [B_{2,α}, L_{1,a}]`. -/
theorem pderivBlockMat₂_laxMat₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (a : Fin D) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ laxMat₁ G s₁ s₂ a) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₂ G t₁ t₂ α) (laxMat₁ G t₁ t₂ a) :=
  pderivBlockMat₂_laxPow₁ hG ht₁ ht₂ hqd α (Finsupp.single a 1)

/-- Coordinate first-time second Lax equation `∂L_{2,a}/∂t_{1,α} = [B_{1,α}, L_{2,a}]`. -/
theorem pderivBlockMat₁_laxMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (a : Fin D) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ laxMat₂ G s₁ s₂ a) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₁ G t₁ t₂ α) (laxMat₂ G t₁ t₂ a) :=
  pderivBlockMat₁_laxPow₂ hG ht₁ ht₂ hqd α (Finsupp.single a 1)

/-- Coordinate second-time second Lax equation `∂L_{2,a}/∂t_{2,α} = [B_{2,α}, L_{2,a}]`. -/
theorem pderivBlockMat₂_laxMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) (a : Fin D) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ laxMat₂ G s₁ s₂ a) t₁ t₂ =
      GradedBlockMat.commutator (zsMat₂ G t₁ t₂ α) (laxMat₂ G t₁ t₂ a) :=
  pderivBlockMat₂_laxPow₂ hG ht₁ ht₂ hqd α (Finsupp.single a 1)

/-! ### Part 3: Zakharov–Shabat zero-curvature equations and printed-sign counterexample -/

private theorem upperPart_sub {D : ℕ} (A B : GradedBlockMat D ℂ) :
    (A - B).upperPart = A.upperPart - B.upperPart :=
  GradedBlockMat.ext fun k l ↦ by by_cases hkl : k ≤ l <;> simp [hkl]

private theorem strictLowerPart_sub {D : ℕ} (A B : GradedBlockMat D ℂ) :
    (A - B).strictLowerPart = A.strictLowerPart - B.strictLowerPart :=
  GradedBlockMat.ext fun k l ↦ by by_cases hlk : l < k <;> simp [hlk]

private theorem pderivBlockMat₁_upperPart {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ (F s₁ s₂).upperPart) t₁ t₂ =
      (pderivBlockMat₁ α F t₁ t₂).upperPart :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, GradedBlockMat.upperPart_apply]
    by_cases hkl : k ≤ l
    · simp only [GradedBlockMat.upperPart_apply, hkl, ↓reduceIte]
      rw [pderivBlockMat₁_apply, pderivTime₁_apply]
    · simp only [GradedBlockMat.upperPart_apply, hkl, ↓reduceIte, Matrix.zero_apply, deriv_const]

private theorem pderivBlockMat₂_upperPart {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ (F s₁ s₂).upperPart) t₁ t₂ =
      (pderivBlockMat₂ α F t₁ t₂).upperPart :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₂_apply, pderivTime₂_apply, GradedBlockMat.upperPart_apply]
    by_cases hkl : k ≤ l
    · simp only [GradedBlockMat.upperPart_apply, hkl, ↓reduceIte]
      rw [pderivBlockMat₂_apply, pderivTime₂_apply]
    · simp only [GradedBlockMat.upperPart_apply, hkl, ↓reduceIte, Matrix.zero_apply, deriv_const]

private theorem pderivBlockMat₁_strictLowerPart {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ (F s₁ s₂).strictLowerPart) t₁ t₂ =
      (pderivBlockMat₁ α F t₁ t₂).strictLowerPart :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, GradedBlockMat.strictLowerPart_apply]
    by_cases hlk : l < k
    · simp only [GradedBlockMat.strictLowerPart_apply, hlk, ↓reduceIte]
      rw [pderivBlockMat₁_apply, pderivTime₁_apply]
    · simp only [GradedBlockMat.strictLowerPart_apply, hlk, ↓reduceIte, Matrix.zero_apply,
        deriv_const]

private theorem pderivBlockMat₂_strictLowerPart {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ (F s₁ s₂).strictLowerPart) t₁ t₂ =
      (pderivBlockMat₂ α F t₁ t₂).strictLowerPart :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₂_apply, pderivTime₂_apply, GradedBlockMat.strictLowerPart_apply]
    by_cases hlk : l < k
    · simp only [GradedBlockMat.strictLowerPart_apply, hlk, ↓reduceIte]
      rw [pderivBlockMat₂_apply, pderivTime₂_apply]
    · simp only [GradedBlockMat.strictLowerPart_apply, hlk, ↓reduceIte, Matrix.zero_apply,
        deriv_const]

private theorem upperPart_commutator_of_isUpperTriangular {D : ℕ} {U V : GradedBlockMat D ℂ}
    (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular) :
    (GradedBlockMat.commutator U V).upperPart = GradedBlockMat.commutator U V := by
  have hUV : (GradedBlockMat.commutator U V).IsUpperTriangular := fun k l hlk ↦ by
    rw [GradedBlockMat.commutator_def, GradedBlockMat.sub_apply, (hU.mul hV) k l hlk,
      (hV.mul hU) k l hlk, sub_zero]
  exact GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k ≤ l
    · simp [hkl]
    · rw [GradedBlockMat.upperPart_apply, ite_eq_right (by omega),
        hUV k l (Nat.lt_of_not_ge hkl)]

private theorem upperPart_commutator_of_isStrictlyLowerTriangular {D : ℕ}
    {L M : GradedBlockMat D ℂ} (hL : L.IsStrictlyLowerTriangular)
    (hM : M.IsStrictlyLowerTriangular) :
    (GradedBlockMat.commutator L M).upperPart = 0 := by
  have hLM : (L.mul M).IsStrictlyLowerTriangular := fun k l hkl ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL.isLowerTriangular]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk := Finset.mem_range.mp hm
      by_cases hml : m ≤ l
      · rw [hM m l hml, Matrix.mul_zero]
      · rw [hL k m (by omega), Matrix.zero_mul]
  have hML : (M.mul L).IsStrictlyLowerTriangular := fun k l hkl ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hM.isLowerTriangular]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk := Finset.mem_range.mp hm
      by_cases hml : m ≤ l
      · rw [hL m l hml, Matrix.mul_zero]
      · rw [hM k m (by omega), Matrix.zero_mul]
  exact GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k ≤ l
    · rw [GradedBlockMat.upperPart_apply, ite_eq_left hkl, GradedBlockMat.commutator_def,
        GradedBlockMat.sub_apply, hLM k l hkl, hML k l hkl, sub_zero, GradedBlockMat.zero_apply]
    · simp [hkl]

private theorem strictLowerPart_commutator_of_isStrictlyLowerTriangular {D : ℕ}
    {L M : GradedBlockMat D ℂ} (hL : L.IsStrictlyLowerTriangular)
    (hM : M.IsStrictlyLowerTriangular) :
    (GradedBlockMat.commutator L M).strictLowerPart = GradedBlockMat.commutator L M := by
  have hLM : (L.mul M).IsStrictlyLowerTriangular := fun k l hkl ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL.isLowerTriangular]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk := Finset.mem_range.mp hm
      by_cases hml : m ≤ l
      · rw [hM m l hml, Matrix.mul_zero]
      · rw [hL k m (by omega), Matrix.zero_mul]
  have hML : (M.mul L).IsStrictlyLowerTriangular := fun k l hkl ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hM.isLowerTriangular]
    exact Finset.sum_eq_zero fun m hm ↦ by
      have hmk := Finset.mem_range.mp hm
      by_cases hml : m ≤ l
      · rw [hL m l hml, Matrix.mul_zero]
      · rw [hM k m (by omega), Matrix.zero_mul]
  exact GradedBlockMat.ext fun k l ↦ by
    by_cases hlk : l < k
    · simp [hlk]
    · rw [GradedBlockMat.strictLowerPart_apply, ite_eq_right (by omega),
        GradedBlockMat.commutator_def, GradedBlockMat.sub_apply, hLM k l (Nat.le_of_not_gt hlk),
        hML k l (Nat.le_of_not_gt hlk), sub_zero]

private theorem strictLowerPart_commutator_of_isUpperTriangular {D : ℕ} {U V : GradedBlockMat D ℂ}
    (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular) :
    (GradedBlockMat.commutator U V).strictLowerPart = 0 := by
  have hUV : (GradedBlockMat.commutator U V).IsUpperTriangular := fun k l hlk ↦ by
    rw [GradedBlockMat.commutator_def, GradedBlockMat.sub_apply, (hU.mul hV) k l hlk,
      (hV.mul hU) k l hlk, sub_zero]
  exact GradedBlockMat.ext fun k l ↦ by
    by_cases hlk : l < k
    · rw [GradedBlockMat.strictLowerPart_apply, ite_eq_left hlk, hUV k l hlk,
        GradedBlockMat.zero_apply]
    · simp [hlk]

/-- `(1, 1)` Zakharov–Shabat zero-curvature equation
`∂B_{1,β}/∂t_{1,α} - ∂B_{1,α}/∂t_{1,β} - [B_{1,α}, B_{1,β}] = 0`. -/
theorem zakharov_shabat₁₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ β) t₁ t₂ -
      pderivBlockMat₁ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂ -
      GradedBlockMat.commutator (zsMat₁ G t₁ t₂ α) (zsMat₁ G t₁ t₂ β) = 0 := by
  let Lα := laxPow₁ G t₁ t₂ α; let Lβ := laxPow₁ G t₁ t₂ β
  let Bα := zsMat₁ G t₁ t₂ α; let Bβ := zsMat₁ G t₁ t₂ β
  let Mα := Lα.strictLowerPart; let Mβ := Lβ.strictLowerPart
  have hBα_rf := (isBanded_zsMat₁ G t₁ t₂ α).isRowFinite
  have hBβ_rf := (isBanded_zsMat₁ G t₁ t₂ β).isRowFinite
  have hMα_rf :=
    (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart Lα).isLowerTriangular.isRowFinite
  have hMβ_rf :=
    (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart Lβ).isLowerTriangular.isRowFinite
  have hsplit_α : Lα = Bα + Mα := GradedBlockMat.eq_upperPart_add_strictLowerPart Lα
  have hsplit_β : Lβ = Bβ + Mβ := GradedBlockMat.eq_upperPart_add_strictLowerPart Lβ
  have hExpand_L : GradedBlockMat.commutator Lα Lβ =
      GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Mβ +
      GradedBlockMat.commutator Mα Bβ + GradedBlockMat.commutator Mα Mβ := by
    rw [hsplit_α, hsplit_β]
    simp only [GradedBlockMat.commutator_def]
    rw [GradedBlockMat.add_mul_of_isRowFinite hBα_rf hMα_rf (Bβ + Mβ),
      GradedBlockMat.mul_add_of_isRowFinite hBα_rf Bβ Mβ,
      GradedBlockMat.mul_add_of_isRowFinite hMα_rf Bβ Mβ,
      GradedBlockMat.add_mul_of_isRowFinite hBβ_rf hMβ_rf (Bα + Mα),
      GradedBlockMat.mul_add_of_isRowFinite hBβ_rf Bα Mα,
      GradedBlockMat.mul_add_of_isRowFinite hMβ_rf Bα Mα]
    abel
  have hDiff_L : GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα =
      GradedBlockMat.commutator Bα Bβ - GradedBlockMat.commutator Mα Mβ := by
    have h1 : GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα =
        2 • GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Mβ +
          GradedBlockMat.commutator Mα Bβ := by
      rw [hsplit_α, hsplit_β]
      simp only [GradedBlockMat.commutator_def, two_smul]
      rw [GradedBlockMat.mul_add_of_isRowFinite hBα_rf Bβ Mβ,
        GradedBlockMat.add_mul_of_isRowFinite hBβ_rf hMβ_rf Bα,
        GradedBlockMat.mul_add_of_isRowFinite hBβ_rf Bα Mα,
        GradedBlockMat.add_mul_of_isRowFinite hBα_rf hMα_rf Bβ]
      abel
    have h0 : GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Mβ +
        GradedBlockMat.commutator Mα Bβ + GradedBlockMat.commutator Mα Mβ = 0 := by
      rw [← hExpand_L]; exact commutator_laxPow₁ G t₁ t₂ α β
    calc GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα
        = (2 • GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Mβ +
            GradedBlockMat.commutator Mα Bβ) -
          (GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Mβ +
            GradedBlockMat.commutator Mα Bβ + GradedBlockMat.commutator Mα Mβ) := by
          rw [h1, h0, sub_zero]
      _ = GradedBlockMat.commutator Bα Bβ - GradedBlockMat.commutator Mα Mβ := by
          rw [two_smul]; abel
  have hLHS : pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ β) t₁ t₂ -
      pderivBlockMat₁ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂ =
      (GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα).upperPart := by
    simp only [zsMat₁_def]
    rw [pderivBlockMat₁_upperPart, pderivBlockMat₁_upperPart, ← upperPart_sub,
      pderivBlockMat₁_laxPow₁ hG ht₁ ht₂ hqd α β, pderivBlockMat₁_laxPow₁ hG ht₁ ht₂ hqd β α]
  rw [hLHS, hDiff_L, upperPart_sub]
  change (GradedBlockMat.commutator Lα.upperPart Lβ.upperPart).upperPart -
    (GradedBlockMat.commutator Lα.strictLowerPart Lβ.strictLowerPart).upperPart -
    GradedBlockMat.commutator Lα.upperPart Lβ.upperPart = 0
  rw [upperPart_commutator_of_isUpperTriangular (GradedBlockMat.isUpperTriangular_upperPart Lα)
      (GradedBlockMat.isUpperTriangular_upperPart Lβ),
    upperPart_commutator_of_isStrictlyLowerTriangular
      (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart Lα)
      (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart Lβ),
    sub_zero, sub_self]

/-- `(2, 2)` Zakharov–Shabat zero-curvature equation
`∂B_{2,β}/∂t_{2,α} - ∂B_{2,α}/∂t_{2,β} - [B_{2,α}, B_{2,β}] = 0`. -/
theorem zakharov_shabat₂₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂ -
      pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ α) t₁ t₂ -
      GradedBlockMat.commutator (zsMat₂ G t₁ t₂ α) (zsMat₂ G t₁ t₂ β) = 0 := by
  let Lα := laxPow₂ G t₁ t₂ α; let Lβ := laxPow₂ G t₁ t₂ β
  let Uα := Lα.upperPart; let Uβ := Lβ.upperPart
  let Bα := zsMat₂ G t₁ t₂ α; let Bβ := zsMat₂ G t₁ t₂ β
  have hUα_cf := (GradedBlockMat.isUpperTriangular_upperPart Lα).isColFinite
  have hUβ_cf := (GradedBlockMat.isUpperTriangular_upperPart Lβ).isColFinite
  have hBα_cf := (isBanded_zsMat₂ G t₁ t₂ α).isColFinite
  have hBβ_cf := (isBanded_zsMat₂ G t₁ t₂ β).isColFinite
  have hUBα_cf : (Uα + Bα).IsColFinite := fun l ↦ by
    obtain ⟨N₁, h₁⟩ := hUα_cf l; obtain ⟨N₂, h₂⟩ := hBα_cf l
    have h₁' : ∀ m, N₁ ≤ m → Uα m l = 0 := h₁
    have h₂' : ∀ m, N₂ ≤ m → Bα m l = 0 := h₂
    exact ⟨max N₁ N₂, fun m hm ↦ by
      rw [GradedBlockMat.add_apply, h₁' m (le_trans (le_max_left _ _) hm),
        h₂' m (le_trans (le_max_right _ _) hm), add_zero]⟩
  have hUBβ_cf : (Uβ + Bβ).IsColFinite := fun l ↦ by
    obtain ⟨N₁, h₁⟩ := hUβ_cf l; obtain ⟨N₂, h₂⟩ := hBβ_cf l
    have h₁' : ∀ m, N₁ ≤ m → Uβ m l = 0 := h₁
    have h₂' : ∀ m, N₂ ≤ m → Bβ m l = 0 := h₂
    exact ⟨max N₁ N₂, fun m hm ↦ by
      rw [GradedBlockMat.add_apply, h₁' m (le_trans (le_max_left _ _) hm),
        h₂' m (le_trans (le_max_right _ _) hm), add_zero]⟩
  have hsplit_α : Lα = Uα + Bα := GradedBlockMat.eq_upperPart_add_strictLowerPart Lα
  have hsplit_β : Lβ = Uβ + Bβ := GradedBlockMat.eq_upperPart_add_strictLowerPart Lβ
  have hExpand_L : GradedBlockMat.commutator Lα Lβ =
      GradedBlockMat.commutator Uα Uβ + GradedBlockMat.commutator Uα Bβ +
      GradedBlockMat.commutator Bα Uβ + GradedBlockMat.commutator Bα Bβ := by
    rw [hsplit_α, hsplit_β]
    simp only [GradedBlockMat.commutator_def]
    rw [GradedBlockMat.add_mul_of_isColFinite Uα Bα hUBβ_cf,
      mul_add_of_isColFinite Uα hUβ_cf hBβ_cf, mul_add_of_isColFinite Bα hUβ_cf hBβ_cf,
      GradedBlockMat.add_mul_of_isColFinite Uβ Bβ hUBα_cf,
      mul_add_of_isColFinite Uβ hUα_cf hBα_cf, mul_add_of_isColFinite Bβ hUα_cf hBα_cf]
    abel
  have hDiff_L : GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα =
      GradedBlockMat.commutator Bα Bβ - GradedBlockMat.commutator Uα Uβ := by
    have h1 : GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα =
        2 • GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Uβ +
          GradedBlockMat.commutator Uα Bβ := by
      rw [hsplit_α, hsplit_β]
      simp only [GradedBlockMat.commutator_def, two_smul]
      rw [mul_add_of_isColFinite Bα hUβ_cf hBβ_cf,
        GradedBlockMat.add_mul_of_isColFinite Uβ Bβ hBα_cf,
        mul_add_of_isColFinite Bβ hUα_cf hBα_cf,
        GradedBlockMat.add_mul_of_isColFinite Uα Bα hBβ_cf]
      abel
    have h0 : GradedBlockMat.commutator Uα Uβ + GradedBlockMat.commutator Uα Bβ +
        GradedBlockMat.commutator Bα Uβ + GradedBlockMat.commutator Bα Bβ = 0 := by
      rw [← hExpand_L]; exact commutator_laxPow₂ hqd α β
    calc GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα
        = (2 • GradedBlockMat.commutator Bα Bβ + GradedBlockMat.commutator Bα Uβ +
            GradedBlockMat.commutator Uα Bβ) -
          (GradedBlockMat.commutator Uα Uβ + GradedBlockMat.commutator Uα Bβ +
            GradedBlockMat.commutator Bα Uβ + GradedBlockMat.commutator Bα Bβ) := by
          rw [h1, h0, sub_zero]
      _ = GradedBlockMat.commutator Bα Bβ - GradedBlockMat.commutator Uα Uβ := by
          rw [two_smul]; abel
  have hLHS : pderivBlockMat₂ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂ -
      pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ α) t₁ t₂ =
      (GradedBlockMat.commutator Bα Lβ - GradedBlockMat.commutator Bβ Lα).strictLowerPart := by
    simp only [zsMat₂_def]
    rw [pderivBlockMat₂_strictLowerPart, pderivBlockMat₂_strictLowerPart, ← strictLowerPart_sub,
      pderivBlockMat₂_laxPow₂ hG ht₁ ht₂ hqd α β, pderivBlockMat₂_laxPow₂ hG ht₁ ht₂ hqd β α]
  rw [hLHS, hDiff_L, strictLowerPart_sub]
  change (GradedBlockMat.commutator Lα.strictLowerPart Lβ.strictLowerPart).strictLowerPart -
    (GradedBlockMat.commutator Lα.upperPart Lβ.upperPart).strictLowerPart -
    GradedBlockMat.commutator Lα.strictLowerPart Lβ.strictLowerPart = 0
  rw [strictLowerPart_commutator_of_isStrictlyLowerTriangular
      (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart Lα)
      (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart Lβ),
    strictLowerPart_commutator_of_isUpperTriangular
      (GradedBlockMat.isUpperTriangular_upperPart Lα)
      (GradedBlockMat.isUpperTriangular_upperPart Lβ),
    sub_zero, sub_self]

private theorem comm_pderiv_todaS₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ pderivBlockMat₂ β (todaS₁ G) s₁ s₂) t₁ t₂ =
      pderivBlockMat₂ β (fun s₁ s₂ ↦ pderivBlockMat₁ α (todaS₁ G) s₁ s₂) t₁ t₂ :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    let γs₁ : Fin 1 → Fin D →₀ ℕ := fun _ ↦ α
    let γs₂ : Fin 1 → Fin D →₀ ℕ := fun _ ↦ β
    let f : (Fin 2 → ℂ) → ℂ := fun w ↦
      todaS₁ G (stepTime t₁ γs₁ (fun _ ↦ w 0)) (stepTime t₂ γs₂ (fun _ ↦ w 1)) k l δ η
    have hqd_w : IsQuasiDefiniteUpTo
        (todaGram G (stepTime t₁ γs₁ 0) (stepTime t₂ γs₂ 0)) (k + 1) := by
      rw [stepTime_zero, stepTime_zero]; exact (isQuasiDefiniteUpTo_iff _ _).mpr fun r _ ↦ hqd r
    have hcd_step := contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ γs₁ γs₂
      (w₀ := ((0 : Fin 1 → ℂ), (0 : Fin 1 → ℂ))) hqd_w k (Nat.lt_succ_self k) l δ η
    have hlin : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w : Fin 2 → ℂ ↦ ((fun _ : Fin 1 ↦ w 0), (fun _ : Fin 1 ↦ w 1))) :=
      (contDiff_pi.mpr fun _ ↦ ((contDiff_pi.mp contDiff_id) 0).of_le
        (WithTop.coe_le_coe.mpr le_top)).prodMk
        (contDiff_pi.mpr fun _ ↦ ((contDiff_pi.mp contDiff_id) 1).of_le
          (WithTop.coe_le_coe.mpr le_top))
    have hf_cd : ContDiffAt ℂ 2 f 0 :=
      (hcd_step.comp (0 : Fin 2 → ℂ) hlin.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have h1 : pderivBlockMat₁ α (fun s₁ s₂ ↦ pderivBlockMat₂ β (todaS₁ G) s₁ s₂) t₁ t₂ k l δ η =
        pderivScalar 0 (pderivScalar 1 f) 0 := by
      rw [pderivBlockMat₁_apply, pderivTime₁_apply, pderivScalar_def]
      refine congrArg (fun g : ℂ → ℂ ↦ deriv g 0) (funext fun s ↦ ?_)
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, pderivScalar_def]
      refine congrArg (fun g : ℂ → ℂ ↦ deriv g 0) (funext fun u ↦ ?_)
      dsimp only [f]
      have hu0 : Function.update (0 : Fin 2 → ℂ) 0 ((0 : Fin 2 → ℂ) 0 + s) = ![s, 0] := by
        ext i; fin_cases i <;> simp
      have hu1 : Function.update (![s, 0] : Fin 2 → ℂ) 1 ((![s, 0] : Fin 2 → ℂ) 1 + u) =
          ![s, u] := by ext i; fin_cases i <;> simp
      rw [hu0, hu1, (step₁_eq t₁ t₂ α s).1, (step₂_eq t₁ t₂ β u).2]; rfl
    have h2 : pderivBlockMat₂ β (fun s₁ s₂ ↦ pderivBlockMat₁ α (todaS₁ G) s₁ s₂) t₁ t₂ k l δ η =
        pderivScalar 1 (pderivScalar 0 f) 0 := by
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, pderivScalar_def]
      refine congrArg (fun g : ℂ → ℂ ↦ deriv g 0) (funext fun u ↦ ?_)
      rw [pderivBlockMat₁_apply, pderivTime₁_apply, pderivScalar_def]
      refine congrArg (fun g : ℂ → ℂ ↦ deriv g 0) (funext fun s ↦ ?_)
      dsimp only [f]
      have hu1 : Function.update (0 : Fin 2 → ℂ) 1 ((0 : Fin 2 → ℂ) 1 + u) = ![0, u] := by
        ext i; fin_cases i <;> simp
      have hu0 : Function.update (![0, u] : Fin 2 → ℂ) 0 ((![0, u] : Fin 2 → ℂ) 0 + s) =
          ![s, u] := by ext i; fin_cases i <;> simp
      rw [hu1, hu0, (step₁_eq t₁ t₂ α s).1, (step₂_eq t₁ t₂ β u).2]; rfl
    rw [h1, h2, pderivScalar_comm 0 1 hf_cd]

private theorem differentiableAt_zsMat₂₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ)
    (k r : ℕ) (δ : GradeIdx D k) (γ : GradeIdx D r) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β k r δ γ) 0 := by
  let d := β.degree
  by_cases hrk : r < k
  · have hfn : (fun s : ℂ ↦ zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β k r δ γ) =
        fun s ↦ ∑ m ∈ Finset.range (r + d + 1), ∑ η : GradeIdx D m,
          ((tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂).mul
            (spectralPow D β).transpose) k m δ η *
          tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂ m r η γ := funext fun s ↦ by
      rw [zsMat₂_def, GradedBlockMat.strictLowerPart_apply, ite_eq_left hrk, laxPow₂_def,
        GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := r + d + 1)
          (fun m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m r (by dsimp only [d] at hm; omega)),
        Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
    rw [hfn]
    refine DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun η _ ↦
      DifferentiableAt.mul ?_ (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd α m r η γ)
    have hfn2 : (fun s : ℂ ↦ ((tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂).mul
        (spectralPow D β).transpose) k m δ η) =
        fun s ↦ ∑ q ∈ Finset.range (m + d + 1), ∑ ζ : GradeIdx D q,
          tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂ k q δ ζ *
          (spectralPow D β).transpose q m ζ η := funext fun s ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := m + d + 1)
        (fun q hq ↦ (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D β)).2 q m
          (show m + β.degree < q by dsimp only [d] at hq; omega)), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
    rw [hfn2]
    exact DifferentiableAt.fun_sum fun q _ ↦ DifferentiableAt.fun_sum fun ζ _ ↦
      (differentiableAt_tildeS₂₁ hG ht₁ ht₂ hqd α k q δ ζ).mul_const _
  · have hfn : (fun s : ℂ ↦ zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β k r δ γ) =
        fun _ ↦ 0 := funext fun s ↦ by
      rw [zsMat₂_def, GradedBlockMat.strictLowerPart_apply, ite_eq_right hrk, Matrix.zero_apply]
    rw [hfn]; exact differentiableAt_const 0

private theorem differentiableAt_zsMat₁₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α β : Fin D →₀ ℕ)
    (k r : ℕ) (δ : GradeIdx D k) (γ : GradeIdx D r) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α k r δ γ) 0 := by
  let d := α.degree
  by_cases hkr : k ≤ r
  · have hfn : (fun s : ℂ ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α k r δ γ) =
        fun s ↦ ∑ m ∈ Finset.range (k + d + 1), ∑ η : GradeIdx D m,
          ((todaS₁ G t₁ (Function.update t₂ β (t₂ β + s))).mul (spectralPow D α)) k m δ η *
          (todaS₁ G t₁ (Function.update t₂ β (t₂ β + s))).unitriInv m r η γ := funext fun s ↦ by
      rw [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_left hkr, laxPow₁_def,
        GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + d + 1)
          (fun m hm ↦ by
            rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left
              (isLowerUnitriangular_todaS₁ _ _ _).1]
            exact Finset.sum_eq_zero fun q hq ↦ by
              have hqk := Finset.mem_range.mp hq
              rw [(isBanded_spectralPow D α).1 q m
                (show q + α.degree < m by dsimp only [d] at hm; omega), Matrix.mul_zero]),
        Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
    rw [hfn]
    refine DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun η _ ↦
      DifferentiableAt.mul ?_ (differentiableAt_unitriInv_todaS₁₂ hG ht₁ ht₂ hqd β m r η γ)
    have hfn2 : (fun s : ℂ ↦ ((todaS₁ G t₁ (Function.update t₂ β (t₂ β + s))).mul
        (spectralPow D α)) k m δ η) =
        fun s ↦ ∑ q ∈ Finset.range (k + 1), ∑ ζ : GradeIdx D q,
          todaS₁ G t₁ (Function.update t₂ β (t₂ β + s)) k q δ ζ *
          spectralPow D α q m ζ η := funext fun s ↦ by
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_todaS₁ _ _ _).1,
        Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
    rw [hfn2]
    exact DifferentiableAt.fun_sum fun q _ ↦ DifferentiableAt.fun_sum fun ζ _ ↦
      (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd β k q δ ζ).mul_const _
  · have hfn : (fun s : ℂ ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α k r δ γ) =
        fun _ ↦ 0 := funext fun s ↦ by
      rw [zsMat₁_def, GradedBlockMat.upperPart_apply, ite_eq_right hkr, Matrix.zero_apply]
    rw [hfn]; exact differentiableAt_const 0

private theorem pderiv₁_pderiv₂_todaS₁_eq {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α β : Fin D →₀ ℕ)
    (hqd₁ : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α +
      s)) t₂)) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ pderivBlockMat₂ β (todaS₁ G) s₁ s₂) t₁ t₂ =
      (pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂).mul (todaS₁ G t₁ t₂) +
      (zsMat₂ G t₁ t₂ β).mul (pderivBlockMat₁ α (todaS₁ G) t₁ t₂) := by
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd₁.self_of_nhds
  have hd₁_B₂_slt : (pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁
      t₂).IsStrictlyLowerTriangular := fun r c hrc ↦ by
    ext δ η
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply,
      show (fun s ↦ zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β r c δ η) = fun _ ↦ 0 from
        funext fun s ↦ by
          rw [zsMat₂_def, GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart _ r c hrc,
            Matrix.zero_apply],
      deriv_const]
  exact GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    have hhd := deriv_mul_of_row_vanish (N := k + 1)
      (A := fun s ↦ zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β)
      (B := fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂)
      (A' := pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂)
      (B' := pderivBlockMat₁ α (todaS₁ G) t₁ t₂)
      (fun _ m hm ↦ (isBanded_zsMat₂ G _ _ β).1 k m (by omega))
      (fun m hm ↦ hd₁_B₂_slt.isLowerTriangular k m (by omega))
      (fun r _ δ' γ' ↦ by
        rw [pderivBlockMat₁_apply, pderivTime₁_apply]
        exact (differentiableAt_zsMat₂₁ hG ht₁ ht₂ hqd0 α β k r δ' γ').hasDerivAt)
      (fun r _ γ' η' ↦ by
        rw [pderivBlockMat₁_apply, pderivTime₁_apply]
        exact (differentiableAt_todaS₁₁ hG ht₁ ht₂ hqd0 α r l γ' η').hasDerivAt) δ η
    rw [update_add_zero] at hhd
    have hev : (fun s : ℂ ↦
          pderivBlockMat₂ β (todaS₁ G) (Function.update t₁ α (t₁ α + s)) t₂ k l δ η) =ᶠ[𝓝 0]
        fun s ↦ ((zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β).mul
          (todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂)) k l δ η :=
      hqd₁.mono fun s hs ↦ congrArg (fun M : GradedBlockMat D ℂ ↦ M k l δ η)
        (pderivBlockMat₂_todaS₁_eq hG (isEntireTime_update ht₁ α (t₁ α + s)) ht₂ hs β)
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, hev.deriv_eq]; exact hhd.deriv

private theorem pderiv₂_pderiv₁_todaS₁_eq {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α β : Fin D →₀ ℕ)
    (hqd₂ : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ β (t₂ β +
      s)))) :
    pderivBlockMat₂ β (fun s₁ s₂ ↦ pderivBlockMat₁ α (todaS₁ G) s₁ s₂) t₁ t₂ =
      (pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂).mul (todaS₁ G t₁ t₂) +
      (zsMat₁ G t₁ t₂ α).mul (pderivBlockMat₂ β (todaS₁ G) t₁ t₂) -
      (pderivBlockMat₂ β (todaS₁ G) t₁ t₂).mul (spectralPow D α) := by
  let d := α.degree
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd₂.self_of_nhds
  have hd₂S₁ := isStrictlyLowerTriangular_pderiv₂_todaS₁ G β t₁ t₂
  have hd₂_B₁_ut : (pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂).IsBanded d 0 :=
    ⟨fun r c hrc ↦ by
      ext δ η
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, Matrix.zero_apply,
        show (fun s ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α r c δ η) = fun _ ↦ 0 from
          funext fun s ↦ by
            rw [(isBanded_zsMat₁ G _ _ α).1 r c
              (show r + α.degree < c by dsimp only [d] at hrc; omega),
              Matrix.zero_apply], deriv_const],
     fun r c hrc ↦ by
      ext δ η
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, Matrix.zero_apply,
        show (fun s ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α r c δ η) = fun _ ↦ 0 from
          funext fun s ↦ by rw [(isBanded_zsMat₁ G _ _ α).2 r c hrc, Matrix.zero_apply],
        deriv_const]⟩
  exact GradedBlockMat.ext fun k l ↦ Matrix.ext fun δ η ↦ by
    have hhd₁ := deriv_mul_of_row_vanish (N := k + d + 1)
      (A := fun s ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α)
      (B := fun s ↦ todaS₁ G t₁ (Function.update t₂ β (t₂ β + s)))
      (A' := pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂)
      (B' := pderivBlockMat₂ β (todaS₁ G) t₁ t₂)
      (fun _ m hm ↦ (isBanded_zsMat₁ G _ _ α).1 k m
        (show k + α.degree < m by dsimp only [d] at hm; omega))
      (fun m hm ↦ hd₂_B₁_ut.1 k m (by omega))
      (fun r _ δ' γ' ↦ by
        rw [pderivBlockMat₂_apply, pderivTime₂_apply]
        exact (differentiableAt_zsMat₁₂ hG ht₁ ht₂ hqd0 α β k r δ' γ').hasDerivAt)
      (fun r _ γ' η' ↦ by
        rw [pderivBlockMat₂_apply, pderivTime₂_apply]
        exact (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd0 β r l γ' η').hasDerivAt) δ η
    have hhd₂ := deriv_mul_of_row_vanish (N := k + 1)
      (A := fun s ↦ todaS₁ G t₁ (Function.update t₂ β (t₂ β + s)))
      (B := fun _ ↦ spectralPow D α)
      (A' := pderivBlockMat₂ β (todaS₁ G) t₁ t₂) (B' := 0)
      (fun _ m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
      (fun m hm ↦ hd₂S₁.isLowerTriangular k m (by omega))
      (fun r _ δ' γ' ↦ by
        rw [pderivBlockMat₂_apply, pderivTime₂_apply]
        exact (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd0 β k r δ' γ').hasDerivAt)
      (fun r _ γ' η' ↦ hasDerivAt_const (0 : ℂ) (spectralPow D α r l γ' η')) δ η
    rw [update_add_zero] at hhd₁
    rw [update_add_zero, GradedBlockMat.mul_zero, add_zero] at hhd₂
    have hev : (fun s : ℂ ↦
          pderivBlockMat₁ α (todaS₁ G) t₁ (Function.update t₂ β (t₂ β + s)) k l δ η) =ᶠ[𝓝 0]
        fun s ↦ (((zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α).mul
          (todaS₁ G t₁ (Function.update t₂ β (t₂ β + s)))) -
          ((todaS₁ G t₁ (Function.update t₂ β (t₂ β + s))).mul (spectralPow D α))) k l δ η :=
      hqd₂.mono fun s hs ↦ by
        have hsw := pderivBlockMat₁_todaS₁_add_mul_spectralPow hG ht₁
          (isEntireTime_update ht₂ β (t₂ β + s)) hs α
        exact congrArg (fun M : GradedBlockMat D ℂ ↦ M k l δ η) (eq_sub_of_add_eq hsw)
    rw [pderivBlockMat₂_apply, pderivTime₂_apply, hev.deriv_eq]
    simpa only [GradedBlockMat.sub_apply, Matrix.sub_apply] using (hhd₁.fun_sub hhd₂).deriv

/-- `(1, 2)` Zakharov–Shabat zero-curvature equation
`∂B_{2,β}/∂t_{1,α} - ∂B_{1,α}/∂t_{2,β} - [B_{1,α}, B_{2,β}] = 0`. -/
theorem zakharov_shabat₁₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α β : Fin D →₀ ℕ)
    (hqd₁ : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α +
      s)) t₂))
    (hqd₂ : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ β (t₂ β +
      s)))) :
    pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂ -
      pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂ -
      GradedBlockMat.commutator (zsMat₁ G t₁ t₂ α) (zsMat₂ G t₁ t₂ β) = 0 := by
  let d := α.degree
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd₁.self_of_nhds
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hB₁ := isBanded_zsMat₁ G t₁ t₂ α
  have hB₂ := isBanded_zsMat₂ G t₁ t₂ β
  have hd₁_B₂_rf : (pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂).IsRowFinite :=
    fun r ↦ ⟨r + 1, fun c hc ↦ by
      ext δ η
      rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply,
        show (fun s ↦ zsMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ β r c δ η) = fun _ ↦ 0 from
          funext fun s ↦ by rw [(isBanded_zsMat₂ G _ _ β).1 r c (by omega), Matrix.zero_apply],
        deriv_const]⟩
  have hd₂_B₁_rf : (pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂).IsRowFinite :=
    fun r ↦ ⟨r + d + 1, fun c hc ↦ by
      ext δ η
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, Matrix.zero_apply,
        show (fun s ↦ zsMat₁ G t₁ (Function.update t₂ β (t₂ β + s)) α r c δ η) = fun _ ↦ 0 from
          funext fun s ↦ by
            rw [(isBanded_zsMat₁ G _ _ α).1 r c (show r +
              α.degree < c by dsimp only [d] at hc; omega),
              Matrix.zero_apply], deriv_const]⟩
  have hcomm_S₁ := comm_pderiv_todaS₁ hG ht₁ ht₂ hqd0 α β
  have hd₁S₁_sub : pderivBlockMat₁ α (todaS₁ G) t₁ t₂ =
      (zsMat₁ G t₁ t₂ α).mul (todaS₁ G t₁ t₂) - (todaS₁ G t₁ t₂).mul (spectralPow D α) :=
    eq_sub_of_add_eq (pderivBlockMat₁_todaS₁_add_mul_spectralPow hG ht₁ ht₂ hqd0 α)
  rw [pderiv₁_pderiv₂_todaS₁_eq hG ht₁ ht₂ α β hqd₁,
    pderiv₂_pderiv₁_todaS₁_eq hG ht₁ ht₂ α β hqd₂,
    hd₁S₁_sub, pderivBlockMat₂_todaS₁_eq hG ht₁ ht₂ hqd0 β,
    GradedBlockMat.mul_sub_of_isRowFinite hB₂.isRowFinite,
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hB₂.isRowFinite, hB₁.isRowFinite⟩),
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hB₁.isRowFinite, hB₂.isRowFinite⟩),
    ← add_sub_assoc,
    ← GradedBlockMat.add_mul_of_isRowFinite hd₁_B₂_rf (hB₂.isRowFinite.mul hB₁.isRowFinite),
    ← GradedBlockMat.add_mul_of_isRowFinite hd₂_B₁_rf
      (hB₁.isRowFinite.mul hB₂.isRowFinite)] at hcomm_S₁
  have hcancel_sp := congrArg
    (fun M : GradedBlockMat D ℂ ↦
      M + ((zsMat₂ G t₁ t₂ β).mul (todaS₁ G t₁ t₂)).mul (spectralPow D α))
    hcomm_S₁
  rw [← GradedBlockMat.mul_assoc (Or.inl ⟨hB₂.isRowFinite, hS₁.1.isRowFinite⟩),
    sub_add_cancel, sub_add_cancel] at hcancel_sp
  have isRowFinite_add : ∀ {A B : GradedBlockMat D ℂ},
      A.IsRowFinite → B.IsRowFinite → (A + B).IsRowFinite := fun hA hB k ↦ by
    obtain ⟨N₁, h₁⟩ := hA k; obtain ⟨N₂, h₂⟩ := hB k
    exact ⟨max N₁ N₂, fun m hm ↦ by
      rw [GradedBlockMat.add_apply, h₁ m (le_trans (le_max_left _ _) hm),
        h₂ m (le_trans (le_max_right _ _) hm), add_zero]⟩
  have hmul_inv :=
    congrArg (fun M : GradedBlockMat D ℂ ↦ M.mul (todaS₁ G t₁ t₂).unitriInv) hcancel_sp
  rw [GradedBlockMat.mul_assoc
        (Or.inl ⟨isRowFinite_add hd₁_B₂_rf (hB₂.isRowFinite.mul hB₁.isRowFinite),
          hS₁.1.isRowFinite⟩),
    GradedBlockMat.mul_assoc
        (Or.inl ⟨isRowFinite_add hd₂_B₁_rf (hB₁.isRowFinite.mul hB₂.isRowFinite),
          hS₁.1.isRowFinite⟩),
    GradedBlockMat.mul_unitriInv hS₁, GradedBlockMat.mul_one, GradedBlockMat.mul_one] at hmul_inv
  rw [GradedBlockMat.commutator_def]
  calc pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂ -
        pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂ -
        ((zsMat₁ G t₁ t₂ α).mul (zsMat₂ G t₁ t₂ β) -
          (zsMat₂ G t₁ t₂ β).mul (zsMat₁ G t₁ t₂ α))
      = (pderivBlockMat₁ α (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ β) t₁ t₂ +
          (zsMat₂ G t₁ t₂ β).mul (zsMat₁ G t₁ t₂ α)) -
        (pderivBlockMat₂ β (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ α) t₁ t₂ +
          (zsMat₁ G t₁ t₂ α).mul (zsMat₂ G t₁ t₂ β)) := by abel
    _ = 0 := sub_eq_zero.mpr hmul_inv

/-- `(2, 1)` Zakharov–Shabat zero-curvature equation
`∂B_{1,β}/∂t_{2,α} - ∂B_{2,α}/∂t_{1,β} - [B_{2,α}, B_{1,β}] = 0`. -/
theorem zakharov_shabat₂₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α β : Fin D →₀ ℕ)
    (hqd₁ : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ β (t₁ β +
      s)) t₂))
    (hqd₂ : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α +
      s)))) :
    pderivBlockMat₂ α (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ β) t₁ t₂ -
      pderivBlockMat₁ β (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ α) t₁ t₂ -
      GradedBlockMat.commutator (zsMat₂ G t₁ t₂ α) (zsMat₁ G t₁ t₂ β) = 0 := by
  have h12 := zakharov_shabat₁₂ hG ht₁ ht₂ β α hqd₁ hqd₂
  have hneg := congrArg Neg.neg h12
  rw [neg_zero] at hneg
  simp only [GradedBlockMat.commutator_def] at hneg ⊢
  calc pderivBlockMat₂ α (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ β) t₁ t₂ -
        pderivBlockMat₁ β (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ α) t₁ t₂ -
        ((zsMat₂ G t₁ t₂ α).mul (zsMat₁ G t₁ t₂ β) -
          (zsMat₁ G t₁ t₂ β).mul (zsMat₂ G t₁ t₂ α))
      = -(pderivBlockMat₁ β (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ α) t₁ t₂ -
          pderivBlockMat₂ α (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ β) t₁ t₂ -
          ((zsMat₁ G t₁ t₂ β).mul (zsMat₂ G t₁ t₂ α) -
            (zsMat₂ G t₁ t₂ α).mul (zsMat₁ G t₁ t₂ β))) := by abel
    _ = 0 := hneg

/-- Concrete witness at `D = 1, G = 1, t = 0` refuting the printed `+` sign in the
Zakharov–Shabat equation `∂_{1,e₀} B_{2,e₀} - ∂_{2,e₀} B_{1,e₀} + [B_{1,e₀}, B_{2,e₀}] = 0`. -/
theorem zakharov_shabat_printed_sign_ne_zero :
    let e₀ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let G : GradedBlockMat 1 ℂ := 1
    pderivBlockMat₁ e₀ (fun s₁ s₂ ↦ zsMat₂ G s₁ s₂ e₀) 0 0 -
      pderivBlockMat₂ e₀ (fun s₁ s₂ ↦ zsMat₁ G s₁ s₂ e₀) 0 0 +
      GradedBlockMat.commutator (zsMat₁ G 0 0 e₀) (zsMat₂ G 0 0 e₀) ≠ 0 := by
  intro e₀ G hzero
  have hG : IsExpBoundedMat G := ⟨1, 1, zero_le_one, le_rfl, fun k l α β ↦ by
    dsimp only [G]
    by_cases hkl : k = l
    · subst hkl; rw [GradedBlockMat.one_apply_diag, one_pow, mul_one]
      by_cases hab : α = β <;> simp [Matrix.one_apply, hab]
    · simp [GradedBlockMat.one_apply_of_ne hkl]⟩
  have hqd1 : ∀ s : ℂ, IsQuasiDefiniteMat (todaGram G (Function.update 0 e₀ (0 + s)) 0) := by
    intro s m
    have hgram : todaGram G (Function.update 0 e₀ (0 + s)) 0 =
        vacuumWave (Function.update 0 e₀ (0 + s)) := by
      rw [todaGram_def, neg_zero, vacuumWave_zero, GradedBlockMat.transpose_one,
        GradedBlockMat.mul_one]; dsimp only [G]; rw [GradedBlockMat.mul_one]
    rw [hgram, GradedBlockMat.det_trunc_of_isUpperTriangular (isUpperTriangular_vacuumWave _)]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    rw [vacuumWave_diag, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have hqd2 : ∀ s : ℂ, IsQuasiDefiniteMat (todaGram G 0 (Function.update 0 e₀ (0 + s))) := by
    intro s m
    have hgram : todaGram G 0 (Function.update (0 : TimeSeq 1) e₀ (0 + s)) =
        (vacuumWave (-(Function.update (0 : TimeSeq 1) e₀ (0 + s)))).transpose := by
      rw [todaGram_def, vacuumWave_zero, GradedBlockMat.one_mul]; dsimp only [G]
      rw [GradedBlockMat.one_mul]
    rw [hgram, GradedBlockMat.det_trunc_of_isLowerTriangular
      (GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_vacuumWave _))]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    rw [GradedBlockMat.transpose_apply, vacuumWave_diag, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  have h12 := zakharov_shabat₁₂ hG isEntireTime_zero isEntireTime_zero e₀ e₀
    (Filter.Eventually.of_forall hqd1) (Filter.Eventually.of_forall hqd2)
  rw [sub_eq_zero.mp h12] at hzero
  have hunitri1 : (1 : GradedBlockMat 1 ℂ).unitriInv = 1 := by
    rw [← GradedBlockMat.mul_one (1 : GradedBlockMat 1 ℂ).unitriInv,
      GradedBlockMat.unitriInv_mul GradedBlockMat.isLowerUnitriangular_one]
  have hbdiag1 : (1 : GradedBlockMat 1 ℂ).blockDiagInv = 1 := by
    rw [← GradedBlockMat.mul_one (1 : GradedBlockMat 1 ℂ).blockDiagInv,
      GradedBlockMat.blockDiagInv_mul GradedBlockMat.isBlockDiag_one fun _ ↦ by simp]
  have hgb1 : IsGaussBorelFactorization (1 : GradedBlockMat 1 ℂ) 1 1 1 :=
    ⟨GradedBlockMat.isLowerUnitriangular_one, GradedBlockMat.isLowerUnitriangular_one,
     GradedBlockMat.isBlockDiag_one, fun _ ↦ by simp,
     by rw [hunitri1, GradedBlockMat.transpose_one, GradedBlockMat.mul_one, GradedBlockMat.one_mul]⟩
  have hgram0 : todaGram G 0 0 = 1 := by rw [todaGram_zero]
  obtain ⟨hS₁1, hH1, hS₂1⟩ :=
    (isGaussBorelFactorization_of_isQuasiDefiniteMat hgb1.isQuasiDefiniteMat).unique hgb1
  have hS₁0 : todaS₁ G 0 0 = 1 := by rw [todaS₁_def, hgram0]; exact hS₁1
  have hU₂0 : tildeS₂ G 0 0 = 1 := by
    rw [tildeS₂_def, todaH_def, todaS₂_def, hgram0, hH1, hS₂1, hunitri1,
      GradedBlockMat.transpose_one, GradedBlockMat.mul_one]
  have hU₂i0 : tildeS₂Inv G 0 0 = 1 := by
    rw [tildeS₂Inv_def, todaS₂_def, todaH_def, hgram0, hS₂1, hH1,
      GradedBlockMat.transpose_one, hbdiag1, GradedBlockMat.mul_one]
  have hdeg : e₀.degree = 1 := by simp [e₀]
  have hB₁0 : zsMat₁ G 0 0 e₀ = spectralPow 1 e₀ := by
    rw [zsMat₁_def, laxPow₁_def, hS₁0, hunitri1, GradedBlockMat.one_mul, GradedBlockMat.mul_one]
    exact GradedBlockMat.ext fun k l ↦ by
      by_cases hkl : k ≤ l
      · simp [hkl]
      · have hbd1 : spectralPow 1 e₀ k l = 0 := spectralPow_eq_zero_of_ne (by rw [hdeg]; omega)
        rw [GradedBlockMat.upperPart_apply, ite_eq_right hkl, hbd1]
  have hB₂0 : zsMat₂ G 0 0 e₀ = (spectralPow 1 e₀).transpose := by
    rw [zsMat₂_def, laxPow₂_def, hU₂0, hU₂i0, GradedBlockMat.one_mul, GradedBlockMat.mul_one]
    exact GradedBlockMat.ext fun k l ↦ by
      by_cases hlk : l < k
      · simp [hlk]
      · have hbd2 : (spectralPow 1 e₀).transpose k l = 0 := by
          rw [GradedBlockMat.transpose_apply, spectralPow_eq_zero_of_ne (by rw [hdeg]; omega),
            Matrix.transpose_zero]
        rw [GradedBlockMat.strictLowerPart_apply, ite_eq_right hlk, hbd2]
  let α₀ : GradeIdx 1 0 := ⟨0, rfl⟩
  let α₁ : GradeIdx 1 1 := ⟨e₀, by simp [e₀]⟩
  have hα : α₀.val + e₀ = α₁.val := zero_add e₀
  have h00 := congrArg (fun M : GradedBlockMat 1 ℂ ↦ M 0 0 α₀ α₀) hzero
  rw [GradedBlockMat.add_apply, Matrix.add_apply, GradedBlockMat.zero_apply, Matrix.zero_apply,
    hB₁0, hB₂0, GradedBlockMat.commutator_def, GradedBlockMat.sub_apply, Matrix.sub_apply] at h00
  have h12_00 : ((spectralPow 1 e₀).mul (spectralPow 1 e₀).transpose) 0 0 α₀ α₀ = 1 := by
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := 2)
      (fun m hm ↦ (isBanded_spectralPow 1 e₀).1 0 m (by rw [hdeg]; omega)), Matrix.sum_apply,
      Finset.sum_eq_single 1 (fun m _ hm ↦ by
        rw [spectralPow_eq_zero_of_ne (by rw [hdeg]; omega), Matrix.zero_mul,
          Matrix.zero_apply])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      Matrix.mul_apply, Fintype.sum_eq_single α₁ (fun η hη ↦ by
        rw [spectralPow_apply, ite_eq_right fun h ↦ hη (GradeIdx.ext (h.symm.trans hα)),
          zero_mul]),
      GradedBlockMat.transpose_apply, Matrix.transpose_apply, spectralPow_apply,
      ite_eq_left hα, one_mul]
  have h21_00 : ((spectralPow 1 e₀).transpose.mul (spectralPow 1 e₀)) 0 0 α₀ α₀ = 0 := by
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := 0) (fun m _ ↦ by
      rw [GradedBlockMat.transpose_apply, spectralPow_eq_zero_of_ne (by rw [hdeg]; omega),
        Matrix.transpose_zero]), Finset.sum_range_zero, Matrix.zero_apply]
  rw [h12_00, h21_00, sub_zero] at h00
  norm_num at h00

end Papers.arxiv_1511_09129
