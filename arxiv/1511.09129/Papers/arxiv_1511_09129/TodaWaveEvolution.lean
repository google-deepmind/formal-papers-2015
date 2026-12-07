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

public import Papers.arxiv_1511_09129.TodaBaker
public import Papers.arxiv_1511_09129.TodaBilinear

/-!
# Integrable Toda Hierarchy: Wave Matrix Evolutionary Linear Systems

This module formalizes the wave matrix and inverse wave matrix evolutionary linear systems
from Subsection 4.2 of Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations
for multivariate orthogonal polynomials and multispectral Toda hierarchies*
(`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `pderivBlockMat₁_waveMat₁`, `pderivBlockMat₂_waveMat₁`, `pderivBlockMat₁_waveMat₂`,
  `pderivBlockMat₂_waveMat₂`: evolutionary linear systems for the dressed wave matrices `W₁, W₂`.
* `pderivBlockMat₁_waveMat₁Inv`, `pderivBlockMat₂_waveMat₁Inv`, `pderivBlockMat₁_waveMat₂Inv`,
  `pderivBlockMat₂_waveMat₂Inv`: evolutionary linear systems for the inverse wave matrices
  `W₁⁻¹, W₂⁻¹`.

## Source correspondence

* `main.tex`, Subsection 4.2, Proposition 4.7
  (`\label{pro:integrable}`, lines 2137–2163).
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Internal smoothness, finite-sum differentiation, and algebraic helpers -/

theorem update_add_zero {D : ℕ} (t : TimeSeq D) (α : Fin D →₀ ℕ) :
    Function.update t α (t α + 0) = t := by
  ext ξ; by_cases h : ξ = α <;> simp [h]

theorem isEntireTime_update {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (α : Fin D →₀ ℕ) (c : ℂ) : IsEntireTime (Function.update t α c) := by
  intro R hR
  refine (ht R hR).congr_cofinite ?_
  filter_upwards [Filter.eventually_cofinite.mpr (by simp : {γ | ¬γ ≠ α}.Finite)] with γ hγ
  rw [Function.update_of_ne hγ]

theorem step₁_eq {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) (s : ℂ) :
    Function.update t₁ α (t₁ α + s) = stepTime t₁ (fun _ : Fin 1 ↦ α) (fun _ ↦ s) ∧
      t₂ = stepTime t₂ Fin.elim0 0 :=
  ⟨by ext ξ; by_cases h : ξ = α <;> simp [stepTime_def, h], by ext ξ; simp [stepTime_def]⟩

theorem step₂_eq {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ) (s : ℂ) :
    t₁ = stepTime t₁ Fin.elim0 0 ∧
      Function.update t₂ α (t₂ α + s) = stepTime t₂ (fun _ : Fin 1 ↦ α) (fun _ ↦ s) :=
  ⟨by ext ξ; simp [stepTime_def], by ext ξ; by_cases h : ξ = α <;> simp [stepTime_def, h]⟩

private theorem hqdUpTo_step₁0 {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (α : Fin D →₀ ℕ) {N : ℕ} (hqd : ∀ r < N, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    IsQuasiDefiniteUpTo
      (todaGram G (stepTime t₁ (fun _ : Fin 1 ↦ α) (fun _ ↦ 0)) (stepTime t₂ Fin.elim0 0)) N := by
  rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, stepTime_zero, stepTime_zero]
  exact (isQuasiDefiniteUpTo_iff _ _).mpr hqd

private theorem hqdUpTo_step₂0 {D : ℕ} {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (α : Fin D →₀ ℕ) {N : ℕ} (hqd : ∀ r < N, ((todaGram G t₁ t₂).trunc r).det ≠ 0) :
    IsQuasiDefiniteUpTo
      (todaGram G (stepTime t₁ Fin.elim0 0) (stepTime t₂ (fun _ : Fin 1 ↦ α) (fun _ ↦ 0))) N := by
  rw [show (fun _ : Fin 1 ↦ (0 : ℂ)) = 0 from rfl, stepTime_zero, stepTime_zero]
  exact (isQuasiDefiniteUpTo_iff _ _).mpr hqd

private theorem differentiableAt_of_step₁ {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → ℂ)
    (hF : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) ↦
      F (stepTime t₁ (fun _ ↦ α) w.1) (stepTime t₂ Fin.elim0 w.2)) ((fun _ ↦ 0), 0)) :
    DifferentiableAt ℂ (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂) 0 := by
  have hfn : (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂) =
      (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) ↦
        F (stepTime t₁ (fun _ ↦ α) w.1) (stepTime t₂ Fin.elim0 w.2)) ∘
      fun s : ℂ ↦ ((fun _ : Fin 1 ↦ s), (0 : Fin 0 → ℂ)) :=
    funext fun s ↦ by dsimp only [Function.comp_apply]; rw [(step₁_eq t₁ t₂ α s).1, stepTime_zero]
  rw [hfn]; exact (hF.differentiableAt (by simp)).comp (0 : ℂ)
    ((differentiableAt_pi.mpr fun _ ↦ differentiableAt_id).prodMk (differentiableAt_const 0))

private theorem differentiableAt_of_step₂ {D : ℕ} (t₁ t₂ : TimeSeq D) (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → ℂ)
    (hF : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) ↦
      F (stepTime t₁ Fin.elim0 w.1) (stepTime t₂ (fun _ ↦ α) w.2)) (0, (fun _ ↦ 0))) :
    DifferentiableAt ℂ (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s))) 0 := by
  have hfn : (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s))) =
      (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) ↦
        F (stepTime t₁ Fin.elim0 w.1) (stepTime t₂ (fun _ ↦ α) w.2)) ∘
      fun s : ℂ ↦ ((0 : Fin 0 → ℂ), (fun _ : Fin 1 ↦ s)) :=
    funext fun s ↦ by dsimp only [Function.comp_apply]; rw [(step₂_eq t₁ t₂ α s).2, stepTime_zero]
  rw [hfn]; exact (hF.differentiableAt (by simp)).comp (0 : ℂ)
    ((differentiableAt_const 0).prodMk (differentiableAt_pi.mpr fun _ ↦ differentiableAt_id))

theorem differentiableAt_todaS₁₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ (fun s : ℂ ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂ k l β γ) 0 :=
  differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ todaS₁ G s₁ s₂ k l β γ)
    (contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
      (w₀ := ((fun _ : Fin 1 ↦ 0), 0)) (hqdUpTo_step₁0 α fun m _ ↦ hqd m)
      k (Nat.lt_succ_self k) l β γ)

theorem differentiableAt_todaS₁₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ (fun s : ℂ ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)) k l β γ) 0 :=
  differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ todaS₁ G s₁ s₂ k l β γ)
    (contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
      (w₀ := (0, (fun _ : Fin 1 ↦ 0))) (hqdUpTo_step₂0 α fun m _ ↦ hqd m)
      k (Nat.lt_succ_self k) l β γ)

theorem differentiableAt_unitriInv_todaS₁₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ (todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂).unitriInv k l β γ) 0 :=
  differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ (todaS₁ G s₁ s₂).unitriInv k l β γ)
    (contDiffAt_stepGram_unitriInv_todaS₁ hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
      (w₀ := ((fun _ : Fin 1 ↦ 0), 0)) (hqdUpTo_step₁0 α fun m _ ↦ hqd m)
      (k - l) k l (Nat.lt_succ_self k) β γ le_rfl)

theorem differentiableAt_unitriInv_todaS₁₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ (todaS₁ G t₁ (Function.update t₂ α (t₂ α + s))).unitriInv k l β γ) 0 :=
  differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ (todaS₁ G s₁ s₂).unitriInv k l β γ)
    (contDiffAt_stepGram_unitriInv_todaS₁ hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
      (w₀ := (0, (fun _ : Fin 1 ↦ 0))) (hqdUpTo_step₂0 α fun m _ ↦ hqd m)
      (k - l) k l (Nat.lt_succ_self k) β γ le_rfl)

theorem differentiableAt_tildeS₂₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ (fun s : ℂ ↦ tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂ k l β γ) 0 :=
  differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ tildeS₂ G s₁ s₂ k l β γ)
    (contDiffAt_stepGram_tildeS₂ hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
      (w₀ := ((fun _ : Fin 1 ↦ 0), 0)) (hqdUpTo_step₁0 α fun m _ ↦ hqd m)
      k l (Nat.lt_succ_self l) β γ)

theorem differentiableAt_tildeS₂₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ (fun s : ℂ ↦ tildeS₂ G t₁ (Function.update t₂ α (t₂ α + s)) k l β γ) 0 :=
  differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ tildeS₂ G s₁ s₂ k l β γ)
    (contDiffAt_stepGram_tildeS₂ hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
      (w₀ := (0, (fun _ : Fin 1 ↦ 0))) (hqdUpTo_step₂0 α fun m _ ↦ hqd m)
      k l (Nat.lt_succ_self l) β γ)

theorem differentiableAt_tildeS₂Inv₁ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂ k l β γ) 0 :=
  differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ tildeS₂Inv G s₁ s₂ k l β γ)
    (contDiffAt_stepGram_tildeS₂Inv hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
      (w₀ := ((fun _ : Fin 1 ↦ 0), 0)) (hqdUpTo_step₁0 α fun m _ ↦ hqd m)
      k l (Nat.lt_succ_self (l + 1)) β γ)

theorem differentiableAt_tildeS₂Inv₂ {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s)) k l β γ) 0 :=
  differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ tildeS₂Inv G s₁ s₂ k l β γ)
    (contDiffAt_stepGram_tildeS₂Inv hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
      (w₀ := (0, (fun _ : Fin 1 ↦ 0))) (hqdUpTo_step₂0 α fun m _ ↦ hqd m)
      k l (Nat.lt_succ_self (l + 1)) β γ)

theorem deriv_mul_of_row_vanish {D : ℕ} {A B : ℂ → GradedBlockMat D ℂ}
    {A' B' : GradedBlockMat D ℂ} {k l N : ℕ}
    (hvan : ∀ s m, N ≤ m → A s k m = 0) (hvan' : ∀ m, N ≤ m → A' k m = 0)
    (hA : ∀ r < N, ∀ β γ, HasDerivAt (fun s ↦ A s k r β γ) (A' k r β γ) 0)
    (hB : ∀ r < N, ∀ γ δ, HasDerivAt (fun s ↦ B s r l γ δ) (B' r l γ δ) 0)
    (β : GradeIdx D k) (δ : GradeIdx D l) :
    HasDerivAt (fun s ↦ ((A s).mul (B s)) k l β δ)
      ((A'.mul (B 0) + (A 0).mul B') k l β δ) 0 := by
  have hfn : (fun s ↦ ((A s).mul (B s)) k l β δ) =
      fun s ↦ ∑ r ∈ Finset.range N, ∑ γ : GradeIdx D r, A s k r β γ * B s r l γ δ :=
    funext fun s ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish (A s) (B s) (hvan s), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
  rw [hfn, GradedBlockMat.add_apply, Matrix.add_apply,
    GradedBlockMat.mul_apply_eq_sum_of_row_vanish A' (B 0) hvan',
    GradedBlockMat.mul_apply_eq_sum_of_row_vanish (A 0) B' (hvan 0),
    Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
  refine (HasDerivAt.fun_sum fun r hr ↦ HasDerivAt.fun_sum fun γ _ ↦
    (hA r (Finset.mem_range.mp hr) β γ).mul (hB r (Finset.mem_range.mp hr) γ δ)).congr_deriv ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

theorem deriv_mul_of_col_vanish {D : ℕ} {A B : ℂ → GradedBlockMat D ℂ}
    {A' B' : GradedBlockMat D ℂ} {k l N : ℕ}
    (hvan : ∀ s m, N ≤ m → B s m l = 0) (hvan' : ∀ m, N ≤ m → B' m l = 0)
    (hA : ∀ r < N, ∀ β γ, HasDerivAt (fun s ↦ A s k r β γ) (A' k r β γ) 0)
    (hB : ∀ r < N, ∀ γ δ, HasDerivAt (fun s ↦ B s r l γ δ) (B' r l γ δ) 0)
    (β : GradeIdx D k) (δ : GradeIdx D l) :
    HasDerivAt (fun s ↦ ((A s).mul (B s)) k l β δ)
      ((A'.mul (B 0) + (A 0).mul B') k l β δ) 0 := by
  have hfn : (fun s ↦ ((A s).mul (B s)) k l β δ) =
      fun s ↦ ∑ r ∈ Finset.range N, ∑ γ : GradeIdx D r, A s k r β γ * B s r l γ δ :=
    funext fun s ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish (A s) (B s) (hvan s), Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
  rw [hfn, GradedBlockMat.add_apply, Matrix.add_apply,
    GradedBlockMat.mul_apply_eq_sum_of_col_vanish A' (B 0) (hvan 0),
    GradedBlockMat.mul_apply_eq_sum_of_col_vanish (A 0) B' hvan',
    Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
  refine (HasDerivAt.fun_sum fun r hr ↦ HasDerivAt.fun_sum fun γ _ ↦
    (hA r (Finset.mem_range.mp hr) β γ).mul (hB r (Finset.mem_range.mp hr) γ δ)).congr_deriv ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

theorem isStrictlyLowerTriangular_pderiv₁_todaS₁ {D : ℕ} (G : GradedBlockMat D ℂ)
    (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    (pderivBlockMat₁ α (todaS₁ G) t₁ t₂).IsStrictlyLowerTriangular := fun r c hrc ↦ by
  ext δ η; rw [pderivBlockMat₁_apply, pderivTime₁_apply,
    show (fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) =
      fun _ ↦ (1 : GradedBlockMat D ℂ) r c δ η from funext fun s ↦ by
      by_cases h : r = c
      · subst h; rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_todaS₁ _ _ _).2 r]
      · rw [GradedBlockMat.one_apply_of_ne h,
          (isLowerUnitriangular_todaS₁ _ _ _).1 r c (by omega)], deriv_const]; rfl

theorem isStrictlyLowerTriangular_pderiv₂_todaS₁ {D : ℕ} (G : GradedBlockMat D ℂ)
    (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).IsStrictlyLowerTriangular := fun r c hrc ↦ by
  ext δ η; rw [pderivBlockMat₂_apply, pderivTime₂_apply,
    show (fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) =
      fun _ ↦ (1 : GradedBlockMat D ℂ) r c δ η from funext fun s ↦ by
      by_cases h : r = c
      · subst h; rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_todaS₁ _ _ _).2 r]
      · rw [GradedBlockMat.one_apply_of_ne h,
          (isLowerUnitriangular_todaS₁ _ _ _).1 r c (by omega)], deriv_const]; rfl

theorem isUpperTriangular_pderiv₁_tildeS₂ {D : ℕ} (G : GradedBlockMat D ℂ)
    (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    (pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).IsUpperTriangular := fun r c hrc ↦ by
  ext δ η; rw [pderivBlockMat₁_apply, pderivTime₁_apply,
    show (fun s ↦ tildeS₂ G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) = fun _ ↦ 0 from
      funext fun s ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
    deriv_const]; rfl

theorem isUpperTriangular_pderiv₂_tildeS₂ {D : ℕ} (G : GradedBlockMat D ℂ)
    (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    (pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).IsUpperTriangular := fun r c hrc ↦ by
  ext δ η; rw [pderivBlockMat₂_apply, pderivTime₂_apply,
    show (fun s ↦ tildeS₂ G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) = fun _ ↦ 0 from
      funext fun s ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
    deriv_const]; rfl

theorem isUpperTriangular_pderiv₁_tildeS₂Inv {D : ℕ} (G : GradedBlockMat D ℂ)
    (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    (pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂).IsUpperTriangular := fun r c hrc ↦ by
  ext δ η; rw [pderivBlockMat₁_apply, pderivTime₁_apply,
    show (fun s ↦ tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂ r c δ η) = fun _ ↦ 0 from
      funext fun s ↦ by rw [isUpperTriangular_tildeS₂Inv _ _ _ r c hrc, Matrix.zero_apply],
    deriv_const]; rfl

theorem isUpperTriangular_pderiv₂_tildeS₂Inv {D : ℕ} (G : GradedBlockMat D ℂ)
    (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    (pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂).IsUpperTriangular := fun r c hrc ↦ by
  ext δ η; rw [pderivBlockMat₂_apply, pderivTime₂_apply,
    show (fun s ↦ tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s)) r c δ η) = fun _ ↦ 0 from
      funext fun s ↦ by rw [isUpperTriangular_tildeS₂Inv _ _ _ r c hrc, Matrix.zero_apply],
    deriv_const]; rfl

theorem pderivBlockMat₁_todaS₁_add_mul_spectralPow {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (todaS₁ G) t₁ t₂ + (todaS₁ G t₁ t₂).mul (spectralPow D α) =
      (zsMat₁ G t₁ t₂ α).mul (todaS₁ G t₁ t₂) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hdS₁ := (isStrictlyLowerTriangular_pderiv₁_todaS₁ G α t₁ t₂).isLowerTriangular.isRowFinite
  have h1 : pderivBlockMat₁ α (todaS₁ G) t₁ t₂ =
      (-(laxPow₁ G t₁ t₂ α).strictLowerPart).mul (todaS₁ G t₁ t₂) := by
    rw [← (sato_wilson hG ht₁ ht₂ hqd α).1,
      GradedBlockMat.mul_assoc (Or.inl ⟨hdS₁, hS₁i.1.isRowFinite⟩),
      GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.mul_one]
  have h2 : (todaS₁ G t₁ t₂).mul (spectralPow D α) =
      (laxPow₁ G t₁ t₂ α).mul (todaS₁ G t₁ t₂) := by
    rw [laxPow₁_def, GradedBlockMat.mul_assoc
      (Or.inl ⟨hS₁.1.isRowFinite.mul (isBanded_spectralPow D α).isRowFinite, hS₁i.1.isRowFinite⟩),
      GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.mul_one]
  have hsplit : -(laxPow₁ G t₁ t₂ α).strictLowerPart + laxPow₁ G t₁ t₂ α = zsMat₁ G t₁ t₂ α := by
    have heq := GradedBlockMat.eq_upperPart_add_strictLowerPart (laxPow₁ G t₁ t₂ α)
    rw [zsMat₁_def]
    calc -(laxPow₁ G t₁ t₂ α).strictLowerPart + laxPow₁ G t₁ t₂ α
        = -(laxPow₁ G t₁ t₂ α).strictLowerPart +
            ((laxPow₁ G t₁ t₂ α).upperPart + (laxPow₁ G t₁ t₂ α).strictLowerPart) := by
          nth_rw 2 [heq]
      _ = (laxPow₁ G t₁ t₂ α).upperPart := by abel
  have hneg_rf : (-(laxPow₁ G t₁ t₂ α).strictLowerPart).IsRowFinite := fun k ↦
    ⟨k + 1, fun l hl ↦ by
      rw [GradedBlockMat.neg_apply,
        (GradedBlockMat.isStrictlyLowerTriangular_strictLowerPart _).isLowerTriangular k l
          (by omega), neg_zero]⟩
  rw [h1, h2, ← GradedBlockMat.add_mul_of_isRowFinite hneg_rf (isRowFinite_laxPow₁ G t₁ t₂ α),
    hsplit]

theorem pderivBlockMat₂_todaS₁_eq {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (todaS₁ G) t₁ t₂ = (zsMat₂ G t₁ t₂ α).mul (todaS₁ G t₁ t₂) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hdS₁ := (isStrictlyLowerTriangular_pderiv₂_todaS₁ G α t₁ t₂).isLowerTriangular.isRowFinite
  rw [← (sato_wilson hG ht₁ ht₂ hqd α).2.1,
    GradedBlockMat.mul_assoc (Or.inl ⟨hdS₁, hS₁i.1.isRowFinite⟩),
    GradedBlockMat.unitriInv_mul hS₁, GradedBlockMat.mul_one]

theorem mul_add_of_isColFinite {D : ℕ} (A : GradedBlockMat D ℂ)
    {B C : GradedBlockMat D ℂ} (hB : B.IsColFinite) (hC : C.IsColFinite) :
    A.mul (B + C) = A.mul B + A.mul C := GradedBlockMat.ext fun k l ↦ by
  obtain ⟨NB, hNB⟩ := hB l; obtain ⟨NC, hNC⟩ := hC l; let N := max NB NC
  have hNB' : ∀ m, N ≤ m → B m l = 0 := fun m hm ↦ hNB m (le_trans (le_max_left _ _) hm)
  have hNC' : ∀ m, N ≤ m → C m l = 0 := fun m hm ↦ hNC m (le_trans (le_max_right _ _) hm)
  have hBC' : ∀ m, N ≤ m → (B + C) m l = 0 := fun m hm ↦ by
    rw [GradedBlockMat.add_apply, hNB' m hm, hNC' m hm, add_zero]
  rw [GradedBlockMat.add_apply, GradedBlockMat.mul_apply_eq_sum_of_col_vanish A (B + C) hBC',
    GradedBlockMat.mul_apply_eq_sum_of_col_vanish A B hNB',
    GradedBlockMat.mul_apply_eq_sum_of_col_vanish A C hNC', ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ Matrix.mul_add _ _ _

theorem mul_sub_of_isColFinite {D : ℕ} (A : GradedBlockMat D ℂ)
    {B C : GradedBlockMat D ℂ} (hB : B.IsColFinite) (hC : C.IsColFinite) :
    A.mul (B - C) = A.mul B - A.mul C := by
  have hCn : (-C).IsColFinite := fun l ↦ let ⟨N, hN⟩ := hC l
    ⟨N, fun m hm ↦ by rw [GradedBlockMat.neg_apply, hN m hm, neg_zero]⟩
  rw [sub_eq_add_neg, mul_add_of_isColFinite A hB hCn, GradedBlockMat.mul_neg, sub_eq_add_neg]

private theorem tildeS₂_mul_tildeS₂Inv_block_of_det_ne_zero {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) {k l : ℕ} (hdet : (todaH G t₁ t₂ k k).det ≠ 0) :
    ((tildeS₂ G t₁ t₂).mul (tildeS₂Inv G t₁ t₂)) k l = (1 : GradedBlockMat D ℂ) k l := by
  have hH := isBlockDiag_todaH G t₁ t₂
  have hHi := (GradedBlockMat.isBlockDiag_blockDiagInv (todaH G t₁ t₂)).isUpperTriangular
  have hS₂ := isLowerUnitriangular_todaS₂ G t₁ t₂
  have hU₂ := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₂ G t₁ t₂)).1
  have hU₂' := GradedBlockMat.isUpperTriangular_transpose_iff.mpr hS₂.1
  have hcancel : (tildeS₂ G t₁ t₂).mul (tildeS₂Inv G t₁ t₂) =
      (todaH G t₁ t₂).mul (todaH G t₁ t₂).blockDiagInv := by
    rw [tildeS₂_def, tildeS₂Inv_def,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite,
        (hU₂'.isColFinite.mul hHi.isColFinite)⟩)),
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂'.isColFinite, hHi.isColFinite⟩)),
      ← GradedBlockMat.transpose_mul, GradedBlockMat.mul_unitriInv hS₂,
      GradedBlockMat.transpose_one, GradedBlockMat.one_mul]
  rw [hcancel, GradedBlockMat.mul_of_isBlockDiag_left hH]
  by_cases hkl : k = l
  · subst hkl; rw [GradedBlockMat.blockDiagInv_apply_diag, GradedBlockMat.one_apply_diag,
      Matrix.mul_nonsing_inv _ (Ne.isUnit hdet)]
  · rw [GradedBlockMat.isBlockDiag_blockDiagInv _ k l hkl, Matrix.mul_zero,
      GradedBlockMat.one_apply_of_ne hkl]

private theorem tildeS₂_mul_tildeS₂Inv_pderiv_eq_zero {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    {s₁ s₂ : ℂ → TimeSeq D} (hs₁ : s₁ 0 = t₁) (hs₂ : s₂ 0 = t₂)
    {dU₂ dU₂i : GradedBlockMat D ℂ} (hdU₂i : dU₂i.IsUpperTriangular)
    (hH_cont : ∀ k (α β : GradeIdx D k),
      ContinuousAt (fun s : ℂ ↦ todaH G (s₁ s) (s₂ s) k k α β) 0)
    (hU₂_hd : ∀ k r β γ, HasDerivAt (fun s ↦ tildeS₂ G (s₁ s) (s₂ s) k r β γ) (dU₂ k r β γ) 0)
    (hU₂i_hd : ∀ r l γ δ,
      HasDerivAt (fun s ↦ tildeS₂Inv G (s₁ s) (s₂ s) r l γ δ) (dU₂i r l γ δ) 0) :
    dU₂.mul (tildeS₂Inv G t₁ t₂) + (tildeS₂ G t₁ t₂).mul dU₂i = 0 :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
    have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
    have hhd := deriv_mul_of_col_vanish (N := l + 1)
      (A := fun s ↦ tildeS₂ G (s₁ s) (s₂ s)) (B := fun s ↦ tildeS₂Inv G (s₁ s) (s₂ s))
      (A' := dU₂) (B' := dU₂i) (fun s m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m l (by omega))
      (fun m hm ↦ hdU₂i m l (by omega)) (fun r _ ↦ hU₂_hd k r) (fun r _ ↦ hU₂i_hd r l) β δ
    rw [hs₁, hs₂] at hhd
    have hdet_cont : ContinuousAt (fun s : ℂ ↦ (todaH G (s₁ s) (s₂ s) k k).det) 0 := by
      simp_rw [Matrix.det_apply']
      have hterm : ∀ σ : Equiv.Perm (GradeIdx D k),
          ContinuousAt (fun s : ℂ ↦ (σ.sign : ℂ) * ∏ i, todaH G (s₁ s) (s₂ s) k k (σ i) i) 0 :=
        fun σ ↦ (continuousAt_const (y := (σ.sign : ℂ))).mul <| by
          have hprod : ∀ v : Finset (GradeIdx D k),
              ContinuousAt (fun s : ℂ ↦ ∏ i ∈ v, todaH G (s₁ s) (s₂ s) k k (σ i) i) 0 := fun v ↦ by
            induction v using Finset.induction_on with
            | empty => simp [continuousAt_const]
            | insert a u ha ih => simp_rw [Finset.prod_insert ha]; exact (hH_cont k (σ a) a).mul ih
          exact hprod Finset.univ
      have hsum : ∀ w : Finset (Equiv.Perm (GradeIdx D k)),
          ContinuousAt (fun s : ℂ ↦ ∑ σ ∈ w, (σ.sign : ℂ) *
            ∏ i, todaH G (s₁ s) (s₂ s) k k (σ i) i) 0 := fun w ↦ by
        induction w using Finset.induction_on with
        | empty => simp [continuousAt_const]
        | insert σ u hσ ih => simp_rw [Finset.sum_insert hσ]; exact (hterm σ).add ih
      exact hsum Finset.univ
    have hev_det : ∀ᶠ s in 𝓝 (0 : ℂ), (todaH G (s₁ s) (s₂ s) k k).det ≠ 0 :=
      hdet_cont.eventually_ne (by rw [hs₁, hs₂, todaH_def]; exact (hf.regularH k).ne_zero)
    have hev_eq : (fun s : ℂ ↦
        ((tildeS₂ G (s₁ s) (s₂ s)).mul (tildeS₂Inv G (s₁ s) (s₂ s))) k l β δ) =ᶠ[𝓝 0]
        fun _ ↦ (1 : GradedBlockMat D ℂ) k l β δ := hev_det.mono fun s hs ↦
      congrArg (fun M : Matrix (GradeIdx D k) (GradeIdx D l) ℂ ↦ M β δ)
        (tildeS₂_mul_tildeS₂Inv_block_of_det_ne_zero G (s₁ s) (s₂ s) hs)
    exact hhd.deriv.symm.trans (by rw [hev_eq.deriv_eq, deriv_const]; rfl)

theorem pderivBlockMat₁_tildeS₂Inv_eq {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂ =
      -((tildeS₂Inv G t₁ t₂).mul (zsMat₁ G t₁ t₂ α)) := by
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hdU₂ := isUpperTriangular_pderiv₁_tildeS₂ G α t₁ t₂
  have hdU₂i := isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂
  have hprod := tildeS₂_mul_tildeS₂Inv_pderiv_eq_zero hqd (update_add_zero t₁ α) rfl hdU₂i
    (fun k a b ↦ (differentiableAt_of_step₁ t₁ t₂ α (fun s₁ s₂ ↦ todaH G s₁ s₂ k k a b)
      (contDiffAt_stepGram_todaH hG ht₁ ht₂ (fun _ : Fin 1 ↦ α) Fin.elim0
        (w₀ := ((fun _ : Fin 1 ↦ 0), 0)) (hqdUpTo_step₁0 α fun m _ ↦ hqd m)
        k (Nat.lt_succ_self k) a b)).continuousAt)
    (fun k r β γ ↦ (differentiableAt_tildeS₂₁ hG ht₁ ht₂ hqd α k r β γ).hasDerivAt)
    (fun r l γ δ ↦ (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd α r l γ δ).hasDerivAt)
  have hmul := congrArg (fun M : GradedBlockMat D ℂ ↦ (tildeS₂Inv G t₁ t₂).mul M) hprod
  change (tildeS₂Inv G t₁ t₂).mul
      ((pderivBlockMat₁ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂) +
        (tildeS₂ G t₁ t₂).mul (pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂)) =
    (tildeS₂Inv G t₁ t₂).mul 0 at hmul
  rw [GradedBlockMat.mul_zero,
    mul_add_of_isColFinite _ (hdU₂.isColFinite.mul hU₂i.isColFinite)
      (hU₂.isColFinite.mul hdU₂i.isColFinite),
    (sato_wilson hG ht₁ ht₂ hqd α).2.2.1,
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hdU₂i.isColFinite⟩)),
    tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.one_mul] at hmul
  exact eq_neg_of_add_eq_zero_right hmul

theorem pderivBlockMat₂_tildeS₂Inv_eq {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂ =
      (tildeS₂Inv G t₁ t₂).mul (laxPow₂ G t₁ t₂ α).upperPart := by
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hdU₂ := isUpperTriangular_pderiv₂_tildeS₂ G α t₁ t₂
  have hdU₂i := isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂
  have hprod := tildeS₂_mul_tildeS₂Inv_pderiv_eq_zero hqd rfl (update_add_zero t₂ α) hdU₂i
    (fun k a b ↦ (differentiableAt_of_step₂ t₁ t₂ α (fun s₁ s₂ ↦ todaH G s₁ s₂ k k a b)
      (contDiffAt_stepGram_todaH hG ht₁ ht₂ Fin.elim0 (fun _ : Fin 1 ↦ α)
        (w₀ := (0, (fun _ : Fin 1 ↦ 0))) (hqdUpTo_step₂0 α fun m _ ↦ hqd m)
        k (Nat.lt_succ_self k) a b)).continuousAt)
    (fun k r β γ ↦ (differentiableAt_tildeS₂₂ hG ht₁ ht₂ hqd α k r β γ).hasDerivAt)
    (fun r l γ δ ↦ (differentiableAt_tildeS₂Inv₂ hG ht₁ ht₂ hqd α r l γ δ).hasDerivAt)
  have hmul := congrArg (fun M : GradedBlockMat D ℂ ↦ (tildeS₂Inv G t₁ t₂).mul M) hprod
  change (tildeS₂Inv G t₁ t₂).mul
      ((pderivBlockMat₂ α (tildeS₂ G) t₁ t₂).mul (tildeS₂Inv G t₁ t₂) +
        (tildeS₂ G t₁ t₂).mul (pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂)) =
    (tildeS₂Inv G t₁ t₂).mul 0 at hmul
  rw [GradedBlockMat.mul_zero,
    mul_add_of_isColFinite _ (hdU₂.isColFinite.mul hU₂i.isColFinite)
      (hU₂.isColFinite.mul hdU₂i.isColFinite),
    (sato_wilson hG ht₁ ht₂ hqd α).2.2.2, GradedBlockMat.mul_neg,
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hdU₂i.isColFinite⟩)),
    tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.one_mul] at hmul
  exact (eq_of_neg_add_eq_zero hmul).symm

theorem pderivBlockMat₂_tildeS₂Inv_sub_spectralPow_transpose {D : ℕ}
    {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂ -
        (spectralPow D α).transpose.mul (tildeS₂Inv G t₁ t₂) =
      -((tildeS₂Inv G t₁ t₂).mul (zsMat₂ G t₁ t₂ α)) := by
  have hU₂ := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hspT := (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).isColFinite
  have hconj : (spectralPow D α).transpose.mul (tildeS₂Inv G t₁ t₂) =
      (tildeS₂Inv G t₁ t₂).mul (laxPow₂ G t₁ t₂ α) := by
    rw [laxPow₂_def,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite.mul hspT, hU₂i.isColFinite⟩)),
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂.isColFinite, hspT⟩)),
      tildeS₂Inv_mul_tildeS₂ hqd, GradedBlockMat.one_mul]
  have hsplit : (laxPow₂ G t₁ t₂ α).upperPart - laxPow₂ G t₁ t₂ α = -(zsMat₂ G t₁ t₂ α) := by
    have heq := GradedBlockMat.eq_upperPart_add_strictLowerPart (laxPow₂ G t₁ t₂ α)
    rw [zsMat₂_def]
    calc (laxPow₂ G t₁ t₂ α).upperPart - laxPow₂ G t₁ t₂ α
        = (laxPow₂ G t₁ t₂ α).upperPart -
            ((laxPow₂ G t₁ t₂ α).upperPart + (laxPow₂ G t₁ t₂ α).strictLowerPart) := by
          nth_rw 2 [heq]
      _ = -(laxPow₂ G t₁ t₂ α).strictLowerPart := by abel
  rw [pderivBlockMat₂_tildeS₂Inv_eq hG ht₁ ht₂ hqd α, hconj,
    ← mul_sub_of_isColFinite _ (GradedBlockMat.isUpperTriangular_upperPart _).isColFinite
      (isColFinite_laxPow₂ G t₁ t₂ α), hsplit, GradedBlockMat.mul_neg]

private theorem hasDerivAt_vacuumWave_neg_transpose {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    HasDerivAt (fun s : ℂ ↦ (vacuumWave (-(Function.update t γ (t γ + s)))).transpose k l α β)
      (-((vacuumWave (-t)).transpose.mul (spectralPow D γ).transpose) k l α β) (0 : ℂ) := by
  have hupd : ∀ s : ℂ, -(Function.update t γ (t γ + s)) = Function.update (-t) γ ((-t) γ + (-s)) :=
    fun s ↦ by ext ξ; by_cases h : ξ = γ <;> simp [h, neg_add_rev, add_comm]
  have hfn : (fun s : ℂ ↦ (vacuumWave (-(Function.update t γ (t γ + s)))).transpose k l α β) =
      fun s ↦ vacuumWave (Function.update (-t) γ ((-t) γ + (-s))) l k β α :=
    funext fun s ↦ by rw [hupd, GradedBlockMat.transpose_apply, Matrix.transpose_apply]
  rw [hfn]
  have hd := (hasDerivAt_vacuumWave (-t) γ l k β α).comp_of_eq (0 : ℂ)
    (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
  refine hd.congr_deriv ?_
  have htr := congrArg (fun M : GradedBlockMat D ℂ ↦ M k l α β)
    (GradedBlockMat.transpose_mul (spectralPow D γ) (vacuumWave (-t)))
  simp only [GradedBlockMat.transpose_apply, Matrix.transpose_apply] at htr
  rw [mul_neg_one, ← htr]

theorem matrix_tsum_apply' {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

theorem mul_assoc_of_isRowFinite_summable' {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite)
    (hBC : ∀ r l, ∀ α β, Summable fun m : ℕ ↦ (B r m * C m l) α β) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  GradedBlockMat.ext fun k l ↦ Matrix.ext fun α β ↦ by
    obtain ⟨N, hN⟩ := hA k
    have hBCmat : ∀ r, Summable fun m : ℕ ↦ B r m * C m l := fun r ↦
      Pi.summable.mpr fun γ ↦ Pi.summable.mpr fun δ ↦ hBC r l γ δ
    have hsum_AB : ∀ r ∈ Finset.range N, Summable fun m : ℕ ↦ (A k r * B r m * C m l) α β :=
      fun r _ ↦ by
        simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact summable_sum fun γ _ ↦ (hBC r l γ β).mul_left (A k r α γ)
    have hmat_full : Summable fun m : ℕ ↦ (A.mul B) k m * C m l :=
      Pi.summable.mpr fun α' ↦ Pi.summable.mpr fun β' ↦ by
        simp_rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish A B hN, Matrix.sum_mul,
          Matrix.sum_apply]
        exact summable_sum fun r _ ↦ by
          simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
          exact summable_sum fun γ _ ↦ (hBC r l γ β').mul_left (A k r α' γ)
    rw [GradedBlockMat.mul_def (A.mul B) C, matrix_tsum_apply' hmat_full,
      GradedBlockMat.mul_apply_eq_sum_of_row_vanish A (B.mul C) hN, Matrix.sum_apply]
    simp_rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish A B hN, Matrix.sum_mul,
      Matrix.sum_apply]
    rw [Summable.tsum_finsetSum hsum_AB]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_apply]
    have hts_r : ∀ γ, (B.mul C) r l γ β = ∑' m : ℕ, (B r m * C m l) γ β := fun γ ↦ by
      rw [GradedBlockMat.mul_def]; exact matrix_tsum_apply' (hBCmat r) γ β
    simp_rw [hts_r, ← tsum_mul_left, Matrix.mul_assoc, Matrix.mul_apply]
    exact (Summable.tsum_finsetSum fun γ _ ↦ (hBC r l γ β).mul_left (A k r α γ))

private theorem mul_assoc_of_summable_isColFinite' {D : ℕ} {A B C : GradedBlockMat D ℂ}
    (hAB : ∀ k r, ∀ α β, Summable fun m : ℕ ↦ (A k m * B m r) α β)
    (hC : C.IsColFinite) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  have htr : ((A.mul B).mul C).transpose = (A.mul (B.mul C)).transpose := by
    simp only [GradedBlockMat.transpose_mul]
    exact (mul_assoc_of_isRowFinite_summable' (GradedBlockMat.isRowFinite_transpose_iff.mpr hC)
      fun r k β α ↦ (hAB k r α β).congr fun m ↦ by
        have h := congrFun (congrFun (Matrix.transpose_mul (A k m) (B m r)) β) α
        simpa [GradedBlockMat.transpose_apply] using h).symm
  rw [← GradedBlockMat.transpose_transpose ((A.mul B).mul C), htr,
    GradedBlockMat.transpose_transpose]

theorem summable_vacuumWave_mul_gram {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ : TimeSeq D} (ht₁ : IsEntireTime t₁)
    (r l : ℕ) (α : GradeIdx D r) (β : GradeIdx D l) :
    Summable fun m : ℕ ↦ (vacuumWave t₁ r m * G m l) α β := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  exact Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
    (ht₁ R (by linarith)) r l).1 α) β

private theorem summable_gram_mul_vacuumWave_neg_transpose {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₂ : TimeSeq D} (ht₂ : IsEntireTime t₂)
    (k r : ℕ) (α : GradeIdx D k) (β : GradeIdx D r) :
    Summable fun m : ℕ ↦ (G k m * (vacuumWave (-t₂)).transpose m r) α β := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG.transpose
  exact (Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
    (ht₂.neg R (by linarith)) r k).1 β) α).congr fun m ↦ by
      have h := congrFun (congrFun (Matrix.transpose_mul (G k m)
        ((vacuumWave (-t₂)).transpose m r)) β) α
      simpa [GradedBlockMat.transpose_apply] using h.symm

theorem todaGram_right_zero {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ : TimeSeq D) :
    todaGram G t₁ 0 = (vacuumWave t₁).mul G := by
  rw [todaGram_def, neg_zero, vacuumWave_zero, GradedBlockMat.transpose_one, GradedBlockMat.mul_one]

private theorem todaGram_left_zero {D : ℕ} (G : GradedBlockMat D ℂ) (t₂ : TimeSeq D) :
    todaGram G 0 t₂ = G.mul (vacuumWave (-t₂)).transpose := by
  rw [todaGram_def, vacuumWave_zero, GradedBlockMat.one_mul]

/-! ### Part 1: Wave matrix and inverse wave matrix evolutionary linear systems -/

/-- First-time evolutionary linear system `∂W₁/∂t_{1,α} = B_{1,α} W₁`. -/
theorem pderivBlockMat₁_waveMat₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (waveMat₁ G) t₁ t₂ = (zsMat₁ G t₁ t₂ α).mul (waveMat₁ G t₁ t₂) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₁_todaS₁ G α t₁ t₂
  have hderiv : pderivBlockMat₁ α (waveMat₁ G) t₁ t₂ =
      (pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (vacuumWave t₁) +
      (todaS₁ G t₁ t₂).mul ((spectralPow D α).mul (vacuumWave t₁)) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_row_vanish (N := k + 1)
        (A := fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂)
        (B := fun s ↦ vacuumWave (Function.update t₁ α (t₁ α + s)))
        (A' := pderivBlockMat₁ α (todaS₁ G) t₁ t₂)
        (B' := (spectralPow D α).mul (vacuumWave t₁))
        (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
        (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
        (fun r _ β' γ' ↦ (differentiableAt_todaS₁₁ hG ht₁ ht₂ hqd α k r β' γ').hasDerivAt)
        (fun r _ γ' δ' ↦ hasDerivAt_vacuumWave t₁ α r l γ' δ') β δ
      rw [update_add_zero] at hhd
      simpa [pderivBlockMat₁_apply, pderivTime₁_apply, waveMat₁_def] using hhd.deriv
  rw [hderiv,
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite, (isBanded_spectralPow D α).isRowFinite⟩),
    ← GradedBlockMat.add_mul_of_isRowFinite hdS₁.isLowerTriangular.isRowFinite
      (hS₁.1.isRowFinite.mul (isBanded_spectralPow D α).isRowFinite),
    pderivBlockMat₁_todaS₁_add_mul_spectralPow hG ht₁ ht₂ hqd α,
    GradedBlockMat.mul_assoc (Or.inl ⟨(isBanded_zsMat₁ G t₁ t₂ α).isRowFinite, hS₁.1.isRowFinite⟩),
    ← waveMat₁_def]

/-- Second-time evolutionary linear system `∂W₁/∂t_{2,α} = B_{2,α} W₁`. -/
theorem pderivBlockMat₂_waveMat₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (waveMat₁ G) t₁ t₂ = (zsMat₂ G t₁ t₂ α).mul (waveMat₁ G t₁ t₂) := by
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₂_todaS₁ G α t₁ t₂
  have hderiv : pderivBlockMat₂ α (waveMat₁ G) t₁ t₂ =
      (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (vacuumWave t₁) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_row_vanish (N := k + 1)
        (A := fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)))
        (B := fun _ ↦ vacuumWave t₁)
        (A' := pderivBlockMat₂ α (todaS₁ G) t₁ t₂) (B' := 0)
        (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
        (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
        (fun r _ β' γ' ↦ (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd α k r β' γ').hasDerivAt)
        (fun r _ γ' δ' ↦ hasDerivAt_const (0 : ℂ) (vacuumWave t₁ r l γ' δ')) β δ
      rw [update_add_zero, GradedBlockMat.mul_zero, add_zero] at hhd
      simpa [pderivBlockMat₂_apply, pderivTime₂_apply, waveMat₁_def] using hhd.deriv
  rw [hderiv, pderivBlockMat₂_todaS₁_eq hG ht₁ ht₂ hqd α,
    GradedBlockMat.mul_assoc (Or.inl ⟨(isBanded_zsMat₂ G t₁ t₂ α).isRowFinite, hS₁.1.isRowFinite⟩),
    ← waveMat₁_def]

/-- First-time evolutionary linear system `∂W₂/∂t_{1,α} = B_{1,α} W₂`. -/
theorem pderivBlockMat₁_waveMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α +
      s)) t₂)) :
    pderivBlockMat₁ α (waveMat₂ G) t₁ t₂ = (zsMat₁ G t₁ t₂ α).mul (waveMat₂ G t₁ t₂) := by
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd.self_of_nhds
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₁_todaS₁ G α t₁ t₂
  have hW₂_eq : ∀ s : ℂ, IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α + s)) t₂) →
      waveMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ =
        (todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂).mul
          (todaGram G (Function.update t₁ α (t₁ α + s)) 0) := fun s hs ↦ by
    have ht₁s := isEntireTime_update ht₁ α (t₁ α + s)
    rw [← waveMat₁_mul_gram hG ht₁s ht₂ hs, waveMat₁_def, todaGram_right_zero,
      mul_assoc_of_isRowFinite_summable' (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite
        (summable_vacuumWave_mul_gram hG ht₁s)]
  have hderiv : pderivBlockMat₁ α (waveMat₂ G) t₁ t₂ =
      (pderivBlockMat₁ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ 0) +
      (todaS₁ G t₁ t₂).mul ((spectralPow D α).mul (todaGram G t₁ 0)) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_row_vanish (N := k + 1)
        (A := fun s ↦ todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂)
        (B := fun s ↦ todaGram G (Function.update t₁ α (t₁ α + s)) 0)
        (A' := pderivBlockMat₁ α (todaS₁ G) t₁ t₂)
        (B' := (spectralPow D α).mul (todaGram G t₁ 0))
        (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
        (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
        (fun r _ β' γ' ↦ (differentiableAt_todaS₁₁ hG ht₁ ht₂ hqd0 α k r β' γ').hasDerivAt)
        (fun r _ γ' δ' ↦ hasDerivAt_todaGram₁ hG ht₁ isEntireTime_zero α r l γ' δ') β δ
      rw [update_add_zero] at hhd
      have hev : (fun s : ℂ ↦ waveMat₂ G (Function.update t₁ α (t₁ α + s)) t₂ k l β δ) =ᶠ[𝓝 0]
          fun s ↦ ((todaS₁ G (Function.update t₁ α (t₁ α + s)) t₂).mul
            (todaGram G (Function.update t₁ α (t₁ α + s)) 0)) k l β δ :=
        hqd.mono fun s hs ↦ congrArg (fun M : GradedBlockMat D ℂ ↦ M k l β δ) (hW₂_eq s hs)
      rw [pderivBlockMat₁_apply, pderivTime₁_apply, hev.deriv_eq]; exact hhd.deriv
  have hW₂0 : (todaS₁ G t₁ t₂).mul (todaGram G t₁ 0) = waveMat₂ G t₁ t₂ := by
    have h0 := hW₂_eq 0 (by simpa [update_add_zero] using hqd0)
    rw [update_add_zero] at h0; exact h0.symm
  rw [hderiv,
    ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁.1.isRowFinite, (isBanded_spectralPow D α).isRowFinite⟩),
    ← GradedBlockMat.add_mul_of_isRowFinite hdS₁.isLowerTriangular.isRowFinite
      (hS₁.1.isRowFinite.mul (isBanded_spectralPow D α).isRowFinite),
    pderivBlockMat₁_todaS₁_add_mul_spectralPow hG ht₁ ht₂ hqd0 α,
    GradedBlockMat.mul_assoc (Or.inl ⟨(isBanded_zsMat₁ G t₁ t₂ α).isRowFinite, hS₁.1.isRowFinite⟩),
    hW₂0]

/-- Second-time evolutionary linear system `∂W₂/∂t_{2,α} = B_{2,α} W₂`. -/
theorem pderivBlockMat₂_waveMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α +
      s)))) :
    pderivBlockMat₂ α (waveMat₂ G) t₁ t₂ = (zsMat₂ G t₁ t₂ α).mul (waveMat₂ G t₁ t₂) := by
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd.self_of_nhds
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hdS₁ := isStrictlyLowerTriangular_pderiv₂_todaS₁ G α t₁ t₂
  have hW₂_eq : ∀ s : ℂ, IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α + s))) →
      waveMat₂ G t₁ (Function.update t₂ α (t₂ α + s)) =
        (todaS₁ G t₁ (Function.update t₂ α (t₂ α + s))).mul (todaGram G t₁ 0) := fun s hs ↦ by
    have ht₂s := isEntireTime_update ht₂ α (t₂ α + s)
    rw [← waveMat₁_mul_gram hG ht₁ ht₂s hs, waveMat₁_def, todaGram_right_zero,
      mul_assoc_of_isRowFinite_summable' (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite
        (summable_vacuumWave_mul_gram hG ht₁)]
  have hderiv : pderivBlockMat₂ α (waveMat₂ G) t₁ t₂ =
      (pderivBlockMat₂ α (todaS₁ G) t₁ t₂).mul (todaGram G t₁ 0) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_row_vanish (N := k + 1)
        (A := fun s ↦ todaS₁ G t₁ (Function.update t₂ α (t₂ α + s)))
        (B := fun _ ↦ todaGram G t₁ 0)
        (A' := pderivBlockMat₂ α (todaS₁ G) t₁ t₂) (B' := 0)
        (fun s m hm ↦ (isLowerUnitriangular_todaS₁ _ _ _).1 k m (by omega))
        (fun m hm ↦ hdS₁.isLowerTriangular k m (by omega))
        (fun r _ β' γ' ↦ (differentiableAt_todaS₁₂ hG ht₁ ht₂ hqd0 α k r β' γ').hasDerivAt)
        (fun r _ γ' δ' ↦ hasDerivAt_const (0 : ℂ) (todaGram G t₁ 0 r l γ' δ')) β δ
      rw [update_add_zero, GradedBlockMat.mul_zero, add_zero] at hhd
      have hev : (fun s : ℂ ↦ waveMat₂ G t₁ (Function.update t₂ α (t₂ α + s)) k l β δ) =ᶠ[𝓝 0]
          fun s ↦ ((todaS₁ G t₁ (Function.update t₂ α (t₂ α + s))).mul (todaGram G t₁ 0)) k l β δ :=
        hqd.mono fun s hs ↦ congrArg (fun M : GradedBlockMat D ℂ ↦ M k l β δ) (hW₂_eq s hs)
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, hev.deriv_eq]; exact hhd.deriv
  have hW₂0 : (todaS₁ G t₁ t₂).mul (todaGram G t₁ 0) = waveMat₂ G t₁ t₂ := by
    have h0 := hW₂_eq 0 (by simpa [update_add_zero] using hqd0)
    rw [update_add_zero] at h0; exact h0.symm
  rw [hderiv, pderivBlockMat₂_todaS₁_eq hG ht₁ ht₂ hqd0 α,
    GradedBlockMat.mul_assoc (Or.inl ⟨(isBanded_zsMat₂ G t₁ t₂ α).isRowFinite, hS₁.1.isRowFinite⟩),
    hW₂0]

/-- First-time evolutionary linear system `∂W₂⁻¹/∂t_{1,α} = -W₂⁻¹ B_{1,α}`. -/
theorem pderivBlockMat₁_waveMat₂Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (waveMat₂Inv G) t₁ t₂ =
      -((waveMat₂Inv G t₁ t₂).mul (zsMat₁ G t₁ t₂ α)) := by
  have hW₀T := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
    (isUpperTriangular_vacuumWave (-t₂))
  have hdU₂i := isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂
  have hderiv : pderivBlockMat₁ α (waveMat₂Inv G) t₁ t₂ =
      (vacuumWave (-t₂)).transpose.mul (pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_col_vanish (N := l + 1)
        (A := fun _ ↦ (vacuumWave (-t₂)).transpose)
        (B := fun s ↦ tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂)
        (A' := 0) (B' := pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂)
        (fun s m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m l (by omega))
        (fun m hm ↦ hdU₂i m l (by omega))
        (fun r _ β' γ' ↦ hasDerivAt_const (0 : ℂ) ((vacuumWave (-t₂)).transpose k r β' γ'))
        (fun r _ γ' δ' ↦ (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd α r l γ' δ').hasDerivAt) β δ
      rw [update_add_zero, GradedBlockMat.zero_mul, zero_add] at hhd
      simpa [pderivBlockMat₁_apply, pderivTime₁_apply, waveMat₂Inv_def] using hhd.deriv
  rw [hderiv, pderivBlockMat₁_tildeS₂Inv_eq hG ht₁ ht₂ hqd α, GradedBlockMat.mul_neg,
    ← GradedBlockMat.mul_assoc
      (Or.inr (Or.inr ⟨hW₀T.isRowFinite, (isBanded_zsMat₁ G t₁ t₂ α).isColFinite⟩)),
    ← waveMat₂Inv_def]

/-- Second-time evolutionary linear system `∂W₂⁻¹/∂t_{2,α} = -W₂⁻¹ B_{2,α}`. -/
theorem pderivBlockMat₂_waveMat₂Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (waveMat₂Inv G) t₁ t₂ =
      -((waveMat₂Inv G t₁ t₂).mul (zsMat₂ G t₁ t₂ α)) := by
  have hW₀T := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
    (isUpperTriangular_vacuumWave (-t₂))
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hdU₂i := isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂
  have hspT := (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).isColFinite
  have hderiv : pderivBlockMat₂ α (waveMat₂Inv G) t₁ t₂ =
      (-((vacuumWave (-t₂)).transpose.mul (spectralPow D α).transpose)).mul (tildeS₂Inv G t₁ t₂) +
      (vacuumWave (-t₂)).transpose.mul (pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_col_vanish (N := l + 1)
        (A := fun s ↦ (vacuumWave (-(Function.update t₂ α (t₂ α + s)))).transpose)
        (B := fun s ↦ tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s)))
        (A' := -((vacuumWave (-t₂)).transpose.mul (spectralPow D α).transpose))
        (B' := pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂)
        (fun s m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m l (by omega))
        (fun m hm ↦ hdU₂i m l (by omega))
        (fun r _ β' γ' ↦ hasDerivAt_vacuumWave_neg_transpose t₂ α k r β' γ')
        (fun r _ γ' δ' ↦ (differentiableAt_tildeS₂Inv₂ hG ht₁ ht₂ hqd α r l γ' δ').hasDerivAt) β δ
      rw [update_add_zero] at hhd
      simpa [pderivBlockMat₂_apply, pderivTime₂_apply, waveMat₂Inv_def] using hhd.deriv
  rw [hderiv, GradedBlockMat.neg_mul,
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hspT, hU₂i.isColFinite⟩)),
    ← GradedBlockMat.mul_neg, ← mul_add_of_isColFinite _
      (fun l ↦ let ⟨N, hN⟩ := (hspT.mul hU₂i.isColFinite) l
        ⟨N, fun m hm ↦ by rw [GradedBlockMat.neg_apply, hN m hm, neg_zero]⟩)
      hdU₂i.isColFinite,
    add_comm, ← sub_eq_add_neg,
    pderivBlockMat₂_tildeS₂Inv_sub_spectralPow_transpose hG ht₁ ht₂ hqd α, GradedBlockMat.mul_neg,
    ← GradedBlockMat.mul_assoc
      (Or.inr (Or.inr ⟨hW₀T.isRowFinite, (isBanded_zsMat₂ G t₁ t₂ α).isColFinite⟩)),
    ← waveMat₂Inv_def]

/-- First-time evolutionary linear system `∂W₁⁻¹/∂t_{1,α} = -W₁⁻¹ B_{1,α}`. -/
theorem pderivBlockMat₁_waveMat₁Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α +
      s)) t₂)) :
    pderivBlockMat₁ α (waveMat₁Inv G) t₁ t₂ =
      -((waveMat₁Inv G t₁ t₂).mul (zsMat₁ G t₁ t₂ α)) := by
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd.self_of_nhds
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hdU₂i := isUpperTriangular_pderiv₁_tildeS₂Inv G α t₁ t₂
  have hW₁i_eq : ∀ s : ℂ, IsQuasiDefiniteMat (todaGram G (Function.update t₁ α (t₁ α + s)) t₂) →
      waveMat₁Inv G (Function.update t₁ α (t₁ α + s)) t₂ =
        (todaGram G 0 t₂).mul (tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂) := fun s hs ↦ by
    have ht₁s := isEntireTime_update ht₁ α (t₁ α + s)
    rw [← gram_mul_waveMat₂Inv hG ht₁s ht₂ hs, waveMat₂Inv_def, todaGram_left_zero,
      ← mul_assoc_of_summable_isColFinite' (summable_gram_mul_vacuumWave_neg_transpose hG ht₂)
        (isUpperTriangular_tildeS₂Inv _ _ _).isColFinite]
  have hderiv : pderivBlockMat₁ α (waveMat₁Inv G) t₁ t₂ =
      (todaGram G 0 t₂).mul (pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_col_vanish (N := l + 1)
        (A := fun _ ↦ todaGram G 0 t₂)
        (B := fun s ↦ tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂)
        (A' := 0) (B' := pderivBlockMat₁ α (tildeS₂Inv G) t₁ t₂)
        (fun s m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m l (by omega))
        (fun m hm ↦ hdU₂i m l (by omega))
        (fun r _ β' γ' ↦ hasDerivAt_const (0 : ℂ) (todaGram G 0 t₂ k r β' γ'))
        (fun r _ γ' δ' ↦ (differentiableAt_tildeS₂Inv₁ hG ht₁ ht₂ hqd0 α r l γ' δ').hasDerivAt) β δ
      rw [update_add_zero, GradedBlockMat.zero_mul, zero_add] at hhd
      have hev : (fun s : ℂ ↦ waveMat₁Inv G (Function.update t₁ α (t₁ α + s)) t₂ k l β δ) =ᶠ[𝓝 0]
          fun s ↦ ((todaGram G 0 t₂).mul
            (tildeS₂Inv G (Function.update t₁ α (t₁ α + s)) t₂)) k l β δ :=
        hqd.mono fun s hs ↦ congrArg (fun M : GradedBlockMat D ℂ ↦ M k l β δ) (hW₁i_eq s hs)
      rw [pderivBlockMat₁_apply, pderivTime₁_apply, hev.deriv_eq]; exact hhd.deriv
  have hW₁i0 : (todaGram G 0 t₂).mul (tildeS₂Inv G t₁ t₂) = waveMat₁Inv G t₁ t₂ := by
    have h0 := hW₁i_eq 0 (by simpa [update_add_zero] using hqd0)
    rw [update_add_zero] at h0; exact h0.symm
  rw [hderiv, pderivBlockMat₁_tildeS₂Inv_eq hG ht₁ ht₂ hqd0 α, GradedBlockMat.mul_neg,
    ← GradedBlockMat.mul_assoc
      (Or.inr (Or.inl ⟨hU₂i.isColFinite, (isBanded_zsMat₁ G t₁ t₂ α).isColFinite⟩)),
    hW₁i0]

/-- Second-time evolutionary linear system `∂W₁⁻¹/∂t_{2,α} = -W₁⁻¹ B_{2,α}`. -/
theorem pderivBlockMat₂_waveMat₁Inv {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (α : Fin D →₀ ℕ)
    (hqd : ∀ᶠ s in 𝓝 (0 : ℂ), IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α +
      s)))) :
    pderivBlockMat₂ α (waveMat₁Inv G) t₁ t₂ =
      -((waveMat₁Inv G t₁ t₂).mul (zsMat₂ G t₁ t₂ α)) := by
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
    simpa [update_add_zero] using hqd.self_of_nhds
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hdU₂i := isUpperTriangular_pderiv₂_tildeS₂Inv G α t₁ t₂
  have hspT := (GradedBlockMat.isBanded_transpose_iff.mpr (isBanded_spectralPow D α)).isColFinite
  have hW₁i_eq : ∀ s : ℂ, IsQuasiDefiniteMat (todaGram G t₁ (Function.update t₂ α (t₂ α + s))) →
      waveMat₁Inv G t₁ (Function.update t₂ α (t₂ α + s)) =
        (todaGram G 0 (Function.update t₂ α (t₂ α + s))).mul
          (tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s))) := fun s hs ↦ by
    have ht₂s := isEntireTime_update ht₂ α (t₂ α + s)
    rw [← gram_mul_waveMat₂Inv hG ht₁ ht₂s hs, waveMat₂Inv_def, todaGram_left_zero,
      ← mul_assoc_of_summable_isColFinite' (summable_gram_mul_vacuumWave_neg_transpose hG ht₂s)
        (isUpperTriangular_tildeS₂Inv _ _ _).isColFinite]
  have hderiv : pderivBlockMat₂ α (waveMat₁Inv G) t₁ t₂ =
      (-((todaGram G 0 t₂).mul (spectralPow D α).transpose)).mul (tildeS₂Inv G t₁ t₂) +
      (todaGram G 0 t₂).mul (pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂) :=
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun β δ ↦ by
      have hhd := deriv_mul_of_col_vanish (N := l + 1)
        (A := fun s ↦ todaGram G 0 (Function.update t₂ α (t₂ α + s)))
        (B := fun s ↦ tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s)))
        (A' := -((todaGram G 0 t₂).mul (spectralPow D α).transpose))
        (B' := pderivBlockMat₂ α (tildeS₂Inv G) t₁ t₂)
        (fun s m hm ↦ isUpperTriangular_tildeS₂Inv _ _ _ m l (by omega))
        (fun m hm ↦ hdU₂i m l (by omega))
        (fun r _ β' γ' ↦ hasDerivAt_todaGram₂ hG isEntireTime_zero ht₂ α k r β' γ')
        (fun r _ γ' δ' ↦ (differentiableAt_tildeS₂Inv₂ hG ht₁ ht₂ hqd0 α r l γ' δ').hasDerivAt) β δ
      rw [update_add_zero] at hhd
      have hev : (fun s : ℂ ↦ waveMat₁Inv G t₁ (Function.update t₂ α (t₂ α + s)) k l β δ) =ᶠ[𝓝 0]
          fun s ↦ ((todaGram G 0 (Function.update t₂ α (t₂ α + s))).mul
            (tildeS₂Inv G t₁ (Function.update t₂ α (t₂ α + s)))) k l β δ :=
        hqd.mono fun s hs ↦ congrArg (fun M : GradedBlockMat D ℂ ↦ M k l β δ) (hW₁i_eq s hs)
      rw [pderivBlockMat₂_apply, pderivTime₂_apply, hev.deriv_eq]; exact hhd.deriv
  have hW₁i0 : (todaGram G 0 t₂).mul (tildeS₂Inv G t₁ t₂) = waveMat₁Inv G t₁ t₂ := by
    have h0 := hW₁i_eq 0 (by simpa [update_add_zero] using hqd0)
    rw [update_add_zero] at h0; exact h0.symm
  rw [hderiv, GradedBlockMat.neg_mul,
    GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hspT, hU₂i.isColFinite⟩)),
    ← GradedBlockMat.mul_neg, ← mul_add_of_isColFinite _
      (fun l ↦ let ⟨N, hN⟩ := (hspT.mul hU₂i.isColFinite) l
        ⟨N, fun m hm ↦ by rw [GradedBlockMat.neg_apply, hN m hm, neg_zero]⟩)
      hdU₂i.isColFinite,
    add_comm, ← sub_eq_add_neg,
    pderivBlockMat₂_tildeS₂Inv_sub_spectralPow_transpose hG ht₁ ht₂ hqd0 α, GradedBlockMat.mul_neg,
    ← GradedBlockMat.mul_assoc
      (Or.inr (Or.inl ⟨hU₂i.isColFinite, (isBanded_zsMat₂ G t₁ t₂ α).isColFinite⟩)),
    hW₁i0]

end Papers.arxiv_1511_09129
