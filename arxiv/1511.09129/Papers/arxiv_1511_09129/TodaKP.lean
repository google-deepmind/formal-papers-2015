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

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Papers.arxiv_1511_09129.TodaBaker
public import Papers.arxiv_1511_09129.TodaBilinear
public import Papers.arxiv_1511_09129.TodaSpectral

/-!
# KP-Type Hierarchies of the Multispectral 2D Toda Hierarchy

This module formalizes asymptotic modules, the vanishing congruence theorem, KP potential matrices
`V_{a,b}` and `U_{a,b}`, matrix-level KP differential equations for `S̃₂`, `W₁`, and `W₂`, and the
KP linear wave equation for `Ψ₁` from Subsection 4.3 of Gerardo Ariznabarreta and Manuel Mañas,
*Linear spectral transformations for multivariate orthogonal polynomials and multispectral Toda
hierarchies* (`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `InAsymptoticLowerModule`, `InAsymptoticUpperModule`, `CongrAsymptoticLower`,
  `CongrAsymptoticUpper`, `asymptotic_module_eq_zero`: asymptotic modules `𝔩 W₁^{(0)}` and
  `𝔲 W₂^{(0)}`, coset congruences, and the vanishing congruence theorem (Definitions 4.4–4.5 and
  Proposition 4.8).
* `kpMatV`, `kpMatU`, `kp_tildeS₂`, `kp_waveMat₁`, `kp_waveMat₂`, `kp_linear_wave`: KP potential
  matrices `V_{a,b} = (∂β₁/∂t_{1,a}) Λ_b` and `U_{a,b} = -(V_{a,b} + V_{b,a})`, matrix KP
  differential identities for `S̃₂`, `W₁`, and `W₂`, and the KP linear wave equation for `Ψ₁`
  (Eq. `\eqref{eta}` and Proposition 4.9, `\label{eq: linear.wave}`).

## Source correspondence

* `main.tex`, Subsection 4.3 (lines 2166–2250):
  Definitions 4.4–4.5 (`\label{def:asymptotic-module}`) and Propositions 4.8–4.9
  (`\label{pro:asymptotic-module}`, `\label{eq: linear.wave}`).

## Formalization Notes

* In Proposition 4.9 (`main.tex`, line 2219, `\label{eq: linear.wave}`), the second-order time
  derivative is printed as `∂²Ψ₁ / (∂t_{1,a} ∂t_{2,b})` instead of
  `∂²Ψ₁ / (∂t_{1,a} ∂t_{1,b})`, whereas the proof immediately below (`main.tex`, lines 2226–2247)
  differentiates twice with respect to `t₁` (`∂² / (∂t_{1,a} ∂t_{1,b})`). `kp_linear_wave`
  states and proves the exact identity with `∂²Ψ₁ / (∂t_{1,a} ∂t_{1,b})`.
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Subsection 4.3: Asymptotic modules and vanishing congruence -/

/-- Membership `Z₁ ∈ 𝔩 W₁^{(0)}` of a semi-infinite matrix in the lower asymptotic module. -/
@[expose] def InAsymptoticLowerModule {D : ℕ} (t₁ : TimeSeq D) (Z₁ : GradedBlockMat D ℂ) : Prop :=
  (Z₁.mul (vacuumWave (-t₁))).IsStrictlyLowerTriangular

theorem inAsymptoticLowerModule_def {D : ℕ} (t₁ : TimeSeq D) (Z₁ : GradedBlockMat D ℂ) :
    InAsymptoticLowerModule t₁ Z₁ =
      (Z₁.mul (vacuumWave (-t₁))).IsStrictlyLowerTriangular := rfl

@[simp, grind =] theorem inAsymptoticLowerModule_iff {D : ℕ} (t₁ : TimeSeq D)
    (Z₁ : GradedBlockMat D ℂ) :
    InAsymptoticLowerModule t₁ Z₁ ↔
      (Z₁.mul (vacuumWave (-t₁))).IsStrictlyLowerTriangular := Iff.rfl

/-- Membership `Z₂ ∈ 𝔲 W₂^{(0)}` of a semi-infinite matrix in the upper asymptotic module. -/
@[expose] def InAsymptoticUpperModule {D : ℕ} (t₂ : TimeSeq D) (Z₂ : GradedBlockMat D ℂ) : Prop :=
  (Z₂.mul (vacuumWave (-t₂)).transpose).IsUpperTriangular

theorem inAsymptoticUpperModule_def {D : ℕ} (t₂ : TimeSeq D) (Z₂ : GradedBlockMat D ℂ) :
    InAsymptoticUpperModule t₂ Z₂ =
      (Z₂.mul (vacuumWave (-t₂)).transpose).IsUpperTriangular := rfl

@[simp, grind =] theorem inAsymptoticUpperModule_iff {D : ℕ} (t₂ : TimeSeq D)
    (Z₂ : GradedBlockMat D ℂ) :
    InAsymptoticUpperModule t₂ Z₂ ↔
      (Z₂.mul (vacuumWave (-t₂)).transpose).IsUpperTriangular := Iff.rfl

/-- Congruence `A = B + 𝔩 W₁^{(0)}` modulo the lower asymptotic module. -/
@[expose] def CongrAsymptoticLower {D : ℕ} (t₁ : TimeSeq D) (A B : GradedBlockMat D ℂ) : Prop :=
  InAsymptoticLowerModule t₁ (A - B)

theorem congrAsymptoticLower_def {D : ℕ} (t₁ : TimeSeq D) (A B : GradedBlockMat D ℂ) :
    CongrAsymptoticLower t₁ A B = InAsymptoticLowerModule t₁ (A - B) := rfl

@[simp, grind =] theorem congrAsymptoticLower_iff {D : ℕ} (t₁ : TimeSeq D)
    (A B : GradedBlockMat D ℂ) :
    CongrAsymptoticLower t₁ A B ↔ InAsymptoticLowerModule t₁ (A - B) := Iff.rfl

/-- Congruence `A = B + 𝔲 W₂^{(0)}` modulo the upper asymptotic module. -/
@[expose] def CongrAsymptoticUpper {D : ℕ} (t₂ : TimeSeq D) (A B : GradedBlockMat D ℂ) : Prop :=
  InAsymptoticUpperModule t₂ (A - B)

theorem congrAsymptoticUpper_def {D : ℕ} (t₂ : TimeSeq D) (A B : GradedBlockMat D ℂ) :
    CongrAsymptoticUpper t₂ A B = InAsymptoticUpperModule t₂ (A - B) := rfl

@[simp, grind =] theorem congrAsymptoticUpper_iff {D : ℕ} (t₂ : TimeSeq D)
    (A B : GradedBlockMat D ℂ) :
    CongrAsymptoticUpper t₂ A B ↔ InAsymptoticUpperModule t₂ (A - B) := Iff.rfl

theorem congrAsymptoticLower_refl {D : ℕ} (t₁ : TimeSeq D) (A : GradedBlockMat D ℂ) :
    CongrAsymptoticLower t₁ A A := fun k l _ ↦ by
  rw [sub_self, GradedBlockMat.zero_mul, GradedBlockMat.zero_apply]

theorem congrAsymptoticLower_symm {D : ℕ} {t₁ : TimeSeq D} {A B : GradedBlockMat D ℂ}
    (h : CongrAsymptoticLower t₁ A B) : CongrAsymptoticLower t₁ B A := by
  have heq : B - A = -(A - B) := (neg_sub A B).symm
  rw [congrAsymptoticLower_iff, inAsymptoticLowerModule_iff] at h ⊢
  intro k l hkl
  rw [heq, GradedBlockMat.neg_mul, GradedBlockMat.neg_apply, h k l hkl, neg_zero]

theorem congrAsymptoticLower_trans {D : ℕ} {t₁ : TimeSeq D} {A B C : GradedBlockMat D ℂ}
    (h₁ : CongrAsymptoticLower t₁ A B) (h₂ : CongrAsymptoticLower t₁ B C) :
    CongrAsymptoticLower t₁ A C := by
  have heq : A - C = (A - B) + (B - C) := (sub_add_sub_cancel A B C).symm
  rw [congrAsymptoticLower_iff, inAsymptoticLowerModule_iff] at h₁ h₂ ⊢
  intro k l hkl
  have hcf := (isUpperTriangular_vacuumWave (-t₁)).isColFinite
  rw [heq, GradedBlockMat.add_mul_of_isColFinite _ _ hcf, GradedBlockMat.add_apply, h₁ k l hkl,
    h₂ k l hkl, add_zero]

theorem congrAsymptoticLower_add {D : ℕ} {t₁ : TimeSeq D} {A₁ B₁ A₂ B₂ : GradedBlockMat D ℂ}
    (h₁ : CongrAsymptoticLower t₁ A₁ B₁) (h₂ : CongrAsymptoticLower t₁ A₂ B₂) :
    CongrAsymptoticLower t₁ (A₁ + A₂) (B₁ + B₂) := by
  have heq : (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) := add_sub_add_comm A₁ A₂ B₁ B₂
  rw [congrAsymptoticLower_iff, inAsymptoticLowerModule_iff] at h₁ h₂ ⊢
  intro k l hkl
  have hcf := (isUpperTriangular_vacuumWave (-t₁)).isColFinite
  rw [heq, GradedBlockMat.add_mul_of_isColFinite _ _ hcf, GradedBlockMat.add_apply, h₁ k l hkl,
    h₂ k l hkl, add_zero]

theorem congrAsymptoticUpper_refl {D : ℕ} (t₂ : TimeSeq D) (A : GradedBlockMat D ℂ) :
    CongrAsymptoticUpper t₂ A A := fun k l _ ↦ by
  rw [sub_self, GradedBlockMat.zero_mul, GradedBlockMat.zero_apply]

theorem congrAsymptoticUpper_symm {D : ℕ} {t₂ : TimeSeq D} {A B : GradedBlockMat D ℂ}
    (h : CongrAsymptoticUpper t₂ A B) : CongrAsymptoticUpper t₂ B A := by
  have heq : B - A = -(A - B) := (neg_sub A B).symm
  rw [congrAsymptoticUpper_iff, inAsymptoticUpperModule_iff] at h ⊢
  intro k l hlk
  rw [heq, GradedBlockMat.neg_mul, GradedBlockMat.neg_apply, h k l hlk, neg_zero]

theorem congrAsymptoticUpper_trans_of_isRowFinite {D : ℕ} {t₂ : TimeSeq D}
    {A B C : GradedBlockMat D ℂ} (hAB : (A - B).IsRowFinite) (hBC : (B - C).IsRowFinite)
    (h₁ : CongrAsymptoticUpper t₂ A B) (h₂ : CongrAsymptoticUpper t₂ B C) :
    CongrAsymptoticUpper t₂ A C := by
  have heq : A - C = (A - B) + (B - C) := (sub_add_sub_cancel A B C).symm
  rw [congrAsymptoticUpper_iff, inAsymptoticUpperModule_iff] at h₁ h₂ ⊢
  intro k l hlk
  rw [heq, GradedBlockMat.add_mul_of_isRowFinite hAB hBC, GradedBlockMat.add_apply,
    h₁ k l hlk, h₂ k l hlk, add_zero]

theorem congrAsymptoticUpper_add_of_isRowFinite {D : ℕ} {t₂ : TimeSeq D}
    {A₁ B₁ A₂ B₂ : GradedBlockMat D ℂ} (h₁_rf : (A₁ - B₁).IsRowFinite)
    (h₂_rf : (A₂ - B₂).IsRowFinite) (h₁ : CongrAsymptoticUpper t₂ A₁ B₁)
    (h₂ : CongrAsymptoticUpper t₂ A₂ B₂) :
    CongrAsymptoticUpper t₂ (A₁ + A₂) (B₁ + B₂) := by
  have heq : (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) := add_sub_add_comm A₁ A₂ B₁ B₂
  rw [congrAsymptoticUpper_iff, inAsymptoticUpperModule_iff] at h₁ h₂ ⊢
  intro k l hlk
  rw [heq, GradedBlockMat.add_mul_of_isRowFinite h₁_rf h₂_rf, GradedBlockMat.add_apply,
    h₁ k l hlk, h₂ k l hlk, add_zero]

private theorem matrix_tsum_apply_kp {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

private theorem matrix_mul_tsum_kp {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (f : ℕ → Matrix J K ℂ) (hf : ∀ j k, Summable fun m : ℕ ↦ f m j k) :
    A * ∑' m : ℕ, f m = ∑' m : ℕ, A * f m := by
  refine Matrix.ext fun i k ↦ ?_
  have hts : ∀ j, (∑' m : ℕ, f m) j k = ∑' m : ℕ, f m j k := fun j ↦
    matrix_tsum_apply_kp (Pi.summable.mpr fun j' ↦ Pi.summable.mpr fun k' ↦ hf j' k') j k
  have hts2 : (∑' m : ℕ, A * f m) i k = ∑' m : ℕ, (A * f m) i k :=
    matrix_tsum_apply_kp (Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun k' ↦ by
      simp_rw [Matrix.mul_apply]; exact summable_sum fun j _ ↦ (hf j k').mul_left _) i k
  rw [Matrix.mul_apply, hts2]; simp_rw [hts, ← tsum_mul_left, Matrix.mul_apply]
  exact (Summable.tsum_finsetSum fun j _ ↦ (hf j k).mul_left _).symm

private theorem mul_assoc_of_isRowFinite_summable_kp {D : ℕ} {A B C : GradedBlockMat D ℂ}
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
    rw [GradedBlockMat.mul_def, matrix_mul_tsum_kp (A k r) _ (hBC r l)]
    exact tsum_congr fun m ↦ Matrix.mul_assoc _ _ _

private theorem rowFinite_mul_expBounded_row_bound {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (hB : IsExpBoundedMat B) (k : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ m α β, ‖(A.mul B) k m α β‖ ≤ C * R ^ m := by
  obtain ⟨N, hN⟩ := hA k
  obtain ⟨CB, R, hCB, hR, hbB⟩ := hB
  let CA : ℝ := ∑ r ∈ Finset.range N, ∑ α : GradeIdx D k, ∑ γ : GradeIdx D r, ‖A k r α γ‖ * R ^ r
  refine ⟨CA * CB, R, by positivity, hR, fun m α β ↦ ?_⟩
  rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish A B hN, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ Finset.range N, ‖(A k r * B r m) α β‖
      ≤ ∑ r ∈ Finset.range N, ∑ γ : GradeIdx D r, ‖A k r α γ‖ * (CB * R ^ (r + m)) :=
        Finset.sum_le_sum fun r _ ↦ by
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbB r m γ β) (norm_nonneg _))
    _ = (∑ r ∈ Finset.range N, ∑ γ : GradeIdx D r, ‖A k r α γ‖ * R ^ r) * (CB * R ^ m) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [pow_add]; ring
    _ ≤ CA * (CB * R ^ m) := mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun r _ ↦ Finset.single_le_sum
          (f := fun α' ↦ ∑ γ : GradeIdx D r, ‖A k r α' γ‖ * R ^ r)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ α))
        (by positivity)
    _ = CA * CB * R ^ m := by ring

private theorem mul_vacuumWave_transpose_cancel {D : ℕ} {X : GradedBlockMat D ℂ}
    {s : TimeSeq D} (hs : IsEntireTime s)
    (hX : ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ m α β, ‖X k m α β‖ ≤ C * R ^ m) :
    (X.mul (vacuumWave s).transpose).mul (vacuumWave (-s)).transpose = X := by
  refine GradedBlockMat.ext fun k l ↦ ?_
  obtain ⟨C, R, hC, hR, hb⟩ := hX k
  let Col : GradedBlockMat D ℂ := fun m q ↦ Matrix.of fun β α ↦
    if h : q = k then (X k m)ᵀ β (h ▸ α) else 0
  have hCol_eq : ∀ m : ℕ, Col m k = (X k m)ᵀ := fun m ↦ Matrix.ext fun β α ↦ dite_eq_left rfl
  have hCol_b : ∀ m q β α, ‖Col m q β α‖ ≤ C * R ^ (m + q) := fun m q β α ↦ by
    dsimp only [Col, Matrix.of_apply]; split_ifs with hqk
    · subst hqk; rw [Matrix.transpose_apply]
      exact (hb m α β).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_add_right m q)) hC)
    · rw [norm_zero]; positivity
  have hW_Col : (vacuumWave (-s)).mul ((vacuumWave s).mul Col) = Col := by
    rw [vacuumWave_mul_assoc_expBounded ⟨C, R, hC, hR, hCol_b⟩ hs.neg hs, neg_add_cancel,
      vacuumWave_zero, GradedBlockMat.one_mul]
  have hinner : ∀ r : ℕ, (X.mul (vacuumWave s).transpose k r)ᵀ = ((vacuumWave s).mul Col) r k :=
    fun r ↦ by
      rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def, Matrix.transpose_tsum]
      exact tsum_congr fun m ↦ by
        rw [GradedBlockMat.transpose_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
          hCol_eq m]
  have htr : (((X.mul (vacuumWave s).transpose).mul (vacuumWave (-s)).transpose) k l)ᵀ =
      (X k l)ᵀ := by
    rw [GradedBlockMat.mul_def, Matrix.transpose_tsum]
    calc ∑' r : ℕ, (X.mul (vacuumWave s).transpose k r * (vacuumWave (-s)).transpose r l)ᵀ
        = ∑' r : ℕ, vacuumWave (-s) l r * ((vacuumWave s).mul Col) r k :=
          tsum_congr fun r ↦ by
            rw [Matrix.transpose_mul, GradedBlockMat.transpose_apply, Matrix.transpose_transpose,
              hinner r]
      _ = ((vacuumWave (-s)).mul ((vacuumWave s).mul Col)) l k := rfl
      _ = (X k l)ᵀ := by rw [hW_Col, hCol_eq l]
  exact Matrix.transpose_inj.mp htr

/-- Vanishing congruence theorem: if `Z₁ ∈ 𝔩 W₁^{(0)}`, `Z₂ ∈ 𝔲 W₂^{(0)}`, and `Z₁ G = Z₂`,
then `Z₁ = 0` and `Z₂ = 0`. -/
theorem asymptotic_module_eq_zero {D : ℕ} {G Z₁ Z₂ : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁)
    (ht₂ : IsEntireTime t₂) (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hL₁ : InAsymptoticLowerModule t₁ Z₁) (hU₂ : InAsymptoticUpperModule t₂ Z₂)
    (hZG : Z₁.mul G = Z₂) : Z₁ = 0 ∧ Z₂ = 0 := by
  let L₁ : GradedBlockMat D ℂ := Z₁.mul (vacuumWave (-t₁))
  let U₂ : GradedBlockMat D ℂ := Z₂.mul (vacuumWave (-t₂)).transpose
  have hL₁_slt : L₁.IsStrictlyLowerTriangular := hL₁
  have hU₂_ut : U₂.IsUpperTriangular := hU₂
  have hL₁_rf : L₁.IsRowFinite := hL₁_slt.isLowerTriangular.isRowFinite
  have hZ₁_fac : Z₁ = L₁.mul (vacuumWave t₁) := by
    rw [← GradedBlockMat.mul_one Z₁, ← vacuumWave_neg_mul t₁,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨(isUpperTriangular_vacuumWave (-t₁)).isColFinite,
        (isUpperTriangular_vacuumWave t₁).isColFinite⟩))]
  obtain ⟨CG, RG, hCG, hRG, hbG⟩ := id hG
  have hRG0 : 0 ≤ RG := by linarith
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hCG hRG hbG ht₁
  obtain ⟨Cgt, Rgt, hCgt, hRgt, hbgt⟩ := isExpBoundedMat_todaGram hG ht₁ ht₂
  have hRgt0 : 0 ≤ Rgt := by linarith
  have hcancel : (vacuumWave t₁).mul G = (todaGram G t₁ t₂).mul (vacuumWave t₂).transpose := by
    have htr : ((todaGram G t₁ t₂).mul (vacuumWave t₂).transpose).transpose =
        ((vacuumWave t₁).mul G).transpose := by
      rw [todaGram_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
        GradedBlockMat.transpose_transpose, GradedBlockMat.transpose_transpose,
        vacuumWave_mul_assoc_expBounded (IsExpBoundedMat.transpose ⟨C₁, RG, hC₁, hRG, hb₁⟩)
          ht₂ ht₂.neg, add_neg_cancel, vacuumWave_zero, GradedBlockMat.one_mul]
    rw [← GradedBlockMat.transpose_transpose ((vacuumWave t₁).mul G), ← htr,
      GradedBlockMat.transpose_transpose]
  have hsum_WG : ∀ r l α β, Summable fun m : ℕ ↦ (vacuumWave t₁ r m * G m l) α β :=
    fun r l α β ↦ Pi.summable.mp (Pi.summable.mp
      (norm_vacuumWave_mul_le hCG hRG hbG (fun _ ↦ le_rfl) (ht₁ RG hRG0) r l).1 α) β
  have hsum_GtW : ∀ r l α β,
      Summable fun m : ℕ ↦ (todaGram G t₁ t₂ r m * (vacuumWave t₂).transpose m l) α β :=
    fun r l α β ↦ by
      obtain ⟨CgT, RgT, hCgT, hRgT, hbGT⟩ := (isExpBoundedMat_todaGram hG ht₁ ht₂).transpose
      exact (Pi.summable.mp (Pi.summable.mp
        (norm_vacuumWave_mul_le hCgT hRgT hbGT (fun _ ↦ le_rfl)
          (ht₂ RgT (by linarith)) l r).1 β) α).congr fun m ↦ by
        have h := congrFun (congrFun (Matrix.transpose_mul (todaGram G t₁ t₂ r m)
          ((vacuumWave t₂).transpose m l)) β) α
        simpa [GradedBlockMat.transpose_apply] using h.symm
  have hZ₂_fac : Z₂ = (L₁.mul (todaGram G t₁ t₂)).mul (vacuumWave t₂).transpose := by
    rw [← hZG, hZ₁_fac, mul_assoc_of_isRowFinite_summable_kp hL₁_rf hsum_WG, hcancel,
      ← mul_assoc_of_isRowFinite_summable_kp hL₁_rf hsum_GtW]
  have hU₂_eq : U₂ = L₁.mul (todaGram G t₁ t₂) := by
    dsimp only [U₂]; rw [hZ₂_fac]
    exact mul_vacuumWave_transpose_cancel ht₂
      (rowFinite_mul_expBounded_row_bound hL₁_rf (isExpBoundedMat_todaGram hG ht₁ ht₂))
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hU₂_fac := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hGt_fac : todaGram G t₁ t₂ = (todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂) := by
    rw [tildeS₂_def, todaS₁_def, todaH_def, todaS₂_def]; exact hf.eq_factor
  have hrel : L₁.mul (todaS₁ G t₁ t₂).unitriInv = U₂.mul (tildeS₂Inv G t₁ t₂) := by
    rw [hU₂_eq, hGt_fac,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hL₁_rf, hU₂_fac.isColFinite⟩)),
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂_fac.isColFinite, hU₂i.isColFinite⟩)),
      tildeS₂_mul_tildeS₂Inv hqd, GradedBlockMat.mul_one]
  have hslt : (L₁.mul (todaS₁ G t₁ t₂).unitriInv).IsStrictlyLowerTriangular := fun k l hkl ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁_slt.isLowerTriangular]
    exact Finset.sum_eq_zero fun m hm ↦ by
      by_cases hml : m < l
      · rw [hS₁i.1 m l hml, Matrix.mul_zero]
      · rw [hL₁_slt k m (by omega), Matrix.zero_mul]
  have hut : (L₁.mul (todaS₁ G t₁ t₂).unitriInv).IsUpperTriangular := by
    rw [hrel]; exact hU₂_ut.mul hU₂i
  have hprod0 : L₁.mul (todaS₁ G t₁ t₂).unitriInv = 0 := GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k ≤ l
    · exact hslt k l hkl
    · exact hut k l (Nat.lt_of_not_ge hkl)
  have hL₁0 : L₁ = 0 := by
    rw [← GradedBlockMat.mul_one L₁, ← GradedBlockMat.unitriInv_mul hS₁,
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hL₁_rf, hS₁i.1.isRowFinite⟩), hprod0,
      GradedBlockMat.zero_mul]
  have hZ₁0 : Z₁ = 0 := by rw [hZ₁_fac, hL₁0, GradedBlockMat.zero_mul]
  exact ⟨hZ₁0, by rw [← hZG, hZ₁0, GradedBlockMat.zero_mul]⟩

/-! ### Subsection 4.3: KP potential matrices and linear wave equation -/

/-- KP diagonal potential matrix `V_{a,b} = (∂β₁/∂t_{1,a}) Λ_b`. -/
@[expose] noncomputable def kpMatV {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) : GradedBlockMat D ℂ :=
  (pderivBlockMat₁ (Finsupp.single a 1)
    (fun s₁ s₂ ↦ firstSubdiagMat (todaS₁ G s₁ s₂)) t₁ t₂).mul (spectralMat D b)

theorem kpMatV_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    kpMatV G t₁ t₂ a b = (pderivBlockMat₁ (Finsupp.single a 1)
      (fun s₁ s₂ ↦ firstSubdiagMat (todaS₁ G s₁ s₂)) t₁ t₂).mul (spectralMat D b) := rfl

@[simp] theorem kpMatV_apply_zero {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) : kpMatV G t₁ t₂ a b 0 0 = 0 := by
  rw [kpMatV_def, GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := 0)
    fun _ _ ↦ spectralMat_eq_zero_of_ne b (by omega), Finset.sum_range_zero]

@[simp] theorem kpMatV_apply_succ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) (k : ℕ) :
    kpMatV G t₁ t₂ a b (k + 1) (k + 1) =
      pderivBlockMat₁ (Finsupp.single a 1) (todaS₁ G) t₁ t₂ (k + 1) k *
        spectralMat D b k (k + 1) := by
  rw [kpMatV_def, GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := k + 1)
      (fun _ hm ↦ spectralMat_eq_zero_of_ne b (by omega)),
    Finset.sum_eq_single k
      (fun m _ hmk ↦ by rw [spectralMat_eq_zero_of_ne b (by omega), Matrix.mul_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot)]
  congr 1; ext α β
  simp only [pderivBlockMat₁_apply, pderivTime₁_apply,
    firstSubdiagMat_succ_self, GradedBlockMat.firstSubdiag_apply]

theorem kpMatV_apply_of_ne {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) {k l : ℕ} (hkl : k ≠ l) : kpMatV G t₁ t₂ a b k l = 0 := by
  rw [kpMatV_def]
  rcases l with _ | m
  · exact GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := 0)
      fun _ _ ↦ spectralMat_eq_zero_of_ne b (by omega)
  · rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := m + 1)
        (fun _ h ↦ spectralMat_eq_zero_of_ne b (by omega)),
      Finset.sum_eq_zero fun r hr ↦ ?_]
    by_cases hrm : r = m
    · subst hrm
      have h0 : pderivBlockMat₁ (Finsupp.single a 1)
          (fun s₁ s₂ ↦ firstSubdiagMat (todaS₁ G s₁ s₂)) t₁ t₂ k r = 0 := Matrix.ext fun _ _ ↦ by
        simp only [pderivBlockMat₁_apply, pderivTime₁_apply,
          firstSubdiagMat_of_ne _ (by omega), Matrix.zero_apply, deriv_const]
      rw [h0, Matrix.zero_mul]
    · rw [spectralMat_eq_zero_of_ne b (by omega), Matrix.mul_zero]

theorem isBlockDiag_kpMatV {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    (kpMatV G t₁ t₂ a b).IsBlockDiag := fun _ _ hkl ↦ kpMatV_apply_of_ne G t₁ t₂ a b hkl

/-- Symmetric KP potential matrix `U_{a,b} = -(V_{a,b} + V_{b,a})`. -/
@[expose] noncomputable def kpMatU {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) : GradedBlockMat D ℂ :=
  -(kpMatV G t₁ t₂ a b + kpMatV G t₁ t₂ b a)

theorem kpMatU_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    kpMatU G t₁ t₂ a b = -(kpMatV G t₁ t₂ a b + kpMatV G t₁ t₂ b a) := rfl

theorem isBlockDiag_kpMatU {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    (kpMatU G t₁ t₂ a b).IsBlockDiag := fun _ _ hkl ↦ by
  rw [kpMatU_def, GradedBlockMat.neg_apply, GradedBlockMat.add_apply,
    kpMatV_apply_of_ne G t₁ t₂ a b hkl, kpMatV_apply_of_ne G t₁ t₂ b a hkl, add_zero, neg_zero]

theorem kpMatU_comm {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    kpMatU G t₁ t₂ a b = kpMatU G t₁ t₂ b a := by
  rw [kpMatU_def, kpMatU_def, add_comm]

private theorem pderivScalar_add {n : ℕ} (i : Fin n) {u v : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hu : DifferentiableAt ℂ u w) (hv : DifferentiableAt ℂ v w) :
    pderivScalar i (u + v) w = pderivScalar i u w + pderivScalar i v w := by
  rw [pderivScalar_eq_fderiv i (hu.add hv), pderivScalar_eq_fderiv i hu,
    pderivScalar_eq_fderiv i hv, (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv, add_apply]

private theorem pderivScalar_mul {n : ℕ} (i : Fin n) {u v : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hu : DifferentiableAt ℂ u w) (hv : DifferentiableAt ℂ v w) :
    pderivScalar i (u * v) w = pderivScalar i u w * v w + u w * pderivScalar i v w := by
  rw [pderivScalar_eq_fderiv i (hu.mul hv), pderivScalar_eq_fderiv i hu,
    pderivScalar_eq_fderiv i hv, (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem contDiffAt_pderivScalar {n : ℕ} (i : Fin n) {f : (Fin n → ℂ) → ℂ}
    {w : Fin n → ℂ} (hf : ContDiffAt ℂ 2 f w) :
    ContDiffAt ℂ 1 (pderivScalar i f) w := by
  have hev : (fun y ↦ pderivScalar i f y) =ᶠ[𝓝 w]
      fun y ↦ fderiv ℂ f y (Pi.single i (1 : ℂ)) :=
    (hf.eventually (by simp)).mono fun y hy ↦
      pderivScalar_eq_fderiv i (hy.differentiableAt (by simp))
  have hclm : ContDiffAt ℂ 1 (fun y ↦ fderiv ℂ f y (Pi.single i (1 : ℂ))) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq hev

private theorem pderivScalar_congr_of_eventuallyEq {n : ℕ} {f g : (Fin n → ℂ) → ℂ}
    {w : Fin n → ℂ} (hfg : f =ᶠ[𝓝 w] g) (i j : Fin n) :
    pderivScalar i f w = pderivScalar i g w ∧
    pderivScalar i (pderivScalar j f) w = pderivScalar i (pderivScalar j g) w := by
  have hcont : ∀ (y : Fin n → ℂ) (k : Fin n),
      Filter.Tendsto (fun s : ℂ ↦ Function.update y k (y k + s)) (𝓝 0) (𝓝 y) := fun y k ↦ by
    simpa using (hasDerivAt_update_single y k).continuousAt.tendsto
  have h1 : pderivScalar i f w = pderivScalar i g w := by
    rw [pderivScalar_def, pderivScalar_def]
    exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hfg (hcont w i))
  have hev_j : pderivScalar j f =ᶠ[𝓝 w] pderivScalar j g :=
    (eventually_eventually_nhds.mpr hfg).mono fun y hy ↦ by
      rw [pderivScalar_def, pderivScalar_def]
      exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hy (hcont y j))
  refine ⟨h1, ?_⟩
  rw [pderivScalar_def, pderivScalar_def]
  exact Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.comp_tendsto hev_j (hcont w i))

private theorem pderivScalar_second_mul {n : ℕ} (i j : Fin n) {u v : (Fin n → ℂ) → ℂ}
    {w : Fin n → ℂ} (hu : ContDiffAt ℂ 2 u w) (hv : ContDiffAt ℂ 2 v w) :
    pderivScalar i (pderivScalar j (u * v)) w =
      pderivScalar i (pderivScalar j u) w * v w + pderivScalar j u w * pderivScalar i v w +
        pderivScalar i u w * pderivScalar j v w + u w * pderivScalar i (pderivScalar j v) w := by
  have hev : (fun y ↦ pderivScalar j (u * v) y) =ᶠ[𝓝 w]
      fun y ↦ pderivScalar j u y * v y + u y * pderivScalar j v y :=
    ((hu.eventually (by simp)).and (hv.eventually (by simp))).mono fun y ⟨hyu, hyv⟩ ↦
      pderivScalar_mul j (hyu.differentiableAt (by simp)) (hyv.differentiableAt (by simp))
  have hdu : ContDiffAt ℂ 1 (pderivScalar j u) w := contDiffAt_pderivScalar j hu
  have hdv : ContDiffAt ℂ 1 (pderivScalar j v) w := contDiffAt_pderivScalar j hv
  have h1 := hdu.differentiableAt one_ne_zero
  have h2 := hv.differentiableAt (by simp)
  have h3 := hu.differentiableAt (by simp)
  have h4 := hdv.differentiableAt one_ne_zero
  rw [(pderivScalar_congr_of_eventuallyEq hev i j).1,
    show (fun y ↦ pderivScalar j u y * v y + u y * pderivScalar j v y) =
      (pderivScalar j u * v) + (u * pderivScalar j v) from rfl,
    pderivScalar_add i (h1.mul h2) (h3.mul h4),
    pderivScalar_mul i h1 h2, pderivScalar_mul i h3 h4]
  ring

private theorem pderivScalar_sum_mul_second {n : ℕ} {ι : Type*} (s : Finset ι)
    (u v : ι → (Fin n → ℂ) → ℂ) (i j : Fin n)
    (hu : ∀ a ∈ s, ContDiffAt ℂ 2 (u a) 0) (hv : ∀ a ∈ s, ContDiffAt ℂ 2 (v a) 0) :
    pderivScalar i (fun w ↦ ∑ a ∈ s, u a w * v a w) 0 =
      ∑ a ∈ s, (pderivScalar i (u a) 0 * v a 0 + u a 0 * pderivScalar i (v a) 0) ∧
    pderivScalar i (pderivScalar j (fun w ↦ ∑ a ∈ s, u a w * v a w)) 0 =
      ∑ a ∈ s, (pderivScalar i (pderivScalar j (u a)) 0 * v a 0 +
        pderivScalar j (u a) 0 * pderivScalar i (v a) 0 +
        pderivScalar i (u a) 0 * pderivScalar j (v a) 0 +
        u a 0 * pderivScalar i (pderivScalar j (v a)) 0) := by
  have huv : ∀ a ∈ s, ContDiffAt ℂ 2 (fun w ↦ u a w * v a w) 0 :=
    fun a ha ↦ (hu a ha).mul (hv a ha)
  have hfirst : ∀ (k : Fin n), ∀ᶠ w : Fin n → ℂ in 𝓝 0,
      pderivScalar k (fun w' ↦ ∑ a ∈ s, u a w' * v a w') w =
        ∑ a ∈ s, pderivScalar k (fun w' ↦ u a w' * v a w') w := fun k ↦ by
    have hall : ∀ᶠ w : Fin n → ℂ in 𝓝 0, ∀ a ∈ s,
        DifferentiableAt ℂ (fun w' ↦ u a w' * v a w') w :=
      (Filter.eventually_all_finset s).mpr fun a ha ↦
        ((huv a ha).eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by simp)
    refine hall.mono fun w hw ↦ ?_
    rw [pderivScalar_eq_fderiv k (DifferentiableAt.fun_sum hw),
      (HasFDerivAt.fun_sum fun a ha ↦ (hw a ha).hasFDerivAt).fderiv, sum_apply]
    exact Finset.sum_congr rfl fun a ha ↦ (pderivScalar_eq_fderiv k (hw a ha)).symm
  refine ⟨?_, ?_⟩
  · rw [(hfirst i).self_of_nhds]
    exact Finset.sum_congr rfl fun a ha ↦
      pderivScalar_mul i ((hu a ha).differentiableAt (by simp))
        ((hv a ha).differentiableAt (by simp))
  · rw [(pderivScalar_congr_of_eventuallyEq (hfirst j) i j).1]
    have hdiff_j : ∀ a ∈ s,
        DifferentiableAt ℂ (pderivScalar j (fun w' ↦ u a w' * v a w')) 0 :=
      fun a ha ↦ (contDiffAt_pderivScalar j (huv a ha)).differentiableAt one_ne_zero
    rw [pderivScalar_eq_fderiv i (DifferentiableAt.fun_sum hdiff_j),
      (HasFDerivAt.fun_sum fun a ha ↦ (hdiff_j a ha).hasFDerivAt).fderiv, sum_apply]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← pderivScalar_eq_fderiv i (hdiff_j a ha)]
    exact pderivScalar_second_mul i j (hu a ha) (hv a ha)

private theorem pderivBlockMat₁_eq_pderivScalar_single {D n : ℕ} (t₁ t₂ : TimeSeq D)
    (γs : Fin n → Fin D →₀ ℕ) (i : Fin n)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (k l : ℕ) (α : GradeIdx D k)
    (β : GradeIdx D l) :
    pderivBlockMat₁ (γs i) F t₁ t₂ k l α β =
      pderivScalar i (fun w ↦ F (stepTime t₁ γs w) t₂ k l α β) 0 := by
  rw [pderivBlockMat₁_apply, pderivTime₁_apply, pderivScalar_def]
  exact congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun s ↦ by
    have heq : stepTime t₁ γs (Function.update (0 : Fin n → ℂ) i ((0 : Fin n → ℂ) i + s)) =
        Function.update t₁ (γs i) (t₁ (γs i) + s) := by
      rw [stepTime_add_single, stepTime_zero]
    rw [heq])

private theorem pderivBlockMat₁_eq_pderivScalar_second {D n : ℕ} (t₁ t₂ : TimeSeq D)
    (γs : Fin n → Fin D →₀ ℕ) (i j : Fin n)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (k l : ℕ) (α : GradeIdx D k)
    (β : GradeIdx D l) :
    pderivBlockMat₁ (γs i) (fun s₁ s₂ ↦ pderivBlockMat₁ (γs j) F s₁ s₂) t₁ t₂ k l α β =
      pderivScalar i (pderivScalar j (fun w ↦ F (stepTime t₁ γs w) t₂ k l α β)) 0 := by
  rw [pderivBlockMat₁_apply, pderivTime₁_apply, pderivScalar_def]
  refine congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun s ↦ ?_)
  rw [pderivBlockMat₁_apply, pderivTime₁_apply, pderivScalar_def]
  refine congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun u ↦ ?_)
  have h1 : stepTime t₁ γs (Function.update (0 : Fin n → ℂ) i ((0 : Fin n → ℂ) i + s)) =
      Function.update t₁ (γs i) (t₁ (γs i) + s) := by
    rw [stepTime_add_single, stepTime_zero]
  rw [stepTime_add_single, h1]

private theorem pderiv_todaS₁_slt {D : ℕ} (G : GradedBlockMat D ℂ) (γ : Fin D →₀ ℕ)
    (s₁ s₂ : TimeSeq D) : (pderivBlockMat₁ γ (todaS₁ G) s₁ s₂).IsStrictlyLowerTriangular :=
  fun r c hrc ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply]
    by_cases h : r = c
    · subst h
      rw [show (fun s : ℂ ↦ todaS₁ G (Function.update s₁ γ (s₁ γ + s)) s₂ r r δ η) =
          fun _ ↦ (1 : Matrix (GradeIdx D r) (GradeIdx D r) ℂ) δ η from funext fun s ↦ by
            rw [(isLowerUnitriangular_todaS₁ G _ s₂).2 r], deriv_const]
    · rw [show (fun s : ℂ ↦ todaS₁ G (Function.update s₁ γ (s₁ γ + s)) s₂ r c δ η) =
          fun _ ↦ (0 : ℂ) from funext fun s ↦ by
            rw [(isLowerUnitriangular_todaS₁ G _ s₂).1 r c (by omega), Matrix.zero_apply],
        deriv_const]

private theorem pderiv_todaS₁_second_slt {D : ℕ} (G : GradedBlockMat D ℂ)
    (γ₁ γ₂ : Fin D →₀ ℕ) (s₁ s₂ : TimeSeq D) :
    (pderivBlockMat₁ γ₁ (fun r₁ r₂ ↦ pderivBlockMat₁ γ₂ (todaS₁ G) r₁ r₂)
      s₁ s₂).IsStrictlyLowerTriangular := fun r c hrc ↦ Matrix.ext fun δ η ↦ by
  rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply]
  rw [show (fun s : ℂ ↦ pderivBlockMat₁ γ₂ (todaS₁ G) (Function.update s₁ γ₁ (s₁ γ₁ +
    s)) s₂ r c δ η) =
      fun _ ↦ 0 from funext fun s ↦ by
        rw [pderiv_todaS₁_slt G γ₂ _ s₂ r c hrc, Matrix.zero_apply], deriv_const]

private theorem pderiv_tildeS₂_ut {D : ℕ} (G : GradedBlockMat D ℂ) (γ : Fin D →₀ ℕ)
    (s₁ s₂ : TimeSeq D) : (pderivBlockMat₁ γ (tildeS₂ G) s₁ s₂).IsUpperTriangular :=
  fun r c hrc ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply]
    rw [show (fun s : ℂ ↦ tildeS₂ G (Function.update s₁ γ (s₁ γ + s)) s₂ r c δ η) = fun _ ↦ 0 from
        funext fun s ↦ by rw [isUpperTriangular_tildeS₂ _ _ _ r c hrc, Matrix.zero_apply],
      deriv_const]

private theorem isRowFinite_sub_kp {D : ℕ} {A B : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) : (A - B).IsRowFinite := fun m ↦ by
  obtain ⟨N₁, hN₁⟩ := hA m; obtain ⟨N₂, hN₂⟩ := hB m
  refine ⟨max N₁ N₂, fun c hc ↦ ?_⟩
  rw [GradedBlockMat.sub_apply, hN₁ c (le_trans (le_max_left _ _) hc),
    hN₂ c (le_trans (le_max_right _ _) hc), sub_zero]

private theorem stepTime_todaS₁_contDiffAt {D n : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (γs : Fin n → Fin D →₀ ℕ)
    (r c : ℕ) (α : GradeIdx D r) (β : GradeIdx D c) :
    ContDiffAt ℂ 2 (fun w : Fin n → ℂ ↦ todaS₁ G (stepTime t₁ γs w) t₂ r c α β) 0 := by
  have hqd_n : IsQuasiDefiniteUpTo
      (todaGram G (stepTime t₁ γs 0) (stepTime t₂ Fin.elim0 0)) (r + 2) := by
    rw [stepTime_zero, stepTime_zero, isQuasiDefiniteUpTo_iff]; exact fun m _ ↦ hqd m
  let g : (Fin n → ℂ) → (Fin n → ℂ) × (Fin 0 → ℂ) := fun w ↦ (w, (0 : Fin 0 → ℂ))
  have hst : (fun w : Fin n → ℂ ↦ todaS₁ G (stepTime t₁ γs w) t₂ r c α β) =
      (fun p : (Fin n → ℂ) × (Fin 0 → ℂ) ↦
        todaS₁ G (stepTime t₁ γs p.1) (stepTime t₂ Fin.elim0 p.2) r c α β) ∘ g :=
    funext fun w ↦ by dsimp only [Function.comp_apply, g]; rw [stepTime_zero]
  rw [hst]
  have hcd := contDiffAt_stepGram_todaS₁ hG ht₁ ht₂ γs Fin.elim0
    (w₀ := g 0) hqd_n r (by omega) c α β
  have hg : ContDiffAt ℂ 2 g 0 := contDiffAt_id.prodMk contDiffAt_const
  exact (hcd.of_le (WithTop.coe_le_coe.mpr le_top)).comp 0 hg

private theorem stepTime_todaGram_contDiff {D n : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs : Fin n → Fin D →₀ ℕ) (r c : ℕ) (α : GradeIdx D r) (β : GradeIdx D c) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : Fin n → ℂ ↦ todaGram G (stepTime t₁ γs w) t₂ r c α β) := by
  have hst : (fun w : Fin n → ℂ ↦ todaGram G (stepTime t₁ γs w) t₂ r c α β) =
      (fun p : (Fin n → ℂ) × (Fin 0 → ℂ) ↦
        todaGram G (stepTime t₁ γs p.1) (stepTime t₂ Fin.elim0 p.2) r c α β) ∘
      fun w : Fin n → ℂ ↦ (w, (0 : Fin 0 → ℂ)) := funext fun w ↦ by
    dsimp only [Function.comp_apply]; rw [stepTime_zero]
  rw [hst]
  exact (contDiff_stepGram hG ht₁ ht₂ γs Fin.elim0 r c α β).comp
    (contDiff_id.prodMk contDiff_const)

private theorem pderivScalar_todaGram_step {D n : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs : Fin n → Fin D →₀ ℕ) (w : Fin n → ℂ) (r c : ℕ) (α : GradeIdx D r) (β : GradeIdx D c)
    (i : Fin n) :
    pderivScalar i (fun w' ↦ todaGram G (stepTime t₁ γs w') t₂ r c α β) w =
      ((spectralPow D (γs i)).mul (todaGram G (stepTime t₁ γs w) t₂)) r c α β := by
  rw [pderivScalar_def]
  have hfn : (fun s : ℂ ↦ todaGram G (stepTime t₁ γs (Function.update w i (w i + s))) t₂ r c α β) =
      fun s ↦ todaGram G (Function.update (stepTime t₁ γs w) (γs i)
        (stepTime t₁ γs w (γs i) + s)) t₂ r c α β :=
    funext fun s ↦ by rw [stepTime_add_single]
  rw [hfn]
  change pderivBlockMat₁ (γs i) (todaGram G) (stepTime t₁ γs w) t₂ r c α β = _
  rw [pderivBlockMat₁_todaGram hG (isEntireTime_stepTime ht₁ γs w) ht₂]

private theorem pderivScalar_second_todaGram {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (a b : Fin D) (r c : ℕ) (α : GradeIdx D r) (β : GradeIdx D c) :
    pderivScalar 0 (pderivScalar 1 (fun w : Fin 3 → ℂ ↦ todaGram G
      (stepTime t₁ ![Finsupp.single a 1, Finsupp.single b 1,
        Finsupp.single a 1 + Finsupp.single b 1] w) t₂ r c α β)) 0 =
      ((spectralPow D (Finsupp.single a 1 + Finsupp.single b 1)).mul (todaGram G t₁ t₂))
        r c α β := by
  let ea := Finsupp.single a 1; let eb := Finsupp.single b 1; let eab := ea + eb
  let γs : Fin 3 → Fin D →₀ ℕ := ![ea, eb, eab]
  have hG_cd := stepTime_todaGram_contDiff hG ht₁ ht₂ γs
  have h1 : pderivScalar 1 (fun w' ↦ todaGram G (stepTime t₁ γs w') t₂ r c α β) =
      fun w ↦ ∑ m ∈ Finset.range (r + 2), ∑ η : GradeIdx D m,
        spectralMat D b r m α η * todaGram G (stepTime t₁ γs w) t₂ m c η β := funext fun w ↦ by
    rw [pderivScalar_todaGram_step hG ht₁ ht₂ γs w r c α β 1]
    change ((spectralMat D b).mul (todaGram G (stepTime t₁ γs w) t₂)) r c α β = _
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := r + 2)
      (fun m hm ↦ spectralMat_eq_zero_of_ne b (by omega)), Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
  rw [show pderivScalar 1 (fun w' ↦ todaGram G (stepTime t₁ γs w') t₂ r c α β) = _ from h1,
    pderivScalar_def]
  have hdiff_m : ∀ m ∈ Finset.range (r + 2), ∀ η : GradeIdx D m,
      DifferentiableAt ℂ (fun s ↦ todaGram G (stepTime t₁ γs (Function.update 0 0
        ((0 : Fin 3 → ℂ) 0 + s))) t₂ m c η β) 0 := fun m _ η ↦
    ((hG_cd m c η β).differentiable (by simp) _).comp 0
      (hasDerivAt_update_single (0 : Fin 3 → ℂ) 0).differentiableAt
  rw [(HasDerivAt.fun_sum fun m hm ↦ HasDerivAt.fun_sum fun η _ ↦
    ((hdiff_m m hm η).hasDerivAt.const_mul (spectralMat D b r m α η))).deriv]
  have h2 : ∑ m ∈ Finset.range (r + 2), ∑ η : GradeIdx D m,
      spectralMat D b r m α η *
        deriv (fun s ↦ todaGram G (stepTime t₁ γs (Function.update 0 0 ((0 : Fin 3 → ℂ) 0 + s)))
          t₂ m c η β) 0 =
      ((spectralMat D b).mul ((spectralMat D a).mul (todaGram G t₁ t₂))) r c α β := by
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := r + 2)
      (fun m hm ↦ spectralMat_eq_zero_of_ne b (by omega)), Matrix.sum_apply]
    refine (Finset.sum_congr rfl fun m _ ↦
      (Matrix.mul_apply.trans (Finset.sum_congr rfl fun η _ ↦ ?_))).symm
    congr 1
    have h0 := pderivScalar_todaGram_step hG ht₁ ht₂ γs 0 m c η β 0
    rw [pderivScalar_def, stepTime_zero] at h0
    exact h0.symm
  rw [h2, ← GradedBlockMat.mul_assoc (Or.inl ⟨(isBanded_spectralMat D b).isRowFinite,
      (isBanded_spectralMat D a).isRowFinite⟩),
    spectralMat_def, spectralMat_def, spectralPow_mul, add_comm eb ea]

private theorem todaS₁_mul_todaGram_of_trunc_det_ne_zero {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} {k l : ℕ}
    (hdet : ∀ m ∈ Finset.range (max k l + 2), ((todaGram G t₁ t₂).trunc m).det ≠ 0) :
    ((todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂)) k l = tildeS₂ G t₁ t₂ k l := by
  let A := todaGram G t₁ t₂; let N := max k l + 1
  have hqd : ∀ r < N + 1, (A.trunc r).det ≠ 0 := fun r hr ↦ hdet r (Finset.mem_range.mpr hr)
  have hqdT : ∀ r < N + 1, (A.transpose.trunc r).det ≠ 0 := fun r hr ↦ by
    rw [GradedBlockMat.trunc_transpose, Matrix.det_transpose]; exact hqd r hr
  have hsum_row : ∀ (B C : GradedBlockMat D ℂ) (p m : ℕ) (hm : m < p) (α : GradeIdx D p)
      (β : GradeIdx D m),
      (∑ r ∈ Finset.range p, (B p r * C r m) α β) =
        (B.rowBlock p p * C.trunc p) α (⟨⟨m, hm⟩, β⟩ : TruncIdx D p) := fun B C p m hm α β ↦ by
    let j₀ : TruncIdx D p := ⟨⟨m, hm⟩, β⟩
    change (∑ r ∈ Finset.range p, (B p r * C r m) α β) = (B.rowBlock p p * C.trunc p) α j₀
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (B p r * C r m) α β) p, Matrix.mul_apply]
    exact ((Fintype.sum_sigma (f := fun j : Σ r : Fin p, GradeIdx D r.1 ↦
      B p j.1.1 α j.2 * C j.1.1 m j.2 β)).trans
      (Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_apply (M := B p r.1) (N := C r.1 m)).symm)).symm
  have hsum_col : ∀ (B C : GradedBlockMat D ℂ) (p : ℕ) (α β : GradeIdx D p),
      (∑ r ∈ Finset.range p, (B p r * C r p) α β) = (B.rowBlock p p * C.colBlock p p) α β :=
    fun B C p α β ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (B p r * C r p) α β) p, Matrix.mul_apply]
      exact ((Fintype.sum_sigma (f := fun j : Σ r : Fin p, GradeIdx D r.1 ↦
        B p j.1.1 α j.2 * C j.1.1 p j.2 β)).trans
        (Finset.sum_congr rfl fun r _ ↦ (Matrix.mul_apply (M := B p r.1) (N := C r.1 p)).symm)).symm
  have hlt₁ : ∀ {B : GradedBlockMat D ℂ}, (∀ r < N + 1, (B.trunc r).det ≠ 0) →
      ∀ p ≤ N, ∀ m < p, ((gaussBorelS₁ B).mul B) p m = 0 := fun {B} hB p hp m hmp ↦ by
    have hL₁ := isLowerUnitriangular_gaussBorelS₁ B
    refine Matrix.ext fun α β ↦ ?_
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1, Finset.sum_range_succ,
      hL₁.2 p, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
      hsum_row _ B p m hmp α β, gaussBorelS₁_rowBlock,
      Matrix.nonsing_inv_mul_cancel_right (B.trunc p) (-B.rowBlock p p)
        (Ne.isUnit (hB p (by omega)))]
    exact neg_add_cancel (B p m α β)
  have hdiag₁ : ∀ p : ℕ, ((gaussBorelS₁ A).mul A) p p = gaussBorelH A p p := fun p ↦
    Matrix.ext fun α β ↦ by
      have hL₁ := isLowerUnitriangular_gaussBorelS₁ A
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1, Finset.sum_range_succ,
        hL₁.2 p, Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply, gaussBorelH_diag,
        quasiDetLast_eq_sub_mul, hsum_col _ A p α β, gaussBorelS₁_rowBlock]
      simp [sub_eq_add_neg, add_comm, Matrix.neg_mul]
  have hU₂T := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (isLowerUnitriangular_todaS₂ G t₁ t₂).1
  have hU₂iT := GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₂ G t₁ t₂)).1
  have hcleared : ∀ p < N, ∀ m < N,
      (((todaS₁ G t₁ t₂).mul A).mul (todaS₂ G t₁ t₂).transpose) p m = todaH G t₁ t₂ p m :=
    fun p hp m hm ↦ by
      have hL₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
      rcases lt_trichotomy p m with hpm | rfl | hmp
      · rw [GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hL₁.1.isRowFinite, hU₂T.isColFinite⟩)),
          GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁.1,
          isBlockDiag_todaH G t₁ t₂ p m (Nat.ne_of_lt hpm)]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have htr := congrArg Matrix.transpose
          (hlt₁ hqdT m (by omega) r (lt_of_lt_of_le (Finset.mem_range.mp hr) hpm))
        rw [Matrix.transpose_zero, ← GradedBlockMat.transpose_apply, GradedBlockMat.transpose_mul,
          GradedBlockMat.transpose_transpose] at htr
        rw [todaS₂_def, show gaussBorelS₂ (todaGram G t₁ t₂) = gaussBorelS₁ A.transpose from rfl,
          htr, Matrix.mul_zero]
      · rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂T, Finset.sum_range_succ,
          GradedBlockMat.transpose_apply, (isLowerUnitriangular_todaS₂ G t₁ t₂).2 p,
          Matrix.transpose_one, Matrix.mul_one, todaS₁_def, hdiag₁ p, todaH_def,
          Finset.sum_eq_zero fun r hr ↦ by
            rw [hlt₁ hqd p (by omega) r (Finset.mem_range.mp hr), Matrix.zero_mul], zero_add]
      · rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂T,
          isBlockDiag_todaH G t₁ t₂ p m (Nat.ne_of_gt hmp), todaS₁_def]
        exact Finset.sum_eq_zero fun r hr ↦ by
          rw [hlt₁ hqd p (by omega) r (lt_of_lt_of_le (Finset.mem_range.mp hr) hmp),
            Matrix.zero_mul]
  have hid : (todaS₂ G t₁ t₂).transpose.mul (todaS₂ G t₁ t₂).unitriInv.transpose = 1 := by
    rw [← GradedBlockMat.transpose_mul,
      GradedBlockMat.unitriInv_mul (isLowerUnitriangular_todaS₂ G t₁ t₂),
      GradedBlockMat.transpose_one]
  conv_lhs => rw [← GradedBlockMat.mul_one ((todaS₁ G t₁ t₂).mul A), ← hid,
    ← GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂T.isColFinite, hU₂iT.isColFinite⟩))]
  rw [tildeS₂_def, GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂iT,
    GradedBlockMat.mul_apply_of_isUpperTriangular_right _ hU₂iT]
  exact Finset.sum_congr rfl fun m hm ↦ by
    rw [hcleared k (by omega) m (by have := Finset.mem_range.mp hm; omega)]

private noncomputable def kpResS₁ {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) : GradedBlockMat D ℂ :=
  let ea := Finsupp.single a 1; let eb := Finsupp.single b 1
  pderivBlockMat₁ (ea + eb) (todaS₁ G) t₁ t₂ -
    pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂ -
    (pderivBlockMat₁ ea (todaS₁ G) t₁ t₂).mul (spectralMat D b) -
    (pderivBlockMat₁ eb (todaS₁ G) t₁ t₂).mul (spectralMat D a) -
    (kpMatU G t₁ t₂ a b).mul (todaS₁ G t₁ t₂)

private theorem isStrictlyLowerTriangular_kpResS₁ {D : ℕ} (G : GradedBlockMat D ℂ)
    (t₁ t₂ : TimeSeq D) (a b : Fin D) : (kpResS₁ G t₁ t₂ a b).IsStrictlyLowerTriangular :=
  fun k l hkl ↦ by
    let ea := Finsupp.single a 1; let eb := Finsupp.single b 1
    have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
    dsimp only [kpResS₁]
    simp only [GradedBlockMat.sub_apply,
      GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_kpMatU G t₁ t₂ a b)]
    rcases lt_or_eq_of_le hkl with hlt | rfl
    · have hmul_zero : ∀ (γ : Fin D →₀ ℕ) (c : Fin D),
          ((pderivBlockMat₁ γ (todaS₁ G) t₁ t₂).mul (spectralMat D c)) k l = 0 := fun γ c ↦ by
        rcases l with _ | m
        · omega
        · rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := m + 1)
              (fun _ hr ↦ spectralMat_eq_zero_of_ne c (by omega)),
            Finset.sum_eq_single m
              (fun r _ hrm ↦ by rw [spectralMat_eq_zero_of_ne c (by omega), Matrix.mul_zero])
              (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h),
            pderiv_todaS₁_slt G γ t₁ t₂ k m (by omega), Matrix.zero_mul]
      rw [pderiv_todaS₁_slt G (ea + eb) t₁ t₂ k l hkl,
        pderiv_todaS₁_second_slt G ea eb t₁ t₂ k l hkl,
        hmul_zero ea b, hmul_zero eb a, hS₁.1 k l hlt, Matrix.mul_zero]; simp
    · rcases k with _ | m
      · have h0 : ∀ (γ : Fin D →₀ ℕ) (c : Fin D),
            ((pderivBlockMat₁ γ (todaS₁ G) t₁ t₂).mul (spectralMat D c)) 0 0 = 0 := fun γ c ↦ by
          rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := 0)
            (fun _ _ ↦ spectralMat_eq_zero_of_ne c (by omega)), Finset.sum_range_zero]
        rw [pderiv_todaS₁_slt G (ea + eb) t₁ t₂ 0 0 hkl,
          pderiv_todaS₁_second_slt G ea eb t₁ t₂ 0 0 hkl,
          h0 ea b, h0 eb a, hS₁.2 0, Matrix.mul_one, kpMatU_def, GradedBlockMat.neg_apply,
          GradedBlockMat.add_apply, kpMatV_apply_zero, kpMatV_apply_zero]; simp
      · have hdiag : ∀ (x y : Fin D),
            ((pderivBlockMat₁ (Finsupp.single x 1) (todaS₁ G) t₁ t₂).mul (spectralMat D y))
              (m + 1) (m + 1) = kpMatV G t₁ t₂ x y (m + 1) (m + 1) := fun x y ↦ by
          rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := m + 1)
              (fun _ hr ↦ spectralMat_eq_zero_of_ne y (by omega)),
            Finset.sum_eq_single m
              (fun r _ hrm ↦ by rw [spectralMat_eq_zero_of_ne y (by omega), Matrix.mul_zero])
              (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h),
            kpMatV_apply_succ]
        rw [pderiv_todaS₁_slt G (ea + eb) t₁ t₂ (m + 1) (m + 1) hkl,
          pderiv_todaS₁_second_slt G ea eb t₁ t₂ (m + 1) (m + 1) hkl,
          hdiag a b, hdiag b a, hS₁.2 (m + 1), Matrix.mul_one, kpMatU_def,
          GradedBlockMat.neg_apply, GradedBlockMat.add_apply]
        simp only [sub_eq_add_neg]; abel

private theorem kpResS₁_mul_block_eq {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (a b : Fin D) (B : GradedBlockMat D ℂ) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    let ea := Finsupp.single a 1; let eb := Finsupp.single b 1
    ((kpResS₁ G t₁ t₂ a b).mul B) k l α β =
      (∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        ((pderivBlockMat₁ (ea + eb) (todaS₁ G) t₁ t₂ k r α η -
            pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂ k r α η) *
              B r l η β -
          pderivBlockMat₁ ea (todaS₁ G) t₁ t₂ k r α η * ((spectralMat D b).mul B) r l η β -
          pderivBlockMat₁ eb (todaS₁ G) t₁ t₂ k r α η * ((spectralMat D a).mul B) r l η β)) -
        ((kpMatU G t₁ t₂ a b).mul ((todaS₁ G t₁ t₂).mul B)) k l α β := by
  intro ea eb
  have hrf1 := (pderiv_todaS₁_slt G (ea + eb) t₁ t₂).isLowerTriangular.isRowFinite
  have hrf2 := (pderiv_todaS₁_second_slt G ea eb t₁ t₂).isLowerTriangular.isRowFinite
  have hrf3 := (pderiv_todaS₁_slt G ea t₁ t₂).isLowerTriangular.isRowFinite.mul
    (isBanded_spectralMat D b).isRowFinite
  have hrf4 := (pderiv_todaS₁_slt G eb t₁ t₂).isLowerTriangular.isRowFinite.mul
    (isBanded_spectralMat D a).isRowFinite
  have hrf5 := (isBlockDiag_kpMatU G t₁ t₂ a b).isLowerTriangular.isRowFinite.mul
    (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite
  have hexp : ∀ (A M : GradedBlockMat D ℂ), A.IsLowerTriangular →
      (A.mul M) k l α β = ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r, A k r α η * M r l η β :=
    fun A M hA ↦ by
      rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hA, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
  dsimp only [kpResS₁]
  rw [GradedBlockMat.sub_mul_of_isRowFinite
        (isRowFinite_sub_kp (isRowFinite_sub_kp (isRowFinite_sub_kp hrf1 hrf2) hrf3) hrf4) hrf5,
    GradedBlockMat.sub_mul_of_isRowFinite
      (isRowFinite_sub_kp (isRowFinite_sub_kp hrf1 hrf2) hrf3) hrf4,
    GradedBlockMat.sub_mul_of_isRowFinite (isRowFinite_sub_kp hrf1 hrf2) hrf3,
    GradedBlockMat.sub_mul_of_isRowFinite hrf1 hrf2,
    GradedBlockMat.mul_assoc (Or.inl ⟨(pderiv_todaS₁_slt G ea t₁ t₂).isLowerTriangular.isRowFinite,
      (isBanded_spectralMat D b).isRowFinite⟩),
    GradedBlockMat.mul_assoc (Or.inl ⟨(pderiv_todaS₁_slt G eb t₁ t₂).isLowerTriangular.isRowFinite,
      (isBanded_spectralMat D a).isRowFinite⟩),
    GradedBlockMat.mul_assoc (Or.inl
      ⟨(isBlockDiag_kpMatU G t₁ t₂ a b).isLowerTriangular.isRowFinite,
       (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite⟩)]
  simp only [GradedBlockMat.sub_apply, Matrix.sub_apply]
  rw [hexp _ _ (pderiv_todaS₁_slt G (ea + eb) t₁ t₂).isLowerTriangular,
    hexp _ _ (pderiv_todaS₁_second_slt G ea eb t₁ t₂).isLowerTriangular,
    hexp _ _ (pderiv_todaS₁_slt G ea t₁ t₂).isLowerTriangular,
    hexp _ _ (pderiv_todaS₁_slt G eb t₁ t₂).isLowerTriangular]
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring

private theorem pderivBlockMat₁_second_wave_eq_zero {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) :
    let ea := Finsupp.single a 1; let eb := Finsupp.single b 1
    kpResS₁ G t₁ t₂ a b = 0 ∧
    pderivBlockMat₁ (ea + eb) (tildeS₂ G) t₁ t₂ -
      pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (tildeS₂ G) s₁ s₂) t₁ t₂ -
      (kpMatU G t₁ t₂ a b).mul (tildeS₂ G t₁ t₂) = 0 := by
  intro ea eb
  let eab := ea + eb; let γs : Fin 3 → Fin D →₀ ℕ := ![ea, eb, eab]
  let L₁ := kpResS₁ G t₁ t₂ a b
  let U₂ : GradedBlockMat D ℂ :=
    pderivBlockMat₁ eab (tildeS₂ G) t₁ t₂ -
      pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (tildeS₂ G) s₁ s₂) t₁ t₂ -
      (kpMatU G t₁ t₂ a b).mul (tildeS₂ G t₁ t₂)
  have hL₁_slt : L₁.IsStrictlyLowerTriangular := isStrictlyLowerTriangular_kpResS₁ G t₁ t₂ a b
  have hddU₂_ut : (pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (tildeS₂ G) s₁ s₂)
      t₁ t₂).IsUpperTriangular := fun r c hrc ↦ Matrix.ext fun δ η ↦ by
    rw [pderivBlockMat₁_apply, pderivTime₁_apply, Matrix.zero_apply]
    rw [show (fun s : ℂ ↦ pderivBlockMat₁ eb (tildeS₂ G) (Function.update t₁ ea (t₁ ea + s)) t₂
        r c δ η) = fun _ ↦ 0 from funext fun s ↦ by
          rw [pderiv_tildeS₂_ut G eb _ t₂ r c hrc, Matrix.zero_apply], deriv_const]
  have hU₂_ut : U₂.IsUpperTriangular := fun k l hlk ↦ by
    dsimp only [U₂]
    simp only [GradedBlockMat.sub_apply, pderiv_tildeS₂_ut G eab t₁ t₂ k l hlk, hddU₂_ut k l hlk,
      GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_kpMatU G t₁ t₂ a b),
      isUpperTriangular_tildeS₂ G t₁ t₂ k l hlk, Matrix.mul_zero, sub_zero]
  have hLG : L₁.mul (todaGram G t₁ t₂) = U₂ := GradedBlockMat.ext fun k l ↦ by
    have hG_cd := stepTime_todaGram_contDiff hG ht₁ ht₂ γs
    have hdet_cont : ∀ m : ℕ, ContinuousAt (fun w : Fin 3 → ℂ ↦
        ((todaGram G (stepTime t₁ γs w) t₂).trunc m).det) 0 := fun m ↦ by
      have hcd : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin 3 → ℂ ↦
          ((todaGram G (stepTime t₁ γs w) t₂).trunc m).det) := by
        simp_rw [Matrix.det_apply']
        refine ContDiff.sum fun σ _ ↦ (contDiff_const (c := (σ.sign : ℂ))).smul ?_
        classical
        have hprod : ∀ s : Finset (TruncIdx D m), ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
            (fun w : Fin 3 → ℂ ↦ ∏ i ∈ s,
              ((todaGram G (stepTime t₁ γs w) t₂).trunc m) (σ i) i) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using (contDiff_const (c := (1 : ℂ)))
          | insert i s hi ih =>
            simp_rw [Finset.prod_insert hi, GradedBlockMat.trunc_apply]
            exact (hG_cd (σ i).grade.1 i.grade.1 (σ i).idx i.idx).mul ih
        exact hprod Finset.univ
      exact hcd.continuous.continuousAt
    have hev_prod : ∀ᶠ w : Fin 3 → ℂ in 𝓝 0,
        ((todaS₁ G (stepTime t₁ γs w) t₂).mul (todaGram G (stepTime t₁ γs w) t₂)) k l =
          tildeS₂ G (stepTime t₁ γs w) t₂ k l := by
      have hall : ∀ᶠ w : Fin 3 → ℂ in 𝓝 0, ∀ m ∈ Finset.range (max k l + 2),
          ((todaGram G (stepTime t₁ γs w) t₂).trunc m).det ≠ 0 := by
        rw [Filter.eventually_all_finset]; intro m _
        refine (hdet_cont m).eventually_ne ?_; rw [stepTime_zero]; exact hqd m
      exact hall.mono fun w hw ↦ todaS₁_mul_todaGram_of_trunc_det_ne_zero hw
    refine Matrix.ext fun α β ↦ ?_
    let sIdx : Finset (Σ r : ℕ, GradeIdx D r) :=
      (Finset.range (k + 1)).sigma fun r ↦ (Finset.univ : Finset (GradeIdx D r))
    have hprod_eq : (fun w : Fin 3 → ℂ ↦ tildeS₂ G (stepTime t₁ γs w) t₂ k l α β) =ᶠ[𝓝 0]
        fun w ↦ ∑ p ∈ sIdx,
          todaS₁ G (stepTime t₁ γs w) t₂ k p.1 α p.2 *
            todaGram G (stepTime t₁ γs w) t₂ p.1 l p.2 β :=
      hev_prod.mono fun w hw ↦ by
        dsimp only
        rw [← hw, GradedBlockMat.mul_apply_of_isLowerTriangular_left
          (isLowerUnitriangular_todaS₁ _ _ _).1, Matrix.sum_apply, Finset.sum_sigma]
        exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
    have hu_cd : ∀ p ∈ sIdx, ContDiffAt ℂ 2
        (fun w ↦ todaS₁ G (stepTime t₁ γs w) t₂ k p.1 α p.2) 0 := fun p _ ↦
      stepTime_todaS₁_contDiffAt hG ht₁ ht₂ hqd γs k p.1 α p.2
    have hv_cd : ∀ p ∈ sIdx, ContDiffAt ℂ 2
        (fun w ↦ todaGram G (stepTime t₁ γs w) t₂ p.1 l p.2 β) 0 := fun p _ ↦
      (hG_cd p.1 l p.2 β).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    have hsm := pderivScalar_sum_mul_second sIdx
      (fun p w ↦ todaS₁ G (stepTime t₁ γs w) t₂ k p.1 α p.2)
      (fun p w ↦ todaGram G (stepTime t₁ γs w) t₂ p.1 l p.2 β)
    have hS₁G : (todaS₁ G t₁ t₂).mul (todaGram G t₁ t₂) = tildeS₂ G t₁ t₂ := by
      have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
      rw [todaS₁_def, hf.left_mul_eq, ← todaH_def, ← todaS₂_def, ← tildeS₂_def]
    have hd1 : pderivBlockMat₁ eab (tildeS₂ G) t₁ t₂ k l α β =
        ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
          (pderivBlockMat₁ eab (todaS₁ G) t₁ t₂ k r α η * todaGram G t₁ t₂ r l η β +
            todaS₁ G t₁ t₂ k r α η * ((spectralPow D eab).mul (todaGram G t₁ t₂)) r l η β) := by
      change pderivBlockMat₁ (γs 2) (tildeS₂ G) t₁ t₂ k l α β = _
      rw [pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ γs 2 (tildeS₂ G) k l α β,
        (pderivScalar_congr_of_eventuallyEq hprod_eq 2 1).1, (hsm 2 1 hu_cd hv_cd).1,
        Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      dsimp only
      rw [← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ γs 2 (todaS₁ G) k r α η,
        pderivScalar_todaGram_step hG ht₁ ht₂ γs 0 r l η β 2, stepTime_zero]; rfl
    have hd01 : pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (tildeS₂ G) s₁ s₂) t₁ t₂ k l α
        β =
        ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
          (pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂ k r α η *
              todaGram G t₁ t₂ r l η β +
            pderivBlockMat₁ eb (todaS₁ G) t₁ t₂ k r α η *
              ((spectralMat D a).mul (todaGram G t₁ t₂)) r l η β +
            pderivBlockMat₁ ea (todaS₁ G) t₁ t₂ k r α η *
              ((spectralMat D b).mul (todaGram G t₁ t₂)) r l η β +
            todaS₁ G t₁ t₂ k r α η * ((spectralPow D eab).mul (todaGram G t₁ t₂)) r l η β) := by
      change pderivBlockMat₁ (γs 0) (fun s₁ s₂ ↦ pderivBlockMat₁ (γs 1) (tildeS₂ G) s₁ s₂)
        t₁ t₂ k l α β = _
      rw [pderivBlockMat₁_eq_pderivScalar_second t₁ t₂ γs 0 1 (tildeS₂ G) k l α β,
        (pderivScalar_congr_of_eventuallyEq hprod_eq 0 1).2, (hsm 0 1 hu_cd hv_cd).2,
        Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      dsimp only
      rw [← pderivBlockMat₁_eq_pderivScalar_second t₁ t₂ γs 0 1 (todaS₁ G) k r α η,
        ← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ γs 0 (todaS₁ G) k r α η,
        ← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ γs 1 (todaS₁ G) k r α η,
        pderivScalar_todaGram_step hG ht₁ ht₂ γs 0 r l η β 0,
        pderivScalar_todaGram_step hG ht₁ ht₂ γs 0 r l η β 1, stepTime_zero,
        pderivScalar_second_todaGram hG ht₁ ht₂ a b r l η β]; rfl
    rw [kpResS₁_mul_block_eq G t₁ t₂ a b (todaGram G t₁ t₂) k l α β, hS₁G]
    dsimp only [U₂]; simp only [GradedBlockMat.sub_apply, Matrix.sub_apply]
    rw [hd1, hd01]; congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i := GradedBlockMat.isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)
  have hU₂_fac := isUpperTriangular_tildeS₂ G t₁ t₂
  have hU₂i := isUpperTriangular_tildeS₂Inv G t₁ t₂
  have hL₁_rf : L₁.IsRowFinite := hL₁_slt.isLowerTriangular.isRowFinite
  have hGt_fac : todaGram G t₁ t₂ = (todaS₁ G t₁ t₂).unitriInv.mul (tildeS₂ G t₁ t₂) := by
    rw [tildeS₂_def, todaS₁_def, todaH_def, todaS₂_def]; exact hf.eq_factor
  have hrel : L₁.mul (todaS₁ G t₁ t₂).unitriInv = U₂.mul (tildeS₂Inv G t₁ t₂) := by
    rw [← hLG, hGt_fac,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hL₁_rf, hU₂_fac.isColFinite⟩)),
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hU₂_fac.isColFinite, hU₂i.isColFinite⟩)),
      tildeS₂_mul_tildeS₂Inv hqd, GradedBlockMat.mul_one]
  have hslt : (L₁.mul (todaS₁ G t₁ t₂).unitriInv).IsStrictlyLowerTriangular := fun k l hkl ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hL₁_slt.isLowerTriangular]
    exact Finset.sum_eq_zero fun m _ ↦ by
      by_cases hml : m < l
      · rw [hS₁i.1 m l hml, Matrix.mul_zero]
      · rw [hL₁_slt k m (by omega), Matrix.zero_mul]
  have hut : (L₁.mul (todaS₁ G t₁ t₂).unitriInv).IsUpperTriangular := by
    rw [hrel]; exact hU₂_ut.mul hU₂i
  have hprod0 : L₁.mul (todaS₁ G t₁ t₂).unitriInv = 0 := GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k ≤ l
    · exact hslt k l hkl
    · exact hut k l (Nat.lt_of_not_ge hkl)
  have hL₁0 : L₁ = 0 := by
    rw [← GradedBlockMat.mul_one L₁, ← GradedBlockMat.unitriInv_mul hS₁,
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hL₁_rf, hS₁i.1.isRowFinite⟩), hprod0,
      GradedBlockMat.zero_mul]
  refine ⟨hL₁0, ?_⟩
  change U₂ = 0; rw [← hLG, hL₁0, GradedBlockMat.zero_mul]

private theorem pderivBlockMat₁_vacuumWave_second {D : ℕ} (t₁ t₂ : TimeSeq D) (a b : Fin D) :
    pderivBlockMat₁ (Finsupp.single a 1 + Finsupp.single b 1) (fun s₁ _ ↦ vacuumWave s₁) t₁ t₂ =
      (spectralPow D (Finsupp.single a 1 + Finsupp.single b 1)).mul (vacuumWave t₁) ∧
    pderivBlockMat₁ (Finsupp.single a 1) (fun s₁ s₂ ↦
      pderivBlockMat₁ (Finsupp.single b 1) (fun r₁ _ ↦ vacuumWave r₁) s₁ s₂) t₁ t₂ =
      (spectralPow D (Finsupp.single a 1 + Finsupp.single b 1)).mul (vacuumWave t₁) := by
  let ea := Finsupp.single a 1; let eb := Finsupp.single b 1
  refine ⟨pderivBlockMat₁_vacuumWave (ea + eb) t₁ t₂,
    GradedBlockMat.ext fun k l ↦ Matrix.ext fun α β ↦ ?_⟩
  have hinner : (fun s₁ s₂ ↦ pderivBlockMat₁ eb (fun r₁ _ ↦ vacuumWave r₁) s₁ s₂) =
      fun s₁ _ ↦ (spectralMat D b).mul (vacuumWave s₁) := funext fun s₁ ↦ funext fun s₂ ↦ by
    rw [pderivBlockMat₁_vacuumWave eb s₁ s₂, spectralMat_def]
  rw [hinner, pderivBlockMat₁_apply, pderivTime₁_apply]
  have hexp : ∀ s₁ : TimeSeq D,
      ((spectralMat D b).mul (vacuumWave s₁)) k l α β =
        ∑ η : GradeIdx D (k + 1), spectralMat D b k (k + 1) α η * vacuumWave s₁ (k + 1) l η β :=
    fun s₁ ↦ by
      rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + 2)
          (fun m hm ↦ spectralMat_eq_zero_of_ne b (by omega)),
        Finset.sum_eq_single (k + 1)
          (fun m _ hm ↦ by rw [spectralMat_eq_zero_of_ne b (by omega), Matrix.zero_mul])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1))) hnot),
        Matrix.mul_apply]
  simp_rw [hexp]
  rw [(HasDerivAt.fun_sum fun η _ ↦
    (hasDerivAt_vacuumWave t₁ ea (k + 1) l η β).const_mul (spectralMat D b k (k + 1) α η)).deriv]
  have hmul : ∑ η : GradeIdx D (k + 1),
      spectralMat D b k (k + 1) α η * ((spectralPow D ea).mul (vacuumWave t₁)) (k + 1) l η β =
      ((spectralMat D b).mul ((spectralPow D ea).mul (vacuumWave t₁))) k l α β := by
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + 2)
        (fun m hm ↦ spectralMat_eq_zero_of_ne b (by omega)),
      Finset.sum_eq_single (k + 1)
        (fun m _ hm ↦ by rw [spectralMat_eq_zero_of_ne b (by omega), Matrix.zero_mul])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1))) hnot),
      Matrix.mul_apply]
  rw [hmul, ← GradedBlockMat.mul_assoc (Or.inl ⟨(isBanded_spectralMat D b).isRowFinite,
      (isBanded_spectralPow D ea).isRowFinite⟩),
    spectralMat_def, spectralPow_mul, add_comm eb ea]

private theorem kp_mul_of_kpResS₁_zero {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D)
    (γs : Fin 3 → Fin D →₀ ℕ)
    (hγs : γs = ![Finsupp.single a 1, Finsupp.single b 1,
      Finsupp.single a 1 + Finsupp.single b 1])
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (B : TimeSeq D → GradedBlockMat D ℂ)
    (hF_ev : ∀ k l α β,
      (fun w : Fin 3 → ℂ ↦ F (stepTime t₁ γs w) t₂ k l α β) =ᶠ[𝓝 0]
      fun w ↦ ((todaS₁ G (stepTime t₁ γs w) t₂).mul (B (stepTime t₁ γs w))) k l α β)
    (hB_cd : ∀ r l η β, ContDiffAt ℂ 2
      (fun w : Fin 3 → ℂ ↦ B (stepTime t₁ γs w) r l η β) 0)
    (hB_d1 : ∀ r l η β (i : Fin 3),
      pderivScalar i (fun w : Fin 3 → ℂ ↦ B (stepTime t₁ γs w) r l η β) 0 =
        ((spectralPow D (γs i)).mul (B t₁)) r l η β)
    (hB_d01 : ∀ r l η β,
      pderivScalar 0 (pderivScalar 1
        (fun w : Fin 3 → ℂ ↦ B (stepTime t₁ γs w) r l η β)) 0 =
        ((spectralPow D (γs 2)).mul (B t₁)) r l η β) :
    pderivBlockMat₁ (γs 2) F t₁ t₂ =
      pderivBlockMat₁ (γs 0) (fun s₁ s₂ ↦ pderivBlockMat₁ (γs 1) F s₁ s₂) t₁ t₂ +
        (kpMatU G t₁ t₂ a b).mul (F t₁ t₂) := by
  subst hγs
  let ea := Finsupp.single a 1; let eb := Finsupp.single b 1; let eab := ea + eb
  have hL₁0 := (pderivBlockMat₁_second_wave_eq_zero hG ht₁ ht₂ hqd a b).1
  have hF0 : F t₁ t₂ = (todaS₁ G t₁ t₂).mul (B t₁) := GradedBlockMat.ext fun k l ↦
    Matrix.ext fun α β ↦ by
      have h0 := (hF_ev k l α β).self_of_nhds
      dsimp only at h0; rwa [stepTime_zero] at h0
  refine GradedBlockMat.ext fun k l ↦ Matrix.ext fun α β ↦ ?_
  let sIdx : Finset (Σ r : ℕ, GradeIdx D r) :=
    (Finset.range (k + 1)).sigma fun r ↦ (Finset.univ : Finset (GradeIdx D r))
  have hF_sig : (fun w : Fin 3 → ℂ ↦
      F (stepTime t₁ ![ea, eb, eab] w) t₂ k l α β) =ᶠ[𝓝 0]
      fun w ↦ ∑ p ∈ sIdx,
        todaS₁ G (stepTime t₁ ![ea, eb, eab] w) t₂ k p.1 α p.2 *
          B (stepTime t₁ ![ea, eb, eab] w) p.1 l p.2 β :=
    (hF_ev k l α β).mono fun w hw ↦ by
      dsimp only at hw ⊢
      rw [hw, GradedBlockMat.mul_apply_of_isLowerTriangular_left
        (isLowerUnitriangular_todaS₁ G _ t₂).1, Matrix.sum_apply, Finset.sum_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply
  have hu_cd : ∀ p ∈ sIdx, ContDiffAt ℂ 2
      (fun w : Fin 3 → ℂ ↦ todaS₁ G (stepTime t₁ ![ea, eb, eab] w) t₂ k p.1 α p.2) 0 :=
    fun p _ ↦ stepTime_todaS₁_contDiffAt hG ht₁ ht₂ hqd ![ea, eb, eab] k p.1 α p.2
  have hv_cd : ∀ p ∈ sIdx, ContDiffAt ℂ 2
      (fun w : Fin 3 → ℂ ↦ B (stepTime t₁ ![ea, eb, eab] w) p.1 l p.2 β) 0 :=
    fun p _ ↦ hB_cd p.1 l p.2 β
  have hsm := pderivScalar_sum_mul_second sIdx
    (fun p w ↦ todaS₁ G (stepTime t₁ ![ea, eb, eab] w) t₂ k p.1 α p.2)
    (fun p w ↦ B (stepTime t₁ ![ea, eb, eab] w) p.1 l p.2 β)
  have hF_d2 : pderivBlockMat₁ eab F t₁ t₂ k l α β =
      ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        (pderivBlockMat₁ eab (todaS₁ G) t₁ t₂ k r α η * B t₁ r l η β +
          todaS₁ G t₁ t₂ k r α η * ((spectralPow D eab).mul (B t₁)) r l η β) := by
    change pderivBlockMat₁ (![ea, eb, eab] 2) F t₁ t₂ k l α β = _
    rw [pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ ![ea, eb, eab] 2 F k l α β,
      (pderivScalar_congr_of_eventuallyEq hF_sig 2 1).1, (hsm 2 1 hu_cd hv_cd).1, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only
    rw [← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ ![ea, eb, eab] 2 (todaS₁ G) k r α η,
      hB_d1 r l η β 2, stepTime_zero]; rfl
  have hF_d01 : pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb F s₁ s₂) t₁ t₂ k l α β =
      ∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        (pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂ k r α η *
            B t₁ r l η β +
          pderivBlockMat₁ eb (todaS₁ G) t₁ t₂ k r α η * ((spectralMat D a).mul (B t₁)) r l η β +
          pderivBlockMat₁ ea (todaS₁ G) t₁ t₂ k r α η * ((spectralMat D b).mul (B t₁)) r l η β +
          todaS₁ G t₁ t₂ k r α η * ((spectralPow D eab).mul (B t₁)) r l η β) := by
    change pderivBlockMat₁ (![ea, eb, eab] 0)
      (fun s₁ s₂ ↦ pderivBlockMat₁ (![ea, eb, eab] 1) F s₁ s₂) t₁ t₂ k l α β = _
    rw [pderivBlockMat₁_eq_pderivScalar_second t₁ t₂ ![ea, eb, eab] 0 1 F k l α β,
      (pderivScalar_congr_of_eventuallyEq hF_sig 0 1).2, (hsm 0 1 hu_cd hv_cd).2, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only
    rw [← pderivBlockMat₁_eq_pderivScalar_second t₁ t₂ ![ea, eb, eab] 0 1 (todaS₁ G) k r α η,
      ← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ ![ea, eb, eab] 0 (todaS₁ G) k r α η,
      ← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ ![ea, eb, eab] 1 (todaS₁ G) k r α η,
      hB_d1 r l η β 0, hB_d1 r l η β 1, hB_d01 r l η β, stepTime_zero]; rfl
  have hres0 : ((kpResS₁ G t₁ t₂ a b).mul (B t₁)) k l α β = 0 := by
    rw [hL₁0, GradedBlockMat.zero_mul, GradedBlockMat.zero_apply, Matrix.zero_apply]
  rw [kpResS₁_mul_block_eq G t₁ t₂ a b (B t₁) k l α β, ← hF0] at hres0
  rw [GradedBlockMat.add_apply, Matrix.add_apply]
  change pderivBlockMat₁ eab F t₁ t₂ k l α β =
    pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb F s₁ s₂) t₁ t₂ k l α β +
      ((kpMatU G t₁ t₂ a b).mul (F t₁ t₂)) k l α β
  rw [hF_d2, hF_d01]
  have hdiff : (∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        (pderivBlockMat₁ eab (todaS₁ G) t₁ t₂ k r α η * B t₁ r l η β +
          todaS₁ G t₁ t₂ k r α η * ((spectralPow D eab).mul (B t₁)) r l η β)) -
      (∑ r ∈ Finset.range (k + 1), ∑ η : GradeIdx D r,
        (pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂ k r α η *
            B t₁ r l η β +
          pderivBlockMat₁ eb (todaS₁ G) t₁ t₂ k r α η * ((spectralMat D a).mul (B t₁)) r l η β +
          pderivBlockMat₁ ea (todaS₁ G) t₁ t₂ k r α η * ((spectralMat D b).mul (B t₁)) r l η β +
          todaS₁ G t₁ t₂ k r α η * ((spectralPow D eab).mul (B t₁)) r l η β)) -
      ((kpMatU G t₁ t₂ a b).mul (F t₁ t₂)) k l α β = 0 := by
    rw [← hres0]; congr 1
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ by ring
  linear_combination hdiff

/-- Matrix-level KP differential identity for `S̃₂`:
`∂S̃₂/∂t_{1,(a,b)} = ∂²S̃₂/(∂t_{1,a} ∂t_{1,b}) + U_{a,b} S̃₂`. -/
theorem kp_tildeS₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) :
    pderivBlockMat₁ (Finsupp.single a 1 + Finsupp.single b 1) (tildeS₂ G) t₁ t₂ =
      pderivBlockMat₁ (Finsupp.single a 1)
        (fun s₁ s₂ ↦ pderivBlockMat₁ (Finsupp.single b 1) (tildeS₂ G) s₁ s₂) t₁ t₂ +
        (kpMatU G t₁ t₂ a b).mul (tildeS₂ G t₁ t₂) := by
  have hU₂ := (pderivBlockMat₁_second_wave_eq_zero hG ht₁ ht₂ hqd a b).2
  rw [sub_sub, sub_eq_zero] at hU₂; exact hU₂

/-- Matrix-level KP differential identity for `W₁`:
`∂W₁/∂t_{1,(a,b)} = ∂²W₁/(∂t_{1,a} ∂t_{1,b}) + U_{a,b} W₁`. -/
theorem kp_waveMat₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) :
    pderivBlockMat₁ (Finsupp.single a 1 + Finsupp.single b 1) (waveMat₁ G) t₁ t₂ =
      pderivBlockMat₁ (Finsupp.single a 1)
        (fun s₁ s₂ ↦ pderivBlockMat₁ (Finsupp.single b 1) (waveMat₁ G) s₁ s₂) t₁ t₂ +
        (kpMatU G t₁ t₂ a b).mul (waveMat₁ G t₁ t₂) := by
  let γs : Fin 3 → Fin D →₀ ℕ :=
    ![Finsupp.single a 1, Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single b 1]
  exact kp_mul_of_kpResS₁_zero hG ht₁ ht₂ hqd a b γs rfl (waveMat₁ G) vacuumWave
    (fun k l α β ↦ Filter.EventuallyEq.of_eq (funext fun w ↦ by rw [waveMat₁_def]))
    (fun r l η β ↦ (contDiff_vacuumWave_stepTime t₁ γs r l η β).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top))
    (fun r l η β i ↦ by
      rw [← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ γs i (fun s₁ _ ↦ vacuumWave s₁) r l η β,
        pderivBlockMat₁_vacuumWave])
    (fun r l η β ↦ by
      rw [← pderivBlockMat₁_eq_pderivScalar_second t₁ t₂ γs 0 1 (fun s₁ _ ↦ vacuumWave s₁) r l η β]
      exact congrArg (fun M : GradedBlockMat D ℂ ↦ M r l η β)
        (pderivBlockMat₁_vacuumWave_second t₁ t₂ a b).2)

private theorem waveMat₂_eventuallyEq_todaS₁_mul_todaGram {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : IsExpBoundedMat G) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs : Fin 3 → Fin D →₀ ℕ)
    (hqd_nbhd : ∀ᶠ w : Fin 3 → ℂ in 𝓝 0,
      IsQuasiDefiniteMat (todaGram G (stepTime t₁ γs w) t₂)) (k l : ℕ) (α : GradeIdx D k)
    (β : GradeIdx D l) :
    (fun w : Fin 3 → ℂ ↦ waveMat₂ G (stepTime t₁ γs w) t₂ k l α β) =ᶠ[𝓝 0]
      fun w ↦ ((todaS₁ G (stepTime t₁ γs w) t₂).mul (todaGram G (stepTime t₁ γs w) 0)) k l α β :=
  hqd_nbhd.mono fun w hw ↦ by
    dsimp only
    have ht₁w := isEntireTime_stepTime ht₁ γs w
    have hW := waveMat₁_mul_gram hG ht₁w ht₂ hw
    rw [waveMat₁_def] at hW
    have hassoc : ((todaS₁ G (stepTime t₁ γs w) t₂).mul (vacuumWave (stepTime t₁ γs w))).mul G =
        (todaS₁ G (stepTime t₁ γs w) t₂).mul ((vacuumWave (stepTime t₁ γs w)).mul G) :=
      mul_assoc_of_isRowFinite_summable_kp (isLowerUnitriangular_todaS₁ _ _ _).1.isRowFinite
        fun r l' α' β' ↦ by
          obtain ⟨C, R, hC, hR, hb⟩ := hG
          exact Pi.summable.mp (Pi.summable.mp
            (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) (ht₁w R (by linarith)) r l').1
            α') β'
    rw [← hW, hassoc, todaGram_def, neg_zero, vacuumWave_zero, GradedBlockMat.transpose_one,
      GradedBlockMat.mul_one]

private theorem isQuasiDefiniteMat_of_nhds {D : ℕ} {G : GradedBlockMat D ℂ}
    {t₁ t₂ : TimeSeq D} (γs : Fin 3 → Fin D →₀ ℕ)
    (hqd_nbhd : ∀ᶠ w : Fin 3 → ℂ in 𝓝 0, IsQuasiDefiniteMat (todaGram G (stepTime t₁ γs w) t₂)) :
    IsQuasiDefiniteMat (todaGram G t₁ t₂) := by
  have h0 := hqd_nbhd.self_of_nhds
  rwa [stepTime_zero] at h0

private theorem todaGram_step_contDiffAt {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ : TimeSeq D} (ht₁ : IsEntireTime t₁) (γs : Fin 3 → Fin D →₀ ℕ) (r l : ℕ)
    (η : GradeIdx D r) (β : GradeIdx D l) :
    ContDiffAt ℂ 2 (fun w : Fin 3 → ℂ ↦ todaGram G (stepTime t₁ γs w) 0 r l η β) 0 :=
  (stepTime_todaGram_contDiff hG ht₁ isEntireTime_zero γs r l η β).contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)

private theorem todaGram_step_pderiv1 {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ : TimeSeq D} (ht₁ : IsEntireTime t₁) (γs : Fin 3 → Fin D →₀ ℕ) (r l : ℕ)
    (η : GradeIdx D r) (β : GradeIdx D l) (i : Fin 3) :
    pderivScalar i (fun w : Fin 3 → ℂ ↦ todaGram G (stepTime t₁ γs w) 0 r l η β) 0 =
      ((spectralPow D (γs i)).mul (todaGram G t₁ 0)) r l η β := by
  have h := pderivScalar_todaGram_step hG ht₁ isEntireTime_zero γs 0 r l η β i
  rwa [stepTime_zero] at h

private theorem todaGram_step_pderiv01 {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ : TimeSeq D} (ht₁ : IsEntireTime t₁) (a b : Fin D) (γs : Fin 3 → Fin D →₀ ℕ)
    (hγs : γs = ![Finsupp.single a 1, Finsupp.single b 1,
      Finsupp.single a 1 + Finsupp.single b 1]) (r l : ℕ)
    (η : GradeIdx D r) (β : GradeIdx D l) :
    pderivScalar 0 (pderivScalar 1
      (fun w : Fin 3 → ℂ ↦ todaGram G (stepTime t₁ γs w) 0 r l η β)) 0 =
      ((spectralPow D (γs 2)).mul (todaGram G t₁ 0)) r l η β := by
  subst hγs
  exact pderivScalar_second_todaGram hG ht₁ isEntireTime_zero a b r l η β

/-- Matrix-level KP differential identity for `W₂`:
`∂W₂/∂t_{1,(a,b)} = ∂²W₂/(∂t_{1,a} ∂t_{1,b}) + U_{a,b} W₂`. -/
theorem kp_waveMat₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (a b : Fin D)
    (hqd_nbhd : ∀ᶠ w : Fin 3 → ℂ in 𝓝 0,
      IsQuasiDefiniteMat (todaGram G
        (stepTime t₁ ![Finsupp.single a 1, Finsupp.single b 1,
          Finsupp.single a 1 + Finsupp.single b 1] w) t₂)) :
    pderivBlockMat₁ (Finsupp.single a 1 + Finsupp.single b 1) (waveMat₂ G) t₁ t₂ =
      pderivBlockMat₁ (Finsupp.single a 1)
        (fun s₁ s₂ ↦ pderivBlockMat₁ (Finsupp.single b 1) (waveMat₂ G) s₁ s₂) t₁ t₂ +
        (kpMatU G t₁ t₂ a b).mul (waveMat₂ G t₁ t₂) := by
  let γs : Fin 3 → Fin D →₀ ℕ :=
    ![Finsupp.single a 1, Finsupp.single b 1, Finsupp.single a 1 + Finsupp.single b 1]
  have hqd0 : IsQuasiDefiniteMat (todaGram G t₁ t₂) :=
    isQuasiDefiniteMat_of_nhds γs hqd_nbhd
  exact kp_mul_of_kpResS₁_zero hG ht₁ ht₂ hqd0 a b γs rfl (waveMat₂ G)
    (fun s₁ ↦ todaGram G s₁ 0)
    (waveMat₂_eventuallyEq_todaS₁_mul_todaGram hG ht₁ ht₂ γs hqd_nbhd)
    (todaGram_step_contDiffAt hG ht₁ γs)
    (todaGram_step_pderiv1 hG ht₁ γs)
    (todaGram_step_pderiv01 hG ht₁ a b γs rfl)

/-- KP linear wave equation for the first Baker function `Ψ₁`:
`∂Ψ₁/∂t_{1,(a,b)} = ∂²Ψ₁/(∂t_{1,a} ∂t_{1,b}) + U_{a,b} Ψ₁`. -/
theorem kp_linear_wave {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (a b : Fin D) (z : Fin D → ℂ) :
    pderivBlockVec₁ (Finsupp.single a 1 + Finsupp.single b 1)
        (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ =
      pderivBlockVec₁ (Finsupp.single a 1)
        (fun s₁ s₂ ↦ pderivBlockVec₁ (Finsupp.single b 1)
          (fun r₁ r₂ ↦ baker₁ G r₁ r₂ z) s₁ s₂) t₁ t₂ +
        (kpMatU G t₁ t₂ a b).mulVec (baker₁ G t₁ t₂ z) := by
  let ea := Finsupp.single a 1; let eb := Finsupp.single b 1; let eab := ea + eb
  let γs : Fin 3 → Fin D →₀ ℕ := ![ea, eb, eab]
  have hL₁0 := (pderivBlockMat₁_second_wave_eq_zero hG ht₁ ht₂ hqd a b).1
  let E : (Fin 3 → ℂ) → ℂ := fun w ↦ Complex.exp (evalTimeSeries (stepTime t₁ γs w) z)
  have hEval_step : ∀ w : Fin 3 → ℂ,
      evalTimeSeries (stepTime t₁ γs w) z =
        evalTimeSeries t₁ z + w 0 * z a + w 1 * z b + w 2 * (z a * z b) := fun w ↦ by
    have hst : stepTime t₁ γs w = t₁ + (Function.update (0 : TimeSeq D) ea (w 0) +
        (Function.update (0 : TimeSeq D) eb (w 1) +
          Function.update (0 : TimeSeq D) eab (w 2))) := funext fun ξ ↦ by
      rw [stepTime_def]; simp_rw [γs]; simp [Fin.sum_univ_three]; ring
    have hev_single : ∀ (γ : Fin D →₀ ℕ) (c : ℂ),
        evalTimeSeries (Function.update (0 : TimeSeq D) γ c) z =
          c * MvPolynomial.eval z (MvPolynomial.monomial γ 1) := fun γ c ↦ by
      rw [evalTimeSeries_of_finite_support {γ} (fun δ hδ ↦ by
        rw [Function.update_of_ne (Finset.mem_singleton.not.mp hδ), Pi.zero_apply]),
        Finset.sum_singleton, Function.update_self]
    have h0u : ∀ (γ : Fin D →₀ ℕ) (c : ℂ), IsEntireTime (Function.update (0 : TimeSeq D) γ c) :=
      fun γ c ↦ (isEntireTime_zero (D := D)).update γ c
    rw [hst, evalTimeSeries_add ht₁ ((h0u ea (w 0)).add ((h0u eb (w 1)).add (h0u eab (w 2)))),
      evalTimeSeries_add (h0u ea (w 0)) ((h0u eb (w 1)).add (h0u eab (w 2))),
      evalTimeSeries_add (h0u eb (w 1)) (h0u eab (w 2)),
      hev_single ea (w 0), hev_single eb (w 1), hev_single eab (w 2)]
    have hm_ea : MvPolynomial.eval z (MvPolynomial.monomial ea (1 : ℂ)) = z a := by
      simp [ea, MvPolynomial.eval_monomial]
    have hm_eb : MvPolynomial.eval z (MvPolynomial.monomial eb (1 : ℂ)) = z b := by
      simp [eb, MvPolynomial.eval_monomial]
    have hm_eab : MvPolynomial.eval z (MvPolynomial.monomial eab (1 : ℂ)) = z a * z b := by
      rw [show MvPolynomial.monomial eab (1 : ℂ) = MvPolynomial.monomial ea 1 *
        MvPolynomial.monomial eb 1 by rw [MvPolynomial.monomial_mul_monomial, one_mul],
        map_mul, hm_ea, hm_eb]
    rw [hm_ea, hm_eb, hm_eab]; ring
  have hE_cd : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) E := by
    rw [show E = fun w ↦ Complex.exp
        (evalTimeSeries t₁ z + w 0 * z a + w 1 * z b + w 2 * (z a * z b)) from
      funext fun w ↦ by dsimp only [E]; rw [hEval_step w]]
    have hpi : ∀ i : Fin 3, ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin 3 → ℂ ↦ w i) :=
      fun i ↦ ((contDiff_pi.mp contDiff_id) i).of_le (WithTop.coe_le_coe.mpr le_top)
    exact Complex.contDiff_exp.comp (((contDiff_const.add ((hpi 0).mul contDiff_const)).add
      ((hpi 1).mul contDiff_const)).add ((hpi 2).mul contDiff_const))
  have hE_d : ∀ (i : Fin 3) (w : Fin 3 → ℂ),
      pderivScalar i E w = (![z a, z b, z a * z b] i) * E w := fun i w ↦ by
    rw [pderivScalar_def]
    have hfn : (fun s : ℂ ↦ E (Function.update w i (w i + s))) = fun s ↦ Complex.exp
        (evalTimeSeries (stepTime t₁ γs w) z + s * (![z a, z b, z a * z b] i)) :=
      funext fun s ↦ by
        dsimp only [E]; rw [hEval_step, hEval_step]; congr 1
        fin_cases i <;> simp <;> ring
    have hd : HasDerivAt (fun s : ℂ ↦ Complex.exp
        (evalTimeSeries (stepTime t₁ γs w) z + s * (![z a, z b, z a * z b] i)))
        (Complex.exp (evalTimeSeries (stepTime t₁ γs w) z + 0 * (![z a, z b, z a * z b] i)) *
          (1 * (![z a, z b, z a * z b] i))) 0 :=
      (Complex.hasDerivAt_exp _).comp 0 (((hasDerivAt_id (0 : ℂ)).mul_const _).const_add _)
    rw [hfn, hd.deriv]; dsimp only [E]; simp [mul_comm]
  have hE_d01 : pderivScalar 0 (pderivScalar 1 E) 0 = (z a * z b) * E 0 := by
    rw [show pderivScalar 1 E = fun w ↦ z b * E w from funext fun w ↦ hE_d 1 w, pderivScalar_def]
    have h0 := hE_d 0 0; rw [pderivScalar_def] at h0
    have hdiff : DifferentiableAt ℂ
        (fun s : ℂ ↦ E (Function.update (0 : Fin 3 → ℂ) 0 ((0 : Fin 3 → ℂ) 0 + s))) 0 :=
      (hE_cd.differentiable (by simp) _).comp 0
        (hasDerivAt_update_single (0 : Fin 3 → ℂ) 0).differentiableAt
    rw [((hdiff.hasDerivAt.congr_deriv h0).const_mul (z b)).deriv]; simp; ring
  ext k α
  let sIdx : Finset (Σ r : ℕ, GradeIdx D r) :=
    (Finset.range (k + 1)).sigma fun r ↦ (Finset.univ : Finset (GradeIdx D r))
  let P : (Fin 3 → ℂ) → ℂ := fun w ↦ ∑ p ∈ sIdx,
    todaS₁ G (stepTime t₁ γs w) t₂ k p.1 α p.2 * monomialEvalVec z p.1 p.2
  have hPsi_eq : ∀ w : Fin 3 → ℂ, baker₁ G (stepTime t₁ γs w) t₂ z k α = E w * P w := fun w ↦ by
    rw [baker₁_eq_exp_smul_todaEval₁ G (isEntireTime_stepTime ht₁ γs w) t₂ z,
      GradedBlockVec.smul_apply, smul_eq_mul, todaEval₁_def, todaPoly₁_def,
      evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ G _ t₂).1.isRowFinite,
      evalPolyVec_monomialPolyVec, GradedBlockMat.mulVec_apply_of_isLowerTriangular
        (isLowerUnitriangular_todaS₁ G _ t₂).1]
    dsimp only [E, P, sIdx]; rw [Finset.sum_sigma]; simp only [smul_eq_mul]
  have hP_cd : ContDiffAt ℂ 2 P 0 := ContDiffAt.sum fun p _ ↦
    (stepTime_todaS₁_contDiffAt hG ht₁ ht₂ hqd γs k p.1 α p.2).mul contDiffAt_const
  have hsm_P := pderivScalar_sum_mul_second sIdx
    (fun p w ↦ todaS₁ G (stepTime t₁ γs w) t₂ k p.1 α p.2) (fun p _ ↦ monomialEvalVec z p.1 p.2)
  have hu_P : ∀ p ∈ sIdx, ContDiffAt ℂ 2
      (fun w ↦ todaS₁ G (stepTime t₁ γs w) t₂ k p.1 α p.2) 0 :=
    fun p _ ↦ stepTime_todaS₁_contDiffAt hG ht₁ ht₂ hqd γs k p.1 α p.2
  have hv_P : ∀ p ∈ sIdx, ContDiffAt ℂ 2 (fun _ : Fin 3 → ℂ ↦ monomialEvalVec z p.1 p.2) 0 :=
    fun _ _ ↦ contDiffAt_const
  have hc0 : ∀ (i : Fin 3) (r : ℕ) (η : GradeIdx D r),
      pderivScalar i (fun _ : Fin 3 → ℂ ↦ monomialEvalVec z r η) 0 = 0 :=
    fun i r η ↦ by rw [pderivScalar_def, deriv_const]
  have hP_d : ∀ i : Fin 3, pderivScalar i P 0 =
      ((pderivBlockMat₁ (γs i) (todaS₁ G) t₁ t₂).mulVec (monomialEvalVec z)) k α := fun i ↦ by
    rw [(hsm_P i 1 hu_P hv_P).1, Finset.sum_sigma, GradedBlockMat.mulVec_apply_of_isLowerTriangular
      (pderiv_todaS₁_slt G (γs i) t₁ t₂).isLowerTriangular]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only; rw [hc0 i r η, mul_zero, add_zero, smul_eq_mul,
      ← pderivBlockMat₁_eq_pderivScalar_single t₁ t₂ γs i (todaS₁ G) k r α η]
  have hP_d01 : pderivScalar 0 (pderivScalar 1 P) 0 =
      ((pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂).mulVec
        (monomialEvalVec z)) k α := by
    rw [(hsm_P 0 1 hu_P hv_P).2, Finset.sum_sigma, GradedBlockMat.mulVec_apply_of_isLowerTriangular
      (pderiv_todaS₁_second_slt G ea eb t₁ t₂).isLowerTriangular]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
    dsimp only
    have hc01 : pderivScalar 0 (pderivScalar 1 (fun _ : Fin 3 →
        ℂ ↦ monomialEvalVec z r η)) 0 = 0 := by
      rw [show pderivScalar 1 (fun _ : Fin 3 → ℂ ↦ monomialEvalVec z r η) = fun _ ↦ 0 from
        funext fun _ ↦ by rw [pderivScalar_def, deriv_const], pderivScalar_def, deriv_const]
    rw [hc0 0 r η, hc0 1 r η, hc01, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero,
      smul_eq_mul]
    change pderivScalar (0 : Fin 3) (pderivScalar (1 : Fin 3)
        (fun w ↦ todaS₁ G (stepTime t₁ γs w) t₂ k r α η)) 0 * monomialEvalVec z r η = _
    rw [← pderivBlockMat₁_eq_pderivScalar_second t₁ t₂ γs 0 1 (todaS₁ G) k r α η]; rfl
  have hvec_d2 : pderivBlockVec₁ eab (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ k α =
      pderivScalar 2 (E * P) 0 := by
    rw [pderivBlockVec₁_apply, pderivScalar_def]
    refine congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun s ↦ ?_)
    rw [← show stepTime t₁ γs (Function.update (0 : Fin 3 → ℂ) 2 ((0 : Fin 3 → ℂ) 2 + s)) =
        Function.update t₁ eab (t₁ eab + s) by rw [stepTime_add_single, stepTime_zero]; rfl,
      hPsi_eq]; rfl
  have hvec_d01 : pderivBlockVec₁ ea
      (fun s₁ s₂ ↦ pderivBlockVec₁ eb (fun r₁ r₂ ↦ baker₁ G r₁ r₂ z) s₁ s₂) t₁ t₂ k α =
      pderivScalar 0 (pderivScalar 1 (E * P)) 0 := by
    rw [pderivBlockVec₁_apply, pderivScalar_def]
    refine congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun s ↦ ?_)
    rw [pderivBlockVec₁_apply, pderivScalar_def]
    refine congrArg (fun f : ℂ → ℂ ↦ deriv f 0) (funext fun u ↦ ?_)
    have h1 : stepTime t₁ γs (Function.update (0 : Fin 3 → ℂ) 0 ((0 : Fin 3 → ℂ) 0 + s)) =
        Function.update t₁ ea (t₁ ea + s) := by rw [stepTime_add_single, stepTime_zero]; rfl
    have h2 : stepTime t₁ γs (Function.update (Function.update (0 : Fin 3 → ℂ) 0 ((0 : Fin 3 →
        ℂ) 0 + s)) 1 (Function.update (0 : Fin 3 → ℂ) 0 ((0 : Fin 3 → ℂ) 0 + s) 1 + u)) =
        Function.update (Function.update t₁ ea (t₁ ea + s)) eb
          (Function.update t₁ ea (t₁ ea + s) eb + u) := by rw [stepTime_add_single, h1]; rfl
    rw [← h2, hPsi_eq]; rfl
  have hE_cd2 : ContDiffAt ℂ 2 E 0 := hE_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hL₁_vec : ((kpResS₁ G t₁ t₂ a b).mulVec (monomialEvalVec z)) k α = 0 := by
    rw [hL₁0, GradedBlockMat.zero_mulVec, GradedBlockVec.zero_apply]
  have hspec_vec : ∀ c : Fin D,
      (spectralMat D c).mulVec (monomialEvalVec z) = z c • monomialEvalVec z := fun c ↦ by
    simpa [evalSpectral_X, MvPolynomial.eval_X] using
      evalSpectral_mulVec_monomialEvalVec (MvPolynomial.X c : MvPolynomial (Fin D) ℂ) z
  have hmulVec_sub : ∀ {A B : GradedBlockMat D ℂ}, A.IsRowFinite → B.IsRowFinite →
      ((A - B).mulVec (monomialEvalVec z)) k α =
        (A.mulVec (monomialEvalVec z)) k α - (B.mulVec (monomialEvalVec z)) k α :=
    fun {A B} hA hB ↦ by
      obtain ⟨N₁, hN₁⟩ := hA k; obtain ⟨N₂, hN₂⟩ := hB k; let N := max N₁ N₂
      have hN₁' : ∀ c ≥ N, A k c = 0 := fun c hc ↦ hN₁ c (le_trans (le_max_left _ _) hc)
      have hN₂' : ∀ c ≥ N, B k c = 0 := fun c hc ↦ hN₂ c (le_trans (le_max_right _ _) hc)
      have hAB' : ∀ c ≥ N, (A - B) k c = 0 := fun c hc ↦ by
        rw [GradedBlockMat.sub_apply, hN₁' c hc, hN₂' c hc, sub_zero]
      rw [GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish (A - B) _ hAB',
        GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A _ hN₁',
        GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish B _ hN₂', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [GradedBlockMat.sub_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hrf1 := (pderiv_todaS₁_slt G eab t₁ t₂).isLowerTriangular.isRowFinite
  have hrf2 := (pderiv_todaS₁_second_slt G ea eb t₁ t₂).isLowerTriangular.isRowFinite
  have hrf_ea := (pderiv_todaS₁_slt G ea t₁ t₂).isLowerTriangular.isRowFinite
  have hrf_eb := (pderiv_todaS₁_slt G eb t₁ t₂).isLowerTriangular.isRowFinite
  have hrfU := (isBlockDiag_kpMatU G t₁ t₂ a b).isLowerTriangular.isRowFinite
  have hrfS₁ := (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite
  have hrf3 := hrf_ea.mul (isBanded_spectralMat D b).isRowFinite
  have hrf4 := hrf_eb.mul (isBanded_spectralMat D a).isRowFinite
  have hrf5 := hrfU.mul hrfS₁
  dsimp only [kpResS₁] at hL₁_vec
  rw [hmulVec_sub (isRowFinite_sub_kp (isRowFinite_sub_kp (isRowFinite_sub_kp hrf1 hrf2) hrf3) hrf4)
      hrf5, hmulVec_sub (isRowFinite_sub_kp (isRowFinite_sub_kp hrf1 hrf2) hrf3) hrf4,
    hmulVec_sub (isRowFinite_sub_kp hrf1 hrf2) hrf3, hmulVec_sub hrf1 hrf2,
    GradedBlockMat.mulVec_mulVec hrf_ea (isBanded_spectralMat D b).isRowFinite,
    GradedBlockMat.mulVec_mulVec hrf_eb (isBanded_spectralMat D a).isRowFinite,
    GradedBlockMat.mulVec_mulVec hrfU hrfS₁, hspec_vec b, hspec_vec a,
    GradedBlockMat.mulVec_smul_of_isRowFinite hrf_ea,
    GradedBlockMat.mulVec_smul_of_isRowFinite hrf_eb,
    GradedBlockVec.smul_apply, GradedBlockVec.smul_apply, smul_eq_mul, smul_eq_mul] at hL₁_vec
  have hU_baker : ((kpMatU G t₁ t₂ a b).mulVec (baker₁ G t₁ t₂ z)) k α =
      E 0 * ((kpMatU G t₁ t₂ a b).mulVec ((todaS₁ G t₁ t₂).mulVec (monomialEvalVec z))) k α := by
    rw [baker₁_eq_exp_smul_todaEval₁ G ht₁ t₂ z, GradedBlockMat.mulVec_smul_of_isRowFinite hrfU,
      GradedBlockVec.smul_apply, smul_eq_mul, todaEval₁_def, todaPoly₁_def,
      evalPolyVec_mulVec_of_isRowFinite hrfS₁, evalPolyVec_monomialPolyVec]
    dsimp only [E]; rw [stepTime_zero]
  rw [GradedBlockVec.add_apply]
  change pderivBlockVec₁ eab (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ k α = pderivBlockVec₁ ea
    (fun s₁ s₂ ↦ pderivBlockVec₁ eb (fun r₁ r₂ ↦ baker₁ G r₁ r₂ z) s₁ s₂) t₁ t₂ k α +
      ((kpMatU G t₁ t₂ a b).mulVec (baker₁ G t₁ t₂ z)) k α
  rw [hvec_d2, hvec_d01, hU_baker,
    pderivScalar_mul 2 (hE_cd2.differentiableAt (by simp)) (hP_cd.differentiableAt (by simp)),
    pderivScalar_second_mul 0 1 hE_cd2 hP_cd,
    hE_d 2 0, hE_d 0 0, hE_d 1 0, hE_d01, hP_d 2, hP_d 0, hP_d 1, hP_d01]
  change (z a * z b) * E 0 * P 0 +
      E 0 * ((pderivBlockMat₁ eab (todaS₁ G) t₁ t₂).mulVec (monomialEvalVec z)) k α =
    (z a * z b) * E 0 * P 0 +
      (z b * E 0) * ((pderivBlockMat₁ ea (todaS₁ G) t₁ t₂).mulVec (monomialEvalVec z)) k α +
      (z a * E 0) * ((pderivBlockMat₁ eb (todaS₁ G) t₁ t₂).mulVec (monomialEvalVec z)) k α +
      E 0 * ((pderivBlockMat₁ ea (fun s₁ s₂ ↦ pderivBlockMat₁ eb (todaS₁ G) s₁ s₂) t₁ t₂).mulVec
        (monomialEvalVec z)) k α +
      E 0 * ((kpMatU G t₁ t₂ a b).mulVec ((todaS₁ G t₁ t₂).mulVec (monomialEvalVec z))) k α
  linear_combination E 0 * hL₁_vec

end Papers.arxiv_1511_09129

