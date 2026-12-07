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

public import Papers.arxiv_1511_09129.LinearSpectral
public import Papers.arxiv_1511_09129.TodaWave
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linear Spectral Transformations for the Multispectral 2D Toda Hierarchy

This module formalizes linear spectral, Geronimus, and Christoffel matrix transformations,
flow preservation under Toda evolutions, time-dependent banded resolvents, polynomial and Baker
connection formulas, the Geronimus pairing matrix `R(t)`, poised multi-index/node configurations,
all five quasideterminantal Christoffel–Geronimus–Uvarov formulas for the multispectral 2D Toda
hierarchy, transformed second Baker representations, transposed spectral duality, and general
two-sided polynomial flow invariance from Subsection 4.5 of Gerardo Ariznabarreta and Manuel
Mañas, *Linear spectral transformations for multivariate orthogonal polynomials and multispectral
Toda hierarchies* (`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `IsTodaChristoffel`, `IsTodaGeronimus.toLinearSpectral`, `evalSpectral_mul_todaGram`,
  `todaGram_mul_evalSpectral_transpose`, `todaLinearSpectral_todaGram`, `todaGeronimus_todaGram`,
  `todaChristoffel_todaGram`, `todaGram_twoSided_evalSpectral`,
  `twoSided_evalSpectral_of_multiHankel`, `isTodaGeronimus_iff_gramMatVec`,
  `isTodaGeronimus_add_mul_momentMat`, `isTodaGeronimus_add_momentMat`: Toda Christoffel matrix
  transformations, Geronimus–Christoffel composition, Toda flow invariance, two-sided polynomial
  invariance, and row-finite kernel perturbations.
* `todaOmega₁`, `todaOmega₂`, `todaH_mul_todaOmega₂`, `isBanded_todaOmega`,
  `todaOmega₁_top_superdiag`, `todaOmega₂_top_subdiag`, `todaOmega₁_top_subdiag`: time-dependent
  Toda resolvents, quasi-tau intertwining, `(m₁, m₂)`-bandedness, and extreme superdiagonal and
  subdiagonal blocks.
* `todaOmega₁_mulVec_todaPoly₁`, `transpose_todaOmega₂_mulVec_todaPoly₂`,
  `todaOmega₁_mulVec_baker₁`: polynomial and Baker connection formulas.
* `todaGeronimusR`, `todaGeronimusR_eq_gramMatVec`, `todaGeronimusR_add_mul_momentMat`,
  `todaGeronimusR_add_momentMat`, `todaGeronimusR_add_momentMat_zero`,
  `todaOmega₁_mul_todaGeronimusR`: time-dependent matrix `R(t)`, bilinear additive decompositions,
  and the upper-triangular Gauss–Borel relation `ω₁(t) R(t) = S̃₂_hat(t)`.
* `todaCGUFullSub`, `todaCGUFullRow`, `todaCGURedSub`, `todaCGURedRow`, `IsTodaPoisedFull`,
  `IsTodaPoisedReduced`, `halfBandRowBlock_todaOmega₁_cgu_full`,
  `halfBandRowBlock_todaOmega₁_cgu_reduced`, `toda_cgu_baker₁_full`, `toda_cgu_todaH_full`,
  `toda_cgu_baker₁_reduced`, `toda_cgu_todaH_reduced`, `toda_cgu_todaH_mul_evalSpectral_reduced`,
  `baker₂_hat_eq_todaOmega₁_mul_todaGeronimusR`, `toda_cgu_baker₂_full`,
  `toda_cgu_baker₂_reduced`, `todaGeronimusR_mul_vacuumWave_tsumVec_add_momentMat`,
  `evalSpectral_mul_eq_iff_isTodaLinearSpectral_transpose`, `todaGaussBorel_transpose`: Toda CGU
  poised sets, resolvent band equations, all five quasideterminantal Toda CGU formulas,
  transformed `Ψ̂₂(t, z)` representations, and transpose Gauss–Borel duality.

## Source correspondence

* `main.tex`, Subsection 4.5 (lines 2355–2612):
  Definition 4.7 (`\label{eq:GhatG}`, `\label{eq:GhatG1}`, `\label{eq:GhatG2}`, lines 2358–2372),
  Proposition 4.11 (`\label{pro:transformation_t}`, lines 2373–2390),
  Geronimus kernel perturbations (`\label{eq:R_toda}`, lines 2392–2405),
  Definition 4.8 (`\label{def:resolvents_linear_t}`, lines 2406–2411),
  Proposition 4.12 (`\label{eq:M-omega2_t}`, lines 2412–2431),
  Proposition 4.13 (connection formulas, lines 2432–2438),
  Definition 4.9 (`\label{eq:def_R}`, lines 2439–2444),
  Proposition 4.14 (`\label{eq:R_explicit}`, lines 2445–2454),
  Proposition 4.15 (`\label{eq:important_relation}`, lines 2456–2472),
  resolvent band equations (lines 2473–2501),
  Theorem 4.2 (`\label{the:linear_spectral_toda}`, lines 2504–2559),
  transformed second Baker function (`\label{eq:hat_Psi_2}`, lines 2560–2579),
  transposed spectral duality (lines 2581–2599), and
  general two-sided polynomial flow invariance (lines 2600–2610).

## Formalization Notes

* Theorem 4.2 (`main.tex`, lines 2512, 2522, 2552, 2556): repairs printed bottom-left
  `R_{[k+m₁],[k-1]}(t)` to `R_{[k+m₁],[0]}(t)`, duplicate second row `R_{[k-m₂]}` to
  `R_{[k-m₂+1]}`, and explicitly guards the zero bottom-right block with `1 ≤ m₁ + m₂`.
* Transpose duality (`main.tex`, lines 2593–2598): `(G(t₁, t₂))ᵀ = Gᵀ(-t₂, -t₁)` swaps and
  negates the time flows (`todaGram_transpose`, `todaGaussBorel_transpose`). -/

public section

namespace Papers.arxiv_1511_09129

open MvPolynomial
open GradedBlockMat (IsBanded IsRowFinite IsColFinite isLowerUnitriangular_unitriInv
  isUpperTriangular_transpose_iff isColFinite_transpose_iff isRowFinite_transpose_iff
  unitriInv_mul unitriInv_diag mul_of_isBlockDiag_left mul_of_isBlockDiag_right
  mul_apply_eq_sum_of_row_vanish mul_apply_of_isLowerTriangular_left
  mulVec_apply_eq_sum_of_row_vanish mulVec_apply_of_isLowerTriangular mulVec_mulVec
  mulVec_smul_of_isRowFinite add_mul_of_isRowFinite mul_add_of_isRowFinite add_mul_of_isColFinite)
open scoped Matrix Topology

variable {D : ℕ}

/-! ### Internal matrix-series, spectral-shift, and banded-block helpers -/

private theorem matrix_tsum_apply {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

private theorem matrix_mul_tsum_of_summable {I J K : Type*} [Fintype J]
    (A : Matrix I J ℂ) (f : ℕ → Matrix J K ℂ) (hf : ∀ j k, Summable fun m : ℕ ↦ f m j k) :
    A * ∑' m : ℕ, f m = ∑' m : ℕ, A * f m :=
  Matrix.ext fun i k ↦ by
    have hts (j) : (∑' m : ℕ, f m) j k = ∑' m : ℕ, f m j k :=
      matrix_tsum_apply (Pi.summable.mpr fun j' ↦ Pi.summable.mpr fun k' ↦ hf j' k') j k
    have hts2 : (∑' m : ℕ, A * f m) i k = ∑' m : ℕ, (A * f m) i k :=
      matrix_tsum_apply (Pi.summable.mpr fun i' ↦ Pi.summable.mpr fun k' ↦ by
        simp_rw [Matrix.mul_apply]; exact summable_sum fun j _ ↦ (hf j k').mul_left _) i k
    rw [Matrix.mul_apply, hts2]; simp_rw [hts, ← tsum_mul_left, Matrix.mul_apply]
    exact (Summable.tsum_finsetSum fun j _ ↦ (hf j k).mul_left _).symm

private theorem mul_assoc_of_isRowFinite_summable {A B C : GradedBlockMat D ℂ} (hA : A.IsRowFinite)
    (hBC : ∀ r l α β, Summable fun m : ℕ ↦ (B r m * C m l) α β) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  GradedBlockMat.ext fun k l ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [GradedBlockMat.mul_def, mul_apply_eq_sum_of_row_vanish A (B.mul C) hN]
    simp_rw [mul_apply_eq_sum_of_row_vanish A B hN, Matrix.sum_mul]
    have hsum : ∀ r ∈ Finset.range N, Summable fun m : ℕ ↦ A k r * B r m * C m l := fun r _ ↦
      Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ by
        simp_rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact summable_sum fun γ _ ↦ (hBC r l γ β).mul_left (A k r α γ)
    rw [Summable.tsum_finsetSum hsum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [GradedBlockMat.mul_def, matrix_mul_tsum_of_summable (A k r) _ (hBC r l)]
    exact tsum_congr fun _ ↦ Matrix.mul_assoc _ _ _

private theorem spectralPow_mul_apply_block (γ : Fin D →₀ ℕ) (M : GradedBlockMat D ℂ) (r l : ℕ) :
    (spectralPow D γ).mul M r l = spectralPow D γ r (r + γ.degree) * M (r + γ.degree) l :=
  tsum_eq_single (r + γ.degree) fun _ hm ↦ by rw [spectralPow_eq_zero_of_ne hm, Matrix.zero_mul]

private theorem mul_spectralPow_mul (W M : GradedBlockMat D ℂ) (γ : Fin D →₀ ℕ) :
    (W.mul (spectralPow D γ)).mul M = W.mul ((spectralPow D γ).mul M) :=
  GradedBlockMat.ext fun k l ↦ by
    let p := γ.degree
    have hlow : ∀ n ∉ Set.range (fun r : ℕ ↦ r + p),
        (W.mul (spectralPow D γ)) k n * M n l = 0 := fun n hnot ↦ by
      have hn : n < p := by
        by_contra hge; exact hnot ⟨n - p, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
      have h0 : (W.mul (spectralPow D γ)) k n = 0 := by
        rw [GradedBlockMat.mul_def, show (fun m ↦ W k m * spectralPow D γ m n) = fun _ ↦ 0 from
          funext fun m ↦ by rw [spectralPow_eq_zero_of_ne (by omega), Matrix.mul_zero]]
        exact tsum_zero
      rw [h0, Matrix.zero_mul]
    have hshift (r : ℕ) : (W.mul (spectralPow D γ)) k (r + p) =
        W k r * spectralPow D γ r (r + p) :=
      tsum_eq_single r fun m hm ↦ by rw [spectralPow_eq_zero_of_ne (by omega), Matrix.mul_zero]
    rw [GradedBlockMat.mul_def, GradedBlockMat.mul_def,
      ← (add_left_injective p).tsum_eq (Function.support_subset_iff'.mpr hlow)]
    exact tsum_congr fun r ↦ by
      rw [hshift r, spectralPow_mul_apply_block γ M r l, Matrix.mul_assoc]

private theorem isExpBoundedMat_spectralPow_mul {M : GradedBlockMat D ℂ} (hM : IsExpBoundedMat M)
    (γ : Fin D →₀ ℕ) : IsExpBoundedMat ((spectralPow D γ).mul M) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hM
  have hR0 : 0 ≤ R := by linarith
  refine ⟨C * R ^ γ.degree, R, by positivity, hR, fun k l α β ↦ ?_⟩
  rw [spectralPow_mul_apply_block, Matrix.mul_apply]
  let δ : GradeIdx D (k + γ.degree) :=
    ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
  rw [Fintype.sum_eq_single δ fun η hη ↦ by
    have hne : α.val + γ ≠ η.val := fun h ↦ hη (GradeIdx.ext h.symm)
    simp [spectralPow_apply, hne]]
  have heq : spectralPow D γ k (k + γ.degree) α δ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [heq, one_mul]; exact (hb (k + γ.degree) l δ β).trans_eq (by rw [pow_add, pow_add]; ring)

private theorem isExpBoundedMat_evalSpectral_mul {M : GradedBlockMat D ℂ} (hM : IsExpBoundedMat M)
    (Q : MvPolynomial (Fin D) ℂ) : IsExpBoundedMat ((evalSpectral Q).mul M) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial γ c =>
    obtain ⟨C, R, hC, hR, hb⟩ := isExpBoundedMat_spectralPow_mul hM γ
    refine ⟨‖c‖ * C, R, by positivity, hR, fun k l α β ↦ ?_⟩
    rw [evalSpectral_monomial, GradedBlockMat.smul_mul, GradedBlockMat.smul_apply,
      Matrix.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb k l α β) (norm_nonneg c)
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨C₁, R₁, hC₁, hR₁, hb₁⟩ := ih₁; obtain ⟨C₂, R₂, hC₂, hR₂, hb₂⟩ := ih₂
    refine ⟨C₁ + C₂, max R₁ R₂, by positivity, le_trans hR₁ (le_max_left R₁ R₂), fun k l α β ↦ ?_⟩
    rw [evalSpectral_add, add_mul_of_isRowFinite (isRowFinite_evalSpectral P₁)
      (isRowFinite_evalSpectral P₂), GradedBlockMat.add_apply, Matrix.add_apply]
    refine (norm_add_le _ _).trans ?_; rw [add_mul]
    exact add_le_add
      ((hb₁ k l α β).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (le_max_left R₁ R₂) _) hC₁))
      ((hb₂ k l α β).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (le_max_right R₁ R₂) _) hC₂))

private theorem isExpBoundedMat_mul_evalSpectral_transpose {M : GradedBlockMat D ℂ}
    (hM : IsExpBoundedMat M) (Q : MvPolynomial (Fin D) ℂ) :
    IsExpBoundedMat (M.mul (evalSpectral Q).transpose) := by
  have heq : M.mul (evalSpectral Q).transpose = ((evalSpectral Q).mul M.transpose).transpose := by
    rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  rw [heq]; exact (isExpBoundedMat_evalSpectral_mul hM.transpose Q).transpose

private theorem vacuumWave_mul_add {A B : GradedBlockMat D ℂ} (hA : IsExpBoundedMat A)
    (hB : IsExpBoundedMat B) {t : TimeSeq D} (ht : IsEntireTime t) :
    (vacuumWave t).mul (A + B) = (vacuumWave t).mul A + (vacuumWave t).mul B :=
  GradedBlockMat.ext fun k l ↦ by
    obtain ⟨CA, RA, hCA, hRA, hbA⟩ := hA; obtain ⟨CB, RB, hCB, hRB, hbB⟩ := hB
    have hSA := (norm_vacuumWave_mul_le hCA hRA hbA (fun _ ↦ le_rfl) (ht RA (by linarith)) k l).1
    have hSB := (norm_vacuumWave_mul_le hCB hRB hbB (fun _ ↦ le_rfl) (ht RB (by linarith)) k l).1
    rw [GradedBlockMat.add_apply, GradedBlockMat.mul_def, GradedBlockMat.mul_def,
      GradedBlockMat.mul_def, ← hSA.tsum_add hSB]
    exact tsum_congr fun _ ↦ Matrix.mul_add _ _ _

private theorem evalSpectral_mul_vacuumWave_mul {M : GradedBlockMat D ℂ} (hM : IsExpBoundedMat M)
    {t : TimeSeq D} (ht : IsEntireTime t) (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).mul ((vacuumWave t).mul M) = (vacuumWave t).mul ((evalSpectral Q).mul M) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial γ c =>
    obtain ⟨C, R, hC, hR, hb⟩ := id hM
    have hsum : ∀ r l α β, Summable fun m : ℕ ↦ (vacuumWave t r m * M m l) α β := fun r l α β ↦
      Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
        (ht R (by linarith)) r l).1 α) β
    rw [evalSpectral_monomial, GradedBlockMat.smul_mul, GradedBlockMat.smul_mul,
      ← mul_assoc_of_isRowFinite_summable (isBanded_spectralPow D γ).isRowFinite hsum,
      ← vacuumWave_comm_spectralPow, mul_spectralPow_mul, GradedBlockMat.mul_smul]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [evalSpectral_add, add_mul_of_isRowFinite (isRowFinite_evalSpectral P₁)
      (isRowFinite_evalSpectral P₂), ih₁, ih₂,
      ← vacuumWave_mul_add (isExpBoundedMat_evalSpectral_mul hM P₁)
        (isExpBoundedMat_evalSpectral_mul hM P₂) ht,
      ← add_mul_of_isRowFinite (isRowFinite_evalSpectral P₁) (isRowFinite_evalSpectral P₂)]

/-! ### Subsection 4.5.1: Toda Christoffel transformations and flow invariance -/

/-- Toda Christoffel matrix relation `Ĝ = Q₁(Λ) Ǧ` transforming `Ǧ` into `Ĝ` by left spectral
multiplication. -/
def IsTodaChristoffel (Q₁ : MvPolynomial (Fin D) ℂ) (GCheck GHat : GradedBlockMat D ℂ) : Prop :=
  GHat = (evalSpectral Q₁).mul GCheck

theorem isTodaChristoffel_def (Q₁ : MvPolynomial (Fin D) ℂ) (GCheck GHat : GradedBlockMat D ℂ) :
    IsTodaChristoffel Q₁ GCheck GHat = (GHat = (evalSpectral Q₁).mul GCheck) := by rfl

@[simp, grind =] theorem isTodaChristoffel_iff (Q₁ : MvPolynomial (Fin D) ℂ)
    (GCheck GHat : GradedBlockMat D ℂ) :
    IsTodaChristoffel Q₁ GCheck GHat ↔ GHat = (evalSpectral Q₁).mul GCheck := Iff.rfl

/-- Composition of a Toda Geronimus transformation `Ǧ Q₂(Λ)ᵀ = G` with a Toda Christoffel
transformation `Ĝ = Q₁(Λ) Ǧ` yields the Toda linear spectral relation `Ĝ Q₂(Λ)ᵀ = Q₁(Λ) G`. -/
theorem IsTodaGeronimus.toLinearSpectral {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GCheck GHat : GradedBlockMat D ℂ}
    (hG : IsTodaGeronimus Q₂ G GCheck) (hC : IsTodaChristoffel Q₁ GCheck GHat) :
    IsTodaLinearSpectral Q₁ Q₂ G GHat := by
  rw [isTodaLinearSpectral_iff, (isTodaChristoffel_iff _ _ _).mp hC,
    GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨isRowFinite_evalSpectral Q₁,
      isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂)⟩)),
    (isTodaGeronimus_iff _ _ _).mp hG]

/-- Linearity of `todaGram` in the initial Gram matrix for exponentially bounded summands and
entire time sequences. -/
theorem todaGram_add_mat {G₁ G₂ : GradedBlockMat D ℂ} (hG₁ : IsExpBoundedMat G₁)
    (hG₂ : IsExpBoundedMat G₂) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁)
    (ht₂ : IsEntireTime t₂) :
    todaGram (G₁ + G₂) t₁ t₂ = todaGram G₁ t₁ t₂ + todaGram G₂ t₁ t₂ := by
  obtain ⟨C₁, R₁, hC₁, hR₁, hb₁⟩ := hG₁; obtain ⟨C₂, R₂, hC₂, hR₂, hb₂⟩ := hG₂
  obtain ⟨C₁', hC₁', hb₁'⟩ := vacuumWave_mul_expBounded hC₁ hR₁ hb₁ ht₁
  obtain ⟨C₂', hC₂', hb₂'⟩ := vacuumWave_mul_expBounded hC₂ hR₂ hb₂ ht₁
  have htr : (todaGram (G₁ + G₂) t₁ t₂).transpose =
      (todaGram G₁ t₁ t₂ + todaGram G₂ t₁ t₂).transpose := by
    rw [todaGram_def, vacuumWave_mul_add ⟨C₁, R₁, hC₁, hR₁, hb₁⟩ ⟨C₂, R₂, hC₂, hR₂, hb₂⟩ ht₁,
      GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose,
      GradedBlockMat.transpose_add,
      vacuumWave_mul_add (IsExpBoundedMat.transpose ⟨C₁', R₁, hC₁', hR₁, hb₁'⟩)
        (IsExpBoundedMat.transpose ⟨C₂', R₂, hC₂', hR₂, hb₂'⟩) ht₂.neg]
    simp only [todaGram_def, GradedBlockMat.transpose_add, GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose]
  rw [← GradedBlockMat.transpose_transpose (todaGram (G₁ + G₂) t₁ t₂), htr,
    GradedBlockMat.transpose_transpose]

/-- Left multiplication by `Q(Λ)` commutes with Toda Gram time evolution. -/
theorem evalSpectral_mul_todaGram {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).mul (todaGram G t₁ t₂) = todaGram ((evalSpectral Q).mul G) t₁ t₂ := by
  obtain ⟨C, R, hC, hR, hb⟩ := id hG
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht₁
  obtain ⟨CA, RA, hCA, hRA, hbA⟩ := IsExpBoundedMat.transpose ⟨C₁, R, hC₁, hR, hb₁⟩
  have hsum : ∀ r l α β,
      Summable fun m : ℕ ↦ (((vacuumWave t₁).mul G) r m * (vacuumWave (-t₂)).transpose m l) α β :=
    fun r l α β ↦ (Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hCA hRA hbA
      (fun _ ↦ le_rfl) (ht₂.neg RA (by linarith)) l r).1 β) α).congr fun m ↦ by
        simpa [GradedBlockMat.transpose_apply] using (congrFun (congrFun (Matrix.transpose_mul
          (((vacuumWave t₁).mul G) r m) ((vacuumWave (-t₂)).transpose m l)) β) α).symm
  rw [todaGram_def, ← mul_assoc_of_isRowFinite_summable (isRowFinite_evalSpectral Q) hsum,
    evalSpectral_mul_vacuumWave_mul hG ht₁ Q, ← todaGram_def]

/-- Right multiplication by `Q(Λ)ᵀ` commutes with Toda Gram time evolution. -/
theorem todaGram_mul_evalSpectral_transpose {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (Q : MvPolynomial (Fin D) ℂ) :
    (todaGram G t₁ t₂).mul (evalSpectral Q).transpose =
      todaGram (G.mul (evalSpectral Q).transpose) t₁ t₂ := by
  have htr : ((todaGram G t₁ t₂).mul (evalSpectral Q).transpose).transpose =
      (todaGram (G.mul (evalSpectral Q).transpose) t₁ t₂).transpose := by
    rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose,
      todaGram_transpose hG ht₁ ht₂, evalSpectral_mul_todaGram hG.transpose ht₂.neg ht₁.neg Q,
      todaGram_transpose (isExpBoundedMat_mul_evalSpectral_transpose hG Q) ht₁ ht₂,
      GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  rw [← GradedBlockMat.transpose_transpose ((todaGram G t₁ t₂).mul (evalSpectral Q).transpose),
    htr, GradedBlockMat.transpose_transpose]

/-- Preservation of `IsTodaLinearSpectral` under Toda time evolution. -/
theorem todaLinearSpectral_todaGram {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (h : IsTodaLinearSpectral Q₁ Q₂ G GHat) :
    IsTodaLinearSpectral Q₁ Q₂ (todaGram G t₁ t₂) (todaGram GHat t₁ t₂) := by
  rw [isTodaLinearSpectral_iff, todaGram_mul_evalSpectral_transpose hGHat ht₁ ht₂ Q₂,
    (isTodaLinearSpectral_iff _ _ _ _).mp h, evalSpectral_mul_todaGram hG ht₁ ht₂ Q₁]

/-- Preservation of `IsTodaGeronimus` under Toda time evolution. -/
theorem todaGeronimus_todaGram {Q₂ : MvPolynomial (Fin D) ℂ} {G GCheck : GradedBlockMat D ℂ}
    (hGCheck : IsExpBoundedMat GCheck) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁)
    (ht₂ : IsEntireTime t₂) (h : IsTodaGeronimus Q₂ G GCheck) :
    IsTodaGeronimus Q₂ (todaGram G t₁ t₂) (todaGram GCheck t₁ t₂) := by
  rw [isTodaGeronimus_iff, todaGram_mul_evalSpectral_transpose hGCheck ht₁ ht₂ Q₂,
    (isTodaGeronimus_iff _ _ _).mp h]

/-- Preservation of `IsTodaChristoffel` under Toda time evolution. -/
theorem todaChristoffel_todaGram {Q₁ : MvPolynomial (Fin D) ℂ} {GCheck GHat : GradedBlockMat D ℂ}
    (hGCheck : IsExpBoundedMat GCheck) {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁)
    (ht₂ : IsEntireTime t₂) (h : IsTodaChristoffel Q₁ GCheck GHat) :
    IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂) := by
  rw [isTodaChristoffel_iff, (isTodaChristoffel_iff _ _ _).mp h,
    evalSpectral_mul_todaGram hGCheck ht₁ ht₂ Q₁]

/-- Preservation of the general two-sided polynomial spectral relation
`Q₂^L(Λ) Ĝ Q₂^R(Λ)ᵀ = Q₁^R(Λ) G Q₁^L(Λ)ᵀ` under Toda time evolution. -/
theorem todaGram_twoSided_evalSpectral {Q₁L Q₁R Q₂L Q₂R : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (h : (evalSpectral Q₂L).mul (GHat.mul (evalSpectral Q₂R).transpose) =
      (evalSpectral Q₁R).mul (G.mul (evalSpectral Q₁L).transpose)) :
    (evalSpectral Q₂L).mul ((todaGram GHat t₁ t₂).mul (evalSpectral Q₂R).transpose) =
      (evalSpectral Q₁R).mul ((todaGram G t₁ t₂).mul (evalSpectral Q₁L).transpose) := by
  rw [todaGram_mul_evalSpectral_transpose hGHat ht₁ ht₂ Q₂R,
    evalSpectral_mul_todaGram (isExpBoundedMat_mul_evalSpectral_transpose hGHat Q₂R) ht₁ ht₂ Q₂L,
    h, ← evalSpectral_mul_todaGram (isExpBoundedMat_mul_evalSpectral_transpose hG Q₁L) ht₁ ht₂ Q₁R,
    ← todaGram_mul_evalSpectral_transpose hG ht₁ ht₂ Q₁L]

private theorem mul_add_of_isColFinite (A : GradedBlockMat D ℂ) {B C : GradedBlockMat D ℂ}
    (hB : B.IsColFinite) (hC : C.IsColFinite) : A.mul (B + C) = A.mul B + A.mul C := by
  rw [← GradedBlockMat.transpose_transpose (A.mul (B + C)), GradedBlockMat.transpose_mul,
    GradedBlockMat.transpose_add, add_mul_of_isRowFinite (isRowFinite_transpose_iff.mpr hB)
      (isRowFinite_transpose_iff.mpr hC), GradedBlockMat.transpose_add,
    ← GradedBlockMat.transpose_mul, ← GradedBlockMat.transpose_mul,
    GradedBlockMat.transpose_transpose, GradedBlockMat.transpose_transpose]

private theorem evalSpectral_mul_of_multiHankel {G : GradedBlockMat D ℂ}
    (hH : ∀ a : Fin D, (spectralMat D a).mul G = G.mul (spectralMat D a).transpose)
    (Q : MvPolynomial (Fin D) ℂ) : (evalSpectral Q).mul G = G.mul (evalSpectral Q).transpose := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [evalSpectral_add, add_mul_of_isRowFinite (isRowFinite_evalSpectral P₁)
      (isRowFinite_evalSpectral P₂), ih₁, ih₂, GradedBlockMat.transpose_add,
      mul_add_of_isColFinite G (isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral P₁))
        (isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral P₂))]
  | mul_X P a ih =>
    have hP_rf := isRowFinite_evalSpectral P
    have ha_rf := (isBanded_spectralMat D a).isRowFinite
    have hPT_cf := isColFinite_transpose_iff.mpr hP_rf
    have haT_cf := isColFinite_transpose_iff.mpr ha_rf
    rw [evalSpectral_mul, evalSpectral_X, GradedBlockMat.mul_assoc (Or.inl ⟨hP_rf, ha_rf⟩), hH a,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hP_rf, haT_cf⟩)), ih,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hPT_cf, haT_cf⟩)), ← GradedBlockMat.transpose_mul,
      ← evalSpectral_X, evalSpectral_comm]

/-- Under the multi-Hankel constraints `Λ_a G = G Λ_aᵀ` and `Λ_a Ĝ = Ĝ Λ_aᵀ`, the two-sided
polynomial spectral relation reduces to `IsTodaLinearSpectral (Q₁R * Q₁L) (Q₂L * Q₂R) G GHat`. -/
theorem twoSided_evalSpectral_of_multiHankel {Q₁L Q₁R Q₂L Q₂R : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ}
    (hG : ∀ a : Fin D, (spectralMat D a).mul G = G.mul (spectralMat D a).transpose)
    (hGHat : ∀ a : Fin D, (spectralMat D a).mul GHat = GHat.mul (spectralMat D a).transpose) :
    ((evalSpectral Q₂L).mul (GHat.mul (evalSpectral Q₂R).transpose) =
        (evalSpectral Q₁R).mul (G.mul (evalSpectral Q₁L).transpose)) ↔
      IsTodaLinearSpectral (Q₁R * Q₁L) (Q₂L * Q₂R) G GHat := by
  have hL : (evalSpectral Q₂L).mul (GHat.mul (evalSpectral Q₂R).transpose) =
      GHat.mul (evalSpectral (Q₂L * Q₂R)).transpose := by
    rw [← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨isRowFinite_evalSpectral Q₂L,
      isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂R)⟩)),
      evalSpectral_mul_of_multiHankel hGHat Q₂L,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl
        ⟨isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂L),
         isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂R)⟩)),
      ← GradedBlockMat.transpose_mul, ← evalSpectral_mul, mul_comm Q₂R Q₂L]
  have hR : (evalSpectral Q₁R).mul (G.mul (evalSpectral Q₁L).transpose) =
      (evalSpectral (Q₁R * Q₁L)).mul G := by
    rw [← evalSpectral_mul_of_multiHankel hG Q₁L, ← GradedBlockMat.mul_assoc
      (Or.inl ⟨isRowFinite_evalSpectral Q₁R, isRowFinite_evalSpectral Q₁L⟩), ← evalSpectral_mul]
  rw [hL, hR, isTodaLinearSpectral_iff]

/-- Bilinear-form reformulation `⟨χ(x), χ(x)ᵀ Q₂(x)⟩_Ǧ = ⟨χ(x), χ(x)ᵀ⟩_G` of `IsTodaGeronimus`. -/
theorem isTodaGeronimus_iff_gramMatVec (Q₂ : MvPolynomial (Fin D) ℂ)
    (G GCheck : GradedBlockMat D ℂ) :
    IsTodaGeronimus Q₂ G GCheck ↔
      gramMatVec GCheck (monomialPolyVec D) (polyVecMul Q₂ (monomialPolyVec D)) =
        gramMatVec G (monomialPolyVec D) (monomialPolyVec D) := by
  rw [isTodaGeronimus_iff, mul_evalSpectral_transpose_eq_gramMatVec, gramMatVec_monomialPolyVec]

/-- Row-finite kernel perturbation of a Toda Geronimus matrix: if `Ǧ₀ Q₂(Λ)ᵀ = G`, `Q₂ v = 0`,
and `A` is row-finite, then `⟨v, A χ(x) χ(x)ᵀ⟩ = A momentMat v` and `Ǧ₀ + A momentMat v` also
satisfies `IsTodaGeronimus Q₂ G`. -/
theorem isTodaGeronimus_add_mul_momentMat {Q₂ : MvPolynomial (Fin D) ℂ}
    {G G₀ A : GradedBlockMat D ℂ} {v : MomentFunctional D}
    (hG₀ : IsTodaGeronimus Q₂ G G₀) (hv : polyMulFunctional Q₂ v = 0) (hA : A.IsRowFinite) :
    pairPolyVec v (A.mulVec (monomialPolyVec D)) (monomialPolyVec D) = A.mul (momentMat v) ∧
      IsTodaGeronimus Q₂ G (G₀ + A.mul (momentMat v)) := by
  have hQ₂c := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂)
  have hm0 : momentMat (0 : MomentFunctional D) = 0 :=
    GradedBlockMat.ext_entry fun _ _ _ _ ↦ by simp
  refine ⟨by rw [pairPolyVec_mulVec_left v hA, momentMat_def], ?_⟩
  rw [isTodaGeronimus_iff, add_mul_of_isColFinite _ _ hQ₂c, (isTodaGeronimus_iff _ _ _).mp hG₀,
    GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hA, hQ₂c⟩)),
    ← (momentMat_polyMulFunctional Q₂ v).2, hv, hm0, GradedBlockMat.mul_zero, add_zero]

/-- Kernel perturbation `Ǧ = G₀ + momentMat v` of a Toda Geronimus solution when `Q₂ v = 0`. -/
theorem isTodaGeronimus_add_momentMat {Q₂ : MvPolynomial (Fin D) ℂ} {G G₀ : GradedBlockMat D ℂ}
    {v : MomentFunctional D} (hG₀ : IsTodaGeronimus Q₂ G G₀) (hv : polyMulFunctional Q₂ v = 0) :
    IsTodaGeronimus Q₂ G (G₀ + momentMat v) := by
  simpa using (isTodaGeronimus_add_mul_momentMat (A := 1) hG₀ hv
    GradedBlockMat.isLowerUnitriangular_one.1.isRowFinite).2

/-! ### Subsection 4.5.2: Time-dependent Toda resolvents and connection formulas -/

/-- First time-dependent Toda resolvent `ω₁(t) := Ŝ₁(t) Q₁(Λ) (S₁(t))⁻¹`. -/
noncomputable def todaOmega₁ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₁ : MvPolynomial (Fin D) ℂ) : GradedBlockMat D ℂ :=
  ((todaS₁ GHat t₁ t₂).mul (evalSpectral Q₁)).mul (todaS₁ G t₁ t₂).unitriInv

theorem todaOmega₁_def (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₁ : MvPolynomial (Fin D) ℂ) : todaOmega₁ G GHat t₁ t₂ Q₁ =
      ((todaS₁ GHat t₁ t₂).mul (evalSpectral Q₁)).mul (todaS₁ G t₁ t₂).unitriInv := by rfl

/-- Second time-dependent Toda resolvent `ω₂(t) := (S₂(t) Q₂(Λ) (Ŝ₂(t))⁻¹)ᵀ`. -/
noncomputable def todaOmega₂ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₂ : MvPolynomial (Fin D) ℂ) : GradedBlockMat D ℂ :=
  (((todaS₂ G t₁ t₂).mul (evalSpectral Q₂)).mul (todaS₂ GHat t₁ t₂).unitriInv).transpose

theorem todaOmega₂_def (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₂ : MvPolynomial (Fin D) ℂ) : todaOmega₂ G GHat t₁ t₂ Q₂ =
      (((todaS₂ G t₁ t₂).mul (evalSpectral Q₂)).mul (todaS₂ GHat t₁ t₂).unitriInv).transpose := by
  rfl

@[simp] theorem transpose_todaOmega₂ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₂ : MvPolynomial (Fin D) ℂ) : (todaOmega₂ G GHat t₁ t₂ Q₂).transpose =
      ((todaS₂ G t₁ t₂).mul (evalSpectral Q₂)).mul (todaS₂ GHat t₁ t₂).unitriInv :=
  GradedBlockMat.transpose_transpose _

/-- `todaOmega₁` is block row-finite. -/
theorem isRowFinite_todaOmega₁ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₁ : MvPolynomial (Fin D) ℂ) : (todaOmega₁ G GHat t₁ t₂ Q₁).IsRowFinite :=
  (((isLowerUnitriangular_todaS₁ GHat t₁ t₂).1.isRowFinite).mul (isRowFinite_evalSpectral Q₁)).mul
    (isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)).1.isRowFinite

/-- `todaOmega₂` is block column-finite. -/
theorem isColFinite_todaOmega₂ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₂ : MvPolynomial (Fin D) ℂ) : (todaOmega₂ G GHat t₁ t₂ Q₂).IsColFinite := by
  rw [← isRowFinite_transpose_iff, transpose_todaOmega₂]
  exact (((isLowerUnitriangular_todaS₂ G t₁ t₂).1.isRowFinite).mul
    (isRowFinite_evalSpectral Q₂)).mul
    (isLowerUnitriangular_unitriInv (todaS₂ GHat t₁ t₂)).1.isRowFinite

private theorem unitri_mul_evalSpectral_mul_unitriInv_vanish_and_top {S₁ S₂ : GradedBlockMat D ℂ}
    (hS₁ : S₁.IsLowerUnitriangular) {Q : MvPolynomial (Fin D) ℂ} {m : ℕ}
    (hdeg : Q.totalDegree ≤ m) :
    (∀ k l : ℕ, k + m < l → ((S₁.mul (evalSpectral Q)).mul S₂.unitriInv) k l = 0) ∧
      ∀ k : ℕ, ((S₁.mul (evalSpectral Q)).mul S₂.unitriInv) k (k + m) =
        evalSpectral Q k (k + m) := by
  have hSQ_gt (r p : ℕ) (hrp : r + m < p) : (S₁.mul (evalSpectral Q)) r p = 0 := by
    rw [mul_apply_of_isLowerTriangular_left hS₁.1]
    exact Finset.sum_eq_zero fun s hs ↦ by
      rw [Finset.mem_range] at hs
      rw [(isBanded_evalSpectral hdeg).1 s p (by omega), Matrix.mul_zero]
  have hSQ_top (k : ℕ) : (S₁.mul (evalSpectral Q)) k (k + m) = evalSpectral Q k (k + m) := by
    rw [mul_apply_of_isLowerTriangular_left hS₁.1, Finset.sum_range_succ,
      Finset.sum_eq_zero fun s hs ↦ by
        rw [Finset.mem_range] at hs
        rw [(isBanded_evalSpectral hdeg).1 s (k + m) (by omega), Matrix.mul_zero],
      zero_add, hS₁.2 k, Matrix.one_mul]
  refine ⟨fun k l hkl ↦ ?_, fun k ↦ ?_⟩
  · rw [mul_apply_eq_sum_of_row_vanish _ _ (N := k + m + 1) (fun p hp ↦ hSQ_gt k p (by omega))]
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.mem_range] at hp
      rw [(isLowerUnitriangular_unitriInv S₂).1 p l (by omega), Matrix.mul_zero]
  · rw [mul_apply_eq_sum_of_row_vanish _ _ (N := k + m + 1) (fun p hp ↦ hSQ_gt k p (by omega)),
      Finset.sum_range_succ, Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_range] at hp
        rw [(isLowerUnitriangular_unitriInv S₂).1 p (k + m) (by omega), Matrix.mul_zero],
      zero_add, unitriInv_diag, Matrix.mul_one, hSQ_top k]

/-- Vanishing of `todaOmega₁` strictly above the `m₁`-th block superdiagonal. -/
theorem todaOmega₁_eq_zero_of_gt (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    {Q₁ : MvPolynomial (Fin D) ℂ} {m₁ k l : ℕ}
    (hdeg₁ : Q₁.totalDegree ≤ m₁) (hkl : k + m₁ < l) : todaOmega₁ G GHat t₁ t₂ Q₁ k l = 0 :=
  (unitri_mul_evalSpectral_mul_unitriInv_vanish_and_top
    (isLowerUnitriangular_todaS₁ GHat t₁ t₂) hdeg₁).1 k l hkl

/-- Extreme `m₁`-th block superdiagonal of `todaOmega₁`. -/
theorem todaOmega₁_top_superdiag (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    {Q₁ : MvPolynomial (Fin D) ℂ} {m₁ : ℕ} (hdeg₁ : Q₁.totalDegree ≤ m₁) (k : ℕ) :
    todaOmega₁ G GHat t₁ t₂ Q₁ k (k + m₁) = evalSpectral Q₁ k (k + m₁) ∧
      todaOmega₁ G GHat t₁ t₂ Q₁ k (k + m₁) =
        evalSpectral (homogeneousComponent m₁ Q₁) k (k + m₁) := by
  have htop := (unitri_mul_evalSpectral_mul_unitriInv_vanish_and_top
    (S₂ := todaS₁ G t₁ t₂) (isLowerUnitriangular_todaS₁ GHat t₁ t₂) hdeg₁).2 k
  exact ⟨htop, htop.trans (evalSpectral_homogeneousComponent_apply Q₁ rfl).symm⟩

/-- Vanishing of `todaOmega₂` strictly below the `m₂`-th block subdiagonal. -/
theorem todaOmega₂_eq_zero_of_gt (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    {Q₂ : MvPolynomial (Fin D) ℂ} {m₂ k l : ℕ}
    (hdeg₂ : Q₂.totalDegree ≤ m₂) (hkl : k + m₂ < l) : todaOmega₂ G GHat t₁ t₂ Q₂ l k = 0 := by
  rw [← GradedBlockMat.transpose_transpose (todaOmega₂ G GHat t₁ t₂ Q₂),
    GradedBlockMat.transpose_apply, transpose_todaOmega₂,
    (unitri_mul_evalSpectral_mul_unitriInv_vanish_and_top
      (S₂ := todaS₂ GHat t₁ t₂) (isLowerUnitriangular_todaS₂ G t₁ t₂) hdeg₂).1 k l hkl,
    Matrix.transpose_zero]

/-- Extreme `m₂`-th block subdiagonal of `todaOmega₂`. -/
theorem todaOmega₂_top_subdiag (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    {Q₂ : MvPolynomial (Fin D) ℂ} {m₂ : ℕ} (hdeg₂ : Q₂.totalDegree ≤ m₂) (k : ℕ) :
    todaOmega₂ G GHat t₁ t₂ Q₂ (k + m₂) k = (evalSpectral Q₂ k (k + m₂))ᵀ ∧
      todaOmega₂ G GHat t₁ t₂ Q₂ (k + m₂) k =
        (evalSpectral (homogeneousComponent m₂ Q₂)).transpose (k + m₂) k := by
  have htop : todaOmega₂ G GHat t₁ t₂ Q₂ (k + m₂) k = (evalSpectral Q₂ k (k + m₂))ᵀ := by
    rw [← GradedBlockMat.transpose_transpose (todaOmega₂ G GHat t₁ t₂ Q₂),
      GradedBlockMat.transpose_apply, transpose_todaOmega₂,
      (unitri_mul_evalSpectral_mul_unitriInv_vanish_and_top
        (S₂ := todaS₂ GHat t₁ t₂) (isLowerUnitriangular_todaS₂ G t₁ t₂) hdeg₂).2 k]
  exact ⟨htop, htop.trans <| by
    rw [GradedBlockMat.transpose_apply, evalSpectral_homogeneousComponent_apply Q₂ rfl]⟩

private theorem isUnit_det_todaH {G : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂)) (k : ℕ) : IsUnit (todaH G t₁ t₂ k k).det := by
  rw [todaH_def]; exact (isGaussBorelFactorization_of_isQuasiDefiniteMat hqd).regularH k

section QuasiDefTodaResolvents
variable {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G GHat : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
  (hLS : IsTodaLinearSpectral Q₁ Q₂ (todaGram G t₁ t₂) (todaGram GHat t₁ t₂))
  (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
  (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂))
include hLS hqd hqdHat

/-- Quasi-tau intertwining relation `Ĥ(t) ω₂(t) = ω₁(t) H(t)` for time-dependent Toda resolvents. -/
theorem todaH_mul_todaOmega₂ : (todaH GHat t₁ t₂).mul (todaOmega₂ G GHat t₁ t₂ Q₂) =
    (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaH G t₁ t₂) := by
  have hf := isGaussBorelFactorization_of_isQuasiDefiniteMat hqd
  have hfHat := isGaussBorelFactorization_of_isQuasiDefiniteMat hqdHat
  have hS₁h_rf := (isLowerUnitriangular_todaS₁ GHat t₁ t₂).1.isRowFinite
  have hQ₁_rf := isRowFinite_evalSpectral Q₁
  have hS₁i_rf := (isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)).1.isRowFinite
  have hQ₂T_cf := isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂)
  have hS₂T_cf :=
    (isUpperTriangular_transpose_iff.mpr (isLowerUnitriangular_todaS₂ G t₁ t₂).1).isColFinite
  have hS₂hiT_cf := (isUpperTriangular_transpose_iff.mpr
    (isLowerUnitriangular_unitriInv (todaS₂ GHat t₁ t₂)).1).isColFinite
  have hleft : (((todaS₁ GHat t₁ t₂).mul (todaGram GHat t₁ t₂)).mul
      (evalSpectral Q₂).transpose).mul (todaS₂ G t₁ t₂).transpose =
      (todaH GHat t₁ t₂).mul (todaOmega₂ G GHat t₁ t₂ Q₂) := by
    rw [todaS₁_def, hfHat.left_mul_eq, ← todaH_def, ← todaS₂_def,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hS₂hiT_cf, hQ₂T_cf⟩)),
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hS₂hiT_cf.mul hQ₂T_cf, hS₂T_cf⟩)),
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hQ₂T_cf, hS₂T_cf⟩)),
      ← GradedBlockMat.transpose_mul, ← GradedBlockMat.transpose_mul, ← todaOmega₂_def]
  have hright : ((todaS₁ GHat t₁ t₂).mul ((evalSpectral Q₁).mul (todaGram G t₁ t₂))).mul
      (todaS₂ G t₁ t₂).transpose = (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaH G t₁ t₂) := by
    rw [← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁h_rf, hQ₁_rf⟩),
      GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁h_rf.mul hQ₁_rf, hS₂T_cf⟩)),
      todaS₂_def, hf.right_mul_eq, ← todaS₁_def, ← todaH_def,
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁h_rf.mul hQ₁_rf, hS₁i_rf⟩), ← todaOmega₁_def]
  rw [← hleft, GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hS₁h_rf, hQ₂T_cf⟩)),
    (isTodaLinearSpectral_iff _ _ _ _).mp hLS, hright]

private theorem todaOmega₁_block_eq_omega₂ (l k : ℕ) : todaOmega₁ G GHat t₁ t₂ Q₁ l k =
    todaH GHat t₁ t₂ l l * todaOmega₂ G GHat t₁ t₂ Q₂ l k * (todaH G t₁ t₂ k k)⁻¹ := by
  have hrel := congrArg (fun M ↦ M l k) (todaH_mul_todaOmega₂ hLS hqd hqdHat)
  rw [mul_of_isBlockDiag_left (isBlockDiag_todaH GHat t₁ t₂),
    mul_of_isBlockDiag_right _ (isBlockDiag_todaH G t₁ t₂)] at hrel
  rw [← Matrix.mul_nonsing_inv_cancel_right (todaH G t₁ t₂ k k) (todaOmega₁ G GHat t₁ t₂ Q₁ l k)
    (isUnit_det_todaH hqd k), ← hrel, Matrix.mul_assoc]

/-- Both Toda resolvents `ω₁(t)` and `ω₂(t)` are `(m₁, m₂)`-banded when `Q₁.totalDegree ≤ m₁` and
`Q₂.totalDegree ≤ m₂`. -/
theorem isBanded_todaOmega {m₁ m₂ : ℕ} (hdeg₁ : Q₁.totalDegree ≤ m₁)
    (hdeg₂ : Q₂.totalDegree ≤ m₂) :
    (todaOmega₁ G GHat t₁ t₂ Q₁).IsBanded m₁ m₂ ∧ (todaOmega₂ G GHat t₁ t₂ Q₂).IsBanded m₁ m₂ := by
  refine ⟨⟨fun k l hkl ↦ todaOmega₁_eq_zero_of_gt G GHat t₁ t₂ hdeg₁ hkl, fun k l hlk ↦ ?_⟩,
    ⟨fun k l hkl ↦ ?_, fun k l hlk ↦ todaOmega₂_eq_zero_of_gt G GHat t₁ t₂ hdeg₂ hlk⟩⟩
  · rw [todaOmega₁_block_eq_omega₂ hLS hqd hqdHat k l,
      todaOmega₂_eq_zero_of_gt G GHat t₁ t₂ hdeg₂ hlk, Matrix.mul_zero, Matrix.zero_mul]
  · have hrel := congrArg (fun M ↦ M k l) (todaH_mul_todaOmega₂ hLS hqd hqdHat)
    rw [mul_of_isBlockDiag_left (isBlockDiag_todaH GHat t₁ t₂),
      mul_of_isBlockDiag_right _ (isBlockDiag_todaH G t₁ t₂),
      todaOmega₁_eq_zero_of_gt G GHat t₁ t₂ hdeg₁ hkl, Matrix.zero_mul] at hrel
    have hinv := congrArg ((todaH GHat t₁ t₂ k k)⁻¹ * ·) hrel
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_todaH hqdHat k)] using hinv

/-- Extreme `m₂`-th block subdiagonal of `todaOmega₁`. -/
theorem todaOmega₁_top_subdiag {m₂ : ℕ} (hdeg₂ : Q₂.totalDegree ≤ m₂) (k : ℕ) :
    todaOmega₁ G GHat t₁ t₂ Q₁ (k + m₂) k =
        todaH GHat t₁ t₂ (k + m₂) (k + m₂) * (evalSpectral Q₂ k (k + m₂))ᵀ *
          (todaH G t₁ t₂ k k)⁻¹ ∧
      todaOmega₁ G GHat t₁ t₂ Q₁ (k + m₂) k =
        todaH GHat t₁ t₂ (k + m₂) (k + m₂) *
          (evalSpectral (homogeneousComponent m₂ Q₂)).transpose (k + m₂) k *
          (todaH G t₁ t₂ k k)⁻¹ := by
  have hsub : todaOmega₁ G GHat t₁ t₂ Q₁ (k + m₂) k =
      todaH GHat t₁ t₂ (k + m₂) (k + m₂) * (evalSpectral Q₂ k (k + m₂))ᵀ *
        (todaH G t₁ t₂ k k)⁻¹ := by
    rw [todaOmega₁_block_eq_omega₂ hLS hqd hqdHat (k + m₂) k,
      (todaOmega₂_top_subdiag G GHat t₁ t₂ hdeg₂ k).1]
  exact ⟨hsub, hsub.trans <| by
    rw [GradedBlockMat.transpose_apply, evalSpectral_homogeneousComponent_apply Q₂ rfl]⟩

end QuasiDefTodaResolvents

/-- Quasi-tau intertwining `Ĥ(t) ω₂(t) = ω₁(t) H(t)` deduced from the initial-time relation
`IsTodaLinearSpectral Q₁ Q₂ G GHat` and Toda flow invariance. -/
theorem todaH_mul_todaOmega₂_of_flow {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GHat : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) (hGHat : IsExpBoundedMat GHat)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (h : IsTodaLinearSpectral Q₁ Q₂ G GHat) (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂)) :
    (todaH GHat t₁ t₂).mul (todaOmega₂ G GHat t₁ t₂ Q₂) =
      (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaH G t₁ t₂) :=
  todaH_mul_todaOmega₂ (todaLinearSpectral_todaGram hG hGHat ht₁ ht₂ h) hqd hqdHat

private theorem unitri_resolvent_mulVec_monomial {S₁ S₂ : GradedBlockMat D ℂ}
    (hS₁ : S₁.IsLowerUnitriangular) (hS₂ : S₂.IsLowerUnitriangular) (Q : MvPolynomial (Fin D) ℂ) :
    ((S₁.mul (evalSpectral Q)).mul S₂.unitriInv).mulVec (S₂.mulVec (monomialPolyVec D)) =
      polyVecMul Q (S₁.mulVec (monomialPolyVec D)) := by
  have hQ := isRowFinite_evalSpectral Q
  have hS₁_rf := hS₁.1.isRowFinite; have hS₂_rf := hS₂.1.isRowFinite
  have hS₂i_rf := (isLowerUnitriangular_unitriInv S₂).1.isRowFinite
  rw [← mulVec_mulVec ((hS₁_rf.mul hQ).mul hS₂i_rf) hS₂_rf,
    GradedBlockMat.mul_assoc (Or.inl ⟨hS₁_rf.mul hQ, hS₂i_rf⟩), unitriInv_mul hS₂,
    GradedBlockMat.mul_one, mulVec_mulVec hS₁_rf hQ, evalSpectral_mulVec_monomialPolyVec]
  refine GradedBlockVec.ext fun k α ↦ ?_
  rw [polyVecMul_apply, mulVec_apply_of_isLowerTriangular hS₁.1,
    mulVec_apply_of_isLowerTriangular hS₁.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [polyVecMul_apply, mul_smul_comm]

/-- First polynomial connection formula `ω₁(t) P₁(t, x) = Q₁(x) P̂₁(t, x)` and pointwise
evaluation identity `ω₁(t) P₁(t, z) = Q₁(z) • P̂₁(t, z)`. -/
theorem todaOmega₁_mulVec_todaPoly₁ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₁ : MvPolynomial (Fin D) ℂ) :
    (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (todaPoly₁ G t₁ t₂) =
        polyVecMul Q₁ (todaPoly₁ GHat t₁ t₂) ∧
      ∀ z : Fin D → ℂ, (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (todaEval₁ G t₁ t₂ z) =
        eval z Q₁ • todaEval₁ GHat t₁ t₂ z := by
  have hpoly : (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (todaPoly₁ G t₁ t₂) =
      polyVecMul Q₁ (todaPoly₁ GHat t₁ t₂) := by
    rw [todaOmega₁_def, todaPoly₁_def, todaPoly₁_def]
    exact unitri_resolvent_mulVec_monomial (isLowerUnitriangular_todaS₁ GHat t₁ t₂)
      (isLowerUnitriangular_todaS₁ G t₁ t₂) Q₁
  refine ⟨hpoly, fun z ↦ ?_⟩
  rw [todaEval₁_def, todaEval₁_def,
    ← evalPolyVec_mulVec_of_isRowFinite (isRowFinite_todaOmega₁ G GHat t₁ t₂ Q₁),
    hpoly, evalPolyVec_polyVecMul]

/-- Second polynomial connection formula `(ω₂(t))ᵀ P̂₂(t, x) = Q₂(x) P₂(t, x)` and pointwise
evaluation identity `(ω₂(t))ᵀ P̂₂(t, z) = Q₂(z) • P₂(t, z)`. -/
theorem transpose_todaOmega₂_mulVec_todaPoly₂ (G GHat : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D)
    (Q₂ : MvPolynomial (Fin D) ℂ) :
    (todaOmega₂ G GHat t₁ t₂ Q₂).transpose.mulVec (todaPoly₂ GHat t₁ t₂) =
        polyVecMul Q₂ (todaPoly₂ G t₁ t₂) ∧
      ∀ z : Fin D → ℂ, (todaOmega₂ G GHat t₁ t₂ Q₂).transpose.mulVec (todaEval₂ GHat t₁ t₂ z) =
        eval z Q₂ • todaEval₂ G t₁ t₂ z := by
  have hpoly : (todaOmega₂ G GHat t₁ t₂ Q₂).transpose.mulVec (todaPoly₂ GHat t₁ t₂) =
      polyVecMul Q₂ (todaPoly₂ G t₁ t₂) := by
    rw [transpose_todaOmega₂, todaPoly₂_def, todaPoly₂_def]
    exact unitri_resolvent_mulVec_monomial (isLowerUnitriangular_todaS₂ G t₁ t₂)
      (isLowerUnitriangular_todaS₂ GHat t₁ t₂) Q₂
  have hrf := isRowFinite_transpose_iff.mpr (isColFinite_todaOmega₂ G GHat t₁ t₂ Q₂)
  refine ⟨hpoly, fun z ↦ ?_⟩
  rw [todaEval₂_def, todaEval₂_def, ← evalPolyVec_mulVec_of_isRowFinite hrf,
    hpoly, evalPolyVec_polyVecMul]

/-- Baker connection formula `ω₁(t) Ψ₁(t, z) = Q₁(z) • Ψ̂₁(t, z)` and vanishing on
`zeroLocus Q₁`. -/
theorem todaOmega₁_mulVec_baker₁ (G GHat : GradedBlockMat D ℂ) {t₁ : TimeSeq D}
    (ht₁ : IsEntireTime t₁) (t₂ : TimeSeq D) (Q₁ : MvPolynomial (Fin D) ℂ) (z : Fin D → ℂ) :
    (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (baker₁ G t₁ t₂ z) = eval z Q₁ • baker₁ GHat t₁ t₂ z ∧
      (z ∈ zeroLocus Q₁ → (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (baker₁ G t₁ t₂ z) = 0) := by
  have hb : (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (baker₁ G t₁ t₂ z) =
      eval z Q₁ • baker₁ GHat t₁ t₂ z := by
    rw [baker₁_eq_exp_smul_todaEval₁ G ht₁ t₂ z, baker₁_eq_exp_smul_todaEval₁ GHat ht₁ t₂ z,
      mulVec_smul_of_isRowFinite (isRowFinite_todaOmega₁ G GHat t₁ t₂ Q₁),
      (todaOmega₁_mulVec_todaPoly₁ G GHat t₁ t₂ Q₁).2 z, smul_comm]
  exact ⟨hb, fun hz ↦ by rw [hb, mem_zeroLocus_iff.mp hz, zero_smul]⟩

/-! ### Subsection 4.5.3: The semi-infinite matrix `R(t)` and Gauss–Borel triangularity -/

/-- Time-dependent Toda Geronimus matrix `R(t) := S₁(t) Ǧ(t)`. -/
noncomputable def todaGeronimusR (G GCheck : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ :=
  (todaS₁ G t₁ t₂).mul (todaGram GCheck t₁ t₂)

theorem todaGeronimusR_def (G GCheck : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaGeronimusR G GCheck t₁ t₂ = (todaS₁ G t₁ t₂).mul (todaGram GCheck t₁ t₂) := by rfl

/-- Bilinear-form representation `R(t) = ⟨P₁(t, x), χ(x)ᵀ⟩_{Ǧ(t)}`. -/
theorem todaGeronimusR_eq_gramMatVec (G GCheck : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaGeronimusR G GCheck t₁ t₂ =
      gramMatVec (todaGram GCheck t₁ t₂) (todaPoly₁ G t₁ t₂) (monomialPolyVec D) := by
  rw [todaGeronimusR_def, todaPoly₁_def,
    gramMatVec_mulVec_left _ (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite,
    gramMatVec_monomialPolyVec]

/-- Additive decomposition of `R(t)` with respect to `Ǧ = G₁ + G₂` under exponential bounds. -/
theorem todaGeronimusR_add (G : GradedBlockMat D ℂ) {G₁ G₂ : GradedBlockMat D ℂ}
    (hG₁ : IsExpBoundedMat G₁) (hG₂ : IsExpBoundedMat G₂)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    todaGeronimusR G (G₁ + G₂) t₁ t₂ =
      todaGeronimusR G G₁ t₁ t₂ + todaGeronimusR G G₂ t₁ t₂ := by
  rw [todaGeronimusR_def, todaGram_add_mat hG₁ hG₂ ht₁ ht₂,
    mul_add_of_isRowFinite (isLowerUnitriangular_todaS₁ G t₁ t₂).1.isRowFinite,
    ← todaGeronimusR_def, ← todaGeronimusR_def]

/-- Explicit bilinear decomposition of `R(t)` for `Ǧ = G₀ + A momentMat v` under Toda evolution. -/
theorem todaGeronimusR_add_mul_momentMat (G : GradedBlockMat D ℂ) {G₀ A : GradedBlockMat D ℂ}
    {v : MomentFunctional D} (hG₀ : IsExpBoundedMat G₀)
    (hAv : IsExpBoundedMat (A.mul (momentMat v)))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    todaGeronimusR G (G₀ + A.mul (momentMat v)) t₁ t₂ =
      gramMatVec (todaGram G₀ t₁ t₂) (todaPoly₁ G t₁ t₂) (monomialPolyVec D) +
        gramMatVec (todaGram (A.mul (momentMat v)) t₁ t₂) (todaPoly₁ G t₁ t₂)
          (monomialPolyVec D) := by
  rw [todaGeronimusR_add G hG₀ hAv ht₁ ht₂, todaGeronimusR_eq_gramMatVec,
    todaGeronimusR_eq_gramMatVec]

/-- Explicit bilinear decomposition of `R(t)` for `Ǧ = G₀ + momentMat v` under Toda evolution. -/
theorem todaGeronimusR_add_momentMat (G : GradedBlockMat D ℂ) {G₀ : GradedBlockMat D ℂ}
    {v : MomentFunctional D} (hG₀ : IsExpBoundedMat G₀) (hv : IsExpBoundedMat (momentMat v))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    todaGeronimusR G (G₀ + momentMat v) t₁ t₂ =
      gramMatVec (todaGram G₀ t₁ t₂) (todaPoly₁ G t₁ t₂) (monomialPolyVec D) +
        gramMatVec (todaGram (momentMat v) t₁ t₂) (todaPoly₁ G t₁ t₂) (monomialPolyVec D) := by
  rw [todaGeronimusR_add G hG₀ hv ht₁ ht₂, todaGeronimusR_eq_gramMatVec,
    todaGeronimusR_eq_gramMatVec]

/-- Initial-time (`t = 0`) explicit pairing formula `R(0) = ⟨P₁(0, x), χ(x)ᵀ⟩_{G₀} +
⟨v, P₁(0, x) χ(x)ᵀ⟩` for `Ǧ = G₀ + momentMat v`, requiring no exponential growth assumptions. -/
theorem todaGeronimusR_add_momentMat_zero (G G₀ : GradedBlockMat D ℂ) (v : MomentFunctional D) :
    todaGeronimusR G (G₀ + momentMat v) 0 0 =
      gramMatVec G₀ (todaPoly₁ G 0 0) (monomialPolyVec D) +
        pairPolyVec v (todaPoly₁ G 0 0) (monomialPolyVec D) := by
  rw [todaGeronimusR_def, todaGram_zero,
    mul_add_of_isRowFinite (isLowerUnitriangular_todaS₁ G 0 0).1.isRowFinite,
    ← todaGram_zero G₀, ← todaGeronimusR_def, todaGeronimusR_eq_gramMatVec, todaGram_zero,
    ← todaGram_zero (momentMat v), ← todaGeronimusR_def, todaGeronimusR_eq_gramMatVec,
    todaGram_zero, gramMatVec_momentMat]

/-- Fundamental Gauss–Borel factorization identity `ω₁(t) R(t) = S̃₂_hat(t)` together with
strict block-lower vanishing `(ω₁(t) R(t))_{[k],[l]} = 0` (`l < k`) and diagonal equality
`(ω₁(t) R(t))_{[k],[k]} = Ĥ_{[k]}(t)`. -/
theorem todaOmega₁_mul_todaGeronimusR {Q₁ : MvPolynomial (Fin D) ℂ} (G : GradedBlockMat D ℂ)
    {GCheck GHat : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hC : IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂))
    (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂)) :
    (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaGeronimusR G GCheck t₁ t₂) = tildeS₂ GHat t₁ t₂ ∧
      (∀ k l : ℕ, l < k →
        (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaGeronimusR G GCheck t₁ t₂) k l = 0) ∧
      ∀ k : ℕ, (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaGeronimusR G GCheck t₁ t₂) k k =
        todaH GHat t₁ t₂ k k := by
  have hfHat := isGaussBorelFactorization_of_isQuasiDefiniteMat hqdHat
  have hS₁h_rf := (isLowerUnitriangular_todaS₁ GHat t₁ t₂).1.isRowFinite
  have hQ₁_rf := isRowFinite_evalSpectral Q₁
  have hS₁ := isLowerUnitriangular_todaS₁ G t₁ t₂
  have hS₁i_rf := (isLowerUnitriangular_unitriInv (todaS₁ G t₁ t₂)).1.isRowFinite
  have heq : (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaGeronimusR G GCheck t₁ t₂) =
      tildeS₂ GHat t₁ t₂ := by
    rw [todaOmega₁_def, todaGeronimusR_def,
      GradedBlockMat.mul_assoc (Or.inl ⟨hS₁h_rf.mul hQ₁_rf, hS₁i_rf⟩),
      ← GradedBlockMat.mul_assoc (Or.inl ⟨hS₁i_rf, hS₁.1.isRowFinite⟩), unitriInv_mul hS₁,
      GradedBlockMat.one_mul, GradedBlockMat.mul_assoc (Or.inl ⟨hS₁h_rf, hQ₁_rf⟩),
      ← (isTodaChristoffel_iff _ _ _).mp hC, todaS₁_def, hfHat.left_mul_eq, ← todaH_def,
      ← todaS₂_def, ← tildeS₂_def]
  exact ⟨heq, fun k l hlk ↦ by rw [heq]; exact isUpperTriangular_tildeS₂ GHat t₁ t₂ k l hlk,
    fun k ↦ by rw [heq]; exact tildeS₂_diag_eq GHat t₁ t₂ k⟩

/-! ### Subsection 4.5.4: Toda CGU poised configurations and quasideterminantal CGU formulas -/

section TodaCGUDefs
variable (G GCheck : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (m₁ m₂ k : ℕ)
  (M : HalfBandIdx D (k - m₂) k → TruncIdx D k) (pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ)

/-- Unreduced Toda CGU square matrix `[R_{[0..k+m₁-1],[0..k-1]}(t) | Ψ₁(t, pts)]`. -/
noncomputable def todaCGUFullSub : Matrix (HalfBandIdx D 0 (k + m₁)) (HalfBandIdx D 0 (k + m₁)) ℂ :=
  cguBandSub (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) 0 m₁ k (Nat.zero_le k)
    (HalfBandIdx.equivTruncIdx D k) pts

theorem todaCGUFullSub_def : todaCGUFullSub G GCheck t₁ t₂ m₁ k pts =
    cguBandSub (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) 0 m₁ k (Nat.zero_le k)
      (HalfBandIdx.equivTruncIdx D k) pts := by rfl

/-- Unreduced Toda CGU grade-`(k + m₁)` row `[R_{[k+m₁],[0..k-1]}(t) | Ψ_{1,[k+m₁]}(t, pts)]`. -/
noncomputable def todaCGUFullRow : Matrix (GradeIdx D (k + m₁)) (HalfBandIdx D 0 (k + m₁)) ℂ :=
  cguBandRow (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) 0 m₁ k (Nat.zero_le k)
    (HalfBandIdx.equivTruncIdx D k) pts

theorem todaCGUFullRow_def : todaCGUFullRow G GCheck t₁ t₂ m₁ k pts =
    cguBandRow (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) 0 m₁ k (Nat.zero_le k)
      (HalfBandIdx.equivTruncIdx D k) pts := by rfl

/-- Reduced Toda CGU square matrix `[R_{[k-m₂..k+m₁-1], M}(t) | Ψ₁(t, pts)]`. -/
noncomputable def todaCGURedSub :
    Matrix (HalfBandIdx D (k - m₂) (k + m₁)) (HalfBandIdx D (k - m₂) (k + m₁)) ℂ :=
  cguBandSub (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) (k - m₂) m₁ k (Nat.sub_le k m₂) M pts

theorem todaCGURedSub_def : todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts =
    cguBandSub (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) (k - m₂) m₁ k (Nat.sub_le k m₂)
      M pts := by rfl

/-- Reduced Toda CGU grade-`(k + m₁)` row `[R_{[k+m₁], M}(t) | Ψ_{1,[k+m₁]}(t, pts)]`. -/
noncomputable def todaCGURedRow :
    Matrix (GradeIdx D (k + m₁)) (HalfBandIdx D (k - m₂) (k + m₁)) ℂ :=
  cguBandRow (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) (k - m₂) m₁ k (Nat.sub_le k m₂) M pts

theorem todaCGURedRow_def : todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts =
    cguBandRow (todaGeronimusR G GCheck t₁ t₂) (baker₁ G t₁ t₂) (k - m₂) m₁ k (Nat.sub_le k m₂)
      M pts := by rfl

/-- Unreduced Toda CGU poisedness condition `det (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts) ≠ 0`. -/
def IsTodaPoisedFull : Prop := (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts).det ≠ 0

@[simp, grind =] theorem isTodaPoisedFull_iff : IsTodaPoisedFull G GCheck t₁ t₂ m₁ k pts ↔
    (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts).det ≠ 0 := Iff.rfl

/-- Reduced Toda CGU poisedness condition
`det (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts) ≠ 0`. -/
def IsTodaPoisedReduced : Prop := (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts).det ≠ 0

@[simp, grind =] theorem isTodaPoisedReduced_iff :
    IsTodaPoisedReduced G GCheck t₁ t₂ m₁ m₂ k M pts ↔
      (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts).det ≠ 0 := Iff.rfl

end TodaCGUDefs

private theorem cguBandSub_injective' {a m₁ k : ℕ} {R : GradedBlockMat D ℂ}
    {Ψ : (Fin D → ℂ) → GradedBlockVec D ℂ} {ha : a ≤ k}
    {M_a : HalfBandIdx D a k → TruncIdx D k} {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hdet : (cguBandSub R Ψ a m₁ k ha M_a pts).det ≠ 0) :
    Function.Injective M_a ∧ Function.Injective pts :=
  ⟨fun _ _ heq ↦ by
      by_contra hne; exact hdet (Matrix.det_zero_of_column_eq
        (fun h ↦ hne (Sum.inl_injective
          ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm.injective h)))
        fun _ ↦ by rw [cguBandSub_inl, cguBandSub_inl, heq]),
   fun _ _ heq ↦ by
      by_contra hne; exact hdet (Matrix.det_zero_of_column_eq
        (fun h ↦ hne (Sum.inr_injective
          ((HalfBandIdx.splitAddEquiv D a k m₁ ha).symm.injective h)))
        fun _ ↦ by rw [cguBandSub_inr, cguBandSub_inr, heq])⟩

theorem IsTodaPoisedFull.isUnit_det {G GCheck : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    {m₁ k : ℕ} {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hp : IsTodaPoisedFull G GCheck t₁ t₂ m₁ k pts) :
    IsUnit (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts).det := Ne.isUnit hp

theorem IsTodaPoisedFull.pts_injective {G GCheck : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    {m₁ k : ℕ} {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hp : IsTodaPoisedFull G GCheck t₁ t₂ m₁ k pts) : Function.Injective pts :=
  (cguBandSub_injective' hp).2

theorem IsTodaPoisedReduced.isUnit_det {G GCheck : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    {m₁ m₂ k : ℕ} {M : HalfBandIdx D (k - m₂) k → TruncIdx D k}
    {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hp : IsTodaPoisedReduced G GCheck t₁ t₂ m₁ m₂ k M pts) :
    IsUnit (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts).det := Ne.isUnit hp

theorem IsTodaPoisedReduced.injective {G GCheck : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    {m₁ m₂ k : ℕ} {M : HalfBandIdx D (k - m₂) k → TruncIdx D k}
    {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hp : IsTodaPoisedReduced G GCheck t₁ t₂ m₁ m₂ k M pts) :
    Function.Injective M ∧ Function.Injective pts := cguBandSub_injective' hp

private theorem sum_range_halfBand_eq' {V : Type*} [AddCommMonoid V] {a b : ℕ}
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

private theorem banded_mul_eq_halfBandRowBlock_add' {ω B : GradedBlockMat D ℂ} {a m₁ k m : ℕ}
    (hup : ∀ l, k + m₁ < l → ω k l = 0) (hlow : ∀ r < a, ω k r = 0) :
    ω.mul B k m = halfBandRowBlock ω a (k + m₁) k * halfBandColBlock B a (k + m₁) m +
      ω k (k + m₁) * B (k + m₁) m :=
  Matrix.ext fun α β ↦ by
    rw [mul_apply_eq_sum_of_row_vanish ω B (N := k + m₁ + 1) (fun l _ ↦ hup l (by omega)),
      Finset.sum_range_succ, Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply]; congr 1
    simp_rw [Matrix.mul_apply, halfBandRowBlock_apply, halfBandColBlock_apply]
    exact sum_range_halfBand_eq' (a := a) (b := k + m₁) (fun r γ ↦ ω k r α γ * B r m γ β)
      fun r hr _ ↦ by rw [hlow r hr, Matrix.zero_apply, zero_mul]

private theorem banded_colMat_mulVec_eq_halfBandRowBlock_add {ω : GradedBlockMat D ℂ}
    {V : GradedBlockVec D ℂ} {a m₁ k : ℕ}
    (hup : ∀ l, k + m₁ < l → ω k l = 0) (hlow : ∀ r < a, ω k r = 0) :
    colMat (ω.mulVec V k) = halfBandRowBlock ω a (k + m₁) k * colMat (V.halfBand a (k + m₁)) +
      ω k (k + m₁) * colMat (V (k + m₁)) :=
  Matrix.ext fun α u₀ ↦ by
    cases u₀
    rw [colMat_apply, mulVec_apply_eq_sum_of_row_vanish ω V (N := k + m₁ + 1)
      (fun l _ ↦ hup l (by omega)) α, Finset.sum_range_succ, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [smul_eq_mul, colMat_apply, GradedBlockVec.halfBand_apply]; congr 1
    exact sum_range_halfBand_eq' (a := a) (b := k + m₁) (fun r γ ↦ ω k r α γ * V r γ)
      fun r hr _ ↦ by rw [hlow r hr, Matrix.zero_apply, zero_mul]

private theorem mat_eq_mul_quasiDetLast' {I J : Type*} [Fintype I] [DecidableEq I] {k n : ℕ}
    {Λ₁ : Matrix (GradeIdx D k) (GradeIdx D n) ℂ} {A : Matrix I I ℂ} {B : Matrix I J ℂ}
    {C_row : Matrix (GradeIdx D n) I ℂ} {W : Matrix (GradeIdx D k) I ℂ}
    {D_blk : Matrix (GradeIdx D n) J ℂ} {target : Matrix (GradeIdx D k) J ℂ}
    (hW : W = -Λ₁ * C_row * A⁻¹) (hsum : target = W * B + Λ₁ * D_blk) :
    target = Λ₁ * quasiDetLast A B C_row D_blk := by
  rw [hsum, hW, quasiDetLast_eq_sub_mul, Matrix.mul_sub, sub_eq_add_neg, add_comm,
    show (-Λ₁ * C_row * A⁻¹) * B = -(Λ₁ * (C_row * A⁻¹ * B)) by simp [Matrix.mul_assoc]]

private theorem low_vanish_of_isBanded' {m₁ m₂ k : ℕ} {ω : GradedBlockMat D ℂ}
    (hb : ω.IsBanded m₁ m₂) : ∀ r < k - m₂, ω k r = 0 := fun r hr ↦ hb.2 k r (by omega)

section TodaCGUUnreduced
variable {Q₁ : MvPolynomial (Fin D) ℂ} {G GCheck GHat : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
  {m₁ k : ℕ} {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
  (ht₁ : IsEntireTime t₁)
  (hC : IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂))
  (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂))
  (hdeg₁ : Q₁.totalDegree ≤ m₁) (hpts : ∀ j, pts j ∈ zeroLocus Q₁)
  (hpoised : IsTodaPoisedFull G GCheck t₁ t₂ m₁ k pts)
include ht₁ hC hqdHat hdeg₁ hpts hpoised

/-- Unreduced Toda resolvent row-band equation expressing `(ω₁(t))_{[k],[0..k+m₁-1]}` via the
inverse of `todaCGUFullSub`. -/
theorem halfBandRowBlock_todaOmega₁_cgu_full :
    halfBandRowBlock (todaOmega₁ G GHat t₁ t₂ Q₁) 0 (k + m₁) k =
      -evalSpectral Q₁ k (k + m₁) * todaCGUFullRow G GCheck t₁ t₂ m₁ k pts *
        (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts)⁻¹ := by
  rw [← (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1]
  exact halfBandRowBlock_eq_neg_mul_cguBandSub_inv
    (fun _ ↦ todaOmega₁_eq_zero_of_gt G GHat t₁ t₂ hdeg₁)
    (fun _ hr ↦ absurd hr (Nat.not_lt_zero _))
    (fun l hl ↦ (todaOmega₁_mul_todaGeronimusR G hC hqdHat).2.1 k l hl)
    (fun j ↦ by rw [(todaOmega₁_mulVec_baker₁ G GHat ht₁ t₂ Q₁ (pts j)).2 (hpts j)]; rfl) hpoised

/-- Unreduced quasideterminantal Toda CGU formula for the perturbed first Baker function
`Ψ̂_{1,[k]}(t, x)`, in both polynomial-cleared and divided forms. -/
theorem toda_cgu_baker₁_full :
    (∀ x : Fin D → ℂ, eval x Q₁ • colMat (baker₁ GHat t₁ t₂ x k) =
      evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts)
          (colMat ((baker₁ G t₁ t₂ x).halfBand 0 (k + m₁)))
          (todaCGUFullRow G GCheck t₁ t₂ m₁ k pts) (colMat (baker₁ G t₁ t₂ x (k + m₁)))) ∧
    ∀ x : Fin D → ℂ, x ∉ zeroLocus Q₁ → colMat (baker₁ GHat t₁ t₂ x k) =
      (eval x Q₁)⁻¹ • (evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts)
          (colMat ((baker₁ G t₁ t₂ x).halfBand 0 (k + m₁)))
          (todaCGUFullRow G GCheck t₁ t₂ m₁ k pts) (colMat (baker₁ G t₁ t₂ x (k + m₁)))) := by
  have hcle (x : Fin D → ℂ) : eval x Q₁ • colMat (baker₁ GHat t₁ t₂ x k) =
      evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts)
          (colMat ((baker₁ G t₁ t₂ x).halfBand 0 (k + m₁)))
          (todaCGUFullRow G GCheck t₁ t₂ m₁ k pts) (colMat (baker₁ G t₁ t₂ x (k + m₁))) := by
    have hsmul : eval x Q₁ • colMat (baker₁ GHat t₁ t₂ x k) =
        colMat ((todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (baker₁ G t₁ t₂ x) k) := by
      rw [(todaOmega₁_mulVec_baker₁ G GHat ht₁ t₂ Q₁ x).1]
      exact Matrix.ext fun _ u₀ ↦ by cases u₀; rfl
    rw [banded_colMat_mulVec_eq_halfBandRowBlock_add
      (fun _ ↦ todaOmega₁_eq_zero_of_gt G GHat t₁ t₂ hdeg₁)
      (fun _ hr ↦ absurd hr (Nat.not_lt_zero _)),
      (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hsmul
    exact mat_eq_mul_quasiDetLast'
      (halfBandRowBlock_todaOmega₁_cgu_full ht₁ hC hqdHat hdeg₁ hpts hpoised) hsmul
  exact ⟨hcle, fun x hx ↦ by rw [← hcle x, inv_smul_smul₀ (mt mem_zeroLocus_iff.mpr hx)]⟩

/-- Unreduced quasideterminantal Toda CGU formula for the perturbed quasi-tau block `Ĥ_{[k]}(t)`. -/
theorem toda_cgu_todaH_full : todaH GHat t₁ t₂ k k = evalSpectral Q₁ k (k + m₁) *
    quasiDetLast (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts)
      (halfBandColBlock (todaGeronimusR G GCheck t₁ t₂) 0 (k + m₁) k)
      (todaCGUFullRow G GCheck t₁ t₂ m₁ k pts) (todaGeronimusR G GCheck t₁ t₂ (k + m₁) k) := by
  have hd := (todaOmega₁_mul_todaGeronimusR G hC hqdHat).2.2 k
  rw [banded_mul_eq_halfBandRowBlock_add' (fun _ ↦ todaOmega₁_eq_zero_of_gt G GHat t₁ t₂ hdeg₁)
    (fun _ hr ↦ absurd hr (Nat.not_lt_zero _)),
    (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hd
  exact mat_eq_mul_quasiDetLast'
    (halfBandRowBlock_todaOmega₁_cgu_full ht₁ hC hqdHat hdeg₁ hpts hpoised) hd.symm

end TodaCGUUnreduced

section TodaCGUReduced
variable {Q₁ Q₂ : MvPolynomial (Fin D) ℂ} {G GCheck GHat : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
  {m₁ m₂ k : ℕ} {M : HalfBandIdx D (k - m₂) k → TruncIdx D k}
  {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
  (ht₁ : IsEntireTime t₁)
  (hLS : IsTodaLinearSpectral Q₁ Q₂ (todaGram G t₁ t₂) (todaGram GHat t₁ t₂))
  (hC : IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂))
  (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
  (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂))
  (hdeg₁ : Q₁.totalDegree ≤ m₁) (hdeg₂ : Q₂.totalDegree ≤ m₂)
  (hpts : ∀ j, pts j ∈ zeroLocus Q₁)
  (hpoised : IsTodaPoisedReduced G GCheck t₁ t₂ m₁ m₂ k M pts)
include ht₁ hLS hC hqd hqdHat hdeg₁ hdeg₂ hpts hpoised

/-- Reduced Toda resolvent row-band equation expressing `(ω₁(t))_{[k],[k-m₂..k+m₁-1]}` via the
inverse of `todaCGURedSub`. -/
theorem halfBandRowBlock_todaOmega₁_cgu_reduced :
    halfBandRowBlock (todaOmega₁ G GHat t₁ t₂ Q₁) (k - m₂) (k + m₁) k =
      -evalSpectral Q₁ k (k + m₁) * todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts *
        (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)⁻¹ := by
  have hb := (isBanded_todaOmega hLS hqd hqdHat hdeg₁ hdeg₂).1
  rw [← (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1]
  exact halfBandRowBlock_eq_neg_mul_cguBandSub_inv (hb.1 k) (low_vanish_of_isBanded' hb)
    (fun l hl ↦ (todaOmega₁_mul_todaGeronimusR G hC hqdHat).2.1 k l hl)
    (fun j ↦ by rw [(todaOmega₁_mulVec_baker₁ G GHat ht₁ t₂ Q₁ (pts j)).2 (hpts j)]; rfl) hpoised

/-- Reduced quasideterminantal Toda CGU formula for the perturbed first Baker function
`Ψ̂_{1,[k]}(t, x)`, in both polynomial-cleared and divided forms. -/
theorem toda_cgu_baker₁_reduced :
    (∀ x : Fin D → ℂ, eval x Q₁ • colMat (baker₁ GHat t₁ t₂ x k) =
      evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
          (colMat ((baker₁ G t₁ t₂ x).halfBand (k - m₂) (k + m₁)))
          (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts) (colMat (baker₁ G t₁ t₂ x (k + m₁)))) ∧
    ∀ x : Fin D → ℂ, x ∉ zeroLocus Q₁ → colMat (baker₁ GHat t₁ t₂ x k) =
      (eval x Q₁)⁻¹ • (evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
          (colMat ((baker₁ G t₁ t₂ x).halfBand (k - m₂) (k + m₁)))
          (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts) (colMat (baker₁ G t₁ t₂ x (k + m₁)))) := by
  have hb := (isBanded_todaOmega hLS hqd hqdHat hdeg₁ hdeg₂).1
  have hcle (x : Fin D → ℂ) : eval x Q₁ • colMat (baker₁ GHat t₁ t₂ x k) =
      evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
          (colMat ((baker₁ G t₁ t₂ x).halfBand (k - m₂) (k + m₁)))
          (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts) (colMat (baker₁ G t₁ t₂ x (k + m₁))) := by
    have hsmul : eval x Q₁ • colMat (baker₁ GHat t₁ t₂ x k) =
        colMat ((todaOmega₁ G GHat t₁ t₂ Q₁).mulVec (baker₁ G t₁ t₂ x) k) := by
      rw [(todaOmega₁_mulVec_baker₁ G GHat ht₁ t₂ Q₁ x).1]
      exact Matrix.ext fun _ u₀ ↦ by cases u₀; rfl
    rw [banded_colMat_mulVec_eq_halfBandRowBlock_add (hb.1 k) (low_vanish_of_isBanded' hb),
      (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hsmul
    exact mat_eq_mul_quasiDetLast'
      (halfBandRowBlock_todaOmega₁_cgu_reduced ht₁ hLS hC hqd hqdHat hdeg₁ hdeg₂ hpts hpoised) hsmul
  exact ⟨hcle, fun x hx ↦ by rw [← hcle x, inv_smul_smul₀ (mt mem_zeroLocus_iff.mpr hx)]⟩

/-- Reduced quasideterminantal Toda CGU formula for the perturbed quasi-tau block `Ĥ_{[k]}(t)`
with last column from `R(t)`. -/
theorem toda_cgu_todaH_reduced : todaH GHat t₁ t₂ k k = evalSpectral Q₁ k (k + m₁) *
    quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
      (halfBandColBlock (todaGeronimusR G GCheck t₁ t₂) (k - m₂) (k + m₁) k)
      (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts) (todaGeronimusR G GCheck t₁ t₂ (k + m₁) k) := by
  have hb := (isBanded_todaOmega hLS hqd hqdHat hdeg₁ hdeg₂).1
  have hd := (todaOmega₁_mul_todaGeronimusR G hC hqdHat).2.2 k
  rw [banded_mul_eq_halfBandRowBlock_add' (hb.1 k) (low_vanish_of_isBanded' hb),
    (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hd
  exact mat_eq_mul_quasiDetLast'
    (halfBandRowBlock_todaOmega₁_cgu_reduced ht₁ hLS hC hqd hqdHat hdeg₁ hdeg₂ hpts hpoised)
    hd.symm

/-- Reduced quasideterminantal Toda CGU formula (`m₂ ≤ k`) for
`Ĥ_{[k]}(t) ((Q₂(Λ))_{[k - m₂],[k]})ᵀ`, with bottom-right block `0` whenever `1 ≤ m₁ + m₂`. -/
theorem toda_cgu_todaH_mul_evalSpectral_reduced (hm₂k : m₂ ≤ k) :
    todaH GHat t₁ t₂ k k * (evalSpectral Q₂ (k - m₂) k)ᵀ = evalSpectral Q₁ k (k + m₁) *
        quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
          (halfBandColBlock (todaH G t₁ t₂) (k - m₂) (k + m₁) (k - m₂))
          (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts) (todaH G t₁ t₂ (k + m₁) (k - m₂)) ∧
      (1 ≤ m₁ + m₂ → todaH GHat t₁ t₂ k k * (evalSpectral Q₂ (k - m₂) k)ᵀ =
        evalSpectral Q₁ k (k + m₁) *
          quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
            (halfBandColBlock (todaH G t₁ t₂) (k - m₂) (k + m₁) (k - m₂))
            (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts) 0) := by
  have hb := (isBanded_todaOmega hLS hqd hqdHat hdeg₁ hdeg₂).1
  have hsub := (todaOmega₁_top_subdiag hLS hqd hqdHat hdeg₂ (k - m₂)).1
  rw [Nat.sub_add_cancel hm₂k] at hsub
  have hd : (todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaH G t₁ t₂) k (k - m₂) =
      todaH GHat t₁ t₂ k k * (evalSpectral Q₂ (k - m₂) k)ᵀ := by
    rw [mul_of_isBlockDiag_right _ (isBlockDiag_todaH G t₁ t₂), hsub,
      Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_det_todaH hqd (k - m₂))]
  rw [banded_mul_eq_halfBandRowBlock_add' (hb.1 k) (low_vanish_of_isBanded' hb),
    (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hd
  have hgen := mat_eq_mul_quasiDetLast'
    (halfBandRowBlock_todaOmega₁_cgu_reduced ht₁ hLS hC hqd hqdHat hdeg₁ hdeg₂ hpts hpoised)
    hd.symm
  exact ⟨hgen, fun _ ↦ by rwa [(isBlockDiag_todaH G t₁ t₂) (k + m₁) (k - m₂) (by omega)] at hgen⟩

end TodaCGUReduced

/-! ### Subsection 4.5.5: Transformed second Baker function and transpose duality -/

/-- Representation `Ψ̂₂(t, z) = (ω₁(t) R(t) (W₂^{(0)}(t₂))ᵀ) χ*(z)` of the perturbed second Baker
function via `ω₁(t) R(t) = S̃₂_hat(t)`. -/
theorem baker₂_hat_eq_todaOmega₁_mul_todaGeronimusR {Q₁ : MvPolynomial (Fin D) ℂ}
    (G : GradedBlockMat D ℂ) {GCheck GHat : GradedBlockMat D ℂ} {t₁ t₂ : TimeSeq D}
    (hC : IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂))
    (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂)) (z : Fin D → ℂ) :
    baker₂ GHat t₁ t₂ z =
      (((todaOmega₁ G GHat t₁ t₂ Q₁).mul (todaGeronimusR G GCheck t₁ t₂)).mul
        (vacuumWave t₂).transpose).tsumVec (monomialStarVec z) := by
  rw [baker₂_def, waveMat₂_def, (todaOmega₁_mul_todaGeronimusR G hC hqdHat).1]

private theorem card_gradeIdx_le_pow {m : ℕ} : Fintype.card (GradeIdx D m) ≤ (m + 1) ^ D := by
  let emb : GradeIdx D m ↪ (Fin D → Fin (m + 1)) :=
    ⟨fun α i ↦ ⟨α.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans α.sum_val.le)⟩,
     fun α β h ↦ GradeIdx.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))⟩
  simpa using Fintype.card_le_of_injective emb emb.injective

private theorem summable_succ_pow_mul_geometric {d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℕ ↦ ((m + 1 : ℝ) ^ d) * q ^ m := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg hq0])
  by_cases hq : q = 0
  · subst hq; exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      simp [zero_pow (Finset.mem_singleton.not.mp hm)]
  · have hshift : (fun m : ℕ ↦ ((m + 1 : ℝ) ^ d) * q ^ m) =
        fun m : ℕ ↦ q⁻¹ * (((m + 1 : ℕ) : ℝ) ^ d * q ^ (m + 1)) := funext fun m ↦ by
      push_cast; rw [pow_succ]; field_simp [hq]
    rw [hshift]; exact (hs.comp_injective Nat.succ_injective).mul_left q⁻¹

private theorem todaGeronimusR_mul_vacuumWave_transpose_summable (G : GradedBlockMat D ℂ)
    {GCheck : GradedBlockMat D ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hb : ∀ k l α β, ‖GCheck k l α β‖ ≤ C * R ^ (k + l))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    (∀ r l α β, Summable fun m : ℕ ↦
      (todaGeronimusR G GCheck t₁ t₂ r m * (vacuumWave t₂).transpose m l) α β) ∧
    ∀ (z : Fin D → ℂ), (∀ i : Fin D, R < ‖z i‖) → ∀ (r : ℕ) (γ : GradeIdx D r),
      Summable fun m : ℕ ↦ ∑ β : GradeIdx D m,
        ((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose) r m γ β *
          monomialStarVec z m β := by
  obtain ⟨Cg, Rg, hCg, hRg, hbg⟩ := (isExpBoundedMat_todaGram ⟨C, R, hC, hR, hb⟩ ht₁ ht₂).transpose
  have hS₁ := (isLowerUnitriangular_todaS₁ G t₁ t₂).1
  have hsum_Gt : ∀ p l α β,
      Summable fun m : ℕ ↦ (todaGram GCheck t₁ t₂ p m * (vacuumWave t₂).transpose m l) α β :=
    fun p l α β ↦ (Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hCg hRg hbg
      (fun _ ↦ le_rfl) (ht₂ Rg (by linarith)) l p).1 β) α).congr fun m ↦ by
        simpa [GradedBlockMat.transpose_apply] using (congrFun (congrFun (Matrix.transpose_mul
          (todaGram GCheck t₁ t₂ p m) ((vacuumWave t₂).transpose m l)) β) α).symm
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht₁
  have hcancel : (todaGram GCheck t₁ t₂).mul (vacuumWave t₂).transpose =
      (vacuumWave t₁).mul GCheck := by
    have htr : ((todaGram GCheck t₁ t₂).mul (vacuumWave t₂).transpose).transpose =
        ((vacuumWave t₁).mul GCheck).transpose := by
      rw [todaGram_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul,
        GradedBlockMat.transpose_transpose, GradedBlockMat.transpose_transpose,
        vacuumWave_mul_assoc_expBounded (IsExpBoundedMat.transpose ⟨C₁, R, hC₁, hR, hb₁⟩)
          ht₂ ht₂.neg, add_neg_cancel, vacuumWave_zero, GradedBlockMat.one_mul]
    rw [← GradedBlockMat.transpose_transpose
      ((todaGram GCheck t₁ t₂).mul (vacuumWave t₂).transpose),
      htr, GradedBlockMat.transpose_transpose]
  have hsum_R : ∀ r l α β, Summable fun m : ℕ ↦
      (todaGeronimusR G GCheck t₁ t₂ r m * (vacuumWave t₂).transpose m l) α β := fun r l α β ↦ by
    have heq : (fun m : ℕ ↦
        (todaGeronimusR G GCheck t₁ t₂ r m * (vacuumWave t₂).transpose m l) α β) =
        fun m : ℕ ↦ ∑ p ∈ Finset.range (r + 1), ∑ δ : GradeIdx D p, todaS₁ G t₁ t₂ r p α δ *
          (todaGram GCheck t₁ t₂ p m * (vacuumWave t₂).transpose m l) δ β := funext fun m ↦ by
      rw [todaGeronimusR_def, mul_apply_of_isLowerTriangular_left hS₁, Matrix.sum_mul,
        Matrix.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [heq]; exact summable_sum fun p _ ↦ summable_sum fun δ _ ↦ (hsum_Gt p l δ β).mul_left _
  have hRW : (todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose =
      (todaS₁ G t₁ t₂).mul ((vacuumWave t₁).mul GCheck) := by
    rw [todaGeronimusR_def, mul_assoc_of_isRowFinite_summable hS₁.isRowFinite hsum_Gt, hcancel]
  refine ⟨hsum_R, fun z hz r γ ↦ ?_⟩; rw [hRW]
  by_cases hD : D = 0
  · subst hD; refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
    have hm0 : m ≠ 0 := Finset.mem_singleton.not.mp hm
    have _ : IsEmpty (GradeIdx 0 m) := ⟨fun β ↦ hm0 (by simpa using β.sum_val.symm)⟩; simp
  · have hne : (Finset.univ : Finset (Fin D)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hD⟩⟩
    let q : ℝ := Finset.univ.sup' hne (fun i : Fin D ↦ R / ‖z i‖)
    have hR0 : 0 ≤ R := by linarith
    have hz_pos (i : Fin D) : 0 < ‖z i‖ := lt_of_le_of_lt (by linarith) (hz i)
    have hq0 : 0 ≤ q := le_trans (div_nonneg hR0 (hz_pos ⟨0, Nat.pos_of_ne_zero hD⟩).le)
      (Finset.le_sup' (fun i : Fin D ↦ R / ‖z i‖) (Finset.mem_univ _))
    have hq1 : q < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (div_lt_one (hz_pos i)).mpr (hz i)
    let Cr : ℝ := ∑ p ∈ Finset.range (r + 1), ∑ δ : GradeIdx D p,
      ‖todaS₁ G t₁ t₂ r p γ δ‖ * C₁ * R ^ p
    have hCr : 0 ≤ Cr := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    let Pz : ℝ := ∏ i : Fin D, ‖z i‖⁻¹
    have hPz : 0 ≤ Pz := Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
    refine Summable.of_norm_bounded
      ((summable_succ_pow_mul_geometric (d := D) hq0 hq1).mul_left (Cr * Pz)) fun m ↦ ?_
    have hM_bound (β : GradeIdx D m) :
        ‖((todaS₁ G t₁ t₂).mul ((vacuumWave t₁).mul GCheck)) r m γ β‖ ≤ Cr * R ^ m := by
      rw [mul_apply_of_isLowerTriangular_left hS₁, Matrix.sum_apply]
      calc ‖∑ p ∈ Finset.range (r + 1),
              (todaS₁ G t₁ t₂ r p * ((vacuumWave t₁).mul GCheck) p m) γ β‖
          ≤ ∑ p ∈ Finset.range (r + 1), ∑ δ : GradeIdx D p,
              ‖todaS₁ G t₁ t₂ r p γ δ‖ * (C₁ * R ^ (p + m)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by
              rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb₁ p m δ β) (norm_nonneg _)))
        _ = Cr * R ^ m := by
            dsimp only [Cr]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
    have hstar_bound (β : GradeIdx D m) : R ^ m * ‖monomialStarVec z m β‖ ≤ Pz * q ^ m := by
      have hpowR : (∏ i : Fin D, R ^ β.val i) = R ^ m := by
        rw [Finset.prod_pow_eq_pow_sum, β.sum_val]
      have hpowq : (∏ i : Fin D, q ^ β.val i) = q ^ m := by
        rw [Finset.prod_pow_eq_pow_sum, β.sum_val]
      have hms : ‖monomialStarVec z m β‖ = Pz * ∏ i : Fin D, ‖z i‖⁻¹ ^ β.val i := by
        change ‖(∏ i : Fin D, (z i)⁻¹) * monomialEvalVec (fun i ↦ (z i)⁻¹) m β‖ = _
        rw [norm_mul, monomialEvalVec_eq_prod, norm_prod, norm_prod]
        simp_rw [norm_pow, norm_inv]; rfl
      rw [hms, ← mul_assoc, mul_comm (R ^ m) Pz, mul_assoc, ← hpowR, ← Finset.prod_mul_distrib,
        ← hpowq]
      gcongr with i
      rw [← mul_pow, ← div_eq_mul_inv]
      exact pow_le_pow_left₀ (div_nonneg hR0 (norm_nonneg _))
        (Finset.le_sup' (fun j : Fin D ↦ R / ‖z j‖) (Finset.mem_univ i)) _
    have hcard : (Fintype.card (GradeIdx D m) : ℝ) ≤ (m + 1 : ℝ) ^ D :=
      by exact_mod_cast card_gradeIdx_le_pow
    calc ‖∑ β : GradeIdx D m,
            ((todaS₁ G t₁ t₂).mul ((vacuumWave t₁).mul GCheck)) r m γ β * monomialStarVec z m β‖
        ≤ ∑ _ : GradeIdx D m, Cr * Pz * q ^ m :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ by
            rw [norm_mul]
            calc ‖((todaS₁ G t₁ t₂).mul ((vacuumWave t₁).mul GCheck)) r m γ β‖ *
                    ‖monomialStarVec z m β‖
                ≤ (Cr * R ^ m) * ‖monomialStarVec z m β‖ :=
                  mul_le_mul_of_nonneg_right (hM_bound β) (norm_nonneg _)
              _ = Cr * (R ^ m * ‖monomialStarVec z m β‖) := mul_assoc _ _ _
              _ ≤ Cr * (Pz * q ^ m) := mul_le_mul_of_nonneg_left (hstar_bound β) hCr
              _ = Cr * Pz * q ^ m := (mul_assoc _ _ _).symm)
      _ = (Fintype.card (GradeIdx D m) : ℝ) * (Cr * Pz * q ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℝ) ^ D) * (Cr * Pz * q ^ m) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Cr * Pz * (((m + 1 : ℝ) ^ D) * q ^ m) := by ring

private theorem rowFinite_mul_tsumVec {A M : GradedBlockMat D ℂ} (hA : A.IsRowFinite)
    {v : GradedBlockVec D ℂ}
    (hsum : ∀ (r : ℕ) (γ : GradeIdx D r),
      Summable fun m : ℕ ↦ ∑ β : GradeIdx D m, M r m γ β * v m β) :
    (A.mul M).tsumVec v = A.mulVec (M.tsumVec v) :=
  GradedBlockVec.ext fun k α ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [GradedBlockMat.tsumVec_apply, mulVec_apply_eq_sum_of_row_vanish A _ hN]
    have hterm (m : ℕ) : (∑ β : GradeIdx D m, (A.mul M) k m α β * v m β) =
        ∑ r ∈ Finset.range N, ∑ γ : GradeIdx D r,
          A k r α γ * (∑ β : GradeIdx D m, M r m γ β * v m β) := by
      simp_rw [mul_apply_eq_sum_of_row_vanish A M hN, Matrix.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ mul_assoc _ _ _
    simp_rw [hterm, smul_eq_mul, GradedBlockMat.tsumVec_apply]
    rw [Summable.tsum_finsetSum fun r _ ↦ summable_sum fun γ _ ↦ (hsum r γ).mul_left _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Summable.tsum_finsetSum fun γ _ ↦ (hsum r γ).mul_left _]
    exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left

/-- Unreduced quasideterminantal Toda CGU formula for the perturbed second Baker function
`Ψ̂_{2,[k]}(t, z)` on the exterior polydisk `∀ i, R < ‖z i‖`. -/
theorem toda_cgu_baker₂_full {Q₁ : MvPolynomial (Fin D) ℂ} {G GCheck GHat : GradedBlockMat D ℂ}
    {C R : ℝ} (hC_nn : 0 ≤ C) (hR : 1 ≤ R)
    (hb : ∀ p q α β, ‖GCheck p q α β‖ ≤ C * R ^ (p + q))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hChrist : IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂))
    (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂))
    {m₁ k : ℕ} {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hdeg₁ : Q₁.totalDegree ≤ m₁) (hpts : ∀ j, pts j ∈ zeroLocus Q₁)
    (hpoised : IsTodaPoisedFull G GCheck t₁ t₂ m₁ k pts)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, R < ‖z i‖) :
    colMat (baker₂ GHat t₁ t₂ z k) = evalSpectral Q₁ k (k + m₁) *
      quasiDetLast (todaCGUFullSub G GCheck t₁ t₂ m₁ k pts)
        (colMat ((((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
          (monomialStarVec z)).halfBand 0 (k + m₁)))
        (todaCGUFullRow G GCheck t₁ t₂ m₁ k pts)
        (colMat (((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
          (monomialStarVec z) (k + m₁))) := by
  obtain ⟨hsum_R, hsum_z⟩ := todaGeronimusR_mul_vacuumWave_transpose_summable G hC_nn hR hb ht₁ ht₂
  have hb₂ : baker₂ GHat t₁ t₂ z = (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec
      (((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
        (monomialStarVec z)) := by
    rw [baker₂_hat_eq_todaOmega₁_mul_todaGeronimusR G hChrist hqdHat z,
      mul_assoc_of_isRowFinite_summable (isRowFinite_todaOmega₁ G GHat t₁ t₂ Q₁) hsum_R,
      rowFinite_mul_tsumVec (isRowFinite_todaOmega₁ G GHat t₁ t₂ Q₁) (hsum_z z hz)]
  have hcol := congrArg (fun V : GradedBlockVec D ℂ ↦ colMat (V k)) hb₂
  rw [banded_colMat_mulVec_eq_halfBandRowBlock_add
    (fun _ ↦ todaOmega₁_eq_zero_of_gt G GHat t₁ t₂ hdeg₁)
    (fun _ hr ↦ absurd hr (Nat.not_lt_zero _)),
    (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hcol
  exact mat_eq_mul_quasiDetLast'
    (halfBandRowBlock_todaOmega₁_cgu_full ht₁ hChrist hqdHat hdeg₁ hpts hpoised) hcol

/-- Reduced quasideterminantal Toda CGU formula for the perturbed second Baker function
`Ψ̂_{2,[k]}(t, z)` on the exterior polydisk `∀ i, R < ‖z i‖`. -/
theorem toda_cgu_baker₂_reduced {Q₁ Q₂ : MvPolynomial (Fin D) ℂ}
    {G GCheck GHat : GradedBlockMat D ℂ} {C R : ℝ} (hC_nn : 0 ≤ C) (hR : 1 ≤ R)
    (hb : ∀ p q α β, ‖GCheck p q α β‖ ≤ C * R ^ (p + q))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hLS : IsTodaLinearSpectral Q₁ Q₂ (todaGram G t₁ t₂) (todaGram GHat t₁ t₂))
    (hChrist : IsTodaChristoffel Q₁ (todaGram GCheck t₁ t₂) (todaGram GHat t₁ t₂))
    (hqd : IsQuasiDefiniteMat (todaGram G t₁ t₂))
    (hqdHat : IsQuasiDefiniteMat (todaGram GHat t₁ t₂))
    {m₁ m₂ k : ℕ} {M : HalfBandIdx D (k - m₂) k → TruncIdx D k}
    {pts : HalfBandIdx D k (k + m₁) → Fin D → ℂ}
    (hdeg₁ : Q₁.totalDegree ≤ m₁) (hdeg₂ : Q₂.totalDegree ≤ m₂)
    (hpts : ∀ j, pts j ∈ zeroLocus Q₁)
    (hpoised : IsTodaPoisedReduced G GCheck t₁ t₂ m₁ m₂ k M pts)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, R < ‖z i‖) :
    colMat (baker₂ GHat t₁ t₂ z k) = evalSpectral Q₁ k (k + m₁) *
      quasiDetLast (todaCGURedSub G GCheck t₁ t₂ m₁ m₂ k M pts)
        (colMat ((((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
          (monomialStarVec z)).halfBand (k - m₂) (k + m₁)))
        (todaCGURedRow G GCheck t₁ t₂ m₁ m₂ k M pts)
        (colMat (((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
          (monomialStarVec z) (k + m₁))) := by
  have hband := (isBanded_todaOmega hLS hqd hqdHat hdeg₁ hdeg₂).1
  obtain ⟨hsum_R, hsum_z⟩ := todaGeronimusR_mul_vacuumWave_transpose_summable G hC_nn hR hb ht₁ ht₂
  have hb₂ : baker₂ GHat t₁ t₂ z = (todaOmega₁ G GHat t₁ t₂ Q₁).mulVec
      (((todaGeronimusR G GCheck t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
        (monomialStarVec z)) := by
    rw [baker₂_hat_eq_todaOmega₁_mul_todaGeronimusR G hChrist hqdHat z,
      mul_assoc_of_isRowFinite_summable (isRowFinite_todaOmega₁ G GHat t₁ t₂ Q₁) hsum_R,
      rowFinite_mul_tsumVec (isRowFinite_todaOmega₁ G GHat t₁ t₂ Q₁) (hsum_z z hz)]
  have hcol := congrArg (fun V : GradedBlockVec D ℂ ↦ colMat (V k)) hb₂
  rw [banded_colMat_mulVec_eq_halfBandRowBlock_add (hband.1 k) (low_vanish_of_isBanded' hband),
    (todaOmega₁_top_superdiag G GHat t₁ t₂ hdeg₁ k).1] at hcol
  exact mat_eq_mul_quasiDetLast'
    (halfBandRowBlock_todaOmega₁_cgu_reduced ht₁ hLS hChrist hqd hqdHat hdeg₁ hdeg₂ hpts hpoised)
    hcol

/-- Additive decomposition of the second-Baker CGU replacement column vector
`((R(t) (W₂^{(0)}(t₂))ᵀ) χ*(z))` for a Geronimus perturbation `Ǧ = G₀ + momentMat v` on the
exterior polydisk `∀ i, R < ‖z i‖`. -/
theorem todaGeronimusR_mul_vacuumWave_tsumVec_add_momentMat (G : GradedBlockMat D ℂ)
    {G₀ : GradedBlockMat D ℂ} {v : MomentFunctional D} {C₀ Cv R : ℝ}
    (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv) (hR : 1 ≤ R)
    (hb₀ : ∀ p q α β, ‖G₀ p q α β‖ ≤ C₀ * R ^ (p + q))
    (hbv : ∀ p q α β, ‖momentMat v p q α β‖ ≤ Cv * R ^ (p + q))
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    {z : Fin D → ℂ} (hz : ∀ i : Fin D, R < ‖z i‖) :
    (((todaGeronimusR G (G₀ + momentMat v) t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
        (monomialStarVec z)) =
      (((todaGeronimusR G G₀ t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec (monomialStarVec z)) +
        (((todaGeronimusR G (momentMat v) t₁ t₂).mul (vacuumWave t₂).transpose).tsumVec
          (monomialStarVec z)) := by
  obtain ⟨hsR₀, hsz₀⟩ := todaGeronimusR_mul_vacuumWave_transpose_summable G hC₀ hR hb₀ ht₁ ht₂
  obtain ⟨hsRv, hszv⟩ := todaGeronimusR_mul_vacuumWave_transpose_summable G hCv hR hbv ht₁ ht₂
  have hmul : (todaGeronimusR G (G₀ + momentMat v) t₁ t₂).mul (vacuumWave t₂).transpose =
      (todaGeronimusR G G₀ t₁ t₂).mul (vacuumWave t₂).transpose +
        (todaGeronimusR G (momentMat v) t₁ t₂).mul (vacuumWave t₂).transpose :=
    GradedBlockMat.ext fun r l ↦ by
      have hs₀ : Summable fun m : ℕ ↦
          todaGeronimusR G G₀ t₁ t₂ r m * (vacuumWave t₂).transpose m l :=
        Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ hsR₀ r l α β
      have hsv : Summable fun m : ℕ ↦
          todaGeronimusR G (momentMat v) t₁ t₂ r m * (vacuumWave t₂).transpose m l :=
        Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ hsRv r l α β
      rw [todaGeronimusR_add G ⟨C₀, R, hC₀, hR, hb₀⟩ ⟨Cv, R, hCv, hR, hbv⟩ ht₁ ht₂,
        GradedBlockMat.add_apply, GradedBlockMat.mul_def, GradedBlockMat.mul_def,
        GradedBlockMat.mul_def, ← hs₀.tsum_add hsv]
      exact tsum_congr fun _ ↦ by rw [GradedBlockMat.add_apply, Matrix.add_mul]
  refine GradedBlockVec.ext fun r γ ↦ ?_
  rw [hmul, GradedBlockVec.add_apply, GradedBlockMat.tsumVec_apply, GradedBlockMat.tsumVec_apply,
    GradedBlockMat.tsumVec_apply, ← (hsz₀ z hz r γ).tsum_add (hszv z hz r γ)]
  refine tsum_congr fun _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [GradedBlockMat.add_apply, Matrix.add_apply, add_mul]

/-- Equivalence between the opposite-sided spectral relation `Q₂(Λ) Ĝ = G Q₁(Λ)ᵀ` and the
standard Toda linear spectral transformation `IsTodaLinearSpectral Q₁ Q₂ Gᵀ Ĝᵀ` on transposed
matrices. -/
theorem evalSpectral_mul_eq_iff_isTodaLinearSpectral_transpose
    (Q₁ Q₂ : MvPolynomial (Fin D) ℂ) (G GHat : GradedBlockMat D ℂ) :
    (evalSpectral Q₂).mul GHat = G.mul (evalSpectral Q₁).transpose ↔
      IsTodaLinearSpectral Q₁ Q₂ G.transpose GHat.transpose := by
  have h1 : GHat.transpose.mul (evalSpectral Q₂).transpose =
      ((evalSpectral Q₂).mul GHat).transpose := (GradedBlockMat.transpose_mul _ _).symm
  have h2 : (evalSpectral Q₁).mul G.transpose = (G.mul (evalSpectral Q₁).transpose).transpose := by
    rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  rw [isTodaLinearSpectral_iff, h1, h2]
  exact ⟨fun h ↦ congrArg GradedBlockMat.transpose h, fun h ↦ by
    have htr := congrArg GradedBlockMat.transpose h
    rwa [GradedBlockMat.transpose_transpose, GradedBlockMat.transpose_transpose] at htr⟩

private theorem gaussBorelH_transpose_eq (A : GradedBlockMat D ℂ) :
    gaussBorelH A.transpose = (gaussBorelH A).transpose :=
  GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl
      rw [GradedBlockMat.transpose_apply, gaussBorelH_diag, gaussBorelH_diag,
        quasiDetLast_eq_sub_mul, quasiDetLast_eq_sub_mul, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_mul, GradedBlockMat.transpose_colBlock,
        GradedBlockMat.transpose_rowBlock, GradedBlockMat.trunc_transpose,
        Matrix.transpose_nonsing_inv, GradedBlockMat.transpose_apply, Matrix.mul_assoc]
    · rw [GradedBlockMat.transpose_apply, isBlockDiag_gaussBorelH A.transpose k l hkl,
        isBlockDiag_gaussBorelH A l k (Ne.symm hkl), Matrix.transpose_zero]

/-- Gauss–Borel and biorthogonal-polynomial transpose dictionary exchanging `(S₁, H, S₂, P₁, P₂)`
of `G` at `(t₁, t₂)` with `(S₂, Hᵀ, S₁, P₂, P₁)` of `Gᵀ` at `(-t₂, -t₁)`. -/
theorem todaGaussBorel_transpose {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    todaS₁ G.transpose (-t₂) (-t₁) = todaS₂ G t₁ t₂ ∧
      todaH G.transpose (-t₂) (-t₁) = (todaH G t₁ t₂).transpose ∧
      todaS₂ G.transpose (-t₂) (-t₁) = todaS₁ G t₁ t₂ ∧
      todaPoly₁ G.transpose (-t₂) (-t₁) = todaPoly₂ G t₁ t₂ ∧
      todaPoly₂ G.transpose (-t₂) (-t₁) = todaPoly₁ G t₁ t₂ := by
  have hS₁ : todaS₁ G.transpose (-t₂) (-t₁) = todaS₂ G t₁ t₂ := by
    rw [todaS₁_def, ← todaGram_transpose hG ht₁ ht₂]; rfl
  have hH : todaH G.transpose (-t₂) (-t₁) = (todaH G t₁ t₂).transpose := by
    rw [todaH_def, ← todaGram_transpose hG ht₁ ht₂, gaussBorelH_transpose_eq, todaH_def]
  have hS₂ : todaS₂ G.transpose (-t₂) (-t₁) = todaS₁ G t₁ t₂ := by
    change gaussBorelS₁ (todaGram G.transpose (-t₂) (-t₁)).transpose = gaussBorelS₁ _
    rw [← todaGram_transpose hG ht₁ ht₂, GradedBlockMat.transpose_transpose]
  exact ⟨hS₁, hH, hS₂, by rw [todaPoly₁_def, hS₁, todaPoly₂_def],
    by rw [todaPoly₂_def, hS₂, todaPoly₁_def]⟩

end Papers.arxiv_1511_09129
