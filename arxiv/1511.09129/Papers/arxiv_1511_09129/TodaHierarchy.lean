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

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finsupp.Interval
public import Papers.arxiv_1511_09129.SpectralJacobi

/-!
# Non-Standard Gram Bilinear Forms and Toda Flow Foundations

This module formalizes Subsection 4.1 and the Gauss–Borel flow foundations of Subsection 4.2 of
Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for multivariate orthogonal
polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`), under standard Lean
axioms; downstream wave, smoothness, Sato–Wilson, Baker, evolution, KP, reduction, spectral, and
bilinear theorems live in `TodaWave` through `TodaBilinear`.

## Main declarations

* `gramBilinear`, `gramMatVec`, `gramVecPoly`, `gramPolyVec`, `GradedBlockMat.tsumVec`,
  `gramSeries`, `gramVecSeries`, `gramSeriesVec`, `gramMatVec_action_vec`,
  `evalSpectral_mul_eq_gramMatVec`, `mul_evalSpectral_transpose_eq_gramMatVec`: non-standard Gram
  bilinear forms on polynomials and power series, action compatibility, and `Q(Λ)` shifts.
* `TimeSeq`, `shiftMat`, `genCoeff`, `waveCoeff`, `vacuumWave`, `IsEntireTime`, `evalTimeSeries`,
  `IsExpBoundedMat`, `pderivTime₁`, `pderivTime₂`, `pderivBlockMat₁`, `pderivBlockMat₂`,
  `pderivBlockVec₁`, `pderivBlockVec₂`, `todaGram`, `todaGram_transpose`, `todaGram_add`:
  vacuum wave matrices, genuine complex `deriv` time flows, exponential row-sum bounds, and
  Fubini associativity/transpose/semigroup laws for `G(t)`.

## Source correspondence

* `main.tex`, Subsections 4.1–4.2 (lines 1888–1966): Definitions
  4.1–4.2 and Propositions 4.1–4.2, together with vacuum wave matrices and `G(t)` flows.

## Formalization Notes

None in this module (see `Papers/arxiv-1511.09129/README.md` for paper-wide notes).
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-! ### Subsection 4.1: Non-standard Gram bilinear forms and analytic vector actions -/

/-- Non-standard Gram bilinear form `⟨P, Q⟩_G = ∑_{α, β} P_α G_{α,β} Q_β` on `ℂ[x_1, …, x_D]`. -/
noncomputable def gramBilinear {D : ℕ} (G : GradedBlockMat D ℂ)
    (P Q : MvPolynomial (Fin D) ℂ) : ℂ :=
  ∑ α ∈ P.support, ∑ β ∈ Q.support,
    P.coeff α * G α.degree β.degree ⟨α, (Finsupp.degree_eq_sum α).symm⟩
      ⟨β, (Finsupp.degree_eq_sum β).symm⟩ * Q.coeff β

theorem gramBilinear_def {D : ℕ} (G : GradedBlockMat D ℂ) (P Q : MvPolynomial (Fin D) ℂ) :
    gramBilinear G P Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
      P.coeff α * G α.degree β.degree ⟨α, (Finsupp.degree_eq_sum α).symm⟩
        ⟨β, (Finsupp.degree_eq_sum β).symm⟩ * Q.coeff β := rfl

private theorem gramBilinear_monomial {D : ℕ} (G : GradedBlockMat D ℂ) (α β : Fin D →₀ ℕ)
    (c d : ℂ) :
    gramBilinear G (MvPolynomial.monomial α c) (MvPolynomial.monomial β d) =
      c * G α.degree β.degree ⟨α, (Finsupp.degree_eq_sum α).symm⟩
        ⟨β, (Finsupp.degree_eq_sum β).symm⟩ * d := by
  classical
  rw [gramBilinear_def, Finset.sum_subset MvPolynomial.support_monomial_subset fun γ _ h ↦ by
    rw [MvPolynomial.notMem_support_iff.mp h]; simp]
  rw [Finset.sum_singleton, Finset.sum_subset MvPolynomial.support_monomial_subset fun δ _ h ↦ by
    rw [MvPolynomial.notMem_support_iff.mp h, mul_zero]]
  simp [MvPolynomial.coeff_monomial]

@[grind =] theorem gramBilinear_monomialPolyVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    gramBilinear G (monomialPolyVec D k α) (monomialPolyVec D l β) = G k l α β := by
  rw [monomialPolyVec_apply, monomialPolyVec_apply, gramBilinear_monomial, one_mul, mul_one]
  rcases α with ⟨αv, hα⟩; rcases β with ⟨βv, hβ⟩
  have hk : αv.degree = k := (Finsupp.degree_eq_sum αv).trans hα
  have hl : βv.degree = l := (Finsupp.degree_eq_sum βv).trans hβ
  subst hk; subst hl; rfl

@[simp] theorem gramBilinear_zero_left {D : ℕ} (G : GradedBlockMat D ℂ)
    (Q : MvPolynomial (Fin D) ℂ) : gramBilinear G 0 Q = 0 := by simp [gramBilinear_def]

@[simp] theorem gramBilinear_zero_right {D : ℕ} (G : GradedBlockMat D ℂ)
    (P : MvPolynomial (Fin D) ℂ) : gramBilinear G P 0 = 0 := by simp [gramBilinear_def]

theorem gramBilinear_transpose {D : ℕ} (G : GradedBlockMat D ℂ)
    (P Q : MvPolynomial (Fin D) ℂ) :
    gramBilinear G.transpose P Q = gramBilinear G Q P := by
  rw [gramBilinear_def, gramBilinear_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  change P.coeff α * G β.degree α.degree ⟨β, (Finsupp.degree_eq_sum β).symm⟩
    ⟨α, (Finsupp.degree_eq_sum α).symm⟩ * Q.coeff β = _; ring

theorem gramBilinear_add_left {D : ℕ} (G : GradedBlockMat D ℂ)
    (P₁ P₂ Q : MvPolynomial (Fin D) ℂ) :
    gramBilinear G (P₁ + P₂) Q = gramBilinear G P₁ Q + gramBilinear G P₂ Q := by
  classical
  let s := P₁.support ∪ P₂.support
  have h0 : ∀ R : MvPolynomial (Fin D) ℂ, R.support ⊆ s →
      gramBilinear G R Q = ∑ α ∈ s, ∑ β ∈ Q.support,
        R.coeff α * G α.degree β.degree ⟨α, (Finsupp.degree_eq_sum α).symm⟩
          ⟨β, (Finsupp.degree_eq_sum β).symm⟩ * Q.coeff β := fun R hR ↦
    Finset.sum_subset hR fun α _ hnot ↦ by rw [MvPolynomial.notMem_support_iff.mp hnot]; simp
  rw [h0 (P₁ + P₂) MvPolynomial.support_add, h0 P₁ Finset.subset_union_left,
    h0 P₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      change (P₁.coeff α + P₂.coeff α) * _ * _ = _; ring

theorem gramBilinear_add_right {D : ℕ} (G : GradedBlockMat D ℂ)
    (P Q₁ Q₂ : MvPolynomial (Fin D) ℂ) :
    gramBilinear G P (Q₁ + Q₂) = gramBilinear G P Q₁ + gramBilinear G P Q₂ := by
  rw [← gramBilinear_transpose, gramBilinear_add_left, gramBilinear_transpose,
    gramBilinear_transpose]

theorem gramBilinear_smul_left {D : ℕ} (G : GradedBlockMat D ℂ) (c : ℂ)
    (P Q : MvPolynomial (Fin D) ℂ) :
    gramBilinear G (c • P) Q = c * gramBilinear G P Q := by
  classical
  rw [gramBilinear_def, gramBilinear_def,
    Finset.sum_subset MvPolynomial.support_smul fun α _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot]; simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

theorem gramBilinear_smul_right {D : ℕ} (G : GradedBlockMat D ℂ) (c : ℂ)
    (P Q : MvPolynomial (Fin D) ℂ) :
    gramBilinear G P (c • Q) = c * gramBilinear G P Q := by
  rw [← gramBilinear_transpose, gramBilinear_smul_left, gramBilinear_transpose]

/-- When `G = momentMat u`, `gramBilinear G P Q` agrees with `u (P * Q)`. -/
theorem gramBilinear_momentMat {D : ℕ} (u : MomentFunctional D)
    (P Q : MvPolynomial (Fin D) ℂ) : gramBilinear (momentMat u) P Q = u (P * Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial β d =>
      let α' : GradeIdx D α.degree := ⟨α, (Finsupp.degree_eq_sum α).symm⟩
      let β' : GradeIdx D β.degree := ⟨β, (Finsupp.degree_eq_sum β).symm⟩
      have hm' : momentMat u α.degree β.degree α' β' = u (MvPolynomial.monomial (α + β) 1) :=
        momentMat_apply u α.degree β.degree α' β'
      have hsmul : MvPolynomial.monomial (α + β) (c * d) =
          (c * d) • MvPolynomial.monomial (α + β) 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [gramBilinear_monomial, MvPolynomial.monomial_mul_monomial, hsmul, map_smul, smul_eq_mul]
      change c * momentMat u α.degree β.degree α' β' * d = c * d * u _
      rw [hm']; ring
    | add Q₁ Q₂ ih₁ ih₂ => rw [gramBilinear_add_right, ih₁, ih₂, mul_add, map_add]
  | add P₁ P₂ ih₁ ih₂ => rw [gramBilinear_add_left, ih₁, ih₂, add_mul, map_add]

/-- Semi-infinite matrix `⟨V(x), W(x)ᵀ⟩_G` induced by `gramBilinear G` on polynomial vectors. -/
noncomputable def gramMatVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) : GradedBlockMat D ℂ :=
  fun k l ↦ Matrix.of fun α β ↦ gramBilinear G (V k α) (W l β)
theorem gramMatVec_def {D : ℕ} (G : GradedBlockMat D ℂ)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    gramMatVec G V W = fun k l ↦ Matrix.of fun α β ↦ gramBilinear G (V k α) (W l β) := rfl
@[simp, grind =] theorem gramMatVec_apply {D : ℕ} (G : GradedBlockMat D ℂ)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    gramMatVec G V W k l α β = gramBilinear G (V k α) (W l β) := rfl

/-- Semi-infinite column vector `⟨V(x), P(x)⟩_G` pairing a polynomial vector with `P`. -/
noncomputable def gramVecPoly {D : ℕ} (G : GradedBlockMat D ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (P : MvPolynomial (Fin D) ℂ) :
    GradedBlockVec D ℂ := fun k α ↦ gramBilinear G (V k α) P
theorem gramVecPoly_def {D : ℕ} (G : GradedBlockMat D ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (P : MvPolynomial (Fin D) ℂ) :
    gramVecPoly G V P = fun k α ↦ gramBilinear G (V k α) P := rfl
@[simp, grind =] theorem gramVecPoly_apply {D : ℕ} (G : GradedBlockMat D ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (P : MvPolynomial (Fin D) ℂ)
    (k : ℕ) (α : GradeIdx D k) : gramVecPoly G V P k α = gramBilinear G (V k α) P := rfl

/-- Semi-infinite vector `⟨P(x), V(x)ᵀ⟩_G` pairing `P` on the left with a polynomial vector. -/
noncomputable def gramPolyVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (P : MvPolynomial (Fin D) ℂ) (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    GradedBlockVec D ℂ := fun k α ↦ gramBilinear G P (V k α)
theorem gramPolyVec_def {D : ℕ} (G : GradedBlockMat D ℂ)
    (P : MvPolynomial (Fin D) ℂ) (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    gramPolyVec G P V = fun k α ↦ gramBilinear G P (V k α) := rfl
@[simp, grind =] theorem gramPolyVec_apply {D : ℕ} (G : GradedBlockMat D ℂ)
    (P : MvPolynomial (Fin D) ℂ) (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ))
    (k : ℕ) (α : GradeIdx D k) : gramPolyVec G P V k α = gramBilinear G P (V k α) := rfl

/-- Analytic semi-infinite matrix action `(A v)_{[k],α} = ∑'_m ∑_β A_{[k],[m],α,β} v_{[m],β}`
on complex graded block vectors via `tsum`, extending `GradedBlockMat.mulVec`. -/
noncomputable def GradedBlockMat.tsumVec {D : ℕ} (A : GradedBlockMat D ℂ)
    (v : GradedBlockVec D ℂ) : GradedBlockVec D ℂ :=
  fun k α ↦ ∑' m : ℕ, ∑ β : GradeIdx D m, A k m α β * v m β
theorem GradedBlockMat.tsumVec_def {D : ℕ} (A : GradedBlockMat D ℂ) (v : GradedBlockVec D ℂ) :
    A.tsumVec v = fun k α ↦ ∑' m : ℕ, ∑ β : GradeIdx D m, A k m α β * v m β := rfl
@[simp, grind =] theorem GradedBlockMat.tsumVec_apply {D : ℕ} (A : GradedBlockMat D ℂ)
    (v : GradedBlockVec D ℂ) (k : ℕ) (α : GradeIdx D k) :
    A.tsumVec v k α = ∑' m : ℕ, ∑ β : GradeIdx D m, A k m α β * v m β := rfl

/-- On row-finite matrices `A`, `A.tsumVec v` coincides with `A.mulVec v`. -/
theorem GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (v : GradedBlockVec D ℂ) : A.tsumVec v = A.mulVec v :=
  GradedBlockVec.ext fun k α ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [tsumVec_apply, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A v hN]
    exact tsum_eq_sum fun m hm ↦ by
      rw [hN m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))]; simp

/-- Convergent extension of `gramBilinear G` to formal power series `φ, ψ ∈ ℂ⟦x_1, …, x_D⟧`. -/
noncomputable def gramSeries {D : ℕ} (G : GradedBlockMat D ℂ)
    (φ ψ : MvPowerSeries (Fin D) ℂ) : ℂ :=
  ∑' k : ℕ, ∑' l : ℕ, ∑ α : GradeIdx D k, ∑ β : GradeIdx D l,
    MvPowerSeries.coeff α.val φ * G k l α β * MvPowerSeries.coeff β.val ψ
theorem gramSeries_def {D : ℕ} (G : GradedBlockMat D ℂ) (φ ψ : MvPowerSeries (Fin D) ℂ) :
    gramSeries G φ ψ = ∑' k : ℕ, ∑' l : ℕ, ∑ α : GradeIdx D k, ∑ β : GradeIdx D l,
      MvPowerSeries.coeff α.val φ * G k l α β * MvPowerSeries.coeff β.val ψ := rfl

/-- Power-series Gram pairing `⟨V(x), ψ(x)⟩_G` of a vector of series with `ψ`. -/
noncomputable def gramVecSeries {D : ℕ} (G : GradedBlockMat D ℂ)
    (V : GradedBlockVec D (MvPowerSeries (Fin D) ℂ)) (ψ : MvPowerSeries (Fin D) ℂ) :
    GradedBlockVec D ℂ := fun k α ↦ gramSeries G (V k α) ψ
theorem gramVecSeries_def {D : ℕ} (G : GradedBlockMat D ℂ)
    (V : GradedBlockVec D (MvPowerSeries (Fin D) ℂ)) (ψ : MvPowerSeries (Fin D) ℂ) :
    gramVecSeries G V ψ = fun k α ↦ gramSeries G (V k α) ψ := rfl
@[simp, grind =] theorem gramVecSeries_apply {D : ℕ} (G : GradedBlockMat D ℂ)
    (V : GradedBlockVec D (MvPowerSeries (Fin D) ℂ)) (ψ : MvPowerSeries (Fin D) ℂ)
    (k : ℕ) (α : GradeIdx D k) : gramVecSeries G V ψ k α = gramSeries G (V k α) ψ := rfl

/-- Power-series Gram pairing `⟨φ(x), V(x)ᵀ⟩_G` of `φ` with a vector of series. -/
noncomputable def gramSeriesVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (φ : MvPowerSeries (Fin D) ℂ) (V : GradedBlockVec D (MvPowerSeries (Fin D) ℂ)) :
    GradedBlockVec D ℂ := fun k α ↦ gramSeries G φ (V k α)
theorem gramSeriesVec_def {D : ℕ} (G : GradedBlockMat D ℂ)
    (φ : MvPowerSeries (Fin D) ℂ) (V : GradedBlockVec D (MvPowerSeries (Fin D) ℂ)) :
    gramSeriesVec G φ V = fun k α ↦ gramSeries G φ (V k α) := rfl
@[simp, grind =] theorem gramSeriesVec_apply {D : ℕ} (G : GradedBlockMat D ℂ)
    (φ : MvPowerSeries (Fin D) ℂ) (V : GradedBlockVec D (MvPowerSeries (Fin D) ℂ))
    (k : ℕ) (α : GradeIdx D k) : gramSeriesVec G φ V k α = gramSeries G φ (V k α) := rfl

private theorem gramBilinear_sum_left {D : ℕ} {ι : Type*} (G : GradedBlockMat D ℂ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin D) ℂ) (Q : MvPolynomial (Fin D) ℂ) :
    gramBilinear G (∑ i ∈ s, f i) Q = ∑ i ∈ s, gramBilinear G (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, gramBilinear_add_left, ih]

private theorem gramBilinear_sum_right {D : ℕ} {ι : Type*} (G : GradedBlockMat D ℂ)
    (P : MvPolynomial (Fin D) ℂ) (s : Finset ι) (f : ι → MvPolynomial (Fin D) ℂ) :
    gramBilinear G P (∑ i ∈ s, f i) = ∑ i ∈ s, gramBilinear G P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, gramBilinear_add_right, ih]

theorem gramMatVec_transpose {D : ℕ} (G : GradedBlockMat D ℂ)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    (gramMatVec G V W).transpose = gramMatVec G.transpose W V :=
  GradedBlockMat.ext_entry fun k l α β ↦ (gramBilinear_transpose G (W k α) (V l β)).symm

/-- Left row-finite matrix action `⟨A V(x), W(x)ᵀ⟩_G = A ⟨V(x), W(x)ᵀ⟩_G`. -/
theorem gramMatVec_mulVec_left {D : ℕ} (G : GradedBlockMat D ℂ) {A : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    gramMatVec G (A.mulVec V) W = A.mul (gramMatVec G V W) :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [gramMatVec_apply, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A V hN,
      GradedBlockMat.mul_apply_eq_sum_of_row_vanish A (gramMatVec G V W) hN,
      gramBilinear_sum_left, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ by
      rw [gramBilinear_sum_left, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [gramBilinear_smul_left, gramMatVec_apply]

/-- Right row-finite matrix action `⟨V(x), (B W(x))ᵀ⟩_G = ⟨V(x), W(x)ᵀ⟩_G Bᵀ`. -/
theorem gramMatVec_mulVec_right {D : ℕ} (G : GradedBlockMat D ℂ) {B : GradedBlockMat D ℂ}
    (hB : B.IsRowFinite) (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    gramMatVec G V (B.mulVec W) = (gramMatVec G V W).mul B.transpose := by
  rw [← GradedBlockMat.transpose_transpose (gramMatVec G V (B.mulVec W)), gramMatVec_transpose,
    gramMatVec_mulVec_left G.transpose hB W V, GradedBlockMat.transpose_mul, gramMatVec_transpose,
    GradedBlockMat.transpose_transpose]

/-- Bilinear action compatibility `⟨V₁, V₂ᵀ⟩ c = ⟨V₁, V₂ᵀ c⟩` and
`(cᵀ ⟨V₁, V₂ᵀ⟩)ᵀ = ⟨cᵀ V₁, V₂ᵀ⟩ᵀ` for finitely supported scalar vectors `c` (Proposition 4.1). -/
theorem gramMatVec_action_vec {D : ℕ} (G : GradedBlockMat D ℂ)
    (V₁ V₂ : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (c : GradedBlockVec D ℂ) {N : ℕ}
    (hc : ∀ m : ℕ, N ≤ m → c m = 0) :
    (gramMatVec G V₁ V₂).tsumVec c =
        gramVecPoly G V₁ (∑ m ∈ Finset.range N, ∑ β : GradeIdx D m, c m β • V₂ m β) ∧
      (gramMatVec G V₁ V₂).transpose.tsumVec c =
        gramPolyVec G (∑ m ∈ Finset.range N, ∑ β : GradeIdx D m, c m β • V₁ m β) V₂ := by
  refine ⟨GradedBlockVec.ext fun k α ↦ ?_, GradedBlockVec.ext fun k α ↦ ?_⟩
  · rw [GradedBlockMat.tsumVec_apply, gramVecPoly_apply, gramBilinear_sum_right]
    refine (tsum_eq_sum (s := Finset.range N) fun m hm ↦ by
      rw [hc m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))]; simp).trans
      (Finset.sum_congr rfl fun m _ ↦ by
        rw [gramBilinear_sum_right]
        exact Finset.sum_congr rfl fun β _ ↦ by
          rw [gramBilinear_smul_right, gramMatVec_apply, mul_comm])
  · rw [GradedBlockMat.tsumVec_apply, gramPolyVec_apply, gramBilinear_sum_left]
    refine (tsum_eq_sum (s := Finset.range N) fun m hm ↦ by
      rw [hc m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))]; simp).trans
      (Finset.sum_congr rfl fun m _ ↦ by
        rw [gramBilinear_sum_left]
        exact Finset.sum_congr rfl fun β _ ↦ by
          rw [gramBilinear_smul_left]
          change gramBilinear G (V₁ m β) (V₂ k α) * c m β = _ ; ring)

/-- Monomial vector recovery `⟨χ(x), χ(x)ᵀ⟩_G = G`. -/
@[simp] theorem gramMatVec_monomialPolyVec {D : ℕ} (G : GradedBlockMat D ℂ) :
    gramMatVec G (monomialPolyVec D) (monomialPolyVec D) = G :=
  GradedBlockMat.ext_entry fun k l α β ↦ gramBilinear_monomialPolyVec G k l α β

/-- Agreement of `gramMatVec (momentMat u)` with `pairPolyVec u`. -/
theorem gramMatVec_momentMat {D : ℕ} (u : MomentFunctional D)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    gramMatVec (momentMat u) V W = pairPolyVec u V W :=
  GradedBlockMat.ext_entry fun k l α β ↦ gramBilinear_momentMat u (V k α) (W l β)

/-- Left spectral multiplication `Q(Λ) G = ⟨Q(x) χ(x), χ(x)ᵀ⟩_G` (Proposition 4.2, first part). -/
theorem evalSpectral_mul_eq_gramMatVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).mul G =
      gramMatVec G (polyVecMul Q (monomialPolyVec D)) (monomialPolyVec D) := by
  rw [← evalSpectral_mulVec_monomialPolyVec,
    gramMatVec_mulVec_left G (isRowFinite_evalSpectral Q), gramMatVec_monomialPolyVec]

/-- Right spectral multiplication `G Q(Λ)ᵀ = ⟨χ(x), χ(x)ᵀ Q(x)⟩_G` (Proposition 4.2, part 2). -/
theorem mul_evalSpectral_transpose_eq_gramMatVec {D : ℕ} (G : GradedBlockMat D ℂ)
    (Q : MvPolynomial (Fin D) ℂ) :
    G.mul (evalSpectral Q).transpose =
      gramMatVec G (monomialPolyVec D) (polyVecMul Q (monomialPolyVec D)) := by
  rw [← evalSpectral_mulVec_monomialPolyVec,
    gramMatVec_mulVec_right G (isRowFinite_evalSpectral Q), gramMatVec_monomialPolyVec]

/-! ### Subsection 4.2: Vacuum wave matrices, time derivatives, and perturbed Gram flows -/

/-- Continuous multi-index time sequence `t_i = {t_{i,α}}_{α ∈ ℤ_+^D}`. -/
abbrev TimeSeq (D : ℕ) : Type := (Fin D →₀ ℕ) → ℂ

/-- Block upper-triangular shift-invariant matrix `(shiftMat f)_{α, β} = f(β - α)` for `α ≤ β`. -/
noncomputable def shiftMat {D : ℕ} (f : (Fin D →₀ ℕ) → ℂ) : GradedBlockMat D ℂ :=
  fun _ _ ↦ Matrix.of fun α β ↦ if α.val ≤ β.val then f (β.val - α.val) else 0

theorem shiftMat_def {D : ℕ} (f : (Fin D →₀ ℕ) → ℂ) :
    shiftMat f = fun _ _ ↦ Matrix.of fun α β ↦ if α.val ≤ β.val then f (β.val - α.val) else 0 := rfl

@[simp, grind =] theorem shiftMat_apply {D : ℕ} (f : (Fin D →₀ ℕ) → ℂ) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    shiftMat f k l α β = if α.val ≤ β.val then f (β.val - α.val) else 0 := rfl

theorem isUpperTriangular_shiftMat {D : ℕ} (f : (Fin D →₀ ℕ) → ℂ) :
    (shiftMat f).IsUpperTriangular := fun k l hlk ↦ Matrix.ext fun α β ↦ by
  rw [shiftMat_apply, Matrix.zero_apply]
  refine ite_eq_right_iff.mpr fun hle ↦ False.elim ?_
  have hd : α.val.degree + (β.val - α.val).degree = β.val.degree := by
    rw [← map_add, add_tsub_cancel_of_le hle]
  rw [α.degree_val, β.degree_val] at hd; omega

theorem shiftMat_add {D : ℕ} (f g : (Fin D →₀ ℕ) → ℂ) :
    shiftMat (f + g) = shiftMat f + shiftMat g :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    simp only [GradedBlockMat.add_apply, Matrix.add_apply, shiftMat_apply, Pi.add_apply]
    split_ifs <;> ring

theorem shiftMat_smul {D : ℕ} (c : ℂ) (f : (Fin D →₀ ℕ) → ℂ) :
    shiftMat (c • f) = c • shiftMat f :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    simp only [GradedBlockMat.smul_apply, Matrix.smul_apply, shiftMat_apply, Pi.smul_apply,
      smul_eq_mul]
    split_ifs <;> ring

theorem shiftMat_one {D : ℕ} :
    shiftMat (fun γ : Fin D →₀ ℕ ↦ if γ = 0 then (1 : ℂ) else 0) = 1 :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    rw [shiftMat_apply]
    by_cases hle : α.val ≤ β.val
    · by_cases h0 : β.val - α.val = 0
      · have heq : α.val = β.val := le_antisymm hle (tsub_eq_zero_iff_le.mp h0)
        have hkm : k = l := by rw [← α.degree_val, ← β.degree_val, heq]
        subst hkm; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), GradedBlockMat.one_apply_diag,
          GradeIdx.ext heq, Matrix.one_apply_eq]
      · by_cases hkm : k = l
        · subst hkm; have hab : α ≠ β := fun h ↦ h0 (by rw [h, tsub_self])
          simp [hle, h0, hab]
        · simp [hle, h0, GradedBlockMat.one_apply_of_ne hkm]
    · by_cases hkm : k = l
      · subst hkm; have hab : α ≠ β := fun h ↦ hle (by rw [h]); simp [hle, hab]
      · simp [hle, GradedBlockMat.one_apply_of_ne hkm]

private theorem shiftMat_mul {D : ℕ} (f g : (Fin D →₀ ℕ) → ℂ) :
    (shiftMat f).mul (shiftMat g) =
      shiftMat (fun γ ↦ ∑ δ ∈ Finset.Iic γ, f δ * g (γ - δ)) :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    rw [GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_shiftMat g),
      Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range _ (l + 1), shiftMat_apply]
    let term : (Fin D →₀ ℕ) → ℂ := fun η ↦
      if α.val ≤ η ∧ η ≤ β.val then f (η - α.val) * g (β.val - η) else 0
    have hexp : (∑ r : Fin (l + 1), (shiftMat f k r.1 * shiftMat g r.1 l) α β) =
        ∑ p : Σ r : Fin (l + 1), GradeIdx D r.1, term p.2.val := by
      refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans
        (Fintype.sum_sigma (f := fun p : Σ r : Fin (l + 1), GradeIdx D r.1 ↦ term p.2.val)).symm
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun η _ ↦ ?_
      dsimp only [term]; rw [shiftMat_apply, shiftMat_apply]; split_ifs <;> simp_all
    rw [hexp]; by_cases hle : α.val ≤ β.val
    · rw [ite_eq_left hle]
      let emb : (Σ r : Fin (l + 1), GradeIdx D r.1) ↪ (Fin D →₀ ℕ) :=
        ⟨fun p ↦ p.2.val, fun ⟨rp, ηp⟩ ⟨rq, ηq⟩ h ↦ by
          have hr : rp = rq := Fin.ext (by
            have hd := congrArg Finsupp.degree h; rw [ηp.degree_val, ηq.degree_val] at hd; exact hd)
          subst hr; exact Sigma.ext rfl (heq_of_eq (GradeIdx.ext h))⟩
      let sh : (Fin D →₀ ℕ) ↪ (Fin D →₀ ℕ) := ⟨fun δ ↦ α.val + δ, add_right_injective α.val⟩
      change (∑ p : Σ r : Fin (l + 1), GradeIdx D r.1, term (emb p)) = _
      rw [← Finset.sum_map Finset.univ emb term]
      have hsub : (Finset.Iic (β.val - α.val)).map sh ⊆ Finset.univ.map emb := fun η hη ↦ by
        obtain ⟨δ, hδ, rfl⟩ := Finset.mem_map.mp hη
        have hle_b : α.val + δ ≤ β.val :=
          add_le_of_le_tsub_left_of_le hle (Finset.mem_Iic.mp hδ)
        have hd : (α.val + δ).degree ≤ l := by
          have hs : (α.val + δ).degree + (β.val - (α.val + δ)).degree = β.val.degree := by
            rw [← map_add, add_tsub_cancel_of_le hle_b]
          rw [β.degree_val] at hs; omega
        exact Finset.mem_map.mpr
          ⟨⟨⟨(α.val + δ).degree, by omega⟩, ⟨α.val + δ, (Finsupp.degree_eq_sum _).symm⟩⟩,
            Finset.mem_univ _, rfl⟩
      rw [← Finset.sum_subset hsub fun η _ hnot ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
        False.elim (hnot (Finset.mem_map.mpr ⟨η - α.val,
          Finset.mem_Iic.mpr (tsub_le_tsub_right h2 _), add_tsub_cancel_of_le h1⟩)), Finset.sum_map]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      have hle_b : α.val + δ ≤ β.val := add_le_of_le_tsub_left_of_le hle (Finset.mem_Iic.mp hδ)
      simp [sh, hle_b, tsub_tsub]
    · rw [ite_eq_right hle]
      exact Finset.sum_eq_zero fun p _ ↦
        ite_eq_right_iff.mpr fun hc ↦ absurd (hc.1.trans hc.2) hle

private theorem shiftMat_mul_comm {D : ℕ} (f g : (Fin D →₀ ℕ) → ℂ) :
    (shiftMat f).mul (shiftMat g) = (shiftMat g).mul (shiftMat f) := by
  rw [shiftMat_mul, shiftMat_mul]; congr 1; ext γ
  refine Finset.sum_bij (fun δ _ ↦ γ - δ) (fun δ _ ↦ Finset.mem_Iic.mpr tsub_le_self)
    (fun δ₁ h₁ δ₂ h₂ heq ↦ by
      rw [← tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h₁), heq,
        tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h₂)])
    (fun η hη ↦ ⟨γ - η, Finset.mem_Iic.mpr tsub_le_self,
      tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hη)⟩)
    fun δ hδ ↦ by rw [tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hδ), mul_comm]

private theorem spectralPow_eq_shiftMat {D : ℕ} (γ : Fin D →₀ ℕ) :
    spectralPow D γ = shiftMat (fun δ ↦ if δ = γ then 1 else 0) :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    rw [spectralPow_apply, shiftMat_apply]
    by_cases h : α.val + γ = β.val
    · simp [h, h ▸ le_self_add, show β.val - α.val = γ by rw [← h, add_tsub_cancel_left]]
    · by_cases hle : α.val ≤ β.val
      · have hne : β.val - α.val ≠ γ := fun hs ↦ h (by rw [← hs, add_tsub_cancel_of_le hle])
        simp [h, hle, hne]
      · simp [h, hle]

/-- Iterated strict-convolution coefficients `genCoeff t n γ` of `(∑_{η ≠ 0} t_η Λ^η)^n`. -/
noncomputable def genCoeff {D : ℕ} (t : TimeSeq D) : ℕ → (Fin D →₀ ℕ) → ℂ
  | 0, γ => if γ = 0 then 1 else 0
  | n + 1, γ => ∑ δ ∈ Finset.Iio γ, genCoeff t n δ * t (γ - δ)

@[simp] theorem genCoeff_zero {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ) :
    genCoeff t 0 γ = if γ = 0 then 1 else 0 := rfl

theorem genCoeff_succ {D : ℕ} (t : TimeSeq D) (n : ℕ) (γ : Fin D →₀ ℕ) :
    genCoeff t (n + 1) γ = ∑ δ ∈ Finset.Iio γ, genCoeff t n δ * t (γ - δ) := rfl

private theorem degree_sub_pos_of_lt {D : ℕ} {δ γ : Fin D →₀ ℕ} (h : δ < γ) :
    0 < (γ - δ).degree ∧ δ.degree + (γ - δ).degree = γ.degree := by
  have hd : δ.degree + (γ - δ).degree = γ.degree := by
    rw [← map_add, add_tsub_cancel_of_le h.le]
  have hnz : (γ - δ).degree ≠ 0 := fun h0 ↦ h.ne (le_antisymm h.le
    (tsub_eq_zero_iff_le.mp (by simpa [Finsupp.degree_eq_zero_iff] using h0)))
  exact ⟨Nat.pos_of_ne_zero hnz, hd⟩

theorem genCoeff_eq_zero_of_lt {D : ℕ} (t : TimeSeq D) :
    ∀ (n : ℕ) (γ : Fin D →₀ ℕ), γ.degree < n → genCoeff t n γ = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, γ, h => Finset.sum_eq_zero fun δ hδ ↦ by
      have ⟨hp, hd⟩ := degree_sub_pos_of_lt (Finset.mem_Iio.mp hδ)
      rw [genCoeff_eq_zero_of_lt t n δ (by omega), zero_mul]

/-- Exact Taylor coefficients of `W^{(0)}(t)` along multi-index shifts `γ ∈ ℤ_+^D`. -/
noncomputable def waveCoeff {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ) : ℂ :=
  Complex.exp (t 0) * ∑ n ∈ Finset.range (γ.degree + 1), (n.factorial : ℂ)⁻¹ * genCoeff t n γ

theorem waveCoeff_def {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ) :
    waveCoeff t γ = Complex.exp (t 0) *
      ∑ n ∈ Finset.range (γ.degree + 1), (n.factorial : ℂ)⁻¹ * genCoeff t n γ := rfl

/-- Vacuum wave semi-infinite matrix `W^{(0)}(t) = exp(∑_α t_α Λ^α)` defined on arbitrary time
sequences `t : TimeSeq D` via the exact finite nilpotent shift series. -/
noncomputable def vacuumWave {D : ℕ} (t : TimeSeq D) : GradedBlockMat D ℂ :=
  shiftMat (waveCoeff t)

theorem vacuumWave_def {D : ℕ} (t : TimeSeq D) : vacuumWave t = shiftMat (waveCoeff t) := rfl

theorem vacuumWave_apply {D : ℕ} (t : TimeSeq D) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    vacuumWave t k l α β = if α.val ≤ β.val then waveCoeff t (β.val - α.val) else 0 := rfl

theorem isUpperTriangular_vacuumWave {D : ℕ} (t : TimeSeq D) :
    (vacuumWave t).IsUpperTriangular := isUpperTriangular_shiftMat (waveCoeff t)

@[simp] theorem vacuumWave_diag {D : ℕ} (t : TimeSeq D) (k : ℕ) :
    vacuumWave t k k = Complex.exp (t 0) • 1 :=
  Matrix.ext fun α β ↦ by
    rw [vacuumWave_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hab : α = β
    · subst hab; simp [waveCoeff, genCoeff]
    · have hle : ¬α.val ≤ β.val := fun h ↦ hab (GradeIdx.ext (le_antisymm h (by
        by_contra hnot; exact (degree_sub_pos_of_lt (lt_of_le_of_ne h fun heq ↦
          hab (GradeIdx.ext heq))).1.ne' (by
          have hd : α.val.degree + (β.val - α.val).degree = β.val.degree := by
            rw [← map_add, add_tsub_cancel_of_le h]
          rw [α.degree_val, β.degree_val] at hd; omega))))
      simp [hle, hab]

private theorem ext_of_forall_trunc {D : ℕ} {A B : GradedBlockMat D ℂ}
    (h : ∀ N : ℕ, 1 ≤ N → A.trunc N = B.trunc N) : A = B :=
  GradedBlockMat.ext_entry fun k l α β ↦
    congrArg (fun M : Matrix (TruncIdx D (max k l + 1)) (TruncIdx D (max k l + 1)) ℂ ↦
      M ⟨⟨k, by omega⟩, α⟩ ⟨⟨l, by omega⟩, β⟩) (h (max k l + 1) (by omega))

private theorem trunc_shiftMat_genCoeff {D : ℕ} (t : TimeSeq D) (N : ℕ) :
    ∀ n : ℕ, (shiftMat (genCoeff t n)).trunc N =
      ((shiftMat fun γ ↦ if γ = 0 then 0 else t γ).trunc N) ^ n
  | 0 => by rw [pow_zero, ← GradedBlockMat.trunc_one]; congr 1; exact shiftMat_one
  | n + 1 => by
    rw [pow_succ, ← trunc_shiftMat_genCoeff t N n,
      ← GradedBlockMat.trunc_mul (Or.inr (isUpperTriangular_shiftMat _)), shiftMat_mul]
    congr 2; ext γ; dsimp only [genCoeff]
    rw [← Finset.sum_subset (Finset.Iio_subset_Iic_self (a := γ)) fun δ hδ hnot ↦ by
      by_cases heq : δ = γ
      · subst heq; simp
      · exact absurd (Finset.mem_Iio.mpr (lt_of_le_of_ne (Finset.mem_Iic.mp hδ) heq)) hnot]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    have hne : γ - δ ≠ 0 := fun h0 ↦ (Finset.mem_Iio.mp hδ).ne
      (le_antisymm (Finset.mem_Iio.mp hδ).le (tsub_eq_zero_iff_le.mp h0))
    rw [ite_eq_right hne]

private theorem trunc_shiftMat_genCoeff_eq_zero {D : ℕ} (t : TimeSeq D) {N n : ℕ} (hn : N ≤ n) :
    ((shiftMat fun γ ↦ if γ = 0 then 0 else t γ).trunc N) ^ n = 0 := by
  rw [← trunc_shiftMat_genCoeff]; ext i j
  rw [GradedBlockMat.trunc_apply, shiftMat_apply, Matrix.zero_apply]
  refine ite_eq_right_iff.mpr fun hle ↦ genCoeff_eq_zero_of_lt t n _ ?_
  have hd : i.idx.val.degree + (j.idx.val - i.idx.val).degree = j.idx.val.degree := by
    rw [← map_add, add_tsub_cancel_of_le hle]
  rw [i.idx.degree_val, j.idx.degree_val] at hd; have := j.grade.2; omega

private theorem trunc_vacuumWave {D : ℕ} (t : TimeSeq D) {N M : ℕ} (hNM : N ≤ M) :
    (vacuumWave t).trunc N = Complex.exp (t 0) • ∑ n ∈ Finset.range M,
      ((n.factorial : ℂ)⁻¹) • ((shiftMat fun γ ↦ if γ = 0 then 0 else t γ).trunc N) ^ n := by
  ext i j
  rw [GradedBlockMat.trunc_apply, vacuumWave_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  by_cases hle : i.idx.val ≤ j.idx.val
  · rw [ite_eq_left hle]; dsimp only [waveCoeff]; congr 1
    have hdeg : (j.idx.val - i.idx.val).degree + 1 ≤ M := by
      have hd : i.idx.val.degree + (j.idx.val - i.idx.val).degree = j.idx.val.degree := by
        rw [← map_add, add_tsub_cancel_of_le hle]
      rw [i.idx.degree_val, j.idx.degree_val] at hd; have := j.grade.2; omega
    rw [Finset.sum_subset (Finset.range_mono hdeg) fun n _ hnot ↦ by
      rw [genCoeff_eq_zero_of_lt t n _ (by rw [Finset.mem_range] at hnot; omega), mul_zero]]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, ← trunc_shiftMat_genCoeff, GradedBlockMat.trunc_apply,
      shiftMat_apply, ite_eq_left hle]
  · rw [ite_eq_right hle, Finset.sum_eq_zero fun n _ ↦ by
      rw [Matrix.smul_apply, ← trunc_shiftMat_genCoeff, GradedBlockMat.trunc_apply, shiftMat_apply,
        ite_eq_right hle, smul_zero], mul_zero]

@[simp] theorem vacuumWave_zero {D : ℕ} : vacuumWave (0 : TimeSeq D) = 1 :=
  ext_of_forall_trunc fun N hN ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have h0 : (shiftMat fun γ : Fin D →₀ ℕ ↦ if γ = 0 then (0 : ℂ) else (0 : TimeSeq D) γ).trunc
        (m + 1) = 0 := Matrix.ext fun _ _ ↦ by simp [shiftMat_apply]
    rw [trunc_vacuumWave 0 (le_refl (m + 1)), Pi.zero_apply, Complex.exp_zero, one_smul, h0,
      Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
      GradedBlockMat.trunc_one]
    simp

/-- Exponential group law `W^{(0)}(t + s) = W^{(0)}(t) W^{(0)}(s)` for all time sequences `t, s`. -/
theorem vacuumWave_add {D : ℕ} (t s : TimeSeq D) :
    vacuumWave (t + s) = (vacuumWave t).mul (vacuumWave s) :=
  ext_of_forall_trunc fun N _ ↦ by
    let X := (shiftMat fun γ ↦ if γ = 0 then 0 else t γ).trunc N
    let Y := (shiftMat fun γ ↦ if γ = 0 then 0 else s γ).trunc N
    have hcomm : Commute X Y := by
      change X * Y = Y * X
      rw [← GradedBlockMat.trunc_mul (Or.inr (isUpperTriangular_shiftMat _)),
        ← GradedBlockMat.trunc_mul (Or.inr (isUpperTriangular_shiftMat _)), shiftMat_mul_comm]
    have hadd : (shiftMat fun γ ↦ if γ = 0 then 0 else (t + s) γ).trunc N = X + Y := by
      rw [← GradedBlockMat.trunc_add, ← shiftMat_add]; congr 2; ext γ
      simp only [Pi.add_apply]; split_ifs <;> ring
    rw [GradedBlockMat.trunc_mul (Or.inr (isUpperTriangular_vacuumWave s)),
      trunc_vacuumWave (t + s) (M := 2 * N) (by omega), trunc_vacuumWave t (le_refl N),
      trunc_vacuumWave s (le_refl N), Pi.add_apply, Complex.exp_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hadd]
    congr 1
    calc
      (∑ n ∈ Finset.range (2 * N), ((n.factorial : ℂ)⁻¹) • (X + Y) ^ n)
          = ∑ n ∈ Finset.range (2 * N), ∑ pq ∈ Finset.antidiagonal n,
              (((pq.1.factorial : ℂ)⁻¹ * (pq.2.factorial : ℂ)⁻¹) • (X ^ pq.1 * Y ^ pq.2)) :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [hcomm.add_pow', Finset.smul_sum]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
          rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; congr 1
          have hsum := Finset.mem_antidiagonal.mp hpq
          rw [show pq.2 = n - pq.1 by omega]
          have hchC : (n.choose pq.1 : ℂ) * (pq.1.factorial : ℂ) * ((n - pq.1).factorial : ℂ) =
              (n.factorial : ℂ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
          have hp0 : (pq.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hq0 : ((n - pq.1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hp0, hq0, hn0]; linear_combination hchC
      _ = ∑ pq ∈ Finset.range N ×ˢ Finset.range N,
            (((pq.1.factorial : ℂ)⁻¹ * (pq.2.factorial : ℂ)⁻¹) • (X ^ pq.1 * Y ^ pq.2)) := by
        rw [← Finset.sum_biUnion fun m _ n _ hmn ↦ Finset.disjoint_left.mpr fun pq hm hn ↦
          hmn ((Finset.mem_antidiagonal.mp hm).symm.trans (Finset.mem_antidiagonal.mp hn))]
        refine (Finset.sum_subset (fun pq hpq ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at hpq
          exact Finset.mem_biUnion.mpr ⟨pq.1 + pq.2, Finset.mem_range.mpr (by omega),
            Finset.mem_antidiagonal.mpr rfl⟩) fun pq _ hnot ↦ by
          simp only [Finset.mem_product, Finset.mem_range, not_and_or] at hnot
          rcases hnot with hp | hq
          · rw [trunc_shiftMat_genCoeff_eq_zero t (Nat.le_of_not_lt hp), Matrix.zero_mul, smul_zero]
          · rw [trunc_shiftMat_genCoeff_eq_zero s (Nat.le_of_not_lt hq), Matrix.mul_zero, smul_zero]
          ).symm
      _ = (∑ p ∈ Finset.range N, ((p.factorial : ℂ)⁻¹) • X ^ p) *
            (∑ q ∈ Finset.range N, ((q.factorial : ℂ)⁻¹) • Y ^ q) := by
        rw [Finset.sum_product, Matrix.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

@[simp] theorem vacuumWave_mul_neg {D : ℕ} (t : TimeSeq D) :
    (vacuumWave t).mul (vacuumWave (-t)) = 1 := by
  rw [← vacuumWave_add, add_neg_cancel, vacuumWave_zero]

@[simp] theorem vacuumWave_neg_mul {D : ℕ} (t : TimeSeq D) :
    (vacuumWave (-t)).mul (vacuumWave t) = 1 := by
  rw [← vacuumWave_add, neg_add_cancel, vacuumWave_zero]

/-- `vacuumWave t` commutes with every spectral shift power `Λ^γ`. -/
theorem vacuumWave_comm_spectralPow {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ) :
    (vacuumWave t).mul (spectralPow D γ) = (spectralPow D γ).mul (vacuumWave t) := by
  rw [vacuumWave_def, spectralPow_eq_shiftMat, shiftMat_mul_comm]

/-- `vacuumWave t` commutes with `evalSpectral Q` for every multivariate polynomial `Q`. -/
theorem vacuumWave_comm_evalSpectral {D : ℕ} (t : TimeSeq D) (Q : MvPolynomial (Fin D) ℂ) :
    (vacuumWave t).mul (evalSpectral Q) = (evalSpectral Q).mul (vacuumWave t) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial γ c =>
    rw [evalSpectral_monomial, GradedBlockMat.mul_smul, GradedBlockMat.smul_mul,
      vacuumWave_comm_spectralPow]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [evalSpectral_add,
      GradedBlockMat.add_mul_of_isColFinite _ _ (isUpperTriangular_vacuumWave t).isColFinite,
      ← ih₁, ← ih₂, ← GradedBlockMat.transpose_transpose ((vacuumWave t).mul _),
      GradedBlockMat.transpose_mul, GradedBlockMat.transpose_add,
      GradedBlockMat.add_mul_of_isRowFinite
        (GradedBlockMat.isRowFinite_transpose_iff.mpr (isColFinite_evalSpectral Q₁))
        (GradedBlockMat.isRowFinite_transpose_iff.mpr (isColFinite_evalSpectral Q₂)),
      GradedBlockMat.transpose_add, ← GradedBlockMat.transpose_mul, ← GradedBlockMat.transpose_mul,
      GradedBlockMat.transpose_transpose, GradedBlockMat.transpose_transpose]

/-! ### Partial time-derivative operators and differentiability of vacuum wave matrices -/

/-- Partial derivative `∂F/∂t_{1,α}` of a matrix-valued function of `(t₁, t₂)` via `deriv`. -/
noncomputable def pderivTime₁ {D : ℕ} {I J : Type*} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → Matrix I J ℂ) (t₁ t₂ : TimeSeq D) : Matrix I J ℂ :=
  Matrix.of fun i j ↦ deriv (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂ i j) 0
theorem pderivTime₁_def {D : ℕ} {I J : Type*} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → Matrix I J ℂ) (t₁ t₂ : TimeSeq D) :
    pderivTime₁ α F t₁ t₂ =
      Matrix.of fun i j ↦ deriv (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂ i j) 0 := rfl
@[simp, grind =] theorem pderivTime₁_apply {D : ℕ} {I J : Type*} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → Matrix I J ℂ) (t₁ t₂ : TimeSeq D) (i : I) (j : J) :
    pderivTime₁ α F t₁ t₂ i j =
      deriv (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂ i j) 0 := rfl

/-- Partial derivative `∂F/∂t_{2,α}` of a matrix-valued function of `(t₁, t₂)` via `deriv`. -/
noncomputable def pderivTime₂ {D : ℕ} {I J : Type*} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → Matrix I J ℂ) (t₁ t₂ : TimeSeq D) : Matrix I J ℂ :=
  Matrix.of fun i j ↦ deriv (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s)) i j) 0
theorem pderivTime₂_def {D : ℕ} {I J : Type*} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → Matrix I J ℂ) (t₁ t₂ : TimeSeq D) :
    pderivTime₂ α F t₁ t₂ =
      Matrix.of fun i j ↦ deriv (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s)) i j) 0 := rfl
@[simp, grind =] theorem pderivTime₂_apply {D : ℕ} {I J : Type*} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → Matrix I J ℂ) (t₁ t₂ : TimeSeq D) (i : I) (j : J) :
    pderivTime₂ α F t₁ t₂ i j =
      deriv (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s)) i j) 0 := rfl

/-- Partial derivative `∂F/∂t_{1,α}` of a semi-infinite `GradedBlockMat`-valued function. -/
noncomputable def pderivBlockMat₁ {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) : GradedBlockMat D ℂ :=
  fun k l ↦ pderivTime₁ α (fun t₁' t₂' ↦ F t₁' t₂' k l) t₁ t₂
theorem pderivBlockMat₁_def {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₁ α F t₁ t₂ = fun k l ↦ pderivTime₁ α (fun t₁' t₂' ↦ F t₁' t₂' k l) t₁ t₂ := rfl
@[simp, grind =] theorem pderivBlockMat₁_apply {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (k l : ℕ) :
    pderivBlockMat₁ α F t₁ t₂ k l = pderivTime₁ α (fun t₁' t₂' ↦ F t₁' t₂' k l) t₁ t₂ := rfl

/-- Partial derivative `∂F/∂t_{2,α}` of a semi-infinite `GradedBlockMat`-valued function. -/
noncomputable def pderivBlockMat₂ {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) : GradedBlockMat D ℂ :=
  fun k l ↦ pderivTime₂ α (fun t₁' t₂' ↦ F t₁' t₂' k l) t₁ t₂
theorem pderivBlockMat₂_def {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₂ α F t₁ t₂ = fun k l ↦ pderivTime₂ α (fun t₁' t₂' ↦ F t₁' t₂' k l) t₁ t₂ := rfl
@[simp, grind =] theorem pderivBlockMat₂_apply {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) (k l : ℕ) :
    pderivBlockMat₂ α F t₁ t₂ k l = pderivTime₂ α (fun t₁' t₂' ↦ F t₁' t₂' k l) t₁ t₂ := rfl

/-- Partial derivative `∂v/∂t_{1,α}` of a `GradedBlockVec`-valued function of `(t₁, t₂)`. -/
noncomputable def pderivBlockVec₁ {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockVec D ℂ) (t₁ t₂ : TimeSeq D) : GradedBlockVec D ℂ :=
  fun k β ↦ deriv (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂ k β) 0
theorem pderivBlockVec₁_def {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockVec D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockVec₁ α F t₁ t₂ =
      fun k β ↦ deriv (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂ k β) 0 := rfl
@[simp, grind =] theorem pderivBlockVec₁_apply {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockVec D ℂ) (t₁ t₂ : TimeSeq D) (k : ℕ)
    (β : GradeIdx D k) :
    pderivBlockVec₁ α F t₁ t₂ k β =
      deriv (fun s : ℂ ↦ F (Function.update t₁ α (t₁ α + s)) t₂ k β) 0 := rfl

/-- Partial derivative `∂v/∂t_{2,α}` of a `GradedBlockVec`-valued function of `(t₁, t₂)`. -/
noncomputable def pderivBlockVec₂ {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockVec D ℂ) (t₁ t₂ : TimeSeq D) : GradedBlockVec D ℂ :=
  fun k β ↦ deriv (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s)) k β) 0
theorem pderivBlockVec₂_def {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockVec D ℂ) (t₁ t₂ : TimeSeq D) :
    pderivBlockVec₂ α F t₁ t₂ =
      fun k β ↦ deriv (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s)) k β) 0 := rfl
@[simp, grind =] theorem pderivBlockVec₂_apply {D : ℕ} (α : Fin D →₀ ℕ)
    (F : TimeSeq D → TimeSeq D → GradedBlockVec D ℂ) (t₁ t₂ : TimeSeq D) (k : ℕ)
    (β : GradeIdx D k) :
    pderivBlockVec₂ α F t₁ t₂ k β =
      deriv (fun s : ℂ ↦ F t₁ (Function.update t₂ α (t₂ α + s)) k β) 0 := rfl

theorem update_add_eq_add_update_zero {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ) (s : ℂ) :
    Function.update t γ (t γ + s) = t + Function.update (0 : TimeSeq D) γ s := by
  ext δ; by_cases h : δ = γ <;> simp [h]

theorem genCoeff_update_zero_single {D : ℕ} {γ : Fin D →₀ ℕ} (hγ : γ ≠ 0) (s : ℂ) :
    ∀ (n : ℕ) (δ : Fin D →₀ ℕ),
      genCoeff (Function.update (0 : TimeSeq D) γ s) n δ = if δ = n • γ then s ^ n else 0
  | 0, δ => by simp [genCoeff]
  | n + 1, δ => by
    dsimp only [genCoeff]
    by_cases heq : δ = (n + 1) • γ
    · subst heq
      have hlt : n • γ < (n + 1) • γ := lt_of_le_of_ne
        (by rw [succ_nsmul]; exact le_self_add) fun h ↦ hγ (by
          have h1 : n • γ + 0 = n • γ + γ := by rw [add_zero, ← succ_nsmul, h]
          exact (add_left_cancel h1).symm)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single (n • γ)
        (fun η _ hne ↦ by rw [genCoeff_update_zero_single hγ s n η,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_Iio.mpr hlt) hnot),
        genCoeff_update_zero_single hγ s n (n • γ), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        succ_nsmul, add_tsub_cancel_left, Function.update_self, pow_succ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      refine Finset.sum_eq_zero fun η hη ↦ ?_
      rw [genCoeff_update_zero_single hγ s n η]
      by_cases hη' : η = n • γ
      · subst hη'
        have hne : δ - n • γ ≠ γ := fun hs ↦ heq (calc
          δ = n • γ + (δ - n • γ) := (add_tsub_cancel_of_le (Finset.mem_Iio.mp hη).le).symm
          _ = n • γ + γ := by rw [hs]
          _ = (n + 1) • γ := (succ_nsmul γ n).symm)
        simp [hne]
      · simp [hη']

/-- Every entry of `vacuumWave` has genuine complex derivative `Λ^γ W^{(0)}(t)` along `t_γ`. -/
theorem hasDerivAt_vacuumWave {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    HasDerivAt (fun s : ℂ ↦ vacuumWave (Function.update t γ (t γ + s)) k l α β)
      (((spectralPow D γ).mul (vacuumWave t)) k l α β) (0 : ℂ) := by
  let z₀ : TimeSeq D := 0
  have hsingle : ∀ (m : ℕ) (δ : GradeIdx D m),
      HasDerivAt (fun s : ℂ ↦ vacuumWave (Function.update z₀ γ s) k m α δ)
        (spectralPow D γ k m α δ) 0 := fun m δ ↦ by
    by_cases hγ : γ = 0
    · subst hγ
      have hfn : (fun s : ℂ ↦ vacuumWave (Function.update z₀ 0 s) k m α δ) =
          fun s : ℂ ↦ Complex.exp s * (1 : GradedBlockMat D ℂ) k m α δ := by
        ext s
        have h0 : vacuumWave (Function.update z₀ 0 s) = Complex.exp s • 1 := by
          rw [vacuumWave_def, ← shiftMat_one, ← shiftMat_smul]; congr 1; ext η
          dsimp only [waveCoeff, Pi.smul_apply, smul_eq_mul]
          rw [Function.update_self, Finset.sum_range_succ']
          have hrest : (∑ n ∈ Finset.range η.degree,
              ((n + 1).factorial : ℂ)⁻¹ * genCoeff (Function.update z₀ 0 s) (n + 1) η) = 0 :=
            Finset.sum_eq_zero fun n _ ↦ by
              rw [show genCoeff (Function.update z₀ 0 s) (n + 1) η = 0 from
                Finset.sum_eq_zero fun ξ hξ ↦ by
                  have hne : η - ξ ≠ 0 := fun h ↦ (Finset.mem_Iio.mp hξ).ne
                    (le_antisymm (Finset.mem_Iio.mp hξ).le (tsub_eq_zero_iff_le.mp h))
                  rw [Function.update_of_ne hne]; simp [z₀], mul_zero]
          rw [hrest, zero_add]; by_cases hη : η = 0 <;> simp [genCoeff, hη]
        rw [h0, GradedBlockMat.smul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfn, spectralPow_zero]
      simpa using (Complex.hasDerivAt_exp 0).mul_const ((1 : GradedBlockMat D ℂ) k m α δ)
    · by_cases hle : α.val ≤ δ.val
      · have hfn : (fun s : ℂ ↦ vacuumWave (Function.update z₀ γ s) k m α δ) =
            fun s : ℂ ↦ ∑ n ∈ Finset.range ((δ.val - α.val).degree + 2),
              ((n.factorial : ℂ)⁻¹ * if δ.val - α.val = n • γ then 1 else 0) * s ^ n := by
          ext s; rw [vacuumWave_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h, waveCoeff_def,
            Function.update_of_ne (Ne.symm hγ), show z₀ 0 = 0 from rfl, Complex.exp_zero, one_mul]
          have htop : ((((δ.val - α.val).degree + 1).factorial : ℂ)⁻¹ *
              if δ.val - α.val = ((δ.val - α.val).degree + 1) • γ then (1 : ℂ) else 0) *
              s ^ ((δ.val - α.val).degree + 1) = 0 := by
            have hne : δ.val - α.val ≠ ((δ.val - α.val).degree + 1) • γ := fun heq ↦ by
              have hpos : 0 < γ.degree :=
                Nat.pos_of_ne_zero (by simpa [Finsupp.degree_eq_zero_iff] using hγ)
              have hd := congrArg Finsupp.degree heq
              rw [map_nsmul, smul_eq_mul] at hd; nlinarith
            simp [hne]
          rw [Finset.sum_range_succ (n := (δ.val - α.val).degree + 1), htop, add_zero]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [genCoeff_update_zero_single hγ s n (δ.val - α.val)]; split_ifs <;> ring
        rw [hfn]
        refine (HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n (0 : ℂ)).const_mul _).congr_deriv ?_
        rw [Finset.sum_eq_single 1 (fun n _ hn1 ↦ by rcases n with _ | _ | n <;> simp at hn1 ⊢)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
        rw [spectralPow_apply]; by_cases h : α.val + γ = δ.val
        · have hs : δ.val - α.val = γ := by rw [← h, add_tsub_cancel_left]
          simp [h, hs]
        · have hs : δ.val - α.val ≠ γ := fun heq ↦ h (by rw [← heq, add_tsub_cancel_of_le hle])
          simp [h, hs]
      · have hfn : (fun s : ℂ ↦ vacuumWave (Function.update z₀ γ s) k m α δ) = fun _ ↦ 0 :=
          funext fun s ↦ by rw [vacuumWave_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        have hsp : spectralPow D γ k m α δ = 0 := by
          rw [spectralPow_apply]
          exact ite_eq_right_iff.mpr fun (h : α.val + γ = δ.val) ↦ absurd (h ▸ le_self_add) hle
        rw [hfn, hsp]; exact hasDerivAt_const (0 : ℂ) (0 : ℂ)
  have hfn : (fun s : ℂ ↦ vacuumWave (Function.update t γ (t γ + s)) k l α β) =
      fun s : ℂ ↦ ∑ m ∈ Finset.range (l + 1), ∑ δ : GradeIdx D m,
        vacuumWave (Function.update z₀ γ s) k m α δ * vacuumWave t m l δ β := funext fun s ↦ by
    rw [update_add_eq_add_update_zero, add_comm t, vacuumWave_add,
      GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_vacuumWave t),
      Matrix.sum_apply]
    exact Finset.sum_congr rfl fun m _ ↦ Matrix.mul_apply
  rw [hfn, GradedBlockMat.mul_apply_of_isUpperTriangular_right _ (isUpperTriangular_vacuumWave t),
    Matrix.sum_apply]
  refine (HasDerivAt.fun_sum fun m _ ↦ HasDerivAt.fun_sum fun δ _ ↦
    (hsingle m δ).mul_const (vacuumWave t m l δ β)).congr_deriv ?_
  exact (Finset.sum_congr rfl fun m _ ↦ Matrix.mul_apply).symm

/-- Partial derivative `∂(W^{(0)}(t₁))/∂t_{1,α} = Λ^α W^{(0)}(t₁)`. -/
theorem pderivBlockMat₁_vacuumWave {D : ℕ} (α : Fin D →₀ ℕ) (t₁ t₂ : TimeSeq D) :
    pderivBlockMat₁ α (fun t₁' _ ↦ vacuumWave t₁') t₁ t₂ =
      (spectralPow D α).mul (vacuumWave t₁) :=
  GradedBlockMat.ext_entry fun k l α' β' ↦ (hasDerivAt_vacuumWave t₁ α k l α' β').deriv

/-! ### Entire time sequences, exponentially bounded Gram matrices, and holomorphic flows -/

/-- A time sequence `t : TimeSeq D` defines an entire power series on `ℂ^D` if
`∑_γ ‖t γ‖ R^{|γ|} < ∞` for every `R ≥ 0`. Every finitely supported `t` satisfies this. -/
def IsEntireTime {D : ℕ} (t : TimeSeq D) : Prop :=
  ∀ R : ℝ, 0 ≤ R → Summable fun γ : Fin D →₀ ℕ ↦ ‖t γ‖ * R ^ γ.degree
theorem isEntireTime_iff {D : ℕ} (t : TimeSeq D) :
    IsEntireTime t ↔ ∀ R : ℝ, 0 ≤ R → Summable fun γ : Fin D →₀ ℕ ↦ ‖t γ‖ * R ^ γ.degree :=
  Iff.rfl

theorem IsEntireTime.of_finite_support {D : ℕ} {t : TimeSeq D} (ht : (Function.support t).Finite) :
    IsEntireTime t := fun R _ ↦
  summable_of_ne_finset_zero (s := ht.toFinset) fun γ hnot ↦ by
    have h0 : t γ = 0 := by by_contra hne; exact hnot (ht.mem_toFinset.mpr hne)
    simp [h0]

@[simp] theorem isEntireTime_zero {D : ℕ} : IsEntireTime (0 : TimeSeq D) :=
  IsEntireTime.of_finite_support (by simp)

theorem IsEntireTime.neg {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t) : IsEntireTime (-t) :=
  fun R hR ↦ by simpa using ht R hR

theorem IsEntireTime.add {D : ℕ} {t s : TimeSeq D} (ht : IsEntireTime t) (hs : IsEntireTime s) :
    IsEntireTime (t + s) := fun R hR ↦
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    (fun _ ↦ (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR _)).trans_eq
      (add_mul _ _ _))
    ((ht R hR).add (hs R hR))

theorem IsEntireTime.sub {D : ℕ} {t s : TimeSeq D} (ht : IsEntireTime t) (hs : IsEntireTime s) :
    IsEntireTime (t - s) := by rw [sub_eq_add_neg]; exact ht.add hs.neg

theorem IsEntireTime.update {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t) (α : Fin D →₀ ℕ)
    (c : ℂ) : IsEntireTime (Function.update t α c) := by
  have heq : Function.update t α c = t + Function.update (0 : TimeSeq D) α (c - t α) := by
    ext β; by_cases h : β = α <;> simp [h]
  rw [heq]; exact ht.add (IsEntireTime.of_finite_support ((Set.finite_singleton α).subset
    fun β hβ ↦ by by_contra hne; exact hβ (by rw [Function.update_of_ne hne, Pi.zero_apply])))

/-- Value `t(z) = ∑'_γ t_γ z^γ` of a time power series at `z ∈ ℂ^D`. -/
noncomputable def evalTimeSeries {D : ℕ} (t : TimeSeq D) (z : Fin D → ℂ) : ℂ :=
  ∑' γ : Fin D →₀ ℕ, t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1)
theorem evalTimeSeries_def {D : ℕ} (t : TimeSeq D) (z : Fin D → ℂ) :
    evalTimeSeries t z =
      ∑' γ : Fin D →₀ ℕ, t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1) := rfl
@[simp] theorem evalTimeSeries_zero {D : ℕ} (z : Fin D → ℂ) :
    evalTimeSeries (0 : TimeSeq D) z = 0 := by simp [evalTimeSeries_def]

private theorem norm_eval_monomial_le {D : ℕ} (z : Fin D → ℂ) {R : ℝ}
    (hz : ∀ a : Fin D, ‖z a‖ ≤ R) (γ : Fin D →₀ ℕ) :
    ‖MvPolynomial.eval z (MvPolynomial.monomial γ (1 : ℂ))‖ ≤ R ^ γ.degree := by
  let γ' : GradeIdx D γ.degree := ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩
  have hpow : (∏ a : Fin D, R ^ γ'.val a) = R ^ γ.degree := by
    rw [Finset.prod_pow_eq_pow_sum, γ'.sum_val]
  change ‖monomialEvalVec z γ.degree γ'‖ ≤ _
  rw [monomialEvalVec_eq_prod, norm_prod, ← hpow]
  gcongr with a; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz a) _

theorem summable_evalTimeSeries {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (z : Fin D → ℂ) :
    Summable fun γ : Fin D →₀ ℕ ↦ t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1) := by
  let R : ℝ := 1 + ∑ a : Fin D, ‖z a‖
  have hsum_nn : 0 ≤ ∑ a : Fin D, ‖z a‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hz : ∀ a : Fin D, ‖z a‖ ≤ R := fun a ↦
    le_trans (Finset.single_le_sum (f := fun b ↦ ‖z b‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ a)) (by dsimp [R]; linarith)
  refine Summable.of_norm_bounded (ht R (by dsimp [R]; linarith)) fun γ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_eval_monomial_le z hz γ) (norm_nonneg _)

theorem evalTimeSeries_add {D : ℕ} {t s : TimeSeq D} (ht : IsEntireTime t) (hs : IsEntireTime s)
    (z : Fin D → ℂ) :
    evalTimeSeries (t + s) z = evalTimeSeries t z + evalTimeSeries s z := by
  simp only [evalTimeSeries_def, Pi.add_apply, add_mul]
  exact (summable_evalTimeSeries ht z).tsum_add (summable_evalTimeSeries hs z)

@[simp] theorem evalTimeSeries_neg {D : ℕ} (t : TimeSeq D) (z : Fin D → ℂ) :
    evalTimeSeries (-t) z = -evalTimeSeries t z := by
  simp only [evalTimeSeries_def, Pi.neg_apply, neg_mul, tsum_neg]

theorem evalTimeSeries_of_finite_support {D : ℕ} {t : TimeSeq D} (s : Finset (Fin D →₀ ℕ))
    (hs : ∀ γ ∉ s, t γ = 0) (z : Fin D → ℂ) :
    evalTimeSeries t z = ∑ γ ∈ s, t γ * MvPolynomial.eval z (MvPolynomial.monomial γ 1) :=
  tsum_eq_sum fun γ hγ ↦ by rw [hs γ hγ, zero_mul]

theorem hasDerivAt_evalTimeSeries {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (γ : Fin D →₀ ℕ) (z : Fin D → ℂ) :
    HasDerivAt (fun s : ℂ ↦ evalTimeSeries (Function.update t γ (t γ + s)) z)
      (MvPolynomial.eval z (MvPolynomial.monomial γ 1)) 0 := by
  have hfn : (fun s : ℂ ↦ evalTimeSeries (Function.update t γ (t γ + s)) z) =
      fun s : ℂ ↦ evalTimeSeries t z + s * MvPolynomial.eval z (MvPolynomial.monomial γ 1) := by
    ext s
    have hsingle : evalTimeSeries (Function.update (0 : TimeSeq D) γ s) z =
        s * MvPolynomial.eval z (MvPolynomial.monomial γ 1) := by
      rw [evalTimeSeries_of_finite_support {γ} (fun δ hδ ↦ by
        rw [Function.update_of_ne (Finset.mem_singleton.not.mp hδ), Pi.zero_apply]),
        Finset.sum_singleton, Function.update_self]
    rw [update_add_eq_add_update_zero,
      evalTimeSeries_add ht ((isEntireTime_zero (D := D)).update γ s), hsingle]
  rw [hfn]
  simpa using (hasDerivAt_id (0 : ℂ)).mul_const (MvPolynomial.eval z (MvPolynomial.monomial γ 1))
    |>.const_add (evalTimeSeries t z)

theorem tsum_comm_nonneg {α β : Type*} {g : α → β → ℝ}
    (hg_nn : ∀ a b, 0 ≤ g a b) (hg_row : ∀ a, Summable (g a))
    (hg_outer : Summable fun a ↦ ∑' b, g a b) :
    (∀ b, Summable fun a ↦ g a b) ∧ (Summable fun b ↦ ∑' a, g a b) ∧
      (∑' b, ∑' a, g a b) = ∑' a, ∑' b, g a b := by
  have hprod : Summable (Function.uncurry g) :=
    (summable_prod_of_nonneg fun ab ↦ hg_nn ab.1 ab.2).mpr ⟨hg_row, hg_outer⟩
  have hswap : Summable (Function.uncurry fun b a ↦ g a b) :=
    (Equiv.prodComm β α).summable_iff.mpr hprod
  obtain ⟨hcol, hcol_sum⟩ :=
    (summable_prod_of_nonneg fun ba : β × α ↦ hg_nn ba.2 ba.1).mp hswap
  exact ⟨hcol, hcol_sum, hprod.tsum_comm' hg_row hcol⟩

theorem tsum_comm_of_norm_le {α β : Type*} {f : α → β → ℂ} {g : α → β → ℝ}
    (hg_nn : ∀ a b, 0 ≤ g a b) (hfg : ∀ a b, ‖f a b‖ ≤ g a b)
    (hg_row : ∀ a, Summable (g a)) (hg_outer : Summable fun a ↦ ∑' b, g a b) :
    (∀ b, Summable fun a ↦ f a b) ∧ (Summable fun b ↦ ∑' a, f a b) ∧
      (∑' b, ∑' a, f a b) = ∑' a, ∑' b, f a b := by
  obtain ⟨hcolR, hcol_sumR, _⟩ := tsum_comm_nonneg hg_nn hg_row hg_outer
  have hprod : Summable (Function.uncurry f) := Summable.of_norm_bounded
    ((summable_prod_of_nonneg fun ab ↦ hg_nn ab.1 ab.2).mpr ⟨hg_row, hg_outer⟩)
    fun ab ↦ hfg ab.1 ab.2
  have hcol_norm : ∀ b, Summable fun a ↦ ‖f a b‖ := fun b ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ hfg a b) (hcolR b)
  have hcol : ∀ b, Summable fun a ↦ f a b := fun b ↦ Summable.of_norm (hcol_norm b)
  refine ⟨hcol, Summable.of_norm_bounded hcol_sumR fun b ↦ ?_,
    hprod.tsum_comm' (fun a ↦ Summable.of_norm_bounded (hg_row a) (hfg a)) hcol⟩
  exact (norm_tsum_le_tsum_norm (hcol_norm b)).trans
    ((hcol_norm b).tsum_le_tsum (fun a ↦ hfg a b) (hcolR b))

private def gradeSigmaEquiv (D : ℕ) : (Σ m : ℕ, GradeIdx D m) ≃ (Fin D →₀ ℕ) where
  toFun p := p.2.val
  invFun γ := ⟨γ.degree, ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩⟩
  left_inv := fun ⟨m, ⟨γ, hγ⟩⟩ ↦ by
    have hm : γ.degree = m := (Finsupp.degree_eq_sum γ).trans hγ; subst hm; rfl
  right_inv _ := rfl

theorem tsum_lt_conv_bound {D : ℕ} {a b : (Fin D →₀ ℕ) → ℝ}
    (ha0 : ∀ δ, 0 ≤ a δ) (hb0 : ∀ η, 0 ≤ b η) (ha : Summable a) (hb : Summable b) :
    let g : (Fin D →₀ ℕ) → (Fin D →₀ ℕ) → ℝ := fun δ γ ↦ if δ < γ then a δ * b (γ - δ) else 0
    (∀ δ γ, 0 ≤ g δ γ) ∧ (∀ δ, Summable (g δ) ∧ (∑' γ, g δ γ) ≤ a δ * ∑' η, b η) ∧
      (Summable fun δ ↦ ∑' γ, g δ γ) ∧ (Summable fun γ ↦ ∑' δ, g δ γ) ∧
      (∑' γ, ∑' δ, g δ γ) ≤ (∑' δ, a δ) * (∑' η, b η) := by
  intro g
  have hgnn : ∀ δ γ, 0 ≤ g δ γ := fun δ γ ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (ha0 _) (hb0 _)
    · exact le_rfl
  have hrow : ∀ δ, Summable (g δ) ∧ (∑' γ, g δ γ) ≤ a δ * ∑' η, b η := fun δ ↦ by
    have hsupp : ∀ γ ∉ Set.range (fun η ↦ δ + η), g δ γ = 0 := fun γ hnot ↦
      ite_eq_right_iff.mpr fun hlt ↦ False.elim (hnot ⟨γ - δ, add_tsub_cancel_of_le hlt.le⟩)
    have hle : ∀ η, g δ (δ + η) ≤ a δ * b η := fun η ↦ by
      dsimp only [g]; split_ifs
      · rw [add_tsub_cancel_left]
      · exact mul_nonneg (ha0 _) (hb0 _)
    have hc := Summable.of_nonneg_of_le (fun η ↦ hgnn δ (δ + η)) hle (hb.mul_left _)
    refine ⟨((add_right_injective δ).summable_iff hsupp).mp hc, ?_⟩
    rw [← (add_right_injective δ).tsum_eq (Function.support_subset_iff'.mpr hsupp)]
    exact (hc.tsum_le_tsum hle (hb.mul_left _)).trans_eq tsum_mul_left
  have houter : Summable fun δ ↦ ∑' γ, g δ γ :=
    Summable.of_nonneg_of_le (fun δ ↦ tsum_nonneg fun γ ↦ hgnn δ γ) (fun δ ↦ (hrow δ).2)
      (ha.mul_right _)
  obtain ⟨_, hcol_sum, hcomm⟩ := tsum_comm_nonneg hgnn (fun δ ↦ (hrow δ).1) houter
  refine ⟨hgnn, hrow, houter, hcol_sum, ?_⟩
  rw [hcomm, ← tsum_mul_right]; exact houter.tsum_le_tsum (fun δ ↦ (hrow δ).2) (ha.mul_right _)

theorem genCoeff_norm_summable {D : ℕ} (t : TimeSeq D)
    {u : (Fin D →₀ ℕ) → ℝ} {R : ℝ} (hR : 1 ≤ R) (hu : ∀ γ, ‖t γ‖ ≤ u γ)
    (hsum : Summable fun γ : Fin D →₀ ℕ ↦ u γ * R ^ γ.degree) :
    ∀ n : ℕ, (Summable fun γ : Fin D →₀ ℕ ↦ ‖genCoeff t n γ‖ * R ^ γ.degree) ∧
      (∑' γ : Fin D →₀ ℕ, ‖genCoeff t n γ‖ * R ^ γ.degree) ≤
        (∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree) ^ n
  | 0 => by
    have h0 : ∀ γ : Fin D →₀ ℕ, γ ≠ 0 → ‖genCoeff t 0 γ‖ * R ^ γ.degree = 0 := fun γ h ↦ by
      simp [genCoeff, h]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun γ hγ ↦
      h0 γ (Finset.mem_singleton.not.mp hγ), by rw [tsum_eq_single 0 h0]; simp [genCoeff]⟩
  | n + 1 => by
    let U := ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree
    have hR0 : 0 ≤ R := by linarith
    have hu0 : ∀ γ, 0 ≤ u γ := fun γ ↦ (norm_nonneg _).trans (hu γ)
    obtain ⟨ih_sum, ih_le⟩ := genCoeff_norm_summable t hR hu hsum n
    obtain ⟨_, _, _, hcol_sum, hbound⟩ := tsum_lt_conv_bound
      (a := fun δ ↦ ‖genCoeff t n δ‖ * R ^ δ.degree) (b := fun η ↦ u η * R ^ η.degree)
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _))
      (fun _ ↦ mul_nonneg (hu0 _) (pow_nonneg hR0 _)) ih_sum hsum
    have hpt : ∀ γ : Fin D →₀ ℕ, ‖genCoeff t (n + 1) γ‖ * R ^ γ.degree ≤
        ∑' δ, if δ < γ then (‖genCoeff t n δ‖ * R ^ δ.degree) *
          (u (γ - δ) * R ^ (γ - δ).degree) else 0 := fun γ ↦ by
      dsimp only [genCoeff]
      rw [tsum_eq_sum (s := Finset.Iio γ) fun δ hδ ↦
        ite_eq_right_iff.mpr fun (hc : δ < γ) ↦ absurd (Finset.mem_Iio.mpr hc) hδ]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR0 _)).trans ?_
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun δ hδ ↦ ?_
      have hlt := Finset.mem_Iio.mp hδ
      have ⟨_, hdeg⟩ := degree_sub_pos_of_lt hlt
      rw [ite_eq_left hlt, norm_mul, ← hdeg, pow_add]
      calc ‖genCoeff t n δ‖ * ‖t (γ - δ)‖ * (R ^ δ.degree * R ^ (γ - δ).degree)
          = (‖genCoeff t n δ‖ * R ^ δ.degree) * (‖t (γ - δ)‖ * R ^ (γ - δ).degree) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hu _) (pow_nonneg hR0 _))
            (mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _))
    have hcur := Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) hpt hcol_sum
    exact ⟨hcur, ((hcur.tsum_le_tsum hpt hcol_sum).trans hbound).trans
      ((mul_le_mul_of_nonneg_right ih_le (tsum_nonneg fun γ ↦
        mul_nonneg (hu0 γ) (pow_nonneg hR0 _))).trans_eq (by ring))⟩

theorem waveCoeff_norm_summable {D : ℕ} (t : TimeSeq D)
    {u : (Fin D →₀ ℕ) → ℝ} {R : ℝ} (hR : 1 ≤ R) (hu : ∀ γ, ‖t γ‖ ≤ u γ)
    (hsum : Summable fun γ : Fin D →₀ ℕ ↦ u γ * R ^ γ.degree) :
    (Summable fun γ : Fin D →₀ ℕ ↦ ‖waveCoeff t γ‖ * R ^ γ.degree) ∧
      (∑' γ : Fin D →₀ ℕ, ‖waveCoeff t γ‖ * R ^ γ.degree) ≤
        Real.exp (u 0 + ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree) := by
  let U := ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree
  have hR0 : 0 ≤ R := by linarith
  let h : ℕ → (Fin D →₀ ℕ) → ℝ := fun n γ ↦ (n.factorial : ℝ)⁻¹ * (‖genCoeff t n γ‖ * R ^ γ.degree)
  have hh_nn : ∀ n γ, 0 ≤ h n γ := fun _ _ ↦ by dsimp only [h]; positivity
  have hexp_sum : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * U ^ n :=
    (Real.summable_pow_div_factorial U).congr fun n ↦ by rw [div_eq_mul_inv, mul_comm]
  have hh_le : ∀ n, (∑' γ, h n γ) ≤ (n.factorial : ℝ)⁻¹ * U ^ n := fun n ↦ by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (genCoeff_norm_summable t hR hu hsum n).2 (by positivity)
  have hh_outer := Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun γ ↦ hh_nn n γ) hh_le hexp_sum
  obtain ⟨hcol, hcol_sum, hcomm⟩ := tsum_comm_nonneg hh_nn
    (fun n ↦ (genCoeff_norm_summable t hR hu hsum n).1.mul_left _) hh_outer
  have hpt : ∀ γ, ‖waveCoeff t γ‖ * R ^ γ.degree ≤ Real.exp (u 0) * ∑' n, h n γ := fun γ ↦ by
    dsimp only [waveCoeff]; rw [norm_mul, Complex.norm_exp, mul_assoc]
    refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm (t 0)).trans (hu 0))) ?_
      (mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) (Real.exp_nonneg _)
    calc ‖∑ n ∈ Finset.range (γ.degree + 1), (n.factorial : ℂ)⁻¹ * genCoeff t n γ‖ * R ^ γ.degree
        ≤ (∑ n ∈ Finset.range (γ.degree + 1), ‖(n.factorial : ℂ)⁻¹ * genCoeff t n γ‖) *
            R ^ γ.degree := mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR0 _)
      _ = ∑ n ∈ Finset.range (γ.degree + 1), h n γ := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul, norm_inv, Complex.norm_natCast, mul_assoc]
      _ ≤ ∑' n, h n γ := (hcol γ).sum_le_tsum _ fun n _ ↦ hh_nn n γ
  have hcur := Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) hpt (hcol_sum.mul_left _)
  refine ⟨hcur, ?_⟩
  calc (∑' γ, ‖waveCoeff t γ‖ * R ^ γ.degree)
      ≤ ∑' γ, Real.exp (u 0) * ∑' n, h n γ := hcur.tsum_le_tsum hpt (hcol_sum.mul_left _)
    _ = Real.exp (u 0) * ∑' n, ∑' γ, h n γ := by rw [tsum_mul_left, hcomm]
    _ ≤ Real.exp (u 0) * ∑' n, (n.factorial : ℝ)⁻¹ * U ^ n :=
        mul_le_mul_of_nonneg_left (hh_outer.tsum_le_tsum hh_le hexp_sum) (Real.exp_nonneg _)
    _ = Real.exp (u 0 + U) := by
        rw [Real.exp_add]; congr 1; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]; rfl

/-- Uniform exponential row-sum majorant for `vacuumWave t`. -/
theorem vacuumWave_row_norm_summable {D : ℕ} (t : TimeSeq D)
    {u : (Fin D →₀ ℕ) → ℝ} {R : ℝ} (hR : 1 ≤ R) (hu : ∀ γ, ‖t γ‖ ≤ u γ)
    (hsum : Summable fun γ : Fin D →₀ ℕ ↦ u γ * R ^ γ.degree) (k : ℕ) (α : GradeIdx D k) :
    (Summable fun m : ℕ ↦ (∑ β : GradeIdx D m, ‖vacuumWave t k m α β‖) * R ^ m) ∧
      (∑' m : ℕ, (∑ β : GradeIdx D m, ‖vacuumWave t k m α β‖) * R ^ m) ≤
        Real.exp (u 0 + ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree) * R ^ k := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨hw_sum, hw_le⟩ := waveCoeff_norm_summable t hR hu hsum
  let f : (Fin D →₀ ℕ) → ℝ := fun β ↦
    if α.val ≤ β then ‖waveCoeff t (β - α.val)‖ * R ^ β.degree else 0
  have hf_supp : ∀ β ∉ Set.range (fun γ ↦ α.val + γ), f β = 0 := fun β hnot ↦
    ite_eq_right_iff.mpr fun hle ↦ False.elim (hnot ⟨β - α.val, add_tsub_cancel_of_le hle⟩)
  have hf_app : ∀ γ, f (α.val + γ) = (‖waveCoeff t γ‖ * R ^ γ.degree) * R ^ k := fun γ ↦ by
    dsimp only [f]
    rw [ite_eq_left le_self_add, add_tsub_cancel_left, map_add, α.degree_val, pow_add]; ring
  have hf_sum : Summable f := ((add_right_injective α.val).summable_iff hf_supp).mp
    ((hw_sum.mul_right (R ^ k)).congr fun γ ↦ (hf_app γ).symm)
  have hsig_eq : ∀ p : Σ m : ℕ, GradeIdx D m,
      ‖vacuumWave t k p.1 α p.2‖ * R ^ p.1 = f (gradeSigmaEquiv D p) := fun ⟨m, β⟩ ↦ by
    change ‖vacuumWave t k m α β‖ * R ^ m =
      if α.val ≤ β.val then ‖waveCoeff t (β.val - α.val)‖ * R ^ β.val.degree else 0
    rw [vacuumWave_apply, β.degree_val]; split_ifs <;> simp
  have hsig_sum := ((gradeSigmaEquiv D).summable_iff.mpr hf_sum).congr fun p ↦ (hsig_eq p).symm
  have hpart := (summable_sigma_of_nonneg (fun _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _))).mp hsig_sum
  have hrow_eq : (fun m : ℕ ↦ (∑ β : GradeIdx D m, ‖vacuumWave t k m α β‖) * R ^ m) =
      fun m : ℕ ↦ ∑' β : GradeIdx D m, ‖vacuumWave t k m α β‖ * R ^ m := by
    ext m; rw [tsum_fintype, Finset.sum_mul]
  rw [hrow_eq]; refine ⟨hpart.2, ?_⟩
  rw [(hsig_sum.tsum_sigma' hpart.1).symm, tsum_congr hsig_eq, (gradeSigmaEquiv D).tsum_eq,
    ← (add_right_injective α.val).tsum_eq (Function.support_subset_iff'.mpr hf_supp)]
  simp_rw [hf_app]; rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hw_le (pow_nonneg hR0 _)

/-! ### Exponentially bounded Gram matrices and perturbed Toda flows -/

/-- A Gram matrix `G` is exponentially bounded if `‖G_{[k],[l],α,β}‖ ≤ C R^{k + l}` for some
constants `C ≥ 0`, `R ≥ 1`. Every compactly supported positive measure satisfies this. -/
def IsExpBoundedMat {D : ℕ} (G : GradedBlockMat D ℂ) : Prop :=
  ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l)

theorem isExpBoundedMat_iff {D : ℕ} (G : GradedBlockMat D ℂ) :
    IsExpBoundedMat G ↔ ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l) :=
  Iff.rfl

theorem IsExpBoundedMat.transpose {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G) :
    IsExpBoundedMat G.transpose :=
  let ⟨C, R, hC, hR, hb⟩ := hG
  ⟨C, R, hC, hR, fun k l α β ↦ by rw [add_comm k l]; exact hb l k β α⟩

/-- Perturbed Gram matrix `G(t) = W_1^{(0)}(t_1) G (W_2^{(0)}(t_2))^{-⊤}` (Eq. (4.4)). -/
noncomputable def todaGram {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    GradedBlockMat D ℂ :=
  ((vacuumWave t₁).mul G).mul (vacuumWave (-t₂)).transpose

theorem todaGram_def {D : ℕ} (G : GradedBlockMat D ℂ) (t₁ t₂ : TimeSeq D) :
    todaGram G t₁ t₂ = ((vacuumWave t₁).mul G).mul (vacuumWave (-t₂)).transpose := rfl

@[simp] theorem todaGram_zero {D : ℕ} (G : GradedBlockMat D ℂ) : todaGram G 0 0 = G := by
  simp [todaGram_def]

private theorem matrix_tsum_apply {I J : Type*} {f : ℕ → Matrix I J ℂ} (hf : Summable f)
    (i : I) (j : J) : (∑' m, f m) i j = ∑' m, f m i j := by
  let g : ℕ → I → J → ℂ := fun m ↦ f m
  have hg : Summable g := hf
  change (∑' m, g m) i j = ∑' m, g m i j
  rw [Pi.tsum_apply hg, Pi.tsum_apply (Pi.summable.mp hg i)]

theorem norm_vacuumWave_mul_le {D : ℕ} {G : GradedBlockMat D ℂ} {t : TimeSeq D}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    {u : (Fin D →₀ ℕ) → ℝ} (hu : ∀ γ, ‖t γ‖ ≤ u γ)
    (hsum : Summable fun γ : Fin D →₀ ℕ ↦ u γ * R ^ γ.degree) (k l : ℕ) :
    (Summable fun m : ℕ ↦ vacuumWave t k m * G m l) ∧
      ∀ (α : GradeIdx D k) (β : GradeIdx D l),
        ((vacuumWave t).mul G) k l α β = ∑' m : ℕ, (vacuumWave t k m * G m l) α β ∧
        ‖((vacuumWave t).mul G) k l α β‖ ≤
          (C * Real.exp (u 0 + ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree)) * R ^ (k + l) := by
  have hR0 : 0 ≤ R := by linarith
  have hterm : ∀ α β, Summable (fun m : ℕ ↦ ‖(vacuumWave t k m * G m l) α β‖) ∧
      (∑' m : ℕ, ‖(vacuumWave t k m * G m l) α β‖) ≤
        (C * Real.exp (u 0 + ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree)) * R ^ (k + l) := fun α β ↦ by
    obtain ⟨hw_sum, hw_le⟩ := vacuumWave_row_norm_summable t hR hu hsum k α
    have hpt : ∀ m : ℕ, ‖(vacuumWave t k m * G m l) α β‖ ≤
        (C * R ^ l) * ((∑ γ : GradeIdx D m, ‖vacuumWave t k m α γ‖) * R ^ m) := fun m ↦ by
      rw [Matrix.mul_apply]
      calc ‖∑ γ : GradeIdx D m, vacuumWave t k m α γ * G m l γ β‖
          ≤ ∑ γ : GradeIdx D m, ‖vacuumWave t k m α γ‖ * (C * R ^ (m + l)) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb m l γ β) (norm_nonneg _))
        _ = (C * R ^ l) * ((∑ γ : GradeIdx D m, ‖vacuumWave t k m α γ‖) * R ^ m) := by
            rw [← Finset.sum_mul, pow_add]; ring
    have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hw_sum.mul_left _)
    refine ⟨hnorm, ?_⟩
    calc (∑' m : ℕ, ‖(vacuumWave t k m * G m l) α β‖)
        ≤ (C * R ^ l) * ∑' m : ℕ, (∑ γ : GradeIdx D m, ‖vacuumWave t k m α γ‖) * R ^ m :=
          (hnorm.tsum_le_tsum hpt (hw_sum.mul_left _)).trans_eq tsum_mul_left
      _ ≤ (C * R ^ l) * (Real.exp (u 0 + ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree) * R ^ k) :=
          mul_le_mul_of_nonneg_left hw_le (mul_nonneg hC (pow_nonneg hR0 _))
      _ = (C * Real.exp (u 0 + ∑' γ : Fin D →₀ ℕ, u γ * R ^ γ.degree)) * R ^ (k + l) := by
          rw [pow_add]; ring
  have hmat : Summable fun m : ℕ ↦ vacuumWave t k m * G m l :=
    Pi.summable.mpr fun α ↦ Pi.summable.mpr fun β ↦ Summable.of_norm (hterm α β).1
  refine ⟨hmat, fun α β ↦ ?_⟩
  have hentry : ((vacuumWave t).mul G) k l α β = ∑' m : ℕ, (vacuumWave t k m * G m l) α β := by
    rw [GradedBlockMat.mul_def, matrix_tsum_apply hmat]
  exact ⟨hentry, hentry ▸ (norm_tsum_le_tsum_norm (hterm α β).1).trans (hterm α β).2⟩

theorem vacuumWave_mul_expBounded {D : ℕ} {G : GradedBlockMat D ℂ} {t : TimeSeq D}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hb : ∀ k l α β, ‖G k l α β‖ ≤ C * R ^ (k + l))
    (ht : IsEntireTime t) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k l α β, ‖((vacuumWave t).mul G) k l α β‖ ≤ C' * R ^ (k + l) :=
  ⟨C * Real.exp (‖t 0‖ + ∑' γ : Fin D →₀ ℕ, ‖t γ‖ * R ^ γ.degree),
    mul_nonneg hC (Real.exp_nonneg _), fun k l α β ↦
      (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) (ht R (by linarith)) k l).2 α β |>.2⟩

theorem isExpBoundedMat_todaGram {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    IsExpBoundedMat (todaGram G t₁ t₂) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht₁
  obtain ⟨C₂, hC₂, hb₂⟩ := vacuumWave_mul_expBounded hC₁ hR
    (fun k l α β ↦ by rw [add_comm k l]; exact hb₁ l k β α) ht₂.neg
  refine ⟨C₂, R, hC₂, hR, fun k l α β ↦ ?_⟩
  have htr : todaGram G t₁ t₂ k l α β =
      ((vacuumWave (-t₂)).mul ((vacuumWave t₁).mul G).transpose) l k β α := by
    have h := congrArg (fun M : GradedBlockMat D ℂ ↦ M l k β α)
      (GradedBlockMat.transpose_mul ((vacuumWave t₁).mul G) (vacuumWave (-t₂)).transpose)
    simpa only [todaGram_def, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
      GradedBlockMat.transpose_transpose] using h
  rw [htr, add_comm k l]; exact hb₂ l k β α

private theorem sum_prod_norm_bound {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (C R : ℝ) (m n : ℕ) :
    (∑ i : I, ∑ j : J, a i * (C * R ^ (m + n)) * b j) =
      C * ((∑ i : I, a i) * R ^ m) * ((∑ j : J, b j) * R ^ n) := by
  rw [mul_assoc, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring

private theorem sum_mul_tsum_finset {I : Type*} {J : ℕ → Type*} [Fintype I] [∀ n, Fintype (J n)]
    (a : I → ℂ) (b : ∀ n : ℕ, I → J n → ℂ)
    (hsum : ∀ i : I, Summable fun n : ℕ ↦ ∑ j : J n, b n i j) :
    (∑ i : I, a i * ∑' n : ℕ, ∑ j : J n, b n i j) =
      ∑' n : ℕ, ∑ i : I, ∑ j : J n, a i * b n i j := by
  have h1 : ∀ i : I, a i * (∑' n : ℕ, ∑ j : J n, b n i j) =
      ∑' n : ℕ, ∑ j : J n, a i * b n i j := fun i ↦ by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ Finset.mul_sum Finset.univ (b n i) (a i)
  simp_rw [h1]
  exact (Summable.tsum_finsetSum fun i _ ↦
    ((hsum i).mul_left (a i)).congr fun n ↦ Finset.mul_sum Finset.univ (b n i) (a i)).symm

/-- Fubini associativity `(W^{(0)}(s) M) W^{(0)}(r)ᵀ = W^{(0)}(s) (M W^{(0)}(r)ᵀ)` for entire
`s, r` and exponentially bounded `M`. -/
theorem vacuumWave_mul_transpose_assoc {D : ℕ} {M : GradedBlockMat D ℂ} (hM : IsExpBoundedMat M)
    {s r : TimeSeq D} (hs : IsEntireTime s) (hr : IsEntireTime r) :
    ((vacuumWave s).mul M).mul (vacuumWave r).transpose =
      (vacuumWave s).mul (M.mul (vacuumWave r).transpose) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hM
  have hR0 : 0 ≤ R := by linarith
  refine GradedBlockMat.ext_entry fun k l α β ↦ ?_
  obtain ⟨hs_sum, _⟩ := vacuumWave_row_norm_summable s hR (fun _ ↦ le_rfl) (hs R hR0) k α
  obtain ⟨hr_sum, _⟩ := vacuumWave_row_norm_summable r hR (fun _ ↦ le_rfl) (hr R hR0) l β
  let f : ℕ → ℕ → ℂ := fun m n ↦ ∑ γ : GradeIdx D m, ∑ δ : GradeIdx D n,
    vacuumWave s k m α γ * M m n γ δ * vacuumWave r l n β δ
  let g : ℕ → ℕ → ℝ := fun m n ↦
    C * ((∑ γ : GradeIdx D m, ‖vacuumWave s k m α γ‖) * R ^ m) *
      ((∑ δ : GradeIdx D n, ‖vacuumWave r l n β δ‖) * R ^ n)
  have hfg : ∀ m n, ‖f m n‖ ≤ g m n := fun m n ↦ by
    dsimp [f, g]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb m n γ δ) (norm_nonneg _)) (norm_nonneg _))).trans_eq
      (sum_prod_norm_bound _ _ C R m n))
  have hg_outer : Summable fun m ↦ ∑' n, g m n := by
    have heq : (fun m ↦ ∑' n, g m n) = fun m ↦
        (C * ∑' n, (∑ δ : GradeIdx D n, ‖vacuumWave r l n β δ‖) * R ^ n) *
          ((∑ γ : GradeIdx D m, ‖vacuumWave s k m α γ‖) * R ^ m) := by
      ext m; dsimp [g]; rw [tsum_mul_left]; ring
    rw [heq]; exact hs_sum.mul_left _
  obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le (fun _ _ ↦ by dsimp [g]; positivity) hfg
    (fun _ ↦ hr_sum.mul_left _) hg_outer
  have hSM := norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) (hs R hR0)
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb hs
  have hLHS : (((vacuumWave s).mul M).mul (vacuumWave r).transpose) k l α β =
      ∑' n, ∑' m, f m n := by
    have htr : (((vacuumWave s).mul M).mul (vacuumWave r).transpose) k l α β =
        ((vacuumWave r).mul ((vacuumWave s).mul M).transpose) l k β α := by
      have h := congrArg (fun X : GradedBlockMat D ℂ ↦ X l k β α)
        (GradedBlockMat.transpose_mul ((vacuumWave s).mul M) (vacuumWave r).transpose)
      simpa only [GradedBlockMat.transpose_apply, Matrix.transpose_apply,
        GradedBlockMat.transpose_transpose] using h
    rw [htr, (norm_vacuumWave_mul_le (G := ((vacuumWave s).mul M).transpose) hC₁ hR
      (fun p q δ γ ↦ by rw [add_comm p q]; exact hb₁ q p γ δ) (fun _ ↦ le_rfl) (hr R hR0) l k).2
      β α |>.1]
    refine tsum_congr fun n ↦ ?_; rw [Matrix.mul_apply]
    have h1 : (∑ δ : GradeIdx D n, vacuumWave r l n β δ *
          ((vacuumWave s).mul M).transpose n k δ α) =
        ∑ δ : GradeIdx D n, vacuumWave r l n β δ * ∑' m : ℕ, ∑ γ : GradeIdx D m,
          vacuumWave s k m α γ * M m n γ δ := Finset.sum_congr rfl fun δ _ ↦ by
      rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, ((hSM k n).2 α δ).1]
      exact congrArg _ (tsum_congr fun _ ↦ Matrix.mul_apply)
    rw [h1, sum_mul_tsum_finset (b := fun m δ γ ↦ vacuumWave s k m α γ * M m n γ δ) _ fun δ ↦
      (Pi.summable.mp (Pi.summable.mp (hSM k n).1 α) δ).congr fun _ ↦ Matrix.mul_apply]
    refine tsum_congr fun m ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun γ _ ↦
      Finset.sum_congr rfl fun δ _ ↦ by ring)
  have hRHS : ((vacuumWave s).mul (M.mul (vacuumWave r).transpose)) k l α β =
      ∑' m, ∑' n, f m n := by
    have hMR_tr : ∀ m q, M.mul (vacuumWave r).transpose m q =
        ((vacuumWave r).mul M.transpose q m)ᵀ := fun m q ↦ by
      have h := congrArg (fun X : GradedBlockMat D ℂ ↦ X m q)
        (GradedBlockMat.transpose_mul (vacuumWave r) M.transpose)
      simpa only [GradedBlockMat.transpose_apply, Matrix.transpose_transpose,
        GradedBlockMat.transpose_transpose] using h.symm
    have hMR_b := norm_vacuumWave_mul_le (G := M.transpose) hC hR
      (fun p q δ γ ↦ by rw [add_comm p q]; exact hb q p γ δ) (fun _ ↦ le_rfl) (hr R hR0)
    obtain ⟨C₂, hC₂, hb₂⟩ := vacuumWave_mul_expBounded (G := M.transpose) hC hR
      (fun p q δ γ ↦ by rw [add_comm p q]; exact hb q p γ δ) hr
    have hMR_exp : ∀ m q γ η, ‖(M.mul (vacuumWave r).transpose) m q γ η‖ ≤ C₂ * R ^ (m + q) :=
      fun m q γ η ↦ by rw [hMR_tr m q, Matrix.transpose_apply, add_comm m q]; exact hb₂ q m η γ
    rw [(norm_vacuumWave_mul_le hC₂ hR hMR_exp (fun _ ↦ le_rfl) (hs R hR0) k l).2 α β |>.1]
    refine tsum_congr fun m ↦ ?_; rw [Matrix.mul_apply]
    have h1 : (∑ γ : GradeIdx D m, vacuumWave s k m α γ *
          (M.mul (vacuumWave r).transpose) m l γ β) =
        ∑ γ : GradeIdx D m, vacuumWave s k m α γ * ∑' n : ℕ, ∑ δ : GradeIdx D n,
          M m n γ δ * vacuumWave r l n β δ := Finset.sum_congr rfl fun γ _ ↦ by
      rw [hMR_tr m l, Matrix.transpose_apply, ((hMR_b l m).2 β γ).1]
      refine congrArg _ (tsum_congr fun n ↦ Matrix.mul_apply.trans ?_)
      exact Finset.sum_congr rfl fun δ _ ↦ by
        rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, mul_comm]
    rw [h1, sum_mul_tsum_finset (b := fun n γ δ ↦ M m n γ δ * vacuumWave r l n β δ) _ fun γ ↦
      (Pi.summable.mp (Pi.summable.mp (hMR_b l m).1 β) γ).congr fun n ↦
        Matrix.mul_apply.trans (Finset.sum_congr rfl fun δ _ ↦ by
          rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, mul_comm])]
    exact tsum_congr fun n ↦ Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  rw [hLHS, hcomm, hRHS]

/-- Fubini associativity `W^{(0)}(s) (W^{(0)}(t) M) = W^{(0)}(s + t) M` for entire `s, t` and
exponentially bounded `M`. -/
theorem vacuumWave_mul_assoc_expBounded {D : ℕ} {M : GradedBlockMat D ℂ} (hM : IsExpBoundedMat M)
    {s t : TimeSeq D} (hs : IsEntireTime s) (ht : IsEntireTime t) :
    (vacuumWave s).mul ((vacuumWave t).mul M) = (vacuumWave (s + t)).mul M := by
  obtain ⟨C, R, hC, hR, hb⟩ := hM
  have hR0 : 0 ≤ R := by linarith
  refine GradedBlockMat.ext_entry fun k l α β ↦ ?_
  obtain ⟨hs_sum, _⟩ := vacuumWave_row_norm_summable s hR (fun _ ↦ le_rfl) (hs R hR0) k α
  let E_t := Real.exp (‖t 0‖ + ∑' γ : Fin D →₀ ℕ, ‖t γ‖ * R ^ γ.degree)
  let f : ℕ → ℕ → ℂ := fun m n ↦ ∑ γ : GradeIdx D m, ∑ δ : GradeIdx D n,
    vacuumWave s k m α γ * vacuumWave t m n γ δ * M n l δ β
  let g : ℕ → ℕ → ℝ := fun m n ↦ (C * R ^ l) * ∑ γ : GradeIdx D m,
    ‖vacuumWave s k m α γ‖ * ((∑ δ : GradeIdx D n, ‖vacuumWave t m n γ δ‖) * R ^ n)
  have hfg : ∀ m n, ‖f m n‖ ≤ g m n := fun m n ↦ by
    dsimp [f, g]; refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ _ ↦ ?_
    calc ‖∑ δ : GradeIdx D n, vacuumWave s k m α γ * vacuumWave t m n γ δ * M n l δ β‖
        ≤ ∑ δ : GradeIdx D n, ‖vacuumWave s k m α γ‖ * ‖vacuumWave t m n γ δ‖ * (C * R ^ (n + l)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hb n l δ β)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = _ := by
          rw [pow_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun δ _ ↦ by ring
  have hrow_γ : ∀ (m : ℕ) (γ : GradeIdx D m),
      (Summable fun n : ℕ ↦ (∑ δ : GradeIdx D n, ‖vacuumWave t m n γ δ‖) * R ^ n) ∧
        (∑' n : ℕ, (∑ δ : GradeIdx D n, ‖vacuumWave t m n γ δ‖) * R ^ n) ≤ E_t * R ^ m :=
    fun m γ ↦ vacuumWave_row_norm_summable t hR (fun _ ↦ le_rfl) (ht R hR0) m γ
  have hg_outer : Summable fun m ↦ ∑' n, g m n := by
    refine Summable.of_nonneg_of_le (fun m ↦ tsum_nonneg fun n ↦ by dsimp [g]; positivity)
      (fun m ↦ ?_) (hs_sum.mul_left (C * R ^ l * E_t))
    dsimp [g]; rw [tsum_mul_left, Summable.tsum_finsetSum (fun γ _ ↦ (hrow_γ m γ).1.mul_left _)]
    calc (C * R ^ l) * ∑ γ : GradeIdx D m, ∑' n : ℕ,
            ‖vacuumWave s k m α γ‖ * ((∑ δ : GradeIdx D n, ‖vacuumWave t m n γ δ‖) * R ^ n)
        ≤ (C * R ^ l) * ∑ γ : GradeIdx D m, ‖vacuumWave s k m α γ‖ * (E_t * R ^ m) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ _ ↦ by
            rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hrow_γ m γ).2 (norm_nonneg _))
            (mul_nonneg hC (pow_nonneg hR0 _))
      _ = _ := by rw [← Finset.sum_mul]; ring
  obtain ⟨_, _, hcomm⟩ := tsum_comm_of_norm_le (fun _ _ ↦ by dsimp [g]; positivity) hfg
    (fun m ↦ (summable_sum fun γ _ ↦ (hrow_γ m γ).1.mul_left _).mul_left _) hg_outer
  have hTM := norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) (ht R hR0)
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht
  have hLHS : ((vacuumWave s).mul ((vacuumWave t).mul M)) k l α β = ∑' m, ∑' n, f m n := by
    rw [((norm_vacuumWave_mul_le hC₁ hR hb₁ (fun _ ↦ le_rfl) (hs R hR0) k l).2 α β).1]
    refine tsum_congr fun m ↦ ?_; rw [Matrix.mul_apply]
    have h1 : (∑ γ : GradeIdx D m, vacuumWave s k m α γ * ((vacuumWave t).mul M) m l γ β) =
        ∑ γ : GradeIdx D m, vacuumWave s k m α γ * ∑' n : ℕ, ∑ δ : GradeIdx D n,
          vacuumWave t m n γ δ * M n l δ β := Finset.sum_congr rfl fun γ _ ↦ by
      rw [((hTM m l).2 γ β).1]; exact congrArg _ (tsum_congr fun _ ↦ Matrix.mul_apply)
    rw [h1, sum_mul_tsum_finset (b := fun n γ δ ↦ vacuumWave t m n γ δ * M n l δ β) _ fun γ ↦
      (Pi.summable.mp (Pi.summable.mp (hTM m l).1 γ) β).congr fun _ ↦ Matrix.mul_apply]
    exact tsum_congr fun n ↦ Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by ring
  have hRHS : ((vacuumWave (s + t)).mul M) k l α β = ∑' n, ∑' m, f m n := by
    rw [((norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) ((hs.add ht) R hR0) k l).2 α β).1]
    refine tsum_congr fun n ↦ ?_
    rw [vacuumWave_add, GradedBlockMat.mul_apply_of_isUpperTriangular_right _
      (isUpperTriangular_vacuumWave t), Matrix.sum_mul, Matrix.sum_apply,
      tsum_eq_sum (s := Finset.range (n + 1)) fun m hm ↦ by
        have hgt : n < m := Nat.lt_of_not_ge (by simpa using hm)
        dsimp [f]; rw [isUpperTriangular_vacuumWave t m n hgt]; simp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul]).trans
      Finset.sum_comm
  rw [hLHS, ← hcomm, hRHS]

/-- Transpose duality `(G(t₁, t₂))ᵀ = (Gᵀ)(-t₂, -t₁)` of the perturbed Gram matrix. -/
theorem todaGram_transpose {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) :
    (todaGram G t₁ t₂).transpose = todaGram G.transpose (-t₂) (-t₁) := by
  rw [todaGram_def, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose,
    GradedBlockMat.transpose_mul, todaGram_def, neg_neg,
    vacuumWave_mul_transpose_assoc hG.transpose ht₂.neg ht₁]

/-- Semigroup flow property `G(t₁ + s₁, t₂ + s₂) = (G(t₁, t₂))(s₁, s₂)`. -/
theorem todaGram_add {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ s₁ s₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (hs₁ : IsEntireTime s₁) (hs₂ : IsEntireTime s₂) :
    todaGram G (t₁ + s₁) (t₂ + s₂) = todaGram (todaGram G t₁ t₂) s₁ s₂ := by
  obtain ⟨C, R, hC, hR, hb⟩ := hG
  obtain ⟨C₁, hC₁, hb₁⟩ := vacuumWave_mul_expBounded hC hR hb ht₁
  obtain ⟨C₂, hC₂, hb₂⟩ := vacuumWave_mul_expBounded hC₁ hR hb₁ hs₁
  rw [todaGram_def, add_comm t₁ s₁, ← vacuumWave_mul_assoc_expBounded ⟨C, R, hC, hR, hb⟩ hs₁ ht₁,
    neg_add_rev, add_comm (-s₂) (-t₂), vacuumWave_add (-t₂) (-s₂), GradedBlockMat.transpose_mul]
  have h2 : ((vacuumWave s₁).mul ((vacuumWave t₁).mul G)).mul
        ((vacuumWave (-s₂)).transpose.mul (vacuumWave (-t₂)).transpose) =
      (((vacuumWave s₁).mul ((vacuumWave t₁).mul G)).mul (vacuumWave (-t₂)).transpose).mul
        (vacuumWave (-s₂)).transpose := by
    have ht1 : (((vacuumWave s₁).mul ((vacuumWave t₁).mul G)).mul
          ((vacuumWave (-s₂)).transpose.mul (vacuumWave (-t₂)).transpose)).transpose =
        ((((vacuumWave s₁).mul ((vacuumWave t₁).mul G)).mul (vacuumWave (-t₂)).transpose).mul
          (vacuumWave (-s₂)).transpose).transpose := by
      have hassoc := vacuumWave_mul_assoc_expBounded
        (IsExpBoundedMat.transpose ⟨C₂, R, hC₂, hR, hb₂⟩) hs₂.neg ht₂.neg
      have hcomm2 : (vacuumWave (-t₂)).mul (vacuumWave (-s₂)) =
          (vacuumWave (-s₂)).mul (vacuumWave (-t₂)) := by
        rw [← vacuumWave_add, add_comm, vacuumWave_add]
      simp only [GradedBlockMat.transpose_mul, vacuumWave_add (-s₂) (-t₂)] at hassoc
      simpa only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose,
        hcomm2] using hassoc.symm
    rw [← GradedBlockMat.transpose_transpose
        (((vacuumWave s₁).mul ((vacuumWave t₁).mul G)).mul
          ((vacuumWave (-s₂)).transpose.mul (vacuumWave (-t₂)).transpose)), ht1,
      GradedBlockMat.transpose_transpose]
  rw [h2, vacuumWave_mul_transpose_assoc ⟨C₁, R, hC₁, hR, hb₁⟩ hs₁ ht₂.neg,
    ← todaGram_def, ← todaGram_def]

end Papers.arxiv_1511_09129
