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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_1511_09129.SpectralJacobi

/-!
# Multivariate Geronimus Transformations, Resolvents, and Quasideterminantal Formulas

Formalizes Subsections 2.1–2.3 (`\label{S:2}`, lines 633–1080; Defs. 2.1–2.4, Props. 2.1–2.13,
Thms. 2.1–2.2) of Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for
multivariate orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`),
under standard Lean axioms: Geronimus transformations `Q₂ ǔ = u`, Borel division and multipolar
hypersurface jet functionals, resolvents `ω₁, ω₂`, Jacobi `UL`/`LU` factorizations, connection
formulas, poised multi-index sets, and unreduced and reduced quasideterminantal formulas.
## Formalization Notes
* Proposition 2.3 (`main.tex`, line 747): the `(m₂ - 1)`-th subdiagonal prints `\hat β^\top`
  instead of `\check β^\top` and requires `1 ≤ m₂`; proved in `geronimusOmega₁_sub_one_subdiag`.
* Theorem 2.2 (`main.tex`, lines 1029–1036): writing the bottom-right block `H_{[k],[k - m₂]}` as
  `0` requires `1 ≤ m₂`; proved in `choleskyH_mul_evalSpectral_geronimus_band`. -/

@[expose] public section

namespace Papers.arxiv_1511_09129

open MvPolynomial MeasureTheory
open GradedBlockMat (IsLowerUnitriangular IsBanded IsRowFinite IsLowerTriangular
  isLowerUnitriangular_unitriInv isUpperTriangular_transpose_iff mul_unitriInv unitriInv_mul
  unitriInv_diag unitriInv_succ_self mul_of_isBlockDiag_left mul_of_isBlockDiag_right
  mul_apply_eq_sum_of_row_vanish mul_apply_eq_sum_of_col_vanish mul_apply_of_isLowerTriangular_left
  mulVec_apply_of_isLowerTriangular mulVec_mulVec mul_add_of_isRowFinite
  det_trunc_of_isLowerUnitriangular det_trunc_of_isLowerTriangular trunc_mul trunc_transpose
  trunc_apply rowBlock_apply colBlock_apply)
open scoped Matrix

variable {D N : ℕ}

/-! ### Subsection 2.1: Multivariate Geronimus transformations and kernel functionals -/

/-- Algebraic zero locus `Z(Q) = { x ∈ ℂ^D | Q(x) = 0 }` of a multivariate polynomial `Q`. -/
def zeroLocus (Q : MvPolynomial (Fin D) ℂ) : Set (Fin D → ℂ) := { x | eval x Q = 0 }
theorem zeroLocus_def (Q : MvPolynomial (Fin D) ℂ) : zeroLocus Q = { x | eval x Q = 0 } := rfl
@[simp, grind =] theorem mem_zeroLocus_iff {Q : MvPolynomial (Fin D) ℂ} {x : Fin D → ℂ} :
    x ∈ zeroLocus Q ↔ eval x Q = 0 := Iff.rfl
theorem span_le_ker_iff_polyMulFunctional_eq_zero (Q₂ : MvPolynomial (Fin D) ℂ)
    (v : MomentFunctional D) :
    (Ideal.span ({Q₂} : Set (MvPolynomial (Fin D) ℂ))).restrictScalars ℂ ≤ LinearMap.ker v ↔
      polyMulFunctional Q₂ v = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun P ↦ h (Ideal.mul_mem_right P _ (Ideal.subset_span rfl)),
    fun h P hP ↦ ?_⟩
  obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.mp (show P ∈ Ideal.span ({Q₂} : Set _) from hP)
  exact LinearMap.congr_fun h R

/-- `uCheck` is a Geronimus transformation of `u` for denominator `Q₂` when `Q₂ uCheck = u`. -/
def IsGeronimusTransform (Q₂ : MvPolynomial (Fin D) ℂ) (u uCheck : MomentFunctional D) : Prop :=
  polyMulFunctional Q₂ uCheck = u
@[simp, grind =] theorem isGeronimusTransform_iff (Q₂ : MvPolynomial (Fin D) ℂ)
    (u uCheck : MomentFunctional D) :
    IsGeronimusTransform Q₂ u uCheck ↔ polyMulFunctional Q₂ uCheck = u := Iff.rfl
theorem IsGeronimusTransform.apply {Q₂ : MvPolynomial (Fin D) ℂ} {u uCheck : MomentFunctional D}
    (h : IsGeronimusTransform Q₂ u uCheck) (P : MvPolynomial (Fin D) ℂ) :
    uCheck (Q₂ * P) = u P := LinearMap.congr_fun h P
theorem isGeronimusTransform_iff_exists_ker {Q₂ : MvPolynomial (Fin D) ℂ}
    {u uDiv : MomentFunctional D} (hDiv : IsGeronimusTransform Q₂ u uDiv)
    (uCheck : MomentFunctional D) : IsGeronimusTransform Q₂ u uCheck ↔
      ∃ v : MomentFunctional D, polyMulFunctional Q₂ v = 0 ∧ uCheck = uDiv + v := by
  refine ⟨fun h ↦ ⟨uCheck - uDiv, LinearMap.ext fun P ↦ by simp [h.apply P, hDiv.apply P],
    (add_sub_cancel uDiv uCheck).symm⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩; rw [isGeronimusTransform_iff]; refine LinearMap.ext fun P ↦ ?_
  simpa [hDiv.apply P] using LinearMap.congr_fun hv P

/-- Canonical coordinate inclusion `ℝ^D → ℂ^D`. -/
def realToComplexVec (x : Fin D → ℝ) : Fin D → ℂ := fun a ↦ (x a : ℂ)
@[simp, grind =] theorem realToComplexVec_apply (x : Fin D → ℝ) (a : Fin D) :
    realToComplexVec x a = (x a : ℂ) := rfl

section Borel
variable (μ : Measure (Fin D → ℝ)) (Q₂ : MvPolynomial (Fin D) ℂ)
  (hμ : ∀ P, Integrable (fun x ↦ eval (realToComplexVec x) P) μ)
  (hdiv : ∀ P, Integrable (fun x ↦ eval (realToComplexVec x) P / eval (realToComplexVec x) Q₂) μ)
/-- Moment functional `P ↦ ∫ P(x) dμ(x)` of a Borel measure `μ` on `ℝ^D`. -/
noncomputable def borelMomentFunctional : MomentFunctional D where
  toFun P := ∫ x, eval (realToComplexVec x) P ∂μ
  map_add' P₁ P₂ := by simp_rw [map_add]; exact integral_add (hμ P₁) (hμ P₂)
  map_smul' c P := by
    simp_rw [RingHom.id_apply, smul_eq_C_mul, map_mul, eval_C, integral_const_mul, smul_eq_mul]
@[simp, grind =] theorem borelMomentFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    borelMomentFunctional μ hμ P = ∫ x, eval (realToComplexVec x) P ∂μ := rfl
/-- Particular Geronimus division functional `P ↦ ∫ (P(x) / Q₂(x)) dμ(x)` on `ℝ^D`. -/
noncomputable def borelDivFunctional : MomentFunctional D where
  toFun P := ∫ x, eval (realToComplexVec x) P / eval (realToComplexVec x) Q₂ ∂μ
  map_add' P₁ P₂ := by simp_rw [map_add, add_div]; exact integral_add (hdiv P₁) (hdiv P₂)
  map_smul' c P := by simp_rw [RingHom.id_apply, smul_eq_C_mul, map_mul, eval_C, mul_div_assoc,
    integral_const_mul, smul_eq_mul]
@[simp, grind =] theorem borelDivFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    borelDivFunctional μ Q₂ hdiv P =
      ∫ x, eval (realToComplexVec x) P / eval (realToComplexVec x) Q₂ ∂μ := rfl
theorem isGeronimusTransform_borelDivFunctional
    (hQ₂ : ∀ᵐ x ∂μ, realToComplexVec x ∉ zeroLocus Q₂) :
    IsGeronimusTransform Q₂ (borelMomentFunctional μ hμ) (borelDivFunctional μ Q₂ hdiv) := by
  rw [isGeronimusTransform_iff]; refine LinearMap.ext fun P ↦ ?_
  rw [polyMulFunctional_apply, borelDivFunctional_apply, borelMomentFunctional_apply]
  exact integral_congr_ae (hQ₂.mono fun _ hx ↦ by
    dsimp only; rw [mem_zeroLocus_iff] at hx; rw [map_mul, mul_div_cancel_left₀ _ hx])
end Borel

/-- Ordinary multi-index partial derivative operator `∂^q / ∂x^q = (∏_a q_a!) • hasseDeriv q`. -/
noncomputable def partialDerivPoly (q : Fin D →₀ ℕ) :
    MvPolynomial (Fin D) ℂ →ₗ[ℂ] MvPolynomial (Fin D) ℂ := (∏ a, (q a).factorial) • hasseDeriv q
theorem partialDerivPoly_def (q : Fin D →₀ ℕ) :
    partialDerivPoly q = (∏ a : Fin D, (q a).factorial) • hasseDeriv q := rfl
@[simp, grind =] theorem partialDerivPoly_apply (q : Fin D →₀ ℕ) (P : MvPolynomial (Fin D) ℂ) :
    partialDerivPoly q P = (∏ a : Fin D, (q a).factorial) • hasseDeriv q P := rfl
theorem partialDerivPoly_single (a : Fin D) (j : ℕ) (P : MvPolynomial (Fin D) ℂ) :
    partialDerivPoly (Finsupp.single a j) P = (pderiv a)^[j] P := by
  rw [partialDerivPoly_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    Finsupp.single_eq_same, Finset.prod_eq_one fun b hb ↦ by simp [Finset.ne_of_mem_erase hb],
    mul_one, factorial_smul_hasseDeriv_single]
theorem eval_partialDerivPoly_eq_zero_of_dvd_pow {Q P : MvPolynomial (Fin D) ℂ} {x : Fin D → ℂ}
    {d : ℕ} {q : Fin D →₀ ℕ} (hx : x ∈ zeroLocus Q) (hdvd : Q ^ d ∣ P) (hq : q.degree < d) :
    eval x (partialDerivPoly q P) = 0 := by
  obtain ⟨R, rfl⟩ := hdvd
  have hQ : (1 : ℕ∞) ≤ Q.orderAt x := Order.one_le_iff_pos.mpr (orderAt_pos_iff.mpr hx)
  have hpow : (d : ℕ∞) ≤ (Q ^ d * R).orderAt x := by
    rw [← Nat.smul_one_eq_cast]; refine (nsmul_le_nsmul_right hQ d).trans ?_
    rw [← orderAt_pow]; exact le_self_add.trans (le_orderAt_mul _ _ _)
  have hjet := (le_orderAt_iff_hasseJetAtHom (Q ^ d * R) x d).mp hpow q hq
  rw [coeff_hasseJetAtHom] at hjet; simp [partialDerivPoly_apply, hjet]

section Jets
variable (Q : Fin N → MvPolynomial (Fin D) ℂ) (d : Fin N → ℕ)
  (ξ : Fin N → (Fin D →₀ ℕ) → Measure (Fin D → ℝ))
  (hξ : ∀ i (s : TruncIdx D (d i)) P, IntegrableOn (fun x ↦ eval (realToComplexVec x) P)
    { x | realToComplexVec x ∈ zeroLocus (Q i) } (ξ i s.idx.val))
/-- Multipolar hypersurface jet functional `∑_i ∑_{|q| < d_i} ∫_{Z(Q_i)} ∂^q P dξ_{i,q}`. -/
noncomputable def hypersurfaceJetFunctional : MomentFunctional D where
  toFun P := ∑ i, ∑ s : TruncIdx D (d i), ∫ x in { x | realToComplexVec x ∈ zeroLocus (Q i) },
    eval (realToComplexVec x) (partialDerivPoly s.idx.val P) ∂(ξ i s.idx.val)
  map_add' P₁ P₂ := by
    simp_rw [← Finset.sum_add_distrib, map_add]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun s _ ↦ integral_add (hξ i s (partialDerivPoly s.idx.val P₁))
        (hξ i s (partialDerivPoly s.idx.val P₂))
  map_smul' c P := by simp_rw [RingHom.id_apply, LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C,
    integral_const_mul, smul_eq_mul, Finset.mul_sum]
@[simp, grind =] theorem hypersurfaceJetFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    hypersurfaceJetFunctional Q d ξ hξ P = ∑ i, ∑ s : TruncIdx D (d i),
      ∫ x in { x | realToComplexVec x ∈ zeroLocus (Q i) },
        eval (realToComplexVec x) (partialDerivPoly s.idx.val P) ∂(ξ i s.idx.val) := rfl
end Jets
theorem polyMulFunctional_hypersurfaceJetFunctional {Q₂ : MvPolynomial (Fin D) ℂ} {c : ℂ}
    {Q : Fin N → MvPolynomial (Fin D) ℂ} {d : Fin N → ℕ} (hQ₂ : Q₂ = C c * ∏ i, Q i ^ d i)
    (ξ : Fin N → (Fin D →₀ ℕ) → Measure (Fin D → ℝ))
    (hξ : ∀ i (s : TruncIdx D (d i)) P, IntegrableOn (fun x ↦ eval (realToComplexVec x) P)
      { x | realToComplexVec x ∈ zeroLocus (Q i) } (ξ i s.idx.val)) :
    polyMulFunctional Q₂ (hypersurfaceJetFunctional Q d ξ hξ) = 0 := by
  refine LinearMap.ext fun P ↦ ?_
  rw [polyMulFunctional_apply, hypersurfaceJetFunctional_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ eval_partialDerivPoly_eq_zero_of_dvd_pow hx
      (hQ₂ ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun j ↦ Q j ^ d j) (Finset.mem_univ i)) _) P)
      (by rw [s.idx.degree_val]; exact s.grade.2)

/-- Univariate discrete multipolar functional `∑_i ∑_{j < d_i} ζ_i^{(j)} δ^{(j)}(x - q_i)`. -/
noncomputable def diracDeriv1DFunctional (q : Fin N → ℂ) (d : Fin N → ℕ)
    (ζ : ∀ i : Fin N, Fin (d i) → ℂ) : MomentFunctional 1 where
  toFun P := ∑ i, ∑ j : Fin (d i), ζ i j * (-1 : ℂ) ^ (j : ℕ) *
    eval (fun _ ↦ q i) (partialDerivPoly (Finsupp.single 0 j.1) P)
  map_add' P₁ P₂ := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    simp_rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C]; ring
@[simp, grind =] theorem diracDeriv1DFunctional_apply (q : Fin N → ℂ) (d : Fin N → ℕ)
    (ζ : ∀ i : Fin N, Fin (d i) → ℂ) (P : MvPolynomial (Fin 1) ℂ) :
    diracDeriv1DFunctional q d ζ P = ∑ i, ∑ j : Fin (d i), ζ i j * (-1 : ℂ) ^ (j : ℕ) *
      eval (fun _ ↦ q i) (partialDerivPoly (Finsupp.single 0 j.1) P) := rfl
theorem polyMulFunctional_diracDeriv1DFunctional {Q₂ : MvPolynomial (Fin 1) ℂ} {c : ℂ}
    {q : Fin N → ℂ} {d : Fin N → ℕ} (hQ₂ : Q₂ = C c * ∏ i, (X 0 - C (q i)) ^ d i)
    (ζ : ∀ i : Fin N, Fin (d i) → ℂ) :
    polyMulFunctional Q₂ (diracDeriv1DFunctional q d ζ) = 0 := by
  refine LinearMap.ext fun P ↦ ?_
  rw [polyMulFunctional_apply, diracDeriv1DFunctional_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hdvd : (X 0 - C (q i)) ^ d i ∣ Q₂ * P := hQ₂ ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun k ↦ (X 0 - C (q k)) ^ d k) (Finset.mem_univ i)) _) P
  rw [eval_partialDerivPoly_eq_zero_of_dvd_pow (by simp [zeroLocus]) hdvd (by simp [j.2]), mul_zero]

theorem momentMat_of_isGeronimusTransform {Q₂ : MvPolynomial (Fin D) ℂ}
    {u uCheck : MomentFunctional D} (h : IsGeronimusTransform Q₂ u uCheck) :
    (evalSpectral Q₂).mul (momentMat uCheck) = momentMat u ∧
      (momentMat uCheck).mul (evalSpectral Q₂).transpose = momentMat u := by
  have hm := momentMat_polyMulFunctional Q₂ uCheck
  rw [isGeronimusTransform_iff] at h; rw [h] at hm; exact ⟨hm.1.symm, hm.2.symm⟩
/-- Semi-infinite rank-one moment perturbation block matrix `⟨v, χ(x) ζᵀ⟩`. -/
noncomputable def momentPerturbMat (v : MomentFunctional D) (ζ : GradedBlockVec D ℂ) :
    GradedBlockMat D ℂ := fun k l ↦ Matrix.of fun α β ↦ v (monomialPolyVec D k α) * ζ l β
@[simp, grind =] theorem momentPerturbMat_apply (v : MomentFunctional D)
    (ζ : GradedBlockVec D ℂ) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    momentPerturbMat v ζ k l α β = v (monomialPolyVec D k α) * ζ l β := rfl
theorem evalSpectral_mul_momentPerturbMat {Q₂ : MvPolynomial (Fin D) ℂ} {v : MomentFunctional D}
    (hv : polyMulFunctional Q₂ v = 0) (ζ : GradedBlockVec D ℂ) :
    (evalSpectral Q₂).mul (momentPerturbMat v ζ) = 0 ∧
      ∀ G GCheck : GradedBlockMat D ℂ, (evalSpectral Q₂).mul GCheck = G →
        (evalSpectral Q₂).mul (GCheck + momentPerturbMat v ζ) = G := by
  let W : GradedBlockVec D (MvPolynomial (Fin D) ℂ) := fun l β ↦ C (ζ l β)
  have heq : momentPerturbMat v ζ = pairPolyVec v (monomialPolyVec D) W :=
    GradedBlockMat.ext_entry fun k l α β ↦ by
      rw [momentPerturbMat_apply, pairPolyVec_apply, mul_comm (monomialPolyVec D k α),
        ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  have hzero : (evalSpectral Q₂).mul (momentPerturbMat v ζ) = 0 := by
    rw [heq, ← pairPolyVec_mulVec_left v (isRowFinite_evalSpectral Q₂),
      evalSpectral_mulVec_monomialPolyVec]
    exact GradedBlockMat.ext_entry fun k l α β ↦ by
      rw [pairPolyVec_apply, polyVecMul_apply, mul_assoc, ← polyMulFunctional_apply, hv]; rfl
  exact ⟨hzero, fun _ _ hG ↦ by
    rw [mul_add_of_isRowFinite (isRowFinite_evalSpectral Q₂), hG, hzero, add_zero]⟩

/-! ### Subsection 2.2: Resolvents, subdiagonals, Jacobi factorizations, and connection formulas -/

/-- First Geronimus resolvent matrix `ω₁ := Š S⁻¹`. -/
noncomputable def geronimusOmega₁ (u uCheck : MomentFunctional D) : GradedBlockMat D ℂ :=
  (choleskyS uCheck).mul (choleskyS u).unitriInv
theorem geronimusOmega₁_def (u uCheck : MomentFunctional D) :
    geronimusOmega₁ u uCheck = (choleskyS uCheck).mul (choleskyS u).unitriInv := rfl
theorem isLowerUnitriangular_geronimusOmega₁ (u uCheck : MomentFunctional D) :
    (geronimusOmega₁ u uCheck).IsLowerUnitriangular :=
  (isLowerUnitriangular_choleskyS uCheck).mul (isLowerUnitriangular_unitriInv (choleskyS u))
/-- Second Geronimus resolvent matrix `ω₂`, characterized by `ω₂ᵀ = S Q₂(Λ) Š⁻¹`. -/
noncomputable def geronimusOmega₂ (u uCheck : MomentFunctional D)
    (Q₂ : MvPolynomial (Fin D) ℂ) : GradedBlockMat D ℂ :=
  (((choleskyS u).mul (evalSpectral Q₂)).mul (choleskyS uCheck).unitriInv).transpose
theorem geronimusOmega₂_def (u uCheck : MomentFunctional D) (Q₂ : MvPolynomial (Fin D) ℂ) :
    geronimusOmega₂ u uCheck Q₂ =
      (((choleskyS u).mul (evalSpectral Q₂)).mul (choleskyS uCheck).unitriInv).transpose := rfl
@[simp] theorem transpose_geronimusOmega₂ (u uCheck : MomentFunctional D)
    (Q₂ : MvPolynomial (Fin D) ℂ) : (geronimusOmega₂ u uCheck Q₂).transpose =
      ((choleskyS u).mul (evalSpectral Q₂)).mul (choleskyS uCheck).unitriInv :=
  GradedBlockMat.transpose_transpose _
theorem evalSpectral_homogeneousComponent_apply (Q : MvPolynomial (Fin D) ℂ) {n k l : ℕ}
    (hl : l = k + n) : evalSpectral (homogeneousComponent n Q) k l = evalSpectral Q k l := by
  ext α β; classical
  have hsub : (homogeneousComponent n Q).support ⊆ Q.support := fun γ hγ ↦ by
    rw [mem_support_iff, coeff_homogeneousComponent] at hγ
    split_ifs at hγ; exacts [mem_support_iff.mpr hγ, absurd rfl hγ]
  rw [evalSpectral_apply, evalSpectral_apply, Finset.sum_subset hsub fun γ hγ hnot ↦ by
    rw [ite_eq_right_iff]; intro heq; have hd := congrArg Finsupp.degree heq
    rw [map_add, α.degree_val, β.degree_val] at hd
    rw [mem_support_iff, coeff_homogeneousComponent, ite_eq_left (by omega)] at hnot
    exact absurd (mem_support_iff.mp hγ) hnot]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; split_ifs with heq
  · have hd := congrArg Finsupp.degree heq; rw [map_add, α.degree_val, β.degree_val] at hd
    simp [coeff_homogeneousComponent, show γ.degree = n by omega]
  · rfl
/-- Semi-infinite first-subdiagonal matrix `β` with `β_{[k + 1],[k]} = S_{[k + 1],[k]}`. -/
def firstSubdiagMat (S : GradedBlockMat D ℂ) : GradedBlockMat D ℂ :=
  fun k l ↦ if h : k = l + 1 then h ▸ S.firstSubdiag l else 0
theorem firstSubdiagMat_def (S : GradedBlockMat D ℂ) (k l : ℕ) :
    firstSubdiagMat S k l = if h : k = l + 1 then h ▸ S.firstSubdiag l else 0 := rfl
@[simp] theorem firstSubdiagMat_succ_self (S : GradedBlockMat D ℂ) (k : ℕ) :
    firstSubdiagMat S (k + 1) k = S.firstSubdiag k := dite_eq_left rfl
theorem firstSubdiagMat_of_ne (S : GradedBlockMat D ℂ) {k l : ℕ} (h : k ≠ l + 1) :
    firstSubdiagMat S k l = 0 := dite_eq_right h
private theorem choleskyS_rf (u : MomentFunctional D) : (choleskyS u).IsRowFinite :=
  (isLowerUnitriangular_choleskyS u).1.isRowFinite
private theorem choleskyS_inv_rf (u : MomentFunctional D) : (choleskyS u).unitriInv.IsRowFinite :=
  (isLowerUnitriangular_unitriInv (choleskyS u)).1.isRowFinite

section Resolvents
variable {Q₂ : MvPolynomial (Fin D) ℂ} {u uCheck : MomentFunctional D}
private theorem choleskyS_mul_evalSpectral_of_gt (u : MomentFunctional D) {m₂ r p : ℕ}
    (hdeg : Q₂.totalDegree ≤ m₂) (hrp : r + m₂ < p) :
    (choleskyS u).mul (evalSpectral Q₂) r p = 0 := by
  rw [mul_apply_of_isLowerTriangular_left (isLowerUnitriangular_choleskyS u).1]
  exact Finset.sum_eq_zero fun s hs ↦ by
    rw [Finset.mem_range] at hs; rw [(isBanded_evalSpectral hdeg).1 s p (by omega), Matrix.mul_zero]
private theorem choleskyS_mul_evalSpectral_top (u : MomentFunctional D) {m₂ : ℕ}
    (hdeg : Q₂.totalDegree ≤ m₂) (k : ℕ) :
    (choleskyS u).mul (evalSpectral Q₂) k (k + m₂) = evalSpectral Q₂ k (k + m₂) := by
  have hS := isLowerUnitriangular_choleskyS u
  rw [mul_apply_of_isLowerTriangular_left hS.1, Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦
    by rw [Finset.mem_range] at hr
       rw [(isBanded_evalSpectral hdeg).1 r (k + m₂) (by omega), Matrix.mul_zero],
    zero_add, hS.2 k, Matrix.one_mul]
private theorem omega₂T_eq_sum {m₂ : ℕ} (hdeg : Q₂.totalDegree ≤ m₂) (k l : ℕ) :
    (geronimusOmega₂ u uCheck Q₂).transpose k l = ∑ p ∈ Finset.range (k + m₂ + 1),
      (choleskyS u).mul (evalSpectral Q₂) k p * (choleskyS uCheck).unitriInv p l := by
  rw [transpose_geronimusOmega₂]
  exact mul_apply_eq_sum_of_row_vanish _ _ fun _ _ ↦
    choleskyS_mul_evalSpectral_of_gt u hdeg (by omega)
private theorem sum_range_unitriInv_zero (A S : GradedBlockMat D ℂ) {N k l : ℕ} (hNl : N ≤ l) :
    (∑ p ∈ Finset.range N, A k p * S.unitriInv p l) = 0 :=
  Finset.sum_eq_zero fun p hp ↦ by
    rw [Finset.mem_range] at hp
    rw [(isLowerUnitriangular_unitriInv S).1 p l (by omega), Matrix.mul_zero]

theorem evalJacobi_eq_geronimusOmega (u uCheck : MomentFunctional D) (Q₂ : MvPolynomial (Fin D) ℂ) :
    evalJacobi u Q₂ = (geronimusOmega₂ u uCheck Q₂).transpose.mul (geronimusOmega₁ u uCheck) ∧
      evalJacobi uCheck Q₂ =
        (geronimusOmega₁ u uCheck).mul (geronimusOmega₂ u uCheck Q₂).transpose ∧
      ∀ k, (evalJacobi uCheck Q₂).trunc k =
        (geronimusOmega₁ u uCheck).trunc k * ((geronimusOmega₂ u uCheck Q₂).trunc k)ᵀ := by
  have hQ := isRowFinite_evalSpectral Q₂
  have hLU : evalJacobi uCheck Q₂ =
      (geronimusOmega₁ u uCheck).mul (geronimusOmega₂ u uCheck Q₂).transpose := by
    rw [geronimusOmega₁_def, transpose_geronimusOmega₂, ← GradedBlockMat.mul_assoc
      (Or.inl ⟨(choleskyS_rf uCheck).mul (choleskyS_inv_rf u), (choleskyS_rf u).mul hQ⟩),
      GradedBlockMat.mul_assoc (Or.inl ⟨choleskyS_rf uCheck, choleskyS_inv_rf u⟩),
      ← GradedBlockMat.mul_assoc (Or.inl ⟨choleskyS_inv_rf u, choleskyS_rf u⟩),
      unitriInv_mul (isLowerUnitriangular_choleskyS u), GradedBlockMat.one_mul, evalJacobi_def]
  refine ⟨by rw [transpose_geronimusOmega₂, geronimusOmega₁_def, GradedBlockMat.mul_assoc
    (Or.inl ⟨(choleskyS_rf u).mul hQ, choleskyS_inv_rf uCheck⟩), ← GradedBlockMat.mul_assoc
    (Or.inl ⟨choleskyS_inv_rf uCheck, choleskyS_rf uCheck⟩),
    unitriInv_mul (isLowerUnitriangular_choleskyS uCheck), GradedBlockMat.one_mul,
    evalJacobi_def], hLU, fun k ↦ ?_⟩
  rw [hLU, trunc_mul (Or.inl (isLowerUnitriangular_geronimusOmega₁ u uCheck).1) k, trunc_transpose]

section QuasiDefResolvents
variable (h : IsGeronimusTransform Q₂ u uCheck)
  (hu : IsQuasiDefiniteFunctional u) (huCheck : IsQuasiDefiniteFunctional uCheck)
include h hu huCheck
theorem choleskyH_mul_geronimusOmega₂ :
    (choleskyH uCheck).mul (geronimusOmega₂ u uCheck Q₂) =
      (geronimusOmega₁ u uCheck).mul (choleskyH u) := by
  have hQ := isRowFinite_evalSpectral Q₂
  have hScT :=
    (isUpperTriangular_transpose_iff.mpr (isLowerUnitriangular_choleskyS uCheck).1).isColFinite
  have hSiT := (isUpperTriangular_transpose_iff.mpr
    (isLowerUnitriangular_unitriInv (choleskyS u)).1).isColFinite
  have htr : (geronimusOmega₂ u uCheck Q₂).transpose.mul (choleskyH uCheck) =
      (choleskyH u).mul (geronimusOmega₁ u uCheck).transpose := by
    rw [transpose_geronimusOmega₂,
      GradedBlockMat.mul_assoc (Or.inl ⟨(choleskyS_rf u).mul hQ, choleskyS_inv_rf uCheck⟩),
      ← huCheck.isGaussBorel.right_mul_eq,
      ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨(choleskyS_rf u).mul hQ, hScT⟩)),
      GradedBlockMat.mul_assoc (Or.inl ⟨choleskyS_rf u, hQ⟩),
      (momentMat_of_isGeronimusTransform h).1, hu.isGaussBorel.left_mul_eq,
      GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hSiT, hScT⟩)), ← GradedBlockMat.transpose_mul,
      geronimusOmega₁_def]
  have htr' := congrArg GradedBlockMat.transpose htr
  rwa [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul, transpose_geronimusOmega₂,
    ← geronimusOmega₂_def, GradedBlockMat.transpose_transpose, hu.transpose_choleskyH,
    huCheck.transpose_choleskyH] at htr'
private theorem geronimusOmega₁_block_eq (l k : ℕ) :
    geronimusOmega₁ u uCheck l k = choleskyH uCheck l l *
      ((geronimusOmega₂ u uCheck Q₂).transpose k l)ᵀ * (choleskyH u k k)⁻¹ := by
  have hrel := congrArg (fun M ↦ M l k) (choleskyH_mul_geronimusOmega₂ h hu huCheck)
  rw [mul_of_isBlockDiag_left (isBlockDiag_choleskyH uCheck),
    mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u)] at hrel
  rw [← Matrix.mul_nonsing_inv_cancel_right _ (geronimusOmega₁ u uCheck l k)
    (hu.isUnit_choleskyH k), ← hrel]; rfl
theorem isBanded_geronimusOmega₁ {m₂ : ℕ} (hdeg : Q₂.totalDegree ≤ m₂) :
    (geronimusOmega₁ u uCheck).IsBanded 0 m₂ ∧ (geronimusOmega₂ u uCheck Q₂).IsBanded 0 m₂ := by
  have hω₂T_up : ∀ k l : ℕ, k + m₂ < l → (geronimusOmega₂ u uCheck Q₂).transpose k l = 0 :=
    fun k l hkl ↦ by rw [omega₂T_eq_sum hdeg, sum_range_unitriInv_zero _ _ (by omega)]
  have hω₁_band : (geronimusOmega₁ u uCheck).IsBanded 0 m₂ :=
    ⟨fun k l _ ↦ (isLowerUnitriangular_geronimusOmega₁ u uCheck).1 k l (by omega), fun k l hlk ↦ by
      rw [geronimusOmega₁_block_eq h hu huCheck k l, hω₂T_up l k hlk, Matrix.transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul]⟩
  refine ⟨hω₁_band, ⟨fun k l hkl ↦ ?_, fun k l hlk ↦ ?_⟩⟩
  · have hrel := congrArg (fun M ↦ M k l) (choleskyH_mul_geronimusOmega₂ h hu huCheck)
    rw [mul_of_isBlockDiag_left (isBlockDiag_choleskyH uCheck), mul_of_isBlockDiag_right _
      (isBlockDiag_choleskyH u), hω₁_band.1 k l hkl, Matrix.zero_mul] at hrel
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (huCheck.isUnit_choleskyH k)] using
      congrArg ((choleskyH uCheck k k)⁻¹ * ·) hrel
  · rw [← GradedBlockMat.transpose_transpose (geronimusOmega₂ u uCheck Q₂),
      GradedBlockMat.transpose_apply, hω₂T_up l k hlk, Matrix.transpose_zero]
theorem geronimusOmega₁_top_subdiag {m₂ : ℕ} (hdeg : Q₂.totalDegree ≤ m₂) (k : ℕ) :
    geronimusOmega₁ u uCheck (k + m₂) k =
      choleskyH uCheck (k + m₂) (k + m₂) * (evalSpectral Q₂ k (k + m₂))ᵀ * (choleskyH u k k)⁻¹ := by
  rw [geronimusOmega₁_block_eq h hu huCheck (k + m₂) k, omega₂T_eq_sum hdeg, Finset.sum_range_succ,
    sum_range_unitriInv_zero _ _ (le_refl _), zero_add, unitriInv_diag, Matrix.mul_one,
    choleskyS_mul_evalSpectral_top u hdeg k]
theorem geronimusOmega₁_sub_one_subdiag {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (hdeg : Q₂.totalDegree ≤ m₂)
    (k : ℕ) : geronimusOmega₁ u uCheck (k + (m₂ - 1)) k =
      choleskyH uCheck (k + (m₂ - 1)) (k + (m₂ - 1)) *
        ((evalSpectral (homogeneousComponent (m₂ - 1) Q₂)).transpose (k + (m₂ - 1)) k +
          (evalSpectral (homogeneousComponent m₂ Q₂)).transpose.mul
            (firstSubdiagMat (choleskyS u)).transpose (k + (m₂ - 1)) k -
          (firstSubdiagMat (choleskyS uCheck)).transpose.mul
            (evalSpectral (homogeneousComponent m₂ Q₂)).transpose (k + (m₂ - 1)) k) *
        (choleskyH u k k)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm₂; rw [Nat.add_sub_cancel]
  have hS := isLowerUnitriangular_choleskyS u; have hQ := isBanded_evalSpectral hdeg
  let Q_sub := evalSpectral (homogeneousComponent d Q₂)
  let Q_top := evalSpectral (homogeneousComponent (d + 1) Q₂)
  have hSQ_sub : (choleskyS u).mul (evalSpectral Q₂) k (k + d) =
      (Q_sub + (firstSubdiagMat (choleskyS u)).mul Q_top) k (k + d) := by
    dsimp only [Q_sub, Q_top]; rw [GradedBlockMat.add_apply,
      mul_apply_of_isLowerTriangular_left hS.1, Finset.sum_range_succ, hS.2 k, Matrix.one_mul,
      add_comm _ (evalSpectral Q₂ k (k + d)),
      evalSpectral_homogeneousComponent_apply Q₂ (n := d) (by omega),
      mul_apply_eq_sum_of_row_vanish _ _ (N := k) (fun _ _ ↦ firstSubdiagMat_of_ne _ (by omega))]
    congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    by_cases hkr : k = r + 1
    · subst hkr; rw [firstSubdiagMat_succ_self,
        evalSpectral_homogeneousComponent_apply Q₂ (n := d + 1) (by omega)]; rfl
    · rw [hQ.1 r (k + d) (by omega), firstSubdiagMat_of_ne _ hkr, Matrix.mul_zero, Matrix.zero_mul]
  have hQβ : Q_top.mul (firstSubdiagMat (choleskyS uCheck)) k (k + d) =
      evalSpectral Q₂ k (k + d + 1) * choleskyS uCheck (k + d + 1) (k + d) := by
    dsimp only [Q_top]; rw [mul_apply_eq_sum_of_col_vanish _ _ (N := k + d + 2)
      (fun _ _ ↦ firstSubdiagMat_of_ne _ (by omega)), Finset.sum_range_succ, Finset.sum_eq_zero
      fun m hm ↦ by rw [Finset.mem_range] at hm; rw [firstSubdiagMat_of_ne _ (by omega),
        Matrix.mul_zero], zero_add, firstSubdiagMat_succ_self,
      evalSpectral_homogeneousComponent_apply Q₂ (n := d + 1) (by omega)]; rfl
  have htop := choleskyS_mul_evalSpectral_top u hdeg k; rw [← Nat.add_assoc] at htop
  rw [geronimusOmega₁_block_eq h hu huCheck (k + d) k, omega₂T_eq_sum hdeg, ← Nat.add_assoc,
    Finset.sum_range_succ, Finset.sum_range_succ, sum_range_unitriInv_zero _ _ (le_refl _),
    zero_add, unitriInv_diag, Matrix.mul_one, htop, hSQ_sub, unitriInv_succ_self, Matrix.mul_neg,
    ← sub_eq_add_neg, ← hQβ]
  change _ * (Q_sub + (firstSubdiagMat (choleskyS u)).mul Q_top -
    Q_top.mul (firstSubdiagMat (choleskyS uCheck))).transpose (k + d) k * _ = _
  rw [GradedBlockMat.transpose_sub, GradedBlockMat.transpose_add, GradedBlockMat.transpose_mul,
    GradedBlockMat.transpose_mul]; rfl
theorem det_trunc_evalJacobi_uCheck (k : ℕ) : ((evalJacobi uCheck Q₂).trunc k).det =
      (∏ l : Fin k, (choleskyH u l.1 l.1).det / (choleskyH uCheck l.1 l.1).det) ∧
    IsUnit ((evalJacobi uCheck Q₂).trunc k).det := by
  have hω₁ := isLowerUnitriangular_geronimusOmega₁ u uCheck
  have hω₂L : (geronimusOmega₂ u uCheck Q₂).IsLowerTriangular := fun r s _ ↦
    (isBanded_geronimusOmega₁ h hu huCheck (le_refl Q₂.totalDegree)).2.1 r s (by omega)
  have hdet : ((evalJacobi uCheck Q₂).trunc k).det =
      ∏ l : Fin k, (choleskyH u l.1 l.1).det / (choleskyH uCheck l.1 l.1).det := by
    rw [(evalJacobi_eq_geronimusOmega u uCheck Q₂).2.2 k, Matrix.det_mul,
      det_trunc_of_isLowerUnitriangular hω₁, one_mul, Matrix.det_transpose,
      det_trunc_of_isLowerTriangular hω₂L]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hdiag := congrArg (fun M ↦ M l.1 l.1) (choleskyH_mul_geronimusOmega₂ h hu huCheck)
    rw [mul_of_isBlockDiag_left (isBlockDiag_choleskyH uCheck), mul_of_isBlockDiag_right _
      (isBlockDiag_choleskyH u), hω₁.2 l.1, Matrix.one_mul] at hdiag
    have hd := congrArg Matrix.det hdiag; rw [Matrix.det_mul] at hd
    exact eq_div_of_mul_eq (IsUnit.ne_zero (huCheck.isUnit_choleskyH l.1))
      (by simpa [mul_comm] using hd)
  exact ⟨hdet, hdet ▸ Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun l _ ↦ div_ne_zero
    (IsUnit.ne_zero (hu.isUnit_choleskyH l.1)) (IsUnit.ne_zero (huCheck.isUnit_choleskyH l.1)))⟩
end QuasiDefResolvents

theorem geronimusOmega₁_mulVec_mvoprPoly (u uCheck : MomentFunctional D) :
    (geronimusOmega₁ u uCheck).mulVec (mvoprPoly u) = mvoprPoly uCheck := by
  rw [geronimusOmega₁_def, mvoprPoly_def, mvoprPoly_def,
    ← mulVec_mulVec ((choleskyS_rf uCheck).mul (choleskyS_inv_rf u)) (choleskyS_rf u),
    GradedBlockMat.mul_assoc (Or.inl ⟨choleskyS_rf uCheck, choleskyS_inv_rf u⟩),
    unitriInv_mul (isLowerUnitriangular_choleskyS u), GradedBlockMat.mul_one]
theorem geronimusOmega₁_mulVec_mvoprEval (u uCheck : MomentFunctional D) (x : Fin D → ℂ) :
    (geronimusOmega₁ u uCheck).mulVec (mvoprEval u x) = mvoprEval uCheck x := by
  rw [← evalPolyVec_mvoprPoly, ← evalPolyVec_mulVec_of_isRowFinite
    (isLowerUnitriangular_geronimusOmega₁ u uCheck).1.isRowFinite,
    geronimusOmega₁_mulVec_mvoprPoly, evalPolyVec_mvoprPoly]
theorem transpose_geronimusOmega₂_mulVec_mvopr (u uCheck : MomentFunctional D)
    (Q₂ : MvPolynomial (Fin D) ℂ) :
    (geronimusOmega₂ u uCheck Q₂).transpose.mulVec (mvoprPoly uCheck) =
        polyVecMul Q₂ (mvoprPoly u) ∧ ∀ x : Fin D → ℂ,
      (geronimusOmega₂ u uCheck Q₂).transpose.mulVec (mvoprEval uCheck x) =
        eval x Q₂ • mvoprEval u x := by
  have hQ := isRowFinite_evalSpectral Q₂
  have hω₂r : (geronimusOmega₂ u uCheck Q₂).transpose.IsRowFinite := by
    rw [transpose_geronimusOmega₂]; exact ((choleskyS_rf u).mul hQ).mul (choleskyS_inv_rf uCheck)
  have hpoly : (geronimusOmega₂ u uCheck Q₂).transpose.mulVec (mvoprPoly uCheck) =
      polyVecMul Q₂ (mvoprPoly u) := by
    rw [transpose_geronimusOmega₂, mvoprPoly_def, ← mulVec_mulVec (((choleskyS_rf u).mul hQ).mul
      (choleskyS_inv_rf uCheck)) (choleskyS_rf uCheck), GradedBlockMat.mul_assoc
      (Or.inl ⟨(choleskyS_rf u).mul hQ, choleskyS_inv_rf uCheck⟩),
      unitriInv_mul (isLowerUnitriangular_choleskyS uCheck), GradedBlockMat.mul_one,
      mulVec_mulVec (choleskyS_rf u) hQ, evalSpectral_mulVec_monomialPolyVec]
    refine GradedBlockVec.ext fun k α ↦ ?_
    rw [polyVecMul_apply, mulVec_apply_of_isLowerTriangular (isLowerUnitriangular_choleskyS u).1,
      mvoprPoly_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [polyVecMul_apply, mul_smul_comm]
  refine ⟨hpoly, fun x ↦ ?_⟩
  rw [← evalPolyVec_mvoprPoly, ← evalPolyVec_mulVec_of_isRowFinite hω₂r, hpoly,
    evalPolyVec_polyVecMul, evalPolyVec_mvoprPoly]
end Resolvents

/-! ### Subsection 2.3: Semi-infinite matrix `R`, poised sets, and Geronimus formulas -/

/-- Semi-infinite Geronimus pairing block matrix `R := ⟨ǔ, P(x) χ(x)ᵀ⟩`. -/
noncomputable def geronimusR (u uCheck : MomentFunctional D) : GradedBlockMat D ℂ :=
  pairPolyVec uCheck (mvoprPoly u) (monomialPolyVec D)
theorem geronimusR_def (u uCheck : MomentFunctional D) :
    geronimusR u uCheck = pairPolyVec uCheck (mvoprPoly u) (monomialPolyVec D) := rfl
@[simp, grind =] theorem geronimusR_apply (u uCheck : MomentFunctional D) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    geronimusR u uCheck k l α β = uCheck (mvoprPoly u k α * monomialPolyVec D l β) := rfl
theorem geronimusR_eq_choleskyS_mul_momentMat (u uCheck : MomentFunctional D) :
    geronimusR u uCheck = (choleskyS u).mul (momentMat uCheck) := by
  rw [geronimusR_def, mvoprPoly_def, pairPolyVec_mulVec_left uCheck (choleskyS_rf u), momentMat_def]
theorem geronimusR_add_right (u uDiv v : MomentFunctional D) :
    geronimusR u (uDiv + v) = geronimusR u uDiv + geronimusR u v :=
  GradedBlockMat.ext_entry fun _ _ _ _ ↦ by simp
theorem trunc_geronimusR (u uCheck : MomentFunctional D) (k : ℕ) :
    (geronimusR u uCheck).trunc k = (choleskyS u).trunc k * (momentMat uCheck).trunc k := by
  rw [geronimusR_eq_choleskyS_mul_momentMat,
    trunc_mul (Or.inl (isLowerUnitriangular_choleskyS u).1) k]
theorem geronimusR_borel_and_hypersurface (u : MomentFunctional D) (μ : Measure (Fin D → ℝ))
    (Q₂ : MvPolynomial (Fin D) ℂ) (hdiv : ∀ P, Integrable (fun x ↦
      eval (realToComplexVec x) P / eval (realToComplexVec x) Q₂) μ)
    (Q : Fin N → MvPolynomial (Fin D) ℂ) (d : Fin N → ℕ)
    (ξ : Fin N → (Fin D →₀ ℕ) → Measure (Fin D → ℝ))
    (hξ : ∀ i (s : TruncIdx D (d i)) P, IntegrableOn (fun x ↦ eval (realToComplexVec x) P)
      { x | realToComplexVec x ∈ zeroLocus (Q i) } (ξ i s.idx.val))
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    geronimusR u (borelDivFunctional μ Q₂ hdiv) k l α β =
        (∫ x, (mvoprEval u (realToComplexVec x) k α * monomialEvalVec (realToComplexVec x) l β) /
          eval (realToComplexVec x) Q₂ ∂μ) ∧
      geronimusR u (hypersurfaceJetFunctional Q d ξ hξ) k l α β =
        ∑ i, ∑ s : TruncIdx D (d i), ∫ x in { x | realToComplexVec x ∈ zeroLocus (Q i) },
          eval (realToComplexVec x) (partialDerivPoly s.idx.val (mvoprPoly u k α *
            monomialPolyVec D l β)) ∂(ξ i s.idx.val) := by
  refine ⟨?_, by rw [geronimusR_apply, hypersurfaceJetFunctional_apply]⟩
  rw [geronimusR_apply, borelDivFunctional_apply]
  congr 1; ext x; rw [map_mul, mvoprEval_apply, monomialEvalVec_apply, monomialPolyVec_apply]

/-- Single-column `I × Unit` matrix wrapper turning a vector `v : I → V` into a column block. -/
def colMat {I V : Type*} (v : I → V) : Matrix I Unit V := Matrix.of fun i _ ↦ v i
@[simp, grind =] theorem colMat_apply {I V : Type*} (v : I → V) (i : I) (u : Unit) :
    colMat v i u = v i := rfl
private theorem mvopr_eq_quasiDetLast_of_sum {I : Type*} [Fintype I] [DecidableEq I]
    {u uCheck : MomentFunctional D} {k : ℕ} {A : Matrix I I ℂ} {B : I → MvPolynomial (Fin D) ℂ}
    {C W : Matrix (GradeIdx D k) I ℂ} (hW : W = -C * A⁻¹)
    (hsum : ∀ α, mvoprPoly uCheck k α = (∑ i, W α i • B i) + mvoprPoly u k α) :
    colMat (mvoprPoly uCheck k) = quasiDetLast A (colMat B) C (colMat (mvoprPoly u k)) ∧
      ∀ x, colMat (mvoprEval uCheck x k) =
        quasiDetLast A (colMat fun i ↦ eval x (B i)) C (colMat (mvoprEval u x k)) := by
  have hp : colMat (mvoprPoly uCheck k) = quasiDetLast A (colMat B) C (colMat (mvoprPoly u k)) := by
    refine Matrix.ext fun α u₀ ↦ ?_; cases u₀
    simp [colMat_apply, quasiDetLast_apply, hsum α, hW, Matrix.neg_mul, sub_eq_add_neg, add_comm]
  refine ⟨hp, fun x ↦ Matrix.ext fun α u₀ ↦ ?_⟩; cases u₀
  simpa [colMat_apply, quasiDetLast_apply, mvoprEval_apply, smul_eq_C_mul] using
    congrArg (fun N ↦ eval x (N α ())) hp

section PoisedDefs
variable (u uCheck : MomentFunctional D) (m₂ k : ℕ) (M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k)
/-- Square band truncation `R^{[M_k]}` on `BandIdx D (k - m₂) (k - 1)`. -/
noncomputable def geronimusRSub : Matrix (BandIdx D (k - m₂) (k - 1))
    (BandIdx D (k - m₂) (k - 1)) ℂ :=
  Matrix.of fun i j ↦ geronimusR u uCheck i.1.1 (M j).grade.1 i.2 (M j).idx
@[simp, grind =] theorem geronimusRSub_apply (i j : BandIdx D (k - m₂) (k - 1)) :
    geronimusRSub u uCheck m₂ k M i j = geronimusR u uCheck i.1.1 (M j).grade.1 i.2 (M j).idx := rfl
/-- Grade-`k` row block `R_{M_k}` indexed along `M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k`. -/
noncomputable def geronimusRRow : Matrix (GradeIdx D k) (BandIdx D (k - m₂) (k - 1)) ℂ :=
  Matrix.of fun α j ↦ geronimusR u uCheck k (M j).grade.1 α (M j).idx
@[simp, grind =] theorem geronimusRRow_apply (α : GradeIdx D k) (j : BandIdx D (k - m₂) (k - 1)) :
    geronimusRRow u uCheck m₂ k M α j = geronimusR u uCheck k (M j).grade.1 α (M j).idx := rfl
/-- A multi-index selection `M` is poised when `det R^{[M_k]} ≠ 0`. -/
def IsPoisedGeronimus : Prop := (geronimusRSub u uCheck m₂ k M).det ≠ 0
@[simp, grind =] theorem isPoisedGeronimus_iff :
    IsPoisedGeronimus u uCheck m₂ k M ↔ (geronimusRSub u uCheck m₂ k M).det ≠ 0 := Iff.rfl
end PoisedDefs
theorem IsPoisedGeronimus.isUnit_det {u uCheck : MomentFunctional D} {m₂ k : ℕ}
    {M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k} (hM : IsPoisedGeronimus u uCheck m₂ k M) :
    IsUnit (geronimusRSub u uCheck m₂ k M).det := Ne.isUnit hM
theorem IsPoisedGeronimus.injective {u uCheck : MomentFunctional D} {m₂ k : ℕ}
    {M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k} (hM : IsPoisedGeronimus u uCheck m₂ k M) :
    Function.Injective M := fun _ _ heq ↦ by
  by_contra hne; exact hM (Matrix.det_zero_of_column_eq hne fun _ ↦ by
    rw [geronimusRSub_apply, geronimusRSub_apply, heq])
theorem card_bandIdx_eq_polyDim_sub (D : ℕ) {m₂ k : ℕ} (hm₂k : m₂ < k) :
    Fintype.card (BandIdx D (k - m₂) (k - 1)) = polyDim D (k - 1) - polyDim D (k - m₂ - 1) := by
  rw [BandIdx.card_eq_sum_Icc, polyDim_def, polyDim_def,
    show k - 1 + 1 = k by omega, show k - m₂ - 1 + 1 = k - m₂ by omega]
  have hunion : Finset.range k = Finset.range (k - m₂) ∪ Finset.Icc (k - m₂) (k - 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
    rw [Finset.mem_range] at hm₁; rw [Finset.mem_Icc] at hm₂; omega), Nat.add_sub_cancel_left]

section UnreducedGeronimus
variable (u : MomentFunctional D) {uCheck : MomentFunctional D}
  (huCheck : IsQuasiDefiniteFunctional uCheck)
include huCheck
theorem isGaussBorel_geronimusR :
    IsGaussBorelFactorization (geronimusR u uCheck) (geronimusOmega₁ u uCheck)
      (choleskyH uCheck) (choleskyS uCheck) :=
  have hω₁ := isLowerUnitriangular_geronimusOmega₁ u uCheck
  have hmul : (geronimusOmega₁ u uCheck).mul (geronimusR u uCheck) =
      (choleskyH uCheck).mul (choleskyS uCheck).unitriInv.transpose := by
    rw [geronimusR_def, ← pairPolyVec_mulVec_left uCheck hω₁.1.isRowFinite,
      geronimusOmega₁_mulVec_mvoprPoly, pairPolyVec_mvoprPoly_monomialPolyVec huCheck]
  ⟨hω₁, isLowerUnitriangular_choleskyS uCheck, isBlockDiag_choleskyH uCheck,
    huCheck.isUnit_choleskyH, by rw [← hmul, ← GradedBlockMat.mul_assoc
      (Or.inl ⟨(isLowerUnitriangular_unitriInv _).1.isRowFinite, hω₁.1.isRowFinite⟩),
      unitriInv_mul hω₁, GradedBlockMat.one_mul]⟩
theorem geronimusOmega₁_mul_geronimusR :
    (∀ k l, l < k → (geronimusOmega₁ u uCheck).mul (geronimusR u uCheck) k l = 0) ∧
      ∀ k, (geronimusOmega₁ u uCheck).mul (geronimusR u uCheck) k k = choleskyH uCheck k k := by
  rw [geronimusR_def, ← pairPolyVec_mulVec_left uCheck
    (isLowerUnitriangular_geronimusOmega₁ u uCheck).1.isRowFinite, geronimusOmega₁_mulVec_mvoprPoly]
  exact ⟨fun _ _ ↦ pairPolyVec_mvoprPoly_monomial_of_lt huCheck,
    pairPolyVec_mvoprPoly_monomial_diag huCheck⟩
theorem isUnit_trunc_geronimusR_and_rowBlock (k : ℕ) :
    ((geronimusR u uCheck).trunc k).det = (∏ l : Fin k, (choleskyH uCheck l.1 l.1).det) ∧
      IsUnit ((geronimusR u uCheck).trunc k).det ∧
      (geronimusOmega₁ u uCheck).rowBlock k k =
        -(geronimusR u uCheck).rowBlock k k * ((geronimusR u uCheck).trunc k)⁻¹ ∧
      ∀ l < k, geronimusOmega₁ u uCheck k l = -(geronimusR u uCheck).rowBlock k k *
        ((geronimusR u uCheck).trunc k)⁻¹ * (1 : GradedBlockMat D ℂ).colBlock k l := by
  have hf := isGaussBorel_geronimusR u huCheck
  refine ⟨hf.det_trunc_eq_prod k, Ne.isUnit (hf.isQuasiDefiniteMat k), hf.rowBlock_S₁_eq k,
    fun l hlk ↦ ?_⟩
  rw [← hf.rowBlock_S₁_eq k]; ext α β; rw [Matrix.mul_apply]
  change _ = ∑ j : Σ m : Fin k, GradeIdx D m.1,
    geronimusOmega₁ u uCheck k j.1.1 α j.2 * (1 : GradedBlockMat D ℂ) j.1.1 l j.2 β
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (⟨l, hlk⟩ : Fin k) fun m hm ↦ Finset.sum_eq_zero
    fun _ _ ↦ by rw [GradedBlockMat.one_apply_of_ne (Fin.val_ne_of_ne hm), Matrix.zero_apply,
      mul_zero]]; simp [Matrix.one_apply]
theorem mvopr_and_choleskyH_geronimus_trunc (k : ℕ) :
    colMat (mvoprPoly uCheck k) = quasiDetLast ((geronimusR u uCheck).trunc k)
        (colMat ((mvoprPoly u).trunc k)) ((geronimusR u uCheck).rowBlock k k)
        (colMat (mvoprPoly u k)) ∧
      (∀ x, colMat (mvoprEval uCheck x k) = quasiDetLast ((geronimusR u uCheck).trunc k)
        (colMat ((mvoprEval u x).trunc k)) ((geronimusR u uCheck).rowBlock k k)
        (colMat (mvoprEval u x k))) ∧
      choleskyH uCheck k k = quasiDetLast ((geronimusR u uCheck).trunc k)
        ((geronimusR u uCheck).colBlock k k) ((geronimusR u uCheck).rowBlock k k)
        (geronimusR u uCheck k k) := by
  have hf := isGaussBorel_geronimusR u huCheck
  have hω₁ := isLowerUnitriangular_geronimusOmega₁ u uCheck
  have hm := mvopr_eq_quasiDetLast_of_sum (u := u) (uCheck := uCheck)
    (B := (mvoprPoly u).trunc k) (hf.rowBlock_S₁_eq k) fun α ↦ by
      rw [← geronimusOmega₁_mulVec_mvoprPoly u uCheck, mulVec_apply_of_isLowerTriangular hω₁.1,
        Finset.sum_range_succ, hω₁.2 k]; congr 1
      · rw [← Fin.sum_univ_eq_sum_range
          (fun l ↦ ∑ β : GradeIdx D l, geronimusOmega₁ u uCheck k l α β • mvoprPoly u l β) k]
        exact (Fintype.sum_sigma (f := fun r : Σ l : Fin k, GradeIdx D l.1 ↦
          geronimusOmega₁ u uCheck k r.1.1 α r.2 • mvoprPoly u r.1.1 r.2)).symm
      · simp [Matrix.one_apply]
  exact ⟨hm.1, hm.2, hf.diag_H_eq_quasiDetLast k⟩
theorem exists_isPoisedGeronimus (m₂ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k,
      Function.Injective M ∧ IsPoisedGeronimus u uCheck m₂ k M := by
  classical
  let emb : BandIdx D (k - m₂) (k - 1) → TruncIdx D k :=
    fun i ↦ ⟨⟨i.1.1, by have := i.1.2.2; omega⟩, i.2⟩
  have hemb : Function.Injective emb := fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
    cases Fin.mk.inj (Sigma.mk.inj_iff.mp h).1; cases eq_of_heq (Sigma.mk.inj_iff.mp h).2; rfl
  let A := (geronimusR u uCheck).trunc k
  have hA : IsUnit A.det := (isUnit_trunc_geronimusR_and_rowBlock u huCheck k).2.1
  let col : TruncIdx D k → BandIdx D (k - m₂) (k - 1) → ℂ := fun j i ↦ A (emb i) j
  have hspan : Submodule.span ℂ (Set.range col) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    let v := A⁻¹ *ᵥ Function.extend emb w 0
    have hBv : ∑ j, v j • col j = w := funext fun i ↦ by
      rw [show (∑ j, v j • col j) i = (A *ᵥ v) (emb i) by simp [col, Matrix.mulVec, dotProduct,
        mul_comm], Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec,
        hemb.extend_apply w 0 i]
    exact hBv ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨b, hb, hb_span, hb_li⟩ := exists_linearIndependent ℂ (Set.range col)
  let basB := Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_span, hspan])
  let e := (Pi.basisFun ℂ (BandIdx D (k - m₂) (k - 1))).indexEquiv basB
  let M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k := fun r ↦ Classical.choose (hb (e r).2)
  let basI := basB.reindex e.symm
  have hright : geronimusRSub u uCheck m₂ k M *
      Matrix.of (fun r s ↦ basI.repr (Pi.basisFun ℂ _ s) r) = 1 := Matrix.ext fun i s ↦ by
    have hval := congrFun (basI.sum_repr (Pi.basisFun ℂ _ s)) i
    rw [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm] at hval
    rw [Matrix.mul_apply, Matrix.one_apply, hval]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hbr : basI r = col (M r) := by
      rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.mk_apply]
      exact (Classical.choose_spec (hb (e r).2)).symm
    simp only [geronimusRSub_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hbr,
      Pi.basisFun_apply, col, A, trunc_apply]; exact mul_comm _ _
  have hp : IsPoisedGeronimus u uCheck m₂ k M := Matrix.det_ne_zero_of_right_inverse hright
  exact ⟨M, hp.injective, hp⟩
end UnreducedGeronimus

/-- Band row block `(A_{[k],[k - m₂]}, …, A_{[k],[k - 1]})`. -/
def bandRowBlock {R : Type*} (A : GradedBlockMat D R) (m₂ k : ℕ) :
    Matrix (GradeIdx D k) (BandIdx D (k - m₂) (k - 1)) R := Matrix.of fun α i ↦ A k i.1.1 α i.2
@[simp, grind =] theorem bandRowBlock_apply {R : Type*} (A : GradedBlockMat D R) (m₂ k : ℕ)
    (α : GradeIdx D k) (i : BandIdx D (k - m₂) (k - 1)) :
    bandRowBlock A m₂ k α i = A k i.1.1 α i.2 := rfl
/-- Band column block `(A_{[r],[m]})_{k - m₂ ≤ r ≤ k - 1}`. -/
def bandColBlock {R : Type*} (A : GradedBlockMat D R) (m₂ k m : ℕ) :
    Matrix (BandIdx D (k - m₂) (k - 1)) (GradeIdx D m) R := Matrix.of fun i β ↦ A i.1.1 m i.2 β
@[simp, grind =] theorem bandColBlock_apply {R : Type*} (A : GradedBlockMat D R) (m₂ k m : ℕ)
    (i : BandIdx D (k - m₂) (k - 1)) (β : GradeIdx D m) :
    bandColBlock A m₂ k m i β = A i.1.1 m i.2 β := rfl
/-- Band restriction `(W_{[k - m₂]}, …, W_{[k - 1]})` of a graded block vector. -/
def GradedBlockVec.band {V : Type*} (W : GradedBlockVec D V) (m₂ k : ℕ) :
    BandIdx D (k - m₂) (k - 1) → V := fun i ↦ W i.1.1 i.2
@[simp, grind =] theorem GradedBlockVec.band_apply {V : Type*} (W : GradedBlockVec D V)
    (m₂ k : ℕ) (i : BandIdx D (k - m₂) (k - 1)) : W.band m₂ k i = W i.1.1 i.2 := rfl
private theorem sum_range_band_eq {V : Type*} [AddCommMonoid V] {m₂ k : ℕ} (hk : 1 ≤ k)
    (f : ∀ r : ℕ, GradeIdx D r → V)
    (hzero : ∀ r : ℕ, r < k - m₂ → ∀ γ : GradeIdx D r, f r γ = 0) :
    (∑ r ∈ Finset.range k, ∑ γ : GradeIdx D r, f r γ) =
      ∑ i : BandIdx D (k - m₂) (k - 1), f i.1.1 i.2 := by
  let _ : Fintype { m : ℕ // k - m₂ ≤ m ∧ m ≤ k - 1 } :=
    Fintype.ofEquiv _ (BandIdx.iccSubtypeEquiv (k - m₂) (k - 1))
  rw [← Finset.sum_subset (s₁ := Finset.Icc (k - m₂) (k - 1))
    (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
    fun r hr hnot ↦ Finset.sum_eq_zero fun γ _ ↦ hzero r (by
      rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hnot; omega) γ]
  change _ = @Finset.sum (Σ r : { m : ℕ // k - m₂ ≤ m ∧ m ≤ k - 1 }, GradeIdx D r.1) _ _
    Finset.univ (fun i ↦ f i.1.1 i.2)
  rw [Fintype.sum_sigma, ← (BandIdx.iccSubtypeEquiv (k - m₂) (k - 1)).sum_comp
    (fun r : { m : ℕ // k - m₂ ≤ m ∧ m ≤ k - 1 } ↦ ∑ γ : GradeIdx D r.1, f r.1 γ)]
  exact (Finset.sum_coe_sort (Finset.Icc (k - m₂) (k - 1)) fun r ↦ ∑ γ : GradeIdx D r, f r γ).symm
private theorem mul_eq_add_bandRowBlock {ω B : GradedBlockMat D ℂ}
    (hω : ω.IsLowerUnitriangular) {m₂ k : ℕ} (hband : ω.IsBanded 0 m₂) (hk : 1 ≤ k) (m : ℕ) :
    ω.mul B k m = B k m + bandRowBlock ω m₂ k * bandColBlock B m₂ k m := by
  ext α β; rw [mul_apply_of_isLowerTriangular_left hω.1, Finset.sum_range_succ, hω.2 k,
    Matrix.one_mul, add_comm, Matrix.add_apply, Matrix.sum_apply, Matrix.add_apply]
  congr 1; simp_rw [Matrix.mul_apply, bandRowBlock_apply, bandColBlock_apply]
  exact sum_range_band_eq (m₂ := m₂) hk (fun r γ ↦ ω k r α γ * B r m γ β)
    fun r hr _ ↦ by rw [hband.2 k r (by omega), Matrix.zero_apply, zero_mul]

section BandGeronimus
variable {Q₂ : MvPolynomial (Fin D) ℂ} {u uCheck : MomentFunctional D}
  {m₂ k : ℕ} {M : BandIdx D (k - m₂) (k - 1) → TruncIdx D k}
  (h : IsGeronimusTransform Q₂ u uCheck)
  (hu : IsQuasiDefiniteFunctional u) (huCheck : IsQuasiDefiniteFunctional uCheck)
include h hu huCheck
theorem bandRowBlock_geronimusOmega₁ (hdeg : Q₂.totalDegree ≤ m₂) (hk : 1 ≤ k)
    (hM : IsPoisedGeronimus u uCheck m₂ k M) :
    bandRowBlock (geronimusOmega₁ u uCheck) m₂ k =
      -geronimusRRow u uCheck m₂ k M * (geronimusRSub u uCheck m₂ k M)⁻¹ := by
  suffices hmul : bandRowBlock (geronimusOmega₁ u uCheck) m₂ k *
      geronimusRSub u uCheck m₂ k M = -geronimusRRow u uCheck m₂ k M by
    rw [← hmul]; exact (Matrix.mul_nonsing_inv_cancel_right _ _ hM.isUnit_det).symm
  ext α j
  have hentry := congrArg (fun N ↦ N α (M j).idx)
    ((geronimusOmega₁_mul_geronimusR u huCheck).1 k (M j).grade.1 (M j).grade.2)
  rw [mul_eq_add_bandRowBlock (isLowerUnitriangular_geronimusOmega₁ u uCheck)
    (isBanded_geronimusOmega₁ h hu huCheck hdeg).1 hk, Matrix.add_apply,
    Matrix.zero_apply] at hentry
  change _ + (bandRowBlock (geronimusOmega₁ u uCheck) m₂ k * geronimusRSub u uCheck m₂ k M) α j = 0
    at hentry
  rw [Matrix.neg_apply, geronimusRRow_apply]; linear_combination hentry
theorem mvopr_and_choleskyH_geronimus_band (hdeg : Q₂.totalDegree ≤ m₂) (hk : 1 ≤ k)
    (hM : IsPoisedGeronimus u uCheck m₂ k M) :
    colMat (mvoprPoly uCheck k) = quasiDetLast (geronimusRSub u uCheck m₂ k M)
        (colMat ((mvoprPoly u).band m₂ k)) (geronimusRRow u uCheck m₂ k M)
        (colMat (mvoprPoly u k)) ∧
      (∀ x, colMat (mvoprEval uCheck x k) = quasiDetLast (geronimusRSub u uCheck m₂ k M)
        (colMat ((mvoprEval u x).band m₂ k)) (geronimusRRow u uCheck m₂ k M)
        (colMat (mvoprEval u x k))) ∧
      choleskyH uCheck k k = quasiDetLast (geronimusRSub u uCheck m₂ k M)
        (bandColBlock (geronimusR u uCheck) m₂ k k) (geronimusRRow u uCheck m₂ k M)
        (geronimusR u uCheck k k) := by
  have hω₁ := isLowerUnitriangular_geronimusOmega₁ u uCheck
  have hband := (isBanded_geronimusOmega₁ h hu huCheck hdeg).1
  have hrow := bandRowBlock_geronimusOmega₁ h hu huCheck hdeg hk hM
  have hm := mvopr_eq_quasiDetLast_of_sum (u := u) (uCheck := uCheck)
    (B := (mvoprPoly u).band m₂ k) hrow fun α ↦ by
      rw [← geronimusOmega₁_mulVec_mvoprPoly u uCheck, mulVec_apply_of_isLowerTriangular hω₁.1,
        Finset.sum_range_succ, hω₁.2 k]; congr 1
      · exact sum_range_band_eq (m₂ := m₂) hk
          (fun r γ ↦ geronimusOmega₁ u uCheck k r α γ • mvoprPoly u r γ)
          fun r hr _ ↦ by rw [hband.2 k r (by omega), Matrix.zero_apply, zero_smul]
      · simp [Matrix.one_apply]
  have hd := (geronimusOmega₁_mul_geronimusR u huCheck).2 k
  rw [mul_eq_add_bandRowBlock hω₁ hband hk, hrow] at hd
  exact ⟨hm.1, hm.2, by rw [quasiDetLast_eq_sub_mul, ← hd]; abel_nf; simp [Matrix.neg_mul]⟩
theorem choleskyH_mul_evalSpectral_geronimus_band (hm₂ : 1 ≤ m₂) (hdeg : Q₂.totalDegree ≤ m₂)
    (hm₂k : m₂ ≤ k) (hM : IsPoisedGeronimus u uCheck m₂ k M) :
    choleskyH uCheck k k * (evalSpectral Q₂ (k - m₂) k)ᵀ =
      quasiDetLast (geronimusRSub u uCheck m₂ k M) (bandColBlock (choleskyH u) m₂ k (k - m₂))
        (geronimusRRow u uCheck m₂ k M) 0 := by
  have hk : 1 ≤ k := le_trans hm₂ hm₂k
  have hsub := geronimusOmega₁_top_subdiag h hu huCheck hdeg (k - m₂)
  rw [Nat.sub_add_cancel hm₂k] at hsub
  have hd : (geronimusOmega₁ u uCheck).mul (choleskyH u) k (k - m₂) =
      choleskyH uCheck k k * (evalSpectral Q₂ (k - m₂) k)ᵀ := by
    rw [mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u), hsub,
      Matrix.nonsing_inv_mul_cancel_right _ _ (hu.isUnit_choleskyH (k - m₂))]
  rw [mul_eq_add_bandRowBlock (isLowerUnitriangular_geronimusOmega₁ u uCheck)
    (isBanded_geronimusOmega₁ h hu huCheck hdeg).1 hk,
    (isBlockDiag_choleskyH u) k (k - m₂) (by omega), zero_add,
    bandRowBlock_geronimusOmega₁ h hu huCheck hdeg hk hM] at hd
  rw [quasiDetLast_eq_sub_mul, zero_sub, ← hd]; simp [Matrix.neg_mul]
end BandGeronimus

end Papers.arxiv_1511_09129
