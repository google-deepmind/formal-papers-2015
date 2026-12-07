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
public import Papers.arxiv_1511_09129.TodaReductions
public import Papers.arxiv_1511_09129.TodaSpectral
public import Papers.arxiv_1511_09129.OneDimReduction
public import Papers.arxiv_1511_09129.Uvarov
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Intended-Domain Non-Degenerate Witnesses (`D = 2`)

This module provides non-degenerate intended-domain witnesses in dimension `D = 2` for
Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for multivariate
orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`), under standard
Lean axioms.

## Main declarations

* `boxSet`, `boxMeasure`, `boxMomentFunctional`, `bivarBoxFunctional`: uniform Lebesgue moment
  functionals on `[0, 1]^D` (`D = 2`), proved quasidefinite
  (`isQuasiDefiniteFunctional_boxMomentFunctional`) and exponentially bounded
  (`isExpBoundedMat_momentMat_boxMomentFunctional`).
* `exists_nondegenerate_bivar_momentFunctional`: existence of a bivariate quasidefinite moment
  functional with `Fintype.card (GradeIdx 2 k) = k + 1` and exponentially bounded moment matrix.
* `exists_nondegenerate_toda_flow_2d`: non-degenerate `D = 2` Toda flows for both the bivariate
  box moment matrix and the unit Gram matrix `G = 1` (quasidefinite along all entire left and
  right time flows).
* `exists_nondegenerate_geronimus_2d`: concrete `D = 2` quasidefinite functionals `u` and
  `uCheck = bivarBoxFunctional` with degree-1 polynomial `Q₂ = X 0 + 2` satisfying
  `IsGeronimusTransform Q₂ u uCheck` and exponential boundedness.
* `exists_nondegenerate_linearSpectral_2d`: concrete `D = 2` quasidefinite functionals `u`,
  `uCheck`, `uHat` with coprime degree-1 polynomials `Q₁ = X 1 + 2`, `Q₂ = X 0 + 2` satisfying
  `IsLinearSpectralTransform Q₁ Q₂ u uHat`, `IsGeronimusTransform Q₂ u uCheck`, and
  `uHat = polyMulFunctional Q₁ uCheck`.
* `exists_nondegenerate_todaSpectral_2d`: concrete `D = 2` exponentially bounded Gram matrices
  `G`, `GCheck`, `GHat` with non-constant coprime `Q₁, Q₂` satisfying `IsTodaGeronimus`,
  `IsTodaChristoffel`, `IsTodaLinearSpectral`, and quasidefiniteness at `t = 0`.
* `exists_nondegenerate_uvarov_mass_2d`: concrete `D = 2` positive point-mass Uvarov perturbation
  `uHat = bivarBoxFunctional + ξ • δ_{x₀}` where both `bivarBoxFunctional` and `uHat` are
  quasidefinite and all pivot matrices `massPivotMat` have nonzero determinant.
* `exists_nondegenerate_poised_and_bilinear_2d`: non-degenerate `D = 2` witnesses for
  `IsPoisedGeronimus`, `IsPoisedCGUFull`, `IsTodaPoisedFull`, `IsReinhardtDomain`, and
  nonempty intersection of `adjBaker₁Domain` and `baker₂Domain`.
* `exists_nondegenerate_toda_wave_expBounded_and_reduction_2d`: non-degenerate `D = 2` witness
  with nonzero entire flows `t₁, t₂`, non-identity Gauss–Borel factors `todaS₁`, `tildeS₂`,
  simultaneous exponential boundedness of `todaS₁`, `todaS₁.unitriInv`, `tildeS₂`, and
  `tildeS₂Inv`, local quasidefiniteness along `t₁`-perturbations, and `(X 0, X 0)`-invariance of
  `momentMat bivarBoxFunctional`.
-/

public section

namespace Papers.arxiv_1511_09129

open MvPolynomial MeasureTheory
open scoped Matrix Topology

/-! ### Non-degenerate `D = 2` intended-domain witnesses -/

/-- Closed unit cube `[0, 1]^D` in `Fin D → ℝ`. -/
def boxSet (D : ℕ) : Set (Fin D → ℝ) := { x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 }

theorem boxSet_def (D : ℕ) : boxSet D = { x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 } := by
  unfold boxSet; rfl

@[simp, grind =] theorem mem_boxSet_iff {D : ℕ} {x : Fin D → ℝ} :
    x ∈ boxSet D ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [boxSet_def]; rfl

private theorem boxSet_eq_pi (D : ℕ) :
    boxSet D = Set.pi Set.univ fun _ : Fin D ↦ Set.Icc (0 : ℝ) 1 := by
  ext x; simp [boxSet_def, Pi.le_def, forall_and]

private theorem measurableSet_boxSet (D : ℕ) : MeasurableSet (boxSet D) := by
  rw [boxSet_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private theorem volume_boxSet (D : ℕ) : volume (boxSet D) = 1 := by
  rw [boxSet_eq_pi, volume_pi_pi]
  simp [Real.volume_Icc]

/-- Uniform Lebesgue measure restricted to `[0, 1]^D`. -/
noncomputable def boxMeasure (D : ℕ) : Measure (Fin D → ℝ) := volume.restrict (boxSet D)

theorem boxMeasure_def (D : ℕ) : boxMeasure D = volume.restrict (boxSet D) := by
  unfold boxMeasure; rfl

private instance instIsFiniteMeasureBoxMeasure (D : ℕ) : IsFiniteMeasure (boxMeasure D) where
  measure_univ_lt_top := by rw [boxMeasure_def, Measure.restrict_apply_univ, volume_boxSet]; simp

private theorem continuous_eval_realToComplexVec {D : ℕ} (P : MvPolynomial (Fin D) ℂ) :
    Continuous fun x : Fin D → ℝ ↦ eval (realToComplexVec x) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    simp_rw [MvPolynomial.eval_monomial, Finsupp.prod]
    refine continuous_const.mul ?_
    induction α.support using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact ((Complex.continuous_ofReal.comp (continuous_apply i)).pow _).mul ih
  | add P₁ P₂ ih₁ ih₂ =>
    simp_rw [map_add]; exact ih₁.add ih₂

/-- Every complex polynomial is integrable against `boxMeasure D`. -/
theorem integrable_eval_boxMeasure (D : ℕ) (P : MvPolynomial (Fin D) ℂ) :
    Integrable (fun x ↦ eval (realToComplexVec x) P) (boxMeasure D) :=
  (continuous_eval_realToComplexVec P).continuousOn.integrableOn_compact
    (by rw [boxSet_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Complex moment functional `P ↦ ∫_{x ∈ [0, 1]^D} P(x) dx` of uniform Lebesgue measure on
`[0, 1]^D`. -/
noncomputable def boxMomentFunctional (D : ℕ) : MomentFunctional D :=
  borelMomentFunctional (boxMeasure D) (integrable_eval_boxMeasure D)

theorem boxMomentFunctional_def (D : ℕ) :
    boxMomentFunctional D =
      borelMomentFunctional (boxMeasure D) (integrable_eval_boxMeasure D) := by
  unfold boxMomentFunctional; rfl

@[simp, grind =] theorem boxMomentFunctional_apply (D : ℕ) (P : MvPolynomial (Fin D) ℂ) :
    boxMomentFunctional D P = ∫ x in boxSet D, eval (realToComplexVec x) P := by
  rw [boxMomentFunctional_def, borelMomentFunctional_apply, boxMeasure_def]

private theorem isQuasiDefiniteFunctional_of_pos_quadForm {D : ℕ} (u : MomentFunctional D)
    (hpos : ∀ m (v : TruncIdx D m → ℂ), v ≠ 0 →
      star v ⬝ᵥ ((momentMat u).trunc m *ᵥ v) ≠ 0) :
    IsQuasiDefiniteFunctional u := by
  intro m
  by_contra hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hpos m v hv_ne (by rw [hv_zero, dotProduct_zero])

private theorem mvPolynomial_complex_eq_zero_of_real_box {D : ℕ} (P : MvPolynomial (Fin D) ℂ)
    (h : ∀ x ∈ Set.pi Set.univ fun _ : Fin D ↦ Set.Ioo (0 : ℝ) 1,
      eval (realToComplexVec x) P = 0) :
    P = 0 := by
  let s : Fin D → Set ℂ := fun _ ↦ ((↑) : ℝ → ℂ) '' Set.Ioo (0 : ℝ) 1
  have hs : ∀ i, (s i).Infinite := fun _ ↦
    (Set.Ioo_infinite (zero_lt_one' ℝ)).image Complex.ofReal_injective.injOn
  refine MvPolynomial.funext_set s hs fun z hz ↦ ?_
  choose x hx hzx using fun i ↦ hz i (Set.mem_univ i)
  have heq : z = realToComplexVec x := funext fun i ↦ (hzx i).symm
  rw [heq, h x (fun i _ ↦ hx i), map_zero]

private theorem normSq_eval_box_integral_pos {D : ℕ} (P : MvPolynomial (Fin D) ℂ) (hP : P ≠ 0) :
    0 < ∫ x in boxSet D, ‖eval (realToComplexVec x) P‖ ^ 2 := by
  let f : (Fin D → ℝ) → ℝ := fun x ↦ ‖eval (realToComplexVec x) P‖ ^ 2
  have hf_cont : Continuous f := (continuous_eval_realToComplexVec P).norm.pow 2
  have hf_int : Integrable f (boxMeasure D) :=
    hf_cont.continuousOn.integrableOn_compact
      (by rw [boxSet_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hf_nn : 0 ≤ᵐ[boxMeasure D] f := Filter.Eventually.of_forall fun x ↦ sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg _) fun h0 ↦ hP ?_
  have hae : f =ᵐ[boxMeasure D] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp h0.symm
  let U : Set (Fin D → ℝ) := Set.pi Set.univ fun _ : Fin D ↦ Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_sub : U ⊆ boxSet D := fun x hx i ↦ Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))
  have hae_U : f =ᵐ[volume.restrict U] 0 := ae_restrict_of_ae_restrict_of_subset hU_sub hae
  have hEqOn : Set.EqOn f 0 U := MeasureTheory.Measure.eqOn_open_of_ae_eq hae_U hU_open
    hf_cont.continuousOn continuous_zero.continuousOn
  refine mvPolynomial_complex_eq_zero_of_real_box P fun x hx ↦ ?_
  have hfx := hEqOn hx
  dsimp only [f, Pi.zero_apply] at hfx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hfx)

private theorem integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem quadForm_boxMomentFunctional_eq {D m : ℕ} (v : TruncIdx D m → ℂ) :
    let P : MvPolynomial (Fin D) ℂ :=
      ∑ i : TruncIdx D m, star (v i) • monomialPolyVec D i.grade.1 i.idx
    star v ⬝ᵥ ((momentMat (boxMomentFunctional D)).trunc m *ᵥ v) =
      ((∫ x in boxSet D, ‖eval (realToComplexVec x) P‖ ^ 2 : ℝ) : ℂ) := by
  intro P
  have hint : ∀ i j : TruncIdx D m,
      Integrable (fun x ↦ star (v i) * eval (realToComplexVec x)
        (monomialPolyVec D i.grade.1 i.idx) *
        (v j * eval (realToComplexVec x) (monomialPolyVec D j.grade.1 j.idx))) (boxMeasure D) :=
    fun i j ↦ by
      have h1 := ((integrable_eval_boxMeasure D
        (monomialPolyVec D i.grade.1 i.idx * monomialPolyVec D j.grade.1 j.idx)).const_mul
        (star (v i))).const_mul (v j)
      refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [map_mul]; ring
  have hnorm : (fun x : Fin D → ℝ ↦ ((‖eval (realToComplexVec x) P‖ ^ 2 : ℝ) : ℂ)) =
      fun x : Fin D → ℝ ↦ ∑ i : TruncIdx D m, ∑ j : TruncIdx D m,
        star (v i) * eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) *
          (v j * eval (realToComplexVec x) (monomialPolyVec D j.grade.1 j.idx)) := by
    ext x
    have hconj : star (eval (realToComplexVec x) P) =
        ∑ i : TruncIdx D m,
          v i * eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) := by
      simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hreal : star (eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx)) =
          eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) := by
        rw [monomialPolyVec_apply, MvPolynomial.eval_monomial, one_mul,
          Finsupp.prod_of_support_subset i.idx.val (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        simp [realToComplexVec_apply]
      rw [hreal, mul_comm]
    have hsumP : eval (realToComplexVec x) P =
        ∑ i : TruncIdx D m, star (v i) *
          eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) := by
      simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, hconj, hsumP,
      Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show ((∫ x in boxSet D, ‖eval (realToComplexVec x) P‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in boxSet D, ((‖eval (realToComplexVec x) P‖ ^ 2 : ℝ) : ℂ) from
    (integral_ofReal (𝕜 := ℂ)).symm,
    hnorm, ← boxMeasure_def,
    integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦ hint i j]
  simp_rw [integral_finset_sum' _ fun j _ ↦ hint _ j]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [GradedBlockMat.trunc_apply, momentMat_def, pairPolyVec_apply, boxMomentFunctional_apply,
    ← boxMeasure_def]
  have heq : (fun x ↦ star (v i) * eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) *
      (v j * eval (realToComplexVec x) (monomialPolyVec D j.grade.1 j.idx))) =
      fun x ↦ (star (v i) * v j) *
        eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx *
          monomialPolyVec D j.grade.1 j.idx) := funext fun x ↦ by
    simp only [map_mul]; ring
  rw [heq, integral_const_mul]
  dsimp only [star]
  ring

private theorem linearIndependent_monomialPolyVec (D : ℕ) :
    LinearIndependent ℂ (fun p : Σ k : ℕ, GradeIdx D k ↦ monomialPolyVec D p.1 p.2) := by
  let e : (Σ k : ℕ, GradeIdx D k) ≃ (Fin D →₀ ℕ) :=
    ⟨fun p ↦ p.2.val, fun γ ↦ ⟨γ.degree, ⟨γ, (Finsupp.degree_eq_sum γ).symm⟩⟩,
     fun ⟨k, ⟨γ, hγ⟩⟩ ↦ by
       have hk : γ.degree = k := (Finsupp.degree_eq_sum γ).trans hγ; subst hk; rfl,
     fun _ ↦ rfl⟩
  have hlin : LinearIndependent ℂ (fun γ : Fin D →₀ ℕ ↦ (monomial γ (1 : ℂ))) :=
    MvPolynomial.basisMonomials (Fin D) ℂ |>.linearIndependent
  convert hlin.comp e e.injective using 1
  funext p
  exact (monomialPolyVec_apply D p.1 p.2).symm

/-- The uniform Lebesgue moment functional on `[0, 1]^D` is quasidefinite for every `D : ℕ`. -/
theorem isQuasiDefiniteFunctional_boxMomentFunctional (D : ℕ) :
    IsQuasiDefiniteFunctional (boxMomentFunctional D) := by
  refine isQuasiDefiniteFunctional_of_pos_quadForm (boxMomentFunctional D) fun m v hv hzero ↦ ?_
  let P : MvPolynomial (Fin D) ℂ :=
    ∑ i : TruncIdx D m, star (v i) • monomialPolyVec D i.grade.1 i.idx
  have hP_ne : P ≠ 0 := by
    intro hP0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    let emb : TruncIdx D m ↪ Σ k : ℕ, GradeIdx D k :=
      ⟨fun i ↦ ⟨i.grade.1, i.idx⟩, fun ⟨⟨g₁, h₁⟩, α₁⟩ ⟨⟨g₂, h₂⟩, α₂⟩ heq ↦ by
        cases Sigma.mk.inj_iff.mp heq with
        | intro hg ha =>
          have hg' : g₁ = g₂ := hg
          subst hg'; cases eq_of_heq ha; rfl⟩
    have hli := (linearIndependent_monomialPolyVec D).comp emb emb.injective
    exact star_ne_zero.mpr hi₀ (Fintype.linearIndependent_iff.mp hli
      (fun i ↦ star (v i)) (by dsimp only [P] at hP0; exact hP0) i₀)
  rw [quadForm_boxMomentFunctional_eq v, Complex.ofReal_eq_zero] at hzero
  exact (normSq_eval_box_integral_pos P hP_ne).ne' hzero

/-- The moment matrix of `boxMomentFunctional D` is exponentially bounded with `C = 1, R = 1`. -/
theorem isExpBoundedMat_momentMat_boxMomentFunctional (D : ℕ) :
    IsExpBoundedMat (momentMat (boxMomentFunctional D)) := by
  refine ⟨1, 1, zero_le_one, le_rfl, fun k l α β ↦ ?_⟩
  rw [momentMat_apply, boxMomentFunctional_apply, one_pow, mul_one, ← boxMeasure_def]
  have hae : ∀ᵐ x ∂boxMeasure D,
      ‖eval (realToComplexVec x) (monomial (α.val + β.val) (1 : ℂ))‖ ≤ (1 : ℝ) := by
    refine (ae_restrict_iff' (measurableSet_boxSet D)).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [mem_boxSet_iff] at hx
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, norm_prod]
    induction (α.val + β.val).support using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hle1 : ‖realToComplexVec x i ^ (α.val + β.val) i‖ ≤ 1 := by
        rw [norm_pow, realToComplexVec_apply, Complex.norm_real, Real.norm_of_nonneg (hx i).1]
        exact pow_le_one₀ (hx i).1 (hx i).2
      calc ‖realToComplexVec x i ^ (α.val + β.val) i‖ *
            ∏ b ∈ s, ‖realToComplexVec x b ^ (α.val + β.val) b‖
          ≤ 1 * 1 := mul_le_mul hle1 ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
  have hvol : (boxMeasure D).real Set.univ = 1 := by
    rw [Measure.real_def, boxMeasure_def, Measure.restrict_apply_univ, volume_boxSet,
      ENNReal.toReal_one]
  rwa [hvol, one_mul] at hle

/-- Canonical non-degenerate bivariate (`D = 2`) moment functional given by uniform Lebesgue measure
on `[0, 1]^2`. -/
noncomputable def bivarBoxFunctional : MomentFunctional 2 := boxMomentFunctional 2

theorem bivarBoxFunctional_def : bivarBoxFunctional = boxMomentFunctional 2 := by
  unfold bivarBoxFunctional; rfl

/-- Dimension formula `|[k]| = k + 1` in `D = 2` (`|[k]| ≥ 2` for `k ≥ 1`). -/
theorem card_gradeIdx_two (k : ℕ) : Fintype.card (GradeIdx 2 k) = k + 1 := by
  rw [card_gradeIdx (by omega) k]
  have h : 2 + k - 1 = k + 1 := by omega
  rw [h, Nat.choose_succ_self_right]

/-- Witness of a non-degenerate `D = 2` multivariate moment functional: `bivarBoxFunctional` is
quasidefinite, its moment matrix is exponentially bounded, and its grade blocks have size
`|[k]| = k + 1 ≥ 2` for `k ≥ 1`. -/
theorem exists_nondegenerate_bivar_momentFunctional :
    ∃ u : MomentFunctional 2,
      IsQuasiDefiniteFunctional u ∧
      IsExpBoundedMat (momentMat u) ∧
      ∀ k : ℕ, Fintype.card (GradeIdx 2 k) = k + 1 :=
  ⟨bivarBoxFunctional, isQuasiDefiniteFunctional_boxMomentFunctional 2,
    isExpBoundedMat_momentMat_boxMomentFunctional 2, card_gradeIdx_two⟩

/-- Non-degenerate `D = 2` Toda hierarchy witnesses:
1. `G = momentMat bivarBoxFunctional` is exponentially bounded and quasidefinite at `t = 0`.
2. `G = (1 : GradedBlockMat 2 ℂ)` is exponentially bounded and `todaGram 1 t₁ 0` and
   `todaGram 1 0 t₂` are quasidefinite for all entire time sequences `t₁, t₂` (including nonzero
   degree-1 flows). -/
theorem exists_nondegenerate_toda_flow_2d :
    (IsExpBoundedMat (momentMat bivarBoxFunctional) ∧
      IsQuasiDefiniteMat (todaGram (momentMat bivarBoxFunctional) 0 0)) ∧
    (IsExpBoundedMat (1 : GradedBlockMat 2 ℂ) ∧
      (∀ t₁ : TimeSeq 2, IsEntireTime t₁ →
        IsQuasiDefiniteMat (todaGram (1 : GradedBlockMat 2 ℂ) t₁ 0)) ∧
      (∀ t₂ : TimeSeq 2, IsEntireTime t₂ →
        IsQuasiDefiniteMat (todaGram (1 : GradedBlockMat 2 ℂ) 0 t₂))) := by
  refine ⟨⟨isExpBoundedMat_momentMat_boxMomentFunctional 2, ?_⟩,
    ⟨⟨1, 1, zero_le_one, le_rfl, fun k l α β ↦ ?_⟩, fun t₁ _ m ↦ ?_, fun t₂ _ m ↦ ?_⟩⟩
  · rw [todaGram_zero]; exact isQuasiDefiniteFunctional_boxMomentFunctional 2
  · by_cases hkl : k = l
    · subst hkl; rw [GradedBlockMat.one_apply_diag, one_pow, mul_one]
      by_cases hab : α = β
      · subst hab; simp
      · simp [hab]
    · simp [GradedBlockMat.one_apply_of_ne hkl]
  · have hgram : todaGram (1 : GradedBlockMat 2 ℂ) t₁ 0 = vacuumWave t₁ := by
      rw [todaGram_def, neg_zero, vacuumWave_zero, GradedBlockMat.transpose_one,
        GradedBlockMat.mul_one, GradedBlockMat.mul_one]
    rw [hgram, GradedBlockMat.det_trunc_of_isUpperTriangular (isUpperTriangular_vacuumWave t₁)]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    rw [vacuumWave_diag, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  · have hgram : todaGram (1 : GradedBlockMat 2 ℂ) 0 t₂ = (vacuumWave (-t₂)).transpose := by
      rw [todaGram_def, vacuumWave_zero, GradedBlockMat.one_mul, GradedBlockMat.one_mul]
    have hL₂ := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_vacuumWave (-t₂))
    rw [hgram, GradedBlockMat.det_trunc_of_isLowerTriangular hL₂]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
    rw [GradedBlockMat.transpose_apply, vacuumWave_diag, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (Complex.exp_ne_zero _)

private theorem isQuasiDefiniteFunctional_polyMul_pos_real {D : ℕ}
    (Q : MvPolynomial (Fin D) ℂ) (hpos : ∀ x ∈ boxSet D, ∃ r : ℝ, 0 < r ∧
      eval (realToComplexVec x) Q = r) :
    IsQuasiDefiniteFunctional (polyMulFunctional Q (boxMomentFunctional D)) := by
  refine isQuasiDefiniteFunctional_of_pos_quadForm _ fun m v hv hzero ↦ ?_
  let P : MvPolynomial (Fin D) ℂ :=
    ∑ i : TruncIdx D m, star (v i) • monomialPolyVec D i.grade.1 i.idx
  have hP_ne : P ≠ 0 := by
    intro hP0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    let emb : TruncIdx D m ↪ Σ k : ℕ, GradeIdx D k :=
      ⟨fun i ↦ ⟨i.grade.1, i.idx⟩, fun ⟨⟨g₁, h₁⟩, α₁⟩ ⟨⟨g₂, h₂⟩, α₂⟩ heq ↦ by
        cases Sigma.mk.inj_iff.mp heq with
        | intro hg ha =>
          have hg' : g₁ = g₂ := hg
          subst hg'; cases eq_of_heq ha; rfl⟩
    have hli := (linearIndependent_monomialPolyVec D).comp emb emb.injective
    exact star_ne_zero.mpr hi₀ (Fintype.linearIndependent_iff.mp hli
      (fun i ↦ star (v i)) (by dsimp only [P] at hP0; exact hP0) i₀)
  let f : (Fin D → ℝ) → ℝ :=
    fun x ↦ (eval (realToComplexVec x) Q).re * ‖eval (realToComplexVec x) P‖ ^ 2
  have hf_cont : Continuous f :=
    (Complex.continuous_re.comp (continuous_eval_realToComplexVec Q)).mul
      ((continuous_eval_realToComplexVec P).norm.pow 2)
  have hf_int : Integrable f (boxMeasure D) :=
    hf_cont.continuousOn.integrableOn_compact
      (by rw [boxSet_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hquad : star v ⬝ᵥ ((momentMat (polyMulFunctional Q (boxMomentFunctional D))).trunc m *ᵥ v) =
      ((∫ x in boxSet D, f x : ℝ) : ℂ) := by
    have hint : ∀ i j : TruncIdx D m, Integrable (fun x ↦
        (star (v i) * v j) * eval (realToComplexVec x) (Q * (monomialPolyVec D i.grade.1 i.idx *
          monomialPolyVec D j.grade.1 j.idx))) (boxMeasure D) := fun i j ↦
      (integrable_eval_boxMeasure D _).const_mul _
    have hnorm_on : Set.EqOn (fun x : Fin D → ℝ ↦ ((f x : ℝ) : ℂ))
        (fun x : Fin D → ℝ ↦ ∑ i : TruncIdx D m, ∑ j : TruncIdx D m,
          (star (v i) * v j) * eval (realToComplexVec x) (Q * (monomialPolyVec D i.grade.1 i.idx *
            monomialPolyVec D j.grade.1 j.idx))) (boxSet D) := by
      intro x hx
      dsimp only
      obtain ⟨r, _, hr⟩ := hpos x hx
      have hconj : star (eval (realToComplexVec x) P) =
          ∑ i : TruncIdx D m,
            v i * eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) := by
        simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hreal : star (eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx)) =
            eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) := by
          rw [monomialPolyVec_apply, MvPolynomial.eval_monomial, one_mul,
            Finsupp.prod_of_support_subset i.idx.val (Finset.subset_univ _) _
              (fun _ _ ↦ pow_zero _)]
          simp [realToComplexVec_apply]
        rw [hreal, mul_comm]
      have hsumP : eval (realToComplexVec x) P =
          ∑ i : TruncIdx D m, star (v i) *
            eval (realToComplexVec x) (monomialPolyVec D i.grade.1 i.idx) := by
        simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      have hQr : ((f x : ℝ) : ℂ) = eval (realToComplexVec x) Q *
          (star (eval (realToComplexVec x) P) * eval (realToComplexVec x) P) := by
        dsimp only [f]
        rw [hr, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul',
          ← Complex.star_def]
      rw [hQr, hconj, hsumP]
      simp_rw [map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [show ((∫ x in boxSet D, f x : ℝ) : ℂ) = ∫ x in boxSet D, ((f x : ℝ) : ℂ) from
        (integral_ofReal (𝕜 := ℂ)).symm,
      MeasureTheory.setIntegral_congr_fun (measurableSet_boxSet D) hnorm_on,
      ← boxMeasure_def,
      integral_finset_sum' _ fun i _ ↦ integrable_finset_sum' _ fun j _ ↦ hint i j]
    simp_rw [integral_finset_sum' _ fun j _ ↦ hint _ j]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [GradedBlockMat.trunc_apply, momentMat_def, pairPolyVec_apply,
      polyMulFunctional_apply, boxMomentFunctional_apply, ← boxMeasure_def,
      integral_const_mul, mul_assoc]
    dsimp only [star]
    ring
  rw [hquad, Complex.ofReal_eq_zero] at hzero
  have hf_nn : 0 ≤ᵐ[boxMeasure D] f := by
    refine (ae_restrict_iff' (measurableSet_boxSet D)).mpr
      (Filter.Eventually.of_forall fun x hx ↦ ?_)
    obtain ⟨r, hr_pos, hr⟩ := hpos x hx
    dsimp only [f]
    rw [hr, Complex.ofReal_re]
    exact mul_nonneg hr_pos.le (sq_nonneg _)
  have hae : f =ᵐ[boxMeasure D] 0 := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp hzero
  let U : Set (Fin D → ℝ) := Set.pi Set.univ fun _ : Fin D ↦ Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_sub : U ⊆ boxSet D := fun x hx i ↦ Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))
  have hae_U : f =ᵐ[volume.restrict U] 0 := ae_restrict_of_ae_restrict_of_subset hU_sub hae
  have hEqOn : Set.EqOn f 0 U := MeasureTheory.Measure.eqOn_open_of_ae_eq hae_U hU_open
    hf_cont.continuousOn continuous_zero.continuousOn
  refine hP_ne (mvPolynomial_complex_eq_zero_of_real_box P fun x hx ↦ ?_)
  have hfx := hEqOn hx
  dsimp only [f, Pi.zero_apply] at hfx
  obtain ⟨r, hr_pos, hr⟩ := hpos x (hU_sub hx)
  rw [hr, Complex.ofReal_re, mul_eq_zero] at hfx
  rcases hfx with hr0 | hP0
  · exact absurd hr0 hr_pos.ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hP0)

private theorem norm_eval_monomial_le_one {D : ℕ} {x : Fin D → ℝ} (hx : x ∈ boxSet D)
    (γ : Fin D →₀ ℕ) :
    ‖eval (realToComplexVec x) (monomial γ (1 : ℂ))‖ ≤ 1 := by
  rw [mem_boxSet_iff] at hx
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, norm_prod]
  induction γ.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hle1 : ‖realToComplexVec x i ^ γ i‖ ≤ 1 := by
      rw [norm_pow, realToComplexVec_apply, Complex.norm_real, Real.norm_of_nonneg (hx i).1]
      exact pow_le_one₀ (hx i).1 (hx i).2
    calc ‖realToComplexVec x i ^ γ i‖ * ∏ b ∈ s, ‖realToComplexVec x b ^ γ b‖
        ≤ 1 * 1 := mul_le_mul hle1 ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1

private theorem isExpBoundedMat_polyMul_boxMoment {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) :
    IsExpBoundedMat (momentMat (polyMulFunctional Q (boxMomentFunctional D))) := by
  let S : ℝ := ∑ γ ∈ Q.support, ‖Q.coeff γ‖
  refine ⟨S, 1, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, le_rfl, fun k l α β ↦ ?_⟩
  rw [momentMat_apply, polyMulFunctional_apply, boxMomentFunctional_apply, one_pow, mul_one,
    ← boxMeasure_def]
  have hbound : ∀ x ∈ boxSet D, ‖eval (realToComplexVec x) (Q * monomial (α.val + β.val) 1)‖ ≤
      S := fun x hx ↦ by
    have hmon : ‖eval (realToComplexVec x) (monomial (α.val + β.val) (1 : ℂ))‖ ≤ 1 :=
      norm_eval_monomial_le_one hx (α.val + β.val)
    have hQ : ‖eval (realToComplexVec x) Q‖ ≤ S := by
      conv_lhs => arg 1; arg 2; rw [Q.as_sum]
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
      have hterm : eval (realToComplexVec x) (monomial γ (Q.coeff γ)) =
          Q.coeff γ * eval (realToComplexVec x) (monomial γ (1 : ℂ)) := by
        simp [MvPolynomial.eval_monomial]
      rw [hterm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_eval_monomial_le_one hx γ)
    rw [map_mul, norm_mul]
    calc ‖eval (realToComplexVec x) Q‖ *
          ‖eval (realToComplexVec x) (monomial (α.val + β.val) (1 : ℂ))‖
        ≤ S * 1 := mul_le_mul hQ hmon (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = S := mul_one S
  have hae : ∀ᵐ x ∂boxMeasure D,
      ‖eval (realToComplexVec x) (Q * monomial (α.val + β.val) 1)‖ ≤ S :=
    (ae_restrict_iff' (measurableSet_boxSet D)).mpr (Filter.Eventually.of_forall hbound)
  have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
  have hvol : (boxMeasure D).real Set.univ = 1 := by
    rw [Measure.real_def, boxMeasure_def, Measure.restrict_apply_univ, volume_boxSet,
      ENNReal.toReal_one]
  rwa [hvol, mul_one] at hle

private theorem totalDegree_X_add_two {D : ℕ} (i : Fin D) :
    (X i + C (2 : ℂ) : MvPolynomial (Fin D) ℂ).totalDegree = 1 := by
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
  · have hadd : (X i + C (2 : ℂ) : MvPolynomial (Fin D) ℂ).coeff (Finsupp.single i 1) =
        (X i : MvPolynomial (Fin D) ℂ).coeff (Finsupp.single i 1) +
          (C (2 : ℂ) : MvPolynomial (Fin D) ℂ).coeff (Finsupp.single i 1) :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) (Finsupp.single i 1)
    have hcoeff : (X i + C (2 : ℂ) : MvPolynomial (Fin D) ℂ).coeff (Finsupp.single i 1) = 1 := by
      rw [hadd, MvPolynomial.coeff_X, ite_eq_left rfl, MvPolynomial.coeff_C,
        ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)), add_zero]
    have hmem : Finsupp.single i 1 ∈ (X i + C (2 : ℂ) : MvPolynomial (Fin D) ℂ).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := Finset.le_sup (f := fun s : Fin D →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
    rw [Finsupp.sum_single_index rfl] at hle
    exact hle

private theorem isRelPrime_X_one_X_zero :
    IsRelPrime (X 1 + C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) (X 0 + C (2 : ℂ)) := by
  let φ := MvPolynomial.finSuccEquiv ℂ 1
  have hC2 : φ (C (2 : ℂ)) = Polynomial.C (C (2 : ℂ)) := by
    rw [map_ofNat, map_ofNat, ← map_ofNat Polynomial.C 2, ← map_ofNat MvPolynomial.C 2]
  have himg₂ : φ (X 0 + C (2 : ℂ)) = Polynomial.X + Polynomial.C (C (2 : ℂ)) := by
    rw [map_add, MvPolynomial.finSuccEquiv_X_zero, hC2]
  have himg₁ : φ (X 1 + C (2 : ℂ)) = Polynomial.C (X 0 + C (2 : ℂ)) := by
    rw [map_add, show (1 : Fin 2) = (0 : Fin 1).succ from rfl,
      MvPolynomial.finSuccEquiv_X_succ, hC2, ← map_add]
  have hirr : Irreducible (X 0 + C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) := by
    rw [← MulEquiv.irreducible_iff φ]
    change Irreducible (φ (X 0 + C (2 : ℂ)))
    rw [himg₂, show Polynomial.X + Polynomial.C (C (2 : ℂ)) =
      Polynomial.X - Polynomial.C (-C (2 : ℂ)) from by rw [map_neg, sub_neg_eq_add]]
    exact Polynomial.irreducible_X_sub_C _
  refine (hirr.isRelPrime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have hdvd' := map_dvd φ hdvd
  rw [himg₁, himg₂] at hdvd'
  obtain ⟨R, hR⟩ := hdvd'
  have hdeg0 : (Polynomial.C (X 0 + C (2 : ℂ) : MvPolynomial (Fin 1) ℂ)).natDegree = 0 :=
    Polynomial.natDegree_C _
  have hXne : (Polynomial.X - Polynomial.C (-C (2 : ℂ) : MvPolynomial (Fin 1) ℂ)) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hR0 : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    have hc : (X 0 + C (2 : ℂ) : MvPolynomial (Fin 1) ℂ) ≠ 0 := by
      intro hc0
      have he := congrArg (eval fun _ ↦ (0 : ℂ)) hc0
      simp at he
    exact hc (Polynomial.C_eq_zero.mp hR)
  have hdeg_mul := Polynomial.natDegree_mul
    (show Polynomial.X + Polynomial.C (C (2 : ℂ) : MvPolynomial (Fin 1) ℂ) ≠ 0 by
      simpa [sub_eq_add_neg] using hXne) hR0
  have hdegX : (Polynomial.X + Polynomial.C (C (2 : ℂ) : MvPolynomial (Fin 1) ℂ)).natDegree = 1 :=
    by rw [show Polynomial.X + Polynomial.C (C (2 : ℂ) : MvPolynomial (Fin 1) ℂ) =
      Polynomial.X - Polynomial.C (-C (2 : ℂ)) from by rw [map_neg, sub_neg_eq_add],
      Polynomial.natDegree_X_sub_C]
  rw [← hR, hdeg0, hdegX] at hdeg_mul
  omega

/-- Non-degenerate `D = 2` Geronimus transformation witness: `uCheck = bivarBoxFunctional` and
`u = Q₂ • bivarBoxFunctional` with `Q₂ = X 0 + 2` (`totalDegree = 1`) are both quasidefinite and
exponentially bounded, with `IsGeronimusTransform Q₂ u uCheck`. -/
theorem exists_nondegenerate_geronimus_2d :
    ∃ (Q₂ : MvPolynomial (Fin 2) ℂ) (u uCheck : MomentFunctional 2),
      Q₂.totalDegree = 1 ∧
      IsGeronimusTransform Q₂ u uCheck ∧
      IsQuasiDefiniteFunctional u ∧
      IsQuasiDefiniteFunctional uCheck ∧
      IsExpBoundedMat (momentMat u) ∧
      IsExpBoundedMat (momentMat uCheck) := by
  let Q₂ : MvPolynomial (Fin 2) ℂ := X 0 + C 2
  let uCheck : MomentFunctional 2 := bivarBoxFunctional
  let u : MomentFunctional 2 := polyMulFunctional Q₂ uCheck
  have hpos₂ : ∀ x ∈ boxSet 2, ∃ r : ℝ, 0 < r ∧ eval (realToComplexVec x) Q₂ = r := by
    intro x hx
    rw [mem_boxSet_iff] at hx
    refine ⟨x 0 + 2, by linarith [(hx 0).1], ?_⟩
    simp [Q₂, realToComplexVec_apply]
  exact ⟨Q₂, u, uCheck, totalDegree_X_add_two 0,
    (isGeronimusTransform_iff Q₂ u uCheck).mpr rfl,
    isQuasiDefiniteFunctional_polyMul_pos_real Q₂ hpos₂,
    isQuasiDefiniteFunctional_boxMomentFunctional 2,
    isExpBoundedMat_polyMul_boxMoment Q₂,
    isExpBoundedMat_momentMat_boxMomentFunctional 2⟩

/-- Non-degenerate `D = 2` linear spectral transformation witness: `u = Q₂ • bivarBoxFunctional`,
`uCheck = bivarBoxFunctional`, `uHat = Q₁ • bivarBoxFunctional` with coprime degree-1 polynomials
`Q₁ = X 1 + 2`, `Q₂ = X 0 + 2` are all quasidefinite and exponentially bounded, and satisfy
`IsGeronimusTransform Q₂ u uCheck`, `uHat = polyMulFunctional Q₁ uCheck`, and
`IsLinearSpectralTransform Q₁ Q₂ u uHat`. -/
theorem exists_nondegenerate_linearSpectral_2d :
    ∃ (Q₁ Q₂ : MvPolynomial (Fin 2) ℂ) (u uCheck uHat : MomentFunctional 2),
      Q₁.totalDegree = 1 ∧
      Q₂.totalDegree = 1 ∧
      IsRelPrime Q₁ Q₂ ∧
      IsGeronimusTransform Q₂ u uCheck ∧
      uHat = polyMulFunctional Q₁ uCheck ∧
      IsLinearSpectralTransform Q₁ Q₂ u uHat ∧
      IsQuasiDefiniteFunctional u ∧
      IsQuasiDefiniteFunctional uCheck ∧
      IsQuasiDefiniteFunctional uHat ∧
      IsExpBoundedMat (momentMat u) ∧
      IsExpBoundedMat (momentMat uCheck) ∧
      IsExpBoundedMat (momentMat uHat) := by
  let Q₁ : MvPolynomial (Fin 2) ℂ := X 1 + C 2
  let Q₂ : MvPolynomial (Fin 2) ℂ := X 0 + C 2
  let uCheck : MomentFunctional 2 := bivarBoxFunctional
  let u : MomentFunctional 2 := polyMulFunctional Q₂ uCheck
  let uHat : MomentFunctional 2 := polyMulFunctional Q₁ uCheck
  have hpos₁ : ∀ x ∈ boxSet 2, ∃ r : ℝ, 0 < r ∧ eval (realToComplexVec x) Q₁ = r := by
    intro x hx; rw [mem_boxSet_iff] at hx
    refine ⟨x 1 + 2, by linarith [(hx 1).1], by simp [Q₁, realToComplexVec_apply]⟩
  have hpos₂ : ∀ x ∈ boxSet 2, ∃ r : ℝ, 0 < r ∧ eval (realToComplexVec x) Q₂ = r := by
    intro x hx; rw [mem_boxSet_iff] at hx
    refine ⟨x 0 + 2, by linarith [(hx 0).1], by simp [Q₂, realToComplexVec_apply]⟩
  have hG : IsGeronimusTransform Q₂ u uCheck := (isGeronimusTransform_iff Q₂ u uCheck).mpr rfl
  exact ⟨Q₁, Q₂, u, uCheck, uHat, totalDegree_X_add_two 1, totalDegree_X_add_two 0,
    isRelPrime_X_one_X_zero, hG, rfl, isLinearSpectralTransform_of_geronimus hG rfl,
    isQuasiDefiniteFunctional_polyMul_pos_real Q₂ hpos₂,
    isQuasiDefiniteFunctional_boxMomentFunctional 2,
    isQuasiDefiniteFunctional_polyMul_pos_real Q₁ hpos₁,
    isExpBoundedMat_polyMul_boxMoment Q₂,
    isExpBoundedMat_momentMat_boxMomentFunctional 2,
    isExpBoundedMat_polyMul_boxMoment Q₁⟩

/-- Non-degenerate `D = 2` Toda linear spectral transformation witness: `G = momentMat u`,
`GCheck = momentMat uCheck`, `GHat = momentMat uHat` with coprime degree-1 polynomials
`Q₁ = X 1 + 2`, `Q₂ = X 0 + 2` are exponentially bounded, satisfy `IsTodaGeronimus Q₂ G GCheck`,
`IsTodaChristoffel Q₁ GCheck GHat`, and `IsTodaLinearSpectral Q₁ Q₂ G GHat`, and their Toda Gram
evolutions are quasidefinite at `t = 0`. -/
theorem exists_nondegenerate_todaSpectral_2d :
    ∃ (Q₁ Q₂ : MvPolynomial (Fin 2) ℂ) (G GCheck GHat : GradedBlockMat 2 ℂ),
      Q₁.totalDegree = 1 ∧
      Q₂.totalDegree = 1 ∧
      IsRelPrime Q₁ Q₂ ∧
      IsExpBoundedMat G ∧
      IsExpBoundedMat GCheck ∧
      IsExpBoundedMat GHat ∧
      IsTodaGeronimus Q₂ G GCheck ∧
      IsTodaChristoffel Q₁ GCheck GHat ∧
      IsTodaLinearSpectral Q₁ Q₂ G GHat ∧
      IsQuasiDefiniteMat (todaGram G 0 0) ∧
      IsQuasiDefiniteMat (todaGram GCheck 0 0) ∧
      IsQuasiDefiniteMat (todaGram GHat 0 0) := by
  obtain ⟨Q₁, Q₂, u, uCheck, uHat, hdeg₁, hdeg₂, hrel, hG, hC, _, hqdu, hqdc, hqdh,
    hebu, hebc, hebh⟩ := exists_nondegenerate_linearSpectral_2d
  refine ⟨Q₁, Q₂, momentMat u, momentMat uCheck, momentMat uHat, hdeg₁, hdeg₂, hrel,
    hebu, hebc, hebh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTodaGeronimus_iff]
    exact (momentMat_of_isGeronimusTransform hG).2
  · rw [isTodaChristoffel_iff, hC]
    exact (momentMat_polyMulFunctional Q₁ uCheck).1
  · rw [isTodaLinearSpectral_iff, hC, (momentMat_polyMulFunctional Q₁ uCheck).1,
      GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨isRowFinite_evalSpectral Q₁,
        GradedBlockMat.isColFinite_transpose_iff.mpr (isRowFinite_evalSpectral Q₂)⟩)),
      (momentMat_of_isGeronimusTransform hG).2]
  · rw [todaGram_zero]; exact hqdu
  · rw [todaGram_zero]; exact hqdc
  · rw [todaGram_zero]; exact hqdh

/-- Non-degenerate `D = 2` 0D-Uvarov point-mass perturbation witness: adding a positive point mass
at the origin to `bivarBoxFunctional` yields a quasidefinite functional `uHat` with every pivot
matrix `massPivotMat` invertible. -/
theorem exists_nondegenerate_uvarov_mass_2d :
    ∃ (pts : Fin 1 → Fin 2 → ℂ) (ξ : Fin 1 → ℂ),
      ξ 0 ≠ 0 ∧
      IsQuasiDefiniteFunctional bivarBoxFunctional ∧
      IsQuasiDefiniteFunctional (bivarBoxFunctional + massFunctional pts ξ) ∧
      (∀ m : ℕ, IsUnit (massPivotMat bivarBoxFunctional pts ξ m).det) := by
  let pts : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ 0
  let ξ : Fin 1 → ℂ := fun _ ↦ 1
  have hu : IsQuasiDefiniteFunctional bivarBoxFunctional :=
    isQuasiDefiniteFunctional_boxMomentFunctional 2
  have huv : IsQuasiDefiniteFunctional (bivarBoxFunctional + massFunctional pts ξ) := by
    refine isQuasiDefiniteFunctional_of_pos_quadForm _ fun m v hv hzero ↦ ?_
    let P : MvPolynomial (Fin 2) ℂ :=
      ∑ i : TruncIdx 2 m, star (v i) • monomialPolyVec 2 i.grade.1 i.idx
    have hP_ne : P ≠ 0 := by
      intro hP0
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      let emb : TruncIdx 2 m ↪ Σ k : ℕ, GradeIdx 2 k :=
        ⟨fun i ↦ ⟨i.grade.1, i.idx⟩, fun ⟨⟨g₁, h₁⟩, α₁⟩ ⟨⟨g₂, h₂⟩, α₂⟩ heq ↦ by
          cases Sigma.mk.inj_iff.mp heq with
          | intro hg ha =>
            have hg' : g₁ = g₂ := hg
            subst hg'; cases eq_of_heq ha; rfl⟩
      have hli := (linearIndependent_monomialPolyVec 2).comp emb emb.injective
      exact star_ne_zero.mpr hi₀ (Fintype.linearIndependent_iff.mp hli
        (fun i ↦ star (v i)) (by dsimp only [P] at hP0; exact hP0) i₀)
    have hsplit : star v ⬝ᵥ ((momentMat (bivarBoxFunctional + massFunctional pts ξ)).trunc m *ᵥ v) =
        star v ⬝ᵥ ((momentMat bivarBoxFunctional).trunc m *ᵥ v) +
          star v ⬝ᵥ ((momentMat (massFunctional pts ξ)).trunc m *ᵥ v) := by
      have hm : (momentMat (bivarBoxFunctional + massFunctional pts ξ)).trunc m =
          (momentMat bivarBoxFunctional).trunc m + (momentMat (massFunctional pts ξ)).trunc m := by
        rw [momentMat_add, GradedBlockMat.trunc_add]
      rw [hm, Matrix.add_mulVec, dotProduct_add]
    have hmass_eq : star v ⬝ᵥ ((momentMat (massFunctional pts ξ)).trunc m *ᵥ v) =
        ((‖eval (pts 0) P‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : star (eval (pts 0) P) =
          ∑ i : TruncIdx 2 m, v i * eval (pts 0) (monomialPolyVec 2 i.grade.1 i.idx) := by
        simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
          star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hreal : star (eval (pts 0) (monomialPolyVec 2 i.grade.1 i.idx)) =
            eval (pts 0) (monomialPolyVec 2 i.grade.1 i.idx) := by
          rw [monomialPolyVec_apply, MvPolynomial.eval_monomial, one_mul,
            Finsupp.prod_of_support_subset i.idx.val (Finset.subset_univ _) _
              (fun _ _ ↦ pow_zero _)]
          simp [pts]
        rw [hreal, mul_comm]
      have hsumP : eval (pts 0) P =
          ∑ i : TruncIdx 2 m, star (v i) * eval (pts 0) (monomialPolyVec 2 i.grade.1 i.idx) := by
        simp only [P, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def,
        mul_comm (star (eval (pts 0) P)), hconj, hsumP, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [GradedBlockMat.trunc_apply, momentMat_def, pairPolyVec_apply, massFunctional_apply,
        Fintype.sum_unique]
      simp only [ξ, one_mul, map_mul]
      dsimp only [star]
      ring
    rw [hsplit, bivarBoxFunctional_def, quadForm_boxMomentFunctional_eq v, hmass_eq,
      ← Complex.ofReal_add, Complex.ofReal_eq_zero] at hzero
    have hpos : 0 < ∫ x in boxSet 2, ‖eval (realToComplexVec x) P‖ ^ 2 :=
      normSq_eval_box_integral_pos P hP_ne
    linarith [sq_nonneg ‖eval (pts 0) P‖]
  exact ⟨pts, ξ, one_ne_zero, hu, huv, (isQuasiDefiniteFunctional_add_mass_iff hu pts ξ).mp huv⟩

/-- Non-degenerate `D = 2` witnesses for poised Geronimus index sets, poised unreduced CGU nodes,
poised Toda CGU nodes, Reinhardt convergence domains, and non-empty exterior polydisks inside
`adjBaker₁Domain ∩ baker₂Domain`. -/
theorem exists_nondegenerate_poised_and_bilinear_2d :
    (∀ k : ℕ, 1 ≤ k → ∃ M : BandIdx 2 (k - 1) (k - 1) → TruncIdx 2 k,
      Function.Injective M ∧ IsPoisedGeronimus bivarBoxFunctional bivarBoxFunctional 1 k M) ∧
    (∃ (Q₁ : MvPolynomial (Fin 2) ℂ) (pts : HalfBandIdx 2 0 1 → Fin 2 → ℂ),
      Q₁.totalDegree = 1 ∧ (∀ j, pts j ∈ zeroLocus Q₁) ∧
      IsPoisedCGUFull bivarBoxFunctional bivarBoxFunctional 1 0 pts ∧
      IsTodaPoisedFull (momentMat bivarBoxFunctional) (momentMat bivarBoxFunctional) 0 0 1 0 pts) ∧
    (∀ (k l : ℕ) (α : GradeIdx 2 k) (β : GradeIdx 2 l),
      IsReinhardtDomain 2 (baker₂Domain (momentMat bivarBoxFunctional) 0 0 k α) ∧
      IsReinhardtDomain 2 (adjBaker₁Domain (momentMat bivarBoxFunctional) 0 0 l β) ∧
      ∃ R₀ : ℝ, 0 < R₀ ∧
        { z : Fin 2 → ℂ | ∀ i : Fin 2, R₀ < ‖z i‖ } ⊆
          baker₂Domain (momentMat bivarBoxFunctional) 0 0 k α ∧
        { z : Fin 2 → ℂ | ∀ i : Fin 2, R₀ < ‖z i‖ } ⊆
          adjBaker₁Domain (momentMat bivarBoxFunctional) 0 0 l β) := by
  have hu : IsQuasiDefiniteFunctional bivarBoxFunctional :=
    isQuasiDefiniteFunctional_boxMomentFunctional 2
  have heb : IsExpBoundedMat (momentMat bivarBoxFunctional) :=
    isExpBoundedMat_momentMat_boxMomentFunctional 2
  have hqd0 : IsQuasiDefiniteMat (todaGram (momentMat bivarBoxFunctional) 0 0) := by
    rw [todaGram_zero]; exact hu
  refine ⟨fun k hk ↦ exists_isPoisedGeronimus bivarBoxFunctional hu 1 hk, ?_, fun k l α β ↦
    ⟨isReinhardtDomain_baker₂Domain _ 0 0 k α, isReinhardtDomain_adjBaker₁Domain _ 0 0 l β,
     exists_exteriorPolydisk_subset_bakerDomains heb isEntireTime_zero isEntireTime_zero hqd0 k l
       α β⟩⟩
  let Q₁ : MvPolynomial (Fin 2) ℂ := X 0 + C 2
  let pts : HalfBandIdx 2 0 1 → Fin 2 → ℂ := fun _ _ ↦ -2
  have hpts : ∀ j, pts j ∈ zeroLocus Q₁ := fun j ↦ by
    rw [mem_zeroLocus_iff]
    simp [Q₁, pts]
  have huniq : ∀ x y : HalfBandIdx 2 0 1, x = y := fun ⟨⟨⟨gx, hgx⟩, ix⟩, _⟩
      ⟨⟨⟨gy, hgy⟩, iy⟩, _⟩ ↦ by
    have hx0 : gx = 0 := Nat.lt_one_iff.mp hgx
    have hy0 : gy = 0 := Nat.lt_one_iff.mp hgy
    subst hx0 hy0
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Subsingleton.elim ix iy)))
  let b₀ : HalfBandIdx 2 0 (0 + 1) := ⟨⟨⟨0, zero_lt_one⟩, default⟩, Nat.zero_le 0⟩
  let _ : Unique (HalfBandIdx 2 0 1) := ⟨⟨b₀⟩, fun x ↦ huniq x b₀⟩
  have hdet₁ : IsPoisedCGUFull bivarBoxFunctional bivarBoxFunctional 1 0 pts := by
    rw [isPoisedCGUFull_iff, Matrix.det_unique]
    have hsub : cguFullSub bivarBoxFunctional bivarBoxFunctional 1 0 pts default default = 1 := by
      have hidx := congrArg₂
        (fun r c ↦ cguFullSub bivarBoxFunctional bivarBoxFunctional 1 0 pts r c)
        (huniq default b₀)
        (huniq default ((HalfBandIdx.splitAddEquiv 2 0 0 1 (Nat.zero_le 0)).symm (Sum.inr b₀)))
      rw [hidx]
      change cguBandSub (geronimusR bivarBoxFunctional bivarBoxFunctional)
        (mvoprEval bivarBoxFunctional) 0 1 0 (Nat.zero_le 0) (HalfBandIdx.equivTruncIdx 2 0) pts
        b₀ ((HalfBandIdx.splitAddEquiv 2 0 0 1 (Nat.zero_le 0)).symm (Sum.inr b₀)) = 1
      rw [cguBandSub_inr]
      exact mvoprEval_zero_grade bivarBoxFunctional (pts b₀) default
    rw [hsub]; exact one_ne_zero
  have hdet₂ : IsTodaPoisedFull (momentMat bivarBoxFunctional)
      (momentMat bivarBoxFunctional) 0 0 1 0 pts := by
    rw [isTodaPoisedFull_iff, Matrix.det_unique]
    have hsub : todaCGUFullSub (momentMat bivarBoxFunctional)
        (momentMat bivarBoxFunctional) 0 0 1 0 pts default default = 1 := by
      have hidx := congrArg₂
        (fun r c ↦ todaCGUFullSub (momentMat bivarBoxFunctional)
          (momentMat bivarBoxFunctional) 0 0 1 0 pts r c)
        (huniq default b₀)
        (huniq default ((HalfBandIdx.splitAddEquiv 2 0 0 1 (Nat.zero_le 0)).symm (Sum.inr b₀)))
      rw [hidx, todaCGUFullSub_def, cguBandSub_inr,
        baker₁_eq_exp_smul_todaEval₁ _ isEntireTime_zero, evalTimeSeries_zero,
        Complex.exp_zero, GradedBlockVec.smul_apply, one_smul, todaEval₁_def, todaPoly₁_def,
        evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ _ 0 0).1.isRowFinite,
        evalPolyVec_monomialPolyVec, GradedBlockMat.mulVec_apply_of_isLowerTriangular
          (isLowerUnitriangular_todaS₁ _ 0 0).1,
        Finset.sum_range_one, (isLowerUnitriangular_todaS₁ _ 0 0).2 0,
        Fintype.sum_unique, Matrix.one_apply_eq, smul_eq_mul, one_mul,
        monomialEvalVec_zero_grade]
    rw [hsub]; exact one_ne_zero
  exact ⟨Q₁, pts, totalDegree_X_add_two 0, hpts, hdet₁, hdet₂⟩

/-! ### Non-degenerate `D = 2` Toda wave exponential-boundedness and reduction witnesses -/

private noncomputable def singleTime2 (i : Fin 2) (c : ℂ) : TimeSeq 2 :=
  Function.update (0 : TimeSeq 2) (Finsupp.single i 1) c

private theorem single_fin2_ne_zero (i : Fin 2) : Finsupp.single i (1 : ℕ) ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f i) h
  simp at h1

private theorem singleTime2_at_zero (i : Fin 2) (c : ℂ) : singleTime2 i c 0 = 0 := by
  rw [singleTime2, Function.update_of_ne (Ne.symm (single_fin2_ne_zero i)), Pi.zero_apply]

private theorem isEntireTime_singleTime2 (i : Fin 2) (c : ℂ) :
    IsEntireTime (singleTime2 i c) :=
  isEntireTime_zero.update (Finsupp.single i 1) c

private theorem neg_singleTime2 (i : Fin 2) (c : ℂ) :
    -singleTime2 i c = singleTime2 i (-c) := by
  ext γ; by_cases h : γ = Finsupp.single i 1 <;> simp [singleTime2, h]

private theorem singleTime2_add (i : Fin 2) (a b : ℂ) :
    singleTime2 i a + singleTime2 i b = singleTime2 i (a + b) := by
  ext γ; by_cases h : γ = Finsupp.single i 1 <;> simp [singleTime2, h]

private theorem singleTime2_eq_finsupp (i : Fin 2) (c : ℂ) :
    singleTime2 i c = ⇑(Finsupp.single (Finsupp.single i 1) c) := by
  ext γ
  by_cases h : γ = Finsupp.single i 1
  · subst h; simp [singleTime2]
  · simp [singleTime2, h]

private theorem degree_fin2 (γ : Fin 2 →₀ ℕ) : γ.degree = γ 0 + γ 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private theorem waveCoeff_singleTime2 (i j : Fin 2) (hij : i ≠ j) (c : ℂ) (γ : Fin 2 →₀ ℕ) :
    waveCoeff (singleTime2 i c) γ =
      if γ j = 0 then ((γ i).factorial : ℂ)⁻¹ * c ^ (γ i) else 0 := by
  rw [waveCoeff_def, singleTime2_at_zero, Complex.exp_zero, one_mul]
  by_cases hj : γ j = 0
  · have hγeq : γ = (γ i) • Finsupp.single i 1 := by
      ext k
      have hk : k = i ∨ k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      rcases hk with rfl | rfl
      · simp
      · simp [hj, hij.symm]
    have hdeg : γ.degree = γ i := by
      rw [degree_fin2]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hj
      · simpa using hj
      · exact absurd rfl hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    rw [Finset.sum_eq_single (γ i)
      (fun n _ hne ↦ by
        rw [singleTime2, genCoeff_update_zero_single (single_fin2_ne_zero i) c n γ]
        have hne' : γ ≠ n • Finsupp.single i 1 := fun heq ↦ hne (by
          have hi := congrArg (fun f : Fin 2 →₀ ℕ ↦ f i) heq
          simpa using hi.symm)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne', mul_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      singleTime2, genCoeff_update_zero_single (single_fin2_ne_zero i) c (γ i) γ,
      ite_eq_left_iff.mpr fun h ↦ absurd hγeq h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [singleTime2, genCoeff_update_zero_single (single_fin2_ne_zero i) c n γ]
    have hne : γ ≠ n • Finsupp.single i 1 := fun heq ↦ hj (by
      have hj' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f j) heq
      simpa [hij.symm] using hj')
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, mul_zero]

private theorem vacuumWave_singleTime2_zero_apply (a : ℂ) (k l : ℕ)
    (α : GradeIdx 2 k) (β : GradeIdx 2 l) :
    vacuumWave (singleTime2 0 a) k l α β =
      if α.val 0 ≤ β.val 0 ∧ α.val 1 = β.val 1 then
        (((β.val 0 - α.val 0).factorial : ℂ)⁻¹ * a ^ (β.val 0 - α.val 0))
      else 0 := by
  rw [vacuumWave_apply, waveCoeff_singleTime2 0 1 (by decide) a]
  by_cases h : α.val 0 ≤ β.val 0 ∧ α.val 1 = β.val 1
  · have hle : α.val ≤ β.val := Finsupp.le_def.mpr (Fin.forall_fin_two.mpr ⟨h.1, h.2.le⟩)
    have h1 : (β.val - α.val) 1 = 0 := by rw [Finsupp.tsub_apply, h.2, Nat.sub_self]
    simp [h, hle, h1]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    by_cases hle : α.val ≤ β.val
    · have h01 := Fin.forall_fin_two.mp (Finsupp.le_def.mp hle)
      have hne1 : α.val 1 ≠ β.val 1 := fun h1 ↦ h ⟨h01.1, h1⟩
      have hsub : β.val 1 - α.val 1 ≠ 0 := by omega
      simp [hle, hsub]
    · simp [hle]

private theorem vacuumWave_singleTime2_one_apply (b : ℂ) (k l : ℕ)
    (α : GradeIdx 2 k) (β : GradeIdx 2 l) :
    vacuumWave (singleTime2 1 b) k l α β =
      if α.val 1 ≤ β.val 1 ∧ α.val 0 = β.val 0 then
        (((β.val 1 - α.val 1).factorial : ℂ)⁻¹ * b ^ (β.val 1 - α.val 1))
      else 0 := by
  rw [vacuumWave_apply, waveCoeff_singleTime2 1 0 (by decide) b]
  by_cases h : α.val 1 ≤ β.val 1 ∧ α.val 0 = β.val 0
  · have hle : α.val ≤ β.val := Finsupp.le_def.mpr (Fin.forall_fin_two.mpr ⟨h.2.le, h.1⟩)
    have h0 : (β.val - α.val) 0 = 0 := by rw [Finsupp.tsub_apply, h.2, Nat.sub_self]
    simp [h, hle, h0]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    by_cases hle : α.val ≤ β.val
    · have h01 := Fin.forall_fin_two.mp (Finsupp.le_def.mp hle)
      have hne0 : α.val 0 ≠ β.val 0 := fun h0 ↦ h ⟨h01.2, h0⟩
      have hsub : β.val 0 - α.val 0 ≠ 0 := by omega
      simp [hle, hsub]
    · simp [hle]

private noncomputable def mkGradeIdx2 (x y : ℕ) : GradeIdx 2 (x + y) :=
  ⟨Finsupp.single 0 x + Finsupp.single 1 y, by simp [Fin.sum_univ_two]⟩

private theorem mkGradeIdx2_val_zero (x y : ℕ) : (mkGradeIdx2 x y).val 0 = x := by
  change (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) 0 = x
  simp

private theorem mkGradeIdx2_val_one (x y : ℕ) : (mkGradeIdx2 x y).val 1 = y := by
  change (Finsupp.single (0 : Fin 2) x + Finsupp.single (1 : Fin 2) y) 1 = y
  simp

private theorem gradeIdx2_ext_coords {m : ℕ} {γ δ : GradeIdx 2 m}
    (h0 : γ.val 0 = δ.val 0) (h1 : γ.val 1 = δ.val 1) : γ = δ :=
  GradeIdx.ext (Finsupp.ext fun i ↦ by fin_cases i <;> assumption)

private theorem vacuumWave_singleTime2_comm (a b : ℂ) :
    (vacuumWave (singleTime2 0 a)).mul (vacuumWave (singleTime2 1 b)).transpose =
      (vacuumWave (singleTime2 1 b)).transpose.mul (vacuumWave (singleTime2 0 a)) := by
  refine GradedBlockMat.ext_entry fun k l α β ↦ ?_
  have hαdeg : α.val 0 + α.val 1 = k := by rw [← degree_fin2, α.degree_val]
  have hβdeg : β.val 0 + β.val 1 = l := by rw [← degree_fin2, β.degree_val]
  have hvan : ∀ m : ℕ, k + l + 1 ≤ m →
      vacuumWave (singleTime2 0 a) k m * (vacuumWave (singleTime2 1 b)).transpose m l = 0 := by
    intro m hm
    refine Matrix.ext fun α' β' ↦ ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hα' : α'.val 0 + α'.val 1 = k := by rw [← degree_fin2, α'.degree_val]
    have hβ' : β'.val 0 + β'.val 1 = l := by rw [← degree_fin2, β'.degree_val]
    have hγ : γ.val 0 + γ.val 1 = m := by rw [← degree_fin2, γ.degree_val]
    rw [vacuumWave_singleTime2_zero_apply, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
      vacuumWave_singleTime2_one_apply]
    split_ifs with h1 h2
    · omega
    all_goals simp
  have hL : ((vacuumWave (singleTime2 0 a)).mul (vacuumWave (singleTime2 1 b)).transpose) k l α β =
      if α.val 0 ≤ β.val 0 ∧ β.val 1 ≤ α.val 1 then
        (((β.val 0 - α.val 0).factorial : ℂ)⁻¹ * a ^ (β.val 0 - α.val 0)) *
          (((α.val 1 - β.val 1).factorial : ℂ)⁻¹ * b ^ (α.val 1 - β.val 1))
      else 0 := by
    rw [GradedBlockMat.mul_apply_eq_sum_range_of_vanish _ _ hvan, Matrix.sum_apply]
    by_cases h : α.val 0 ≤ β.val 0 ∧ β.val 1 ≤ α.val 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      let m₀ : ℕ := β.val 0 + α.val 1
      let γ₀ : GradeIdx 2 m₀ := mkGradeIdx2 (β.val 0) (α.val 1)
      rw [Finset.sum_eq_single m₀
        (fun m _ hm ↦ by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun γ _ ↦ ?_
          have hγ : γ.val 0 + γ.val 1 = m := by rw [← degree_fin2, γ.degree_val]
          rw [vacuumWave_singleTime2_zero_apply, GradedBlockMat.transpose_apply,
            Matrix.transpose_apply, vacuumWave_singleTime2_one_apply]
          split_ifs with h1 h2
          · exact absurd (by omega : m = m₀) hm
          all_goals simp)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), Matrix.mul_apply,
        Finset.sum_eq_single γ₀
          (fun γ _ hγne ↦ by
            rw [vacuumWave_singleTime2_zero_apply, GradedBlockMat.transpose_apply,
              Matrix.transpose_apply, vacuumWave_singleTime2_one_apply]
            split_ifs with h1 h2
            · exact absurd (gradeIdx2_ext_coords (by rw [mkGradeIdx2_val_zero]; exact h2.2.symm)
                (by rw [mkGradeIdx2_val_one]; exact h1.2.symm)) hγne
            all_goals simp)
          (fun hnot ↦ absurd (Finset.mem_univ γ₀) hnot)]
      rw [vacuumWave_singleTime2_zero_apply, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
        vacuumWave_singleTime2_one_apply, mkGradeIdx2_val_zero, mkGradeIdx2_val_one]
      simp [h]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [vacuumWave_singleTime2_zero_apply, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
        vacuumWave_singleTime2_one_apply]
      split_ifs with h1 h2
      · exact absurd ⟨by omega, by omega⟩ h
      all_goals simp
  have hR : ((vacuumWave (singleTime2 1 b)).transpose.mul (vacuumWave (singleTime2 0 a))) k l α β =
      if α.val 0 ≤ β.val 0 ∧ β.val 1 ≤ α.val 1 then
        (((β.val 0 - α.val 0).factorial : ℂ)⁻¹ * a ^ (β.val 0 - α.val 0)) *
          (((α.val 1 - β.val 1).factorial : ℂ)⁻¹ * b ^ (α.val 1 - β.val 1))
      else 0 := by
    have hlt := GradedBlockMat.isLowerTriangular_transpose_iff.mpr
      (isUpperTriangular_vacuumWave (singleTime2 1 b))
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hlt, Matrix.sum_apply]
    by_cases h : α.val 0 ≤ β.val 0 ∧ β.val 1 ≤ α.val 1
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      let m₁ : ℕ := α.val 0 + β.val 1
      let δ₀ : GradeIdx 2 m₁ := mkGradeIdx2 (α.val 0) (β.val 1)
      rw [Finset.sum_eq_single m₁
        (fun m _ hm ↦ by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun δ _ ↦ ?_
          have hδ : δ.val 0 + δ.val 1 = m := by rw [← degree_fin2, δ.degree_val]
          rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply,
            vacuumWave_singleTime2_one_apply, vacuumWave_singleTime2_zero_apply]
          split_ifs with h1 h2
          · exact absurd (by omega : m = m₁) hm
          all_goals simp)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot), Matrix.mul_apply,
        Finset.sum_eq_single δ₀
          (fun δ _ hδne ↦ by
            rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply,
              vacuumWave_singleTime2_one_apply, vacuumWave_singleTime2_zero_apply]
            split_ifs with h1 h2
            · exact absurd (gradeIdx2_ext_coords (by rw [mkGradeIdx2_val_zero]; exact h1.2)
                (by rw [mkGradeIdx2_val_one]; exact h2.2)) hδne
            all_goals simp)
          (fun hnot ↦ absurd (Finset.mem_univ δ₀) hnot)]
      rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, vacuumWave_singleTime2_one_apply,
        vacuumWave_singleTime2_zero_apply, mkGradeIdx2_val_zero, mkGradeIdx2_val_one]
      simp [h, mul_comm]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun δ _ ↦ ?_
      rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, vacuumWave_singleTime2_one_apply,
        vacuumWave_singleTime2_zero_apply]
      split_ifs with h1 h2
      · exact absurd ⟨by omega, by omega⟩ h
      all_goals simp
  exact hL.trans hR.symm

private theorem isLowerUnitriangular_transpose_vacuumWave {D : ℕ} {t : TimeSeq D} (h0 : t 0 = 0) :
    (vacuumWave t).transpose.IsLowerUnitriangular :=
  ⟨GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_vacuumWave t), fun k ↦ by
    rw [GradedBlockMat.transpose_apply, vacuumWave_diag, h0, Complex.exp_zero, one_smul,
      Matrix.transpose_one]⟩

private theorem unitriInv_transpose_vacuumWave {D : ℕ} {t : TimeSeq D} (h0 : t 0 = 0) :
    (vacuumWave t).transpose.unitriInv = (vacuumWave (-t)).transpose := by
  have hL := isLowerUnitriangular_transpose_vacuumWave h0
  have hLn := isLowerUnitriangular_transpose_vacuumWave (t := -t) (by simp [h0])
  have hprod : (vacuumWave (-t)).transpose.mul (vacuumWave t).transpose = 1 := by
    rw [← GradedBlockMat.transpose_mul, vacuumWave_mul_neg, GradedBlockMat.transpose_one]
  calc
    (vacuumWave t).transpose.unitriInv
        = ((vacuumWave (-t)).transpose.mul (vacuumWave t).transpose).mul
            (vacuumWave t).transpose.unitriInv := by
          rw [hprod, GradedBlockMat.one_mul]
    _ = (vacuumWave (-t)).transpose.mul
          ((vacuumWave t).transpose.mul (vacuumWave t).transpose.unitriInv) :=
          GradedBlockMat.mul_assoc (Or.inl ⟨hLn.1.isRowFinite, hL.1.isRowFinite⟩)
    _ = (vacuumWave (-t)).transpose := by
          rw [GradedBlockMat.mul_unitriInv hL, GradedBlockMat.mul_one]

private theorem isGaussBorel_todaGram_one_singleTime2 (a b : ℂ) :
    IsGaussBorelFactorization
      (todaGram (1 : GradedBlockMat 2 ℂ) (singleTime2 0 a) (singleTime2 1 b))
      (vacuumWave (singleTime2 1 b)).transpose
      (1 : GradedBlockMat 2 ℂ)
      (vacuumWave (singleTime2 0 (-a))).transpose where
  lowerUnitri₁ := isLowerUnitriangular_transpose_vacuumWave (singleTime2_at_zero 1 b)
  lowerUnitri₂ := isLowerUnitriangular_transpose_vacuumWave (singleTime2_at_zero 0 (-a))
  blockDiag := GradedBlockMat.isBlockDiag_one
  regularH k := by rw [GradedBlockMat.one_apply_diag, Matrix.det_one]; exact isUnit_one
  eq_factor := by
    rw [unitriInv_transpose_vacuumWave (singleTime2_at_zero 1 b),
      unitriInv_transpose_vacuumWave (singleTime2_at_zero 0 (-a)),
      neg_singleTime2, neg_singleTime2, neg_neg, GradedBlockMat.transpose_transpose,
      GradedBlockMat.one_mul, todaGram_def, GradedBlockMat.mul_one, neg_singleTime2]
    exact vacuumWave_singleTime2_comm a (-b)

private theorem isExpBoundedMat_vacuumWave_local {D : ℕ} {t : TimeSeq D} (ht : IsEntireTime t) :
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

private theorem blockDiagInv_one_local {D : ℕ} :
    (1 : GradedBlockMat D ℂ).blockDiagInv = 1 :=
  GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [GradedBlockMat.blockDiagInv_apply_of_ne _ hkl, GradedBlockMat.one_apply_of_ne hkl]

/-- Non-degenerate `D = 2` intended-domain witness combining:
1. Nonzero disjoint degree-1 entire flows `t₁, t₂` on `G = 1` with non-identity Gauss–Borel
   factors `todaS₁ G t₁ t₂ ≠ 1`, `tildeS₂ G t₁ t₂ ≠ 1`, simultaneous exponential boundedness of
   `todaS₁`, `todaS₁.unitriInv`, `tildeS₂`, and `tildeS₂Inv`, and quasidefiniteness on a
   neighborhood of `0` along `t₁`-perturbations.
2. Exponentially bounded quasidefinite `(X 0, X 0)`-invariant bivariate box moment matrix
   `momentMat bivarBoxFunctional` for Toda polynomial reductions. -/
theorem exists_nondegenerate_toda_wave_expBounded_and_reduction_2d :
    (∃ (G : GradedBlockMat 2 ℂ) (t₁ t₂ : TimeSeq 2),
      t₁ ≠ 0 ∧ t₂ ≠ 0 ∧
      IsExpBoundedMat G ∧ IsEntireTime t₁ ∧ IsEntireTime t₂ ∧
      IsQuasiDefiniteMat (todaGram G t₁ t₂) ∧
      todaS₁ G t₁ t₂ ≠ 1 ∧ tildeS₂ G t₁ t₂ ≠ 1 ∧
      IsExpBoundedMat (todaS₁ G t₁ t₂) ∧
      IsExpBoundedMat (todaS₁ G t₁ t₂).unitriInv ∧
      IsExpBoundedMat (tildeS₂ G t₁ t₂) ∧
      IsExpBoundedMat (tildeS₂Inv G t₁ t₂) ∧
      (∀ᶠ s : ℂ in 𝓝 0,
        IsQuasiDefiniteMat (todaGram G (t₁ + ⇑(Finsupp.single (Finsupp.single 0 1) s)) t₂))) ∧
    (IsExpBoundedMat (momentMat bivarBoxFunctional) ∧
      IsQuasiDefiniteMat (todaGram (momentMat bivarBoxFunctional) 0 0) ∧
      IsPolyInvariant (MvPolynomial.X 0) (MvPolynomial.X 0) (momentMat bivarBoxFunctional)) := by
  have hf := isGaussBorel_todaGram_one_singleTime2 1 1
  have hqd := hf.isQuasiDefiniteMat
  have huniq := (isGaussBorelFactorization_of_isQuasiDefiniteMat hqd).unique hf
  have hS₁ : todaS₁ (1 : GradedBlockMat 2 ℂ) (singleTime2 0 1) (singleTime2 1 1) =
      (vacuumWave (singleTime2 1 1)).transpose := huniq.1
  have hH : todaH (1 : GradedBlockMat 2 ℂ) (singleTime2 0 1) (singleTime2 1 1) = 1 := huniq.2.1
  have hS₂ : todaS₂ (1 : GradedBlockMat 2 ℂ) (singleTime2 0 1) (singleTime2 1 1) =
      (vacuumWave (singleTime2 0 (-1))).transpose := huniq.2.2
  have hS₁i : (todaS₁ (1 : GradedBlockMat 2 ℂ) (singleTime2 0 1) (singleTime2 1 1)).unitriInv =
      (vacuumWave (-(singleTime2 1 1))).transpose := by
    rw [hS₁, unitriInv_transpose_vacuumWave (singleTime2_at_zero 1 1)]
  have htilde : tildeS₂ (1 : GradedBlockMat 2 ℂ) (singleTime2 0 1) (singleTime2 1 1) =
      vacuumWave (singleTime2 0 1) := by
    rw [tildeS₂_def, hH, hS₂, unitriInv_transpose_vacuumWave (singleTime2_at_zero 0 (-1)),
      neg_singleTime2, neg_neg, GradedBlockMat.transpose_transpose, GradedBlockMat.one_mul]
  have htildei : tildeS₂Inv (1 : GradedBlockMat 2 ℂ) (singleTime2 0 1) (singleTime2 1 1) =
      vacuumWave (singleTime2 0 (-1)) := by
    rw [tildeS₂Inv_def, hH, hS₂, GradedBlockMat.transpose_transpose, blockDiagInv_one_local,
      GradedBlockMat.mul_one]
  refine ⟨⟨1, singleTime2 0 1, singleTime2 1 1, ?_, ?_, exists_nondegenerate_toda_flow_2d.2.1,
      isEntireTime_singleTime2 0 1, isEntireTime_singleTime2 1 1, hqd, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩,
    ⟨isExpBoundedMat_momentMat_boxMomentFunctional 2,
      by rw [todaGram_zero]; exact isQuasiDefiniteFunctional_boxMomentFunctional 2,
      isPolyInvariant_momentMat_X bivarBoxFunctional 0⟩⟩
  · intro h0
    have h1 := congrFun h0 (Finsupp.single 0 1)
    simp [singleTime2] at h1
  · intro h0
    have h1 := congrFun h0 (Finsupp.single 1 1)
    simp [singleTime2] at h1
  · intro heq
    rw [hS₁] at heq
    have hentry := congrArg (fun M : GradedBlockMat 2 ℂ ↦
      M 1 0 (mkGradeIdx2 0 1) (mkGradeIdx2 0 0)) heq
    rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, vacuumWave_singleTime2_one_apply,
      mkGradeIdx2_val_zero, mkGradeIdx2_val_one, mkGradeIdx2_val_zero, mkGradeIdx2_val_one,
      GradedBlockMat.one_apply_of_ne (by decide)] at hentry
    simp at hentry
  · intro heq
    rw [htilde] at heq
    have hentry := congrArg (fun M : GradedBlockMat 2 ℂ ↦
      M 0 1 (mkGradeIdx2 0 0) (mkGradeIdx2 1 0)) heq
    rw [vacuumWave_singleTime2_zero_apply, mkGradeIdx2_val_zero, mkGradeIdx2_val_one,
      mkGradeIdx2_val_zero, mkGradeIdx2_val_one,
      GradedBlockMat.one_apply_of_ne (by decide)] at hentry
    simp at hentry
  · rw [hS₁]
    exact (isExpBoundedMat_vacuumWave_local (isEntireTime_singleTime2 1 1)).transpose
  · rw [hS₁i]
    exact (isExpBoundedMat_vacuumWave_local (isEntireTime_singleTime2 1 1).neg).transpose
  · rw [htilde]
    exact isExpBoundedMat_vacuumWave_local (isEntireTime_singleTime2 0 1)
  · rw [htildei]
    exact isExpBoundedMat_vacuumWave_local (isEntireTime_singleTime2 0 (-1))
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    rw [← singleTime2_eq_finsupp 0 s, singleTime2_add]
    exact (isGaussBorel_todaGram_one_singleTime2 (1 + s) 1).isQuasiDefiniteMat

end Papers.arxiv_1511_09129
