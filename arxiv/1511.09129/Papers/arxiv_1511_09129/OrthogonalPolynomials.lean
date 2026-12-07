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

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_1511_09129.GaussBorel

/-!
# Multivariate Orthogonal Polynomials in Real Space (MVOPR) and Moment Matrices

This module formalizes graded monomial vectors, moment functionals, formal power-series duality,
semi-infinite moment matrices, Cholesky factorization, and monic multivariate orthogonal
polynomials from Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for
multivariate orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1511.09129».monomialPolyVec`, `Papers.«arxiv-1511.09129».monomialEvalVec`,
  `Papers.«arxiv-1511.09129».monomialStarVec`: graded monomial vector `χ`, evaluated monomial
  vector `χ(x)`, and dual Laurent vector `χ*(z)`.
* `Papers.«arxiv-1511.09129».MomentFunctional`, `Papers.«arxiv-1511.09129».polyMulFunctional`,
  `Papers.«arxiv-1511.09129».momentPowerSeriesEquiv`: algebraic dual `(ℂ[x])'` of complex
  multivariate polynomials, polynomial multiplication action `⟨Q u, P⟩ = ⟨u, Q P⟩`, and linear
  isomorphism `(ℂ[x])' ≃ₗ[ℂ] ℂ⟦x⟧`.
* `Papers.«arxiv-1511.09129».pairPolyVec`, `Papers.«arxiv-1511.09129».momentMat`,
  `Papers.«arxiv-1511.09129».momentMat_transpose`: moment pairing on graded polynomial vectors and
  symmetry `Gᵀ = G` of the semi-infinite moment matrix.
* `Papers.«arxiv-1511.09129».IsQuasiDefiniteFunctional`, `Papers.«arxiv-1511.09129».choleskyS`,
  `Papers.«arxiv-1511.09129».choleskyH`, `Papers.«arxiv-1511.09129».mvoprPoly`,
  `Papers.«arxiv-1511.09129».mvoprEval`: Cholesky factors `G = S⁻¹ H (S⁻¹)ᵀ`, monic MVOPR
  `P(x) = S χ(x)`, monicity, total degree, and block/entrywise orthogonality relations.

## Source correspondence

* `main.tex`, Subsection 1.3 (`\label{MV}`, lines 370–543):
  Definitions 1.1 (`\label{moment}`) and 1.2 (`\label{eq:polynomials}`), and Propositions 1.1,
  1.2 (`\label{qd1}`), and 1.3 (`\label{orth}`, `\label{H}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

open scoped Matrix

/-! ### Monomial vectors and evaluation maps -/

/-- Semi-infinite graded column vector `χ` of monic multivariate monomials `x^α`. -/
noncomputable def monomialPolyVec (D : ℕ) : GradedBlockVec D (MvPolynomial (Fin D) ℂ) :=
  fun _ α ↦ MvPolynomial.monomial α.val 1

@[simp, grind =] theorem monomialPolyVec_apply (D k : ℕ) (α : GradeIdx D k) :
    monomialPolyVec D k α = MvPolynomial.monomial α.val 1 := rfl

/-- Evaluated semi-infinite graded monomial vector `χ(x)` at `x ∈ ℂ^D`. -/
noncomputable def monomialEvalVec {D : ℕ} (x : Fin D → ℂ) : GradedBlockVec D ℂ :=
  fun k α ↦ MvPolynomial.eval x (monomialPolyVec D k α)

@[simp, grind =] theorem monomialEvalVec_apply {D : ℕ} (x : Fin D → ℂ) (k : ℕ)
    (α : GradeIdx D k) :
    monomialEvalVec x k α = MvPolynomial.eval x (MvPolynomial.monomial α.val 1) := rfl

/-- Dual Laurent graded monomial vector `χ*(z) := (∏_a z_a⁻¹) χ(z_1⁻¹, …, z_D⁻¹)`. -/
noncomputable def monomialStarVec {D : ℕ} (z : Fin D → ℂ) : GradedBlockVec D ℂ :=
  fun k α ↦ (∏ a : Fin D, (z a)⁻¹) * monomialEvalVec (fun a ↦ (z a)⁻¹) k α

@[simp, grind =] theorem monomialStarVec_apply {D : ℕ} (z : Fin D → ℂ) (k : ℕ)
    (α : GradeIdx D k) :
    monomialStarVec z k α = (∏ a : Fin D, (z a)⁻¹) *
      MvPolynomial.eval (fun a ↦ (z a)⁻¹) (MvPolynomial.monomial α.val 1) :=
  rfl

/-- Componentwise polynomial evaluation on a semi-infinite graded polynomial vector. -/
noncomputable def evalPolyVec {D : ℕ} (x : Fin D → ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) : GradedBlockVec D ℂ :=
  fun k α ↦ MvPolynomial.eval x (V k α)

@[simp, grind =] theorem evalPolyVec_apply {D : ℕ} (x : Fin D → ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (k : ℕ) (α : GradeIdx D k) :
    evalPolyVec x V k α = MvPolynomial.eval x (V k α) := rfl

@[simp] theorem evalPolyVec_monomialPolyVec {D : ℕ} (x : Fin D → ℂ) :
    evalPolyVec x (monomialPolyVec D) = monomialEvalVec x := rfl

/-- Componentwise evaluation commutes with row-finite scalar block matrix action. -/
theorem evalPolyVec_mulVec_of_isRowFinite {D : ℕ} {A : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (x : Fin D → ℂ) (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    evalPolyVec x (A.mulVec V) = A.mulVec (evalPolyVec x V) :=
  GradedBlockVec.ext fun k α ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [evalPolyVec_apply, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A V hN,
      GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A (evalPolyVec x V) hN, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, evalPolyVec_apply, smul_eq_mul]

theorem monomialPolyVec_zero_grade (D : ℕ) (α : GradeIdx D 0) :
    monomialPolyVec D 0 α = 1 := by
  have hα : α = GradeIdx.zero D := Subsingleton.elim α (GradeIdx.zero D)
  subst hα
  simp [monomialPolyVec]

theorem monomialEvalVec_zero_grade {D : ℕ} (x : Fin D → ℂ) (α : GradeIdx D 0) :
    monomialEvalVec x 0 α = 1 := by
  change evalPolyVec x (monomialPolyVec D) 0 α = 1
  rw [evalPolyVec_apply, monomialPolyVec_zero_grade, map_one]

theorem monomialPolyVec_shift {D k : ℕ} (a : Fin D) (α : GradeIdx D k) :
    monomialPolyVec D (k + 1) (GradeIdx.shift a α) =
      MvPolynomial.X a * monomialPolyVec D k α := by
  rw [monomialPolyVec_apply, GradeIdx.val_shift, MvPolynomial.X, monomialPolyVec_apply,
    MvPolynomial.monomial_mul_monomial, add_comm, one_mul]

theorem monomialEvalVec_shift {D k : ℕ} (x : Fin D → ℂ) (a : Fin D) (α : GradeIdx D k) :
    monomialEvalVec x (k + 1) (GradeIdx.shift a α) = x a * monomialEvalVec x k α := by
  change MvPolynomial.eval x (monomialPolyVec D (k + 1) (GradeIdx.shift a α)) = _
  rw [monomialPolyVec_shift, map_mul, MvPolynomial.eval_X]; rfl

theorem totalDegree_monomialPolyVec (D k : ℕ) (α : GradeIdx D k) :
    (monomialPolyVec D k α).totalDegree = k := by
  rw [monomialPolyVec_apply, MvPolynomial.totalDegree_monomial _ one_ne_zero]
  exact α.degree_val

/-- Explicit product expansion `χ(x)_{[k],α} = ∏ a, x_a^{α_a}`. -/
theorem monomialEvalVec_eq_prod {D : ℕ} (x : Fin D → ℂ) (k : ℕ) (α : GradeIdx D k) :
    monomialEvalVec x k α = ∏ a : Fin D, x a ^ α.val a := by
  rw [monomialEvalVec_apply, MvPolynomial.eval_monomial, one_mul, Finsupp.prod_of_support_subset
    α.val (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

/-- On `(ℂˣ)^D`, `χ(z)_{[k],α} * χ*(z)_{[k],α} = ∏_a z_a⁻¹`. -/
theorem monomialEvalVec_mul_monomialStarVec {D : ℕ} {z : Fin D → ℂ} (hz : ∀ a, z a ≠ 0)
    (k : ℕ) (α : GradeIdx D k) :
    monomialEvalVec z k α * monomialStarVec z k α = ∏ a : Fin D, (z a)⁻¹ := by
  rw [monomialStarVec_apply, ← mul_assoc, mul_comm (monomialEvalVec z k α)]
  change (∏ a, (z a)⁻¹) * monomialEvalVec z k α * monomialEvalVec (fun a ↦ (z a)⁻¹) k α = _
  rw [mul_assoc, monomialEvalVec_eq_prod, monomialEvalVec_eq_prod, ← Finset.prod_mul_distrib]
  have h1 : (∏ a : Fin D, z a ^ α.val a * (z a)⁻¹ ^ α.val a) = 1 :=
    Finset.prod_eq_one fun a _ ↦ by rw [← mul_pow, mul_inv_cancel₀ (hz a), one_pow]
  rw [h1, mul_one]

/-! ### Moment functionals, polynomial action, and formal series duality -/

/-- Algebraic dual `(ℂ[x_1, …, x_D])'` of complex multivariate polynomials. -/
abbrev MomentFunctional (D : ℕ) : Type := MvPolynomial (Fin D) ℂ →ₗ[ℂ] ℂ

/-- Multiplication of a moment functional `u` by a polynomial `Q`: `⟨Q u, P⟩ := ⟨u, Q P⟩`. -/
noncomputable def polyMulFunctional {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (u : MomentFunctional D) : MomentFunctional D where
  toFun P := u (Q * P)
  map_add' P₁ P₂ := by rw [mul_add, map_add]
  map_smul' c P := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

@[simp, grind =] theorem polyMulFunctional_apply {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (u : MomentFunctional D) (P : MvPolynomial (Fin D) ℂ) :
    polyMulFunctional Q u P = u (Q * P) := rfl

@[simp] theorem polyMulFunctional_one {D : ℕ} (u : MomentFunctional D) :
    polyMulFunctional 1 u = u := LinearMap.ext fun P ↦ by simp

@[simp] theorem polyMulFunctional_zero {D : ℕ} (u : MomentFunctional D) :
    polyMulFunctional 0 u = 0 := LinearMap.ext fun P ↦ by simp

theorem polyMulFunctional_add {D : ℕ} (Q₁ Q₂ : MvPolynomial (Fin D) ℂ) (u : MomentFunctional D) :
    polyMulFunctional (Q₁ + Q₂) u = polyMulFunctional Q₁ u + polyMulFunctional Q₂ u :=
  LinearMap.ext fun P ↦ by simp [add_mul]

theorem polyMulFunctional_smul {D : ℕ} (c : ℂ) (Q : MvPolynomial (Fin D) ℂ)
    (u : MomentFunctional D) :
    polyMulFunctional (c • Q) u = c • polyMulFunctional Q u :=
  LinearMap.ext fun P ↦ by simp

theorem polyMulFunctional_mul {D : ℕ} (Q₁ Q₂ : MvPolynomial (Fin D) ℂ) (u : MomentFunctional D) :
    polyMulFunctional (Q₁ * Q₂) u = polyMulFunctional Q₁ (polyMulFunctional Q₂ u) :=
  LinearMap.ext fun P ↦ by
    rw [polyMulFunctional_apply, polyMulFunctional_apply, polyMulFunctional_apply, mul_assoc,
      mul_left_comm]

/-- Orthogonality predicate `⟨u, P Q⟩ = 0` with respect to a moment functional `u`. -/
def AreOrthogonal {D : ℕ} (u : MomentFunctional D) (P Q : MvPolynomial (Fin D) ℂ) : Prop :=
  u (P * Q) = 0

/-- Formal moment generating series `∑_α ⟨u, x^α⟩ x^α ∈ ℂ⟦x⟧` of a moment functional `u`. -/
noncomputable def momentSeries {D : ℕ} (u : MomentFunctional D) : MvPowerSeries (Fin D) ℂ :=
  fun α ↦ u (MvPolynomial.monomial α 1)

@[simp, grind =] theorem coeff_momentSeries {D : ℕ} (u : MomentFunctional D) (α : Fin D →₀ ℕ) :
    MvPowerSeries.coeff α (momentSeries u) = u (MvPolynomial.monomial α 1) := rfl

/-- Linear isomorphism `(ℂ[x])' ≃ₗ[ℂ] ℂ⟦x⟧` identifying each moment functional `u` with its
formal moment generating series `∑_α ⟨u, x^α⟩ x^α`. -/
noncomputable def momentPowerSeriesEquiv (D : ℕ) :
    MomentFunctional D ≃ₗ[ℂ] MvPowerSeries (Fin D) ℂ where
  toFun := momentSeries
  map_add' u₁ u₂ := MvPowerSeries.ext fun α ↦ by
    rw [map_add, coeff_momentSeries, coeff_momentSeries, coeff_momentSeries, LinearMap.add_apply]
  map_smul' c u := MvPowerSeries.ext fun α ↦ by
    rw [RingHom.id_apply, map_smul, coeff_momentSeries, coeff_momentSeries, LinearMap.smul_apply]
  invFun φ :=
    { toFun := fun P ↦ ∑ α ∈ P.support, P.coeff α * MvPowerSeries.coeff α φ
      map_add' := fun P₁ P₂ ↦ by
        classical
        have h1 : ∑ α ∈ (P₁ + P₂).support, (P₁ + P₂).coeff α * MvPowerSeries.coeff α φ =
            ∑ α ∈ P₁.support ∪ P₂.support, (P₁ + P₂).coeff α * MvPowerSeries.coeff α φ :=
          Finset.sum_subset MvPolynomial.support_add fun α _ hnot ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
        have hP₁ : ∑ α ∈ P₁.support, P₁.coeff α * MvPowerSeries.coeff α φ =
            ∑ α ∈ P₁.support ∪ P₂.support, P₁.coeff α * MvPowerSeries.coeff α φ :=
          Finset.sum_subset Finset.subset_union_left fun α _ hnot ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
        have hP₂ : ∑ α ∈ P₂.support, P₂.coeff α * MvPowerSeries.coeff α φ =
            ∑ α ∈ P₁.support ∪ P₂.support, P₂.coeff α * MvPowerSeries.coeff α φ :=
          Finset.sum_subset Finset.subset_union_right fun α _ hnot ↦ by
            rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
        rw [h1, hP₁, hP₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hadd : (P₁ + P₂).coeff α = P₁.coeff α + P₂.coeff α :=
          DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P₁ P₂) α
        rw [hadd, add_mul]
      map_smul' := fun c P ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine (Finset.sum_subset MvPolynomial.support_smul fun α _ hnot ↦ by
          rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]).trans ?_
        exact Finset.sum_congr rfl fun α _ ↦ by
          rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc] }
  left_inv u := LinearMap.ext fun P ↦ by
    dsimp only [coeff_momentSeries]
    conv_rhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hsmul : MvPolynomial.monomial α (P.coeff α) = P.coeff α • MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul]
  right_inv φ := MvPowerSeries.ext fun α ↦ by
    classical
    dsimp only
    rw [coeff_momentSeries]
    change (∑ β ∈ (MvPolynomial.monomial α (1 : ℂ)).support,
      (MvPolynomial.monomial α (1 : ℂ)).coeff β * MvPowerSeries.coeff β φ) =
      MvPowerSeries.coeff α φ
    rw [Finset.sum_subset MvPolynomial.support_monomial_subset fun β _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]]
    simp [MvPolynomial.coeff_monomial]

theorem momentPowerSeriesEquiv_coeff {D : ℕ} (u : MomentFunctional D) (α : Fin D →₀ ℕ) :
    MvPowerSeries.coeff α (momentPowerSeriesEquiv D u) = u (MvPolynomial.monomial α 1) := rfl

/-! ### Moment pairing on graded polynomial vectors and moment matrix -/

/-- Graded block matrix `⟨u, V Wᵀ⟩` formed by pairing two graded polynomial column vectors `V, W`
under a moment functional `u`. -/
noncomputable def pairPolyVec {D : ℕ} (u : MomentFunctional D)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) : GradedBlockMat D ℂ :=
  fun k l ↦ Matrix.of fun α β ↦ u (V k α * W l β)

@[simp, grind =] theorem pairPolyVec_apply {D : ℕ} (u : MomentFunctional D)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (k l : ℕ) (α : GradeIdx D k)
    (β : GradeIdx D l) :
    pairPolyVec u V W k l α β = u (V k α * W l β) := rfl

theorem pairPolyVec_transpose {D : ℕ} (u : MomentFunctional D)
    (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    (pairPolyVec u V W).transpose = pairPolyVec u W V :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply, pairPolyVec_apply,
      pairPolyVec_apply, mul_comm]

theorem pairPolyVec_mulVec_left {D : ℕ} (u : MomentFunctional D) {A : GradedBlockMat D ℂ}
    (hA : A.IsRowFinite) (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    pairPolyVec u (A.mulVec V) W = A.mul (pairPolyVec u V W) :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    obtain ⟨N, hN⟩ := hA k
    rw [pairPolyVec_apply, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish A V hN,
      GradedBlockMat.mul_apply_eq_sum_of_row_vanish A (pairPolyVec u V W) hN,
      Finset.sum_mul, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, pairPolyVec_apply]

theorem pairPolyVec_mulVec_right {D : ℕ} (u : MomentFunctional D) {B : GradedBlockMat D ℂ}
    (hB : B.IsRowFinite) (V W : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    pairPolyVec u V (B.mulVec W) = (pairPolyVec u V W).mul B.transpose := by
  rw [← GradedBlockMat.transpose_transpose (pairPolyVec u V (B.mulVec W)),
    pairPolyVec_transpose, pairPolyVec_mulVec_left u hB W V, GradedBlockMat.transpose_mul,
    pairPolyVec_transpose]

/-- Semi-infinite moment matrix `G := ⟨u, χ(x) χ(x)ᵀ⟩` associated with `u ∈ (ℂ[x])'`. -/
noncomputable def momentMat {D : ℕ} (u : MomentFunctional D) : GradedBlockMat D ℂ :=
  pairPolyVec u (monomialPolyVec D) (monomialPolyVec D)

theorem momentMat_def {D : ℕ} (u : MomentFunctional D) :
    momentMat u = pairPolyVec u (monomialPolyVec D) (monomialPolyVec D) := rfl

@[simp, grind =] theorem momentMat_apply {D : ℕ} (u : MomentFunctional D) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    momentMat u k l α β = u (MvPolynomial.monomial (α.val + β.val) 1) := by
  simp [momentMat]

/-- The semi-infinite moment matrix is symmetric: `Gᵀ = G`. -/
@[simp] theorem momentMat_transpose {D : ℕ} (u : MomentFunctional D) :
    (momentMat u).transpose = momentMat u :=
  pairPolyVec_transpose u (monomialPolyVec D) (monomialPolyVec D)

theorem momentMat_add {D : ℕ} (u₁ u₂ : MomentFunctional D) :
    momentMat (u₁ + u₂) = momentMat u₁ + momentMat u₂ :=
  GradedBlockMat.ext_entry fun _ _ _ _ ↦ by simp

theorem momentMat_smul {D : ℕ} (c : ℂ) (u : MomentFunctional D) :
    momentMat (c • u) = c • momentMat u :=
  GradedBlockMat.ext_entry fun _ _ _ _ ↦ by simp

/-! ### Quasidefinite moment functionals, Cholesky factorization, and monic MVOPR -/

/-- Quasidefiniteness of a moment functional `u`: all truncated moment matrices `G^{[k]}` have
nonzero determinant. -/
def IsQuasiDefiniteFunctional {D : ℕ} (u : MomentFunctional D) : Prop :=
  IsQuasiDefiniteMat (momentMat u)

theorem isQuasiDefiniteFunctional_iff {D : ℕ} (u : MomentFunctional D) :
    IsQuasiDefiniteFunctional u ↔ IsQuasiDefiniteMat (momentMat u) := Iff.rfl

/-- Lower unitriangular Cholesky factor `S` of `momentMat u`. -/
noncomputable def choleskyS {D : ℕ} (u : MomentFunctional D) : GradedBlockMat D ℂ :=
  gaussBorelS₁ (momentMat u)

theorem choleskyS_def {D : ℕ} (u : MomentFunctional D) :
    choleskyS u = gaussBorelS₁ (momentMat u) := rfl

/-- Block-diagonal quasi-tau factor `H` of `momentMat u`. -/
noncomputable def choleskyH {D : ℕ} (u : MomentFunctional D) : GradedBlockMat D ℂ :=
  gaussBorelH (momentMat u)

theorem choleskyH_def {D : ℕ} (u : MomentFunctional D) :
    choleskyH u = gaussBorelH (momentMat u) := rfl

theorem isLowerUnitriangular_choleskyS {D : ℕ} (u : MomentFunctional D) :
    (choleskyS u).IsLowerUnitriangular := isLowerUnitriangular_gaussBorelS₁ (momentMat u)

theorem isBlockDiag_choleskyH {D : ℕ} (u : MomentFunctional D) :
    (choleskyH u).IsBlockDiag := isBlockDiag_gaussBorelH (momentMat u)

/-- Cholesky factorization `G = S⁻¹ H (S⁻¹)ᵀ` and quasideterminant formulas for `H_{[k]}` and
`(S⁻¹)_{[k],[l]}` associated with a quasidefinite moment functional `u`. -/
theorem IsQuasiDefiniteFunctional.cholesky {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) :
    IsGaussBorelFactorization (momentMat u) (choleskyS u) (choleskyH u) (choleskyS u) ∧
      (∀ k : ℕ, (choleskyH u k k)ᵀ = choleskyH u k k) ∧
      (∀ k : ℕ, choleskyH u k k =
        quasiDetLast ((momentMat u).trunc k) ((momentMat u).colBlock k k)
          ((momentMat u).rowBlock k k) (momentMat u k k)) ∧
      (∀ k l : ℕ, l ≤ k → (choleskyS u).unitriInv k l =
        quasiDetLast ((momentMat u).trunc l) ((momentMat u).colBlock l l)
          ((momentMat u).rowBlock k l) (momentMat u k l) *
          (quasiDetLast ((momentMat u).trunc l) ((momentMat u).colBlock l l)
            ((momentMat u).rowBlock l l) (momentMat u l l))⁻¹) :=
  cholesky_of_transpose_eq_of_quasiDetLast (momentMat_transpose u)
    ((isQuasiDefiniteMat_iff_forall_isUnit_quasiDetLast (momentMat u)).mp hu)

theorem IsQuasiDefiniteFunctional.isGaussBorel {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) :
    IsGaussBorelFactorization (momentMat u) (choleskyS u) (choleskyH u) (choleskyS u) :=
  hu.cholesky.1

theorem IsQuasiDefiniteFunctional.isUnit_choleskyH {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (k : ℕ) : IsUnit (choleskyH u k k).det :=
  hu.isGaussBorel.regularH k

theorem IsQuasiDefiniteFunctional.transpose_choleskyH {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) : (choleskyH u).transpose = choleskyH u := by
  refine GradedBlockMat.ext fun k l ↦ ?_
  by_cases hkl : k = l
  · subst hkl; exact hu.cholesky.2.1 k
  · rw [GradedBlockMat.transpose_apply, (isBlockDiag_choleskyH u) l k (Ne.symm hkl),
      (isBlockDiag_choleskyH u) k l hkl, Matrix.transpose_zero]

/-- Monic multivariate orthogonal polynomial vector `P := S χ` associated with `u`. -/
noncomputable def mvoprPoly {D : ℕ} (u : MomentFunctional D) :
    GradedBlockVec D (MvPolynomial (Fin D) ℂ) :=
  (choleskyS u).mulVec (monomialPolyVec D)

theorem mvoprPoly_def {D : ℕ} (u : MomentFunctional D) :
    mvoprPoly u = (choleskyS u).mulVec (monomialPolyVec D) := rfl

/-- Evaluated monic MVOPR vector `P(x) = S χ(x)` at `x ∈ ℂ^D`. -/
noncomputable def mvoprEval {D : ℕ} (u : MomentFunctional D) (x : Fin D → ℂ) :
    GradedBlockVec D ℂ :=
  evalPolyVec x (mvoprPoly u)

theorem mvoprEval_def {D : ℕ} (u : MomentFunctional D) (x : Fin D → ℂ) :
    mvoprEval u x = evalPolyVec x (mvoprPoly u) := rfl

theorem mvoprEval_apply {D : ℕ} (u : MomentFunctional D) (x : Fin D → ℂ)
    (k : ℕ) (α : GradeIdx D k) :
    mvoprEval u x k α = MvPolynomial.eval x (mvoprPoly u k α) := rfl

theorem mvoprEval_eq_mulVec {D : ℕ} (u : MomentFunctional D) (x : Fin D → ℂ) :
    mvoprEval u x = (choleskyS u).mulVec (monomialEvalVec x) :=
  evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_choleskyS u).1.isRowFinite x
    (monomialPolyVec D)

@[simp] theorem evalPolyVec_mvoprPoly {D : ℕ} (u : MomentFunctional D) (x : Fin D → ℂ) :
    evalPolyVec x (mvoprPoly u) = mvoprEval u x := rfl

/-- Explicit block-entry sum `P_{α^{(k)}}(x) = ∑_{l=0}^k ∑_{β ∈ [l]} S_{α,β} x^β`. -/
theorem mvoprPoly_eq_sum {D : ℕ} (u : MomentFunctional D) (k : ℕ) (α : GradeIdx D k) :
    mvoprPoly u k α = ∑ l ∈ Finset.range (k + 1), ∑ β : GradeIdx D l,
      (choleskyS u) k l α β • monomialPolyVec D l β :=
  GradedBlockMat.mulVec_apply_of_isLowerTriangular (isLowerUnitriangular_choleskyS u).1
    (monomialPolyVec D) k α

@[simp] theorem mvoprPoly_zero_grade {D : ℕ} (u : MomentFunctional D) (α : GradeIdx D 0) :
    mvoprPoly u 0 α = 1 := by
  have hα : α = default := Subsingleton.elim α default
  subst hα
  rw [mvoprPoly_eq_sum, Finset.sum_range_one, (isLowerUnitriangular_choleskyS u).2 0,
    Fintype.sum_unique, Matrix.one_apply_eq, one_smul, monomialPolyVec_zero_grade]

@[simp] theorem mvoprEval_zero_grade {D : ℕ} (u : MomentFunctional D) (x : Fin D → ℂ)
    (α : GradeIdx D 0) : mvoprEval u x 0 α = 1 := by
  rw [mvoprEval, evalPolyVec_apply, mvoprPoly_zero_grade, map_one]

/-- Monicity decomposition `P_α(x) = x^α + Q_α(x)` where every monomial in `Q_α` has total degree
strictly less than `k`. -/
theorem mvoprPoly_eq_monomial_add_lower {D : ℕ} (u : MomentFunctional D) (k : ℕ)
    (α : GradeIdx D k) :
    ∃ Q : MvPolynomial (Fin D) ℂ, (∀ γ ∈ Q.support, γ.degree < k) ∧
      mvoprPoly u k α = monomialPolyVec D k α + Q := by
  refine ⟨∑ l ∈ Finset.range k, ∑ β : GradeIdx D l,
    (choleskyS u) k l α β • monomialPolyVec D l β, fun γ hγ ↦ ?_, ?_⟩
  · classical
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ) with ⟨l, hl, hγl⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hγl) with ⟨β, _, hγβ⟩
    have hsub := MvPolynomial.support_smul hγβ
    have heq : γ = β.val := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsub)
    rw [heq, β.degree_val]
    exact Finset.mem_range.mp hl
  · rw [mvoprPoly_eq_sum, Finset.sum_range_succ, (isLowerUnitriangular_choleskyS u).2 k, add_comm]
    congr 1
    simp [Matrix.one_apply]

/-- Total degree of each monic MVOPR `P_{α^{(k)}}` equals `k`. -/
theorem totalDegree_mvoprPoly {D : ℕ} (u : MomentFunctional D) (k : ℕ) (α : GradeIdx D k) :
    (mvoprPoly u k α).totalDegree = k := by
  obtain ⟨Q, hQ, heq⟩ := mvoprPoly_eq_monomial_add_lower u k α
  have hcoeff : (mvoprPoly u k α).coeff α.val = 1 := by
    have hadd : (monomialPolyVec D k α + Q).coeff α.val =
        (monomialPolyVec D k α).coeff α.val + Q.coeff α.val :=
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) α.val
    rw [heq, hadd, monomialPolyVec_apply, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    have hQ0 : Q.coeff α.val = 0 := by
      by_contra hne
      have hlt := hQ α.val (MvPolynomial.mem_support_iff.mpr hne)
      rw [α.degree_val] at hlt
      exact Nat.lt_irrefl k hlt
    rw [hQ0, add_zero]
  refine le_antisymm ?_ ?_
  · rw [heq]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [totalDegree_monomialPolyVec]
    · rw [MvPolynomial.totalDegree]
      exact Finset.sup_le fun γ hγ ↦ le_of_lt (hQ γ hγ)
  · have hmem : α.val ∈ (mvoprPoly u k α).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := Finset.le_sup (f := fun s : Fin D →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
    rw [show (α.val.sum fun _ e ↦ e) = k from α.degree_val] at hle
    exact hle

/-- Inverse expansion `χ = S⁻¹ P` expressing monomials in terms of the monic MVOPR. -/
theorem monomialPolyVec_eq_unitriInv_mulVec_mvoprPoly {D : ℕ} (u : MomentFunctional D) :
    monomialPolyVec D = (choleskyS u).unitriInv.mulVec (mvoprPoly u) := by
  have hS := isLowerUnitriangular_choleskyS u
  rw [mvoprPoly, ← GradedBlockMat.mulVec_mulVec
    (GradedBlockMat.isLowerUnitriangular_unitriInv _).1.isRowFinite hS.1.isRowFinite,
    GradedBlockMat.unitriInv_mul hS, GradedBlockMat.one_mulVec]

/-- Block orthogonality relations `⟨u, P_{[k]} P_{[l]}ᵀ⟩ = δ_{k,l} H_{[k]}`. -/
theorem pairPolyVec_mvoprPoly_mvoprPoly {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) :
    pairPolyVec u (mvoprPoly u) (mvoprPoly u) = choleskyH u := by
  have hS := isLowerUnitriangular_choleskyS u
  rw [mvoprPoly, pairPolyVec_mulVec_right u hS.1.isRowFinite,
    pairPolyVec_mulVec_left u hS.1.isRowFinite, ← momentMat_def, hu.isGaussBorel.cleared_eq]

/-- Block monomial orthogonality `⟨u, P_{[k]} χ_{[l]}ᵀ⟩ = (H (S⁻¹)ᵀ)_{[k],[l]}`, vanishing for
`l < k` and equal to `H_{[k]}` for `l = k`. -/
theorem pairPolyVec_mvoprPoly_monomialPolyVec {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) :
    pairPolyVec u (mvoprPoly u) (monomialPolyVec D) =
      (choleskyH u).mul (choleskyS u).unitriInv.transpose := by
  rw [mvoprPoly, pairPolyVec_mulVec_left u (isLowerUnitriangular_choleskyS u).1.isRowFinite,
    ← momentMat_def, hu.isGaussBorel.left_mul_eq]

theorem pairPolyVec_mvoprPoly_monomial_of_lt {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) {k l : ℕ} (hlk : l < k) :
    pairPolyVec u (mvoprPoly u) (monomialPolyVec D) k l = 0 := by
  rw [pairPolyVec_mvoprPoly_monomialPolyVec hu,
    GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_choleskyH u),
    GradedBlockMat.transpose_apply,
    (GradedBlockMat.isLowerUnitriangular_unitriInv (choleskyS u)).1 l k hlk,
    Matrix.transpose_zero, Matrix.mul_zero]

theorem pairPolyVec_mvoprPoly_monomial_diag {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (k : ℕ) :
    pairPolyVec u (mvoprPoly u) (monomialPolyVec D) k k = choleskyH u k k := by
  rw [pairPolyVec_mvoprPoly_monomialPolyVec hu,
    GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_choleskyH u),
    GradedBlockMat.transpose_apply, GradedBlockMat.unitriInv_diag, Matrix.transpose_one,
    Matrix.mul_one]

/-- Entrywise orthogonality `⟨u, P_{α^{(k)}} P_{β^{(l)}}⟩ = 0` and
`⟨u, P_{α^{(k)}} x^{β^{(l)}}⟩ = 0` for `l < k`. -/
theorem apply_mvoprPoly_of_lt {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) {k l : ℕ} (hlk : l < k)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    u (mvoprPoly u k α * mvoprPoly u l β) = 0 ∧
      u (mvoprPoly u k α * monomialPolyVec D l β) = 0 := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun M : GradedBlockMat D ℂ ↦ M k l α β)
      (pairPolyVec_mvoprPoly_mvoprPoly hu)
    simpa [(isBlockDiag_choleskyH u) k l (Nat.ne_of_gt hlk)] using h
  · have h := congrArg (fun M : Matrix (GradeIdx D k) (GradeIdx D l) ℂ ↦ M α β)
      (pairPolyVec_mvoprPoly_monomial_of_lt hu hlk)
    simpa using h

/-- Entrywise quasi-tau normalization `⟨u, P_α P_β⟩ = ⟨u, P_α x^β⟩ = H_{α,β}` on grade `k`. -/
theorem apply_mvoprPoly_diag {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (k : ℕ) (α β : GradeIdx D k) :
    u (mvoprPoly u k α * mvoprPoly u k β) = choleskyH u k k α β ∧
      u (mvoprPoly u k α * monomialPolyVec D k β) = choleskyH u k k α β := by
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun M : GradedBlockMat D ℂ ↦ M k k α β)
      (pairPolyVec_mvoprPoly_mvoprPoly hu)
    simpa using h
  · have h := congrArg (fun M : Matrix (GradeIdx D k) (GradeIdx D k) ℂ ↦ M α β)
      (pairPolyVec_mvoprPoly_monomial_diag hu k)
    simpa using h

end Papers.arxiv_1511_09129
