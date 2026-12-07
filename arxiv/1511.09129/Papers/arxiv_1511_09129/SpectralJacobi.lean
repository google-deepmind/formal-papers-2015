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

public import Papers.arxiv_1511_09129.OrthogonalPolynomials

/-!
# Spectral Shift Matrices, Jacobi Matrices, and the Multivariate Christoffel–Darboux Formula

This module formalizes spectral shift matrices `Λ_a`, polynomial matrix functional calculus `Q(Λ)`
and `Q(J) = S Q(Λ) S⁻¹`, Jacobi block tridiagonal and symmetry relations, and the multivariate
Christoffel–Darboux kernel, projection operator, and directional Christoffel–Darboux formula from
Gerardo Ariznabarreta and Manuel Mañas, *Linear spectral transformations for multivariate
orthogonal polynomials and multispectral Toda hierarchies* (`arXiv:1511.09129v5`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-1511.09129».spectralPow`, `Papers.«arxiv-1511.09129».spectralMat`,
  `Papers.«arxiv-1511.09129».evalSpectral`: multi-index spectral powers `Λ^γ`, coordinate spectral
  shift matrices `Λ_a`, polynomial matrix evaluation `Q(Λ)`, commutativity `Λ_a Λ_b = Λ_b Λ_a`,
  eigenvalue property `Λ_a χ(x) = x_a χ(x)`, and moment symmetry `Λ_a G = G Λ_aᵀ`.
* `Papers.«arxiv-1511.09129».jacobiMat`, `Papers.«arxiv-1511.09129».evalJacobi`,
  `Papers.«arxiv-1511.09129».isBanded_jacobiMat_and_symm`,
  `Papers.«arxiv-1511.09129».jacobiMat_mulVec_mvoprEval`: Jacobi matrices `J_a = S Λ_a S⁻¹`,
  polynomial calculus `Q(J)`, block tridiagonality, quasi-tau symmetry `J_a H = H J_aᵀ`, and
  three-term recurrence `J_a P(x) = x_a P(x)`.
* `Papers.«arxiv-1511.09129».cdKernel`, `Papers.«arxiv-1511.09129».cdProjOp`,
  `Papers.«arxiv-1511.09129».cdProjOp_sum_mvoprPoly`,
  `Papers.«arxiv-1511.09129».christoffel_darboux`: multivariate Christoffel–Darboux kernel
  `K_n(x, y)`, reproducing projection operator `S_n`, and directional Christoffel–Darboux formula.

## Source correspondence

* `main.tex`, Subsection 1.3 (`\label{MV}`, lines 544–630):
  Definitions 1.3 (`\label{def: shift_jacobi}`) and 1.4 (`\label{definition:CD}`), and
  Propositions 1.4 (`\label{pro:Lambda}`) and 1.5 (`\label{eq:projection}`).

## Formalization Notes

* In Proposition 1.5(2) (`main.tex`, line 626), the right-hand side writes Hermitian conjugate
  transposes `(P_{[n+1]}(x))^\dagger` and `(P_{[n]}(x))^\dagger`, whereas `K_n(x, y)` (Definition
  1.4, line 601) and the moment pairing (Definition 1.1) are complex-bilinear (`^\top` without
  complex conjugation). `christoffel_darboux` states and proves the exact identity with the
  non-conjugated transpose `^\top`; see `Papers/arxiv-1511.09129/README.md` and
  `Papers/arxiv-1511.09129/Counterexamples.lean` (`counterexample_christoffel_darboux_dagger`).
-/

@[expose] public section

namespace Papers.arxiv_1511_09129

open scoped Matrix

private theorem gradedBlockMat_sum_apply {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → GradedBlockMat D ℂ) (k l : ℕ) :
    (∑ i ∈ s, f i) k l = ∑ i ∈ s, f i k l := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, GradedBlockMat.add_apply, ih]

/-! ### Spectral matrices `Λ_a` and polynomial calculus `Q(Λ)` -/

/-- Multi-index shift power `Λ^γ` of the spectral matrices: `(Λ^γ)_{α,β} = δ_{α + γ, β}`. -/
noncomputable def spectralPow (D : ℕ) (γ : Fin D →₀ ℕ) : GradedBlockMat D ℂ :=
  fun _ _ ↦ Matrix.of fun α β ↦ if α.val + γ = β.val then 1 else 0

@[simp, grind =] theorem spectralPow_apply (D : ℕ) (γ : Fin D →₀ ℕ) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    spectralPow D γ k l α β = if α.val + γ = β.val then 1 else 0 := rfl

theorem spectralPow_eq_zero_of_ne {D : ℕ} {γ : Fin D →₀ ℕ} {k l : ℕ}
    (hne : l ≠ k + γ.degree) : spectralPow D γ k l = 0 :=
  Matrix.ext fun α β ↦ by
    rw [spectralPow_apply, Matrix.zero_apply, ite_eq_right]
    intro heq
    have hdeg := congrArg Finsupp.degree heq
    rw [map_add, α.degree_val, β.degree_val] at hdeg
    exact hne hdeg.symm

theorem isBanded_spectralPow (D : ℕ) (γ : Fin D →₀ ℕ) :
    (spectralPow D γ).IsBanded γ.degree 0 :=
  ⟨fun _ _ hkl ↦ spectralPow_eq_zero_of_ne (by omega),
   fun _ _ hlk ↦ spectralPow_eq_zero_of_ne (by omega)⟩

@[simp] theorem spectralPow_zero (D : ℕ) : spectralPow D 0 = 1 :=
  GradedBlockMat.ext fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl
      ext α β
      simp [spectralPow_apply, GradeIdx.ext_iff, Matrix.one_apply]
    · rw [spectralPow_eq_zero_of_ne (by simp [Ne.symm hkl]),
        GradedBlockMat.one_apply_of_ne hkl]

/-- Multiplication law `Λ^{γ₁} Λ^{γ₂} = Λ^{γ₁ + γ₂}`. -/
theorem spectralPow_mul (D : ℕ) (γ₁ γ₂ : Fin D →₀ ℕ) :
    (spectralPow D γ₁).mul (spectralPow D γ₂) = spectralPow D (γ₁ + γ₂) :=
  GradedBlockMat.ext_entry fun k l α β ↦ by
    have hvan : ∀ m : ℕ, k + γ₁.degree + 1 ≤ m → spectralPow D γ₁ k m = 0 :=
      fun m hm ↦ spectralPow_eq_zero_of_ne (by omega)
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hvan, Matrix.sum_apply,
      Finset.sum_eq_single (k + γ₁.degree)
        (fun m _ hm ↦ by rw [spectralPow_eq_zero_of_ne hm, Matrix.zero_mul, Matrix.zero_apply])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
      Matrix.mul_apply]
    let δ : GradeIdx D (k + γ₁.degree) :=
      ⟨α.val + γ₁, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
    rw [Fintype.sum_eq_single δ fun η hη ↦ by
      have hne : α.val + γ₁ ≠ η.val := fun h ↦ hη (GradeIdx.ext h.symm)
      simp [spectralPow_apply, hne]]
    change (if α.val + γ₁ = α.val + γ₁ then (1 : ℂ) else 0) *
      (if α.val + γ₁ + γ₂ = β.val then 1 else 0) = if α.val + (γ₁ + γ₂) = β.val then 1 else 0
    rw [ite_eq_left rfl, one_mul, add_assoc]

/-- Spectral shift matrix `Λ_a` (`a ∈ Fin D`) with `(Λ_a)_{α^{(k)}, β^{(k+1)}} = δ_{α + e_a, β}`. -/
noncomputable def spectralMat (D : ℕ) (a : Fin D) : GradedBlockMat D ℂ :=
  spectralPow D (Finsupp.single a 1)

theorem spectralMat_def (D : ℕ) (a : Fin D) :
    spectralMat D a = spectralPow D (Finsupp.single a 1) := rfl

@[simp, grind =] theorem spectralMat_apply (D : ℕ) (a : Fin D) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    spectralMat D a k l α β = if α.val + Finsupp.single a 1 = β.val then 1 else 0 := rfl

theorem spectralMat_eq_zero_of_ne {D : ℕ} (a : Fin D) {k l : ℕ} (hne : l ≠ k + 1) :
    spectralMat D a k l = 0 :=
  spectralPow_eq_zero_of_ne (by simpa using hne)

theorem isBanded_spectralMat (D : ℕ) (a : Fin D) : (spectralMat D a).IsBanded 1 0 := by
  simpa [spectralMat] using isBanded_spectralPow D (Finsupp.single a 1)

/-- The spectral matrices pairwise commute: `Λ_a Λ_b = Λ_b Λ_a`. -/
theorem spectralMat_comm (D : ℕ) (a b : Fin D) :
    (spectralMat D a).mul (spectralMat D b) = (spectralMat D b).mul (spectralMat D a) := by
  rw [spectralMat, spectralMat, spectralPow_mul, spectralPow_mul, add_comm]

/-- Spectral evaluation `Q(Λ) = ∑_{γ ∈ supp Q} Q_γ Λ^γ` of a multivariate polynomial `Q`. -/
noncomputable def evalSpectral {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) : GradedBlockMat D ℂ :=
  ∑ γ ∈ Q.support, Q.coeff γ • spectralPow D γ

theorem evalSpectral_def {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) :
    evalSpectral Q = ∑ γ ∈ Q.support, Q.coeff γ • spectralPow D γ := rfl

theorem evalSpectral_apply {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    evalSpectral Q k l α β =
      ∑ γ ∈ Q.support, if α.val + γ = β.val then Q.coeff γ else 0 := by
  rw [evalSpectral, gradedBlockMat_sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [GradedBlockMat.smul_apply, Matrix.smul_apply, spectralPow_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

@[simp] theorem evalSpectral_monomial {D : ℕ} (γ : Fin D →₀ ℕ) (c : ℂ) :
    evalSpectral (MvPolynomial.monomial γ c) = c • spectralPow D γ := by
  classical
  rw [evalSpectral]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Finset.sum_subset MvPolynomial.support_monomial_subset fun δ _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]]
    simp [MvPolynomial.coeff_monomial]

@[simp] theorem evalSpectral_zero (D : ℕ) : evalSpectral (0 : MvPolynomial (Fin D) ℂ) = 0 := by
  simp [evalSpectral]

@[simp] theorem evalSpectral_C {D : ℕ} (c : ℂ) :
    evalSpectral (MvPolynomial.C c : MvPolynomial (Fin D) ℂ) = c • 1 := by
  rw [MvPolynomial.C_apply, evalSpectral_monomial, spectralPow_zero]

@[simp] theorem evalSpectral_one (D : ℕ) : evalSpectral (1 : MvPolynomial (Fin D) ℂ) = 1 := by
  rw [← MvPolynomial.C_1, evalSpectral_C, one_smul]

@[simp] theorem evalSpectral_X {D : ℕ} (a : Fin D) :
    evalSpectral (MvPolynomial.X a : MvPolynomial (Fin D) ℂ) = spectralMat D a := by
  rw [MvPolynomial.X, evalSpectral_monomial, one_smul, spectralMat]

theorem evalSpectral_add {D : ℕ} (P Q : MvPolynomial (Fin D) ℂ) :
    evalSpectral (P + Q) = evalSpectral P + evalSpectral Q := by
  classical
  have hPQ : evalSpectral (P + Q) =
      ∑ γ ∈ P.support ∪ Q.support, (P + Q).coeff γ • spectralPow D γ :=
    Finset.sum_subset MvPolynomial.support_add fun γ _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]
  have hP : evalSpectral P = ∑ γ ∈ P.support ∪ Q.support, P.coeff γ • spectralPow D γ :=
    Finset.sum_subset Finset.subset_union_left fun γ _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]
  have hQ : evalSpectral Q = ∑ γ ∈ P.support ∪ Q.support, Q.coeff γ • spectralPow D γ :=
    Finset.sum_subset Finset.subset_union_right fun γ _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]
  rw [hPQ, hP, hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hadd : (P + Q).coeff γ = P.coeff γ + Q.coeff γ :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) γ
  rw [hadd, add_smul]

theorem evalSpectral_smul {D : ℕ} (c : ℂ) (Q : MvPolynomial (Fin D) ℂ) :
    evalSpectral (c • Q) = c • evalSpectral Q := by
  rw [evalSpectral, evalSpectral, Finset.smul_sum]
  refine (Finset.sum_subset MvPolynomial.support_smul fun γ _ hnot ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]).trans ?_
  exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_smul]

/-- Upper `(m, 0)`-bandedness of `Q(Λ)` whenever `Q.totalDegree ≤ m`. -/
theorem isBanded_evalSpectral {D : ℕ} {Q : MvPolynomial (Fin D) ℂ} {m : ℕ}
    (hQ : Q.totalDegree ≤ m) : (evalSpectral Q).IsBanded m 0 := by
  refine ⟨fun k l hkl ↦ ?_, fun k l hlk ↦ ?_⟩
  · rw [evalSpectral, gradedBlockMat_sum_apply]
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hdeg : γ.degree ≤ m :=
      le_trans (Finset.le_sup (f := fun s : Fin D →₀ ℕ ↦ s.sum fun _ e ↦ e) hγ) hQ
    rw [GradedBlockMat.smul_apply, (isBanded_spectralPow D γ).1 k l (by omega), smul_zero]
  · rw [evalSpectral, gradedBlockMat_sum_apply]
    exact Finset.sum_eq_zero fun γ _ ↦ by
      rw [GradedBlockMat.smul_apply, (isBanded_spectralPow D γ).2 k l hlk, smul_zero]

theorem isUpperTriangular_evalSpectral {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).IsUpperTriangular :=
  fun k l hlk ↦ (isBanded_evalSpectral (le_refl Q.totalDegree)).2 k l hlk

theorem isRowFinite_evalSpectral {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).IsRowFinite :=
  (isBanded_evalSpectral (le_refl Q.totalDegree)).isRowFinite

theorem isColFinite_evalSpectral {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).IsColFinite :=
  (isBanded_evalSpectral (le_refl Q.totalDegree)).isColFinite

/-- Multiplicativity `evalSpectral (P * Q) = (evalSpectral P).mul (evalSpectral Q)`. -/
theorem evalSpectral_mul {D : ℕ} (P Q : MvPolynomial (Fin D) ℂ) :
    evalSpectral (P * Q) = (evalSpectral P).mul (evalSpectral Q) := by
  induction P using MvPolynomial.induction_on' with
  | monomial γ₁ c₁ =>
    induction Q using MvPolynomial.induction_on' with
    | monomial γ₂ c₂ =>
      rw [MvPolynomial.monomial_mul_monomial, evalSpectral_monomial, evalSpectral_monomial,
        evalSpectral_monomial, GradedBlockMat.smul_mul, GradedBlockMat.mul_smul, spectralPow_mul,
        smul_smul]
    | add Q₁ Q₂ ih₁ ih₂ =>
      rw [mul_add, evalSpectral_add, evalSpectral_add, ih₁, ih₂,
        GradedBlockMat.mul_add_of_isRowFinite (isRowFinite_evalSpectral _)]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, evalSpectral_add, evalSpectral_add, ih₁, ih₂,
      GradedBlockMat.add_mul_of_isColFinite _ _ (isColFinite_evalSpectral _)]

theorem evalSpectral_comm {D : ℕ} (P Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral P).mul (evalSpectral Q) = (evalSpectral Q).mul (evalSpectral P) := by
  rw [← evalSpectral_mul, ← evalSpectral_mul, mul_comm]

/-- Componentwise polynomial multiplication `Q • V` on a graded polynomial column vector. -/
noncomputable def polyVecMul {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    GradedBlockVec D (MvPolynomial (Fin D) ℂ) :=
  fun k α ↦ Q * V k α

@[simp, grind =] theorem polyVecMul_apply {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) (k : ℕ) (α : GradeIdx D k) :
    polyVecMul Q V k α = Q * V k α := rfl

@[simp] theorem evalPolyVec_polyVecMul {D : ℕ} (x : Fin D → ℂ) (Q : MvPolynomial (Fin D) ℂ)
    (V : GradedBlockVec D (MvPolynomial (Fin D) ℂ)) :
    evalPolyVec x (polyVecMul Q V) = MvPolynomial.eval x Q • evalPolyVec x V :=
  GradedBlockVec.ext fun k α ↦ by
    rw [evalPolyVec_apply, polyVecMul_apply, map_mul, GradedBlockVec.smul_apply, evalPolyVec_apply,
      smul_eq_mul]

/-- Action of `Λ^γ` on the monomial vector: `Λ^γ χ = x^γ χ`. -/
theorem spectralPow_mulVec_monomialPolyVec (D : ℕ) (γ : Fin D →₀ ℕ) :
    (spectralPow D γ).mulVec (monomialPolyVec D) =
      polyVecMul (MvPolynomial.monomial γ 1) (monomialPolyVec D) :=
  GradedBlockVec.ext fun k α ↦ by
    have hvan : ∀ m : ℕ, k + γ.degree + 1 ≤ m → spectralPow D γ k m = 0 :=
      fun m hm ↦ spectralPow_eq_zero_of_ne (by omega)
    rw [polyVecMul_apply, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish _ _ hvan,
      Finset.sum_eq_single (k + γ.degree)
        (fun m _ hm ↦ by rw [spectralPow_eq_zero_of_ne hm]; simp)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot)]
    let δ : GradeIdx D (k + γ.degree) :=
      ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
    rw [Fintype.sum_eq_single δ fun η hη ↦ by
      have hne : α.val + γ ≠ η.val := fun h ↦ hη (GradeIdx.ext h.symm)
      simp [spectralPow_apply, hne]]
    change (if α.val + γ = α.val + γ then (1 : ℂ) else 0) •
        MvPolynomial.monomial (α.val + γ) 1 =
      MvPolynomial.monomial γ 1 * MvPolynomial.monomial α.val 1
    rw [ite_eq_left rfl, one_smul, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

/-- Polynomial spectral eigenvalue property `Q(Λ) χ = Q(x) χ`. -/
theorem evalSpectral_mulVec_monomialPolyVec {D : ℕ} (Q : MvPolynomial (Fin D) ℂ) :
    (evalSpectral Q).mulVec (monomialPolyVec D) = polyVecMul Q (monomialPolyVec D) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial γ c =>
    refine GradedBlockVec.ext fun k α ↦ ?_
    have hsmul : MvPolynomial.monomial γ c = c • MvPolynomial.monomial γ 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [evalSpectral_monomial]
    have hmul : (c • spectralPow D γ).mulVec (monomialPolyVec D) k α =
        c • ((spectralPow D γ).mulVec (monomialPolyVec D) k α) := by
      have hvan : ∀ m : ℕ, k + γ.degree + 1 ≤ m → spectralPow D γ k m = 0 :=
        fun m hm ↦ spectralPow_eq_zero_of_ne (by omega)
      have hvan' : ∀ m : ℕ, k + γ.degree + 1 ≤ m → (c • spectralPow D γ) k m = 0 :=
        fun m hm ↦ by simp [hvan m hm]
      rw [GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish _ _ hvan',
        GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish _ _ hvan, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [GradedBlockMat.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_smul]
    rw [hmul, spectralPow_mulVec_monomialPolyVec, polyVecMul_apply, polyVecMul_apply, hsmul,
      smul_mul_assoc]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [evalSpectral_add, GradedBlockMat.add_mulVec_of_isRowFinite (isRowFinite_evalSpectral _)
      (isRowFinite_evalSpectral _), ih₁, ih₂]
    exact GradedBlockVec.ext fun k α ↦ by
      rw [GradedBlockVec.add_apply, polyVecMul_apply, polyVecMul_apply, polyVecMul_apply, add_mul]

/-- Spectral eigenvalue property `Q(Λ) χ(x) = Q(x) χ(x)` at any point `x ∈ ℂ^D`. -/
theorem evalSpectral_mulVec_monomialEvalVec {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (x : Fin D → ℂ) :
    (evalSpectral Q).mulVec (monomialEvalVec x) = MvPolynomial.eval x Q • monomialEvalVec x := by
  rw [← evalPolyVec_monomialPolyVec,
    ← evalPolyVec_mulVec_of_isRowFinite (isRowFinite_evalSpectral Q),
    evalSpectral_mulVec_monomialPolyVec, evalPolyVec_polyVecMul, evalPolyVec_monomialPolyVec]

/-- Coordinate spectral eigenvalue property `Λ_a χ(x) = x_a χ(x)`. -/
theorem spectralMat_mulVec_monomialEvalVec {D : ℕ} (a : Fin D) (x : Fin D → ℂ) :
    (spectralMat D a).mulVec (monomialEvalVec x) = x a • monomialEvalVec x := by
  simpa using evalSpectral_mulVec_monomialEvalVec (MvPolynomial.X a) x

/-- Moment matrix transformation under polynomial multiplication:
`momentMat (Q u) = Q(Λ) G = G Q(Λ)ᵀ`. -/
theorem momentMat_polyMulFunctional {D : ℕ} (Q : MvPolynomial (Fin D) ℂ)
    (u : MomentFunctional D) :
    momentMat (polyMulFunctional Q u) = (evalSpectral Q).mul (momentMat u) ∧
      momentMat (polyMulFunctional Q u) = (momentMat u).mul (evalSpectral Q).transpose := by
  have hleft : momentMat (polyMulFunctional Q u) = (evalSpectral Q).mul (momentMat u) := by
    rw [momentMat_def, momentMat_def, ← pairPolyVec_mulVec_left u (isRowFinite_evalSpectral Q),
      evalSpectral_mulVec_monomialPolyVec]
    exact GradedBlockMat.ext_entry fun k l α β ↦ by
      rw [pairPolyVec_apply, polyMulFunctional_apply, pairPolyVec_apply, polyVecMul_apply,
        mul_assoc]
  have hsym := momentMat_transpose (polyMulFunctional Q u)
  rw [hleft, GradedBlockMat.transpose_mul, momentMat_transpose] at hsym
  exact ⟨hleft, hleft.trans hsym.symm⟩

/-- Moment matrix symmetry with respect to spectral matrices: `Λ_a G = G Λ_aᵀ`. -/
theorem spectralMat_mul_momentMat {D : ℕ} (u : MomentFunctional D) (a : Fin D) :
    (spectralMat D a).mul (momentMat u) = (momentMat u).mul (spectralMat D a).transpose := by
  have h := momentMat_polyMulFunctional (MvPolynomial.X a) u
  simpa using h.1.symm.trans h.2

/-! ### Jacobi matrices `J_a` and polynomial calculus `Q(J)` -/

/-- Jacobi matrix `J_a := S Λ_a S⁻¹` associated with `u`. -/
noncomputable def jacobiMat {D : ℕ} (u : MomentFunctional D) (a : Fin D) : GradedBlockMat D ℂ :=
  ((choleskyS u).mul (spectralMat D a)).mul (choleskyS u).unitriInv

theorem jacobiMat_def {D : ℕ} (u : MomentFunctional D) (a : Fin D) :
    jacobiMat u a = ((choleskyS u).mul (spectralMat D a)).mul (choleskyS u).unitriInv := rfl

/-- Polynomial evaluation on Jacobi matrices `Q(J) := S Q(Λ) S⁻¹`. -/
noncomputable def evalJacobi {D : ℕ} (u : MomentFunctional D) (Q : MvPolynomial (Fin D) ℂ) :
    GradedBlockMat D ℂ :=
  ((choleskyS u).mul (evalSpectral Q)).mul (choleskyS u).unitriInv

theorem evalJacobi_def {D : ℕ} (u : MomentFunctional D) (Q : MvPolynomial (Fin D) ℂ) :
    evalJacobi u Q = ((choleskyS u).mul (evalSpectral Q)).mul (choleskyS u).unitriInv := rfl

@[simp] theorem evalJacobi_X {D : ℕ} (u : MomentFunctional D) (a : Fin D) :
    evalJacobi u (MvPolynomial.X a) = jacobiMat u a := by simp [evalJacobi, jacobiMat]

@[simp] theorem evalJacobi_one {D : ℕ} (u : MomentFunctional D) : evalJacobi u 1 = 1 := by
  rw [evalJacobi, evalSpectral_one, GradedBlockMat.mul_one,
    GradedBlockMat.mul_unitriInv (isLowerUnitriangular_choleskyS u)]

@[simp] theorem evalJacobi_zero {D : ℕ} (u : MomentFunctional D) : evalJacobi u 0 = 0 := by
  simp [evalJacobi]

theorem evalJacobi_add {D : ℕ} (u : MomentFunctional D) (P Q : MvPolynomial (Fin D) ℂ) :
    evalJacobi u (P + Q) = evalJacobi u P + evalJacobi u Q := by
  have hS := (isLowerUnitriangular_choleskyS u).1.isRowFinite
  rw [evalJacobi, evalSpectral_add, GradedBlockMat.mul_add_of_isRowFinite hS,
    GradedBlockMat.add_mul_of_isRowFinite (hS.mul (isRowFinite_evalSpectral P))
      (hS.mul (isRowFinite_evalSpectral Q))]
  rfl

theorem evalJacobi_smul {D : ℕ} (u : MomentFunctional D) (c : ℂ) (Q : MvPolynomial (Fin D) ℂ) :
    evalJacobi u (c • Q) = c • evalJacobi u Q := by
  rw [evalJacobi, evalSpectral_smul, GradedBlockMat.mul_smul, GradedBlockMat.smul_mul]; rfl

theorem isRowFinite_evalJacobi {D : ℕ} (u : MomentFunctional D) (Q : MvPolynomial (Fin D) ℂ) :
    (evalJacobi u Q).IsRowFinite :=
  ((isLowerUnitriangular_choleskyS u).1.isRowFinite.mul (isRowFinite_evalSpectral Q)).mul
    (GradedBlockMat.isLowerUnitriangular_unitriInv _).1.isRowFinite

theorem evalJacobi_mul {D : ℕ} (u : MomentFunctional D) (P Q : MvPolynomial (Fin D) ℂ) :
    evalJacobi u (P * Q) = (evalJacobi u P).mul (evalJacobi u Q) := by
  have hS := isLowerUnitriangular_choleskyS u
  have hSr := hS.1.isRowFinite
  have hSi := (GradedBlockMat.isLowerUnitriangular_unitriInv (choleskyS u)).1.isRowFinite
  have hP := isRowFinite_evalSpectral P
  have hQ := isRowFinite_evalSpectral Q
  have hfold : ((choleskyS u).mul (evalSpectral P)).mul
      ((choleskyS u).unitriInv.mul (choleskyS u)) = (evalJacobi u P).mul (choleskyS u) :=
    (GradedBlockMat.mul_assoc (Or.inl ⟨hSr.mul hP, hSi⟩)).symm
  calc
    evalJacobi u (P * Q)
        = ((choleskyS u).mul ((evalSpectral P).mul (evalSpectral Q))).mul
            (choleskyS u).unitriInv := by rw [evalJacobi, evalSpectral_mul]
    _ = (((choleskyS u).mul (evalSpectral P)).mul (evalSpectral Q)).mul
          (choleskyS u).unitriInv := by
          rw [GradedBlockMat.mul_assoc (Or.inl ⟨hSr, hP⟩)]
    _ = ((((choleskyS u).mul (evalSpectral P)).mul
            ((choleskyS u).unitriInv.mul (choleskyS u))).mul (evalSpectral Q)).mul
          (choleskyS u).unitriInv := by
          rw [GradedBlockMat.unitriInv_mul hS, GradedBlockMat.mul_one]
    _ = (((evalJacobi u P).mul (choleskyS u)).mul (evalSpectral Q)).mul
          (choleskyS u).unitriInv := by rw [hfold]
    _ = (evalJacobi u P).mul (evalJacobi u Q) := by
          rw [GradedBlockMat.mul_assoc (Or.inl ⟨isRowFinite_evalJacobi u P, hSr⟩),
            GradedBlockMat.mul_assoc (Or.inl ⟨isRowFinite_evalJacobi u P, hSr.mul hQ⟩)]
          rfl

theorem jacobiMat_comm {D : ℕ} (u : MomentFunctional D) (a b : Fin D) :
    (jacobiMat u a).mul (jacobiMat u b) = (jacobiMat u b).mul (jacobiMat u a) := by
  rw [← evalJacobi_X, ← evalJacobi_X, ← evalJacobi_mul, ← evalJacobi_mul, mul_comm]

/-- Upper band vanishing of `Q(J)` above the `m`-th superdiagonal when `Q.totalDegree ≤ m`. -/
theorem evalJacobi_eq_zero_of_gt {D : ℕ} (u : MomentFunctional D) {Q : MvPolynomial (Fin D) ℂ}
    {m k l : ℕ} (hQ : Q.totalDegree ≤ m) (hkl : k + m < l) :
    evalJacobi u Q k l = 0 := by
  have hS := (isLowerUnitriangular_choleskyS u).1
  have hQband := isBanded_evalSpectral hQ
  have hSQ : ∀ r s, r + m < s → (choleskyS u).mul (evalSpectral Q) r s = 0 := fun r s hrs ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hS]
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.mem_range] at hp
      rw [hQband.1 p s (by omega), Matrix.mul_zero]
  rw [evalJacobi, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _
    (N := k + m + 1) (fun p hp ↦ hSQ k p (by omega))]
  exact Finset.sum_eq_zero fun p hp ↦ by
    rw [Finset.mem_range] at hp
    rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 p l (by omega), Matrix.mul_zero]

/-- Extreme `m`-th superdiagonal block `(Q(J))_{[k],[k + m]} = (Q(Λ))_{[k],[k + m]}` when
`Q.totalDegree ≤ m`. -/
theorem evalJacobi_top_superdiag {D : ℕ} (u : MomentFunctional D) {Q : MvPolynomial (Fin D) ℂ}
    {m : ℕ} (hQ : Q.totalDegree ≤ m) (k : ℕ) :
    evalJacobi u Q k (k + m) = evalSpectral Q k (k + m) := by
  have hS := isLowerUnitriangular_choleskyS u
  have hQband := isBanded_evalSpectral hQ
  have hSQ_van : ∀ p, k + m + 1 ≤ p → (choleskyS u).mul (evalSpectral Q) k p = 0 := fun p hp ↦ by
    rw [GradedBlockMat.mul_apply_of_isLowerTriangular_left hS.1]
    exact Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [hQband.1 r p (by omega), Matrix.mul_zero]
  rw [evalJacobi, GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hSQ_van,
    Finset.sum_range_succ, Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.mem_range] at hp
      rw [(GradedBlockMat.isLowerUnitriangular_unitriInv _).1 p (k + m) (by omega),
        Matrix.mul_zero],
    zero_add, GradedBlockMat.unitriInv_diag, Matrix.mul_one,
    GradedBlockMat.mul_apply_of_isLowerTriangular_left hS.1, Finset.sum_range_succ,
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr; rw [hQband.1 r (k + m) (by omega), Matrix.mul_zero],
    zero_add, hS.2 k, Matrix.one_mul]

/-- Superdiagonal identity `(J_a)_{[k],[k + 1]} = (Λ_a)_{[k],[k + 1]}`. -/
theorem jacobiMat_superdiag {D : ℕ} (u : MomentFunctional D) (a : Fin D) (k : ℕ) :
    jacobiMat u a k (k + 1) = spectralMat D a k (k + 1) := by
  have hdeg : (MvPolynomial.X a : MvPolynomial (Fin D) ℂ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  simpa using evalJacobi_top_superdiag u hdeg k

/-- Quasi-tau symmetry `Q(J) H = H Q(J)ᵀ` for any polynomial `Q` and quasidefinite `u`. -/
theorem evalJacobi_mul_choleskyH {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (Q : MvPolynomial (Fin D) ℂ) :
    (evalJacobi u Q).mul (choleskyH u) = (choleskyH u).mul (evalJacobi u Q).transpose := by
  have hS := isLowerUnitriangular_choleskyS u
  have hSr := hS.1.isRowFinite
  have hSi := (GradedBlockMat.isLowerUnitriangular_unitriInv (choleskyS u)).1.isRowFinite
  have hQ := isRowFinite_evalSpectral Q
  have hQcT : (evalSpectral Q).transpose.IsColFinite :=
    GradedBlockMat.isColFinite_transpose_iff.mpr hQ
  have hSuT := (GradedBlockMat.isUpperTriangular_transpose_iff.mpr hS.1).isColFinite
  have hSiuT := (GradedBlockMat.isUpperTriangular_transpose_iff.mpr
    (GradedBlockMat.isLowerUnitriangular_unitriInv (choleskyS u)).1).isColFinite
  have hJr := isRowFinite_evalJacobi u Q
  have hmom := (momentMat_polyMulFunctional Q u).1.symm.trans (momentMat_polyMulFunctional Q u).2
  have hH_eq : choleskyH u = ((choleskyS u).mul (momentMat u)).mul (choleskyS u).transpose :=
    hu.isGaussBorel.cleared_eq.symm
  have hJS : (evalJacobi u Q).mul (choleskyS u) = (choleskyS u).mul (evalSpectral Q) := by
    rw [evalJacobi, GradedBlockMat.mul_assoc (Or.inl ⟨hSr.mul hQ, hSi⟩),
      GradedBlockMat.unitriInv_mul hS, GradedBlockMat.mul_one]
  have hLHS : (evalJacobi u Q).mul (choleskyH u) =
      (((choleskyS u).mul (momentMat u)).mul (evalSpectral Q).transpose).mul
        (choleskyS u).transpose := by
    calc
      (evalJacobi u Q).mul (choleskyH u)
          = ((evalJacobi u Q).mul ((choleskyS u).mul (momentMat u))).mul
              (choleskyS u).transpose := by
            rw [hH_eq, ← GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hJr, hSuT⟩))]
      _ = (((evalJacobi u Q).mul (choleskyS u)).mul (momentMat u)).mul
            (choleskyS u).transpose := by
            rw [GradedBlockMat.mul_assoc (Or.inl ⟨hJr, hSr⟩)]
      _ = ((choleskyS u).mul ((evalSpectral Q).mul (momentMat u))).mul
            (choleskyS u).transpose := by
            rw [hJS, GradedBlockMat.mul_assoc (Or.inl ⟨hSr, hQ⟩)]
      _ = (((choleskyS u).mul (momentMat u)).mul (evalSpectral Q).transpose).mul
            (choleskyS u).transpose := by
            rw [hmom, GradedBlockMat.mul_assoc (Or.inr (Or.inr ⟨hSr, hQcT⟩))]
  have hJT : (evalJacobi u Q).transpose =
      (choleskyS u).unitriInv.transpose.mul
        ((evalSpectral Q).transpose.mul (choleskyS u).transpose) := by
    rw [evalJacobi, GradedBlockMat.transpose_mul, GradedBlockMat.transpose_mul]
  have hRHS : (choleskyH u).mul (evalJacobi u Q).transpose =
      (((choleskyS u).mul (momentMat u)).mul (evalSpectral Q).transpose).mul
        (choleskyS u).transpose := by
    calc
      (choleskyH u).mul (evalJacobi u Q).transpose
          = ((choleskyS u).mul (momentMat u)).mul
              ((choleskyS u).transpose.mul
                ((choleskyS u).unitriInv.transpose.mul
                  ((evalSpectral Q).transpose.mul (choleskyS u).transpose))) := by
            rw [hH_eq, hJT,
              GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hSuT, hSiuT.mul (hQcT.mul hSuT)⟩))]
      _ = ((choleskyS u).mul (momentMat u)).mul
            (((choleskyS u).transpose.mul (choleskyS u).unitriInv.transpose).mul
              ((evalSpectral Q).transpose.mul (choleskyS u).transpose)) := by
            rw [GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hSiuT, hQcT.mul hSuT⟩))]
      _ = ((choleskyS u).mul (momentMat u)).mul
            ((evalSpectral Q).transpose.mul (choleskyS u).transpose) := by
            rw [← GradedBlockMat.transpose_mul, GradedBlockMat.unitriInv_mul hS,
              GradedBlockMat.transpose_one, GradedBlockMat.one_mul]
      _ = (((choleskyS u).mul (momentMat u)).mul (evalSpectral Q).transpose).mul
            (choleskyS u).transpose :=
            (GradedBlockMat.mul_assoc (Or.inr (Or.inl ⟨hQcT, hSuT⟩))).symm
  exact hLHS.trans hRHS.symm

/-- Symmetric `(m, m)`-bandedness of `Q(J)` whenever `Q.totalDegree ≤ m` and `u` is
quasidefinite. -/
theorem isBanded_evalJacobi {D : ℕ} {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u)
    {Q : MvPolynomial (Fin D) ℂ} {m : ℕ} (hQ : Q.totalDegree ≤ m) :
    (evalJacobi u Q).IsBanded m m := by
  refine ⟨fun k l hkl ↦ evalJacobi_eq_zero_of_gt u hQ hkl, fun k l hlk ↦ ?_⟩
  have hsym := congrArg (fun M ↦ M l k) (evalJacobi_mul_choleskyH hu Q)
  rw [GradedBlockMat.mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u),
    GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_choleskyH u),
    evalJacobi_eq_zero_of_gt u hQ hlk, Matrix.zero_mul, GradedBlockMat.transpose_apply] at hsym
  have hinv := congrArg ((choleskyH u l l)⁻¹ * ·) hsym.symm
  rw [Matrix.mul_zero, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (hu.isUnit_choleskyH l), Matrix.one_mul] at hinv
  exact Matrix.transpose_inj.mp hinv

/-- Jacobi matrices `J_a` are block tridiagonal (`(1, 1)`-banded) and satisfy `J_a H = H J_aᵀ`. -/
theorem isBanded_jacobiMat_and_symm {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (a : Fin D) :
    (jacobiMat u a).IsBanded 1 1 ∧
      (jacobiMat u a).mul (choleskyH u) = (choleskyH u).mul (jacobiMat u a).transpose := by
  have hdeg : (MvPolynomial.X a : MvPolynomial (Fin D) ℂ).totalDegree ≤ 1 := by
    simp [MvPolynomial.totalDegree_X]
  exact ⟨by simpa using isBanded_evalJacobi hu hdeg,
    by simpa using evalJacobi_mul_choleskyH hu (MvPolynomial.X a)⟩

/-- Polynomial Jacobi action `Q(J) P = Q(x) P` on the monic MVOPR vector. -/
theorem evalJacobi_mulVec_mvoprPoly {D : ℕ} (u : MomentFunctional D)
    (Q : MvPolynomial (Fin D) ℂ) :
    (evalJacobi u Q).mulVec (mvoprPoly u) = polyVecMul Q (mvoprPoly u) := by
  have hS := isLowerUnitriangular_choleskyS u
  have hSr := hS.1.isRowFinite
  have hSi := (GradedBlockMat.isLowerUnitriangular_unitriInv (choleskyS u)).1.isRowFinite
  have hQ := isRowFinite_evalSpectral Q
  calc
    (evalJacobi u Q).mulVec (mvoprPoly u)
        = (((choleskyS u).mul (evalSpectral Q)).mul
            ((choleskyS u).unitriInv.mul (choleskyS u))).mulVec (monomialPolyVec D) := by
          rw [mvoprPoly_def,
            ← GradedBlockMat.mulVec_mulVec (isRowFinite_evalJacobi u Q) hSr,
            evalJacobi, GradedBlockMat.mul_assoc (Or.inl ⟨hSr.mul hQ, hSi⟩)]
    _ = (choleskyS u).mulVec ((evalSpectral Q).mulVec (monomialPolyVec D)) := by
          rw [GradedBlockMat.unitriInv_mul hS, GradedBlockMat.mul_one,
            GradedBlockMat.mulVec_mulVec hSr hQ]
    _ = polyVecMul Q (mvoprPoly u) := by
          rw [evalSpectral_mulVec_monomialPolyVec]
          refine GradedBlockVec.ext fun k α ↦ ?_
          rw [polyVecMul_apply, GradedBlockMat.mulVec_apply_of_isLowerTriangular hS.1,
            mvoprPoly_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by
            rw [polyVecMul_apply, mul_smul_comm]

/-- Evaluated Jacobi action `Q(J) P(x) = Q(x) P(x)`. -/
theorem evalJacobi_mulVec_mvoprEval {D : ℕ} (u : MomentFunctional D)
    (Q : MvPolynomial (Fin D) ℂ) (x : Fin D → ℂ) :
    (evalJacobi u Q).mulVec (mvoprEval u x) = MvPolynomial.eval x Q • mvoprEval u x := by
  rw [← evalPolyVec_mvoprPoly, ← evalPolyVec_mulVec_of_isRowFinite (isRowFinite_evalJacobi u Q),
    evalJacobi_mulVec_mvoprPoly, evalPolyVec_polyVecMul, evalPolyVec_mvoprPoly]

/-- Three-term block relation `J_a P(x) = x_a P(x)`. -/
theorem jacobiMat_mulVec_mvoprEval {D : ℕ} (u : MomentFunctional D) (a : Fin D)
    (x : Fin D → ℂ) :
    (jacobiMat u a).mulVec (mvoprEval u x) = x a • mvoprEval u x := by
  simpa using evalJacobi_mulVec_mvoprEval u (MvPolynomial.X a) x

/-! ### Christoffel–Darboux kernel, reproducing projection, and Christoffel–Darboux formula -/

/-- Bilinear finite vector-matrix-vector pairing `vᵀ M w = ∑_{i, j} v_i M_{i,j} w_j`. -/
def vecMatVec {I J : Type*} [Fintype I] [Fintype J] (v : I → ℂ) (M : Matrix I J ℂ)
    (w : J → ℂ) : ℂ :=
  ∑ i : I, ∑ j : J, v i * (M i j * w j)

theorem vecMatVec_def {I J : Type*} [Fintype I] [Fintype J] (v : I → ℂ) (M : Matrix I J ℂ)
    (w : J → ℂ) :
    vecMatVec v M w = ∑ i : I, ∑ j : J, v i * (M i j * w j) := rfl

@[simp] theorem vecMatVec_transpose {I J : Type*} [Fintype I] [Fintype J]
    (v : I → ℂ) (M : Matrix I J ℂ) (w : J → ℂ) :
    vecMatVec w Mᵀ v = vecMatVec v M w := by
  simp only [vecMatVec, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multivariate Christoffel–Darboux kernel
`K_n(x, y) := ∑_{m = 0}^n P_{[m]}(x)ᵀ H_{[m]}⁻¹ P_{[m]}(y)`. -/
noncomputable def cdKernel {D : ℕ} (u : MomentFunctional D) (n : ℕ) (x y : Fin D → ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1),
    vecMatVec (mvoprEval u x m) (choleskyH u m m)⁻¹ (mvoprEval u y m)

theorem cdKernel_def {D : ℕ} (u : MomentFunctional D) (n : ℕ) (x y : Fin D → ℂ) :
    cdKernel u n x y = ∑ m ∈ Finset.range (n + 1),
      vecMatVec (mvoprEval u x m) (choleskyH u m m)⁻¹ (mvoprEval u y m) := rfl

/-- Polynomial in `y` representing `y ↦ K_n(y, x)` for action by `u`. -/
noncomputable def cdKernelPoly {D : ℕ} (u : MomentFunctional D) (n : ℕ) (x : Fin D → ℂ) :
    MvPolynomial (Fin D) ℂ :=
  ∑ m ∈ Finset.range (n + 1), ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
    MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α

theorem cdKernelPoly_def {D : ℕ} (u : MomentFunctional D) (n : ℕ) (x : Fin D → ℂ) :
    cdKernelPoly u n x = ∑ m ∈ Finset.range (n + 1), ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
      MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α := rfl

@[simp] theorem eval_cdKernelPoly {D : ℕ} (u : MomentFunctional D) (n : ℕ) (x y : Fin D → ℂ) :
    MvPolynomial.eval y (cdKernelPoly u n x) = cdKernel u n y x := by
  simp only [cdKernelPoly, cdKernel, vecMatVec, map_sum, map_mul, MvPolynomial.eval_C,
    mvoprEval_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reproducing projection operator `S_n(P)(x) := ⟨u_y, P(y) K_n(y, x)⟩`. -/
noncomputable def cdProjOp {D : ℕ} (u : MomentFunctional D) (n : ℕ)
    (P : MvPolynomial (Fin D) ℂ) (x : Fin D → ℂ) : ℂ :=
  u (P * cdKernelPoly u n x)

theorem cdProjOp_def {D : ℕ} (u : MomentFunctional D) (n : ℕ)
    (P : MvPolynomial (Fin D) ℂ) (x : Fin D → ℂ) :
    cdProjOp u n P x = u (P * cdKernelPoly u n x) := rfl

/-- Orthogonal-basis projection property: for `P(x) = ∑_{j = 0}^N c_{[j]} P_{[j]}(x)` with
`n ≤ N`, `S_n(P)(x) = ∑_{m = 0}^n c_{[m]} P_{[m]}(x)`. -/
theorem cdProjOp_sum_mvoprPoly {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) {n N : ℕ} (hnN : n ≤ N)
    (c : ∀ j : ℕ, GradeIdx D j → ℂ) (x : Fin D → ℂ) :
    cdProjOp u n
      (∑ j ∈ Finset.range (N + 1), ∑ γ : GradeIdx D j,
        MvPolynomial.C (c j γ) * mvoprPoly u j γ) x =
      ∑ m ∈ Finset.range (n + 1), ∑ γ : GradeIdx D m, c m γ * mvoprEval u x m γ := by
  rw [cdProjOp, cdKernelPoly, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hnN
  have hsingle_j :
      u ((∑ j ∈ Finset.range (N + 1), ∑ γ : GradeIdx D j,
          MvPolynomial.C (c j γ) * mvoprPoly u j γ) *
        ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
          MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α) =
      u ((∑ γ : GradeIdx D m, MvPolynomial.C (c m γ) * mvoprPoly u m γ) *
        ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
          MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_single m (fun j _ hjm ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hnot)
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have horth : u (mvoprPoly u j γ * mvoprPoly u m α) = 0 := by
      rcases lt_or_gt_of_ne hjm with hlt | hgt
      · rw [mul_comm]; exact (apply_mvoprPoly_of_lt hu hlt α γ).1
      · exact (apply_mvoprPoly_of_lt hu hgt γ α).1
    have hpull : (MvPolynomial.C (c j γ) * mvoprPoly u j γ) *
        (MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α) =
        (c j γ * ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β)) •
          (mvoprPoly u j γ * mvoprPoly u m α) := by
      simp only [MvPolynomial.smul_eq_C_mul, map_mul]; ring
    rw [hpull, map_smul, horth, smul_zero]
  rw [hsingle_j, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hα_sum :
      u ((MvPolynomial.C (c m γ) * mvoprPoly u m γ) *
        ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
          MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α) =
      c m γ * ∑ β : GradeIdx D m,
        (∑ α : GradeIdx D m, choleskyH u m m γ α * (choleskyH u m m)⁻¹ α β) *
          mvoprEval u x m β := by
    rw [Finset.mul_sum, map_sum]
    calc
      (∑ α : GradeIdx D m, u ((MvPolynomial.C (c m γ) * mvoprPoly u m γ) *
          ∑ β : GradeIdx D m,
            MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α))
          = ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
              c m γ * (choleskyH u m m γ α * (choleskyH u m m)⁻¹ α β * mvoprEval u x m β) :=
        Finset.sum_congr rfl fun α _ ↦ by
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          have hpull : (MvPolynomial.C (c m γ) * mvoprPoly u m γ) *
              (MvPolynomial.C ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β) * mvoprPoly u m α) =
              (c m γ * ((choleskyH u m m)⁻¹ α β * mvoprEval u x m β)) •
                (mvoprPoly u m γ * mvoprPoly u m α) := by
            simp only [MvPolynomial.smul_eq_C_mul, map_mul]; ring
          rw [hpull, map_smul, (apply_mvoprPoly_diag hu m γ α).1, smul_eq_mul]; ring
      _ = ∑ β : GradeIdx D m, ∑ α : GradeIdx D m,
            c m γ * (choleskyH u m m γ α * (choleskyH u m m)⁻¹ α β * mvoprEval u x m β) :=
        Finset.sum_comm
      _ = c m γ * ∑ β : GradeIdx D m,
            (∑ α : GradeIdx D m, choleskyH u m m γ α * (choleskyH u m m)⁻¹ α β) *
              mvoprEval u x m β := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
  rw [hα_sum]
  congr 1
  have hmul : choleskyH u m m * (choleskyH u m m)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (hu.isUnit_choleskyH m)
  calc
    (∑ β : GradeIdx D m,
        (∑ α : GradeIdx D m, choleskyH u m m γ α * (choleskyH u m m)⁻¹ α β) * mvoprEval u x m β)
        = ∑ β : GradeIdx D m, (choleskyH u m m * (choleskyH u m m)⁻¹) γ β * mvoprEval u x m β :=
      Finset.sum_congr rfl fun β _ ↦ rfl
    _ = mvoprEval u x m γ := by simp [hmul, Matrix.one_apply]

/-- Directional spectral combination `dir · Λ = ∑_{a = 1}^D dir_a Λ_a`. -/
noncomputable def dirSpectral (D : ℕ) (dir : Fin D → ℂ) : GradedBlockMat D ℂ :=
  ∑ a : Fin D, dir a • spectralMat D a

theorem dirSpectral_def (D : ℕ) (dir : Fin D → ℂ) :
    dirSpectral D dir = ∑ a : Fin D, dir a • spectralMat D a := rfl

/-- Directional Christoffel–Darboux formula: for any quasidefinite moment functional `u`,
direction `dir ∈ ℂ^D`, and points `x, y ∈ ℂ^D`,
`(dir · (x - y)) K_n(x, y) = P_{[n+1]}(x)ᵀ ((dir · Λ)_{[n],[n+1]})ᵀ H_{[n]}⁻¹ P_{[n]}(y) -
  P_{[n]}(x)ᵀ H_{[n]}⁻¹ (dir · Λ)_{[n],[n+1]} P_{[n+1]}(y)`. -/
theorem christoffel_darboux {D : ℕ} {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (n : ℕ) (dir x y : Fin D → ℂ) :
    (∑ a : Fin D, dir a * (x a - y a)) * cdKernel u n x y =
      vecMatVec (mvoprEval u x (n + 1))
        ((dirSpectral D dir n (n + 1))ᵀ * (choleskyH u n n)⁻¹) (mvoprEval u y n) -
      vecMatVec (mvoprEval u x n)
        ((choleskyH u n n)⁻¹ * dirSpectral D dir n (n + 1)) (mvoprEval u y (n + 1)) := by
  let Q : MvPolynomial (Fin D) ℂ := ∑ a : Fin D, MvPolynomial.C (dir a) * MvPolynomial.X a
  have hQ_eval : ∀ z : Fin D → ℂ, MvPolynomial.eval z Q = ∑ a : Fin D, dir a * z a :=
    fun z ↦ by simp [Q]
  have hQ_deg : Q.totalDegree ≤ 1 := by
    have hlin_deg : ∀ s : Finset (Fin D),
        (∑ a ∈ s, MvPolynomial.C (dir a) * MvPolynomial.X a).totalDegree ≤ 1 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    exact hlin_deg Finset.univ
  have hQ_spec : evalSpectral Q = dirSpectral D dir := by
    have hlin : ∀ s : Finset (Fin D),
        evalSpectral (∑ a ∈ s, MvPolynomial.C (dir a) * MvPolynomial.X a) =
          ∑ a ∈ s, dir a • spectralMat D a := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, evalSpectral_add, evalSpectral_mul,
          evalSpectral_C, evalSpectral_X, GradedBlockMat.smul_mul, GradedBlockMat.one_mul, ih]
    exact hlin Finset.univ
  let J : GradedBlockMat D ℂ := evalJacobi u Q
  have hJ_band : J.IsBanded 1 1 := isBanded_evalJacobi hu hQ_deg
  have hJ_top : J n (n + 1) = dirSpectral D dir n (n + 1) := by
    rw [← hQ_spec]; exact evalJacobi_top_superdiag u hQ_deg n
  have hJ_sym : ∀ l m : ℕ, (J m l)ᵀ * (choleskyH u m m)⁻¹ = (choleskyH u l l)⁻¹ * J l m := by
    intro l m
    have h : J l m * choleskyH u m m = choleskyH u l l * (J m l)ᵀ := by
      have h0 := congrArg (fun M : GradedBlockMat D ℂ ↦ M l m) (evalJacobi_mul_choleskyH hu Q)
      rwa [GradedBlockMat.mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u),
        GradedBlockMat.mul_of_isBlockDiag_left (isBlockDiag_choleskyH u),
        GradedBlockMat.transpose_apply] at h0
    have h1 := congrArg (fun M ↦ (choleskyH u l l)⁻¹ * M * (choleskyH u m m)⁻¹) h
    rw [← Matrix.mul_assoc ((choleskyH u l l)⁻¹) (J l m) (choleskyH u m m),
      Matrix.mul_nonsing_inv_cancel_right (choleskyH u m m) ((choleskyH u l l)⁻¹ * J l m)
        (hu.isUnit_choleskyH m),
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu.isUnit_choleskyH l),
      Matrix.one_mul] at h1
    exact h1.symm
  have hJ_vec : ∀ z : Fin D → ℂ, ∀ m : ℕ, m ≤ n →
      (∑ a : Fin D, dir a * z a) • mvoprEval u z m =
        fun α ↦ ∑ l ∈ Finset.range (n + 2), ∑ β : GradeIdx D l,
          J m l α β * mvoprEval u z l β := by
    intro z m hmn
    have hact := congrArg (fun V : GradedBlockVec D ℂ ↦ V m) (evalJacobi_mulVec_mvoprEval u Q z)
    rw [hQ_eval z] at hact
    ext α
    have hα := congrFun hact.symm α
    rw [GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish J (mvoprEval u z)
      (N := n + 2) (fun l hl ↦ hJ_band.1 m l (by omega))] at hα
    simpa [smul_eq_mul] using hα
  clear_value J
  have hleft : (∑ a : Fin D, dir a * x a) * cdKernel u n x y =
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        vecMatVec (mvoprEval u x l) ((J m l)ᵀ * (choleskyH u m m)⁻¹) (mvoprEval u y m)) +
      vecMatVec (mvoprEval u x (n + 1))
        ((dirSpectral D dir n (n + 1))ᵀ * (choleskyH u n n)⁻¹) (mvoprEval u y n) := by
    rw [cdKernel, Finset.mul_sum]
    have hexp : ∀ m ∈ Finset.range (n + 1),
        (∑ a : Fin D, dir a * x a) *
          vecMatVec (mvoprEval u x m) (choleskyH u m m)⁻¹ (mvoprEval u y m) =
        ∑ l ∈ Finset.range (n + 2),
          vecMatVec (mvoprEval u x l) ((J m l)ᵀ * (choleskyH u m m)⁻¹) (mvoprEval u y m) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hx := hJ_vec x m hmn
      simp only [vecMatVec, Finset.mul_sum]
      calc
        (∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
            (∑ a : Fin D, dir a * x a) *
              (mvoprEval u x m α * ((choleskyH u m m)⁻¹ α β * mvoprEval u y m β)))
            = ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
                ((∑ a : Fin D, dir a * x a) • mvoprEval u x m) α *
                  ((choleskyH u m m)⁻¹ α β * mvoprEval u y m β) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ = ∑ α : GradeIdx D m, ∑ β : GradeIdx D m,
              (∑ l ∈ Finset.range (n + 2), ∑ γ : GradeIdx D l, J m l α γ * mvoprEval u x l γ) *
                ((choleskyH u m m)⁻¹ α β * mvoprEval u y m β) := by rw [hx]
        _ = ∑ l ∈ Finset.range (n + 2), ∑ γ : GradeIdx D l, ∑ β : GradeIdx D m,
              mvoprEval u x l γ *
                ((∑ α : GradeIdx D m, (J m l)ᵀ γ α * (choleskyH u m m)⁻¹ α β) *
                  mvoprEval u y m β) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext β
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          conv_lhs =>
            arg 2; ext β
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ ↦ by simp [Matrix.transpose_apply]; ring
        _ = _ := rfl
    rw [Finset.sum_congr rfl hexp]
    simp_rw [Finset.sum_range_succ (n := n + 1)]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rw [hJ_band.1 m (n + 1) (by omega), Matrix.transpose_zero, Matrix.zero_mul]
      simp [vecMatVec], zero_add, hJ_top]
  have hright : (∑ a : Fin D, dir a * y a) * cdKernel u n x y =
      (∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        vecMatVec (mvoprEval u x l) ((choleskyH u l l)⁻¹ * J l m) (mvoprEval u y m)) +
      vecMatVec (mvoprEval u x n)
        ((choleskyH u n n)⁻¹ * dirSpectral D dir n (n + 1)) (mvoprEval u y (n + 1)) := by
    rw [cdKernel, Finset.mul_sum]
    have hexp : ∀ l ∈ Finset.range (n + 1),
        (∑ a : Fin D, dir a * y a) *
          vecMatVec (mvoprEval u x l) (choleskyH u l l)⁻¹ (mvoprEval u y l) =
        ∑ m ∈ Finset.range (n + 2),
          vecMatVec (mvoprEval u x l) ((choleskyH u l l)⁻¹ * J l m) (mvoprEval u y m) := by
      intro l hl
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hy := hJ_vec y l hln
      simp only [vecMatVec, Finset.mul_sum]
      calc
        (∑ α : GradeIdx D l, ∑ β : GradeIdx D l,
            (∑ a : Fin D, dir a * y a) *
              (mvoprEval u x l α * ((choleskyH u l l)⁻¹ α β * mvoprEval u y l β)))
            = ∑ α : GradeIdx D l, ∑ β : GradeIdx D l,
                mvoprEval u x l α *
                  ((choleskyH u l l)⁻¹ α β * ((∑ a : Fin D, dir a * y a) • mvoprEval u y l) β) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp [Pi.smul_apply, smul_eq_mul]; ring
        _ = ∑ α : GradeIdx D l, ∑ β : GradeIdx D l,
              mvoprEval u x l α *
                ((choleskyH u l l)⁻¹ α β * ∑ m ∈ Finset.range (n + 2),
                  ∑ γ : GradeIdx D m, J l m β γ * mvoprEval u y m γ) := by
          rw [hy]
        _ = ∑ m ∈ Finset.range (n + 2), ∑ α : GradeIdx D l, ∑ γ : GradeIdx D m,
              mvoprEval u x l α *
                ((∑ β : GradeIdx D l, (choleskyH u l l)⁻¹ α β * J l m β γ) *
                  mvoprEval u y m γ) := by
          simp_rw [Finset.mul_sum]
          conv_lhs =>
            arg 2; ext α
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ by ring
        _ = _ := rfl
    rw [Finset.sum_congr rfl hexp]
    simp_rw [Finset.sum_range_succ (n := n + 1)]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun l hl ↦ by
      rw [Finset.mem_range] at hl
      rw [hJ_band.1 l (n + 1) (by omega), Matrix.mul_zero]
      simp [vecMatVec], zero_add, hJ_top]
  have hsq :
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        vecMatVec (mvoprEval u x l) ((J m l)ᵀ * (choleskyH u m m)⁻¹) (mvoprEval u y m)) =
      ∑ l ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        vecMatVec (mvoprEval u x l) ((choleskyH u l l)⁻¹ * J l m) (mvoprEval u y m) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hJ_sym l m]
  have hdiff : (∑ a : Fin D, dir a * (x a - y a)) * cdKernel u n x y =
      (∑ a : Fin D, dir a * x a) * cdKernel u n x y -
        (∑ a : Fin D, dir a * y a) * cdKernel u n x y := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul]
  rw [hdiff, hleft, hright, hsq]
  ring

end Papers.arxiv_1511_09129
