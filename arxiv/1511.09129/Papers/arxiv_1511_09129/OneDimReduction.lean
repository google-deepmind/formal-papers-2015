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
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_1511_09129.LinearSpectral
/-!
# One-Dimensional Geronimus and Christoffel–Geronimus–Uvarov Determinant Ratios

Formalizes Subsections 2.4 (`main.tex`, lines 1081–1220) and 3.3 (`main.tex`, lines 1606–1724) of
Gerardo Ariznabarreta and Manuel Mañas (`arXiv:1511.09129v5`) under standard Lean axioms: 1D
Vandermonde (`vandermonde1D`) and nodal-weight (`nodalDiag`) Lagrange partial fractions
(`prod_erase_div_prod_sub_eq_one_div`, `pow_div_nodal_eq_sum_nodalDiag_inv_mul_vandermonde1D`),
Cauchy transforms (`cauchyTransform1D`), `\label{eq:R_Cauchy}` and Dirac `θ` factorizations,
right-factor cancellation, and classical 1D Geronimus and CGU determinant ratios
(`det_lastCol_top_only`, `geronimus_1d_det_ratios`, `cgu_1d_det_ratios`).

## Formalization Notes
* Subsection 2.4 (`main.tex`, line 1210, `arXiv:1511.09129v5`): cofactor expansion of `\check H_k`
  along `[H_{k - m_2}, 0, …, 0]^\top` (row `1`, column `m_2 + 1`) gives sign `(-1)^{m_2}` rather
  than `(-1)^{m_2 + 1}`; `geronimus_1d_det_ratios` proves `(-1 : ℂ) ^ m₂` (see `README.md`).
* Subsection 3.3 (`main.tex`, line 1712, `arXiv:1511.09129v5`): cofactor expansion of `\hat H_k`
  along `[H_{k - m_2}, 0, …, 0]^\top` (row `1`, column `m_1 + m_2 + 1`) gives sign
  `(-1)^{m_1 + m_2}` rather than `(-1)^{k + m_2}`; `cgu_1d_det_ratios` proves `(-1 : ℂ) ^ (m₁ + m₂)`
  (see `README.md`). -/
@[expose] public section
namespace Papers.arxiv_1511_09129
open MvPolynomial MeasureTheory
open scoped Matrix

/-! ### 1D monomials, nodal polynomials, Vandermonde & nodal-weight partial fractions -/
theorem oneDim_heq {a b : ℕ} (h : a = b) (α : GradeIdx 1 a) (β : GradeIdx 1 b) : HEq α β := by
  subst h; exact heq_of_eq (Subsingleton.elim α β)
private noncomputable def unitEquivGradeIdx1D (m : ℕ) : Unit ≃ GradeIdx 1 m :=
  ⟨fun _ ↦ default, fun _ ↦ (), fun () ↦ rfl, fun α ↦ Subsingleton.elim default α⟩
private theorem blockMat1D_congr (G : GradedBlockMat 1 ℂ) {m m' n n' : ℕ} (hm : m = m')
    (hn : n = n') (α : GradeIdx 1 m) (β : GradeIdx 1 n) : G m n α β = G m' n' default default := by
  subst hm hn; rw [Subsingleton.elim α default, Subsingleton.elim β default]
private theorem mvoprEval_oneDim_congr {u : MomentFunctional 1} {x y : Fin 1 → ℂ} (hxy : x = y)
    {m m' : ℕ} (hm : m = m') (α : GradeIdx 1 m) :
    mvoprEval u x m α = mvoprEval u y m' (GradeIdx.oneDimElem m') := by
  subst hxy hm; rw [Subsingleton.elim α (GradeIdx.oneDimElem m)]
private theorem choleskyH_band_1d (u : MomentFunctional 1) {l₀ r m : ℕ} (hm : m = l₀ + r)
    (α : GradeIdx 1 m) (β : GradeIdx 1 l₀) :
    choleskyH u m l₀ α β = if r = 0 then choleskyH u l₀ l₀ default default else 0 := by
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0]; exact blockMat1D_congr (choleskyH u) (by omega) rfl α β
  · rw [ite_eq_right hr0, (isBlockDiag_choleskyH u) m l₀ (by omega), Matrix.zero_apply]
theorem monomialPolyVec_oneDim (a : ℕ) (α : GradeIdx 1 a) : monomialPolyVec 1 a α = X 0 ^ a := by
  rw [Subsingleton.elim α (GradeIdx.oneDimElem a), monomialPolyVec_apply, GradeIdx.val_oneDimElem,
    X_pow_eq_monomial]

section Algebra1D
variable {m m₁ m₂ : ℕ} (q : Fin m₂ → ℂ)
/-- Monic univariate nodal polynomial `∏_{i < m} (X_0 - r_i)` in `MvPolynomial (Fin 1) ℂ`. -/
noncomputable def nodalMvPoly (r : Fin m → ℂ) : MvPolynomial (Fin 1) ℂ := ∏ i, (X 0 - C (r i))
theorem nodalMvPoly_def (r : Fin m → ℂ) : nodalMvPoly r = ∏ i, (X 0 - C (r i)) := rfl
@[simp, grind =] theorem eval_nodalMvPoly (r : Fin m → ℂ) (x : Fin 1 → ℂ) :
    eval x (nodalMvPoly r) = ∏ i, (x 0 - r i) := by simp [nodalMvPoly_def, map_prod]
@[simp] theorem nodalMvPoly_zero (r : Fin 0 → ℂ) : nodalMvPoly r = 1 := rfl
theorem totalDegree_nodalMvPoly_le (r : Fin m → ℂ) : (nodalMvPoly r).totalDegree ≤ m := by
  rw [nodalMvPoly_def]; exact (totalDegree_finsetProd Finset.univ _).trans <|
    (Finset.sum_le_card_nsmul Finset.univ _ 1 fun _ _ ↦
      (totalDegree_sub _ _).trans (max_le (by simp) (by simp))).trans (by simp)
theorem coeff_top_nodalMvPoly (r : Fin m → ℂ) : (nodalMvPoly r).coeff (Finsupp.single 0 m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let P := nodalMvPoly (r ∘ Fin.succ)
    have hnod : nodalMvPoly r = (X 0 - C (r 0)) * P := by
      rw [nodalMvPoly_def, Fin.prod_univ_succ]; rfl
    have hzero : P.coeff (Finsupp.single 0 (m + 1)) = 0 := coeff_eq_zero_of_totalDegree_lt <|
      (totalDegree_nodalMvPoly_le _).trans_lt <| by
        change _ < (Finsupp.single (0 : Fin 1) (m + 1)).sum fun _ n ↦ n
        rw [Finsupp.sum_single_index rfl]; omega
    have hs := (Finsupp.single_add (0 : Fin 1) m 1).symm
    rw [hnod, sub_mul, coeff_sub, mul_comm (X 0) P, ← hs, coeff_mul_X, coeff_C_mul, hs, hzero,
      mul_zero, sub_zero, ih]
theorem evalSpectral_oneDim_of_add (Q : MvPolynomial (Fin 1) ℂ) {l l' : ℕ} (h : l + m = l')
    (α : GradeIdx 1 l) (β : GradeIdx 1 l') :
    evalSpectral Q l l' α β = Q.coeff (Finsupp.single 0 m) := by
  classical
  subst h; rw [Subsingleton.elim α (GradeIdx.oneDimElem l),
    Subsingleton.elim β (GradeIdx.oneDimElem (l + m)), evalSpectral_apply]
  have heq (γ : Fin 1 →₀ ℕ) : (GradeIdx.oneDimElem l).val + γ =
      (GradeIdx.oneDimElem (l + m)).val ↔ γ = Finsupp.single 0 m := by
    simp [Finsupp.ext_iff, Unique.forall_iff, GradeIdx.val_oneDimElem]
  simp_rw [heq, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single 0 m ∈ Q.support <;> simp [hmem, notMem_support_iff.mp]
theorem evalSpectral_nodalMvPoly_of_add {l l' : ℕ} (r : Fin m → ℂ) (h : l + m = l')
    (α : GradeIdx 1 l) (β : GradeIdx 1 l') : evalSpectral (nodalMvPoly r) l l' α β = 1 := by
  rw [evalSpectral_oneDim_of_add (nodalMvPoly r) h, coeff_top_nodalMvPoly]
/-- Disjoint root tuples yield relatively prime 1D nodal polynomials. -/
theorem isRelPrime_nodalMvPoly {p : Fin m₁ → ℂ} {q : Fin m₂ → ℂ} (hdisj : ∀ i j, q j ≠ p i) :
    IsRelPrime (nodalMvPoly p) (nodalMvPoly q) :=
  (IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ⟨-C (p i - q j)⁻¹, C (p i - q j)⁻¹,
    by rw [← map_one (C : ℂ →+* MvPolynomial (Fin 1) ℂ),
         ← inv_mul_cancel₀ (sub_ne_zero.mpr (hdisj i j).symm), map_mul, map_sub]; ring⟩).isRelPrime
/-- Column-node Vandermonde matrix `V_{a,j} = q_j^a` (`main.tex`, lines 1090–1096). -/
def vandermonde1D : Matrix (Fin m₂) (Fin m₂) ℂ := (Matrix.vandermonde q)ᵀ
theorem vandermonde1D_def : vandermonde1D q = (Matrix.vandermonde q)ᵀ := rfl
@[simp, grind =] theorem vandermonde1D_apply (a j : Fin m₂) :
    vandermonde1D q a j = q j ^ (a : ℕ) := rfl
@[simp] theorem transpose_vandermonde1D : (vandermonde1D q)ᵀ = Matrix.vandermonde q :=
  Matrix.transpose_transpose _
theorem det_vandermonde1D_ne_zero_iff {q : Fin m₂ → ℂ} :
    (vandermonde1D q).det ≠ 0 ↔ Function.Injective q := by
  rw [vandermonde1D_def, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
theorem isUnit_det_vandermonde1D {q : Fin m₂ → ℂ} (hq : Function.Injective q) :
    IsUnit (vandermonde1D q).det := Ne.isUnit (det_vandermonde1D_ne_zero_iff.mpr hq)
/-- Diagonal nodal-weight matrix `D = diag_j (∏_{i ≠ j} (q_j - q_i))` (`main.tex`, line 1100). -/
def nodalDiag : Matrix (Fin m₂) (Fin m₂) ℂ :=
  Matrix.diagonal fun j ↦ ∏ i ∈ Finset.univ.erase j, (q j - q i)
theorem nodalDiag_def :
    nodalDiag q = Matrix.diagonal fun j ↦ ∏ i ∈ Finset.univ.erase j, (q j - q i) := rfl
@[simp, grind =] theorem nodalDiag_apply_eq (j : Fin m₂) :
    nodalDiag q j j = ∏ i ∈ Finset.univ.erase j, (q j - q i) := Matrix.diagonal_apply_eq _ j
theorem nodalDiag_apply_ne {j j' : Fin m₂} (h : j ≠ j') : nodalDiag q j j' = 0 :=
  Matrix.diagonal_apply_ne _ h
private theorem nodalDiag_diag_ne_zero {q : Fin m₂ → ℂ} (hq : Function.Injective q) (j : Fin m₂) :
    (∏ i ∈ Finset.univ.erase j, (q j - q i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hi ↦
    sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi).1 (hq h).symm
theorem isUnit_det_nodalDiag {q : Fin m₂ → ℂ} (hq : Function.Injective q) :
    IsUnit (nodalDiag q).det := by
  rw [nodalDiag_def, Matrix.det_diagonal]
  exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun j _ ↦ nodalDiag_diag_ne_zero hq j)
theorem inv_nodalDiag {q : Fin m₂ → ℂ} (hq : Function.Injective q) :
    (nodalDiag q)⁻¹ = Matrix.diagonal fun j ↦ (∏ i ∈ Finset.univ.erase j, (q j - q i))⁻¹ :=
  Matrix.inv_eq_left_inv <| by
    rw [nodalDiag_def, Matrix.diagonal_mul_diagonal]; exact (congrArg Matrix.diagonal
      (funext fun j ↦ inv_mul_cancel₀ (nodalDiag_diag_ne_zero hq j))).trans Matrix.diagonal_one
theorem nodalDiag_inv_mul_vandermonde1D_transpose_apply {q : Fin m₂ → ℂ} (hq : Function.Injective q)
    (j a : Fin m₂) : ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) j a =
      (∏ i ∈ Finset.univ.erase j, (q j - q i))⁻¹ * q j ^ (a : ℕ) := by
  rw [inv_nodalDiag hq, transpose_vandermonde1D, Matrix.diagonal_mul, Matrix.vandermonde_apply]
theorem isUnit_det_nodalDiag_inv_mul_vandermonde1D_transpose {q : Fin m₂ → ℂ}
    (hq : Function.Injective q) : IsUnit (((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ).det) := by
  rw [Matrix.det_mul, Matrix.det_transpose]; exact ((Matrix.isUnit_nonsing_inv_det_iff
    (A := nodalDiag q)).mpr (isUnit_det_nodalDiag hq)).mul (isUnit_det_vandermonde1D hq)
/-- Deleted-factor identity `(∏_{i ≠ j} (x - q_i)) / (∏_i (x - q_i)) = 1 / (x - q_j)` (l. 1114). -/
theorem prod_erase_div_prod_sub_eq_one_div {x : ℂ} (hx : ∀ i, x ≠ q i) (j : Fin m₂) :
    (∏ i ∈ Finset.univ.erase j, (x - q i)) / (∏ i, (x - q i)) = 1 / (x - q j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x - q i) (Finset.mem_univ j),
    mul_comm (x - q j), div_mul_eq_div_div,
    div_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hx i))]
/-- Lagrange partial-fraction identity (`main.tex`, lines 1103–1116). -/
theorem pow_div_nodal_eq_sum_nodalDiag_inv_mul_vandermonde1D {q : Fin m₂ → ℂ}
    (hq : Function.Injective q) {x : ℂ} (hx : ∀ j, x ≠ q j) (a : Fin m₂) :
    x ^ (a : ℕ) / (∏ i, (x - q i)) =
      ∑ j, (1 / (x - q j)) * ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) j a := by
  have heval := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate (s := Finset.univ) (v := q)
    hq.injOn ((by simp : (Polynomial.X ^ (a : ℕ) : Polynomial ℂ).degree < _)))
  rw [Polynomial.eval_pow, Polynomial.eval_X,
    Lagrange.eval_interpolate_not_at_node _ fun j _ ↦ hx j, Lagrange.eval_nodal] at heval
  rw [heval, mul_comm, mul_div_cancel_right₀ _
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hx i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.nodalWeight, Finset.prod_inv_distrib,
    nodalDiag_inv_mul_vandermonde1D_transpose_apply hq, one_div]; ring
end Algebra1D

/-! ### Subsection 2.4: 1D Cauchy transforms, Dirac masses, and right-factor cancellation -/
section BandMatrices1D
variable (u v : MomentFunctional 1) {n : ℕ} (F : ℕ → Fin n → ℂ) (g : ℕ → ℂ) (l₀ m k : ℕ)
/-- Rectangular `m × n` grade-band matrix `(F (l₀ + r) c)_{r < m, c < n}`. -/
def bandMat1D : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun r c ↦ F (l₀ + r.1) c
theorem bandMat1D_def : bandMat1D F l₀ m = Matrix.of fun r c ↦ F (l₀ + r.1) c := rfl
@[simp, grind =] theorem bandMat1D_apply (r : Fin m) (c : Fin n) :
    bandMat1D F l₀ m r c = F (l₀ + r.1) c := rfl
/-- Single-row `1 × n` matrix `(F k c)_{c < n}` indexed by `Unit`. -/
def rowMat1D : Matrix Unit (Fin n) ℂ := Matrix.of fun _ c ↦ F k c
theorem rowMat1D_def : rowMat1D F k = Matrix.of fun _ c ↦ F k c := rfl
@[simp, grind =] theorem rowMat1D_apply (u₀ : Unit) (c : Fin n) : rowMat1D F k u₀ c = F k c := rfl
/-- Scalar 1D `R`-entry `(l, a) ↦ R_{l, a}` for `a : Fin n`. -/
noncomputable abbrev geronimusR1D (l : ℕ) (a : Fin n) : ℂ := geronimusR u v l a.1 default default
theorem geronimusR1D_def (l : ℕ) (a : Fin n) :
    geronimusR1D u v l a = geronimusR u v l a.1 default default := rfl
/-- Bordered `(n + 1) × (n + 1)` matrix `[F (l₀ + r) | g r]`. -/
def borderedMat1D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun r c ↦ Fin.lastCases (g r.1) (fun c' ↦ F (l₀ + r.1) c') c
theorem borderedMat1D_def : borderedMat1D F g l₀ =
    Matrix.of fun r c ↦ Fin.lastCases (g r.1) (fun c' ↦ F (l₀ + r.1) c') c := rfl
@[simp, grind =] theorem borderedMat1D_apply_castSucc (r : Fin (n + 1)) (c : Fin n) :
    borderedMat1D F g l₀ r c.castSucc = F (l₀ + r.1) c := by simp [borderedMat1D_def]
@[simp, grind =] theorem borderedMat1D_apply_last (r : Fin (n + 1)) :
    borderedMat1D F g l₀ r (Fin.last n) = g r.1 := by simp [borderedMat1D_def]
/-- Bordered `(n + 1) × (n + 1)` 1D polynomial matrix `[F (l₀ + r) | P_{l₀ + r}(x)]`. -/
noncomputable abbrev borderedPolyMat1D (x : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  borderedMat1D F (fun r ↦ mvoprEval u (fun _ ↦ x) (l₀ + r) (GradeIdx.oneDimElem (l₀ + r))) l₀
theorem borderedPolyMat1D_def (x : ℂ) : borderedPolyMat1D u F l₀ x = borderedMat1D F
    (fun r ↦ mvoprEval u (fun _ ↦ x) (l₀ + r) (GradeIdx.oneDimElem (l₀ + r))) l₀ := rfl
/-- Bordered `(n + 1) × (n + 1)` 1D norm matrix `[F (l₀ + r) | (H_{l₀}, 0, …, 0)ᵀ]`. -/
noncomputable abbrev borderedNormMat1D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  borderedMat1D F (fun r ↦ if r = 0 then choleskyH u l₀ l₀ default default else 0) l₀
theorem borderedNormMat1D_def : borderedNormMat1D u F l₀ =
    borderedMat1D F (fun r ↦ if r = 0 then choleskyH u l₀ l₀ default default else 0) l₀ := rfl
end BandMatrices1D

section Measure1D
variable (μ : Measure ℝ) {m₂ : ℕ} (q : Fin m₂ → ℂ)
/-- Pushforward of a Borel measure `μ` on `ℝ` to `Fin 1 → ℝ`. -/
noncomputable def liftMeasure1D : Measure (Fin 1 → ℝ) :=
  Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm μ
theorem liftMeasure1D_def :
    liftMeasure1D μ = Measure.map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm μ := rfl
theorem integral_liftMeasure1D (f : (Fin 1 → ℝ) → ℂ) :
    (∫ x, f x ∂liftMeasure1D μ) = ∫ y : ℝ, f (fun _ ↦ y) ∂μ := by
  rw [liftMeasure1D_def, integral_map_equiv]; rfl
theorem integrable_liftMeasure1D_iff (f : (Fin 1 → ℝ) → ℂ) :
    Integrable f (liftMeasure1D μ) ↔ Integrable (fun y : ℝ ↦ f (fun _ ↦ y)) μ := by
  rw [liftMeasure1D_def, integrable_map_equiv]; rfl
/-- Polynomial moment integrability predicate on `liftMeasure1D μ`. -/
abbrev HasAllBorelMoments1D : Prop :=
  ∀ P, Integrable (fun x ↦ eval (realToComplexVec x) P) (liftMeasure1D μ)
theorem hasAllBorelMoments1D_iff : HasAllBorelMoments1D μ ↔
    ∀ P, Integrable (fun x ↦ eval (realToComplexVec x) P) (liftMeasure1D μ) := Iff.rfl
/-- Rational `P / nodalMvPoly q` integrability predicate on `liftMeasure1D μ`. -/
abbrev IsBorelDivIntegrable1D : Prop := ∀ P, Integrable
    (fun x ↦ eval (realToComplexVec x) P / eval (realToComplexVec x) (nodalMvPoly q))
    (liftMeasure1D μ)
theorem isBorelDivIntegrable1D_iff : IsBorelDivIntegrable1D μ q ↔ ∀ P, Integrable
    (fun x ↦ eval (realToComplexVec x) P / eval (realToComplexVec x) (nodalMvPoly q))
    (liftMeasure1D μ) := Iff.rfl
private theorem ae_notMem_zeroLocus_nodalMvPoly {μ : Measure ℝ} {q : Fin m₂ → ℂ}
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j) :
    ∀ᵐ x ∂liftMeasure1D μ, realToComplexVec x ∉ zeroLocus (nodalMvPoly q) := by
  rw [liftMeasure1D_def, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding.ae_map_iff]
  refine hQ₂.mono fun y hy hmem ↦ ?_; rw [mem_zeroLocus_iff, eval_nodalMvPoly,
    Finset.prod_eq_zero_iff] at hmem; obtain ⟨j, _, hj⟩ := hmem; exact hy j (sub_eq_zero.mp hj)
end Measure1D

/-- Cofactor expansion of an `(n + 1) × (n + 1)` matrix with last column `[h₀, 0, …, 0]ᵀ`. -/
theorem det_lastCol_top_only {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h₀ : ℂ)
    (htop : M 0 (Fin.last n) = h₀) (hzero : ∀ i : Fin n, M i.succ (Fin.last n) = 0) :
    M.det = (-1 : ℂ) ^ n * h₀ * (M.submatrix Fin.succ Fin.castSucc).det := by
  rw [Matrix.det_succ_column M (Fin.last n), Fin.sum_univ_succ, Fin.val_zero, Fin.val_last,
    zero_add, htop, Fin.succAbove_zero, Fin.succAbove_last,
    Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, mul_zero, zero_mul], add_zero]
theorem det_borderedNormMat1D {n l₀ : ℕ} (u : MomentFunctional 1) (F : ℕ → Fin n → ℂ) :
    (borderedNormMat1D u F l₀).det =
      (-1 : ℂ) ^ n * choleskyH u l₀ l₀ default default * (bandMat1D F (l₀ + 1) n).det := by
  rw [det_lastCol_top_only _ (choleskyH u l₀ l₀ default default) (by simp) (fun _ ↦ by simp)]
  refine congrArg (_ * ·) (congrArg Matrix.det (Matrix.ext fun r c ↦ ?_))
  simp only [Matrix.submatrix_apply, borderedMat1D_apply_castSucc, bandMat1D_apply, Fin.val_succ]
  exact congrArg (fun m ↦ F m c) (by omega)
private theorem det_borderedNormMat1D_div {n n' l₀ : ℕ} (u : MomentFunctional 1)
    (F : ℕ → Fin n → ℂ) (hn : n = n') :
    (borderedNormMat1D u F l₀).det / (bandMat1D F l₀ n).det = (-1 : ℂ) ^ n' *
      ((bandMat1D F (l₀ + 1) n).det / (bandMat1D F l₀ n).det) *
      choleskyH u l₀ l₀ default default := by
  refine (congrArg (· / _) (det_borderedNormMat1D u F)).trans ?_; subst hn; ring
private theorem mul_right_inv_cancel {n : ℕ} {T A : Matrix (Fin n) (Fin n) ℂ}
    (C : Matrix Unit (Fin n) ℂ) (hT : IsUnit T.det) : (C * T) * (A * T)⁻¹ = C * A⁻¹ := by
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc C T T⁻¹,
    Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
private def finSuccSumUnitEquiv (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit :=
  ⟨Fin.lastCases (Sum.inr ()) Sum.inl, Sum.elim Fin.castSucc fun _ ↦ Fin.last n,
   fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
   fun | Sum.inl _ => by simp | Sum.inr () => by simp⟩
private theorem det_ne_zero_of_band_mul {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {n : ℕ}
    (eRow eCol : Fin n ≃ Idx) {M : Matrix Idx Idx ℂ} {A T : Matrix (Fin n) (Fin n) ℂ}
    (hSub : M.submatrix eRow eCol = A * T) (hA : A.det ≠ 0) (hT : IsUnit T.det) : M.det ≠ 0 := by
  let N := M.submatrix eRow eCol
  have hN : IsUnit N.det := by dsimp [N]; rw [hSub, Matrix.det_mul]; exact (Ne.isUnit hA).mul hT
  have hM : N.submatrix eRow.symm eCol.symm = M := Matrix.ext fun _ _ ↦ by simp [N]
  have hmul : M * N⁻¹.submatrix eCol.symm eRow.symm = 1 := by
    rw [← hM, Matrix.submatrix_mul_equiv N N⁻¹ eRow.symm eCol.symm eRow.symm,
      Matrix.mul_nonsing_inv N hN, Matrix.submatrix_one_equiv]
  exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
private theorem quasiDetLast_1d_entry {Idx p : Type*} [Fintype Idx] [DecidableEq Idx]
    {n l₀ l_top : ℕ} (F : ℕ → Fin n → ℂ) (g : ℕ → ℂ) (eRow eCol : Fin n ≃ Idx) (ep : Unit ≃ p)
    (R_sub : Matrix Idx Idx ℂ) (R_row : Matrix (GradeIdx 1 l_top) Idx ℂ) (B : Matrix Idx p ℂ)
    (D_b : Matrix (GradeIdx 1 l_top) p ℂ) (T : Matrix (Fin n) (Fin n) ℂ) (hT : IsUnit T.det)
    (hSub : R_sub.submatrix eRow eCol = bandMat1D F l₀ n * T)
    (hRow : R_row.submatrix (unitEquivGradeIdx1D l_top) eCol = rowMat1D F (l₀ + n) * T)
    (hdet : (bandMat1D F l₀ n).det ≠ 0) (hB : ∀ r : Fin n, B (eRow r) (ep ()) = g r.1)
    (hD : D_b default (ep ()) = g n) : quasiDetLast R_sub B R_row D_b default (ep ()) =
      (borderedMat1D F g l₀).det / (bandMat1D F l₀ n).det := by
  let eu := unitEquivGradeIdx1D l_top
  have hsub : quasiDetLast (R_sub.submatrix eRow eCol) (B.submatrix eRow ep)
      (R_row.submatrix eu eCol) (D_b.submatrix eu ep) =
      (quasiDetLast R_sub B R_row D_b).submatrix eu ep := by
    rw [quasiDetLast_eq_sub_mul, quasiDetLast_eq_sub_mul, Matrix.inv_submatrix_equiv,
      Matrix.submatrix_mul_equiv R_row _ eu eCol eRow,
      Matrix.submatrix_mul_equiv (R_row * _) B eu eRow ep]; rfl
  have h1 := congrArg (fun N ↦ N () ()) hsub.symm
  rw [hSub, hRow, quasiDetLast_mul_right_inv _ T _ _ _ hT,
    quasiDetLast_unit_eq_det_div _ _ _ _ hdet,
    ← Matrix.det_submatrix_equiv_self (finSuccSumUnitEquiv n)] at h1
  refine h1.trans (congrArg (· / _) (congrArg Matrix.det (Matrix.ext fun r c ↦ ?_)))
  refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) c
  · simpa [finSuccSumUnitEquiv, eu, unitEquivGradeIdx1D] using hD
  · simp [finSuccSumUnitEquiv]
  · simpa [finSuccSumUnitEquiv] using hB r'
  · simp [finSuccSumUnitEquiv]

private noncomputable def finEquivHalfBandIdx1D {a b n : ℕ} (h : a + n = b) :
    Fin n ≃ HalfBandIdx 1 a b :=
  ⟨fun r ↦ ⟨⟨⟨a + r.1, by omega⟩, GradeIdx.oneDimElem (a + r.1)⟩, Nat.le_add_right a r.1⟩,
   fun ⟨⟨⟨m, _⟩, _⟩, _⟩ ↦ ⟨m - a, by omega⟩, fun _ ↦ Fin.ext (by dsimp only; omega),
   fun ⟨⟨⟨_, _⟩, α⟩, ha⟩ ↦ let hm_eq := Nat.add_sub_of_le ha
     Subtype.ext <| Sigma.ext (Fin.ext hm_eq) (oneDim_heq hm_eq _ α)⟩
/-- Equivalence identifying `Fin m₂` with `BandIdx 1 (k - m₂) (k - 1)` for `1 ≤ m₂ ≤ k`. -/
noncomputable def finEquivBandIdx1D {m₂ k : ℕ} (hm₂ : 1 ≤ m₂) (hm₂k : m₂ ≤ k) :
    Fin m₂ ≃ BandIdx 1 (k - m₂) (k - 1) :=
  ⟨fun r ↦ ⟨⟨k - m₂ + r.1, by omega, by omega⟩, GradeIdx.oneDimElem (k - m₂ + r.1)⟩,
   fun ⟨⟨m, _⟩, _⟩ ↦ ⟨m - (k - m₂), by omega⟩, fun _ ↦ Fin.ext (by dsimp only; omega),
   fun ⟨⟨m, hm⟩, α⟩ ↦ let h := hm.1; let _ := hm.2
     Sigma.ext (Subtype.ext (by dsimp only; omega)) (oneDim_heq (by dsimp only; omega) _ α)⟩
theorem finEquivBandIdx1D_apply {m₂ k : ℕ} (hm₂ : 1 ≤ m₂) (hm₂k : m₂ ≤ k) (r : Fin m₂) :
    finEquivBandIdx1D hm₂ hm₂k r =
      ⟨⟨k - m₂ + r.1, by omega, by omega⟩, GradeIdx.oneDimElem (k - m₂ + r.1)⟩ := rfl
/-- Canonical 1D Geronimus index selection `{0, 1, …, m₂ - 1}` (`main.tex`, line 1082). -/
noncomputable def geronimusIdx1D {m₂ k : ℕ} (hm₂ : 1 ≤ m₂) (hm₂k : m₂ ≤ k) :
    BandIdx 1 (k - m₂) (k - 1) → TruncIdx 1 k := fun i ↦
  let a := (finEquivBandIdx1D hm₂ hm₂k).symm i
  ⟨⟨a.1, lt_of_lt_of_le a.2 hm₂k⟩, GradeIdx.oneDimElem a.1⟩
theorem geronimusIdx1D_def {m₂ k : ℕ} (hm₂ : 1 ≤ m₂) (hm₂k : m₂ ≤ k)
    (i : BandIdx 1 (k - m₂) (k - 1)) : geronimusIdx1D hm₂ hm₂k i =
      ⟨⟨((finEquivBandIdx1D hm₂ hm₂k).symm i).1,
        lt_of_lt_of_le ((finEquivBandIdx1D hm₂ hm₂k).symm i).2 hm₂k⟩,
        GradeIdx.oneDimElem ((finEquivBandIdx1D hm₂ hm₂k).symm i).1⟩ := rfl
@[simp, grind =] theorem geronimusIdx1D_grade {m₂ k : ℕ} (hm₂ : 1 ≤ m₂) (hm₂k : m₂ ≤ k)
    (r : Fin m₂) : (geronimusIdx1D hm₂ hm₂k (finEquivBandIdx1D hm₂ hm₂k r)).grade.1 = r.1 := by
  change ((finEquivBandIdx1D hm₂ hm₂k).symm (finEquivBandIdx1D hm₂ hm₂k r)).1 = r.1; simp

section Geronimus1D
variable (u : MomentFunctional 1) (μ : Measure ℝ) {m₂ k : ℕ} (q ζ ξ : Fin m₂ → ℂ)
/-- 1D Cauchy transform `C_k(z) := ∫ P_k(y) / (y - z) dμ(y)` (`main.tex`, line 1085). -/
noncomputable def cauchyTransform1D (l : ℕ) (z : ℂ) : ℂ :=
  ∫ y : ℝ, mvoprEval u (fun _ ↦ (y : ℂ)) l (GradeIdx.oneDimElem l) / ((y : ℂ) - z) ∂μ
theorem cauchyTransform1D_def (l : ℕ) (z : ℂ) : cauchyTransform1D u μ l z =
    ∫ y : ℝ, mvoprEval u (fun _ ↦ (y : ℂ)) l (GradeIdx.oneDimElem l) / ((y : ℂ) - z) ∂μ := rfl
private theorem integrable_cauchy_of_borelDiv (hdiv : IsBorelDivIntegrable1D μ q)
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j) (l : ℕ) (j : Fin m₂) : Integrable (fun y : ℝ ↦
      mvoprEval u (fun _ ↦ (y : ℂ)) l (GradeIdx.oneDimElem l) / ((y : ℂ) - q j)) μ := by
  refine ((integrable_liftMeasure1D_iff μ _).mp (hdiv (mvoprPoly u l (GradeIdx.oneDimElem l) *
    ∏ i ∈ Finset.univ.erase j, (X 0 - C (q i))))).congr (hQ₂.mono fun y hy ↦ ?_)
  change (eval (fun _ ↦ (y : ℂ)) (mvoprPoly u l (GradeIdx.oneDimElem l) *
      ∏ i ∈ Finset.univ.erase j, (X 0 - C (q i)))) / eval (fun _ ↦ (y : ℂ)) (nodalMvPoly q) = _
  rw [map_mul, eval_nodalMvPoly, ← mvoprEval_apply, map_prod]; simp only [map_sub, eval_X, eval_C]
  rw [mul_div_assoc, prod_erase_div_prod_sub_eq_one_div q hy j, mul_one_div]
/-- Cauchy partial-fraction representation `\label{eq:R_Cauchy}` (`main.tex`, lines 1103–1133). -/
theorem geronimusR_borel_eq_cauchy_mul_nodalDiag_inv_vandermonde {q : Fin m₂ → ℂ}
    (hq : Function.Injective q) (hdiv : IsBorelDivIntegrable1D μ q)
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j) :
    let uDiv := borelDivFunctional (liftMeasure1D μ) (nodalMvPoly q) hdiv
    let C_fn := fun l j ↦ cauchyTransform1D u μ l (q j)
    (∀ l a, geronimusR1D u uDiv l a = ∑ j, C_fn l j * ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) j a) ∧
      (∀ l, rowMat1D (geronimusR1D u uDiv) l =
        rowMat1D C_fn l * (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) ∧
      ∀ l₀ n, bandMat1D (geronimusR1D u uDiv) l₀ n =
        bandMat1D C_fn l₀ n * (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ := by
  have hentry (l : ℕ) (a : Fin m₂) :
      geronimusR1D u (borelDivFunctional (liftMeasure1D μ) (nodalMvPoly q) hdiv) l a =
        ∑ j, cauchyTransform1D u μ l (q j) * ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) j a := by
    rw [geronimusR1D_def, geronimusR_apply, borelDivFunctional_apply, integral_liftMeasure1D]
    refine (integral_congr_ae (g := fun y : ℝ ↦ ∑ j,
        (mvoprEval u (fun _ ↦ (y : ℂ)) l (GradeIdx.oneDimElem l) / ((y : ℂ) - q j)) *
          ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) j a) (hQ₂.mono fun y hy ↦ ?_)).trans ?_
    · change eval (fun _ ↦ (y : ℂ)) (mvoprPoly u l default * monomialPolyVec 1 a.1 default) /
          eval (fun _ ↦ (y : ℂ)) (nodalMvPoly q) = _
      rw [map_mul, monomialPolyVec_oneDim, map_pow, eval_X, eval_nodalMvPoly, ← mvoprEval_apply,
        mvoprEval_oneDim_congr rfl rfl default, mul_div_assoc,
        pow_div_nodal_eq_sum_nodalDiag_inv_mul_vandermonde1D hq hy a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_one_div]
    · rw [integral_finsetSum _ fun j _ ↦
        (integrable_cauchy_of_borelDiv u μ q hdiv hQ₂ l j).mul_const _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, cauchyTransform1D_def]
  exact ⟨hentry, fun l ↦ Matrix.ext fun ⟨⟩ a ↦
      (hentry l a).trans (by rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl),
    fun l₀ n ↦ Matrix.ext fun r a ↦
      (hentry (l₀ + r.1) a).trans (by rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl)⟩
/-- Simple-root 1D Dirac mass functional `∑_j ζ_j δ(x - q_j)` (`\eqref{eq:nu}`, `d_i = 1`). -/
noncomputable def simpleDirac1DFunctional : MomentFunctional 1 :=
  diracDeriv1DFunctional q (fun _ ↦ 1) (fun j _ ↦ ζ j)
theorem simpleDirac1DFunctional_def :
    simpleDirac1DFunctional q ζ = diracDeriv1DFunctional q (fun _ ↦ 1) (fun j _ ↦ ζ j) := rfl
@[simp, grind =] theorem simpleDirac1DFunctional_apply (P : MvPolynomial (Fin 1) ℂ) :
    simpleDirac1DFunctional q ζ P = ∑ j, ζ j * eval (fun _ ↦ q j) P := by
  rw [simpleDirac1DFunctional_def, diracDeriv1DFunctional_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, partialDerivPoly_single,
      Function.iterate_zero_apply]
theorem polyMulFunctional_nodalMvPoly_simpleDirac1DFunctional :
    polyMulFunctional (nodalMvPoly q) (simpleDirac1DFunctional q ζ) = 0 :=
  polyMulFunctional_diracDeriv1DFunctional (c := 1) (by simp [nodalMvPoly_def]) _
/-- Rescaled Geronimus mass weights `ξ_j := ζ_j ∏_{i ≠ j} (q_j - q_i)` (`main.tex`, line 1157). -/
def geronimusXi : Fin m₂ → ℂ := fun j ↦ ζ j * ∏ i ∈ Finset.univ.erase j, (q j - q i)
theorem geronimusXi_def :
    geronimusXi q ζ = fun j ↦ ζ j * ∏ i ∈ Finset.univ.erase j, (q j - q i) := rfl
@[simp, grind =] theorem geronimusXi_apply (j : Fin m₂) :
    geronimusXi q ζ j = ζ j * ∏ i ∈ Finset.univ.erase j, (q j - q i) := rfl
/-- Discrete Dirac `θ` factorizations `θ = P(q) ζ Vᵀ = P(q) ξ D⁻¹ Vᵀ` (lines 1138–1157). -/
theorem geronimusR_simpleDirac_eq_poly_mul_vandermonde :
    let v := simpleDirac1DFunctional q ζ
    let P_fn := fun l j ↦ mvoprEval u (fun _ ↦ q j) l (GradeIdx.oneDimElem l)
    (∀ l (a : Fin m₂), geronimusR1D u v l a = ∑ j, P_fn l j * ζ j * q j ^ (a : ℕ)) ∧
      (∀ l₀ n, bandMat1D (geronimusR1D u v) l₀ n =
        bandMat1D P_fn l₀ n * Matrix.diagonal ζ * (vandermonde1D q)ᵀ) ∧
      (Function.Injective q → ∀ l₀ n, bandMat1D (geronimusR1D u v) l₀ n =
        bandMat1D P_fn l₀ n * Matrix.diagonal (geronimusXi q ζ) *
          (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) := by
  have hentry (l : ℕ) (a : Fin m₂) : geronimusR1D u (simpleDirac1DFunctional q ζ) l a =
      ∑ j, mvoprEval u (fun _ ↦ q j) l (GradeIdx.oneDimElem l) * ζ j * q j ^ (a : ℕ) := by
    rw [geronimusR1D_def, geronimusR_apply, simpleDirac1DFunctional_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, ← mvoprEval_apply, mvoprEval_oneDim_congr rfl rfl default, monomialPolyVec_oneDim,
      map_pow, eval_X]; ring
  have hblk (l₀ n : ℕ) : bandMat1D (geronimusR1D u (simpleDirac1DFunctional q ζ)) l₀ n =
      bandMat1D (fun l j ↦ mvoprEval u (fun _ ↦ q j) l (GradeIdx.oneDimElem l)) l₀ n *
        Matrix.diagonal ζ * (vandermonde1D q)ᵀ := Matrix.ext fun r a ↦
    (hentry (l₀ + r.1) a).trans <| by
      rw [Matrix.mul_assoc, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [bandMat1D_apply, Matrix.diagonal_mul, transpose_vandermonde1D, Matrix.vandermonde_apply,
          mul_assoc]
  refine ⟨hentry, hblk, fun hq l₀ n ↦ ?_⟩
  have hdiag : Matrix.diagonal (geronimusXi q ζ) * (nodalDiag q)⁻¹ = Matrix.diagonal ζ := by
    rw [inv_nodalDiag hq, Matrix.diagonal_mul_diagonal]; exact congrArg Matrix.diagonal (funext
      fun j ↦ by
        rw [geronimusXi_apply, mul_assoc, mul_inv_cancel₀ (nodalDiag_diag_ne_zero hq j), mul_one])
  rw [hblk l₀ n, ← hdiag]; simp [Matrix.mul_assoc]
/-- Combined 1D Geronimus function `φ_l(z, ξ₀) := C_l(z) + ξ₀ P_l(z)` (`main.tex`, line 1158). -/
noncomputable def geronimusPhi (l : ℕ) (z ξ₀ : ℂ) : ℂ :=
  cauchyTransform1D u μ l z + ξ₀ * mvoprEval u (fun _ ↦ z) l (GradeIdx.oneDimElem l)
theorem geronimusPhi_def (l : ℕ) (z ξ₀ : ℂ) : geronimusPhi u μ l z ξ₀ =
    cauchyTransform1D u μ l z + ξ₀ * mvoprEval u (fun _ ↦ z) l (GradeIdx.oneDimElem l) := rfl
/-- Node-indexed Geronimus entry `(l, j) ↦ φ_l(q_j, ξ_j)`. -/
noncomputable abbrev geronimusPhiFun (l : ℕ) (j : Fin m₂) : ℂ := geronimusPhi u μ l (q j) (ξ j)
theorem geronimusPhiFun_def :
    geronimusPhiFun u μ q ξ = fun l j ↦ geronimusPhi u μ l (q j) (ξ j) := rfl
/-- 1D Borel moment functional `u` induced by `μ` on `ℝ`. -/
noncomputable abbrev borel1DFunctional (hμ : HasAllBorelMoments1D μ) : MomentFunctional 1 :=
  borelMomentFunctional (liftMeasure1D μ) hμ
theorem borel1DFunctional_def (hμ : HasAllBorelMoments1D μ) :
    borel1DFunctional μ hμ = borelMomentFunctional (liftMeasure1D μ) hμ := rfl
theorem borel1DFunctional_apply (hμ : HasAllBorelMoments1D μ) (P : MvPolynomial (Fin 1) ℂ) :
    borel1DFunctional μ hμ P = ∫ y : ℝ, eval (fun _ ↦ (y : ℂ)) P ∂μ := by
  rw [borel1DFunctional_def, borelMomentFunctional_apply, integral_liftMeasure1D]; rfl
/-- 1D Geronimus perturbed functional `ǔ = u / Q₂ + ∑_j ζ_j δ(x - q_j)`. -/
noncomputable abbrev geronimus1DFunctional (hdiv : IsBorelDivIntegrable1D μ q) :
    MomentFunctional 1 :=
  borelDivFunctional (liftMeasure1D μ) (nodalMvPoly q) hdiv + simpleDirac1DFunctional q ζ
theorem geronimus1DFunctional_def (hdiv : IsBorelDivIntegrable1D μ q) :
    geronimus1DFunctional μ q ζ hdiv =
      borelDivFunctional (liftMeasure1D μ) (nodalMvPoly q) hdiv + simpleDirac1DFunctional q ζ := rfl
theorem geronimusR_borel_add_dirac_entry {q : Fin m₂ → ℂ} (ζ : Fin m₂ → ℂ)
    (hq : Function.Injective q) (hdiv : IsBorelDivIntegrable1D μ q)
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j) (l : ℕ) (a : Fin m₂) :
    geronimusR u (geronimus1DFunctional μ q ζ hdiv) l a.1 default default =
      ∑ j, geronimusPhi u μ l (q j) (geronimusXi q ζ j) *
        ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) j a := by
  have hc := (geronimusR_borel_eq_cauchy_mul_nodalDiag_inv_vandermonde u μ hq hdiv hQ₂).1 l a
  have hd := (geronimusR_simpleDirac_eq_poly_mul_vandermonde u q ζ).1 l a
  rw [geronimusR_add_right, GradedBlockMat.add_apply, Matrix.add_apply, ← geronimusR1D_def,
    ← geronimusR1D_def, hc, hd, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [geronimusPhi_def, geronimusXi_apply, nodalDiag_inv_mul_vandermonde1D_transpose_apply hq,
    add_mul]; congr 1
  calc mvoprEval u (fun _ ↦ q j) l (GradeIdx.oneDimElem l) * ζ j * q j ^ (a : ℕ)
      = mvoprEval u (fun _ ↦ q j) l (GradeIdx.oneDimElem l) * ζ j *
          ((∏ i ∈ Finset.univ.erase j, (q j - q i)) *
          (∏ i ∈ Finset.univ.erase j, (q j - q i))⁻¹) * q j ^ (a : ℕ) := by
        rw [mul_inv_cancel₀ (nodalDiag_diag_ne_zero hq j), mul_one]
    _ = _ := by ring
/-- Factorizations `R^{[M_k]} = Φ D⁻¹ Vᵀ` and `R_{M_k} = φ_k D⁻¹ Vᵀ` (lines 1162–1173). -/
theorem geronimusRSub_1d_eq_phi_mul {q : Fin m₂ → ℂ} (ζ : Fin m₂ → ℂ) (hq : Function.Injective q)
    (hdiv : IsBorelDivIntegrable1D μ q) (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j)
    (hm₂ : 1 ≤ m₂) (hm₂k : m₂ ≤ k) :
    let uCheck := geronimus1DFunctional μ q ζ hdiv; let e := finEquivBandIdx1D hm₂ hm₂k
    let M := geronimusIdx1D hm₂ hm₂k; let F := geronimusPhiFun u μ q (geronimusXi q ζ)
    (geronimusRSub u uCheck m₂ k M).submatrix e e =
        bandMat1D F (k - m₂) m₂ * ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) ∧
      (geronimusRRow u uCheck m₂ k M).submatrix (fun _ : Unit ↦ default) e =
        rowMat1D F k * ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) :=
  ⟨Matrix.ext fun _ a ↦ (geronimusRSub_apply _ _ _ _ _ _ _).trans <|
    (blockMat1D_congr (geronimusR u _) rfl (geronimusIdx1D_grade hm₂ hm₂k a) _ _).trans
    (geronimusR_borel_add_dirac_entry u μ ζ hq hdiv hQ₂ _ a),
   Matrix.ext fun ⟨⟩ a ↦ (geronimusRRow_apply _ _ _ _ _ _ _).trans <|
    (blockMat1D_congr (geronimusR u _) rfl (geronimusIdx1D_grade hm₂ hm₂k a) _ _).trans
    (geronimusR_borel_add_dirac_entry u μ ζ hq hdiv hQ₂ _ a)⟩
/-- Right-factor cancellation `(φ_k D⁻¹ Vᵀ)(Φ D⁻¹ Vᵀ)⁻¹ = φ_k Φ⁻¹` and quasideterminant
invariance (`main.tex`, lines 1176–1182). -/
theorem geronimus_1d_right_factor_cancel {q : Fin m₂ → ℂ} (hq : Function.Injective q)
    (Φ : Matrix (Fin m₂) (Fin m₂) ℂ) (φ_k : Matrix Unit (Fin m₂) ℂ)
    (B : Matrix (Fin m₂) Unit ℂ) (D_blk : Matrix Unit Unit ℂ) :
    let T := (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ
    (φ_k * T) * (Φ * T)⁻¹ = φ_k * Φ⁻¹ ∧
      quasiDetLast (Φ * T) B (φ_k * T) D_blk = quasiDetLast Φ B φ_k D_blk :=
  let hT := isUnit_det_nodalDiag_inv_mul_vandermonde1D_transpose hq
  ⟨mul_right_inv_cancel φ_k hT, quasiDetLast_mul_right_inv Φ _ B φ_k D_blk hT⟩
/-- Classical 1D Geronimus determinant-ratio formulas (`main.tex`, Subsection 2.4, lines 1184–1219;
repaired sign `(-1 : ℂ) ^ m₂` on line 1210). -/
theorem geronimus_1d_det_ratios {q : Fin m₂ → ℂ} (ζ : Fin m₂ → ℂ) (hq : Function.Injective q)
    (hμ : HasAllBorelMoments1D μ) (hdiv : IsBorelDivIntegrable1D μ q)
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j)
    (hu : IsQuasiDefiniteFunctional (borel1DFunctional μ hμ))
    (huCheck : IsQuasiDefiniteFunctional (geronimus1DFunctional μ q ζ hdiv)) (hm₂k : m₂ ≤ k)
    (hdet : (bandMat1D (geronimusPhiFun (borel1DFunctional μ hμ) μ q (geronimusXi q ζ))
      (k - m₂) m₂).det ≠ 0) :
    let u₀ := borel1DFunctional μ hμ; let uCheck := geronimus1DFunctional μ q ζ hdiv
    let F := geronimusPhiFun u₀ μ q (geronimusXi q ζ)
    IsGeronimusTransform (nodalMvPoly q) u₀ uCheck ∧
      (∀ x : ℂ, mvoprEval uCheck (fun _ ↦ x) k default =
        (borderedPolyMat1D u₀ F (k - m₂) x).det / (bandMat1D F (k - m₂) m₂).det) ∧
      choleskyH uCheck k k default default =
        (borderedNormMat1D u₀ F (k - m₂)).det / (bandMat1D F (k - m₂) m₂).det ∧
      choleskyH uCheck k k default default = (-1 : ℂ) ^ m₂ *
        ((bandMat1D F (k - m₂ + 1) m₂).det / (bandMat1D F (k - m₂) m₂).det) *
        choleskyH u₀ (k - m₂) (k - m₂) default default := by
  let u₀ := borel1DFunctional μ hμ; let uCheck := geronimus1DFunctional μ q ζ hdiv
  let F := geronimusPhiFun u₀ μ q (geronimusXi q ζ)
  have hN_eq := det_borderedNormMat1D_div (l₀ := k - m₂) u₀ F rfl
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · have hu_eq : geronimus1DFunctional μ q ζ hdiv = borel1DFunctional μ hμ := LinearMap.ext fun P ↦
      by simp [geronimus1DFunctional_def, borel1DFunctional_def, borelDivFunctional_apply,
           borelMomentFunctional_apply]
    have hH0 : choleskyH uCheck k k default default =
        (borderedNormMat1D u₀ F (k - 0)).det / (bandMat1D F (k - 0) 0).det :=
      (congrArg (fun w ↦ choleskyH w k k default default) hu_eq).trans <|
        (hN_eq.trans (by rw [Matrix.det_fin_zero, Matrix.det_fin_zero]; simp [u₀])).symm
    refine ⟨by rw [isGeronimusTransform_iff, hu_eq, nodalMvPoly_zero]; ext P; simp,
      fun x ↦ (congrArg (fun w ↦ mvoprEval w (fun _ ↦ x) k default) hu_eq).trans <|
        ((congrArg₂ (· / ·) ((Matrix.det_fin_one _).trans <|
          (borderedMat1D_apply_last F _ (k - 0) 0).trans
          (mvoprEval_oneDim_congr rfl (by omega) _)) Matrix.det_fin_zero).trans (div_one _)).symm,
      hH0, hH0.trans hN_eq⟩
  · let e := finEquivBandIdx1D hm₂ hm₂k; let M := geronimusIdx1D hm₂ hm₂k
    let T := (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ
    have hG : IsGeronimusTransform (nodalMvPoly q) u₀ uCheck :=
      (isGeronimusTransform_iff_exists_ker (isGeronimusTransform_borelDivFunctional
        (liftMeasure1D μ) (nodalMvPoly q) hμ hdiv (ae_notMem_zeroLocus_nodalMvPoly hQ₂)) _).mpr
        ⟨_, polyMulFunctional_nodalMvPoly_simpleDirac1DFunctional q ζ, rfl⟩
    have hdeg := totalDegree_nodalMvPoly_le q
    have hT := isUnit_det_nodalDiag_inv_mul_vandermonde1D_transpose hq
    obtain ⟨hSub, hRow₀⟩ := geronimusRSub_1d_eq_phi_mul u₀ μ ζ hq hdiv hQ₂ hm₂ hm₂k
    have hRow : (geronimusRRow u₀ uCheck m₂ k M).submatrix (unitEquivGradeIdx1D k) e =
        rowMat1D F (k - m₂ + m₂) * T :=
      hRow₀.trans (congrArg (· * T) (Matrix.ext fun ⟨⟩ _ ↦ by simp [F, Nat.sub_add_cancel hm₂k]))
    have hpoised : IsPoisedGeronimus u₀ uCheck m₂ k M := by
      rw [isPoisedGeronimus_iff]; exact det_ne_zero_of_band_mul e e hSub hdet hT
    have hband := mvopr_and_choleskyH_geronimus_band hG hu huCheck hdeg (le_trans hm₂ hm₂k) hpoised
    have hHband := choleskyH_mul_evalSpectral_geronimus_band hG hu huCheck hm₂ hdeg hm₂k hpoised
    have hpoly (x : ℂ) : mvoprEval uCheck (fun _ ↦ x) k default =
        (borderedPolyMat1D u₀ F (k - m₂) x).det / (bandMat1D F (k - m₂) m₂).det :=
      (congrArg (fun N ↦ N default ()) (hband.2.1 (fun _ ↦ x))).trans <|
        quasiDetLast_1d_entry (l₀ := k - m₂) F
          (fun m ↦ mvoprEval u₀ (fun _ ↦ x) (k - m₂ + m) (GradeIdx.oneDimElem (k - m₂ + m)))
          e e (Equiv.refl Unit) _ _ _ _ T hT hSub hRow hdet
          (fun r ↦ mvoprEval_oneDim_congr rfl rfl (e r).2)
          (mvoprEval_oneDim_congr rfl (Nat.sub_add_cancel hm₂k).symm default)
    have hH : choleskyH uCheck k k default default =
        (borderedNormMat1D u₀ F (k - m₂)).det / (bandMat1D F (k - m₂) m₂).det := by
      have hHe := congrArg (fun N ↦ N default default) hHband
      rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply,
        evalSpectral_nodalMvPoly_of_add q (Nat.sub_add_cancel hm₂k), mul_one] at hHe
      exact hHe.trans <| quasiDetLast_1d_entry (l₀ := k - m₂) F
        (fun m ↦ if m = 0 then choleskyH u₀ (k - m₂) (k - m₂) default default else 0)
        e e (unitEquivGradeIdx1D (k - m₂)) _ _ _ _ T hT hSub hRow hdet
        (fun _ ↦ choleskyH_band_1d u₀ rfl _ _) (by simp [show m₂ ≠ 0 by omega])
    exact ⟨hG, hpoly, hH, hH.trans hN_eq⟩
end Geronimus1D

/-! ### Subsection 3.3: 1D Christoffel–Geronimus–Uvarov (CGU) determinant-ratio formulas -/
section CGU1D
variable (u : MomentFunctional 1) (μ : Measure ℝ) {m₁ m₂ k : ℕ}
  (p : Fin m₁ → ℂ) (q ζ ξ : Fin m₂ → ℂ)
/-- Divided Dirac weights `ζ_j / Q₁(q_j)` representing `v / Q₁` (`main.tex`, line 1662). -/
noncomputable def cguDivZeta : Fin m₂ → ℂ := fun j ↦ ζ j / eval (fun _ ↦ q j) (nodalMvPoly p)
theorem cguDivZeta_def : cguDivZeta p q ζ = fun j ↦ ζ j / eval (fun _ ↦ q j) (nodalMvPoly p) := rfl
@[simp, grind =] theorem cguDivZeta_apply (j : Fin m₂) :
    cguDivZeta p q ζ j = ζ j / (∏ i, (q j - p i)) := by simp [cguDivZeta_def]
/-- Rescaled 1D CGU weights `ξ_j := (ζ_j / Q₁(q_j)) ∏_{i ≠ j} (q_j - q_i)` (line 1662). -/
noncomputable def cguXi : Fin m₂ → ℂ := geronimusXi q (cguDivZeta p q ζ)
theorem cguXi_def : cguXi p q ζ = geronimusXi q (cguDivZeta p q ζ) := rfl
@[simp, grind =] theorem cguXi_apply (j : Fin m₂) :
    cguXi p q ζ j = (ζ j / (∏ i, (q j - p i))) * ∏ i ∈ Finset.univ.erase j, (q j - q i) := by
  simp [cguXi_def, geronimusXi_apply]
theorem isGeronimusTransform_Q₁_simpleDirac {p : Fin m₁ → ℂ} {q : Fin m₂ → ℂ} (ζ : Fin m₂ → ℂ)
    (hdisj : ∀ i j, q j ≠ p i) : IsGeronimusTransform (nodalMvPoly p) (simpleDirac1DFunctional q ζ)
      (simpleDirac1DFunctional q (cguDivZeta p q ζ)) := by
  rw [isGeronimusTransform_iff]; refine LinearMap.ext fun P ↦ ?_
  rw [polyMulFunctional_apply, simpleDirac1DFunctional_apply, simpleDirac1DFunctional_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [cguDivZeta_apply, map_mul, eval_nodalMvPoly, div_mul_eq_mul_div, mul_left_comm,
      mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hdisj i j))]
/-- Subsection 3.3 `ρ` and `θ` matrix factorizations (`main.tex`, lines 1614–1663). -/
theorem cgu_1d_rho_and_theta_blocks (k : ℕ) {q : Fin m₂ → ℂ} (ζ : Fin m₂ → ℂ)
    (hq : Function.Injective q) (hdiv : IsBorelDivIntegrable1D μ q)
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j) :
    let uDiv := borelDivFunctional (liftMeasure1D μ) (nodalMvPoly q) hdiv
    let vDiv := simpleDirac1DFunctional q (cguDivZeta p q ζ)
    let C_fn := fun l j ↦ cauchyTransform1D u μ l (q j)
    let P_fn := fun l j ↦ mvoprEval u (fun _ ↦ q j) l (GradeIdx.oneDimElem l)
    bandMat1D (geronimusR1D u uDiv) (k - m₂) (m₂ + m₁) =
        bandMat1D C_fn (k - m₂) (m₂ + m₁) * (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ ∧
      rowMat1D (geronimusR1D u uDiv) (k + m₁) =
        rowMat1D C_fn (k + m₁) * (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ ∧
      ∀ l₀ n, bandMat1D (geronimusR1D u vDiv) l₀ n = bandMat1D P_fn l₀ n *
        Matrix.diagonal (cguXi p q ζ) * (nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ :=
  ⟨(geronimusR_borel_eq_cauchy_mul_nodalDiag_inv_vandermonde u μ hq hdiv hQ₂).2.2 _ _,
   (geronimusR_borel_eq_cauchy_mul_nodalDiag_inv_vandermonde u μ hq hdiv hQ₂).2.1 _,
   (geronimusR_simpleDirac_eq_poly_mul_vandermonde u q (cguDivZeta p q ζ)).2.2 hq⟩
/-- Column entry `[φ_l(q_1, ξ_1), …, φ_l(q_{m₂}, ξ_{m₂}), P_l(p_1), …, P_l(p_{m₁})]_c`. -/
noncomputable def cguColEntry1D (l : ℕ) (c : Fin (m₂ + m₁)) : ℂ :=
  (finSumFinEquiv.symm c).elim (fun j ↦ geronimusPhi u μ l (q j) (ξ j))
    (fun i ↦ mvoprEval u (fun _ ↦ p i) l (GradeIdx.oneDimElem l))
theorem cguColEntry1D_def (l : ℕ) (c : Fin (m₂ + m₁)) : cguColEntry1D u μ p q ξ l c =
    (finSumFinEquiv.symm c).elim (fun j ↦ geronimusPhi u μ l (q j) (ξ j))
      (fun i ↦ mvoprEval u (fun _ ↦ p i) l (GradeIdx.oneDimElem l)) := rfl
@[simp, grind =] theorem cguColEntry1D_castAdd (l : ℕ) (j : Fin m₂) :
    cguColEntry1D u μ p q ξ l (Fin.castAdd m₁ j) = geronimusPhi u μ l (q j) (ξ j) := by
  change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))).elim _ _ = _; simp
@[simp, grind =] theorem cguColEntry1D_natAdd (l : ℕ) (i : Fin m₁) :
    cguColEntry1D u μ p q ξ l (Fin.natAdd m₂ i) =
      mvoprEval u (fun _ ↦ p i) l (GradeIdx.oneDimElem l) := by
  change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))).elim _ _ = _; simp
/-- Block-diagonal right column factor `diag(D⁻¹ Vᵀ, I_{m₁})` on `Fin (m₂ + m₁)`. -/
noncomputable def cguRightFactor1D : Matrix (Fin (m₂ + m₁)) (Fin (m₂ + m₁)) ℂ :=
  (Matrix.fromBlocks ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) 0 0
    (1 : Matrix (Fin m₁) (Fin m₁) ℂ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
theorem cguRightFactor1D_def : cguRightFactor1D (m₁ := m₁) q =
    (Matrix.fromBlocks ((nodalDiag q)⁻¹ * (vandermonde1D q)ᵀ) 0 0
      (1 : Matrix (Fin m₁) (Fin m₁) ℂ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
/-- Right-factor cancellation for `diag(D⁻¹ Vᵀ, I_{m₁})` on `(m₂ + m₁)` CGU columns. -/
theorem cgu_1d_right_factor_cancel {q : Fin m₂ → ℂ} (hq : Function.Injective q)
    (A : Matrix (Fin (m₂ + m₁)) (Fin (m₂ + m₁)) ℂ) (B : Matrix (Fin (m₂ + m₁)) Unit ℂ)
    (C_row : Matrix Unit (Fin (m₂ + m₁)) ℂ) (D_blk : Matrix Unit Unit ℂ) :
    IsUnit (cguRightFactor1D (m₁ := m₁) q).det ∧
      (C_row * cguRightFactor1D q) * (A * cguRightFactor1D q)⁻¹ = C_row * A⁻¹ ∧
      quasiDetLast (A * cguRightFactor1D q) B (C_row * cguRightFactor1D q) D_blk =
        quasiDetLast A B C_row D_blk := by
  have hT : IsUnit (cguRightFactor1D (m₁ := m₁) q).det := by
    rw [cguRightFactor1D_def, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one]; exact isUnit_det_nodalDiag_inv_mul_vandermonde1D_transpose hq
  exact ⟨hT, mul_right_inv_cancel C_row hT, quasiDetLast_mul_right_inv A _ B C_row D_blk hT⟩
/-- 1D CGU rational + Dirac perturbed functional `û = (Q₁ / Q₂) u + ∑_j ζ_j δ(x - q_j)`. -/
noncomputable abbrev cgu1DFunctional (hdiv : IsBorelDivIntegrable1D μ q) : MomentFunctional 1 :=
  borelRationalFunctional (liftMeasure1D μ) (nodalMvPoly p) (nodalMvPoly q) hdiv +
    simpleDirac1DFunctional q ζ
theorem cgu1DFunctional_def (hdiv : IsBorelDivIntegrable1D μ q) : cgu1DFunctional μ p q ζ hdiv =
    borelRationalFunctional (liftMeasure1D μ) (nodalMvPoly p) (nodalMvPoly q) hdiv +
      simpleDirac1DFunctional q ζ := rfl
/-- Classical 1D Christoffel–Geronimus–Uvarov determinant-ratio formulas (`main.tex`, Subsection
3.3, lines 1668–1724; repaired sign `(-1 : ℂ) ^ (m₁ + m₂)` on line 1712). -/
theorem cgu_1d_det_ratios {q : Fin m₂ → ℂ} (ζ : Fin m₂ → ℂ) (hq : Function.Injective q)
    (hdisj : ∀ i j, q j ≠ p i) (hμ : HasAllBorelMoments1D μ) (hdiv : IsBorelDivIntegrable1D μ q)
    (hQ₂ : ∀ᵐ y : ℝ ∂μ, ∀ j, (y : ℂ) ≠ q j)
    (hu : IsQuasiDefiniteFunctional (borel1DFunctional μ hμ))
    (huHat : IsQuasiDefiniteFunctional (cgu1DFunctional μ p q ζ hdiv)) (hm₂k : m₂ ≤ k)
    (hdet : (bandMat1D (cguColEntry1D (borel1DFunctional μ hμ) μ p q (cguXi p q ζ))
      (k - m₂) (m₂ + m₁)).det ≠ 0) :
    let u₀ := borel1DFunctional μ hμ; let uHat := cgu1DFunctional μ p q ζ hdiv
    let F := cguColEntry1D u₀ μ p q (cguXi p q ζ); let n := m₂ + m₁
    IsLinearSpectralTransform (nodalMvPoly p) (nodalMvPoly q) u₀ uHat ∧
      (∀ x : ℂ, (∏ i, (x - p i)) * mvoprEval uHat (fun _ ↦ x) k default =
        (borderedPolyMat1D u₀ F (k - m₂) x).det / (bandMat1D F (k - m₂) n).det) ∧
      (∀ x : ℂ, (∀ i, x ≠ p i) → mvoprEval uHat (fun _ ↦ x) k default = (∏ i, (x - p i))⁻¹ *
        ((borderedPolyMat1D u₀ F (k - m₂) x).det / (bandMat1D F (k - m₂) n).det)) ∧
      choleskyH uHat k k default default =
        (borderedNormMat1D u₀ F (k - m₂)).det / (bandMat1D F (k - m₂) n).det ∧
      choleskyH uHat k k default default = (-1 : ℂ) ^ (m₁ + m₂) *
        ((bandMat1D F (k - m₂ + 1) n).det / (bandMat1D F (k - m₂) n).det) *
        choleskyH u₀ (k - m₂) (k - m₂) default default := by
  let u₀ := borel1DFunctional μ hμ; let uHat := cgu1DFunctional μ p q ζ hdiv
  let uCheck := geronimus1DFunctional μ q (cguDivZeta p q ζ) hdiv; let ξ := cguXi p q ζ
  let F := cguColEntry1D u₀ μ p q ξ
  obtain ⟨_, hC, hL, _⟩ := geronimusR_linearSpectral_decomp
    (isGeronimusTransform_borelDivFunctional (liftMeasure1D μ) (nodalMvPoly q) hμ hdiv
      (ae_notMem_zeroLocus_nodalMvPoly hQ₂)) (isGeronimusTransform_Q₁_simpleDirac ζ hdisj)
    (polyMulFunctional_nodalMvPoly_simpleDirac1DFunctional q (cguDivZeta p q ζ))
  rw [← borelRationalFunctional_def] at hC hL
  have hR := geronimusR_borel_add_dirac_entry u₀ μ (cguDivZeta p q ζ) hq hdiv hQ₂
  let e₂ := finEquivHalfBandIdx1D (Nat.sub_add_cancel hm₂k)
  let e₁ := finEquivHalfBandIdx1D (a := k) (b := k + m₁) rfl
  let eRow : Fin (m₂ + m₁) ≃ HalfBandIdx 1 (k - m₂) (k + m₁) := finEquivHalfBandIdx1D (by omega)
  let eCol : Fin (m₂ + m₁) ≃ HalfBandIdx 1 (k - m₂) (k + m₁) := finSumFinEquiv.symm.trans
    ((e₂.sumCongr e₁).trans (HalfBandIdx.splitAddEquiv 1 (k - m₂) k m₁ (Nat.sub_le k m₂)).symm)
  let M : HalfBandIdx 1 (k - m₂) k → TruncIdx 1 k := fun j ↦
    let a := e₂.symm j; ⟨⟨a.1, lt_of_lt_of_le a.2 hm₂k⟩, GradeIdx.oneDimElem a.1⟩
  let pts : HalfBandIdx 1 k (k + m₁) → Fin 1 → ℂ := fun j _ ↦ p (e₁.symm j)
  have hpts (j : HalfBandIdx 1 k (k + m₁)) : pts j ∈ zeroLocus (nodalMvPoly p) := by
    rw [mem_zeroLocus_iff, eval_nodalMvPoly]
    exact Finset.prod_eq_zero (Finset.mem_univ (e₁.symm j)) (sub_self _)
  let A₀ := bandMat1D F (k - m₂) (m₂ + m₁); let C₀ := rowMat1D F (k - m₂ + (m₂ + m₁))
  let T := cguRightFactor1D (m₁ := m₁) q
  have htop_idx : k - m₂ + (m₂ + m₁) = k + m₁ := by omega
  have hM_grade (a : Fin m₂) : (M (e₂ a)).grade.1 = a.1 := by change (e₂.symm (e₂ a)).1 = a.1; simp
  have hcol {l l' : ℕ} (hl : l = l') (α : GradeIdx 1 l) (c : Fin (m₂ + m₁)) :
      (HalfBandIdx.splitAddEquiv 1 (k - m₂) k m₁ (Nat.sub_le k m₂) (eCol c)).elim
        (fun j ↦ geronimusR u₀ uCheck l (M j).grade.1 α (M j).idx)
        (fun j ↦ mvoprEval u₀ (pts j) l α) = ∑ c', F l' c' * T c' c := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective c
    have hs : HalfBandIdx.splitAddEquiv 1 (k - m₂) k m₁ (Nat.sub_le k m₂)
        (eCol (finSumFinEquiv s)) = s.map e₂ e₁ := by simp [eCol]
    rw [hs]; cases s with
    | inl a =>
      refine (blockMat1D_congr (geronimusR u₀ uCheck) hl (hM_grade a) _ _).trans ?_
      rw [hR, ← finSumFinEquiv.sum_comp]
      simp [F, T, ξ, Fintype.sum_sum_type, cguColEntry1D_def, cguRightFactor1D_def]
    | inr i =>
      refine (mvoprEval_oneDim_congr (funext fun _ ↦ congrArg p (e₁.symm_apply_apply i))
        hl α).trans ?_
      rw [← finSumFinEquiv.sum_comp]
      simp [F, T, Fintype.sum_sum_type, cguColEntry1D_def, cguRightFactor1D_def, Matrix.one_apply]
  have hSub : (cguRedSub u₀ uCheck m₁ m₂ k M pts).submatrix eRow eCol = A₀ * T :=
    Matrix.ext fun r c ↦ (cguBandSub_def _ _ _ _ _ _ _ _ (eRow r) (eCol c)).trans (hcol rfl _ c)
  have hRow : (cguRedRow u₀ uCheck m₁ m₂ k M pts).submatrix (unitEquivGradeIdx1D (k + m₁)) eCol =
      C₀ * T := Matrix.ext fun ⟨⟩ c ↦
    (cguBandRow_def _ _ _ _ _ _ _ _ default (eCol c)).trans (hcol htop_idx.symm _ c)
  have hT := (cgu_1d_right_factor_cancel (m₁ := m₁) hq A₀ 0 C₀ 0).1
  have hpoised : IsPoisedCGUReduced u₀ uCheck m₁ m₂ k M pts := by
    rw [isPoisedCGUReduced_iff]; exact det_ne_zero_of_band_mul eRow eCol hSub hdet hT
  have hdeg₁ := totalDegree_nodalMvPoly_le p; have hdeg₂ := totalDegree_nodalMvPoly_le q
  have hmv := cgu_mvopr_reduced hL hu huHat hC hdeg₁ hdeg₂ hpts hpoised
  have hch := (cgu_choleskyH_mul_evalSpectral_reduced hL hu huHat hC hdeg₁ hdeg₂ hpts
    hpoised hm₂k).1
  have hpoly (x : ℂ) : (∏ i, (x - p i)) * mvoprEval uHat (fun _ ↦ x) k default =
      (borderedPolyMat1D u₀ F (k - m₂) x).det / A₀.det := by
    have hx := congrArg (fun N ↦ N default ()) (hmv.2.1 (fun _ ↦ x))
    rw [Matrix.smul_apply, colMat_apply, eval_nodalMvPoly, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_unique, evalSpectral_nodalMvPoly_of_add p rfl, one_mul] at hx
    exact hx.trans <| quasiDetLast_1d_entry (l₀ := k - m₂) F
      (fun m ↦ mvoprEval u₀ (fun _ ↦ x) (k - m₂ + m) (GradeIdx.oneDimElem (k - m₂ + m)))
      eRow eCol (Equiv.refl Unit) _ _ _ _ T hT hSub hRow hdet
      (fun r ↦ mvoprEval_oneDim_congr rfl rfl (eRow r).idx)
      (mvoprEval_oneDim_congr rfl htop_idx.symm default)
  have hH : choleskyH uHat k k default default =
      (borderedNormMat1D u₀ F (k - m₂)).det / A₀.det := by
    have hHe := congrArg (fun N ↦ N default default) hch
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply,
      evalSpectral_nodalMvPoly_of_add q (Nat.sub_add_cancel hm₂k), mul_one,
      Matrix.mul_apply, Fintype.sum_unique, evalSpectral_nodalMvPoly_of_add p rfl, one_mul] at hHe
    exact hHe.trans <| quasiDetLast_1d_entry (l₀ := k - m₂) F
      (fun m ↦ if m = 0 then choleskyH u₀ (k - m₂) (k - m₂) default default else 0)
      eRow eCol (unitEquivGradeIdx1D (k - m₂)) _ _ _ _ T hT hSub hRow hdet
      (fun _ ↦ choleskyH_band_1d u₀ rfl _ _) (choleskyH_band_1d u₀ htop_idx.symm _ _)
  refine ⟨hL, hpoly, fun x hx ↦ ?_, hH,
    hH.trans (det_borderedNormMat1D_div u₀ F (Nat.add_comm m₂ m₁))⟩
  exact ((inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hx i))
    (mvoprEval uHat (fun _ ↦ x) k default)).symm).trans
    (congrArg ((∏ i, (x - p i))⁻¹ * ·) (hpoly x))
end CGU1D

end Papers.arxiv_1511_09129
