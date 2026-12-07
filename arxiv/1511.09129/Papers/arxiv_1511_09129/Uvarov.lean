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

public import PaperLib.Algebra.MvPolynomial.HasseDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_1511_09129.SpectralJacobi

/-!
# Uvarov Multipolar and Curve Perturbations of Multivariate Orthogonal Polynomials

Formalizes Appendix A (*Uvarov perturbations*) of Gerardo Ariznabarreta and Manuel Mañas, *Linear
spectral transformations for multivariate orthogonal polynomials and multispectral Toda
hierarchies* (`arXiv:1511.09129v5`, lines 2690–3160), under standard Lean axioms.

## Main declarations
* `additive_perturbation` (`additive_mvoprEval_zero`, `additive_mvoprEval_succ`,
  `additive_choleskyH`): Prop. A.1 (`\label{eq:additive}`, `\label{eq:additive2}`).
* `JetIdx`, `multipolarFunctional`, `polyJet`, `vecJet`, `multipolarXi`, `cdJetMat`,
  `multipolarFunctional_mul`, `det_momentMat_add_multipolar`,
  `isQuasiDefiniteFunctional_add_multipolar_iff`, `multipolar_perturbation`: Def. A.1 & Thm. A.1.
* `massFunctional`, `massPivotMat`, `mass_perturbation`, `dipoleFunctional`,
  `positiveDipoleFunctional`, `dipolePivotMat`, `dipole_perturbation`: Corollaries A.1–A.2.
* `curveFunctional`, `curvePi`, `curvePiHat`, `curveKappa`, `curvePiHat_fredholm`,
  `curvePiHat_eq_quasiDetLast`, `curve_perturbation`: Def. A.2 and Propositions A.2–A.3.

## Formalization Notes
* Def. A.1(4) (line 2785): `multipolarXi` sets `(ξ^{(i)})_{α,γ} = 0` when `¬ grlexLe (α + γ) β_i`.
* Thm. A.1 (lines 2835–2865): `IsQuasiDefiniteFunctional u` alone does not make `I + Ξ K_{n-1}(S)`
  nonsingular; nonsingularity for all `n` is equivalent to `IsQuasiDefiniteFunctional (u + v_S)`.
* Cor. A.1 (lines 2893–2904): off-diagonal `(i, j)` entries omit `ξ_i`, writing
  `K_{n-1}(x_i, x_j)` for `ξ_i K_{n-1}(x_i, x_j)` (see `README.md`).
* Cor. A.2 (lines 2960, 2977–2981): `⟨∇_{ξ_i} δ(x - x_i), P⟩` carries a minus sign
  under line 2750 whereas line 2991 uses `+ξ_i`; the right column of `Ĥ_{[n]}` writes `(x)` for
  `(x_i)` and omits `(P_{[n]}(x_i))ᵀ`; and row `q` (lines 2981, 3047) writes `ξ_1` for `ξ_q`.
* Subsec. A.2 (lines 3099, 3111): `\eqref{eq:fredholm}` involves `κ_{n-1}(t, s)` rather than
  `κ_{n-1}(s, t)`, and Prop. A.2's bottom-left integral carries `w(s) ds` rather than `w(t) ds`.
-/

@[expose] public section
namespace Papers.arxiv_1511_09129

open MvPolynomial MeasureTheory
open GradedBlockMat (isLowerUnitriangular_unitriInv isUpperTriangular_transpose_iff unitriInv_mul
  mul_of_isBlockDiag_left mul_of_isBlockDiag_right mul_apply_of_isLowerTriangular_left
  mulVec_apply_of_isLowerTriangular mulVec_mulVec mul_blockDiagInv blockDiagInv_apply_diag
  blockDiagInv_apply_of_ne det_trunc_of_isLowerUnitriangular trunc_mul trunc_transpose trunc_add
  trunc_one trunc_apply rowBlock_apply)
open scoped Matrix

section Prelim
variable {D : ℕ}
private theorem sum_truncIdx {l : ℕ} {M : Type*} [AddCommMonoid M] (f : ∀ k, GradeIdx D k → M) :
    (∑ i : TruncIdx D l, f i.grade.1 i.idx) = ∑ k ∈ Finset.range l, ∑ δ : GradeIdx D k, f k δ :=
  (Fintype.sum_sigma (f := fun r : Σ k : Fin l, GradeIdx D k.1 ↦ f r.1.1 r.2)).trans
    (Fin.sum_univ_eq_sum_range (fun m ↦ ∑ δ : GradeIdx D m, f m δ) l)
private theorem eval_smul' (x : Fin D → ℂ) (c : ℂ) (P : MvPolynomial (Fin D) ℂ) :
    eval x (c • P) = c * eval x P := by rw [smul_eq_C_mul, map_mul, eval_C]
private noncomputable def evalL (x : Fin D → ℂ) : MomentFunctional D :=
  { toFun := eval x, map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := eval_smul' x }
private noncomputable def pderivL (x : Fin D → ℂ) (a : Fin D) : MomentFunctional D :=
  (evalL x).comp (hasseDeriv (Finsupp.single a 1))
@[simp] private theorem pderivL_apply (x : Fin D → ℂ) (a : Fin D) (P : MvPolynomial (Fin D) ℂ) :
    pderivL x a P = eval x (pderiv a P) := by
  change eval x (hasseDeriv (Finsupp.single a 1) P) = _; rw [hasseDeriv_single_one]
private theorem inv_trunc_choleskyH {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u)
    (n : ℕ) : ((choleskyH u).trunc n)⁻¹ = (choleskyH u).blockDiagInv.trunc n ∧
      IsUnit ((choleskyH u).trunc n).det := by
  have h : (choleskyH u).trunc n * (choleskyH u).blockDiagInv.trunc n = 1 := by
    rw [← trunc_mul (Or.inl (isBlockDiag_choleskyH u).isLowerTriangular),
      mul_blockDiagInv (isBlockDiag_choleskyH u) hu.isUnit_choleskyH, trunc_one]
  exact ⟨Matrix.inv_eq_right_inv h,
    IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h, Matrix.det_one])⟩
private theorem det_choleskyH_add_pairPolyVec {u : MomentFunctional D}
    (hu : IsQuasiDefiniteFunctional u) (v : MomentFunctional D) (n : ℕ) :
    ((choleskyH u).trunc n + (pairPolyVec v (mvoprPoly u) (mvoprPoly u)).trunc n).det =
      ((momentMat (u + v)).trunc n).det := by
  have hS := isLowerUnitriangular_choleskyS u
  have htr := congrArg (GradedBlockMat.trunc · n) (show
      choleskyH u + pairPolyVec v (mvoprPoly u) (mvoprPoly u) =
        ((choleskyS u).mul (momentMat (u + v))).mul (choleskyS u).transpose by
    rw [← pairPolyVec_mvoprPoly_mvoprPoly hu, show pairPolyVec u (mvoprPoly u) (mvoprPoly u) +
        pairPolyVec v (mvoprPoly u) (mvoprPoly u) = pairPolyVec (u + v) (mvoprPoly u) (mvoprPoly u)
      from GradedBlockMat.ext_entry fun _ _ _ _ ↦ rfl, mvoprPoly_def,
      pairPolyVec_mulVec_right (u + v) hS.1.isRowFinite,
      pairPolyVec_mulVec_left (u + v) hS.1.isRowFinite, ← momentMat_def])
  rw [trunc_add, trunc_mul (Or.inr (isUpperTriangular_transpose_iff.mpr hS.1)),
    trunc_mul (Or.inl hS.1), trunc_transpose] at htr
  rw [htr, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_trunc_of_isLowerUnitriangular hS n, one_mul, mul_one]
/-! ### General additive perturbations (Proposition A.1) -/
private noncomputable def mvoprTrans (u v : MomentFunctional D) : GradedBlockMat D ℂ :=
  (choleskyS (u + v)).mul (choleskyS u).unitriInv
private theorem isLowerUnitriangular_mvoprTrans (u v : MomentFunctional D) :
    (mvoprTrans u v).IsLowerUnitriangular :=
  (isLowerUnitriangular_choleskyS (u + v)).mul (isLowerUnitriangular_unitriInv _)
private theorem mvoprPoly_add_eq_mulVec (u v : MomentFunctional D) :
    mvoprPoly (u + v) = (mvoprTrans u v).mulVec (mvoprPoly u) := by
  have h1 := (isLowerUnitriangular_choleskyS (u + v)).1.isRowFinite
  have h2 := (isLowerUnitriangular_unitriInv (choleskyS u)).1.isRowFinite
  rw [mvoprTrans, mvoprPoly_def u, ← mulVec_mulVec (h1.mul h2)
    (isLowerUnitriangular_choleskyS u).1.isRowFinite, GradedBlockMat.mul_assoc (Or.inl ⟨h1, h2⟩),
    unitriInv_mul (isLowerUnitriangular_choleskyS u), GradedBlockMat.mul_one, ← mvoprPoly_def]
private theorem pairPolyVec_add_mvoprPoly {u v : MomentFunctional D}
    (huv : IsQuasiDefiniteFunctional (u + v)) :
    pairPolyVec (u + v) (mvoprPoly (u + v)) (mvoprPoly u) =
      (choleskyH (u + v)).mul (mvoprTrans (u + v) (-v)).transpose := by
  conv_lhs => arg 3; rw [show mvoprPoly u = (mvoprTrans (u + v) (-v)).mulVec (mvoprPoly (u + v)) by
    simpa [add_neg_cancel_right] using mvoprPoly_add_eq_mulVec (u + v) (-v)]
  rw [pairPolyVec_mulVec_right (u + v) (isLowerUnitriangular_mvoprTrans _ _).1.isRowFinite,
    pairPolyVec_mvoprPoly_mvoprPoly huv]
private theorem map_mvoprPoly_expand (u v φ : MomentFunctional D) (n : ℕ)
    (α : GradeIdx D (n + 1)) : φ (mvoprPoly (u + v) (n + 1) α) = φ (mvoprPoly u (n + 1) α) +
      ∑ l ∈ Finset.range (n + 1), ∑ β : GradeIdx D l,
        mvoprTrans u v (n + 1) l α β * φ (mvoprPoly u l β) := by
  have hL := isLowerUnitriangular_mvoprTrans u v
  have hP := congrArg (fun V ↦ φ (V (n + 1) α)) (mvoprPoly_add_eq_mulVec u v)
  rw [mulVec_apply_of_isLowerTriangular hL.1, Finset.sum_range_succ, hL.2 (n + 1), map_add,
    map_sum, Finset.sum_eq_single α (fun _ _ hγ ↦ by simp [Ne.symm hγ])
      (fun h ↦ absurd (Finset.mem_univ α) h), Matrix.one_apply_eq, one_smul] at hP
  rw [hP, add_comm]; simp only [map_sum, map_smul, smul_eq_mul]
theorem additive_mvoprEval_zero (u v : MomentFunctional D) (x : Fin D → ℂ) :
    mvoprEval (u + v) x 0 = mvoprEval u x 0 := by ext α; simp
section AdditiveQD
variable {u v : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u)
  (huv : IsQuasiDefiniteFunctional (u + v))
include hu huv
private theorem pairPolyVec_add_split (k l : ℕ) :
    mvoprTrans u v k l * choleskyH u l l + pairPolyVec v (mvoprPoly (u + v)) (mvoprPoly u) k l =
      choleskyH (u + v) k k * (mvoprTrans (u + v) (-v) l k)ᵀ := by
  have h : pairPolyVec u (mvoprPoly (u + v)) (mvoprPoly u) k l +
      pairPolyVec v (mvoprPoly (u + v)) (mvoprPoly u) k l =
      pairPolyVec (u + v) (mvoprPoly (u + v)) (mvoprPoly u) k l := Matrix.ext fun _ _ ↦ rfl
  rw [mvoprPoly_add_eq_mulVec u v, pairPolyVec_mulVec_left u
    (isLowerUnitriangular_mvoprTrans u v).1.isRowFinite, pairPolyVec_mvoprPoly_mvoprPoly hu,
    mul_of_isBlockDiag_right _ (isBlockDiag_choleskyH u), ← mvoprPoly_add_eq_mulVec u v,
    pairPolyVec_add_mvoprPoly huv, mul_of_isBlockDiag_left (isBlockDiag_choleskyH (u + v)),
    GradedBlockMat.transpose_apply] at h; exact h
private theorem map_mvoprPoly_succ (φ : MomentFunctional D) (n : ℕ) (α : GradeIdx D (n + 1)) :
    φ (mvoprPoly (u + v) (n + 1) α) = φ (mvoprPoly u (n + 1) α) -
      ∑ l ∈ Finset.range (n + 1), ∑ β : GradeIdx D l, ∑ γ : GradeIdx D l,
        v (mvoprPoly (u + v) (n + 1) α * mvoprPoly u l β) * (choleskyH u l l)⁻¹ β γ *
          φ (mvoprPoly u l γ) := by
  rw [map_mvoprPoly_expand u v φ n α, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_; have h := pairPolyVec_add_split hu huv (n + 1) l
  rw [(isLowerUnitriangular_mvoprTrans (u + v) (-v)).1 l (n + 1) (Finset.mem_range.mp hl),
    Matrix.transpose_zero, Matrix.mul_zero] at h
  rw [show mvoprTrans u v (n + 1) l = -pairPolyVec v (mvoprPoly (u + v)) (mvoprPoly u) (n + 1) l *
      (choleskyH u l l)⁻¹ by rw [← eq_neg_of_add_eq_zero_left h,
        Matrix.mul_nonsing_inv_cancel_right _ _ (hu.isUnit_choleskyH l)]]
  simp only [Matrix.mul_apply, Matrix.neg_apply, pairPolyVec_apply, neg_mul, Finset.sum_mul,
    Finset.sum_neg_distrib, neg_inj]; exact Finset.sum_comm
/-- Proposition A.1 (`\label{eq:additive}`): `P̂_{[n+1]} = P_{[n+1]} - ⟨v_y, P̂_{[n+1]} K_n⟩`. -/
theorem additive_mvoprEval_succ (n : ℕ) (x : Fin D → ℂ) (α : GradeIdx D (n + 1)) :
    mvoprEval (u + v) x (n + 1) α =
      mvoprEval u x (n + 1) α - v (mvoprPoly (u + v) (n + 1) α * cdKernelPoly u n x) := by
  have h := map_mvoprPoly_succ hu huv (evalL x) n α
  change mvoprEval (u + v) x (n + 1) α = mvoprEval u x (n + 1) α - _ at h; rw [h]; congr 1
  rw [cdKernelPoly_def, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul, mvoprEval_apply]
    simp only [evalL, LinearMap.coe_mk, AddHom.coe_mk]; ring
/-- Proposition A.1 (`\label{eq:additive2}`): `Ĥ_{[n]} = H_{[n]} + ⟨v, P̂_{[n]}(x) P_{[n]}(x)ᵀ⟩`. -/
theorem additive_choleskyH (n : ℕ) :
    choleskyH (u + v) n n = choleskyH u n n + pairPolyVec v (mvoprPoly (u + v)) (mvoprPoly u) n n :=
  by simpa [(isLowerUnitriangular_mvoprTrans u v).2 n, (isLowerUnitriangular_mvoprTrans (u + v)
      (-v)).2 n] using (pairPolyVec_add_split hu huv n n).symm
/-- Combined statement of Proposition A.1 (`\label{eq:additive}`, `\label{eq:additive2}`). -/
theorem additive_perturbation :
    (∀ x : Fin D → ℂ, mvoprEval (u + v) x 0 = mvoprEval u x 0) ∧
      (∀ (n : ℕ) (x : Fin D → ℂ) (α : GradeIdx D (n + 1)), mvoprEval (u + v) x (n + 1) α =
        mvoprEval u x (n + 1) α - v (mvoprPoly (u + v) (n + 1) α * cdKernelPoly u n x)) ∧
      (∀ n : ℕ, choleskyH (u + v) n n =
        choleskyH u n n + pairPolyVec v (mvoprPoly (u + v)) (mvoprPoly u) n n) :=
  ⟨additive_mvoprEval_zero u v, additive_mvoprEval_succ hu huv, additive_choleskyH hu huv⟩
end AdditiveQD
end Prelim
/-! ### Finite-rank bilinear perturbations (shared engine for Theorem A.1 & Corollaries A.1–A.2) -/
section FactorizedEngine
variable {D : ℕ} {S : Type*}
private noncomputable def evalFam {I : Type*} (L : S → MomentFunctional D)
    (V : I → MvPolynomial (Fin D) ℂ) : Matrix I S ℂ := Matrix.of fun i s ↦ L s (V i)
private noncomputable def cdFamMat (u : MomentFunctional D) (L : S → MomentFunctional D) (n : ℕ) :
    Matrix S S ℂ := (evalFam L ((mvoprPoly u).trunc n))ᵀ * ((choleskyH u).trunc n)⁻¹ *
      evalFam L ((mvoprPoly u).trunc n)
private theorem cdFamMat_zero (u : MomentFunctional D) (L : S → MomentFunctional D) :
    cdFamMat u L 0 = 0 := by
  have _ : IsEmpty (TruncIdx D 0) := ⟨fun i ↦ Fin.elim0 i.grade⟩
  ext; simp [cdFamMat, Matrix.mul_apply]
private theorem cdFamMat_eq_sum {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u)
    (L : S → MomentFunctional D) (m : ℕ) : cdFamMat u L (m + 1) = ∑ k ∈ Finset.range (m + 1),
      (evalFam L (mvoprPoly u k))ᵀ * (choleskyH u k k)⁻¹ * evalFam L (mvoprPoly u k) := by
  ext r s; simp only [cdFamMat, evalFam, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, GradedBlockVec.trunc_apply, Finset.sum_mul, (inv_trunc_choleskyH hu _).1,
    trunc_apply]
  rw [Finset.sum_comm, sum_truncIdx fun k₁ δ₁ ↦ ∑ j : TruncIdx D (m + 1),
    L r (mvoprPoly u k₁ δ₁) * (choleskyH u).blockDiagInv k₁ j.grade.1 δ₁ j.idx *
      L s (mvoprPoly u j.grade.1 j.idx)]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ₁ _ ↦ ?_
  rw [sum_truncIdx fun k₂ δ₂ ↦ L r (mvoprPoly u k₁ δ₁) * (choleskyH u).blockDiagInv k₁ k₂ δ₁ δ₂ *
    L s (mvoprPoly u k₂ δ₂), Finset.sum_eq_single k₁
      (fun _ _ hk ↦ by simp [blockDiagInv_apply_of_ne _ hk.symm]) (fun h ↦ absurd hk₁ h)]
  simp [blockDiagInv_apply_diag]
section FintypeDecidable
variable [Fintype S] {u v : MomentFunctional D} {L : S → MomentFunctional D} {Ξ : Matrix S S ℂ}
private theorem pair_eq_evalFam_mul {I J : Type*}
    (hv : ∀ f g, v (f * g) = ∑ r : S, ∑ s : S, L r f * Ξ r s * L s g)
    (V : I → MvPolynomial (Fin D) ℂ) (W : J → MvPolynomial (Fin D) ℂ) :
    Matrix.of (fun i j ↦ v (V i * W j)) = evalFam L V * Ξ * (evalFam L W)ᵀ :=
  Matrix.ext fun _ _ ↦ by
    rw [Matrix.of_apply, hv, Matrix.mul_apply]; simp only [evalFam, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]; exact Finset.sum_comm
variable [DecidableEq S] (hu : IsQuasiDefiniteFunctional u)
  (hv : ∀ f g, v (f * g) = ∑ r : S, ∑ s : S, L r f * Ξ r s * L s g)
include hu hv
private theorem det_momentMat_add_factorized (n : ℕ) :
    ((momentMat u).trunc n).det * (1 + Ξ * cdFamMat u L n).det =
      ((momentMat (u + v)).trunc n).det := by
  let Hn := (choleskyH u).trunc n; let JP := evalFam L ((mvoprPoly u).trunc n)
  have hGu := congrArg Matrix.det (hu.isGaussBorel.trunc_eq n)
  simp only [Matrix.det_mul, trunc_transpose, Matrix.det_transpose, one_mul, mul_one,
    det_trunc_of_isLowerUnitriangular (isLowerUnitriangular_unitriInv (choleskyS u))] at hGu
  have hfac : Hn + JP * Ξ * JPᵀ = Hn * (1 + (Hn⁻¹ * JP) * (Ξ * JPᵀ)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc Hn (Hn⁻¹ * JP), ← Matrix.mul_assoc Hn,
      Matrix.mul_nonsing_inv _ (inv_trunc_choleskyH hu n).2, Matrix.one_mul, Matrix.mul_assoc]
  rw [← det_choleskyH_add_pairPolyVec hu v n, show (pairPolyVec v (mvoprPoly u)
      (mvoprPoly u)).trunc n = JP * Ξ * JPᵀ from (Matrix.ext fun _ _ ↦ rfl).trans
    (pair_eq_evalFam_mul hv _ _), hfac, Matrix.det_mul, hGu,
    Matrix.det_one_add_mul_comm (Hn⁻¹ * JP) (Ξ * JPᵀ), cdFamMat]
  simp only [Hn, JP, Matrix.mul_assoc]
private theorem isQuasiDefiniteFunctional_add_factorized_iff :
    IsQuasiDefiniteFunctional (u + v) ↔ ∀ n : ℕ, IsUnit (1 + Ξ * cdFamMat u L n).det := by
  rw [isQuasiDefiniteFunctional_iff, isQuasiDefiniteMat_def]; exact forall_congr' fun n ↦ by
    rw [← det_momentMat_add_factorized hu hv n, isUnit_iff_ne_zero]
    exact ⟨right_ne_zero_of_mul, mul_ne_zero (hu n)⟩
private theorem isQuasiDefiniteFunctional_add_factorized_iff_succ :
    IsQuasiDefiniteFunctional (u + v) ↔ ∀ m : ℕ, IsUnit (1 + Ξ * cdFamMat u L (m + 1)).det :=
  (isQuasiDefiniteFunctional_add_factorized_iff hu hv).trans ⟨fun h m ↦ h (m + 1), fun h n ↦ by
    cases n with | zero => simp [cdFamMat_zero] | succ m => exact h m⟩
private theorem factorized_perturbation (huv : IsQuasiDefiniteFunctional (u + v)) :
    (∀ x : Fin D → ℂ, mvoprEval (u + v) x 0 = mvoprEval u x 0) ∧
      (∀ (m : ℕ) (x : Fin D → ℂ), (Matrix.of fun α (_ : Unit) ↦ mvoprEval (u + v) x (m + 1) α) =
        quasiDetLast (1 + Ξ * cdFamMat u L (m + 1))
          (Ξ * (evalFam L (fun _ : Unit ↦ cdKernelPoly u m x))ᵀ) (evalFam L (mvoprPoly u (m + 1)))
          (Matrix.of fun α (_ : Unit) ↦ mvoprEval u x (m + 1) α)) ∧
      (∀ n : ℕ, choleskyH (u + v) n n = quasiDetLast (1 + Ξ * cdFamMat u L n)
        (-(Ξ * (evalFam L (mvoprPoly u n))ᵀ)) (evalFam L (mvoprPoly u n)) (choleskyH u n n)) := by
  have hJhat : ∀ n, evalFam L (mvoprPoly (u + v) n) =
      evalFam L (mvoprPoly u n) * (1 + Ξ * cdFamMat u L n)⁻¹ := fun n ↦ by
    suffices hlin : evalFam L (mvoprPoly (u + v) n) * (1 + Ξ * cdFamMat u L n) =
        evalFam L (mvoprPoly u n) by
      rw [← hlin, Matrix.mul_nonsing_inv_cancel_right _ _
        ((isQuasiDefiniteFunctional_add_factorized_iff hu hv).mp huv n)]
    cases n with
    | zero => rw [cdFamMat_zero, Matrix.mul_zero, add_zero, Matrix.mul_one]; ext; simp [evalFam]
    | succ m =>
      rw [Matrix.mul_add, Matrix.mul_one]; ext α s; rw [Matrix.add_apply]
      exact eq_sub_iff_add_eq.mp (by
        change L s (mvoprPoly (u + v) (m + 1) α) = L s (mvoprPoly u (m + 1) α) -
          (evalFam L (mvoprPoly (u + v) (m + 1)) * (Ξ * cdFamMat u L (m + 1))) α s
        rw [cdFamMat_eq_sum hu, Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_apply,
          map_mvoprPoly_succ hu huv (L s) m α]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show evalFam L (mvoprPoly (u + v) (m + 1)) * (Ξ * ((evalFam L (mvoprPoly u l))ᵀ *
            (choleskyH u l l)⁻¹ * evalFam L (mvoprPoly u l))) = Matrix.of (fun α' β ↦
              v (mvoprPoly (u + v) (m + 1) α' * mvoprPoly u l β)) * (choleskyH u l l)⁻¹ *
              evalFam L (mvoprPoly u l) by
            rw [pair_eq_evalFam_mul hv]; simp only [Matrix.mul_assoc]]
        simp only [evalFam, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
        exact Finset.sum_comm)
  refine ⟨additive_mvoprEval_zero u v, fun m x ↦ ?_, fun n ↦ ?_⟩
  · rw [quasiDetLast_eq_sub_mul]; ext α ⟨⟩
    rw [Matrix.of_apply, additive_mvoprEval_succ hu huv m x α, show v (mvoprPoly (u + v) (m + 1) α *
        cdKernelPoly u m x) = (Matrix.of fun α' (_ : Unit) ↦ v (mvoprPoly (u + v) (m + 1) α' *
          cdKernelPoly u m x)) α () from rfl, pair_eq_evalFam_mul hv, hJhat (m + 1)]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_assoc]
  · rw [quasiDetLast_eq_sub_mul, Matrix.mul_neg, sub_neg_eq_add, additive_choleskyH hu huv n,
      show pairPolyVec v (mvoprPoly (u + v)) (mvoprPoly u) n n =
        evalFam L (mvoprPoly (u + v) n) * Ξ * (evalFam L (mvoprPoly u n))ᵀ from
        pair_eq_evalFam_mul hv _ _, hJhat n, Matrix.mul_assoc]
end FintypeDecidable
end FactorizedEngine
/-! ### Subsection A.1: 0D-Uvarov multipolar jet perturbations (Definition A.1 & Theorem A.1) -/
/-- Total multipolar jet index `JetIdx D q β := Σ i : Fin q, PrefixIdx D (β i)` (Def. A.1). -/
abbrev JetIdx (D q : ℕ) (β : Fin q → Fin D →₀ ℕ) : Type := Σ i : Fin q, PrefixIdx D (β i)
section Multipolar
variable {D q : ℕ}
private noncomputable def multipolarL (pts : Fin q → Fin D → ℂ) (β : Fin q → Fin D →₀ ℕ)
    (s : JetIdx D q β) : MomentFunctional D := (evalL (pts s.1)).comp (hasseDeriv s.2.1)
section MultipolarDefs
variable (u : MomentFunctional D) (pts : Fin q → Fin D → ℂ) (β : Fin q → Fin D →₀ ℕ)
  (ξ : Fin q → (Fin D →₀ ℕ) → ℂ)
/-- Discrete multipolar perturbation `v_S(P) = ∑_{i, α ≤ β_i} ξ_{i,α} (hasseDeriv α P)(x_i)`. -/
noncomputable def multipolarFunctional : MomentFunctional D :=
  ∑ s : JetIdx D q β, ξ s.1 s.2.1 • ((aeval (R := ℂ) (pts s.1)).toLinearMap.comp (hasseDeriv s.2.1))
@[simp, grind =] theorem multipolarFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    multipolarFunctional pts β ξ P = ∑ s : JetIdx D q β, ξ s.1 s.2.1 *
      eval (pts s.1) (hasseDeriv s.2.1 P) := by simp [multipolarFunctional]
/-- Multi-puncture polynomial jet row vector `J_P(S) ∈ ℂ^{1 × N_S}` (Definition A.1(3)). -/
noncomputable def polyJet (P : MvPolynomial (Fin D) ℂ) : Matrix Unit (JetIdx D q β) ℂ :=
  Matrix.of fun _ s ↦ eval (pts s.1) (hasseDeriv s.2.1 P)
@[simp, grind =] theorem polyJet_apply (P : MvPolynomial (Fin D) ℂ) (v : Unit) (s : JetIdx D q β) :
    polyJet pts β P v s = eval (pts s.1) (hasseDeriv s.2.1 P) := rfl
/-- Block-diagonal multipolar coupling matrix `Ξ = diag(ξ^{(1)}, …, ξ^{(q)})` (Def. A.1(4)). -/
noncomputable def multipolarXi : Matrix (JetIdx D q β) (JetIdx D q β) ℂ := Matrix.of fun r s ↦
  if r.1 = s.1 then (if grlexLe (r.2.1 + s.2.1) (β r.1) then ξ r.1 (r.2.1 + s.2.1) else 0) else 0
@[simp, grind =] theorem multipolarXi_apply (r s : JetIdx D q β) : multipolarXi β ξ r s =
    if r.1 = s.1 then (if grlexLe (r.2.1 + s.2.1) (β r.1) then ξ r.1 (r.2.1 + s.2.1) else 0)
      else 0 := rfl
@[simp] theorem transpose_multipolarXi : (multipolarXi β ξ)ᵀ = multipolarXi β ξ := by
  refine Matrix.ext fun ⟨i, _⟩ ⟨j, _⟩ ↦ ?_; by_cases h : i = j
  · subst h; simp [multipolarXi_apply, add_comm]
  · simp [multipolarXi_apply, h, Ne.symm h]
/-- **Leibniz jet factorization**: for any `f, g ∈ ℂ[x]`, `⟨v_S, f g⟩ = J_f(S) Ξ J_g(S)ᵀ`. -/
theorem multipolarFunctional_mul (f g : MvPolynomial (Fin D) ℂ) :
    multipolarFunctional pts β ξ (f * g) = ∑ r : JetIdx D q β, ∑ s : JetIdx D q β,
      polyJet pts β f () r * multipolarXi β ξ r s * polyJet pts β g () s := by
  rw [multipolarFunctional_apply, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∀ α : PrefixIdx D (β i), (∑ s : JetIdx D q β,
      polyJet pts β f () ⟨i, α⟩ * multipolarXi β ξ ⟨i, α⟩ s * polyJet pts β g () s) =
      ∑ γ : PrefixIdx D (β i), polyJet pts β f () ⟨i, α⟩ *
        (∑ δ : PrefixIdx D (β i), if α.1 + γ.1 = δ.1 then ξ i δ.1 else 0) *
        polyJet pts β g () ⟨i, γ⟩ := fun α ↦ by
    rw [Fintype.sum_sigma, Finset.sum_eq_single i (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [multipolarXi_apply, ite_eq_right (Ne.symm hj), mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; congr 2
    have hxi : multipolarXi β ξ ⟨i, α⟩ ⟨i, γ⟩ =
        if grlexLe (α.1 + γ.1) (β i) then ξ i (α.1 + γ.1) else 0 := by simp [multipolarXi_apply]
    rw [hxi]; by_cases h : grlexLe (α.1 + γ.1) (β i)
    · rw [ite_eq_left h]; symm; let δ₀ : PrefixIdx D (β i) := ⟨α.1 + γ.1, h⟩
      exact (Finset.sum_eq_single δ₀ (fun _ _ hne ↦ ite_eq_right fun heq ↦
        hne (Subtype.ext heq.symm)) (fun hm ↦ absurd (Finset.mem_univ δ₀) hm)).trans
          (ite_eq_left rfl)
    · rw [ite_eq_right h]; symm
      exact Finset.sum_eq_zero fun δ _ ↦ ite_eq_right fun heq ↦ h (by rw [heq]; exact δ.2)
  simp_rw [hcol, ← Fintype.sum_prod_type', Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_; simp_rw [mul_ite, mul_zero, ite_mul, zero_mul,
    ← Finset.sum_filter]; rw [hasseDeriv_mul, map_sum, Finset.mul_sum]; exact Finset.sum_bij
    (fun p hp ↦ let hle := grlexLe_of_add_eq (Finset.mem_antidiagonal.mp hp) δ.2
      (⟨p.1, hle.1⟩, ⟨p.2, hle.2⟩))
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_antidiagonal.mp hp⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg (·.1.1) h) (congrArg (·.2.1) h))
    (fun q hq ↦ ⟨(q.1.1, q.2.1), Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hq).2,
      Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩)
    (fun _ _ ↦ by simp only [map_mul, polyJet_apply]; ring)
/-- Multi-puncture vector-polynomial jet matrix `J_V(S) ∈ ℂ^{|I| × N_S}` (Definition A.1(3),(5)). -/
noncomputable def vecJet {I : Type*} (V : I → MvPolynomial (Fin D) ℂ) :
    Matrix I (JetIdx D q β) ℂ := Matrix.of fun r s ↦ eval (pts s.1) (hasseDeriv s.2.1 (V r))
@[simp, grind =] theorem vecJet_apply {I : Type*} (V : I → MvPolynomial (Fin D) ℂ) (r : I)
    (s : JetIdx D q β) : vecJet pts β V r s = eval (pts s.1) (hasseDeriv s.2.1 (V r)) := rfl
theorem pair_multipolarFunctional_eq_vecJet_mul {I J : Type*}
    (V : I → MvPolynomial (Fin D) ℂ) (W : J → MvPolynomial (Fin D) ℂ) :
    Matrix.of (fun r s ↦ multipolarFunctional pts β ξ (V r * W s)) =
      vecJet pts β V * multipolarXi β ξ * (vecJet pts β W)ᵀ :=
  pair_eq_evalFam_mul (L := multipolarL pts β) (multipolarFunctional_mul pts β ξ) V W
/-- Truncated Christoffel–Darboux jet matrix `J_{P^{[n]}}(S)ᵀ (H^{[n]})⁻¹ J_{P^{[n]}}(S)`. -/
noncomputable def cdJetMatAux (n : ℕ) : Matrix (JetIdx D q β) (JetIdx D q β) ℂ :=
  (vecJet pts β ((mvoprPoly u).trunc n))ᵀ * ((choleskyH u).trunc n)⁻¹ *
    vecJet pts β ((mvoprPoly u).trunc n)
theorem cdJetMatAux_def (n : ℕ) : cdJetMatAux u pts β n = (vecJet pts β ((mvoprPoly u).trunc n))ᵀ *
    ((choleskyH u).trunc n)⁻¹ * vecJet pts β ((mvoprPoly u).trunc n) := rfl
@[simp] theorem cdJetMatAux_zero : cdJetMatAux u pts β 0 = 0 := cdFamMat_zero u (multipolarL pts β)
/-- Christoffel–Darboux jet matrix `K_m(S) = cdJetMatAux u pts β (m + 1)` (Definition A.1(5)). -/
noncomputable def cdJetMat (m : ℕ) : Matrix (JetIdx D q β) (JetIdx D q β) ℂ :=
  cdJetMatAux u pts β (m + 1)
theorem cdJetMat_def (m : ℕ) : cdJetMat u pts β m = (vecJet pts β ((mvoprPoly u).trunc (m + 1)))ᵀ *
    ((choleskyH u).trunc (m + 1))⁻¹ * vecJet pts β ((mvoprPoly u).trunc (m + 1)) := rfl
end MultipolarDefs
section MultipolarThm
variable {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u) (pts : Fin q → Fin D → ℂ)
  (β : Fin q → Fin D →₀ ℕ) (ξ : Fin q → (Fin D →₀ ℕ) → ℂ)
include hu
theorem cdJetMat_eq_sum (m : ℕ) : cdJetMat u pts β m = ∑ k ∈ Finset.range (m + 1),
    (vecJet pts β (mvoprPoly u k))ᵀ * (choleskyH u k k)⁻¹ * vecJet pts β (mvoprPoly u k) :=
  cdFamMat_eq_sum hu (multipolarL pts β) m
/-- **Multipolar determinant identity**: `det G^{[n]} * det(I + Ξ K_{n-1}(S)) = det Ĝ^{[n]}`. -/
theorem det_momentMat_add_multipolar (n : ℕ) :
    ((momentMat u).trunc n).det * (1 + multipolarXi β ξ * cdJetMatAux u pts β n).det =
      ((momentMat (u + multipolarFunctional pts β ξ)).trunc n).det :=
  det_momentMat_add_factorized hu (L := multipolarL pts β) (multipolarFunctional_mul pts β ξ) n
/-- **Multipolar nonsingularity equivalence**: `u + v_S` is quasidefinite iff `I + Ξ K_{n-1}(S)` is
nonsingular for all `n`. -/
theorem isQuasiDefiniteFunctional_add_multipolar_iff :
    IsQuasiDefiniteFunctional (u + multipolarFunctional pts β ξ) ↔
      ∀ n : ℕ, IsUnit (1 + multipolarXi β ξ * cdJetMatAux u pts β n).det :=
  isQuasiDefiniteFunctional_add_factorized_iff hu (L := multipolarL pts β)
    (multipolarFunctional_mul pts β ξ)
theorem isQuasiDefiniteFunctional_add_multipolar_iff_cdJetMat :
    IsQuasiDefiniteFunctional (u + multipolarFunctional pts β ξ) ↔
      ∀ m : ℕ, IsUnit (1 + multipolarXi β ξ * cdJetMat u pts β m).det :=
  isQuasiDefiniteFunctional_add_factorized_iff_succ hu (L := multipolarL pts β)
    (multipolarFunctional_mul pts β ξ)
/-- Theorem A.1 (`\label{teo:discrete uvarov}`): quasideterminants for `P̂_{[n]}` and `Ĥ_{[n]}`. -/
theorem multipolar_perturbation
    (huv : IsQuasiDefiniteFunctional (u + multipolarFunctional pts β ξ)) :
    let vS := multipolarFunctional pts β ξ
    (∀ x : Fin D → ℂ, mvoprEval (u + vS) x 0 = mvoprEval u x 0) ∧
      (∀ (m : ℕ) (x : Fin D → ℂ), (Matrix.of fun α (_ : Unit) ↦ mvoprEval (u + vS) x (m + 1) α) =
        quasiDetLast (1 + multipolarXi β ξ * cdJetMat u pts β m)
          (multipolarXi β ξ * (polyJet pts β (cdKernelPoly u m x))ᵀ)
          (vecJet pts β (mvoprPoly u (m + 1))) (Matrix.of fun α _ ↦ mvoprEval u x (m + 1) α)) ∧
      (∀ n : ℕ, choleskyH (u + vS) n n = quasiDetLast (1 + multipolarXi β ξ * cdJetMatAux u pts β n)
        (-(multipolarXi β ξ * (vecJet pts β (mvoprPoly u n))ᵀ))
        (vecJet pts β (mvoprPoly u n)) (choleskyH u n n)) :=
  factorized_perturbation hu (L := multipolarL pts β) (multipolarFunctional_mul pts β ξ) huv
end MultipolarThm
end Multipolar
/-! ### Corollaries A.1 & A.2: 0D-Uvarov point-mass and dipole perturbations -/
section MassAndDipole
variable {D q : ℕ}
/-- Canonical equivalence `Fin q ≃ JetIdx D q (fun _ ↦ 0)` for pure mass perturbations. -/
def massJetEquiv (D q : ℕ) : Fin q ≃ JetIdx D q (fun _ ↦ 0) where
  toFun i := ⟨i, ⟨0, grlexLe_refl 0⟩⟩; invFun s := s.1; left_inv _ := rfl
  right_inv := fun ⟨_, α⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (by
    rcases α.2 with h | (hlt | ⟨hdeg, _⟩)
    · exact h.symm
    · simp at hlt
    · symm; simpa [Finsupp.degree_eq_zero_iff] using hdeg)))
@[simp, grind =] theorem massJetEquiv_apply (D q : ℕ) (i : Fin q) :
    massJetEquiv D q i = ⟨i, ⟨0, grlexLe_refl 0⟩⟩ := rfl
section MassDefs
variable (u : MomentFunctional D) (pts : Fin q → Fin D → ℂ) (ξ : Fin q → ℂ)
/-- Discrete point-mass perturbation `∑_{i=1}^q ξ_i δ(x - x_i)` sending `P` to `∑_i ξ_i P(x_i)`. -/
noncomputable def massFunctional : MomentFunctional D :=
  ∑ i : Fin q, ξ i • (aeval (R := ℂ) (pts i)).toLinearMap
@[simp, grind =] theorem massFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    massFunctional pts ξ P = ∑ i : Fin q, ξ i * eval (pts i) P := by simp [massFunctional]
theorem massFunctional_eq_multipolarFunctional :
    massFunctional pts ξ = multipolarFunctional pts (fun _ ↦ 0) (fun i _ ↦ ξ i) :=
  LinearMap.ext fun _ ↦ by
    rw [massFunctional_apply, multipolarFunctional_apply, ← (massJetEquiv D q).sum_comp]; simp
/-- Pivot matrix `I_q + (ξ_i K_m(x_i, x_j))_{i,j=1}^q` for 0D-Uvarov mass perturbations. -/
noncomputable def massPivotMat (m : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  1 + Matrix.of fun i j ↦ ξ i * cdKernel u m (pts i) (pts j)
@[simp, grind =] theorem massPivotMat_apply (m : ℕ) (i j : Fin q) :
    massPivotMat u pts ξ m i j = (if i = j then 1 else 0) + ξ i * cdKernel u m (pts i) (pts j) := by
  simp [massPivotMat, Matrix.one_apply]
private theorem mass_hv (f g : MvPolynomial (Fin D) ℂ) : massFunctional pts ξ (f * g) =
    ∑ r : Fin q, ∑ s : Fin q, evalL (pts r) f * Matrix.diagonal ξ r s * evalL (pts s) g := by
  rw [massFunctional_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ by
      rw [Matrix.diagonal_apply, ite_eq_right hj.symm, mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [evalL]; ring
end MassDefs
section MassThms
variable {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u) (pts : Fin q → Fin D → ℂ)
  (ξ : Fin q → ℂ)
include hu
private theorem massPivotMat_eq_cdFamMat (m : ℕ) :
    massPivotMat u pts ξ m = 1 + Matrix.diagonal ξ * cdFamMat u (fun i ↦ evalL (pts i)) (m + 1) :=
  Matrix.ext fun i j ↦ by
    rw [massPivotMat, cdFamMat_eq_sum hu, Matrix.add_apply, Matrix.add_apply]
    refine congrArg ((1 : Matrix (Fin q) (Fin q) ℂ) i j + ·) ?_
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.sum_apply, cdKernel_def, Finset.mul_sum,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [evalFam, evalL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, vecMatVec_def, mvoprEval_apply, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem isQuasiDefiniteFunctional_add_mass_iff :
    IsQuasiDefiniteFunctional (u + massFunctional pts ξ) ↔
      ∀ m : ℕ, IsUnit (massPivotMat u pts ξ m).det := by
  rw [isQuasiDefiniteFunctional_add_factorized_iff_succ hu (mass_hv pts ξ)]
  simp_rw [massPivotMat_eq_cdFamMat hu pts ξ]
/-- Corollary A.1 (0D-Uvarov mass perturbation): `Fin q` quasideterminants with `ξ_i K_m`. -/
theorem mass_perturbation (huv : IsQuasiDefiniteFunctional (u + massFunctional pts ξ)) :
    let v := massFunctional pts ξ
    (∀ x : Fin D → ℂ, mvoprEval (u + v) x 0 = mvoprEval u x 0) ∧
      (∀ (m : ℕ) (x : Fin D → ℂ), (Matrix.of fun α (_ : Unit) ↦ mvoprEval (u + v) x (m + 1) α) =
        quasiDetLast (massPivotMat u pts ξ m) (Matrix.of fun i _ ↦ ξ i * cdKernel u m (pts i) x)
          (Matrix.of fun α j ↦ mvoprEval u (pts j) (m + 1) α)
          (Matrix.of fun α _ ↦ mvoprEval u x (m + 1) α)) ∧
      (∀ m : ℕ, choleskyH (u + v) (m + 1) (m + 1) = quasiDetLast (massPivotMat u pts ξ m)
        (Matrix.of fun i α ↦ -ξ i * mvoprEval u (pts i) (m + 1) α)
        (Matrix.of fun α j ↦ mvoprEval u (pts j) (m + 1) α) (choleskyH u (m + 1) (m + 1))) := by
  obtain ⟨h0, hP, hH⟩ := factorized_perturbation hu (mass_hv pts ξ) huv
  refine ⟨h0, fun m x ↦ ?_, fun m ↦ ?_⟩
  · rw [hP m x, ← massPivotMat_eq_cdFamMat hu]; congr 1
    ext i ⟨⟩; rw [Matrix.diagonal_mul]; simp [evalFam, evalL, eval_cdKernelPoly]
  · rw [hH (m + 1), ← massPivotMat_eq_cdFamMat hu]; congr 1
    ext i α; rw [Matrix.neg_apply, Matrix.diagonal_mul]; simp [evalFam, evalL, mvoprEval_apply]
end MassThms
section DipoleDefs
variable (u : MomentFunctional D) (n : ℕ) (x y : Fin D → ℂ)
/-- Evaluated gradient matrix `∇ P_{[n]}(x)` of grade-`n` MVOPR. -/
noncomputable def mvoprGradEval (x : Fin D → ℂ) (n : ℕ) : Matrix (GradeIdx D n) (Fin D) ℂ :=
  Matrix.of fun α a ↦ eval x (pderiv a (mvoprPoly u n α))
@[simp, grind =] theorem mvoprGradEval_apply (α : GradeIdx D n) (a : Fin D) :
    mvoprGradEval u x n α a = eval x (pderiv a (mvoprPoly u n α)) := rfl
/-- Directional derivative `∇_ξ P_{[n]}(x) = ∑_a ξ_a ∂_{x_a} P_{[n]}(x)` of grade-`n` MVOPR. -/
noncomputable def mvoprDirEval (ξ x : Fin D → ℂ) (n : ℕ) : GradeIdx D n → ℂ :=
  fun α ↦ ∑ a : Fin D, ξ a * mvoprGradEval u x n α a
@[simp, grind =] theorem mvoprDirEval_apply (ξ : Fin D → ℂ) (α : GradeIdx D n) :
    mvoprDirEval u ξ x n α = ∑ a : Fin D, ξ a * mvoprGradEval u x n α a := rfl
/-- First-slot gradient `K_n^{(∇, 0)}(x, y)_a = ∂_{x_a} K_n(x, y)` (line 2937). -/
noncomputable def cdKernelGradX : Fin D → ℂ := fun a ↦ ∑ m ∈ Finset.range (n + 1),
  vecMatVec (fun α ↦ mvoprGradEval u x m α a) (choleskyH u m m)⁻¹ (mvoprEval u y m)
@[simp, grind =] theorem cdKernelGradX_apply (a : Fin D) : cdKernelGradX u n x y a = ∑ m ∈
    Finset.range (n + 1), vecMatVec (fun α ↦ mvoprGradEval u x m α a) (choleskyH u m m)⁻¹
      (mvoprEval u y m) := rfl
/-- Second-slot gradient `K_n^{(0, ∇)}(x, y)_b = ∂_{y_b} K_n(x, y)` (line 2940). -/
noncomputable def cdKernelGradY : Fin D → ℂ := fun b ↦ ∑ m ∈ Finset.range (n + 1),
  vecMatVec (mvoprEval u x m) (choleskyH u m m)⁻¹ (fun β ↦ mvoprGradEval u y m β b)
@[simp, grind =] theorem cdKernelGradY_apply (b : Fin D) : cdKernelGradY u n x y b = ∑ m ∈
    Finset.range (n + 1), vecMatVec (mvoprEval u x m) (choleskyH u m m)⁻¹
      (fun β ↦ mvoprGradEval u y m β b) := rfl
/-- Mixed Hessian `K_n^{(∇, ∇)}(x, y)_{a,b} = ∂²_{x_a y_b} K_n(x, y)` (line 2944). -/
noncomputable def cdKernelHess : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun a b ↦ ∑ m ∈
  Finset.range (n + 1), vecMatVec (fun α ↦ mvoprGradEval u x m α a) (choleskyH u m m)⁻¹
    (fun β ↦ mvoprGradEval u y m β b)
@[simp, grind =] theorem cdKernelHess_apply (a b : Fin D) : cdKernelHess u n x y a b = ∑ m ∈
    Finset.range (n + 1), vecMatVec (fun α ↦ mvoprGradEval u x m α a) (choleskyH u m m)⁻¹
      (fun β ↦ mvoprGradEval u y m β b) := rfl
/-- First-slot directional derivative `K_n^{(ξ, 0)}(x, y) = ∑_a ξ_a ∂_{x_a} K_n(x, y)`. -/
noncomputable def cdKernelDirX (ξ : Fin D → ℂ) : ℂ := ∑ a : Fin D, ξ a * cdKernelGradX u n x y a
theorem cdKernelDirX_def (ξ : Fin D → ℂ) :
    cdKernelDirX u n x y ξ = ∑ a : Fin D, ξ a * cdKernelGradX u n x y a := rfl
/-- Mixed directional-gradient row `K_n^{(ξ, ∇)}(x, y)_b = ∑_a ξ_a ∂²_{x_a y_b} K_n(x, y)`. -/
noncomputable def cdKernelDirGradY (ξ : Fin D → ℂ) : Fin D → ℂ :=
  fun b ↦ ∑ a : Fin D, ξ a * cdKernelHess u n x y a b
@[simp, grind =] theorem cdKernelDirGradY_apply (ξ : Fin D → ℂ) (b : Fin D) :
    cdKernelDirGradY u n x y ξ b = ∑ a : Fin D, ξ a * cdKernelHess u n x y a b := rfl
end DipoleDefs
section Dipole
variable (u : MomentFunctional D) (pts ξ : Fin q → Fin D → ℂ)
/-- Positive directional-derivative functional `v_{S_1}(P) = ∑_{i,a} ξ_{i,a} ∂_{x_a} P(x_i)`. -/
noncomputable def positiveDipoleFunctional : MomentFunctional D :=
  ∑ i : Fin q, ∑ a : Fin D, ξ i a • ((aeval (R := ℂ) (pts i)).toLinearMap.comp
    (hasseDeriv (Finsupp.single a 1)))
@[simp, grind =] theorem positiveDipoleFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    positiveDipoleFunctional pts ξ P = ∑ i : Fin q, ∑ a : Fin D, ξ i a * eval (pts i) (pderiv a P)
    := by simp [positiveDipoleFunctional, hasseDeriv_single_one]
/-- Distributional dipole perturbation `∑_{i=1}^q ∇_{ξ_i} δ(x - x_i) = -v_{S_1}` (line 2750). -/
noncomputable def dipoleFunctional : MomentFunctional D := positiveDipoleFunctional pts (-ξ)
theorem dipoleFunctional_def : dipoleFunctional pts ξ = positiveDipoleFunctional pts (-ξ) := rfl
@[simp] theorem dipoleFunctional_neg : dipoleFunctional pts (-ξ) = positiveDipoleFunctional pts ξ :=
  by simp [dipoleFunctional_def]
@[simp, grind =] theorem dipoleFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    dipoleFunctional pts ξ P = -∑ i : Fin q, ∑ a : Fin D, ξ i a * eval (pts i) (pderiv a P) := by
  simp [dipoleFunctional_def, Finset.sum_neg_distrib]
/-- `q(D + 1) × q(D + 1)` dipole pivot matrix `I + Ξ K_m(S_1)` on `Fin q × Option (Fin D)`. -/
noncomputable def dipolePivotMat (m : ℕ) :
    Matrix (Fin q × Option (Fin D)) (Fin q × Option (Fin D)) ℂ := 1 + Matrix.of fun (i, o₁) (j, o₂)
  ↦ o₁.elim (o₂.elim (cdKernelDirX u m (pts i) (pts j) (ξ i))
    (cdKernelDirGradY u m (pts i) (pts j) (ξ i))) (fun a ↦ o₂.elim
      (ξ i a * cdKernel u m (pts i) (pts j)) (fun b ↦ ξ i a * cdKernelGradY u m (pts i) (pts j) b))
theorem dipolePivotMat_def (m : ℕ) : dipolePivotMat u pts ξ m = 1 + Matrix.of fun (i, o₁) (j, o₂)
  ↦ o₁.elim (o₂.elim (cdKernelDirX u m (pts i) (pts j) (ξ i)) (cdKernelDirGradY u m (pts i)
    (pts j) (ξ i))) (fun a ↦ o₂.elim (ξ i a * cdKernel u m (pts i) (pts j))
      (ξ i a * cdKernelGradY u m (pts i) (pts j) ·)) := rfl
private noncomputable def dipoleL : Fin q × Option (Fin D) → MomentFunctional D
  | (i, none) => evalL (pts i) | (i, some a) => pderivL (pts i) a
private def dipoleXi : Matrix (Fin q × Option (Fin D)) (Fin q × Option (Fin D)) ℂ :=
  Matrix.of fun (i, o₁) (j, o₂) ↦ if i = j then
    o₁.elim (o₂.elim 0 (ξ i)) (fun a ↦ o₂.elim (ξ i a) (fun _ ↦ 0)) else 0
private theorem dipole_hv (f g : MvPolynomial (Fin D) ℂ) : positiveDipoleFunctional pts ξ (f * g) =
    ∑ r : Fin q × Option (Fin D), ∑ s : Fin q × Option (Fin D),
      dipoleL pts r f * dipoleXi ξ r s * dipoleL pts s g := by
  rw [positiveDipoleFunctional_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∀ o₁, (∑ s, dipoleL pts (i, o₁) f * dipoleXi ξ (i, o₁) s * dipoleL pts s g) =
      ∑ o₂, dipoleL pts (i, o₁) f * dipoleXi ξ (i, o₁) (i, o₂) * dipoleL pts (i, o₂) g := fun _ ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [dipoleXi, Ne.symm hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp_rw [hcol, Fintype.sum_option]; simp only [dipoleL, dipoleXi, evalL, LinearMap.coe_mk,
    AddHom.coe_mk, pderivL_apply, Option.elim, ite_true, Matrix.of_apply, mul_zero, zero_mul,
    zero_add, Finset.sum_const_zero, add_zero, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
    mul_add]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem dipoleXi_mul_apply {K : Type*} (M : Matrix (Fin q × Option (Fin D)) K ℂ) (i : Fin q)
    (o : Option (Fin D)) (c : K) : (dipoleXi ξ * M) (i, o) c =
      o.elim (∑ a : Fin D, ξ i a * M (i, some a) c) (fun a ↦ ξ i a * M (i, none) c) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i
    (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [dipoleXi, Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_univ i) h), Fintype.sum_option]; cases o <;> simp [dipoleXi]
end Dipole
section DipoleThms
variable {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u) (pts ξ : Fin q → Fin D → ℂ)
include hu
private theorem dipolePivotMat_eq_cdFamMat (m : ℕ) :
    dipolePivotMat u pts ξ m = 1 + dipoleXi ξ * cdFamMat u (dipoleL pts) (m + 1) := by
  have hjet : ∀ (j k : Fin q) (o₁ o₂ : Option (Fin D)),
      cdFamMat u (dipoleL pts) (m + 1) (j, o₁) (k, o₂) = o₁.elim
        (o₂.elim (cdKernel u m (pts j) (pts k)) (cdKernelGradY u m (pts j) (pts k)))
        (fun a ↦ o₂.elim (cdKernelGradX u m (pts j) (pts k) a)
          (cdKernelHess u m (pts j) (pts k) a)) := fun j k o₁ o₂ ↦ by
    rw [cdFamMat_eq_sum hu, Matrix.sum_apply]; cases o₁ <;> cases o₂ <;>
      simp only [Option.elim, cdKernel_def, cdKernelGradX_apply, cdKernelGradY_apply,
        cdKernelHess_apply] <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      (simp only [evalFam, dipoleL, evalL, LinearMap.coe_mk, AddHom.coe_mk, pderivL_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mvoprEval_apply,
        mvoprGradEval_apply, vecMatVec_def, Finset.sum_mul]; rw [Finset.sum_comm];
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  ext ⟨i, o₁⟩ ⟨j, o₂⟩; rw [dipolePivotMat_def, Matrix.add_apply, Matrix.add_apply, Matrix.of_apply,
    dipoleXi_mul_apply]; congr 1; cases o₁ <;> cases o₂ <;> simp [hjet, cdKernelDirX_def]
theorem isQuasiDefiniteFunctional_add_dipole_iff :
    IsQuasiDefiniteFunctional (u + dipoleFunctional pts ξ) ↔
      ∀ m : ℕ, IsUnit (dipolePivotMat u pts (-ξ) m).det := by
  rw [dipoleFunctional_def, isQuasiDefiniteFunctional_add_factorized_iff_succ hu (dipole_hv pts _)]
  simp_rw [dipolePivotMat_eq_cdFamMat hu pts (-ξ)]
/-- Corollary A.2 (0D-Uvarov dipole perturbation): quasideterminants for `u + ∑_i ∇_{ξ_i} δ`. -/
theorem dipole_perturbation (huv : IsQuasiDefiniteFunctional (u + dipoleFunctional pts ξ)) :
    let v := dipoleFunctional pts ξ
    let J := fun m ↦ Matrix.of fun α (j, o) ↦
      o.elim (mvoprEval u (pts j) (m + 1) α) (mvoprGradEval u (pts j) (m + 1) α)
    (∀ x : Fin D → ℂ, mvoprEval (u + v) x 0 = mvoprEval u x 0) ∧
      (∀ (m : ℕ) (x : Fin D → ℂ), (Matrix.of fun α (_ : Unit) ↦ mvoprEval (u + v) x (m + 1) α) =
        quasiDetLast (dipolePivotMat u pts (-ξ) m) (Matrix.of fun (i, o) _ ↦
          o.elim (cdKernelDirX u m (pts i) x (-ξ i)) (fun a ↦ -ξ i a * cdKernel u m (pts i) x))
          (J m) (Matrix.of fun α _ ↦ mvoprEval u x (m + 1) α)) ∧
      (∀ m : ℕ, choleskyH (u + v) (m + 1) (m + 1) = quasiDetLast (dipolePivotMat u pts (-ξ) m)
        (Matrix.of fun (i, o) α ↦ o.elim (-mvoprDirEval u (-ξ i) (pts i) (m + 1) α)
          (fun a ↦ ξ i a * mvoprEval u (pts i) (m + 1) α))
        (J m) (choleskyH u (m + 1) (m + 1))) := by
  dsimp only; rw [dipoleFunctional_def] at huv ⊢
  obtain ⟨h0, hP, hH⟩ := factorized_perturbation hu (dipole_hv pts (-ξ)) huv
  have hC : ∀ m, (Matrix.of fun α (j, o) ↦ o.elim (mvoprEval u (pts j) (m + 1) α)
      (mvoprGradEval u (pts j) (m + 1) α)) = evalFam (dipoleL pts) (mvoprPoly u (m + 1)) :=
    fun _ ↦ Matrix.ext fun _ ⟨_, o⟩ ↦ by cases o <;> simp [evalFam, dipoleL, evalL, mvoprEval_apply]
  refine ⟨h0, fun m x ↦ ?_, fun m ↦ ?_⟩
  · rw [hP m x, ← dipolePivotMat_eq_cdFamMat hu, ← hC m]; congr 1; ext ⟨i, o⟩ ⟨⟩
    have hpK : ∀ a : Fin D, pderivL (pts i) a (cdKernelPoly u m x) =
        cdKernelGradX u m (pts i) x a := fun a ↦ by
      rw [cdKernelPoly_def, cdKernelGradX_apply, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [map_sum, ← smul_eq_C_mul, map_smul, pderivL_apply, smul_eq_mul,
        mvoprGradEval_apply, vecMatVec_def]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.of_apply, dipoleXi_mul_apply]
    cases o <;> simp [evalFam, dipoleL, evalL, hpK, cdKernelDirX_def, eval_cdKernelPoly]
  · rw [hH (m + 1), ← dipolePivotMat_eq_cdFamMat hu, ← hC m]; congr 1; ext ⟨i, o⟩ α
    rw [Matrix.of_apply, Matrix.neg_apply, dipoleXi_mul_apply]
    cases o <;> simp [mvoprDirEval_apply, mvoprEval_apply]
end DipoleThms
end MassAndDipole
/-! ### Subsection A.2: 1D-Uvarov curve perturbations and separable Fredholm equations -/
section Curve
variable {D : ℕ}
/-- Perturbed MVOPR along the curve: `π̂_{[n]}(t) := P̂_{[n]}(γ(t))` (Definition A.2). -/
noncomputable def curvePiHat (u v : MomentFunctional D) (γ : ℝ → Fin D → ℂ) (n : ℕ) (t : ℝ) :
    GradeIdx D n → ℂ := mvoprEval (u + v) (γ t) n
@[simp, grind =] theorem curvePiHat_apply (u v : MomentFunctional D) (γ : ℝ → Fin D → ℂ) (n : ℕ)
    (t : ℝ) (α : GradeIdx D n) : curvePiHat u v γ n t α = mvoprEval (u + v) (γ t) n α := rfl
section CurveDefs
variable (u : MomentFunctional D) (μ : Measure ℝ) (γ : ℝ → Fin D → ℂ) (w : ℝ → ℂ)
  (hint : ∀ P : MvPolynomial (Fin D) ℂ, Integrable (fun t ↦ eval (γ t) P * w t) μ)
/-- 1D-Uvarov curve perturbation `⟨v, P⟩ = ∫ t, P(γ(t)) w(t) dμ(t)` (line 3083). -/
noncomputable def curveFunctional : MomentFunctional D where
  toFun P := ∫ t, eval (γ t) P * w t ∂μ
  map_add' P₁ P₂ := by simp only [map_add, add_mul]; exact integral_add (hint P₁) (hint P₂)
  map_smul' _ _ := by simp [mul_assoc, integral_const_mul]
@[simp, grind =] theorem curveFunctional_apply (P : MvPolynomial (Fin D) ℂ) :
    curveFunctional μ γ w hint P = ∫ t, eval (γ t) P * w t ∂μ := rfl
/-- Unperturbed MVOPR along the curve: `π_{[n]}(t) := P_{[n]}(γ(t))` (Definition A.2). -/
noncomputable def curvePi (n : ℕ) (t : ℝ) : GradeIdx D n → ℂ := mvoprEval u (γ t) n
@[simp, grind =] theorem curvePi_apply (n : ℕ) (t : ℝ) (α : GradeIdx D n) :
    curvePi u γ n t α = mvoprEval u (γ t) n α := rfl
/-- Separable scalar integral kernel `κ_m(t, s) := K_m(γ(t), γ(s)) w(s)` (Definition A.2). -/
noncomputable def curveKappa (m : ℕ) (t s : ℝ) : ℂ := cdKernel u m (γ t) (γ s) * w s
theorem curveKappa_def (m : ℕ) (t s : ℝ) :
    curveKappa u γ w m t s = cdKernel u m (γ t) (γ s) * w s := rfl
/-- Semi-infinite curve Gram matrix `A_{[k],[l]} = ∫ s, π_{[k]}(s) π_{[l]}(s)ᵀ w(s) dμ(s)`. -/
noncomputable def curveGramMat : GradedBlockMat D ℂ :=
  fun k l ↦ Matrix.of fun α β ↦ ∫ s, curvePi u γ k s α * curvePi u γ l s β * w s ∂μ
@[simp, grind =] theorem curveGramMat_apply (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    curveGramMat u μ γ w k l α β = ∫ s, curvePi u γ k s α * curvePi u γ l s β * w s ∂μ := rfl
/-- `[N]`-truncation of the curve Gram matrix in the top-left pivot block of Proposition A.2. -/
noncomputable def curveGramTrunc (N : ℕ) : Matrix (TruncIdx D N) (TruncIdx D N) ℂ :=
  (curveGramMat u μ γ w).trunc N
theorem curveGramTrunc_def (N : ℕ) :
    curveGramTrunc u μ γ w N = (curveGramMat u μ γ w).trunc N := rfl
@[simp, grind =] theorem curveGramTrunc_apply (N : ℕ) (i j : TruncIdx D N) :
    curveGramTrunc u μ γ w N i j =
      ∫ s, curvePi u γ i.grade.1 s i.idx * curvePi u γ j.grade.1 s j.idx * w s ∂μ := rfl
end CurveDefs
section CurveThms
variable {u : MomentFunctional D} (hu : IsQuasiDefiniteFunctional u) (μ : Measure ℝ)
  (γ : ℝ → Fin D → ℂ) (w : ℝ → ℂ) (hint : ∀ P, Integrable (fun t ↦ eval (γ t) P * w t) μ)
private theorem curveGramMat_eq_pairPolyVec :
    curveGramMat u μ γ w = pairPolyVec (curveFunctional μ γ w hint) (mvoprPoly u) (mvoprPoly u) :=
  GradedBlockMat.ext_entry fun _ _ _ _ ↦ by
    rw [curveGramMat_apply, pairPolyVec_apply, curveFunctional_apply]; simp [mvoprEval_apply]
include hu
/-- Separable Fredholm equation (`\label{eq:fredholm}`): `π̂ = π - ∫ κ • π̂`. -/
theorem curvePiHat_fredholm (huv : IsQuasiDefiniteFunctional (u + curveFunctional μ γ w hint))
    (n : ℕ) (t : ℝ) (α : GradeIdx D (n + 1)) :
    let v := curveFunctional μ γ w hint
    curvePiHat u v γ (n + 1) t α =
      curvePi u γ (n + 1) t α - ∫ s, curveKappa u γ w n t s * curvePiHat u v γ (n + 1) s α ∂μ := by
  have hsymm : ∀ x y, cdKernel u n x y = cdKernel u n y x := fun x y ↦ by
    rw [cdKernel_def, cdKernel_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← vecMatVec_transpose (mvoprEval u x k), (Matrix.inv_eq_left_inv (show
      ((choleskyH u k k)⁻¹)ᵀ * choleskyH u k k = 1 by
      conv_lhs => arg 2; rw [← hu.cholesky.2.1 k]
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (hu.isUnit_choleskyH k),
        Matrix.transpose_one])).symm]
  dsimp only; rw [curvePiHat_apply, curvePi_apply, additive_mvoprEval_succ hu huv n (γ t) α,
    curveFunctional_apply]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦
    by simp only [map_mul, eval_cdKernelPoly, hsymm (γ s) (γ t), curveKappa_def, curvePiHat_apply,
      mvoprEval_apply]; ring)
theorem det_choleskyH_add_curveGramTrunc (N : ℕ) : ((choleskyH u).trunc N +
    curveGramTrunc u μ γ w N).det = ((momentMat (u + curveFunctional μ γ w hint)).trunc N).det := by
  rw [curveGramTrunc_def, curveGramMat_eq_pairPolyVec μ γ w hint, det_choleskyH_add_pairPolyVec hu]
theorem isQuasiDefiniteFunctional_add_curve_iff :
    IsQuasiDefiniteFunctional (u + curveFunctional μ γ w hint) ↔
      ∀ N : ℕ, IsUnit ((choleskyH u).trunc N + curveGramTrunc u μ γ w N).det := by
  simp_rw [isQuasiDefiniteFunctional_iff, isQuasiDefiniteMat_def,
    ← det_choleskyH_add_curveGramTrunc hu μ γ w hint, isUnit_iff_ne_zero]
/-- Proposition A.2: explicit last-quasideterminant solution of `\eqref{eq:fredholm}`. -/
theorem curvePiHat_eq_quasiDetLast
    (huv : IsQuasiDefiniteFunctional (u + curveFunctional μ γ w hint)) (n : ℕ) (t : ℝ) :
    (Matrix.of fun α (_ : Unit) ↦ curvePiHat u (curveFunctional μ γ w hint) γ (n + 1) t α) =
      quasiDetLast ((choleskyH u).trunc (n + 1) + curveGramTrunc u μ γ w (n + 1))
        (Matrix.of fun (j : TruncIdx D (n + 1)) _ ↦ curvePi u γ j.grade.1 t j.idx)
        ((curveGramMat u μ γ w).rowBlock (n + 1) (n + 1))
        (Matrix.of fun α _ ↦ curvePi u γ (n + 1) t α) := by
  let v := curveFunctional μ γ w hint; let M := choleskyH u + curveGramMat u μ γ w
  have hL := isLowerUnitriangular_mvoprTrans u v
  have hsys : (mvoprTrans u v).rowBlock (n + 1) (n + 1) * M.trunc (n + 1) =
      -(curveGramMat u μ γ w).rowBlock (n + 1) (n + 1) := Matrix.ext fun α j ↦ by
    have h0 : ((mvoprTrans u v).mul M) (n + 1) j.grade.1 α j.idx = 0 := by
      rw [show M = pairPolyVec (u + v) (mvoprPoly u) (mvoprPoly u) by
          rw [show M = choleskyH u + curveGramMat u μ γ w from rfl,
            ← pairPolyVec_mvoprPoly_mvoprPoly hu, curveGramMat_eq_pairPolyVec μ γ w hint]
          exact GradedBlockMat.ext_entry fun _ _ _ _ ↦ rfl,
        ← pairPolyVec_mulVec_left (u + v) hL.1.isRowFinite, ← mvoprPoly_add_eq_mulVec,
        pairPolyVec_add_mvoprPoly huv, mul_of_isBlockDiag_left (isBlockDiag_choleskyH (u + v)),
        GradedBlockMat.transpose_apply, (isLowerUnitriangular_mvoprTrans (u + v) (-v)).1 j.grade.1
          (n + 1) j.grade.2, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_apply]
    rw [mul_apply_of_isLowerTriangular_left hL.1, Finset.sum_range_succ, hL.2 (n + 1),
      Matrix.one_mul, Matrix.add_apply, Matrix.sum_apply,
      show M (n + 1) j.grade.1 = (choleskyH u + curveGramMat u μ γ w) (n + 1) j.grade.1 from rfl,
      GradedBlockMat.add_apply, (isBlockDiag_choleskyH u) (n + 1) j.grade.1
        (Nat.ne_of_gt j.grade.2), zero_add] at h0
    simp only [Matrix.mul_apply, rowBlock_apply, trunc_apply, Matrix.neg_apply]
    rw [sum_truncIdx fun m δ ↦ (mvoprTrans u v) (n + 1) m α δ * M m j.grade.1 δ j.idx]
    exact eq_neg_of_add_eq_zero_left h0
  have hMtr : M.trunc (n + 1) = (choleskyH u).trunc (n + 1) + curveGramTrunc u μ γ w (n + 1) := rfl
  rw [quasiDetLast_eq_sub_mul, ← hMtr, sub_eq_add_neg, ← Matrix.neg_mul, ← Matrix.neg_mul,
    show -(curveGramMat u μ γ w).rowBlock (n + 1) (n + 1) * (M.trunc (n + 1))⁻¹ =
      (mvoprTrans u v).rowBlock (n + 1) (n + 1) by rw [← hsys,
        Matrix.mul_nonsing_inv_cancel_right _ _ (hMtr.symm ▸
          (isQuasiDefiniteFunctional_add_curve_iff hu μ γ w hint).mp huv (n + 1))]]
  ext α ⟨⟩; have hP := map_mvoprPoly_expand u v (evalL (γ t)) n α
  simp only [evalL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, curvePiHat_apply,
    curvePi_apply, mvoprEval_apply, Matrix.add_apply, Matrix.mul_apply, rowBlock_apply] at hP ⊢
  rw [hP, sum_truncIdx fun m δ ↦ mvoprTrans u v (n + 1) m α δ * eval (γ t) (mvoprPoly u m δ)]
/-- Proposition A.3: integral recovery of `P̂_{[n+1]}(x)` and `Ĥ_{[n]}` from `π̂_{[n]}(t)`. -/
theorem curve_perturbation (huv : IsQuasiDefiniteFunctional (u + curveFunctional μ γ w hint)) :
    let v := curveFunctional μ γ w hint
    (∀ x : Fin D → ℂ, mvoprEval (u + v) x 0 = mvoprEval u x 0) ∧
      (∀ (n : ℕ) (x : Fin D → ℂ) (α : GradeIdx D (n + 1)), mvoprEval (u + v) x (n + 1) α =
        mvoprEval u x (n + 1) α -
          ∫ t, curvePiHat u v γ (n + 1) t α * cdKernel u n (γ t) x * w t ∂μ) ∧
      (∀ (n : ℕ) (α β : GradeIdx D n), choleskyH (u + v) n n α β = choleskyH u n n α β +
        ∫ t, curvePiHat u v γ n t α * curvePi u γ n t β * w t ∂μ) := by
  dsimp only; refine ⟨additive_mvoprEval_zero _ _, fun n x α ↦ ?_, fun n α β ↦ ?_⟩
  · rw [additive_mvoprEval_succ hu huv n x α, curveFunctional_apply]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [eval_cdKernelPoly, mvoprEval_apply])
  · have hH := congrArg (fun M ↦ M α β) (additive_choleskyH hu huv n)
    rw [Matrix.add_apply, pairPolyVec_apply, curveFunctional_apply] at hH; rw [hH]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mvoprEval_apply])
end CurveThms
end Curve
end Papers.arxiv_1511_09129
