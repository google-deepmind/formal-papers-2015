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

public import Papers.arxiv_1511_09129.TodaKP
public import Papers.arxiv_1511_09129.OneDimReduction
public import Papers.arxiv_1511_09129.Uvarov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Standard-Axiom Counterexamples for Compiled Source Discrepancies

Standard-Lean-axioms counterexamples for compiled discrepancies in `main.tex`
(`arXiv:1511.09129v5`) documented under `## Formalization Notes` in
`Papers/arxiv-1511.09129/README.md` (except `zakharov_shabat_printed_sign_ne_zero`, in
`TodaLaxZS.lean`).
-/

public section

namespace Papers.arxiv_1511_09129

open MvPolynomial MeasureTheory
open scoped Matrix Topology

/-! ### Shared 1D uniform Lebesgue moment functional on `[0, 1]` -/

private theorem continuous_eval_real_oneDim (P : MvPolynomial (Fin 1) ℂ) :
    Continuous fun x : ℝ ↦ MvPolynomial.eval (fun _ ↦ (x : ℂ)) P := by
  induction P using MvPolynomial.induction_on' with
  | monomial _ _ =>
    simp_rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_one]; exact continuous_const.mul (Complex.continuous_ofReal.pow _)
  | add _ _ h₁ h₂ => simp_rw [map_add]; exact h₁.add h₂

private theorem continuous_finset_sum_c {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private theorem intervalIntegral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_cons_self i s)) (by
      simpa only [← Finset.sum_fn] using
        IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)]

private noncomputable def unitIntervalFunctional : MomentFunctional 1 where
  toFun P := ∫ x in (0 : ℝ)..1, MvPolynomial.eval (fun _ ↦ (x : ℂ)) P
  map_add' P₁ P₂ := by
    simp only [map_add]
    exact intervalIntegral.integral_add ((continuous_eval_real_oneDim P₁).intervalIntegrable 0 1)
      ((continuous_eval_real_oneDim P₂).intervalIntegrable 0 1)
  map_smul' c P := by
    simp only [RingHom.id_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      intervalIntegral.integral_const_mul, smul_eq_mul]

private theorem unitIntervalFunctional_X_pow (k : ℕ) :
    unitIntervalFunctional (MvPolynomial.X 0 ^ k) = 1 / ((k : ℂ) + 1) := by
  change (∫ x in (0 : ℝ)..1, MvPolynomial.eval (fun _ ↦ (x : ℂ)) (MvPolynomial.X 0 ^ k)) = _
  rw [show (fun x : ℝ ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ (x : ℂ)) (MvPolynomial.X 0 ^ k)) =
      fun x : ℝ ↦ ((x ^ k : ℝ) : ℂ) from funext fun x ↦ by simp,
    intervalIntegral.integral_ofReal, integral_pow]
  norm_num [one_pow, zero_pow (Nat.succ_ne_zero k)]

private theorem unitIntervalFunctional_one : unitIntervalFunctional 1 = 1 := by
  simpa using unitIntervalFunctional_X_pow 0

private theorem unitIntervalFunctional_X : unitIntervalFunctional (MvPolynomial.X 0) = 1 / 2 := by
  rw [show MvPolynomial.X (0 : Fin 1) = MvPolynomial.X 0 ^ 1 from (pow_one _).symm,
    unitIntervalFunctional_X_pow 1]; norm_num

private theorem re_quadForm_unitIntervalFunctional_pos {m : ℕ} (v : TruncIdx 1 m → ℂ)
    (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((momentMat unitIntervalFunctional).trunc m *ᵥ v)).re := by
  let P : Polynomial ℂ :=
    ∑ i : TruncIdx 1 m, Polynomial.C (star (v i)) * Polynomial.X ^ (i.grade : ℕ)
  have hinj : Function.Injective fun i : TruncIdx 1 m ↦ (i.grade : ℕ) := by
    rintro ⟨g₁, α₁⟩ ⟨g₂, α₂⟩ hg; cases Fin.ext hg; rw [Subsingleton.elim α₁ α₂]
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; intro h0
    have hc := congrArg (Polynomial.lcoeff ℂ (i₀.grade : ℕ)) h0; rw [map_zero, map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
    rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd
      (hinj h.symm) hji), mul_zero]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at hc; exact star_ne_zero.mpr hi₀ hc
  have hPev : ∀ x : ℂ, P.eval x = ∑ i : TruncIdx 1 m, star (v i) * x ^ (i.grade : ℕ) :=
    fun x ↦ by change (Polynomial.evalRingHom x) P = _; simp [P]
  have hquad : star v ⬝ᵥ ((momentMat unitIntervalFunctional).trunc m *ᵥ v) =
      ((∫ x in (0 : ℝ)..1, ‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have hint : ∀ i j : TruncIdx 1 m, IntervalIntegrable (fun x : ℝ ↦ star (v i) * v j *
        MvPolynomial.eval (fun _ ↦ (x : ℂ)) (monomialPolyVec 1 (i.grade : ℕ) i.idx *
          monomialPolyVec 1 (j.grade : ℕ) j.idx)) volume 0 1 := fun _ _ ↦
      (continuous_const.mul (continuous_eval_real_oneDim _)).intervalIntegrable 0 1
    have hnorm : (fun x : ℝ ↦ ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) = fun x : ℝ ↦ ∑ i : TruncIdx 1 m,
        ∑ j : TruncIdx 1 m, star (v i) * v j * MvPolynomial.eval (fun _ ↦ (x : ℂ))
          (monomialPolyVec 1 (i.grade : ℕ) i.idx * monomialPolyVec 1 (j.grade : ℕ) j.idx) := by
      ext x; have hconj : star (P.eval (x : ℂ)) =
          ∑ j : TruncIdx 1 m, v j * (x : ℂ) ^ (j.grade : ℕ) := by
        rw [hPev]; simp only [star_sum, star_mul', star_pow, Complex.star_def, Complex.conj_conj,
          Complex.conj_ofReal]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hconj, hPev,
        Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, monomialPolyVec_oneDim, monomialPolyVec_oneDim, map_pow, map_pow,
        MvPolynomial.eval_X]; ring
    rw [← intervalIntegral.integral_ofReal, hnorm, intervalIntegral_finset_sum_c Finset.univ
      (fun i x ↦ ∑ j : TruncIdx 1 m, star (v i) * v j * MvPolynomial.eval (fun _ ↦ (x : ℂ))
        (monomialPolyVec 1 (i.grade : ℕ) i.idx * monomialPolyVec 1 (j.grade : ℕ) j.idx)) 0 1
      (fun i _ ↦ by simpa only [← Finset.sum_fn] using
        IntervalIntegrable.sum Finset.univ (fun j _ ↦ hint i j))]
    simp_rw [intervalIntegral_finset_sum_c Finset.univ (fun j x ↦ star (v _) * v j *
      MvPolynomial.eval (fun _ ↦ (x : ℂ)) (monomialPolyVec 1 _ _ *
        monomialPolyVec 1 (j.grade : ℕ) j.idx)) 0 1 (fun j _ ↦ hint _ j)]
    rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [GradedBlockMat.trunc_apply, momentMat_def, pairPolyVec_apply]
    change star v i * ((∫ x in (0 : ℝ)..1, MvPolynomial.eval (fun _ ↦ (x : ℂ))
      (monomialPolyVec 1 (i.grade : ℕ) i.idx * monomialPolyVec 1 (j.grade : ℕ) j.idx)) * v j) = _
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    congr 1; ext x; dsimp only [star]; ring
  rw [hquad, Complex.ofReal_re]
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, 0 < ‖P.eval (c : ℂ)‖ ^ 2 := by
    by_contra hno; push Not at hno
    exact ((Set.Icc_infinite zero_lt_one).image Complex.ofReal_injective.injOn)
      ((P.roots.toFinset.finite_toSet).subset fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hno x hx) (sq_nonneg _))))
  exact intervalIntegral.integral_pos zero_lt_one ((show Continuous fun x : ℝ ↦ P.eval (x : ℂ) by
    simp_rw [hPev]; exact continuous_finset_sum_c _ _ fun _ _ ↦ continuous_const.mul
      (Complex.continuous_ofReal.pow _)).norm.pow 2).continuousOn (fun x _ ↦ sq_nonneg _)
    ⟨c, hc, hfc⟩

private theorem isQuasiDefiniteFunctional_of_re_quadForm_pos {D : ℕ} (u : MomentFunctional D)
    (hpos : ∀ m (v : TruncIdx D m → ℂ), v ≠ 0 →
      0 < (star v ⬝ᵥ ((momentMat u).trunc m *ᵥ v)).re) : IsQuasiDefiniteFunctional u := fun m ↦ by
  by_contra hdet; obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := hpos m v hv_ne; rw [hv_zero, dotProduct_zero, Complex.zero_re] at h; exact lt_irrefl 0 h

private theorem isQuasiDefiniteFunctional_unitInterval :
    IsQuasiDefiniteFunctional unitIntervalFunctional :=
  isQuasiDefiniteFunctional_of_re_quadForm_pos _ fun _ v hv ↦
    re_quadForm_unitIntervalFunctional_pos v hv

private theorem mvoprPoly_unitInterval_one :
    mvoprPoly unitIntervalFunctional 1 default = MvPolynomial.X 0 - MvPolynomial.C (1 / 2) := by
  have hu := isQuasiDefiniteFunctional_unitInterval
  obtain ⟨Q, hQ, heq⟩ := mvoprPoly_eq_monomial_add_lower unitIntervalFunctional 1 default
  have hsupp : ∀ γ ∈ Q.support, γ = 0 := fun γ hγ ↦ Finsupp.ext fun a ↦ by
    have hlt := hQ γ hγ; rw [Finsupp.degree_eq_sum, Fin.sum_univ_one] at hlt
    rw [Subsingleton.elim a 0]; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  have hQc : Q = MvPolynomial.C (Q.coeff 0) := by
    ext γ; by_cases hγ : γ = 0; · subst hγ; simp
    · rw [MvPolynomial.notMem_support_iff.mp (fun h ↦ hγ (hsupp γ h)), MvPolynomial.coeff_C,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hγ]
  have horth := (apply_mvoprPoly_of_lt hu (by omega : 0 < 1) default (default : GradeIdx 1 0)).2
  rw [monomialPolyVec_zero_grade, mul_one, heq, hQc, monomialPolyVec_oneDim, pow_one, map_add,
    unitIntervalFunctional_X, ← mul_one (MvPolynomial.C (Q.coeff 0)), ← smul_eq_C_mul, map_smul,
    unitIntervalFunctional_one, smul_eq_mul, mul_one] at horth
  have hcoeff : Q.coeff 0 = -(1 / 2 : ℂ) := by linear_combination horth
  rw [heq, hQc, hcoeff, monomialPolyVec_oneDim, pow_one, map_neg, sub_eq_add_neg]

private theorem choleskyH_unitInterval_zero_inv :
    (choleskyH unitIntervalFunctional 0 0)⁻¹ default default = 1 := by
  have h0 := (apply_mvoprPoly_diag isQuasiDefiniteFunctional_unitInterval 0 default default).1
  rw [mvoprPoly_zero_grade, mul_one, unitIntervalFunctional_one] at h0
  rw [show choleskyH unitIntervalFunctional 0 0 = 1 from by ext α β; rw [Subsingleton.elim α
    default, Subsingleton.elim β default, ← h0, Matrix.one_apply_eq], inv_one, Matrix.one_apply_eq]

private theorem choleskyH_unitInterval_one :
    choleskyH unitIntervalFunctional 1 1 default default = 1 / 12 := by
  have h := (apply_mvoprPoly_diag isQuasiDefiniteFunctional_unitInterval 1 default default).2
  rw [mvoprPoly_unitInterval_one, monomialPolyVec_oneDim, pow_one, sub_mul, map_sub,
    MvPolynomial.C_mul', map_smul, smul_eq_mul, ← sq, unitIntervalFunctional_X_pow 2,
    unitIntervalFunctional_X] at h; linear_combination -h

private theorem choleskyH_unitInterval_one_inv :
    (choleskyH unitIntervalFunctional 1 1)⁻¹ default default = 12 := by
  rw [Matrix.inv_eq_right_inv (A := choleskyH unitIntervalFunctional 1 1) (B := (12 : ℂ) • 1)
    (by ext α β; rw [Subsingleton.elim α default, Subsingleton.elim β default, Matrix.mul_apply,
      Fintype.sum_unique, choleskyH_unitInterval_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]; norm_num), Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]

private theorem mvoprEval_unitInterval_one (x : Fin 1 → ℂ) :
    mvoprEval unitIntervalFunctional x 1 default = x 0 - 1 / 2 := by
  rw [mvoprEval_apply, mvoprPoly_unitInterval_one, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C]

private theorem cdKernel_unitInterval_zero (x y : Fin 1 → ℂ) :
    cdKernel unitIntervalFunctional 0 x y = 1 := by
  simp only [cdKernel_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, vecMatVec_def,
    Finset.univ_unique, Finset.sum_singleton, mvoprEval_zero_grade, choleskyH_unitInterval_zero_inv,
      mul_one]

/-! ### Counterexamples 1–5 (`main.tex:367, 626, 1210, 1524, 1712`) -/

/-- Counterexample to `N_k = 1 + |[2]| + ⋯ + |[k]| = \binom{D + k}{D}` (`main.tex`, line 367). -/
theorem counterexample_gradeOne_omitted_sum :
    1 + Fintype.card (GradeIdx 2 2) ≠ Nat.choose (2 + 2) 2 ∧
      ∑ j ∈ Finset.range 3, Fintype.card (GradeIdx 2 j) = Nat.choose 4 2 :=
  ⟨by rw [card_gradeIdx (by omega) 2]; decide,
   by simpa [polyDim_def] using polyDim_eq_choose (D := 2) (by omega) 2⟩

/-- Counterexample to Prop 1.5(2) (`main.tex`, line 626) with Hermitian conjugate `^\dagger`. -/
theorem counterexample_christoffel_darboux_dagger :
    ∃ u : MomentFunctional 1, IsQuasiDefiniteFunctional u ∧
      let dir : Fin 1 → ℂ := ![1]; let x : Fin 1 → ℂ := ![Complex.I]; let y : Fin 1 → ℂ := ![0]
      (∑ a : Fin 1, dir a * (x a - y a)) * cdKernel u 0 x y ≠
        vecMatVec (fun α ↦ star (mvoprEval u x 1 α))
          ((dirSpectral 1 dir 0 1)ᵀ * (choleskyH u 0 0)⁻¹) (mvoprEval u y 0) -
        vecMatVec (fun α ↦ star (mvoprEval u x 0 α))
          ((choleskyH u 0 0)⁻¹ * dirSpectral 1 dir 0 1) (mvoprEval u y 1) := by
  refine ⟨unitIntervalFunctional, isQuasiDefiniteFunctional_unitInterval, ?_⟩; dsimp only
  have hdir : dirSpectral 1 ![1] 0 1 default default = 1 := by
    rw [dirSpectral_def, Fin.sum_univ_one]; simp [spectralMat_apply, show (default :
      GradeIdx 1 0).val + Finsupp.single 0 1 = (default : GradeIdx 1 1).val from by
      rw [Subsingleton.elim (default : GradeIdx 1 0) (GradeIdx.zero 1),
        Subsingleton.elim (default : GradeIdx 1 1) (GradeIdx.oneDimElem 1)]; simp]
  rw [cdKernel_unitInterval_zero]; simp only [Matrix.cons_val_zero, one_mul, mul_one, vecMatVec_def,
    Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, Matrix.transpose_apply,
    mvoprEval_zero_grade, star_one, choleskyH_unitInterval_zero_inv, hdir,
    mvoprEval_unitInterval_one]; norm_num [Complex.star_def, Complex.ext_iff]

/-- Counterexample to the printed sign `(-1)^{m_2 + 1}` in Subsec 2.4 (`main.tex`, line 1210). -/
theorem counterexample_1d_geronimus_sign :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![1]; let B : Matrix (Fin 1) (Fin 1) ℂ := !![1]
    let C : Matrix (Fin 1) (Fin 1) ℂ := !![1]; let D_blk : Matrix (Fin 1) (Fin 1) ℂ := !![0]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 0]
    quasiDetLast A B C D_blk 0 0 = M.det / A.det ∧ M.det / A.det ≠
      (-1 : ℂ) ^ (1 + 1) * ((M.submatrix Fin.succ Fin.castSucc).det / A.det) * 1 := by
  dsimp only
  rw [show quasiDetLast (!![1] : Matrix (Fin 1) (Fin 1) ℂ) (!![1] : Matrix (Fin 1) (Fin 1) ℂ)
      (!![1] : Matrix (Fin 1) (Fin 1) ℂ) (!![0] : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = -1 from by
      rw [show (!![1] : Matrix (Fin 1) (Fin 1) ℂ) = 1 from by
        ext i j; fin_cases i; fin_cases j; rfl]
      simp [quasiDetLast_apply],
    show (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = -1 from by simp [Matrix.det_fin_two],
    show (!![1] : Matrix (Fin 1) (Fin 1) ℂ).det = 1 from by simp,
    show ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).submatrix Fin.succ Fin.castSucc).det = 1
      from by rw [Matrix.det_unique]; simp]; norm_num

/-- Counterexample to the block `R_{[k],[k]}` in Theorem 3.1 (`main.tex`, line 1524). -/
theorem counterexample_cgu_reduced_block :
    Fintype.card (GradeIdx 2 (1 + 1)) ≠ Fintype.card (GradeIdx 2 1) ∧
      ∃ u uCheck : MomentFunctional 1, IsQuasiDefiniteFunctional u ∧
        IsQuasiDefiniteFunctional uCheck ∧ IsGeronimusTransform 1 u uCheck ∧
        geronimusR u uCheck (0 + 1) 0 default default ≠
          geronimusR u uCheck 0 0 default default := by
  refine ⟨by rw [card_gradeIdx (by omega) 2, card_gradeIdx (by omega) 1]; decide,
    unitIntervalFunctional, unitIntervalFunctional, isQuasiDefiniteFunctional_unitInterval,
    isQuasiDefiniteFunctional_unitInterval, by rw [isGeronimusTransform_iff, polyMulFunctional_one],
    ?_⟩
  rw [Nat.zero_add, show geronimusR unitIntervalFunctional unitIntervalFunctional 1 0 default
    default = 0 from by rw [geronimusR_apply]; exact (apply_mvoprPoly_of_lt
      isQuasiDefiniteFunctional_unitInterval (by omega : 0 < 1) default default).2,
    show geronimusR unitIntervalFunctional unitIntervalFunctional 0 0 default default = 1 from by
      rw [geronimusR_apply, mvoprPoly_zero_grade, monomialPolyVec_zero_grade, mul_one,
        unitIntervalFunctional_one]]; exact zero_ne_one

/-- Counterexample to the printed sign `(-1)^{k + m_2}` in Subsec 3.3 (`main.tex`, line 1712). -/
theorem counterexample_1d_cgu_sign :
    (-1 : ℂ) ^ (2 + 1) ≠ (-1 : ℂ) ^ (1 + 1) ∧
      ∃ u : MomentFunctional 1, IsQuasiDefiniteFunctional u ∧
        let F : ℕ → Fin 2 → ℂ := fun l c ↦ if c = 0 then 1 else (l : ℂ)
        let H₁ := choleskyH u 1 1 default default
        let A : Matrix (Fin 2) (Fin 2) ℂ := bandMat1D F 1 2
        let B : Matrix (Fin 2) Unit ℂ := Matrix.of fun r _ ↦ if r.1 = 0 then H₁ else 0
        let C : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ c ↦ F 3 c
        let ratio := (bandMat1D F 2 2).det / A.det
        quasiDetLast A B C 0 () () = (-1 : ℂ) ^ (1 + 1) * ratio * H₁ ∧
          quasiDetLast A B C 0 () () ≠ (-1 : ℂ) ^ (2 + 1) * ratio * H₁ := by
  refine ⟨by norm_num, unitIntervalFunctional, isQuasiDefiniteFunctional_unitInterval, ?_⟩
  dsimp only; let F : ℕ → Fin 2 → ℂ := fun l c ↦ if c = 0 then 1 else (l : ℂ)
  let A : Matrix (Fin 2) (Fin 2) ℂ := bandMat1D F 1 2
  let B : Matrix (Fin 2) Unit ℂ :=
    Matrix.of fun r _ ↦ if r.1 = 0 then choleskyH unitIntervalFunctional 1 1 default default else 0
  let C : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ c ↦ F 3 c
  have hA_eq : A = !![1, 1; 1, 2] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, F]
  have hAinv : A⁻¹ = !![2, -1; -1, 1] := Matrix.inv_eq_right_inv (by
    rw [hA_eq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply])
  have hqd : quasiDetLast A B C 0 () () = choleskyH unitIntervalFunctional 1 1 default default := by
    rw [quasiDetLast_apply, Matrix.zero_apply, Fin.sum_univ_two, show (C * A⁻¹) () 0 = -1 by
      rw [Matrix.mul_apply, Fin.sum_univ_two, hAinv]; simp [C, F]; norm_num]; simp [B]
  rw [hqd, show A.det = 1 by rw [hA_eq, Matrix.det_fin_two]; norm_num,
    show (bandMat1D F 2 2).det = 1 by rw [show bandMat1D F 2 2 = !![1, 2; 1, 3] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [F], Matrix.det_fin_two]; norm_num,
    choleskyH_unitInterval_one]; exact ⟨by norm_num, by norm_num⟩

/-! ### Counterexamples 6–7 (`main.tex:2147, 2219`) -/

private theorem isLowerUnitriangular_one' (D : ℕ) : (1 : GradedBlockMat D ℂ).IsLowerUnitriangular :=
  ⟨fun _ _ h ↦ GradedBlockMat.one_apply_of_ne h.ne, fun _ ↦ GradedBlockMat.one_apply_diag _⟩

private theorem unitriInv_one' (D : ℕ) : (1 : GradedBlockMat D ℂ).unitriInv = 1 := by
  rw [← GradedBlockMat.one_mul (1 : GradedBlockMat D ℂ).unitriInv]
  exact GradedBlockMat.mul_unitriInv (isLowerUnitriangular_one' D)

private theorem gaussBorelS₁_of_isUpperTriangular {D : ℕ} {G : GradedBlockMat D ℂ}
    (hG : G.IsUpperTriangular) : gaussBorelS₁ G = 1 := by
  have hrb : ∀ k : ℕ, (gaussBorelS₁ G).rowBlock k k = 0 := fun k ↦ by
    rw [gaussBorelS₁_rowBlock, show G.rowBlock k k = 0 from Matrix.ext fun α j ↦ by
      change G k j.grade.1 α j.idx = 0; rw [hG k j.grade.1 j.grade.2, Matrix.zero_apply],
      neg_zero, Matrix.zero_mul]
  refine GradedBlockMat.ext fun k l ↦ ?_; rcases lt_trichotomy l k with hlt | rfl | hgt
  · rw [GradedBlockMat.one_apply_of_ne hlt.ne.symm]; ext α β
    exact ((GradedBlockMat.rowBlock_apply (gaussBorelS₁ G) k k α ⟨⟨l, hlt⟩, β⟩).symm.trans
      (congrFun (congrFun (hrb k) α) ⟨⟨l, hlt⟩, β⟩)).trans (Matrix.zero_apply _ _)
  · rw [GradedBlockMat.one_apply_diag, (isLowerUnitriangular_gaussBorelS₁ G).2 l]
  · rw [GradedBlockMat.one_apply_of_ne hgt.ne, (isLowerUnitriangular_gaussBorelS₁ G).1 k l hgt]

private theorem todaS₁_one_right_zero {D : ℕ} (t₁ : TimeSeq D) :
    todaS₁ (1 : GradedBlockMat D ℂ) t₁ 0 = 1 := by
  rw [todaS₁_def, todaGram_def, neg_zero, vacuumWave_zero, GradedBlockMat.transpose_one,
    GradedBlockMat.mul_one, GradedBlockMat.mul_one]
  exact gaussBorelS₁_of_isUpperTriangular (isUpperTriangular_vacuumWave t₁)

private theorem gb_one_fact :
    todaH (1 : GradedBlockMat 1 ℂ) 0 0 = 1 ∧ todaS₂ (1 : GradedBlockMat 1 ℂ) 0 0 = 1 := by
  have h := (isGaussBorelFactorization_of_isQuasiDefiniteMat (D := 1) (G := 1) fun _ ↦ by
    simp).unique ⟨isLowerUnitriangular_one' 1, isLowerUnitriangular_one' 1,
    GradedBlockMat.isBlockDiag_one, fun _ ↦ by simp, by rw [unitriInv_one',
      GradedBlockMat.transpose_one, GradedBlockMat.mul_one, GradedBlockMat.mul_one]⟩
  exact ⟨by simpa [todaH_def] using h.2.1, by rw [todaS₂_def, todaGram_zero]; exact h.2.2⟩

/-- Counterexample to Prop 4.7 (`main.tex`, line 2147) with omitted `*` superscripts. -/
theorem counterexample_adjoint_baker_star_omitted :
    let G : GradedBlockMat 1 ℂ := 1; let t₁ : TimeSeq 1 := 0; let t₂ : TimeSeq 1 := 0
    let α : Fin 1 →₀ ℕ := Finsupp.single 0 1; let z : Fin 1 → ℂ := ![2]
    pderivBlockVec₁ α (fun s₁ s₂ ↦ adjBaker₁ G s₁ s₂ z) t₁ t₂ ≠
        -((zsMat₁ G t₁ t₂ α).transpose.mulVec (baker₁ G t₁ t₂ z)) ∧
      pderivBlockVec₂ α (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ ≠
        -((zsMat₂ G t₁ t₂ α).transpose.mulVec (adjBaker₁ G t₁ t₂ z)) := by
  dsimp only; let α : Fin 1 →₀ ℕ := Finsupp.single 0 1; let z : Fin 1 → ℂ := ![2]
  have hα_ne : α ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hm1 : monomialStarVec z 1 default = 1 / 4 := by
    simp only [monomialStarVec_apply, Fin.prod_univ_one, z, Matrix.cons_val_zero,
      Subsingleton.elim (default : GradeIdx 1 1) (GradeIdx.oneDimElem 1), GradeIdx.val_oneDimElem,
      MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.single_eq_same, pow_one]; norm_num
  have h01_idx : (default : GradeIdx 1 0).val + α = (default : GradeIdx 1 1).val := by
    rw [Subsingleton.elim (default : GradeIdx 1 0) (GradeIdx.zero 1),
      Subsingleton.elim (default : GradeIdx 1 1) (GradeIdx.oneDimElem 1)]; simp [α]
  refine ⟨?_, ?_⟩
  · intro heq; have h1 := congrFun (congrFun heq 1) default
    have hLHS : pderivBlockVec₁ α (fun s₁ s₂ ↦ adjBaker₁ 1 s₁ s₂ z) 0 0 1 default = -(1 / 2) := by
      rw [pderivBlockVec₁_apply, show (fun s : ℂ ↦ adjBaker₁ 1 (Function.update (0 : TimeSeq 1) α
          ((0 : TimeSeq 1) α + s)) 0 z 1 default) = fun s : ℂ ↦ (-s) * (1 / 2) + 1 / 4 from
        (funext fun s ↦ by
          let s₁ := Function.update (0 : TimeSeq 1) α ((0 : TimeSeq 1) α + s)
          have hs1_neg : -s₁ = Function.update (0 : TimeSeq 1) α (-s) := by
            ext δ; by_cases hδ : δ = α <;> simp [s₁, hδ]
          have hW : waveMat₁Inv (1 : GradedBlockMat 1 ℂ) s₁ 0 = vacuumWave (-s₁) := by
            rw [waveMat₁Inv_def, todaS₁_one_right_zero, unitriInv_one', GradedBlockMat.mul_one]
          have hU : ((vacuumWave (-s₁)).transpose).IsLowerTriangular :=
            GradedBlockMat.isLowerTriangular_transpose_iff.mpr (isUpperTriangular_vacuumWave (-s₁))
          rw [adjBaker₁_def, hW, GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite hU.isRowFinite,
            GradedBlockMat.mulVec_apply_of_isLowerTriangular hU, Finset.sum_range_succ,
            Finset.sum_range_one, Fintype.sum_unique, Fintype.sum_unique]
          have hs0 : (-s₁) 0 = 0 := by rw [hs1_neg, Function.update_of_ne hα_ne.symm]; rfl
          have h01 : vacuumWave (-s₁) 0 1 default default = -s := by
            rw [vacuumWave_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (show (default :
              GradeIdx 1 0).val ≤ (default : GradeIdx 1 1).val by rw [← h01_idx]; exact le_self_add)
              h), show (default : GradeIdx 1 1).val - (default : GradeIdx 1 0).val = α from by
              rw [← h01_idx, add_tsub_cancel_left], waveCoeff_def, hs0, Complex.exp_zero, one_mul,
              show α.degree = 1 by simp [α], Finset.sum_range_succ, Finset.sum_range_one,
              Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, one_mul,
              hs1_neg, genCoeff_update_zero_single hα_ne (-s) 0 α,
              genCoeff_update_zero_single hα_ne (-s) 1 α]; simp [hα_ne]
          have h11 : vacuumWave (-s₁) 1 1 default default = 1 := by
            rw [vacuumWave_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hs0,
              Complex.exp_zero]
          have hm0 : monomialStarVec z 0 default = 1 / 2 := by
            simp only [monomialStarVec_apply, Fin.prod_univ_one, z, Matrix.cons_val_zero,
              Subsingleton.elim (default : GradeIdx 1 0) (GradeIdx.zero 1), GradeIdx.val_zero,
              MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]; norm_num
          rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply,
            GradedBlockMat.transpose_apply, Matrix.transpose_apply, h01, h11, hm0, hm1]
          simp [smul_eq_mul]),
        show (fun s : ℂ ↦ (-s) * (1 / 2) + 1 / 4) = fun s ↦ (-id) s * (1 / 2) + 1 / 4 from rfl,
        (((hasDerivAt_id (0 : ℂ)).neg.mul_const (1 / 2 : ℂ)).add_const (1 / 4 : ℂ)).deriv]
      norm_num
    have hRHS : (-((zsMat₁ 1 0 0 α).transpose.mulVec (baker₁ 1 0 0 z))) 1 default = -1 := by
      have hB : baker₁ (1 : GradedBlockMat 1 ℂ) 0 0 z = monomialEvalVec z := by
        rw [baker₁_eq_exp_smul_todaEval₁ 1 isEntireTime_zero 0 z, evalTimeSeries_zero,
          Complex.exp_zero, one_smul, todaEval₁_def, todaPoly₁_def,
          evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ 1 0 0).1.isRowFinite,
          todaS₁_one_right_zero 0, GradedBlockMat.one_mulVec, evalPolyVec_monomialPolyVec]
      have hZ : zsMat₁ (1 : GradedBlockMat 1 ℂ) 0 0 α = spectralPow 1 α := by
        rw [zsMat₁_def, laxPow₁_def, todaS₁_one_right_zero 0, unitriInv_one',
          GradedBlockMat.one_mul, GradedBlockMat.mul_one]
        ext k l β γ; rw [GradedBlockMat.upperPart_apply]; by_cases hkl : k ≤ l
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkl h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl,
            spectralPow_eq_zero_of_ne (by simp [α]; omega), Matrix.zero_apply]
      rw [GradedBlockVec.neg_apply, hB, hZ, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish _ _
        (N := 1) (fun _ _ ↦ by rw [GradedBlockMat.transpose_apply,
          spectralPow_eq_zero_of_ne (by simp [α]; omega), Matrix.transpose_zero]),
        Finset.sum_range_one, Fintype.sum_unique, GradedBlockMat.transpose_apply,
        Matrix.transpose_apply, spectralPow_apply, monomialEvalVec_zero_grade]; simp [h01_idx]
    rw [hLHS, hRHS] at h1; norm_num at h1
  · intro heq; have h0 := congrFun (congrFun heq 0) default
    have hLHS : pderivBlockVec₂ α (fun s₁ s₂ ↦ baker₁ 1 s₁ s₂ z) 0 0 0 default = 0 := by
      rw [pderivBlockVec₂_apply, show (fun s : ℂ ↦ baker₁ 1 0 (Function.update (0 : TimeSeq 1) α
          ((0 : TimeSeq 1) α + s)) z 0 default) = fun _ ↦ 1 from (funext fun _ ↦ by
        rw [baker₁_eq_exp_smul_todaEval₁ 1 isEntireTime_zero _ z, evalTimeSeries_zero,
          Complex.exp_zero, one_smul, todaEval₁_def, todaPoly₁_def,
          evalPolyVec_mulVec_of_isRowFinite (isLowerUnitriangular_todaS₁ 1 0 _).1.isRowFinite,
          GradedBlockMat.mulVec_apply_of_isLowerTriangular (isLowerUnitriangular_todaS₁ 1 0 _).1,
          Finset.sum_range_one, Fintype.sum_unique, (isLowerUnitriangular_todaS₁ 1 0 _).2 0,
          Matrix.one_apply_eq, one_smul, evalPolyVec_monomialPolyVec, monomialEvalVec_zero_grade]),
        deriv_const]
    have hRHS :
        (-((zsMat₂ 1 0 0 α).transpose.mulVec (adjBaker₁ 1 0 0 z))) 0 default = -(1 / 4) := by
      have hA : adjBaker₁ (1 : GradedBlockMat 1 ℂ) 0 0 z = monomialStarVec z := by
        rw [adjBaker₁_def, waveMat₁Inv_def, todaS₁_one_right_zero 0, unitriInv_one', neg_zero,
          vacuumWave_zero, GradedBlockMat.mul_one, GradedBlockMat.transpose_one,
          GradedBlockMat.tsumVec_eq_mulVec_of_isRowFinite
            (isLowerUnitriangular_one' 1).1.isRowFinite, GradedBlockMat.one_mulVec]
      have hZ : (zsMat₂ (1 : GradedBlockMat 1 ℂ) 0 0 α).transpose = spectralPow 1 α := by
        have hts2 : tildeS₂ (1 : GradedBlockMat 1 ℂ) 0 0 = 1 := by
          rw [tildeS₂_def, gb_one_fact.1, gb_one_fact.2, unitriInv_one',
            GradedBlockMat.transpose_one, GradedBlockMat.mul_one]
        have hts2_inv : tildeS₂Inv (1 : GradedBlockMat 1 ℂ) 0 0 = 1 := by
          rw [tildeS₂Inv_def, gb_one_fact.2, gb_one_fact.1, GradedBlockMat.transpose_one,
            GradedBlockMat.one_mul]; ext k l; by_cases hkl : k = l
          · subst hkl; simp [GradedBlockMat.blockDiagInv_apply_diag]
          · simp [GradedBlockMat.blockDiagInv_apply_of_ne _ hkl, GradedBlockMat.one_apply_of_ne hkl]
        rw [zsMat₂_def, laxPow₂_def, hts2, hts2_inv, GradedBlockMat.one_mul, GradedBlockMat.mul_one]
        ext k l β γ; rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply,
          GradedBlockMat.strictLowerPart_apply]; by_cases hkl : k < l
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkl h, GradedBlockMat.transpose_apply,
            Matrix.transpose_apply]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, Matrix.zero_apply,
            spectralPow_eq_zero_of_ne (by simp [α]; omega), Matrix.zero_apply]
      rw [GradedBlockVec.neg_apply, hA, hZ, GradedBlockMat.mulVec_apply_eq_sum_of_row_vanish _ _
        (N := 2) (fun _ _ ↦ spectralPow_eq_zero_of_ne (by simp [α]; omega)), Finset.sum_range_succ,
        Finset.sum_range_one, Fintype.sum_unique, Fintype.sum_unique, spectralPow_eq_zero_of_ne
        (by simp [α]), Matrix.zero_apply, spectralPow_apply, ite_eq_left_iff.mpr fun h ↦ absurd
        h01_idx h, hm1]; simp [smul_eq_mul]
    rw [hLHS, hRHS] at h0; norm_num at h0

/-- Counterexample to Prop 4.9 (`main.tex`, line 2219) with mixed `t_{1,a}, t_{2,b}`. -/
theorem counterexample_kp_mixed_deriv :
    let G : GradedBlockMat 1 ℂ := 1; let t₁ : TimeSeq 1 := 0; let t₂ : TimeSeq 1 := 0
    let a : Fin 1 := 0; let b : Fin 1 := 0; let z : Fin 1 → ℂ := ![1]
    pderivBlockVec₁ (Finsupp.single a 1 + Finsupp.single b 1)
        (fun s₁ s₂ ↦ baker₁ G s₁ s₂ z) t₁ t₂ ≠
      pderivBlockVec₁ (Finsupp.single a 1) (fun s₁ s₂ ↦ pderivBlockVec₂ (Finsupp.single b 1)
        (fun r₁ r₂ ↦ baker₁ G r₁ r₂ z) s₁ s₂) t₁ t₂ +
        (kpMatU G t₁ t₂ a b).mulVec (baker₁ G t₁ t₂ z) := by
  dsimp only; let e₀ : Fin 1 →₀ ℕ := Finsupp.single 0 1; let e₂ : Fin 1 →₀ ℕ := e₀ + e₀
  let z : Fin 1 → ℂ := ![1]; intro heq; have h0 := congrFun (congrFun heq 0) default
  have hb0 : ∀ (s₁ s₂ : TimeSeq 1), IsEntireTime s₁ → baker₁ (1 : GradedBlockMat 1 ℂ) s₁ s₂ z 0
      default = Complex.exp (evalTimeSeries s₁ z) := fun s₁ s₂ hs₁ ↦ by
    rw [baker₁_eq_exp_smul_todaEval₁ 1 hs₁ s₂ z, GradedBlockVec.smul_apply, smul_eq_mul,
      todaEval₁_def, todaPoly₁_def, evalPolyVec_mulVec_of_isRowFinite
        (isLowerUnitriangular_todaS₁ 1 s₁ s₂).1.isRowFinite,
      GradedBlockMat.mulVec_apply_of_isLowerTriangular (isLowerUnitriangular_todaS₁ 1 s₁ s₂).1,
      Finset.sum_range_one, Fintype.sum_unique, (isLowerUnitriangular_todaS₁ 1 s₁ s₂).2 0,
      Matrix.one_apply_eq, one_smul, evalPolyVec_monomialPolyVec, monomialEvalVec_zero_grade,
        mul_one]
  have hLHS : pderivBlockVec₁ e₂ (fun s₁ s₂ ↦ baker₁ 1 s₁ s₂ z) 0 0 0 default = 1 := by
    rw [pderivBlockVec₁_apply, show (fun s : ℂ ↦ baker₁ 1 (Function.update (0 : TimeSeq 1) e₂
        ((0 : TimeSeq 1) e₂ + s)) 0 z 0 default) = fun s : ℂ ↦ Complex.exp s from
      (funext fun s ↦ by rw [hb0 _ 0 (isEntireTime_zero.update _ _),
        evalTimeSeries_of_finite_support {e₂} (fun δ hδ ↦ by rw [Function.update_of_ne
          (Finset.mem_singleton.not.mp hδ), Pi.zero_apply]), Finset.sum_singleton,
        Function.update_self]; simp [e₂, e₀, z, MvPolynomial.eval_monomial])]
    simp [(Complex.hasDerivAt_exp 0).deriv]
  have hRHS1 : pderivBlockVec₁ e₀ (fun s₁ s₂ ↦ pderivBlockVec₂ e₀ (fun r₁ r₂ ↦
      baker₁ 1 r₁ r₂ z) s₁ s₂) 0 0 0 default = 0 := by
    rw [pderivBlockVec₁_apply, show (fun s : ℂ ↦ pderivBlockVec₂ e₀ (fun r₁ r₂ ↦ baker₁ 1 r₁ r₂ z)
        (Function.update (0 : TimeSeq 1) e₀ ((0 : TimeSeq 1) e₀ + s)) 0 0 default) = fun _ ↦ 0
      from (funext fun s ↦ by rw [pderivBlockVec₂_apply]; simp_rw [hb0 _ _
        (isEntireTime_zero.update _ _)]; exact deriv_const _ _), deriv_const]
  have hRHS2 :
      ((kpMatU (1 : GradedBlockMat 1 ℂ) 0 0 0 0).mulVec (baker₁ 1 0 0 z)) 0 default = 0 := by
    rw [GradedBlockMat.mulVec_apply_of_isLowerTriangular
        (isBlockDiag_kpMatU 1 0 0 0 0).isLowerTriangular,
      Finset.sum_range_one, Fintype.sum_unique, kpMatU_def, GradedBlockMat.neg_apply,
      GradedBlockMat.add_apply, kpMatV_apply_zero, add_zero, neg_zero, Matrix.zero_apply, zero_smul]
  rw [GradedBlockVec.add_apply, hLHS, hRHS1, hRHS2, add_zero] at h0; exact one_ne_zero h0

/-! ### Counterexample 8 (`main.tex:2671`) -/

private noncomputable def shiftColN : GradedBlockMat 2 ℂ := fun m l ↦
  if l = 1 ∧ 2 ≤ m then Matrix.of fun β γ ↦
    if β.1 = Finsupp.single 0 m ∧ γ.1 = Finsupp.single 1 1 then (6 : ℂ) ^ m else 0
  else 0

private theorem shiftColN_eq_zero_of_le {k l : ℕ} (hkl : k ≤ l) : shiftColN k l = 0 := by
  by_cases hl : l = 1; · subst hl; simp [shiftColN, show ¬2 ≤ k by omega]
  · simp [shiftColN, hl]

/-- Counterexample to `\alpha` in `r_2 ∈ \hat{\mathscr{D}}_{2,\alpha}(t')` (Thm 4.3, l.2671). -/
theorem counterexample_bilinear_reinhardt_domain_index :
    ∃ G : GradedBlockMat 2 ℂ, IsExpBoundedMat G ∧ IsQuasiDefiniteMat (todaGram G 0 0) ∧
      ∃ (α α' : GradeIdx 2 1) (c : Fin 2 → ℂ), α ≠ α' ∧
        c ∈ baker₂Domain G 0 0 1 α ∧ c ∉ baker₂Domain G 0 0 1 α' := by
  let S : GradedBlockMat 2 ℂ := 1 - shiftColN; let Sinv : GradedBlockMat 2 ℂ := 1 + shiftColN
  let G : GradedBlockMat 2 ℂ := Sinv.mul Sinv.transpose
  have hne1 : ∀ {m l : ℕ}, l ≠ 1 → shiftColN m l = 0 := fun hl ↦ by simp [shiftColN, hl]
  have hrf : shiftColN.IsRowFinite := fun k ↦ ⟨k + 1, fun _ hm ↦ shiftColN_eq_zero_of_le (by omega)⟩
  have hS_lu : S.IsLowerUnitriangular := ⟨fun k l hkl ↦ by
    dsimp only [S]; rw [GradedBlockMat.sub_apply, GradedBlockMat.one_apply_of_ne hkl.ne,
      shiftColN_eq_zero_of_le hkl.le, sub_zero], fun k ↦ by
    dsimp only [S]; rw [GradedBlockMat.sub_apply, GradedBlockMat.one_apply_diag,
      shiftColN_eq_zero_of_le le_rfl, sub_zero]⟩
  have hsq : shiftColN.mul shiftColN = 0 := GradedBlockMat.ext fun k _ ↦ by
    rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + 1)
      (fun _ hm ↦ shiftColN_eq_zero_of_le (by omega))]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm : m = 1; · subst hm; simp [shiftColN]
    · rw [hne1 hm, Matrix.zero_mul]
  have hmul_id : S.mul Sinv = 1 := by
    rw [show S = 1 - shiftColN from rfl, show Sinv = 1 + shiftColN from rfl,
      GradedBlockMat.sub_mul_of_isRowFinite (isLowerUnitriangular_one' 2).1.isRowFinite hrf,
      GradedBlockMat.mul_add_of_isRowFinite (isLowerUnitriangular_one' 2).1.isRowFinite,
      GradedBlockMat.mul_add_of_isRowFinite hrf, GradedBlockMat.one_mul, GradedBlockMat.one_mul,
      GradedBlockMat.mul_one, hsq, add_zero]; abel
  have hSinv_eq : S.unitriInv = Sinv := by
    rw [← GradedBlockMat.mul_one S.unitriInv, ← hmul_id, ← GradedBlockMat.mul_assoc (Or.inl
      ⟨(GradedBlockMat.isLowerUnitriangular_unitriInv S).1.isRowFinite, hS_lu.1.isRowFinite⟩),
      GradedBlockMat.unitriInv_mul hS_lu, GradedBlockMat.one_mul]
  have hgb : IsGaussBorelFactorization G S 1 S := ⟨hS_lu, hS_lu, GradedBlockMat.isBlockDiag_one,
    fun _ ↦ by simp, by rw [hSinv_eq, GradedBlockMat.one_mul]⟩
  have hwave : waveMat₂ G 0 0 = Sinv.transpose := by
    have huniq :=
      hgb.unique (isGaussBorelFactorization_of_isQuasiDefiniteMat hgb.isQuasiDefiniteMat)
    rw [waveMat₂_def, tildeS₂_def, todaH_def, todaS₂_def, todaGram_zero, ← huniq.2.1, ← huniq.2.2,
      GradedBlockMat.one_mul, vacuumWave_zero, GradedBlockMat.transpose_one,
      GradedBlockMat.mul_one, hSinv_eq]
  have hexp : IsExpBoundedMat G := by
    refine ⟨5, 6, by positivity, by norm_num, fun k l α β ↦ ?_⟩
    have hs_le : ∀ {p q : ℕ} (η : GradeIdx 2 p) (θ : GradeIdx 2 q),
        ‖shiftColN p q η θ‖ ≤ (6 : ℝ) ^ p := fun η θ ↦ by
      dsimp only [shiftColN]; split_ifs
      · simp only [Matrix.of_apply]; split_ifs
        · rw [norm_pow]; norm_num
        · rw [norm_zero]; positivity
      · rw [Matrix.zero_apply, norm_zero]; positivity
    have h1_le : ‖(1 : GradedBlockMat 2 ℂ) k l α β‖ ≤ (1 : ℝ) := by
      by_cases hkl : k = l
      · subst hkl; rw [GradedBlockMat.one_apply_diag, Matrix.one_apply]; split_ifs <;> norm_num
      · rw [GradedBlockMat.one_apply_of_ne hkl, Matrix.zero_apply, norm_zero]; norm_num
    have hG_exp : G = 1 + shiftColN + shiftColN.transpose + shiftColN.mul shiftColN.transpose := by
      dsimp only [G, Sinv]; rw [GradedBlockMat.transpose_add, GradedBlockMat.transpose_one,
        GradedBlockMat.add_mul_of_isRowFinite (isLowerUnitriangular_one' 2).1.isRowFinite hrf,
        GradedBlockMat.mul_add_of_isRowFinite (isLowerUnitriangular_one' 2).1.isRowFinite,
        GradedBlockMat.mul_add_of_isRowFinite hrf, GradedBlockMat.one_mul, GradedBlockMat.one_mul,
        GradedBlockMat.mul_one]; abel
    have hmul_le : ‖(shiftColN.mul shiftColN.transpose) k l α β‖ ≤ 2 * (6 : ℝ) ^ (k + l) := by
      rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := k + 1)
        (fun _ hm ↦ shiftColN_eq_zero_of_le (by omega)), Matrix.sum_apply]
      by_cases h1 : 1 ∈ Finset.range (k + 1)
      · rw [Finset.sum_eq_single 1 (fun _ _ hm ↦ by rw [hne1 hm, Matrix.zero_mul,
          Matrix.zero_apply]) (fun h ↦ absurd h1 h), Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ ↦ (norm_mul _ _).le.trans
          (mul_le_mul (hs_le α γ) (by simpa [GradedBlockMat.transpose_apply] using hs_le β γ)
            (norm_nonneg _) (by positivity))).trans ?_)
        rw [Finset.sum_const, Finset.card_univ, card_gradeIdx_one, nsmul_eq_mul, pow_add]; norm_num
      · rw [Finset.sum_eq_zero fun m hm ↦ by rw [hne1 (fun h ↦ by subst h; exact h1 hm),
          Matrix.zero_mul, Matrix.zero_apply], norm_zero]; positivity
    rw [hG_exp, GradedBlockMat.add_apply, GradedBlockMat.add_apply, GradedBlockMat.add_apply,
      Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    have hle := add_le_add (add_le_add (add_le_add h1_le (hs_le α β))
      (by simpa [GradedBlockMat.transpose_apply] using hs_le β α)) hmul_le
    rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply] at *
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (by omega : k ≤ k + l),
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) (by omega : l ≤ k + l),
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 6) (n := k + l),
      norm_add_le ((1 : GradedBlockMat 2 ℂ) k l α β + shiftColN k l α β + shiftColN l k β α)
        ((shiftColN.mul shiftColN.transpose) k l α β),
      norm_add_le ((1 : GradedBlockMat 2 ℂ) k l α β + shiftColN k l α β) (shiftColN l k β α),
      norm_add_le ((1 : GradedBlockMat 2 ℂ) k l α β) (shiftColN k l α β)]
  refine ⟨G, hexp, by rw [todaGram_zero]; exact hgb.isQuasiDefiniteMat, GradeIdx.single 2 0,
    GradeIdx.single 2 1, ![2, 2], (GradeIdx.single_lt_single_iff.mpr zero_lt_one).ne, ?_, ?_⟩
  · rw [mem_baker₂Domain_iff]; refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    refine summable_of_ne_finset_zero (s := (Finset.univ : Finset (GradeIdx 2 1)).map
      ⟨fun γ ↦ ⟨1, γ⟩, fun _ _ h ↦ by cases h; rfl⟩) fun ⟨m, γ⟩ hp ↦ ?_
    have hp1 : m ≠ 1 := fun h1 ↦ by
      subst h1; exact hp (Finset.mem_map.mpr ⟨γ, Finset.mem_univ γ, rfl⟩)
    rw [show waveMat₂ G 0 0 1 m (GradeIdx.single 2 0) γ = 0 from (by
      rw [hwave, GradedBlockMat.transpose_apply, Matrix.transpose_apply]; dsimp only [Sinv]
      rw [GradedBlockMat.add_apply, Matrix.add_apply, GradedBlockMat.one_apply_of_ne hp1,
        Matrix.zero_apply, zero_add]; dsimp only [shiftColN]
      split_ifs with h1
      · rw [Matrix.of_apply]; split_ifs with h2
        · exact absurd h2.2 fun h ↦ by
            have heq := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h
            change (GradeIdx.single 2 0).val 1 = (Finsupp.single (1 : Fin 2) 1) 1 at heq
            rw [GradeIdx.val_single, Finsupp.single_eq_of_ne (by decide),
              Finsupp.single_eq_same] at heq; exact zero_ne_one heq
        · rfl
      · rfl), zero_mul, norm_zero]
  · intro hc; obtain ⟨_, hsum⟩ := mem_baker₂Domain_iff.mp hc
    let f : ℕ → Σ m : ℕ, GradeIdx 2 m := fun m ↦ ⟨m + 2, ⟨Finsupp.single 0 (m + 2), by simp⟩⟩
    have hterm : ∀ m : ℕ, 1 ≤ ‖waveMat₂ G 0 0 1 (f m).1 (GradeIdx.single 2 1) (f m).2 *
        monomialStarVec (![2, 2] : Fin 2 → ℂ) (f m).1 (f m).2‖ := fun m ↦ by
      have hw : waveMat₂ G 0 0 1 (m + 2) (GradeIdx.single 2 1) (f m).2 = (6 : ℂ) ^ (m + 2) := by
        rw [hwave, GradedBlockMat.transpose_apply, Matrix.transpose_apply]; dsimp only [Sinv]
        rw [GradedBlockMat.add_apply, Matrix.add_apply, GradedBlockMat.one_apply_of_ne (by omega),
          Matrix.zero_apply, zero_add]; dsimp only [shiftColN]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, by omega⟩ h), Matrix.of_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, GradeIdx.val_single 2 1⟩ h)]
      have hm_star : monomialStarVec (![2, 2] : Fin 2 → ℂ) (m + 2) (f m).2 =
          (1 / 4 : ℂ) * (1 / 2 : ℂ) ^ (m + 2) := by
        rw [monomialStarVec_apply, Fin.prod_univ_two, MvPolynomial.eval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two,
          show (f m).2.val = Finsupp.single 0 (m + 2) from rfl, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; norm_num
      change 1 ≤ ‖waveMat₂ G 0 0 1 (m + 2) (GradeIdx.single 2 1) (f m).2 *
        monomialStarVec (![2, 2] : Fin 2 → ℂ) (m + 2) (f m).2‖
      rw [hw, hm_star, norm_mul, norm_pow, norm_mul, norm_pow]; norm_num
      rw [mul_left_comm, ← mul_pow]; norm_num
      linarith [(by norm_num : (4 : ℝ) ≤ 3 ^ 2).trans (pow_le_pow_right₀ (by norm_num)
        (by omega : 2 ≤ m + 2))]
    have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds (hsum.comp_injective (fun m₁ m₂ h ↦ by
      have hm := congrArg Sigma.fst h; dsimp only [f] at hm; omega)).tendsto_atTop_zero hterm
    norm_num at hle

/-! ### Counterexamples 9–10 (`main.tex:2893–2904, 2960, 2977–2981, 3047`) -/

private theorem isQuasiDefiniteFunctional_unitInterval_add (w : MomentFunctional 1)
    (hw : ∀ m (v : TruncIdx 1 m → ℂ), 0 ≤ (star v ⬝ᵥ ((momentMat w).trunc m *ᵥ v)).re) :
    IsQuasiDefiniteFunctional (unitIntervalFunctional + w) :=
  isQuasiDefiniteFunctional_of_re_quadForm_pos _ fun m v hv ↦ by
    rw [momentMat_add, GradedBlockMat.trunc_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    linarith [re_quadForm_unitIntervalFunctional_pos v hv, hw m v]

private theorem isQuasiDefiniteFunctional_unitInterval_add_mass {q : ℕ}
    (pts ξ : Fin q → ℝ) (hξ : ∀ i, 0 ≤ ξ i) :
    IsQuasiDefiniteFunctional (unitIntervalFunctional +
      massFunctional (fun i _ ↦ (pts i : ℂ)) (fun i ↦ (ξ i : ℂ))) := by
  refine isQuasiDefiniteFunctional_unitInterval_add _ fun m v ↦ ?_
  let ptsC : Fin q → Fin 1 → ℂ := fun i _ ↦ (pts i : ℂ); let ξC : Fin q → ℂ := fun i ↦ (ξ i : ℂ)
  let P : Fin q → ℂ := fun k ↦ ∑ i : TruncIdx 1 m, star (v i) * (pts k : ℂ) ^ (i.grade : ℕ)
  have hterm : ∀ i j : TruncIdx 1 m, (momentMat (massFunctional ptsC ξC)).trunc m i j =
      ∑ k : Fin q, (ξ k : ℂ) * ((pts k : ℂ) ^ (i.grade : ℕ) * (pts k : ℂ) ^ (j.grade : ℕ)) :=
    fun i j ↦ by
      rw [GradedBlockMat.trunc_apply, momentMat_def, pairPolyVec_apply, massFunctional_apply,
        monomialPolyVec_oneDim, monomialPolyVec_oneDim]; simp [ptsC, ξC]
  have h1 : star v ⬝ᵥ ((momentMat (massFunctional ptsC ξC)).trunc m *ᵥ v) =
      ∑ k : Fin q, (ξ k : ℂ) * ((‖P k‖ ^ 2 : ℝ) : ℂ) := by
    symm; simp_rw [dotProduct, Matrix.mulVec, dotProduct, hterm]
    have hsq : ∀ k, (ξ k : ℂ) * ((‖P k‖ ^ 2 : ℝ) : ℂ) = ∑ i : TruncIdx 1 m, ∑ j : TruncIdx 1 m,
        (ξ k : ℂ) * (star (v i) * (pts k : ℂ) ^ (i.grade : ℕ) *
          (v j * (pts k : ℂ) ^ (j.grade : ℕ))) := fun k ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        show star (P k) = ∑ j : TruncIdx 1 m, v j * (pts k : ℂ) ^ (j.grade : ℕ) from by
          simp only [P, star_sum, star_mul', star_pow, Complex.star_def, Complex.conj_conj,
            Complex.conj_ofReal]]
      dsimp only [P]; rw [Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [star]; ring
  rw [h1, Complex.re_sum]; refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]; exact mul_nonneg (hξ k) (sq_nonneg _)

/-- Counterexample to Corollary A.1 (`main.tex`, lines 2893–2904) omitting off-diag `\xi_i`. -/
theorem counterexample_uvarov_mass_offdiag :
    ∃ u : MomentFunctional 1,
      let pts : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 0, fun _ ↦ 1]; let ξ : Fin 2 → ℂ := ![1, 2]
      let v := massFunctional pts ξ
      let A_print : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
        if i = j then 1 + ξ i * cdKernel u 0 (pts i) (pts j) else cdKernel u 0 (pts i) (pts j)
      let B_P : Matrix (Fin 2) Unit ℂ := Matrix.of fun i _ ↦ ξ i * cdKernel u 0 (pts i) ![0]
      let B_H : Matrix (Fin 2) (GradeIdx 1 1) ℂ :=
        Matrix.of fun i α ↦ -ξ i * mvoprEval u (pts i) 1 α
      let C : Matrix (GradeIdx 1 1) (Fin 2) ℂ := Matrix.of fun α j ↦ mvoprEval u (pts j) 1 α
      IsQuasiDefiniteFunctional u ∧ IsQuasiDefiniteFunctional (u + v) ∧
        mvoprEval (u + v) ![0] 1 default ≠
          quasiDetLast A_print B_P C (Matrix.of fun α _ ↦ mvoprEval u ![0] 1 α) default () ∧
        choleskyH (u + v) 1 1 default default ≠
          quasiDetLast A_print B_H C (choleskyH u 1 1) default default := by
  refine ⟨unitIntervalFunctional, ?_⟩; dsimp only
  let pts : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 0, fun _ ↦ 1]; let ξ : Fin 2 → ℂ := ![1, 2]
  let v := massFunctional pts ξ; have hu := isQuasiDefiniteFunctional_unitInterval
  have huv : IsQuasiDefiniteFunctional (unitIntervalFunctional + v) := by
    have h := isQuasiDefiniteFunctional_unitInterval_add_mass ![0, 1] ![1, 2]
      (fun i ↦ by fin_cases i <;> norm_num)
    rwa [show (fun i (_ : Fin 1) ↦ ((![0, 1] i : ℝ) : ℂ)) = pts from funext fun i ↦ funext fun _ ↦
      by fin_cases i <;> simp [pts], show (fun i ↦ ((![1, 2] i : ℝ) : ℂ)) = ξ from
      funext fun i ↦ by fin_cases i <;> simp [ξ]] at h
  obtain ⟨_, hP, hH⟩ := mass_perturbation hu pts ξ huv
  let A_true := massPivotMat unitIntervalFunctional pts ξ 0
  let A_print : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = j then 1 + ξ i * cdKernel unitIntervalFunctional 0 (pts i) (pts j)
    else cdKernel unitIntervalFunctional 0 (pts i) (pts j)
  have hAt_inv : A_true⁻¹ = !![3 / 4, -(1 / 4); -(1 / 2), 1 / 2] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_true, cdKernel_unitInterval_zero, ξ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hAp_inv : A_print⁻¹ = !![3 / 5, -(1 / 5); -(1 / 5), 2 / 5] := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_print, cdKernel_unitInterval_zero, ξ,
      Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  simp only [A_print, pts, ξ, cdKernel_unitInterval_zero, mul_one] at hAp_inv
  refine ⟨hu, huv, ?_, ?_⟩
  · rw [show mvoprEval (unitIntervalFunctional + v) ![0] 1 default = quasiDetLast A_true
        (Matrix.of fun i _ ↦ ξ i * cdKernel unitIntervalFunctional 0 (pts i) ![0])
        (Matrix.of fun α j ↦ mvoprEval unitIntervalFunctional (pts j) 1 α)
        (Matrix.of fun α _ ↦ mvoprEval unitIntervalFunctional ![0] 1 α) default () from
      congrArg (fun M : Matrix (GradeIdx 1 1) Unit ℂ ↦ M default ()) (hP 0 ![0])]
    simp only [quasiDetLast_apply, Matrix.of_apply, Fin.sum_univ_two, Matrix.mul_apply, hAt_inv,
      cdKernel_unitInterval_zero, mul_one, ξ, mvoprEval_unitInterval_one,
        pts]; rw [hAp_inv]; norm_num
  · rw [show choleskyH (unitIntervalFunctional + v) 1 1 default default = quasiDetLast A_true
        (Matrix.of fun i α ↦ -ξ i * mvoprEval unitIntervalFunctional (pts i) 1 α)
        (Matrix.of fun α j ↦ mvoprEval unitIntervalFunctional (pts j) 1 α)
        (choleskyH unitIntervalFunctional 1 1) default default from
      congrArg (fun M : Matrix (GradeIdx 1 1) (GradeIdx 1 1) ℂ ↦ M default default) (hH 0)]
    simp only [quasiDetLast_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, hAt_inv,
      cdKernel_unitInterval_zero, mul_one, ξ, mvoprEval_unitInterval_one, pts,
      choleskyH_unitInterval_one]; rw [hAp_inv]; norm_num

private theorem isQuasiDefiniteFunctional_unitInterval_add_imag_dipole {q : ℕ}
    (pts c : Fin q → ℝ) : IsQuasiDefiniteFunctional (unitIntervalFunctional +
      dipoleFunctional (fun i _ ↦ (pts i : ℂ)) (fun i _ ↦ (c i : ℂ) * Complex.I)) := by
  refine isQuasiDefiniteFunctional_unitInterval_add _ fun m v ↦ le_of_eq (Eq.symm ?_)
  let ptsC : Fin q → Fin 1 → ℂ := fun i _ ↦ (pts i : ℂ)
  let ξC : Fin q → Fin 1 → ℂ := fun i _ ↦ (c i : ℂ) * Complex.I
  let P : Fin q → ℂ := fun k ↦ ∑ i : TruncIdx 1 m, star (v i) * (pts k : ℂ) ^ (i.grade : ℕ)
  let Pd : Fin q → ℂ := fun k ↦
    ∑ i : TruncIdx 1 m, star (v i) * ((i.grade : ℕ) : ℂ) * (pts k : ℂ) ^ ((i.grade : ℕ) - 1)
  have hpd_eval : ∀ (k : Fin q) (n : ℕ), MvPolynomial.eval (ptsC k) (pderiv 0
      (MvPolynomial.X 0 ^ n)) = (n : ℂ) * (pts k : ℂ) ^ (n - 1) := fun k n ↦ by
    cases n with | zero => simp | succ n => simp [pderiv_X, ptsC]
  have hterm : ∀ i j : TruncIdx 1 m, (momentMat (dipoleFunctional ptsC ξC)).trunc m i j =
      -∑ k : Fin q, (c k : ℂ) * Complex.I * (((i.grade : ℕ) : ℂ) * (pts k : ℂ) ^
        ((i.grade : ℕ) - 1) * (pts k : ℂ) ^ (j.grade : ℕ) + (pts k : ℂ) ^ (i.grade : ℕ) *
        (((j.grade : ℕ) : ℂ) * (pts k : ℂ) ^ ((j.grade : ℕ) - 1))) := fun i j ↦ by
    rw [GradedBlockMat.trunc_apply, momentMat_def, pairPolyVec_apply, dipoleFunctional_apply,
      monomialPolyVec_oneDim, monomialPolyVec_oneDim]; simp only [Fin.sum_univ_one,
      Derivation.leibniz, smul_eq_mul, map_add, map_mul, hpd_eval, map_pow, MvPolynomial.eval_X]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [ptsC, ξC]; ring
  have hsum_eq : star v ⬝ᵥ ((momentMat (dipoleFunctional ptsC ξC)).trunc m *ᵥ v) =
      -∑ k : Fin q, (c k : ℂ) * Complex.I * (Pd k * star (P k) + P k * star (Pd k)) := by
    symm; simp_rw [dotProduct, Matrix.mulVec, dotProduct, hterm]
    have hsp : ∀ k, (c k : ℂ) * Complex.I * (Pd k * star (P k) + P k * star (Pd k)) =
        ∑ i : TruncIdx 1 m, ∑ j : TruncIdx 1 m, (c k : ℂ) * Complex.I *
          ((star (v i) * ((i.grade : ℕ) : ℂ) * (pts k : ℂ) ^ ((i.grade : ℕ) - 1)) *
              (v j * (pts k : ℂ) ^ (j.grade : ℕ)) + (star (v i) * (pts k : ℂ) ^ (i.grade : ℕ)) *
              (v j * ((j.grade : ℕ) : ℂ) * (pts k : ℂ) ^ ((j.grade : ℕ) - 1))) := fun k ↦ by
      rw [show star (P k) = ∑ j : TruncIdx 1 m, v j * (pts k : ℂ) ^ (j.grade : ℕ) from by
          simp only [P, star_sum, star_mul', star_pow, Complex.star_def, Complex.conj_conj,
            Complex.conj_ofReal], show star (Pd k) = ∑ j : TruncIdx 1 m, v j * ((j.grade : ℕ) :
            ℂ) * (pts k : ℂ) ^ ((j.grade : ℕ) - 1) from by simp only [Pd, star_sum, star_mul',
            star_pow, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal,
            Complex.conj_natCast]]
      dsimp only [P, Pd]; rw [Finset.sum_mul_sum, Finset.sum_mul_sum, mul_add, Finset.mul_sum,
        Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsp]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl
      fun i _ ↦ ?_; rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [neg_mul, mul_neg, Finset.sum_mul,
      Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [star]; ring
  rw [hsum_eq, Complex.neg_re, Complex.re_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_; let z := Pd k * star (P k)
  rw [show Pd k * star (P k) + P k * star (Pd k) = ((2 * z.re : ℝ) : ℂ) from by
    rw [show Pd k * star (P k) + P k * star (Pd k) = z + star z from by
      dsimp only [z]; rw [star_mul', star_star, mul_comm (P k)]]
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im]; ring,
    show (c k : ℂ) * Complex.I * ((2 * z.re : ℝ) : ℂ) = ((c k * (2 * z.re) : ℝ) : ℂ) * Complex.I
      by push_cast; ring]; simp

private theorem cdKernelGradY_unitInterval_one (x y : Fin 1 → ℂ) :
    cdKernelGradY unitIntervalFunctional 1 x y 0 = 12 * (x 0 - 1 / 2) := by
  simp only [cdKernelGradY_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    vecMatVec_def, Finset.univ_unique, Finset.sum_singleton, mvoprGradEval_apply,
    mvoprPoly_zero_grade, mvoprPoly_unitInterval_one, map_sub, pderiv_X, pderiv_C, pderiv_one,
    Pi.single_eq_same, sub_zero, map_zero, map_one, mvoprEval_unitInterval_one,
    choleskyH_unitInterval_one_inv]; ring

private theorem dipolePivotMat_one_zero_inv (c : ℂ) :
    let pts : Fin 1 → Fin 1 → ℂ := ![fun _ ↦ 0]
    let M := dipolePivotMat unitIntervalFunctional pts (fun _ _ ↦ c) 0
    M = Matrix.of (fun (_, o₁) (_, o₂) ↦ o₁.elim (o₂.elim 1 fun _ ↦ 0)
      fun _ ↦ o₂.elim c fun _ ↦ 1) ∧ M⁻¹ = Matrix.of (fun (_, o₁) (_, o₂) ↦
      o₁.elim (o₂.elim 1 fun _ ↦ 0) fun _ ↦ o₂.elim (-c) fun _ ↦ 1) := by
  intro pts M
  have hM : M = Matrix.of (fun (_, o₁) (_, o₂) ↦ o₁.elim (o₂.elim 1 fun _ ↦ 0)
      fun _ ↦ o₂.elim c fun _ ↦ 1) := by
    ext ⟨i, o₁⟩ ⟨j, o₂⟩; fin_cases i; fin_cases j
    rw [show M = dipolePivotMat unitIntervalFunctional pts (fun _ _ ↦ c) 0 from rfl,
      dipolePivotMat_def, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    cases o₁ with
    | none => cases o₂ with
      | none => simp [cdKernelDirX_def, cdKernelGradX_apply, vecMatVec_def, mvoprGradEval_apply]
      | some b => fin_cases b; simp [cdKernelDirGradY_apply, cdKernelHess_apply, vecMatVec_def,
          mvoprGradEval_apply, mvoprPoly_zero_grade]
    | some a => fin_cases a; cases o₂ with
      | none => simp [cdKernel_unitInterval_zero]
      | some b => fin_cases b; simp [cdKernelGradY_apply, vecMatVec_def, mvoprGradEval_apply]
  refine ⟨hM, Matrix.inv_eq_right_inv ?_⟩
  rw [hM]; ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩; fin_cases i₁; fin_cases i₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_option]
  cases o₁ with
  | none => cases o₂ with | none => simp | some b => fin_cases b; simp
  | some a => fin_cases a; cases o₂ with | none => simp | some b => fin_cases b; simp

/-- Counterexample to Corollary A.2 (`main.tex`, lines 2960, 2977–2981, 3047). -/
theorem counterexample_uvarov_dipole :
    (∃ u : MomentFunctional 1,
      let pts : Fin 1 → Fin 1 → ℂ := ![fun _ ↦ 0]; let ξ : Fin 1 → Fin 1 → ℂ := ![fun _ ↦ Complex.I]
      let v := dipoleFunctional pts ξ
      let J : Matrix (GradeIdx 1 1) (Fin 1 × Option (Fin 1)) ℂ :=
        Matrix.of fun α (j, o) ↦ o.elim (mvoprEval u (pts j) 1 α) (mvoprGradEval u (pts j) 1 α)
      let B_pos : Matrix (Fin 1 × Option (Fin 1)) (GradeIdx 1 1) ℂ := Matrix.of fun (i, o) α ↦
        o.elim (-mvoprDirEval u (ξ i) (pts i) 1 α) (fun a ↦ -ξ i a * mvoprEval u (pts i) 1 α)
      IsQuasiDefiniteFunctional u ∧ IsQuasiDefiniteFunctional (u + v) ∧
        dipolePivotMat u pts (-ξ) 0 ≠ dipolePivotMat u pts ξ 0 ∧
        choleskyH (u + v) 1 1 default default ≠
          quasiDetLast (dipolePivotMat u pts ξ 0) B_pos J (choleskyH u 1 1) default default) ∧
    (∃ u : MomentFunctional 1,
      let pts : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 0, fun _ ↦ 2]
      let ξ : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ Complex.I, fun _ ↦ 2 * Complex.I]
      let v := dipoleFunctional pts ξ
      IsQuasiDefiniteFunctional u ∧ IsQuasiDefiniteFunctional (u + v) ∧
        dipolePivotMat u pts (-ξ) 1 (1, some 0) (1, some 0) ≠
          1 + (-ξ 0 0) * cdKernelGradY u 1 (pts 1) (pts 1) 0 ∧
        dipolePivotMat u pts (-ξ) 1 (1, some 0) (1, some 0) ≠
          1 + ξ 0 0 * cdKernelGradY u 1 (pts 1) (pts 1) 0) := by
  have hu := isQuasiDefiniteFunctional_unitInterval
  refine ⟨⟨unitIntervalFunctional, ?_⟩, ⟨unitIntervalFunctional, ?_⟩⟩
  · dsimp only
    let pts : Fin 1 → Fin 1 → ℂ := ![fun _ ↦ 0]; let ξ : Fin 1 → Fin 1 → ℂ := ![fun _ ↦ Complex.I]
    let v := dipoleFunctional pts ξ
    have huv : IsQuasiDefiniteFunctional (unitIntervalFunctional + v) := by
      have h := isQuasiDefiniteFunctional_unitInterval_add_imag_dipole ![0] ![1]
      rwa [show (fun i (_ : Fin 1) ↦ ((![0] i : ℝ) : ℂ)) = pts from funext fun i ↦ funext fun _ ↦
        by fin_cases i; simp [pts], show (fun i (_ : Fin 1) ↦ ((![1] i : ℝ) : ℂ) * Complex.I) =
        ξ from funext fun i ↦ funext fun _ ↦ by fin_cases i; simp [ξ]] at h
    obtain ⟨hM_true, hinv_true⟩ := dipolePivotMat_one_zero_inv (-Complex.I)
    obtain ⟨hM_pos, hinv_pos⟩ := dipolePivotMat_one_zero_inv Complex.I
    have hneg : (-ξ) = fun _ _ ↦ -Complex.I := by ext i a; fin_cases i; fin_cases a; simp [ξ]
    have hpos : ξ = fun _ _ ↦ Complex.I := by ext i a; fin_cases i; fin_cases a; simp [ξ]
    have hinv1 : (dipolePivotMat unitIntervalFunctional pts (-ξ) 0)⁻¹ = Matrix.of (fun (_, o₁)
        (_, o₂) ↦ o₁.elim (o₂.elim 1 fun _ ↦ 0) fun _ ↦ o₂.elim Complex.I fun _ ↦ 1) := by
      rw [hneg, hinv_true]; simp
    have hinv2 : (dipolePivotMat unitIntervalFunctional pts ξ 0)⁻¹ = Matrix.of (fun (_, o₁)
        (_, o₂) ↦ o₁.elim (o₂.elim 1 fun _ ↦ 0) fun _ ↦ o₂.elim (-Complex.I) fun _ ↦ 1) := by
      rw [hpos, hinv_pos]
    dsimp only [pts, ξ] at hinv2
    have hne_mat : dipolePivotMat unitIntervalFunctional pts (-ξ) 0 ≠
        dipolePivotMat unitIntervalFunctional pts ξ 0 := fun h ↦ by
      have h00 := congrArg (fun M ↦ M (0, some 0) (0, none)) h; rw [hneg, hM_true, hpos, hM_pos]
        at h00; simp only [Matrix.of_apply, Option.elim_some, Option.elim_none] at h00
      have him := congrArg Complex.im h00; norm_num at him
    have hP1_d0 : mvoprGradEval unitIntervalFunctional (pts 0) 1 default 0 = 1 := by
      simp [pts, mvoprGradEval_apply, mvoprPoly_unitInterval_one, pderiv_X]
    obtain ⟨_, _, hH⟩ := dipole_perturbation hu pts ξ huv; refine ⟨hu, huv, hne_mat, ?_⟩
    rw [show choleskyH (unitIntervalFunctional + v) 1 1 default default = quasiDetLast
        (dipolePivotMat unitIntervalFunctional pts (-ξ) 0) (Matrix.of fun (i, o) α ↦ Option.elim
          o (-mvoprDirEval unitIntervalFunctional (-ξ i) (pts i) 1 α)
          (fun a ↦ ξ i a * mvoprEval unitIntervalFunctional (pts i) 1 α))
        (Matrix.of fun α (j, o) ↦ Option.elim o (mvoprEval unitIntervalFunctional (pts j) 1 α)
          (mvoprGradEval unitIntervalFunctional (pts j) 1 α))
        (choleskyH unitIntervalFunctional 1 1) default default from
      congrArg (fun M : Matrix (GradeIdx 1 1) (GradeIdx 1 1) ℂ ↦ M default default) (hH 0)]
    dsimp only; simp only [quasiDetLast_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fintype.sum_option, smul_eq_mul, Matrix.mul_apply, hinv1, hinv2, Matrix.of_apply,
      Option.elim_none, Option.elim_some, mvoprDirEval_apply, mvoprEval_unitInterval_one, pts,
      hP1_d0, Pi.neg_apply, show ξ 0 0 = Complex.I from rfl]
    intro hq; have him := congrArg Complex.im (sub_right_inj.mp hq); norm_num at him
  · dsimp only; let pts : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ 0, fun _ ↦ 2]
    let ξ : Fin 2 → Fin 1 → ℂ := ![fun _ ↦ Complex.I, fun _ ↦ 2 * Complex.I]
    let v := dipoleFunctional pts ξ
    have huv : IsQuasiDefiniteFunctional (unitIntervalFunctional + v) := by
      have h := isQuasiDefiniteFunctional_unitInterval_add_imag_dipole ![0, 2] ![1, 2]
      rwa [show (fun i (_ : Fin 1) ↦ ((![0, 2] i : ℝ) : ℂ)) = pts from funext fun i ↦ funext fun _ ↦
        by fin_cases i <;> simp [pts], show (fun i (_ : Fin 1) ↦ ((![1, 2] i : ℝ) : ℂ) * Complex.I)
        = ξ from funext fun i ↦ funext fun _ ↦ by fin_cases i <;> simp [ξ]] at h
    have hgrad : cdKernelGradY unitIntervalFunctional 1 (pts 1) (pts 1) 0 = 18 := by
      rw [cdKernelGradY_unitInterval_one]; norm_num [pts]
    have hentry : dipolePivotMat unitIntervalFunctional pts (-ξ) 1 (1, some 0) (1, some 0) =
        1 - 36 * Complex.I := by
      rw [dipolePivotMat_def, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
      simp only [Option.elim_some, Pi.neg_apply, hgrad, show ξ 1 0 = 2 * Complex.I from rfl]; ring
    refine ⟨hu, huv, ?_, ?_⟩ <;> [change _ ≠ 1 + (-ξ 0 0) * _; change _ ≠ 1 + ξ 0 0 * _] <;>
      · rw [hentry, hgrad, show ξ 0 0 = Complex.I from rfl]
        intro h; have him := congrArg Complex.im h; norm_num at him

end Papers.arxiv_1511_09129
