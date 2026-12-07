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
public import Papers.arxiv_1511_09129.TodaWave
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Holistic Flow Smoothness of the Perturbed Toda Gram Matrix

This module establishes genuine complex `C^∞` differentiability of the perturbed Toda Gram matrix
`G(t)` along arbitrary finite-tuple time shifts `(t₁ + ∑_i w_{1,i} e_{γ_{1,i}},
t₂ + ∑_j w_{2,j} e_{γ_{2,j}})`, Clairaut/Schwarz symmetry of complex directional partial
derivatives, and the partial time-derivative formulas `∂G(t)/∂t_{1,α} = Λ^α G(t)` and
`∂G(t)/∂t_{2,α} = -G(t) (Λ^α)ᵀ` from Subsection 4.2 of Gerardo Ariznabarreta and Manuel Mañas,
*Linear spectral transformations for multivariate orthogonal polynomials and multispectral Toda
hierarchies* (`arXiv:1511.09129v5`), under standard Lean axioms.

## Main declarations

* `pderivScalar`, `pderivScalar_eq_fderiv`, `pderivScalar_comm`: complex directional partial
  derivatives on `Fin n → ℂ` and Clairaut/Schwarz symmetry for `C^2` functions.
* `stepTime`, `isEntireTime_stepTime`, `stepTime_add_single`: finite-tuple time shifts.
* `contDiff_vacuumWave_stepTime`, `contDiff_stepGram`: holistic `C^∞` regularity of `vacuumWave`
  and `todaGram` along finite-tuple time shifts.
* `hasDerivAt_todaGram₁`, `hasDerivAt_todaGram₂`, `pderivBlockMat₁_todaGram`,
  `pderivBlockMat₂_todaGram`: partial time derivatives of `G(t)`.

## Source correspondence

* `main.tex`, Subsection 4.2 (`\label{eq:flows}`, lines 1916–1997).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_1511_09129

open scoped Matrix Topology

/-- Directional partial derivative along coordinate `i` of a function `f : (Fin n → ℂ) → ℂ`. -/
noncomputable def pderivScalar {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) : ℂ :=
  deriv (fun s : ℂ ↦ f (Function.update w i (w i + s))) 0

theorem pderivScalar_def {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) :
    pderivScalar i f w = deriv (fun s : ℂ ↦ f (Function.update w i (w i + s))) 0 := by rfl

/-- Complex Fréchet derivative of a single-coordinate increment
`s ↦ Function.update w i (w i + s)`. -/
theorem hasDerivAt_update_single {n : ℕ} (w : Fin n → ℂ) (i : Fin n) :
    HasDerivAt (fun s : ℂ ↦ Function.update w i (w i + s)) (Pi.single i (1 : ℂ)) 0 := by
  have hfn : (fun s : ℂ ↦ Function.update w i (w i + s)) =
      fun s : ℂ ↦ w + s • Pi.single i (1 : ℂ) := by
    ext s j; by_cases hj : j = i <;> simp [hj]
  rw [hfn]; simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i (1 : ℂ))).const_add w

/-- Agreement of `pderivScalar i f w` with `fderiv ℂ f w (Pi.single i 1)` when `f` is complex
differentiable at `w`. -/
theorem pderivScalar_eq_fderiv {n : ℕ} (i : Fin n) {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f w) :
    pderivScalar i f w = fderiv ℂ f w (Pi.single i (1 : ℂ)) := by
  rw [pderivScalar_def]
  have hf' : HasFDerivAt f (fderiv ℂ f w) (Function.update w i (w i + 0)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℂ) (hasDerivAt_update_single w i)).deriv

private theorem pderivScalar_pderivScalar {n : ℕ} (i j : Fin n) {f : (Fin n → ℂ) → ℂ}
    {w : Fin n → ℂ} (hf : ContDiffAt ℂ 2 f w) :
    pderivScalar i (pderivScalar j f) w =
      fderiv ℂ (fderiv ℂ f) w (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) := by
  have hev : (fun y : Fin n → ℂ ↦ pderivScalar j f y) =ᶠ[𝓝 w]
      fun y : Fin n → ℂ ↦ fderiv ℂ f y (Pi.single j (1 : ℂ)) :=
    (hf.eventually (by simp)).mono fun y hy ↦
      pderivScalar_eq_fderiv j (hy.differentiableAt (by simp))
  have hd2 : DifferentiableAt ℂ (fderiv ℂ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcont : Filter.Tendsto (fun s : ℂ ↦ Function.update w i (w i + s)) (𝓝 0) (𝓝 w) := by
    simpa using (hasDerivAt_update_single w i).continuousAt.tendsto
  have hev_s : (fun s : ℂ ↦ pderivScalar j f (Function.update w i (w i + s))) =ᶠ[𝓝 0]
      fun s : ℂ ↦ fderiv ℂ f (Function.update w i (w i + s)) (Pi.single j (1 : ℂ)) :=
    hev.comp_tendsto hcont
  rw [pderivScalar_def, Filter.EventuallyEq.deriv_eq hev_s,
    ← pderivScalar_def (f := fun y ↦ fderiv ℂ f y (Pi.single j (1 : ℂ))),
    pderivScalar_eq_fderiv i (hd2.clm_apply (differentiableAt_const _)),
    (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp

/-- Clairaut/Schwarz symmetry of complex directional partial derivatives for `C^2` functions. -/
theorem pderivScalar_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℂ) → ℂ} {w : Fin n → ℂ}
    (hf : ContDiffAt ℂ 2 f w) :
    pderivScalar i (pderivScalar j f) w = pderivScalar j (pderivScalar i f) w := by
  rw [pderivScalar_pderivScalar i j hf, pderivScalar_pderivScalar j i hf,
    (hf.isSymmSndFDerivAt (by simp)).eq]

private noncomputable def genCoeffReal {D : ℕ} (u : (Fin D →₀ ℕ) → ℝ) :
    ℕ → (Fin D →₀ ℕ) → ℝ
  | 0, γ => if γ = 0 then 1 else 0
  | n + 1, γ => ∑ δ ∈ Finset.Iio γ, genCoeffReal u n δ * u (γ - δ)

private theorem genCoeffReal_nonneg {D : ℕ} {u : (Fin D →₀ ℕ) → ℝ} (hu0 : ∀ γ, 0 ≤ u γ) :
    ∀ (n : ℕ) (γ : Fin D →₀ ℕ), 0 ≤ genCoeffReal u n γ
  | 0, γ => by dsimp only [genCoeffReal]; split_ifs <;> positivity
  | n + 1, γ => Finset.sum_nonneg fun δ _ ↦ mul_nonneg (genCoeffReal_nonneg hu0 n δ) (hu0 _)

private theorem norm_genCoeff_le {D : ℕ} (t : TimeSeq D) {u : (Fin D →₀ ℕ) → ℝ}
    (hu0 : ∀ γ, 0 ≤ u γ) (hu : ∀ γ, ‖t γ‖ ≤ u γ) :
    ∀ (n : ℕ) (γ : Fin D →₀ ℕ), ‖genCoeff t n γ‖ ≤ genCoeffReal u n γ
  | 0, γ => by rw [genCoeff_zero]; dsimp only [genCoeffReal]; split_ifs <;> simp
  | n + 1, γ => by
    rw [genCoeff_succ]; dsimp only [genCoeffReal]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ by
      rw [norm_mul]; exact mul_le_mul (norm_genCoeff_le t hu0 hu n δ) (hu _) (norm_nonneg _)
        (genCoeffReal_nonneg hu0 n δ))

private theorem norm_vacuumWave_le_majorant {D : ℕ} (t : TimeSeq D) {u : (Fin D →₀ ℕ) → ℝ}
    (hu0 : ∀ γ, 0 ≤ u γ) (hu : ∀ γ, ‖t γ‖ ≤ u γ) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    ‖vacuumWave t k l α β‖ ≤ if α.val ≤ β.val then
      Real.exp (u 0) * ∑ n ∈ Finset.range ((β.val - α.val).degree + 1),
        (n.factorial : ℝ)⁻¹ * genCoeffReal u n (β.val - α.val) else 0 := by
  rw [vacuumWave_apply]; split_ifs with hle
  · rw [waveCoeff_def, norm_mul, Complex.norm_exp]
    refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hu 0)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
      (norm_nonneg _) (Real.exp_nonneg _)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_genCoeff_le t hu0 hu n _) (by positivity)
  · simp

private theorem spectralPow_mul_expBounded {D : ℕ} {M : GradedBlockMat D ℂ}
    (hM : IsExpBoundedMat M) (γ : Fin D →₀ ℕ) :
    IsExpBoundedMat ((spectralPow D γ).mul M) := by
  obtain ⟨C, R, hC, hR, hb⟩ := hM
  refine ⟨C * R ^ γ.degree, R, mul_nonneg hC (pow_nonneg (by linarith) _), hR, fun k l α β ↦ ?_⟩
  have hvan : ∀ m : ℕ, k + γ.degree + 1 ≤ m → spectralPow D γ k m = 0 :=
    fun _ hm ↦ spectralPow_eq_zero_of_ne (by omega)
  let δ₀ : GradeIdx D (k + γ.degree) :=
    ⟨α.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
  have hδ₀ : spectralPow D γ k (k + γ.degree) α δ₀ = 1 := by
    rw [spectralPow_apply]; exact ite_eq_left rfl
  rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hvan, Matrix.sum_apply,
    Finset.sum_eq_single (k + γ.degree)
      (fun m _ hm ↦ by rw [spectralPow_eq_zero_of_ne hm, Matrix.zero_mul, Matrix.zero_apply])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot),
    Matrix.mul_apply,
    Finset.sum_eq_single δ₀ (fun δ _ hne ↦ by
      rw [spectralPow_apply, ite_eq_right fun h ↦ hne (GradeIdx.ext h.symm), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), hδ₀, one_mul]
  exact (hb _ l δ₀ β).trans_eq (by rw [pow_add, pow_add]; ring)

/-- Finite-tuple time shift `t + ∑_i e_{γ_i} w_i`. -/
noncomputable def stepTime {D n : ℕ} (t : TimeSeq D) (γs : Fin n → Fin D →₀ ℕ)
    (w : Fin n → ℂ) : TimeSeq D :=
  t + ∑ i : Fin n, Function.update (0 : TimeSeq D) (γs i) (w i)

theorem stepTime_def {D n : ℕ} (t : TimeSeq D) (γs : Fin n → Fin D →₀ ℕ) (w : Fin n → ℂ) :
    stepTime t γs w = t + ∑ i : Fin n, Function.update (0 : TimeSeq D) (γs i) (w i) := by rfl

@[simp] theorem stepTime_zero {D n : ℕ} (t : TimeSeq D) (γs : Fin n → Fin D →₀ ℕ) :
    stepTime t γs 0 = t := by
  ext η; simp [stepTime_def]

/-- `stepTime t γs w` remains entire whenever `t` is entire. -/
theorem isEntireTime_stepTime {D n : ℕ} {t : TimeSeq D} (ht : IsEntireTime t)
    (γs : Fin n → Fin D →₀ ℕ) (w : Fin n → ℂ) : IsEntireTime (stepTime t γs w) := by
  rw [stepTime_def]; refine ht.add ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih (fun i ↦ γs i.castSucc) (fun i ↦ w i.castSucc)).add
      ((isEntireTime_zero (D := D)).update _ _)

/-- Updating coordinate `i` of `w` in `stepTime t γs w` updates `t_{γs i}` by `+ s`. -/
theorem stepTime_add_single {D n : ℕ} (t : TimeSeq D) (γs : Fin n → Fin D →₀ ℕ)
    (w : Fin n → ℂ) (i : Fin n) (s : ℂ) :
    stepTime t γs (Function.update w i (w i + s)) =
      Function.update (stepTime t γs w) (γs i) (stepTime t γs w (γs i) + s) := by
  ext η; simp only [stepTime_def, Pi.add_apply, Finset.sum_apply]
  by_cases hη : η = γs i
  · subst hη
    rw [Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, Function.update_self,
      Function.update_self,
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring
  · simp only [Function.update_of_ne hη, Pi.add_apply, Finset.sum_apply]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; rw [Function.update_of_ne hη, Function.update_of_ne hη]
    · rw [Function.update_of_ne hj]

private theorem stepTime_neg {D n : ℕ} (t : TimeSeq D) (γs : Fin n → Fin D →₀ ℕ)
    (w : Fin n → ℂ) : stepTime (-t) γs (-w) = -(stepTime t γs w) := by
  ext ξ; simp only [stepTime_def, Pi.neg_apply, Pi.add_apply, Finset.sum_apply]
  rw [neg_add, ← Finset.sum_neg_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ξ = γs j <;> simp [h]

/-- Entries of `vacuumWave (stepTime t γs w)` are `C^∞` in `w : Fin n → ℂ`. -/
theorem contDiff_vacuumWave_stepTime {D n : ℕ} (t : TimeSeq D) (γs : Fin n → Fin D →₀ ℕ)
    (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun w : Fin n → ℂ ↦ vacuumWave (stepTime t γs w) k l α β) := by
  have hcoord : ∀ η : Fin D →₀ ℕ,
      ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : Fin n → ℂ ↦ stepTime t γs w η) := fun η ↦ by
    rw [show (fun w : Fin n → ℂ ↦ stepTime t γs w η) =
        fun w ↦ t η + ∑ i : Fin n, if η = γs i then w i else 0 from funext fun w ↦ by
      simp only [stepTime_def, Pi.add_apply, Finset.sum_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : η = γs i <;> simp [h]]
    refine contDiff_const.add (ContDiff.sum fun i _ ↦ ?_)
    by_cases h : η = γs i
    · simp only [h, ↓reduceIte]
      exact ((contDiff_pi.mp contDiff_id) i).of_le (WithTop.coe_le_coe.mpr le_top)
    · simp only [h, ↓reduceIte]; exact contDiff_const
  have hgen : ∀ (m : ℕ) (η : Fin D →₀ ℕ),
      ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w : Fin n → ℂ ↦ genCoeff (stepTime t γs w) m η) := by
    intro m; induction m with
    | zero =>
      intro η; simp_rw [genCoeff_zero]
      by_cases h : η = 0 <;> simp [h, contDiff_const]
    | succ m ih =>
      intro η; simp_rw [genCoeff_succ]
      exact ContDiff.sum fun δ _ ↦ (ih δ).mul (hcoord _)
  rw [show (fun w : Fin n → ℂ ↦ vacuumWave (stepTime t γs w) k l α β) =
      fun w ↦ if α.val ≤ β.val then Complex.exp (stepTime t γs w 0) *
        ∑ m ∈ Finset.range ((β.val - α.val).degree + 1),
          (m.factorial : ℂ)⁻¹ * genCoeff (stepTime t γs w) m (β.val - α.val) else 0 from
    funext fun w ↦ by rw [vacuumWave_apply, waveCoeff_def]]
  by_cases hle : α.val ≤ β.val
  · simp only [hle, ↓reduceIte]
    exact ((Complex.contDiff_exp.of_le le_top).comp (hcoord 0)).mul
      (ContDiff.sum fun m _ ↦ contDiff_const.mul (hgen m _))
  · simp only [hle, ↓reduceIte]; exact contDiff_const

private theorem fderiv_vacuumWave_stepTime {D n : ℕ} (γs : Fin n → Fin D →₀ ℕ) (k r : ℕ)
    (α : GradeIdx D k) (δ : GradeIdx D r) (w : Fin n → ℂ) :
    fderiv ℂ (fun x : Fin n → ℂ ↦ vacuumWave (stepTime 0 γs x) k r α δ) w =
      ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).smulRight
        (((spectralPow D (γs i)).mul (vacuumWave (stepTime 0 γs w))) k r α δ) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hd : HasDerivAt
      (fun s : ℂ ↦ vacuumWave (stepTime 0 γs (Function.update w i (w i + s))) k r α δ)
      (((spectralPow D (γs i)).mul (vacuumWave (stepTime 0 γs w))) k r α δ) 0 := by
    rw [show (fun s ↦ vacuumWave (stepTime 0 γs (Function.update w i (w i + s))) k r α δ) =
        fun s ↦ vacuumWave (Function.update (stepTime 0 γs w) (γs i)
          (stepTime 0 γs w (γs i) + s)) k r α δ from funext fun s ↦ by rw [stepTime_add_single]]
    exact hasDerivAt_vacuumWave (stepTime 0 γs w) (γs i) k r α δ
  exact (pderivScalar_eq_fderiv i (f := fun x : Fin n → ℂ ↦ vacuumWave (stepTime 0 γs x) k r α δ)
    ((contDiff_vacuumWave_stepTime 0 γs k r α δ).differentiable (by simp) w)).symm.trans hd.deriv

private theorem stepTime_ball_bound {D n : ℕ} (γs : Fin n → Fin D →₀ ℕ) (w₀ w : Fin n → ℂ)
    (hw : w ∈ Metric.ball w₀ 1) (ξ : Fin D →₀ ℕ) :
    ‖stepTime 0 γs w ξ‖ ≤
      if ξ ∈ Finset.image γs Finset.univ then ∑ i : Fin n, (‖w₀ i‖ + 1) else 0 := by
  simp only [stepTime_def, zero_add, Finset.sum_apply]
  by_cases hex : ξ ∈ Finset.image γs Finset.univ
  · rw [ite_eq_left hex]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      by_cases h : ξ = γs i
      · subst h; rw [Function.update_self]
        have hi : ‖w i - w₀ i‖ < 1 :=
          (norm_le_pi_norm (w - w₀) i).trans_lt (by simpa [dist_eq_norm] using hw)
        calc ‖w i‖ = ‖w₀ i + (w i - w₀ i)‖ := by ring_nf
          _ ≤ ‖w₀ i‖ + ‖w i - w₀ i‖ := norm_add_le _ _
          _ ≤ ‖w₀ i‖ + 1 := by linarith
      · rw [Function.update_of_ne h]; simp only [Pi.zero_apply, norm_zero]; positivity)
  · rw [ite_eq_right hex, Finset.sum_eq_zero fun i _ ↦ by
      rw [Function.update_of_ne fun h ↦ hex (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)]
      rfl, norm_zero]

private theorem stepTime_majorant_le {D n : ℕ} (γs : Fin n → Fin D →₀ ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (q r : ℕ) (α' : GradeIdx D q) (δ : GradeIdx D r) :
    (if α'.val ≤ δ.val then Real.exp
        (if (0 : Fin D →₀ ℕ) ∈ Finset.image γs Finset.univ then B else 0) *
      ∑ m ∈ Finset.range ((δ.val - α'.val).degree + 1),
        (m.factorial : ℝ)⁻¹ * genCoeffReal
          (fun ξ ↦ if ξ ∈ Finset.image γs Finset.univ then B else 0) m (δ.val - α'.val) else 0) ≤
      ‖vacuumWave (stepTime 0 γs (fun _ ↦ (B : ℂ))) q r α' δ‖ := by
  let u : (Fin D →₀ ℕ) → ℝ := fun ξ ↦ if ξ ∈ Finset.image γs Finset.univ then B else 0
  have hu0 : ∀ ξ, 0 ≤ u ξ := fun ξ ↦ by dsimp [u]; split_ifs <;> positivity
  let cnt : (Fin D →₀ ℕ) → ℝ := fun ξ ↦
    ((Finset.univ.filter fun j : Fin n ↦ γs j = ξ).card : ℝ) * B
  have hcnt0 : ∀ ξ, 0 ≤ cnt ξ := fun ξ ↦ by dsimp [cnt]; positivity
  have hv_eq : ∀ ξ, stepTime 0 γs (fun _ ↦ (B : ℂ)) ξ = ((cnt ξ : ℝ) : ℂ) := fun ξ ↦ by
    simp only [stepTime_def, zero_add, Finset.sum_apply, cnt, Finset.card_filter]
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : ξ = γs j
    · subst h; rw [Function.update_self]; simp
    · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h)]; simp
  have hu_le_cnt : ∀ ξ, u ξ ≤ cnt ξ := fun ξ ↦ by
    dsimp [u, cnt]; split_ifs with hex
    · obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hex
      have hpos : (1 : ℝ) ≤ (Finset.univ.filter fun j : Fin n ↦ γs j = ξ).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
      nlinarith
    · positivity
  have hgen_re : ∀ (m : ℕ) (η : Fin D →₀ ℕ),
      genCoeff (stepTime 0 γs (fun _ ↦ (B : ℂ))) m η = ((genCoeffReal cnt m η : ℝ) : ℂ) := by
    intro m; induction m with
    | zero => intro η; rw [genCoeff_zero]; dsimp only [genCoeffReal]; split_ifs <;> simp
    | succ m ih =>
      intro η; rw [genCoeff_succ]; dsimp only [genCoeffReal]; push_cast
      exact Finset.sum_congr rfl fun d _ ↦ by rw [ih d, hv_eq]
  have hgen_mono : ∀ (m : ℕ) (η : Fin D →₀ ℕ), genCoeffReal u m η ≤ genCoeffReal cnt m η := by
    intro m; induction m with
    | zero => intro η; dsimp only [genCoeffReal]; split_ifs <;> simp
    | succ m ih => intro η; exact Finset.sum_le_sum fun d _ ↦
                     mul_le_mul (ih d) (hu_le_cnt _) (hu0 _) (genCoeffReal_nonneg hcnt0 m d)
  change (if α'.val ≤ δ.val then Real.exp (u 0) *
    ∑ m ∈ Finset.range ((δ.val - α'.val).degree + 1),
      (m.factorial : ℝ)⁻¹ * genCoeffReal u m (δ.val - α'.val) else 0) ≤ _
  rw [vacuumWave_apply]
  by_cases hle : α'.val ≤ δ.val
  · rw [ite_eq_left hle, ite_eq_left hle, waveCoeff_def, norm_mul, Complex.norm_exp, hv_eq 0,
      Complex.ofReal_re]
    refine mul_le_mul (Real.exp_le_exp.mpr (hu_le_cnt 0)) ?_
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (genCoeffReal_nonneg hu0 m _))
      (Real.exp_nonneg _)
    have hsum_re : (∑ m ∈ Finset.range ((δ.val - α'.val).degree + 1),
          (m.factorial : ℂ)⁻¹ * genCoeff (stepTime 0 γs (fun _ ↦ (B : ℂ))) m (δ.val - α'.val)) =
        ((∑ m ∈ Finset.range ((δ.val - α'.val).degree + 1),
          (m.factorial : ℝ)⁻¹ * genCoeffReal cnt m (δ.val - α'.val) : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun m _ ↦ by rw [hgen_re m]
    rw [hsum_re, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦
      mul_nonneg (by positivity) (genCoeffReal_nonneg hcnt0 m _))]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hgen_mono m _) (by positivity)
  · rw [ite_eq_right hle, ite_eq_right hle, norm_zero]

private theorem norm_vacuumWave_stepTime_ball_le {D n : ℕ} (γs : Fin n → Fin D →₀ ℕ)
    {w₀ w : Fin n → ℂ} (hw : w ∈ Metric.ball w₀ 1) (q r : ℕ)
    (α' : GradeIdx D q) (δ : GradeIdx D r) :
    ‖vacuumWave (stepTime 0 γs w) q r α' δ‖ ≤
      ‖vacuumWave (stepTime 0 γs fun _ ↦ ((∑ i : Fin n, (‖w₀ i‖ + 1) : ℝ) : ℂ)) q r α' δ‖ := by
  have hB0 : 0 ≤ ∑ i : Fin n, (‖w₀ i‖ + 1) := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hu0 : ∀ ξ : Fin D →₀ ℕ,
      0 ≤ (if ξ ∈ Finset.image γs Finset.univ then ∑ i : Fin n, (‖w₀ i‖ + 1) else 0) :=
    fun _ ↦ by split_ifs <;> positivity
  exact (norm_vacuumWave_le_majorant _ hu0 (stepTime_ball_bound γs w₀ w hw) q r α' δ).trans
    (stepTime_majorant_le γs hB0 q r α' δ)

private theorem spectralPow_mul_vacuumWave_apply {D : ℕ} (t : TimeSeq D) (γ : Fin D →₀ ℕ)
    (l r : ℕ) (β : GradeIdx D l) (δ : GradeIdx D r) :
    ((spectralPow D γ).mul (vacuumWave t)) l r β δ =
      vacuumWave t (l + γ.degree) r
        ⟨β.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, β.degree_val]⟩ δ := by
  let β' : GradeIdx D (l + γ.degree) :=
    ⟨β.val + γ, by rw [← Finsupp.degree_eq_sum, map_add, β.degree_val]⟩
  have hβ' : spectralPow D γ l (l + γ.degree) β β' = 1 := by
    rw [spectralPow_apply]; exact ite_eq_left rfl
  have hvan : ∀ q : ℕ, l + γ.degree + 1 ≤ q → spectralPow D γ l q = 0 :=
    fun _ hq ↦ spectralPow_eq_zero_of_ne (by omega)
  rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hvan, Matrix.sum_apply,
    Finset.sum_eq_single (l + γ.degree)
      (fun q _ hq ↦ by rw [spectralPow_eq_zero_of_ne hq, Matrix.zero_mul, Matrix.zero_apply])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
    Matrix.mul_apply,
    Finset.sum_eq_single β' (fun a _ hne ↦ by
      rw [spectralPow_apply, ite_eq_right fun h ↦ hne (GradeIdx.ext h.symm), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h), hβ', one_mul]

private theorem hasFDerivAt_vacuumWave_stepTime {D n : ℕ} (γs : Fin n → Fin D →₀ ℕ)
    (k r : ℕ) (α : GradeIdx D k) (δ : GradeIdx D r) (w : Fin n → ℂ) :
    HasFDerivAt (fun x : Fin n → ℂ ↦ vacuumWave (stepTime 0 γs x) k r α δ)
      (∑ i : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).smulRight
        (((spectralPow D (γs i)).mul (vacuumWave (stepTime 0 γs w))) k r α δ)) w := by
  rw [← fderiv_vacuumWave_stepTime]
  exact ((contDiff_vacuumWave_stepTime 0 γs k r α δ).differentiable (by simp) w).hasFDerivAt

private theorem hasFDerivAt_vacuumWave_stepTime_mul {D n : ℕ} (γs : Fin n → Fin D →₀ ℕ)
    (k l : ℕ) (α : GradeIdx D k) (η : GradeIdx D l) {M : GradedBlockMat D ℂ}
    (hM : IsExpBoundedMat M) (w₀ : Fin n → ℂ) :
    HasFDerivAt (fun w : Fin n → ℂ ↦ ((vacuumWave (stepTime 0 γs w)).mul M) k l α η)
      (∑ i : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).smulRight
        (((vacuumWave (stepTime 0 γs w₀)).mul ((spectralPow D (γs i)).mul M)) k l α η)) w₀ := by
  obtain ⟨C, R, hC, hR, hb⟩ := id hM
  have hR0 : 0 ≤ R := by linarith
  let B : ℝ := ∑ i : Fin n, (‖w₀ i‖ + 1)
  let t_maj : TimeSeq D := stepTime 0 γs fun _ ↦ (B : ℂ)
  let f : ℕ → (Fin n → ℂ) → ℂ := fun r w ↦ (vacuumWave (stepTime 0 γs w) k r * M r l) α η
  let f' : ℕ → (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] ℂ := fun r w ↦
    ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).smulRight
      (((spectralPow D (γs i)).mul (vacuumWave (stepTime 0 γs w)) k r * M r l) α η)
  let α_i : ∀ i : Fin n, GradeIdx D (k + (γs i).degree) := fun i ↦
    ⟨α.val + γs i, by rw [← Finsupp.degree_eq_sum, map_add, α.degree_val]⟩
  let maj : ℕ → ℝ := fun r ↦ ∑ i : Fin n, (C * R ^ l) *
    ((∑ δ : GradeIdx D r, ‖vacuumWave t_maj (k + (γs i).degree) r (α_i i) δ‖) * R ^ r)
  have hmaj_sum : Summable maj := summable_sum fun i _ ↦
    (vacuumWave_row_norm_summable t_maj hR (fun _ ↦ le_rfl)
      ((isEntireTime_stepTime isEntireTime_zero γs _) R hR0) (k + (γs i).degree) (α_i i)).1.mul_left
      (C * R ^ l)
  have hf_deriv : ∀ r w, w ∈ Metric.ball w₀ 1 → HasFDerivAt (f r) (f' r w) w := fun r w _ ↦ by
    rw [show f r = fun x ↦ ∑ δ : GradeIdx D r,
        M r l δ η • vacuumWave (stepTime 0 γs x) k r α δ from funext fun x ↦
      Matrix.mul_apply.trans (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
    refine (HasFDerivAt.fun_sum fun δ _ ↦
      (hasFDerivAt_vacuumWave_stepTime γs k r α δ w).const_smul (M r l δ η)).congr_fderiv ?_
    dsimp only [f']
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.mul_apply]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun δ _ ↦ by ring)
  have hf'_b : ∀ r w, w ∈ Metric.ball w₀ 1 → ‖f' r w‖ ≤ maj r := fun r w hw ↦ by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hop : ‖(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i :
        (Fin n → ℂ) →L[ℂ] ℂ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simpa using norm_le_pi_norm v i
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
    rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
    calc ∑ δ : GradeIdx D r,
            ‖((spectralPow D (γs i)).mul (vacuumWave (stepTime 0 γs w))) k r α δ * M r l δ η‖
        ≤ ∑ δ : GradeIdx D r,
            ‖vacuumWave t_maj (k + (γs i).degree) r (α_i i) δ‖ * (C * R ^ (r + l)) :=
          Finset.sum_le_sum fun δ _ ↦ by
            rw [norm_mul, spectralPow_mul_vacuumWave_apply]
            exact mul_le_mul (norm_vacuumWave_stepTime_ball_le γs hw _ r (α_i i) δ)
              (hb r l δ η) (norm_nonneg _) (norm_nonneg _)
      _ = (C * R ^ l) *
            ((∑ δ : GradeIdx D r, ‖vacuumWave t_maj (k + (γs i).degree) r (α_i i) δ‖) * R ^ r) := by
          rw [← Finset.sum_mul, pow_add]; ring
  have hts := hasFDerivAt_tsum_of_isPreconnected hmaj_sum Metric.isOpen_ball
    (convex_ball w₀ 1).isPreconnected hf_deriv hf'_b (Metric.mem_ball_self zero_lt_one)
    (Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
      ((isEntireTime_stepTime isEntireTime_zero γs w₀) R hR0) k l).1 α) η)
    (Metric.mem_ball_self zero_lt_one)
  rw [show (fun w : Fin n → ℂ ↦ ((vacuumWave (stepTime 0 γs w)).mul M) k l α η) =
      fun w ↦ ∑' r : ℕ, f r w from funext fun w ↦
    ((norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl)
      ((isEntireTime_stepTime isEntireTime_zero γs w) R hR0) k l).2 α η).1]
  refine hts.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hf'_sum : Summable fun r : ℕ ↦ f' r w₀ := Summable.of_norm_bounded hmaj_sum
    fun r ↦ hf'_b r w₀ (Metric.mem_ball_self zero_lt_one)
  have happ : (∑' r : ℕ, f' r w₀) v = ∑' r : ℕ, f' r w₀ v :=
    (ContinuousLinearMap.apply ℂ ℂ v).map_tsum hf'_sum
  rw [happ]
  simp only [f', FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  let t₀ := stepTime 0 γs w₀
  have hshift : ∀ i : Fin n,
      (∀ q : ℕ, (((spectralPow D (γs i)).mul (vacuumWave t₀)) k (q + (γs i).degree) *
          M (q + (γs i).degree) l) α η =
        (vacuumWave t₀ k q * ((spectralPow D (γs i)).mul M) q l) α η) ∧
      (∀ r ∉ Set.range (fun q : ℕ ↦ q + (γs i).degree),
        (((spectralPow D (γs i)).mul (vacuumWave t₀)) k r * M r l) α η = 0) := fun i ↦ by
    refine ⟨fun q ↦ ?_, fun r hnot ↦ ?_⟩
    · rw [← vacuumWave_comm_spectralPow]
      have hcv : ∀ m : ℕ, q + 1 ≤ m → spectralPow D (γs i) m (q + (γs i).degree) = 0 :=
        fun m hm ↦ spectralPow_eq_zero_of_ne (by omega)
      have hrv : ∀ m : ℕ, q + (γs i).degree + 1 ≤ m → spectralPow D (γs i) q m = 0 :=
        fun m hm ↦ spectralPow_eq_zero_of_ne (by omega)
      have hL : ((vacuumWave t₀).mul (spectralPow D (γs i))) k (q + (γs i).degree) =
          vacuumWave t₀ k q * spectralPow D (γs i) q (q + (γs i).degree) := by
        rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ hcv,
          Finset.sum_eq_single q (fun m _ hm ↦ by
            rw [spectralPow_eq_zero_of_ne (by omega), Matrix.mul_zero])
            (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) h)]
      have hR' : ((spectralPow D (γs i)).mul M) q l =
          spectralPow D (γs i) q (q + (γs i).degree) * M (q + (γs i).degree) l := by
        rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ hrv,
          Finset.sum_eq_single (q + (γs i).degree) (fun m _ hm ↦ by
            rw [spectralPow_eq_zero_of_ne hm, Matrix.zero_mul])
            (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
      rw [hL, hR', Matrix.mul_assoc]
    · rw [← vacuumWave_comm_spectralPow]
      have hvan : ((vacuumWave t₀).mul (spectralPow D (γs i))) k r = 0 := by
        rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := 0) fun m _ ↦
          spectralPow_eq_zero_of_ne fun h ↦ hnot ⟨m, h.symm⟩, Finset.range_zero, Finset.sum_empty]
      rw [hvan, Matrix.zero_mul, Matrix.zero_apply]
  have hcomm_i : ∀ i : Fin n, Summable fun r : ℕ ↦
      v i * (((spectralPow D (γs i)).mul (vacuumWave t₀) k r * M r l) α η) := fun i ↦ by
    obtain ⟨C', R', hC', hR', hb'⟩ := spectralPow_mul_expBounded hM (γs i)
    have hq_sum : Summable fun q : ℕ ↦
        v i * (((spectralPow D (γs i)).mul (vacuumWave t₀) k (q + (γs i).degree) *
          M (q + (γs i).degree) l) α η) :=
      ((Pi.summable.mp (Pi.summable.mp (norm_vacuumWave_mul_le hC' hR' hb'
        (fun _ ↦ le_rfl) ((isEntireTime_stepTime isEntireTime_zero γs w₀) R' (by linarith))
        k l).1 α) η).mul_left (v i)).congr fun q ↦ by rw [(hshift i).1 q]
    exact ((add_left_injective (γs i).degree).summable_iff fun r hnot ↦ by
      rw [(hshift i).2 r hnot, mul_zero]).mp hq_sum
  rw [Summable.tsum_finsetSum fun i _ ↦ hcomm_i i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tsum_mul_left]; congr 1
  obtain ⟨C', R', hC', hR', hb'⟩ := spectralPow_mul_expBounded hM (γs i)
  rw [← (add_left_injective (γs i).degree).tsum_eq
    (Function.support_subset_iff'.mpr (hshift i).2),
    ((norm_vacuumWave_mul_le hC' hR' hb' (fun _ ↦ le_rfl)
      ((isEntireTime_stepTime isEntireTime_zero γs w₀) R' (by linarith)) k l).2 α η).1]
  exact tsum_congr (hshift i).1

private theorem vacuumWave_mul_mul_spectralPow_transpose {D : ℕ} {N : GradedBlockMat D ℂ}
    (hN : IsExpBoundedMat N) {s : TimeSeq D} (hs : IsEntireTime s) (γ : Fin D →₀ ℕ) :
    ((vacuumWave s).mul N).mul (spectralPow D γ).transpose =
      (vacuumWave s).mul (N.mul (spectralPow D γ).transpose) := by
  obtain ⟨C, R, hC, hR, hb⟩ := id hN
  have hR0 : 0 ≤ R := by linarith
  have hsp : ∀ (X : GradedBlockMat D ℂ) (p q : ℕ),
      (X.mul (spectralPow D γ).transpose) p q =
        X p (q + γ.degree) * (spectralPow D γ q (q + γ.degree))ᵀ := fun X p q ↦ by
    rw [GradedBlockMat.mul_apply_eq_sum_of_col_vanish _ _ (N := q + γ.degree + 1) (fun r hr ↦ by
      rw [GradedBlockMat.transpose_apply, spectralPow_eq_zero_of_ne (by omega),
        Matrix.transpose_zero]),
      Finset.sum_eq_single (q + γ.degree) (fun r _ hr ↦ by
        rw [GradedBlockMat.transpose_apply, spectralPow_eq_zero_of_ne hr,
          Matrix.transpose_zero, Matrix.mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
      GradedBlockMat.transpose_apply]
  obtain ⟨C', R', hC', hR', hb'⟩ :=
    IsExpBoundedMat.transpose (spectralPow_mul_expBounded (IsExpBoundedMat.transpose hN) γ)
  have hNR_eq : N.mul (spectralPow D γ).transpose =
      ((spectralPow D γ).mul N.transpose).transpose := by
    rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]
  refine GradedBlockMat.ext_entry fun p q a b ↦ ?_
  rw [hsp ((vacuumWave s).mul N) p q, Matrix.mul_apply,
    hNR_eq, ((norm_vacuumWave_mul_le hC' hR' hb' (fun _ ↦ le_rfl) (hs R' (by linarith)) p q).2
      a b).1]
  have hWN := norm_vacuumWave_mul_le hC hR hb (fun _ ↦ le_rfl) (hs R hR0) p (q + γ.degree)
  simp_rw [← hNR_eq, hsp N _ q, ← Matrix.mul_assoc]
  have hsum_c : ∀ c : GradeIdx D (q + γ.degree),
      Summable fun m : ℕ ↦ (vacuumWave s p m * N m (q + γ.degree)) a c :=
    fun c ↦ Pi.summable.mp (Pi.summable.mp hWN.1 a) c
  calc ∑ c : GradeIdx D (q + γ.degree),
          ((vacuumWave s).mul N) p (q + γ.degree) a c *
            (spectralPow D γ q (q + γ.degree))ᵀ c b
      = ∑ c : GradeIdx D (q + γ.degree),
          ∑' m : ℕ, (vacuumWave s p m * N m (q + γ.degree)) a c *
            (spectralPow D γ q (q + γ.degree))ᵀ c b :=
        Finset.sum_congr rfl fun c _ ↦ by rw [(hWN.2 a c).1, tsum_mul_right]
    _ = ∑' m : ℕ, ((vacuumWave s p m * N m (q + γ.degree)) *
          (spectralPow D γ q (q + γ.degree))ᵀ) a b := by
        rw [← Summable.tsum_finsetSum fun c _ ↦ (hsum_c c).mul_right _]
        exact tsum_congr fun m ↦ Matrix.mul_apply.symm

private theorem hasFDerivAt_todaGram_stepTime {D n m : ℕ} (γs₁ : Fin n → Fin D →₀ ℕ)
    (γs₂ : Fin m → Fin D →₀ ℕ) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l)
    {M : GradedBlockMat D ℂ} (hM : IsExpBoundedMat M) (w₀ : (Fin n → ℂ) × (Fin m → ℂ)) :
    HasFDerivAt (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β)
      ((∑ i : Fin n, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ))).smulRight
          (todaGram ((spectralPow D (γs₁ i)).mul M)
            (stepTime 0 γs₁ w₀.1) (stepTime 0 γs₂ w₀.2) k l α β)) -
        ∑ j : Fin m, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ))).smulRight
          (todaGram (M.mul (spectralPow D (γs₂ j)).transpose)
            (stepTime 0 γs₁ w₀.1) (stepTime 0 γs₂ w₀.2) k l α β)) w₀ := by
  obtain ⟨C, R, hC, hR, hb⟩ := id hM
  have hR0 : 0 ≤ R := by linarith
  let E := (Fin n → ℂ) × (Fin m → ℂ)
  let u_fn : ∀ r : ℕ, GradeIdx D r → E → ℂ := fun r δ w ↦
    vacuumWave (stepTime 0 γs₂ (-w.2)) l r β δ
  let u_fd : ∀ r : ℕ, GradeIdx D r → E → E →L[ℂ] ℂ := fun r δ w ↦
    -∑ j : Fin m, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
      (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ))).smulRight
      (((spectralPow D (γs₂ j)).mul (vacuumWave (stepTime 0 γs₂ (-w.2)))) l r β δ)
  let v_fn : ∀ r : ℕ, GradeIdx D r → E → ℂ := fun r δ w ↦
    ((vacuumWave (stepTime 0 γs₁ w.1)).mul M) k r α δ
  let v_fd : ∀ r : ℕ, GradeIdx D r → E → E →L[ℂ] ℂ := fun r δ w ↦
    ∑ i : Fin n, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).comp
      (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ))).smulRight
      (((vacuumWave (stepTime 0 γs₁ w.1)).mul ((spectralPow D (γs₁ i)).mul M)) k r α δ)
  let g : ℕ → E → ℂ := fun r w ↦ ∑ δ : GradeIdx D r, u_fn r δ w * v_fn r δ w
  let g' : ℕ → E → E →L[ℂ] ℂ := fun r w ↦
    ∑ δ : GradeIdx D r, (u_fn r δ w • v_fd r δ w + v_fn r δ w • u_fd r δ w)
  have hu_d : ∀ r δ w, HasFDerivAt (u_fn r δ) (u_fd r δ w) w := fun r δ w ↦ by
    have hcomp := (hasFDerivAt_vacuumWave_stepTime γs₂ l r β δ (-w.2)).comp w
      ((hasFDerivAt_snd (𝕜 := ℂ) (E := Fin n → ℂ) (F := Fin m → ℂ) (p := w)).neg)
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      dsimp only [u_fd]; simp [ContinuousLinearMap.smulRight_apply])
  have hv_d : ∀ r δ w, HasFDerivAt (v_fn r δ) (v_fd r δ w) w := fun r δ w ↦ by
    have hcomp := (hasFDerivAt_vacuumWave_stepTime_mul γs₁ k r α δ hM w.1).comp w
      (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin n → ℂ) (F := Fin m → ℂ) (p := w))
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      dsimp only [v_fd]; simp [ContinuousLinearMap.smulRight_apply])
  have hg_d : ∀ r w, w ∈ Metric.ball w₀ 1 → HasFDerivAt (g r) (g' r w) w := fun r w _ ↦
    HasFDerivAt.fun_sum fun δ _ ↦ (hu_d r δ w).mul (hv_d r δ w)
  let B₁ : ℝ := ∑ i : Fin n, (‖w₀.1 i‖ + 1)
  let u₁ : (Fin D →₀ ℕ) → ℝ := fun ξ ↦ if ξ ∈ Finset.image γs₁ Finset.univ then B₁ else 0
  have hu₁_sum : Summable fun ξ : Fin D →₀ ℕ ↦ u₁ ξ * R ^ ξ.degree :=
    summable_of_ne_finset_zero (s := Finset.image γs₁ Finset.univ) fun ξ hnot ↦ by
      dsimp only [u₁]; rw [ite_eq_right hnot, zero_mul]
  let E₁ : ℝ := Real.exp (u₁ 0 + ∑' ξ : Fin D →₀ ℕ, u₁ ξ * R ^ ξ.degree)
  let K_l : ℝ := C * E₁ * R ^ k
  let K_r : ℝ := ∑ i : Fin n, C * R ^ (γs₁ i).degree * E₁ * R ^ k
  let K₁ : ℝ := K_l + K_r
  let B₂ : ℝ := ∑ j : Fin m, (‖(-w₀.2) j‖ + 1)
  let t₂_maj : TimeSeq D := stepTime 0 γs₂ fun _ ↦ (B₂ : ℂ)
  let β_j : ∀ j : Fin m, GradeIdx D (l + (γs₂ j).degree) := fun j ↦
    ⟨β.val + γs₂ j, by rw [← Finsupp.degree_eq_sum, map_add, β.degree_val]⟩
  let maj : ℕ → ℝ := fun r ↦ K₁ *
    (((∑ δ : GradeIdx D r, ‖vacuumWave t₂_maj l r β δ‖) * R ^ r) +
      ∑ j : Fin m, ((∑ δ : GradeIdx D r, ‖vacuumWave t₂_maj (l + (γs₂ j).degree) r (β_j j) δ‖) *
        R ^ r))
  have hmaj_sum : Summable maj :=
    (((vacuumWave_row_norm_summable t₂_maj hR (fun _ ↦ le_rfl)
      ((isEntireTime_stepTime isEntireTime_zero γs₂ _) R hR0) l β).1).add
      (summable_sum fun j _ ↦ (vacuumWave_row_norm_summable t₂_maj hR (fun _ ↦ le_rfl)
        ((isEntireTime_stepTime isEntireTime_zero γs₂ _) R hR0)
        (l + (γs₂ j).degree) (β_j j)).1)).mul_left K₁
  have hg'_b : ∀ r w, w ∈ Metric.ball w₀ 1 → ‖g' r w‖ ≤ maj r := fun r w hw ↦ by
    have hw₁ : w.1 ∈ Metric.ball w₀.1 1 :=
      Metric.mem_ball.mpr ((le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hw))
    have hw₂ : -w.2 ∈ Metric.ball (-w₀.2) 1 :=
      Metric.mem_ball.mpr (by
        rw [dist_neg_neg]; exact (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hw))
    have hv_b : ∀ δ : GradeIdx D r, ‖v_fn r δ w‖ ≤ K_l * R ^ r := fun δ ↦
      (((norm_vacuumWave_mul_le hC hR hb (stepTime_ball_bound γs₁ w₀.1 w.1 hw₁) hu₁_sum k r).2
        α δ).2).trans_eq (by dsimp only [K_l]; rw [pow_add]; ring)
    have hv'_b : ∀ δ : GradeIdx D r, ‖v_fd r δ w‖ ≤ K_r * R ^ r := fun δ ↦ by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      have hop : ‖((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ)))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          rw [one_mul, Prod.norm_def]
          exact (norm_le_pi_norm z.1 i).trans (le_max_left ‖z.1‖ ‖z.2‖)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      refine ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
      have hb_i : ∀ p q (a : GradeIdx D p) (b : GradeIdx D q),
          ‖((spectralPow D (γs₁ i)).mul M) p q a b‖ ≤
            (C * R ^ (γs₁ i).degree) * R ^ (p + q) := fun p q a b ↦ by
        let a' : GradeIdx D (p + (γs₁ i).degree) :=
          ⟨a.val + γs₁ i, by rw [← Finsupp.degree_eq_sum, map_add, a.degree_val]⟩
        have ha' : spectralPow D (γs₁ i) p (p + (γs₁ i).degree) a a' = 1 := by
          rw [spectralPow_apply]; exact ite_eq_left rfl
        rw [GradedBlockMat.mul_apply_eq_sum_of_row_vanish _ _ (N := p + (γs₁ i).degree + 1)
          (fun _ hq ↦ spectralPow_eq_zero_of_ne (by omega)), Matrix.sum_apply,
          Finset.sum_eq_single (p + (γs₁ i).degree)
            (fun q' _ hq' ↦ by rw [spectralPow_eq_zero_of_ne hq', Matrix.zero_mul,
              Matrix.zero_apply])
            (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h),
          Matrix.mul_apply, Finset.sum_eq_single a' (fun x _ hne ↦ by
            rw [spectralPow_apply, ite_eq_right fun h ↦ hne (GradeIdx.ext h.symm), zero_mul])
            (fun h ↦ absurd (Finset.mem_univ _) h), ha', one_mul]
        exact (hb _ q a' b).trans_eq (by rw [pow_add, pow_add]; ring)
      exact (((norm_vacuumWave_mul_le (mul_nonneg hC (pow_nonneg hR0 _)) hR hb_i
        (stepTime_ball_bound γs₁ w₀.1 w.1 hw₁) hu₁_sum k r).2 α δ).2).trans_eq
        (by rw [pow_add]; ring)
    have hu_b : ∀ δ : GradeIdx D r, ‖u_fn r δ w‖ ≤ ‖vacuumWave t₂_maj l r β δ‖ :=
      fun δ ↦ norm_vacuumWave_stepTime_ball_le γs₂ hw₂ l r β δ
    have hu'_b : ∀ δ : GradeIdx D r, ‖u_fd r δ w‖ ≤
        ∑ j : Fin m, ‖vacuumWave t₂_maj (l + (γs₂ j).degree) r (β_j j) δ‖ := fun δ ↦ by
      rw [norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hop : ‖((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ)))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          rw [one_mul, Prod.norm_def]
          exact (norm_le_pi_norm z.2 j).trans (le_max_right ‖z.1‖ ‖z.2‖)
      rw [ContinuousLinearMap.norm_smulRight_apply]
      refine ((mul_le_mul_of_nonneg_right hop (norm_nonneg _)).trans_eq (one_mul _)).trans ?_
      rw [spectralPow_mul_vacuumWave_apply]
      exact norm_vacuumWave_stepTime_ball_le γs₂ hw₂ _ r (β_j j) δ
    refine (norm_sum_le _ _).trans ?_
    calc ∑ δ : GradeIdx D r, ‖u_fn r δ w • v_fd r δ w + v_fn r δ w • u_fd r δ w‖
        ≤ ∑ δ : GradeIdx D r, K₁ * R ^ r *
            (‖vacuumWave t₂_maj l r β δ‖ +
              ∑ j : Fin m, ‖vacuumWave t₂_maj (l + (γs₂ j).degree) r (β_j j) δ‖) :=
          Finset.sum_le_sum fun δ _ ↦ by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul]
            have hK_r : 0 ≤ K_r := Finset.sum_nonneg fun _ _ ↦ by positivity
            have hK_l : 0 ≤ K_l := by dsimp only [K_l]; positivity
            have h1 := mul_le_mul (hu_b δ) (hv'_b δ) (norm_nonneg _) (norm_nonneg _)
            have h2 := mul_le_mul (hv_b δ) (hu'_b δ) (norm_nonneg _)
              (mul_nonneg hK_l (pow_nonneg hR0 _))
            have hex1 : 0 ≤ K_l * R ^ r * ‖vacuumWave t₂_maj l r β δ‖ :=
              mul_nonneg (mul_nonneg hK_l (pow_nonneg hR0 _)) (norm_nonneg _)
            have hex2 : 0 ≤ K_r * R ^ r *
                ∑ j : Fin m, ‖vacuumWave t₂_maj (l + (γs₂ j).degree) r (β_j j) δ‖ :=
              mul_nonneg (mul_nonneg hK_r (pow_nonneg hR0 _))
                (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            dsimp only [K₁]; linarith
      _ = maj r := by
          dsimp only [maj]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
          simp_rw [← Finset.sum_mul]; ring
  have htr_eq : ∀ w : E,
      (Summable fun r : ℕ ↦ g r w) ∧
      todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β = ∑' r : ℕ, g r w := fun w ↦ by
    obtain ⟨C', hC', hb'⟩ := vacuumWave_mul_expBounded hC hR hb
      (isEntireTime_stepTime isEntireTime_zero γs₁ w.1)
    have htr : todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β =
        ((vacuumWave (stepTime 0 γs₂ (-w.2))).mul
          ((vacuumWave (stepTime 0 γs₁ w.1)).mul M).transpose) l k β α := by
      have h := congrArg (fun X : GradedBlockMat D ℂ ↦ X l k β α)
        (GradedBlockMat.transpose_mul ((vacuumWave (stepTime 0 γs₁ w.1)).mul M)
          (vacuumWave (-stepTime 0 γs₂ w.2)).transpose)
      have hn : -stepTime 0 γs₂ w.2 = stepTime 0 γs₂ (-w.2) := by
        simpa using (stepTime_neg (0 : TimeSeq D) γs₂ w.2).symm
      simpa only [todaGram_def, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
        GradedBlockMat.transpose_transpose, hn] using h
    have hN := norm_vacuumWave_mul_le (G := ((vacuumWave (stepTime 0 γs₁ w.1)).mul M).transpose)
      hC' hR (fun p q a b ↦ by rw [add_comm p q]; exact hb' q p b a) (fun _ ↦ le_rfl)
      ((isEntireTime_stepTime isEntireTime_zero γs₂ (-w.2)) R hR0) l k
    have hterm_eq : ∀ r : ℕ, (vacuumWave (stepTime 0 γs₂ (-w.2)) l r *
        ((vacuumWave (stepTime 0 γs₁ w.1)).mul M).transpose r k) β α = g r w := fun r ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun δ _ ↦ by
        rw [GradedBlockMat.transpose_apply, Matrix.transpose_apply]
    exact ⟨(Pi.summable.mp (Pi.summable.mp hN.1 β) α).congr hterm_eq,
      htr.trans (((hN.2 β α).1).trans (tsum_congr hterm_eq))⟩
  have hts_raw := hasFDerivAt_tsum_of_isPreconnected hmaj_sum Metric.isOpen_ball
    (convex_ball w₀ 1).isPreconnected hg_d hg'_b (Metric.mem_ball_self zero_lt_one)
    (htr_eq w₀).1 (Metric.mem_ball_self zero_lt_one)
  have hts : HasFDerivAt
      (fun w : E ↦ todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β)
      (∑' r : ℕ, g' r w₀) w₀ := by
    rw [show (fun w : E ↦ todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β) =
        fun y : E ↦ ∑' r : ℕ, g r y from funext fun w ↦ (htr_eq w).2]
    exact hts_raw
  have hs₁0 := isEntireTime_stepTime isEntireTime_zero γs₁ w₀.1
  have hs₂0 := isEntireTime_stepTime isEntireTime_zero γs₂ w₀.2
  have hMR_exp : IsExpBoundedMat (M.mul (vacuumWave (-stepTime 0 γs₂ w₀.2)).transpose) := by
    rw [show M.mul (vacuumWave (-stepTime 0 γs₂ w₀.2)).transpose =
        ((vacuumWave (-stepTime 0 γs₂ w₀.2)).mul M.transpose).transpose by
      rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]]
    obtain ⟨C', hC', hb'⟩ := vacuumWave_mul_expBounded hC hR
      (fun p q a b ↦ by rw [add_comm p q]; exact hb q p b a) hs₂0.neg
    exact IsExpBoundedMat.transpose ⟨C', R, hC', hR, hb'⟩
  have hd₁_A := (show HasFDerivAt
      (fun w : E ↦ todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β)
      (∑' r : ℕ, g' r w₀) (w₀.1, w₀.2) from hts).comp w₀.1
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) w₀.1 w₀.2)
  have hd₁_B : HasFDerivAt
      (fun x₁ : Fin n → ℂ ↦ todaGram M (stepTime 0 γs₁ x₁) (stepTime 0 γs₂ w₀.2) k l α β)
      (∑ i : Fin n, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).smulRight
        (todaGram ((spectralPow D (γs₁ i)).mul M)
          (stepTime 0 γs₁ w₀.1) (stepTime 0 γs₂ w₀.2) k l α β)) w₀.1 := by
    rw [show (fun x₁ : Fin n → ℂ ↦ todaGram M (stepTime 0 γs₁ x₁) (stepTime 0 γs₂ w₀.2) k l α β) =
        fun x₁ ↦ ((vacuumWave (stepTime 0 γs₁ x₁)).mul
          (M.mul (vacuumWave (-stepTime 0 γs₂ w₀.2)).transpose)) k l α β from funext fun x₁ ↦ by
      rw [todaGram_def, vacuumWave_mul_transpose_assoc hM
        (isEntireTime_stepTime isEntireTime_zero γs₁ x₁) hs₂0.neg]]
    refine (hasFDerivAt_vacuumWave_stepTime_mul γs₁ k l α β hMR_exp w₀.1).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v₁ ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    have hsp_assoc : ((spectralPow D (γs₁ i)).mul M).mul
        (vacuumWave (-stepTime 0 γs₂ w₀.2)).transpose =
        (spectralPow D (γs₁ i)).mul (M.mul (vacuumWave (-stepTime 0 γs₂ w₀.2)).transpose) := by
      have ht := congrArg GradedBlockMat.transpose
        (vacuumWave_mul_mul_spectralPow_transpose (IsExpBoundedMat.transpose hM) hs₂0.neg (γs₁ i))
      simpa only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose] using ht.symm
    rw [todaGram_def, vacuumWave_mul_transpose_assoc (spectralPow_mul_expBounded hM (γs₁ i))
      hs₁0 hs₂0.neg, hsp_assoc]
  have hWL_exp : IsExpBoundedMat (((vacuumWave (stepTime 0 γs₁ w₀.1)).mul M).transpose) := by
    obtain ⟨C', hC', hb'⟩ := vacuumWave_mul_expBounded hC hR hb hs₁0
    exact IsExpBoundedMat.transpose ⟨C', R, hC', hR, hb'⟩
  have hd₂_A := (show HasFDerivAt
      (fun w : E ↦ todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β)
      (∑' r : ℕ, g' r w₀) (w₀.1, w₀.2) from hts).comp w₀.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w₀.1 w₀.2)
  have hd₂_B : HasFDerivAt
      (fun x₂ : Fin m → ℂ ↦ todaGram M (stepTime 0 γs₁ w₀.1) (stepTime 0 γs₂ x₂) k l α β)
      (-∑ j : Fin m, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).smulRight
        (todaGram (M.mul (spectralPow D (γs₂ j)).transpose)
          (stepTime 0 γs₁ w₀.1) (stepTime 0 γs₂ w₀.2) k l α β)) w₀.2 := by
    rw [show (fun x₂ : Fin m → ℂ ↦ todaGram M (stepTime 0 γs₁ w₀.1) (stepTime 0 γs₂ x₂) k l α β) =
        fun x₂ ↦ ((vacuumWave (stepTime 0 γs₂ (-x₂))).mul
          ((vacuumWave (stepTime 0 γs₁ w₀.1)).mul M).transpose) l k β α from funext fun x₂ ↦ by
      have h := congrArg (fun X : GradedBlockMat D ℂ ↦ X l k β α)
        (GradedBlockMat.transpose_mul ((vacuumWave (stepTime 0 γs₁ w₀.1)).mul M)
          (vacuumWave (-stepTime 0 γs₂ x₂)).transpose)
      have hn : -stepTime 0 γs₂ x₂ = stepTime 0 γs₂ (-x₂) := by
        simpa using (stepTime_neg (0 : TimeSeq D) γs₂ x₂).symm
      simpa only [todaGram_def, GradedBlockMat.transpose_apply, Matrix.transpose_apply,
        GradedBlockMat.transpose_transpose, hn] using h]
    refine ((hasFDerivAt_vacuumWave_stepTime_mul γs₂ l k β α hWL_exp (-w₀.2)).comp w₀.2
      (hasFDerivAt_id w₀.2).neg).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v₂ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    have htr : ((vacuumWave (stepTime 0 γs₂ (-w₀.2))).mul
        ((spectralPow D (γs₂ j)).mul ((vacuumWave (stepTime 0 γs₁ w₀.1)).mul M).transpose)) =
        (((vacuumWave (stepTime 0 γs₁ w₀.1)).mul (M.mul (spectralPow D (γs₂ j)).transpose)).mul
          (vacuumWave (-stepTime 0 γs₂ w₀.2)).transpose).transpose := by
      have hn0 : -stepTime 0 γs₂ w₀.2 = stepTime 0 γs₂ (-w₀.2) := by
        simpa using (stepTime_neg (0 : TimeSeq D) γs₂ w₀.2).symm
      rw [← vacuumWave_mul_mul_spectralPow_transpose hM hs₁0 (γs₂ j)]
      simp only [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose, hn0]
    rw [htr, GradedBlockMat.transpose_apply, Matrix.transpose_apply, ← todaGram_def]
  have heq₁ := hd₁_A.unique hd₁_B
  have heq₂ := hd₂_A.unique hd₂_B
  refine hts.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv_split : v = ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin m → ℂ) v.1 +
      ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin m → ℂ) v.2 := by ext <;> simp
  conv_lhs => rw [hv_split, map_add]
  change ((∑' r : ℕ, g' r w₀).comp (ContinuousLinearMap.inl ℂ (Fin n → ℂ) (Fin m → ℂ))) v.1 +
      ((∑' r : ℕ, g' r w₀).comp (ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin m → ℂ))) v.2 = _
  rw [heq₁, heq₂]
  simp only [add_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sub_eq_add_neg]
  rfl

private theorem contDiff_todaGram_stepTime_zero {D n m : ℕ} (γs₁ : Fin n → Fin D →₀ ℕ)
    (γs₂ : Fin m → Fin D →₀ ℕ) (k l : ℕ) (α : GradeIdx D k) (β : GradeIdx D l) :
    ∀ (N : ℕ) {M : GradedBlockMat D ℂ}, IsExpBoundedMat M →
      ContDiff ℂ N (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β)
  | 0, _, hM => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun w ↦ (hasFDerivAt_todaGram_stepTime γs₁ γs₂ k l α β hM w).continuousAt
  | N + 1, M, hM => by
    rw [show ((N + 1 : ℕ) : WithTop ℕ∞) = (N : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun w ↦ (hasFDerivAt_todaGram_stepTime γs₁ γs₂ k l α β hM w).differentiableAt,
      fun htop ↦ absurd htop (by simp), ?_⟩
    rw [show (fderiv ℂ fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
          todaGram M (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β) =
        fun w ↦ (∑ i : Fin n, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).comp
            (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ))).smulRight
            (todaGram ((spectralPow D (γs₁ i)).mul M)
              (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β)) -
          ∑ j : Fin m, ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
            (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ))).smulRight
            (todaGram (M.mul (spectralPow D (γs₂ j)).transpose)
              (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β) from
      funext fun w ↦ (hasFDerivAt_todaGram_stepTime γs₁ γs₂ k l α β hM w).fderiv]
    refine (ContDiff.sum fun i _ ↦ ?_).sub (ContDiff.sum fun j _ ↦ ?_)
    · exact ((ContinuousLinearMap.smulRightL ℂ ((Fin n → ℂ) × (Fin m → ℂ)) ℂ
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) (Fin m → ℂ)))).contDiff.of_le le_top).comp
        (contDiff_todaGram_stepTime_zero γs₁ γs₂ k l α β N
          (spectralPow_mul_expBounded hM (γs₁ i)))
    · have hM_sp : IsExpBoundedMat (M.mul (spectralPow D (γs₂ j)).transpose) := by
        rw [show M.mul (spectralPow D (γs₂ j)).transpose =
            ((spectralPow D (γs₂ j)).mul M.transpose).transpose by
          rw [GradedBlockMat.transpose_mul, GradedBlockMat.transpose_transpose]]
        exact IsExpBoundedMat.transpose
          (spectralPow_mul_expBounded (IsExpBoundedMat.transpose hM) (γs₂ j))
      exact ((ContinuousLinearMap.smulRightL ℂ ((Fin n → ℂ) × (Fin m → ℂ)) ℂ
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) j).comp
          (ContinuousLinearMap.snd ℂ (Fin n → ℂ) (Fin m → ℂ)))).contDiff.of_le le_top).comp
        (contDiff_todaGram_stepTime_zero γs₁ γs₂ k l α β N hM_sp)

/-- Entirety (`C^∞` in `ℂ`) of entries of `todaGram` along finite-tuple time shifts. -/
theorem contDiff_stepGram {D n m : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂)
    (γs₁ : Fin n → Fin D →₀ ℕ) (γs₂ : Fin m → Fin D →₀ ℕ) (k l : ℕ)
    (α : GradeIdx D k) (β : GradeIdx D l) :
    ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
      todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) := by
  have hrew : (fun w : (Fin n → ℂ) × (Fin m → ℂ) ↦
        todaGram G (stepTime t₁ γs₁ w.1) (stepTime t₂ γs₂ w.2) k l α β) =
      fun w ↦ todaGram (todaGram G t₁ t₂) (stepTime 0 γs₁ w.1) (stepTime 0 γs₂ w.2) k l α β :=
    funext fun w ↦ by
      have hs₁ : stepTime t₁ γs₁ w.1 = t₁ + stepTime 0 γs₁ w.1 := by
        simp [stepTime_def]
      have hs₂ : stepTime t₂ γs₂ w.2 = t₂ + stepTime 0 γs₂ w.2 := by
        simp [stepTime_def]
      rw [hs₁, hs₂, todaGram_add hG ht₁ ht₂
        (isEntireTime_stepTime isEntireTime_zero γs₁ w.1)
        (isEntireTime_stepTime isEntireTime_zero γs₂ w.2)]
  rw [hrew, contDiff_infty]
  exact fun N ↦ contDiff_todaGram_stepTime_zero γs₁ γs₂ k l α β N
    (isExpBoundedMat_todaGram hG ht₁ ht₂)

/-- Pointwise complex derivative of `todaGram` along `t_{1,α}`. -/
theorem hasDerivAt_todaGram₁ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    HasDerivAt (fun s : ℂ ↦ todaGram G (Function.update t₁ α (t₁ α + s)) t₂ k l β γ)
      (((spectralPow D α).mul (todaGram G t₁ t₂)) k l β γ) 0 := by
  have hfn : (fun s : ℂ ↦ todaGram G (Function.update t₁ α (t₁ α + s)) t₂ k l β γ) =
      fun s ↦ ((vacuumWave (stepTime 0 (fun _ : Fin 1 ↦ α)
        (Function.update (0 : Fin 1 → ℂ) 0 (0 + s)))).mul (todaGram G t₁ t₂)) k l β γ := by
    ext s
    have hs₁ : Function.update t₁ α (t₁ α + s) =
        t₁ + stepTime 0 (fun _ : Fin 1 ↦ α) (Function.update (0 : Fin 1 → ℂ) 0 (0 + s)) := by
      rw [update_add_eq_add_update_zero]; congr 1; ext ξ; simp [stepTime_def]
    conv_lhs => rw [hs₁, ← add_zero t₂]
    rw [todaGram_add hG ht₁ ht₂
      (isEntireTime_stepTime isEntireTime_zero (fun _ : Fin 1 ↦ α) _) isEntireTime_zero,
      todaGram_def, neg_zero, vacuumWave_zero, GradedBlockMat.transpose_one, GradedBlockMat.mul_one]
  rw [hfn]
  have hc := (hasFDerivAt_vacuumWave_stepTime_mul (fun _ : Fin 1 ↦ α) k l β γ
    (isExpBoundedMat_todaGram hG ht₁ ht₂)
    (Function.update (0 : Fin 1 → ℂ) 0 (0 + 0))).comp_hasDerivAt
    (0 : ℂ) (hasDerivAt_update_single (0 : Fin 1 → ℂ) 0)
  have h0 : stepTime 0 (fun _ : Fin 1 ↦ α) (Function.update (0 : Fin 1 → ℂ) 0 (0 + 0)) = 0 := by
    ext ξ; simp [stepTime_def]
  exact hc.congr_deriv (by
    rw [h0, vacuumWave_zero, GradedBlockMat.one_mul]
    simp [ContinuousLinearMap.smulRight_apply])

/-- Pointwise complex derivative of `todaGram` along `t_{2,α}`. -/
theorem hasDerivAt_todaGram₂ {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (α : Fin D →₀ ℕ)
    (k l : ℕ) (β : GradeIdx D k) (γ : GradeIdx D l) :
    HasDerivAt (fun s : ℂ ↦ todaGram G t₁ (Function.update t₂ α (t₂ α + s)) k l β γ)
      (-(((todaGram G t₁ t₂).mul (spectralPow D α).transpose) k l β γ)) 0 := by
  have hfn : (fun s : ℂ ↦ todaGram G t₁ (Function.update t₂ α (t₂ α + s)) k l β γ) =
      fun s ↦ todaGram G.transpose (Function.update (-t₂) α ((-t₂) α + (-s))) (-t₁) l k γ β := by
    ext s
    have hupd : -Function.update t₂ α (t₂ α + s) = Function.update (-t₂) α ((-t₂) α + (-s)) := by
      ext ξ; by_cases h : ξ = α
      · subst h; simp; ring
      · simp [h]
    simpa [hupd] using congrArg (fun M : GradedBlockMat D ℂ ↦ M l k γ β)
      (todaGram_transpose hG ht₁ (ht₂.update α (t₂ α + s)))
  rw [hfn]
  have h1 : HasDerivAt
      (fun u : ℂ ↦ todaGram G.transpose (Function.update (-t₂) α ((-t₂) α + u)) (-t₁) l k γ β)
      (((spectralPow D α).mul (todaGram G.transpose (-t₂) (-t₁))) l k γ β) (-0) := by
    rw [neg_zero]; exact hasDerivAt_todaGram₁ hG.transpose ht₂.neg ht₁.neg α l k γ β
  have hc := h1.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have htr2 := congrArg (fun M : GradedBlockMat D ℂ ↦ M l k γ β)
    (GradedBlockMat.transpose_mul (todaGram G t₁ t₂) (spectralPow D α).transpose)
  rw [todaGram_transpose hG ht₁ ht₂, GradedBlockMat.transpose_transpose,
    GradedBlockMat.transpose_apply, Matrix.transpose_apply] at htr2
  exact hc.congr_deriv (by rw [← htr2]; ring)

/-- Partial derivative `∂G(t)/∂t_{1,α} = Λ^α G(t)`. -/
theorem pderivBlockMat₁_todaGram {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (α : Fin D →₀ ℕ) :
    pderivBlockMat₁ α (todaGram G) t₁ t₂ = (spectralPow D α).mul (todaGram G t₁ t₂) :=
  GradedBlockMat.ext_entry fun k l β γ ↦ (hasDerivAt_todaGram₁ hG ht₁ ht₂ α k l β γ).deriv

/-- Partial derivative `∂G(t)/∂t_{2,α} = -G(t) (Λ^α)ᵀ`. -/
theorem pderivBlockMat₂_todaGram {D : ℕ} {G : GradedBlockMat D ℂ} (hG : IsExpBoundedMat G)
    {t₁ t₂ : TimeSeq D} (ht₁ : IsEntireTime t₁) (ht₂ : IsEntireTime t₂) (α : Fin D →₀ ℕ) :
    pderivBlockMat₂ α (todaGram G) t₁ t₂ =
      -((todaGram G t₁ t₂).mul (spectralPow D α).transpose) :=
  GradedBlockMat.ext_entry fun k l β γ ↦ (hasDerivAt_todaGram₂ hG ht₁ ht₂ α k l β γ).deriv

end Papers.arxiv_1511_09129
