module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Tao, Liqun Zhang, "On The Continuous
   Periodic Weak Solutions Of Boussinesq Equations", arXiv:1511.03448v2 (2015-11-11),
   https://arxiv.org/abs/1511.03448v2. Original paper copyright (c) 2015 Tao Tao, Liqun Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicAntiDivergence
public import PaperLib.Analysis.PDE.PeriodicStationaryPhase
public import Papers.arxiv_1511_03448.SubstepPerturbations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Single-Direction Convex Integration Substep: Operators, Construction, and PDE Preservation

This module formalizes the anti-divergence operator properties, the stationary phase estimates,
the generalized (intermediate non-trace-free) Boussinesq-Reynolds system, the full
single-direction convex integration substep `(vNext, pNext, thetaNext, RNext, fNext)` together
with `deltaStress` and `deltaFlux`, space-time smoothness, symmetry and trace-free properties,
exact preservation of the generalized Boussinesq-Reynolds system, and the oscillatory divergence
and transport identities with complete cancellation of high-frequency `λ`-factors.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

section FrobBridge
open scoped PeriodicPDE Matrix Matrix.Norms.Frobenius ContDiff

private theorem isPeriodicSmooth_antiDivMat_entry_frob {v : PeriodicPDE.Torus3 → Vec3}
    (hv : PeriodicPDE.IsPeriodicSmooth v) (i j : Fin 3) :
    PeriodicPDE.IsPeriodicSmooth (fun x ↦ PeriodicPDE.antiDivMat v x i j) := by
  let hclm : Mat3 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j
  exact (PeriodicPDE.isPeriodicSmooth_antiDivMat hv).comp_smooth hclm.contDiff

private theorem contDiffOn_antiDivMat_param_entry {F : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hF : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 q.1) q.2)
      (Set.univ ×ˢ Set.Icc 0 1)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦
      PeriodicPDE.antiDivMat (fun y ↦ F y q.2) (PeriodicPDE.toTorus 3 q.1) i j)
      (Set.univ ×ˢ Set.Icc 0 1) := by
  let hclm : Mat3 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j
  exact hclm.contDiff.comp_contDiffOn (PeriodicPDE.contDiffOn_antiDivMat_param zero_lt_one hF)

end FrobBridge

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Topology

/-! ### Part 1: Anti-Divergence Operators and Stationary Phase Estimates -/

private theorem isPeriodicSmooth_mat3_entry {M : PeriodicPDE.Torus3 → Mat3}
    (hM : PeriodicPDE.IsPeriodicSmooth M) (i j : Fin 3) :
    PeriodicPDE.IsPeriodicSmooth (fun x ↦ M x i j) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff] at hM ⊢
  have h : PeriodicPDE.lift (fun x ↦ M x i j) = fun y ↦ PeriodicPDE.lift M y i j := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [h]
  exact contDiff_pi.mp (contDiff_pi.mp hM i) j

private theorem isPeriodicSmooth_vec3_coord {u : PeriodicPDE.Torus3 → Vec3}
    (hu : PeriodicPDE.IsPeriodicSmooth u) (i : Fin 3) :
    PeriodicPDE.IsPeriodicSmooth (fun x ↦ u x i) :=
  hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff

private theorem isPeriodicSmooth_pMatDiv_elem {A : PeriodicPDE.Torus3 → Mat3}
    (hA : PeriodicPDE.IsPeriodicSmooth A) :
    PeriodicPDE.IsPeriodicSmooth (PeriodicPDE.pMatDiv A) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff]
  have hlift : PeriodicPDE.lift (PeriodicPDE.pMatDiv A) = fun y ↦
      WithLp.toLp 2 fun i : Fin 3 ↦
        ∑ j : Fin 3, PeriodicPDE.lift (PeriodicPDE.pDeriv j (fun z ↦ A z i j)) y := by
    ext y i; simp [PeriodicPDE.lift_apply, PeriodicPDE.pMatDiv_apply]
  rw [hlift]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  exact ContDiff.sum fun j _ ↦
    (PeriodicPDE.isPeriodicSmooth_iff _).mp ((isPeriodicSmooth_mat3_entry hA i j).pDeriv j)

private theorem isPeriodicSmooth_antiDivMat_elem {v : PeriodicPDE.Torus3 → Vec3}
    (hv : PeriodicPDE.IsPeriodicSmooth v) :
    PeriodicPDE.IsPeriodicSmooth (PeriodicPDE.antiDivMat v) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff, PeriodicPDE.lift_def]
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have h := (PeriodicPDE.isPeriodicSmooth_iff _).mp (isPeriodicSmooth_antiDivMat_entry_frob hv i j)
  rwa [PeriodicPDE.lift_def] at h

private theorem isSpaceTimeSmooth_antiDivMat {F : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.antiDivMat (fun y ↦ F y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  exact contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
    contDiffOn_antiDivMat_param_entry ((isSpaceTimeSmooth_iff _).mp hF) i j

private theorem isSpaceTimeSmooth_antiDivGrad {F : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.antiDivGrad (fun y ↦ F y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  exact PeriodicPDE.contDiffOn_antiDivGrad_param zero_lt_one ((isSpaceTimeSmooth_iff _).mp hF)

private theorem holderNorm_mat3_elem_le_sum_entries {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {M : PeriodicPDE.Torus3 → Mat3} (hM : PeriodicPDE.IsPeriodicSmooth M) :
    PeriodicPDE.holderNorm 0 α M ≤
      ∑ i : Fin 3, ∑ j : Fin 3, PeriodicPDE.holderNorm 0 α (fun x ↦ M x i j) := by
  let singleCLM (i j : Fin 3) : ℝ →L[ℝ] Mat3 := LinearMap.mkContinuous
    { toFun := fun r ↦ Matrix.of fun a b ↦ if a = i ∧ b = j then r else 0,
      map_add' := fun r s ↦ by
        ext a b; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp,
      map_smul' := fun c r ↦ by
        ext a b; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp } 1 fun r ↦ by
    rw [one_mul, Matrix.norm_le_iff (norm_nonneg r)]
    intro a b; simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; split_ifs <;> simp
  have hsingle_op : ∀ i j : Fin 3,
      @Norm.norm (ℝ →L[ℝ] Mat3) ContinuousLinearMap.hasOpNorm (singleCLM i j) ≤ 1 := fun i j ↦
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hdecomp : M = ∑ i : Fin 3, fun x ↦ ∑ j : Fin 3, singleCLM i j (M x i j) := by
    ext x a b
    simp only [Finset.sum_apply, Matrix.sum_apply, singleCLM]
    change M x a b = ∑ i : Fin 3, ∑ j : Fin 3, if a = i ∧ b = j then M x i j else 0
    rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hia])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [Ne.symm hjb])
      (fun h ↦ absurd (Finset.mem_univ b) h)]
    simp
  have hcd_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (PeriodicPDE.lift fun x ↦ singleCLM i j (M x i j)) :=
    fun i j ↦ ((isPeriodicSmooth_mat3_entry hM i j).comp_smooth (singleCLM i j).contDiff).contDiff 1
  conv_lhs => rw [hdecomp]
  refine (PeriodicPDE.holderNorm_sum_le Finset.univ 0 hα0 hα1 _ fun i _ ↦ ?_).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  · have hsum_eq : PeriodicPDE.lift (fun x ↦ ∑ j : Fin 3, singleCLM i j (M x i j)) =
        fun y ↦ ∑ j : Fin 3, PeriodicPDE.lift (fun x ↦ singleCLM i j (M x i j)) y := by
      ext y; simp [PeriodicPDE.lift_apply]
    rw [hsum_eq]
    exact ContDiff.sum fun j _ ↦ hcd_ij i j
  · refine (PeriodicPDE.holderNorm_sum_le Finset.univ 0 hα0 hα1
        (fun j x ↦ singleCLM i j (M x i j)) fun j _ ↦ hcd_ij i j).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)
    have hcomp := PeriodicPDE.holderNorm_clm_comp_le (singleCLM i j) 0 hα0 hα1
      ((isPeriodicSmooth_mat3_entry hM i j).contDiff 1)
    exact hcomp.trans ((mul_le_mul_of_nonneg_right (hsingle_op i j)
      (PeriodicPDE.holderNorm_nonneg 0 α _)).trans_eq (one_mul _))

/-- Compiled Lemma 3.1 (`\mathcal{R} = \mathrm{div}^{-1}`, `main.tex:874`; Lean name retains
historical `lemma_3_2` index): the matrix anti-divergence operator `PeriodicPDE.antiDivMat` maps
smooth periodic vector fields on `T³` linearly to smooth symmetric trace-free matrix fields whose
divergence removes the torus average. -/
theorem lemma_3_2_antiDivMat :
    (∀ v : PeriodicPDE.Torus3 → Vec3, PeriodicPDE.IsPeriodicSmooth v →
      PeriodicPDE.IsPeriodicSmooth (PeriodicPDE.antiDivMat v) ∧
      (∀ x, (PeriodicPDE.antiDivMat v x).IsSymm) ∧
      (∀ x, (PeriodicPDE.antiDivMat v x).trace = 0) ∧
      PeriodicPDE.pMatDiv (PeriodicPDE.antiDivMat v) = fun x ↦ v x - PeriodicPDE.torusAvg v) ∧
    (∀ v w : PeriodicPDE.Torus3 → Vec3,
      PeriodicPDE.IsPeriodicSmooth v → PeriodicPDE.IsPeriodicSmooth w →
      PeriodicPDE.antiDivMat (v + w) = PeriodicPDE.antiDivMat v + PeriodicPDE.antiDivMat w) ∧
    (∀ (c : ℝ) (v : PeriodicPDE.Torus3 → Vec3), PeriodicPDE.IsPeriodicSmooth v →
      PeriodicPDE.antiDivMat (c • v) = c • PeriodicPDE.antiDivMat v) :=
  ⟨fun _ hv ↦ ⟨isPeriodicSmooth_antiDivMat_elem hv,
      PeriodicPDE.antiDivMat_symm hv, PeriodicPDE.antiDivMat_trace hv,
      PeriodicPDE.pMatDiv_antiDivMat hv⟩,
    fun _ _ hv hw ↦ PeriodicPDE.antiDivMat_add hv hw,
    fun c _ hv ↦ PeriodicPDE.antiDivMat_smul c hv⟩

/-- Compiled Lemma 3.3 (`\mathcal{G} = \mathrm{div}^{-1}`, `main.tex:898`; Lean name retains
historical `lemma_3_4` index): the scalar anti-divergence operator `PeriodicPDE.antiDivGrad` maps
smooth periodic scalar fields on `T³` linearly to smooth zero-mean vector fields whose divergence
removes the torus average. -/
theorem lemma_3_4_antiDivGrad :
    (∀ b : PeriodicPDE.Torus3 → ℝ, PeriodicPDE.IsPeriodicSmooth b →
      PeriodicPDE.IsPeriodicSmooth (PeriodicPDE.antiDivGrad b) ∧
      (PeriodicPDE.pDiv (PeriodicPDE.antiDivGrad b) = fun x ↦ b x - PeriodicPDE.torusAvg b) ∧
      PeriodicPDE.torusAvg (PeriodicPDE.antiDivGrad b) = 0) ∧
    (∀ a b : PeriodicPDE.Torus3 → ℝ,
      PeriodicPDE.IsPeriodicSmooth a → PeriodicPDE.IsPeriodicSmooth b →
      PeriodicPDE.antiDivGrad (a + b) = PeriodicPDE.antiDivGrad a + PeriodicPDE.antiDivGrad b) ∧
    (∀ (c : ℝ) (b : PeriodicPDE.Torus3 → ℝ), PeriodicPDE.IsPeriodicSmooth b →
      PeriodicPDE.antiDivGrad (c • b) = c • PeriodicPDE.antiDivGrad b) :=
  ⟨fun _ hb ↦ ⟨PeriodicPDE.isPeriodicSmooth_antiDivGrad hb,
      PeriodicPDE.pDiv_antiDivGrad hb, PeriodicPDE.torusAvg_antiDivGrad hb⟩,
    fun _ _ ha hb ↦ PeriodicPDE.antiDivGrad_add ha hb,
    fun c _ hb ↦ PeriodicPDE.antiDivGrad_smul c hb⟩

/-- Stationary phase integral estimate on `T³` with the exact torus volume factor `(2π)^3`. -/
theorem prop_A1_i {k : Fin 3 → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {c : PeriodicPDE.Torus3 → ℂ} (hc : PeriodicPDE.IsPeriodicSmooth c) (m : ℕ) :
    ‖∫ x : PeriodicPDE.Torus3, c x * PeriodicPDE.oscExp (fun i ↦ (lam : ℤ) * k i) x‖ ≤
      (2 * Real.pi) ^ 3 * PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ m :=
  PeriodicPDE.norm_integral_mul_oscExp_le_div_pow hk hlam hc m

/-- Complex stationary phase Hölder estimate for `PeriodicPDE.antiDivGradC` on `T³`. -/
theorem prop_A1_ii_complex (m : ℕ) (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ i : Fin 3,
        PeriodicPDE.holderNorm 0 α
            (fun x ↦ PeriodicPDE.antiDivGradC
              (fun y ↦ c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k j) y) x i) ≤
          C * (PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α c / (lam : ℝ) ^ m) :=
  PeriodicPDE.exists_stationary_phase_antiDivGradC 2 m hm hα0 hα1

/-- Real stationary phase Hölder estimate for `PeriodicPDE.antiDivGrad` on `T³`. -/
theorem prop_A1_ii (m : ℕ) (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c →
        PeriodicPDE.holderNorm 0 α
            (PeriodicPDE.antiDivGrad
              (fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k j) y).re)) ≤
          C * (PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α c / (lam : ℝ) ^ m) :=
  PeriodicPDE.exists_stationary_phase_antiDivGrad_re 2 m hm hα0 hα1

/-- Complex stationary phase Hölder estimate for `PeriodicPDE.antiDivMatC` on `T³`. -/
theorem prop_A1_iii_mat_complex (m : ℕ) (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j)) → ∀ i₁ i₂ : Fin 3,
        PeriodicPDE.holderNorm 0 α
            (fun x ↦ PeriodicPDE.antiDivMatC
              (fun y j ↦ c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y) x i₁ i₂) ≤
          C * ∑ j : Fin 3, (PeriodicPDE.supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m) :=
  PeriodicPDE.exists_stationary_phase_antiDivMatC m hm hα0 hα1

/-- Real stationary phase Hölder estimate for `PeriodicPDE.antiDivMat` on `T³`. -/
theorem prop_A1_iii_mat (m : ℕ) (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j)) →
        PeriodicPDE.holderNorm 0 α
            (PeriodicPDE.antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
              (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C * ∑ j : Fin 3, (PeriodicPDE.supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m) := by
  obtain ⟨C, hC, hbd⟩ := PeriodicPDE.exists_stationary_phase_antiDivMat_entry_re m hm hα0 hα1
  refine ⟨9 * C, by positivity, fun k hk lam hlam c hc ↦ ?_⟩
  have hv : PeriodicPDE.IsPeriodicSmooth (fun y ↦ WithLp.toLp 2 fun j ↦
      (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re) := by
    rw [PeriodicPDE.isPeriodicSmooth_iff, PeriodicPDE.lift_def]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
    have hj := ((PeriodicPDE.isPeriodicSmooth_iff _).mp (hc j)).mul
      ((PeriodicPDE.isPeriodicSmooth_iff _).mp
        (PeriodicPDE.isPeriodicSmooth_oscExp (fun r ↦ (lam : ℤ) * k r)))
    rw [PeriodicPDE.lift_def, PeriodicPDE.lift_def] at hj
    exact Complex.reCLM.contDiff.comp hj
  have hM := isPeriodicSmooth_antiDivMat_elem hv
  refine (holderNorm_mat3_elem_le_sum_entries hα0.le hα1.le hM).trans ?_
  refine (Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
    hbd k hk lam hlam c hc i₁ i₂).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Combined stationary phase Hölder estimates on `T³` for both real and complex scalar and matrix
anti-divergence operators. -/
theorem prop_A1_ii_iii (m : ℕ) (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c →
        PeriodicPDE.holderNorm 0 α
            (PeriodicPDE.antiDivGrad
              (fun y ↦ (c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k j) y).re)) ≤
          C * (PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α c / (lam : ℝ) ^ m)) ∧
    (∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j)) →
        PeriodicPDE.holderNorm 0 α
            (PeriodicPDE.antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
              (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C * ∑ j : Fin 3, (PeriodicPDE.supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m)) ∧
    (∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → ℂ), PeriodicPDE.IsPeriodicSmooth c → ∀ i : Fin 3,
        PeriodicPDE.holderNorm 0 α
            (fun x ↦ PeriodicPDE.antiDivGradC
              (fun y ↦ c y * PeriodicPDE.oscExp (fun j ↦ (lam : ℤ) * k j) y) x i) ≤
          C * (PeriodicPDE.supNorm c / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m c / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α c / (lam : ℝ) ^ m)) ∧
    (∃ C > 0, ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j)) → ∀ i₁ i₂ : Fin 3,
        PeriodicPDE.holderNorm 0 α
            (fun x ↦ PeriodicPDE.antiDivMatC
              (fun y j ↦ c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y) x i₁ i₂) ≤
          C * ∑ j : Fin 3, (PeriodicPDE.supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm m (fun x ↦ c x j) / (lam : ℝ) ^ ((m : ℝ) - α) +
            PeriodicPDE.holderSeminorm m α (fun x ↦ c x j) / (lam : ℝ) ^ m)) :=
  ⟨prop_A1_ii m hm hα0 hα1, prop_A1_iii_mat m hm hα0 hα1,
    prop_A1_ii_complex m hm hα0 hα1, prop_A1_iii_mat_complex m hm hα0 hα1⟩

/-! ### Part 2: Generalized (Intermediate Non-Trace-Free) Boussinesq-Reynolds System -/

/-- Smooth solution `(v, p, θ, R, f)` of the generalized three-dimensional periodic
Boussinesq-Reynolds system with symmetric (not necessarily trace-free) Reynolds stress `R`. -/
def IsGenBoussinesqReynolds (h : PeriodicPDE.Torus3 → ℝ → ℝ)
    (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3) : Prop :=
  IsSpaceTimeSmooth v ∧ IsSpaceTimeSmooth p ∧ IsSpaceTimeSmooth θ ∧
    IsSpaceTimeSmooth R ∧ IsSpaceTimeSmooth f ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (R x t).IsSymm) ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    timeDeriv v x t + PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y t) (v y t)) x +
      PeriodicPDE.pGrad (fun y ↦ p y t) x =
    θ x t • e3 + PeriodicPDE.pMatDiv (fun y ↦ R y t) x) ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.pDiv (fun y ↦ v y t) x = 0) ∧
  (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    timeDeriv θ x t + PeriodicPDE.pDiv (fun y ↦ θ y t • v y t) x =
      h x t + PeriodicPDE.pDiv (fun y ↦ f y t) x)

theorem isGenBoussinesqReynolds_iff (h : PeriodicPDE.Torus3 → ℝ → ℝ)
    (v : PeriodicPDE.Torus3 → ℝ → Vec3) (p θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (R : PeriodicPDE.Torus3 → ℝ → Mat3) (f : PeriodicPDE.Torus3 → ℝ → Vec3) :
    IsGenBoussinesqReynolds h v p θ R f ↔
      IsSpaceTimeSmooth v ∧ IsSpaceTimeSmooth p ∧ IsSpaceTimeSmooth θ ∧
        IsSpaceTimeSmooth R ∧ IsSpaceTimeSmooth f ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (R x t).IsSymm) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDeriv v x t + PeriodicPDE.pMatDiv (fun y ↦ outerProd (v y t) (v y t)) x +
          PeriodicPDE.pGrad (fun y ↦ p y t) x =
        θ x t • e3 + PeriodicPDE.pMatDiv (fun y ↦ R y t) x) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, PeriodicPDE.pDiv (fun y ↦ v y t) x = 0) ∧
      (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDeriv θ x t + PeriodicPDE.pDiv (fun y ↦ θ y t • v y t) x =
          h x t + PeriodicPDE.pDiv (fun y ↦ f y t) x) := Iff.rfl

section GenReynoldsAccessors
variable {h : PeriodicPDE.Torus3 → ℝ → ℝ} {v : PeriodicPDE.Torus3 → ℝ → Vec3}
  {p θ : PeriodicPDE.Torus3 → ℝ → ℝ} {R : PeriodicPDE.Torus3 → ℝ → Mat3}
  {f : PeriodicPDE.Torus3 → ℝ → Vec3}

theorem IsGenBoussinesqReynolds.smooth_v (hBR : IsGenBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth v := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).1
theorem IsGenBoussinesqReynolds.smooth_p (hBR : IsGenBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth p := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.1
theorem IsGenBoussinesqReynolds.smooth_θ (hBR : IsGenBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth θ := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.1
theorem IsGenBoussinesqReynolds.smooth_R (hBR : IsGenBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth R := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.2.1
theorem IsGenBoussinesqReynolds.smooth_f (hBR : IsGenBoussinesqReynolds h v p θ R f) :
    IsSpaceTimeSmooth f := ((isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR).2.2.2.2.1
end GenReynoldsAccessors

private theorem isPeriodicSmooth_add_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PeriodicPDE.Torus3 → E} (hf : PeriodicPDE.IsPeriodicSmooth f)
    (hg : PeriodicPDE.IsPeriodicSmooth g) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ f y + g y) := hf.add hg

private theorem isPeriodicSmooth_sub_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : PeriodicPDE.Torus3 → E} (hf : PeriodicPDE.IsPeriodicSmooth f)
    (hg : PeriodicPDE.IsPeriodicSmooth g) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ f y - g y) := hf.sub hg

private theorem pMatDiv_const (M : Mat3) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun _ : PeriodicPDE.Torus3 ↦ M) x = 0 := by
  ext i
  simp only [PeriodicPDE.pMatDiv_apply, PiLp.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ congrFun (PeriodicPDE.pDeriv_const j (M i j)) x

private theorem pMatDiv_add {A B : PeriodicPDE.Torus3 → Mat3}
    (hA : PeriodicPDE.IsPeriodicSmooth A) (hB : PeriodicPDE.IsPeriodicSmooth B)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun y ↦ A y + B y) x =
      PeriodicPDE.pMatDiv A x + PeriodicPDE.pMatDiv B x := by
  ext i
  simp only [PeriodicPDE.pMatDiv_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ (A y + B y) i j) = (fun y ↦ A y i j) + (fun y ↦ B y i j) := rfl
  rw [hfun, PeriodicPDE.pDeriv_add j (isPeriodicSmooth_mat3_entry hA i j).differentiable
    (isPeriodicSmooth_mat3_entry hB i j).differentiable]; rfl

private theorem pMatDiv_sub {A B : PeriodicPDE.Torus3 → Mat3}
    (hA : PeriodicPDE.IsPeriodicSmooth A) (hB : PeriodicPDE.IsPeriodicSmooth B)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun y ↦ A y - B y) x =
      PeriodicPDE.pMatDiv A x - PeriodicPDE.pMatDiv B x := by
  ext i
  simp only [PeriodicPDE.pMatDiv_apply, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun y ↦ (A y - B y) i j) = (fun y ↦ A y i j) - (fun y ↦ B y i j) := rfl
  rw [hfun, PeriodicPDE.pDeriv_sub j (isPeriodicSmooth_mat3_entry hA i j).differentiable
    (isPeriodicSmooth_mat3_entry hB i j).differentiable]; rfl

/-- Subtracting a spatially constant multiple `ρ(t) • Id` from a trace-free Reynolds stress yields
a solution of the generalized Boussinesq-Reynolds system. -/
theorem IsBoussinesqReynolds.toGen_sub_rho {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v : PeriodicPDE.Torus3 → ℝ → Vec3} {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R₀ : PeriodicPDE.Torus3 → ℝ → Mat3} {f₀ : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsBoussinesqReynolds h v p θ R₀ f₀)
    {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (Set.Icc 0 1)) :
    IsGenBoussinesqReynolds h v p θ (fun x t ↦ R₀ x t - ρ t • (1 : Mat3)) f₀ := by
  rcases (isBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with
    ⟨hv, hp, hθ, hR, hf, hsymm, hmom, hdiv, htemp⟩
  have hρ_st : IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦ ρ t) := by
    rw [isSpaceTimeSmooth_iff]
    exact hρ.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2
  refine ⟨hv, hp, hθ, hR.sub (hρ_st.smul (IsSpaceTimeSmooth.const (1 : Mat3))), hf,
    fun x t ht ↦ ?_, fun x t ht ↦ ?_, hdiv, htemp⟩
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      (hsymm x t ht).1.eq]
  · rw [pMatDiv_sub (hR.isPeriodicSmooth ht) (PeriodicPDE.IsPeriodicSmooth.const _),
      pMatDiv_const, sub_zero]
    exact hmom x t ht

/-- A generalized Boussinesq-Reynolds solution whose stress is trace-free solves the full
Boussinesq-Reynolds system. -/
theorem IsGenBoussinesqReynolds.toBoussinesqReynolds {h : PeriodicPDE.Torus3 → ℝ → ℝ}
    {v : PeriodicPDE.Torus3 → ℝ → Vec3} {p θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    {R : PeriodicPDE.Torus3 → ℝ → Mat3} {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsGenBoussinesqReynolds h v p θ R f)
    (htr : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, (R x t).trace = 0) :
    IsBoussinesqReynolds h v p θ R f := by
  rcases (isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with
    ⟨hv, hp, hθ, hR, hf, hsymm, hmom, hdiv, htemp⟩
  exact (isBoussinesqReynolds_iff _ _ _ _ _ _).mpr
    ⟨hv, hp, hθ, hR, hf, fun x t ht ↦ ⟨hsymm x t ht, htr x t ht⟩, hmom, hdiv, htemp⟩

/-! ### Part 3: Full Single-Direction Substep Definitions -/

/-- Cross and quadratic corrector stress matrix `w_o ⊗ w_c + w_c ⊗ w_o + w_c ⊗ w_c`. -/
def crossErrMat (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Mat3 :=
  outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
    outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t) +
    outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t)

theorem crossErrMat_def (cfg : SubstepConfig) (μ lam : ℕ) :
    crossErrMat cfg μ lam = fun x t ↦
      outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
        outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t) +
        outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t) := by rfl

@[simp] theorem crossErrMat_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    crossErrMat cfg μ lam x t =
      outerProd (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
        outerProd (wCorr cfg μ lam x t) (wMain cfg μ lam x t) +
        outerProd (wCorr cfg μ lam x t) (wCorr cfg μ lam x t) := by rfl

/-- Scalar trace `2 ⟨w_o, w_c⟩ + ‖w_c‖²` of `crossErrMat`. -/
def crossErrTrace (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t) + ‖wCorr cfg μ lam x t‖ ^ 2

theorem crossErrTrace_def (cfg : SubstepConfig) (μ lam : ℕ) :
    crossErrTrace cfg μ lam = fun x t ↦
      2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
        ‖wCorr cfg μ lam x t‖ ^ 2 := by rfl

@[simp] theorem crossErrTrace_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    crossErrTrace cfg μ lam x t =
      2 * inner ℝ (wMain cfg μ lam x t) (wCorr cfg μ lam x t) +
        ‖wCorr cfg μ lam x t‖ ^ 2 := by rfl

theorem trace_crossErrMat (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    (crossErrMat cfg μ lam x t).trace = crossErrTrace cfg μ lam x t := by
  have htr : ∀ u v : Vec3, (outerProd u v).trace = inner ℝ u v := fun u v ↦ by
    rw [Matrix.trace, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, outerProd_apply, RCLike.inner_apply, mul_comm]
  rw [crossErrMat_apply, crossErrTrace_apply, Matrix.trace_add, Matrix.trace_add,
    htr, htr, htr, real_inner_comm (wCorr cfg μ lam x t), real_inner_self_eq_norm_sq]
  ring

theorem crossErrMat_isSymm (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : (crossErrMat cfg μ lam x t).IsSymm := by
  ext i j
  simp only [crossErrMat_apply, Matrix.transpose_apply, Matrix.add_apply, outerProd_apply]
  ring

/-- Velocity transport forcing vector
`∂_t w + div(∑_l (w_l ⊗ (l / μ) + (l / μ) ⊗ w_l))`. -/
def transportVec (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  timeDeriv (wTotal cfg μ lam) x t +
    PeriodicPDE.pMatDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
      (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
        outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) x

theorem transportVec_def (cfg : SubstepConfig) (μ lam : ℕ) :
    transportVec cfg μ lam = fun x t ↦
      timeDeriv (wTotal cfg μ lam) x t +
        PeriodicPDE.pMatDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
          (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
            outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) x := by rfl

@[simp] theorem transportVec_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    transportVec cfg μ lam x t =
      timeDeriv (wTotal cfg μ lam) x t +
        PeriodicPDE.pMatDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
          (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
            outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) x := by rfl

/-- Temperature transport forcing scalar `∂_t χ + ∑_l ⟨l / μ, ∇ χ_l⟩`. -/
def transportScalar (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  timeDeriv (chiTotal cfg μ lam) x t +
    ∑ l ∈ activeBox cfg μ,
      inner ℝ ((μ : ℝ)⁻¹ • intVecToReal l)
        (PeriodicPDE.pGrad (fun y ↦ chiMode cfg μ lam l y t) x)

theorem transportScalar_def (cfg : SubstepConfig) (μ lam : ℕ) :
    transportScalar cfg μ lam = fun x t ↦
      timeDeriv (chiTotal cfg μ lam) x t +
        ∑ l ∈ activeBox cfg μ,
          inner ℝ ((μ : ℝ)⁻¹ • intVecToReal l)
            (PeriodicPDE.pGrad (fun y ↦ chiMode cfg μ lam l y t) x) := by rfl

@[simp] theorem transportScalar_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    transportScalar cfg μ lam x t =
      timeDeriv (chiTotal cfg μ lam) x t +
        ∑ l ∈ activeBox cfg μ,
          inner ℝ ((μ : ℝ)⁻¹ • intVecToReal l)
            (PeriodicPDE.pGrad (fun y ↦ chiMode cfg μ lam l y t) x) := by rfl

/-- Symmetric trace-free stress increment `δ R` produced by one single-direction substep. -/
def deltaStress (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Mat3 :=
  PeriodicPDE.antiDivMat (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x +
    (errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)) +
    PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x +
    (crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)) -
    PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
      PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x

theorem deltaStress_def (cfg : SubstepConfig) (μ lam : ℕ) :
    deltaStress cfg μ lam = fun x t ↦
      PeriodicPDE.antiDivMat (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x +
        (errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)) +
        PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x +
        (crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)) -
        PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x := by rfl

@[simp] theorem deltaStress_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    deltaStress cfg μ lam x t =
      PeriodicPDE.antiDivMat (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x +
        (errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)) +
        PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x +
        (crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)) -
        PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x := by rfl

/-- Temperature flux increment `δ f` produced by one single-direction substep. -/
def deltaFlux (cfg : SubstepConfig) (θ : PeriodicPDE.Torus3 → ℝ → ℝ) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  PeriodicPDE.antiDivGrad (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) x +
    PeriodicPDE.antiDivGrad (fun y ↦ inner ℝ (wTotal cfg μ lam y t)
      (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x +
    PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t) x +
    (∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t •
      (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)) +
    chiTotal cfg μ lam x t • wCorr cfg μ lam x t

theorem deltaFlux_def (cfg : SubstepConfig) (θ : PeriodicPDE.Torus3 → ℝ → ℝ) (μ lam : ℕ) :
    deltaFlux cfg θ μ lam = fun x t ↦
      PeriodicPDE.antiDivGrad (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) x +
        PeriodicPDE.antiDivGrad (fun y ↦ inner ℝ (wTotal cfg μ lam y t)
          (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x +
        PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t) x +
        (∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t •
          (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)) +
        chiTotal cfg μ lam x t • wCorr cfg μ lam x t := by rfl

@[simp] theorem deltaFlux_apply (cfg : SubstepConfig) (θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) :
    deltaFlux cfg θ μ lam x t =
      PeriodicPDE.antiDivGrad (fun y ↦ PeriodicPDE.pDiv (fun z ↦ oscFlux cfg μ lam z t) y) x +
        PeriodicPDE.antiDivGrad (fun y ↦ inner ℝ (wTotal cfg μ lam y t)
          (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) x +
        PeriodicPDE.antiDivGrad (fun y ↦ transportScalar cfg μ lam y t) x +
        (∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t •
          (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)) +
        chiTotal cfg μ lam x t • wCorr cfg μ lam x t := by rfl

/-- Updated velocity field `v_next = v + w`. -/
def vNext (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  cfg.v x t + wTotal cfg μ lam x t

theorem vNext_def (cfg : SubstepConfig) (μ lam : ℕ) :
    vNext cfg μ lam = fun x t ↦ cfg.v x t + wTotal cfg μ lam x t := by rfl

@[simp] theorem vNext_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    vNext cfg μ lam x t = cfg.v x t + wTotal cfg μ lam x t := by rfl

/-- Updated pressure field `p_next = p - crossErrTrace / 3 - tr(errMat) / 3`. -/
def pNext (p : PeriodicPDE.Torus3 → ℝ → ℝ) (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  p x t - crossErrTrace cfg μ lam x t / 3 - (errMat cfg μ lam x t).trace / 3

theorem pNext_def (p : PeriodicPDE.Torus3 → ℝ → ℝ) (cfg : SubstepConfig) (μ lam : ℕ) :
    pNext p cfg μ lam = fun x t ↦
      p x t - crossErrTrace cfg μ lam x t / 3 - (errMat cfg μ lam x t).trace / 3 := by rfl

@[simp] theorem pNext_apply (p : PeriodicPDE.Torus3 → ℝ → ℝ) (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    pNext p cfg μ lam x t =
      p x t - crossErrTrace cfg μ lam x t / 3 - (errMat cfg μ lam x t).trace / 3 := by rfl

/-- Updated temperature field `θ_next = θ + χ - ⨍_{T³} χ`. -/
def thetaNext (θ : PeriodicPDE.Torus3 → ℝ → ℝ) (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  θ x t + chiTotal cfg μ lam x t - PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y t)

theorem thetaNext_def (θ : PeriodicPDE.Torus3 → ℝ → ℝ) (cfg : SubstepConfig) (μ lam : ℕ) :
    thetaNext θ cfg μ lam = fun x t ↦
      θ x t + chiTotal cfg μ lam x t -
        PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y t) := by rfl

@[simp] theorem thetaNext_apply (θ : PeriodicPDE.Torus3 → ℝ → ℝ) (cfg : SubstepConfig)
    (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) :
    thetaNext θ cfg μ lam x t =
      θ x t + chiTotal cfg μ lam x t -
        PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y t) := by rfl

/-- Updated Reynolds stress `R_next = R + a² • projOrtho k + δ R`. -/
def RNext (R : PeriodicPDE.Torus3 → ℝ → Mat3) (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : Mat3 :=
  R x t + (cfg.a x t) ^ 2 • projOrtho cfg.k + deltaStress cfg μ lam x t

theorem RNext_def (R : PeriodicPDE.Torus3 → ℝ → Mat3) (cfg : SubstepConfig) (μ lam : ℕ) :
    RNext R cfg μ lam = fun x t ↦
      R x t + (cfg.a x t) ^ 2 • projOrtho cfg.k + deltaStress cfg μ lam x t := by rfl

@[simp] theorem RNext_apply (R : PeriodicPDE.Torus3 → ℝ → Mat3) (cfg : SubstepConfig)
    (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) :
    RNext R cfg μ lam x t =
      R x t + (cfg.a x t) ^ 2 • projOrtho cfg.k + deltaStress cfg μ lam x t := by rfl

/-- Updated temperature flux `f_next = f + (2 β a) • A + δ f`. -/
def fNext (f : PeriodicPDE.Torus3 → ℝ → Vec3) (θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  f x t + (2 * cfg.β x t * cfg.a x t) • cfg.A + deltaFlux cfg θ μ lam x t

theorem fNext_def (f : PeriodicPDE.Torus3 → ℝ → Vec3) (θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (cfg : SubstepConfig) (μ lam : ℕ) :
    fNext f θ cfg μ lam = fun x t ↦
      f x t + (2 * cfg.β x t * cfg.a x t) • cfg.A + deltaFlux cfg θ μ lam x t := by rfl

@[simp] theorem fNext_apply (f : PeriodicPDE.Torus3 → ℝ → Vec3) (θ : PeriodicPDE.Torus3 → ℝ → ℝ)
    (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) :
    fNext f θ cfg μ lam x t =
      f x t + (2 * cfg.β x t * cfg.a x t) • cfg.A + deltaFlux cfg θ μ lam x t := by rfl

/-! ### Part 4: Parametric Torus Average, Smoothness, Symmetry, and Exact PDE Preservation -/

private theorem contDiffOn_and_derivWithin_integral_torus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ x : PeriodicPDE.Torus3, F x t) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        derivWithin (fun s ↦ ∫ x : PeriodicPDE.Torus3, F x s) (Set.Icc 0 1) t =
          ∫ x : PeriodicPDE.Torus3, timeDeriv F x t := by
  let S : Set (Fin 3 → ℝ) := {y : Fin 3 → ℝ | ∀ i : Fin 3, y i ∈ Set.Icc 0 (2 * Real.pi)}
  have hS_eq : S = Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext y; simp only [S, Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hS_comp : IsCompact S := hS_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_meas : MeasurableSet S := hS_comp.measurableSet
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  let μS : Measure S := Measure.comap Subtype.val volume
  have : IsFiniteMeasure μS := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hS_meas.subtype_image hs) volume MeasurableSet.univ, Set.image_univ,
      Subtype.range_coe]
    exact hS_comp.measure_lt_top⟩
  let ιS : S → Vec3 := fun y ↦ WithLp.toLp 2 y.1
  have hιS : Continuous ιS :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp continuous_subtype_val
  let G : ℝ × Vec3 → E := fun p ↦ F (PeriodicPDE.toTorus 3 p.2) p.1
  have hG : ContDiffOn ℝ ∞ G (Set.Icc 0 1 ×ˢ Set.univ) :=
    ((isSpaceTimeSmooth_iff _).mp hF).comp
      (ContDiff.contDiffOn (contDiff_snd.prodMk contDiff_fst))
      fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩
  have hIcc_eq : ∀ g : PeriodicPDE.Torus3 → E,
      ∫ x : PeriodicPDE.Torus3, g x = ∫ y : S, (1 : ℝ) • g (PeriodicPDE.toTorus 3 (ιS y)) ∂μS :=
    fun g ↦ by
      rw [PeriodicPDE.integral_torus_eq_Icc, ← MeasureTheory.integral_subtype_comap hS_meas]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp [ιS, PeriodicPDE.toTorus_def])
  have hFun : (fun t ↦ ∫ x : PeriodicPDE.Torus3, F x t) =
      fun t ↦ ∫ y : S, (1 : ℝ) • G (t, ιS y) ∂μS := funext fun t ↦ hIcc_eq (fun x ↦ F x t)
  refine ⟨hFun ▸ (convex_Icc (0 : ℝ) 1).contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (μ := μS) (1 : ℝ)) hιS (uniqueDiffOn_Icc zero_lt_one)
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) hG
      fun _ ht _ ↦ ⟨ht, Set.mem_univ _⟩,
    fun t ht ↦ ?_⟩
  have hfd := (convex_Icc (0 : ℝ) 1).hasFDerivWithinAt_integral_smul_of_contDiffOn
    (integrable_const (μ := μS) (1 : ℝ)) hιS
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
    (hG.of_le (by exact_mod_cast le_top)) (fun _ hs _ ↦ ⟨hs, Set.mem_univ _⟩) ht
    (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [hFun, ← fderivWithin_derivWithin (f := fun s ↦ ∫ y : S, (1 : ℝ) • G (s, ιS y) ∂μS),
    hfd.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht), hIcc_eq]
  have hcont : Continuous fun y : S ↦
      (1 : ℝ) • fderivWithin ℝ (fun s ↦ G (s, ιS y)) (Set.Icc 0 1) t := by
    have hEqD : (fun y : S ↦ (1 : ℝ) • fderivWithin ℝ (fun s ↦ G (s, ιS y)) (Set.Icc 0 1) t) =
        fun y : S ↦ (fderivWithin ℝ G (Set.Icc 0 1 ×ˢ Set.univ) (t, ιS y)).comp
          (.inl ℝ ℝ Vec3) := funext fun y ↦ by
      simp only [one_smul]
      exact (((hG.of_le (by exact_mod_cast le_top)).differentiableOn one_ne_zero _
        ⟨ht, Set.mem_univ _⟩).hasFDerivWithinAt.comp t
        (hasFDerivAt_prodMk_left t (ιS y)).hasFDerivWithinAt
        fun _ hs ↦ ⟨hs, Set.mem_univ _⟩).fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [hEqD]
    exact ((ContinuousLinearMap.precomp E (.inl ℝ ℝ Vec3)).continuous.comp_continuousOn
      ((hG.of_le (by exact_mod_cast le_top)).continuousOn_fderivWithin
        ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) le_rfl)).comp_continuous
      (continuous_const.prodMk hιS) fun _ ↦ ⟨ht, Set.mem_univ _⟩
  have happ := (ContinuousLinearMap.apply ℝ E (1 : ℝ)).integral_comp_comm
    (hcont.integrable_of_hasCompactSupport (μ := μS) (HasCompactSupport.of_compactSpace _))
  change (ContinuousLinearMap.apply ℝ E (1 : ℝ)) _ = _
  rw [← happ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp [G, derivWithin, timeDeriv_apply])

/-- Smoothness in time of the torus average of a space-time smooth field on `T³ × [0, 1]`. -/
theorem contDiffOn_torusAvg_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    ContDiffOn ℝ ∞ (fun t ↦ PeriodicPDE.torusAvg (fun y ↦ F y t)) (Set.Icc 0 1) := by
  have hEq : (fun t ↦ PeriodicPDE.torusAvg (fun y ↦ F y t)) =
      fun t ↦ ((2 * Real.pi) ^ 3)⁻¹ • ∫ y : PeriodicPDE.Torus3, F y t :=
    funext fun t ↦ PeriodicPDE.torusAvg_def _
  rw [hEq]
  exact (contDiffOn_and_derivWithin_integral_torus hF).1.const_smul _

/-- The spatially constant field `(x, t) ↦ torusAvg (F · t)` is space-time smooth. -/
theorem isSpaceTimeSmooth_torusAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun (_ : PeriodicPDE.Torus3) (t : ℝ) ↦
      PeriodicPDE.torusAvg (fun y ↦ F y t)) := by
  rw [isSpaceTimeSmooth_iff]
  exact (contDiffOn_torusAvg_param hF).comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2

/-- Time differentiation commutes with the torus average on `T³ × [0, 1]`. -/
theorem torusAvg_timeDeriv_eq_derivWithin_torusAvg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : PeriodicPDE.Torus3 → ℝ → E} (hF : IsSpaceTimeSmooth F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.torusAvg (fun y ↦ timeDeriv F y t) =
      derivWithin (fun s ↦ PeriodicPDE.torusAvg (fun y ↦ F y s)) (Set.Icc 0 1) t := by
  obtain ⟨hcd, hdw⟩ := contDiffOn_and_derivWithin_integral_torus hF
  have hEq : (fun s ↦ PeriodicPDE.torusAvg (fun y ↦ F y s)) =
      fun s ↦ ((2 * Real.pi) ^ 3)⁻¹ • ∫ y : PeriodicPDE.Torus3, F y s :=
    funext fun s ↦ PeriodicPDE.torusAvg_def _
  rw [hEq, derivWithin_fun_const_smul _ (hcd.differentiableOn (by simp) t ht), hdw t ht,
    PeriodicPDE.torusAvg_def]

/-- The time derivative of the total velocity perturbation `wTotal` has zero torus average. -/
theorem torusAvg_timeDeriv_wTotal_eq_zero (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ}
    (hlam : 1 ≤ lam) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.torusAvg (fun y ↦ timeDeriv (wTotal cfg μ lam) y t) = 0 := by
  rw [torusAvg_timeDeriv_eq_derivWithin_torusAvg (isSpaceTimeSmooth_wTotal cfg μ lam) ht]
  have hzero : Set.EqOn (fun s ↦ PeriodicPDE.torusAvg (fun y ↦ wTotal cfg μ lam y s))
      (Function.const ℝ (0 : Vec3)) (Set.Icc 0 1) :=
    fun s hs ↦ torusAvg_wTotal_eq_zero cfg μ hlam hs
  rw [derivWithin_congr hzero (hzero ht), derivWithin_const]; rfl

private theorem isSpaceTimeSmooth_outerProd_local {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ outerProd (u x t) (v x t)) := by
  rw [isSpaceTimeSmooth_iff]
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  simpa [outerProd_apply] using ((isSpaceTimeSmooth_iff _).mp
    (hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff)).mul
    ((isSpaceTimeSmooth_iff _).mp
      (hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff))

private theorem isSpaceTimeSmooth_trace {M : PeriodicPDE.Torus3 → ℝ → Mat3}
    (hM : IsSpaceTimeSmooth M) : IsSpaceTimeSmooth (fun x t ↦ (M x t).trace) := by
  rw [isSpaceTimeSmooth_iff]
  have h : (fun q : Vec3 × ℝ ↦ (M (PeriodicPDE.toTorus 3 q.1) q.2).trace) =
      fun q ↦ ∑ i : Fin 3, M (PeriodicPDE.toTorus 3 q.1) q.2 i i := by
    ext q; simp [Matrix.trace, Matrix.diag]
  rw [h]
  exact ContDiffOn.sum fun i _ ↦
    contDiffOn_pi.mp (contDiffOn_pi.mp ((isSpaceTimeSmooth_iff _).mp hM) i) i

private theorem isSpaceTimeSmooth_inner_vec {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ inner ℝ (u x t) (v x t)) := by
  have heq : (fun x t ↦ inner ℝ (u x t) (v x t)) =
      fun x t ↦ ∑ i : Fin 3, u x t i * v x t i := by
    ext x t
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [heq]
  exact isSpaceTimeSmooth_sum Finset.univ fun i _ ↦
    (hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).mul
      (hv.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff)

theorem isSpaceTimeSmooth_crossErrMat (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (crossErrMat cfg μ lam) := by
  rw [crossErrMat_def]
  have hm := isSpaceTimeSmooth_wMain cfg μ lam
  have hc := isSpaceTimeSmooth_wCorr cfg μ lam
  exact ((isSpaceTimeSmooth_outerProd_local hm hc).add
    (isSpaceTimeSmooth_outerProd_local hc hm)).add (isSpaceTimeSmooth_outerProd_local hc hc)

theorem isSpaceTimeSmooth_crossErrTrace (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (crossErrTrace cfg μ lam) := by
  have heq : crossErrTrace cfg μ lam = fun x t ↦ (crossErrMat cfg μ lam x t).trace := by
    ext x t; exact (trace_crossErrMat cfg μ lam x t).symm
  rw [heq]
  exact isSpaceTimeSmooth_trace (isSpaceTimeSmooth_crossErrMat cfg μ lam)

theorem isSpaceTimeSmooth_transportVec (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (transportVec cfg μ lam) := by
  rw [transportVec_def]
  refine (isSpaceTimeSmooth_wTotal cfg μ lam).timeDeriv.add ?_
  refine (isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ ?_).pMatDiv
  have hw := isSpaceTimeSmooth_wMode cfg μ lam l
  have hc := IsSpaceTimeSmooth.const ((μ : ℝ)⁻¹ • intVecToReal l)
  exact (isSpaceTimeSmooth_outerProd_local hw hc).add (isSpaceTimeSmooth_outerProd_local hc hw)

theorem isSpaceTimeSmooth_transportScalar (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (transportScalar cfg μ lam) := by
  rw [transportScalar_def]
  refine (isSpaceTimeSmooth_chiTotal cfg μ lam).timeDeriv.add ?_
  refine isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ ?_
  exact isSpaceTimeSmooth_inner_vec (IsSpaceTimeSmooth.const ((μ : ℝ)⁻¹ • intVecToReal l))
    (isSpaceTimeSmooth_chiMode cfg μ lam l).pGrad

theorem isSpaceTimeSmooth_deltaStress (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (deltaStress cfg μ lam) := by
  rw [deltaStress_def]
  have h1 := isSpaceTimeSmooth_antiDivMat (isSpaceTimeSmooth_oscMat cfg μ lam).pMatDiv
  have h2 : IsSpaceTimeSmooth (fun x t ↦
      errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)) :=
    (isSpaceTimeSmooth_errMat cfg μ lam).sub
      (((isSpaceTimeSmooth_trace (isSpaceTimeSmooth_errMat cfg μ lam)).mul
        (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)).smul (IsSpaceTimeSmooth.const (1 : Mat3)) |> fun h ↦
          by simpa only [div_eq_mul_inv] using h)
  have h3 := isSpaceTimeSmooth_antiDivMat (isSpaceTimeSmooth_transportVec cfg μ lam)
  have h4 : IsSpaceTimeSmooth (fun x t ↦
      crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)) :=
    (isSpaceTimeSmooth_crossErrMat cfg μ lam).sub
      (((isSpaceTimeSmooth_crossErrTrace cfg μ lam).mul
        (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)).smul (IsSpaceTimeSmooth.const (1 : Mat3)) |> fun h ↦
          by simpa only [div_eq_mul_inv] using h)
  have h5 := isSpaceTimeSmooth_antiDivMat
    (((isSpaceTimeSmooth_chiTotal cfg μ lam).sub
      (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))).smul
        (IsSpaceTimeSmooth.const e3))
  exact (((h1.add h2).add h3).add h4).sub h5

theorem isSpaceTimeSmooth_deltaFlux (cfg : SubstepConfig) {θ : PeriodicPDE.Torus3 → ℝ → ℝ}
    (hθ : IsSpaceTimeSmooth θ) (μ lam : ℕ) :
    IsSpaceTimeSmooth (deltaFlux cfg θ μ lam) := by
  rw [deltaFlux_def]
  have h1 := isSpaceTimeSmooth_antiDivGrad (isSpaceTimeSmooth_oscFlux cfg μ lam).pDiv
  have h2 := isSpaceTimeSmooth_antiDivGrad
    (isSpaceTimeSmooth_inner_vec (isSpaceTimeSmooth_wTotal cfg μ lam) hθ.pGrad)
  have h3 := isSpaceTimeSmooth_antiDivGrad (isSpaceTimeSmooth_transportScalar cfg μ lam)
  have h4 : IsSpaceTimeSmooth (fun x t ↦ ∑ l ∈ activeBox cfg μ,
      chiMode cfg μ lam l x t • (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l)) :=
    isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦
      (isSpaceTimeSmooth_chiMode cfg μ lam l).smul (cfg.hv.sub (IsSpaceTimeSmooth.const _))
  have h5 : IsSpaceTimeSmooth (fun x t ↦ chiTotal cfg μ lam x t • wCorr cfg μ lam x t) :=
    (isSpaceTimeSmooth_chiTotal cfg μ lam).smul (isSpaceTimeSmooth_wCorr cfg μ lam)
  exact (((h1.add h2).add h3).add h4).add h5

theorem isSpaceTimeSmooth_vNext (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (vNext cfg μ lam) :=
  cfg.hv.add (isSpaceTimeSmooth_wTotal cfg μ lam)

theorem isSpaceTimeSmooth_pNext {p : PeriodicPDE.Torus3 → ℝ → ℝ} (hp : IsSpaceTimeSmooth p)
    (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (pNext p cfg μ lam) := by
  rw [pNext_def]
  have h1 : IsSpaceTimeSmooth (fun x t ↦ crossErrTrace cfg μ lam x t / 3) := by
    simpa only [div_eq_mul_inv] using
      (isSpaceTimeSmooth_crossErrTrace cfg μ lam).mul (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)
  have h2 : IsSpaceTimeSmooth (fun x t ↦ (errMat cfg μ lam x t).trace / 3) := by
    simpa only [div_eq_mul_inv] using
      (isSpaceTimeSmooth_trace (isSpaceTimeSmooth_errMat cfg μ lam)).mul
        (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)
  exact (hp.sub h1).sub h2

theorem isSpaceTimeSmooth_thetaNext {θ : PeriodicPDE.Torus3 → ℝ → ℝ} (hθ : IsSpaceTimeSmooth θ)
    (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (thetaNext θ cfg μ lam) :=
  (hθ.add (isSpaceTimeSmooth_chiTotal cfg μ lam)).sub
    (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))

theorem isSpaceTimeSmooth_RNext {R : PeriodicPDE.Torus3 → ℝ → Mat3} (hR : IsSpaceTimeSmooth R)
    (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (RNext R cfg μ lam) := by
  rw [RNext_def]
  have ha2 : IsSpaceTimeSmooth (fun x t ↦ (cfg.a x t) ^ 2 • projOrtho cfg.k) := by
    simpa only [sq] using (cfg.ha.mul cfg.ha).smul (IsSpaceTimeSmooth.const (projOrtho cfg.k))
  exact (hR.add ha2).add (isSpaceTimeSmooth_deltaStress cfg μ lam)

theorem isSpaceTimeSmooth_fNext {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    {θ : PeriodicPDE.Torus3 → ℝ → ℝ} (hf : IsSpaceTimeSmooth f) (hθ : IsSpaceTimeSmooth θ)
    (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (fNext f θ cfg μ lam) := by
  rw [fNext_def]
  have hba : IsSpaceTimeSmooth (fun x t ↦ (2 * cfg.β x t * cfg.a x t) • cfg.A) := by
    simpa only [smul_eq_mul, mul_assoc] using
      ((cfg.hβ.const_smul (2 : ℝ)).mul cfg.ha).smul (IsSpaceTimeSmooth.const cfg.A)
  exact (hf.add hba).add (isSpaceTimeSmooth_deltaFlux cfg hθ μ lam)

theorem deltaStress_isSymm (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (deltaStress cfg μ lam x t).IsSymm := by
  have h1 : (PeriodicPDE.antiDivMat (fun y ↦ PeriodicPDE.pMatDiv
      (fun z ↦ oscMat cfg μ lam z t) y) x).IsSymm :=
    PeriodicPDE.antiDivMat_symm ((isSpaceTimeSmooth_oscMat cfg μ lam).pMatDiv.isPeriodicSmooth ht) x
  have h2 : (errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      (errMat_isSymm cfg μ lam x t).eq]
  have h3 : (PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x).IsSymm :=
    PeriodicPDE.antiDivMat_symm ((isSpaceTimeSmooth_transportVec cfg μ lam).isPeriodicSmooth ht) x
  have h4 : (crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)).IsSymm :=
    by rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      (crossErrMat_isSymm cfg μ lam x t).eq]
  have h5 : (PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
      PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x).IsSymm :=
    PeriodicPDE.antiDivMat_symm
      ((((isSpaceTimeSmooth_chiTotal cfg μ lam).sub
        (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))).smul
          (IsSpaceTimeSmooth.const e3)).isPeriodicSmooth ht) x
  rw [deltaStress_apply, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_add, h1.eq, h2.eq, h3.eq, h4.eq, h5.eq]

theorem deltaStress_trace_zero (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (deltaStress cfg μ lam x t).trace = 0 := by
  have h1 := PeriodicPDE.antiDivMat_trace
    ((isSpaceTimeSmooth_oscMat cfg μ lam).pMatDiv.isPeriodicSmooth ht) x
  have h3 := PeriodicPDE.antiDivMat_trace
    ((isSpaceTimeSmooth_transportVec cfg μ lam).isPeriodicSmooth ht) x
  have h5 := PeriodicPDE.antiDivMat_trace
    ((((isSpaceTimeSmooth_chiTotal cfg μ lam).sub
      (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))).smul
        (IsSpaceTimeSmooth.const e3)).isPeriodicSmooth ht) x
  rw [deltaStress_apply, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    h1, h3, h5, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    trace_crossErrMat]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

private theorem torusAvg_pMatDiv_eq_zero {A : PeriodicPDE.Torus3 → Mat3}
    (hA : PeriodicPDE.IsPeriodicSmooth A) :
    PeriodicPDE.torusAvg (PeriodicPDE.pMatDiv A) = 0 := by
  rw [PeriodicPDE.torusAvg_def]
  have hint : Integrable (PeriodicPDE.pMatDiv A) :=
    (isPeriodicSmooth_pMatDiv_elem hA).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  suffices h : ∫ x : PeriodicPDE.Torus3, PeriodicPDE.pMatDiv A x = 0 by rw [h, smul_zero]
  ext i
  have hproj := (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hint
  change (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (∫ x, PeriodicPDE.pMatDiv A x) = 0
  rw [← hproj]
  rw [show (fun x ↦ (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ) (PeriodicPDE.pMatDiv A x)) =
      fun x ↦ ∑ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ A y i j) x from
    funext fun x ↦ by simp [PeriodicPDE.pMatDiv_apply]]
  have hAc := isPeriodicSmooth_mat3_entry hA i
  rw [integral_finsetSum Finset.univ fun j _ ↦
    ((hAc j).pDeriv j).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  exact Finset.sum_eq_zero fun j _ ↦ PeriodicPDE.integral_pDeriv_eq_zero j ((hAc j).contDiff 1)

private theorem pMatDiv_smul_one {g : PeriodicPDE.Torus3 → ℝ} (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pMatDiv (fun y ↦ g y • (1 : Mat3)) x = PeriodicPDE.pGrad g x := by
  ext i
  rw [PeriodicPDE.pMatDiv_apply, PeriodicPDE.pGrad_apply,
    Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  · have heq : (fun y ↦ (g y • (1 : Mat3)) i i) = g := by ext y; simp
    rw [heq]
  · have heq : (fun y ↦ (g y • (1 : Mat3)) i j) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [Matrix.one_apply_ne (Ne.symm hji)]
    rw [heq]; exact congrFun (PeriodicPDE.pDeriv_const j (0 : ℝ)) x

private theorem pDiv_add {u v : PeriodicPDE.Torus3 → Vec3}
    (hu : PeriodicPDE.IsPeriodicSmooth u) (hv : PeriodicPDE.IsPeriodicSmooth v)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ u y + v y) x = PeriodicPDE.pDiv u x + PeriodicPDE.pDiv v x := by
  simp only [PeriodicPDE.pDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (u y + v y) i) = (fun y ↦ u y i) + (fun y ↦ v y i) := rfl
  rw [hfun, PeriodicPDE.pDeriv_add i (isPeriodicSmooth_vec3_coord hu i).differentiable
    (isPeriodicSmooth_vec3_coord hv i).differentiable]; rfl

private theorem pDiv_sub {u v : PeriodicPDE.Torus3 → Vec3}
    (hu : PeriodicPDE.IsPeriodicSmooth u) (hv : PeriodicPDE.IsPeriodicSmooth v)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ u y - v y) x = PeriodicPDE.pDiv u x - PeriodicPDE.pDiv v x := by
  simp only [PeriodicPDE.pDiv_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (u y - v y) i) = (fun y ↦ u y i) - (fun y ↦ v y i) := rfl
  rw [hfun, PeriodicPDE.pDeriv_sub i (isPeriodicSmooth_vec3_coord hu i).differentiable
    (isPeriodicSmooth_vec3_coord hv i).differentiable]; rfl

private theorem pDiv_smul_vec {g : PeriodicPDE.Torus3 → ℝ} {v : PeriodicPDE.Torus3 → Vec3}
    (hg : PeriodicPDE.IsPeriodicSmooth g) (hv : PeriodicPDE.IsPeriodicSmooth v)
    (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ g y • v y) x =
      inner ℝ (v x) (PeriodicPDE.pGrad g x) + g x * PeriodicPDE.pDiv v x := by
  rw [PeriodicPDE.pDiv_apply, PeriodicPDE.pDiv_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi := isPeriodicSmooth_vec3_coord hv i
  have hfun : (fun y ↦ (g y • v y) i) = fun y ↦ g y * v y i := by ext y; simp
  rw [hfun, PeriodicPDE.pDeriv_mul i hg.differentiable hvi.differentiable x]
  simp only [RCLike.inner_apply, conj_trivial, PeriodicPDE.pGrad_apply]

private theorem pDiv_smul_const_vec {g : PeriodicPDE.Torus3 → ℝ}
    (hg : PeriodicPDE.IsPeriodicSmooth g) (c : Vec3) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ g y • c) x = inner ℝ c (PeriodicPDE.pGrad g x) := by
  rw [pDiv_smul_vec hg (PeriodicPDE.IsPeriodicSmooth.const c) x]
  have h0 : PeriodicPDE.pDiv (fun _ : PeriodicPDE.Torus3 ↦ c) x = 0 := by
    rw [PeriodicPDE.pDiv_apply]
    exact Finset.sum_eq_zero fun i _ ↦ congrFun (PeriodicPDE.pDeriv_const i (c i)) x
  rw [h0, mul_zero, add_zero]

private theorem pDiv_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → PeriodicPDE.Torus3 → Vec3}
    (hF : ∀ l ∈ s, PeriodicPDE.IsPeriodicSmooth (F l)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ s, F l y) x = ∑ l ∈ s, PeriodicPDE.pDiv (F l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, PeriodicPDE.pDiv_apply]
    exact Finset.sum_eq_zero fun i _ ↦ congrFun (PeriodicPDE.pDeriv_const i (0 : ℝ)) x
  | @insert a s ha ih =>
    have ha_sm := hF a (Finset.mem_insert_self a s)
    have hs_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ s, F l y) := by
      rw [PeriodicPDE.isPeriodicSmooth_iff]
      have hlift : PeriodicPDE.lift (fun y ↦ ∑ l ∈ s, F l y) =
          fun y ↦ ∑ l ∈ s, PeriodicPDE.lift (F l) y := by
        ext y; simp [PeriodicPDE.lift_apply]
      rw [hlift]
      exact ContDiff.sum fun l hl ↦
        (PeriodicPDE.isPeriodicSmooth_iff _).mp (hF l (Finset.mem_insert_of_mem hl))
    have hfun : (fun y ↦ ∑ l ∈ insert a s, F l y) = fun y ↦ F a y + ∑ l ∈ s, F l y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, pDiv_add ha_sm hs_sm, Finset.sum_insert ha,
      ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)]

private theorem torusAvg_pDiv_eq_zero {v : PeriodicPDE.Torus3 → Vec3}
    (hv : PeriodicPDE.IsPeriodicSmooth v) :
    PeriodicPDE.torusAvg (PeriodicPDE.pDiv v) = 0 := by
  rw [PeriodicPDE.torusAvg_def, PeriodicPDE.integral_pDiv_eq_zero (hv.contDiff 1), smul_zero]

/-- Exact PDE preservation: one single-direction convex integration substep maps any smooth
solution of the generalized Boussinesq-Reynolds system to another smooth solution. -/
theorem substep_preserves_genBoussinesqReynolds
    {h : PeriodicPDE.Torus3 → ℝ → ℝ} (cfg : SubstepConfig)
    {p θ : PeriodicPDE.Torus3 → ℝ → ℝ} {R : PeriodicPDE.Torus3 → ℝ → Mat3}
    {f : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hBR : IsGenBoussinesqReynolds h cfg.v p θ R f)
    {μ lam : ℕ} (hlam : 1 ≤ lam) :
    IsGenBoussinesqReynolds h (vNext cfg μ lam) (pNext p cfg μ lam)
      (thetaNext θ cfg μ lam) (RNext R cfg μ lam) (fNext f θ cfg μ lam) := by
  rcases (isGenBoussinesqReynolds_iff _ _ _ _ _ _).mp hBR with
    ⟨hv, hp, hθ, hR, hf, hsymm, hmom, hdiv, htemp⟩
  refine ⟨isSpaceTimeSmooth_vNext cfg μ lam, isSpaceTimeSmooth_pNext hp cfg μ lam,
    isSpaceTimeSmooth_thetaNext hθ cfg μ lam, isSpaceTimeSmooth_RNext hR cfg μ lam,
    isSpaceTimeSmooth_fNext hf hθ cfg μ lam, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    rw [RNext_apply, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_smul, (hsymm x t ht).eq, (projOrtho_symm cfg.k).eq,
      (deltaStress_isSymm cfg μ lam x ht).eq]
  · intro x t ht
    have hv_sm := hv.isPeriodicSmooth ht
    have hw_sm := (isSpaceTimeSmooth_wTotal cfg μ lam).isPeriodicSmooth ht
    have hosc_sm := (isSpaceTimeSmooth_oscMat cfg μ lam).isPeriodicSmooth ht
    have herr_sm := (isSpaceTimeSmooth_errMat cfg μ lam).isPeriodicSmooth ht
    have htrv_sm := (isSpaceTimeSmooth_transportVec cfg μ lam).isPeriodicSmooth ht
    have hcerr_sm := (isSpaceTimeSmooth_crossErrMat cfg μ lam).isPeriodicSmooth ht
    have hchi_sm := (isSpaceTimeSmooth_chiTotal cfg μ lam).isPeriodicSmooth ht
    have hbuoy_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
        (chiTotal cfg μ lam y t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) :=
      (((isSpaceTimeSmooth_chiTotal cfg μ lam).sub
        (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))).smul
          (IsSpaceTimeSmooth.const e3)).isPeriodicSmooth ht
    have hR_sm := hR.isPeriodicSmooth ht
    have ha2_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (cfg.a y t) ^ 2 • projOrtho cfg.k) := by
      have hst : IsSpaceTimeSmooth (fun y s ↦ (cfg.a y s) ^ 2 • projOrtho cfg.k) := by
        simpa only [sq] using (cfg.ha.mul cfg.ha).smul (IsSpaceTimeSmooth.const (projOrtho cfg.k))
      exact hst.isPeriodicSmooth ht
    have herrTr_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (errMat cfg μ lam y t).trace / 3) := by
      simpa only [div_eq_mul_inv] using
        ((isSpaceTimeSmooth_trace (isSpaceTimeSmooth_errMat cfg μ lam)).mul
          (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)).isPeriodicSmooth ht
    have hcerrTr_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ crossErrTrace cfg μ lam y t / 3) := by
      simpa only [div_eq_mul_inv] using
        ((isSpaceTimeSmooth_crossErrTrace cfg μ lam).mul
          (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)).isPeriodicSmooth ht
    have herrTrMat_sm : PeriodicPDE.IsPeriodicSmooth
        (fun y ↦ ((errMat cfg μ lam y t).trace / 3) • (1 : Mat3)) :=
      herrTr_sm.comp_smooth
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : Mat3)).contDiff
    have hcerrTrMat_sm : PeriodicPDE.IsPeriodicSmooth
        (fun y ↦ (crossErrTrace cfg μ lam y t / 3) • (1 : Mat3)) :=
      hcerrTr_sm.comp_smooth
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (1 : Mat3)).contDiff
    have htr_mat_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
        (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
          outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) := by
      have hst : IsSpaceTimeSmooth (fun y s ↦ ∑ l ∈ activeBox cfg μ,
          (outerProd (wMode cfg μ lam l y s) ((μ : ℝ)⁻¹ • intVecToReal l) +
            outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y s))) :=
        isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦
          (isSpaceTimeSmooth_outerProd_local (isSpaceTimeSmooth_wMode cfg μ lam l)
            (IsSpaceTimeSmooth.const _)).add
          (isSpaceTimeSmooth_outerProd_local (IsSpaceTimeSmooth.const _)
            (isSpaceTimeSmooth_wMode cfg μ lam l))
      exact hst.isPeriodicSmooth ht
    have havg_trv : PeriodicPDE.torusAvg (fun y ↦ transportVec cfg μ lam y t) = 0 := by
      have hfun : (fun y ↦ transportVec cfg μ lam y t) =
          (fun y ↦ timeDeriv (wTotal cfg μ lam) y t) +
            PeriodicPDE.pMatDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
              (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
                outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) := rfl
      have htd_w := (isSpaceTimeSmooth_wTotal cfg μ lam).timeDeriv.isPeriodicSmooth ht
      rw [hfun, PeriodicPDE.torusAvg_add
        (htd_w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((isPeriodicSmooth_pMatDiv_elem htr_mat_sm).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        torusAvg_timeDeriv_wTotal_eq_zero cfg μ hlam ht, torusAvg_pMatDiv_eq_zero htr_mat_sm,
        add_zero]
    have havg_buoy : PeriodicPDE.torusAvg (fun y ↦
        (chiTotal cfg μ lam y t -
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) = 0 := by
      rw [PeriodicPDE.torusAvg_def]
      let hclm : ℝ →L[ℝ] Vec3 :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e3
      have hint : Integrable (fun y ↦ chiTotal cfg μ lam y t -
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) :=
        (hchi_sm.continuous.sub continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm := hclm.integral_comp_comm hint
      change ((2 * Real.pi) ^ 3)⁻¹ • ∫ y, hclm (chiTotal cfg μ lam y t -
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) = 0
      rw [hcomm, PeriodicPDE.integral_sub_torusAvg
        (hchi_sm.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        map_zero, smul_zero]
    have hdiv_delta : PeriodicPDE.pMatDiv (fun y ↦ deltaStress cfg μ lam y t) x =
        PeriodicPDE.pMatDiv (fun y ↦ oscMat cfg μ lam y t) x +
          (PeriodicPDE.pMatDiv (fun y ↦ errMat cfg μ lam y t) x -
            PeriodicPDE.pGrad (fun y ↦ (errMat cfg μ lam y t).trace / 3) x) +
          transportVec cfg μ lam x t +
          (PeriodicPDE.pMatDiv (fun y ↦ crossErrMat cfg μ lam y t) x -
            PeriodicPDE.pGrad (fun y ↦ crossErrTrace cfg μ lam y t / 3) x) -
          (chiTotal cfg μ lam x t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3 :=
      by
        have hosc_div := isPeriodicSmooth_pMatDiv_elem hosc_sm
        have ha1 := isPeriodicSmooth_antiDivMat_elem hosc_div
        have ha2 := isPeriodicSmooth_sub_fun herr_sm herrTrMat_sm
        have ha3 := isPeriodicSmooth_antiDivMat_elem htrv_sm
        have ha4 := isPeriodicSmooth_sub_fun hcerr_sm hcerrTrMat_sm
        have ha5 := isPeriodicSmooth_antiDivMat_elem hbuoy_sm
        have ha12 := isPeriodicSmooth_add_fun ha1 ha2
        have ha123 := isPeriodicSmooth_add_fun ha12 ha3
        have ha1234 := isPeriodicSmooth_add_fun ha123 ha4
        simp only [deltaStress_apply]
        rw [pMatDiv_sub ha1234 ha5, pMatDiv_add ha123 ha4, pMatDiv_add ha12 ha3,
          pMatDiv_add ha1 ha2, pMatDiv_sub herr_sm herrTrMat_sm,
          pMatDiv_sub hcerr_sm hcerrTrMat_sm,
          congrFun (PeriodicPDE.pMatDiv_antiDivMat hosc_div) x,
          torusAvg_pMatDiv_eq_zero hosc_sm, sub_zero, pMatDiv_smul_one,
          congrFun (PeriodicPDE.pMatDiv_antiDivMat htrv_sm) x, havg_trv, sub_zero,
          pMatDiv_smul_one, congrFun (PeriodicPDE.pMatDiv_antiDivMat hbuoy_sm) x, havg_buoy,
          sub_zero]
    have hdiv_RNext : PeriodicPDE.pMatDiv (fun y ↦ RNext R cfg μ lam y t) x =
        PeriodicPDE.pMatDiv (fun y ↦ R y t) x +
          PeriodicPDE.pMatDiv (fun y ↦ (cfg.a y t) ^ 2 • projOrtho cfg.k) x +
          PeriodicPDE.pMatDiv (fun y ↦ deltaStress cfg μ lam y t) x := by
      simp only [RNext_apply]
      rw [pMatDiv_add (isPeriodicSmooth_add_fun hR_sm ha2_sm)
        ((isSpaceTimeSmooth_deltaStress cfg μ lam).isPeriodicSmooth ht),
        pMatDiv_add hR_sm ha2_sm]
    have hdiv_vNext_sq :
        PeriodicPDE.pMatDiv (fun y ↦ outerProd (vNext cfg μ lam y t) (vNext cfg μ lam y t)) x =
          PeriodicPDE.pMatDiv (fun y ↦ outerProd (cfg.v y t) (cfg.v y t)) x +
            PeriodicPDE.pMatDiv (fun y ↦ (cfg.a y t) ^ 2 • projOrtho cfg.k) x +
            PeriodicPDE.pMatDiv (fun y ↦ oscMat cfg μ lam y t) x +
            PeriodicPDE.pMatDiv (fun y ↦ crossErrMat cfg μ lam y t) x +
            PeriodicPDE.pMatDiv (fun y ↦ errMat cfg μ lam y t) x +
            PeriodicPDE.pMatDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
              (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
                outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) x := by
      have hvv_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ outerProd (cfg.v y t) (cfg.v y t)) :=
        (isSpaceTimeSmooth_outerProd_local cfg.hv cfg.hv).isPeriodicSmooth ht
      have hmat_eq : (fun y ↦ outerProd (vNext cfg μ lam y t) (vNext cfg μ lam y t)) =
          fun y ↦ (((((outerProd (cfg.v y t) (cfg.v y t) +
            (cfg.a y t) ^ 2 • projOrtho cfg.k) + oscMat cfg μ lam y t) +
            crossErrMat cfg μ lam y t) + errMat cfg μ lam y t) +
            ∑ l ∈ activeBox cfg μ,
              (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
                outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) := by
        ext y i j
        have hosc_ij := congrArg (fun M : Mat3 ↦ M i j) (outerProd_wMain_eq cfg μ lam y t)
        have hsum_w := wTotal_eq_sum_wMode cfg μ lam y t
        have hwi : wTotal cfg μ lam y t i = ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t i := by
          simpa using congrArg (fun u : Vec3 ↦ u i) hsum_w
        have hwj : wTotal cfg μ lam y t j = ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t j := by
          simpa using congrArg (fun u : Vec3 ↦ u j) hsum_w
        have herr_sum : errMat cfg μ lam y t i j + (∑ l ∈ activeBox cfg μ,
            (outerProd (wMode cfg μ lam l y t) ((μ : ℝ)⁻¹ • intVecToReal l) +
              outerProd ((μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l y t))) i j =
            wTotal cfg μ lam y t i * cfg.v y t j + cfg.v y t i * wTotal cfg μ lam y t j := by
          simp only [errMat_apply, Matrix.sum_apply, Matrix.add_apply, ← Finset.sum_add_distrib,
            outerProd_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hwi, hwj,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        simp only [vNext_apply, outerProd_apply, wTotal_apply, PiLp.add_apply, Matrix.add_apply,
          crossErrMat_apply] at hosc_ij ⊢
        rw [add_assoc _ (errMat cfg μ lam y t i j), herr_sum]
        simp only [wTotal_apply, PiLp.add_apply]
        linarith
      have hs1 := isPeriodicSmooth_add_fun hvv_sm ha2_sm
      have hs2 := isPeriodicSmooth_add_fun hs1 hosc_sm
      have hs3 := isPeriodicSmooth_add_fun hs2 hcerr_sm
      have hs4 := isPeriodicSmooth_add_fun hs3 herr_sm
      rw [hmat_eq, pMatDiv_add hs4 htr_mat_sm, pMatDiv_add hs3 herr_sm, pMatDiv_add hs2 hcerr_sm,
        pMatDiv_add hs1 hosc_sm, pMatDiv_add hvv_sm ha2_sm]
    have htd_vNext : timeDeriv (vNext cfg μ lam) x t =
        timeDeriv cfg.v x t + timeDeriv (wTotal cfg μ lam) x t := by
      exact timeDeriv_add ht
        ((hv.contDiffOn_time x).differentiableOn (by simp) t ht)
        (((isSpaceTimeSmooth_wTotal cfg μ lam).contDiffOn_time x).differentiableOn (by simp) t ht)
    have hpGrad_pNext : PeriodicPDE.pGrad (fun y ↦ pNext p cfg μ lam y t) x =
        PeriodicPDE.pGrad (fun y ↦ p y t) x -
          PeriodicPDE.pGrad (fun y ↦ crossErrTrace cfg μ lam y t / 3) x -
          PeriodicPDE.pGrad (fun y ↦ (errMat cfg μ lam y t).trace / 3) x := by
      ext i
      have hp_sm := hp.isPeriodicSmooth ht
      simp only [PeriodicPDE.pGrad_apply, PiLp.sub_apply]
      have hf1 : (fun y ↦ pNext p cfg μ lam y t) =
          (fun y ↦ p y t - crossErrTrace cfg μ lam y t / 3) -
            (fun y ↦ (errMat cfg μ lam y t).trace / 3) := rfl
      have hf2 : (fun y ↦ p y t - crossErrTrace cfg μ lam y t / 3) =
          (fun y ↦ p y t) - (fun y ↦ crossErrTrace cfg μ lam y t / 3) := rfl
      rw [hf1, PeriodicPDE.pDeriv_sub i (isPeriodicSmooth_sub_fun hp_sm hcerrTr_sm).differentiable
        herrTr_sm.differentiable, Pi.sub_apply, hf2,
        PeriodicPDE.pDeriv_sub i hp_sm.differentiable hcerrTr_sm.differentiable]; rfl
    rw [hdiv_RNext, hdiv_delta, hdiv_vNext_sq, htd_vNext, hpGrad_pNext, transportVec_apply,
      thetaNext_apply, sub_smul, add_smul]
    ext i
    have hmom_i := congrArg (fun u : Vec3 ↦ u i) (hmom x t ht)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hmom_i ⊢
    linarith
  · intro x t ht
    rw [show (fun y ↦ vNext cfg μ lam y t) = fun y ↦ cfg.v y t + wTotal cfg μ lam y t from rfl,
      pDiv_add (hv.isPeriodicSmooth ht) ((isSpaceTimeSmooth_wTotal cfg μ lam).isPeriodicSmooth ht),
      hdiv x t ht, pDiv_wTotal_eq_zero cfg μ hlam x ht, add_zero]
  · intro x t ht
    have hv_sm := hv.isPeriodicSmooth ht
    have hw_sm := (isSpaceTimeSmooth_wTotal cfg μ lam).isPeriodicSmooth ht
    have hθ_sm := hθ.isPeriodicSmooth ht
    have hf_sm := hf.isPeriodicSmooth ht
    have hoscF_sm := (isSpaceTimeSmooth_oscFlux cfg μ lam).isPeriodicSmooth ht
    have htrs_sm := (isSpaceTimeSmooth_transportScalar cfg μ lam).isPeriodicSmooth ht
    have hwgrad_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
        inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) :=
      (isSpaceTimeSmooth_inner_vec (isSpaceTimeSmooth_wTotal cfg μ lam)
        hθ.pGrad).isPeriodicSmooth ht
    have hθw_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ θ y t • wTotal cfg μ lam y t) :=
      (hθ.smul (isSpaceTimeSmooth_wTotal cfg μ lam)).isPeriodicSmooth ht
    have hwgrad_eq_pDiv : (fun y ↦
        inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) =
        PeriodicPDE.pDiv (fun y ↦ θ y t • wTotal cfg μ lam y t) := by
      ext y
      rw [pDiv_smul_vec hθ_sm hw_sm y, pDiv_wTotal_eq_zero cfg μ hlam y ht, mul_zero, add_zero]
    have havg_hwgrad : PeriodicPDE.torusAvg (fun y ↦
        inner ℝ (wTotal cfg μ lam y t) (PeriodicPDE.pGrad (fun z ↦ θ z t) y)) = 0 := by
      rw [hwgrad_eq_pDiv]; exact torusAvg_pDiv_eq_zero hθw_sm
    have hchi_l_sm : ∀ l ∈ activeBox cfg μ, PeriodicPDE.IsPeriodicSmooth
        (fun y ↦ chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) := fun l _ ↦
      ((isSpaceTimeSmooth_chiMode cfg μ lam l).smul (IsSpaceTimeSmooth.const _)).isPeriodicSmooth ht
    have htr_div_eq : (fun y ↦ ∑ l ∈ activeBox cfg μ,
        inner ℝ ((μ : ℝ)⁻¹ • intVecToReal l)
          (PeriodicPDE.pGrad (fun z ↦ chiMode cfg μ lam l z t) y)) =
        PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
          chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) := by
      ext y
      rw [pDiv_finset_sum (activeBox cfg μ) hchi_l_sm y]
      exact Finset.sum_congr rfl fun l _ ↦
        (pDiv_smul_const_vec ((isSpaceTimeSmooth_chiMode cfg μ lam l).isPeriodicSmooth ht) _ y).symm
    have hchi_l_sum_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
        chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) :=
      (isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦
        (isSpaceTimeSmooth_chiMode cfg μ lam l).smul
          (IsSpaceTimeSmooth.const _)).isPeriodicSmooth ht
    have havg_trs : PeriodicPDE.torusAvg (fun y ↦ transportScalar cfg μ lam y t) =
        derivWithin (fun s ↦ PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y s))
          (Set.Icc 0 1) t := by
      have hfun : (fun y ↦ transportScalar cfg μ lam y t) =
          (fun y ↦ timeDeriv (chiTotal cfg μ lam) y t) +
            PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) := by
        ext y; rw [transportScalar_apply, Pi.add_apply, ← htr_div_eq]
      have htd_chi := (isSpaceTimeSmooth_chiTotal cfg μ lam).timeDeriv.isPeriodicSmooth ht
      rw [hfun, PeriodicPDE.torusAvg_add
        (htd_chi.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hchi_l_sum_sm.pDiv.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        torusAvg_timeDeriv_eq_derivWithin_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam) ht,
        torusAvg_pDiv_eq_zero hchi_l_sum_sm, add_zero]
    have hdiv_deltaF : PeriodicPDE.pDiv (fun y ↦ deltaFlux cfg θ μ lam y t) x =
        PeriodicPDE.pDiv (fun y ↦ oscFlux cfg μ lam y t) x +
          PeriodicPDE.pDiv (fun y ↦ θ y t • wTotal cfg μ lam y t) x +
          (timeDeriv (chiTotal cfg μ lam) x t -
            derivWithin (fun s ↦ PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y s))
              (Set.Icc 0 1) t +
            PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) x) +
          PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
            chiMode cfg μ lam l y t • (cfg.v y t - (μ : ℝ)⁻¹ • intVecToReal l)) x +
          PeriodicPDE.pDiv (fun y ↦ chiTotal cfg μ lam y t • wCorr cfg μ lam y t) x := by
      have ha1 := PeriodicPDE.isPeriodicSmooth_antiDivGrad hoscF_sm.pDiv
      have ha2 := PeriodicPDE.isPeriodicSmooth_antiDivGrad hwgrad_sm
      have ha3 := PeriodicPDE.isPeriodicSmooth_antiDivGrad htrs_sm
      have ha4 : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
          chiMode cfg μ lam l y t • (cfg.v y t - (μ : ℝ)⁻¹ • intVecToReal l)) :=
        (isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦
          (isSpaceTimeSmooth_chiMode cfg μ lam l).smul
            (cfg.hv.sub (IsSpaceTimeSmooth.const _))).isPeriodicSmooth ht
      have ha5 : PeriodicPDE.IsPeriodicSmooth (fun y ↦
          chiTotal cfg μ lam y t • wCorr cfg μ lam y t) :=
        ((isSpaceTimeSmooth_chiTotal cfg μ lam).smul
          (isSpaceTimeSmooth_wCorr cfg μ lam)).isPeriodicSmooth ht
      have ha12 := isPeriodicSmooth_add_fun ha1 ha2
      have ha123 := isPeriodicSmooth_add_fun ha12 ha3
      have ha1234 := isPeriodicSmooth_add_fun ha123 ha4
      simp only [deltaFlux_apply]
      rw [pDiv_add ha1234 ha5, pDiv_add ha123 ha4, pDiv_add ha12 ha3, pDiv_add ha1 ha2,
        congrFun (PeriodicPDE.pDiv_antiDivGrad hoscF_sm.pDiv) x,
        torusAvg_pDiv_eq_zero hoscF_sm, sub_zero,
        congrFun (PeriodicPDE.pDiv_antiDivGrad hwgrad_sm) x, havg_hwgrad, sub_zero,
        congrFun hwgrad_eq_pDiv x,
        congrFun (PeriodicPDE.pDiv_antiDivGrad htrs_sm) x, havg_trs,
        transportScalar_apply, congrFun htr_div_eq x]
      ring
    have hba_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (2 * cfg.β y t * cfg.a y t) • cfg.A) := by
      have hst : IsSpaceTimeSmooth (fun y s ↦ (2 * cfg.β y s * cfg.a y s) • cfg.A) := by
        simpa only [smul_eq_mul, mul_assoc] using
          ((cfg.hβ.const_smul (2 : ℝ)).mul cfg.ha).smul (IsSpaceTimeSmooth.const cfg.A)
      exact hst.isPeriodicSmooth ht
    have hdiv_fNext : PeriodicPDE.pDiv (fun y ↦ fNext f θ cfg μ lam y t) x =
        PeriodicPDE.pDiv (fun y ↦ f y t) x +
          PeriodicPDE.pDiv (fun y ↦ (2 * cfg.β y t * cfg.a y t) • cfg.A) x +
          PeriodicPDE.pDiv (fun y ↦ deltaFlux cfg θ μ lam y t) x := by
      simp only [fNext_apply]
      rw [pDiv_add (isPeriodicSmooth_add_fun hf_sm hba_sm)
        ((isSpaceTimeSmooth_deltaFlux cfg hθ μ lam).isPeriodicSmooth ht),
        pDiv_add hf_sm hba_sm]
    have htd_thetaNext : timeDeriv (thetaNext θ cfg μ lam) x t =
        timeDeriv θ x t + timeDeriv (chiTotal cfg μ lam) x t -
          derivWithin (fun s ↦ PeriodicPDE.torusAvg (fun y ↦ chiTotal cfg μ lam y s))
            (Set.Icc 0 1) t := by
      have hd1 := (hθ.contDiffOn_time x).differentiableOn (by simp) t ht
      have hd2 := ((isSpaceTimeSmooth_chiTotal cfg μ lam).contDiffOn_time x).differentiableOn
        (by simp) t ht
      have hd3 := (contDiffOn_torusAvg_param
        (isSpaceTimeSmooth_chiTotal cfg μ lam)).differentiableOn (by simp) t ht
      rw [thetaNext_def, timeDeriv_sub ht (hd1.add hd2) hd3, timeDeriv_add ht hd1 hd2]
      simp only [timeDeriv_apply]
    have hdiv_thetaNext_vNext :
        PeriodicPDE.pDiv (fun y ↦ thetaNext θ cfg μ lam y t • vNext cfg μ lam y t) x =
          PeriodicPDE.pDiv (fun y ↦ θ y t • cfg.v y t) x +
            PeriodicPDE.pDiv (fun y ↦ θ y t • wTotal cfg μ lam y t) x +
            PeriodicPDE.pDiv (fun y ↦ (2 * cfg.β y t * cfg.a y t) • cfg.A) x +
            PeriodicPDE.pDiv (fun y ↦ oscFlux cfg μ lam y t) x +
            PeriodicPDE.pDiv (fun y ↦ chiTotal cfg μ lam y t • wCorr cfg μ lam y t) x +
            PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) x +
            PeriodicPDE.pDiv (fun y ↦ ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • (cfg.v y t - (μ : ℝ)⁻¹ • intVecToReal l)) x := by
      have hθv_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ θ y t • cfg.v y t) :=
        (hθ.smul cfg.hv).isPeriodicSmooth ht
      have hchiwc_sm : PeriodicPDE.IsPeriodicSmooth
          (fun y ↦ chiTotal cfg μ lam y t • wCorr cfg μ lam y t) :=
        ((isSpaceTimeSmooth_chiTotal cfg μ lam).smul
          (isSpaceTimeSmooth_wCorr cfg μ lam)).isPeriodicSmooth ht
      have hchivl_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ l ∈ activeBox cfg μ,
          chiMode cfg μ lam l y t • (cfg.v y t - (μ : ℝ)⁻¹ • intVecToReal l)) :=
        (isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦
          (isSpaceTimeSmooth_chiMode cfg μ lam l).smul
            (cfg.hv.sub (IsSpaceTimeSmooth.const _))).isPeriodicSmooth ht
      have hvNext_sm := (isSpaceTimeSmooth_vNext cfg μ lam).isPeriodicSmooth ht
      have havg_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t) • vNext cfg μ lam y t) :=
        ((isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam)).smul
          (isSpaceTimeSmooth_vNext cfg μ lam)).isPeriodicSmooth ht
      have hdiv_avg_zero : PeriodicPDE.pDiv (fun y ↦
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t) • vNext cfg μ lam y t) x = 0 := by
        rw [pDiv_smul_vec (PeriodicPDE.IsPeriodicSmooth.const _) hvNext_sm x]
        have hgrad0 : PeriodicPDE.pGrad (fun _ : PeriodicPDE.Torus3 ↦
            PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) x = 0 := by
          ext i; simp only [PeriodicPDE.pGrad_apply, PiLp.zero_apply]
          exact congrFun (PeriodicPDE.pDeriv_const i _) x
        have hvNext_div0 : PeriodicPDE.pDiv (fun y ↦ vNext cfg μ lam y t) x = 0 := by
          rw [show (fun y ↦ vNext cfg μ lam y t) = fun y ↦ cfg.v y t + wTotal cfg μ lam y t from
              rfl, pDiv_add hv_sm hw_sm, hdiv x t ht, pDiv_wTotal_eq_zero cfg μ hlam x ht, add_zero]
        rw [hgrad0, inner_zero_right, hvNext_div0, mul_zero, add_zero]
      have hvec_eq : (fun y ↦ thetaNext θ cfg μ lam y t • vNext cfg μ lam y t) =
          fun y ↦ ((((((θ y t • cfg.v y t + θ y t • wTotal cfg μ lam y t) +
            (2 * cfg.β y t * cfg.a y t) • cfg.A) + oscFlux cfg μ lam y t) +
            chiTotal cfg μ lam y t • wCorr cfg μ lam y t) +
            ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l)) +
            ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • (cfg.v y t - (μ : ℝ)⁻¹ • intVecToReal l)) -
            PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t) • vNext cfg μ lam y t := by
        ext y i
        have hosc_i := congrArg (fun u : Vec3 ↦ u i) (chiTotal_smul_wMain_eq cfg μ lam y t)
        have hchiv_i : (∑ l ∈ activeBox cfg μ,
            chiMode cfg μ lam l y t • ((μ : ℝ)⁻¹ • intVecToReal l) +
            ∑ l ∈ activeBox cfg μ,
              chiMode cfg μ lam l y t • (cfg.v y t - (μ : ℝ)⁻¹ • intVecToReal l)) i =
            chiTotal cfg μ lam y t * cfg.v y t i := by
          rw [← Finset.sum_add_distrib]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul, chiTotal_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp only [thetaNext_apply, vNext_apply, wTotal_apply, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul] at hosc_i hchiv_i ⊢
        linarith
      have ht1 := isPeriodicSmooth_add_fun hθv_sm hθw_sm
      have ht2 := isPeriodicSmooth_add_fun ht1 hba_sm
      have ht3 := isPeriodicSmooth_add_fun ht2 hoscF_sm
      have ht4 := isPeriodicSmooth_add_fun ht3 hchiwc_sm
      have ht5 := isPeriodicSmooth_add_fun ht4 hchi_l_sum_sm
      have ht6 := isPeriodicSmooth_add_fun ht5 hchivl_sm
      rw [hvec_eq, pDiv_sub ht6 havg_sm, hdiv_avg_zero, sub_zero,
        pDiv_add ht5 hchivl_sm, pDiv_add ht4 hchi_l_sum_sm, pDiv_add ht3 hchiwc_sm,
        pDiv_add ht2 hoscF_sm, pDiv_add ht1 hba_sm, pDiv_add hθv_sm hθw_sm]
    rw [hdiv_fNext, hdiv_deltaF, htd_thetaNext, hdiv_thetaNext_vNext]
    linarith [htemp x t ht]

end Papers.arxiv_1511_03448
