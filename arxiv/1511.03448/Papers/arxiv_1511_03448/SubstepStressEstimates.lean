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

public import Papers.arxiv_1511_03448.SubstepConstruction
public import Papers.arxiv_1511_03448.SubstepOscIdentities
public import Papers.arxiv_1511_03448.SubstepErrorBounds

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Single-Direction Substep: Momentum Stress, Velocity, and Pressure Increment Estimates

This module establishes the Schauder / stationary-phase `C^{0,α}` Hölder and `C^0` supremum
estimates for the momentum stress increment `deltaStress` and the velocity and pressure increments
in a single-direction convex integration substep:

1. **Oscillatory stress estimate (Lemmas 6.3, 9.3, and 12.3)**:
   `‖R(div(oscMat))‖_{0,α} ≤ C μ³ / λ^{1 - α}` via color-pair grouping and stationary phase.
2. **Buoyancy stress estimate (Lemmas 6.3, 9.3, and 12.3)**:
   `‖R((χ - ⨍ χ) e₃)‖_{0,α} ≤ C μ / λ^{1 - α}` for `1 ≤ μ ≤ λ` via graded Hölder interpolation.
3. **Transport stress estimate (Lemmas 6.4, 9.4, and 12.4)**:
   `‖R(transportVec)‖_{0,α} ≤ C μ² / λ^{1 - α}` for `1 ≤ μ ≤ λ` via graded Hölder interpolation.
4. **Total stress, velocity, and pressure increments**: supremum bounds on `deltaStress`,
   `vNext - v`, and `pNext - p`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

section FrobBridge
open scoped PeriodicPDE Matrix Matrix.Norms.Frobenius ContDiff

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

/-! ### Part 1: Stationary-Phase, Linearity, and Support Helpers -/

private theorem isSpaceTimeSmooth_antiDivMat_local {F : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hF : IsSpaceTimeSmooth F) :
    IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.antiDivMat (fun y ↦ F y t) x) := by
  rw [isSpaceTimeSmooth_iff]
  exact contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦
    contDiffOn_antiDivMat_param_entry ((isSpaceTimeSmooth_iff _).mp hF) i j

private theorem antiDivMat_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → PeriodicPDE.Torus3 → Vec3}
    (hF : ∀ i ∈ s, PeriodicPDE.IsPeriodicSmooth (F i)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.antiDivMat (fun y ↦ ∑ i ∈ s, F i y) x =
      ∑ i ∈ s, PeriodicPDE.antiDivMat (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact congrFun PeriodicPDE.antiDivMat_zero x
  | @insert a s ha ih =>
    have ha_sm := hF a (Finset.mem_insert_self a s)
    have hs_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ i ∈ s, F i y) :=
      isPeriodicSmooth_finset_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, PeriodicPDE.antiDivMat_add ha_sm hs_sm, Pi.add_apply, Finset.sum_insert ha,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private theorem holderNorm_antiDivMat_finset_sum_le {ι : Type*} (s : Finset ι) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {F : ι → PeriodicPDE.Torus3 → Vec3}
    (hF : ∀ i ∈ s, PeriodicPDE.IsPeriodicSmooth (F i)) :
    PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦ ∑ i ∈ s, F i y)) ≤
      ∑ i ∈ s, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (F i)) := by
  have hfun : PeriodicPDE.antiDivMat (fun y ↦ ∑ i ∈ s, F i y) =
      ∑ i ∈ s, PeriodicPDE.antiDivMat (F i) := by
    ext x
    rw [antiDivMat_finset_sum s hF x, Finset.sum_apply]
  rw [hfun]
  exact PeriodicPDE.holderNorm_sum_le s 0 hα0 hα1 (fun i ↦ PeriodicPDE.antiDivMat (F i))
    fun i hi ↦ ((lemma_3_2_antiDivMat.1 _ (hF i hi)).1).contDiff 1

private theorem isPeriodicSmooth_vec_re_osc {c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)}
    (hc : ∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun y ↦ c y j)) (ξ : Fin 3 → ℤ) :
    PeriodicPDE.IsPeriodicSmooth (fun y ↦ WithLp.toLp 2 fun j ↦
      (c y j * PeriodicPDE.oscExp ξ y).re) := by
  rw [PeriodicPDE.isPeriodicSmooth_iff, PeriodicPDE.lift_def]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ ?_)
  have hj := ((PeriodicPDE.isPeriodicSmooth_iff _).mp (hc j)).mul
    ((PeriodicPDE.isPeriodicSmooth_iff _).mp (PeriodicPDE.isPeriodicSmooth_oscExp ξ))
  rw [PeriodicPDE.lift_def, PeriodicPDE.lift_def] at hj
  exact Complex.reCLM.contDiff.comp hj

private theorem derivSeminorm_clm_comp_le {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (r : ℕ)
    {f : PeriodicPDE.Torus3 → E} (hf : ContDiff ℝ r (PeriodicPDE.lift f)) :
    PeriodicPDE.derivSeminorm r (fun x ↦ L (f x)) ≤ ‖L‖ * PeriodicPDE.derivSeminorm r f := by
  have hlift : PeriodicPDE.lift (fun x ↦ L (f x)) = L ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  have hcd : ContDiff ℝ r (PeriodicPDE.lift fun x ↦ L (f x)) := by
    rw [hlift]; exact L.contDiff.comp hf
  refine (PeriodicPDE.derivSeminorm_le_iff hcd).mpr fun x ↦ ?_
  rw [hlift, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left (PeriodicPDE.norm_iteratedFDeriv_le_derivSeminorm hf x)
      (norm_nonneg L))

private theorem derivSeminorm_ofReal_le (r : ℕ) {f : PeriodicPDE.Torus3 → ℝ}
    (hf : ContDiff ℝ r (PeriodicPDE.lift f)) :
    PeriodicPDE.derivSeminorm r (fun x ↦ (f x : ℂ)) ≤ PeriodicPDE.derivSeminorm r f := by
  have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by simp
  exact (derivSeminorm_clm_comp_le Complex.ofRealCLM r hf).trans <|
    (mul_le_mul_of_nonneg_right h1 (PeriodicPDE.derivSeminorm_nonneg r f)).trans (by rw [one_mul])

private theorem derivSeminorm_mul_const_complex (r : ℕ) {f : PeriodicPDE.Torus3 → ℂ}
    (hf : ContDiff ℝ r (PeriodicPDE.lift f)) (z : ℂ) :
    PeriodicPDE.derivSeminorm r (fun x ↦ f x * z) = ‖z‖ * PeriodicPDE.derivSeminorm r f := by
  have hEq : (fun x ↦ f x * z) = z • f := by ext x; simp [mul_comm]
  rw [hEq, PeriodicPDE.derivSeminorm_smul z hf]

private theorem holderNorm_antiDivMat_re_oscExp_le_of_derivSeminorm {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {C_sp : ℝ} (hC_sp : 0 < C_sp)
    (hsp : ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j)) →
        PeriodicPDE.holderNorm 0 α
            (PeriodicPDE.antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
              (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C_sp * ∑ j : Fin 3, (PeriodicPDE.supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm 1 (fun x ↦ c x j) / (lam : ℝ) ^ (((1 : ℕ) : ℝ) - α) +
            PeriodicPDE.holderSeminorm 1 α (fun x ↦ c x j) / (lam : ℝ) ^ 1))
    {k : Fin 3 → ℤ} (hk : k ≠ 0) {lam : ℕ} (hlam : 1 ≤ lam)
    {c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)}
    (hc : ∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j : Fin 3, ∀ r ≤ 2, PeriodicPDE.derivSeminorm r (fun x ↦ c x j) ≤ M) :
    PeriodicPDE.holderNorm 0 α
        (PeriodicPDE.antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
          (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
      15 * C_sp * M / (lam : ℝ) ^ (1 - α) := by
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlam_pos _
  have hpow_le : (lam : ℝ) ^ (1 - α) ≤ (lam : ℝ) ^ (1 : ℕ) := by
    rw [pow_one]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith : 1 - α ≤ 1)
  refine (hsp k hk lam hlam c hc).trans ?_
  have hsum : ∑ j : Fin 3, (PeriodicPDE.supNorm (fun y ↦ c y j) / (lam : ℝ) ^ (1 - α) +
        PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j) / (lam : ℝ) ^ (((1 : ℕ) : ℝ) - α) +
        PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) / (lam : ℝ) ^ 1) ≤
      15 * M / (lam : ℝ) ^ (1 - α) := by
    simp only [Nat.cast_one]
    calc _ ≤ ∑ _j : Fin 3, 5 * M / (lam : ℝ) ^ (1 - α) := Finset.sum_le_sum fun j _ ↦ by
          have h0 : PeriodicPDE.supNorm (fun y ↦ c y j) ≤ M := by
            rw [← PeriodicPDE.derivSeminorm_zero_eq_supNorm]; exact hM j 0 (by omega)
          have h1 : PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j) ≤ M := hM j 1 (by omega)
          have h2 : PeriodicPDE.derivSeminorm 2 (fun y ↦ c y j) ≤ M := hM j 2 (by omega)
          have hh : PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) ≤ 3 * M := by
            have := PeriodicPDE.holderSeminorm_le_two_mul_add (m := 1) hα0.le hα1.le
              ((hc j).contDiff 2)
            linarith
          have ht0 : PeriodicPDE.supNorm (fun y ↦ c y j) / (lam : ℝ) ^ (1 - α) ≤
              M / (lam : ℝ) ^ (1 - α) := div_le_div_of_nonneg_right h0 hpow_pos.le
          have ht1 : PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j) / (lam : ℝ) ^ ((1 : ℝ) - α) ≤
              M / (lam : ℝ) ^ (1 - α) := div_le_div_of_nonneg_right h1 hpow_pos.le
          have ht2 : PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) / (lam : ℝ) ^ 1 ≤
              3 * M / (lam : ℝ) ^ (1 - α) :=
            (div_le_div_of_nonneg_right hh (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le)
          linarith [show M / (lam : ℝ) ^ (1 - α) + M / (lam : ℝ) ^ (1 - α) +
            3 * M / (lam : ℝ) ^ (1 - α) = 5 * M / (lam : ℝ) ^ (1 - α) by ring]
      _ = 15 * M / (lam : ℝ) ^ (1 - α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
  exact (mul_le_mul_of_nonneg_left hsum hC_sp.le).trans (by ring_nf; rfl)

private theorem holderNorm_antiDivMat_re_oscExp_le_graded {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {C_sp : ℝ} (hC_sp : 0 < C_sp)
    (hsp : ∀ (k : Fin 3 → ℤ), k ≠ 0 → ∀ (lam : ℕ), 1 ≤ lam →
      ∀ (c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)),
      (∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j)) →
        PeriodicPDE.holderNorm 0 α
            (PeriodicPDE.antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
              (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
          C_sp * ∑ j : Fin 3, (PeriodicPDE.supNorm (fun x ↦ c x j) / (lam : ℝ) ^ (1 - α) +
            PeriodicPDE.derivSeminorm 1 (fun x ↦ c x j) / (lam : ℝ) ^ (((1 : ℕ) : ℝ) - α) +
            PeriodicPDE.holderSeminorm 1 α (fun x ↦ c x j) / (lam : ℝ) ^ 1))
    {k : Fin 3 → ℤ} (hk : k ≠ 0) {μ lam : ℕ} (hμ : 1 ≤ μ) (hle : μ ≤ lam)
    {c : PeriodicPDE.Torus3 → (Fin 3 → ℂ)}
    (hc : ∀ j : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun x ↦ c x j))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ j : Fin 3, ∀ r ≤ 2,
      PeriodicPDE.derivSeminorm r (fun x ↦ c x j) ≤ A * (μ : ℝ) ^ r) :
    PeriodicPDE.holderNorm 0 α
        (PeriodicPDE.antiDivMat (fun y ↦ WithLp.toLp 2 fun j ↦
          (c y j * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * k r) y).re)) ≤
      12 * C_sp * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hμ_le_lam : (μ : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hle
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlam_pos _
  have hlamα_pos : 0 < (lam : ℝ) ^ α := Real.rpow_pos_of_pos hlam_pos _
  have hlam_split : (lam : ℝ) ^ (1 : ℕ) = (lam : ℝ) ^ (1 - α) * (lam : ℝ) ^ α := by
    rw [pow_one, ← Real.rpow_add hlam_pos, sub_add_cancel, Real.rpow_one]
  have hrpow_self : ∀ {z : ℝ}, 0 ≤ z → z ^ (1 - α) * z ^ α = z := fun {z} hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hzpos
    · rw [Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_add hzpos, sub_add_cancel, Real.rpow_one]
  have h2rpow : (2 : ℝ) ^ (1 - α) ≤ 2 := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - α ≤ 1)
  have hμα_le : (μ : ℝ) ^ α ≤ (lam : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) hμ_le_lam hα0.le
  refine (hsp k hk lam hlam c hc).trans ?_
  have hsum : ∑ j : Fin 3, (PeriodicPDE.supNorm (fun y ↦ c y j) / (lam : ℝ) ^ (1 - α) +
        PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j) / (lam : ℝ) ^ (((1 : ℕ) : ℝ) - α) +
        PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) / (lam : ℝ) ^ 1) ≤
      12 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
    simp only [Nat.cast_one]
    calc _ ≤ ∑ _j : Fin 3, 4 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h0 : PeriodicPDE.supNorm (fun y ↦ c y j) ≤ A * (μ : ℝ) := by
              rw [← PeriodicPDE.derivSeminorm_zero_eq_supNorm]
              have := hA j 0 (by omega)
              rw [pow_zero, mul_one] at this
              exact this.trans (by nlinarith)
            have h1 : PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j) ≤ A * (μ : ℝ) := by
              simpa [pow_one] using hA j 1 (by omega)
            have h2 : PeriodicPDE.derivSeminorm 2 (fun y ↦ c y j) ≤ A * (μ : ℝ) * (μ : ℝ) := by
              simpa [sq, mul_assoc] using hA j 2 (by omega)
            have hh : PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) ≤
                2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α := by
              have hint := PeriodicPDE.holderSeminorm_le_rpow_mul_rpow (m := 1) hα0.le hα1.le
                ((hc j).contDiff 2)
              have hbase : (2 * PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j)) ^ (1 - α) *
                    (PeriodicPDE.derivSeminorm 2 (fun y ↦ c y j)) ^ α ≤
                  (2 * (A * (μ : ℝ))) ^ (1 - α) * (A * (μ : ℝ) * (μ : ℝ)) ^ α :=
                mul_le_mul
                  (Real.rpow_le_rpow
                    (mul_nonneg zero_le_two (PeriodicPDE.derivSeminorm_nonneg 1 _))
                    (by linarith) (by linarith))
                  (Real.rpow_le_rpow (PeriodicPDE.derivSeminorm_nonneg 2 _) h2 hα0.le)
                  (Real.rpow_nonneg (PeriodicPDE.derivSeminorm_nonneg 2 _) α)
                  (Real.rpow_nonneg (by positivity) (1 - α))
              have hrew : (2 * (A * (μ : ℝ))) ^ (1 - α) * (A * (μ : ℝ) * (μ : ℝ)) ^ α =
                  (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α := by
                rw [Real.mul_rpow zero_le_two (by positivity),
                  Real.mul_rpow (x := A * (μ : ℝ)) (y := (μ : ℝ)) (by positivity) (by positivity)]
                have hself := hrpow_self (by positivity : 0 ≤ A * (μ : ℝ))
                calc (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) ^ (1 - α) *
                      ((A * (μ : ℝ)) ^ α * (μ : ℝ) ^ α)
                    = (2 : ℝ) ^ (1 - α) *
                        ((A * (μ : ℝ)) ^ (1 - α) * (A * (μ : ℝ)) ^ α) * (μ : ℝ) ^ α := by ring
                  _ = (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α := by rw [hself]
              have hfin : (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α ≤
                  2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α := by
                calc (2 : ℝ) ^ (1 - α) * (A * (μ : ℝ)) * (μ : ℝ) ^ α
                    ≤ 2 * (A * (μ : ℝ)) * (μ : ℝ) ^ α := by gcongr
                  _ ≤ 2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α := by gcongr
              exact hint.trans (hbase.trans (hrew.le.trans hfin))
            have ht0 : PeriodicPDE.supNorm (fun y ↦ c y j) / (lam : ℝ) ^ (1 - α) ≤
                A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) :=
              div_le_div_of_nonneg_right h0 hpow_pos.le
            have ht1 : PeriodicPDE.derivSeminorm 1 (fun y ↦ c y j) / (lam : ℝ) ^ ((1 : ℝ) - α) ≤
                A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) :=
              div_le_div_of_nonneg_right h1 hpow_pos.le
            have ht2 : PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) / (lam : ℝ) ^ 1 ≤
                2 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
              rw [hlam_split]
              calc PeriodicPDE.holderSeminorm 1 α (fun y ↦ c y j) /
                    ((lam : ℝ) ^ (1 - α) * (lam : ℝ) ^ α)
                  ≤ (2 * (A * (μ : ℝ)) * (lam : ℝ) ^ α) /
                      ((lam : ℝ) ^ (1 - α) * (lam : ℝ) ^ α) :=
                    div_le_div_of_nonneg_right hh (by positivity)
                _ = 2 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
                    field_simp [hpow_pos.ne', hlamα_pos.ne']
            linarith [show A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) +
                A * (μ : ℝ) / (lam : ℝ) ^ (1 - α) +
                2 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) =
              4 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) by ring]
      _ = 12 * (A * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
  exact (mul_le_mul_of_nonneg_left hsum hC_sp.le).trans (by ring_nf; rfl)

private theorem scale_intVec_ne_zero {m : ℤ} (hm : m ≠ 0) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (fun r : Fin 3 ↦ m * k r) ≠ 0 := by
  intro h0
  apply hk; funext r
  have hr : m * k r = 0 := congrFun h0 r
  exact (mul_eq_zero.mp hr).resolve_left hm

private theorem two_pow_sub_ne_zero {c₁ c₂ : Fin 8} (hne : c₂ ≠ c₁) :
    ((2 ^ (c₁ : ℕ) : ℤ) - (2 ^ (c₂ : ℕ) : ℤ)) ≠ 0 := by
  intro h0
  have heq : (2 : ℕ) ^ (c₁ : ℕ) = 2 ^ (c₂ : ℕ) := by exact_mod_cast sub_eq_zero.mp h0
  have hval : (c₁ : ℕ) = (c₂ : ℕ) := Nat.pow_right_injective (by norm_num) heq
  exact hne (Fin.ext hval.symm)

private theorem pDeriv_eq_zero_of_dist_gt (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : PeriodicPDE.Torus3 → ℝ}
    (hf : ∀ z : PeriodicPDE.Torus3,
      19 / 20 < ‖(μ : ℝ) • cfg.v z t - intVecToReal l‖ → f z = 0)
    (j : Fin 3) {x : PeriodicPDE.Torus3}
    (hne : PeriodicPDE.pDeriv j f x ≠ 0) :
    ‖(μ : ℝ) • cfg.v x t - intVecToReal l‖ ≤ 19 / 20 := by
  by_contra hgt; push Not at hgt
  have hopen : IsOpen {y : Vec3 | 19 / 20 <
      ‖(μ : ℝ) • cfg.v (PeriodicPDE.toTorus 3 y) t - intVecToReal l‖} :=
    isOpen_lt continuous_const (((((cfg.hv.isPeriodicSmooth ht).continuous.comp
      (PeriodicPDE.continuous_toTorus 3)).const_smul (μ : ℝ)).sub continuous_const).norm)
  have hev : PeriodicPDE.lift f =ᶠ[𝓝 (PeriodicPDE.torusRepr x)] (fun _ : Vec3 ↦ (0 : ℝ)) :=
    Filter.eventually_of_mem
      (hopen.mem_nhds (by simpa [PeriodicPDE.toTorus_torusRepr] using hgt))
      fun y hy ↦ by simp only [PeriodicPDE.lift_apply]; exact hf _ hy
  refine hne ?_
  rw [PeriodicPDE.pDeriv_apply, hev.fderiv_eq, fderiv_const_apply]; rfl

private theorem invModeFreqNorm_bounds_local (cfg : SubstepConfig) {lam : ℕ} (hlam : 1 ≤ lam)
    (l : Fin 3 → ℤ) :
    0 ≤ invModeFreqNorm cfg.k lam l ∧ invModeFreqNorm cfg.k lam l ≤ (lam : ℝ)⁻¹ := by
  have hk_ge : 1 ≤ ‖intVecToReal cfg.k‖ := by
    have hex : ∃ j : Fin 3, cfg.k j ≠ 0 := by
      by_contra h; push Not at h; exact cfg.hk (funext h)
    obtain ⟨j, hj⟩ := hex
    have h1 : (1 : ℝ) ≤ |(cfg.k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intVecToReal cfg.k) j)
  have hfm : (1 : ℝ) ≤ (freqMult l : ℝ) := by exact_mod_cast one_le_freqMult l
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [invModeFreqNorm_def]
  refine ⟨inv_nonneg.mpr (by positivity), inv_anti₀ hlam_pos ?_⟩
  calc (lam : ℝ) = (lam : ℝ) * 1 * 1 := by ring
    _ ≤ (lam : ℝ) * ‖intVecToReal cfg.k‖ * (freqMult l : ℝ) := by gcongr

/-! ### Part 2: Oscillatory Stress Estimate (`oscMat`) -/

private theorem exists_derivSeminorm_pDeriv_bAmp_mul_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ : ℕ), 1 ≤ μ → ∀ l l' : Fin 3 → ℤ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ j : Fin 3, ∀ r ≤ 2,
        PeriodicPDE.derivSeminorm r
          (PeriodicPDE.pDeriv j fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) ≤
            C * (μ : ℝ) ^ 3 := by
  choose c hc_pos hc using exists_stCmNorm_bAmp_le cfg
  set Cb : ℝ := ∑ k ∈ Finset.range 4, c k
  have hCb_pos : 0 < Cb :=
    Finset.sum_pos (fun k _ ↦ hc_pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  set C : ℝ := 8 * (1 + ‖ContinuousLinearMap.mul ℝ ℝ‖) * Cb ^ 2
  refine ⟨C, by positivity, fun μ hμ l l' t ht j r hr ↦ ?_⟩
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hbl := (isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht
  have hbl' := (isSpaceTimeSmooth_bAmp cfg μ l').isPeriodicSmooth ht
  have hprod_sm : PeriodicPDE.IsPeriodicSmooth (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) :=
    hbl.mul hbl'
  have hp := PeriodicPDE.derivSeminorm_pDeriv_le r j (hprod_sm.contDiff (r + 1))
  have hbil := PeriodicPDE.derivSeminorm_bilin_le (ContinuousLinearMap.mul ℝ ℝ) (r + 1)
    (hbl.contDiff (r + 1)) (hbl'.contDiff (r + 1))
  have hle_b : ∀ (u : Fin 3 → ℤ) (k : ℕ), k ≤ 3 →
      PeriodicPDE.derivSeminorm k (fun z ↦ bAmp cfg μ u z t) ≤ Cb * (μ : ℝ) ^ k := fun u k hk ↦ by
    have h1 := (derivSeminorm_le_stDerivSeminorm k (isSpaceTimeSmooth_bAmp cfg μ u) ht).trans
      ((stDerivSeminorm_le_stCmNorm (le_refl k) (bAmp cfg μ u)).trans (hc k μ hμ u))
    have hc_le : c k ≤ Cb := Finset.single_le_sum (fun m _ ↦ (hc_pos m).le)
      (Finset.mem_range.mpr (by omega))
    exact h1.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
  have hsum : ∑ k ∈ Finset.range (r + 1 + 1),
      ((r + 1).choose k : ℝ) *
        PeriodicPDE.derivSeminorm k (fun z ↦ bAmp cfg μ l z t) *
        PeriodicPDE.derivSeminorm (r + 1 - k) (fun z ↦ bAmp cfg μ l' z t) ≤
      (2 ^ (r + 1) : ℝ) * Cb ^ 2 * (μ : ℝ) ^ (r + 1) := by
    calc _ ≤ ∑ k ∈ Finset.range (r + 1 + 1),
            ((r + 1).choose k : ℝ) * (Cb ^ 2 * (μ : ℝ) ^ (r + 1)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkr : k ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have h1 := hle_b l k (by omega)
            have h2 := hle_b l' (r + 1 - k) (by omega)
            have hprod := mul_le_mul h1 h2 (PeriodicPDE.derivSeminorm_nonneg _ _) (by positivity)
            have hpow : Cb * (μ : ℝ) ^ k * (Cb * (μ : ℝ) ^ (r + 1 - k)) =
                Cb ^ 2 * (μ : ℝ) ^ (r + 1) := by
              rw [show Cb * (μ : ℝ) ^ k * (Cb * (μ : ℝ) ^ (r + 1 - k)) =
                  Cb ^ 2 * ((μ : ℝ) ^ k * (μ : ℝ) ^ (r + 1 - k)) by ring,
                ← pow_add, Nat.add_sub_of_le hkr]
            rw [hpow] at hprod
            exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
      _ = (∑ k ∈ Finset.range (r + 1 + 1), ((r + 1).choose k : ℝ)) *
            (Cb ^ 2 * (μ : ℝ) ^ (r + 1)) := by rw [Finset.sum_mul]
      _ = (2 ^ (r + 1) : ℝ) * Cb ^ 2 * (μ : ℝ) ^ (r + 1) := by
          have hbin : ∑ k ∈ Finset.range (r + 1 + 1), ((r + 1).choose k : ℝ) =
              (2 ^ (r + 1) : ℝ) := by exact_mod_cast Nat.sum_range_choose (r + 1)
          rw [hbin]; ring
  have h2le : (2 ^ (r + 1) : ℝ) ≤ 8 := by
    have : (2 ^ (r + 1) : ℝ) ≤ (2 ^ 3 : ℝ) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have hμle : (μ : ℝ) ^ (r + 1) ≤ (μ : ℝ) ^ 3 := pow_le_pow_right₀ hμ1 (by omega)
  calc PeriodicPDE.derivSeminorm r
        (PeriodicPDE.pDeriv j fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t)
      ≤ PeriodicPDE.derivSeminorm (r + 1) (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) := hp
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ((2 ^ (r + 1) : ℝ) * Cb ^ 2 * (μ : ℝ) ^ (r + 1)) :=
        hbil.trans (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
    _ ≤ (1 + ‖ContinuousLinearMap.mul ℝ ℝ‖) * (8 * Cb ^ 2 * (μ : ℝ) ^ 3) := by
        have hmul_le : (2 ^ (r + 1) : ℝ) * Cb ^ 2 * (μ : ℝ) ^ (r + 1) ≤
            8 * Cb ^ 2 * (μ : ℝ) ^ 3 := by
          have hCb2 : 0 ≤ Cb ^ 2 := by positivity
          calc (2 ^ (r + 1) : ℝ) * Cb ^ 2 * (μ : ℝ) ^ (r + 1)
              ≤ 8 * Cb ^ 2 * (μ : ℝ) ^ (r + 1) := by gcongr
            _ ≤ 8 * Cb ^ 2 * (μ : ℝ) ^ 3 := by gcongr
        have hnn : 0 ≤ 8 * Cb ^ 2 * (μ : ℝ) ^ 3 := by positivity
        nlinarith [norm_nonneg (ContinuousLinearMap.mul ℝ ℝ),
          mul_le_mul_of_nonneg_left hmul_le (norm_nonneg (ContinuousLinearMap.mul ℝ ℝ))]
    _ = C * (μ : ℝ) ^ 3 := by simp only [C]; ring

private theorem double_sum_color_partition {E : Type*} [AddCommMonoid E]
    (S : Finset (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → (Fin 3 → ℤ) → E) :
    ∑ l ∈ S, ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l), F l l' =
      ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁),
        ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
          ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), F l l' := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
    (fun l _ ↦ Finset.mem_univ (latticeColor l))]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  have hinner : ∀ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' ≠ latticeColor l), F l l' =
      ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁),
        ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂), F l l' := fun l hl ↦ by
    have hc₁ : latticeColor l = c₁ := (Finset.mem_filter.mp hl).2
    rw [hc₁]
    rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor)
      (t := Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁))
      (fun l' hl' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl').2⟩)]
    refine Finset.sum_congr rfl fun c₂ hc₂ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₂ ⊢
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hc₂⟩, h.2⟩⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

/-- Stationary-phase `C^{0,α}` Hölder estimate for the oscillatory stress divergence
(Lemmas 6.3, 9.3, and 12.3): `‖R(div(oscMat))‖_{0,α} ≤ C μ³ / λ^{1 - α}`. -/
theorem exists_stHolderNorm_antiDivMat_oscMat_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stHolderNorm 0 α (fun x t ↦ PeriodicPDE.antiDivMat
        (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x) ≤
        C * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
  classical
  obtain ⟨C_sp, hC_sp, hsp⟩ := prop_A1_iii_mat 1 le_rfl hα0 hα1
  obtain ⟨C_d, hC_d, hd⟩ := exists_derivSeminorm_pDeriv_bAmp_mul_le cfg
  set B : ℝ := 1 + ∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ ∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg (beltramiVec cfg.k cfg.A j)
    linarith
  have hB_ge : ∀ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖ ≤ B := fun j ↦
    (Finset.single_le_sum (fun m _ ↦ norm_nonneg (beltramiVec cfg.k cfg.A m))
      (Finset.mem_univ j)).trans (by linarith)
  set M₀ : ℝ := 6 * B ^ 2 * C_d
  set C₀ : ℝ := 2040 * C_sp * M₀
  refine ⟨2 * C₀, by positivity, fun μ lam hμ hlam ↦ ?_⟩
  have hsm_all := isSpaceTimeSmooth_antiDivMat_local (isSpaceTimeSmooth_oscMat cfg μ lam).pMatDiv
  have h2eq : 2 * (C₀ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α)) =
      2 * C₀ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le hsm_all (by positivity)
    fun t ht ↦ ?_).trans_eq h2eq
  set S := activeBox cfg μ
  let termC (B₂ : Fin 3 → ℂ) (φ : ℂ) (l l' : Fin 3 → ℤ) (i : Fin 3) (y : PeriodicPDE.Torus3) : ℂ :=
    (2 : ℂ) * (((∑ j : Fin 3,
      ((PeriodicPDE.pDeriv (F := ℝ) j (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) y : ℝ) : ℂ) *
        B₂ j) * beltramiVec cfg.k cfg.A i) * φ)
  have htermC_sm : ∀ (B₂ : Fin 3 → ℂ) (φ : ℂ) (l l' : Fin 3 → ℤ) (i : Fin 3),
      PeriodicPDE.IsPeriodicSmooth (termC B₂ φ l l' i) := fun B₂ φ l l' i ↦ by
    have hbb := ((isSpaceTimeSmooth_bAmp cfg μ l).mul
      (isSpaceTimeSmooth_bAmp cfg μ l')).isPeriodicSmooth ht
    have hsum_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ j : Fin 3,
        ((PeriodicPDE.pDeriv (F := ℝ) j
          (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) y : ℝ) : ℂ) * B₂ j) :=
      isPeriodicSmooth_finset_sum Finset.univ fun j _ ↦
        ((hbb.pDeriv j).comp_smooth Complex.ofRealCLM.contDiff).mul
          (PeriodicPDE.IsPeriodicSmooth.const (B₂ j))
    exact (PeriodicPDE.IsPeriodicSmooth.const (2 : ℂ)).mul
      ((hsum_sm.mul (PeriodicPDE.IsPeriodicSmooth.const (beltramiVec cfg.k cfg.A i))).mul
        (PeriodicPDE.IsPeriodicSmooth.const φ))
  have htermC_bd : ∀ (B₂ : Fin 3 → ℂ) (_ : ∀ j, ‖B₂ j‖ ≤ B) (φ : ℂ) (_ : ‖φ‖ = 1)
      (l l' : Fin 3 → ℤ) (i : Fin 3) (r : ℕ), r ≤ 2 →
      PeriodicPDE.derivSeminorm r (termC B₂ φ l l' i) ≤ M₀ * (μ : ℝ) ^ 3 :=
    fun B₂ hB₂ φ hφ l l' i r hr ↦ by
      have hbb := ((isSpaceTimeSmooth_bAmp cfg μ l).mul
        (isSpaceTimeSmooth_bAmp cfg μ l')).isPeriodicSmooth ht
      have hsum_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ j : Fin 3,
          ((PeriodicPDE.pDeriv (F := ℝ) j
            (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) y : ℝ) : ℂ) * B₂ j) :=
        isPeriodicSmooth_finset_sum Finset.univ fun j _ ↦
          ((hbb.pDeriv j).comp_smooth Complex.ofRealCLM.contDiff).mul
            (PeriodicPDE.IsPeriodicSmooth.const (B₂ j))
      have hfactor : termC B₂ φ l l' i =
          ((2 : ℂ) * (beltramiVec cfg.k cfg.A i * φ)) • fun y ↦ ∑ j : Fin 3,
            ((PeriodicPDE.pDeriv (F := ℝ) j
              (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) y : ℝ) : ℂ) * B₂ j := by
        ext y; simp only [termC, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfactor, PeriodicPDE.derivSeminorm_smul _ (hsum_sm.contDiff r), norm_mul, norm_mul,
        hφ, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hsum_le : PeriodicPDE.derivSeminorm r (fun y ↦ ∑ j : Fin 3,
            ((PeriodicPDE.pDeriv (F := ℝ) j
              (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) y : ℝ) : ℂ) * B₂ j) ≤
          3 * B * C_d * (μ : ℝ) ^ 3 := by
        refine (derivSeminorm_finset_sum_le r Finset.univ fun j _ ↦
          (((hbb.pDeriv j).comp_smooth Complex.ofRealCLM.contDiff).mul
            (PeriodicPDE.IsPeriodicSmooth.const (B₂ j))).contDiff r).trans ?_
        calc _ ≤ ∑ _j : Fin 3, B * C_d * (μ : ℝ) ^ 3 := Finset.sum_le_sum fun j _ ↦ by
              change PeriodicPDE.derivSeminorm r
                (fun y ↦ (Complex.ofRealCLM ∘ PeriodicPDE.pDeriv j
                  (fun x ↦ bAmp cfg μ l x t * bAmp cfg μ l' x t)) y * B₂ j) ≤ _
              rw [derivSeminorm_mul_const_complex r
                (((hbb.pDeriv j).comp_smooth Complex.ofRealCLM.contDiff).contDiff r) (B₂ j)]
              exact (mul_le_mul (hB₂ j)
                ((derivSeminorm_ofReal_le r ((hbb.pDeriv j).contDiff r)).trans
                  (hd μ hμ l l' t ht j r hr))
                (PeriodicPDE.derivSeminorm_nonneg _ _) hB_pos.le).trans (by ring_nf; rfl)
          _ = 3 * B * C_d * (μ : ℝ) ^ 3 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_ofNat]; ring
      have hconst : 2 * ‖beltramiVec cfg.k cfg.A i‖ ≤ 2 * B := by linarith [hB_ge i]
      exact (mul_le_mul hconst hsum_le (PeriodicPDE.derivSeminorm_nonneg _ _) (by positivity)).trans
        (by simp only [M₀]; ring_nf; rfl)
  have htermC_supp : ∀ (B₂ : Fin 3 → ℂ) (φ : ℂ) (l l' : Fin 3 → ℤ) (i : Fin 3)
      (y : PeriodicPDE.Torus3), termC B₂ φ l l' i y ≠ 0 →
      ‖(μ : ℝ) • cfg.v y t - intVecToReal l‖ ≤ 19 / 20 ∧
      ‖(μ : ℝ) • cfg.v y t - intVecToReal l'‖ ≤ 19 / 20 := fun B₂ φ l l' i y hne ↦ by
    have hex : ∃ j : Fin 3, PeriodicPDE.pDeriv (F := ℝ) j
        (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l' z t) y ≠ 0 := by
      by_contra h0; push Not at h0
      exact hne (by
        simp only [termC]
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [h0 j]; simp]
        ring)
    obtain ⟨j, hj⟩ := hex
    refine ⟨pDeriv_eq_zero_of_dist_gt cfg μ l ht (fun z hgt ↦ ?_) j hj,
      pDeriv_eq_zero_of_dist_gt cfg μ l' ht (fun z hgt ↦ ?_) j hj⟩
    · simp [bAmp_apply, latticeCutoff_eq_zero_of_le hgt.le]
    · simp [bAmp_apply, latticeCutoff_eq_zero_of_le hgt.le]
  let kDiag (c : Fin 8) : Fin 3 → ℤ := fun r ↦ ((2 * 2 ^ (c : ℕ) : ℕ) : ℤ) * cfg.k r
  let kPlus (c₁ c₂ : Fin 8) : Fin 3 → ℤ :=
    fun r ↦ ((2 ^ (c₁ : ℕ) + 2 ^ (c₂ : ℕ) : ℕ) : ℤ) * cfg.k r
  let kMinus (c₁ c₂ : Fin 8) : Fin 3 → ℤ :=
    fun r ↦ ((2 ^ (c₁ : ℕ) : ℤ) - (2 ^ (c₂ : ℕ) : ℤ)) * cfg.k r
  let ampDiag (c : Fin 8) (y : PeriodicPDE.Torus3) (i : Fin 3) : ℂ :=
    ∑ l ∈ S.filter (fun l ↦ latticeColor l = c),
      termC (beltramiVec cfg.k cfg.A) (timePhase cfg.k μ lam l t ^ 2) l l i y
  let ampPlus (c₁ c₂ : Fin 8) (y : PeriodicPDE.Torus3) (i : Fin 3) : ℂ :=
    ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂),
        termC (beltramiVec cfg.k cfg.A)
          (timePhase cfg.k μ lam l t * timePhase cfg.k μ lam l' t) l l' i y
  let ampMinus (c₁ c₂ : Fin 8) (y : PeriodicPDE.Torus3) (i : Fin 3) : ℂ :=
    ∑ l ∈ S.filter (fun l ↦ latticeColor l = c₁),
      ∑ l' ∈ S.filter (fun l' ↦ latticeColor l' = c₂),
        termC (fun j ↦ conj (beltramiVec cfg.k cfg.A j))
          (timePhase cfg.k μ lam l t * conj (timePhase cfg.k μ lam l' t)) l l' i y
  let vDiag (c : Fin 8) (y : PeriodicPDE.Torus3) : Vec3 :=
    WithLp.toLp 2 fun i ↦
      (ampDiag c y i * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kDiag c r) y).re
  let vPlus (c₁ c₂ : Fin 8) (y : PeriodicPDE.Torus3) : Vec3 :=
    WithLp.toLp 2 fun i ↦
      (ampPlus c₁ c₂ y i * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kPlus c₁ c₂ r) y).re
  let vMinus (c₁ c₂ : Fin 8) (y : PeriodicPDE.Torus3) : Vec3 :=
    WithLp.toLp 2 fun i ↦
      (ampMinus c₁ c₂ y i * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kMinus c₁ c₂ r) y).re
  have hampDiag_sm : ∀ c i, PeriodicPDE.IsPeriodicSmooth (fun y ↦ ampDiag c y i) := fun c i ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ htermC_sm _ _ l l i
  have hampPlus_sm : ∀ c₁ c₂ i, PeriodicPDE.IsPeriodicSmooth (fun y ↦ ampPlus c₁ c₂ y i) :=
    fun c₁ c₂ i ↦ isPeriodicSmooth_finset_sum _ fun l _ ↦
      isPeriodicSmooth_finset_sum _ fun l' _ ↦ htermC_sm _ _ l l' i
  have hampMinus_sm : ∀ c₁ c₂ i, PeriodicPDE.IsPeriodicSmooth (fun y ↦ ampMinus c₁ c₂ y i) :=
    fun c₁ c₂ i ↦ isPeriodicSmooth_finset_sum _ fun l _ ↦
      isPeriodicSmooth_finset_sum _ fun l' _ ↦ htermC_sm _ _ l l' i
  have hvDiag_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (vDiag c) := fun c ↦
    isPeriodicSmooth_vec_re_osc (hampDiag_sm c) _
  have hvPlus_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (vPlus c₁ c₂) := fun c₁ c₂ ↦
    isPeriodicSmooth_vec_re_osc (hampPlus_sm c₁ c₂) _
  have hvMinus_sm : ∀ c₁ c₂, PeriodicPDE.IsPeriodicSmooth (vMinus c₁ c₂) := fun c₁ c₂ ↦
    isPeriodicSmooth_vec_re_osc (hampMinus_sm c₁ c₂) _
  have hdecomp : (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) =
      (fun y ↦ ∑ c : Fin 8, vDiag c y) +
      ((fun y ↦ ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁),
          vPlus c₁ c₂ y) +
        fun y ↦ ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁),
          vMinus c₁ c₂ y) := by
    ext y i
    rw [pMatDiv_oscMat_eq cfg μ lam y ht i]
    simp only [Pi.add_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
        (fun l _ ↦ Finset.mem_univ (latticeColor l))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [vDiag, ampDiag, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hfm : freqMult l = 2 ^ (c : ℕ) := by
        rw [freqMult_def, (Finset.mem_filter.mp hl).2]
      have hsq_eq : (fun z ↦ (bAmp cfg μ l z t) ^ 2) =
          fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l z t := by ext z; ring
      have hosc : (fun r ↦ ((2 * (lam * freqMult l) : ℕ) : ℤ) * cfg.k r) =
          fun r ↦ (lam : ℤ) * kDiag c r := by
        ext r; simp only [kDiag, hfm]; push_cast; ring
      rw [hsq_eq, modeWave_sq_eq, hosc]
      have h2 : (2 : ℝ) * (((∑ j : Fin 3,
          ((PeriodicPDE.pDeriv (F := ℝ) j
            (fun z ↦ bAmp cfg μ l z t * bAmp cfg μ l z t) y : ℝ) : ℂ) *
            beltramiVec cfg.k cfg.A j) * beltramiVec cfg.k cfg.A i) *
          (timePhase cfg.k μ lam l t ^ 2 *
            PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kDiag c r) y)).re =
          (termC (beltramiVec cfg.k cfg.A) (timePhase cfg.k μ lam l t ^ 2) l l i y *
            PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kDiag c r) y).re := by
        rw [← Complex.re_ofReal_mul]; congr 1; simp only [termC]; push_cast; ring
      simpa only [Finset.sum_mul, Complex.re_sum] using h2
    · congr 1
      · rw [double_sum_color_partition S]
        refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
        simp only [vPlus, ampPlus, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun l' hl' ↦ ?_
        have hfm1 : freqMult l = 2 ^ (c₁ : ℕ) := by
          rw [freqMult_def, (Finset.mem_filter.mp hl).2]
        have hfm2 : freqMult l' = 2 ^ (c₂ : ℕ) := by
          rw [freqMult_def, (Finset.mem_filter.mp hl').2]
        have hosc : (fun r ↦ ((lam * (freqMult l + freqMult l') : ℕ) : ℤ) * cfg.k r) =
            fun r ↦ (lam : ℤ) * kPlus c₁ c₂ r := by
          ext r; simp only [kPlus, hfm1, hfm2]; push_cast; ring
        rw [modeWave_mul_modeWave_eq, hosc, ← Complex.re_sum, ← Complex.re_ofReal_mul]
        congr 1; simp only [termC, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
      · rw [double_sum_color_partition S]
        refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
        simp only [vMinus, ampMinus, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun l' hl' ↦ ?_
        have hfm1 : freqMult l = 2 ^ (c₁ : ℕ) := by
          rw [freqMult_def, (Finset.mem_filter.mp hl).2]
        have hfm2 : freqMult l' = 2 ^ (c₂ : ℕ) := by
          rw [freqMult_def, (Finset.mem_filter.mp hl').2]
        have hosc : (fun r ↦ (lam : ℤ) * ((freqMult l : ℤ) - (freqMult l' : ℤ)) * cfg.k r) =
            fun r ↦ (lam : ℤ) * kMinus c₁ c₂ r := by
          ext r; simp only [kMinus, hfm1, hfm2]; push_cast; ring
        rw [modeWave_mul_conj_modeWave_eq, hosc, ← Complex.re_sum, ← Complex.re_ofReal_mul]
        congr 1; simp only [termC, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
  have hsumD_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ ∑ c : Fin 8, vDiag c y) :=
    isPeriodicSmooth_finset_sum Finset.univ fun c _ ↦ hvDiag_sm c
  have hsumP_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vPlus c₁ c₂ y) :=
    isPeriodicSmooth_finset_sum Finset.univ fun c₁ _ ↦
      isPeriodicSmooth_finset_sum _ fun c₂ _ ↦ hvPlus_sm c₁ c₂
  have hsumM_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vMinus c₁ c₂ y) :=
    isPeriodicSmooth_finset_sum Finset.univ fun c₁ _ ↦
      isPeriodicSmooth_finset_sum _ fun c₂ _ ↦ hvMinus_sm c₁ c₂
  have hantiD_sm := (lemma_3_2_antiDivMat.1 _ hsumD_sm).1
  have hantiP_sm := (lemma_3_2_antiDivMat.1 _ hsumP_sm).1
  have hantiM_sm := (lemma_3_2_antiDivMat.1 _ hsumM_sm).1
  change PeriodicPDE.holderNorm 0 α
      (PeriodicPDE.antiDivMat (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y)) ≤ _
  rw [hdecomp, PeriodicPDE.antiDivMat_add hsumD_sm (hsumP_sm.add hsumM_sm),
    PeriodicPDE.antiDivMat_add hsumP_sm hsumM_sm]
  have hbd_diag : ∀ c : Fin 8, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (vDiag c)) ≤
      15 * C_sp * (M₀ * (μ : ℝ) ^ 3) / (lam : ℝ) ^ (1 - α) := fun c ↦
    holderNorm_antiDivMat_re_oscExp_le_of_derivSeminorm hα0 hα1 hC_sp hsp
      (scale_intVec_ne_zero (by positivity) cfg.hk) hlam (hampDiag_sm c) (by positivity)
      (fun i r hr ↦ derivSeminorm_colorGroup_le r S (cfg.hv.isPeriodicSmooth ht).continuous μ c
        (fun l _ ↦ (htermC_sm _ _ l l i).contDiff r)
        (fun l _ y hne ↦ (htermC_supp _ _ l l i y hne).1) (by positivity)
        (fun l _ _ ↦ htermC_bd _ hB_ge _
          (by rw [norm_pow, norm_timePhase, one_pow]) l l i r hr))
  have hbd_plus : ∀ c₁ : Fin 8, ∀ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁),
      PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (vPlus c₁ c₂)) ≤
        15 * C_sp * (M₀ * (μ : ℝ) ^ 3) / (lam : ℝ) ^ (1 - α) := fun c₁ c₂ _ ↦
    holderNorm_antiDivMat_re_oscExp_le_of_derivSeminorm hα0 hα1 hC_sp hsp
      (scale_intVec_ne_zero (by positivity) cfg.hk) hlam (hampPlus_sm c₁ c₂) (by positivity)
      (fun i r hr ↦ derivSeminorm_colorPairGroup_le r S (cfg.hv.isPeriodicSmooth ht).continuous
        μ c₁ c₂ (fun l _ l' _ ↦ (htermC_sm _ _ l l' i).contDiff r)
        (fun l _ l' _ y hne ↦ htermC_supp _ _ l l' i y hne) (by positivity)
        (fun l _ l' _ _ _ ↦ htermC_bd _ hB_ge _
          (by rw [norm_mul, norm_timePhase, norm_timePhase, one_mul]) l l' i r hr))
  have hbd_minus : ∀ c₁ : Fin 8, ∀ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁),
      PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (vMinus c₁ c₂)) ≤
        15 * C_sp * (M₀ * (μ : ℝ) ^ 3) / (lam : ℝ) ^ (1 - α) := fun c₁ c₂ hc₂ ↦
    holderNorm_antiDivMat_re_oscExp_le_of_derivSeminorm hα0 hα1 hC_sp hsp
      (scale_intVec_ne_zero (two_pow_sub_ne_zero (Finset.mem_filter.mp hc₂).2) cfg.hk)
      hlam (hampMinus_sm c₁ c₂) (by positivity)
      (fun i r hr ↦ derivSeminorm_colorPairGroup_le r S (cfg.hv.isPeriodicSmooth ht).continuous
        μ c₁ c₂ (fun l _ l' _ ↦ (htermC_sm _ _ l l' i).contDiff r)
        (fun l _ l' _ y hne ↦ htermC_supp _ _ l l' i y hne) (by positivity)
        (fun l _ l' _ _ _ ↦ htermC_bd _ (fun j ↦ by rw [RCLike.norm_conj]; exact hB_ge j) _
          (by rw [norm_mul, RCLike.norm_conj, norm_timePhase, norm_timePhase, one_mul])
          l l' i r hr))
  set U : ℝ := 15 * C_sp * (M₀ * (μ : ℝ) ^ 3) / (lam : ℝ) ^ (1 - α)
  have hU_nn : 0 ≤ U := by positivity
  have h1 : PeriodicPDE.holderNorm 0 α
      (PeriodicPDE.antiDivMat (fun y ↦ ∑ c : Fin 8, vDiag c y)) ≤ 8 * U :=
    (holderNorm_antiDivMat_finset_sum_le Finset.univ hα0.le hα1.le (fun c _ ↦ hvDiag_sm c)).trans <|
      (Finset.sum_le_sum fun c _ ↦ hbd_diag c).trans_eq (by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hcard_le : ∀ c₁ : Fin 8,
      ((Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁)).card : ℝ) ≤ 8 := fun c₁ ↦ by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have h2 : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
      ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vPlus c₁ c₂ y)) ≤
      64 * U := by
    have h2_c : ∀ c₁ : Fin 8, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
        ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vPlus c₁ c₂ y)) ≤ 8 * U :=
      fun c₁ ↦ by
        refine (holderNorm_antiDivMat_finset_sum_le _ hα0.le hα1.le
          (fun c₂ _ ↦ hvPlus_sm c₁ c₂)).trans <|
          (Finset.sum_le_sum fun c₂ hc₂ ↦ hbd_plus c₁ c₂ hc₂).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard_le c₁) hU_nn
    refine (holderNorm_antiDivMat_finset_sum_le Finset.univ hα0.le hα1.le
      (fun c₁ _ ↦ isPeriodicSmooth_finset_sum _ fun c₂ _ ↦ hvPlus_sm c₁ c₂)).trans <|
      (Finset.sum_le_sum fun c₁ _ ↦ h2_c c₁).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  have h3 : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
      ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vMinus c₁ c₂ y)) ≤
      64 * U := by
    have h3_c : ∀ c₁ : Fin 8, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
        ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vMinus c₁ c₂ y)) ≤ 8 * U :=
      fun c₁ ↦ by
        refine (holderNorm_antiDivMat_finset_sum_le _ hα0.le hα1.le
          (fun c₂ _ ↦ hvMinus_sm c₁ c₂)).trans <|
          (Finset.sum_le_sum fun c₂ hc₂ ↦ hbd_minus c₁ c₂ hc₂).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard_le c₁) hU_nn
    refine (holderNorm_antiDivMat_finset_sum_le Finset.univ hα0.le hα1.le
      (fun c₁ _ ↦ isPeriodicSmooth_finset_sum _ fun c₂ _ ↦ hvMinus_sm c₁ c₂)).trans <|
      (Finset.sum_le_sum fun c₁ _ ↦ h3_c c₁).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    ring
  have htri : PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦ ∑ c : Fin 8, vDiag c y) +
      (PeriodicPDE.antiDivMat (fun y ↦
        ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vPlus c₁ c₂ y) +
      PeriodicPDE.antiDivMat (fun y ↦
        ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vMinus c₁ c₂ y))) ≤
      PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦ ∑ c : Fin 8, vDiag c y)) +
      (PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
        ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vPlus c₁ c₂ y)) +
      PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
        ∑ c₁ : Fin 8, ∑ c₂ ∈ Finset.univ.filter (fun c₂ : Fin 8 ↦ c₂ ≠ c₁), vMinus c₁ c₂ y))) :=
    (PeriodicPDE.holderNorm_add_le hα0.le hα1.le (hantiD_sm.contDiff 1)
      ((hantiP_sm.add hantiM_sm).contDiff 1)).trans
      (add_le_add le_rfl (PeriodicPDE.holderNorm_add_le hα0.le hα1.le
        (hantiP_sm.contDiff 1) (hantiM_sm.contDiff 1)))
  have h136 : 136 * U = C₀ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
    simp only [U, C₀]; ring
  linarith

/-- Stationary-phase supremum estimate for the oscillatory stress divergence
`‖R(div(oscMat))‖₀ ≤ C μ³ / λ^{1 - α}`. -/
theorem exists_stSupNorm_antiDivMat_oscMat_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stSupNorm (fun x t ↦ PeriodicPDE.antiDivMat
        (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x) ≤
        C * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C, hC, h⟩ := exists_stHolderNorm_antiDivMat_oscMat_le cfg hα0 hα1
  exact ⟨C, hC, fun μ lam hμ hlam ↦
    (stSupNorm_le_stHolderNorm 0 α (isSpaceTimeSmooth_antiDivMat_local
      (isSpaceTimeSmooth_oscMat cfg μ lam).pMatDiv).continuous_uncurry).trans (h μ lam hμ hlam)⟩

/-! ### Part 3: Buoyancy Stress Estimate (`chiTotal • e₃`) -/

private theorem isSpaceTimeSmooth_buoyancy (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (fun x t ↦
      (chiTotal cfg μ lam x t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) :=
  ((isSpaceTimeSmooth_chiTotal cfg μ lam).sub
    (isSpaceTimeSmooth_torusAvg (isSpaceTimeSmooth_chiTotal cfg μ lam))).smul
      (IsSpaceTimeSmooth.const e3)

/-- Stationary-phase `C^{0,α}` Hölder estimate for the buoyancy stress term
(Lemmas 6.3, 9.3, and 12.3): `‖R((χ - ⨍ χ) e₃)‖_{0,α} ≤ C μ / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stHolderNorm_antiDivMat_buoyancy_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stHolderNorm 0 α (fun x t ↦ PeriodicPDE.antiDivMat (fun y ↦
        (chiTotal cfg μ lam y t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3)
        x) ≤ C * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
  classical
  obtain ⟨C_sp, hC_sp, hsp⟩ := prop_A1_iii_mat 1 le_rfl hα0 hα1
  choose cβ hcβ_pos hcβ using exists_stCmNorm_betaAmp_le cfg
  set C_β : ℝ := ∑ r ∈ Finset.range 3, cβ r
  have hC_β : 0 < C_β :=
    Finset.sum_pos (fun r _ ↦ hcβ_pos r) ⟨0, Finset.mem_range.mpr (by omega)⟩
  set C₀ : ℝ := 192 * C_sp * C_β
  refine ⟨2 * C₀, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have h2eq : 2 * (C₀ * (μ : ℝ) / (lam : ℝ) ^ (1 - α)) =
      2 * C₀ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le
    (isSpaceTimeSmooth_antiDivMat_local (isSpaceTimeSmooth_buoyancy cfg μ lam))
    (by positivity) fun t ht ↦ ?_).trans_eq h2eq
  have hsub_eq : PeriodicPDE.antiDivMat (fun y ↦
      (chiTotal cfg μ lam y t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) =
      PeriodicPDE.antiDivMat (fun y ↦ chiTotal cfg μ lam y t • e3) := by
    have hfun : (fun y ↦ (chiTotal cfg μ lam y t -
          PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) =
        (fun y ↦ chiTotal cfg μ lam y t • e3) -
          (fun _ ↦ PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t) • e3) := by
      ext y; simp [sub_smul]
    rw [hfun, PeriodicPDE.antiDivMat_sub
        (((isSpaceTimeSmooth_chiTotal cfg μ lam).smul
          (IsSpaceTimeSmooth.const e3)).isPeriodicSmooth ht)
        (PeriodicPDE.IsPeriodicSmooth.const _),
      PeriodicPDE.antiDivMat_const, sub_zero]
  change PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (fun y ↦
    (chiTotal cfg μ lam y t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3)) ≤ _
  rw [hsub_eq]
  set S := activeBox cfg μ
  let kOne (c : Fin 8) : Fin 3 → ℤ := fun r ↦ ((2 ^ (c : ℕ) : ℕ) : ℤ) * cfg.k r
  let termB (l : Fin 3 → ℤ) (i : Fin 3) (y : PeriodicPDE.Torus3) : ℂ :=
    (((2 * e3 i : ℝ) : ℂ) * timePhase cfg.k μ lam l t) * (betaAmp cfg μ l y t : ℂ)
  let ampB (c : Fin 8) (y : PeriodicPDE.Torus3) (i : Fin 3) : ℂ :=
    ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), termB l i y
  let vB (c : Fin 8) (y : PeriodicPDE.Torus3) : Vec3 :=
    WithLp.toLp 2 fun i ↦
      (ampB c y i * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re
  have htermB_sm : ∀ l i, PeriodicPDE.IsPeriodicSmooth (termB l i) := fun l i ↦
    (PeriodicPDE.IsPeriodicSmooth.const _).mul
      (((isSpaceTimeSmooth_betaAmp cfg μ l).isPeriodicSmooth ht).comp_smooth
        Complex.ofRealCLM.contDiff)
  have hampB_sm : ∀ c i, PeriodicPDE.IsPeriodicSmooth (fun y ↦ ampB c y i) := fun c i ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ htermB_sm l i
  have hvB_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (vB c) := fun c ↦
    isPeriodicSmooth_vec_re_osc (hampB_sm c) _
  have hdecomp : (fun y ↦ chiTotal cfg μ lam y t • e3) = fun y ↦ ∑ c : Fin 8, vB c y := by
    ext y i
    simp only [PiLp.smul_apply, smul_eq_mul, chiTotal_apply, chiMode_apply,
      WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
      (fun l _ ↦ Finset.mem_univ (latticeColor l))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [vB, ampB, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hfm : freqMult l = 2 ^ (c : ℕ) := by
      rw [freqMult_def, (Finset.mem_filter.mp hl).2]
    have hosc : modeFreq cfg.k lam l = fun r ↦ (lam : ℤ) * kOne c r := by
      ext r; simp only [modeFreq_apply, kOne, hfm]; push_cast; ring
    rw [modeWave_apply, hosc]
    have hre : 2 * (betaAmp cfg μ l y t *
        (timePhase cfg.k μ lam l t *
          PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re) * e3 i =
        (termB l i y * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re := by
      have h1 : (2 * betaAmp cfg μ l y t * e3 i) *
          (timePhase cfg.k μ lam l t *
            PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re =
          (((2 * betaAmp cfg μ l y t * e3 i : ℝ) : ℂ) *
            (timePhase cfg.k μ lam l t *
              PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y)).re :=
        (Complex.re_ofReal_mul _ _).symm
      calc 2 * (betaAmp cfg μ l y t *
            (timePhase cfg.k μ lam l t *
              PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re) * e3 i
          = (2 * betaAmp cfg μ l y t * e3 i) *
            (timePhase cfg.k μ lam l t *
              PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re := by ring
        _ = _ := h1
        _ = (termB l i y * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re := by
            congr 1; simp only [termB]; push_cast; ring
    exact hre
  rw [hdecomp]
  have hterm_bd : ∀ c : Fin 8, PeriodicPDE.holderNorm 0 α (PeriodicPDE.antiDivMat (vB c)) ≤
      12 * C_sp * (2 * C_β * (μ : ℝ)) / (lam : ℝ) ^ (1 - α) := fun c ↦
    holderNorm_antiDivMat_re_oscExp_le_graded hα0 hα1 hC_sp hsp
      (scale_intVec_ne_zero (by positivity) cfg.hk) hμ hle (hampB_sm c) (by positivity)
      (fun i r hr ↦ derivSeminorm_colorGroup_le r S (cfg.hv.isPeriodicSmooth ht).continuous μ c
        (fun l _ ↦ (htermB_sm l i).contDiff r)
        (fun l _ y hne ↦ (latticeCutoff_support fun h0 ↦ hne (by
          simp [termB, betaAmp_apply, h0])).le)
        (by positivity)
        (fun l _ _ ↦ by
          have hβ_sm := (isSpaceTimeSmooth_betaAmp cfg μ l).isPeriodicSmooth ht
          have hsmul : termB l i =
              (((2 * e3 i : ℝ) : ℂ) * timePhase cfg.k μ lam l t) •
                (Complex.ofRealCLM ∘ fun y ↦ betaAmp cfg μ l y t) := rfl
          rw [hsmul, PeriodicPDE.derivSeminorm_smul _
            ((hβ_sm.comp_smooth Complex.ofRealCLM.contDiff).contDiff r),
            norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_timePhase, mul_one]
          have he3 : |2 * e3 i| ≤ 2 := by
            rw [abs_mul, abs_of_nonneg (by norm_num)]
            have : |e3 i| ≤ 1 := by
              fin_cases i <;> simp
            linarith
          have hcβ_le : cβ r ≤ C_β := Finset.single_le_sum (fun m _ ↦ (hcβ_pos m).le)
            (Finset.mem_range.mpr (by omega))
          have hβr : PeriodicPDE.derivSeminorm r (fun y ↦ (betaAmp cfg μ l y t : ℂ)) ≤
              C_β * (μ : ℝ) ^ r :=
            (derivSeminorm_ofReal_le r (hβ_sm.contDiff r)).trans
              ((derivSeminorm_le_stDerivSeminorm r (isSpaceTimeSmooth_betaAmp cfg μ l) ht).trans
                ((stDerivSeminorm_le_stCmNorm le_rfl (betaAmp cfg μ l)).trans
                  ((hcβ r μ hμ l).trans (mul_le_mul_of_nonneg_right hcβ_le (by positivity)))))
          exact (mul_le_mul he3 hβr (PeriodicPDE.derivSeminorm_nonneg _ _) (by norm_num)).trans
            (by ring_nf; rfl)))
  refine (holderNorm_antiDivMat_finset_sum_le Finset.univ hα0.le hα1.le
      (fun c _ ↦ hvB_sm c)).trans <|
    (Finset.sum_le_sum fun c _ ↦ hterm_bd c).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, C₀]
  ring

/-- Stationary-phase supremum estimate for the buoyancy stress term
`‖R((χ - ⨍ χ) e₃)‖₀ ≤ C μ / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_antiDivMat_buoyancy_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (fun x t ↦ PeriodicPDE.antiDivMat (fun y ↦
        (chiTotal cfg μ lam y t - PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3)
        x) ≤ C * (μ : ℝ) / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C, hC, h⟩ := exists_stHolderNorm_antiDivMat_buoyancy_le cfg hα0 hα1
  exact ⟨C, hC, fun μ lam hμ hle ↦
    (stSupNorm_le_stHolderNorm 0 α
      (isSpaceTimeSmooth_antiDivMat_local (isSpaceTimeSmooth_buoyancy cfg μ lam)).continuous_uncurry
      ).trans (h μ lam hμ hle)⟩

/-! ### Part 4: Transport Stress Estimate (`transportVec`) -/

private theorem transportOp_bAmp_eq_zero_of_dist_gt (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hgt : 19 / 20 < ‖(μ : ℝ) • cfg.v x t - intVecToReal l‖) :
    transportOp μ l (bAmp cfg μ l) x t = 0 := by
  have htd : timeDeriv (bAmp cfg μ l) x t = 0 := by
    have hcont_t : ContinuousOn (fun s : ℝ ↦ ‖(μ : ℝ) • cfg.v x s - intVecToReal l‖)
        (Set.Icc 0 1) :=
      ((((cfg.hv.contDiffOn_time x).continuousOn.const_smul (μ : ℝ)).sub continuousOn_const).norm)
    have hev : (fun s : ℝ ↦ bAmp cfg μ l x s) =ᶠ[𝓝[Set.Icc (0 : ℝ) 1] t] (fun _ : ℝ ↦ (0 : ℝ)) := by
      have hpre : {s : ℝ | 19 / 20 < ‖(μ : ℝ) • cfg.v x s - intVecToReal l‖} ∈
          𝓝[Set.Icc (0 : ℝ) 1] t :=
        hcont_t t ht (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)
      exact Filter.eventually_of_mem hpre fun s hs ↦ by
        simp [bAmp_apply, latticeCutoff_eq_zero_of_le (le_of_lt hs)]
    rw [timeDeriv_apply, hev.derivWithin_eq (by
      simp [bAmp_apply, latticeCutoff_eq_zero_of_le (le_of_lt hgt)]),
      show (fun _ : ℝ ↦ (0 : ℝ)) = Function.const ℝ (0 : ℝ) from rfl, derivWithin_const]
    rfl
  have hsp : ∀ j : Fin 3, PeriodicPDE.pDeriv j (fun y ↦ bAmp cfg μ l y t) x = 0 := fun j ↦ by
    by_contra hne
    have hle := pDeriv_eq_zero_of_dist_gt cfg μ l ht
      (fun z hz ↦ by simp [bAmp_apply, latticeCutoff_eq_zero_of_le hz.le]) j hne
    linarith
  rw [transportOp_apply, htd, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hsp j, smul_zero]

private theorem derivSeminorm_cCross_pGrad_le (cfg : SubstepConfig) (r : ℕ)
    {f : PeriodicPDE.Torus3 → ℝ} (hf : PeriodicPDE.IsPeriodicSmooth f) (i : Fin 3)
    {B : ℝ} (hB : ∀ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖ ≤ B) :
    PeriodicPDE.derivSeminorm r
        (fun y ↦ cCross (PeriodicPDE.pGrad f y) (beltramiVec cfg.k cfg.A) i) ≤
      2 * B * PeriodicPDE.derivSeminorm (r + 1) f := by
  have hpair : ∀ a b : Fin 3,
      PeriodicPDE.derivSeminorm r (fun y ↦
        ((PeriodicPDE.pDeriv (F := ℝ) a f y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A b -
        ((PeriodicPDE.pDeriv (F := ℝ) b f y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A a) ≤
      2 * B * PeriodicPDE.derivSeminorm (r + 1) f := fun a b ↦ by
    have ha_sm := ((hf.pDeriv a).comp_smooth Complex.ofRealCLM.contDiff).mul
      (PeriodicPDE.IsPeriodicSmooth.const (beltramiVec cfg.k cfg.A b))
    have hsub : (fun y ↦
        ((PeriodicPDE.pDeriv (F := ℝ) a f y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A b -
        ((PeriodicPDE.pDeriv (F := ℝ) b f y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A a) =
        (fun y ↦ ((PeriodicPDE.pDeriv (F := ℝ) a f y : ℝ) : ℂ) * beltramiVec cfg.k cfg.A b) +
        fun y ↦ ((PeriodicPDE.pDeriv (F := ℝ) b f y : ℝ) : ℂ) * (-beltramiVec cfg.k cfg.A a) := by
      ext y; simp only [Pi.add_apply]; ring
    have hbn_sm := ((hf.pDeriv b).comp_smooth Complex.ofRealCLM.contDiff).mul
      (PeriodicPDE.IsPeriodicSmooth.const (-beltramiVec cfg.k cfg.A a))
    rw [hsub]
    refine (PeriodicPDE.derivSeminorm_add_le (ha_sm.contDiff r) (hbn_sm.contDiff r)).trans ?_
    change PeriodicPDE.derivSeminorm r
        (fun y ↦ ((Complex.ofRealCLM ∘ PeriodicPDE.pDeriv a f) y) * beltramiVec cfg.k cfg.A b) +
      PeriodicPDE.derivSeminorm r
        (fun y ↦ ((Complex.ofRealCLM ∘ PeriodicPDE.pDeriv b f) y) * (-beltramiVec cfg.k cfg.A a)) ≤
      2 * B * PeriodicPDE.derivSeminorm (r + 1) f
    rw [derivSeminorm_mul_const_complex r
          (((hf.pDeriv a).comp_smooth Complex.ofRealCLM.contDiff).contDiff r),
      derivSeminorm_mul_const_complex r
          (((hf.pDeriv b).comp_smooth Complex.ofRealCLM.contDiff).contDiff r),
      norm_neg]
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have h1 : PeriodicPDE.derivSeminorm r (Complex.ofRealCLM ∘ PeriodicPDE.pDeriv a f) ≤
        PeriodicPDE.derivSeminorm (r + 1) f :=
      (derivSeminorm_ofReal_le r ((hf.pDeriv a).contDiff r)).trans
        (PeriodicPDE.derivSeminorm_pDeriv_le r a (hf.contDiff (r + 1)))
    have h2 : PeriodicPDE.derivSeminorm r (Complex.ofRealCLM ∘ PeriodicPDE.pDeriv b f) ≤
        PeriodicPDE.derivSeminorm (r + 1) f :=
      (derivSeminorm_ofReal_le r ((hf.pDeriv b).contDiff r)).trans
        (PeriodicPDE.derivSeminorm_pDeriv_le r b (hf.contDiff (r + 1)))
    have h1' := mul_le_mul (hB b) h1 (PeriodicPDE.derivSeminorm_nonneg _ _) hB0
    have h2' := mul_le_mul (hB a) h2 (PeriodicPDE.derivSeminorm_nonneg _ _) hB0
    linarith
  fin_cases i
  · simpa [Fin.zero_eta, cCross_apply_zero, PeriodicPDE.pGrad_apply] using hpair 1 2
  · simpa [Fin.mk_one, cCross_apply_one, PeriodicPDE.pGrad_apply] using hpair 2 0
  · simpa [Fin.reduceFinMk, cCross_apply_two, PeriodicPDE.pGrad_apply] using hpair 0 1

/-- Stationary-phase `C^{0,α}` Hölder estimate for the transport stress term
(Lemmas 6.4, 9.4, and 12.4): `‖R(transportVec)‖_{0,α} ≤ C μ² / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stHolderNorm_antiDivMat_transportVec_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stHolderNorm 0 α (fun x t ↦ PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x) ≤
        C * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α) := by
  classical
  obtain ⟨C_sp, hC_sp, hsp⟩ := prop_A1_iii_mat 1 le_rfl hα0 hα1
  choose ct hct_pos hct using exists_stCmNorm_transport_bAmp_le cfg
  set C_t : ℝ := ∑ r ∈ Finset.range 4, ct r
  have hC_t : 0 < C_t :=
    Finset.sum_pos (fun r _ ↦ hct_pos r) ⟨0, Finset.mem_range.mpr (by omega)⟩
  set B : ℝ := 1 + ∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ ∑ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖ :=
      Finset.sum_nonneg fun j _ ↦ norm_nonneg (beltramiVec cfg.k cfg.A j)
    linarith
  have hB_ge : ∀ j : Fin 3, ‖beltramiVec cfg.k cfg.A j‖ ≤ B := fun j ↦
    (Finset.single_le_sum (fun m _ ↦ norm_nonneg (beltramiVec cfg.k cfg.A m))
      (Finset.mem_univ j)).trans (by linarith)
  set C₀ : ℝ := 576 * C_sp * B * C_t
  refine ⟨2 * C₀, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμ_le_lam : (μ : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hle
  have h2eq : 2 * (C₀ * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α)) =
      2 * C₀ * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α) := by ring
  refine (stHolderNorm_zero_le_of_forall hα0.le hα1.le
    (isSpaceTimeSmooth_antiDivMat_local (isSpaceTimeSmooth_transportVec cfg μ lam))
    (by positivity) fun t ht ↦ ?_).trans_eq h2eq
  set S := activeBox cfg μ
  let kOne (c : Fin 8) : Fin 3 → ℤ := fun r ↦ ((2 ^ (c : ℕ) : ℕ) : ℤ) * cfg.k r
  let termT1 (l : Fin 3 → ℤ) (i : Fin 3) (y : PeriodicPDE.Torus3) : ℂ :=
    ((2 : ℂ) * beltramiVec cfg.k cfg.A i * timePhase cfg.k μ lam l t) *
      ((transportOp μ l (bAmp cfg μ l) y t : ℝ) : ℂ)
  let termT2 (l : Fin 3 → ℤ) (i : Fin 3) (y : PeriodicPDE.Torus3) : ℂ :=
    (((invModeFreqNorm cfg.k lam l * 2 : ℝ) : ℂ) * timePhase cfg.k μ lam l t) *
      cCross (PeriodicPDE.pGrad (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y)
        (beltramiVec cfg.k cfg.A) i
  let ampT (c : Fin 8) (y : PeriodicPDE.Torus3) (i : Fin 3) : ℂ :=
    ∑ l ∈ S.filter (fun l ↦ latticeColor l = c), (termT1 l i y + termT2 l i y)
  let vT (c : Fin 8) (y : PeriodicPDE.Torus3) : Vec3 :=
    WithLp.toLp 2 fun i ↦
      (ampT c y i * PeriodicPDE.oscExp (fun r ↦ (lam : ℤ) * kOne c r) y).re
  have htr_sm : ∀ l, PeriodicPDE.IsPeriodicSmooth (fun y ↦ transportOp μ l (bAmp cfg μ l) y t) :=
    fun l ↦ (isSpaceTimeSmooth_transportOp μ l (isSpaceTimeSmooth_bAmp cfg μ l)).isPeriodicSmooth ht
  have hcc_sm : ∀ l i, PeriodicPDE.IsPeriodicSmooth (fun y ↦
      cCross (PeriodicPDE.pGrad (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y)
        (beltramiVec cfg.k cfg.A) i) := fun l i ↦ by
    have hpair : ∀ a b : Fin 3, PeriodicPDE.IsPeriodicSmooth (fun y ↦
        ((PeriodicPDE.pDeriv (F := ℝ) a (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A b -
        ((PeriodicPDE.pDeriv (F := ℝ) b (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A a) := fun a b ↦
      (((htr_sm l).pDeriv a).comp_smooth Complex.ofRealCLM.contDiff |>.mul
        (PeriodicPDE.IsPeriodicSmooth.const _)).sub
      (((htr_sm l).pDeriv b).comp_smooth Complex.ofRealCLM.contDiff |>.mul
        (PeriodicPDE.IsPeriodicSmooth.const _))
    fin_cases i
    · simpa [Fin.zero_eta, cCross_apply_zero, PeriodicPDE.pGrad_apply] using hpair 1 2
    · simpa [Fin.mk_one, cCross_apply_one, PeriodicPDE.pGrad_apply] using hpair 2 0
    · simpa [Fin.reduceFinMk, cCross_apply_two, PeriodicPDE.pGrad_apply] using hpair 0 1
  have htermT1_sm : ∀ l i, PeriodicPDE.IsPeriodicSmooth (termT1 l i) := fun l i ↦
    (PeriodicPDE.IsPeriodicSmooth.const _).mul
      ((htr_sm l).comp_smooth Complex.ofRealCLM.contDiff)
  have htermT2_sm : ∀ l i, PeriodicPDE.IsPeriodicSmooth (termT2 l i) := fun l i ↦
    (PeriodicPDE.IsPeriodicSmooth.const _).mul (hcc_sm l i)
  have hampT_sm : ∀ c i, PeriodicPDE.IsPeriodicSmooth (fun y ↦ ampT c y i) := fun c i ↦
    isPeriodicSmooth_finset_sum _ fun l _ ↦ (htermT1_sm l i).add (htermT2_sm l i)
  have hvT_sm : ∀ c, PeriodicPDE.IsPeriodicSmooth (vT c) := fun c ↦
    isPeriodicSmooth_vec_re_osc (hampT_sm c) _
  have hdecomp : (fun y ↦ transportVec cfg μ lam y t) = fun y ↦ ∑ c : Fin 8, vT c y := by
    ext y i
    have htr_sum := transportVec_eq_sum cfg μ hlam y ht
    rw [htr_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (g := latticeColor) (t := Finset.univ)
      (fun l _ ↦ Finset.mem_univ (latticeColor l))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [vT, ampT, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hfm : freqMult l = 2 ^ (c : ℕ) := by
      rw [freqMult_def, (Finset.mem_filter.mp hl).2]
    have hosc : modeFreq cfg.k lam l = fun r ↦ (lam : ℤ) * kOne c r := by
      ext r; simp only [modeFreq_apply, kOne, hfm]; push_cast; ring
    have hw := congrArg (fun u : Vec3 ↦ u i) (transport_wMode_eq cfg hμ lam l y ht)
    rw [← transportOp_apply, hw, PiLp.add_apply, modeWave_apply, hosc, add_mul, Complex.add_re]
    congr 1
    · dsimp only; rw [← Complex.re_ofReal_mul]; congr 1
      simp only [termT1]; push_cast; ring
    · dsimp only; rw [← Complex.re_ofReal_mul]; congr 1
      simp only [termT2]; push_cast; ring
  change PeriodicPDE.holderNorm 0 α
    (PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t)) ≤ _
  rw [hdecomp]
  refine (holderNorm_antiDivMat_finset_sum_le Finset.univ hα0.le hα1.le
      (fun c _ ↦ hvT_sm c)).trans <|
    (Finset.sum_le_sum (g := fun _ : Fin 8 ↦
        12 * C_sp * (6 * B * C_t * (μ : ℝ) * (μ : ℝ)) / (lam : ℝ) ^ (1 - α))
      fun c _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, C₀]; ring)
  exact holderNorm_antiDivMat_re_oscExp_le_graded hα0 hα1 hC_sp hsp
    (scale_intVec_ne_zero (by positivity) cfg.hk) hμ hle (hampT_sm c) (by positivity)
    (fun i r hr ↦ derivSeminorm_colorGroup_le r S (cfg.hv.isPeriodicSmooth ht).continuous μ c
      (fun l _ ↦ ((htermT1_sm l i).add (htermT2_sm l i)).contDiff r)
      (fun l _ y hne ↦ by
        by_contra hgt; push Not at hgt
        have h1 : transportOp μ l (bAmp cfg μ l) y t = 0 :=
          transportOp_bAmp_eq_zero_of_dist_gt cfg μ l y ht hgt
        have h2 : PeriodicPDE.pGrad (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y = 0 := by
          ext j; simp only [PeriodicPDE.pGrad_apply, PiLp.zero_apply]
          by_contra hpd
          have := pDeriv_eq_zero_of_dist_gt cfg μ l ht
            (fun z hz ↦ transportOp_bAmp_eq_zero_of_dist_gt cfg μ l z ht hz) j hpd
          linarith
        have hcc0 : cCross (PeriodicPDE.pGrad (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y)
            (beltramiVec cfg.k cfg.A) i = 0 := by
          rw [h2]; fin_cases i <;> simp [cCross_apply_zero, cCross_apply_one, cCross_apply_two]
        exact hne (by
          simp only [Pi.add_apply, termT1, termT2, h1, hcc0, Complex.ofReal_zero, mul_zero,
            add_zero]))
      (by positivity)
      (fun l hl _ ↦ by
        have htr_st := isSpaceTimeSmooth_transportOp μ l (isSpaceTimeSmooth_bAmp cfg μ l)
        refine (PeriodicPDE.derivSeminorm_add_le ((htermT1_sm l i).contDiff r)
          ((htermT2_sm l i).contDiff r)).trans ?_
        have hct_r : ct r ≤ C_t := Finset.single_le_sum (fun m _ ↦ (hct_pos m).le)
          (Finset.mem_range.mpr (by omega))
        have hct_r1 : ct (r + 1) ≤ C_t := Finset.single_le_sum (fun m _ ↦ (hct_pos m).le)
          (Finset.mem_range.mpr (by omega))
        have hb1 : PeriodicPDE.derivSeminorm r (termT1 l i) ≤
            2 * B * C_t * (μ : ℝ) * (μ : ℝ) ^ r := by
          have hsmul : termT1 l i =
              ((2 : ℂ) * beltramiVec cfg.k cfg.A i * timePhase cfg.k μ lam l t) •
                (Complex.ofRealCLM ∘ fun y ↦ transportOp μ l (bAmp cfg μ l) y t) := rfl
          rw [hsmul, PeriodicPDE.derivSeminorm_smul _
            (((htr_sm l).comp_smooth Complex.ofRealCLM.contDiff).contDiff r),
            norm_mul, norm_mul, norm_timePhase, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
          have htr_le : PeriodicPDE.derivSeminorm r
              (Complex.ofRealCLM ∘ fun y ↦ transportOp μ l (bAmp cfg μ l) y t) ≤
              C_t * (μ : ℝ) ^ (r + 1) :=
            (derivSeminorm_ofReal_le r ((htr_sm l).contDiff r)).trans
              ((derivSeminorm_le_stDerivSeminorm r htr_st ht).trans
                ((stDerivSeminorm_le_stCmNorm le_rfl _).trans
                  ((hct r μ hμ l hl).trans (mul_le_mul_of_nonneg_right hct_r (by positivity)))))
          have h2B : 2 * ‖beltramiVec cfg.k cfg.A i‖ ≤ 2 * B := by linarith [hB_ge i]
          exact (mul_le_mul h2B htr_le (PeriodicPDE.derivSeminorm_nonneg _ _)
            (by linarith [hB_pos])).trans_eq (by rw [pow_succ']; ring)
        have hb2 : PeriodicPDE.derivSeminorm r (termT2 l i) ≤
            4 * B * C_t * (μ : ℝ) * (μ : ℝ) ^ r := by
          have hsmul : termT2 l i =
              (((invModeFreqNorm cfg.k lam l * 2 : ℝ) : ℂ) * timePhase cfg.k μ lam l t) •
                fun y ↦ cCross (PeriodicPDE.pGrad (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y)
                  (beltramiVec cfg.k cfg.A) i := rfl
          rw [hsmul, PeriodicPDE.derivSeminorm_smul _ ((hcc_sm l i).contDiff r),
            norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_timePhase, mul_one]
          have hinv := invModeFreqNorm_bounds_local cfg hlam l
          have hinv_le : |invModeFreqNorm cfg.k lam l * 2| ≤ 2 * (lam : ℝ)⁻¹ := by
            rw [abs_of_nonneg (by linarith [hinv.1])]; linarith [hinv.2]
          have hcc_le : PeriodicPDE.derivSeminorm r (fun y ↦
              cCross (PeriodicPDE.pGrad (fun z ↦ transportOp μ l (bAmp cfg μ l) z t) y)
                (beltramiVec cfg.k cfg.A) i) ≤ 2 * B * (C_t * (μ : ℝ) ^ (r + 2)) :=
            (derivSeminorm_cCross_pGrad_le cfg r (htr_sm l) i hB_ge).trans <|
              mul_le_mul_of_nonneg_left
                ((derivSeminorm_le_stDerivSeminorm (r + 1) htr_st ht).trans
                  ((stDerivSeminorm_le_stCmNorm le_rfl _).trans
                    ((hct (r + 1) μ hμ l hl).trans
                      (mul_le_mul_of_nonneg_right hct_r1 (by positivity))))) (by positivity)
          have hratio : (lam : ℝ)⁻¹ * (μ : ℝ) ^ (r + 2) ≤ (μ : ℝ) * (μ : ℝ) ^ r := by
            have hdiv : (μ : ℝ) / (lam : ℝ) ≤ 1 := (div_le_one hlam_pos).mpr hμ_le_lam
            calc (lam : ℝ)⁻¹ * (μ : ℝ) ^ (r + 2)
                = ((μ : ℝ) / (lam : ℝ)) * ((μ : ℝ) * (μ : ℝ) ^ r) := by
                  rw [pow_succ', pow_succ']; ring
              _ ≤ 1 * ((μ : ℝ) * (μ : ℝ) ^ r) :=
                  mul_le_mul_of_nonneg_right hdiv (by positivity)
              _ = (μ : ℝ) * (μ : ℝ) ^ r := one_mul _
          calc |invModeFreqNorm cfg.k lam l * 2| * _
              ≤ (2 * (lam : ℝ)⁻¹) * (2 * B * (C_t * (μ : ℝ) ^ (r + 2))) :=
                mul_le_mul hinv_le hcc_le (PeriodicPDE.derivSeminorm_nonneg _ _) (by positivity)
            _ = (4 * B * C_t) * ((lam : ℝ)⁻¹ * (μ : ℝ) ^ (r + 2)) := by ring
            _ ≤ (4 * B * C_t) * ((μ : ℝ) * (μ : ℝ) ^ r) :=
                mul_le_mul_of_nonneg_left hratio (by positivity)
            _ = 4 * B * C_t * (μ : ℝ) * (μ : ℝ) ^ r := by ring
        linarith [show 6 * B * C_t * (μ : ℝ) * (μ : ℝ) ^ r =
          2 * B * C_t * (μ : ℝ) * (μ : ℝ) ^ r +
          4 * B * C_t * (μ : ℝ) * (μ : ℝ) ^ r by ring]))

/-- Stationary-phase supremum estimate for the transport stress term
`‖R(transportVec)‖₀ ≤ C μ² / λ^{1 - α}` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_antiDivMat_transportVec_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (fun x t ↦ PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x) ≤
        C * (μ : ℝ) ^ 2 / (lam : ℝ) ^ (1 - α) := by
  obtain ⟨C, hC, h⟩ := exists_stHolderNorm_antiDivMat_transportVec_le cfg hα0 hα1
  exact ⟨C, hC, fun μ lam hμ hle ↦
    (stSupNorm_le_stHolderNorm 0 α (isSpaceTimeSmooth_antiDivMat_local
      (isSpaceTimeSmooth_transportVec cfg μ lam)).continuous_uncurry).trans (h μ lam hμ hle)⟩

/-! ### Part 5: Total Stress, Velocity, and Pressure Increment Estimates -/

private theorem abs_trace_div_three_le_norm (M : Mat3) : |M.trace / 3| ≤ ‖M‖ := by
  have htr : |M.trace| ≤ 3 * ‖M‖ := by
    rw [Matrix.trace]
    calc |∑ i : Fin 3, M.diag i| ≤ ∑ i : Fin 3, |M i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, ‖M‖ := Finset.sum_le_sum fun i _ ↦ abs_apply_le_norm_mat3 M i i
      _ = 3 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

private theorem norm_sub_trace_div_three_le (M : Mat3) :
    ‖M - (M.trace / 3) • (1 : Mat3)‖ ≤ 2 * ‖M‖ := by
  have hone : ‖(1 : Mat3)‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr fun i j ↦ by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hsmul : ‖(M.trace / 3) • (1 : Mat3)‖ ≤ ‖M‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_trace_div_three_le_norm M) hone (norm_nonneg _) (norm_nonneg M)).trans
      (by rw [mul_one])
  exact (norm_sub_le _ _).trans (by linarith)

/-- Uniform supremum estimate for the total symmetric trace-free stress increment
`‖deltaStress‖₀ ≤ C (μ³ / λ^{1 - α} + 1 / μ)` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_deltaStress_le (cfg : SubstepConfig) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (deltaStress cfg μ lam) ≤
        C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 1 / (μ : ℝ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_stSupNorm_antiDivMat_oscMat_le cfg hα0 hα1
  obtain ⟨C₂, hC₂, h2⟩ := exists_stSupNorm_errMat_le cfg
  obtain ⟨C₃, hC₃, h3⟩ := exists_stSupNorm_antiDivMat_transportVec_le cfg hα0 hα1
  obtain ⟨C₄, hC₄, h4⟩ := exists_stSupNorm_crossErr_le cfg
  obtain ⟨C₅, hC₅, h5⟩ := exists_stSupNorm_antiDivMat_buoyancy_le cfg hα0 hα1
  set C : ℝ := C₁ + 2 * C₂ + C₃ + 2 * C₄ + C₅
  refine ⟨C, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by linarith
  have hpow_pos : 0 < (lam : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hlam_pos _
  have hpow_le : (lam : ℝ) ^ (1 - α) ≤ (lam : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith : 1 - α ≤ 1)
  have hbuoy_st := isSpaceTimeSmooth_buoyancy cfg μ lam
  refine (stSupNorm_le_iff (isSpaceTimeSmooth_deltaStress cfg μ lam).continuous_uncurry).mpr
    fun x t ht ↦ ?_
  rw [deltaStress_apply]
  have ht1 : ‖PeriodicPDE.antiDivMat
      (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x‖ ≤
      C₁ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
    (norm_le_stSupNorm (isSpaceTimeSmooth_antiDivMat_local
      (isSpaceTimeSmooth_oscMat cfg μ lam).pMatDiv).continuous_uncurry x ht).trans
      (h1 μ lam hμ hlam)
  have ht2 : ‖errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)‖ ≤
      2 * C₂ * (1 / (μ : ℝ)) :=
    (norm_sub_trace_div_three_le _).trans <| by
      have := (norm_le_stSupNorm (isSpaceTimeSmooth_errMat cfg μ lam).continuous_uncurry x ht).trans
        (h2 μ lam hμ hlam hle)
      linarith [show 2 * (C₂ / (μ : ℝ)) = 2 * C₂ * (1 / (μ : ℝ)) by ring]
  have ht3 : ‖PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x‖ ≤
      C₃ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
    have htr := (norm_le_stSupNorm (isSpaceTimeSmooth_antiDivMat_local
      (isSpaceTimeSmooth_transportVec cfg μ lam)).continuous_uncurry x ht).trans
      (h3 μ lam hμ hle)
    have hμ23 : (μ : ℝ) ^ 2 ≤ (μ : ℝ) ^ 3 := by nlinarith
    exact htr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ23 hC₃.le) hpow_pos.le)
  have ht4 : ‖crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)‖ ≤
      2 * C₄ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
    rw [← trace_crossErrMat]
    refine (norm_sub_trace_div_three_le _).trans ?_
    have hc := (norm_le_stSupNorm
      (isSpaceTimeSmooth_crossErrMat cfg μ lam).continuous_uncurry x ht).trans
      (by simpa only [crossErrMat_def] using h4 μ lam hμ hlam hle)
    have hμle3 : (μ : ℝ) ≤ (μ : ℝ) ^ 3 := le_self_pow₀ hμ1 (by norm_num)
    have hdiv : (μ : ℝ) / (lam : ℝ) ≤ (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
      (div_le_div_of_nonneg_right hμle3 hlam_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hpow_pos hpow_le)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 2 * C₄)
    linarith [show 2 * (C₄ * (μ : ℝ) / (lam : ℝ)) = 2 * C₄ * ((μ : ℝ) / (lam : ℝ)) by ring,
      show 2 * C₄ * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α)) =
        2 * C₄ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) by ring]
  have ht5 : ‖PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
      PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x‖ ≤
      C₅ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by
    have hb := (norm_le_stSupNorm
      (isSpaceTimeSmooth_antiDivMat_local hbuoy_st).continuous_uncurry x ht).trans
      (h5 μ lam hμ hle)
    have hμ13 : (μ : ℝ) ≤ (μ : ℝ) ^ 3 := le_self_pow₀ hμ1 (by norm_num)
    have hdiv : C₅ * (μ : ℝ) / (lam : ℝ) ^ (1 - α) ≤
        C₅ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ13 hC₅.le) hpow_pos.le
    exact hb.trans hdiv
  have htri : ‖PeriodicPDE.antiDivMat
        (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x +
      (errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)) +
      PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x +
      (crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)) -
      PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
        PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x‖ ≤
      ‖PeriodicPDE.antiDivMat
        (fun y ↦ PeriodicPDE.pMatDiv (fun z ↦ oscMat cfg μ lam z t) y) x‖ +
      ‖errMat cfg μ lam x t - ((errMat cfg μ lam x t).trace / 3) • (1 : Mat3)‖ +
      ‖PeriodicPDE.antiDivMat (fun y ↦ transportVec cfg μ lam y t) x‖ +
      ‖crossErrMat cfg μ lam x t - (crossErrTrace cfg μ lam x t / 3) • (1 : Mat3)‖ +
      ‖PeriodicPDE.antiDivMat (fun y ↦ (chiTotal cfg μ lam y t -
        PeriodicPDE.torusAvg (fun z ↦ chiTotal cfg μ lam z t)) • e3) x‖ :=
    (norm_sub_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add
        ((norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
  have hnn1 : 0 ≤ (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) := by positivity
  have hnn2 : 0 ≤ 1 / (μ : ℝ) := by positivity
  have hC_ge : (C₁ + C₃ + 2 * C₄ + C₅) * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α)) +
      (2 * C₂) * (1 / (μ : ℝ)) ≤ C * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 1 / (μ : ℝ)) := by
    nlinarith [show C = (C₁ + C₃ + 2 * C₄ + C₅) + 2 * C₂ by simp only [C]; ring]
  linarith [show C₁ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 2 * C₂ * (1 / (μ : ℝ)) +
      C₃ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) + 2 * C₄ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) +
      C₅ * (μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α) =
      (C₁ + C₃ + 2 * C₄ + C₅) * ((μ : ℝ) ^ 3 / (lam : ℝ) ^ (1 - α)) +
        (2 * C₂) * (1 / (μ : ℝ)) by ring]

/-- Uniform supremum estimate for the velocity increment `‖vNext - v‖₀ ≤ 6 ‖a‖₀ + C μ / λ`. -/
theorem exists_stSupNorm_vNext_sub_le (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → 1 ≤ lam →
      stSupNorm (fun x t ↦ vNext cfg μ lam x t - cfg.v x t) ≤
        6 * stSupNorm cfg.a + C * (μ : ℝ) / (lam : ℝ) := by
  obtain ⟨Cc, hCc_pos, hCc⟩ := exists_stSupNorm_wCorr_le cfg
  refine ⟨Cc, hCc_pos, fun μ lam hμ hlam ↦ ?_⟩
  have heq : (fun x t ↦ vNext cfg μ lam x t - cfg.v x t) =
      fun x t ↦ wMain cfg μ lam x t + wCorr cfg μ lam x t := by
    ext x t; simp [vNext_apply, wTotal_apply]
  rw [heq]
  exact (stSupNorm_add_le (isSpaceTimeSmooth_wMain cfg μ lam).continuous_uncurry
    (isSpaceTimeSmooth_wCorr cfg μ lam).continuous_uncurry).trans
    (add_le_add (stSupNorm_wMain_le cfg μ lam) (hCc μ lam hμ hlam))

/-- Uniform supremum estimate for the pressure increment
`‖pNext - p‖₀ ≤ C (1 / μ + μ / λ)` for `1 ≤ μ ≤ λ`. -/
theorem exists_stSupNorm_pNext_sub_le (p : PeriodicPDE.Torus3 → ℝ → ℝ)
    (cfg : SubstepConfig) :
    ∃ C > 0, ∀ (μ lam : ℕ), 1 ≤ μ → μ ≤ lam →
      stSupNorm (fun x t ↦ pNext p cfg μ lam x t - p x t) ≤
        C * (1 / (μ : ℝ) + (μ : ℝ) / (lam : ℝ)) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_stSupNorm_errMat_le cfg
  obtain ⟨Cc, hCc_pos, hCc⟩ := exists_stSupNorm_crossErr_le cfg
  set C : ℝ := Ce + Cc
  refine ⟨C, by positivity, fun μ lam hμ hle ↦ ?_⟩
  have hlam : 1 ≤ lam := hμ.trans hle
  have heq : (fun x t ↦ pNext p cfg μ lam x t - p x t) =
      fun x t ↦ -(crossErrTrace cfg μ lam x t / 3) - (errMat cfg μ lam x t).trace / 3 := by
    ext x t; simp only [pNext_apply]; ring
  have htr_e : IsSpaceTimeSmooth (fun x t ↦ (errMat cfg μ lam x t).trace) := by
    rw [isSpaceTimeSmooth_iff]
    have h : (fun q : Vec3 × ℝ ↦ (errMat cfg μ lam (PeriodicPDE.toTorus 3 q.1) q.2).trace) =
        fun q ↦ ∑ i : Fin 3, errMat cfg μ lam (PeriodicPDE.toTorus 3 q.1) q.2 i i := by
      ext q; simp [Matrix.trace, Matrix.diag]
    rw [h]
    exact ContDiffOn.sum fun i _ ↦
      contDiffOn_pi.mp (contDiffOn_pi.mp
        ((isSpaceTimeSmooth_iff _).mp (isSpaceTimeSmooth_errMat cfg μ lam)) i) i
  have hsm : IsSpaceTimeSmooth (fun x t ↦ pNext p cfg μ lam x t - p x t) := by
    rw [heq]
    have h1 : IsSpaceTimeSmooth (fun x t ↦ crossErrTrace cfg μ lam x t / 3) := by
      simpa only [div_eq_mul_inv] using
        (isSpaceTimeSmooth_crossErrTrace cfg μ lam).mul (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)
    have h2 : IsSpaceTimeSmooth (fun x t ↦ (errMat cfg μ lam x t).trace / 3) := by
      simpa only [div_eq_mul_inv] using htr_e.mul (IsSpaceTimeSmooth.const (3 : ℝ)⁻¹)
    exact h1.neg.sub h2
  refine (stSupNorm_le_iff hsm.continuous_uncurry).mpr fun x t ht ↦ ?_
  rw [show pNext p cfg μ lam x t - p x t =
      -(crossErrTrace cfg μ lam x t / 3) - (errMat cfg μ lam x t).trace / 3 by
    simp only [pNext_apply]; ring]
  have h1 : ‖-(crossErrTrace cfg μ lam x t / 3)‖ ≤ Cc * ((μ : ℝ) / (lam : ℝ)) := by
    rw [norm_neg, Real.norm_eq_abs, ← trace_crossErrMat]
    refine (abs_trace_div_three_le_norm _).trans ?_
    have hc := (norm_le_stSupNorm
      (isSpaceTimeSmooth_crossErrMat cfg μ lam).continuous_uncurry x ht).trans
      (by simpa only [crossErrMat_def] using hCc μ lam hμ hlam hle)
    linarith [show Cc * (μ : ℝ) / (lam : ℝ) = Cc * ((μ : ℝ) / (lam : ℝ)) by ring]
  have h2 : ‖(errMat cfg μ lam x t).trace / 3‖ ≤ Ce * (1 / (μ : ℝ)) := by
    rw [Real.norm_eq_abs]
    refine (abs_trace_div_three_le_norm _).trans ?_
    have he := (norm_le_stSupNorm
      (isSpaceTimeSmooth_errMat cfg μ lam).continuous_uncurry x ht).trans
      (hCe μ lam hμ hlam hle)
    linarith [show Ce / (μ : ℝ) = Ce * (1 / (μ : ℝ)) by ring]
  have hnn1 : 0 ≤ 1 / (μ : ℝ) := by positivity
  have hnn2 : 0 ≤ (μ : ℝ) / (lam : ℝ) := by positivity
  have htri := norm_sub_le (-(crossErrTrace cfg μ lam x t / 3)) ((errMat cfg μ lam x t).trace / 3)
  nlinarith [show C = Ce + Cc by rfl]

end Papers.arxiv_1511_03448
