module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edilberto O. Silva, Sérgio C. Ulhoa,
   Fabiano M. Andrade, Cleverson Filgueiras, R. G. G. Amorin, "Quantum motion of a point
   particle in the presence of the Aharonov--Bohm potential in curved space", arXiv:1502.07151
   (v1), https://arxiv.org/abs/1502.07151, DOI: https://doi.org/10.1016/j.aop.2015.09.011.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1502_07151.SeparationAndGauge
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.UnboundedOperator.RadialBessel
public import PaperLib.Analysis.UnboundedOperator.RadialBesselDeficiency

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexOrderHankel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.UnboundedOperator.Deficiency
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import PaperLib.Analysis.UnboundedOperator.RadialBesselRegularity
import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtensions
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Self-Adjoint Extensions and Quantum Dynamics on an Anti-Cone (Sections 5 & 5.1)

This module formalizes Section 5 (introduction) and Section 5.1 (Eqs. (34)–(55)) of Silva,
Ulhoa, Andrade, Filgueiras, and Amorin (`arXiv:1502.07151v2`):

1. **Liouville equivalence & Weyl limit-point/limit-circle threshold (Eq. (34), `:547-594`)**:
   - Unitary conjugation of `radialBesselPreOp` by `U f(r) = √r f(r)`
     (`unitaryConj_radialBesselPreOp`).
   - Exact threshold `IsEssentiallySelfAdjoint ↔ 1 ≤ λ²`, deficiency indices `(1, 1)` when `λ² < 1`,
     and **Note 5a (`:549-550`)** (`IsEssentiallySelfAdjoint` vs `IsSelfAdjoint`).
2. **Anti-cone (`α > 1`, `λ² > 0`) deficiency subspaces & domains (Eqs. (35)–(38), `:600-622`)**:
   - Deficiency modes `K_{|λ|}(e^{∓ i π / 4} r)` and self-adjoint extension domain Eq. (38).
   - **Note 5.1a (Eq. (37), `:607`)**: `Im √(±i) > 0` selects `Re √(-i) < 0`, violating `L²`
     integrability; the true `L²` selection rule is `Re √(∓i) > 0`.
3. **Regularization, small-`r` asymptotics, and bound-state spectrum (Eqs. (39)–(55), `:623-750`)**:
   - Connection/series identities (Eqs. (44)–(45)), two-term small-argument approximation
     (Eq. (46)), logarithmic-derivative matching (Eqs. (47)–(53)), and exact bound-state spectrum
     (Eq. (54)).
   - Eigenfunction membership of `K_{|λ|}(r √(-2 M E))` (Eq. (51)) in a concrete
     self-adjoint extension `radialBesselSelfAdjointExt |λ| hλ ρ`.
   - **Note 5.1b (Eq. (53), `:726-730`)**: `|j|` typos and spurious `α` denominator factor.
   - **Note 5.1c (Eq. (55), `:744-746`)**: `|1 - α| ≥ 1 ≥ |λ|` is insufficient for energy reality;
     the exact positivity criterion for `α > 1` is `|λ| < (α - 1) / α`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology InnerProductSpace LinearPMap ComplexConjugate Real ContDiff Distributions

namespace Papers.arxiv_1502_07151

/-! ## Section 1: Liouville Conjugation, Essential Self-Adjointness, and Erratum 5a -/

/-- Unitary Liouville conjugation `(U g)(r) = √r g(r)` transforms `h_0` into
`-d²/dr² + (λ² - 1/4) / r²` (`:561-567`). -/
theorem liouvilleConjugation_radialBessel (α φ : ℝ) (m : ℤ) :
    LinearPMap.unitaryConj MeasureTheory.radialWeightL2Isometry
        (MeasureTheory.radialBesselPreOp (effectiveAngMomSq α φ m)) =
      MeasureTheory.liouvilleBesselPreOp (effectiveAngMomSq α φ m - 1 / 4) :=
  MeasureTheory.unitaryConj_radialBesselPreOp (effectiveAngMomSq α φ m)

/-- Weyl limit-point / limit-circle criterion (`:568-571`): `radialBesselPreOp λ²` is
essentially self-adjoint on `L²((0, ∞), r dr)` iff `1 ≤ λ²`. -/
theorem radialBesselPreOp_isEssentiallySelfAdjoint_iff (α φ : ℝ) (m : ℤ) :
    (MeasureTheory.radialBesselPreOp (effectiveAngMomSq α φ m)).IsEssentiallySelfAdjoint ↔
      1 ≤ effectiveAngMomSq α φ m :=
  MeasureTheory.isEssentiallySelfAdjoint_radialBesselPreOp_iff (effectiveAngMomSq α φ m)

/-- Equivalent parameter inequality for `1 ≤ effectiveAngMomSq α φ m` when `α ≠ 0`. -/
theorem one_le_effectiveAngMomSq_iff {α : ℝ} (hα : α ≠ 0) (φ : ℝ) (m : ℤ) :
    1 ≤ effectiveAngMomSq α φ m ↔ 3 * α ^ 2 + 1 ≤ 4 * ((m : ℝ) + φ) ^ 2 := by
  rw [effectiveAngMomSq_apply, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- When `1 ≤ σ`, `radialBesselPreOp σ` admits a unique self-adjoint extension. -/
theorem radialBessel_unique_selfAdjointExtension_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) :
    (MeasureTheory.radialBesselPreOp σ).HasUniqueSelfAdjointExtension :=
  ((MeasureTheory.isEssentiallySelfAdjoint_radialBesselPreOp_iff σ).mpr
    hσ).hasUniqueSelfAdjointExtension

/-- The minimal test-function operator `radialBesselPreOp σ` is never literally self-adjoint
(`D(O†) ≠ D(O)`) for any real `σ`, because `I • x - O x` always has compact support in `(0, ∞)`. -/
theorem not_isSelfAdjoint_radialBesselPreOp (σ : ℝ) :
    ¬ IsSelfAdjoint (MeasureTheory.radialBesselPreOp σ) := by
  intro hSA
  let g : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) (fun r : ℝ ↦ (((r ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))
  have hg_meas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_pow 2).measurable.inv)).indicator measurableSet_Ioi
  have hint1 : IntegrableOn (fun r : ℝ ↦ r * ‖g r‖ ^ 2) (Set.Ioi (1 : ℝ)) := by
    have hpow : IntegrableOn (fun r : ℝ ↦ r ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hpow.congr_fun (fun r (hr : r ∈ Set.Ioi (1 : ℝ)) ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := zero_lt_one.trans hr
    simp only [g, Set.indicator_of_mem hr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    field_simp [hr0.ne']
  have hint0 : IntegrableOn (fun r : ℝ ↦ r * ‖g r‖ ^ 2) (Set.Ioc (0 : ℝ) 1) := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioc 0 1)).congr_fun
      (fun r (hr : r ∈ Set.Ioc (0 : ℝ) 1) ↦ ?_) measurableSet_Ioc
    rw [show g r = 0 from
      Set.indicator_of_notMem (Set.mem_Ioi.not.mpr (not_lt.mpr hr.2)) _]; simp
  have hint : IntegrableOn (fun r : ℝ ↦ r * ‖g r‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    exact hint0.union hint1
  have hg_lp : MemLp g 2 radialWeightMeasure :=
    (memLp_radialWeightMeasure_iff hg_meas.aestronglyMeasurable).mpr hint
  let u : Lp ℂ 2 radialWeightMeasure := hg_lp.toLp g
  obtain ⟨x, hx⟩ := hSA.smul_sub_surjective (c := Complex.I) (by simp) u
  have hx_eq : Complex.I • (x : Lp ℂ 2 radialWeightMeasure) - radialBesselPreOp σ x = u := hx
  have hx' : (x : Lp ℂ 2 radialWeightMeasure) ∈ radialBesselPreOpDomain := by
    rw [← radialBesselPreOp_domain σ]
    exact x.2
  obtain ⟨φ, hφ⟩ := (mem_radialBesselPreOpDomain_iff _).mp hx'
  have hx_dom :
      TestFunction.ambientToLp 2 radialWeightMeasure φ ∈ (radialBesselPreOp σ).domain := by
    rw [radialBesselPreOp_domain]
    exact (mem_radialBesselPreOpDomain_iff _).mpr ⟨φ, rfl⟩
  have hx_sub : x = ⟨TestFunction.ambientToLp 2 radialWeightMeasure φ, hx_dom⟩ :=
    Subtype.ext hφ.symm
  have hae_lhs : ((Complex.I • (x : Lp ℂ 2 radialWeightMeasure) -
      radialBesselPreOp σ x : Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioi 0)]
      fun r ↦ Complex.I * φ r - radialBesselDiffExpr σ φ r := by
    refine ae_radialWeightMeasure_iff.mp ?_
    filter_upwards [Lp.coeFn_sub (Complex.I • (x : Lp ℂ 2 radialWeightMeasure))
        (radialBesselPreOp σ x),
      Lp.coeFn_smul Complex.I (x : Lp ℂ 2 radialWeightMeasure),
      TestFunction.coeFn_ambientToLp (p := 2) (ν := radialWeightMeasure) φ,
      radialBesselPreOp_apply_ae σ φ hx_dom]
      with r hsub hsmul hcoe happ
    have hxeq : ((x : Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) r = φ r := by
      rw [← hφ]; exact hcoe
    have hapeq : ((radialBesselPreOp σ x : Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) r =
        radialBesselDiffExpr σ φ r := by
      rw [hx_sub]; exact happ
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hxeq, hapeq]
  have hae_rhs : (u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] g :=
    ae_radialWeightMeasure_iff.mp hg_lp.coeFn_toLp
  have hae_eq : (fun r ↦ Complex.I * φ r - radialBesselDiffExpr σ φ r)
      =ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [hae_lhs, hae_rhs] with r hl hr
    rw [← hl, hx_eq, hr]
  have hbnd : BddAbove (tsupport (φ : ℝ → ℂ)) := φ.hasCompactSupport.isCompact.bddAbove
  obtain ⟨R, hR⟩ := hbnd
  let M0 : ℝ := max R 1
  have hsubIoi : Set.Ioi M0 ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦
    lt_of_le_of_lt (zero_le_one.trans (le_max_right R 1)) hr
  have hpos_meas : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioi M0) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi, Set.inter_eq_left.mpr hsubIoi, Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  have hnot_all : ¬ ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), r ∉ Set.Ioi M0 := by
    intro hnull
    rw [ae_iff] at hnull
    simp only [Classical.not_not, Set.ofPred_mem_eq] at hnull
    exact hpos_meas hnull
  have hex_r : ∃ r, r ∈ Set.Ioi M0 ∧
      Complex.I * φ r - radialBesselDiffExpr σ φ r = g r := by
    by_contra hnone
    push Not at hnone
    apply hnot_all
    filter_upwards [hae_eq] with r hr_e hr_m
    exact hnone r hr_m hr_e
  obtain ⟨r, hrm, hr_eq⟩ := hex_r
  have hrm_gt1 : 1 < r := lt_of_le_of_lt (le_max_right R 1) hrm
  have hr_nmem : r ∉ tsupport (φ : ℝ → ℂ) := fun hmem ↦
    not_le.mpr (lt_of_le_of_lt (le_max_left R 1) hrm) (hR hmem)
  rcases mem_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hr_nmem) with
    ⟨U, hU_sub, hU_open, hrU⟩
  have hev0 : (φ : ℝ → ℂ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℂ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hrU, hU_sub⟩
  have hφ0 : φ r = 0 := hev0.eq_of_nhds
  have hd1 : deriv (φ : ℝ → ℂ) r = 0 := hev0.deriv_eq.trans (deriv_const r 0)
  have hd2 : deriv (deriv (φ : ℝ → ℂ)) r = 0 := by
    have hev1 : deriv (φ : ℝ → ℂ) =ᶠ[𝓝 r] fun _ ↦ (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hrU, fun s hs ↦
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU_open.mem_nhds hs, hU_sub⟩).deriv_eq.trans (deriv_const s 0)⟩
    exact hev1.deriv_eq.trans (deriv_const r 0)
  have hlhs0 : Complex.I * φ r - radialBesselDiffExpr σ φ r = 0 := by
    simp [radialBesselDiffExpr_apply, hφ0, hd1, hd2]
  have hrhs_ne : g r ≠ 0 := by
    simp only [g, Set.indicator_of_mem (Set.mem_Ioi.mpr hrm_gt1), ne_eq,
      Complex.ofReal_eq_zero, inv_eq_zero, sq_eq_zero_iff]
    exact (zero_lt_one.trans hrm_gt1).ne'
  exact hrhs_ne (hr_eq.symm.trans hlhs0)

/-- **Erratum 5a (`:549-550`)**: `radialBesselPreOp 1` is essentially self-adjoint, yet not
self-adjoint (`D(O†) ≠ D(O)`), refuting the characterization of essential self-adjointness as
`D(O†) = D(O) ∧ O† = O`. -/
theorem erratum_line549_essentiallySelfAdjoint_vs_selfAdjoint :
    (MeasureTheory.radialBesselPreOp 1).IsEssentiallySelfAdjoint ∧
      ¬ IsSelfAdjoint (MeasureTheory.radialBesselPreOp 1) :=
  ⟨(MeasureTheory.isEssentiallySelfAdjoint_radialBesselPreOp_iff 1).mpr le_rfl,
    not_isSelfAdjoint_radialBesselPreOp 1⟩

/-- For `σ < 1`, `radialBesselPreOp σ` is not essentially self-adjoint and admits no unique
self-adjoint extension. -/
theorem radialBessel_infinite_selfAdjointExtensions_of_lt_one {σ : ℝ} (hσ : σ < 1) :
    ¬ (MeasureTheory.radialBesselPreOp σ).IsEssentiallySelfAdjoint ∧
      ¬ (MeasureTheory.radialBesselPreOp σ).HasUniqueSelfAdjointExtension := by
  have hnot := MeasureTheory.not_isEssentiallySelfAdjoint_radialBesselPreOp_of_lt_one hσ
  refine ⟨hnot, fun huniq ↦ ?_⟩
  have hd := MeasureTheory.radialBesselPreOp_denseDomain σ
  rcases le_or_gt 0 σ with h0 | h0
  · set ν : ℝ := Real.sqrt σ
    have hν2 : ν ^ 2 = σ := Real.sq_sqrt h0
    have hν1 : |ν| < 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg σ)]
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt h0 hσ
    have hne : (MeasureTheory.radialBesselPreOp σ).deficiencyPlus ≠ ⊥ := by
      intro hbot
      have hidx := MeasureTheory.deficiencyIndexPlus_radialBesselPreOp_sq hν1
      rw [hν2, LinearPMap.deficiencyIndexPlus_def, hbot] at hidx
      simp at hidx
    exact LinearPMap.not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot hd hne huniq
  · set τ : ℝ := Real.sqrt (-σ)
    have hτ0 : τ ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr h0)).ne'
    have hτ2 : -(τ ^ 2) = σ := by rw [Real.sq_sqrt (neg_pos.mpr h0).le, neg_neg]
    have hne : (MeasureTheory.radialBesselPreOp σ).deficiencyPlus ≠ ⊥ := by
      intro hbot
      have hidx := MeasureTheory.deficiencyIndexPlus_radialBesselPreOp_neg_sq hτ0
      rw [hτ2, LinearPMap.deficiencyIndexPlus_def, hbot] at hidx
      simp at hidx
    exact LinearPMap.not_hasUniqueSelfAdjointExtension_of_deficiencyPlus_ne_bot hd hne huniq

/-! ## Section 2: Anti-Cone Deficiency Subspaces, Domain (Eq. (38)), and Note 5.1a -/

/-- Positive-half-plane square root of `-i`: `β_+ = exp(-i π / 4)`. -/
def antiConeDeficiencyRayPlus : ℂ := Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)

/-- Positive-half-plane square root of `+i`: `β_- = exp(i π / 4)`. -/
def antiConeDeficiencyRayMinus : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

theorem antiConeDeficiencyRayPlus_def :
    antiConeDeficiencyRayPlus = Complex.exp (-Complex.I * (Real.pi : ℂ) / 4) := by rfl

theorem antiConeDeficiencyRayMinus_def :
    antiConeDeficiencyRayMinus = Complex.exp (Complex.I * (Real.pi : ℂ) / 4) := by rfl

theorem antiConeDeficiencyRayPlus_prop :
    0 < antiConeDeficiencyRayPlus.re ∧ antiConeDeficiencyRayPlus ^ 2 = -Complex.I :=
  Complex.re_exp_neg_I_mul_pi_div_four_pos

theorem antiConeDeficiencyRayMinus_prop :
    0 < antiConeDeficiencyRayMinus.re ∧ antiConeDeficiencyRayMinus ^ 2 = Complex.I :=
  Complex.re_exp_I_mul_pi_div_four_pos

/-- Order `|λ| = √(effectiveAngMomSq α φ m)` on an anti-cone (`α > 1`). -/
def antiConeOrder (α φ : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (effectiveAngMomSq α φ m)

theorem antiConeOrder_def (α φ : ℝ) (m : ℤ) :
    antiConeOrder α φ m = Real.sqrt (effectiveAngMomSq α φ m) := by rfl

theorem antiConeOrder_pos {α : ℝ} (hα : 1 < α) (φ : ℝ) (m : ℤ) :
    0 < antiConeOrder α φ m :=
  Real.sqrt_pos.mpr (effectiveAngMomSq_pos_of_one_lt hα φ m)

theorem antiConeOrder_sq {α : ℝ} (hα : 1 < α) (φ : ℝ) (m : ℤ) :
    antiConeOrder α φ m ^ 2 = effectiveAngMomSq α φ m :=
  Real.sq_sqrt (effectiveAngMomSq_pos_of_one_lt hα φ m).le

theorem abs_antiConeOrder_lt_one_iff {α : ℝ} (hα : 1 < α) (φ : ℝ) (m : ℤ) :
    |antiConeOrder α φ m| < 1 ↔ effectiveAngMomSq α φ m < 1 := by
  rw [antiConeOrder_def, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hnn : 0 ≤ effectiveAngMomSq α φ m := (effectiveAngMomSq_pos_of_one_lt hα φ m).le
  exact ⟨fun h ↦ by linarith [pow_lt_one₀ (Real.sqrt_nonneg _) h two_ne_zero, Real.sq_sqrt hnn],
    fun h ↦ by simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt hnn h⟩

/-- Analytic continuation of `K_ν(z)` via the connection formula Eq. (44) (`:660-663`). -/
def antiConeAnalyticK (ν z : ℂ) : ℂ :=
  ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) *
    (Complex.besselI (-ν) z - Complex.besselI ν z)

theorem antiConeAnalyticK_def (ν z : ℂ) :
    antiConeAnalyticK ν z =
      ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν))) *
        (Complex.besselI (-ν) z - Complex.besselI ν z) := by rfl

theorem antiConeAnalyticK_eq_besselK {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {z : ℂ}
    (hz : 0 < z.re) :
    antiConeAnalyticK (ν : ℂ) z = Complex.besselK ν z := by
  have hsin : Real.sin (Real.pi * ν) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0)
      (by nlinarith [Real.pi_pos])).ne'
  exact (Complex.besselK_eq_pi_div_two_mul_sin hsin hz).symm

private lemma besselI_neg_of_im_neg (μ : ℂ) {w : ℂ} (hw : w.im < 0) :
    Complex.besselI μ (-w) =
      Complex.exp (Complex.I * (Real.pi : ℂ) * μ) * Complex.besselI μ w := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 two_ne_zero
  have hneg2 : (-w) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hw0) two_ne_zero
  have harg_gt : -Real.pi < (w / 2).arg := Complex.neg_pi_lt_arg (w / 2)
  have harg_lt : (w / 2).arg < 0 :=
    Complex.arg_neg_iff.mpr
      (by simpa [Complex.div_ofNat_im] using div_neg_of_neg_of_pos hw zero_lt_two)
  have him_eq : (Complex.log (w / 2) + Complex.I * (Real.pi : ℂ)).im =
      (w / 2).arg + Real.pi := by
    simp [Complex.log_im]
  have hlog : Complex.log ((-w) / 2) = Complex.log (w / 2) + Complex.I * (Real.pi : ℂ) := by
    rw [show (-w) / 2 = -(w / 2) by ring]
    conv_lhs =>
      rw [show -(w / 2) = Complex.exp (Complex.log (w / 2) + Complex.I * (Real.pi : ℂ)) by
        rw [Complex.exp_add, Complex.exp_log hw2,
          show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
          Complex.exp_pi_mul_I]; ring]
    exact Complex.log_exp (by rw [him_eq]; linarith) (by rw [him_eq]; linarith)
  rw [Complex.besselI_def, Complex.besselI_def, show (-w / 2) ^ 2 = (w / 2) ^ 2 by ring,
    Complex.cpow_def_of_ne_zero hneg2, Complex.cpow_def_of_ne_zero hw2, hlog,
    add_mul, Complex.exp_add]
  ring_nf

/-- **Erratum 5.1a (`:607`)**: choosing `Im √(±i) > 0` selects `β = -exp(-i π / 4)` for `√(-i)`,
which has `Re(β) = -√2 / 2 < 0`, fails `Complex.BesselKIntegrable` everywhere on `(0, ∞)`, and
its analytic continuation `antiConeAnalyticK ν (β r)` diverges exponentially so it is NOT in
`L²((0, ∞), r dr)`. The true `L²` roots satisfy `Re(β) > 0`, i.e. `exp(∓ i π / 4)`. -/
theorem erratum_line607_sqrt_im_pos_non_L2 {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    (∀ β : ℂ, β ^ 2 = -Complex.I → 0 < β.im →
      β = -antiConeDeficiencyRayPlus ∧
        β.re = -(Real.sqrt 2 / 2) ∧
        β.re < 0 ∧
        (∀ r : ℝ, 0 < r → ¬ Complex.BesselKIntegrable ν (β * (r : ℂ))) ∧
        ¬ IntegrableOn (fun r : ℝ ↦ r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2)
            (Set.Ioi 0)) ∧
    (∀ β : ℂ, β ^ 2 = -Complex.I ∧ 0 < β.re ↔ β = antiConeDeficiencyRayPlus) ∧
    (∀ β : ℂ, β ^ 2 = Complex.I ∧ 0 < β.re ↔ β = antiConeDeficiencyRayMinus) := by
  have hplus_re : antiConeDeficiencyRayPlus.re = Real.sqrt 2 / 2 := by
    rw [antiConeDeficiencyRayPlus_def,
      show -Complex.I * (Real.pi : ℂ) / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four]
  have hplus_im : antiConeDeficiencyRayPlus.im = -(Real.sqrt 2 / 2) := by
    rw [antiConeDeficiencyRayPlus_def,
      show -Complex.I * (Real.pi : ℂ) / 4 = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four]
  have hminus_re : antiConeDeficiencyRayMinus.re = Real.sqrt 2 / 2 := by
    rw [antiConeDeficiencyRayMinus_def,
      show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  refine ⟨?_, ?_, ?_⟩
  · intro β hβsq hβim
    have hsq_eq : β ^ 2 = antiConeDeficiencyRayPlus ^ 2 :=
      hβsq.trans antiConeDeficiencyRayPlus_prop.2.symm
    have hβ_eq : β = -antiConeDeficiencyRayPlus := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with rfl | hneg
      · exfalso; linarith [hplus_im, Real.sqrt_pos.mpr two_pos]
      · exact hneg
    have hre : β.re = -(Real.sqrt 2 / 2) := by rw [hβ_eq, Complex.neg_re, hplus_re]
    have hre_neg : β.re < 0 := by rw [hre]; exact neg_neg_of_pos (by positivity)
    have hnot_int : ∀ r : ℝ, 0 < r → ¬ Complex.BesselKIntegrable ν (β * (r : ℂ)) := by
      intro r hr hbi
      have hpos := Complex.besselKIntegrable_iff.mp hbi
      have hre_mul : (β * (r : ℂ)).re = β.re * r := by simp
      rw [hre_mul] at hpos; nlinarith
    have hnot_L2 : ¬ IntegrableOn
        (fun r : ℝ ↦ r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2) (Set.Ioi 0) := by
      intro hint
      set w : ℂ := antiConeDeficiencyRayPlus
      have hw_re : 0 < w.re := antiConeDeficiencyRayPlus_prop.1
      have hw_im : w.im < 0 := by rw [hplus_im]; exact neg_neg_of_pos (by positivity)
      have hsin_ne : Complex.sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0)
          (by nlinarith [Real.pi_pos])).ne'
      have hexp_lim :
          Tendsto (fun r : ℝ ↦
              ((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
                Complex.exp (-((r : ℂ) * w)) * antiConeAnalyticK (ν : ℂ) (β * (r : ℂ)))
            atTop (𝓝 (-Complex.I * (Real.pi : ℂ))) := by
        have hI1 := Complex.tendsto_cpow_half_mul_cexp_neg_mul_besselI_complex (-(ν : ℂ)) hw_re
        have hI2 := Complex.tendsto_cpow_half_mul_cexp_neg_mul_besselI_complex (ν : ℂ) hw_re
        set C : ℂ := (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (ν : ℂ)))
        have hcomb := ((hI1.const_mul (Complex.exp (Complex.I * (Real.pi : ℂ) * -(ν : ℂ)))).sub
          (hI2.const_mul (Complex.exp (Complex.I * (Real.pi : ℂ) * (ν : ℂ))))).const_mul C
        have hval : C * (Complex.exp (Complex.I * (Real.pi : ℂ) * -(ν : ℂ)) * 1 -
            Complex.exp (Complex.I * (Real.pi : ℂ) * (ν : ℂ)) * 1) =
            -Complex.I * (Real.pi : ℂ) := by
          have hsin_eq : Complex.exp (Complex.I * (Real.pi : ℂ) * -(ν : ℂ)) -
              Complex.exp (Complex.I * (Real.pi : ℂ) * (ν : ℂ)) =
              -2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (ν : ℂ)) := by
            rw [Complex.sin, show Complex.I * (Real.pi : ℂ) * -(ν : ℂ) =
                -((Real.pi : ℂ) * (ν : ℂ) * Complex.I) by ring,
              show Complex.I * (Real.pi : ℂ) * (ν : ℂ) =
                (Real.pi : ℂ) * (ν : ℂ) * Complex.I by ring]
            field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
          dsimp only [C]; rw [mul_one, mul_one, hsin_eq]; field_simp [hsin_ne]
        rw [hval] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have hwim_r : (w * (r : ℂ)).im < 0 := by
          simpa [Complex.mul_im] using mul_neg_of_neg_of_pos hw_im hr
        have hneg_wr : β * (r : ℂ) = -(w * (r : ℂ)) := by rw [hβ_eq]; ring
        rw [antiConeAnalyticK_def, hneg_wr, besselI_neg_of_im_neg (-(ν : ℂ)) hwim_r,
          besselI_neg_of_im_neg (ν : ℂ) hwim_r, mul_comm w (r : ℂ)]
        dsimp only [C]; ring
      have hnorm_lim :
          Tendsto (fun r : ℝ ↦
              ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
                Complex.exp (-((r : ℂ) * w)) * antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖)
            atTop (𝓝 Real.pi) := by
        simpa [Complex.norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos] using hexp_lim.norm
      have hev_big : ∀ᶠ r : ℝ in atTop,
          (Real.pi / 2 : ℝ) ≤
            ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
              Complex.exp (-((r : ℂ) * w)) * antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ :=
        hnorm_lim.eventually (le_mem_nhds (show (Real.pi / 2 : ℝ) < Real.pi by
          linarith [Real.pi_pos]))
      have hw_norm : ‖w‖ = 1 := by
        have hw_eq : w = Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
          dsimp only [w]; rw [antiConeDeficiencyRayPlus_def]; congr 1; push_cast; ring
        rw [hw_eq, Complex.norm_exp_ofReal_mul_I]
      have hev_lb : ∀ᶠ r : ℝ in atTop,
          (1 : ℝ) ≤ r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2 := by
        have ht : Tendsto (fun r : ℝ ↦ Real.exp (w.re * r) / (w.re * r)) atTop atTop :=
          ((Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.const_mul_atTop hw_re)).congr
            fun r ↦ by simp
        have hexp_big : ∀ᶠ r : ℝ in atTop,
            8 * Real.pi * r ≤ Real.pi ^ 2 * Real.exp (2 * w.re * r) := by
          filter_upwards [ht.eventually_ge_atTop (8 / w.re),
            eventually_gt_atTop (1 : ℝ)] with r hr_exp hr1
          have h1 : 8 * r ≤ Real.exp (w.re * r) := by
            calc 8 * r = 8 / w.re * (w.re * r) := by field_simp [hw_re.ne']
              _ ≤ Real.exp (w.re * r) :=
                (le_div_iff₀ (mul_pos hw_re (zero_lt_one.trans hr1))).mp hr_exp
          have h2 : Real.exp (2 * w.re * r) = Real.exp (w.re * r) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          have h1_sq : (8 * r) ^ 2 ≤ Real.exp (w.re * r) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          have h3 : 8 * Real.pi * r ≤ Real.pi ^ 2 * (8 * r) ^ 2 := by
            have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
            have hr2 : r ≤ r ^ 2 := by nlinarith
            calc 8 * Real.pi * r ≤ 8 * Real.pi * r ^ 2 := by gcongr
              _ ≤ Real.pi ^ 2 * (8 * r) ^ 2 := by
                nlinarith [mul_pos (by linarith : 0 < 8 * Real.pi - 1) Real.pi_pos, sq_nonneg r]
          have h4 : Real.pi ^ 2 * (8 * r) ^ 2 ≤ Real.pi ^ 2 * Real.exp (w.re * r) ^ 2 :=
            mul_le_mul_of_nonneg_left h1_sq (sq_nonneg Real.pi)
          rw [h2]; exact h3.trans h4
        filter_upwards [hev_big, hexp_big, eventually_gt_atTop (1 : ℝ)] with r hr_b hr_e hr1
        have hr0 : 0 < r := zero_lt_one.trans hr1
        have hz_ne : (2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ≠ 0 := by
          have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
          exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hw0)
        have hpref : ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * w)) ^ ((1 / 2 : ℝ) : ℂ)) *
            Complex.exp (-((r : ℂ) * w))‖ =
            Real.sqrt (2 * Real.pi * r) * Real.exp (-w.re * r) := by
          rw [Complex.norm_mul, Complex.norm_exp, Complex.norm_cpow_of_ne_zero hz_ne]
          simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one,
            Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, abs_of_pos hr0, hw_norm, mul_one, Complex.neg_re,
            Complex.mul_re, zero_mul, sub_zero, ← Real.sqrt_eq_rpow]
          rw [mul_comm r w.re, ← neg_mul]
        rw [Complex.norm_mul, hpref] at hr_b
        have hsq := pow_le_pow_left₀ (by positivity) hr_b 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul] at hsq
        have hexp1 : Real.exp (2 * -(w.re * r)) * Real.exp (2 * w.re * r) = 1 := by
          rw [← Real.exp_add, show (2 : ℝ) * -(w.re * r) + 2 * w.re * r = 0 by ring,
            Real.exp_zero]
        have hdiv_sq : (Real.pi ^ 2 / 4) * Real.exp (2 * w.re * r) ≤
            2 * Real.pi * r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (2 * w.re * r)).le
          calc (Real.pi ^ 2 / 4) * Real.exp (2 * w.re * r)
              = (Real.pi / 2) ^ 2 * Real.exp (2 * w.re * r) := by ring
            _ ≤ (2 * Real.pi * r * Real.exp (2 * -(w.re * r)) *
                  ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2) *
                  Real.exp (2 * w.re * r) := by
                simpa [mul_comm, mul_assoc, mul_left_comm] using hmul
            _ = 2 * Real.pi * r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2 := by
                linear_combination 2 * Real.pi * r *
                  ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2 * hexp1
        have hmul_le : 2 * Real.pi * r ≤
            2 * Real.pi * r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2 := by
          linarith
        have hnorm_ge : 1 ≤ ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2 :=
          le_of_mul_le_mul_left (by simpa only [mul_one] using hmul_le) (by positivity)
        nlinarith [sq_nonneg ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖]
      obtain ⟨R, hR⟩ := eventually_atTop.mp hev_lb
      let R0 : ℝ := max R 1
      have hsubIoi : Set.Ioi R0 ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦
        lt_of_le_of_lt (zero_le_one.trans (le_max_right R 1)) hr
      have hint_R0 : IntegrableOn
          (fun r : ℝ ↦ r * ‖antiConeAnalyticK (ν : ℂ) (β * (r : ℂ))‖ ^ 2) (Set.Ioi R0) :=
        hint.mono_set hsubIoi
      have hnot_int_const : ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi R0) := by
        rw [MeasureTheory.integrableOn_const_iff]; simp
      exact hnot_int_const (hint_R0.mono' aestronglyMeasurable_const
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : R0 < r)
            rw [norm_one]; exact hR r ((le_max_left R 1).trans hr.le)))
    exact ⟨hβ_eq, hre, hre_neg, hnot_int, hnot_L2⟩
  · intro β
    constructor
    · rintro ⟨hsq, hre⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (hsq.trans antiConeDeficiencyRayPlus_prop.2.symm) with rfl | hneg
      · rfl
      · exfalso; rw [hneg, Complex.neg_re, hplus_re] at hre
        linarith [Real.sqrt_pos.mpr two_pos]
    · rintro rfl; exact ⟨antiConeDeficiencyRayPlus_prop.2, antiConeDeficiencyRayPlus_prop.1⟩
  · intro β
    constructor
    · rintro ⟨hsq, hre⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (hsq.trans antiConeDeficiencyRayMinus_prop.2.symm) with rfl | hneg
      · rfl
      · exfalso; rw [hneg, Complex.neg_re, hminus_re] at hre
        linarith [Real.sqrt_pos.mpr two_pos]
    · rintro rfl; exact ⟨antiConeDeficiencyRayMinus_prop.2, antiConeDeficiencyRayMinus_prop.1⟩

/-- Positive deficiency mode `f_+ = K_{|λ|}(e^{-i π / 4} r)` on the anti-cone (`|λ| < 1`). -/
def antiConeModePlus (α φ : ℝ) (m : ℤ) (hα : 1 < α)
    (hlam : effectiveAngMomSq α φ m < 1) : Lp ℂ 2 radialWeightMeasure :=
  radialBesselMode (antiConeOrder α φ m)
    ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
    antiConeDeficiencyRayPlus_prop.1

/-- Negative deficiency mode `f_- = K_{|λ|}(e^{i π / 4} r)` on the anti-cone (`|λ| < 1`). -/
def antiConeModeMinus (α φ : ℝ) (m : ℤ) (hα : 1 < α)
    (hlam : effectiveAngMomSq α φ m < 1) : Lp ℂ 2 radialWeightMeasure :=
  radialBesselMode (antiConeOrder α φ m)
    ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
    antiConeDeficiencyRayMinus_prop.1

/-- Deficiency indices `(n_+, n_-) = (1, 1)` on the anti-cone when `0 < λ² < 1`. -/
theorem antiCone_deficiencyIndices_eq_one {α φ : ℝ} (hα : 1 < α) (m : ℤ)
    (hlam : effectiveAngMomSq α φ m < 1) :
    (radialBesselPreOp (effectiveAngMomSq α φ m)).deficiencyIndexPlus = 1 ∧
      (radialBesselPreOp (effectiveAngMomSq α φ m)).deficiencyIndexMinus = 1 := by
  have hν : |antiConeOrder α φ m| < 1 := (abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam
  have hsq : antiConeOrder α φ m ^ 2 = effectiveAngMomSq α φ m := antiConeOrder_sq hα φ m
  refine ⟨?_, ?_⟩
  · simpa [hsq] using deficiencyIndexPlus_radialBesselPreOp_sq hν
  · simpa [hsq] using deficiencyIndexMinus_radialBesselPreOp_sq hν

/-- One-parameter self-adjoint extension `h_{0, ϱ}` on the anti-cone (`1 < α`, `λ² < 1`). -/
def antiConeSelfAdjointExt (α φ : ℝ) (m : ℤ) (hα : 1 < α)
    (hlam : effectiveAngMomSq α φ m < 1) (ρ : ℝ) :
    Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure :=
  radialBesselSelfAdjointExt (antiConeOrder α φ m)
    ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam) ρ

theorem isSelfAdjoint_antiConeSelfAdjointExt {α φ : ℝ} (hα : 1 < α) (m : ℤ)
    (hlam : effectiveAngMomSq α φ m < 1) (ρ : ℝ) :
    IsSelfAdjoint (antiConeSelfAdjointExt α φ m hα hlam ρ) :=
  isSelfAdjoint_radialBesselSelfAdjointExt (antiConeOrder α φ m)
    ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam) ρ

/-- Domain decomposition Eq. (38) (`:613-616`):
`f_ϱ(r) = f_m(r) + C [K_{|λ|}(e^{-i π / 4} r) + e^{i ϱ} K_{|λ|}(e^{i π / 4} r)]`. -/
theorem mem_antiConeSelfAdjointExt_domain_iff {α φ : ℝ} (hα : 1 < α) (m : ℤ)
    (hlam : effectiveAngMomSq α φ m < 1) (ρ : ℝ) (u : Lp ℂ 2 radialWeightMeasure) :
    u ∈ (antiConeSelfAdjointExt α φ m hα hlam ρ).domain ↔
      ∃ f₀ ∈ (radialBesselPreOp (antiConeOrder α φ m ^ 2)).closure.domain, ∃ c : ℂ,
        u = f₀ + c • (antiConeModePlus α φ m hα hlam +
          Complex.exp (Complex.I * (ρ : ℂ)) • antiConeModeMinus α φ m hα hlam) :=
  mem_radialBesselSelfAdjointExt_domain_iff (antiConeOrder α φ m)
    ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam) ρ u

theorem existsUnique_Ico_exp_I_mul_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃! ρ : ℝ, ρ ∈ Set.Ico 0 (2 * Real.pi) ∧ Complex.exp (Complex.I * (ρ : ℂ)) = ζ := by
  let θ : ℝ := if 0 ≤ ζ.arg then ζ.arg else ζ.arg + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp only [θ]
    split_ifs with h
    · exact ⟨h, (Complex.arg_le_pi ζ).trans_lt (by linarith [Real.pi_pos])⟩
    · refine ⟨by linarith [Complex.neg_pi_lt_arg ζ], by linarith⟩
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = ζ := by
    have hnorm := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ, Complex.ofReal_one, one_mul] at hnorm
    dsimp only [θ]
    split_ifs with h
    · simpa [mul_comm] using hnorm
    · push_cast
      rw [mul_add, Complex.exp_add, show Complex.I * (2 * (Real.pi : ℂ)) =
          (2 * (Real.pi : ℂ)) * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]
      simpa [mul_comm] using hnorm
  refine ⟨θ, ⟨hθ_mem, hexp⟩, ?_⟩
  rintro ρ ⟨hρ_mem, hρ_exp⟩
  have hdiff := (Complex.exp_eq_exp_iff_exists_int).mp (hρ_exp.trans hexp.symm)
  obtain ⟨k, hk⟩ := hdiff
  have him : ρ - θ = (k : ℝ) * (2 * Real.pi) := by
    have hk_im := congrArg Complex.im hk
    have h1 : (Complex.I * (ρ : ℂ)).im = ρ := by simp
    have h2 : (Complex.I * (θ : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        θ + (k : ℝ) * (2 * Real.pi) := by
      simp [mul_assoc]
    rw [h1, h2] at hk_im
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |(k : ℝ) * (2 * Real.pi)| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have h3 : |ρ - θ| < 2 * Real.pi := abs_sub_lt_iff.mpr
      ⟨by linarith [hρ_mem.2, hθ_mem.1], by linarith [hθ_mem.2, hρ_mem.1]⟩
    rw [him, h2] at h3
    nlinarith [Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at him
  exact him

/-- **Exhaustiveness**: every self-adjoint extension `A` of
`radialBesselPreOp (effectiveAngMomSq α φ m)` (when `1 < α`, `effectiveAngMomSq α φ m < 1`) equals
`antiConeSelfAdjointExt α φ m hα hlam ρ` for a unique `ρ ∈ [0, 2π)`. -/
theorem antiCone_selfAdjointExt_exhaustive {α φ : ℝ} (hα : 1 < α) (m : ℤ)
    (hlam : effectiveAngMomSq α φ m < 1)
    {A : Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure}
    (hTA : radialBesselPreOp (effectiveAngMomSq α φ m) ≤ A) (hA : IsSelfAdjoint A) :
    ∃! ρ : ℝ, ρ ∈ Set.Ico 0 (2 * Real.pi) ∧ antiConeSelfAdjointExt α φ m hα hlam ρ = A := by
  set ν : ℝ := antiConeOrder α φ m
  have hν : |ν| < 1 := (abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam
  have hsq : ν ^ 2 = effectiveAngMomSq α φ m := antiConeOrder_sq hα φ m
  rw [← hsq] at hTA
  have hnorm : ‖radialBesselMode ν hν antiConeDeficiencyRayPlus_prop.1‖ =
      ‖radialBesselMode ν hν antiConeDeficiencyRayMinus_prop.1‖ := by
    have h := (norm_radialBesselMode_conj ν hν antiConeDeficiencyRayPlus_prop.1).symm
    have hconj : antiConeDeficiencyRayMinus = starRingEnd ℂ antiConeDeficiencyRayPlus := by
      rw [antiConeDeficiencyRayMinus_def, antiConeDeficiencyRayPlus_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    have heq : radialBesselMode ν hν
          (show 0 < (starRingEnd ℂ antiConeDeficiencyRayPlus).re by
            simpa using antiConeDeficiencyRayPlus_prop.1) =
        radialBesselMode ν hν antiConeDeficiencyRayMinus_prop.1 := by
      simp_rw [← hconj]
    rwa [heq] at h
  obtain ⟨ζ, ⟨hζ_norm, hζ_eq⟩, hζ_uniq⟩ := LinearPMap.eq_neumannExtension_of_isSelfAdjoint
    (radialBesselPreOp_denseDomain _) (radialBesselPreOp_isFormalAdjoint _)
    (deficiencyPlus_radialBesselPreOp_sq hν) (deficiencyMinus_radialBesselPreOp_sq hν)
    (radialBesselMode_ne_zero ν hν antiConeDeficiencyRayPlus_prop.1) hnorm hTA hA
  obtain ⟨ρ, ⟨hρ_mem, hρ_exp⟩, hρ_uniq⟩ := existsUnique_Ico_exp_I_mul_eq hζ_norm
  refine ⟨ρ, ⟨hρ_mem, ?_⟩, ?_⟩
  · change radialBesselSelfAdjointExt ν hν ρ = A
    rw [radialBesselSelfAdjointExt_def]
    simpa [antiConeDeficiencyRayPlus_def, antiConeDeficiencyRayMinus_def, hρ_exp] using hζ_eq
  · rintro ρ' ⟨hρ'_mem, hρ'_eq⟩
    have hζ'_norm : ‖Complex.exp (Complex.I * (ρ' : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hζ'_eq : Complex.exp (Complex.I * (ρ' : ℂ)) = ζ := by
      apply hζ_uniq (Complex.exp (Complex.I * (ρ' : ℂ))) ⟨hζ'_norm, ?_⟩
      rw [← radialBesselSelfAdjointExt_def]
      exact hρ'_eq
    exact hρ_uniq ρ' ⟨hρ'_mem, hζ'_eq⟩

/-! ## Section 3: Delta-Shell Matching, Asymptotics, and Bound-State Spectrum (`:623-750`) -/

/-- Connection formula Eq. (44) (`:660-663`) for `0 < ν < 1` and `0 < z.re`. -/
theorem besselK_connection_formula {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {z : ℂ} (hz : 0 < z.re) :
    Complex.besselK ν z =
      ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (ν : ℂ)))) *
        (Complex.besselI (-(ν : ℂ)) z - Complex.besselI (ν : ℂ) z) :=
  (antiConeAnalyticK_eq_besselK hν0 hν1 hz).symm

/-- Power series Eq. (45) (`:665-668`) for `Complex.besselI`. -/
theorem besselI_series (ν z : ℂ) :
    HasSum (fun j : ℕ ↦ (z / 2) ^ (2 * (j : ℂ) + ν) /
      (j.factorial * Complex.Gamma (j + ν + 1))) (Complex.besselI ν z) :=
  Complex.hasSum_besselI ν z

/-- Two-term small-argument approximation Eq. (46) (`:671-675`) of
`r ↦ Complex.besselK ν (β * r)`. -/
def besselKLeadApprox (ν : ℝ) (β : ℂ) (r : ℝ) : ℂ :=
  Complex.besselKLeadNegCoeff ν β * (r : ℂ) ^ (-(ν : ℂ)) +
    Complex.besselKLeadPosCoeff ν β * (r : ℂ) ^ (ν : ℂ)

theorem besselKLeadApprox_def (ν : ℝ) (β : ℂ) (r : ℝ) :
    besselKLeadApprox ν β r =
      Complex.besselKLeadNegCoeff ν β * (r : ℂ) ^ (-(ν : ℂ)) +
        Complex.besselKLeadPosCoeff ν β * (r : ℂ) ^ (ν : ℂ) := by rfl

theorem besselK_sub_leadApprox_isBigO {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {β : ℂ}
    (hβ : 0 < β.re) :
    (fun r : ℝ ↦ Complex.besselK ν (β * (r : ℂ)) - besselKLeadApprox ν β r)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν)) := by
  refine (Complex.isBigO_besselKRemainder_nhdsGT_zero hν0 hν1 hβ).congr'
    (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [besselKLeadApprox_def, Complex.besselKRemainder_def]; ring

theorem mul_deriv_besselK_sub_leadApprox_isBigO {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {β : ℂ} (hβ : 0 < β.re) :
    (fun r : ℝ ↦ (r : ℂ) * deriv (fun s : ℝ ↦ Complex.besselK ν (β * (s : ℂ))) r -
        (r : ℂ) * deriv (besselKLeadApprox ν β) r)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 - ν)) := by
  refine (Complex.isBigO_mul_deriv_besselKRemainder_nhdsGT_zero hν0 hν1 hβ).congr'
    (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hb_diff : DifferentiableAt ℝ (fun s : ℝ ↦ Complex.besselK ν (β * (s : ℂ))) r :=
    (Complex.hasDerivAt_besselK_mul ν hβ hr).differentiableAt
  have hd_neg : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) ^ (-(ν : ℂ))) r :=
    (((hasDerivAt_id (r : ℂ)).cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal).differentiableAt
  have hd_pos : DifferentiableAt ℝ (fun s : ℝ ↦ (s : ℂ) ^ (ν : ℂ)) r :=
    (((hasDerivAt_id (r : ℂ)).cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal).differentiableAt
  have hl_diff : DifferentiableAt ℝ (besselKLeadApprox ν β) r :=
    (hd_neg.const_mul _).add (hd_pos.const_mul _)
  have hrem_eq : Complex.besselKRemainder ν β =
      (fun s : ℝ ↦ Complex.besselK ν (β * (s : ℂ))) - besselKLeadApprox ν β := by
    ext s; simp only [Pi.sub_apply, Complex.besselKRemainder_def, besselKLeadApprox_def]; ring
  dsimp only; rw [hrem_eq, deriv_sub hb_diff hl_diff, mul_sub]

/-- Exact delta-shell logarithmic-derivative jump identity for `-(r f')' + (λ² / r) f +
((1 - α) / α) δ(r - a) f = 0`:
if the jump condition `-[r f'(r)]_{a^-}^{a^+} + ((1 - α)/α) f(a) = 0` holds with `f(a) ≠ 0`, then
`a f'_+(a) / f(a) - a f'_-(a) / f(a) = (1 - α) / α` (flat-core regularization sets
`f'_-(a) = 0`, yielding Eq. (43)). -/
theorem deltaShell_jump_logDeriv {α a : ℝ} (fa fp_minus fp_plus : ℂ) (hfa : fa ≠ 0)
    (hjump : -(a : ℂ) * (fp_plus - fp_minus) + (deltaCoupling α : ℂ) * fa = 0) :
    (a : ℂ) * fp_plus / fa - (a : ℂ) * fp_minus / fa = (deltaCoupling α : ℂ) := by
  have hdiff : (a : ℂ) * fp_plus - (a : ℂ) * fp_minus = (deltaCoupling α : ℂ) * fa := by
    linear_combination -hjump
  rw [← sub_div, hdiff, mul_div_cancel_right₀ _ hfa]

/-- Explicit `Θ_ϱ(r)` function from `:684-690`. -/
def antiConeAsympTheta (ν ρ r : ℝ) : ℂ :=
  ((antiConeDeficiencyRayPlus * (r : ℂ)) ^ (-(ν : ℂ)) /
      ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))) -
    (antiConeDeficiencyRayPlus * (r : ℂ)) ^ (ν : ℂ) /
      ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ)))) +
  Complex.exp (Complex.I * (ρ : ℂ)) *
    ((antiConeDeficiencyRayMinus * (r : ℂ)) ^ (-(ν : ℂ)) /
        ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))) -
      (antiConeDeficiencyRayMinus * (r : ℂ)) ^ (ν : ℂ) /
        ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ))))

theorem antiConeAsympTheta_def (ν ρ r : ℝ) :
    antiConeAsympTheta ν ρ r =
      ((antiConeDeficiencyRayPlus * (r : ℂ)) ^ (-(ν : ℂ)) /
          ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))) -
        (antiConeDeficiencyRayPlus * (r : ℂ)) ^ (ν : ℂ) /
          ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ)))) +
      Complex.exp (Complex.I * (ρ : ℂ)) *
        ((antiConeDeficiencyRayMinus * (r : ℂ)) ^ (-(ν : ℂ)) /
            ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))) -
          (antiConeDeficiencyRayMinus * (r : ℂ)) ^ (ν : ℂ) /
            ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ)))) := by
  rfl

private lemma cpow_mul_ofReal_pos {w : ℂ} (hw : 0 < w.re) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw0 hrC), Complex.cpow_def_of_ne_zero hw0,
    Complex.cpow_def_of_ne_zero hrC, Complex.log_mul_ofReal r hr w hw0, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add, mul_comm]

private lemma cpow_div_two_of_re_pos {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    (w / 2) ^ s = w ^ s / (2 : ℂ) ^ s := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 two_ne_zero
  have h2_0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hlog : Complex.log (w / 2) = Complex.log w - Complex.log (2 : ℂ) := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, mul_comm,
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2⁻¹) hw0, Real.log_inv,
      Complex.ofReal_neg, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
    ring
  rw [Complex.cpow_def_of_ne_zero hw2, Complex.cpow_def_of_ne_zero hw0,
    Complex.cpow_def_of_ne_zero h2_0, hlog, sub_mul, Complex.exp_sub]

/-- Relation between the combined leading approximation of
`K_ν(e^{-iπ/4} r) + e^{iρ} K_ν(e^{iπ/4} r)` and `antiConeAsympTheta ν ρ r` (Eqs. (47)–(48),
`:677-691`). -/
theorem antiConeAsympTheta_eq_lead (ν ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    besselKLeadApprox ν antiConeDeficiencyRayPlus r +
        Complex.exp (Complex.I * (ρ : ℂ)) * besselKLeadApprox ν antiConeDeficiencyRayMinus r =
      ((Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (ν : ℂ)))) *
        antiConeAsympTheta ν ρ r := by
  simp only [besselKLeadApprox_def, Complex.besselKLeadNegCoeff_def,
    Complex.besselKLeadPosCoeff_def, antiConeAsympTheta_def,
    cpow_mul_ofReal_pos antiConeDeficiencyRayPlus_prop.1 hr,
    cpow_mul_ofReal_pos antiConeDeficiencyRayMinus_prop.1 hr,
    cpow_div_two_of_re_pos antiConeDeficiencyRayPlus_prop.1,
    cpow_div_two_of_re_pos antiConeDeficiencyRayMinus_prop.1]; ring

/-- Repaired dimensionless logarithmic derivative `r * Θ_ϱ'(r) / Θ_ϱ(r)` of Eqs. (47) and (49)
(retaining the `r` factor omitted on `:680, :695`). -/
theorem mul_deriv_antiConeAsympTheta (ν ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * deriv (antiConeAsympTheta ν ρ) r =
      -(ν : ℂ) *
          ((antiConeDeficiencyRayPlus * (r : ℂ)) ^ (-(ν : ℂ)) /
              ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))) +
            Complex.exp (Complex.I * (ρ : ℂ)) *
              ((antiConeDeficiencyRayMinus * (r : ℂ)) ^ (-(ν : ℂ)) /
                ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))))) -
        (ν : ℂ) *
          ((antiConeDeficiencyRayPlus * (r : ℂ)) ^ (ν : ℂ) /
              ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ))) +
            Complex.exp (Complex.I * (ρ : ℂ)) *
              ((antiConeDeficiencyRayMinus * (r : ℂ)) ^ (ν : ℂ) /
                ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ))))) := by
  let cNeg : ℂ :=
    antiConeDeficiencyRayPlus ^ (-(ν : ℂ)) /
        ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))) +
      Complex.exp (Complex.I * (ρ : ℂ)) *
        (antiConeDeficiencyRayMinus ^ (-(ν : ℂ)) /
          ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ))))
  let cPos : ℂ :=
    antiConeDeficiencyRayPlus ^ (ν : ℂ) /
        ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ))) +
      Complex.exp (Complex.I * (ρ : ℂ)) *
        (antiConeDeficiencyRayMinus ^ (ν : ℂ) /
          ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ))))
  have hev : (fun s : ℝ ↦ cNeg * (s : ℂ) ^ (-(ν : ℂ))) -
      (fun s : ℝ ↦ cPos * (s : ℂ) ^ (ν : ℂ)) =ᶠ[𝓝 r] antiConeAsympTheta ν ρ := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    simp only [Pi.sub_apply, antiConeAsympTheta_def,
      cpow_mul_ofReal_pos antiConeDeficiencyRayPlus_prop.1 hs,
      cpow_mul_ofReal_pos antiConeDeficiencyRayMinus_prop.1 hs, cNeg, cPos]; ring
  have hd_neg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-(ν : ℂ)))
      (-(ν : ℂ) * (r : ℂ) ^ (-(ν : ℂ) - 1)) r := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (r : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
  have hd_pos : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (ν : ℂ))
      ((ν : ℂ) * (r : ℂ) ^ ((ν : ℂ) - 1)) r := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (r : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
  have hderiv := (((hd_neg.const_mul cNeg).sub (hd_pos.const_mul cPos)).congr_of_eventuallyEq
    hev.symm).deriv
  rw [hderiv]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpow_neg : (r : ℂ) * (r : ℂ) ^ (-(ν : ℂ) - 1) = (r : ℂ) ^ (-(ν : ℂ)) := by
    calc (r : ℂ) * (r : ℂ) ^ (-(ν : ℂ) - 1)
        = (r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (-(ν : ℂ) - 1) := by rw [Complex.cpow_one]
      _ = (r : ℂ) ^ ((1 : ℂ) + (-(ν : ℂ) - 1)) := (Complex.cpow_add _ _ hr0).symm
      _ = (r : ℂ) ^ (-(ν : ℂ)) := by congr 1; ring
  have hpow_pos : (r : ℂ) * (r : ℂ) ^ ((ν : ℂ) - 1) = (r : ℂ) ^ (ν : ℂ) := by
    calc (r : ℂ) * (r : ℂ) ^ ((ν : ℂ) - 1)
        = (r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ ((ν : ℂ) - 1) := by rw [Complex.cpow_one]
      _ = (r : ℂ) ^ ((1 : ℂ) + ((ν : ℂ) - 1)) := (Complex.cpow_add _ _ hr0).symm
      _ = (r : ℂ) ^ (ν : ℂ) := by congr 1; ring
  simp only [cNeg, cPos, cpow_mul_ofReal_pos antiConeDeficiencyRayPlus_prop.1 hr,
    cpow_mul_ofReal_pos antiConeDeficiencyRayMinus_prop.1 hr]
  calc (r : ℂ) * (cNeg * (-(ν : ℂ) * (r : ℂ) ^ (-(ν : ℂ) - 1)) -
          cPos * ((ν : ℂ) * (r : ℂ) ^ ((ν : ℂ) - 1)))
      = -(ν : ℂ) * cNeg * ((r : ℂ) * (r : ℂ) ^ (-(ν : ℂ) - 1)) -
          (ν : ℂ) * cPos * ((r : ℂ) * (r : ℂ) ^ ((ν : ℂ) - 1)) := by ring
    _ = -(ν : ℂ) * cNeg * (r : ℂ) ^ (-(ν : ℂ)) - (ν : ℂ) * cPos * (r : ℂ) ^ (ν : ℂ) := by
          rw [hpow_neg, hpow_pos]
    _ = _ := by dsimp only [cNeg, cPos]; ring

/-- Bound-state wavefunction `f_ϱ(r) = K_{|λ|}(r √(-2 M E))` (Eq. (51), `:713-715`). -/
def antiConeBoundState (M E α φ : ℝ) (m : ℤ) (r : ℝ) : ℂ :=
  Complex.besselK (antiConeOrder α φ m) ((Real.sqrt (-2 * M * E) : ℂ) * (r : ℂ))

theorem antiConeBoundState_def (M E α φ : ℝ) (m : ℤ) (r : ℝ) :
    antiConeBoundState M E α φ m r =
      Complex.besselK (antiConeOrder α φ m) ((Real.sqrt (-2 * M * E) : ℂ) * (r : ℂ)) := by rfl

/-- `antiConeBoundState` satisfies the radial eigenvalue equation Eq. (50) (`:707-710`)
on `(0, ∞)` when `0 < M`, `E < 0`, and `1 < α`. -/
theorem antiConeBoundState_solves_ODE {M E α φ : ℝ} (hM : 0 < M) (hE : E < 0) (hα : 1 < α)
    (m : ℤ) {r : ℝ} (hr : 0 < r) :
    radialBesselDiffOp (effectiveAngMomSq α φ m) (antiConeBoundState M E α φ m) r =
      ((2 * M * E : ℝ) : ℂ) * antiConeBoundState M E α φ m r := by
  have hκ : 0 < Real.sqrt (-2 * M * E) := Real.sqrt_pos.mpr (by nlinarith)
  have hβ : 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re := by simpa using hκ
  have hode := Complex.radialBesselOp_besselK_mul (antiConeOrder α φ m) hβ hr
  have hν2 : ((antiConeOrder α φ m : ℂ) ^ 2) = (effectiveAngMomSq α φ m : ℂ) := by
    exact_mod_cast antiConeOrder_sq hα φ m
  have hκ2 : -(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2) = ((2 * M * E : ℝ) : ℂ) := by
    have hsq : Real.sqrt (-2 * M * E) ^ 2 = -2 * M * E := Real.sq_sqrt (by nlinarith)
    have : -((Real.sqrt (-2 * M * E) : ℂ) ^ 2) = -((-2 * M * E : ℝ) : ℂ) := by
      exact_mod_cast congrArg Neg.neg hsq
    rw [this]; push_cast; ring
  have hfn : antiConeBoundState M E α φ m =
      fun s : ℝ ↦ Complex.besselK (antiConeOrder α φ m)
        ((Real.sqrt (-2 * M * E) : ℂ) * (s : ℂ)) := by
    funext s; exact antiConeBoundState_def M E α φ m s
  rw [radialBesselDiffOp_apply, hfn, ← hν2, hode, hκ2]

/-- Weighted `L²((0, ∞), r dr)` criterion for `antiConeBoundState`. -/
theorem antiConeBoundState_mem_L2_iff {M E α φ : ℝ} (hM : 0 < M) (hE : E < 0) (hα : 1 < α)
    (m : ℤ) :
    IntegrableOn (fun r : ℝ ↦ r * ‖antiConeBoundState M E α φ m r‖ ^ 2) (Set.Ioi 0) ↔
      effectiveAngMomSq α φ m < 1 := by
  have hκ : 0 < Real.sqrt (-2 * M * E) := Real.sqrt_pos.mpr (by nlinarith)
  have hβ : 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re := by simpa using hκ
  have hfn : (fun r : ℝ ↦ r * ‖antiConeBoundState M E α φ m r‖ ^ 2) =
      fun r : ℝ ↦ r * ‖Complex.besselK (antiConeOrder α φ m)
        (((Real.sqrt (-2 * M * E) : ℝ) : ℂ) * (r : ℂ))‖ ^ 2 := by
    ext r; rw [antiConeBoundState_def]
  rw [hfn, Complex.integrableOn_mul_norm_besselK_sq_iff hβ, abs_antiConeOrder_lt_one_iff hα φ m]

theorem norm_deficiency_eq_of_real_adjoint_eigen
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    {u : T.closure†.domain} {u0 : T.closure.domain}
    {uP : T.closure.deficiencyPlus} {uM : T.closure.deficiencyMinus}
    (hdecomp : (u : H) = (u0 : H) + (uP : H) + (uM : H))
    {μ : ℝ} (heig : T.closure† u = (μ : ℂ) • (u : H)) :
    ‖(uP : H)‖ = ‖(uM : H)‖ := by
  have hd_cl : Dense (T.closure.domain : Set H) := LinearPMap.dense_closure_domain hd
  have hsym_cl : T.closure.IsFormalAdjoint T.closure := hsym.closure
  have hadj := LinearPMap.adjoint_apply_of_decomp hd_cl hsym_cl u u0 uP uM hdecomp
  have hg0P : T.closure.graphInner ⟨(u0 : H), (hsym_cl.le_adjoint hd_cl).1 u0.2⟩
      ⟨(uP : H), T.closure.deficiencyPlus_le_adjoint_domain uP.2⟩ = 0 :=
    LinearPMap.graphInner_eq_zero_of_mem_domain_mem_deficiencyPlus hd_cl hsym_cl u0.2 uP.2
  have hg0M : T.closure.graphInner ⟨(u0 : H), (hsym_cl.le_adjoint hd_cl).1 u0.2⟩
      ⟨(uM : H), T.closure.deficiencyMinus_le_adjoint_domain uM.2⟩ = 0 :=
    LinearPMap.graphInner_eq_zero_of_mem_domain_mem_deficiencyMinus hd_cl hsym_cl u0.2 uM.2
  have hT0 : T.closure† ⟨(u0 : H), (hsym_cl.le_adjoint hd_cl).1 u0.2⟩ = T.closure u0 :=
    ((hsym_cl.le_adjoint hd_cl).2 (x := u0)
      (y := ⟨(u0 : H), (hsym_cl.le_adjoint hd_cl).1 u0.2⟩) rfl).symm
  have hTP : T.closure† ⟨(uP : H), T.closure.deficiencyPlus_le_adjoint_domain uP.2⟩ =
      Complex.I • (uP : H) :=
    ((LinearPMap.mem_deficiencyPlus_iff T.closure _).mp uP.2).choose_spec
  have hTM : T.closure† ⟨(uM : H), T.closure.deficiencyMinus_le_adjoint_domain uM.2⟩ =
      (-Complex.I) • (uM : H) :=
    ((LinearPMap.mem_deficiencyMinus_iff T.closure _).mp uM.2).choose_spec
  rw [LinearPMap.graphInner_def, hT0, hTP] at hg0P
  rw [LinearPMap.graphInner_def, hT0, hTM] at hg0M
  have h0P : Complex.I * ⟪(u0 : H), (uP : H)⟫_ℂ - ⟪T.closure u0, (uP : H)⟫_ℂ = 0 := by
    have hmul := congrArg (Complex.I * ·) hg0P
    simp only [mul_add, inner_smul_right, mul_zero] at hmul
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at hmul
    linear_combination hmul
  have h0M : -Complex.I * ⟪(u0 : H), (uM : H)⟫_ℂ - ⟪T.closure u0, (uM : H)⟫_ℂ = 0 := by
    have hmul := congrArg (-Complex.I * ·) hg0M
    simp only [mul_add, inner_smul_right, mul_zero, ← mul_assoc] at hmul
    have hI : -Complex.I * -Complex.I = (-1 : ℂ) := by rw [neg_mul_neg, Complex.I_mul_I]
    rw [hI, neg_one_mul] at hmul
    linear_combination hmul
  have hP0 : -Complex.I * ⟪(uP : H), (u0 : H)⟫_ℂ - ⟪(uP : H), T.closure u0⟫_ℂ = 0 := by
    have hc := congrArg (starRingEnd ℂ) h0P
    simp only [map_sub, map_mul, Complex.conj_I, inner_conj_symm, map_zero] at hc
    exact hc
  have hM0 : Complex.I * ⟪(uM : H), (u0 : H)⟫_ℂ - ⟪(uM : H), T.closure u0⟫_ℂ = 0 := by
    have hc := congrArg (starRingEnd ℂ) h0M
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, neg_neg, inner_conj_symm, map_zero] at hc
    exact hc
  have hsym0 : ⟪T.closure u0, (u0 : H)⟫_ℂ = ⟪(u0 : H), T.closure u0⟫_ℂ := hsym_cl u0 u0
  have him_zero : ⟪(u : H), T.closure† u⟫_ℂ - ⟪T.closure† u, (u : H)⟫_ℂ = 0 := by
    rw [heig, inner_smul_right, inner_smul_left, Complex.conj_ofReal, sub_self]
  have hexp : ⟪(u : H), T.closure† u⟫_ℂ - ⟪T.closure† u, (u : H)⟫_ℂ =
      2 * Complex.I * (((‖(uP : H)‖ ^ 2 : ℝ) : ℂ) - ((‖(uM : H)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [hadj, hdecomp]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I, inner_self_eq_norm_sq_to_K,
      Complex.coe_algebraMap, Complex.ofReal_pow]
    linear_combination h0P + h0M - hP0 - hM0 - hsym0
  rw [him_zero] at hexp
  have hdiff : (((‖(uP : H)‖ ^ 2 - ‖(uM : H)‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    push_cast at hexp ⊢
    exact (mul_eq_zero.mp hexp.symm).resolve_left h2I
  have hsq_eq : ‖(uP : H)‖ ^ 2 = ‖(uM : H)‖ ^ 2 := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)
  nlinarith [norm_nonneg (uP : H), norm_nonneg (uM : H)]

private lemma lpmap_apply_eq_of_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S₁ S₂ : H →ₗ.[ℂ] H} (hS : S₁ = S₂) {x : S₁.domain} {y : S₂.domain} (hxy : (x : H) = y) :
    S₁ x = S₂ y := by
  subst hS; congr 1; exact Subtype.ext hxy

theorem closure_deficiencySubspace_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) (μ : ℂ) :
    T.closure.deficiencySubspace μ = T.deficiencySubspace μ := by
  have hcl_adj : T.closure† = T† := (hsym.isClosable hd).adjoint_closure hd
  ext x
  rw [LinearPMap.mem_deficiencySubspace_iff, LinearPMap.mem_deficiencySubspace_iff]
  constructor <;> rintro ⟨hx, h⟩
  · refine ⟨by rw [← hcl_adj]; exact hx, ?_⟩
    rw [← h]; exact (lpmap_apply_eq_of_eq hcl_adj rfl).symm
  · refine ⟨by rw [hcl_adj]; exact hx, ?_⟩
    rw [← h]; exact lpmap_apply_eq_of_eq hcl_adj rfl

/-- Membership of `antiConeBoundState` (Eq. (51), `:713-715`) in the domain Eq. (38)
of a concrete self-adjoint extension `antiConeSelfAdjointExt α φ m hα hlam ρ`, confirming `:716`. -/
theorem antiConeBoundState_mem_selfAdjointExt {M E α φ : ℝ} (hM : 0 < M) (hE : E < 0)
    (hα : 1 < α) (m : ℤ) (hlam : effectiveAngMomSq α φ m < 1) :
    ∃! ρ : ℝ, ρ ∈ Set.Ico 0 (2 * Real.pi) ∧
      ∃ hu : radialBesselMode (antiConeOrder α φ m)
          ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
          (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
            rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith) ∈
          (antiConeSelfAdjointExt α φ m hα hlam ρ).domain,
        antiConeSelfAdjointExt α φ m hα hlam ρ
          ⟨radialBesselMode (antiConeOrder α φ m)
            ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
            (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
              rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith), hu⟩ =
          ((2 * M * E : ℝ) : ℂ) • radialBesselMode (antiConeOrder α φ m)
            ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
            (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
              rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith) := by
  set ν : ℝ := antiConeOrder α φ m
  have hν : |ν| < 1 := (abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam
  have hκ : 0 < Real.sqrt (-2 * M * E) := Real.sqrt_pos.mpr (by nlinarith)
  have hβ : 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re := by simpa using hκ
  set u := radialBesselMode ν hν hβ
  let T := radialBesselPreOp (ν ^ 2)
  have hd : Dense (T.domain : Set (Lp ℂ 2 radialWeightMeasure)) :=
    radialBesselPreOp_denseDomain _
  have hsym : T.IsFormalAdjoint T := radialBesselPreOp_isFormalAdjoint _
  have hc : T.IsClosable := hsym.isClosable hd
  have hcl_adj : T.closure† = T† := hc.adjoint_closure hd
  have hu_def : u ∈ T.deficiencySubspace (-(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2)) := by
    rw [deficiencySubspace_radialBesselPreOp_sq hν hβ]
    exact Submodule.subset_span rfl
  obtain ⟨hu_adj, hu_eig⟩ := (LinearPMap.mem_deficiencySubspace_iff T _ _).mp hu_def
  have hlam_eq : -(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2) = ((2 * M * E : ℝ) : ℂ) := by
    have hsq : Real.sqrt (-2 * M * E) ^ 2 = -2 * M * E := Real.sq_sqrt (by nlinarith)
    have : -(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2) = -((-2 * M * E : ℝ) : ℂ) := by
      exact_mod_cast congrArg Neg.neg hsq
    rw [this]; push_cast; ring
  rw [hlam_eq] at hu_eig
  have hu_cl_dom : u ∈ T.closure†.domain := by rw [hcl_adj]; exact hu_adj
  have hu_cl_eig : T.closure† ⟨u, hu_cl_dom⟩ = ((2 * M * E : ℝ) : ℂ) • u := by
    rw [lpmap_apply_eq_of_eq hcl_adj (x := ⟨u, hu_cl_dom⟩) (y := ⟨u, hu_adj⟩) rfl, hu_eig]
  obtain ⟨⟨u0, uP, uM⟩, hu_decomp, hu_uniq⟩ :=
    LinearPMap.existsUnique_decomp_adjoint_domain (LinearPMap.dense_closure_domain hd)
      hsym.closure hc.closure_isClosed ⟨u, hu_cl_dom⟩
  have hnorm_PM : ‖(uP : Lp ℂ 2 radialWeightMeasure)‖ = ‖(uM : Lp ℂ 2 radialWeightMeasure)‖ :=
    norm_deficiency_eq_of_real_adjoint_eigen hd hsym hu_decomp hu_cl_eig
  have hP_eq : T.closure.deficiencyPlus = T.deficiencyPlus :=
    closure_deficiencySubspace_eq hd hsym Complex.I
  have hM_eq : T.closure.deficiencyMinus = T.deficiencyMinus :=
    closure_deficiencySubspace_eq hd hsym (-Complex.I)
  set bP := radialBesselMode ν hν antiConeDeficiencyRayPlus_prop.1
  set bM := radialBesselMode ν hν antiConeDeficiencyRayMinus_prop.1
  have huP_mem : (uP : Lp ℂ 2 radialWeightMeasure) ∈ Submodule.span ℂ {bP} := by
    change (uP : Lp ℂ 2 radialWeightMeasure) ∈ Submodule.span ℂ
      {radialBesselMode ν hν Complex.re_exp_neg_I_mul_pi_div_four_pos.1}
    rw [← deficiencyPlus_radialBesselPreOp_sq hν, ← hP_eq]; exact uP.2
  have huM_mem : (uM : Lp ℂ 2 radialWeightMeasure) ∈ Submodule.span ℂ {bM} := by
    change (uM : Lp ℂ 2 radialWeightMeasure) ∈ Submodule.span ℂ
      {radialBesselMode ν hν Complex.re_exp_I_mul_pi_div_four_pos.1}
    rw [← deficiencyMinus_radialBesselPreOp_sq hν, ← hM_eq]; exact uM.2
  obtain ⟨cP, hcP⟩ := Submodule.mem_span_singleton.mp huP_mem
  obtain ⟨cM, hcM⟩ := Submodule.mem_span_singleton.mp huM_mem
  have hbP_ne : bP ≠ 0 := radialBesselMode_ne_zero ν hν antiConeDeficiencyRayPlus_prop.1
  have hbM_ne : bM ≠ 0 := radialBesselMode_ne_zero ν hν antiConeDeficiencyRayMinus_prop.1
  have hb_norm : ‖bP‖ = ‖bM‖ := by
    have h := (norm_radialBesselMode_conj ν hν antiConeDeficiencyRayPlus_prop.1).symm
    have hconj : antiConeDeficiencyRayMinus = starRingEnd ℂ antiConeDeficiencyRayPlus := by
      rw [antiConeDeficiencyRayMinus_def, antiConeDeficiencyRayPlus_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    have heq : radialBesselMode ν hν
          (show 0 < (starRingEnd ℂ antiConeDeficiencyRayPlus).re by
            simpa using antiConeDeficiencyRayPlus_prop.1) = bM := by
      simp_rw [← hconj]; rfl
    rwa [heq] at h
  have hcP_ne : cP ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hcP
    rw [← hcP, norm_zero] at hnorm_PM
    have huM0 : (uM : Lp ℂ 2 radialWeightMeasure) = 0 := norm_eq_zero.mp hnorm_PM.symm
    have hu_in_cl : u = (u0 : Lp ℂ 2 radialWeightMeasure) := by
      calc u = (u0 : Lp ℂ 2 radialWeightMeasure) + (uP : Lp ℂ 2 _) + (uM : Lp ℂ 2 _) := hu_decomp
        _ = (u0 : Lp ℂ 2 _) + 0 + 0 := by rw [← hcP, huM0]
        _ = u0 := by simp
    have hnonneg : T.closure.IsNonnegative :=
      (radialBesselPreOp_isNonnegative (sq_nonneg ν)).closure
    have hre_nn := hnonneg.re_inner_nonneg u0
    have hcl_eig : T.closure u0 = ((2 * M * E : ℝ) : ℂ) • (u0 : Lp ℂ 2 radialWeightMeasure) := by
      have h_le := (hsym.closure.le_adjoint (LinearPMap.dense_closure_domain hd)).2
        (x := u0) (y := ⟨(u0 : Lp ℂ 2 radialWeightMeasure),
          (hsym.closure.le_adjoint (LinearPMap.dense_closure_domain hd)).1 u0.2⟩) rfl
      have hsub : (⟨(u0 : Lp ℂ 2 radialWeightMeasure),
          (hsym.closure.le_adjoint (LinearPMap.dense_closure_domain hd)).1 u0.2⟩ :
          T.closure†.domain) = ⟨u, hu_cl_dom⟩ := Subtype.ext hu_in_cl.symm
      rw [h_le, hsub, hu_cl_eig, hu_in_cl]
    have hre_nn' : 0 ≤ (2 * M * E) * ‖(u0 : Lp ℂ 2 radialWeightMeasure)‖ ^ 2 := by
      rw [hcl_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re] at hre_nn
      exact hre_nn
    have hu0_ne : (u0 : Lp ℂ 2 radialWeightMeasure) ≠ 0 := by
      rw [← hu_in_cl]; exact radialBesselMode_ne_zero ν hν hβ
    have hneg : (2 * M * E) * ‖(u0 : Lp ℂ 2 radialWeightMeasure)‖ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0_ne))
    linarith
  have hnorm_c : ‖cM‖ = ‖cP‖ := by
    have := hnorm_PM
    rw [← hcP, ← hcM, norm_smul, norm_smul, hb_norm] at this
    exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hbM_ne) this).symm
  let ζ : ℂ := cM / cP
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, hnorm_c, div_self (norm_ne_zero_iff.mpr hcP_ne)]
  obtain ⟨ρ, ⟨hρ_mem, hρ_exp⟩, hρ_uniq⟩ := existsUnique_Ico_exp_I_mul_eq hζ_norm
  have hdecomp_ext : u = (u0 : Lp ℂ 2 radialWeightMeasure) +
      cP • (bP + Complex.exp (Complex.I * (ρ : ℂ)) • bM) := by
    have hcM_eq : cM = cP * Complex.exp (Complex.I * (ρ : ℂ)) := by
      rw [hρ_exp]; dsimp only [ζ]; field_simp [hcP_ne]
    calc u = (u0 : Lp ℂ 2 radialWeightMeasure) + (uP : Lp ℂ 2 _) + (uM : Lp ℂ 2 _) := hu_decomp
      _ = (u0 : Lp ℂ 2 _) + cP • bP + (cP * Complex.exp (Complex.I * (ρ : ℂ))) • bM := by
            rw [← hcP, ← hcM, hcM_eq]
      _ = (u0 : Lp ℂ 2 _) + cP • (bP + Complex.exp (Complex.I * (ρ : ℂ)) • bM) := by
            rw [smul_add, ← mul_smul, add_assoc]
  refine ⟨ρ, ⟨hρ_mem, ?_⟩, ?_⟩
  · have hu_dom : u ∈ (antiConeSelfAdjointExt α φ m hα hlam ρ).domain :=
      (mem_antiConeSelfAdjointExt_domain_iff hα m hlam ρ u).mpr ⟨u0, u0.2, cP, hdecomp_ext⟩
    refine ⟨hu_dom, ?_⟩
    have hS_eq : antiConeSelfAdjointExt α φ m hα hlam ρ =
        (radialBesselPreOp (ν ^ 2)).neumannExtension
          (radialBesselMode ν hν Complex.re_exp_neg_I_mul_pi_div_four_pos.1)
          (radialBesselMode ν hν Complex.re_exp_I_mul_pi_div_four_pos.1)
          (Complex.exp (Complex.I * (ρ : ℂ))) := by
      change radialBesselSelfAdjointExt ν hν ρ = _
      exact radialBesselSelfAdjointExt_def ν hν ρ
    rw [lpmap_apply_eq_of_eq hS_eq (y := ⟨u, by rw [← hS_eq]; exact hu_dom⟩) rfl,
      LinearPMap.neumannExtension_apply]
    exact hu_eig
  · rintro ρ' ⟨hρ'_mem, hu_dom', _⟩
    obtain ⟨f0', hf0', c', hdecomp'⟩ :=
      (mem_antiConeSelfAdjointExt_domain_iff hα m hlam ρ' u).mp hu_dom'
    have hP0 : c' • bP ∈ T.closure.deficiencyPlus := by
      rw [hP_eq]
      change c' • radialBesselMode ν hν Complex.re_exp_neg_I_mul_pi_div_four_pos.1 ∈
        T.deficiencyPlus
      rw [deficiencyPlus_radialBesselPreOp_sq hν]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hM0 : (c' * Complex.exp (Complex.I * (ρ' : ℂ))) • bM ∈ T.closure.deficiencyMinus := by
      rw [hM_eq]
      change (c' * Complex.exp (Complex.I * (ρ' : ℂ))) •
          radialBesselMode ν hν Complex.re_exp_I_mul_pi_div_four_pos.1 ∈ T.deficiencyMinus
      rw [deficiencyMinus_radialBesselPreOp_sq hν]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hu_eq' : ((u0, uP, uM) :
        T.closure.domain × T.closure.deficiencyPlus × T.closure.deficiencyMinus) =
        (⟨f0', hf0'⟩, ⟨c' • bP, hP0⟩, ⟨(c' * Complex.exp (Complex.I * (ρ' : ℂ))) • bM, hM0⟩) :=
      (hu_uniq (⟨f0', hf0'⟩, ⟨c' • bP, hP0⟩,
        ⟨(c' * Complex.exp (Complex.I * (ρ' : ℂ))) • bM, hM0⟩) (by
          dsimp only; rw [hdecomp', smul_add, smul_smul, add_assoc]
          dsimp only [bP, bM, antiConeModePlus, antiConeModeMinus])).symm
    have hc'_eq : cP = c' := by
      have h1 := congrArg (fun p ↦ (p.2.1 : Lp ℂ 2 radialWeightMeasure)) hu_eq'
      dsimp only at h1
      rw [← hcP] at h1
      have h0 : (cP - c') • bP = 0 := by rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hbP_ne)
    have hM_eq' : cM = c' * Complex.exp (Complex.I * (ρ' : ℂ)) := by
      have h1 := congrArg (fun p ↦ (p.2.2 : Lp ℂ 2 radialWeightMeasure)) hu_eq'
      dsimp only at h1
      rw [← hcM] at h1
      have h0 : (cM - c' * Complex.exp (Complex.I * (ρ' : ℂ))) • bM = 0 := by
        rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right
        (radialBesselMode_ne_zero ν hν antiConeDeficiencyRayMinus_prop.1))
    apply hρ_uniq ρ' ⟨hρ'_mem, ?_⟩
    dsimp only [ζ]
    rw [hM_eq', ← hc'_eq]
    field_simp [hcP_ne]

/-- Repaired small-`a` logarithmic derivative (Eq. (53), `:725-731`) with `|j| ↦ |λ|`
and the spurious `α` denominator factor removed. -/
def antiConeLeadLogDeriv (M E a lam : ℝ) : ℝ :=
  lam *
      (a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam +
        (2 : ℝ) ^ lam * Real.Gamma (1 + lam)) /
    (a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam -
      (2 : ℝ) ^ lam * Real.Gamma (1 + lam))

theorem antiConeLeadLogDeriv_def (M E a lam : ℝ) :
    antiConeLeadLogDeriv M E a lam =
      lam *
          (a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam +
            (2 : ℝ) ^ lam * Real.Gamma (1 + lam)) /
        (a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam -
          (2 : ℝ) ^ lam * Real.Gamma (1 + lam)) := by rfl

/-- Exact algebraic equivalence between `antiConeLeadLogDeriv` and the logarithmic derivative of
`besselKLeadApprox ν (√(-2 M E))` at `r = a` for `0 < ν < 1`, `0 < M`, `E < 0`, `0 < a`. -/
theorem antiConeLeadLogDeriv_eq_lead_log_deriv {M E a ν : ℝ} (hM : 0 < M) (hE : E < 0)
    (ha : 0 < a) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hlead : besselKLeadApprox ν ((Real.sqrt (-2 * M * E) : ℝ) : ℂ) a ≠ 0) :
    let κ : ℝ := Real.sqrt (-2 * M * E)
    ((a : ℂ) * deriv (besselKLeadApprox ν (κ : ℂ)) a) / besselKLeadApprox ν (κ : ℂ) a =
      (antiConeLeadLogDeriv M E a ν : ℂ) := by
  intro κ
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hsin_ne : Real.sin (Real.pi * ν) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0) (by nlinarith [Real.pi_pos])).ne'
  have hG_neg : Real.Gamma (1 - ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG_pos : Real.Gamma (1 + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc_neg : Complex.besselKLeadNegCoeff ν (κ : ℂ) =
      (((Real.pi / (2 * Real.sin (Real.pi * ν))) * (κ / 2) ^ (-ν) / Real.Gamma (1 - ν) : ℝ) :
        ℂ) := by
    rw [Complex.besselKLeadNegCoeff_def,
      show 1 - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      show (κ : ℂ) / 2 = ((κ / 2 : ℝ) : ℂ) by push_cast; rfl,
      show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity),
      show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin]
    push_cast; rfl
  have hc_pos : Complex.besselKLeadPosCoeff ν (κ : ℂ) =
      ((-(Real.pi / (2 * Real.sin (Real.pi * ν))) * (κ / 2) ^ ν / Real.Gamma (1 + ν) : ℝ) :
        ℂ) := by
    rw [Complex.besselKLeadPosCoeff_def,
      show 1 + (ν : ℂ) = ((1 + ν : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      show (κ : ℂ) / 2 = ((κ / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity),
      show (Real.pi : ℂ) * (ν : ℂ) = ((Real.pi * ν : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin]
    push_cast; rfl
  have hd_neg : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-(ν : ℂ)))
      (-(ν : ℂ) * (a : ℂ) ^ (-(ν : ℂ) - 1)) a := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (a : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr ha)).comp_ofReal
  have hd_pos : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (ν : ℂ))
      ((ν : ℂ) * (a : ℂ) ^ ((ν : ℂ) - 1)) a := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (a : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr ha)).comp_ofReal
  have hderiv : deriv (besselKLeadApprox ν (κ : ℂ)) a =
      Complex.besselKLeadNegCoeff ν (κ : ℂ) * (-(ν : ℂ) * (a : ℂ) ^ (-(ν : ℂ) - 1)) +
        Complex.besselKLeadPosCoeff ν (κ : ℂ) * ((ν : ℂ) * (a : ℂ) ^ ((ν : ℂ) - 1)) := by
    change deriv (fun s : ℝ ↦ Complex.besselKLeadNegCoeff ν (κ : ℂ) * (s : ℂ) ^ (-(ν : ℂ)) +
      Complex.besselKLeadPosCoeff ν (κ : ℂ) * (s : ℂ) ^ (ν : ℂ)) a = _
    exact ((hd_neg.const_mul _).add (hd_pos.const_mul _)).deriv
  have hpow_neg : (a : ℂ) * (a : ℂ) ^ (-(ν : ℂ) - 1) = (a : ℂ) ^ (-(ν : ℂ)) := by
    conv_rhs =>
      rw [show -(ν : ℂ) = 1 + (-(ν : ℂ) - 1) by ring, Complex.cpow_add _ _ ha0, Complex.cpow_one]
  have hpow_pos : (a : ℂ) * (a : ℂ) ^ ((ν : ℂ) - 1) = (a : ℂ) ^ (ν : ℂ) := by
    conv_rhs =>
      rw [show (ν : ℂ) = 1 + ((ν : ℂ) - 1) by ring, Complex.cpow_add _ _ ha0, Complex.cpow_one]
  have hrpow_eq : (a : ℂ) ^ (ν : ℂ) = ((a ^ ν : ℝ) : ℂ) := (Complex.ofReal_cpow ha.le ν).symm
  have hrpow_neg_eq : (a : ℂ) ^ (-(ν : ℂ)) = ((a ^ (-ν) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_cpow ha.le (-ν)).symm
  have hmul_deriv : (a : ℂ) * deriv (besselKLeadApprox ν (κ : ℂ)) a =
      -(ν : ℂ) * Complex.besselKLeadNegCoeff ν (κ : ℂ) * (a : ℂ) ^ (-(ν : ℂ)) +
        (ν : ℂ) * Complex.besselKLeadPosCoeff ν (κ : ℂ) * (a : ℂ) ^ (ν : ℂ) := by
    rw [hderiv, mul_add]
    linear_combination Complex.besselKLeadNegCoeff ν (κ : ℂ) * (-(ν : ℂ)) * hpow_neg +
      Complex.besselKLeadPosCoeff ν (κ : ℂ) * (ν : ℂ) * hpow_pos
  have hlead' : (Real.pi / (2 * Real.sin (Real.pi * ν)) * (κ / 2) ^ (-ν) / Real.Gamma (1 - ν) *
      a ^ (-ν) + -(Real.pi / (2 * Real.sin (Real.pi * ν))) * (κ / 2) ^ ν / Real.Gamma (1 + ν) *
        a ^ ν) ≠ 0 := by
    rw [besselKLeadApprox_def, hc_neg, hc_pos, hrpow_neg_eq, hrpow_eq] at hlead
    exact_mod_cast hlead
  rw [hmul_deriv, besselKLeadApprox_def, hc_neg, hc_pos, hrpow_neg_eq, hrpow_eq]
  norm_cast
  have hME_pos : 0 < -M * E := by nlinarith
  have hκ_sq : (κ / 2) ^ (2 * ν) = (-M * E) ^ ν / (2 : ℝ) ^ ν := by
    have hκ2 : κ ^ 2 / 4 = -M * E / 2 := by linarith [Real.sq_sqrt (by nlinarith : 0 ≤ -2 * M * E)]
    calc (κ / 2) ^ (2 * ν)
        = ((κ / 2) ^ 2) ^ ν := by
          rw [← Real.rpow_two (κ / 2), ← Real.rpow_mul (by positivity), mul_comm]
      _ = (-M * E / 2) ^ ν := by congr 1; linarith [hκ2]
      _ = (-M * E) ^ ν / (2 : ℝ) ^ ν := Real.div_rpow hME_pos.le (by norm_num) ν
  have h_kp : (κ / 2) ^ ν = (κ / 2) ^ (-ν) * (κ / 2) ^ (2 * ν) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have h_a2 : a ^ ν = a ^ (-ν) * a ^ (2 * ν) := by
    rw [← Real.rpow_add ha]; congr 1; ring
  set C : ℝ := Real.pi / (2 * Real.sin (Real.pi * ν))
  have hC : C ≠ 0 := div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hsin_ne)
  have hA0 : a ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos ha (-ν)).ne'
  have hK0 : (κ / 2) ^ (-ν) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) (-ν)).ne'
  let X : ℝ := a ^ (2 * ν) * Real.Gamma (1 - ν) * (-M * E) ^ ν
  let B : ℝ := (2 : ℝ) ^ ν * Real.Gamma (1 + ν)
  let Kp : ℝ :=
    -(C * (κ / 2) ^ (-ν) * a ^ (-ν) / ((2 : ℝ) ^ ν * Real.Gamma (1 - ν) * Real.Gamma (1 + ν)))
  have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos ν).ne'
  have hKp : Kp ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hC hK0) hA0)
    (mul_ne_zero (mul_ne_zero h2ν hG_neg) hG_pos))
  have hnum_f : -ν * (C * (κ / 2) ^ (-ν) / Real.Gamma (1 - ν)) * a ^ (-ν) +
      ν * (-C * (κ / 2) ^ ν / Real.Gamma (1 + ν)) * a ^ ν = Kp * (ν * (X + B)) := by
    rw [h_kp, h_a2, hκ_sq]; dsimp only [Kp, X, B]; field_simp [h2ν, hG_neg, hG_pos]; ring
  have hden_f : C * (κ / 2) ^ (-ν) / Real.Gamma (1 - ν) * a ^ (-ν) +
      -C * (κ / 2) ^ ν / Real.Gamma (1 + ν) * a ^ ν = Kp * (X - B) := by
    rw [h_kp, h_a2, hκ_sq]; dsimp only [Kp, X, B]; field_simp [h2ν, hG_neg, hG_pos]; ring
  have hXB : X - B ≠ 0 := right_ne_zero_of_mul (hden_f ▸ hlead')
  rw [hnum_f, hden_f, antiConeLeadLogDeriv_def]
  rw [div_eq_div_iff (mul_ne_zero hKp hXB) hXB]
  ring

/-- Closed-form bound-state energy spectrum Eq. (54) (`:733-737`) on the anti-cone:
`E = -(2 / (M a²)) [((1 - α + α |λ|) / (1 - α - α |λ|)) * Γ(1 + |λ|) / Γ(1 - |λ|)]^{1 / |λ|}`. -/
def antiConeBoundEnergy (M a α φ : ℝ) (m : ℤ) : ℝ :=
  let lam := antiConeOrder α φ m;
  -(2 / (M * a ^ 2)) *
    (((1 - α + α * lam) / (1 - α - α * lam)) *
      (Real.Gamma (1 + lam) / Real.Gamma (1 - lam))) ^ (1 / lam)

theorem antiConeBoundEnergy_def (M a α φ : ℝ) (m : ℤ) :
    antiConeBoundEnergy M a α φ m =
      let lam := antiConeOrder α φ m;
      -(2 / (M * a ^ 2)) *
        (((1 - α + α * lam) / (1 - α - α * lam)) *
          (Real.Gamma (1 + lam) / Real.Gamma (1 - lam))) ^ (1 / lam) := by rfl

/-- Sharp positivity equivalence (Eq. (55), `:740-746`): for `α > 1` and `0 < ν < 1`, the energy
radicand in Eq. (54) is strictly positive iff `ν < (α - 1) / α`. -/
theorem antiCone_energy_positivity_iff {α ν : ℝ} (hα : 1 < α) (hν0 : 0 < ν) (hν1 : ν < 1) :
    0 < ((1 - α + α * ν) / (1 - α - α * ν)) * (Real.Gamma (1 + ν) / Real.Gamma (1 - ν)) ↔
      ν < (α - 1) / α := by
  have hG_pos : 0 < Real.Gamma (1 + ν) / Real.Gamma (1 - ν) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hden_neg : 1 - α - α * ν < 0 := by nlinarith
  rw [mul_pos_iff_of_pos_right hG_pos, div_pos_iff]
  have hα0 : 0 < α := by linarith
  constructor <;> intro h
  · rw [lt_div_iff₀ hα0]; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · refine Or.inr ⟨?_, hden_neg⟩; rw [lt_div_iff₀ hα0] at h; linarith

/-- **Note 5.1c (Eq. (55), `:744-746`)**: the paper claims `|1 - α| ≥ 1 ≥ |λ|` (or `|1 - α| ≥ 1`
with `|λ| < 1`) suffices for strict positivity of the radicand in Eq. (54). At `α = 2`:
- for `φ = 1, m = 0`, `|1 - α| = 1 ≥ 1` and `|λ| = √7 / 4 < 1`, yet the radicand is strictly `< 0`;
- for `φ = 1/2, m = 0`, `|1 - α| = 1 ≥ 1` and `|λ| = 1 / 2 < 1`, yet the radicand is `0`. -/
theorem erratum_line744_anticone_positivity :
    (1 ≤ |(1 : ℝ) - 2| ∧ antiConeOrder 2 1 0 < 1 ∧
      ((1 - 2 + 2 * antiConeOrder 2 1 0) / (1 - 2 - 2 * antiConeOrder 2 1 0)) *
        (Real.Gamma (1 + antiConeOrder 2 1 0) / Real.Gamma (1 - antiConeOrder 2 1 0)) < 0) ∧
    (1 ≤ |(1 : ℝ) - 2| ∧ antiConeOrder 2 (1 / 2) 0 < 1 ∧
      ((1 - 2 + 2 * antiConeOrder 2 (1 / 2) 0) / (1 - 2 - 2 * antiConeOrder 2 (1 / 2) 0)) *
        (Real.Gamma (1 + antiConeOrder 2 (1 / 2) 0) /
          Real.Gamma (1 - antiConeOrder 2 (1 / 2) 0)) = 0) := by
  have h1 : antiConeOrder 2 1 0 = Real.sqrt (7 / 16) := by
    rw [antiConeOrder_def, effectiveAngMomSq_apply]; norm_num
  have h1_lt1 : antiConeOrder 2 1 0 < 1 := by
    rw [h1, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_gt_half : (1 / 2 : ℝ) < antiConeOrder 2 1 0 := by
    rw [h1, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, hsqrt4]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1_neg : ((1 - 2 + 2 * antiConeOrder 2 1 0) / (1 - 2 - 2 * antiConeOrder 2 1 0)) *
      (Real.Gamma (1 + antiConeOrder 2 1 0) / Real.Gamma (1 - antiConeOrder 2 1 0)) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by linarith) (by linarith))
      (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
  have h2 : antiConeOrder 2 (1 / 2) 0 = 1 / 2 := by
    rw [antiConeOrder_def, effectiveAngMomSq_apply]; norm_num [hsqrt4]
  refine ⟨⟨by norm_num, h1_lt1, h1_neg⟩, ⟨by norm_num, by rw [h2]; norm_num, ?_⟩⟩
  rw [h2]; norm_num

/-- Exact equivalence solving the repaired logarithmic-derivative equation Eq. (53) for
negative-energy bound states `E = antiConeBoundEnergy M a α φ m` (Eq. (54)). -/
theorem antiConeLeadLogDeriv_eq_deltaCoupling_iff {M E a α φ : ℝ} (hM : 0 < M) (hE : E < 0)
    (ha : 0 < a) (hα : 1 < α) (m : ℤ) (hlam0 : 0 < antiConeOrder α φ m)
    (hlam1 : antiConeOrder α φ m < (α - 1) / α) :
    antiConeLeadLogDeriv M E a (antiConeOrder α φ m) = deltaCoupling α ↔
      E = antiConeBoundEnergy M a α φ m := by
  set lam : ℝ := antiConeOrder α φ m
  have hα0 : 0 < α := by linarith
  have hlt1 : lam < 1 := lt_of_lt_of_le hlam1 (by rw [div_le_one hα0]; linarith)
  have hrad_pos : 0 < ((1 - α + α * lam) / (1 - α - α * lam)) *
      (Real.Gamma (1 + lam) / Real.Gamma (1 - lam)) :=
    (antiCone_energy_positivity_iff hα hlam0 hlt1).mpr hlam1
  have hG_neg : 0 < Real.Gamma (1 - lam) := Real.Gamma_pos_of_pos (by linarith)
  have hden_neg : 1 - α - α * lam < 0 := by nlinarith
  have hME_pos : 0 < -M * E := by nlinarith
  let X : ℝ := a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam
  let B : ℝ := (2 : ℝ) ^ lam * Real.Gamma (1 + lam)
  have hB_pos : 0 < B := by have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + lam); positivity
  have hsolve : lam * (X + B) / (X - B) = (1 - α) / α ↔
      X = B * ((1 - α + α * lam) / (1 - α - α * lam)) := by
    constructor
    · intro heq
      have hXB : X - B ≠ 0 := fun h0 ↦ by
        rw [h0, div_zero] at heq
        have : (1 - α) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα0; linarith
      have hcross : lam * (X + B) * α = (1 - α) * (X - B) := by
        have := congrArg (· * (α * (X - B))) heq
        field_simp [hα0.ne', hXB] at this ⊢; linear_combination this
      rw [← mul_div_assoc, eq_div_iff hden_neg.ne]; linarith
    · intro hX
      have hnum_eq : X + B = 2 * B * (1 - α) / (1 - α - α * lam) := by
        rw [hX]; field_simp [hden_neg.ne]; ring
      have hden_eq : X - B = 2 * B * α * lam / (1 - α - α * lam) := by
        rw [hX]; field_simp [hden_neg.ne]; ring
      rw [hnum_eq, hden_eq, ← mul_div_assoc, div_div_div_cancel_right₀ hden_neg.ne]
      field_simp [hα0.ne', hB_pos.ne', hlam0.ne']
  rw [antiConeLeadLogDeriv_def, deltaCoupling_apply, hsolve]
  have hpow_eq : X = B * ((1 - α + α * lam) / (1 - α - α * lam)) ↔
      (-M * E) ^ lam = ((2 / a ^ 2) * (((1 - α + α * lam) / (1 - α - α * lam)) *
        (Real.Gamma (1 + lam) / Real.Gamma (1 - lam))) ^ (1 / lam)) ^ lam := by
    have hB_rw : B * ((1 - α + α * lam) / (1 - α - α * lam)) /
        (a ^ (2 * lam) * Real.Gamma (1 - lam)) = ((2 : ℝ) / a ^ 2) ^ lam *
        (((1 - α + α * lam) / (1 - α - α * lam)) *
          (Real.Gamma (1 + lam) / Real.Gamma (1 - lam))) := by
      have ha_pow : a ^ (2 * lam) = (a ^ 2) ^ lam := by
        rw [← Real.rpow_two a, ← Real.rpow_mul ha.le, mul_comm]
      rw [Real.div_rpow (by norm_num) (sq_nonneg a), ha_pow]; dsimp only [B]
      field_simp [hG_neg.ne', (Real.rpow_pos_of_pos (sq_pos_of_ne_zero ha.ne') lam).ne']
    have hR_eq : ((2 / a ^ 2) * (((1 - α + α * lam) / (1 - α - α * lam)) *
          (Real.Gamma (1 + lam) / Real.Gamma (1 - lam))) ^ (1 / lam)) ^ lam =
        (2 / a ^ 2) ^ lam * (((1 - α + α * lam) / (1 - α - α * lam)) *
          (Real.Gamma (1 + lam) / Real.Gamma (1 - lam))) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hrad_pos.le _),
        ← Real.rpow_mul hrad_pos.le, one_div_mul_cancel hlam0.ne', Real.rpow_one]
    have hcoeff : a ^ (2 * lam) * Real.Gamma (1 - lam) ≠ 0 := by positivity
    rw [hR_eq, ← hB_rw, eq_div_iff hcoeff]; constructor <;> intro h <;> linarith
  rw [hpow_eq, Real.rpow_left_inj hME_pos.le (by positivity) hlam0.ne', antiConeBoundEnergy_def]
  constructor <;> intro h
  · have hdiv := congrArg (fun t ↦ -(t / M)) h
    calc E = -(-M * E / M) := by field_simp [hM.ne']
      _ = _ := by rw [hdiv]; field_simp [hM.ne']; ring
  · rw [h]; field_simp [hM.ne']; ring

theorem antiConeBoundEnergy_neg {M a α φ : ℝ} (hM : 0 < M) (ha : 0 < a) (hα : 1 < α)
    (m : ℤ) (hlam0 : 0 < antiConeOrder α φ m) (hlam1 : antiConeOrder α φ m < (α - 1) / α) :
    antiConeBoundEnergy M a α φ m < 0 := by
  have hlt1 : antiConeOrder α φ m < 1 :=
    lt_of_lt_of_le hlam1 (by rw [div_le_one (by linarith)]; linarith)
  have hrad := (antiCone_energy_positivity_iff hα hlam0 hlt1).mpr hlam1
  rw [antiConeBoundEnergy_def]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.rpow_pos_of_pos hrad _)

/-- Literal printed equation Eq. (53) (`:725-731`) with `|j| ↦ |λ|` still contains a
spurious `α` factor multiplying the first denominator term. -/
def antiConeDerfePrinted (M E a alpha lam : ℝ) : ℝ :=
  lam *
      (a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam +
        (2 : ℝ) ^ lam * Real.Gamma (1 + lam)) /
    (alpha * a ^ (2 * lam) * Real.Gamma (1 - lam) * (-M * E) ^ lam -
      (2 : ℝ) ^ lam * Real.Gamma (1 + lam))

/-- **Erratum 5.1b (`:726-730`)**: `antiConeDerfePrinted` disagrees with `antiConeLeadLogDeriv`
and is NOT solved by `antiConeBoundEnergy` for `α > 1` (witnessed at `M = 1, a = 1, α = 2,
φ = 0, m = 0`). -/
theorem erratum_line726_derfe_typos :
    let E0 := antiConeBoundEnergy 1 1 2 0 0
    antiConeOrder 2 0 0 < (2 - 1 : ℝ) / 2 ∧
      antiConeLeadLogDeriv 1 E0 1 (antiConeOrder 2 0 0) = deltaCoupling 2 ∧
      antiConeDerfePrinted 1 E0 1 2 (antiConeOrder 2 0 0) ≠ deltaCoupling 2 := by
  have hlam : antiConeOrder 2 0 0 = Real.sqrt 3 / 4 := by
    rw [antiConeOrder_def, effectiveAngMomSq_apply, show (4 * (((0 : ℤ) : ℝ) + 0) ^ 2 -
      (1 - (2 : ℝ) ^ 2)) / (4 * (2 : ℝ) ^ 2) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlam_pos : 0 < antiConeOrder 2 0 0 := antiConeOrder_pos (by norm_num) 0 0
  have hlam_lt : antiConeOrder 2 0 0 < (2 - 1 : ℝ) / 2 := by
    rw [hlam]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hE0_neg : antiConeBoundEnergy 1 1 2 0 0 < 0 :=
    antiConeBoundEnergy_neg one_pos one_pos (by norm_num) 0 hlam_pos hlam_lt
  have hmatch := (antiConeLeadLogDeriv_eq_deltaCoupling_iff (M := 1)
    (E := antiConeBoundEnergy 1 1 2 0 0) (a := 1) (α := 2) (φ := 0) one_pos hE0_neg one_pos
    (by norm_num) 0 hlam_pos hlam_lt).mpr rfl
  refine ⟨hlam_lt, hmatch, ?_⟩
  set lam : ℝ := antiConeOrder 2 0 0
  set E0 : ℝ := antiConeBoundEnergy 1 1 2 0 0
  set X : ℝ := (1 : ℝ) ^ (2 * lam) * Real.Gamma (1 - lam) * (-1 * E0) ^ lam
  set B : ℝ := (2 : ℝ) ^ lam * Real.Gamma (1 + lam)
  have hG_pos : 0 < Real.Gamma (1 + lam) := Real.Gamma_pos_of_pos (by linarith)
  have hG_neg : 0 < Real.Gamma (1 - lam) := Real.Gamma_pos_of_pos (by linarith)
  have hX_pos : 0 < X := by
    have hE0p : 0 < -1 * E0 := by linarith
    exact mul_pos (mul_pos (by positivity) hG_neg) (Real.rpow_pos_of_pos hE0p _)
  have hnum_pos : 0 < lam * (X + B) := mul_pos hlam_pos (add_pos hX_pos (by positivity))
  intro hbad
  rw [antiConeLeadLogDeriv_def] at hmatch; rw [antiConeDerfePrinted] at hbad
  have h2X : (2 : ℝ) * (1 : ℝ) ^ (2 * lam) * Real.Gamma (1 - lam) * (-1 * E0) ^ lam = 2 * X := by
    dsimp only [X]; ring
  rw [h2X] at hbad
  have hinv_eq : (X - B)⁻¹ = (2 * X - B)⁻¹ := by
    have heq_div : (lam * (X + B)) * (X - B)⁻¹ = (lam * (X + B)) * (2 * X - B)⁻¹ := by
      simpa only [div_eq_mul_inv] using hmatch.trans hbad.symm
    exact mul_left_cancel₀ hnum_pos.ne' heq_div
  have : X - B = 2 * X - B := inv_injective hinv_eq
  linarith

end Papers.arxiv_1502_07151

end
