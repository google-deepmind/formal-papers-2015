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

public import Papers.arxiv_1502_07151.CircularPath
public import Papers.arxiv_1502_07151.ConeDynamics

import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrderAsymptotics
import PaperLib.Analysis.UnboundedOperator.Deficiency
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import PaperLib.Analysis.UnboundedOperator.RadialBessel
import PaperLib.Analysis.UnboundedOperator.RadialBesselDeficiency
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unified Main Results, Tables 1–2, Weyl Trichotomy, and End-to-End Pipelines (`arXiv:1502.07151v2`)

This module unifies the full mathematical pipeline of Silva, Ulhoa, Andrade, Filgueiras, and Amorin
(`arXiv:1502.07151v2`), completing all remaining derivations and end-to-end theorems across
Sections 2–5:

1. **Zero-energy radial equations (Eqs. (41), (60)) and Eqs. (47)–(49) asymptotics**: proves
   that `antiConeAsympTheta` and `coneBoundStateAsymp` solve the zero-energy radial Bessel ODE,
   computes the exact `r → 0⁺` limit of the logarithmic derivative `r Θ_ϱ'(r) / Θ_ϱ(r)` across
   both generic (`-(|λ|)`) and cancelled (`+|λ|`) boundary-parameter regimes, and formalizes
   **Note 5.1b (Eqs. (47), (49))** showing that the printed ratio `Θ_ϱ'(r) / Θ_ϱ(r)` without the
   `r` factor blows up as `r → 0⁺`.
2. **Tables 1–2, Table 2 Row 1 counterexample, and full Weyl trichotomy**:
   formalizes the complete Table 1 sign classification, disproves the "Scattering" only entry of
   Table 2 Row 1 (`:482`) for `0 < α < 1` with `(m + φ)² < (1 - α²) / 4`, and establishes the
   complete self-adjointness trichotomy (`1 ≤ λ²`, `0 ≤ λ² < 1`, `λ² < 0`, including `λ² = 0`).
3. **End-to-end 3D thin-layer-to-spectrum pipelines & joint non-vacuity witnesses**: upgrades
   `antiConeBoundState` and `coneBoundState` to `C²` regularity on `(0, ∞)` and wires them through
   3D thin-layer decoupling, Coulomb gauge, cone metric curvature, and the separated Schrödinger
   operator, together with explicit parameter witnesses for every regime.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology InnerProductSpace LinearPMap Real ContDiff

namespace Papers.arxiv_1502_07151

/-! ## Section 1: Zero-Energy ODE Solutions (Eqs. (41), (60)) and Asymptotics -/

private lemma cpow_mul_ofReal_pos' {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (w * (r : ℂ)) ^ s = w ^ s * (r : ℂ) ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw hrC), Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hrC, Complex.log_mul_ofReal r hr w hw, ← Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add, mul_comm]

private lemma cpow_ofReal_solves_zeroEnergy {ν : ℝ} (μ : ℂ) (hμ : μ ^ 2 = ((ν ^ 2 : ℝ) : ℂ))
    {r : ℝ} (hr : 0 < r) :
    radialBesselDiffOp (ν ^ 2) (fun s : ℝ ↦ (s : ℂ) ^ μ) r = 0 := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hd1_nhds : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ μ) (μ * (s : ℂ) ^ (μ - 1)) s := fun s hs ↦ by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (s : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hs)).comp_ofReal
  have hev1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ μ) =ᶠ[𝓝 r] fun s : ℝ ↦ μ * (s : ℂ) ^ (μ - 1) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact (hd1_nhds s hs).deriv
  have hd2 : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ) ^ (μ - 1))
      (μ * ((μ - 1) * (r : ℂ) ^ (μ - 2))) r := by
    have h : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (μ - 1))
        ((μ - 1) * (r : ℂ) ^ (μ - 1 - 1)) r := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (r : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
    convert h.const_mul μ using 2
    ring
  have h1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ μ) r = μ * (r : ℂ) ^ (μ - 1) := (hd1_nhds r hr).deriv
  have h2 : deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ μ)) r =
      μ * ((μ - 1) * (r : ℂ) ^ (μ - 2)) :=
    (hd2.congr_of_eventuallyEq hev1).deriv
  have hp1 : (r : ℂ)⁻¹ * (μ * (r : ℂ) ^ (μ - 1)) = μ * (r : ℂ) ^ (μ - 2) := by
    rw [show (r : ℂ) ^ (μ - 1) = (r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (μ - 2) by
      rw [← Complex.cpow_add _ _ hr0]; congr 1; ring, Complex.cpow_one]
    field_simp [hr0]
  have hp2 : (r : ℂ) ^ μ / (r : ℂ) ^ 2 = (r : ℂ) ^ (μ - 2) := by
    rw [show (r : ℂ) ^ μ = (r : ℂ) ^ (2 : ℂ) * (r : ℂ) ^ (μ - 2) by
      rw [← Complex.cpow_add _ _ hr0]; congr 1; ring,
      show (r : ℂ) ^ (2 : ℂ) = (r : ℂ) ^ (2 : ℕ) by simp]
    field_simp [hr0]
  rw [radialBesselDiffOp_apply, h2, h1, hp1, div_mul_eq_mul_div, mul_div_assoc, hp2,
    mul_comm ((ν ^ 2 : ℝ) : ℂ)]
  calc -(μ * ((μ - 1) * (r : ℂ) ^ (μ - 2))) - μ * (r : ℂ) ^ (μ - 2) +
        (r : ℂ) ^ (μ - 2) * ((ν ^ 2 : ℝ) : ℂ)
      = (((ν ^ 2 : ℝ) : ℂ) - μ ^ 2) * (r : ℂ) ^ (μ - 2) := by ring
    _ = 0 := by rw [hμ, sub_self, zero_mul]

/-- Leading coefficient of `r ^ (-ν)` in `antiConeAsympTheta ν ρ`. -/
def antiConeThetaLeadNegCoeff (ν ρ : ℝ) : ℂ :=
  (antiConeDeficiencyRayPlus ^ (-(ν : ℂ)) +
      Complex.exp (Complex.I * (ρ : ℂ)) * antiConeDeficiencyRayMinus ^ (-(ν : ℂ))) /
    ((2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ)))

/-- Leading coefficient of `r ^ (+ν)` in `antiConeAsympTheta ν ρ`. -/
def antiConeThetaLeadPosCoeff (ν ρ : ℝ) : ℂ :=
  (antiConeDeficiencyRayPlus ^ (ν : ℂ) +
      Complex.exp (Complex.I * (ρ : ℂ)) * antiConeDeficiencyRayMinus ^ (ν : ℂ)) /
    ((2 : ℂ) ^ (ν : ℂ) * Complex.Gamma (1 + (ν : ℂ)))

private lemma antiConeAsympTheta_eq_coeffs (ν ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    antiConeAsympTheta ν ρ r =
      antiConeThetaLeadNegCoeff ν ρ * (r : ℂ) ^ (-(ν : ℂ)) -
        antiConeThetaLeadPosCoeff ν ρ * (r : ℂ) ^ (ν : ℂ) := by
  have hp0 : antiConeDeficiencyRayPlus ≠ 0 :=
    fun h ↦ by have := antiConeDeficiencyRayPlus_prop.1; simp [h] at this
  have hm0 : antiConeDeficiencyRayMinus ≠ 0 :=
    fun h ↦ by have := antiConeDeficiencyRayMinus_prop.1; simp [h] at this
  simp only [antiConeAsympTheta_def, antiConeThetaLeadNegCoeff, antiConeThetaLeadPosCoeff,
    cpow_mul_ofReal_pos' hp0 hr, cpow_mul_ofReal_pos' hm0 hr]
  ring

/-- `antiConeAsympTheta` solves the zero-energy radial Bessel ODE Eq. (41) (`:641-644`)
on `(0, ∞)`. -/
theorem antiConeAsympTheta_solves_zeroEnergyODE (ν ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    radialBesselDiffOp (ν ^ 2) (antiConeAsympTheta ν ρ) r = 0 := by
  let cN := antiConeThetaLeadNegCoeff ν ρ
  let cP := antiConeThetaLeadPosCoeff ν ρ
  let f : ℝ → ℂ := fun s ↦ cN * (s : ℂ) ^ (-(ν : ℂ)) - cP * (s : ℂ) ^ (ν : ℂ)
  have hev : antiConeAsympTheta ν ρ =ᶠ[𝓝 r] f := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact antiConeAsympTheta_eq_coeffs ν ρ hs
  have hdiff_neg : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ))) s :=
    fun s hs ↦ (((hasDerivAt_id (s : ℂ)).cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hs)).comp_ofReal).differentiableAt
  have hdiff_pos : ∀ s : ℝ, 0 < s → DifferentiableAt ℝ (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ)) s :=
    fun s hs ↦ (((hasDerivAt_id (s : ℂ)).cpow_const
      (Complex.ofReal_mem_slitPlane.mpr hs)).comp_ofReal).differentiableAt
  have hd_f : ∀ s : ℝ, 0 < s →
      deriv f s = cN * deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ))) s -
        cP * deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ)) s := fun s hs ↦ by
    change deriv ((fun t : ℝ ↦ cN * (t : ℂ) ^ (-(ν : ℂ))) -
      (fun t : ℝ ↦ cP * (t : ℂ) ^ (ν : ℂ))) s = _
    rw [deriv_sub ((hdiff_neg s hs).const_mul cN) ((hdiff_pos s hs).const_mul cP),
      deriv_const_mul _ (hdiff_neg s hs), deriv_const_mul _ (hdiff_pos s hs)]
  have hev_d : deriv (antiConeAsympTheta ν ρ) =ᶠ[𝓝 r]
      fun s : ℝ ↦ cN * deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ))) s -
        cP * deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ)) s := by
    filter_upwards [hev.deriv, eventually_gt_nhds hr] with s hs_eq hs
    exact hs_eq.trans (hd_f s hs)
  have hd2_neg : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ)))) r := by
    have hev1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ))) =ᶠ[𝓝 r]
        fun s : ℝ ↦ -(ν : ℂ) * (s : ℂ) ^ (-(ν : ℂ) - 1) := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      have hd_s : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ)))
          (-(ν : ℂ) * (s : ℂ) ^ (-(ν : ℂ) - 1)) s := by
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id (s : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hs)).comp_ofReal
      exact hd_s.deriv
    have hd_r : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-(ν : ℂ) - 1))
        ((-(ν : ℂ) - 1) * (r : ℂ) ^ (-(ν : ℂ) - 1 - 1)) r := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (r : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
    exact ((hd_r.const_mul (-(ν : ℂ))).differentiableAt).congr_of_eventuallyEq hev1
  have hd2_pos : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ))) r := by
    have hev1 : deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ)) =ᶠ[𝓝 r]
        fun s : ℝ ↦ (ν : ℂ) * (s : ℂ) ^ ((ν : ℂ) - 1) := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      have hd_s : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ))
          ((ν : ℂ) * (s : ℂ) ^ ((ν : ℂ) - 1)) s := by
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id (s : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hs)).comp_ofReal
      exact hd_s.deriv
    have hd_r : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ ((ν : ℂ) - 1))
        (((ν : ℂ) - 1) * (r : ℂ) ^ ((ν : ℂ) - 1 - 1)) r := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (r : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hr)).comp_ofReal
    exact ((hd_r.const_mul (ν : ℂ)).differentiableAt).congr_of_eventuallyEq hev1
  have hd2 : deriv (deriv (antiConeAsympTheta ν ρ)) r =
      cN * deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ)))) r -
        cP * deriv (deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ))) r := by
    rw [hev_d.deriv_eq]
    change deriv ((fun s : ℝ ↦ cN * deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ))) s) -
      (fun s : ℝ ↦ cP * deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ)) s)) r = _
    rw [deriv_sub (hd2_neg.const_mul cN) (hd2_pos.const_mul cP),
      deriv_const_mul _ hd2_neg, deriv_const_mul _ hd2_pos]
  have hd1 : deriv (antiConeAsympTheta ν ρ) r =
      cN * deriv (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ))) r -
        cP * deriv (fun t : ℝ ↦ (t : ℂ) ^ (ν : ℂ)) r := hev_d.eq_of_nhds
  have hval : antiConeAsympTheta ν ρ r = cN * (r : ℂ) ^ (-(ν : ℂ)) - cP * (r : ℂ) ^ (ν : ℂ) :=
    hev.eq_of_nhds
  have hneg := cpow_ofReal_solves_zeroEnergy (ν := ν) (-(ν : ℂ)) (by push_cast; ring) hr
  have hpos := cpow_ofReal_solves_zeroEnergy (ν := ν) (ν : ℂ) (by push_cast; ring) hr
  rw [radialBesselDiffOp_apply] at hneg hpos ⊢
  rw [hd2, hd1, hval]
  linear_combination cN * hneg - cP * hpos

theorem antiConeAsympTheta_solves_zeroEnergyODE' {α : ℝ} (hα : 1 < α) (φ : ℝ) (m : ℤ) (ρ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    radialBesselDiffOp (effectiveAngMomSq α φ m)
      (antiConeAsympTheta (antiConeOrder α φ m) ρ) r = 0 := by
  rw [← antiConeOrder_sq hα φ m]
  exact antiConeAsympTheta_solves_zeroEnergyODE (antiConeOrder α φ m) ρ hr

/-- `coneBoundStateAsymp` solves the zero-energy radial Bessel ODE Eq. (60) (`:779-782`)
on `(0, ∞)`. -/
theorem coneBoundStateAsymp_solves_zeroEnergyODE {M E α : ℝ} (hM : 0 < M) (hE : E < 0)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) {r : ℝ} (hr : 0 < r) :
    radialBesselDiffOp (effectiveAngMomSq α φ m)
      (fun s : ℝ ↦ (coneBoundStateAsymp M E α φ m s : ℂ)) r = 0 := by
  set τ : ℝ := coneAttractiveOrder α φ m
  set κ : ℝ := Real.sqrt (-2 * M * E)
  set C : ℝ := Real.besselKImagLeadCoeff τ
  set γ : ℝ := Real.besselKImagPhase τ
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hfn : (fun s : ℝ ↦ (coneBoundStateAsymp M E α φ m s : ℂ)) =
      fun s : ℝ ↦ ((C * Real.sin (τ * Real.log (κ * s / 2) - γ) : ℝ) : ℂ) := by
    ext s; rw [coneBoundStateAsymp_def, Real.besselKImagAsymp_def]
  have hd_log : ∀ s : ℝ, 0 < s → HasDerivAt (fun t : ℝ ↦ Real.log (κ * t / 2)) s⁻¹ s :=
    fun s hs ↦ by
      have hl : HasDerivAt (fun t : ℝ ↦ κ * t / 2) (κ / 2) s := by
        simpa using ((hasDerivAt_id' s).const_mul κ).div_const (2 : ℝ)
      exact (hl.log (by positivity)).congr_deriv (by field_simp [hκ.ne', hs.ne'])
  have hd1R : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t : ℝ ↦ C * Real.sin (τ * Real.log (κ * t / 2) - γ))
        (C * τ * (s⁻¹ * Real.cos (τ * Real.log (κ * s / 2) - γ))) s := fun s hs ↦ by
    have hsin := (Real.hasDerivAt_sin _).comp s (((hd_log s hs).const_mul τ).sub_const γ)
    exact (hsin.const_mul C).congr_deriv (by ring)
  have hd1C : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun t : ℝ ↦ ((C * Real.sin (τ * Real.log (κ * t / 2) - γ) : ℝ) : ℂ))
        ((C * τ * (s⁻¹ * Real.cos (τ * Real.log (κ * s / 2) - γ)) : ℝ) : ℂ) s :=
    fun s hs ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hd1R s hs)
  have hev1 : deriv (fun t : ℝ ↦ (coneBoundStateAsymp M E α φ m t : ℂ)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ ((C * τ * (s⁻¹ * Real.cos (τ * Real.log (κ * s / 2) - γ)) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    rw [hfn]; exact (hd1C s hs).deriv
  have hd2R : HasDerivAt (fun s : ℝ ↦ C * τ * (s⁻¹ * Real.cos (τ * Real.log (κ * s / 2) - γ)))
      (C * τ * (-(r ^ 2)⁻¹ * Real.cos (τ * Real.log (κ * r / 2) - γ) -
        τ * (r ^ 2)⁻¹ * Real.sin (τ * Real.log (κ * r / 2) - γ))) r := by
    have hinv := (hasDerivAt_id' r).inv hr.ne'
    have hcos := (Real.hasDerivAt_cos _).comp r (((hd_log r hr).const_mul τ).sub_const γ)
    refine ((hinv.mul hcos).const_mul (C * τ)).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.inv_apply, id_eq]
    field_simp [hr.ne']; ring
  have hd2C := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd2R
  have h1 : deriv (fun t : ℝ ↦ (coneBoundStateAsymp M E α φ m t : ℂ)) r =
      ((C * τ * (r⁻¹ * Real.cos (τ * Real.log (κ * r / 2) - γ)) : ℝ) : ℂ) :=
    hev1.eq_of_nhds
  have hev1_comp : deriv (fun t : ℝ ↦ (coneBoundStateAsymp M E α φ m t : ℂ)) =ᶠ[𝓝 r]
      Complex.ofRealCLM ∘
        fun s : ℝ ↦ C * τ * (s⁻¹ * Real.cos (τ * Real.log (κ * s / 2) - γ)) := hev1
  have h2 : deriv (deriv (fun t : ℝ ↦ (coneBoundStateAsymp M E α φ m t : ℂ))) r =
      ((C * τ * (-(r ^ 2)⁻¹ * Real.cos (τ * Real.log (κ * r / 2) - γ) -
        τ * (r ^ 2)⁻¹ * Real.sin (τ * Real.log (κ * r / 2) - γ)) : ℝ) : ℂ) :=
    (hd2C.congr_of_eventuallyEq hev1_comp).deriv
  have hτ2 : effectiveAngMomSq α φ m = -(τ ^ 2) := by
    linarith [coneAttractiveOrder_sq hα0 φ m hm]
  have hval : (coneBoundStateAsymp M E α φ m r : ℂ) =
      ((C * Real.sin (τ * Real.log (κ * r / 2) - γ) : ℝ) : ℂ) := congrFun hfn r
  rw [radialBesselDiffOp_apply, h2, h1, hτ2, hval]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

private lemma antiConeDeficiencyRays_cpow (μ : ℂ) :
    antiConeDeficiencyRayPlus ^ μ = Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I * μ) ∧
      antiConeDeficiencyRayMinus ^ μ = Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * μ) := by
  have hp0 : antiConeDeficiencyRayPlus ≠ 0 :=
    fun h ↦ by have := antiConeDeficiencyRayPlus_prop.1; simp [h] at this
  have hm0 : antiConeDeficiencyRayMinus ≠ 0 :=
    fun h ↦ by have := antiConeDeficiencyRayMinus_prop.1; simp [h] at this
  have hlog_p : Complex.log antiConeDeficiencyRayPlus = -((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    rw [antiConeDeficiencyRayPlus_def,
      show -Complex.I * (Real.pi : ℂ) / 4 = ((-((Real.pi / 4 : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show -((Real.pi / 4 : ℝ) : ℂ) * Complex.I = ((-((Real.pi / 4 : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    have him : (((-((Real.pi / 4 : ℝ)) : ℝ) : ℂ) * Complex.I).im = -(Real.pi / 4) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    exact Complex.log_exp (by rw [him]; linarith [Real.pi_pos])
      (by rw [him]; linarith [Real.pi_pos])
  have hlog_m : Complex.log antiConeDeficiencyRayMinus = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    rw [antiConeDeficiencyRayMinus_def,
      show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    have him : (((Real.pi / 4 : ℝ) : ℂ) * Complex.I).im = Real.pi / 4 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    exact Complex.log_exp (by rw [him]; linarith [Real.pi_pos])
      (by rw [him]; linarith [Real.pi_pos])
  constructor
  · rw [Complex.cpow_def_of_ne_zero hp0, hlog_p]; push_cast; rfl
  · rw [Complex.cpow_def_of_ne_zero hm0, hlog_m]; push_cast; rfl

theorem antiConeThetaLeadNegCoeff_zero_re_pos {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    antiConeThetaLeadNegCoeff ν 0 =
      ((2 * Real.cos (ν * Real.pi / 4) / ((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν)) : ℝ) : ℂ) ∧
      0 < (antiConeThetaLeadNegCoeff ν 0).re ∧
      antiConeThetaLeadNegCoeff ν 0 ≠ 0 := by
  obtain ⟨hp, hm⟩ := antiConeDeficiencyRays_cpow (-(ν : ℂ))
  have hnum : antiConeDeficiencyRayPlus ^ (-(ν : ℂ)) +
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * antiConeDeficiencyRayMinus ^ (-(ν : ℂ)) =
      ((2 * Real.cos (ν * Real.pi / 4) : ℝ) : ℂ) := by
    rw [hp, hm, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      show -(Real.pi / 4 : ℂ) * Complex.I * -(ν : ℂ) = ((ν * Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      show (Real.pi / 4 : ℂ) * Complex.I * -(ν : ℂ) = -(((ν * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
        by push_cast; ring]
    have hcos_eq : Complex.exp (((ν * Real.pi / 4 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((ν * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        (2 : ℂ) * Complex.cos ((ν * Real.pi / 4 : ℝ) : ℂ) := by
      rw [Complex.cos]; ring
    rw [hcos_eq, ← Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hden : (2 : ℂ) ^ (-(ν : ℂ)) * Complex.Gamma (1 - (ν : ℂ)) =
      (((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν) : ℝ) : ℂ) := by
    rw [show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) by push_cast; rfl,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), Complex.Gamma_ofReal, Complex.ofReal_mul]
  have hEq : antiConeThetaLeadNegCoeff ν 0 =
      ((2 * Real.cos (ν * Real.pi / 4) / ((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν)) : ℝ) : ℂ) := by
    rw [antiConeThetaLeadNegCoeff, hnum, hden, ← Complex.ofReal_div]
  have hcos : 0 < Real.cos (ν * Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hG : 0 < Real.Gamma (1 - ν) := Real.Gamma_pos_of_pos (by linarith)
  have hpos : 0 < 2 * Real.cos (ν * Real.pi / 4) / ((2 : ℝ) ^ (-ν) * Real.Gamma (1 - ν)) := by
    positivity
  refine ⟨hEq, by rw [hEq, Complex.ofReal_re]; exact hpos, ?_⟩
  rw [hEq, Complex.ofReal_ne_zero]; exact hpos.ne'

theorem antiConeThetaLeadPosCoeff_ne_zero_of_neg_eq_zero {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    {ρ : ℝ} (hneg : antiConeThetaLeadNegCoeff ν ρ = 0) :
    antiConeThetaLeadPosCoeff ν ρ ≠ 0 := by
  have hG1 : Complex.Gamma (1 - (ν : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Complex.Gamma (1 + (ν : ℂ)) ≠ 0 := by
    rw [show (1 : ℂ) + (ν : ℂ) = ((1 + ν : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      Complex.ofReal_ne_zero]
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2n : (2 : ℂ) ^ (-(ν : ℂ)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have h2p : (2 : ℂ) ^ (ν : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  obtain ⟨hp_n, hm_n⟩ := antiConeDeficiencyRays_cpow (-(ν : ℂ))
  obtain ⟨hp_p, hm_p⟩ := antiConeDeficiencyRays_cpow (ν : ℂ)
  have hnum0 : antiConeDeficiencyRayPlus ^ (-(ν : ℂ)) +
      Complex.exp (Complex.I * (ρ : ℂ)) * antiConeDeficiencyRayMinus ^ (-(ν : ℂ)) = 0 := by
    rwa [antiConeThetaLeadNegCoeff, div_eq_zero_iff, or_iff_left (mul_ne_zero h2n hG1)] at hneg
  rw [hp_n, hm_n] at hnum0
  have hexp_rho : Complex.exp (Complex.I * (ρ : ℂ)) =
      -Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (ν : ℂ)) := by
    have hmul : Complex.exp (Complex.I * (ρ : ℂ)) *
        Complex.exp (-((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ))) =
        -Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) := by
      have h1 : -(Real.pi / 4 : ℂ) * Complex.I * -(ν : ℂ) =
          (Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ) := by ring
      have h2 : (Real.pi / 4 : ℂ) * Complex.I * -(ν : ℂ) =
          -((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) := by ring
      rw [h1, h2] at hnum0; linear_combination hnum0
    calc Complex.exp (Complex.I * (ρ : ℂ))
        = (Complex.exp (Complex.I * (ρ : ℂ)) *
            Complex.exp (-((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)))) *
            Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = -Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) *
            Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) := by rw [hmul]
      _ = -Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (ν : ℂ)) := by
          rw [neg_mul, ← Complex.exp_add]; congr 2; ring
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * (ν : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0)
      (by nlinarith [Real.pi_pos])).ne'
  have hne1 : 1 - Complex.exp ((Real.pi : ℂ) * (ν : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hexp1 : Complex.exp ((Real.pi : ℂ) * (ν : ℂ) * Complex.I) = 1 := by linear_combination -h0
    have hsin0 : Complex.sin ((Real.pi : ℂ) * (ν : ℂ)) = 0 := by
      rw [Complex.sin, show -((Real.pi : ℂ) * (ν : ℂ)) * Complex.I =
        -((Real.pi : ℂ) * (ν : ℂ) * Complex.I) by ring, Complex.exp_neg, hexp1]
      norm_num
    exact hsin_ne hsin0
  rw [antiConeThetaLeadPosCoeff, hp_p, hm_p, hexp_rho]
  refine div_ne_zero ?_ (mul_ne_zero h2p hG2)
  have hfac : Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) +
      -Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (ν : ℂ)) *
        Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) =
      Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)) *
        (1 - Complex.exp ((Real.pi : ℂ) * (ν : ℂ) * Complex.I)) := by
    have hm := neg_mul (Complex.exp ((Real.pi / 2 : ℂ) * Complex.I * (ν : ℂ)))
      (Complex.exp ((Real.pi / 4 : ℂ) * Complex.I * (ν : ℂ)))
    rw [hm, ← sub_eq_add_neg, mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; congr 1; ring
  rw [hfac]
  exact mul_ne_zero (Complex.exp_ne_zero _) hne1

/-- Limit of the repaired dimensionless logarithmic derivative `r * Θ_ϱ'(r) / Θ_ϱ(r)`
(Eqs. (47)–(48), `:677-691`) as `r → 0⁺`: generically `-(|λ| : ℂ)`, and `+(|λ| : ℂ)` when the
leading `r ^ (-|λ|)` coefficient vanishes. -/
theorem antiConeTheta_logDeriv_tendsto {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (ρ : ℝ) :
    Tendsto
      (fun r : ℝ ↦ (r : ℂ) * deriv (antiConeAsympTheta ν ρ) r / antiConeAsympTheta ν ρ r)
      (𝓝[>] 0)
      (𝓝 (if antiConeThetaLeadNegCoeff ν ρ ≠ 0 then -(ν : ℂ) else (ν : ℂ))) := by
  let cN := antiConeThetaLeadNegCoeff ν ρ
  let cP := antiConeThetaLeadPosCoeff ν ρ
  have hev_rat : ∀ r : ℝ, 0 < r →
      (r : ℂ) * deriv (antiConeAsympTheta ν ρ) r / antiConeAsympTheta ν ρ r =
        (-(ν : ℂ) * cN - (ν : ℂ) * cP * (r : ℂ) ^ (2 * (ν : ℂ))) /
          (cN - cP * (r : ℂ) ^ (2 * (ν : ℂ))) := fun r hr ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hpow0 : (r : ℂ) ^ (ν : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hr0)
    have hmul1 : (r : ℂ) ^ (-(ν : ℂ)) * (r : ℂ) ^ (ν : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hr0, neg_add_cancel, Complex.cpow_zero]
    have hmul2 : (r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (ν : ℂ) = (r : ℂ) ^ (2 * (ν : ℂ)) := by
      rw [← Complex.cpow_add _ _ hr0, two_mul]
    have hval := antiConeAsympTheta_eq_coeffs ν ρ hr
    have hp0 : antiConeDeficiencyRayPlus ≠ 0 :=
      fun h ↦ by have := antiConeDeficiencyRayPlus_prop.1; simp [h] at this
    have hm0 : antiConeDeficiencyRayMinus ≠ 0 :=
      fun h ↦ by have := antiConeDeficiencyRayMinus_prop.1; simp [h] at this
    have hder : (r : ℂ) * deriv (antiConeAsympTheta ν ρ) r =
        -(ν : ℂ) * cN * (r : ℂ) ^ (-(ν : ℂ)) - (ν : ℂ) * cP * (r : ℂ) ^ (ν : ℂ) := by
      rw [mul_deriv_antiConeAsympTheta ν ρ hr]
      simp only [cpow_mul_ofReal_pos' hp0 hr, cpow_mul_ofReal_pos' hm0 hr]
      dsimp only [cN, cP, antiConeThetaLeadNegCoeff, antiConeThetaLeadPosCoeff]; ring
    rw [hval, hder, ← mul_div_mul_right _ _ hpow0]
    congr 1
    · calc (-(ν : ℂ) * cN * (r : ℂ) ^ (-(ν : ℂ)) - (ν : ℂ) * cP * (r : ℂ) ^ (ν : ℂ)) *
              (r : ℂ) ^ (ν : ℂ)
          = -(ν : ℂ) * cN * ((r : ℂ) ^ (-(ν : ℂ)) * (r : ℂ) ^ (ν : ℂ)) -
              (ν : ℂ) * cP * ((r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (ν : ℂ)) := by ring
        _ = -(ν : ℂ) * cN - (ν : ℂ) * cP * (r : ℂ) ^ (2 * (ν : ℂ)) := by
            rw [hmul1, hmul2, mul_one]
    · calc (cN * (r : ℂ) ^ (-(ν : ℂ)) - cP * (r : ℂ) ^ (ν : ℂ)) * (r : ℂ) ^ (ν : ℂ)
          = cN * ((r : ℂ) ^ (-(ν : ℂ)) * (r : ℂ) ^ (ν : ℂ)) -
              cP * ((r : ℂ) ^ (ν : ℂ) * (r : ℂ) ^ (ν : ℂ)) := by ring
        _ = cN - cP * (r : ℂ) ^ (2 * (ν : ℂ)) := by rw [hmul1, hmul2, mul_one]
  by_cases hcN : antiConeThetaLeadNegCoeff ν ρ ≠ 0
  · simp only [hcN, ne_eq, not_false_eq_true, ↓reduceIte]
    have ht_rpow : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (2 * (ν : ℂ))) (𝓝[>] 0) (𝓝 0) := by
      have hreal : Tendsto (fun r : ℝ ↦ r ^ (2 * ν)) (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun r : ℝ ↦ r ^ (2 * ν)) :=
          continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
        simpa [Real.zero_rpow (by linarith : 2 * ν ≠ 0)] using
          (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hC := (Complex.continuous_ofReal.tendsto 0).comp hreal
      refine hC.congr' ?_
      filter_upwards [eventually_nhdsWithin_of_forall fun _ (hr : 0 < _) ↦ hr] with r hr
      dsimp only [Function.comp_apply]
      rw [show (2 * (ν : ℂ)) = ((2 * ν : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hr.le]
    have hnum : Tendsto (fun r : ℝ ↦ -(ν : ℂ) * cN - (ν : ℂ) * cP * (r : ℂ) ^ (2 * (ν : ℂ)))
        (𝓝[>] 0) (𝓝 (-(ν : ℂ) * cN)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_rpow)
    have hden : Tendsto (fun r : ℝ ↦ cN - cP * (r : ℂ) ^ (2 * (ν : ℂ))) (𝓝[>] 0) (𝓝 cN) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_rpow)
    have hdiv := hnum.div hden hcN
    rw [show (-(ν : ℂ) * cN) / cN = -(ν : ℂ) from mul_div_cancel_right₀ _ hcN] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (hev_rat r hr).symm
  · simp only [hcN, ↓reduceIte]
    have hcN0 : cN = 0 := not_ne_iff.mp hcN
    have hcP0 : cP ≠ 0 := antiConeThetaLeadPosCoeff_ne_zero_of_neg_eq_zero hν0 hν1 hcN0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [hev_rat r hr, hcN0, mul_zero, zero_sub, zero_sub, neg_div_neg_eq]
    have hpow0 : (r : ℂ) ^ (2 * (ν : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))
    have hcp : cP * (r : ℂ) ^ (2 * (ν : ℂ)) ≠ 0 := mul_ne_zero hcP0 hpow0
    rw [mul_assoc, mul_div_cancel_right₀ _ hcp]

/-- Literal printed derivative ratio `Θ_ϱ'(r) / Θ_ϱ(r)` without the factor `r` (`:680, :695`). -/
def antiConeThetaDerivRatioPrinted (ν ρ r : ℝ) : ℂ :=
  deriv (antiConeAsympTheta ν ρ) r / antiConeAsympTheta ν ρ r

/-- **Erratum 5.1b (`:680, :695`)**: omitting the radial factor `r` causes
`Θ_ϱ'(r) / Θ_ϱ(r)` to diverge (`‖·‖ → +∞`) as `r → 0⁺`, so it never converges to `(1 - α) / α`
(for generic `ρ`, and unconditionally at `ρ = 0`). -/
theorem erratum_line680_695_missing_radius_factor {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) {ρ : ℝ}
    (hcoeff : antiConeThetaLeadNegCoeff ν ρ ≠ 0) :
    Tendsto (fun r : ℝ ↦ ‖antiConeThetaDerivRatioPrinted ν ρ r‖) (𝓝[>] 0) atTop ∧
      ∀ c : ℂ, ¬ Tendsto (antiConeThetaDerivRatioPrinted ν ρ) (𝓝[>] 0) (𝓝 c) := by
  have hlim : Tendsto
      (fun r : ℝ ↦ (r : ℂ) * antiConeThetaDerivRatioPrinted ν ρ r) (𝓝[>] 0) (𝓝 (-(ν : ℂ))) := by
    have h := antiConeTheta_logDeriv_tendsto hν0 hν1 ρ
    simp only [hcoeff, ne_eq, not_false_eq_true, ↓reduceIte] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ ?_)
    dsimp only [antiConeThetaDerivRatioPrinted]
    ring
  have hnorm_lim : Tendsto
      (fun r : ℝ ↦ ‖(r : ℂ) * antiConeThetaDerivRatioPrinted ν ρ r‖) (𝓝[>] 0) (𝓝 ν) := by
    have h1 := hlim.norm
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0] using h1
  have hdiv_inv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero
  have hnorm_top : Tendsto (fun r : ℝ ↦ ‖antiConeThetaDerivRatioPrinted ν ρ r‖) (𝓝[>] 0) atTop := by
    have hmul := hnorm_lim.pos_mul_atTop hν0 hdiv_inv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      mul_comm r ‖antiConeThetaDerivRatioPrinted ν ρ r‖, mul_inv_cancel_right₀ hr.ne']
  refine ⟨hnorm_top, fun c hc ↦ ?_⟩
  have hnorm_c := hc.norm
  exact not_tendsto_atTop_of_tendsto_nhds hnorm_c hnorm_top

/-- **Note 5.1b (second part, Eq. (49), `:694-697`)**: even after restoring the missing
radial factor `r`, on the anti-cone bound-state domain (`1 < α`, `0 < |λ| < (α - 1) / α`) the
limit `lim_{r → 0⁺} r Θ_ϱ'(r) / Θ_ϱ(r)` equals `±|λ|`, which never equals `deltaCoupling α =
(1 - α) / α` for any extension parameter `ρ : ℝ`. Thus Eq. (49) does not hold in the
`r → 0⁺` limit; the valid Kay--Studer matching holds at finite small radius `a > 0` via
`antiConeLeadLogDeriv_eq_deltaCoupling_iff`. -/
theorem erratum_line695_saepapprox_limit_mismatch {α φ : ℝ} (hα : 1 < α) (m : ℤ)
    (hlam : antiConeOrder α φ m < (α - 1) / α) (ρ : ℝ) :
    let ν := antiConeOrder α φ m
    (∀ L : ℂ,
      Tendsto (fun r : ℝ ↦ (r : ℂ) * deriv (antiConeAsympTheta ν ρ) r /
        antiConeAsympTheta ν ρ r) (𝓝[>] 0) (𝓝 L) →
      L ≠ (deltaCoupling α : ℂ)) ∧
    (-(ν : ℂ) ≠ (deltaCoupling α : ℂ) ∧ (ν : ℂ) ≠ (deltaCoupling α : ℂ)) := by
  intro ν
  have hα0 : 0 < α := by linarith
  have hν0 : 0 < ν := antiConeOrder_pos hα φ m
  have hν1 : ν < 1 := by
    have hlt1 : (α - 1) / α < 1 := by rw [div_lt_one hα0]; linarith
    exact lt_trans hlam hlt1
  have hδ_lt_neg : deltaCoupling α < -ν := by
    rw [deltaCoupling_apply]
    have : (1 - α) / α = -((α - 1) / α) := by ring
    linarith
  have hneg_ne : -(ν : ℂ) ≠ (deltaCoupling α : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  have hpos_ne : (ν : ℂ) ≠ (deltaCoupling α : ℂ) := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    linarith
  refine ⟨fun L hL ↦ ?_, hneg_ne, hpos_ne⟩
  have hlim := antiConeTheta_logDeriv_tendsto hν0 hν1 ρ
  have heq : L = if antiConeThetaLeadNegCoeff ν ρ ≠ 0 then -(ν : ℂ) else (ν : ℂ) :=
    tendsto_nhds_unique hL hlim
  rw [heq]
  split_ifs <;> assumption

/-! ## Section 2: Tables 1–2, Table 2 Row 1 Counterexample, and Full Weyl Trichotomy -/

/-- **Table 1 (`:465-476`)**: complete sign classification of `effectiveAngMomSq α φ m`
across anti-cone (`α > 1`), flat (`α = 1`), and cone (`0 < α < 1`) geometries. -/
theorem table1_angMomSq_classification {α : ℝ} (hα : 0 < α) (φ : ℝ) (m : ℤ) :
    (1 < α → 0 < effectiveAngMomSq α φ m) ∧
    (α = 1 → effectiveAngMomSq α φ m = ((m : ℝ) + φ) ^ 2) ∧
    (α < 1 →
      (effectiveAngMomSq α φ m < 0 ↔ ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) ∧
      (effectiveAngMomSq α φ m = 0 ↔ ((m : ℝ) + φ) ^ 2 = (1 - α ^ 2) / 4) ∧
      (0 < effectiveAngMomSq α φ m ↔ (1 - α ^ 2) / 4 < ((m : ℝ) + φ) ^ 2)) :=
  ⟨fun h1 ↦ effectiveAngMomSq_pos_of_one_lt h1 φ m,
   fun h1 ↦ by subst h1; exact effectiveAngMomSq_alpha_one φ m,
   fun _ ↦
    ⟨effectiveAngMomSq_lt_zero_iff hα φ m,
     effectiveAngMomSq_eq_zero_iff hα φ m,
     effectiveAngMomSq_pos_iff_of_cone hα φ m⟩⟩

/-- **Erratum Table 2 Row 1 (`:482`)**: for every `0 < α < 1`, the delta coupling
`(1 - α) / α` is strictly positive (repulsive), yet whenever `(m + φ)² < (1 - α²) / 4` (for
instance at `α = 1/2, φ = 0, m = 0`), the cone Hamiltonian does NOT yield purely scattering
states: it has deficiency indices `(1, 1)` and supports an infinite `L²` tower of negative-energy
bound states in concrete self-adjoint extensions `coneSelfAdjointExt`. -/
theorem erratum_table2_cone_bound_states {M a α : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    0 < deltaCoupling α ∧
      effectiveAngMomSq α φ m < 0 ∧
      (radialBesselPreOp (effectiveAngMomSq α φ m)).deficiencyIndexPlus = 1 ∧
      (radialBesselPreOp (effectiveAngMomSq α φ m)).deficiencyIndexMinus = 1 ∧
      (Set.range (coneBoundEnergy M a α φ m)).Infinite ∧
      ∀ n : ℤ,
        let E := coneBoundEnergy M a α φ m n
        E < 0 ∧
        IntegrableOn (fun r : ℝ ↦ r * ‖(coneBoundState M E α φ m r : ℂ)‖ ^ 2) (Set.Ioi 0) ∧
        ∃ ρ ∈ Set.Ico 0 (2 * Real.pi),
          ∃ hu : radialBesselImagMode (coneAttractiveOrder α φ m)
              (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
                rw [Complex.ofReal_re, Real.sqrt_pos]
                have := coneBoundEnergy_neg hM ha α φ m n
                nlinarith) ∈
              (coneSelfAdjointExt α φ m ρ).domain,
            coneSelfAdjointExt α φ m ρ
              ⟨radialBesselImagMode (coneAttractiveOrder α φ m)
                (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
                  rw [Complex.ofReal_re, Real.sqrt_pos]
                  have := coneBoundEnergy_neg hM ha α φ m n
                  nlinarith), hu⟩ =
              ((2 * M * E : ℝ) : ℂ) • radialBesselImagMode (coneAttractiveOrder α φ m)
                (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
                  rw [Complex.ofReal_re, Real.sqrt_pos]
                  have := coneBoundEnergy_neg hM ha α φ m n
                  nlinarith) := by
  refine ⟨(deltaCoupling_pos_iff hα0).mpr hα1,
    (effectiveAngMomSq_lt_zero_iff hα0 φ m).mpr hm,
    (coneDeficiencyIndices_eq_one hα0 φ m hm).1,
    (coneDeficiencyIndices_eq_one hα0 φ m hm).2,
    coneBoundEnergy_infinite hM ha hα0 φ m hm, fun n ↦ ?_⟩
  have hE : coneBoundEnergy M a α φ m n < 0 := coneBoundEnergy_neg hM ha α φ m n
  exact ⟨hE, coneBoundState_mem_L2 hM hE α φ m,
    coneBoundState_mem_selfAdjointExt hM hE hα0 φ m hm⟩

/-- **Full Weyl Trichotomy (`:568-576`)**: complete self-adjointness and deficiency-index
classification of `radialBesselPreOp (effectiveAngMomSq α φ m)` across all `(α > 0, φ, m)`,
covering `1 ≤ λ²` (limit-point), `0 ≤ λ² < 1` (limit-circle repulsive/zero, including `λ² = 0`),
and `λ² < 0` (limit-circle attractive with infinite bound-state tower). -/
theorem weyl_trichotomy_radialBessel {α : ℝ} (hα : 0 < α) (φ : ℝ) (m : ℤ) :
    let σ := effectiveAngMomSq α φ m
    let T := radialBesselPreOp σ
    (1 ≤ σ →
      T.IsEssentiallySelfAdjoint ∧ T.HasUniqueSelfAdjointExtension ∧
        T.deficiencyIndexPlus = 0 ∧ T.deficiencyIndexMinus = 0) ∧
    (0 ≤ σ → σ < 1 →
      ¬ T.IsEssentiallySelfAdjoint ∧ ¬ T.HasUniqueSelfAdjointExtension ∧
        T.deficiencyIndexPlus = 1 ∧ T.deficiencyIndexMinus = 1) ∧
    (σ < 0 →
      ¬ T.IsEssentiallySelfAdjoint ∧ ¬ T.HasUniqueSelfAdjointExtension ∧
        T.deficiencyIndexPlus = 1 ∧ T.deficiencyIndexMinus = 1 ∧
        ∀ {M a : ℝ}, 0 < M → 0 < a → (Set.range (coneBoundEnergy M a α φ m)).Infinite) := by
  dsimp only
  set σ : ℝ := effectiveAngMomSq α φ m
  set T := radialBesselPreOp σ
  refine ⟨?_, ?_, ?_⟩
  · intro hσ
    have hESA := (isEssentiallySelfAdjoint_radialBesselPreOp_iff σ).mpr hσ
    have ⟨hP, hM⟩ := (LinearPMap.isEssentiallySelfAdjoint_iff_deficiency_eq_bot
      (radialBesselPreOp_denseDomain σ) (radialBesselPreOp_isFormalAdjoint σ)).mp hESA
    refine ⟨hESA, hESA.hasUniqueSelfAdjointExtension, ?_, ?_⟩ <;>
      simp [T, LinearPMap.deficiencyIndexPlus_def, LinearPMap.deficiencyIndexMinus_def, hP, hM]
  · intro h0 h1
    set ν : ℝ := Real.sqrt σ
    have hν2 : ν ^ 2 = σ := Real.sq_sqrt h0
    have hν1 : |ν| < 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg σ)]
      simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt h0 h1
    have hinf := radialBessel_infinite_selfAdjointExtensions_of_lt_one h1
    refine ⟨hinf.1, hinf.2, ?_, ?_⟩
    · simpa [T, hν2] using deficiencyIndexPlus_radialBesselPreOp_sq hν1
    · simpa [T, hν2] using deficiencyIndexMinus_radialBesselPreOp_sq hν1
  · intro hneg
    have hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4 :=
      (effectiveAngMomSq_lt_zero_iff hα φ m).mp hneg
    have hinf := radialBessel_infinite_selfAdjointExtensions_of_lt_one (hneg.trans zero_lt_one)
    obtain ⟨hP, hM⟩ := coneDeficiencyIndices_eq_one hα φ m hm
    exact ⟨hinf.1, hinf.2, hP, hM, fun hM0 ha0 ↦
      coneBoundEnergy_infinite hM0 ha0 hα φ m hm⟩

/-! ## Section 3: Smoothness, End-to-End 3D Pipelines, and Joint Non-Vacuity Witnesses -/

theorem antiConeBoundState_contDiffAt {M E : ℝ} (hM : 0 < M) (hE : E < 0) (α φ : ℝ) (m : ℤ)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (antiConeBoundState M E α φ m) r := by
  set κ : ℝ := Real.sqrt (-2 * M * E)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hz_re : 0 < ((κ : ℂ) * (r : ℂ)).re := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hκ hr
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcd_C : ContDiffAt ℂ ⊤ (Complex.besselK (antiConeOrder α φ m)) ((κ : ℂ) * (r : ℂ)) :=
    (Complex.contDiffOn_besselK (antiConeOrder α φ m)).contDiffAt (hopen.mem_nhds hz_re)
  have hcd_R : ContDiffAt ℝ ⊤ (Complex.besselK (antiConeOrder α φ m)) ((κ : ℂ) * (r : ℂ)) :=
    hcd_C.restrict_scalars ℝ
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ (κ : ℂ) * (s : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hfn : antiConeBoundState M E α φ m =
      fun s : ℝ ↦ Complex.besselK (antiConeOrder α φ m) ((κ : ℂ) * (s : ℂ)) := by
    ext s; exact antiConeBoundState_def M E α φ m s
  rw [hfn]
  exact ((hcd_R.comp r (hlin.contDiffAt (x := r))).of_le (by simp))

theorem coneBoundState_contDiffAt {M E : ℝ} (hM : 0 < M) (hE : E < 0) (α φ : ℝ) (m : ℤ)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ (coneBoundState M E α φ m s : ℂ)) r := by
  set κ : ℝ := Real.sqrt (-2 * M * E)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hcd_b : ContDiffAt ℝ ∞ (Real.besselKImag (coneAttractiveOrder α φ m)) (κ * r) :=
    (Real.contDiffOn_besselKImag_Ioi (coneAttractiveOrder α φ m)).contDiffAt
      (isOpen_Ioi.mem_nhds (mul_pos hκ hr))
  have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ κ * s) := contDiff_const.mul contDiff_id
  have hcomp : ContDiffAt ℝ ∞ (fun s : ℝ ↦ coneBoundState M E α φ m s) r := by
    have hfn : coneBoundState M E α φ m =
        fun s : ℝ ↦ Real.besselKImag (coneAttractiveOrder α φ m) (κ * s) := by
      ext s; exact coneBoundState_def M E α φ m s
    rw [hfn]
    exact hcd_b.comp r (hlin.contDiffAt (x := r))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp r hcomp).of_le (by simp)

private lemma contDiffAt_mode_prod (m : ℤ) {f : ℝ → ℂ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f (x 0)) :
    ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * f (y 0))
      x := by
  have hproj0 : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt
  have h0 : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ f (y 0)) x := hf.comp x hproj0
  have h1 : ContDiff ℝ 2 (fun y : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ))) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)).cexp
  exact (h1.contDiffAt (x := x)).mul h0

private lemma coneCoordMetric_diff (α : ℝ) (x : Fin 2 → ℝ) :
    ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ coneCoordMetric α y i j) x := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> simp only [coneCoordMetric_apply, ↓reduceIte, Fin.isValue]
  · exact differentiableAt_const 1
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact ((differentiableAt_const α).mul (differentiableAt_apply 0 x)).pow 2

/-- **Section 3 → 4 Reduction (Eq. (22) → Eq. (29), `:500–508`)**:
restricting the stationary cone Schrödinger operator `stationaryConeSchrodingerOp` at constant
radius `r = R ≠ 0` to a purely azimuthal `C²` wavefunction `χ_S(r, θ) = χ(θ)` reduces the
eigenvalue equation `H_S χ_S = E χ_S` pointwise to the constant-coefficient azimuthal ODE
`χ''(θ) + 2 i φ χ'(θ) + circularEnergyParam M α R φ E · χ(θ) = 0`. -/
theorem stationaryConeSchrodingerOp_circular_reduction {M α R φ E θ : ℝ} (hM : M ≠ 0)
    (hα : α ≠ 0) (hR : R ≠ 0) {χ : ℝ → ℂ} (hχ : ContDiffAt ℝ 2 χ θ) :
    stationaryConeSchrodingerOp M α φ (fun y ↦ χ (y 1)) ![R, θ] = (E : ℂ) * χ θ ↔
      deriv (deriv χ) θ + 2 * Complex.I * (φ : ℂ) * deriv χ θ +
        (circularEnergyParam M α R φ E : ℂ) * χ θ = 0 := by
  set x : Fin 2 → ℝ := ![R, θ]
  have hx0 : x 0 = R := rfl
  have hx1 : x 1 = θ := rfl
  have hχ_nhds : ∀ᶠ t in nhds θ, DifferentiableAt ℝ χ t := by
    have h1 : ContDiffAt ℝ 1 χ θ := hχ.of_le (by norm_num)
    exact (h1.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt one_ne_zero
  have hχ_y_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ χ (y 1) :=
    (continuous_apply (1 : Fin 2)).continuousAt.eventually (by simpa [hx1] using hχ_nhds)
  have hfd_y : ∀ y : Fin 2 → ℝ, DifferentiableAt ℝ χ (y 1) →
      HasFDerivAt (fun z : Fin 2 → ℝ ↦ χ (z 1))
        ((fderiv ℝ χ (y 1)).comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 2 ↦ ℝ) 1)) y := fun y hy ↦
    hy.hasFDerivAt.comp y (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) y)
  have hpd0_nhds : (fun y ↦ partialDeriv2D 0 (fun z ↦ χ (z 1)) y) =ᶠ[nhds x] fun _ ↦ (0 : ℂ) := by
    filter_upwards [hχ_y_nhds] with y hy
    rw [partialDeriv2D_apply, (hfd_y y hy).fderiv]
    simp
  have hpd1_nhds : (fun y ↦ partialDeriv2D 1 (fun z ↦ χ (z 1)) y) =ᶠ[nhds x]
      fun y ↦ deriv χ (y 1) := by
    filter_upwards [hχ_y_nhds] with y hy
    rw [partialDeriv2D_apply, (hfd_y y hy).fderiv]
    simp [fderiv_eq_smul_deriv]
  have hpd0_x : partialDeriv2D 0 (fun z ↦ χ (z 1)) x = 0 := hpd0_nhds.self_of_nhds
  have hpd1_x : partialDeriv2D 1 (fun z ↦ χ (z 1)) x = deriv χ θ := by
    simpa [hx1] using hpd1_nhds.self_of_nhds
  have hpd00_x : partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 (fun z ↦ χ (z 1)) y) x = 0 := by
    rw [partialDeriv2D_apply, hpd0_nhds.fderiv_eq]
    simp
  have hdχ : DifferentiableAt ℝ (deriv χ) θ := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ χ) θ :=
      (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : deriv χ = fun t ↦ fderiv ℝ χ t 1 := by
      ext t; rw [fderiv_eq_smul_deriv]; simp
    rw [heq]
    exact hfd.clm_apply (differentiableAt_const (1 : ℝ))
  have hpd11_x : partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 (fun z ↦ χ (z 1)) y) x =
      deriv (deriv χ) θ := by
    rw [partialDeriv2D_apply, hpd1_nhds.fderiv_eq]
    have hd_at : HasFDerivAt (deriv χ) (fderiv ℝ (deriv χ) θ) (x 1) := by
      simpa [hx1] using hdχ.hasFDerivAt
    have hd := hd_at.comp x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) x)
    change fderiv ℝ (deriv χ ∘ fun y : Fin 2 → ℝ ↦ y 1) x (Pi.single 1 1) = deriv (deriv χ) θ
    rw [hd.fderiv]
    simp [fderiv_eq_smul_deriv]
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hfac : -(2 * (M : ℂ) * ((α : ℂ) * (R : ℂ)) ^ 2) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 hMC) (pow_ne_zero 2 (mul_ne_zero hαC hRC)))
  rw [stationaryConeSchrodingerOp_apply]
  change -(2 * (M : ℂ))⁻¹ *
      (partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 (fun z ↦ χ (z 1)) y) x +
        (x 0 : ℂ)⁻¹ * partialDeriv2D 0 (fun z ↦ χ (z 1)) x +
        (((α : ℂ) * (x 0 : ℂ)) ^ 2)⁻¹ *
          (partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 (fun z ↦ χ (z 1)) y) x +
            2 * Complex.I * (φ : ℂ) * partialDeriv2D 1 (fun z ↦ χ (z 1)) x -
            (φ : ℂ) ^ 2 * χ (x 1)) +
        ((1 - α ^ 2 : ℝ) : ℂ) / (4 * ((α : ℂ) * (x 0 : ℂ)) ^ 2) * χ (x 1)) = (E : ℂ) * χ θ ↔ _
  rw [hpd00_x, hpd0_x, hpd11_x, hpd1_x, hx0, hx1, circularEnergyParam_def]
  push_cast
  have hLHS :
      -(2 * (M : ℂ) * ((α : ℂ) * (R : ℂ)) ^ 2) *
          (-(2 * (M : ℂ))⁻¹ *
            (0 + (R : ℂ)⁻¹ * 0 +
              (((α : ℂ) * (R : ℂ)) ^ 2)⁻¹ *
                (deriv (deriv χ) θ + 2 * Complex.I * (φ : ℂ) * deriv χ θ -
                  (φ : ℂ) ^ 2 * χ θ) +
              (1 - (α : ℂ) ^ 2) / (4 * ((α : ℂ) * (R : ℂ)) ^ 2) * χ θ)) =
        deriv (deriv χ) θ + 2 * Complex.I * (φ : ℂ) * deriv χ θ - (φ : ℂ) ^ 2 * χ θ +
          (1 - (α : ℂ) ^ 2) / 4 * χ θ := by
    field_simp [hMC, hαC, hRC]
    ring
  constructor
  · intro heq
    have hm := congrArg (fun z : ℂ ↦ -(2 * (M : ℂ) * ((α : ℂ) * (R : ℂ)) ^ 2) * z) heq
    rw [hLHS] at hm
    linear_combination hm
  · intro hode
    apply mul_left_cancel₀ hfac
    rw [hLHS]
    linear_combination hode

/-- Global Section 3 → 4 reduction: for `C²` angular wavefunctions `χ : ℝ → ℂ` and `M, α, R ≠ 0`,
`fun y ↦ χ (y 1)` solves the stationary cone Schrödinger eigenvalue equation at radius `r = R` for
all angles `θ` iff `χ` solves `circularAzimuthalODE φ (circularEnergyParam M α R φ E) χ`. -/
theorem stationaryConeSchrodingerOp_circular_reduction_iff {M α R φ E : ℝ} (hM : M ≠ 0)
    (hα : α ≠ 0) (hR : R ≠ 0) {χ : ℝ → ℂ} (hχ : ContDiff ℝ 2 χ) :
    (∀ θ : ℝ, stationaryConeSchrodingerOp M α φ (fun y ↦ χ (y 1)) ![R, θ] = (E : ℂ) * χ θ) ↔
      circularAzimuthalODE φ (circularEnergyParam M α R φ E) χ := by
  have hdiff : ∀ θ : ℝ, DifferentiableAt ℝ χ θ ∧ DifferentiableAt ℝ (deriv χ) θ := fun θ ↦ by
    refine ⟨(hχ.contDiffAt.differentiableAt (by simp)), ?_⟩
    have hfd : DifferentiableAt ℝ (fderiv ℝ χ) θ :=
      (hχ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : deriv χ = fun t ↦ fderiv ℝ χ t 1 := by
      ext t; rw [fderiv_eq_smul_deriv]; simp
    rw [heq]
    exact hfd.clm_apply (differentiableAt_const (1 : ℝ))
  rw [circularAzimuthalODE_iff]
  constructor
  · intro h
    refine ⟨hdiff, fun θ ↦ ?_⟩
    exact (stationaryConeSchrodingerOp_circular_reduction hM hα hR hχ.contDiffAt).mp (h θ)
  · rintro ⟨_, hode⟩ θ
    exact (stationaryConeSchrodingerOp_circular_reduction hM hα hR hχ.contDiffAt).mpr (hode θ)

/-- **End-to-End Pipeline 1 (Circular Path, Sections 3–4)**: for any `M, α, R > 0`, `m : ℤ`, and
`A ≠ 0`, `χ_S(θ) = A exp(i m θ)` is `2π`-periodic, solves the stationary cone Schrödinger equation
Eq. (22) restricted to `r = R` and equivalently the azimuthal ODE Eq. (29) at
energy `circularRingEnergy M α R φ m`, which splits into the rescaled angular kinetic energy and
the cone/anti-cone curvature potential shift. -/
theorem paper_end_to_end_circular_path {M α R : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    (φ : ℝ) (m : ℤ) {A : ℂ} (hA : A ≠ 0) :
    let χ : ℝ → ℂ := fun θ ↦ A * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ))
    let E := circularRingEnergy M α R φ m
    Function.Periodic χ (2 * Real.pi) ∧
      (∀ θ : ℝ, stationaryConeSchrodingerOp M α φ (fun y ↦ χ (y 1)) ![R, θ] = (E : ℂ) * χ θ) ∧
      circularAzimuthalODE φ (circularEnergyParam M α R φ E) χ ∧
      E = ((m : ℝ) + φ) ^ 2 / (2 * M * α ^ 2 * R ^ 2) + regularGeomPotential M α R := by
  have hχ : ContDiff ℝ 2 (fun θ : ℝ ↦ A * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ))) :=
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  have hode : circularAzimuthalODE φ (circularEnergyParam M α R φ (circularRingEnergy M α R φ m))
      (fun θ ↦ A * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ))) :=
    (circularAzimuthal_eigenenergy_iff hM hα hR hA m).mpr rfl
  refine ⟨(periodic_exp_two_pi_iff hA (m : ℝ)).mpr ⟨m, rfl⟩,
    (stationaryConeSchrodingerOp_circular_reduction_iff hM.ne' hα.ne' hR.ne' hχ).mpr hode,
    hode, ?_⟩
  rw [circularRingEnergy_curvature_shift hM.ne' hα.ne' hR.ne', regularGeomPotential_apply]
  ring

/-- **End-to-End Pipeline 2 (Anti-Cone Bound State, Sections 2, 3, and 5.1)**: under
`0 < M, 0 < Q, 0 < a, 1 < α` and `0 < |λ| < (α - 1) / α`, `E = antiConeBoundEnergy M a α φ m`
is negative, satisfies the repaired matching equation, corresponds to an `L²` eigenvector of a
unique self-adjoint extension `antiConeSelfAdjointExt`, and lifts to an exact 3D thin-layer
Schrödinger eigenfunction away from `r = 0`. -/
theorem paper_end_to_end_antiCone_bound_state {M Q a α φ : ℝ} (hM : 0 < M) (hQ : 0 < Q)
    (ha : 0 < a) (hα : 1 < α) (m : ℤ)
    (hlam1 : antiConeOrder α φ m < (α - 1) / α) :
    let E : ℝ := antiConeBoundEnergy M a α φ m
    let ν : ℝ := antiConeOrder α φ m
    let hlam : effectiveAngMomSq α φ m < 1 :=
      (abs_antiConeOrder_lt_one_iff hα φ m).mp
        (by rw [abs_of_pos (antiConeOrder_pos hα φ m)]
            exact lt_of_lt_of_le hlam1 (by rw [div_le_one (by linarith)]; linarith))
    E < 0 ∧
      antiConeLeadLogDeriv M E a ν = deltaCoupling α ∧
      IntegrableOn (fun r : ℝ ↦ r * ‖antiConeBoundState M E α φ m r‖ ^ 2) (Set.Ioi 0) ∧
      (∃! ρ : ℝ, ρ ∈ Set.Ico 0 (2 * Real.pi) ∧
        ∃ hu : radialBesselMode ν ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
            (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
              rw [Complex.ofReal_re, Real.sqrt_pos]
              have := antiConeBoundEnergy_neg hM ha hα m (antiConeOrder_pos hα φ m) hlam1
              nlinarith) ∈
            (antiConeSelfAdjointExt α φ m hα hlam ρ).domain,
          antiConeSelfAdjointExt α φ m hα hlam ρ ⟨_, hu⟩ = ((2 * M * E : ℝ) : ℂ) •
            radialBesselMode ν ((abs_antiConeOrder_lt_one_iff hα φ m).mpr hlam)
              (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
                rw [Complex.ofReal_re, Real.sqrt_pos]
                have := antiConeBoundEnergy_neg hM ha hα m (antiConeOrder_pos hα φ m) hlam1
                nlinarith)) ∧
      ∀ (Vlam : ℝ → ℝ) (ψN : ℝ → ℂ) (EN : ℝ) (q : Fin 3 → ℝ),
        0 < q 0 → ContDiffAt ℝ 2 ψN (q 2) →
        normalHamOp M Vlam ψN (q 2) = (EN : ℂ) * ψN (q 2) →
        let χ : (Fin 2 → ℝ) → ℂ := fun y ↦
          Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * antiConeBoundState M E α φ m (y 0)
        let ψ : (Fin 3 → ℝ) → ℂ := fun p ↦ χ (fun k ↦ p k.castSucc) * ψN (p 2)
        coulombGaugeOp (coneCoordMetric α) (abCovariantPotential φ Q) (fun _ ↦ 0)
            (fun y ↦ antiConeMeanCurvature α (y 0)) q = 0 ∧
          surfaceHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q)
              (fun y ↦ regularGeomPotential M α (y 0)) 0 χ (fun k ↦ q k.castSucc) =
            (E : ℂ) * χ (fun k ↦ q k.castSucc) ∧
          thinLayerHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q) (fun _ ↦ 0)
              (fun y ↦ regularGeomPotential M α (y 0)) 0 Vlam ψ q =
            ((E + EN : ℝ) : ℂ) * ψ q := by
  dsimp only
  have hlam0 : 0 < antiConeOrder α φ m := antiConeOrder_pos hα φ m
  have hE : antiConeBoundEnergy M a α φ m < 0 := antiConeBoundEnergy_neg hM ha hα m hlam0 hlam1
  have hlam : effectiveAngMomSq α φ m < 1 :=
    (abs_antiConeOrder_lt_one_iff hα φ m).mp
      (by
        rw [abs_of_pos hlam0]
        exact lt_of_lt_of_le hlam1 (by rw [div_le_one (by linarith)]; linarith))
  refine ⟨hE,
    (antiConeLeadLogDeriv_eq_deltaCoupling_iff hM hE ha hα m hlam0 hlam1).mpr rfl,
    (antiConeBoundState_mem_L2_iff hM hE hα m).mpr hlam,
    antiConeBoundState_mem_selfAdjointExt hM hE hα m hlam, ?_⟩
  intro Vlam ψN EN q hq0 hN heigN
  set x : Fin 2 → ℝ := fun k ↦ q k.castSucc
  have hx0 : 0 < x 0 := hq0
  have hf_cd : ContDiffAt ℝ 2 (antiConeBoundState M (antiConeBoundEnergy M a α φ m) α φ m) (x 0) :=
    antiConeBoundState_contDiffAt hM hE α φ m hx0
  have hχ_cd := contDiffAt_mode_prod m hf_cd
  have hsurf_eq := surfaceHamOp_cone_eq_stationaryConeSchrodingerOp (M := M) (Q := Q) (α := α)
    (φ := φ) hM.ne' hQ.ne' (by linarith) hx0 hχ_cd
  have heig_surf : surfaceHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q)
      (fun y ↦ regularGeomPotential M α (y 0)) 0
      (fun y ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) *
        antiConeBoundState M (antiConeBoundEnergy M a α φ m) α φ m (y 0)) x =
      (antiConeBoundEnergy M a α φ m : ℂ) *
        (Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) *
          antiConeBoundState M (antiConeBoundEnergy M a α φ m) α φ m (x 0)) := by
    have hx_vec : x = ![x 0, x 1] := by ext k; fin_cases k <;> rfl
    rw [show (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 0 from rfl, hsurf_eq, hx_vec]
    exact (stationaryConeSchrodingerOp_eigen_iff hM.ne' (by linarith) hx0.ne' m hf_cd
      (x 1)).mpr (antiConeBoundState_solves_ODE hM hE hα m hx0)
  have hdet : 0 < (coneCoordMetric α x).det := by
    rw [coneCoordMetric_det]; exact sq_pos_of_ne_zero (mul_ne_zero (by linarith) hx0.ne')
  refine ⟨abCovariantPotential_coulombGauge φ Q _ α q (by linarith) hq0, heig_surf,
    thinLayerHamOp_stationary_eigen M Q (antiConeBoundEnergy M a α φ m) EN
      (coneCoordMetric α) (abCovariantPotential φ Q)
      (fun y ↦ regularGeomPotential M α (y 0)) 0 Vlam hχ_cd (coneCoordMetric_diff α x) hdet hN
      heig_surf heigN⟩

/-- **End-to-End Pipeline 3 (Cone Infinite Tower, Sections 2, 3, and 5.2)**: under
`0 < M, 0 < Q, 0 < a, 0 < α < 1`, and `(m + φ)² < (1 - α²) / 4`, the discrete tower
`E_n = coneBoundEnergy M a α φ m n` (`n : ℤ`) is strictly decreasing and infinite, solves the
repaired matching condition, gives `L²` eigenvectors of self-adjoint extensions
`coneSelfAdjointExt`, and lifts to exact 3D thin-layer Schrödinger eigenfunctions away from
`r = 0`. -/
theorem paper_end_to_end_cone_tower {M Q a α : ℝ} (hM : 0 < M) (hQ : 0 < Q) (ha : 0 < a)
    (hα0 : 0 < α) (hα1 : α < 1) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    StrictAnti (coneBoundEnergy M a α φ m) ∧
      (Set.range (coneBoundEnergy M a α φ m)).Infinite ∧
      ∀ n : ℤ,
        let E := coneBoundEnergy M a α φ m n
        E < 0 ∧
        coneLogDerivLHS M E a (coneAttractiveOrder α φ m) = deltaCoupling α ∧
        IntegrableOn (fun r : ℝ ↦ r * ‖(coneBoundState M E α φ m r : ℂ)‖ ^ 2) (Set.Ioi 0) ∧
        (∃ ρ ∈ Set.Ico 0 (2 * Real.pi),
          ∃ hu : radialBesselImagMode (coneAttractiveOrder α φ m)
              (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
                rw [Complex.ofReal_re, Real.sqrt_pos]
                have := coneBoundEnergy_neg hM ha α φ m n
                nlinarith) ∈
              (coneSelfAdjointExt α φ m ρ).domain,
            coneSelfAdjointExt α φ m ρ ⟨_, hu⟩ = ((2 * M * E : ℝ) : ℂ) •
              radialBesselImagMode (coneAttractiveOrder α φ m)
                (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
                  rw [Complex.ofReal_re, Real.sqrt_pos]
                  have := coneBoundEnergy_neg hM ha α φ m n
                  nlinarith)) ∧
        ∀ (Vlam : ℝ → ℝ) (ψN : ℝ → ℂ) (EN : ℝ) (q : Fin 3 → ℝ),
          0 < q 0 → ContDiffAt ℝ 2 ψN (q 2) →
          normalHamOp M Vlam ψN (q 2) = (EN : ℂ) * ψN (q 2) →
          let χ : (Fin 2 → ℝ) → ℂ := fun y ↦
            Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * (coneBoundState M E α φ m (y 0) : ℂ)
          let ψ : (Fin 3 → ℝ) → ℂ := fun p ↦ χ (fun k ↦ p k.castSucc) * ψN (p 2)
          coulombGaugeOp (coneCoordMetric α) (abCovariantPotential φ Q) (fun _ ↦ 0)
              (fun y ↦ coneMeanCurvature α (y 0)) q = 0 ∧
            surfaceHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q)
                (fun y ↦ regularGeomPotential M α (y 0)) 0 χ (fun k ↦ q k.castSucc) =
              (E : ℂ) * χ (fun k ↦ q k.castSucc) ∧
            thinLayerHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q) (fun _ ↦ 0)
                (fun y ↦ regularGeomPotential M α (y 0)) 0 Vlam ψ q =
              ((E + EN : ℝ) : ℂ) * ψ q := by
  refine ⟨coneBoundEnergy_strictAnti hM ha hα0 φ m hm,
    coneBoundEnergy_infinite hM ha hα0 φ m hm, fun n ↦ ?_⟩
  set E : ℝ := coneBoundEnergy M a α φ m n
  have hE : E < 0 := coneBoundEnergy_neg hM ha α φ m n
  refine ⟨hE,
    (coneLogDerivLHS_eq_deltaCoupling_iff hM hE ha hα0 hα1 φ m hm).mpr ⟨n, rfl⟩,
    coneBoundState_mem_L2 hM hE α φ m,
    coneBoundState_mem_selfAdjointExt hM hE hα0 φ m hm, ?_⟩
  intro Vlam ψN EN q hq0 hN heigN
  set x : Fin 2 → ℝ := fun k ↦ q k.castSucc
  have hx0 : 0 < x 0 := hq0
  have hf_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ (coneBoundState M E α φ m s : ℂ)) (x 0) :=
    coneBoundState_contDiffAt hM hE α φ m hx0
  have hχ_cd := contDiffAt_mode_prod m hf_cd
  have hsurf_eq := surfaceHamOp_cone_eq_stationaryConeSchrodingerOp (M := M) (Q := Q) (α := α)
    (φ := φ) hM.ne' hQ.ne' hα0 hx0 hχ_cd
  have heig_surf : surfaceHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q)
      (fun y ↦ regularGeomPotential M α (y 0)) 0
      (fun y ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) *
        (coneBoundState M E α φ m (y 0) : ℂ)) x =
      (E : ℂ) * (Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) *
        (coneBoundState M E α φ m (x 0) : ℂ)) := by
    have hx_vec : x = ![x 0, x 1] := by ext k; fin_cases k <;> rfl
    rw [show (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 0 from rfl, hsurf_eq, hx_vec]
    exact (stationaryConeSchrodingerOp_eigen_iff hM.ne' hα0.ne' hx0.ne' m hf_cd
      (x 1)).mpr (coneBoundState_solves_ODE hM hE hα0 φ m hm hx0)
  have hdet : 0 < (coneCoordMetric α x).det := by
    rw [coneCoordMetric_det]; exact sq_pos_of_ne_zero (mul_ne_zero hα0.ne' hx0.ne')
  refine ⟨abCovariantPotential_coulombGauge φ Q _ α q hα0 hq0, heig_surf,
    thinLayerHamOp_stationary_eigen M Q E EN (coneCoordMetric α) (abCovariantPotential φ Q)
      (fun y ↦ regularGeomPotential M α (y 0)) 0 Vlam hχ_cd (coneCoordMetric_diff α x) hdet hN
      heig_surf heigN⟩

/-- **Joint Non-Vacuity Witness**: confirms all four regimes of the paper (`α > 1` anti-cone bound
state, `0 < α < 1` cone infinite tower, `λ² = 0` threshold, and `λ² ≥ 1` limit-point unique
self-adjoint extension) are simultaneously realized on concrete parameters. -/
theorem paper_hypotheses_nonvacuous :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ antiConeOrder 2 0 0 < (2 - 1 : ℝ) / 2 ∧
      antiConeBoundEnergy 1 1 2 0 0 < 0) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (((0 : ℤ) : ℝ) + (1 / 4 : ℝ)) ^ 2 < (1 - (1 / 2 : ℝ) ^ 2) / 4 ∧
      (Set.range (coneBoundEnergy 1 1 (1 / 2) (1 / 4) 0)).Infinite) ∧
    ((0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 ∧ effectiveAngMomSq (3 / 5) (2 / 5) 0 = 0 ∧
      (radialBesselPreOp (effectiveAngMomSq (3 / 5) (2 / 5) 0)).deficiencyIndexPlus = 1) ∧
    (1 ≤ effectiveAngMomSq 1 0 1 ∧
      (radialBesselPreOp (effectiveAngMomSq 1 0 1)).IsEssentiallySelfAdjoint) := by
  have hlam_ac : antiConeOrder 2 0 0 = Real.sqrt 3 / 4 := by
    rw [antiConeOrder_def, effectiveAngMomSq_apply, show (4 * (((0 : ℤ) : ℝ) + 0) ^ 2 -
      (1 - (2 : ℝ) ^ 2)) / (4 * (2 : ℝ) ^ 2) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlam_lt : antiConeOrder 2 0 0 < (2 - 1 : ℝ) / 2 := by
    rw [hlam_ac]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hE_ac : antiConeBoundEnergy 1 1 2 0 0 < 0 :=
    antiConeBoundEnergy_neg one_pos one_pos (by norm_num) 0 (antiConeOrder_pos (by norm_num) 0 0)
      hlam_lt
  have hcone_hm : (((0 : ℤ) : ℝ) + (1 / 4 : ℝ)) ^ 2 < (1 - (1 / 2 : ℝ) ^ 2) / 4 := by norm_num
  have hzero : effectiveAngMomSq (3 / 5) (2 / 5) 0 = 0 := by
    rw [effectiveAngMomSq_apply]; norm_num
  have hweyl0 := (weyl_trichotomy_radialBessel (show (0 : ℝ) < 3 / 5 by norm_num) (2 / 5) 0).2.1
    hzero.ge (hzero.trans_lt zero_lt_one)
  have hone : 1 ≤ effectiveAngMomSq 1 0 1 := by
    rw [effectiveAngMomSq_apply]; norm_num
  refine ⟨⟨one_pos, by norm_num, hlam_lt, hE_ac⟩,
    ⟨by norm_num, by norm_num, hcone_hm,
      coneBoundEnergy_infinite one_pos one_pos (by norm_num) (1 / 4) 0 hcone_hm⟩,
    ⟨by norm_num, by norm_num, hzero, hweyl0.2.2.1⟩,
    ⟨hone, (radialBesselPreOp_isEssentiallySelfAdjoint_iff 1 0 1).mpr hone⟩⟩

end Papers.arxiv_1502_07151

end
