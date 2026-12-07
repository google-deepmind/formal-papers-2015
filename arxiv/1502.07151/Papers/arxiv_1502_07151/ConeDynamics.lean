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

public import Papers.arxiv_1502_07151.AntiConeDynamics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrderAsymptotics
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrderBasis

import PaperLib.Analysis.Fourier.KontorovichLebedev.MacdonaldComplex
import PaperLib.Analysis.UnboundedOperator.Deficiency
import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtensions
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum Dynamics and Infinite Bound-State Tower on a Cone (Section 5.2)

This module formalizes Section 5.2 (`cone-rev2.tex:751-849`) of Silva, Ulhoa, Andrade,
Filgueiras, and Amorin (`arXiv:1502.07151v2`), analyzing a particle on a cone (`0 < α < 1`)
in the attractive inverse-square regime `λ² < 0` (`(m + φ)² < (1 - α²) / 4`):

1. **Operator sign & deficiency analysis (`:753-783`)**:
   - Positive imaginary-order index `τ = √(-λ²) > 0`, deficiency indices `(1, 1)`, and
     self-adjoint extensions `coneSelfAdjointExt`.
   - **Note 5.2a (Eqs. (56)–(60))**: printed `\tilde{h}_0` flips the sign of
     `λ² / r²`, turning the attractive potential into a repulsive one; also logs lowercase `m`
     vs mass `M` in Eq. (58).
2. **Imaginary-order Gamma polar form, Eq. (62), and eigenfunction membership (`:766-797`)**:
   - Polar factorization of `Γ(1 ± i τ)` (Eq. (61)), connection formula, small-argument asymptotic
     Eq. (62) (`Real.besselKImagAsymp`), and bound-state membership in a concrete self-adjoint
     extension `coneSelfAdjointExt`.
3. **Boundary condition & infinite negative-energy bound-state tower (`:798-849`)**:
   - Exact solution family `{E_n}_{n ∈ ℤ}` (`coneBoundEnergy`) to the repaired logarithmic
     derivative matching equation (`|\lambda| cot(|\lambda| ln(a √(-2 M E)/2) - γ_{|λ|}) =
     (1 - α)/α`).
   - **Note 5.2b (Eqs. (63), (65))**: missing `a` (`r`) factor before `ξ'/ξ`.
   - **Note 5.2c (Eqs. (64), (66)–(68))**: phase sign flip `+ γ_{|λ|}` vs `- γ_{|λ|}` from
     Eq. (62).
   - **Note 5.2d (Eq. (69))**: negative radicand `(m + φ)² - (1 - α²) / 4`,
     inverted `α` placement, and misplaced `- γ_{|λ|}` inside `cot⁻¹(...)`.
   - **Note 5.2e (`:844-848`)**: non-zero `m + φ` modes admit `λ² < 0` (e.g. `α = 1/2,
     φ = 1/4, m = 0`), and every `λ² < 0` mode admits an infinite Efimov-like tower `{E_n}_{n ∈ ℤ}`
     of bound-state energies rather than a single bound state.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology InnerProductSpace LinearPMap Real

namespace Papers.arxiv_1502_07151

/-! ## Section 1: Attractive-Regime Order, Deficiency Indices, and Erratum 5.2a -/

/-- Positive imaginary-order parameter `τ = √(-λ²) > 0` for the cone (`0 < α < 1`,
`(m + φ)² < (1 - α²) / 4`). -/
def coneAttractiveOrder (α φ : ℝ) (m : ℤ) : ℝ :=
  Real.sqrt (-effectiveAngMomSq α φ m)

theorem coneAttractiveOrder_def (α φ : ℝ) (m : ℤ) :
    coneAttractiveOrder α φ m = Real.sqrt (-effectiveAngMomSq α φ m) := by rfl

theorem coneAttractiveOrder_pos {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    0 < coneAttractiveOrder α φ m :=
  Real.sqrt_pos.mpr (neg_pos.mpr ((effectiveAngMomSq_lt_zero_iff hα0 φ m).mpr hm))

theorem coneAttractiveOrder_sq {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    coneAttractiveOrder α φ m ^ 2 = -effectiveAngMomSq α φ m :=
  Real.sq_sqrt (neg_nonneg.mpr ((effectiveAngMomSq_lt_zero_iff hα0 φ m).mpr hm).le)

theorem coneAttractiveOrder_formula {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 ≤ (1 - α ^ 2) / 4) :
    coneAttractiveOrder α φ m = Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2) / α := by
  rw [coneAttractiveOrder_def, effectiveAngMomSq_apply]
  have hrad : -((4 * ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2)) / (4 * α ^ 2)) =
      ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2) / α ^ 2 := by
    field_simp [hα0.ne']; ring
  rw [hrad, Real.sqrt_div (by linarith), Real.sqrt_sq hα0.le]

/-- Literal printed differential operator `\tilde{h}_0` from Eq. (57) (`:761-764`). -/
def tildeH0Printed (lamSq : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r - ((lamSq : ℂ) / (r : ℂ) ^ 2) * f r

theorem tildeH0Printed_eq_radialBesselDiffOp_neg (lamSq : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    tildeH0Printed lamSq f r = radialBesselDiffOp (-lamSq) f r := by
  simp only [tildeH0Printed, radialBesselDiffOp_apply, Complex.ofReal_neg]
  ring

/-- Deficiency indices `(n_+, n_-) = (1, 1)` on the cone in the attractive regime `λ² < 0`. -/
theorem coneDeficiencyIndices_eq_one {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    (radialBesselPreOp (effectiveAngMomSq α φ m)).deficiencyIndexPlus = 1 ∧
      (radialBesselPreOp (effectiveAngMomSq α φ m)).deficiencyIndexMinus = 1 := by
  set τ : ℝ := coneAttractiveOrder α φ m
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hsq : -(τ ^ 2) = effectiveAngMomSq α φ m := by
    rw [coneAttractiveOrder_sq hα0 φ m hm, neg_neg]
  refine ⟨?_, ?_⟩
  · simpa [hsq] using deficiencyIndexPlus_radialBesselPreOp_neg_sq hτ
  · simpa [hsq] using deficiencyIndexMinus_radialBesselPreOp_neg_sq hτ

/-- One-parameter self-adjoint extension `\tilde{h}_{0, \tilde{\varrho}}` on the cone. -/
def coneSelfAdjointExt (α φ : ℝ) (m : ℤ) (ρ : ℝ) :
    Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure :=
  radialBesselImagSelfAdjointExt (coneAttractiveOrder α φ m) ρ

theorem isSelfAdjoint_coneSelfAdjointExt {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) (ρ : ℝ) :
    IsSelfAdjoint (coneSelfAdjointExt α φ m ρ) :=
  isSelfAdjoint_radialBesselImagSelfAdjointExt
    (coneAttractiveOrder_pos hα0 φ m hm).ne' ρ

theorem mem_coneSelfAdjointExt_domain_iff {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) (ρ : ℝ) (u : Lp ℂ 2 radialWeightMeasure) :
    u ∈ (coneSelfAdjointExt α φ m ρ).domain ↔
      ∃ f0 ∈ (radialBesselPreOp (-(coneAttractiveOrder α φ m ^ 2))).closure.domain, ∃ c : ℂ,
        u = f0 + c •
          (radialBesselImagMode (coneAttractiveOrder α φ m)
              Complex.re_exp_neg_I_mul_pi_div_four_pos.1 +
            Complex.exp (Complex.I * (ρ : ℂ)) •
              radialBesselImagMode (coneAttractiveOrder α φ m)
                Complex.re_exp_I_mul_pi_div_four_pos.1) :=
  mem_radialBesselImagSelfAdjointExt_domain_iff
    (coneAttractiveOrder_pos hα0 φ m hm).ne' ρ u

/-- **Exhaustiveness on the cone**: every self-adjoint extension `A` of
`radialBesselPreOp (effectiveAngMomSq α φ m)` (`λ² < 0`) equals `coneSelfAdjointExt α φ m ρ`
for a unique `ρ ∈ [0, 2π)`. -/
theorem cone_selfAdjointExt_exhaustive {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4)
    {A : Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure}
    (hTA : radialBesselPreOp (effectiveAngMomSq α φ m) ≤ A) (hA : IsSelfAdjoint A) :
    ∃! ρ : ℝ, ρ ∈ Set.Ico 0 (2 * Real.pi) ∧ coneSelfAdjointExt α φ m ρ = A := by
  set τ : ℝ := coneAttractiveOrder α φ m
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hsq : -(τ ^ 2) = effectiveAngMomSq α φ m := by
    rw [coneAttractiveOrder_sq hα0 φ m hm, neg_neg]
  rw [← hsq] at hTA
  have hnorm : ‖radialBesselImagMode τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1‖ =
      ‖radialBesselImagMode τ Complex.re_exp_I_mul_pi_div_four_pos.1‖ := by
    have h :=
      (norm_radialBesselImagMode_conj τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1).symm
    have hconj : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) =
        starRingEnd ℂ (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    have heq : radialBesselImagMode τ
          (show 0 < (starRingEnd ℂ (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4))).re by
            rw [Complex.conj_re]; exact Complex.re_exp_neg_I_mul_pi_div_four_pos.1) =
        radialBesselImagMode τ Complex.re_exp_I_mul_pi_div_four_pos.1 := by
      simp_rw [← hconj]
    rwa [heq] at h
  obtain ⟨ζ, ⟨hζ_norm, hζ_eq⟩, hζ_uniq⟩ := LinearPMap.eq_neumannExtension_of_isSelfAdjoint
    (radialBesselPreOp_denseDomain _) (radialBesselPreOp_isFormalAdjoint _)
    (deficiencyPlus_radialBesselPreOp_neg_sq hτ)
    (deficiencyMinus_radialBesselPreOp_neg_sq hτ)
    (radialBesselImagMode_ne_zero τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1) hnorm hTA hA
  obtain ⟨ρ, ⟨hρ_mem, hρ_exp⟩, hρ_uniq⟩ := existsUnique_Ico_exp_I_mul_eq hζ_norm
  refine ⟨ρ, ⟨hρ_mem, ?_⟩, ?_⟩
  · change radialBesselImagSelfAdjointExt τ ρ = A
    rw [radialBesselImagSelfAdjointExt_def]
    simpa [hρ_exp] using hζ_eq
  · rintro ρ' ⟨hρ'_mem, hρ'_eq⟩
    have hζ'_norm : ‖Complex.exp (Complex.I * (ρ' : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hζ'_eq : Complex.exp (Complex.I * (ρ' : ℂ)) = ζ := by
      apply hζ_uniq (Complex.exp (Complex.I * (ρ' : ℂ))) ⟨hζ'_norm, ?_⟩
      rw [← radialBesselImagSelfAdjointExt_def]
      exact hρ'_eq
    exact hρ_uniq ρ' ⟨hρ'_mem, hζ'_eq⟩

/-! ## Section 2: Polar Gamma Identity, Eq. (62), and Cone Bound State (`:766-797`) -/

/-- Polar factorization (`:788-790`):
`Γ(1 ± i τ) = √(π τ / sinh(π τ)) exp(± i γ_τ)` where `γ_τ = Real.besselKImagPhase τ`. -/
theorem coneGammaPolar {τ : ℝ} (hτ : τ ≠ 0) :
    Complex.Gamma (1 + Complex.I * (τ : ℂ)) =
        (Real.sqrt (Real.pi * τ / Real.sinh (Real.pi * τ)) : ℂ) *
          Complex.exp (Complex.I * (Real.besselKImagPhase τ : ℂ)) ∧
      Complex.Gamma (1 - Complex.I * (τ : ℂ)) =
        (Real.sqrt (Real.pi * τ / Real.sinh (Real.pi * τ)) : ℂ) *
          Complex.exp (-Complex.I * (Real.besselKImagPhase τ : ℂ)) :=
  ⟨Complex.Gamma_one_add_I_mul_eq_polar hτ, Complex.Gamma_one_sub_I_mul_eq_polar hτ⟩

/-- Connection formula expressing `Real.besselKImag τ x` via `Complex.besselI (± i τ) x`. -/
theorem coneBesselKImag_eq_sub_besselI {x τ : ℝ} (hx : 0 < x) (hτ : τ ≠ 0) :
    (Real.besselKImag τ x : ℂ) =
      (Real.pi : ℂ) / (2 * Complex.I * Real.sinh (Real.pi * τ)) *
        (Complex.besselI (-Complex.I * τ) x - Complex.besselI (Complex.I * τ) x) :=
  PaperLib.Complex.besselKImag_eq_sub_besselI hx hτ

/-- Cone bound-state radial wavefunction `f_{\tilde{\varrho}}(r) = K_{i |λ|}(r √(-2 M E))`
(Eq. (58), `:766-768`, using mass `M` rather than lowercase `m`). -/
def coneBoundState (M E α φ : ℝ) (m : ℤ) (r : ℝ) : ℝ :=
  Real.besselKImag (coneAttractiveOrder α φ m) (Real.sqrt (-2 * M * E) * r)

theorem coneBoundState_def (M E α φ : ℝ) (m : ℤ) (r : ℝ) :
    coneBoundState M E α φ m r =
      Real.besselKImag (coneAttractiveOrder α φ m) (Real.sqrt (-2 * M * E) * r) := by rfl

/-- `coneBoundState` solves the true radial equation `radialBesselDiffOp λ² f r = (2 M E) f r`
on `(0, ∞)` (`0 < M`, `E < 0`, `0 < α < 1`, `(m + φ)² < (1 - α²)/4`). -/
theorem coneBoundState_solves_ODE {M E α : ℝ} (hM : 0 < M) (hE : E < 0)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) {r : ℝ} (hr : 0 < r) :
    radialBesselDiffOp (effectiveAngMomSq α φ m)
        (fun s : ℝ ↦ (coneBoundState M E α φ m s : ℂ)) r =
      ((2 * M * E : ℝ) : ℂ) * (coneBoundState M E α φ m r : ℂ) := by
  set τ : ℝ := coneAttractiveOrder α φ m
  set κ : ℝ := Real.sqrt (-2 * M * E)
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hβ : 0 < ((κ : ℝ) : ℂ).re := by simpa using hκ
  have heq_fn : ∀ s : ℝ, 0 < s →
      PaperLib.Complex.besselKComplex (Complex.I * (τ : ℂ)) ((κ : ℂ) * (s : ℂ)) =
        (coneBoundState M E α φ m s : ℂ) := fun s hs ↦ by
    rw [← Complex.ofReal_mul, PaperLib.Complex.besselKComplex_I_mul_ofReal τ (mul_pos hκ hs)]
    rfl
  have hev : (fun s : ℝ ↦ PaperLib.Complex.besselKComplex
      (Complex.I * (τ : ℂ)) ((κ : ℂ) * (s : ℂ))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (coneBoundState M E α φ m s : ℂ) := by
    filter_upwards [eventually_gt_nhds hr] with s hs using heq_fn s hs
  have hd1 : deriv (fun s : ℝ ↦ PaperLib.Complex.besselKComplex (Complex.I * (τ : ℂ))
      ((κ : ℂ) * (s : ℂ))) =ᶠ[𝓝 r]
      deriv (fun s : ℝ ↦ (coneBoundState M E α φ m s : ℂ)) := hev.deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ PaperLib.Complex.besselKComplex (Complex.I * (τ : ℂ))
      ((κ : ℂ) * (s : ℂ)))) r =
      deriv (deriv (fun s : ℝ ↦ (coneBoundState M E α φ m s : ℂ))) r := hd1.deriv_eq
  have hode := Complex.radialBesselOp_besselKComplex_I_mul hτ hβ hr
  have hsq_τ : -((τ : ℂ) ^ 2) = (effectiveAngMomSq α φ m : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) (coneAttractiveOrder_sq hα0 φ m hm)
    push_cast at this ⊢
    linear_combination -this
  have hsq_κ : -((κ : ℂ) ^ 2) = ((2 * M * E : ℝ) : ℂ) := by
    have h1 : κ ^ 2 = -2 * M * E := Real.sq_sqrt (by nlinarith)
    have h2 : -((κ : ℂ) ^ 2) = -((-2 * M * E : ℝ) : ℂ) := by
      exact_mod_cast congrArg Neg.neg h1
    rw [h2]; push_cast; ring
  rw [radialBesselDiffOp_apply, ← hd2, ← hd1.eq_of_nhds, ← heq_fn r hr, ← hsq_τ, ← hsq_κ]
  linear_combination hode

/-- **Erratum 5.2a (`:756, 762, 775, 780`)**: at `α = 1/2, φ = 0, m = 0` (`λ² = -3/4 < 0`) with
`M = 1, E = -1`, `coneBoundState` solves `radialBesselDiffOp (-3/4)` (`2 M E = -2`), whereas the
printed operator `tildeH0Printed (-3/4)` flips the potential sign to `+3/(4 r²)` and does NOT
accept `coneBoundState` as a `-2`-eigenfunction. -/
theorem erratum_line762_tildeH0_sign :
    ∃ r : ℝ, 0 < r ∧
      radialBesselDiffOp (effectiveAngMomSq (1 / 2) 0 0)
        (fun s : ℝ ↦ (coneBoundState 1 (-1) (1 / 2) 0 0 s : ℂ)) r =
        (-2 : ℂ) * (coneBoundState 1 (-1) (1 / 2) 0 0 r : ℂ) ∧
      tildeH0Printed (effectiveAngMomSq (1 / 2) 0 0)
        (fun s : ℝ ↦ (coneBoundState 1 (-1) (1 / 2) 0 0 s : ℂ)) r ≠
        (-2 : ℂ) * (coneBoundState 1 (-1) (1 / 2) 0 0 r : ℂ) := by
  have hκ : 0 < Real.sqrt (-2 * (1 : ℝ) * (-1)) := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨r, hr, hne⟩ := Real.exists_pos_besselKImag_mul_ne_zero
    (coneAttractiveOrder (1 / 2) 0 0) hκ
  have hlam : effectiveAngMomSq (1 / 2) 0 0 = -(3 / 4 : ℝ) := by
    rw [effectiveAngMomSq_apply]; norm_num
  have hode := coneBoundState_solves_ODE (M := 1) (E := -1) (α := 1 / 2) one_pos
    (by norm_num) (by norm_num) 0 0 (by norm_num) hr
  have h2me : ((2 * (1 : ℝ) * (-1) : ℝ) : ℂ) = (-2 : ℂ) := by norm_num
  rw [h2me] at hode
  refine ⟨r, hr, hode, fun hprint ↦ ?_⟩
  have hsub := congrArg₂ (· - ·) hode hprint
  rw [tildeH0Printed_eq_radialBesselDiffOp_neg, radialBesselDiffOp_apply,
    radialBesselDiffOp_apply, sub_self, Complex.ofReal_neg] at hsub
  have hdiff : ((2 * effectiveAngMomSq (1 / 2) 0 0 : ℝ) : ℂ) / (r : ℂ) ^ 2 *
      (coneBoundState 1 (-1) (1 / 2) 0 0 r : ℂ) = 0 := by
    calc ((2 * effectiveAngMomSq (1 / 2) 0 0 : ℝ) : ℂ) / (r : ℂ) ^ 2 *
          (coneBoundState 1 (-1) (1 / 2) 0 0 r : ℂ)
        = (-deriv (deriv (fun s : ℝ ↦ (coneBoundState 1 (-1) (1 / 2) 0 0 s : ℂ))) r -
              (r : ℂ)⁻¹ * deriv (fun s : ℝ ↦ (coneBoundState 1 (-1) (1 / 2) 0 0 s : ℂ)) r +
              ((effectiveAngMomSq (1 / 2) 0 0 : ℂ) / (r : ℂ) ^ 2) *
                (coneBoundState 1 (-1) (1 / 2) 0 0 r : ℂ)) -
            (-deriv (deriv (fun s : ℝ ↦ (coneBoundState 1 (-1) (1 / 2) 0 0 s : ℂ))) r -
              (r : ℂ)⁻¹ * deriv (fun s : ℝ ↦ (coneBoundState 1 (-1) (1 / 2) 0 0 s : ℂ)) r +
              (-(effectiveAngMomSq (1 / 2) 0 0 : ℂ) / (r : ℂ) ^ 2) *
                (coneBoundState 1 (-1) (1 / 2) 0 0 r : ℂ)) := by
          push_cast; ring
      _ = 0 := hsub
  rcases mul_eq_zero.mp hdiff with hcoeff | hval
  · rw [hlam] at hcoeff
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hcoeff' : (((-(3 / 2 : ℝ) : ℝ) : ℂ)) / (r : ℂ) ^ 2 = 0 := by
      simpa [show (2 * -(3 / 4 : ℝ) : ℝ) = -(3 / 2 : ℝ) by norm_num] using hcoeff
    have : ((-3 / 2 : ℝ) : ℂ) = 0 := by
      have hmul := congrArg (· * (r : ℂ) ^ 2) hcoeff'
      simp [div_mul_cancel₀ _ (pow_ne_zero 2 hr0)] at hmul
    norm_num at this
  · exact hne (Complex.ofReal_eq_zero.mp hval)

/-- `coneBoundState` is always weighted `L²((0, ∞), r dr)` integrable for `0 < M, E < 0`. -/
theorem coneBoundState_mem_L2 {M E : ℝ} (hM : 0 < M) (hE : E < 0) (α φ : ℝ) (m : ℤ) :
    IntegrableOn (fun r : ℝ ↦ r * ‖(coneBoundState M E α φ m r : ℂ)‖ ^ 2) (Set.Ioi 0) := by
  have hκ : 0 < Real.sqrt (-2 * M * E) := Real.sqrt_pos.mpr (by nlinarith)
  have hβ : 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re := by simpa using hκ
  have hint := Complex.integrableOn_mul_norm_besselKComplex_I_mul_sq
    (τ := coneAttractiveOrder α φ m) hβ
  refine hint.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [coneBoundState_def, ← Complex.ofReal_mul,
    PaperLib.Complex.besselKComplex_I_mul_ofReal _ (mul_pos hκ hr)]

private lemma lpmap_apply_eq_of_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S₁ S₂ : H →ₗ.[ℂ] H} (hS : S₁ = S₂) {x : S₁.domain} {y : S₂.domain} (hxy : (x : H) = y) :
    S₁ x = S₂ y := by
  subst hS; congr 1; exact Subtype.ext hxy

/-- Membership of `coneBoundState` (Eq. (58), `:766-768`) in a concrete self-adjoint extension
`coneSelfAdjointExt α φ m ρ` (`ρ ∈ [0, 2π)`) with eigenvalue `2 M E`. -/
theorem coneBoundState_mem_selfAdjointExt {M E α : ℝ} (hM : 0 < M) (hE : E < 0)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    ∃ ρ ∈ Set.Ico 0 (2 * Real.pi),
      ∃ hu : radialBesselImagMode (coneAttractiveOrder α φ m)
          (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
            rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith) ∈
          (coneSelfAdjointExt α φ m ρ).domain,
        coneSelfAdjointExt α φ m ρ
          ⟨radialBesselImagMode (coneAttractiveOrder α φ m)
            (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
              rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith), hu⟩ =
          ((2 * M * E : ℝ) : ℂ) • radialBesselImagMode (coneAttractiveOrder α φ m)
            (show 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re by
              rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith) := by
  set τ : ℝ := coneAttractiveOrder α φ m
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hβ : 0 < ((Real.sqrt (-2 * M * E) : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re, Real.sqrt_pos]; nlinarith
  set u := radialBesselImagMode τ hβ
  let T := radialBesselPreOp (-(τ ^ 2))
  have hd : Dense (T.domain : Set (Lp ℂ 2 radialWeightMeasure)) :=
    radialBesselPreOp_denseDomain _
  have hsym : T.IsFormalAdjoint T := radialBesselPreOp_isFormalAdjoint _
  have hc : T.IsClosable := hsym.isClosable hd
  have hcl_adj : T.closure† = T† := hc.adjoint_closure hd
  have hu_def : u ∈ T.deficiencySubspace (-(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2)) := by
    rw [deficiencySubspace_radialBesselPreOp_neg_sq hτ hβ]
    exact Submodule.subset_span rfl
  obtain ⟨hu_adj, hu_eig⟩ := (LinearPMap.mem_deficiencySubspace_iff T _ _).mp hu_def
  have hlam : -(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2) = ((2 * M * E : ℝ) : ℂ) := by
    have hsq : Real.sqrt (-2 * M * E) ^ 2 = -2 * M * E := Real.sq_sqrt (by nlinarith)
    have : -(((Real.sqrt (-2 * M * E) : ℝ) : ℂ) ^ 2) = -((-2 * M * E : ℝ) : ℂ) := by
      exact_mod_cast congrArg Neg.neg hsq
    rw [this]; push_cast; ring
  rw [hlam] at hu_eig
  have hu_cl_dom : u ∈ T.closure†.domain := by rw [hcl_adj]; exact hu_adj
  have hu_cl_eig : T.closure† ⟨u, hu_cl_dom⟩ = ((2 * M * E : ℝ) : ℂ) • u := by
    rw [lpmap_apply_eq_of_eq hcl_adj (x := ⟨u, hu_cl_dom⟩) (y := ⟨u, hu_adj⟩) rfl, hu_eig]
  obtain ⟨⟨u0, uP, uM⟩, hu_decomp, _⟩ :=
    LinearPMap.existsUnique_decomp_adjoint_domain (LinearPMap.dense_closure_domain hd)
      hsym.closure hc.closure_isClosed ⟨u, hu_cl_dom⟩
  have hnorm_PM : ‖(uP : Lp ℂ 2 radialWeightMeasure)‖ = ‖(uM : Lp ℂ 2 radialWeightMeasure)‖ :=
    norm_deficiency_eq_of_real_adjoint_eigen hd hsym hu_decomp hu_cl_eig
  have hP_eq : T.closure.deficiencyPlus = T.deficiencyPlus :=
    closure_deficiencySubspace_eq hd hsym Complex.I
  have hM_eq : T.closure.deficiencyMinus = T.deficiencyMinus :=
    closure_deficiencySubspace_eq hd hsym (-Complex.I)
  set bP := radialBesselImagMode τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1
  set bM := radialBesselImagMode τ Complex.re_exp_I_mul_pi_div_four_pos.1
  have huP_mem : (uP : Lp ℂ 2 radialWeightMeasure) ∈ Submodule.span ℂ {bP} := by
    dsimp only [bP]; rw [← deficiencyPlus_radialBesselPreOp_neg_sq hτ, ← hP_eq]; exact uP.2
  have huM_mem : (uM : Lp ℂ 2 radialWeightMeasure) ∈ Submodule.span ℂ {bM} := by
    dsimp only [bM]; rw [← deficiencyMinus_radialBesselPreOp_neg_sq hτ, ← hM_eq]; exact uM.2
  obtain ⟨cP, hcP⟩ := Submodule.mem_span_singleton.mp huP_mem
  obtain ⟨cM, hcM⟩ := Submodule.mem_span_singleton.mp huM_mem
  have hbM_ne : bM ≠ 0 := radialBesselImagMode_ne_zero τ Complex.re_exp_I_mul_pi_div_four_pos.1
  have hb_norm : ‖bP‖ = ‖bM‖ := by
    have h :=
      (norm_radialBesselImagMode_conj τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1).symm
    have hconj : Complex.exp (Complex.I * (Real.pi : ℂ) / 4) =
        starRingEnd ℂ (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    have heq : radialBesselImagMode τ
          (show 0 < (starRingEnd ℂ (Complex.exp (-Complex.I * (Real.pi : ℂ) / 4))).re by
            rw [Complex.conj_re]; exact Complex.re_exp_neg_I_mul_pi_div_four_pos.1) = bM := by
      simp_rw [← hconj]; rfl
    rwa [heq] at h
  by_cases hcP0 : cP = 0
  · rw [hcP0, zero_smul] at hcP
    rw [← hcP, norm_zero] at hnorm_PM
    have huM0 : (uM : Lp ℂ 2 radialWeightMeasure) = 0 := norm_eq_zero.mp hnorm_PM.symm
    have hdecomp0 : u = (u0 : Lp ℂ 2 radialWeightMeasure) +
        (0 : ℂ) • (bP + Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • bM) := by
      calc u
          = (u0 : Lp ℂ 2 radialWeightMeasure) + (uP : Lp ℂ 2 _) + (uM : Lp ℂ 2 _) := hu_decomp
        _ = (u0 : Lp ℂ 2 _) + 0 + 0 := by rw [← hcP, huM0]
        _ = _ := by simp
    have hu_dom : u ∈ (coneSelfAdjointExt α φ m 0).domain :=
      (mem_coneSelfAdjointExt_domain_iff hα0 φ m hm 0 u).mpr ⟨u0, u0.2, 0, hdecomp0⟩
    refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, hu_dom, ?_⟩
    have hS_eq : coneSelfAdjointExt α φ m 0 =
        (radialBesselPreOp (-(τ ^ 2))).neumannExtension
          (radialBesselImagMode τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1)
          (radialBesselImagMode τ Complex.re_exp_I_mul_pi_div_four_pos.1)
          (Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) := by
      change radialBesselImagSelfAdjointExt τ 0 = _
      exact radialBesselImagSelfAdjointExt_def τ 0
    rw [lpmap_apply_eq_of_eq hS_eq (y := ⟨u, by rw [← hS_eq]; exact hu_dom⟩) rfl,
      LinearPMap.neumannExtension_apply]
    exact hu_eig
  · have hnorm_c : ‖cM‖ = ‖cP‖ := by
      have := hnorm_PM
      rw [← hcP, ← hcM, norm_smul, norm_smul, hb_norm] at this
      exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr hbM_ne) this).symm
    let ζ : ℂ := cM / cP
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_div, hnorm_c, div_self (norm_ne_zero_iff.mpr hcP0)]
    obtain ⟨ρ, ⟨hρ_mem, hρ_exp⟩, _⟩ := existsUnique_Ico_exp_I_mul_eq hζ_norm
    have hdecomp_ext : u = (u0 : Lp ℂ 2 radialWeightMeasure) +
        cP • (bP + Complex.exp (Complex.I * (ρ : ℂ)) • bM) := by
      have hcM_eq : cM = cP * Complex.exp (Complex.I * (ρ : ℂ)) := by
        rw [hρ_exp]; dsimp only [ζ]; field_simp [hcP0]
      calc u
          = (u0 : Lp ℂ 2 radialWeightMeasure) + (uP : Lp ℂ 2 _) + (uM : Lp ℂ 2 _) := hu_decomp
        _ = (u0 : Lp ℂ 2 _) + cP • bP + (cP * Complex.exp (Complex.I * (ρ : ℂ))) • bM := by
              rw [← hcP, ← hcM, hcM_eq]
        _ = (u0 : Lp ℂ 2 _) + cP • (bP + Complex.exp (Complex.I * (ρ : ℂ)) • bM) := by
              rw [smul_add, ← mul_smul, add_assoc]
    have hu_dom : u ∈ (coneSelfAdjointExt α φ m ρ).domain :=
      (mem_coneSelfAdjointExt_domain_iff hα0 φ m hm ρ u).mpr ⟨u0, u0.2, cP, hdecomp_ext⟩
    refine ⟨ρ, hρ_mem, hu_dom, ?_⟩
    have hS_eq : coneSelfAdjointExt α φ m ρ =
        (radialBesselPreOp (-(τ ^ 2))).neumannExtension
          (radialBesselImagMode τ Complex.re_exp_neg_I_mul_pi_div_four_pos.1)
          (radialBesselImagMode τ Complex.re_exp_I_mul_pi_div_four_pos.1)
          (Complex.exp (Complex.I * (ρ : ℂ))) := by
      change radialBesselImagSelfAdjointExt τ ρ = _
      exact radialBesselImagSelfAdjointExt_def τ ρ
    rw [lpmap_apply_eq_of_eq hS_eq (y := ⟨u, by rw [← hS_eq]; exact hu_dom⟩) rfl,
      LinearPMap.neumannExtension_apply]
    exact hu_eig

/-! ## Section 3: Small-`r` Asymptotics (Eq. (62)), Matching, and Bound-State Tower -/

/-- Small-argument oscillatory approximation Eq. (62) (`:793-797`) of `coneBoundState`:
`-√(π / (τ sinh(π τ))) sin (τ ln (√(-2 M E) r / 2) - γ_τ)`. -/
def coneBoundStateAsymp (M E α φ : ℝ) (m : ℤ) (r : ℝ) : ℝ :=
  Real.besselKImagAsymp (coneAttractiveOrder α φ m) (Real.sqrt (-2 * M * E) * r)

theorem coneBoundStateAsymp_def (M E α φ : ℝ) (m : ℤ) (r : ℝ) :
    coneBoundStateAsymp M E α φ m r =
      Real.besselKImagAsymp (coneAttractiveOrder α φ m) (Real.sqrt (-2 * M * E) * r) := by rfl

theorem coneBoundStateAsymp_eq_of_pos {M E α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) (r : ℝ) :
    let τ : ℝ := coneAttractiveOrder α φ m
    coneBoundStateAsymp M E α φ m r =
      -Real.sqrt (Real.pi / (τ * Real.sinh (Real.pi * τ))) *
        Real.sin (τ * Real.log (Real.sqrt (-2 * M * E) * r / 2) - Real.besselKImagPhase τ) := by
  have hτ : 0 < coneAttractiveOrder α φ m := coneAttractiveOrder_pos hα0 φ m hm
  rw [coneBoundStateAsymp_def, Real.besselKImagAsymp_def, Real.besselKImagLeadCoeff_of_pos hτ]

/-- Small-argument asymptotic bound Eq. (62) for `coneBoundState`: the error is `O(r ^ 2)`
as `r → 0⁺`. -/
theorem coneBoundState_sub_asymp_isBigO {M E α : ℝ} (hM : 0 < M) (hE : E < 0)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    (fun r : ℝ ↦ coneBoundState M E α φ m r - coneBoundStateAsymp M E α φ m r)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  set τ : ℝ := coneAttractiveOrder α φ m
  set κ : ℝ := Real.sqrt (-2 * M * E)
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have htend : Tendsto (fun r : ℝ ↦ κ * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (((continuous_const_mul κ).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)),
        eventually_nhdsWithin_of_forall fun _ hr ↦ mul_pos hκ hr⟩
  have hpow : (fun r : ℝ ↦ (κ * r) ^ (2 : ℝ)) =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (κ ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [Real.rpow_two, Real.rpow_two, mul_pow,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg κ) (sq_nonneg r)),
      Real.norm_of_nonneg (sq_nonneg r)]
  refine (((Real.isBigO_besselKImagRemainder_nhdsGT_zero hτ).comp_tendsto htend).trans
    hpow).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with r
  dsimp only [Function.comp_apply]
  rw [coneBoundState_def, coneBoundStateAsymp_def, Real.besselKImagRemainder_def]

theorem mul_deriv_coneBoundStateAsymp_eq {M E α : ℝ} (hM : 0 < M) (hE : E < 0)
    (φ : ℝ) (m : ℤ) {r : ℝ} (hr : 0 < r) :
    let τ : ℝ := coneAttractiveOrder α φ m
    let κ : ℝ := Real.sqrt (-2 * M * E)
    r * deriv (coneBoundStateAsymp M E α φ m) r =
      Real.besselKImagLeadCoeff τ * τ *
        Real.cos (τ * Real.log (κ * r / 2) - Real.besselKImagPhase τ) := by
  set τ : ℝ := coneAttractiveOrder α φ m
  set κ : ℝ := Real.sqrt (-2 * M * E)
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  have hhalf : 0 < κ * r / 2 := by positivity
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (κ * s / 2)) r⁻¹ r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s / 2) (κ / 2) r := by
      simpa using ((hasDerivAt_id' r).const_mul κ).div_const (2 : ℝ)
    exact (hlin.log hhalf.ne').congr_deriv (by field_simp [hκ.ne', hr.ne'])
  have hasymp_d : HasDerivAt (coneBoundStateAsymp M E α φ m)
      (Real.besselKImagLeadCoeff τ * (Real.cos (τ * Real.log (κ * r / 2) -
        Real.besselKImagPhase τ) * (τ * r⁻¹))) r := by
    have hfn : coneBoundStateAsymp M E α φ m = fun s ↦ Real.besselKImagLeadCoeff τ *
        Real.sin (τ * Real.log (κ * s / 2) - Real.besselKImagPhase τ) := by
      funext s; rw [coneBoundStateAsymp_def, Real.besselKImagAsymp_def]
    rw [hfn]
    exact ((Real.hasDerivAt_sin _).comp r ((hlog.const_mul τ).sub_const _)).const_mul _
  rw [hasymp_d.deriv]
  field_simp [hr.ne']

/-- Rescaled derivative asymptotic bound Eq. (62): `r f'(r) - r f_asymp'(r) = O(r ^ 2)`
as `r → 0⁺`. -/
theorem mul_deriv_coneBoundState_sub_lead_isBigO {M E α : ℝ} (hM : 0 < M) (hE : E < 0)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    (fun r : ℝ ↦ r * deriv (coneBoundState M E α φ m) r -
        r * deriv (coneBoundStateAsymp M E α φ m) r)
      =O[𝓝[>] 0] (fun r : ℝ ↦ r ^ (2 : ℝ)) := by
  set τ : ℝ := coneAttractiveOrder α φ m
  set κ : ℝ := Real.sqrt (-2 * M * E)
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hκ : 0 < κ := Real.sqrt_pos.mpr (by nlinarith)
  refine (Real.isBigO_mul_deriv_besselKImag_mul_sub_nhdsGT_zero hτ hκ).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [mul_deriv_coneBoundStateAsymp_eq hM hE φ m hr]
  rfl

/-- Repaired dimensionless logarithmic derivative `|λ| cot(|λ| ln(a √(-2 M E) / 2) - γ_{|λ|})`
of the small-`r` asymptotic Eq. (62) at `r = a`. -/
def coneLogDerivLHS (M E a τ : ℝ) : ℝ :=
  τ / Real.tan (τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) - Real.besselKImagPhase τ)

theorem coneLogDerivLHS_def (M E a τ : ℝ) :
    coneLogDerivLHS M E a τ =
      τ / Real.tan (τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) -
        Real.besselKImagPhase τ) := by rfl

theorem coneBoundStateAsymp_logDeriv_eq {M E a α : ℝ} (hM : 0 < M) (hE : E < 0)
    (ha : 0 < a) (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4)
    (hA : coneBoundStateAsymp M E α φ m a ≠ 0)
    (hcos : Real.cos (coneAttractiveOrder α φ m *
      Real.log (a / 2 * Real.sqrt (-2 * M * E)) -
        Real.besselKImagPhase (coneAttractiveOrder α φ m)) ≠ 0) :
    (a * deriv (coneBoundStateAsymp M E α φ m) a) / coneBoundStateAsymp M E α φ m a =
      coneLogDerivLHS M E a (coneAttractiveOrder α φ m) := by
  set τ : ℝ := coneAttractiveOrder α φ m
  set κ : ℝ := Real.sqrt (-2 * M * E)
  set θ : ℝ := τ * Real.log (a / 2 * κ) - Real.besselKImagPhase τ
  have hτ : τ ≠ 0 := (coneAttractiveOrder_pos hα0 φ m hm).ne'
  have hC : Real.besselKImagLeadCoeff τ ≠ 0 := Real.besselKImagLeadCoeff_ne_zero hτ
  have hlog : Real.log (κ * a / 2) = Real.log (a / 2 * κ) := by ring_nf
  have hsin : Real.sin θ ≠ 0 := by
    rw [coneBoundStateAsymp_def, Real.besselKImagAsymp_def, hlog] at hA
    exact right_ne_zero_of_mul hA
  rw [mul_deriv_coneBoundStateAsymp_eq hM hE φ m ha, coneBoundStateAsymp_def,
    Real.besselKImagAsymp_def, hlog]
  change (Real.besselKImagLeadCoeff τ * τ * Real.cos θ) /
      (Real.besselKImagLeadCoeff τ * Real.sin θ) = τ / Real.tan θ
  rw [mul_assoc (Real.besselKImagLeadCoeff τ), mul_div_mul_left _ _ hC, Real.tan_eq_sin_div_cos]
  field_simp [hcos, hsin]

/-- Exact infinite discrete family of negative bound-state energies on the cone (`0 < α < 1`,
`(m + φ)^2 < (1 - α^2)/4`, `n : ℤ`):
`E_n = -(2 / (M a^2)) exp((2/τ)(π/2 - arctan((1 - α)/(α τ)) + γ_τ + n π))`. -/
def coneBoundEnergy (M a α φ : ℝ) (m n : ℤ) : ℝ :=
  let τ : ℝ := coneAttractiveOrder α φ m;
  -(2 / (M * a ^ 2)) *
    Real.exp ((2 / τ) *
      (Real.pi / 2 - Real.arctan ((1 - α) / (α * τ)) +
        Real.besselKImagPhase τ + (n : ℝ) * Real.pi))

theorem coneBoundEnergy_def (M a α φ : ℝ) (m n : ℤ) :
    coneBoundEnergy M a α φ m n =
      let τ : ℝ := coneAttractiveOrder α φ m;
      -(2 / (M * a ^ 2)) *
        Real.exp ((2 / τ) *
          (Real.pi / 2 - Real.arctan ((1 - α) / (α * τ)) +
            Real.besselKImagPhase τ + (n : ℝ) * Real.pi)) := by rfl

theorem coneBoundEnergy_eq_sqrt {M a α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m n : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 ≤ (1 - α ^ 2) / 4) :
    let s : ℝ := Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2);
    coneBoundEnergy M a α φ m n =
      -(2 / (M * a ^ 2)) *
        Real.exp ((2 * α / s) *
          (Real.pi / 2 - Real.arctan ((1 - α) / s) +
            Real.besselKImagPhase (coneAttractiveOrder α φ m) + (n : ℝ) * Real.pi)) := by
  have hτ : coneAttractiveOrder α φ m =
      Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2) / α :=
    coneAttractiveOrder_formula hα0 φ m hm
  rw [coneBoundEnergy_def, hτ]
  dsimp only
  have hατ : α * (Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2) / α) =
      Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2) := mul_div_cancel₀ _ hα0.ne'
  rw [hατ, div_div_eq_mul_div]

theorem coneBoundEnergy_neg {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (α φ : ℝ) (m n : ℤ) :
    coneBoundEnergy M a α φ m n < 0 := by
  rw [coneBoundEnergy_def]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (Real.exp_pos _)

theorem coneBoundEnergy_strictAnti {M a α : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    StrictAnti (coneBoundEnergy M a α φ m) := by
  intro n₁ n₂ hlt
  have hτ : 0 < coneAttractiveOrder α φ m := coneAttractiveOrder_pos hα0 φ m hm
  rw [coneBoundEnergy_def, coneBoundEnergy_def]
  have harg : (2 / coneAttractiveOrder α φ m) *
      (Real.pi / 2 - Real.arctan ((1 - α) / (α * coneAttractiveOrder α φ m)) +
        Real.besselKImagPhase (coneAttractiveOrder α φ m) + (n₁ : ℝ) * Real.pi) <
      (2 / coneAttractiveOrder α φ m) *
      (Real.pi / 2 - Real.arctan ((1 - α) / (α * coneAttractiveOrder α φ m)) +
        Real.besselKImagPhase (coneAttractiveOrder α φ m) + (n₂ : ℝ) * Real.pi) := by
    have hcoeff : 0 < 2 / coneAttractiveOrder α φ m := by positivity
    have hn : (n₁ : ℝ) < (n₂ : ℝ) := Int.cast_lt.mpr hlt
    exact mul_lt_mul_of_pos_left (by gcongr) hcoeff
  have hexp := Real.exp_lt_exp.mpr harg
  have hc : 0 < 2 / (M * a ^ 2) := by positivity
  have h1 := mul_lt_mul_of_pos_left hexp hc
  linarith

theorem coneBoundEnergy_infinite {M a α : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hα0 : 0 < α) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    (Set.range (coneBoundEnergy M a α φ m)).Infinite :=
  Set.infinite_range_of_injective
    (coneBoundEnergy_strictAnti hM ha hα0 φ m hm).injective

private lemma tan_eq_tan_iff_exists_int {θ θ₀ : ℝ} (hcos0 : Real.cos θ₀ ≠ 0)
    (htan0 : Real.tan θ₀ ≠ 0) :
    Real.tan θ = Real.tan θ₀ ↔ ∃ n : ℤ, θ = θ₀ + (n : ℝ) * Real.pi := by
  constructor
  · intro htan
    have hcos : Real.cos θ ≠ 0 := by
      intro hc
      rw [Real.tan_eq_sin_div_cos, hc, div_zero] at htan
      exact htan0 htan.symm
    have hsin : Real.sin (θ - θ₀) = 0 := by
      rw [Real.sin_sub]
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos hcos0] at htan
      linarith
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    exact ⟨n, by linarith⟩
  · rintro ⟨n, rfl⟩
    have hn_cos : Real.cos ((n : ℝ) * Real.pi) ≠ 0 := by
      have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) * Real.pi)
      rw [Real.sin_int_mul_pi, zero_pow two_ne_zero, zero_add] at hsq
      intro h0
      rw [h0, zero_pow two_ne_zero] at hsq
      norm_num at hsq
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    simp only [Real.sin_add, Real.cos_add, Real.sin_int_mul_pi, mul_zero, add_zero, sub_zero]
    field_simp [hcos0, hn_cos]

/-- Exact characterization of all negative-energy solutions to the repaired cone logarithmic
derivative matching equation `coneLogDerivLHS M E a τ = (1 - α) / α`. -/
theorem coneLogDerivLHS_eq_deltaCoupling_iff {M E a α : ℝ} (hM : 0 < M) (hE : E < 0)
    (ha : 0 < a) (hα0 : 0 < α) (hα1 : α < 1) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) :
    coneLogDerivLHS M E a (coneAttractiveOrder α φ m) = deltaCoupling α ↔
      ∃ n : ℤ, E = coneBoundEnergy M a α φ m n := by
  set τ : ℝ := coneAttractiveOrder α φ m
  have hτ : 0 < τ := coneAttractiveOrder_pos hα0 φ m hm
  have hc : 0 < deltaCoupling α := (deltaCoupling_pos_iff hα0).mpr hα1
  set θ : ℝ := τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) - Real.besselKImagPhase τ
  set θ₀ : ℝ := Real.pi / 2 - Real.arctan ((1 - α) / (α * τ))
  have hθ₀_eq : θ₀ = Real.arctan (α * τ / (1 - α)) := by
    have hpos : 0 < (1 - α) / (α * τ) := div_pos (sub_pos.mpr hα1) (mul_pos hα0 hτ)
    have hinv := Real.arctan_inv_of_pos hpos
    rw [inv_div] at hinv
    exact hinv.symm
  have hcos₀ : Real.cos θ₀ ≠ 0 := by rw [hθ₀_eq]; exact (Real.cos_arctan_pos _).ne'
  have htan₀ : Real.tan θ₀ = τ / deltaCoupling α := by
    rw [hθ₀_eq, Real.tan_arctan, deltaCoupling_apply]
    field_simp [hα0.ne', (sub_pos.mpr hα1).ne']
  have htan₀_ne : Real.tan θ₀ ≠ 0 := by
    rw [htan₀]; exact (div_pos hτ hc).ne'
  have hstep1 : coneLogDerivLHS M E a τ = deltaCoupling α ↔ Real.tan θ = Real.tan θ₀ := by
    rw [coneLogDerivLHS_def, htan₀]
    change τ / Real.tan θ = deltaCoupling α ↔ Real.tan θ = τ / deltaCoupling α
    constructor
    · intro h
      have hne : Real.tan θ ≠ 0 := by
        intro h0
        rw [h0, div_zero] at h
        exact hc.ne' h.symm
      field_simp [hc.ne', hne] at h ⊢
      linarith
    · intro h
      rw [h, div_div_eq_mul_div, mul_div_cancel_left₀ _ hτ.ne']
  rw [hstep1, tan_eq_tan_iff_exists_int hcos₀ htan₀_ne]
  refine exists_congr fun n ↦ ?_
  have hME : 0 < -2 * M * E := by nlinarith
  have harg_pos : 0 < a / 2 * Real.sqrt (-2 * M * E) :=
    mul_pos (half_pos ha) (Real.sqrt_pos.mpr hME)
  have hstep_log : θ = θ₀ + (n : ℝ) * Real.pi ↔
      Real.log (a / 2 * Real.sqrt (-2 * M * E)) =
        (θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ := by
    dsimp only [θ]
    rw [eq_div_iff hτ.ne']
    constructor <;> intro h <;> linarith
  have hstep_exp : Real.log (a / 2 * Real.sqrt (-2 * M * E)) =
        (θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ ↔
      a / 2 * Real.sqrt (-2 * M * E) =
        Real.exp ((θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ) := by
    constructor
    · intro h; rw [← h, Real.exp_log harg_pos]
    · intro h; rw [h, Real.log_exp]
  have hstep_sq : a / 2 * Real.sqrt (-2 * M * E) =
        Real.exp ((θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ) ↔
      (a / 2 * Real.sqrt (-2 * M * E)) ^ 2 =
        (Real.exp ((θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ)) ^ 2 := by
    have hrhs : 0 ≤ Real.exp ((θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ) :=
      (Real.exp_pos _).le
    exact (sq_eq_sq₀ harg_pos.le hrhs).symm
  have hlhs_sq : (a / 2 * Real.sqrt (-2 * M * E)) ^ 2 = -(M * a ^ 2 / 2) * E := by
    rw [mul_pow, Real.sq_sqrt hME.le]; ring
  have hrhs_sq : (Real.exp ((θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi) / τ)) ^ 2 =
      Real.exp ((2 / τ) * (θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi)) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hstep_log, hstep_exp, hstep_sq, hlhs_sq, hrhs_sq, coneBoundEnergy_def]
  change -(M * a ^ 2 / 2) * E =
      Real.exp ((2 / τ) * (θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi)) ↔
    E = -(2 / (M * a ^ 2)) *
      Real.exp ((2 / τ) * (θ₀ + Real.besselKImagPhase τ + (n : ℝ) * Real.pi))
  have hMa : M * a ^ 2 ≠ 0 := by positivity
  constructor <;> intro h
  · have h1 := congrArg (fun t ↦ -(2 / (M * a ^ 2)) * t) h
    rw [← h1]
    field_simp [hMa]
  · rw [h]
    field_simp [hMa]

/-- **Erratum 5.2b (`:801, :816`)**: literal printed derivative ratio `ξ'(a)/ξ(a)` from `:801` and
`:816` omits the `a` factor on the RHS, so it evaluates to `(1 - α)/(α a)` rather than
`(1 - α)/α` when `a ≠ 1`. -/
def coneBoundDerivRatioPrinted (M E a τ : ℝ) : ℝ :=
  deriv (fun r : ℝ ↦ Real.sin (τ * Real.log (r / 2 * Real.sqrt (-2 * M * E)) -
    Real.besselKImagPhase τ)) a /
    Real.sin (τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) - Real.besselKImagPhase τ)

theorem erratum_line801_816_missing_radius_factor {M a α : ℝ} (hM : 0 < M) (ha : 0 < a)
    (ha1 : a ≠ 1) (hα0 : 0 < α) (hα1 : α < 1) (φ : ℝ) (m : ℤ)
    (hm : ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) (n : ℤ) :
    let E := coneBoundEnergy M a α φ m n
    let τ := coneAttractiveOrder α φ m
    coneLogDerivLHS M E a τ = deltaCoupling α ∧
      coneBoundDerivRatioPrinted M E a τ = deltaCoupling α / a ∧
      coneBoundDerivRatioPrinted M E a τ ≠ deltaCoupling α := by
  set E : ℝ := coneBoundEnergy M a α φ m n
  set τ : ℝ := coneAttractiveOrder α φ m
  have hE : E < 0 := coneBoundEnergy_neg hM ha α φ m n
  have hmatch : coneLogDerivLHS M E a τ = deltaCoupling α :=
    (coneLogDerivLHS_eq_deltaCoupling_iff hM hE ha hα0 hα1 φ m hm).mpr ⟨n, rfl⟩
  have hκ : 0 < Real.sqrt (-2 * M * E) := Real.sqrt_pos.mpr (by nlinarith)
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log (r / 2 * Real.sqrt (-2 * M * E))) a⁻¹ a := by
    have hlin : HasDerivAt (fun r : ℝ ↦ r / 2 * Real.sqrt (-2 * M * E))
        (Real.sqrt (-2 * M * E) / 2) a := by
      convert ((hasDerivAt_id' a).div_const (2 : ℝ)).mul_const (Real.sqrt (-2 * M * E)) using 1
      ring
    exact (hlin.log (mul_pos (half_pos ha) hκ).ne').congr_deriv
      (by field_simp [ha.ne', hκ.ne']
          exact div_self (by rw [show -(2 * M * E) = -2 * M * E by ring]; exact hκ.ne'))
  have hsin_d : HasDerivAt (fun r : ℝ ↦ Real.sin (τ * Real.log (r / 2 * Real.sqrt (-2 * M * E)) -
        Real.besselKImagPhase τ))
      (Real.cos (τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) - Real.besselKImagPhase τ) *
        (τ * a⁻¹)) a :=
    (Real.hasDerivAt_sin _).comp a ((hlog.const_mul τ).sub_const _)
  have hrat : coneBoundDerivRatioPrinted M E a τ = coneLogDerivLHS M E a τ / a := by
    rw [coneBoundDerivRatioPrinted, hsin_d.deriv, coneLogDerivLHS_def, Real.tan_eq_sin_div_cos]
    set θ : ℝ := τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) - Real.besselKImagPhase τ
    by_cases hc : Real.cos θ = 0
    · simp [hc]
    · by_cases hs : Real.sin θ = 0
      · simp [hs]
      · field_simp [hc, hs, ha.ne']
  have hprint_eq : coneBoundDerivRatioPrinted M E a τ = deltaCoupling α / a := by
    rw [hrat, hmatch]
  have hdelta_ne : deltaCoupling α ≠ 0 := ((deltaCoupling_pos_iff hα0).mpr hα1).ne'
  refine ⟨hmatch, hprint_eq, ?_⟩
  rw [hprint_eq]
  intro heq
  apply ha1
  have h1 := congrArg (· * a) heq
  rw [div_mul_cancel₀ _ ha.ne'] at h1
  exact (mul_left_cancel₀ hdelta_ne (by linarith)).symm

private lemma deriv_Gamma_one_neg : deriv Real.Gamma 1 < 0 := by
  have hhalf : Real.Gamma (1 / 2) = Real.sqrt Real.pi := by
    have h := Real.Gamma_mul_Gamma_add_half (1 / 2)
    norm_num at h
    simpa using h
  have h32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    have h := Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num)
    norm_num at h
    rw [h, hhalf]; ring
  have hlt : Real.Gamma (3 / 2) < 1 := by
    rw [h32]
    have hsqrt : Real.sqrt Real.pi < 2 := by
      simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] using
        Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four
    linarith
  have hslope_mono : ∀ x : ℝ, 1 < x → x < 3 / 2 →
      (Real.Gamma x - Real.Gamma 1) / (x - 1) ≤ (Real.Gamma (3 / 2) - Real.Gamma 1) / (3 / 2 - 1) :=
    fun x hx1 hx2 ↦ Real.convexOn_Gamma.secant_mono_aux2
      (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioi 0) hx1 hx2
  have hderiv : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 :=
    (Real.differentiableAt_Gamma (fun m heq ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt
  have htend_full : Tendsto (fun x : ℝ ↦ (x - 1)⁻¹ • (Real.Gamma x - Real.Gamma 1))
      (𝓝[≠] 1) (𝓝 (deriv Real.Gamma 1)) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have htend : Tendsto (fun x : ℝ ↦ (Real.Gamma x - Real.Gamma 1) / (x - 1))
      (𝓝[>] 1) (𝓝 (deriv Real.Gamma 1)) := by
    have hle : 𝓝[>] (1 : ℝ) ≤ 𝓝[≠] 1 := nhdsWithin_mono 1 fun _ hx ↦ ne_of_gt hx
    refine (htend_full.mono_left hle).congr' ?_
    filter_upwards with x
    simp [smul_eq_mul, div_eq_inv_mul]
  have hev_le : ∀ᶠ x in 𝓝[>] (1 : ℝ),
      (Real.Gamma x - Real.Gamma 1) / (x - 1) ≤
        (Real.Gamma (3 / 2) - Real.Gamma 1) / (3 / 2 - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 3 / 2)] with x hx
    exact hslope_mono x hx.1 hx.2
  have hle_slope : deriv Real.Gamma 1 ≤ (Real.Gamma (3 / 2) - Real.Gamma 1) / (3 / 2 - 1) :=
    le_of_tendsto htend hev_le
  have hneg_slope : (Real.Gamma (3 / 2) - Real.Gamma 1) / (3 / 2 - 1) < 0 := by
    rw [Real.Gamma_one]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
  exact lt_of_le_of_lt hle_slope hneg_slope

private lemma eventually_Gamma_one_add_I_mul_re_pos_im_neg :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      0 < (Complex.Gamma (1 + Complex.I * (τ : ℂ))).re ∧
        (Complex.Gamma (1 + Complex.I * (τ : ℂ))).im < 0 := by
  let g : ℝ → ℂ := fun t ↦ Complex.Gamma (1 + Complex.I * (t : ℂ))
  have hg0 : g 0 = 1 := by simp [g]
  have hc_at : ContinuousAt g 0 := by
    have hG : ContinuousAt Complex.Gamma 1 := Complex.continuousAt_Gamma_one
    have hG' : ContinuousAt Complex.Gamma ((fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) 0) := by
      convert hG using 2; simp
    have hl : ContinuousAt (fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) 0 := by fun_prop
    exact ContinuousAt.comp (g := Complex.Gamma) (f := fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ))
      hG' hl
  have hre : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < (g τ).re := by
    have hre_at : ContinuousAt (fun t : ℝ ↦ (g t).re) 0 :=
      Complex.continuous_re.continuousAt.comp hc_at
    exact ((hre_at.tendsto.eventually
      (Ioi_mem_nhds (by simp [hg0] : (0 : ℝ) < (g 0).re)))).filter_mono
      nhdsWithin_le_nhds
  have hderiv_C : deriv Complex.Gamma 1 = ((deriv Real.Gamma 1 : ℝ) : ℂ) := by
    have hG := (Complex.differentiableAt_Gamma 1 (fun m heq ↦ by
      have hm1 : (1 : ℂ) + (m : ℂ) = 0 := by rw [heq]; ring
      have hre_m := congrArg Complex.re hm1
      simp only [add_re, natCast_re, one_re, zero_re] at hre_m
      linarith [Nat.cast_nonneg (α := ℝ) m])).hasDerivAt
    have hR : HasDerivAt Real.Gamma (deriv Complex.Gamma 1).re 1 := by
      have hr := hG.real_of_complex
      refine hr.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    have him0 : (deriv Complex.Gamma 1).im = 0 := by
      have him_fn : (⇑Complex.imCLM ∘ fun y : ℝ ↦ Complex.Gamma (y : ℂ)) = fun _ ↦ (0 : ℝ) := by
        ext t; simp [Complex.Gamma_ofReal]
      have hd_im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 1 hG.comp_ofReal
      rw [him_fn] at hd_im
      have hz := hd_im.unique (hasDerivAt_const (1 : ℝ) (0 : ℝ))
      simpa using hz
    exact Complex.ext hR.deriv.symm him0
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ (g t).im) (deriv Real.Gamma 1) 0 := by
    have hG := Complex.differentiableAt_Gamma_one.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul Complex.I |>.const_add (1 : ℂ)
    have hG' : HasDerivAt Complex.Gamma (deriv Complex.Gamma 1)
        ((fun t : ℝ ↦ (1 : ℂ) + Complex.I * (t : ℂ)) 0) := by
      convert hG using 2; simp
    have hcomp : HasDerivAt g (Complex.I • deriv Complex.Gamma 1) 0 := hG'.scomp (0 : ℝ) hlin
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
    rw [hderiv_C, smul_eq_mul] at him
    exact him.congr_deriv (by simp)
  have him_neg : ∀ᶠ τ : ℝ in 𝓝[>] 0, (g τ).im < 0 := by
    have htend_full : Tendsto (fun t : ℝ ↦ (t - 0)⁻¹ • ((g t).im - (g 0).im))
        (𝓝[≠] 0) (𝓝 (deriv Real.Gamma 1)) :=
      hasDerivAt_iff_tendsto_slope.mp hg_deriv
    have htend : Tendsto (fun t : ℝ ↦ (g t).im / t) (𝓝[>] 0) (𝓝 (deriv Real.Gamma 1)) := by
      refine (htend_full.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
      filter_upwards with t
      simp [hg0, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have hquot_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t).im / t < 0 :=
      htend.eventually (Iio_mem_nhds deriv_Gamma_one_neg)
    filter_upwards [hquot_neg, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    exact (div_neg_iff.mp ht).resolve_left (fun h ↦ by linarith [h.2]) |>.1
  exact hre.and him_neg

/-- Printed logarithmic derivative LHS (`:832`) with the sign-flipped phase `+ γ_{τ}`. -/
def coneLogDerivPrintedLHS (M E a τ : ℝ) : ℝ :=
  τ / Real.tan (τ * Real.log (a / 2 * Real.sqrt (-2 * M * E)) + Real.besselKImagPhase τ)

/-- **Erratum 5.2c (`:806, :822, :827, :832`)**: for small `τ > 0` (realized by `α ∈ (0, 1)`,
`φ = 0`, `m = 0`), `-π / 2 < γ_τ < 0` and `sin (2 γ_τ) < 0`; at the exact ground/bound energy
`E = coneBoundEnergy 1 1 α 0 0 0`, the repaired LHS equals `(1 - α)/α` whereas the printed LHS
with `+ γ_τ` fails to equal `(1 - α)/α`. -/
theorem erratum_line806_phase_sign_flip :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      let τ := coneAttractiveOrder α 0 0;
      let E := coneBoundEnergy 1 1 α 0 0 0;
      -(Real.pi / 2) < Real.besselKImagPhase τ ∧ Real.besselKImagPhase τ < 0 ∧
        Real.sin (2 * Real.besselKImagPhase τ) < 0 ∧
        coneLogDerivLHS 1 E 1 τ = deltaCoupling α ∧
        coneLogDerivPrintedLHS 1 E 1 τ ≠ deltaCoupling α := by
  obtain ⟨τ, ⟨hre, him⟩, hτ_pos⟩ :=
    (eventually_Gamma_one_add_I_mul_re_pos_im_neg.and self_mem_nhdsWithin).exists
  have hτ_ne : τ ≠ 0 := hτ_pos.ne'
  set α : ℝ := 1 / Real.sqrt (1 + 4 * τ ^ 2)
  have hrad_gt1 : 1 < 1 + 4 * τ ^ 2 := by nlinarith [sq_pos_of_ne_zero hτ_ne]
  have hrad_pos : 0 < 1 + 4 * τ ^ 2 := by linarith
  have hsqrt_gt1 : 1 < Real.sqrt (1 + 4 * τ ^ 2) := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hrad_gt1
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one (by linarith)]; exact hsqrt_gt1
  have hα_sq : α ^ 2 = 1 / (1 + 4 * τ ^ 2) := by
    dsimp only [α]; rw [div_pow, one_pow, Real.sq_sqrt hrad_pos.le]
  have hm : (((0 : ℤ) : ℝ) + 0) ^ 2 < (1 - α ^ 2) / 4 := by
    have h1 : 0 < 1 - α ^ 2 := by nlinarith
    simp only [Int.cast_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith
  have hτ_eq : coneAttractiveOrder α 0 0 = τ := by
    rw [coneAttractiveOrder_formula hα0 0 0 hm.le]
    have hnum : (1 - α ^ 2) / 4 - (((0 : ℤ) : ℝ) + 0) ^ 2 = (α * τ) ^ 2 := by
      have : α ^ 2 * (1 + 4 * τ ^ 2) = 1 := by
        rw [hα_sq, one_div_mul_cancel hrad_pos.ne']
      simp only [Int.cast_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero]
      nlinarith
    rw [hnum, Real.sqrt_sq (mul_pos hα0 hτ_pos).le, mul_div_cancel_left₀ _ hα0.ne']
  set z : ℂ := Complex.Gamma (1 + Complex.I * (τ : ℂ))
  have hz_ne : z ≠ 0 := Complex.Gamma_one_add_I_mul_ne_zero τ
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hcos_pos : 0 < Real.cos (Real.besselKImagPhase τ) := by
    rw [Real.besselKImagPhase_def, Complex.cos_arg hz_ne]
    exact div_pos hre hnorm_pos
  have hsin_neg : Real.sin (Real.besselKImagPhase τ) < 0 := by
    rw [Real.besselKImagPhase_def, Complex.sin_arg]
    exact div_neg_of_neg_of_pos him hnorm_pos
  have harg_neg : Real.besselKImagPhase τ < 0 := by
    rw [Real.besselKImagPhase_def]
    exact Complex.arg_neg_iff.mpr him
  have harg_gt : -(Real.pi / 2) < Real.besselKImagPhase τ := by
    rw [Real.besselKImagPhase_def]
    exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)
  have hsin2 : Real.sin (2 * Real.besselKImagPhase τ) < 0 := by
    rw [Real.sin_two_mul]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hsin_neg) hcos_pos
  set E : ℝ := coneBoundEnergy 1 1 α 0 0 0
  have hE : E < 0 := coneBoundEnergy_neg one_pos one_pos α 0 0 0
  have hmatch : coneLogDerivLHS 1 E 1 τ = deltaCoupling α := by
    rw [← hτ_eq]
    exact (coneLogDerivLHS_eq_deltaCoupling_iff one_pos hE one_pos hα0 hα1 0 0 hm).mpr ⟨0, rfl⟩
  refine ⟨α, hα0, hα1, ?_⟩
  dsimp only
  rw [hτ_eq]
  refine ⟨harg_gt, harg_neg, hsin2, hmatch, ?_⟩
  intro hbad
  set γ : ℝ := Real.besselKImagPhase τ
  set u : ℝ := τ * Real.log (1 / 2 * Real.sqrt (-2 * 1 * E))
  have hc : 0 < deltaCoupling α := (deltaCoupling_pos_iff hα0).mpr hα1
  have htan1 : Real.tan (u - γ) = τ / deltaCoupling α := by
    rw [coneLogDerivLHS_def] at hmatch
    have hne : Real.tan (u - γ) ≠ 0 := by
      intro h0
      change τ / Real.tan (u - γ) = deltaCoupling α at hmatch
      rw [h0, div_zero] at hmatch
      exact hc.ne' hmatch.symm
    change τ / Real.tan (u - γ) = deltaCoupling α at hmatch
    field_simp [hc.ne', hne] at hmatch ⊢; linarith
  have htan2 : Real.tan (u + γ) = τ / deltaCoupling α := by
    rw [coneLogDerivPrintedLHS] at hbad
    have hne : Real.tan (u + γ) ≠ 0 := by
      intro h0
      change τ / Real.tan (u + γ) = deltaCoupling α at hbad
      rw [h0, div_zero] at hbad
      exact hc.ne' hbad.symm
    change τ / Real.tan (u + γ) = deltaCoupling α at hbad
    field_simp [hc.ne', hne] at hbad ⊢; linarith
  have hcos1 : Real.cos (u - γ) ≠ 0 := by
    intro h0
    rw [Real.tan_eq_sin_div_cos, h0, div_zero] at htan1
    exact (div_pos hτ_pos hc).ne' htan1.symm
  have hcos2 : Real.cos (u + γ) ≠ 0 := by
    intro h0
    rw [Real.tan_eq_sin_div_cos, h0, div_zero] at htan2
    exact (div_pos hτ_pos hc).ne' htan2.symm
  have hsin_2g : Real.sin (2 * γ) = 0 := by
    have hsub : Real.sin ((u + γ) - (u - γ)) = 0 := by
      rw [Real.sin_sub]
      have hdiv := htan2.trans htan1.symm
      rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_eq_div_iff hcos2 hcos1] at hdiv
      linarith
    simpa [show (u + γ) - (u - γ) = 2 * γ by ring] using hsub
  exact hsin2.ne hsin_2g

/-- Literal radicand `(m + φ)^2 - (1 - α^2) / 4` appearing inside the square root of Eq. (69)
(`:836-841`). -/
def coneEnergyPrintedRadicand (α φ : ℝ) (m : ℤ) : ℝ :=
  ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2) / 4

theorem coneEnergyPrintedRadicand_def (α φ : ℝ) (m : ℤ) :
    coneEnergyPrintedRadicand α φ m = ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2) / 4 := by rfl

/-- Sign-corrected-radicand version of Eq. (69) (`:836-841`), where the radicand is replaced
by `(1 - α^2)/4 - (m + φ)^2 > 0` (avoiding any negative-square-root or division-by-zero
totalization), while retaining the printed `α` factor in `α √(...)`, the `- γ_{|λ|}` inside
`cot⁻¹`, and the single branch. -/
def coneEnergyPrintedPosRad (M a α φ : ℝ) (m : ℤ) : ℝ :=
  let s : ℝ := Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2);
  -(2 / (M * a ^ 2)) *
    Real.exp ((2 / (α * s)) *
      (Real.pi / 2 - Real.arctan ((1 - α) / (α * s) -
        Real.besselKImagPhase (coneAttractiveOrder α φ m))))

theorem coneEnergyPrintedPosRad_def (M a α φ : ℝ) (m : ℤ) :
    coneEnergyPrintedPosRad M a α φ m =
      let s : ℝ := Real.sqrt ((1 - α ^ 2) / 4 - ((m : ℝ) + φ) ^ 2);
      -(2 / (M * a ^ 2)) *
        Real.exp ((2 / (α * s)) *
          (Real.pi / 2 - Real.arctan ((1 - α) / (α * s) -
            Real.besselKImagPhase (coneAttractiveOrder α φ m)))) := by rfl

private lemma pi_div_two_sub_arctan_eq_arctan_inv {y : ℝ} (hy : 0 < y) :
    Real.pi / 2 - Real.arctan y = Real.arctan y⁻¹ := by
  have hlt : Real.arctan y < Real.pi / 2 := Real.arctan_lt_pi_div_two y
  have hpos : 0 < Real.arctan y := Real.arctan_pos.mpr hy
  have h1 : -(Real.pi / 2) < Real.pi / 2 - Real.arctan y := by linarith
  have h2 : Real.pi / 2 - Real.arctan y < Real.pi / 2 := by linarith
  rw [← Real.arctan_tan h1 h2, Real.tan_pi_div_two_sub, Real.tan_arctan]

private lemma arctan_le_self_of_pos {t : ℝ} (ht : 0 < t) : Real.arctan t ≤ t := by
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ 1 / (1 + x ^ 2)) ht
    Real.continuous_arctan.continuousOn (fun x _ ↦ Real.hasDerivAt_arctan x)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hc
  have hle : 1 / (1 + c ^ 2) ≤ 1 := by
    rw [div_le_one (by nlinarith [sq_nonneg c])]; nlinarith [sq_nonneg c]
  rw [hc, div_le_iff₀ ht] at hle
  linarith

private lemma four_fifths_mul_le_arctan {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    (4 / 5 : ℝ) * x ≤ Real.arctan x := by
  obtain ⟨c, ⟨hc0, hcx⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun y ↦ 1 / (1 + y ^ 2)) hx0
    Real.continuous_arctan.continuousOn (fun y _ ↦ Real.hasDerivAt_arctan y)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hc
  have hsq : 1 + c ^ 2 ≤ 5 / 4 := by nlinarith
  have hge : (4 / 5 : ℝ) ≤ 1 / (1 + c ^ 2) := by
    rw [le_div_iff₀ (by nlinarith)]; linarith
  rw [hc, le_div_iff₀ hx0] at hge
  linarith

/-- **Note 5.2d (Eq. (69), `:836-841`)**: totalization-free disproof of the printed
closed-form energy formula:
1. Under the cone attractive condition `((m : ℝ) + φ)^2 < (1 - α^2)/4`, the literal printed
   radicand `coneEnergyPrintedRadicand α φ m` is strictly negative, so no real square root exists.
2. Even after correcting the radicand sign (`coneEnergyPrintedPosRad`, where every square root
   and denominator is strictly positive), at `M = 1, a = 1, α = 1/2, m = 0` there is an attractive
   flux `φ` where the printed expression fails `coneLogDerivLHS = deltaCoupling α`, differs from
   every bound-state level `coneBoundEnergy 1 1 (1/2) φ 0 n` (`n : ℤ`), and misses the infinite
   discrete tower. -/
theorem erratum_line837_novel_formula :
    (∀ {α φ : ℝ} {m : ℤ}, ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4 →
      coneEnergyPrintedRadicand α φ m < 0 ∧
        ∀ s : ℝ, s ^ 2 ≠ coneEnergyPrintedRadicand α φ m) ∧
    ∃ φ : ℝ,
      let α : ℝ := 1 / 2
      let m : ℤ := 0
      (((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4) ∧
        let E := coneEnergyPrintedPosRad 1 1 α φ m
        E < 0 ∧
          coneLogDerivLHS 1 E 1 (coneAttractiveOrder α φ m) ≠ deltaCoupling α ∧
          (∀ n : ℤ, E ≠ coneBoundEnergy 1 1 α φ m n) ∧
          (Set.range (coneBoundEnergy 1 1 α φ m)).Infinite := by
  refine ⟨?_, ?_⟩
  · intro α φ m hm
    have hneg : coneEnergyPrintedRadicand α φ m < 0 := by
      rw [coneEnergyPrintedRadicand_def]; linarith
    exact ⟨hneg, fun s hs ↦ by nlinarith [sq_nonneg s]⟩
  · obtain ⟨τ, ⟨hre, him⟩, hτ0, hτ_lt⟩ :=
      (eventually_Gamma_one_add_I_mul_re_pos_im_neg.and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8))).exists
    set γ : ℝ := Real.besselKImagPhase τ
    have hγ_neg : γ < 0 := by
      rw [show γ = Real.besselKImagPhase τ from rfl, Real.besselKImagPhase_def]
      exact Complex.arg_neg_iff.mpr him
    have hγ_gt : -(Real.pi / 2) < γ := by
      rw [show γ = Real.besselKImagPhase τ from rfl, Real.besselKImagPhase_def]
      exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)
    set φ : ℝ := Real.sqrt (3 / 16 - (τ / 2) ^ 2)
    have hrad : 0 < 3 / 16 - (τ / 2) ^ 2 := by nlinarith
    have hφ_sq : φ ^ 2 = 3 / 16 - (τ / 2) ^ 2 := Real.sq_sqrt hrad.le
    have hm : (((0 : ℤ) : ℝ) + φ) ^ 2 < (1 - (1 / 2 : ℝ) ^ 2) / 4 := by
      simp only [Int.cast_zero, zero_add]; nlinarith [hφ_sq, sq_pos_of_ne_zero hτ0.ne']
    have hs_eq : Real.sqrt ((1 - (1 / 2 : ℝ) ^ 2) / 4 - (((0 : ℤ) : ℝ) + φ) ^ 2) = τ / 2 := by
      have harg : (1 - (1 / 2 : ℝ) ^ 2) / 4 - (((0 : ℤ) : ℝ) + φ) ^ 2 = (τ / 2) ^ 2 := by
        simp only [Int.cast_zero, zero_add]; linarith [hφ_sq]
      rw [harg, Real.sqrt_sq (by linarith)]
    have hτ_eq : coneAttractiveOrder (1 / 2) φ 0 = τ := by
      rw [coneAttractiveOrder_formula (by norm_num : (0 : ℝ) < 1 / 2) φ 0 hm.le, hs_eq]
      ring
    set E : ℝ := coneEnergyPrintedPosRad 1 1 (1 / 2) φ 0
    have hE_neg : E < 0 := by
      dsimp only [E]
      rw [coneEnergyPrintedPosRad_def]
      exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)
    have hne_all : ∀ n : ℤ, E ≠ coneBoundEnergy 1 1 (1 / 2) φ 0 n := by
      intro n heq
      dsimp only [E] at heq
      rw [coneEnergyPrintedPosRad_def, coneBoundEnergy_def] at heq
      dsimp only at heq
      rw [hs_eq, hτ_eq] at heq
      have hexp_eq :
          (2 / ((1 / 2 : ℝ) * (τ / 2))) *
              (Real.pi / 2 - Real.arctan ((1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (τ / 2)) - γ)) =
            (2 / τ) *
              (Real.pi / 2 - Real.arctan ((1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * τ)) +
                γ + (n : ℝ) * Real.pi) := by
        apply Real.exp_injective
        have hc : -(2 / ((1 : ℝ) * (1 : ℝ) ^ 2)) ≠ 0 := by norm_num
        exact mul_left_cancel₀ hc heq
      have hcoef : (2 / ((1 / 2 : ℝ) * (τ / 2))) = (2 / τ) * 4 := by field_simp [hτ0.ne']; ring
      have harg1 : (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (τ / 2)) = 2 / τ := by
        field_simp [hτ0.ne']; ring
      have harg2 : (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * τ) = 1 / τ := by
        field_simp [hτ0.ne']; ring
      rw [hcoef, harg1, harg2, mul_assoc] at hexp_eq
      have h2τ : (2 / τ) ≠ 0 := div_ne_zero two_ne_zero hτ0.ne'
      have hmain := mul_left_cancel₀ h2τ hexp_eq
      have hy_pos : 0 < 2 / τ - γ := by
        have : 0 < 2 / τ := div_pos two_pos hτ0
        linarith
      have hinv1 := pi_div_two_sub_arctan_eq_arctan_inv hy_pos
      have hinv2 : Real.pi / 2 - Real.arctan (1 / τ) = Real.arctan τ := by
        have h := pi_div_two_sub_arctan_eq_arctan_inv (div_pos one_pos hτ0)
        rwa [inv_div, div_one] at h
      rw [hinv1, hinv2] at hmain
      set x : ℝ := (2 / τ - γ)⁻¹
      have hx_pos : 0 < x := inv_pos.mpr hy_pos
      have hx_lt : x < τ / 2 := by
        have hgt : 2 / τ < 2 / τ - γ := by linarith
        have h1 : (2 / τ - γ)⁻¹ < (2 / τ)⁻¹ := inv_strictAnti₀ (div_pos two_pos hτ0) hgt
        rwa [inv_div] at h1
      have hx_gt : 4 * τ / 9 < x := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have h2lt : 2 < 1 / (4 * τ) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        have hupper : 2 / τ - γ < 9 / (4 * τ) := by
          have : 2 / τ + 1 / (4 * τ) = 9 / (4 * τ) := by field_simp [hτ0.ne']; ring
          linarith
        have h1 : (9 / (4 * τ))⁻¹ < (2 / τ - γ)⁻¹ := inv_strictAnti₀ hy_pos hupper
        rwa [inv_div] at h1
      have hLHS_gt : τ < 4 * Real.arctan x := by
        have h1 := four_fifths_mul_le_arctan hx_pos (by linarith)
        nlinarith
      have hLHS_lt : 4 * Real.arctan x < 1 / 4 := by
        have h1 := arctan_le_self_of_pos hx_pos
        linarith
      have hRHS0_lt : Real.arctan τ + γ < τ := by
        have h1 := arctan_le_self_of_pos hτ0
        linarith
      have hRHS0_gt : -(Real.pi / 2) < Real.arctan τ + γ := by
        have h1 := Real.arctan_pos.mpr hτ0
        linarith
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · have hn_le : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have : Real.arctan τ + γ + (n : ℝ) * Real.pi < 0 := by nlinarith
        linarith
      · simp only [Int.cast_zero, zero_mul, add_zero] at hmain
        linarith
      · have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have : Real.pi / 2 < Real.arctan τ + γ + (n : ℝ) * Real.pi := by nlinarith
        linarith
    have hnot_match : coneLogDerivLHS 1 E 1 (coneAttractiveOrder (1 / 2) φ 0) ≠
        deltaCoupling (1 / 2) := by
      intro hmatch
      obtain ⟨n, hn⟩ := (coneLogDerivLHS_eq_deltaCoupling_iff one_pos hE_neg one_pos
        (by norm_num) (by norm_num) φ 0 hm).mp hmatch
      exact hne_all n hn
    exact ⟨φ, hm, hE_neg, hnot_match, hne_all,
      coneBoundEnergy_infinite one_pos one_pos (by norm_num) φ 0 hm⟩

/-- **Erratum 5.2e (`:844-848`)**:
(1) `m + φ = 0` is equivalent to `λ² < 0` on a cone (`0 < α < 1`) when `φ = 0`, NOT in general:
at `α = 1/2, φ = 1/4, m = 0`, `m + φ = 1/4 ≠ 0` yet `λ² = -1/2 < 0` and admits an infinite tower
of negative-energy bound states solving `coneLogDerivLHS = deltaCoupling` and giving `L²`
eigenstates of concrete self-adjoint extensions `coneSelfAdjointExt`. -/
theorem erratum_line844_nonzero_mode_and_infinite_tower :
    (∀ {α : ℝ}, 0 < α → α < 1 → ∀ m : ℤ,
      effectiveAngMomSq α 0 m < 0 ↔ m = 0) ∧
    let α : ℝ := 1 / 2
    let φ : ℝ := 1 / 4
    let m : ℤ := 0
    ((m : ℝ) + φ ≠ 0 ∧ effectiveAngMomSq α φ m < 0 ∧
      (Set.range (coneBoundEnergy 1 1 α φ m)).Infinite ∧
      ∀ n : ℤ,
        let E := coneBoundEnergy 1 1 α φ m n
        E < 0 ∧
        coneLogDerivLHS 1 E 1 (coneAttractiveOrder α φ m) = deltaCoupling α ∧
        IntegrableOn (fun r : ℝ ↦ r * ‖(coneBoundState 1 E α φ m r : ℂ)‖ ^ 2) (Set.Ioi 0) ∧
        ∃ ρ ∈ Set.Ico 0 (2 * Real.pi),
          ∃ hu : radialBesselImagMode (coneAttractiveOrder α φ m)
              (show 0 < ((Real.sqrt (-2 * 1 * E) : ℝ) : ℂ).re by
                rw [Complex.ofReal_re, Real.sqrt_pos]
                have := coneBoundEnergy_neg one_pos one_pos α φ m n
                nlinarith) ∈
              (coneSelfAdjointExt α φ m ρ).domain,
            coneSelfAdjointExt α φ m ρ
              ⟨radialBesselImagMode (coneAttractiveOrder α φ m)
                (show 0 < ((Real.sqrt (-2 * 1 * E) : ℝ) : ℂ).re by
                  rw [Complex.ofReal_re, Real.sqrt_pos]
                  have := coneBoundEnergy_neg one_pos one_pos α φ m n
                  nlinarith), hu⟩ =
              ((2 * 1 * E : ℝ) : ℂ) • radialBesselImagMode (coneAttractiveOrder α φ m)
                (show 0 < ((Real.sqrt (-2 * 1 * E) : ℝ) : ℂ).re by
                  rw [Complex.ofReal_re, Real.sqrt_pos]
                  have := coneBoundEnergy_neg one_pos one_pos α φ m n
                  nlinarith)) := by
  refine ⟨?_, ?_⟩
  · intro α hα0 hα1 m
    rw [effectiveAngMomSq_lt_zero_iff hα0 0 m, add_zero]
    constructor
    · intro hlt
      have hm_sq : (m : ℝ) ^ 2 < 1 / 4 := by
        have : (1 - α ^ 2) / 4 < 1 / 4 := by nlinarith [sq_pos_of_ne_zero hα0.ne']
        linarith
      have hm_lt1 : |(m : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith
      have hmi : |m| < 1 := by exact_mod_cast hm_lt1
      have : -1 < m ∧ m < 1 := abs_lt.mp hmi
      omega
    · rintro rfl
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      nlinarith [mul_pos hα0 (sub_pos.mpr hα1)]
  · have hm : (((0 : ℤ) : ℝ) + (1 / 4 : ℝ)) ^ 2 < (1 - (1 / 2 : ℝ) ^ 2) / 4 := by norm_num
    refine ⟨by norm_num, (effectiveAngMomSq_lt_zero_iff (by norm_num) (1 / 4) 0).mpr hm,
      coneBoundEnergy_infinite one_pos one_pos (by norm_num) (1 / 4) 0 hm, ?_⟩
    intro n
    set E : ℝ := coneBoundEnergy 1 1 (1 / 2) (1 / 4) 0 n
    have hE : E < 0 := coneBoundEnergy_neg one_pos one_pos (1 / 2) (1 / 4) 0 n
    exact ⟨hE,
      (coneLogDerivLHS_eq_deltaCoupling_iff one_pos hE one_pos (by norm_num) (by norm_num)
        (1 / 4) 0 hm).mpr ⟨n, rfl⟩,
      coneBoundState_mem_L2 one_pos hE (1 / 2) (1 / 4) 0,
      coneBoundState_mem_selfAdjointExt one_pos hE (by norm_num) (1 / 4) 0 hm⟩

end Papers.arxiv_1502_07151

end
