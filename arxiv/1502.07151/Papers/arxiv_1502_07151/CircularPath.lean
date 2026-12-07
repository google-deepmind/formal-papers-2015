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

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Particle Describing a Circular Path in an Aharonov--Bohm Conical Geometry

This module formalizes Section 4 (Eqs. (29)–(33)) of Silva, Ulhoa, Andrade, Filgueiras, and
Amorin (`arXiv:1502.07151v2`), analyzing a spinless charged particle constrained to a circle of
radius `R` on a cone or anti-cone in the presence of an Aharonov--Bohm flux tube.

## Main Definitions

* `Papers.arxiv_1502_07151.circularEnergyParam`: the effective azimuthal spectral parameter
  `\mathcal{E} = 2 M α² R² E - φ² + (1 - α²) / 4`.
* `Papers.arxiv_1502_07151.circularRingEnergy`: the quantized circular-path energy levels
  `E_m = (4 (m + φ)² - (1 - α²)) / (8 M α² R²)` (Eq. (32)).
* `Papers.arxiv_1502_07151.circularAzimuthalODE`: the constant-coefficient azimuthal ODE
  `χ'' + 2 i φ χ' + \mathcal{E} χ = 0` (Eq. (29)).
* `Papers.arxiv_1502_07151.azimuthalModes` and
  `Papers.arxiv_1502_07151.periodicSolutionSubmodule`: integer roots of the characteristic
  polynomial and the `ℂ`-submodule of `2π`-periodic solutions.

## Main Results

* Plane-wave ansatz (`circularAzimuthalODE_exp_iff`, `circularAzimuthalODE_exp_sqrt_iff`),
  `2π`-periodicity quantization (`exp_periodic_two_pi_iff`), and exact eigenenergy equivalence
  (`circularAzimuthal_eigenenergy_iff`).
* Gauge conjugation `v(θ) = exp(i φ θ) u(θ)` (`circularAzimuthalODE_conjugate_iff`) and complete
  general solution classification on `ℝ` across positive, zero, and negative discriminants.
* Fourier-analytic necessity (`circularAzimuthalODE_periodic_eigenenergy`) together with an
  explicit basis, `≤ 2` dimension bound, and eigenspace multiplicity classification for
  `periodicSolutionSubmodule`.
* Curvature energy shift, `α = 1` flat-space reduction, and complete degeneracy lifting
  characterization (`circularRingEnergy_eq_iff`, `injective_circularRingEnergy_iff`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1502_07151

open Complex MeasureTheory AddCircle intervalIntegral

/-! ### 1. Parameters, Energy Relation, and Azimuthal ODE -/

/-- Effective azimuthal spectral parameter for mass `M`, conical parameter `α`, radius `R`,
flux `φ`, and energy `E`. -/
noncomputable def circularEnergyParam (M α R φ E : ℝ) : ℝ :=
  2 * M * α ^ 2 * R ^ 2 * E - φ ^ 2 + (1 - α ^ 2) / 4

theorem circularEnergyParam_def (M α R φ E : ℝ) :
    circularEnergyParam M α R φ E = 2 * M * α ^ 2 * R ^ 2 * E - φ ^ 2 + (1 - α ^ 2) / 4 := by
  rfl

/-- Discrete circular-ring energy eigenvalue indexed by the integer angular momentum `m`. -/
noncomputable def circularRingEnergy (M α R φ : ℝ) (m : ℤ) : ℝ :=
  (4 * ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2)) / (8 * M * α ^ 2 * R ^ 2)

theorem circularRingEnergy_def (M α R φ : ℝ) (m : ℤ) :
    circularRingEnergy M α R φ m =
      (4 * ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2)) / (8 * M * α ^ 2 * R ^ 2) := by
  rfl

/-- Constant-coefficient azimuthal differential equation on `ℝ` for angular wavefunctions. -/
def circularAzimuthalODE (φ calE : ℝ) (χ : ℝ → ℂ) : Prop :=
  (∀ θ : ℝ, DifferentiableAt ℝ χ θ ∧ DifferentiableAt ℝ (deriv χ) θ) ∧
    ∀ θ : ℝ,
      deriv (deriv χ) θ + 2 * Complex.I * (φ : ℂ) * deriv χ θ + (calE : ℂ) * χ θ = 0

theorem circularAzimuthalODE_iff (φ calE : ℝ) (χ : ℝ → ℂ) :
    circularAzimuthalODE φ calE χ ↔
      (∀ θ : ℝ, DifferentiableAt ℝ χ θ ∧ DifferentiableAt ℝ (deriv χ) θ) ∧
        ∀ θ : ℝ,
          deriv (deriv χ) θ + 2 * Complex.I * (φ : ℂ) * deriv χ θ + (calE : ℂ) * χ θ = 0 := by
  rfl

theorem phi_sq_add_circularEnergyParam (M α R φ E : ℝ) :
    φ ^ 2 + circularEnergyParam M α R φ E = 2 * M * α ^ 2 * R ^ 2 * E + (1 - α ^ 2) / 4 := by
  rw [circularEnergyParam_def]
  ring

theorem circularEnergyParam_sub_sq_iff {M α R φ E : ℝ} (hM : M ≠ 0) (hα : α ≠ 0)
    (hR : R ≠ 0) (m : ℝ) :
    m ^ 2 + 2 * φ * m - circularEnergyParam M α R φ E = 0 ↔
      E = (4 * (m + φ) ^ 2 - (1 - α ^ 2)) / (8 * M * α ^ 2 * R ^ 2) := by
  have hden : 8 * M * α ^ 2 * R ^ 2 ≠ 0 := by positivity
  rw [circularEnergyParam_def, eq_div_iff hden]
  constructor <;> intro h <;> linarith

theorem circularEnergyParam_int_eq_zero_iff {M α R φ E : ℝ} (hM : M ≠ 0) (hα : α ≠ 0)
    (hR : R ≠ 0) (m : ℤ) :
    (m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - circularEnergyParam M α R φ E = 0 ↔
      E = circularRingEnergy M α R φ m := by
  rw [circularRingEnergy_def]
  exact circularEnergyParam_sub_sq_iff hM hα hR (m : ℝ)

theorem circularAzimuthalODE_zero (φ calE : ℝ) : circularAzimuthalODE φ calE 0 := by
  refine ⟨fun _ ↦ ⟨differentiableAt_const _, ?_⟩, fun _ ↦ ?_⟩ <;> simp

theorem circularAzimuthalODE.add {φ calE : ℝ} {u v : ℝ → ℂ}
    (hu : circularAzimuthalODE φ calE u) (hv : circularAzimuthalODE φ calE v) :
    circularAzimuthalODE φ calE (u + v) := by
  have hd : deriv (u + v) = deriv u + deriv v := funext fun θ ↦ deriv_add (hu.1 θ).1 (hv.1 θ).1
  refine ⟨fun θ ↦ ⟨(hu.1 θ).1.add (hv.1 θ).1, ?_⟩, fun θ ↦ ?_⟩
  · rw [hd]; exact (hu.1 θ).2.add (hv.1 θ).2
  · have h2 : deriv (deriv (u + v)) θ = deriv (deriv u) θ + deriv (deriv v) θ := by
      rw [hd]; exact deriv_add (hu.1 θ).2 (hv.1 θ).2
    have h1 : deriv (u + v) θ = deriv u θ + deriv v θ := congrFun hd θ
    rw [h2, h1, Pi.add_apply]
    linear_combination hu.2 θ + hv.2 θ

theorem circularAzimuthalODE.smul {φ calE : ℝ} (c : ℂ) {u : ℝ → ℂ}
    (hu : circularAzimuthalODE φ calE u) : circularAzimuthalODE φ calE (c • u) := by
  have hd : deriv (c • u) = c • deriv u := funext fun θ ↦ deriv_const_smul c (hu.1 θ).1
  refine ⟨fun θ ↦ ⟨(hu.1 θ).1.const_smul c, ?_⟩, fun θ ↦ ?_⟩
  · rw [hd]; exact (hu.1 θ).2.const_smul c
  · have h2 : deriv (deriv (c • u)) θ = c * deriv (deriv u) θ := by
      rw [hd]; simpa [smul_eq_mul] using deriv_const_smul c (hu.1 θ).2
    have h1 : deriv (c • u) θ = c * deriv u θ := by
      simpa [smul_eq_mul] using congrFun hd θ
    rw [h2, h1, Pi.smul_apply, smul_eq_mul]
    linear_combination c * hu.2 θ

theorem circularAzimuthalODE.continuous {φ calE : ℝ} {u : ℝ → ℂ}
    (hu : circularAzimuthalODE φ calE u) : Continuous u :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hu.1 θ).1.continuousAt

theorem circularAzimuthalODE.continuous_deriv {φ calE : ℝ} {u : ℝ → ℂ}
    (hu : circularAzimuthalODE φ calE u) : Continuous (deriv u) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hu.1 θ).2.continuousAt

theorem circularAzimuthalODE.continuous_secondDeriv {φ calE : ℝ} {u : ℝ → ℂ}
    (hu : circularAzimuthalODE φ calE u) : Continuous (deriv (deriv u)) := by
  have hcont : Continuous (fun θ : ℝ ↦
      -(2 * Complex.I * (φ : ℂ) * deriv u θ + (calE : ℂ) * u θ)) :=
    ((continuous_const.mul hu.continuous_deriv).add (continuous_const.mul hu.continuous)).neg
  refine hcont.congr fun θ ↦ ?_
  linear_combination -hu.2 θ

/-! ### 2. Plane-Wave Ansatz and Characteristic Roots -/

private theorem hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (θ : ℂ))) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

/-- A nonzero plane wave `θ ↦ A exp(i m θ)` solves the azimuthal ODE iff `m` satisfies the
characteristic quadratic `m² + 2 φ m - \mathcal{E} = 0`. -/
theorem circularAzimuthalODE_exp_iff {A : ℂ} (hA : A ≠ 0) (m φ calE : ℝ) :
    circularAzimuthalODE φ calE (fun θ : ℝ ↦ A * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) ↔
      m ^ 2 + 2 * φ * m - calE = 0 := by
  let f : ℝ → ℂ := fun θ ↦ A * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  have hf1 : ∀ θ : ℝ, HasDerivAt f (Complex.I * (m : ℂ) * f θ) θ := fun θ ↦ by
    have h := (hasDerivAt_cexp_const_mul_ofReal (Complex.I * (m : ℂ)) θ).const_mul A
    convert h using 1
    simp only [f]; ring
  have hderiv1 : deriv f = fun θ ↦ Complex.I * (m : ℂ) * f θ := funext fun θ ↦ (hf1 θ).deriv
  have hf2 : ∀ θ : ℝ, HasDerivAt (deriv f) (-(m : ℂ) ^ 2 * f θ) θ := fun θ ↦ by
    rw [hderiv1]
    have h := (hf1 θ).const_mul (Complex.I * (m : ℂ))
    convert h using 1
    calc -(m : ℂ) ^ 2 * f θ = (Complex.I * Complex.I) * (m : ℂ) ^ 2 * f θ := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (m : ℂ) * (Complex.I * (m : ℂ) * f θ) := by ring
  constructor
  · intro hode
    have h0 := hode.2 0
    dsimp only at h0
    change deriv (deriv f) 0 + 2 * Complex.I * (φ : ℂ) * deriv f 0 + (calE : ℂ) * f 0 = 0 at h0
    rw [(hf2 0).deriv, (hf1 0).deriv] at h0
    have hne : f 0 ≠ 0 := mul_ne_zero hA (Complex.exp_ne_zero _)
    have hcoeff : -(((m ^ 2 + 2 * φ * m - calE : ℝ) : ℂ)) * f 0 = 0 := by
      push_cast
      calc -((m : ℂ) ^ 2 + 2 * (φ : ℂ) * (m : ℂ) - (calE : ℂ)) * f 0
          = -(m : ℂ) ^ 2 * f 0 + 2 * (Complex.I * Complex.I) * (φ : ℂ) * (m : ℂ) * f 0 +
              (calE : ℂ) * f 0 := by rw [Complex.I_mul_I]; ring
        _ = -(m : ℂ) ^ 2 * f 0 + 2 * Complex.I * (φ : ℂ) * (Complex.I * (m : ℂ) * f 0) +
              (calE : ℂ) * f 0 := by ring
        _ = 0 := h0
    exact Complex.ofReal_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hne))
  · intro hchar
    refine ⟨fun θ ↦ ⟨(hf1 θ).differentiableAt, (hf2 θ).differentiableAt⟩, fun θ ↦ ?_⟩
    change deriv (deriv f) θ + 2 * Complex.I * (φ : ℂ) * deriv f θ + (calE : ℂ) * f θ = 0
    rw [(hf2 θ).deriv, (hf1 θ).deriv]
    have hC : ((m ^ 2 + 2 * φ * m - calE : ℝ) : ℂ) = 0 := by exact_mod_cast hchar
    calc
      -(m : ℂ) ^ 2 * f θ + 2 * Complex.I * (φ : ℂ) * (Complex.I * (m : ℂ) * f θ) +
          (calE : ℂ) * f θ
        = -(m : ℂ) ^ 2 * f θ + 2 * (Complex.I * Complex.I) * (φ : ℂ) * (m : ℂ) * f θ +
            (calE : ℂ) * f θ := by ring
      _ = -(((m ^ 2 + 2 * φ * m - calE : ℝ) : ℂ)) * f θ := by
            rw [Complex.I_mul_I]; push_cast; ring
      _ = 0 := by rw [hC, neg_zero, zero_mul]

/-- Solution formula for the characteristic quadratic `m² + 2 φ m - \mathcal{E} = 0`. -/
theorem charPoly_eq_zero_iff (m φ calE : ℝ) :
    m ^ 2 + 2 * φ * m - calE = 0 ↔
      0 ≤ φ ^ 2 + calE ∧
        (m = -φ + Real.sqrt (φ ^ 2 + calE) ∨ m = -φ - Real.sqrt (φ ^ 2 + calE)) := by
  constructor
  · intro h
    have hsq : (m + φ) ^ 2 = φ ^ 2 + calE := by linarith
    have hnn : 0 ≤ φ ^ 2 + calE := by rw [← hsq]; exact sq_nonneg _
    have hsqrt : (m + φ) ^ 2 = (Real.sqrt (φ ^ 2 + calE)) ^ 2 := by rw [hsq, Real.sq_sqrt hnn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt with hp | hm
    · exact ⟨hnn, Or.inl (by linarith)⟩
    · exact ⟨hnn, Or.inr (by linarith)⟩
  · rintro ⟨hnn, hroot | hroot⟩
    · have h2 := congrArg (· ^ 2) (show m + φ = Real.sqrt (φ ^ 2 + calE) by linarith)
      rw [Real.sq_sqrt hnn] at h2; linarith
    · have h2 := congrArg (· ^ 2) (show m + φ = -Real.sqrt (φ ^ 2 + calE) by linarith)
      rw [neg_sq, Real.sq_sqrt hnn] at h2; linarith

theorem circularAzimuthalODE_exp_sqrt_iff {A : ℂ} (hA : A ≠ 0) (m φ calE : ℝ) :
    circularAzimuthalODE φ calE (fun θ : ℝ ↦ A * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) ↔
      0 ≤ φ ^ 2 + calE ∧
        (m = -φ + Real.sqrt (φ ^ 2 + calE) ∨ m = -φ - Real.sqrt (φ ^ 2 + calE)) :=
  (circularAzimuthalODE_exp_iff hA m φ calE).trans (charPoly_eq_zero_iff m φ calE)

/-- A nonzero plane wave `θ ↦ A exp(i m θ)` is `2π`-periodic iff `m` is an integer. -/
theorem exp_periodic_two_pi_iff {A : ℂ} (hA : A ≠ 0) (m : ℝ) :
    (∀ θ : ℝ,
        A * Complex.exp (Complex.I * (m : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          A * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) ↔
      ∃ k : ℤ, m = k := by
  constructor
  · intro hper
    have h0 := hper 0
    simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
      mul_left_cancel₀ hA (by simpa using h0)
    rw [Complex.exp_eq_one_iff] at hexp
    rcases hexp with ⟨k, hk⟩
    have hmul : (m : ℂ) * (Complex.I * (2 * (Real.pi : ℂ))) =
        (k : ℂ) * (Complex.I * (2 * (Real.pi : ℂ))) := by
      push_cast at hk ⊢; linear_combination hk
    have hne : Complex.I * (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact ⟨k, by exact_mod_cast mul_right_cancel₀ hne hmul⟩
  · rintro ⟨k, rfl⟩ θ
    congr 1
    have hsum : Complex.I * ((k : ℝ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * ((k : ℝ) : ℂ) * (θ : ℂ) + (k : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem periodic_exp_two_pi_iff {A : ℂ} (hA : A ≠ 0) (m : ℝ) :
    Function.Periodic (fun θ : ℝ ↦ A * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        (2 * Real.pi) ↔
      ∃ k : ℤ, m = k :=
  exp_periodic_two_pi_iff hA m

/-- Exact eigenenergy characterization for an integer plane wave `θ ↦ A exp(i m θ)`. -/
theorem circularAzimuthal_eigenenergy_iff {M α R φ E : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hR : 0 < R) {A : ℂ} (hA : A ≠ 0) (m : ℤ) :
    circularAzimuthalODE φ (circularEnergyParam M α R φ E)
        (fun θ : ℝ ↦ A * Complex.exp (Complex.I * ((m : ℝ) : ℂ) * (θ : ℂ))) ↔
      E = circularRingEnergy M α R φ m :=
  (circularAzimuthalODE_exp_iff hA (m : ℝ) φ (circularEnergyParam M α R φ E)).trans
    (circularEnergyParam_int_eq_zero_iff hM.ne' hα.ne' hR.ne' m)

/-! ### 3. Gauge Conjugation and General Solution Classification on `ℝ` -/

private theorem deriv_sub_mul_eq_zero_iff (r : ℂ) (y : ℝ → ℂ) :
    (Differentiable ℝ y ∧ ∀ θ : ℝ, deriv y θ - r * y θ = 0) ↔
      ∃ c : ℂ, ∀ θ : ℝ, y θ = c * Complex.exp (r * (θ : ℂ)) := by
  constructor
  · rintro ⟨hy, hode⟩
    let g : ℝ → ℂ := fun θ ↦ y θ * Complex.exp (-r * (θ : ℂ))
    have hg : ∀ θ : ℝ, HasDerivAt g 0 θ := fun θ ↦ by
      convert (hy θ).hasDerivAt.mul (hasDerivAt_cexp_const_mul_ofReal (-r) θ) using 1
      linear_combination Complex.exp (-r * (θ : ℂ)) * (hode θ).symm
    refine ⟨y 0, fun θ ↦ ?_⟩
    have hconst : g θ = g 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) θ 0
    have hzero : -r * (θ : ℂ) + r * (θ : ℂ) = 0 := by ring
    calc y θ = g θ * Complex.exp (r * (θ : ℂ)) := by
          simp only [g, mul_assoc, ← Complex.exp_add, hzero, Complex.exp_zero, mul_one]
      _ = y 0 * Complex.exp (r * (θ : ℂ)) := by rw [hconst]; simp [g]
  · rintro ⟨c, hc⟩
    rw [funext hc]
    refine ⟨fun θ ↦ ((hasDerivAt_cexp_const_mul_ofReal r θ).const_mul c).differentiableAt,
      fun θ ↦ ?_⟩
    rw [((hasDerivAt_cexp_const_mul_ofReal r θ).const_mul c).deriv]; ring

private theorem circularAzimuthalODE_mul_exp (φ ψ calE : ℝ) (u : ℝ → ℂ)
    (hu : circularAzimuthalODE φ calE u) :
    circularAzimuthalODE (φ - ψ) (calE + 2 * φ * ψ - ψ ^ 2)
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (ψ : ℂ) * (θ : ℂ)) * u θ) := by
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (ψ : ℂ) * (θ : ℂ))
  let w : ℝ → ℂ := fun θ ↦ e θ * u θ
  have he : ∀ θ : ℝ, HasDerivAt e (Complex.I * (ψ : ℂ) * e θ) θ :=
    fun θ ↦ hasDerivAt_cexp_const_mul_ofReal (Complex.I * (ψ : ℂ)) θ
  have hw1 : ∀ θ : ℝ, HasDerivAt w (e θ * (deriv u θ + Complex.I * (ψ : ℂ) * u θ)) θ :=
    fun θ ↦ by convert (he θ).mul (hu.1 θ).1.hasDerivAt using 1; ring
  have hd1 : deriv w = fun θ ↦ e θ * (deriv u θ + Complex.I * (ψ : ℂ) * u θ) :=
    funext fun θ ↦ (hw1 θ).deriv
  have hw2 : ∀ θ : ℝ,
      HasDerivAt (deriv w)
        (e θ * (deriv (deriv u) θ + 2 * Complex.I * (ψ : ℂ) * deriv u θ -
          (ψ : ℂ) ^ 2 * u θ)) θ := fun θ ↦ by
    rw [hd1]
    have hc : HasDerivAt (fun t : ℝ ↦ deriv u t + Complex.I * (ψ : ℂ) * u t)
        (deriv (deriv u) θ + Complex.I * (ψ : ℂ) * deriv u θ) θ :=
      (hu.1 θ).2.hasDerivAt.add ((hu.1 θ).1.hasDerivAt.const_mul (Complex.I * (ψ : ℂ)))
    convert (he θ).mul hc using 1
    calc
      e θ * (deriv (deriv u) θ + 2 * Complex.I * (ψ : ℂ) * deriv u θ - (ψ : ℂ) ^ 2 * u θ)
        = e θ * (deriv (deriv u) θ + 2 * Complex.I * (ψ : ℂ) * deriv u θ +
            (Complex.I * Complex.I) * (ψ : ℂ) ^ 2 * u θ) := by rw [Complex.I_mul_I]; ring
      _ = Complex.I * (ψ : ℂ) * e θ * (deriv u θ + Complex.I * (ψ : ℂ) * u θ) +
            e θ * (deriv (deriv u) θ + Complex.I * (ψ : ℂ) * deriv u θ) := by ring
  refine ⟨fun θ ↦ ⟨(hw1 θ).differentiableAt, (hw2 θ).differentiableAt⟩, fun θ ↦ ?_⟩
  change deriv (deriv w) θ + 2 * Complex.I * ((φ - ψ : ℝ) : ℂ) * deriv w θ +
    ((calE + 2 * φ * ψ - ψ ^ 2 : ℝ) : ℂ) * w θ = 0
  rw [(hw2 θ).deriv, (hw1 θ).deriv]
  push_cast
  calc
    e θ * (deriv (deriv u) θ + 2 * Complex.I * (ψ : ℂ) * deriv u θ - (ψ : ℂ) ^ 2 * u θ) +
        2 * Complex.I * ((φ : ℂ) - (ψ : ℂ)) *
          (e θ * (deriv u θ + Complex.I * (ψ : ℂ) * u θ)) +
        ((calE : ℂ) + 2 * (φ : ℂ) * (ψ : ℂ) - (ψ : ℂ) ^ 2) * (e θ * u θ)
      = e θ * (deriv (deriv u) θ + 2 * Complex.I * (φ : ℂ) * deriv u θ + (calE : ℂ) * u θ) +
          2 * (Complex.I * Complex.I + 1) * ((φ : ℂ) - (ψ : ℂ)) * (ψ : ℂ) * e θ * u θ := by
          ring
    _ = 0 := by rw [hu.2 θ, mul_zero, Complex.I_mul_I]; ring

private theorem exp_neg_I_mul_cancel (a : ℂ) :
    Complex.exp (-a) * Complex.exp a = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Gauge conjugation `v(θ) = exp(i φ θ) u(θ)` transforms `u'' + 2 i φ u' + \mathcal{E} u = 0`
into the zero-flux harmonic oscillator `v'' + (φ² + \mathcal{E}) v = 0`. -/
theorem circularAzimuthalODE_conjugate_iff (φ calE : ℝ) (u : ℝ → ℂ) :
    circularAzimuthalODE φ calE u ↔
      circularAzimuthalODE 0 (φ ^ 2 + calE)
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ) * (θ : ℂ)) * u θ) := by
  constructor
  · intro hu
    have h := circularAzimuthalODE_mul_exp φ φ calE u hu
    convert h using 2 <;> ring
  · intro hv
    have h := circularAzimuthalODE_mul_exp 0 (-φ) (φ ^ 2 + calE)
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (φ : ℂ) * (θ : ℂ)) * u θ) hv
    have heq : (fun θ : ℝ ↦ Complex.exp (Complex.I * ((-φ : ℝ) : ℂ) * (θ : ℂ)) *
        (Complex.exp (Complex.I * (φ : ℂ) * (θ : ℂ)) * u θ)) = u := by
      ext θ
      have hneg : Complex.I * ((-φ : ℝ) : ℂ) * (θ : ℂ) = -(Complex.I * (φ : ℂ) * (θ : ℂ)) := by
        push_cast; ring
      rw [← mul_assoc, hneg, exp_neg_I_mul_cancel, one_mul]
    rw [heq] at h
    convert h using 2 <;> ring

theorem circularAzimuthalODE_zero_flux_eq_zero_iff (v : ℝ → ℂ) :
    circularAzimuthalODE 0 0 v ↔ ∃ A B : ℂ, ∀ θ : ℝ, v θ = A + B * (θ : ℂ) := by
  constructor
  · intro hode
    have hdd : ∀ θ : ℝ, deriv (deriv v) θ = 0 := fun θ ↦ by simpa using hode.2 θ
    have hconst_d : ∀ θ : ℝ, deriv v θ = deriv v 0 :=
      fun θ ↦ is_const_of_deriv_eq_zero (fun t ↦ (hode.1 t).2) hdd θ 0
    let g : ℝ → ℂ := fun θ ↦ v θ - deriv v 0 * (θ : ℂ)
    have hg : ∀ θ : ℝ, HasDerivAt g 0 θ := fun θ ↦ by
      have h2 : HasDerivAt (fun t : ℝ ↦ deriv v 0 * (t : ℂ)) (deriv v 0) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (deriv v 0)
      convert (hode.1 θ).1.hasDerivAt.sub h2 using 1
      rw [hconst_d θ, sub_self]
    refine ⟨v 0, deriv v 0, fun θ ↦ ?_⟩
    have hθ := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
      (fun t ↦ (hg t).deriv) θ 0
    simp only [g, Complex.ofReal_zero, mul_zero, sub_zero] at hθ
    linear_combination hθ
  · rintro ⟨A, B, hv⟩
    rw [funext hv]
    have h1 : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ A + B * (t : ℂ)) B θ := fun θ ↦ by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul B).const_add A
    have hd1 : deriv (fun t : ℝ ↦ A + B * (t : ℂ)) = fun _ ↦ B := funext fun θ ↦ (h1 θ).deriv
    refine ⟨fun θ ↦ ⟨(h1 θ).differentiableAt, ?_⟩, fun θ ↦ ?_⟩
    · rw [hd1]; exact differentiableAt_const _
    · rw [hd1]; simp

private theorem circularAzimuthalODE_zero_flux_cexp (lam : ℝ) {r : ℂ}
    (hr : r ^ 2 + (lam : ℂ) = 0) (A : ℂ) :
    circularAzimuthalODE 0 lam (fun θ : ℝ ↦ A * Complex.exp (r * (θ : ℂ))) := by
  let f : ℝ → ℂ := fun θ ↦ A * Complex.exp (r * (θ : ℂ))
  have h1 : ∀ θ : ℝ, HasDerivAt f (r * f θ) θ := fun θ ↦ by
    convert (hasDerivAt_cexp_const_mul_ofReal r θ).const_mul A using 1
    simp only [f]; ring
  have hd1 : deriv f = fun θ ↦ r * f θ := funext fun θ ↦ (h1 θ).deriv
  have h2 : ∀ θ : ℝ, HasDerivAt (deriv f) (r ^ 2 * f θ) θ := fun θ ↦ by
    rw [hd1]; convert (h1 θ).const_mul r using 1; ring
  refine ⟨fun θ ↦ ⟨(h1 θ).differentiableAt, (h2 θ).differentiableAt⟩, fun θ ↦ ?_⟩
  change deriv (deriv f) θ + 2 * Complex.I * ((0 : ℝ) : ℂ) * deriv f θ + (lam : ℂ) * f θ = 0
  rw [(h2 θ).deriv]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
  linear_combination f θ * hr

private theorem conjugate_sol_iff (φ : ℝ) (u g : ℝ → ℂ) :
    (∀ θ : ℝ, Complex.exp (Complex.I * (φ : ℂ) * (θ : ℂ)) * u θ = g θ) ↔
      (∀ θ : ℝ, u θ = Complex.exp (-(Complex.I * (φ : ℂ) * (θ : ℂ))) * g θ) := by
  constructor <;> intro h θ
  · calc
      u θ = Complex.exp (-(Complex.I * (φ : ℂ) * (θ : ℂ))) *
          (Complex.exp (Complex.I * (φ : ℂ) * (θ : ℂ)) * u θ) := by
        rw [← mul_assoc, exp_neg_I_mul_cancel, one_mul]
      _ = Complex.exp (-(Complex.I * (φ : ℂ) * (θ : ℂ))) * g θ := by rw [h θ]
  · rw [h θ, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem circularAzimuthalODE_zero_flux_of_sq_eq {lam : ℝ} {μ : ℂ} (hμ0 : μ ≠ 0)
    (hμ : μ ^ 2 = (lam : ℂ)) (v : ℝ → ℂ) :
    circularAzimuthalODE 0 lam v ↔
      ∃ A B : ℂ,
        ∀ θ : ℝ, v θ = A * Complex.exp (Complex.I * μ * (θ : ℂ)) +
          B * Complex.exp (-(Complex.I * μ * (θ : ℂ))) := by
  have h2imu : 2 * Complex.I * μ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hμ0
  constructor
  · intro hode
    let w : ℝ → ℂ := fun θ ↦ deriv v θ + Complex.I * μ * v θ
    have hw_diff : Differentiable ℝ w :=
      fun θ ↦ (hode.1 θ).2.add ((hode.1 θ).1.const_mul (Complex.I * μ))
    have hw_ode : ∀ θ : ℝ, deriv w θ - (Complex.I * μ) * w θ = 0 := fun θ ↦ by
      have hw_has : HasDerivAt w (deriv (deriv v) θ + Complex.I * μ * deriv v θ) θ :=
        (hode.1 θ).2.hasDerivAt.add ((hode.1 θ).1.hasDerivAt.const_mul (Complex.I * μ))
      rw [hw_has.deriv]
      have hodeθ : deriv (deriv v) θ + (lam : ℂ) * v θ = 0 := by simpa using hode.2 θ
      calc
        deriv (deriv v) θ + Complex.I * μ * deriv v θ -
            Complex.I * μ * (deriv v θ + Complex.I * μ * v θ)
          = deriv (deriv v) θ - (Complex.I * Complex.I) * μ ^ 2 * v θ := by ring
        _ = deriv (deriv v) θ + (lam : ℂ) * v θ := by rw [Complex.I_mul_I, hμ]; ring
        _ = 0 := hodeθ
    obtain ⟨C₁, hC₁⟩ := (deriv_sub_mul_eq_zero_iff (Complex.I * μ) w).mp ⟨hw_diff, hw_ode⟩
    let A : ℂ := C₁ / (2 * Complex.I * μ)
    let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * μ * (θ : ℂ)) * v θ -
      A * Complex.exp ((2 * Complex.I * μ) * (θ : ℂ))
    have hg : ∀ θ : ℝ, HasDerivAt g 0 θ := fun θ ↦ by
      have hleft : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * μ * (t : ℂ)) * v t)
          (Complex.exp (Complex.I * μ * (θ : ℂ)) * w θ) θ := by
        convert (hasDerivAt_cexp_const_mul_ofReal (Complex.I * μ) θ).mul
          (hode.1 θ).1.hasDerivAt using 1
        simp only [w]; ring
      have hright : HasDerivAt (fun t : ℝ ↦ A * Complex.exp ((2 * Complex.I * μ) * (t : ℂ)))
          (C₁ * Complex.exp ((2 * Complex.I * μ) * (θ : ℂ))) θ := by
        convert (hasDerivAt_cexp_const_mul_ofReal (2 * Complex.I * μ) θ).const_mul A using 1
        simp only [A]; rw [← mul_assoc, div_mul_cancel₀ _ h2imu]
      convert hleft.sub hright using 1
      have hexp : Complex.exp (Complex.I * μ * (θ : ℂ)) * Complex.exp (Complex.I * μ * (θ : ℂ)) =
          Complex.exp ((2 * Complex.I * μ) * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      rw [hC₁ θ, mul_left_comm (Complex.exp _), hexp, sub_self]
    refine ⟨A, g 0, fun θ ↦ ?_⟩
    have hθ := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt)
      (fun t ↦ (hg t).deriv) θ 0
    have hsum1 : -(Complex.I * μ * (θ : ℂ)) + (2 * Complex.I * μ) * (θ : ℂ) =
        Complex.I * μ * (θ : ℂ) := by ring
    calc
      v θ = Complex.exp (-(Complex.I * μ * (θ : ℂ))) *
          (Complex.exp (Complex.I * μ * (θ : ℂ)) * v θ) := by
        rw [← mul_assoc, exp_neg_I_mul_cancel, one_mul]
      _ = Complex.exp (-(Complex.I * μ * (θ : ℂ))) *
          (A * Complex.exp ((2 * Complex.I * μ) * (θ : ℂ)) + g 0) := by
        congr 1; linear_combination hθ
      _ = A * (Complex.exp (-(Complex.I * μ * (θ : ℂ))) *
            Complex.exp ((2 * Complex.I * μ) * (θ : ℂ))) +
          g 0 * Complex.exp (-(Complex.I * μ * (θ : ℂ))) := by ring
      _ = A * Complex.exp (Complex.I * μ * (θ : ℂ)) +
          g 0 * Complex.exp (-(Complex.I * μ * (θ : ℂ))) := by rw [← Complex.exp_add, hsum1]
  · rintro ⟨A, B, hv⟩
    rw [funext hv]
    have h1 : (Complex.I * μ) ^ 2 + (lam : ℂ) = 0 := by
      calc (Complex.I * μ) ^ 2 + (lam : ℂ) = (Complex.I * Complex.I) * μ ^ 2 + (lam : ℂ) := by ring
        _ = -μ ^ 2 + (lam : ℂ) := by rw [Complex.I_mul_I]; ring
        _ = 0 := by rw [hμ, neg_add_cancel]
    have h2 : (-(Complex.I * μ)) ^ 2 + (lam : ℂ) = 0 := by rw [neg_sq]; exact h1
    have hsum := (circularAzimuthalODE_zero_flux_cexp lam h1 A).add
      (circularAzimuthalODE_zero_flux_cexp lam h2 B)
    convert hsum using 1
    ext θ; simp only [Pi.add_apply]; ring_nf

/-- General solution on `ℝ` when `0 < φ² + \mathcal{E}`: linear combination of two plane waves. -/
theorem circularAzimuthalODE_general_solution_pos {φ calE : ℝ} (hpos : 0 < φ ^ 2 + calE)
    (u : ℝ → ℂ) :
    circularAzimuthalODE φ calE u ↔
      ∃ A B : ℂ,
        ∀ θ : ℝ,
          u θ =
            A * Complex.exp (Complex.I * ((-φ + Real.sqrt (φ ^ 2 + calE) : ℝ) : ℂ) * (θ : ℂ)) +
              B * Complex.exp
                (Complex.I * ((-φ - Real.sqrt (φ ^ 2 + calE) : ℝ) : ℂ) * (θ : ℂ)) := by
  let μ : ℝ := Real.sqrt (φ ^ 2 + calE)
  have hμC_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hμC_sq : (μ : ℂ) ^ 2 = ((φ ^ 2 + calE : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
  rw [circularAzimuthalODE_conjugate_iff,
    circularAzimuthalODE_zero_flux_of_sq_eq hμC_ne hμC_sq]
  refine exists₂_congr fun A B ↦ (conjugate_sol_iff φ u _).trans ?_
  have hterm : ∀ θ : ℝ,
      Complex.exp (-(Complex.I * (φ : ℂ) * (θ : ℂ))) *
          (A * Complex.exp (Complex.I * (μ : ℂ) * (θ : ℂ)) +
            B * Complex.exp (-(Complex.I * (μ : ℂ) * (θ : ℂ)))) =
        A * Complex.exp (Complex.I * ((-φ + Real.sqrt (φ ^ 2 + calE) : ℝ) : ℂ) * (θ : ℂ)) +
          B * Complex.exp
            (Complex.I * ((-φ - Real.sqrt (φ ^ 2 + calE) : ℝ) : ℂ) * (θ : ℂ)) := by
    intro θ
    rw [mul_add, mul_left_comm (Complex.exp _) A, mul_left_comm (Complex.exp _) B,
      ← Complex.exp_add, ← Complex.exp_add]
    have h1 : -(Complex.I * (φ : ℂ) * (θ : ℂ)) + Complex.I * (μ : ℂ) * (θ : ℂ) =
        Complex.I * ((-φ + Real.sqrt (φ ^ 2 + calE) : ℝ) : ℂ) * (θ : ℂ) := by
      push_cast; simp only [μ]; ring
    have h2 : -(Complex.I * (φ : ℂ) * (θ : ℂ)) + -(Complex.I * (μ : ℂ) * (θ : ℂ)) =
        Complex.I * ((-φ - Real.sqrt (φ ^ 2 + calE) : ℝ) : ℂ) * (θ : ℂ) := by
      push_cast; simp only [μ]; ring
    rw [h1, h2]
  exact forall_congr' fun θ ↦ by rw [hterm θ]

/-- General solution on `ℝ` when `φ² + \mathcal{E} = 0`: secular `(A + B θ) exp(-i φ θ)`. -/
theorem circularAzimuthalODE_general_solution_zero {φ calE : ℝ} (hz : φ ^ 2 + calE = 0)
    (u : ℝ → ℂ) :
    circularAzimuthalODE φ calE u ↔
      ∃ A B : ℂ,
        ∀ θ : ℝ, u θ = (A + B * (θ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ) * (θ : ℂ))) := by
  rw [circularAzimuthalODE_conjugate_iff, hz, circularAzimuthalODE_zero_flux_eq_zero_iff]
  refine exists₂_congr fun A B ↦ (conjugate_sol_iff φ u _).trans ?_
  constructor <;> intro h θ <;> rw [h θ, mul_comm]

/-- General solution on `ℝ` when `φ² + \mathcal{E} < 0`: hyperbolic modes
`exp(-i φ θ) (A exp(κ θ) + B exp(-κ θ))`. -/
theorem circularAzimuthalODE_general_solution_neg {φ calE : ℝ} (hneg : φ ^ 2 + calE < 0)
    (u : ℝ → ℂ) :
    circularAzimuthalODE φ calE u ↔
      ∃ A B : ℂ,
        ∀ θ : ℝ,
          u θ = Complex.exp (-(Complex.I * (φ : ℂ) * (θ : ℂ))) *
            (A * Complex.exp ((Real.sqrt (-(φ ^ 2 + calE)) : ℂ) * (θ : ℂ)) +
              B * Complex.exp (-((Real.sqrt (-(φ ^ 2 + calE)) : ℂ) * (θ : ℂ)))) := by
  let κ : ℝ := Real.sqrt (-(φ ^ 2 + calE))
  let μ : ℂ := -Complex.I * (κ : ℂ)
  have hμ_ne : μ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hneg)).ne')
  have hμ_sq : μ ^ 2 = ((φ ^ 2 + calE : ℝ) : ℂ) := by
    have hκ2 : (κ : ℂ) ^ 2 = -((φ ^ 2 + calE : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (neg_pos.mpr hneg).le
    calc μ ^ 2 = (Complex.I * Complex.I) * (κ : ℂ) ^ 2 := by simp only [μ]; ring
      _ = -(κ : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
      _ = ((φ ^ 2 + calE : ℝ) : ℂ) := by rw [hκ2, neg_neg]
  have himu : Complex.I * μ = (κ : ℂ) := by
    calc Complex.I * (-Complex.I * (κ : ℂ)) = -(Complex.I * Complex.I) * (κ : ℂ) := by ring
      _ = (κ : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [circularAzimuthalODE_conjugate_iff,
    circularAzimuthalODE_zero_flux_of_sq_eq hμ_ne hμ_sq]
  refine exists₂_congr fun A B ↦ (conjugate_sol_iff φ u _).trans ?_
  simp only [himu]
  rfl

/-! ### 4. Fourier Characterization of `2π`-Periodic Solutions and Spectrum -/

private theorem fourierCoeffOn_two_pi_deriv {f : ℝ → ℂ}
    (hf_diff : ∀ θ : ℝ, DifferentiableAt ℝ f θ)
    (hf_int : IntervalIntegrable (deriv f) volume 0 (2 * Real.pi))
    (hper : Function.Periodic f (2 * Real.pi)) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos (deriv f) m =
      Complex.I * (m : ℂ) * fourierCoeffOn Real.two_pi_pos f m := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hper0 : f (2 * Real.pi) - f 0 = 0 := by
    have h := hper 0; rw [zero_add] at h; exact sub_eq_zero.mpr h
  rcases eq_or_ne m 0 with rfl | hm
  · rw [fourierCoeffOn_eq_integral]
    have hftc : ∫ x in (0 : ℝ)..2 * Real.pi,
        fourier (-(0 : ℤ)) (x : AddCircle (2 * Real.pi - 0)) • deriv f x = 0 := by
      simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hf_diff x).hasDerivAt) hf_int,
        hper0]
    rw [hftc, smul_zero, Int.cast_zero, mul_zero, zero_mul]
  · have hibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hm
      (fun x _ ↦ (hf_diff x).hasDerivAt) hf_int
    rw [hper0, mul_zero, zero_sub] at hibp
    push_cast at hibp
    rw [sub_zero] at hibp
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hden : -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hmC
    have hmul := congrArg (fun z : ℂ ↦ Complex.I * (m : ℂ) * z) hibp
    refine Eq.trans ?_ hmul.symm
    field_simp [hden, h2pi, hmC, Complex.I_ne_zero]

/-- The Fourier coefficients of any `2π`-periodic solution of the azimuthal ODE are annihilated
by the characteristic polynomial `m² + 2 φ m - \mathcal{E}`. -/
theorem fourierCoeffOn_eq_zero_of_circularAzimuthalODE {φ calE : ℝ} {u : ℝ → ℂ}
    (hode : circularAzimuthalODE φ calE u) (hper : Function.Periodic u (2 * Real.pi)) (m : ℤ) :
    (((m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - calE : ℝ) : ℂ) *
        fourierCoeffOn Real.two_pi_pos u m = 0 := by
  have hu_int : IntervalIntegrable u volume 0 (2 * Real.pi) :=
    hode.continuous.intervalIntegrable _ _
  have hu'_int : IntervalIntegrable (deriv u) volume 0 (2 * Real.pi) :=
    hode.continuous_deriv.intervalIntegrable _ _
  have hu''_int : IntervalIntegrable (deriv (deriv u)) volume 0 (2 * Real.pi) :=
    hode.continuous_secondDeriv.intervalIntegrable _ _
  have hc1 := fourierCoeffOn_two_pi_deriv (fun θ ↦ (hode.1 θ).1) hu'_int hper m
  have hc2 := fourierCoeffOn_two_pi_deriv (fun θ ↦ (hode.1 θ).2) hu''_int hper.deriv m
  have hc2' : fourierCoeffOn Real.two_pi_pos (deriv (deriv u)) m =
      -(m : ℂ) ^ 2 * fourierCoeffOn Real.two_pi_pos u m := by
    rw [hc2, hc1]
    calc Complex.I * (m : ℂ) * (Complex.I * (m : ℂ) * fourierCoeffOn Real.two_pi_pos u m)
        = (Complex.I * Complex.I) * (m : ℂ) ^ 2 * fourierCoeffOn Real.two_pi_pos u m := by ring
      _ = -(m : ℂ) ^ 2 * fourierCoeffOn Real.two_pi_pos u m := by rw [Complex.I_mul_I]; ring
  let χ : ℝ → ℂ := fun θ ↦ fourier (-m) (θ : AddCircle (2 * Real.pi - 0))
  have hχ : Continuous χ := (map_continuous (fourier (-m))).comp (AddCircle.continuous_mk' _)
  have h0 : IntervalIntegrable (fun θ ↦ χ θ * u θ) volume 0 (2 * Real.pi) :=
    (hχ.mul hode.continuous).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun θ ↦ χ θ * deriv u θ) volume 0 (2 * Real.pi) :=
    (hχ.mul hode.continuous_deriv).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ ↦ χ θ * deriv (deriv u) θ) volume 0 (2 * Real.pi) :=
    (hχ.mul hode.continuous_secondDeriv).intervalIntegrable _ _
  have hint_zero : ∫ θ in (0 : ℝ)..2 * Real.pi,
      χ θ * (deriv (deriv u) θ + 2 * Complex.I * (φ : ℂ) * deriv u θ + (calE : ℂ) * u θ) = 0 := by
    simp_rw [hode.2, mul_zero, intervalIntegral.integral_zero]
  have hsplit : (fun θ ↦ χ θ * (deriv (deriv u) θ + 2 * Complex.I * (φ : ℂ) * deriv u θ +
      (calE : ℂ) * u θ)) =
    (fun θ ↦ χ θ * deriv (deriv u) θ +
      (2 * Complex.I * (φ : ℂ)) * (χ θ * deriv u θ) + (calE : ℂ) * (χ θ * u θ)) := by
    ext θ; ring
  rw [hsplit, intervalIntegral.integral_add (h2.add (h1.const_mul _)) (h0.const_mul _),
    intervalIntegral.integral_add h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_zero
  have hcomb : fourierCoeffOn Real.two_pi_pos (deriv (deriv u)) m +
      2 * Complex.I * (φ : ℂ) * fourierCoeffOn Real.two_pi_pos (deriv u) m +
      (calE : ℂ) * fourierCoeffOn Real.two_pi_pos u m = 0 := by
    simp only [fourierCoeffOn_eq_integral, sub_zero, real_smul, Complex.ofReal_div,
      Complex.ofReal_one, smul_eq_mul]
    have hscaled := congrArg ((1 / ((2 * Real.pi : ℝ) : ℂ)) * ·) hint_zero
    simpa [χ, mul_add, mul_left_comm, mul_assoc] using hscaled
  rw [hc2', hc1] at hcomb
  have hfinal : -(((m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - calE : ℝ) : ℂ) *
      fourierCoeffOn Real.two_pi_pos u m = 0 := by
    convert hcomb using 1
    push_cast
    calc -((m : ℂ) ^ 2 + 2 * (φ : ℂ) * (m : ℂ) - (calE : ℂ)) *
          fourierCoeffOn Real.two_pi_pos u m
        = -(m : ℂ) ^ 2 * fourierCoeffOn Real.two_pi_pos u m +
            2 * (Complex.I * Complex.I) * (φ : ℂ) * (m : ℂ) *
              fourierCoeffOn Real.two_pi_pos u m +
            (calE : ℂ) * fourierCoeffOn Real.two_pi_pos u m := by rw [Complex.I_mul_I]; ring
      _ = -(m : ℂ) ^ 2 * fourierCoeffOn Real.two_pi_pos u m +
            2 * Complex.I * (φ : ℂ) * (Complex.I * (m : ℂ) * fourierCoeffOn Real.two_pi_pos u m) +
            (calE : ℂ) * fourierCoeffOn Real.two_pi_pos u m := by ring
  rw [neg_mul, neg_eq_zero] at hfinal
  exact hfinal

private noncomputable def liftPeriodic (T : ℝ) [Fact (0 < T)] (u : ℝ → ℂ) (hu : Continuous u)
    (hper : Function.Periodic u T) : C(AddCircle T, ℂ) :=
  ⟨AddCircle.liftIco T 0 u,
    AddCircle.liftIco_zero_continuous (by simpa using (hper 0).symm) hu.continuousOn⟩

private theorem liftPeriodic_coe (T : ℝ) [Fact (0 < T)] (u : ℝ → ℂ) (hu : Continuous u)
    (hper : Function.Periodic u T) (θ : ℝ) :
    liftPeriodic T u hu hper (θ : AddCircle T) = u θ := by
  let x := AddCircle.equivIco T 0 (θ : AddCircle T)
  have hx_coe : (x.1 : AddCircle T) = (θ : AddCircle T) := AddCircle.coe_equivIco
  have hsub : ((θ - x.1 : ℝ) : AddCircle T) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero, hx_coe]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff T).mp hsub
  have hθ : θ = x.1 + k • T := by linarith
  calc
    liftPeriodic T u hu hper (θ : AddCircle T)
      = AddCircle.liftIco T 0 u (x.1 : AddCircle T) := by rw [hx_coe]; rfl
    _ = u x.1 := AddCircle.liftIco_zero_coe_apply (by simpa using x.2)
    _ = u (x.1 + k • T) := (hper.zsmul k x.1).symm
    _ = u θ := by rw [← hθ]

private theorem fourierCoeff_liftPeriodic (T : ℝ) [Fact (0 < T)] (u : ℝ → ℂ)
    (hu : Continuous u) (hper : Function.Periodic u T) (m : ℤ) :
    fourierCoeff (liftPeriodic T u hu hper) m =
      fourierCoeffOn (lt_add_of_pos_right 0 (Fact.out : 0 < T)) u m := by
  simpa [liftPeriodic] using fourierCoeff_liftIco_eq (T := T) (a := 0) u m

theorem eq_zero_of_forall_fourierCoeffOn_two_pi_eq_zero {u : ℝ → ℂ} (hu : Continuous u)
    (hper : Function.Periodic u (2 * Real.pi))
    (hcoeff : ∀ m : ℤ, fourierCoeffOn Real.two_pi_pos u m = 0) : u = 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F := liftPeriodic (2 * Real.pi) u hu hper
  have hF : F = 0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F fun m ↦ by
    have hce : fourierCoeff F m = fourierCoeffOn Real.two_pi_pos u m := by
      simpa [F, zero_add] using fourierCoeff_liftPeriodic (2 * Real.pi) u hu hper m
    rw [hce, hcoeff m]
  ext θ
  have hval := DFunLike.congr_fun hF (θ : AddCircle (2 * Real.pi))
  rwa [liftPeriodic_coe (2 * Real.pi) u hu hper θ] at hval

/-- Any nonzero `2π`-periodic solution of the circular-path azimuthal ODE forces the energy `E`
to belong to the discrete spectrum `{circularRingEnergy M α R φ m | m : ℤ}`. -/
theorem circularAzimuthalODE_periodic_eigenenergy {M α R φ E : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hR : 0 < R) {u : ℝ → ℂ} (hode : circularAzimuthalODE φ (circularEnergyParam M α R φ E) u)
    (hper : Function.Periodic u (2 * Real.pi)) (hne : u ≠ 0) :
    ∃ m : ℤ, E = circularRingEnergy M α R φ m := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ m : ℤ, fourierCoeffOn Real.two_pi_pos u m = 0 := fun m ↦ by
    have hm := fourierCoeffOn_eq_zero_of_circularAzimuthalODE hode hper m
    have hpoly :
        (((m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - circularEnergyParam M α R φ E : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mt (circularEnergyParam_int_eq_zero_iff hM.ne' hα.ne' hR.ne' m).mp (hnone m)
    exact (mul_eq_zero.mp hm).resolve_left hpoly
  exact hne (eq_zero_of_forall_fourierCoeffOn_two_pi_eq_zero hode.continuous hper hzero)

/-- Finite set of integer roots `m` of the characteristic quadratic. -/
noncomputable def azimuthalModes (φ calE : ℝ) : Finset ℤ :=
  if 0 ≤ φ ^ 2 + calE then
    ({⌊-φ + Real.sqrt (φ ^ 2 + calE)⌋, ⌊-φ - Real.sqrt (φ ^ 2 + calE)⌋} : Finset ℤ).filter
      fun m : ℤ ↦ (m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - calE = 0
  else ∅

@[simp]
theorem mem_azimuthalModes_iff {φ calE : ℝ} {m : ℤ} :
    m ∈ azimuthalModes φ calE ↔ (m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - calE = 0 := by
  classical
  unfold azimuthalModes
  split_ifs with hnn
  · rw [Finset.mem_filter]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rcases (charPoly_eq_zero_iff (m : ℝ) φ calE).mp h with ⟨_, hroot | hroot⟩
    · exact Finset.mem_insert.mpr (Or.inl (by rw [← hroot, Int.floor_intCast]))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (by rw [← hroot, Int.floor_intCast])))
  · refine ⟨fun h ↦ (Finset.notMem_empty m h).elim, fun h ↦ ?_⟩
    exact (hnn ((charPoly_eq_zero_iff (m : ℝ) φ calE).mp h).1).elim

theorem card_azimuthalModes_le_two (φ calE : ℝ) : (azimuthalModes φ calE).card ≤ 2 := by
  classical
  unfold azimuthalModes
  split_ifs
  · exact (Finset.card_filter_le _ _).trans Finset.card_le_two
  · simp

/-- Every `2π`-periodic solution of the azimuthal ODE is a finite Fourier linear combination over
`azimuthalModes φ \mathcal{E}`. -/
theorem circularAzimuthalODE_periodic_eq_sum {φ calE : ℝ} {u : ℝ → ℂ}
    (hode : circularAzimuthalODE φ calE u) (hper : Function.Periodic u (2 * Real.pi)) (θ : ℝ) :
    u θ = ∑ m ∈ azimuthalModes φ calE,
      fourierCoeffOn Real.two_pi_pos u m * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let F := liftPeriodic (2 * Real.pi) u hode.continuous hper
  have hcoeff_eq : ∀ m : ℤ, fourierCoeff F m = fourierCoeffOn Real.two_pi_pos u m := fun m ↦ by
    simpa [F, zero_add] using fourierCoeff_liftPeriodic (2 * Real.pi) u hode.continuous hper m
  have hsupp : ∀ m : ℤ, m ∉ azimuthalModes φ calE → fourierCoeff F m = 0 := by
    intro m hm
    rw [hcoeff_eq m]
    have hpoly : (((m : ℝ) ^ 2 + 2 * φ * (m : ℝ) - calE : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mt mem_azimuthalModes_iff.mpr hm
    exact (mul_eq_zero.mp (fourierCoeffOn_eq_zero_of_circularAzimuthalODE hode hper m)).resolve_left
      hpoly
  have hsumm : Summable (fourierCoeff F) :=
    summable_of_ne_finset_zero (s := azimuthalModes φ calE) hsupp
  have hsum := has_pointwise_sum_fourier_series_of_summable hsumm (θ : AddCircle (2 * Real.pi))
  have htsum : u θ = ∑' m : ℤ, fourierCoeff F m * fourier m (θ : AddCircle (2 * Real.pi)) := by
    simpa [F, liftPeriodic_coe (2 * Real.pi) u hode.continuous hper θ, smul_eq_mul] using
      hsum.tsum_eq.symm
  rw [htsum, tsum_eq_sum (s := azimuthalModes φ calE)]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcoeff_eq m, fourier_coe_apply]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    congr 2; push_cast; field_simp [h2pi]
  · intro m hm
    rw [hsupp m hm, zero_mul]

/-- The `ℂ`-submodule of `2π`-periodic solutions of `circularAzimuthalODE φ \mathcal{E}`. -/
def periodicSolutionSubmodule (φ calE : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {u : ℝ → ℂ | circularAzimuthalODE φ calE u ∧ Function.Periodic u (2 * Real.pi)}
  zero_mem' := ⟨circularAzimuthalODE_zero φ calE, fun _ ↦ rfl⟩
  add_mem' := fun hu hv ↦ ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  smul_mem' := fun c _ hu ↦ ⟨hu.1.smul c, hu.2.smul c⟩

@[simp]
theorem mem_periodicSolutionSubmodule_iff {φ calE : ℝ} {u : ℝ → ℂ} :
    u ∈ periodicSolutionSubmodule φ calE ↔
      circularAzimuthalODE φ calE u ∧ Function.Periodic u (2 * Real.pi) := by
  rfl

private theorem fourierCoeffOn_two_pi_exp (m k : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) k =
      if k = m then 1 else 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  have he_cont : Continuous e := by fun_prop
  have he_per : Function.Periodic e (2 * Real.pi) := by
    simpa [e] using (periodic_exp_two_pi_iff one_ne_zero (m : ℝ)).mpr ⟨m, rfl⟩
  have he_eq : liftPeriodic (2 * Real.pi) e he_cont he_per = fourier m := by
    ext x
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [liftPeriodic_coe (2 * Real.pi) e he_cont he_per θ, fourier_coe_apply]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [h2pi]; ring
  have hcoeff : fourierCoeff (liftPeriodic (2 * Real.pi) e he_cont he_per) k =
      fourierCoeffOn Real.two_pi_pos e k := by
    simpa [zero_add] using fourierCoeff_liftPeriodic (2 * Real.pi) e he_cont he_per k
  rw [← hcoeff, he_eq, fourierCoeff_fourier, Pi.single_apply]

private theorem fourierCoeffOn_two_pi_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ ∑ i ∈ s, f i θ) k =
      ∑ i ∈ s, fourierCoeffOn Real.two_pi_pos (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fourierCoeffOn_eq_integral]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
      have : ∀ i ∈ s, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      fun_prop
    have hχ : Continuous (fun θ : ℝ ↦ fourier (-k) (θ : AddCircle (2 * Real.pi - 0))) :=
      (map_continuous (fourier (-k))).comp (AddCircle.continuous_mk' _)
    simp only [Finset.sum_insert ha, fourierCoeffOn_eq_integral, real_smul,
      Complex.ofReal_div, Complex.ofReal_one, smul_eq_mul, mul_add]
    have hint_a : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-k) (x : AddCircle (2 * Real.pi - 0)) * f a x)
        volume 0 (2 * Real.pi) :=
      (hχ.mul hfa).intervalIntegrable 0 (2 * Real.pi)
    have hint_s : IntervalIntegrable
        (fun x : ℝ ↦ fourier (-k) (x : AddCircle (2 * Real.pi - 0)) * ∑ i ∈ s, f i x)
        volume 0 (2 * Real.pi) :=
      (hχ.mul hfs).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add hint_a hint_s, mul_add]
    congr 1
    simpa [fourierCoeffOn_eq_integral, real_smul, Complex.ofReal_div,
      Complex.ofReal_one, smul_eq_mul] using ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Exact complex dimension of the space of `2π`-periodic solutions equals the number of
integer characteristic roots. -/
theorem finrank_periodicSolutionSubmodule_eq (φ calE : ℝ) :
    Module.finrank ℂ (periodicSolutionSubmodule φ calE) = (azimuthalModes φ calE).card := by
  classical
  let e : ℤ → ℝ → ℂ := fun m θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  have he_mem : ∀ m : azimuthalModes φ calE, e m.1 ∈ periodicSolutionSubmodule φ calE := by
    intro m
    rw [mem_periodicSolutionSubmodule_iff]
    refine ⟨?_, ?_⟩
    · simpa [e] using
        (circularAzimuthalODE_exp_iff one_ne_zero (m.1 : ℝ) φ calE).mpr
          (mem_azimuthalModes_iff.mp m.2)
    · simpa [e] using (periodic_exp_two_pi_iff one_ne_zero (m.1 : ℝ)).mpr ⟨m.1, rfl⟩
  let v : azimuthalModes φ calE → periodicSolutionSubmodule φ calE := fun m ↦ ⟨e m.1, he_mem m⟩
  have hv_lin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hfun : (fun θ : ℝ ↦ ∑ m : azimuthalModes φ calE, c m * e m.1 θ) = 0 := by
      ext θ
      have h0 := congrArg (fun g : periodicSolutionSubmodule φ calE ↦ g.1 θ) hc
      simpa [v, e, smul_eq_mul] using h0
    have hk := congrArg (fun g : ℝ → ℂ ↦ fourierCoeffOn Real.two_pi_pos g k.1) hfun
    have hcoeff0 : fourierCoeffOn Real.two_pi_pos (0 : ℝ → ℂ) k.1 = 0 := by
      simp [fourierCoeffOn_eq_integral]
    rw [hcoeff0, fourierCoeffOn_two_pi_sum _ _ (fun _ _ ↦ by fun_prop)] at hk
    have hterm : ∑ m : azimuthalModes φ calE,
        fourierCoeffOn Real.two_pi_pos (fun θ ↦ c m * e m.1 θ) k.1 = c k := by
      have hsum_single : ∑ m : azimuthalModes φ calE,
          c m * (if k.1 = m.1 then (1 : ℂ) else 0) = c k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk
          have hne : k.1 ≠ m.1 := fun h ↦ hmk (Subtype.ext h.symm)
          simp [hne]
        · intro hkmem; exact (hkmem (Finset.mem_univ k)).elim
      refine Eq.trans ?_ hsum_single
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [fourierCoeffOn.const_mul, fourierCoeffOn_two_pi_exp m.1 k.1]
    exact hterm.symm.trans hk
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨u, hu⟩ _
    have hu' := mem_periodicSolutionSubmodule_iff.mp hu
    have hu_eq : (⟨u, hu⟩ : periodicSolutionSubmodule φ calE) =
        ∑ m : azimuthalModes φ calE, fourierCoeffOn Real.two_pi_pos u m.1 • v m := by
      ext θ
      have hpt := circularAzimuthalODE_periodic_eq_sum hu'.1 hu'.2 θ
      simpa [v, e, smul_eq_mul, hpt] using
        (Finset.sum_coe_sort (azimuthalModes φ calE)
          (fun m ↦ fourierCoeffOn Real.two_pi_pos u m * e m θ)).symm
    rw [hu_eq]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  let b : Module.Basis (azimuthalModes φ calE) ℂ (periodicSolutionSubmodule φ calE) :=
    Module.Basis.mk hv_lin hv_span
  simpa using Module.finrank_eq_card_basis b

theorem finrank_periodicSolutionSubmodule_le_two (φ calE : ℝ) :
    Module.finrank ℂ (periodicSolutionSubmodule φ calE) ≤ 2 := by
  rw [finrank_periodicSolutionSubmodule_eq]
  exact card_azimuthalModes_le_two φ calE

theorem circularAzimuthalODE_periodic_eq_zero_of_not_eigenenergy {M α R φ E : ℝ} (hM : 0 < M)
    (hα : 0 < α) (hR : 0 < R) (hnot : ∀ m : ℤ, E ≠ circularRingEnergy M α R φ m)
    {u : ℝ → ℂ} (hode : circularAzimuthalODE φ (circularEnergyParam M α R φ E) u)
    (hper : Function.Periodic u (2 * Real.pi)) : u = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := circularAzimuthalODE_periodic_eigenenergy hM hα hR hode hper hne
  exact hnot m hm

/-! ### 5. Curvature Dependence, `α = 1` Reduction, and Degeneracy Lifting -/

/-- Flat-space (`α = 1`) reduction to the standard Aharonov--Bohm ring spectrum. -/
theorem circularRingEnergy_alpha_one {M R : ℝ} (hM : M ≠ 0) (hR : R ≠ 0) (φ : ℝ) (m : ℤ) :
    circularRingEnergy M 1 R φ m = ((m : ℝ) + φ) ^ 2 / (2 * M * R ^ 2) := by
  rw [circularRingEnergy_def]
  field_simp [hM, hR]
  ring

/-- Decomposition into the rescaled angular kinetic term and the geometric curvature shift. -/
theorem circularRingEnergy_curvature_shift {M α R : ℝ} (hM : M ≠ 0) (hα : α ≠ 0) (hR : R ≠ 0)
    (φ : ℝ) (m : ℤ) :
    circularRingEnergy M α R φ m =
      ((m : ℝ) + φ) ^ 2 / (2 * M * α ^ 2 * R ^ 2) - (1 - α ^ 2) / (8 * M * α ^ 2 * R ^ 2) := by
  rw [circularRingEnergy_def]
  field_simp [hM, hα, hR]
  ring

theorem circularRingEnergy_cone_eq_sub_meanCurvature {M α R φ : ℝ} (hM : M ≠ 0) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hR : R ≠ 0) (m : ℤ) :
    circularRingEnergy M α R φ m =
      ((m : ℝ) + φ) ^ 2 / (2 * M * α ^ 2 * R ^ 2) -
        (Real.sqrt (1 - α ^ 2) / (2 * α * R)) ^ 2 / (2 * M) := by
  rw [circularRingEnergy_curvature_shift hM hα0.ne' hR]
  congr 1
  have hnn : 0 ≤ 1 - α ^ 2 := by nlinarith
  rw [div_pow, Real.sq_sqrt hnn, div_div]
  congr 1
  ring

theorem circularRingEnergy_anticone_eq_add_meanCurvature {M α R φ : ℝ} (hM : M ≠ 0) (hα1 : 1 ≤ α)
    (hR : R ≠ 0) (m : ℤ) :
    circularRingEnergy M α R φ m =
      ((m : ℝ) + φ) ^ 2 / (2 * M * α ^ 2 * R ^ 2) +
        (Real.sqrt (α ^ 2 - 1) / (2 * α * R)) ^ 2 / (2 * M) := by
  have hα0 : α ≠ 0 := by linarith
  rw [circularRingEnergy_curvature_shift hM hα0 hR, sub_eq_add_neg]
  congr 1
  have hnn : 0 ≤ α ^ 2 - 1 := by nlinarith
  rw [div_pow, Real.sq_sqrt hnn, div_div, ← neg_div]
  congr 1 <;> ring

theorem circularRingEnergy_cone_lt_flat {M α R φ : ℝ} (hM : 0 < M) (hα0 : 0 < α)
    (hα1 : α < 1) (hR : 0 < R) (m : ℤ) :
    circularRingEnergy M α R φ m < ((m : ℝ) + φ) ^ 2 / (2 * M * α ^ 2 * R ^ 2) := by
  rw [circularRingEnergy_curvature_shift hM.ne' hα0.ne' hR.ne']
  have hshift : 0 < (1 - α ^ 2) / (8 * M * α ^ 2 * R ^ 2) := div_pos (by nlinarith) (by positivity)
  linarith

theorem circularRingEnergy_anticone_gt_flat {M α R φ : ℝ} (hM : 0 < M) (hα1 : 1 < α)
    (hR : 0 < R) (m : ℤ) :
    ((m : ℝ) + φ) ^ 2 / (2 * M * α ^ 2 * R ^ 2) < circularRingEnergy M α R φ m := by
  have hα0 : 0 < α := by linarith
  rw [circularRingEnergy_curvature_shift hM.ne' hα0.ne' hR.ne']
  have hshift : (1 - α ^ 2) / (8 * M * α ^ 2 * R ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- Zero-flux (`φ = 0`) twofold degeneracy between `+m` and `-m`. -/
theorem circularRingEnergy_degeneracy_zero_flux (M α R : ℝ) (m : ℤ) :
    circularRingEnergy M α R 0 m = circularRingEnergy M α R 0 (-m) := by
  simp only [circularRingEnergy_def, add_zero, Int.cast_neg, neg_sq]

/-- Any nonzero flux `φ ≠ 0` lifts the `±m` degeneracy for all `m ≠ 0`. -/
theorem circularRingEnergy_ne_neg_of_ne_zero {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hR : 0 < R) {m : ℤ} (hm : m ≠ 0) (hφ : φ ≠ 0) :
    circularRingEnergy M α R φ m ≠ circularRingEnergy M α R φ (-m) := by
  intro heq
  have hden : 8 * M * α ^ 2 * R ^ 2 ≠ 0 := by positivity
  have hnum := congrArg (· * (8 * M * α ^ 2 * R ^ 2)) heq
  simp only [circularRingEnergy_def, div_mul_cancel₀ _ hden] at hnum
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hprod : 16 * (m : ℝ) * φ = 0 := by push_cast at hnum; linarith
  rcases mul_eq_zero.mp hprod with h16m | hzero
  · exact hmR ((mul_eq_zero.mp h16m).resolve_left (by norm_num))
  · exact hφ hzero

/-- Complete pairwise degeneracy characterization for circular-ring energy levels. -/
theorem circularRingEnergy_eq_iff {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    (m₁ m₂ : ℤ) :
    circularRingEnergy M α R φ m₁ = circularRingEnergy M α R φ m₂ ↔
      m₁ = m₂ ∨ (m₁ : ℝ) + (m₂ : ℝ) = -2 * φ := by
  have hden : 8 * M * α ^ 2 * R ^ 2 ≠ 0 := by positivity
  rw [circularRingEnergy_def, circularRingEnergy_def, div_eq_div_iff hden hden]
  have heq :
      (4 * ((m₁ : ℝ) + φ) ^ 2 - (1 - α ^ 2)) * (8 * M * α ^ 2 * R ^ 2) =
        (4 * ((m₂ : ℝ) + φ) ^ 2 - (1 - α ^ 2)) * (8 * M * α ^ 2 * R ^ 2) ↔
        ((m₁ : ℝ) + φ) ^ 2 = ((m₂ : ℝ) + φ) ^ 2 := by
    constructor
    · intro h; have h' := mul_right_cancel₀ hden h; linarith
    · intro h; rw [h]
  rw [heq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (hp | hn)
    · exact Or.inl (by exact_mod_cast (by linarith : (m₁ : ℝ) = m₂))
    · exact Or.inr (by linarith)
  · rintro (rfl | hn)
    · exact Or.inl rfl
    · exact Or.inr (by linarith)

/-- All integer circular-ring energy levels are distinct iff `2 φ` is not an integer. -/
theorem injective_circularRingEnergy_iff {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R) :
    Function.Injective (circularRingEnergy M α R φ) ↔ ¬ ∃ k : ℤ, (k : ℝ) = 2 * φ := by
  constructor
  · rintro hinj ⟨k, hk⟩
    let m₁ : ℤ := (k.natAbs : ℤ) + 1
    let m₂ : ℤ := -k - m₁
    have hne : m₁ ≠ m₂ := by omega
    have hsum : (m₁ : ℝ) + (m₂ : ℝ) = -2 * φ := by
      have : ((m₁ + m₂ : ℤ) : ℝ) = (-k : ℤ) := congrArg Int.cast (by ring : m₁ + m₂ = -k)
      push_cast at this; linarith
    exact hne (hinj ((circularRingEnergy_eq_iff hM hα hR m₁ m₂).mpr (Or.inr hsum)))
  · intro hnot m₁ m₂ heq
    rcases (circularRingEnergy_eq_iff hM hα hR m₁ m₂).mp heq with rfl | hsum
    · rfl
    · exact (hnot ⟨-(m₁ + m₂), by push_cast; linarith⟩).elim

theorem mem_azimuthalModes_ringEnergy_iff {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    (m m₀ : ℤ) :
    m ∈ azimuthalModes φ (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₀)) ↔
      m = m₀ ∨ (m : ℝ) + (m₀ : ℝ) = -2 * φ := by
  rw [mem_azimuthalModes_iff, circularEnergyParam_int_eq_zero_iff hM.ne' hα.ne' hR.ne' m,
    eq_comm, circularRingEnergy_eq_iff hM hα hR m m₀]

theorem azimuthalModes_ringEnergy_unique {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    (m₀ : ℤ) (huniq : ∀ m : ℤ, m ≠ m₀ → (m : ℝ) + m₀ ≠ -2 * φ) :
    azimuthalModes φ (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₀)) = {m₀} := by
  ext m
  rw [mem_azimuthalModes_ringEnergy_iff hM hα hR m m₀, Finset.mem_singleton]
  exact ⟨by rintro (rfl | h); exacts [rfl, by by_contra hne; exact huniq m hne h],
    fun h ↦ Or.inl h⟩

theorem azimuthalModes_ringEnergy_pair {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    {m₁ m₂ : ℤ} (hm : (m₁ : ℝ) + m₂ = -2 * φ) :
    azimuthalModes φ (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₁)) =
      {m₁, m₂} := by
  ext m
  rw [mem_azimuthalModes_ringEnergy_iff hM hα hR m m₁, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by exact_mod_cast (by linarith : (m : ℝ) = m₂))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by linarith)

theorem finrank_periodicSolutionSubmodule_ringEnergy_eq_one {M α R φ : ℝ} (hM : 0 < M)
    (hα : 0 < α) (hR : 0 < R) (m₀ : ℤ) (huniq : ∀ m : ℤ, m ≠ m₀ → (m : ℝ) + m₀ ≠ -2 * φ) :
    Module.finrank ℂ (periodicSolutionSubmodule φ
        (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₀))) = 1 := by
  rw [finrank_periodicSolutionSubmodule_eq, azimuthalModes_ringEnergy_unique hM hα hR m₀ huniq,
    Finset.card_singleton]

theorem finrank_periodicSolutionSubmodule_ringEnergy_eq_two {M α R φ : ℝ} (hM : 0 < M)
    (hα : 0 < α) (hR : 0 < R) {m₁ m₂ : ℤ} (hne : m₁ ≠ m₂) (hm : (m₁ : ℝ) + m₂ = -2 * φ) :
    Module.finrank ℂ (periodicSolutionSubmodule φ
        (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₁))) = 2 := by
  rw [finrank_periodicSolutionSubmodule_eq, azimuthalModes_ringEnergy_pair hM hα hR hm,
    Finset.card_pair hne]

theorem periodicSolution_one_dim_span {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    (m₀ : ℤ) (huniq : ∀ m : ℤ, m ≠ m₀ → (m : ℝ) + m₀ ≠ -2 * φ) {u : ℝ → ℂ}
    (hode : circularAzimuthalODE φ
      (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₀)) u)
    (hper : Function.Periodic u (2 * Real.pi)) :
    ∃ A : ℂ, ∀ θ : ℝ, u θ = A * Complex.exp (Complex.I * (m₀ : ℂ) * (θ : ℂ)) := by
  refine ⟨fourierCoeffOn Real.two_pi_pos u m₀, fun θ ↦ ?_⟩
  rw [circularAzimuthalODE_periodic_eq_sum hode hper θ,
    azimuthalModes_ringEnergy_unique hM hα hR m₀ huniq, Finset.sum_singleton]

theorem periodicSolution_two_dim_span {M α R φ : ℝ} (hM : 0 < M) (hα : 0 < α) (hR : 0 < R)
    {m₁ m₂ : ℤ} (hm : (m₁ : ℝ) + m₂ = -2 * φ) {u : ℝ → ℂ}
    (hode : circularAzimuthalODE φ
      (circularEnergyParam M α R φ (circularRingEnergy M α R φ m₁)) u)
    (hper : Function.Periodic u (2 * Real.pi)) :
    ∃ A B : ℂ,
      ∀ θ : ℝ,
        u θ =
          A * Complex.exp (Complex.I * (m₁ : ℂ) * (θ : ℂ)) +
            B * Complex.exp (Complex.I * (m₂ : ℂ) * (θ : ℂ)) := by
  by_cases h12 : m₁ = m₂
  · subst h12
    refine ⟨fourierCoeffOn Real.two_pi_pos u m₁, 0, fun θ ↦ ?_⟩
    rw [circularAzimuthalODE_periodic_eq_sum hode hper θ,
      azimuthalModes_ringEnergy_pair hM hα hR hm,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self m₁), Finset.sum_singleton,
      zero_mul, add_zero]
  · refine ⟨fourierCoeffOn Real.two_pi_pos u m₁, fourierCoeffOn Real.two_pi_pos u m₂, fun θ ↦ ?_⟩
    rw [circularAzimuthalODE_periodic_eq_sum hode hper θ,
      azimuthalModes_ringEnergy_pair hM hα hR hm, Finset.sum_pair h12]

end Papers.arxiv_1502_07151
