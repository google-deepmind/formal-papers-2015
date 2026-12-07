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

public import Papers.arxiv_1511_03448.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Generic Single-Direction Convex Integration Substep: Perturbations and Identities

This module defines the unified single-direction convex integration substep used across all stages
of the Boussinesq convex integration scheme:

1. `SubstepConfig` bundling the background velocity `v`, velocity amplitude `a`, temperature
   amplitude `β`, integer wave vector `k ≠ 0`, and orthogonal amplitude vector `A` of norm `1 / √2`.
2. Localized velocity and temperature perturbations `wMain`, `wCorr`, `wTotal`, `chiTotal`,
   together with the oscillatory stress `oscMat`, transport error `errMat`, and oscillatory flux
   `oscFlux`.
3. Space-time smoothness, curl representation, divergence-free and zero-mean properties, exact
   algebraic decompositions, and divergence/transport eliminations with no `lam` loss.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_1511_03448

open scoped PeriodicPDE Matrix Matrix.Norms.Elementwise ContDiff InnerProductSpace
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set Filter Topology

/-! ### Part 1: Substep Configuration and Perturbation Definitions -/

/-- Data for a single-direction convex integration substep on `T³ × [0, 1]`. -/
structure SubstepConfig where
  /-- Background periodic velocity field `v`. -/
  v : PeriodicPDE.Torus3 → ℝ → Vec3
  /-- Smoothness of `v` on `T³ × [0, 1]`. -/
  hv : IsSpaceTimeSmooth v
  /-- Target velocity amplitude `a`. -/
  a : PeriodicPDE.Torus3 → ℝ → ℝ
  /-- Smoothness of `a` on `T³ × [0, 1]`. -/
  ha : IsSpaceTimeSmooth a
  /-- Target temperature amplitude `β`. -/
  β : PeriodicPDE.Torus3 → ℝ → ℝ
  /-- Smoothness of `β` on `T³ × [0, 1]`. -/
  hβ : IsSpaceTimeSmooth β
  /-- Nonzero integer wave vector `k ∈ ℤ³ \ {0}`. -/
  k : Fin 3 → ℤ
  /-- Nonzeroness of `k`. -/
  hk : k ≠ 0
  /-- Orthogonal real amplitude vector `A ∈ ℝ³`. -/
  A : Vec3
  /-- Orthogonality `k · A = 0`. -/
  hA_orth : inner ℝ (intVecToReal k) A = 0
  /-- Normalization `‖A‖ = 1 / √2`. -/
  hA_norm : ‖A‖ = (Real.sqrt 2)⁻¹

/-- Fixed finite integer lattice box containing every lattice point `l` where
`latticeCutoff l (μ • cfg.v x t) ≠ 0` on `T³ × [0, 1]`. -/
def activeBox (cfg : SubstepConfig) (μ : ℕ) : Finset (Fin 3 → ℤ) :=
  latticeBox ⌈(μ : ℝ) * stSupNorm cfg.v + 1⌉₊

theorem activeBox_def (cfg : SubstepConfig) (μ : ℕ) :
    activeBox cfg μ = latticeBox ⌈(μ : ℝ) * stSupNorm cfg.v + 1⌉₊ := by rfl

theorem mem_activeBox_of_latticeCutoff_ne_zero (cfg : SubstepConfig) (μ : ℕ)
    {x : PeriodicPDE.Torus3} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {l : Fin 3 → ℤ}
    (hl : latticeCutoff l ((μ : ℝ) • cfg.v x t) ≠ 0) : l ∈ activeBox cfg μ :=
  Papers.arxiv_1511_03448.mem_latticeBox_of_latticeCutoff_ne_zero
    (Nat.cast_nonneg μ) (norm_le_stSupNorm cfg.hv.continuous_uncurry x ht) hl

theorem latticeCutoff_eq_zero_of_notMem_activeBox (cfg : SubstepConfig) (μ : ℕ)
    {x : PeriodicPDE.Torus3} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {l : Fin 3 → ℤ}
    (hl : l ∉ activeBox cfg μ) : latticeCutoff l ((μ : ℝ) • cfg.v x t) = 0 := by
  by_contra hne
  exact hl (mem_activeBox_of_latticeCutoff_ne_zero cfg μ ht hne)

theorem activeLatticeCube_subset_activeBox (cfg : SubstepConfig) (μ : ℕ)
    {x : PeriodicPDE.Torus3} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    activeLatticeCube ((μ : ℝ) • cfg.v x t) ⊆ activeBox cfg μ := by
  intro l hl
  rw [activeBox_def, mem_latticeBox_iff]
  rw [mem_activeLatticeCube_iff] at hl
  have hv_le : ‖(μ : ℝ) • cfg.v x t‖ ≤ (μ : ℝ) * stSupNorm cfg.v := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg μ)]
    exact mul_le_mul_of_nonneg_left (norm_le_stSupNorm cfg.hv.continuous_uncurry x ht)
      (Nat.cast_nonneg μ)
  have hceil : (μ : ℝ) * stSupNorm cfg.v + 1 ≤ (⌈(μ : ℝ) * stSupNorm cfg.v + 1⌉₊ : ℝ) :=
    Nat.le_ceil _
  intro i
  have hi_le : |((μ : ℝ) • cfg.v x t) i| ≤ (μ : ℝ) * stSupNorm cfg.v :=
    (show |((μ : ℝ) • cfg.v x t) i| ≤ ‖(μ : ℝ) • cfg.v x t‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((μ : ℝ) • cfg.v x t) i).trans hv_le
  have habs := abs_le.mp hi_le
  have hfl := Int.floor_le (((μ : ℝ) • cfg.v x t) i)
  have hlt := Int.lt_floor_add_one (((μ : ℝ) • cfg.v x t) i)
  have hl1 : (⌊((μ : ℝ) • cfg.v x t) i⌋ : ℝ) ≤ (l i : ℝ) := Int.cast_le.mpr (hl i).1
  have hl2 : (l i : ℝ) ≤ (⌊((μ : ℝ) • cfg.v x t) i⌋ : ℝ) + 1 := by
    have h2 : (l i : ℝ) ≤ ((⌊((μ : ℝ) • cfg.v x t) i⌋ + 1 : ℤ) : ℝ) := Int.cast_le.mpr (hl i).2
    simpa using h2
  exact ⟨(Int.cast_le (R := ℝ)).mp (by push_cast; linarith),
    (Int.cast_le (R := ℝ)).mp (by push_cast; linarith)⟩

/-- Localized velocity amplitude `b_l(x, t) = α_l(μ v(x, t)) a(x, t)`. -/
def bAmp (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  latticeCutoff l ((μ : ℝ) • cfg.v x t) * cfg.a x t

theorem bAmp_def (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ) :
    bAmp cfg μ l = fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t) * cfg.a x t := by rfl

@[simp] theorem bAmp_apply (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    bAmp cfg μ l x t = latticeCutoff l ((μ : ℝ) • cfg.v x t) * cfg.a x t := by rfl

/-- Localized temperature amplitude `β_l(x, t) = α_l(μ v(x, t)) β(x, t)`. -/
def betaAmp (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  latticeCutoff l ((μ : ℝ) • cfg.v x t) * cfg.β x t

theorem betaAmp_def (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ) :
    betaAmp cfg μ l = fun x t ↦ latticeCutoff l ((μ : ℝ) • cfg.v x t) * cfg.β x t := by rfl

@[simp] theorem betaAmp_apply (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    betaAmp cfg μ l x t = latticeCutoff l ((μ : ℝ) • cfg.v x t) * cfg.β x t := by rfl

/-- Integer frequency vector `λ * freqMult(l) * k`. -/
def modeFreq (k : Fin 3 → ℤ) (lam : ℕ) (l : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i ↦ ((lam * freqMult l : ℕ) : ℤ) * k i

theorem modeFreq_def (k : Fin 3 → ℤ) (lam : ℕ) (l : Fin 3 → ℤ) :
    modeFreq k lam l = fun i ↦ ((lam * freqMult l : ℕ) : ℤ) * k i := by rfl

@[simp] theorem modeFreq_apply (k : Fin 3 → ℤ) (lam : ℕ) (l : Fin 3 → ℤ) (i : Fin 3) :
    modeFreq k lam l i = ((lam * freqMult l : ℕ) : ℤ) * k i := by rfl

/-- Real phase velocity `λ * freqMult(l) * (k · l) / μ`. -/
def phaseSpeed (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) : ℝ :=
  ((lam * freqMult l : ℕ) : ℝ) * (inner ℝ (intVecToReal k) (intVecToReal l) / (μ : ℝ))

theorem phaseSpeed_def (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    phaseSpeed k μ lam l =
      ((lam * freqMult l : ℕ) : ℝ) * (inner ℝ (intVecToReal k) (intVecToReal l) / (μ : ℝ)) := by
  rfl

/-- Time-dependent oscillatory phase `exp(-i λ freqMult(l) (k · l / μ) t)`. -/
def timePhase (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((phaseSpeed k μ lam l * t : ℝ) : ℂ))

theorem timePhase_def (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    timePhase k μ lam l =
      fun t ↦ Complex.exp (-Complex.I * ((phaseSpeed k μ lam l * t : ℝ) : ℂ)) := by rfl

@[simp] theorem timePhase_apply (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) (t : ℝ) :
    timePhase k μ lam l t = Complex.exp (-Complex.I * ((phaseSpeed k μ lam l * t : ℝ) : ℂ)) := by
  rfl

theorem norm_timePhase (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) (t : ℝ) :
    ‖timePhase k μ lam l t‖ = 1 := by
  rw [timePhase_apply, show -Complex.I * ((phaseSpeed k μ lam l * t : ℝ) : ℂ) =
      ((-(phaseSpeed k μ lam l * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Space-time oscillatory plane wave `exp(i λ freqMult(l) k · (x - (l / μ) t))`. -/
def modeWave (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ℂ :=
  timePhase k μ lam l t * PeriodicPDE.oscExp (modeFreq k lam l) x

theorem modeWave_def (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    modeWave k μ lam l =
      fun x t ↦ timePhase k μ lam l t * PeriodicPDE.oscExp (modeFreq k lam l) x := by rfl

@[simp] theorem modeWave_apply (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    modeWave k μ lam l x t =
      timePhase k μ lam l t * PeriodicPDE.oscExp (modeFreq k lam l) x := by rfl

theorem norm_modeWave (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ‖modeWave k μ lam l x t‖ = 1 := by
  rw [modeWave_apply, norm_mul, norm_timePhase, PeriodicPDE.norm_oscExp, one_mul]

theorem modeWave_mul_conj (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    modeWave k μ lam l x t * conj (modeWave k μ lam l x t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_modeWave]; norm_num

/-- Cross product of a real vector `u ∈ ℝ³` with a complex vector `B ∈ ℂ³`. -/
def cCross (u : Vec3) (B : CVec3) : CVec3 :=
  (fun j : Fin 3 ↦ (u j : ℂ)) ⨯₃ B

theorem cCross_def (u : Vec3) (B : CVec3) :
    cCross u B = (fun j : Fin 3 ↦ (u j : ℂ)) ⨯₃ B := by rfl

@[simp] theorem cCross_apply_zero (u : Vec3) (B : CVec3) :
    cCross u B 0 = (u 1 : ℂ) * B 2 - (u 2 : ℂ) * B 1 := by rfl
@[simp] theorem cCross_apply_one (u : Vec3) (B : CVec3) :
    cCross u B 1 = (u 2 : ℂ) * B 0 - (u 0 : ℂ) * B 2 := by rfl
@[simp] theorem cCross_apply_two (u : Vec3) (B : CVec3) :
    cCross u B 2 = (u 0 : ℂ) * B 1 - (u 1 : ℂ) * B 0 := by rfl

/-- Complex curl-potential amplitude `2 Re(b_l B_k e^{iΦ_l})` as a real vector field. -/
def wMainMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun j ↦
    (2 : ℝ) * ((bAmp cfg μ l x t : ℂ) * (beltramiVec cfg.k cfg.A j *
      modeWave cfg.k μ lam l x t)).re

theorem wMainMode_def (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    wMainMode cfg μ lam l = fun x t ↦ WithLp.toLp 2 fun j ↦
      (2 : ℝ) * ((bAmp cfg μ l x t : ℂ) * (beltramiVec cfg.k cfg.A j *
        modeWave cfg.k μ lam l x t)).re := by rfl

@[simp] theorem wMainMode_apply (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) (j : Fin 3) :
    wMainMode cfg μ lam l x t j =
      (2 : ℝ) * ((bAmp cfg μ l x t : ℂ) * (beltramiVec cfg.k cfg.A j *
        modeWave cfg.k μ lam l x t)).re := by rfl

/-- Inverse frequency scale `(λ |k| freqMult(l))⁻¹`. -/
def invModeFreqNorm (k : Fin 3 → ℤ) (lam : ℕ) (l : Fin 3 → ℤ) : ℝ :=
  ((lam : ℝ) * ‖intVecToReal k‖ * (freqMult l : ℝ))⁻¹

theorem invModeFreqNorm_def (k : Fin 3 → ℤ) (lam : ℕ) (l : Fin 3 → ℤ) :
    invModeFreqNorm k lam l = ((lam : ℝ) * ‖intVecToReal k‖ * (freqMult l : ℝ))⁻¹ := by rfl

/-- Divergence-free corrector mode `w_{corr, l}` for lattice index `l`. -/
def wCorrMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun j ↦
    invModeFreqNorm cfg.k lam l * (2 : ℝ) *
      (cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
        (beltramiVec cfg.k cfg.A) j * modeWave cfg.k μ lam l x t).re

theorem wCorrMode_def (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    wCorrMode cfg μ lam l = fun x t ↦ WithLp.toLp 2 fun j ↦
      invModeFreqNorm cfg.k lam l * (2 : ℝ) *
        (cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
          (beltramiVec cfg.k cfg.A) j * modeWave cfg.k μ lam l x t).re := by rfl

@[simp] theorem wCorrMode_apply (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) (j : Fin 3) :
    wCorrMode cfg μ lam l x t j =
      invModeFreqNorm cfg.k lam l * (2 : ℝ) *
        (cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x)
          (beltramiVec cfg.k cfg.A) j * modeWave cfg.k μ lam l x t).re := by rfl

/-- Total single-lattice velocity mode `w_l = w_{main, l} + w_{corr, l}`. -/
def wMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  wMainMode cfg μ lam l x t + wCorrMode cfg μ lam l x t

theorem wMode_def (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    wMode cfg μ lam l = fun x t ↦ wMainMode cfg μ lam l x t + wCorrMode cfg μ lam l x t := by rfl

@[simp] theorem wMode_apply (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    wMode cfg μ lam l x t = wMainMode cfg μ lam l x t + wCorrMode cfg μ lam l x t := by rfl

/-- Principal velocity perturbation `w_o = ∑_{l ∈ activeBox} w_{main, l}`. -/
def wMain (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  ∑ l ∈ activeBox cfg μ, wMainMode cfg μ lam l x t

theorem wMain_def (cfg : SubstepConfig) (μ lam : ℕ) :
    wMain cfg μ lam = fun x t ↦ ∑ l ∈ activeBox cfg μ, wMainMode cfg μ lam l x t := by rfl

@[simp] theorem wMain_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    wMain cfg μ lam x t = ∑ l ∈ activeBox cfg μ, wMainMode cfg μ lam l x t := by rfl

/-- Divergence-free corrector perturbation `w_c = ∑_{l ∈ activeBox} w_{corr, l}`. -/
def wCorr (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  ∑ l ∈ activeBox cfg μ, wCorrMode cfg μ lam l x t

theorem wCorr_def (cfg : SubstepConfig) (μ lam : ℕ) :
    wCorr cfg μ lam = fun x t ↦ ∑ l ∈ activeBox cfg μ, wCorrMode cfg μ lam l x t := by rfl

@[simp] theorem wCorr_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    wCorr cfg μ lam x t = ∑ l ∈ activeBox cfg μ, wCorrMode cfg μ lam l x t := by rfl

/-- Full velocity perturbation `w = w_o + w_c`. -/
def wTotal (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  wMain cfg μ lam x t + wCorr cfg μ lam x t

theorem wTotal_def (cfg : SubstepConfig) (μ lam : ℕ) :
    wTotal cfg μ lam = fun x t ↦ wMain cfg μ lam x t + wCorr cfg μ lam x t := by rfl

@[simp] theorem wTotal_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    wTotal cfg μ lam x t = wMain cfg μ lam x t + wCorr cfg μ lam x t := by rfl

theorem wTotal_eq_sum_wMode (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    wTotal cfg μ lam x t = ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l x t := by
  simp only [wTotal_apply, wMain_apply, wCorr_apply, wMode_apply, Finset.sum_add_distrib]

/-- Single-lattice temperature perturbation `χ_l = 2 β_l Re(e^{iΦ_l})`. -/
def chiMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  (2 : ℝ) * (betaAmp cfg μ l x t * (modeWave cfg.k μ lam l x t).re)

theorem chiMode_def (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    chiMode cfg μ lam l =
      fun x t ↦ (2 : ℝ) * (betaAmp cfg μ l x t * (modeWave cfg.k μ lam l x t).re) := by rfl

@[simp] theorem chiMode_apply (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    chiMode cfg μ lam l x t =
      (2 : ℝ) * (betaAmp cfg μ l x t * (modeWave cfg.k μ lam l x t).re) := by rfl

/-- Total temperature perturbation `χ = ∑_{l ∈ activeBox} χ_l`. -/
def chiTotal (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : ℝ :=
  ∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t

theorem chiTotal_def (cfg : SubstepConfig) (μ lam : ℕ) :
    chiTotal cfg μ lam = fun x t ↦ ∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t := by rfl

@[simp] theorem chiTotal_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    chiTotal cfg μ lam x t = ∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t := by rfl

/-- Oscillatory stress matrix `M_n = w_o ⊗ w_o - a² (Id - (k/|k|) ⊗ (k/|k|))`. -/
def oscMat (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Mat3 :=
  outerProd (wMain cfg μ lam x t) (wMain cfg μ lam x t) - (cfg.a x t) ^ 2 • projOrtho cfg.k

theorem oscMat_def (cfg : SubstepConfig) (μ lam : ℕ) :
    oscMat cfg μ lam = fun x t ↦
      outerProd (wMain cfg μ lam x t) (wMain cfg μ lam x t) -
        (cfg.a x t) ^ 2 • projOrtho cfg.k := by rfl

@[simp] theorem oscMat_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    oscMat cfg μ lam x t =
      outerProd (wMain cfg μ lam x t) (wMain cfg μ lam x t) -
        (cfg.a x t) ^ 2 • projOrtho cfg.k := by rfl

/-- Phase-velocity mismatch stress `N_n = ∑_l (w_l ⊗ (v - l/μ) + (v - l/μ) ⊗ w_l)`. -/
def errMat (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Mat3 :=
  ∑ l ∈ activeBox cfg μ,
    (outerProd (wMode cfg μ lam l x t) (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) +
      outerProd (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l x t))

theorem errMat_def (cfg : SubstepConfig) (μ lam : ℕ) :
    errMat cfg μ lam = fun x t ↦ ∑ l ∈ activeBox cfg μ,
      (outerProd (wMode cfg μ lam l x t) (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) +
        outerProd (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l x t)) := by rfl

@[simp] theorem errMat_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    errMat cfg μ lam x t = ∑ l ∈ activeBox cfg μ,
      (outerProd (wMode cfg μ lam l x t) (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) +
        outerProd (cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) (wMode cfg μ lam l x t)) := by rfl

/-- Oscillatory temperature flux `K_n = χ w_o - 2 β a A`. -/
def oscFlux (cfg : SubstepConfig) (μ lam : ℕ) (x : PeriodicPDE.Torus3) (t : ℝ) : Vec3 :=
  chiTotal cfg μ lam x t • wMain cfg μ lam x t - (2 * cfg.β x t * cfg.a x t) • cfg.A

theorem oscFlux_def (cfg : SubstepConfig) (μ lam : ℕ) :
    oscFlux cfg μ lam = fun x t ↦
      chiTotal cfg μ lam x t • wMain cfg μ lam x t - (2 * cfg.β x t * cfg.a x t) • cfg.A := by
  rfl

@[simp] theorem oscFlux_apply (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    oscFlux cfg μ lam x t =
      chiTotal cfg μ lam x t • wMain cfg μ lam x t - (2 * cfg.β x t * cfg.a x t) • cfg.A := by
  rfl

/-! ### Part 2A: Space-Time Smoothness -/

theorem isSpaceTimeSmooth_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {F : ι → PeriodicPDE.Torus3 → ℝ → E}
    (hF : ∀ i ∈ s, IsSpaceTimeSmooth (F i)) :
    IsSpaceTimeSmooth (fun x t ↦ ∑ i ∈ s, F i x t) := by
  rw [isSpaceTimeSmooth_iff]
  exact ContDiffOn.sum fun i hi ↦ (isSpaceTimeSmooth_iff _).mp (hF i hi)

theorem isSpaceTimeSmooth_modeWave (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (modeWave k μ lam l) := by
  rw [isSpaceTimeSmooth_iff]
  have ht : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦ timePhase k μ lam l q.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hlin : ContDiff ℝ ∞ (fun q : Vec3 × ℝ ↦
        -Complex.I * ((phaseSpeed k μ lam l * q.2 : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))
    exact (Complex.contDiff_exp.comp hlin).contDiffOn
  have hx : ContDiffOn ℝ ∞ (fun q : Vec3 × ℝ ↦
      PeriodicPDE.oscExp (modeFreq k lam l) (PeriodicPDE.toTorus 3 q.1))
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hper := (PeriodicPDE.isPeriodicSmooth_iff _).mp
      (PeriodicPDE.isPeriodicSmooth_oscExp (modeFreq k lam l))
    rw [PeriodicPDE.lift_def] at hper
    exact (hper.comp contDiff_fst).contDiffOn
  simpa [modeWave_apply] using ht.mul hx

theorem isSpaceTimeSmooth_bAmp (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (bAmp cfg μ l) := by
  rw [bAmp_def]
  exact ((cfg.hv.const_smul (μ : ℝ)).comp_smooth (contDiff_latticeCutoff l)).mul cfg.ha

theorem isSpaceTimeSmooth_betaAmp (cfg : SubstepConfig) (μ : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (betaAmp cfg μ l) := by
  rw [betaAmp_def]
  exact ((cfg.hv.const_smul (μ : ℝ)).comp_smooth (contDiff_latticeCutoff l)).mul cfg.hβ

private theorem isSpaceTimeSmooth_vec3_of_coord {F : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hF : ∀ j : Fin 3, IsSpaceTimeSmooth (fun x t ↦ F x t j)) : IsSpaceTimeSmooth F := by
  rw [isSpaceTimeSmooth_iff, show (fun q : Vec3 × ℝ ↦ F (PeriodicPDE.toTorus 3 q.1) q.2) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ fun q j ↦ F (PeriodicPDE.toTorus 3 q.1) q.2 j by
    ext q j; rfl]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun j ↦ (isSpaceTimeSmooth_iff _).mp (hF j))

private theorem isSpaceTimeSmooth_mat3_of_entry {R : PeriodicPDE.Torus3 → ℝ → Mat3}
    (hR : ∀ i j : Fin 3, IsSpaceTimeSmooth (fun x t ↦ R x t i j)) : IsSpaceTimeSmooth R := by
  rw [isSpaceTimeSmooth_iff]
  exact contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ (isSpaceTimeSmooth_iff _).mp (hR i j)

private theorem isSpaceTimeSmooth_outerProd {u v : PeriodicPDE.Torus3 → ℝ → Vec3}
    (hu : IsSpaceTimeSmooth u) (hv : IsSpaceTimeSmooth v) :
    IsSpaceTimeSmooth (fun x t ↦ outerProd (u x t) (v x t)) :=
  isSpaceTimeSmooth_mat3_of_entry fun i j ↦ by
    rw [isSpaceTimeSmooth_iff]
    simpa [outerProd_apply] using ((isSpaceTimeSmooth_iff _).mp
      (hu.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff)).mul
      ((isSpaceTimeSmooth_iff _).mp
        (hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff))

theorem isSpaceTimeSmooth_wMainMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (wMainMode cfg μ lam l) := by
  refine isSpaceTimeSmooth_vec3_of_coord fun j ↦ ?_
  have hbC : IsSpaceTimeSmooth (fun x t ↦ (bAmp cfg μ l x t : ℂ)) :=
    (isSpaceTimeSmooth_bAmp cfg μ l).comp_smooth Complex.ofRealCLM.contDiff
  have hprod : IsSpaceTimeSmooth (fun x t ↦ (bAmp cfg μ l x t : ℂ) *
      (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t)) :=
    hbC.mul ((IsSpaceTimeSmooth.const _).mul (isSpaceTimeSmooth_modeWave cfg.k μ lam l))
  simpa [wMainMode_apply] using
    (hprod.comp_smooth Complex.reCLM.contDiff).const_smul (2 : ℝ)

theorem isSpaceTimeSmooth_wCorrMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (wCorrMode cfg μ lam l) := by
  refine isSpaceTimeSmooth_vec3_of_coord fun j ↦ ?_
  have hgrad : IsSpaceTimeSmooth (fun x t ↦ PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) :=
    (isSpaceTimeSmooth_bAmp cfg μ l).pGrad
  have hc : ∀ i : Fin 3, IsSpaceTimeSmooth (fun x t ↦
      (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x i : ℂ)) := fun i ↦
    (hgrad.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).comp_smooth
      Complex.ofRealCLM.contDiff
  have hcc : IsSpaceTimeSmooth (fun x t ↦
      cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) (beltramiVec cfg.k cfg.A) j) := by
    fin_cases j
    · simpa [cCross_apply_zero] using
        ((hc 1).mul (IsSpaceTimeSmooth.const _)).sub ((hc 2).mul (IsSpaceTimeSmooth.const _))
    · simpa [cCross_apply_one] using
        ((hc 2).mul (IsSpaceTimeSmooth.const _)).sub ((hc 0).mul (IsSpaceTimeSmooth.const _))
    · simpa [cCross_apply_two] using
        ((hc 0).mul (IsSpaceTimeSmooth.const _)).sub ((hc 1).mul (IsSpaceTimeSmooth.const _))
  have hre : IsSpaceTimeSmooth (fun x t ↦
      (cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) (beltramiVec cfg.k cfg.A) j *
        modeWave cfg.k μ lam l x t).re) :=
    (hcc.mul (isSpaceTimeSmooth_modeWave cfg.k μ lam l)).comp_smooth Complex.reCLM.contDiff
  simpa [wCorrMode_apply, mul_assoc] using
    hre.const_smul (invModeFreqNorm cfg.k lam l * 2)

theorem isSpaceTimeSmooth_wMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (wMode cfg μ lam l) :=
  (isSpaceTimeSmooth_wMainMode cfg μ lam l).add (isSpaceTimeSmooth_wCorrMode cfg μ lam l)

theorem isSpaceTimeSmooth_wMain (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (wMain cfg μ lam) :=
  isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ isSpaceTimeSmooth_wMainMode cfg μ lam l

theorem isSpaceTimeSmooth_wCorr (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (wCorr cfg μ lam) :=
  isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ isSpaceTimeSmooth_wCorrMode cfg μ lam l

theorem isSpaceTimeSmooth_wTotal (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (wTotal cfg μ lam) :=
  (isSpaceTimeSmooth_wMain cfg μ lam).add (isSpaceTimeSmooth_wCorr cfg μ lam)

theorem isSpaceTimeSmooth_chiMode (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ) :
    IsSpaceTimeSmooth (chiMode cfg μ lam l) := by
  have hre := (isSpaceTimeSmooth_modeWave cfg.k μ lam l).comp_smooth Complex.reCLM.contDiff
  simpa [chiMode_apply] using ((isSpaceTimeSmooth_betaAmp cfg μ l).mul hre).const_smul (2 : ℝ)

theorem isSpaceTimeSmooth_chiTotal (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (chiTotal cfg μ lam) :=
  isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ isSpaceTimeSmooth_chiMode cfg μ lam l

theorem isSpaceTimeSmooth_oscMat (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (oscMat cfg μ lam) := by
  rw [oscMat_def]
  exact (isSpaceTimeSmooth_outerProd (isSpaceTimeSmooth_wMain cfg μ lam)
    (isSpaceTimeSmooth_wMain cfg μ lam)).sub
    ((cfg.ha.mul cfg.ha).smul (IsSpaceTimeSmooth.const _) |> fun h ↦ by
      simpa only [sq] using h)

theorem isSpaceTimeSmooth_errMat (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (errMat cfg μ lam) := by
  rw [errMat_def]
  refine isSpaceTimeSmooth_sum (activeBox cfg μ) fun l _ ↦ ?_
  have hdiff : IsSpaceTimeSmooth (fun x t ↦ cfg.v x t - (μ : ℝ)⁻¹ • intVecToReal l) :=
    cfg.hv.sub (IsSpaceTimeSmooth.const _)
  exact (isSpaceTimeSmooth_outerProd (isSpaceTimeSmooth_wMode cfg μ lam l) hdiff).add
    (isSpaceTimeSmooth_outerProd hdiff (isSpaceTimeSmooth_wMode cfg μ lam l))

theorem isSpaceTimeSmooth_oscFlux (cfg : SubstepConfig) (μ lam : ℕ) :
    IsSpaceTimeSmooth (oscFlux cfg μ lam) := by
  rw [oscFlux_def]
  exact ((isSpaceTimeSmooth_chiTotal cfg μ lam).smul (isSpaceTimeSmooth_wMain cfg μ lam)).sub
    (((cfg.hβ.const_smul (2 : ℝ)).mul cfg.ha).smul (IsSpaceTimeSmooth.const _) |> fun h ↦ by
      simpa only [smul_eq_mul, mul_assoc] using h)

/-! ### Part 2B: Derivative Helpers, Curl Representation, Divergence-Free, and Zero Mean -/

private theorem pDeriv_re_eq (j : Fin 3) {f : PeriodicPDE.Torus3 → ℂ}
    (hf : Differentiable ℝ (PeriodicPDE.lift f)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ (f y).re) x = (PeriodicPDE.pDeriv j f x).re := by
  rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
  have hcomp : PeriodicPDE.lift (fun y ↦ (f y).re) = Complex.reCLM ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hcomp,
    (Complex.reCLM.hasFDerivAt.comp (PeriodicPDE.torusRepr x) (hf _).hasFDerivAt).fderiv]
  rfl

private theorem pDeriv_ofReal_eq (j : Fin 3) {f : PeriodicPDE.Torus3 → ℝ}
    (hf : Differentiable ℝ (PeriodicPDE.lift f)) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ (f y : ℂ)) x = ((PeriodicPDE.pDeriv (F := ℝ) j f x : ℝ) : ℂ) := by
  rw [PeriodicPDE.pDeriv_apply, PeriodicPDE.pDeriv_apply]
  have hcomp : PeriodicPDE.lift (fun y ↦ (f y : ℂ)) = Complex.ofRealCLM ∘ PeriodicPDE.lift f := by
    ext y; simp [PeriodicPDE.lift_apply]
  rw [hcomp,
    (Complex.ofRealCLM.hasFDerivAt.comp (PeriodicPDE.torusRepr x) (hf _).hasFDerivAt).fderiv]
  rfl

private theorem pDeriv_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (j : Fin 3) {F : ι → PeriodicPDE.Torus3 → E}
    (hF : ∀ i ∈ s, Differentiable ℝ (PeriodicPDE.lift (F i))) (x : PeriodicPDE.Torus3) :
    PeriodicPDE.pDeriv j (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, PeriodicPDE.pDeriv j (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_apply] using
      congrFun (PeriodicPDE.pDeriv_const j (0 : E)) x
  | @insert a s ha ih =>
    have ha' : Differentiable ℝ (PeriodicPDE.lift (F a)) := hF a (Finset.mem_insert_self a s)
    have hs' : Differentiable ℝ (PeriodicPDE.lift fun y ↦ ∑ i ∈ s, F i y) := by
      have heq : PeriodicPDE.lift (fun y ↦ ∑ i ∈ s, F i y) =
          fun y ↦ ∑ i ∈ s, PeriodicPDE.lift (F i) y := by
        ext y; simp [PeriodicPDE.lift_apply]
      rw [heq]
      exact Differentiable.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, PeriodicPDE.pDeriv_add j ha' hs', Pi.add_apply,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem pDeriv_modeWave (j : Fin 3) (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    PeriodicPDE.pDeriv j (fun y ↦ modeWave k μ lam l y t) x =
      Complex.I * ((modeFreq k lam l j : ℝ) : ℂ) * modeWave k μ lam l x t := by
  have heq : (fun y ↦ modeWave k μ lam l y t) =
      timePhase k μ lam l t • PeriodicPDE.oscExp (modeFreq k lam l) := by
    ext y; simp [modeWave_apply]
  rw [heq, PeriodicPDE.pDeriv_smul j (timePhase k μ lam l t)
      (PeriodicPDE.isPeriodicSmooth_oscExp _).differentiable,
    Pi.smul_apply, smul_eq_mul, PeriodicPDE.pDeriv_oscExp, modeWave_apply]
  simp only [Complex.ofReal_intCast]; ring

theorem hasDerivAt_timePhase (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ) (t : ℝ) :
    HasDerivAt (timePhase k μ lam l)
      (-Complex.I * (phaseSpeed k μ lam l : ℂ) * timePhase k μ lam l t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ phaseSpeed k μ lam l * s) (phaseSpeed k μ lam l) t := by
    simpa using (hasDerivAt_id t).const_mul (phaseSpeed k μ lam l)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((phaseSpeed k μ lam l * s : ℝ) : ℂ))
      (phaseSpeed k μ lam l : ℂ) t := h1.ofReal_comp
  have h3 : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((phaseSpeed k μ lam l * s : ℝ) : ℂ))
      (-Complex.I * (phaseSpeed k μ lam l : ℂ)) t := by
    simpa using h2.const_mul (-Complex.I)
  have h4 := h3.cexp
  simpa [timePhase_def, mul_comm, mul_left_comm, mul_assoc] using h4

theorem timeDeriv_modeWave (k : Fin 3 → ℤ) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (modeWave k μ lam l) x t =
      -Complex.I * (phaseSpeed k μ lam l : ℂ) * modeWave k μ lam l x t := by
  have hd : HasDerivAt (fun s : ℝ ↦ modeWave k μ lam l x s)
      (-Complex.I * (phaseSpeed k μ lam l : ℂ) * modeWave k μ lam l x t) t := by
    have hmul := (hasDerivAt_timePhase k μ lam l t).mul_const
      (PeriodicPDE.oscExp (modeFreq k lam l) x)
    simpa [modeWave_apply, mul_assoc] using hmul
  rw [timeDeriv_apply]
  exact hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)

theorem transport_modeWave_eq_zero (k : Fin 3 → ℤ) {μ : ℕ} (hμ : 1 ≤ μ) (lam : ℕ)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDeriv (modeWave k μ lam l) x t +
      ∑ j : Fin 3, ((μ : ℝ)⁻¹ * (l j : ℝ)) •
        PeriodicPDE.pDeriv j (fun y ↦ modeWave k μ lam l y t) x = 0 := by
  have hμR : (μ : ℝ) ≠ 0 := by positivity
  rw [timeDeriv_modeWave k μ lam l x ht]
  simp_rw [pDeriv_modeWave, Complex.real_smul, modeFreq_apply, Int.cast_mul, Int.cast_natCast]
  have hsum :
      ∑ j : Fin 3, (((μ : ℝ)⁻¹ * (l j : ℝ) : ℝ) : ℂ) *
        (Complex.I * ((((lam * freqMult l : ℕ) : ℝ) * (k j : ℝ) : ℝ) : ℂ) *
          modeWave k μ lam l x t) =
      Complex.I * (phaseSpeed k μ lam l : ℂ) * modeWave k μ lam l x t := by
    have hinner : inner ℝ (intVecToReal k) (intVecToReal l) =
        ∑ j : Fin 3, (k j : ℝ) * (l j : ℝ) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [phaseSpeed_def, hinner, Finset.sum_div, Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_eq_mul_inv]; ring
  rw [hsum]; ring

private theorem pDeriv_wMainMode_coord (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (i j : Fin 3) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDeriv i (fun y ↦ wMainMode cfg μ lam l y t j) x =
      (2 : ℝ) * (((((PeriodicPDE.pDeriv (F := ℝ) i (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j +
        (bAmp cfg μ l x t : ℂ) * (Complex.I * ((modeFreq cfg.k lam l i : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A j)) * modeWave cfg.k μ lam l x t)).re := by
  have hb_sm := (isSpaceTimeSmooth_bAmp cfg μ l).isPeriodicSmooth ht
  have hbC_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦ (bAmp cfg μ l y t : ℂ)) :=
    hb_sm.comp_smooth Complex.ofRealCLM.contDiff
  have hw_sm := (isSpaceTimeSmooth_modeWave cfg.k μ lam l).isPeriodicSmooth ht
  have hBw_sm : PeriodicPDE.IsPeriodicSmooth
      (fun y ↦ beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t) :=
    (PeriodicPDE.IsPeriodicSmooth.const _).mul hw_sm
  have hprod_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
      (bAmp cfg μ l y t : ℂ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t)) :=
    hbC_sm.mul hBw_sm
  have hre_sm : PeriodicPDE.IsPeriodicSmooth (fun y ↦
      ((bAmp cfg μ l y t : ℂ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t)).re) :=
    hprod_sm.comp_smooth Complex.reCLM.contDiff
  have heq : (fun y ↦ wMainMode cfg μ lam l y t j) =
      (2 : ℝ) • fun y ↦ ((bAmp cfg μ l y t : ℂ) *
        (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t)).re := by
    ext y; simp [wMainMode_apply]
  rw [heq, PeriodicPDE.pDeriv_smul i (2 : ℝ) hre_sm.differentiable, Pi.smul_apply, smul_eq_mul,
    pDeriv_re_eq i hprod_sm.differentiable x,
    PeriodicPDE.pDeriv_mul i hbC_sm.differentiable hBw_sm.differentiable x,
    pDeriv_ofReal_eq i hb_sm.differentiable x]
  have hBw : PeriodicPDE.pDeriv i
      (fun y ↦ beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t) x =
      beltramiVec cfg.k cfg.A j *
        (Complex.I * ((modeFreq cfg.k lam l i : ℝ) : ℂ) * modeWave cfg.k μ lam l x t) := by
    have hsm : (fun y ↦ beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l y t) =
        beltramiVec cfg.k cfg.A j • fun y ↦ modeWave cfg.k μ lam l y t := rfl
    rw [hsm, PeriodicPDE.pDeriv_smul i _ hw_sm.differentiable, Pi.smul_apply, smul_eq_mul,
      pDeriv_modeWave]
  rw [hBw]
  congr 2; ring

private theorem curl_coord_helper (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j a b : Fin 3)
    (hcross : Complex.I * ((cfg.k a : ℂ) * beltramiVec cfg.k cfg.A b -
        (cfg.k b : ℂ) * beltramiVec cfg.k cfg.A a) =
      (‖intVecToReal cfg.k‖ : ℂ) * beltramiVec cfg.k cfg.A j)
    (hcc : cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) (beltramiVec cfg.k cfg.A) j =
      ((PeriodicPDE.pDeriv (F := ℝ) a (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
        beltramiVec cfg.k cfg.A b -
      ((PeriodicPDE.pDeriv (F := ℝ) b (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
        beltramiVec cfg.k cfg.A a) :
    wMainMode cfg μ lam l x t j + wCorrMode cfg μ lam l x t j =
      invModeFreqNorm cfg.k lam l *
        (PeriodicPDE.pDeriv a (fun y ↦ wMainMode cfg μ lam l y t b) x -
          PeriodicPDE.pDeriv b (fun y ↦ wMainMode cfg μ lam l y t a) x) := by
  have hkpos : 0 < ‖intVecToReal cfg.k‖ := norm_intVecToReal_pos cfg.hk
  have hfm : 1 ≤ freqMult l := one_le_freqMult l
  have hscale_ne : (lam : ℝ) * ‖intVecToReal cfg.k‖ * (freqMult l : ℝ) ≠ 0 := by positivity
  rw [wMainMode_apply, wCorrMode_apply, pDeriv_wMainMode_coord cfg μ lam l a b x ht,
    pDeriv_wMainMode_coord cfg μ lam l b a x ht]
  have halg :
      (((PeriodicPDE.pDeriv (F := ℝ) a (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A b +
        (bAmp cfg μ l x t : ℂ) * (Complex.I * ((modeFreq cfg.k lam l a : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A b)) * modeWave cfg.k μ lam l x t -
      (((PeriodicPDE.pDeriv (F := ℝ) b (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A a +
        (bAmp cfg μ l x t : ℂ) * (Complex.I * ((modeFreq cfg.k lam l b : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A a)) * modeWave cfg.k μ lam l x t =
      ((((lam : ℝ) * ‖intVecToReal cfg.k‖ * (freqMult l : ℝ) : ℝ) : ℂ) *
        ((bAmp cfg μ l x t : ℂ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t))) +
        cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) (beltramiVec cfg.k cfg.A) j *
          modeWave cfg.k μ lam l x t := by
    rw [hcc]
    simp only [modeFreq_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
    linear_combination (bAmp cfg μ l x t : ℂ) * ((lam : ℂ) * (freqMult l : ℂ)) *
      modeWave cfg.k μ lam l x t * hcross
  have hre :
      (2 : ℝ) * ((((PeriodicPDE.pDeriv (F := ℝ) a (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A b +
        (bAmp cfg μ l x t : ℂ) * (Complex.I * ((modeFreq cfg.k lam l a : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A b)) * modeWave cfg.k μ lam l x t).re -
      (2 : ℝ) * ((((PeriodicPDE.pDeriv (F := ℝ) b (fun y ↦ bAmp cfg μ l y t) x : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A a +
        (bAmp cfg μ l x t : ℂ) * (Complex.I * ((modeFreq cfg.k lam l b : ℝ) : ℂ) *
          beltramiVec cfg.k cfg.A a)) * modeWave cfg.k μ lam l x t).re =
      (2 : ℝ) * (((lam : ℝ) * ‖intVecToReal cfg.k‖ * (freqMult l : ℝ)) *
        ((bAmp cfg μ l x t : ℂ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t)).re +
        (cCross (PeriodicPDE.pGrad (fun y ↦ bAmp cfg μ l y t) x) (beltramiVec cfg.k cfg.A) j *
          modeWave cfg.k μ lam l x t).re) := by
    rw [← mul_sub, ← Complex.sub_re, halg, Complex.add_re, Complex.re_ofReal_mul]
  rw [hre, invModeFreqNorm_def]; field_simp [hscale_ne]

/-- Exact curl representation of each single-lattice velocity mode:
`w_l = (λ |k| freqMult(l))⁻¹ • curl(w_{main, l})`. -/
theorem wMode_eq_curl (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    wMode cfg μ lam l x t =
      invModeFreqNorm cfg.k lam l •
        PeriodicPDE.pCurl (fun y ↦ wMainMode cfg μ lam l y t) x := by
  have hcross := cross_beltramiVec cfg.hk cfg.hA_orth
  have hcross_j : ∀ j : Fin 3,
      Complex.I * (((fun m ↦ (cfg.k m : ℂ)) ⨯₃ beltramiVec cfg.k cfg.A) j) =
        (‖intVecToReal cfg.k‖ : ℂ) * beltramiVec cfg.k cfg.A j := fun j ↦ by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hcross j
  ext j
  rw [wMode_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases j
  · simp only [Fin.zero_eta, PeriodicPDE.pCurl_apply_zero]
    exact curl_coord_helper cfg μ hlam l x ht 0 1 2
      (by simpa [cross_apply] using hcross_j 0)
      (by simp [cCross_apply_zero, PeriodicPDE.pGrad_apply])
  · simp only [Fin.mk_one, PeriodicPDE.pCurl_apply_one]
    exact curl_coord_helper cfg μ hlam l x ht 1 2 0
      (by simpa [cross_apply] using hcross_j 1)
      (by simp [cCross_apply_one, PeriodicPDE.pGrad_apply])
  · simp only [Fin.reduceFinMk, PeriodicPDE.pCurl_apply_two]
    exact curl_coord_helper cfg μ hlam l x ht 2 0 1
      (by simpa [cross_apply] using hcross_j 2)
      (by simp [cCross_apply_two, PeriodicPDE.pGrad_apply])

theorem pDiv_wMode_eq_zero (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    (l : Fin 3 → ℤ) (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDiv (fun y ↦ wMode cfg μ lam l y t) x = 0 := by
  have heq : (fun y ↦ wMode cfg μ lam l y t) =
      invModeFreqNorm cfg.k lam l • PeriodicPDE.pCurl (fun y ↦ wMainMode cfg μ lam l y t) := by
    ext y; exact congrArg (fun v : Vec3 ↦ v _) (wMode_eq_curl cfg μ hlam l y ht)
  have hsm := (isSpaceTimeSmooth_wMainMode cfg μ lam l).isPeriodicSmooth ht
  have hcurl_sm := hsm.pCurl
  rw [heq, PeriodicPDE.pDiv_apply]
  have hzero : PeriodicPDE.pDiv (PeriodicPDE.pCurl fun y ↦ wMainMode cfg μ lam l y t) x = 0 := by
    simpa using congrFun (PeriodicPDE.pDiv_pCurl_eq_zero hsm) x
  have hcoord : ∀ i : Fin 3, PeriodicPDE.pDeriv i
      (fun y ↦ (invModeFreqNorm cfg.k lam l •
        PeriodicPDE.pCurl (fun z ↦ wMainMode cfg μ lam l z t) y) i) x =
      invModeFreqNorm cfg.k lam l *
        PeriodicPDE.pDeriv i (fun y ↦ PeriodicPDE.pCurl (fun z ↦ wMainMode cfg μ lam l z t) y i)
          x := fun i ↦ by
    have hdiff : Differentiable ℝ (PeriodicPDE.lift fun y ↦
        PeriodicPDE.pCurl (fun z ↦ wMainMode cfg μ lam l z t) y i) :=
      (hcurl_sm.comp_smooth (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).differentiable
    have hsm_i : (fun y ↦ (invModeFreqNorm cfg.k lam l •
        PeriodicPDE.pCurl (fun z ↦ wMainMode cfg μ lam l z t) y) i) =
        invModeFreqNorm cfg.k lam l •
          fun y ↦ PeriodicPDE.pCurl (fun z ↦ wMainMode cfg μ lam l z t) y i := by
      ext y; simp
    rw [hsm_i, PeriodicPDE.pDeriv_smul i _ hdiff, Pi.smul_apply, smul_eq_mul]
  simp_rw [Pi.smul_apply, hcoord, ← Finset.mul_sum]
  rw [← PeriodicPDE.pDiv_apply, hzero, mul_zero]

theorem pDiv_wTotal_eq_zero (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.pDiv (fun y ↦ wTotal cfg μ lam y t) x = 0 := by
  have heq : (fun y ↦ wTotal cfg μ lam y t) =
      fun y ↦ ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t := by
    ext y; exact congrArg (fun v : Vec3 ↦ v _) (wTotal_eq_sum_wMode cfg μ lam y t)
  rw [heq, PeriodicPDE.pDiv_apply]
  have hstep : ∀ i : Fin 3,
      PeriodicPDE.pDeriv i (fun y ↦ (∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t) i) x =
        ∑ l ∈ activeBox cfg μ, PeriodicPDE.pDeriv i (fun y ↦ wMode cfg μ lam l y t i) x := by
    intro i
    have hsum_i : (fun y ↦ (∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t) i) =
        fun y ↦ ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t i := by
      ext y; simp
    rw [hsum_i]
    exact pDeriv_sum (activeBox cfg μ) i (fun l _ ↦
      (((isSpaceTimeSmooth_wMode cfg μ lam l).isPeriodicSmooth ht).comp_smooth
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).differentiable) x
  simp_rw [hstep]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [← PeriodicPDE.pDiv_apply]; exact pDiv_wMode_eq_zero cfg μ hlam l x ht

private theorem integral_pCurl_eq_zero {v : PeriodicPDE.Torus3 → Vec3}
    (hv : PeriodicPDE.IsPeriodicSmooth v) :
    ∫ x : PeriodicPDE.Torus3, PeriodicPDE.pCurl v x = 0 := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 1 (PeriodicPDE.lift fun y ↦ v y j) := fun j ↦
    (hv.comp_smooth (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff).contDiff 1
  have hint : Integrable (PeriodicPDE.pCurl v) :=
    hv.pCurl.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp : ∀ (a b : Fin 3),
      Integrable (fun x : PeriodicPDE.Torus3 ↦ PeriodicPDE.pDeriv a (fun y ↦ v y b) x) :=
    fun a b ↦
      (((hv.comp_smooth (EuclideanSpace.proj b : Vec3 →L[ℝ] ℝ).contDiff).pDeriv a).continuous
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext j
  have hproj := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) hint
  change (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) (∫ x, PeriodicPDE.pCurl v x) = 0
  rw [← hproj]
  change ∫ x : PeriodicPDE.Torus3, PeriodicPDE.pCurl v x j = 0
  fin_cases j
  · simp only [Fin.zero_eta, PeriodicPDE.pCurl_apply_zero]
    rw [integral_sub (hcomp 1 2) (hcomp 2 1),
      PeriodicPDE.integral_pDeriv_eq_zero 1 (hc 2),
      PeriodicPDE.integral_pDeriv_eq_zero 2 (hc 1), sub_self]
  · simp only [Fin.mk_one, PeriodicPDE.pCurl_apply_one]
    rw [integral_sub (hcomp 2 0) (hcomp 0 2),
      PeriodicPDE.integral_pDeriv_eq_zero 2 (hc 0),
      PeriodicPDE.integral_pDeriv_eq_zero 0 (hc 2), sub_self]
  · simp only [Fin.reduceFinMk, PeriodicPDE.pCurl_apply_two]
    rw [integral_sub (hcomp 0 1) (hcomp 1 0),
      PeriodicPDE.integral_pDeriv_eq_zero 0 (hc 1),
      PeriodicPDE.integral_pDeriv_eq_zero 1 (hc 0), sub_self]

theorem torusAvg_wMode_eq_zero (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    (l : Fin 3 → ℤ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.torusAvg (fun y ↦ wMode cfg μ lam l y t) = 0 := by
  have heq : (fun y ↦ wMode cfg μ lam l y t) =
      invModeFreqNorm cfg.k lam l • PeriodicPDE.pCurl (fun y ↦ wMainMode cfg μ lam l y t) := by
    ext y; exact congrArg (fun v : Vec3 ↦ v _) (wMode_eq_curl cfg μ hlam l y ht)
  rw [heq, PeriodicPDE.torusAvg_smul, PeriodicPDE.torusAvg_def,
    integral_pCurl_eq_zero ((isSpaceTimeSmooth_wMainMode cfg μ lam l).isPeriodicSmooth ht),
    smul_zero, smul_zero]

theorem torusAvg_wTotal_eq_zero (cfg : SubstepConfig) (μ : ℕ) {lam : ℕ} (hlam : 1 ≤ lam)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    PeriodicPDE.torusAvg (fun y ↦ wTotal cfg μ lam y t) = 0 := by
  have heq : (fun y ↦ wTotal cfg μ lam y t) =
      fun y ↦ ∑ l ∈ activeBox cfg μ, wMode cfg μ lam l y t := by
    ext y; exact congrArg (fun v : Vec3 ↦ v _) (wTotal_eq_sum_wMode cfg μ lam y t)
  have hint : ∀ l ∈ activeBox cfg μ, Integrable (fun y ↦ wMode cfg μ lam l y t) := fun l _ ↦
    ((isSpaceTimeSmooth_wMode cfg μ lam l).isPeriodicSmooth ht
      ).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [heq, PeriodicPDE.torusAvg_def, integral_finsetSum (activeBox cfg μ) hint, Finset.smul_sum]
  exact Finset.sum_eq_zero fun l _ ↦ by
    rw [← PeriodicPDE.torusAvg_def]; exact torusAvg_wMode_eq_zero cfg μ hlam l ht

/-! ### Part 2C: Algebraic Representation Identities -/

theorem sum_bAmp_sq_beltrami (cfg : SubstepConfig) (μ : ℕ) (x : PeriodicPDE.Torus3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ l ∈ activeBox cfg μ, (bAmp cfg μ l x t) ^ 2 • projOrtho cfg.k =
      (cfg.a x t) ^ 2 • projOrtho cfg.k := by
  rw [← Finset.sum_smul]
  congr 1
  simp only [bAmp_apply, mul_pow, ← Finset.sum_mul]
  rw [latticeCutoff_finset_sum_sq ((μ : ℝ) • cfg.v x t)
    (activeLatticeCube_subset_activeBox cfg μ ht), one_mul]

theorem sum_betaAmp_bAmp (cfg : SubstepConfig) (μ : ℕ) (x : PeriodicPDE.Torus3)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ l ∈ activeBox cfg μ, (2 * betaAmp cfg μ l x t * bAmp cfg μ l x t) • cfg.A =
      (2 * cfg.β x t * cfg.a x t) • cfg.A := by
  rw [← Finset.sum_smul]
  congr 1
  have hterm : ∀ l : Fin 3 → ℤ,
      2 * betaAmp cfg μ l x t * bAmp cfg μ l x t =
        (latticeCutoff l ((μ : ℝ) • cfg.v x t)) ^ 2 * (2 * cfg.β x t * cfg.a x t) := fun l ↦ by
    simp only [betaAmp_apply, bAmp_apply]; ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [latticeCutoff_finset_sum_sq ((μ : ℝ) • cfg.v x t)
    (activeLatticeCube_subset_activeBox cfg μ ht), one_mul]

theorem outerProd_wMain_eq (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    outerProd (wMain cfg μ lam x t) (wMain cfg μ lam x t) =
      (cfg.a x t) ^ 2 • projOrtho cfg.k + oscMat cfg μ lam x t := by
  rw [oscMat_apply, add_sub_cancel]

theorem chiTotal_smul_wMain_eq (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    chiTotal cfg μ lam x t • wMain cfg μ lam x t =
      (2 * cfg.β x t * cfg.a x t) • cfg.A + oscFlux cfg μ lam x t := by
  rw [oscFlux_apply, add_sub_cancel]

theorem errMat_isSymm (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) (t : ℝ) : (errMat cfg μ lam x t).IsSymm := by
  rw [errMat_apply, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ext i j
  rw [Matrix.transpose_add, Matrix.add_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.transpose_apply, outerProd_apply, outerProd_apply, outerProd_apply, outerProd_apply]
  ring

/-- Self-interaction identity for a single Beltrami mode:
`w_{main, l} ⊗ w_{main, l} = b_l^2 • projOrtho k + b_l^2 • 2 Re((B_k ⊗ B_k) e^{2 i Φ_l})`. -/
theorem outerProd_wMainMode_self (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l x t) =
      (bAmp cfg μ l x t) ^ 2 • projOrtho cfg.k +
        (bAmp cfg μ l x t) ^ 2 • ((2 : ℝ) •
          ((modeWave cfg.k μ lam l x t ^ 2 •
            complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
              Complex.re)) := by
  have hproj := beltrami_outer_real_part cfg.hk cfg.hA_orth cfg.hA_norm
  have hwave := modeWave_mul_conj cfg.k μ lam l x t
  ext i j
  have hij := congrArg (fun M : Mat3 ↦ M i j) hproj
  simp only [Matrix.smul_apply, Matrix.map_apply, complexOuterProd_apply, beltramiVec_neg,
    Pi.star_apply, Complex.star_def, smul_eq_mul] at hij
  simp only [outerProd_apply, wMainMode_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, complexOuterProd_apply, smul_eq_mul, ← hij]
  set b : ℝ := bAmp cfg μ l x t
  set z₁ : ℂ := beltramiVec cfg.k cfg.A i
  set z₂ : ℂ := beltramiVec cfg.k cfg.A j
  set w : ℂ := modeWave cfg.k μ lam l x t
  have h1 : (2 : ℝ) * ((b : ℂ) * (z₁ * w)).re = b * (2 * (z₁ * w).re) := by
    rw [Complex.re_ofReal_mul]; ring
  have h2 : (2 : ℝ) * ((b : ℂ) * (z₂ * w)).re = b * (2 * (z₂ * w).re) := by
    rw [Complex.re_ofReal_mul]; ring
  rw [h1, h2]
  have hre : (2 * (z₁ * w).re) * (2 * (z₂ * w).re) =
      2 * (z₁ * conj z₂).re + 2 * (w ^ 2 * (z₁ * z₂)).re := by
    have hC : ((z₁ * w + conj (z₁ * w)) * (z₂ * w + conj (z₂ * w))).re =
        (2 * (z₁ * w).re) * (2 * (z₂ * w).re) := by
      simp only [Complex.add_conj, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have hexp : (z₁ * w + conj (z₁ * w)) * (z₂ * w + conj (z₂ * w)) =
        (w ^ 2 * (z₁ * z₂) + conj (w ^ 2 * (z₁ * z₂))) +
        (w * conj w) * (z₁ * conj z₂ + conj (z₁ * conj z₂)) := by
      simp only [map_mul, map_pow, starRingEnd_self_apply]
      ring
    rw [← hC, hexp, hwave, one_mul, Complex.add_re, Complex.add_conj, Complex.add_conj]
    simp [add_comm]
  calc b * (2 * (z₁ * w).re) * (b * (2 * (z₂ * w).re))
      = b ^ 2 * ((2 * (z₁ * w).re) * (2 * (z₂ * w).re)) := by ring
    _ = b ^ 2 * (2 * (z₁ * conj z₂).re + 2 * (w ^ 2 * (z₁ * z₂)).re) := by rw [hre]
    _ = b ^ 2 * (2 * (z₁ * conj z₂).re) + b ^ 2 * (2 * (w ^ 2 * (z₁ * z₂)).re) := by ring

/-- Exact oscillatory decomposition of `oscMat = M_n` into diagonal `2 Φ_l` self-interactions and
off-diagonal `l ≠ l'` cross-interactions. -/
theorem oscMat_eq_sum (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    oscMat cfg μ lam x t =
      (∑ l ∈ activeBox cfg μ, (bAmp cfg μ l x t) ^ 2 • ((2 : ℝ) •
        ((modeWave cfg.k μ lam l x t ^ 2 •
          complexOuterProd (beltramiVec cfg.k cfg.A) (beltramiVec cfg.k cfg.A)).map
            Complex.re))) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l' x t) := by
  classical
  have hexpand : outerProd (wMain cfg μ lam x t) (wMain cfg μ lam x t) =
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ activeBox cfg μ,
        outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l' x t) := by
    ext i j
    simp only [outerProd_apply, wMain_apply, Matrix.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hsplit :
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ activeBox cfg μ,
        outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l' x t) =
      (∑ l ∈ activeBox cfg μ,
        outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l x t)) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        outerProd (wMainMode cfg μ lam l x t) (wMainMode cfg μ lam l' x t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← Finset.add_sum_erase _ _ hl]
  rw [oscMat_apply, hexpand, hsplit]
  simp_rw [outerProd_wMainMode_self, Finset.sum_add_distrib, sum_bAmp_sq_beltrami cfg μ x ht]
  abel

/-- Self-interaction identity for a single temperature-velocity mode:
`χ_l • w_{main, l} = (2 β_l b_l) • A + (β_l b_l) • 2 Re(B_k e^{2 i Φ_l})`. -/
theorem chiMode_smul_wMainMode_self (cfg : SubstepConfig) (μ lam : ℕ) (l : Fin 3 → ℤ)
    (x : PeriodicPDE.Torus3) (t : ℝ) :
    chiMode cfg μ lam l x t • wMainMode cfg μ lam l x t =
      (2 * betaAmp cfg μ l x t * bAmp cfg μ l x t) • cfg.A +
        (betaAmp cfg μ l x t * bAmp cfg μ l x t) •
          WithLp.toLp 2 fun j ↦
            (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t ^ 2).re := by
  have hwave := modeWave_mul_conj cfg.k μ lam l x t
  ext j
  simp only [PiLp.smul_apply, PiLp.add_apply, chiMode_apply, wMainMode_apply, smul_eq_mul]
  set β : ℝ := betaAmp cfg μ l x t
  set b : ℝ := bAmp cfg μ l x t
  set z : ℂ := beltramiVec cfg.k cfg.A j
  set w : ℂ := modeWave cfg.k μ lam l x t
  have hre_z : z.re = cfg.A j := by
    simp [z, beltramiVec_apply]
  have h1 : (2 : ℝ) * ((b : ℂ) * (z * w)).re = b * (2 * (z * w).re) := by
    rw [Complex.re_ofReal_mul]; ring
  rw [h1]
  have hprod : (2 * w.re) * (2 * (z * w).re) = 2 * z.re + 2 * (z * w ^ 2).re := by
    have hC : ((w + conj w) * (z * w + conj (z * w))).re = (2 * w.re) * (2 * (z * w).re) := by
      simp only [Complex.add_conj, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have hexp : (w + conj w) * (z * w + conj (z * w)) =
        (z * w ^ 2 + conj (z * w ^ 2)) + (w * conj w) * (z + conj z) := by
      simp only [map_mul, map_pow]; ring
    rw [← hC, hexp, hwave, one_mul, Complex.add_re, Complex.add_conj, Complex.add_conj]
    simp [add_comm]
  calc 2 * (β * w.re) * (b * (2 * (z * w).re))
      = β * b * ((2 * w.re) * (2 * (z * w).re)) := by ring
    _ = β * b * (2 * z.re + 2 * (z * w ^ 2).re) := by rw [hprod]
    _ = 2 * β * b * cfg.A j + β * b * (2 * (z * w ^ 2).re) := by rw [hre_z]; ring

/-- Exact oscillatory decomposition of `oscFlux = K_n` into diagonal `2 Φ_l` self-interactions and
off-diagonal `l ≠ l'` cross-interactions. -/
theorem oscFlux_eq_sum (cfg : SubstepConfig) (μ lam : ℕ)
    (x : PeriodicPDE.Torus3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    oscFlux cfg μ lam x t =
      (∑ l ∈ activeBox cfg μ, (betaAmp cfg μ l x t * bAmp cfg μ l x t) •
        WithLp.toLp 2 fun j ↦
          (2 : ℝ) * (beltramiVec cfg.k cfg.A j * modeWave cfg.k μ lam l x t ^ 2).re) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        chiMode cfg μ lam l' x t • wMainMode cfg μ lam l x t := by
  classical
  have hexpand : chiTotal cfg μ lam x t • wMain cfg μ lam x t =
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ activeBox cfg μ,
        chiMode cfg μ lam l' x t • wMainMode cfg μ lam l x t := by
    rw [chiTotal_apply, wMain_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_smul]
  have hsplit :
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ activeBox cfg μ,
        chiMode cfg μ lam l' x t • wMainMode cfg μ lam l x t =
      (∑ l ∈ activeBox cfg μ, chiMode cfg μ lam l x t • wMainMode cfg μ lam l x t) +
      ∑ l ∈ activeBox cfg μ, ∑ l' ∈ (activeBox cfg μ).erase l,
        chiMode cfg μ lam l' x t • wMainMode cfg μ lam l x t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← Finset.add_sum_erase _ _ hl]
  rw [oscFlux_apply, hexpand, hsplit]
  simp_rw [chiMode_smul_wMainMode_self, Finset.sum_add_distrib, sum_betaAmp_bAmp cfg μ x ht]
  abel

end Papers.arxiv_1511_03448

