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

public import Papers.arxiv_1502_07151.GeometryAndMotion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gauge Decoupling, Velocity Commutators, and Separation of Variables (Sections 2–3)

This module completes the formalization of Sections 2 and 3 (Eqs. (5)–(9), (20)–(28)) of Silva,
Ulhoa, Andrade, Filgueiras, and Amorin (`arXiv:1502.07151v2`), building on
`Papers.arxiv_1502_07151.GeometryAndMotion`:

1. **Note 2a (Eqs. (5), (8)) and Schrödinger compatibility**: proves the
   exact `(2M)⁻¹ - 1` potential normalization discrepancy between `surfaceHamOpPrinted` and
   `surfaceHamOp`, supplies a counterexample, proves stationary product-state energy additivity
   for `thinLayerHamOp`, and shows that `surfaceHamOp` applied to `coneCoordMetric`,
   `abCovariantPotential`, and `regularGeomPotential` recovers `stationaryConeSchrodingerOp`.
2. **Velocity commutator and Note 2b (Eq. (9), `:285-296`)**: derives the exact commutators
   `[p̂^i, p̂^j]` and `[v̂^i, v̂^j]`, proves the differential-geometric identity
   `∇^i A^j - ∇^j A^i = F^{ij}`, and disproves the printed covariant commutator formulas on
   `coneCoordMetric`.
3. **Aharonov--Bohm potential (Eq. (20))**: proves `curl = 0`, `div = 0`, loop circulation
   `-2π φ / α` for `abPlanarPotential` away from the origin, and proves that its pullback under
   the conical unfolding `(r, θ) ↦ (r cos(α θ), r sin(α θ))` equals `abCovariantPotential`.
4. **Radial separation (Eqs. (23), (24), (26))**: proves exact
   mode separation of `stationaryConeSchrodingerOp` into `radialBesselDiffOp` with effective
   angular momentum squared `effectiveAngMomSq α φ m`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory intervalIntegral

namespace Papers.arxiv_1502_07151

/-! ## Section 1: Potential Normalization (Erratum 2a) & Stationary Separation -/

/-- Exact discrepancy between the printed surface Hamiltonian (Eqs. (5) and (8))
and the physically normalized surface Hamiltonian `surfaceHamOp`:
`V_s + Q V` carries a spurious extra `(2M)⁻¹` factor in the printed equation. -/
theorem surfaceHamOpPrinted_sub_surfaceHamOp (M Q : ℝ)
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    surfaceHamOpPrinted M Q g A Vs V ψ x - surfaceHamOp M Q g A Vs V ψ x =
      ((2 * (M : ℂ))⁻¹ - 1) * (((Vs x + Q * V x : ℝ) : ℂ) * ψ x) := by
  simp only [surfaceHamOpPrinted_apply, surfaceHamOp_apply]
  push_cast
  ring

/-- Equivalence for when the printed potential normalization coincides with `surfaceHamOp`. -/
theorem surfaceHamOpPrinted_eq_surfaceHamOp_iff {M Q : ℝ}
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) {Vs V : (Fin 2 → ℝ) → ℝ}
    {ψ : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hV : Vs x + Q * V x ≠ 0) (hψ : ψ x ≠ 0) :
    surfaceHamOpPrinted M Q g A Vs V ψ x = surfaceHamOp M Q g A Vs V ψ x ↔
      2 * M = 1 := by
  rw [← sub_eq_zero, surfaceHamOpPrinted_sub_surfaceHamOp]
  have hne : (((Vs x + Q * V x : ℝ) : ℂ) * ψ x) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hV) hψ
  rw [mul_eq_zero, or_iff_left hne, sub_eq_zero, inv_eq_one]
  exact ⟨fun h ↦ Complex.ofReal_injective (by simpa using h), fun h ↦ by exact_mod_cast h⟩

/-- **Erratum 2a**: concrete counterexample with `M = 1 > 0` showing that `surfaceHamOpPrinted`
differs from `surfaceHamOp`. -/
theorem erratum_line246_273_potential_factor :
    (0 : ℝ) < 1 ∧
      surfaceHamOpPrinted 1 1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 0 ≠
      surfaceHamOp 1 1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ 0)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 0 := by
  refine ⟨one_pos, fun heq ↦ ?_⟩
  have h := (surfaceHamOpPrinted_eq_surfaceHamOp_iff
    (M := 1) (Q := 1) (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ 0)
    (Vs := fun _ ↦ 1) (V := fun _ ↦ 0) (ψ := fun _ ↦ 1) (x := 0)
    (by norm_num) (by norm_num)).mp heq
  norm_num at h

/-- Stationary energy eigenvalue additivity for decoupled product states when `A³ = 0`. -/
theorem thinLayerHamOp_stationary_eigen
    (M Q Es EN : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ) (Vlam : ℝ → ℝ)
    {ψs : (Fin 2 → ℝ) → ℂ} {ψN : ℝ → ℂ} {q : Fin 3 → ℝ}
    (hs : ContDiffAt ℝ 2 ψs (fun k : Fin 2 ↦ q k.castSucc))
    (hg : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) (fun k : Fin 2 ↦ q k.castSucc))
    (hdet : 0 < (g (fun k : Fin 2 ↦ q k.castSucc)).det)
    (hN : ContDiffAt ℝ 2 ψN (q 2))
    (heigs : surfaceHamOp M Q g A2 Vs V ψs (fun k ↦ q k.castSucc) =
      (Es : ℂ) * ψs (fun k ↦ q k.castSucc))
    (heigN : normalHamOp M Vlam ψN (q 2) = (EN : ℂ) * ψN (q 2)) :
    thinLayerHamOp M Q g A2 (fun _ ↦ 0) Vs V Vlam
        (fun p ↦ ψs (fun k ↦ p k.castSucc) * ψN (p 2)) q =
      ((Es + EN : ℝ) : ℂ) * (ψs (fun k ↦ q k.castSucc) * ψN (q 2)) := by
  rw [thinLayerHamOp_separable_of_A3_eq_zero M Q g A2 Vs V Vlam hs hg hdet hN, heigs, heigN]
  push_cast
  ring

private lemma contDiffAt_two_eventually_diff' {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
  obtain ⟨u, hu, h'u⟩ : ∃ u ∈ nhds x, ContDiffOn ℝ 2 f u :=
    hf.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hu with ⟨v, hvu, hv_open, hxv⟩
  filter_upwards [hv_open.mem_nhds hxv] with y hy
  exact ((h'u.mono hvu y hy).contDiffAt (hv_open.mem_nhds hy)).differentiableAt (by simp)

private lemma partialDeriv2D_congr_nhds' {i : Fin 2} {f g : (Fin 2 → ℝ) → ℂ}
    {x : Fin 2 → ℝ} (h : f =ᶠ[nhds x] g) :
    partialDeriv2D i f x = partialDeriv2D i g x := by
  simp only [partialDeriv2D_apply, h.fderiv_eq]

private lemma partialDeriv2D_mul_ofReal_left {i : Fin 2} {c : (Fin 2 → ℝ) → ℝ}
    {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x) :
    partialDeriv2D i (fun y ↦ (c y : ℂ) * f y) x =
      (partialDeriv2DR i c x : ℂ) * f x + (c x : ℂ) * partialDeriv2D i f x := by
  have hcC : HasFDerivAt (fun y ↦ (c y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ c x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hc.hasFDerivAt
  have hm := hcC.mul hf.hasFDerivAt
  have hfn : (fun y ↦ (c y : ℂ) * f y) = (fun y ↦ (c y : ℂ)) * f := rfl
  rw [partialDeriv2D_apply, hfn, hm.fderiv]
  simp [partialDeriv2DR_apply, partialDeriv2D_apply]
  ring

/-- Compatibility of `surfaceHamOp` (Eq. (8), repaired potential factor) with
`stationaryConeSchrodingerOp` (Eq. (22) away from `r = 0`) for the cone metric,
covariant AB potential, and regular geometric potential. -/
theorem surfaceHamOp_cone_eq_stationaryConeSchrodingerOp
    {M Q α φ : ℝ} (hM : M ≠ 0) (hQ : Q ≠ 0) (hα : 0 < α)
    {χ : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ} (hx : 0 < x 0) (hχ : ContDiffAt ℝ 2 χ x) :
    surfaceHamOp M Q (coneCoordMetric α) (abCovariantPotential φ Q)
        (fun y ↦ regularGeomPotential M α (y 0)) (fun _ ↦ 0) χ x =
      stationaryConeSchrodingerOp M α φ χ x := by
  set r : ℝ := x 0
  have hr0 : r ≠ 0 := hx.ne'
  have hopen : IsOpen {y : Fin 2 → ℝ | 0 < y 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hmem : {y : Fin 2 → ℝ | 0 < y 0} ∈ nhds x := hopen.mem_nhds hx
  have hfd_χ : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpd_diff : ∀ j : Fin 2, DifferentiableAt ℝ (partialDeriv2D j χ) x := fun j ↦ by
    have hfn : partialDeriv2D j χ = fun y ↦ fderiv ℝ χ y (Pi.single j 1) := by
      ext y; exact partialDeriv2D_apply j χ y
    rw [hfn]
    exact hfd_χ.clm_apply (differentiableAt_const (Pi.single j 1))
  have hsqd_nhds : (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ)) =ᶠ[nhds x]
      fun y ↦ ((α * y 0 : ℝ) : ℂ) := by
    filter_upwards [hmem] with y (hy : 0 < y 0)
    rw [coneCoordMetric_sqrt_det hα.le hy.le]
  have hsqd_eq : (surfaceSqrtDet (coneCoordMetric α) x : ℂ) = ((α * r : ℝ) : ℂ) :=
    hsqd_nhds.eq_of_nhds
  have hy0_d : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := differentiableAt_apply 0 x
  have hinv_y0_d : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (α * y 0)⁻¹) x :=
    ((hy0_d.const_mul α).inv (mul_ne_zero hα.ne' hr0))
  have hterm0_nhds : (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 0 j : ℝ) : ℂ) * partialDeriv2D j χ y) =ᶠ[nhds x]
      fun y ↦ ((α * y 0 : ℝ) : ℂ) * partialDeriv2D 0 χ y := by
    filter_upwards [hmem] with y (hy : 0 < y 0)
    rw [coneCoordMetric_sqrt_det hα.le hy.le]
    simp [Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hy.ne']
  have hpd0_c : partialDeriv2DR 0 (fun y : Fin 2 → ℝ ↦ α * y 0) x = α := by
    have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ α * y 0)
        (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul α
    rw [partialDeriv2DR_apply, hd.fderiv]
    simp
  have hterm0 : partialDeriv2D 0 (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 0 j : ℝ) : ℂ) * partialDeriv2D j χ y) x =
      (α : ℂ) * partialDeriv2D 0 χ x +
        ((α * r : ℝ) : ℂ) * partialDeriv2D 0 (partialDeriv2D 0 χ) x := by
    rw [partialDeriv2D_congr_nhds' hterm0_nhds,
      partialDeriv2D_mul_ofReal_left (hy0_d.const_mul α) (hpd_diff 0), hpd0_c]
  have hterm1_nhds : (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 1 j : ℝ) : ℂ) * partialDeriv2D j χ y) =ᶠ[nhds x]
      fun y ↦ (((α * y 0)⁻¹ : ℝ) : ℂ) * partialDeriv2D 1 χ y := by
    filter_upwards [hmem] with y (hy : 0 < y 0)
    rw [coneCoordMetric_sqrt_det hα.le hy.le]
    simp only [Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hy.ne', Fin.reduceEq,
      ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_add]
    have hαyC : (α : ℂ) * (y 0 : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') (Complex.ofReal_ne_zero.mpr hy.ne')
    push_cast
    field_simp [hαyC]
  have hpd1_inv : partialDeriv2DR 1 (fun y : Fin 2 → ℝ ↦ (α * y 0)⁻¹) x = 0 := by
    have h0d : HasFDerivAt (fun y : Fin 2 → ℝ ↦ α * y 0)
        (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul α
    have hinvd := (hasFDerivAt_inv (mul_ne_zero hα.ne' hr0)).comp x h0d
    have hfn : (fun y : Fin 2 → ℝ ↦ (α * y 0)⁻¹) = (fun t : ℝ ↦ t⁻¹) ∘ fun y ↦ α * y 0 := rfl
    rw [partialDeriv2DR_apply, hfn, hinvd.fderiv]
    simp
  have hterm1 : partialDeriv2D 1 (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 1 j : ℝ) : ℂ) * partialDeriv2D j χ y) x =
      (((α * r)⁻¹ : ℝ) : ℂ) * partialDeriv2D 1 (partialDeriv2D 1 χ) x := by
    rw [partialDeriv2D_congr_nhds' hterm1_nhds,
      partialDeriv2D_mul_ofReal_left hinv_y0_d (hpd_diff 1), hpd1_inv]
    simp only [Complex.ofReal_zero, zero_mul, zero_add]
    rfl
  have hgauge0_zero : (fun y : Fin 2 → ℝ ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 0 j : ℝ) : ℂ) *
        (abCovariantPotential φ Q y j : ℂ)) = 0 := by
    ext y
    by_cases hy : y 0 = 0
    · simp [surfaceSqrtDet_apply, coneCoordMetric_det, hy]
    · simp [Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hy, abCovariantPotential_apply]
  have hgauge1_nhds : (fun y : Fin 2 → ℝ ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 1 j : ℝ) : ℂ) *
        (abCovariantPotential φ Q y j : ℂ)) =ᶠ[nhds x]
      fun y ↦ (((-φ / Q) * (α * y 0)⁻¹ : ℝ) : ℂ) := by
    filter_upwards [hmem] with y (hy : 0 < y 0)
    rw [coneCoordMetric_sqrt_det hα.le hy.le]
    simp only [Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hy.ne',
      abCovariantPotential_apply, Fin.reduceEq, ↓reduceIte]
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hyC : (y 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hQC : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ
    push_cast
    field_simp [hαC, hyC, hQC]
    ring
  have hgauge1 : partialDeriv2D 1 (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 1 j : ℝ) : ℂ) *
        (abCovariantPotential φ Q y j : ℂ)) x = 0 := by
    have h0d : HasFDerivAt (fun y : Fin 2 → ℝ ↦ α * y 0)
        (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).const_mul α
    have hinvd := ((hasFDerivAt_inv (mul_ne_zero hα.ne' hr0)).comp x h0d).const_mul (-φ / Q)
    have hconst_d := Complex.ofRealCLM.hasFDerivAt.comp x hinvd
    have hfn : (fun y : Fin 2 → ℝ ↦ (((-φ / Q) * (α * y 0)⁻¹ : ℝ) : ℂ)) =
        Complex.ofRealCLM ∘ (fun y : Fin 2 → ℝ ↦
          (-φ / Q) * ((fun t : ℝ ↦ t⁻¹) ∘ fun y ↦ α * y 0) y) := rfl
    rw [partialDeriv2D_congr_nhds' hgauge1_nhds, partialDeriv2D_apply, hfn, hconst_d.fderiv]
    simp
  have hgauge0 : partialDeriv2D 0 (fun y ↦ (surfaceSqrtDet (coneCoordMetric α) y : ℂ) *
      ∑ j : Fin 2, (((coneCoordMetric α y)⁻¹ 0 j : ℝ) : ℂ) *
        (abCovariantPotential φ Q y j : ℂ)) x = 0 := by
    rw [partialDeriv2D_apply, hgauge0_zero]
    simp
  rw [surfaceHamOp_apply, surfaceKinMagBracket_apply, stationaryConeSchrodingerOp_apply]
  rw [Fin.sum_univ_two, hterm0, hterm1]
  rw [Fin.sum_univ_two, hgauge0, hgauge1, add_zero, mul_zero, zero_mul, add_zero]
  rw [hsqd_eq]
  simp only [Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hr0,
    abCovariantPotential_apply, Fin.reduceEq, ↓reduceIte, Complex.ofReal_zero, mul_zero,
    zero_mul, add_zero, zero_add, regularGeomPotential_apply]
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hQC : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hrC : (x 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  dsimp only [r]
  change _ = -(2 * (M : ℂ))⁻¹ *
    (partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 χ y) x +
      (x 0 : ℂ)⁻¹ * partialDeriv2D 0 χ x +
      ((α * (x 0 : ℂ)) ^ 2)⁻¹ *
        (partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 χ y) x +
          2 * Complex.I * (φ : ℂ) * partialDeriv2D 1 χ x - (φ : ℂ) ^ 2 * χ x) +
      ((1 - α ^ 2 : ℝ) : ℂ) / (4 * (α * (x 0 : ℂ)) ^ 2) * χ x)
  push_cast
  field_simp [hMC, hQC, hαC, hrC]
  ring

/-! ## Section 2: Velocity Operator Commutator & Erratum 2b (`:285-296`) -/

/-- Electromagnetic field-strength tensor with upper indices:
`F^{ij} = ∑_{l, m} g^{il} g^{jm} (∂_l A_m - ∂_m A_l)`. -/
def fieldStrengthUpper (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, ∑ m : Fin 2, (g x)⁻¹ i l * (g x)⁻¹ j m *
    (partialDeriv2DR l (fun y ↦ A y m) x - partialDeriv2DR m (fun y ↦ A y l) x)

theorem fieldStrengthUpper_def : fieldStrengthUpper = fun g A x i j ↦
    ∑ l : Fin 2, ∑ m : Fin 2, (g x)⁻¹ i l * (g x)⁻¹ j m *
      (partialDeriv2DR l (fun y ↦ A y m) x - partialDeriv2DR m (fun y ↦ A y l) x) := by
  funext g A x i j; rw [fieldStrengthUpper]

@[simp] theorem fieldStrengthUpper_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    fieldStrengthUpper g A x i j =
      ∑ l : Fin 2, ∑ m : Fin 2, (g x)⁻¹ i l * (g x)⁻¹ j m *
        (partialDeriv2DR l (fun y ↦ A y m) x - partialDeriv2DR m (fun y ↦ A y l) x) := by
  rw [fieldStrengthUpper]

/-- Covariant antisymmetric derivative `∇^i A^j - ∇^j A^i = g^{il} ∂_l A^j + g^{il} Γ^j_{ml} A^m
- (i ↔ j)` from `:286-290`. -/
def covariantDerivVecAntisym (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  ∑ l : Fin 2, (g x)⁻¹ i l *
      (partialDeriv2DR l (fun y ↦ contravariantVec g A y j) x +
        ∑ m : Fin 2, coordChristoffelSecond g x j m l * contravariantVec g A x m) -
    ∑ l : Fin 2, (g x)⁻¹ j l *
      (partialDeriv2DR l (fun y ↦ contravariantVec g A y i) x +
        ∑ m : Fin 2, coordChristoffelSecond g x i m l * contravariantVec g A x m)

theorem covariantDerivVecAntisym_def : covariantDerivVecAntisym = fun g A x i j ↦
    ∑ l : Fin 2, (g x)⁻¹ i l *
        (partialDeriv2DR l (fun y ↦ contravariantVec g A y j) x +
          ∑ m : Fin 2, coordChristoffelSecond g x j m l * contravariantVec g A x m) -
      ∑ l : Fin 2, (g x)⁻¹ j l *
        (partialDeriv2DR l (fun y ↦ contravariantVec g A y i) x +
          ∑ m : Fin 2, coordChristoffelSecond g x i m l * contravariantVec g A x m) := by
  funext g A x i j; rw [covariantDerivVecAntisym]

@[simp] theorem covariantDerivVecAntisym_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    covariantDerivVecAntisym g A x i j =
      ∑ l : Fin 2, (g x)⁻¹ i l *
          (partialDeriv2DR l (fun y ↦ contravariantVec g A y j) x +
            ∑ m : Fin 2, coordChristoffelSecond g x j m l * contravariantVec g A x m) -
        ∑ l : Fin 2, (g x)⁻¹ j l *
          (partialDeriv2DR l (fun y ↦ contravariantVec g A y i) x +
            ∑ m : Fin 2, coordChristoffelSecond g x i m l * contravariantVec g A x m) := by
  rw [covariantDerivVecAntisym]

/-- Literal printed commutator expression `:292`:
`(i Q / M²) (F^{ij} + g^{il} Γ^j_{ml} A^m - g^{jl} Γ^i_{ml} A^m)`. -/
def velCommutatorPrinted (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (i j : Fin 2)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (Complex.I * (Q : ℂ) / (M : ℂ) ^ 2) *
    ((fieldStrengthUpper g A x i j +
      ∑ l : Fin 2, (g x)⁻¹ i l * ∑ m : Fin 2,
        coordChristoffelSecond g x j m l * contravariantVec g A x m -
      ∑ l : Fin 2, (g x)⁻¹ j l * ∑ m : Fin 2,
        coordChristoffelSecond g x i m l * contravariantVec g A x m : ℝ) : ℂ) * ψ x

theorem velCommutatorPrinted_def : velCommutatorPrinted =
    fun (M Q : ℝ) g A i j (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) ↦
    (Complex.I * (Q : ℂ) / (M : ℂ) ^ 2) *
      ((fieldStrengthUpper g A x i j +
        ∑ l : Fin 2, (g x)⁻¹ i l * ∑ m : Fin 2,
          coordChristoffelSecond g x j m l * contravariantVec g A x m -
        ∑ l : Fin 2, (g x)⁻¹ j l * ∑ m : Fin 2,
          coordChristoffelSecond g x i m l * contravariantVec g A x m : ℝ) : ℂ) * ψ x := by
  funext M Q g A i j ψ x; rw [velCommutatorPrinted]

private lemma partialDeriv2D_comm' {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 2) :
    partialDeriv2D i (fun y ↦ partialDeriv2D j f y) x =
      partialDeriv2D j (fun y ↦ partialDeriv2D i f y) x := by
  have hsymm := (hf.isSymmSndFDerivAt (by simp)).eq
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : ∀ k : Fin 2, fderiv ℝ (fun y ↦ partialDeriv2D k f y) x =
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1) :
        ((Fin 2 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ).comp (fderiv ℝ (fderiv ℝ f) x) := by
    intro k
    have hd : HasFDerivAt (fun y ↦ fderiv ℝ f y (Pi.single k 1))
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1) :
          ((Fin 2 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single k 1) :
        ((Fin 2 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ).hasFDerivAt.comp x hfd.hasFDerivAt
    have hfn : (fun y ↦ partialDeriv2D k f y) = fun y ↦ fderiv ℝ f y (Pi.single k 1) := by
      ext y; exact partialDeriv2D_apply k f y
    rw [hfn, hd.fderiv]
  rw [partialDeriv2D_apply, partialDeriv2D_apply, hclm j, hclm i]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hsymm (Pi.single i 1) (Pi.single j 1)

private lemma differentiableAt_matInv_entry' {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hdet : (g x).det ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ i j) x := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (g y).det) x := by
    simp_rw [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hadj : ∀ y, (g y)⁻¹ i j = (g y).det⁻¹ * (g y).adjugate i j := fun y ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hadj]
  refine (hdet_diff.inv hdet).mul ?_
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using hg 1 1
  · simpa [Matrix.adjugate_fin_two] using (hg 0 1).neg
  · simpa [Matrix.adjugate_fin_two] using (hg 1 0).neg
  · simpa [Matrix.adjugate_fin_two] using hg 0 0

private lemma partialDeriv2DR_mul {c d : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) (i : Fin 2) :
    partialDeriv2DR i (fun y ↦ c y * d y) x =
      partialDeriv2DR i c x * d x + c x * partialDeriv2DR i d x := by
  have hm := hc.hasFDerivAt.mul hd.hasFDerivAt
  have hfn : (fun y ↦ c y * d y) = c * d := rfl
  rw [partialDeriv2DR_apply, hfn, hm.fderiv]
  simp [partialDeriv2DR_apply]
  ring

private lemma partialDeriv2DR_add {c d : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) (i : Fin 2) :
    partialDeriv2DR i (fun y ↦ c y + d y) x =
      partialDeriv2DR i c x + partialDeriv2DR i d x := by
  have hfn : (fun y ↦ c y + d y) = c + d := rfl
  rw [partialDeriv2DR_apply, hfn, (hc.hasFDerivAt.add hd.hasFDerivAt).fderiv]
  simp [partialDeriv2DR_apply]

private lemma partialDeriv2D_sum_two {f : Fin 2 → (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hf : ∀ k : Fin 2, DifferentiableAt ℝ (f k) x) (i : Fin 2) :
    partialDeriv2D i (fun y ↦ ∑ k : Fin 2, f k y) x =
      ∑ k : Fin 2, partialDeriv2D i (f k) x := by
  have hsum : (fun y ↦ ∑ k : Fin 2, f k y) = f 0 + f 1 := by
    ext y; exact Fin.sum_univ_two (fun k ↦ f k y)
  have hd := (hf 0).hasFDerivAt.add (hf 1).hasFDerivAt
  rw [partialDeriv2D_apply, hsum, hd.fderiv]
  simp [partialDeriv2D_apply]

private lemma partialDeriv2D_const_mul {c : ℂ} {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv2D i (fun y ↦ c * f y) x = c * partialDeriv2D i f x := by
  rw [partialDeriv2D_apply, (hf.hasFDerivAt.const_mul c).fderiv]
  simp [partialDeriv2D_apply]

/-- Exact commutator `[p̂^i, p̂^j] ψ` for the coordinate momentum operator `momOp`. -/
theorem momOp_commutator {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {ψ : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hdet : (g x).det ≠ 0) (hψ : ContDiffAt ℝ 2 ψ x) (i j : Fin 2) :
    momOp g i (momOp g j ψ) x - momOp g j (momOp g i ψ) x =
      -∑ k : Fin 2, (∑ l : Fin 2,
        ((g x)⁻¹ i l * partialDeriv2DR l (fun y ↦ (g y)⁻¹ j k) x -
          (g x)⁻¹ j l * partialDeriv2DR l (fun y ↦ (g y)⁻¹ i k) x : ℝ) : ℂ) *
        partialDeriv2D k ψ x := by
  have hfd_ψ : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpd_diff : ∀ k : Fin 2, DifferentiableAt ℝ (partialDeriv2D k ψ) x := fun k ↦ by
    have hfn : partialDeriv2D k ψ = fun y ↦ fderiv ℝ ψ y (Pi.single k 1) := by
      ext y; exact partialDeriv2D_apply k ψ y
    rw [hfn]
    exact hfd_ψ.clm_apply (differentiableAt_const (Pi.single k 1))
  have hginv_d : ∀ a b, DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ a b) x :=
    differentiableAt_matInv_entry' hg hdet
  have hterm_d : ∀ a k : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (((g y)⁻¹ a k : ℝ) : ℂ) * partialDeriv2D k ψ y) x :=
    fun a k ↦ (Complex.ofRealCLM.differentiableAt.comp x (hginv_d a k)).mul (hpd_diff k)
  have hstep : ∀ a b : Fin 2,
      momOp g a (momOp g b ψ) x =
        -∑ l : Fin 2, (((g x)⁻¹ a l : ℝ) : ℂ) * ∑ k : Fin 2,
          ((partialDeriv2DR l (fun y ↦ (g y)⁻¹ b k) x : ℂ) * partialDeriv2D k ψ x +
            (((g x)⁻¹ b k : ℝ) : ℂ) * partialDeriv2D l (partialDeriv2D k ψ) x) := by
    intro a b
    rw [momOp_apply]
    have hlhs : ∀ l : Fin 2, partialDeriv2D l (momOp g b ψ) x =
        -Complex.I * ∑ k : Fin 2,
          ((partialDeriv2DR l (fun y ↦ (g y)⁻¹ b k) x : ℂ) * partialDeriv2D k ψ x +
            (((g x)⁻¹ b k : ℝ) : ℂ) * partialDeriv2D l (partialDeriv2D k ψ) x) := by
      intro l
      have hfn : momOp g b ψ = fun y ↦
          -Complex.I * ∑ k : Fin 2, (((g y)⁻¹ b k : ℝ) : ℂ) * partialDeriv2D k ψ y := by
        ext y; exact momOp_apply g b ψ y
      have hsum_d : DifferentiableAt ℝ
          (fun y ↦ ∑ k : Fin 2, (((g y)⁻¹ b k : ℝ) : ℂ) * partialDeriv2D k ψ y) x := by
        have hs : (fun y ↦ ∑ k : Fin 2, (((g y)⁻¹ b k : ℝ) : ℂ) * partialDeriv2D k ψ y) =
            fun y ↦ (((g y)⁻¹ b 0 : ℝ) : ℂ) * partialDeriv2D 0 ψ y +
              (((g y)⁻¹ b 1 : ℝ) : ℂ) * partialDeriv2D 1 ψ y := by
          ext y; exact Fin.sum_univ_two _
        rw [hs]
        exact (hterm_d b 0).add (hterm_d b 1)
      rw [hfn, partialDeriv2D_const_mul hsum_d, partialDeriv2D_sum_two (hterm_d b)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact partialDeriv2D_mul_ofReal_left (hginv_d b k) (hpd_diff k)
    have hII : ∀ c0 c1 s0 s1 : ℂ,
        -Complex.I * (c0 * (-Complex.I * s0) + c1 * (-Complex.I * s1)) =
          -(c0 * s0 + c1 * s1) := fun c0 c1 s0 s1 ↦ by
      calc -Complex.I * (c0 * (-Complex.I * s0) + c1 * (-Complex.I * s1))
          = (Complex.I * Complex.I) * (c0 * s0 + c1 * s1) := by ring
        _ = -(c0 * s0 + c1 * s1) := by rw [Complex.I_mul_I]; ring
    rw [Fin.sum_univ_two, hlhs 0, hlhs 1]
    simp only [Fin.sum_univ_two]
    rw [hII]
  rw [hstep i j, hstep j i]
  have h2_comm : ∀ l k : Fin 2,
      partialDeriv2D l (partialDeriv2D k ψ) x = partialDeriv2D k (partialDeriv2D l ψ) x :=
    fun l k ↦ partialDeriv2D_comm' hψ l k
  simp only [Fin.sum_univ_two, h2_comm 1 0]
  push_cast
  ring

/-- Exact commutator `[v̂^i, v̂^j] ψ` for the coordinate velocity operator `velOp`, retaining both
the `[p̂^i, p̂^j] / M²` operator commutator and `(i Q / M²)(g^{il} ∂_l A^j - g^{jl} ∂_l A^i) ψ`. -/
theorem velOp_commutator (M Q : ℝ) {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {A : (Fin 2 → ℝ) → Fin 2 → ℝ} {ψ : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hdet : (g x).det ≠ 0) (hA : ∀ k, DifferentiableAt ℝ (fun y ↦ A y k) x)
    (hψ : ContDiffAt ℝ 2 ψ x) (i j : Fin 2) :
    velOp M Q g A i (velOp M Q g A j ψ) x - velOp M Q g A j (velOp M Q g A i ψ) x =
      (M : ℂ)⁻¹ ^ 2 * (momOp g i (momOp g j ψ) x - momOp g j (momOp g i ψ) x) +
        (Complex.I * (Q : ℂ) / (M : ℂ) ^ 2) *
          ((∑ l : Fin 2,
            ((g x)⁻¹ i l * partialDeriv2DR l (fun y ↦ contravariantVec g A y j) x -
              (g x)⁻¹ j l * partialDeriv2DR l (fun y ↦ contravariantVec g A y i) x) : ℝ) : ℂ) *
            ψ x := by
  have hginv_d : ∀ a b, DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ a b) x :=
    differentiableAt_matInv_entry' hg hdet
  have hAup_d : ∀ a : Fin 2, DifferentiableAt ℝ (fun y ↦ contravariantVec g A y a) x := fun a ↦ by
    have hfn : (fun y ↦ contravariantVec g A y a) =
        fun y ↦ (g y)⁻¹ a 0 * A y 0 + (g y)⁻¹ a 1 * A y 1 := by
      ext y; simp [contravariantVec_apply, Fin.sum_univ_two]
    rw [hfn]
    exact ((hginv_d a 0).mul (hA 0)).add ((hginv_d a 1).mul (hA 1))
  have hfd_ψ : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpd_diff : ∀ k : Fin 2, DifferentiableAt ℝ (partialDeriv2D k ψ) x := fun k ↦ by
    have hfn : partialDeriv2D k ψ = fun y ↦ fderiv ℝ ψ y (Pi.single k 1) := by
      ext y; exact partialDeriv2D_apply k ψ y
    rw [hfn]
    exact hfd_ψ.clm_apply (differentiableAt_const (Pi.single k 1))
  have hterm_d : ∀ a k : Fin 2,
      DifferentiableAt ℝ (fun y ↦ (((g y)⁻¹ a k : ℝ) : ℂ) * partialDeriv2D k ψ y) x :=
    fun a k ↦ (Complex.ofRealCLM.differentiableAt.comp x (hginv_d a k)).mul (hpd_diff k)
  have hmom_d : ∀ a : Fin 2, DifferentiableAt ℝ (momOp g a ψ) x := fun a ↦ by
    have hfn : momOp g a ψ = fun y ↦
        -Complex.I * ((((g y)⁻¹ a 0 : ℝ) : ℂ) * partialDeriv2D 0 ψ y +
          (((g y)⁻¹ a 1 : ℝ) : ℂ) * partialDeriv2D 1 ψ y) := by
      ext y; simp [momOp_apply, Fin.sum_univ_two]
    rw [hfn]
    exact ((hterm_d a 0).add (hterm_d a 1)).const_mul _
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hvel_expand : ∀ a b : Fin 2,
      velOp M Q g A a (velOp M Q g A b ψ) x =
        (M : ℂ)⁻¹ ^ 2 * momOp g a (momOp g b ψ) x -
          (M : ℂ)⁻¹ ^ 2 * (Q : ℂ) * ((contravariantVec g A x a : ℂ) * momOp g b ψ x +
            (contravariantVec g A x b : ℂ) * momOp g a ψ x) +
          (Complex.I * (Q : ℂ) / (M : ℂ) ^ 2) *
            ((∑ l : Fin 2, (g x)⁻¹ a l *
              partialDeriv2DR l (fun y ↦ contravariantVec g A y b) x : ℝ) : ℂ) * ψ x +
          ((Q : ℂ) ^ 2 / (M : ℂ) ^ 2) *
            (contravariantVec g A x a : ℂ) * (contravariantVec g A x b : ℂ) * ψ x := by
    intro a b
    have hfn : velOp M Q g A b ψ = fun y ↦
        (M : ℂ)⁻¹ * momOp g b ψ y -
          ((M : ℂ)⁻¹ * (Q : ℂ)) * ((contravariantVec g A y b : ℂ) * ψ y) := by
      ext y; rw [velOp_apply]; ring
    have hAψ_d : DifferentiableAt ℝ (fun y ↦ (contravariantVec g A y b : ℂ) * ψ y) x :=
      (Complex.ofRealCLM.differentiableAt.comp x (hAup_d b)).mul hψ1
    have hpart : ∀ l : Fin 2, partialDeriv2D l (velOp M Q g A b ψ) x =
        (M : ℂ)⁻¹ * partialDeriv2D l (momOp g b ψ) x -
          ((M : ℂ)⁻¹ * (Q : ℂ)) *
            ((partialDeriv2DR l (fun y ↦ contravariantVec g A y b) x : ℂ) * ψ x +
              (contravariantVec g A x b : ℂ) * partialDeriv2D l ψ x) := fun l ↦ by
      rw [hfn]
      have hd1 : DifferentiableAt ℝ (fun y ↦ (M : ℂ)⁻¹ * momOp g b ψ y) x :=
        (hmom_d b).const_mul _
      have hd2 : DifferentiableAt ℝ
          (fun y ↦ ((M : ℂ)⁻¹ * (Q : ℂ)) * ((contravariantVec g A y b : ℂ) * ψ y)) x :=
        hAψ_d.const_mul _
      have hfn_sub : (fun y ↦ (M : ℂ)⁻¹ * momOp g b ψ y -
            ((M : ℂ)⁻¹ * (Q : ℂ)) * ((contravariantVec g A y b : ℂ) * ψ y)) =
          (fun y ↦ (M : ℂ)⁻¹ * momOp g b ψ y) -
            (fun y ↦ ((M : ℂ)⁻¹ * (Q : ℂ)) * ((contravariantVec g A y b : ℂ) * ψ y)) := rfl
      rw [partialDeriv2D_apply, hfn_sub, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv]
      simp only [sub_apply]
      rw [← partialDeriv2D_apply, ← partialDeriv2D_apply,
        partialDeriv2D_const_mul (hmom_d b), partialDeriv2D_const_mul hAψ_d,
        partialDeriv2D_mul_ofReal_left (hAup_d b) hψ1]
    rw [velOp_apply, momOp_apply]
    simp_rw [hpart]
    rw [velOp_apply]
    have hm1 : momOp g a (momOp g b ψ) x = -Complex.I * ∑ l : Fin 2,
        (((g x)⁻¹ a l : ℝ) : ℂ) * partialDeriv2D l (momOp g b ψ) x := momOp_apply _ _ _ _
    have hm2 : momOp g a ψ x = -Complex.I * ∑ l : Fin 2,
        (((g x)⁻¹ a l : ℝ) : ℂ) * partialDeriv2D l ψ x := momOp_apply _ _ _ _
    rw [hm1, hm2]
    simp only [Fin.sum_univ_two]
    push_cast
    ring
  rw [hvel_expand i j, hvel_expand j i]
  simp only [Fin.sum_univ_two]
  push_cast
  ring

private lemma matInv_mul_eq_delta {g : Matrix (Fin 2) (Fin 2) ℝ} (hdet : g.det ≠ 0)
    (a b : Fin 2) :
    ∑ c : Fin 2, g⁻¹ a c * g c b = if a = b then 1 else 0 := by
  have h : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hdet.isUnit
  have hab := congrFun (congrFun h a) b
  simpa [Matrix.mul_apply, Matrix.one_apply] using hab

private lemma partialDeriv2DR_matInv_eq {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hdet : (g x).det ≠ 0) (l a b : Fin 2) :
    partialDeriv2DR l (fun y ↦ (g y)⁻¹ a b) x =
      -∑ p : Fin 2, ∑ q : Fin 2,
        (g x)⁻¹ a p * partialDeriv2DR l (fun y ↦ g y p q) x * (g x)⁻¹ q b := by
  have hginv : ∀ r s, DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ r s) x :=
    differentiableAt_matInv_entry' hg hdet
  have hzero_b : ∀ q : Fin 2,
      (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 q +
          (g x)⁻¹ a 0 * partialDeriv2DR l (fun y ↦ g y 0 q) x) +
        (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 q +
          (g x)⁻¹ a 1 * partialDeriv2DR l (fun y ↦ g y 1 q) x) = 0 := fun q ↦ by
    have hprod_q : (fun y : Fin 2 → ℝ ↦ (g y)⁻¹ a 0 * g y 0 q + (g y)⁻¹ a 1 * g y 1 q)
        =ᶠ[nhds x] fun _ ↦ (if a = q then 1 else 0) := by
      have hcont : ContinuousAt (fun y ↦ (g y).det) x := by
        simp_rw [Matrix.det_fin_two]
        exact (((hg 0 0).continuousAt.mul (hg 1 1).continuousAt).sub
          ((hg 0 1).continuousAt.mul (hg 1 0).continuousAt))
      filter_upwards [hcont.eventually_ne hdet] with y hy
      simpa [Fin.sum_univ_two] using matInv_mul_eq_delta hy a q
    have hdq : partialDeriv2DR l
        (fun y : Fin 2 → ℝ ↦ (g y)⁻¹ a 0 * g y 0 q + (g y)⁻¹ a 1 * g y 1 q) x = 0 := by
      rw [partialDeriv2DR_apply, hprod_q.fderiv_eq]; simp
    have hadd := partialDeriv2DR_add
      (c := fun y : Fin 2 → ℝ ↦ (g y)⁻¹ a 0 * g y 0 q)
      (d := fun y : Fin 2 → ℝ ↦ (g y)⁻¹ a 1 * g y 1 q)
      ((hginv a 0).mul (hg 0 q)) ((hginv a 1).mul (hg 1 q)) l
    have hm0 := partialDeriv2DR_mul (c := fun y ↦ (g y)⁻¹ a 0) (d := fun y ↦ g y 0 q)
      (hginv a 0) (hg 0 q) l
    have hm1 := partialDeriv2DR_mul (c := fun y ↦ (g y)⁻¹ a 1) (d := fun y ↦ g y 1 q)
      (hginv a 1) (hg 1 q) l
    rw [hadd, hm0, hm1] at hdq
    exact hdq
  have hcomb :
      ((partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 0 +
          (g x)⁻¹ a 0 * partialDeriv2DR l (fun y ↦ g y 0 0) x) +
        (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 0 +
          (g x)⁻¹ a 1 * partialDeriv2DR l (fun y ↦ g y 1 0) x)) * (g x)⁻¹ 0 b +
      ((partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 1 +
          (g x)⁻¹ a 0 * partialDeriv2DR l (fun y ↦ g y 0 1) x) +
        (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 1 +
          (g x)⁻¹ a 1 * partialDeriv2DR l (fun y ↦ g y 1 1) x)) * (g x)⁻¹ 1 b = 0 := by
    rw [hzero_b 0, hzero_b 1, zero_mul, zero_mul, add_zero]
  have hid1 :
      (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 0 +
          partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 0) * (g x)⁻¹ 0 b +
        (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 1 +
          partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 1) * (g x)⁻¹ 1 b =
        partialDeriv2DR l (fun y ↦ (g y)⁻¹ a b) x := by
    have hmulR : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hdet.isUnit
    have h00 := congrFun (congrFun hmulR 0) b
    have h10 := congrFun (congrFun hmulR 1) b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h00 h10
    rcases (by fin_cases b <;> [left; right] <;> rfl : b = 0 ∨ b = 1) with rfl | rfl
    · simp only [Fin.reduceEq, ↓reduceIte] at h00 h10
      calc (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 0 +
              partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 0) * (g x)⁻¹ 0 0 +
            (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 1 +
              partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 1) * (g x)⁻¹ 1 0
          = partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x *
              (g x 0 0 * (g x)⁻¹ 0 0 + g x 0 1 * (g x)⁻¹ 1 0) +
            partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x *
              (g x 1 0 * (g x)⁻¹ 0 0 + g x 1 1 * (g x)⁻¹ 1 0) := by ring
        _ = partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * 1 +
            partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * 0 := by rw [h00, h10]
        _ = partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x := by ring
    · simp only [Fin.reduceEq, ↓reduceIte] at h00 h10
      calc (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 0 +
              partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 0) * (g x)⁻¹ 0 1 +
            (partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * g x 0 1 +
              partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * g x 1 1) * (g x)⁻¹ 1 1
          = partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x *
              (g x 0 0 * (g x)⁻¹ 0 1 + g x 0 1 * (g x)⁻¹ 1 1) +
            partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x *
              (g x 1 0 * (g x)⁻¹ 0 1 + g x 1 1 * (g x)⁻¹ 1 1) := by ring
        _ = partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 0) x * 0 +
            partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x * 1 := by rw [h00, h10]
        _ = partialDeriv2DR l (fun y ↦ (g y)⁻¹ a 1) x := by ring
  simp only [Fin.sum_univ_two]
  linarith [hid1, hcomb]

/-- **Differential-geometric identity (`:288` → `F^{ij}`)**: for any symmetric invertible `C¹`
metric `g` and `C¹` potential `A`, the antisymmetrized covariant derivative
`∇^i A^j - ∇^j A^i` (`covariantDerivVecAntisym`) equals the field-strength tensor `F^{ij}`
without any residual Christoffel term. -/
theorem covariantDerivVecAntisym_eq_fieldStrengthUpper
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {A : (Fin 2 → ℝ) → Fin 2 → ℝ} {x : Fin 2 → ℝ}
    (hs : ∀ᶠ y in nhds x, (g y).IsSymm) (hdet : (g x).det ≠ 0)
    (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hA : ∀ k, DifferentiableAt ℝ (fun y ↦ A y k) x) (i j : Fin 2) :
    covariantDerivVecAntisym g A x i j = fieldStrengthUpper g A x i j := by
  have hsx : (g x).IsSymm := hs.self_of_nhds
  have hginv : ∀ a b, DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ a b) x :=
    differentiableAt_matInv_entry' hg hdet
  have hcont_diff : ∀ l k : Fin 2,
      partialDeriv2DR l (fun y ↦ contravariantVec g A y k) x =
        ∑ m : Fin 2, partialDeriv2DR l (fun y ↦ (g y)⁻¹ k m) x * A x m +
          ∑ m : Fin 2, (g x)⁻¹ k m * partialDeriv2DR l (fun y ↦ A y m) x := fun l k ↦ by
    have hfn : (fun y ↦ contravariantVec g A y k) =
        fun y ↦ (g y)⁻¹ k 0 * A y 0 + (g y)⁻¹ k 1 * A y 1 := by
      ext y; simp [contravariantVec_apply, Fin.sum_univ_two]
    have hadd := partialDeriv2DR_add
      (c := fun y : Fin 2 → ℝ ↦ (g y)⁻¹ k 0 * A y 0)
      (d := fun y : Fin 2 → ℝ ↦ (g y)⁻¹ k 1 * A y 1)
      ((hginv k 0).mul (hA 0)) ((hginv k 1).mul (hA 1)) l
    have hm0 := partialDeriv2DR_mul (c := fun y ↦ (g y)⁻¹ k 0) (d := fun y ↦ A y 0)
      (hginv k 0) (hA 0) l
    have hm1 := partialDeriv2DR_mul (c := fun y ↦ (g y)⁻¹ k 1) (d := fun y ↦ A y 1)
      (hginv k 1) (hA 1) l
    rw [hfn, hadd, hm0, hm1, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  rw [covariantDerivVecAntisym_apply, fieldStrengthUpper_apply]
  simp_rw [hcont_diff, partialDeriv2DR_matInv_eq hg hdet,
    coordChristoffelSecond_formula hsx hdet hg, contravariantVec_apply]
  have hinv_symm : (g x)⁻¹ 1 0 = (g x)⁻¹ 0 1 := by
    have htr : ((g x)⁻¹).transpose = (g x)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsx]
    exact congrFun (congrFun htr 0) 1
  have hpd_symm : ∀ l : Fin 2, partialDeriv2DR l (fun y ↦ g y 1 0) x =
      partialDeriv2DR l (fun y ↦ g y 0 1) x := fun l ↦ by
    have hev : (fun y ↦ g y 1 0) =ᶠ[nhds x] fun y ↦ g y 0 1 :=
      hs.mono fun y hy ↦ (congrFun (congrFun hy 0) 1 : g y 1 0 = g y 0 1)
    rw [partialDeriv2DR_apply, partialDeriv2DR_apply, hev.fderiv_eq]
  simp only [Fin.sum_univ_two, hinv_symm, hpd_symm 0, hpd_symm 1]
  fin_cases i <;> fin_cases j <;> ring

/-- **Erratum 2b**: on `coneCoordMetric α` (`α > 0`, `r > 0`),
(1) with `ψ(r, θ) = exp(i θ)` and `A = 0`, the true velocity commutator `[v̂^0, v̂^1] ψ` is nonzero
    whereas `F^{01}` (`:286`) and `velCommutatorPrinted` (`:292`) both vanish;
(2) with `A = abCovariantPotential φ Q` (`φ ≠ 0`), `F^{01} = 0` (`:286`) and
    `covariantDerivVecAntisym = 0`, whereas `velCommutatorPrinted` (`:292`) is nonzero due to
    double-counting the Christoffel symbols. -/
theorem erratum_line286_292_commutator {M Q α φ : ℝ} (hM : M ≠ 0) (hQ : Q ≠ 0)
    (hα : 0 < α) (hφ : φ ≠ 0) {x : Fin 2 → ℝ} (hx : 0 < x 0) :
    let ψ : (Fin 2 → ℝ) → ℂ := fun y ↦ Complex.exp (Complex.I * (y 1 : ℂ))
    velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 0
        (velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 1 ψ) x -
      velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 1
        (velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 0 ψ) x ≠ 0 ∧
    fieldStrengthUpper (coneCoordMetric α) (fun _ _ ↦ 0) x 0 1 = 0 ∧
    fieldStrengthUpper (coneCoordMetric α) (abCovariantPotential φ Q) x 0 1 = 0 ∧
    covariantDerivVecAntisym (coneCoordMetric α) (abCovariantPotential φ Q) x 0 1 = 0 ∧
    velCommutatorPrinted M Q (coneCoordMetric α) (abCovariantPotential φ Q) 0 1 ψ x ≠ 0 := by
  intro ψ
  have hdet : (coneCoordMetric α x).det ≠ 0 := by
    rw [coneCoordMetric_det]
    exact pow_ne_zero 2 (mul_ne_zero hα.ne' hx.ne')
  have hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ coneCoordMetric α y a b) x := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp only [coneCoordMetric_apply, ↓reduceIte, Fin.isValue]
    · exact differentiableAt_const 1
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact ((differentiableAt_const α).mul (differentiableAt_apply 0 x)).pow 2
  have hψ_fd := fun y : Fin 2 → ℝ ↦
    (Complex.hasDerivAt_exp (Complex.I * (y 1 : ℂ))).comp_hasFDerivAt y
      ((Complex.ofRealCLM.hasFDerivAt.comp y
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) y)).const_mul Complex.I)
  have hψ_c2 : ContDiffAt ℝ 2 ψ x := by
    have hc : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ ↦ Complex.I * (y 1 : ℂ)) :=
      contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff)
    exact (hc.cexp.contDiffAt (x := x)).of_le (by simp)
  have hpdψ1 : partialDeriv2D 1 ψ x = Complex.I * ψ x := by
    have hfnψ : ψ = (Complex.exp ∘ fun z : Fin 2 → ℝ ↦
        Complex.I * (Complex.ofRealCLM ∘ fun w : Fin 2 → ℝ ↦ w 1) z) := rfl
    rw [partialDeriv2D_apply, hfnψ, (hψ_fd x).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, Complex.ofRealCLM_apply,
      Complex.ofReal_one, Function.comp_apply]
    ring
  have hmem : {y : Fin 2 → ℝ | 0 < y 0} ∈ nhds x :=
    (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hx
  have hpd_inv0 : ∀ k : Fin 2, partialDeriv2DR 0 (fun y ↦ (coneCoordMetric α y)⁻¹ 0 k) x = 0 := by
    intro k
    have hnh : (fun y : Fin 2 → ℝ ↦ (coneCoordMetric α y)⁻¹ 0 k) =ᶠ[nhds x]
        fun _ ↦ if k = 0 then 1 else 0 := by
      filter_upwards [hmem] with y (hy : 0 < y 0)
      rw [coneCoordMetric_inv_apply hα.ne' hy.ne']
      fin_cases k <;> simp
    rw [partialDeriv2DR_apply, hnh.fderiv_eq]; simp
  have hpd_inv10 : partialDeriv2DR 1 (fun y ↦ (coneCoordMetric α y)⁻¹ 0 0) x = 0 := by
    have hnh : (fun y : Fin 2 → ℝ ↦ (coneCoordMetric α y)⁻¹ 0 0) =ᶠ[nhds x] fun _ ↦ 1 := by
      filter_upwards [hmem] with y (hy : 0 < y 0)
      simp [coneCoordMetric_inv_apply hα.ne' hy.ne']
    rw [partialDeriv2DR_apply, hnh.fderiv_eq]; simp
  have hpd_inv11_1 : partialDeriv2DR 1 (fun y ↦ (coneCoordMetric α y)⁻¹ 0 1) x = 0 := by
    have hnh : (fun y : Fin 2 → ℝ ↦ (coneCoordMetric α y)⁻¹ 0 1) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [hmem] with y (hy : 0 < y 0)
      simp [coneCoordMetric_inv_apply hα.ne' hy.ne']
    rw [partialDeriv2DR_apply, hnh.fderiv_eq]; simp
  have hpd_inv1_0 : partialDeriv2DR 0 (fun y ↦ (coneCoordMetric α y)⁻¹ 1 0) x = 0 := by
    have hnh : (fun y : Fin 2 → ℝ ↦ (coneCoordMetric α y)⁻¹ 1 0) =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [hmem] with y (hy : 0 < y 0)
      simp [coneCoordMetric_inv_apply hα.ne' hy.ne']
    rw [partialDeriv2DR_apply, hnh.fderiv_eq]; simp
  have hpd_inv1_1 : partialDeriv2DR 0 (fun y ↦ (coneCoordMetric α y)⁻¹ 1 1) x =
      -2 / (α ^ 2 * x 0 ^ 3) := by
    have hnh : (fun y : Fin 2 → ℝ ↦ (coneCoordMetric α y)⁻¹ 1 1) =ᶠ[nhds x]
        fun y ↦ ((α * y 0) ^ 2)⁻¹ := by
      filter_upwards [hmem] with y (hy : 0 < y 0)
      simp [coneCoordMetric_inv_apply hα.ne' hy.ne']
    have hsq := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) x).const_mul
      α).pow 2
    have hinv := (hasFDerivAt_inv (pow_ne_zero 2 (mul_ne_zero hα.ne' hx.ne'))).comp x hsq
    have hfn : (fun y : Fin 2 → ℝ ↦ ((α * y 0) ^ 2)⁻¹) =
        (fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 2 → ℝ ↦ (α * y 0) ^ 2 := rfl
    rw [partialDeriv2DR_apply, hnh.fderiv_eq, hfn, hinv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    norm_num
    field_simp [hα.ne', hx.ne']
  have hpart1 : velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 0
      (velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 1 ψ) x -
      velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 1
        (velOp M Q (coneCoordMetric α) (fun _ _ ↦ 0) 0 ψ) x ≠ 0 := by
    rw [velOp_commutator M Q hg hdet (fun _ ↦ differentiableAt_const 0) hψ_c2 0 1,
      momOp_commutator hg hdet hψ_c2 0 1]
    have hA0 : ∀ l k : Fin 2, partialDeriv2DR l
        (fun y ↦ contravariantVec (coneCoordMetric α) (fun _ _ ↦ 0) y k) x = 0 := fun l k ↦ by
      have hz : (fun y ↦ contravariantVec (coneCoordMetric α) (fun _ _ ↦ 0) y k) = 0 := by
        ext y; simp [contravariantVec_apply]
      rw [partialDeriv2DR_apply, hz]; simp
    simp only [Fin.sum_univ_two, hA0, mul_zero, sub_self, Complex.ofReal_zero, zero_mul, add_zero,
      coneCoordMetric_inv_apply hα.ne' hx.ne', Fin.reduceEq, ↓reduceIte, one_mul,
      sub_zero, hpd_inv1_0, hpd_inv1_1, hpd_inv0, hpd_inv10, hpd_inv11_1, hpdψ1]
    have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hxC : (x 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hψne : ψ x ≠ 0 := Complex.exp_ne_zero _
    have hcalc : (M : ℂ)⁻¹ ^ 2 *
        -((-2 / (α ^ 2 * x 0 ^ 3) : ℝ) : ℂ) * (Complex.I * ψ x) =
        (2 * Complex.I * ψ x) / ((M : ℂ) ^ 2 * (α : ℂ) ^ 2 * (x 0 : ℂ) ^ 3) := by
      push_cast; ring
    have hsimp : (M : ℂ)⁻¹ ^ 2 *
        -(0 * (Complex.I * ψ x) +
          (((-2 / (α ^ 2 * x 0 ^ 3) : ℝ) : ℂ) - 0) * (Complex.I * ψ x)) ≠ 0 := by
      have hnum : (2 * Complex.I * ψ x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hψne
      have hden : ((M : ℂ) ^ 2 * (α : ℂ) ^ 2 * (x 0 : ℂ) ^ 3) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hMC) (pow_ne_zero 2 hαC)) (pow_ne_zero 3 hxC)
      intro heq
      apply div_ne_zero hnum hden
      rw [← hcalc]
      push_cast at heq ⊢
      linear_combination heq
    simpa [one_mul, zero_mul, sub_zero, add_zero] using hsimp
  have hF0 : fieldStrengthUpper (coneCoordMetric α) (fun _ _ ↦ 0) x 0 1 = 0 := by
    simp [fieldStrengthUpper_apply, partialDeriv2DR_apply]
  have hFAB : fieldStrengthUpper (coneCoordMetric α) (abCovariantPotential φ Q) x 0 1 = 0 := by
    simp only [fieldStrengthUpper_apply, abCovariantPotential_apply]
    simp [partialDeriv2DR_apply]
  have hcov :
      covariantDerivVecAntisym (coneCoordMetric α) (abCovariantPotential φ Q) x 0 1 = 0 := by
    have hAd : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ abCovariantPotential φ Q y k) x :=
      fun k ↦ by
        have hfn : (fun y ↦ abCovariantPotential φ Q y k) =
            fun _ ↦ if k = 0 then (0 : ℝ) else -φ / Q := by
          ext y; exact abCovariantPotential_apply φ Q y k
        rw [hfn]
        exact differentiableAt_const _
    rw [covariantDerivVecAntisym_eq_fieldStrengthUpper (A := abCovariantPotential φ Q)
        (Filter.Eventually.of_forall (coneCoordMetric_isSymm α)) hdet hg hAd 0 1, hFAB]
  have hprinted :
      velCommutatorPrinted M Q (coneCoordMetric α) (abCovariantPotential φ Q) 0 1 ψ x ≠ 0 := by
    rw [velCommutatorPrinted, hFAB]
    simp only [Fin.sum_univ_two, zero_add, coneCoordMetric_inv_apply hα.ne' hx.ne',
      Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero,
      coneCoordMetric_christoffelSecondKind hα.ne' hx.ne', contravariantVec_apply,
      abCovariantPotential_apply, mul_zero, Fin.isValue]
    simp only [and_self, true_and, and_false, ↓reduceIte]
    have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
    have hQC : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hxC : (x 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hφC : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
    have hψne : ψ x ≠ 0 := Complex.exp_ne_zero _
    have hpre : Complex.I * (Q : ℂ) / (M : ℂ) ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero Complex.I_ne_zero hQC) (pow_ne_zero 2 hMC)
    have hmid : (((x 0)⁻¹ * (((α * x 0) ^ 2)⁻¹ * (-φ / Q)) -
        ((α * x 0) ^ 2)⁻¹ * (-α ^ 2 * x 0 * (((α * x 0) ^ 2)⁻¹ * (-φ / Q))) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have hid : (x 0)⁻¹ * (((α * x 0) ^ 2)⁻¹ * (-φ / Q)) -
          ((α * x 0) ^ 2)⁻¹ * (-α ^ 2 * x 0 * (((α * x 0) ^ 2)⁻¹ * (-φ / Q))) =
          -2 * φ / (Q * α ^ 2 * (x 0) ^ 3) := by
        field_simp [hQ, hα.ne', hx.ne']
        ring
      rw [hid]
      exact div_ne_zero (mul_ne_zero (by norm_num) hφ)
        (mul_ne_zero (mul_ne_zero hQ (pow_ne_zero 2 hα.ne')) (pow_ne_zero 3 hx.ne'))
    exact mul_ne_zero (mul_ne_zero hpre hmid) hψne
  exact ⟨hpart1, hF0, hFAB, hcov, hprinted⟩

/-! ## Section 3: Planar and Covariant Aharonov--Bohm Potential Properties (Eq. (20)) -/

private lemma abPlanarPotential_diff {φ α Q : ℝ} (x : Fin 2 → ℝ) (hr : x 0 ^ 2 + x 1 ^ 2 ≠ 0)
    (hα : α ≠ 0) (i : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ abPlanarPotential φ α Q y i) x := by
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := differentiableAt_apply 0 x
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := differentiableAt_apply 1 x
  have hden : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ α * (y 0 ^ 2 + y 1 ^ 2)) x :=
    ((h0.pow 2).add (h1.pow 2)).const_mul α
  have hden_ne : α * (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := mul_ne_zero hα hr
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · have hfn : (fun y ↦ abPlanarPotential φ α Q y 0) =
        fun y ↦ ((φ / Q) * y 1) * (α * (y 0 ^ 2 + y 1 ^ 2))⁻¹ := by
      ext y; simp [abPlanarPotential_apply, div_eq_mul_inv]
    rw [hfn]
    exact (h1.const_mul (φ / Q)).mul (hden.inv hden_ne)
  · have hfn : (fun y ↦ abPlanarPotential φ α Q y 1) =
        fun y ↦ (-(φ / Q) * y 0) * (α * (y 0 ^ 2 + y 1 ^ 2))⁻¹ := by
      ext y; simp [abPlanarPotential_apply, div_eq_mul_inv]
    rw [hfn]
    exact (h0.const_mul (-(φ / Q))).mul (hden.inv hden_ne)

private lemma abPlanarPotential_partials {φ α Q : ℝ} {x : Fin 2 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (hα : α ≠ 0) :
    let D := α * (x 0 ^ 2 + x 1 ^ 2)
    partialDeriv2DR 0 (fun y ↦ abPlanarPotential φ α Q y 0) x =
      (φ / Q) * (-2 * α * x 0 * x 1) / D ^ 2 ∧
    partialDeriv2DR 1 (fun y ↦ abPlanarPotential φ α Q y 0) x =
      (φ / Q) * (α * (x 0 ^ 2 - x 1 ^ 2)) / D ^ 2 ∧
    partialDeriv2DR 0 (fun y ↦ abPlanarPotential φ α Q y 1) x =
      -(φ / Q) * (α * (x 1 ^ 2 - x 0 ^ 2)) / D ^ 2 ∧
    partialDeriv2DR 1 (fun y ↦ abPlanarPotential φ α Q y 1) x =
      -(φ / Q) * (-2 * α * x 0 * x 1) / D ^ 2 := by
  set D : ℝ := α * (x 0 ^ 2 + x 1 ^ 2)
  have hD : D ≠ 0 := mul_ne_zero hα hx
  have hd0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) x
  have hd1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) x
  have hden := ((hd0.pow 2).add (hd1.pow 2)).const_mul α
  have hinv := (hasFDerivAt_inv (show α * ((fun z : Fin 2 → ℝ ↦ z 0 ^ 2) x +
      (fun z : Fin 2 → ℝ ↦ z 1 ^ 2) x) ≠ 0 from hD)).comp x hden
  have hnum0 := hd1.const_mul (φ / Q)
  have hnum1 := hd0.const_mul (-(φ / Q))
  have hq0 := hnum0.mul hinv
  have hq1 := hnum1.mul hinv
  have hfn0 : (fun y ↦ abPlanarPotential φ α Q y 0) =
      ((fun y : Fin 2 → ℝ ↦ (φ / Q) * y 1) *
        ((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 2 → ℝ ↦ α * ((fun z : Fin 2 → ℝ ↦ z 0 ^ 2) +
          fun z : Fin 2 → ℝ ↦ z 1 ^ 2) y)) := by
    ext y; simp [abPlanarPotential_apply, div_eq_mul_inv]
  have hfn1 : (fun y ↦ abPlanarPotential φ α Q y 1) =
      ((fun y : Fin 2 → ℝ ↦ -(φ / Q) * y 0) *
        ((fun t : ℝ ↦ t⁻¹) ∘ fun y : Fin 2 → ℝ ↦ α * ((fun z : Fin 2 → ℝ ↦ z 0 ^ 2) +
          fun z : Fin 2 → ℝ ↦ z 1 ^ 2) y)) := by
    ext y; simp [abPlanarPotential_apply, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialDeriv2DR_apply, hfn0, hq0.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, mul_zero, add_zero, mul_one, Function.comp_apply]
    norm_num
    field_simp [hD]; ring
  · rw [partialDeriv2DR_apply, hfn0, hq0.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, mul_zero, zero_add, mul_one, Function.comp_apply]
    norm_num
    field_simp [hD]; ring
  · rw [partialDeriv2DR_apply, hfn1, hq1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, mul_zero, add_zero, mul_one, Function.comp_apply]
    norm_num
    field_simp [hD]; ring
  · rw [partialDeriv2DR_apply, hfn1, hq1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, mul_zero, zero_add, mul_one, Function.comp_apply]
    norm_num
    field_simp [hD]; ring

/-- Zero curl `∂_1 A_2 - ∂_2 A_1 = 0` for the planar AB potential away from the origin. -/
theorem abPlanarPotential_curl_eq_zero {φ α Q : ℝ} {x : Fin 2 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (hα : α ≠ 0) :
    partialDeriv2DR 0 (fun y ↦ abPlanarPotential φ α Q y 1) x -
      partialDeriv2DR 1 (fun y ↦ abPlanarPotential φ α Q y 0) x = 0 := by
  rcases abPlanarPotential_partials (φ := φ) (Q := Q) hx hα with ⟨_, h10, h01, _⟩
  rw [h01, h10]
  ring

/-- Zero divergence `∂_1 A_1 + ∂_2 A_2 = 0` for the planar AB potential away from the origin. -/
theorem abPlanarPotential_div_eq_zero {φ α Q : ℝ} {x : Fin 2 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) (hα : α ≠ 0) :
    partialDeriv2DR 0 (fun y ↦ abPlanarPotential φ α Q y 0) x +
      partialDeriv2DR 1 (fun y ↦ abPlanarPotential φ α Q y 1) x = 0 := by
  rcases abPlanarPotential_partials (φ := φ) (Q := Q) hx hα with ⟨h00, _, _, h11⟩
  rw [h00, h11]
  ring

/-- Loop circulation around a planar circle of radius `R > 0`:
`Q ∮ A · d𝐫 = -2π φ / α`. -/
theorem abPlanarPotential_circle_circulation {φ α Q R : ℝ}
    (hα : α ≠ 0) (hQ : Q ≠ 0) (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      Q * (abPlanarPotential φ α Q ![R * Real.cos θ, R * Real.sin θ] 0 * (-R * Real.sin θ) +
        abPlanarPotential φ α Q ![R * Real.cos θ, R * Real.sin θ] 1 * (R * Real.cos θ)) =
      -2 * Real.pi * φ / α := by
  have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      Q * (abPlanarPotential φ α Q ![R * Real.cos θ, R * Real.sin θ] 0 * (-R * Real.sin θ) +
        abPlanarPotential φ α Q ![R * Real.cos θ, R * Real.sin θ] 1 * (R * Real.cos θ)) =
      -(φ / α) := fun θ _ ↦ by
    simp only [abPlanarPotential_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcs : (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2 = R ^ 2 := by
      calc (R * Real.cos θ) ^ 2 + (R * Real.sin θ) ^ 2
          = R ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hcs]
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    field_simp [hα, hQ, hR2]
    calc φ * (-Real.sin θ ^ 2 + -Real.cos θ ^ 2)
        = -(φ * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = -φ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  ring

/-- Local isometric unfolding `Φ(r, θ) = (r cos(α θ), r sin(α θ))` pulls back
`abPlanarPotential φ α Q` to `abCovariantPotential φ Q`. -/
theorem coneUnfolding_pullback_abPlanarPotential {φ α Q : ℝ} (hα : α ≠ 0) (hQ : Q ≠ 0)
    {x : Fin 2 → ℝ} (hx : x 0 ≠ 0) :
    let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![y 0 * Real.cos (α * y 1), y 0 * Real.sin (α * y 1)]
    ∀ i : Fin 2,
      (∑ j : Fin 2, abPlanarPotential φ α Q (Φ x) j * partialDeriv2DR i (fun y ↦ Φ y j) x) =
        abCovariantPotential φ Q x i := by
  intro Φ i
  have hd0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) x
  have hd1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) x
  have hcos := (Real.hasDerivAt_cos (α * x 1)).comp_hasFDerivAt x (hd1.const_mul α)
  have hsin := (Real.hasDerivAt_sin (α * x 1)).comp_hasFDerivAt x (hd1.const_mul α)
  have hΦ0 := hd0.mul hcos
  have hΦ1 := hd0.mul hsin
  have hfn0 : (fun y ↦ Φ y 0) =
      (fun y : Fin 2 → ℝ ↦ y 0) * (Real.cos ∘ fun y : Fin 2 → ℝ ↦ α * y 1) := rfl
  have hfn1 : (fun y ↦ Φ y 1) =
      (fun y : Fin 2 → ℝ ↦ y 0) * (Real.sin ∘ fun y : Fin 2 → ℝ ↦ α * y 1) := rfl
  have hnorm : (Φ x 0) ^ 2 + (Φ x 1) ^ 2 = (x 0) ^ 2 := by
    simp only [Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (x 0 * Real.cos (α * x 1)) ^ 2 + (x 0 * Real.sin (α * x 1)) ^ 2
        = (x 0) ^ 2 * (Real.cos (α * x 1) ^ 2 + Real.sin (α * x 1) ^ 2) := by ring
      _ = (x 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  simp only [Fin.sum_univ_two, abPlanarPotential_apply, Fin.reduceEq, ↓reduceIte, hnorm,
    abCovariantPotential_apply, partialDeriv2DR_apply]
  rw [hfn0, hΦ0.fderiv, hfn1, hΦ1.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_apply]
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [↓reduceIte, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_add, mul_one]
    field_simp [hα, hx, hQ]
    ring
  · simp only [Fin.reduceEq, ↓reduceIte, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero, mul_one]
    have hcs : Real.cos (α * x 1) ^ 2 + Real.sin (α * x 1) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    field_simp [hα, hx, hQ]
    calc φ * (-Real.sin (α * x 1) ^ 2 + -Real.cos (α * x 1) ^ 2)
        = -(φ * (Real.cos (α * x 1) ^ 2 + Real.sin (α * x 1) ^ 2)) := by ring
      _ = -φ := by rw [hcs, mul_one]

/-- Loop circulation of the covariant potential `abCovariantPotential` around `θ ∈ [0, 2π]`:
`∫_0^{2π} Q A_θ dθ = -2π φ`. -/
theorem abCovariantPotential_circle_circulation {φ Q : ℝ} (hQ : Q ≠ 0) (r : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      Q * abCovariantPotential φ Q ![r, θ] 1 = -2 * Real.pi * φ := by
  have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      Q * abCovariantPotential φ Q ![r, θ] 1 = -φ := fun θ _ ↦ by
    simp [abCovariantPotential_apply, mul_div_cancel₀ _ hQ]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  ring

/-! ## Section 4: Separation of Variables (Eqs. (23), (24), (26)) -/

/-- Radial mode separation (Eq. (23) → Eq. (26)): substituting
`χ(r, θ) = e^{i m θ} f(r)` into `2 M * stationaryConeSchrodingerOp` yields
`e^{i m θ} * radialBesselDiffOp (effectiveAngMomSq α φ m) f r`. -/
theorem stationaryConeSchrodingerOp_sep {M α φ : ℝ} (hM : M ≠ 0) (hα : α ≠ 0)
    (m : ℤ) {f : ℝ → ℂ} {x : Fin 2 → ℝ} (hx : x 0 ≠ 0) (hf : ContDiffAt ℝ 2 f (x 0)) :
    2 * (M : ℂ) *
        stationaryConeSchrodingerOp M α φ
          (fun y ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * f (y 0)) x =
      Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) *
        radialBesselDiffOp (effectiveAngMomSq α φ m) f (x 0) := by
  set χ : (Fin 2 → ℝ) → ℂ := fun y ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * f (y 0)
  have hf_nhds : ∀ᶠ t in nhds (x 0), DifferentiableAt ℝ f t :=
    contDiffAt_two_eventually_diff' hf
  have hp0 : Continuous (fun y : Fin 2 → ℝ ↦ y 0) := continuous_apply 0
  have hf_y_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ f (y 0) :=
    hp0.continuousAt.eventually hf_nhds
  have hexp_fd := fun y : Fin 2 → ℝ ↦
    (Complex.hasDerivAt_exp (Complex.I * (m : ℂ) * (y 1 : ℂ))).comp_hasFDerivAt y
      ((Complex.ofRealCLM.hasFDerivAt.comp y
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) y)).const_mul
        (Complex.I * (m : ℂ)))
  have hχ_fd := fun (y : Fin 2 → ℝ) (hy : DifferentiableAt ℝ f (y 0)) ↦
    (hexp_fd y).mul
      (hy.hasFDerivAt.comp y (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) y))
  have hfnχ : χ =
      (Complex.exp ∘ fun z : Fin 2 → ℝ ↦ (Complex.I * (m : ℂ)) * (Complex.ofRealCLM ∘
        fun w : Fin 2 → ℝ ↦ w 1) z) * (f ∘ fun w : Fin 2 → ℝ ↦ w 0) := rfl
  have hpd0_nhds : (fun y ↦ partialDeriv2D 0 χ y) =ᶠ[nhds x]
      fun y ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * deriv f (y 0) := by
    filter_upwards [hf_y_nhds] with y hy
    rw [partialDeriv2D_apply, hfnχ, (hχ_fd y hy).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_zero,
      smul_eq_mul, fderiv_eq_smul_deriv, one_smul, Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  have hpd1_nhds : (fun y ↦ partialDeriv2D 1 χ y) =ᶠ[nhds x]
      fun y ↦ (Complex.I * (m : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * f (y 0) := by
    filter_upwards [hf_y_nhds] with y hy
    rw [partialDeriv2D_apply, hfnχ, (hχ_fd y hy).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_zero,
      smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_one, Function.comp_apply]
    ring
  have hdf : DifferentiableAt ℝ (deriv f) (x 0) := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) (x 0) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : deriv f = fun t ↦ fderiv ℝ f t 1 := by
      ext t; rw [fderiv_eq_smul_deriv]; simp
    rw [heq]
    exact hfd.clm_apply (differentiableAt_const (1 : ℝ))
  have hpd00 : partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 χ y) x =
      Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) * deriv (deriv f) (x 0) := by
    rw [partialDeriv2D_congr_nhds' hpd0_nhds]
    have hd := (hexp_fd x).mul
      (hdf.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) x))
    have hfn : (fun y : Fin 2 → ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) *
        deriv f (y 0)) =
        (Complex.exp ∘ fun z : Fin 2 → ℝ ↦ (Complex.I * (m : ℂ)) * (Complex.ofRealCLM ∘
          fun w : Fin 2 → ℝ ↦ w 1) z) * (deriv f ∘ fun y : Fin 2 → ℝ ↦ y 0) := rfl
    rw [partialDeriv2D_apply, hfn, hd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_zero,
      smul_eq_mul, fderiv_eq_smul_deriv, one_smul, Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  have hf1 : DifferentiableAt ℝ f (x 0) := hf.differentiableAt (by simp)
  have hpd11 : partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 χ y) x =
      -((m : ℂ) ^ 2) * Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) * f (x 0) := by
    rw [partialDeriv2D_congr_nhds' hpd1_nhds]
    have hd1 := (hexp_fd x).const_mul (Complex.I * (m : ℂ))
    have hm := hd1.mul
      (hf1.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) x))
    have hfn : (fun y : Fin 2 → ℝ ↦
        (Complex.I * (m : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * f (y 0)) =
        ((fun y : Fin 2 → ℝ ↦ (Complex.I * (m : ℂ)) *
          (Complex.exp ∘ fun z : Fin 2 → ℝ ↦ (Complex.I * (m : ℂ)) * (Complex.ofRealCLM ∘
            fun w : Fin 2 → ℝ ↦ w 1) z) y) *
          (f ∘ fun y : Fin 2 → ℝ ↦ y 0)) := rfl
    rw [partialDeriv2D_apply, hfn, hm.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_zero,
      smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_one, Function.comp_apply]
    simp only [mul_zero, zero_add]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    linear_combination (Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) * (m : ℂ) ^ 2 * f (x 0)) * hi2
  have hpd0x : partialDeriv2D 0 χ x =
      Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) * deriv f (x 0) := hpd0_nhds.eq_of_nhds
  have hpd1x : partialDeriv2D 1 χ x =
      (Complex.I * (m : ℂ)) * Complex.exp (Complex.I * (m : ℂ) * (x 1 : ℂ)) * f (x 0) :=
    hpd1_nhds.eq_of_nhds
  change 2 * (M : ℂ) * stationaryConeSchrodingerOp M α φ χ x = _
  rw [stationaryConeSchrodingerOp_apply, hpd00, hpd11, hpd0x, hpd1x,
    radialBesselDiffOp_apply, effectiveAngMomSq_apply]
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hxC : (x 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  push_cast
  field_simp [hMC, hαC, hxC]
  simp only [Complex.I_sq]
  ring

/-- Stationary eigenvalue equivalence (Eq. (22) ↔ Eq. (24)): away from `r = 0`,
`χ(r, θ) = e^{i m θ} f(r)` is an `E`-eigenfunction of `stationaryConeSchrodingerOp` if and only
if `f` satisfies `radialBesselDiffOp (effectiveAngMomSq α φ m) f r = (2 M E) f r`. -/
theorem stationaryConeSchrodingerOp_eigen_iff {M α φ E r : ℝ} (hM : M ≠ 0) (hα : α ≠ 0)
    (hr : r ≠ 0) (m : ℤ) {f : ℝ → ℂ} (hf : ContDiffAt ℝ 2 f r) (θ : ℝ) :
    stationaryConeSchrodingerOp M α φ
        (fun y ↦ Complex.exp (Complex.I * (m : ℂ) * (y 1 : ℂ)) * f (y 0)) ![r, θ] =
      (E : ℂ) * (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * f r) ↔
      radialBesselDiffOp (effectiveAngMomSq α φ m) f r = ((2 * M * E : ℝ) : ℂ) * f r := by
  have h2M : (2 * (M : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hM)
  have hexp : Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hsep := stationaryConeSchrodingerOp_sep hM hα (φ := φ) m (x := ![r, θ]) (by simpa using hr)
    (by simpa using hf)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsep
  constructor
  · intro heig
    have hmul := congrArg (fun z : ℂ ↦ 2 * (M : ℂ) * z) heig
    rw [hsep] at hmul
    apply mul_left_cancel₀ hexp
    rw [hmul]
    push_cast
    ring
  · intro hrad
    apply mul_left_cancel₀ h2M
    rw [hsep, hrad]
    push_cast
    ring

end Papers.arxiv_1502_07151

end
