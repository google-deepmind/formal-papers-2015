module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc-Anh, "On the non-existence of
   limit E-Brody curves", arXiv:1507.02430 (v4), https://arxiv.org/abs/1507.02430. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Papers.arxiv_1507_02430.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Papers.arxiv_1507_02430.Interpolation
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.TotallyReal
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Non-Existence of Limit $E$-Brody Curves on Products, $\mathbb{C}^n$, and $(\mathbb{C}^\ast)^2$

This module formalizes the main non-existence theorems for limit $E$-Brody curves from Tran
Duc-Anh, *On the non-existence of limit E-Brody curves* (`arXiv:1507.02430v4`), unconditionally in
standard Lean axioms:

1. **Slope growth and biholomorphism invariance for length functions**:
   For any continuous positively $\mathbb{C}$-homogeneous length function `L` on a complex manifold,
   any tangent vector $u$, nonzero tangent vector $v$, and bound $M \in \mathbb{R}$, there exists
   $k \in \mathbb{C}$ with $M \le L(u + k \cdot v)$ (`LengthFunction.exists_le_add_smul`). This
   avoids assuming subadditivity on `L`, allowing the jet-interpolation argument to apply directly
   to general length functions as well as Hermitian metrics. We also prove invariance of
   `IsLengthLimitTypeOn` and `IsLengthLimitType` under biholomorphisms.
2. **Non-existence of length-limit and $E$-limit type on $\mathbb{C} \times X$ and
   $\mathbb{C}^\ast \times X$**:
   For any boundaryless Hausdorff complex manifold $X$ (without assuming finite dimensionality or
   second countability) containing a non-constant entire holomorphic curve $f : \mathbb{C} \to X$,
   neither $\mathbb{C} \times X$ nor $\mathbb{C}^\ast \times X$ is of length-limit type (or
   $E$-limit type for any Hermitian metric $E$).
3. **Applications to $\mathbb{C}^n$ ($n \ge 2$) and $(\mathbb{C}^\ast)^2$ with the Fubini–Study
   metric**:
   Transporting along the continuous $\mathbb{C}$-linear splitting
   $\mathbb{C} \times \mathbb{C}^{n-1} \simeq \mathbb{C}^n$ yields non-existence of length-limit
   and $E$-limit type on $\mathbb{C}^n$ for every $n \ge 2$. Constructing the canonical
   Fubini–Study Hermitian metric `fubiniStudyMetric` on $\mathbb{C}\mathbb{P}^N$ from
   `TauCeti.ComplexProjectiveSpace.fubiniStudyForm` and pulling it back along the open algebraic
   torus embedding $(\mathbb{C}^\ast)^2 \hookrightarrow \mathbb{C}\mathbb{P}^2$ yields
   `not_isELimitType_unitsComplex_sq_fubiniStudy`.
4. **Intended-domain non-vacuity witnesses**:
   Joint satisfiability of the hypotheses is demonstrated on $(\mathbb{C}^2, \mathrm{flat})$, on
   $((\mathbb{C}^\ast)^2, ds^2_{\mathrm{FS}})$, and on the infinite-dimensional Hilbert product
   $\mathbb{C} \times \ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

* `Papers.arxiv_1507_02430.LengthFunction.exists_le_add_smul`,
  `Papers.arxiv_1507_02430.isLengthLimitTypeOn_pullback_iff`,
  `Papers.arxiv_1507_02430.isLengthLimitType_pullback_iff`:
  slope growth for general length functions and biholomorphism invariance of length-limit type.
* `Papers.arxiv_1507_02430.expUnit`,
  `Papers.arxiv_1507_02430.contMDiff_expUnit`,
  `Papers.arxiv_1507_02430.exists_entire_curve_unitsComplex`:
  holomorphic exponential curve $\mathbb{C} \to \mathbb{C}^\times$.
* `Papers.arxiv_1507_02430.not_isLengthLimitType_complex_prod`,
  `Papers.arxiv_1507_02430.not_isLengthLimitType_unitsComplex_prod`,
  `Papers.arxiv_1507_02430.not_isELimitType_complex_prod`,
  `Papers.arxiv_1507_02430.not_isELimitType_unitsComplex_prod`,
  `Papers.arxiv_1507_02430.not_isELimitType_prod_of_exists_entire_curve`:
  non-existence of length-limit and $E$-limit type on $\mathbb{C} \times X$ and
  $\mathbb{C}^\ast \times X$.
* `Papers.arxiv_1507_02430.complexProdSplit`,
  `Papers.arxiv_1507_02430.not_isLengthLimitType_complexSpace`,
  `Papers.arxiv_1507_02430.not_isELimitType_complexSpace`:
  non-existence of length-limit and $E$-limit type on $\mathbb{C}^n$ for $n \ge 2$.
* `Papers.arxiv_1507_02430.fubiniStudyMetric`,
  `Papers.arxiv_1507_02430.isHermitianMetric_fubiniStudyMetric`,
  `Papers.arxiv_1507_02430.torusToProjectivePlane`,
  `Papers.arxiv_1507_02430.torusFubiniStudyMetric`,
  `Papers.arxiv_1507_02430.isHermitianMetric_torusFubiniStudyMetric`,
  `Papers.arxiv_1507_02430.not_isELimitType_unitsComplex_sq_fubiniStudy`:
  Fubini–Study Hermitian metric on $\mathbb{C}\mathbb{P}^N$, torus pullback to
  $(\mathbb{C}^\ast)^2$, and non-existence of $ds^2_{\mathrm{FS}}$-limit type on
  $(\mathbb{C}^\ast)^2$.
* `Papers.arxiv_1507_02430.prodFlatHermitianMetric`,
  `Papers.arxiv_1507_02430.not_finiteDimensional_lp_two_complex`,
  `Papers.arxiv_1507_02430.not_isELimitType_complex_prod_lp_two`:
  intended-domain finite- and infinite-dimensional non-vacuity witnesses.

## Source correspondence

In `main.tex` (`arXiv:1507.02430v4`):

* Section 1, Theorem 1 (lines 55–57):
  `not_isLengthLimitType_complexSpace`, `not_isELimitType_complexSpace`.
* Section 1, Theorem 2 (lines 59–60):
  `fubiniStudyMetric`, `torusFubiniStudyMetric`, `not_isELimitType_unitsComplex_sq_fubiniStudy`.
* Section 2, Theorem 7 (lines 108–113 and proof on lines 142–176):
  `not_isLengthLimitType_complex_prod`, `not_isLengthLimitType_unitsComplex_prod`,
  `not_isELimitType_complex_prod`, `not_isELimitType_unitsComplex_prod`,
  `not_isELimitType_prod_of_exists_entire_curve`.
-/

public section

noncomputable section

open Filter Function Set Bundle
open scoped Manifold ContDiff Topology Uniformity TauCeti.ComplexManifold lp

namespace Papers.arxiv_1507_02430

/-! ### 1. Length-function slope growth and biholomorphism invariance -/

section LengthFunctionTransport

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℂ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold J ∞ Y]

/-- For any continuous positively $\mathbb{C}$-homogeneous length function `L` on `Y`, basepoint
`y : Y`, tangent vector `u : TangentSpace J y`, nonzero tangent vector `v : TangentSpace J y`, and
real bound `M`, there exists `k : ℂ` such that `M ≤ L y (u + k • v)`. -/
theorem LengthFunction.exists_le_add_smul (L : LengthFunction J Y) (y : Y)
    (u : TangentSpace J y) {v : TangentSpace J y} (hv : v ≠ 0) (M : ℝ) :
    ∃ k : ℂ, M ≤ L y (u + k • v) := by
  have hv_pos : 0 < L y v := L.pos_of_ne_zero y hv
  let e := tangentSpaceCastModel J y
  have hinv_lim : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using h
  have hvec_lim : Tendsto (fun t : ℝ ↦ e.symm ((t : ℂ)⁻¹ • e u + e v))
      atTop (𝓝 v) := by
    have hmodel : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ • e u + e v)
        atTop (𝓝 ((0 : ℂ) • e u + e v)) :=
      (hinv_lim.smul tendsto_const_nhds).add tendsto_const_nhds
    have hcomp := (e.symm.continuous.tendsto ((0 : ℂ) • e u + e v)).comp hmodel
    simpa only [Function.comp_def, zero_smul, zero_add, ContinuousLinearEquiv.symm_apply_apply,
      e] using hcomp
  have hvec_eq : ∀ t : ℝ, e.symm ((t : ℂ)⁻¹ • e u + e v) = (t : ℂ)⁻¹ • u + v := by
    intro t
    simp [map_add, e]
  have hL_lim : Tendsto (fun t : ℝ ↦ L y ((t : ℂ)⁻¹ • u + v)) atTop (𝓝 (L y v)) := by
    have hcomp := ((L.continuous_apply y).tendsto v).comp hvec_lim
    simpa only [Function.comp_def, hvec_eq] using hcomp
  have hev_half : ∀ᶠ t : ℝ in atTop, L y v / 2 < L y ((t : ℂ)⁻¹ • u + v) :=
    hL_lim.eventually (lt_mem_nhds (half_lt_self hv_pos))
  have hev_pos : ∀ᶠ t : ℝ in atTop, 0 < t := eventually_gt_atTop 0
  have hev_big : ∀ᶠ t : ℝ in atTop, max M 0 / (L y v / 2) ≤ t := eventually_ge_atTop _
  obtain ⟨t, ht_half, ht_pos, ht_big⟩ := (hev_half.and (hev_pos.and hev_big)).exists
  refine ⟨(t : ℂ), ?_⟩
  have htc_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hscale : (t : ℂ) • ((t : ℂ)⁻¹ • u + v) = u + (t : ℂ) • v := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ htc_ne, one_smul]
  rw [← hscale, L.map_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have h1 : max M 0 ≤ t * (L y v / 2) := (div_le_iff₀ (half_pos hv_pos)).mp ht_big
  have h2 : t * (L y v / 2) ≤ t * L y ((t : ℂ)⁻¹ • u + v) :=
    mul_le_mul_of_nonneg_left ht_half.le ht_pos.le
  exact (le_max_left M 0).trans (h1.trans h2)

section Biholomorph

variable (J)
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold I ∞ X]

omit [IsManifold J ∞ Y] [IsManifold I ∞ X] in
/-- If `φ : Y → X` admits a smooth holomorphic left inverse `ψ : X → Y`, then `mfderiv J I φ y` is
injective at every `y : Y`. -/
theorem injective_mfderiv_of_leftInverse {φ : Y → X} {ψ : X → Y}
    (hφ : ContMDiff J I ∞ φ) (hψ : ContMDiff I J ∞ ψ) (hleft : LeftInverse ψ φ) (y : Y) :
    Function.Injective (mfderiv J I φ y) := by
  have hφy : MDifferentiableAt J I φ y := (hφ y).mdifferentiableAt (by simp)
  have hψy : MDifferentiableAt I J ψ (φ y) := (hψ (φ y)).mdifferentiableAt (by simp)
  have hcomp : (mfderiv I J ψ (φ y)).comp (mfderiv J I φ y) =
      ContinuousLinearMap.id ℂ (TangentSpace J y) := by
    rw [← mfderiv_comp y hψy hφy, show ψ ∘ φ = id from funext hleft, mfderiv_id]
  intro v₁ v₂ hv
  have h12 : ((mfderiv I J ψ (φ y)).comp (mfderiv J I φ y)) v₁ =
      ((mfderiv I J ψ (φ y)).comp (mfderiv J I φ y)) v₂ :=
    congrArg (mfderiv I J ψ (φ y)) hv
  rw [hcomp] at h12
  exact h12

/-- Under mutually inverse smooth holomorphic maps `φ : Y → X` and `ψ : X → Y`, a curve `g : ℂ → Y`
is a length-Brody curve for `L.pullback J φ` if and only if `φ ∘ g` is a length-Brody curve for
`L`. -/
theorem isLengthBrodyCurve_pullback_iff (L : LengthFunction I X)
    {φ : Y → X} {ψ : X → Y} (hφ : ContMDiff J I ∞ φ) (hψ : ContMDiff I J ∞ ψ)
    (hleft : LeftInverse ψ φ)
    (hinj : ∀ y, Function.Injective (mfderiv J I φ y)) {g : ℂ → Y} :
    IsLengthBrodyCurve J (L.pullback J φ hφ hinj) g ↔ IsLengthBrodyCurve I L (φ ∘ g) := by
  rw [isLengthBrodyCurve_iff, isLengthBrodyCurve_iff]
  constructor
  · rintro ⟨hg, c, hc_pos, hc⟩
    refine ⟨(hφ.mdifferentiable (by simp)).comp hg, c, hc_pos, fun z ↦ ?_⟩
    have hφz : MDifferentiableAt J I φ (g z) := (hφ (g z)).mdifferentiableAt (by simp)
    rw [curveDeriv_map J I hφz (hg z)]
    have hcz : L.pullback J φ hφ hinj (g z) (curveDeriv J g z) ≤ c := hc z
    rwa [LengthFunction.pullback_apply] at hcz
  · rintro ⟨hφg, c, hc_pos, hc⟩
    have hg : MDifferentiable 𝓘(ℂ) J g := by
      have hgeq : g = ψ ∘ (φ ∘ g) := funext fun z ↦ (hleft (g z)).symm
      rw [hgeq]
      exact (hψ.mdifferentiable (by simp)).comp hφg
    refine ⟨hg, c, hc_pos, fun z ↦ ?_⟩
    have hφz : MDifferentiableAt J I φ (g z) := (hφ (g z)).mdifferentiableAt (by simp)
    change L.pullback J φ hφ hinj (g z) (curveDeriv J g z) ≤ c
    rw [LengthFunction.pullback_apply, ← curveDeriv_map J I hφz (hg z)]
    exact hc z

private theorem isLengthLimitTypeOn_of_biholomorph
    {L₁ : LengthFunction J Y} {L₂ : LengthFunction I X}
    {φ : Y → X} {ψ : X → Y} (hφ : ContMDiff J I ∞ φ) (hψ : ContMDiff I J ∞ ψ)
    (hleft : LeftInverse ψ φ) (hright : RightInverse ψ φ)
    (hBrody : ∀ g : ℂ → Y, IsLengthBrodyCurve J L₁ g ↔ IsLengthBrodyCurve I L₂ (φ ∘ g))
    {Δ : Set ℂ} (hLim : IsLengthLimitTypeOn I L₂ Δ) :
    IsLengthLimitTypeOn J L₁ Δ := by
  classical
  rw [isLengthLimitTypeOn_iff] at hLim ⊢
  intro ℱ hℱ_hol hℱ_nn hℱ_ncd
  let ℱ' : Set (ℂ → X) := (fun f ↦ φ ∘ f) '' ℱ
  have hℱ'_hol : ∀ f' ∈ ℱ', MDifferentiableOn 𝓘(ℂ) I f' Δ := by
    rintro _ ⟨f, hf, rfl⟩
    exact (hφ.mdifferentiable (by simp)).comp_mdifferentiableOn (hℱ_hol f hf)
  have hℱ'_nn : ¬ IsNormalFamily Δ ℱ' := by
    intro hN
    rw [isNormalFamily_iff] at hN
    refine hℱ_nn (isNormalFamily_iff.mpr fun seq hseq ↦ ?_)
    obtain ⟨σ, g', hσ, hConv⟩ := hN (fun j ↦ φ ∘ seq j) (fun j ↦ ⟨seq j, hseq j, rfl⟩)
    refine ⟨σ, ψ ∘ g', hσ, ?_⟩
    exact (hConv.comp_continuous hψ.continuous).congr fun K _ _ ↦
      Eventually.of_forall fun k z _ ↦ hleft (seq (σ k) z)
  have hℱ'_ncd : ¬ ∃ seq' : ℕ → ℂ → X, (∀ j, seq' j ∈ ℱ') ∧ IsCompactlyDivergent Δ seq' := by
    rintro ⟨seq', hseq', hdiv'⟩
    rw [isCompactlyDivergent_iff] at hdiv'
    choose seq hseq_mem hseq_eq using hseq'
    refine hℱ_ncd ⟨seq, hseq_mem, isCompactlyDivergent_iff.mpr fun K hKΔ hK M hM ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := hdiv' K hKΔ hK (φ '' M) (hM.image hφ.continuous)
    refine ⟨j₀, fun j hj ↦ Set.eq_empty_iff_forall_notMem.mpr fun y ⟨⟨z, hzK, hzy⟩, hyM⟩ ↦ ?_⟩
    have hmem : φ y ∈ (seq' j '' K) ∩ (φ '' M) := by
      refine ⟨⟨z, hzK, ?_⟩, ⟨y, hyM, rfl⟩⟩
      have hfeq : φ (seq j z) = seq' j z := congrFun (hseq_eq j) z
      rw [← hfeq, hzy]
    exact Set.eq_empty_iff_forall_notMem.mp (hj₀ j hj) (φ y) hmem
  obtain ⟨p, p₀, f', ρ, g', hpΔ, hp₀Δ, hp_lim, hf'ℱ', hρ_pos, hρ_lim, hBrody', hg'_nc, hConv'⟩ :=
    hLim ℱ' hℱ'_hol hℱ'_nn hℱ'_ncd
  choose f hf_mem hf_eq using hf'ℱ'
  let g : ℂ → Y := ψ ∘ g'
  have hφg : φ ∘ g = g' := funext fun z ↦ hright (g' z)
  have hg_nc : ∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂ := by
    obtain ⟨z₁, z₂, hne⟩ := hg'_nc
    exact ⟨z₁, z₂, fun heq ↦ hne (by rw [← hφg, Function.comp_apply, Function.comp_apply, heq])⟩
  have hConv : TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ := by
    refine (hConv'.comp_continuous hψ.continuous).congr fun K _ _ ↦
      Eventually.of_forall fun j ξ _ ↦ ?_
    have hfeq : φ (f j (p j + ρ j * ξ)) = f' j (p j + ρ j * ξ) :=
      congrFun (hf_eq j) (p j + ρ j * ξ)
    change ψ (f' j (p j + ρ j * ξ)) = f j (p j + ρ j * ξ)
    rw [← hfeq, hleft]
  exact ⟨p, p₀, f, ρ, g, hpΔ, hp₀Δ, hp_lim, hf_mem, hρ_pos, hρ_lim,
    (hBrody g).mpr (hφg ▸ hBrody'), hg_nc, hConv⟩

/-- Biholomorphism invariance of `IsLengthLimitTypeOn`: pulling back `L` along mutually inverse
smooth holomorphic maps preserves `IsLengthLimitTypeOn` on every subset `Δ ⊆ ℂ`. -/
theorem isLengthLimitTypeOn_pullback_iff (L : LengthFunction I X)
    {φ : Y → X} {ψ : X → Y} (hφ : ContMDiff J I ∞ φ) (hψ : ContMDiff I J ∞ ψ)
    (hleft : LeftInverse ψ φ) (hright : RightInverse ψ φ)
    (hinj : ∀ y, Function.Injective (mfderiv J I φ y)) {Δ : Set ℂ} :
    IsLengthLimitTypeOn J (L.pullback J φ hφ hinj) Δ ↔ IsLengthLimitTypeOn I L Δ := by
  have hBrody : ∀ g : ℂ → Y,
      IsLengthBrodyCurve J (L.pullback J φ hφ hinj) g ↔ IsLengthBrodyCurve I L (φ ∘ g) :=
    fun _ ↦ isLengthBrodyCurve_pullback_iff J I L hφ hψ hleft hinj
  have hBrody_inv : ∀ h : ℂ → X,
      IsLengthBrodyCurve I L h ↔ IsLengthBrodyCurve J (L.pullback J φ hφ hinj) (ψ ∘ h) := by
    intro h
    rw [hBrody (ψ ∘ h), show φ ∘ (ψ ∘ h) = h from funext fun z ↦ hright (h z)]
  exact ⟨isLengthLimitTypeOn_of_biholomorph I J hψ hφ hright hleft hBrody_inv,
    isLengthLimitTypeOn_of_biholomorph J I hφ hψ hleft hright hBrody⟩

/-- Biholomorphism invariance of `IsLengthLimitType`: pulling back `L` along mutually inverse
smooth holomorphic maps preserves `IsLengthLimitType`. -/
theorem isLengthLimitType_pullback_iff (L : LengthFunction I X)
    {φ : Y → X} {ψ : X → Y} (hφ : ContMDiff J I ∞ φ) (hψ : ContMDiff I J ∞ ψ)
    (hleft : LeftInverse ψ φ) (hright : RightInverse ψ φ)
    (hinj : ∀ y, Function.Injective (mfderiv J I φ y)) :
    IsLengthLimitType J (L.pullback J φ hφ hinj) ↔ IsLengthLimitType I L := by
  rw [isLengthLimitType_iff, isLengthLimitType_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    isLengthLimitTypeOn_pullback_iff J I L hφ hψ hleft hright hinj

end Biholomorph

end LengthFunctionTransport

/-! ### 2. Holomorphic exponential curve into `ℂˣ` -/

section ExpUnit

/-- The canonical holomorphic exponential map $\mathbb{C} \to \mathbb{C}^\times$ sending $z$ to
$e^z$ as a unit of $\mathbb{C}$. -/
def expUnit (z : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

/-- Explicit unfolding formula for `expUnit`. -/
theorem expUnit_def (z : ℂ) :
    expUnit z = Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) := by rfl

@[simp, grind =]
theorem expUnit_val (z : ℂ) : (expUnit z : ℂ) = Complex.exp z := by rfl

@[simp]
theorem expUnit_zero : expUnit 0 = 1 := by
  ext
  simp

/-- `expUnit` is smooth of order `∞` as a map of complex manifolds from $\mathbb{C}$ into
$\mathbb{C}^\times$. -/
theorem contMDiff_expUnit : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ expUnit := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hcomp : (Units.val : ℂˣ → ℂ) ∘ expUnit = Complex.exp := by
    ext z
    simp
  rw [hcomp, contMDiff_iff_contDiff]
  exact Complex.contDiff_exp

/-- `expUnit : ℂ → ℂˣ` is holomorphic (`MDifferentiable 𝓘(ℂ) 𝓘(ℂ)`). -/
theorem mdifferentiable_expUnit : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) expUnit :=
  contMDiff_expUnit.mdifferentiable (by simp)

/-- The complex velocity `curveDeriv 𝓘(ℂ) expUnit z` is nonzero at every $z \in \mathbb{C}$. -/
theorem curveDeriv_expUnit_ne_zero (z : ℂ) : curveDeriv 𝓘(ℂ) expUnit z ≠ 0 := by
  intro h0
  have hval_smooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (Units.val : ℂˣ → ℂ) :=
    contMDiff_isOpenEmbedding (I := 𝓘(ℂ)) (n := ∞) (Units.isOpenEmbedding_val (R := ℂ))
  have hval : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (Units.val : ℂˣ → ℂ) (expUnit z) :=
    hval_smooth.mdifferentiable (by simp) (expUnit z)
  have hpush := curveDeriv_map 𝓘(ℂ) 𝓘(ℂ) hval (mdifferentiable_expUnit z)
  rw [h0, map_zero] at hpush
  have hderiv := congrArg (tangentSpaceCastModel 𝓘(ℂ) ((Units.val ∘ expUnit) z)) hpush
  rw [tangentSpaceCastModel_curveDeriv_self, map_zero] at hderiv
  have hcomp : (Units.val : ℂˣ → ℂ) ∘ expUnit = Complex.exp := by
    ext w
    simp
  rw [hcomp, Complex.deriv_exp] at hderiv
  exact Complex.exp_ne_zero z hderiv

/-- The multiplicative group $\mathbb{C}^\times$ contains a non-constant entire holomorphic
curve. -/
theorem exists_entire_curve_unitsComplex :
    ∃ f : ℂ → ℂˣ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := by
  refine ⟨expUnit, mdifferentiable_expUnit, 0, 1, fun h ↦ ?_⟩
  have hval : (1 : ℝ) = Real.exp 1 := by
    have hc := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) h
    simpa [Complex.norm_exp] using hc
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne hval

end ExpUnit

/-! ### 3. General non-existence of length-limit type on `ℂ × X` and `ℂˣ × X` -/

section LengthLimitNonExistence

private theorem not_isLengthBrodyCurve_of_affine_reparam
    {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℂ EM] [TopologicalSpace HM]
    (IM : ModelWithCorners ℂ EM HM) {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold IM ∞ M] {L : LengthFunction IM M} {F G : ℂ → M} {nodes : ℕ → ℂ} {A B : ℂ}
    (hF : MDifferentiable 𝓘(ℂ) IM F)
    (hgrowth : ∀ j : ℕ, (j : ℝ) + 1 ≤ L (F (nodes j)) (curveDeriv IM F (nodes j)))
    (hBrody : IsLengthBrodyCurve IM L G)
    (hG_nc : ∃ z₁ z₂ : ℂ, G z₁ ≠ G z₂)
    (hG_eq : ∀ ξ : ℂ, G ξ = F (A + B * ξ)) : False := by
  have hB : B ≠ 0 := by
    rintro rfl
    obtain ⟨z₁, z₂, hne⟩ := hG_nc
    exact hne (by simp [hG_eq])
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  obtain ⟨_, c_bound, _, hc_bound⟩ := (isLengthBrodyCurve_iff IM).mp hBrody
  obtain ⟨j, hj⟩ := exists_nat_gt (c_bound / ‖B‖)
  have hj_lt : c_bound < ‖B‖ * ((j : ℝ) + 1) := by
    have hj1 : c_bound / ‖B‖ < (j : ℝ) + 1 := hj.trans (lt_add_one (j : ℝ))
    have hmul := (div_lt_iff₀ hB_pos).mp hj1
    linarith
  let φ : ℂ → ℂ := fun ξ ↦ A + B * ξ
  let ξ₀ : ℂ := (nodes j - A) / B
  have hφ_eval : φ ξ₀ = nodes j := by
    dsimp only [φ, ξ₀]
    rw [mul_div_cancel₀ _ hB, add_sub_cancel]
  have hφ_hasDeriv : HasDerivAt φ B ξ₀ := by
    simpa [φ] using ((hasDerivAt_id ξ₀).const_mul B).const_add A
  have hG_comp : G = F ∘ φ := funext hG_eq
  have hbound_at : L ((F ∘ φ) ξ₀) (curveDeriv IM (F ∘ φ) ξ₀) ≤ c_bound := by
    rw [← hG_comp]
    exact hc_bound ξ₀
  rw [curveDeriv_comp IM hφ_hasDeriv.differentiableAt (hF (φ ξ₀)), hφ_hasDeriv.deriv] at hbound_at
  change L (F (φ ξ₀)) (B • curveDeriv IM F (φ ξ₀)) ≤ c_bound at hbound_at
  rw [L.map_smul] at hbound_at
  have hnode_eq :
      L (F (φ ξ₀)) (curveDeriv IM F (φ ξ₀)) = L (F (nodes j)) (curveDeriv IM F (nodes j)) :=
    congrArg (fun w : ℂ ↦ L (F w) (curveDeriv IM F w)) hφ_eval
  rw [hnode_eq] at hbound_at
  have hle : ‖B‖ * ((j : ℝ) + 1) ≤ ‖B‖ * L (F (nodes j)) (curveDeriv IM F (nodes j)) :=
    mul_le_mul_of_nonneg_left (hgrowth j) hB_pos.le
  linarith

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X] [T2Space X]

/-- If a boundaryless Hausdorff complex manifold `X` (without assuming finite dimensionality or
second countability) contains a non-constant entire holomorphic curve, then `ℂ × X` is not of
length-limit type on the open unit disc `Metric.ball 0 1` for any `L : LengthFunction (𝓘(ℂ).prod I)
(ℂ × X)`. -/
theorem not_isLengthLimitTypeOn_complex_prod_unitBall
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (L : LengthFunction (𝓘(ℂ).prod I) (ℂ × X)) :
    ¬ IsLengthLimitTypeOn (𝓘(ℂ).prod I) L (Metric.ball (0 : ℂ) 1) := by
  classical
  obtain ⟨f, hf, hnc⟩ := hentire
  obtain ⟨p, hp⟩ := exists_seq_ne_zero_curveDeriv_ne_zero I hf hnc
  let α : ℕ → ℂ := quadNode
  let uVec (j : ℕ) : TangentSpace (𝓘(ℂ).prod I) (α j, f (p j)) :=
    ContinuousLinearMap.inl ℂ (TangentSpace 𝓘(ℂ) (α j)) (TangentSpace I (f (p j)))
      (curveDeriv 𝓘(ℂ) id (α j))
  let vVec (j : ℕ) : TangentSpace (𝓘(ℂ).prod I) (α j, f (p j)) :=
    ContinuousLinearMap.inr ℂ (TangentSpace 𝓘(ℂ) (α j)) (TangentSpace I (f (p j)))
      (curveDeriv I f (p j))
  have hv_ne : ∀ j : ℕ, vVec j ≠ 0 := fun j h0 ↦ (hp j).2 (congrArg Prod.snd h0)
  choose k hk using fun j : ℕ ↦ L.exists_le_add_smul (α j, f (p j)) (uVec j) (hv_ne j) ((j : ℝ) + 1)
  obtain ⟨g, hg, hg_jet⟩ := exists_holomorphic_jet_interpolation
    injective_quadNode quadNode_ne_zero summable_one_div_norm_quadNode p k
  let F : ℂ → ℂ × X := fun z ↦ (z, f (g z))
  have hF : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod I) F :=
    mdifferentiable_id.prodMk (hf.comp hg.mdifferentiable)
  have hgrowth : ∀ j : ℕ, (j : ℝ) + 1 ≤ L (F (α j)) (curveDeriv (𝓘(ℂ).prod I) F (α j)) := by
    intro j
    have hprod : curveDeriv (𝓘(ℂ).prod I) F (α j) =
        (curveDeriv 𝓘(ℂ) id (α j), curveDeriv I (f ∘ g) (α j)) :=
      curveDeriv_prodMk 𝓘(ℂ) I mdifferentiableAt_id
        ((hf (g (α j))).comp (α j) (hg (α j)).mdifferentiableAt)
    have hcomp_cd : curveDeriv I (f ∘ g) (α j) = k j • curveDeriv I f (g (α j)) := by
      rw [curveDeriv_comp I (hg (α j)) (hf (g (α j))), (hg_jet j).2]
    have hcd : curveDeriv (𝓘(ℂ).prod I) F (α j) =
        ContinuousLinearMap.inl ℂ (TangentSpace 𝓘(ℂ) (α j)) (TangentSpace I (f (g (α j))))
          (curveDeriv 𝓘(ℂ) id (α j)) +
        k j • ContinuousLinearMap.inr ℂ (TangentSpace 𝓘(ℂ) (α j)) (TangentSpace I (f (g (α j))))
          (curveDeriv I f (g (α j))) := by
      refine hprod.trans ?_
      rw [hcomp_cd]
      apply Prod.ext <;> simp
    let ψ : ℂ → ℝ := fun w ↦ L (α j, f w)
      (ContinuousLinearMap.inl ℂ (TangentSpace 𝓘(ℂ) (α j)) (TangentSpace I (f w))
        (curveDeriv 𝓘(ℂ) id (α j)) +
      k j • ContinuousLinearMap.inr ℂ (TangentSpace 𝓘(ℂ) (α j)) (TangentSpace I (f w))
        (curveDeriv I f w))
    have hψ_eq : L (F (α j)) (curveDeriv (𝓘(ℂ).prod I) F (α j)) = ψ (p j) := by
      rw [hcd]
      exact congrArg ψ (hg_jet j).1
    rw [hψ_eq]
    exact hk j
  let Δ : Set ℂ := Metric.ball (0 : ℂ) 1
  let ℱ : Set (ℂ → ℂ × X) := {h | ∃ n : ℕ, h = fun z ↦ F ((n + 1 : ℂ) * z)}
  have hℱ_hol : ∀ h ∈ ℱ, MDifferentiableOn 𝓘(ℂ) (𝓘(ℂ).prod I) h Δ := by
    rintro _ ⟨n, rfl⟩
    exact (hF.comp (((differentiable_const ((n : ℂ) + 1)).mul
      differentiable_id).mdifferentiable)).mdifferentiableOn
  have hℱ_nn : ¬ IsNormalFamily Δ ℱ := by
    intro hNorm
    rw [isNormalFamily_iff] at hNorm
    let seq : ℕ → ℂ → ℂ × X := fun n z ↦ F ((n + 1 : ℂ) * z)
    obtain ⟨σ, G₀, hσ, hConv⟩ := hNorm seq (fun n ↦ ⟨n, rfl⟩)
    have hz₀ : (2⁻¹ : ℂ) ∈ Δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_ofNat]
      norm_num
    have hNormCont : Continuous (fun q : ℂ × X ↦ ‖q.1‖) :=
      continuous_norm.comp continuous_fst
    have hPt : Tendsto (fun m ↦ ‖(seq (σ m) (2⁻¹ : ℂ)).1‖)
        atTop (𝓝 ‖(G₀ (2⁻¹ : ℂ)).1‖) :=
      (hNormCont.tendsto _).comp (hConv.tendsto_at hz₀)
    have hEq : (fun m : ℕ ↦ ‖(seq (σ m) (2⁻¹ : ℂ)).1‖) =
        fun m : ℕ ↦ ((σ m : ℝ) + 1) / 2 := by
      ext m
      have hcast : ((σ m : ℂ) + 1) * (2⁻¹ : ℂ) = ((((σ m : ℝ) + 1) / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      have hpos : 0 ≤ ((σ m : ℝ) + 1) / 2 := by positivity
      simp only [seq, F, hcast, Complex.norm_real, Real.norm_of_nonneg hpos]
    rw [hEq] at hPt
    have hArgTop : Tendsto (fun m : ℕ ↦ ((σ m : ℝ) + 1) / 2) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
        refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
        have hm' : (N : ℝ) ≤ (σ m : ℝ) := Nat.cast_le.mpr (hm.trans (hσ.id_le m))
        linarith
    exact not_tendsto_nhds_of_tendsto_atTop hArgTop _ hPt
  have hℱ_ncd : ¬ ∃ seq : ℕ → ℂ → ℂ × X, (∀ j, seq j ∈ ℱ) ∧ IsCompactlyDivergent Δ seq :=
    not_exists_isCompactlyDivergent_of_fixed_point (y₀ := F 0)
      (Metric.mem_ball_self zero_lt_one) (by rintro _ ⟨_, rfl⟩; simp)
  intro hLim
  rw [isLengthLimitTypeOn_iff] at hLim
  obtain ⟨a, _, h, ρ, G, _, _, _, hhℱ, _, _, hBrody, hG_nc, hConv⟩ :=
    hLim ℱ hℱ_hol hℱ_nn hℱ_ncd
  choose m hm using hhℱ
  let c : ℕ → ℂ := fun j ↦ (m j + 1 : ℂ) * a j
  let r : ℕ → ℂ := fun j ↦ (m j + 1 : ℂ) * (ρ j : ℂ)
  have hrescale : ∀ (j : ℕ) (ξ : ℂ), h j (a j + ρ j * ξ) = F (c j + r j * ξ) := by
    intro j ξ
    rw [hm j]
    dsimp only [c, r]
    congr 1
    ring
  have hConvF : TendstoOnCompacts (fun j ξ ↦ F (c j + r j * ξ)) G Set.univ :=
    hConv.congr fun K _ _ ↦ Eventually.of_forall fun j ξ _ ↦ hrescale j ξ
  have hConv1 : TendstoOnCompacts (fun j ξ ↦ c j + r j * ξ) (Prod.fst ∘ G) Set.univ :=
    hConvF.comp_continuous continuous_fst
  let A : ℂ := (G 0).1
  let B : ℂ := (G 1).1 - A
  have hc_lim : Tendsto c atTop (𝓝 A) := by
    simpa [A] using hConv1.tendsto_at (Set.mem_univ (0 : ℂ))
  have hr_lim : Tendsto r atTop (𝓝 B) := by
    have h1 : Tendsto (fun j ↦ c j + r j) atTop (𝓝 (G 1).1) := by
      simpa using hConv1.tendsto_at (Set.mem_univ (1 : ℂ))
    simpa [B] using h1.sub hc_lim
  have hG_eq : ∀ ξ : ℂ, G ξ = F (A + B * ξ) := by
    intro ξ
    have haff : Tendsto (fun j ↦ c j + r j * ξ) atTop (𝓝 (A + B * ξ)) :=
      hc_lim.add (hr_lim.mul_const ξ)
    have hF_lim : Tendsto (fun j ↦ F (c j + r j * ξ)) atTop (𝓝 (F (A + B * ξ))) :=
      (hF.continuous.tendsto _).comp haff
    exact tendsto_nhds_unique (hConvF.tendsto_at (Set.mem_univ ξ)) hF_lim
  exact not_isLengthBrodyCurve_of_affine_reparam (𝓘(ℂ).prod I) hF hgrowth hBrody hG_nc hG_eq

/-- If a boundaryless Hausdorff complex manifold `X` (without assuming finite dimensionality or
second countability) contains a non-constant entire holomorphic curve, then `ℂ × X` is not of
length-limit type for any `L : LengthFunction (𝓘(ℂ).prod I) (ℂ × X)`. -/
theorem not_isLengthLimitType_complex_prod
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (L : LengthFunction (𝓘(ℂ).prod I) (ℂ × X)) :
    ¬ IsLengthLimitType (𝓘(ℂ).prod I) L := fun hLim ↦
  not_isLengthLimitTypeOn_complex_prod_unitBall I hentire L
    (((isLengthLimitType_iff (𝓘(ℂ).prod I)).mp hLim) (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball
      ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)))

/-- If a boundaryless Hausdorff complex manifold `X` (without assuming finite dimensionality or
second countability) contains a non-constant entire holomorphic curve, then `ℂˣ × X` is not of
length-limit type on the open unit disc `Metric.ball 0 1` for any `L : LengthFunction (𝓘(ℂ).prod I)
(ℂˣ × X)`. -/
theorem not_isLengthLimitTypeOn_unitsComplex_prod_unitBall
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (L : LengthFunction (𝓘(ℂ).prod I) (ℂˣ × X)) :
    ¬ IsLengthLimitTypeOn (𝓘(ℂ).prod I) L (Metric.ball (0 : ℂ) 1) := by
  classical
  obtain ⟨f, hf, hnc⟩ := hentire
  obtain ⟨p, hp⟩ := exists_seq_ne_zero_curveDeriv_ne_zero I hf hnc
  let α : ℕ → ℂ := quadNode
  let q : ℕ → ℂ := fun j ↦ Complex.log (α j)
  have hq_exp : ∀ j : ℕ, Complex.exp (q j) = α j :=
    fun j ↦ Complex.exp_log (quadNode_ne_zero j)
  let uVec (j : ℕ) : TangentSpace (𝓘(ℂ).prod I) (expUnit (q j), f (p j)) :=
    ContinuousLinearMap.inl ℂ (TangentSpace 𝓘(ℂ) (expUnit (q j))) (TangentSpace I (f (p j)))
      (curveDeriv 𝓘(ℂ) expUnit (q j))
  let vVec (j : ℕ) : TangentSpace (𝓘(ℂ).prod I) (expUnit (q j), f (p j)) :=
    α j • ContinuousLinearMap.inr ℂ (TangentSpace 𝓘(ℂ) (expUnit (q j))) (TangentSpace I (f (p j)))
      (curveDeriv I f (p j))
  have hv_ne : ∀ j : ℕ, vVec j ≠ 0 := fun j ↦
    smul_ne_zero (quadNode_ne_zero j) fun h0 ↦ (hp j).2 (congrArg Prod.snd h0)
  choose k hk using fun j : ℕ ↦
    L.exists_le_add_smul (expUnit (q j), f (p j)) (uVec j) (hv_ne j) ((j : ℝ) + 1)
  obtain ⟨g, hg, hg_jet⟩ := exists_holomorphic_jet_interpolation
    injective_quadNode quadNode_ne_zero summable_one_div_norm_quadNode p k
  let F : ℂ → ℂˣ × X := fun z ↦ (expUnit z, f (g (Complex.exp z)))
  let Φ : ℂˣ → ℂˣ × X := fun w ↦ (w, f (g (w : ℂ)))
  have hΦ_cont : Continuous Φ :=
    continuous_id.prodMk
      (hf.continuous.comp (hg.continuous.comp Units.isOpenEmbedding_val.continuous))
  have hF : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod I) F :=
    mdifferentiable_expUnit.prodMk
      (hf.comp (hg.comp Complex.differentiable_exp).mdifferentiable)
  have hgrowth : ∀ j : ℕ, (j : ℝ) + 1 ≤ L (F (q j)) (curveDeriv (𝓘(ℂ).prod I) F (q j)) := by
    intro j
    have hgexp_diff : DifferentiableAt ℂ (g ∘ Complex.exp) (q j) :=
      (hg (Complex.exp (q j))).comp (q j) Complex.differentiableAt_exp
    have hgexp_deriv : deriv (g ∘ Complex.exp) (q j) = k j * α j := by
      rw [deriv_comp (q j) (hg (Complex.exp (q j))) Complex.differentiableAt_exp,
        Complex.deriv_exp, hq_exp j, (hg_jet j).2]
    have hprod : curveDeriv (𝓘(ℂ).prod I) F (q j) =
        (curveDeriv 𝓘(ℂ) expUnit (q j), curveDeriv I (f ∘ (g ∘ Complex.exp)) (q j)) :=
      curveDeriv_prodMk 𝓘(ℂ) I (mdifferentiable_expUnit (q j))
        ((hf (g (Complex.exp (q j)))).comp (q j) hgexp_diff.mdifferentiableAt)
    have hcomp_cd : curveDeriv I (f ∘ (g ∘ Complex.exp)) (q j) =
        (k j * α j) • curveDeriv I f (g (Complex.exp (q j))) := by
      rw [curveDeriv_comp I hgexp_diff (hf (g (Complex.exp (q j)))), hgexp_deriv]
      rfl
    have hcd : curveDeriv (𝓘(ℂ).prod I) F (q j) =
        ContinuousLinearMap.inl ℂ (TangentSpace 𝓘(ℂ) (expUnit (q j)))
          (TangentSpace I (f (g (Complex.exp (q j))))) (curveDeriv 𝓘(ℂ) expUnit (q j)) +
        k j • (α j • ContinuousLinearMap.inr ℂ (TangentSpace 𝓘(ℂ) (expUnit (q j)))
          (TangentSpace I (f (g (Complex.exp (q j)))))
          (curveDeriv I f (g (Complex.exp (q j))))) := by
      refine hprod.trans ?_
      rw [hcomp_cd]
      apply Prod.ext <;> simp [mul_smul]
    let ψ : ℂ → ℝ := fun w ↦ L (expUnit (q j), f w)
      (ContinuousLinearMap.inl ℂ (TangentSpace 𝓘(ℂ) (expUnit (q j))) (TangentSpace I (f w))
        (curveDeriv 𝓘(ℂ) expUnit (q j)) +
      k j • (α j • ContinuousLinearMap.inr ℂ (TangentSpace 𝓘(ℂ) (expUnit (q j)))
        (TangentSpace I (f w)) (curveDeriv I f w)))
    have hψ_eq : L (F (q j)) (curveDeriv (𝓘(ℂ).prod I) F (q j)) = ψ (p j) := by
      rw [hcd]
      exact congrArg ψ (by rw [hq_exp j, (hg_jet j).1])
    rw [hψ_eq]
    exact hk j
  let Δ : Set ℂ := Metric.ball (0 : ℂ) 1
  let ℱ : Set (ℂ → ℂˣ × X) := {h | ∃ n : ℕ, h = fun z ↦ F ((n + 1 : ℂ) * z)}
  have hℱ_hol : ∀ h ∈ ℱ, MDifferentiableOn 𝓘(ℂ) (𝓘(ℂ).prod I) h Δ := by
    rintro _ ⟨n, rfl⟩
    exact (hF.comp (((differentiable_const ((n : ℂ) + 1)).mul
      differentiable_id).mdifferentiable)).mdifferentiableOn
  have hℱ_nn : ¬ IsNormalFamily Δ ℱ := by
    intro hNorm
    rw [isNormalFamily_iff] at hNorm
    let seq : ℕ → ℂ → ℂˣ × X := fun n z ↦ F ((n + 1 : ℂ) * z)
    obtain ⟨σ, G₀, hσ, hConv⟩ := hNorm seq (fun n ↦ ⟨n, rfl⟩)
    have hz₀ : (2⁻¹ : ℂ) ∈ Δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_ofNat]
      norm_num
    have hNormCont : Continuous (fun q : ℂˣ × X ↦ ‖(q.1 : ℂ)‖) :=
      continuous_norm.comp (Units.isOpenEmbedding_val.continuous.comp continuous_fst)
    have hPt : Tendsto (fun m ↦ ‖((seq (σ m) (2⁻¹ : ℂ)).1 : ℂ)‖)
        atTop (𝓝 ‖((G₀ (2⁻¹ : ℂ)).1 : ℂ)‖) :=
      (hNormCont.tendsto _).comp (hConv.tendsto_at hz₀)
    have hEq : (fun m : ℕ ↦ ‖((seq (σ m) (2⁻¹ : ℂ)).1 : ℂ)‖) =
        fun m : ℕ ↦ Real.exp (((σ m : ℝ) + 1) / 2) := by
      ext m
      have hre : (((σ m : ℂ) + 1) * (2⁻¹ : ℂ)).re = ((σ m : ℝ) + 1) / 2 := by
        have hcast : ((σ m : ℂ) + 1) * (2⁻¹ : ℂ) = ((((σ m : ℝ) + 1) / 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast, Complex.ofReal_re]
      simp [seq, F, Complex.norm_exp, hre]
    rw [hEq] at hPt
    have hArgTop : Tendsto (fun m : ℕ ↦ ((σ m : ℝ) + 1) / 2) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * M)
        refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
        have hm' : (N : ℝ) ≤ (σ m : ℝ) := Nat.cast_le.mpr (hm.trans (hσ.id_le m))
        linarith
    exact not_tendsto_nhds_of_tendsto_atTop (Real.tendsto_exp_atTop.comp hArgTop) _ hPt
  have hℱ_ncd : ¬ ∃ seq : ℕ → ℂ → ℂˣ × X, (∀ j, seq j ∈ ℱ) ∧ IsCompactlyDivergent Δ seq :=
    not_exists_isCompactlyDivergent_of_fixed_point (y₀ := F 0)
      (Metric.mem_ball_self zero_lt_one) (by rintro _ ⟨_, rfl⟩; simp)
  intro hLim
  rw [isLengthLimitTypeOn_iff] at hLim
  obtain ⟨a, _, h, ρ, G, _, _, _, hhℱ, _, _, hBrody, hG_nc, hConv⟩ :=
    hLim ℱ hℱ_hol hℱ_nn hℱ_ncd
  choose m hm using hhℱ
  let c : ℕ → ℂ := fun j ↦ (m j + 1 : ℂ) * a j
  let r : ℕ → ℂ := fun j ↦ (m j + 1 : ℂ) * (ρ j : ℂ)
  have hrescale : ∀ (j : ℕ) (ξ : ℂ), h j (a j + ρ j * ξ) = F (c j + r j * ξ) := by
    intro j ξ
    rw [hm j]
    dsimp only [c, r]
    congr 1
    ring
  have hConvF : TendstoOnCompacts (fun j ξ ↦ F (c j + r j * ξ)) G Set.univ :=
    hConv.congr fun K _ _ ↦ Eventually.of_forall fun j ξ _ ↦ hrescale j ξ
  let uSeq : ℕ → ℂ → ℂ := fun j ξ ↦ Complex.exp (c j + r j * ξ)
  let u : ℂ → ℂ := fun ξ ↦ ((G ξ).1 : ℂ)
  have hπ_cont : Continuous (fun w : ℂˣ × X ↦ (w.1 : ℂ)) :=
    Units.isOpenEmbedding_val.continuous.comp continuous_fst
  have hConvU : TendstoOnCompacts uSeq u Set.univ :=
    hConvF.comp_continuous hπ_cont
  have hLocUnif : TendstoLocallyUniformlyOn uSeq u atTop Set.univ :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
      (tendstoOnCompacts_iff_continuousOn_and_tendstoUniformlyOn.mp hConvU).2
  have huSeq_diff : ∀ j : ℕ, DifferentiableOn ℂ (uSeq j) Set.univ := fun j ↦
    (Complex.differentiable_exp.comp
      ((differentiable_const (c j)).add
        ((differentiable_const (r j)).mul differentiable_id))).differentiableOn
  have hDerivUnif : TendstoLocallyUniformlyOn (deriv ∘ uSeq) (deriv u) atTop Set.univ :=
    hLocUnif.deriv (Eventually.of_forall huSeq_diff) isOpen_univ
  have hu0_ne : u 0 ≠ 0 := Units.ne_zero (G 0).1
  have hc_exp_lim : Tendsto (fun j ↦ Complex.exp (c j)) atTop (𝓝 (u 0)) := by
    simpa [uSeq] using hLocUnif.tendsto_at (Set.mem_univ (0 : ℂ))
  have hderiv0_eq : ∀ j : ℕ, deriv (uSeq j) 0 = Complex.exp (c j) * r j := by
    intro j
    have hd : HasDerivAt (uSeq j) (Complex.exp (c j + r j * 0) * (r j * 1)) 0 := by
      simpa [uSeq] using (((hasDerivAt_id (0 : ℂ)).const_mul (r j)).const_add (c j)).cexp
    simpa using hd.deriv
  have hderiv0_lim : Tendsto (fun j ↦ Complex.exp (c j) * r j) atTop (𝓝 (deriv u 0)) := by
    simpa only [Function.comp_def, hderiv0_eq] using hDerivUnif.tendsto_at (Set.mem_univ (0 : ℂ))
  let A : ℂ := Complex.log (u 0)
  let B : ℂ := deriv u 0 / u 0
  have hA_exp : Complex.exp A = u 0 := Complex.exp_log hu0_ne
  have hr_lim : Tendsto r atTop (𝓝 B) := by
    have hdiv := hderiv0_lim.div hc_exp_lim hu0_ne
    refine hdiv.congr fun j ↦ ?_
    exact mul_div_cancel_left₀ (r j) (Complex.exp_ne_zero (c j))
  have hG_eq : ∀ ξ : ℂ, G ξ = F (A + B * ξ) := by
    intro ξ
    have hexp_lim : Tendsto (fun j ↦ Complex.exp (c j + r j * ξ))
        atTop (𝓝 (Complex.exp (A + B * ξ))) := by
      have hmul : Tendsto (fun j ↦ Complex.exp (c j) * Complex.exp (r j * ξ))
          atTop (𝓝 (u 0 * Complex.exp (B * ξ))) :=
        hc_exp_lim.mul ((Complex.continuous_exp.tendsto _).comp (hr_lim.mul_const ξ))
      have htarget : u 0 * Complex.exp (B * ξ) = Complex.exp (A + B * ξ) := by
        rw [← hA_exp, ← Complex.exp_add]
      rw [htarget] at hmul
      exact hmul.congr fun j ↦ (Complex.exp_add (c j) (r j * ξ)).symm
    have hunit_lim : Tendsto (fun j ↦ expUnit (c j + r j * ξ))
        atTop (𝓝 (expUnit (A + B * ξ))) :=
      Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr hexp_lim
    have hF_lim : Tendsto (fun j ↦ F (c j + r j * ξ)) atTop (𝓝 (F (A + B * ξ))) :=
      (hΦ_cont.tendsto (expUnit (A + B * ξ))).comp hunit_lim
    exact tendsto_nhds_unique (hConvF.tendsto_at (Set.mem_univ ξ)) hF_lim
  exact not_isLengthBrodyCurve_of_affine_reparam (𝓘(ℂ).prod I) hF hgrowth hBrody hG_nc hG_eq

/-- If a boundaryless Hausdorff complex manifold `X` (without assuming finite dimensionality or
second countability) contains a non-constant entire holomorphic curve, then `ℂˣ × X` is not of
length-limit type for any `L : LengthFunction (𝓘(ℂ).prod I) (ℂˣ × X)`. -/
theorem not_isLengthLimitType_unitsComplex_prod
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (L : LengthFunction (𝓘(ℂ).prod I) (ℂˣ × X)) :
    ¬ IsLengthLimitType (𝓘(ℂ).prod I) L := fun hLim ↦
  not_isLengthLimitTypeOn_unitsComplex_prod_unitBall I hentire L
    (((isLengthLimitType_iff (𝓘(ℂ).prod I)).mp hLim) (Metric.ball (0 : ℂ) 1) Metric.isOpen_ball
      ((convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)))

end LengthLimitNonExistence

/-! ### 4. Main theorem for Hermitian metrics on `ℂ × X` and `ℂˣ × X` -/

section MainHermitianResult

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X] [T2Space X]

/-- If `X` contains a non-constant entire holomorphic curve, then `ℂ × X` is not of $E$-limit type
on `Metric.ball 0 1` for any smooth Hermitian metric `E` on `ℂ × X`. -/
theorem not_isELimitTypeOn_complex_prod_unitBall
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ).prod I).restrictScalars ℝ) ∞
      (ℂ × EX)
      (TangentSpace ((𝓘(ℂ).prod I).restrictScalars ℝ) : ℂ × X → Type _))
    (hE : IsHermitianMetric (𝓘(ℂ).prod I) E) :
    ¬ IsELimitTypeOn (𝓘(ℂ).prod I) E (Metric.ball (0 : ℂ) 1) := by
  rw [← isLengthLimitTypeOn_hermitianToLengthFunction_iff (𝓘(ℂ).prod I) hE]
  exact not_isLengthLimitTypeOn_complex_prod_unitBall I hentire
    (hermitianToLengthFunction (𝓘(ℂ).prod I) E hE)

/-- If a boundaryless Hausdorff complex manifold `X` contains a non-constant entire holomorphic
curve, then `ℂ × X` is not of $E$-limit type for any smooth Hermitian metric `E` on `ℂ × X`. -/
theorem not_isELimitType_complex_prod
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ).prod I).restrictScalars ℝ) ∞
      (ℂ × EX)
      (TangentSpace ((𝓘(ℂ).prod I).restrictScalars ℝ) : ℂ × X → Type _))
    (hE : IsHermitianMetric (𝓘(ℂ).prod I) E) :
    ¬ IsELimitType (𝓘(ℂ).prod I) E := by
  rw [← isLengthLimitType_hermitianToLengthFunction_iff (𝓘(ℂ).prod I) hE]
  exact not_isLengthLimitType_complex_prod I hentire
    (hermitianToLengthFunction (𝓘(ℂ).prod I) E hE)

/-- If `X` contains a non-constant entire holomorphic curve, then `ℂˣ × X` is not of $E$-limit type
on `Metric.ball 0 1` for any smooth Hermitian metric `E` on `ℂˣ × X`. -/
theorem not_isELimitTypeOn_unitsComplex_prod_unitBall
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ).prod I).restrictScalars ℝ) ∞
      (ℂ × EX)
      (TangentSpace ((𝓘(ℂ).prod I).restrictScalars ℝ) : ℂˣ × X → Type _))
    (hE : IsHermitianMetric (𝓘(ℂ).prod I) E) :
    ¬ IsELimitTypeOn (𝓘(ℂ).prod I) E (Metric.ball (0 : ℂ) 1) := by
  rw [← isLengthLimitTypeOn_hermitianToLengthFunction_iff (𝓘(ℂ).prod I) hE]
  exact not_isLengthLimitTypeOn_unitsComplex_prod_unitBall I hentire
    (hermitianToLengthFunction (𝓘(ℂ).prod I) E hE)

/-- If a boundaryless Hausdorff complex manifold `X` contains a non-constant entire holomorphic
curve, then `ℂˣ × X` is not of $E$-limit type for any smooth Hermitian metric `E` on `ℂˣ × X`. -/
theorem not_isELimitType_unitsComplex_prod
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂)
    (E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ).prod I).restrictScalars ℝ) ∞
      (ℂ × EX)
      (TangentSpace ((𝓘(ℂ).prod I).restrictScalars ℝ) : ℂˣ × X → Type _))
    (hE : IsHermitianMetric (𝓘(ℂ).prod I) E) :
    ¬ IsELimitType (𝓘(ℂ).prod I) E := by
  rw [← isLengthLimitType_hermitianToLengthFunction_iff (𝓘(ℂ).prod I) hE]
  exact not_isLengthLimitType_unitsComplex_prod I hentire
    (hermitianToLengthFunction (𝓘(ℂ).prod I) E hE)

/-- **Main non-existence theorem for product manifolds**: if a boundaryless Hausdorff complex
manifold `X` contains a non-constant entire holomorphic curve $f : \mathbb{C} \to X$, then neither
$\mathbb{C} \times X$ nor $\mathbb{C}^\times \times X$ is of $E$-limit type for any smooth Hermitian
metric `E` on $\mathbb{C} \times X$ or $\mathbb{C}^\times \times X$ respectively. -/
theorem not_isELimitType_prod_of_exists_entire_curve
    (hentire : ∃ f : ℂ → X, MDifferentiable 𝓘(ℂ) I f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) :
    (∀ E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ).prod I).restrictScalars ℝ) ∞
        (ℂ × EX)
        (TangentSpace ((𝓘(ℂ).prod I).restrictScalars ℝ) : ℂ × X → Type _),
      IsHermitianMetric (𝓘(ℂ).prod I) E → ¬ IsELimitType (𝓘(ℂ).prod I) E) ∧
    (∀ E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ).prod I).restrictScalars ℝ) ∞
        (ℂ × EX)
        (TangentSpace ((𝓘(ℂ).prod I).restrictScalars ℝ) : ℂˣ × X → Type _),
      IsHermitianMetric (𝓘(ℂ).prod I) E → ¬ IsELimitType (𝓘(ℂ).prod I) E) :=
  ⟨not_isELimitType_complex_prod I hentire, not_isELimitType_unitsComplex_prod I hentire⟩

end MainHermitianResult

/-! ### 5. Non-existence of limit type on $\mathbb{C}^n$ ($n \ge 2$) -/

section ComplexSpace

/-- Continuous $\mathbb{C}$-linear isomorphism splitting
$\mathbb{C} \times \mathbb{C}^{n-1} \simeq \mathbb{C}^n$ for $n \ge 1$ along the zeroth coordinate
and the remaining $n - 1$ coordinates. -/
def complexProdSplit (n : ℕ) (hn : 1 ≤ n) : (ℂ × (Fin (n - 1) → ℂ)) ≃L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin n ↦
      if h0 : i.val = 0 then ContinuousLinearMap.fst ℂ ℂ (Fin (n - 1) → ℂ)
      else (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n - 1) ↦ ℂ)
        ⟨i.val - 1, by omega⟩).comp (ContinuousLinearMap.snd ℂ ℂ (Fin (n - 1) → ℂ)))
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) ⟨0, by omega⟩).prod
      (ContinuousLinearMap.pi fun j : Fin (n - 1) ↦
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) ⟨j.val + 1, by omega⟩))
    (fun p ↦ by ext <;> simp)
    (fun v ↦ by
      ext i
      dsimp
      split_ifs with h0
      · exact congrArg v (Fin.ext h0.symm)
      · exact congrArg v (Fin.ext (by dsimp; omega)))

@[simp, grind =]
theorem complexProdSplit_apply (n : ℕ) (hn : 1 ≤ n) (p : ℂ × (Fin (n - 1) → ℂ)) (i : Fin n) :
    complexProdSplit n hn p i =
      if h0 : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩ := by
  simp only [complexProdSplit, ContinuousLinearEquiv.equivOfInverse_apply,
    ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem complexProdSplit_symm_apply (n : ℕ) (hn : 1 ≤ n) (v : Fin n → ℂ) :
    (complexProdSplit n hn).symm v =
      (v ⟨0, by omega⟩, fun j : Fin (n - 1) ↦ v ⟨j.val + 1, by omega⟩) := by rfl

/-- `complexProdSplit n hn` is smooth of order `∞` between the product complex manifold
$\mathbb{C} \times \mathbb{C}^{n-1}$ and $\mathbb{C}^n$. -/
theorem contMDiff_complexProdSplit (n : ℕ) (hn : 1 ≤ n) :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ, Fin (n - 1) → ℂ)) 𝓘(ℂ, Fin n → ℂ) ∞ (complexProdSplit n hn) := by
  rw [contMDiff_pi_module_iff]
  intro i
  by_cases h0 : i.val = 0
  · have heq : (fun p : ℂ × (Fin (n - 1) → ℂ) ↦ complexProdSplit n hn p i) = Prod.fst := by
      ext p
      simp [h0]
    rw [heq]
    exact contMDiff_fst
  · have heq : (fun p : ℂ × (Fin (n - 1) → ℂ) ↦ complexProdSplit n hn p i) =
        (fun w : Fin (n - 1) → ℂ ↦ w ⟨i.val - 1, by omega⟩) ∘ Prod.snd := by
      ext p
      simp [h0]
    rw [heq]
    exact (contMDiff_iff_contDiff.mpr
      (contDiff_apply ℂ (fun _ : Fin (n - 1) ↦ ℂ) ⟨i.val - 1, by omega⟩)).comp contMDiff_snd

/-- `(complexProdSplit n hn).symm` is smooth of order `∞` between $\mathbb{C}^n$ and the product
complex manifold $\mathbb{C} \times \mathbb{C}^{n-1}$. -/
theorem contMDiff_complexProdSplit_symm (n : ℕ) (hn : 1 ≤ n) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) (𝓘(ℂ).prod 𝓘(ℂ, Fin (n - 1) → ℂ)) ∞
      (complexProdSplit n hn).symm := by
  have h1 : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ∞
      (fun v : Fin n → ℂ ↦ v ⟨0, by omega⟩) :=
    contMDiff_iff_contDiff.mpr (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) ⟨0, by omega⟩)
  have h2 : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n - 1) → ℂ) ∞
      (fun v : Fin n → ℂ ↦ fun j : Fin (n - 1) ↦ v ⟨j.val + 1, by omega⟩) :=
    contMDiff_iff_contDiff.mpr (contDiff_pi.mpr fun j ↦
      contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) ⟨j.val + 1, by omega⟩)
  exact h1.prodMk h2

/-- **Non-existence of length-limit type on $\mathbb{C}^n$ ($n \ge 2$)**: for every $n \ge 2$ and
any length function `L` on $\mathbb{C}^n$, $\mathbb{C}^n$ is not of `L`-limit type. -/
theorem not_isLengthLimitType_complexSpace {n : ℕ} (hn : 2 ≤ n)
    (L : LengthFunction 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)) :
    ¬ IsLengthLimitType 𝓘(ℂ, Fin n → ℂ) L := by
  have hn1 : 1 ≤ n := by omega
  have hentire : ∃ f : ℂ → (Fin (n - 1) → ℂ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n - 1) → ℂ) f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ :=
    ⟨fun z _ ↦ z, (differentiable_pi.2 fun _ ↦ differentiable_id).mdifferentiable,
      0, 1, fun h ↦ zero_ne_one (congrFun h ⟨0, by omega⟩)⟩
  have hinj : ∀ p, Function.Injective
      (mfderiv (𝓘(ℂ).prod 𝓘(ℂ, Fin (n - 1) → ℂ)) 𝓘(ℂ, Fin n → ℂ)
        (complexProdSplit n hn1) p) :=
    injective_mfderiv_of_leftInverse (𝓘(ℂ).prod 𝓘(ℂ, Fin (n - 1) → ℂ)) 𝓘(ℂ, Fin n → ℂ)
      (contMDiff_complexProdSplit n hn1) (contMDiff_complexProdSplit_symm n hn1)
      (complexProdSplit n hn1).left_inv
  rw [← isLengthLimitType_pullback_iff (𝓘(ℂ).prod 𝓘(ℂ, Fin (n - 1) → ℂ)) 𝓘(ℂ, Fin n → ℂ) L
    (contMDiff_complexProdSplit n hn1) (contMDiff_complexProdSplit_symm n hn1)
    (complexProdSplit n hn1).left_inv (complexProdSplit n hn1).right_inv hinj]
  exact not_isLengthLimitType_complex_prod 𝓘(ℂ, Fin (n - 1) → ℂ) hentire _

/-- **Non-existence of $E$-limit type on $\mathbb{C}^n$ ($n \ge 2$)**: for every $n \ge 2$ and any
smooth Hermitian metric `E` on $\mathbb{C}^n$, $\mathbb{C}^n$ is not of $E$-limit type. -/
theorem not_isELimitType_complexSpace {n : ℕ} (hn : 2 ≤ n)
    (E : Bundle.ContMDiffRiemannianMetric
      ((𝓘(ℂ, Fin n → ℂ) : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ)).restrictScalars ℝ) ∞
      (Fin n → ℂ)
      (TangentSpace
        ((𝓘(ℂ, Fin n → ℂ) : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ)).restrictScalars ℝ) :
        (Fin n → ℂ) → Type _))
    (hE : IsHermitianMetric 𝓘(ℂ, Fin n → ℂ) E) :
    ¬ IsELimitType 𝓘(ℂ, Fin n → ℂ) E := by
  rw [← isLengthLimitType_hermitianToLengthFunction_iff 𝓘(ℂ, Fin n → ℂ) hE]
  exact not_isLengthLimitType_complexSpace hn (hermitianToLengthFunction 𝓘(ℂ, Fin n → ℂ) E hE)

end ComplexSpace

/-! ### 6. $(\mathbb{C}^\ast)^2$ with the Fubini–Study metric from $\mathbb{C}\mathbb{P}^2$ -/

section FubiniStudyTorus

private lemma fubiniStudyForm_eval₂_neg_J (N : ℕ) (p : TauCeti.ComplexProjectiveSpace N)
    (u v : TangentSpace 𝓘(ℝ, Fin N → ℂ) p) :
    (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).eval₂ p
        (-TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (TauCeti.ComplexProjectiveSpace N) p u) v =
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).eval₂ p u
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (TauCeti.ComplexProjectiveSpace N) p v) := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
    (TauCeti.ComplexProjectiveSpace N)
  have hinv := (TauCeti.SmoothTwoForm.invariant_iff.mp
    (PaperLib.Geometry.Complex.ComplexProjectiveSpace.invariant_fubiniStudyForm N)) p u (J p v)
  rw [J.apply_apply, TauCeti.SmoothBundleForm.eval₂_neg_right,
    ← TauCeti.SmoothBundleForm.eval₂_neg_left] at hinv
  exact hinv

private lemma fubiniStudyFlatComp_apply (N : ℕ) (p : TauCeti.ComplexProjectiveSpace N)
    (u v : TangentSpace 𝓘(ℝ, Fin N → ℂ) p) :
    ((PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).flatComp
        (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (TauCeti.ComplexProjectiveSpace N)).toEndomorphism)) p u v =
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).eval₂ p u
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (TauCeti.ComplexProjectiveSpace N) p v) := by
  rw [TauCeti.SmoothTwoForm.flatComp_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
    ContinuousLinearMap.comp_apply, neg_apply, TauCeti.SmoothTwoForm.flat_apply]
  exact fubiniStudyForm_eval₂_neg_J N p u v

private lemma fubiniStudyBilinear_mem_positiveDefinite (N : ℕ) :
    ((PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).flatComp
        (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (TauCeti.ComplexProjectiveSpace N)).toEndomorphism)) ∈
      TauCeti.Manifold.positiveDefiniteBilinearSections
        𝓘(ℝ, Fin N → ℂ) ∞ (Fin N → ℂ)
        (TangentSpace 𝓘(ℝ, Fin N → ℂ) : TauCeti.ComplexProjectiveSpace N → Type _) := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
    (TauCeti.ComplexProjectiveSpace N)
  rw [TauCeti.Manifold.mem_positiveDefiniteBilinearSections]
  refine ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).mpr fun p u v ↦ ?_,
    fun p u hu ↦ ?_⟩
  · rw [fubiniStudyFlatComp_apply, fubiniStudyFlatComp_apply]
    have hinv := (TauCeti.SmoothTwoForm.invariant_iff.mp
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.invariant_fubiniStudyForm N)) p (J p v) u
    rw [J.apply_apply, TauCeti.SmoothBundleForm.eval₂_neg_left,
      ← TauCeti.SmoothBundleForm.eval₂_swap] at hinv
    rw [TauCeti.SmoothBundleForm.eval₂_swap _ p u (J p v),
      TauCeti.SmoothBundleForm.eval₂_swap _ p v (J p u), hinv]
  · rw [fubiniStudyFlatComp_apply]
    exact (TauCeti.SmoothTwoForm.tames_iff.mp
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.tames_fubiniStudyForm N)) p u hu

private def fubiniStudyMetricReal (N : ℕ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin N → ℂ) ∞ (Fin N → ℂ)
      (TangentSpace 𝓘(ℝ, Fin N → ℂ) : TauCeti.ComplexProjectiveSpace N → Type _) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ((PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).flatComp
      (-(TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
        (TauCeti.ComplexProjectiveSpace N)).toEndomorphism))
    (fubiniStudyBilinear_mem_positiveDefinite N)

private def fubiniStudyInnerRestrict (N : ℕ) (b : TauCeti.ComplexProjectiveSpace N) :
    TangentSpace
      ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ) b →L[ℝ]
    TangentSpace
      ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ) b →L[ℝ]
      ℝ :=
  (fubiniStudyMetricReal N).inner b

/-- The canonical **Fubini–Study Riemannian metric**
$g_{\mathrm{FS}}(u, v) = \omega_{\mathrm{FS}}(u, Jv)$ on $\mathbb{C}\mathbb{P}^N$ associated to
`TauCeti.ComplexProjectiveSpace.fubiniStudyForm N`. -/
def fubiniStudyMetric (N : ℕ) :
    Bundle.ContMDiffRiemannianMetric
      ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ) ∞
      (Fin N → ℂ)
      (TangentSpace
        ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ) :
        TauCeti.ComplexProjectiveSpace N → Type _) where
  inner := fubiniStudyInnerRestrict N
  symm := (fubiniStudyMetricReal N).symm
  pos := (fubiniStudyMetricReal N).pos
  isVonNBounded := (fubiniStudyMetricReal N).isVonNBounded
  contMDiff b₀ := by
    rw [contMDiffAt_section_iff]
    nth_rw 1 [modelWithCornersSelf_restrictScalars ℝ]
    have h0 := (contMDiffAt_section_iff b₀).mp ((fubiniStudyMetricReal N).contMDiff b₀)
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (Fin N → ℂ) b₀).open_source.mem_nhds
      (mem_chart_source (Fin N → ℂ) b₀)] with b hb
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hsymm1 :
        (trivializationAt (Fin N → ℂ)
          (TangentSpace
            ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ))
          b₀).symmL ℝ b =
          tangentCoordChange 𝓘(ℝ, Fin N → ℂ) b₀ b b := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hb]
      change tangentCoordChange
        ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ)
        b₀ b b = tangentCoordChange 𝓘(ℝ, Fin N → ℂ) b₀ b b
      have hz1 : b ∈
          (extChartAt
            ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ)
            b₀).source ∩
          (extChartAt
            ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ)
            b).source := by
        simpa [extChartAt] using hb
      have hz2 : b ∈ (extChartAt 𝓘(ℝ, Fin N → ℂ) b₀).source ∩
          (extChartAt 𝓘(ℝ, Fin N → ℂ) b).source := by
        simpa [extChartAt] using hb
      have htc1 := hasFDerivWithinAt_tangentCoordChange hz1
      have htc2 := hasFDerivWithinAt_tangentCoordChange hz2
      rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ,
        ModelWithCorners.extChartAt_restrictScalars,
        ModelWithCorners.extChartAt_restrictScalars] at htc1
      rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at htc2
      exact htc1.unique htc2
    have hsymm2 :
        (trivializationAt (Fin N → ℂ) (TangentSpace 𝓘(ℝ, Fin N → ℂ)) b₀).symmL ℝ b =
          tangentCoordChange 𝓘(ℝ, Fin N → ℂ) b₀ b b :=
      TangentBundle.symmL_trivializationAt_eq_core hb
    simp [fubiniStudyInnerRestrict, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      Trivialization.linearMapAt_apply, TangentBundle.trivializationAt_baseSet, hb, hsymm1, hsymm2]
    rfl

@[simp, grind =]
theorem fubiniStudyMetric_inner (N : ℕ) (p : TauCeti.ComplexProjectiveSpace N)
    (u v : TangentSpace
      ((𝓘(ℂ, Fin N → ℂ) : ModelWithCorners ℂ (Fin N → ℂ) (Fin N → ℂ)).restrictScalars ℝ) p) :
    (fubiniStudyMetric N).inner p u v =
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).eval₂ p u
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (TauCeti.ComplexProjectiveSpace N) p v) := by
  let u₀ : TangentSpace 𝓘(ℝ, Fin N → ℂ) p := u
  let v₀ : TangentSpace 𝓘(ℝ, Fin N → ℂ) p := v
  exact (Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ p u₀ v₀).trans
    (fubiniStudyFlatComp_apply N p u₀ v₀)

/-- `fubiniStudyMetric N` is a Hermitian metric on $\mathbb{C}\mathbb{P}^N$. -/
theorem isHermitianMetric_fubiniStudyMetric (N : ℕ) :
    IsHermitianMetric 𝓘(ℂ, Fin N → ℂ) (fubiniStudyMetric N) := by
  have hiff := isHermitianMetric_self_iff_isRiemannianHermitian (fubiniStudyMetric N)
    (fubiniStudyMetricReal N) (fun _ _ _ ↦ rfl)
  dsimp only at hiff
  rw [hiff]
  let _ : RiemannianBundle
      (fun x : TauCeti.ComplexProjectiveSpace N ↦ TangentSpace 𝓘(ℝ, Fin N → ℂ) x) :=
    ⟨(fubiniStudyMetricReal N).toRiemannianMetric⟩
  rw [TauCeti.SmoothAlmostComplexStructure.isRiemannianHermitian_iff]
  intro p u v
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
    (TauCeti.ComplexProjectiveSpace N)
  have hL : (fubiniStudyMetricReal N).inner p (J p u) (J p v) =
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).eval₂ p
        (J p u) (J p (J p v)) :=
    (Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ p _ _).trans
      (fubiniStudyFlatComp_apply N p _ _)
  have hR : (fubiniStudyMetricReal N).inner p u v =
      (PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm N).eval₂ p u
        (J p v) :=
    (Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ p _ _).trans
      (fubiniStudyFlatComp_apply N p _ _)
  change (fubiniStudyMetricReal N).inner p (J p u) (J p v) = (fubiniStudyMetricReal N).inner p u v
  rw [hL, hR]
  exact (TauCeti.SmoothTwoForm.invariant_iff.mp
    (PaperLib.Geometry.Complex.ComplexProjectiveSpace.invariant_fubiniStudyForm N)) p u (J p v)

/-- Canonical open holomorphic embedding of the algebraic torus $(\mathbb{C}^\times)^2$ into
$\mathbb{C}\mathbb{P}^2$ as $[1 : z_1 : z_2]$ via the zeroth homogeneous affine chart. -/
def torusToProjectivePlane (p : ℂˣ × ℂˣ) : TauCeti.ComplexProjectiveSpace 2 :=
  (TauCeti.ComplexProjectiveSpace.affineChart 0).symm ![(p.1 : ℂ), (p.2 : ℂ)]

/-- Explicit unfolding formula for `torusToProjectivePlane`. -/
theorem torusToProjectivePlane_def (p : ℂˣ × ℂˣ) :
    torusToProjectivePlane p =
      (TauCeti.ComplexProjectiveSpace.affineChart 0).symm ![(p.1 : ℂ), (p.2 : ℂ)] := by rfl

/-- `torusToProjectivePlane` is smooth of order `∞` as a holomorphic map from
$\mathbb{C}^\times \times \mathbb{C}^\times$ into $\mathbb{C}\mathbb{P}^2$. -/
theorem contMDiff_torusToProjectivePlane :
    ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) ∞ torusToProjectivePlane := by
  have hval : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (Units.val : ℂˣ → ℂ) :=
    contMDiff_isOpenEmbedding (I := 𝓘(ℂ)) (n := ∞) (Units.isOpenEmbedding_val (R := ℂ))
  have hcoord : ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) ∞
      (fun p : ℂˣ × ℂˣ ↦ (![(p.1 : ℂ), (p.2 : ℂ)] : Fin 2 → ℂ)) := by
    rw [contMDiff_pi_module_iff]
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, Matrix.cons_val_zero, Function.comp_def] using
        hval.comp contMDiff_fst
    · simpa only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_def] using
        hval.comp contMDiff_snd
  exact (TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm 0 ∞).comp hcoord

/-- The complex differential `mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) torusToProjectivePlane p` is
injective at every point $p \in (\mathbb{C}^\times)^2$. -/
theorem injective_mfderiv_torusToProjectivePlane (p : ℂˣ × ℂˣ) :
    Function.Injective
      (mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) torusToProjectivePlane p) := by
  let eU := Units.isOpenEmbedding_val (R := ℂ)
  let invU : ℂ → ℂˣ := (eU.toOpenPartialHomeomorph (Units.val : ℂˣ → ℂ)).symm
  let ret : TauCeti.ComplexProjectiveSpace 2 → ℂˣ × ℂˣ := fun q ↦
    (invU (TauCeti.ComplexProjectiveSpace.affineChart 0 q 0),
     invU (TauCeti.ComplexProjectiveSpace.affineChart 0 q 1))
  have htgt : ∀ w : Fin 2 → ℂ,
      w ∈ (TauCeti.ComplexProjectiveSpace.affineChart 0).target := fun w ↦ by
    rw [TauCeti.ComplexProjectiveSpace.affineChart_target]
    exact Set.mem_univ w
  have hp_mem : torusToProjectivePlane p ∈ TauCeti.ComplexProjectiveSpace.affineOpen 0 := by
    rw [← TauCeti.ComplexProjectiveSpace.affineChart_source]
    exact (TauCeti.ComplexProjectiveSpace.affineChart 0).map_target (htgt _)
  have hchart_at : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞
      (TauCeti.ComplexProjectiveSpace.affineChart 0) (torusToProjectivePlane p) :=
    (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart 0 ∞).contMDiffAt
      ((TauCeti.ComplexProjectiveSpace.isOpen_affineOpen 0).mem_nhds hp_mem)
  have hchart_eval : TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane p) =
      ![(p.1 : ℂ), (p.2 : ℂ)] :=
    (TauCeti.ComplexProjectiveSpace.affineChart 0).right_inv (htgt _)
  have hinvU_on : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ invU (Set.range (Units.val : ℂˣ → ℂ)) :=
    contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℂ)) (n := ∞) eU
  have hret1 : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ∞
      (fun q ↦ invU (TauCeti.ComplexProjectiveSpace.affineChart 0 q 0))
      (torusToProjectivePlane p) := by
    have hmem1 : TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane p) 0 ∈
        Set.range (Units.val : ℂˣ → ℂ) := by
      rw [hchart_eval]
      exact ⟨p.1, rfl⟩
    have hinv1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ invU
        (TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane p) 0) :=
      hinvU_on.contMDiffAt (eU.isOpen_range.mem_nhds hmem1)
    have hproj0 : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ∞ (fun w : Fin 2 → ℂ ↦ w 0) :=
      contMDiff_iff_contDiff.mpr (contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) 0)
    exact hinv1.comp (torusToProjectivePlane p)
      ((hproj0.contMDiffAt).comp (torusToProjectivePlane p) hchart_at)
  have hret2 : ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ∞
      (fun q ↦ invU (TauCeti.ComplexProjectiveSpace.affineChart 0 q 1))
      (torusToProjectivePlane p) := by
    have hmem2 : TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane p) 1 ∈
        Set.range (Units.val : ℂˣ → ℂ) := by
      rw [hchart_eval]
      exact ⟨p.2, rfl⟩
    have hinv2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ invU
        (TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane p) 1) :=
      hinvU_on.contMDiffAt (eU.isOpen_range.mem_nhds hmem2)
    have hproj1 : ContMDiff 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ∞ (fun w : Fin 2 → ℂ ↦ w 1) :=
      contMDiff_iff_contDiff.mpr (contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) 1)
    exact hinv2.comp (torusToProjectivePlane p)
      ((hproj1.contMDiffAt).comp (torusToProjectivePlane p) hchart_at)
  have hret_mdiff : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ret
      (torusToProjectivePlane p) :=
    (hret1.prodMk hret2).mdifferentiableAt (by simp)
  have htorus_mdiff : MDifferentiableAt (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
      torusToProjectivePlane p :=
    (contMDiff_torusToProjectivePlane p).mdifferentiableAt (by simp)
  have hleft : ret ∘ torusToProjectivePlane = id := by
    ext q : 1
    have hq : TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane q) =
        ![(q.1 : ℂ), (q.2 : ℂ)] :=
      (TauCeti.ComplexProjectiveSpace.affineChart 0).right_inv (htgt _)
    apply Prod.ext
    · change invU (TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane q) 0) = q.1
      rw [hq]
      exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv (Units.val : ℂˣ → ℂ) eU
    · change invU (TauCeti.ComplexProjectiveSpace.affineChart 0 (torusToProjectivePlane q) 1) = q.2
      rw [hq]
      exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv (Units.val : ℂˣ → ℂ) eU
  have hcomp : (mfderiv 𝓘(ℂ, Fin 2 → ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ret (torusToProjectivePlane p)).comp
      (mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) torusToProjectivePlane p) =
      ContinuousLinearMap.id ℂ (TangentSpace (𝓘(ℂ).prod 𝓘(ℂ)) p) := by
    rw [← mfderiv_comp p hret_mdiff htorus_mdiff, hleft, mfderiv_id]
  intro v₁ v₂ hv
  have h12 : ((mfderiv 𝓘(ℂ, Fin 2 → ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ret (torusToProjectivePlane p)).comp
      (mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) torusToProjectivePlane p)) v₁ =
      ((mfderiv 𝓘(ℂ, Fin 2 → ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ret (torusToProjectivePlane p)).comp
      (mfderiv (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) torusToProjectivePlane p)) v₂ :=
    congrArg (mfderiv 𝓘(ℂ, Fin 2 → ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ret (torusToProjectivePlane p)) hv
  rw [hcomp] at h12
  exact h12

/-- The **Fubini–Study Riemannian metric** $ds^2_{\mathrm{FS}}$ restricted to
$(\mathbb{C}^\times)^2$ along the open holomorphic torus embedding
`torusToProjectivePlane : ℂˣ × ℂˣ → ℂP²`. -/
def torusFubiniStudyMetric :
    Bundle.ContMDiffRiemannianMetric
      (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) ∞ (ℂ × ℂ)
      (TangentSpace (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ)).restrictScalars ℝ) :
        ℂˣ × ℂˣ → Type _) :=
  (fubiniStudyMetric 2).pullback torusToProjectivePlane
    (contMDiff_restrictScalars (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ) contMDiff_torusToProjectivePlane)
    (fun p ↦ injective_mfderiv_restrictScalars_of_injective (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
      (injective_mfderiv_torusToProjectivePlane p))

/-- Explicit unfolding formula for `torusFubiniStudyMetric`. -/
theorem torusFubiniStudyMetric_def :
    torusFubiniStudyMetric =
      (fubiniStudyMetric 2).pullback torusToProjectivePlane
        (contMDiff_restrictScalars (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
          contMDiff_torusToProjectivePlane)
        (fun p ↦ injective_mfderiv_restrictScalars_of_injective (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
          (injective_mfderiv_torusToProjectivePlane p)) := by rfl

/-- `torusFubiniStudyMetric` is a smooth Hermitian metric on $(\mathbb{C}^\times)^2$. -/
theorem isHermitianMetric_torusFubiniStudyMetric :
    IsHermitianMetric (𝓘(ℂ).prod 𝓘(ℂ)) torusFubiniStudyMetric :=
  (isHermitianMetric_fubiniStudyMetric 2).pullback (𝓘(ℂ).prod 𝓘(ℂ))
    contMDiff_torusToProjectivePlane
    (fun p ↦ injective_mfderiv_restrictScalars_of_injective (𝓘(ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
      (injective_mfderiv_torusToProjectivePlane p))

/-- **Non-existence of $ds^2_{\mathrm{FS}}$-limit type on $(\mathbb{C}^\ast)^2$**: the algebraic
torus $(\mathbb{C}^\times)^2$ equipped with the restriction `torusFubiniStudyMetric` of the
Fubini–Study metric on $\mathbb{C}\mathbb{P}^2$ is not of $ds^2_{\mathrm{FS}}$-limit type. -/
theorem not_isELimitType_unitsComplex_sq_fubiniStudy :
    ¬ IsELimitType (𝓘(ℂ).prod 𝓘(ℂ)) torusFubiniStudyMetric :=
  not_isELimitType_unitsComplex_prod 𝓘(ℂ) exists_entire_curve_unitsComplex
    torusFubiniStudyMetric isHermitianMetric_torusFubiniStudyMetric

end FubiniStudyTorus

/-! ### 7. Intended-domain non-vacuity witnesses (finite- and infinite-dimensional) -/

section BenchmarkWitnesses

/-- Canonical smooth flat Riemannian metric on $\mathbb{C} \times F$ (modelled on
`𝓘(ℂ).prod 𝓘(ℂ, F)`) for any complex inner product space `F`, without assuming finite
dimensionality. -/
def prodFlatHermitianMetric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    Bundle.ContMDiffRiemannianMetric
      (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) ∞ (ℂ × F)
      (TangentSpace (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) :
        ℂ × F → Type _) :=
  let _ : InnerProductSpace ℝ (WithLp 2 (ℂ × F)) := InnerProductSpace.complexToReal
  let eL2 : (ℂ × F) ≃L[ℝ] WithLp 2 (ℂ × F) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ F).symm).restrictScalars' ℝ
  let bL2 : WithLp 2 (ℂ × F) →L[ℝ] WithLp 2 (ℂ × F) →L[ℝ] ℝ :=
    innerSL ℝ (E := WithLp 2 (ℂ × F))
  let b : (ℂ × F) →L[ℝ] (ℂ × F) →L[ℝ] ℝ :=
    (ContinuousLinearMap.precomp ℝ eL2.toContinuousLinearMap).comp
      (bL2.comp eL2.toContinuousLinearMap)
  { inner x :=
      let ex := (tangentSpaceCastModel
        (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x).toContinuousLinearMap
      (ContinuousLinearMap.precomp ℝ ex).comp (b.comp ex)
    symm x u v := by
      let ex := tangentSpaceCastModel
        (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x
      change inner ℝ (eL2 (ex u)) (eL2 (ex v)) = inner ℝ (eL2 (ex v)) (eL2 (ex u))
      exact real_inner_comm (eL2 (ex v)) (eL2 (ex u))
    pos x v hv := by
      let ex := (tangentSpaceCastModel
        (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x).trans eL2
      change 0 < inner ℝ (ex v) (ex v)
      exact real_inner_self_pos.mpr ((map_ne_zero_iff ex ex.injective).mpr hv)
    isVonNBounded x := by
      let ex := (tangentSpaceCastModel
        (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x).trans eL2
      have hball : {v : TangentSpace
          (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x |
          inner ℝ (ex v) (ex v) < 1} =
          ex.symm '' Metric.ball (0 : WithLp 2 (ℂ × F)) 1 := by
        ext v
        constructor
        · intro hv
          refine ⟨ex v, ?_, ex.symm_apply_apply v⟩
          rw [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner]
          exact ((Real.sqrt_lt_sqrt_iff real_inner_self_nonneg).mpr hv).trans_eq Real.sqrt_one
        · rintro ⟨w, hw, rfl⟩
          rw [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner] at hw
          change inner ℝ (ex (ex.symm w)) (ex (ex.symm w)) < 1
          rw [ex.apply_symm_apply]
          exact (Real.sqrt_lt_sqrt_iff real_inner_self_nonneg).mp (hw.trans_eq Real.sqrt_one.symm)
      exact hball ▸ (NormedSpace.isVonNBounded_ball ℝ (WithLp 2 (ℂ × F)) 1).image
        ex.symm.toContinuousLinearMap
    contMDiff x := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const
        (I := (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ))
        (I' := 𝓘(ℝ, (ℂ × F) →L[ℝ] (ℂ × F) →L[ℝ] ℝ)) (x := x) (c := b)).congr_of_eventuallyEq ?_
      filter_upwards [(chartAt (ModelProd ℂ F) x).open_source.mem_nhds
        (mem_chart_source (ModelProd ℂ F) x)] with y hy
      have hsymm :
          (trivializationAt (ℂ × F)
            (TangentSpace (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ))
              x).symmL ℝ y = ContinuousLinearMap.id ℝ (ℂ × F) := by
        rw [TangentBundle.symmL_trivializationAt_eq_core
          (I := (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ)) hy]
        change tangentCoordChange
          (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x y y =
          ContinuousLinearMap.id ℝ (ℂ × F)
        have hzR : y ∈
            (extChartAt
              (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x).source ∩
            (extChartAt
              (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) y).source := by
          simp [extChartAt]
        have htc := hasFDerivWithinAt_tangentCoordChange hzR
        rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ,
          ModelWithCorners.extChartAt_restrictScalars,
          ModelWithCorners.extChartAt_restrictScalars] at htc
        have hid : HasFDerivAt (id : ℂ × F → ℂ × F) (ContinuousLinearMap.id ℝ (ℂ × F))
            (extChartAt ((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)) x y) :=
          hasFDerivAt_id _
        exact htc.unique (by simpa [extChartAt] using hid)
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      simp [b, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hsymm]
      rfl }

@[simp]
theorem prodFlatHermitianMetric_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : ℂ × F)
    (u v : TangentSpace (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x) :
    (prodFlatHermitianMetric F).inner x u v =
      RCLike.re (inner ℂ
        (tangentSpaceCastModel
          (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x u).1
        (tangentSpaceCastModel
          (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x v).1 +
      inner ℂ
        (tangentSpaceCastModel
          (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x u).2
        (tangentSpaceCastModel
          (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x v).2) := by
  simp only [prodFlatHermitianMetric, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_restrictScalars']
  change RCLike.re (inner ℂ
    ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ F).symm
      (tangentSpaceCastModel
        (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x u))
    ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ F).symm
      (tangentSpaceCastModel
        (((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).prod 𝓘(ℂ, F)).restrictScalars ℝ) x v))) = _
  simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.prod_inner_apply]

/-- `prodFlatHermitianMetric F` is a smooth Hermitian metric on $\mathbb{C} \times F$ for every
complex inner product space `F` (finite- or infinite-dimensional). -/
theorem isHermitianMetric_prodFlatHermitianMetric
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    IsHermitianMetric (𝓘(ℂ).prod 𝓘(ℂ, F)) (prodFlatHermitianMetric F) := by
  rw [isHermitianMetric_iff]
  intro x u v
  obtain ⟨u', rfl⟩ := (toRealTangentEquiv (𝓘(ℂ).prod 𝓘(ℂ, F)) x).surjective u
  obtain ⟨v', rfl⟩ := (toRealTangentEquiv (𝓘(ℂ).prod 𝓘(ℂ, F)) x).surjective v
  rw [complexTangentJ_toRealTangentEquiv, complexTangentJ_toRealTangentEquiv,
    prodFlatHermitianMetric_inner, prodFlatHermitianMetric_inner,
    tangentSpaceCastModel_toRealTangentEquiv, tangentSpaceCastModel_toRealTangentEquiv,
    tangentSpaceCastModel_toRealTangentEquiv, tangentSpaceCastModel_toRealTangentEquiv]
  simp [inner_smul_left, inner_smul_right]

/-- **Intended-domain benchmark 1 ($\mathbb{C} \times \mathbb{C}$)**: joint satisfiability of the
main theorem's hypotheses on $\mathbb{C} \times \mathbb{C}$ equipped with the flat Hermitian metric
`prodFlatHermitianMetric ℂ`. -/
theorem not_isELimitType_complex_sq_flat :
    IsHermitianMetric (𝓘(ℂ).prod 𝓘(ℂ)) (prodFlatHermitianMetric ℂ) ∧
      ¬ IsELimitType (𝓘(ℂ).prod 𝓘(ℂ)) (prodFlatHermitianMetric ℂ) := by
  have hentire : ∃ f : ℂ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ :=
    ⟨id, mdifferentiable_id, 0, 1, zero_ne_one⟩
  exact ⟨isHermitianMetric_prodFlatHermitianMetric ℂ,
    not_isELimitType_complex_prod 𝓘(ℂ) hentire
      (prodFlatHermitianMetric ℂ) (isHermitianMetric_prodFlatHermitianMetric ℂ)⟩

/-- **Intended-domain benchmark 2 ($(\mathbb{C}^\times)^2$ with Fubini–Study metric)**: joint
satisfiability of all hypotheses and conclusion of the main theorem on $(\mathbb{C}^\times)^2$
equipped with `torusFubiniStudyMetric`. -/
theorem benchmark_unitsComplex_sq_fubiniStudy :
    (∃ f : ℂ → ℂˣ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) ∧
      IsHermitianMetric (𝓘(ℂ).prod 𝓘(ℂ)) torusFubiniStudyMetric ∧
      ¬ IsELimitType (𝓘(ℂ).prod 𝓘(ℂ)) torusFubiniStudyMetric :=
  ⟨exists_entire_curve_unitsComplex,
    isHermitianMetric_torusFubiniStudyMetric,
    not_isELimitType_unitsComplex_sq_fubiniStudy⟩

/-- The separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ is genuinely
infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_lp_two_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfd
  have hli : LinearIndependent ℂ (fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have happ := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v i) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at happ
    rw [Finset.sum_eq_single i] at happ
    · simpa [lp.single_apply_self] using happ
    · intro j _ hji
      rw [lp.single_apply, Pi.single_eq_of_ne hji.symm, mul_zero]
    · intro hnot
      exact False.elim (hnot hi)
  have hfin : Finite ℕ := hli.finite
  exact not_finite ℕ

/-- The infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ contains a
non-constant entire holomorphic curve $z \mapsto z \cdot e_0$. -/
theorem exists_entire_curve_lp_two_complex :
    ∃ f : ℂ → lp (fun _ : ℕ ↦ ℂ) 2,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2) f ∧ ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂ := by
  let L : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (lp.single 2 (0 : ℕ) (1 : ℂ))
  refine ⟨L, L.differentiable.mdifferentiable, 0, 1, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h
  simp [L] at h0

/-- **Intended-domain benchmark 3 (infinite-dimensional Hilbert manifold)**:
$\mathbb{C} \times \ell^2(\mathbb{N}, \mathbb{C})$ equipped with `prodFlatHermitianMetric` is a
genuinely infinite-dimensional complex Hilbert manifold satisfying all hypotheses of the main
theorem and failing to be of $E$-limit type. -/
theorem not_isELimitType_complex_prod_lp_two :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      IsHermitianMetric (𝓘(ℂ).prod 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2))
        (prodFlatHermitianMetric (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ IsELimitType (𝓘(ℂ).prod 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2))
        (prodFlatHermitianMetric (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  ⟨not_finiteDimensional_lp_two_complex,
    isHermitianMetric_prodFlatHermitianMetric (lp (fun _ : ℕ ↦ ℂ) 2),
    not_isELimitType_complex_prod 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2)
      exists_entire_curve_lp_two_complex
      (prodFlatHermitianMetric (lp (fun _ : ℕ ↦ ℂ) 2))
      (isHermitianMetric_prodFlatHermitianMetric (lp (fun _ : ℕ ↦ ℂ) 2))⟩

end BenchmarkWitnesses

end Papers.arxiv_1507_02430

end
