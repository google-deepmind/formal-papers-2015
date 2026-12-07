module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Duc-Anh, "On the non-existence of
   limit E-Brody curves", arXiv:1507.02430 (v4), https://arxiv.org/abs/1507.02430. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Chart
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Complex-Manifold Brody Curves, Length Functions, Normal Families, and $E$-Limit Type

Foundational complex-manifold, Hermitian-metric, length-function, and normal-family definitions and
theorems under standard Lean axioms for Tran Duc-Anh, *On the non-existence of limit E-Brody
curves* (`arXiv:1507.02430v4`, Section 1).

All geometric definitions work over an arbitrary boundaryless complex model
`I : ModelWithCorners ℂ EX HX` `[I.Boundaryless]` without restricting `HX = EX`, supporting product
manifolds such as `ℂ × X` and `ℂˣ × X` modelled on `𝓘(ℂ).prod I`.

## Main declarations

* `Papers.arxiv_1507_02430.curveDeriv`: holomorphic curve velocity $f'(z) \in T_{f(z)} X$,
  chain rule `curveDeriv_comp`, product formula `curveDeriv_prodMk`, and non-vanishing sequence
  existence `exists_seq_ne_zero_curveDeriv_ne_zero`.
* `Papers.arxiv_1507_02430.toRealTangentEquiv` and `Papers.arxiv_1507_02430.complexTangentJ`:
  real-linear identification $T_x^{\mathbb{C}} X \simeq_{\mathbb{R}} T_x^{\mathbb{R}} X$ and
  transported complex structure $J$ on `TangentSpace (I.restrictScalars ℝ) x`.
* `Papers.arxiv_1507_02430.IsHermitianMetric` and `Papers.arxiv_1507_02430.hermitianNorm`:
  $J$-invariant smooth Riemannian metrics, compatibility with
  `TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian`, holomorphic immersion pullback,
  complex homogeneity, subadditivity, and reverse triangle inequality.
* `Papers.arxiv_1507_02430.LengthFunction` and
  `Papers.arxiv_1507_02430.hermitianToLengthFunction`: continuous $\mathbb{C}$-homogeneous length
  functions on `TangentBundle I X`, conversion from Hermitian metrics, and immersion pullback.
* `Papers.arxiv_1507_02430.IsBrodyCurve`, `Papers.arxiv_1507_02430.IsLengthBrodyCurve`,
  `Papers.arxiv_1507_02430.TendstoOnCompacts`, `Papers.arxiv_1507_02430.IsNormalFamily`,
  `Papers.arxiv_1507_02430.IsNonNormalFamily`, `Papers.arxiv_1507_02430.IsCompactlyDivergent`,
  `Papers.arxiv_1507_02430.IsELimitTypeOn`, `Papers.arxiv_1507_02430.IsELimitType`,
  `Papers.arxiv_1507_02430.IsLengthLimitTypeOn`, `Papers.arxiv_1507_02430.IsLengthLimitType`.
* `Papers.arxiv_1507_02430.flatHermitianMetric`, `Papers.arxiv_1507_02430.isBrodyCurve_id`,
  `Papers.arxiv_1507_02430.not_isBrodyCurve_exp`,
  `Papers.arxiv_1507_02430.isNonNormalFamily_dilationFamily_unitBall`, and
  `Papers.arxiv_1507_02430.not_exists_isCompactlyDivergent_dilationFamily_unitBall`.

## Source correspondence

* `main.tex`, Section 1, lines 56 and 76: length functions on `TangentBundle I X`
  (cf. Brody 1978, p. 214; Do–Mai–Ninh 2015, Definition 2.1).
* `main.tex`, Section 1, lines 68–74 (Definition 3): Brody curves.
* `main.tex`, Section 1, lines 78–93 (Definition 4): $E$-limit type.
* `main.tex`, Section 1, line 97 (Definition 5): normal families.
* `main.tex`, Section 1, lines 99–103 (Definition 6): compact divergence.
-/

public section

noncomputable section

open Filter Function Set Bundle
open scoped Manifold ContDiff Topology Uniformity TauCeti.ComplexManifold

namespace Papers.arxiv_1507_02430

/-! ### 1. Complex velocity of curves and realified tangent spaces -/

section CurveDerivAndTangent

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

/-- Complex velocity vector $f'(z) \in T_{f(z)} X$ of $f : \mathbb{C} \to X$ at $z$. -/
def curveDeriv (f : ℂ → X) (z : ℂ) : TangentSpace I (f z) :=
  mfderiv 𝓘(ℂ) I f z ((tangentSpaceCastModel 𝓘(ℂ) z).symm 1)

/-- Explicit unfolding formula for `curveDeriv`. -/
theorem curveDeriv_def (f : ℂ → X) (z : ℂ) :
    curveDeriv I f z = mfderiv 𝓘(ℂ) I f z ((tangentSpaceCastModel 𝓘(ℂ) z).symm 1) := by rfl

/-- The complex velocity of a constant curve vanishes everywhere. -/
@[simp]
theorem curveDeriv_const (x₀ : X) (z : ℂ) : curveDeriv I (fun _ : ℂ ↦ x₀) z = 0 := by
  simp [curveDeriv_def]

/-- Where `f` is not differentiable in the complex manifold sense, `curveDeriv` vanishes. -/
theorem curveDeriv_eq_zero_of_not_mdifferentiableAt {f : ℂ → X} {z : ℂ}
    (hf : ¬ MDifferentiableAt 𝓘(ℂ) I f z) : curveDeriv I f z = 0 := by
  rw [curveDeriv_def, mfderiv_zero_of_not_mdifferentiableAt hf, zero_apply]

/-- For $f : \mathbb{C} \to \mathbb{C}$, reading `curveDeriv 𝓘(ℂ) f z` in $\mathbb{C}$ gives
`deriv f z`. -/
@[simp]
theorem tangentSpaceCastModel_curveDeriv_self (f : ℂ → ℂ) (z : ℂ) :
    tangentSpaceCastModel 𝓘(ℂ) (f z) (curveDeriv 𝓘(ℂ) f z) = deriv f z := by
  by_cases hf : DifferentiableAt ℂ f z
  · have hmf : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f z ((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv f z)) :=
      hasMFDerivAt_iff_hasFDerivAt.mpr hf.hasDerivAt.hasFDerivAt
    rw [curveDeriv_def, hmf.mfderiv]
    exact one_smul ℂ (deriv f z)
  · have hmf : ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by rwa [mdifferentiableAt_iff_differentiableAt]
    rw [curveDeriv_eq_zero_of_not_mdifferentiableAt 𝓘(ℂ) hmf, map_zero,
      deriv_zero_of_not_differentiableAt hf]

/-- On $\mathbb{C}$ with `𝓘(ℂ)`, `curveDeriv` corresponds to `deriv` via `tangentSpaceCastModel`. -/
theorem curveDeriv_self (f : ℂ → ℂ) (z : ℂ) :
    curveDeriv 𝓘(ℂ) f z = (tangentSpaceCastModel 𝓘(ℂ) (f z)).symm (deriv f z) :=
  (tangentSpaceCastModel 𝓘(ℂ) (f z)).injective (by simp)

/-- Chain rule $(f \circ \varphi)'(z) = \varphi'(z) \cdot f'(\varphi(z))$ for
$\varphi : \mathbb{C} \to \mathbb{C}$ and $f : \mathbb{C} \to X$. -/
theorem curveDeriv_comp {f : ℂ → X} {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableAt ℂ φ z) (hf : MDifferentiableAt 𝓘(ℂ) I f (φ z)) :
    curveDeriv I (f ∘ φ) z = deriv φ z • curveDeriv I f (φ z) := by
  have hφm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z := mdifferentiableAt_iff_differentiableAt.mpr hφ
  rw [curveDeriv_def, mfderiv_comp z hf hφm, ContinuousLinearMap.comp_apply]
  change mfderiv 𝓘(ℂ) I f (φ z) (curveDeriv 𝓘(ℂ) φ z) = deriv φ z • curveDeriv I f (φ z)
  have hu : curveDeriv 𝓘(ℂ) φ z = deriv φ z • (tangentSpaceCastModel 𝓘(ℂ) (φ z)).symm 1 := by
    rw [curveDeriv_self, ← map_smul, smul_eq_mul, mul_one]
  rw [hu, map_smul, curveDeriv_def]

/-- Pushforward of `curveDeriv` along a holomorphic map $\psi : X \to Y$. -/
theorem curveDeriv_map {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY]
    [TopologicalSpace HY] (J : ModelWithCorners ℂ EY HY)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] {ψ : X → Y} {f : ℂ → X} {z : ℂ}
    (hψ : MDifferentiableAt I J ψ (f z)) (hf : MDifferentiableAt 𝓘(ℂ) I f z) :
    curveDeriv J (ψ ∘ f) z = mfderiv I J ψ (f z) (curveDeriv I f z) := by
  rw [curveDeriv_def, mfderiv_comp z hψ hf, ContinuousLinearMap.comp_apply, curveDeriv_def]

/-- Coordinate formula for `curveDeriv` into $M_1 \times M_2$ under `I₁.prod I₂`. -/
theorem curveDeriv_prodMk
    {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace H₁]
    (I₁ : ModelWithCorners ℂ E₁ H₁) {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
    (I₂ : ModelWithCorners ℂ E₂ H₂) {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f₁ : ℂ → M₁} {f₂ : ℂ → M₂} {z : ℂ}
    (hf₁ : MDifferentiableAt 𝓘(ℂ) I₁ f₁ z) (hf₂ : MDifferentiableAt 𝓘(ℂ) I₂ f₂ z) :
    curveDeriv (I₁.prod I₂) (fun w ↦ (f₁ w, f₂ w)) z =
      (curveDeriv I₁ f₁ z, curveDeriv I₂ f₂ z) := by
  rw [curveDeriv_def, mfderiv_prodMk hf₁ hf₂]; rfl

/-- Decomposition of `curveDeriv` on $M_1 \times M_2$ along `inl` and `inr`. -/
theorem curveDeriv_prodMk_eq_inl_add_inr
    {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace H₁]
    (I₁ : ModelWithCorners ℂ E₁ H₁) {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace H₂]
    (I₂ : ModelWithCorners ℂ E₂ H₂) {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {f₁ : ℂ → M₁} {f₂ : ℂ → M₂} {z : ℂ}
    (hf₁ : MDifferentiableAt 𝓘(ℂ) I₁ f₁ z) (hf₂ : MDifferentiableAt 𝓘(ℂ) I₂ f₂ z) :
    curveDeriv (I₁.prod I₂) (fun w ↦ (f₁ w, f₂ w)) z =
      ContinuousLinearMap.inl ℂ (TangentSpace I₁ (f₁ z)) (TangentSpace I₂ (f₂ z))
        (curveDeriv I₁ f₁ z) +
      ContinuousLinearMap.inr ℂ (TangentSpace I₁ (f₁ z)) (TangentSpace I₂ (f₂ z))
        (curveDeriv I₂ f₂ z) := by
  rw [curveDeriv_prodMk I₁ I₂ hf₁ hf₂]
  exact (Prod.fst_add_snd (curveDeriv I₁ f₁ z, curveDeriv I₂ f₂ z)).symm

/-- Canonical $\mathbb{R}$-linear topological isomorphism
$T_x^{\mathbb{C}} X \simeq_{\mathbb{R}} T_x^{\mathbb{R}} X$ for a boundaryless complex model `I`. -/
def toRealTangentEquiv [I.Boundaryless] (x : X) :
    TangentSpace I x ≃L[ℝ] TangentSpace (I.restrictScalars ℝ) x :=
  ((tangentSpaceCastModel I x).restrictScalars' ℝ).trans
    (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm

/-- Explicit unfolding of `toRealTangentEquiv`. -/
theorem toRealTangentEquiv_def [I.Boundaryless] (x : X) :
    toRealTangentEquiv I x =
      ((tangentSpaceCastModel I x).restrictScalars' ℝ).trans
        (tangentSpaceCastModel (I.restrictScalars ℝ) x).symm := by rfl

@[simp]
theorem tangentSpaceCastModel_toRealTangentEquiv [I.Boundaryless] (x : X) (v : TangentSpace I x) :
    tangentSpaceCastModel (I.restrictScalars ℝ) x (toRealTangentEquiv I x v) =
      tangentSpaceCastModel I x v := by simp [toRealTangentEquiv_def]

@[simp]
theorem tangentSpaceCastModel_toRealTangentEquiv_symm [I.Boundaryless] (x : X)
    (u : TangentSpace (I.restrictScalars ℝ) x) :
    tangentSpaceCastModel I x ((toRealTangentEquiv I x).symm u) =
      tangentSpaceCastModel (I.restrictScalars ℝ) x u := by simp [toRealTangentEquiv_def]

/-- Pointwise complex structure $J_x$ on `TangentSpace (I.restrictScalars ℝ) x` transporting
multiplication by `Complex.I` from `TangentSpace I x`. -/
def complexTangentJ [I.Boundaryless] (x : X) :
    TangentSpace (I.restrictScalars ℝ) x →L[ℝ] TangentSpace (I.restrictScalars ℝ) x :=
  (toRealTangentEquiv I x).toContinuousLinearMap ∘L
    (Complex.I • ContinuousLinearMap.id ℂ (TangentSpace I x)).restrictScalars ℝ ∘L
    (toRealTangentEquiv I x).symm.toContinuousLinearMap

/-- Explicit unfolding of `complexTangentJ`. -/
theorem complexTangentJ_def [I.Boundaryless] (x : X) :
    complexTangentJ I x =
      (toRealTangentEquiv I x).toContinuousLinearMap ∘L
        (Complex.I • ContinuousLinearMap.id ℂ (TangentSpace I x)).restrictScalars ℝ ∘L
        (toRealTangentEquiv I x).symm.toContinuousLinearMap := by rfl

/-- `complexTangentJ` intertwines `toRealTangentEquiv` with multiplication by `Complex.I`. -/
@[simp]
theorem complexTangentJ_toRealTangentEquiv [I.Boundaryless] (x : X) (v : TangentSpace I x) :
    complexTangentJ I x (toRealTangentEquiv I x v) = toRealTangentEquiv I x (Complex.I • v) := by
  simp [complexTangentJ_def]

/-- Pulling `complexTangentJ` back via `(toRealTangentEquiv I x).symm` acts as `Complex.I • ·`. -/
@[simp]
theorem toRealTangentEquiv_symm_complexTangentJ [I.Boundaryless] (x : X)
    (u : TangentSpace (I.restrictScalars ℝ) x) :
    (toRealTangentEquiv I x).symm (complexTangentJ I x u) =
      Complex.I • (toRealTangentEquiv I x).symm u := by simp [complexTangentJ_def]

/-- Applying `complexTangentJ` twice negates a real tangent vector. -/
@[simp]
theorem complexTangentJ_apply_self [I.Boundaryless] (x : X)
    (u : TangentSpace (I.restrictScalars ℝ) x) :
    complexTangentJ I x (complexTangentJ I x u) = -u := by
  apply (toRealTangentEquiv I x).symm.injective
  rw [toRealTangentEquiv_symm_complexTangentJ, toRealTangentEquiv_symm_complexTangentJ,
    smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]

/-- `complexTangentJ` squares to `-id` as a continuous $\mathbb{R}$-linear endomorphism. -/
@[simp]
theorem complexTangentJ_comp_self [I.Boundaryless] (x : X) :
    (complexTangentJ I x).comp (complexTangentJ I x) =
      -ContinuousLinearMap.id ℝ (TangentSpace (I.restrictScalars ℝ) x) := by
  ext u; exact complexTangentJ_apply_self I x u

/-- Real-imaginary decomposition of `toRealTangentEquiv` on a complex scalar multiple `c • v`. -/
theorem toRealTangentEquiv_smul [I.Boundaryless] (x : X) (c : ℂ) (v : TangentSpace I x) :
    toRealTangentEquiv I x (c • v) =
      c.re • toRealTangentEquiv I x v + c.im • complexTangentJ I x (toRealTangentEquiv I x v) := by
  have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hc, add_smul, smul_assoc, one_smul, smul_assoc]
  rw [map_add, map_smul, map_smul, complexTangentJ_toRealTangentEquiv]

end CurveDerivAndTangent

/-! ### 2. Scalar restriction of holomorphic maps and non-vanishing velocity sequences -/

section RestrictScalarsMaps

variable {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] [TopologicalSpace HY]
  (J : ModelWithCorners ℂ EY HY) [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]

private theorem writtenInExtChartAt_restrictScalars (φ : Y → X) (y : Y) :
    writtenInExtChartAt (J.restrictScalars ℝ) (I.restrictScalars ℝ) y φ =
      writtenInExtChartAt J I y φ := by
  simp only [writtenInExtChartAt, ModelWithCorners.extChartAt_restrictScalars]

/-- Any `ContMDiff J I n` map between boundaryless complex manifolds is `ContMDiff` of the same
order for `J.restrictScalars ℝ` and `I.restrictScalars ℝ`. -/
theorem contMDiff_restrictScalars {n : ℕ∞ω} {φ : Y → X} (hφ : ContMDiff J I n φ) :
    ContMDiff (J.restrictScalars ℝ) (I.restrictScalars ℝ) n φ := by
  intro y
  have hy := contMDiffAt_iff.mp (hφ y)
  refine contMDiffAt_iff.mpr ⟨hy.1, ?_⟩
  rw [ModelWithCorners.extChartAt_restrictScalars ℝ I (φ y),
    ModelWithCorners.extChartAt_restrictScalars ℝ J y, ModelWithCorners.Boundaryless.range_eq_univ]
  have hy₂ := hy.2
  rw [ModelWithCorners.Boundaryless.range_eq_univ] at hy₂
  exact hy₂.restrict_scalars ℝ

/-- Complex manifold differentiability at a point implies real manifold differentiability. -/
theorem mdifferentiableAt_restrictScalars {φ : Y → X} {y : Y} (hφ : MDifferentiableAt J I φ y) :
    MDifferentiableAt (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y := by
  rw [mdifferentiableAt_iff] at hφ ⊢
  refine ⟨hφ.1, ?_⟩
  rw [writtenInExtChartAt_restrictScalars J I φ y,
    ModelWithCorners.extChartAt_restrictScalars ℝ J y, ModelWithCorners.Boundaryless.range_eq_univ]
  have h₂ := hφ.2
  rw [ModelWithCorners.Boundaryless.range_eq_univ] at h₂
  exact h₂.restrictScalars ℝ

/-- `toRealTangentEquiv` intertwines `mfderiv J I φ y` with
`mfderiv (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y`. -/
theorem toRealTangentEquiv_mfderiv_apply {φ : Y → X} {y : Y}
    (hφ : MDifferentiableAt J I φ y) (v : TangentSpace J y) :
    toRealTangentEquiv I (φ y) (mfderiv J I φ y v) =
      mfderiv (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y (toRealTangentEquiv J y v) := by
  let g' : TangentSpace (J.restrictScalars ℝ) y →L[ℝ] TangentSpace (I.restrictScalars ℝ) (φ y) :=
    (toRealTangentEquiv I (φ y)).toContinuousLinearMap ∘L
      (mfderiv J I φ y).restrictScalars ℝ ∘L (toRealTangentEquiv J y).symm.toContinuousLinearMap
  have hmf : HasMFDerivAt (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y g' := by
    refine ⟨hφ.continuousAt, ?_⟩
    have hf := hφ.hasMFDerivAt.2.restrictScalars ℝ
    rw [ModelWithCorners.Boundaryless.range_eq_univ] at hf
    rw [writtenInExtChartAt_restrictScalars J I φ y,
      ModelWithCorners.extChartAt_restrictScalars ℝ J y,
      ModelWithCorners.Boundaryless.range_eq_univ]
    exact hf.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp [g', toRealTangentEquiv_def])
  rw [hmf.mfderiv]; simp [g']

/-- The real differential of a holomorphic map commutes with `complexTangentJ`. -/
theorem mfderiv_restrictScalars_complexTangentJ {φ : Y → X} {y : Y}
    (hφ : MDifferentiableAt J I φ y) (u : TangentSpace (J.restrictScalars ℝ) y) :
    mfderiv (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y (complexTangentJ J y u) =
      complexTangentJ I (φ y) (mfderiv (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y u) := by
  obtain ⟨v, rfl⟩ := (toRealTangentEquiv J y).surjective u
  rw [complexTangentJ_toRealTangentEquiv, ← toRealTangentEquiv_mfderiv_apply J I hφ,
    map_smul, ← complexTangentJ_toRealTangentEquiv, toRealTangentEquiv_mfderiv_apply J I hφ]

/-- Injectivity of the complex differential implies injectivity of the real differential. -/
theorem injective_mfderiv_restrictScalars_of_injective {φ : Y → X} {y : Y}
    (hinj : Function.Injective (mfderiv J I φ y)) :
    Function.Injective (mfderiv (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y) := by
  by_cases hφ : MDifferentiableAt J I φ y
  · intro u₁ u₂ hu
    obtain ⟨v₁, rfl⟩ := (toRealTangentEquiv J y).surjective u₁
    obtain ⟨v₂, rfl⟩ := (toRealTangentEquiv J y).surjective u₂
    rw [← toRealTangentEquiv_mfderiv_apply J I hφ,
      ← toRealTangentEquiv_mfderiv_apply J I hφ] at hu
    exact congrArg (toRealTangentEquiv J y) (hinj ((toRealTangentEquiv I (φ y)).injective hu))
  · rw [mfderiv_zero_of_not_mdifferentiableAt hφ] at hinj
    intro u₁ u₂ _
    obtain ⟨v₁, rfl⟩ := (toRealTangentEquiv J y).surjective u₁
    obtain ⟨v₂, rfl⟩ := (toRealTangentEquiv J y).surjective u₂
    exact congrArg (toRealTangentEquiv J y) (hinj (a₁ := v₁) (a₂ := v₂) rfl)

/-- Any non-constant holomorphic curve $f : \mathbb{C} \to X$ into a boundaryless complex manifold
has a nonzero point $p \in \mathbb{C} \setminus \{0\}$ with $f'(p) \neq 0$, proved without
`[FiniteDimensional]`, `[CompleteSpace]`, or `[T2Space X]`. -/
theorem exists_ne_zero_curveDeriv_ne_zero [IsManifold I ∞ X]
    {f : ℂ → X} (hf : MDifferentiable 𝓘(ℂ) I f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) :
    ∃ p : ℂ, p ≠ 0 ∧ curveDeriv I f p ≠ 0 := by
  by_contra hAll; push Not at hAll
  have hmfC : ∀ p : ℂ, p ≠ 0 → mfderiv 𝓘(ℂ) I f p = 0 := fun p hp ↦
    ContinuousLinearMap.ext fun v ↦ by
      let c : ℂ := tangentSpaceCastModel 𝓘(ℂ) p v
      have hv : v = c • (tangentSpaceCastModel 𝓘(ℂ) p).symm 1 :=
        (tangentSpaceCastModel 𝓘(ℂ) p).injective (by simp [c])
      rw [hv, map_smul, ← curveDeriv_def, hAll p hp, smul_zero, zero_apply]
  have hIℂ : (𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).restrictScalars ℝ = 𝓘(ℝ, ℂ) :=
    modelWithCornersSelf_restrictScalars ℝ
  have hfR : MDifferentiable 𝓘(ℝ, ℂ) (I.restrictScalars ℝ) f := fun z ↦
    hIℂ ▸ mdifferentiableAt_restrictScalars 𝓘(ℂ) I (hf z)
  have hmfR : ∀ p ∈ ({0}ᶜ : Set ℂ), mfderiv 𝓘(ℝ, ℂ) (I.restrictScalars ℝ) f p = 0 := fun p hp ↦ by
    have hEq : mfderiv ((𝓘(ℂ) : ModelWithCorners ℂ ℂ ℂ).restrictScalars ℝ) (I.restrictScalars ℝ)
        f p = 0 := ContinuousLinearMap.ext fun u' ↦ by
      obtain ⟨v, rfl⟩ := (toRealTangentEquiv 𝓘(ℂ) p).surjective u'
      rw [← toRealTangentEquiv_mfderiv_apply 𝓘(ℂ) I (hf p), hmfC p hp, zero_apply, map_zero,
        zero_apply]
    exact hIℂ ▸ hEq
  have hLocConst : IsLocallyConstant (({0}ᶜ : Set ℂ).domRestrict f) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
      continuous_subtype_val.continuousAt.eventually
        (hfR.mdifferentiableOn.eventuallyEq_const_of_mfderiv_eq_zero
          isOpen_compl_singleton hmfR x.2)
  have _ : PreconnectedSpace ({0}ᶜ : Set ℂ) :=
    Subtype.preconnectedSpace (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).2
  have hConstCompl : ∀ z : ℂ, z ≠ 0 → f z = f 1 := fun z hz ↦
    hLocConst.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨1, one_ne_zero⟩
  let u : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1)⁻¹
  have hu_ne : ∀ n, u n ≠ 0 := fun n ↦ inv_ne_zero (by norm_cast)
  have hu_lim : Tendsto u atTop (𝓝 (0 : ℂ)) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [dist_zero_right, show u n = ((n : ℂ) + 1)⁻¹ from rfl, norm_inv, hcast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), ← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  let d := extChartAt I (f 0)
  have hd0 : f 0 ∈ d.source := mem_extChartAt_source (f 0)
  have hfu_lim : Tendsto (f ∘ u) atTop (𝓝 (f 0)) := (hf 0).continuousAt.tendsto.comp hu_lim
  obtain ⟨n₀, hn₀⟩ := (hfu_lim.eventually ((isOpen_extChartAt_source (f 0)).mem_nhds hd0)).exists
  have hf1_src : f 1 ∈ d.source := hConstCompl (u n₀) (hu_ne n₀) ▸ hn₀
  have hLim0 : Tendsto (d ∘ f ∘ u) atTop (𝓝 (d (f 0))) :=
    (continuousAt_extChartAt (f 0)).tendsto.comp hfu_lim
  have hLim1 : Tendsto (d ∘ f ∘ u) atTop (𝓝 (d (f 1))) :=
    tendsto_const_nhds.congr fun n ↦ congrArg d (hConstCompl (u n) (hu_ne n)).symm
  have hf01 : f 0 = f 1 := d.injOn hd0 hf1_src (tendsto_nhds_unique hLim0 hLim1)
  have hConstAll : ∀ z : ℂ, f z = f 1 := fun z ↦
    if hz : z = 0 then hz ▸ hf01 else hConstCompl z hz
  obtain ⟨z₁, z₂, hne12⟩ := hnc
  exact hne12 ((hConstAll z₁).trans (hConstAll z₂).symm)

/-- Any non-constant holomorphic curve $f : \mathbb{C} \to X$ into a boundaryless complex manifold
admits a sequence $p : \mathbb{N} \to \mathbb{C}$ with $p_j \neq 0$ and $f'(p_j) \neq 0$. -/
theorem exists_seq_ne_zero_curveDeriv_ne_zero [IsManifold I ∞ X]
    {f : ℂ → X} (hf : MDifferentiable 𝓘(ℂ) I f) (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) :
    ∃ p : ℕ → ℂ, ∀ j, p j ≠ 0 ∧ curveDeriv I f (p j) ≠ 0 := by
  obtain ⟨p₀, hp₀, hderiv⟩ := exists_ne_zero_curveDeriv_ne_zero I hf hnc
  exact ⟨fun _ ↦ p₀, fun _ ↦ ⟨hp₀, hderiv⟩⟩

end RestrictScalarsMaps

/-! ### 3. Hermitian metrics, Hermitian norms, and length functions -/

section HermitianAndLength

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X]

section HermitianMetricDefs

variable (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
  (TangentSpace (I.restrictScalars ℝ) : X → Type _))

/-- A smooth Riemannian metric `E` on `TangentSpace (I.restrictScalars ℝ)` is **Hermitian** if every
fiber inner product `E.inner x` is invariant under `complexTangentJ I x`. -/
def IsHermitianMetric : Prop :=
  ∀ (x : X) (u v : TangentSpace (I.restrictScalars ℝ) x),
    E.inner x (complexTangentJ I x u) (complexTangentJ I x v) = E.inner x u v

/-- Explicit unfolding of `IsHermitianMetric`. -/
theorem isHermitianMetric_def :
    IsHermitianMetric I E = ∀ (x : X) (u v : TangentSpace (I.restrictScalars ℝ) x),
      E.inner x (complexTangentJ I x u) (complexTangentJ I x v) = E.inner x u v := by rfl

/-- Pointwise Hermitian length $|v|_E = \sqrt{E_x(v, v)}$ of $v \in T_x X$ with respect to `E`. -/
def hermitianNorm (x : X) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (E.inner x (toRealTangentEquiv I x v) (toRealTangentEquiv I x v))

/-- Explicit unfolding of `hermitianNorm`. -/
theorem hermitianNorm_def (x : X) (v : TangentSpace I x) :
    hermitianNorm I E x v =
      Real.sqrt (E.inner x (toRealTangentEquiv I x v) (toRealTangentEquiv I x v)) := by rfl

/-- Under `E`'s induced `RiemannianBundle` norm, `hermitianNorm I E x v` equals
`‖toRealTangentEquiv I x v‖`. -/
theorem hermitianNorm_eq_riemannian_norm (x : X) (v : TangentSpace I x) :
    let _ : RiemannianBundle (fun y : X ↦ TangentSpace (I.restrictScalars ℝ) y) :=
      ⟨E.toRiemannianMetric⟩
    hermitianNorm I E x v = ‖toRealTangentEquiv I x v‖ := by
  dsimp only
  open scoped Bundle in
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace (I.restrictScalars ℝ) y) :=
    ⟨E.toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner]; rfl

@[simp]
theorem hermitianNorm_zero (x : X) : hermitianNorm I E x 0 = 0 := by simp [hermitianNorm_def]

theorem hermitianNorm_nonneg (x : X) (v : TangentSpace I x) : 0 ≤ hermitianNorm I E x v :=
  Real.sqrt_nonneg _

theorem hermitianNorm_pos_iff (x : X) {v : TangentSpace I x} :
    0 < hermitianNorm I E x v ↔ v ≠ 0 := by
  open scoped Bundle in
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace (I.restrictScalars ℝ) y) :=
    ⟨E.toRiemannianMetric⟩
  rw [hermitianNorm_eq_riemannian_norm, norm_pos_iff]
  exact map_ne_zero_iff (toRealTangentEquiv I x) (toRealTangentEquiv I x).injective

theorem hermitianNorm_eq_zero_iff (x : X) {v : TangentSpace I x} :
    hermitianNorm I E x v = 0 ↔ v = 0 := by
  open scoped Bundle in
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace (I.restrictScalars ℝ) y) :=
    ⟨E.toRiemannianMetric⟩
  rw [hermitianNorm_eq_riemannian_norm, norm_eq_zero]
  exact map_eq_zero_iff (toRealTangentEquiv I x) (toRealTangentEquiv I x).injective

@[simp]
theorem hermitianNorm_neg (x : X) (v : TangentSpace I x) :
    hermitianNorm I E x (-v) = hermitianNorm I E x v := by simp [hermitianNorm_def]

/-- Triangle inequality $|u + v|_E \le |u|_E + |v|_E$ for `hermitianNorm`. -/
theorem hermitianNorm_add_le (x : X) (u v : TangentSpace I x) :
    hermitianNorm I E x (u + v) ≤ hermitianNorm I E x u + hermitianNorm I E x v := by
  open scoped Bundle in
  let _ : RiemannianBundle (fun y : X ↦ TangentSpace (I.restrictScalars ℝ) y) :=
    ⟨E.toRiemannianMetric⟩
  rw [hermitianNorm_eq_riemannian_norm, hermitianNorm_eq_riemannian_norm,
    hermitianNorm_eq_riemannian_norm, map_add]
  exact norm_add_le _ _

end HermitianMetricDefs

@[simp, grind =]
theorem isHermitianMetric_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)} :
    IsHermitianMetric I E ↔ ∀ (x : X) (u v : TangentSpace (I.restrictScalars ℝ) x),
      E.inner x (complexTangentJ I x u) (complexTangentJ I x v) = E.inner x u v := by rfl

variable {I} in
/-- Under a Hermitian metric, `u` is orthogonal to `complexTangentJ I x u`. -/
theorem IsHermitianMetric.inner_complexTangentJ_self
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) (x : X) (u : TangentSpace (I.restrictScalars ℝ) x) :
    E.inner x u (complexTangentJ I x u) = 0 := by
  have h₁ := (hE x u (complexTangentJ I x u)).symm
  rw [complexTangentJ_apply_self, map_neg, E.symm x (complexTangentJ I x u) u] at h₁
  linarith

/-- Compatibility of `IsHermitianMetric 𝓘(ℂ, EX)` with
`TauCeti.SmoothAlmostComplexStructure.IsRiemannianHermitian` for any metric `E₀` on `𝓘(ℝ, EX)`
sharing the same model-space inner products as `E`. -/
theorem isHermitianMetric_self_iff_isRiemannianHermitian
    {M : Type*} [TopologicalSpace M] [ChartedSpace EX M] [IsManifold 𝓘(ℂ, EX) ∞ M]
    (E : Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ, EX) : ModelWithCorners ℂ EX EX).restrictScalars ℝ)
      ∞ EX (TangentSpace ((𝓘(ℂ, EX) : ModelWithCorners ℂ EX EX).restrictScalars ℝ) : M → Type _))
    (E₀ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EX) ∞ EX (TangentSpace 𝓘(ℝ, EX) : M → Type _))
    (hinner : ∀ (x : M) (u v : EX),
      E.inner x ((tangentSpaceCastModel _ x).symm u) ((tangentSpaceCastModel _ x).symm v) =
        E₀.inner x ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm u)
          ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm v)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EX) x) := ⟨E₀.toRiemannianMetric⟩
    IsHermitianMetric 𝓘(ℂ, EX) E ↔
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold EX M).IsRiemannianHermitian := by
  dsimp only
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EX) x) := ⟨E₀.toRiemannianMetric⟩
  rw [isHermitianMetric_iff, TauCeti.SmoothAlmostComplexStructure.isRiemannianHermitian_iff]
  have hJ (x : M) (w : EX) :
      complexTangentJ 𝓘(ℂ, EX) x ((tangentSpaceCastModel _ x).symm w) =
        (tangentSpaceCastModel _ x).symm (Complex.I • w) := by
    have hw : (tangentSpaceCastModel ((𝓘(ℂ, EX) : ModelWithCorners ℂ EX EX).restrictScalars ℝ)
        x).symm w = toRealTangentEquiv 𝓘(ℂ, EX) x ((tangentSpaceCastModel 𝓘(ℂ, EX) x).symm w) := by
      simp [toRealTangentEquiv_def]
    rw [hw, complexTangentJ_toRealTangentEquiv, ← map_smul]; simp [toRealTangentEquiv_def]
  have hJ₀ (x : M) (w : EX) :
      TauCeti.SmoothAlmostComplexStructure.ofComplexManifold EX M x
        ((tangentSpaceCastModel 𝓘(ℝ, EX) x).symm w) =
        (tangentSpaceCastModel 𝓘(ℝ, EX) x).symm (Complex.I • w) :=
    TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply x w
  constructor
  · intro h x u v
    obtain ⟨u', rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ, EX) x).symm.surjective u
    obtain ⟨v', rfl⟩ := (tangentSpaceCastModel 𝓘(ℝ, EX) x).symm.surjective v
    change E₀.inner x _ _ = E₀.inner x _ _
    rw [hJ₀, hJ₀, ← hinner, ← hinner, ← hJ, ← hJ]
    exact h x _ _
  · intro h x u v
    obtain ⟨u', rfl⟩ := (tangentSpaceCastModel
      ((𝓘(ℂ, EX) : ModelWithCorners ℂ EX EX).restrictScalars ℝ) x).symm.surjective u
    obtain ⟨v', rfl⟩ := (tangentSpaceCastModel
      ((𝓘(ℂ, EX) : ModelWithCorners ℂ EX EX).restrictScalars ℝ) x).symm.surjective v
    rw [hJ, hJ, hinner, hinner, ← hJ₀, ← hJ₀]
    exact h x _ _

variable {I} in
/-- Pulling back a Hermitian metric along a smooth holomorphic map with injective real differential
yields a Hermitian metric on the finite-dimensional domain manifold. -/
theorem IsHermitianMetric.pullback
    {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] [FiniteDimensional ℝ EY]
    [TopologicalSpace HY] (J : ModelWithCorners ℂ EY HY) [J.Boundaryless]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y]
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) {φ : Y → X} (hφ : ContMDiff J I ∞ φ)
    (hinj : ∀ y, Function.Injective (mfderiv (J.restrictScalars ℝ) (I.restrictScalars ℝ) φ y)) :
    IsHermitianMetric J
      (E.pullback φ (by simpa using contMDiff_restrictScalars J I hφ) hinj) := by
  intro y u v
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.pullback_inner]
  have hφy : MDifferentiableAt J I φ y := (hφ y).mdifferentiableAt (by simp)
  rw [mfderiv_restrictScalars_complexTangentJ J I hφy u,
    mfderiv_restrictScalars_complexTangentJ J I hφy v]
  exact hE (φ y) _ _

/-- Complex scalar homogeneity $|c \cdot v|_E = |c| \, |v|_E$ for any Hermitian metric `E`. -/
theorem hermitianNorm_smul
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) (x : X) (c : ℂ) (v : TangentSpace I x) :
    hermitianNorm I E x (c • v) = ‖c‖ * hermitianNorm I E x v := by
  let u := toRealTangentEquiv I x v
  have horth : E.inner x u (complexTangentJ I x u) = 0 := hE.inner_complexTangentJ_self x u
  have horth' : E.inner x (complexTangentJ I x u) u = 0 := by rw [E.symm, horth]
  have hJ : E.inner x (complexTangentJ I x u) (complexTangentJ I x u) = E.inner x u u := hE x u u
  have hExpand :
      E.inner x (toRealTangentEquiv I x (c • v)) (toRealTangentEquiv I x (c • v)) =
        ‖c‖ ^ 2 * E.inner x u u := by
    rw [toRealTangentEquiv_smul]
    change E.inner x (c.re • u + c.im • complexTangentJ I x u)
        (c.re • u + c.im • complexTangentJ I x u) = ‖c‖ ^ 2 * E.inner x u u
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, horth, horth', hJ]
    have hnorm : c.re * c.re + c.im * c.im = ‖c‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    linear_combination E.inner x u u * hnorm
  rw [hermitianNorm_def, hExpand, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c),
    ← hermitianNorm_def]

/-- Reverse triangle inequality $|c| \, |v|_E - |u|_E \le |u + c \cdot v|_E$ for any Hermitian
metric `E`. -/
theorem le_hermitianNorm_add_smul
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) (x : X) (c : ℂ) (u v : TangentSpace I x) :
    ‖c‖ * hermitianNorm I E x v - hermitianNorm I E x u ≤
      hermitianNorm I E x (u + c • v) := by
  have h := hermitianNorm_add_le I E x (-u) (u + c • v)
  rw [neg_add_cancel_left, hermitianNorm_neg, hermitianNorm_smul I hE] at h
  linarith

end HermitianAndLength

/-! ### Length functions on complex tangent bundles -/

section LengthFunctions

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX)
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X]

variable (X) in
/-- A continuous positively $\mathbb{C}$-homogeneous length function on `TangentBundle I X`. -/
@[ext]
structure LengthFunction where
  /-- Pointwise length assignment $L_x : T_x X \to \mathbb{R}$. -/
  toFun : ∀ x : X, TangentSpace I x → ℝ
  /-- Continuity on the total space of the complex tangent bundle. -/
  continuous_uncurry : Continuous (fun p : TangentBundle I X ↦ toFun p.proj p.snd)
  /-- Complex scalar homogeneity $L_x(c \cdot v) = |c| L_x(v)$. -/
  map_smul : ∀ (x : X) (c : ℂ) (v : TangentSpace I x), toFun x (c • v) = ‖c‖ * toFun x v
  /-- Strict positivity on nonzero tangent vectors. -/
  pos_of_ne_zero : ∀ (x : X) {v : TangentSpace I x}, v ≠ 0 → 0 < toFun x v

namespace LengthFunction

variable {I}

instance : CoeFun (LengthFunction I X) (fun _ ↦ ∀ x : X, TangentSpace I x → ℝ) where
  coe := LengthFunction.toFun

@[simp]
theorem coe_mk (f : ∀ x : X, TangentSpace I x → ℝ) (hc hm hp) :
    ⇑(LengthFunction.mk (I := I) (X := X) f hc hm hp) = f := by rfl

@[simp]
theorem apply_zero (L : LengthFunction I X) (x : X) : L x 0 = 0 := by
  have h := L.map_smul x (0 : ℂ) 0; rw [zero_smul, norm_zero, zero_mul] at h; exact h

theorem apply_nonneg (L : LengthFunction I X) (x : X) (v : TangentSpace I x) : 0 ≤ L x v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (L.pos_of_ne_zero x hv).le

theorem pos_iff_ne_zero (L : LengthFunction I X) (x : X) {v : TangentSpace I x} :
    0 < L x v ↔ v ≠ 0 := ⟨fun h hv ↦ by simp [hv] at h, L.pos_of_ne_zero x⟩

theorem eq_zero_iff (L : LengthFunction I X) (x : X) {v : TangentSpace I x} :
    L x v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by_contra fun hv ↦ (L.pos_of_ne_zero x hv).ne' h, fun h ↦ by simp [h]⟩

@[simp]
theorem map_neg (L : LengthFunction I X) (x : X) (v : TangentSpace I x) : L x (-v) = L x v := by
  rw [← neg_one_smul ℂ v, L.map_smul, norm_neg, norm_one, one_mul]

/-- Fiberwise continuity of `L x : TangentSpace I x → ℝ`. -/
theorem continuous_apply (L : LengthFunction I X) (x : X) : Continuous (L x) :=
  L.continuous_uncurry.comp (FiberBundle.continuous_totalSpaceMk EX (E := TangentSpace I) x)

/-- Pullback of a `LengthFunction` along a smooth holomorphic immersion $\varphi : Y \to X$. -/
def pullback
    {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] [TopologicalSpace HY]
    (J : ModelWithCorners ℂ EY HY)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y]
    (L : LengthFunction I X) (φ : Y → X) (hφ : ContMDiff J I ∞ φ)
    (hinj : ∀ y, Function.Injective (mfderiv J I φ y)) : LengthFunction J Y where
  toFun y v := L (φ y) (mfderiv J I φ y v)
  continuous_uncurry := by
    have hφ1 : ContMDiff J I (0 + 1) φ := hφ.of_le (ENat.LEInfty.out : (1 : ℕ∞ω) ≤ ∞)
    exact L.continuous_uncurry.comp (hφ1.contMDiff_tangentMap le_rfl).continuous
  map_smul y c v := by rw [ContinuousLinearMap.map_smul]; exact L.map_smul (φ y) c _
  pos_of_ne_zero y {_} hv :=
    L.pos_of_ne_zero (φ y) ((map_ne_zero_iff (mfderiv J I φ y) (hinj y)).mpr hv)

@[simp]
theorem pullback_apply
    {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] [TopologicalSpace HY]
    (J : ModelWithCorners ℂ EY HY)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y]
    (L : LengthFunction I X) (φ : Y → X) (hφ : ContMDiff J I ∞ φ)
    (hinj : ∀ y, Function.Injective (mfderiv J I φ y)) (y : Y) (v : TangentSpace J y) :
    L.pullback J φ hφ hinj y v = L (φ y) (mfderiv J I φ y v) := by rfl

end LengthFunction

/-- A map $f : \mathbb{C} \to X$ is a **length-function Brody curve** for `L` if $f$ is holomorphic
and $L_{f(z)}(f'(z)) \le c$ for all $z \in \mathbb{C}$ and some $c > 0$. -/
def IsLengthBrodyCurve (L : LengthFunction I X) (f : ℂ → X) : Prop :=
  MDifferentiable 𝓘(ℂ) I f ∧ ∃ c > 0, ∀ z : ℂ, L (f z) (curveDeriv I f z) ≤ c

theorem isLengthBrodyCurve_def (L : LengthFunction I X) (f : ℂ → X) :
    IsLengthBrodyCurve I L f =
      (MDifferentiable 𝓘(ℂ) I f ∧ ∃ c > 0, ∀ z : ℂ, L (f z) (curveDeriv I f z) ≤ c) := by rfl

@[grind =]
theorem isLengthBrodyCurve_iff {L : LengthFunction I X} {f : ℂ → X} :
    IsLengthBrodyCurve I L f ↔
      MDifferentiable 𝓘(ℂ) I f ∧ ∃ c > 0, ∀ z : ℂ, L (f z) (curveDeriv I f z) ≤ c := by rfl

theorem isLengthBrodyCurve_const (L : LengthFunction I X) (x₀ : X) :
    IsLengthBrodyCurve I L (fun _ : ℂ ↦ x₀) :=
  ⟨mdifferentiable_const, 1, zero_lt_one, fun _ ↦ by simp⟩

end LengthFunctions

/-! ### 4. Brody curves (`IsBrodyCurve`, `hermitianToLengthFunction`) -/

section BrodyCurves

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X]

private theorem tangentCoordChange_restrictScalars_model {x y z : X}
    (hz : z ∈ (chartAt HX x).source ∩ (chartAt HX y).source) :
    tangentCoordChange (I.restrictScalars ℝ) x y z =
      (tangentCoordChange I x y z).restrictScalars ℝ := by
  have hz' : z ∈ (extChartAt I x).source ∩ (extChartAt I y).source := by
    simpa only [extChartAt_source] using hz
  have hzR : z ∈ (extChartAt (I.restrictScalars ℝ) x).source ∩
      (extChartAt (I.restrictScalars ℝ) y).source := by
    simpa only [ModelWithCorners.extChartAt_restrictScalars] using hz'
  have h₁ := (hasFDerivWithinAt_tangentCoordChange (I := I) hz').restrictScalars ℝ
  have h₂ := hasFDerivWithinAt_tangentCoordChange (I := I.restrictScalars ℝ) hzR
  rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at h₁ h₂
  rw [ModelWithCorners.extChartAt_restrictScalars ℝ I x,
    ModelWithCorners.extChartAt_restrictScalars ℝ I y] at h₂
  exact h₂.unique h₁

private theorem continuous_totalSpace_toRealTangentEquiv :
    Continuous (fun p : TangentBundle I X ↦
      (⟨p.proj, toRealTangentEquiv I p.proj p.snd⟩ : TangentBundle (I.restrictScalars ℝ) X)) := by
  apply continuous_iff_continuousAt.mpr; intro p
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj EX (TangentSpace I)).continuousAt, ?_⟩
  have hchart := ((FiberBundle.continuousAt_totalSpace EX
    (id : TangentBundle I X → _) (x₀ := p)).1 continuousAt_id).2
  apply hchart.congr_of_eventuallyEq
  filter_upwards [(FiberBundle.continuous_proj EX (TangentSpace I)).continuousAt
    ((chartAt HX p.proj).open_source.mem_nhds (mem_chart_source HX p.proj))] with q hq
  have hcoord := tangentCoordChange_restrictScalars_model I
    (x := q.proj) (y := p.proj) ⟨mem_chart_source HX q.proj, hq⟩
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  dsimp only [id_eq]
  rw [toRealTangentEquiv_def, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_restrictScalars']
  change tangentCoordChange (I.restrictScalars ℝ) q.proj p.proj q.proj
      (tangentSpaceCastModel I q.proj q.snd) =
    tangentCoordChange I q.proj p.proj q.proj (tangentSpaceCastModel I q.proj q.snd)
  rw [hcoord]; rfl

/-- Canonical conversion of a Hermitian metric `E` into a `LengthFunction I X`. -/
def hermitianToLengthFunction
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _))
    (hE : IsHermitianMetric I E) : LengthFunction I X where
  toFun := hermitianNorm I E
  continuous_uncurry := by
    open scoped Bundle in
    let _ : RiemannianBundle (fun x : X ↦ TangentSpace (I.restrictScalars ℝ) x) :=
      ⟨E.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle EX (fun x : X ↦ TangentSpace (I.restrictScalars ℝ) x) :=
      ⟨⟨E.inner, E.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    have hcont := continuous_totalSpace_toRealTangentEquiv I (X := X)
    exact Real.continuous_sqrt.comp (hcont.inner_bundle hcont)
  map_smul := hermitianNorm_smul I hE
  pos_of_ne_zero x {_} hv := (hermitianNorm_pos_iff I E x).mpr hv

@[simp]
theorem hermitianToLengthFunction_apply
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _))
    (hE : IsHermitianMetric I E) (x : X) (v : TangentSpace I x) :
    hermitianToLengthFunction I E hE x v = hermitianNorm I E x v := by rfl

/-- A map $f : \mathbb{C} \to X$ is an **$E$-Brody curve** if $f$ is holomorphic on $\mathbb{C}$ and
there exists $c > 0$ such that $|f'(z)|_E \le c$ for every $z \in \mathbb{C}$. -/
def IsBrodyCurve
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) (f : ℂ → X) : Prop :=
  MDifferentiable 𝓘(ℂ) I f ∧ ∃ c > 0, ∀ z : ℂ, hermitianNorm I E (f z) (curveDeriv I f z) ≤ c

theorem isBrodyCurve_def
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) (f : ℂ → X) :
    IsBrodyCurve I E f = (MDifferentiable 𝓘(ℂ) I f ∧
      ∃ c > 0, ∀ z : ℂ, hermitianNorm I E (f z) (curveDeriv I f z) ≤ c) := by rfl

@[simp, grind =]
theorem isBrodyCurve_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)} {f : ℂ → X} :
    IsBrodyCurve I E f ↔ MDifferentiable 𝓘(ℂ) I f ∧
      ∃ c > 0, ∀ z : ℂ, hermitianNorm I E (f z) (curveDeriv I f z) ≤ c := by rfl

theorem isBrodyCurve_const
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) (x₀ : X) :
    IsBrodyCurve I E (fun _ : ℂ ↦ x₀) :=
  ⟨mdifferentiable_const, 1, zero_lt_one, fun _ ↦ by simp⟩

@[simp, grind =]
theorem isLengthBrodyCurve_hermitianToLengthFunction_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) {f : ℂ → X} :
    IsLengthBrodyCurve I (hermitianToLengthFunction I E hE) f ↔ IsBrodyCurve I E f := by rfl

end BrodyCurves

/-! ### 5. Uniform convergence on compact subsets (`TendstoOnCompacts`) -/

section TendstoOnCompacts

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- Intrinsic compact-open convergence of $F : \mathbb{N} \to \mathbb{C} \to X$ to
$g : \mathbb{C} \to X$ on $\Omega \subseteq \mathbb{C}$. -/
def TendstoOnCompacts (F : ℕ → ℂ → X) (g : ℂ → X) (Ω : Set ℂ) : Prop :=
  ContinuousOn g Ω ∧
    ∀ K ⊆ Ω, IsCompact K → ∀ U : Set X, IsOpen U → MapsTo g K U → ∀ᶠ j in atTop, MapsTo (F j) K U

theorem tendstoOnCompacts_def (F : ℕ → ℂ → X) (g : ℂ → X) (Ω : Set ℂ) :
    TendstoOnCompacts F g Ω = (ContinuousOn g Ω ∧
      ∀ K ⊆ Ω, IsCompact K → ∀ U : Set X, IsOpen U → MapsTo g K U →
        ∀ᶠ j in atTop, MapsTo (F j) K U) := by rfl

@[simp, grind =]
theorem tendstoOnCompacts_iff {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ} :
    TendstoOnCompacts F g Ω ↔ ContinuousOn g Ω ∧
      ∀ K ⊆ Ω, IsCompact K → ∀ U : Set X, IsOpen U → MapsTo g K U →
        ∀ᶠ j in atTop, MapsTo (F j) K U := by rfl

theorem TendstoOnCompacts.mono {F : ℕ → ℂ → X} {g : ℂ → X} {Ω₁ Ω₂ : Set ℂ}
    (h : TendstoOnCompacts F g Ω₂) (hΩ : Ω₁ ⊆ Ω₂) : TendstoOnCompacts F g Ω₁ :=
  ⟨h.1.mono hΩ, fun K hK₁ hK U hU hMaps ↦ h.2 K (hK₁.trans hΩ) hK U hU hMaps⟩

/-- Postcomposition with a continuous map $\varphi : X \to Y$ preserves `TendstoOnCompacts`. -/
theorem TendstoOnCompacts.comp_continuous {Y : Type*} [TopologicalSpace Y]
    {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ} {φ : X → Y}
    (h : TendstoOnCompacts F g Ω) (hφ : Continuous φ) :
    TendstoOnCompacts (fun j ↦ φ ∘ F j) (φ ∘ g) Ω :=
  ⟨hφ.comp_continuousOn h.1, fun K hKΩ hK V hV hMaps ↦
    (h.2 K hKΩ hK (φ ⁻¹' V) (hV.preimage hφ) hMaps).mono fun _ hj _ hz ↦ hj hz⟩

/-- Precomposition with $\psi : \mathbb{C} \to \mathbb{C}$ continuous on $\Omega'$ with
$\psi(\Omega') \subseteq \Omega$ preserves `TendstoOnCompacts`. -/
theorem TendstoOnCompacts.precomp_continuousOn
    {F : ℕ → ℂ → X} {g : ℂ → X} {Ω' Ω : Set ℂ} {ψ : ℂ → ℂ}
    (h : TendstoOnCompacts F g Ω) (hψ : ContinuousOn ψ Ω') (hMapsψ : MapsTo ψ Ω' Ω) :
    TendstoOnCompacts (fun j ↦ F j ∘ ψ) (g ∘ ψ) Ω' := by
  refine ⟨h.1.comp hψ hMapsψ, fun K' hK'Ω' hK' U hU hMaps ↦ ?_⟩
  have hK : IsCompact (ψ '' K') := hK'.image_of_continuousOn (hψ.mono hK'Ω')
  have hKΩ : ψ '' K' ⊆ Ω := image_subset_iff.mpr (hK'Ω'.trans hMapsψ.subset_preimage)
  have hMapsImg : MapsTo g (ψ '' K') U := by rintro _ ⟨z, hz, rfl⟩; exact hMaps hz
  exact (h.2 (ψ '' K') hKΩ hK U hU hMapsImg).mono fun _ hj _ hz ↦ hj (mem_image_of_mem ψ hz)

/-- Pointwise convergence at any $z \in \Omega$ from `TendstoOnCompacts`. -/
theorem TendstoOnCompacts.tendsto_at {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ}
    (h : TendstoOnCompacts F g Ω) {z : ℂ} (hz : z ∈ Ω) :
    Tendsto (fun j ↦ F j z) atTop (𝓝 (g z)) :=
  tendsto_nhds.mpr fun U hU hgz ↦
    (h.2 {z} (singleton_subset_iff.mpr hz) isCompact_singleton U hU
      (mapsTo_singleton.mpr hgz)).mono fun _ hj ↦ hj (mem_singleton z)

/-- Subsequence invariance along any index map tending to `atTop`. -/
theorem TendstoOnCompacts.comp_tendsto {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ}
    (h : TendstoOnCompacts F g Ω) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoOnCompacts (fun k ↦ F (φ k)) g Ω :=
  ⟨h.1, fun K hKΩ hK U hU hMaps ↦ hφ.eventually (h.2 K hKΩ hK U hU hMaps)⟩

/-- Subsequence invariance along a strictly monotone extraction $\varphi : \mathbb{N} \to
\mathbb{N}$. -/
theorem TendstoOnCompacts.subseq {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ}
    (h : TendstoOnCompacts F g Ω) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoOnCompacts (fun k ↦ F (φ k)) g Ω := h.comp_tendsto hφ.tendsto_atTop

/-- Sequence congruence when $F_1$ and $F_2$ agree eventually on compact subsets of $\Omega$. -/
theorem TendstoOnCompacts.congr {F₁ F₂ : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ}
    (h : TendstoOnCompacts F₁ g Ω)
    (hEq : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ j in atTop, ∀ z ∈ K, F₁ j z = F₂ j z) :
    TendstoOnCompacts F₂ g Ω := by
  refine ⟨h.1, fun K hKΩ hK U hU hMaps ↦ ?_⟩
  filter_upwards [h.2 K hKΩ hK U hU hMaps, hEq K hKΩ hK] with _ hj hF z hz
  exact hF z hz ▸ hj hz

/-- Symmetric congruence equivalence under eventual equality on compact subsets of $\Omega$. -/
theorem tendstoOnCompacts_congr {F₁ F₂ : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ}
    (hEq : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ j in atTop, ∀ z ∈ K, F₁ j z = F₂ j z) :
    TendstoOnCompacts F₁ g Ω ↔ TendstoOnCompacts F₂ g Ω :=
  ⟨fun h ↦ h.congr hEq,
   fun h ↦ h.congr fun K hKΩ hK ↦ (hEq K hKΩ hK).mono fun _ hj z hz ↦ (hj z hz).symm⟩

end TopologicalSpace

section UniformSpace

variable {Y : Type*} [UniformSpace Y]

/-- **Compact-open vs. uniform convergence on compacts**: in any `UniformSpace`,
`TendstoOnCompacts F g Ω` holds iff `ContinuousOn g Ω` and `TendstoUniformlyOn F g atTop K` on every
compact $K \subseteq \Omega$. -/
theorem tendstoOnCompacts_iff_continuousOn_and_tendstoUniformlyOn
    {F : ℕ → ℂ → Y} {g : ℂ → Y} {Ω : Set ℂ} :
    TendstoOnCompacts F g Ω ↔
      ContinuousOn g Ω ∧ ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F g atTop K := by
  constructor
  · rintro ⟨hg, hMapsAll⟩
    refine ⟨hg, fun K hKΩ hK ↦ ?_⟩
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK]
    intro U hU x hx
    rcases comp_open_symm_mem_uniformity_sets hU with ⟨V, hV, hVo, hVsymm, hVU⟩
    rcases mem_uniformity_isClosed hV with ⟨W, hW, hWc, hWV⟩
    let s : Set ℂ := K ∩ g ⁻¹' SetRel.ball W (g x)
    have hgK : ContinuousOn g K := hg.mono hKΩ
    have hs_nhds : s ∈ 𝓝[K] x :=
      inter_mem self_mem_nhdsWithin ((hgK x hx).preimage_mem_nhdsWithin
        (SetRel.ball_mem_nhds _ hW))
    have hs_closed : IsClosed s :=
      hgK.preimage_isClosed_of_isClosed hK.isClosed (UniformSpace.isClosed_ball _ hWc)
    have hs_compact : IsCompact s := hK.of_isClosed_subset hs_closed inter_subset_left
    have hs_maps : MapsTo g s (SetRel.ball V (g x)) := fun _ hz ↦ hWV hz.2
    refine ⟨s, hs_nhds, ?_⟩
    refine (hMapsAll s (inter_subset_left.trans hKΩ) hs_compact
      (SetRel.ball V (g x)) (UniformSpace.isOpen_ball _ hVo) hs_maps).mono fun j hj z hz ↦ ?_
    exact hVU ⟨g x, hs_maps hz, SetRel.symm V (hj hz)⟩
  · rintro ⟨hg, hUnif⟩
    refine ⟨hg, fun K hKΩ hK U hU hMaps ↦ ?_⟩
    rcases lebesgue_number_of_compact_open (hK.image_of_continuousOn (hg.mono hKΩ))
      hU hMaps.image_subset with ⟨V, hV, -, hVf⟩
    filter_upwards [hUnif K hKΩ hK (SetRel.inv V) (symm_le_uniformity hV)] with j hj z hz
    exact hVf (g z) (mem_image_of_mem g hz) (hj z hz)

/-- On an open set $\Omega \subseteq \mathbb{C}$ when `F j` is eventually continuous on `Ω`,
`TendstoOnCompacts` is equivalent to `TendstoUniformlyOn` on compact subsets of `Ω`. -/
theorem tendstoOnCompacts_iff_tendstoUniformlyOn
    {F : ℕ → ℂ → Y} {g : ℂ → Y} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ j in atTop, ContinuousOn (F j) Ω) :
    TendstoOnCompacts F g Ω ↔ ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F g atTop K := by
  rw [tendstoOnCompacts_iff_continuousOn_and_tendstoUniformlyOn]
  refine ⟨And.right, fun hUnif ↦ ⟨fun z hz ↦ ?_, hUnif⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hsub : Metric.closedBall z r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hgK : ContinuousOn g (Metric.closedBall z r) :=
    (hUnif _ hsub (isCompact_closedBall z r)).continuousOn
      (hF.mono fun _ hj ↦ hj.mono hsub).frequently
  exact ((hgK z (Metric.mem_closedBall_self hr.le)).continuousAt
    (Metric.closedBall_mem_nhds z hr)).continuousWithinAt

end UniformSpace

section RiemannianDistance

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X] [RegularSpace X]

/-- On a regular complex manifold `(X, E)`, `TendstoOnCompacts` is equivalent to `ContinuousOn g Ω`
and `TendstoUniformlyOn` on compact subsets for the Riemannian distance of `E`. -/
theorem tendstoOnCompacts_iff_continuousOn_and_riemannian_tendstoUniformlyOn
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _))
    {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ} :
    let _ : RiemannianBundle (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
      ⟨E.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle EX (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
      ⟨⟨E.inner, E.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    let _ : PseudoEMetricSpace X := .ofRiemannianMetric (I.restrictScalars ℝ) X
    TendstoOnCompacts F g Ω ↔
      ContinuousOn g Ω ∧ ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F g atTop K := by
  let _ : RiemannianBundle (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
    ⟨E.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle EX (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
    ⟨⟨E.inner, E.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let _ : PseudoEMetricSpace X := .ofRiemannianMetric (I.restrictScalars ℝ) X
  exact tendstoOnCompacts_iff_continuousOn_and_tendstoUniformlyOn

/-- On an open set $\Omega \subseteq \mathbb{C}$ when `F j` is eventually continuous on `Ω`,
`TendstoOnCompacts` on `(X, E)` is equivalent to `TendstoUniformlyOn` on compacts for `E`'s
Riemannian distance. -/
theorem tendstoOnCompacts_iff_riemannian_tendstoUniformlyOn
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _))
    {F : ℕ → ℂ → X} {g : ℂ → X} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ j in atTop, ContinuousOn (F j) Ω) :
    let _ : RiemannianBundle (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
      ⟨E.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle EX (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
      ⟨⟨E.inner, E.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    let _ : PseudoEMetricSpace X := .ofRiemannianMetric (I.restrictScalars ℝ) X
    TendstoOnCompacts F g Ω ↔ ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F g atTop K := by
  let _ : RiemannianBundle (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
    ⟨E.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle EX (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
    ⟨⟨E.inner, E.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let _ : PseudoEMetricSpace X := .ofRiemannianMetric (I.restrictScalars ℝ) X
  exact tendstoOnCompacts_iff_tendstoUniformlyOn hΩ hF

end RiemannianDistance

end TendstoOnCompacts

/-! ### 6. Normal families, non-normal families, and compactly divergent sequences -/

section NormalAndCompactlyDivergent

/-- A family $\mathcal{F}$ is **normal** on $\Delta \subseteq \mathbb{C}$ if every sequence in
$\mathcal{F}$ admits a subsequence converging uniformly on compact subsets of $\Delta$. -/
def IsNormalFamily {X : Type*} [TopologicalSpace X] (Δ : Set ℂ) (ℱ : Set (ℂ → X)) : Prop :=
  ∀ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) →
    ∃ (φ : ℕ → ℕ) (g : ℂ → X), StrictMono φ ∧ TendstoOnCompacts (fun k ↦ f (φ k)) g Δ

theorem isNormalFamily_def {X : Type*} [TopologicalSpace X] (Δ : Set ℂ) (ℱ : Set (ℂ → X)) :
    IsNormalFamily Δ ℱ = ∀ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (g : ℂ → X), StrictMono φ ∧ TendstoOnCompacts (fun k ↦ f (φ k)) g Δ := by rfl

@[simp, grind =]
theorem isNormalFamily_iff {X : Type*} [TopologicalSpace X] {Δ : Set ℂ} {ℱ : Set (ℂ → X)} :
    IsNormalFamily Δ ℱ ↔ ∀ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (g : ℂ → X), StrictMono φ ∧ TendstoOnCompacts (fun k ↦ f (φ k)) g Δ := by rfl

/-- Characterization of `IsNormalFamily` in a uniform space via `TendstoUniformlyOn`. -/
theorem isNormalFamily_iff_tendstoUniformlyOn {Y : Type*} [UniformSpace Y]
    {Δ : Set ℂ} {ℱ : Set (ℂ → Y)} :
    IsNormalFamily Δ ℱ ↔ ∀ f : ℕ → ℂ → Y, (∀ j, f j ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (g : ℂ → Y), StrictMono φ ∧
        (ContinuousOn g Δ ∧
          ∀ K ⊆ Δ, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K) := by
  simp only [isNormalFamily_iff, tendstoOnCompacts_iff_continuousOn_and_tendstoUniformlyOn]

/-- Open-domain uniform-space characterization of `IsNormalFamily` for continuous families. -/
theorem isNormalFamily_iff_tendstoUniformlyOn_of_isOpen {Y : Type*} [UniformSpace Y]
    {Δ : Set ℂ} {ℱ : Set (ℂ → Y)} (hΔ : IsOpen Δ) (hℱ : ∀ h ∈ ℱ, ContinuousOn h Δ) :
    IsNormalFamily Δ ℱ ↔ ∀ f : ℕ → ℂ → Y, (∀ j, f j ∈ ℱ) →
      ∃ (φ : ℕ → ℕ) (g : ℂ → Y), StrictMono φ ∧
        ∀ K ⊆ Δ, IsCompact K → TendstoUniformlyOn (fun k ↦ f (φ k)) g atTop K := by
  rw [isNormalFamily_iff]
  refine forall₂_congr fun f hf ↦ exists_congr fun φ ↦ exists_congr fun g ↦
    and_congr_right fun _ ↦ ?_
  exact tendstoOnCompacts_iff_tendstoUniformlyOn hΔ (Eventually.of_forall fun k ↦ hℱ _ (hf (φ k)))

/-- A family $\mathcal{F}$ of holomorphic mappings on $\Delta$ into $(X, I)$ is **non-normal** if
every $f \in \mathcal{F}$ is holomorphic on $\Delta$ and $\mathcal{F}$ is not normal on $\Delta$. -/
def IsNonNormalFamily
    {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
    (I : ModelWithCorners ℂ EX HX) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
    (Δ : Set ℂ) (ℱ : Set (ℂ → X)) : Prop :=
  (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) ∧ ¬ IsNormalFamily Δ ℱ

theorem isNonNormalFamily_def
    {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
    (I : ModelWithCorners ℂ EX HX) {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
    (Δ : Set ℂ) (ℱ : Set (ℂ → X)) :
    IsNonNormalFamily I Δ ℱ =
      ((∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) ∧ ¬ IsNormalFamily Δ ℱ) := by rfl

@[simp, grind =]
theorem isNonNormalFamily_iff
    {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
    {I : ModelWithCorners ℂ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
    {Δ : Set ℂ} {ℱ : Set (ℂ → X)} :
    IsNonNormalFamily I Δ ℱ ↔
      (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) ∧ ¬ IsNormalFamily Δ ℱ := by rfl

/-- A sequence $f : \mathbb{N} \to \mathbb{C} \to X$ is **compactly divergent** on $\Delta$ if for
all compacts $K \subseteq \Delta$ and $L \subseteq X$, eventually $f_j(K) \cap L = \emptyset$. -/
def IsCompactlyDivergent {X : Type*} [TopologicalSpace X]
    (Δ : Set ℂ) (f : ℕ → ℂ → X) : Prop :=
  ∀ K ⊆ Δ, IsCompact K → ∀ L : Set X, IsCompact L → ∃ j₀ : ℕ, ∀ j ≥ j₀, (f j '' K) ∩ L = ∅

theorem isCompactlyDivergent_def {X : Type*} [TopologicalSpace X]
    (Δ : Set ℂ) (f : ℕ → ℂ → X) :
    IsCompactlyDivergent Δ f = ∀ K ⊆ Δ, IsCompact K → ∀ L : Set X, IsCompact L →
      ∃ j₀ : ℕ, ∀ j ≥ j₀, (f j '' K) ∩ L = ∅ := by rfl

@[simp, grind =]
theorem isCompactlyDivergent_iff {X : Type*} [TopologicalSpace X]
    {Δ : Set ℂ} {f : ℕ → ℂ → X} :
    IsCompactlyDivergent Δ f ↔ ∀ K ⊆ Δ, IsCompact K → ∀ L : Set X, IsCompact L →
      ∃ j₀ : ℕ, ∀ j ≥ j₀, (f j '' K) ∩ L = ∅ := by rfl

theorem IsCompactlyDivergent.subseq {X : Type*} [TopologicalSpace X]
    {Δ : Set ℂ} {f : ℕ → ℂ → X} (h : IsCompactlyDivergent Δ f)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsCompactlyDivergent Δ (fun k ↦ f (φ k)) := fun K hKΔ hK L hL ↦
  let ⟨j₀, hj₀⟩ := h K hKΔ hK L hL
  ⟨j₀, fun k hk ↦ hj₀ (φ k) (hk.trans (hφ.id_le k))⟩

/-- A sequence fixing $f_j(z_0) = y_0$ at $z_0 \in \Delta$ is not compactly divergent on
$\Delta$. -/
theorem not_isCompactlyDivergent_of_fixed_point {X : Type*} [TopologicalSpace X]
    {Δ : Set ℂ} {f : ℕ → ℂ → X} {z₀ : ℂ} {y₀ : X}
    (hz₀ : z₀ ∈ Δ) (hfix : ∀ j, f j z₀ = y₀) : ¬ IsCompactlyDivergent Δ f := fun hdiv ↦ by
  obtain ⟨j₀, hj₀⟩ :=
    hdiv {z₀} (singleton_subset_iff.mpr hz₀) isCompact_singleton {y₀} isCompact_singleton
  exact eq_empty_iff_forall_notMem.mp (hj₀ j₀ le_rfl) y₀
    ⟨⟨z₀, mem_singleton z₀, hfix j₀⟩, mem_singleton y₀⟩

/-- A family $\mathcal{F}$ fixing a common value at $z_0 \in \Delta$ contains no compactly divergent
sequence on $\Delta$. -/
theorem not_exists_isCompactlyDivergent_of_fixed_point {X : Type*} [TopologicalSpace X]
    {Δ : Set ℂ} {ℱ : Set (ℂ → X)} {z₀ : ℂ} {y₀ : X}
    (hz₀ : z₀ ∈ Δ) (hfix : ∀ g ∈ ℱ, g z₀ = y₀) :
    ¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f :=
  fun ⟨f, hfℱ, hdiv⟩ ↦ not_isCompactlyDivergent_of_fixed_point hz₀ (fun j ↦ hfix (f j) (hfℱ j)) hdiv

end NormalAndCompactlyDivergent

/-! ### 7. $E$-limit type and length-function limit type -/

section LengthLimitType

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX)
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X]

/-- Length-function analogue of `IsELimitTypeOn` on $\Delta \subseteq \mathbb{C}$. -/
def IsLengthLimitTypeOn (L : LengthFunction I X) (Δ : Set ℂ) : Prop :=
  ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
    (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
    ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
      (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧ (∀ j, f j ∈ ℱ) ∧
      (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ IsLengthBrodyCurve I L g ∧
      (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧ TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ

theorem isLengthLimitTypeOn_def (L : LengthFunction I X) (Δ : Set ℂ) :
    IsLengthLimitTypeOn I L Δ =
      ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
        (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
        ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
          (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧ (∀ j, f j ∈ ℱ) ∧
          (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ IsLengthBrodyCurve I L g ∧
          (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧
          TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ := by rfl

@[grind =]
theorem isLengthLimitTypeOn_iff {L : LengthFunction I X} {Δ : Set ℂ} :
    IsLengthLimitTypeOn I L Δ ↔
      ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
        (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
        ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
          (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧ (∀ j, f j ∈ ℱ) ∧
          (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ IsLengthBrodyCurve I L g ∧
          (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧
          TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ := by rfl

/-- Length-function analogue of `IsELimitType` over all open connected domains $\Delta$. -/
def IsLengthLimitType (L : LengthFunction I X) : Prop :=
  ∀ Δ : Set ℂ, IsOpen Δ → IsConnected Δ → IsLengthLimitTypeOn I L Δ

theorem isLengthLimitType_def (L : LengthFunction I X) :
    IsLengthLimitType I L =
      ∀ Δ : Set ℂ, IsOpen Δ → IsConnected Δ → IsLengthLimitTypeOn I L Δ := by rfl

@[grind =]
theorem isLengthLimitType_iff {L : LengthFunction I X} :
    IsLengthLimitType I L ↔
      ∀ Δ : Set ℂ, IsOpen Δ → IsConnected Δ → IsLengthLimitTypeOn I L Δ := by rfl

end LengthLimitType

section ELimitType

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℂ EX] [TopologicalSpace HX]
  (I : ModelWithCorners ℂ EX HX) [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold I ∞ X]

/-- $(X, E)$ is of **$E$-limit type on $\Delta$** if every non-normal holomorphic family on $\Delta$
without compactly divergent sequences admits a Zalcman-rescaled limit to a non-constant $E$-Brody
curve $g : \mathbb{C} \to X$. -/
def IsELimitTypeOn
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) (Δ : Set ℂ) : Prop :=
  ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
    (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
    ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
      (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧ (∀ j, f j ∈ ℱ) ∧
      (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ IsBrodyCurve I E g ∧
      (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧ TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ

theorem isELimitTypeOn_def
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) (Δ : Set ℂ) :
    IsELimitTypeOn I E Δ =
      ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
        (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
        ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
          (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧ (∀ j, f j ∈ ℱ) ∧
          (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ IsBrodyCurve I E g ∧
          (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧
          TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ := by rfl

@[simp, grind =]
theorem isELimitTypeOn_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)} {Δ : Set ℂ} :
    IsELimitTypeOn I E Δ ↔
      ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
        (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
        ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
          (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧ (∀ j, f j ∈ ℱ) ∧
          (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧ IsBrodyCurve I E g ∧
          (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧
          TendstoOnCompacts (fun j ξ ↦ f j (p j + ρ j * ξ)) g Set.univ := by rfl

/-- $(X, E)$ is of **$E$-limit type** if `IsELimitTypeOn I E Δ` holds on every open connected domain
$\Delta \subseteq \mathbb{C}$. -/
def IsELimitType
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) : Prop :=
  ∀ Δ : Set ℂ, IsOpen Δ → IsConnected Δ → IsELimitTypeOn I E Δ

theorem isELimitType_def
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) :
    IsELimitType I E = ∀ Δ : Set ℂ, IsOpen Δ → IsConnected Δ → IsELimitTypeOn I E Δ := by rfl

@[simp, grind =]
theorem isELimitType_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)} :
    IsELimitType I E ↔ ∀ Δ : Set ℂ, IsOpen Δ → IsConnected Δ → IsELimitTypeOn I E Δ := by rfl

theorem not_isELimitType_of_not_isELimitTypeOn
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    {Δ : Set ℂ} (hOpen : IsOpen Δ) (hConn : IsConnected Δ) (hNot : ¬ IsELimitTypeOn I E Δ) :
    ¬ IsELimitType I E := fun h ↦ hNot (h Δ hOpen hConn)

@[simp, grind =]
theorem isLengthLimitTypeOn_hermitianToLengthFunction_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) {Δ : Set ℂ} :
    IsLengthLimitTypeOn I (hermitianToLengthFunction I E hE) Δ ↔ IsELimitTypeOn I E Δ := by rfl

@[simp, grind =]
theorem isLengthLimitType_hermitianToLengthFunction_iff
    {E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)}
    (hE : IsHermitianMetric I E) :
    IsLengthLimitType I (hermitianToLengthFunction I E hE) ↔ IsELimitType I E := by rfl

/-- On a regular complex manifold `(X, E)`, `IsELimitTypeOn I E Δ` is equivalent to its formulation
using `TendstoUniformlyOn` on compact subsets of $\mathbb{C}$ for `E`'s Riemannian distance. -/
theorem isELimitTypeOn_iff_tendstoUniformlyOn [RegularSpace X]
    (E : Bundle.ContMDiffRiemannianMetric (I.restrictScalars ℝ) ∞ EX
      (TangentSpace (I.restrictScalars ℝ) : X → Type _)) (Δ : Set ℂ) :
    let _ : RiemannianBundle (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
      ⟨E.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle EX (TangentSpace (I.restrictScalars ℝ) : X → Type _) :=
      ⟨⟨E.inner, E.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
    let _ : PseudoEMetricSpace X := .ofRiemannianMetric (I.restrictScalars ℝ) X
    IsELimitTypeOn I E Δ ↔
      ∀ ℱ : Set (ℂ → X), (∀ f ∈ ℱ, MDifferentiableOn 𝓘(ℂ) I f Δ) → ¬ IsNormalFamily Δ ℱ →
        (¬ ∃ f : ℕ → ℂ → X, (∀ j, f j ∈ ℱ) ∧ IsCompactlyDivergent Δ f) →
        ∃ (p : ℕ → ℂ) (p₀ : ℂ) (f : ℕ → ℂ → X) (ρ : ℕ → ℝ) (g : ℂ → X),
          (∀ j, p j ∈ Δ) ∧ p₀ ∈ Δ ∧ Tendsto p atTop (𝓝 p₀) ∧
          (∀ j, f j ∈ ℱ) ∧ (∀ j, 0 < ρ j) ∧ Tendsto ρ atTop (𝓝 0) ∧
          IsBrodyCurve I E g ∧ (∃ z₁ z₂ : ℂ, g z₁ ≠ g z₂) ∧
          ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn (fun j ξ ↦ f j (p j + ρ j * ξ)) g atTop K := by
  dsimp only
  rw [isELimitTypeOn_iff]
  refine forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ exists_congr fun p ↦ exists_congr fun _ ↦ exists_congr fun f ↦
    exists_congr fun ρ ↦ exists_congr fun g ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun hgBrody ↦ and_congr_right fun _ ↦ ?_
  have hRiem := tendstoOnCompacts_iff_continuousOn_and_riemannian_tendstoUniformlyOn I E
    (F := fun j ξ ↦ f j (p j + ρ j * ξ)) (g := g) (Ω := Set.univ)
  dsimp only at hRiem
  rw [hRiem]
  have hgCont : ContinuousOn g Set.univ := hgBrody.1.continuous.continuousOn
  exact ⟨fun ⟨_, hK⟩ K hK' ↦ hK K (subset_univ K) hK', fun hK ↦ ⟨hgCont, fun K _ hK' ↦ hK K hK'⟩⟩

end ELimitType

/-! ### 8. Flat Hermitian metric and benchmark witnesses on $(\mathbb{C}, \mathrm{flat})$ -/

section FlatBenchmarks

/-- Canonical flat smooth Riemannian metric on any complex inner product space `F` modelled on
`𝓘(ℂ, F)`. -/
def flatHermitianMetric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    Bundle.ContMDiffRiemannianMetric ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) ∞ F
      (TangentSpace ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) : F → Type _) :=
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  let b : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ (E := F)
  { inner x :=
      let e := (tangentSpaceCastModel
        ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x).toContinuousLinearMap
      (ContinuousLinearMap.precomp ℝ e).comp (b.comp e)
    symm x u v := by
      let e := (tangentSpaceCastModel
        ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x).toContinuousLinearMap
      change inner ℝ (e u) (e v) = inner ℝ (e v) (e u)
      exact real_inner_comm (e v) (e u)
    pos x v hv := by
      let e := tangentSpaceCastModel ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x
      change 0 < inner ℝ (e v) (e v)
      exact real_inner_self_pos.mpr ((map_ne_zero_iff e e.injective).mpr hv)
    isVonNBounded x := by
      let e := tangentSpaceCastModel ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x
      have hball : {v : TangentSpace ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x |
          inner ℝ (e v) (e v) < 1} = e.symm '' Metric.ball (0 : F) 1 := by
        ext v
        constructor
        · intro hv
          refine ⟨e v, ?_, e.symm_apply_apply v⟩
          rw [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner]
          exact ((Real.sqrt_lt_sqrt_iff real_inner_self_nonneg).mpr hv).trans_eq Real.sqrt_one
        · rintro ⟨w, hw, rfl⟩
          rw [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner] at hw
          change inner ℝ (e (e.symm w)) (e (e.symm w)) < 1
          rw [e.apply_symm_apply]
          exact (Real.sqrt_lt_sqrt_iff real_inner_self_nonneg).mp (hw.trans_eq Real.sqrt_one.symm)
      exact hball ▸ (NormedSpace.isVonNBounded_ball ℝ F 1).image e.symm.toContinuousLinearMap
    contMDiff x := by
      rw [contMDiffAt_section_iff]
      refine (contMDiffAt_const (I := (𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ)
        (I' := 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) (x := x) (c := b)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ?_)
      ext u v
      have hsymm :
          (trivializationAt F
            (TangentSpace ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ)) x).symmL ℝ y =
          ContinuousLinearMap.id ℝ F := by
        rw [TangentBundle.symmL_trivializationAt_eq_core
          (I := (𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) (b₀ := x) (b := y)
          (by simp)]
        exact tangentBundleCore_coordChange_model_space x y y
      simp [b, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hsymm]
      rfl }

@[simp]
theorem flatHermitianMetric_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : F) (u v : TangentSpace ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x) :
    (flatHermitianMetric F).inner x u v =
      RCLike.re (inner ℂ
        (tangentSpaceCastModel ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x u)
        (tangentSpaceCastModel ((𝓘(ℂ, F) : ModelWithCorners ℂ F F).restrictScalars ℝ) x v)) := by
  rfl

/-- The canonical flat Riemannian metric on a complex inner product space `F` is Hermitian. -/
theorem isHermitianMetric_flatHermitianMetric
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :
    IsHermitianMetric 𝓘(ℂ, F) (flatHermitianMetric F) := by
  intro x u v
  obtain ⟨u', rfl⟩ := (toRealTangentEquiv 𝓘(ℂ, F) x).surjective u
  obtain ⟨v', rfl⟩ := (toRealTangentEquiv 𝓘(ℂ, F) x).surjective v
  rw [complexTangentJ_toRealTangentEquiv, complexTangentJ_toRealTangentEquiv,
    flatHermitianMetric_inner, flatHermitianMetric_inner,
    tangentSpaceCastModel_toRealTangentEquiv, tangentSpaceCastModel_toRealTangentEquiv,
    tangentSpaceCastModel_toRealTangentEquiv, tangentSpaceCastModel_toRealTangentEquiv,
    map_smul, map_smul, inner_smul_left, inner_smul_right]
  simp

@[simp]
theorem hermitianNorm_flatHermitianMetric
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x : F) (v : TangentSpace 𝓘(ℂ, F) x) :
    hermitianNorm 𝓘(ℂ, F) (flatHermitianMetric F) x v =
      ‖tangentSpaceCastModel 𝓘(ℂ, F) x v‖ := by
  rw [hermitianNorm_def, flatHermitianMetric_inner, tangentSpaceCastModel_toRealTangentEquiv,
    ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- **Benchmark witness 1**: $\mathrm{id} : \mathbb{C} \to \mathbb{C}$ is an $E$-Brody curve on
$(\mathbb{C}, \mathrm{flat})$. -/
theorem isBrodyCurve_id : IsBrodyCurve 𝓘(ℂ) (flatHermitianMetric ℂ) id := by
  refine ⟨mdifferentiable_id, 1, zero_lt_one, fun z ↦ ?_⟩
  rw [hermitianNorm_flatHermitianMetric, tangentSpaceCastModel_curveDeriv_self id z,
    deriv_id, norm_one]

/-- **Benchmark witness 2**: $\exp : \mathbb{C} \to \mathbb{C}$ is not an $E$-Brody curve on
$(\mathbb{C}, \mathrm{flat})$. -/
theorem not_isBrodyCurve_exp : ¬ IsBrodyCurve 𝓘(ℂ) (flatHermitianMetric ℂ) Complex.exp := by
  rintro ⟨-, c, hc_pos, hc⟩
  have hpos : 0 < c + 1 := by linarith
  have hz := hc (Real.log (c + 1))
  rw [hermitianNorm_flatHermitianMetric, tangentSpaceCastModel_curveDeriv_self,
    Complex.deriv_exp, Complex.norm_exp, Complex.ofReal_re, Real.exp_log hpos] at hz
  linarith

/-- The benchmark dilation family $\mathcal{F} = \{z \mapsto (n + 1) z \mid n \in \mathbb{N}\}$. -/
def dilationFamily : Set (ℂ → ℂ) := {f | ∃ n : ℕ, f = fun z : ℂ ↦ (n + 1 : ℂ) * z}

/-- **Benchmark witness 3a**: $\{z \mapsto (n + 1) z \mid n \in \mathbb{N}\}$ on $B(0, 1) \subseteq
\mathbb{C}$ is a non-normal family of holomorphic mappings. -/
theorem isNonNormalFamily_dilationFamily_unitBall :
    IsNonNormalFamily 𝓘(ℂ) (Metric.ball (0 : ℂ) 1) dilationFamily := by
  refine ⟨by rintro f ⟨n, rfl⟩; exact (((differentiable_const ((n : ℂ) + 1)).mul
    differentiable_id).mdifferentiable).mdifferentiableOn, fun hNorm ↦ ?_⟩
  let seq : ℕ → ℂ → ℂ := fun n z ↦ (n + 1 : ℂ) * z
  obtain ⟨φ, g, hφ, hConv⟩ := hNorm seq (fun n ↦ ⟨n, rfl⟩)
  have hz₀ : (2⁻¹ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_ofNat]; norm_num
  have hPt : Tendsto (fun k ↦ ‖seq (φ k) (2⁻¹ : ℂ)‖) atTop (𝓝 ‖g (2⁻¹ : ℂ)‖) :=
    (hConv.tendsto_at hz₀).norm
  have hNormEq : (fun k ↦ ‖seq (φ k) (2⁻¹ : ℂ)‖) = fun k : ℕ ↦ ((φ k : ℝ) + 1) / 2 := by
    ext k
    have hcast : (((φ k : ℕ) : ℂ) + 1) = (((φ k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [seq, norm_mul, norm_inv, Complex.norm_ofNat, hcast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (φ k : ℝ) + 1), div_eq_mul_inv]
  rw [hNormEq] at hPt
  have hTop : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1) / 2) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * B)
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hk' : (N : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hk.trans (hφ.id_le k))
      linarith
  exact not_tendsto_nhds_of_tendsto_atTop hTop _ hPt

/-- **Benchmark witness 3b**: $\{z \mapsto (n + 1) z \mid n \in \mathbb{N}\}$ contains no compactly
divergent sequence on $B(0, 1) \subseteq \mathbb{C}$. -/
theorem not_exists_isCompactlyDivergent_dilationFamily_unitBall :
    ¬ ∃ f : ℕ → ℂ → ℂ,
      (∀ j, f j ∈ dilationFamily) ∧ IsCompactlyDivergent (Metric.ball (0 : ℂ) 1) f :=
  not_exists_isCompactlyDivergent_of_fixed_point
    (z₀ := (0 : ℂ)) (y₀ := (0 : ℂ)) (Metric.mem_ball_self zero_lt_one)
    (by rintro _ ⟨_, rfl⟩; simp)

end FlatBenchmarks

end Papers.arxiv_1507_02430

end
