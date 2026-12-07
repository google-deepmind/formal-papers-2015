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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.WarpedProd.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Geometry, Thin-Layer Operators, and Separation on the Cone (Sections 2–3)

This module formalizes Sections 2 and 3 of Silva, Ulhoa, Andrade, Filgueiras, and Amorin
(arXiv:1502.07151v2), covering:

1. **Thin-layer quantization operators (Section 2)**: coordinate partial derivatives on
   `Fin 2 → ℝ` and `Fin 3 → ℝ`, the block-diagonal thin-layer metric, minimal-coupled
   momentum and velocity operators, Coulomb gauge decoupling for `A³ = 0`, product
   decoupling of the 3D Schrödinger operator into surface and normal Hamiltonians, and
   explicit proofs + repairs for **Erratum 2a** (extra `(2M)⁻¹` factor on `V_s + Q V`) and
   **Erratum 2b** (missing `[p̂^i, p̂^j] / M²` term and spurious Christoffel signs in the
   velocity commutator).
2. **Warped-product cone geometry**: the cone `(0, ∞) ×_{α r} S¹` constructed via
   `Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace` and `TauCeti.sphereRoundMetric`,
   its inner product `ds² = dr² + α² r² dθ²`, vanishing scalar curvature outside the apex via
   `Bundle.ContMDiffRiemannianMetric.scalarCurvature_warpedProdTangentSpace`, and its
   `TauCeti.Manifold.christoffelSecondKind` symbols.
3. **Curvature deficit, AB potential, separation, and Tables 1–2**: deficit coefficient,
   mean curvatures and **Erratum 3a** (anti-cone geometric potential sign discrepancy),
   Aharonov–Bohm potential (`curl = 0`, `div = 0`, loop circulation), radial separation of the
   stationary Schrödinger equation into `radialBesselDiffOp`, full classification of Tables 1
   and 2, and **Erratum 3b** (`(1 - α)/α > 0` typo for `α > 1` and missing `/ 4` bound).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold InnerProductSpace

namespace Papers.arxiv_1502_07151

/-! ## Section 1: Coordinate Calculus, Christoffel Symbols & Thin-Layer Operators -/

/-- Coordinate partial derivative of a complex-valued function on `Fin 2 → ℝ`. -/
def partialDeriv2D (i : Fin 2) (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv2D_def :
    partialDeriv2D = fun i f x ↦ fderiv ℝ f x (Pi.single i 1) := by
  funext i f x; rw [partialDeriv2D]

@[simp] theorem partialDeriv2D_apply (i : Fin 2) (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    partialDeriv2D i f x = fderiv ℝ f x (Pi.single i 1) := by rw [partialDeriv2D]

/-- Coordinate partial derivative of a real-valued function on `Fin 2 → ℝ`. -/
def partialDeriv2DR (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv2DR_def :
    partialDeriv2DR = fun i f x ↦ fderiv ℝ f x (Pi.single i 1) := by
  funext i f x; rw [partialDeriv2DR]

@[simp] theorem partialDeriv2DR_apply (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    partialDeriv2DR i f x = fderiv ℝ f x (Pi.single i 1) := by rw [partialDeriv2DR]

/-- Coordinate partial derivative of a complex-valued function on `Fin 3 → ℝ`. -/
def partialDeriv3D (i : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv3D_def :
    partialDeriv3D = fun i f x ↦ fderiv ℝ f x (Pi.single i 1) := by
  funext i f x; rw [partialDeriv3D]

@[simp] theorem partialDeriv3D_apply (i : Fin 3) (f : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    partialDeriv3D i f x = fderiv ℝ f x (Pi.single i 1) := by rw [partialDeriv3D]

/-- Coordinate partial derivative of a real-valued function on `Fin 3 → ℝ`. -/
def partialDeriv3DR (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialDeriv3DR_def :
    partialDeriv3DR = fun i f x ↦ fderiv ℝ f x (Pi.single i 1) := by
  funext i f x; rw [partialDeriv3DR]

@[simp] theorem partialDeriv3DR_apply (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    partialDeriv3DR i f x = fderiv ℝ f x (Pi.single i 1) := by rw [partialDeriv3DR]

private theorem partialDeriv2D_congr_nhds {i : Fin 2} {f g : (Fin 2 → ℝ) → ℂ}
    {x : Fin 2 → ℝ} (h : f =ᶠ[nhds x] g) :
    partialDeriv2D i f x = partialDeriv2D i g x := by
  simp only [partialDeriv2D_apply, h.fderiv_eq]

private theorem partialDeriv3D_congr_nhds {i : Fin 3} {f g : (Fin 3 → ℝ) → ℂ}
    {x : Fin 3 → ℝ} (h : f =ᶠ[nhds x] g) :
    partialDeriv3D i f x = partialDeriv3D i g x := by
  simp only [partialDeriv3D_apply, h.fderiv_eq]

private theorem partialDeriv2D_mul_const {i : Fin 2} {f : (Fin 2 → ℝ) → ℂ} {c : ℂ}
    {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f x) :
    partialDeriv2D i (fun y ↦ f y * c) x = partialDeriv2D i f x * c := by
  have hd : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  have heq : (fun y ↦ f y * c) = fun y ↦ c * f y := by ext y; exact mul_comm _ _
  rw [partialDeriv2D_apply, partialDeriv2D_apply, heq, hd.fderiv]; simp [mul_comm]

private theorem contDiffAt_two_eventually_diff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
  obtain ⟨u, hu, h'u⟩ : ∃ u ∈ nhds x, ContDiffOn ℝ 2 f u :=
    hf.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.mp hu with ⟨v, hvu, hv_open, hxv⟩
  filter_upwards [hv_open.mem_nhds hxv] with y hy
  exact ((h'u.mono hvu y hy).contDiffAt (hv_open.mem_nhds hy)).differentiableAt (by simp)

private theorem partialDeriv2D_comm {f : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}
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

/-- Block-diagonal 3D thin-layer metric `\tilde{g}_{μν} = diag(g_{ij}, 1)`. -/
def thinLayerMetric (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν : Fin 3 ↦
    if hμ : μ = 2 then (if ν = 2 then 1 else 0)
    else if hν : ν = 2 then 0
    else g (fun k : Fin 2 ↦ q k.castSucc) (μ.castPred hμ) (ν.castPred hν)

theorem thinLayerMetric_def : thinLayerMetric = fun g q ↦
    Matrix.of fun μ ν : Fin 3 ↦
      if hμ : μ = 2 then (if ν = 2 then 1 else 0)
      else if hν : ν = 2 then 0
      else g (fun k : Fin 2 ↦ q k.castSucc) (μ.castPred hμ) (ν.castPred hν) := by
  funext g q; rw [thinLayerMetric]

@[simp] theorem thinLayerMetric_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin 3 → ℝ) (μ ν : Fin 3) : thinLayerMetric g q μ ν =
      if hμ : μ = 2 then (if ν = 2 then 1 else 0)
      else if hν : ν = 2 then 0
      else g (fun k : Fin 2 ↦ q k.castSucc) (μ.castPred hμ) (ν.castPred hν) := by
  rw [thinLayerMetric]; rfl

/-- Determinant of the 3D thin-layer metric equals the determinant of the 2D surface metric. -/
theorem thinLayerMetric_det (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (q : Fin 3 → ℝ) :
    (thinLayerMetric g q).det = (g (fun k : Fin 2 ↦ q k.castSucc)).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [thinLayerMetric_apply, Fin.reduceEq, ↓reduceDIte, ↓reduceIte]
  have h0 : (Fin.castPred 0 (by decide) : Fin 2) = 0 := rfl
  have h1 : (Fin.castPred 1 (by decide) : Fin 2) = 1 := rfl
  rw [h0, h1]; ring

/-- Continuous bilinear form on `Fin 2 → ℝ` induced by a `2 × 2` metric matrix field. -/
def coordMetricBilin (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    g x i j • (ContinuousLinearMap.proj (R := ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) j)

theorem coordMetricBilin_def : coordMetricBilin = fun g x ↦
    ∑ i : Fin 2, ∑ j : Fin 2,
      g x i j • (ContinuousLinearMap.proj (R := ℝ) i).smulRight
        (ContinuousLinearMap.proj (R := ℝ) j) := by
  funext g x; rw [coordMetricBilin]

@[simp] theorem coordMetricBilin_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x u v : Fin 2 → ℝ) :
    coordMetricBilin g x u v = ∑ i : Fin 2, ∑ j : Fin 2, g x i j * (u i * v j) := by
  rw [coordMetricBilin_def]; simp [smul_eq_mul]

/-- Christoffel symbols of the first kind in `Fin 2 → ℝ` coordinates via `TauCeti`. -/
def coordChristoffelFirst (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  TauCeti.Manifold.christoffelFirstKind (coordMetricBilin g) x
    (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)

theorem coordChristoffelFirst_def : coordChristoffelFirst = fun g x k i j ↦
    TauCeti.Manifold.christoffelFirstKind (coordMetricBilin g) x
      (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) := by
  funext g x k i j; rw [coordChristoffelFirst]

/-- Christoffel symbols of the second kind `Γ^k_{ij}` in `Fin 2 → ℝ` coordinates via `TauCeti`. -/
def coordChristoffelSecond (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  (TauCeti.Manifold.christoffelSecondKind (coordMetricBilin g) x
    (Pi.single i 1) (Pi.single j 1)) k

theorem coordChristoffelSecond_def : coordChristoffelSecond = fun g x k i j ↦
    (TauCeti.Manifold.christoffelSecondKind (coordMetricBilin g) x
      (Pi.single i 1) (Pi.single j 1)) k := by
  funext g x k i j; rw [coordChristoffelSecond]

@[simp] theorem coordChristoffelSecond_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) (k i j : Fin 2) : coordChristoffelSecond g x k i j =
      (TauCeti.Manifold.christoffelSecondKind (coordMetricBilin g) x
        (Pi.single i 1) (Pi.single j 1)) k := by rw [coordChristoffelSecond]

private theorem coordMetricBilin_isSymm {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hs : (g x).IsSymm) :
    (coordMetricBilin g x).toBilinForm.IsSymm := by
  rw [ContinuousLinearMap.isSymm_toBilinForm_iff]
  intro u v
  simp only [coordMetricBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : g x j i = g x i j := congrFun (congrFun hs i) j
  rw [hij]
  ring

private theorem coordMetricBilin_toMatrix₂ (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) :
    LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (coordMetricBilin g x).toBilinForm = g x := by
  ext i j
  simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    Pi.basisFun_apply, coordMetricBilin_apply]
  simp [Pi.single_apply, Finset.mem_univ]

private theorem coordMetricBilin_nondegenerate {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hdet : (g x).det ≠ 0) :
    (coordMetricBilin g x).toBilinForm.Nondegenerate := by
  exact (LinearMap.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ (Fin 2))).mpr
    (by rw [coordMetricBilin_toMatrix₂]; exact hdet)

private theorem fderiv_coordMetricBilin_apply
    {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 2 → ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x) (w u v : Fin 2 → ℝ) :
    fderiv ℝ (coordMetricBilin g) x w u v =
      ∑ i : Fin 2, ∑ j : Fin 2,
        fderiv ℝ (fun y ↦ g y i j) x w * (u i * v j) := by
  let term (i j : Fin 2) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).smulRight (ContinuousLinearMap.proj (R := ℝ) j)
  have hf : ∀ i j, HasFDerivAt (fun y ↦ g y i j • term i j)
      ((fderiv ℝ (fun y ↦ g y i j) x).smulRight (term i j)) x := fun i j ↦
    (ContinuousLinearMap.toSpanSingleton ℝ (term i j)).hasFDerivAt.comp x (hg i j).hasFDerivAt
  have hsum : HasFDerivAt (coordMetricBilin g)
      (((fderiv ℝ (fun y ↦ g y 0 0) x).smulRight (term 0 0) +
          (fderiv ℝ (fun y ↦ g y 0 1) x).smulRight (term 0 1)) +
        ((fderiv ℝ (fun y ↦ g y 1 0) x).smulRight (term 1 0) +
          (fderiv ℝ (fun y ↦ g y 1 1) x).smulRight (term 1 1))) x := by
    have heq : coordMetricBilin g = fun y ↦
        ((g y 0 0 • term 0 0 + g y 0 1 • term 0 1) +
          (g y 1 0 • term 1 0 + g y 1 1 • term 1 1)) := by
      ext y a b
      simp [coordMetricBilin_def, term, Fin.sum_univ_two]
    rw [heq]
    exact ((hf 0 0).add (hf 0 1)).add ((hf 1 0).add (hf 1 1))
  rw [hsum.fderiv]
  simp [term, Fin.sum_univ_two]

/-- Symmetry of the coordinate Christoffel symbols `Γ^k_{ij} = Γ^k_{ji}`. -/
theorem coordChristoffelSecond_comm {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hs : ∀ᶠ y in nhds x, (g y).IsSymm) (k i j : Fin 2) :
    coordChristoffelSecond g x k i j = coordChristoffelSecond g x k j i := by
  simp only [coordChristoffelSecond_apply]
  rw [TauCeti.Manifold.christoffelSecondKind_comm (hs.mono fun _ hy ↦ coordMetricBilin_isSymm hy)]

/-- Classical index formula for `coordChristoffelSecond` via `repr_christoffelSecondKind`. -/
theorem coordChristoffelSecond_formula {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hs : (g x).IsSymm) (hdet : (g x).det ≠ 0)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x) (k i j : Fin 2) :
    coordChristoffelSecond g x k i j =
      2⁻¹ * ∑ l : Fin 2, (g x)⁻¹ k l *
        (partialDeriv2DR i (fun y ↦ g y j l) x +
          partialDeriv2DR j (fun y ↦ g y i l) x -
          partialDeriv2DR l (fun y ↦ g y i j) x) := by
  have hsymm := coordMetricBilin_isSymm hs
  have hnd := coordMetricBilin_nondegenerate hdet
  have hrepr := TauCeti.Manifold.repr_christoffelSecondKind
    (g := coordMetricBilin g) (x := x) hsymm hnd (Pi.basisFun ℝ (Fin 2)) i j k
  simp only [Pi.basisFun_repr, Pi.basisFun_apply, coordMetricBilin_toMatrix₂] at hrepr
  rw [coordChristoffelSecond_apply, hrepr]
  refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  refine congrArg ((g x)⁻¹ k l * ·) ?_
  simp only [fderiv_coordMetricBilin_apply hg, partialDeriv2DR_apply]
  have heval : ∀ (a b c : Fin 2),
      (∑ p : Fin 2, ∑ q : Fin 2, fderiv ℝ (fun y ↦ g y p q) x (Pi.single a 1) *
        ((Pi.single b (1 : ℝ) : Fin 2 → ℝ) p * (Pi.single c (1 : ℝ) : Fin 2 → ℝ) q)) =
        fderiv ℝ (fun y ↦ g y b c) x (Pi.single a 1) := by
    intro a b c
    simp [Pi.single_apply, Finset.mem_univ]
  rw [heval i j l, heval j i l, heval l i j]

/-- Square root of the metric determinant `√det g`. -/
def surfaceSqrtDet (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (g x).det

theorem surfaceSqrtDet_def : surfaceSqrtDet = fun g x ↦ Real.sqrt (g x).det := by
  funext g x; rw [surfaceSqrtDet]

@[simp] theorem surfaceSqrtDet_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) : surfaceSqrtDet g x = Real.sqrt (g x).det := by rw [surfaceSqrtDet]

/-- Contravariant components `A^i = g^{im} A_m`. -/
def contravariantVec (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ m : Fin 2, (g x)⁻¹ i m * A x m

theorem contravariantVec_def :
    contravariantVec = fun g A x i ↦ ∑ m : Fin 2, (g x)⁻¹ i m * A x m := by
  funext g A x i; rw [contravariantVec]

@[simp] theorem contravariantVec_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    contravariantVec g A x i = ∑ m : Fin 2, (g x)⁻¹ i m * A x m := by rw [contravariantVec]

/-- Coordinate momentum operator `\hat{p}^i ψ = -i g^{il} ∂_l ψ`. -/
def momOp (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  -Complex.I * ∑ l : Fin 2, (((g x)⁻¹ i l : ℝ) : ℂ) * partialDeriv2D l ψ x

theorem momOp_def : momOp = fun g i ψ x ↦
    -Complex.I * ∑ l : Fin 2, (((g x)⁻¹ i l : ℝ) : ℂ) * partialDeriv2D l ψ x := by
  funext g i ψ x; rw [momOp]

@[simp] theorem momOp_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : momOp g i ψ x =
      -Complex.I * ∑ l : Fin 2, (((g x)⁻¹ i l : ℝ) : ℂ) * partialDeriv2D l ψ x := by rw [momOp]

/-- Minimal-coupled velocity operator `\hat{v}^i ψ = M⁻¹ (\hat{p}^i - Q A^i) ψ`. -/
def velOp (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (i : Fin 2)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (M : ℂ)⁻¹ * (momOp g i ψ x - (Q : ℂ) * (contravariantVec g A x i : ℂ) * ψ x)

theorem velOp_def : velOp = fun (M Q : ℝ) g A i ψ x ↦
    (M : ℂ)⁻¹ * (momOp g i ψ x - (Q : ℂ) * (contravariantVec g A x i : ℂ) * ψ x) := by
  funext M Q g A i ψ x; rw [velOp]

@[simp] theorem velOp_apply (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (i : Fin 2) (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    velOp M Q g A i ψ x =
      (M : ℂ)⁻¹ * (momOp g i ψ x - (Q : ℂ) * (contravariantVec g A x i : ℂ) * ψ x) := by rw [velOp]

/-- Thin-layer Coulomb gauge expression `∇·A`. -/
def coulombGaugeOp (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (A3 : (Fin 3 → ℝ) → ℝ)
    (H : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : ℝ :=
  let x : Fin 2 → ℝ := fun k ↦ q k.castSucc;
  -(surfaceSqrtDet g x)⁻¹ *
      (∑ i : Fin 2, partialDeriv2DR i (fun y ↦ surfaceSqrtDet g y * contravariantVec g A2 y i) x) +
    partialDeriv3DR 2 A3 q + 2 * H x * A3 q

theorem coulombGaugeOp_def : coulombGaugeOp = fun g A2 A3 H q ↦
    let x : Fin 2 → ℝ := fun k ↦ q k.castSucc;
    -(surfaceSqrtDet g x)⁻¹ *
        (∑ i : Fin 2,
          partialDeriv2DR i (fun y ↦ surfaceSqrtDet g y * contravariantVec g A2 y i) x) +
      partialDeriv3DR 2 A3 q + 2 * H x * A3 q := by
  funext g A2 A3 H q; rw [coulombGaugeOp]

@[simp] theorem coulombGaugeOp_apply (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (A3 : (Fin 3 → ℝ) → ℝ)
    (H : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) : coulombGaugeOp g A2 A3 H q =
      let x : Fin 2 → ℝ := fun k ↦ q k.castSucc;
      -(surfaceSqrtDet g x)⁻¹ *
          (∑ i : Fin 2,
            partialDeriv2DR i (fun y ↦ surfaceSqrtDet g y * contravariantVec g A2 y i) x) +
        partialDeriv3DR 2 A3 q + 2 * H x * A3 q := by rw [coulombGaugeOp]

/-- When `A³ = 0`, the Coulomb gauge decouples from the mean curvature `H`. -/
theorem coulombGaugeOp_eq_surface_of_A3_eq_zero
    (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (H : (Fin 2 → ℝ) → ℝ) (q : Fin 3 → ℝ) :
    coulombGaugeOp g A2 (fun _ ↦ 0) H q =
      -(surfaceSqrtDet g (fun k ↦ q k.castSucc))⁻¹ *
        ∑ i : Fin 2,
          partialDeriv2DR i (fun y ↦ surfaceSqrtDet g y * contravariantVec g A2 y i)
            (fun k ↦ q k.castSucc) := by
  simp [coulombGaugeOp_apply]

/-- Normal thin-layer confining Hamiltonian `-(2M)⁻¹ ∂_3² + V_λ(q³)`. -/
def normalHamOp (M : ℝ) (Vlam : ℝ → ℝ) (ψN : ℝ → ℂ) (q3 : ℝ) : ℂ :=
  -(2 * M : ℂ)⁻¹ * deriv (deriv ψN) q3 + (Vlam q3 : ℂ) * ψN q3

theorem normalHamOp_def : normalHamOp = fun (M : ℝ) (Vlam : ℝ → ℝ) (ψN : ℝ → ℂ) (q3 : ℝ) ↦
    -(2 * M : ℂ)⁻¹ * deriv (deriv ψN) q3 + (Vlam q3 : ℂ) * ψN q3 := by
  funext M Vlam ψN q3; rw [normalHamOp]

@[simp] theorem normalHamOp_apply (M : ℝ) (Vlam : ℝ → ℝ) (ψN : ℝ → ℂ) (q3 : ℝ) :
    normalHamOp M Vlam ψN q3 =
      -(2 * M : ℂ)⁻¹ * deriv (deriv ψN) q3 + (Vlam q3 : ℂ) * ψN q3 := by rw [normalHamOp]

/-- Kinetic and magnetic bracket inside the surface Hamiltonian before multiplying by `(2M)⁻¹`. -/
def surfaceKinMagBracket (Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  -(surfaceSqrtDet g x : ℂ)⁻¹ *
      (∑ i : Fin 2, partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
        ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * partialDeriv2D j ψ y) x) +
    Complex.I * (Q : ℂ) * (surfaceSqrtDet g x : ℂ)⁻¹ *
      (∑ i : Fin 2, partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
        ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * (A y j : ℂ)) x) * ψ x +
    2 * Complex.I * (Q : ℂ) *
      (∑ i : Fin 2, ∑ j : Fin 2, (((g x)⁻¹ i j : ℝ) : ℂ) * (A x i : ℂ) *
        partialDeriv2D j ψ x) +
    (Q : ℂ) ^ 2 *
      (∑ i : Fin 2, ∑ j : Fin 2, (((g x)⁻¹ i j : ℝ) : ℂ) * (A x i : ℂ) * (A x j : ℂ)) *
        ψ x

theorem surfaceKinMagBracket_def :
    surfaceKinMagBracket = fun (Q : ℝ) g (A : (Fin 2 → ℝ) → Fin 2 → ℝ) ψ x ↦
      -(surfaceSqrtDet g x : ℂ)⁻¹ *
          (∑ i : Fin 2, partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
            ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * partialDeriv2D j ψ y) x) +
        Complex.I * (Q : ℂ) * (surfaceSqrtDet g x : ℂ)⁻¹ *
          (∑ i : Fin 2, partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
            ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * (A y j : ℂ)) x) * ψ x +
        2 * Complex.I * (Q : ℂ) *
          (∑ i : Fin 2, ∑ j : Fin 2, (((g x)⁻¹ i j : ℝ) : ℂ) * (A x i : ℂ) *
            partialDeriv2D j ψ x) +
        (Q : ℂ) ^ 2 *
          (∑ i : Fin 2, ∑ j : Fin 2, (((g x)⁻¹ i j : ℝ) : ℂ) * (A x i : ℂ) * (A x j : ℂ)) *
            ψ x := by
  funext Q g A ψ x; rw [surfaceKinMagBracket]

@[simp] theorem surfaceKinMagBracket_apply (Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    surfaceKinMagBracket Q g A ψ x =
      -(surfaceSqrtDet g x : ℂ)⁻¹ *
          (∑ i : Fin 2, partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
            ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * partialDeriv2D j ψ y) x) +
        Complex.I * (Q : ℂ) * (surfaceSqrtDet g x : ℂ)⁻¹ *
          (∑ i : Fin 2, partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
            ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * (A y j : ℂ)) x) * ψ x +
        2 * Complex.I * (Q : ℂ) *
          (∑ i : Fin 2, ∑ j : Fin 2, (((g x)⁻¹ i j : ℝ) : ℂ) * (A x i : ℂ) *
            partialDeriv2D j ψ x) +
        (Q : ℂ) ^ 2 *
          (∑ i : Fin 2, ∑ j : Fin 2, (((g x)⁻¹ i j : ℝ) : ℂ) * (A x i : ℂ) * (A x j : ℂ)) *
            ψ x := by rw [surfaceKinMagBracket]

/-- Repaired 2D surface Hamiltonian with physical potential normalization `(V_s + Q V)`. -/
def surfaceHamOp (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (2 * M : ℂ)⁻¹ * surfaceKinMagBracket Q g A ψ x + ((Vs x + Q * V x : ℝ) : ℂ) * ψ x

theorem surfaceHamOp_def :
    surfaceHamOp = fun (M Q : ℝ) g A (Vs V : (Fin 2 → ℝ) → ℝ) ψ x ↦
      (2 * M : ℂ)⁻¹ * surfaceKinMagBracket Q g A ψ x + ((Vs x + Q * V x : ℝ) : ℂ) * ψ x := by
  funext M Q g A Vs V ψ x; rw [surfaceHamOp]

@[simp] theorem surfaceHamOp_apply (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : surfaceHamOp M Q g A Vs V ψ x =
      (2 * M : ℂ)⁻¹ * surfaceKinMagBracket Q g A ψ x +
        ((Vs x + Q * V x : ℝ) : ℂ) * ψ x := by rw [surfaceHamOp]

/-- Literal printed surface Hamiltonian where `V_s + Q V` sits inside `(2M)⁻¹[...]`. -/
def surfaceHamOpPrinted (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  (2 * M : ℂ)⁻¹ * (surfaceKinMagBracket Q g A ψ x + ((Vs x + Q * V x : ℝ) : ℂ) * ψ x)

theorem surfaceHamOpPrinted_def :
    surfaceHamOpPrinted = fun (M Q : ℝ) g A (Vs V : (Fin 2 → ℝ) → ℝ) ψ x ↦
      (2 * M : ℂ)⁻¹ * (surfaceKinMagBracket Q g A ψ x + ((Vs x + Q * V x : ℝ) : ℂ) * ψ x) := by
  funext M Q g A Vs V ψ x; rw [surfaceHamOpPrinted]

@[simp] theorem surfaceHamOpPrinted_apply (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ)
    (ψ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : surfaceHamOpPrinted M Q g A Vs V ψ x =
      (2 * M : ℂ)⁻¹ * (surfaceKinMagBracket Q g A ψ x +
        ((Vs x + Q * V x : ℝ) : ℂ) * ψ x) := by rw [surfaceHamOpPrinted]

/-- Full 3D thin-layer Hamiltonian (repaired normalization on `V_s + Q V`). -/
def thinLayerHamOp (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (A3 : (Fin 3 → ℝ) → ℝ)
    (Vs V : (Fin 2 → ℝ) → ℝ) (Vlam : ℝ → ℝ)
    (ψ : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : ℂ :=
  let x : Fin 2 → ℝ := fun k ↦ q k.castSucc
  let ψslice : (Fin 2 → ℝ) → ℂ := fun y ↦ ψ (Fin.snoc y (q 2))
  surfaceHamOp M Q g A2 Vs V ψslice x -
    (2 * M : ℂ)⁻¹ *
      (Complex.I * (Q : ℂ) * (partialDeriv3D 2 (fun p ↦ (A3 p : ℂ)) q) * ψ q +
        2 * Complex.I * (Q : ℂ) * (A3 q : ℂ) * partialDeriv3D 2 ψ q -
        (Q : ℂ) ^ 2 * (A3 q : ℂ) ^ 2 * ψ q) -
    (2 * M : ℂ)⁻¹ * partialDeriv3D 2 (fun p ↦ partialDeriv3D 2 ψ p) q +
    (Vlam (q 2) : ℂ) * ψ q

theorem thinLayerHamOp_def : thinLayerHamOp = fun (M Q : ℝ) g A2 A3 Vs V Vlam ψ q ↦
    let x : Fin 2 → ℝ := fun k ↦ q k.castSucc
    let ψslice : (Fin 2 → ℝ) → ℂ := fun y ↦ ψ (Fin.snoc y (q 2))
    surfaceHamOp M Q g A2 Vs V ψslice x -
      (2 * M : ℂ)⁻¹ *
        (Complex.I * (Q : ℂ) * (partialDeriv3D 2 (fun p ↦ (A3 p : ℂ)) q) * ψ q +
          2 * Complex.I * (Q : ℂ) * (A3 q : ℂ) * partialDeriv3D 2 ψ q -
          (Q : ℂ) ^ 2 * (A3 q : ℂ) ^ 2 * ψ q) -
      (2 * M : ℂ)⁻¹ * partialDeriv3D 2 (fun p ↦ partialDeriv3D 2 ψ p) q +
      (Vlam (q 2) : ℂ) * ψ q := by
  funext M Q g A2 A3 Vs V Vlam ψ q; rw [thinLayerHamOp]

@[simp] theorem thinLayerHamOp_apply (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (A3 : (Fin 3 → ℝ) → ℝ)
    (Vs V : (Fin 2 → ℝ) → ℝ) (Vlam : ℝ → ℝ)
    (ψ : (Fin 3 → ℝ) → ℂ) (q : Fin 3 → ℝ) : thinLayerHamOp M Q g A2 A3 Vs V Vlam ψ q =
      let x : Fin 2 → ℝ := fun k ↦ q k.castSucc
      let ψslice : (Fin 2 → ℝ) → ℂ := fun y ↦ ψ (Fin.snoc y (q 2))
      surfaceHamOp M Q g A2 Vs V ψslice x -
        (2 * M : ℂ)⁻¹ *
          (Complex.I * (Q : ℂ) * (partialDeriv3D 2 (fun p ↦ (A3 p : ℂ)) q) * ψ q +
            2 * Complex.I * (Q : ℂ) * (A3 q : ℂ) * partialDeriv3D 2 ψ q -
            (Q : ℂ) ^ 2 * (A3 q : ℂ) ^ 2 * ψ q) -
        (2 * M : ℂ)⁻¹ * partialDeriv3D 2 (fun p ↦ partialDeriv3D 2 ψ p) q +
        (Vlam (q 2) : ℂ) * ψ q := by rw [thinLayerHamOp]

private theorem partialDeriv3D_two_prod {ψs : (Fin 2 → ℝ) → ℂ} {ψN : ℝ → ℂ}
    {q : Fin 3 → ℝ} (hs : DifferentiableAt ℝ ψs (fun k : Fin 2 ↦ q k.castSucc))
    (hN : DifferentiableAt ℝ ψN (q 2)) :
    partialDeriv3D 2 (fun p : Fin 3 → ℝ ↦ ψs (fun k : Fin 2 ↦ p k.castSucc) * ψN (p 2)) q =
      ψs (fun k : Fin 2 ↦ q k.castSucc) * deriv ψN (q 2) := by
  let proj2 : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ) k.castSucc
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 2
  have hproj0 : proj2 (Pi.single 2 1) = 0 := by
    ext k
    fin_cases k <;> simp [proj2]
  have hp2 : p2 (Pi.single 2 1) = 1 := by
    simp [p2]
  have hd : HasFDerivAt (fun p : Fin 3 → ℝ ↦ ψs (proj2 p) * ψN (p2 p))
      (ψs (proj2 q) • (fderiv ℝ ψN (p2 q)).comp p2 +
        ψN (p2 q) • (fderiv ℝ ψs (proj2 q)).comp proj2) q :=
    (hs.hasFDerivAt.comp q proj2.hasFDerivAt).mul (hN.hasFDerivAt.comp q p2.hasFDerivAt)
  change (fderiv ℝ (fun p : Fin 3 → ℝ ↦ ψs (proj2 p) * ψN (p2 p)) q) (Pi.single 2 1) = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hproj0, hp2, map_zero,
    smul_eq_mul, mul_zero, add_zero]
  rw [fderiv_eq_smul_deriv, one_smul]
  simp [proj2, p2]

private theorem differentiableAt_matInv_entry {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hdet : (g x).det ≠ 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ i j) x := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (g y).det) x := by
    simp_rw [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hadj : ∀ y, (g y)⁻¹ i j = (g y).det⁻¹ * (g y).adjugate i j := by
    intro y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hadj]
  refine (hdet_diff.inv hdet).mul ?_
  fin_cases i <;> fin_cases j
  · simpa [Matrix.adjugate_fin_two] using hg 1 1
  · simpa [Matrix.adjugate_fin_two] using (hg 0 1).neg
  · simpa [Matrix.adjugate_fin_two] using (hg 1 0).neg
  · simpa [Matrix.adjugate_fin_two] using hg 0 0

private theorem differentiableAt_surfaceSqrtDet {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hg : ∀ a b, DifferentiableAt ℝ (fun y ↦ g y a b) x)
    (hdet : 0 < (g x).det) :
    DifferentiableAt ℝ (surfaceSqrtDet g) x := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (g y).det) x := by
    simp_rw [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  simpa only [surfaceSqrtDet_def] using hdet_diff.sqrt hdet.ne'

/-- Product decoupling: when `A³ = 0` and `ψ = ψ_s(q¹, q²) ψ_N(q³)` is `C²`, `thinLayerHamOp`
splits into `surfaceHamOp` on `ψ_s` and `normalHamOp` on `ψ_N`. -/
theorem thinLayerHamOp_separable_of_A3_eq_zero
    (M Q : ℝ) (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (A2 : (Fin 2 → ℝ) → Fin 2 → ℝ) (Vs V : (Fin 2 → ℝ) → ℝ) (Vlam : ℝ → ℝ)
    {ψs : (Fin 2 → ℝ) → ℂ} {ψN : ℝ → ℂ} {q : Fin 3 → ℝ}
    (hs : ContDiffAt ℝ 2 ψs (fun k : Fin 2 ↦ q k.castSucc))
    (hg : ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) (fun k : Fin 2 ↦ q k.castSucc))
    (hdet : 0 < (g (fun k : Fin 2 ↦ q k.castSucc)).det)
    (hN : ContDiffAt ℝ 2 ψN (q 2)) :
    thinLayerHamOp M Q g A2 (fun _ ↦ 0) Vs V Vlam
        (fun p ↦ ψs (fun k ↦ p k.castSucc) * ψN (p 2)) q =
      surfaceHamOp M Q g A2 Vs V ψs (fun k ↦ q k.castSucc) * ψN (q 2) +
        ψs (fun k ↦ q k.castSucc) * normalHamOp M Vlam ψN (q 2) := by
  set x : Fin 2 → ℝ := fun k ↦ q k.castSucc
  have hsd_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ ψs y :=
    contDiffAt_two_eventually_diff hs
  have hsnoc : (fun y : Fin 2 → ℝ ↦
      ψs (fun k : Fin 2 ↦ (Fin.snoc y (q 2) : Fin 3 → ℝ) k.castSucc) *
        ψN ((Fin.snoc y (q 2) : Fin 3 → ℝ) 2)) = fun y ↦ ψs y * ψN (q 2) := by
    ext y
    congr 1
    congr 1
    ext k
    simp [Fin.snoc_castSucc]
  have hpd_nhds : ∀ j : Fin 2, (fun y ↦ partialDeriv2D j (fun z ↦ ψs z * ψN (q 2)) y) =ᶠ[nhds x]
      fun y ↦ partialDeriv2D j ψs y * ψN (q 2) := by
    intro j
    filter_upwards [hsd_nhds] with y hy
    exact partialDeriv2D_mul_const hy
  have hsqd : DifferentiableAt ℝ (fun y ↦ (surfaceSqrtDet g y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_surfaceSqrtDet hg hdet)
  have hginvd : ∀ i j, DifferentiableAt ℝ (fun y ↦ (((g y)⁻¹ i j : ℝ) : ℂ)) x := fun i j ↦
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_matInv_entry hg hdet.ne' i j)
  have hfsd : DifferentiableAt ℝ (fderiv ℝ ψs) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpdd : ∀ j : Fin 2, DifferentiableAt ℝ (partialDeriv2D j ψs) x := by
    intro j
    have hfn : partialDeriv2D j ψs = fun y ↦ fderiv ℝ ψs y (Pi.single j 1) := by
      ext y
      exact partialDeriv2D_apply j ψs y
    rw [hfn]
    exact hfsd.clm_apply (differentiableAt_const (Pi.single j 1))
  have houter_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ (surfaceSqrtDet g y : ℂ) *
      ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * partialDeriv2D j ψs y) x := by
    intro i
    simp_rw [Fin.sum_univ_two]
    exact hsqd.mul (((hginvd i 0).mul (hpdd 0)).add ((hginvd i 1).mul (hpdd 1)))
  have houter_eq : ∀ i : Fin 2,
      partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
        ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) *
          partialDeriv2D j (fun z ↦ ψs z * ψN (q 2)) y) x =
      partialDeriv2D i (fun y ↦ (surfaceSqrtDet g y : ℂ) *
        ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * partialDeriv2D j ψs y) x * ψN (q 2) := by
    intro i
    have hcongr : (fun y ↦ (surfaceSqrtDet g y : ℂ) *
        ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) *
          partialDeriv2D j (fun z ↦ ψs z * ψN (q 2)) y) =ᶠ[nhds x]
        fun y ↦ ((surfaceSqrtDet g y : ℂ) *
          ∑ j : Fin 2, (((g y)⁻¹ i j : ℝ) : ℂ) * partialDeriv2D j ψs y) * ψN (q 2) := by
      filter_upwards [hpd_nhds 0, hpd_nhds 1] with y hy0 hy1
      simp only [Fin.sum_univ_two, hy0, hy1]
      ring
    rw [partialDeriv2D_congr_nhds hcongr, partialDeriv2D_mul_const (houter_d i)]
  have hsurf : surfaceHamOp M Q g A2 Vs V (fun y ↦ ψs y * ψN (q 2)) x =
      surfaceHamOp M Q g A2 Vs V ψs x * ψN (q 2) := by
    simp only [surfaceHamOp_apply, surfaceKinMagBracket_apply, houter_eq,
      partialDeriv2D_mul_const (hs.differentiableAt (by simp))]
    simp only [← Finset.sum_mul, Fin.sum_univ_two]
    ring
  have hNd_nhds : ∀ᶠ t in nhds (q 2), DifferentiableAt ℝ ψN t :=
    contDiffAt_two_eventually_diff hN
  have hp2 : Continuous (fun p : Fin 3 → ℝ ↦ p 2) := continuous_apply 2
  have hπ : Continuous (fun p : Fin 3 → ℝ ↦ (fun k : Fin 2 ↦ p k.castSucc)) :=
    continuous_pi fun k ↦ continuous_apply k.castSucc
  have h3_nhds : (fun p : Fin 3 → ℝ ↦
      partialDeriv3D 2 (fun p' ↦ ψs (fun k ↦ p' k.castSucc) * ψN (p' 2)) p) =ᶠ[nhds q]
      fun p ↦ ψs (fun k ↦ p k.castSucc) * deriv ψN (p 2) := by
    filter_upwards [hπ.continuousAt.eventually hsd_nhds, hp2.continuousAt.eventually hNd_nhds]
      with p hps hpN
    exact partialDeriv3D_two_prod hps hpN
  have hderiv_N : DifferentiableAt ℝ (deriv ψN) (q 2) := by
    have hfdN : DifferentiableAt ℝ (fderiv ℝ ψN) (q 2) :=
      (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have heq : deriv ψN = fun t ↦ fderiv ℝ ψN t 1 := by
      ext t
      rw [fderiv_eq_smul_deriv]
      simp
    rw [heq]
    exact hfdN.clm_apply (differentiableAt_const (1 : ℝ))
  have hnorm2 : partialDeriv3D 2 (fun p ↦ partialDeriv3D 2
      (fun p' ↦ ψs (fun k ↦ p' k.castSucc) * ψN (p' 2)) p) q =
      ψs x * deriv (deriv ψN) (q 2) := by
    rw [partialDeriv3D_congr_nhds h3_nhds,
      partialDeriv3D_two_prod (hs.differentiableAt (by simp)) hderiv_N]
  rw [thinLayerHamOp_apply]
  dsimp only
  erw [hsnoc]
  rw [hsurf, hnorm2, normalHamOp_apply]
  simp only [partialDeriv3D_apply, Complex.ofReal_zero, fderiv_const_apply,
    zero_apply, mul_zero, zero_mul, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

/-! ## Section 2: Warped-Product Cone Metric, Curvature, and Coordinate Christoffel Symbols -/

/-- The open radial ray `(0, ∞)` as an open submanifold of `ℝ`. -/
abbrev coneBaseOpens : Opens ℝ :=
  ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Base manifold `(0, ∞)` of the cone. -/
abbrev ConeBase : Type :=
  ↥coneBaseOpens

/-- Circle fiber `S¹ ⊂ ℝ²` of the cone. -/
abbrev ConeCircle : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

local instance instFactFinrankConeCircle :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Smooth Riemannian metric on `ConeBase = (0, ∞)` restricted from `ℝ`. -/
def coneBaseMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ) ∞ ℝ (fun r : ConeBase ↦ TangentSpace 𝓘(ℝ) r) :=
  ((riemannianMetricVectorSpace ℝ).ofLE le_top).restrictOpenTangentSpace coneBaseOpens

theorem coneBaseMetric_def :
    coneBaseMetric =
      ((riemannianMetricVectorSpace ℝ).ofLE le_top).restrictOpenTangentSpace coneBaseOpens := by
  rw [coneBaseMetric]

@[simp]
theorem coneBaseMetric_inner (r : ConeBase) (v w : TangentSpace 𝓘(ℝ) r) :
    coneBaseMetric.inner r v w =
      NormedSpace.fromTangentSpace r.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r v) *
        NormedSpace.fromTangentSpace r.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r w) := by
  rw [coneBaseMetric_def, Bundle.ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r v)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) r w) = _
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The cone metric `ds² = dr² + α² r² dθ²` on `ConeBase × ConeCircle` via `TauCeti`. -/
def coneMetric (α : ℝ) (hα : 0 < α) :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod (𝓡 1)) ∞ (ℝ × EuclideanSpace ℝ (Fin 1))
      (fun p : ConeBase × ConeCircle ↦ TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :=
  coneBaseMetric.warpedProdTangentSpace (fun r : ConeBase ↦ α * r.1)
    (contMDiff_const.mul contMDiff_subtype_val)
    (fun r ↦ mul_ne_zero hα.ne' (ne_of_gt r.2))
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).ofLE le_top)

theorem coneMetric_def (α : ℝ) (hα : 0 < α) :
    coneMetric α hα =
      coneBaseMetric.warpedProdTangentSpace (fun r : ConeBase ↦ α * r.1)
        (contMDiff_const.mul contMDiff_subtype_val)
        (fun r ↦ mul_ne_zero hα.ne' (ne_of_gt r.2))
        ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)).ofLE le_top) := by
  rw [coneMetric]

/-- Line element `ds² = dr² + α² r² dθ²` on tangent vectors to `ConeBase × ConeCircle`. -/
@[simp]
theorem coneMetric_inner (α : ℝ) (hα : 0 < α) (p : ConeBase × ConeCircle)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 1)) p) :
    (coneMetric α hα).inner p v w =
      coneBaseMetric.inner p.1 (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        (α * p.1.1) ^ 2 *
          inner ℝ (mvfderiv (𝓡 1) ((↑) : ConeCircle → EuclideanSpace ℝ (Fin 2)) p.2
              (TauCeti.Manifold.tangentSpaceProdEquiv p v).2)
            (mvfderiv (𝓡 1) ((↑) : ConeCircle → EuclideanSpace ℝ (Fin 2)) p.2
              (TauCeti.Manifold.tangentSpaceProdEquiv p w).2) := by
  rw [coneMetric_def, Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner]

/-- Scalar curvature of `coneBaseMetric` on `(0, ∞)` vanishes identically. -/
theorem coneBaseMetric_scalarCurvature_eq_zero (r : ConeBase) :
    coneBaseMetric.scalarCurvature r = 0 := by
  rw [coneBaseMetric_def, Bundle.ContMDiffRiemannianMetric.scalarCurvature_restrictOpenTangentSpace,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection _
      (Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE _ _).symm]
  exact TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space r.1

private theorem coneBaseMetric_laplaceBeltrami_linear_eq_zero (α : ℝ) (r₀ : ConeBase) :
    let : RiemannianBundle (fun x : ConeBase ↦ TangentSpace 𝓘(ℝ) x) :=
      ⟨coneBaseMetric.toRiemannianMetric⟩
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ) (fun r : ConeBase ↦ α * r.1) r₀ = 0 := by
  intro _
  let : IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ConeBase ↦ TangentSpace 𝓘(ℝ) x) :=
    Bundle.instIsContMDiffRiemannianBundle coneBaseMetric
  let : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun x : ConeBase ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let : IsContMDiffRiemannianBundle 𝓘(ℝ) 1 ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hι : TauCeti.IsLocalRiemannianIsometry 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : ConeBase → ℝ) :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun x ↦
        ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) x,
          (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩
      inner_mfderiv := fun x v w ↦ by
        rw [Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle coneBaseMetric,
          TauCeti.Manifold.mfderiv_subtype_val, coneBaseMetric_inner,
          TauCeti.Manifold.inner_tangentSpace_vectorSpace]
        simp [RCLike.inner_apply, conj_trivial, mul_comm] }
  let u : ℝ → ℝ := fun x ↦ α * x
  have hu : ContDiff ℝ 2 u := contDiff_const.mul contDiff_id
  have hu2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 u (Subtype.val r₀) :=
    hu.contMDiff.contMDiffAt
  have hfn : (fun r : ConeBase ↦ α * r.1) = u ∘ Subtype.val := rfl
  have hfderiv_u : fderiv ℝ u = fun _ ↦ α • ContinuousLinearMap.id ℝ ℝ := by
    funext x
    have hd : HasFDerivAt u (α • ContinuousLinearMap.id ℝ ℝ) x := by
      simpa using (hasFDerivAt_id x).const_mul α
    exact hd.fderiv
  have hgrad : DifferentiableAt ℝ (gradient u) r₀.1 := by
    have hgc : gradient u =
        fun _ ↦ (InnerProductSpace.toDual ℝ ℝ).symm (α • ContinuousLinearMap.id ℝ ℝ) := by
      funext x
      rw [gradient, hfderiv_u]
    rw [hgc]
    exact differentiableAt_const _
  have hhess : ∀ v w : TangentSpace 𝓘(ℝ) r₀,
      TauCeti.Manifold.hessian 𝓘(ℝ) (fun r : ConeBase ↦ α * r.1) r₀ v w = 0 := by
    intro v w
    rw [hfn, hι.hessian_comp hu2 v w,
      TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space hgrad,
      iteratedFDeriv_two_apply, hfderiv_u, fderiv_const_apply]
    simp
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ) (fun r : ConeBase ↦ α * r.1) r₀
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ) r₀))]
  simp [hhess]

/-- **Local flatness outside the apex**: the cone metric `ds² = dr² + α² r² dθ²` has identically
vanishing scalar curvature for all `r > 0` and all `α > 0`. -/
theorem coneMetric_scalarCurvature_eq_zero (α : ℝ) (hα : 0 < α) (p : ConeBase × ConeCircle) :
    (coneMetric α hα).scalarCurvature p = 0 := by
  rw [coneMetric_def, Bundle.ContMDiffRiemannianMetric.scalarCurvature_warpedProdTangentSpace,
    coneBaseMetric_scalarCurvature_eq_zero p.1, TauCeti.scalarCurvature_sphereRoundMetric_ofLE p.2,
    coneBaseMetric_laplaceBeltrami_linear_eq_zero α p.1]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  rw [hdim]
  norm_num

/-- Coordinate metric matrix `diag(1, α² r²)` of the cone on `Fin 2 → ℝ`. -/
def coneCoordMetric (α : ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else (α * x 0) ^ 2

theorem coneCoordMetric_def : coneCoordMetric = fun α x ↦
    Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else (α * x 0) ^ 2 := by
  funext α x; rw [coneCoordMetric]

@[simp] theorem coneCoordMetric_apply (α : ℝ) (x : Fin 2 → ℝ) (i j : Fin 2) :
    coneCoordMetric α x i j =
      if i = j then (if i = 0 then 1 else (α * x 0) ^ 2) else 0 := by
  simp [coneCoordMetric_def, Matrix.diagonal_apply]

theorem coneCoordMetric_isSymm (α : ℝ) (x : Fin 2 → ℝ) : (coneCoordMetric α x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem coneCoordMetric_det (α : ℝ) (x : Fin 2 → ℝ) :
    (coneCoordMetric α x).det = (α * x 0) ^ 2 := by
  rw [Matrix.det_fin_two]; simp

theorem coneCoordMetric_sqrt_det {α : ℝ} {x : Fin 2 → ℝ} (hα : 0 ≤ α) (hr : 0 ≤ x 0) :
    surfaceSqrtDet (coneCoordMetric α) x = α * x 0 := by
  rw [surfaceSqrtDet_apply, coneCoordMetric_det, Real.sqrt_sq (mul_nonneg hα hr)]

@[simp]
theorem coneCoordMetric_inv_apply {α : ℝ} {x : Fin 2 → ℝ}
    (hα : α ≠ 0) (hr : x 0 ≠ 0) (i j : Fin 2) :
    (coneCoordMetric α x)⁻¹ i j =
      if i = j then (if i = 0 then 1 else ((α * x 0) ^ 2)⁻¹) else 0 := by
  have hinv : (coneCoordMetric α x)⁻¹ =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else ((α * x 0) ^ 2)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, hα, hr]
  rw [hinv, Matrix.diagonal_apply]

/-- Christoffel symbols of the second kind for the cone coordinate metric `diag(1, α² r²)`. -/
theorem coneCoordMetric_christoffelSecondKind {α : ℝ} {x : Fin 2 → ℝ}
    (hα : α ≠ 0) (hr : x 0 ≠ 0) (k i j : Fin 2) :
    coordChristoffelSecond (coneCoordMetric α) x k i j =
      if k = 0 ∧ i = 1 ∧ j = 1 then -α ^ 2 * x 0
      else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then (x 0)⁻¹
      else 0 := by
  have hdet : (coneCoordMetric α x).det ≠ 0 := by
    rw [coneCoordMetric_det]
    exact pow_ne_zero 2 (mul_ne_zero hα hr)
  have hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ coneCoordMetric α y a b) x := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [coneCoordMetric_apply, ↓reduceIte, Fin.isValue]
    · exact differentiableAt_const 1
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact ((differentiableAt_const α).mul (differentiableAt_apply 0 x)).pow 2
  rw [coordChristoffelSecond_formula (coneCoordMetric_isSymm α x) hdet hdiff k i j]
  have hp : ∀ a b c : Fin 2, partialDeriv2DR a (fun y ↦ coneCoordMetric α y b c) x =
      if a = 0 ∧ b = 1 ∧ c = 1 then 2 * α ^ 2 * x 0 else 0 := by
    intro a b c
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · simp [partialDeriv2DR_apply, coneCoordMetric_apply]
    · simp [partialDeriv2DR_apply, coneCoordMetric_apply]
    · simp [partialDeriv2DR_apply, coneCoordMetric_apply]
    · have h0d : HasFDerivAt (fun y : Fin 2 → ℝ ↦ α * y 0)
          (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
        (hasFDerivAt_apply (0 : Fin 2) x).const_mul α
      have hsq : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (α * y 0) * (α * y 0))
          ((α * x 0) • (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) +
            (α * x 0) • (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) x :=
        h0d.mul h0d
      have heq : (fun y : Fin 2 → ℝ ↦ coneCoordMetric α y 1 1) =
          fun y ↦ (α * y 0) * (α * y 0) := by
        ext y
        simp [coneCoordMetric_apply, sq]
      rw [partialDeriv2DR_apply, heq, hsq.fderiv]
      fin_cases a <;> simp [add_apply, smul_apply, smul_eq_mul]
      ring
  simp only [Fin.sum_univ_two, hp]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [coneCoordMetric_inv_apply hα hr] <;>
    field_simp

/-! ## Section 3: Distributional Curvature, Geometric Potential, AB Potential & Separation -/

/-- Curvature deficit coefficient `2π (1 - α) / α`. -/
def curvatureDeficitCoeff (α : ℝ) : ℝ :=
  2 * Real.pi * (1 - α) / α

theorem curvatureDeficitCoeff_def :
    curvatureDeficitCoeff = fun α ↦ 2 * Real.pi * (1 - α) / α := by
  funext α; rw [curvatureDeficitCoeff]

@[simp] theorem curvatureDeficitCoeff_apply (α : ℝ) :
    curvatureDeficitCoeff α = 2 * Real.pi * (1 - α) / α := by rw [curvatureDeficitCoeff]

/-- Distributional delta coupling `(1 - α) / α`. -/
def deltaCoupling (α : ℝ) : ℝ :=
  (1 - α) / α

theorem deltaCoupling_def : deltaCoupling = fun α ↦ (1 - α) / α := by
  funext α; rw [deltaCoupling]

@[simp] theorem deltaCoupling_apply (α : ℝ) : deltaCoupling α = (1 - α) / α := by
  rw [deltaCoupling]

theorem curvatureDeficitCoeff_pos_iff {α : ℝ} (hα : 0 < α) :
    0 < curvatureDeficitCoeff α ↔ α < 1 := by
  rw [curvatureDeficitCoeff_apply, div_pos_iff_of_pos_right hα]
  exact ⟨fun h ↦ by linarith [(mul_pos_iff_of_pos_left (by positivity)).mp h],
    fun h ↦ mul_pos (by positivity) (sub_pos.mpr h)⟩

theorem curvatureDeficitCoeff_neg_iff {α : ℝ} (hα : 0 < α) :
    curvatureDeficitCoeff α < 0 ↔ 1 < α := by
  rw [curvatureDeficitCoeff_apply, div_neg_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h), hα⟩⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · linarith
  · linarith [neg_of_mul_neg_right h (by positivity)]

theorem deltaCoupling_pos_iff {α : ℝ} (hα : 0 < α) : 0 < deltaCoupling α ↔ α < 1 := by
  rw [deltaCoupling_apply, div_pos_iff_of_pos_right hα, sub_pos]

theorem deltaCoupling_neg_iff {α : ℝ} (hα : 0 < α) : deltaCoupling α < 0 ↔ 1 < α := by
  rw [deltaCoupling_apply, div_neg_iff]
  exact ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith, fun h ↦ Or.inr ⟨sub_neg.mpr h, hα⟩⟩

/-- Mean curvature of the cone (`0 < α < 1`): `√(1 - α²) / (2 α r)`. -/
def coneMeanCurvature (α r : ℝ) : ℝ := Real.sqrt (1 - α ^ 2) / (2 * α * r)

theorem coneMeanCurvature_def :
    coneMeanCurvature = fun α r ↦ Real.sqrt (1 - α ^ 2) / (2 * α * r) := by
  funext α r; rw [coneMeanCurvature]

/-- Mean curvature of the anti-cone (`α > 1`): `√(α² - 1) / (2 α r)`. -/
def antiConeMeanCurvature (α r : ℝ) : ℝ := Real.sqrt (α ^ 2 - 1) / (2 * α * r)

theorem antiConeMeanCurvature_def :
    antiConeMeanCurvature = fun α r ↦ Real.sqrt (α ^ 2 - 1) / (2 * α * r) := by
  funext α r; rw [antiConeMeanCurvature]

/-- Regular geometric potential `-(1 - α²) / (8 M α² r²)` used in Eq. (22). -/
def regularGeomPotential (M α r : ℝ) : ℝ := -(1 - α ^ 2) / (8 * M * α ^ 2 * r ^ 2)

theorem regularGeomPotential_def :
    regularGeomPotential = fun M α r ↦ -(1 - α ^ 2) / (8 * M * α ^ 2 * r ^ 2) := by
  funext M α r; rw [regularGeomPotential]

@[simp] theorem regularGeomPotential_apply (M α r : ℝ) :
    regularGeomPotential M α r = -(1 - α ^ 2) / (8 * M * α ^ 2 * r ^ 2) := by
  rw [regularGeomPotential]

/-- Printed anti-cone geometric potential `(1 - α²) / (8 M α² r²)` from `:385`. -/
def antiConeGeomPotentialPrinted (M α r : ℝ) : ℝ := (1 - α ^ 2) / (8 * M * α ^ 2 * r ^ 2)

theorem antiConeGeomPotentialPrinted_def :
    antiConeGeomPotentialPrinted = fun M α r ↦ (1 - α ^ 2) / (8 * M * α ^ 2 * r ^ 2) := by
  funext M α r; rw [antiConeGeomPotentialPrinted]

@[simp] theorem antiConeGeomPotentialPrinted_apply (M α r : ℝ) :
    antiConeGeomPotentialPrinted M α r = (1 - α ^ 2) / (8 * M * α ^ 2 * r ^ 2) := by
  rw [antiConeGeomPotentialPrinted]

theorem regularGeomPotential_eq_neg_sq_meanCurvature {M α r : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hM : M ≠ 0) (hr : r ≠ 0) :
    regularGeomPotential M α r = -(2 * M)⁻¹ * (coneMeanCurvature α r) ^ 2 := by
  rw [regularGeomPotential_apply, coneMeanCurvature, div_pow, Real.sq_sqrt (by nlinarith)]
  field_simp [hα0.ne', hM, hr]; ring

theorem antiConeGeomPotentialPrinted_eq_neg_sq_meanCurvature {M α r : ℝ}
    (hα1 : 1 ≤ α) (hM : M ≠ 0) (hr : r ≠ 0) :
    antiConeGeomPotentialPrinted M α r = -(2 * M)⁻¹ * (antiConeMeanCurvature α r) ^ 2 := by
  rw [antiConeGeomPotentialPrinted_apply, antiConeMeanCurvature, div_pow,
    Real.sq_sqrt (by nlinarith)]
  field_simp; ring

/-- Effective angular momentum squared `λ² = (4(m + φ)² - (1 - α²)) / (4 α²)` from Eq. (27). -/
def effectiveAngMomSq (α φ : ℝ) (m : ℤ) : ℝ :=
  (4 * ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2)) / (4 * α ^ 2)

theorem effectiveAngMomSq_def : effectiveAngMomSq = fun (α φ : ℝ) (m : ℤ) ↦
    (4 * ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2)) / (4 * α ^ 2) := by
  funext α φ m; rw [effectiveAngMomSq]

@[simp] theorem effectiveAngMomSq_apply (α φ : ℝ) (m : ℤ) :
    effectiveAngMomSq α φ m = (4 * ((m : ℝ) + φ) ^ 2 - (1 - α ^ 2)) / (4 * α ^ 2) := by
  rw [effectiveAngMomSq]

/-- Literal `λ²` obtained from the printed anti-cone geometric potential `:385`. -/
def antiConeAngMomSqPrinted (α φ : ℝ) (m : ℤ) : ℝ :=
  (4 * ((m : ℝ) + φ) ^ 2 + (1 - α ^ 2)) / (4 * α ^ 2)

theorem antiConeAngMomSqPrinted_def : antiConeAngMomSqPrinted = fun (α φ : ℝ) (m : ℤ) ↦
    (4 * ((m : ℝ) + φ) ^ 2 + (1 - α ^ 2)) / (4 * α ^ 2) := by
  funext α φ m; rw [antiConeAngMomSqPrinted]

/-- **Erratum 3a**: For `α > 1`, `regularGeomPotential` (used in Eq. (22)) is strictly
positive, whereas `antiConeGeomPotentialPrinted` (Eq. (19), `:385`) is strictly negative, and
`antiConeAngMomSqPrinted` can be negative while `effectiveAngMomSq` is strictly positive. -/
theorem erratum_antiCone_sign_discrepancy {M α r : ℝ}
    (hM : 0 < M) (hα : 1 < α) (hr : r ≠ 0) :
    0 < regularGeomPotential M α r ∧
      antiConeGeomPotentialPrinted M α r < 0 ∧
      antiConeGeomPotentialPrinted M α r = -regularGeomPotential M α r := by
  have hden : 0 < 8 * M * α ^ 2 * r ^ 2 := by positivity
  have hnum : 1 - α ^ 2 < 0 := by nlinarith
  refine ⟨div_pos (neg_pos.mpr hnum) hden, div_neg_of_neg_of_pos hnum hden, ?_⟩
  rw [antiConeGeomPotentialPrinted_apply, regularGeomPotential_apply]; ring

theorem erratum_antiCone_angMom_discrepancy :
    antiConeAngMomSqPrinted 2 0 0 < 0 ∧ 0 < effectiveAngMomSq 2 0 0 := by
  norm_num [antiConeAngMomSqPrinted, effectiveAngMomSq]

/-- Covariant Aharonov–Bohm vector potential on the cone: `A_r = 0`, `Q A_θ = -φ`.
Matches the pullback of Eq. (20) and yields `-(2φ/i) ∂_θ` in Eq. (22). -/
def abCovariantPotential (φ Q : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  fun _ i ↦ if i = 0 then 0 else -φ / Q

theorem abCovariantPotential_def :
    abCovariantPotential = fun φ Q _ i ↦ if i = 0 then 0 else -φ / Q := by
  funext φ Q x i; rw [abCovariantPotential]

@[simp] theorem abCovariantPotential_apply (φ Q : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    abCovariantPotential φ Q x i = if i = 0 then 0 else -φ / Q := by
  rw [abCovariantPotential]

theorem abCovariantPotential_coulombGauge (φ Q : ℝ) (H : (Fin 2 → ℝ) → ℝ)
    (α : ℝ) (q : Fin 3 → ℝ) (hα : 0 < α) (hr : 0 < q 0) :
    coulombGaugeOp (coneCoordMetric α) (abCovariantPotential φ Q) (fun _ ↦ 0) H q = 0 := by
  rw [coulombGaugeOp_eq_surface_of_A3_eq_zero]
  set x : Fin 2 → ℝ := fun k ↦ q k.castSucc
  have h0 : partialDeriv2DR 0 (fun y ↦ surfaceSqrtDet (coneCoordMetric α) y *
      contravariantVec (coneCoordMetric α) (abCovariantPotential φ Q) y 0) x = 0 := by
    have hz : (fun y : Fin 2 → ℝ ↦ surfaceSqrtDet (coneCoordMetric α) y *
        contravariantVec (coneCoordMetric α) (abCovariantPotential φ Q) y 0) = 0 := by
      ext y
      by_cases hy : y 0 = 0
      · simp [surfaceSqrtDet_apply, coneCoordMetric_det, hy]
      · simp [contravariantVec_apply, Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hy]
    rw [partialDeriv2DR_apply, hz]; simp
  have h1 : partialDeriv2DR 1 (fun y ↦ surfaceSqrtDet (coneCoordMetric α) y *
      contravariantVec (coneCoordMetric α) (abCovariantPotential φ Q) y 1) x = 0 := by
    let g1' : (Fin 2 → ℝ) → ℝ := fun y ↦ (-φ / Q) * (α * y 0)⁻¹
    have hnhds : (fun y ↦ surfaceSqrtDet (coneCoordMetric α) y *
        contravariantVec (coneCoordMetric α) (abCovariantPotential φ Q) y 1) =ᶠ[nhds x] g1' := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hr]
        with y (hy : 0 < y 0)
      simp only [g1', coneCoordMetric_sqrt_det hα.le hy.le, contravariantVec_apply,
        Fin.sum_univ_two, coneCoordMetric_inv_apply hα.ne' hy.ne', abCovariantPotential_apply,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_add]
      field_simp [hα.ne', hy.ne']
    have h0d : HasFDerivAt (fun y : Fin 2 → ℝ ↦ α * y 0)
        (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
      (hasFDerivAt_apply (0 : Fin 2) x).const_mul α
    have hcm : HasFDerivAt g1'
        ((-φ / Q) • ((ContinuousLinearMap.toSpanSingleton ℝ (-((α * x 0) ^ 2)⁻¹)).comp
          (α • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)))) x :=
      ((hasFDerivAt_inv (mul_ne_zero hα.ne' hr.ne')).comp x h0d).const_mul (-φ / Q)
    change partialDeriv2DR 1 (fun y ↦ surfaceSqrtDet (coneCoordMetric α) y *
        contravariantVec (coneCoordMetric α) (abCovariantPotential φ Q) y 1) x = 0
    rw [partialDeriv2DR_apply, hnhds.fderiv_eq, hcm.fderiv]
    simp
  simp only [Fin.sum_univ_two]
  rw [h0, h1]; simp

/-- Planar Cartesian Aharonov–Bohm potential `Q A_i = φ ε_{ij} x_j / (α r²)`. -/
def abPlanarPotential (φ α Q : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then (φ / Q) * x 1 / (α * (x 0 ^ 2 + x 1 ^ 2))
  else -(φ / Q) * x 0 / (α * (x 0 ^ 2 + x 1 ^ 2))

theorem abPlanarPotential_def : abPlanarPotential = fun φ α Q x i ↦
    if i = 0 then (φ / Q) * x 1 / (α * (x 0 ^ 2 + x 1 ^ 2))
    else -(φ / Q) * x 0 / (α * (x 0 ^ 2 + x 1 ^ 2)) := by
  funext φ α Q x i; rw [abPlanarPotential]

@[simp] theorem abPlanarPotential_apply (φ α Q : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    abPlanarPotential φ α Q x i = if i = 0 then (φ / Q) * x 1 / (α * (x 0 ^ 2 + x 1 ^ 2))
      else -(φ / Q) * x 0 / (α * (x 0 ^ 2 + x 1 ^ 2)) := by rw [abPlanarPotential]

/-- Stationary Schrödinger operator of Eq. (22) away from `r = 0`. -/
def stationaryConeSchrodingerOp (M α φ : ℝ) (χ : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  -(2 * M : ℂ)⁻¹ *
    (partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 χ y) x +
      (x 0 : ℂ)⁻¹ * partialDeriv2D 0 χ x +
      ((α * x 0 : ℂ) ^ 2)⁻¹ *
        (partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 χ y) x +
          2 * Complex.I * (φ : ℂ) * partialDeriv2D 1 χ x - (φ : ℂ) ^ 2 * χ x) +
      ((1 - α ^ 2 : ℝ) : ℂ) / (4 * (α * x 0 : ℂ) ^ 2) * χ x)

theorem stationaryConeSchrodingerOp_def :
    stationaryConeSchrodingerOp = fun (M α φ : ℝ) χ x ↦ -(2 * M : ℂ)⁻¹ *
      (partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 χ y) x +
        (x 0 : ℂ)⁻¹ * partialDeriv2D 0 χ x +
        ((α * x 0 : ℂ) ^ 2)⁻¹ *
          (partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 χ y) x +
            2 * Complex.I * (φ : ℂ) * partialDeriv2D 1 χ x - (φ : ℂ) ^ 2 * χ x) +
        ((1 - α ^ 2 : ℝ) : ℂ) / (4 * (α * x 0 : ℂ) ^ 2) * χ x) := by
  funext M α φ χ x; rw [stationaryConeSchrodingerOp]

@[simp] theorem stationaryConeSchrodingerOp_apply (M α φ : ℝ) (χ : (Fin 2 → ℝ) → ℂ)
    (x : Fin 2 → ℝ) :
    stationaryConeSchrodingerOp M α φ χ x = -(2 * M : ℂ)⁻¹ *
      (partialDeriv2D 0 (fun y ↦ partialDeriv2D 0 χ y) x +
        (x 0 : ℂ)⁻¹ * partialDeriv2D 0 χ x +
        ((α * x 0 : ℂ) ^ 2)⁻¹ *
          (partialDeriv2D 1 (fun y ↦ partialDeriv2D 1 χ y) x +
            2 * Complex.I * (φ : ℂ) * partialDeriv2D 1 χ x - (φ : ℂ) ^ 2 * χ x) +
        ((1 - α ^ 2 : ℝ) : ℂ) / (4 * (α * x 0 : ℂ) ^ 2) * χ x) := by
  rw [stationaryConeSchrodingerOp]

/-- Radial Bessel-type differential operator `h_0` from Eq. (26). -/
def radialBesselDiffOp (lamSq : ℝ) (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r + ((lamSq : ℂ) / (r : ℂ) ^ 2) * f r

theorem radialBesselDiffOp_def : radialBesselDiffOp = fun (lamSq : ℝ) (f : ℝ → ℂ) (r : ℝ) ↦
    -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r + ((lamSq : ℂ) / (r : ℂ) ^ 2) * f r := by
  funext lamSq f r; rw [radialBesselDiffOp]

@[simp] theorem radialBesselDiffOp_apply (lamSq : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    radialBesselDiffOp lamSq f r =
      -deriv (deriv f) r - (r : ℂ)⁻¹ * deriv f r + ((lamSq : ℂ) / (r : ℂ) ^ 2) * f r := by
  rw [radialBesselDiffOp]

/-! ### Tables 1 and 2 and Erratum 3b -/

/-- Table 1 Row 1: on an anti-cone (`α > 1`), `λ² > 0` for all `m ∈ ℤ` and `φ ∈ ℝ`. -/
theorem effectiveAngMomSq_pos_of_one_lt {α : ℝ} (hα : 1 < α) (φ : ℝ) (m : ℤ) :
    0 < effectiveAngMomSq α φ m := by
  rw [effectiveAngMomSq_apply]
  have h1 : 1 - α ^ 2 < 0 := by nlinarith
  have h2 : 0 ≤ 4 * ((m : ℝ) + φ) ^ 2 := by positivity
  exact div_pos (by linarith) (by positivity)

/-- Table 1 Row 2: `λ² < 0` iff `(m + φ)² < (1 - α²) / 4` (for `α > 0`). -/
theorem effectiveAngMomSq_lt_zero_iff {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ) :
    effectiveAngMomSq α φ m < 0 ↔ ((m : ℝ) + φ) ^ 2 < (1 - α ^ 2) / 4 := by
  rw [effectiveAngMomSq_apply, div_neg_iff]
  refine ⟨?_, fun h ↦ Or.inr ⟨by linarith, by positivity⟩⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · nlinarith [sq_nonneg α]
  · linarith

theorem effectiveAngMomSq_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ) :
    effectiveAngMomSq α φ m = 0 ↔ ((m : ℝ) + φ) ^ 2 = (1 - α ^ 2) / 4 := by
  rw [effectiveAngMomSq_apply, div_eq_zero_iff]
  have hden : (4 * α ^ 2 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, fun h ↦ Or.inl (by linarith)⟩
  rintro (h | h)
  · linarith
  · exact absurd h hden

theorem effectiveAngMomSq_pos_iff_of_cone {α : ℝ} (hα0 : 0 < α) (φ : ℝ) (m : ℤ) :
    0 < effectiveAngMomSq α φ m ↔ (1 - α ^ 2) / 4 < ((m : ℝ) + φ) ^ 2 := by
  rw [effectiveAngMomSq_apply, div_pos_iff_of_pos_right (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem effectiveAngMomSq_alpha_one (φ : ℝ) (m : ℤ) :
    effectiveAngMomSq 1 φ m = ((m : ℝ) + φ) ^ 2 := by
  rw [effectiveAngMomSq_apply]; ring

/-- **Erratum 3b (line 453)**: For an anti-cone (`α > 1`), `(1 - α)/α < 0` (attractive `δ`),
refuting the printed claim `(1 - α)/α > 0` at `:453`. -/
theorem erratum_line453_anticone_delta_sign {α : ℝ} (hα : 1 < α) :
    deltaCoupling α < 0 ∧ deltaCoupling 2 = -2⁻¹ := by
  refine ⟨(deltaCoupling_neg_iff (by linarith)).mpr hα, ?_⟩
  norm_num [deltaCoupling]

/-- **Erratum 3b (line 754)**: Missing `/ 4` in `:754`: for `α = 1/2, m = 0, φ = 1/2`,
`(m + φ)² < 1 - α²` holds (`1/4 < 3/4`), yet `effectiveAngMomSq (1/2) (1/2) 0 = 1/4 > 0`. -/
theorem erratum_line754_missing_quarter :
    (0 : ℝ) < 2⁻¹ ∧ (2⁻¹ : ℝ) < 1 ∧
      (((0 : ℤ) : ℝ) + (2⁻¹ : ℝ)) ^ 2 < 1 - (2⁻¹ : ℝ) ^ 2 ∧
      0 < effectiveAngMomSq (2⁻¹ : ℝ) (2⁻¹ : ℝ) 0 := by
  norm_num [effectiveAngMomSq]

end Papers.arxiv_1502_07151
