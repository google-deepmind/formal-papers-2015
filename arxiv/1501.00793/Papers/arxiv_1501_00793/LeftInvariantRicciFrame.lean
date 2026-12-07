module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songbo Hou, "Quasi-convergence of the Ricci
   flow on locally homogeneous closed 4-manifolds", arXiv:1501.00793,
   https://arxiv.org/abs/1501.00793. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MetricLieGroup.MetricFlow
public import Papers.arxiv_1501_00793.QuasiConvergence
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Left-Invariant Ricci Flows, Quotient Descent, Frame Transitions, and Koszul Ricci Formula

Lie-algebraic and frame-transformation infrastructure for Songbo Hou, *Quasi-convergence of the
Ricci flow on locally homogeneous closed 4-manifolds* (`arXiv:1501.00793v2`), proved in Lean with
standard Lean axioms:

1. **Left-invariant Ricci flow & covering/quotient descent**: two-way equivalence between smooth
   Ricci flows of left-invariant metrics on `G` and `LieAlgebra.IsMetricFlowOn`, reduction of
   `QuasiConvergesTo` to Lie-algebraic Frobenius norms `lieBilinDiffNormSq → 0`, and descent along
   surjective local diffeomorphisms and discrete quotients `Γ \ G`.
2. **Arbitrary-frame diagonal forms & Gram-matrix transitions**: `diagBasisBilin α w`, invertible
   frame changes `frameTransform α M hM`, the transition law `ḡ_α = A ḡ_β Aᵀ`, and 4-dimensional
   relative-frame Frobenius norm expansions.
3. **Universal square-root-free Koszul Ricci curvature & diagonal Ricci ODEs**:
   `IsRicciDiagonalInFrame`, `koszulChristoffel`, `ricciOfForm_diagBasisBilin_apply`,
   `isMetricFlowOn_ricci_diagBasisBilin_iff`, and Lie-automorphism transport
   `frameTransform_lieEquiv`.

## Main declarations

* `Papers.«arxiv-1501.00793».lieBilinDiffNormSq`,
  `Papers.«arxiv-1501.00793».lieLeftInvariantMetric`,
  `Papers.«arxiv-1501.00793».isSmoothRicciFlowOn_lieLeftInvariantMetric_iff`,
  `Papers.«arxiv-1501.00793».isSmoothRicciFlowOn_Ici_of_lieMetricFlow`,
  `Papers.«arxiv-1501.00793».quasiConvergesTo_lieLeftInvariantMetric_iff`,
  `Papers.«arxiv-1501.00793».quasiConvergesTo_descend_iff`,
  `Papers.«arxiv-1501.00793».isSmoothRicciFlowOn_descend`,
  `Papers.«arxiv-1501.00793».quasiConvergesTo_quotient_iff`,
  `Papers.«arxiv-1501.00793».isSmoothRicciFlowOn_quotient`,
  `Papers.«arxiv-1501.00793».lieLeftInvariantMetric_smul_invariant`
* `Papers.«arxiv-1501.00793».diagBasisBilin`, `Papers.«arxiv-1501.00793».gramMatrix`,
  `Papers.«arxiv-1501.00793».frameTransform`,
  `Papers.«arxiv-1501.00793».frameTransform_frameTransform`,
  `Papers.«arxiv-1501.00793».gramMatrix_frameTransform`,
  `Papers.«arxiv-1501.00793».lieBilinDiffNormSq_diagBasisBilin_four`,
  `Papers.«arxiv-1501.00793».lieBilinDiffNormSq_frameTransform_four`
* `Papers.«arxiv-1501.00793».IsRicciDiagonalInFrame`, `Papers.«arxiv-1501.00793».koszulChristoffel`,
  `Papers.«arxiv-1501.00793».ricciOfForm_diagBasisBilin_apply`,
  `Papers.«arxiv-1501.00793».isMetricFlowOn_ricci_diagBasisBilin_iff`,
  `Papers.«arxiv-1501.00793».frameTransform_lieEquiv`

## Source correspondence

* `main.tex`, Section 1 (lines 120–146) and Section 3 (line 188):
  diagonal locus `𝒟_α` (`IsRicciDiagonalInFrame`), frame transition `Y = A Y'` and Gram matrix law
  `ḡ_α = A ḡ_β Aᵀ` (`frameTransform`, `gramMatrix_frameTransform`), and 4D diagonal/relative
  metric difference norms (`lieBilinDiffNormSq_diagBasisBilin_four`,
  `lieBilinDiffNormSq_frameTransform_four`).

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### 1. Left-Invariant Smooth Ricci Flow Bridge and Covering/Quotient Descent -/

section LieBilinDiffNorm

/-- Squared Frobenius norm `|b₁ - b₂|²_{b₂}` on a finite-dimensional real vector space `L`. -/
def lieBilinDiffNormSq {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (b₁ b₂ : LinearMap.BilinForm ℝ L) (hb₂ : IsInnerProductForm b₂) : ℝ :=
  let e := stdOrthonormalBasis ℝ (LieAlgebra.WithMetricForm L b₂ hb₂)
  ∑ i, ∑ j, ((b₁ - b₂) (LieAlgebra.ofWithMetricForm b₂ hb₂ (e i))
    (LieAlgebra.ofWithMetricForm b₂ hb₂ (e j))) ^ 2
/-- Definitional unfolding of `lieBilinDiffNormSq`. -/
theorem lieBilinDiffNormSq_def {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (b₁ b₂ : LinearMap.BilinForm ℝ L) (hb₂ : IsInnerProductForm b₂) :
    lieBilinDiffNormSq b₁ b₂ hb₂ =
      let e := stdOrthonormalBasis ℝ (LieAlgebra.WithMetricForm L b₂ hb₂)
      ∑ i, ∑ j, ((b₁ - b₂) (LieAlgebra.ofWithMetricForm b₂ hb₂ (e i))
        (LieAlgebra.ofWithMetricForm b₂ hb₂ (e j))) ^ 2 := by rfl
/-- Nonnegativity of `lieBilinDiffNormSq`. -/
theorem lieBilinDiffNormSq_nonneg {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    (b₁ b₂ : LinearMap.BilinForm ℝ L) (hb₂ : IsInnerProductForm b₂) :
    0 ≤ lieBilinDiffNormSq b₁ b₂ hb₂ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `lieBilinDiffNormSq` of an inner-product form with itself vanishes. -/
@[simp] theorem lieBilinDiffNormSq_self {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (b : LinearMap.BilinForm ℝ L) (hb : IsInnerProductForm b) :
    lieBilinDiffNormSq b b hb = 0 := by simp [lieBilinDiffNormSq_def]

private theorem sum_sq_orthonormal_basis_change {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (e₁ : OrthonormalBasis ι ℝ W) (e₂ : OrthonormalBasis κ ℝ W) :
    ∑ i, ∑ j, (B (e₁ i) (e₁ j)) ^ 2 = ∑ k, ∑ l, (B (e₂ k) (e₂ l)) ^ 2 := by
  classical
  have hrow (f : W →ₗ[ℝ] ℝ) : ∑ j, (f (e₁ j)) ^ 2 = ∑ l, (f (e₂ l)) ^ 2 := by
    have horth (l m : κ) : ∑ j, ⟪e₂ l, e₁ j⟫ * ⟪e₂ m, e₁ j⟫ = ⟪e₂ l, e₂ m⟫ := by
      simpa only [real_inner_comm (e₁ _)] using e₁.sum_inner_mul_inner (e₂ l) (e₂ m)
    calc
      ∑ j, (f (e₁ j)) ^ 2
          = ∑ l, ∑ m, f (e₂ l) * f (e₂ m) * ∑ j, ⟪e₂ l, e₁ j⟫ * ⟪e₂ m, e₁ j⟫ := by
            trans ∑ j, (∑ l, ⟪e₂ l, e₁ j⟫ * f (e₂ l)) * (∑ m, ⟪e₂ m, e₁ j⟫ * f (e₂ m))
            · exact Finset.sum_congr rfl fun j _ ↦ by
                conv_lhs => rw [← e₂.sum_repr' (e₁ j)]
                simp only [sq, map_sum, map_smul, smul_eq_mul]
            · simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
                (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ∑ l, (f (e₂ l)) ^ 2 := by
            simp only [horth, orthonormal_iff_ite.mp e₂.orthonormal, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  exact (Finset.sum_congr rfl fun i _ ↦ hrow (B (e₁ i))).trans <| Finset.sum_comm.trans <|
    (Finset.sum_congr rfl fun l _ ↦ hrow (B.flip (e₂ l))).trans Finset.sum_comm

/-- Basis-independence of `lieBilinDiffNormSq` over any `b₂`-orthonormal spanning family. -/
theorem lieBilinDiffNormSq_eq_sum {L : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b₁ b₂ : LinearMap.BilinForm ℝ L)
    (hb₂ : IsInnerProductForm b₂) (e : ι → L) (he : ∀ i j, b₂ (e i) (e j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range e)) :
    lieBilinDiffNormSq b₁ b₂ hb₂ = ∑ i, ∑ j, (b₁ (e i) (e j) - b₂ (e i) (e j)) ^ 2 := by
  let W := LieAlgebra.WithMetricForm L b₂ hb₂
  let φ : L →ₗ[ℝ] W :=
    { toFun := LieAlgebra.toWithMetricForm b₂ hb₂
      map_add' := LieAlgebra.toWithMetricForm_add b₂ hb₂
      map_smul' := LieAlgebra.toWithMetricForm_smul b₂ hb₂ }
  let ψ : W →ₗ[ℝ] L :=
    { toFun := LieAlgebra.ofWithMetricForm b₂ hb₂
      map_add' := LieAlgebra.ofWithMetricForm_add b₂ hb₂
      map_smul' := LieAlgebra.ofWithMetricForm_smul b₂ hb₂ }
  let ew : ι → W := fun i ↦ φ (e i)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ew) := fun x _ ↦ by
    have hx : ψ x ∈ Submodule.span ℝ (Set.range e) := hspan trivial
    have hmap : φ (ψ x) ∈ Submodule.map φ (Submodule.span ℝ (Set.range e)) :=
      Submodule.mem_map.mpr ⟨ψ x, hx, rfl⟩
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  let eb : OrthonormalBasis ι ℝ W := OrthonormalBasis.mk (orthonormal_iff_ite.mpr he) hsp
  have hebi (k : ι) : eb k = ew k :=
    congrFun (OrthonormalBasis.coe_mk (orthonormal_iff_ite.mpr he) hsp) k
  let B' : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (b₁ - b₂).compl₁₂ ψ ψ
  rw [lieBilinDiffNormSq_def]
  exact (sum_sq_orthonormal_basis_change B' (stdOrthonormalBasis ℝ W) eb).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hebi i, hebi j]
      simp only [B', ew, ψ, φ, LinearMap.compl₁₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LieAlgebra.ofWithMetricForm_toWithMetricForm, LinearMap.sub_apply])

end LieBilinDiffNorm

section LeftInvariantBridge

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Finite-dimensionality of `GroupLieAlgebra I G = TangentSpace I (1 : G)`. -/
theorem finiteDimensional_groupLieAlgebra : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  ((trivializationAt E (TangentSpace I) (1 : G)).linearEquivAt ℝ (1 : G)
    (mem_baseSet_trivializationAt _ _ (1 : G))).finiteDimensional

/-- Left-invariant smooth Riemannian metric on `G` from an inner-product form `b` on `𝔤`. -/
def lieLeftInvariantMetric
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b) :
    ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) :=
  have := finiteDimensional_groupLieAlgebra (I := I) (G := G)
  TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp) b.toContinuousBilinearMap
    hb.symm (fun v hv ↦ hb.apply_self_pos hv)
/-- Definitional unfolding of `lieLeftInvariantMetric`. -/
theorem lieLeftInvariantMetric_def
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b) :
    lieLeftInvariantMetric (I := I) b hb =
      let _ := finiteDimensional_groupLieAlgebra (I := I) (G := G)
      TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp) b.toContinuousBilinearMap
        hb.symm (fun v hv ↦ hb.apply_self_pos hv) := by rfl
/-- Evaluation of `lieLeftInvariantMetric` on left-invariant vector fields equals `b`. -/
@[simp] theorem lieLeftInvariantMetric_inner_mulInvariantVectorField
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b)
    (x : G) (a c : GroupLieAlgebra I G) :
    (lieLeftInvariantMetric (I := I) b hb).inner x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c := by
  have := finiteDimensional_groupLieAlgebra (I := I) (G := G)
  simpa [lieLeftInvariantMetric_def] using
    TauCeti.leftInvariantMetric_inner_mulInvariantVectorField (m := ∞) (n := ∞) (by simp)
      b.toContinuousBilinearMap hb.symm (fun v hv ↦ hb.apply_self_pos hv) x a c
/-- At `1 : G`, `lieLeftInvariantMetric` evaluates directly to `b`. -/
@[simp] theorem lieLeftInvariantMetric_inner_one
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b)
    (a c : TangentSpace I (1 : G)) :
    (lieLeftInvariantMetric (I := I) b hb).inner (1 : G) a c = b a c := by
  have := finiteDimensional_groupLieAlgebra (I := I) (G := G)
  have h := TauCeti.leftInvariantMetric_inner_one (I := I) (G := G) (m := ∞) (n := ∞) (by simp)
    b.toContinuousBilinearMap hb.symm (fun v hv ↦ hb.apply_self_pos hv)
  simpa [lieLeftInvariantMetric_def] using DFunLike.congr_fun (DFunLike.congr_fun h a) c
/-- Left translations on `G` are Riemannian isometries of `lieLeftInvariantMetric`. -/
theorem lieLeftInvariantMetric_inner_mfderiv_mul_left
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b)
    (g x : G) (v w : TangentSpace I x) :
    (lieLeftInvariantMetric (I := I) b hb).inner (g * x)
        (mfderiv I I (g * ·) x v) (mfderiv I I (g * ·) x w) =
      (lieLeftInvariantMetric (I := I) b hb).inner x v w := by
  have := finiteDimensional_groupLieAlgebra (I := I) (G := G)
  rw [lieLeftInvariantMetric_def]
  exact TauCeti.leftInvariantMetric_inner_mfderiv_mul_left (m := ∞) (n := ∞) (by simp)
    b.toContinuousBilinearMap hb.symm (fun u hu ↦ hb.apply_self_pos hu) g x v w

/-- Extension of a left-invariant metric family on `U : Set ℝ` to `ℝ` via fallback `g₀`. -/
def lieMetricFamilyOn
    (b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (U : Set ℝ)
    (hb : ∀ t ∈ U, IsInnerProductForm (b t))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) := by
  classical exact if ht : t ∈ U then lieLeftInvariantMetric (I := I) (b t) (hb t ht) else g₀
/-- Inside `U`, `lieMetricFamilyOn` agrees with `lieLeftInvariantMetric`. -/
@[simp] theorem lieMetricFamilyOn_of_mem
    (b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (U : Set ℝ)
    (hb : ∀ t ∈ U, IsInnerProductForm (b t))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)) {t : ℝ} (ht : t ∈ U) :
    lieMetricFamilyOn (I := I) b U hb g₀ t = lieLeftInvariantMetric (I := I) (b t) (hb t ht) := by
  classical simp [lieMetricFamilyOn, ht]

/-- Outside `U`, `lieMetricFamilyOn` falls back to `g₀`. -/
@[simp] theorem lieMetricFamilyOn_of_notMem
    (b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (U : Set ℝ)
    (hb : ∀ t ∈ U, IsInnerProductForm (b t))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    {t : ℝ} (ht : t ∉ U) :
    lieMetricFamilyOn (I := I) b U hb g₀ t = g₀ := by
  classical simp [lieMetricFamilyOn, ht]

/-- **Joint `C^∞` regularity of time-varying left-invariant metrics** on `U ×ˢ Set.univ`. -/
theorem contMDiffOn_lieLeftInvariantMetric_family
    {b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {U : Set ℝ} (hU : IsOpen U)
    (hb : ∀ t ∈ U, IsInnerProductForm (b t))
    (hb_smooth : ∀ u v : GroupLieAlgebra I G, ContDiffOn ℝ ∞ (fun t ↦ b t u v) U)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : ∀ t (ht : t ∈ U), g t = lieLeftInvariantMetric (I := I) (b t) (hb t ht)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × G ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : G ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ) := by
  have := finiteDimensional_groupLieAlgebra (I := I) (G := G)
  let e := Module.finBasis ℝ (GroupLieAlgebra I G)
  let dualPair (i j : Fin (Module.finrank ℝ (GroupLieAlgebra I G))) :
      TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
    (LinearMap.mk₂ ℝ (fun u v : GroupLieAlgebra I G ↦ e.repr u i * e.repr v j)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm])).toContinuousBilinearMap
  have hb_decomp (t : ℝ) (ht : t ∈ U) (x : G) : (g t).inner x =
      ∑ i, ∑ j, b t (e i) (e j) • TauCeti.leftInvariantBilinearForm (dualPair i j) x := by
    have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
    ext v w
    obtain ⟨u₁, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    obtain ⟨u₂, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
    rw [hg t ht, lieLeftInvariantMetric_inner_mulInvariantVectorField]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      TauCeti.leftInvariantBilinearForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
      smul_eq_mul]
    conv_lhs => rw [← e.sum_repr u₁, ← e.sum_repr u₂]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      dualPair, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let triv := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : G ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
  have hx₀ : x₀ ∈ triv.baseSet := mem_baseSet_trivializationAt _ _ x₀
  rw [triv.contMDiffAt_iff (IB := I) (n := ∞) (triv.mem_source.mpr hx₀)]
  refine ⟨contMDiffAt_snd, ?_⟩
  have hsum : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun q : ℝ × G ↦ ∑ i, ∑ j, b q.1 (e i) (e j) •
        (triv ⟨q.2, TauCeti.leftInvariantBilinearForm (dualPair i j) q.2⟩).2) (t₀, x₀) := by
    refine contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦ ?_
    have hcoef := (((hb_smooth (e i) (e j)).contDiffAt (hU.mem_nhds ht₀)).contMDiffAt).comp
      (t₀, x₀) (contMDiffAt_fst (I := 𝓘(ℝ)) (J := I))
    have hsec := TauCeti.contMDiff_leftInvariantBilinearForm (I := I) (G := G)
      (m := ∞) (n := ∞) (by simp) (dualPair i j) x₀
    rw [triv.contMDiffAt_iff (IB := I) (n := ∞) (triv.mem_source.mpr hx₀)] at hsec
    have hsec2 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun q : ℝ × G ↦ (triv ⟨q.2, TauCeti.leftInvariantBilinearForm (dualPair i j) q.2⟩).2)
        (t₀, x₀) :=
      ContMDiffAt.comp
        (g := fun x : G ↦ (triv ⟨x, TauCeti.leftInvariantBilinearForm (dualPair i j) x⟩).2)
        (f := Prod.snd) (t₀, x₀) hsec.2 contMDiffAt_snd
    exact hcoef.smul hsec2
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod triv.open_baseSet).mem_nhds ⟨ht₀, hx₀⟩] with q ⟨hq₁, hq₂⟩
  let L := (triv.linear ℝ hq₂).mk'
  change L ((g q.1).inner q.2) =
    ∑ i, ∑ j, b q.1 (e i) (e j) • L (TauCeti.leftInvariantBilinearForm (dualPair i j) q.2)
  rw [hb_decomp q.1 hq₁ q.2, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul L _ _

private theorem metricRicciCLM_lieLeftInvariantMetric [T2Space G]
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b)
    (x : G) (a c : GroupLieAlgebra I G) :
    TauCeti.Manifold.metricRicciCLM (lieLeftInvariantMetric (I := I) b hb) x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      LieAlgebra.ricciOfForm b hb a c := by
  have := finiteDimensional_groupLieAlgebra (I := I) (G := G)
  let g := lieLeftInvariantMetric (I := I) b hb
  let _ : RiemannianBundle (fun y : G ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : G ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [TauCeti.Manifold.metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) x,
    TauCeti.Manifold.ricciTensorCLM_apply]
  have hL : ∀ (y : G) (u v : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField u y, mulInvariantVectorField v y⟫ = ⟪u, v⟫ := fun y u v ↦ by
    change g.inner y (mulInvariantVectorField u y) (mulInvariantVectorField v y) =
      g.inner (1 : G) u v; simp [g]
  have hric := (isLeviCivitaConnection_leviCivitaConnection I)
    |>.ricciTensor_mulInvariantVectorField_eq_metricRicci hL a c x
  dsimp only at hric; rw [hric]
  let _ := LieAlgebra.normedLieRingTangentSpaceOne (I := I) (G := G)
  let _ := LieAlgebra.innerProductLieAlgebraTangentSpaceOne (I := I) (G := G)
  have _ := LieAlgebra.finiteDimensionalTangentSpaceOne (I := I) (G := G)
  let eIso : LieAlgebra.WithMetricForm (GroupLieAlgebra I G) b hb ≃ₗᵢ[ℝ] TangentSpace I (1 : G) :=
    (LieAlgebra.withMetricFormEquiv b hb).toLinearEquiv.isometryOfInner fun u v ↦ by
      change g.inner (1 : G) (LieAlgebra.ofWithMetricForm b hb u)
        (LieAlgebra.ofWithMetricForm b hb v) = _
      rw [lieLeftInvariantMetric_inner_one]; rfl
  exact LieAlgebra.map_metricRicci eIso (fun _ _ ↦ rfl)
    (LieAlgebra.toWithMetricForm b hb a) (LieAlgebra.toWithMetricForm b hb c)

/-- **Two-way left-invariant Ricci flow bridge** on `s ⊆ U`. -/
theorem isSmoothRicciFlowOn_lieLeftInvariantMetric_iff [T2Space G]
    {b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} {U s : Set ℝ}
    (hU : IsOpen U) (hsU : s ⊆ U) (hb : ∀ t ∈ U, IsInnerProductForm (b t))
    (hb_smooth : ∀ u v : GroupLieAlgebra I G, ContDiffOn ℝ ∞ (fun t ↦ b t u v) U)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x)}
    (hg : ∀ t (ht : t ∈ U), g t = lieLeftInvariantMetric (I := I) (b t) (hb t ht)) :
    TauCeti.Manifold.IsSmoothRicciFlowOn g s ↔
      LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq) b s
        (fun t ht ↦ hb t (hsU ht)) := by
  refine ⟨fun hrf t ht u w ↦ ?_, fun hmf ↦ ⟨?_, fun t ht x v w ↦ ?_⟩⟩
  · have htU : t ∈ U := hsU ht
    have hderiv := hrf.flow t ht (1 : G) (mulInvariantVectorField u (1 : G))
      (mulInvariantVectorField w (1 : G))
    have hev : (fun τ ↦ (g τ).inner (1 : G) (mulInvariantVectorField u (1 : G))
        (mulInvariantVectorField w (1 : G))) =ᶠ[𝓝 t] fun τ ↦ b τ u w := by
      filter_upwards [hU.mem_nhds htU] with τ hτ
      rw [hg τ hτ, lieLeftInvariantMetric_inner_mulInvariantVectorField]
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    refine (hderiv.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    simp only [← TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← TauCeti.Manifold.metricRicciCLM_eq_toNondegenerateMetric, hg t htU,
      LinearMap.smul_apply, smul_eq_mul, metricRicciCLM_lieLeftInvariantMetric]
  · exact (contMDiffOn_lieLeftInvariantMetric_family hU hb hb_smooth hg).mono
      (Set.prod_mono hsU Subset.rfl)
  · have htU : t ∈ U := hsU ht
    have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
    obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    obtain ⟨c, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq w
    have hev : (fun τ ↦ (g τ).inner x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x)) =ᶠ[𝓝 t] fun τ ↦ b τ a c := by
      filter_upwards [hU.mem_nhds htU] with τ hτ
      rw [hg τ hτ, lieLeftInvariantMetric_inner_mulInvariantVectorField]
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    refine ((hmf t ht a c).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [← TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← TauCeti.Manifold.metricRicciCLM_eq_toNondegenerateMetric, hg t htU,
      LinearMap.smul_apply, smul_eq_mul, metricRicciCLM_lieLeftInvariantMetric]

/-- Turns a `C^∞` Lie-algebraic Ricci flow on `(-δ, ∞)` (`δ > 0`) into a smooth manifold Ricci flow
on `[0, ∞)` via `lieMetricFamilyOn`. -/
theorem isSmoothRicciFlowOn_Ici_of_lieMetricFlow [T2Space G] {δ : ℝ} (hδ : 0 < δ)
    (b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hb : ∀ t ∈ Set.Ioi (-δ), IsInnerProductForm (b t))
    (hb_smooth : ∀ u v : GroupLieAlgebra I G, ContDiffOn ℝ ∞ (fun t ↦ b t u v) (Set.Ioi (-δ)))
    (hmf : LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
      b (Set.Ioi (-δ)) hb) :
    let g₀ := lieLeftInvariantMetric (I := I) (b 0) (hb 0 (neg_lt_zero.mpr hδ))
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (lieMetricFamilyOn (I := I) b (Set.Ioi (-δ)) hb g₀) (Set.Ici 0) := by
  intro g₀
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ioi (-δ) := fun _ ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht
  rw [isSmoothRicciFlowOn_lieLeftInvariantMetric_iff isOpen_Ioi hsub hb hb_smooth
    (fun t ht ↦ lieMetricFamilyOn_of_mem b (Set.Ioi (-δ)) hb g₀ ht)]
  exact fun t ht u v ↦ hmf t (hsub ht) u v

/-- Pointwise `metricDiffNormSq` between left-invariant metrics on `G` equals
`lieBilinDiffNormSq`. -/
@[simp] theorem metricDiffNormSq_lieLeftInvariantMetric
    (b₁ b₂ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hb₁ : IsInnerProductForm b₁) (hb₂ : IsInnerProductForm b₂) (x : G)
    (hfd : FiniteDimensional ℝ (GroupLieAlgebra I G) := finiteDimensional_groupLieAlgebra) :
    metricDiffNormSq (I := I) (lieLeftInvariantMetric (I := I) b₁ hb₁)
        (lieLeftInvariantMetric (I := I) b₂ hb₂) x = lieBilinDiffNormSq b₁ b₂ hb₂ := by
  have : ContMDiffMul I 1 G := ContMDiffMul.of_le (n := ∞) (by simp)
  let e₀ := stdOrthonormalBasis ℝ (LieAlgebra.WithMetricForm (GroupLieAlgebra I G) b₂ hb₂)
  let u := fun i ↦ mulInvariantVectorField (LieAlgebra.ofWithMetricForm b₂ hb₂ (e₀ i)) x
  have hu_orth (i j) : (lieLeftInvariantMetric (I := I) b₂ hb₂).inner x (u i) (u j) =
      if i = j then 1 else 0 := by
    dsimp only [u]; rw [lieLeftInvariantMetric_inner_mulInvariantVectorField]
    exact e₀.inner_eq_ite i j
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u) := fun v _ ↦ by
    obtain ⟨a, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
    let aw := LieAlgebra.toWithMetricForm b₂ hb₂ a
    let Lx : GroupLieAlgebra I G →ₗ[ℝ] TangentSpace I x :=
      { toFun := fun z ↦ mulInvariantVectorField z x
        map_add' := fun z₁ z₂ ↦ congrFun (mulInvariantVectorField_add z₁ z₂) x
        map_smul' := fun c z ↦ congrFun (mulInvariantVectorField_smul c z) x }
    have haw : a = LieAlgebra.ofWithMetricForm b₂ hb₂ aw :=
      ((LieAlgebra.withMetricFormEquiv b₂ hb₂).apply_symm_apply a).symm
    have hmul_sum : mulInvariantVectorField a x = ∑ i, ⟪e₀ i, aw⟫ • u i := by
      conv_lhs => rw [haw]
      simpa [Lx, u] using congrArg Lx
        (congrArg (LieAlgebra.withMetricFormEquiv b₂ hb₂).toLinearMap (e₀.sum_repr' aw).symm)
    rw [hmul_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [metricDiffNormSq_eq_sum _ _ x u hu_orth hu_span, lieBilinDiffNormSq_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    dsimp only [u, e₀]
    simp only [lieLeftInvariantMetric_inner_mulInvariantVectorField, LinearMap.sub_apply]; rfl

/-- Quasi-convergence of left-invariant metric families on `G` reduces to `lieBilinDiffNormSq → 0`
at `atTop`. -/
theorem quasiConvergesTo_lieLeftInvariantMetric_iff
    (b₁ b₂ : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hb₁ : ∀ t, IsInnerProductForm (b₁ t)) (hb₂ : ∀ t, IsInnerProductForm (b₂ t))
    (hfd : FiniteDimensional ℝ (GroupLieAlgebra I G) := finiteDimensional_groupLieAlgebra) :
    QuasiConvergesTo (I := I)
        (fun t ↦ lieLeftInvariantMetric (I := I) (b₁ t) (hb₁ t))
        (fun t ↦ lieLeftInvariantMetric (I := I) (b₂ t) (hb₂ t)) ↔
      Tendsto (fun t ↦ lieBilinDiffNormSq (b₁ t) (b₂ t) (hb₂ t)) atTop (𝓝 0) := by
  rw [quasiConvergesTo_iff_sq_eventually_lt, Metric.tendsto_atTop]
  refine ⟨fun hqc ε hε ↦ ?_, fun hlim ε hε ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hqc ε hε; refine ⟨t₀, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lieBilinDiffNormSq_nonneg _ _ _)]
    simpa only [metricDiffNormSq_lieLeftInvariantMetric] using ht₀ t ht (1 : G)
  · obtain ⟨t₀, ht₀⟩ := hlim ε hε; refine ⟨t₀, fun t ht x ↦ ?_⟩
    rw [metricDiffNormSq_lieLeftInvariantMetric]
    have hd := ht₀ t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lieBilinDiffNormSq_nonneg _ _ _)] at hd

end LeftInvariantBridge

/-! ### 2. Local-Diffeomorphism and Quotient Descent -/

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Descending compatible Riemannian metrics along a surjective local diffeomorphism preserves
`metricDiffNormSq`. -/
@[simp] theorem metricDiffNormSq_descend
    {f : M → N} (hf : IsLocalDiffeomorph I J (∞ + 1) f) (hsurj : Surjective f)
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg₁ : ∀ (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
      mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
      g₁.inner x v w = g₁.inner x' v' w')
    (hg₂ : ∀ (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
      mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
      g₂.inner x v w = g₂.inner x' v' w') (x : M) :
    metricDiffNormSq (I := J) (g₁.descend hf hsurj hg₁) (g₂.descend hf hsurj hg₂) (f x) =
      metricDiffNormSq (I := I) g₁ g₂ x := by
  let b₀ : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x :=
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₂.toRiemannianMetric⟩
    fun i ↦ stdOrthonormalBasis ℝ (TangentSpace I x) i
  have hb₀_orth (i j) : g₂.inner x (b₀ i) (b₀ j) = if i = j then 1 else 0 := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₂.toRiemannianMetric⟩
    exact (stdOrthonormalBasis ℝ (TangentSpace I x)).inner_eq_ite i j
  have hb₀_span : ⊤ ≤ Submodule.span ℝ (Set.range b₀) := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨g₂.toRiemannianMetric⟩
    exact (stdOrthonormalBasis ℝ (TangentSpace I x)).toBasis.span_eq.ge
  let b₁ := fun i ↦ mfderiv I J f x (b₀ i)
  have hb₁_orth (i j) :
      (g₂.descend hf hsurj hg₂).inner (f x) (b₁ i) (b₁ j) = if i = j then 1 else 0 := by
    dsimp only [b₁]; rw [g₂.descend_inner_mfderiv hf hsurj hg₂]; exact hb₀_orth i j
  have hb₁_span : ⊤ ≤ Submodule.span ℝ (Set.range b₁) := fun u _ ↦ by
    have hinv := hf.isInvertible_mfderiv (by simp) x
    have hx : (mfderiv I J f x).inverse u ∈ Submodule.span ℝ (Set.range b₀) := hb₀_span trivial
    have hmap := Submodule.mem_map_of_mem (f := (mfderiv I J f x).toLinearMap) hx
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    dsimp only [b₁]; simpa only [ContinuousLinearMap.coe_coe, Function.comp_def,
      hinv.self_apply_inverse u] using hmap
  rw [metricDiffNormSq_eq_sum _ _ (f x) b₁ hb₁_orth hb₁_span,
    metricDiffNormSq_eq_sum _ _ x b₀ hb₀_orth hb₀_span]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp only [b₁]
  rw [g₁.descend_inner_mfderiv hf hsurj hg₁, g₂.descend_inner_mfderiv hf hsurj hg₂]

/-- Descending compatible metric families along a surjective local diffeomorphism preserves and
reflects `QuasiConvergesTo`. -/
theorem quasiConvergesTo_descend_iff
    {f : M → N} (hf : IsLocalDiffeomorph I J (∞ + 1) f) (hsurj : Surjective f)
    (g₁ g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg₁ : ∀ t (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
      mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
      (g₁ t).inner x v w = (g₁ t).inner x' v' w')
    (hg₂ : ∀ t (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
      mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
      (g₂ t).inner x v w = (g₂ t).inner x' v' w') :
    QuasiConvergesTo (I := J)
        (fun t ↦ (g₁ t).descend hf hsurj (hg₁ t)) (fun t ↦ (g₂ t).descend hf hsurj (hg₂ t)) ↔
      QuasiConvergesTo (I := I) g₁ g₂ := by
  rw [quasiConvergesTo_iff_sq_eventually_lt, quasiConvergesTo_iff_sq_eventually_lt]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [hsurj.forall]; exact forall_congr' fun x ↦ by rw [metricDiffNormSq_descend]

/-- Descending a smooth Ricci flow along a surjective local diffeomorphism yields a smooth Ricci
flow on `N`. -/
theorem isSmoothRicciFlowOn_descend [T2Space M] [T2Space N]
    {f : M → N} (hf : IsLocalDiffeomorph I J (∞ + 1) f) (hsurj : Surjective f)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ}
    (hg : ∀ t (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
      mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
      (g t).inner x v w = (g t).inner x' v' w')
    (hrf : TauCeti.Manifold.IsSmoothRicciFlowOn g s) :
    TauCeti.Manifold.IsSmoothRicciFlowOn (fun t ↦ (g t).descend hf hsurj (hg t)) s where
  smooth := by
    rintro ⟨t₀, y₀⟩ ⟨ht₀, _⟩
    obtain ⟨x₀, rfl⟩ := hsurj y₀
    let hloc := hf x₀
    let locInv := hloc.localInverse
    have hloc_at : locInv (f x₀) = x₀ := hloc.localInverse_left_inv hloc.localInverse_mem_target
    have hpull_eq : ∀ z ∈ locInv.source, ∀ t : ℝ,
        ((g t).descend hf hsurj (hg t)).inner z =
          (ContinuousLinearMap.precomp ℝ (mfderiv J I locInv z)).comp
            (((g t).inner (locInv z)).comp (mfderiv J I locInv z)) := fun z hz t ↦ by
      have hds (u : TangentSpace J z) : mfderiv I J f (locInv z) (mfderiv J I locInv z u) = u := by
        have hsd := (hloc.contMDiffOn_localInverse.contMDiffAt (locInv.open_source.mem_nhds hz))
          |>.mdifferentiableAt (by simp)
        have hcomp : f ∘ locInv =ᶠ[𝓝 z] id :=
          eventuallyEq_of_mem (locInv.open_source.mem_nhds hz) hloc.localInverse_eqOn_right
        have hm := mfderiv_comp z ((hf (locInv z)).mdifferentiableAt (by simp)) hsd
        rw [hcomp.mfderiv_eq, mfderiv_id] at hm; exact (DFunLike.congr_fun hm u).symm
      ext v w
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.precomp_apply]
      exact ((g t).descend_inner_mfderiv_of_eq hf hsurj (hg t) (hloc.localInverse_right_inv hz)
        (mfderiv J I locInv z v) (mfderiv J I locInv z w) |>.symm.trans <| by
        rw [hds v, hds w]).symm
    rw [contMDiffWithinAt_totalSpace_iff]; refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hΨ : ContMDiffWithinAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod I) ∞
        (fun q : ℝ × N ↦ (q.1, locInv q.2)) (s ×ˢ Set.univ) (t₀, f x₀) :=
      contMDiffWithinAt_fst.prodMk
        ((hloc.contMDiffAt_localInverse.of_le le_self_add).comp_contMDiffWithinAt
          (t₀, f x₀) contMDiffWithinAt_snd)
    have hb_comp : ContMDiffWithinAt (𝓘(ℝ).prod J) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × N ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
          (locInv q.2) ((g q.1).inner (locInv q.2))) (s ×ˢ Set.univ) (t₀, f x₀) := by
      have hsm : ContMDiffWithinAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
            q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ) (t₀, locInv (f x₀)) := by
        rw [hloc_at]; exact hrf.smooth (t₀, x₀) ⟨ht₀, mem_univ _⟩
      exact hsm.comp_of_eq hΨ (fun q hq ↦ ⟨hq.1, mem_univ _⟩) rfl
    have hb_triv : ContMDiffWithinAt (𝓘(ℝ).prod J) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun q : ℝ × N ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
          ⟨locInv q.2, (g q.1).inner (locInv q.2)⟩).2) (s ×ˢ Set.univ) (t₀, f x₀) := by
      have hb' := (contMDiffWithinAt_totalSpace_iff.mp hb_comp).2; rwa [hloc_at] at hb'
    have hL_comp : ContMDiffWithinAt (𝓘(ℝ).prod J) 𝓘(ℝ, F →L[ℝ] E) ∞
        (fun q : ℝ × N ↦
          inTangentCoordinates J I id locInv (fun z ↦ mfderiv J I locInv z) (f x₀) q.2)
        (s ×ˢ Set.univ) (t₀, f x₀) :=
      (hloc.contMDiffAt_localInverse.mfderiv_const le_rfl).comp_contMDiffWithinAt
        (t₀, f x₀) contMDiffWithinAt_snd
    have hopen_N : locInv.source ∩
        (trivializationAt F (TangentSpace J : N → Type _) (f x₀)).baseSet ∩
        locInv ⁻¹' (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet ∈ 𝓝 (f x₀) := by
      refine Filter.inter_mem (Filter.inter_mem
        (locInv.open_source.mem_nhds hloc.localInverse_mem_source)
        ((trivializationAt F (TangentSpace J : N → Type _) (f x₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F (TangentSpace J : N → Type _) (f x₀)))) ?_
      refine hloc.continuousAt_localInverse.preimage_mem_nhds ?_
      rw [hloc_at]
      exact (trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀)
    have hev : (fun q : ℝ × N ↦
        (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
          (fun z : N ↦ TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ) (f x₀)
          ⟨q.2, ((g q.1).descend hf hsurj (hg q.1)).inner q.2⟩).2) =ᶠ[𝓝 (t₀, f x₀)]
        ((fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦
          (ContinuousLinearMap.precomp ℝ p.2).comp (p.1.comp p.2)) ∘ fun q : ℝ × N ↦
            ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
                (fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀
                ⟨locInv q.2, (g q.1).inner (locInv q.2)⟩).2,
              inTangentCoordinates J I id locInv (fun z ↦ mfderiv J I locInv z) (f x₀) q.2)) := by
      filter_upwards [prod_mem_nhds univ_mem hopen_N] with q ⟨_, ⟨hq_src, hq_N⟩, hq_M⟩
      have hyhom : q.2 ∈ (trivializationAt (F →L[ℝ] ℝ)
          (fun z : N ↦ TangentSpace J z →L[ℝ] ℝ) (f x₀)).baseSet := by simpa using hq_N
      have hfyhom : locInv q.2 ∈ (trivializationAt (E →L[ℝ] ℝ)
          (fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) x₀).baseSet := by simpa using hq_M
      rw [hpull_eq q.2 hq_src q.1]; ext v w
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        inTangentCoordinates, hloc_at, Function.comp_apply, ContinuousLinearMap.coe_comp,
        Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, hyhom,
        hfyhom, ite_true, Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
        Set.mem_univ, Trivial.trivialization_apply, Set.mem_preimage.1 hq_M,
        ContinuousLinearMap.precomp_apply, id_eq]
      have key (u : TangentSpace I (locInv q.2)) :
          (trivializationAt E (TangentSpace I) x₀).symmL ℝ (locInv q.2)
            ((trivializationAt E (TangentSpace I) x₀) ⟨locInv q.2, u⟩).2 = u := by
        rw [Trivialization.symmL_apply _ hq_M]; exact Trivialization.symm_apply_apply_mk _ hq_M u
      rw [key, key]
    exact (ContinuousLinearMap.contDiff_precomp_comp.contMDiff.contMDiffAt
      |>.comp_contMDiffWithinAt (t₀, f x₀) (hb_triv.prodMk_space hL_comp)).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hev.eq_of_nhds
  flow := by
    intro t ht y v' w'
    obtain ⟨x, rfl⟩ := hsurj y
    have hinv := hf.isInvertible_mfderiv (by simp) x
    obtain ⟨v, rfl⟩ : ∃ u, mfderiv I J f x u = v' := ⟨_, hinv.self_apply_inverse v'⟩
    obtain ⟨w, rfl⟩ : ∃ u, mfderiv I J f x u = w' := ⟨_, hinv.self_apply_inverse w'⟩
    let gd := (g t).descend hf hsurj (hg t)
    rw [show (fun τ ↦ ((g τ).descend hf hsurj (hg τ)).inner (f x)
        (mfderiv I J f x v) (mfderiv I J f x w)) = fun τ ↦ (g τ).inner x v w from
      funext fun τ ↦ (g τ).descend_inner_mfderiv hf hsurj (hg τ) x v w]
    refine (hrf.flow t ht x v w).congr_deriv ?_
    let _ := TauCeti.Manifold.contMDiffCovariantDerivative_toNondegenerateMetric (g t)
    let _ := TauCeti.Manifold.contMDiffCovariantDerivative_toNondegenerateMetric gd
    let _ : T2Space (WithMetric (g t)) := (WithMetric.homeomorph (g t)).symm.t2Space
    let _ : T2Space (WithMetric gd) := (WithMetric.homeomorph gd).symm.t2Space
    rw [← TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_withMetric (g t) x v w,
      ← TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_withMetric gd (f x)]
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
      Bundle.instIsContMDiffRiemannianBundle (g t)
    let _ : RiemannianBundle (fun z : N ↦ TangentSpace J z) := ⟨gd.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle J ∞ F (fun z : N ↦ TangentSpace J z) :=
      Bundle.instIsContMDiffRiemannianBundle gd
    rw [TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_leviCivita (g t) (fun _ _ _ ↦ rfl),
      TauCeti.Manifold.ricciTensor_toNondegenerateMetric_eq_leviCivita gd (fun _ _ _ ↦ rfl),
      ((g t).isLocalRiemannianIsometry_descend hf hsurj (hg t)).ricciTensor_mfderiv x v w]

end Descent

section QuotientDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LocallyCompactSpace M]
  [IsManifold I ∞ M] {Γ : Type*} [Group Γ] [MulAction Γ M] [ProperlyDiscontinuousSMul Γ M]
  [ContinuousConstSMul Γ M] [IsCancelSMul Γ M] [ContMDiffConstSMul I ∞ Γ M]

omit [FiniteDimensional ℝ E] in
private theorem isLocalDiffeomorph_quotientMk_succ :
    IsLocalDiffeomorph I I (∞ + 1) (Quotient.mk (MulAction.orbitRel Γ M)) := by
  simpa using (TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := Γ) (M := M))

omit [FiniteDimensional ℝ E] in
private theorem quotient_eq_descend
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ (γ : Γ) (x : M) (v w : TangentSpace I x),
      g.inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = g.inner x v w) :
    g.quotient hg = g.descend isLocalDiffeomorph_quotientMk_succ
      Quotient.mk_surjective (g.inner_eq_of_quotientMk_eq hg) := by
  ext y v w
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  have hinv := (TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := Γ) (M := M))
    |>.isInvertible_mfderiv (by simp) x
  obtain ⟨v, rfl⟩ : ∃ u, mfderiv I I (Quotient.mk _) x u = v := ⟨_, hinv.self_apply_inverse v⟩
  obtain ⟨w, rfl⟩ : ∃ u, mfderiv I I (Quotient.mk _) x u = w := ⟨_, hinv.self_apply_inverse w⟩
  rw [g.quotient_inner_mfderiv hg, g.descend_inner_mfderiv]

/-- Quotient metrics on `MulAction.orbitRel.Quotient Γ M` preserve `metricDiffNormSq`. -/
@[simp] theorem metricDiffNormSq_quotient
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg₁ : ∀ (γ : Γ) (x : M) (v w : TangentSpace I x),
      g₁.inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = g₁.inner x v w)
    (hg₂ : ∀ (γ : Γ) (x : M) (v w : TangentSpace I x),
      g₂.inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = g₂.inner x v w)
    (x : M) :
    metricDiffNormSq (I := I) (g₁.quotient hg₁) (g₂.quotient hg₂) (Quotient.mk _ x) =
      metricDiffNormSq (I := I) g₁ g₂ x := by
  rw [quotient_eq_descend g₁ hg₁, quotient_eq_descend g₂ hg₂, metricDiffNormSq_descend]

/-- Quotient metrics on `MulAction.orbitRel.Quotient Γ M` preserve and reflect
`QuasiConvergesTo`. -/
theorem quasiConvergesTo_quotient_iff
    (g₁ g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg₁ : ∀ t (γ : Γ) (x : M) (v w : TangentSpace I x),
      (g₁ t).inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = (g₁ t).inner x v w)
    (hg₂ : ∀ t (γ : Γ) (x : M) (v w : TangentSpace I x),
      (g₂ t).inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) =
        (g₂ t).inner x v w) :
    QuasiConvergesTo (I := I)
        (fun t ↦ (g₁ t).quotient (hg₁ t)) (fun t ↦ (g₂ t).quotient (hg₂ t)) ↔
      QuasiConvergesTo (I := I) g₁ g₂ := by
  simp_rw [quotient_eq_descend]; exact quasiConvergesTo_descend_iff _ _ _ _ _ _

/-- Descending a `Γ`-invariant smooth Ricci flow to `MulAction.orbitRel.Quotient Γ M`. -/
theorem isSmoothRicciFlowOn_quotient
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ}
    (hg : ∀ t (γ : Γ) (x : M) (v w : TangentSpace I x),
      (g t).inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = (g t).inner x v w)
    (hrf : TauCeti.Manifold.IsSmoothRicciFlowOn g s) :
    TauCeti.Manifold.IsSmoothRicciFlowOn (fun t ↦ (g t).quotient (hg t)) s := by
  simp_rw [quotient_eq_descend]; exact isSmoothRicciFlowOn_descend _ _ _ hrf

end QuotientDescent

section LieQuotientDescent

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- Any group action on `G` by left translations preserves every `lieLeftInvariantMetric`. -/
theorem lieLeftInvariantMetric_smul_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {Γ : Type*} [Group Γ] [MulAction Γ G] {φ : Γ → G} (hsmul : ∀ (γ : Γ) (x : G), γ • x = φ γ * x)
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hb : IsInnerProductForm b)
    (γ : Γ) (x : G) (v w : TangentSpace I x) :
    (lieLeftInvariantMetric (I := I) b hb).inner (γ • x)
        (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) =
      (lieLeftInvariantMetric (I := I) b hb).inner x v w := by
  rw [hsmul γ x, show (γ • · : G → G) = (φ γ * ·) from funext (hsmul γ)]
  exact lieLeftInvariantMetric_inner_mfderiv_mul_left b hb (φ γ) x v w

/-- Any group action on `G` by left translations preserves every `lieMetricFamilyOn` whose
fallback metric `g₀` is invariant under the action. -/
theorem lieMetricFamilyOn_smul_invariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {Γ : Type*} [Group Γ] [MulAction Γ G] {φ : Γ → G}
    (hsmul : ∀ (γ : Γ) (x : G), γ • x = φ γ * x)
    (b : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (U : Set ℝ)
    (hb : ∀ t ∈ U, IsInnerProductForm (b t))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x))
    (hg₀ : ∀ (γ : Γ) (x : G) (v w : TangentSpace I x),
      g₀.inner (γ • x) (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) = g₀.inner x v w)
    (t : ℝ) (γ : Γ) (x : G) (v w : TangentSpace I x) :
    (lieMetricFamilyOn (I := I) b U hb g₀ t).inner (γ • x)
        (mfderiv I I (γ • ·) x v) (mfderiv I I (γ • ·) x w) =
      (lieMetricFamilyOn (I := I) b U hb g₀ t).inner x v w := by
  by_cases ht : t ∈ U
  · rw [lieMetricFamilyOn_of_mem (I := I) b U hb g₀ ht]
    exact lieLeftInvariantMetric_smul_invariant hsmul (b t) (hb t ht) γ x v w
  · rw [lieMetricFamilyOn_of_notMem (I := I) b U hb g₀ ht]
    exact hg₀ γ x v w

end LieQuotientDescent

/-! ### 3. Universal Diagonal Bilinear Forms and 4D Frame Transformations -/

section DiagonalAndFrames

variable {L : Type*} [AddCommGroup L] [Module ℝ L]

/-- Diagonal bilinear form `(u, v) ↦ ∑ i, w i * α.repr u i * α.repr v i` in a basis `α`. -/
def diagBasisBilin {ι : Type*} [Fintype ι] (α : Module.Basis ι ℝ L) (w : ι → ℝ) :
    LinearMap.BilinForm ℝ L :=
  LinearMap.mk₂ ℝ (fun u v ↦ ∑ i, w i * α.repr u i * α.repr v i)
    (fun _ _ _ ↦ by
      simp only [map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Definitional unfolding of `diagBasisBilin`. -/
theorem diagBasisBilin_def {ι : Type*} [Fintype ι] (α : Module.Basis ι ℝ L) (w : ι → ℝ) (u v : L) :
    diagBasisBilin α w u v = ∑ i, w i * α.repr u i * α.repr v i := rfl
/-- Symmetry of `diagBasisBilin`. -/
theorem diagBasisBilin_symm {ι : Type*} [Fintype ι] (α : Module.Basis ι ℝ L) (w : ι → ℝ)
    (u v : L) : diagBasisBilin α w u v = diagBasisBilin α w v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Evaluation of `diagBasisBilin α w` on basis vectors `α i` and `α j`. -/
@[simp, grind =] theorem diagBasisBilin_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Module.Basis ι ℝ L) (w : ι → ℝ) (i j : ι) :
    diagBasisBilin α w (α i) (α j) = if i = j then w i else 0 := by
  rw [diagBasisBilin_def, Finset.sum_eq_single i]
  · simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
  · intro k _ hki; simp [Basis.repr_self, Finsupp.single_apply, hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `diagBasisBilin α w` is an inner-product form iff every weight `w i` is strictly positive. -/
theorem isInnerProductForm_diagBasisBilin_iff {ι : Type*} [Fintype ι]
    (α : Module.Basis ι ℝ L) (w : ι → ℝ) :
    IsInnerProductForm (diagBasisBilin α w) ↔ ∀ i, 0 < w i := by
  classical
  refine ⟨fun h i ↦ ?_, fun hw ↦ ⟨fun u v ↦ diagBasisBilin_symm α w u v, fun u hu ↦ ?_⟩⟩
  · simpa only [diagBasisBilin_apply_basis, ↓reduceIte] using h.apply_self_pos (α.ne_zero i)
  · obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp fun h0 : α.repr u = 0 ↦
      hu (α.repr.injective (h0.trans (map_zero _).symm))
    rw [diagBasisBilin_def]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * α.repr u i * α.repr u i :=
      fun i _ ↦ by rw [mul_assoc]; exact mul_nonneg (hw i).le (mul_self_nonneg _)
    exact lt_of_lt_of_le
      (by rw [mul_assoc]; exact mul_pos (hw i₀) (mul_self_pos.mpr (by simpa using hi₀)))
      (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
/-- Positive weights give `IsInnerProductForm (diagBasisBilin α w)`. -/
theorem isInnerProductForm_diagBasisBilin {ι : Type*} [Fintype ι]
    (α : Module.Basis ι ℝ L) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    IsInnerProductForm (diagBasisBilin α w) := (isInnerProductForm_diagBasisBilin_iff α w).mpr hw

/-- Component (Gram) matrix `(b (α i) (α j))_{i, j}` of `b` in basis `α`. -/
def gramMatrix {n : ℕ} (b : LinearMap.BilinForm ℝ L) (α : Module.Basis (Fin n) ℝ L) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ b (α i) (α j)
/-- Definitional unfolding of `gramMatrix`. -/
theorem gramMatrix_def {n : ℕ} (b : LinearMap.BilinForm ℝ L) (α : Module.Basis (Fin n) ℝ L) :
    gramMatrix b α = Matrix.of fun i j ↦ b (α i) (α j) := rfl
/-- Entrywise evaluation of `gramMatrix`. -/
@[simp, grind =] theorem gramMatrix_apply {n : ℕ} (b : LinearMap.BilinForm ℝ L)
    (α : Module.Basis (Fin n) ℝ L) (i j : Fin n) : gramMatrix b α i j = b (α i) (α j) := rfl
/-- The Gram matrix of `diagBasisBilin α w` in `α` is `Matrix.diagonal w`. -/
@[simp] theorem gramMatrix_diagBasisBilin {n : ℕ} (α : Module.Basis (Fin n) ℝ L) (w : Fin n → ℝ) :
    gramMatrix (diagBasisBilin α w) α = Matrix.diagonal w := by
  ext i j; simp [Matrix.diagonal_apply]

/-- Linear frame transformation `Y_i = ∑ k, M i k • α k` for invertible `M`. -/
def frameTransform {n : ℕ} (α : Module.Basis (Fin n) ℝ L)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) : Module.Basis (Fin n) ℝ L :=
  α.map
    { toFun := Matrix.toLin α α Mᵀ, invFun := Matrix.toLin α α (M⁻¹)ᵀ
      left_inv := fun v ↦ by
        change ((Matrix.toLin α α (M⁻¹)ᵀ).comp (Matrix.toLin α α Mᵀ)) v = v
        rw [← Matrix.toLin_mul α α α, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv M hM,
          Matrix.transpose_one, Matrix.toLin_one, LinearMap.id_apply]
      right_inv := fun v ↦ by
        change ((Matrix.toLin α α Mᵀ).comp (Matrix.toLin α α (M⁻¹)ᵀ)) v = v
        rw [← Matrix.toLin_mul α α α, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul M hM,
          Matrix.transpose_one, Matrix.toLin_one, LinearMap.id_apply]
      map_add' := map_add _, map_smul' := map_smul _ }
/-- `frameTransform α M hM i` expands as `∑ k, M i k • α k`. -/
@[simp, grind =] theorem frameTransform_apply {n : ℕ} (α : Module.Basis (Fin n) ℝ L)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det) (i : Fin n) :
    frameTransform α M hM i = ∑ k, M i k • α k := by
  change Matrix.toLin α α Mᵀ (α i) = ∑ k, M i k • α k; rw [Matrix.toLin_self]; rfl
/-- Transforming a basis by `1` returns the original basis. -/
@[simp] theorem frameTransform_one {n : ℕ} (α : Module.Basis (Fin n) ℝ L) :
    frameTransform α (1 : Matrix (Fin n) (Fin n) ℝ) (by simp) = α := by
  ext i; simp [Matrix.one_apply]

/-- Relative transition formula `Y = frameTransform Y' (Λ * Λ'⁻¹) _`. -/
theorem frameTransform_frameTransform {n : ℕ} (X : Module.Basis (Fin n) ℝ L)
    (Λ Λ' : Matrix (Fin n) (Fin n) ℝ) (hΛ : IsUnit Λ.det) (hΛ' : IsUnit Λ'.det) :
    have hdet : IsUnit (Λ * Λ'⁻¹).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hΛ.mul hΛ'.ringInverse
    frameTransform X Λ hΛ = frameTransform (frameTransform X Λ' hΛ') (Λ * Λ'⁻¹) hdet ∧
      ∀ i, frameTransform X Λ hΛ i = ∑ k, (Λ * Λ'⁻¹) i k • frameTransform X Λ' hΛ' k := by
  have hdet : IsUnit (Λ * Λ'⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hΛ.mul hΛ'.ringInverse
  have hvec : ∀ i, frameTransform X Λ hΛ i =
      ∑ k, (Λ * Λ'⁻¹) i k • frameTransform X Λ' hΛ' k := fun i ↦ by
    simp only [frameTransform_apply]
    rw [show ∑ k, (Λ * Λ'⁻¹) i k • ∑ m, Λ' k m • X m =
        ∑ m, (∑ k, (Λ * Λ'⁻¹) i k * Λ' k m) • X m by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change _ = (((Λ * Λ'⁻¹) * Λ') i m) • X m
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Λ' hΛ', Matrix.mul_one]
  refine ⟨?_, hvec⟩
  ext i; exact (hvec i).trans (frameTransform_apply _ _ hdet i).symm

/-- **Gram matrix transformation law** (`ḡ_α = A ḡ_β Aᵀ`). -/
theorem gramMatrix_frameTransform {n : ℕ} (b : LinearMap.BilinForm ℝ L)
    (α β : Module.Basis (Fin n) ℝ L) (A : Matrix (Fin n) (Fin n) ℝ)
    (hα : ∀ i, α i = ∑ k, A i k • β k) : gramMatrix b α = A * gramMatrix b β * Aᵀ := by
  ext i j; rw [gramMatrix_apply, hα i, hα j]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, gramMatrix_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Specialization of `gramMatrix_frameTransform` to `α = frameTransform β A hA`. -/
@[simp] theorem gramMatrix_frameTransform_self {n : ℕ} (b : LinearMap.BilinForm ℝ L)
    (β : Module.Basis (Fin n) ℝ L) (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    gramMatrix b (frameTransform β A hA) = A * gramMatrix b β * Aᵀ :=
  gramMatrix_frameTransform b (frameTransform β A hA) β A (frameTransform_apply β A hA)

section FiniteDim

variable [FiniteDimensional ℝ L]

/-- General Gram-matrix formula for `lieBilinDiffNormSq b1 (diagBasisBilin α w) _`. -/
theorem lieBilinDiffNormSq_eq_sum_gramMatrix {n : ℕ}
    (b1 : LinearMap.BilinForm ℝ L) (α : Module.Basis (Fin n) ℝ L)
    (w : Fin n → ℝ) (hb : IsInnerProductForm (diagBasisBilin α w)) :
    lieBilinDiffNormSq b1 (diagBasisBilin α w) hb =
      ∑ i : Fin n, ∑ j : Fin n,
        (gramMatrix b1 α i j - if i = j then w i else 0) ^ 2 / (w i * w j) := by
  have hw : ∀ i, 0 < w i := (isInnerProductForm_diagBasisBilin_iff α w).mp hb
  let e : Fin n → L := fun i ↦ (Real.sqrt (w i))⁻¹ • α i
  have he_orth (i j : Fin n) : diagBasisBilin α w (e i) (e j) = if i = j then 1 else 0 := by
    simp only [e, map_smul, LinearMap.smul_apply, smul_eq_mul, diagBasisBilin_apply_basis]
    split_ifs with hij
    · subst hij
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hw i).le, inv_mul_cancel₀ (hw i).ne']
    · ring
  have he_span : ⊤ ≤ Submodule.span ℝ (Set.range e) := fun u _ ↦ by
    rw [← α.sum_repr u]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [show α i = Real.sqrt (w i) • e i by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hw i)), one_smul],
      smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [lieBilinDiffNormSq_eq_sum b1 (diagBasisBilin α w) hb e he_orth he_span]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [e, map_smul, LinearMap.smul_apply, smul_eq_mul, gramMatrix_apply,
    diagBasisBilin_apply_basis]
  rw [show (Real.sqrt (w j))⁻¹ * ((Real.sqrt (w i))⁻¹ * b1 (α i) (α j)) -
      (Real.sqrt (w j))⁻¹ * ((Real.sqrt (w i))⁻¹ * if i = j then w i else 0) =
      (Real.sqrt (w i))⁻¹ * (Real.sqrt (w j))⁻¹ *
        (b1 (α i) (α j) - if i = j then w i else 0) by ring,
    mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (hw i).le, Real.sq_sqrt (hw j).le, ← mul_inv,
    div_eq_mul_inv, mul_comm]

/-- Four-dimensional diagonal difference formula in a common frame `α`. -/
theorem lieBilinDiffNormSq_diagBasisBilin_four
    (α : Module.Basis (Fin 4) ℝ L) (A B C D A1 B1 C1 D1 : ℝ)
    (hb : IsInnerProductForm (diagBasisBilin α ![A, B, C, D])) :
    lieBilinDiffNormSq (diagBasisBilin α ![A1, B1, C1, D1]) (diagBasisBilin α ![A, B, C, D]) hb =
      ((A - A1) / A) ^ 2 + ((B - B1) / B) ^ 2 + ((C - C1) / C) ^ 2 + ((D - D1) / D) ^ 2 := by
  rw [lieBilinDiffNormSq_eq_sum_gramMatrix]
  have hdiag (i : Fin 4) : ∑ j : Fin 4,
      (gramMatrix (diagBasisBilin α ![A1, B1, C1, D1]) α i j -
        if i = j then (![A, B, C, D] : Fin 4 → ℝ) i else 0) ^ 2 /
      ((![A, B, C, D] : Fin 4 → ℝ) i * (![A, B, C, D] : Fin 4 → ℝ) j) =
      ((![A, B, C, D] i - ![A1, B1, C1, D1] i) / ![A, B, C, D] i) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp only [gramMatrix_diagBasisBilin, Matrix.diagonal_apply, ↓reduceIte, div_pow, ← sq]
      congr 1; ring
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag]; rw [Fin.sum_univ_four]; simp [add_assoc]

/-- Four-dimensional relative-frame difference formula via `M * diagonal ![A1, B1, C1, D1] * Mᵀ`. -/
theorem lieBilinDiffNormSq_frameTransform_four
    (α β : Module.Basis (Fin 4) ℝ L) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hα : ∀ i, α i = ∑ k, M i k • β k)
    (A B C D A1 B1 C1 D1 : ℝ) (hb : IsInnerProductForm (diagBasisBilin α ![A, B, C, D])) :
    let G1 := M * Matrix.diagonal ![A1, B1, C1, D1] * Mᵀ
    let w : Fin 4 → ℝ := ![A, B, C, D]
    lieBilinDiffNormSq (diagBasisBilin β ![A1, B1, C1, D1]) (diagBasisBilin α ![A, B, C, D]) hb =
      ∑ i : Fin 4, ∑ j : Fin 4, (G1 i j - if i = j then w i else 0) ^ 2 / (w i * w j) := by
  dsimp only
  rw [lieBilinDiffNormSq_eq_sum_gramMatrix,
    gramMatrix_frameTransform (diagBasisBilin β ![A1, B1, C1, D1]) α β M hα,
    gramMatrix_diagBasisBilin]

end FiniteDim

end DiagonalAndFrames

/-! ### 4. Universal Square-Root-Free Koszul Ricci Formula and Diagonal Ricci ODEs -/

section KoszulRicciAndFlows

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Koszul connection coefficients `(w_k c_{ijk} - w_i c_{jki} + w_j c_{kij}) / (2 w_k)`. -/
def koszulChristoffel {ι : Type*} (c : ι → ι → ι → ℝ) (w : ι → ℝ) (i j k : ι) : ℝ :=
  (w k * c i j k - w i * c j k i + w j * c k i j) / (2 * w k)
/-- Definitional unfolding of `koszulChristoffel`. -/
theorem koszulChristoffel_def {ι : Type*} (c : ι → ι → ι → ℝ) (w : ι → ℝ) (i j k : ι) :
    koszulChristoffel c w i j k = (w k * c i j k - w i * c j k i + w j * c k i j) / (2 * w k) :=
  rfl

/-- **Lie-automorphism transport of a frame** preserving structure constants `c`. -/
def frameTransform_lieEquiv {n : ℕ} (α : Module.Basis (Fin n) ℝ L)
    (c : Fin n → Fin n → Fin n → ℝ) (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k, c i j k • α k)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (hpres : ∀ i j, ⁅∑ p, M i p • α p, ∑ q, M j q • α q⁆ = ∑ k, c i j k • (∑ r, M k r • α r)) :
    L ≃ₗ⁅ℝ⁆ L :=
  let e_lin : L ≃ₗ[ℝ] L := α.equiv (frameTransform α M hM) (Equiv.refl (Fin n))
  have he_basis (i : Fin n) : e_lin (α i) = ∑ p, M i p • α p := by simp [e_lin, Basis.equiv_apply]
  { e_lin with
    map_lie' := fun {x y} ↦ by
      let φ : L →ₗ[ℝ] L := e_lin.toLinearMap
      have hbasis (i j : Fin n) : φ ⁅α i, α j⁆ = ⁅φ (α i), φ (α j)⁆ := by
        rw [hbr i j, map_sum]
        simp only [map_smul, φ, LinearEquiv.coe_coe, he_basis]
        exact (hpres i j).symm
      have hright (i : Fin n) (z : L) : φ ⁅α i, z⁆ = ⁅φ (α i), φ z⁆ := by
        rw [← α.sum_repr z, lie_sum, map_sum, map_sum, lie_sum]
        refine Finset.sum_congr rfl fun (j : Fin n) _ ↦ ?_
        rw [lie_smul, map_smul, map_smul, lie_smul, hbasis i j]
      have hboth (w z : L) : φ ⁅w, z⁆ = ⁅φ w, φ z⁆ := by
        rw [← α.sum_repr w, sum_lie, map_sum, map_sum, sum_lie]
        refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
        rw [smul_lie, map_smul, map_smul, smul_lie, hright i z]
      exact hboth x y }

/-- `frameTransform_lieEquiv` maps `α i` to `frameTransform α M hM i`. -/
@[simp] theorem frameTransform_lieEquiv_apply_basis {n : ℕ} (α : Module.Basis (Fin n) ℝ L)
    (c : Fin n → Fin n → Fin n → ℝ) (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k, c i j k • α k)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (hpres : ∀ i j, ⁅∑ p, M i p • α p, ∑ q, M j q • α q⁆ = ∑ k, c i j k • (∑ r, M k r • α r))
    (i : Fin n) :
    frameTransform_lieEquiv α c hbr M hM hpres (α i) = frameTransform α M hM i := by
  change α.equiv (frameTransform α M hM) (Equiv.refl (Fin n)) (α i) = _; simp [Basis.equiv_apply]

/-- When `M` preserves `c`, `frameTransform α M hM` has the exact same structure constants `c`. -/
theorem frameTransform_lie_bracket {n : ℕ} (α : Module.Basis (Fin n) ℝ L)
    (c : Fin n → Fin n → Fin n → ℝ) (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k, c i j k • α k)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (hpres : ∀ i j, ⁅∑ p, M i p • α p, ∑ q, M j q • α q⁆ = ∑ k, c i j k • (∑ r, M k r • α r))
    (i j : Fin n) :
    ⁅frameTransform α M hM i, frameTransform α M hM j⁆ =
      ∑ k, c i j k • frameTransform α M hM k := by
  let φ := frameTransform_lieEquiv α c hbr M hM hpres
  rw [← frameTransform_lieEquiv_apply_basis α c hbr M hM hpres i,
    ← frameTransform_lieEquiv_apply_basis α c hbr M hM hpres j, ← φ.map_lie, hbr i j, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (φ.toLinearEquiv.map_smul _ _).trans
    (congrArg (c i j k • ·) (frameTransform_lieEquiv_apply_basis α c hbr M hM hpres k))

section FiniteDimLie

variable [FiniteDimensional ℝ L]

/-- The locus `𝒟_α` of inner-product forms `b` with `b` and `ricciOfForm b hb` diagonal in `α`. -/
def IsRicciDiagonalInFrame {ι : Type*}
    (α : Module.Basis ι ℝ L) (b : LinearMap.BilinForm ℝ L) (hb : IsInnerProductForm b) : Prop :=
  ∀ i j, i ≠ j → b (α i) (α j) = 0 ∧ LieAlgebra.ricciOfForm b hb (α i) (α j) = 0
/-- Definitional characterization of `IsRicciDiagonalInFrame`. -/
@[simp, grind =] theorem isRicciDiagonalInFrame_iff {ι : Type*}
    (α : Module.Basis ι ℝ L) (b : LinearMap.BilinForm ℝ L) (hb : IsInnerProductForm b) :
    IsRicciDiagonalInFrame α b hb ↔
      ∀ i j, i ≠ j → b (α i) (α j) = 0 ∧ LieAlgebra.ricciOfForm b hb (α i) (α j) = 0 := Iff.rfl
/-- For `diagBasisBilin α w`, `IsRicciDiagonalInFrame` reduces to off-diagonal Ricci vanishing. -/
theorem isRicciDiagonalInFrame_diagBasisBilin_iff {ι : Type*} [Fintype ι]
    (α : Module.Basis ι ℝ L) (w : ι → ℝ) (hb : IsInnerProductForm (diagBasisBilin α w)) :
    IsRicciDiagonalInFrame α (diagBasisBilin α w) hb ↔
      ∀ i j, i ≠ j → LieAlgebra.ricciOfForm (diagBasisBilin α w) hb (α i) (α j) = 0 := by
  classical exact ⟨fun h i j hij ↦ (h i j hij).2, fun h i j hij ↦ ⟨by simp [hij], h i j hij⟩⟩

private theorem metricLeviCivita_diagBasisBilin
    {ι : Type*} [Fintype ι] (α : Module.Basis ι ℝ L) (c : ι → ι → ι → ℝ)
    (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k, c i j k • α k) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hb : IsInnerProductForm (diagBasisBilin α w)) (i j : ι) :
    let g := diagBasisBilin α w
    LieAlgebra.metricLeviCivita
        (LieAlgebra.toWithMetricForm g hb (α i)) (LieAlgebra.toWithMetricForm g hb (α j)) =
      ∑ k : ι, koszulChristoffel c w i j k • LieAlgebra.toWithMetricForm g hb (α k) := by
  classical
  dsimp only
  let g := diagBasisBilin α w
  let W := LieAlgebra.WithMetricForm L g hb
  let e : ι → W := fun k ↦ LieAlgebra.toWithMetricForm g hb (α k)
  symm; rw [LieAlgebra.eq_metricLeviCivita_iff]
  have hbasis (r : ι) : 2 * ⟪∑ k : ι, koszulChristoffel c w i j k • e k, e r⟫ =
      ⟪⁅e i, e j⁆, e r⟫ - ⟪⁅e j, e r⁆, e i⟫ + ⟪⁅e r, e i⁆, e j⟫ := by
    have hinner_sum (f : ι → ℝ) (s : ι) : ⟪∑ k : ι, f k • e k, e s⟫ = f s * w s := by
      rw [sum_inner, Finset.sum_eq_single s]
      · rw [real_inner_smul_left]; dsimp only [e, g]
        rw [LieAlgebra.withMetricForm_inner, diagBasisBilin_apply_basis]; simp
      · intro k _ hks; rw [real_inner_smul_left]; dsimp only [e, g]
        rw [LieAlgebra.withMetricForm_inner, diagBasisBilin_apply_basis]; simp [hks]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hlie (a b : ι) : ⁅e a, e b⁆ = ∑ k : ι, c a b k • e k := by
      change LieAlgebra.toWithMetricForm g hb ⁅α a, α b⁆ = _
      rw [hbr a b]; exact map_sum (LieAlgebra.withMetricFormEquiv g hb).symm.toLinearMap _ _
    rw [hinner_sum (koszulChristoffel c w i j) r, hlie i j, hlie j r, hlie r i,
      hinner_sum (c i j) r, hinner_sum (c j r) i, hinner_sum (c r i) j, koszulChristoffel_def]
    have hwr : w r ≠ 0 := (hw r).ne'; field_simp [hwr]
  intro Z
  let αW : Module.Basis ι ℝ W := α.map (LieAlgebra.withMetricFormEquiv g hb).symm.toLinearEquiv
  have hαW (s : ι) : αW s = e s := by simp [αW, e]
  have hZ (f : W →ₗ[ℝ] ℝ) : f Z = ∑ r : ι, αW.repr Z r * f (e r) := by
    conv_lhs => rw [← αW.sum_repr Z]
    simp only [map_sum, map_smul, smul_eq_mul, hαW]
  let toDualW (v : W) : W →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ⟪v, z⟫
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ inner_smul_right _ _ _ }
  let f1 : W →ₗ[ℝ] ℝ := toDualW (∑ k : ι, koszulChristoffel c w i j k • e k)
  let f2 : W →ₗ[ℝ] ℝ := toDualW ⁅e i, e j⁆
  let f3 : W →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ⟪⁅e j, z⁆, e i⟫
      map_add' := fun _ _ ↦ by rw [lie_add, inner_add_left]
      map_smul' := fun _ _ ↦ by
        rw [lie_smul, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_eq_mul] }
  let f4 : W →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ⟪⁅z, e i⁆, e j⟫
      map_add' := fun _ _ ↦ by rw [add_lie, inner_add_left]
      map_smul' := fun _ _ ↦ by
        rw [smul_lie, inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, smul_eq_mul] }
  change 2 * f1 Z = f2 Z - f3 Z + f4 Z
  rw [hZ f1, hZ f2, hZ f3, hZ f4, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hb : 2 * f1 (e r) = f2 (e r) - f3 (e r) + f4 (e r) := by
    simpa [f1, f2, f3, f4, toDualW] using hbasis r
  linear_combination αW.repr Z r * hb

/-- **Universal square-root-free Koszul Ricci formula** for `diagBasisBilin α w`. -/
theorem ricciOfForm_diagBasisBilin_apply
    {ι : Type*} [Fintype ι] (α : Module.Basis ι ℝ L) (c : ι → ι → ι → ℝ)
    (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k, c i j k • α k) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (a b : ι) :
    LieAlgebra.ricciOfForm (diagBasisBilin α w) (isInnerProductForm_diagBasisBilin α hw)
        (α a) (α b) =
      ∑ m : ι, ∑ p : ι,
        (koszulChristoffel c w a b p * koszulChristoffel c w m p m -
          koszulChristoffel c w m b p * koszulChristoffel c w a p m -
          c m a p * koszulChristoffel c w p b m) := by
  classical
  let g := diagBasisBilin α w
  let hb := isInnerProductForm_diagBasisBilin α hw
  let W := LieAlgebra.WithMetricForm L g hb
  let αW : Module.Basis ι ℝ W := α.map (LieAlgebra.withMetricFormEquiv g hb).symm.toLinearEquiv
  have hlc (i j : ι) : LieAlgebra.metricLeviCivita (αW i) (αW j) =
      ∑ k : ι, koszulChristoffel c w i j k • αW k :=
    metricLeviCivita_diagBasisBilin α c hbr hw hb i j
  have hlieW (i j : ι) : ⁅αW i, αW j⁆ = ∑ k : ι, c i j k • αW k := by
    change LieAlgebra.toWithMetricForm g hb ⁅α i, α j⁆ = _
    rw [hbr i j]; exact map_sum (LieAlgebra.withMetricFormEquiv g hb).symm.toLinearMap _ _
  have hlc_sum_right (i : ι) (f : ι → ℝ) :
      LieAlgebra.metricLeviCivita (αW i) (∑ p : ι, f p • αW p) =
        ∑ p : ι, f p • LieAlgebra.metricLeviCivita (αW i) (αW p) := by
    have hs : ∀ s : Finset ι, LieAlgebra.metricLeviCivita (αW i) (∑ p ∈ s, f p • αW p) =
        ∑ p ∈ s, f p • LieAlgebra.metricLeviCivita (αW i) (αW p) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert p₀ s hp₀ ih =>
        rw [Finset.sum_insert hp₀, LieAlgebra.metricLeviCivita_add_right,
          LieAlgebra.metricLeviCivita_smul_right, ih, Finset.sum_insert hp₀]
    exact hs Finset.univ
  have hlc_sum_left (f : ι → ℝ) (j : ι) :
      LieAlgebra.metricLeviCivita (∑ p : ι, f p • αW p) (αW j) =
        ∑ p : ι, f p • LieAlgebra.metricLeviCivita (αW p) (αW j) := by
    have hs : ∀ s : Finset ι, LieAlgebra.metricLeviCivita (∑ p ∈ s, f p • αW p) (αW j) =
        ∑ p ∈ s, f p • LieAlgebra.metricLeviCivita (αW p) (αW j) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert p₀ s hp₀ ih =>
        rw [Finset.sum_insert hp₀, LieAlgebra.metricLeviCivita_add_left,
          LieAlgebra.metricLeviCivita_smul_left, ih, Finset.sum_insert hp₀]
    exact hs Finset.univ
  have htr (F : W →ₗ[ℝ] W) : LinearMap.trace ℝ W F = ∑ m : ι, αW.repr (F (αW m)) m := by
    rw [LinearMap.trace_eq_matrix_trace ℝ αW]; simp [Matrix.trace, LinearMap.toMatrix_apply]
  rw [LieAlgebra.ricciOfForm_apply, LieAlgebra.metricRicci_def, htr]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let coord : W →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ αW.repr v m
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by simp }
  have hcoord (q : ι) : coord (αW q) = if q = m then 1 else 0 := by
    simp [coord, Basis.repr_self, Finsupp.single_apply, eq_comm]
  change coord (LieAlgebra.metricCurvature (αW m) (αW a) (αW b)) = _
  rw [LieAlgebra.metricCurvature_def, hlc a b, hlc m b, hlieW m a,
    hlc_sum_right m, hlc_sum_right a, hlc_sum_left (c m a) b]; simp_rw [hlc]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, hcoord, Finset.sum_sub_distrib]
  refine congrArg₂ (fun x y : ℝ ↦ x - y) (congrArg₂ (fun x y : ℝ ↦ x - y) ?_ ?_) ?_ <;>
    (refine Finset.sum_congr rfl fun p _ ↦ ?_
     rw [Finset.sum_eq_single m]
     · simp
     · intro q _ hqm; simp [hqm]
     · intro hm; exact absurd (Finset.mem_univ m) hm)

/-- **Diagonal Ricci flow ODE characterization** for `t ↦ diagBasisBilin α (w t)`. -/
theorem isMetricFlowOn_ricci_diagBasisBilin_iff
    {ι : Type*} [Fintype ι] (α : Module.Basis ι ℝ L)
    (w : ℝ → ι → ℝ) (s : Set ℝ) (hw : ∀ t ∈ s, ∀ i, 0 < w t i) :
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin α (w t)) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin α (hw t ht)) ↔
      ∀ t (ht : t ∈ s),
        (∀ i j, i ≠ j →
          LieAlgebra.ricciOfForm (diagBasisBilin α (w t))
            (isInnerProductForm_diagBasisBilin α (hw t ht)) (α i) (α j) = 0) ∧
        (∀ i, HasDerivAt (fun τ ↦ w τ i)
          (-2 * LieAlgebra.ricciOfForm (diagBasisBilin α (w t))
            (isInnerProductForm_diagBasisBilin α (hw t ht)) (α i) (α i)) t) := by
  classical
  refine ⟨fun hflow t ht ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, fun hrhs t ht u v ↦ ?_⟩
  · have hd := hflow t ht (α i) (α j)
    rw [show (fun τ ↦ diagBasisBilin α (w τ) (α i) (α j)) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ by simp [hij]] at hd
    have heq := hd.unique (hasDerivAt_const t (0 : ℝ))
    simp only [LinearMap.smul_apply, smul_eq_mul] at heq; linarith
  · simpa only [diagBasisBilin_apply_basis, ↓reduceIte, LinearMap.smul_apply, smul_eq_mul] using
      hflow t ht (α i) (α i)
  · obtain ⟨hoff, hdiag⟩ := hrhs t ht
    rw [show (fun τ ↦ diagBasisBilin α (w τ) u v) =
        fun τ ↦ ∑ i : ι, w τ i * (α.repr u i * α.repr v i) from
      funext fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _]
    refine (HasDerivAt.fun_sum fun i _ ↦
      (hdiag i).mul_const (α.repr u i * α.repr v i)).congr_deriv ?_
    let R := LieAlgebra.ricciOfForm (diagBasisBilin α (w t))
      (isInnerProductForm_diagBasisBilin α (hw t ht))
    change ∑ i : ι, (-2 * R (α i) (α i)) * (α.repr u i * α.repr v i) = ((-2 : ℝ) • R) u v
    simp only [LinearMap.smul_apply, smul_eq_mul]
    conv_rhs => rw [← α.sum_repr u, ← α.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]; · ring
    · intro j _ hji; rw [hoff j i hji]; ring
    · intro hi; exact absurd (Finset.mem_univ i) hi

end FiniteDimLie

end KoszulRicciAndFlows

end Papers.arxiv_1501_00793

end
