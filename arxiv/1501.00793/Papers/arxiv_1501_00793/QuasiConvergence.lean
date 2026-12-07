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

public import PaperLib.Geometry.GeometricFlowsMinMax.RicciFlowVolume

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Quasi-Convergence of Evolving Metrics and Normalized Ricci Flow on Closed Manifolds

Geometric foundations for Section 1 of Songbo Hou, *Quasi-convergence of the Ricci flow on
locally homogeneous closed 4-manifolds* (`arXiv:1501.00793v2`), proved with standard Lean
axioms: pointwise Frobenius metric difference norm `|g₁ - g₂|_{g₂}`, Knopf's quasi-convergence
equivalence relation `QuasiConvergesTo`, average scalar curvature `r`, the normalized Ricci flow
equation `∂_t g = -2 Ric + (2 r / n) g`, and volume constancy along normalized Ricci flow on
closed manifolds.

## Main declarations

* `Papers.«arxiv-1501.00793».metricDiffNormSq`, `Papers.«arxiv-1501.00793».metricDiffNorm`,
  `Papers.«arxiv-1501.00793».metricDiffNormSq_eq_sum`
* `Papers.«arxiv-1501.00793».QuasiConvergesTo`, `Papers.«arxiv-1501.00793».quasiConvergesClass`,
  `Papers.«arxiv-1501.00793».quasiConvergesTo_iff_eventually_lt`,
  `Papers.«arxiv-1501.00793».quasiConvergesTo_iff_sq_eventually_lt`,
  `Papers.«arxiv-1501.00793».equivalence_quasiConvergesTo`
* `Papers.«arxiv-1501.00793».avgScalarCurvature`,
  `Papers.«arxiv-1501.00793».IsSmoothNormalizedRicciFlowOn`,
  `Papers.«arxiv-1501.00793».IsSmoothNormalizedRicciFlowOn.hasDerivAt_metricTotalVolume`,
  `Papers.«arxiv-1501.00793».IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq`

## Source correspondence

* `main.tex`, Section 1 (lines 88–115):
  Eq. (1) (`TauCeti.Manifold.IsSmoothRicciFlowOn`), Eq. (2) (`avgScalarCurvature`,
  `IsSmoothNormalizedRicciFlowOn`, `metricTotalVolume_eq`), and Definition 1.1 (`metricDiffNorm`,
  `QuasiConvergesTo`, `quasiConvergesClass`, `equivalence_quasiConvergesTo`).

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### 1. Pointwise Metric Difference Norm and Quasi-Convergence -/

section QuasiConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Squared pointwise Frobenius norm `|g₁ - g₂|²_{g₂}` at `x : M`. -/
def metricDiffNormSq (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  TauCeti.Manifold.bilinTensorNormSq I M (g₁.inner x - g₂.inner x)

/-- Definitional unfolding of `metricDiffNormSq`. -/
theorem metricDiffNormSq_def
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricDiffNormSq (I := I) g₁ g₂ x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
      TauCeti.Manifold.bilinTensorNormSq I M (g₁.inner x - g₂.inner x) := by rfl

/-- Nonnegativity of `metricDiffNormSq`. -/
theorem metricDiffNormSq_nonneg
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricDiffNormSq (I := I) g₁ g₂ x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  exact TauCeti.Manifold.bilinTensorNormSq_nonneg I M (g₁.inner x - g₂.inner x)

/-- `metricDiffNormSq` of a metric with itself vanishes identically. -/
@[simp] theorem metricDiffNormSq_self
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricDiffNormSq (I := I) g g x = 0 := by
  rw [metricDiffNormSq_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [TauCeti.Manifold.bilinTensorNormSq_def,
    TauCeti.Manifold.bilinTensorInner_eq_sum I M (stdOrthonormalBasis ℝ (TangentSpace I x))]; simp

/-- Expansion of `metricDiffNormSq g₁ g₂ x` in any `g₂.inner x`-orthonormal spanning family. -/
theorem metricDiffNormSq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : ι → TangentSpace I x) (hb : ∀ i j, g₂.inner x (b i) (b j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range b)) :
    metricDiffNormSq (I := I) g₁ g₂ x =
      ∑ i, ∑ j, (g₁.inner x (b i) (b j) - g₂.inner x (b i) (b j)) ^ 2 := by
  rw [metricDiffNormSq_def]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  let bg : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (orthonormal_iff_ite.mpr hb) hspan
  rw [TauCeti.Manifold.bilinTensorNormSq_def, TauCeti.Manifold.bilinTensorInner_eq_sum I M bg]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hbi : bg i = b i := by simp [bg, OrthonormalBasis.coe_mk]
  have hbj : bg j = b j := by simp [bg, OrthonormalBasis.coe_mk]
  rw [hbi, hbj]; simp only [sub_apply]; ring

/-- Pointwise Frobenius norm `|g₁ - g₂|_{g₂}` at `x : M`. -/
def metricDiffNorm (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : ℝ := Real.sqrt (metricDiffNormSq (I := I) g₁ g₂ x)
/-- Definitional unfolding of `metricDiffNorm`. -/
theorem metricDiffNorm_def (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : metricDiffNorm (I := I) g₁ g₂ x = Real.sqrt (metricDiffNormSq (I := I) g₁ g₂ x) := by
  rfl
/-- Nonnegativity of `metricDiffNorm`. -/
theorem metricDiffNorm_nonneg
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricDiffNorm (I := I) g₁ g₂ x := Real.sqrt_nonneg _
/-- Squaring `metricDiffNorm` recovers `metricDiffNormSq`. -/
@[simp] theorem metricDiffNorm_sq
    (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricDiffNorm (I := I) g₁ g₂ x ^ 2 = metricDiffNormSq (I := I) g₁ g₂ x :=
  Real.sq_sqrt (metricDiffNormSq_nonneg g₁ g₂ x)
/-- `metricDiffNorm` of a metric with itself vanishes identically. -/
@[simp] theorem metricDiffNorm_self
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricDiffNorm (I := I) g g x = 0 := by simp [metricDiffNorm_def]

/-- An evolving Riemannian metric `g` **quasi-converges** to `h` (`g ∈ [h]`). -/
def QuasiConvergesTo
    (g h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ,
    BddAbove {r : ℝ | ∃ (x : M) (t : ℝ), t₀ ≤ t ∧ r = metricDiffNorm (I := I) (g t) (h t) x} ∧
    sSup {r : ℝ | ∃ (x : M) (t : ℝ), t₀ ≤ t ∧ r = metricDiffNorm (I := I) (g t) (h t) x} < ε

/-- The quasi-convergence equivalence class `[h] = {g | QuasiConvergesTo g h}`. -/
def quasiConvergesClass (h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    Set (ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :=
  {g | QuasiConvergesTo (I := I) g h}
/-- Definitional characterization of `QuasiConvergesTo`. -/
theorem quasiConvergesTo_iff
    (g h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    QuasiConvergesTo (I := I) g h ↔ ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ,
      BddAbove {r : ℝ | ∃ (x : M) (t : ℝ), t₀ ≤ t ∧ r = metricDiffNorm (I := I) (g t) (h t) x} ∧
      sSup {r : ℝ | ∃ (x : M) (t : ℝ), t₀ ≤ t ∧ r = metricDiffNorm (I := I) (g t) (h t) x} < ε :=
  Iff.rfl
/-- Membership in `quasiConvergesClass h` is `QuasiConvergesTo g h`. -/
@[simp, grind =] theorem mem_quasiConvergesClass_iff
    (g h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    g ∈ quasiConvergesClass (I := I) h ↔ QuasiConvergesTo (I := I) g h := Iff.rfl

/-- Uniform eventual pointwise characterization of `QuasiConvergesTo`. -/
theorem quasiConvergesTo_iff_eventually_lt
    (g h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    QuasiConvergesTo (I := I) g h ↔
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ x : M,
        metricDiffNorm (I := I) (g t) (h t) x < ε := by
  refine ⟨fun hqc ε hε ↦ ?_, fun hev ε hε ↦ ?_⟩
  · obtain ⟨t₀, hbdd, hsup⟩ := hqc ε hε
    exact ⟨t₀, fun t ht x ↦ (le_csSup hbdd ⟨x, t, ht, rfl⟩).trans_lt hsup⟩
  · by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM; obtain ⟨t₀, ht₀⟩ := hev (ε / 2) (half_pos hε)
      let S : Set ℝ :=
        {r : ℝ | ∃ (x : M) (t : ℝ), t₀ ≤ t ∧ r = metricDiffNorm (I := I) (g t) (h t) x}
      have hbdd : BddAbove S := ⟨ε / 2, fun r ⟨x, t, ht, hr⟩ ↦ hr ▸ (ht₀ t ht x).le⟩
      have hne : S.Nonempty := ⟨metricDiffNorm (I := I) (g t₀) (h t₀) x₀, x₀, t₀, le_rfl, rfl⟩
      exact ⟨t₀, hbdd,
        (csSup_le hne fun r ⟨x, t, ht, hr⟩ ↦ hr ▸ (ht₀ t ht x).le).trans_lt (half_lt_self hε)⟩
    · have _ : IsEmpty M := not_nonempty_iff.mp hM
      have hempty : {r : ℝ | ∃ (x : M) (t : ℝ),
          (0 : ℝ) ≤ t ∧ r = metricDiffNorm (I := I) (g t) (h t) x} = ∅ := by ext; simp
      exact ⟨0, hempty ▸ bddAbove_empty, by rw [hempty, Real.sSup_empty]; exact hε⟩

/-- Squared-norm uniform eventual pointwise characterization of `QuasiConvergesTo`. -/
theorem quasiConvergesTo_iff_sq_eventually_lt
    (g h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    QuasiConvergesTo (I := I) g h ↔
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ x : M,
        metricDiffNormSq (I := I) (g t) (h t) x < ε := by
  rw [quasiConvergesTo_iff_eventually_lt]; refine ⟨fun hqc ε hε ↦ ?_, fun hsq ε hε ↦ ?_⟩
  · obtain ⟨t₀, ht₀⟩ := hqc (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨t₀, fun t ht x ↦ ?_⟩
    have hpow := pow_lt_pow_left₀ (ht₀ t ht x) (metricDiffNorm_nonneg (g t) (h t) x) two_ne_zero
    rwa [metricDiffNorm_sq, Real.sq_sqrt hε.le] at hpow
  · obtain ⟨t₀, ht₀⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε); refine ⟨t₀, fun t ht x ↦ ?_⟩
    rw [metricDiffNorm_def, ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (metricDiffNormSq_nonneg (g t) (h t) x) (ht₀ t ht x)

/-- `QuasiConvergesTo` depends only on eventual behavior at `atTop`. -/
theorem quasiConvergesTo_congr_atTop
    {g₁ g₁' g₂ g₂' : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg₁ : ∀ᶠ t in atTop, g₁ t = g₁' t) (hg₂ : ∀ᶠ t in atTop, g₂ t = g₂' t) :
    QuasiConvergesTo (I := I) g₁ g₂ ↔ QuasiConvergesTo (I := I) g₁' g₂' := by
  rw [eventually_atTop] at hg₁ hg₂; obtain ⟨T₁, hT₁⟩ := hg₁; obtain ⟨T₂, hT₂⟩ := hg₂
  rw [quasiConvergesTo_iff_sq_eventually_lt, quasiConvergesTo_iff_sq_eventually_lt]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩ <;> obtain ⟨t₀, ht₀⟩ := h ε hε <;>
    refine ⟨max t₀ (max T₁ T₂), fun t ht x ↦ ?_⟩
  · rw [← hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht),
      ← hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)]
    exact ht₀ t (le_trans (le_max_left _ _) ht) x
  · rw [hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht),
      hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)]
    exact ht₀ t (le_trans (le_max_left _ _) ht) x

private theorem metricDiffNormSq_symm_and_trans_le
    (g₀ g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (hle : metricDiffNormSq (I := I) g₁ g₂ x ≤ 1 / 4) :
    metricDiffNormSq (I := I) g₂ g₁ x ≤ 4 * metricDiffNormSq (I := I) g₁ g₂ x ∧
      metricDiffNormSq (I := I) g₀ g₂ x ≤
        (9 / 2) * metricDiffNormSq (I := I) g₀ g₁ x + 2 * metricDiffNormSq (I := I) g₁ g₂ x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g₂.toRiemannianMetric⟩
  let V := TangentSpace I x
  let T : V →ₗ[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toLinearEquiv.toLinearMap.comp (g₁.inner x).toLinearMap
  have hT_inner (u v : V) : ⟪T u, v⟫ = g₁.inner x u v :=
    InnerProductSpace.toDual_symm_apply.trans rfl
  have hTsymm : T.IsSymmetric := fun u v ↦ by
    rw [hT_inner, g₁.symm x u v, ← hT_inner, real_inner_comm]
  let n := Module.finrank ℝ V
  let e : OrthonormalBasis (Fin n) ℝ V := hTsymm.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hTsymm.eigenvalues rfl
  have heig (i : Fin n) : T (e i) = μ i • e i := hTsymm.apply_eigenvectorBasis rfl i
  have hμ_pos (i : Fin n) : 0 < μ i := by
    have hpos : 0 < g₁.inner x (e i) (e i) := g₁.pos x (e i) (e.toBasis.ne_zero i)
    rwa [← hT_inner, heig, real_inner_smul_left, e.inner_eq_one, mul_one] at hpos
  have hg₁_e (i j : Fin n) : g₁.inner x (e i) (e j) = if i = j then μ i else 0 := by
    rw [← hT_inner, heig, real_inner_smul_left, e.inner_eq_ite]; split_ifs <;> ring
  have hg₂_e (i j : Fin n) : g₂.inner x (e i) (e j) = if i = j then 1 else 0 := e.inner_eq_ite i j
  have hnorm₁₂ : metricDiffNormSq (I := I) g₁ g₂ x = ∑ i : Fin n, (μ i - 1) ^ 2 := by
    rw [metricDiffNormSq_eq_sum g₁ g₂ x (fun i ↦ e i) hg₂_e e.toBasis.span_eq.ge]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]; · simp [hg₁_e, hg₂_e]
    · intro j _ hji; simp [hg₁_e, hg₂_e, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hμ_bounds (i : Fin n) : 1 / 2 ≤ μ i ∧ μ i ≤ 3 / 2 := by
    have hsq_i : (μ i - 1) ^ 2 ≤ 1 / 4 :=
      le_trans (Finset.single_le_sum (fun k _ ↦ sq_nonneg (μ k - 1)) (Finset.mem_univ i))
        (hnorm₁₂ ▸ hle)
    constructor <;> by_contra! hc <;> nlinarith
  let e₁ : Fin n → V := fun i ↦ (Real.sqrt (μ i))⁻¹ • e i
  have hei (i : Fin n) : e i = Real.sqrt (μ i) • e₁ i := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hμ_pos i)), one_smul]
  have hg₁_e₁ (i j : Fin n) : g₁.inner x (e₁ i) (e₁ j) = if i = j then 1 else 0 := by
    dsimp only [e₁]; simp only [map_smul, smul_apply, smul_eq_mul, hg₁_e]
    split_ifs with hij
    · subst hij
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hμ_pos i).le, inv_mul_cancel₀ (hμ_pos i).ne']
    · ring
  have hspan_e₁ : ⊤ ≤ Submodule.span ℝ (Set.range e₁) := fun v _ ↦ by
    rw [← e.sum_repr' v]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [hei i, smul_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨?_, ?_⟩
  · rw [metricDiffNormSq_eq_sum g₂ g₁ x e₁ hg₁_e₁ hspan_e₁, hnorm₁₂, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · dsimp only [e₁]
      simp only [map_smul, smul_apply, smul_eq_mul, hg₂_e, hg₁_e, ↓reduceIte, mul_one, ← mul_assoc,
        ← mul_inv, Real.mul_self_sqrt (hμ_pos i).le]
      rw [show ((μ i)⁻¹ - (μ i)⁻¹ * μ i) ^ 2 = (μ i - 1) ^ 2 / (μ i) ^ 2 by
        have hne := (hμ_pos i).ne'; field_simp [hne]; ring, div_le_iff₀ (sq_pos_of_pos (hμ_pos i))]
      have h4μ : 1 ≤ 4 * μ i ^ 2 := by nlinarith [(hμ_bounds i).1]
      nlinarith [sq_nonneg (μ i - 1), h4μ]
    · intro j _ hji; dsimp only [e₁]; simp [map_smul, smul_apply, hg₂_e, hg₁_e, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [metricDiffNormSq_eq_sum g₀ g₂ x (fun i ↦ e i) hg₂_e e.toBasis.span_eq.ge,
      metricDiffNormSq_eq_sum g₀ g₁ x e₁ hg₁_e₁ hspan_e₁,
      metricDiffNormSq_eq_sum g₁ g₂ x (fun i ↦ e i) hg₂_e e.toBasis.span_eq.ge]
    have htri : ∑ i : Fin n, ∑ j : Fin n,
          (g₀.inner x (e i) (e j) - g₂.inner x (e i) (e j)) ^ 2 ≤
        2 * ∑ i : Fin n, ∑ j : Fin n, (g₀.inner x (e i) (e j) - g₁.inner x (e i) (e j)) ^ 2 +
        2 * ∑ i : Fin n, ∑ j : Fin n, (g₁.inner x (e i) (e j) - g₂.inner x (e i) (e j)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      nlinarith [sq_nonneg ((g₀.inner x (e i) (e j) - g₁.inner x (e i) (e j)) -
        (g₁.inner x (e i) (e j) - g₂.inner x (e i) (e j)))]
    have hscale : ∑ i : Fin n, ∑ j : Fin n,
          (g₀.inner x (e i) (e j) - g₁.inner x (e i) (e j)) ^ 2 ≤
        (9 / 4) * ∑ i : Fin n, ∑ j : Fin n,
          (g₀.inner x (e₁ i) (e₁ j) - g₁.inner x (e₁ i) (e₁ j)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show g₀.inner x (e i) (e j) - g₁.inner x (e i) (e j) =
          Real.sqrt (μ i) * Real.sqrt (μ j) *
            (g₀.inner x (e₁ i) (e₁ j) - g₁.inner x (e₁ i) (e₁ j)) by
        conv_lhs => rw [hei i, hei j]
        simp only [map_smul, smul_apply, smul_eq_mul]; ring,
        mul_pow, mul_pow, Real.sq_sqrt (hμ_pos i).le, Real.sq_sqrt (hμ_pos j).le]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [(hμ_bounds i).2, (hμ_bounds j).2, (hμ_pos i).le, (hμ_pos j).le])
        (sq_nonneg _)
    linarith

/-- Reflexivity of `QuasiConvergesTo`. -/
theorem QuasiConvergesTo.refl
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    QuasiConvergesTo (I := I) g g :=
  (quasiConvergesTo_iff_sq_eventually_lt g g).mpr fun _ hε ↦ ⟨0, fun _ _ _ ↦ by simp [hε]⟩
/-- Symmetry of `QuasiConvergesTo`. -/
theorem QuasiConvergesTo.symm
    {g h : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hgh : QuasiConvergesTo (I := I) g h) : QuasiConvergesTo (I := I) h g := by
  rw [quasiConvergesTo_iff_sq_eventually_lt] at hgh ⊢; intro ε hε
  obtain ⟨t₀, ht₀⟩ := hgh (min (1 / 4) (ε / 4)) (lt_min (by norm_num) (by positivity))
  refine ⟨t₀, fun t ht x ↦ ?_⟩; have hlt := ht₀ t ht x
  linarith [(metricDiffNormSq_symm_and_trans_le (g t) (g t) (h t) x
    (hlt.trans_le (min_le_left _ _)).le).1, hlt.trans_le (min_le_right _ _)]
/-- Transitivity of `QuasiConvergesTo`. -/
theorem QuasiConvergesTo.trans
    {g₀ g₁ g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (h₀₁ : QuasiConvergesTo (I := I) g₀ g₁) (h₁₂ : QuasiConvergesTo (I := I) g₁ g₂) :
    QuasiConvergesTo (I := I) g₀ g₂ := by
  rw [quasiConvergesTo_iff_sq_eventually_lt] at h₀₁ h₁₂ ⊢; intro ε hε
  obtain ⟨t₁, ht₁⟩ := h₀₁ (ε / 9) (by positivity)
  obtain ⟨t₂, ht₂⟩ := h₁₂ (min (1 / 4) (ε / 4)) (lt_min (by norm_num) (by positivity))
  refine ⟨max t₁ t₂, fun t ht x ↦ ?_⟩
  have h01 := ht₁ t (le_trans (le_max_left _ _) ht) x
  have h12 := ht₂ t (le_trans (le_max_right _ _) ht) x
  linarith [(metricDiffNormSq_symm_and_trans_le (g₀ t) (g₁ t) (g₂ t) x
    (h12.trans_le (min_le_left _ _)).le).2, h12.trans_le (min_le_right _ _)]
/-- `QuasiConvergesTo` is an equivalence relation on evolving smooth Riemannian metrics. -/
theorem equivalence_quasiConvergesTo : Equivalence (QuasiConvergesTo (I := I) (M := M)) :=
  ⟨QuasiConvergesTo.refl, QuasiConvergesTo.symm, QuasiConvergesTo.trans⟩

end QuasiConvergence

/-! ### 2. Normalized Ricci Flow and Volume Constancy on Closed Manifolds -/

section NormalizedRicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Spatial average `r = (∫_M R_g dV_g) / Vol(M, g)` of scalar curvature on a compact `M`. -/
def avgScalarCurvature (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  (∫ x, TauCeti.Manifold.metricScalarCurvature g x
    ∂TauCeti.Manifold.metricRiemannianVolume I M g) / TauCeti.Manifold.metricTotalVolume I M g
/-- Definitional unfolding of `avgScalarCurvature`. -/
theorem avgScalarCurvature_def
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    avgScalarCurvature (I := I) (M := M) g =
      (∫ x, TauCeti.Manifold.metricScalarCurvature g x
        ∂TauCeti.Manifold.metricRiemannianVolume I M g) /
        TauCeti.Manifold.metricTotalVolume I M g := by rfl

/-- Smooth 1-parameter family of metrics solving `∂_t g = -2 Ric + (2 r / n) g` on `s`. -/
structure IsSmoothNormalizedRicciFlowOn
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (s : Set ℝ) : Prop where
  /-- Joint smoothness of `(t, x) ↦ g(t)_x` into the tangent bilinear-form bundle. -/
  smooth : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ)
  /-- Pointwise normalized Ricci flow PDE `∂_t g = -2 Ric + (2 r / n) g` on `s`. -/
  flow : ∀ t ∈ s, ∀ (x : M) (v w : TangentSpace I x),
    HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * TauCeti.Manifold.metricRicciCLM (g t) x v w +
        (2 * avgScalarCurvature (I := I) (M := M) (g t) / (Module.finrank ℝ E : ℝ)) *
          (g t).inner x v w) t
/-- Restricting a smooth normalized Ricci flow to a smaller time set. -/
theorem IsSmoothNormalizedRicciFlowOn.mono
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s s' : Set ℝ} (hg : IsSmoothNormalizedRicciFlowOn (I := I) g s) (hss' : s' ⊆ s) :
    IsSmoothNormalizedRicciFlowOn (I := I) g s' :=
  ⟨hg.smooth.mono (Set.prod_mono hss' Subset.rfl), fun t ht ↦ hg.flow t (hss' ht)⟩

/-- Along any smooth normalized Ricci flow on an open time set `U`, `(d/dt) Vol(M, g(t)) = 0`. -/
theorem IsSmoothNormalizedRicciFlowOn.hasDerivAt_metricTotalVolume [Nonempty M] [Nontrivial E]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedRicciFlowOn (I := I) g U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ TauCeti.Manifold.metricTotalVolume I M (g τ)) 0 t := by
  let c : ℝ := 2 * avgScalarCurvature (I := I) (M := M) (g t) / (Module.finrank ℝ E : ℝ)
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (-2 : ℝ) • TauCeti.Manifold.metricRicciCLM (g t) y + c • (g t).inner y
  have hvar := TauCeti.Manifold.hasDerivAt_integral_metricFamily hU hg.smooth ht
    (h := h) (fun y v w ↦ by simpa [h, c] using hg.flow t ht y v w)
    (F := fun _ _ ↦ (1 : ℝ)) contMDiffOn_const (F_t := fun _ ↦ (0 : ℝ))
    (fun _ ↦ hasDerivAt_const t (1 : ℝ))
  simp_rw [TauCeti.Manifold.integral_one_metricRiemannianVolume, zero_add, mul_one] at hvar
  refine hvar.congr_deriv ?_
  have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos).ne'
  have hintegrand (x : M) :
      (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x)
          (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap =
        -TauCeti.Manifold.metricScalarCurvature (g t) x +
          avgScalarCurvature (I := I) (M := M) (g t) := by
    let _ := TauCeti.Manifold.contMDiffCovariantDerivative_toNondegenerateMetric (g t)
    have hfinrank_x : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
      ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
        (mem_baseSet_trivializationAt _ _ x)).finrank_eq
    have hcomp_id : (((g t).toNondegenerateMetric x).inverse.comp ((g t).inner x)).toLinearMap =
        LinearMap.id := by
      ext v; simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_coe, LinearMap.id_coe, id_eq]
      rw [show (g t).inner x v = (g t).toNondegenerateMetric x v from
        ContinuousLinearMap.ext fun w ↦ ((g t).toNondegenerateMetric_apply x v w).symm]
      exact ((g t).toNondegenerateMetric.isInvertible x).inverse_apply_eq.mpr rfl
    have hcomp : (((g t).toNondegenerateMetric x).inverse.comp (h x)).toLinearMap =
        (-2 : ℝ) • (((g t).toNondegenerateMetric x).inverse.comp
          ((g t).toNondegenerateMetric.leviCivitaConnection.ricciTensor x
            |>.toContinuousBilinearMap)).toLinearMap + c • LinearMap.id := by
      rw [← hcomp_id]; ext v
      simp only [h, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_coe, add_apply, smul_apply, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply]
      congr 3; ext w; exact TauCeti.Manifold.metricRicciCLM_eq_toNondegenerateMetric (g t) x v w
    rw [hcomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← TauCeti.Manifold.metricScalarCurvature_eq_trace (g t) x, LinearMap.trace_id, hfinrank_x]
    dsimp only [c]; field_simp [hn_ne]
  simp_rw [hintegrand]
  let μ := TauCeti.Manifold.metricRiemannianVolume I M (g t)
  let _ : IsFiniteMeasure μ := TauCeti.Manifold.isFiniteMeasure_metricRiemannianVolume (g t)
  have hscal_int : Integrable (TauCeti.Manifold.metricScalarCurvature (g t)) μ :=
    ((TauCeti.Manifold.contMDiffOn_metricScalarCurvature_family hU hg.smooth).continuousOn
      |>.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hneg : Integrable (fun x ↦ -TauCeti.Manifold.metricScalarCurvature (g t) x) μ :=
    hscal_int.neg
  rw [integral_add hneg (integrable_const _), integral_neg, integral_const, smul_eq_mul,
    ← TauCeti.Manifold.metricTotalVolume_def, avgScalarCurvature_def,
    mul_div_cancel₀ _ (TauCeti.Manifold.metricTotalVolume_pos (I := I) (M := M) (g t)).ne']; ring

/-- **Volume constancy along normalized Ricci flow** on any open convex time interval `U`. -/
theorem IsSmoothNormalizedRicciFlowOn.metricTotalVolume_eq [Nonempty M] [Nontrivial E]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hg : IsSmoothNormalizedRicciFlowOn (I := I) g U) {t s : ℝ} (ht : t ∈ U) (hs : s ∈ U) :
    TauCeti.Manifold.metricTotalVolume I M (g t) =
      TauCeti.Manifold.metricTotalVolume I M (g s) := by
  have hd : ∀ τ ∈ U, HasDerivWithinAt
      (fun r ↦ TauCeti.Manifold.metricTotalVolume I M (g r)) (0 : ℝ) U τ :=
    fun τ hτ ↦ (hg.hasDerivAt_metricTotalVolume hU hτ).hasDerivWithinAt
  exact sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ ↦ by simp) hs ht

end NormalizedRicciFlow

end Papers.arxiv_1501_00793

end
