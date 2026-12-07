module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofei Zhou, "Some New Methods for
   Constructing 4-critical Planar Graphs", arXiv:1508.07526, https://arxiv.org/abs/1508.07526.
   Original paper copyright (c) 2015 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
public import PaperLib.Topology.JordanCurve.PlanarGraph.DiscDrawing

import PaperLib.Topology.JordanCurve.PlanarGraph.CircleMap
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Closed-Disc Drawing Helpers and Base `K₄` Verification

Reusable boundary-permutation (`hasBoundaryDiscDrawing_swap_last`,
`hasBoundaryDiscDrawing_swap_first`), affine closed-disc rescaling, two-segment path separation,
trigonometric/Euclidean disc-separation identities, and the base `K₄` (`⊤ : SimpleGraph (Fin 4)`)
4-criticality (`completeGraph4_isEdgeChromaticCritical`) and closed-disc planar drawing theorems
for `arXiv:1508.07526v2`.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (HasBoundaryDiscDrawing)
end SimpleGraph

namespace Circle
export PaperLib.Circle (IsStrictCyclicList)
end Circle

namespace Papers.arxiv_1508_07526

open Complex Function Metric Set SimpleGraph
open scoped unitInterval

/-! ### 1. Boundary permutations and affine closed-disc embeddings -/

section DiscHelpers

/-- Reversing the last two entries of a length-3 boundary list preserves
`SimpleGraph.HasBoundaryDiscDrawing`. -/
theorem hasBoundaryDiscDrawing_swap_last {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : G.HasBoundaryDiscDrawing [a, b, c]) :
    G.HasBoundaryDiscDrawing [a, c, b] := by
  simpa using h.reverse.rotate 2

/-- Reversing the first two entries of a length-3 boundary list preserves
`SimpleGraph.HasBoundaryDiscDrawing`. -/
theorem hasBoundaryDiscDrawing_swap_first {V : Type*} {G : SimpleGraph V} {a b c : V}
    (h : G.HasBoundaryDiscDrawing [a, b, c]) :
    G.HasBoundaryDiscDrawing [b, a, c] := by
  simpa using h.reverse.rotate 1

/-- Affine scaling-and-translation homeomorphism `z ↦ c + r * z` of `ℂ` for `r > 0`. -/
@[expose] noncomputable def affineDiscHomeomorph (c : ℂ) {r : ℝ} (hr : 0 < r) : ℂ ≃ₜ ℂ where
  toFun z := c + (r : ℂ) * z
  invFun w := ((r⁻¹ : ℝ) : ℂ) * (w - c)
  left_inv z := by
    dsimp only
    rw [add_sub_cancel_left, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne',
      Complex.ofReal_one, one_mul]
  right_inv w := by
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul,
      add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_const.mul continuous_id)
  continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const)

@[simp]
theorem affineDiscHomeomorph_apply (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    affineDiscHomeomorph c hr z = c + (r : ℂ) * z := rfl

theorem affineDiscHomeomorph_mem_closedBall {c z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    affineDiscHomeomorph c hr z ∈ closedBall c r := by
  rw [mem_closedBall_zero_iff] at hz
  rw [mem_closedBall_iff_norm, affineDiscHomeomorph_apply, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hz

/-- Extract from `G.HasBoundaryDiscDrawing B` a planar drawing `(ν, γ)` inside `closedBall c r`
(`0 < r`) mapping `B` onto `c + r * z` for any strictly cyclic target list `L : List Circle` of
the same length. -/
theorem exists_isPlanarDrawing_closedBall {V : Type*} {G : SimpleGraph V} {B : List V}
    (h : G.HasBoundaryDiscDrawing B) {L : List Circle} (hL : Circle.IsStrictCyclicList L)
    (hlen : B.length = L.length) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsPlanarDrawing ν γ ∧
        (∀ x : V, ν x ∈ closedBall c r) ∧
        (∀ ⦃u v : V⦄ (hadj : G.Adj u v), range (γ hadj) ⊆ closedBall c r) ∧
        B.map ν = L.map (fun z : Circle ↦ c + (r : ℂ) * (z : ℂ)) := by
  obtain ⟨ν₀, γ₀, hCD₀, hmap₀⟩ := h.exists_isBoundaryDiscDrawing_eq hL hlen
  let Φ := affineDiscHomeomorph c hr
  refine ⟨Φ ∘ ν₀, fun _ _ hadj ↦ (γ₀ hadj).map Φ.continuous,
    hCD₀.isPlanarDrawing.map_homeomorph Φ,
    fun x ↦ affineDiscHomeomorph_mem_closedBall hr (hCD₀.vertex_mem_closedBall x), ?_, ?_⟩
  · rintro u v hadj _ ⟨t, rfl⟩
    exact affineDiscHomeomorph_mem_closedBall hr
      (hCD₀.range_subset_closedBall hadj (mem_range_self t))
  · calc
      B.map (Φ ∘ ν₀) = (B.map ν₀).map Φ := List.map_map.symm
      _ = (L.map (fun z : Circle ↦ (z : ℂ))).map Φ := by rw [hmap₀]
      _ = L.map (fun z : Circle ↦ c + (r : ℂ) * (z : ℂ)) := by
        rw [List.map_map]; rfl

end DiscHelpers

/-! ### 2. Two-segment piecewise paths and Euclidean disc bounds -/

section PathAndGeometry

/-- Two-segment piecewise-linear path `x ⟶ m ⟶ y` in `ℂ`. -/
noncomputable def twoSegmentPath (x m y : ℂ) : _root_.Path x y :=
  (_root_.Path.segment x m).trans (_root_.Path.segment m y)

theorem twoSegmentPath_image_Ioo_subset (x m y : ℂ) :
    twoSegmentPath x m y '' Ioo (0 : unitInterval) 1 ⊆
      (_root_.Path.segment x m '' Ioo (0 : unitInterval) 1) ∪ {m} ∪
        (_root_.Path.segment m y '' Ioo (0 : unitInterval) 1) := by
  rintro z ⟨t, ht, rfl⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  dsimp only [twoSegmentPath]
  rw [_root_.Path.trans_apply]
  split_ifs with hle
  · by_cases hhalf : (t : ℝ) = 1 / 2
    · left; right
      simp [hhalf]
    · left; left
      have hlt : (t : ℝ) < 1 / 2 := lt_of_le_of_ne hle hhalf
      refine ⟨⟨2 * (t : ℝ), ⟨by linarith, by linarith⟩⟩, ⟨?_, ?_⟩, rfl⟩
      · change (0 : ℝ) < 2 * (t : ℝ); linarith
      · change 2 * (t : ℝ) < 1; linarith
  · push Not at hle
    right
    refine ⟨⟨2 * (t : ℝ) - 1, ⟨by linarith, by linarith⟩⟩, ⟨?_, ?_⟩, rfl⟩
    · change (0 : ℝ) < 2 * (t : ℝ) - 1; linarith
    · change 2 * (t : ℝ) - 1 < 1; linarith

theorem twoSegmentPath_injective_of_disjoint {x m y : ℂ} (hxm : x ≠ m) (hmy : m ≠ y)
    (hdisj : ∀ s t : unitInterval,
      _root_.Path.segment x m s = _root_.Path.segment m y t → s = 1 ∧ t = 0) :
    Injective (twoSegmentPath x m y) := by
  have hinj₁ := _root_.Path.segment_injective_of_ne hxm
  have hinj₂ := _root_.Path.segment_injective_of_ne hmy
  intro u v huv
  dsimp only [twoSegmentPath] at huv
  rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at huv
  split_ifs at huv with hu hv hv
  · have harg := hinj₁ huv
    have hval : 2 * (u : ℝ) = 2 * (v : ℝ) := congrArg Subtype.val harg
    exact Subtype.ext (by linarith)
  · obtain ⟨hs, ht⟩ := hdisj _ _ huv
    have hu_val : 2 * (u : ℝ) = 1 := congrArg Subtype.val hs
    have hv_val : 2 * (v : ℝ) - 1 = 0 := congrArg Subtype.val ht
    exact Subtype.ext (by linarith)
  · obtain ⟨hs, ht⟩ := hdisj _ _ huv.symm
    have hv_val : 2 * (v : ℝ) = 1 := congrArg Subtype.val hs
    have hu_val : 2 * (u : ℝ) - 1 = 0 := congrArg Subtype.val ht
    exact Subtype.ext (by linarith)
  · have harg := hinj₂ huv
    have hval : 2 * (u : ℝ) - 1 = 2 * (v : ℝ) - 1 := congrArg Subtype.val harg
    exact Subtype.ext (by linarith)

/-- Parallelogram identity on `Complex.normSq` centered at the sum `c₁ + c₂`. -/
theorem normSq_add_normSq_midpoint (z c₁ c₂ : ℂ) :
    Complex.normSq (2 * z - (c₁ + c₂)) + Complex.normSq (c₁ - c₂) =
      2 * (Complex.normSq (z - c₁) + Complex.normSq (z - c₂)) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Cauchy-Schwarz linear bound for points in `Metric.closedBall c r`. -/
theorem linear_bound_of_mem_closedBall {z c : ℂ} {r : ℝ}
    (hz : z ∈ closedBall c r) (a b : ℝ) :
    (a * (z.re - c.re) + b * (z.im - c.im)) ^ 2 ≤ (a ^ 2 + b ^ 2) * r ^ 2 := by
  rw [mem_closedBall_iff_norm] at hz
  have hsq : Complex.normSq (z - c) ≤ r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hsq
  have hcs : (a * (z.re - c.re) + b * (z.im - c.im)) ^ 2 +
      (a * (z.im - c.im) - b * (z.re - c.re)) ^ 2 =
      (a ^ 2 + b ^ 2) * ((z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im)) := by
    ring
  nlinarith [sq_nonneg (a * (z.im - c.im) - b * (z.re - c.re)), sq_nonneg a, sq_nonneg b]

end PathAndGeometry

/-! ### 3. Trigonometric and complex-exponential ring-join identities -/

section TrigonometricHelpers

theorem complex_exp_mul_I_two_pi_int (k : ℤ) :
    Complex.exp (((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  have hk : ((2 * (k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hk, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

theorem ring_center_sub_boundary_fst (α : ℝ) (hcos : Real.cos α ≠ 0) (φ : ℝ) :
    ((1 / Real.cos α : ℝ) : ℂ) * Complex.exp (((φ + α : ℝ) : ℂ) * Complex.I) +
      ((Real.tan α : ℝ) : ℂ) *
        (Circle.exp (φ - Real.pi / 2) : ℂ) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, Real.tan_eq_sin_div_cos]
  have h1 : (((φ + α : ℝ) : ℂ) * Complex.I) = (φ : ℂ) * Complex.I + (α : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (((φ - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (φ : ℂ) * Complex.I + (-(Real.pi / 2 : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have hexp_α : Complex.exp ((α : ℂ) * Complex.I) =
      Complex.cos ↑α + Complex.sin ↑α * Complex.I :=
    Complex.exp_mul_I α
  have hexp_pi2 : Complex.exp ((-(Real.pi / 2 : ℂ)) * Complex.I) = -Complex.I := by
    have harg : (-(Real.pi / 2 : ℂ)) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    simp
  rw [hexp_α, hexp_pi2]
  have hcosC : Complex.cos (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  push_cast
  field_simp [hcosC]
  ring

theorem ring_center_sub_boundary_snd (α : ℝ) (hcos : Real.cos α ≠ 0) (ψ : ℝ) :
    ((1 / Real.cos α : ℝ) : ℂ) * Complex.exp (((ψ - α : ℝ) : ℂ) * Complex.I) +
      ((Real.tan α : ℝ) : ℂ) *
        (Circle.exp (ψ + Real.pi / 2) : ℂ) =
      Complex.exp ((ψ : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, Real.tan_eq_sin_div_cos]
  have h1 : (((ψ - α : ℝ) : ℂ) * Complex.I) = (ψ : ℂ) * Complex.I + (-(α : ℂ)) * Complex.I := by
    push_cast; ring
  have h2 : (((ψ + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (ψ : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have hexp_neg_α : Complex.exp ((-(α : ℂ)) * Complex.I) =
      Complex.cos ↑α - Complex.sin ↑α * Complex.I := by
    have harg : (-(α : ℂ)) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_pi2 : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
    have harg : (Real.pi / 2 : ℂ) * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hexp_neg_α, hexp_pi2]
  have hcosC : Complex.cos (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  push_cast
  field_simp [hcosC]
  ring

theorem ring_center_sub_inner_mid (α : ℝ) (hcos : Real.cos α ≠ 0) (φ : ℝ) :
    ((1 / Real.cos α : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) +
      ((Real.tan α : ℝ) : ℂ) * (Circle.exp (φ + Real.pi) : ℂ) =
      (((1 - Real.sin α) / Real.cos α : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, Real.tan_eq_sin_div_cos]
  have h1 : (((φ + Real.pi : ℝ) : ℂ) * Complex.I) =
      (φ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]
  have hcosC : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  push_cast
  field_simp [hcosC]
  ring

theorem sin_gt_sin_of_Ioo {α x : ℝ} (hα0 : 0 ≤ α) (hx1 : α < x) (hx2 : x < Real.pi - α) :
    Real.sin α < Real.sin x := by
  rcases le_or_gt x (Real.pi / 2) with hle | hgt
  · exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hx1
  · rw [← Real.sin_pi_sub x]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem normSq_exp_sub_exp (φ ψ : ℝ) :
    Complex.normSq (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I)) =
      4 * Real.sin ((φ - ψ) / 2) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_apply]
  have hsin_half : Real.cos (φ - ψ) = 1 - 2 * Real.sin ((φ - ψ) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((φ - ψ) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((φ - ψ) / 2)
    rw [show 2 * ((φ - ψ) / 2) = φ - ψ by ring] at h2
    linarith
  have hcos_sub := Real.cos_sub φ ψ
  have hsc₁ := Real.sin_sq_add_cos_sq φ
  have hsc₂ := Real.sin_sq_add_cos_sq ψ
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith

theorem ring_midpoint_cancel (α : ℝ) (hcos : Real.cos α ≠ 0) :
    ((1 / Real.cos α : ℝ) : ℂ) *
        (Complex.exp ((-(α : ℂ)) * Complex.I) + Complex.exp ((α : ℂ) * Complex.I)) / 2 =
      1 := by
  have hexp_neg : Complex.exp ((-(α : ℂ)) * Complex.I) =
      Complex.cos ↑α - Complex.sin ↑α * Complex.I := by
    have harg : (-(α : ℂ)) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp_neg, Complex.exp_mul_I (α : ℂ)]
  have hcosC : Complex.cos (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hcos
  push_cast
  field_simp [hcosC]
  ring

end TrigonometricHelpers

/-! ### 4. Base 4-critical planar graph `K₄` -/

section BaseK4

private lemma segment_symm_subset_Ioo (a b : ℂ) {z : ℂ}
    (hz : z ∈ _root_.Path.segment b a '' Ioo (0 : unitInterval) 1) :
    z ∈ _root_.Path.segment a b '' Ioo (0 : unitInterval) 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩,
    ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, ?_⟩
  simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  module

private lemma segment_mem_closedBall_zero {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (hb : b ∈ closedBall (0 : ℂ) 1) (t : unitInterval) :
    _root_.Path.segment a b t ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff] at ha hb ⊢
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  calc
    ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖
        ≤ ‖(1 - (t : ℝ)) • a‖ + ‖(t : ℝ) • b‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          Real.norm_of_nonneg ht0]
    _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by nlinarith
    _ = 1 := by ring

private lemma isStrictCyclicList_cardinal3 :
    Circle.IsStrictCyclicList [1, Circle.exp (Real.pi / 2), -1] :=
  PaperLib.Circle.isStrictCyclicList_cardinal.of_sublist (by simp)

/-- The complete graph `K₄ = ⊤ : SimpleGraph (Fin 4)` is 4-edge-chromatic-critical. -/
theorem completeGraph4_isEdgeChromaticCritical :
    (⊤ : SimpleGraph (Fin 4)).IsEdgeChromaticCritical 4 := by
  simpa using isEdgeChromaticCritical_top (V := Fin 4)

private noncomputable def k4Pos : Fin 4 → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | 3 => (1 / 2 : ℂ) * Complex.I

private lemma segment_re_im (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re ∧
    (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]

private lemma k4Pos_mem_closedBall (u : Fin 4) : k4Pos u ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  fin_cases u <;> simp [k4Pos]; norm_num

private lemma k4Pos_re (u : Fin 4) : (k4Pos u).re = ![1, 0, -1, 0] u := by
  fin_cases u <;> simp [k4Pos]

private lemma k4Pos_im (u : Fin 4) : (k4Pos u).im = ![0, 1, 0, 1 / 2] u := by
  fin_cases u <;> simp [k4Pos]

private noncomputable def k4Tag (z : ℂ) : ℕ :=
  if 0 < z.re ∧ 0 < z.im ∧ z.re + z.im = 1 then 0
  else if -1 < z.re ∧ z.re < 1 ∧ z.im = 0 then 1
  else if 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 then 2
  else if z.re < 0 ∧ 0 < z.im ∧ -z.re + z.im = 1 then 3
  else if z.re = 0 ∧ 1 / 2 < z.im ∧ z.im < 1 then 4
  else if z.re < 0 ∧ 0 < z.im ∧ -z.re + z.im < 1 then 5
  else 6

private def k4EdgeIdx (u v : Fin 4) : ℕ :=
  match min u v, max u v with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | 2, 3 => 5
  | _, _ => 6

private lemma k4Tag_vertex (w : Fin 4) : k4Tag (k4Pos w) = 6 := by
  have hre := k4Pos_re w
  have him := k4Pos_im w
  fin_cases w <;> dsimp at hre him ⊢
  all_goals
    rw [k4Tag]
    repeat rw [ite_eq_right (fun ⟨_, _, _⟩ ↦ by linarith)]

private lemma k4Tag_eq_0 {z : ℂ} (h1 : 0 < z.re) (h2 : 0 < z.im) (h3 : z.re + z.im = 1) :
    k4Tag z = 0 := by
  rw [k4Tag, ite_eq_left ⟨h1, h2, h3⟩]

private lemma k4Tag_eq_1 {z : ℂ} (h1 : -1 < z.re) (h2 : z.re < 1) (h3 : z.im = 0) :
    k4Tag z = 1 := by
  rw [k4Tag, ite_eq_right (fun ⟨_, b, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma k4Tag_eq_2 {z : ℂ} (h1 : 0 < z.re) (h2 : 0 < z.im) (h3 : z.re + z.im < 1) :
    k4Tag z = 2 := by
  rw [k4Tag, ite_eq_right (fun ⟨_, _, c⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, c⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma k4Tag_eq_3 {z : ℂ} (h1 : z.re < 0) (h2 : 0 < z.im) (h3 : -z.re + z.im = 1) :
    k4Tag z = 3 := by
  rw [k4Tag, ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, c⟩ ↦ by linarith), ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_left ⟨h1, h2, h3⟩]

private lemma k4Tag_eq_4 {z : ℂ} (h1 : z.re = 0) (h2 : 1 / 2 < z.im) (h3 : z.im < 1) :
    k4Tag z = 4 := by
  rw [k4Tag, ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, c⟩ ↦ by linarith), ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith), ite_eq_left ⟨h1, h2, h3⟩]

private lemma k4Tag_eq_5 {z : ℂ} (h1 : z.re < 0) (h2 : 0 < z.im) (h3 : -z.re + z.im < 1) :
    k4Tag z = 5 := by
  rw [k4Tag, ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, c⟩ ↦ by linarith), ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_right (fun ⟨_, _, c⟩ ↦ by linarith), ite_eq_right (fun ⟨a, _, _⟩ ↦ by linarith),
    ite_eq_left ⟨h1, h2, h3⟩]

private lemma k4Tag_segment_lt {u v : Fin 4} (huv : u < v) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (k4Pos u) (k4Pos v) '' Ioo (0 : unitInterval) 1) :
    k4Tag z = k4EdgeIdx u v := by
  obtain ⟨t, ht, rfl⟩ := hz
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hre : (_root_.Path.segment (k4Pos u) (k4Pos v) t).re =
      (1 - (t : ℝ)) * (k4Pos u).re + (t : ℝ) * (k4Pos v).re := (segment_re_im _ _ _).1
  have him : (_root_.Path.segment (k4Pos u) (k4Pos v) t).im =
      (1 - (t : ℝ)) * (k4Pos u).im + (t : ℝ) * (k4Pos v).im := (segment_re_im _ _ _).2
  rw [k4Pos_re u, k4Pos_re v] at hre
  rw [k4Pos_im u, k4Pos_im v] at him
  fin_cases u <;> fin_cases v <;> dsimp at hre him ⊢
  all_goals first
    | exact absurd huv (by decide)
    | (rw [show k4EdgeIdx _ _ = 0 by decide]
       exact k4Tag_eq_0 (by linarith) (by linarith) (by linarith))
    | (rw [show k4EdgeIdx _ _ = 1 by decide]
       exact k4Tag_eq_1 (by linarith) (by linarith) (by linarith))
    | (rw [show k4EdgeIdx _ _ = 2 by decide]
       exact k4Tag_eq_2 (by linarith) (by linarith) (by linarith))
    | (rw [show k4EdgeIdx _ _ = 3 by decide]
       exact k4Tag_eq_3 (by linarith) (by linarith) (by linarith))
    | (rw [show k4EdgeIdx _ _ = 4 by decide]
       exact k4Tag_eq_4 (by linarith) (by linarith) (by linarith))
    | (rw [show k4EdgeIdx _ _ = 5 by decide]
       exact k4Tag_eq_5 (by linarith) (by linarith) (by linarith))

private lemma k4Tag_segment {u v : Fin 4} (hne : u ≠ v) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (k4Pos u) (k4Pos v) '' Ioo (0 : unitInterval) 1) :
    k4Tag z = k4EdgeIdx u v := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact k4Tag_segment_lt huv hz
  · exact absurd rfl hne
  · rw [show k4EdgeIdx u v = k4EdgeIdx v u by
      dsimp only [k4EdgeIdx]; rw [min_comm, max_comm]]
    exact k4Tag_segment_lt hvu (segment_symm_subset_Ioo (k4Pos v) (k4Pos u) hz)

private lemma k4EdgeIdx_lt (u v : Fin 4) (h : u ≠ v) : k4EdgeIdx u v < 6 := by
  fin_cases u <;> fin_cases v <;> revert h <;> decide

private lemma k4EdgeIdx_eq_iff {u v u' v' : Fin 4}
    (hne : u ≠ v) (hne' : u' ≠ v') (heq : k4EdgeIdx u v = k4EdgeIdx u' v') :
    s(u, v) = s(u', v') := by
  fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
    revert hne hne' heq <;> decide

/-- The complete graph `K₄` admits a closed-disc planar drawing with `[0, 1, 2]` in cyclic
order on the unit circle boundary. -/
theorem completeGraph4_hasBoundaryDiscDrawing :
    (⊤ : SimpleGraph (Fin 4)).HasBoundaryDiscDrawing [0, 1, 2] := by
  let γ : ∀ ⦃u v : Fin 4⦄, (⊤ : SimpleGraph (Fin 4)).Adj u v →
      _root_.Path (k4Pos u) (k4Pos v) :=
    fun u v _ ↦ _root_.Path.segment (k4Pos u) (k4Pos v)
  have hP : (⊤ : SimpleGraph (Fin 4)).IsPlanarDrawing k4Pos γ := by
    refine isPlanarDrawing_iff.mpr ⟨fun u v h ↦ ?_,
      fun u v h ↦ _root_.Path.segment_injective_of_ne fun heq ↦ h.ne ?_,
      fun _ _ _ ↦ by dsimp only [γ]; rw [← _root_.Path.segment_symm, _root_.Path.symm_range],
      fun u v hadj w hw ↦ ?_,
      fun u v u' v' hadj hadj' hne ↦ ?_⟩
    · have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      rw [k4Pos_re u, k4Pos_re v] at hre
      rw [k4Pos_im u, k4Pos_im v] at him
      fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; dsimp at hre him; linarith)
    · have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      rw [k4Pos_re u, k4Pos_re v] at hre
      rw [k4Pos_im u, k4Pos_im v] at him
      fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; dsimp at hre him; linarith)
    · have ht := k4Tag_segment hadj.ne hw
      rw [k4Tag_vertex] at ht
      have hlt := k4EdgeIdx_lt u v hadj.ne
      omega
    · refine Set.disjoint_left.mpr fun z hz hz' ↦ ?_
      have ht₁ := k4Tag_segment hadj.ne hz
      have ht₂ := k4Tag_segment hadj'.ne hz'
      exact hne (k4EdgeIdx_eq_iff hadj.ne hadj'.ne (ht₁.symm.trans ht₂))
  refine PaperLib.SimpleGraph.hasBoundaryDiscDrawing_iff.mpr ⟨k4Pos, γ,
    PaperLib.SimpleGraph.isBoundaryDiscDrawing_iff.mpr
      ⟨PaperLib.SimpleGraph.isClosedDiscDrawing_iff.mpr ⟨hP, k4Pos_mem_closedBall,
        fun u v _ _ hz ↦ by
          dsimp only [γ] at hz
          obtain ⟨t, rfl⟩ := hz
          exact segment_mem_closedBall_zero (k4Pos_mem_closedBall u) (k4Pos_mem_closedBall v) t⟩,
      [1, Circle.exp (Real.pi / 2), -1], isStrictCyclicList_cardinal3, ?_⟩⟩
  have hexp : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  simp [k4Pos, hexp]

end BaseK4

end Papers.arxiv_1508_07526

end
