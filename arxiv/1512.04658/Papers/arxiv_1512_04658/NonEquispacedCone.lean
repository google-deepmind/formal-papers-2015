module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "An Improved Global
   Risk Bound in Concave Regression", arXiv:1512.04658, https://arxiv.org/abs/1512.04658. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1512_04658.Defs

import PaperLib.Statistics.Nonparametric.ConvexProjection

/-!
# Non-Equispaced Concave Sequence Cones, Designs, and Orthogonal Splitting (Remark 3.2)

Deterministic cone geometry, quasi-uniform design invariance, evaluation characterization, and
orthogonal lineality decomposition for non-equispaced concave regression in Sabyasachi Chatterjee,
*"An Improved Global Risk Bound in Concave Regression"*
([arXiv:1512.04658v3](https://arxiv.org/abs/1512.04658), Remark 3.2):

1. **Quasi-uniform designs (`IsQuasiUniformDesign`)**: `0 < h_lo ≤ x_{i+1} - x_i ≤ κ * h_lo` with
   `1 ≤ κ`, preserved identically under contiguous sub-designs `subdesign` and coordinate-reversed
   designs `revDesign`, instantiated both from arbitrary strictly increasing designs with
   `κ = max_gap / min_gap` and from `[c₁ / n, c₂ / n]` gap bounds (`κ = c₂ / c₁`).
2. **Non-equispaced concave sequence cone (`nonEquispacedConcaveCone x`)**: closed convex cone of
   sequences with nonincreasing discrete slopes over `x`, closed under `min`, equispaced
   coincidence (`concaveCone n`), affine grid-rescaling invariance, evaluation characterization via
   globally concave functions, and superlevel convexity.
3. **Lineality subspace and Pythagorean LSE splitting**: 2-dimensional affine design subspace
   `affineDesignSubspace x`, constrained and unconstrained least squares estimators
   `nonEquispacedLse` and `nonEquispacedLseOrthogonal`, and exact Pythagorean error splitting.

## Source correspondence

Anchored to `conv7.tex` (`arXiv:1512.04658v3`, Remark 3.2, lines 454--456).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1512_04658

/-! ### 1. Quasi-uniform ordered designs and design transformations -/

section DesignGeometry

/-- Quasi-uniformity condition for an ordered design `x : Fin n → ℝ`: every consecutive gap lies in
`[h_lo, κ * h_lo]` with `0 < h_lo` and `1 ≤ κ`. -/
@[expose] def IsQuasiUniformDesign {n : ℕ} (x : Fin n → ℝ) (h_lo κ : ℝ) : Prop :=
  0 < h_lo ∧ 1 ≤ κ ∧ ∀ (i : ℕ) (hi : i + 1 < n),
    h_lo ≤ x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ∧ x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ≤ κ * h_lo

/-- Unfolding equation for `IsQuasiUniformDesign`. -/
theorem isQuasiUniformDesign_def {n : ℕ} (x : Fin n → ℝ) (h_lo κ : ℝ) :
    IsQuasiUniformDesign x h_lo κ ↔ 0 < h_lo ∧ 1 ≤ κ ∧ ∀ (i : ℕ) (hi : i + 1 < n),
      h_lo ≤ x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ∧
        x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ≤ κ * h_lo := Iff.rfl

/-- Every quasi-uniform design is strictly increasing. -/
theorem strictMono_of_isQuasiUniformDesign {n : ℕ} {x : Fin n → ℝ} {h_lo κ : ℝ}
    (hx : IsQuasiUniformDesign x h_lo κ) : StrictMono x := by
  have hstep : ∀ (k a : ℕ) (ha : a + k + 1 < n),
      x ⟨a, by omega⟩ < x ⟨a + k + 1, ha⟩ := by
    intro k
    induction k with
    | zero =>
      intro a ha
      have hg := (hx.2.2 a ha).1
      linarith [hx.1]
    | succ m ih =>
      intro a ha
      have h1 := ih a (by omega)
      have hg := (hx.2.2 (a + m + 1) (by omega)).1
      have h2 : x ⟨a + m + 1, by omega⟩ < x ⟨a + (m + 1) + 1, ha⟩ := by
        simpa [Nat.add_assoc] using (by linarith [hx.1, hg] :
          x ⟨a + m + 1, by omega⟩ < x ⟨(a + m + 1) + 1, by omega⟩)
      exact h1.trans h2
  intro i j hij
  have hij_val : i.1 < j.1 := hij
  obtain ⟨k, _⟩ := Nat.exists_eq_add_of_lt hij_val
  have heq : (⟨i.1 + k + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  rw [← heq]
  exact hstep k i.1 (by omega)

/-- Contiguous sub-design of length `len` starting at offset `a` (`a + len ≤ n`). -/
@[expose] def subdesign {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (x : Fin n → ℝ) : Fin len → ℝ :=
  fun j ↦ x ⟨a + j.1, by omega⟩

/-- Coordinate evaluation of `subdesign`. -/
@[simp, grind =] theorem subdesign_apply {n : ℕ} (a len : ℕ) (h : a + len ≤ n)
    (x : Fin n → ℝ) (j : Fin len) : subdesign a len h x j = x ⟨a + j.1, by omega⟩ := rfl

/-- Any contiguous sub-design inherits `IsQuasiUniformDesign` with the exact same `h_lo` and `κ`. -/
theorem isQuasiUniformDesign_subdesign {n : ℕ} (a len : ℕ) (h : a + len ≤ n)
    {x : Fin n → ℝ} {h_lo κ : ℝ} (hx : IsQuasiUniformDesign x h_lo κ) :
    IsQuasiUniformDesign (subdesign a len h x) h_lo κ := by
  refine ⟨hx.1, hx.2.1, fun i hi ↦ ?_⟩
  simpa [subdesign_apply, Nat.add_assoc] using hx.2.2 (a + i) (by omega)

/-- Coordinate-reversed reflected design `i ↦ -x (Fin.rev i)`. -/
@[expose] def revDesign {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ -x (Fin.rev i)

/-- Coordinate evaluation of `revDesign`. -/
@[simp, grind =] theorem revDesign_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    revDesign x i = -x (Fin.rev i) := rfl

/-- Coordinate reversal preserves `IsQuasiUniformDesign` with the exact same `h_lo` and `κ`. -/
theorem isQuasiUniformDesign_revDesign {n : ℕ} {x : Fin n → ℝ} {h_lo κ : ℝ}
    (hx : IsQuasiUniformDesign x h_lo κ) :
    IsQuasiUniformDesign (revDesign x) h_lo κ := by
  refine ⟨hx.1, hx.2.1, fun i hi ↦ ?_⟩
  have h0 : Fin.rev (⟨i + 1, hi⟩ : Fin n) = ⟨n - 2 - i, by omega⟩ :=
    Fin.ext (by simp [Fin.rev]; omega)
  have h1 : Fin.rev (⟨i, by omega⟩ : Fin n) = ⟨(n - 2 - i) + 1, by omega⟩ :=
    Fin.ext (by simp [Fin.rev]; omega)
  have hg := hx.2.2 (n - 2 - i) (by omega)
  simp only [revDesign_apply, h0, h1]
  constructor <;> linarith

/-- Design gap bounds `c₁ / n ≤ x_{i+1} - x_i ≤ c₂ / n` (`0 < c₁ ≤ c₂`, `0 < n`) yield
`IsQuasiUniformDesign x (c₁ / n) (c₂ / c₁)`. -/
theorem isQuasiUniformDesign_of_gap_bounds {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hgap : ∀ (i : ℕ) (hi : i + 1 < n),
      c₁ / (n : ℝ) ≤ x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ∧
        x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ ≤ c₂ / (n : ℝ)) :
    IsQuasiUniformDesign x (c₁ / (n : ℝ)) (c₂ / c₁) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨by positivity, (one_le_div hc₁).mpr hc, fun i hi ↦ ?_⟩
  have h1 := hgap i hi
  have hmul : (c₂ / c₁) * (c₁ / (n : ℝ)) = c₂ / (n : ℝ) := by field_simp [hc₁.ne']
  exact ⟨h1.1, h1.2.trans_eq hmul.symm⟩

/-- Any strictly increasing design (`2 ≤ n`) satisfies `IsQuasiUniformDesign` with ratio
`κ = max_gap / min_gap`. -/
theorem exists_isQuasiUniformDesign_of_strictMono {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    ∃ h_lo κ : ℝ, IsQuasiUniformDesign x h_lo κ ∧
      (∃ i₀ : Fin (n - 1), h_lo = x ⟨i₀.1 + 1, by omega⟩ - x ⟨i₀.1, by omega⟩) ∧
      (∃ i₁ : Fin (n - 1), κ * h_lo = x ⟨i₁.1 + 1, by omega⟩ - x ⟨i₁.1, by omega⟩) := by
  let gap : Fin (n - 1) → ℝ := fun j ↦ x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne gap
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' hne gap
  set h_lo : ℝ := Finset.univ.inf' hne gap
  set h_hi : ℝ := Finset.univ.sup' hne gap
  have hgap_pos : ∀ j : Fin (n - 1), 0 < gap j := fun j ↦
    sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
  have hlo_pos : 0 < h_lo := calc
    0 < gap i₀ := hgap_pos i₀
    _ = h_lo := hi₀.symm
  have hlo_le_hi : h_lo ≤ h_hi :=
    (Finset.inf'_le gap (Finset.mem_univ i₀)).trans (Finset.le_sup' gap (Finset.mem_univ i₀))
  refine ⟨h_lo, h_hi / h_lo, ⟨hlo_pos, (one_le_div hlo_pos).mpr hlo_le_hi, fun i hi ↦ ?_⟩,
    ⟨i₀, hi₀⟩, ⟨i₁, ?_⟩⟩
  · have hm1 := Finset.inf'_le gap (Finset.mem_univ (⟨i, by omega⟩ : Fin (n - 1)))
    have hm2 := Finset.le_sup' gap (Finset.mem_univ (⟨i, by omega⟩ : Fin (n - 1)))
    rw [div_mul_cancel₀ h_hi hlo_pos.ne']
    exact ⟨hm1, hm2⟩
  · rw [div_mul_cancel₀ h_hi hlo_pos.ne']; exact hi₁

end DesignGeometry

/-! ### 2. Non-equispaced concave sequence cone, lineality subspace, and LSE splitting -/

section NonEquispacedCone

/-- **Non-equispaced concave sequence cone (Remark 3.2):** Cone of sequences
`θ : EuclideanSpace ℝ (Fin n)` with nonincreasing discrete slopes over `x : Fin n → ℝ`. -/
@[expose] def nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {θ | ∀ (i : ℕ) (hi : i + 2 < n),
    (θ.ofLp ⟨i + 2, hi⟩ - θ.ofLp ⟨i + 1, by omega⟩) * (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
    (θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩) * (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩)}

/-- Unfolding equation for `nonEquispacedConcaveCone`. -/
theorem nonEquispacedConcaveCone_def {n : ℕ} (x : Fin n → ℝ) :
    nonEquispacedConcaveCone x = {θ | ∀ (i : ℕ) (hi : i + 2 < n),
      (θ.ofLp ⟨i + 2, hi⟩ - θ.ofLp ⟨i + 1, by omega⟩) *
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩) *
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩)} := rfl

/-- Membership characterization for `nonEquispacedConcaveCone`. -/
@[simp, grind =] theorem mem_nonEquispacedConcaveCone_iff {n : ℕ} {x : Fin n → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ nonEquispacedConcaveCone x ↔ ∀ (i : ℕ) (hi : i + 2 < n),
      (θ.ofLp ⟨i + 2, hi⟩ - θ.ofLp ⟨i + 1, by omega⟩) *
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
      (θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩) *
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) := Iff.rfl

/-- The zero vector belongs to `nonEquispacedConcaveCone x`. -/
theorem zero_mem_nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ nonEquispacedConcaveCone x := fun _ _ ↦ by simp

/-- `nonEquispacedConcaveCone x` is nonempty. -/
theorem nonempty_nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    (nonEquispacedConcaveCone x).Nonempty := ⟨0, zero_mem_nonEquispacedConcaveCone x⟩

/-- `nonEquispacedConcaveCone x` is closed. -/
theorem isClosed_nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    IsClosed (nonEquispacedConcaveCone x) := by
  rw [show nonEquispacedConcaveCone x = ⋂ (i : ℕ) (hi : i + 2 < n),
      {θ : EuclideanSpace ℝ (Fin n) |
        (θ.ofLp ⟨i + 2, hi⟩ - θ.ofLp ⟨i + 1, by omega⟩) *
          (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) ≤
        (θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩) *
          (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩)} by ext θ; simp]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- `nonEquispacedConcaveCone x` is closed under addition. -/
theorem add_mem_nonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ}
    {θ ν : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x)
    (hν : ν ∈ nonEquispacedConcaveCone x) : θ + ν ∈ nonEquispacedConcaveCone x := fun i hi ↦ by
  have h1 := hθ i hi; have h2 := hν i hi; simp only [PiLp.add_apply]; linarith

/-- `nonEquispacedConcaveCone x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x) :
    c • θ ∈ nonEquispacedConcaveCone x := fun i hi ↦ by
  have h1 := hθ i hi; simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith

/-- `nonEquispacedConcaveCone x` is convex. -/
theorem convex_nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    Convex ℝ (nonEquispacedConcaveCone x) := fun _ hθ _ hν _ _ ha hb _ ↦
  add_mem_nonEquispacedConcaveCone (smul_mem_nonEquispacedConcaveCone ha hθ)
    (smul_mem_nonEquispacedConcaveCone hb hν)

/-- Every constant vector belongs to `nonEquispacedConcaveCone x`. -/
theorem const_mem_nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    WithLp.toLp 2 (fun _ : Fin n ↦ c) ∈ nonEquispacedConcaveCone x := fun _ _ ↦ by simp

/-- For strictly increasing `x`, the pointwise minimum of two sequences in
`nonEquispacedConcaveCone x` remains in `nonEquispacedConcaveCone x`. -/
theorem min_mem_nonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {θ ν : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x)
    (hν : ν ∈ nonEquispacedConcaveCone x) :
    WithLp.toLp 2 (fun i : Fin n ↦ min (θ.ofLp i) (ν.ofLp i)) ∈ nonEquispacedConcaveCone x := by
  intro i hi
  set d₁ : ℝ := x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩
  set d₂ : ℝ := x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩
  have hd₁ : 0 ≤ d₁ := (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))).le
  have hd₂ : 0 ≤ d₂ := (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))).le
  have h1 := hθ i hi; have h2 := hν i hi
  rcases min_cases (θ.ofLp ⟨i + 1, by omega⟩) (ν.ofLp ⟨i + 1, by omega⟩) with ⟨hm, _⟩ | ⟨hm, _⟩
  · have ha := min_le_left (θ.ofLp ⟨i, by omega⟩) (ν.ofLp ⟨i, by omega⟩)
    have hc := min_le_left (θ.ofLp ⟨i + 2, hi⟩) (ν.ofLp ⟨i + 2, hi⟩)
    nlinarith
  · have ha := min_le_right (θ.ofLp ⟨i, by omega⟩) (ν.ofLp ⟨i, by omega⟩)
    have hc := min_le_right (θ.ofLp ⟨i + 2, hi⟩) (ν.ofLp ⟨i + 2, hi⟩)
    nlinarith

/-- On an equispaced grid `x i = a + h * i` (`0 < h`), `nonEquispacedConcaveCone x` coincides with
`concaveCone n`. -/
theorem nonEquispacedConcaveCone_eq_concaveCone_of_equispaced {n : ℕ} {a h : ℝ} (hh : 0 < h) :
    nonEquispacedConcaveCone (fun i : Fin n ↦ a + h * (i : ℝ)) = concaveCone n := by
  ext θ
  simp only [nonEquispacedConcaveCone_def, Set.mem_ofPred_eq, concaveCone_def, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  refine ⟨fun hyp i hi ↦ ?_, fun hyp i hi ↦ ?_⟩
  · have hmul : (θ.ofLp ⟨i + 2, hi⟩ - θ.ofLp ⟨i + 1, by omega⟩) * h ≤
        (θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩) * h := by linarith [hyp i hi]
    linarith [le_of_mul_le_mul_right hmul hh]
  · have hsub : θ.ofLp ⟨i + 2, hi⟩ - θ.ofLp ⟨i + 1, by omega⟩ ≤
        θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩ := by linarith [hyp i hi]
    linarith [mul_le_mul_of_nonneg_right hsub hh.le]

/-- Rescaling and shifting `x` by `(x i - a) / b` with `0 < b` preserves
`nonEquispacedConcaveCone`. -/
theorem nonEquispacedConcaveCone_affine_transform {n : ℕ} (x : Fin n → ℝ) (a : ℝ) {b : ℝ}
    (hb : 0 < b) :
    nonEquispacedConcaveCone (fun i ↦ (x i - a) / b) = nonEquispacedConcaveCone x := by
  ext θ
  simp only [mem_nonEquispacedConcaveCone_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h1 := h i hi
    have heq : (x ⟨i + 1, by omega⟩ - a) / b - (x ⟨i, by omega⟩ - a) / b =
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) / b := by ring
    have heq2 : (x ⟨i + 2, hi⟩ - a) / b - (x ⟨i + 1, by omega⟩ - a) / b =
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) / b := by ring
    rw [heq, heq2, ← mul_div_assoc, ← mul_div_assoc] at h1
    exact (div_le_div_iff_of_pos_right hb).mp h1
  · have h1 := h i hi
    have heq : (x ⟨i + 1, by omega⟩ - a) / b - (x ⟨i, by omega⟩ - a) / b =
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) / b := by ring
    have heq2 : (x ⟨i + 2, hi⟩ - a) / b - (x ⟨i + 1, by omega⟩ - a) / b =
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) / b := by ring
    rw [heq, heq2, ← mul_div_assoc, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hb).mpr h1

/-- Nonincreasing consecutive slopes `(θ_{i+1} - θ_i) / (x_{i+1} - x_i)` for
`θ ∈ nonEquispacedConcaveCone x`. -/
theorem diff_antitone_div_gap_of_mem_nonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x)
    {i j : ℕ} (hij : i ≤ j) (hj : j + 1 < n) :
    (θ.ofLp ⟨j + 1, hj⟩ - θ.ofLp ⟨j, by omega⟩) / (x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩) ≤
      (θ.ofLp ⟨i + 1, by omega⟩ - θ.ofLp ⟨i, by omega⟩) /
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hd1 : 0 < x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    have hd2 : 0 < x ⟨k + 2, hj⟩ - x ⟨k + 1, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    exact ((div_le_div_iff₀ hd2 hd1).mpr (hθ k hj)).trans (ih (by omega))

private lemma sub_ofLp_le_mul_of_slope_le {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : EuclideanSpace ℝ (Fin n)) {a b : ℕ} (hab : a ≤ b) (hb : b < n) {s : ℝ}
    (hs : ∀ m : ℕ, a ≤ m → (hm : m + 1 ≤ b) →
      (θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩) /
        (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩) ≤ s) :
    θ.ofLp ⟨b, hb⟩ - θ.ofLp ⟨a, by omega⟩ ≤ s * (x ⟨b, hb⟩ - x ⟨a, by omega⟩) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hprev := ih (by omega) fun r har _ ↦ hs r har (by omega)
    have hd : 0 < x ⟨m + 1, hb⟩ - x ⟨m, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    have hm1 := (div_le_iff₀ hd).mp (hs m ham le_rfl)
    linarith

private lemma mul_le_sub_ofLp_of_le_slope {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (θ : EuclideanSpace ℝ (Fin n)) {a b : ℕ} (hab : a ≤ b) (hb : b < n) {s : ℝ}
    (hs : ∀ m : ℕ, a ≤ m → (hm : m + 1 ≤ b) →
      s ≤ (θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩) /
        (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩)) :
    s * (x ⟨b, hb⟩ - x ⟨a, by omega⟩) ≤ θ.ofLp ⟨b, hb⟩ - θ.ofLp ⟨a, by omega⟩ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hprev := ih (by omega) fun r har _ ↦ hs r har (by omega)
    have hd : 0 < x ⟨m + 1, hb⟩ - x ⟨m, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    have hm1 := (le_div_iff₀ hd).mp (hs m ham le_rfl)
    linarith

/-- Every sequence in `nonEquispacedConcaveCone x` (`StrictMono x`) lies below every discrete
secant line between consecutive design points. -/
theorem ofLp_le_secant_line_nonEquispaced {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x) {k : ℕ}
    (hk : k + 1 < n) (i : Fin n) :
    θ.ofLp i ≤ θ.ofLp ⟨k, by omega⟩ +
      ((θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) /
        (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩)) * (x i - x ⟨k, by omega⟩) := by
  set s : ℝ :=
    (θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩) / (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩)
  rcases le_or_gt i.1 k with hle | hgt
  · have h := mul_le_sub_ofLp_of_le_slope hx θ hle (by omega) (s := s) fun m _ _ ↦
      diff_antitone_div_gap_of_mem_nonEquispacedConcaveCone hx hθ (i := m) (j := k) (by omega) hk
    linarith
  · have h := sub_ofLp_le_mul_of_slope_le hx θ (show k + 1 ≤ i.1 by omega) i.2 (s := s)
        fun m _ _ ↦ diff_antitone_div_gap_of_mem_nonEquispacedConcaveCone hx hθ (i := k) (j := m)
          (by omega) (by omega)
    have hd : 0 < x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    have hs_eq : s * (x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩) =
        θ.ofLp ⟨k + 1, hk⟩ - θ.ofLp ⟨k, by omega⟩ := div_mul_cancel₀ _ hd.ne'
    linarith

/-- Pointwise infimum of affine functions on a convex set is concave. -/
theorem concaveOn_inf_affine_nonEquispaced {ι : Type*} [Fintype ι] {s : Set ℝ} (hs : Convex ℝ s)
    (hne : (Finset.univ : Finset ι).Nonempty) (c slope : ι → ℝ) :
    ConcaveOn ℝ s (fun t ↦ Finset.univ.inf' hne (fun j ↦ c j + slope j * t)) := by
  refine ⟨hs, fun t₁ _ t₂ _ a b ha hb hab ↦ Finset.le_inf' hne _ fun j _ ↦ ?_⟩
  have h1 := Finset.inf'_le (fun r : ι ↦ c r + slope r * t₁) (Finset.mem_univ j)
  have h2 := Finset.inf'_le (fun r : ι ↦ c r + slope r * t₂) (Finset.mem_univ j)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hc : c j = (a + b) * c j := by rw [hab, one_mul]
  nlinarith

/-- **Non-equispaced concave-function evaluation characterization (Remark 3.2):**
For any strictly increasing design `x : Fin n → ℝ`, `θ ∈ nonEquispacedConcaveCone x` holds if and
only if `θ` equals the evaluations `f (x i)` of some globally concave function `f : ℝ → ℝ`. -/
theorem mem_nonEquispacedConcaveCone_iff_exists_concaveOn {n : ℕ} {x : Fin n → ℝ}
    (hx : StrictMono x) {θ : EuclideanSpace ℝ (Fin n)} :
    θ ∈ nonEquispacedConcaveCone x ↔
      ∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ ∀ i : Fin n, θ.ofLp i = f (x i) := by
  constructor
  · intro hθ
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · exact ⟨fun _ ↦ 0, concaveOn_const 0 convex_univ, fun i ↦ Fin.elim0 i⟩
      · exact ⟨fun _ ↦ θ.ofLp ⟨0, by omega⟩, concaveOn_const _ convex_univ,
          fun i ↦ by rw [Subsingleton.elim i ⟨0, by omega⟩]⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hne : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      let slope : Fin (m + 1) → ℝ := fun k ↦
        (θ.ofLp ⟨k.1 + 1, by omega⟩ - θ.ofLp ⟨k.1, by omega⟩) /
          (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩)
      let c : Fin (m + 1) → ℝ := fun k ↦ θ.ofLp ⟨k.1, by omega⟩ - slope k * x ⟨k.1, by omega⟩
      refine ⟨fun t ↦ Finset.univ.inf' hne (fun k ↦ c k + slope k * t),
        concaveOn_inf_affine_nonEquispaced convex_univ hne c slope, fun i ↦ le_antisymm ?_ ?_⟩
      · refine Finset.le_inf' hne _ fun k _ ↦ ?_
        have hsec := ofLp_le_secant_line_nonEquispaced hx hθ (k := k.1) (by omega) i
        dsimp only [c, slope]
        linarith
      · by_cases hi : i.1 < m + 1
        · refine (Finset.inf'_le _ (Finset.mem_univ (⟨i.1, hi⟩ : Fin (m + 1)))).trans ?_
          dsimp only [c, slope]; linarith
        · refine (Finset.inf'_le _ (Finset.mem_univ (⟨m, by omega⟩ : Fin (m + 1)))).trans ?_
          have hfin : (⟨m + 1, by omega⟩ : Fin (m + 2)) = i := Fin.ext (by dsimp; omega)
          rw [← hfin]
          have hd : x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩ ≠ 0 :=
            (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))).ne'
          dsimp only [c, slope]
          rw [show θ.ofLp ⟨m, by omega⟩ - (θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩) /
              (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩) * x ⟨m, by omega⟩ +
              (θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩) /
              (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩) * x ⟨m + 1, by omega⟩ =
              θ.ofLp ⟨m, by omega⟩ + (θ.ofLp ⟨m + 1, by omega⟩ - θ.ofLp ⟨m, by omega⟩) /
              (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩) *
              (x ⟨m + 1, by omega⟩ - x ⟨m, by omega⟩) by ring,
            div_mul_cancel₀ _ hd]
          linarith
  · rintro ⟨f, hf, hfeq⟩ i hi
    have h02 : 0 < x ⟨i + 2, hi⟩ - x ⟨i, by omega⟩ :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
    have h01 : 0 ≤ x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩ :=
      (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))).le
    have h12 : 0 ≤ x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩ :=
      (sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))).le
    set a : ℝ := (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) / (x ⟨i + 2, hi⟩ - x ⟨i, by omega⟩)
    set b : ℝ := (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) / (x ⟨i + 2, hi⟩ - x ⟨i, by omega⟩)
    have hsum : a + b = 1 := by dsimp only [a, b]; field_simp [h02.ne']; ring
    have hcomb : a • x ⟨i, by omega⟩ + b • x ⟨i + 2, hi⟩ = x ⟨i + 1, by omega⟩ := by
      simp only [smul_eq_mul, a, b]; field_simp [h02.ne']; ring
    have hc := hf.2 (x := x ⟨i, by omega⟩) trivial (y := x ⟨i + 2, hi⟩) trivial
      (div_nonneg h12 h02.le) (div_nonneg h01 h02.le) hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
    have hmul := mul_le_mul_of_nonneg_right hc h02.le
    have h1 : (a * f (x ⟨i, by omega⟩) + b * f (x ⟨i + 2, hi⟩)) *
        (x ⟨i + 2, hi⟩ - x ⟨i, by omega⟩) =
        (x ⟨i + 2, hi⟩ - x ⟨i + 1, by omega⟩) * θ.ofLp ⟨i, by omega⟩ +
        (x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩) * θ.ofLp ⟨i + 2, hi⟩ := by
      simp only [a, b, hfeq]; field_simp [h02.ne']
    have h2 : f (x ⟨i + 1, by omega⟩) * (x ⟨i + 2, hi⟩ - x ⟨i, by omega⟩) =
        (x ⟨i + 2, hi⟩ - x ⟨i, by omega⟩) * θ.ofLp ⟨i + 1, by omega⟩ := by
      rw [hfeq]; ring
    linarith

/-- Superlevel convexity for `θ ∈ nonEquispacedConcaveCone x` when `StrictMono x`. -/
theorem le_ofLp_of_mem_nonEquispacedConcaveCone {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x) {i j k : Fin n}
    (hij : i ≤ j) (hjk : j ≤ k) {a : ℝ} (hi : a ≤ θ.ofLp i) (hk : a ≤ θ.ofLp k) :
    a ≤ θ.ofLp j := by
  rcases eq_or_lt_of_le hij with rfl | hij'; · exact hi
  rcases eq_or_lt_of_le hjk with rfl | hjk'; · exact hk
  obtain ⟨f, hf, hfeq⟩ := (mem_nonEquispacedConcaveCone_iff_exists_concaveOn hx).mp hθ
  have hik : 0 < x k - x i := sub_pos.mpr (hx (hij'.trans hjk'))
  have hij0 : 0 ≤ x j - x i := (sub_pos.mpr (hx hij')).le
  have hjk0 : 0 ≤ x k - x j := (sub_pos.mpr (hx hjk')).le
  set u : ℝ := (x k - x j) / (x k - x i)
  set v : ℝ := (x j - x i) / (x k - x i)
  have huv : u + v = 1 := by dsimp only [u, v]; field_simp [hik.ne']; ring
  have hcomb : u • x i + v • x k = x j := by
    simp only [smul_eq_mul, u, v]; field_simp [hik.ne']; ring
  have hc := hf.2 (x := x i) trivial (y := x k) trivial
    (div_nonneg hjk0 hik.le) (div_nonneg hij0 hik.le) huv
  rw [hcomb, smul_eq_mul, smul_eq_mul, ← hfeq i, ← hfeq j, ← hfeq k] at hc
  have ha_eq : a = u * a + v * a := by rw [← add_mul, huv, one_mul]
  have h1 : u * a ≤ u * θ.ofLp i := mul_le_mul_of_nonneg_left hi (div_nonneg hjk0 hik.le)
  have h2 : v * a ≤ v * θ.ofLp k := mul_le_mul_of_nonneg_left hk (div_nonneg hij0 hik.le)
  linarith

/-- Coordinate reversal maps `nonEquispacedConcaveCone x` onto
`nonEquispacedConcaveCone (revDesign x)`. -/
@[grind =] theorem revEquiv_mem_nonEquispacedConcaveCone_iff {n : ℕ} (x : Fin n → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} :
    revEquiv n θ ∈ nonEquispacedConcaveCone (revDesign x) ↔ θ ∈ nonEquispacedConcaveCone x := by
  have haux : ∀ (y : Fin n → ℝ) (ν : EuclideanSpace ℝ (Fin n)),
      ν ∈ nonEquispacedConcaveCone y →
        revEquiv n ν ∈ nonEquispacedConcaveCone (revDesign y) := by
    intro y ν hν i hi
    have hj := hν (n - 3 - i) (by omega)
    have hr0 : Fin.rev (⟨i, by omega⟩ : Fin n) = ⟨(n - 3 - i) + 2, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have hr1 : Fin.rev (⟨i + 1, by omega⟩ : Fin n) = ⟨(n - 3 - i) + 1, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    have hr2 : Fin.rev (⟨i + 2, hi⟩ : Fin n) = ⟨n - 3 - i, by omega⟩ :=
      Fin.ext (by simp [Fin.rev]; omega)
    simp only [revEquiv_ofLp, revDesign_apply, hr0, hr1, hr2]
    linarith
  refine ⟨fun h ↦ ?_, haux x θ⟩
  have hrev_x : revDesign (revDesign x) = x := by ext i; simp [revDesign]
  rw [← hrev_x, ← revEquiv_revEquiv n θ]
  exact haux _ _ h

/-- Any contiguous block of `θ ∈ nonEquispacedConcaveCone x` lies in
`nonEquispacedConcaveCone (subdesign a len h x)`. -/
theorem subvec_mem_nonEquispacedConcaveCone {n a len : ℕ} (h : a + len ≤ n) {x : Fin n → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x) :
    subvec a len h θ ∈ nonEquispacedConcaveCone (subdesign a len h x) := fun i hi ↦ by
  simpa [subvec_ofLp, subdesign_apply, Nat.add_assoc] using hθ (a + i) (by omega)

/-- The 2-dimensional affine design subspace spanned by `onesVec n` and `WithLp.toLp 2 x`. -/
@[expose] def affineDesignSubspace {n : ℕ} (x : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ {onesVec n, WithLp.toLp 2 x}

/-- Unfolding equation for `affineDesignSubspace`. -/
theorem affineDesignSubspace_def {n : ℕ} (x : Fin n → ℝ) :
    affineDesignSubspace x = Submodule.span ℝ {onesVec n, WithLp.toLp 2 x} := rfl

/-- Coordinate characterization of `affineDesignSubspace x`. -/
@[simp, grind =] theorem mem_affineDesignSubspace_iff {n : ℕ} {x : Fin n → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ affineDesignSubspace x ↔ ∃ a b : ℝ, ∀ i : Fin n, v.ofLp i = a + b * x i := by
  rw [affineDesignSubspace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, fun i ↦ by rw [← hab]; simp [PiLp.add_apply, PiLp.smul_apply]⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨a, b, by ext i; simp [hab i, PiLp.add_apply, PiLp.smul_apply]⟩⟩

/-- Every element of `affineDesignSubspace x` belongs to `nonEquispacedConcaveCone x`. -/
theorem affineDesignSubspace_le_nonEquispacedConcaveCone {n : ℕ} (x : Fin n → ℝ) :
    (affineDesignSubspace x : Set (EuclideanSpace ℝ (Fin n))) ⊆ nonEquispacedConcaveCone x := by
  intro v hv
  rcases mem_affineDesignSubspace_iff.mp hv with ⟨a, b, hab⟩
  intro i hi
  simp only [hab]
  linarith

/-- Translating by `affineDesignSubspace x` preserves `nonEquispacedConcaveCone x`. -/
theorem add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace {n : ℕ} {x : Fin n → ℝ}
    {θ v : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ nonEquispacedConcaveCone x)
    (hv : v ∈ affineDesignSubspace x) : θ + v ∈ nonEquispacedConcaveCone x :=
  add_mem_nonEquispacedConcaveCone hθ (affineDesignSubspace_le_nonEquispacedConcaveCone x hv)

/-- `Module.finrank ℝ (affineDesignSubspace x) ≤ 2`. -/
theorem finrank_affineDesignSubspace_le_two {n : ℕ} (x : Fin n → ℝ) :
    Module.finrank ℝ (affineDesignSubspace x) ≤ 2 := by
  classical
  rw [affineDesignSubspace_def, show ({onesVec n, WithLp.toLp 2 x} :
      Set (EuclideanSpace ℝ (Fin n))) =
    ↑({onesVec n, WithLp.toLp 2 x} : Finset (EuclideanSpace ℝ (Fin n))) by simp]
  exact (finrank_span_finset_le_card _).trans (Finset.card_insert_le _ _)

/-- Non-equispaced concave LSE onto `nonEquispacedConcaveCone x`. -/
@[expose] noncomputable def nonEquispacedLse {n : ℕ} (x : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (nonEquispacedConcaveCone x) y

/-- Unfolding equation for `nonEquispacedLse`. -/
theorem nonEquispacedLse_def {n : ℕ} (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nonEquispacedLse x y = Optimization.metricProj (nonEquispacedConcaveCone x) y := rfl

/-- Non-equispaced constrained LSE onto
`nonEquispacedConcaveCone x ∩ (affineDesignSubspace x)ᗮ`. -/
@[expose] noncomputable def nonEquispacedLseOrthogonal {n : ℕ} (x : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj
    (nonEquispacedConcaveCone x ∩ ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n)))) y

/-- Unfolding equation for `nonEquispacedLseOrthogonal`. -/
theorem nonEquispacedLseOrthogonal_def {n : ℕ} (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    nonEquispacedLseOrthogonal x y = Optimization.metricProj
      (nonEquispacedConcaveCone x ∩ ((affineDesignSubspace x)ᗮ : Set (EuclideanSpace ℝ (Fin n))))
      y := rfl

/-- Exact Pythagorean error splitting for `nonEquispacedLse`. -/
theorem norm_nonEquispacedLse_add_sub_sq {n : ℕ} (x : Fin n → ℝ)
    (θstar z : EuclideanSpace ℝ (Fin n)) :
    ‖nonEquispacedLse x (θstar + z) - θstar‖ ^ 2 =
      ‖nonEquispacedLseOrthogonal x ((affineDesignSubspace x)ᗮ.starProjection θstar + z) -
          (affineDesignSubspace x)ᗮ.starProjection θstar‖ ^ 2 +
        ‖(affineDesignSubspace x).starProjection z‖ ^ 2 := by
  simpa [nonEquispacedLse_def, nonEquispacedLseOrthogonal_def] using
    Optimization.norm_metricProj_add_sub_sq_eq (nonempty_nonEquispacedConcaveCone x)
      (isClosed_nonEquispacedConcaveCone x) (convex_nonEquispacedConcaveCone x)
      (affineDesignSubspace x)
      (fun _ hθ _ hv ↦ add_mem_nonEquispacedConcaveCone_of_mem_affineDesignSubspace hθ hv) θstar z

end NonEquispacedCone

end Papers.arxiv_1512_04658
