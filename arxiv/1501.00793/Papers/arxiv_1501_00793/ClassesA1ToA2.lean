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

public import Papers.arxiv_1501_00793.LeftInvariantRicciFrame
public import Papers.arxiv_1501_00793.SolvableLieGroups4D

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Quasi-Convergence of the Ricci Flow on Solvable Classes A1 and A2

Formalization of Sections 2–3 (plus shared 4-dimensional diagonal-metric and asymptotic helpers)
of Songbo Hou, *Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`), proved in Lean with standard Lean axioms:

1. **Class A1 (`U1[1,1,1]`, Section 2)**: vanishing Ricci curvature, trivial constant Ricci flow on
   `GroupA1`, ODE uniqueness (`eq_ricciFlowWeightsA1_of_ode`), and `0`-parameter quasi-convergence
   class `[g]`.
2. **Class A2 (`U1[1,1,1]`, Section 3)**: Koszul Ricci curvature and explicit solution
   `A = lam1, B = lam2, C = lam3, D = lam4 + 4(k^2 + k + 1)t` (valid for all `k : ℝ`), ODE
   uniqueness (`eq_ricciFlowWeightsA2_of_ode`), within-frame `1`-parameter class `[g]_α`
   (Lemma 3.1), transition matrix `Λ * Λ'⁻¹ = A` and 7-term Frobenius norm expansion
   (Section 3.2), cross-frame `1`-parameter class `[g]` (Theorem 3.1), and verification of the
   printed `(3, 4)` entry discrepancy in `Λ` (`a2_printed_lambda_counterexample`).

## Main declarations

* `Papers.«arxiv-1501.00793».diagForm4`,
  `Papers.«arxiv-1501.00793».isMetricFlowOn_ricci_diagForm4_iff`,
  `Papers.«arxiv-1501.00793».quasiConvergesTo_of_eventually_lieLeftInvariantMetric`
* `Papers.«arxiv-1501.00793».ricciFlowA1`,
  `Papers.«arxiv-1501.00793».eq_ricciFlowWeightsA1_of_ode`,
  `Papers.«arxiv-1501.00793».theorem_A1_quasiConvergesClass`
* `Papers.«arxiv-1501.00793».matLambdaA2`, `Papers.«arxiv-1501.00793».ricciFlowA2`,
  `Papers.«arxiv-1501.00793».eq_ricciFlowWeightsA2_of_ode`,
  `Papers.«arxiv-1501.00793».a2_printed_lambda_counterexample`,
  `Papers.«arxiv-1501.00793».lemma_3_1_A2`, `Papers.«arxiv-1501.00793».theorem_3_1_A2`

## Source correspondence

* `main.tex`, Sections 2–3 (lines 158–286).
-/

@[expose] public noncomputable section

open Bundle FiberBundle Filter Function Manifold MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

/-! ### 1. Shared 4D Diagonal-Metric, Transition, and Asymptotic Helpers -/

section Shared4DHelpers

/-- Diagonal bilinear form `A ω¹⊗ω¹ + B ω²⊗ω² + C ω³⊗ω³ + D ω⁴⊗ω⁴` in a 4-frame `α`. -/
def diagForm4 {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α : Module.Basis (Fin 4) ℝ L) (A B C D : ℝ) : LinearMap.BilinForm ℝ L :=
  diagBasisBilin α ![A, B, C, D]

theorem diagForm4_def {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α : Module.Basis (Fin 4) ℝ L) (A B C D : ℝ) :
    diagForm4 α A B C D = diagBasisBilin α ![A, B, C, D] := rfl

/-- Strictly positive weights `(A, B, C, D)` give `IsInnerProductForm (diagForm4 α A B C D)`. -/
theorem isInnerProductForm_diagForm4 {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α : Module.Basis (Fin 4) ℝ L) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    IsInnerProductForm (diagForm4 α A B C D) := by
  refine isInnerProductForm_diagBasisBilin α fun i ↦ ?_
  fin_cases i <;> assumption

/-- Smoothness of `diagForm4 α (A t) (B t) (C t) (D t) u v` when `A, B, C, D` are `C^∞` on `U`. -/
theorem contDiffOn_diagForm4 {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α : Module.Basis (Fin 4) ℝ L) {A B C D : ℝ → ℝ} {U : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hC : ContDiffOn ℝ ∞ C U) (hD : ContDiffOn ℝ ∞ D U) (u v : L) :
    ContDiffOn ℝ ∞ (fun t ↦ diagForm4 α (A t) (B t) (C t) (D t) u v) U := by
  have hfun : (fun t ↦ diagForm4 α (A t) (B t) (C t) (D t) u v) =
      fun t ↦ A t * (α.repr u 0 * α.repr v 0) + B t * (α.repr u 1 * α.repr v 1) +
        C t * (α.repr u 2 * α.repr v 2) + D t * (α.repr u 3 * α.repr v 3) := by
    funext t
    simp [diagForm4_def, diagBasisBilin_def, Fin.sum_univ_four]
    ring
  rw [hfun]
  exact (((hA.mul contDiffOn_const).add (hB.mul contDiffOn_const)).add
    (hC.mul contDiffOn_const)).add (hD.mul contDiffOn_const)

/-- Four-dimensional diagonal difference formula in a common frame `α` for `diagForm4`. -/
theorem lieBilinDiffNormSq_diagForm4 {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (α : Module.Basis (Fin 4) ℝ L)
    (A B C D A1 B1 C1 D1 : ℝ) (hb : IsInnerProductForm (diagForm4 α A B C D)) :
    lieBilinDiffNormSq (diagForm4 α A1 B1 C1 D1) (diagForm4 α A B C D) hb =
      ((A - A1) / A) ^ 2 + ((B - B1) / B) ^ 2 + ((C - C1) / C) ^ 2 + ((D - D1) / D) ^ 2 :=
  lieBilinDiffNormSq_diagBasisBilin_four α A B C D A1 B1 C1 D1 hb

/-- Diagonal Ricci flow ODE characterization directly in `diagForm4 α (A t) (B t) (C t) (D t)`. -/
theorem isMetricFlowOn_ricci_diagForm4_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (α : Module.Basis (Fin 4) ℝ L) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hw : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
        (fun t ↦ diagForm4 α (A t) (B t) (C t) (D t)) s
        (fun t ht ↦ isInnerProductForm_diagForm4 α
          (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) ↔
      ∀ t (ht : t ∈ s),
        (∀ i j : Fin 4, i ≠ j →
          LieAlgebra.ricciOfForm (diagForm4 α (A t) (B t) (C t) (D t))
            (isInnerProductForm_diagForm4 α
              (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2)
            (α i) (α j) = 0) ∧
        HasDerivAt A (-2 * LieAlgebra.ricciOfForm (diagForm4 α (A t) (B t) (C t) (D t))
          (isInnerProductForm_diagForm4 α
            (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) (α 0) (α 0)) t ∧
        HasDerivAt B (-2 * LieAlgebra.ricciOfForm (diagForm4 α (A t) (B t) (C t) (D t))
          (isInnerProductForm_diagForm4 α
            (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) (α 1) (α 1)) t ∧
        HasDerivAt C (-2 * LieAlgebra.ricciOfForm (diagForm4 α (A t) (B t) (C t) (D t))
          (isInnerProductForm_diagForm4 α
            (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) (α 2) (α 2)) t ∧
        HasDerivAt D (-2 * LieAlgebra.ricciOfForm (diagForm4 α (A t) (B t) (C t) (D t))
          (isInnerProductForm_diagForm4 α
            (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) (α 3) (α 3)) t := by
  have hw' : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i := fun t ht i ↦ by
    fin_cases i
    · exact (hw t ht).1
    · exact (hw t ht).2.1
    · exact (hw t ht).2.2.1
    · exact (hw t ht).2.2.2
  have h := isMetricFlowOn_ricci_diagBasisBilin_iff α (fun t ↦ ![A t, B t, C t, D t]) s hw'
  have h' : LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
      (fun t ↦ diagForm4 α (A t) (B t) (C t) (D t)) s
      (fun t ht ↦ isInnerProductForm_diagForm4 α
        (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) ↔ _ := h
  rw [h']
  refine forall₂_congr fun t ht ↦ ?_
  constructor
  · rintro ⟨hoff, hdiag⟩
    exact ⟨hoff, hdiag 0, hdiag 1, hdiag 2, hdiag 3⟩
  · rintro ⟨hoff, h0, h1, h2, h3⟩
    refine ⟨hoff, fun i ↦ ?_⟩
    fin_cases i <;> assumption

/-- Unipotent lower-triangular `4 × 4` matrix with bottom row `(a, b, c, 1)`. -/
def matLowerTri4 (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![a, b, c, 1]]

@[simp] theorem matLowerTri4_apply (a b c : ℝ) (i j : Fin 4) :
    matLowerTri4 a b c i j =
      (![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![a, b, c, 1]] : Fin 4 → Fin 4 → ℝ) i j :=
  rfl

/-- Exact 7-term Frobenius norm expansion for a unipotent lower-triangular transition
`α i = ∑ k, matLowerTri4 a b c i k • β k`. -/
theorem lieBilinDiffNormSq_lowerTri4_eq {L : Type*} [AddCommGroup L] [Module ℝ L]
    [FiniteDimensional ℝ L] (α β : Module.Basis (Fin 4) ℝ L) (a b c : ℝ)
    (hα : ∀ i, α i = ∑ k, matLowerTri4 a b c i k • β k)
    (A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagForm4 α A B C D)) :
    lieBilinDiffNormSq (diagForm4 β ABar BBar CBar DBar) (diagForm4 α A B C D) hb =
      ((A - ABar) / A) ^ 2 + ((B - BBar) / B) ^ 2 + ((C - CBar) / C) ^ 2 +
        2 * (ABar * a) ^ 2 / (A * D) + 2 * (BBar * b) ^ 2 / (B * D) +
        2 * (CBar * c) ^ 2 / (C * D) +
        ((a ^ 2 * ABar + b ^ 2 * BBar + c ^ 2 * CBar + DBar - D) / D) ^ 2 := by
  have h := lieBilinDiffNormSq_frameTransform_four α β (matLowerTri4 a b c) hα
    A B C D ABar BBar CBar DBar hb
  have h' : lieBilinDiffNormSq (diagForm4 β ABar BBar CBar DBar)
      (diagForm4 α A B C D) hb = _ := h
  rw [h']
  simp only [Fin.sum_univ_four, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    matLowerTri4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  norm_num; ring

/-- A function on `Ioi (-δ)` with zero derivative everywhere is constant. -/
theorem eq_of_hasDerivAt_zero_Ioi {f : ℝ → ℝ} {δ : ℝ}
    (hf : ∀ x ∈ Set.Ioi (-δ), HasDerivAt f 0 x) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Ioi (-δ)) (ht : t ∈ Set.Ioi (-δ)) : f t = f t₀ := by
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun x hx ↦ (hf x (lt_of_lt_of_le ht hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (lt_of_lt_of_le ht hx.1.le))
    have hne : t₀ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : f t₀ - f t = 0 := by simpa [hne] using hξ.symm
    linarith
  · rfl
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt
      (fun x hx ↦ (hf x (lt_of_lt_of_le ht₀ hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (lt_of_lt_of_le ht₀ hx.1.le))
    have hne : t - t₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hsub : f t - f t₀ = 0 := by simpa [hne] using hξ.symm
    linarith

/-- A function on `[0, t₁]` with zero derivative everywhere on `[0, t₁]` satisfies
`f t₁ = f 0`. -/
theorem solv_eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hf : ∀ x ∈ Set.Icc 0 t₁, HasDerivAt f 0 x) : f t₁ = f 0 := by
  rcases eq_or_lt_of_le ht₁ with rfl | hlt
  · rfl
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x ⟨hx.1.le, hx.2.le⟩)
    have hne : t₁ ≠ 0 := hlt.ne'
    have hsub : f t₁ - f 0 = 0 := by simpa [hne] using hξ.symm
    linarith

/-- A function on `[0, ∞)` with zero derivative everywhere on `[0, ∞)` satisfies
`f t = f 0`. -/
theorem solv_eq_of_hasDerivAt_zero_Ici {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f 0 x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    f t = f 0 :=
  solv_eq_of_hasDerivAt_zero_Icc ht fun x hx ↦ hf x hx.1

/-- A function on `[0, t₁]` with nonpositive derivative on `[0, t₁]` satisfies `f t₁ ≤ f 0`. -/
theorem le_of_hasDerivAt_nonpos_Icc {f f' : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hf : ∀ x ∈ Set.Icc 0 t₁, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc 0 t₁, f' x ≤ 0) : f t₁ ≤ f 0 := by
  rcases eq_or_lt_of_le ht₁ with rfl | hlt
  · rfl
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x ⟨hx.1.le, hx.2.le⟩)
    have hdiv : (f t₁ - f 0) / (t₁ - 0) ≤ 0 := hξ ▸ hf' ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv (sub_pos.mpr hlt).le
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne'), sub_nonpos] at hmul

/-- A function on `[0, t₁]` with nonnegative derivative on `[0, t₁]` satisfies `f 0 ≤ f t₁`. -/
theorem ge_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hf : ∀ x ∈ Set.Icc 0 t₁, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc 0 t₁, 0 ≤ f' x) : f 0 ≤ f t₁ := by
  have h := le_of_hasDerivAt_nonpos_Icc ht₁ (f := fun x ↦ -f x) (f' := fun x ↦ -f' x)
    (fun x hx ↦ (hf x hx).neg) (fun x hx ↦ neg_nonpos.mpr (hf' x hx))
  linarith

/-- If `f, g ≥ 0` eventually and `f + g → 0`, then `f → 0` and `g → 0`. -/
theorem tendsto_zero_of_add_nonneg {f g : ℝ → ℝ}
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) (hg : ∀ᶠ t in atTop, 0 ≤ g t)
    (hsum : Tendsto (fun t ↦ f t + g t) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum hf ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum hg ?_⟩
  · filter_upwards [hg] with t ht; linarith
  · filter_upwards [hf] with t ht; linarith

/-- `c / (d + m * t) → 0` as `t → ∞` whenever `m ≠ 0`. -/
theorem tendsto_div_linear_atTop (c d m : ℝ) (hm : m ≠ 0) :
    Tendsto (fun t : ℝ ↦ c / (d + m * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ |d + m * t|) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    refine ⟨(|B| + |d|) / |m| + 1, fun t ht ↦ ?_⟩
    have hm_pos : 0 < |m| := abs_pos.mpr hm
    have hnonneg : 0 ≤ (|B| + |d|) / |m| := by positivity
    have ht_pos : 0 < t := by linarith
    have hmul : |B| + |d| < |m| * t := by
      have h1 := (div_lt_iff₀ hm_pos).mp (by linarith : (|B| + |d|) / |m| < t)
      linarith
    have htri : |m * t| ≤ |d + m * t| + |d| := by
      simpa [sub_eq_add_neg] using abs_sub_le (d + m * t) 0 d
    rw [abs_mul, abs_of_pos ht_pos] at htri
    linarith [le_abs_self B]
  have hnorm : Tendsto (fun t : ℝ ↦ ‖c / (d + m * t)‖) atTop (𝓝 0) := by
    simp only [Real.norm_eq_abs, abs_div]
    exact tendsto_const_nhds.div_atTop hlin
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- L'Hôpital-type limit: if `f'(t) → L` as `t → ∞`, then `f(t)/t → L`. -/
theorem tendsto_div_of_deriv_tendsto {f : ℝ → ℝ} {T₀ L : ℝ}
    (hf_deriv : ∀ t ≥ T₀, HasDerivAt f (deriv f t) t)
    (hlim : Tendsto (deriv f) atTop (𝓝 L)) :
    Tendsto (fun t ↦ f t / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hlim (ε / 2) (half_pos hε)
  let T := max (max T₀ T₁) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K := |f T - L * T|
  refine ⟨max T (2 * K / ε + 1), fun t ht ↦ ?_⟩
  have ht_ge_T : T ≤ t := le_trans (le_max_left _ _) ht
  have ht_ge_K : 2 * K / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le hT_pos ht_ge_T
  rcases eq_or_lt_of_le ht_ge_T with rfl | ht_gt_T
  · rw [Real.dist_eq, show f T / T - L = (f T - L * T) / T by field_simp [hT_pos.ne'],
      abs_div, abs_of_pos hT_pos]
    have h1 : 2 * K / ε < T := by linarith
    have h2 : 2 * K < T * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hT_pos]; linarith [abs_nonneg (f T - L * T)]
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht_gt_T
      (fun x hx ↦ (hf_deriv x ((le_trans (le_max_left _ _) (le_max_left _ _)).trans
        hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf_deriv x ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hx.1.le))
    have hξ_ge : T₁ ≤ ξ :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hξ_mem.1.le
    have hd_ξ := hT₁ ξ hξ_ge
    rw [Real.dist_eq] at hd_ξ
    have hdiff : f t - f T = deriv f ξ * (t - T) := by
      have hne : t - T ≠ 0 := sub_ne_zero.mpr ht_gt_T.ne'
      exact (div_eq_iff hne).mp hξ_eq.symm
    have hdecomp : f t / t - L = (f T - L * T) / t + (deriv f ξ - L) * ((t - T) / t) := by
      field_simp [ht_pos.ne']; linarith
    have hterm1 : |(f T - L * T) / t| < ε / 2 := by
      rw [abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
      have h1 : 2 * K / ε < t := by linarith
      have h2 : 2 * K < t * ε := (div_lt_iff₀ hε).mp h1
      linarith [abs_nonneg (f T - L * T)]
    have hterm2 : |(deriv f ξ - L) * ((t - T) / t)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos (div_pos (sub_pos.mpr ht_gt_T) ht_pos)]
      have hfrac : (t - T) / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
      nlinarith [abs_nonneg (deriv f ξ - L), div_nonneg (sub_nonneg.mpr ht_gt_T.le) ht_pos.le]
    rw [Real.dist_eq, hdecomp]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- `((1 + κBar * t) / (1 + κ * t)) ^ p → (κBar / κ) ^ p` as `t → ∞` (`κ, κBar > 0`). -/
theorem tendsto_linear_ratio_rpow {κBar κ p : ℝ} (hκBar : 0 < κBar) (hκ : 0 < κ) :
    Tendsto (fun t : ℝ ↦ ((1 + κBar * t) / (1 + κ * t)) ^ p) atTop (𝓝 ((κBar / κ) ^ p)) := by
  have hlin : Tendsto (fun t : ℝ ↦ (1 + κBar * t) / (1 + κ * t)) atTop (𝓝 (κBar / κ)) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 / t + κBar) atTop (𝓝 (0 + κBar)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have h2 : Tendsto (fun t : ℝ ↦ 1 / t + κ) atTop (𝓝 (0 + κ)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have h3 := h1.div h2 (by linarith)
    rw [zero_add, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply]
    field_simp [ht.ne']
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hκBar hκ).ne')).tendsto.comp hlin

/-- Characterize `QuasiConvergesTo g₁ g₂` when `g₁, g₂` eventually equal left-invariant metrics
whose squared difference norm eventually agrees with `rhs t`. -/
theorem quasiConvergesTo_of_eventually_lieLeftInvariantMetric
    {G : Type*} [TopologicalSpace G] [ChartedSpace (E3 × ℝ) G] [Group G] [LieGroup I4Solv ∞ G]
    {g₁ g₂ : ℝ → ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ) (fun x : G ↦ TangentSpace I4Solv x)}
    {b₁ b₂ : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I4Solv G)}
    {rhs : ℝ → ℝ}
    (hb₁ : ∀ᶠ t in atTop, IsInnerProductForm (b₁ t))
    (hb₂ : ∀ᶠ t in atTop, IsInnerProductForm (b₂ t))
    (hg₁ : ∀ᶠ t in atTop, ∀ h : IsInnerProductForm (b₁ t),
      g₁ t = lieLeftInvariantMetric (I := I4Solv) (b₁ t) h)
    (hg₂ : ∀ᶠ t in atTop, ∀ h : IsInnerProductForm (b₂ t),
      g₂ t = lieLeftInvariantMetric (I := I4Solv) (b₂ t) h)
    (hrhs : ∀ᶠ t in atTop, ∀ (_ : IsInnerProductForm (b₁ t)) (h₂ : IsInnerProductForm (b₂ t)),
      lieBilinDiffNormSq (b₁ t) (b₂ t) h₂ = rhs t) :
    QuasiConvergesTo (I := I4Solv) g₁ g₂ ↔ Tendsto rhs atTop (𝓝 0) := by
  classical
  obtain ⟨t₁, ht₁⟩ := hb₁.exists
  obtain ⟨t₂, ht₂⟩ := hb₂.exists
  let b₁' : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I4Solv G) :=
    fun t ↦ if IsInnerProductForm (b₁ t) then b₁ t else b₁ t₁
  let b₂' : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I4Solv G) :=
    fun t ↦ if IsInnerProductForm (b₂ t) then b₂ t else b₂ t₂
  have hb₁' : ∀ t, IsInnerProductForm (b₁' t) := fun t ↦ by
    dsimp [b₁']; split_ifs with h
    · exact h
    · exact ht₁
  have hb₂' : ∀ t, IsInnerProductForm (b₂' t) := fun t ↦ by
    dsimp [b₂']; split_ifs with h
    · exact h
    · exact ht₂
  have hmetric_congr : ∀ {x y : LinearMap.BilinForm ℝ (GroupLieAlgebra I4Solv G)}
      {hx : IsInnerProductForm x} {hy : IsInnerProductForm y},
      x = y → lieLeftInvariantMetric (I := I4Solv) x hx =
        lieLeftInvariantMetric (I := I4Solv) y hy := by
    rintro x _ hx hy rfl; rfl
  have hnorm_congr : ∀ {x₁ y₁ x₂ y₂ : LinearMap.BilinForm ℝ (GroupLieAlgebra I4Solv G)}
      {hx₂ : IsInnerProductForm x₂} {hy₂ : IsInnerProductForm y₂},
      x₁ = y₁ → x₂ = y₂ → lieBilinDiffNormSq x₁ x₂ hx₂ = lieBilinDiffNormSq y₁ y₂ hy₂ := by
    rintro x₁ _ x₂ _ hx₂ hy₂ rfl rfl; rfl
  have hcongr₁ : ∀ᶠ t in atTop,
      g₁ t = lieLeftInvariantMetric (I := I4Solv) (b₁' t) (hb₁' t) := by
    filter_upwards [hb₁, hg₁] with t hbt hgt
    have heq : b₁' t = b₁ t := ite_eq_left_iff.mpr fun h ↦ absurd hbt h
    exact (hgt hbt).trans (hmetric_congr heq.symm)
  have hcongr₂ : ∀ᶠ t in atTop,
      g₂ t = lieLeftInvariantMetric (I := I4Solv) (b₂' t) (hb₂' t) := by
    filter_upwards [hb₂, hg₂] with t hbt hgt
    have heq : b₂' t = b₂ t := ite_eq_left_iff.mpr fun h ↦ absurd hbt h
    exact (hgt hbt).trans (hmetric_congr heq.symm)
  rw [quasiConvergesTo_congr_atTop hcongr₁ hcongr₂,
    quasiConvergesTo_lieLeftInvariantMetric_iff b₁' b₂' hb₁' hb₂']
  refine tendsto_congr' ?_
  filter_upwards [hb₁, hb₂, hrhs] with t hbt₁ hbt₂ hr
  have heq₁ : b₁' t = b₁ t := ite_eq_left_iff.mpr fun h ↦ absurd hbt₁ h
  have heq₂ : b₂' t = b₂ t := ite_eq_left_iff.mpr fun h ↦ absurd hbt₂ h
  exact (hnorm_congr heq₁ heq₂).trans (hr hbt₁ hbt₂)

end Shared4DHelpers

/-! ### 2. Class A1 (`U1[1,1,1]`, Section 2) -/

section ClassA1

/-- On `GroupA1` (`ℝ⁴`), the Ricci curvature of every left-invariant diagonal metric
`diagForm4 basisA1 lam1 lam2 lam3 lam4` (`lamᵢ > 0`) vanishes identically. -/
theorem ricciOfForm_diagForm4_A1 {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) (i j : Fin 4) :
    LieAlgebra.ricciOfForm (diagForm4 basisA1 lam1 lam2 lam3 lam4)
      (isInnerProductForm_diagForm4 basisA1 h1 h2 h3 h4) (basisA1 i) (basisA1 j) = 0 := by
  have h := ricciOfForm_diagBasisBilin_apply basisA1 (solvStructConst matA1)
    (bracket_solvBasis4 matA1) (w := ![lam1, lam2, lam3, lam4])
    (hw := fun p ↦ by fin_cases p <;> assumption) i j
  have h' : LieAlgebra.ricciOfForm (diagForm4 basisA1 lam1 lam2 lam3 lam4)
      (isInnerProductForm_diagForm4 basisA1 h1 h2 h3 h4) (basisA1 i) (basisA1 j) = _ := h
  rw [h']; simp [koszulChristoffel_def]

/-- Constant-in-time weights `(lam1, lam2, lam3, lam4)` solve the Lie-algebraic Ricci flow on
`GroupA1` for all `t ∈ ℝ`. -/
theorem isMetricFlowOn_A1 {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
      (fun _ : ℝ ↦ diagForm4 basisA1 lam1 lam2 lam3 lam4) Set.univ
      (fun _ _ ↦ isInnerProductForm_diagForm4 basisA1 h1 h2 h3 h4) := by
  refine (isMetricFlowOn_ricci_diagForm4_iff basisA1 (fun _ ↦ lam1) (fun _ ↦ lam2)
    (fun _ ↦ lam3) (fun _ ↦ lam4) Set.univ (fun _ _ ↦ ⟨h1, h2, h3, h4⟩)).mpr fun t _ ↦ ?_
  refine ⟨fun i j _ ↦ ricciOfForm_diagForm4_A1 h1 h2 h3 h4 i j, ?_, ?_, ?_, ?_⟩
  · rw [ricciOfForm_diagForm4_A1 h1 h2 h3 h4]; simpa using hasDerivAt_const t lam1
  · rw [ricciOfForm_diagForm4_A1 h1 h2 h3 h4]; simpa using hasDerivAt_const t lam2
  · rw [ricciOfForm_diagForm4_A1 h1 h2 h3 h4]; simpa using hasDerivAt_const t lam3
  · rw [ricciOfForm_diagForm4_A1 h1 h2 h3 h4]; simpa using hasDerivAt_const t lam4

/-- Constant left-invariant Ricci flow family `g(t) ≡ diagForm4 basisA1 lam1 lam2 lam3 lam4` on
`GroupA1`. -/
def ricciFlowA1 {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) (t : ℝ) :
    ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ) (fun x : GroupA1 ↦ TangentSpace I4Solv x) :=
  lieMetricFamilyOn (I := I4Solv) (fun _ ↦ diagForm4 basisA1 lam1 lam2 lam3 lam4) (Set.Ioi (-1))
    (fun _ _ ↦ isInnerProductForm_diagForm4 basisA1 h1 h2 h3 h4)
    (lieLeftInvariantMetric (I := I4Solv) (diagForm4 basisA1 lam1 lam2 lam3 lam4)
      (isInnerProductForm_diagForm4 basisA1 h1 h2 h3 h4)) t

/-- `ricciFlowA1` solves the smooth Ricci flow on `GroupA1` for all `t ∈ [0, ∞)`. -/
theorem isSmoothRicciFlowOn_ricciFlowA1 {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn (ricciFlowA1 h1 h2 h3 h4) (Set.Ici 0) :=
  isSmoothRicciFlowOn_Ici_of_lieMetricFlow (δ := 1) zero_lt_one _ _
    (fun u v ↦ contDiffOn_diagForm4 basisA1 contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const u v)
    (fun t _ ↦ isMetricFlowOn_A1 h1 h2 h3 h4 t trivial)

/-- Uniqueness on `[0, ∞)`: any solution `(A, B, C, D)` of the **A1** Ricci flow ODEs on
`[0, ∞)` with initial values `(lam1, lam2, lam3, lam4)` is identically constant. -/
theorem eq_ricciFlowWeightsA1_of_ode {lam1 lam2 lam3 lam4 : ℝ}
    {A B C D : ℝ → ℝ}
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt A 0 t ∧ HasDerivAt B 0 t ∧ HasDerivAt C 0 t ∧ HasDerivAt D 0 t) :
    ∀ t ∈ Set.Ici (0 : ℝ), A t = lam1 ∧ B t = lam2 ∧ C t = lam3 ∧ D t = lam4 := by
  intro t ht
  exact ⟨(solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).1) ht).trans h0.1,
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.1) ht).trans h0.2.1,
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.2.1) ht).trans h0.2.2.1,
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.2.2) ht).trans h0.2.2.2⟩

/-- **Section 2 (`A1`, `main.tex:160`)**: on `GroupA1`, the Ricci flow is trivial and `[g]` is
`0`-dimensional (`gBar ∈ [g]` iff `lamBarᵢ = lamᵢ` for `i = 1, 2, 3, 4`). -/
theorem theorem_A1_quasiConvergesClass {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA1 hb1 hb2 hb3 hb4) (ricciFlowA1 h1 h2 h3 h4) ↔
      lamBar1 = lam1 ∧ lamBar2 = lam2 ∧ lamBar3 = lam3 ∧ lamBar4 = lam4 := by
  let c0 : ℝ := ((lam1 - lamBar1) / lam1) ^ 2 + ((lam2 - lamBar2) / lam2) ^ 2 +
    ((lam3 - lamBar3) / lam3) ^ 2 + ((lam4 - lamBar4) / lam4) ^ 2
  rw [quasiConvergesTo_of_eventually_lieLeftInvariantMetric (rhs := fun _ ↦ c0)
    (Filter.Eventually.of_forall fun _ ↦ isInnerProductForm_diagForm4 basisA1 hb1 hb2 hb3 hb4)
    (Filter.Eventually.of_forall fun _ ↦ isInnerProductForm_diagForm4 basisA1 h1 h2 h3 h4)
    (by filter_upwards [eventually_gt_atTop (-1 : ℝ)] with t ht _
        exact lieMetricFamilyOn_of_mem _ _ _ _ ht)
    (by filter_upwards [eventually_gt_atTop (-1 : ℝ)] with t ht _
        exact lieMetricFamilyOn_of_mem _ _ _ _ ht)
    (by filter_upwards with t _ hbt
        exact lieBilinDiffNormSq_diagForm4 basisA1 lam1 lam2 lam3 lam4
          lamBar1 lamBar2 lamBar3 lamBar4 hbt),
    tendsto_const_nhds_iff]
  constructor
  · intro hsum
    have hsq1 : ((lam1 - lamBar1) / lam1) ^ 2 = 0 := by
      dsimp [c0] at hsum
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3), sq_nonneg ((lam4 - lamBar4) / lam4)]
    have hsq2 : ((lam2 - lamBar2) / lam2) ^ 2 = 0 := by
      dsimp [c0] at hsum
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3), sq_nonneg ((lam4 - lamBar4) / lam4)]
    have hsq3 : ((lam3 - lamBar3) / lam3) ^ 2 = 0 := by
      dsimp [c0] at hsum
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3), sq_nonneg ((lam4 - lamBar4) / lam4)]
    have hsq4 : ((lam4 - lamBar4) / lam4) ^ 2 = 0 := by
      dsimp [c0] at hsum
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3), sq_nonneg ((lam4 - lamBar4) / lam4)]
    have hd1 : lam1 - lamBar1 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq1)).resolve_right h1.ne'
    have hd2 : lam2 - lamBar2 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq2)).resolve_right h2.ne'
    have hd3 : lam3 - lamBar3 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq3)).resolve_right h3.ne'
    have hd4 : lam4 - lamBar4 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq4)).resolve_right h4.ne'
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; simp [c0]

end ClassA1

/-! ### 3. Class A2 (`U1[1,1,1]`, Section 3) -/

section ClassA2

/-- Diagonalizing frame matrix `Λ` for class **A2** (`main.tex:170–175`, with `(3,4)` entry `0` as
in `main.tex:239,301` so that `det Λ = 1`, `Λ * Λ'⁻¹ = A`, and `Y` preserves brackets for all
`(a4, a5, a6) ∈ ℝ³`). -/
def matLambdaA2 (a4 a5 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  matLowerTri4 a4 a5 a6

theorem matLambdaA2_def (a4 a5 a6 : ℝ) :
    matLambdaA2 a4 a5 a6 = matLowerTri4 a4 a5 a6 := rfl

@[simp] theorem det_matLambdaA2 (a4 a5 a6 : ℝ) :
    (matLambdaA2 a4 a5 a6).det = 1 := by
  simp [matLambdaA2_def, matLowerTri4_apply, Matrix.det_succ_row_zero, Fin.sum_univ_four,
    Fin.sum_univ_three, Fin.sum_univ_two]

theorem isUnit_det_matLambdaA2 (a4 a5 a6 : ℝ) : IsUnit (matLambdaA2 a4 a5 a6).det := by
  rw [det_matLambdaA2]; exact isUnit_one

/-- Transition matrix `A` from frame `β` to frame `α` in Section 3.2 (`main.tex:236–241`). -/
def matTransitionA2 (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  matLowerTri4 a b c

@[simp] theorem det_matTransitionA2 (a b c : ℝ) :
    (matTransitionA2 a b c).det = 1 := det_matLambdaA2 a b c

theorem isUnit_det_matTransitionA2 (a b c : ℝ) : IsUnit (matTransitionA2 a b c).det :=
  isUnit_det_matLambdaA2 a b c

/-- Exact transition identity `Λ * Λ'⁻¹ = A` (`main.tex:229–241`) with
`a = a4 - a4'`, `b = a5 - a5'`, `c = a6 - a6'`. -/
theorem matLambdaA2_mul_inv (a4 a5 a6 a4' a5' a6' : ℝ) :
    matLambdaA2 a4 a5 a6 * (matLambdaA2 a4' a5' a6')⁻¹ =
      matTransitionA2 (a4 - a4') (a5 - a5') (a6 - a6') := by
  have hinv : (matLambdaA2 a4' a5' a6')⁻¹ = matLowerTri4 (-a4') (-a5') (-a6') := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matLambdaA2_def, matLowerTri4_apply, Matrix.mul_apply, Fin.sum_univ_four]
  rw [hinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matLambdaA2_def, matTransitionA2, matLowerTri4_apply, Matrix.mul_apply,
      Fin.sum_univ_four] <;>
    ring

/-- Adapted left-invariant frame `α = (Y₁, Y₂, Y₃, Y₄)` on `GroupA2 k` (`main.tex:168`). -/
def frameA2 (k a4 a5 a6 : ℝ) :
    Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Solv (GroupA2 k)) :=
  frameTransform (basisA2 k) (matLambdaA2 a4 a5 a6) (isUnit_det_matLambdaA2 a4 a5 a6)

/-- `frameA2 k a4 a5 a6` has the exact same Lie brackets and structure constants as `basisA2 k`. -/
theorem bracket_frameA2 (k a4 a5 a6 : ℝ) (i j : Fin 4) :
    ⁅frameA2 k a4 a5 a6 i, frameA2 k a4 a5 a6 j⁆ =
      ∑ r : Fin 4, solvStructConst (matA2 k) i j r • frameA2 k a4 a5 a6 r := by
  refine frameTransform_lie_bracket (basisA2 k) (solvStructConst (matA2 k))
    (bracket_solvBasis4 (matA2 k)) (matLambdaA2 a4 a5 a6) (isUnit_det_matLambdaA2 a4 a5 a6) ?_ i j
  intro p q
  fin_cases p <;> fin_cases q <;>
    simp [matLambdaA2_def, matLowerTri4_apply, Fin.sum_univ_four, solvStructConst_def, matA2_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      add_lie, lie_add, smul_lie, lie_smul]

private theorem koszulChristoffel_matA2_eval (k A B C D : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (i j p : Fin 4) :
    koszulChristoffel (solvStructConst (matA2 k)) ![A, B, C, D] i j p =
      if i = 0 ∧ j = 3 ∧ p = 0 then k
      else if i = 0 ∧ j = 0 ∧ p = 3 then -k * A / D
      else if i = 1 ∧ j = 3 ∧ p = 1 then -k - 1
      else if i = 1 ∧ j = 1 ∧ p = 3 then (k + 1) * B / D
      else if i = 2 ∧ j = 3 ∧ p = 2 then 1
      else if i = 2 ∧ j = 2 ∧ p = 3 then -C / D
      else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases p <;>
    simp only [koszulChristoffel_def, solvStructConst_def, matA2_def] <;>
    norm_num <;>
    field_simp [hA.ne', hB.ne', hC.ne'] <;>
    first | ring1 | (ring_nf; simp)

/-- Exact Koszul Ricci curvature on `GroupA2 k` in `frameA2 k a4 a5 a6` for `diagForm4`:
`Ric_11 = Ric_22 = Ric_33 = 0`, `Ric_44 = -2(k^2 + k + 1)`, and off-diagonal entries vanish. -/
theorem ricciOfForm_diagForm4_A2 (k a4 a5 a6 : ℝ) {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (i j : Fin 4) :
    LieAlgebra.ricciOfForm (diagForm4 (frameA2 k a4 a5 a6) A B C D)
      (isInnerProductForm_diagForm4 (frameA2 k a4 a5 a6) hA hB hC hD)
      (frameA2 k a4 a5 a6 i) (frameA2 k a4 a5 a6 j) =
      if i = 3 ∧ j = 3 then -2 * (k ^ 2 + k + 1) else 0 := by
  have h := ricciOfForm_diagBasisBilin_apply (frameA2 k a4 a5 a6)
    (solvStructConst (matA2 k)) (bracket_frameA2 k a4 a5 a6) (w := ![A, B, C, D])
    (hw := fun p ↦ by fin_cases p <;> assumption) i j
  have h' : LieAlgebra.ricciOfForm (diagForm4 (frameA2 k a4 a5 a6) A B C D)
      (isInnerProductForm_diagForm4 (frameA2 k a4 a5 a6) hA hB hC hD)
      (frameA2 k a4 a5 a6 i) (frameA2 k a4 a5 a6 j) = _ := h
  rw [h']
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_four, koszulChristoffel_matA2_eval k A B C D hA hB hC] <;>
    simp [solvStructConst_def, matA2_def] <;>
    field_simp [hA.ne', hB.ne', hC.ne', hD.ne'] <;>
    ring

/-- **Class A2 Ricci flow ODE (`main.tex:177–180`)**:
`A' = 0`, `B' = 0`, `C' = 0`, `D' = 4(k^2 + k + 1)`. -/
theorem isMetricFlowOn_A2_iff (k a4 a5 a6 : ℝ) (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hw : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    LieAlgebra.IsMetricFlowOn (fun q hq ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm q hq)
        (fun t ↦ diagForm4 (frameA2 k a4 a5 a6) (A t) (B t) (C t) (D t)) s
        (fun t ht ↦ isInnerProductForm_diagForm4 (frameA2 k a4 a5 a6)
          (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2) ↔
      ∀ t ∈ s, HasDerivAt A 0 t ∧ HasDerivAt B 0 t ∧
        HasDerivAt C 0 t ∧ HasDerivAt D (4 * (k ^ 2 + k + 1)) t := by
  rw [isMetricFlowOn_ricci_diagForm4_iff (frameA2 k a4 a5 a6) A B C D s hw]
  refine forall₂_congr fun t ht ↦ ?_
  have hric := fun i j ↦ ricciOfForm_diagForm4_A2 k a4 a5 a6
    (hw t ht).1 (hw t ht).2.1 (hw t ht).2.2.1 (hw t ht).2.2.2 i j
  constructor
  · rintro ⟨_, h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hric 0 0] at h0; simpa using h0
    · rw [hric 1 1] at h1; simpa using h1
    · rw [hric 2 2] at h2; simpa using h2
    · rw [hric 3 3] at h3; norm_num at h3
      convert h3 using 1; ring
  · rintro ⟨hA', hB', hC', hD'⟩
    refine ⟨fun i j hij ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hric i j]; split_ifs with h33
      · exact absurd (h33.1.trans h33.2.symm) hij
      · rfl
    · rw [hric 0 0]; simpa using hA'
    · rw [hric 1 1]; simpa using hB'
    · rw [hric 2 2]; simpa using hC'
    · rw [hric 3 3]; norm_num
      convert hD' using 1; ring

private theorem four_mul_quad_pos (k : ℝ) : 0 < 4 * (k ^ 2 + k + 1) := by
  nlinarith [sq_nonneg (k + 1 / 2)]

/-- Explicit `D(t) = lam4 + 4(k^2 + k + 1) t` for class **A2** (`main.tex:184`). -/
def solA2_D (k lam4 t : ℝ) : ℝ := lam4 + 4 * (k ^ 2 + k + 1) * t

theorem solA2_D_pos {k lam4 t : ℝ}
    (ht : t ∈ Set.Ioi (-(lam4 / (4 * (k ^ 2 + k + 1))))) : 0 < solA2_D k lam4 t := by
  have hc := four_mul_quad_pos k
  have hlt : -t < lam4 / (4 * (k ^ 2 + k + 1)) := neg_lt.mp ht
  have hmul : -t * (4 * (k ^ 2 + k + 1)) < lam4 := (lt_div_iff₀ hc).mp hlt
  dsimp [solA2_D]; linarith

/-- Explicit left-invariant Ricci flow family `g(t)` on `GroupA2 k` (`main.tex:182–185`)
diagonal in `frameA2 k a4 a5 a6` with initial weights `(lam1, lam2, lam3, lam4)`. -/
def ricciFlowA2 (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) (t : ℝ) :
    ContMDiffRiemannianMetric I4Solv ∞ (E3 × ℝ)
      (fun x : GroupA2 k ↦ TangentSpace I4Solv x) :=
  let δ := lam4 / (4 * (k ^ 2 + k + 1))
  let b := fun τ ↦ diagForm4 (frameA2 k a4 a5 a6) lam1 lam2 lam3 (solA2_D k lam4 τ)
  have hb : ∀ τ ∈ Set.Ioi (-δ), IsInnerProductForm (b τ) := fun _ hτ ↦
    isInnerProductForm_diagForm4 _ h1 h2 h3 (solA2_D_pos hτ)
  lieMetricFamilyOn (I := I4Solv) b (Set.Ioi (-δ)) hb
    (lieLeftInvariantMetric (I := I4Solv) (b 0) (hb 0 (neg_lt_zero.mpr
      (div_pos h4 (by nlinarith [sq_nonneg (k + 1 / 2)]))))) t

theorem ricciFlowA2_of_mem (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Set.Ioi (-(lam4 / (4 * (k ^ 2 + k + 1))))) :
    ricciFlowA2 k a4 a5 a6 h1 h2 h3 h4 t =
      lieLeftInvariantMetric (I := I4Solv)
        (diagForm4 (frameA2 k a4 a5 a6) lam1 lam2 lam3 (solA2_D k lam4 t))
        (isInnerProductForm_diagForm4 _ h1 h2 h3 (solA2_D_pos ht)) := by
  dsimp only [ricciFlowA2]
  exact lieMetricFamilyOn_of_mem _ _ _ _ ht

/-- `ricciFlowA2` solves `TauCeti.Manifold.IsSmoothRicciFlowOn` on `GroupA2 k` for all `t ≥ 0`
and all `k : ℝ`. -/
theorem isSmoothRicciFlowOn_ricciFlowA2 (k a4 a5 a6 : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn (ricciFlowA2 k a4 a5 a6 h1 h2 h3 h4) (Set.Ici 0) := by
  let δ := lam4 / (4 * (k ^ 2 + k + 1))
  have hδ : 0 < δ := div_pos h4 (four_mul_quad_pos k)
  refine isSmoothRicciFlowOn_Ici_of_lieMetricFlow hδ _ _ (fun u v ↦ ?_) ?_
  · refine contDiffOn_diagForm4 _ contDiffOn_const contDiffOn_const contDiffOn_const ?_ u v
    exact contDiffOn_const.add (contDiffOn_const.mul contDiff_id.contDiffOn)
  · refine (isMetricFlowOn_A2_iff k a4 a5 a6 (fun _ ↦ lam1) (fun _ ↦ lam2) (fun _ ↦ lam3)
      (solA2_D k lam4) (Set.Ioi (-δ))
      (fun _ hτ ↦ ⟨h1, h2, h3, solA2_D_pos hτ⟩)).mpr fun τ _ ↦ ?_
    refine ⟨hasDerivAt_const τ lam1, hasDerivAt_const τ lam2, hasDerivAt_const τ lam3, ?_⟩
    convert ((hasDerivAt_id' τ).const_mul (4 * (k ^ 2 + k + 1))).const_add lam4 using 1
    · funext s; dsimp [solA2_D]
    · ring

/-- Uniqueness on `[0, ∞)`: any solution `(A, B, C, D)` of the **A2** Ricci flow ODEs on
`[0, ∞)` with initial values `(lam1, lam2, lam3, lam4)` agrees on `[0, ∞)` with
`(lam1, lam2, lam3, solA2_D k lam4 t)`. -/
theorem eq_ricciFlowWeightsA2_of_ode (k : ℝ) {lam1 lam2 lam3 lam4 : ℝ}
    {A B C D : ℝ → ℝ}
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt A 0 t ∧ HasDerivAt B 0 t ∧ HasDerivAt C 0 t ∧
      HasDerivAt D (4 * (k ^ 2 + k + 1)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      A t = lam1 ∧ B t = lam2 ∧ C t = lam3 ∧ D t = solA2_D k lam4 t := by
  intro t ht
  have hD : D t = solA2_D k lam4 t := by
    have hd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun τ ↦ D τ - 4 * (k ^ 2 + k + 1) * τ) 0 s := fun s hs ↦ by
      have h1 := (hode s hs).2.2.2
      have h2 : HasDerivAt (fun τ ↦ 4 * (k ^ 2 + k + 1) * τ) (4 * (k ^ 2 + k + 1)) s := by
        simpa using (hasDerivAt_id' s).const_mul (4 * (k ^ 2 + k + 1))
      simpa only [sub_self] using h1.fun_sub h2
    have hconst := solv_eq_of_hasDerivAt_zero_Ici hd ht
    simp only [mul_zero, sub_zero, h0.2.2.2] at hconst
    dsimp [solA2_D]; linarith
  exact ⟨(solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).1) ht).trans h0.1,
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.1) ht).trans h0.2.1,
    (solv_eq_of_hasDerivAt_zero_Ici (fun s hs ↦ (hode s hs).2.2.1) ht).trans h0.2.2.1, hD⟩

/-- **Source discrepancy (Class A2 printed `Λ`, `main.tex:170–175, 209–221`)**:
the `4 × 4` matrix `M_printed` with third row `(0, 0, 1, 1)` printed in Section 3 has determinant
`1 - a6` (hence is singular when `a6 = 1`), and even at `(a4, a5, a6) = (0, 0, 0)` (where
`det = 1`), the transformed frame `Y i = ∑ r, M_printed 0 0 0 i r • basisA2 k r` fails bracket
preservation `⁅Y 2, Y 3⁆ = ∑ r, solvStructConst (matA2 k) 2 3 r • Y r` for every `k : ℝ`,
whereas `matLambdaA2 a4 a5 a6` (third row `(0, 0, 1, 0)`) has `det = 1`, preserves brackets
(`bracket_frameA2`), and satisfies `Λ * Λ'⁻¹ = matTransitionA2` (`matLambdaA2_mul_inv`). -/
theorem a2_printed_lambda_counterexample (k : ℝ) :
    let M_printed : ℝ → ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun a4 a5 a6 ↦
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![a4, a5, a6, 1]]
    let Y : Fin 4 → GroupLieAlgebra I4Solv (GroupA2 k) :=
      fun i ↦ ∑ r : Fin 4, M_printed 0 0 0 i r • basisA2 k r
    (∀ a4 a5 a6 : ℝ, (M_printed a4 a5 a6).det = 1 - a6) ∧
    (M_printed 0 0 1).det = 0 ∧
    ⁅Y 2, Y 3⁆ ≠ ∑ r : Fin 4, solvStructConst (matA2 k) 2 3 r • Y r ∧
    (∀ a4 a5 a6 : ℝ, (matLambdaA2 a4 a5 a6).det = 1) ∧
    (∀ a4 a5 a6 i j,
      ⁅frameA2 k a4 a5 a6 i, frameA2 k a4 a5 a6 j⁆ =
        ∑ r : Fin 4, solvStructConst (matA2 k) i j r • frameA2 k a4 a5 a6 r) ∧
    (∀ a4 a5 a6 a4' a5' a6',
      matLambdaA2 a4 a5 a6 * (matLambdaA2 a4' a5' a6')⁻¹ =
        matTransitionA2 (a4 - a4') (a5 - a5') (a6 - a6')) := by
  dsimp only
  refine ⟨fun a4 a5 a6 ↦ ?_, ?_, ?_, det_matLambdaA2, bracket_frameA2 k, matLambdaA2_mul_inv⟩
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  · intro heq
    have hL : ⁅∑ r : Fin 4,
          (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1],
            ![(0 : ℝ), 0, 0, 1]]) 2 r • basisA2 k r,
        ∑ r : Fin 4,
          (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1],
            ![(0 : ℝ), 0, 0, 1]]) 3 r • basisA2 k r⁆ = basisA2 k 2 := by
      simp [Fin.sum_univ_four, add_lie]
    have hR : ∑ r : Fin 4, solvStructConst (matA2 k) 2 3 r •
        (∑ s : Fin 4,
          (Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1],
            ![(0 : ℝ), 0, 0, 1]]) r s • basisA2 k s) =
        basisA2 k 2 + basisA2 k 3 := by
      simp [Fin.sum_univ_four, solvStructConst_def, matA2_def]
    rw [hL, hR] at heq
    have h3 : basisA2 k 3 = 0 := by
      have := congrArg (fun v ↦ v - basisA2 k 2) heq
      simpa using this.symm
    exact (basisA2 k).ne_zero 3 h3

/-- **Section 3.2 (`A2`, `main.tex:254–266`)**: Gram matrix law `ḡ_α(t) = A ḡ_β(t) Aᵀ`. -/
theorem gramMatrix_frameA2_transition (k a4 a5 a6 a4' a5' a6' ABar BBar CBar DBar : ℝ) :
    let a := a4 - a4'
    let b := a5 - a5'
    let c := a6 - a6'
    gramMatrix (diagForm4 (frameA2 k a4' a5' a6') ABar BBar CBar DBar) (frameA2 k a4 a5 a6) =
      Matrix.of ![![ABar, 0, 0, ABar * a],
        ![0, BBar, 0, BBar * b],
        ![0, 0, CBar, CBar * c],
        ![ABar * a, BBar * b, CBar * c, a ^ 2 * ABar + b ^ 2 * BBar + c ^ 2 * CBar + DBar]] := by
  have hrel := (frameTransform_frameTransform (basisA2 k) (matLambdaA2 a4 a5 a6)
    (matLambdaA2 a4' a5' a6') (isUnit_det_matLambdaA2 a4 a5 a6)
    (isUnit_det_matLambdaA2 a4' a5' a6')).2
  rw [matLambdaA2_mul_inv] at hrel
  rw [gramMatrix_frameTransform _ (frameA2 k a4 a5 a6) (frameA2 k a4' a5' a6')
    (matTransitionA2 (a4 - a4') (a5 - a5') (a6 - a6')) hrel, diagForm4_def,
    gramMatrix_diagBasisBilin]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matTransitionA2, matLowerTri4_apply, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals ring

/-- **Section 3.2 (`A2`, `main.tex:279–280`)**: exact 7-term Frobenius norm expansion between
metrics diagonal in `frameA2 k a4' a5' a6'` and `frameA2 k a4 a5 a6`. -/
theorem lieBilinDiffNormSq_frameA2_transition (k a4 a5 a6 a4' a5' a6' : ℝ)
    (A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm (diagForm4 (frameA2 k a4 a5 a6) A B C D)) :
    let a := a4 - a4'
    let b := a5 - a5'
    let c := a6 - a6'
    lieBilinDiffNormSq (diagForm4 (frameA2 k a4' a5' a6') ABar BBar CBar DBar)
        (diagForm4 (frameA2 k a4 a5 a6) A B C D) hb =
      ((A - ABar) / A) ^ 2 + ((B - BBar) / B) ^ 2 + ((C - CBar) / C) ^ 2 +
        2 * (ABar * a) ^ 2 / (A * D) + 2 * (BBar * b) ^ 2 / (B * D) +
        2 * (CBar * c) ^ 2 / (C * D) +
        ((a ^ 2 * ABar + b ^ 2 * BBar + c ^ 2 * CBar + DBar - D) / D) ^ 2 := by
  have hrel := (frameTransform_frameTransform (basisA2 k) (matLambdaA2 a4 a5 a6)
    (matLambdaA2 a4' a5' a6') (isUnit_det_matLambdaA2 a4 a5 a6)
    (isUnit_det_matLambdaA2 a4' a5' a6')).2
  rw [matLambdaA2_mul_inv] at hrel
  exact lieBilinDiffNormSq_lowerTri4_eq (frameA2 k a4 a5 a6) (frameA2 k a4' a5' a6')
    (a4 - a4') (a5 - a5') (a6 - a6') hrel A B C D ABar BBar CBar DBar hb

/-- **Theorem 3.1 (`A2`, `main.tex:269`)**: across any two diagonalizing frames
`α = frameA2 k a4 a5 a6` and `β = frameA2 k a4' a5' a6'`, the quasi-convergence class `[g]` is
a `1`-parameter family (`lamBar1 = lam1 ∧ lamBar2 = lam2 ∧ lamBar3 = lam3` with `lamBar4 > 0`
and `(a4', a5', a6') ∈ ℝ³` free). -/
theorem theorem_3_1_A2 (k a4 a5 a6 a4' a5' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA2 k a4' a5' a6' hb1 hb2 hb3 hb4)
        (ricciFlowA2 k a4 a5 a6 h1 h2 h3 h4) ↔
      lamBar1 = lam1 ∧ lamBar2 = lam2 ∧ lamBar3 = lam3 := by
  let δ := lam4 / (4 * (k ^ 2 + k + 1))
  let δBar := lamBar4 / (4 * (k ^ 2 + k + 1))
  have hδ : 0 < δ := div_pos h4 (four_mul_quad_pos k)
  have hδBar : 0 < δBar := div_pos hb4 (four_mul_quad_pos k)
  let bBar := fun t ↦ diagForm4 (frameA2 k a4' a5' a6') lamBar1 lamBar2 lamBar3
    (solA2_D k lamBar4 t)
  let b := fun t ↦ diagForm4 (frameA2 k a4 a5 a6) lam1 lam2 lam3 (solA2_D k lam4 t)
  have hbBar_ev : ∀ᶠ t in atTop, IsInnerProductForm (bBar t) := by
    filter_upwards [eventually_gt_atTop (-δBar)] with t ht
    exact isInnerProductForm_diagForm4 _ hb1 hb2 hb3 (solA2_D_pos ht)
  have hb_ev : ∀ᶠ t in atTop, IsInnerProductForm (b t) := by
    filter_upwards [eventually_gt_atTop (-δ)] with t ht
    exact isInnerProductForm_diagForm4 _ h1 h2 h3 (solA2_D_pos ht)
  let a := a4 - a4'
  let b_tr := a5 - a5'
  let c := a6 - a6'
  let c0 : ℝ := ((lam1 - lamBar1) / lam1) ^ 2 + ((lam2 - lamBar2) / lam2) ^ 2 +
    ((lam3 - lamBar3) / lam3) ^ 2
  let tail : ℝ → ℝ := fun t ↦
    2 * (lamBar1 * a) ^ 2 / (lam1 * solA2_D k lam4 t) +
    2 * (lamBar2 * b_tr) ^ 2 / (lam2 * solA2_D k lam4 t) +
    2 * (lamBar3 * c) ^ 2 / (lam3 * solA2_D k lam4 t) +
    ((a ^ 2 * lamBar1 + b_tr ^ 2 * lamBar2 + c ^ 2 * lamBar3 + lamBar4 - lam4) /
      solA2_D k lam4 t) ^ 2
  rw [quasiConvergesTo_of_eventually_lieLeftInvariantMetric (rhs := fun t ↦ c0 + tail t)
    hbBar_ev hb_ev
    (by filter_upwards [eventually_gt_atTop (-δBar)] with t ht _
        exact ricciFlowA2_of_mem k a4' a5' a6' hb1 hb2 hb3 hb4 ht)
    (by filter_upwards [eventually_gt_atTop (-δ)] with t ht _
        exact ricciFlowA2_of_mem k a4 a5 a6 h1 h2 h3 h4 ht)
    (by filter_upwards with t _ hbt
        have h := lieBilinDiffNormSq_frameA2_transition k a4 a5 a6 a4' a5' a6'
          lam1 lam2 lam3 (solA2_D k lam4 t) lamBar1 lamBar2 lamBar3 (solA2_D k lamBar4 t) hbt
        dsimp only at h
        rw [h]
        dsimp only [c0, tail, a, b_tr, c, solA2_D]
        ring)]
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have hm := (four_mul_quad_pos k).ne'
    have h4_lim : Tendsto (fun t ↦ 2 * (lamBar1 * a) ^ 2 / (lam1 * solA2_D k lam4 t))
        atTop (𝓝 0) := by
      refine (tendsto_div_linear_atTop (2 * (lamBar1 * a) ^ 2) (lam1 * lam4)
        (lam1 * (4 * (k ^ 2 + k + 1))) (mul_ne_zero h1.ne' hm)).congr' ?_
      filter_upwards with t; dsimp [solA2_D]; ring
    have h5_lim : Tendsto (fun t ↦ 2 * (lamBar2 * b_tr) ^ 2 / (lam2 * solA2_D k lam4 t))
        atTop (𝓝 0) := by
      refine (tendsto_div_linear_atTop (2 * (lamBar2 * b_tr) ^ 2) (lam2 * lam4)
        (lam2 * (4 * (k ^ 2 + k + 1))) (mul_ne_zero h2.ne' hm)).congr' ?_
      filter_upwards with t; dsimp [solA2_D]; ring
    have h6_lim : Tendsto (fun t ↦ 2 * (lamBar3 * c) ^ 2 / (lam3 * solA2_D k lam4 t))
        atTop (𝓝 0) := by
      refine (tendsto_div_linear_atTop (2 * (lamBar3 * c) ^ 2) (lam3 * lam4)
        (lam3 * (4 * (k ^ 2 + k + 1))) (mul_ne_zero h3.ne' hm)).congr' ?_
      filter_upwards with t; dsimp [solA2_D]; ring
    have h7_lim : Tendsto (fun t ↦
        ((a ^ 2 * lamBar1 + b_tr ^ 2 * lamBar2 + c ^ 2 * lamBar3 + lamBar4 - lam4) /
          solA2_D k lam4 t) ^ 2) atTop (𝓝 0) := by
      dsimp only [solA2_D]
      simpa using (tendsto_div_linear_atTop
        (a ^ 2 * lamBar1 + b_tr ^ 2 * lamBar2 + c ^ 2 * lamBar3 + lamBar4 - lam4)
        lam4 (4 * (k ^ 2 + k + 1)) hm).pow 2
    simpa [tail] using ((h4_lim.add h5_lim).add h6_lim).add h7_lim
  constructor
  · intro hsum
    have hc0 : Tendsto (fun _ : ℝ ↦ c0) atTop (𝓝 0) := by
      simpa using hsum.sub htail_lim
    rw [tendsto_const_nhds_iff] at hc0
    have hsq1 : ((lam1 - lamBar1) / lam1) ^ 2 = 0 := by
      dsimp [c0] at hc0
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3)]
    have hsq2 : ((lam2 - lamBar2) / lam2) ^ 2 = 0 := by
      dsimp [c0] at hc0
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3)]
    have hsq3 : ((lam3 - lamBar3) / lam3) ^ 2 = 0 := by
      dsimp [c0] at hc0
      nlinarith [sq_nonneg ((lam1 - lamBar1) / lam1), sq_nonneg ((lam2 - lamBar2) / lam2),
        sq_nonneg ((lam3 - lamBar3) / lam3)]
    have hd1 : lam1 - lamBar1 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq1)).resolve_right h1.ne'
    have hd2 : lam2 - lamBar2 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq2)).resolve_right h2.ne'
    have hd3 : lam3 - lamBar3 = 0 :=
      (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq3)).resolve_right h3.ne'
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hc0 : c0 = 0 := by simp [c0]
    simpa [hc0] using htail_lim

/-- **Lemma 3.1 (`A2`, `main.tex:196`)**: within a fixed frame `α = frameA2 k a4 a5 a6`,
`[g]_α` is a `1`-parameter family (`lamBar1 = lam1 ∧ lamBar2 = lam2 ∧ lamBar3 = lam3` with
`lamBar4 > 0` free). -/
theorem lemma_3_1_A2 (k a4 a5 a6 : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Solv)
        (ricciFlowA2 k a4 a5 a6 hb1 hb2 hb3 hb4)
        (ricciFlowA2 k a4 a5 a6 h1 h2 h3 h4) ↔
      lamBar1 = lam1 ∧ lamBar2 = lam2 ∧ lamBar3 = lam3 :=
  theorem_3_1_A2 k a4 a5 a6 a4 a5 a6 h1 h2 h3 h4 hb1 hb2 hb3 hb4

end ClassA2

end Papers.arxiv_1501_00793

end
