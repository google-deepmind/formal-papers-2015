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

public import Papers.arxiv_1501_00793.UnimodularFlowHelpers
public import Papers.arxiv_1501_00793.SolvableLieGroups4D
public import Papers.arxiv_1501_00793.UnimodularLieGroups4D

/-!
# Ricci Flow ODE System and Global Existence for Class A8 (`U3I2`, Section 9.1)

This module formalizes the left-invariant Ricci flow ODE system, conservation laws, global
forward existence, and canonical smooth flow on the 4-dimensional unimodular oscillator Lie group
`GroupA8` (`U3I2`) from Section 9.1 of Songbo Hou, *"Quasi-convergence of the Ricci flow on
locally homogeneous closed 4-manifolds"* (`arXiv:1501.00793v2`).

## Main declarations

* `Papers.«arxiv-1501.00793».isMetricFlowOn_diagBasisBilin_basisA8_iff`,
  `Papers.«arxiv-1501.00793».a8_conserved_BCD2`,
  `Papers.«arxiv-1501.00793».a8_conserved_ADBC`,
  `Papers.«arxiv-1501.00793».exists_ricciFlowWeightsA8`,
  `Papers.«arxiv-1501.00793».ricciFlowHorizonA8`,
  `Papers.«arxiv-1501.00793».ricciFlowWeightsA8`,
  `Papers.«arxiv-1501.00793».ricciFlowMetricA8`,
  `Papers.«arxiv-1501.00793».isSmoothRicciFlowOn_ricciFlowMetricA8`,
  `Papers.«arxiv-1501.00793».a8_ratio_ode_of_cons`,
  `Papers.«arxiv-1501.00793».a8_ratio_stays_lt_one`

## Source correspondence

* `main.tex`, Section 9.1 (lines 881–915): Class A8 (`U3I2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

section ClassA8Flow

private def a8StructConstLocal : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 2 => 1 | 1, 0, 2 => -1 | 0, 2, 1 => -1 | 2, 0, 1 => 1
  | 1, 2, 3 => -1 | 2, 1, 3 => 1 | _, _, _ => 0

private lemma bracket_basisA8_eq_sum_local (i j : Fin 4) :
    ⁅basisA8 i, basisA8 j⁆ = ∑ k : Fin 4, a8StructConstLocal i j k • basisA8 k := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a8StructConstLocal]

private lemma a8_ricci_offdiag {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (i j : Fin 4)
    (hij : i ≠ j) :
    LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
      (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 i) (basisA8 j) = 0 := by
  have hlt (a b : Fin 4) (hab : a < b) :
      LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
        (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 a) (basisA8 b) = 0 := by
    have h0 := (hw 0).ne'; have h1 := (hw 1).ne'
    have h2 := (hw 2).ne'; have h3 := (hw 3).ne'
    have hoff_one (x y : Fin 4)
        (hsum : ∑ m : Fin 4, ∑ p : Fin 4,
          (koszulChristoffel a8StructConstLocal w x y p *
            koszulChristoffel a8StructConstLocal w m p m -
            koszulChristoffel a8StructConstLocal w m y p *
            koszulChristoffel a8StructConstLocal w x p m -
            a8StructConstLocal m x p * koszulChristoffel a8StructConstLocal w p y m) = 0) :
        LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
          (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 x) (basisA8 y) = 0 := by
      rw [ricciOfForm_diagBasisBilin_apply basisA8 a8StructConstLocal
        bracket_basisA8_eq_sum_local hw]
      exact hsum
    have htac (x y : Fin 4) (hxy : x < y) :
        x = 0 ∧ y = 1 ∨ x = 0 ∧ y = 2 ∨ x = 0 ∧ y = 3 ∨
          x = 1 ∧ y = 2 ∨ x = 1 ∧ y = 3 ∨ x = 2 ∧ y = 3 := by
      omega
    rcases htac a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine hoff_one _ _ ?_ <;>
      (simp only [Fin.sum_univ_four, koszulChristoffel_def, a8StructConstLocal, mul_zero,
        zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero, zero_div]
       first | done | (field_simp [h0, h1, h2, h3]; ring))
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [LieAlgebra.ricciOfForm_symm]; exact hlt j i h

private lemma a8_ricci_diag {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
        (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 0) (basisA8 0) =
      w 2 / w 1 + w 1 / w 2 - 2 ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
        (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 1) (basisA8 1) =
      -(w 1) ^ 2 / (w 0 * w 2) + w 2 / w 0 + w 3 / w 2 ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
        (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 2) (basisA8 2) =
      -(w 2) ^ 2 / (w 0 * w 1) + w 1 / w 0 + w 3 / w 1 ∧
    -2 * LieAlgebra.ricciOfForm (diagBasisBilin basisA8 w)
        (isInnerProductForm_diagBasisBilin basisA8 hw) (basisA8 3) (basisA8 3) =
      -(w 3) ^ 2 / (w 1 * w 2) := by
  have h0 := (hw 0).ne'; have h1 := (hw 1).ne'
  have h2 := (hw 2).ne'; have h3 := (hw 3).ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [ricciOfForm_diagBasisBilin_apply basisA8 a8StructConstLocal
      bracket_basisA8_eq_sum_local hw]
    simp only [Fin.sum_univ_four, koszulChristoffel_def, a8StructConstLocal, mul_zero,
      zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_zero, zero_div]
    field_simp [h0, h1, h2, h3]; ring

/-- Exact diagonal Ricci flow ODE system on `GroupA8` in `basisA8` (Section 9.1). -/
theorem isMetricFlowOn_diagBasisBilin_basisA8_iff
    (A B C D : ℝ → ℝ) (s : Set ℝ)
    (hA : ∀ t ∈ s, 0 < A t) (hB : ∀ t ∈ s, 0 < B t)
    (hC : ∀ t ∈ s, 0 < C t) (hD : ∀ t ∈ s, 0 < D t) :
    let hw : ∀ t ∈ s, ∀ i : Fin 4, 0 < (![A t, B t, C t, D t] : Fin 4 → ℝ) i :=
      fun t ht i ↦ by fin_cases i <;> simp [hA t ht, hB t ht, hC t ht, hD t ht]
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin basisA8 ![A t, B t, C t, D t]) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin basisA8 (hw t ht)) ↔
      ∀ t ∈ s,
        HasDerivAt A (C t / B t + B t / C t - 2) t ∧
        HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t ∧
        HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t ∧
        HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := by
  intro hw
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff basisA8 (fun t ↦ ![A t, B t, C t, D t]) s hw]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hd0, hd1, hd2, hd3⟩ := a8_ricci_diag (hw t ht)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hd0 hd1 hd2 hd3
  refine ⟨fun ⟨_, hdiag⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun i j hij ↦ a8_ricci_offdiag (hw t ht) i j hij, fun i ↦ ?_⟩⟩
  · have h0 := hdiag 0; rw [hd0] at h0; exact h0
  · have h1 := hdiag 1; rw [hd1] at h1; exact h1
  · have h2 := hdiag 2; rw [hd2] at h2; exact h2
  · have h3 := hdiag 3; rw [hd3] at h3; exact h3
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [hd0]; exact h1
    · rw [hd1]; exact h2
    · rw [hd2]; exact h3
    · rw [hd3]; exact h4

/-- Conservation of `B C D²` along the Class A8 Ricci flow ODEs. -/
theorem a8_conserved_BCD2 {A B C D : ℝ → ℝ} {s : Set ℝ} (hopen : IsOpen s) (hs : Convex ℝ s)
    (hA : ∀ t ∈ s, A t ≠ 0) (hB : ∀ t ∈ s, B t ≠ 0) (hC : ∀ t ∈ s, C t ≠ 0)
    (hode : ∀ t ∈ s,
      HasDerivAt A (C t / B t + B t / C t - 2) t ∧
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    B t * C t * (D t) ^ 2 = B t₀ * C t₀ * (D t₀) ^ 2 := by
  have hd0 : ∀ τ ∈ s, HasDerivAt (fun x ↦ B x * C x * (D x) ^ 2) 0 τ := fun τ hτ ↦ by
    obtain ⟨_, hBd, hCd, hDd⟩ := hode τ hτ
    have hA0 := hA τ hτ; have hB0 := hB τ hτ; have hC0 := hC τ hτ
    refine ((hBd.fun_mul hCd).fun_mul (hDd.fun_pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hA0, hB0, hC0]; ring
  exact hs.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [fderivWithin_of_isOpen hopen hx, (hd0 x hx).hasFDerivAt.fderiv]; simp)
    ht ht₀

/-- Conservation of `A D (B + C)` along the Class A8 Ricci flow ODEs. -/
theorem a8_conserved_ADBC {A B C D : ℝ → ℝ} {s : Set ℝ} (hopen : IsOpen s) (hs : Convex ℝ s)
    (hA : ∀ t ∈ s, A t ≠ 0) (hB : ∀ t ∈ s, B t ≠ 0) (hC : ∀ t ∈ s, C t ≠ 0)
    (hode : ∀ t ∈ s,
      HasDerivAt A (C t / B t + B t / C t - 2) t ∧
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    A t * D t * (B t + C t) = A t₀ * D t₀ * (B t₀ + C t₀) := by
  have hd0 : ∀ τ ∈ s, HasDerivAt (fun x ↦ A x * D x * (B x + C x)) 0 τ := fun τ hτ ↦ by
    obtain ⟨hAd, hBd, hCd, hDd⟩ := hode τ hτ
    have hA0 := hA τ hτ; have hB0 := hB τ hτ; have hC0 := hC τ hτ
    refine ((hAd.fun_mul hDd).fun_mul (hBd.fun_add hCd)).congr_deriv ?_
    field_simp [hA0, hB0, hC0]; ring
  exact hs.is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hd0 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [fderivWithin_of_isOpen hopen hx, (hd0 x hx).hasFDerivAt.fderiv]; simp)
    ht ht₀

private lemma a8_exists_ratio_curve_lt {k4 u₀ : ℝ} (hk4 : 0 < k4) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    ∃ δ₀ > 0, ∃ R : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ₀), 0 < R t) ∧ R 0 = u₀ ∧ ContDiffOn ℝ ∞ R (Ioi (-δ₀)) ∧
      (∀ t ∈ Ioi (-δ₀),
        HasDerivAt R (2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) t) ∧
      Tendsto R atTop (𝓝 1) := by
  set g : ℝ → ℝ := fun r ↦ 2 * (1 - r ^ 2) * (r + 1) / (k4 * Real.sqrt r)
  have hg_smooth : ContDiffOn ℝ ∞ g (Ioo 0 1) :=
    ((contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).mul
      (contDiff_id.add contDiff_const)).contDiffOn.div
      (contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hr ↦ hr.1.ne'))
      fun _ hr ↦ mul_ne_zero hk4.ne' (Real.sqrt_pos.mpr hr.1).ne'
  have hg_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < g r := fun r hr ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact div_pos (mul_pos (mul_pos two_pos h1r) (by linarith [hr.1]))
      (mul_pos hk4 (Real.sqrt_pos.mpr hr.1))
  set c₁ : ℝ := k4 * Real.sqrt u₀ / 8
  have hc₁ : 0 < c₁ := by positivity
  have hdiv : Tendsto (fun u ↦ ∫ s in u₀..u, (g s)⁻¹) (𝓝[<] 1) atTop := by
    have hlog_lim : Tendsto (fun u : ℝ ↦ c₁ * (-Real.log (1 - u) + Real.log (1 - u₀)))
        (𝓝[<] 1) atTop := by
      have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨by
            have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[<] 1) (𝓝 1) :=
              tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
            simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hid,
           eventually_nhdsWithin_of_forall fun _ hu ↦ sub_pos.mpr hu⟩
      exact ((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1u)).atTop_add
        tendsto_const_nhds).const_mul_atTop hc₁
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ hlog_lim
    filter_upwards [Ioo_mem_nhdsLT hu₀1] with u hu
    have hIcc : Icc u₀ u ⊆ Ioo 0 1 := fun s hs ↦ ⟨hu₀0.trans_le hs.1, hs.2.trans_lt hu.2⟩
    have hinv_cont : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (Icc u₀ u) :=
      (continuousOn_const.sub continuousOn_id).inv₀ fun s hs ↦ sub_ne_zero.mpr (hIcc hs).2.ne'
    have hmono : ∫ s in u₀..u, c₁ * (1 - s)⁻¹ ≤ ∫ s in u₀..u, (g s)⁻¹ := by
      refine intervalIntegral.integral_mono_on hu.1.le
        ((continuousOn_const.mul hinv_cont).intervalIntegrable_of_Icc hu.1.le)
        (((hg_smooth.continuousOn.mono hIcc).inv₀
          fun s hs ↦ (hg_pos s (hIcc hs)).ne').intervalIntegrable_of_Icc hu.1.le) fun s hs ↦ ?_
      have hs01 := hIcc hs
      have h1s : 0 < 1 - s := sub_pos.mpr hs01.2
      have hsq_ge : Real.sqrt u₀ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs.1
      have hgle : g s ≤ c₁⁻¹ * (1 - s) := by
        dsimp only [g, c₁]
        rw [div_le_iff₀ (mul_pos hk4 (Real.sqrt_pos.mpr hs01.1))]
        have hfac : 2 * (1 - s ^ 2) * (s + 1) = 2 * (1 + s) ^ 2 * (1 - s) := by ring
        have hsq4 : (1 + s) ^ 2 ≤ 4 := by nlinarith [hs01.1, hs01.2]
        have hle8 : 2 * (1 - s ^ 2) * (s + 1) ≤ 8 * (1 - s) := by nlinarith
        have hrhs : (k4 * Real.sqrt u₀ / 8)⁻¹ * (1 - s) * (k4 * Real.sqrt s) =
            8 * (1 - s) * (Real.sqrt s / Real.sqrt u₀) := by
          field_simp [hk4.ne', (Real.sqrt_pos.mpr hu₀0).ne']
        have hratio : 1 ≤ Real.sqrt s / Real.sqrt u₀ :=
          (one_le_div (Real.sqrt_pos.mpr hu₀0)).mpr hsq_ge
        rw [hrhs]
        exact hle8.trans (le_mul_of_one_le_right (by positivity) hratio)
      have heq_inv : (c₁⁻¹ * (1 - s))⁻¹ = c₁ * (1 - s)⁻¹ := by field_simp [hc₁.ne', h1s.ne']
      exact heq_inv ▸ inv_anti₀ (hg_pos s hs01) hgle
    have hftc : ∫ s in u₀..u, c₁ * (1 - s)⁻¹ = c₁ * (-Real.log (1 - u) + Real.log (1 - u₀)) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ s ∈ uIcc u₀ u, HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) ((1 - s)⁻¹) s :=
        fun s hs ↦ by
          rw [uIcc_of_le hu.1.le] at hs
          have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (hIcc hs).2.ne'
          refine ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply, id_eq])).log
            h1s).neg.congr_deriv ?_
          field_simp [h1s]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hinv_cont.intervalIntegrable_of_Icc hu.1.le)]
      ring
    linarith
  obtain ⟨δ₀, hδ₀, R, hRmem, hR0, hRsmooth, hRderiv, _, hRtend, _⟩ :=
    exists_contDiffOn_ode_tendsto_lt_of_pos_rate hu₀0 hu₀1 hg_smooth hg_pos hdiv
  exact ⟨δ₀, hδ₀, R, fun t ht ↦ (hRmem t ht).1, hR0, hRsmooth, hRderiv, hRtend⟩

private lemma a8_exists_ratio_curve {lam1 lam2 lam3 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) :
    let k4 := lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3)
    ∃ δ₀ > 0, ∃ R : ℝ → ℝ,
      (∀ t ∈ Ioi (-δ₀), 0 < R t) ∧
      R 0 = lam2 / lam3 ∧
      ContDiffOn ℝ ∞ R (Ioi (-δ₀)) ∧
      (∀ t ∈ Ioi (-δ₀),
        HasDerivAt R (2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) t) ∧
      Tendsto R atTop (𝓝 1) := by
  intro k4
  have hk4 : 0 < k4 := div_pos (mul_pos h1 (add_pos h2 h3)) (Real.sqrt_pos.mpr (mul_pos h2 h3))
  rcases lt_trichotomy lam2 lam3 with hlt | heq | hgt
  · exact a8_exists_ratio_curve_lt hk4 (div_pos h2 h3) ((div_lt_one h3).mpr hlt)
  · subst heq
    refine ⟨1, zero_lt_one, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, (div_self h2.ne').symm,
      contDiffOn_const, fun t _ ↦ ?_, tendsto_const_nhds⟩
    simpa using hasDerivAt_const t (1 : ℝ)
  · obtain ⟨δ₀, hδ₀, S, hSpos, hS0, hSsmooth, hSderiv, hStend⟩ :=
      a8_exists_ratio_curve_lt hk4 (div_pos h3 h2) ((div_lt_one h2).mpr hgt)
    refine ⟨δ₀, hδ₀, fun t ↦ (S t)⁻¹, fun t ht ↦ inv_pos.mpr (hSpos t ht),
      by dsimp only; rw [hS0, inv_div], hSsmooth.inv fun t ht ↦ (hSpos t ht).ne',
      fun t ht ↦ ?_, tendsto_inv_nhds_one hStend⟩
    have hSt := hSpos t ht; have hsq_pos := Real.sqrt_pos.mpr hSt
    refine ((hSderiv t ht).inv hSt.ne').congr_deriv ?_
    rw [Real.sqrt_inv]; field_simp [hk4.ne', hSt.ne', hsq_pos.ne']
    rw [Real.sq_sqrt hSt.le]; ring

/-- Existence of global smooth forward Ricci flow weights `(A, B, C, D)` for Class A8
(`GroupA8`) with arbitrary positive initial data `(λ₁, λ₂, λ₃, λ₄)` (`main.tex:887–894`). -/
theorem exists_ricciFlowWeightsA8 {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ∃ δ > 0, ∃ w : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t ∈ Ioi (-δ), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2) ∧
      ((w 0).1 = lam1 ∧ (w 0).2.1 = lam2 ∧ (w 0).2.2.1 = lam3 ∧ (w 0).2.2.2 = lam4) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
        ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ))) ∧
      (∀ t ∈ Ioi (-δ),
        HasDerivAt (fun s ↦ (w s).1) ((w t).2.2.1 / (w t).2.1 + (w t).2.1 / (w t).2.2.1 - 2) t ∧
        HasDerivAt (fun s ↦ (w s).2.1)
          (-(w t).2.1 ^ 2 / ((w t).1 * (w t).2.2.1) + (w t).2.2.1 / (w t).1 +
            (w t).2.2.2 / (w t).2.2.1) t ∧
        HasDerivAt (fun s ↦ (w s).2.2.1)
          (-(w t).2.2.1 ^ 2 / ((w t).1 * (w t).2.1) + (w t).2.1 / (w t).1 +
            (w t).2.2.2 / (w t).2.1) t ∧
        HasDerivAt (fun s ↦ (w s).2.2.2) (-(w t).2.2.2 ^ 2 / ((w t).2.1 * (w t).2.2.1)) t) ∧
      (∀ t ∈ Ioi (-δ),
        (w t).2.2.2 = lam4 * (1 + 3 * lam4 / (lam2 * lam3) * t) ^ (-(1 / 3 : ℝ)) ∧
        (w t).2.1 * (w t).2.2.1 * (w t).2.2.2 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
        (w t).1 * (w t).2.2.2 * ((w t).2.1 + (w t).2.2.1) = lam1 * lam4 * (lam2 + lam3)) ∧
      Tendsto (fun t ↦ (w t).1) atTop
        (𝓝 (lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3)))) ∧
      Tendsto (fun t ↦ (w t).2.1 / (w t).2.2.1) atTop (𝓝 1) := by
  obtain ⟨δ₀, hδ₀, R, hR_pos, hR0, hR_smooth, hR_deriv, hR_tendsto⟩ :=
    a8_exists_ratio_curve h1 h2 h3
  set k4 : ℝ := lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3)
  have hk4 : 0 < k4 := div_pos (mul_pos h1 (add_pos h2 h3)) (Real.sqrt_pos.mpr (mul_pos h2 h3))
  set β : ℝ := 3 * lam4 / (lam2 * lam3)
  have hβ : 0 < β := by positivity
  let δ := min δ₀ (1 / (2 * β))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsub₀ : Ioi (-δ) ⊆ Ioi (-δ₀) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsubβ : Ioi (-δ) ⊆ Ioi (-1 / β) := Ioi_subset_Ioi (by
    rw [neg_div, neg_le_neg_iff]
    have hle : δ ≤ 1 / (2 * β) := min_le_right _ _
    have h12 : 1 / (2 * β) ≤ 1 / β := by rw [div_le_div_iff₀ (by positivity) hβ]; nlinarith
    linarith)
  set K : ℝ := lam2 * lam3 * lam4 ^ 2
  have hK : 0 < K := by positivity
  let D : ℝ → ℝ := fun t ↦ lam4 * (1 + β * t) ^ (-(1 / 3 : ℝ))
  let A : ℝ → ℝ := fun t ↦ k4 * Real.sqrt (R t) / (R t + 1)
  let B : ℝ → ℝ := fun t ↦ Real.sqrt (K * R t) / D t
  let C : ℝ → ℝ := fun t ↦ Real.sqrt (K / R t) / D t
  have hR_t_pos : ∀ t ∈ Ioi (-δ), 0 < R t := fun t ht ↦ hR_pos t (hsub₀ ht)
  have hD_pos : ∀ t ∈ Ioi (-δ), 0 < D t := fun t ht ↦ by
    have hlin : 0 < 1 + β * t := by
      have : -1 / β < t := hsubβ ht; rw [div_lt_iff₀ hβ] at this; linarith
    exact mul_pos h4 (Real.rpow_pos_of_pos hlin _)
  have hA_pos : ∀ t ∈ Ioi (-δ), 0 < A t := fun t ht ↦
    div_pos (mul_pos hk4 (Real.sqrt_pos.mpr (hR_t_pos t ht))) (by linarith [hR_t_pos t ht])
  have hB_pos : ∀ t ∈ Ioi (-δ), 0 < B t := fun t ht ↦
    div_pos (Real.sqrt_pos.mpr (mul_pos hK (hR_t_pos t ht))) (hD_pos t ht)
  have hC_pos : ∀ t ∈ Ioi (-δ), 0 < C t := fun t ht ↦
    div_pos (Real.sqrt_pos.mpr (div_pos hK (hR_t_pos t ht))) (hD_pos t ht)
  have hR_t_smooth : ContDiffOn ℝ ∞ R (Ioi (-δ)) := hR_smooth.mono hsub₀
  have hD_smooth : ContDiffOn ℝ ∞ D (Ioi (-δ)) :=
    contDiffOn_const.mul ((contDiffOn_linear_rpow hβ).mono hsubβ)
  have hA_smooth : ContDiffOn ℝ ∞ A (Ioi (-δ)) :=
    (contDiffOn_const.mul (hR_t_smooth.sqrt fun t ht ↦ (hR_t_pos t ht).ne')).div
      (hR_t_smooth.add contDiffOn_const) fun t ht ↦ by linarith [hR_t_pos t ht]
  have hB_smooth : ContDiffOn ℝ ∞ B (Ioi (-δ)) :=
    ((contDiffOn_const.mul hR_t_smooth).sqrt fun t ht ↦ (mul_pos hK (hR_t_pos t ht)).ne').div
      hD_smooth fun t ht ↦ (hD_pos t ht).ne'
  have hC_smooth : ContDiffOn ℝ ∞ C (Ioi (-δ)) :=
    ((contDiffOn_const.div hR_t_smooth fun t ht ↦ (hR_t_pos t ht).ne').sqrt
      fun t ht ↦ (div_pos hK (hR_t_pos t ht)).ne').div hD_smooth fun t ht ↦ (hD_pos t ht).ne'
  have hBCD2 : ∀ t ∈ Ioi (-δ), B t * C t * (D t) ^ 2 = K := fun t ht ↦ by
    dsimp only [B, C]; have hD0 := (hD_pos t ht).ne'; have hR0t := (hR_t_pos t ht).ne'
    have hprod_eq : (K * R t) * (K / R t) = K ^ 2 := by field_simp [hR0t]
    rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hD0),
      ← Real.sqrt_mul (mul_pos hK (hR_t_pos t ht)).le, hprod_eq, Real.sqrt_sq hK.le]
  have hBC_ratio : ∀ t ∈ Ioi (-δ), B t / C t = R t := fun t ht ↦ by
    dsimp only [B, C]; have hR0t := (hR_t_pos t ht).ne'
    have hdiv_eq : (K * R t) / (K / R t) = (R t) ^ 2 := by field_simp [hK.ne', hR0t]
    rw [div_div_div_cancel_right₀ (hD_pos t ht).ne',
      ← Real.sqrt_div (mul_pos hK (hR_t_pos t ht)).le, hdiv_eq, Real.sqrt_sq (hR_t_pos t ht).le]
  have hD_deriv : ∀ t ∈ Ioi (-δ), HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t := fun t ht ↦ by
    have hlin : 0 < 1 + β * t := by
      have : -1 / β < t := hsubβ ht; rw [div_lt_iff₀ hβ] at this; linarith
    refine ((hasDerivAt_linear_rpow hβ (hsubβ ht)).const_mul lam4).congr_deriv ?_
    have hBC : B t * C t = K / (D t) ^ 2 := by
      have hD0 := (hD_pos t ht).ne'; rw [eq_div_iff (pow_ne_zero 2 hD0)]; exact hBCD2 t ht
    have hp1 : (1 + β * t) ^ (-(1 / 3 : ℝ) - 1) = ((1 + β * t) ^ (-(1 / 3 : ℝ))) ^ 4 := by
      rw [← Real.rpow_natCast ((1 + β * t) ^ (-(1 / 3 : ℝ))) 4, ← Real.rpow_mul hlin.le]
      congr 1; norm_num
    have hD_fourth : (D t) ^ 4 = lam4 ^ 4 * ((1 + β * t) ^ (-(1 / 3 : ℝ))) ^ 4 := by
      dsimp only [D]; ring
    have hrp_ne : (1 + β * t) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hlin _).ne'
    rw [hBC, div_div_eq_mul_div, show -(D t) ^ 2 * (D t) ^ 2 = -(D t) ^ 4 by ring]
    change lam4 * (-(1 / 3 : ℝ) * β * (1 + β * t) ^ (-(1 / 3 : ℝ) - 1)) = -(D t) ^ 4 / K
    rw [hp1, hD_fourth]; dsimp only [β, K]; field_simp [h2.ne', h3.ne', h4.ne', hrp_ne]
  have hR_deriv_2 : ∀ t ∈ Ioi (-δ), HasDerivAt R (2 * (1 - (R t) ^ 2) / A t) t := fun t ht ↦ by
    refine (hR_deriv t (hsub₀ ht)).congr_deriv ?_
    have hRt := hR_t_pos t ht
    dsimp only [A]
    field_simp [hk4.ne', (Real.sqrt_pos.mpr hRt).ne', (by linarith : R t + 1 ≠ 0)]
  have hA_deriv : ∀ t ∈ Ioi (-δ), HasDerivAt A (C t / B t + B t / C t - 2) t := fun t ht ↦ by
    have hRt := hR_t_pos t ht; have hsq_r := Real.sqrt_pos.mpr hRt
    have hnum_d : HasDerivAt (fun s ↦ k4 * Real.sqrt (R s))
        (k4 * ((2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) /
          (2 * Real.sqrt (R t)))) t :=
      ((hR_deriv t (hsub₀ ht)).sqrt hRt.ne').const_mul k4
    have hden_d : HasDerivAt (fun s ↦ R s + 1)
        (2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) t :=
      (hR_deriv t (hsub₀ ht)).add_const 1
    refine (hnum_d.div hden_d (by linarith)).congr_deriv ?_
    have h1_eq : (k4 * ((2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t))) /
        (2 * Real.sqrt (R t))) * (R t + 1) -
        k4 * Real.sqrt (R t) * (2 * (1 - (R t) ^ 2) * (R t + 1) / (k4 * Real.sqrt (R t)))) /
        (R t + 1) ^ 2 = R t + 1 / R t - 2 := by
      have hsq : Real.sqrt (R t) ^ 2 = R t := Real.sq_sqrt hRt.le
      field_simp [hRt.ne', hk4.ne', hsq_r.ne', (by linarith : R t + 1 ≠ 0)]
      rw [hsq]; ring
    rw [h1_eq, ← hBC_ratio t ht]
    field_simp [(hB_pos t ht).ne', (hC_pos t ht).ne']; ring
  have hB_deriv : ∀ t ∈ Ioi (-δ),
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t := fun t ht ↦ by
    have hAt := (hA_pos t ht).ne'; have hBt := (hB_pos t ht).ne'
    have hCt := (hC_pos t ht).ne'; have hDt := (hD_pos t ht).ne'
    have hKR : 0 < K * R t := mul_pos hK (hR_t_pos t ht)
    have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (K * R s))
        (K * (2 * (1 - (R t) ^ 2) / A t) / (2 * Real.sqrt (K * R t))) t := by
      refine (((hR_deriv_2 t ht).const_mul K).sqrt hKR.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hKR).ne']
    refine (hsq_d.div (hD_deriv t ht) hDt).congr_deriv ?_
    have hbr := hBC_ratio t ht; have hbcd := hBCD2 t ht
    have hsq_eq : Real.sqrt (K * R t) = B t * D t := by dsimp only [B]; rw [div_mul_cancel₀ _ hDt]
    rw [hsq_eq, ← hbr, ← hbcd]; clear_value A B C D
    field_simp [hAt, hBt, hCt, hDt]; ring
  have hC_deriv : ∀ t ∈ Ioi (-δ),
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t := fun t ht ↦ by
    have hAt := (hA_pos t ht).ne'; have hBt := (hB_pos t ht).ne'
    have hCt := (hC_pos t ht).ne'; have hDt := (hD_pos t ht).ne'
    have hKR : 0 < K / R t := div_pos hK (hR_t_pos t ht)
    have hdiv_d : HasDerivAt (fun s ↦ K / R s)
        (-K * (2 * (1 - (R t) ^ 2) / A t) / (R t) ^ 2) t := by
      refine ((hasDerivAt_const t K).div (hR_deriv_2 t ht) (hR_t_pos t ht).ne').congr_deriv ?_
      field_simp [hAt, (hR_t_pos t ht).ne']; ring
    have hsq_d : HasDerivAt (fun s ↦ Real.sqrt (K / R s))
        ((-K * (2 * (1 - (R t) ^ 2) / A t) / (R t) ^ 2) / (2 * Real.sqrt (K / R t))) t := by
      refine (hdiv_d.sqrt hKR.ne').congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hKR).ne']
    refine (hsq_d.div (hD_deriv t ht) hDt).congr_deriv ?_
    have hbr := hBC_ratio t ht; have hbcd := hBCD2 t ht
    have hsq2_eq : Real.sqrt (K / R t) = C t * D t := by dsimp only [C]; rw [div_mul_cancel₀ _ hDt]
    rw [hsq2_eq, ← hbr, ← hbcd]; clear_value A B C D
    field_simp [hAt, hBt, hCt, hDt]; ring
  have h0_mem : (0 : ℝ) ∈ Ioi (-δ) := neg_lt_zero.mpr hδ
  have hD0 : D 0 = lam4 := by simp [D]
  have hB0 : B 0 = lam2 := by
    dsimp only [B]; rw [hR0, hD0]
    have hval : K * (lam2 / lam3) = (lam2 * lam4) ^ 2 := by dsimp only [K]; field_simp [h3.ne']
    rw [hval, Real.sqrt_sq (mul_pos h2 h4).le, mul_div_cancel_right₀ _ h4.ne']
  have hC0 : C 0 = lam3 := by
    dsimp only [C]; rw [hR0, hD0]
    have hval : K / (lam2 / lam3) = (lam3 * lam4) ^ 2 := by
      dsimp only [K]; field_simp [h2.ne', h3.ne']
    rw [hval, Real.sqrt_sq (mul_pos h3 h4).le, mul_div_cancel_right₀ _ h4.ne']
  have hA0 : A 0 = lam1 := by
    dsimp only [A, k4]; rw [hR0, Real.sqrt_div h2.le, Real.sqrt_mul h2.le]
    have hs2 := Real.sqrt_pos.mpr h2
    have hnum : (lam1 * (lam2 + lam3) / (Real.sqrt lam2 * Real.sqrt lam3)) *
        (Real.sqrt lam2 / Real.sqrt lam3) = lam1 * (lam2 + lam3) / lam3 := by
      calc (lam1 * (lam2 + lam3) / (Real.sqrt lam2 * Real.sqrt lam3)) *
            (Real.sqrt lam2 / Real.sqrt lam3)
          = lam1 * (lam2 + lam3) * Real.sqrt lam2 /
              (Real.sqrt lam2 * (Real.sqrt lam3 * Real.sqrt lam3)) := by ring
        _ = lam1 * (lam2 + lam3) * Real.sqrt lam2 / (Real.sqrt lam2 * lam3) := by
            rw [Real.mul_self_sqrt h3.le]
        _ = lam1 * (lam2 + lam3) / lam3 := by field_simp [hs2.ne']
    rw [hnum]; field_simp [h3.ne', (add_pos h2 h3).ne']
  have hode_all : ∀ t ∈ Ioi (-δ),
      HasDerivAt A (C t / B t + B t / C t - 2) t ∧
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t :=
    fun t ht ↦ ⟨hA_deriv t ht, hB_deriv t ht, hC_deriv t ht, hD_deriv t ht⟩
  have hADBC : ∀ t ∈ Ioi (-δ), A t * D t * (B t + C t) = lam1 * lam4 * (lam2 + lam3) := by
    intro t ht
    rw [a8_conserved_ADBC isOpen_Ioi (convex_Ioi (-δ))
      (fun τ hτ ↦ (hA_pos τ hτ).ne') (fun τ hτ ↦ (hB_pos τ hτ).ne')
      (fun τ hτ ↦ (hC_pos τ hτ).ne') hode_all h0_mem ht, hA0, hB0, hC0, hD0]
  have hBC_tendsto : Tendsto (fun t ↦ B t / C t) atTop (𝓝 1) :=
    hR_tendsto.congr'
      ((eventually_gt_atTop (-δ)).mono fun t ht ↦ (hBC_ratio t ht).symm)
  have hA_lim : Tendsto A atTop (𝓝 (lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3)))) := by
    have hq := ((tendsto_const_nhds (x := k4)).mul hR_tendsto.sqrt).div
      (hR_tendsto.add_const 1) (by norm_num : (1 : ℝ) + 1 ≠ 0)
    rw [Real.sqrt_one, mul_one] at hq
    convert hq using 2; dsimp only [k4]; ring
  refine ⟨δ, hδ, fun t ↦ (A t, B t, C t, D t),
    fun t ht ↦ ⟨hA_pos t ht, hB_pos t ht, hC_pos t ht, hD_pos t ht⟩,
    ⟨hA0, hB0, hC0, hD0⟩, ⟨hA_smooth, hB_smooth, hC_smooth, hD_smooth⟩,
    hode_all, fun t ht ↦ ⟨rfl, hBCD2 t ht, hADBC t ht⟩, hA_lim, hBC_tendsto⟩

/-- Canonical backward extension radius `δ > 0` for Class A8 Ricci flow weights. -/
def ricciFlowHorizonA8 (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) : ℝ :=
  (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose

/-- Definitional unfolding of `ricciFlowHorizonA8`. -/
theorem ricciFlowHorizonA8_def (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 =
      (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose := by rfl

/-- Positivity of `ricciFlowHorizonA8`. -/
theorem ricciFlowHorizonA8_pos {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    0 < ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 := by
  rw [ricciFlowHorizonA8_def]; exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.1

/-- Canonical global forward Ricci flow weights `(A(t), B(t), C(t), D(t))` for Class A8. -/
def ricciFlowWeightsA8 (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ℝ × ℝ × ℝ × ℝ :=
  (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose

/-- Definitional unfolding of `ricciFlowWeightsA8`. -/
theorem ricciFlowWeightsA8_def (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 =
      (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose := by rfl

/-- Strict positivity of `ricciFlowWeightsA8` on `(-ricciFlowHorizonA8, ∞)`. -/
theorem ricciFlowWeightsA8_pos {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4)) :
    let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 := by
  rw [ricciFlowWeightsA8_def]; rw [ricciFlowHorizonA8_def] at ht
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.1 t ht

/-- Initial values of `ricciFlowWeightsA8` at `t = 0`. -/
theorem ricciFlowWeightsA8_init {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w 0).1 = lam1 ∧ (w 0).2.1 = lam2 ∧ (w 0).2.2.1 = lam3 ∧ (w 0).2.2.2 = lam4 := by
  rw [ricciFlowWeightsA8_def]
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.2.1

/-- Smoothness of `ricciFlowWeightsA8` on `(-ricciFlowHorizonA8, ∞)`. -/
theorem ricciFlowWeightsA8_smooth {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    let δ := ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    ContDiffOn ℝ ∞ (fun t ↦ (w t).1) (Ioi (-δ)) ∧ ContDiffOn ℝ ∞ (fun t ↦ (w t).2.1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.1) (Ioi (-δ)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ (w t).2.2.2) (Ioi (-δ)) := by
  rw [ricciFlowWeightsA8_def, ricciFlowHorizonA8_def]
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.1

/-- `ricciFlowWeightsA8` solves the Class A8 Ricci flow ODEs on `(-ricciFlowHorizonA8, ∞)`. -/
theorem ricciFlowWeightsA8_ode {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4)) :
    let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    HasDerivAt (fun s ↦ (w s).1) ((w t).2.2.1 / (w t).2.1 + (w t).2.1 / (w t).2.2.1 - 2) t ∧
    HasDerivAt (fun s ↦ (w s).2.1)
      (-(w t).2.1 ^ 2 / ((w t).1 * (w t).2.2.1) + (w t).2.2.1 / (w t).1 +
        (w t).2.2.2 / (w t).2.2.1) t ∧
    HasDerivAt (fun s ↦ (w s).2.2.1)
      (-(w t).2.2.1 ^ 2 / ((w t).1 * (w t).2.1) + (w t).2.1 / (w t).1 +
        (w t).2.2.2 / (w t).2.1) t ∧
    HasDerivAt (fun s ↦ (w s).2.2.2) (-(w t).2.2.2 ^ 2 / ((w t).2.1 * (w t).2.2.1)) t := by
  rw [ricciFlowWeightsA8_def]; rw [ricciFlowHorizonA8_def] at ht
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.1 t ht

/-- Closed-form `D(t)` and conserved invariants for `ricciFlowWeightsA8`. -/
theorem ricciFlowWeightsA8_cons {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {t : ℝ} (ht : t ∈ Ioi (-ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4)) :
    let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    (w t).2.2.2 = lam4 * (1 + 3 * lam4 / (lam2 * lam3) * t) ^ (-(1 / 3 : ℝ)) ∧
    (w t).2.1 * (w t).2.2.1 * (w t).2.2.2 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
    (w t).1 * (w t).2.2.2 * ((w t).2.1 + (w t).2.2.1) = lam1 * lam4 * (lam2 + lam3) := by
  rw [ricciFlowWeightsA8_def]; rw [ricciFlowHorizonA8_def] at ht
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.2.1 t ht

/-- Asymptotic convergence `A(t) → k₄ / 2` for `ricciFlowWeightsA8`. -/
theorem ricciFlowWeightsA8_A_lim {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    Tendsto (fun t ↦ (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).1) atTop
      (𝓝 (lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3)))) := by
  rw [ricciFlowWeightsA8_def]
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.2.2.1

/-- Ratio convergence `B(t) / C(t) → 1` for `ricciFlowWeightsA8`. -/
theorem ricciFlowWeightsA8_BC_lim {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    Tendsto (fun t ↦ (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 /
      (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) atTop (𝓝 1) := by
  rw [ricciFlowWeightsA8_def]
  exact (exists_ricciFlowWeightsA8 h1 h2 h3 h4).choose_spec.2.choose_spec.2.2.2.2.2.2

/-- Canonical global forward smooth Ricci flow metric family on `GroupA8` (`U3I2`) diagonal in
a frame `α` with initial weights `(λ₁, λ₂, λ₃, λ₄)`. -/
def ricciFlowMetricA8
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA8))
    (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ℝ → ContMDiffRiemannianMetric I4Heis ∞ (ℝ × E2 × ℝ)
      (fun x : GroupA8 ↦ TangentSpace I4Heis x) :=
  let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  diagLieMetricFamilyOnFour α (ricciFlowHorizonA8_pos h1 h2 h3 h4)
    (A := fun t ↦ (w t).1) (B := fun t ↦ (w t).2.1)
    (C := fun t ↦ (w t).2.2.1) (D := fun t ↦ (w t).2.2.2)
    (fun _ ht ↦ ricciFlowWeightsA8_pos h1 h2 h3 h4 ht)

/-- Definitional unfolding of `ricciFlowMetricA8`. -/
theorem ricciFlowMetricA8_def
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA8))
    (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    ricciFlowMetricA8 α lam1 lam2 lam3 lam4 h1 h2 h3 h4 =
      let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
      diagLieMetricFamilyOnFour α (ricciFlowHorizonA8_pos h1 h2 h3 h4)
        (A := fun t ↦ (w t).1) (B := fun t ↦ (w t).2.1)
        (C := fun t ↦ (w t).2.2.1) (D := fun t ↦ (w t).2.2.2)
        (fun _ ht ↦ ricciFlowWeightsA8_pos h1 h2 h3 h4 ht) := by rfl

/-- `ricciFlowMetricA8` is a smooth Ricci flow on `GroupA8` (`U3I2`) on `[0, ∞)` in any frame
`α` preserving `a8StructConst`. -/
theorem isSmoothRicciFlowOn_ricciFlowMetricA8
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA8))
    (hbr : ∀ i j, ⁅α i, α j⁆ = ∑ k : Fin 4, a8StructConst i j k • α k)
    (lam1 lam2 lam3 lam4 : ℝ)
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4) :
    TauCeti.Manifold.IsSmoothRicciFlowOn
      (ricciFlowMetricA8 α lam1 lam2 lam3 lam4 h1 h2 h3 h4) (Ici 0) := by
  let δ := ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  have hpos : ∀ t ∈ Ioi (-δ),
      0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    fun _ ht ↦ ricciFlowWeightsA8_pos h1 h2 h3 h4 ht
  have hw : ∀ t ∈ Ioi (-δ), ∀ i : Fin 4,
      0 < (![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2] : Fin 4 → ℝ) i := fun t ht i ↦ by
    obtain ⟨hA, hB, hC, hD⟩ := hpos t ht; fin_cases i <;> simp [hA, hB, hC, hD]
  have hmf_std : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
      (fun t ↦ diagBasisBilin basisA8 ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2])
      (Ioi (-δ)) (fun t ht ↦ isInnerProductForm_diagBasisBilin basisA8 (hw t ht)) :=
    (isMetricFlowOn_diagBasisBilin_basisA8_iff (fun t ↦ (w t).1) (fun t ↦ (w t).2.1)
      (fun t ↦ (w t).2.2.1) (fun t ↦ (w t).2.2.2) (Ioi (-δ))
      (fun _ ht ↦ (hpos _ ht).1) (fun _ ht ↦ (hpos _ ht).2.1)
      (fun _ ht ↦ (hpos _ ht).2.2.1) (fun _ ht ↦ (hpos _ ht).2.2.2)).mpr
      (fun _ ht ↦ ricciFlowWeightsA8_ode h1 h2 h3 h4 ht)
  have hmf : LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
      (fun t ↦ diagBasisBilin α ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2]) (Ioi (-δ))
      (isInnerProductForm_diagBasisBilin_four α hpos) :=
    (isMetricFlowOn_diagBasisBilin_congr α basisA8 a8StructConst hbr bracket_basisA8_eq_sum
      (fun t ↦ ![(w t).1, (w t).2.1, (w t).2.2.1, (w t).2.2.2]) (Ioi (-δ)) hw).mpr hmf_std
  obtain ⟨hAs, hBs, hCs, hDs⟩ := ricciFlowWeightsA8_smooth h1 h2 h3 h4
  rw [ricciFlowMetricA8_def, diagLieMetricFamilyOnFour_def]
  exact isSmoothRicciFlowOn_Ici_of_lieMetricFlow (ricciFlowHorizonA8_pos h1 h2 h3 h4) _
    (isInnerProductForm_diagBasisBilin_four α hpos)
    (contDiffOn_diagBasisBilin_four α hAs hBs hCs hDs) hmf

/-- Conserved invariants along a positive Class A8 Ricci flow solution determine `A` in terms
of `B / C` and yield the autonomous scalar ODE satisfied by the ratio `B / C`. -/
theorem a8_ratio_ode_of_cons {k4 K lam1 lam2 lam3 lam4 : ℝ}
    (hk4 : 0 < k4) (hk4_eq : k4 = lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3))
    (hK_eq : K = lam2 * lam3 * lam4 ^ 2) (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3)
    (h4 : 0 < lam4) {A' B' C' D' : ℝ → ℝ}
    (hpos : ∀ s ∈ Ici (0 : ℝ), 0 < A' s ∧ 0 < B' s ∧ 0 < C' s ∧ 0 < D' s)
    (hode : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt A' (C' s / B' s + B' s / C' s - 2) s ∧
      HasDerivAt B' (-(B' s) ^ 2 / (A' s * C' s) + C' s / A' s + D' s / C' s) s ∧
      HasDerivAt C' (-(C' s) ^ 2 / (A' s * B' s) + B' s / A' s + D' s / B' s) s ∧
      HasDerivAt D' (-(D' s) ^ 2 / (B' s * C' s)) s)
    (hbcd : ∀ s ∈ Ici (0 : ℝ), B' s * C' s * (D' s) ^ 2 = K)
    (had : ∀ s ∈ Ici (0 : ℝ), A' s * D' s * (B' s + C' s) = lam1 * lam4 * (lam2 + lam3)) :
    (∀ s ∈ Ici (0 : ℝ), A' s = k4 * Real.sqrt (B' s / C' s) / (B' s / C' s + 1)) ∧
    (∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ B' x / C' x)
      (2 * (1 - (B' s / C' s) ^ 2) * (B' s / C' s + 1) / (k4 * Real.sqrt (B' s / C' s))) s) := by
  have hA_eq : ∀ s ∈ Ici (0 : ℝ), A' s = k4 * Real.sqrt (B' s / C' s) / (B' s / C' s + 1) := by
    intro s hs
    obtain ⟨hAs, hBs, hCs, hDs⟩ := hpos s hs
    have hK_sq : Real.sqrt (lam2 * lam3) * lam4 = Real.sqrt (B' s * C' s) * D' s := by
      rw [← Real.sqrt_sq h4.le, ← Real.sqrt_mul (mul_pos h2 h3).le, ← hK_eq, ← hbcd s hs,
        Real.sqrt_mul (mul_pos hBs hCs).le, Real.sqrt_sq hDs.le]
    have hsB := Real.sqrt_pos.mpr hBs; have hsC := Real.sqrt_pos.mpr hCs
    have hs23 := Real.sqrt_pos.mpr (mul_pos h2 h3)
    have had_s := had s hs
    have hden_ne : B' s / C' s + 1 ≠ 0 := by positivity
    rw [hk4_eq, Real.sqrt_div hBs.le]
    have hprod_BC : Real.sqrt (B' s) * Real.sqrt (C' s) = Real.sqrt (B' s * C' s) :=
      (Real.sqrt_mul hBs.le (C' s)).symm
    have hnum_eq : A' s * (Real.sqrt (lam2 * lam3) * (B' s + C' s)) =
        lam1 * (lam2 + lam3) * (Real.sqrt (B' s) * Real.sqrt (C' s)) := by
      calc A' s * (Real.sqrt (lam2 * lam3) * (B' s + C' s))
          = (A' s * (B' s + C' s)) * Real.sqrt (lam2 * lam3) := by ring
        _ = ((lam1 * lam4 * (lam2 + lam3)) / D' s) * Real.sqrt (lam2 * lam3) := by
            congr 1; rw [eq_div_iff hDs.ne']; linear_combination had_s
        _ = lam1 * (lam2 + lam3) * (Real.sqrt (lam2 * lam3) * lam4) / D' s := by ring
        _ = lam1 * (lam2 + lam3) * (Real.sqrt (B' s * C' s) * D' s) / D' s := by rw [hK_sq]
        _ = lam1 * (lam2 + lam3) * Real.sqrt (B' s * C' s) := by
            rw [← mul_assoc, mul_div_cancel_right₀ _ hDs.ne']
        _ = lam1 * (lam2 + lam3) * (Real.sqrt (B' s) * Real.sqrt (C' s)) := by rw [hprod_BC]
    have hsq_C : Real.sqrt (C' s) * Real.sqrt (C' s) = C' s := Real.mul_self_sqrt hCs.le
    rw [eq_div_iff hden_ne]
    calc A' s * (B' s / C' s + 1)
        = (A' s * (Real.sqrt (lam2 * lam3) * (B' s + C' s))) /
            (Real.sqrt (lam2 * lam3) * C' s) := by
          field_simp [hs23.ne', hCs.ne']
      _ = lam1 * (lam2 + lam3) * (Real.sqrt (B' s) * Real.sqrt (C' s)) /
            (Real.sqrt (lam2 * lam3) * (Real.sqrt (C' s) * Real.sqrt (C' s))) := by
          rw [hnum_eq, hsq_C]
      _ = lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3) *
            (Real.sqrt (B' s) / Real.sqrt (C' s)) := by
          field_simp [hs23.ne', hsC.ne']
  refine ⟨hA_eq, fun s hs ↦ ?_⟩
  obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs
  obtain ⟨_, hBd, hCd, _⟩ := hode s hs
  refine (hBd.div hCd hCs.ne').congr_deriv ?_
  have h1_eq :
      ((-(B' s) ^ 2 / (A' s * C' s) + C' s / A' s + D' s / C' s) * C' s -
        B' s * (-(C' s) ^ 2 / (A' s * B' s) + B' s / A' s + D' s / B' s)) / C' s ^ 2 =
      2 * (1 - (B' s / C' s) ^ 2) / A' s := by
    field_simp [hAs.ne', hBs.ne', hCs.ne']; ring
  rw [h1_eq, hA_eq s hs]
  have hsR := Real.sqrt_pos.mpr (div_pos hBs hCs)
  field_simp [hk4.ne', hsR.ne', (by positivity : B' s / C' s + 1 ≠ 0)]

/-- Any positive solution of the Class A8 ratio ODE starting in `(0, 1)` stays strictly below
`1` on every compact interval `[0, t]`. -/
theorem a8_ratio_stays_lt_one {k4 : ℝ} (hk4 : 0 < k4) {R : ℝ → ℝ} {t : ℝ} (_ht : 0 ≤ t)
    (hR_pos : ∀ s ∈ Icc 0 t, 0 < R s) (hR0 : R 0 < 1)
    (hR_deriv : ∀ s ∈ Icc 0 t,
      HasDerivAt R (2 * (1 - (R s) ^ 2) * (R s + 1) / (k4 * Real.sqrt (R s))) s) :
    ∀ s ∈ Icc 0 t, R s < 1 := by
  have hR_cont : ContinuousOn R (Icc 0 t) :=
    fun s hs ↦ (hR_deriv s hs).continuousAt.continuousWithinAt
  set q : ℝ → ℝ := fun r ↦ 2 * (r + 1) ^ 2 / (k4 * Real.sqrt r)
  have hq_cont : ContinuousOn (fun s ↦ q (R s)) (Icc 0 t) :=
    (continuousOn_const.mul ((hR_cont.add continuousOn_const).pow 2)).div
      (continuousOn_const.mul hR_cont.sqrt)
      fun s hs ↦ mul_ne_zero hk4.ne' (Real.sqrt_pos.mpr (hR_pos s hs)).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  have hq_le : ∀ s ∈ Icc 0 t, q (R s) ≤ M := fun s hs ↦ (le_abs_self _).trans (hM s hs)
  intro s hs
  by_contra! hs1
  let S : Set ℝ := Icc 0 t ∩ (R ⁻¹' Ici 1)
  have hS_closed : IsClosed S := hR_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ₀ := sInf S
  have hτ₀_mem : τ₀ ∈ S :=
    hS_closed.csInf_mem ⟨s, hs, hs1⟩ (bddBelow_Icc.mono inter_subset_left)
  have hτ₀_Icc : τ₀ ∈ Icc 0 t := hτ₀_mem.1
  have hτ₀_ge : 1 ≤ R τ₀ := hτ₀_mem.2
  have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_Icc.1 fun h0 ↦ by
    have : 1 ≤ R 0 := h0 ▸ hτ₀_ge; linarith
  have hR_lt_on : ∀ u ∈ Ioo 0 τ₀, R u < 1 := fun u hu ↦ by
    by_contra! hu1
    have hle : τ₀ ≤ u := csInf_le (bddBelow_Icc.mono inter_subset_left)
      ⟨⟨hu.1.le, hu.2.le.trans hτ₀_Icc.2⟩, hu1⟩
    linarith [hu.2]
  have hRτ₀_le : R τ₀ ≤ 1 := by
    have hlt_tend : Tendsto R (𝓝[<] τ₀) (𝓝 (R τ₀)) :=
      (hR_cont.continuousWithinAt hτ₀_Icc).tendsto.mono_left <|
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hτ₀_pos)
            fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hτ₀_Icc.2⟩))
    exact le_of_tendsto hlt_tend
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hτ₀_pos) fun u hu ↦ (hR_lt_on u hu).le)
  have hRτ₀_eq : R τ₀ = 1 := le_antisymm hRτ₀_le hτ₀_ge
  have hR_le_on : ∀ u ∈ Icc 0 τ₀, R u ≤ 1 := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact hR0.le
    · rcases eq_or_lt_of_le hu.2 with rfl | hut
      · exact hRτ₀_le
      · exact (hR_lt_on u ⟨hu0, hut⟩).le
  let Φ : ℝ → ℝ := fun u ↦ (1 - R u) * Real.exp (M * u)
  have hΦ_deriv : ∀ u ∈ Icc 0 τ₀,
      HasDerivAt Φ ((M - q (R u)) * (1 - R u) * Real.exp (M * u)) u := fun u hu ↦ by
    have hu_Icc : u ∈ Icc 0 t := ⟨hu.1, hu.2.trans hτ₀_Icc.2⟩
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (M * x)) (M * Real.exp (M * u)) u := by
      refine (((hasDerivAt_id u).const_mul M).exp).congr_deriv ?_; simp [mul_comm]
    refine (((hasDerivAt_const u (1 : ℝ)).sub (hR_deriv u hu_Icc)).mul hexp_d).congr_deriv ?_
    have hq_fac : 2 * (1 - (R u) ^ 2) * (R u + 1) / (k4 * Real.sqrt (R u)) =
        q (R u) * (1 - R u) := by
      dsimp only [q]
      have hden : k4 * Real.sqrt (R u) ≠ 0 :=
        mul_ne_zero hk4.ne' (Real.sqrt_pos.mpr (hR_pos u hu_Icc)).ne'
      field_simp [hden]; ring
    simp only [Pi.sub_apply]
    rw [zero_sub, hq_fac]; ring
  have hΦ_mono : MonotoneOn Φ (Icc 0 τ₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 τ₀)
      (fun u hu ↦ (hΦ_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hΦ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu' := interior_subset hu
        have hu_Icc : u ∈ Icc 0 t := ⟨hu'.1, hu'.2.trans hτ₀_Icc.2⟩
        rw [(hΦ_deriv u hu').deriv]
        have h1 : 0 ≤ M - q (R u) := sub_nonneg.mpr (hq_le u hu_Icc)
        have h2 : 0 ≤ 1 - R u := sub_nonneg.mpr (hR_le_on u hu')
        have h3 : 0 < Real.exp (M * u) := Real.exp_pos _
        positivity
  have hΦ_le : Φ 0 ≤ Φ τ₀ := hΦ_mono ⟨le_rfl, hτ₀_pos.le⟩ ⟨hτ₀_pos.le, le_rfl⟩ hτ₀_pos.le
  dsimp only [Φ] at hΦ_le
  rw [hRτ₀_eq, sub_self, zero_mul, mul_zero, Real.exp_zero, mul_one] at hΦ_le
  linarith

end ClassA8Flow

end Papers.arxiv_1501_00793

end
