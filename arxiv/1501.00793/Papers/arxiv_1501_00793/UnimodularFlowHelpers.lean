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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shared Analytic, Power-Law, and Left-Invariant Ricci Flow Helpers

Reusable ratio-limit, mean-value ODE constancy, linear-power asymptotic, 4-dimensional matrix
expansion, and left-invariant metric family helpers for Sections 6–10 of Songbo Hou,
*Quasi-convergence of the Ricci flow on locally homogeneous closed 4-manifolds*
(`arXiv:1501.00793v2`), proved in Lean with standard Lean axioms:

1. **Mean-value and asymptotic ratio helpers**: `tendsto_div_id_of_hasDerivAt_tendsto`,
   `is_const_on_Ioi_of_hasDerivAt_zero`, `eq_of_hasDerivAt_zero_Icc`,
   `eq_of_hasDerivAt_zero_Ici`, `tendsto_div_nhds_one_iff_sub`, `tendsto_inv_nhds_one`,
   `tendsto_ratio_trans`, `tendsto_offdiag_term`, `tendsto_zero_of_sq_tendsto_zero`,
   `tendsto_nonneg_left_of_add`, `tendsto_nonneg_right_of_add`.
2. **Linear-power smoothness and ratio asymptotics**: `contDiffOn_linear_rpow`,
   `hasDerivAt_linear_rpow`, `tendsto_linear_rpow_ratio`, `tendsto_linear_rpow_atTop`,
   `tendsto_linear_rpow_nhds_zero`, `tendsto_sq_zero_of_tendsto_zero`,
   `tendsto_div_eq_one_of_sq_rel_zero`, `tendsto_sq_rel_zero_of_div_eq_one`.
3. **4D matrix sums and left-invariant diagonal flows**: `sum_four_four_eq`,
   `matrix_mul_diag_mul_transpose_four`, `isMetricFlowOn_diagBasisBilin_congr`,
   `quasiConvergesTo_lieMetricFamilyOn_iff`, `contDiffOn_diagBasisBilin_four`,
   `isInnerProductForm_diagBasisBilin_four`, `diagLieMetricFamilyOnFour`.

## Source correspondence

* `main.tex`, Sections 6–10 (lines 453–1086): common analytic and
  left-invariant diagonal metric helpers.

## Formalization Notes

None in this module.
-/

public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

section SharedHelpers

/-- Mean-value Cesàro ratio limit: if `f'(t) → L` on `(a, ∞)`, then `f(t) / t → L` as `t → ∞`. -/
theorem tendsto_div_id_of_hasDerivAt_tendsto {a L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Ioi a, HasDerivAt f (f' t) t) (hf' : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun t ↦ f t / t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hf' ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hf' (ε / 2) (half_pos hε)
  let T := max (max (a + 1) 1) T₀
  have hTa : a < T :=
    lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_left (a + 1) 1)) (le_max_left _ _)
  have hTT₀ : T₀ ≤ T := le_max_right _ _
  have hT0 : (0 : ℝ) ≤ T :=
    le_trans zero_le_one (le_trans (le_max_right (a + 1) 1) (le_max_left _ _))
  have hlim0 : Tendsto (fun t : ℝ ↦ (f T - L * T) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim0 (ε / 2) (half_pos hε)
  refine ⟨max (T + 1) T₁, fun t ht ↦ ?_⟩
  have htT : T < t := lt_of_lt_of_le (by linarith) (le_trans (le_max_left (T + 1) T₁) ht)
  have htT₁ : T₁ ≤ t := (le_max_right (T + 1) T₁).trans ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hIcc : Icc T t ⊆ Ioi a := fun s hs ↦ hTa.trans_le hs.1
  have hcont : ContinuousOn f (Icc T t) :=
    fun s hs ↦ (hf s (hIcc hs)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' htT hcont
    fun s hs ↦ hf s (hIcc (Ioo_subset_Icc_self hs))
  have hft : f t = f T + f' c * (t - T) := by
    have hne : t - T ≠ 0 := sub_ne_zero.mpr htT.ne'
    calc f t = f T + (f t - f T) := by ring
      _ = f T + ((f t - f T) / (t - T)) * (t - T) := by field_simp [hne]
      _ = f T + f' c * (t - T) := by rw [hslope]
  have hdecomp : f t / t - L = (f' c - L) * (1 - T / t) + (f T - L * T) / t := by
    rw [hft]; field_simp [ht0.ne']; ring
  have h1 : |f' c - L| < ε / 2 := by simpa [Real.dist_eq] using hT₀ c (hTT₀.trans hc.1.le)
  have h2 : 0 ≤ 1 - T / t ∧ 1 - T / t ≤ 1 := by
    refine ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one ht0]; exact htT.le
    · linarith [div_nonneg hT0 ht0.le]
  have h3 : |(f T - L * T) / t| < ε / 2 := by
    simpa [Real.dist_eq, abs_div, abs_of_pos ht0] using hT₁ t htT₁
  rw [Real.dist_eq, hdecomp]
  calc |(f' c - L) * (1 - T / t) + (f T - L * T) / t|
      ≤ |(f' c - L) * (1 - T / t)| + |(f T - L * T) / t| := abs_add_le _ _
    _ = |f' c - L| * (1 - T / t) + |(f T - L * T) / t| := by rw [abs_mul, abs_of_nonneg h2.1]
    _ ≤ |f' c - L| * 1 + |(f T - L * T) / t| := by gcongr; exact h2.2
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- If `f : ℝ → ℝ` has derivative `0` at every `t > a`, then `f` is constant on `(a, ∞)`. -/
theorem is_const_on_Ioi_of_hasDerivAt_zero {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioi a, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioi a) (ht : t ∈ Ioi a) :
    f t = f t₀ :=
  (convex_Ioi a).is_const_of_fderivWithin_eq_zero
    (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [fderivWithin_of_isOpen isOpen_Ioi hx, (hf x hx).hasFDerivAt.fderiv]
      simp)
    ht ht₀

/-- If `f : ℝ → ℝ` has derivative `0` on `[0, t₁]` (`0 ≤ t₁`), then `f t₁ = f 0`. -/
theorem eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {t₁ : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) t₁, HasDerivAt f 0 t) (ht₁ : 0 ≤ t₁) : f t₁ = f 0 := by
  rcases eq_or_lt_of_le ht₁ with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (Ioo_subset_Icc_self ht))
    have h0 : f t₁ - f 0 = 0 := by
      have hdiv := hslope.symm
      rw [div_eq_zero_iff] at hdiv
      exact hdiv.resolve_right (sub_pos.mpr hlt).ne'
    linarith

/-- If `f : ℝ → ℝ` has derivative `0` on `[a, b]` (`a ≤ b`), then `f b = f a`. -/
theorem eq_of_hasDerivAt_zero_Ici {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f 0 t) (hab : a ≤ b) : f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (Ioo_subset_Icc_self ht))
    have h0 : f b - f a = 0 := by
      have hdiv := hslope.symm
      rw [div_eq_zero_iff] at hdiv
      exact hdiv.resolve_right (sub_pos.mpr hlt).ne'
    linarith

/-- Characterization of `f / g → 1` via `(g - f) / g → 0`. -/
theorem tendsto_div_nhds_one_iff_sub {f g : ℝ → ℝ} (hg : ∀ᶠ t in atTop, g t ≠ 0) :
    Tendsto (fun t ↦ f t / g t) atTop (𝓝 1) ↔
      Tendsto (fun t ↦ (g t - f t) / g t) atTop (𝓝 0) := by
  have heq : (fun t ↦ (g t - f t) / g t) =ᶠ[atTop] fun t ↦ 1 - f t / g t :=
    hg.mono fun t ht ↦ by field_simp [ht]
  rw [tendsto_congr' heq, ← sub_self (1 : ℝ)]
  exact ⟨fun h ↦ (tendsto_const_nhds (x := (1 : ℝ))).sub h,
    fun h ↦ by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h⟩

/-- Inversion preserves limit `1`. -/
theorem tendsto_inv_nhds_one {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun t ↦ (f t)⁻¹) atTop (𝓝 1) := by
  simpa using hf.inv₀ one_ne_zero

/-- Ratio limit transport across asymptotically equivalent denominators (`f / g → 1`). -/
theorem tendsto_ratio_trans {f g h : ℝ → ℝ} {c : ℝ}
    (hg : ∀ᶠ t in atTop, g t ≠ 0)
    (hfg : Tendsto (fun t ↦ f t / g t) atTop (𝓝 1))
    (hgh : Tendsto (fun t ↦ g t / h t) atTop (𝓝 c)) :
    Tendsto (fun t ↦ f t / h t) atTop (𝓝 c) := by
  have hmul : Tendsto (fun t ↦ (f t / g t) * (g t / h t)) atTop (𝓝 (1 * c)) := hfg.mul hgh
  rw [one_mul] at hmul
  refine hmul.congr' (hg.mono fun t ht ↦ ?_)
  field_simp [ht]

/-- Vanishing of off-diagonal Frobenius terms `2 f^2 / (a b) → 0`. -/
theorem tendsto_offdiag_term {f a b : ℝ → ℝ} {c : ℝ}
    (ha : ∀ᶠ t in atTop, a t ≠ 0) (hb : ∀ᶠ t in atTop, b t ≠ 0)
    (hfa : Tendsto (fun t ↦ f t / a t) atTop (𝓝 c))
    (hfb : Tendsto (fun t ↦ f t / b t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ 2 * (f t) ^ 2 / (a t * b t)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun t ↦ 2 * (f t / a t) * (f t / b t)) atTop (𝓝 (2 * c * 0)) :=
    (hfa.const_mul 2).mul hfb
  rw [mul_zero] at hmul
  refine hmul.congr' ((ha.and hb).mono fun t ⟨hat, hbt⟩ ↦ ?_)
  field_simp [hat, hbt]

/-- Extracting `f → 0` from `f^2 → 0`. -/
theorem tendsto_zero_of_sq_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun t ↦ (f t) ^ 2) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hf.sqrt

/-- Extracting left summand convergence to `0` from a nonnegative sum tending to `0`. -/
theorem tendsto_nonneg_left_of_add {f g : ℝ → ℝ}
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) (hg : ∀ᶠ t in atTop, 0 ≤ g t)
    (hsum : Tendsto (fun t ↦ f t + g t) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum hf
    ((hf.and hg).mono fun _ ⟨_, h2⟩ ↦ le_add_of_nonneg_right h2)

/-- Extracting right summand convergence to `0` from a nonnegative sum tending to `0`. -/
theorem tendsto_nonneg_right_of_add {f g : ℝ → ℝ}
    (hf : ∀ᶠ t in atTop, 0 ≤ f t) (hg : ∀ᶠ t in atTop, 0 ≤ g t)
    (hsum : Tendsto (fun t ↦ f t + g t) atTop (𝓝 0)) : Tendsto g atTop (𝓝 0) :=
  tendsto_nonneg_left_of_add hg hf (by simpa [add_comm] using hsum)

/-- Smoothness of `(α + β t)^p` on `(-α / β, ∞)` for `β > 0`. -/
theorem contDiffOn_linear_rpow {α β p : ℝ} (hβ : 0 < β) :
    ContDiffOn ℝ ∞ (fun t ↦ (α + β * t) ^ p) (Ioi (-α / β)) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.rpow_const_of_ne fun t ht ↦ by
    have : -α / β < t := ht; rw [div_lt_iff₀ hβ] at this; simp only [id_eq]; linarith

/-- Derivative of `t ↦ (α + β t)^p` on `(-α / β, ∞)` for `β > 0`. -/
theorem hasDerivAt_linear_rpow {α β p t : ℝ} (hβ : 0 < β) (ht : -α / β < t) :
    HasDerivAt (fun s ↦ (α + β * s) ^ p) (p * β * (α + β * t) ^ (p - 1)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ α + β * s) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).const_add α
  have hpos : 0 < α + β * t := by rw [div_lt_iff₀ hβ] at ht; linarith
  simpa [mul_assoc, mul_left_comm, mul_comm] using hlin.rpow_const (Or.inl hpos.ne')

/-- Ratio limit `(α₁ + β₁ t)^p / (α₂ + β₂ t)^p → (β₁ / β₂)^p` as `t → ∞`. -/
theorem tendsto_linear_rpow_ratio {α₁ β₁ α₂ β₂ p : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    Tendsto (fun t ↦ (α₁ + β₁ * t) ^ p / (α₂ + β₂ * t) ^ p) atTop (𝓝 ((β₁ / β₂) ^ p)) := by
  have hbase : Tendsto (fun t ↦ (α₁ / t + β₁) / (α₂ / t + β₂)) atTop (𝓝 (β₁ / β₂)) := by
    have h1 : Tendsto (fun t : ℝ ↦ α₁ / t + β₁) atTop (𝓝 β₁) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const β₁
    have h2 : Tendsto (fun t : ℝ ↦ α₂ / t + β₂) atTop (𝓝 β₂) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).add_const β₂
    exact h1.div h2 hβ₂.ne'
  refine (hbase.rpow_const (Or.inl (div_pos hβ₁ hβ₂).ne')).congr' ?_
  filter_upwards [eventually_gt_atTop (max (max 0 (-α₁ / β₁)) (-α₂ / β₂))] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_of_le_left (le_max_left _ _)) ht
  have ht1 : -α₁ / β₁ < t := lt_of_le_of_lt (le_max_of_le_left (le_max_right _ _)) ht
  have ht2 : -α₂ / β₂ < t := lt_of_le_of_lt (le_max_right _ _) ht
  have hp1 : 0 < α₁ + β₁ * t := by rw [div_lt_iff₀ hβ₁] at ht1; linarith
  have hp2 : 0 < α₂ + β₂ * t := by rw [div_lt_iff₀ hβ₂] at ht2; linarith
  rw [← Real.div_rpow hp1.le hp2.le]
  congr 1; field_simp [ht0.ne']

/-- `(α + β t)^p → +∞` as `t → ∞` when `β > 0` and `p > 0`. -/
theorem tendsto_linear_rpow_atTop {α β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    Tendsto (fun t ↦ (α + β * t) ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hβ))

/-- `(α + β t)^p → 0` as `t → ∞` when `β > 0` and `p < 0`. -/
theorem tendsto_linear_rpow_nhds_zero {α β p : ℝ} (hβ : 0 < β) (hp : p < 0) :
    Tendsto (fun t ↦ (α + β * t) ^ p) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (neg_pos.mpr hp)
  simp only [neg_neg] at h
  exact h.comp (tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hβ))

/-- Squaring a `0`-limit yields a `0`-limit. -/
theorem tendsto_sq_zero_of_tendsto_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t ↦ (f t) ^ 2) atTop (𝓝 0) := by
  simpa using hf.pow 2

/-- Extracting `g t / f t → 1` from `((f t - g t) / f t)^2 → 0`. -/
theorem tendsto_div_eq_one_of_sq_rel_zero {f g : ℝ → ℝ} (hf_pos : ∀ᶠ t in atTop, 0 < f t)
    (hsq : Tendsto (fun t ↦ ((f t - g t) / f t) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t ↦ g t / f t) atTop (𝓝 1) := by
  have habs : Tendsto (fun t ↦ |(f t - g t) / f t|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  have h0 : Tendsto (fun t ↦ (f t - g t) / f t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hf_pos] with t ht
  field_simp [ht.ne']; ring

/-- Obtaining `((f t - g t) / f t)^2 → 0` from `g t / f t → 1`. -/
theorem tendsto_sq_rel_zero_of_div_eq_one {f g : ℝ → ℝ} (hf_pos : ∀ᶠ t in atTop, 0 < f t)
    (hrat : Tendsto (fun t ↦ g t / f t) atTop (𝓝 1)) :
    Tendsto (fun t ↦ ((f t - g t) / f t) ^ 2) atTop (𝓝 0) := by
  have hsq := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrat).pow 2
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
  refine hsq.congr' ?_
  filter_upwards [hf_pos] with t ht
  field_simp [ht.ne']

/-- Expansion of a `4 × 4` finite sum into its 16 explicit entries. -/
theorem sum_four_four_eq (f : Fin 4 → Fin 4 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, f i j =
      (f 0 0 + f 0 1 + f 0 2 + f 0 3) +
      (f 1 0 + f 1 1 + f 1 2 + f 1 3) +
      (f 2 0 + f 2 1 + f 2 2 + f 2 3) +
      (f 3 0 + f 3 1 + f 3 2 + f 3 3) := by
  simp only [Fin.sum_univ_four, add_assoc]

/-- Entrywise expansion of `M * diagonal ![a, b, c, d] * Mᵀ` in dimension 4. -/
theorem matrix_mul_diag_mul_transpose_four
    (M : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : ℝ) (i j : Fin 4) :
    (M * Matrix.diagonal ![a, b, c, d] * Mᵀ) i j =
      M i 0 * a * M j 0 + M i 1 * b * M j 1 + M i 2 * c * M j 2 + M i 3 * d * M j 3 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Fin.sum_univ_four, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, add_assoc]

/-- Transporting `LieAlgebra.IsMetricFlowOn` across two frames sharing structure constants `c`. -/
theorem isMetricFlowOn_diagBasisBilin_congr
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    {ι : Type*} [Fintype ι]
    (α₁ : Module.Basis ι ℝ L₁) (α₂ : Module.Basis ι ℝ L₂)
    (c : ι → ι → ι → ℝ)
    (hbr₁ : ∀ i j, ⁅α₁ i, α₁ j⁆ = ∑ k, c i j k • α₁ k)
    (hbr₂ : ∀ i j, ⁅α₂ i, α₂ j⁆ = ∑ k, c i j k • α₂ k)
    (w : ℝ → ι → ℝ) (s : Set ℝ) (hw : ∀ t ∈ s, ∀ i, 0 < w t i) :
    LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin α₁ (w t)) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin α₁ (hw t ht)) ↔
      LieAlgebra.IsMetricFlowOn (fun g hg ↦ (-2 : ℝ) • LieAlgebra.ricciOfForm g hg)
        (fun t ↦ diagBasisBilin α₂ (w t)) s
        (fun t ht ↦ isInnerProductForm_diagBasisBilin α₂ (hw t ht)) := by
  rw [isMetricFlowOn_ricci_diagBasisBilin_iff α₁ w s hw,
    isMetricFlowOn_ricci_diagBasisBilin_iff α₂ w s hw]
  refine forall₂_congr fun t ht ↦ ?_
  simp only [ricciOfForm_diagBasisBilin_apply α₁ c hbr₁ (hw t ht),
    ricciOfForm_diagBasisBilin_apply α₂ c hbr₂ (hw t ht)]

/-- Quasi-convergence of `lieMetricFamilyOn` bilinear families reduces to
`lieBilinDiffNormSq → 0`. -/
theorem quasiConvergesTo_lieMetricFamilyOn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {d : ℝ} (hd : 0 < d)
    (b₁ b₂ : ℝ → LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hb₁ : ∀ t ∈ Ioi (-d), IsInnerProductForm (b₁ t))
    (hb₂ : ∀ t ∈ Ioi (-d), IsInnerProductForm (b₂ t))
    (S : ℝ → ℝ) (hS_nonneg : ∀ t ∈ Ioi (-d), 0 ≤ S t)
    (hS_eq : ∀ t (ht : t ∈ Ioi (-d)), lieBilinDiffNormSq (b₁ t) (b₂ t) (hb₂ t ht) = S t) :
    let g₁ := lieMetricFamilyOn (I := I) b₁ (Ioi (-d)) hb₁
      (lieLeftInvariantMetric (I := I) (b₁ 0) (hb₁ 0 (neg_lt_zero.mpr hd)))
    let g₂ := lieMetricFamilyOn (I := I) b₂ (Ioi (-d)) hb₂
      (lieLeftInvariantMetric (I := I) (b₂ 0) (hb₂ 0 (neg_lt_zero.mpr hd)))
    QuasiConvergesTo (I := I) g₁ g₂ ↔ Tendsto S atTop (𝓝 0) := by
  intro g₁ g₂
  rw [quasiConvergesTo_iff_sq_eventually_lt]
  constructor
  · intro hqc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨t₀, ht₀⟩ := hqc ε hε
    refine ⟨max t₀ 0, fun t ht ↦ ?_⟩
    have ht_mem : t ∈ Ioi (-d) := lt_of_lt_of_le (neg_lt_zero.mpr hd) ((le_max_right t₀ 0).trans ht)
    have h0 := ht₀ t ((le_max_left t₀ 0).trans ht) (1 : G)
    dsimp only [g₁, g₂] at h0
    rw [lieMetricFamilyOn_of_mem _ _ _ _ ht_mem, lieMetricFamilyOn_of_mem _ _ _ _ ht_mem,
      metricDiffNormSq_lieLeftInvariantMetric, hS_eq t ht_mem] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS_nonneg t ht_mem)]
    exact h0
  · intro hlim ε hε
    obtain ⟨t₀, ht₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨max t₀ 0, fun t ht x ↦ ?_⟩
    have ht_mem : t ∈ Ioi (-d) := lt_of_lt_of_le (neg_lt_zero.mpr hd) ((le_max_right t₀ 0).trans ht)
    have h0 := ht₀ t ((le_max_left t₀ 0).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS_nonneg t ht_mem)] at h0
    dsimp only [g₁, g₂]
    rw [lieMetricFamilyOn_of_mem _ _ _ _ ht_mem, lieMetricFamilyOn_of_mem _ _ _ _ ht_mem,
      metricDiffNormSq_lieLeftInvariantMetric, hS_eq t ht_mem]
    exact h0

/-- Smoothness of `t ↦ diagBasisBilin α ![A t, B t, C t, D t] u v` from component smoothness. -/
theorem contDiffOn_diagBasisBilin_four
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α : Module.Basis (Fin 4) ℝ L) {A B C D : ℝ → ℝ} {s : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s)
    (hC : ContDiffOn ℝ ∞ C s) (hD : ContDiffOn ℝ ∞ D s) (u v : L) :
    ContDiffOn ℝ ∞ (fun t ↦ diagBasisBilin α ![A t, B t, C t, D t] u v) s := by
  have heq : (fun t ↦ diagBasisBilin α ![A t, B t, C t, D t] u v) =
      fun t ↦ ∑ i : Fin 4,
        (![A t, B t, C t, D t] : Fin 4 → ℝ) i * (α.repr u i * α.repr v i) :=
    funext fun t ↦ by
      rw [diagBasisBilin_def]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [heq]
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hcomp : ContDiffOn ℝ ∞ (fun t ↦ (![A t, B t, C t, D t] : Fin 4 → ℝ) i) s := by
    fin_cases i <;> simp [hA, hB, hC, hD]
  exact hcomp.mul contDiffOn_const

/-- Inner-product certificate for `diagBasisBilin α ![A t, B t, C t, D t]` from positivity. -/
theorem isInnerProductForm_diagBasisBilin_four
    {L : Type*} [AddCommGroup L] [Module ℝ L]
    (α : Module.Basis (Fin 4) ℝ L) {A B C D : ℝ → ℝ} {s : Set ℝ}
    (hpos : ∀ t ∈ s, 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (t : ℝ) (ht : t ∈ s) :
    IsInnerProductForm (diagBasisBilin α ![A t, B t, C t, D t]) :=
  isInnerProductForm_diagBasisBilin α fun i ↦ by
    obtain ⟨hA, hB, hC, hD⟩ := hpos t ht
    fin_cases i <;> simp [hA, hB, hC, hD]

/-- Left-invariant metric family on `G` associated to `diagBasisBilin α ![A t, B t, C t, D t]`. -/
@[expose] def diagLieMetricFamilyOnFour
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    {d : ℝ} (hd : 0 < d) {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioi (-d), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : G ↦ TangentSpace I x) :=
  let hb := isInnerProductForm_diagBasisBilin_four α hpos
  lieMetricFamilyOn (I := I) (fun t ↦ diagBasisBilin α ![A t, B t, C t, D t]) (Ioi (-d)) hb
    (lieLeftInvariantMetric (I := I)
      (diagBasisBilin α ![A 0, B 0, C 0, D 0]) (hb 0 (neg_lt_zero.mpr hd)))

/-- Definitional unfolding of `diagLieMetricFamilyOnFour`. -/
theorem diagLieMetricFamilyOnFour_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    {d : ℝ} (hd : 0 < d) {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioi (-d), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t) :
    diagLieMetricFamilyOnFour (I := I) α hd hpos =
      let hb := isInnerProductForm_diagBasisBilin_four α hpos
      lieMetricFamilyOn (I := I) (fun t ↦ diagBasisBilin α ![A t, B t, C t, D t]) (Ioi (-d)) hb
        (lieLeftInvariantMetric (I := I)
          (diagBasisBilin α ![A 0, B 0, C 0, D 0]) (hb 0 (neg_lt_zero.mpr hd))) := rfl

/-- On `(-d, ∞)`, `diagLieMetricFamilyOnFour` evaluates to `lieLeftInvariantMetric`. -/
@[simp] theorem diagLieMetricFamilyOnFour_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (α : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I G))
    {d : ℝ} (hd : 0 < d) {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ioi (-d), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    {t : ℝ} (ht : t ∈ Ioi (-d)) :
    diagLieMetricFamilyOnFour (I := I) α hd hpos t =
      lieLeftInvariantMetric (I := I) (diagBasisBilin α ![A t, B t, C t, D t])
        (isInnerProductForm_diagBasisBilin_four α hpos t ht) := by
  rw [diagLieMetricFamilyOnFour_def]
  exact lieMetricFamilyOn_of_mem _ _ _ _ ht

end SharedHelpers

end Papers.arxiv_1501_00793

end
