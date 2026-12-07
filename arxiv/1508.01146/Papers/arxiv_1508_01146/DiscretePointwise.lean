module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael E. Beyer, "Minimizing the CDF Path
   Length: A Novel Perspective on Uniformity and Uncertainty of Bounded Distributions",
   arXiv:1508.01146 (v2), https://arxiv.org/abs/1508.01146. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1508_01146.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_1508_01146.DiscreteConvergence
import Papers.arxiv_1508_01146.DiscreteKKT
import Papers.arxiv_1508_01146.Discretization
import Papers.arxiv_1508_01146.MomentVariational

/-!
# Pointwise Convergence of Discrete Eq. (7) Optimal Solutions

This module completes the Section 4 pointwise convergence analysis (`SPDLaTeX.tex:210-218`) for
the `n`-variable discrete optimization program Eq. (7) (`SPDLaTeX.tex:212-216`):

* `tendsto_discreteSPDMinimizer_on_Ico`: any sequence of discrete Eq. (7) minimizers
  `vals n` converges pointwise on `[a, b)` (`piecewiseUniform a b (vals n) x → spdDensity lam x`).
* `tendsto_discreteSPDMinimizer_right`: the final cell decision value `vals n ⟨n, ...⟩` converges
  to `spdDensity lam b` at the right endpoint `b`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v2`), Section 4 (`SPDLaTeX.tex:210-218`, Eq. (7)):
  pointwise convergence of the optimal decision vectors `(f_1^*, …, f_n^*)` of Eq. (7) to the
  continuous shortest-path density `spdDensity lam`.
-/

public section

open MeasureTheory Set Filter Matrix
open scoped BigOperators Topology

namespace Papers.arxiv_1508_01146

/-! ### Local matrix and ratio helpers -/

private lemma continuous_finset_sum_pt {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert i s hi ih =>
    have h1 : Continuous (g i) := hg i (Finset.mem_insert_self i s)
    have h2 : Continuous (fun x => ∑ j ∈ s, g j x) :=
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have h12 : Continuous (fun x => g i x + ∑ j ∈ s, g j x) := h1.add h2
    simpa only [Finset.sum_insert hi] using h12

private lemma continuous_det_fin_pt {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by
  classical
  simp only [Matrix.det_apply']
  suffices ∀ (s : Finset (Equiv.Perm (Fin n))),
      Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
        ∑ σ ∈ s, (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert σ s' hσ ih =>
    have hprod : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => ∏ i : Fin n, M (σ i) i) := by
      suffices ∀ (t : Finset (Fin n)),
          Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => ∏ i ∈ t, M (σ i) i) from
        this Finset.univ
      intro t
      induction t using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert i t' hi iht =>
        have h_entry : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M (σ i) i) :=
          (continuous_apply i).comp (continuous_apply (σ i))
        have h_mul : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
            M (σ i) i * ∏ j ∈ t', M (σ j) j) := h_entry.mul iht
        simpa only [Finset.prod_insert hi] using h_mul
    have hterm : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i) := continuous_const.mul hprod
    have hsum : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i +
          ∑ τ ∈ s', (Equiv.Perm.sign τ : ℝ) * ∏ i : Fin n, M (τ i) i) := hterm.add ih
    simpa only [Finset.sum_insert hσ] using hsum

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, |a i| ≤ B) (hb : ∀ i ∈ s, |b i| ≤ B) (hd : ∀ i ∈ s, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * B ^ s.card * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    have hai := ha i (Finset.mem_insert_self i s)
    have hbi := hb i (Finset.mem_insert_self i s)
    have hdi := hd i (Finset.mem_insert_self i s)
    have hih := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hprod_a : |∏ j ∈ s, a j| ≤ B ^ s.card := by
      rw [Finset.abs_prod]
      calc
        ∏ j ∈ s, |a j| ≤ ∏ _j ∈ s, B :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        _ = B ^ s.card := by simp
    have h_eq : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * (∏ j ∈ s, a j) + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [h_eq]
    have h1 : |(a i - b i) * (∏ j ∈ s, a j)| ≤ B ^ (s.card + 1) * δ := by
      rw [abs_mul]
      have hle : |a i - b i| * |∏ j ∈ s, a j| ≤ δ * B ^ s.card :=
        mul_le_mul hdi hprod_a (abs_nonneg _) hδ
      have hBpow : B ^ s.card ≤ B ^ (s.card + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg (by linarith) _) hB
      exact hle.trans (by nlinarith)
    have h2 : |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| ≤ (s.card : ℝ) * B ^ (s.card + 1) * δ := by
      rw [abs_mul]
      have hle : |b i| * |∏ j ∈ s, a j - ∏ j ∈ s, b j| ≤ B * ((s.card : ℝ) * B ^ s.card * δ) :=
        mul_le_mul hbi hih (abs_nonneg _) (by linarith)
      have hpow : B * ((s.card : ℝ) * B ^ s.card * δ) = (s.card : ℝ) * B ^ (s.card + 1) * δ := by
        rw [pow_succ]; ring
      exact hle.trans_eq hpow
    calc
      |(a i - b i) * (∏ j ∈ s, a j) + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)|
          ≤ |(a i - b i) * (∏ j ∈ s, a j)| + |b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)| :=
        abs_add_le _ _
      _ ≤ B ^ (s.card + 1) * δ + (s.card : ℝ) * B ^ (s.card + 1) * δ := add_le_add h1 h2
      _ = ((s.card + 1 : ℕ) : ℝ) * B ^ (s.card + 1) * δ := by push_cast; ring

private lemma abs_det_sub_det_le {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h1 : ∀ i j : Fin n, |M₁ i j| ≤ B) (h2 : ∀ i j : Fin n, |M₂ i j| ≤ B)
    (hd : ∀ i j : Fin n, |M₁ i j - M₂ i j| ≤ δ) :
    |M₁.det - M₂.det| ≤ ((Nat.factorial n : ℝ) * (n : ℝ) * B ^ n) * δ := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin n),
        |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M₁ (σ i) i -
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M₂ (σ i) i|
        ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * B ^ n * δ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← mul_sub, abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      have hprod := abs_prod_sub_prod_le (Finset.univ : Finset (Fin n))
        (fun i => M₁ (σ i) i) (fun i => M₂ (σ i) i) hB hδ
        (fun i _ => h1 (σ i) i) (fun i _ => h2 (σ i) i) (fun i _ => hd (σ i) i)
      simpa [Finset.card_univ, Fintype.card_fin] using hprod
    _ = ((Nat.factorial n : ℝ) * (n : ℝ) * B ^ n) * δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring

private lemma abs_ratio_sub_ratio_le (u v : ℝ) :
    |u / Real.sqrt (1 + u ^ 2) - v / Real.sqrt (1 + v ^ 2)| ≤ 2 * |u - v| := by
  set su := Real.sqrt (1 + u ^ 2)
  set sv := Real.sqrt (1 + v ^ 2)
  have hsu1 : 1 ≤ su := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hsv1 : 1 ≤ sv := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
  have hsu_pos : 0 < su := by linarith
  have hsv_pos : 0 < sv := by linarith
  have hv_le : |v| ≤ sv := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hu_le : |u| ≤ su := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_diff : |sv - su| ≤ |u - v| := by
    have hprod : (sv - su) * (sv + su) = (v - u) * (v + u) := by
      have hsu2 : su ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hsv2 : sv ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hsum_pos : 0 < sv + su := by linarith
    have hvu : |v + u| ≤ sv + su := (abs_add_le v u).trans (add_le_add hv_le hu_le)
    have h1 : |sv - su| * (sv + su) = |v - u| * |v + u| := by
      have := congrArg abs hprod
      rwa [abs_mul, abs_mul, abs_of_pos hsum_pos] at this
    have h2 : |v - u| * |v + u| ≤ |u - v| * (sv + su) := by
      rw [abs_sub_comm v u]
      exact mul_le_mul_of_nonneg_left hvu (abs_nonneg _)
    exact le_of_mul_le_mul_right (h1.symm ▸ h2) hsum_pos
  have h_eq : u / su - v / sv = (u - v) / su + (v / sv) * ((sv - su) / su) := by
    field_simp [hsu_pos.ne', hsv_pos.ne']
    ring
  rw [h_eq]
  have h1 : |(u - v) / su| ≤ |u - v| := by
    rw [abs_div, abs_of_pos hsu_pos]
    exact div_le_self (abs_nonneg _) hsu1
  have h2 : |(v / sv) * ((sv - su) / su)| ≤ |u - v| := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos hsv_pos, abs_of_pos hsu_pos]
    have hv_div : |v| / sv ≤ 1 := (div_le_one hsv_pos).mpr hv_le
    have hdiff_div : |sv - su| / su ≤ |u - v| :=
      (div_le_self (abs_nonneg _) hsu1).trans hsqrt_diff
    exact (mul_le_mul hv_div hdiff_div (div_nonneg (abs_nonneg _) hsu_pos.le) zero_le_one).trans_eq
      (one_mul _)
  exact (abs_add_le _ _).trans (by linarith)

private lemma spdDensity_ratio_eq {q : ℝ} (hq : |q| < 1) :
    (q / Real.sqrt (1 - q ^ 2)) / Real.sqrt (1 + (q / Real.sqrt (1 - q ^ 2)) ^ 2) = q := by
  have hq2 : q ^ 2 < 1 := by rcases abs_lt.mp hq with ⟨h1, h2⟩; nlinarith
  have h1q : 0 < 1 - q ^ 2 := by linarith
  have hs : 0 < Real.sqrt (1 - q ^ 2) := Real.sqrt_pos.mpr h1q
  have hsq : Real.sqrt (1 - q ^ 2) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt h1q.le
  have h1p : 1 + (q / Real.sqrt (1 - q ^ 2)) ^ 2 = (1 / Real.sqrt (1 - q ^ 2)) ^ 2 := by
    field_simp [hs.ne']
    nlinarith [hsq]
  rw [h1p, Real.sqrt_sq (by positivity)]
  field_simp [hs.ne']

private lemma abs_det_le_pt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hM : ∀ i j : Fin n, |M i j| ≤ B) :
    |M.det| ≤ (Nat.factorial n : ℝ) * B ^ n := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M (σ i) i|
        ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ n := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, Finset.abs_prod]
      calc
        ∏ i : Fin n, |M (σ i) i| ≤ ∏ _i : Fin n, B :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)
        _ = B ^ n := by simp
    _ = (Nat.factorial n : ℝ) * B ^ n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma cellMoment_sub_pow_le {a b η δ : ℝ} (hab : a < b) (k : ℕ)
    (hosc : ∀ y ∈ Icc a b, ∀ x ∈ Icc a b, dist y x < δ → |y ^ k - x ^ k| < η)
    {n : ℕ} (hstep_lt : gridStep a b (n + 1) < δ) (i : Fin (n + 1)) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1))) :
    |momentWeight a b (n + 1) k i / gridStep a b (n + 1) - x₀ ^ k| ≤ η := by
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  have hle_node := gridNode_le_of_le (n := n + 1) hab.le (Nat.le_succ i.val)
  have hlen : gridNode a b (n + 1) (i.val + 1) - gridNode a b (n + 1) i.val =
      gridStep a b (n + 1) := by
    simp [gridNode_apply]; ring
  have hsub_cell : Icc (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) ⊆
      Icc a b :=
    Icc_subset_Icc (gridNode_mem_Icc hab.le (Nat.le_of_lt i.isLt)).1
      (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt i.isLt)).2
  have hdiff_eq : momentWeight a b (n + 1) k i / gridStep a b (n + 1) - x₀ ^ k =
      (gridStep a b (n + 1))⁻¹ *
        ∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
          (y ^ k - x₀ ^ k) := by
    rw [momentWeight_def, div_eq_inv_mul,
      intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hlen, mul_sub,
      inv_mul_cancel_left₀ hstep_pos.ne']
  have hbd : |∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
      (y ^ k - x₀ ^ k)| ≤ η * gridStep a b (n + 1) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hle_node).trans ?_
    calc
      ∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), |y ^ k - x₀ ^ k|
          ≤ ∫ _y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), η := by
        refine intervalIntegral.integral_mono_on hle_node
          (((continuous_pow k).sub continuous_const).abs.intervalIntegrable _ _)
          intervalIntegrable_const fun y hy => ?_
        have hdist : dist y x₀ < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1, hx₀.2, hlen, hstep_lt],
            by linarith [hy.2, hx₀.1, hlen, hstep_lt]⟩
        exact (hosc y (hsub_cell hy) x₀ (hsub_cell hx₀) hdist).le
      _ = η * gridStep a b (n + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hstep_pos)]
  calc
    (gridStep a b (n + 1))⁻¹ *
        |∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), (y ^ k - x₀ ^ k)|
        ≤ (gridStep a b (n + 1))⁻¹ * (η * gridStep a b (n + 1)) :=
      mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hstep_pos.le)
    _ = η := by field_simp [hstep_pos.ne']

/-! ### Main pointwise convergence theorems for Eq. (7) minimizers -/

private lemma exists_kkt_multipliers_tendsto {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1)
    {vals : (n : ℕ) → Fin (n + 1) → ℝ}
    (hmin : ∀ᶠ n in atTop, IsDiscreteSPDMinimizer a b
      (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) (vals n)) :
    ∃ lam_n : (n : ℕ) → Fin (m + 1) → ℝ,
      Tendsto lam_n atTop (nhds lam) ∧
      ∀ᶠ n in atTop, ∀ i : Fin (n + 1),
        vals n i / Real.sqrt (1 + vals n i ^ 2) =
          max 0 (∑ k : Fin (m + 1), lam_n n k *
            (momentWeight a b (n + 1) k.val i / gridStep a b (n + 1))) := by
  -- Extract subinterval [u, v] where spdDensity lam ≥ c₀ > 0
  have hpoly : Continuous fun x : ℝ => ∑ i : Fin (m + 1), lam i * x ^ i.val :=
    continuous_finset_sum_pt Finset.univ fun i _ => continuous_const.mul (continuous_pow i.val)
  have habs : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [(hbound x hx).1], (hbound x hx).2⟩
  have hf_cont : ContinuousOn (spdDensity lam) (Icc a b) := by
    refine hpoly.continuousOn.div ?_ fun x hx => ?_
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (hpoly.pow 2))).continuousOn
    · have h0 := (hbound x hx).1
      have h1 := (hbound x hx).2
      have hpos : 0 < 1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr hpos).ne'
  have hpos_ex : ∃ x₀ ∈ Ioo a b, 0 < spdDensity lam x₀ := by
    by_contra hno
    push Not at hno
    have hle0 : ∫ x in a..b, spdDensity lam x ≤ 0 := by
      rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_nonpos_of_ae_restrict
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hno x hx)
    rw [rawMoment_def] at hmass
    simp only [pow_zero, one_mul] at hmass
    linarith
  rcases hpos_ex with ⟨x₀, hx₀, _⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hf_cont x₀ (Ioo_subset_Icc_self hx₀)
    (spdDensity lam x₀ / 2) (by linarith)
  set r₀ : ℝ := min (δ₀ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (by linarith) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  set u : ℝ := x₀ - r₀
  set v : ℝ := x₀ + r₀
  set c₀ : ℝ := spdDensity lam x₀ / 2
  have hau : a < u := by
    have : r₀ ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hx₀.1]
  have huv : u < v := by linarith
  have hvb : v < b := by
    have : r₀ ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hx₀.2]
  have hc₀_pos : 0 < c₀ := by
    rcases hx₀ with ⟨hx₀1, hx₀2⟩
    have hx₀_ab : x₀ ∈ Icc a b := ⟨hx₀1.le, hx₀2.le⟩
    have hpos_f : 0 < spdDensity lam x₀ := by
      by_contra hle
      push Not at hle
      have h0 : spdDensity lam x₀ = 0 := le_antisymm hle (by
        rw [spdDensity_def]
        exact div_nonneg (hbound x₀ hx₀_ab).1 (Real.sqrt_nonneg _))
      linarith [hδ₀_pos]
    exact div_pos hpos_f zero_lt_two
  have hfc₀ : ∀ x ∈ Icc u v, c₀ ≤ spdDensity lam x := by
    intro x hx
    have hr1 : r₀ ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r₀ ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hx_ab : x ∈ Icc a b := ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
    have hdist : dist x x₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have hr : r₀ ≤ δ₀ / 2 := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := hδ₀ x hx_ab hdist
    rw [Real.dist_eq, abs_lt] at hd
    dsimp only [c₀] at *
    linarith [hd.1]
  -- Subdivide [u, v] into m + 1 disjoint closed subintervals I_j = [uj j, vj j]
  let d : ℝ := (v - u) / (3 * (m + 1 : ℝ))
  have hd_pos : 0 < d := by positivity
  let uj : Fin (m + 1) → ℝ := fun j => u + (3 * (j.val : ℝ) + 1) * d
  let vj : Fin (m + 1) → ℝ := fun j => u + (3 * (j.val : ℝ) + 2) * d
  have huj_lt_vj : ∀ j : Fin (m + 1), uj j < vj j := fun j => by dsimp only [uj, vj]; nlinarith
  have hvj_lt_uj : ∀ j k : Fin (m + 1), j < k → vj j < uj k := fun j k hjk => by
    dsimp only [uj, vj]
    have hjk' : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hjk
    nlinarith
  have huj_ge_u : ∀ j : Fin (m + 1), u ≤ uj j := fun j => by
    dsimp only [uj]; have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _; nlinarith
  have hvj_le_v : ∀ j : Fin (m + 1), vj j ≤ v := fun j => by
    dsimp only [vj]
    have hj : (j.val : ℝ) + 1 ≤ (m + 1 : ℝ) := by exact_mod_cast j.isLt
    have h1 : (3 * (j.val : ℝ) + 2) * d ≤ (3 * (m + 1 : ℝ)) * d :=
      mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
    have h2 : (3 * (m + 1 : ℝ)) * d = v - u := by dsimp only [d]; field_simp
    linarith
  -- Compact box K_I = ∏_j [uj j, vj j]: Vandermonde det has strictly positive minimum η_V > 0!
  let K_I : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun j => Icc (uj j) (vj j)
  have hKI_compact : IsCompact K_I := isCompact_univ_pi fun _ => isCompact_Icc
  have hKI_ne : K_I.Nonempty := ⟨uj, fun j _ => ⟨le_rfl, (huj_lt_vj j).le⟩⟩
  let detV : (Fin (m + 1) → ℝ) → ℝ := fun y =>
    |(Matrix.of fun j k : Fin (m + 1) => (y j) ^ k.val).det|
  have hdetV_cont : Continuous detV :=
    continuous_abs.comp (continuous_det_fin_pt.comp
      (continuous_pi fun j => continuous_pi fun k => (continuous_apply j).pow k.val))
  obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
    hKI_compact.exists_isMinOn hKI_ne hdetV_cont.continuousOn
  have hηV_pos : 0 < detV y_min := by
    have hy_mono : StrictMono y_min := fun j k hjk =>
      (hy_min_mem j trivial).2.trans_lt ((hvj_lt_uj j k hjk).trans_le (hy_min_mem k trivial).1)
    exact abs_pos.mpr (vandermonde_det_ne_zero y_min hy_mono)
  set η_V : ℝ := detV y_min
  -- Uniform bound on entries of adjugate of matrices with entries in [-(R^m + 1), R^m + 1]
  let R : ℝ := max |a| |b| + 1
  have hR_pos : 0 < R := by positivity
  have hx_pow_le : ∀ x ∈ Icc a b, ∀ k : Fin (m + 1), |x ^ k.val| ≤ R ^ m := by
    intro x hx k
    have hx_abs : |x| ≤ R := by
      rw [abs_le]
      have ha : -R ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hb : b ≤ R := by linarith [le_abs_self b, le_max_right |a| |b|]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc
      |x ^ k.val| = |x| ^ k.val := abs_pow x k.val
      _ ≤ R ^ k.val := pow_le_pow_left₀ (abs_nonneg _) hx_abs k.val
      _ ≤ R ^ m := by
        have hR1 : 1 ≤ R := by linarith [le_max_left |a| |b|, abs_nonneg a]
        exact pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp k.isLt)
  have hpow_unif : ∀ k : Fin (m + 1), UniformContinuousOn (fun x : ℝ => x ^ k.val) (Icc a b) :=
    fun k => isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pow k.val).continuousOn
  have hl1 := tendsto_l1_discreteSPDMinimizer hab hbound hmass hmin
  -- Construct `s_n j ∈ S_n n j` minimizing `|vals n i - spdDensity lam (midpoint i)|`
  have hS_ne_ev : ∀ᶠ n in atTop, ∀ j : Fin (m + 1),
      (Finset.univ.filter fun i : Fin (n + 1) =>
        uj j ≤ gridNode a b (n + 1) i.val ∧ gridNode a b (n + 1) (i.val + 1) ≤ vj j).Nonempty := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (d / 4))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn j => ?_⟩
    have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
    have hstep_lt : gridStep a b (n + 1) < d / 4 := by
      rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have hN' : (b - a) / (d / 4) < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast
        linarith
      linarith [(div_lt_iff₀ (by positivity : 0 < d / 4)).mp hN']
    have huj_mem : uj j ∈ Icc a b :=
      ⟨hau.le.trans (huj_ge_u j), (huj_lt_vj j).le.trans ((hvj_le_v j).trans hvb.le)⟩
    have hvj_mem : vj j ∈ Icc a b :=
      ⟨hau.le.trans ((huj_ge_u j).trans (huj_lt_vj j).le), (hvj_le_v j).trans hvb.le⟩
    let p : ℕ := ⌈(uj j - a) / gridStep a b (n + 1)⌉₊
    have hp_ge : uj j ≤ gridNode a b (n + 1) p := by
      rw [gridNode_apply, ← sub_le_iff_le_add', ← div_le_iff₀ hstep_pos]
      exact Nat.le_ceil _
    have hp_lt : gridNode a b (n + 1) p - uj j < gridStep a b (n + 1) := by
      rw [gridNode_apply]
      have hceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr huj_mem.1) hstep_pos.le)
      have hmul : (p : ℝ) * gridStep a b (n + 1) <
          ((uj j - a) / gridStep a b (n + 1) + 1) * gridStep a b (n + 1) :=
        mul_lt_mul_of_pos_right hceil hstep_pos
      rw [add_mul, div_mul_cancel₀ _ hstep_pos.ne', one_mul] at hmul
      linarith
    have hp1_le : gridNode a b (n + 1) (p + 1) ≤ vj j := by
      have hlen_d : d ≤ vj j - uj j := by dsimp only [uj, vj]; linarith
      rw [gridNode_apply]; push_cast
      have hnode_p : gridNode a b (n + 1) p = a + p * gridStep a b (n + 1) := gridNode_apply _ _ _ _
      linarith
    have hpn : p < n + 1 := by
      have hpb : gridNode a b (n + 1) (p + 1) ≤ gridNode a b (n + 1) (n + 1) := by
        rw [gridNode_last (Nat.succ_ne_zero n)]
        exact hp1_le.trans hvj_mem.2
      exact Nat.lt_of_succ_le ((gridNode_strictMono hab (Nat.succ_pos n)).le_iff_le.mp hpb)
    exact ⟨⟨p, hpn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_ge, hp1_le⟩⟩
  let S_n : (n : ℕ) → Fin (m + 1) → Finset (Fin (n + 1)) := fun n j =>
    Finset.univ.filter fun i : Fin (n + 1) =>
      uj j ≤ gridNode a b (n + 1) i.val ∧ gridNode a b (n + 1) (i.val + 1) ≤ vj j
  let err_n : (n : ℕ) → Fin (n + 1) → ℝ := fun n i =>
    |vals n i - spdDensity lam (gridMidpoint a b (n + 1) i)|
  let s_n : (n : ℕ) → Fin (m + 1) → Fin (n + 1) := fun n j =>
    if h : (S_n n j).Nonempty then
      (Finset.exists_min_image (S_n n j) (err_n n) h).choose
    else ⟨0, Nat.succ_pos n⟩
  -- For any n with hS_ne n, s_n n is StrictMono, s_n n j ∈ S_n n j, and err_n n (s_n n j) → 0!
  have hs_props : ∀ n, (∀ j, (S_n n j).Nonempty) →
      StrictMono (s_n n) ∧
      (∀ j, s_n n j ∈ S_n n j) ∧
      (∀ j, ∀ i ∈ S_n n j, err_n n (s_n n j) ≤ err_n n i) := by
    intro n hne
    have hmem : ∀ j, s_n n j ∈ S_n n j := fun j => by
      dsimp only [s_n]
      rw [dite_eq_left (hne j)]
      exact (Finset.exists_min_image (S_n n j) (err_n n) (hne j)).choose_spec.1
    have hmin_e : ∀ j, ∀ i ∈ S_n n j, err_n n (s_n n j) ≤ err_n n i := fun j i hi => by
      dsimp only [s_n]
      rw [dite_eq_left (hne j)]
      exact (Finset.exists_min_image (S_n n j) (err_n n) (hne j)).choose_spec.2 i hi
    have hmono : StrictMono (s_n n) := by
      intro j k hjk
      have hj := (Finset.mem_filter.mp (hmem j)).2
      have hk := (Finset.mem_filter.mp (hmem k)).2
      have hlt_node : gridNode a b (n + 1) (s_n n j).val <
          gridNode a b (n + 1) (s_n n k).val := by
        have hlt_s := gridNode_strictMono hab (Nat.succ_pos n) (Nat.lt_succ_self (s_n n j).val)
        linarith [hj.2, hk.1, hvj_lt_uj j k hjk]
      exact (gridNode_strictMono hab (Nat.succ_pos n)).lt_iff_lt.mp hlt_node
    exact ⟨hmono, hmem, hmin_e⟩
  -- Define Bn_n and lam_n
  let Bn_n : (n : ℕ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun n =>
    Matrix.of fun j k => momentWeight a b (n + 1) k.val (s_n n j) / gridStep a b (n + 1)
  let lam_n : (n : ℕ) → Fin (m + 1) → ℝ := fun n =>
    (Bn_n n)⁻¹.mulVec fun j => vals n (s_n n j) / Real.sqrt (1 + vals n (s_n n j) ^ 2)
  have herr_tend : ∀ j : Fin (m + 1), Tendsto (fun n => err_n n (s_n n j)) atTop (nhds 0) := by
    intro j
    have hf_unif : UniformContinuousOn (spdDensity lam) (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
    have hf_int : IntervalIntegrable (spdDensity lam) volume a b :=
      hf_cont.intervalIntegrable_of_Icc hab.le
    rw [Metric.tendsto_atTop] at hl1 ⊢
    intro ε hε
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    set η : ℝ := d * ε / (4 * (b - a) + 4)
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := Metric.uniformContinuousOn_iff.mp hf_unif η hη_pos
    obtain ⟨N₁, hN₁⟩ := hl1 (d * ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((b - a) / min (d / 4) δ_f)
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hS_ne_ev
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hS_ne := hN₃ n hn3
    rcases hs_props n hS_ne with ⟨_, _, hmin_e⟩
    have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
    have hstep_lt : gridStep a b (n + 1) < min (d / 4) δ_f := by
      rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have hN2' : (b - a) / min (d / 4) δ_f < ((n + 1 : ℕ) : ℝ) := by
        have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
        push_cast; linarith
      linarith [(div_lt_iff₀ (lt_min (by positivity) hδ_f_pos)).mp hN2']
    have hstep_d4 : gridStep a b (n + 1) < d / 4 := hstep_lt.trans_le (min_le_left _ _)
    have hstep_df : gridStep a b (n + 1) < δ_f := hstep_lt.trans_le (min_le_right _ _)
    -- Show ∑ i ∈ S_n n j, gridStep ≥ d / 2
    have hcard_ge : d / 2 ≤ ((S_n n j).card : ℝ) * gridStep a b (n + 1) := by
      have huj_mem : uj j ∈ Icc a b :=
        ⟨hau.le.trans (huj_ge_u j), (huj_lt_vj j).le.trans ((hvj_le_v j).trans hvb.le)⟩
      have hvj_mem : vj j ∈ Icc a b :=
        ⟨hau.le.trans ((huj_ge_u j).trans (huj_lt_vj j).le), (hvj_le_v j).trans hvb.le⟩
      let p : ℕ := ⌈(uj j - a) / gridStep a b (n + 1)⌉₊
      let q : ℕ := ⌊(vj j - a) / gridStep a b (n + 1)⌋₊
      have hp_lt : gridNode a b (n + 1) p - uj j < gridStep a b (n + 1) := by
        rw [gridNode_apply]
        have hceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr huj_mem.1) hstep_pos.le)
        have hmul : (p : ℝ) * gridStep a b (n + 1) <
            ((uj j - a) / gridStep a b (n + 1) + 1) * gridStep a b (n + 1) :=
          mul_lt_mul_of_pos_right hceil hstep_pos
        rw [add_mul, div_mul_cancel₀ _ hstep_pos.ne', one_mul] at hmul
        linarith
      have hq_lt : vj j - gridNode a b (n + 1) q < gridStep a b (n + 1) := by
        rw [gridNode_apply]
        have hfl := Nat.lt_floor_add_one ((vj j - a) / gridStep a b (n + 1))
        have hmul : vj j - a < ((q : ℝ) + 1) * gridStep a b (n + 1) :=
          (div_lt_iff₀ hstep_pos).mp hfl
        linarith
      have hqn : q ≤ n + 1 := by
        have hq_le : gridNode a b (n + 1) q ≤ vj j := by
          rw [gridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hstep_pos]
          exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hvj_mem.1) hstep_pos.le)
        have hqb : gridNode a b (n + 1) q ≤ gridNode a b (n + 1) (n + 1) := by
          rw [gridNode_last (Nat.succ_ne_zero n)]; exact hq_le.trans hvj_mem.2
        exact (gridNode_strictMono hab (Nat.succ_pos n)).le_iff_le.mp hqb
      have hpq : p ≤ q := by
        have hp_ge : uj j ≤ gridNode a b (n + 1) p := by
          rw [gridNode_apply, ← sub_le_iff_le_add', ← div_le_iff₀ hstep_pos]
          exact Nat.le_ceil _
        have hq_le : gridNode a b (n + 1) q ≤ vj j := by
          rw [gridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hstep_pos]
          exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hvj_mem.1) hstep_pos.le)
        have hlen_d : d ≤ vj j - uj j := by dsimp only [uj, vj]; linarith
        exact (gridNode_strictMono hab (Nat.succ_pos n)).le_iff_le.mp (by linarith)
      have hsub_ico : (Finset.Ico p q).attach.map
          ⟨fun ⟨i, hi⟩ => ⟨i, (Finset.mem_Ico.mp hi).2.trans_le hqn⟩, by
            intro ⟨a1, _⟩ ⟨a2, _⟩ h; simp only [Fin.mk.injEq] at h; exact Subtype.ext h⟩ ⊆
          S_n n j := by
        intro i hi
        simp only [Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists, Finset.mem_Ico] at hi
        rcases hi with ⟨x, ⟨hpx, hxq⟩, rfl⟩
        simp only [S_n, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp_ge : uj j ≤ gridNode a b (n + 1) p := by
          rw [gridNode_apply, ← sub_le_iff_le_add', ← div_le_iff₀ hstep_pos]
          exact Nat.le_ceil _
        have hq_le : gridNode a b (n + 1) q ≤ vj j := by
          rw [gridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hstep_pos]
          exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hvj_mem.1) hstep_pos.le)
        have hmono := gridNode_strictMono hab (Nat.succ_pos n)
        exact ⟨hp_ge.trans (hmono.monotone hpx),
          (hmono.monotone (Nat.succ_le_of_lt hxq)).trans hq_le⟩
      have hcard_pq : q - p ≤ (S_n n j).card := by
        have := Finset.card_le_card hsub_ico
        simpa [Finset.card_map, Finset.card_attach, Nat.card_Ico] using this
      have hlen_diff : gridNode a b (n + 1) q - gridNode a b (n + 1) p =
          ((q - p : ℕ) : ℝ) * gridStep a b (n + 1) := by
        rw [Nat.cast_sub hpq, gridNode_apply, gridNode_apply]
        ring
      have hlen_d : d ≤ vj j - uj j := by dsimp only [uj, vj]; linarith
      have h1 : d / 2 ≤ ((q - p : ℕ) : ℝ) * gridStep a b (n + 1) := by linarith
      have h2 : ((q - p : ℕ) : ℝ) ≤ ((S_n n j).card : ℝ) := by exact_mod_cast hcard_pq
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hstep_pos.le)
    -- Bound ∑_{i ∈ S_n n j} gridStep * err_n n i ≤ ∫_a^b |g - f| + (b - a) * η
    have hsum_err : ∑ i ∈ S_n n j, gridStep a b (n + 1) * err_n n i ≤
        (∫ x in a..b, |piecewiseUniform a b (vals n) x - spdDensity lam x|) + (b - a) * η := by
      have hcell_bound : ∀ i ∈ S_n n j, gridStep a b (n + 1) * err_n n i ≤
          (∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
            |piecewiseUniform a b (vals n) x - spdDensity lam x|) +
            gridStep a b (n + 1) * η := by
        intro i _
        have hlen : gridNode a b (n + 1) (i.val + 1) - gridNode a b (n + 1) i.val =
            gridStep a b (n + 1) := by
          simp [gridNode_apply]; ring
        have hle_node := gridNode_le_of_le (n := n + 1) hab.le (Nat.le_succ i.val)
        have hsub_cell : Icc (gridNode a b (n + 1) i.val)
            (gridNode a b (n + 1) (i.val + 1)) ⊆ Icc a b :=
          Icc_subset_Icc (gridNode_mem_Icc hab.le (Nat.le_of_lt i.isLt)).1
            (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt i.isLt)).2
        have hmid_mem : gridMidpoint a b (n + 1) i ∈ Icc a b :=
          Ioo_subset_Icc_self (gridMidpoint_mem_Ioo hab i)
        have hpt : ∀ x ∈ Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)),
            err_n n i ≤ |piecewiseUniform a b (vals n) x - spdDensity lam x| + η := by
          intro x hx
          have hpw : piecewiseUniform a b (vals n) x = vals n i := by
            rw [piecewiseUniform_apply, Finset.sum_eq_single i]
            · exact indicator_of_mem hx _
            · intro r _ hri
              have hdisj : Disjoint
                  (Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)))
                  (Ico (gridNode a b (n + 1) r.val) (gridNode a b (n + 1) (r.val + 1))) := by
                rcases lt_trichotomy i.val r.val with hlt | heq | hgt
                · have := gridNode_le_of_le (n := n + 1) hab.le (Nat.succ_le_of_lt hlt)
                  exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.2, hz2.1]
                · exact absurd (Fin.ext heq) hri.symm
                · have := gridNode_le_of_le (n := n + 1) hab.le (Nat.succ_le_of_lt hgt)
                  exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.1, hz2.2]
              exact indicator_of_notMem (Set.disjoint_left.mp hdisj hx) _
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have hdist : dist x (gridMidpoint a b (n + 1) i) < δ_f := by
            rw [Real.dist_eq, abs_lt]
            have hmid_eq : gridMidpoint a b (n + 1) i =
                (gridNode a b (n + 1) i.val + gridNode a b (n + 1) (i.val + 1)) / 2 := by
              simp only [gridMidpoint_apply, gridNode_apply]; push_cast; ring
            exact ⟨by linarith [hx.1, hx.2, hlen, hmid_eq, hstep_df],
              by linarith [hx.1, hx.2, hlen, hmid_eq, hstep_df]⟩
          have hf_close := (hδ_f x (hsub_cell (Ico_subset_Icc_self hx))
            (gridMidpoint a b (n + 1) i) hmid_mem hdist).le
          dsimp only [err_n]
          rw [← hpw]
          have htri := abs_sub_abs_le_abs_sub (vals n i - spdDensity lam x)
            (vals n i - spdDensity lam (gridMidpoint a b (n + 1) i))
          have hsub_eq : (vals n i - spdDensity lam x) -
              (vals n i - spdDensity lam (gridMidpoint a b (n + 1) i)) =
              -(spdDensity lam x - spdDensity lam (gridMidpoint a b (n + 1) i)) := by ring
          have h1 :
              |piecewiseUniform a b (vals n) x - spdDensity lam (gridMidpoint a b (n + 1) i)| ≤
              |piecewiseUniform a b (vals n) x - spdDensity lam x| +
                |spdDensity lam x - spdDensity lam (gridMidpoint a b (n + 1) i)| := by
            have := abs_add_le (piecewiseUniform a b (vals n) x - spdDensity lam x)
              (spdDensity lam x - spdDensity lam (gridMidpoint a b (n + 1) i))
            simpa [sub_add_sub_cancel] using this
          rw [hpw] at h1 ⊢
          rw [Real.dist_eq] at hf_close
          linarith
        have hint_g : IntervalIntegrable
            (fun x => |piecewiseUniform a b (vals n) x - spdDensity lam x|) volume
            (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) := by
          have hsub :
              IntervalIntegrable (fun x => piecewiseUniform a b (vals n) x - spdDensity lam x)
              volume a b :=
            (intervalIntegrable_piecewiseUniform a b (vals n)).sub hf_int
          exact hsub.abs.mono_set (by rw [uIcc_of_le hle_node, uIcc_of_le hab.le]; exact hsub_cell)
        have hconst_int : gridStep a b (n + 1) * err_n n i =
            ∫ _x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), err_n n i := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
        have hrhs_int : (∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
            |piecewiseUniform a b (vals n) x - spdDensity lam x|) + gridStep a b (n + 1) * η =
            ∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
              (|piecewiseUniform a b (vals n) x - spdDensity lam x| + η) := by
          rw [intervalIntegral.integral_add hint_g intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
        rw [hconst_int, hrhs_int, intervalIntegral.integral_of_le hle_node,
          intervalIntegral.integral_of_le hle_node,
          ← setIntegral_congr_set Ico_ae_eq_Ioc, ← setIntegral_congr_set Ico_ae_eq_Ioc]
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ico_lt_top.ne)) ?_
          measurableSet_Ico hpt
        rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_node).mp
          (hint_g.add intervalIntegrable_const)
      have hsum_cells : ∑ i ∈ S_n n j, gridStep a b (n + 1) * err_n n i ≤
          ∑ i ∈ S_n n j,
            ((∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
              |piecewiseUniform a b (vals n) x - spdDensity lam x|) +
              gridStep a b (n + 1) * η) :=
        Finset.sum_le_sum hcell_bound
      rw [Finset.sum_add_distrib] at hsum_cells
      have hsum_int_le : ∑ i ∈ S_n n j,
          (∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
            |piecewiseUniform a b (vals n) x - spdDensity lam x|) ≤
          ∫ x in a..b, |piecewiseUniform a b (vals n) x - spdDensity lam x| := by
        have hsub_all : ∑ i ∈ S_n n j,
            (∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
              |piecewiseUniform a b (vals n) x - spdDensity lam x|) ≤
            ∑ i : Fin (n + 1),
              (∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
                |piecewiseUniform a b (vals n) x - spdDensity lam x|) :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            intervalIntegral.integral_nonneg
              (gridNode_le_of_le (n := n + 1) hab.le (Nat.le_succ i.val)) fun _ _ => abs_nonneg _
        have hsplit_all :
            ∑ i : Fin (n + 1),
              (∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
                |piecewiseUniform a b (vals n) x - spdDensity lam x|) =
              ∫ x in a..b, |piecewiseUniform a b (vals n) x - spdDensity lam x| := by
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (f := fun x => |piecewiseUniform a b (vals n) x - spdDensity lam x|)
            (a := gridNode a b (n + 1)) (n := n + 1) fun k hk => by
              refine ((intervalIntegrable_piecewiseUniform a b (vals n)).sub hf_int).abs.mono_set ?_
              rw [uIcc_of_le (gridNode_le_of_le (n := n + 1) hab.le (Nat.le_succ k)),
                uIcc_of_le hab.le]
              exact Icc_subset_Icc (gridNode_mem_Icc hab.le hk.le).1
                (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt hk)).2
          rwa [gridNode_zero, gridNode_last (Nat.succ_ne_zero n),
            ← Fin.sum_univ_eq_sum_range] at hadj
        exact hsub_all.trans_eq hsplit_all
      have hsum_eta_le : ∑ _i ∈ S_n n j, gridStep a b (n + 1) * η ≤ (b - a) * η := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have hcard_le : ((S_n n j).card : ℝ) * gridStep a b (n + 1) ≤ b - a := by
          have h1 : ((S_n n j).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_univ (S_n n j)).trans_eq (Fintype.card_fin (n + 1))
          calc
            ((S_n n j).card : ℝ) * gridStep a b (n + 1)
                ≤ ((n + 1 : ℕ) : ℝ) * gridStep a b (n + 1) :=
              mul_le_mul_of_nonneg_right h1 hstep_pos.le
            _ = b - a := by
              rw [gridStep_def]; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hn1]
        exact mul_le_mul_of_nonneg_right hcard_le hη_pos.le
      exact hsum_cells.trans (add_le_add hsum_int_le hsum_eta_le)
    have hl1_n :
        (∫ x in a..b, |piecewiseUniform a b (vals n) x - spdDensity lam x|) < d * ε / 4 := by
      have hd := hN₁ n hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _)] at hd
      exact hd
    have hba_eta : (b - a) * η < d * ε / 4 := by
      dsimp only [η]
      have h1 : (b - a) * (d * ε / (4 * (b - a) + 4)) =
          (d * ε / 4) * ((4 * (b - a)) / (4 * (b - a) + 4)) := by ring
      rw [h1]
      have hlt1 : (4 * (b - a)) / (4 * (b - a) + 4) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith [show 0 < d * ε / 4 by positivity]
    have hmin_sum : ((S_n n j).card : ℝ) * gridStep a b (n + 1) * err_n n (s_n n j) ≤
        ∑ i ∈ S_n n j, gridStep a b (n + 1) * err_n n i := by
      calc
        ((S_n n j).card : ℝ) * gridStep a b (n + 1) * err_n n (s_n n j)
            = ∑ _i ∈ S_n n j, gridStep a b (n + 1) * err_n n (s_n n j) := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ S_n n j, gridStep a b (n + 1) * err_n n i :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin_e j i hi) hstep_pos.le
    have herr_nonneg : 0 ≤ err_n n (s_n n j) := abs_nonneg _
    have hfinal : (d / 2) * err_n n (s_n n j) < d * ε / 2 := by
      calc
        (d / 2) * err_n n (s_n n j)
            ≤ ((S_n n j).card : ℝ) * gridStep a b (n + 1) * err_n n (s_n n j) :=
          mul_le_mul_of_nonneg_right hcard_ge herr_nonneg
        _ ≤ ∑ i ∈ S_n n j, gridStep a b (n + 1) * err_n n i := hmin_sum
        _ ≤ (∫ x in a..b, |piecewiseUniform a b (vals n) x - spdDensity lam x|) + (b - a) * η :=
          hsum_err
        _ < d * ε / 4 + d * ε / 4 := add_lt_add hl1_n hba_eta
        _ = d * ε / 2 := by ring
    have herr_lt : err_n n (s_n n j) < ε := by nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nonneg]
    exact herr_lt
  have hBn_V_tend : ∀ η > 0, ∀ᶠ n in atTop,
      ∀ j k : Fin (m + 1), |Bn_n n j k - (gridMidpoint a b (n + 1) (s_n n j)) ^ k.val| ≤ η := by
    intro η hη
    have hδ_ex : ∀ k : Fin (m + 1), ∃ δ > 0, ∀ y ∈ Icc a b, ∀ x ∈ Icc a b,
        dist y x < δ → |y ^ k.val - x ^ k.val| < η := fun k =>
      Metric.uniformContinuousOn_iff.mp (hpow_unif k) η hη
    choose δk hδk_pos hδk using hδ_ex
    obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image Finset.univ δk ⟨0, Finset.mem_univ _⟩
    set δ_min : ℝ := δk k₀
    have hδ_pos : 0 < δ_min := hδk_pos k₀
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_min)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn j k => ?_⟩
    have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
    have hstep_lt : gridStep a b (n + 1) < δ_min := by
      rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have hN' : (b - a) / δ_min < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      linarith [(div_lt_iff₀ hδ_pos).mp hN']
    have hmid_mem : gridMidpoint a b (n + 1) (s_n n j) ∈
        Icc (gridNode a b (n + 1) (s_n n j).val)
          (gridNode a b (n + 1) ((s_n n j).val + 1)) := by
      simp only [mem_Icc, gridMidpoint_apply, gridNode_apply]
      push_cast
      exact ⟨by linarith, by linarith⟩
    exact cellMoment_sub_pow_le hab k.val (fun y hy x hx hdist =>
      hδk k y hy x hx (hdist.trans_le (hk₀_min k (Finset.mem_univ k)))) hstep_lt (s_n n j) hmid_mem
  have hBn_entry : ∀ n : ℕ, ∀ j k : Fin (m + 1), |Bn_n n j k| ≤ R ^ m := by
    intro n j k
    have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
    have hle_node := gridNode_le_of_le (n := n + 1) hab.le (Nat.le_succ (s_n n j).val)
    have hlen : gridNode a b (n + 1) ((s_n n j).val + 1) - gridNode a b (n + 1) (s_n n j).val =
        gridStep a b (n + 1) := by
      simp [gridNode_apply]; ring
    have hsub_cell : Icc (gridNode a b (n + 1) (s_n n j).val)
        (gridNode a b (n + 1) ((s_n n j).val + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (gridNode_mem_Icc hab.le (Nat.le_of_lt (s_n n j).isLt)).1
        (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt (s_n n j).isLt)).2
    dsimp only [Bn_n, Matrix.of_apply]
    rw [abs_div, abs_of_pos hstep_pos, div_le_iff₀ hstep_pos, momentWeight_def]
    refine (intervalIntegral.abs_integral_le_integral_abs hle_node).trans ?_
    calc
      ∫ x in gridNode a b (n + 1) (s_n n j).val..gridNode a b (n + 1) ((s_n n j).val + 1),
          |x ^ k.val|
          ≤ ∫ _x in gridNode a b (n + 1) (s_n n j).val..gridNode a b (n + 1) ((s_n n j).val + 1),
            R ^ m :=
        intervalIntegral.integral_mono_on hle_node
          ((continuous_pow k.val).abs.intervalIntegrable _ _) intervalIntegrable_const
          fun x hx => hx_pow_le x (hsub_cell hx) k
      _ = R ^ m * gridStep a b (n + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
  have hdet_inv_bound : ∃ C_lam > 0, ∀ᶠ n in atTop,
      (Bn_n n).det ≠ 0 ∧ ∀ k j : Fin (m + 1), |(Bn_n n)⁻¹ k j| ≤ C_lam := by
    have hR1 : 1 ≤ R := by linarith [le_max_left |a| |b|, abs_nonneg a]
    have hRm1 : 1 ≤ R ^ m := one_le_pow₀ hR1
    set K_det : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (R ^ m) ^ (m + 1) + 1
    have hKdet_pos : 0 < K_det := by positivity
    set δ_d : ℝ := η_V / (2 * K_det)
    have hδd_pos : 0 < δ_d := by positivity
    set C_lam : ℝ :=
      (2 / η_V) * ((Nat.factorial (m + 1) : ℝ) * (R ^ m) ^ (m + 1)) + 1
    refine ⟨C_lam, by positivity, ?_⟩
    filter_upwards [hS_ne_ev, hBn_V_tend δ_d hδd_pos] with n hS_ne hBn_close
    let V_n : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun j k => (gridMidpoint a b (n + 1) (s_n n j)) ^ k.val
    have hy_KI : (fun j => gridMidpoint a b (n + 1) (s_n n j)) ∈ K_I := by
      intro j _
      have hmem := (Finset.mem_filter.mp ((hs_props n hS_ne).2.1 j)).2
      have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
      have hmid_le : gridNode a b (n + 1) (s_n n j).val ≤ gridMidpoint a b (n + 1) (s_n n j) ∧
          gridMidpoint a b (n + 1) (s_n n j) ≤ gridNode a b (n + 1) ((s_n n j).val + 1) := by
        simp only [gridMidpoint_apply, gridNode_apply]; push_cast
        exact ⟨by linarith, by linarith⟩
      exact ⟨hmem.1.trans hmid_le.1, hmid_le.2.trans hmem.2⟩
    have hV_det : η_V ≤ |V_n.det| := hy_min_le hy_KI
    have hV_entry : ∀ j k : Fin (m + 1), |V_n j k| ≤ R ^ m := fun j k =>
      hx_pow_le _ (Ioo_subset_Icc_self (gridMidpoint_mem_Ioo hab (s_n n j))) k
    have hdet_diff : |(Bn_n n).det - V_n.det| ≤ η_V / 2 := by
      have hdd := abs_det_sub_det_le (Bn_n n) V_n hRm1 hδd_pos.le (hBn_entry n) hV_entry
        hBn_close
      have hK_le : ((Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (R ^ m) ^ (m + 1)) * δ_d ≤
          K_det * (η_V / (2 * K_det)) :=
        mul_le_mul (by linarith) le_rfl hδd_pos.le hKdet_pos.le
      have hK_eq : K_det * (η_V / (2 * K_det)) = η_V / 2 := by field_simp [hKdet_pos.ne']
      exact hdd.trans (hK_le.trans_eq hK_eq)
    have hBdet_ge : η_V / 2 ≤ |(Bn_n n).det| := by
      have := abs_sub_abs_le_abs_sub V_n.det (Bn_n n).det
      rw [abs_sub_comm] at this
      linarith
    have hBdet_ne : (Bn_n n).det ≠ 0 := abs_pos.mp (by linarith)
    refine ⟨hBdet_ne, fun k j => ?_⟩
    have hadj_le : |(Bn_n n).adjugate k j| ≤ (Nat.factorial (m + 1) : ℝ) * (R ^ m) ^ (m + 1) := by
      rw [Matrix.adjugate_apply]
      refine abs_det_le_pt _ (by linarith) fun r c => ?_
      by_cases hr : r = j
      · subst hr
        rw [Matrix.updateRow_self]
        by_cases hc : c = k
        · subst hc; simp [hRm1]
        · simp [Pi.single_eq_of_ne hc, show (0 : ℝ) ≤ R ^ m by linarith]
      · rw [Matrix.updateRow_ne hr]
        exact hBn_entry n r c
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, abs_mul, abs_inv]
    have hinv_le : |(Bn_n n).det|⁻¹ ≤ 2 / η_V :=
      (inv_anti₀ (by linarith) hBdet_ge).trans_eq (by rw [inv_div])
    have hmul := mul_le_mul hinv_le hadj_le (abs_nonneg _) (by positivity)
    exact hmul.trans (by dsimp only [C_lam]; linarith)
  rcases hdet_inv_bound with ⟨C_lam, hC_lam_pos, hdet_inv_ev⟩
  refine ⟨lam_n, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro k₀
    rw [Metric.tendsto_atTop]
    intro ε hε
    set B_lam : ℝ := ∑ k : Fin (m + 1), |lam k| + 1
    have hBlam_pos : 0 < B_lam := by positivity
    set η_err : ℝ := ε / (8 * (m + 1 : ℝ) * C_lam)
    set η_V : ℝ := ε / (4 * (m + 1 : ℝ) * C_lam * B_lam)
    have hηerr_pos : 0 < η_err := by positivity
    have hηV_pos' : 0 < η_V := by positivity
    have herr_ev : ∀ᶠ n in atTop, ∀ j : Fin (m + 1), err_n n (s_n n j) < η_err :=
      Filter.eventually_all.mpr fun j => (herr_tend j).eventually (Iio_mem_nhds hηerr_pos)
    have hev : ∀ᶠ n in atTop, |lam_n n k₀ - lam k₀| < ε := by
      filter_upwards [hdet_inv_ev, herr_ev, hBn_V_tend η_V hηV_pos'] with n
        ⟨hdet_ne, hinv_bd⟩ herr_n hV_n
      let r_n : Fin (m + 1) → ℝ := fun j =>
        vals n (s_n n j) / Real.sqrt (1 + vals n (s_n n j) ^ 2)
      let res_n : Fin (m + 1) → ℝ := r_n - (Bn_n n).mulVec lam
      have hmul_eq : lam_n n - lam = (Bn_n n)⁻¹.mulVec res_n := by
        dsimp only [lam_n, res_n, r_n]
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
      have hres_bd : ∀ j : Fin (m + 1), |res_n j| < ε / (2 * (m + 1 : ℝ) * C_lam) := by
        intro j
        set y := gridMidpoint a b (n + 1) (s_n n j)
        have hy_ab : y ∈ Icc a b := Ioo_subset_Icc_self (gridMidpoint_mem_Ioo hab (s_n n j))
        set f_y := spdDensity lam y
        have hfy_ratio : f_y / Real.sqrt (1 + f_y ^ 2) = ∑ k : Fin (m + 1), lam k * y ^ k.val := by
          dsimp only [f_y]
          rw [spdDensity_def]
          exact spdDensity_ratio_eq (habs y hy_ab)
        have h1 : |r_n j - f_y / Real.sqrt (1 + f_y ^ 2)| ≤ 2 * err_n n (s_n n j) :=
          abs_ratio_sub_ratio_le (vals n (s_n n j)) f_y
        have h2 : |f_y / Real.sqrt (1 + f_y ^ 2) - ((Bn_n n).mulVec lam) j| ≤
            B_lam * η_V := by
          rw [hfy_ratio]
          dsimp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ k : Fin (m + 1), |lam k * y ^ k.val - Bn_n n j k * lam k|
                = ∑ k : Fin (m + 1), |lam k| * |Bn_n n j k - y ^ k.val| := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [show lam k * y ^ k.val - Bn_n n j k * lam k =
                    lam k * (-(Bn_n n j k - y ^ k.val)) by ring, abs_mul, abs_neg]
            _ ≤ ∑ k : Fin (m + 1), |lam k| * η_V :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hV_n j k) (abs_nonneg _)
            _ = (∑ k : Fin (m + 1), |lam k|) * η_V := (Finset.sum_mul _ _ _).symm
            _ ≤ B_lam * η_V := by
              refine mul_le_mul_of_nonneg_right (by dsimp only [B_lam]; linarith) hηV_pos'.le
        have htri : |res_n j| ≤ 2 * err_n n (s_n n j) + B_lam * η_V := by
          dsimp only [res_n]
          calc
            |r_n j - ((Bn_n n).mulVec lam) j|
                = |(r_n j - f_y / Real.sqrt (1 + f_y ^ 2)) +
                    (f_y / Real.sqrt (1 + f_y ^ 2) - ((Bn_n n).mulVec lam) j)| := by ring_nf
            _ ≤ |r_n j - f_y / Real.sqrt (1 + f_y ^ 2)| +
                  |f_y / Real.sqrt (1 + f_y ^ 2) - ((Bn_n n).mulVec lam) j| := abs_add_le _ _
            _ ≤ 2 * err_n n (s_n n j) + B_lam * η_V := add_le_add h1 h2
        have h_e1 : 2 * err_n n (s_n n j) < ε / (4 * (m + 1 : ℝ) * C_lam) := by
          have := mul_lt_mul_of_pos_left (herr_n j) zero_lt_two
          calc
            2 * err_n n (s_n n j) < 2 * η_err := this
            _ = ε / (4 * (m + 1 : ℝ) * C_lam) := by
              have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
              dsimp only [η_err]; field_simp [hm1, hC_lam_pos.ne']; ring
        have h_e2 : B_lam * η_V = ε / (4 * (m + 1 : ℝ) * C_lam) := by
          dsimp only [η_V]; field_simp [hBlam_pos.ne']
        have h_half : ε / (4 * (m + 1 : ℝ) * C_lam) + ε / (4 * (m + 1 : ℝ) * C_lam) =
            ε / (2 * (m + 1 : ℝ) * C_lam) := by
          have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hC_lam_pos.ne']
          ring
        linarith
      have hk₀_eq : lam_n n k₀ - lam k₀ = ∑ j : Fin (m + 1), (Bn_n n)⁻¹ k₀ j * res_n j := by
        exact congrFun hmul_eq k₀
      rw [hk₀_eq]
      calc
        |∑ j : Fin (m + 1), (Bn_n n)⁻¹ k₀ j * res_n j|
            ≤ ∑ j : Fin (m + 1), |(Bn_n n)⁻¹ k₀ j * res_n j| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _j : Fin (m + 1), C_lam * (ε / (2 * (m + 1 : ℝ) * C_lam)) := by
          refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_univ _, ?_⟩
          · intro j _
            rw [abs_mul]
            exact mul_le_mul (hinv_bd k₀ j) (hres_bd j).le (abs_nonneg _) hC_lam_pos.le
          · rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (hinv_bd k₀ 0) (abs_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left (hres_bd 0) hC_lam_pos)
        _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm1, hC_lam_pos.ne']
        _ < ε := by linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    exact ⟨N, fun n hn => hN n hn⟩
  · have herr_ev : ∀ᶠ n in atTop, ∀ j : Fin (m + 1), err_n n (s_n n j) < c₀ / 2 :=
      Filter.eventually_all.mpr fun j => (herr_tend j).eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hmin, hS_ne_ev, herr_ev] with n hn_min hS_ne herr_n i
    rcases hs_props n hS_ne with ⟨hs_mono, hs_mem, _⟩
    have hs_pos : ∀ j : Fin (m + 1), 0 < vals n (s_n n j) := by
      intro j
      have hmem := (Finset.mem_filter.mp (hs_mem j)).2
      have hmid_uv : gridMidpoint a b (n + 1) (s_n n j) ∈ Icc u v := by
        simp only [mem_Icc, gridMidpoint_apply]
        have hn0 : gridNode a b (n + 1) (s_n n j).val =
            a + ((s_n n j).val : ℝ) * gridStep a b (n + 1) := gridNode_apply _ _ _ _
        have hn1 : gridNode a b (n + 1) ((s_n n j).val + 1) =
            a + (((s_n n j).val : ℝ) + 1) * gridStep a b (n + 1) := by
          rw [gridNode_apply]; push_cast; ring
        have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
        exact ⟨by linarith [hmem.1, hn0, hn1, huj_ge_u j],
          by linarith [hmem.2, hn0, hn1, hvj_le_v j]⟩
      have hfc := hfc₀ _ hmid_uv
      have herr_j := herr_n j
      dsimp only [err_n] at herr_j
      rw [abs_lt] at herr_j
      linarith
    exact discrete_kkt_eq_max hab _ (vals n) hn_min (s_n n) hs_mono hs_pos i

private lemma eq_div_sqrt_one_sub_sq_of_ratio_eq {u q : ℝ} (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : u / Real.sqrt (1 + u ^ 2) = q) :
    u = q / Real.sqrt (1 - q ^ 2) := by
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have h1q : 0 < 1 - q ^ 2 := by nlinarith
  have hs1u : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u
  have hsq : u ^ 2 = q ^ 2 * (1 + u ^ 2) := by
    have h1 : u = q * Real.sqrt (1 + u ^ 2) := (div_eq_iff hs1u.ne').mp h
    calc
      u ^ 2 = (q * Real.sqrt (1 + u ^ 2)) ^ 2 := by conv_lhs => rw [h1]
      _ = q ^ 2 * (Real.sqrt (1 + u ^ 2)) ^ 2 := mul_pow _ _ _
      _ = q ^ 2 * (1 + u ^ 2) := by rw [Real.sq_sqrt h1u.le]
  have hsq' : u ^ 2 = (q / Real.sqrt (1 - q ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1q.le, eq_div_iff h1q.ne']
    linarith
  have hrhs_nn : 0 ≤ q / Real.sqrt (1 - q ^ 2) := div_nonneg hq0 (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hu, ← Real.sqrt_sq hrhs_nn, hsq']

private lemma tendsto_cell_value_of_mem_Icc {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1)
    {vals : (n : ℕ) → Fin (n + 1) → ℝ}
    (hmin : ∀ᶠ n in atTop, IsDiscreteSPDMinimizer a b
      (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) (vals n))
    {x : ℝ} (hx : x ∈ Icc a b) (i_n : (n : ℕ) → Fin (n + 1))
    (hi_n : ∀ n : ℕ, gridNode a b (n + 1) (i_n n).val ≤ x ∧
      x ≤ gridNode a b (n + 1) ((i_n n).val + 1)) :
    Tendsto (fun n : ℕ => vals n (i_n n)) atTop (nhds (spdDensity lam x)) := by
  obtain ⟨lam_n, hlam_tend, hkkt_ev⟩ :=
    exists_kkt_multipliers_tendsto hab hbound hmass hmin
  have hpow_unif : ∀ k : Fin (m + 1), UniformContinuousOn (fun y : ℝ => y ^ k.val) (Icc a b) :=
    fun k => isCompact_Icc.uniformContinuousOn_of_continuous (continuous_pow k.val).continuousOn
  have hmom_tend : ∀ k : Fin (m + 1),
      Tendsto (fun n : ℕ => momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1))
        atTop (nhds (x ^ k.val)) := by
    intro k
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hpow_unif k) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hstep_lt : gridStep a b (n + 1) < δ := by
      rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      have hN' : (b - a) / δ < ((n + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        push_cast; linarith
      linarith [(div_lt_iff₀ hδ_pos).mp hN']
    have hbd := cellMoment_sub_pow_le hab k.val hδ hstep_lt (i_n n) (hi_n n)
    rw [Real.dist_eq]
    exact hbd.trans_lt (by linarith)
  have hQ_cont : Continuous fun p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      ∑ k : Fin (m + 1), p.1 k * p.2 k :=
    continuous_finset_sum_pt Finset.univ fun k _ =>
      ((continuous_apply k).comp continuous_fst).mul ((continuous_apply k).comp continuous_snd)
  have hp_tend : Tendsto (fun n : ℕ =>
      (lam_n n, fun k : Fin (m + 1) =>
        momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1)))
      atTop (nhds (lam, fun k : Fin (m + 1) => x ^ k.val)) := by
    rw [nhds_prod_eq]
    exact hlam_tend.prodMk (tendsto_pi_nhds.mpr hmom_tend)
  have hQ_tend : Tendsto (fun n : ℕ => ∑ k : Fin (m + 1),
      lam_n n k * (momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1)))
      atTop (nhds (∑ k : Fin (m + 1), lam k * x ^ k.val)) :=
    (hQ_cont.tendsto _).comp hp_tend
  have hmax_tend : Tendsto (fun n : ℕ => max 0 (∑ k : Fin (m + 1),
      lam_n n k * (momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1))))
      atTop (nhds (∑ k : Fin (m + 1), lam k * x ^ k.val)) := by
    have h1 := ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousAt.tendsto.comp
      hQ_tend
    have hmax_eq : max (0 : ℝ) (∑ k : Fin (m + 1), lam k * x ^ k.val) =
        ∑ k : Fin (m + 1), lam k * x ^ k.val := max_eq_right (hbound x hx).1
    simpa [Function.comp_def, hmax_eq] using h1
  set P_x : ℝ := ∑ k : Fin (m + 1), lam k * x ^ k.val
  have hPx_lt1 : P_x < 1 := (hbound x hx).2
  have hq_lt1 : ∀ᶠ n in atTop,
      max 0 (∑ k : Fin (m + 1),
        lam_n n k * (momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1))) < 1 :=
    hmax_tend.eventually (Iio_mem_nhds hPx_lt1)
  have hpsi_cont : ContinuousAt (fun q : ℝ => q / Real.sqrt (1 - q ^ 2)) P_x := by
    refine ContinuousAt.div continuousAt_id ?_ ?_
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
    · have h0 := (hbound x hx).1
      have h1 : 0 < 1 - P_x ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr h1).ne'
  have hpsi_tend : Tendsto (fun n : ℕ =>
      (max 0 (∑ k : Fin (m + 1),
        lam_n n k * (momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1)))) /
      Real.sqrt (1 - (max 0 (∑ k : Fin (m + 1),
        lam_n n k * (momentWeight a b (n + 1) k.val (i_n n) / gridStep a b (n + 1)))) ^ 2))
      atTop (nhds (spdDensity lam x)) := by
    rw [spdDensity_def]
    exact hpsi_cont.tendsto.comp hmax_tend
  refine hpsi_tend.congr' ?_
  filter_upwards [hmin, hkkt_ev, hq_lt1] with n hn_min hkkt_n hq1
  have hratio := hkkt_n (i_n n)
  exact (eq_div_sqrt_one_sub_sq_of_ratio_eq (hn_min.1.1 (i_n n)) (le_max_left _ _) hq1
    hratio).symm

/-- Any sequence of discrete Eq. (7) minimizers `vals n` converges pointwise on `[a, b)` to
the continuous shortest-path density `spdDensity lam` (`SPDLaTeX.tex:210-218`). -/
theorem tendsto_discreteSPDMinimizer_on_Ico {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1)
    {vals : (n : ℕ) → Fin (n + 1) → ℝ}
    (hmin : ∀ᶠ n in atTop, IsDiscreteSPDMinimizer a b
      (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) (vals n))
    {x : ℝ} (hx : x ∈ Ico a b) :
    Tendsto (fun n : ℕ => piecewiseUniform a b (vals n) x)
      atTop (nhds (spdDensity lam x)) := by
  have hcell : ∀ n : ℕ, ∃ i : Fin (n + 1),
      x ∈ Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) := by
    intro n
    have hmem : x ∈ ⋃ i : Fin (n + 1),
        Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) := by
      rw [← Ico_eq_biUnion_gridNode hab.le (Nat.succ_pos n)]
      exact hx
    exact mem_iUnion.mp hmem
  choose i_n hi_n using hcell
  have htend := tendsto_cell_value_of_mem_Icc hab hbound hmass hmin (Ico_subset_Icc_self hx)
    i_n fun n => Ico_subset_Icc_self (hi_n n)
  refine htend.congr fun n => ?_
  symm
  rw [piecewiseUniform_apply, Finset.sum_eq_single (i_n n)]
  · exact indicator_of_mem (hi_n n) _
  · intro j _ hji
    have hdisj : Disjoint
        (Ico (gridNode a b (n + 1) (i_n n).val) (gridNode a b (n + 1) ((i_n n).val + 1)))
        (Ico (gridNode a b (n + 1) j.val) (gridNode a b (n + 1) (j.val + 1))) := by
      rcases lt_trichotomy (i_n n).val j.val with hlt | heq | hgt
      · have := gridNode_le_of_le (n := n + 1) hab.le (Nat.succ_le_of_lt hlt)
        exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.2, hz2.1]
      · exact absurd (Fin.ext heq) hji.symm
      · have := gridNode_le_of_le (n := n + 1) hab.le (Nat.succ_le_of_lt hgt)
        exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.1, hz2.2]
    exact indicator_of_notMem (Set.disjoint_left.mp hdisj (hi_n n)) _
  · intro hi; exact absurd (Finset.mem_univ (i_n n)) hi

/-- At the right endpoint `b` (where `piecewiseUniform` vanishes by half-open cell convention),
the final cell decision variable `vals n ⟨n, Nat.lt_succ_self n⟩` of any sequence of discrete
Eq. (7) minimizers converges to `spdDensity lam b` (`SPDLaTeX.tex:210-218`). -/
theorem tendsto_discreteSPDMinimizer_right {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1)
    {vals : (n : ℕ) → Fin (n + 1) → ℝ}
    (hmin : ∀ᶠ n in atTop, IsDiscreteSPDMinimizer a b
      (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) (vals n)) :
    Tendsto (fun n : ℕ => vals n ⟨n, Nat.lt_succ_self n⟩)
      atTop (nhds (spdDensity lam b)) := by
  refine tendsto_cell_value_of_mem_Icc hab hbound hmass hmin (right_mem_Icc.mpr hab.le)
    (fun n => ⟨n, Nat.lt_succ_self n⟩) fun n => ?_
  have h1 := (gridNode_mem_Icc (n := n + 1) hab.le (Nat.le_succ n)).2
  have h2 : gridNode a b (n + 1) (n + 1) = b := gridNode_last (Nat.succ_ne_zero n)
  exact ⟨h1, h2.ge⟩

end Papers.arxiv_1508_01146
