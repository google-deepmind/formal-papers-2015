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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Euler–Lagrange Optimality and Moment Properties of Shortest Path Distributions

This module formalizes Section 3 (Eqs. (1)–(3)) and Section 5 (Eq. (8), `m ∈ {1, 2}`) of Beyer
(`arXiv:1508.01146v2`) under standard Lean axioms.

## Main results

* `hasDerivAt_isoperimetricLagrangian`, `hasDerivAt_deriv_isoperimetricLagrangian`,
  `second_deriv_isoperimetricLagrangian_pos`: first and second `u`-derivatives of the
  isoperimetric Lagrangian `√(1 + u²) + ∑_{i=0}^m λ_i x^i u`, establishing strict convexity
  in `u`.
* `eulerLagrange_spd_iff`, `eulerLagrange_spd_neg_iff`: algebraic equivalence between the
  Euler–Lagrange stationarity equation `u / √(1 + u²) - p = 0` (`|p| < 1`) and the
  shortest-path density formula `u = p / √(1 - p²)`.
* `sqrt_one_add_sq_sub_ge`, `sqrt_one_add_sq_sub_eq_iff`: strict supporting tangent inequality
  `(v / √(1 + v²)) (u - v) ≤ √(1 + u²) - √(1 + v²)` with equality if and only if `u = v`.
* `spdDensity_isDensityOn`, `spdDensity_minimizes_cdfPathLength`,
  `spdDensity_unique_minimizer`: admissibility, global CDF path length minimality, and
  almost-everywhere uniqueness of `spdDensity lam` among interval-integrable functions on
  `[a, b]` sharing the same raw moments of orders `0, …, m`.
* `differenceRatio_ge_one`, `differenceRatio_gt_one`: non-triviality bounds `1 ≤ r` (and
  `1 < r` under strict path length improvement) for the difference ratio (Section 5.2, Eq. (8)).
* `even_symmetrization_cdfPathLength_le`: on symmetric domains `[-b, b]`, even symmetrization
  `g(x) = (f(x) + f(-x)) / 2` preserves zero mean and second raw moment while not increasing
  CDF path length.
* `cdfPathLength_ge_width`, `tendsto_uniform_cdfPathLength_atTop`,
  `not_integrableOn_Ioi_sqrt_one_add_sq`: linear lower bound `b - a ≤ L[f]`, divergence as
  `b → ∞`, and non-integrability of `√(1 + f(x)²)` on `(0, ∞)`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v2`):
  - Section 3 (`SPDLaTeX.tex:127-172`; Eq. (1) `eqn:C` at `SPDLaTeX.tex:143-146`; Eq. (2)
    `eqn:Lag` at `SPDLaTeX.tex:150-153`; Eq. (3) `eqn:f` at `SPDLaTeX.tex:158-161`):
    Euler–Lagrange derivatives, density inversion, strict convexity, global optimality,
    uniqueness, and non-vacuity witness (`spdDensity_isDensityOn_const_witness`).
  - Section 5.2 (Eq. (8) `eqn:diffratio`, `SPDLaTeX.tex:232-235`; `fig:Fig2`,
    `SPDLaTeX.tex:249-256`): `differenceRatio_ge_one`, `differenceRatio_gt_one`,
    `cdfPathLength_ge_width`, `tendsto_uniform_cdfPathLength_atTop`,
    `not_integrableOn_Ioi_sqrt_one_add_sq`.
  - Section 5.3 (`fig:Fig5`, `SPDLaTeX.tex:258-286`): `even_symmetrization_cdfPathLength_le`.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_1508_01146

/-! ### Section 3: Euler–Lagrange derivatives and algebraic inversion -/

private lemma hasDerivAt_sqrt_one_add_sq (u : ℝ) :
    HasDerivAt (fun t => Real.sqrt (1 + t ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
  have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  convert h1.sqrt hpos using 1
  field_simp [hs_pos.ne']

/-- First `u`-derivative of the isoperimetric Lagrangian
`ϕ[x; u, λ] = √(1 + u²) + ∑_{i=0}^m λ_i x^i u`. -/
theorem hasDerivAt_isoperimetricLagrangian {m : ℕ} (x u : ℝ) (lam : Fin (m + 1) → ℝ) :
    HasDerivAt (fun u => isoperimetricLagrangian x u lam)
      (u / Real.sqrt (1 + u ^ 2) + ∑ i : Fin (m + 1), lam i * x ^ i.val) u := by
  have hfun : (fun t => isoperimetricLagrangian x t lam) =
      fun t => Real.sqrt (1 + t ^ 2) + (∑ i : Fin (m + 1), lam i * x ^ i.val) * t := by
    ext t
    rw [isoperimetricLagrangian_def, Finset.sum_mul]
  rw [hfun]
  have hlin : HasDerivAt (fun t => (∑ i : Fin (m + 1), lam i * x ^ i.val) * t)
      (∑ i : Fin (m + 1), lam i * x ^ i.val) u := by
    simpa using (hasDerivAt_id u).const_mul (∑ i : Fin (m + 1), lam i * x ^ i.val)
  exact (hasDerivAt_sqrt_one_add_sq u).add hlin

/-- Second `u`-derivative `(1 + u²)^(-3/2) = 1 / ((1 + u²) √(1 + u²))` of the isoperimetric
Lagrangian. -/
theorem hasDerivAt_deriv_isoperimetricLagrangian {m : ℕ} (x u : ℝ) (lam : Fin (m + 1) → ℝ) :
    HasDerivAt (fun u => u / Real.sqrt (1 + u ^ 2) + ∑ i : Fin (m + 1), lam i * x ^ i.val)
      (1 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2))) u := by
  have hs_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
  have hdiv := hid.div (hasDerivAt_sqrt_one_add_sq u) hs_pos.ne'
  convert hdiv.add_const (∑ i : Fin (m + 1), lam i * x ^ i.val) using 1
  have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hs_pos.ne']
  nlinarith [hsq]

/-- Strict positivity of the second `u`-derivative of the isoperimetric Lagrangian. -/
theorem second_deriv_isoperimetricLagrangian_pos (u : ℝ) :
    0 < 1 / ((1 + u ^ 2) * Real.sqrt (1 + u ^ 2)) := by
  positivity

/-- Algebraic equivalence solving the Euler–Lagrange equation `u / √(1 + u²) - p = 0` for `u`
when `|p| < 1`. -/
theorem eulerLagrange_spd_iff {p : ℝ} (hp : |p| < 1) (u : ℝ) :
    u / Real.sqrt (1 + u ^ 2) - p = 0 ↔ u = p / Real.sqrt (1 - p ^ 2) := by
  have hp_bounds : -1 < p ∧ p < 1 := abs_lt.mp hp
  have hp2 : p ^ 2 < 1 := by nlinarith
  have h1p2_pos : 0 < 1 - p ^ 2 := sub_pos.mpr hp2
  have hs2_pos : 0 < Real.sqrt (1 - p ^ 2) := Real.sqrt_pos.mpr h1p2_pos
  have hs1_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro h
    have hu_eq : u = p * Real.sqrt (1 + u ^ 2) :=
      (div_eq_iff hs1_pos.ne').mp (sub_eq_zero.mp h)
    have hsq1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hu2 : u ^ 2 = p ^ 2 / (1 - p ^ 2) := by
      have h2 : u ^ 2 = p ^ 2 * (1 + u ^ 2) := by
        calc
          u ^ 2 = (p * Real.sqrt (1 + u ^ 2)) ^ 2 := by rw [← hu_eq]
          _ = p ^ 2 * Real.sqrt (1 + u ^ 2) ^ 2 := by ring
          _ = p ^ 2 * (1 + u ^ 2) := by rw [hsq1]
      exact (eq_div_iff h1p2_pos.ne').mpr (by linarith)
    have h1u2 : 1 + u ^ 2 = 1 / (1 - p ^ 2) := by
      rw [hu2]
      field_simp [h1p2_pos.ne']
      ring
    have hs1_eq : Real.sqrt (1 + u ^ 2) = 1 / Real.sqrt (1 - p ^ 2) := by
      rw [h1u2, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hu_eq, hs1_eq, mul_one_div]
  · intro hu
    have hsq2 : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt h1p2_pos.le
    have h1u2 : 1 + u ^ 2 = 1 / (1 - p ^ 2) := by
      rw [hu, div_pow, hsq2]
      field_simp [h1p2_pos.ne']
      ring
    have hs1_eq : Real.sqrt (1 + u ^ 2) = 1 / Real.sqrt (1 - p ^ 2) := by
      rw [h1u2, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hs1_eq, hu, div_div_div_cancel_right₀ hs2_pos.ne', div_one, sub_self]

/-- Euler–Lagrange stationarity equivalence for the signed multiplier convention
`u / √(1 + u²) + ∑_{i=0}^m λ_i x^i = 0`, yielding `u = spdDensity (-λ) x`. -/
theorem eulerLagrange_spd_neg_iff {m : ℕ} {x : ℝ} {lam : Fin (m + 1) → ℝ}
    (hbound : |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1) (u : ℝ) :
    u / Real.sqrt (1 + u ^ 2) + ∑ i : Fin (m + 1), lam i * x ^ i.val = 0 ↔
      u = spdDensity (fun i => -lam i) x := by
  have hneg_sum :
      (∑ i : Fin (m + 1), (-lam i) * x ^ i.val) = -(∑ i : Fin (m + 1), lam i * x ^ i.val) := by
    simp [neg_mul, Finset.sum_neg_distrib]
  have hbound' : |∑ i : Fin (m + 1), (-lam i) * x ^ i.val| < 1 := by
    rwa [hneg_sum, abs_neg]
  rw [spdDensity_def, ← eulerLagrange_spd_iff hbound' u, hneg_sum, sub_neg_eq_add]

/-! ### Strict supporting tangent inequality and global SPD optimality -/

private lemma one_add_mul_le_sqrt_mul_sqrt (u v : ℝ) :
    1 + u * v ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by
  have hnonneg : 0 ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by positivity
  have hsq : (1 + u * v) ^ 2 ≤ (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u - v)]
  calc
    1 + u * v ≤ |1 + u * v| := le_abs_self _
    _ = Real.sqrt ((1 + u * v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := Real.sqrt_sq hnonneg

private lemma one_add_mul_eq_sqrt_mul_sqrt_iff (u v : ℝ) :
    1 + u * v = Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) ↔ u = v := by
  constructor
  · intro h
    have hsq : (1 + u * v) ^ 2 = (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) ^ 2 :=
      congrArg (· ^ 2) h
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have huv : (u - v) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp huv)
  · rintro rfl
    rw [← sq]
    exact (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)).symm

/-- Supporting tangent lower bound `(v / √(1 + v²)) (u - v) ≤ √(1 + u²) - √(1 + v²)` for the
strictly convex integrand `u ↦ √(1 + u²)`. -/
theorem sqrt_one_add_sq_sub_ge (u v : ℝ) :
    (v / Real.sqrt (1 + v ^ 2)) * (u - v) ≤ Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2) := by
  have hsv_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hmul : v * (u - v) ≤
      (Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)) * Real.sqrt (1 + v ^ 2) := by
    have h := one_add_mul_le_sqrt_mul_sqrt u v
    nlinarith [hsq]
  rw [div_mul_eq_mul_div, div_le_iff₀ hsv_pos]
  exact hmul

/-- Equality holds in `sqrt_one_add_sq_sub_ge` if and only if `u = v`. -/
theorem sqrt_one_add_sq_sub_eq_iff (u v : ℝ) :
    (v / Real.sqrt (1 + v ^ 2)) * (u - v) = Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2) ↔
      u = v := by
  have hsv_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_mul_eq_mul_div, div_eq_iff hsv_pos.ne']
  constructor
  · intro h
    refine (one_add_mul_eq_sqrt_mul_sqrt_iff u v).mp ?_
    nlinarith [hsq]
  · intro h
    have h' := (one_add_mul_eq_sqrt_mul_sqrt_iff u v).mpr h
    nlinarith [hsq]

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, g i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (g i) volume a b := hg i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, g j x) volume a b :=
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma integral_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (g i) volume a b := hg i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, g j x) volume a b :=
      intervalIntegrable_finset_sum s fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

private lemma continuousOn_spdDensity {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1) :
    ContinuousOn (spdDensity lam) (Icc a b) := by
  have heq : spdDensity lam = fun x =>
      (∑ i : Fin (m + 1), lam i * x ^ i.val) /
        Real.sqrt (1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2) :=
    funext (spdDensity_def lam)
  rw [heq]
  have hpoly : Continuous fun x : ℝ => ∑ i : Fin (m + 1), lam i * x ^ i.val := by
    classical
    induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (continuous_const.mul (continuous_pow i.val)).add ih
  refine hpoly.continuousOn.div ?_ fun x hx => ?_
  · exact (Real.continuous_sqrt.comp (continuous_const.sub (hpoly.pow 2))).continuousOn
  · have hbx := abs_lt.mp (hbound x hx)
    have hpos : 0 < 1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2 := by nlinarith
    exact (Real.sqrt_pos.mpr hpos).ne'

private lemma intervalIntegrable_spdDensity {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a ≤ b)
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1) :
    IntervalIntegrable (spdDensity lam) volume a b :=
  (continuousOn_spdDensity hbound).intervalIntegrable_of_Icc hab

/-- When `0 ≤ ∑_{i=0}^m λ_i x^i < 1` on `[a, b]` (`a < b`) and the zeroth moment equals `1`,
`spdDensity lam` is a valid probability density on `[a, b]`. -/
theorem spdDensity_isDensityOn {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1) :
    IsDensityOn a b (spdDensity lam) := by
  have habs : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1 := by
    intro x hx
    rcases hbound x hx with ⟨h0, h1⟩
    exact abs_lt.mpr ⟨by linarith, h1⟩
  refine ⟨hab, fun x hx => ?_, intervalIntegrable_spdDensity hab.le habs, ?_⟩
  · rw [spdDensity_def]
    exact div_nonneg (hbound x hx).1 (Real.sqrt_nonneg _)
  · simpa [rawMoment_def] using hmass

/-- Unconditional non-vacuity witness for `spdDensity_isDensityOn`: on `[0, 2]` with `m = 0` and
`λ₀ = 1 / √5`, `spdDensity lam` equals `1 / 2` everywhere and defines a valid density. -/
theorem spdDensity_isDensityOn_const_witness :
    let lam : Fin 1 → ℝ := fun _ => 1 / Real.sqrt 5
    (∀ x ∈ Icc (0 : ℝ) 2,
      0 ≤ ∑ i : Fin 1, lam i * x ^ i.val ∧ ∑ i : Fin 1, lam i * x ^ i.val < 1) ∧
      rawMoment 0 2 (spdDensity lam) 0 = 1 ∧
      IsDensityOn 0 2 (spdDensity lam) := by
  intro lam
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlam_nonneg : 0 ≤ 1 / Real.sqrt 5 := by positivity
  have hlam_lt : 1 / Real.sqrt 5 < 1 := by
    rw [div_lt_one h5]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsum : ∀ x : ℝ, (∑ i : Fin 1, lam i * x ^ i.val) = 1 / Real.sqrt 5 := by
    intro x
    rw [Finset.sum_eq_single 0]
    · simp [lam]
    · intro i _ hi
      exact absurd (Fin.eq_zero i) hi
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hbound : ∀ x ∈ Icc (0 : ℝ) 2,
      0 ≤ ∑ i : Fin 1, lam i * x ^ i.val ∧ ∑ i : Fin 1, lam i * x ^ i.val < 1 := by
    intro x _
    rw [hsum x]
    exact ⟨hlam_nonneg, hlam_lt⟩
  have hval : ∀ x : ℝ, spdDensity lam x = 1 / 2 := by
    intro x
    rw [spdDensity_def, hsum x]
    have hsq : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    have h45 : 1 - (1 : ℝ) / 5 = 4 / 5 := by norm_num
    rw [h45, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    field_simp [h5.ne']
  have hmass : rawMoment 0 2 (spdDensity lam) 0 = 1 := by
    rw [rawMoment_def]
    simp only [pow_zero, one_mul, hval]
    norm_num
  exact ⟨hbound, hmass, spdDensity_isDensityOn (by norm_num) hbound hmass⟩

private noncomputable def excessIntegrand {m : ℕ} (lam : Fin (m + 1) → ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  (Real.sqrt (1 + f x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) -
    (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x)

private lemma excessIntegrand_nonneg_on {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ excessIntegrand lam f x := by
  have hel : spdDensity lam x / Real.sqrt (1 + spdDensity lam x ^ 2) =
      ∑ i : Fin (m + 1), lam i * x ^ i.val :=
    sub_eq_zero.mp ((eulerLagrange_spd_iff (hbound x hx) (spdDensity lam x)).mpr
      (spdDensity_def lam x))
  have htan := sqrt_one_add_sq_sub_ge (f x) (spdDensity lam x)
  rw [hel] at htan
  exact sub_nonneg.mpr htan

private lemma excessIntegrand_eq_zero_iff_on {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    excessIntegrand lam f x = 0 ↔ f x = spdDensity lam x := by
  have hel : spdDensity lam x / Real.sqrt (1 + spdDensity lam x ^ 2) =
      ∑ i : Fin (m + 1), lam i * x ^ i.val :=
    sub_eq_zero.mp ((eulerLagrange_spd_iff (hbound x hx) (spdDensity lam x)).mpr
      (spdDensity_def lam x))
  unfold excessIntegrand
  rw [sub_eq_zero, eq_comm, ← hel]
  exact sqrt_one_add_sq_sub_eq_iff (f x) (spdDensity lam x)

private lemma intervalIntegrable_excessIntegrand {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a ≤ b)
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (excessIntegrand lam f) volume a b := by
  have hv := intervalIntegrable_spdDensity hab hbound
  have hL : IntervalIntegrable
      (fun x => Real.sqrt (1 + f x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) volume a b :=
    (intervalIntegrable_sqrt_one_add_sq hf).sub (intervalIntegrable_sqrt_one_add_sq hv)
  have hlin_eq : (fun x => (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x)) =
      fun x => ∑ i : Fin (m + 1), lam i * (x ^ i.val * (f x - spdDensity lam x)) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlin : IntervalIntegrable
      (fun x => (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x)) volume a b := by
    rw [hlin_eq]
    refine intervalIntegrable_finset_sum Finset.univ fun i _ => ?_
    exact ((hf.sub hv).continuousOn_mul (continuous_pow i.val).continuousOn).const_mul (lam i)
  exact hL.sub hlin

private lemma integral_excessIntegrand_eq {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a ≤ b)
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hmf : ∀ i : Fin (m + 1), rawMoment a b f i.val = rawMoment a b (spdDensity lam) i.val) :
    ∫ x in a..b, excessIntegrand lam f x =
      cdfPathLength a b f - cdfPathLength a b (spdDensity lam) := by
  have hv := intervalIntegrable_spdDensity hab hbound
  have hL : IntervalIntegrable
      (fun x => Real.sqrt (1 + f x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) volume a b :=
    (intervalIntegrable_sqrt_one_add_sq hf).sub (intervalIntegrable_sqrt_one_add_sq hv)
  have hlin_eq : (fun x => (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x)) =
      fun x => ∑ i : Fin (m + 1), lam i * (x ^ i.val * f x - x ^ i.val * spdDensity lam x) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hterm_int : ∀ i : Fin (m + 1),
      IntervalIntegrable (fun x => lam i * (x ^ i.val * f x - x ^ i.val * spdDensity lam x))
        volume a b := by
    intro i
    have hfi := hf.continuousOn_mul (continuous_pow i.val).continuousOn
    have hvi := hv.continuousOn_mul (continuous_pow i.val).continuousOn
    exact (hfi.sub hvi).const_mul (lam i)
  have hlin : IntervalIntegrable
      (fun x => (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x)) volume a b := by
    rw [hlin_eq]
    exact intervalIntegrable_finset_sum Finset.univ fun i _ => hterm_int i
  have hlin_zero :
      (∫ x in a..b, (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x)) = 0 := by
    rw [hlin_eq, integral_finset_sum Finset.univ fun i _ => hterm_int i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hfi := hf.continuousOn_mul (continuous_pow i.val).continuousOn
    have hvi := hv.continuousOn_mul (continuous_pow i.val).continuousOn
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hfi hvi]
    have hmi := hmf i
    rw [rawMoment_def, rawMoment_def] at hmi
    rw [hmi, sub_self, mul_zero]
  change (∫ x in a..b,
      ((Real.sqrt (1 + f x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) -
        (∑ i : Fin (m + 1), lam i * x ^ i.val) * (f x - spdDensity lam x))) = _
  rw [intervalIntegral.integral_sub hL hlin, hlin_zero, sub_zero,
    intervalIntegral.integral_sub (intervalIntegrable_sqrt_one_add_sq hf)
      (intervalIntegrable_sqrt_one_add_sq hv),
    cdfPathLength_def, cdfPathLength_def]

/-- Global optimality of `spdDensity lam`: among all interval-integrable functions `f` on
`[a, b]` sharing the same raw moments of orders `0, …, m`, `spdDensity lam` minimizes the CDF
path length. -/
theorem spdDensity_minimizes_cdfPathLength {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hmf : ∀ i : Fin (m + 1), rawMoment a b f i.val = rawMoment a b (spdDensity lam) i.val) :
    cdfPathLength a b (spdDensity lam) ≤ cdfPathLength a b f := by
  have hint_nonneg : 0 ≤ ∫ x in a..b, excessIntegrand lam f x :=
    intervalIntegral.integral_nonneg hab.le fun x hx => excessIntegrand_nonneg_on hbound f hx
  rw [integral_excessIntegrand_eq hab.le hbound hf hmf] at hint_nonneg
  linarith

/-- Corollary of `spdDensity_minimizes_cdfPathLength` formulated directly in terms of unit mass
and `rawMomentConstraint`. -/
theorem spdDensity_minimizes_cdfPathLength_of_constraint {m : ℕ} {a b : ℝ}
    {lam μ : Fin (m + 1) → ℝ} (hab : a < b)
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (h0f : rawMoment a b f 0 = 1) (h0v : rawMoment a b (spdDensity lam) 0 = 1)
    (hcf : rawMomentConstraint a b f μ = 0)
    (hcv : rawMomentConstraint a b (spdDensity lam) μ = 0) :
    cdfPathLength a b (spdDensity lam) ≤ cdfPathLength a b f := by
  refine spdDensity_minimizes_cdfPathLength hab hbound hf fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0f.trans h0v.symm
  · have hfj : rawMoment a b f (j.val + 1) - μ j.succ = 0 := by
      simpa [rawMomentConstraint_apply] using congrFun hcf j
    have hvj : rawMoment a b (spdDensity lam) (j.val + 1) - μ j.succ = 0 := by
      simpa [rawMomentConstraint_apply] using congrFun hcv j
    rw [Fin.val_succ]
    linarith

/-- Almost-everywhere uniqueness of the shortest-path density: any competing
interval-integrable function `f` with the same raw moments of orders `0, …, m` achieves the
minimum CDF path length if and only if `f = spdDensity lam` almost everywhere on `(a, b]`. -/
theorem spdDensity_unique_minimizer {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hmf : ∀ i : Fin (m + 1), rawMoment a b f i.val = rawMoment a b (spdDensity lam) i.val) :
    cdfPathLength a b (spdDensity lam) = cdfPathLength a b f ↔
      f =ᵐ[volume.restrict (Ioc a b)] spdDensity lam := by
  have hioc_eq : Ioc a b ∪ Ioc b a = Ioc a b := by
    rw [Ioc_eq_empty_of_le hab.le, union_empty]
  have hae_nonneg : 0 ≤ᵐ[volume.restrict (Ioc a b ∪ Ioc b a)] excessIntegrand lam f := by
    rw [hioc_eq]
    change ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ excessIntegrand lam f x
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx =>
      excessIntegrand_nonneg_on hbound f (Ioc_subset_Icc_self hx)
  have hzero_iff :=
    intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hae_nonneg
      (intervalIntegrable_excessIntegrand hab.le hbound hf)
  rw [integral_excessIntegrand_eq hab.le hbound hf hmf, sub_eq_zero, eq_comm, hioc_eq] at hzero_iff
  refine hzero_iff.trans ?_
  simp only [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  exact imp_congr_right fun hx => excessIntegrand_eq_zero_iff_on hbound f (Ioc_subset_Icc_self hx)

/-! ### Section 5: Difference ratio, even symmetrization, and unbounded-support divergence -/

/-- Non-negativity of excess ratio (`1 ≤ differenceRatio a b fME fSP`) whenever `fSP` has
strictly longer path than the straight line and `L[fSP] ≤ L[fME]` (Section 5.2, Eq. (8)). -/
theorem differenceRatio_ge_one {a b : ℝ} {fME fSP : ℝ → ℝ}
    (hSP : Real.sqrt (1 + (b - a) ^ 2) < cdfPathLength a b fSP)
    (hle : cdfPathLength a b fSP ≤ cdfPathLength a b fME) :
    1 ≤ differenceRatio a b fME fSP := by
  rw [differenceRatio_def, one_le_div (sub_pos.mpr hSP)]
  exact sub_le_sub_right hle _

/-- Strict inequality `1 < differenceRatio a b fME fSP` when `fSP` has strictly shorter CDF
path length than `fME` (Section 5.2, Eq. (8)). -/
theorem differenceRatio_gt_one {a b : ℝ} {fME fSP : ℝ → ℝ}
    (hSP : Real.sqrt (1 + (b - a) ^ 2) < cdfPathLength a b fSP)
    (hlt : cdfPathLength a b fSP < cdfPathLength a b fME) :
    1 < differenceRatio a b fME fSP := by
  rw [differenceRatio_def, one_lt_div (sub_pos.mpr hSP)]
  exact sub_lt_sub_right hlt _

private lemma sqrt_one_add_sq_midpoint_le (u v : ℝ) :
    Real.sqrt (1 + ((u + v) / 2) ^ 2) ≤ (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) / 2 := by
  have hrhs_nonneg : 0 ≤ (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) / 2 := by positivity
  have hsq : 1 + ((u + v) / 2) ^ 2 ≤
      ((Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) / 2) ^ 2 := by
    have h1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hcross := one_add_mul_le_sqrt_mul_sqrt u v
    nlinarith [h1, h2]
  calc
    Real.sqrt (1 + ((u + v) / 2) ^ 2) ≤
        Real.sqrt (((Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) / 2) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) / 2 := Real.sqrt_sq hrhs_nonneg

private lemma intervalIntegrable_comp_neg_symm {b : ℝ} {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume (-b) b) :
    IntervalIntegrable (fun x => h (-x)) volume (-b) b := by
  have h1 := ((IntervalIntegrable.iff_comp_neg (f := h) (a := -b) (b := b)).mp hh).symm
  rwa [neg_neg] at h1

private lemma integral_comp_neg_symm {b : ℝ} (h : ℝ → ℝ) :
    (∫ x in (-b)..b, h (-x)) = ∫ x in (-b)..b, h x := by
  rw [intervalIntegral.integral_comp_neg, neg_neg]

/-- Even symmetrization `g(x) = (f(x) + f(-x)) / 2` of a zero-mean density `f` on `[-b, b]`
(`0 < b`) produces a valid density on `[-b, b]` with zero first raw moment, identical second
raw moment, and no greater CDF path length. -/
theorem even_symmetrization_cdfPathLength_le {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : IsDensityOn (-b) b f) (hm1 : rawMoment (-b) b f 1 = 0) :
    let g : ℝ → ℝ := fun x => (f x + f (-x)) / 2
    IsDensityOn (-b) b g ∧
      rawMoment (-b) b g 1 = 0 ∧
      rawMoment (-b) b g 2 = rawMoment (-b) b f 2 ∧
      cdfPathLength (-b) b g ≤ cdfPathLength (-b) b f := by
  intro g
  have hneg_int : IntervalIntegrable (fun x => f (-x)) volume (-b) b :=
    intervalIntegrable_comp_neg_symm hf.intervalIntegrable
  have hg_int : IntervalIntegrable g volume (-b) b :=
    (hf.intervalIntegrable.add hneg_int).div_const 2
  have hg_dens : IsDensityOn (-b) b g := by
    refine ⟨by linarith, fun x hx => ?_, hg_int, ?_⟩
    · have hnegx : -x ∈ Icc (-b) b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact div_nonneg (add_nonneg (hf.nonneg hx) (hf.nonneg hnegx)) zero_le_two
    · change (∫ x in (-b)..b, (f x + f (-x)) / 2) = 1
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_add hf.intervalIntegrable hneg_int,
        integral_comp_neg_symm f, hf.integral_eq_one]
      norm_num
  have hm1_g : rawMoment (-b) b g 1 = 0 := by
    rw [rawMoment_def]
    have hsplit : (fun x => x ^ 1 * g x) = fun x => (x ^ 1 * f x - (-x) ^ 1 * f (-x)) / 2 := by
      ext x
      dsimp only [g]
      ring
    have hi1 : IntervalIntegrable (fun x => x ^ 1 * f x) volume (-b) b :=
      hf.intervalIntegrable.continuousOn_mul (continuous_pow 1).continuousOn
    have hi2 : IntervalIntegrable (fun x => (-x) ^ 1 * f (-x)) volume (-b) b :=
      intervalIntegrable_comp_neg_symm hi1
    rw [hsplit, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
      integral_comp_neg_symm (fun x => x ^ 1 * f x)]
    have hm1' : (∫ x in (-b)..b, x ^ 1 * f x) = 0 := by simpa [rawMoment_def] using hm1
    rw [hm1', sub_self, zero_div]
  have hm2_g : rawMoment (-b) b g 2 = rawMoment (-b) b f 2 := by
    rw [rawMoment_def, rawMoment_def]
    have hsplit : (fun x => x ^ 2 * g x) = fun x => (x ^ 2 * f x + (-x) ^ 2 * f (-x)) / 2 := by
      ext x
      dsimp only [g]
      ring
    have hi1 : IntervalIntegrable (fun x => x ^ 2 * f x) volume (-b) b :=
      hf.intervalIntegrable.continuousOn_mul (continuous_pow 2).continuousOn
    have hi2 : IntervalIntegrable (fun x => (-x) ^ 2 * f (-x)) volume (-b) b :=
      intervalIntegrable_comp_neg_symm hi1
    rw [hsplit, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
      integral_comp_neg_symm (fun x => x ^ 2 * f x)]
    ring
  have hlen_g : cdfPathLength (-b) b g ≤ cdfPathLength (-b) b f := by
    have hL1 : IntervalIntegrable (fun x => Real.sqrt (1 + f x ^ 2)) volume (-b) b :=
      intervalIntegrable_sqrt_one_add_sq hf.intervalIntegrable
    have hL2 : IntervalIntegrable (fun x => Real.sqrt (1 + f (-x) ^ 2)) volume (-b) b :=
      intervalIntegrable_sqrt_one_add_sq hneg_int
    rw [cdfPathLength_def, cdfPathLength_def]
    calc
      (∫ x in (-b)..b, Real.sqrt (1 + g x ^ 2)) ≤
          ∫ x in (-b)..b, (Real.sqrt (1 + f x ^ 2) + Real.sqrt (1 + f (-x) ^ 2)) / 2 := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (intervalIntegrable_sqrt_one_add_sq hg_int) ((hL1.add hL2).div_const 2) fun x _ => ?_
        exact sqrt_one_add_sq_midpoint_le (f x) (f (-x))
      _ = ((∫ x in (-b)..b, Real.sqrt (1 + f x ^ 2)) +
            (∫ x in (-b)..b, Real.sqrt (1 + f (-x) ^ 2))) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add hL1 hL2]
      _ = ∫ x in (-b)..b, Real.sqrt (1 + f x ^ 2) := by
        rw [integral_comp_neg_symm (fun x => Real.sqrt (1 + f x ^ 2))]
        ring
  exact ⟨hg_dens, hm1_g, hm2_g, hlen_g⟩

/-- The CDF path length on `[a, b]` is bounded below by the domain width `b - a`. -/
theorem cdfPathLength_ge_width {a b : ℝ} {f : ℝ → ℝ} (hf : IsDensityOn a b f) :
    b - a ≤ cdfPathLength a b f := by
  rw [cdfPathLength_def]
  calc
    b - a = ∫ _t in a..b, (1 : ℝ) := by simp
    _ ≤ ∫ t in a..b, Real.sqrt (1 + f t ^ 2) := by
      refine intervalIntegral.integral_mono_on hf.lt.le intervalIntegrable_const
        (intervalIntegrable_sqrt_one_add_sq hf.intervalIntegrable) fun t _ => ?_
      exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (f t)])

/-- The uniform CDF path length `√(1 + (b - a)²)` diverges to `+∞` as `b → +∞`. -/
theorem tendsto_uniform_cdfPathLength_atTop (a : ℝ) :
    Filter.Tendsto (fun b => Real.sqrt (1 + (b - a) ^ 2)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  refine Filter.eventually_atTop.mpr ⟨max a (B + a), fun b hb => ?_⟩
  have hba : B ≤ b - a := by linarith [(le_max_right a (B + a)).trans hb]
  have hsq : b - a ≤ Real.sqrt (1 + (b - a) ^ 2) := by
    calc
      b - a ≤ |b - a| := le_abs_self _
      _ = Real.sqrt ((b - a) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 + (b - a) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  exact hba.trans hsq

/-- No function `f : ℝ → ℝ` has finite CDF path length `∫_{0}^{∞} √(1 + f(x)²) dx` on the
unbounded half-line `(0, ∞)`. -/
theorem not_integrableOn_Ioi_sqrt_one_add_sq (f : ℝ → ℝ) :
    ¬ IntegrableOn (fun x => Real.sqrt (1 + f x ^ 2)) (Ioi (0 : ℝ)) volume := by
  intro hint
  obtain ⟨n, hn⟩ := exists_nat_gt (∫ x in Ioi (0 : ℝ), Real.sqrt (1 + f x ^ 2))
  have hint_ioc : IntegrableOn (fun x => Real.sqrt (1 + f x ^ 2)) (Ioc (0 : ℝ) n) volume :=
    hint.mono_set Ioc_subset_Ioi_self
  have h_ii : IntervalIntegrable (fun x => Real.sqrt (1 + f x ^ 2)) volume 0 (n : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mpr hint_ioc
  have h_lower : (n : ℝ) ≤ ∫ x in (0 : ℝ)..(n : ℝ), Real.sqrt (1 + f x ^ 2) := by
    calc
      (n : ℝ) = ∫ _x in (0 : ℝ)..(n : ℝ), (1 : ℝ) := by simp
      _ ≤ ∫ x in (0 : ℝ)..(n : ℝ), Real.sqrt (1 + f x ^ 2) := by
        refine intervalIntegral.integral_mono_on (Nat.cast_nonneg n) intervalIntegrable_const
          h_ii fun x _ => ?_
        exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (f x)])
  have h_upper : (∫ x in (0 : ℝ)..(n : ℝ), Real.sqrt (1 + f x ^ 2)) ≤
      ∫ x in Ioi (0 : ℝ), Real.sqrt (1 + f x ^ 2) := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => Ioc_subset_Ioi_self hx)
  linarith

end Papers.arxiv_1508_01146
