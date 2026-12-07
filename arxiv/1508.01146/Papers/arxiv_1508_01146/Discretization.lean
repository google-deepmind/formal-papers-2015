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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_1508_01146.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Piecewise-Uniform Discretization and Numerical Optimization of SPDs

This module formalizes the uniform-partition discretization of `[a, b]` and the numerical
approximation properties of shortest-path distributions (SPDs) from Section 4 of
`arXiv:1508.01146v2`.

## Main results

* `gridStep_pos`, `gridNode_zero`, `gridNode_last`, `gridNode_strictMono`, `gridNode_le_of_le`,
  `gridNode_mem_Icc`, `gridMidpoint_mem_Ioo`, `Ico_eq_biUnion_gridNode`: geometric properties of
  the uniform `n`-subinterval partition `x_i = a + i * δ_n` and cell midpoints `p_i`.
* `momentWeight_eq_sub_div`, `momentWeight_zero_eq_gridStep`: closed-form evaluation of the
  `k`-th monomial quadrature weight `δ_{n,i}^k = (x_{i+1}^{k+1} - x_i^{k+1}) / (k + 1)`.
* `intervalIntegrable_piecewiseUniform`, `rawMoment_piecewiseUniform_eq_sum`,
  `rawMoment_piecewiseUniform_zero_eq`, `cdfPathLength_piecewiseUniform_eq_sum`,
  `discreteMomentResidual_eq_rawMoment_sub`, `discreteLeastSquaresObj_nonneg`,
  `discreteLeastSquaresObj_eq_zero_iff`, `isDiscreteSPDFullFeasible_iff_rawMoment`,
  `isDiscreteSPDMinimizer_iff_cdfPathLength`: exact raw moments, discrete residuals,
  least-squares objective, and discrete Eq. (7) optimality equivalence.
* `spdFeasiblePolytope_iff`, `convex_spdFeasiblePolytope`: equivalence of the barrier condition
  `0 ≤ ∑_{i=0}^m λ_i p_j^i < 1` with nonnegativity and real denominator of `f(p_j; λ)`, and
  convexity of the resulting feasible polytope.
* `piecewiseUniform_right_eq_zero`, `tendsto_piecewiseUniform_midpoint`,
  `tendsto_piecewiseUniform_midpoint_at_right`: half-open right-endpoint behavior and pointwise
  convergence on `[a, b)` (and of the final cell value at `b`) of midpoint piecewise-uniform
  approximations of any continuous function on `[a, b]`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v2`), Section 4 (`SPDLaTeX.tex:174-218`):
  - Partition geometry (`x_i`, `p_i`, `Δ_i`, `SPDLaTeX.tex:176`): `gridStep_pos` through
    `Ico_eq_biUnion_gridNode`.
  - Monomial quadrature weights (Eq. (4) `eqn:M`, `SPDLaTeX.tex:179-183`):
    `momentWeight_eq_sub_div`, `momentWeight_zero_eq_gridStep`,
    `discreteMomentResidual_eq_rawMoment_sub`.
  - Least-squares objective (Eq. (5) `eqn:obj`, `SPDLaTeX.tex:187-190`):
    `discreteLeastSquaresObj_nonneg`, `discreteLeastSquaresObj_eq_zero_iff`.
  - Linear half-space barrier (Eq. (6) `eqn:barrier`, `SPDLaTeX.tex:201-206`):
    `spdFeasiblePolytope_iff`, `convex_spdFeasiblePolytope`.
  - Piecewise-uniform moments, path length, and discrete optimization model (Eq. (7),
    `SPDLaTeX.tex:212-218`): `intervalIntegrable_piecewiseUniform`,
    `rawMoment_piecewiseUniform_eq_sum`, `rawMoment_piecewiseUniform_zero_eq`,
    `cdfPathLength_piecewiseUniform_eq_sum`, `isDiscreteSPDFullFeasible_iff_rawMoment`,
    `isDiscreteSPDMinimizer_iff_cdfPathLength`.
  - Pointwise convergence of piecewise-constant midpoint approximations (`SPDLaTeX.tex:210`):
    `piecewiseUniform_right_eq_zero`, `tendsto_piecewiseUniform_midpoint`,
    `tendsto_piecewiseUniform_midpoint_at_right`.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_1508_01146

/-! ### Uniform Partition Geometry -/

/-- The uniform subinterval width `δ_n = (b - a) / n` is strictly positive whenever `a < b` and
`0 < n`. -/
theorem gridStep_pos {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n) :
    0 < gridStep a b n := by
  rw [gridStep_def]
  exact div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)

/-- Nonnegativity of `gridStep a b n` whenever `a ≤ b`. -/
private lemma gridStep_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    0 ≤ gridStep a b n := by
  rw [gridStep_def]
  exact div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)

/-- The initial partition node `x_0` equals the left endpoint `a`. -/
theorem gridNode_zero (a b : ℝ) (n : ℕ) : gridNode a b n 0 = a := by
  simp [gridNode_apply]

/-- The final partition node `x_n` equals the right endpoint `b` whenever `n ≠ 0`. -/
theorem gridNode_last {a b : ℝ} {n : ℕ} (hn : n ≠ 0) : gridNode a b n n = b := by
  rw [gridNode_apply, gridStep_def]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_cancel₀ _ hn', add_sub_cancel]

/-- Consecutive partition nodes differ by `gridStep a b n`. -/
private lemma gridNode_succ_sub (a b : ℝ) (n i : ℕ) :
    gridNode a b n (i + 1) - gridNode a b n i = gridStep a b n := by
  simp only [gridNode_apply]
  push_cast
  ring

/-- The partition node sequence `i ↦ x_i` is strictly increasing whenever `a < b` and `0 < n`. -/
theorem gridNode_strictMono {a b : ℝ} {n : ℕ} (hab : a < b) (hn : 0 < n) :
    StrictMono (gridNode a b n) := by
  intro i j hij
  rw [gridNode_apply, gridNode_apply]
  have hδ : 0 < gridStep a b n := gridStep_pos hab hn
  have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
  nlinarith

/-- Partition nodes are monotone in the index `i` whenever `a ≤ b`. -/
theorem gridNode_le_of_le {a b : ℝ} {n i j : ℕ} (hab : a ≤ b) (hij : i ≤ j) :
    gridNode a b n i ≤ gridNode a b n j := by
  rw [gridNode_apply, gridNode_apply]
  have hδ : 0 ≤ gridStep a b n := gridStep_nonneg hab n
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  nlinarith

/-- Every partition node `x_i` with `i ≤ n` lies in `[a, b]` whenever `a ≤ b`. -/
theorem gridNode_mem_Icc {a b : ℝ} {n i : ℕ} (hab : a ≤ b) (hi : i ≤ n) :
    gridNode a b n i ∈ Icc a b := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp [hab]
  · refine ⟨?_, ?_⟩
    · calc
        a = gridNode a b n 0 := (gridNode_zero a b n).symm
        _ ≤ gridNode a b n i := gridNode_le_of_le hab (Nat.zero_le i)
    · calc
        gridNode a b n i ≤ gridNode a b n n := gridNode_le_of_le hab hi
        _ = b := gridNode_last hn

/-- Every cell midpoint `p_i` equals the arithmetic mean `(x_i + x_{i+1}) / 2`. -/
private lemma gridMidpoint_eq_avg (a b : ℝ) (n : ℕ) (i : Fin n) :
    gridMidpoint a b n i = (gridNode a b n i.val + gridNode a b n (i.val + 1)) / 2 := by
  simp only [gridMidpoint_apply, gridNode_apply]
  push_cast
  ring

/-- Every cell midpoint `p_i` (`i : Fin n`) lies in the open interval `(a, b)` when `a < b`. -/
theorem gridMidpoint_mem_Ioo {a b : ℝ} {n : ℕ} (hab : a < b) (i : Fin n) :
    gridMidpoint a b n i ∈ Ioo a b := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hmono : StrictMono (gridNode a b n) := gridNode_strictMono hab hn
  have h0 : a ≤ gridNode a b n i.val := by
    calc
      a = gridNode a b n 0 := (gridNode_zero a b n).symm
      _ ≤ gridNode a b n i.val := hmono.monotone (Nat.zero_le i.val)
  have hlt : gridNode a b n i.val < gridNode a b n (i.val + 1) :=
    hmono (Nat.lt_succ_self _)
  have h1 : gridNode a b n (i.val + 1) ≤ b := by
    calc
      gridNode a b n (i.val + 1) ≤ gridNode a b n n := hmono.monotone (Nat.succ_le_of_lt i.isLt)
      _ = b := gridNode_last hn.ne'
  rw [gridMidpoint_eq_avg]
  exact ⟨by linarith, by linarith⟩

/-- The half-open interval `[a, b)` decomposes as the union of the `n` subintervals
`[x_i, x_{i+1})` whenever `a ≤ b` and `0 < n`. -/
theorem Ico_eq_biUnion_gridNode {a b : ℝ} {n : ℕ} (hab : a ≤ b) (hn : 0 < n) :
    Ico a b = ⋃ i : Fin n, Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1)) := by
  ext x
  simp only [mem_Ico, mem_iUnion]
  constructor
  · rintro ⟨hax, hxb⟩
    have hab' : a < b := lt_of_le_of_lt hax hxb
    have hδ : 0 < gridStep a b n := gridStep_pos hab' hn
    set k : ℕ := ⌊(x - a) / gridStep a b n⌋₊
    have hq_nonneg : 0 ≤ (x - a) / gridStep a b n :=
      div_nonneg (sub_nonneg.mpr hax) hδ.le
    have hk_le : gridNode a b n k ≤ x := by
      rw [gridNode_apply]
      have h1 : (k : ℝ) ≤ (x - a) / gridStep a b n := Nat.floor_le hq_nonneg
      have h2 : (k : ℝ) * gridStep a b n ≤ x - a := (le_div_iff₀ hδ).mp h1
      linarith
    have hk_lt : x < gridNode a b n (k + 1) := by
      rw [gridNode_apply]
      have h1 : (x - a) / gridStep a b n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : x - a < ((k : ℝ) + 1) * gridStep a b n := (div_lt_iff₀ hδ).mp h1
      push_cast
      linarith
    have hkn : k < n := by
      by_contra hnk
      have hbn : b ≤ gridNode a b n k := by
        calc
          b = gridNode a b n n := (gridNode_last hn.ne').symm
          _ ≤ gridNode a b n k := gridNode_le_of_le hab (Nat.not_lt.mp hnk)
      linarith
    exact ⟨⟨k, hkn⟩, hk_le, hk_lt⟩
  · rintro ⟨i, hxi, hxi1⟩
    refine ⟨?_, ?_⟩
    · have h0 : a ≤ gridNode a b n i.val := by
        calc
          a = gridNode a b n 0 := (gridNode_zero a b n).symm
          _ ≤ gridNode a b n i.val := gridNode_le_of_le hab (Nat.zero_le i.val)
      linarith
    · have h1 : gridNode a b n (i.val + 1) ≤ b := by
        calc
          gridNode a b n (i.val + 1) ≤ gridNode a b n n :=
            gridNode_le_of_le hab (Nat.succ_le_of_lt i.isLt)
          _ = b := gridNode_last hn.ne'
      linarith

/-- Distinct partition cells `[x_i, x_{i+1})` are disjoint whenever `a ≤ b`. -/
private lemma disjoint_Ico_gridNode {a b : ℝ} (hab : a ≤ b) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1)))
      (Ico (gridNode a b n j.val) (gridNode a b n (j.val + 1))) := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hle : gridNode a b n (i.val + 1) ≤ gridNode a b n j.val :=
      gridNode_le_of_le hab (Nat.succ_le_of_lt hlt)
    exact Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.2, hx2.1]
  · exact absurd (Fin.ext heq) hij
  · have hle : gridNode a b n (j.val + 1) ≤ gridNode a b n i.val :=
      gridNode_le_of_le hab (Nat.succ_le_of_lt hgt)
    exact Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hx1.1, hx2.2]

/-- On the `i`-th cell `[x_i, x_{i+1})`, `piecewiseUniform a b vals` evaluates to `vals i`. -/
private lemma piecewiseUniform_eq_of_mem_Ico {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (vals : Fin n → ℝ) {i : Fin n} {x : ℝ}
    (hx : x ∈ Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1))) :
    piecewiseUniform a b vals x = vals i := by
  rw [piecewiseUniform_apply, Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hji
    have hnot : x ∉ Ico (gridNode a b n j.val) (gridNode a b n (j.val + 1)) :=
      Set.disjoint_left.mp (disjoint_Ico_gridNode hab hji.symm) hx
    exact indicator_of_notMem hnot _
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Monomial Quadrature Weights (Eq. (4)) -/

/-- Closed-form evaluation of the `k`-th monomial quadrature weight
`δ_{n,i}^k = (x_{i+1}^{k+1} - x_i^{k+1}) / (k + 1)`. -/
theorem momentWeight_eq_sub_div (a b : ℝ) (n k : ℕ) (i : Fin n) :
    momentWeight a b n k i =
      ((gridNode a b n (i.val + 1)) ^ (k + 1) - (gridNode a b n i.val) ^ (k + 1)) / (k + 1) := by
  rw [momentWeight_def, integral_pow]

/-- The zeroth monomial quadrature weight `δ_{n,i}^0` equals the uniform cell width `δ_n`. -/
theorem momentWeight_zero_eq_gridStep (a b : ℝ) (n : ℕ) (i : Fin n) :
    momentWeight a b n 0 i = gridStep a b n := by
  rw [momentWeight_eq_sub_div]
  simp only [zero_add, pow_one, Nat.cast_zero, div_one]
  exact gridNode_succ_sub a b n i.val

/-! ### Piecewise-Uniform Moments and CDF Path Length -/

/-- Every piecewise-constant function on the uniform `n`-subinterval partition of `[a, b]` is
interval-integrable on `[a, b]`. -/
theorem intervalIntegrable_piecewiseUniform (a b : ℝ) {n : ℕ} (vals : Fin n → ℝ) :
    IntervalIntegrable (piecewiseUniform a b vals) volume a b := by
  have heq : piecewiseUniform a b vals = fun x =>
      ∑ i : Fin n, indicator (Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1)))
        (fun _ => vals i) x := by
    ext x
    exact piecewiseUniform_apply a b vals x
  rw [heq]
  suffices ∀ s : Finset (Fin n),
      IntervalIntegrable (fun x => ∑ i ∈ s,
        indicator (Ico (gridNode a b n i.val) (gridNode a b n (i.val + 1)))
          (fun _ => vals i) x) volume a b from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine IntervalIntegrable.add ?_ ih
    exact ⟨(integrableOn_const (C := vals i) (hs := measure_Ioc_lt_top.ne)).indicator
      measurableSet_Ico,
      (integrableOn_const (C := vals i) (hs := measure_Ioc_lt_top.ne)).indicator
        measurableSet_Ico⟩

/-- Two functions agreeing on `[u, v)` (`u ≤ v`) have equal interval integrals over `u..v`. -/
private lemma intervalIntegral_congr_Ico {u v : ℝ} (huv : u ≤ v) {g₁ g₂ : ℝ → ℝ}
    (hg : ∀ x ∈ Ico u v, g₁ x = g₂ x) :
    ∫ x in u..v, g₁ x = ∫ x in u..v, g₂ x := by
  rw [intervalIntegral.integral_of_le huv, ← setIntegral_congr_set Ico_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ico hg, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le huv]

/-- Splitting an interval integral over `a..b` (`a ≤ b`, `0 < n`) into the sum of integrals over
the `n` uniform subintervals `x_i..x_{i+1}`. -/
private lemma intervalIntegral_eq_sum_gridNode {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, g x =
      ∑ i : Fin n, ∫ x in gridNode a b n i.val..gridNode a b n (i.val + 1), g x := by
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
    (a := gridNode a b n) (n := n) fun k hk => by
      refine hg.mono_set ?_
      rw [uIcc_of_le (gridNode_le_of_le hab (Nat.le_succ k)), uIcc_of_le hab]
      exact Icc_subset_Icc (gridNode_mem_Icc hab (Nat.le_of_lt hk)).1
        (gridNode_mem_Icc hab (Nat.succ_le_of_lt hk)).2
  rw [gridNode_zero, gridNode_last hn.ne', ← Fin.sum_univ_eq_sum_range] at hadj
  exact hadj.symm

/-- The `k`-th raw moment of `piecewiseUniform a b vals` equals the quadrature inner product
`∑_{i=0}^{n-1} vals(i) * δ_{n,i}^k` (Section 4, Eq. (4)). -/
theorem rawMoment_piecewiseUniform_eq_sum {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (vals : Fin n → ℝ) (k : ℕ) :
    rawMoment a b (piecewiseUniform a b vals) k =
      ∑ i : Fin n, vals i * momentWeight a b n k i := by
  rw [rawMoment_def]
  have hint : IntervalIntegrable (fun x => x ^ k * piecewiseUniform a b vals x) volume a b :=
    IntervalIntegrable.continuousOn_mul (intervalIntegrable_piecewiseUniform a b vals)
      (continuous_pow k).continuousOn
  rw [intervalIntegral_eq_sum_gridNode hab hn hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  have huv : gridNode a b n i.val ≤ gridNode a b n (i.val + 1) :=
    gridNode_le_of_le hab (Nat.le_succ i.val)
  rw [intervalIntegral_congr_Ico huv fun x hx => ?_, intervalIntegral.integral_const_mul,
    ← momentWeight_def]
  rw [piecewiseUniform_eq_of_mem_Ico hab vals hx, mul_comm]

/-- The zeroth raw moment (total integral) of `piecewiseUniform a b vals` equals the Riemann sum
`δ_n * ∑_{i=0}^{n-1} vals(i)`. -/
theorem rawMoment_piecewiseUniform_zero_eq {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (vals : Fin n → ℝ) :
    rawMoment a b (piecewiseUniform a b vals) 0 = gridStep a b n * ∑ i : Fin n, vals i := by
  rw [rawMoment_piecewiseUniform_eq_sum hab hn vals 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentWeight_zero_eq_gridStep, mul_comm]

/-- The CDF path length of `piecewiseUniform a b vals` on `[a, b]` equals
`δ_n * ∑_{i=0}^{n-1} √(1 + vals(i)^2)` (Section 4, Eq. (7)). -/
theorem cdfPathLength_piecewiseUniform_eq_sum {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (vals : Fin n → ℝ) :
    cdfPathLength a b (piecewiseUniform a b vals) =
      gridStep a b n * ∑ i : Fin n, Real.sqrt (1 + vals i ^ 2) := by
  rw [cdfPathLength_def,
    intervalIntegral_eq_sum_gridNode hab hn
      (intervalIntegrable_sqrt_one_add_sq (intervalIntegrable_piecewiseUniform a b vals)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have huv : gridNode a b n i.val ≤ gridNode a b n (i.val + 1) :=
    gridNode_le_of_le hab (Nat.le_succ i.val)
  rw [intervalIntegral_congr_Ico huv (g₂ := fun _ => Real.sqrt (1 + vals i ^ 2)) fun x hx => ?_,
    intervalIntegral.integral_const, smul_eq_mul, gridNode_succ_sub]
  rw [piecewiseUniform_eq_of_mem_Ico hab vals hx]

/-! ### Linear Half-Space Barrier and Feasible Polytope (Eq. (6)) -/

/-- The linear barrier `0 ≤ ∑_{i=0}^m λ_i p_j^i < 1` at every grid midpoint `p_j` holds if and
only if `f(p_j; λ) ≥ 0` and `1 - (∑_{i=0}^m λ_i p_j^i)^2 > 0`. -/
theorem spdFeasiblePolytope_iff (a b : ℝ) {m n : ℕ} (lam : Fin (m + 1) → ℝ) :
    (∀ j : Fin n,
      0 ≤ ∑ i : Fin (m + 1), lam i * (gridMidpoint a b n j) ^ i.val ∧
        ∑ i : Fin (m + 1), lam i * (gridMidpoint a b n j) ^ i.val < 1) ↔
      (∀ j : Fin n,
        0 ≤ spdDensity lam (gridMidpoint a b n j) ∧
          1 - (∑ i : Fin (m + 1), lam i * (gridMidpoint a b n j) ^ i.val) ^ 2 > 0) := by
  refine forall_congr' fun j => ?_
  set s : ℝ := ∑ i : Fin (m + 1), lam i * (gridMidpoint a b n j) ^ i.val
  rw [spdDensity_def]
  constructor
  · rintro ⟨hs0, hs1⟩
    have hden : 0 < 1 - s ^ 2 := by nlinarith
    exact ⟨div_nonneg hs0 (Real.sqrt_nonneg _), hden⟩
  · rintro ⟨hdiv, hden⟩
    have hs1 : s < 1 := by
      by_contra hge
      have hge' : 1 ≤ s := not_lt.mp hge
      nlinarith
    have hsqrt : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr hden
    have hs0 : 0 ≤ s := by
      by_contra hlt
      have hneg : s / Real.sqrt (1 - s ^ 2) < 0 :=
        div_neg_of_neg_of_pos (not_le.mp hlt) hsqrt
      linarith
    exact ⟨hs0, hs1⟩

/-- The feasible set of Lagrange multipliers `{λ ∈ ℝ^{m+1} : ∀ j, 0 ≤ ∑_i λ_i p_j^i < 1}` defined
by the linear half-space barrier (Section 4, Eq. (6)) is convex. -/
theorem convex_spdFeasiblePolytope (a b : ℝ) (m n : ℕ) :
    Convex ℝ {lam : Fin (m + 1) → ℝ |
      ∀ j : Fin n,
        0 ≤ ∑ i : Fin (m + 1), lam i * (gridMidpoint a b n j) ^ i.val ∧
          ∑ i : Fin (m + 1), lam i * (gridMidpoint a b n j) ^ i.val < 1} := by
  intro lam₁ hlam₁ lam₂ hlam₂ u v hu hv huv j
  have hlin :
      (∑ i : Fin (m + 1), (u • lam₁ + v • lam₂) i * (gridMidpoint a b n j) ^ i.val) =
        u * (∑ i : Fin (m + 1), lam₁ i * (gridMidpoint a b n j) ^ i.val) +
          v * (∑ i : Fin (m + 1), lam₂ i * (gridMidpoint a b n j) ^ i.val) := by
    calc
      ∑ i : Fin (m + 1), (u • lam₁ + v • lam₂) i * (gridMidpoint a b n j) ^ i.val =
          ∑ i : Fin (m + 1),
            (u * (lam₁ i * (gridMidpoint a b n j) ^ i.val) +
              v * (lam₂ i * (gridMidpoint a b n j) ^ i.val)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = (∑ i : Fin (m + 1), u * (lam₁ i * (gridMidpoint a b n j) ^ i.val)) +
            (∑ i : Fin (m + 1), v * (lam₂ i * (gridMidpoint a b n j) ^ i.val)) :=
        Finset.sum_add_distrib
      _ = u * (∑ i : Fin (m + 1), lam₁ i * (gridMidpoint a b n j) ^ i.val) +
            v * (∑ i : Fin (m + 1), lam₂ i * (gridMidpoint a b n j) ^ i.val) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hlin]
  obtain ⟨h1_0, h1_1⟩ := hlam₁ j
  obtain ⟨h2_0, h2_1⟩ := hlam₂ j
  refine ⟨by positivity, ?_⟩
  rcases eq_or_lt_of_le hu with rfl | hu'
  · simp only [zero_mul, zero_add] at huv ⊢
    subst huv
    simpa using h2_1
  · have hlt1 : u * (∑ i : Fin (m + 1), lam₁ i * (gridMidpoint a b n j) ^ i.val) < u * 1 :=
      mul_lt_mul_of_pos_left h1_1 hu'
    have hle2 : v * (∑ i : Fin (m + 1), lam₂ i * (gridMidpoint a b n j) ^ i.val) ≤ v * 1 :=
      mul_le_mul_of_nonneg_left h2_1.le hv
    linarith

/-! ### Pointwise Convergence of Midpoint Piecewise-Uniform Approximations -/

/-- For any continuous function `f` on `[a, b]` (`a < b`), the midpoint piecewise-uniform
approximations `f^*_n(x) = ∑_{i=0}^{n-1} f(p_i) · 1_{[x_i, x_{i+1})}(x)` converge pointwise to
`f(x)` for every `x ∈ [a, b)`. -/
theorem tendsto_piecewiseUniform_midpoint {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ico a b) :
    Tendsto
      (fun n : ℕ => piecewiseUniform a b (fun i : Fin (n + 1) => f (gridMidpoint a b (n + 1) i)) x)
      atTop (nhds (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf x (Ico_subset_Icc_self hx) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hmem_union :
      x ∈ ⋃ i : Fin (n + 1),
        Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) := by
    rw [← Ico_eq_biUnion_gridNode hab.le (Nat.succ_pos n)]
    exact hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hmem_union
  rw [piecewiseUniform_eq_of_mem_Ico hab.le _ hxi]
  refine hδ (gridMidpoint a b (n + 1) i) (Ioo_subset_Icc_self (gridMidpoint_mem_Ioo hab i)) ?_
  rw [Real.dist_eq, abs_lt]
  have hmid :
      gridMidpoint a b (n + 1) i =
        (gridNode a b (n + 1) i.val + gridNode a b (n + 1) (i.val + 1)) / 2 :=
    gridMidpoint_eq_avg a b (n + 1) i
  have hstep :
      gridNode a b (n + 1) (i.val + 1) - gridNode a b (n + 1) i.val = gridStep a b (n + 1) :=
    gridNode_succ_sub a b (n + 1) i.val
  have hstep_lt : gridStep a b (n + 1) < δ := by
    rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    have hN' : (b - a) / δ < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast
      linarith
    linarith [(div_lt_iff₀ hδ_pos).mp hN']
  refine ⟨by linarith [hxi.1, hxi.2], by linarith [hxi.1, hxi.2]⟩

/-- Because each half-open cell `[x_i, x_{i+1})` omits `b` when `a ≤ b`, `piecewiseUniform`
vanishes at the right endpoint `b` (`SPDLaTeX.tex:176, 210`). -/
theorem piecewiseUniform_right_eq_zero {a b : ℝ} (hab : a ≤ b) {n : ℕ} (vals : Fin n → ℝ) :
    piecewiseUniform a b vals b = 0 := by
  rw [piecewiseUniform_apply]
  refine Finset.sum_eq_zero fun i _ => indicator_of_notMem ?_ _
  intro hmem
  have hle : gridNode a b n (i.val + 1) ≤ b := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact absurd i.isLt (Nat.not_lt_zero _)
    · calc
        gridNode a b n (i.val + 1) ≤ gridNode a b n n :=
          gridNode_le_of_le hab (Nat.succ_le_of_lt i.isLt)
        _ = b := gridNode_last hn
  linarith [hmem.2]

/-- At the right endpoint `b`, the final-cell midpoint sample `f(p_{n-1})` converges to `f(b)` as
`n → ∞` for any function `f` continuous on `[a, b]` (`SPDLaTeX.tex:210`). -/
theorem tendsto_piecewiseUniform_midpoint_at_right {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => f (gridMidpoint a b (n + 1) ⟨n, Nat.lt_succ_self n⟩))
      atTop (nhds (f b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf b (right_mem_Icc.mpr hab.le) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  set i : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  refine hδ (gridMidpoint a b (n + 1) i) (Ioo_subset_Icc_self (gridMidpoint_mem_Ioo hab i)) ?_
  have hmid : gridMidpoint a b (n + 1) i = b - gridStep a b (n + 1) / 2 := by
    simp only [gridMidpoint_apply, gridStep_def, i]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn1]
    push_cast
    ring
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  have hstep_lt : gridStep a b (n + 1) < δ := by
    rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    have hN' : (b - a) / δ < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast
      linarith
    linarith [(div_lt_iff₀ hδ_pos).mp hN']
  rw [Real.dist_eq, hmid]
  have hdiff : b - gridStep a b (n + 1) / 2 - b = -(gridStep a b (n + 1) / 2) := by ring
  rw [hdiff, abs_neg, abs_of_pos (by linarith)]
  linarith

/-- Equivalence between `discreteMomentResidual` and `rawMoment` of `piecewiseUniform`
(Section 4, Eq. (4) `eqn:M`, `SPDLaTeX.tex:179-183`). -/
theorem discreteMomentResidual_eq_rawMoment_sub {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n)
    (vals : Fin n → ℝ) (target : ℝ) (k : ℕ) :
    discreteMomentResidual a b vals target k =
      rawMoment a b (piecewiseUniform a b vals) k - target := by
  rw [discreteMomentResidual_def, rawMoment_piecewiseUniform_eq_sum hab hn]

/-- The discrete least-squares objective (Section 4, Eq. (5) `eqn:obj`, `SPDLaTeX.tex:187-190`)
is always nonnegative. -/
theorem discreteLeastSquaresObj_nonneg (a b : ℝ) {m : ℕ} (n : ℕ) (lam : Fin (m + 1) → ℝ)
    (μ : Fin (m + 1) → ℝ) :
    0 ≤ discreteLeastSquaresObj a b n lam μ := by
  rw [discreteLeastSquaresObj_def]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The discrete least-squares objective vanishes if and only if every discrete moment residual
`M_n^j(λ)` (`1 ≤ j ≤ m`) vanishes (Section 4, Eq. (5) `eqn:obj`, `SPDLaTeX.tex:187-190`). -/
theorem discreteLeastSquaresObj_eq_zero_iff (a b : ℝ) {m : ℕ} (n : ℕ)
    (lam : Fin (m + 1) → ℝ) (μ : Fin (m + 1) → ℝ) :
    discreteLeastSquaresObj a b n lam μ = 0 ↔
      ∀ j : Fin m,
        discreteMomentResidual a b (fun i => spdDensity lam (gridMidpoint a b n i))
          (μ j.succ) (j.val + 1) = 0 := by
  rw [discreteLeastSquaresObj_def,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _]
  refine forall_congr' fun j => ?_
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

/-- Equivalence between discrete Eq. (7) feasibility and moment matching of `piecewiseUniform`
(`SPDLaTeX.tex:212-216`). -/
theorem isDiscreteSPDFullFeasible_iff_rawMoment {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (hn : 0 < n)
    (μ : Fin (m + 1) → ℝ) (vals : Fin n → ℝ) :
    IsDiscreteSPDFullFeasible a b μ vals ↔
      (∀ i : Fin n, 0 ≤ vals i) ∧
        (∀ k : Fin (m + 1), rawMoment a b (piecewiseUniform a b vals) k.val = μ k) := by
  rw [isDiscreteSPDFullFeasible_def]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  rw [discreteMomentResidual_eq_rawMoment_sub hab hn, sub_eq_zero]

/-- Equivalence between discrete Eq. (7) optimality and minimizing `cdfPathLength` over
discrete-feasible `piecewiseUniform` approximations (`SPDLaTeX.tex:212-216`). -/
theorem isDiscreteSPDMinimizer_iff_cdfPathLength {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (hn : 0 < n)
    (μ : Fin (m + 1) → ℝ) (vals : Fin n → ℝ) :
    IsDiscreteSPDMinimizer a b μ vals ↔
      IsDiscreteSPDFullFeasible a b μ vals ∧
        ∀ w : Fin n → ℝ, IsDiscreteSPDFullFeasible a b μ w →
          cdfPathLength a b (piecewiseUniform a b vals) ≤
            cdfPathLength a b (piecewiseUniform a b w) := by
  rw [isDiscreteSPDMinimizer_def]
  refine and_congr_right fun _ => forall₂_congr fun w _ => ?_
  rw [cdfPathLength_piecewiseUniform_eq_sum hab hn, cdfPathLength_piecewiseUniform_eq_sum hab hn]

end Papers.arxiv_1508_01146
