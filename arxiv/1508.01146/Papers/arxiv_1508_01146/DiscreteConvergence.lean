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
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact
import Papers.arxiv_1508_01146.Discretization
import Papers.arxiv_1508_01146.MomentVariational

/-!
# Convergence of Discrete Eq. (7) Optimal Solutions to the Continuous SPD

This module formalizes the Section 4 convergence claim (`SPDLaTeX.tex:210-218`) for the
`n`-variable discrete optimization program Eq. (7) (`SPDLaTeX.tex:212-216`):

* `eventually_exists_isDiscreteSPDMinimizer`: for any admissible continuous shortest-path density
  `spdDensity lam` on `[a, b]`, the discrete Eq. (7) feasible set is nonempty and admits a global
  minimizer for all sufficiently large `n`.
* `tendsto_cdfPathLength_discreteSPDMinimizer`: any sequence of discrete Eq. (7) minimizers
  satisfies `L[f^*_n] → L[spdDensity lam]`.
* `tendsto_l1_discreteSPDMinimizer`: any sequence of discrete Eq. (7) minimizers converges in
  `L¹([a, b])` to `spdDensity lam`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v2`), Section 4 (`SPDLaTeX.tex:210-218`, Eq. (7)):
  existence and convergence of discrete Eq. (7) optimal solutions to `spdDensity lam`.
-/

public section

open MeasureTheory Set Filter Matrix
open scoped BigOperators Topology

namespace Papers.arxiv_1508_01146

/-! ### Part 1: Algebraic excess bound and L¹ stability -/

private lemma excess_pointwise_lower_bound {M : ℝ} (hM : 0 ≤ M) {u v δ : ℝ}
    (hv : |v| ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (1 / (2 * (1 + M ^ 2) * (M + 2))) * δ * |u - v| ≤
      (Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2) -
        (v / Real.sqrt (1 + v ^ 2)) * (u - v)) +
        (1 / (2 * (1 + M ^ 2) * (M + 2))) * δ ^ 2 := by
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hden_pos : 0 < 2 * (1 + M ^ 2) * (M + 2) := by positivity
  set c : ℝ := 1 / (2 * (1 + M ^ 2) * (M + 2))
  have hc_pos : 0 < c := div_pos zero_lt_one hden_pos
  have hcδ2_nonneg : 0 ≤ c * δ ^ 2 := mul_nonneg hc_pos.le (sq_nonneg δ)
  set E : ℝ :=
    Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2) - (v / Real.sqrt (1 + v ^ 2)) * (u - v)
  have hE_nonneg : 0 ≤ E := sub_nonneg.mpr (sqrt_one_add_sq_sub_ge u v)
  have hsv_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsu_sq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsv_sq : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hid :
      E * (Real.sqrt (1 + v ^ 2) *
        (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v))) = (u - v) ^ 2 := by
    have h1 : E * Real.sqrt (1 + v ^ 2) =
        Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) - (1 + u * v) := by
      dsimp only [E]
      field_simp [hsv_pos.ne']
      nlinarith [hsv_sq]
    calc
      E * (Real.sqrt (1 + v ^ 2) *
          (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v)))
          = (E * Real.sqrt (1 + v ^ 2)) *
              (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v)) := by ring
      _ = (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) - (1 + u * v)) *
            (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v)) := by rw [h1]
      _ = (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) ^ 2 - (1 + u * v) ^ 2 := by ring
      _ = (1 + u ^ 2) * (1 + v ^ 2) - (1 + u * v) ^ 2 := by rw [mul_pow, hsu_sq, hsv_sq]
      _ = (u - v) ^ 2 := by ring
  have hcs_le : |1 + u * v| ≤ Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by
    have hsq : (1 + u * v) ^ 2 ≤ (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) ^ 2 := by
      rw [mul_pow, hsu_sq, hsv_sq]
      nlinarith [sq_nonneg (u - v)]
    calc
      |1 + u * v| = Real.sqrt ((1 + u * v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := Real.sqrt_sq (by positivity)
  have h1v : 1 + v ^ 2 ≤ 1 + M ^ 2 := by
    have : v ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg v) hv 2
    linarith
  have hsum_le :
      Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v) ≤
        2 * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) := by
    linarith [le_abs_self (1 + u * v)]
  have hprod_eq :
      Real.sqrt (1 + v ^ 2) * (2 * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2))) =
        2 * (1 + v ^ 2) * Real.sqrt (1 + u ^ 2) := by
    nlinarith [hsv_sq]
  rcases le_or_gt |u - v| δ with hleδ | hgtδ
  · have : c * δ * |u - v| ≤ c * δ ^ 2 := by
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleδ hδ0.le) hc_pos.le
    linarith
  · rcases le_or_gt |u - v| 1 with hle1 | hgt1
    · have hu_abs : |u| ≤ M + 1 := by
        calc
          |u| = |(u - v) + v| := by ring_nf
          _ ≤ |u - v| + |v| := abs_add_le _ _
          _ ≤ 1 + M := add_le_add hle1 hv
          _ = M + 1 := add_comm _ _
      have hsu_le : Real.sqrt (1 + u ^ 2) ≤ M + 2 := by
        have hu2 : u ^ 2 ≤ (M + 1) ^ 2 := by
          rw [← sq_abs u]
          exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
        have h1u : 1 + u ^ 2 ≤ (M + 2) ^ 2 := by nlinarith
        calc
          Real.sqrt (1 + u ^ 2) ≤ Real.sqrt ((M + 2) ^ 2) := Real.sqrt_le_sqrt h1u
          _ = M + 2 := Real.sqrt_sq (by linarith)
      have hden_le : Real.sqrt (1 + v ^ 2) *
          (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v)) ≤
          2 * (1 + M ^ 2) * (M + 2) := by
        calc
          Real.sqrt (1 + v ^ 2) *
              (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v))
              ≤ Real.sqrt (1 + v ^ 2) * (2 * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_le hsv_pos.le
          _ = 2 * (1 + v ^ 2) * Real.sqrt (1 + u ^ 2) := hprod_eq
          _ ≤ 2 * (1 + M ^ 2) * (M + 2) :=
            mul_le_mul (by linarith) hsu_le (Real.sqrt_nonneg _) (by positivity)
      have hsq_le : c * (u - v) ^ 2 ≤ E := by
        dsimp only [c]
        rw [one_div, inv_mul_le_iff₀ hden_pos]
        calc
          (u - v) ^ 2 = E * (Real.sqrt (1 + v ^ 2) *
              (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v))) := hid.symm
          _ ≤ E * (2 * (1 + M ^ 2) * (M + 2)) := mul_le_mul_of_nonneg_left hden_le hE_nonneg
          _ = 2 * (1 + M ^ 2) * (M + 2) * E := by ring
      have hlin_le : δ * |u - v| ≤ (u - v) ^ 2 := by
        rw [← sq_abs (u - v), sq]
        exact mul_le_mul_of_nonneg_right hgtδ.le (abs_nonneg _)
      have hc_le : c * δ * |u - v| ≤ c * (u - v) ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlin_le hc_pos.le
      linarith
    · have hu_abs : |u| ≤ (M + 1) * |u - v| := by
        have h1 : |u| ≤ |u - v| + |v| := by
          calc
            |u| = |(u - v) + v| := by ring_nf
            _ ≤ |u - v| + |v| := abs_add_le _ _
        have hMv : |v| ≤ M * |u - v| := by
          calc
            |v| ≤ M := hv
            _ = M * 1 := (mul_one M).symm
            _ ≤ M * |u - v| := mul_le_mul_of_nonneg_left hgt1.le hM
        linarith
      have hsu_le : Real.sqrt (1 + u ^ 2) ≤ (M + 2) * |u - v| := by
        have hu2 : u ^ 2 ≤ ((M + 1) * |u - v|) ^ 2 := by
          rw [← sq_abs u]
          exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
        have h1_le : 1 ≤ |u - v| ^ 2 := by
          rw [sq]
          nlinarith [hgt1]
        have h1u : 1 + u ^ 2 ≤ ((M + 2) * |u - v|) ^ 2 := by
          rw [mul_pow] at hu2 ⊢
          nlinarith [sq_nonneg |u - v|]
        calc
          Real.sqrt (1 + u ^ 2) ≤ Real.sqrt (((M + 2) * |u - v|) ^ 2) := Real.sqrt_le_sqrt h1u
          _ = (M + 2) * |u - v| := Real.sqrt_sq (mul_nonneg (by linarith) (abs_nonneg _))
      have hden_le : Real.sqrt (1 + v ^ 2) *
          (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v)) ≤
          2 * (1 + M ^ 2) * (M + 2) * |u - v| := by
        calc
          Real.sqrt (1 + v ^ 2) *
              (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v))
              ≤ Real.sqrt (1 + v ^ 2) * (2 * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_le hsv_pos.le
          _ = 2 * (1 + v ^ 2) * Real.sqrt (1 + u ^ 2) := hprod_eq
          _ ≤ 2 * (1 + M ^ 2) * ((M + 2) * |u - v|) :=
            mul_le_mul (by linarith) hsu_le (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * (1 + M ^ 2) * (M + 2) * |u - v| := by ring
      have hlin_le : c * |u - v| ≤ E := by
        dsimp only [c]
        rw [one_div, inv_mul_le_iff₀ hden_pos]
        have hpos_uv : 0 < |u - v| := by linarith
        have hmul_le : (u - v) ^ 2 ≤ (2 * (1 + M ^ 2) * (M + 2) * E) * |u - v| := by
          calc
            (u - v) ^ 2 = E * (Real.sqrt (1 + v ^ 2) *
                (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) + (1 + u * v))) := hid.symm
            _ ≤ E * (2 * (1 + M ^ 2) * (M + 2) * |u - v|) :=
              mul_le_mul_of_nonneg_left hden_le hE_nonneg
            _ = (2 * (1 + M ^ 2) * (M + 2) * E) * |u - v| := by ring
        rw [← sq_abs (u - v), sq] at hmul_le
        exact (mul_le_mul_iff_left₀ hpos_uv).mp hmul_le
      have hc_le : c * δ * |u - v| ≤ c * |u - v| := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
        calc
          δ * |u - v| ≤ 1 * |u - v| := mul_le_mul_of_nonneg_right hδ1 (abs_nonneg _)
          _ = |u - v| := one_mul _
      linarith

private lemma sqrt_one_add_sq_lipschitz (u v : ℝ) :
    |Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)| ≤ |u - v| := by
  have hsu : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsv : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2) := by positivity
  have hid : (Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)) *
      (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) = (u - v) * (u + v) := by
    have h1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have habs_uv : |u + v| ≤ Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2) := by
    have hu_le : |u| ≤ Real.sqrt (1 + u ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs u]
      exact Real.sqrt_le_sqrt (by linarith)
    have hv_le : |v| ≤ Real.sqrt (1 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs v]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (abs_add_le u v).trans (add_le_add hu_le hv_le)
  have hmul : |Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)| *
      (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) ≤
      |u - v| * (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) := by
    calc
      |Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)| *
          (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2))
          = |(Real.sqrt (1 + u ^ 2) - Real.sqrt (1 + v ^ 2)) *
              (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2))| := by
            rw [abs_mul, abs_of_pos hden]
      _ = |(u - v) * (u + v)| := by rw [hid]
      _ = |u - v| * |u + v| := abs_mul _ _
      _ ≤ |u - v| * (Real.sqrt (1 + u ^ 2) + Real.sqrt (1 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left habs_uv (abs_nonneg _)
  exact (mul_le_mul_iff_left₀ hden).mp hmul

/-! ### Part 2: Invertibility of disjoint-interval moment and Vandermonde matrices -/

private lemma polynomial_fin_sum_eq_zero_of_roots {m : ℕ} (c z : Fin (m + 1) → ℝ)
    (hz : StrictMono z) (hroot : ∀ j : Fin (m + 1), ∑ k : Fin (m + 1), c k * z j ^ k.val = 0) :
    c = 0 := by
  classical
  let P : Polynomial ℝ := ∑ k : Fin (m + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  have hP_eval : ∀ x : ℝ, P.eval x = ∑ k : Fin (m + 1), c k * x ^ k.val := by
    intro x
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have hP_zero : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ m := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun k _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le (c k) k.val).trans (Nat.lt_succ_iff.mp k.isLt)
    have hcard : (Finset.univ.image z).card = m + 1 := by
      rw [Finset.card_image_of_injective _ hz.injective, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image z ⊆ P.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hP_eval]
      exact hroot j
    have hle : m + 1 ≤ P.roots.card := by
      calc
        m + 1 = (Finset.univ.image z).card := hcard.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hroots := Polynomial.card_roots' P
    omega
  ext k
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Polynomial.lcoeff ℝ k.val Q) hP_zero
  simp only [P, map_sum, map_zero] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simpa [Polynomial.lcoeff_apply] using hcoeff
  · intro j _ hjk
    have hne : k.val ≠ j.val := (Fin.val_inj.ne.mpr hjk).symm
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma strict_sign_on_Ioo_of_no_root {α β : ℝ} (hαβ : α < β) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc α β)) (hno : ¬ ∃ z ∈ Ioo α β, g z = 0) :
    (∀ x ∈ Ioo α β, 0 < g x) ∨ (∀ x ∈ Ioo α β, g x < 0) := by
  have hne : ∀ x ∈ Ioo α β, g x ≠ 0 := fun x hx hgx => hno ⟨x, hx, hgx⟩
  have hmid_mem : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hmid_mem) with hneg | hpos
  · right
    intro x hx
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact hne x hx heq.symm
    · have hsub : Set.uIcc ((α + β) / 2) x ⊆ Icc α β :=
        Set.uIcc_subset_Icc (Ioo_subset_Icc_self hmid_mem) (Ioo_subset_Icc_self hx)
      have hiv : g x ∈ Set.uIcc (g ((α + β) / 2)) (g x) := Set.right_mem_uIcc
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g ((α + β) / 2)) (g x) := ⟨hneg.le, hgt.le⟩
      have h0_uicc : (0 : ℝ) ∈ Set.uIcc (g ((α + β) / 2)) (g x) :=
        Set.Icc_subset_uIcc h0_mem
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc (hg.mono hsub) h0_uicc
      have hz_ioo : z ∈ Ioo α β := by
        rcases le_total ((α + β) / 2) x with hle | hle
        · rw [Set.uIcc_of_le hle] at hz_mem
          exact ⟨lt_of_lt_of_le hmid_mem.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hx.2⟩
        · rw [Set.uIcc_of_ge hle] at hz_mem
          exact ⟨lt_of_lt_of_le hx.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hmid_mem.2⟩
      exact hne z hz_ioo hz_eq
  · left
    intro x hx
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hne x hx heq
    · have hsub : Set.uIcc x ((α + β) / 2) ⊆ Icc α β :=
        Set.uIcc_subset_Icc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hmid_mem)
      have h0_uicc : (0 : ℝ) ∈ Set.uIcc (g x) (g ((α + β) / 2)) :=
        Set.Icc_subset_uIcc ⟨hlt.le, hpos.le⟩
      obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc (hg.mono hsub) h0_uicc
      have hz_ioo : z ∈ Ioo α β := by
        rcases le_total x ((α + β) / 2) with hle' | hle'
        · rw [Set.uIcc_of_le hle'] at hz_mem
          exact ⟨lt_of_lt_of_le hx.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hmid_mem.2⟩
        · rw [Set.uIcc_of_ge hle'] at hz_mem
          exact ⟨lt_of_lt_of_le hmid_mem.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hx.2⟩
      exact hne z hz_ioo hz_eq

private lemma intervalIntegral_pos_of_pos_on_Ioo {α β : ℝ} (hαβ : α < β) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc α β)) (hpos : ∀ x ∈ Ioo α β, 0 < g x) :
    0 < ∫ x in α..β, g x := by
  rw [intervalIntegral.integral_of_le hαβ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (hpos x hx).le)
    ((hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self)).mpr ?_
  have hsupp : Function.support g ∩ Ioo α β = Ioo α β := by
    ext x
    exact ⟨fun h => h.2, fun hx => ⟨(hpos x hx).ne', hx⟩⟩
  rw [hsupp, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)

private lemma exists_root_of_intervalIntegral_eq_zero {α β : ℝ} (hαβ : α < β) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc α β)) (hint : ∫ x in α..β, g x = 0) :
    ∃ z ∈ Ioo α β, g z = 0 := by
  by_contra hno
  rcases strict_sign_on_Ioo_of_no_root hαβ hg hno with hpos | hneg
  · linarith [intervalIntegral_pos_of_pos_on_Ioo hαβ hg hpos]
  · have hlt0 := intervalIntegral_pos_of_pos_on_Ioo hαβ hg.neg fun x hx => neg_pos.mpr (hneg x hx)
    change 0 < ∫ x in α..β, -g x at hlt0
    rw [intervalIntegral.integral_neg, hint, neg_zero] at hlt0
    exact lt_irrefl _ hlt0

private lemma continuous_finset_sum_fun {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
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

private lemma continuous_fin_poly {m : ℕ} (c : Fin (m + 1) → ℝ) :
    Continuous (fun x : ℝ => ∑ k : Fin (m + 1), c k * x ^ k.val) :=
  continuous_finset_sum_fun Finset.univ fun k _ => continuous_const.mul (continuous_pow k.val)

private lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, g i x) = ∑ i ∈ s, ∫ x in a..b, g i x := by
  classical
  have hsum_int : ∀ (t : Finset ι), (∀ j ∈ t, IntervalIntegrable (g j) volume a b) →
      IntervalIntegrable (fun x => ∑ j ∈ t, g j x) volume a b := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp [intervalIntegrable_const]
    | insert j t' hj' ih' =>
      simp only [Finset.sum_insert hj']
      exact (ht j (Finset.mem_insert_self j t')).add
        (ih' fun l hl => ht l (Finset.mem_insert_of_mem hl))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : IntervalIntegrable (g i) volume a b := hg i (Finset.mem_insert_self i s)
    have h2_int : IntervalIntegrable (fun x => ∑ j ∈ s, g j x) volume a b :=
      hsum_int s fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add h1 h2_int, ih fun j hj => hg j (Finset.mem_insert_of_mem hj)]

private lemma momentMatrix_det_ne_zero {m : ℕ} (α β : Fin (m + 1) → ℝ)
    (hαβ : ∀ j, α j < β j) (hdisj : ∀ j k : Fin (m + 1), j < k → β j ≤ α k) :
    (Matrix.of fun j k : Fin (m + 1) => ∫ x in α j..β j, x ^ k.val).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : ∀ j : Fin (m + 1),
      ∫ x in α j..β j, (∑ k : Fin (m + 1), c k * x ^ k.val) = 0 := by
    intro j
    have hmul := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hmul
    have hsum : (∫ x in α j..β j, ∑ k : Fin (m + 1), c k * x ^ k.val) =
        ∑ k : Fin (m + 1), ∫ x in α j..β j, c k * x ^ k.val :=
      intervalIntegral_finset_sum_fun Finset.univ fun k _ =>
        ((continuous_pow k.val).const_mul (c k)).intervalIntegrable _ _
    rw [hsum]
    simpa [intervalIntegral.integral_const_mul, mul_comm] using hmul
  have hroot_ex : ∀ j : Fin (m + 1), ∃ z ∈ Ioo (α j) (β j),
      ∑ k : Fin (m + 1), c k * z ^ k.val = 0 := fun j =>
    exists_root_of_intervalIntegral_eq_zero (hαβ j) (continuous_fin_poly c).continuousOn (hzero j)
  choose z hz_mem hz_eq using hroot_ex
  have hz_mono : StrictMono z := fun j k hjk =>
    lt_of_lt_of_le (hz_mem j).2 (le_trans (hdisj j k hjk) (hz_mem k).1.le)
  exact hc_ne (polynomial_fin_sum_eq_zero_of_roots c z hz_mono hz_eq)

private lemma abs_prod_sub_prod_le_dc {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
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

private lemma abs_det_le_dc {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (hM : ∀ i j : Fin m, |M i j| ≤ B) :
    |M.det| ≤ (Nat.factorial m : ℝ) * B ^ m := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M (σ i) i|
        ≤ ∑ _σ : Equiv.Perm (Fin m), B ^ m := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul, Finset.abs_prod]
      calc
        ∏ i : Fin m, |M (σ i) i| ≤ ∏ _i : Fin m, B :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)
        _ = B ^ m := by simp
    _ = (Nat.factorial m : ℝ) * B ^ m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma abs_det_sub_det_le_dc {m : ℕ} (M₁ M₂ : Matrix (Fin m) (Fin m) ℝ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (h1 : ∀ i j : Fin m, |M₁ i j| ≤ B) (h2 : ∀ i j : Fin m, |M₂ i j| ≤ B)
    (hd : ∀ i j : Fin m, |M₁ i j - M₂ i j| ≤ δ) :
    |M₁.det - M₂.det| ≤ ((Nat.factorial m : ℝ) * (m : ℝ) * B ^ m) * δ := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin m),
        |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M₁ (σ i) i -
          (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, M₂ (σ i) i|
        ≤ ∑ _σ : Equiv.Perm (Fin m), (m : ℝ) * B ^ m * δ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← mul_sub, abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      have hprod := abs_prod_sub_prod_le_dc (Finset.univ : Finset (Fin m))
        (fun i => M₁ (σ i) i) (fun i => M₂ (σ i) i) hB hδ
        (fun i _ => h1 (σ i) i) (fun i _ => h2 (σ i) i) (fun i _ => hd (σ i) i)
      simpa [Finset.card_univ, Fintype.card_fin] using hprod
    _ = ((Nat.factorial m : ℝ) * (m : ℝ) * B ^ m) * δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring

private lemma matrix_inv_bound_near {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.det ≠ 0) :
    ∃ B_inv δM : ℝ, 0 < B_inv ∧ 0 < δM ∧ ∀ M : Matrix (Fin m) (Fin m) ℝ,
      (∀ k j : Fin m, |M k j - A k j| < δM) →
      ∀ k j : Fin m, |M⁻¹ k j| ≤ B_inv := by
  let B_A : ℝ := 1 + ∑ k : Fin m, ∑ j : Fin m, |A k j|
  have hBA1 : 1 ≤ B_A := by
    have hsum : 0 ≤ ∑ k : Fin m, ∑ j : Fin m, |A k j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hA_entry : ∀ i j : Fin m, |A i j| ≤ B_A := fun i j => by
    have h1 : |A i j| ≤ ∑ j' : Fin m, |A i j'| :=
      Finset.single_le_sum (fun j' _ => abs_nonneg (A i j')) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin m, |A i j'|) ≤ ∑ k' : Fin m, ∑ j' : Fin m, |A k' j'| :=
      Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (A k' j'))
        (Finset.mem_univ i)
    linarith
  let K_det : ℝ := (Nat.factorial m : ℝ) * (m : ℝ) * B_A ^ m + 1
  have hKdet_pos : 0 < K_det := by positivity
  let δM : ℝ := min 1 (|A.det| / (2 * K_det))
  have hAdet_pos : 0 < |A.det| := abs_pos.mpr hA
  have hδM_pos : 0 < δM := lt_min zero_lt_one (by positivity)
  let B_inv : ℝ := (2 / |A.det|) * ((Nat.factorial m : ℝ) * B_A ^ m) + 1
  refine ⟨B_inv, δM, by positivity, hδM_pos, fun M hM k j => ?_⟩
  have hM_entry : ∀ r c : Fin m, |M r c| ≤ B_A := fun r c => by
    have hr : |M r c - A r c| < 1 := (hM r c).trans_le (min_le_left _ _)
    have h1 : |A r c| ≤ ∑ j' : Fin m, |A r j'| :=
      Finset.single_le_sum (fun j' _ => abs_nonneg (A r j')) (Finset.mem_univ c)
    have h2 : (∑ j' : Fin m, |A r j'|) ≤ ∑ k' : Fin m, ∑ j' : Fin m, |A k' j'| :=
      Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun j' _ => abs_nonneg (A k' j'))
        (Finset.mem_univ r)
    have := abs_sub_abs_le_abs_sub (M r c) (A r c)
    linarith
  have hdet_diff : |M.det - A.det| ≤ |A.det| / 2 := by
    have hdd := abs_det_sub_det_le_dc M A hBA1 hδM_pos.le hM_entry hA_entry
      fun r c => (hM r c).le
    have hK_le : ((Nat.factorial m : ℝ) * (m : ℝ) * B_A ^ m) * δM ≤
        K_det * (|A.det| / (2 * K_det)) :=
      mul_le_mul (by linarith) (min_le_right _ _) hδM_pos.le hKdet_pos.le
    have hK_eq : K_det * (|A.det| / (2 * K_det)) = |A.det| / 2 := by
      field_simp [hKdet_pos.ne']
    exact hdd.trans (hK_le.trans_eq hK_eq)
  have hMdet_ge : |A.det| / 2 ≤ |M.det| := by
    have := abs_sub_abs_le_abs_sub (A.det) (M.det)
    rw [abs_sub_comm] at this
    linarith
  have hadj_le : |M.adjugate k j| ≤ (Nat.factorial m : ℝ) * B_A ^ m := by
    rw [Matrix.adjugate_apply]
    refine abs_det_le_dc _ (by linarith) fun r c => ?_
    by_cases hr : r = j
    · subst hr
      rw [Matrix.updateRow_self]
      by_cases hc : c = k
      · subst hc; simp [hBA1]
      · simp [Pi.single_eq_of_ne hc, show (0 : ℝ) ≤ B_A by linarith]
    · rw [Matrix.updateRow_ne hr]
      exact hM_entry r c
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, abs_mul, abs_inv]
  have hinv_le' : |M.det|⁻¹ ≤ 2 / |A.det| :=
    (inv_anti₀ (by linarith) hMdet_ge).trans_eq (by rw [inv_div])
  have hmul := mul_le_mul hinv_le' hadj_le (abs_nonneg _) (by positivity)
  exact hmul.trans (by dsimp only [B_inv]; linarith)

/-! ### Part 3: Existence of discrete feasible approximations and Eq. (7) minimizers -/

private lemma exists_pos_subinterval_spdDensity {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1) :
    ∃ u v c₀ : ℝ, a < u ∧ u < v ∧ v < b ∧ 0 < c₀ ∧
      ∀ x ∈ Icc u v, c₀ ≤ spdDensity lam x := by
  have hpoly : Continuous fun x : ℝ => ∑ i : Fin (m + 1), lam i * x ^ i.val :=
    continuous_fin_poly lam
  have hcont : ContinuousOn (spdDensity lam) (Icc a b) := by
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
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont x₀ (Ioo_subset_Icc_self hx₀)
    (spdDensity lam x₀ / 2) (by linarith)
  set r : ℝ := min (δ / 2) (min ((x₀ - a) / 2) ((b - x₀) / 2))
  have hr_pos : 0 < r := lt_min (by linarith) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  refine ⟨x₀ - r, x₀ + r, spdDensity lam x₀ / 2, ?_, ?_, ?_, by linarith, ?_⟩
  · have : r ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hx₀.1]
  · linarith
  · have : r ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hx₀.2]
  · intro x hx
    have hx_ab : x ∈ Icc a b := by
      have hr1 : r ≤ (x₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ (b - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have hr0 : r ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd := hδ x hx_ab hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith

private lemma cellAvg_sub_le_of_osc {a b η δ : ℝ} (hab : a < b) (_hδ : 0 < δ)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hosc : ∀ y ∈ Icc a b, ∀ x ∈ Icc a b, dist y x < δ → |f y - f x| < η)
    (n : ℕ) (hstep_lt : gridStep a b (n + 1) < δ)
    {x : ℝ} (hx : x ∈ Ico a b) :
    let fbar : Fin (n + 1) → ℝ := fun i =>
      (gridStep a b (n + 1))⁻¹ *
        ∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), f y
    |piecewiseUniform a b fbar x - f x| ≤ η := by
  intro fbar
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab.le
  have hmem : x ∈ ⋃ i : Fin (n + 1),
      Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) := by
    rw [← Ico_eq_biUnion_gridNode hab.le (Nat.succ_pos n)]
    exact hx
  rcases mem_iUnion.mp hmem with ⟨i, hxi⟩
  have heq_cell : piecewiseUniform a b fbar x = fbar i := by
    rw [piecewiseUniform_apply, Finset.sum_eq_single i]
    · exact indicator_of_mem hxi _
    · intro j _ hji
      have hdisj : Disjoint
          (Ico (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)))
          (Ico (gridNode a b (n + 1) j.val) (gridNode a b (n + 1) (j.val + 1))) := by
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · have hle := gridNode_le_of_le (n := n + 1) hab.le (Nat.succ_le_of_lt hlt)
          exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.2, hz2.1]
        · exact absurd (Fin.ext heq) hji.symm
        · have hle := gridNode_le_of_le (n := n + 1) hab.le (Nat.succ_le_of_lt hgt)
          exact Set.disjoint_left.mpr fun z hz1 hz2 => by linarith [hz1.1, hz2.2]
      exact indicator_of_notMem (Set.disjoint_left.mp hdisj hxi) _
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [heq_cell]
  have hlen : gridNode a b (n + 1) (i.val + 1) - gridNode a b (n + 1) i.val =
      gridStep a b (n + 1) := by
    simp [gridNode_apply]; ring
  have hle_node := gridNode_le_of_le (n := n + 1) hab.le (Nat.le_succ i.val)
  have hsub_cell : Icc (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) ⊆
      Icc a b :=
    Icc_subset_Icc (gridNode_mem_Icc hab.le (Nat.le_of_lt i.isLt)).1
      (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt i.isLt)).2
  have hbound_int :
      |∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), (f y - f x)| ≤
        η * gridStep a b (n + 1) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hle_node).trans ?_
    calc
      ∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), |f y - f x|
          ≤ ∫ _y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), η := by
        refine intervalIntegral.integral_mono_on hle_node
          (((hf_cont.mono hsub_cell).sub continuousOn_const).abs.intervalIntegrable_of_Icc
            hle_node)
          intervalIntegrable_const fun y hy => ?_
        have hdist : dist y x < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hy.1, hx.2, hxi.1, hxi.2, hlen, hstep_lt],
            by linarith [hy.2, hx.1, hxi.1, hxi.2, hlen, hstep_lt]⟩
        exact (hosc y (hsub_cell hy) x (Ico_subset_Icc_self hx) hdist).le
      _ = η * gridStep a b (n + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
  have hdiff_eq : fbar i - f x =
      (gridStep a b (n + 1))⁻¹ *
        ∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), (f y - f x) := by
    dsimp only [fbar]
    rw [intervalIntegral.integral_sub
      (hf_int.mono_set (by rw [uIcc_of_le hle_node, uIcc_of_le hab.le]; exact hsub_cell))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, hlen,
      mul_sub, inv_mul_cancel_left₀ hstep_pos.ne']
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hstep_pos)]
  calc
    (gridStep a b (n + 1))⁻¹ *
        |∫ y in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), (f y - f x)|
        ≤ (gridStep a b (n + 1))⁻¹ * (η * gridStep a b (n + 1)) :=
      mul_le_mul_of_nonneg_left hbound_int (inv_nonneg.mpr hstep_pos.le)
    _ = η := by field_simp [hstep_pos.ne']

private lemma exists_approx_discrete_feasible {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∃ vals : Fin (n + 1) → ℝ,
      IsDiscreteSPDFullFeasible a b (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val)
        vals ∧
        cdfPathLength a b (piecewiseUniform a b vals) ≤
          cdfPathLength a b (spdDensity lam) + ε := by
  have hpoly : Continuous fun x : ℝ => ∑ i : Fin (m + 1), lam i * x ^ i.val :=
    continuous_fin_poly lam
  have hf_cont : ContinuousOn (spdDensity lam) (Icc a b) := by
    refine hpoly.continuousOn.div ?_ fun x hx => ?_
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (hpoly.pow 2))).continuousOn
    · have h0 := (hbound x hx).1
      have h1 := (hbound x hx).2
      have hpos : 0 < 1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr hpos).ne'
  have hf_unif : UniformContinuousOn (spdDensity lam) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  have hf_nonneg : ∀ x ∈ Icc a b, 0 ≤ spdDensity lam x := fun x hx => by
    rw [spdDensity_def]
    exact div_nonneg (hbound x hx).1 (Real.sqrt_nonneg _)
  have hf_int : IntervalIntegrable (spdDensity lam) volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab.le
  obtain ⟨u, v, c₀, hau, huv, hvb, hc₀, hfc₀⟩ :=
    exists_pos_subinterval_spdDensity hab hbound hmass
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
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun k j : Fin (m + 1) => ∫ x in uj j..vj j, x ^ k.val
  have hA_det : A.det ≠ 0 := by
    have hAT : Aᵀ.det ≠ 0 :=
      momentMatrix_det_ne_zero uj vj huj_lt_vj fun j k hjk => (hvj_lt_uj j k hjk).le
    rwa [Matrix.det_transpose] at hAT
  obtain ⟨B_Ainv, δM, hB_Ainv_pos, hδM_pos, hδM⟩ := matrix_inv_bound_near A hA_det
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
  intro ε hε
  set tol_eps : ℝ := min (c₀ / (4 * (m + 1 : ℝ) * (B_Ainv + 1)))
    (ε / (4 * (m + 1 : ℝ) ^ 2 * (B_Ainv + 1) * (b - a)))
  have htol_pos : 0 < tol_eps := by positivity
  set η_eps : ℝ := min (ε / (4 * (b - a))) (tol_eps / ((b - a) * R ^ m + 1))
  have hη_eps_pos : 0 < η_eps := by positivity
  obtain ⟨δ_eps, hδ_eps_pos, hδ_eps⟩ := Metric.uniformContinuousOn_iff.mp hf_unif η_eps hη_eps_pos
  set δ_M_step : ℝ := δM / (4 * R ^ m + 4)
  set δ_min : ℝ := min (d / 4) (min δ_eps δ_M_step)
  have hδ_min_pos : 0 < δ_min := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ_min)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hδ_lt : gridStep a b (n + 1) < δ_min := by
    rw [gridStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
    have hN' : (b - a) / δ_min < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast
      linarith
    linarith [(div_lt_iff₀ hδ_min_pos).mp hN']
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  let fbar : Fin (n + 1) → ℝ := fun i =>
    (gridStep a b (n + 1))⁻¹ *
      ∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), spdDensity lam x
  have hfbar_nonneg : ∀ i : Fin (n + 1), 0 ≤ fbar i := fun i => by
    refine mul_nonneg (inv_nonneg.mpr hstep_pos.le) ?_
    refine intervalIntegral.integral_nonneg
      (gridNode_le_of_le hab.le (Nat.le_succ i.val)) fun x hx => hf_nonneg x ?_
    exact Icc_subset_Icc (gridNode_mem_Icc hab.le (Nat.le_of_lt i.isLt)).1
      (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt i.isLt)).2 hx
  let S : Fin (m + 1) → Finset (Fin (n + 1)) := fun j =>
    Finset.univ.filter fun i =>
      uj j ≤ gridNode a b (n + 1) i.val ∧ gridNode a b (n + 1) (i.val + 1) ≤ vj j
  have hS_disj : ∀ j k : Fin (m + 1), j ≠ k → Disjoint (S j) (S k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro i hij hik
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hij hik
    have hlt := gridNode_strictMono hab (Nat.succ_pos n) (Nat.lt_succ_self i.val)
    rcases lt_or_gt_of_ne hjk with hj_lt | hk_lt
    · linarith [hvj_lt_uj j k hj_lt]
    · linarith [hvj_lt_uj k j hk_lt]
  have hfbar_ge_c0 : ∀ j : Fin (m + 1), ∀ i ∈ S j, c₀ ≤ fbar i := by
    intro j i hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hsub : Icc (gridNode a b (n + 1) i.val) (gridNode a b (n + 1) (i.val + 1)) ⊆ Icc u v :=
      Icc_subset_Icc ((huj_ge_u j).trans hi.1) (hi.2.trans (hvj_le_v j))
    have hlen : gridNode a b (n + 1) (i.val + 1) - gridNode a b (n + 1) i.val =
        gridStep a b (n + 1) := by
      simp [gridNode_apply]; ring
    have hle_int : c₀ * gridStep a b (n + 1) ≤
        ∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
          spdDensity lam x := by
      calc
        c₀ * gridStep a b (n + 1) =
            ∫ _x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1), c₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, mul_comm]
        _ ≤ ∫ x in gridNode a b (n + 1) i.val..gridNode a b (n + 1) (i.val + 1),
            spdDensity lam x := by
          refine intervalIntegral.integral_mono_on
            (gridNode_le_of_le hab.le (Nat.le_succ i.val)) intervalIntegrable_const
            (hf_int.mono_set (by
              rw [uIcc_of_le (gridNode_le_of_le hab.le (Nat.le_succ i.val)), uIcc_of_le hab.le]
              exact Icc_subset_Icc (gridNode_mem_Icc hab.le (Nat.le_of_lt i.isLt)).1
                (gridNode_mem_Icc hab.le (Nat.succ_le_of_lt i.isLt)).2))
            fun x hx => hfc₀ x (hsub hx)
    dsimp only [fbar]
    rw [← div_eq_inv_mul, le_div_iff₀ hstep_pos]
    exact hle_int
  -- Express S j as [p j, q j) and obtain p j < q j
  have hS_bounds : ∀ j : Fin (m + 1), ∃ p q : ℕ, p < q ∧ q ≤ n + 1 ∧
      (∀ i : Fin (n + 1), i ∈ S j ↔ p ≤ i.val ∧ i.val < q) ∧
      uj j ≤ gridNode a b (n + 1) p ∧ gridNode a b (n + 1) p - uj j ≤ gridStep a b (n + 1) ∧
      gridNode a b (n + 1) q ≤ vj j ∧ vj j - gridNode a b (n + 1) q ≤ gridStep a b (n + 1) := by
    intro j
    have hδ_lt_d4 : gridStep a b (n + 1) < d / 4 := hδ_lt.trans_le (min_le_left _ _)
    have huj_mem : uj j ∈ Icc a b :=
      ⟨hau.le.trans (huj_ge_u j), (huj_lt_vj j).le.trans ((hvj_le_v j).trans hvb.le)⟩
    have hvj_mem : vj j ∈ Icc a b :=
      ⟨hau.le.trans ((huj_ge_u j).trans (huj_lt_vj j).le), (hvj_le_v j).trans hvb.le⟩
    let p : ℕ := ⌈(uj j - a) / gridStep a b (n + 1)⌉₊
    let q : ℕ := ⌊(vj j - a) / gridStep a b (n + 1)⌋₊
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
    have hq_le : gridNode a b (n + 1) q ≤ vj j := by
      rw [gridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hstep_pos]
      exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hvj_mem.1) hstep_pos.le)
    have hq_lt : vj j - gridNode a b (n + 1) q < gridStep a b (n + 1) := by
      rw [gridNode_apply]
      have hfl := Nat.lt_floor_add_one ((vj j - a) / gridStep a b (n + 1))
      have hmul : vj j - a < ((q : ℝ) + 1) * gridStep a b (n + 1) := (div_lt_iff₀ hstep_pos).mp hfl
      linarith
    have hp_lt_q : p < q := by
      have hlen_d : d ≤ vj j - uj j := by dsimp only [uj, vj]; linarith
      have hnode_lt : gridNode a b (n + 1) p < gridNode a b (n + 1) q := by linarith
      exact (gridNode_strictMono hab (Nat.succ_pos n)).lt_iff_lt.mp hnode_lt
    have hqn : q ≤ n + 1 := by
      have hqb : gridNode a b (n + 1) q ≤ gridNode a b (n + 1) (n + 1) := by
        rw [gridNode_last (Nat.succ_ne_zero n)]
        exact hq_le.trans hvj_mem.2
      exact (gridNode_strictMono hab (Nat.succ_pos n)).le_iff_le.mp hqb
    refine ⟨p, q, hp_lt_q, hqn, fun i => ?_, hp_ge, hp_lt.le, hq_le, hq_lt.le⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmono := gridNode_strictMono hab (Nat.succ_pos n)
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (uj j - a) / gridStep a b (n + 1) ≤ (i.val : ℝ) := by
        rw [gridNode_apply] at h1
        rw [div_le_iff₀ hstep_pos]
        linarith
      have h2' : ((i.val + 1 : ℕ) : ℝ) ≤ (vj j - a) / gridStep a b (n + 1) := by
        rw [gridNode_apply] at h2
        push_cast at h2
        rw [le_div_iff₀ hstep_pos]
        push_cast
        linarith
      exact ⟨Nat.ceil_le.mpr h1', Nat.le_floor h2'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hp_ge.trans (hmono.monotone h1),
        (hmono.monotone (Nat.succ_le_of_lt h2)).trans hq_le⟩
  choose pj qj hpq_lt hqn hS_iff hpj_ge hpj_close hqj_le hqj_close using hS_bounds
  let An : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of fun k j : Fin (m + 1) => ∑ i ∈ S j, momentWeight a b (n + 1) k.val i
  have hAn_eq : ∀ k j : Fin (m + 1),
      An k j = ∫ x in gridNode a b (n + 1) (pj j)..gridNode a b (n + 1) (qj j), x ^ k.val := by
    intro k j
    dsimp only [An, Matrix.of_apply]
    have hfin : S j = (Finset.Ico (pj j) (qj j)).attach.map
        ⟨fun ⟨i, hi⟩ => ⟨i, (Finset.mem_Ico.mp hi).2.trans_le (hqn j)⟩, by
          intro ⟨a1, _⟩ ⟨a2, _⟩ h
          simp only [Fin.mk.injEq] at h
          exact Subtype.ext h⟩ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Ico, hS_iff j]
      exact ⟨fun ⟨h1, h2⟩ => ⟨i.val, ⟨h1, h2⟩, Fin.ext rfl⟩,
        fun ⟨x, hx, hxeq⟩ => hxeq ▸ hx⟩
    have h_adj : (∑ i ∈ S j, momentWeight a b (n + 1) k.val i) =
        ∑ x ∈ Finset.Ico (pj j) (qj j),
          ∫ z in gridNode a b (n + 1) x..gridNode a b (n + 1) (x + 1), z ^ k.val := by
      rw [hfin, Finset.sum_map]
      symm
      rw [← Finset.sum_attach (Finset.Ico (pj j) (qj j)) fun x =>
        ∫ z in gridNode a b (n + 1) x..gridNode a b (n + 1) (x + 1), z ^ k.val]
      rfl
    rw [h_adj, intervalIntegral.sum_integral_adjacent_intervals_Ico (hpq_lt j).le
      (fun l _ => (continuous_pow k.val).intervalIntegrable _ _)]
  have hAn_det : An.det ≠ 0 := by
    have hAT_eq : Anᵀ = Matrix.of fun j k : Fin (m + 1) =>
        ∫ x in gridNode a b (n + 1) (pj j)..gridNode a b (n + 1) (qj j), x ^ k.val := by
      ext j k; exact hAn_eq k j
    rw [← Matrix.det_transpose, hAT_eq]
    refine momentMatrix_det_ne_zero (fun j => gridNode a b (n + 1) (pj j))
      (fun j => gridNode a b (n + 1) (qj j)) ?_ ?_
    · intro j; exact gridNode_strictMono hab (Nat.succ_pos n) (hpq_lt j)
    · intro j k hjk
      exact (hqj_le j).trans ((hvj_lt_uj j k hjk).le.trans (hpj_ge k))
  have hAn_close : ∀ k j : Fin (m + 1), |An k j - A k j| ≤ 2 * R ^ m * gridStep a b (n + 1) := by
    intro k j
    rw [hAn_eq k j]
    have hsplit : (∫ x in uj j..vj j, x ^ k.val) =
        (∫ x in uj j..gridNode a b (n + 1) (pj j), x ^ k.val) +
        (∫ x in gridNode a b (n + 1) (pj j)..gridNode a b (n + 1) (qj j), x ^ k.val) +
        (∫ x in gridNode a b (n + 1) (qj j)..vj j, x ^ k.val) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((continuous_pow k.val).intervalIntegrable (uj j) (gridNode a b (n + 1) (pj j)))
        ((continuous_pow k.val).intervalIntegrable (gridNode a b (n + 1) (pj j))
          (gridNode a b (n + 1) (qj j)))
      have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((continuous_pow k.val).intervalIntegrable (uj j) (gridNode a b (n + 1) (qj j)))
        ((continuous_pow k.val).intervalIntegrable (gridNode a b (n + 1) (qj j)) (vj j))
      linarith
    dsimp only [A, Matrix.of_apply]
    rw [hsplit]
    have hdiff_eq :
        (∫ x in gridNode a b (n + 1) (pj j)..gridNode a b (n + 1) (qj j), x ^ k.val) -
          ((∫ x in uj j..gridNode a b (n + 1) (pj j), x ^ k.val) +
            (∫ x in gridNode a b (n + 1) (pj j)..gridNode a b (n + 1) (qj j), x ^ k.val) +
            (∫ x in gridNode a b (n + 1) (qj j)..vj j, x ^ k.val)) =
          -((∫ x in uj j..gridNode a b (n + 1) (pj j), x ^ k.val) +
            (∫ x in gridNode a b (n + 1) (qj j)..vj j, x ^ k.val)) := by ring
    rw [hdiff_eq, abs_neg]
    have hbd1 : |∫ x in uj j..gridNode a b (n + 1) (pj j), x ^ k.val| ≤
        R ^ m * (gridNode a b (n + 1) (pj j) - uj j) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (hpj_ge j)).trans ?_
      calc
        ∫ x in uj j..gridNode a b (n + 1) (pj j), |x ^ k.val|
            ≤ ∫ _x in uj j..gridNode a b (n + 1) (pj j), R ^ m := by
          refine intervalIntegral.integral_mono_on (hpj_ge j)
            ((continuous_pow k.val).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun x hx => ?_
          exact hx_pow_le x ⟨hau.le.trans ((huj_ge_u j).trans hx.1),
            hx.2.trans ((gridNode_mem_Icc hab.le ((hpq_lt j).le.trans (hqn j))).2)⟩ k
        _ = R ^ m * (gridNode a b (n + 1) (pj j) - uj j) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hbd2 : |∫ x in gridNode a b (n + 1) (qj j)..vj j, x ^ k.val| ≤
        R ^ m * (vj j - gridNode a b (n + 1) (qj j)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs (hqj_le j)).trans ?_
      calc
        ∫ x in gridNode a b (n + 1) (qj j)..vj j, |x ^ k.val|
            ≤ ∫ _x in gridNode a b (n + 1) (qj j)..vj j, R ^ m := by
          refine intervalIntegral.integral_mono_on (hqj_le j)
            ((continuous_pow k.val).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun x hx => ?_
          exact hx_pow_le x ⟨(gridNode_mem_Icc hab.le (hqn j)).1.trans hx.1,
            hx.2.trans ((hvj_le_v j).trans hvb.le)⟩ k
        _ = R ^ m * (vj j - gridNode a b (n + 1) (qj j)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    calc
      |(∫ x in uj j..gridNode a b (n + 1) (pj j), x ^ k.val) +
          (∫ x in gridNode a b (n + 1) (qj j)..vj j, x ^ k.val)|
          ≤ |∫ x in uj j..gridNode a b (n + 1) (pj j), x ^ k.val| +
              |∫ x in gridNode a b (n + 1) (qj j)..vj j, x ^ k.val| := abs_add_le _ _
      _ ≤ R ^ m * (gridNode a b (n + 1) (pj j) - uj j) +
            R ^ m * (vj j - gridNode a b (n + 1) (qj j)) := add_le_add hbd1 hbd2
      _ ≤ R ^ m * gridStep a b (n + 1) + R ^ m * gridStep a b (n + 1) := by
        nlinarith [hpj_close j, hqj_close j, pow_nonneg hR_pos.le m]
      _ = 2 * R ^ m * gridStep a b (n + 1) := by ring
  have hAn_close_δM : ∀ k j : Fin (m + 1), |An k j - A k j| < δM := by
    intro k j
    have h2 : gridStep a b (n + 1) < δ_M_step :=
      hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : 2 * R ^ m * gridStep a b (n + 1) < δM := by
      dsimp only [δ_M_step] at h2
      have hpos : 0 < 4 * R ^ m + 4 := by positivity
      calc
        2 * R ^ m * gridStep a b (n + 1) < 2 * R ^ m * (δM / (4 * R ^ m + 4)) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
        _ ≤ δM := by rw [mul_div_assoc', div_le_iff₀ hpos]; nlinarith [pow_nonneg hR_pos.le m]
    exact (hAn_close k j).trans_lt h3
  have hAn_inv_bound : ∀ k j : Fin (m + 1), |An⁻¹ k j| ≤ B_Ainv := hδM An hAn_close_δM
  have hstep_eps : gridStep a b (n + 1) < δ_eps :=
    hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hfbar_diff_ico : ∀ x ∈ Ico a b, |piecewiseUniform a b fbar x - spdDensity lam x| ≤ η_eps :=
    fun x hx => cellAvg_sub_le_of_osc hab hδ_eps_pos hf_cont hδ_eps n hstep_eps hx
  let eps : Fin (m + 1) → ℝ := fun k =>
    rawMoment a b (piecewiseUniform a b fbar) k.val - rawMoment a b (spdDensity lam) k.val
  have heps_bound : ∀ k : Fin (m + 1), |eps k| ≤ (b - a) * R ^ m * η_eps := by
    intro k
    have hpow_int1 : IntervalIntegrable (fun x => x ^ k.val * piecewiseUniform a b fbar x)
        volume a b :=
      (intervalIntegrable_piecewiseUniform a b fbar).continuousOn_mul
        (continuous_pow k.val).continuousOn
    have hpow_int2 : IntervalIntegrable (fun x => x ^ k.val * spdDensity lam x) volume a b :=
      hf_int.continuousOn_mul (continuous_pow k.val).continuousOn
    have heps_int : eps k =
        ∫ x in a..b, x ^ k.val * (piecewiseUniform a b fbar x - spdDensity lam x) := by
      dsimp only [eps]
      rw [rawMoment_def, rawMoment_def, ← intervalIntegral.integral_sub hpow_int1 hpow_int2]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [heps_int]
    refine (intervalIntegral.abs_integral_le_integral_abs hab.le).trans ?_
    have hint_abs : IntervalIntegrable
        (fun x => |x ^ k.val * (piecewiseUniform a b fbar x - spdDensity lam x)|) volume a b := by
      refine (hpow_int1.sub hpow_int2).abs.congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [mul_sub]
    rw [intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ico_ae_eq_Ioc]
    have hle_set :
        (∫ x in Ico a b, |x ^ k.val * (piecewiseUniform a b fbar x - spdDensity lam x)|) ≤
          ∫ _x in Ico a b, R ^ m * η_eps := by
      have hint_ico : IntegrableOn
          (fun x => |x ^ k.val * (piecewiseUniform a b fbar x - spdDensity lam x)|)
          (Ico a b) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint_abs
      refine setIntegral_mono_on hint_ico (integrableOn_const (hs := measure_Ico_lt_top.ne))
        measurableSet_Ico fun x hx => ?_
      rw [abs_mul]
      exact mul_le_mul (hx_pow_le x (Ico_subset_Icc_self hx) k) (hfbar_diff_ico x hx)
        (abs_nonneg _) (pow_nonneg hR_pos.le m)
    refine hle_set.trans ?_
    rw [setIntegral_const, Real.volume_real_Ico_of_le hab.le, smul_eq_mul]
    nlinarith
  let α : Fin (m + 1) → ℝ := An⁻¹.mulVec eps
  have hα_bound : ∀ j : Fin (m + 1), |α j| ≤ (m + 1 : ℝ) * (B_Ainv + 1) * tol_eps := by
    intro j
    dsimp only [α, Matrix.mulVec, dotProduct]
    calc
      |∑ k : Fin (m + 1), An⁻¹ j k * eps k|
          ≤ ∑ k : Fin (m + 1), |An⁻¹ j k * eps k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (m + 1), |An⁻¹ j k| * |eps k| :=
        Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ _k : Fin (m + 1), B_Ainv * ((b - a) * R ^ m * η_eps) :=
        Finset.sum_le_sum fun k _ => mul_le_mul (hAn_inv_bound j k) (heps_bound k)
          (abs_nonneg _) hB_Ainv_pos.le
      _ = (m + 1 : ℝ) * B_Ainv * ((b - a) * R ^ m * η_eps) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (m + 1 : ℝ) * (B_Ainv + 1) * (((b - a) * R ^ m + 1) *
            (tol_eps / ((b - a) * R ^ m + 1))) := by
        have h1 : (b - a) * R ^ m * η_eps ≤ ((b - a) * R ^ m + 1) * η_eps := by
          nlinarith [hη_eps_pos]
        have h2 : ((b - a) * R ^ m + 1) * η_eps ≤
            ((b - a) * R ^ m + 1) * (tol_eps / ((b - a) * R ^ m + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        have h3 : (m + 1 : ℝ) * B_Ainv ≤ (m + 1 : ℝ) * (B_Ainv + 1) := by linarith
        exact mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)
      _ = (m + 1 : ℝ) * (B_Ainv + 1) * tol_eps := by
        have hpos : (b - a) * R ^ m + 1 ≠ 0 := by positivity
        field_simp [hpos]
  have hα_c0 : ∀ j : Fin (m + 1), |α j| ≤ c₀ / 2 := by
    intro j
    have h2 : (m + 1 : ℝ) * (B_Ainv + 1) * tol_eps ≤ c₀ / 4 := by
      have hpos : 0 < (m + 1 : ℝ) * (B_Ainv + 1) := by positivity
      calc
        (m + 1 : ℝ) * (B_Ainv + 1) * tol_eps
            ≤ (m + 1 : ℝ) * (B_Ainv + 1) * (c₀ / (4 * (m + 1 : ℝ) * (B_Ainv + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hpos.le
        _ = c₀ / 4 := by field_simp
    linarith [hα_bound j]
  have hα_eps : ∀ j : Fin (m + 1), (m + 1 : ℝ) * (b - a) * |α j| ≤ ε / 4 := by
    intro j
    have hpos : 0 < (m + 1 : ℝ) ^ 2 * (B_Ainv + 1) := by positivity
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    calc
      (m + 1 : ℝ) * (b - a) * |α j|
          ≤ (m + 1 : ℝ) * (b - a) * ((m + 1 : ℝ) * (B_Ainv + 1) * tol_eps) :=
        mul_le_mul_of_nonneg_left (hα_bound j) (by positivity)
      _ = (b - a) * ((m + 1 : ℝ) ^ 2 * (B_Ainv + 1) * tol_eps) := by ring
      _ ≤ (b - a) * ((m + 1 : ℝ) ^ 2 * (B_Ainv + 1) *
            (ε / (4 * (m + 1 : ℝ) ^ 2 * (B_Ainv + 1) * (b - a)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le) hba_pos.le
      _ = ε / 4 := by field_simp
  let vals : Fin (n + 1) → ℝ := fun i =>
    fbar i - ∑ j : Fin (m + 1), if i ∈ S j then α j else 0
  have hvals_nonneg : ∀ i : Fin (n + 1), 0 ≤ vals i := by
    intro i
    by_cases hmem : ∃ j : Fin (m + 1), i ∈ S j
    · rcases hmem with ⟨j₀, hj₀⟩
      have hsum_α : (∑ j : Fin (m + 1), if i ∈ S j then α j else 0) = α j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hjj0
          split_ifs with hij
          · exact absurd hj₀ (Finset.disjoint_left.mp (hS_disj j j₀ hjj0) hij)
          · rfl
        · intro h0; exact absurd (Finset.mem_univ j₀) h0
      dsimp only [vals]
      rw [hsum_α]
      linarith [hfbar_ge_c0 j₀ i hj₀, (abs_le.mp (hα_c0 j₀)).2]
    · push Not at hmem
      have hsum_0 : (∑ j : Fin (m + 1), if i ∈ S j then α j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hmem j]
      dsimp only [vals]
      rw [hsum_0, sub_zero]
      exact hfbar_nonneg i
  have hvals_mom : ∀ k : Fin (m + 1),
      discreteMomentResidual a b vals (rawMoment a b (spdDensity lam) k.val) k.val = 0 := by
    intro k
    rw [discreteMomentResidual_eq_rawMoment_sub hab.le (Nat.succ_pos n),
      rawMoment_piecewiseUniform_eq_sum hab.le (Nat.succ_pos n)]
    have hsplit : (∑ i : Fin (n + 1), vals i * momentWeight a b (n + 1) k.val i) =
        (∑ i : Fin (n + 1), fbar i * momentWeight a b (n + 1) k.val i) -
          ∑ j : Fin (m + 1), α j * ∑ i ∈ S j, momentWeight a b (n + 1) k.val i := by
      have hterm : ∀ i : Fin (n + 1),
          vals i * momentWeight a b (n + 1) k.val i =
            fbar i * momentWeight a b (n + 1) k.val i -
              ∑ j : Fin (m + 1), if i ∈ S j then α j * momentWeight a b (n + 1) k.val i else 0 := by
        intro i
        dsimp only [vals]
        rw [sub_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr (by ext i; simp) fun i _ => rfl
    have hAn_mul : (∑ j : Fin (m + 1), α j * ∑ i ∈ S j, momentWeight a b (n + 1) k.val i) =
        eps k := by
      have h2 : An.mulVec (An⁻¹.mulVec eps) = eps := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv An (isUnit_iff_ne_zero.mpr hAn_det),
          Matrix.one_mulVec]
      have hk := congrFun h2 k
      dsimp only [α, An] at hk ⊢
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hk
      rw [← hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Matrix.mulVec, dotProduct]
      ring
    have hfb_mom : (∑ i : Fin (n + 1), fbar i * momentWeight a b (n + 1) k.val i) =
        rawMoment a b (spdDensity lam) k.val + eps k := by
      rw [← rawMoment_piecewiseUniform_eq_sum hab.le (Nat.succ_pos n)]
      dsimp only [eps]; ring
    rw [hsplit, hAn_mul, hfb_mom]
    ring
  refine ⟨vals, ⟨hvals_nonneg, hvals_mom⟩, ?_⟩
  have hL1 : cdfPathLength a b (piecewiseUniform a b vals) -
      cdfPathLength a b (piecewiseUniform a b fbar) ≤ ε / 4 := by
    rw [cdfPathLength_piecewiseUniform_eq_sum hab.le (Nat.succ_pos n),
      cdfPathLength_piecewiseUniform_eq_sum hab.le (Nat.succ_pos n), ← mul_sub,
      ← Finset.sum_sub_distrib]
    calc
      gridStep a b (n + 1) *
          ∑ i : Fin (n + 1), (Real.sqrt (1 + vals i ^ 2) - Real.sqrt (1 + fbar i ^ 2))
          ≤ gridStep a b (n + 1) * ∑ i : Fin (n + 1), |vals i - fbar i| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (sqrt_one_add_sq_lipschitz _ _))
          hstep_pos.le
      _ ≤ gridStep a b (n + 1) * ∑ i : Fin (n + 1),
            ∑ j : Fin (m + 1), (if i ∈ S j then |α j| else 0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hstep_pos.le
        dsimp only [vals]
        rw [sub_sub_cancel_left, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      _ = ∑ j : Fin (m + 1), ((S j).card : ℝ) * gridStep a b (n + 1) * |α j| := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ j : Fin (m + 1), (b - a) * |α j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hcard : ((S j).card : ℝ) * gridStep a b (n + 1) ≤ b - a := by
          have h1 : (S j).card ≤ n + 1 :=
            (Finset.card_le_univ (S j)).trans_eq (Fintype.card_fin (n + 1))
          have h2 : ((S j).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          calc
            ((S j).card : ℝ) * gridStep a b (n + 1)
                ≤ ((n + 1 : ℕ) : ℝ) * gridStep a b (n + 1) :=
              mul_le_mul_of_nonneg_right h2 hstep_pos.le
            _ = b - a := by
              rw [gridStep_def]
              have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hn1]
        exact mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
      _ ≤ ∑ _j : Fin (m + 1), (ε / (4 * (m + 1 : ℝ))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := hα_eps j
        have hm1 : (0 : ℝ) < m + 1 := by positivity
        rw [le_div_iff₀ (by positivity)]
        linarith
      _ = ε / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hL2 : cdfPathLength a b (piecewiseUniform a b fbar) - cdfPathLength a b (spdDensity lam) ≤
      ε / 4 := by
    have hLfb_int :=
      intervalIntegrable_sqrt_one_add_sq (intervalIntegrable_piecewiseUniform a b fbar)
    have hLf_int := intervalIntegrable_sqrt_one_add_sq hf_int
    rw [cdfPathLength_def, cdfPathLength_def, ← intervalIntegral.integral_sub hLfb_int hLf_int,
      intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ico_ae_eq_Ioc]
    have hint_ico : IntegrableOn
        (fun x => Real.sqrt (1 + piecewiseUniform a b fbar x ^ 2) -
          Real.sqrt (1 + spdDensity lam x ^ 2)) (Ico a b) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (hLfb_int.sub hLf_int)
    calc
      (∫ x in Ico a b,
          (Real.sqrt (1 + piecewiseUniform a b fbar x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)))
          ≤ ∫ _x in Ico a b, η_eps :=
        setIntegral_mono_on hint_ico (integrableOn_const (hs := measure_Ico_lt_top.ne))
          measurableSet_Ico fun x hx =>
          (le_abs_self _).trans ((sqrt_one_add_sq_lipschitz _ _).trans (hfbar_diff_ico x hx))
      _ = (b - a) * η_eps := by
        rw [setIntegral_const, Real.volume_real_Ico_of_le hab.le, smul_eq_mul, mul_comm]
      _ ≤ (b - a) * (ε / (4 * (b - a))) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_pos.mpr hab).le
      _ = ε / 4 := by
        have hba_pos : 0 < b - a := sub_pos.mpr hab
        field_simp [hba_pos.ne']
  linarith

/-- For any admissible continuous shortest-path density `spdDensity lam` on `[a, b]` (`a < b`),
the discrete Eq. (7) feasible set is nonempty and admits a global minimizer for all sufficiently
large partition sizes `n` (`SPDLaTeX.tex:210-218`, Eq. (7)). -/
theorem eventually_exists_isDiscreteSPDMinimizer {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1) :
    ∀ᶠ n in atTop, ∃ vals : Fin (n + 1) → ℝ,
      IsDiscreteSPDMinimizer a b
        (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) vals := by
  let μ : Fin (m + 1) → ℝ := fun k => rawMoment a b (spdDensity lam) k.val
  have hev := exists_approx_discrete_feasible hab hbound hmass 1 zero_lt_one
  refine hev.mono fun n ⟨w₀, hw₀_feas, _⟩ => ?_
  let obj : (Fin (n + 1) → ℝ) → ℝ := fun w => ∑ i : Fin (n + 1), Real.sqrt (1 + w i ^ 2)
  let B : ℝ := obj w₀
  let K : Set (Fin (n + 1) → ℝ) :=
    (Set.pi Set.univ fun _ => Icc (0 : ℝ) B) ∩
      {w | ∀ k : Fin (m + 1), discreteMomentResidual a b w (μ k) k.val = 0}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    have h_eq : {w : Fin (n + 1) → ℝ |
        ∀ k : Fin (m + 1), discreteMomentResidual a b w (μ k) k.val = 0} =
        ⋂ k : Fin (m + 1), {w | discreteMomentResidual a b w (μ k) k.val = 0} := by
      ext w; simp
    rw [h_eq]
    refine isClosed_iInter fun k => ?_
    have hcont_k : Continuous (fun w : Fin (n + 1) → ℝ =>
        discreteMomentResidual a b w (μ k) k.val) := by
      simp_rw [discreteMomentResidual_def]
      refine (continuous_finset_sum_fun Finset.univ fun i _ =>
        (continuous_apply i).mul continuous_const).sub continuous_const
    exact isClosed_eq hcont_k continuous_const
  have hsqrt_le : ∀ w : Fin (n + 1) → ℝ, ∀ i : Fin (n + 1), w i ≤ obj w := fun w i => by
    have hwi : w i ≤ Real.sqrt (1 + w i ^ 2) := by
      calc
        w i ≤ |w i| := le_abs_self _
        _ = Real.sqrt (w i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (1 + w i ^ 2) := Real.sqrt_le_sqrt (by linarith)
    exact hwi.trans (Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (1 + w j ^ 2))
      (Finset.mem_univ i))
  have hw₀_mem : w₀ ∈ K := ⟨fun i _ => ⟨hw₀_feas.1 i, hsqrt_le w₀ i⟩, hw₀_feas.2⟩
  have hobj_cont : Continuous obj :=
    continuous_finset_sum_fun Finset.univ fun i _ =>
      Real.continuous_sqrt.comp (continuous_const.add ((continuous_apply i).pow 2))
  obtain ⟨vals, hvals_mem, hvals_min⟩ :=
    hK_compact.exists_isMinOn ⟨w₀, hw₀_mem⟩ hobj_cont.continuousOn
  have hvals_feas : IsDiscreteSPDFullFeasible a b μ vals :=
    ⟨fun i => (hvals_mem.1 i trivial).1, hvals_mem.2⟩
  refine ⟨vals, hvals_feas, fun w hw => ?_⟩
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  refine mul_le_mul_of_nonneg_left ?_ hstep_pos.le
  by_cases hwK : w ∈ K
  · exact hvals_min hwK
  · have hnot_le : ¬ obj w ≤ B := fun hle =>
      hwK ⟨fun i _ => ⟨hw.1 i, (hsqrt_le w i).trans hle⟩, hw.2⟩
    have hvals_le_B : obj vals ≤ B := hvals_min hw₀_mem
    linarith

/-! ### Part 4: Path-length and L¹ convergence of discrete Eq. (7) minimizers -/

/-- For any sequence of discrete Eq. (7) minimizers `vals n`, their CDF path lengths converge to
`cdfPathLength a b (spdDensity lam)` (`SPDLaTeX.tex:210-218`). -/
theorem tendsto_cdfPathLength_discreteSPDMinimizer {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1)
    {vals : (n : ℕ) → Fin (n + 1) → ℝ}
    (hmin : ∀ᶠ n in atTop, IsDiscreteSPDMinimizer a b
      (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) (vals n)) :
    Tendsto (fun n : ℕ => cdfPathLength a b (piecewiseUniform a b (vals n)))
      atTop (nhds (cdfPathLength a b (spdDensity lam))) := by
  have habs : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [(hbound x hx).1], (hbound x hx).2⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_approx := exists_approx_discrete_feasible hab hbound hmass (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hmin.and hev_approx)
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hmin_n, w, hw_feas, hw_len⟩
  have hmom : ∀ k : Fin (m + 1),
      rawMoment a b (piecewiseUniform a b (vals n)) k.val = rawMoment a b (spdDensity lam) k.val :=
    fun k => ((isDiscreteSPDFullFeasible_iff_rawMoment hab.le (Nat.succ_pos n) _ _).mp
      hmin_n.1).2 k
  have hlower : cdfPathLength a b (spdDensity lam) ≤
      cdfPathLength a b (piecewiseUniform a b (vals n)) :=
    spdDensity_minimizes_cdfPathLength hab habs
      (intervalIntegrable_piecewiseUniform a b (vals n)) hmom
  have hupper : cdfPathLength a b (piecewiseUniform a b (vals n)) ≤
      cdfPathLength a b (piecewiseUniform a b w) :=
    ((isDiscreteSPDMinimizer_iff_cdfPathLength hab.le (Nat.succ_pos n) _ _).mp hmin_n).2 w
      hw_feas
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Any sequence of discrete Eq. (7) minimizers `vals n` converges in `L¹([a, b])` to
`spdDensity lam` (`SPDLaTeX.tex:210-218`). -/
theorem tendsto_l1_discreteSPDMinimizer {m : ℕ} {a b : ℝ} {lam : Fin (m + 1) → ℝ}
    (hab : a < b)
    (hbound : ∀ x ∈ Icc a b,
      0 ≤ ∑ i : Fin (m + 1), lam i * x ^ i.val ∧ ∑ i : Fin (m + 1), lam i * x ^ i.val < 1)
    (hmass : rawMoment a b (spdDensity lam) 0 = 1)
    {vals : (n : ℕ) → Fin (n + 1) → ℝ}
    (hmin : ∀ᶠ n in atTop, IsDiscreteSPDMinimizer a b
      (fun k : Fin (m + 1) => rawMoment a b (spdDensity lam) k.val) (vals n)) :
    Tendsto (fun n : ℕ => ∫ x in a..b, |piecewiseUniform a b (vals n) x - spdDensity lam x|)
      atTop (nhds 0) := by
  have hpoly : Continuous fun x : ℝ => ∑ i : Fin (m + 1), lam i * x ^ i.val :=
    continuous_fin_poly lam
  have habs : ∀ x ∈ Icc a b, |∑ i : Fin (m + 1), lam i * x ^ i.val| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [(hbound x hx).1], (hbound x hx).2⟩
  have hf_cont : ContinuousOn (spdDensity lam) (Icc a b) := by
    refine hpoly.continuousOn.div ?_ fun x hx => ?_
    · exact (Real.continuous_sqrt.comp (continuous_const.sub (hpoly.pow 2))).continuousOn
    · have h0 := (hbound x hx).1
      have h1 := (hbound x hx).2
      have hpos : 0 < 1 - (∑ i : Fin (m + 1), lam i * x ^ i.val) ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr hpos).ne'
  have hf_int : IntervalIntegrable (spdDensity lam) volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab.le
  obtain ⟨xM, _, hxM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf_cont.abs
  set M : ℝ := |spdDensity lam xM|
  have hM : 0 ≤ M := abs_nonneg _
  have hM_bound : ∀ x ∈ Icc a b, |spdDensity lam x| ≤ M := fun x hx => hxM hx
  set c : ℝ := 1 / (2 * (1 + M ^ 2) * (M + 2))
  have hc_pos : 0 < c := by positivity
  have hL_tend := tendsto_cdfPathLength_discreteSPDMinimizer hab hbound hmass hmin
  rw [Metric.tendsto_atTop] at hL_tend ⊢
  intro ε hε
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  set δ : ℝ := min 1 (ε / (2 * (b - a)))
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_ba : δ * (b - a) ≤ ε / 2 := by
    calc
      δ * (b - a) ≤ (ε / (2 * (b - a))) * (b - a) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hba_pos.le
      _ = ε / 2 := by field_simp [hba_pos.ne']
  obtain ⟨N₁, hN₁⟩ := hL_tend (c * δ * ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hmin
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hL_diff : cdfPathLength a b (piecewiseUniform a b (vals n)) -
      cdfPathLength a b (spdDensity lam) < c * δ * ε / 2 := by
    have hd := hN₁ n hn1
    rw [Real.dist_eq, abs_lt] at hd
    exact hd.2
  have hmin_n := hN₂ n hn2
  have hmom : ∀ k : Fin (m + 1),
      rawMoment a b (piecewiseUniform a b (vals n)) k.val = rawMoment a b (spdDensity lam) k.val :=
    fun k => ((isDiscreteSPDFullFeasible_iff_rawMoment hab.le (Nat.succ_pos n) _ _).mp
      hmin_n.1).2 k
  let g := piecewiseUniform a b (vals n)
  have hg_int : IntervalIntegrable g volume a b := intervalIntegrable_piecewiseUniform a b (vals n)
  -- Excess integral identity: ∫ (√(1+g²) - √(1+f²) - P*(g-f)) = L[g] - L[f]
  let P : ℝ → ℝ := fun x => ∑ i : Fin (m + 1), lam i * x ^ i.val
  let E_fn : ℝ → ℝ := fun x =>
    (Real.sqrt (1 + g x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) -
      P x * (g x - spdDensity lam x)
  have hE_int : IntervalIntegrable E_fn volume a b := by
    have hL : IntervalIntegrable
        (fun x => Real.sqrt (1 + g x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) volume a b :=
      (intervalIntegrable_sqrt_one_add_sq hg_int).sub (intervalIntegrable_sqrt_one_add_sq hf_int)
    have hlin : IntervalIntegrable (fun x => P x * (g x - spdDensity lam x)) volume a b :=
      (hg_int.sub hf_int).continuousOn_mul hpoly.continuousOn
    exact hL.sub hlin
  have hE_eq : ∫ x in a..b, E_fn x = cdfPathLength a b g - cdfPathLength a b (spdDensity lam) := by
    have hL : IntervalIntegrable
        (fun x => Real.sqrt (1 + g x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) volume a b :=
      (intervalIntegrable_sqrt_one_add_sq hg_int).sub (intervalIntegrable_sqrt_one_add_sq hf_int)
    have hterm_int : ∀ i : Fin (m + 1),
        IntervalIntegrable (fun x => lam i * (x ^ i.val * g x - x ^ i.val * spdDensity lam x))
          volume a b := fun i =>
      ((hg_int.continuousOn_mul (continuous_pow i.val).continuousOn).sub
        (hf_int.continuousOn_mul (continuous_pow i.val).continuousOn)).const_mul (lam i)
    have hlin_eq : (fun x => P x * (g x - spdDensity lam x)) =
        fun x => ∑ i : Fin (m + 1), lam i * (x ^ i.val * g x - x ^ i.val * spdDensity lam x) := by
      ext x
      dsimp only [P]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hlin_int : IntervalIntegrable (fun x => P x * (g x - spdDensity lam x)) volume a b :=
      (hg_int.sub hf_int).continuousOn_mul hpoly.continuousOn
    have hlin_zero : (∫ x in a..b, P x * (g x - spdDensity lam x)) = 0 := by
      rw [hlin_eq, intervalIntegral_finset_sum_fun Finset.univ fun i _ => hterm_int i]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub
          (hg_int.continuousOn_mul (continuous_pow i.val).continuousOn)
          (hf_int.continuousOn_mul (continuous_pow i.val).continuousOn)]
      have hmi := hmom i
      rw [rawMoment_def, rawMoment_def] at hmi
      rw [hmi, sub_self, mul_zero]
    change (∫ x in a..b,
        ((Real.sqrt (1 + g x ^ 2) - Real.sqrt (1 + spdDensity lam x ^ 2)) -
          P x * (g x - spdDensity lam x))) = _
    rw [intervalIntegral.integral_sub hL hlin_int, hlin_zero, sub_zero,
      intervalIntegral.integral_sub (intervalIntegrable_sqrt_one_add_sq hg_int)
        (intervalIntegrable_sqrt_one_add_sq hf_int),
      cdfPathLength_def, cdfPathLength_def]
  have hpt : ∀ x ∈ Icc a b, c * δ * |g x - spdDensity lam x| ≤ E_fn x + c * δ ^ 2 := by
    intro x hx
    have hel : spdDensity lam x / Real.sqrt (1 + spdDensity lam x ^ 2) = P x :=
      sub_eq_zero.mp ((eulerLagrange_spd_iff (habs x hx) (spdDensity lam x)).mpr
        (spdDensity_def lam x))
    have hlb := excess_pointwise_lower_bound hM (hM_bound x hx) hδ0 hδ1 (u := g x)
    rw [hel] at hlb
    exact hlb
  have hint_abs_le : c * δ * ∫ x in a..b, |g x - spdDensity lam x| ≤
      (cdfPathLength a b g - cdfPathLength a b (spdDensity lam)) + c * δ ^ 2 * (b - a) := by
    have h1 : c * δ * ∫ x in a..b, |g x - spdDensity lam x| =
        ∫ x in a..b, c * δ * |g x - spdDensity lam x| :=
      (intervalIntegral.integral_const_mul (c * δ) _).symm
    have h2 : ∫ x in a..b, (E_fn x + c * δ ^ 2) =
        (cdfPathLength a b g - cdfPathLength a b (spdDensity lam)) + c * δ ^ 2 * (b - a) := by
      rw [intervalIntegral.integral_add hE_int intervalIntegrable_const, hE_eq,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) (c * δ ^ 2)]
    rw [h1, ← h2]
    exact intervalIntegral.integral_mono_on hab.le
      (((hg_int.sub hf_int).abs).const_mul (c * δ))
      (hE_int.add intervalIntegrable_const) hpt
  have h_pos_cd : 0 < c * δ := mul_pos hc_pos hδ0
  have hint_nonneg : 0 ≤ ∫ x in a..b, |g x - spdDensity lam x| :=
    intervalIntegral.integral_nonneg hab.le fun x _ => abs_nonneg _
  have hint_lt : ∫ x in a..b, |g x - spdDensity lam x| < ε := by
    have hmul_lt : c * δ * ∫ x in a..b, |g x - spdDensity lam x| < c * δ * ε := by
      have hcd2 : c * δ ^ 2 * (b - a) ≤ c * δ * (ε / 2) := by
        have : c * δ ^ 2 * (b - a) = c * δ * (δ * (b - a)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hδ_ba h_pos_cd.le
      linarith
    exact (mul_lt_mul_iff_right₀ h_pos_cd).mp hmul_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
  exact hint_lt

end Papers.arxiv_1508_01146
