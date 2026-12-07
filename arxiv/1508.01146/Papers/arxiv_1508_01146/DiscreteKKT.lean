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

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_1508_01146.Discretization

/-!
# Discrete KKT Optimality and Moment-Matrix Nonsingularity for Eq. (7)

This module supplies the finite-dimensional KKT stationarity characterization and moment-matrix
nonsingularity lemmas supporting the Section 4 pointwise convergence theorem
(`SPDLaTeX.tex:210-218`, Eq. (7)):

* `vandermonde_det_ne_zero`: strict monotonicity implies Vandermonde nonsingularity.
* `discrete_kkt_eq_max`: at any Eq. (7) minimizer `vals` (`IsDiscreteSPDMinimizer`) that is
  strictly positive at `m + 1` ordered cell indices `s j`, the discrete marginal objective
  `vals i / √(1 + vals i ^ 2)` satisfies the clamped Lagrange multiplier identity
  `max 0 (∑ k, lam_n k * (momentWeight a b (n + 1) k.val i / gridStep a b (n + 1)))`.

## Source correspondence

* `SPDLaTeX.tex` (`arXiv:1508.01146v2`), Section 4 (`SPDLaTeX.tex:210-218`, Eq. (7)):
  discrete KKT stationarity equations for the `n`-variable optimization problem.
-/

public section

open MeasureTheory Set Filter Matrix
open scoped BigOperators

namespace Papers.arxiv_1508_01146

private lemma poly_sum_eq_zero_of_roots {m : ℕ} (c z : Fin (m + 1) → ℝ)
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

private lemma continuous_poly_sum {m : ℕ} (c : Fin (m + 1) → ℝ) :
    Continuous (fun x : ℝ => ∑ k : Fin (m + 1), c k * x ^ k.val) := by
  classical
  suffices ∀ s : Finset (Fin (m + 1)),
      Continuous (fun x : ℝ => ∑ k ∈ s, c k * x ^ k.val) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert k s' hk ih =>
    have h1 : Continuous (fun x : ℝ => c k * x ^ k.val) :=
      continuous_const.mul (continuous_pow k.val)
    have h12 : Continuous (fun x : ℝ => c k * x ^ k.val + ∑ j ∈ s', c j * x ^ j.val) :=
      h1.add ih
    simpa only [Finset.sum_insert hk] using h12

/-- A Vandermonde matrix evaluated at strictly increasing nodes has nonzero determinant. -/
theorem vandermonde_det_ne_zero {m : ℕ} (y : Fin (m + 1) → ℝ) (hy : StrictMono y) :
    (Matrix.of fun j k : Fin (m + 1) => (y j) ^ k.val).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hroot : ∀ j : Fin (m + 1), ∑ k : Fin (m + 1), c k * y j ^ k.val = 0 := by
    intro j
    have hmul := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hmul
    simpa [mul_comm] using hmul
  exact hc_ne (poly_sum_eq_zero_of_roots c y hy hroot)

private lemma intervalIntegral_finset_sum_pt {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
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

private lemma cell_momentMatrix_det_ne_zero {a b : ℝ} (hab : a < b) {m n : ℕ}
    (s : Fin (m + 1) → Fin (n + 1)) (hs_mono : StrictMono s) :
    (Matrix.of fun j k : Fin (m + 1) =>
      momentWeight a b (n + 1) k.val (s j) / gridStep a b (n + 1)).det ≠ 0 := by
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  intro hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hzero : ∀ j : Fin (m + 1),
      ∫ x in gridNode a b (n + 1) (s j).val..gridNode a b (n + 1) ((s j).val + 1),
        (∑ k : Fin (m + 1), c k * x ^ k.val) = 0 := by
    intro j
    have hmul := congrFun hc_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hmul
    have hsum : (∫ x in gridNode a b (n + 1) (s j).val..gridNode a b (n + 1) ((s j).val + 1),
        ∑ k : Fin (m + 1), c k * x ^ k.val) =
        ∑ k : Fin (m + 1),
          c k * momentWeight a b (n + 1) k.val (s j) := by
      rw [intervalIntegral_finset_sum_pt Finset.univ fun k _ =>
        ((continuous_pow k.val).const_mul (c k)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, momentWeight_def]
    rw [hsum]
    have hmul' : (∑ k : Fin (m + 1), c k * momentWeight a b (n + 1) k.val (s j)) /
        gridStep a b (n + 1) = 0 := by
      rw [Finset.sum_div]
      simpa [mul_div_assoc, mul_comm] using hmul
    exact (div_eq_zero_iff.mp hmul').resolve_right hstep_pos.ne'
  have hroot_ex : ∀ j : Fin (m + 1),
      ∃ z ∈ Ioo (gridNode a b (n + 1) (s j).val) (gridNode a b (n + 1) ((s j).val + 1)),
        ∑ k : Fin (m + 1), c k * z ^ k.val = 0 := by
    intro j
    set α := gridNode a b (n + 1) (s j).val
    set β := gridNode a b (n + 1) ((s j).val + 1)
    have hαβ : α < β := gridNode_strictMono hab (Nat.succ_pos n) (Nat.lt_succ_self _)
    by_contra hno
    have hne : ∀ x ∈ Ioo α β, (∑ k : Fin (m + 1), c k * x ^ k.val) ≠ 0 :=
      fun x hx hgx => hno ⟨x, hx, hgx⟩
    have hmid : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    have hP_cont := continuous_poly_sum c
    rcases lt_or_gt_of_ne (hne _ hmid) with hneg | hpos
    · have hneg_on : ∀ x ∈ Ioo α β, (∑ k : Fin (m + 1), c k * x ^ k.val) < 0 := by
        intro x hx
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hne x hx heq.symm
        · have hsub : Set.uIcc ((α + β) / 2) x ⊆ Icc α β :=
            Set.uIcc_subset_Icc (Ioo_subset_Icc_self hmid) (Ioo_subset_Icc_self hx)
          have h0 : (0 : ℝ) ∈ Set.uIcc (∑ k : Fin (m + 1), c k * ((α + β) / 2) ^ k.val)
              (∑ k : Fin (m + 1), c k * x ^ k.val) :=
            Set.Icc_subset_uIcc ⟨hneg.le, hgt.le⟩
          obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc (hP_cont.continuousOn.mono hsub) h0
          have hz_ioo : z ∈ Ioo α β := by
            rcases le_total ((α + β) / 2) x with hle | hle
            · rw [Set.uIcc_of_le hle] at hz_mem
              exact ⟨lt_of_lt_of_le hmid.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hx.2⟩
            · rw [Set.uIcc_of_ge hle] at hz_mem
              exact ⟨lt_of_lt_of_le hx.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hmid.2⟩
          exact hne z hz_ioo hz_eq
      have hneg_int : 0 < ∫ x in α..β, -(∑ k : Fin (m + 1), c k * x ^ k.val) := by
        rw [intervalIntegral.integral_of_le hαβ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
            neg_nonneg.mpr (hneg_on x hx).le)
          (hP_cont.neg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mpr ?_
        have hsupp : Function.support (fun x => -(∑ k : Fin (m + 1), c k * x ^ k.val)) ∩
            Ioo α β = Ioo α β := by
          ext x
          exact ⟨fun h => h.2, fun hx => ⟨neg_ne_zero.mpr (hneg_on x hx).ne, hx⟩⟩
        rw [hsupp, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)
      rw [intervalIntegral.integral_neg, hzero j, neg_zero] at hneg_int
      exact lt_irrefl _ hneg_int
    · have hpos_on : ∀ x ∈ Ioo α β, 0 < (∑ k : Fin (m + 1), c k * x ^ k.val) := by
        intro x hx
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact hne x hx heq
        · have hsub : Set.uIcc x ((α + β) / 2) ⊆ Icc α β :=
            Set.uIcc_subset_Icc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hmid)
          have h0 : (0 : ℝ) ∈ Set.uIcc (∑ k : Fin (m + 1), c k * x ^ k.val)
              (∑ k : Fin (m + 1), c k * ((α + β) / 2) ^ k.val) :=
            Set.Icc_subset_uIcc ⟨hlt.le, hpos.le⟩
          obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_uIcc (hP_cont.continuousOn.mono hsub) h0
          have hz_ioo : z ∈ Ioo α β := by
            rcases le_total x ((α + β) / 2) with hle' | hle'
            · rw [Set.uIcc_of_le hle'] at hz_mem
              exact ⟨lt_of_lt_of_le hx.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hmid.2⟩
            · rw [Set.uIcc_of_ge hle'] at hz_mem
              exact ⟨lt_of_lt_of_le hmid.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hx.2⟩
          exact hne z hz_ioo hz_eq
      have hpos_int : 0 < ∫ x in α..β, (∑ k : Fin (m + 1), c k * x ^ k.val) := by
        rw [intervalIntegral.integral_of_le hαβ.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => (hpos_on x hx).le)
          (hP_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mpr ?_
        have hsupp : Function.support (fun x => ∑ k : Fin (m + 1), c k * x ^ k.val) ∩
            Ioo α β = Ioo α β := by
          ext x
          exact ⟨fun h => h.2, fun hx => ⟨(hpos_on x hx).ne', hx⟩⟩
        rw [hsupp, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)
      linarith [hzero j]
  choose z hz_mem hz_eq using hroot_ex
  have hz_mono : StrictMono z := by
    intro j k hjk
    have hle : (s j).val + 1 ≤ (s k).val := Nat.succ_le_of_lt (hs_mono hjk)
    have hnode : gridNode a b (n + 1) ((s j).val + 1) ≤ gridNode a b (n + 1) (s k).val :=
      gridNode_le_of_le (n := n + 1) hab.le hle
    exact (hz_mem j).2.trans_le (hnode.trans_lt (hz_mem k).1).le
  exact hc_ne (poly_sum_eq_zero_of_roots c z hz_mono hz_eq)

/-! ### Discrete KKT characterization for Eq. (7) minimizers -/

private lemma hasDerivAt_sqrt_one_add_sq_pt (u : ℝ) :
    HasDerivAt (fun t => Real.sqrt (1 + t ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
  have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  convert h1.sqrt hpos using 1
  field_simp [hs_pos.ne']

private lemma hasDerivAt_right_nonneg_of_isMin {φ : ℝ → ℝ} {d t₀ : ℝ}
    (ht₀ : 0 < t₀) (hderiv : HasDerivAt φ d 0) (hmin : ∀ t ∈ Icc 0 t₀, φ 0 ≤ φ t) :
    0 ≤ d := by
  by_contra hd_neg
  push Not at hd_neg
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv)
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim (-d / 2) (by linarith)
  set t : ℝ := min (t₀ / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht_mem : t ∈ Icc 0 t₀ := ⟨ht_pos.le, (min_le_left _ _).trans (by linarith)⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hslope := hδ ht_ne hdist
  rw [slope_def_field, sub_zero, Real.dist_eq, abs_lt] at hslope
  have h_pos_ratio : 0 ≤ (φ t - φ 0) / t := div_nonneg (sub_nonneg.mpr (hmin t ht_mem)) ht_pos.le
  linarith

private lemma hasDerivAt_left_nonpos_of_isMin {φ : ℝ → ℝ} {d t₀ : ℝ}
    (ht₀ : 0 < t₀) (hderiv : HasDerivAt φ d 0) (hmin : ∀ t ∈ Icc (-t₀) 0, φ 0 ≤ φ t) :
    d ≤ 0 := by
  by_contra hd_pos
  push Not at hd_pos
  have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hderiv)
  obtain ⟨δ, hδ_pos, hδ⟩ := hlim (d / 2) (by linarith)
  set t : ℝ := -(min (t₀ / 2) (δ / 2))
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (by linarith) (by linarith))
  have ht_ne : t ≠ 0 := ht_neg.ne
  have ht_mem : t ∈ Icc (-t₀) 0 := by
    refine ⟨?_, ht_neg.le⟩
    have : min (t₀ / 2) (δ / 2) ≤ t₀ / 2 := min_le_left _ _
    dsimp only [t]
    linarith
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg, neg_neg]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hslope := hδ ht_ne hdist
  rw [slope_def_field, sub_zero, Real.dist_eq, abs_lt] at hslope
  have h_neg_ratio : (φ t - φ 0) / t ≤ 0 := div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin t ht_mem)) ht_neg.le
  linarith

/-- Discrete KKT stationarity for an Eq. (7) minimizer `vals` strictly positive on `m + 1`
ordered cells `s` (`SPDLaTeX.tex:210-218`, Eq. (7)). -/
theorem discrete_kkt_eq_max {a b : ℝ} (hab : a < b) {m n : ℕ} (μ : Fin (m + 1) → ℝ)
    (vals : Fin (n + 1) → ℝ) (hmin : IsDiscreteSPDMinimizer a b μ vals)
    (s : Fin (m + 1) → Fin (n + 1)) (hs_mono : StrictMono s)
    (hs_pos : ∀ j : Fin (m + 1), 0 < vals (s j)) :
    let Bn : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun j k => momentWeight a b (n + 1) k.val (s j) / gridStep a b (n + 1)
    let lam_n : Fin (m + 1) → ℝ :=
      Bn⁻¹.mulVec fun j => vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)
    ∀ i : Fin (n + 1),
      vals i / Real.sqrt (1 + vals i ^ 2) =
        max 0 (∑ k : Fin (m + 1), lam_n k *
          (momentWeight a b (n + 1) k.val i / gridStep a b (n + 1))) := by
  intro Bn lam_n i
  have hstep_pos : 0 < gridStep a b (n + 1) := gridStep_pos hab (Nat.succ_pos n)
  have hBn_det : Bn.det ≠ 0 := cell_momentMatrix_det_ne_zero hab s hs_mono
  have hBn_mul : Bn.mulVec lam_n = fun j => vals (s j) / Real.sqrt (1 + vals (s j) ^ 2) := by
    dsimp only [lam_n]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bn (isUnit_iff_ne_zero.mpr hBn_det),
      Matrix.one_mulVec]
  set Q_i : ℝ :=
    ∑ k : Fin (m + 1), lam_n k * (momentWeight a b (n + 1) k.val i / gridStep a b (n + 1))
  by_cases hi_mem : ∃ j₀ : Fin (m + 1), s j₀ = i
  · rcases hi_mem with ⟨j₀, hj₀⟩
    have hQ : Q_i = vals (s j₀) / Real.sqrt (1 + vals (s j₀) ^ 2) := by
      have h1 := congrFun hBn_mul j₀
      simpa [Q_i, Bn, Matrix.mulVec, dotProduct, Matrix.of_apply, hj₀, mul_comm] using h1
    have hpos : 0 < vals i / Real.sqrt (1 + vals i ^ 2) := by
      rw [← hj₀]
      exact div_pos (hs_pos j₀) (Real.sqrt_pos.mpr (by positivity))
    rw [← hj₀, hQ, max_eq_right (by rw [hj₀]; exact hpos.le)]
  · push Not at hi_mem
    have hBnT_det : Bnᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    let col_i : Fin (m + 1) → ℝ := fun k =>
      momentWeight a b (n + 1) k.val i / gridStep a b (n + 1)
    let c : Fin (m + 1) → ℝ := Bnᵀ⁻¹.mulVec col_i
    have hBnT_mul : Bnᵀ.mulVec c = col_i := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bnᵀ (isUnit_iff_ne_zero.mpr hBnT_det),
        Matrix.one_mulVec]
    have hmom_c : ∀ k : Fin (m + 1),
        ∑ j : Fin (m + 1), c j * momentWeight a b (n + 1) k.val (s j) =
          momentWeight a b (n + 1) k.val i := by
      intro k
      have hk := congrFun hBnT_mul k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bn, Matrix.of_apply, col_i]
        at hk
      have hk' : (∑ j : Fin (m + 1), c j * momentWeight a b (n + 1) k.val (s j)) /
          gridStep a b (n + 1) =
          momentWeight a b (n + 1) k.val i / gridStep a b (n + 1) := by
        rw [Finset.sum_div]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans hk
        ring
      exact (div_left_inj₀ hstep_pos.ne').mp hk'
    have hQ_c : Q_i = ∑ j : Fin (m + 1), c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) := by
      have h1 : ∀ j : Fin (m + 1), vals (s j) / Real.sqrt (1 + vals (s j) ^ 2) =
          ∑ k : Fin (m + 1), Bn j k * lam_n k := fun j =>
        (congrFun hBn_mul j).symm
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun hBnT_mul k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Bn, Matrix.of_apply, col_i]
        at hk
      have h_eq : ∑ j : Fin (m + 1), c j * (Bn j k * lam_n k) =
          lam_n k * ∑ j : Fin (m + 1), Bn j k * c j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h_eq]
      dsimp only [Bn, Matrix.of_apply]
      rw [hk]
    let w : ℝ → Fin (n + 1) → ℝ := fun t r =>
      if r = i then vals i + t
      else vals r - ∑ j : Fin (m + 1), if r = s j then t * c j else 0
    have hw_mom : ∀ t : ℝ, ∀ k : Fin (m + 1),
        discreteMomentResidual a b (w t) (μ k) k.val = 0 := by
      intro t k
      have hbase := hmin.1.2 k
      rw [discreteMomentResidual_def] at hbase ⊢
      have hsum_w : (∑ r : Fin (n + 1), w t r * momentWeight a b (n + 1) k.val r) =
          ∑ r : Fin (n + 1), vals r * momentWeight a b (n + 1) k.val r := by
        have hterm : ∀ r : Fin (n + 1), w t r * momentWeight a b (n + 1) k.val r =
            vals r * momentWeight a b (n + 1) k.val r +
              (if r = i then t * momentWeight a b (n + 1) k.val i else 0) -
              ∑ j : Fin (m + 1),
                if r = s j then t * c j * momentWeight a b (n + 1) k.val (s j) else 0 := by
          intro r
          dsimp only [w]
          by_cases hri : r = i
          · subst hri
            have hno_s : ∀ j : Fin (m + 1), ¬ r = s j := fun j h => hi_mem j h.symm
            simp [hno_s]
            ring
          · simp only [hri, ite_false, sub_mul, Finset.sum_mul, add_zero]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hrj
            · subst hrj; ring
            · ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hi_sum :
            (∑ r : Fin (n + 1), if r = i then t * momentWeight a b (n + 1) k.val i else 0) =
            t * momentWeight a b (n + 1) k.val i := by
          simp
        have hs_sum : (∑ r : Fin (n + 1), ∑ j : Fin (m + 1),
            if r = s j then t * c j * momentWeight a b (n + 1) k.val (s j) else 0) =
            t * momentWeight a b (n + 1) k.val i := by
          rw [Finset.sum_comm]
          have h1 : ∀ j : Fin (m + 1), (∑ r : Fin (n + 1),
              if r = s j then t * c j * momentWeight a b (n + 1) k.val (s j) else 0) =
              t * (c j * momentWeight a b (n + 1) k.val (s j)) := by
            intro j
            simp [mul_assoc]
          simp_rw [h1, ← Finset.mul_sum, hmom_c k]
        rw [hi_sum, hs_sum]
        ring
      rw [hsum_w]
      exact hbase
    have hms : ∃ m_s > 0, ∀ j : Fin (m + 1), m_s ≤ vals (s j) := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => vals (s j))
        ⟨0, Finset.mem_univ _⟩
      exact ⟨vals (s j₀), hs_pos j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
    rcases hms with ⟨m_s, hm_s_pos, hm_s⟩
    let M_c : ℝ := ∑ j : Fin (m + 1), |c j| + 1
    have hM_c_pos : 0 < M_c := by positivity
    set t₀ : ℝ := m_s / (2 * M_c)
    have ht₀_pos : 0 < t₀ := by positivity
    have hw_nonneg_pos : ∀ t ∈ Icc 0 t₀, ∀ r : Fin (n + 1), 0 ≤ w t r := by
      intro t ht r
      dsimp only [w]
      by_cases hri : r = i
      · rw [ite_eq_left hri]
        exact add_nonneg (hmin.1.1 i) ht.1
      · rw [ite_eq_right hri]
        by_cases hrs : ∃ j₀ : Fin (m + 1), r = s j₀
        · rcases hrs with ⟨j₀, rfl⟩
          have hsum_j : (∑ j : Fin (m + 1), if s j₀ = s j then t * c j else 0) = t * c j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hjj0
              exact ite_eq_right fun h => hjj0 (hs_mono.injective h.symm)
            · intro h0; exact absurd (Finset.mem_univ j₀) h0
          rw [hsum_j]
          have hc_le : |c j₀| ≤ M_c := by
            have := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ j₀)
            linarith
          have htc : t * c j₀ ≤ m_s / 2 := by
            calc
              t * c j₀ ≤ t * |c j₀| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1
              _ ≤ t₀ * M_c := mul_le_mul ht.2 hc_le (abs_nonneg _) ht₀_pos.le
              _ = m_s / 2 := by dsimp only [t₀]; field_simp [hM_c_pos.ne']
          linarith [hm_s j₀]
        · push Not at hrs
          have hsum_0 : (∑ j : Fin (m + 1), if r = s j then t * c j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => ite_eq_right (hrs j)
          rw [hsum_0, sub_zero]
          exact hmin.1.1 r
    let φ : ℝ → ℝ := fun t => ∑ r : Fin (n + 1), Real.sqrt (1 + w t r ^ 2)
    have hmin_pos : ∀ t ∈ Icc 0 t₀, φ 0 ≤ φ t := by
      intro t ht
      have hfeas : IsDiscreteSPDFullFeasible a b μ (w t) := ⟨hw_nonneg_pos t ht, hw_mom t⟩
      have hle := hmin.2 (w t) hfeas
      have hw0 : w 0 = vals := by
        ext r
        dsimp only [w]
        split_ifs with h <;> simp [h]
      have hle' := (mul_le_mul_iff_right₀ hstep_pos).mp hle
      simpa [φ, hw0] using hle'
    have hderiv_r : ∀ r : Fin (n + 1),
        HasDerivAt (fun t => Real.sqrt (1 + w t r ^ 2))
          (if r = i then vals i / Real.sqrt (1 + vals i ^ 2)
          else -(∑ j : Fin (m + 1), if r = s j then
            c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0)) 0 := by
      intro r
      by_cases hri : r = i
      · subst hri
        rw [ite_eq_left rfl]
        have hw_eq : (fun t => Real.sqrt (1 + w t r ^ 2)) =
            fun t => Real.sqrt (1 + (vals r + t) ^ 2) := by
          ext t; simp [w]
        rw [hw_eq]
        have h1 : HasDerivAt (fun t : ℝ => vals r + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (vals r)
        have hcomp := (hasDerivAt_sqrt_one_add_sq_pt (vals r + 0)).comp 0 h1
        simpa [Function.comp_def] using hcomp
      · rw [ite_eq_right hri]
        by_cases hrs : ∃ j₀ : Fin (m + 1), r = s j₀
        · rcases hrs with ⟨j₀, rfl⟩
          have hsum_d : (∑ j : Fin (m + 1), if s j₀ = s j then
              c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0) =
              c j₀ * (vals (s j₀) / Real.sqrt (1 + vals (s j₀) ^ 2)) := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hjj0
              exact ite_eq_right fun h => hjj0 (hs_mono.injective h.symm)
            · intro h0; exact absurd (Finset.mem_univ j₀) h0
          rw [hsum_d]
          have hw_eq : (fun t => Real.sqrt (1 + w t (s j₀) ^ 2)) =
              fun t => Real.sqrt (1 + (vals (s j₀) - t * c j₀) ^ 2) := by
            ext t
            dsimp only [w]
            rw [ite_eq_right hri]
            have hsum_j : (∑ j : Fin (m + 1), if s j₀ = s j then t * c j else 0) = t * c j₀ := by
              rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hjj0
                exact ite_eq_right fun h => hjj0 (hs_mono.injective h.symm)
              · intro h0; exact absurd (Finset.mem_univ j₀) h0
            rw [hsum_j]
          rw [hw_eq]
          have h1 : HasDerivAt (fun t : ℝ => vals (s j₀) - t * c j₀) (-c j₀) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c j₀)).const_sub (vals (s j₀))
          have hcomp := (hasDerivAt_sqrt_one_add_sq_pt (vals (s j₀) - 0 * c j₀)).comp 0 h1
          simpa [Function.comp_def, mul_comm, neg_mul] using hcomp
        · push Not at hrs
          have hsum_0 : (∑ j : Fin (m + 1), if r = s j then
              c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => ite_eq_right (hrs j)
          rw [hsum_0, neg_zero]
          have hw_eq : (fun t => Real.sqrt (1 + w t r ^ 2)) =
              fun _ => Real.sqrt (1 + vals r ^ 2) := by
            ext t
            dsimp only [w]
            rw [ite_eq_right hri]
            have h0 : (∑ j : Fin (m + 1), if r = s j then t * c j else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => ite_eq_right (hrs j)
            rw [h0, sub_zero]
          rw [hw_eq]
          exact hasDerivAt_const 0 _
    have hderiv_sum : HasDerivAt φ
        (∑ r : Fin (n + 1),
          if r = i then vals i / Real.sqrt (1 + vals i ^ 2)
          else -(∑ j : Fin (m + 1), if r = s j then
            c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0)) 0 :=
      HasDerivAt.fun_sum fun r _ => hderiv_r r
    have hd_val : (∑ r : Fin (n + 1),
        if r = i then vals i / Real.sqrt (1 + vals i ^ 2)
        else -(∑ j : Fin (m + 1), if r = s j then
          c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0)) =
        vals i / Real.sqrt (1 + vals i ^ 2) - Q_i := by
      have hterm : ∀ r : Fin (n + 1),
          (if r = i then vals i / Real.sqrt (1 + vals i ^ 2)
          else -(∑ j : Fin (m + 1), if r = s j then
            c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0)) =
          (if r = i then vals i / Real.sqrt (1 + vals i ^ 2) else 0) -
            (∑ j : Fin (m + 1), if r = s j then
              c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0) := by
        intro r
        by_cases hri : r = i
        · subst hri
          have h0 : (∑ j : Fin (m + 1), if r = s j then
              c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi_mem j h.symm
          simp [h0]
        · simp [hri]
      simp_rw [hterm, Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), Finset.sum_comm]
      have hs_eq : (∑ j : Fin (m + 1), ∑ r : Fin (n + 1), if r = s j then
          c j * (vals (s j) / Real.sqrt (1 + vals (s j) ^ 2)) else 0) = Q_i := by
        rw [hQ_c]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hs_eq]
    rw [hd_val] at hderiv_sum
    have hge_Q : Q_i ≤ vals i / Real.sqrt (1 + vals i ^ 2) := by
      have h0 := hasDerivAt_right_nonneg_of_isMin ht₀_pos hderiv_sum hmin_pos
      linarith
    rcases eq_or_lt_of_le (hmin.1.1 i) with hi0 | hipos
    · have h0_lhs : vals i / Real.sqrt (1 + vals i ^ 2) = 0 := by rw [← hi0, zero_div]
      rw [h0_lhs]
      rw [h0_lhs] at hge_Q
      exact (max_eq_left hge_Q).symm
    · set t₀' : ℝ := min t₀ (vals i / 2)
      have ht₀'_pos : 0 < t₀' := lt_min ht₀_pos (by linarith)
      have hw_nonneg_neg : ∀ t ∈ Icc (-t₀') 0, ∀ r : Fin (n + 1), 0 ≤ w t r := by
        intro t ht r
        dsimp only [w]
        by_cases hri : r = i
        · rw [ite_eq_left hri]
          have : -t ≤ t₀' := by linarith [ht.1]
          have : t₀' ≤ vals i / 2 := min_le_right _ _
          linarith
        · rw [ite_eq_right hri]
          by_cases hrs : ∃ j₀ : Fin (m + 1), r = s j₀
          · rcases hrs with ⟨j₀, rfl⟩
            have hsum_j : (∑ j : Fin (m + 1), if s j₀ = s j then t * c j else 0) = t * c j₀ := by
              rw [Finset.sum_eq_single j₀]
              · simp
              · intro j _ hjj0
                exact ite_eq_right fun h => hjj0 (hs_mono.injective h.symm)
              · intro h0; exact absurd (Finset.mem_univ j₀) h0
            rw [hsum_j]
            have hc_le : |c j₀| ≤ M_c := by
              have := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ j₀)
              linarith
            have htabs : |t| ≤ t₀ := by
              rw [abs_of_nonpos ht.2]
              exact (neg_le.mp ht.1).trans (min_le_left _ _)
            have htc : t * c j₀ ≤ m_s / 2 := by
              calc
                t * c j₀ ≤ |t * c j₀| := le_abs_self _
                _ = |t| * |c j₀| := abs_mul _ _
                _ ≤ t₀ * M_c := mul_le_mul htabs hc_le (abs_nonneg _) ht₀_pos.le
                _ = m_s / 2 := by dsimp only [t₀]; field_simp [hM_c_pos.ne']
            linarith [hm_s j₀]
          · push Not at hrs
            have hsum_0 : (∑ j : Fin (m + 1), if r = s j then t * c j else 0) = 0 :=
              Finset.sum_eq_zero fun j _ => ite_eq_right (hrs j)
            rw [hsum_0, sub_zero]
            exact hmin.1.1 r
      have hmin_neg : ∀ t ∈ Icc (-t₀') 0, φ 0 ≤ φ t := by
        intro t ht
        have hfeas : IsDiscreteSPDFullFeasible a b μ (w t) := ⟨hw_nonneg_neg t ht, hw_mom t⟩
        have hle := hmin.2 (w t) hfeas
        have hw0 : w 0 = vals := by
          ext r
          dsimp only [w]
          split_ifs with h <;> simp [h]
        have hle' := (mul_le_mul_iff_right₀ hstep_pos).mp hle
        simpa [φ, hw0] using hle'
      have hle_Q : vals i / Real.sqrt (1 + vals i ^ 2) ≤ Q_i := by
        have h0 := hasDerivAt_left_nonpos_of_isMin ht₀'_pos hderiv_sum hmin_neg
        linarith
      have heq_Q : vals i / Real.sqrt (1 + vals i ^ 2) = Q_i := le_antisymm hle_Q hge_Q
      have hpos_lhs : 0 < vals i / Real.sqrt (1 + vals i ^ 2) :=
        div_pos hipos (Real.sqrt_pos.mpr (by positivity))
      rw [heq_Q, max_eq_right (by linarith)]


end Papers.arxiv_1508_01146
