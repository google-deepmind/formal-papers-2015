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

public import Papers.arxiv_1501_00793.ClassA8Flow

/-!
# Quasi-Convergence of the Ricci Flow for Class A8 (`U3I2`, Section 9)

This module completes the formalization of Section 9 of Songbo Hou, *"Quasi-convergence of the
Ricci flow on locally homogeneous closed 4-manifolds"* (`arXiv:1501.00793v2`), building on the
Class A8 Ricci flow ODE system and canonical global flow in `ClassA8Flow`:

1. **Uniqueness on `[0, ∞)` (Section 9.1)**:
   Any positive solution of the Class A8 Ricci flow ODEs on `[0, ∞)` agrees with
   `ricciFlowWeightsA8` (`eq_ricciFlowWeightsA8_of_ode`).
2. **Lemma 9.1 (`[g]_α`, Section 9.1)**:
   In a common diagonalizing frame, `[g]_α` is the 2-parameter family characterized by
   `λ̄₂ λ̄₃ λ̄₄² = λ₂ λ₃ λ₄²` and `λ̄₁ λ̄₄ (λ̄₂ + λ̄₃) = λ₁ λ₄ (λ₂ + λ₃)`
   (`lemma_9_1_sameFrame_iff`).
3. **Theorem 9.1 (`[g]`, Section 9.2)**:
   Across two diagonalizing frames `Y = Λ X`, `Y' = Λ' X` with transition `A = Λ Λ'⁻¹`, the
   10-term Frobenius norm expansion forces `a = a₃ - a₃' = 0` and `b = a₁ - a₁' = 0`, proving
   `[g]` is a 2-parameter family (`theorem_9_1_twoFrames_iff`).

## Main declarations

* `Papers.«arxiv-1501.00793».eq_ricciFlowWeightsA8_of_ode`,
  `Papers.«arxiv-1501.00793».matLambdaA8`,
  `Papers.«arxiv-1501.00793».matA8Transition`,
  `Papers.«arxiv-1501.00793».matLambdaA8_mul_inv_eq`,
  `Papers.«arxiv-1501.00793».frameTransform_matLambdaA8_bracket`,
  `Papers.«arxiv-1501.00793».lieBilinDiffNormSq_a8_twoFrames`,
  `Papers.«arxiv-1501.00793».theorem_9_1_twoFrames_iff`,
  `Papers.«arxiv-1501.00793».lemma_9_1_sameFrame_iff`

## Source correspondence

* `main.tex`, Section 9 (lines 881–980): Class A8 (`U3I2`).

## Formalization Notes

None in Section 9.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace Papers.arxiv_1501_00793

section ClassA8

/-- Uniqueness on `[0, ∞)`: any positive solution `(A, B, C, D)` of the Class A8 Ricci flow ODEs
on `[0, ∞)` with initial values `(λ₁, λ₂, λ₃, λ₄)` agrees on `[0, ∞)` with
`ricciFlowWeightsA8`. -/
theorem eq_ricciFlowWeightsA8_of_ode {lam1 lam2 lam3 lam4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    {A B C D : ℝ → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), 0 < A t ∧ 0 < B t ∧ 0 < C t ∧ 0 < D t)
    (h0 : A 0 = lam1 ∧ B 0 = lam2 ∧ C 0 = lam3 ∧ D 0 = lam4)
    (hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt A (C t / B t + B t / C t - 2) t ∧
      HasDerivAt B (-(B t) ^ 2 / (A t * C t) + C t / A t + D t / C t) t ∧
      HasDerivAt C (-(C t) ^ 2 / (A t * B t) + B t / A t + D t / B t) t ∧
      HasDerivAt D (-(D t) ^ 2 / (B t * C t)) t) :
    ∀ t ∈ Ici (0 : ℝ),
      (A t, B t, C t, D t) = ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t := by
  set K : ℝ := lam2 * lam3 * lam4 ^ 2
  set β : ℝ := 3 * lam4 / (lam2 * lam3)
  set k4 : ℝ := lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3)
  have hK : 0 < K := by positivity
  have hβ : 0 < β := by positivity
  have hk4 : 0 < k4 := div_pos (mul_pos h1 (add_pos h2 h3)) (Real.sqrt_pos.mpr (mul_pos h2 h3))
  have hBCD2 : ∀ t ∈ Ici (0 : ℝ), B t * C t * (D t) ^ 2 = K := fun t ht ↦ by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ B s * C s * (D s) ^ 2)
      (fun s hs ↦ by
        obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs.1
        obtain ⟨_, hBd, hCd, hDd⟩ := hode s hs.1
        refine ((hBd.fun_mul hCd).fun_mul (hDd.fun_pow 2)).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [hAs.ne', hBs.ne', hCs.ne']; ring) ht
    simpa [h0.2.1, h0.2.2.1, h0.2.2.2, K] using hc
  have hADBC : ∀ t ∈ Ici (0 : ℝ), A t * D t * (B t + C t) = lam1 * lam4 * (lam2 + lam3) :=
    fun t ht ↦ by
      have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ A s * D s * (B s + C s))
        (fun s hs ↦ by
          obtain ⟨hAs, hBs, hCs, _⟩ := hpos s hs.1
          obtain ⟨hAd, hBd, hCd, hDd⟩ := hode s hs.1
          refine ((hAd.fun_mul hDd).fun_mul (hBd.fun_add hCd)).congr_deriv ?_
          field_simp [hAs.ne', hBs.ne', hCs.ne']; ring) ht
      simpa [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] using hc
  have hD_eq : ∀ t ∈ Ici (0 : ℝ), D t = lam4 * (1 + β * t) ^ (-(1 / 3 : ℝ)) := fun t ht ↦ by
    have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ (D s)⁻¹ ^ 3 - (3 / K) * s)
      (fun s hs ↦ by
        obtain ⟨_, hBs, hCs, hDs⟩ := hpos s hs.1
        obtain ⟨_, _, _, hDd⟩ := hode s hs.1
        refine (((hDd.inv hDs.ne').fun_pow 3).sub ((hasDerivAt_id s).const_mul (3 / K))).congr_deriv
          ?_
        have hbcd := hBCD2 s hs.1
        simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.inv_apply]
        field_simp [hBs.ne', hCs.ne', hDs.ne', hK.ne']
        dsimp only [K] at hbcd ⊢; linear_combination -3 * hbcd) ht
    have hlin : 0 < 1 + β * t := by have : 0 ≤ t := ht; positivity
    have hD_inv_cube : (D t)⁻¹ ^ 3 = (lam4⁻¹ * (1 + β * t) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 + β * t) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hlin.le, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
      have h0' : (D 0)⁻¹ ^ 3 - (3 / K) * 0 = lam4⁻¹ ^ 3 := by simp [h0.2.2.2]
      rw [h0'] at hc
      have h3K : 3 / K = lam4⁻¹ ^ 3 * β := by
        dsimp only [K, β]; field_simp [h2.ne', h3.ne', h4.ne']
      linear_combination hc + t * h3K
    have hxy := (pow_left_inj₀ (inv_pos.mpr (hpos t ht).2.2.2).le
      (mul_pos (inv_pos.mpr h4) (Real.rpow_pos_of_pos hlin _)).le
      (by decide : 3 ≠ 0)).mp hD_inv_cube
    exact inv_inj.mp (by rw [Real.rpow_neg hlin.le, mul_inv, inv_inv]; exact hxy)
  have hmem : ∀ {s : ℝ},
      s ∈ Ici (0 : ℝ) → s ∈ Ioi (-ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4) :=
    fun hs ↦ lt_of_lt_of_le (neg_lt_zero.mpr (ricciFlowHorizonA8_pos h1 h2 h3 h4)) hs
  let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  have h0_w := ricciFlowWeightsA8_init h1 h2 h3 h4
  obtain ⟨hA_eq1, hR_d1⟩ := a8_ratio_ode_of_cons hk4 rfl rfl h1 h2 h3 h4 hpos hode hBCD2 hADBC
  obtain ⟨hA_eq2, hR_d2⟩ := a8_ratio_ode_of_cons hk4 rfl rfl h1 h2 h3 h4
    (fun _ hs ↦ ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs))
    (fun _ hs ↦ ricciFlowWeightsA8_ode h1 h2 h3 h4 (hmem hs))
    (fun _ hs ↦ (ricciFlowWeightsA8_cons h1 h2 h3 h4 (hmem hs)).2.1)
    (fun _ hs ↦ (ricciFlowWeightsA8_cons h1 h2 h3 h4 (hmem hs)).2.2)
  intro t ht
  have hw_pos := ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem ht)
  have hDt_eq : D t = (w t).2.2.2 := by
    rw [hD_eq t ht, (ricciFlowWeightsA8_cons h1 h2 h3 h4 (hmem ht)).1]
  have hRt_eq : B t / C t = (w t).2.1 / (w t).2.2.1 := by
    have h_unique_lt : ∀ {R₁ R₂ : ℝ → ℝ}, (∀ s ∈ Icc 0 t, 0 < R₁ s) →
        (∀ s ∈ Icc 0 t, 0 < R₂ s) → R₁ 0 = R₂ 0 → R₁ 0 < 1 →
        (∀ s ∈ Icc 0 t,
          HasDerivAt R₁ (2 * (1 - (R₁ s) ^ 2) * (R₁ s + 1) / (k4 * Real.sqrt (R₁ s))) s) →
        (∀ s ∈ Icc 0 t,
          HasDerivAt R₂ (2 * (1 - (R₂ s) ^ 2) * (R₂ s + 1) / (k4 * Real.sqrt (R₂ s))) s) →
        R₁ t = R₂ t := by
      intro R₁ R₂ hRp1 hRp2 h0eq hlt hd1 hd2
      have hR1_in : ∀ s ∈ Icc 0 t, R₁ s ∈ Ioo 0 1 := fun s hs ↦
        ⟨hRp1 s hs, a8_ratio_stays_lt_one hk4 ht hRp1 hlt hd1 s hs⟩
      have hR2_in : ∀ s ∈ Icc 0 t, R₂ s ∈ Ioo 0 1 := fun s hs ↦
        ⟨hRp2 s hs, a8_ratio_stays_lt_one hk4 ht hRp2 (h0eq ▸ hlt) hd2 s hs⟩
      set g : ℝ → ℝ := fun r ↦ 2 * (1 - r ^ 2) * (r + 1) / (k4 * Real.sqrt r)
      have hg_smooth : ContDiffOn ℝ ∞ g (Ioo 0 1) :=
        ((contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).mul
          (contDiff_id.add contDiff_const)).contDiffOn.div
          (contDiffOn_const.mul (contDiffOn_id.sqrt fun _ (hr : _ ∈ Ioo (0 : ℝ) 1) ↦ hr.1.ne'))
          fun _ hr ↦ mul_ne_zero hk4.ne' (Real.sqrt_pos.mpr hr.1).ne'
      have hg_pos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < g r := fun r hr ↦ by
        have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        exact div_pos (mul_pos (mul_pos two_pos h1r) (by linarith [hr.1]))
          (mul_pos hk4 (Real.sqrt_pos.mpr hr.1))
      let F : ℝ → ℝ := fun u ↦ ∫ s in (R₁ 0)..u, (g s)⁻¹
      have hu₀ : R₁ 0 ∈ Ioo (0 : ℝ) 1 := ⟨hRp1 0 ⟨le_rfl, ht⟩, hlt⟩
      have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (g u)⁻¹ u := fun u hu ↦ by
        have hcont : ContinuousOn (fun s ↦ (g s)⁻¹) (Ioo 0 1) :=
          hg_smooth.continuousOn.inv₀ fun s hs ↦ (hg_pos s hs).ne'
        exact (intervalIntegral.integral_hasStrictDerivAt_right
          ((hcont.mono ((convex_Ioo 0 1).ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable)
          ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hu, hcont.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
          (hcont.continuousAt (isOpen_Ioo.mem_nhds hu))).hasDerivAt
      have hF_strict : StrictMonoOn F (Ioo 0 1) :=
        strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
          (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ by
            rw [(hF_deriv u (interior_subset hu)).deriv]
            exact inv_pos.mpr (hg_pos u (interior_subset hu))
      have hF_of : ∀ {R' : ℝ → ℝ}, (∀ s ∈ Icc 0 t, R' s ∈ Ioo 0 1) → R' 0 = R₁ 0 →
          (∀ s ∈ Icc 0 t, HasDerivAt R' (g (R' s)) s) → F (R' t) = t :=
        fun {R'} hRin hR'0 hR'd ↦ by
          have hc := eq_of_hasDerivAt_zero_Icc (t₁ := t) (f := fun s ↦ F (R' s) - s) (fun s hs ↦
            (((hF_deriv (R' s) (hRin s hs)).comp s (hR'd s hs)).sub
              (hasDerivAt_id s)).congr_deriv
              (by rw [inv_mul_cancel₀ (hg_pos (R' s) (hRin s hs)).ne', sub_self])) ht
          dsimp only [F] at hc
          rw [hR'0, intervalIntegral.integral_same, sub_zero, sub_eq_zero] at hc; exact hc
      exact hF_strict.injOn (hR1_in t ⟨ht, le_rfl⟩) (hR2_in t ⟨ht, le_rfl⟩)
        ((hF_of hR1_in rfl hd1).trans (hF_of hR2_in h0eq.symm hd2).symm)
    have hR0_eq : B 0 / C 0 = (w 0).2.1 / (w 0).2.2.1 := by
      rw [h0.2.1, h0.2.2.1, h0_w.2.1, h0_w.2.2.1]
    rcases lt_trichotomy lam2 lam3 with hlt | heq | hgt
    · exact h_unique_lt (fun s hs ↦ div_pos (hpos s hs.1).2.1 (hpos s hs.1).2.2.1)
        (fun s hs ↦ div_pos (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.1
          (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.2.1)
        hR0_eq (by rw [h0.2.1, h0.2.2.1, div_lt_one h3]; exact hlt)
        (fun s hs ↦ hR_d1 s hs.1) (fun s hs ↦ hR_d2 s hs.1)
    · have h_eq_one : ∀ {R' : ℝ → ℝ}, (∀ s ∈ Icc 0 t, 0 < R' s) → R' 0 = 1 →
          (∀ s ∈ Icc 0 t,
            HasDerivAt R' (2 * (1 - (R' s) ^ 2) * (R' s + 1) / (k4 * Real.sqrt (R' s))) s) →
          R' t = 1 := fun {R'} hRp hR'0 hR'd ↦ by
        let ψ : ℝ → ℝ := fun s ↦ (R' s - 1) ^ 2
        have hψ_deriv : ∀ s ∈ Icc 0 t,
            HasDerivAt ψ (-4 * (R' s - 1) ^ 2 * (R' s + 1) ^ 2 / (k4 * Real.sqrt (R' s))) s :=
          fun s hs ↦ by
            refine ((hR'd s hs).sub_const 1 |>.pow 2).congr_deriv ?_
            have hden : k4 * Real.sqrt (R' s) ≠ 0 :=
              mul_ne_zero hk4.ne' (Real.sqrt_pos.mpr (hRp s hs)).ne'
            field_simp [hden]; ring
        have hψ_anti : AntitoneOn ψ (Icc 0 t) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
            (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
            (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            fun s hs ↦ by
              have hs' := interior_subset hs
              rw [(hψ_deriv s hs').deriv]
              have hden : 0 < k4 * Real.sqrt (R' s) :=
                mul_pos hk4 (Real.sqrt_pos.mpr (hRp s hs'))
              have hnum : -4 * (R' s - 1) ^ 2 * (R' s + 1) ^ 2 ≤ 0 := by
                nlinarith [sq_nonneg ((R' s - 1) * (R' s + 1))]
              exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
        have hle0 : ψ t ≤ 0 := by
          have hle := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
          dsimp only [ψ] at hle; rwa [hR'0, sub_self, zero_pow (by decide : 2 ≠ 0)] at hle
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
      have h1' := h_eq_one (fun s hs ↦ div_pos (hpos s hs.1).2.1 (hpos s hs.1).2.2.1)
        (by rw [h0.2.1, h0.2.2.1, heq, div_self h3.ne']) (fun s hs ↦ hR_d1 s hs.1)
      have h2' := h_eq_one
        (fun s hs ↦ div_pos (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.1
          (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.2.1)
        (by rw [h0_w.2.1, h0_w.2.2.1, heq, div_self h3.ne']) (fun s hs ↦ hR_d2 s hs.1)
      exact h1'.trans h2'.symm
    · have hinv_ode : ∀ {R' : ℝ → ℝ}, (∀ s ∈ Icc 0 t, 0 < R' s) →
          (∀ s ∈ Icc 0 t,
            HasDerivAt R' (2 * (1 - (R' s) ^ 2) * (R' s + 1) / (k4 * Real.sqrt (R' s))) s) →
          ∀ s ∈ Icc 0 t, HasDerivAt (fun x ↦ (R' x)⁻¹)
            (2 * (1 - ((R' s)⁻¹) ^ 2) * ((R' s)⁻¹ + 1) / (k4 * Real.sqrt ((R' s)⁻¹))) s :=
        fun {R'} hRp hRd s hs ↦ by
          have hr := hRp s hs; have hsr := Real.sqrt_pos.mpr hr
          refine ((hRd s hs).inv hr.ne').congr_deriv ?_
          rw [Real.sqrt_inv (R' s)]; field_simp [hk4.ne', hr.ne', hsr.ne']
          rw [Real.sq_sqrt hr.le]; ring
      have hinv_eq := h_unique_lt
        (fun s hs ↦ inv_pos.mpr (div_pos (hpos s hs.1).2.1 (hpos s hs.1).2.2.1))
        (fun s hs ↦ inv_pos.mpr (div_pos (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.1
          (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.2.1))
        (congr_arg Inv.inv hR0_eq)
        (inv_lt_one_of_one_lt₀ (by rw [h0.2.1, h0.2.2.1, one_lt_div h3]; exact hgt))
        (hinv_ode (fun s hs ↦ div_pos (hpos s hs.1).2.1 (hpos s hs.1).2.2.1)
          fun s hs ↦ hR_d1 s hs.1)
        (hinv_ode (fun s hs ↦ div_pos (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.1
          (ricciFlowWeightsA8_pos h1 h2 h3 h4 (hmem hs.1)).2.2.1)
          fun s hs ↦ hR_d2 s hs.1)
      exact inv_inj.mp hinv_eq
  have hAt_eq : A t = (w t).1 := by
    rw [hA_eq1 t ht, hA_eq2 t ht, hRt_eq]
  have hBt_sq : B t ^ 2 = (w t).2.1 ^ 2 := by
    have hK1 := hBCD2 t ht; have hK2 := (ricciFlowWeightsA8_cons h1 h2 h3 h4 (hmem ht)).2.1
    rw [hDt_eq] at hK1
    have hBC_prod : B t * C t = (w t).2.1 * (w t).2.2.1 :=
      mul_right_cancel₀ (pow_ne_zero 2 hw_pos.2.2.2.ne') (by linear_combination hK1 - hK2)
    dsimp only [w] at hBC_prod hRt_eq ⊢
    calc B t ^ 2 = B t * C t * (B t / C t) := by
          field_simp [(hpos t ht).2.2.1.ne']
      _ = (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 *
          (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1 *
          ((ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 /
          (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.2.1) := by
          rw [hBC_prod, hRt_eq]
      _ = (ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t).2.1 ^ 2 := by
          field_simp [hw_pos.2.2.1.ne']
  have hBt_eq : B t = (w t).2.1 :=
    (pow_left_inj₀ (hpos t ht).2.1.le hw_pos.2.1.le (by decide : 2 ≠ 0)).mp hBt_sq
  have hCt_eq : C t = (w t).2.2.1 := by
    rw [hBt_eq] at hRt_eq
    exact mul_left_cancel₀ hw_pos.2.1.ne'
      ((div_eq_div_iff (hpos t ht).2.2.1.ne' hw_pos.2.2.1.ne').mp hRt_eq).symm
  exact Prod.ext hAt_eq (Prod.ext hBt_eq (Prod.ext hCt_eq hDt_eq))

private theorem a8_asymptotics_iff {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
    let wBar := ricciFlowWeightsA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
    (Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2) ∧
    (Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) ↔
      lamBar1 * (lamBar2 + lamBar3) / Real.sqrt (lamBar2 * lamBar3) =
        lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3)) ∧
    (lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 →
      Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1)) ∧
    (lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 →
      (lamBar1 * (lamBar2 + lamBar3) / Real.sqrt (lamBar2 * lamBar3) =
        lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3) ↔
      lamBar1 * lamBar4 * (lamBar2 + lamBar3) = lam1 * lam4 * (lam2 + lam3))) ∧
    Tendsto (fun t ↦ (w t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ (wBar t).2.1 / (w t).1) atTop atTop ∧
    Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).1) atTop atTop := by
  intro w wBar
  let δ := ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let δBar := ricciFlowHorizonA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  set β : ℝ := 3 * lam4 / (lam2 * lam3); set βBar : ℝ := 3 * lamBar4 / (lamBar2 * lamBar3)
  have hβ : 0 < β := by positivity
  have hβBar : 0 < βBar := by positivity
  have hA_lim := ricciFlowWeightsA8_A_lim h1 h2 h3 h4
  have hABar_lim := ricciFlowWeightsA8_A_lim hb1 hb2 hb3 hb4
  have hBC_lim := ricciFlowWeightsA8_BC_lim h1 h2 h3 h4
  have hBCBar_lim := ricciFlowWeightsA8_BC_lim hb1 hb2 hb3 hb4
  have hD_lim_of : ∀ {l1 l2 l3 l4 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
      (hl4 : 0 < l4),
      Tendsto (fun t ↦ (ricciFlowWeightsA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.2.2) atTop (𝓝 0) :=
    fun {l1 l2 l3 l4} hl1 hl2 hl3 hl4 ↦ by
      have h0 := (tendsto_linear_rpow_nhds_zero (α := 1) (by positivity : 0 < 3 * l4 / (l2 * l3))
        (by norm_num : -(1 / 3 : ℝ) < 0)).const_mul l4
      rw [mul_zero] at h0
      exact h0.congr'
        ((eventually_gt_atTop (-ricciFlowHorizonA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4)).mono
          fun t ht ↦ (ricciFlowWeightsA8_cons hl1 hl2 hl3 hl4 ht).1.symm)
  have hD_lim : Tendsto (fun t ↦ (w t).2.2.2) atTop (𝓝 0) := hD_lim_of h1 h2 h3 h4
  have hDBar_lim : Tendsto (fun t ↦ (wBar t).2.2.2) atTop (𝓝 0) := hD_lim_of hb1 hb2 hb3 hb4
  set L_D : ℝ := (lamBar4 / lam4) * (βBar / β) ^ (-(1 / 3 : ℝ))
  have hLD_pos : 0 < L_D := mul_pos (div_pos hb4 h4) (Real.rpow_pos_of_pos (div_pos hβBar hβ) _)
  have hDBar_div_D : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 L_D) := by
    have hq := (tendsto_linear_rpow_ratio (α₁ := 1) (α₂ := 1) (p := -(1 / 3 : ℝ))
      hβBar hβ).const_mul (lamBar4 / lam4)
    refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
    dsimp only
    rw [(ricciFlowWeightsA8_cons h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)).1,
      (ricciFlowWeightsA8_cons hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)).1]; ring
  have hDBar_iff : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := by
    have hcube : L_D ^ 3 = (lamBar2 * lamBar3 * lamBar4 ^ 2) / (lam2 * lam3 * lam4 ^ 2) := by
      dsimp only [L_D]
      rw [mul_pow, ← Real.rpow_natCast ((βBar / β) ^ (-(1 / 3 : ℝ))) 3,
        ← Real.rpow_mul (div_pos hβBar hβ).le, show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, inv_div]
      dsimp only [β, βBar]; field_simp [h2.ne', h3.ne', h4.ne', hb2.ne', hb3.ne', hb4.ne']
    have hLD_iff : L_D = 1 ↔ lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := by
      rw [← pow_left_inj₀ hLD_pos.le zero_le_one (by decide : 3 ≠ 0), one_pow, hcube,
        div_eq_one_iff_eq (by positivity)]
    rw [← hLD_iff]
    exact ⟨fun h1eq ↦ tendsto_nhds_unique hDBar_div_D h1eq, fun h1eq ↦ h1eq ▸ hDBar_div_D⟩
  set L1 : ℝ := lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3))
  set L2 : ℝ := lamBar1 * (lamBar2 + lamBar3) / (2 * Real.sqrt (lamBar2 * lamBar3))
  have hL1_pos : 0 < L1 := by positivity
  have hABar_div_A : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 (L2 / L1)) :=
    hABar_lim.div hA_lim hL1_pos.ne'
  have hABar_iff : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) ↔
      lamBar1 * (lamBar2 + lamBar3) / Real.sqrt (lamBar2 * lamBar3) =
        lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3) := by
    have hL_iff : L2 / L1 = 1 ↔
        lamBar1 * (lamBar2 + lamBar3) / Real.sqrt (lamBar2 * lamBar3) =
          lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3) := by
      rw [div_eq_one_iff_eq hL1_pos.ne']; dsimp only [L1, L2]
      constructor <;> intro h <;> field_simp [Real.sqrt_pos.mpr (mul_pos h2 h3) |>.ne',
        Real.sqrt_pos.mpr (mul_pos hb2 hb3) |>.ne'] at h ⊢ <;> linarith
    rw [← hL_iff]
    exact ⟨fun h1eq ↦ tendsto_nhds_unique hABar_div_A h1eq, fun h1eq ↦ h1eq ▸ hABar_div_A⟩
  have hBC_when_K : lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 →
      Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1) := by
    intro hKeq
    have hD1 := hDBar_iff.mpr hKeq
    have hB2_lim : Tendsto (fun t ↦ ((wBar t).2.1 / (w t).2.1) ^ 2) atTop (𝓝 1) := by
      have hq := (((tendsto_const_nhds (x := (1 : ℝ))).div (hD1.pow 2) (by norm_num)).mul
        (hBCBar_lim.div hBC_lim one_ne_zero))
      norm_num at hq
      refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
      have ht1 := lt_of_le_of_lt (le_max_left _ _) ht
      have ht2 := lt_of_le_of_lt (le_max_right _ _) ht
      obtain ⟨_, hB, hC, hD⟩ := ricciFlowWeightsA8_pos h1 h2 h3 h4 ht1
      obtain ⟨_, hBb, hCb, hDb⟩ := ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 ht2
      have hK1 := (ricciFlowWeightsA8_cons h1 h2 h3 h4 ht1).2.1
      have hK2 := (ricciFlowWeightsA8_cons hb1 hb2 hb3 hb4 ht2).2.1
      dsimp only [w, wBar]
      have hprod := hK1.trans (hKeq.symm.trans hK2.symm)
      field_simp [hB.ne', hC.ne', hD.ne', hBb.ne', hCb.ne', hDb.ne']
      linear_combination hprod
    have hB_lim : Tendsto (fun t ↦ (wBar t).2.1 / (w t).2.1) atTop (𝓝 1) := by
      simpa using hB2_lim.sqrt.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦
        Real.sqrt_sq (div_pos
          (ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)).2.1
          (ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)).2.1).le)
    have hC_lim : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).2.2.1) atTop (𝓝 1) := by
      have hq := hB_lim.mul (hBC_lim.div hBCBar_lim one_ne_zero); norm_num at hq
      refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
      obtain ⟨_, hB, hC, _⟩ :=
        ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)
      obtain ⟨_, hBb, hCb, _⟩ :=
        ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)
      dsimp only [w, wBar]
      field_simp [hB.ne', hC.ne', hBb.ne', hCb.ne']
    exact ⟨hB_lim, hC_lim⟩
  have hA_inv_iff : (lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2) →
      (lamBar1 * (lamBar2 + lamBar3) / Real.sqrt (lamBar2 * lamBar3) =
        lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3) ↔
      lamBar1 * lamBar4 * (lamBar2 + lamBar3) = lam1 * lam4 * (lam2 + lam3)) := by
    intro hKeq
    have hK_sq : Real.sqrt (lamBar2 * lamBar3 * lamBar4 ^ 2) =
        Real.sqrt (lam2 * lam3 * lam4 ^ 2) := by rw [hKeq]
    rw [Real.sqrt_mul (mul_pos hb2 hb3).le, Real.sqrt_sq hb4.le,
      Real.sqrt_mul (mul_pos h2 h3).le, Real.sqrt_sq h4.le] at hK_sq
    have hs1 : 0 < Real.sqrt (lam2 * lam3) := Real.sqrt_pos.mpr (mul_pos h2 h3)
    have hs2 : 0 < Real.sqrt (lamBar2 * lamBar3) := Real.sqrt_pos.mpr (mul_pos hb2 hb3)
    constructor <;> intro h
    · rw [div_eq_div_iff hs2.ne' hs1.ne'] at h
      have hmul : lamBar1 * lamBar4 * (lamBar2 + lamBar3) * (Real.sqrt (lam2 * lam3) * lam4) =
          lam1 * lam4 * (lam2 + lam3) * (Real.sqrt (lamBar2 * lamBar3) * lamBar4) := by
        linear_combination (lam4 * lamBar4) * h
      rw [hK_sq] at hmul; exact mul_right_cancel₀ (mul_ne_zero hs1.ne' h4.ne') hmul
    · rw [div_eq_div_iff hs2.ne' hs1.ne']
      have hmul : lamBar1 * (lamBar2 + lamBar3) * Real.sqrt (lam2 * lam3) * (lam4 * lamBar4) =
          lam1 * (lam2 + lam3) * Real.sqrt (lamBar2 * lamBar3) * (lam4 * lamBar4) := by
        calc lamBar1 * (lamBar2 + lamBar3) * Real.sqrt (lam2 * lam3) * (lam4 * lamBar4)
            = lamBar1 * lamBar4 * (lamBar2 + lamBar3) * (Real.sqrt (lam2 * lam3) * lam4) := by ring
          _ = lam1 * lam4 * (lam2 + lam3) * (Real.sqrt (lamBar2 * lamBar3) * lamBar4) := by
              rw [h, hK_sq]
          _ = lam1 * (lam2 + lam3) * Real.sqrt (lamBar2 * lamBar3) * (lam4 * lamBar4) := by ring
      exact mul_right_cancel₀ (mul_ne_zero h4.ne' hb4.ne') hmul
  have hBD_lim_of : ∀ {l1 l2 l3 l4 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) (hl3 : 0 < l3)
      (hl4 : 0 < l4),
      Tendsto (fun t ↦ (ricciFlowWeightsA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.1 *
        (ricciFlowWeightsA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.2.2)
        atTop (𝓝 (Real.sqrt (l2 * l3 * l4 ^ 2))) := fun {l1 l2 l3 l4} hl1 hl2 hl3 hl4 ↦ by
    have hsq : Tendsto (fun t ↦
        ((ricciFlowWeightsA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.1 *
          (ricciFlowWeightsA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4 t).2.2.2) ^ 2)
        atTop (𝓝 (l2 * l3 * l4 ^ 2)) := by
      simpa using ((tendsto_const_nhds (x := l2 * l3 * l4 ^ 2)).mul
        (ricciFlowWeightsA8_BC_lim hl1 hl2 hl3 hl4)).congr'
        ((eventually_gt_atTop (-ricciFlowHorizonA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4)).mono
          fun t ht ↦ by
            obtain ⟨_, _, hC, _⟩ := ricciFlowWeightsA8_pos hl1 hl2 hl3 hl4 ht
            rw [← (ricciFlowWeightsA8_cons hl1 hl2 hl3 hl4 ht).2.1]; field_simp [hC.ne'])
    simpa using hsq.sqrt.congr'
      ((eventually_gt_atTop (-ricciFlowHorizonA8 l1 l2 l3 l4 hl1 hl2 hl3 hl4)).mono fun t ht ↦
        Real.sqrt_sq (mul_pos (ricciFlowWeightsA8_pos hl1 hl2 hl3 hl4 ht).2.1
          (ricciFlowWeightsA8_pos hl1 hl2 hl3 hl4 ht).2.2.2).le)
  have hBD_lim := hBD_lim_of h1 h2 h3 h4
  have hBBarD_lim := hBD_lim_of hb1 hb2 hb3 hb4
  have hDBar_div_A : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).1) atTop (𝓝 0) := by
    have hq := hDBar_lim.div hA_lim hL1_pos.ne'
    rw [zero_div] at hq
    exact hq
  have hK_pos : 0 < Real.sqrt (lam2 * lam3 * lam4 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hDBar_div_B : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.1) atTop (𝓝 0) := by
    simpa using (hDBar_div_D.mul ((hD_lim.pow 2).div hBD_lim hK_pos.ne')).congr'
      ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ by
        obtain ⟨_, hB, _, hD⟩ :=
          ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)
        dsimp only [w, wBar]; simp only [Pi.div_apply]
        field_simp [hB.ne', hD.ne'])
  have hDBar_div_C : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.1) atTop (𝓝 0) := by
    simpa using (hDBar_div_B.mul hBC_lim).congr'
      ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ by
        obtain ⟨_, hB, hC, _⟩ :=
          ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)
        dsimp only [w, wBar]; field_simp [hB.ne', hC.ne'])
  have hKb_pos : 0 < Real.sqrt (lamBar2 * lamBar3 * lamBar4 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hBBar_div_A : Tendsto (fun t ↦ (wBar t).2.1 / (w t).1) atTop atTop := by
    have hden_lim : Tendsto (fun t ↦ (wBar t).2.2.2 * (w t).1) atTop (𝓝 0) := by
      simpa using hDBar_lim.mul hA_lim
    have hden_pos : ∀ᶠ t in atTop, 0 < (wBar t).2.2.2 * (w t).1 :=
      (eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ mul_pos
        (ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)).2.2.2
        (ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)).1
    have hq := hBBarD_lim.pos_mul_atTop hKb_pos (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim hden_pos))
    refine hq.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
    obtain ⟨hA, _, _, _⟩ :=
      ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)
    obtain ⟨_, _, _, hDb⟩ :=
      ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)
    dsimp only [w, wBar, Function.comp_apply]
    field_simp [hA.ne', hDb.ne']
  have hCBar_div_A : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).1) atTop atTop := by
    have hq1 : Tendsto (fun t ↦ (wBar t).2.2.1 / (wBar t).2.1) atTop (𝓝 1) := by
      simpa only [inv_one] using (hBCBar_lim.inv₀ one_ne_zero).congr fun t ↦ inv_div _ _
    have hq2 := hq1.pos_mul_atTop zero_lt_one hBBar_div_A
    refine hq2.congr' ((eventually_gt_atTop (max (-δ) (-δBar))).mono fun t ht ↦ ?_)
    obtain ⟨hA, _, _, _⟩ :=
      ricciFlowWeightsA8_pos h1 h2 h3 h4 (lt_of_le_of_lt (le_max_left _ _) ht)
    obtain ⟨_, hBb, hCb, _⟩ :=
      ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 (lt_of_le_of_lt (le_max_right _ _) ht)
    dsimp only [w, wBar]; field_simp [hA.ne', hBb.ne', hCb.ne']
  exact ⟨hDBar_iff, hABar_iff, hBC_when_K, hA_inv_iff, hD_lim, hDBar_lim,
    hDBar_div_A, hDBar_div_B, hDBar_div_C, hBBar_div_A, hCBar_div_A⟩

private lemma quasiConvergesTo_a8_iff_tendsto
    (α β : Module.Basis (Fin 4) ℝ (GroupLieAlgebra I4Heis GroupA8))
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4)
    (S : ℝ → ℝ)
    (hS_nn : ∀ t ∈ Ioi (-ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4), 0 ≤ S t)
    (hS : ∀ t,
      let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4 t
      let wBar := ricciFlowWeightsA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t
      ∀ hb : IsInnerProductForm (diagBasisBilin α ![w.1, w.2.1, w.2.2.1, w.2.2.2]),
      lieBilinDiffNormSq (diagBasisBilin β ![wBar.1, wBar.2.1, wBar.2.2.1, wBar.2.2.2])
        (diagBasisBilin α ![w.1, w.2.1, w.2.2.1, w.2.2.2]) hb = S t) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA8 β lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA8 α lam1 lam2 lam3 lam4 h1 h2 h3 h4) ↔
      Tendsto S atTop (𝓝 0) := by
  let δ := ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let δBar := ricciFlowHorizonA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let wBar := ricciFlowWeightsA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  let d := min δ δBar
  have hd : 0 < d := lt_min (ricciFlowHorizonA8_pos h1 h2 h3 h4)
    (ricciFlowHorizonA8_pos hb1 hb2 hb3 hb4)
  have hsub1 : Ioi (-d) ⊆ Ioi (-δ) := Ioi_subset_Ioi (neg_le_neg (min_le_left _ _))
  have hsub2 : Ioi (-d) ⊆ Ioi (-δBar) := Ioi_subset_Ioi (neg_le_neg (min_le_right _ _))
  have hp1 : ∀ t ∈ Ioi (-d), 0 < (w t).1 ∧ 0 < (w t).2.1 ∧
      0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    fun t ht ↦ ricciFlowWeightsA8_pos h1 h2 h3 h4 (hsub1 ht)
  have hp2 : ∀ t ∈ Ioi (-d), 0 < (wBar t).1 ∧ 0 < (wBar t).2.1 ∧
      0 < (wBar t).2.2.1 ∧ 0 < (wBar t).2.2.2 :=
    fun t ht ↦ ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 (hsub2 ht)
  have hc1 : ∀ᶠ t in atTop,
      ricciFlowMetricA8 β lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4 t =
      diagLieMetricFamilyOnFour β hd hp2 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA8_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub2 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  have hc2 : ∀ᶠ t in atTop,
      ricciFlowMetricA8 α lam1 lam2 lam3 lam4 h1 h2 h3 h4 t =
      diagLieMetricFamilyOnFour α hd hp1 t :=
    (eventually_gt_atTop (-d)).mono fun t ht ↦ by
      rw [ricciFlowMetricA8_def, diagLieMetricFamilyOnFour_of_mem _ _ _ (hsub1 ht),
        diagLieMetricFamilyOnFour_of_mem _ _ _ ht]
  rw [quasiConvergesTo_congr_atTop hc1 hc2, diagLieMetricFamilyOnFour_def,
    diagLieMetricFamilyOnFour_def]
  exact quasiConvergesTo_lieMetricFamilyOn_iff hd _ _ _ _ S
    (fun t ht ↦ hS_nn t (hsub1 ht)) (fun t _ ↦ hS t _)

/-- Frame transformation matrix `Λ` for Class A8 (Section 9.2). -/
def matLambdaA8 (a1 a3 a6 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a3, a1, a6;
     0,  1,  0, a3;
     0,  0,  1, a1;
     0,  0,  0,  1]

/-- Definitional unfolding of `matLambdaA8`. -/
theorem matLambdaA8_def (a1 a3 a6 : ℝ) :
    matLambdaA8 a1 a3 a6 =
      !![1, a3, a1, a6;
         0,  1,  0, a3;
         0,  0,  1, a1;
         0,  0,  0,  1] := by rfl

/-- `matLambdaA8 a1 a3 a6` has determinant `1`. -/
@[simp] theorem det_matLambdaA8 (a1 a3 a6 : ℝ) : (matLambdaA8 a1 a3 a6).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [matLambdaA8])]
  simp [Fin.prod_univ_four, matLambdaA8]

/-- `matLambdaA8 a1 a3 a6` has unit determinant. -/
theorem isUnit_det_matLambdaA8 (a1 a3 a6 : ℝ) : IsUnit (matLambdaA8 a1 a3 a6).det := by
  rw [det_matLambdaA8]; exact isUnit_one

/-- Relative transition matrix `A = Λ Λ'⁻¹` for Class A8 (Section 9.2). -/
def matA8Transition (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, a, b, c;
     0, 1, 0, a;
     0, 0, 1, b;
     0, 0, 0, 1]

/-- Definitional unfolding of `matA8Transition`. -/
theorem matA8Transition_def (a b c : ℝ) :
    matA8Transition a b c =
      !![1, a, b, c;
         0, 1, 0, a;
         0, 0, 1, b;
         0, 0, 0, 1] := by rfl

/-- Exact formula `Λ * Λ'⁻¹ = matA8Transition a b c` for Class A8 (Section 9.2). -/
theorem matLambdaA8_mul_inv_eq (a1 a3 a6 a1' a3' a6' : ℝ) :
    matLambdaA8 a1 a3 a6 * (matLambdaA8 a1' a3' a6')⁻¹ =
      matA8Transition (a3 - a3') (a1 - a1')
        (a6 - a6' - a1 * a1' - a3 * a3' + a1' ^ 2 + a3' ^ 2) := by
  have hmul : matLambdaA8 a1 a3 a6 =
      matA8Transition (a3 - a3') (a1 - a1')
        (a6 - a6' - a1 * a1' - a3 * a3' + a1' ^ 2 + a3' ^ 2) * matLambdaA8 a1' a3' a6' := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matLambdaA8, matA8Transition, Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [hmul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_matLambdaA8 a1' a3' a6'),
    Matrix.mul_one]

private def a8StructConstLocal : Fin 4 → Fin 4 → Fin 4 → ℝ
  | 0, 1, 2 => 1 | 1, 0, 2 => -1 | 0, 2, 1 => -1 | 2, 0, 1 => 1
  | 1, 2, 3 => -1 | 2, 1, 3 => 1 | _, _, _ => 0

private lemma bracket_basisA8_eq_sum_local (i j : Fin 4) :
    ⁅basisA8 i, basisA8 j⁆ = ∑ k : Fin 4, a8StructConstLocal i j k • basisA8 k := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, a8StructConstLocal]

private lemma a8StructConst_eq_local (i j k : Fin 4) :
    a8StructConst i j k = a8StructConstLocal i j k := by
  have h1 := (bracket_basisA8_eq_sum i j).symm.trans (bracket_basisA8_eq_sum_local i j)
  simpa [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply] using
    congr_arg (fun v ↦ basisA8.repr v k) h1

/-- Every `matLambdaA8 a1 a3 a6` preserves the `GroupA8` structure constants `a8StructConst`. -/
theorem frameTransform_matLambdaA8_bracket (a1 a3 a6 : ℝ) (i j : Fin 4) :
    let α := frameTransform basisA8 (matLambdaA8 a1 a3 a6) (isUnit_det_matLambdaA8 a1 a3 a6)
    ⁅α i, α j⁆ = ∑ k : Fin 4, a8StructConst i j k • α k := by
  intro α
  have h1 : ∀ p q : Fin 4,
      ⁅∑ r, matLambdaA8 a1 a3 a6 p r • basisA8 r, ∑ s, matLambdaA8 a1 a3 a6 q s • basisA8 s⁆ =
        ∑ k, a8StructConstLocal p q k • (∑ r, matLambdaA8 a1 a3 a6 k r • basisA8 r) := by
    intro p q; fin_cases p <;> fin_cases q <;>
      simp [matLambdaA8, Fin.sum_univ_four, a8StructConstLocal,
        add_lie, lie_add, smul_lie, lie_smul]
  dsimp only [α]
  rw [frameTransform_lie_bracket basisA8 a8StructConstLocal bracket_basisA8_eq_sum_local
    (matLambdaA8 a1 a3 a6) (isUnit_det_matLambdaA8 a1 a3 a6) h1 i j]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [a8StructConst_eq_local]

/-- Exact 10-term Frobenius norm expansion `|ḡ - g|²_g` across two Class A8 frames
(Section 9.2). -/
theorem lieBilinDiffNormSq_a8_twoFrames
    (a1 a3 a6 a1' a3' a6' A B C D ABar BBar CBar DBar : ℝ)
    (hb : IsInnerProductForm
      (diagBasisBilin
        (frameTransform basisA8 (matLambdaA8 a1 a3 a6) (isUnit_det_matLambdaA8 a1 a3 a6))
        ![A, B, C, D])) :
    let α := frameTransform basisA8 (matLambdaA8 a1 a3 a6) (isUnit_det_matLambdaA8 a1 a3 a6)
    let β := frameTransform basisA8 (matLambdaA8 a1' a3' a6') (isUnit_det_matLambdaA8 a1' a3' a6')
    let a := a3 - a3'; let b := a1 - a1'
    let c := a6 - a6' - a1 * a1' - a3 * a3' + a1' ^ 2 + a3' ^ 2
    lieBilinDiffNormSq (diagBasisBilin β ![ABar, BBar, CBar, DBar])
        (diagBasisBilin α ![A, B, C, D]) hb =
      ((A - ABar - a ^ 2 * BBar - b ^ 2 * CBar - c ^ 2 * DBar) / A) ^ 2 +
      ((B - BBar - a ^ 2 * DBar) / B) ^ 2 +
      ((C - CBar - b ^ 2 * DBar) / C) ^ 2 +
      ((D - DBar) / D) ^ 2 +
      2 * (a * BBar + a * c * DBar) ^ 2 / (A * B) +
      2 * (b * CBar + b * c * DBar) ^ 2 / (A * C) +
      2 * (c * DBar) ^ 2 / (A * D) +
      2 * (a * b * DBar) ^ 2 / (B * C) +
      2 * (a * DBar) ^ 2 / (B * D) +
      2 * (b * DBar) ^ 2 / (C * D) := by
  intro α β a b c
  have hrel : ∀ i, α i = ∑ k, matA8Transition a b c i k • β k := by
    have hff := (frameTransform_frameTransform basisA8 (matLambdaA8 a1 a3 a6)
      (matLambdaA8 a1' a3' a6') (isUnit_det_matLambdaA8 a1 a3 a6)
      (isUnit_det_matLambdaA8 a1' a3' a6')).2
    rw [matLambdaA8_mul_inv_eq] at hff; exact hff
  clear_value a b c
  rw [lieBilinDiffNormSq_frameTransform_four α β (matA8Transition a b c) hrel
    A B C D ABar BBar CBar DBar hb, sum_four_four_eq]
  simp only [matrix_mul_diag_mul_transpose_four]; simp [matA8Transition]; ring

/-- **Theorem 9.1** (`[g]` for Class A8 across arbitrary diagonalizing frames): for any
`(a1, a3, a6), (a1', a3', a6') ∈ ℝ³`, `gBar ∈ [g]` if and only if
`a3' = a3 ∧ a1' = a1 ∧ lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧`
`lamBar1 * lamBar4 * (lamBar2 + lamBar3) = lam1 * lam4 * (lam2 + lam3)`, forcing `a = 0` and
`b = 0` and leaving a 2-parameter family. -/
theorem theorem_9_1_twoFrames_iff
    (a1 a3 a6 a1' a3' a6' : ℝ)
    {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    let α := frameTransform basisA8 (matLambdaA8 a1 a3 a6) (isUnit_det_matLambdaA8 a1 a3 a6)
    let β := frameTransform basisA8 (matLambdaA8 a1' a3' a6') (isUnit_det_matLambdaA8 a1' a3' a6')
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA8 β lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA8 α lam1 lam2 lam3 lam4 h1 h2 h3 h4) ↔
      a3' = a3 ∧ a1' = a1 ∧
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
      lamBar1 * lamBar4 * (lamBar2 + lamBar3) = lam1 * lam4 * (lam2 + lam3) := by
  intro α β
  let δ := ricciFlowHorizonA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let δBar := ricciFlowHorizonA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  let w := ricciFlowWeightsA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4
  let wBar := ricciFlowWeightsA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4
  obtain ⟨hD_iff, hA_iff, hBC_K, hA_inv_iff, _, _, hDBar_A, _, _, hBBar_A, hCBar_A⟩ :=
    a8_asymptotics_iff h1 h2 h3 h4 hb1 hb2 hb3 hb4
  have hD_iff' : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).2.2.2) atTop (𝓝 1) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 := hD_iff
  have hA_iff' : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) ↔
      lamBar1 * (lamBar2 + lamBar3) / Real.sqrt (lamBar2 * lamBar3) =
        lam1 * (lam2 + lam3) / Real.sqrt (lam2 * lam3) := hA_iff
  have hDBar_A' : Tendsto (fun t ↦ (wBar t).2.2.2 / (w t).1) atTop (𝓝 0) := hDBar_A
  have hBBar_A' : Tendsto (fun t ↦ (wBar t).2.1 / (w t).1) atTop atTop := hBBar_A
  have hCBar_A' : Tendsto (fun t ↦ (wBar t).2.2.1 / (w t).1) atTop atTop := hCBar_A
  let a := a3 - a3'; let b := a1 - a1'
  let c := a6 - a6' - a1 * a1' - a3 * a3' + a1' ^ 2 + a3' ^ 2
  let S : ℝ → ℝ := fun t ↦
    (((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
        c ^ 2 * (wBar t).2.2.2) / (w t).1) ^ 2 +
      (((w t).2.1 - (wBar t).2.1 - a ^ 2 * (wBar t).2.2.2) / (w t).2.1) ^ 2 +
      (((w t).2.2.1 - (wBar t).2.2.1 - b ^ 2 * (wBar t).2.2.2) / (w t).2.2.1) ^ 2 +
      (((w t).2.2.2 - (wBar t).2.2.2) / (w t).2.2.2) ^ 2 +
      2 * (a * (wBar t).2.1 + a * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.1) +
      2 * (b * (wBar t).2.2.1 + b * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.1) +
      2 * (c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.2) +
      2 * (a * b * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.1) +
      2 * (a * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.2) +
      2 * (b * (wBar t).2.2.2) ^ 2 / ((w t).2.2.1 * (w t).2.2.2)
  rw [quasiConvergesTo_a8_iff_tendsto α β h1 h2 h3 h4 hb1 hb2 hb3 hb4 S
    (fun t ht ↦ by obtain ⟨hA, hB, hC, hD⟩ := ricciFlowWeightsA8_pos h1 h2 h3 h4 ht; positivity)
    (fun t hb ↦ lieBilinDiffNormSq_a8_twoFrames a1 a3 a6 a1' a3' a6'
      (w t).1 (w t).2.1 (w t).2.2.1 (w t).2.2.2
      (wBar t).1 (wBar t).2.1 (wBar t).2.2.1 (wBar t).2.2.2 hb)]
  have hpos : ∀ᶠ t in atTop, 0 < (w t).1 ∧ 0 < (w t).2.1 ∧ 0 < (w t).2.2.1 ∧ 0 < (w t).2.2.2 :=
    (eventually_gt_atTop (-δ)).mono fun _ ht ↦ ricciFlowWeightsA8_pos h1 h2 h3 h4 ht
  have hposBar : ∀ᶠ t in atTop,
      0 < (wBar t).1 ∧ 0 < (wBar t).2.1 ∧ 0 < (wBar t).2.2.1 ∧ 0 < (wBar t).2.2.2 :=
    (eventually_gt_atTop (-δBar)).mono fun _ ht ↦ ricciFlowWeightsA8_pos hb1 hb2 hb3 hb4 ht
  refine ⟨fun hsum ↦ ?_, fun ⟨ha3_eq, ha1_eq, hKeq, hLeq⟩ ↦ ?_⟩
  · have h1_sq : Tendsto (fun t ↦
        (((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
          c ^ 2 * (wBar t).2.2.2) / (w t).1) ^ 2) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) (hpos.mono fun t hp ↦ by
        dsimp only [S]
        obtain ⟨hA, hB, hC, hD⟩ := hp
        have hnn : 0 ≤ (((w t).2.1 - (wBar t).2.1 - a ^ 2 * (wBar t).2.2.2) /
          (w t).2.1) ^ 2 + (((w t).2.2.1 - (wBar t).2.2.1 - b ^ 2 * (wBar t).2.2.2) /
          (w t).2.2.1) ^ 2 + (((w t).2.2.2 - (wBar t).2.2.2) / (w t).2.2.2) ^ 2 +
          2 * (a * (wBar t).2.1 + a * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.1) +
          2 * (b * (wBar t).2.2.1 + b * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.1) +
          2 * (c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.2) +
          2 * (a * b * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.1) +
          2 * (a * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.2) +
          2 * (b * (wBar t).2.2.2) ^ 2 / ((w t).2.2.1 * (w t).2.2.2) := by positivity
        linarith) hsum
    have hD_sq : Tendsto (fun t ↦ (((w t).2.2.2 - (wBar t).2.2.2) / (w t).2.2.2) ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) (hpos.mono fun t hp ↦ by
        dsimp only [S]
        obtain ⟨hA, hB, hC, hD⟩ := hp
        have hnn : 0 ≤ (((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 -
          b ^ 2 * (wBar t).2.2.1 - c ^ 2 * (wBar t).2.2.2) / (w t).1) ^ 2 +
          (((w t).2.1 - (wBar t).2.1 - a ^ 2 * (wBar t).2.2.2) / (w t).2.1) ^ 2 +
          (((w t).2.2.1 - (wBar t).2.2.1 - b ^ 2 * (wBar t).2.2.2) / (w t).2.2.1) ^ 2 +
          2 * (a * (wBar t).2.1 + a * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.1) +
          2 * (b * (wBar t).2.2.1 + b * c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.1) +
          2 * (c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.2) +
          2 * (a * b * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.1) +
          2 * (a * (wBar t).2.2.2) ^ 2 / ((w t).2.1 * (w t).2.2.2) +
          2 * (b * (wBar t).2.2.2) ^ 2 / ((w t).2.2.1 * (w t).2.2.2) := by positivity
        linarith) hsum
    have hKeq := hD_iff'.mp (tendsto_div_eq_one_of_sq_rel_zero (hpos.mono fun _ h ↦ h.2.2.2) hD_sq)
    have h1_abs := tendsto_zero_of_sq_tendsto_zero h1_sq
    have hA_lim := ricciFlowWeightsA8_A_lim h1 h2 h3 h4
    have hABar_lim := ricciFlowWeightsA8_A_lim hb1 hb2 hb3 hb4
    have hfront_lim : Tendsto (fun t ↦
        1 - (wBar t).1 / (w t).1 - c ^ 2 * ((wBar t).2.2.2 / (w t).1)) atTop
        (𝓝 (1 - (lamBar1 * (lamBar2 + lamBar3) / (2 * Real.sqrt (lamBar2 * lamBar3))) /
          (lam1 * (lam2 + lam3) / (2 * Real.sqrt (lam2 * lam3))) - c ^ 2 * 0)) :=
      (tendsto_const_nhds.sub (hABar_lim.div hA_lim (by positivity))).sub
        (hDBar_A'.const_mul (c ^ 2))
    have ha0 : a = 0 := by
      by_contra ha_ne
      have htermB := hBBar_A'.const_mul_atTop (sq_pos_of_ne_zero ha_ne)
      have hcomb : Tendsto (fun t ↦
          (1 - (wBar t).1 / (w t).1 - c ^ 2 * ((wBar t).2.2.2 / (w t).1)) -
            a ^ 2 * ((wBar t).2.1 / (w t).1)) atTop atBot := by
        simpa only [sub_eq_add_neg, Function.comp_apply] using
          hfront_lim.add_atBot (tendsto_neg_atTop_atBot.comp htermB)
      have hbot : Tendsto (fun t ↦
          ((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
            c ^ 2 * (wBar t).2.2.2) / (w t).1) atTop atBot := by
        refine tendsto_atBot_mono' atTop ((hpos.and hposBar).mono fun t ⟨hp, hpb⟩ ↦ ?_) hcomb
        have hC0 : 0 ≤ b ^ 2 * ((wBar t).2.2.1 / (w t).1) :=
          mul_nonneg (sq_nonneg b) (div_pos hpb.2.2.1 hp.1).le
        have hident : ((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
              c ^ 2 * (wBar t).2.2.2) / (w t).1 =
            (1 - (wBar t).1 / (w t).1 - c ^ 2 * ((wBar t).2.2.2 / (w t).1)) -
              a ^ 2 * ((wBar t).2.1 / (w t).1) - b ^ 2 * ((wBar t).2.2.1 / (w t).1) := by
          field_simp [hp.1.ne']; ring
        linarith
      exact not_tendsto_nhds_of_tendsto_atBot hbot _ h1_abs
    have hb0 : b = 0 := by
      by_contra hb_ne
      have htermC := hCBar_A'.const_mul_atTop (sq_pos_of_ne_zero hb_ne)
      have hbot : Tendsto (fun t ↦
          ((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
            c ^ 2 * (wBar t).2.2.2) / (w t).1) atTop atBot := by
        have hcomb : Tendsto (fun t ↦
            (1 - (wBar t).1 / (w t).1 - c ^ 2 * ((wBar t).2.2.2 / (w t).1)) -
              b ^ 2 * ((wBar t).2.2.1 / (w t).1)) atTop atBot := by
          simpa only [sub_eq_add_neg, Function.comp_apply] using
            hfront_lim.add_atBot (tendsto_neg_atTop_atBot.comp htermC)
        refine hcomb.congr' (hpos.mono fun t hp ↦ ?_)
        rw [ha0]; field_simp [hp.1.ne']; ring
      exact not_tendsto_nhds_of_tendsto_atBot hbot _ h1_abs
    have hA_lim1 : Tendsto (fun t ↦ (wBar t).1 / (w t).1) atTop (𝓝 1) := by
      have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1_abs).sub (hDBar_A'.const_mul (c ^ 2))
      norm_num at hq
      refine hq.congr' (hpos.mono fun t hp ↦ ?_)
      rw [ha0, hb0]; field_simp [hp.1.ne']; ring
    have ha3_eq : a3' = a3 := by dsimp only [a] at ha0; linarith
    have ha1_eq : a1' = a1 := by dsimp only [b] at hb0; linarith
    exact ⟨ha3_eq, ha1_eq, hKeq, (hA_inv_iff hKeq).mp (hA_iff'.mp hA_lim1)⟩
  · have ha0 : a = 0 := by dsimp only [a]; linarith
    have hb0 : b = 0 := by dsimp only [b]; linarith
    obtain ⟨hB_lim, hC_lim⟩ := hBC_K hKeq
    have hA_lim1 := hA_iff'.mpr ((hA_inv_iff hKeq).mpr hLeq)
    have hD_lim1 := hD_iff'.mpr hKeq
    have ht1 : Tendsto (fun t ↦
        (((w t).1 - (wBar t).1 - a ^ 2 * (wBar t).2.1 - b ^ 2 * (wBar t).2.2.1 -
          c ^ 2 * (wBar t).2.2.2) / (w t).1) ^ 2) atTop (𝓝 0) := by
      refine tendsto_sq_zero_of_tendsto_zero ?_
      have hlim :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hA_lim1).sub (hDBar_A'.const_mul (c ^ 2))
      norm_num at hlim
      refine hlim.congr' (hpos.mono fun t hp ↦ ?_)
      rw [ha0, hb0]; field_simp [hp.1.ne']; ring
    have ht2 : Tendsto (fun t ↦
        (((w t).2.1 - (wBar t).2.1 - a ^ 2 * (wBar t).2.2.2) / (w t).2.1) ^ 2) atTop (𝓝 0) :=
      (tendsto_sq_rel_zero_of_div_eq_one (hpos.mono fun _ h ↦ h.2.1) hB_lim).congr'
        (Eventually.of_forall fun _ ↦ by simp [wBar, ha0])
    have ht3 : Tendsto (fun t ↦
        (((w t).2.2.1 - (wBar t).2.2.1 - b ^ 2 * (wBar t).2.2.2) / (w t).2.2.1) ^ 2)
        atTop (𝓝 0) :=
      (tendsto_sq_rel_zero_of_div_eq_one (hpos.mono fun _ h ↦ h.2.2.1) hC_lim).congr'
        (Eventually.of_forall fun _ ↦ by simp [wBar, hb0])
    have ht4 := tendsto_sq_rel_zero_of_div_eq_one (hpos.mono fun _ h ↦ h.2.2.2) hD_lim1
    have ht5 : Tendsto (fun t ↦ 2 * (a * (wBar t).2.1 + a * c * (wBar t).2.2.2) ^ 2 /
        ((w t).1 * (w t).2.1)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun _ ↦ by simp [ha0]
    have ht6 : Tendsto (fun t ↦ 2 * (b * (wBar t).2.2.1 + b * c * (wBar t).2.2.2) ^ 2 /
        ((w t).1 * (w t).2.2.1)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun _ ↦ by simp [hb0]
    have ht7 : Tendsto (fun t ↦ 2 * (c * (wBar t).2.2.2) ^ 2 / ((w t).1 * (w t).2.2.2))
        atTop (𝓝 0) := by
      have hprod := (hDBar_A'.mul hD_lim1).const_mul (2 * c ^ 2); norm_num at hprod
      refine hprod.congr' (hpos.mono fun t hp ↦ ?_); field_simp [hp.1.ne', hp.2.2.2.ne']
    have ht8 : Tendsto (fun t ↦ 2 * (a * b * (wBar t).2.2.2) ^ 2 /
        ((w t).2.1 * (w t).2.2.1)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun _ ↦ by simp [ha0, hb0]
    have ht9 : Tendsto (fun t ↦ 2 * (a * (wBar t).2.2.2) ^ 2 /
        ((w t).2.1 * (w t).2.2.2)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun _ ↦ by simp [ha0]
    have ht10 : Tendsto (fun t ↦ 2 * (b * (wBar t).2.2.2) ^ 2 /
        ((w t).2.2.1 * (w t).2.2.2)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun _ ↦ by simp [hb0]
    dsimp only [S]
    simpa using (((((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add
      ht9).add ht10)

/-- **Lemma 9.1** (`[g]_α` for Class A8): in a common diagonalizing frame `basisA8`, a Class A8
Ricci flow solution `gBar` quasi-converges to `g` if and only if
`lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2` and
`lamBar1 * lamBar4 * (lamBar2 + lamBar3) = lam1 * lam4 * (lam2 + lam3)` (a 2-parameter family). -/
theorem lemma_9_1_sameFrame_iff {lam1 lam2 lam3 lam4 lamBar1 lamBar2 lamBar3 lamBar4 : ℝ}
    (h1 : 0 < lam1) (h2 : 0 < lam2) (h3 : 0 < lam3) (h4 : 0 < lam4)
    (hb1 : 0 < lamBar1) (hb2 : 0 < lamBar2) (hb3 : 0 < lamBar3) (hb4 : 0 < lamBar4) :
    QuasiConvergesTo (I := I4Heis)
        (ricciFlowMetricA8 basisA8 lamBar1 lamBar2 lamBar3 lamBar4 hb1 hb2 hb3 hb4)
        (ricciFlowMetricA8 basisA8 lam1 lam2 lam3 lam4 h1 h2 h3 h4) ↔
      lamBar2 * lamBar3 * lamBar4 ^ 2 = lam2 * lam3 * lam4 ^ 2 ∧
      lamBar1 * lamBar4 * (lamBar2 + lamBar3) = lam1 * lam4 * (lam2 + lam3) := by
  have h0 : matLambdaA8 0 0 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matLambdaA8]
  have htr : frameTransform basisA8 (matLambdaA8 0 0 0) (isUnit_det_matLambdaA8 0 0 0) =
      basisA8 := by simp only [h0, frameTransform_one]
  simpa only [htr, true_and] using theorem_9_1_twoFrames_iff 0 0 0 0 0 0 h1 h2 h3 h4 hb1 hb2 hb3 hb4

end ClassA8

end Papers.arxiv_1501_00793

end
