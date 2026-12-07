module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Ramprasad Saptharishi, "An
   exponential lower bound for homogeneous depth-5 circuits over finite fields",
   arXiv:1507.00177v1, https://arxiv.org/abs/1507.00177. Original paper copyright (c) 2015 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1507_00177.MainTheorem
public import Papers.arxiv_1507_00177.NisanWigdersonVNP

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1507_00177.BinomialEstimates

/-!
# Goldilocks projection and universal-field depth-5 lower bounds

This module completes Section 6.1 of Kumar and Saptharishi (`arXiv:1507.00177v1`):
* `exists_goldilocks_projection_nw`: **Lemma 6.3**, showing that a $\{0, 1\}$-projection of the
  fixed polynomial `nwFamily K` falls into the Goldilocks Zone with constant slack `2`.
* `nwFamily_depthFive_size_gt` and `nwFamily_homogeneous_depthFive_size_gt` (for the canonical
  upstream `Cslib.Circuits.DepthFive.Circuit`): **Theorem 1.1** (restated as Theorem 6.4), proving
  that `nwFamily K ∈ VNP K` requires homogeneous depth-5 circuit size `> 2 ^ (√d / 200)` over
  every fixed finite field `K`.
* `nwFamily_depthFive_nonhom_size_gt`: **Theorem 1.2** (restated as Theorem 6.5), proving the same
  `> 2 ^ (√d / 200)` lower bound for (possibly non-homogeneous) depth-5 circuits of upper product
  fan-in `O(√d)`.
* `goldilocksParams_nonempty_witness` and `depthFiveCircuit_nonempty_witness`: unconditional
  non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_1507_00177

open MvPolynomial Finset Real Cslib.Circuits.Arithmetic

/-! ### Goldilocks projection (Lemma 6.3) and universal-field theorems -/

section GoldilocksProjection

/-- **Lemma 6.3** (`main.tex:648-654`): given `NW_{d, m, e}` with `2^d / C₀ ≤ m^e ≤ C₀ * 2^d`,
`k`, and `ε ∈ (0, 1/4]` satisfying the first Goldilocks constraint `m^k ≥ (1 + ε)^(2*(d - k))` and
`C₀ * 2^k ≤ (1 + ε)^(d - k)`, there exists `d' ∈ [d - 5/2 * (log C₀ + k log m) - 1, d]` such that
`{d', m, e, k, ε}` falls in the Goldilocks Zone with constant slack `2`, and `NW_{d', m, e}` is a
`{0, 1}`-projection of `NW_{d, m, e}`. -/
theorem exists_goldilocks_projection_nw {K E : Type*} [CommSemiring K]
    [Field E] [Fintype E]
    {d m e k : ℕ} {eps C₀ : ℝ}
    (ι : Fin d ↪ E)
    (hmE : Fintype.card E = m)
    (hdm : d ^ 2 ≤ m)
    (hke : 4 * k ≤ e)
    (hC0 : 1 ≤ C₀)
    (hme_lo : (2 : ℝ) ^ d / C₀ ≤ (m : ℝ) ^ e)
    (hme_hi : (m : ℝ) ^ e ≤ C₀ * (2 : ℝ) ^ d)
    (heps_pos : 0 < eps)
    (heps_le : eps ≤ 1 / 4)
    (hgold1 : (1 + eps) ^ (2 * (d - k)) ≤ (m : ℝ) ^ k)
    (hupper_slack : C₀ * (2 : ℝ) ^ k ≤ (1 + eps) ^ (d - k))
    (hdrop_safe : (5 / 2 : ℝ) * (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) + 1 +
      (max 16 e : ℝ) ≤ (d : ℝ)) :
    ∃ (d' : ℕ) (hdd' : d' ≤ d) (p : GoldilocksParams),
      p.d = d' ∧ p.m = m ∧ p.e = e ∧ p.k = k ∧ p.eps = eps ∧ p.slack = 2 ∧
      (d : ℝ) - (5 / 2 : ℝ) * (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) - 1 ≤ (d' : ℝ) ∧
      MvPolynomial.aeval (fun v : Fin d × E =>
        if h : (v.1 : ℕ) < d' then (X (⟨v.1, h⟩, v.2) : MvPolynomial (Fin d' × E) K) else 1)
        (nwPoly K ι e) = nwPoly K ((Fin.castLEEmb hdd').trans ι) e := by
  have hd_ge16 : 16 ≤ d := by
    have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC0
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ Fintype.card E := Fintype.card_pos
      rw [hmE] at this
      exact_mod_cast this
    have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have hmax16 : (16 : ℝ) ≤ (max 16 e : ℝ) := by exact_mod_cast le_max_left 16 e
    have : (16 : ℝ) ≤ (d : ℝ) := by nlinarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < d ^ 2 := by positivity
    have : 0 < m := lt_of_lt_of_le this hdm
    exact_mod_cast this
  have h1e_pos : 0 < 1 + eps := by linarith
  set b : ℝ := 2 / (1 + eps)
  have hb_ge : (8 / 5 : ℝ) ≤ b := by
    dsimp only [b]
    rw [div_le_div_iff₀ (by norm_num) h1e_pos]
    linarith
  have hb_lt2 : b < 2 := by
    dsimp only [b]
    rw [div_lt_iff₀ h1e_pos]
    linarith
  have hb_pos : 0 < b := by linarith
  have hlogb_gt : (2 / 5 : ℝ) < Real.log b :=
    lt_of_lt_of_le two_fifths_lt_log_eight_fifths (Real.log_le_log (by norm_num) hb_ge)
  have hlogb_pos : 0 < Real.log b := by linarith
  have hkd : k ≤ d := by
    have hmax_e : (e : ℝ) ≤ (max 16 e : ℝ) := by exact_mod_cast le_max_right 16 e
    have hlogC : 0 ≤ Real.log C₀ := Real.log_nonneg hC0
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := by nlinarith
      exact_mod_cast this
    have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
    have he_le_d : (e : ℝ) ≤ (d : ℝ) := by nlinarith
    have hed : e ≤ d := by exact_mod_cast he_le_d
    omega
  set X : ℝ := (m : ℝ) ^ (e - k)
  have hX_ge1 : 1 ≤ X := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 1 ≤ m := by nlinarith
      exact_mod_cast this
    exact one_le_pow₀ hm1
  have hX_pos : 0 < X := by linarith
  set ratio : ℝ := Real.log X / Real.log b
  have hratio_nn : 0 ≤ ratio := div_nonneg (Real.log_nonneg hX_ge1) hlogb_pos.le
  set r : ℕ := Nat.floor ratio
  have hr_le : (r : ℝ) ≤ ratio := Nat.floor_le hratio_nn
  have hr_gt : ratio < (r : ℝ) + 1 := Nat.lt_floor_add_one ratio
  have hbr_le_X : b ^ r ≤ X := by
    have h1 : (r : ℝ) * Real.log b ≤ Real.log X := (le_div_iff₀ hlogb_pos).mp hr_le
    have h2 : Real.exp ((r : ℝ) * Real.log b) ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1
    rwa [Real.exp_nat_mul, Real.exp_log hb_pos, Real.exp_log hX_pos] at h2
  have hX_lt_br1 : X < b ^ (r + 1) := by
    have h1 : Real.log X < ((r + 1 : ℕ) : ℝ) * Real.log b := by
      push_cast
      exact (div_lt_iff₀ hlogb_pos).mp hr_gt
    have h2 : Real.exp (Real.log X) < Real.exp (((r + 1 : ℕ) : ℝ) * Real.log b) :=
      Real.exp_lt_exp.mpr h1
    rwa [Real.exp_nat_mul, Real.exp_log hb_pos, Real.exp_log hX_pos] at h2
  -- Show `X ≤ b ^ (d - k)`, hence `r ≤ d - k`.
  have hX_le_bdk : X ≤ b ^ (d - k) := by
    have hke' : k ≤ e := by omega
    have hX_mul : X * (m : ℝ) ^ k = (m : ℝ) ^ e := by
      dsimp only [X]
      rw [← pow_add, Nat.sub_add_cancel hke']
    have hstep1 : X * (1 + eps) ^ (2 * (d - k)) ≤ C₀ * (2 : ℝ) ^ d := by
      calc X * (1 + eps) ^ (2 * (d - k))
          ≤ X * (m : ℝ) ^ k := mul_le_mul_of_nonneg_left hgold1 hX_pos.le
        _ = (m : ℝ) ^ e := hX_mul
        _ ≤ C₀ * (2 : ℝ) ^ d := hme_hi
    have h2d : (2 : ℝ) ^ d = (2 : ℝ) ^ (d - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkd]
    have hpow2 : (1 + eps) ^ (2 * (d - k)) = (1 + eps) ^ (d - k) * (1 + eps) ^ (d - k) := by
      rw [← pow_add, two_mul]
    have hstep2 : X * (1 + eps) ^ (d - k) * (1 + eps) ^ (d - k) ≤
        (2 : ℝ) ^ (d - k) * (1 + eps) ^ (d - k) := by
      calc X * (1 + eps) ^ (d - k) * (1 + eps) ^ (d - k)
          = X * (1 + eps) ^ (2 * (d - k)) := by rw [hpow2]; ring
        _ ≤ C₀ * (2 : ℝ) ^ d := hstep1
        _ = (2 : ℝ) ^ (d - k) * (C₀ * (2 : ℝ) ^ k) := by rw [h2d]; ring
        _ ≤ (2 : ℝ) ^ (d - k) * (1 + eps) ^ (d - k) :=
            mul_le_mul_of_nonneg_left hupper_slack (by positivity)
    have hstep3 : X * (1 + eps) ^ (d - k) ≤ (2 : ℝ) ^ (d - k) :=
      le_of_mul_le_mul_right hstep2 (pow_pos h1e_pos _)
    dsimp only [b]
    rw [div_pow, le_div_iff₀ (pow_pos h1e_pos _)]
    exact hstep3
  have hr_le_dk : r ≤ d - k := by
    have hlog_le : Real.log X ≤ ((d - k : ℕ) : ℝ) * Real.log b :=
      (Real.log_le_log hX_pos hX_le_bdk).trans_eq (Real.log_pow b (d - k))
    have hrat_le : ratio ≤ ((d - k : ℕ) : ℝ) := (div_le_iff₀ hlogb_pos).mpr hlog_le
    exact_mod_cast hr_le.trans hrat_le
  set d' : ℕ := r + k
  have hdd' : d' ≤ d := by omega
  -- Lower bound `d'` in terms of `d` and `log C₀ + k log m`.
  have hd'_lo : (d : ℝ) - (5 / 2 : ℝ) * (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) - 1 ≤
      (d' : ℝ) := by
    have hke' : k ≤ e := by omega
    have hX_lb : b ^ (d - k) / (C₀ * (m : ℝ) ^ k) ≤ X := by
      have hX_eq : X = (m : ℝ) ^ e / (m : ℝ) ^ k := by
        dsimp only [X]
        rw [eq_div_iff (pow_pos hm_pos k).ne', ← pow_add, Nat.sub_add_cancel hke']
      rw [hX_eq]
      have h1 : (2 : ℝ) ^ d / (C₀ * (m : ℝ) ^ k) ≤ (m : ℝ) ^ e / (m : ℝ) ^ k := by
        rw [div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right hme_lo (pow_pos hm_pos k).le
      refine le_trans ?_ h1
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hb_le2 : b ^ (d - k) ≤ (2 : ℝ) ^ (d - k) := pow_le_pow_left₀ hb_pos.le hb_lt2.le _
      have h2_le : (2 : ℝ) ^ (d - k) ≤ (2 : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le d k)
      exact hb_le2.trans h2_le
    have hlog_lb : ((d - k : ℕ) : ℝ) * Real.log b - (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) <
        ((r + 1 : ℕ) : ℝ) * Real.log b := by
      have h1 : Real.log (b ^ (d - k) / (C₀ * (m : ℝ) ^ k)) < Real.log (b ^ (r + 1)) :=
        Real.log_lt_log (by positivity) (hX_lb.trans_lt hX_lt_br1)
      rw [Real.log_div (pow_pos hb_pos _).ne' (by positivity),
        Real.log_mul (by linarith) (pow_pos hm_pos k).ne',
        Real.log_pow, Real.log_pow, Real.log_pow] at h1
      exact h1
    have hdiv_lb : ((d - k : ℕ) : ℝ) -
        (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) / Real.log b < (r : ℝ) + 1 := by
      have h1 := (div_lt_iff₀ hlogb_pos).mpr hlog_lb
      have hsimp : (((d - k : ℕ) : ℝ) * Real.log b -
          (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ))) / Real.log b =
          ((d - k : ℕ) : ℝ) - (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) / Real.log b := by
        field_simp
      rw [hsimp] at h1
      push_cast at h1
      exact h1
    have hterm_le : (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) / Real.log b ≤
        (5 / 2 : ℝ) * (Real.log C₀ + (k : ℝ) * Real.log (m : ℝ)) := by
      have hnum_nn : 0 ≤ Real.log C₀ + (k : ℝ) * Real.log (m : ℝ) := by
        have h1 : 0 ≤ Real.log C₀ := Real.log_nonneg hC0
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          have : 1 ≤ m := by nlinarith
          exact_mod_cast this
        have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
        positivity
      rw [div_le_iff₀ hlogb_pos]
      nlinarith
    have hdsub : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub hkd
    have hd'_eq : (d' : ℝ) = (r : ℝ) + (k : ℝ) := by exact_mod_cast rfl
    linarith
  have hd'_ge16 : 16 ≤ d' := by
    have hmax16 : (16 : ℝ) ≤ (max 16 e : ℝ) := by exact_mod_cast le_max_left 16 e
    have : (16 : ℝ) ≤ (d' : ℝ) := by linarith
    exact_mod_cast this
  have hed' : e ≤ d' := by
    have hmaxe : (e : ℝ) ≤ (max 16 e : ℝ) := by exact_mod_cast le_max_right 16 e
    have : (e : ℝ) ≤ (d' : ℝ) := by linarith
    exact_mod_cast this
  have hd'm : d' ^ 2 ≤ m := (Nat.pow_le_pow_left hdd' 2).trans hdm
  set l : ℕ := Nat.floor (((m * d' : ℕ) : ℝ) / 2 * (1 - eps))
  have hl_nn : 0 ≤ ((m * d' : ℕ) : ℝ) / 2 * (1 - eps) := by
    have : 0 ≤ 1 - eps := by linarith
    positivity
  have hp_gold1 : (1 + eps) ^ (2 * (d' - k)) ≤ (m : ℝ) ^ k :=
    (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hdd' k))).trans
      hgold1
  have hp_gold2_lo : (2 / (1 + eps)) ^ (d' - k) / 2 ≤ (m : ℝ) ^ (e - k) := by
    have hsub : d' - k = r := Nat.add_sub_cancel r k
    rw [hsub]
    calc b ^ r / 2 ≤ b ^ r := by linarith [pow_pos hb_pos r]
      _ ≤ (m : ℝ) ^ (e - k) := hbr_le_X
  have hp_gold2_hi : (m : ℝ) ^ (e - k) ≤ 2 * (2 / (1 + eps)) ^ (d' - k) := by
    have hsub : d' - k = r := Nat.add_sub_cancel r k
    rw [hsub]
    calc (m : ℝ) ^ (e - k) ≤ b ^ (r + 1) := hX_lt_br1.le
      _ = b * b ^ r := by rw [pow_succ, mul_comm]
      _ ≤ 2 * b ^ r := mul_le_mul_of_nonneg_right hb_lt2.le (pow_pos hb_pos r).le
  refine ⟨d', hdd', {
    d := d'
    m := m
    e := e
    k := k
    l := l
    eps := eps
    slack := 2
    hd := hd'_ge16
    hdm := hd'm
    hke := hke
    hed := hed'
    heps_pos := heps_pos
    heps_le := heps_le
    hslack := by norm_num
    hl_lo := by linarith [Nat.lt_floor_add_one (((m * d' : ℕ) : ℝ) / 2 * (1 - eps))]
    hl_hi := by linarith [Nat.floor_le hl_nn]
    hgold1 := hp_gold1
    hgold2_lo := hp_gold2_lo
    hgold2_hi := hp_gold2_hi
  }, rfl, rfl, rfl, rfl, rfl, rfl, hd'_lo, aeval_nwPoly_restrict K ι hdd'⟩

variable {K : Type*}

/-- Pure-real parameter bounds for `nwFamily` when
`d ≥ max (2 * D₁ + 32) ((max 1000 (1000 * q^3))^8)`. -/
private theorem nwFamily_goldilocks_params {q D₁ d : ℕ} (hq2 : 2 ≤ q)
    (hd : max (2 * D₁ + 32) ((max 1000 (1000 * q ^ 3)) ^ 8) ≤ d) :
    let m := nwFieldSize d
    let e := nwDegBound d
    let k := Nat.floor (Real.sqrt (d : ℝ) / (32 * (q : ℝ) ^ 2))
    let eps := (k : ℝ) * Real.log (m : ℝ) / (2 * (d : ℝ))
    let r := Real.sqrt (Real.sqrt (Real.sqrt (d : ℝ)))
    r ^ 4 = Real.sqrt (d : ℝ) ∧
    m ≤ 2 * d ^ 2 ∧
    4 * k ≤ e ∧
    0 < eps ∧
    eps ≤ 1 / 4 ∧
    r ^ 4 / (48 * (q : ℝ) ^ 2) ≤ (k : ℝ) ∧
    (k : ℝ) ≤ r ^ 4 / (32 * (q : ℝ) ^ 2) ∧
    0 < Real.log (m : ℝ) ∧
    (1 + eps) ^ (2 * (d - k)) ≤ (m : ℝ) ^ k ∧
    (m : ℝ) * (2 : ℝ) ^ k ≤ (1 + eps) ^ (d - k) ∧
    (5 / 2 : ℝ) * (Real.log (m : ℝ) + (k : ℝ) * Real.log (m : ℝ)) + 1 ≤ (d : ℝ) / 4 ∧
    (5 / 2 : ℝ) * (Real.log (m : ℝ) + (k : ℝ) * Real.log (m : ℝ)) + 1 +
      (max 16 e : ℝ) ≤ (d : ℝ) := by
  intro m e k eps r
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 2
    linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
  set R₁ : ℕ := max 1000 (1000 * q ^ 3)
  have hR1_ge : 1000 ≤ R₁ := le_max_left _ _
  have hR1_q : 1000 * q ^ 3 ≤ R₁ := le_max_right _ _
  have hd_ge_D1 : 2 * D₁ + 32 ≤ d := (le_max_left _ _).trans hd
  have hd_ge_R8 : R₁ ^ 8 ≤ d := (le_max_right _ _).trans hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 32 ≤ d := by omega
    positivity
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr4 : r ^ 4 = Real.sqrt (d : ℝ) := by
    dsimp only [r]
    calc (Real.sqrt (Real.sqrt (Real.sqrt (d : ℝ)))) ^ 4
        = ((Real.sqrt (Real.sqrt (Real.sqrt (d : ℝ)))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (Real.sqrt (d : ℝ))) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = Real.sqrt (d : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr8 : r ^ 8 = (d : ℝ) := by
    calc r ^ 8 = (r ^ 4) ^ 2 := by ring
      _ = (Real.sqrt (d : ℝ)) ^ 2 := by rw [hr4]
      _ = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hr_ge_R1 : (R₁ : ℝ) ≤ r := by
    by_contra hlt
    push Not at hlt
    have hpow : r ^ 8 < (R₁ : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hr_nn (by norm_num)
    have hdR8 : (R₁ : ℝ) ^ 8 ≤ (d : ℝ) := by exact_mod_cast hd_ge_R8
    linarith
  have hr_ge1000 : (1000 : ℝ) ≤ r :=
    (show (1000 : ℝ) ≤ (R₁ : ℝ) by exact_mod_cast hR1_ge).trans hr_ge_R1
  have hr_ge_q : 1000 * (q : ℝ) ^ 3 ≤ r :=
    (show 1000 * (q : ℝ) ^ 3 ≤ (R₁ : ℝ) by exact_mod_cast hR1_q).trans hr_ge_R1
  have hq2_le_q3 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 3)
  have hdm : d ^ 2 ≤ m := sq_le_nwFieldSize d
  have hm_le2 : m ≤ 2 * d ^ 2 := by
    have h := nwFieldSize_le d
    have h2 : 2 ≤ 2 * d ^ 2 := by nlinarith [show 32 ≤ d by omega]
    rwa [max_eq_right h2] at h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by have := nwFieldSize_ge_two d; positivity
  have hlogd_le : Real.log (d : ℝ) ≤ 8 * r := log_le_eight_eighthRoot hd_pos
  have hlogm_le : Real.log (m : ℝ) ≤ 20 * r := by
    have hmR : (m : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hm_le2
    calc Real.log (m : ℝ) ≤ Real.log (2 * (d : ℝ) ^ 2) := Real.log_le_log hm_pos hmR
      _ = Real.log 2 + 2 * Real.log (d : ℝ) := by
          rw [Real.log_mul (by norm_num) (pow_pos hd_pos 2).ne', Real.log_pow]; ring
      _ ≤ 1 + 2 * (8 * r) := by linarith [log_two_lt_seven_tenths]
      _ ≤ 20 * r := by linarith
  have hlogm_ge : 2 * Real.log (d : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hd_pos 2) (show (d : ℝ) ^ 2 ≤ (m : ℝ) by exact_mod_cast hdm)
    rw [Real.log_pow] at h1
    norm_num at h1
    exact h1
  have hlogd_ge10 : (10 : ℝ) ≤ Real.log (d : ℝ) := by
    have hd_ge : (1000 : ℝ) ^ 8 ≤ (d : ℝ) := by
      rw [← hr8]; exact pow_le_pow_left₀ (by norm_num) hr_ge1000 8
    have h2_30 : (2 : ℝ) ^ 30 ≤ (1000 : ℝ) ^ 8 := by norm_num
    have h1 : Real.log ((2 : ℝ) ^ 30) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (by norm_num) (h2_30.trans hd_ge)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [half_lt_log_two]
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hk_hi_d : (k : ℝ) ≤ r ^ 4 / (32 * (q : ℝ) ^ 2) := by
    rw [hr4]; exact Nat.floor_le (by positivity)
  have hr_le_r4 : r ≤ r ^ 4 :=
    le_trans (by simp) (pow_le_pow_right₀ (by linarith) (show 1 ≤ 4 by norm_num))
  have hk_lo_d : r ^ 4 / (48 * (q : ℝ) ^ 2) ≤ (k : ℝ) := by
    have hgt : r ^ 4 / (32 * (q : ℝ) ^ 2) < (k : ℝ) + 1 := by
      have h1 := Nat.lt_floor_add_one (Real.sqrt (d : ℝ) / (32 * (q : ℝ) ^ 2))
      simpa only [k, hr4] using h1
    have hr4_big : 96 * (q : ℝ) ^ 2 ≤ r ^ 4 := by linarith
    have hdiff : (1 : ℝ) ≤ r ^ 4 / (96 * (q : ℝ) ^ 2) := (one_le_div (by positivity)).mpr hr4_big
    have hsub : r ^ 4 / (32 * (q : ℝ) ^ 2) - r ^ 4 / (96 * (q : ℝ) ^ 2) =
        r ^ 4 / (48 * (q : ℝ) ^ 2) := by ring
    linarith
  have hk_pos : 1 ≤ k := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 48 * (q : ℝ) ^ 2 ≤ r ^ 4 := by linarith
      exact le_trans ((one_le_div (by positivity)).mpr this) hk_lo_d
    exact_mod_cast h1
  have heps_pos : 0 < eps := by positivity
  have hklm_le : (k : ℝ) * Real.log (m : ℝ) ≤ 20 * r ^ 5 := by
    have hmul := mul_le_mul hk_hi_d hlogm_le hlogm_pos.le (by positivity)
    have hdiv : r ^ 4 / (32 * (q : ℝ) ^ 2) * (20 * r) = 20 * r ^ 5 / (32 * (q : ℝ) ^ 2) := by ring
    rw [hdiv] at hmul
    have h1 : 20 * r ^ 5 / (32 * (q : ℝ) ^ 2) ≤ 20 * r ^ 5 :=
      div_le_self (by positivity) (by linarith)
    exact hmul.trans h1
  have hr3_ge : (1000 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr_ge1000 3
  have hr5_le_r8 : 1000 * r ^ 5 ≤ r ^ 8 := by
    calc 1000 * r ^ 5 ≤ r ^ 3 * r ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = r ^ 8 := by ring
  have heps_le : eps ≤ 1 / 4 := by
    dsimp only [eps]
    rw [div_le_iff₀ (by positivity)]
    linarith [hr8]
  have hbitlen_le : (nwFieldBitLen d : ℝ) ≤ 40 * r := by
    have h2pow : (2 : ℝ) ^ (nwFieldBitLen d) = (m : ℝ) := by
      dsimp only [m]; rw [nwFieldSize_eq_pow]; norm_cast
    have hlog := Real.log_le_log (by positivity) h2pow.le
    rw [Real.log_pow] at hlog
    have h1 : (nwFieldBitLen d : ℝ) * (1 / 2 : ℝ) ≤ (nwFieldBitLen d : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left half_lt_log_two.le (Nat.cast_nonneg _)
    linarith
  have he_le_half : 2 * e ≤ d := by
    have hbl2 : 2 ≤ nwFieldBitLen d := by
      have h1 : (2 : ℝ) ^ nwFieldBitLen d = (m : ℝ) := by
        dsimp only [m]; rw [nwFieldSize_eq_pow]; norm_cast
      have h2 : (4 : ℝ) ≤ (m : ℝ) := by
        have : 32 ^ 2 ≤ m := (Nat.pow_le_pow_left (by omega) 2).trans hdm
        exact_mod_cast le_trans (by norm_num) this
      by_contra hlt
      have hle1 : nwFieldBitLen d ≤ 1 := by omega
      have : (2 : ℝ) ^ nwFieldBitLen d ≤ 2 := by
        calc (2 : ℝ) ^ nwFieldBitLen d ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hle1
          _ = 2 := by norm_num
      linarith
    have hmul := nwDegBound_mul_le d
    calc 2 * e ≤ nwFieldBitLen d * e := Nat.mul_le_mul_right e hbl2
      _ = e * nwFieldBitLen d := Nat.mul_comm _ _
      _ ≤ d := hmul
  have hke : 4 * k ≤ e := by
    have hlt := lt_nwDegBound_succ_mul d
    have hltR : (d : ℝ) < ((e : ℝ) + 1) * (nwFieldBitLen d : ℝ) := by exact_mod_cast hlt
    have he_ge : (d : ℝ) / (40 * r) - 1 ≤ (e : ℝ) := by
      have h1 : (d : ℝ) < ((e : ℝ) + 1) * (40 * r) :=
        hltR.trans_le (mul_le_mul_of_nonneg_left hbitlen_le (by positivity))
      have h2 := (div_lt_iff₀ (show 0 < 40 * r by positivity)).mpr h1
      linarith
    have h4k_le : 4 * (k : ℝ) ≤ (d : ℝ) / (40 * r) - 1 := by
      have hd_eq : (d : ℝ) / (40 * r) = r ^ 7 / 40 := by rw [← hr8]; field_simp
      rw [hd_eq]
      have hk4 : 4 * (k : ℝ) ≤ r ^ 4 := by
        have h1 : r ^ 4 / (32 * (q : ℝ) ^ 2) ≤ r ^ 4 / 4 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        linarith
      have hr7_ge : 1000 * r ^ 4 ≤ r ^ 7 := by
        calc 1000 * r ^ 4 ≤ r ^ 3 * r ^ 4 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 7 := by ring
      have hr4_ge1 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ (by linarith)
      linarith
    exact_mod_cast h4k_le.trans he_ge
  have hgold1 : (1 + eps) ^ (2 * (d - k)) ≤ (m : ℝ) ^ k := by
    have h1 : (1 + eps) ^ (2 * (d - k)) ≤ Real.exp (((2 * (d - k) : ℕ) : ℝ) * eps) := by
      calc (1 + eps) ^ (2 * (d - k))
          ≤ (Real.exp eps) ^ (2 * (d - k)) :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp eps]) _
        _ = Real.exp (((2 * (d - k) : ℕ) : ℝ) * eps) := (Real.exp_nat_mul _ _).symm
    refine h1.trans ?_
    have hexp_le : ((2 * (d - k) : ℕ) : ℝ) * eps ≤ (k : ℝ) * Real.log (m : ℝ) := by
      have hle : ((2 * (d - k) : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        have : 2 * (d - k) ≤ 2 * d := Nat.mul_le_mul_left 2 (Nat.sub_le d k)
        exact_mod_cast this
      calc ((2 * (d - k) : ℕ) : ℝ) * eps ≤ (2 * (d : ℝ)) * eps :=
            mul_le_mul_of_nonneg_right hle heps_pos.le
        _ = (k : ℝ) * Real.log (m : ℝ) := by dsimp only [eps]; field_simp
    calc Real.exp (((2 * (d - k) : ℕ) : ℝ) * eps)
        ≤ Real.exp ((k : ℝ) * Real.log (m : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log (m : ℝ))) ^ k := Real.exp_nat_mul _ _
      _ = (m : ℝ) ^ k := by rw [Real.exp_log hm_pos]
  have hupper_slack : (m : ℝ) * (2 : ℝ) ^ k ≤ (1 + eps) ^ (d - k) := by
    have hhalf : Real.exp (eps / 2) ≤ 1 + eps := exp_half_le_one_add heps_pos.le (by linarith)
    have hlb : Real.exp (((d - k : ℕ) : ℝ) * (eps / 2)) ≤ (1 + eps) ^ (d - k) := by
      calc Real.exp (((d - k : ℕ) : ℝ) * (eps / 2))
          = (Real.exp (eps / 2)) ^ (d - k) := Real.exp_nat_mul _ _
        _ ≤ (1 + eps) ^ (d - k) := pow_le_pow_left₀ (Real.exp_pos _).le hhalf _
    refine le_trans ?_ hlb
    have hlhs_eq : (m : ℝ) * (2 : ℝ) ^ k = Real.exp (Real.log (m : ℝ) + (k : ℝ) * Real.log 2) := by
      rw [Real.exp_add, Real.exp_log hm_pos, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hlhs_eq]
    apply Real.exp_le_exp.mpr
    have hdk_half : (d : ℝ) / 2 ≤ ((d - k : ℕ) : ℝ) := by
      have hk_le_half : 2 * k ≤ d := by omega
      have hsub : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      have hkR : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le_half
      linarith
    have hrhs_ge : (k : ℝ) * Real.log (m : ℝ) / 8 ≤ ((d - k : ℕ) : ℝ) * (eps / 2) := by
      calc (k : ℝ) * Real.log (m : ℝ) / 8
          = ((d : ℝ) / 2) * (eps / 2) := by dsimp only [eps]; field_simp; ring
        _ ≤ ((d - k : ℕ) : ℝ) * (eps / 2) := mul_le_mul_of_nonneg_right hdk_half (by positivity)
    have hk_ge20 : (20 : ℝ) ≤ (k : ℝ) := by
      have : 960 * (q : ℝ) ^ 2 ≤ r ^ 4 := by linarith
      have : (20 : ℝ) ≤ r ^ 4 / (48 * (q : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have h1 : Real.log (m : ℝ) ≤ (k : ℝ) * Real.log (m : ℝ) / 20 := by
      have := mul_le_mul_of_nonneg_right hk_ge20 hlogm_pos.le
      linarith
    have h2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (m : ℝ) / 20 := by
      have hlogm_ge20 : (20 : ℝ) ≤ Real.log (m : ℝ) := by linarith
      have hlog2_le : Real.log 2 ≤ Real.log (m : ℝ) / 20 := by linarith [log_two_lt_seven_tenths]
      have h2' := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg (α := ℝ) k)
      linarith
    linarith
  have hdrop_small : (5 / 2 : ℝ) * (Real.log (m : ℝ) + (k : ℝ) * Real.log (m : ℝ)) + 1 ≤
      (d : ℝ) / 4 := by
    have hr_le_r5 : r ≤ r ^ 5 :=
      le_trans (by simp) (pow_le_pow_right₀ (by linarith) (show 1 ≤ 5 by norm_num))
    have h1_le_r5 : (1 : ℝ) ≤ r ^ 5 := one_le_pow₀ (by linarith)
    linarith [hr8]
  have hdrop_safe : (5 / 2 : ℝ) * (Real.log (m : ℝ) + (k : ℝ) * Real.log (m : ℝ)) + 1 +
      (max 16 e : ℝ) ≤ (d : ℝ) := by
    have hmax_le : (max 16 e : ℝ) ≤ (d : ℝ) / 2 := by
      have h1 : max 16 e ≤ d / 2 := max_le (by omega) (by omega)
      have h2 : 2 * max 16 e ≤ d := by omega
      have h3 : (2 * (max 16 e : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    linarith
  exact ⟨hr4, hm_le2, hke, heps_pos, heps_le, hk_lo_d, hk_hi_d, hlogm_pos, hgold1, hupper_slack,
    hdrop_small, hdrop_safe⟩

/-- Unified internal driver for **Theorem 1.1** (Theorem 6.4) and **Theorem 1.2** (Theorem 6.5)
on the fixed `VNP` family `nwFamily K`: for every fixed finite field `K` and upper-arity multiplier
`C ≥ 1`, there is `D₀` such that for all `d ≥ D₀`, every depth-5 circuit over `K` computing
`(nwFamily K).poly d` with either formal degree `≤ d` (when `C ≥ 17`) or upper product fan-in
`≤ C * √d` has size strictly greater than `2 ^ (√d / 200)`. -/
private theorem nwFamily_depthFive_size_gt_driver [Field K] [Finite K] (C : ℕ) (_hC : 1 ≤ C) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (c : DepthFiveCircuit K (Fin ((nwFamily K).vars d))),
      c.polynomial = (nwFamily K).poly d →
      ((17 ≤ C ∧ c.HasFormalDegreeLe d) ∨
        ∃ M : ℕ, c.HasUpperArityLe M ∧ (M : ℝ) ≤ (C : ℝ) * Real.sqrt (d : ℝ)) →
      (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 200) < (c.size : ℝ) := by
  let _ : Fintype K := Fintype.ofFinite K
  set q : ℕ := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨D₁, hD₁⟩ := depthFive_highRank_or_upper_ge_of_goldilocks (K := K) (max 17 (2 * C))
    (by omega)
  set D₀ : ℕ := max (2 * D₁ + 32) ((max 1000 (1000 * q ^ 3)) ^ 8)
  refine ⟨D₀, fun d hd c hcomp hmode => ?_⟩
  let _ : Fintype (GaloisField 2 (nwFieldBitLen d)) := nwFieldFintype d
  classical
  set m := nwFieldSize d
  set e := nwDegBound d
  set k := Nat.floor (Real.sqrt (d : ℝ) / (32 * (q : ℝ) ^ 2))
  set eps := (k : ℝ) * Real.log (m : ℝ) / (2 * (d : ℝ))
  set r := Real.sqrt (Real.sqrt (Real.sqrt (d : ℝ)))
  obtain ⟨hr4, hm_le2, hke, heps_pos, heps_le, hk_lo_d, hk_hi_d, hlogm_pos, hgold1,
    hupper_slack, hdrop_small, hdrop_safe⟩ := nwFamily_goldilocks_params (D₁ := D₁) hq2 hd
  have hmE : Fintype.card (GaloisField 2 (nwFieldBitLen d)) = m := nwFieldFintype_card d
  have hd_ge_D1 : 2 * D₁ + 32 ≤ d := (le_max_left _ _).trans hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 32 ≤ d := by omega
    positivity
  have hdm : d ^ 2 ≤ m := sq_le_nwFieldSize d
  have hme_bounds := nwFieldSize_pow_nwDegBound_bounds d
  have hme_hi' : (m : ℝ) ^ e ≤ (m : ℝ) * (2 : ℝ) ^ d := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 2 ≤ m := nwFieldSize_ge_two d; exact_mod_cast (show 1 ≤ m by omega)
    have hmul := mul_le_mul_of_nonneg_right hm1 (pow_pos (show (0 : ℝ) < 2 by norm_num) d).le
    linarith [hme_bounds.2]
  obtain ⟨d', hdd', p, hpd, hpm, hpe, hpk, hpeps, hpslack, hd'_lo, hproj⟩ :=
    exists_goldilocks_projection_nw (K := K) (nwEvalPts d) hmE hdm hke
      (show (1 : ℝ) ≤ (m : ℝ) by have := nwFieldSize_ge_two d; exact_mod_cast (by omega : 1 ≤ m))
      hme_bounds.1 hme_hi' heps_pos heps_le hgold1 hupper_slack hdrop_safe
  -- Show `d / 2 ≤ d'` so all Goldilocks conditions transfer to `d'`.
  have hd'_half : d ≤ 2 * d' := by
    have h1 : (d : ℝ) / 2 ≤ (d' : ℝ) := by linarith
    have h2 : (d : ℝ) ≤ (2 * d' : ℕ) := by push_cast; linarith
    exact_mod_cast h2
  have hd'_ge_D1 : D₁ ≤ p.d := by rw [hpd]; omega
  -- Restrict `c` along `ρFin : Fin (d * m) → (Fin d' × GaloisField 2 (nwFieldBitLen d)) ⊕ K`.
  let ρFin : Fin ((nwFamily K).vars d) → (Fin p.d × GaloisField 2 (nwFieldBitLen d)) ⊕ K :=
    fun v =>
      let iv := nwVarEquiv d v
      if h : (iv.1 : ℕ) < p.d then Sum.inl (⟨iv.1, h⟩, iv.2) else Sum.inr 1
  set c' : DepthFiveCircuit K (Fin p.d × GaloisField 2 (nwFieldBitLen d)) := c.restrict ρFin
  have hc'_size : c'.size = c.size := DepthFiveCircuit.restrict_size ρFin c
  have hc'_poly :
      c'.polynomial = nwPoly K ((Fin.castLEEmb (hpd ▸ hdd')).trans (nwEvalPts d)) p.e := by
    rw [DepthFiveCircuit.polynomial_restrict, hcomp, nwFamily_poly, nwPolyFin_eq_rename]
    change MvPolynomial.aeval (fun v : Fin (d * nwFieldSize d) =>
        Sum.elim (X (R := K)) MvPolynomial.C (ρFin v))
      (MvPolynomial.rename (nwVarEquiv d).symm (nwPoly K (nwEvalPts d) (nwDegBound d))) = _
    rw [MvPolynomial.aeval_rename]
    have hfun : (fun x : Fin d × GaloisField 2 (nwFieldBitLen d) =>
        Sum.elim (X (R := K)) MvPolynomial.C (ρFin ((nwVarEquiv d).symm x))) =
        (fun v : Fin d × GaloisField 2 (nwFieldBitLen d) =>
          if h : (v.1 : ℕ) < p.d then (X (⟨v.1, h⟩, v.2) :
            MvPolynomial (Fin p.d × GaloisField 2 (nwFieldBitLen d)) K) else 1) := by
      funext v
      dsimp only [ρFin]
      rw [Equiv.apply_symm_apply]
      split_ifs <;> simp
    rw [Function.comp_def, hfun, hpe]
    subst hpd
    exact hproj
  -- Verify all hypotheses of `hD₁` at `p`.
  have hm_le8 : p.m ≤ 8 * p.d ^ 2 := by
    rw [hpm, hpd]
    calc m ≤ 2 * d ^ 2 := hm_le2
      _ ≤ 2 * (2 * d') ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd'_half 2)
      _ = 8 * d' ^ 2 := by ring
  have hslack_le : p.slack ≤ 2 * (p.m : ℝ) := by
    rw [hpslack, hpm]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast nwFieldSize_ge_two d
    linarith
  have hsqrt_le : Real.sqrt (p.d : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [hpd]; exact Real.sqrt_le_sqrt (by exact_mod_cast hdd')
  have hsqrt_ge : Real.sqrt (d : ℝ) / 2 ≤ Real.sqrt (p.d : ℝ) := by
    rw [hpd]
    have h1 : (d : ℝ) / 4 ≤ (d' : ℝ) := by
      have : (d : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast hd'_half
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_div hd_pos.le, show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
  have hsqrt_ge_half2 : Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt (p.d : ℝ) := by linarith
  have hk_lo' : Real.sqrt (p.d : ℝ) / (64 * (q : ℝ) ^ 2) ≤ (p.k : ℝ) := by
    rw [hpk]
    refine le_trans ?_ hk_lo_d
    rw [hr4]
    have h1 : Real.sqrt (p.d : ℝ) / (64 * (q : ℝ) ^ 2) ≤ Real.sqrt (d : ℝ) / (64 * (q : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hsqrt_le (by positivity)
    have h2 : Real.sqrt (d : ℝ) / (64 * (q : ℝ) ^ 2) ≤ Real.sqrt (d : ℝ) / (48 * (q : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        (by
          have hqsq : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
          linarith)
    exact h1.trans h2
  have hk_hi' : (p.k : ℝ) ≤ Real.sqrt (p.d : ℝ) / (16 * (q : ℝ) ^ 2) := by
    rw [hpk]
    refine hk_hi_d.trans ?_
    rw [hr4, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (show 0 < (q : ℝ) by positivity) 2]
  have heps_lo' : (p.k : ℝ) * Real.log (p.m : ℝ) / (4 * (p.d : ℝ)) ≤ p.eps := by
    rw [hpk, hpm, hpd, hpeps]
    have hd'_pos : (0 : ℝ) < (d' : ℝ) := by have : 16 ≤ d' := hpd ▸ p.hd; positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2d' : (d : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast hd'_half
    have hklm_nn : 0 ≤ (k : ℝ) * Real.log (m : ℝ) := by
      have : 0 ≤ Real.log (m : ℝ) := by linarith
      positivity
    nlinarith
  have heps_hi' : p.eps ≤ (p.k : ℝ) * Real.log (p.m : ℝ) / (p.d : ℝ) := by
    rw [hpk, hpm, hpd, hpeps]
    have hd'_pos : (0 : ℝ) < (d' : ℝ) := by have : 16 ≤ d' := hpd ▸ p.hd; positivity
    rw [div_le_div_iff₀ (by positivity) hd'_pos]
    have hd'le : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdd'
    have hklm_nn : 0 ≤ (k : ℝ) * Real.log (m : ℝ) := by
      have : 0 ≤ Real.log (m : ℝ) := by linarith
      positivity
    nlinarith
  have hmode' : (17 ≤ max 17 (2 * C) ∧ c'.HasFormalDegreeLe (2 * p.d)) ∨
      ∃ M : ℕ, c'.HasUpperArityLe M ∧
        (M : ℝ) ≤ ((max 17 (2 * C) : ℕ) : ℝ) * Real.sqrt (p.d : ℝ) := by
    rcases hmode with ⟨_, hdeg⟩ | ⟨M, hM, hM_le⟩
    · left
      refine ⟨le_max_left _ _, ?_⟩
      obtain ⟨degs, hmid, hout⟩ := DepthFiveCircuit.restrict_hasFormalDegreeLe ρFin hdeg
      exact ⟨degs, hmid, fun t ht => (hout t ht).trans (by rw [hpd]; exact hd'_half)⟩
    · right
      refine ⟨M, DepthFiveCircuit.restrict_hasUpperArityLe ρFin hM, ?_⟩
      have hmaxC : (2 * (C : ℝ)) ≤ ((max 17 (2 * C) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 17 (2 * C)
      calc (M : ℝ) ≤ (C : ℝ) * Real.sqrt (d : ℝ) := hM_le
        _ ≤ (C : ℝ) * (2 * Real.sqrt (p.d : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_ge_half2 (Nat.cast_nonneg _)
        _ = (2 * (C : ℝ)) * Real.sqrt (p.d : ℝ) := by ring
        _ ≤ ((max 17 (2 * C) : ℕ) : ℝ) * Real.sqrt (p.d : ℝ) :=
            mul_le_mul_of_nonneg_right hmaxC (Real.sqrt_nonneg _)
  set τ' := Nat.ceil ((Fintype.card K : ℝ) * Real.sqrt (p.d : ℝ) / 4)
  have hres := hD₁ p (hpm ▸ hmE) ((Fin.castLEEmb (hpd ▸ hdd')).trans (nwEvalPts d)) c'
    hd'_ge_D1 hm_le8 hslack_le hk_lo' hk_hi' heps_lo' heps_hi' hc'_poly hmode'
  have hpow_step : (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 200) ≤ (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 100) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    linarith
  rcases hres with hhigh | ⟨_, hup⟩
  · have hpow2 : (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 100) ≤ (2 : ℝ) ^ (Real.sqrt (p.d : ℝ) / 50) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith [Real.sqrt_nonneg (p.d : ℝ)]
    have hcard_le : ((c'.highRankTerms τ').card : ℝ) ≤ (c.size : ℝ) := by
      have h1 : (c'.highRankTerms τ').card ≤ c'.lower := by
        simpa using Finset.card_le_univ (c'.highRankTerms τ')
      have h2 : c'.lower ≤ c'.size := by rw [DepthFiveCircuit.size_eq_add]; omega
      rw [← hc'_size]
      exact_mod_cast h1.trans h2
    exact lt_of_le_of_lt (hpow_step.trans hpow2) (lt_of_lt_of_le hhigh hcard_le)
  · have hup_le : (c'.upper : ℝ) ≤ (c.size : ℝ) := by
      rw [← hc'_size]
      have : c'.upper ≤ c'.size := by rw [DepthFiveCircuit.size_eq_add]; omega
      exact_mod_cast this
    exact lt_of_le_of_lt hpow_step (lt_of_lt_of_le hup hup_le)

/-- **Theorem 1.1** (`main.tex:95-97`, restated as Theorem 6.4 at `main.tex:671-673`): the fixed
explicit family `nwFamily K` lies in `VNP` (by `nwFamily_mem_VNP`), has degree `d` and `O(d^3)`
variables, and for every fixed finite field `K`, every homogeneous (formal degree `≤ d`) depth-5
circuit over `K` computing `(nwFamily K).poly d` for sufficiently large `d` has size strictly
greater than `2 ^ (√d / 200)`. -/
theorem nwFamily_depthFive_size_gt [Field K] [Finite K] :
    (nwFamily K) ∈ VNP K ∧
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (c : DepthFiveCircuit K (Fin ((nwFamily K).vars d))),
      c.polynomial = (nwFamily K).poly d →
      c.HasFormalDegreeLe d →
      (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 200) < (c.size : ℝ) := by
  refine ⟨nwFamily_mem_VNP K, ?_⟩
  obtain ⟨D₀, hD₀⟩ := nwFamily_depthFive_size_gt_driver (K := K) 17 (by norm_num)
  exact ⟨D₀, fun d hd c hcomp hdeg => hD₀ d hd c hcomp (Or.inl ⟨le_rfl, hdeg⟩)⟩

/-- **Theorem 1.1** (`main.tex:95-97`, restated as Theorem 6.4 at `main.tex:671-673`) for
`Cslib.Circuits.DepthFive.Circuit`: direct lower bound on the canonical upstream homogeneous
depth-5 circuit model `Cslib.Circuits.DepthFive.Circuit` computing `(nwFamily K).poly d` of
degree `d`. -/
theorem nwFamily_homogeneous_depthFive_size_gt [Field K] [Finite K] :
    (nwFamily K) ∈ VNP K ∧
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (c : Cslib.Circuits.DepthFive.Circuit K (Fin ((nwFamily K).vars d))),
      c.degree = d →
      c.polynomial = (nwFamily K).poly d →
      (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 200) < (c.size : ℝ) := by
  obtain ⟨hvnp, D₀, hD₀⟩ := nwFamily_depthFive_size_gt (K := K)
  refine ⟨hvnp, D₀, fun d hd c hcdeg hcomp => ?_⟩
  have h := hD₀ d hd (DepthFiveCircuit.ofHomogeneous c)
    (by rw [DepthFiveCircuit.ofHomogeneous_polynomial, hcomp])
    (by
      have hdeg := DepthFiveCircuit.ofHomogeneous_hasFormalDegreeLe c
      rwa [hcdeg] at hdeg)
  rwa [DepthFiveCircuit.ofHomogeneous_size] at h

/-- **Theorem 1.2** (`main.tex:104-106`, restated as Theorem 6.5 at `main.tex:688-694`): for every
fixed finite field `K` and every constant `C ≥ 1`, there is `D₀` such that for all `d ≥ D₀`, every
(possibly non-homogeneous) depth-5 circuit over `K` with upper product fan-in at most `C * √d`
computing `(nwFamily K).poly d` has size strictly greater than `2 ^ (√d / 200)`. -/
theorem nwFamily_depthFive_nonhom_size_gt [Field K] [Finite K] (C : ℕ) (hC : 1 ≤ C) :
    (nwFamily K) ∈ VNP K ∧
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ (c : DepthFiveCircuit K (Fin ((nwFamily K).vars d))) (M : ℕ),
      c.polynomial = (nwFamily K).poly d →
      c.HasUpperArityLe M →
      (M : ℝ) ≤ (C : ℝ) * Real.sqrt (d : ℝ) →
      (2 : ℝ) ^ (Real.sqrt (d : ℝ) / 200) < (c.size : ℝ) := by
  refine ⟨nwFamily_mem_VNP K, ?_⟩
  obtain ⟨D₀, hD₀⟩ := nwFamily_depthFive_size_gt_driver (K := K) C hC
  exact ⟨D₀, fun d hd c M hcomp hM hM_le => hD₀ d hd c hcomp (Or.inr ⟨M, hM, hM_le⟩)⟩

end GoldilocksProjection

/-! ### Non-degenerate joint non-vacuity witnesses -/

section NonVacuity

/-- Unconditional non-degenerate witness showing that the Goldilocks Zone `GoldilocksParams` is
inhabited at concrete parameter choices (`d = 200, m = 40000, k = 1`). -/
theorem goldilocksParams_nonempty_witness :
    ∃ p : GoldilocksParams, p.d = 200 ∧ p.m = 40000 ∧ p.k = 1 ∧ 4 ≤ p.e := by
  have hlogm : Real.log (40000 : ℝ) < 12 := by
    have h1 : Real.log (40000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 16) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [log_two_lt_seven_tenths]
  have hlog85 := two_fifths_lt_log_eight_fifths
  obtain ⟨p, hpd, hpm, hpk, _, _⟩ :=
    exists_goldilocksParams_of_k (d := 200) (m := 40000) (k := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith)
      (by norm_num; linarith)
  refine ⟨p, hpd, hpm, hpk, ?_⟩
  have := p.hke
  omega

/-- Unconditional non-degenerate witness showing that nontrivial `DepthFiveCircuit`s satisfying
`HasFormalDegreeLe 2`, `HasUpperArityLe 1`, nonempty `highRankTerms 1`, and computing a nonzero
polynomial exist over `ZMod 2`. -/
theorem depthFiveCircuit_nonempty_witness :
    ∃ c : DepthFiveCircuit (ZMod 2) (Fin 4),
      c.polynomial = X 0 * X 1 + X 2 * X 3 ∧
      c.polynomial ≠ 0 ∧
      c.HasFormalDegreeLe 2 ∧
      c.HasUpperArityLe 1 ∧
      (c.highRankTerms 1).Nonempty ∧
      0 < c.size := by
  let T0 : AffineProdTerm (ZMod 2) (Fin 4) :=
    ⟨2, fun i => ⟨fun v => if v = (if i = 0 then (0 : Fin 4) else 1) then 1 else 0, 0⟩⟩
  let T1 : AffineProdTerm (ZMod 2) (Fin 4) :=
    ⟨2, fun i => ⟨fun v => if v = (if i = 0 then (2 : Fin 4) else 3) then 1 else 0, 0⟩⟩
  let c : DepthFiveCircuit (ZMod 2) (Fin 4) :=
    { lower := 2
      middle := 1
      upper := 1
      lowerTerm := fun idx => if idx = 0 then T0 else T1
      middleCoeff := fun _ _ => 1
      upperArity := fun _ => 1
      upperInputs := fun _ _ => 0
      outCoeff := fun _ => 1 }
  have hpoly : c.polynomial = X 0 * X 1 + X 2 * X 3 := by
    simp only [c, DepthFiveCircuit.polynomial_eq_sum, DepthFiveCircuit.upperPoly_eq_prod,
      DepthFiveCircuit.middlePoly_eq_sum, DepthFiveCircuit.lowerPoly_eq_polynomial,
      Fin.sum_univ_one, Fin.prod_univ_one, Fin.sum_univ_two, Fin.sum_univ_four, T0, T1,
      AffineProdTerm.polynomial_eq_prod, AffineForm.polynomial_eq_sum, map_one, one_mul]
    simp
  have hne : c.polynomial ≠ 0 := by
    rw [hpoly]
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) h0
    simp at hev
  have hrank : 1 < T0.rank := by
    rw [AffineProdTerm.rank_eq_finrank]
    have hli : LinearIndependent (ZMod 2) fun i : Fin 2 => (T0.factors i).lin := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg (if i = 0 then (0 : Fin 4) else 1)
      fin_cases i
      · simpa [T0, Fin.sum_univ_two] using h0
      · simpa [T0, Fin.sum_univ_two] using h0
    have hfr := finrank_span_eq_card hli
    rw [Fintype.card_fin] at hfr
    have heq : Submodule.span (ZMod 2) (Set.range fun i : Fin 2 => (T0.factors i).lin) =
        Submodule.span (ZMod 2) (Set.range fun i : Fin T0.deg => (T0.factors i).lin) := rfl
    rw [← heq, hfr]
    norm_num
  refine ⟨c, hpoly, hne, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 2, fun j i _ => ?_, fun t _ => by simp [c]⟩
    fin_cases i <;> rfl
  · intro _; exact le_rfl
  · refine ⟨0, ?_⟩
    rw [DepthFiveCircuit.mem_highRankTerms_iff]
    exact hrank
  · simp [c, DepthFiveCircuit.size_eq_add]

end NonVacuity

end Papers.arxiv_1507_00177
