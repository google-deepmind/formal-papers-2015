module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M.
   Martin, "A Combinatorial Model of Interference in Frequency Hopping Schemes",
   arXiv:1508.02570 (v1), https://arxiv.org/abs/1508.02570v1. Original paper copyright (c) 2015
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1508_02570.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise Hamming Correlation Bounds and Optimality

This module proves the pairwise periodic Hamming correlation bounds and optimality reductions for
frequency hopping sequences and frequency hopping schemes.

## Main declarations

* `Papers.arxiv_1508_02570.sum_periodicHammingCorr_eq_sum_card_mul`,
  `Papers.arxiv_1508_02570.sum_periodicAutoCorr_Ico_add_length`: symbol-multiplicity correlation
  sum identities over all cyclic shifts.
* `Papers.arxiv_1508_02570.lempel_greenberger_bound_one`,
  `Papers.arxiv_1508_02570.lempel_greenberger_bound_one_ceil`: Lempel-Greenberger lower bound on
  maximum out-of-phase Hamming auto-correlation (Lemma 2.3, Equation (2), `main.tex:192-197`).
* `Papers.arxiv_1508_02570.lempel_greenberger_bound_two`: Lempel-Greenberger lower bound on
  combined pairwise correlation for sequence pairs of length `p ^ n - 1` over alphabets of size
  `p ^ i` (from v1; retained alongside the v2 results).
* `Papers.arxiv_1508_02570.peng_fan_alphabet_pos`,
  `Papers.arxiv_1508_02570.peng_fan_bound_real`,
  `Papers.arxiv_1508_02570.peng_fan_bound`: Peng-Fan lower bound on the maximum periodic Hamming
  correlation of a `(v, k, m)`-frequency hopping scheme (Lemma 2.4, Equation (4),
  `main.tex:214-221`).
* `Papers.arxiv_1508_02570.IsLGOptimalSeq`, `Papers.arxiv_1508_02570.IsLGOptimalPair`,
  `Papers.arxiv_1508_02570.IsPengFanOptimal`,
  `Papers.arxiv_1508_02570.peng_fan_bound_one_eq_lempel_greenberger_ceil`,
  `Papers.arxiv_1508_02570.isPengFanOptimal_singleton_iff_isLGOptimalSeq`,
  `Papers.arxiv_1508_02570.peng_fan_bound_two_eq_lempel_greenberger_two`,
  `Papers.arxiv_1508_02570.isPengFanOptimal_pair_iff_isLGOptimalPair`: optimality predicates
  (`main.tex:223-226`) and the reduction of Peng-Fan optimality at `k = 1` and `k = 2` to
  Lempel-Greenberger optimality, together with concrete optimal frequency hopping witnesses over
  `ZMod 3` and `ZMod 2`.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 192–226): Section 2.2,
  Lemma 2.3 (Equation (2), `main.tex:192-197`), Lemma 2.4 (Equation (4), `main.tex:214-221`), and
  optimality definitions (`main.tex:223-226`).

## Formalization notes

* `lempel_greenberger_bound_two`, `IsLGOptimalPair`, and the `k = 2` Peng-Fan optimality reduction
  correspond to the second Lempel-Greenberger bound present in the earlier `v1` preprint revision
  (omitted in `v2`) and are retained here as proved companions.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Symbol-Multiplicity Correlation Sum Identities and Discrete Convexity -/

private lemma periodicShift_val_comm {v : ℕ} (i τ : Fin v) :
    periodicShift τ.1 i = periodicShift i.1 τ := by
  ext
  simp [Nat.add_comm]

private lemma sum_card_filter_eq {v : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (X : Fin v → F) :
    ∑ f : F, (Finset.univ.filter (X · = f)).card = v := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Summing `periodicHammingCorr X Y τ` across all `v` cyclic shifts `0 ≤ τ < v` equals the inner
product of the channel-multiplicity profiles of `X` and `Y`. -/
theorem sum_periodicHammingCorr_eq_sum_card_mul {v : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (X Y : Fin v → F) :
    ∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ =
      ∑ f : F, (Finset.univ.filter (X · = f)).card *
        (Finset.univ.filter (Y · = f)).card := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [periodicHammingCorr_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  have hshift :
      ∑ i : Fin v, ∑ τ : Fin v, (if X i = Y (periodicShift τ.1 i) then 1 else 0) =
        ∑ i : Fin v, ∑ j : Fin v, (if X i = Y j then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm :
        (∑ τ : Fin v, if X i = Y (periodicShift τ.1 i) then 1 else 0) =
          ∑ τ : Fin v, if X i = Y (periodicShiftEquiv i.1 τ) then 1 else 0 := by
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [periodicShiftEquiv_apply, periodicShift_val_comm]
    rw [hcomm]
    exact Equiv.sum_comp (periodicShiftEquiv i.1) (fun j ↦ if X i = Y j then 1 else 0)
  rw [hshift]
  symm
  calc
    ∑ f : F, (∑ i : Fin v, if X i = f then 1 else 0) *
        (∑ j : Fin v, if Y j = f then 1 else 0)
      = ∑ f : F, ∑ i : Fin v, ∑ j : Fin v,
          (if X i = f then 1 else 0) * (if Y j = f then 1 else 0) := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
    _ = ∑ i : Fin v, ∑ j : Fin v, ∑ f : F,
          (if X i = f then 1 else 0) * (if Y j = f then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
    _ = ∑ i : Fin v, ∑ j : Fin v, (if X i = Y j then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single (X i)]
          · by_cases h : X i = Y j <;> simp [h, eq_comm]
          · intro f _ hf
            simp [Ne.symm hf]
          · intro hmem
            exact (hmem (Finset.mem_univ (X i))).elim

/-- For `1 ≤ v`, summing out-of-phase auto-correlations `periodicAutoCorr X τ` over `1 ≤ τ < v`
plus the in-phase value `v` equals the sum of squared channel multiplicities of `X`. -/
theorem sum_periodicAutoCorr_Ico_add_length {v : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (hv : 1 ≤ v) (X : Fin v → F) :
    ∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ + v =
      ∑ f : F, (Finset.univ.filter (X · = f)).card ^ 2 := by
  have hrange : Finset.range v = insert 0 (Finset.Ico 1 v) := by
    ext τ
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Ico 1 v := by simp
  have hsum := sum_periodicHammingCorr_eq_sum_card_mul X X
  simp only [← periodicAutoCorr_apply, ← sq] at hsum
  rw [hrange, Finset.sum_insert hnotmem, periodicAutoCorr_zero, add_comm] at hsum
  exact hsum

private lemma int_sub_mul_sub_succ_nonneg (c q : ℤ) :
    0 ≤ (c - q) * (c - (q + 1)) := by
  rcases le_or_gt c q with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private lemma int_linear_le_sq (c q : ℤ) :
    (2 * q + 1) * c - q * (q + 1) ≤ c ^ 2 := by
  have h := int_sub_mul_sub_succ_nonneg c q
  have hexp : (c - q) * (c - (q + 1)) = c ^ 2 - ((2 * q + 1) * c - q * (q + 1)) := by ring
  linarith

private lemma sum_sq_ge_of_card {F : Type*} [Fintype F] (c : F → ℤ) (q : ℤ) :
    (2 * q + 1) * (∑ f : F, c f) - (Fintype.card F : ℤ) * q * (q + 1) ≤
      ∑ f : F, c f ^ 2 := by
  have hsum :
      ∑ f : F, ((2 * q + 1) * c f - q * (q + 1)) ≤ ∑ f : F, c f ^ 2 :=
    Finset.sum_le_sum fun f _ ↦ int_linear_le_sq (c f) q
  have hlhs :
      ∑ f : F, ((2 * q + 1) * c f - q * (q + 1)) =
        (2 * q + 1) * (∑ f : F, c f) - (Fintype.card F : ℤ) * q * (q + 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  linarith

/-! ### Lempel-Greenberger Bound I -/

private lemma sum_periodicAutoCorr_Ico_le {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) :
    ∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ ≤ (v - 1) * maxAutoCorr X := by
  calc
    ∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ
      ≤ ∑ _τ ∈ Finset.Ico 1 v, maxAutoCorr X :=
        Finset.sum_le_sum fun τ hτ ↦
          periodicAutoCorr_le_maxAutoCorr X (Finset.mem_Ico.mp hτ).1 (Finset.mem_Ico.mp hτ).2
    _ = (v - 1) * maxAutoCorr X := by simp [Nat.card_Ico]

private lemma lempel_greenberger_bound_one_int {v m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (hv : 1 ≤ v) (hF : Fintype.card F = m) (X : Fin v → F) :
    ((v : ℤ) - (v % m : ℕ)) * ((v : ℤ) + (v % m : ℕ) - m) ≤
      (m : ℤ) * ((v : ℤ) - 1) * (maxAutoCorr X : ℤ) := by
  let c : F → ℤ := fun f ↦ ((Finset.univ.filter (X · = f)).card : ℤ)
  set q : ℤ := ((v / m : ℕ) : ℤ) with hq_def
  set r : ℤ := ((v % m : ℕ) : ℤ) with hr_def
  have hdiv : (m : ℤ) * q + r = v := by
    rw [hq_def, hr_def]
    exact_mod_cast Nat.div_add_mod v m
  have hc_sum : ∑ f : F, c f = v := by
    dsimp [c]
    exact_mod_cast sum_card_filter_eq X
  have hc_sq :
      ∑ f : F, c f ^ 2 = (∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ : ℕ) + (v : ℤ) := by
    dsimp [c]
    exact_mod_cast (sum_periodicAutoCorr_Ico_add_length hv X).symm
  have hupper_nat := sum_periodicAutoCorr_Ico_le X
  have hupper :
      ∑ f : F, c f ^ 2 - v ≤ ((v : ℤ) - 1) * (maxAutoCorr X : ℤ) := by
    have hcast :
        ((∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ : ℕ) : ℤ) ≤
          (((v - 1 : ℕ) : ℤ)) * (maxAutoCorr X : ℤ) := by
      exact_mod_cast hupper_nat
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
    rw [hv1] at hcast
    linarith
  have hlower := sum_sq_ge_of_card c q
  rw [hF, hc_sum] at hlower
  have hm_nonneg : (0 : ℤ) ≤ m := by positivity
  have hmul :
      (m : ℤ) * ((2 * q + 1) * (v : ℤ) - (m : ℤ) * q * (q + 1) - v) ≤
        (m : ℤ) * ((v : ℤ) - 1) * (maxAutoCorr X : ℤ) := by
    have hstep :
        (2 * q + 1) * (v : ℤ) - (m : ℤ) * q * (q + 1) - v ≤
          ((v : ℤ) - 1) * (maxAutoCorr X : ℤ) := by linarith
    have hmstep := mul_le_mul_of_nonneg_left hstep hm_nonneg
    linarith
  have halg :
      (m : ℤ) * ((2 * q + 1) * (v : ℤ) - (m : ℤ) * q * (q + 1) - v) =
        ((v : ℤ) - r) * ((v : ℤ) + r - m) := by
    have hr : r = (v : ℤ) - (m : ℤ) * q := by linarith
    rw [hr]
    ring
  linarith

/-- Lemma 2.3, Equation (2) (`main.tex:192-197`), first Lempel-Greenberger bound: for every
sequence `X` of length `v ≥ 2` over a finite alphabet `F` of cardinality `m ≥ 1`, with `r = v % m`,
the maximum out-of-phase auto-correlation satisfies
`((v - r) * (v + r - m)) / (m * (v - 1)) ≤ maxAutoCorr X`. -/
theorem lempel_greenberger_bound_one {v m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (hv : 2 ≤ v) (hm : 1 ≤ m) (hF : Fintype.card F = m) (X : Fin v → F) :
    (((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) / ((m : ℝ) * ((v : ℝ) - 1)) ≤
      (maxAutoCorr X : ℝ) := by
  have hint := lempel_greenberger_bound_one_int (by omega) hF X
  have hreal :
      (((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) ≤
        (m : ℝ) * ((v : ℝ) - 1) * (maxAutoCorr X : ℝ) := by
    exact_mod_cast hint
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hv_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((v : ℝ) - 1) := mul_pos hm_pos hv_pos
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Ceiling form of the first Lempel-Greenberger auto-correlation lower bound. -/
theorem lempel_greenberger_bound_one_ceil {v m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (hv : 2 ≤ v) (hm : 1 ≤ m) (hF : Fintype.card F = m) (X : Fin v → F) :
    ⌈(((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) / ((m : ℝ) * ((v : ℝ) - 1))⌉ ≤
      (maxAutoCorr X : ℤ) :=
  Int.ceil_le.mpr (by exact_mod_cast lempel_greenberger_bound_one hv hm hF X)

/-! ### Lempel-Greenberger Bound II -/

private lemma sum_periodicHammingCorr_range_le {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) :
    ∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ ≤ v * maxCrossCorr X Y := by
  calc
    ∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ
      ≤ ∑ _τ ∈ Finset.range v, maxCrossCorr X Y :=
        Finset.sum_le_sum fun τ hτ ↦
          periodicHammingCorr_le_maxCrossCorr X Y (Finset.mem_range.mp hτ)
    _ = v * maxCrossCorr X Y := by simp

private lemma prime_pow_params {p n i v : ℕ} (hv_eq : v = p ^ n - 1) (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hin : i ≤ n) :
    2 ≤ p ∧ 2 ≤ p ^ i ∧ 1 ≤ p ^ (n - i) ∧ p ^ i * p ^ (n - i) = v + 1 ∧
      2 ≤ (p ^ i - 1) * p ^ (n - i) := by
  have hn1 : 1 ≤ n := le_trans hi1 hin
  have hp2 : 2 ≤ p := by
    rcases p with _ | _ | p
    · have h0 : 0 ^ n = 0 := Nat.zero_pow (by omega)
      omega
    · simp at hv_eq
      omega
    · omega
  have hm2 : 2 ≤ p ^ i := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := by simp [hp2]
      _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) hi1
  have hq1 : 1 ≤ p ^ (n - i) := Nat.one_le_pow _ _ (by omega)
  have hprod : p ^ i * p ^ (n - i) = v + 1 := by
    rw [← pow_add, Nat.add_sub_of_le hin]
    omega
  have hmq2 : 2 ≤ (p ^ i - 1) * p ^ (n - i) := by
    rcases Nat.eq_or_lt_of_le hm2 with hm_eq | hm_gt
    · rw [← hm_eq] at hprod ⊢
      omega
    · calc
        2 = 2 * 1 := rfl
        _ ≤ (p ^ i - 1) * p ^ (n - i) := Nat.mul_le_mul (by omega) hq1
  exact ⟨hp2, hm2, hq1, hprod, hmq2⟩

/-- Second Lempel-Greenberger bound: for any pair of sequences `X, Y` of length
`v = p ^ n - 1 ≥ 2` over an alphabet `F` of size `p ^ i` (`1 ≤ i ≤ n`), the combined pairwise
correlation satisfies `p ^ (n - i) ≤ maxPairCorr X Y`. -/
theorem lempel_greenberger_bound_two {p n i v : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    (hv_eq : v = p ^ n - 1) (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hF : Fintype.card F = p ^ i) (X Y : Fin v → F) :
    p ^ (n - i) ≤ maxPairCorr X Y := by
  obtain ⟨_, hm2, hq1, hprod_nat, hmq2_nat⟩ := prime_pow_params hv_eq hv hi1 hin
  let m_nat : ℕ := p ^ i
  let q_nat : ℕ := p ^ (n - i)
  let m : ℤ := (m_nat : ℤ)
  let q : ℤ := (q_nat : ℤ)
  let M : ℤ := (maxPairCorr X Y : ℤ)
  have hprod : m * q = (v : ℤ) + 1 := by
    dsimp [m, q, m_nat, q_nat]
    exact_mod_cast hprod_nat
  have hmq2 : (2 : ℤ) ≤ (m - 1) * q := by
    have hnat : 2 ≤ (m_nat - 1) * q_nat := hmq2_nat
    have hm1 : 1 ≤ m_nat := le_trans (by decide) hm2
    dsimp [m, q]
    zify [hm1] at hnat
    exact hnat
  let a : F → ℤ := fun f ↦ ((Finset.univ.filter (X · = f)).card : ℤ)
  let b : F → ℤ := fun f ↦ ((Finset.univ.filter (Y · = f)).card : ℤ)
  let c : F → ℤ := fun f ↦ a f + b f
  have ha_sum : ∑ f : F, a f = v := by dsimp [a]; exact_mod_cast sum_card_filter_eq X
  have hb_sum : ∑ f : F, b f = v := by dsimp [b]; exact_mod_cast sum_card_filter_eq Y
  have hc_sum : ∑ f : F, c f = 2 * (v : ℤ) := by
    dsimp [c]
    rw [Finset.sum_add_distrib, ha_sum, hb_sum]
    ring
  have ha_sq : ∑ f : F, a f ^ 2 - v ≤ ((v : ℤ) - 1) * M := by
    have h1 : ∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ ≤ (v - 1) * maxPairCorr X Y :=
      le_trans (sum_periodicAutoCorr_Ico_le X)
        (Nat.mul_le_mul_left _ (maxAutoCorr_left_le_maxPairCorr X Y))
    have h2 : ∑ f : F, a f ^ 2 =
        ((∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ : ℕ) : ℤ) + v := by
      dsimp [a]
      exact_mod_cast (sum_periodicAutoCorr_Ico_add_length (by omega) X).symm
    have h3 : ((∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr X τ : ℕ) : ℤ) ≤
        ((v - 1 : ℕ) : ℤ) * M := by dsimp [M]; exact_mod_cast h1
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
    rw [hv1] at h3
    linarith
  have hb_sq : ∑ f : F, b f ^ 2 - v ≤ ((v : ℤ) - 1) * M := by
    have h1 : ∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr Y τ ≤ (v - 1) * maxPairCorr X Y :=
      le_trans (sum_periodicAutoCorr_Ico_le Y)
        (Nat.mul_le_mul_left _ (maxAutoCorr_right_le_maxPairCorr X Y))
    have h2 : ∑ f : F, b f ^ 2 =
        ((∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr Y τ : ℕ) : ℤ) + v := by
      dsimp [b]
      exact_mod_cast (sum_periodicAutoCorr_Ico_add_length (by omega) Y).symm
    have h3 : ((∑ τ ∈ Finset.Ico 1 v, periodicAutoCorr Y τ : ℕ) : ℤ) ≤
        ((v - 1 : ℕ) : ℤ) * M := by dsimp [M]; exact_mod_cast h1
    have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
    rw [hv1] at h3
    linarith
  have hab : ∑ f : F, a f * b f ≤ (v : ℤ) * M := by
    have h1 : ∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ ≤ v * maxPairCorr X Y :=
      le_trans (sum_periodicHammingCorr_range_le X Y)
        (Nat.mul_le_mul_left _ (maxCrossCorr_le_maxPairCorr X Y))
    have h2 : ∑ f : F, a f * b f =
        ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ) := by
      dsimp [a, b]
      exact_mod_cast (sum_periodicHammingCorr_eq_sum_card_mul X Y).symm
    have h3 : ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ) ≤
        (v : ℤ) * M := by dsimp [M]; exact_mod_cast h1
    linarith
  have hc_sq_expand :
      ∑ f : F, c f ^ 2 = ∑ f : F, a f ^ 2 + ∑ f : F, b f ^ 2 + 2 * ∑ f : F, a f * b f := by
    dsimp [c]
    have hpt : ∀ f : F, (a f + b f) ^ 2 = (a f ^ 2 + b f ^ 2) + 2 * (a f * b f) := fun _ ↦ by
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hupper : ∑ f : F, c f ^ 2 - 2 * (v : ℤ) ≤ (4 * (v : ℤ) - 2) * M := by
    linarith
  have hlower := sum_sq_ge_of_card c (2 * q - 1)
  have hF_int : (Fintype.card F : ℤ) = m := by dsimp [m]; exact_mod_cast hF
  rw [hF_int, hc_sum] at hlower
  have hv_eq_mq : (v : ℤ) = m * q - 1 := by linarith
  have hident :
      (2 * (2 * q - 1) + 1) * (2 * (m * q - 1)) - m * (2 * q - 1) * (2 * q - 1 + 1) -
          2 * (m * q - 1) =
        (4 * (m * q - 1) - 2) * (q - 1) + (2 * ((m - 1) * q) - 2) := by ring
  have hstrict : (4 * (v : ℤ) - 2) * (q - 1) < (4 * (v : ℤ) - 2) * M := by
    rw [hv_eq_mq] at hlower hupper ⊢
    linarith
  have hv_pos : 0 < 4 * (v : ℤ) - 2 := by omega
  have hqM : q - 1 < M := by
    by_contra hle
    push Not at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hv_pos)
    linarith
  have hq_le_M : q ≤ M := by omega
  dsimp [q, M] at hq_le_M
  exact_mod_cast hq_le_M

/-! ### The Peng-Fan Bound -/

private lemma peng_fan_bound_int {v k m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hS : IsFHS v k m S) (hvk : 2 ≤ v * k) :
    let I := (v * k) / m
    2 * (I : ℤ) * v * k - ((I : ℤ) + 1) * I * m ≤
      ((v * k : ℤ) - 1) * k * (maxSetCorr S : ℤ) := by
  intro I
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · simp at hvk
    · omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hvk
    · omega
  let a : (Fin v → F) → F → ℤ := fun X f ↦ ((Finset.univ.filter (X · = f)).card : ℤ)
  let c : F → ℤ := fun f ↦ ∑ X ∈ S, a X f
  have hc_sum : ∑ f : F, c f = (v : ℤ) * k := by
    dsimp [c]
    rw [Finset.sum_comm]
    have hX : ∀ X : Fin v → F, ∑ f : F, a X f = v := fun X ↦ by
      dsimp [a]; exact_mod_cast sum_card_filter_eq X
    simp [hX, hS.card_eq, mul_comm]
  have hc_sq :
      ∑ f : F, c f ^ 2 =
        ∑ X ∈ S, ∑ Y ∈ S, ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ) := by
    calc
      ∑ f : F, c f ^ 2
        = ∑ f : F, ∑ X ∈ S, ∑ Y ∈ S, a X f * a Y f := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            dsimp [c]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ X ∈ S, ∑ Y ∈ S, ∑ f : F, a X f * a Y f := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [Finset.sum_comm]
      _ = ∑ X ∈ S, ∑ Y ∈ S, ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ) := by
            refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
            dsimp [a]
            exact_mod_cast (sum_periodicHammingCorr_eq_sum_card_mul X Y).symm
  let H : ℤ := (maxSetCorr S : ℤ)
  have hrow : ∀ X ∈ S,
      (∑ Y ∈ S, ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ)) ≤
        (v : ℤ) + ((v : ℤ) * k - 1) * H := by
    intro X hX
    rw [← Finset.add_sum_erase S _ hX]
    have hdiag_nat :
        ∑ τ ∈ Finset.range v, periodicHammingCorr X X τ ≤ v + (v - 1) * maxSetCorr S := by
      have hrange : Finset.range v = insert 0 (Finset.Ico 1 v) := by
        ext τ
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp only [← periodicAutoCorr_apply, periodicAutoCorr_zero]
      have hle := le_trans (sum_periodicAutoCorr_Ico_le X)
        (Nat.mul_le_mul_left _ (maxAutoCorr_le_maxSetCorr hX))
      omega
    have hdiag :
        ((∑ τ ∈ Finset.range v, periodicHammingCorr X X τ : ℕ) : ℤ) ≤
          (v : ℤ) + ((v : ℤ) - 1) * H := by
      have hcast : ((∑ τ ∈ Finset.range v, periodicHammingCorr X X τ : ℕ) : ℤ) ≤
          (v : ℤ) + ((v - 1 : ℕ) : ℤ) * H := by dsimp [H]; exact_mod_cast hdiag_nat
      have hv_sub : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
      rwa [hv_sub] at hcast
    have hoff :
        (∑ Y ∈ S.erase X, ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ)) ≤
          ((k : ℤ) - 1) * (v : ℤ) * H := by
      have hterm : ∀ Y ∈ S.erase X,
          ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ) ≤ (v : ℤ) * H := by
        intro Y hY
        have hYS : Y ∈ S := Finset.mem_of_mem_erase hY
        have hXY : X ≠ Y := (Finset.ne_of_mem_erase hY).symm
        have hnat := le_trans (sum_periodicHammingCorr_range_le X Y)
          (Nat.mul_le_mul_left _ (maxCrossCorr_le_maxSetCorr hX hYS hXY))
        dsimp [H]
        exact_mod_cast hnat
      calc
        (∑ Y ∈ S.erase X, ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ))
          ≤ ∑ _Y ∈ S.erase X, (v : ℤ) * H := Finset.sum_le_sum hterm
        _ = ((S.erase X).card : ℤ) * ((v : ℤ) * H) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((k : ℤ) - 1) * (v : ℤ) * H := by
              rw [Finset.card_erase_of_mem hX, hS.card_eq]
              have hk_sub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [hk_sub]
              ring
    linarith [show ((v : ℤ) - 1) * H + ((k : ℤ) - 1) * (v : ℤ) * H =
      ((v : ℤ) * k - 1) * H by ring]
  have hupper : ∑ f : F, c f ^ 2 ≤ (v : ℤ) * k + ((v : ℤ) * k - 1) * k * H := by
    rw [hc_sq]
    calc
      ∑ X ∈ S, ∑ Y ∈ S, ((∑ τ ∈ Finset.range v, periodicHammingCorr X Y τ : ℕ) : ℤ)
        ≤ ∑ _X ∈ S, ((v : ℤ) + ((v : ℤ) * k - 1) * H) := Finset.sum_le_sum hrow
      _ = (k : ℤ) * ((v : ℤ) + ((v : ℤ) * k - 1) * H) := by
            rw [Finset.sum_const, hS.card_eq, nsmul_eq_mul]
      _ = (v : ℤ) * k + ((v : ℤ) * k - 1) * k * H := by ring
  have hlower := sum_sq_ge_of_card c (I : ℤ)
  rw [hS.card_alphabet, hc_sum] at hlower
  dsimp [H] at hupper
  linarith [show (2 * (I : ℤ) + 1) * ((v : ℤ) * k) - (m : ℤ) * (I : ℤ) * ((I : ℤ) + 1) -
      (v : ℤ) * k = 2 * (I : ℤ) * v * k - ((I : ℤ) + 1) * I * m by ring]

/-- In any `(v, k, m)`-frequency hopping scheme with `2 ≤ v * k`, the alphabet size `m` is positive
(`1 ≤ m`), ensuring that `I = (v * k) / m` in the Peng-Fan bound divides by a nonzero integer. -/
theorem peng_fan_alphabet_pos {v k m : ℕ} {F : Type*} [Fintype F]
    {S : Finset (Fin v → F)} (hS : IsFHS v k m S) (hvk : 2 ≤ v * k) : 1 ≤ m := by
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp at hvk
    · omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hvk
    · omega
  exact hS.one_le_alphabet_of_pos hv1 hk1

/-- Real-valued Peng-Fan lower bound (Lemma 2.4, Equation (4), `main.tex:214-221`) on the maximum
periodic Hamming correlation `maxSetCorr S` of a `(v, k, m)`-frequency hopping scheme with
`2 ≤ v * k`. -/
theorem peng_fan_bound_real {v k m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hS : IsFHS v k m S) (hvk : 2 ≤ v * k) :
    let I := (v * k) / m
    (2 * (I : ℝ) * v * k - ((I : ℝ) + 1) * I * m) / (((v * k : ℝ) - 1) * k) ≤
      (maxSetCorr S : ℝ) := by
  intro I
  have hint := peng_fan_bound_int hS hvk
  dsimp at hint
  have hreal :
      2 * (I : ℝ) * v * k - ((I : ℝ) + 1) * I * m ≤
        ((v * k : ℝ) - 1) * k * (maxSetCorr S : ℝ) := by
    exact_mod_cast hint
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hvk
    · omega
  have hvk_pos : (0 : ℝ) < (v * k : ℝ) - 1 := by
    have hvk' : (2 : ℝ) ≤ (v * k : ℕ) := by exact_mod_cast hvk
    push_cast at hvk'
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hden_pos : (0 : ℝ) < ((v * k : ℝ) - 1) * k := mul_pos hvk_pos hk_pos
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Lemma 2.4, Equation (4) (`main.tex:214-221`): integer ceiling Peng-Fan lower bound on
`maxSetCorr S` for a `(v, k, m)`-frequency hopping scheme with `2 ≤ v * k`. -/
theorem peng_fan_bound {v k m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (hS : IsFHS v k m S) (hvk : 2 ≤ v * k) :
    let I := (v * k) / m
    ⌈(2 * (I : ℝ) * v * k - ((I : ℝ) + 1) * I * m) / (((v * k : ℝ) - 1) * k)⌉ ≤
      (maxSetCorr S : ℤ) :=
  Int.ceil_le.mpr (by exact_mod_cast peng_fan_bound_real hS hvk)

/-! ### Optimality Predicates and Special-Case Reductions -/

/-- Section 2.2 (`main.tex:223-224`): optimality of a single frequency hopping sequence `X` with
respect to the Lempel-Greenberger auto-correlation bound over a frequency library of size `m`. -/
def IsLGOptimalSeq {v : ℕ} (m : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (X : Fin v → F) : Prop :=
  Fintype.card F = m ∧
    (maxAutoCorr X : ℤ) =
      ⌈(((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) / ((m : ℝ) * ((v : ℝ) - 1))⌉

theorem isLGOptimalSeq_def {v : ℕ} (m : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (X : Fin v → F) :
    IsLGOptimalSeq m X =
      (Fintype.card F = m ∧
        (maxAutoCorr X : ℤ) =
          ⌈(((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) /
            ((m : ℝ) * ((v : ℝ) - 1))⌉) := by rfl

@[simp]
theorem isLGOptimalSeq_iff {v m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {X : Fin v → F} :
    IsLGOptimalSeq m X ↔
      Fintype.card F = m ∧
        (maxAutoCorr X : ℤ) =
          ⌈(((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) /
            ((m : ℝ) * ((v : ℝ) - 1))⌉ := by rfl

/-- Optimality of a pair of frequency hopping sequences `X, Y` with respect to the second
Lempel-Greenberger bound `M(X, Y) = p ^ (n - i)`. -/
def IsLGOptimalPair {v : ℕ} (p n i : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (X Y : Fin v → F) : Prop :=
  Fintype.card F = p ^ i ∧ maxPairCorr X Y = p ^ (n - i)

theorem isLGOptimalPair_def {v : ℕ} (p n i : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (X Y : Fin v → F) :
    IsLGOptimalPair p n i X Y =
      (Fintype.card F = p ^ i ∧ maxPairCorr X Y = p ^ (n - i)) := by rfl

@[simp]
theorem isLGOptimalPair_iff {v p n i : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {X Y : Fin v → F} :
    IsLGOptimalPair p n i X Y ↔
      Fintype.card F = p ^ i ∧ maxPairCorr X Y = p ^ (n - i) := by rfl

/-- Section 2.2 (`main.tex:225-226`): optimality of a `(v, k, m)`-frequency hopping scheme `S`
with respect to the Peng-Fan bound. -/
def IsPengFanOptimal (v k m : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (S : Finset (Fin v → F)) : Prop :=
  let I := (v * k) / m
  IsFHS v k m S ∧
    (maxSetCorr S : ℤ) =
      ⌈(2 * (I : ℝ) * v * k - ((I : ℝ) + 1) * I * m) / (((v * k : ℝ) - 1) * k)⌉

theorem isPengFanOptimal_def (v k m : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (S : Finset (Fin v → F)) :
    IsPengFanOptimal v k m S =
      (let I := (v * k) / m
      IsFHS v k m S ∧
        (maxSetCorr S : ℤ) =
          ⌈(2 * (I : ℝ) * v * k - ((I : ℝ) + 1) * I * m) / (((v * k : ℝ) - 1) * k)⌉) := by rfl

@[simp]
theorem isPengFanOptimal_iff {v k m : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} :
    IsPengFanOptimal v k m S ↔
      (let I := (v * k) / m
      IsFHS v k m S ∧
        (maxSetCorr S : ℤ) =
          ⌈(2 * (I : ℝ) * v * k - ((I : ℝ) + 1) * I * m) / (((v * k : ℝ) - 1) * k)⌉) := by rfl

/-- At `k = 1`, the Peng-Fan ceiling lower bound coincides with the ceiling of the first
Lempel-Greenberger bound. -/
theorem peng_fan_bound_one_eq_lempel_greenberger_ceil {v m : ℕ} (hv : 2 ≤ v) (hm : 1 ≤ m) :
    ⌈(2 * (((v * 1) / m : ℕ) : ℝ) * v * (1 : ℕ) -
        ((((v * 1) / m : ℕ) : ℝ) + 1) * ((v * 1) / m : ℕ) * m) /
        (((v : ℝ) * (1 : ℕ) - 1) * (1 : ℕ))⌉ =
      ⌈(((v : ℝ) - (v % m : ℕ)) * ((v : ℝ) + (v % m : ℕ) - m)) /
        ((m : ℝ) * ((v : ℝ) - 1))⌉ := by
  congr 1
  rw [Nat.mul_one]
  have hdiv : (m : ℝ) * ((v / m : ℕ) : ℝ) + ((v % m : ℕ) : ℝ) = (v : ℝ) := by
    exact_mod_cast Nat.div_add_mod v m
  have hr : ((v % m : ℕ) : ℝ) = (v : ℝ) - (m : ℝ) * ((v / m : ℕ) : ℝ) := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hv_ne : (v : ℝ) - 1 ≠ 0 := by
    have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
    linarith
  rw [hr]
  push_cast
  field_simp
  ring

/-- A singleton scheme `{X}` (`2 ≤ v`, `1 ≤ m`) is optimal in the Peng-Fan bound if and only if `X`
is optimal in the first Lempel-Greenberger bound. -/
theorem isPengFanOptimal_singleton_iff_isLGOptimalSeq {v m : ℕ} {F : Type*}
    [Fintype F] [DecidableEq F] (hv : 2 ≤ v) (hm : 1 ≤ m) (X : Fin v → F) :
    IsPengFanOptimal v 1 m {X} ↔ IsLGOptimalSeq m X := by
  rw [isPengFanOptimal_iff, isLGOptimalSeq_iff]
  dsimp only
  rw [peng_fan_bound_one_eq_lempel_greenberger_ceil hv hm]
  simp

/-- At `k = 2`, `v = p ^ n - 1 ≥ 2`, and `m = p ^ i` (`1 ≤ i ≤ n`), the Peng-Fan ceiling lower
bound evaluates to `p ^ (n - i)`. -/
theorem peng_fan_bound_two_eq_lempel_greenberger_two {p n i v : ℕ}
    (hv_eq : v = p ^ n - 1) (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ⌈(2 * (((v * 2) / p ^ i : ℕ) : ℝ) * v * (2 : ℕ) -
        ((((v * 2) / p ^ i : ℕ) : ℝ) + 1) * ((v * 2) / p ^ i : ℕ) * (p ^ i : ℕ)) /
        (((v : ℝ) * (2 : ℕ) - 1) * (2 : ℕ))⌉ =
      (p ^ (n - i) : ℤ) := by
  obtain ⟨_, hm2, hq1, hprod_nat, hmq2_nat⟩ := prime_pow_params hv_eq hv hi1 hin
  set m : ℕ := p ^ i
  set q : ℕ := p ^ (n - i)
  have hI : (v * 2) / m = 2 * q - 1 := by
    have hdiv_eq : v * 2 = (m - 2) + m * (2 * q - 1) := by
      have hm_le : 2 ≤ m := hm2
      have hq_le : 1 ≤ 2 * q := by omega
      have hprod' : m * q = v + 1 := hprod_nat
      zify [hm_le, hq_le]
      have hprod_z : (m : ℤ) * (q : ℤ) = (v : ℤ) + 1 := by exact_mod_cast hprod'
      linarith
    rw [hdiv_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hsub : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hv_r : (v : ℝ) = (m : ℝ) * (q : ℝ) - 1 := by
    have hprod_r : (m : ℝ) * (q : ℝ) = (v : ℝ) + 1 := by exact_mod_cast hprod_nat
    linarith
  have hmq2_r : (2 : ℝ) ≤ ((m : ℝ) - 1) * (q : ℝ) := by
    have hcast : (2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (q : ℝ) := by exact_mod_cast hmq2_nat
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rwa [hm_sub] at hcast
  have hden_pos : (0 : ℝ) < ((v : ℝ) * (2 : ℕ) - 1) * (2 : ℕ) := by
    have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
    push_cast
    linarith
  change ⌈(2 * (((v * 2) / m : ℕ) : ℝ) * v * (2 : ℕ) -
      ((((v * 2) / m : ℕ) : ℝ) + 1) * ((v * 2) / m : ℕ) * (m : ℕ)) /
      (((v : ℝ) * (2 : ℕ) - 1) * (2 : ℕ))⌉ = (q : ℤ)
  rw [hI, Int.ceil_eq_iff, hsub]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by push_cast at hden_pos; exact hden_pos)]
    have hid :
        2 * (2 * (q : ℝ) - 1) * v * 2 - (2 * (q : ℝ) - 1 + 1) * (2 * (q : ℝ) - 1) * m -
          ((q : ℝ) - 1) * ((v * 2 - 1) * 2) =
        2 * (((m : ℝ) - 1) * (q : ℝ)) - 2 := by
      rw [hv_r]
      ring
    linarith
  · rw [div_le_iff₀ (by push_cast at hden_pos; exact hden_pos)]
    have hid :
        (q : ℝ) * ((v * 2 - 1) * 2) -
          (2 * (2 * (q : ℝ) - 1) * v * 2 - (2 * (q : ℝ) - 1 + 1) * (2 * (q : ℝ) - 1) * m) =
        2 * ((m : ℝ) * (q : ℝ)) + 2 * (q : ℝ) - 4 := by
      rw [hv_r]
      ring
    have hmq_ge : (3 : ℝ) ≤ (m : ℝ) * (q : ℝ) := by
      have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
      linarith
    linarith

/-- A distinct pair `{X, Y}` of length `v = p ^ n - 1 ≥ 2` over an alphabet of size `p ^ i`
(`1 ≤ i ≤ n`) is optimal in the Peng-Fan bound if and only if `(X, Y)` is an optimal pair in the
second Lempel-Greenberger bound. -/
theorem isPengFanOptimal_pair_iff_isLGOptimalPair {p n i v : ℕ} {F : Type*}
    [Fintype F] [DecidableEq F]
    (hv_eq : v = p ^ n - 1) (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hin : i ≤ n)
    {X Y : Fin v → F} (hXY : X ≠ Y) :
    IsPengFanOptimal v 2 (p ^ i) {X, Y} ↔ IsLGOptimalPair p n i X Y := by
  rw [isPengFanOptimal_iff, isLGOptimalPair_iff]
  dsimp only
  rw [peng_fan_bound_two_eq_lempel_greenberger_two hv_eq hv hi1 hin]
  rw [isFHS_iff, Finset.card_pair hXY, and_iff_left rfl, maxSetCorr_pair_of_ne hXY]
  exact and_congr_right fun _ ↦ by norm_cast

/-! ### Concrete Non-Degenerate Optimal Frequency Hopping Witnesses -/

/-- Identity frequency hopping sequence `(0, 1, 2)` of length `3` over `ZMod 3`. -/
def idSeqZMod3 : Fin 3 → ZMod 3 := fun t ↦ (t.1 : ZMod 3)

/-- Negated frequency hopping sequence `(0, 2, 1)` of length `3` over `ZMod 3`. -/
def negSeqZMod3 : Fin 3 → ZMod 3 := fun t ↦ -(t.1 : ZMod 3)

/-- `idSeqZMod3` has zero out-of-phase auto-correlation. -/
theorem maxAutoCorr_idSeqZMod3 : maxAutoCorr idSeqZMod3 = 0 := by
  simp only [maxAutoCorr_def, periodicAutoCorr_def, periodicHammingCorr_def, periodicShift_def]
  decide

/-- `idSeqZMod3` attains equality in the first Lempel-Greenberger bound over `ZMod 3`. -/
theorem isLGOptimalSeq_idSeqZMod3 : IsLGOptimalSeq 3 idSeqZMod3 := by
  rw [isLGOptimalSeq_iff]
  refine ⟨ZMod.card 3, ?_⟩
  rw [maxAutoCorr_idSeqZMod3]
  norm_num

/-- Singleton `{idSeqZMod3}` is Peng-Fan optimal as a `(3, 1, 3)`-FHS. -/
theorem isPengFanOptimal_singleton_idSeqZMod3 :
    IsPengFanOptimal 3 1 3 ({idSeqZMod3} : Finset (Fin 3 → ZMod 3)) :=
  (isPengFanOptimal_singleton_iff_isLGOptimalSeq (by decide) (by decide) idSeqZMod3).mpr
    isLGOptimalSeq_idSeqZMod3

/-- The pair `{idSeqZMod3, negSeqZMod3}` has maximum periodic Hamming correlation `1`. -/
theorem maxSetCorr_id_neg_ZMod3 :
    maxSetCorr ({idSeqZMod3, negSeqZMod3} : Finset (Fin 3 → ZMod 3)) = 1 := by
  rw [maxSetCorr_pair_of_ne (by decide)]
  simp only [maxPairCorr_def, maxAutoCorr_def, maxCrossCorr_def, periodicAutoCorr_def,
    periodicHammingCorr_def, periodicShift_def]
  decide

/-- `{idSeqZMod3, negSeqZMod3}` is Peng-Fan optimal as a `(3, 2, 3)`-FHS. -/
theorem isPengFanOptimal_id_neg_ZMod3 :
    IsPengFanOptimal 3 2 3 ({idSeqZMod3, negSeqZMod3} : Finset (Fin 3 → ZMod 3)) := by
  rw [isPengFanOptimal_iff]
  dsimp only
  have hne : idSeqZMod3 ≠ negSeqZMod3 := by decide
  rw [isFHS_iff]
  refine ⟨⟨ZMod.card 3, Finset.card_pair hne⟩, ?_⟩
  rw [maxSetCorr_id_neg_ZMod3]
  rw [eq_comm, Int.ceil_eq_iff]
  norm_num

/-- First binary m-sequence `![0, 0, 1]` of length `3 = 2 ^ 2 - 1` over `ZMod 2`. -/
def mSeq0ZMod2 : Fin 3 → ZMod 2 := ![0, 0, 1]

/-- Second binary m-sequence `![0, 1, 1]` of length `3 = 2 ^ 2 - 1` over `ZMod 2`. -/
def mSeq1ZMod2 : Fin 3 → ZMod 2 := ![0, 1, 1]

/-- `mSeq0ZMod2` is optimal in the first Lempel-Greenberger bound over `ZMod 2`. -/
theorem isLGOptimalSeq_mSeq0ZMod2 : IsLGOptimalSeq 2 mSeq0ZMod2 := by
  rw [isLGOptimalSeq_iff]
  have hcorr : maxAutoCorr mSeq0ZMod2 = 1 := by
    simp only [maxAutoCorr_def, periodicAutoCorr_def, periodicHammingCorr_def, periodicShift_def]
    decide
  refine ⟨ZMod.card 2, ?_⟩
  rw [hcorr, eq_comm, Int.ceil_eq_iff]
  norm_num

/-- `(mSeq0ZMod2, mSeq1ZMod2)` is an optimal pair in the second Lempel-Greenberger bound. -/
theorem isLGOptimalPair_mSeq_ZMod2 : IsLGOptimalPair 2 2 1 mSeq0ZMod2 mSeq1ZMod2 := by
  rw [isLGOptimalPair_iff]
  refine ⟨ZMod.card 2, ?_⟩
  simp only [maxPairCorr_def, maxAutoCorr_def, maxCrossCorr_def, periodicAutoCorr_def,
    periodicHammingCorr_def, periodicShift_def]
  decide

/-- `{mSeq0ZMod2, mSeq1ZMod2}` is Peng-Fan optimal as a `(3, 2, 2)`-FHS. -/
theorem isPengFanOptimal_mSeq_ZMod2 :
    IsPengFanOptimal 3 2 2 ({mSeq0ZMod2, mSeq1ZMod2} : Finset (Fin 3 → ZMod 2)) := by
  have hne : mSeq0ZMod2 ≠ mSeq1ZMod2 := by decide
  exact (isPengFanOptimal_pair_iff_isLGOptimalPair (p := 2) (n := 2) (i := 1)
    rfl (by decide) (by decide) (by decide) hne).mpr isLGOptimalPair_mSeq_ZMod2

end Papers.arxiv_1508_02570
