module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Taylor, "Alan M. Turing: The
   Applications of Probability to Cryptography", arXiv:1505.04714 (v2),
   https://arxiv.org/abs/1505.04714. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Theory of Repeats

Formalizes Chapter 2, Section 2.3 of Alan M. Turing's *The Applications of Probability to
Cryptography* (`arXiv:1505.04714v2`), covering:

1. The index of coincidence `∑ α, P α ^ 2` and its Cauchy–Schwarz / variance lower bound `1 / |ι|`
   with equality characterization (and `1 / 26` on `ZMod 26`).
2. The simple form of repeat theory (Section 2.3.1), cancellation of the binomial pattern count
   `R(N, n)`, and Turing's deciban scoring formula per `X` and per unit overlap.
3. The second simplified form of repeat theory (Section 2.3.2) for fixed repetition patterns such as
   `OXXXXO`.
4. The general form of repeat theory (Section 2.3.3), including the run-length distribution,
   normalization `HasSum (runLengthProb a) 1`, the exact algebraic factorization of Turing's
   16-letter repetition figure, Turing's second-difference inversion formula recovering actual
   `r`-gramme repeats `N_r` from apparent repeats `M_r`, and the circular self-comparison
   deciban formulas.

## Main declarations

- `Papers.arxiv_1505_04714.indexOfCoincidence`: index of coincidence `∑ α, P α ^ 2`.
- `Papers.arxiv_1505_04714.indexOfCoincidence_ge_inv_card`: lower bound `1 / |ι|` for any
  normalized distribution on a nonempty finite alphabet.
- `Papers.arxiv_1505_04714.indexOfCoincidence_eq_inv_card_iff`: equality holds iff `P` is uniform.
- `Papers.arxiv_1505_04714.simpleRepeatFactor`: Bayes factor `(26 β)^n ((26/25)(1 - β))^(N - n)`.
- `Papers.arxiv_1505_04714.simpleRepeatFactor_deciban`: Turing's deciban form in terms of `n` and
  overlap `N`.
- `Papers.arxiv_1505_04714.runLengthProb`: run-length probability `(∏ j < r, a j) * (1 - a r)`.
- `Papers.arxiv_1505_04714.hasSum_runLengthProb`: convergence of `∑' r, runLengthProb a r = 1`.
- `Papers.arxiv_1505_04714.turing_sixteen_letter_factorization`: exact algebraic decomposition of
  Turing's 16-letter repetition figure into 6 component factors.
- `Papers.arxiv_1505_04714.apparentRepeats_second_diff`: second-difference inversion recovering
  `N_r` from `M_r - 2 M_{r+1} + M_{r+2}`.
- `Papers.arxiv_1505_04714.circular_deciban_rpow`: equivalence between Turing's deciban formula
  `μ_r` and the normalized Bayes factor.

## Source correspondence

- `ApplicationsOfProbability.tex` Chapter 2, Section 2.3 (lines 536–830).

## Formalization notes

- In Section 2.3.1 (line 606), the overlap deciban term `10 log₁₀[(26/25) / (1 - β)]` is
  formalized as `10 * Real.logb 10 (26 * (1 - β) / 25)` in `simpleRepeatFactor_deciban`,
  matching the exact product on line 604 and the first sentence of line 606.
- In Section 2.3.3 (lines 769–774 and 811–822), `runLengthProb` uses the consistent 0-indexed
  convention `k_r = (∏ j < r, a j) * (1 - a r)` (matching lines 812, 816, 822 and the line 769
  footnote), and `hasSum_runLengthProb` assumes a uniform bound `0 ≤ a_j ≤ c < 1` so that
  `∏_{j < R} a_j → 0`.
-/

public section

open Filter Finset

namespace Papers.arxiv_1505_04714

/-! ### Index of Coincidence and Uniformity Bound -/

/-- The index of coincidence `∑ α, P α ^ 2` for a letter frequency distribution `P` on a finite
alphabet `ι`. -/
@[expose]
def indexOfCoincidence {ι : Type*} [Fintype ι] (P : ι → ℝ) : ℝ :=
  ∑ α, P α ^ 2

theorem indexOfCoincidence_def {ι : Type*} [Fintype ι] (P : ι → ℝ) :
    indexOfCoincidence P = ∑ α, P α ^ 2 := rfl

@[simp]
theorem indexOfCoincidence_apply {ι : Type*} [Fintype ι] (P : ι → ℝ) :
    indexOfCoincidence P = ∑ α, P α ^ 2 := rfl

private theorem indexOfCoincidence_sub_inv_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ} (hsum : ∑ α, P α = 1) :
    indexOfCoincidence P - 1 / (Fintype.card ι : ℝ) =
      ∑ α, (P α - 1 / (Fintype.card ι : ℝ)) ^ 2 := by
  set c : ℝ := 1 / (Fintype.card ι : ℝ)
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnc : (Fintype.card ι : ℝ) * c = 1 := mul_one_div_cancel hn
  calc
    indexOfCoincidence P - c
        = (∑ α, P α ^ 2) - 2 * c * (∑ α, P α) + ((Fintype.card ι : ℝ) * c) * c := by
          rw [indexOfCoincidence_apply, hsum, hnc]
          ring
    _ = ∑ α, (P α ^ 2 - 2 * c * P α + c ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    _ = ∑ α, (P α - c) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          ring

/-- For any probability distribution `P` on a nonempty finite alphabet `ι`, the index of
coincidence is at least `1 / |ι|`. -/
theorem indexOfCoincidence_ge_inv_card {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ} (hsum : ∑ α, P α = 1) :
    1 / (Fintype.card ι : ℝ) ≤ indexOfCoincidence P := by
  have hnonneg : 0 ≤ ∑ α, (P α - 1 / (Fintype.card ι : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun α _ ↦ sq_nonneg _
  linarith [indexOfCoincidence_sub_inv_card hsum]

/-- Equality `indexOfCoincidence P = 1 / |ι|` holds if and only if `P` is the uniform distribution
`α ↦ 1 / |ι|`. -/
theorem indexOfCoincidence_eq_inv_card_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {P : ι → ℝ} (hsum : ∑ α, P α = 1) :
    indexOfCoincidence P = 1 / (Fintype.card ι : ℝ) ↔
      ∀ α, P α = 1 / (Fintype.card ι : ℝ) := by
  rw [← sub_eq_zero, indexOfCoincidence_sub_inv_card hsum,
    Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

/-- On the 26-letter alphabet `ZMod 26`, the index of coincidence is at least `1 / 26`. -/
theorem indexOfCoincidence_zmod26_ge {P : ZMod 26 → ℝ} (hsum : ∑ α, P α = 1) :
    (1 / 26 : ℝ) ≤ indexOfCoincidence P := by
  simpa using indexOfCoincidence_ge_inv_card hsum

/-- On `ZMod 26`, the index of coincidence equals `1 / 26` iff every letter has frequency `1 / 26`.
-/
theorem indexOfCoincidence_zmod26_eq_iff {P : ZMod 26 → ℝ} (hsum : ∑ α, P α = 1) :
    indexOfCoincidence P = 1 / 26 ↔ ∀ α, P α = 1 / 26 := by
  simpa using indexOfCoincidence_eq_inv_card_iff hsum

/-! ### Section 2.3.1: Simple Form of Repeat Theory -/

/-- The Bayes factor `(26 β)^n * ((26 / 25)(1 - β))^(N - n)` in favour of a right fit when a
repetition figure of length `N` contains `n` repeats `X` and `N - n` non-repeats `O`. -/
@[expose]
noncomputable def simpleRepeatFactor (β : ℝ) (N n : ℕ) : ℝ :=
  (26 * β) ^ n * ((26 / 25) * (1 - β)) ^ (N - n)

theorem simpleRepeatFactor_def (β : ℝ) (N n : ℕ) :
    simpleRepeatFactor β N n = (26 * β) ^ n * ((26 / 25) * (1 - β)) ^ (N - n) := rfl

@[simp]
theorem simpleRepeatFactor_apply (β : ℝ) (N n : ℕ) :
    simpleRepeatFactor β N n = (26 * β) ^ n * ((26 / 25) * (1 - β)) ^ (N - n) := rfl

/-- In dividing the right-fit binomial probability by the wrong-fit binomial probability for `n ≤ N`
and `β ≠ 1`, the binomial coefficient `Nat.choose N n` cancels out, leaving `simpleRepeatFactor`. -/
theorem simpleRepeatFactor_eq_div {β : ℝ} {N n : ℕ} (hn : n ≤ N) (_hβ : β ≠ 1) :
    ((Nat.choose N n : ℝ) * β ^ n * (1 - β) ^ (N - n)) /
      ((Nat.choose N n : ℝ) * (1 / 26 : ℝ) ^ n * (25 / 26 : ℝ) ^ (N - n)) =
      simpleRepeatFactor β N n := by
  have hchoose : (Nat.choose N n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  rw [mul_assoc (Nat.choose N n : ℝ), mul_assoc (Nat.choose N n : ℝ),
    mul_div_mul_left _ _ hchoose, mul_div_mul_comm, ← div_pow, ← div_pow,
    simpleRepeatFactor_apply]
  congr 2 <;> ring

private theorem single_repeat_factor_X (β : ℝ) :
    β / (1 / 26 : ℝ) = 26 * β := by
  ring

private theorem single_repeat_factor_O (β : ℝ) :
    (1 - β) / (25 / 26 : ℝ) = (26 / 25) * (1 - β) := by
  ring

/-- Turing's deciban form for the simple repeat factor: `10 log₁₀(simpleRepeatFactor β N n)` splits
into a score per `X` plus a score per unit length `N` of overlap. -/
theorem simpleRepeatFactor_deciban {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {N n : ℕ} (hn : n ≤ N) :
    10 * Real.logb 10 (simpleRepeatFactor β N n) =
      (n : ℝ) * (10 * Real.logb 10 (25 * β / (1 - β))) +
        (N : ℝ) * (10 * Real.logb 10 (26 * (1 - β) / 25)) := by
  have h1 : 0 < 26 * β := by linarith
  have h2 : 0 < 26 * (1 - β) / 25 := by linarith
  have h2' : 0 < (26 / 25 : ℝ) * (1 - β) := by linarith
  have hsub : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hn
  have hdiv : (26 * β) / (26 * (1 - β) / 25) = 25 * β / (1 - β) := by
    have h1β : 1 - β ≠ 0 := by linarith
    field_simp
  rw [simpleRepeatFactor_apply,
    Real.logb_mul (pow_pos h1 n).ne' (pow_pos h2' (N - n)).ne',
    Real.logb_pow, Real.logb_pow, hsub]
  have hEq : (26 / 25 : ℝ) * (1 - β) = 26 * (1 - β) / 25 := by ring
  rw [hEq]
  have hlin :
      10 * ((n : ℝ) * Real.logb 10 (26 * β) +
        ((N : ℝ) - (n : ℝ)) * Real.logb 10 (26 * (1 - β) / 25)) =
      (n : ℝ) * (10 * (Real.logb 10 (26 * β) - Real.logb 10 (26 * (1 - β) / 25))) +
        (N : ℝ) * (10 * Real.logb 10 (26 * (1 - β) / 25)) := by
    ring
  rw [hlin, ← Real.logb_div h1.ne' h2.ne', hdiv]

/-! ### Section 2.3.2: Second Simplified Form of Repeat Theory -/

/-- Probability of the repetition pattern `OXXXXO` (four `X`s and two `O`s) in a wrong fit. -/
@[expose]
noncomputable def wrongHexagramOXXXXOProb : ℝ :=
  (1 / 26 : ℝ) ^ 4 * (25 / 26 : ℝ) ^ 2

theorem wrongHexagramOXXXXOProb_def :
    wrongHexagramOXXXXOProb = (1 / 26 : ℝ) ^ 4 * (25 / 26 : ℝ) ^ 2 := rfl

/-- Expected number of pairs among `N` hexagrams exhibiting a pattern of probability `p`. -/
@[expose]
def expectedHexagramOXXXXO (N : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose N 2 : ℝ) * p

theorem expectedHexagramOXXXXO_def (N : ℕ) (p : ℝ) :
    expectedHexagramOXXXXO N p = (Nat.choose N 2 : ℝ) * p := rfl

@[simp]
theorem expectedHexagramOXXXXO_apply (N : ℕ) (p : ℝ) :
    expectedHexagramOXXXXO N p = (Nat.choose N 2 : ℝ) * p := rfl

/-- Expressing `Nat.choose N 2` as `N(N - 1)/2` in the expected count of `OXXXXO` pairs. -/
theorem expectedHexagramOXXXXO_eq_mul_half {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    expectedHexagramOXXXXO N p = ((N : ℝ) * ((N : ℝ) - 1) / 2) * p := by
  rw [expectedHexagramOXXXXO_apply, Nat.choose_two_right,
    Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_pred_self N)) (by norm_num)]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub hN
  rw [Nat.cast_mul, hcast]
  norm_num

/-- Expected number of `OXXXXO` pairs among `N` random (wrong-fit) hexagrams. -/
theorem expectedHexagramOXXXXO_wrong (N : ℕ) :
    expectedHexagramOXXXXO N wrongHexagramOXXXXOProb =
      (Nat.choose N 2 : ℝ) * ((1 / 26 : ℝ) ^ 4 * (25 / 26 : ℝ) ^ 2) := rfl

/-! ### Section 2.3.3: General Form of Repeat Theory -/

/-- Run-length probability `k_r = a_0 a_1 ⋯ a_{r-1} (1 - a_r)` of obtaining exactly `r` consecutive
`X`s followed by an `O`. -/
@[expose]
def runLengthProb (a : ℕ → ℝ) (r : ℕ) : ℝ :=
  (∏ j ∈ Finset.range r, a j) * (1 - a r)

theorem runLengthProb_def (a : ℕ → ℝ) (r : ℕ) :
    runLengthProb a r = (∏ j ∈ Finset.range r, a j) * (1 - a r) := rfl

@[simp]
theorem runLengthProb_apply (a : ℕ → ℝ) (r : ℕ) :
    runLengthProb a r = (∏ j ∈ Finset.range r, a j) * (1 - a r) := rfl

/-- Partial sum telescoping identity `(1 - a_0) + a_0(1 - a_1) + ⋯ = 1 - ∏_{j < R} a_j`. -/
theorem sum_range_runLengthProb (a : ℕ → ℝ) (R : ℕ) :
    ∑ r ∈ Finset.range R, runLengthProb a r = 1 - ∏ j ∈ Finset.range R, a j := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, runLengthProb_apply, Finset.prod_range_succ]
    ring

private theorem prod_range_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (R : ℕ) :
    0 ≤ ∏ j ∈ Finset.range R, a j :=
  Finset.prod_nonneg fun j _ ↦ ha j

private theorem prod_range_le_pow {a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ c) (R : ℕ) :
    ∏ j ∈ Finset.range R, a j ≤ c ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (ha R).2 (ha R).1 (pow_nonneg ((ha 0).1.trans (ha 0).2) R)

/-- When the continuation probabilities `a_j` satisfy `0 ≤ a_j ≤ c < 1`, the run-length
probabilities `runLengthProb a r` are summable with sum `1`. -/
theorem hasSum_runLengthProb {a : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ c) :
    HasSum (runLengthProb a) 1 := by
  have hc0 : 0 ≤ c := (ha 0).1.trans (ha 0).2
  have hnonneg : ∀ r, 0 ≤ runLengthProb a r := fun r ↦
    mul_nonneg (prod_range_nonneg (fun j ↦ (ha j).1) r) (by linarith [(ha r).2])
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hprod : Tendsto (fun R ↦ ∏ j ∈ Finset.range R, a j) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc)
      (prod_range_nonneg fun j ↦ (ha j).1)
      (prod_range_le_pow ha)
  simp_rw [sum_range_runLengthProb]
  simpa using tendsto_const_nhds.sub hprod

/-- Exact algebraic factorization of Turing's 16-letter repetition figure
`none X X X X O | O | O | X O | X X X O | O | X X some` into the product of the six decomposed
factors on lines 738–761 of `ApplicationsOfProbability.tex`. -/
theorem turing_sixteen_letter_factorization (a c : ℕ → ℝ)
    (ha0 : 1 - a 0 ≠ 0) (ha2 : 1 - a 2 ≠ 0) :
    ((c 0 * c 1 * c 2 * c 3 * (1 - c 4)) / ((1 / 26 : ℝ) ^ 4 * (25 / 26))) *
      ((1 - a 0) / (25 / 26 : ℝ)) ^ 3 *
      ((a 0 * (1 - a 1)) / ((1 / 26 : ℝ) * (25 / 26))) *
      ((a 0 * a 1 * a 2 * (1 - a 3)) / ((1 / 26 : ℝ) ^ 3 * (25 / 26))) *
      ((a 0 * a 1) / ((1 / 26 : ℝ) ^ 2)) =
    (((c 0 * c 1 * c 2 * c 3 * (1 - c 4)) / ((1 / 26 : ℝ) ^ 4 * (25 / 26))) *
        ((1 - a 0) / (25 / 26 : ℝ)) ^ (-5 : ℤ)) *
      (((a 0 * (1 - a 1)) / ((1 / 26 : ℝ) * (25 / 26))) *
        ((1 - a 0) / (25 / 26 : ℝ)) ^ (-2 : ℤ)) *
      (((a 0 * a 1 * a 2 * (1 - a 3)) / ((1 / 26 : ℝ) ^ 3 * (25 / 26))) *
        ((1 - a 0) / (25 / 26 : ℝ)) ^ (-4 : ℤ)) *
      ((1 - a 0) / (1 - a 2)) *
      ((1 - a 0) / (25 / 26 : ℝ)) ^ (16 : ℕ) *
      (((a 0 * a 1 * (1 - a 2)) / ((1 / 26 : ℝ) ^ 2 * (25 / 26))) *
        ((1 - a 0) / (25 / 26 : ℝ)) ^ (-3 : ℤ)) := by
  have hu : (1 - a 0) / (25 / 26 : ℝ) ≠ 0 := div_ne_zero ha0 (by norm_num)
  rw [zpow_neg, zpow_neg, zpow_neg, zpow_neg]
  norm_cast
  field_simp

/-- Apparent number `M_r = ∑_{s ≥ r} (s - r + 1) N_s` of `r`-gramme repeats arising from actual
`s`-gramme repeat counts `N_s` supported below `R`. -/
@[expose]
def apparentRepeats (N_seq : ℕ → ℤ) (R r : ℕ) : ℤ :=
  ∑ s ∈ Finset.Ico r R, ((s - r + 1 : ℕ) : ℤ) * N_seq s

theorem apparentRepeats_def (N_seq : ℕ → ℤ) (R r : ℕ) :
    apparentRepeats N_seq R r = ∑ s ∈ Finset.Ico r R, ((s - r + 1 : ℕ) : ℤ) * N_seq s := rfl

@[simp]
theorem apparentRepeats_apply (N_seq : ℕ → ℤ) (R r : ℕ) :
    apparentRepeats N_seq R r = ∑ s ∈ Finset.Ico r R, ((s - r + 1 : ℕ) : ℤ) * N_seq s := rfl

private theorem ico_eq_insert_succ {r R : ℕ} (hr : r < R) :
    Finset.Ico r R = insert r (Finset.Ico (r + 1) R) := by
  ext s
  simp only [Finset.mem_Ico, Finset.mem_insert]
  omega

/-- First difference of apparent repeat counts: `M_r - M_{r+1} = ∑_{s ≥ r} N_s`. -/
theorem apparentRepeats_sub_succ (N_seq : ℕ → ℤ) (R r : ℕ) :
    apparentRepeats N_seq R r - apparentRepeats N_seq R (r + 1) =
      ∑ s ∈ Finset.Ico r R, N_seq s := by
  by_cases hr : r < R
  · have hr_not_mem : r ∉ Finset.Ico (r + 1) R := by simp
    rw [apparentRepeats_apply, apparentRepeats_apply, ico_eq_insert_succ hr,
      Finset.sum_insert hr_not_mem, Finset.sum_insert hr_not_mem]
    have hfirst : ((r - r + 1 : ℕ) : ℤ) * N_seq r = N_seq r := by simp
    rw [hfirst, add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : r + 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hcoeff : ((s - r + 1 : ℕ) : ℤ) = ((s - (r + 1) + 1 : ℕ) : ℤ) + 1 := by
      exact_mod_cast (show s - r + 1 = s - (r + 1) + 1 + 1 by omega)
    rw [hcoeff]
    ring
  · have h1 : Finset.Ico r R = ∅ := Finset.Ico_eq_empty hr
    have h2 : Finset.Ico (r + 1) R = ∅ := Finset.Ico_eq_empty (by omega)
    simp [apparentRepeats_apply, h1, h2]

/-- Turing's second-difference inversion formula: `M_r - 2 M_{r+1} + M_{r+2} = N_r`. -/
theorem apparentRepeats_second_diff (N_seq : ℕ → ℤ) (R r : ℕ) :
    apparentRepeats N_seq R r - 2 * apparentRepeats N_seq R (r + 1) +
      apparentRepeats N_seq R (r + 2) = if r < R then N_seq r else 0 := by
  have hdiff : apparentRepeats N_seq R r - 2 * apparentRepeats N_seq R (r + 1) +
      apparentRepeats N_seq R (r + 2) =
      (apparentRepeats N_seq R r - apparentRepeats N_seq R (r + 1)) -
        (apparentRepeats N_seq R (r + 1) - apparentRepeats N_seq R (r + 2)) := by ring
  rw [hdiff, apparentRepeats_sub_succ, apparentRepeats_sub_succ]
  split_ifs with hr
  · have hr_not_mem : r ∉ Finset.Ico (r + 1) R := by simp
    rw [ico_eq_insert_succ hr, Finset.sum_insert hr_not_mem]
    ring
  · have h1 : Finset.Ico r R = ∅ := Finset.Ico_eq_empty hr
    have h2 : Finset.Ico (r + 1) R = ∅ := Finset.Ico_eq_empty (by omega)
    simp [h1, h2]

/-- Circular self-comparison identity `N_0 + (M_1 - M_2) = L - M_1` for `L = Nat.choose N 2` and
`N_0 = L - 2 M_1 + M_2`, showing `L h = L - M_1` in Turing's normalization. -/
theorem circular_zero_repeats_add_tail (N : ℕ) (M₁ M₂ : ℤ) :
    let L : ℕ := Nat.choose N 2
    let N₀ : ℤ := (L : ℤ) - 2 * M₁ + M₂
    N₀ + (M₁ - M₂) = (L : ℤ) - M₁ := by
  dsimp only
  ring

/-- Equivalence between Turing's deciban score `μ_r = 10 log₁₀(26^{r+1} k_r / 25) + (r + 1) ν`
(with `ν = -10 log₁₀(26 (1 - a_0) / 25)`) and the normalized `r`-gramme Bayes factor. -/
theorem circular_deciban_rpow {a₀ k_r : ℝ} (_ha0 : 0 < a₀) (ha1 : a₀ < 1) (hk : 0 < k_r)
    (r : ℕ) :
    let ν : ℝ := -10 * Real.logb 10 (26 * (1 - a₀) / 25)
    let μ_r : ℝ := 10 * Real.logb 10 (26 ^ (r + 1) * k_r / 25) + (r + 1 : ℝ) * ν
    (10 : ℝ) ^ (μ_r / 10) =
      (k_r / ((1 / 26 : ℝ) ^ r * (25 / 26))) *
        ((1 - a₀) / (25 / 26 : ℝ)) ^ (-(r + 1 : ℤ)) := by
  dsimp only
  have h10 : (0 : ℝ) < 10 := by norm_num
  have harg1 : 0 < 26 ^ (r + 1) * k_r / 25 := by positivity
  have harg2 : 0 < 26 * (1 - a₀) / 25 := by linarith
  have hexp :
      (10 * Real.logb 10 (26 ^ (r + 1) * k_r / 25) +
        (r + 1 : ℝ) * (-10 * Real.logb 10 (26 * (1 - a₀) / 25))) / 10 =
      Real.logb 10 (26 ^ (r + 1) * k_r / 25) +
        (Real.logb 10 (26 * (1 - a₀) / 25)) * (-(r + 1 : ℝ)) := by
    ring
  rw [hexp, Real.rpow_add h10, Real.rpow_mul h10.le,
    Real.rpow_logb h10 (by norm_num) harg1, Real.rpow_logb h10 (by norm_num) harg2]
  have hbase : 26 * (1 - a₀) / 25 = (1 - a₀) / (25 / 26 : ℝ) := by ring
  have hpow : (1 / 26 : ℝ) ^ r * 26 ^ r = 1 := by
    rw [← mul_pow, one_div_mul_cancel (by norm_num), one_pow]
  have hquot : 26 ^ (r + 1) * k_r / 25 = k_r / ((1 / 26 : ℝ) ^ r * (25 / 26)) := by
    field_simp
    rw [pow_succ, mul_right_comm, mul_comm (26 ^ r), hpow, one_mul]
  have hrpow : ((1 - a₀) / (25 / 26 : ℝ)) ^ (-(r + 1 : ℝ)) =
      ((1 - a₀) / (25 / 26 : ℝ)) ^ (-(r + 1 : ℤ)) := by
    rw [← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  rw [hbase, hquot, hrpow]

end Papers.arxiv_1505_04714
