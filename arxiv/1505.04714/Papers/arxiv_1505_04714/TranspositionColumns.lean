module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Taylor, "Alan M. Turing: The
   Applications of Probability to Cryptography", arXiv:1505.04714 (v2),
   https://arxiv.org/abs/1505.04714. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Column-Bottom Probability in Irregular Columnar Transposition

Formalizes Chapter 2, Section 2.4.3 (*Another probability problem*) of Alan M. Turing's
*The Applications of Probability to Cryptography* (`arXiv:1505.04714v2`):

- For message length `L : ℕ` and key length `K : ℕ` (`1 ≤ K`, `K ≤ L`), each short column has
  length `D := L / K` (`1 ≤ D`) and there are `E := L % K` (`E < K`) long columns of length
  `D + 1`, with `D * K + E = L`.
- The arrangement of long versus short columns is modelled as an `E`-element subset
  `S ∈ (Finset.univ : Finset (Fin K)).powersetCard E`, with total count `Nat.choose K E`.
- The cumulative length of the first `w` columns (`w ≤ K`) is
  `colCumLen L K w S = (L / K) * w + (S.filter (fun j : Fin K ↦ j.1 < w)).card`.
- Whenever `colCumLen L K w S = m`, we have `(L / K) * w ≤ m ≤ (L / K + 1) * w` (equivalently
  `m / (D + 1) ≤ w ≤ m / D` over `ℚ` and `ℝ`), `(S.filter (fun j ↦ j.1 < w)).card = m - D * w`
  long columns, and `(D + 1) * w - m` short columns among the first `w` columns.
- Partitioning `Fin K` into `{j | j.1 < w}` and `{j | w ≤ j.1}` proves that for `w ≤ K` and
  `c ≤ E`, the number of `S ∈ powersetCard E` with `(S.filter (fun j ↦ j.1 < w)).card = c` equals
  `Nat.choose w c * Nat.choose (K - w) (E - c)` (and for all `c : ℕ` equals
  `binomInt w c * binomInt (K - w) ((E : ℤ) - c)`).
- Strict monotonicity of `colCumLen` in `w` (`1 ≤ D`) makes the column-bottom events pairwise
  disjoint across `w ∈ Finset.Icc 1 K`, yielding Turing's exact formula `columnBottomProb L K m`.
- All 11 worked cases in Turing's table (`L = 133`, `m = 45`, `10 ≤ K ≤ 20`, lines 1081–1103) are
  verified, including the simplified rational form `275 / 884` of `4950 / 15912` at `K = 18` and
  the `E = 0` regular-grid case at `K = 19`.

## Main declarations

- `Papers.arxiv_1505_04714.column_div_mod_props`: `D * K + E = L`, `E < K`, and `1 ≤ D`.
- `Papers.arxiv_1505_04714.colCumLen`: cumulative length of the first `w` transposition columns.
- `Papers.arxiv_1505_04714.colCumLen_bounds_nat`,
  `Papers.arxiv_1505_04714.colCumLen_bounds_rat`,
  `Papers.arxiv_1505_04714.colCumLen_bounds_real`: Turing's bounds `m / (D + 1) ≤ w ≤ m / D`.
- `Papers.arxiv_1505_04714.card_powersetCard_filter_card_lt`: hypergeometric fiber count
  `Nat.choose w c * Nat.choose (K - w) (E - c)` for `w ≤ K` and `c ≤ E`.
- `Papers.arxiv_1505_04714.pairwiseDisjoint_columnBottomFibers`: pairwise disjointness of the
  events `colCumLen L K w S = m` across `w ∈ Finset.Icc 1 K`.
- `Papers.arxiv_1505_04714.columnBottomWindow`: valid column-index range
  `m / (D + 1) ≤ w ≤ m / D` inside `1 ≤ w ≤ K`.
- `Papers.arxiv_1505_04714.columnBottomProb`: Turing's closed-form probability that the `m`-th
  letter lies at the bottom of a column.
- `Papers.arxiv_1505_04714.card_columnBottomArrangements_div_eq_columnBottomProb`: exact
  combinatorial derivation of `columnBottomProb` from the uniform distribution on `powersetCard E`.
- `Papers.arxiv_1505_04714.turing_table_L133_m45`: verification of all 11 worked cases for
  `L = 133`, `m = 45`, `K ∈ {10, ..., 20}`.

## Source correspondence

- `ApplicationsOfProbability.tex` Chapter 2, Section 2.4.3 (lines 1055–1104).

## Formalization notes

- At `L = 133, m = 45, K = 20` (`ApplicationsOfProbability.tex` line 1102), `D = 6`, `E = 13`, and
  the unique valid index `w = 7` has `m - D * w = 3` and `E - m + D * w = 10`, so the exact
  formula on line 1076 gives `C(7, 3) * C(13, 10) / C(20, 13) = 10010 / 77520 = 1001 / 7752 ≈
  0.12913`. In the handwritten calculation on line 1102, `C(13, 10) = C(13, 3) = 286` was written
  as `C(13, 4) = 715 = 5 * 143` (with `(35 * 715) / 77520 = 25025 / 77520 = 5005 / 15504 ≈ 0.323`
  recorded as `35 * 143 / 15504`, dropping a factor of `5` from both `715` and `77520`). We prove
  both the exact value `columnBottomProb 133 20 45 = 1001 / 7752` and the discrepancy witness
  `columnBottomProb_133_20_45_ne_turing_line1102`.
-/

public section

open Finset

namespace Papers.arxiv_1505_04714

/-! ### Short and Long Column Parameters -/

/-- Euclidean division decomposition of message length `L` by key length `K` (`1 ≤ K ≤ L`):
short column length `D = L / K` satisfies `1 ≤ D`, the number of long columns `E = L % K`
satisfies `E < K`, and `(L / K) * K + L % K = L`. -/
theorem column_div_mod_props {L K : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) :
    (L / K) * K + L % K = L ∧ L % K < K ∧ 1 ≤ L / K := by
  refine ⟨?_, Nat.mod_lt L (by omega), Nat.div_pos hKL (by omega)⟩
  rw [mul_comm]
  exact Nat.div_add_mod L K

/-- The uniform sample space of long-column arrangements: all `E`-element subsets of `Fin K`,
where `E = L % K`. -/
def longColumnSubsets (L K : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard (L % K)

lemma longColumnSubsets_def (L K : ℕ) :
    longColumnSubsets L K = (Finset.univ : Finset (Fin K)).powersetCard (L % K) := by
  unfold longColumnSubsets; rfl

/-- Total number of ways of arranging `E = L % K` long columns and `K - E` short columns is
`Nat.choose K (L % K)`. -/
@[simp]
theorem card_longColumnSubsets (L K : ℕ) :
    (longColumnSubsets L K).card = Nat.choose K (L % K) := by
  rw [longColumnSubsets_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ K`, the sample space `longColumnSubsets L K` is always nonempty (`1 ≤ C(K, L % K)`). -/
theorem card_longColumnSubsets_pos {L K : ℕ} (hK1 : 1 ≤ K) :
    0 < Nat.choose K (L % K) := by
  apply Nat.choose_pos
  exact Nat.le_of_lt (Nat.mod_lt L (by omega))

/-! ### Cumulative Column Length and Bounds on `w` -/

/-- Cumulative length of the first `w` columns in a transposition of length `L` and key length
`K`, given the subset `S : Finset (Fin K)` of long columns (each having length `L / K + 1`
instead of `L / K`). -/
def colCumLen (L K w : ℕ) (S : Finset (Fin K)) : ℕ :=
  (L / K) * w + (S.filter (fun j : Fin K ↦ j.1 < w)).card

lemma colCumLen_def (L K w : ℕ) (S : Finset (Fin K)) :
    colCumLen L K w S = (L / K) * w + (S.filter (fun j : Fin K ↦ j.1 < w)).card := by
  unfold colCumLen; rfl

@[simp]
theorem colCumLen_zero (L K : ℕ) (S : Finset (Fin K)) :
    colCumLen L K 0 S = 0 := by
  simp [colCumLen_def]

/-- Across all `K` columns, the cumulative length of any `S ∈ longColumnSubsets L K` equals `L`. -/
theorem colCumLen_full {L K : ℕ} {S : Finset (Fin K)} (hS : S ∈ longColumnSubsets L K) :
    colCumLen L K K S = L := by
  rw [longColumnSubsets_def, Finset.mem_powersetCard] at hS
  have hfilt : S.filter (fun j : Fin K ↦ j.1 < K) = S := by
    ext j
    simp
  rw [colCumLen_def, hfilt, hS.2, mul_comm]
  exact Nat.div_add_mod L K

private lemma card_prefix_fin {K w : ℕ} (hw : w ≤ K) :
    ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ j.1 < w)).card = w := by
  let f : Fin w ↪ Fin K := ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hw⟩, by
    intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hmap : (Finset.univ : Finset (Fin w)).map f =
      (Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ j.1 < w) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, f]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.2
    · intro hj
      exact ⟨⟨j.1, hj⟩, rfl⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_suffix_fin {K w : ℕ} (hw : w ≤ K) :
    ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ ¬ j.1 < w)).card = K - w := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin K))) (fun j : Fin K ↦ j.1 < w)
  rw [card_prefix_fin hw, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma card_filter_lt_le_w {K w : ℕ} (hw : w ≤ K) (S : Finset (Fin K)) :
    (S.filter (fun j : Fin K ↦ j.1 < w)).card ≤ w := by
  calc
    (S.filter (fun j : Fin K ↦ j.1 < w)).card
      ≤ ((Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ j.1 < w)).card := by
        refine Finset.card_le_card ?_
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.2
    _ = w := card_prefix_fin hw

/-- If `colCumLen L K w S = m` with `w ≤ K`, then `(L / K) * w ≤ m ≤ (L / K + 1) * w`, and the
number of long columns among the first `w` columns is `m - (L / K) * w` while the number of short
columns is `(L / K + 1) * w - m`. -/
theorem colCumLen_bounds_nat {L K w m : ℕ} (hw : w ≤ K) {S : Finset (Fin K)}
    (hm : colCumLen L K w S = m) :
    (L / K) * w ≤ m ∧ m ≤ (L / K + 1) * w ∧
      (S.filter (fun j : Fin K ↦ j.1 < w)).card = m - (L / K) * w ∧
      w - (S.filter (fun j : Fin K ↦ j.1 < w)).card = (L / K + 1) * w - m := by
  rw [colCumLen_def] at hm
  have hcard : (S.filter (fun j : Fin K ↦ j.1 < w)).card ≤ w := card_filter_lt_le_w hw S
  have hmul : (L / K + 1) * w = (L / K) * w + w := add_one_mul (L / K) w
  omega

/-- Rational-valued version of Turing's column-index inequality (line 1058): if
`colCumLen L K w S = m`, then `(m : ℚ) / (↑(L / K) + 1) ≤ w ∧ w ≤ (m : ℚ) / ↑(L / K)`. -/
theorem colCumLen_bounds_rat {L K w m : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) (hw : w ≤ K)
    {S : Finset (Fin K)} (hm : colCumLen L K w S = m) :
    (m : ℚ) / (↑(L / K) + 1) ≤ (w : ℚ) ∧ (w : ℚ) ≤ (m : ℚ) / ↑(L / K) := by
  obtain ⟨hlow, hhigh, _, _⟩ := colCumLen_bounds_nat hw hm
  have hD1 : 0 < L / K := (column_div_mod_props hK1 hKL).2.2
  have hD_pos : (0 : ℚ) < ↑(L / K) := Nat.cast_pos.mpr hD1
  have hD1_pos : (0 : ℚ) < ↑(L / K) + 1 := by linarith
  have hlow' : w * (L / K) ≤ m := by rw [mul_comm]; exact hlow
  have hhigh' : m ≤ w * (L / K + 1) := by rw [mul_comm]; exact hhigh
  constructor
  · rw [div_le_iff₀ hD1_pos]
    exact_mod_cast hhigh'
  · rw [le_div_iff₀ hD_pos]
    exact_mod_cast hlow'

/-- Real-valued version of Turing's column-index inequality (line 1058): if the `m`-th letter is
at the bottom of the `w`-th column (`colCumLen L K w S = m`), then
`(m : ℝ) / (↑(L / K) + 1) ≤ w ∧ w ≤ (m : ℝ) / ↑(L / K)`. -/
theorem colCumLen_bounds_real {L K w m : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) (hw : w ≤ K)
    {S : Finset (Fin K)} (hm : colCumLen L K w S = m) :
    (m : ℝ) / (↑(L / K) + 1) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (m : ℝ) / ↑(L / K) := by
  obtain ⟨hlow, hhigh, _, _⟩ := colCumLen_bounds_nat hw hm
  have hD1 : 0 < L / K := (column_div_mod_props hK1 hKL).2.2
  have hD_pos : (0 : ℝ) < ↑(L / K) := Nat.cast_pos.mpr hD1
  have hD1_pos : (0 : ℝ) < ↑(L / K) + 1 := by linarith
  have hlow' : w * (L / K) ≤ m := by rw [mul_comm]; exact hlow
  have hhigh' : m ≤ w * (L / K + 1) := by rw [mul_comm]; exact hhigh
  constructor
  · rw [div_le_iff₀ hD1_pos]
    exact_mod_cast hhigh'
  · rw [le_div_iff₀ hD_pos]
    exact_mod_cast hlow'

/-! ### Hypergeometric Fiber Cardinality -/

/-- Partitioning `Fin K` into the prefix `{j | j.1 < w}` of size `w` and the suffix
`{j | w ≤ j.1}` of size `K - w` shows that for `w ≤ K` and `c ≤ E`, the number of `E`-element
subsets `S` of `Fin K` having exactly `c` elements in `{j | j.1 < w}` equals
`Nat.choose w c * Nat.choose (K - w) (E - c)`. -/
theorem card_powersetCard_filter_card_lt {K E w c : ℕ} (hw : w ≤ K) (hcE : c ≤ E) :
    (((Finset.univ : Finset (Fin K)).powersetCard E).filter
      (fun S : Finset (Fin K) ↦ (S.filter (fun j : Fin K ↦ j.1 < w)).card = c)).card =
      Nat.choose w c * Nat.choose (K - w) (E - c) := by
  let A : Finset (Fin K) := (Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ j.1 < w)
  let B : Finset (Fin K) := (Finset.univ : Finset (Fin K)).filter (fun j : Fin K ↦ ¬ j.1 < w)
  have hcardA : A.card = w := card_prefix_fin hw
  have hcardB : B.card = K - w := card_suffix_fin hw
  have hdisjAB : Disjoint A B := Finset.disjoint_filter_filter_not _ _ _
  have hbij :
      (((Finset.univ : Finset (Fin K)).powersetCard E).filter
        (fun S : Finset (Fin K) ↦ (S.filter (fun j : Fin K ↦ j.1 < w)).card = c)).card =
        (A.powersetCard c ×ˢ B.powersetCard (E - c)).card := by
    refine Finset.card_bij
      (fun S _ ↦ (S.filter (fun j : Fin K ↦ j.1 < w), S.filter (fun j : Fin K ↦ ¬ j.1 < w)))
      ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rcases hS with ⟨hScard, hSc⟩
      simp only [Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨?_, hSc⟩, ⟨?_, ?_⟩⟩
      · intro j hj
        simp only [Finset.mem_filter] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2⟩
      · intro j hj
        simp only [Finset.mem_filter] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2⟩
      · have hpart := Finset.card_filter_add_card_filter_not
          (s := S) (fun j : Fin K ↦ j.1 < w)
        omega
    · intro S₁ _ S₂ _ hEq
      have h1 : S₁.filter (fun j : Fin K ↦ j.1 < w) = S₂.filter (fun j : Fin K ↦ j.1 < w) :=
        congrArg Prod.fst hEq
      have h2 : S₁.filter (fun j : Fin K ↦ ¬ j.1 < w) = S₂.filter (fun j : Fin K ↦ ¬ j.1 < w) :=
        congrArg Prod.snd hEq
      calc
        S₁ = S₁.filter (fun j : Fin K ↦ j.1 < w) ∪ S₁.filter (fun j : Fin K ↦ ¬ j.1 < w) :=
          (Finset.filter_union_filter_not_eq (p := fun j : Fin K ↦ j.1 < w) S₁).symm
        _ = S₂.filter (fun j : Fin K ↦ j.1 < w) ∪ S₂.filter (fun j : Fin K ↦ ¬ j.1 < w) := by
          rw [h1, h2]
        _ = S₂ := Finset.filter_union_filter_not_eq (p := fun j : Fin K ↦ j.1 < w) S₂
    · rintro ⟨U, V⟩ hUV
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hUV
      rcases hUV with ⟨⟨hUA, hUc⟩, ⟨hVB, hVc⟩⟩
      have hdisjUV : Disjoint U V := Disjoint.mono hUA hVB hdisjAB
      refine ⟨U ∪ V, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have hfiltU : (U ∪ V).filter (fun j : Fin K ↦ j.1 < w) = U := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hjUV, hjw⟩
            rcases hjUV with hjU | hjV
            · exact hjU
            · exact absurd hjw (Finset.mem_filter.mp (hVB hjV)).2
          · intro hjU
            exact ⟨Or.inl hjU, (Finset.mem_filter.mp (hUA hjU)).2⟩
        refine ⟨?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisjUV, hUc, hVc]
          omega
        · rw [hfiltU, hUc]
      · ext j <;> simp only [Finset.mem_filter, Finset.mem_union]
        · constructor
          · rintro ⟨hjUV, hjw⟩
            rcases hjUV with hjU | hjV
            · exact hjU
            · exact absurd hjw (Finset.mem_filter.mp (hVB hjV)).2
          · intro hjU
            exact ⟨Or.inl hjU, (Finset.mem_filter.mp (hUA hjU)).2⟩
        · constructor
          · rintro ⟨hjUV, hjnw⟩
            rcases hjUV with hjU | hjV
            · exact absurd (Finset.mem_filter.mp (hUA hjU)).2 hjnw
            · exact hjV
          · intro hjV
            exact ⟨Or.inr hjV, (Finset.mem_filter.mp (hVB hjV)).2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hcardA, hcardB]

/-- Cardinality of the fiber `{S ∈ longColumnSubsets L K | colCumLen L K w S = m}` for `w ≤ K`:
if `(L / K) * w ≤ m ≤ (L / K) * w + L % K`, it equals Turing's product
`Nat.choose w (m - (L / K) * w) * Nat.choose (K - w) (L % K + (L / K) * w - m)`, and otherwise
`0`. -/
theorem card_columnBottomFiber {L K w m : ℕ} (hw : w ≤ K) :
    ((longColumnSubsets L K).filter (fun S ↦ colCumLen L K w S = m)).card =
      if (L / K) * w ≤ m ∧ m ≤ (L / K) * w + L % K then
        Nat.choose w (m - (L / K) * w) * Nat.choose (K - w) (L % K + (L / K) * w - m)
      else 0 := by
  rw [longColumnSubsets_def]
  split_ifs with hcond
  · rcases hcond with ⟨hle, hme⟩
    have hiff : ∀ S : Finset (Fin K),
        colCumLen L K w S = m ↔
          (S.filter (fun j : Fin K ↦ j.1 < w)).card = m - (L / K) * w := by
      intro S
      rw [colCumLen_def]
      omega
    have hcE : m - (L / K) * w ≤ L % K := by omega
    have hsub : L % K - (m - (L / K) * w) = L % K + (L / K) * w - m := by omega
    simp_rw [hiff]
    rw [card_powersetCard_filter_card_lt hw hcE, hsub]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hlen
    rw [Finset.mem_powersetCard] at hS
    rw [colCumLen_def] at hlen
    have hleS : (S.filter (fun j : Fin K ↦ j.1 < w)).card ≤ S.card :=
      Finset.card_filter_le S _
    omega

/-- Signed-integer binomial coefficient `binomInt n k`, equal to `Nat.choose n k.toNat` for
`0 ≤ k` and `0` for `k < 0` (matching the standard convention `C(n, k) = 0` for `k < 0` or
`k > n`). -/
def binomInt (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then Nat.choose n k.toNat else 0

lemma binomInt_def (n : ℕ) (k : ℤ) :
    binomInt n k = if 0 ≤ k then Nat.choose n k.toNat else 0 := by
  unfold binomInt; rfl

@[simp]
lemma binomInt_ofNat (n c : ℕ) : binomInt n (c : ℤ) = Nat.choose n c := by
  simp [binomInt_def]

lemma binomInt_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : binomInt n k = 0 := by
  rw [binomInt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hk))]

/-- Exact fiber cardinality for any `w ≤ K` and `m : ℕ` in terms of `binomInt`, matching Turing's
binomial product `C(w, m - D * w) * C(K - w, E - m + D * w)` (line 1067). -/
theorem card_columnBottomFiber_eq_binomInt {L K w m : ℕ} (hw : w ≤ K) :
    ((longColumnSubsets L K).filter (fun S ↦ colCumLen L K w S = m)).card =
      binomInt w ((m : ℤ) - ↑(L / K) * (w : ℤ)) *
        binomInt (K - w) (↑(L % K) - (m : ℤ) + ↑(L / K) * (w : ℤ)) := by
  rw [card_columnBottomFiber hw]
  split_ifs with hcond
  · rcases hcond with ⟨hle, hme⟩
    have h1 : ((m : ℤ) - ↑(L / K) * (w : ℤ)) = ((m - (L / K) * w : ℕ) : ℤ) := by omega
    have h2 : (↑(L % K) - (m : ℤ) + ↑(L / K) * (w : ℤ)) =
        ((L % K + (L / K) * w - m : ℕ) : ℤ) := by omega
    rw [h1, h2, binomInt_ofNat, binomInt_ofNat]
  · by_cases hle : (L / K) * w ≤ m
    · have hgt : (L / K) * w + L % K < m := by omega
      have hneg : (↑(L % K) - (m : ℤ) + ↑(L / K) * (w : ℤ)) < 0 := by omega
      rw [binomInt_of_neg _ hneg, mul_zero]
    · have hneg : ((m : ℤ) - ↑(L / K) * (w : ℤ)) < 0 := by omega
      rw [binomInt_of_neg _ hneg, zero_mul]

/-! ### Strict Monotonicity, Disjointness, and Exact Column-Bottom Probability -/

/-- When `1 ≤ K ≤ L`, every column has length at least `L / K ≥ 1`, so `colCumLen L K w S` is
strictly increasing with respect to `w`. -/
theorem colCumLen_lt_of_lt {L K w₁ w₂ : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L)
    (hw₁₂ : w₁ < w₂) (S : Finset (Fin K)) :
    colCumLen L K w₁ S < colCumLen L K w₂ S := by
  rw [colCumLen_def, colCumLen_def]
  have hD1 : 1 ≤ L / K := (column_div_mod_props hK1 hKL).2.2
  have hmul : (L / K) * w₁ < (L / K) * w₂ := Nat.mul_lt_mul_of_pos_left hw₁₂ (by omega)
  have hsub : (S.filter (fun j : Fin K ↦ j.1 < w₁)).card ≤
      (S.filter (fun j : Fin K ↦ j.1 < w₂)).card := by
    refine Finset.card_le_card ?_
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, Nat.lt_trans hj.2 hw₁₂⟩
  omega

/-- The events `{S ∈ longColumnSubsets L K | colCumLen L K w S = m}` are pairwise disjoint across
all column indices `w ∈ Finset.Icc 1 K`. -/
theorem pairwiseDisjoint_columnBottomFibers {L K : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) (m : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ)
      (fun w ↦ (longColumnSubsets L K).filter (fun S ↦ colCumLen L K w S = m)) := by
  intro w₁ _ w₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  simp only [Finset.mem_filter] at hS₁ hS₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := colCumLen_lt_of_lt hK1 hKL hlt S
    omega
  · have h := colCumLen_lt_of_lt hK1 hKL hgt S
    omega

/-- Turing's valid column-index summation window `m / (D + 1) ≤ w ≤ m / D` inside `1 ≤ w ≤ K`:
`w ∈ Finset.Icc 1 K` satisfying `(L / K) * w ≤ m ∧ m ≤ (L / K + 1) * w`. -/
def columnBottomWindow (L K m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 K).filter (fun w ↦ (L / K) * w ≤ m ∧ m ≤ (L / K + 1) * w)

lemma columnBottomWindow_def (L K m : ℕ) :
    columnBottomWindow L K m =
      (Finset.Icc 1 K).filter (fun w ↦ (L / K) * w ≤ m ∧ m ≤ (L / K + 1) * w) := by
  unfold columnBottomWindow; rfl

/-- Membership in `columnBottomWindow L K m` matches Turing's inequality
`m / (D + 1) ≤ w ≤ m / D` over `ℝ` (line 1076). -/
theorem mem_columnBottomWindow_iff_real {L K m w : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) :
    w ∈ columnBottomWindow L K m ↔
      w ∈ Finset.Icc 1 K ∧
        (m : ℝ) / (↑(L / K) + 1) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (m : ℝ) / ↑(L / K) := by
  rw [columnBottomWindow_def, Finset.mem_filter]
  have hD1 : 0 < L / K := (column_div_mod_props hK1 hKL).2.2
  have hD_pos : (0 : ℝ) < ↑(L / K) := Nat.cast_pos.mpr hD1
  have hD1_pos : (0 : ℝ) < ↑(L / K) + 1 := by linarith
  rw [div_le_iff₀ hD1_pos, le_div_iff₀ hD_pos]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hlow, hhigh⟩
    have hlow' : w * (L / K) ≤ m := by rw [mul_comm]; exact hlow
    have hhigh' : m ≤ w * (L / K + 1) := by rw [mul_comm]; exact hhigh
    exact ⟨by exact_mod_cast hhigh', by exact_mod_cast hlow'⟩
  · rintro ⟨hhigh, hlow⟩
    have hlow' : w * (L / K) ≤ m := by exact_mod_cast hlow
    have hhigh' : m ≤ w * (L / K + 1) := by exact_mod_cast hhigh
    exact ⟨by rw [mul_comm]; exact hlow', by rw [mul_comm]; exact hhigh'⟩

/-- The subset of long-column arrangements `S ∈ longColumnSubsets L K` in which the `m`-th letter
falls at the bottom of some column `1 ≤ w ≤ K`, defined as the disjoint union of the `w`-fibers. -/
def columnBottomArrangements (L K m : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.Icc 1 K).biUnion
    (fun w ↦ (longColumnSubsets L K).filter (fun S ↦ colCumLen L K w S = m))

lemma columnBottomArrangements_def (L K m : ℕ) :
    columnBottomArrangements L K m =
      (Finset.Icc 1 K).biUnion
        (fun w ↦ (longColumnSubsets L K).filter (fun S ↦ colCumLen L K w S = m)) := by
  unfold columnBottomArrangements; rfl

@[simp]
theorem mem_columnBottomArrangements {L K m : ℕ} {S : Finset (Fin K)} :
    S ∈ columnBottomArrangements L K m ↔
      S ∈ longColumnSubsets L K ∧ ∃ w ∈ Finset.Icc 1 K, colCumLen L K w S = m := by
  simp only [columnBottomArrangements_def, Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨w, hw, hS, hlen⟩ ↦ ⟨hS, w, hw, hlen⟩, fun ⟨hS, w, hw, hlen⟩ ↦ ⟨w, hw, hS, hlen⟩⟩

theorem columnBottomArrangements_subset (L K m : ℕ) :
    columnBottomArrangements L K m ⊆ longColumnSubsets L K := by
  intro S hS
  exact (mem_columnBottomArrangements.mp hS).1

/-- Exact integer numerator of Turing's column-bottom probability formula:
`∑ w ∈ columnBottomWindow L K m, C(w, m - D w) * C(K - w, E - m + D w)`. -/
def columnBottomNumerator (L K m : ℕ) : ℕ :=
  ∑ w ∈ columnBottomWindow L K m,
    binomInt w ((m : ℤ) - ↑(L / K) * (w : ℤ)) *
      binomInt (K - w) (↑(L % K) - (m : ℤ) + ↑(L / K) * (w : ℤ))

lemma columnBottomNumerator_def (L K m : ℕ) :
    columnBottomNumerator L K m =
      ∑ w ∈ columnBottomWindow L K m,
        binomInt w ((m : ℤ) - ↑(L / K) * (w : ℤ)) *
          binomInt (K - w) (↑(L % K) - (m : ℤ) + ↑(L / K) * (w : ℤ)) := by
  unfold columnBottomNumerator; rfl

/-- Turing's exact closed-form probability (line 1076) that the `m`-th letter lies at the bottom
of a column in a transposition of message length `L` and key length `K`:
`(∑ w ∈ columnBottomWindow L K m, C(w, m - D w) * C(K - w, E - m + D w)) / C(K, E)`. -/
noncomputable def columnBottomProb (L K m : ℕ) : ℝ :=
  (columnBottomNumerator L K m : ℝ) / (Nat.choose K (L % K) : ℝ)

lemma columnBottomProb_def (L K m : ℕ) :
    columnBottomProb L K m =
      (columnBottomNumerator L K m : ℝ) / (Nat.choose K (L % K) : ℝ) := by
  unfold columnBottomProb; rfl

theorem columnBottomProb_eq_numerator_div (L K m : ℕ) :
    columnBottomProb L K m =
      (columnBottomNumerator L K m : ℝ) / (Nat.choose K (L % K) : ℝ) :=
  columnBottomProb_def L K m

/-- Because `binomInt` vanishes whenever `m < D * w` or `m > (D + 1) * w`, summing over
`columnBottomWindow L K m` equals summing over all `w ∈ Finset.Icc 1 K`. -/
theorem columnBottomNumerator_eq_sum_Icc (L K m : ℕ) :
    columnBottomNumerator L K m =
      ∑ w ∈ Finset.Icc 1 K,
        binomInt w ((m : ℤ) - ↑(L / K) * (w : ℤ)) *
          binomInt (K - w) (↑(L % K) - (m : ℤ) + ↑(L / K) * (w : ℤ)) := by
  rw [columnBottomNumerator_def, columnBottomWindow_def]
  refine Finset.sum_filter_of_ne fun w _ hnz ↦ ?_
  have h1 : 0 ≤ (m : ℤ) - ↑(L / K) * (w : ℤ) := by
    by_contra hlt
    rw [binomInt_of_neg _ (not_le.mp hlt), zero_mul] at hnz
    exact hnz rfl
  have hmul : (L / K + 1) * w = (L / K) * w + w := add_one_mul (L / K) w
  have h2 : m - (L / K) * w ≤ w := by
    by_contra hgt
    have heq : ((m : ℤ) - ↑(L / K) * (w : ℤ)) = ((m - (L / K) * w : ℕ) : ℤ) := by omega
    rw [heq, binomInt_ofNat, Nat.choose_eq_zero_of_lt (not_le.mp hgt), zero_mul] at hnz
    exact hnz rfl
  exact ⟨by omega, by omega⟩

/-- Exact natural-number `Nat.choose` sum representation of `columnBottomNumerator` over the valid
indices `w ∈ Finset.Icc 1 K` satisfying `(L / K) * w ≤ m ≤ (L / K) * w + L % K`. -/
theorem columnBottomNumerator_eq_nat_sum (L K m : ℕ) :
    columnBottomNumerator L K m =
      ∑ w ∈ (Finset.Icc 1 K).filter (fun w ↦ (L / K) * w ≤ m ∧ m ≤ (L / K) * w + L % K),
        Nat.choose w (m - (L / K) * w) * Nat.choose (K - w) (L % K + (L / K) * w - m) := by
  rw [columnBottomNumerator_eq_sum_Icc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwK : w ≤ K := (Finset.mem_Icc.mp hw).2
  have hcard := (card_columnBottomFiber_eq_binomInt (L := L) (m := m) hwK).symm
  rw [card_columnBottomFiber hwK] at hcard
  exact hcard

/-- Exact cardinality of `columnBottomArrangements L K m` obtained by summing the pairwise
disjoint column-bottom fibers over `w ∈ Finset.Icc 1 K`. -/
theorem card_columnBottomArrangements {L K m : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) :
    (columnBottomArrangements L K m).card = columnBottomNumerator L K m := by
  rw [columnBottomArrangements_def,
    Finset.card_biUnion (pairwiseDisjoint_columnBottomFibers hK1 hKL m),
    columnBottomNumerator_eq_sum_Icc]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  exact card_columnBottomFiber_eq_binomInt (Finset.mem_Icc.mp hw).2

/-- Main combinatorial theorem (lines 1066–1077): for `1 ≤ K ≤ L`, the exact probability under the
uniform distribution on `longColumnSubsets L K` (`powersetCard (L % K)`) that the `m`-th letter
falls at the bottom of a column equals `columnBottomProb L K m`. -/
theorem card_columnBottomArrangements_div_eq_columnBottomProb
    {L K m : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) :
    ((columnBottomArrangements L K m).card : ℝ) / ((longColumnSubsets L K).card : ℝ) =
      columnBottomProb L K m := by
  rw [card_columnBottomArrangements hK1 hKL, card_longColumnSubsets,
    columnBottomProb_eq_numerator_div]

/-- Probability bounds `0 ≤ columnBottomProb L K m ≤ 1` for `1 ≤ K ≤ L`. -/
theorem columnBottomProb_mem_Icc {L K m : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) :
    0 ≤ columnBottomProb L K m ∧ columnBottomProb L K m ≤ 1 := by
  rw [← card_columnBottomArrangements_div_eq_columnBottomProb hK1 hKL]
  have hpos : (0 : ℝ) < ((longColumnSubsets L K).card : ℝ) := by
    rw [card_longColumnSubsets]
    exact Nat.cast_pos.mpr (card_longColumnSubsets_pos hK1)
  have hle_nat : (columnBottomArrangements L K m).card ≤ (longColumnSubsets L K).card :=
    Finset.card_le_card (columnBottomArrangements_subset L K m)
  have hle : ((columnBottomArrangements L K m).card : ℝ) ≤ ((longColumnSubsets L K).card : ℝ) :=
    Nat.cast_le.mpr hle_nat
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hle⟩

/-- At the end of the message (`m = L`), the `L`-th letter is always at the bottom of the `K`-th
column, so `columnBottomProb L K L = 1`. -/
theorem columnBottomProb_self {L K : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L) :
    columnBottomProb L K L = 1 := by
  rw [← card_columnBottomArrangements_div_eq_columnBottomProb hK1 hKL]
  have hall : columnBottomArrangements L K L = longColumnSubsets L K := by
    ext S
    rw [mem_columnBottomArrangements]
    exact ⟨fun h ↦ h.1, fun hS ↦ ⟨hS, K, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, colCumLen_full hS⟩⟩
  rw [hall]
  have hpos : (0 : ℝ) < ((longColumnSubsets L K).card : ℝ) := by
    rw [card_longColumnSubsets]
    exact Nat.cast_pos.mpr (card_longColumnSubsets_pos hK1)
  exact div_self hpos.ne'

/-- When `K` divides `L` (`L % K = 0`, regular rectangular grid) and `L / K` does not divide `m`,
the `m`-th letter cannot lie at the bottom of any column, so `columnBottomProb L K m = 0`
(matching Turing's `K = 19, D = 7, E = 0` shortcut on line 1100). -/
theorem columnBottomProb_eq_zero_of_dvd {L K m : ℕ} (hK1 : 1 ≤ K) (hKL : K ≤ L)
    (hdvd : L % K = 0) (hndvd : ¬ (L / K) ∣ m) :
    columnBottomProb L K m = 0 := by
  rw [← card_columnBottomArrangements_div_eq_columnBottomProb hK1 hKL]
  have hempty : columnBottomArrangements L K m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rw [mem_columnBottomArrangements] at hS
    rcases hS with ⟨hS, w, _, hlen⟩
    rw [longColumnSubsets_def, hdvd, Finset.powersetCard_zero, Finset.mem_singleton] at hS
    subst hS
    rw [colCumLen_def, Finset.filter_empty, Finset.card_empty, add_zero] at hlen
    exact hndvd ⟨w, hlen.symm⟩
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-! ### Turing's 11 Worked Examples (`L = 133`, `m = 45`, `10 ≤ K ≤ 20`) -/

private lemma columnBottomProb_of_counts {L K m num den g p q : ℕ}
    (hnum : columnBottomNumerator L K m = num)
    (hden : Nat.choose K (L % K) = den)
    (hnum_red : num = g * p) (hden_red : den = g * q)
    (hg : g ≠ 0) :
    columnBottomProb L K m = (p : ℝ) / (q : ℝ) := by
  rw [columnBottomProb_eq_numerator_div, hnum, hden, hnum_red, hden_red]
  push_cast
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg
  exact mul_div_mul_left (p : ℝ) (q : ℝ) hgR

theorem columnBottomProb_133_10_45 : columnBottomProb 133 10 45 = 0 := by
  have hnum : columnBottomNumerator 133 10 45 = 0 := by decide
  rw [columnBottomProb_eq_numerator_div, hnum, Nat.cast_zero, zero_div]

theorem columnBottomProb_133_11_45 : columnBottomProb 133 11 45 = 0 := by
  have hnum : columnBottomNumerator 133 11 45 = 0 := by decide
  rw [columnBottomProb_eq_numerator_div, hnum, Nat.cast_zero, zero_div]

theorem columnBottomProb_133_12_45 : columnBottomProb 133 12 45 = 1 / 3 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 12) (m := 45)
    (num := 4) (den := 12) (g := 4) (p := 1) (q := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem columnBottomProb_133_13_45 : columnBottomProb 133 13 45 = 0 := by
  have hnum : columnBottomNumerator 133 13 45 = 0 := by decide
  rw [columnBottomProb_eq_numerator_div, hnum, Nat.cast_zero, zero_div]

theorem columnBottomProb_133_14_45 : columnBottomProb 133 14 45 = 3 / 286 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 14) (m := 45)
    (num := 36) (den := 3432) (g := 12) (p := 3) (q := 286)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem columnBottomProb_133_15_45 : columnBottomProb 133 15 45 = 3 / 7 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 15) (m := 45)
    (num := 45) (den := 105) (g := 15) (p := 3) (q := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem columnBottomProb_133_16_45 : columnBottomProb 133 16 45 = 1 / 4368 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 16) (m := 45)
    (num := 1) (den := 4368) (g := 1) (p := 1) (q := 4368)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem columnBottomProb_133_17_45 : columnBottomProb 133 17 45 = 1 / 34 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 17) (m := 45)
    (num := 20) (den := 680) (g := 20) (p := 1) (q := 34)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem columnBottomProb_133_18_45 : columnBottomProb 133 18 45 = 275 / 884 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 18) (m := 45)
    (num := 9900) (den := 31824) (g := 36) (p := 275) (q := 884)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

theorem columnBottomProb_133_19_45 : columnBottomProb 133 19 45 = 0 := by
  have hnum : columnBottomNumerator 133 19 45 = 0 := by decide
  rw [columnBottomProb_eq_numerator_div, hnum, Nat.cast_zero, zero_div]

/-- Exact evaluation for `K = 20` (`L = 133`, `m = 45`): here `D = 6`, `E = 13`, and the
unique valid column index is `w = 7` with `m - D * w = 3` and `E - m + D * w = 13 - 3 = 10`, so
the exact column-bottom probability is `C(7, 3) * C(13, 10) / C(20, 13) = 10010 / 77520 =
1001 / 7752 ≈ 0.12913`. On line 1102 of `ApplicationsOfProbability.tex`, Turing wrote `C(13, 4)`
in place of `C(13, 10) = C(13, 3)`, obtaining `C(7, 3) * C(13, 4) / C(20, 7) = 25025 / 77520 =
5005 / 15504 ≈ 0.323`. -/
theorem columnBottomProb_133_20_45 : columnBottomProb 133 20 45 = 1001 / 7752 := by
  have h := columnBottomProb_of_counts (L := 133) (K := 20) (m := 45)
    (num := 10010) (den := 77520) (g := 10) (p := 1001) (q := 7752)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

/-- Counterexample witnessing that Turing's handwritten numerical evaluation `5005 / 15504` on
line 1102 for `L = 133`, `K = 20`, `m = 45` arises from writing `C(13, 4)` in place of
`C(13, 10) = C(13, 3)` and differs from the exact value `1001 / 7752` of his formula on
line 1076. -/
theorem columnBottomProb_133_20_45_ne_turing_line1102 :
    columnBottomProb 133 20 45 ≠ 5005 / 15504 ∧
      ((Nat.choose 7 3 * Nat.choose 13 4 : ℕ) : ℝ) / (Nat.choose 20 7 : ℝ) = 5005 / 15504 := by
  rw [columnBottomProb_133_20_45]
  refine ⟨by norm_num, ?_⟩
  have hnum : Nat.choose 7 3 * Nat.choose 13 4 = 25025 := by decide
  have hden : Nat.choose 20 7 = 77520 := by decide
  rw [hnum, hden]
  norm_num

/-- Complete verification of all 11 worked entries in Turing's table for `L = 133`, `m = 45`, and
`K ∈ {10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20}` (`ApplicationsOfProbability.tex` lines
1081–1103; with `4 / 12 = 1 / 3` at `K = 12`, `4950 / 15912 = 275 / 884` at `K = 18`, and the
exact corrected value `1001 / 7752` at `K = 20`). -/
theorem turing_table_L133_m45 :
    columnBottomProb 133 10 45 = 0 ∧
    columnBottomProb 133 11 45 = 0 ∧
    columnBottomProb 133 12 45 = 1 / 3 ∧
    columnBottomProb 133 13 45 = 0 ∧
    columnBottomProb 133 14 45 = 3 / 286 ∧
    columnBottomProb 133 15 45 = 3 / 7 ∧
    columnBottomProb 133 16 45 = 1 / 4368 ∧
    columnBottomProb 133 17 45 = 1 / 34 ∧
    columnBottomProb 133 18 45 = 275 / 884 ∧
    columnBottomProb 133 19 45 = 0 ∧
    columnBottomProb 133 20 45 = 1001 / 7752 :=
  ⟨columnBottomProb_133_10_45, columnBottomProb_133_11_45, columnBottomProb_133_12_45,
   columnBottomProb_133_13_45, columnBottomProb_133_14_45, columnBottomProb_133_15_45,
   columnBottomProb_133_16_45, columnBottomProb_133_17_45, columnBottomProb_133_18_45,
   columnBottomProb_133_19_45, columnBottomProb_133_20_45⟩

end Papers.arxiv_1505_04714
