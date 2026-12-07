module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Gabrys, Han Mao Kiah, Olgica
   Milenkovic, "Asymmetric Lee Distance Codes for DNA-Based Storage", arXiv:1506.00740 (v5),
   https://arxiv.org/abs/1506.00740. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1506_00740.HypergraphLP
public import PaperLib.LinearAlgebra.Matrix.DiagDominant

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric Lee Distance Hypergraph Weight Assignments and Kaykobad's Lemma

This module formalizes the remaining Section 3 results (`ALD-Olgica.tex` lines
832–889) of Gabrys–Kiah–Milenkovic (`arXiv:1506.00740v5`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Ball-slice counting function `kaykobadCount` (`K(n, r, i, j)`)**: exact cardinality of the
   Hamming-weight-`j` slice of a radius-`r` ALD ball around a center of weight `i` at `λ = 1`,
   identifying `(aldOrbitMatrix n r 1 (aldSymmGroup n))ᵀ` with `(K(n, r, i, j))`.
2. **Kaykobad's lemma (Lemma 10, `lemma_positive_kaykobad`)**: invertibility and
   nonnegativity of `M⁻¹ *ᵥ b` for a nonnegative square matrix `M` satisfying Kaykobad's
   column-normalized diagonal-dominance condition `∑ j ≠ i, M i j * (b j / M j j) < b i`.
3. **Theorem 11 (counterexamples and sharp repair)**:
   - The paper's literal formula (`hatALiteral`, normalizing off-diagonal caps by row diagonal
     `K(n, r, i, i) - 1`) yields a negative weight at `n = 3, r = 4`
     (`th_weights1_literal_negative_weight`) and an invalid code-size bound strictly below
     `A_1(5, 17)` at `n = 5, r = 8` (`th_weights1_literal_bound_counterexample`).
   - Normalizing off-diagonal caps by column diagonal `(K(n, r, j, j) - 1) / r` (`hatA`)
     satisfies Kaykobad's condition (`hatA_kaykobad_cond`) and yields a nonnegative feasible LP
     weight vector proving `th_weights1_repaired` for all `n : ℕ` and `1 ≤ r`.

## Main declarations

* `Papers.arxiv_1506_00740.kaykobadCount`,
  `Papers.arxiv_1506_00740.kaykobadCount_diag_pos`,
  `Papers.arxiv_1506_00740.card_aldBall_filter_hammingDist_eq_kaykobadCount`,
  `Papers.arxiv_1506_00740.aldOrbitMatrix_transpose_eq_kaykobadCount`,
  `Papers.arxiv_1506_00740.kaykobadCount_mulVec_eq`.
* `Papers.arxiv_1506_00740.lemma_positive_kaykobad`.
* `Papers.arxiv_1506_00740.hatALiteral`,
  `Papers.arxiv_1506_00740.th_weights1_literal_negative_weight`,
  `Papers.arxiv_1506_00740.th_weights1_literal_bound_counterexample`.
* `Papers.arxiv_1506_00740.hatA`, `Papers.arxiv_1506_00740.hatA_kaykobad_cond`,
  `Papers.arxiv_1506_00740.th_weights1_repaired`.

## Source correspondence

* `ALD-Olgica.tex` lines 832–889 (Section 3):
  - Lines 832–845: `kaykobadCount`, `card_aldBall_filter_hammingDist_eq_kaykobadCount`,
    `aldOrbitMatrix_transpose_eq_kaykobadCount`.
  - Lines 861–863 (`hatALiteral`), lines 871–874 (Theorem 11):
    `th_weights1_literal_negative_weight`, `th_weights1_literal_bound_counterexample`.
  - Lines 866–869 (Lemma 10): `lemma_positive_kaykobad`.
  - Lines 871–888 (Theorem 11, using line 881's column normalization `/ a_{j,j}`):
    `hatA`, `hatA_kaykobad_cond`, `th_weights1_repaired`.

## Formalization notes

* Repair on `hatA(n, r)` and Theorem 11 (`ALD-Olgica.tex` lines 861–863 and 881):
  lines 861–863 define off-diagonal entries using `(K(n, r, i - 1, i - 1) - 1) / r` (row
  diagonal), whereas the proof on line 881 divides by `a_{j, j} = K(n, r, j - 1, j - 1)` (column
  diagonal). With the literal formula `hatALiteral`, Kaykobad's condition fails: at `n = 3, r = 4`
  the weight `w_2 = -212 / 16219 < 0`, and at `n = 5, r = 8` the resulting objective value
  `29594948194304 / 22516807874229 < 2 ≤ A_1(5, 17)`. Replacing `K(n, r, i, i) - 1` by
  `K(n, r, j, j) - 1` (`hatA`) repairs the bound for all `n : ℕ` and `1 ≤ r`.
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators Matrix

section KaykobadCount

/-- Ball-slice counting function `K(n, r, i, j)` (`ALD-Olgica.tex` lines 832–845), giving the
number of pairs `(y₁; y₂)` of Hamming weight `j` in `ℬ_{(r, 1)}(x₁; x₂)` when `w(x₁; x₂) = i`.
The inner guard `2 * (|i - j| + 2 * l) ≤ r` enforces `0` whenever `r < 2 * (|i - j| + 2 * l)`. -/
def kaykobadCount (n r i j : ℕ) : ℕ :=
  if i ≤ j then
    ∑ l ∈ Finset.range (r / 2 + 1),
      if 2 * (j - i + 2 * l) ≤ r then
        i.choose l * 2 ^ l * (n - i).choose (j - i + l) * 2 ^ (j - i + l) *
          ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
            if 4 * p.1 + p.2 ≤ r - 2 * (j - i + 2 * l) then
              (n - j - l).choose p.1 * (i - l).choose p.2
            else 0
      else 0
  else
    ∑ l ∈ Finset.range (r / 2 + 1),
      if 2 * (i - j + 2 * l) ≤ r then
        (n - i).choose l * 2 ^ l * i.choose (i - j + l) * 2 ^ (i - j + l) *
          ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
            if 4 * p.1 + p.2 ≤ r - 2 * (i - j + 2 * l) then
              (j - l).choose p.2 * (n - i - l).choose p.1
            else 0
      else 0

theorem kaykobadCount_def (n r i j : ℕ) :
    kaykobadCount n r i j =
      if i ≤ j then
        ∑ l ∈ Finset.range (r / 2 + 1),
          if 2 * (j - i + 2 * l) ≤ r then
            i.choose l * 2 ^ l * (n - i).choose (j - i + l) * 2 ^ (j - i + l) *
              ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
                if 4 * p.1 + p.2 ≤ r - 2 * (j - i + 2 * l) then
                  (n - j - l).choose p.1 * (i - l).choose p.2
                else 0
          else 0
      else
        ∑ l ∈ Finset.range (r / 2 + 1),
          if 2 * (i - j + 2 * l) ≤ r then
            (n - i).choose l * 2 ^ l * i.choose (i - j + l) * 2 ^ (i - j + l) *
              ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
                if 4 * p.1 + p.2 ≤ r - 2 * (i - j + 2 * l) then
                  (j - l).choose p.2 * (n - i - l).choose p.1
                else 0
          else 0 := by rfl

theorem kaykobadCount_eq_zero_of_lt {n r i j : ℕ} (h : r < 2 * ((i - j) + (j - i))) :
    kaykobadCount n r i j = 0 := by
  rw [kaykobadCount_def]
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hle
    omega
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [ite_eq_right_iff]
    intro hle
    omega

theorem kaykobadCount_diag_pos (n r i : ℕ) : 1 ≤ kaykobadCount n r i i := by
  rw [kaykobadCount_def]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, zero_add]
  have h0 : (0 : ℕ) ∈ Finset.range (r / 2 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hp0 : ((0, 0) : ℕ × ℕ) ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1) :=
    Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hinner : 1 ≤ ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
      if 4 * p.1 + p.2 ≤ r - 2 * (2 * 0) then
        (n - i - 0).choose p.1 * (i - 0).choose p.2
      else 0 := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp0)
    simp
  have houter := Finset.single_le_sum (f := fun l ↦
      if 2 * (2 * l) ≤ r then
        i.choose l * 2 ^ l * (n - i).choose l * 2 ^ l *
          ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
            if 4 * p.1 + p.2 ≤ r - 2 * (2 * l) then
              (n - i - l).choose p.1 * (i - l).choose p.2
            else 0
      else 0) (fun _ _ ↦ Nat.zero_le _) h0
  simp only [mul_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, pow_zero, mul_one,
    one_mul] at houter
  exact hinner.trans houter

private def diffSet {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  suppPair x.1 x.2

private def eqSet {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  (diffSet x)ᶜ

private lemma mem_diffSet {n : ℕ} {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} {t : Fin n} :
    t ∈ diffSet x ↔ x.1 t ≠ x.2 t := by
  simp [diffSet]

private lemma mem_eqSet {n : ℕ} {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} {t : Fin n} :
    t ∈ eqSet x ↔ x.1 t = x.2 t := by
  simp [eqSet, mem_diffSet]

private lemma card_diffSet {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (diffSet x).card = hammingDist x.1 x.2 :=
  card_suppPair x.1 x.2

private lemma card_eqSet {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (eqSet x).card = n - hammingDist x.1 x.2 := by
  rw [eqSet, Finset.card_compl, Fintype.card_fin, card_diffSet]

private def c2Diff {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  (diffSet x).filter fun t ↦ y.1 t = y.2 t

private def c2Eq {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  (eqSet x).filter fun t ↦ y.1 t ≠ y.2 t

private def c1Set {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  ((diffSet x) \ c2Diff x y).filter fun t ↦ y.1 t ≠ x.1 t

private def c3Set {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  ((eqSet x) \ c2Eq x y).filter fun t ↦ y.1 t ≠ x.1 t

private def sDiff {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  (c2Diff x y).filter fun t ↦ y.1 t = 1

private def sEq {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Finset (Fin n) :=
  (c2Eq x y).filter fun t ↦ y.1 t = 1

private lemma hammingDist_eq_decomp {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    hammingDist y.1 y.2 = hammingDist x.1 x.2 - (c2Diff x y).card + (c2Eq x y).card := by
  have hpart : suppPair y.1 y.2 = (diffSet x \ c2Diff x y) ∪ c2Eq x y := by
    ext t
    simp only [mem_suppPair, Finset.mem_union, Finset.mem_sdiff, c2Diff, c2Eq, mem_diffSet,
      mem_eqSet, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (diffSet x \ c2Diff x y) (c2Eq x y) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_sdiff, mem_diffSet] at ht1
    rw [c2Eq, Finset.mem_filter, mem_eqSet] at ht2
    exact ht1.1 ht2.1
  have hsub : c2Diff x y ⊆ diffSet x := Finset.filter_subset _ _
  rw [← card_suppPair y.1 y.2, hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset hsub, card_diffSet]

private lemma aldCoord_diff_case (x₁ x₂ y₁ y₂ : ZMod 2) (hx : x₁ ≠ x₂) :
    aldCoord 1 (x₁, x₂) (y₁, y₂) =
      (if y₁ = y₂ then 2 else 0) + (if y₁ ≠ y₂ ∧ y₁ ≠ x₁ then 1 else 0) := by
  rw [aldCoord_eq_ite]
  revert x₁ x₂ y₁ y₂ hx
  decide

private lemma aldCoord_eq_case (x₁ x₂ y₁ y₂ : ZMod 2) (hx : x₁ = x₂) :
    aldCoord 1 (x₁, x₂) (y₁, y₂) =
      (if y₁ ≠ y₂ then 2 else 0) + (if y₁ = y₂ ∧ y₁ ≠ x₁ then 4 else 0) := by
  rw [aldCoord_eq_ite]
  revert x₁ x₂ y₁ y₂ hx
  decide

private lemma aldDist_one_eq_decomp {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist 1 x y =
      2 * (c2Diff x y).card + 2 * (c2Eq x y).card + 4 * (c3Set x y).card + (c1Set x y).card := by
  rw [aldDist_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ diffSet x)]
  have hf1 : Finset.univ.filter (· ∈ diffSet x) = diffSet x := by ext t; simp
  have hf2 : Finset.univ.filter (· ∉ diffSet x) = eqSet x := by
    ext t; simp [eqSet, Finset.mem_compl]
  rw [hf1, hf2]
  have hc1_eq : c1Set x y = (diffSet x).filter fun t ↦ y.1 t ≠ y.2 t ∧ y.1 t ≠ x.1 t := by
    ext t; simp only [c1Set, c2Diff, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hc3_eq : c3Set x y = (eqSet x).filter fun t ↦ y.1 t = y.2 t ∧ y.1 t ≠ x.1 t := by
    ext t; simp only [c3Set, c2Eq, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hs1 : ∑ t ∈ diffSet x, aldCoord 1 (x.1 t, x.2 t) (y.1 t, y.2 t) =
      2 * (c2Diff x y).card + (c1Set x y).card := by
    calc ∑ t ∈ diffSet x, aldCoord 1 (x.1 t, x.2 t) (y.1 t, y.2 t)
        = ∑ t ∈ diffSet x, ((if y.1 t = y.2 t then 2 else 0) +
            if y.1 t ≠ y.2 t ∧ y.1 t ≠ x.1 t then 1 else 0) :=
          Finset.sum_congr rfl fun t ht ↦ aldCoord_diff_case _ _ _ _ (mem_diffSet.mp ht)
      _ = (∑ t ∈ diffSet x, if y.1 t = y.2 t then 2 else 0) +
            ∑ t ∈ diffSet x, if y.1 t ≠ y.2 t ∧ y.1 t ≠ x.1 t then 1 else 0 :=
          Finset.sum_add_distrib
      _ = 2 * (c2Diff x y).card + (c1Set x y).card := by
          congr 1
          · rw [c2Diff, Finset.card_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
          · rw [hc1_eq, Finset.card_filter]
  have hs2 : ∑ t ∈ eqSet x, aldCoord 1 (x.1 t, x.2 t) (y.1 t, y.2 t) =
      2 * (c2Eq x y).card + 4 * (c3Set x y).card := by
    calc ∑ t ∈ eqSet x, aldCoord 1 (x.1 t, x.2 t) (y.1 t, y.2 t)
        = ∑ t ∈ eqSet x, ((if y.1 t ≠ y.2 t then 2 else 0) +
            if y.1 t = y.2 t ∧ y.1 t ≠ x.1 t then 4 else 0) :=
          Finset.sum_congr rfl fun t ht ↦ aldCoord_eq_case _ _ _ _ (mem_eqSet.mp ht)
      _ = (∑ t ∈ eqSet x, if y.1 t ≠ y.2 t then 2 else 0) +
            ∑ t ∈ eqSet x, if y.1 t = y.2 t ∧ y.1 t ≠ x.1 t then 4 else 0 :=
          Finset.sum_add_distrib
      _ = 2 * (c2Eq x y).card + 4 * (c3Set x y).card := by
          congr 1
          · rw [c2Eq, Finset.card_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
          · rw [hc3_eq, Finset.card_filter, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
  rw [hs1, hs2]
  ring

private def buildPair {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    (L₁ L₂ S₁ S₂ K₁ M₁ : Finset (Fin n)) : (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  (fun t ↦
    if t ∈ diffSet x then
      if t ∈ L₁ then (if t ∈ S₁ then 1 else 0)
      else if t ∈ M₁ then x.2 t else x.1 t
    else
      if t ∈ L₂ then (if t ∈ S₂ then 1 else 0)
      else if t ∈ K₁ then 1 + x.1 t else x.1 t,
   fun t ↦
    if t ∈ diffSet x then
      if t ∈ L₁ then (if t ∈ S₁ then 1 else 0)
      else if t ∈ M₁ then x.1 t else x.2 t
    else
      if t ∈ L₂ then (if t ∈ S₂ then 0 else 1)
      else if t ∈ K₁ then 1 + x.2 t else x.2 t)

private lemma zmod2_pair_eq_ite_one (a b : ZMod 2) (h : a = b) :
    (if a = 1 then (1 : ZMod 2) else 0) = a ∧ (if a = 1 then (1 : ZMod 2) else 0) = b := by
  revert a b h; decide

private lemma zmod2_pair_ne_cases (x₁ x₂ y₁ y₂ : ZMod 2) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (y₁ ≠ x₁ → y₁ = x₂ ∧ y₂ = x₁) ∧ (y₁ = x₁ → y₂ = x₂) := by
  revert x₁ x₂ y₁ y₂ hx hy; decide

private lemma zmod2_pair_ne_ite_one (a b : ZMod 2) (h : a ≠ b) :
    (if a = 1 then (1 : ZMod 2) else 0) = a ∧ (if a = 1 then (0 : ZMod 2) else 1) = b := by
  revert a b h; decide

private lemma zmod2_pair_eq_cases (x₁ x₂ y₁ y₂ : ZMod 2) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (y₁ ≠ x₁ → 1 + x₁ = y₁ ∧ 1 + x₂ = y₂) ∧ (y₁ = x₁ → x₂ = y₂) := by
  revert x₁ x₂ y₁ y₂ hx hy; decide

private lemma zmod2_one_add_ne (a : ZMod 2) : 1 + a ≠ a := by
  revert a; decide

private lemma buildPair_extract {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    buildPair x (c2Diff x y) (c2Eq x y) (sDiff x y) (sEq x y) (c3Set x y) (c1Set x y) = y := by
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;>
    dsimp only [buildPair] <;> by_cases hdt : t ∈ diffSet x
  · have hxt := mem_diffSet.mp hdt
    simp only [hdt, ↓reduceIte]
    by_cases hyeq : y.1 t = y.2 t
    · have hc2 : t ∈ c2Diff x y := Finset.mem_filter.mpr ⟨hdt, hyeq⟩
      have hsd : t ∈ sDiff x y ↔ y.1 t = 1 := by simp [sDiff, hc2]
      simp only [hc2, ↓reduceIte, hsd]
      exact (zmod2_pair_eq_ite_one _ _ hyeq).1
    · have hc2 : t ∉ c2Diff x y := fun h ↦ hyeq (Finset.mem_filter.mp h).2
      have hsc : t ∈ c1Set x y ↔ y.1 t ≠ x.1 t := by simp [c1Set, hdt, hc2]
      simp only [hc2, ↓reduceIte, hsc]
      split_ifs with hyx
      · exact (zmod2_pair_ne_cases _ _ _ _ hxt hyeq).1 hyx |>.1.symm
      · exact (not_not.mp hyx).symm
  · have hxt : x.1 t = x.2 t := by simpa [mem_diffSet] using hdt
    have het : t ∈ eqSet x := mem_eqSet.mpr hxt
    simp only [hdt, ↓reduceIte]
    by_cases hyne : y.1 t ≠ y.2 t
    · have hc2 : t ∈ c2Eq x y := Finset.mem_filter.mpr ⟨het, hyne⟩
      have hse : t ∈ sEq x y ↔ y.1 t = 1 := by simp [sEq, hc2]
      simp only [hc2, ↓reduceIte, hse]
      exact (zmod2_pair_ne_ite_one _ _ hyne).1
    · have hc2 : t ∉ c2Eq x y := fun h ↦ hyne (Finset.mem_filter.mp h).2
      have hyeq : y.1 t = y.2 t := not_not.mp hyne
      have hsc : t ∈ c3Set x y ↔ y.1 t ≠ x.1 t := by simp [c3Set, het, hc2]
      simp only [hc2, ↓reduceIte, hsc]
      split_ifs with hyx
      · exact (zmod2_pair_eq_cases _ _ _ _ hxt hyeq).1 hyx |>.1
      · exact (not_not.mp hyx).symm
  · have hxt := mem_diffSet.mp hdt
    simp only [hdt, ↓reduceIte]
    by_cases hyeq : y.1 t = y.2 t
    · have hc2 : t ∈ c2Diff x y := Finset.mem_filter.mpr ⟨hdt, hyeq⟩
      have hsd : t ∈ sDiff x y ↔ y.1 t = 1 := by simp [sDiff, hc2]
      simp only [hc2, ↓reduceIte, hsd]
      exact (zmod2_pair_eq_ite_one _ _ hyeq).2
    · have hc2 : t ∉ c2Diff x y := fun h ↦ hyeq (Finset.mem_filter.mp h).2
      have hsc : t ∈ c1Set x y ↔ y.1 t ≠ x.1 t := by simp [c1Set, hdt, hc2]
      simp only [hc2, ↓reduceIte, hsc]
      split_ifs with hyx
      · exact (zmod2_pair_ne_cases _ _ _ _ hxt hyeq).1 hyx |>.2.symm
      · exact (zmod2_pair_ne_cases _ _ _ _ hxt hyeq).2 (not_not.mp hyx) |>.symm
  · have hxt : x.1 t = x.2 t := by simpa [mem_diffSet] using hdt
    have het : t ∈ eqSet x := mem_eqSet.mpr hxt
    simp only [hdt, ↓reduceIte]
    by_cases hyne : y.1 t ≠ y.2 t
    · have hc2 : t ∈ c2Eq x y := Finset.mem_filter.mpr ⟨het, hyne⟩
      have hse : t ∈ sEq x y ↔ y.1 t = 1 := by simp [sEq, hc2]
      simp only [hc2, ↓reduceIte, hse]
      exact (zmod2_pair_ne_ite_one _ _ hyne).2
    · have hc2 : t ∉ c2Eq x y := fun h ↦ hyne (Finset.mem_filter.mp h).2
      have hyeq : y.1 t = y.2 t := not_not.mp hyne
      have hsc : t ∈ c3Set x y ↔ y.1 t ≠ x.1 t := by simp [c3Set, het, hc2]
      simp only [hc2, ↓reduceIte, hsc]
      split_ifs with hyx
      · exact (zmod2_pair_eq_cases _ _ _ _ hxt hyeq).1 hyx |>.2
      · exact (zmod2_pair_eq_cases _ _ _ _ hxt hyeq).2 (not_not.mp hyx)

private lemma buildPair_roundtrip {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2))
    {L₁ L₂ S₁ S₂ K₁ M₁ : Finset (Fin n)} (hL₁ : L₁ ⊆ diffSet x) (hL₂ : L₂ ⊆ eqSet x)
    (hS₁ : S₁ ⊆ L₁) (hS₂ : S₂ ⊆ L₂) (hK₁ : K₁ ⊆ eqSet x \ L₂)
    (hM₁ : M₁ ⊆ diffSet x \ L₁) :
    let y := buildPair x L₁ L₂ S₁ S₂ K₁ M₁
    c2Diff x y = L₁ ∧ c2Eq x y = L₂ ∧ sDiff x y = S₁ ∧ sEq x y = S₂ ∧
      c3Set x y = K₁ ∧ c1Set x y = M₁ := by
  intro y
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hc2D : c2Diff x y = L₁ := by
    ext t
    simp only [c2Diff, Finset.mem_filter, y, buildPair]
    constructor
    · rintro ⟨hdt, heq⟩
      simp only [hdt, ↓reduceIte] at heq
      by_contra htL
      simp only [htL, ↓reduceIte] at heq
      split_ifs at heq
      · exact (mem_diffSet.mp hdt).symm heq
      · exact mem_diffSet.mp hdt heq
    · intro htL
      have hdt := hL₁ htL
      refine ⟨hdt, ?_⟩
      simp [hdt, htL]
  have hc2E : c2Eq x y = L₂ := by
    ext t
    simp only [c2Eq, Finset.mem_filter, y, buildPair]
    constructor
    · rintro ⟨het, hne⟩
      have hdt : t ∉ diffSet x := by simpa [eqSet] using het
      simp only [hdt, ↓reduceIte] at hne
      by_contra htL
      simp only [htL, ↓reduceIte] at hne
      split_ifs at hne
      · exact hne (congrArg (1 + ·) (mem_eqSet.mp het))
      · exact hne (mem_eqSet.mp het)
    · intro htL
      have het := hL₂ htL
      have hdt : t ∉ diffSet x := by simpa [eqSet] using het
      refine ⟨het, ?_⟩
      simp only [hdt, htL, ↓reduceIte]
      split_ifs <;> [exact h01.symm; exact h01]
  have hsD : sDiff x y = S₁ := by
    ext t
    simp only [sDiff, Finset.mem_filter, hc2D]
    constructor
    · rintro ⟨htL, hy1⟩
      have hdt := hL₁ htL
      simp only [y, buildPair, hdt, htL, ↓reduceIte] at hy1
      split_ifs at hy1 with hts
      · exact hts
      · exact absurd hy1 h01
    · intro htS
      have htL := hS₁ htS
      have hdt := hL₁ htL
      refine ⟨htL, ?_⟩
      simp [y, buildPair, hdt, htL, htS]
  have hsE : sEq x y = S₂ := by
    ext t
    simp only [sEq, Finset.mem_filter, hc2E]
    constructor
    · rintro ⟨htL, hy1⟩
      have het := hL₂ htL
      have hdt : t ∉ diffSet x := by simpa [eqSet] using het
      simp only [y, buildPair, hdt, htL, ↓reduceIte] at hy1
      split_ifs at hy1 with hts
      · exact hts
      · exact absurd hy1 h01
    · intro htS
      have htL := hS₂ htS
      have het := hL₂ htL
      have hdt : t ∉ diffSet x := by simpa [eqSet] using het
      refine ⟨htL, ?_⟩
      simp [y, buildPair, hdt, htL, htS]
  have hc3 : c3Set x y = K₁ := by
    ext t
    simp only [c3Set, Finset.mem_filter, Finset.mem_sdiff, hc2E]
    constructor
    · rintro ⟨⟨het, htL⟩, hyx⟩
      have hdt : t ∉ diffSet x := by simpa [eqSet] using het
      simp only [y, buildPair, hdt, htL, ↓reduceIte] at hyx
      split_ifs at hyx with htK
      · exact htK
      · exact absurd rfl hyx
    · intro htK
      obtain ⟨het, htL⟩ := Finset.mem_sdiff.mp (hK₁ htK)
      have hdt : t ∉ diffSet x := by simpa [eqSet] using het
      refine ⟨⟨het, htL⟩, ?_⟩
      simp only [y, buildPair, hdt, htL, htK, ↓reduceIte]
      exact zmod2_one_add_ne (x.1 t)
  have hc1 : c1Set x y = M₁ := by
    ext t
    simp only [c1Set, Finset.mem_filter, Finset.mem_sdiff, hc2D]
    constructor
    · rintro ⟨⟨hdt, htL⟩, hyx⟩
      simp only [y, buildPair, hdt, htL, ↓reduceIte] at hyx
      split_ifs at hyx with htM
      · exact htM
      · exact absurd rfl hyx
    · intro htM
      obtain ⟨hdt, htL⟩ := Finset.mem_sdiff.mp (hM₁ htM)
      refine ⟨⟨hdt, htL⟩, ?_⟩
      simp only [y, buildPair, hdt, htL, htM, ↓reduceIte]
      exact (mem_diffSet.mp hdt).symm
  exact ⟨hc2D, hc2E, hsD, hsE, hc3, hc1⟩

private lemma card_powerset_product_filter {α : Type*} (A B : Finset α)
    (bound rLim : ℕ) (hlim : bound ≤ rLim) :
    ((A.powerset ×ˢ B.powerset).filter fun p ↦ 4 * p.1.card + p.2.card ≤ bound).card =
      ∑ p ∈ Finset.range (rLim + 1) ×ˢ Finset.range (rLim + 1),
        if 4 * p.1 + p.2 ≤ bound then A.card.choose p.1 * B.card.choose p.2 else 0 := by
  classical
  let F := (A.powerset ×ˢ B.powerset).filter fun p ↦ 4 * p.1.card + p.2.card ≤ bound
  have hmaps : ∀ q ∈ F, (q.1.card, q.2.card) ∈
      Finset.range (rLim + 1) ×ˢ Finset.range (rLim + 1) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;> omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hle : 4 * p.1 + p.2 ≤ bound
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
    have hfib : (F.filter fun q ↦ (q.1.card, q.2.card) = p) =
        A.powersetCard p.1 ×ˢ B.powersetCard p.2 := by
      ext q
      simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powersetCard, Prod.ext_iff]
      constructor
      · rintro ⟨⟨⟨hq1, hq2⟩, _⟩, h1, h2⟩
        exact ⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩
      · rintro ⟨⟨hq1, h1⟩, ⟨hq2, h2⟩⟩
        exact ⟨⟨⟨hq1, hq2⟩, by rw [h1, h2]; exact hle⟩, h1, h2⟩
    rw [hfib, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hle, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro q hq heq
    rw [Finset.mem_filter] at hq
    rw [← heq] at hle
    exact hle hq.2

private lemma card_aldBall_filter_c2_card {n r i l₁ l₂ : ℕ}
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx : hammingDist x.1 x.2 = i) :
    ((aldBall n r 1 x).filter fun y ↦
        (c2Diff x y).card = l₁ ∧ (c2Eq x y).card = l₂).card =
      if 2 * (l₁ + l₂) ≤ r then
        i.choose l₁ * (n - i).choose l₂ * 2 ^ l₁ * 2 ^ l₂ *
          ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
            if 4 * p.1 + p.2 ≤ r - 2 * (l₁ + l₂) then
              (n - i - l₂).choose p.1 * (i - l₁).choose p.2
            else 0
      else 0 := by
  let S := (aldBall n r 1 x).filter fun y ↦ (c2Diff x y).card = l₁ ∧ (c2Eq x y).card = l₂
  change S.card = _
  by_cases h2 : 2 * (l₁ + l₂) ≤ r
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
    let P := (diffSet x).powersetCard l₁ ×ˢ (eqSet x).powersetCard l₂
    have hmaps : ∀ y ∈ S, (c2Diff x y, c2Eq x y) ∈ P := by
      intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hy.2.1⟩,
         Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hy.2.2⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ L ∈ P,
        (S.filter fun y ↦ (c2Diff x y, c2Eq x y) = L).card =
          2 ^ l₁ * 2 ^ l₂ *
            ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
              if 4 * p.1 + p.2 ≤ r - 2 * (l₁ + l₂) then
                (n - i - l₂).choose p.1 * (i - l₁).choose p.2
              else 0 := by
      intro L hL
      obtain ⟨hL₁, hL₂⟩ := Finset.mem_product.mp hL
      obtain ⟨hL₁_sub, hL₁_card⟩ := Finset.mem_powersetCard.mp hL₁
      obtain ⟨hL₂_sub, hL₂_card⟩ := Finset.mem_powersetCard.mp hL₂
      let R := L.1.powerset ×ˢ L.2.powerset ×ˢ
        ((eqSet x \ L.2).powerset ×ˢ (diffSet x \ L.1).powerset).filter
          fun p ↦ 4 * p.1.card + p.2.card ≤ r - 2 * (l₁ + l₂)
      have hbij : (S.filter fun y ↦ (c2Diff x y, c2Eq x y) = L).card = R.card := by
        refine Finset.card_bij
          (fun y _ ↦ (sDiff x y, sEq x y, c3Set x y, c1Set x y)) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_filter, mem_aldBall, Prod.ext_iff] at hy
          obtain ⟨⟨hy_ball, _, _⟩, h1, h2L⟩ := hy
          dsimp only at h1 h2L
          have hdist := aldDist_one_eq_decomp x y
          rw [h1, h2L, hL₁_card, hL₂_card] at hdist
          refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
            Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩, ?_⟩⟩⟩
          · rw [← h1]; exact Finset.filter_subset _ _
          · rw [← h2L]; exact Finset.filter_subset _ _
          · rw [← h2L]; exact Finset.filter_subset _ _
          · rw [← h1]; exact Finset.filter_subset _ _
          · dsimp only; omega
        · intro y₁ hy₁ y₂ hy₂ heq
          rw [Finset.mem_filter, Finset.mem_filter, Prod.ext_iff] at hy₁ hy₂
          obtain ⟨-, h1₁, h2₁⟩ := hy₁
          obtain ⟨-, h1₂, h2₂⟩ := hy₂
          dsimp only at h1₁ h2₁ h1₂ h2₂
          rcases Prod.ext_iff.mp heq with ⟨hs1, hrest⟩
          rcases Prod.ext_iff.mp hrest with ⟨hs2, hrest2⟩
          rcases Prod.ext_iff.mp hrest2 with ⟨hc3, hc1⟩
          dsimp only at hs1 hs2 hc3 hc1
          rw [← buildPair_extract x y₁, ← buildPair_extract x y₂, h1₁, h1₂, h2₁, h2₂,
            hs1, hs2, hc3, hc1]
        · intro q hq
          rcases q with ⟨S₁, S₂, K₁, M₁⟩
          rw [Finset.mem_product] at hq
          obtain ⟨hS₁, hq2⟩ := hq
          rw [Finset.mem_product] at hq2
          obtain ⟨hS₂, hKM⟩ := hq2
          rw [Finset.mem_filter, Finset.mem_product] at hKM
          obtain ⟨⟨hK₁, hM₁⟩, hle⟩ := hKM
          rw [Finset.mem_powerset] at hS₁ hS₂ hK₁ hM₁
          let y := buildPair x L.1 L.2 S₁ S₂ K₁ M₁
          obtain ⟨hc2D, hc2E, hsD, hsE, hc3, hc1⟩ :=
            buildPair_roundtrip x hL₁_sub hL₂_sub hS₁ hS₂ hK₁ hM₁
          have hball : y ∈ aldBall n r 1 x := by
            rw [mem_aldBall, aldDist_one_eq_decomp, hc2D, hc2E, hc3, hc1, hL₁_card, hL₂_card]
            omega
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨hball, hc2D ▸ hL₁_card, hc2E ▸ hL₂_card⟩, Prod.ext hc2D hc2E⟩, ?_⟩
          exact Prod.ext hsD (Prod.ext hsE (Prod.ext hc3 hc1))
      have hcardR : R.card = 2 ^ l₁ * 2 ^ l₂ *
          ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
            if 4 * p.1 + p.2 ≤ r - 2 * (l₁ + l₂) then
              (n - i - l₂).choose p.1 * (i - l₁).choose p.2
            else 0 := by
        dsimp only [R]
        rw [Finset.card_product, Finset.card_product, Finset.card_powerset,
          Finset.card_powerset, hL₁_card, hL₂_card,
          card_powerset_product_filter (eqSet x \ L.2) (diffSet x \ L.1)
            (r - 2 * (l₁ + l₂)) r (Nat.sub_le _ _),
          Finset.card_sdiff_of_subset hL₂_sub, Finset.card_sdiff_of_subset hL₁_sub,
          card_eqSet, card_diffSet, hx, hL₂_card, hL₁_card, mul_assoc]
      exact hbij.trans hcardR
    calc ∑ L ∈ P, (S.filter fun y ↦ (c2Diff x y, c2Eq x y) = L).card
        = ∑ _ ∈ P, 2 ^ l₁ * 2 ^ l₂ *
            ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
              if 4 * p.1 + p.2 ≤ r - 2 * (l₁ + l₂) then
                (n - i - l₂).choose p.1 * (i - l₁).choose p.2
              else 0 := Finset.sum_congr rfl hfiber
      _ = P.card * (2 ^ l₁ * 2 ^ l₂ *
            ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
              if 4 * p.1 + p.2 ≤ r - 2 * (l₁ + l₂) then
                (n - i - l₂).choose p.1 * (i - l₁).choose p.2
              else 0) := by rw [Finset.sum_const, smul_eq_mul]
      _ = _ := by
          dsimp only [P]
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            card_diffSet, card_eqSet, hx]
          ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro y hy
    rw [mem_aldBall] at hy
    have hdist := aldDist_one_eq_decomp x y
    rintro ⟨h1, h2'⟩
    omega

theorem card_aldBall_filter_hammingDist_eq_kaykobadCount {n r i j : ℕ}
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} (hx : hammingDist x.1 x.2 = i) :
    ((aldBall n r 1 x).filter fun y ↦ hammingDist y.1 y.2 = j).card =
      kaykobadCount n r i j := by
  let F := (aldBall n r 1 x).filter fun y ↦ hammingDist y.1 y.2 = j
  change F.card = kaykobadCount n r i j
  rw [kaykobadCount_def]
  have hc2_le : ∀ y, (c2Diff x y).card ≤ i := fun y ↦ by
    rw [← hx, ← card_diffSet x]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte]
    have hmaps : ∀ y ∈ F, (c2Diff x y).card ∈ Finset.range (r / 2 + 1) := by
      intro y hy
      rw [Finset.mem_filter, mem_aldBall] at hy
      have hdist := aldDist_one_eq_decomp x y
      rw [Finset.mem_range]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfib : (F.filter fun y ↦ (c2Diff x y).card = l) =
        (aldBall n r 1 x).filter fun y ↦
          (c2Diff x y).card = l ∧ (c2Eq x y).card = j - i + l := by
      ext y
      simp only [F, Finset.mem_filter]
      have hd := hammingDist_eq_decomp x y
      have hle := hc2_le y
      rw [hx] at hd
      constructor
      · rintro ⟨⟨hy, hyj⟩, hyl⟩
        exact ⟨hy, hyl, by omega⟩
      · rintro ⟨hy, hyl, hy2⟩
        exact ⟨⟨hy, by omega⟩, hyl⟩
    rw [hfib, card_aldBall_filter_c2_card hx]
    have hsum_eq : l + (j - i + l) = j - i + 2 * l := by omega
    rw [hsum_eq]
    split_ifs with hr
    · by_cases hni : j - i + l ≤ n - i
      · have hsub : n - i - (j - i + l) = n - j - l := by omega
        rw [hsub]
        ring
      · have hcz : (n - i).choose (j - i + l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hcz]
        simp
    · rfl
  · simp only [hij, ↓reduceIte]
    have hmaps : ∀ y ∈ F, (c2Eq x y).card ∈ Finset.range (r / 2 + 1) := by
      intro y hy
      rw [Finset.mem_filter, mem_aldBall] at hy
      have hdist := aldDist_one_eq_decomp x y
      rw [Finset.mem_range]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfib : (F.filter fun y ↦ (c2Eq x y).card = l) =
        (aldBall n r 1 x).filter fun y ↦
          (c2Diff x y).card = i - j + l ∧ (c2Eq x y).card = l := by
      ext y
      simp only [F, Finset.mem_filter]
      have hd := hammingDist_eq_decomp x y
      have hle := hc2_le y
      rw [hx] at hd
      constructor
      · rintro ⟨⟨hy, hyj⟩, hyl⟩
        exact ⟨hy, by omega, hyl⟩
      · rintro ⟨hy, hy1, hyl⟩
        exact ⟨⟨hy, by omega⟩, hyl⟩
    rw [hfib, card_aldBall_filter_c2_card hx]
    have hsum_eq : (i - j + l) + l = i - j + 2 * l := by omega
    rw [hsum_eq]
    split_ifs with hr
    · by_cases hil : i - j + l ≤ i
      · have hsub : i - (i - j + l) = j - l := by omega
        rw [hsub]
        have hinner : (∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
            if 4 * p.1 + p.2 ≤ r - 2 * (i - j + 2 * l) then
              (n - i - l).choose p.1 * (j - l).choose p.2
            else 0) =
            ∑ p ∈ Finset.range (r + 1) ×ˢ Finset.range (r + 1),
              if 4 * p.1 + p.2 ≤ r - 2 * (i - j + 2 * l) then
                (j - l).choose p.2 * (n - i - l).choose p.1
              else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          split_ifs <;> simp [mul_comm]
        rw [hinner]
        ring
      · have hcz : i.choose (i - j + l) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hcz]
        simp
    · rfl

theorem aldOrbitMatrix_transpose_eq_kaykobadCount (n r : ℕ) (i j : Fin (n + 1)) :
    (aldOrbitMatrix n r 1 (aldSymmGroup n))ᵀ
      ((aldSymmOrbitEquiv n).symm i) ((aldSymmOrbitEquiv n).symm j) =
      (kaykobadCount n r i.1 j.1 : ℝ) := by
  have hx₀ : canonPair n i.1 ∈
      orbitSet (aldSymmGroup n) ((aldSymmOrbitEquiv n).symm i) := by
    rw [mem_orbitSet_iff, aldSymmOrbitEquiv_symm_apply]
  rw [Matrix.transpose_apply,
    aldOrbitMatrix_apply_eq_of_mem_orbitSet (aldSymmGroup_le_aldConfusionAutSubgroup n r 1) hx₀]
  congr 1
  have hfilt : (orbitSet (aldSymmGroup n) ((aldSymmOrbitEquiv n).symm j)).filter
      (fun y ↦ y ∈ aldBall n r 1 (canonPair n i.1)) =
      (aldBall n r 1 (canonPair n i.1)).filter fun y ↦ hammingDist y.1 y.2 = j.1 := by
    ext y
    simp only [Finset.mem_filter, mem_orbitSet_iff]
    constructor
    · rintro ⟨hy, hyb⟩
      refine ⟨hyb, ?_⟩
      have h' := congrArg (fun q ↦ (aldSymmOrbitEquiv n q : ℕ)) hy
      simpa only [aldSymmOrbitEquiv_mk, Equiv.apply_symm_apply] using h'
    · rintro ⟨hyb, hyd⟩
      refine ⟨?_, hyb⟩
      apply (aldSymmOrbitEquiv n).injective
      ext
      simp [hyd, hammingDist_canonPair (Nat.le_of_lt_succ j.2)]
  rw [hfilt]
  exact card_aldBall_filter_hammingDist_eq_kaykobadCount
    (hammingDist_canonPair (Nat.le_of_lt_succ i.2))

theorem kaykobadCount_mulVec_eq (n r : ℕ) (w : Fin (n + 1) → ℝ)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ∑ j : Fin (n + 1), (kaykobadCount n r (hammingDist x.1 x.2) j.1 : ℝ) * w j =
      ∑ y ∈ aldBall n r 1 x,
        w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := aldBall n r 1 x) (t := (Finset.univ : Finset (Fin (n + 1))))
    (g := fun y ↦
      (⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ : Fin (n + 1)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun y ↦ w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩)
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hset : (aldBall n r 1 x).filter
      (fun y ↦ (⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ :
        Fin (n + 1)) = j) =
      (aldBall n r 1 x).filter fun y ↦ hammingDist y.1 y.2 = j.1 := by
    ext y; simp [Fin.ext_iff]
  rw [hset]
  calc ((kaykobadCount n r (hammingDist x.1 x.2) j.1 : ℝ) * w j)
      = (((aldBall n r 1 x).filter fun y ↦ hammingDist y.1 y.2 = j.1).card : ℝ) * w j := by
        rw [card_aldBall_filter_hammingDist_eq_kaykobadCount rfl]
    _ = ∑ _ ∈ (aldBall n r 1 x).filter fun y ↦ hammingDist y.1 y.2 = j.1, w j := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun y hy ↦ by
        have hyd := (Finset.mem_filter.mp hy).2
        congr 1; exact Fin.ext hyd.symm

end KaykobadCount

section KaykobadLemma

/-- **Kaykobad's lemma** (Lemma 10, `ALD-Olgica.tex` lines 866–869): if `M` is an `m × m`
real matrix with nonnegative entries and nonzero diagonal, and `b > 0` satisfies
`∑ j ≠ i, M i j * (b j / M j j) < b i` for every `i`, then `M` is invertible and
`M⁻¹ *ᵥ b ≥ 0`. -/
theorem lemma_positive_kaykobad {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j) (hM_diag : ∀ i, M i i ≠ 0) (hb_pos : ∀ i, 0 < b i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, M i j * (b j / M j j)) < b i) :
    IsUnit M ∧ ∀ i, 0 ≤ (M⁻¹ *ᵥ b) i := by
  have hM_pos : ∀ i, 0 < M i i := fun i ↦ lt_of_le_of_ne (hM_nonneg i i) (hM_diag i).symm
  let d : Fin m → ℝ := fun j ↦ b j / M j j
  have hd_pos : ∀ j, 0 < d j := fun j ↦ div_pos (hb_pos j) (hM_pos j)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d
  let A : Matrix (Fin m) (Fin m) ℝ := M * D
  have hA_apply : ∀ i j, A i j = M i j * d j := fun i j ↦ by simp [A, D]
  have hA_diag : ∀ i, A i i = b i := fun i ↦ by
    rw [hA_apply]; dsimp only [d]; field_simp [(hM_pos i).ne']
  have hA_nonneg : ∀ i j, 0 ≤ A i j := fun i j ↦ by
    rw [hA_apply]; exact mul_nonneg (hM_nonneg i j) (hd_pos j).le
  have hA_dom : A.IsStrictlyRowDiagDominant := by
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i
    rw [Matrix.offDiagRowSum_def, hA_diag, Real.norm_of_nonneg (hb_pos i).le]
    calc ∑ j ∈ Finset.univ.erase i, ‖A i j‖
        = ∑ j ∈ Finset.univ.erase i, M i j * (b j / M j j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Real.norm_of_nonneg (hA_nonneg i j), hA_apply]
      _ < b i := hdom i
  have hA_unit : IsUnit A := hA_dom.isUnit
  have hDinv_unit : IsUnit (Matrix.diagonal fun j ↦ (d j)⁻¹) := by
    refine ⟨⟨Matrix.diagonal fun j ↦ (d j)⁻¹, D, ?_, ?_⟩, rfl⟩
    · ext i j
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; exact inv_mul_cancel₀ (hd_pos i).ne'
      · rfl
    · ext i j
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; exact mul_inv_cancel₀ (hd_pos i).ne'
      · rfl
  have hM_unit : IsUnit M := by
    have hMD : A * Matrix.diagonal (fun j ↦ (d j)⁻¹) = M := by
      dsimp only [A, D]
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext i j
        rw [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · subst h; exact mul_inv_cancel₀ (hd_pos i).ne'
        · rfl
      rw [h1, Matrix.mul_one]
    rw [← hMD]
    exact hA_unit.mul hDinv_unit
  refine ⟨hM_unit, fun i₀ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Fin.elim0 i₀
  let x : Fin m → ℝ := M⁻¹ *ᵥ b
  have hMx : M *ᵥ x = b := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM_unit),
      Matrix.one_mulVec]
  let y : Fin m → ℝ := fun j ↦ M j j * x j / b j
  have hDy : D *ᵥ y = x := by
    ext j
    simp only [D, Matrix.mulVec_diagonal, y, d]
    have hbj : b j ≠ 0 := (hb_pos j).ne'
    have hMj : M j j ≠ 0 := (hM_pos j).ne'
    field_simp [hbj, hMj]
  have hAy : A *ᵥ y = b := by
    dsimp only [A]
    rw [← Matrix.mulVec_mulVec, hDy, hMx]
  have hy_eq : ∀ i, y i = 1 - ∑ j ∈ Finset.univ.erase i, (A i j / b i) * y j := by
    intro i
    have hbi := congrFun hAy i
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      hA_diag] at hbi
    have hbi_ne : b i ≠ 0 := (hb_pos i).ne'
    have hy_sum : b i * y i = b i - ∑ j ∈ Finset.univ.erase i, A i j * y j := by linarith
    calc y i = (b i * y i) / b i := (mul_div_cancel_left₀ (y i) hbi_ne).symm
      _ = (b i - ∑ j ∈ Finset.univ.erase i, A i j * y j) / b i := by rw [hy_sum]
      _ = 1 - ∑ j ∈ Finset.univ.erase i, (A i j / b i) * y j := by
          rw [sub_div, div_self hbi_ne, Finset.sum_div]
          refine congrArg (1 - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  let α : Fin m → ℝ := fun i ↦ (∑ j ∈ Finset.univ.erase i, A i j) / b i
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦ hA_nonneg i j) (hb_pos i).le
  have hα_lt_one : ∀ i, α i < 1 := fun i ↦ by
    rw [div_lt_one (hb_pos i)]
    have hdom_i := hA_dom i
    rw [Matrix.offDiagRowSum_def, hA_diag, Real.norm_of_nonneg (hb_pos i).le] at hdom_i
    simpa only [Real.norm_of_nonneg (hA_nonneg _ _)] using hdom_i
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m)) y hne
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) y hne
  have hyl_le : y l ≤ 1 - α l * y k := by
    have hsum_ge : α l * y k ≤ ∑ j ∈ Finset.univ.erase l, (A l j / b l) * y j := by
      calc α l * y k
          = ∑ j ∈ Finset.univ.erase l, (A l j / b l) * y k := by
            dsimp only [α]
            rw [Finset.sum_div, Finset.sum_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase l, (A l j / b l) * y j :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j))
                (div_nonneg (hA_nonneg l j) (hb_pos l).le)
    rw [hy_eq l]
    linarith
  have hyk_ge : 1 - α k * y l ≤ y k := by
    have hsum_le : ∑ j ∈ Finset.univ.erase k, (A k j / b k) * y j ≤ α k * y l := by
      calc ∑ j ∈ Finset.univ.erase k, (A k j / b k) * y j
          ≤ ∑ j ∈ Finset.univ.erase k, (A k j / b k) * y l :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hl j (Finset.mem_univ j))
                (div_nonneg (hA_nonneg k j) (hb_pos k).le)
        _ = α k * y l := by
            dsimp only [α]
            rw [Finset.sum_div, Finset.sum_mul]
    rw [hy_eq k]
    linarith
  have hcomb : (1 - α k * α l) * y k ≥ 1 - α k := by
    have hmul : α k * y l ≤ α k * (1 - α l * y k) :=
      mul_le_mul_of_nonneg_left hyl_le (hα_nonneg k)
    linarith
  have hdenom_pos : 0 < 1 - α k * α l := by
    nlinarith [hα_nonneg k, hα_lt_one k, hα_nonneg l, hα_lt_one l]
  have hyk_pos : 0 < y k := by
    have h1 : 0 < 1 - α k := sub_pos.mpr (hα_lt_one k)
    nlinarith
  have hyi_pos : 0 < y i₀ := lt_of_lt_of_le hyk_pos (hk i₀ (Finset.mem_univ i₀))
  change 0 ≤ x i₀
  rw [← hDy, Matrix.mulVec_diagonal]
  exact mul_nonneg (hd_pos i₀).le hyi_pos.le

end KaykobadLemma

section TheoremWeights1

/-- Literal matrix `hatALiteral(n, r)` from `ALD-Olgica.tex` lines 861–863, capping off-diagonal
entries `(i, j)` by `(K(n, r, i, i) - 1) / r` using the row diagonal `i` instead of column `j`. -/
noncomputable def hatALiteral (n r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (kaykobadCount n r i.1 i.1 : ℝ)
    else min (kaykobadCount n r i.1 j.1 : ℝ)
      (((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ))

theorem hatALiteral_def (n r : ℕ) :
    hatALiteral n r = Matrix.of fun i j ↦
      if i = j then (kaykobadCount n r i.1 i.1 : ℝ)
      else min (kaykobadCount n r i.1 j.1 : ℝ)
        (((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ)) := by rfl

@[simp]
theorem hatALiteral_apply (n r : ℕ) (i j : Fin (n + 1)) :
    hatALiteral n r i j =
      if i = j then (kaykobadCount n r i.1 i.1 : ℝ)
      else min (kaykobadCount n r i.1 j.1 : ℝ)
        (((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ)) := by rfl

private lemma card_erase_filter_two_mul_dist_le (n r : ℕ) (i : Fin (n + 1)) :
    ((Finset.univ.erase i).filter fun j : Fin (n + 1) ↦
      2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r).card ≤ r := by
  let S := (Finset.univ.erase i).filter fun j : Fin (n + 1) ↦
    2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r
  let A := S.filter fun j : Fin (n + 1) ↦ j.1 < i.1
  let B := S.filter fun j : Fin (n + 1) ↦ i.1 < j.1
  have hsplit : S = A ∪ B := by
    ext j
    simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hu⟩, hdist⟩
      have hne_val : j.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact Or.inl ⟨⟨⟨hne, hu⟩, hdist⟩, hlt⟩
      · exact Or.inr ⟨⟨⟨hne, hu⟩, hdist⟩, hgt⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hA_card : A.card ≤ r / 2 := by
    have hinj : Function.Injective (fun j : A ↦ (⟨i.1 - j.1.1 - 1, by
        have hj := (Finset.mem_filter.mp j.2).1
        have hlt := (Finset.mem_filter.mp j.2).2
        have hdist := (Finset.mem_filter.mp hj).2
        omega⟩ : Fin (r / 2))) := by
      intro a b hab
      have hlt_a := (Finset.mem_filter.mp a.2).2
      have hlt_b := (Finset.mem_filter.mp b.2).2
      have hv := congrArg Fin.val hab
      dsimp only at hv
      exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hB_card : B.card ≤ r / 2 := by
    have hinj : Function.Injective (fun j : B ↦ (⟨j.1.1 - i.1 - 1, by
        have hj := (Finset.mem_filter.mp j.2).1
        have hgt := (Finset.mem_filter.mp j.2).2
        have hdist := (Finset.mem_filter.mp hj).2
        omega⟩ : Fin (r / 2))) := by
      intro a b hab
      have hgt_a := (Finset.mem_filter.mp a.2).2
      have hgt_b := (Finset.mem_filter.mp b.2).2
      have hv := congrArg Fin.val hab
      dsimp only at hv
      exact Subtype.ext (Fin.ext (by omega))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  calc S.card = (A ∪ B).card := by rw [hsplit]
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ r / 2 + r / 2 := Nat.add_le_add hA_card hB_card
    _ ≤ r := by omega

theorem isUnit_hatALiteral (n r : ℕ) (hr : 1 ≤ r) : IsUnit (hatALiteral n r) := by
  refine Matrix.IsStrictlyRowDiagDominant.isUnit ?_
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  intro i
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiag_pos : (1 : ℝ) ≤ (kaykobadCount n r i.1 i.1 : ℝ) := by
    exact_mod_cast kaykobadCount_diag_pos n r i.1
  have hnonneg : ∀ j, 0 ≤ hatALiteral n r i j := fun j ↦ by
    rw [hatALiteral_apply]
    split_ifs
    · positivity
    · exact le_min (Nat.cast_nonneg _) (div_nonneg (by linarith) hr_pos.le)
  have hdiag_eq : ‖hatALiteral n r i i‖ = (kaykobadCount n r i.1 i.1 : ℝ) := by
    rw [hatALiteral_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Real.norm_of_nonneg (by positivity)]
  rw [Matrix.offDiagRowSum_def, hdiag_eq]
  let S := (Finset.univ.erase i).filter fun j : Fin (n + 1) ↦
    2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, ‖hatALiteral n r i j‖ =
      ∑ j ∈ S, hatALiteral n r i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
      (fun j ↦ 2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r)]
    have hz : ∑ j ∈ (Finset.univ.erase i).filter
        (fun j : Fin (n + 1) ↦ ¬ 2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r),
        ‖hatALiteral n r i j‖ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_erase, not_le] at hj
      have hk0 := kaykobadCount_eq_zero_of_lt (n := n) hj.2
      rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj.1.1, hk0,
        Nat.cast_zero, min_eq_left (div_nonneg (by linarith) hr_pos.le), norm_zero]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ Real.norm_of_nonneg (hnonneg j)
  rw [hsum_eq]
  have hle_term : ∀ j ∈ S,
      hatALiteral n r i j ≤ ((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ) := fun j hj ↦ by
      have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm
      rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      exact min_le_right _ _
  calc ∑ j ∈ S, hatALiteral n r i j
      ≤ ∑ _ ∈ S, (((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ)) := Finset.sum_le_sum hle_term
    _ = (S.card : ℝ) * (((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r : ℝ) * (((kaykobadCount n r i.1 i.1 : ℝ) - 1) / (r : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by linarith) hr_pos.le)
        exact_mod_cast card_erase_filter_two_mul_dist_le n r i
    _ = (kaykobadCount n r i.1 i.1 : ℝ) - 1 := by field_simp [hr_pos.ne']
    _ < (kaykobadCount n r i.1 i.1 : ℝ) := by linarith

private lemma kaykobadCount_3_4_eq (i j : Fin 4) :
    kaykobadCount 3 4 i.1 j.1 =
      (![![4, 6, 12, 0], ![2, 12, 8, 4], ![4, 8, 13, 8], ![0, 12, 24, 8]] :
        Matrix (Fin 4) (Fin 4) ℕ) i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma hatALiteral_3_4_eq (i j : Fin 4) :
    hatALiteral 3 4 i j =
      (!![4, 3 / 4, 3 / 4, 0;
          2, 12, 11 / 4, 11 / 4;
          3, 3, 13, 3;
          0, 7 / 4, 7 / 4, 8] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [hatALiteral_apply, kaykobadCount_3_4_eq i j, kaykobadCount_3_4_eq i i]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Counterexample to the literal formulation of Theorem 11
(`ALD-Olgica.tex` lines 861–863 and 871–874):
using the literal row-normalized matrix `hatALiteral` at `n = 3, r = 4`, the weight vector
`w = (hatALiteral 3 4)⁻¹ *ᵥ 1` has `w_2 = -212 / 16219 < 0`. -/
theorem th_weights1_literal_negative_weight :
    ((hatALiteral 3 4)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) ⟨2, by decide⟩ < 0 := by
  let w : Fin 4 → ℝ := ![4045 / 16219, 264 / 16219, -212 / 16219, 288 / 2317]
  have hmul : hatALiteral 3 4 *ᵥ w = fun _ ↦ (1 : ℝ) := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp_rw [hatALiteral_3_4_eq]
    fin_cases i <;> simp [w] <;> norm_num
  have hunit := isUnit_hatALiteral 3 4 (by decide)
  have hw_eq : (hatALiteral 3 4)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) = w := by
    rw [← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((hatALiteral 3 4).isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  rw [hw_eq]
  norm_num [w]

private lemma kaykobadCount_5_8_diag_eq (i : Fin 6) :
    kaykobadCount 5 8 i.1 i.1 = (![16, 80, 163, 193, 160, 32] : Fin 6 → ℕ) i := by
  fin_cases i <;> decide

private lemma kaykobadCount_5_8_small_off :
    kaykobadCount 5 8 2 0 = 16 ∧ kaykobadCount 5 8 3 0 = 8 ∧ kaykobadCount 5 8 4 0 = 16 := by
  decide

private lemma kaykobadCount_5_8_off_ge :
    ∀ i j : Fin 6, i ≠ j → ¬ (i = 0 ∧ j = 5) → ¬ (i = 5 ∧ j = 0) →
      ¬ (i = 2 ∧ j = 0) → ¬ (i = 3 ∧ j = 0) → ¬ (i = 4 ∧ j = 0) →
      kaykobadCount 5 8 i.1 i.1 ≤ 8 * kaykobadCount 5 8 i.1 j.1 + 1 := by
  decide

private lemma hatALiteral_5_8_eq (i j : Fin 6) :
    hatALiteral 5 8 i j =
      (!![16, 15 / 8, 15 / 8, 15 / 8, 15 / 8, 0;
          79 / 8, 80, 79 / 8, 79 / 8, 79 / 8, 79 / 8;
          16, 81 / 4, 163, 81 / 4, 81 / 4, 81 / 4;
          8, 24, 24, 193, 24, 24;
          16, 159 / 8, 159 / 8, 159 / 8, 160, 159 / 8;
          0, 31 / 8, 31 / 8, 31 / 8, 31 / 8, 32] : Matrix (Fin 6) (Fin 6) ℝ) i j := by
  have hd := kaykobadCount_5_8_diag_eq i
  have hs := kaykobadCount_5_8_small_off
  by_cases heq : i = j
  · subst heq
    rw [hatALiteral_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hd]
    fin_cases i <;> norm_num
  · by_cases h05 : i = 0 ∧ j = 5
    · rcases h05 with ⟨rfl, rfl⟩
      rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq, hd]
      rw [show kaykobadCount 5 8 (0 : Fin 6).1 (5 : Fin 6).1 = 0 from
        kaykobadCount_eq_zero_of_lt (by decide)]
      norm_num
    · by_cases h50 : i = 5 ∧ j = 0
      · rcases h50 with ⟨rfl, rfl⟩
        rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq, hd]
        rw [show kaykobadCount 5 8 (5 : Fin 6).1 (0 : Fin 6).1 = 0 from
          kaykobadCount_eq_zero_of_lt (by decide)]
        norm_num
      · by_cases h20 : i = 2 ∧ j = 0
        · rcases h20 with ⟨rfl, rfl⟩
          rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq, hd]
          rw [show kaykobadCount 5 8 (2 : Fin 6).1 (0 : Fin 6).1 = 16 from hs.1]
          norm_num
        · by_cases h30 : i = 3 ∧ j = 0
          · rcases h30 with ⟨rfl, rfl⟩
            rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq, hd]
            rw [show kaykobadCount 5 8 (3 : Fin 6).1 (0 : Fin 6).1 = 8 from hs.2.1]
            norm_num
          · by_cases h40 : i = 4 ∧ j = 0
            · rcases h40 with ⟨rfl, rfl⟩
              rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq, hd]
              rw [show kaykobadCount 5 8 (4 : Fin 6).1 (0 : Fin 6).1 = 16 from hs.2.2]
              norm_num
            · have hge : (kaykobadCount 5 8 i.1 i.1 : ℝ) - 1 ≤
                  8 * (kaykobadCount 5 8 i.1 j.1 : ℝ) := by
                have hgR : (kaykobadCount 5 8 i.1 i.1 : ℝ) ≤
                    8 * (kaykobadCount 5 8 i.1 j.1 : ℝ) + 1 := by
                  exact_mod_cast kaykobadCount_5_8_off_ge i j heq h05 h50 h20 h30 h40
                linarith
              rw [hatALiteral_apply, ite_eq_right_iff.mpr fun h ↦ absurd h heq,
                min_eq_right (by linarith), hd]
              fin_cases i <;> fin_cases j <;> dsimp only at heq h05 h50 h20 h30 h40 ⊢ <;>
                first
                | (norm_num; done)
                | exact False.elim (heq (by decide))
                | exact False.elim (h05 (by decide))
                | exact False.elim (h50 (by decide))
                | exact False.elim (h20 (by decide))
                | exact False.elim (h30 (by decide))
                | exact False.elim (h40 (by decide))

/-- Counterexample to the literal formulation of Theorem 11
(`ALD-Olgica.tex` lines 861–863 and 871–874):
at `n = 5, r = 8`, the literal formula `hatALiteral 5 8` yields an upper bound
`29594948194304 / 22516807874229 < 2 ≤ A_1(5, 17)`, contradicting
`A_1(5, 17) ≤ 2^5 ∑ C(5, l) w_l`. -/
theorem th_weights1_literal_bound_counterexample :
    IsUnit (hatALiteral 5 8) ∧
    ∃ w : Fin (5 + 1) → ℝ,
      hatALiteral 5 8 *ᵥ w = (fun _ ↦ (1 : ℝ)) ∧
      (∀ w', hatALiteral 5 8 *ᵥ w' = (fun _ ↦ (1 : ℝ)) → w' = w) ∧
      (2 ^ 5 : ℝ) * ∑ l : Fin (5 + 1), (Nat.choose 5 l.1 : ℝ) * w l <
        (aldMaxSize 1 5 17 : ℝ) := by
  let w : Fin 6 → ℝ :=
    ![474735714833 / 7505602624743, 39306453943 / 22516807874229,
      -27908292104 / 7505602624743, -5367372313 / 7505602624743,
      -27916520276 / 7505602624743, 721120453508 / 22516807874229]
  have hmul : hatALiteral 5 8 *ᵥ w = fun _ ↦ (1 : ℝ) := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    simp_rw [hatALiteral_5_8_eq]
    fin_cases i <;> simp [w] <;> norm_num
  have hunit := isUnit_hatALiteral 5 8 (by decide)
  have huniq : ∀ w' : Fin 6 → ℝ, hatALiteral 5 8 *ᵥ w' = (fun _ ↦ (1 : ℝ)) → w' = w := by
    intro w' hw'
    have hdet := (hatALiteral 5 8).isUnit_iff_isUnit_det.mp hunit
    calc w' = (hatALiteral 5 8)⁻¹ *ᵥ (hatALiteral 5 8 *ᵥ w') := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (hatALiteral 5 8)⁻¹ *ᵥ (hatALiteral 5 8 *ᵥ w) := by rw [hw', hmul]
      _ = w := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hch (l : Fin 6) : Nat.choose 5 l.1 = (![1, 5, 10, 10, 5, 1] : Fin 6 → ℕ) l := by
    fin_cases l <;> decide
  have hbound : (2 ^ 5 : ℝ) * ∑ l : Fin 6, (Nat.choose 5 l.1 : ℝ) * w l < 2 := by
    simp_rw [hch]
    rw [Fin.sum_univ_six]
    simp [w]
    norm_num
  have hmax : (2 : ℝ) ≤ (aldMaxSize 1 5 17 : ℝ) := by
    exact_mod_cast two_le_aldMaxSize_of_le_four_mul (lam := 1) (n := 5) (d := 17)
      (by decide) (by decide)
  exact ⟨hunit, w, hmul, huniq, hbound.trans_le hmax⟩

/-- Sharp repaired matrix `hatA(n, r)` (`ALD-Olgica.tex` lines 861–863 and 881): off-diagonal
entries `(i, j)` are capped by `(K(n, r, j, j) - 1) / r` using the column diagonal `j`. -/
noncomputable def hatA (n r : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (kaykobadCount n r i.1 i.1 : ℝ)
    else min (kaykobadCount n r i.1 j.1 : ℝ)
      (((kaykobadCount n r j.1 j.1 : ℝ) - 1) / (r : ℝ))

theorem hatA_def (n r : ℕ) :
    hatA n r = Matrix.of fun i j ↦
      if i = j then (kaykobadCount n r i.1 i.1 : ℝ)
      else min (kaykobadCount n r i.1 j.1 : ℝ)
        (((kaykobadCount n r j.1 j.1 : ℝ) - 1) / (r : ℝ)) := by rfl

@[simp]
theorem hatA_apply (n r : ℕ) (i j : Fin (n + 1)) :
    hatA n r i j =
      if i = j then (kaykobadCount n r i.1 i.1 : ℝ)
      else min (kaykobadCount n r i.1 j.1 : ℝ)
        (((kaykobadCount n r j.1 j.1 : ℝ) - 1) / (r : ℝ)) := by rfl

theorem hatA_nonneg (n r : ℕ) (i j : Fin (n + 1)) : 0 ≤ hatA n r i j := by
  rw [hatA_apply]
  split_ifs
  · positivity
  · have hd : (1 : ℝ) ≤ (kaykobadCount n r j.1 j.1 : ℝ) := by
      exact_mod_cast kaykobadCount_diag_pos n r j.1
    exact le_min (Nat.cast_nonneg _) (div_nonneg (by linarith) (Nat.cast_nonneg r))

theorem hatA_diag_pos (n r : ℕ) (i : Fin (n + 1)) : 0 < hatA n r i i := by
  rw [hatA_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hd : 1 ≤ kaykobadCount n r i.1 i.1 := kaykobadCount_diag_pos n r i.1
  exact_mod_cast Nat.succ_le_iff.mp hd

theorem hatA_le_kaykobadCount (n r : ℕ) (i j : Fin (n + 1)) :
    hatA n r i j ≤ (kaykobadCount n r i.1 j.1 : ℝ) := by
  rw [hatA_apply]
  split_ifs with h
  · subst h; exact le_rfl
  · exact min_le_left _ _

theorem hatA_le_aldOrbitMatrix_transpose (n r : ℕ) (i j : Fin (n + 1)) :
    hatA n r i j ≤
      (aldOrbitMatrix n r 1 (aldSymmGroup n))ᵀ
        ((aldSymmOrbitEquiv n).symm i) ((aldSymmOrbitEquiv n).symm j) := by
  rw [aldOrbitMatrix_transpose_eq_kaykobadCount]
  exact hatA_le_kaykobadCount n r i j

theorem hatA_kaykobad_cond (n r : ℕ) (hr : 1 ≤ r) (i : Fin (n + 1)) :
    (∑ j ∈ Finset.univ.erase i, hatA n r i j * ((1 : ℝ) / hatA n r j j)) < 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let S := (Finset.univ.erase i).filter fun j : Fin (n + 1) ↦
    2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, hatA n r i j * ((1 : ℝ) / hatA n r j j) =
      ∑ j ∈ S, hatA n r i j * ((1 : ℝ) / hatA n r j j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
      (fun j ↦ 2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r)]
    have hz : ∑ j ∈ (Finset.univ.erase i).filter
        (fun j : Fin (n + 1) ↦ ¬ 2 * ((i.1 - j.1) + (j.1 - i.1)) ≤ r),
        hatA n r i j * ((1 : ℝ) / hatA n r j j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter, Finset.mem_erase, not_le] at hj
      have hk0 := kaykobadCount_eq_zero_of_lt (n := n) hj.2
      have hd : (1 : ℝ) ≤ (kaykobadCount n r j.1 j.1 : ℝ) := by
        exact_mod_cast kaykobadCount_diag_pos n r j.1
      rw [hatA_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj.1.1, hk0, Nat.cast_zero,
        min_eq_left (div_nonneg (by linarith) hr_pos.le), zero_mul]
    rw [hz, add_zero]
  rw [hsum_eq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    exact zero_lt_one
  · have hterm_lt : ∀ j ∈ S, hatA n r i j * ((1 : ℝ) / hatA n r j j) < 1 / (r : ℝ) := by
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1.symm
      have hj_pos : 0 < hatA n r j j := hatA_diag_pos n r j
      have hle_num : hatA n r i j ≤ (hatA n r j j - 1) / (r : ℝ) := by
        rw [hatA_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          hatA_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact min_le_right _ _
      calc hatA n r i j * ((1 : ℝ) / hatA n r j j)
          ≤ ((hatA n r j j - 1) / (r : ℝ)) * ((1 : ℝ) / hatA n r j j) :=
            mul_le_mul_of_nonneg_right hle_num (by positivity)
        _ = (1 - 1 / hatA n r j j) / (r : ℝ) := by
            field_simp [hj_pos.ne', hr_pos.ne']
        _ < 1 / (r : ℝ) := by
            refine div_lt_div_of_pos_right ?_ hr_pos
            have hinv_pos : 0 < 1 / hatA n r j j := one_div_pos.mpr hj_pos
            linarith
    calc ∑ j ∈ S, hatA n r i j * ((1 : ℝ) / hatA n r j j)
        < ∑ _ ∈ S, (1 / (r : ℝ)) := Finset.sum_lt_sum_of_nonempty hS hterm_lt
      _ = (S.card : ℝ) * (1 / (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (1 / (r : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_erase_filter_two_mul_dist_le n r i
      _ = 1 := by field_simp [hr_pos.ne']

theorem isUnit_hatA (n r : ℕ) (hr : 1 ≤ r) : IsUnit (hatA n r) :=
  (lemma_positive_kaykobad (hatA n r) (fun _ ↦ 1) (hatA_nonneg n r)
    (fun i ↦ (hatA_diag_pos n r i).ne') (fun _ ↦ zero_lt_one)
    (fun i ↦ by simpa only [one_div] using hatA_kaykobad_cond n r hr i)).1

theorem hatA_weight_nonneg (n r : ℕ) (hr : 1 ≤ r) (l : Fin (n + 1)) :
    0 ≤ ((hatA n r)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) l :=
  (lemma_positive_kaykobad (hatA n r) (fun _ ↦ 1) (hatA_nonneg n r)
    (fun i ↦ (hatA_diag_pos n r i).ne') (fun _ ↦ zero_lt_one)
    (fun i ↦ by simpa only [one_div] using hatA_kaykobad_cond n r hr i)).2 l

theorem hatA_weight_feasible (n r : ℕ) (hr : 1 ≤ r)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    1 ≤ ∑ y ∈ aldBall n r 1 x,
      ((hatA n r)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)))
        ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ := by
  let w : Fin (n + 1) → ℝ := (hatA n r)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))
  have hw0 : ∀ l, 0 ≤ w l := hatA_weight_nonneg n r hr
  have hunit := isUnit_hatA n r hr
  have hmul : hatA n r *ᵥ w = fun _ ↦ (1 : ℝ) := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (hatA n r) ((hatA n r).isUnit_iff_isUnit_det.mp hunit),
      Matrix.one_mulVec]
  let i : Fin (n + 1) := ⟨hammingDist x.1 x.2, Nat.lt_succ_of_le (hammingDist_pair_le x)⟩
  calc (1 : ℝ) = (hatA n r *ᵥ w) i := (congrFun hmul i).symm
    _ = ∑ j : Fin (n + 1), hatA n r i j * w j := by rw [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : Fin (n + 1), (kaykobadCount n r i.1 j.1 : ℝ) * w j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hatA_le_kaykobadCount n r i j)
          (hw0 j)
    _ = ∑ y ∈ aldBall n r 1 x,
          w ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩ :=
        kaykobadCount_mulVec_eq n r w x

/-- Repaired Theorem 11 (`ALD-Olgica.tex` lines 871–888): for all `n : ℕ` and
`1 ≤ r`, `w := (hatA n r)⁻¹ *ᵥ 1` is nonnegative, feasible for the symmetry LP, and yields the
upper bound `A_1(n, 2r + 1) ≤ 2 ^ n * ∑ l, C(n, l) * w_l`. -/
theorem th_weights1_repaired (n r : ℕ) (hr : 1 ≤ r) :
    (∀ l, 0 ≤ ((hatA n r)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) l) ∧
    (∀ x : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      1 ≤ ∑ y ∈ aldBall n r 1 x,
        ((hatA n r)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)))
          ⟨hammingDist y.1 y.2, Nat.lt_succ_of_le (hammingDist_pair_le y)⟩) ∧
    (aldMaxSize 1 n (2 * r + 1) : ℝ) ≤
      (2 ^ n : ℝ) * ∑ l : Fin (n + 1),
        (n.choose l.1 : ℝ) * ((hatA n r)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ))) l :=
  ⟨hatA_weight_nonneg n r hr, hatA_weight_feasible n r hr,
    eq_constraint_bound (hatA_weight_nonneg n r hr) (hatA_weight_feasible n r hr)⟩

end TheoremWeights1

end Papers.arxiv_1506_00740
