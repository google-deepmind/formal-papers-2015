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

public import PaperLib.InformationTheory.Coding.LeeMetric.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymmetric Lee Distance: Metric, Gray Map, Codes, Balls, and Subsequences

This module formalizes the core Section 2 definitions and metric/coding properties
of Gabrys–Kiah–Milenkovic (`arXiv:1506.00740v5`), together with the pair support and subsequence
helpers used across the paper's code constructions:

1. **Indicators and the Asymmetric Lee Distance (`aldCoord`, `aldDist`)**: exact algebraic
   definition via equality indicators `ind2`, `indN`, `ind4`, Class 1/2/3 error counts, metric
   axioms, and `aldDist lam x y = lam * I + (1 + lam) * K + 2 * (1 + lam) * J` (Eq. (1)).
2. **Gray map and Lee/Hamming comparisons (`zMapSym`, `zMap`)**: relation to `ZMod 4` Lee
   distance (Eqs. (2)–(3)), Gray-map Hamming equality, and bounds `d_λ ≥ (λ / 2) d_L` and
   `d_λ ≥ (λ / 2) d_H`.
3. **Balls, spheres, indistinguishability, and optimal code size (`aldBall`, `aldSphere`,
   `IsALDCode`, `aldMinDist`, `aldMaxSize`)**: basic API and attainment of `A_λ(n, d)` (Eq. (4)).
4. **Support and subsequence helpers (`suppPair`, `restrictPair`, `subseqPair`)**.

## Main declarations

* `Papers.arxiv_1506_00740.ind2`, `Papers.arxiv_1506_00740.indN`,
  `Papers.arxiv_1506_00740.ind4`.
* `Papers.arxiv_1506_00740.aldCoord`, `Papers.arxiv_1506_00740.aldDist`,
  `Papers.arxiv_1506_00740.aldDist_triangle`,
  `Papers.arxiv_1506_00740.aldDist_eq_class_counts`.
* `Papers.arxiv_1506_00740.zMapSym`, `Papers.arxiv_1506_00740.zMap`,
  `Papers.arxiv_1506_00740.aldDist_eq_leeDist_sub`,
  `Papers.arxiv_1506_00740.leeDist_zMap_eq_hammingDist`.
* `Papers.arxiv_1506_00740.aldBall`, `Papers.arxiv_1506_00740.aldSphere`,
  `Papers.arxiv_1506_00740.IsALDCode`, `Papers.arxiv_1506_00740.aldMinDist`,
  `Papers.arxiv_1506_00740.aldMaxSize`.
* `Papers.arxiv_1506_00740.suppPair`, `Papers.arxiv_1506_00740.restrictPair`,
  `Papers.arxiv_1506_00740.subseqPair`.

## Source correspondence

* `ALD-Olgica.tex` lines 438–534 (Section 2) and 1214–1215 (Section 6):
  - Eq. (1) (lines 458–464): `aldDist`, `aldDist_cast_int_eq_metric`, metric axioms (line 473).
  - Eqs. (2)–(3) (lines 478–489): `zMap`, `aldDist_eq_leeDist_sub`, `aldDist_le_mul_leeDist`.
  - Lines 512–519: `lam_mul_leeDist_le_two_mul_aldDist`, `leeDist_zMap_eq_hammingDist`,
    `lam_mul_hammingDist_le_two_mul_aldDist`.
  - Eq. (4) (lines 528–534): `IsALDDistinguishable`, `aldBall`, `aldMaxSize`.
  - Lines 1214–1215: `suppPair`, `restrictPair`, `subseqPair`.
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators
open InformationTheory.Coding

section Indicators

/-- Binary equality indicator: `1` if `a = b`, and `0` otherwise. -/
def ind2 (a b : ZMod 2) : ℕ :=
  if a = b then 1 else 0

theorem ind2_def (a b : ZMod 2) : ind2 a b = if a = b then 1 else 0 := by rfl

@[simp]
theorem ind2_self (a : ZMod 2) : ind2 a a = 1 := by
  simp [ind2_def]

@[simp]
theorem ind2_eq_one_iff {a b : ZMod 2} : ind2 a b = 1 ↔ a = b := by
  simp only [ind2_def]
  split_ifs <;> simp_all

@[simp]
theorem ind2_eq_zero_iff {a b : ZMod 2} : ind2 a b = 0 ↔ a ≠ b := by
  simp only [ind2_def]
  split_ifs <;> simp_all

theorem ind2_comm (a b : ZMod 2) : ind2 a b = ind2 b a := by
  simp only [ind2_def, eq_comm]

theorem ind2_le_one (a b : ZMod 2) : ind2 a b ≤ 1 := by
  simp only [ind2_def]
  split_ifs <;> omega

/-- Multivariate equality indicator: `1` if all `m` entries of `v` agree, and `0` otherwise. -/
def indN {m : ℕ} (v : Fin m → ZMod 2) : ℕ :=
  if ∀ i j : Fin m, v i = v j then 1 else 0

theorem indN_def {m : ℕ} (v : Fin m → ZMod 2) :
    indN v = if ∀ i j : Fin m, v i = v j then 1 else 0 := by rfl

@[simp]
theorem indN_eq_one_iff {m : ℕ} {v : Fin m → ZMod 2} :
    indN v = 1 ↔ ∀ i j : Fin m, v i = v j := by
  rw [indN_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ False.elim h0, fun h' ↦ absurd h' h⟩

@[simp]
theorem indN_eq_zero_iff {m : ℕ} {v : Fin m → ZMod 2} :
    indN v = 0 ↔ ∃ i j : Fin m, v i ≠ v j := by
  rw [indN_def]
  split_ifs with h
  · exact ⟨fun h1 ↦ False.elim h1, fun ⟨i, j, hij⟩ ↦ absurd (h i j) hij⟩
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    by_contra h'
    apply h
    intro i j
    by_contra hij
    exact h' ⟨i, j, hij⟩

/-- Four-argument equality indicator `𝟙(a, b, c, d)` implemented via `indN`. -/
def ind4 (a b c d : ZMod 2) : ℕ :=
  indN ![a, b, c, d]

theorem ind4_def (a b c d : ZMod 2) : ind4 a b c d = indN ![a, b, c, d] := by rfl

@[simp]
theorem ind4_eq_ite (a b c d : ZMod 2) :
    ind4 a b c d = if a = b ∧ b = c ∧ c = d then 1 else 0 := by
  rw [ind4_def, indN_def]
  congr 1
  refine propext ⟨fun h ↦ ⟨h 0 1, h 1 2, h 2 3⟩, fun ⟨hab, hbc, hcd⟩ i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

end Indicators

section Metric

/-- Single-coordinate asymmetric Lee distance between two bit pairs `(a, b)` and `(c, d)`
with asymmetry parameter `lam` (`λ`). -/
def aldCoord (lam : ℕ) (x y : ZMod 2 × ZMod 2) : ℕ :=
  (1 + lam) * (ind2 x.1 x.2 + ind2 y.1 y.2) + lam * ind4 x.1 (1 + x.2) (1 + y.1) y.2 -
    2 * (1 + lam) * ind4 x.1 x.2 y.1 y.2

theorem aldCoord_def (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    aldCoord lam x y =
      (1 + lam) * (ind2 x.1 x.2 + ind2 y.1 y.2) + lam * ind4 x.1 (1 + x.2) (1 + y.1) y.2 -
        2 * (1 + lam) * ind4 x.1 x.2 y.1 y.2 := by rfl

private lemma aldCoord_decomp_aux (x y : ZMod 2 × ZMod 2) :
    ind2 x.1 x.2 + ind2 y.1 y.2 = 2 * ind4 x.1 x.2 y.1 y.2 +
      (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) ∧
    ind2 x.1 x.2 + ind2 y.1 y.2 + ind4 x.1 (1 + x.2) (1 + y.1) y.2 =
      2 * ind4 x.1 x.2 y.1 y.2 +
        (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
          else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) := by
  revert x y; decide

private lemma aldCoord_add_cancel (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    (1 + lam) * (ind2 x.1 x.2 + ind2 y.1 y.2) + lam * ind4 x.1 (1 + x.2) (1 + y.1) y.2 =
      2 * (1 + lam) * ind4 x.1 x.2 y.1 y.2 +
        (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then lam
          else if x.1 = x.2 ∧ y.1 = y.2 then 2 * (1 + lam) else 1 + lam) := by
  obtain ⟨h0, h1⟩ := aldCoord_decomp_aux x y
  calc (1 + lam) * (ind2 x.1 x.2 + ind2 y.1 y.2) + lam * ind4 x.1 (1 + x.2) (1 + y.1) y.2
      = (ind2 x.1 x.2 + ind2 y.1 y.2) +
          lam * (ind2 x.1 x.2 + ind2 y.1 y.2 + ind4 x.1 (1 + x.2) (1 + y.1) y.2) := by ring
    _ = (2 * ind4 x.1 x.2 y.1 y.2 +
          if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
            else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) +
          lam * (2 * ind4 x.1 x.2 y.1 y.2 +
            if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
              else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) := by rw [h1, h0]
    _ = 2 * (1 + lam) * ind4 x.1 x.2 y.1 y.2 +
          (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then lam
            else if x.1 = x.2 ∧ y.1 = y.2 then 2 * (1 + lam) else 1 + lam) := by
        split_ifs <;> ring

/-- Explicit four-case evaluation of `aldCoord` (diagonal, Class 1, Class 3, Class 2). -/
theorem aldCoord_eq_ite (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    aldCoord lam x y =
      if x = y then 0
      else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then lam
      else if x.1 = x.2 ∧ y.1 = y.2 then 2 * (1 + lam)
      else 1 + lam := by
  rw [aldCoord_def, aldCoord_add_cancel, Nat.add_sub_cancel_left]

/-- Integer-valued Eq. (1) expression for `aldCoord` agrees with `aldCoord`. -/
theorem aldCoord_cast_int (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    (aldCoord lam x y : ℤ) =
      (1 + lam : ℤ) * (ind2 x.1 x.2 + ind2 y.1 y.2 : ℤ) +
        (lam : ℤ) * (ind4 x.1 (1 + x.2) (1 + y.1) y.2 : ℤ) -
        2 * (1 + lam : ℤ) * (ind4 x.1 x.2 y.1 y.2 : ℤ) := by
  have h : aldCoord lam x y + 2 * (1 + lam) * ind4 x.1 x.2 y.1 y.2 =
      (1 + lam) * (ind2 x.1 x.2 + ind2 y.1 y.2) + lam * ind4 x.1 (1 + x.2) (1 + y.1) y.2 := by
    rw [aldCoord_eq_ite, add_comm _ (2 * (1 + lam) * ind4 x.1 x.2 y.1 y.2),
      ← aldCoord_add_cancel]
  have hz := congrArg (Nat.cast (R := ℤ)) h
  push_cast at hz
  linarith

@[simp]
theorem aldCoord_self (lam : ℕ) (x : ZMod 2 × ZMod 2) : aldCoord lam x x = 0 := by
  simp [aldCoord_eq_ite]

theorem aldCoord_comm (lam : ℕ) (x y : ZMod 2 × ZMod 2) : aldCoord lam x y = aldCoord lam y x := by
  rw [aldCoord_eq_ite, aldCoord_eq_ite]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, and_comm]

theorem aldCoord_eq_zero_iff {lam : ℕ} (hlam : 0 < lam) {x y : ZMod 2 × ZMod 2} :
    aldCoord lam x y = 0 ↔ x = y := by
  rw [aldCoord_eq_ite]
  split_ifs <;> simp_all
  omega

theorem aldCoord_triangle (lam : ℕ) (x y z : ZMod 2 × ZMod 2) :
    aldCoord lam x z ≤ aldCoord lam x y + aldCoord lam y z := by
  by_cases hxz : x = z
  · subst hxz; simp
  · by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hyz : y = z
      · subst hyz; simp
      · have hpos : ∀ u v : ZMod 2 × ZMod 2, u ≠ v → lam ≤ aldCoord lam u v := by
          intro u v huv
          rw [aldCoord_eq_ite]
          split_ifs
          · contradiction
          all_goals omega
        rw [aldCoord_eq_ite]
        simp only [hxz, ↓reduceIte]
        split_ifs with h1 h2
        · exact (hpos x y hxy).trans (Nat.le_add_right _ _)
        · have hy_diag : y.1 ≠ y.2 := by
            by_contra hy_eq
            have zmod2_dichotomy : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            have hdiag : ∀ u : ZMod 2 × ZMod 2, u.1 = u.2 → u = (0, 0) ∨ u = (1, 1) := by
              intro u hu
              rcases zmod2_dichotomy u.1 with h | h
              · left; exact Prod.ext h (hu.symm.trans h)
              · right; exact Prod.ext h (hu.symm.trans h)
            rcases hdiag x h2.1 with rfl | rfl <;> rcases hdiag y hy_eq with rfl | rfl <;>
              rcases hdiag z h2.2 with rfl | rfl <;> contradiction
          have hxy_val : aldCoord lam x y = 1 + lam := by
            rw [aldCoord_eq_ite]
            simp [hxy, h2.1, hy_diag]
          have hyz_val : aldCoord lam y z = 1 + lam := by
            rw [aldCoord_eq_ite]
            simp [hyz, hy_diag, h2.2]
          omega
        · by_contra hlt
          have hlt1 : aldCoord lam x y < 1 + lam := by omega
          have hlt2 : aldCoord lam y z < 1 + lam := by omega
          rw [aldCoord_eq_ite] at hlt1 hlt2
          simp only [hxy, hyz, ↓reduceIte] at hlt1 hlt2
          split_ifs at hlt1 with hxy1
          · split_ifs at hlt2 with hyz1
            · exact h1 ⟨hxy1.1, hyz1.2⟩
            all_goals omega
          all_goals omega

@[simp]
theorem aldCoord_zero_zero_one_one (lam : ℕ) :
    aldCoord lam (0, 0) (1, 1) = 2 * (1 + lam) := by
  simp [aldCoord_eq_ite]

theorem aldCoord_one_zero_zero_one (lam : ℕ) :
    aldCoord lam (1, 0) (0, 1) = lam := by
  simp [aldCoord_eq_ite]

theorem aldCoord_zero_zero_zero_one (lam : ℕ) :
    aldCoord lam (0, 0) (0, 1) = 1 + lam := by
  simp [aldCoord_eq_ite]

/-- Asymmetric Lee distance `d_λ((a; b), (c; d))` on `𝔽_2^n × 𝔽_2^n`. -/
def aldDist {n : ℕ} (lam : ℕ) (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  ∑ i : Fin n, aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i)

theorem aldDist_def {n : ℕ} (lam : ℕ) (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x y = ∑ i : Fin n, aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i) := by rfl

/-- Exact match with Eq. (1) over `ℤ`. -/
theorem aldDist_cast_int_eq_metric {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldDist lam x y : ℤ) =
      ∑ i : Fin n,
        ((1 + lam : ℤ) * (ind2 (x.1 i) (x.2 i) + ind2 (y.1 i) (y.2 i) : ℤ) +
          (lam : ℤ) * (ind4 (x.1 i) (1 + x.2 i) (1 + y.1 i) (y.2 i) : ℤ) -
          2 * (1 + lam : ℤ) * (ind4 (x.1 i) (x.2 i) (y.1 i) (y.2 i) : ℤ)) := by
  rw [aldDist_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ aldCoord_cast_int lam (x.1 i, x.2 i) (y.1 i, y.2 i)

@[simp]
theorem aldDist_self {n : ℕ} (lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x x = 0 := by
  simp [aldDist_def]

theorem aldDist_comm {n : ℕ} (lam : ℕ) (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x y = aldDist lam y x := by
  rw [aldDist_def, aldDist_def]
  exact Finset.sum_congr rfl fun i _ ↦ aldCoord_comm lam (x.1 i, x.2 i) (y.1 i, y.2 i)

@[simp]
theorem aldDist_eq_zero_iff {n lam : ℕ} (hlam : 0 < lam)
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    aldDist lam x y = 0 ↔ x = y := by
  rw [aldDist_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), fun h ↦ by subst h; simp⟩
  · have hi := (aldCoord_eq_zero_iff hlam).mp (h i (Finset.mem_univ i))
    exact congrArg Prod.fst hi
  · have hi := (aldCoord_eq_zero_iff hlam).mp (h i (Finset.mem_univ i))
    exact congrArg Prod.snd hi

@[simp]
theorem aldDist_pos_iff {n lam : ℕ} (hlam : 0 < lam)
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    0 < aldDist lam x y ↔ x ≠ y := by
  rw [Nat.pos_iff_ne_zero, ne_eq, aldDist_eq_zero_iff hlam]

theorem aldDist_triangle {n : ℕ} (lam : ℕ) (x y z : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x z ≤ aldDist lam x y + aldDist lam y z := by
  rw [aldDist_def, aldDist_def, aldDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    aldCoord_triangle lam (x.1 i, x.2 i) (y.1 i, y.2 i) (z.1 i, z.2 i)

/-- Number of coordinates where `x` and `y` differ by a Class 1 error (`(0;1) ↔ (1;0)`). -/
def class1Count {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x.1 i ≠ x.2 i ∧ y.1 i ≠ y.2 i ∧ x.1 i ≠ y.1 i).card

theorem class1Count_def {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    class1Count x y =
      (Finset.univ.filter fun i : Fin n ↦
        x.1 i ≠ x.2 i ∧ y.1 i ≠ y.2 i ∧ x.1 i ≠ y.1 i).card := by rfl

/-- Number of coordinates where `x` and `y` differ by a Class 3 error (`(0;0) ↔ (1;1)`). -/
def class3Count {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x.1 i = x.2 i ∧ y.1 i = y.2 i ∧ x.1 i ≠ y.1 i).card

theorem class3Count_def {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    class3Count x y =
      (Finset.univ.filter fun i : Fin n ↦
        x.1 i = x.2 i ∧ y.1 i = y.2 i ∧ x.1 i ≠ y.1 i).card := by rfl

/-- Number of coordinates where `x` and `y` differ by a Class 2 error (one pair agrees, one
differs). -/
def class2Count {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    (x.1 i = x.2 i ∧ y.1 i ≠ y.2 i) ∨ (x.1 i ≠ x.2 i ∧ y.1 i = y.2 i)).card

theorem class2Count_def {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    class2Count x y =
      (Finset.univ.filter fun i : Fin n ↦
        (x.1 i = x.2 i ∧ y.1 i ≠ y.2 i) ∨ (x.1 i ≠ x.2 i ∧ y.1 i = y.2 i)).card := by rfl

private lemma class_counts_coord (x y : ZMod 2 × ZMod 2) :
    (if x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ x.1 ≠ y.1 then 1 else 0) +
      (if (x.1 = x.2 ∧ y.1 ≠ y.2) ∨ (x.1 ≠ x.2 ∧ y.1 = y.2) then 1 else 0) +
      (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ y.1 then 1 else 0) =
      if x ≠ y then 1 else 0 := by
  revert x y; decide

theorem class1_add_class2_add_class3 {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    class1Count x y + class2Count x y + class3Count x y =
      (Finset.univ.filter fun i : Fin n ↦ (x.1 i, x.2 i) ≠ (y.1 i, y.2 i)).card := by
  rw [class1Count_def, class2Count_def, class3Count_def]
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ class_counts_coord (x.1 i, x.2 i) (y.1 i, y.2 i)

private lemma aldCoord_class_decide (x y : ZMod 2 × ZMod 2) :
    ((if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) =
      (if (x.1 = x.2 ∧ y.1 ≠ y.2) ∨ (x.1 ≠ x.2 ∧ y.1 = y.2) then 1 else 0) +
        2 * (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ y.1 then 1 else 0)) ∧
    ((if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) =
      (if x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ x.1 ≠ y.1 then 1 else 0) +
        (if (x.1 = x.2 ∧ y.1 ≠ y.2) ∨ (x.1 ≠ x.2 ∧ y.1 = y.2) then 1 else 0) +
        2 * (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ y.1 then 1 else 0)) := by
  revert x y; decide

private lemma aldCoord_eq_class_coord (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    aldCoord lam x y =
      lam * (if x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ x.1 ≠ y.1 then 1 else 0) +
        (1 + lam) * (if (x.1 = x.2 ∧ y.1 ≠ y.2) ∨ (x.1 ≠ x.2 ∧ y.1 = y.2) then 1 else 0) +
        2 * (1 + lam) * (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ y.1 then 1 else 0) := by
  obtain ⟨h0, h1⟩ := aldCoord_class_decide x y
  have hid : aldCoord lam x y =
      (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) +
      lam * (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) := by
    rw [aldCoord_eq_ite]; split_ifs <;> ring
  rw [hid, h0, h1]
  ring

/-- Exact decomposition of `aldDist` by Class 1, Class 2, and Class 3 error counts. -/
theorem aldDist_eq_class_counts {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x y =
      lam * class1Count x y + (1 + lam) * class2Count x y + 2 * (1 + lam) * class3Count x y := by
  rw [aldDist_def, class1Count_def, class2Count_def, class3Count_def]
  simp only [Finset.card_filter, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ aldCoord_eq_class_coord lam (x.1 i, x.2 i) (y.1 i, y.2 i)

end Metric

section LeeAndHamming

/-- Gray-type mapping `𝒵 : 𝔽_2^2 → ℤ_4`: `(0;0) ↦ 1`, `(1;0) ↦ 0`, `(0;1) ↦ 2`, `(1;1) ↦ 3`. -/
def zMapSym (x : ZMod 2 × ZMod 2) : ZMod 4 :=
  if x.1 = 0 then (if x.2 = 0 then 1 else 2) else (if x.2 = 0 then 0 else 3)

theorem zMapSym_def (x : ZMod 2 × ZMod 2) :
    zMapSym x =
      if x.1 = 0 then (if x.2 = 0 then 1 else 2) else (if x.2 = 0 then 0 else 3) := by rfl

@[simp] theorem zMapSym_zero_zero : zMapSym (0, 0) = 1 := by rfl
@[simp] theorem zMapSym_one_zero : zMapSym (1, 0) = 0 := by decide
@[simp] theorem zMapSym_zero_one : zMapSym (0, 1) = 2 := by decide
@[simp] theorem zMapSym_one_one : zMapSym (1, 1) = 3 := by decide

theorem zMapSym_bijective : Function.Bijective zMapSym := by
  have hinj : ∀ x y : ZMod 2 × ZMod 2, zMapSym x = zMapSym y → x = y := by decide
  have hsurj : ∀ z : ZMod 4, ∃ x : ZMod 2 × ZMod 2, zMapSym x = z := by decide
  exact ⟨fun x y h ↦ hinj x y h, hsurj⟩

/-- Coordinatewise map `𝒵 : 𝔽_2^n × 𝔽_2^n → ℤ_4^n`. -/
def zMap {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → ZMod 4 :=
  fun i ↦ zMapSym (x.1 i, x.2 i)

theorem zMap_def {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    zMap x = fun i ↦ zMapSym (x.1 i, x.2 i) := by rfl

@[simp]
theorem zMap_apply {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    zMap x i = zMapSym (x.1 i, x.2 i) := by rfl

private lemma leeWeight_zMapSym_aux (x y : ZMod 2 × ZMod 2) :
    (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) +
      (if ({zMapSym x, zMapSym y} : Finset (ZMod 4)) = {0, 2} then 2 else 0) =
      ZMod.leeWeight (zMapSym x - zMapSym y) ∧
    (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) +
      (if ({zMapSym x, zMapSym y} : Finset (ZMod 4)) = {0, 2} then 1 else 0) =
      ZMod.leeWeight (zMapSym x - zMapSym y) := by
  simp only [ZMod.leeWeight_def]
  revert x y; decide

/-- Single-coordinate exact relation between `aldCoord` and `ZMod.leeWeight` (Eqs. (2)–(3)). -/
theorem aldCoord_eq_leeWeight_sub (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    aldCoord lam x y +
      (if ({zMapSym x, zMapSym y} : Finset (ZMod 4)) = {0, 2} then 2 + lam else 0) =
      (1 + lam) * ZMod.leeWeight (zMapSym x - zMapSym y) := by
  obtain ⟨h0, h1⟩ := leeWeight_zMapSym_aux x y
  have hid : aldCoord lam x y =
      (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) +
      lam * (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) := by
    rw [aldCoord_eq_ite]; split_ifs <;> ring
  rw [hid]
  by_cases hs : ({zMapSym x, zMapSym y} : Finset (ZMod 4)) = {0, 2}
  · simp only [hs, ↓reduceIte] at h0 h1 ⊢
    calc _ = ((if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
            else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) + 2) +
          lam * ((if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
            else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) + 1) := by ring
      _ = ZMod.leeWeight (zMapSym x - zMapSym y) +
            lam * ZMod.leeWeight (zMapSym x - zMapSym y) := by rw [h0, h1]
      _ = (1 + lam) * ZMod.leeWeight (zMapSym x - zMapSym y) := by ring
  · simp only [hs, ↓reduceIte] at h0 h1 ⊢
    calc _ = ((if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 0
            else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) + 0) +
          lam * ((if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
            else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) + 0) := by ring
      _ = ZMod.leeWeight (zMapSym x - zMapSym y) +
            lam * ZMod.leeWeight (zMapSym x - zMapSym y) := by rw [h0, h1]
      _ = (1 + lam) * ZMod.leeWeight (zMapSym x - zMapSym y) := by ring

/-- Exact Eq. (3) identity over `ℕ` (without subtraction underflow). -/
theorem aldDist_add_correction_eq_leeDist {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x y +
      (2 + lam) *
        (Finset.univ.filter fun i : Fin n ↦
          ({zMap x i, zMap y i} : Finset (ZMod 4)) = {0, 2}).card =
      (1 + lam) * leeDist (zMap x) (zMap y) := by
  rw [aldDist_def, leeDist_def, leeNorm_def, Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := aldCoord_eq_leeWeight_sub lam (x.1 i, x.2 i) (y.1 i, y.2 i)
  simp only [zMap_apply, Pi.sub_apply]
  split_ifs with hs
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hs hc] at h
    rw [mul_one]
    exact h
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hs] at h
    rw [mul_zero, add_zero]
    exact h

/-- Exact Eq. (3) identity over `ℤ`. -/
theorem aldDist_eq_leeDist_sub {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldDist lam x y : ℤ) =
      (1 + lam : ℤ) * (leeDist (zMap x) (zMap y) : ℤ) -
        (2 + lam : ℤ) *
          ((Finset.univ.filter fun i : Fin n ↦
            ({zMap x i, zMap y i} : Finset (ZMod 4)) = {0, 2}).card : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (aldDist_add_correction_eq_leeDist lam x y)
  push_cast at h
  linarith

/-- Upper bound of `aldDist` by `(1 + λ) d_L` (Eq. (3)). -/
theorem aldDist_le_mul_leeDist {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x y ≤ (1 + lam) * leeDist (zMap x) (zMap y) := by
  have h := aldDist_add_correction_eq_leeDist lam x y
  omega

private lemma leeWeight_zMapSym_le_two_mul (x y : ZMod 2 × ZMod 2) :
    ZMod.leeWeight (zMapSym x - zMapSym y) ≤
      2 * (if x = y then 0 else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then 1
        else if x.1 = x.2 ∧ y.1 = y.2 then 2 else 1) := by
  simp only [ZMod.leeWeight_def]
  revert x y; decide

/-- Lower bound `2 * d_λ ≥ λ * d_L` (avoiding integer division). -/
theorem lam_mul_leeDist_le_two_mul_aldDist {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    lam * leeDist (zMap x) (zMap y) ≤ 2 * aldDist lam x y := by
  rw [leeDist_def, leeNorm_def, aldDist_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [zMap_apply, Pi.sub_apply]
  have hle := Nat.mul_le_mul_left lam (leeWeight_zMapSym_le_two_mul (x.1 i, x.2 i) (y.1 i, y.2 i))
  dsimp only at hle
  have hmul : lam * (2 * (if (x.1 i, x.2 i) = (y.1 i, y.2 i) then 0
      else if x.1 i ≠ x.2 i ∧ y.1 i ≠ y.2 i then 1
      else if x.1 i = x.2 i ∧ y.1 i = y.2 i then 2 else 1)) =
      2 * (lam * (if (x.1 i, x.2 i) = (y.1 i, y.2 i) then 0
      else if x.1 i ≠ x.2 i ∧ y.1 i ≠ y.2 i then 1
      else if x.1 i = x.2 i ∧ y.1 i = y.2 i then 2 else 1)) := by ring
  have hge : lam * (if (x.1 i, x.2 i) = (y.1 i, y.2 i) then 0
      else if x.1 i ≠ x.2 i ∧ y.1 i ≠ y.2 i then 1
      else if x.1 i = x.2 i ∧ y.1 i = y.2 i then 2 else 1) ≤
      aldCoord lam (x.1 i, x.2 i) (y.1 i, y.2 i) := by
    rw [aldCoord_eq_ite]
    split_ifs <;> omega
  omega

/-- Lower bound `d_λ ≥ (λ / 2) d_L` over `ℝ`. -/
theorem half_lam_mul_leeDist_le_aldDist {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ((lam : ℝ) / 2) * (leeDist (zMap x) (zMap y) : ℝ) ≤ (aldDist lam x y : ℝ) := by
  have h := lam_mul_leeDist_le_two_mul_aldDist lam x y
  have hR : (lam : ℝ) * (leeDist (zMap x) (zMap y) : ℝ) ≤ 2 * (aldDist lam x y : ℝ) := by
    exact_mod_cast h
  linarith

private lemma leeWeight_zMapSym_eq_hamming (x y : ZMod 2 × ZMod 2) :
    ZMod.leeWeight (zMapSym x - zMapSym y) =
      (if x.1 ≠ y.1 then 1 else 0) + (if x.2 ≠ y.2 then 1 else 0) := by
  simp only [ZMod.leeWeight_def]
  revert x y; decide

/-- Gray-map property: Lee distance under `zMap` equals Hamming distance on `𝔽_2^n × 𝔽_2^n`. -/
theorem leeDist_zMap_eq_hammingDist {n : ℕ} (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    leeDist (zMap x) (zMap y) = hammingDist x.1 y.1 + hammingDist x.2 y.2 := by
  rw [leeDist_def, leeNorm_def, hammingDist, hammingDist, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [zMap_apply, Pi.sub_apply] using
    leeWeight_zMapSym_eq_hamming (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- Lower bound `2 * d_λ ≥ λ * d_H` (avoiding integer division). -/
theorem lam_mul_hammingDist_le_two_mul_aldDist {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    lam * (hammingDist x.1 y.1 + hammingDist x.2 y.2) ≤ 2 * aldDist lam x y := by
  rw [← leeDist_zMap_eq_hammingDist]
  exact lam_mul_leeDist_le_two_mul_aldDist lam x y

/-- Lower bound `d_λ ≥ (λ / 2) d_H` over `ℝ`. -/
theorem half_lam_mul_hammingDist_le_aldDist {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ((lam : ℝ) / 2) * ((hammingDist x.1 y.1 + hammingDist x.2 y.2 : ℕ) : ℝ) ≤
      (aldDist lam x y : ℝ) := by
  rw [← leeDist_zMap_eq_hammingDist]
  exact half_lam_mul_leeDist_le_aldDist lam x y

end LeeAndHamming

section CodesAndBalls

/-- Two pairs are `(d, λ)`-distinguishable if their ALD is at least `d`. -/
def IsALDDistinguishable {n : ℕ} (lam d : ℕ) (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  d ≤ aldDist lam x y

theorem isALDDistinguishable_def {n : ℕ} (lam d : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    IsALDDistinguishable lam d x y ↔ d ≤ aldDist lam x y := by rfl

@[simp]
theorem isALDDistinguishable_iff {n : ℕ} {lam d : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    IsALDDistinguishable lam d x y ↔ d ≤ aldDist lam x y := by rfl

/-- A set `C ⊆ 𝔽_2^n × 𝔽_2^n` is `(d, λ)`-distinguishable if every pair of distinct codewords has
ALD at least `d`. -/
def IsALDCode {n : ℕ} (lam d : ℕ) (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ aldDist lam x y

theorem isALDCode_def {n : ℕ} (lam d : ℕ)
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    IsALDCode lam d C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ aldDist lam x y := by rfl

@[simp]
theorem isALDCode_iff {n : ℕ} {lam d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} :
    IsALDCode lam d C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ aldDist lam x y := by rfl

/-- Minimum ALD of a finite code (`0` if subsingleton). -/
noncomputable def aldMinDist {n : ℕ} (lam : ℕ)
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : ℕ :=
  sInf { d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ aldDist lam x y = d }

theorem aldMinDist_def {n : ℕ} (lam : ℕ) (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    aldMinDist lam C = sInf { d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ aldDist lam x y = d } := by rfl

theorem le_aldMinDist_iff {n lam : ℕ} {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : (C : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))).Nontrivial) {d : ℕ} :
    d ≤ aldMinDist lam C ↔ IsALDCode lam d C := by
  rw [aldMinDist_def, isALDCode_iff]
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  have hx' : x ∈ C := Finset.mem_coe.mp hx
  have hy' : y ∈ C := Finset.mem_coe.mp hy
  have hne : { k : ℕ | ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ aldDist lam a b = k }.Nonempty :=
    ⟨aldDist lam x y, x, hx', y, hy', hxy, rfl⟩
  constructor
  · intro hd a ha b hb hab
    exact hd.trans (Nat.sInf_le ⟨a, ha, b, hb, hab, rfl⟩)
  · intro hC'
    refine le_csInf hne ?_
    rintro k ⟨a, ha, b, hb, hab, rfl⟩
    exact hC' a ha b hb hab

theorem isALDCode_of_le_aldMinDist {n lam d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : (C : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))).Nontrivial)
    (hd : d ≤ aldMinDist lam C) : IsALDCode lam d C :=
  (le_aldMinDist_iff hC).mp hd

/-- The closed ALD ball `ℬ_{(r, λ)}(x)` of radius `r` around `x` (Eq. (4)). -/
def aldBall (n r lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Finset.univ.filter fun y ↦ aldDist lam x y ≤ r

theorem aldBall_def (n r lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldBall n r lam x = Finset.univ.filter fun y ↦ aldDist lam x y ≤ r := by rfl

@[simp]
theorem mem_aldBall {n r lam : ℕ} {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    y ∈ aldBall n r lam x ↔ aldDist lam x y ≤ r := by
  simp [aldBall_def]

theorem self_mem_aldBall (n r lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    x ∈ aldBall n r lam x := by
  simp

theorem aldBall_nonempty (n r lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldBall n r lam x).Nonempty :=
  ⟨x, self_mem_aldBall n r lam x⟩

theorem mem_aldBall_comm {n r lam : ℕ} {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    y ∈ aldBall n r lam x ↔ x ∈ aldBall n r lam y := by
  simp [aldDist_comm]

/-- The ALD sphere `𝐒_λ(n, w, r)` centered at `x` of exact radius `r`. -/
def aldSphere (n r lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Finset.univ.filter fun y ↦ aldDist lam x y = r

theorem aldSphere_def (n r lam : ℕ) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldSphere n r lam x = Finset.univ.filter fun y ↦ aldDist lam x y = r := by rfl

@[simp]
theorem mem_aldSphere {n r lam : ℕ} {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    y ∈ aldSphere n r lam x ↔ aldDist lam x y = r := by
  simp [aldSphere_def]

theorem aldBall_eq_biUnion_aldSphere (n r lam : ℕ)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldBall n r lam x = (Finset.range (r + 1)).biUnion (fun j ↦ aldSphere n j lam x) := by
  ext y
  simp

theorem card_aldBall_eq_sum_card_aldSphere (n r lam : ℕ)
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (aldBall n r lam x).card = ∑ j ∈ Finset.range (r + 1), (aldSphere n j lam x).card := by
  rw [aldBall_eq_biUnion_aldSphere, Finset.card_biUnion]
  intro i _ j _ hij s hsi hsj y hy
  have hi := mem_aldSphere.mp (hsi hy)
  have hj := mem_aldSphere.mp (hsj hy)
  exact absurd (hi.symm.trans hj) hij

/-- Largest size `A_λ(n, d)` of a `(d, λ)`-distinguishable code of length `n`. -/
noncomputable def aldMaxSize (lam n d : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
    IsALDCode lam d C ∧ C.card = k }

theorem aldMaxSize_def (lam n d : ℕ) :
    aldMaxSize lam n d =
      sSup { k : ℕ | ∃ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
        IsALDCode lam d C ∧ C.card = k } := by rfl

private lemma bddAbove_aldCode_card (lam n d : ℕ) :
    BddAbove { k : ℕ | ∃ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      IsALDCode lam d C ∧ C.card = k } := by
  refine ⟨4 ^ n, ?_⟩
  rintro k ⟨C, -, rfl⟩
  calc C.card
      ≤ Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := Finset.card_le_univ C
    _ = 2 ^ n * 2 ^ n := by simp [ZMod.card]
    _ = (2 * 2) ^ n := by rw [← mul_pow]
    _ = 4 ^ n := rfl

theorem card_le_aldMaxSize {lam n d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hC : IsALDCode lam d C) :
    C.card ≤ aldMaxSize lam n d :=
  le_csSup (bddAbove_aldCode_card lam n d) ⟨C, hC, rfl⟩

theorem exists_isALDCode_card_eq_aldMaxSize (lam n d : ℕ) :
    ∃ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      IsALDCode lam d C ∧ C.card = aldMaxSize lam n d := by
  have hne : { k : ℕ | ∃ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      IsALDCode lam d C ∧ C.card = k }.Nonempty :=
    ⟨0, ∅, by simp, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_aldCode_card lam n d)

theorem aldMaxSize_le_iff {lam n d m : ℕ} :
    aldMaxSize lam n d ≤ m ↔
      ∀ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)), IsALDCode lam d C → C.card ≤ m := by
  constructor
  · intro hm C hC
    exact (card_le_aldMaxSize hC).trans hm
  · intro h
    obtain ⟨C, hC, hcard⟩ := exists_isALDCode_card_eq_aldMaxSize lam n d
    exact hcard ▸ h C hC

theorem one_le_aldMaxSize (lam n d : ℕ) : 1 ≤ aldMaxSize lam n d := by
  refine card_le_aldMaxSize (C := {(0, 0)}) ?_
  intro x hx y hy hxy
  simp only [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

theorem two_le_aldMaxSize_of_le_four_mul {lam n d : ℕ}
    (hd : d ≤ 2 * (1 + lam) * n) (hn : 0 < n) :
    2 ≤ aldMaxSize lam n d := by
  have hne : ((0, 0) : (Fin n → ZMod 2) × (Fin n → ZMod 2)) ≠ (1, 1) := by
    intro h
    have hi := congrArg (fun p ↦ p.1 ⟨0, hn⟩) h
    simp at hi
  refine (Finset.card_pair hne).symm.trans_le (card_le_aldMaxSize (C := {(0, 0), (1, 1)}) ?_)
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hd01 : aldDist lam ((0, 0) : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (1, 1) =
      2 * (1 + lam) * n := by
    rw [aldDist_def]
    simp [aldCoord_zero_zero_one_one]
    ring
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hd.trans_eq hd01.symm
  · rw [aldDist_comm]; exact hd.trans_eq hd01.symm
  · exact absurd rfl hxy

end CodesAndBalls

section SupportAndSubsequences

/-- Support `Supp(a; b) = { i | a_i ≠ b_i }` (Section 6, line 1214). -/
def suppPair {n : ℕ} (a b : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i ≠ b i

theorem suppPair_def {n : ℕ} (a b : Fin n → ZMod 2) :
    suppPair a b = Finset.univ.filter fun i ↦ a i ≠ b i := by rfl

@[simp]
theorem mem_suppPair {n : ℕ} {a b : Fin n → ZMod 2} {i : Fin n} :
    i ∈ suppPair a b ↔ a i ≠ b i := by
  simp [suppPair_def]

@[simp]
theorem card_suppPair {n : ℕ} (a b : Fin n → ZMod 2) :
    (suppPair a b).card = hammingDist a b := by rfl

/-- Restriction `(a; b)_𝒰` to a subset of coordinates `𝒰 ⊆ {0, …, n - 1}` in sorted order
(Section 6, line 1215). -/
def restrictPair {n : ℕ} (U : Finset (Fin n)) (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (Fin U.card → ZMod 2) × (Fin U.card → ZMod 2) :=
  (fun j ↦ x.1 (U.orderEmbOfFin rfl j), fun j ↦ x.2 (U.orderEmbOfFin rfl j))

theorem restrictPair_def {n : ℕ} (U : Finset (Fin n))
    (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    restrictPair U x =
      (fun j ↦ x.1 (U.orderEmbOfFin rfl j), fun j ↦ x.2 (U.orderEmbOfFin rfl j)) := by rfl

/-- Subsequence `𝒮(a; b)` obtained by keeping entries of `a` at indices in `Supp(a; b)`
(Section 6, line 1214). -/
def subseqPair {n : ℕ} (a b : Fin n → ZMod 2) : Fin (hammingDist a b) → ZMod 2 :=
  fun j ↦ a ((suppPair a b).orderEmbOfFin (card_suppPair a b) j)

theorem subseqPair_def {n : ℕ} (a b : Fin n → ZMod 2) :
    subseqPair a b = fun j ↦ a ((suppPair a b).orderEmbOfFin (card_suppPair a b) j) := by rfl

@[simp]
theorem subseqPair_apply {n : ℕ} (a b : Fin n → ZMod 2) (j : Fin (hammingDist a b)) :
    subseqPair a b j = a ((suppPair a b).orderEmbOfFin (card_suppPair a b) j) := by rfl

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α}
    (hst : s = t) {m₁ m₂ : ℕ} (hs : s.card = m₁) (ht : t.card = m₂) (hm : m₁ = m₂)
    (j : Fin m₁) :
    t.orderEmbOfFin ht (Fin.cast hm j) = s.orderEmbOfFin hs j := by
  subst hst hm
  rfl

theorem hammingDist_subseqPair_eq_class1Count {n : ℕ} {a b c d : Fin n → ZMod 2}
    (hs : suppPair a b = suppPair c d) :
    hammingDist (subseqPair a b)
      (subseqPair c d ∘ Fin.cast (by rw [← card_suppPair, ← card_suppPair, hs])) =
      class1Count (a, b) (c, d) := by
  have hcard : hammingDist a b = hammingDist c d := by
    rw [← card_suppPair, ← card_suppPair, hs]
  have horder : ∀ j : Fin (hammingDist a b),
      (suppPair c d).orderEmbOfFin (card_suppPair c d) (Fin.cast hcard j) =
        (suppPair a b).orderEmbOfFin (card_suppPair a b) j :=
    fun j ↦ orderEmbOfFin_congr hs (card_suppPair a b) (card_suppPair c d) hcard j
  rw [hammingDist, class1Count_def, Finset.card_filter, Finset.card_filter]
  dsimp only
  have heq : (∑ j : Fin (hammingDist a b),
      if subseqPair a b j ≠ (subseqPair c d ∘ Fin.cast hcard) j then 1 else 0) =
      ∑ j : Fin (hammingDist a b),
        if a ((suppPair a b).orderEmbOfFin (card_suppPair a b) j) ≠
            c ((suppPair a b).orderEmbOfFin (card_suppPair a b) j) then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, subseqPair_apply, horder j]
  rw [heq]
  let e : Fin (hammingDist a b) ≃ { i : Fin n // i ∈ suppPair a b } :=
    ((suppPair a b).orderIsoOfFin (card_suppPair a b)).toEquiv
  have hsum_sub :
      (∑ j : Fin (hammingDist a b),
        if a ((suppPair a b).orderEmbOfFin (card_suppPair a b) j) ≠
            c ((suppPair a b).orderEmbOfFin (card_suppPair a b) j) then 1 else 0) =
      ∑ i : { i : Fin n // i ∈ suppPair a b }, if a i.1 ≠ c i.1 then 1 else 0 := by
    refine Fintype.sum_equiv e _ (fun i ↦ if a i.1 ≠ c i.1 then 1 else 0) ?_
    intro j
    rfl
  have hsub : (∑ i ∈ suppPair a b, if a i ≠ c i then 1 else 0) =
      ∑ i : { i : Fin n // i ∈ suppPair a b }, if a i.1 ≠ c i.1 then 1 else 0 :=
    Finset.sum_subtype (suppPair a b) (fun _ ↦ Iff.rfl) (fun i ↦ if a i ≠ c i then 1 else 0)
  rw [hsum_sub, ← hsub]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ suppPair a b)]
  have hzero : (∑ i ∈ Finset.univ.filter (· ∉ suppPair a b),
      if a i ≠ b i ∧ c i ≠ d i ∧ a i ≠ c i then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter, mem_suppPair, not_not] at hi
    simp [hi.2]
  rw [hzero, add_zero]
  have hs_eq : suppPair a b = Finset.univ.filter (· ∈ suppPair a b) := by
    ext i; simp
  refine Finset.sum_congr hs_eq fun i hi ↦ ?_
  have hi' : i ∈ suppPair a b := (Finset.mem_filter.mp hi).2
  have hi_ab : a i ≠ b i := mem_suppPair.mp hi'
  have hi_cd : c i ≠ d i := mem_suppPair.mp (hs ▸ hi')
  simp [hi_ab, hi_cd]

end SupportAndSubsequences

end Papers.arxiv_1506_00740
