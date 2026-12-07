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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Prod
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions: Frequency Hopping Schemes and Pairwise Periodic Correlation

This module formalizes frequency hopping sequences, `(v, k, m)`-frequency hopping schemes,
`(v, k, m; d)`-codes, periodic pairwise Hamming auto- and cross-correlation measures, and the
distance-correlation relation of Lemma 4.1 (`main.tex:607-615`).

## Main declarations

* `Papers.arxiv_1508_02570.FHSeq`, `Papers.arxiv_1508_02570.IsFHS`,
  `Papers.arxiv_1508_02570.IsFHS.one_le_alphabet_of_pos`,
  `Papers.arxiv_1508_02570.IsFHSCode`: frequency hopping sequences of length `v` over a finite
  frequency library `F` (Definition 2.1, `main.tex:125-129`), `(v, k, m)`-frequency hopping
  schemes (Definition 2.2, `main.tex:133-138`), nonemptiness of the alphabet when `1 ≤ v` and
  `1 ≤ k`, and `(v, k, m; d)`-codes (`main.tex:617-621`).
* `Papers.arxiv_1508_02570.periodicShift`, `Papers.arxiv_1508_02570.periodicShiftEquiv`,
  `Papers.arxiv_1508_02570.periodicHammingCorr`, `Papers.arxiv_1508_02570.periodicAutoCorr`,
  `Papers.arxiv_1508_02570.maxAutoCorr`, `Papers.arxiv_1508_02570.maxCrossCorr`,
  `Papers.arxiv_1508_02570.maxPairCorr`, `Papers.arxiv_1508_02570.maxSetAutoCorr`,
  `Papers.arxiv_1508_02570.maxSetCrossCorr`, `Papers.arxiv_1508_02570.maxSetCorr`: cyclic time
  shifts and periodic pairwise Hamming correlation measures for sequences, pairs, and schemes
  (Section 2.2, Equations (1) and (3), `main.tex:156-212`).
* `Papers.arxiv_1508_02570.hammingDist_eq_length_sub_periodicHammingCorr_zero`,
  `Papers.arxiv_1508_02570.length_sub_maxCrossCorr_le_hammingDist`,
  `Papers.arxiv_1508_02570.length_sub_maxSetCrossCorr_le_hammingMinDist`,
  `Papers.arxiv_1508_02570.counterexample_lemma6_pair_minDist`: Hamming distance and zero-delay
  correlation identity and minimum-distance bounds (Lemma 4.1, `main.tex:607-615`).

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`):
  * Section 2.1 (`main.tex:121-142`): Definition 2.1 (`main.tex:125-129`) and Definition 2.2
    (`main.tex:133-138`).
  * Section 2.2 (`main.tex:152-212`): Equation (1) (`main.tex:157`), `H(X)`, `H(X, Y)`,
    `M(X, Y)` (`main.tex:171-187`), `H_a(S)`, `H_c(S)`, and Equation (3) `H_m(S)`
    (`main.tex:199-212`).
  * Section 4 (`main.tex:601-621`): Lemma 4.1 (`main.tex:607-615`) and `(v, k, m; d)`-code
    notation (`main.tex:617-621`).

## Formalization notes

* Lemma 4.1 (`main.tex:607-615`) states `d_H(X, Y) = v - H_{XY}(0)` and writes
  `d_S = min_{X, Y ∈ S} {d_H(X, Y)} ≥ v - H(X, Y)`. Literally omitting `X ≠ Y` in the minimum
  forces `d_S = 0` and bounding the scheme minimum distance `d_S` by a single pair's `H(X, Y)`
  fails whenever `S` has a closer distinct pair (`counterexample_lemma6_pair_minDist`). The sharp
  pairwise bound `v - maxCrossCorr X Y ≤ hammingDist X Y` and scheme bound
  `v - maxSetCrossCorr S ≤ hammingMinDist S` (for `2 ≤ S.card`) are proved alongside
  `hammingDist_eq_length_sub_periodicHammingCorr_zero`.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1508_02570

/-! ### Preliminaries: Frequency Hopping Sequences, Schemes, and Codes -/

/-- Definition 2.1 (`main.tex:125-129`): a frequency hopping sequence of length `v` over a
frequency library `F`. -/
abbrev FHSeq (v : ℕ) (F : Type*) := Fin v → F

/-- Definition 2.2 (`main.tex:133-138`): predicate asserting that `S` is a `(v, k, m)`-frequency
hopping scheme, i.e., a finite set of `k` frequency hopping sequences of length `v` over a finite
alphabet `F` of cardinality `m`. -/
def IsFHS (v k m : ℕ) {F : Type*} [Fintype F] (S : Finset (Fin v → F)) : Prop :=
  Fintype.card F = m ∧ S.card = k

theorem isFHS_def (v k m : ℕ) {F : Type*} [Fintype F] (S : Finset (Fin v → F)) :
    IsFHS v k m S = (Fintype.card F = m ∧ S.card = k) := by rfl

@[simp]
theorem isFHS_iff {v k m : ℕ} {F : Type*} [Fintype F] {S : Finset (Fin v → F)} :
    IsFHS v k m S ↔ Fintype.card F = m ∧ S.card = k := by rfl

/-- Projection extracting the frequency-library cardinality `Fintype.card F = m` from `IsFHS`. -/
theorem IsFHS.card_alphabet {v k m : ℕ} {F : Type*} [Fintype F] {S : Finset (Fin v → F)}
    (h : IsFHS v k m S) : Fintype.card F = m := h.1

/-- Projection extracting the scheme cardinality `S.card = k` from `IsFHS`. -/
theorem IsFHS.card_eq {v k m : ℕ} {F : Type*} [Fintype F] {S : Finset (Fin v → F)}
    (h : IsFHS v k m S) : S.card = k := h.2

/-- Any `(v, k, m)`-frequency hopping scheme with `1 ≤ v` and `1 ≤ k` has a nonempty frequency
library (`1 ≤ m`). -/
theorem IsFHS.one_le_alphabet_of_pos {v k m : ℕ} {F : Type*} [Fintype F]
    {S : Finset (Fin v → F)} (h : IsFHS v k m S) (hv : 1 ≤ v) (hk : 1 ≤ k) : 1 ≤ m := by
  obtain ⟨X, _⟩ := Finset.card_pos.mp (by rw [h.card_eq]; omega)
  have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨X ⟨0, hv⟩⟩
  rw [← h.card_alphabet]
  exact hpos

/-- Section 4 (`main.tex:617-621`): predicate asserting that `S` is a `(v, k, m; d)`-code, i.e., a
`(v, k, m)`-frequency hopping scheme whose minimum pairwise Hamming distance equals `d`. -/
def IsFHSCode (v k m d : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (S : Finset (Fin v → F)) : Prop :=
  IsFHS v k m S ∧ (S : Set (Fin v → F)).hammingMinDist = d

theorem isFHSCode_def (v k m d : ℕ) {F : Type*} [Fintype F] [DecidableEq F]
    (S : Finset (Fin v → F)) :
    IsFHSCode v k m d S = (IsFHS v k m S ∧ (S : Set (Fin v → F)).hammingMinDist = d) := by rfl

@[simp]
theorem isFHSCode_iff {v k m d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} :
    IsFHSCode v k m d S ↔ IsFHS v k m S ∧ (S : Set (Fin v → F)).hammingMinDist = d := by rfl

/-- Projection forgetting the minimum-distance parameter of an `IsFHSCode`. -/
theorem IsFHSCode.isFHS {v k m d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (h : IsFHSCode v k m d S) : IsFHS v k m S := h.1

/-- Projection extracting the minimum Hamming distance `d` from `IsFHSCode`. -/
theorem IsFHSCode.hammingMinDist_eq {v k m d : ℕ} {F : Type*} [Fintype F] [DecidableEq F]
    {S : Finset (Fin v → F)} (h : IsFHSCode v k m d S) :
    (S : Set (Fin v → F)).hammingMinDist = d := h.2

/-! ### Pairwise Periodic Hamming Correlation -/

/-- Cyclic shift of time-slot index `i : Fin v` by relative delay `τ` modulo `v`. -/
def periodicShift {v : ℕ} (τ : ℕ) (i : Fin v) : Fin v :=
  ⟨(i.1 + τ) % v, Nat.mod_lt _ i.pos⟩

theorem periodicShift_def {v : ℕ} (τ : ℕ) :
    periodicShift (v := v) τ = fun i ↦ ⟨(i.1 + τ) % v, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp]
theorem val_periodicShift {v : ℕ} (τ : ℕ) (i : Fin v) :
    (periodicShift τ i).1 = (i.1 + τ) % v := by rfl

@[simp]
theorem periodicShift_zero {v : ℕ} (i : Fin v) : periodicShift 0 i = i := by
  ext
  simp [Nat.mod_eq_of_lt i.2]

@[simp]
theorem periodicShift_self_length {v : ℕ} (i : Fin v) : periodicShift v i = i := by
  ext
  simp [Nat.mod_eq_of_lt i.2]

@[simp]
theorem periodicShift_mod {v : ℕ} (τ : ℕ) (i : Fin v) :
    periodicShift (τ % v) i = periodicShift τ i := by
  ext
  simp

/-- Composing cyclic shifts by `τ₁` and `τ₂` equals shifting by `τ₁ + τ₂`. -/
theorem periodicShift_add {v : ℕ} (τ₁ τ₂ : ℕ) (i : Fin v) :
    periodicShift τ₂ (periodicShift τ₁ i) = periodicShift (τ₁ + τ₂) i := by
  ext
  simp [Nat.add_assoc]

/-- Equivalence of `Fin v` induced by cyclic time shift `periodicShift τ`. -/
def periodicShiftEquiv {v : ℕ} (τ : ℕ) : Fin v ≃ Fin v where
  toFun := periodicShift τ
  invFun := periodicShift (v - τ % v)
  left_inv i := by
    rw [periodicShift_add]
    ext
    have hlt : τ % v < v := Nat.mod_lt τ i.pos
    have hmul : (i.1 + (τ + (v - τ % v))) % v = i.1 % v := by
      have heq : τ + (v - τ % v) = v * (τ / v + 1) := by
        have hdiv := Nat.div_add_mod τ v
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.add_mul_mod_self_left]
    simpa [Nat.mod_eq_of_lt i.2] using hmul
  right_inv i := by
    rw [periodicShift_add]
    ext
    have hlt : τ % v < v := Nat.mod_lt τ i.pos
    have hmul : (i.1 + (v - τ % v + τ)) % v = i.1 % v := by
      have heq : v - τ % v + τ = v * (τ / v + 1) := by
        have hdiv := Nat.div_add_mod τ v
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.add_mul_mod_self_left]
    simpa [Nat.mod_eq_of_lt i.2] using hmul

@[simp]
theorem periodicShiftEquiv_apply {v : ℕ} (τ : ℕ) (i : Fin v) :
    periodicShiftEquiv τ i = periodicShift τ i := by rfl

/-- Cyclic shift by any delay `τ` is a bijection on `Fin v`. -/
theorem periodicShift_bijective {v : ℕ} (τ : ℕ) :
    Function.Bijective (periodicShift (v := v) τ) :=
  (periodicShiftEquiv τ).bijective

private lemma card_eq_add_hammingDist {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    (Finset.univ.filter fun i : Fin v ↦ X i = Y i).card + hammingDist X Y = v := by
  have hd : hammingDist X Y = (Finset.univ.filter fun i : Fin v ↦ X i ≠ Y i).card := rfl
  rw [hd, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hcongr :
      ∑ i : Fin v, ((if X i = Y i then 1 else 0) + (if X i ≠ Y i then 1 else 0)) =
        ∑ _i : Fin v, 1 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : X i = Y i <;> simp [h]
  rw [hcongr]
  simp

/-- Section 2.2, Equation (1) (`main.tex:156-164`): periodic Hamming correlation `H_{XY}(τ)`
between `X` and `Y` at relative time delay `τ`. -/
def periodicHammingCorr {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) (τ : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin v ↦ X i = Y (periodicShift τ i)).card

theorem periodicHammingCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    periodicHammingCorr X Y =
      fun τ ↦ (Finset.univ.filter fun i : Fin v ↦ X i = Y (periodicShift τ i)).card := by rfl

theorem periodicHammingCorr_apply {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) (τ : ℕ) :
    periodicHammingCorr X Y τ =
      (Finset.univ.filter fun i : Fin v ↦ X i = Y (periodicShift τ i)).card := by rfl

@[simp]
theorem periodicHammingCorr_mod {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) (τ : ℕ) :
    periodicHammingCorr X Y (τ % v) = periodicHammingCorr X Y τ := by
  simp [periodicHammingCorr]

/-- Zero-delay periodic Hamming correlation equals `v - hammingDist X Y`. -/
theorem periodicHammingCorr_zero {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    periodicHammingCorr X Y 0 = v - hammingDist X Y := by
  have h := card_eq_add_hammingDist X Y
  simp only [periodicHammingCorr, periodicShift_zero]
  omega

/-- Periodic Hamming correlation never exceeds the sequence length `v`. -/
theorem periodicHammingCorr_le_length {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) (τ : ℕ) : periodicHammingCorr X Y τ ≤ v := by
  calc
    periodicHammingCorr X Y τ ≤ (Finset.univ : Finset (Fin v)).card :=
      Finset.card_filter_le _ _
    _ = v := by simp

/-- Periodic Hamming auto-correlation of a sequence `X` at relative delay `τ`. -/
def periodicAutoCorr {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) (τ : ℕ) : ℕ :=
  periodicHammingCorr X X τ

theorem periodicAutoCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    periodicAutoCorr X = periodicHammingCorr X X := by rfl

theorem periodicAutoCorr_apply {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) (τ : ℕ) :
    periodicAutoCorr X τ = periodicHammingCorr X X τ := by rfl

@[simp]
theorem periodicAutoCorr_zero {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    periodicAutoCorr X 0 = v := by
  rw [periodicAutoCorr_apply, periodicHammingCorr_zero, hammingDist_self, Nat.sub_zero]

/-- Periodic auto-correlation never exceeds the sequence length `v`. -/
theorem periodicAutoCorr_le_length {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (τ : ℕ) : periodicAutoCorr X τ ≤ v :=
  periodicHammingCorr_le_length X X τ

/-- Section 2.2 (`main.tex:171-175`): maximum out-of-phase periodic Hamming auto-correlation
`H(X)` of `X` over delays `1 ≤ τ < v`. -/
def maxAutoCorr {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) : ℕ :=
  (Finset.Ico 1 v).sup (periodicAutoCorr X)

theorem maxAutoCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    maxAutoCorr X = (Finset.Ico 1 v).sup (periodicAutoCorr X) := by rfl

/-- Out-of-phase auto-correlation at any delay `1 ≤ τ < v` is bounded by `maxAutoCorr X`. -/
theorem periodicAutoCorr_le_maxAutoCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) {τ : ℕ} (h1 : 1 ≤ τ) (h2 : τ < v) :
    periodicAutoCorr X τ ≤ maxAutoCorr X :=
  Finset.le_sup (f := periodicAutoCorr X) (Finset.mem_Ico.mpr ⟨h1, h2⟩)

/-- Upper-bound characterization of `maxAutoCorr X`. -/
theorem maxAutoCorr_le_iff {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) {b : ℕ} :
    maxAutoCorr X ≤ b ↔ ∀ τ, 1 ≤ τ → τ < v → periodicAutoCorr X τ ≤ b := by
  simp [maxAutoCorr, Finset.sup_le_iff]

/-- `maxAutoCorr X` never exceeds the sequence length `v`. -/
theorem maxAutoCorr_le_length {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    maxAutoCorr X ≤ v :=
  (maxAutoCorr_le_iff X).mpr fun τ _ _ ↦ periodicAutoCorr_le_length X τ

/-- Section 2.2 (`main.tex:177-181`): maximum periodic Hamming cross-correlation `H(X, Y)` between
`X` and `Y` over delays `0 ≤ τ < v`. -/
def maxCrossCorr {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) : ℕ :=
  (Finset.range v).sup (periodicHammingCorr X Y)

theorem maxCrossCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    maxCrossCorr X Y = (Finset.range v).sup (periodicHammingCorr X Y) := by rfl

/-- Cross-correlation at any delay `τ < v` is bounded by `maxCrossCorr X Y`. -/
theorem periodicHammingCorr_le_maxCrossCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) {τ : ℕ} (hτ : τ < v) :
    periodicHammingCorr X Y τ ≤ maxCrossCorr X Y :=
  Finset.le_sup (f := periodicHammingCorr X Y) (Finset.mem_range.mpr hτ)

/-- Upper-bound characterization of `maxCrossCorr X Y`. -/
theorem maxCrossCorr_le_iff {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) {b : ℕ} :
    maxCrossCorr X Y ≤ b ↔ ∀ τ < v, periodicHammingCorr X Y τ ≤ b := by
  simp [maxCrossCorr, Finset.sup_le_iff]

/-- `maxCrossCorr X Y` never exceeds the sequence length `v`. -/
theorem maxCrossCorr_le_length {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    maxCrossCorr X Y ≤ v :=
  (maxCrossCorr_le_iff X Y).mpr fun τ _ ↦ periodicHammingCorr_le_length X Y τ

/-- Symmetry of maximum periodic Hamming cross-correlation. -/
theorem maxCrossCorr_comm {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    maxCrossCorr X Y = maxCrossCorr Y X := by
  suffices h : ∀ A B : Fin v → F, maxCrossCorr A B ≤ maxCrossCorr B A from
    le_antisymm (h X Y) (h Y X)
  intro A B
  rw [maxCrossCorr_le_iff]
  intro τ hτ
  rcases eq_or_ne τ 0 with rfl | hτ0
  · rw [periodicHammingCorr_zero, hammingDist_comm, ← periodicHammingCorr_zero]
    exact periodicHammingCorr_le_maxCrossCorr B A hτ
  · have hτ' : v - τ < v := by omega
    have heq : periodicHammingCorr A B τ = periodicHammingCorr B A (v - τ) := by
      rw [periodicHammingCorr_apply, periodicHammingCorr_apply]
      refine Finset.card_bij (fun i _ ↦ periodicShift τ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [periodicShift_add, show τ + (v - τ) = v by omega, periodicShift_self_length, hi]
      · intro i₁ _ i₂ _ h
        exact (periodicShift_bijective τ).1 h
      · intro j hj
        refine ⟨periodicShift (v - τ) j, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [periodicShift_add, show v - τ + τ = v by omega, periodicShift_self_length, hj]
        · rw [periodicShift_add, show v - τ + τ = v by omega, periodicShift_self_length]
    rw [heq]
    exact periodicHammingCorr_le_maxCrossCorr B A hτ'

/-- Section 2.2 (`main.tex:183-187`): combined maximum pairwise correlation
`M(X, Y) = max {H(X), H(Y), H(X, Y)}` of `X` and `Y`. -/
def maxPairCorr {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) : ℕ :=
  max (max (maxAutoCorr X) (maxAutoCorr Y)) (maxCrossCorr X Y)

theorem maxPairCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (X Y : Fin v → F) :
    maxPairCorr X Y = max (max (maxAutoCorr X) (maxAutoCorr Y)) (maxCrossCorr X Y) := by rfl

/-- Left auto-correlation bound `maxAutoCorr X ≤ maxPairCorr X Y`. -/
theorem maxAutoCorr_left_le_maxPairCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) : maxAutoCorr X ≤ maxPairCorr X Y :=
  le_trans (le_max_left _ _) (le_max_left _ _)

/-- Right auto-correlation bound `maxAutoCorr Y ≤ maxPairCorr X Y`. -/
theorem maxAutoCorr_right_le_maxPairCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) : maxAutoCorr Y ≤ maxPairCorr X Y :=
  le_trans (le_max_right _ _) (le_max_left _ _)

/-- Cross-correlation bound `maxCrossCorr X Y ≤ maxPairCorr X Y`. -/
theorem maxCrossCorr_le_maxPairCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) : maxCrossCorr X Y ≤ maxPairCorr X Y :=
  le_max_right _ _

/-- Upper-bound characterization of `maxPairCorr X Y`. -/
theorem maxPairCorr_le_iff {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) {b : ℕ} :
    maxPairCorr X Y ≤ b ↔ maxAutoCorr X ≤ b ∧ maxAutoCorr Y ≤ b ∧ maxCrossCorr X Y ≤ b := by
  rw [maxPairCorr_def, max_le_iff, max_le_iff, and_assoc]

/-- Section 2.2 (`main.tex:199-203`): maximum periodic Hamming auto-correlation `H_a(S)` across
all sequences in `S`. -/
def maxSetAutoCorr {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) : ℕ :=
  S.sup maxAutoCorr

theorem maxSetAutoCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) :
    maxSetAutoCorr S = S.sup maxAutoCorr := by rfl

@[simp]
theorem maxSetAutoCorr_empty {v : ℕ} {F : Type*} [DecidableEq F] :
    maxSetAutoCorr (∅ : Finset (Fin v → F)) = 0 := by
  simp [maxSetAutoCorr]

@[simp]
theorem maxSetAutoCorr_singleton {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    maxSetAutoCorr ({X} : Finset (Fin v → F)) = maxAutoCorr X := by
  simp [maxSetAutoCorr]

/-- For every `X ∈ S`, `maxAutoCorr X ≤ maxSetAutoCorr S`. -/
theorem maxAutoCorr_le_maxSetAutoCorr {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {X : Fin v → F} (hX : X ∈ S) :
    maxAutoCorr X ≤ maxSetAutoCorr S :=
  Finset.le_sup hX

/-- Upper-bound characterization of `maxSetAutoCorr S`. -/
theorem maxSetAutoCorr_le_iff {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) {b : ℕ} :
    maxSetAutoCorr S ≤ b ↔ ∀ X ∈ S, maxAutoCorr X ≤ b := by
  simp [maxSetAutoCorr, Finset.sup_le_iff]

/-- Section 2.2 (`main.tex:199-207`): maximum periodic Hamming cross-correlation `H_c(S)` across
all distinct pairs in `S`. -/
def maxSetCrossCorr {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) : ℕ :=
  S.offDiag.sup fun p ↦ maxCrossCorr p.1 p.2

theorem maxSetCrossCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) :
    maxSetCrossCorr S = S.offDiag.sup fun p ↦ maxCrossCorr p.1 p.2 := by rfl

@[simp]
theorem maxSetCrossCorr_empty {v : ℕ} {F : Type*} [DecidableEq F] :
    maxSetCrossCorr (∅ : Finset (Fin v → F)) = 0 := by
  simp [maxSetCrossCorr]

@[simp]
theorem maxSetCrossCorr_singleton {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    maxSetCrossCorr ({X} : Finset (Fin v → F)) = 0 := by
  simp [maxSetCrossCorr]

/-- For distinct `X, Y ∈ S`, `maxCrossCorr X Y ≤ maxSetCrossCorr S`. -/
theorem maxCrossCorr_le_maxSetCrossCorr {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {X Y : Fin v → F} (hX : X ∈ S) (hY : Y ∈ S) (hXY : X ≠ Y) :
    maxCrossCorr X Y ≤ maxSetCrossCorr S := by
  rw [maxSetCrossCorr_def]
  exact Finset.le_sup (f := fun p : (Fin v → F) × (Fin v → F) ↦ maxCrossCorr p.1 p.2)
    (b := (X, Y)) (Finset.mem_offDiag.mpr ⟨hX, hY, hXY⟩)

/-- Upper-bound characterization of `maxSetCrossCorr S`. -/
theorem maxSetCrossCorr_le_iff {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) {b : ℕ} :
    maxSetCrossCorr S ≤ b ↔ ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → maxCrossCorr X Y ≤ b := by
  rw [maxSetCrossCorr_def, Finset.sup_le_iff]
  constructor
  · intro h X hX Y hY hXY
    exact h (X, Y) (Finset.mem_offDiag.mpr ⟨hX, hY, hXY⟩)
  · rintro h ⟨X, Y⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hX, hY, hXY⟩
    exact h X hX Y hY hXY

/-- Section 2.2, Equation (3) (`main.tex:209-212`): maximum periodic Hamming correlation `H_m(S)`
of a set `S`, combining auto- and cross-correlation. -/
def maxSetCorr {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) : ℕ :=
  max (maxSetAutoCorr S) (maxSetCrossCorr S)

theorem maxSetCorr_def {v : ℕ} {F : Type*} [DecidableEq F] (S : Finset (Fin v → F)) :
    maxSetCorr S = max (maxSetAutoCorr S) (maxSetCrossCorr S) := by rfl

@[simp]
theorem maxSetCorr_empty {v : ℕ} {F : Type*} [DecidableEq F] :
    maxSetCorr (∅ : Finset (Fin v → F)) = 0 := by
  simp [maxSetCorr]

@[simp]
theorem maxSetCorr_singleton {v : ℕ} {F : Type*} [DecidableEq F] (X : Fin v → F) :
    maxSetCorr ({X} : Finset (Fin v → F)) = maxAutoCorr X := by
  simp [maxSetCorr]

/-- `maxSetAutoCorr S ≤ maxSetCorr S`. -/
theorem maxSetAutoCorr_le_maxSetCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) : maxSetAutoCorr S ≤ maxSetCorr S :=
  le_max_left _ _

/-- `maxSetCrossCorr S ≤ maxSetCorr S`. -/
theorem maxSetCrossCorr_le_maxSetCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (S : Finset (Fin v → F)) : maxSetCrossCorr S ≤ maxSetCorr S :=
  le_max_right _ _

/-- For every `X ∈ S`, `maxAutoCorr X ≤ maxSetCorr S`. -/
theorem maxAutoCorr_le_maxSetCorr {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {X : Fin v → F} (hX : X ∈ S) :
    maxAutoCorr X ≤ maxSetCorr S :=
  le_trans (maxAutoCorr_le_maxSetAutoCorr hX) (maxSetAutoCorr_le_maxSetCorr S)

/-- For distinct `X, Y ∈ S`, `maxCrossCorr X Y ≤ maxSetCorr S`. -/
theorem maxCrossCorr_le_maxSetCorr {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {X Y : Fin v → F} (hX : X ∈ S) (hY : Y ∈ S) (hXY : X ≠ Y) :
    maxCrossCorr X Y ≤ maxSetCorr S :=
  le_trans (maxCrossCorr_le_maxSetCrossCorr hX hY hXY) (maxSetCrossCorr_le_maxSetCorr S)

/-- For distinct `X, Y ∈ S`, `maxPairCorr X Y ≤ maxSetCorr S`. -/
theorem maxPairCorr_le_maxSetCorr {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {X Y : Fin v → F} (hX : X ∈ S) (hY : Y ∈ S) (hXY : X ≠ Y) :
    maxPairCorr X Y ≤ maxSetCorr S :=
  (maxPairCorr_le_iff X Y).mpr
    ⟨maxAutoCorr_le_maxSetCorr hX, maxAutoCorr_le_maxSetCorr hY,
      maxCrossCorr_le_maxSetCorr hX hY hXY⟩

/-- On a pair `{X, Y}` of distinct sequences, `maxSetCorr {X, Y}` coincides with `maxPairCorr X Y`.
-/
theorem maxSetCorr_pair_of_ne {v : ℕ} {F : Type*} [DecidableEq F]
    {X Y : Fin v → F} (hXY : X ≠ Y) :
    maxSetCorr ({X, Y} : Finset (Fin v → F)) = maxPairCorr X Y := by
  apply le_antisymm
  · rw [maxSetCorr_def, max_le_iff]
    refine ⟨(maxSetAutoCorr_le_iff _).mpr ?_, (maxSetCrossCorr_le_iff _).mpr ?_⟩
    · intro Z hZ
      rcases Finset.mem_insert.mp hZ with hZX | hZY
      · rw [hZX]
        exact maxAutoCorr_left_le_maxPairCorr X Y
      · rw [Finset.mem_singleton.mp hZY]
        exact maxAutoCorr_right_le_maxPairCorr X Y
    · intro A hA B hB hAB
      rcases Finset.mem_insert.mp hA with hAX | hAY <;>
        rcases Finset.mem_insert.mp hB with hBX | hBY
      · exact (hAB (hAX.trans hBX.symm)).elim
      · rw [hAX, Finset.mem_singleton.mp hBY]
        exact maxCrossCorr_le_maxPairCorr X Y
      · rw [Finset.mem_singleton.mp hAY, hBX, maxCrossCorr_comm]
        exact maxCrossCorr_le_maxPairCorr X Y
      · exact (hAB ((Finset.mem_singleton.mp hAY).trans (Finset.mem_singleton.mp hBY).symm)).elim
  · exact maxPairCorr_le_maxSetCorr (by simp) (by simp) hXY

/-! ### Hamming Distance and Minimum-Distance Correlation Relation (Lemma 4.1) -/

/-- Lemma 4.1, part 1 (`main.tex:607-609`): Hamming distance between any two sequences `X, Y` of
length `v` equals `v - H_{XY}(0)`. -/
theorem hammingDist_eq_length_sub_periodicHammingCorr_zero {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) :
    hammingDist X Y = v - periodicHammingCorr X Y 0 := by
  have hle : periodicHammingCorr X Y 0 ≤ v := periodicHammingCorr_le_length X Y 0
  rw [periodicHammingCorr_zero]
  have hd : hammingDist X Y ≤ v := by
    calc
      hammingDist X Y ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_filter_le _ _
      _ = v := by simp
  omega

/-- Pairwise Hamming-distance lower bound in terms of maximum cross-correlation:
`v - H(X, Y) ≤ d_H(X, Y)` (`main.tex:610-614`). -/
theorem length_sub_maxCrossCorr_le_hammingDist {v : ℕ} {F : Type*} [DecidableEq F]
    (X Y : Fin v → F) :
    v - maxCrossCorr X Y ≤ hammingDist X Y := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · rw [hammingDist_eq_length_sub_periodicHammingCorr_zero]
    exact Nat.sub_le_sub_left (periodicHammingCorr_le_maxCrossCorr X Y hv) v

/-- Lemma 4.1, repaired scheme minimum-distance bound (`main.tex:610-614`): for any scheme `S`
with `2 ≤ S.card`, `v - H_c(S) ≤ d_S`. -/
theorem length_sub_maxSetCrossCorr_le_hammingMinDist {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} (hS : 2 ≤ S.card) :
    v - maxSetCrossCorr S ≤ (S : Set (Fin v → F)).hammingMinDist := by
  have hnt : (S : Set (Fin v → F)).Nontrivial := by
    obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    exact ⟨X, hX, Y, hY, hXY⟩
  rw [Set.le_hammingMinDist_iff hnt]
  intro X hX Y hY hXY
  have hle : maxCrossCorr X Y ≤ maxSetCrossCorr S :=
    maxCrossCorr_le_maxSetCrossCorr hX hY hXY
  exact le_trans (Nat.sub_le_sub_left hle v) (length_sub_maxCrossCorr_le_hammingDist X Y)

/-- Counterexample showing that the literal pair-specific inequality `d_S ≥ v - H(X, Y)` in
Lemma 4.1 (`main.tex:611-614`) fails when `X, Y ∈ S` have low cross-correlation while another
distinct pair in `S` is closer: in `{![0, 0], ![0, 1], ![1, 1]} ⊆ Fin 2 → Fin 2`, `X = ![0, 0]`
and `Y = ![1, 1]` satisfy `H(X, Y) = 0` (`2 - H(X, Y) = 2`), yet `d_S = 1`. -/
theorem counterexample_lemma6_pair_minDist :
    let S : Finset (Fin 2 → Fin 2) := {![0, 0], ![0, 1], ![1, 1]}
    let X : Fin 2 → Fin 2 := ![0, 0]
    let Y : Fin 2 → Fin 2 := ![1, 1]
    X ∈ S ∧ Y ∈ S ∧ X ≠ Y ∧
      (S : Set (Fin 2 → Fin 2)).hammingMinDist < 2 - maxCrossCorr X Y := by
  intro S X Y
  refine ⟨by simp [S, X], by simp [S, Y], by decide, ?_⟩
  have hmax : maxCrossCorr X Y = 0 := by decide
  have hle : (S : Set (Fin 2 → Fin 2)).hammingMinDist ≤
      hammingDist (X : Fin 2 → Fin 2) ![0, 1] :=
    Set.hammingMinDist_le (by simp [S, X]) (by simp [S]) (by decide)
  have hdist : hammingDist (X : Fin 2 → Fin 2) ![0, 1] = 1 := by decide
  omega

end Papers.arxiv_1508_02570
