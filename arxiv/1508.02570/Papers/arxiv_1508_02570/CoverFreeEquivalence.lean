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

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SeparableCode.CoverFreeCode
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_1508_02570.Throughput
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cover-Free Codes as Frequency Hopping Schemes

This module formalizes the equivalence between `(w, α)`-cover-free codes and frequency hopping
schemes with worst-case `w`-throughput strictly exceeding `α` (Theorem 4.3, `main.tex:648-650`),
together with the Staddon-Stinson-Wei minimum-distance cover-free criterion (Theorem 4.4,
`main.tex:677-679`), its throughput corollary (Corollary 4.5, `main.tex:683-687`), the
Reed-Solomon cover-free frequency hopping construction (Example 4.6, `main.tex:689-695`), and the
constant-weight-one code construction from v1.

## Main declarations

* `Papers.arxiv_1508_02570.card_coordAgreement_eq_hammingGroupCorr`,
  `Papers.arxiv_1508_02570.isCoverFreeCode_iff_hammingGroupCorr_lt`: exact identity between
  coordinate agreement cardinality `|I(X, U)|` and Hamming group correlation `G(X, U)`, and the
  resulting characterization of `Finset.IsCoverFreeCode` (Definition 4.2, Equation (12),
  `main.tex:626-639`).
* `Papers.arxiv_1508_02570.isCoverFreeCode_one_iff_of_isFHSCode`,
  `Papers.arxiv_1508_02570.isCoverFreeCode_one_sub_one_div_of_isFHSCode`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput_one_of_isFHSCode`,
  `Papers.arxiv_1508_02570.not_isCoverFreeCode_one_minDist_div_of_isFHSCode`,
  `Papers.arxiv_1508_02570.counterexample_line328_not_cfc_at_minDist_div`: sharp `w = 1`
  cover-free threshold `α < d / v` and worst-case `1`-throughput `d / v` for `(v, k, m; d)`-codes
  with `2 ≤ k`, together with boundary failure at `α = d / v` (`main.tex:672`) and a concrete
  binary counterexample.
* `Papers.arxiv_1508_02570.isCoverFreeCode_iff_lt_worstSchemeThroughput`: equivalence between
  `(w, α)`-cover-free codes and `(v, k, m)`-frequency hopping schemes with worst-case
  `w`-throughput strictly greater than `α` (Theorem 4.3, `main.tex:648-650`).
* `Papers.arxiv_1508_02570.weightOneFHS`, `Papers.arxiv_1508_02570.card_weightOneFHS`,
  `Papers.arxiv_1508_02570.isFHS_weightOneFHS`,
  `Papers.arxiv_1508_02570.isCoverFreeCode_weightOneFHS`,
  `Papers.arxiv_1508_02570.isFrameproofCode_weightOneFHS`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput_weightOneFHS_pos`,
  `Papers.arxiv_1508_02570.one_div_le_worstSchemeThroughput_weightOneFHS`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput_weightOneFHS_eq_one_div`,
  `Papers.arxiv_1508_02570.worstSchemeThroughput_weightOneFHS_eq_one_div_of_two_le`:
  constant-weight-one frequency hopping scheme of size `v * (m - 1)` (from v1), its
  `(w, 0)`-cover-freeness, and its exact worst-case `w`-throughput `1 / v` whenever
  `2 ≤ w < v * (m - 1)` (over any alphabet size, including `m = 2`) or `3 ≤ m` and
  `1 ≤ w < v * (m - 1)`.
* `Papers.arxiv_1508_02570.isCoverFreeCode_of_isFHSCode_hammingMinDist_gt`,
  `Papers.arxiv_1508_02570.lt_worstSchemeThroughput_of_isFHSCode_hammingMinDist_gt`:
  minimum-distance sufficiency `d > v * (1 - 1 / w ^ 2)` for `(w, 1 - 1 / w)`-cover-freeness
  (Theorem 4.4, `main.tex:677-679`) and worst-case `w`-throughput exceeding `1 - 1 / w`
  (Corollary 4.5, `main.tex:683-687`).
* `Papers.arxiv_1508_02570.reedSolomonFHS`,
  `Papers.arxiv_1508_02570.isFHSCode_reedSolomonFHS_ceil_div_sq`,
  `Papers.arxiv_1508_02570.isCoverFreeCode_reedSolomonFHS_ceil_div_sq`,
  `Papers.arxiv_1508_02570.lt_worstSchemeThroughput_reedSolomonFHS_ceil_div_sq`,
  `Papers.arxiv_1508_02570.lt_worstSchemeThroughput_reedSolomonFHS_ceil_div_sq_of_lt_card`,
  `Papers.arxiv_1508_02570.exists_reedSolomonFHS_ceil_div_sq`,
  `Papers.arxiv_1508_02570.counterexample_reedSolomonFHS_ceil_div_w`,
  `Papers.arxiv_1508_02570.exists_isFHSCode_coverFree_throughput_witness`: Reed-Solomon frequency
  hopping construction at degree bound `⌈v / w ^ 2⌉₊` (Example 4.6, `main.tex:689-695`), an
  explicit counterexample over `ZMod 5` to the un-squared degree bound `⌈v / w⌉₊`, and a ternary
  repetition witness.

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 624–695): Section 4,
  Definition 4.2 (Equation (12), `main.tex:626-639`), the `(1, d / v)` note (`main.tex:672`),
  Theorem 4.3 (`main.tex:648-650`), Theorem 4.4 (`main.tex:677-679`), Corollary 4.5
  (`main.tex:683-687`), and Example 4.6 (`main.tex:689-695`).

## Formalization notes

* On line 672 of `main.tex` (`arXiv:1508.02570v1`), the note states that a `(v, k, m; d)`-code is
  a `(1, d / v)`-cover-free code. Under Definition 4.2 (`main.tex:630-638`),
  `(w, α)`-cover-freeness requires strict inequality `|I(Z, S')| < (1 - α) * v`, while any pair of
  distinct codewords at minimum Hamming distance `d` satisfies
  `|I(Z, {Y})| = v - d = (1 - d / v) * v`. For `2 ≤ k`, a `(v, k, m; d)`-code is
  `(1, α)`-cover-free if and only if `α < d / v` (in particular at `α = (d - 1) / v`), has
  worst-case `1`-throughput `d / v`, and is never `(1, d / v)`-cover-free
  (`not_isCoverFreeCode_one_minDist_div_of_isFHSCode`,
  `counterexample_line328_not_cfc_at_minDist_div`).
* In Example 4.6 (`main.tex:691-694`, `arXiv:1508.02570v1`), the Reed-Solomon example writes the
  polynomial degree bound as `deg f < ⌈v / w⌉` while stating code cardinality `m ^ ⌈v / w ^ 2⌉`
  and `(w, 1 - 1 / w)`-cover-freeness. At `v = 4`, `w = 2`, `m = 5` over `ZMod 5`,
  `deg f < ⌈4 / 2⌉ = 2` produces `25 ≠ 5 ^ ⌈4 / 4⌉` codewords and fails to be
  `(2, 1 / 2)`-cover-free (`counterexample_reedSolomonFHS_ceil_div_w`). Using the matching degree
  bound `deg f < ⌈v / w ^ 2⌉` yields a `(v, m ^ ⌈v / w ^ 2⌉, m; v - ⌈v / w ^ 2⌉ + 1)`-code that is
  `(w, 1 - 1 / w)`-cover-free (`isFHSCode_reedSolomonFHS_ceil_div_sq`,
  `isCoverFreeCode_reedSolomonFHS_ceil_div_sq`).
* `weightOneFHS` and its throughput results correspond to the constant-weight-one example present in
  the earlier `v1` preprint revision (omitted in `v2`) and are retained here as proved companions.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Finset
export PaperLib.Finset (IsCoverFreeCode)
end Finset

namespace Papers.arxiv_1508_02570

open PaperLib

/-! ### Cover-Free Coordinate Agreement and Hamming Group Correlation -/

/-- Definition 4.2, Equation (12) (`main.tex:626-639`): the cardinality of the coordinate agreement
set `Finset.coordAgreement X U` equals the Hamming group correlation `hammingGroupCorr X U`. -/
theorem card_coordAgreement_eq_hammingGroupCorr {v : ℕ} {F : Type*} [DecidableEq F]
    (X : Fin v → F) (U : Finset (Fin v → F)) :
    (Finset.coordAgreement X U).card = hammingGroupCorr X U := by
  rw [Finset.coordAgreement_def, hammingGroupCorr_apply]

/-- Definition 4.2 (`main.tex:626-639`): characterization of `(w, α)`-cover-free codes on
`Fin v → F` in terms of the Hamming group correlation `hammingGroupCorr Z U`. -/
theorem isCoverFreeCode_iff_hammingGroupCorr_lt {v : ℕ} {F : Type*} [DecidableEq F]
    {S : Finset (Fin v → F)} {w : ℕ} {α : ℝ} :
    S.IsCoverFreeCode w α ↔
      ∀ U ⊆ S, U.card = w → ∀ Z ∈ S, Z ∉ U → (hammingGroupCorr Z U : ℝ) < (1 - α) * v := by
  simp [Finset.isCoverFreeCode_iff, card_coordAgreement_eq_hammingGroupCorr]

/-! ### Sharp `w = 1` Cover-Free Threshold for `(v, k, m; d)`-Codes and Boundary Counterexample -/

private lemma one_le_length_of_two_le_card {v : ℕ} {F : Type*} {S : Finset (Fin v → F)}
    (hS : 2 ≤ S.card) : 1 ≤ v := by
  obtain ⟨X, _, Y, _, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨i, _⟩ := Function.ne_iff.mp hXY
  exact Nat.succ_le_of_lt i.pos

/-- A `(v, k, m; d)`-code `S` with `2 ≤ k` is `(1, α)`-cover-free if and only if `α` is strictly
less than `d / v`. -/
theorem isCoverFreeCode_one_iff_of_isFHSCode {v k m d : ℕ} {α : ℝ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHSCode v k m d S) (hk : 2 ≤ k) :
    S.IsCoverFreeCode 1 α ↔ α < (d : ℝ) / v := by
  have hcard : 2 ≤ S.card := by rw [hS.isFHS.card_eq]; exact hk
  rw [Finset.isCoverFreeCode_one_iff_lt_hammingMinDist_div hcard, hS.hammingMinDist_eq,
    Fintype.card_fin]

/-- Every `(v, k, m; d)`-code `S` with `2 ≤ k` is `(1, (d - 1) / v)`-cover-free. -/
theorem isCoverFreeCode_one_sub_one_div_of_isFHSCode {v k m d : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHSCode v k m d S) (hk : 2 ≤ k) :
    S.IsCoverFreeCode 1 (((d : ℝ) - 1) / v) := by
  have hcard : 2 ≤ S.card := by rw [hS.isFHS.card_eq]; exact hk
  have hv : (0 : ℝ) < v := Nat.cast_pos.mpr (one_le_length_of_two_le_card hcard)
  rw [isCoverFreeCode_one_iff_of_isFHSCode hS hk]
  exact div_lt_div_of_pos_right (by linarith) hv

/-- For any `(v, k, m; d)`-code `S` with `2 ≤ k`, the worst-case `1`-throughput equals `d / v`. -/
theorem worstSchemeThroughput_one_of_isFHSCode {v k m d : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHSCode v k m d S) (hk : 2 ≤ k) :
    worstSchemeThroughput 1 S = (d : ℝ) / v := by
  have hcard : 2 ≤ S.card := by rw [hS.isFHS.card_eq]; exact hk
  have hw : 1 < S.card := by omega
  have hv : 1 ≤ v := one_le_length_of_two_le_card hcard
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  have hpair_eq : ∀ X Y : Fin v → F,
      seqThroughput X {Y} = (hammingDist X Y : ℝ) / v := by
    intro X Y
    have hd_le : hammingDist X Y ≤ v := by
      simpa using (hammingDist_le_card_fintype (x := X) (y := Y))
    rw [seqThroughput_apply, hammingGroupCorr_singleton, Nat.cast_sub hd_le]
    field_simp [hv_ne]
    ring
  apply le_antisymm
  · obtain ⟨X₀, hX₀, Y₀, hY₀, hXY₀⟩ := Finset.one_lt_card.mp hw
    have hnt : (S : Set (Fin v → F)).Nontrivial := ⟨X₀, hX₀, Y₀, hY₀, hXY₀⟩
    obtain ⟨X, hXS, Y, hYS, hXY, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    by_contra! hlt
    have hseq := (lt_worstSchemeThroughput_iff hw).mp hlt {Y}
      (Finset.singleton_subset_iff.mpr hYS) (Finset.card_singleton Y) X hXS
      (Finset.notMem_singleton.mpr hXY)
    rw [hpair_eq, hdist, hS.hammingMinDist_eq] at hseq
    exact lt_irrefl _ hseq
  · rw [le_worstSchemeThroughput_iff hw]
    intro U hU X hX
    rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
    rcases Finset.mem_sdiff.mp hX with ⟨hXS, hXU⟩
    obtain ⟨Y, rfl⟩ := Finset.card_eq_one.mp hUcard
    have hYS : Y ∈ S := Finset.singleton_subset_iff.mp hUS
    have hXY : X ≠ Y := Finset.notMem_singleton.mp hXU
    have hd_le : d ≤ hammingDist X Y := by
      rw [← hS.hammingMinDist_eq]
      exact Set.hammingMinDist_le hXS hYS hXY
    rw [hpair_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd_le) hv_pos.le

/-- No `(v, k, m; d)`-code `S` with `2 ≤ k` is `(1, d / v)`-cover-free, because minimum-distance
codeword pairs achieve coordinate agreement `v - d = (1 - d / v) * v`. -/
theorem not_isCoverFreeCode_one_minDist_div_of_isFHSCode {v k m d : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHSCode v k m d S) (hk : 2 ≤ k) :
    ¬ S.IsCoverFreeCode 1 ((d : ℝ) / v) := by
  rw [isCoverFreeCode_one_iff_of_isFHSCode hS hk]
  exact lt_irrefl _

/-- Explicit binary `(3, 2, 2; 2)`-code `{![0, 0, 0], ![1, 1, 0]}` over `ZMod 2` demonstrating
that a `(v, k, m; d)`-code need not be `(1, d / v)`-cover-free (`main.tex:672`). -/
theorem counterexample_line328_not_cfc_at_minDist_div :
    IsFHSCode 3 2 2 2 ({![0, 0, 0], ![1, 1, 0]} : Finset (Fin 3 → ZMod 2)) ∧
      ¬ ({![0, 0, 0], ![1, 1, 0]} : Finset (Fin 3 → ZMod 2)).IsCoverFreeCode 1
        ((2 : ℝ) / 3) := by
  let S : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 1, 0]}
  have hS : IsFHSCode 3 2 2 2 S := by
    rw [isFHSCode_iff, isFHS_iff]
    refine ⟨⟨ZMod.card 2, by decide⟩, le_antisymm ?_ ?_⟩
    · have hx0 : (![0, 0, 0] : Fin 3 → ZMod 2) ∈ (S : Set (Fin 3 → ZMod 2)) := by simp [S]
      have hx1 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ (S : Set (Fin 3 → ZMod 2)) := by simp [S]
      have hle := Set.hammingMinDist_le hx0 hx1 (by decide)
      have hd2 : hammingDist (![0, 0, 0] : Fin 3 → ZMod 2) ![1, 1, 0] = 2 := by decide
      omega
    · have hnt : (S : Set (Fin 3 → ZMod 2)).Nontrivial :=
        ⟨![0, 0, 0], by simp [S], ![1, 1, 0], by simp [S], by decide⟩
      rw [Set.le_hammingMinDist_iff hnt]
      intro x hx y hy hxy
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
  refine ⟨hS, ?_⟩
  have hnot := not_isCoverFreeCode_one_minDist_div_of_isFHSCode hS (by omega)
  simpa using hnot

/-! ### Equivalence of Cover-Free Codes and Worst-Case FHS Throughput -/

/-- Theorem 4.3 (`main.tex:648-650`), equivalence between cover-free codes and frequency hopping
throughput: for a `(v, k, m)`-FHS `S` with `1 ≤ v` and `w < k`, `S` is a `(w, α)`-cover-free code
if and only if its worst-case `w`-throughput `worstSchemeThroughput w S` strictly exceeds `α`. -/
theorem isCoverFreeCode_iff_lt_worstSchemeThroughput {v k m w : ℕ} {α : ℝ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHS v k m S) (hv : 1 ≤ v) (hw : w < k) :
    S.IsCoverFreeCode w α ↔ α < worstSchemeThroughput w S := by
  have hw' : w < S.card := by rw [hS.card_eq]; exact hw
  rw [isCoverFreeCode_iff_hammingGroupCorr_lt, lt_worstSchemeThroughput_iff hw']
  constructor
  · intro hcfc U hUS hUcard X hXS hXU
    exact (lt_seqThroughput_iff hv X U).mpr (hcfc U hUS hUcard X hXS hXU)
  · intro hthr U hUS hUcard X hXS hXU
    exact (lt_seqThroughput_iff hv X U).mp (hthr U hUS hUcard X hXS hXU)

/-! ### Constant-Weight-One Frequency Hopping Scheme -/

/-- The frequency hopping scheme consisting of all words of length `v` over `F` of Hamming weight
`1`. -/
def weightOneFHS (v : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F] :
    Finset (Fin v → F) :=
  Finset.univ.filter fun X ↦ hammingNorm X = 1

/-- Definitional unfolding of `weightOneFHS`. -/
theorem weightOneFHS_def (v : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F] :
    weightOneFHS v F = Finset.univ.filter fun X ↦ hammingNorm X = 1 := by rfl

/-- Membership in `weightOneFHS v F` holds if and only if `hammingNorm X = 1`. -/
@[simp]
theorem mem_weightOneFHS {v : ℕ} {F : Type*} [Fintype F] [Zero F] [DecidableEq F]
    {X : Fin v → F} :
    X ∈ weightOneFHS v F ↔ hammingNorm X = 1 := by
  simp [weightOneFHS_def]

/-- Coercing `weightOneFHS v F` to `Set (Fin v → F)` recovers `{X | hammingNorm X = 1}`. -/
@[simp, norm_cast]
theorem coe_weightOneFHS (v : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F] :
    (weightOneFHS v F : Set (Fin v → F)) = {X : Fin v → F | hammingNorm X = 1} := by
  ext X
  simp

private lemma hammingNorm_single_of_ne_zero {v : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (i : Fin v) {a : F} (ha : a ≠ 0) :
    hammingNorm (Pi.single i a : Fin v → F) = 1 := by
  have hfilt :
      (Finset.univ.filter fun j : Fin v ↦ (Pi.single i a : Fin v → F) j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji
      simp [ha]
    · simp [hji]
  rw [hammingNorm, hfilt, Finset.card_singleton]

/-- The weight-one scheme `weightOneFHS v F` contains `v * (Fintype.card F - 1)` sequences. -/
theorem card_weightOneFHS (v : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F] :
    (weightOneFHS v F).card = v * (Fintype.card F - 1) := by
  let s : Finset (Fin v × F) := (Finset.univ : Finset (Fin v)) ×ˢ (Finset.univ.erase (0 : F))
  have hbij : (weightOneFHS v F).card = s.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ Pi.single p.1 p.2) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨_, hp2⟩
      exact mem_weightOneFHS.mpr
        (hammingNorm_single_of_ne_zero p.1 (Finset.mem_erase.mp hp2).1)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨_, hp₁0⟩
      have ha₁ : p₁.2 ≠ 0 := (Finset.mem_erase.mp hp₁0).1
      have hi : p₁.1 = p₂.1 := by
        by_contra hne
        have hval := congrFun heq p₁.1
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
        exact ha₁ hval
      have ha : p₁.2 = p₂.2 := by
        have hval := congrFun heq p₁.1
        simpa [hi] using hval
      exact Prod.ext hi ha
    · intro X hX
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (mem_weightOneFHS.mp hX)
      have hmem : ∀ j : Fin v, X j ≠ 0 ↔ j = i := by
        intro j
        have hj := Finset.ext_iff.mp hi j
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hj
      have hXi : X i ≠ 0 := (hmem i).mpr rfl
      refine ⟨(i, X i), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_univ i, Finset.mem_erase.mpr ⟨hXi, Finset.mem_univ (X i)⟩⟩
      · funext j
        by_cases hji : j = i
        · subst hji
          simp
        · rw [Pi.single_eq_of_ne hji]
          exact (not_not.mp (mt (hmem j).mp hji)).symm
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

/-- Over an alphabet `F` of cardinality `m`, `weightOneFHS v F` is a `(v, v * (m - 1), m)`-FHS. -/
theorem isFHS_weightOneFHS (v : ℕ) {m : ℕ} (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (hF : Fintype.card F = m) :
    IsFHS v (v * (m - 1)) m (weightOneFHS v F) := by
  rw [isFHS_iff, card_weightOneFHS, hF]
  exact ⟨rfl, rfl⟩

/-- The weight-one scheme `weightOneFHS v F` is `(w, 0)`-cover-free for every `w : ℕ`. -/
theorem isCoverFreeCode_weightOneFHS (v : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (w : ℕ) :
    (weightOneFHS v F).IsCoverFreeCode w 0 := by
  rw [← Finset.isCoverFreeCode_coe, coe_weightOneFHS]
  exact Set.isCoverFreeCode_hammingNorm_eq_one w

/-- The weight-one scheme `weightOneFHS v F` is `w`-frameproof for every `w : ℕ`. -/
theorem isFrameproofCode_weightOneFHS (v : ℕ) (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (w : ℕ) :
    (weightOneFHS v F : Set (Fin v → F)).IsFrameproofCode w := by
  rw [coe_weightOneFHS]
  exact Set.isFrameproofCode_hammingNorm_eq_one w

/-- Whenever `1 ≤ v` and `w < v * (Fintype.card F - 1)`, the worst-case `w`-throughput of
`weightOneFHS v F` is strictly positive. -/
theorem worstSchemeThroughput_weightOneFHS_pos {v w : ℕ} {F : Type*}
    [Fintype F] [Zero F] [DecidableEq F] (hv : 1 ≤ v) (hw : w < v * (Fintype.card F - 1)) :
    0 < worstSchemeThroughput w (weightOneFHS v F) :=
  (isCoverFreeCode_iff_lt_worstSchemeThroughput (isFHS_weightOneFHS v F rfl) hv hw).mp
    (isCoverFreeCode_weightOneFHS v F w)

/-- Whenever `1 ≤ v` and `w < v * (Fintype.card F - 1)`, the worst-case `w`-throughput of
`weightOneFHS v F` is at least `1 / v` (and in particular strictly positive). -/
theorem one_div_le_worstSchemeThroughput_weightOneFHS {v w : ℕ} {F : Type*}
    [Fintype F] [Zero F] [DecidableEq F] (hv : 1 ≤ v) (hw : w < v * (Fintype.card F - 1)) :
    1 / (v : ℝ) ≤ worstSchemeThroughput w (weightOneFHS v F) ∧
      0 < worstSchemeThroughput w (weightOneFHS v F) := by
  refine ⟨?_, worstSchemeThroughput_weightOneFHS_pos hv hw⟩
  have hw' : w < (weightOneFHS v F).card := by rw [card_weightOneFHS]; exact hw
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  have hcfc := isCoverFreeCode_iff_hammingGroupCorr_lt.mp (isCoverFreeCode_weightOneFHS v F w)
  rw [le_worstSchemeThroughput_iff hw']
  intro U hU X hX
  rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUcard⟩
  rcases Finset.mem_sdiff.mp hX with ⟨hXS, hXU⟩
  have hlt_real := hcfc U hUS hUcard X hXS hXU
  rw [sub_zero, one_mul] at hlt_real
  have hlt_nat : hammingGroupCorr X U < v := Nat.cast_lt.mp hlt_real
  have hle_sub : (hammingGroupCorr X U : ℝ) ≤ ((v - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  rw [Nat.cast_sub hv, Nat.cast_one] at hle_sub
  rw [seqThroughput_apply]
  have hdiv : (hammingGroupCorr X U : ℝ) / v ≤ ((v : ℝ) - 1) / v :=
    div_le_div_of_nonneg_right hle_sub hv_pos.le
  have hident : 1 - ((v : ℝ) - 1) / v = 1 / (v : ℝ) := by
    field_simp [hv_ne]
    ring
  linarith

/-- When `1 ≤ v`, `3 ≤ Fintype.card F`, and `1 ≤ w < v * (Fintype.card F - 1)`, the worst-case
`w`-throughput of `weightOneFHS v F` equals `1 / v`. -/
theorem worstSchemeThroughput_weightOneFHS_eq_one_div {v w : ℕ} {F : Type*}
    [Fintype F] [Zero F] [DecidableEq F] (hv : 1 ≤ v) (hm : 3 ≤ Fintype.card F)
    (hw1 : 1 ≤ w) (hw : w < v * (Fintype.card F - 1)) :
    worstSchemeThroughput w (weightOneFHS v F) = 1 / (v : ℝ) := by
  apply le_antisymm
  · have hw' : w < (weightOneFHS v F).card := by rw [card_weightOneFHS]; exact hw
    have hcard_nz : 2 ≤ ((Finset.univ : Finset F).erase 0).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((Finset.univ : Finset F).erase 0).card)
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    let i₀ : Fin v := ⟨0, hv⟩
    let X : Fin v → F := Pi.single i₀ a
    let Y : Fin v → F := Pi.single i₀ b
    have hX : X ∈ weightOneFHS v F :=
      mem_weightOneFHS.mpr (hammingNorm_single_of_ne_zero i₀ ha0)
    have hY : Y ∈ weightOneFHS v F :=
      mem_weightOneFHS.mpr (hammingNorm_single_of_ne_zero i₀ hb0)
    have hXY : X ≠ Y := by
      intro h
      have hval : (Pi.single i₀ a : Fin v → F) i₀ = (Pi.single i₀ b : Fin v → F) i₀ :=
        congrFun h i₀
      rw [Pi.single_eq_same, Pi.single_eq_same] at hval
      exact hab hval
    let R : Finset (Fin v → F) := ((weightOneFHS v F).erase X).erase Y
    have hRcard : w - 1 ≤ R.card := by
      have hYX : Y ∈ (weightOneFHS v F).erase X :=
        Finset.mem_erase.mpr ⟨hXY.symm, hY⟩
      rw [Finset.card_erase_of_mem hYX, Finset.card_erase_of_mem hX, card_weightOneFHS]
      omega
    obtain ⟨U', hU'R, hU'card⟩ := Finset.exists_subset_card_eq hRcard
    let U : Finset (Fin v → F) := insert Y U'
    have hYU' : Y ∉ U' := fun h ↦ (Finset.mem_erase.mp (hU'R h)).1 rfl
    have hUcard : U.card = w := by
      rw [Finset.card_insert_of_notMem hYU', hU'card]
      omega
    have hUS : U ⊆ weightOneFHS v F := by
      refine Finset.insert_subset hY ?_
      intro Z hZ
      exact Finset.erase_subset X _ (Finset.erase_subset Y _ (hU'R hZ))
    have hXU : X ∉ U := by
      rw [Finset.mem_insert]
      rintro (hEq | hZ)
      · exact hXY hEq
      · exact (Finset.mem_erase.mp (Finset.erase_subset Y _ (hU'R hZ))).1 rfl
    have hdistXY : hammingDist X Y = 1 := by
      have hfilt : (Finset.univ.filter fun j : Fin v ↦ X j ≠ Y j) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i₀
        · subst hji
          simp [X, Y, hab]
        · simp [X, Y, hji]
      rw [hammingDist, hfilt, Finset.card_singleton]
    have hcorr_ge : v - 1 ≤ hammingGroupCorr X U := by
      have hmono := hammingGroupCorr_mono X (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_self Y U'))
      rwa [hammingGroupCorr_singleton, hdistXY] at hmono
    have hcorr_lt : hammingGroupCorr X U < v := by
      have hlt := isCoverFreeCode_iff_hammingGroupCorr_lt.mp
        (isCoverFreeCode_weightOneFHS v F w) U hUS hUcard X hX hXU
      rw [sub_zero, one_mul] at hlt
      exact Nat.cast_lt.mp hlt
    have hcorr_eq : hammingGroupCorr X U = v - 1 := by omega
    have hv_ne : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
    have hseq : seqThroughput X U = 1 / (v : ℝ) := by
      rw [seqThroughput_apply, hcorr_eq, Nat.cast_sub hv, Nat.cast_one]
      field_simp [hv_ne]
      ring
    by_contra! hgt
    have hlt_seq := (lt_worstSchemeThroughput_iff hw').mp hgt U hUS hUcard X hX hXU
    rw [hseq] at hlt_seq
    exact lt_irrefl _ hlt_seq
  · exact (one_div_le_worstSchemeThroughput_weightOneFHS hv hw).1

/-- In the multi-interferer regime `2 ≤ w` (`w > 1`) with `w < v * (Fintype.card F - 1)`, the
worst-case `w`-throughput of `weightOneFHS v F` equals `1 / v` over every finite alphabet `F`
(including the binary case `Fintype.card F = 2`). -/
theorem worstSchemeThroughput_weightOneFHS_eq_one_div_of_two_le {v w : ℕ} {F : Type*}
    [Fintype F] [Zero F] [DecidableEq F] (hw2 : 2 ≤ w) (hw : w < v * (Fintype.card F - 1)) :
    worstSchemeThroughput w (weightOneFHS v F) = 1 / (v : ℝ) := by
  have hv : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · simp at hw
    · omega
  by_cases hm3 : 3 ≤ Fintype.card F
  · exact worstSchemeThroughput_weightOneFHS_eq_one_div hv hm3 (by omega) hw
  · have hm2 : Fintype.card F = 2 := by
      have hm_gt1 : 1 < Fintype.card F := by
        by_contra hle
        have hsub0 : Fintype.card F - 1 = 0 := by omega
        rw [hsub0, Nat.mul_zero] at hw
        omega
      omega
    have hv3 : 3 ≤ v := by rw [hm2] at hw; omega
    apply le_antisymm _ (one_div_le_worstSchemeThroughput_weightOneFHS hv hw).1
    have hw' : w < (weightOneFHS v F).card := by rw [card_weightOneFHS]; exact hw
    have hcard_nz : ((Finset.univ : Finset F).erase 0).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, hm2]
    obtain ⟨a, ha_sing⟩ := Finset.card_eq_one.mp hcard_nz
    have ha0 : a ≠ 0 :=
      (Finset.mem_erase.mp (ha_sing ▸ Finset.mem_singleton_self a)).1
    let i₀ : Fin v := ⟨0, by omega⟩
    let i₁ : Fin v := ⟨1, by omega⟩
    let i₂ : Fin v := ⟨2, by omega⟩
    let X : Fin v → F := Pi.single i₀ a
    let Y₁ : Fin v → F := Pi.single i₁ a
    let Y₂ : Fin v → F := Pi.single i₂ a
    have hX : X ∈ weightOneFHS v F := mem_weightOneFHS.mpr (hammingNorm_single_of_ne_zero i₀ ha0)
    have hY₁ : Y₁ ∈ weightOneFHS v F := mem_weightOneFHS.mpr (hammingNorm_single_of_ne_zero i₁ ha0)
    have hY₂ : Y₂ ∈ weightOneFHS v F := mem_weightOneFHS.mpr (hammingNorm_single_of_ne_zero i₂ ha0)
    have hne01 : X ≠ Y₁ := fun h ↦ ha0 (by simpa [X, Y₁, i₀, i₁] using congrFun h i₀)
    have hne02 : X ≠ Y₂ := fun h ↦ ha0 (by simpa [X, Y₂, i₀, i₂] using congrFun h i₀)
    have hne12 : Y₁ ≠ Y₂ := fun h ↦ ha0 (by simpa [Y₁, Y₂, i₁, i₂] using congrFun h i₁)
    let R : Finset (Fin v → F) := (((weightOneFHS v F).erase X).erase Y₁).erase Y₂
    have hRcard : w - 2 ≤ R.card := by
      have hw_v : w < v := by rw [hm2] at hw; simpa using hw
      have hY₁e : Y₁ ∈ (weightOneFHS v F).erase X := Finset.mem_erase.mpr ⟨hne01.symm, hY₁⟩
      have hY₂e : Y₂ ∈ ((weightOneFHS v F).erase X).erase Y₁ :=
        Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_erase.mpr ⟨hne02.symm, hY₂⟩⟩
      rw [Finset.card_erase_of_mem hY₂e, Finset.card_erase_of_mem hY₁e,
        Finset.card_erase_of_mem hX, card_weightOneFHS, hm2]
      omega
    obtain ⟨U', hU'R, hU'card⟩ := Finset.exists_subset_card_eq hRcard
    let U : Finset (Fin v → F) := insert Y₁ (insert Y₂ U')
    have hY₂_not : Y₂ ∉ U' := fun h ↦ (Finset.mem_erase.mp (hU'R h)).1 rfl
    have hY₁_not : Y₁ ∉ insert Y₂ U' := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hne12, fun h ↦ (Finset.mem_erase.mp (Finset.erase_subset Y₂ _ (hU'R h))).1 rfl⟩
    have hUcard : U.card = w := by
      rw [Finset.card_insert_of_notMem hY₁_not, Finset.card_insert_of_notMem hY₂_not, hU'card]
      omega
    have hUS : U ⊆ weightOneFHS v F :=
      Finset.insert_subset hY₁ (Finset.insert_subset hY₂ fun Z hZ ↦
        Finset.erase_subset X _ (Finset.erase_subset Y₁ _ (Finset.erase_subset Y₂ _ (hU'R hZ))))
    have hXU : X ∉ U := by
      simp only [U, Finset.mem_insert]
      rintro (hEq | hEq | hZ)
      · exact hne01 hEq
      · exact hne02 hEq
      · exact (Finset.mem_erase.mp
          (Finset.erase_subset Y₁ _ (Finset.erase_subset Y₂ _ (hU'R hZ)))).1 rfl
    have hcorr_ge : v - 1 ≤ hammingGroupCorr X U := by
      have hsub : (Finset.univ.erase i₀ : Finset (Fin v)) ⊆
          Finset.univ.filter (fun t : Fin v ↦ ∃ Y ∈ U, X t = Y t) := by
        intro t ht
        have hti₀ : t ≠ i₀ := (Finset.mem_erase.mp ht).1
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ t, ?_⟩
        by_cases hti₁ : t = i₁
        · refine ⟨Y₂, Finset.mem_insert_of_mem (Finset.mem_insert_self Y₂ U'), ?_⟩
          have ht2 : t ≠ i₂ := by
            rw [hti₁]
            intro hEq
            have hval := congrArg Fin.val hEq
            dsimp [i₁, i₂] at hval
            omega
          simp [X, Y₂, Pi.single_eq_of_ne hti₀, Pi.single_eq_of_ne ht2]
        · refine ⟨Y₁, Finset.mem_insert_self Y₁ _, ?_⟩
          simp [X, Y₁, Pi.single_eq_of_ne hti₀, Pi.single_eq_of_ne hti₁]
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        ← hammingGroupCorr_apply] at hle
    have hcorr_lt : hammingGroupCorr X U < v := by
      have hlt := isCoverFreeCode_iff_hammingGroupCorr_lt.mp
        (isCoverFreeCode_weightOneFHS v F w) U hUS hUcard X hX hXU
      rw [sub_zero, one_mul] at hlt
      exact Nat.cast_lt.mp hlt
    have hcorr_eq : hammingGroupCorr X U = v - 1 := by omega
    have hv_ne : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr hv).ne'
    have hseq : seqThroughput X U = 1 / (v : ℝ) := by
      rw [seqThroughput_apply, hcorr_eq, Nat.cast_sub hv, Nat.cast_one]
      field_simp [hv_ne]
      ring
    by_contra! hgt
    have hlt_seq := (lt_worstSchemeThroughput_iff hw').mp hgt U hUS hUcard X hX hXU
    rw [hseq] at hlt_seq
    exact lt_irrefl _ hlt_seq

/-! ### Minimum-Distance Cover-Free Criterion and Throughput Corollary -/

/-- Theorem 4.4 (`main.tex:677-679`), Staddon-Stinson-Wei minimum-distance theorem for
`(v, k, m; d)`-codes: if `1 ≤ w` and `v * (1 - 1 / w ^ 2) < d`, then `S` is a `(w, 1 - 1 / w)`-
cover-free code. -/
theorem isCoverFreeCode_of_isFHSCode_hammingMinDist_gt {v k m d w : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHSCode v k m d S) (hw : 1 ≤ w)
    (hd : (v : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < d) :
    S.IsCoverFreeCode w (1 - 1 / (w : ℝ)) := by
  apply Finset.isCoverFreeCode_of_hammingMinDist_gt hw
  simpa [Fintype.card_fin, hS.hammingMinDist_eq] using hd

/-- Corollary 4.5 (`main.tex:683-687`), throughput corollary of Theorem 4.4: a `(v, k, m; d)`-code
`S` with `1 ≤ v`, `1 ≤ w < k`, and `v * (1 - 1 / w ^ 2) < d` has worst-case `w`-throughput
strictly greater than `1 - 1 / w`. -/
theorem lt_worstSchemeThroughput_of_isFHSCode_hammingMinDist_gt {v k m d w : ℕ}
    {F : Type*} [Fintype F] [DecidableEq F] {S : Finset (Fin v → F)}
    (hS : IsFHSCode v k m d S) (hv : 1 ≤ v) (hw1 : 1 ≤ w) (hwk : w < k)
    (hd : (v : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < d) :
    1 - 1 / (w : ℝ) < worstSchemeThroughput w S :=
  (isCoverFreeCode_iff_lt_worstSchemeThroughput hS.isFHS hv hwk).mp
    (isCoverFreeCode_of_isFHSCode_hammingMinDist_gt hS hw1 hd)

/-! ### Reed-Solomon Cover-Free Frequency Hopping Scheme and Degree-Bound Counterexample -/

/-- Example 4.6 (`main.tex:689-695`): the Reed-Solomon frequency hopping scheme
`reedSolomonFHS α degBound` of length `v` over a finite field `F`, defined as the finite set of
codewords in `TauCeti.reedSolomonCode α degBound`. -/
noncomputable def reedSolomonFHS {v : ℕ} {F : Type*} [Field F] [Fintype F]
    (α : Fin v → F) (degBound : ℕ) : Finset (Fin v → F) :=
  (Set.toFinite (TauCeti.reedSolomonCode α degBound : Set (Fin v → F))).toFinset

/-- Definitional unfolding of `reedSolomonFHS`. -/
theorem reedSolomonFHS_def {v : ℕ} {F : Type*} [Field F] [Fintype F]
    (α : Fin v → F) (degBound : ℕ) :
    reedSolomonFHS α degBound =
      (Set.toFinite (TauCeti.reedSolomonCode α degBound : Set (Fin v → F))).toFinset := by
  rfl

/-- A word `X` belongs to `reedSolomonFHS α degBound` if and only if `X` is the evaluation along `α`
of a polynomial over `F` of degree strictly less than `degBound`. -/
@[simp]
theorem mem_reedSolomonFHS {v degBound : ℕ} {F : Type*} [Field F] [Fintype F]
    {α : Fin v → F} {X : Fin v → F} :
    X ∈ reedSolomonFHS α degBound ↔
      ∃ f : Polynomial F, f ∈ Polynomial.degreeLT F degBound ∧ ∀ i : Fin v, f.eval (α i) = X i := by
  rw [reedSolomonFHS_def, Set.Finite.mem_toFinset, SetLike.mem_coe, TauCeti.mem_reedSolomonCode]

/-- Coercing `reedSolomonFHS α degBound` to `Set (Fin v → F)` recovers the carrier set of
`TauCeti.reedSolomonCode α degBound`. -/
@[simp]
theorem coe_reedSolomonFHS {v : ℕ} {F : Type*} [Field F] [Fintype F]
    (α : Fin v → F) (degBound : ℕ) :
    (reedSolomonFHS α degBound : Set (Fin v → F)) =
      (TauCeti.reedSolomonCode α degBound : Set (Fin v → F)) :=
  Set.Finite.coe_toFinset _

/-- When `α : Fin v → F` is injective and `degBound ≤ v`, `reedSolomonFHS α degBound` has
cardinality `(Fintype.card F) ^ degBound`. -/
theorem card_reedSolomonFHS {v degBound : ℕ} {F : Type*} [Field F] [Fintype F]
    {α : Fin v → F} (hα : Function.Injective α) (hd : degBound ≤ v) :
    (reedSolomonFHS α degBound).card = (Fintype.card F) ^ degBound := by
  have hd' : degBound ≤ Fintype.card (Fin v) := by simpa using hd
  let e : (Fin degBound → F) ≃ TauCeti.reedSolomonCode α degBound :=
    ((Polynomial.degreeLTEquiv F degBound).symm.toEquiv.trans
      (TauCeti.grsEncodingEquiv hα 1 hd').toEquiv).trans
      (Equiv.cast (congrArg (fun C : Submodule F (Fin v → F) ↦ ↥C)
        (TauCeti.reedSolomonCode_def α degBound).symm))
  calc
    (reedSolomonFHS α degBound).card
      = (reedSolomonFHS α degBound : Set (Fin v → F)).ncard := (Set.ncard_coe_finset _).symm
    _ = (TauCeti.reedSolomonCode α degBound : Set (Fin v → F)).ncard := by rw [coe_reedSolomonFHS]
    _ = Nat.card (TauCeti.reedSolomonCode α degBound) :=
      (Nat.card_coe_set_eq (TauCeti.reedSolomonCode α degBound : Set (Fin v → F))).symm
    _ = Nat.card (Fin degBound → F) := (Nat.card_congr e).symm
    _ = Fintype.card (Fin degBound → F) := Nat.card_eq_fintype_card
    _ = (Fintype.card F) ^ degBound := by simp

/-- For injective `α : Fin v → F` and `1 ≤ degBound ≤ v`, `reedSolomonFHS α degBound` is a
`(v, m ^ degBound, m; v - degBound + 1)`-code over `F` of size `m`. -/
theorem isFHSCode_reedSolomonFHS {v m degBound : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α)
    (hd1 : 1 ≤ degBound) (hd : degBound ≤ v) :
    IsFHSCode v (m ^ degBound) m (v - degBound + 1) (reedSolomonFHS α degBound) := by
  rw [isFHSCode_iff, isFHS_iff, card_reedSolomonFHS hα hd, hF, coe_reedSolomonFHS,
    TauCeti.hammingMinDist_reedSolomonCode hα hd1 (by simpa using hd), Fintype.card_fin]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

private lemma ceil_div_sq_bounds {v w : ℕ} (hv : 2 ≤ v) (hw : 2 ≤ w) :
    1 ≤ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ ∧ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ ≤ v ∧
      (v : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < ((v - ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
  have hv_pos : (0 : ℝ) < v := by positivity
  have hw_ge : (2 : ℝ) ≤ w := Nat.ofNat_le_cast.mpr hw
  have hw_sq_ge : (4 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
  have hw_sq_pos : (0 : ℝ) < (w : ℝ) ^ 2 := by positivity
  have hpos_div : 0 < (v : ℝ) / (w : ℝ) ^ 2 := div_pos hv_pos hw_sq_pos
  have ht1 : 1 ≤ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ := Nat.ceil_pos.mpr hpos_div
  have hdiv_le : (v : ℝ) / (w : ℝ) ^ 2 ≤ v :=
    div_le_self hv_pos.le (by linarith)
  have htv : ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ ≤ v := Nat.ceil_le.mpr hdiv_le
  have ht_lt : (⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ : ℝ) < (v : ℝ) / (w : ℝ) ^ 2 + 1 :=
    Nat.ceil_lt_add_one hpos_div.le
  have hd_gt :
      (v : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < ((v - ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub htv, Nat.cast_one]
    have hmul : (v : ℝ) * (1 - 1 / (w : ℝ) ^ 2) = (v : ℝ) - (v : ℝ) / (w : ℝ) ^ 2 := by ring
    linarith
  exact ⟨ht1, htv, hd_gt⟩

/-- With degree bound `⌈v / w ^ 2⌉₊`, `reedSolomonFHS α ⌈v / w ^ 2⌉₊` is a
`(v, m ^ ⌈v / w ^ 2⌉₊, m; v - ⌈v / w ^ 2⌉₊ + 1)`-code whenever `2 ≤ v`, `2 ≤ w`, and `α` is
injective. -/
theorem isFHSCode_reedSolomonFHS_ceil_div_sq {v m w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hv : 2 ≤ v) (hw : 2 ≤ w)
    (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α) :
    IsFHSCode v (m ^ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) m (v - ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ + 1)
      (reedSolomonFHS α ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) := by
  obtain ⟨ht1, htv, _⟩ := ceil_div_sq_bounds hv hw
  exact isFHSCode_reedSolomonFHS hF hα ht1 htv

/-- Example 4.6 (`main.tex:689-695`): with degree bound `⌈v / w ^ 2⌉₊`,
`reedSolomonFHS α ⌈v / w ^ 2⌉₊` is a `(w, 1 - 1 / w)`-cover-free code whenever `2 ≤ v`, `2 ≤ w`,
and `α : Fin v → F` is injective. -/
theorem isCoverFreeCode_reedSolomonFHS_ceil_div_sq {v w : ℕ} {F : Type*}
    [Field F] [Fintype F] (hv : 2 ≤ v) (hw : 2 ≤ w)
    {α : Fin v → F} (hα : Function.Injective α) :
    (reedSolomonFHS α ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊).IsCoverFreeCode w (1 - 1 / (w : ℝ)) := by
  classical
  obtain ⟨_, _, hd_gt⟩ := ceil_div_sq_bounds hv hw
  exact isCoverFreeCode_of_isFHSCode_hammingMinDist_gt
    (isFHSCode_reedSolomonFHS_ceil_div_sq hv hw rfl hα) (by omega) hd_gt

/-- With degree bound `⌈v / w ^ 2⌉₊`, `reedSolomonFHS α ⌈v / w ^ 2⌉₊` has worst-case `w`-throughput
strictly exceeding `1 - 1 / w` whenever `2 ≤ v`, `2 ≤ w`, `α` is injective, and
`w < m ^ ⌈v / w ^ 2⌉₊`. -/
theorem lt_worstSchemeThroughput_reedSolomonFHS_ceil_div_sq {v m w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hv : 2 ≤ v) (hw : 2 ≤ w)
    (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α)
    (hwk : w < m ^ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) :
    1 - 1 / (w : ℝ) < worstSchemeThroughput w (reedSolomonFHS α ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) := by
  obtain ⟨_, _, hd_gt⟩ := ceil_div_sq_bounds hv hw
  exact lt_worstSchemeThroughput_of_isFHSCode_hammingMinDist_gt
    (isFHSCode_reedSolomonFHS_ceil_div_sq hv hw hF hα) (by omega) (by omega) hwk hd_gt

/-- Convenience throughput corollary when `w < m`: since `1 ≤ ⌈v / w ^ 2⌉₊`, `w < m` implies
`w < m ^ ⌈v / w ^ 2⌉₊`, so `reedSolomonFHS α ⌈v / w ^ 2⌉₊` has worst-case `w`-throughput strictly
greater than `1 - 1 / w`. -/
theorem lt_worstSchemeThroughput_reedSolomonFHS_ceil_div_sq_of_lt_card {v m w : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] (hv : 2 ≤ v) (hw : 2 ≤ w)
    (hF : Fintype.card F = m) {α : Fin v → F} (hα : Function.Injective α) (hwm : w < m) :
    1 - 1 / (w : ℝ) < worstSchemeThroughput w (reedSolomonFHS α ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) := by
  obtain ⟨ht1, _, _⟩ := ceil_div_sq_bounds hv hw
  have hm_le : m ≤ m ^ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ :=
    Nat.le_self_pow (by omega) m
  exact lt_worstSchemeThroughput_reedSolomonFHS_ceil_div_sq hv hw hF hα
    (lt_of_lt_of_le hwm hm_le)

/-- Existence form over any finite field `F` of cardinality `m ≥ v`: `m` is a prime power and there
exist `v` distinct evaluation points `α : Fin v → F` making `reedSolomonFHS α ⌈v / w ^ 2⌉₊` a
`(v, m ^ ⌈v / w ^ 2⌉₊, m; v - ⌈v / w ^ 2⌉₊ + 1)`-code and a `(w, 1 - 1 / w)`-cover-free code. -/
theorem exists_reedSolomonFHS_ceil_div_sq {v m w : ℕ} (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] (hv : 2 ≤ v) (hw : 2 ≤ w)
    (hF : Fintype.card F = m) (hm : v ≤ m) :
    IsPrimePow m ∧
      ∃ α : Fin v → F, Function.Injective α ∧
        IsFHSCode v (m ^ ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) m (v - ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊ + 1)
          (reedSolomonFHS α ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊) ∧
        (reedSolomonFHS α ⌈(v : ℝ) / (w : ℝ) ^ 2⌉₊).IsCoverFreeCode w (1 - 1 / (w : ℝ)) := by
  have hp : IsPrimePow m := hF ▸ FiniteField.isPrimePow_card F
  let e : Fin m ≃ F := (Fintype.equivFinOfCardEq hF).symm
  let α : Fin v → F := fun i ↦ e (Fin.castLE hm i)
  have hα : Function.Injective α := e.injective.comp (Fin.castLE_injective hm)
  exact ⟨hp, α, hα, isFHSCode_reedSolomonFHS_ceil_div_sq hv hw hF hα,
    isCoverFreeCode_reedSolomonFHS_ceil_div_sq hv hw hα⟩

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the concrete Reed-Solomon
counterexample without leaking a global instance. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Explicit counterexample over `ZMod 5` (`m = 5`, `v = 4`, `w = 2`, evaluation locus
`α i = (i : ZMod 5)`) showing that the un-squared Reed-Solomon degree bound `⌈v / w⌉₊ = 2` in
Example 4.6 (`main.tex:691-694`) yields `25 ≠ 5 ^ ⌈4 / 2 ^ 2⌉₊` codewords and fails to be
`(2, 1 - 1 / 2)`-cover-free. -/
theorem counterexample_reedSolomonFHS_ceil_div_w :
    let α : Fin 4 → ZMod 5 := fun i ↦ (i.1 : ZMod 5)
    IsPrimePow 5 ∧
      Fintype.card (ZMod 5) = 5 ∧
      Function.Injective α ∧
      ⌈(4 : ℝ) / (2 : ℝ)⌉₊ = 2 ∧
      (reedSolomonFHS α ⌈(4 : ℝ) / (2 : ℝ)⌉₊).card = 25 ∧
      (reedSolomonFHS α ⌈(4 : ℝ) / (2 : ℝ)⌉₊).card ≠ 5 ^ ⌈(4 : ℝ) / (2 : ℝ) ^ 2⌉₊ ∧
      ¬ (reedSolomonFHS α ⌈(4 : ℝ) / (2 : ℝ)⌉₊).IsCoverFreeCode 2 (1 - 1 / (2 : ℝ)) := by
  intro α
  have hp : IsPrimePow 5 := Nat.Prime.isPrimePow (by decide)
  have hcard5 : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hα : Function.Injective α := by decide
  have hceil_w : ⌈(4 : ℝ) / (2 : ℝ)⌉₊ = 2 := by
    have hdiv : (4 : ℝ) / (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hdiv, Nat.ceil_natCast]
  have hceil_sq : ⌈(4 : ℝ) / (2 : ℝ) ^ 2⌉₊ = 1 := by
    have hdiv : (4 : ℝ) / (2 : ℝ) ^ 2 = ((1 : ℕ) : ℝ) := by norm_num
    rw [hdiv, Nat.ceil_natCast]
  have hcard_rs : (reedSolomonFHS α ⌈(4 : ℝ) / (2 : ℝ)⌉₊).card = 25 := by
    rw [hceil_w, card_reedSolomonFHS hα (by omega), hcard5]
    norm_num
  have hne_pow :
      (reedSolomonFHS α ⌈(4 : ℝ) / (2 : ℝ)⌉₊).card ≠ 5 ^ ⌈(4 : ℝ) / (2 : ℝ) ^ 2⌉₊ := by
    rw [hcard_rs, hceil_sq]
    omega
  refine ⟨hp, hcard5, hα, hceil_w, hcard_rs, hne_pow, ?_⟩
  rw [hceil_w, Finset.isCoverFreeCode_iff]
  intro hcfc
  let z : Fin 4 → ZMod 5 := ![0, 0, 0, 0]
  let y₁ : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
  let y₂ : Fin 4 → ZMod 5 := ![4, 0, 1, 2]
  let U : Finset (Fin 4 → ZMod 5) := {y₁, y₂}
  have hz : z ∈ reedSolomonFHS α 2 := by
    rw [mem_reedSolomonFHS]
    exact ⟨0, Submodule.zero_mem _, fun i ↦ by fin_cases i <;> simp [z, α]⟩
  have hX_deg : (Polynomial.X : Polynomial (ZMod 5)) ∈ Polynomial.degreeLT (ZMod 5) 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]
    decide
  have h1_deg : (1 : Polynomial (ZMod 5)) ∈ Polynomial.degreeLT (ZMod 5) 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
    decide
  have hy₁ : y₁ ∈ reedSolomonFHS α 2 := by
    rw [mem_reedSolomonFHS]
    exact ⟨Polynomial.X, hX_deg, fun i ↦ by fin_cases i <;> simp [y₁, α]⟩
  have hy₂ : y₂ ∈ reedSolomonFHS α 2 := by
    rw [mem_reedSolomonFHS]
    refine ⟨Polynomial.X - 1, Submodule.sub_mem _ hX_deg h1_deg, fun i ↦ ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases i <;> decide
  have hUS : U ⊆ reedSolomonFHS α 2 := by
    intro w hwU
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hwU
    rcases hwU with rfl | rfl
    · exact hy₁
    · exact hy₂
  have hUcard : U.card = 2 := by decide
  have hzU : z ∉ U := by decide
  have hagree : (Finset.coordAgreement z U).card = 2 := by
    rw [Finset.coordAgreement_def]
    decide
  have hlt := hcfc U hUS hUcard z hz hzU
  rw [hagree, Fintype.card_fin] at hlt
  linarith

/-- Concrete non-vacuity witness for the Staddon-Stinson-Wei minimum-distance criterion and
worst-case `2`-throughput bound: the `(4, 3, 3; 4)` ternary repetition code over `ZMod 3`
satisfies `IsFHSCode 4 3 3 4`, is `(2, 1 / 2)`-cover-free, and has worst-case `2`-throughput
strictly greater than `1 / 2`. -/
theorem exists_isFHSCode_coverFree_throughput_witness :
    ∃ (S : Finset (Fin 4 → ZMod 3)),
      IsFHSCode 4 3 3 4 S ∧
      S.IsCoverFreeCode 2 (1 - 1 / (2 : ℝ)) ∧
      1 - 1 / (2 : ℝ) < worstSchemeThroughput 2 S := by
  let S : Finset (Fin 4 → ZMod 3) := {![0, 0, 0, 0], ![1, 1, 1, 1], ![2, 2, 2, 2]}
  have hS_card : S.card = 3 := by decide
  have hS : IsFHSCode 4 3 3 4 S := by
    rw [isFHSCode_iff, isFHS_iff]
    refine ⟨⟨ZMod.card 3, hS_card⟩, le_antisymm ?_ ?_⟩
    · simpa using (Set.hammingMinDist_le_card (C := (S : Set (Fin 4 → ZMod 3))))
    · have hnt : (S : Set (Fin 4 → ZMod 3)).Nontrivial :=
        ⟨![0, 0, 0, 0], by simp [S], ![1, 1, 1, 1], by simp [S], by decide⟩
      rw [Set.le_hammingMinDist_iff hnt]
      intro x hx y hy hxy
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact (hxy rfl).elim | decide
  have hd : (4 : ℝ) * (1 - 1 / (2 : ℝ) ^ 2) < (4 : ℕ) := by norm_num
  exact ⟨S, hS, isCoverFreeCode_of_isFHSCode_hammingMinDist_gt hS (by decide) hd,
    lt_worstSchemeThroughput_of_isFHSCode_hammingMinDist_gt hS (by decide) (by decide) (by decide)
      hd⟩

end Papers.arxiv_1508_02570
