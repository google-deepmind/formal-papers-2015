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
public import Papers.arxiv_1508_02570.JammingResistance
import Mathlib.Tactic.NormNum

/-!
# Prime-Field Reed-Solomon Frequency Hopping Schemes and Performance Verification

This module formalizes prime-length Reed-Solomon frequency hopping schemes `reedSolomonZMod p t'`,
proves their joint `(p, p ^ t', p; p - t' + 1)`-MDS, `(w, α)`-cover-free, worst-case `w`-throughput,
and `t'`-slot adaptive-jamming resistance guarantees (`main.tex:689-695, 841-845`), and retains
numerical verification of all 12 parameter rows over prime frequency libraries of sizes `23`, `37`,
`59`, and `79` from the earlier `v1` preprint revision.

## Main declarations

* `Papers.arxiv_1508_02570.reedSolomonZMod`,
  `Papers.arxiv_1508_02570.reedSolomon_prime_throughput_and_jamming`:
  prime-field Reed-Solomon frequency hopping scheme over `ZMod p` and master joint throughput and
  jamming-resistance theorem (Example 4.6 and Section 4.1, `main.tex:689-695, 841-845`).
* `Papers.arxiv_1508_02570.reedSolomonZMod_performance_23_3` ..
  `Papers.arxiv_1508_02570.reedSolomonZMod_performance_79_4`:
  complete verification of all 12 `(p, p ^ t', p)` performance rows for `p ∈ {23, 37, 59, 79}`
  (from Table 2 of the earlier `v1` preprint revision).

## Source correspondence

* Mwawi M. Nyirenda, Siaw-Lynn Ng, and Keith M. Martin, *A Combinatorial Model of Interference
  in Frequency Hopping Schemes*, `arXiv:1508.02570v1` (`main.tex`, lines 689–695 and 841–845,
  Section 4 and Section 4.1):
  * Example 4.6 (`main.tex:689-695`) and MDS/OA/cover-free discussion (`main.tex:841-845`):
    Reed-Solomon codes as simultaneous MDS codes, orthogonal arrays, and cover-free codes.
  * The 12 concrete parameter rows over `p ∈ {23, 37, 59, 79}` formalize the numerical table from
    the earlier `v1` preprint revision (omitted from `v2`) and are retained.

## Formalization notes

* The 12 numerical instances
  `reedSolomonZMod_performance_23_3` .. `reedSolomonZMod_performance_79_4`
  verify Table 2 from the earlier `v1` preprint revision (which was removed in `v2`) as concrete
  applications of `reedSolomon_prime_throughput_and_jamming`.

## Axiom footprint

All declarations in this module use only standard Lean axioms.
-/

public section

namespace Finset
export PaperLib.Finset (IsCoverFreeCode)
end Finset

namespace Papers.arxiv_1508_02570

open PaperLib

/-! ### Prime-Field Reed-Solomon Schemes and Performance Table Verification -/

/-- The `(p, p ^ t', p)`-Reed-Solomon frequency hopping scheme over `ZMod p` (`main.tex:689-695,
841-845`), formed by evaluating polynomials of degree `< t'` at `(0, 1, ..., p - 1)`. -/
noncomputable def reedSolomonZMod (p t' : ℕ) [Fact (Nat.Prime p)] :
    Finset (Fin p → ZMod p) := by
  classical
  exact (TauCeti.reedSolomonCode (fun i : Fin p ↦ (i.1 : ZMod p)) t' :
    Set (Fin p → ZMod p)).toFinset

@[simp]
theorem mem_reedSolomonZMod_iff {p t' : ℕ} [Fact (Nat.Prime p)] {X : Fin p → ZMod p} :
    X ∈ reedSolomonZMod p t' ↔
      X ∈ TauCeti.reedSolomonCode (fun i : Fin p ↦ (i.1 : ZMod p)) t' := by
  classical
  simp [reedSolomonZMod]

@[simp]
theorem coe_reedSolomonZMod (p t' : ℕ) [Fact (Nat.Prime p)] :
    ((reedSolomonZMod p t' : Finset (Fin p → ZMod p)) : Set (Fin p → ZMod p)) =
      (TauCeti.reedSolomonCode (fun i : Fin p ↦ (i.1 : ZMod p)) t' : Set (Fin p → ZMod p)) := by
  ext X
  exact mem_reedSolomonZMod_iff

private lemma injective_fin_natCast_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    Function.Injective (fun i : Fin p ↦ (i.1 : ZMod p)) := by
  intro i j hij
  dsimp only at hij
  apply Fin.ext
  have hi : ((i.1 : ZMod p)).val = i.1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
  have hj : ((j.1 : ZMod p)).val = j.1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
  rw [← hi, ← hj, hij]

/-- Master theorem for prime-length Reed-Solomon frequency hopping schemes `reedSolomonZMod p t'`
(Example 4.6 and Section 4.1, `main.tex:689-695, 841-845`): whenever `1 ≤ t' ≤ p`,
`w + 1 ≤ p - 1`, and `(w * (t' - 1) : ℝ) < (1 - α) * p`, the scheme is a
`(p, p ^ t', p; p - t' + 1)`-MDS code, a `(w, α)`-cover-free code with worst-case `w`-throughput
strictly exceeding `α`, and resists active-sequence identification by any `(1 / p, 1 / p)`-adaptive
jammer for at least `t'` time slots. -/
theorem reedSolomon_prime_throughput_and_jamming {p t' w : ℕ} [Fact (Nat.Prime p)]
    (ht1 : 1 ≤ t') (ht : t' ≤ p) (hw_bd : w + 1 ≤ p - 1)
    {α : ℝ} (hα : (w * (t' - 1) : ℝ) < (1 - α) * p) :
    IsFHSCode p (p ^ t') p (p - t' + 1) (reedSolomonZMod p t') ∧
      (reedSolomonZMod p t').IsCoverFreeCode w α ∧
      α < worstSchemeThroughput w (reedSolomonZMod p t') ∧
      (∀ active ⊆ reedSolomonZMod p t', active.card = w + 1 →
        ∀ t < t', ∀ c : Fin p → ZMod p,
          1 < (jammerSearchSpace (reedSolomonZMod p t') active c t).card ∧
          ∀ X : Fin p → ZMod p, ∃ active' ⊆ reedSolomonZMod p t',
            active'.card = w + 1 ∧ X ∉ active' ∧
            ∀ s : Fin p, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hα_inj := injective_fin_natCast_zmod p
  have ht_fin : t' ≤ Fintype.card (Fin p) := by simpa using ht
  have hMDS : TauCeti.IsMDS (TauCeti.reedSolomonCode (fun i : Fin p ↦ (i.1 : ZMod p)) t') :=
    TauCeti.isMDS_reedSolomonCode hα_inj ht1 ht_fin
  have hrank :
      Module.finrank (ZMod p) (TauCeti.reedSolomonCode (fun i : Fin p ↦ (i.1 : ZMod p)) t') =
        t' :=
    TauCeti.finrank_reedSolomonCode hα_inj ht_fin
  have hOA : (reedSolomonZMod p t').IsOrthogonalArray t' 1 := by
    rw [Finset.isOrthogonalArray_def, coe_reedSolomonZMod]
    have h := Set.isOrthogonalArray_of_isMDS hMDS
    rwa [hrank] at h
  have hCode : IsFHSCode p (p ^ t') p (p - t' + 1) (reedSolomonZMod p t') :=
    (isOrthogonalArray_one_iff_isFHSCode_mds (ZMod.card p) hp2 ht1 ht).mp hOA
  have hagree_le : ∀ P ⊆ reedSolomonZMod p t', P.card = w →
      ∀ z ∈ reedSolomonZMod p t', z ∉ P →
        (Finset.coordAgreement z P).card ≤ w * (t' - 1) := by
    intro P hPS hPcard z hzS hzP
    have hterm : ∀ y ∈ P, Fintype.card (Fin p) - hammingDist z y ≤ t' - 1 := by
      intro y hyP
      have hzy : z ≠ y := fun h ↦ hzP (h ▸ hyP)
      have hd_le :
          ((reedSolomonZMod p t' : Set (Fin p → ZMod p))).hammingMinDist ≤ hammingDist z y :=
        Set.hammingMinDist_le hzS (hPS hyP) hzy
      rw [hCode.hammingMinDist_eq] at hd_le
      rw [Fintype.card_fin]
      omega
    calc
      (Finset.coordAgreement z P).card
        ≤ ∑ y ∈ P, (Fintype.card (Fin p) - hammingDist z y) :=
          Finset.card_coordAgreement_le_sum z P
      _ ≤ ∑ _y ∈ P, (t' - 1) := Finset.sum_le_sum hterm
      _ = w * (t' - 1) := by rw [Finset.sum_const, hPcard, smul_eq_mul]
  have hCFC : (reedSolomonZMod p t').IsCoverFreeCode w α := by
    rw [Finset.isCoverFreeCode_iff]
    intro P hPS hPcard z hzS hzP
    have hle_real : ((Finset.coordAgreement z P).card : ℝ) ≤ (w * (t' - 1) : ℝ) := by
      exact_mod_cast hagree_le P hPS hPcard z hzS hzP
    simpa [Fintype.card_fin] using lt_of_le_of_lt hle_real hα
  have hw_lt_card : w < (reedSolomonZMod p t').card := by
    rw [hCode.isFHS.card_eq]
    calc
      w < p := by omega
      _ ≤ p ^ t' := Nat.le_self_pow (by omega) p
  have hthr : α < worstSchemeThroughput w (reedSolomonZMod p t') := by
    rw [lt_worstSchemeThroughput_iff hw_lt_card]
    intro P hPS hPcard z hzS hzP
    rw [lt_seqThroughput_iff (by omega)]
    have heq_corr : hammingGroupCorr z P = (Finset.coordAgreement z P).card := by
      rw [hammingGroupCorr_apply, Finset.coordAgreement_def]
    rw [heq_corr]
    have hle_real : ((Finset.coordAgreement z P).card : ℝ) ≤ (w * (t' - 1) : ℝ) := by
      exact_mod_cast hagree_le P hPS hPcard z hzS hzP
    exact lt_of_le_of_lt hle_real hα
  have hw_pow : w + 1 ≤ (p - 1) ^ t' := by
    calc
      w + 1 ≤ p - 1 := hw_bd
      _ ≤ (p - 1) ^ t' := Nat.le_self_pow (by omega) (p - 1)
  refine ⟨hCode, hCFC, hthr, fun active hact_sub hact_card t ht_lt c ↦ ⟨?_, ?_⟩⟩
  · exact (jammerSearchSpace_gt_one_of_lt_strength hCode ht hact_sub hact_card hw_pow c ht_lt).1
  · exact jammer_cannot_identify_active_lt_strength hCode ht hact_sub hact_card hw_pow c ht_lt

/-- Local primality fact for `23`. -/
local instance instFactPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
/-- Local primality fact for `37`. -/
local instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
/-- Local primality fact for `59`. -/
local instance instFactPrime59 : Fact (Nat.Prime 59) := ⟨by decide⟩
/-- Local primality fact for `79`. -/
local instance instFactPrime79 : Fact (Nat.Prime 79) := ⟨by decide⟩

/-- Performance verification for `(23, 23 ^ 3, 23)` with `(w, α) = (3, 6667 / 10000)`, `γ v = 3`. -/
theorem reedSolomonZMod_performance_23_3 :
    IsFHSCode 23 (23 ^ 3) 23 21 (reedSolomonZMod 23 3) ∧
      (reedSolomonZMod 23 3).IsCoverFreeCode 3 (6667 / 10000) ∧
      (6667 / 10000 : ℝ) < worstSchemeThroughput 3 (reedSolomonZMod 23 3) ∧
      (∀ active ⊆ reedSolomonZMod 23 3, active.card = 4 →
        ∀ t < 3, ∀ c : Fin 23 → ZMod 23,
          1 < (jammerSearchSpace (reedSolomonZMod 23 3) active c t).card ∧
          ∀ X : Fin 23 → ZMod 23, ∃ active' ⊆ reedSolomonZMod 23 3,
            active'.card = 4 ∧ X ∉ active' ∧ ∀ s : Fin 23, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 23) (t' := 3) (w := 3)
    (α := 6667 / 10000) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(23, 23 ^ 2, 23)` with `(w, α) = (4, 3 / 4)` and `γ v = 2`. -/
theorem reedSolomonZMod_performance_23_2 :
    IsFHSCode 23 (23 ^ 2) 23 22 (reedSolomonZMod 23 2) ∧
      (reedSolomonZMod 23 2).IsCoverFreeCode 4 (3 / 4) ∧
      (3 / 4 : ℝ) < worstSchemeThroughput 4 (reedSolomonZMod 23 2) ∧
      (∀ active ⊆ reedSolomonZMod 23 2, active.card = 5 →
        ∀ t < 2, ∀ c : Fin 23 → ZMod 23,
          1 < (jammerSearchSpace (reedSolomonZMod 23 2) active c t).card ∧
          ∀ X : Fin 23 → ZMod 23, ∃ active' ⊆ reedSolomonZMod 23 2,
            active'.card = 5 ∧ X ∉ active' ∧ ∀ s : Fin 23, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 23) (t' := 2) (w := 4)
    (α := 3 / 4) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(23, 23 ^ 1, 23)` with `(w, α) = (5, 4 / 5)` and `γ v = 1`. -/
theorem reedSolomonZMod_performance_23_1 :
    IsFHSCode 23 (23 ^ 1) 23 23 (reedSolomonZMod 23 1) ∧
      (reedSolomonZMod 23 1).IsCoverFreeCode 5 (4 / 5) ∧
      (4 / 5 : ℝ) < worstSchemeThroughput 5 (reedSolomonZMod 23 1) ∧
      (∀ active ⊆ reedSolomonZMod 23 1, active.card = 6 →
        ∀ t < 1, ∀ c : Fin 23 → ZMod 23,
          1 < (jammerSearchSpace (reedSolomonZMod 23 1) active c t).card ∧
          ∀ X : Fin 23 → ZMod 23, ∃ active' ⊆ reedSolomonZMod 23 1,
            active'.card = 6 ∧ X ∉ active' ∧ ∀ s : Fin 23, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 23) (t' := 1) (w := 5)
    (α := 4 / 5) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(37, 37 ^ 5, 37)` with `(w, α) = (3, 6667 / 10000)`, `γ v = 5`. -/
theorem reedSolomonZMod_performance_37_5 :
    IsFHSCode 37 (37 ^ 5) 37 33 (reedSolomonZMod 37 5) ∧
      (reedSolomonZMod 37 5).IsCoverFreeCode 3 (6667 / 10000) ∧
      (6667 / 10000 : ℝ) < worstSchemeThroughput 3 (reedSolomonZMod 37 5) ∧
      (∀ active ⊆ reedSolomonZMod 37 5, active.card = 4 →
        ∀ t < 5, ∀ c : Fin 37 → ZMod 37,
          1 < (jammerSearchSpace (reedSolomonZMod 37 5) active c t).card ∧
          ∀ X : Fin 37 → ZMod 37, ∃ active' ⊆ reedSolomonZMod 37 5,
            active'.card = 4 ∧ X ∉ active' ∧ ∀ s : Fin 37, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 37) (t' := 5) (w := 3)
    (α := 6667 / 10000) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(37, 37 ^ 3, 37)` with `(w, α) = (4, 3 / 4)` and `γ v = 3`. -/
theorem reedSolomonZMod_performance_37_3 :
    IsFHSCode 37 (37 ^ 3) 37 35 (reedSolomonZMod 37 3) ∧
      (reedSolomonZMod 37 3).IsCoverFreeCode 4 (3 / 4) ∧
      (3 / 4 : ℝ) < worstSchemeThroughput 4 (reedSolomonZMod 37 3) ∧
      (∀ active ⊆ reedSolomonZMod 37 3, active.card = 5 →
        ∀ t < 3, ∀ c : Fin 37 → ZMod 37,
          1 < (jammerSearchSpace (reedSolomonZMod 37 3) active c t).card ∧
          ∀ X : Fin 37 → ZMod 37, ∃ active' ⊆ reedSolomonZMod 37 3,
            active'.card = 5 ∧ X ∉ active' ∧ ∀ s : Fin 37, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 37) (t' := 3) (w := 4)
    (α := 3 / 4) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(37, 37 ^ 2, 37)` with `(w, α) = (5, 4 / 5)` and `γ v = 2`. -/
theorem reedSolomonZMod_performance_37_2 :
    IsFHSCode 37 (37 ^ 2) 37 36 (reedSolomonZMod 37 2) ∧
      (reedSolomonZMod 37 2).IsCoverFreeCode 5 (4 / 5) ∧
      (4 / 5 : ℝ) < worstSchemeThroughput 5 (reedSolomonZMod 37 2) ∧
      (∀ active ⊆ reedSolomonZMod 37 2, active.card = 6 →
        ∀ t < 2, ∀ c : Fin 37 → ZMod 37,
          1 < (jammerSearchSpace (reedSolomonZMod 37 2) active c t).card ∧
          ∀ X : Fin 37 → ZMod 37, ∃ active' ⊆ reedSolomonZMod 37 2,
            active'.card = 6 ∧ X ∉ active' ∧ ∀ s : Fin 37, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 37) (t' := 2) (w := 5)
    (α := 4 / 5) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(59, 59 ^ 7, 59)` with `(w, α) = (3, 6667 / 10000)`, `γ v = 7`. -/
theorem reedSolomonZMod_performance_59_7 :
    IsFHSCode 59 (59 ^ 7) 59 53 (reedSolomonZMod 59 7) ∧
      (reedSolomonZMod 59 7).IsCoverFreeCode 3 (6667 / 10000) ∧
      (6667 / 10000 : ℝ) < worstSchemeThroughput 3 (reedSolomonZMod 59 7) ∧
      (∀ active ⊆ reedSolomonZMod 59 7, active.card = 4 →
        ∀ t < 7, ∀ c : Fin 59 → ZMod 59,
          1 < (jammerSearchSpace (reedSolomonZMod 59 7) active c t).card ∧
          ∀ X : Fin 59 → ZMod 59, ∃ active' ⊆ reedSolomonZMod 59 7,
            active'.card = 4 ∧ X ∉ active' ∧ ∀ s : Fin 59, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 59) (t' := 7) (w := 3)
    (α := 6667 / 10000) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(59, 59 ^ 4, 59)` with `(w, α) = (4, 3 / 4)` and `γ v = 4`. -/
theorem reedSolomonZMod_performance_59_4 :
    IsFHSCode 59 (59 ^ 4) 59 56 (reedSolomonZMod 59 4) ∧
      (reedSolomonZMod 59 4).IsCoverFreeCode 4 (3 / 4) ∧
      (3 / 4 : ℝ) < worstSchemeThroughput 4 (reedSolomonZMod 59 4) ∧
      (∀ active ⊆ reedSolomonZMod 59 4, active.card = 5 →
        ∀ t < 4, ∀ c : Fin 59 → ZMod 59,
          1 < (jammerSearchSpace (reedSolomonZMod 59 4) active c t).card ∧
          ∀ X : Fin 59 → ZMod 59, ∃ active' ⊆ reedSolomonZMod 59 4,
            active'.card = 5 ∧ X ∉ active' ∧ ∀ s : Fin 59, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 59) (t' := 4) (w := 4)
    (α := 3 / 4) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(59, 59 ^ 3, 59)` with `(w, α) = (5, 4 / 5)` and `γ v = 3`. -/
theorem reedSolomonZMod_performance_59_3 :
    IsFHSCode 59 (59 ^ 3) 59 57 (reedSolomonZMod 59 3) ∧
      (reedSolomonZMod 59 3).IsCoverFreeCode 5 (4 / 5) ∧
      (4 / 5 : ℝ) < worstSchemeThroughput 5 (reedSolomonZMod 59 3) ∧
      (∀ active ⊆ reedSolomonZMod 59 3, active.card = 6 →
        ∀ t < 3, ∀ c : Fin 59 → ZMod 59,
          1 < (jammerSearchSpace (reedSolomonZMod 59 3) active c t).card ∧
          ∀ X : Fin 59 → ZMod 59, ∃ active' ⊆ reedSolomonZMod 59 3,
            active'.card = 6 ∧ X ∉ active' ∧ ∀ s : Fin 59, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 59) (t' := 3) (w := 5)
    (α := 4 / 5) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(79, 79 ^ 9, 79)` with `(w, α) = (3, 6667 / 10000)`, `γ v = 9`. -/
theorem reedSolomonZMod_performance_79_9 :
    IsFHSCode 79 (79 ^ 9) 79 71 (reedSolomonZMod 79 9) ∧
      (reedSolomonZMod 79 9).IsCoverFreeCode 3 (6667 / 10000) ∧
      (6667 / 10000 : ℝ) < worstSchemeThroughput 3 (reedSolomonZMod 79 9) ∧
      (∀ active ⊆ reedSolomonZMod 79 9, active.card = 4 →
        ∀ t < 9, ∀ c : Fin 79 → ZMod 79,
          1 < (jammerSearchSpace (reedSolomonZMod 79 9) active c t).card ∧
          ∀ X : Fin 79 → ZMod 79, ∃ active' ⊆ reedSolomonZMod 79 9,
            active'.card = 4 ∧ X ∉ active' ∧ ∀ s : Fin 79, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 79) (t' := 9) (w := 3)
    (α := 6667 / 10000) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(79, 79 ^ 5, 79)` with `(w, α) = (4, 3 / 4)` and `γ v = 5`. -/
theorem reedSolomonZMod_performance_79_5 :
    IsFHSCode 79 (79 ^ 5) 79 75 (reedSolomonZMod 79 5) ∧
      (reedSolomonZMod 79 5).IsCoverFreeCode 4 (3 / 4) ∧
      (3 / 4 : ℝ) < worstSchemeThroughput 4 (reedSolomonZMod 79 5) ∧
      (∀ active ⊆ reedSolomonZMod 79 5, active.card = 5 →
        ∀ t < 5, ∀ c : Fin 79 → ZMod 79,
          1 < (jammerSearchSpace (reedSolomonZMod 79 5) active c t).card ∧
          ∀ X : Fin 79 → ZMod 79, ∃ active' ⊆ reedSolomonZMod 79 5,
            active'.card = 5 ∧ X ∉ active' ∧ ∀ s : Fin 79, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 79) (t' := 5) (w := 4)
    (α := 3 / 4) (by omega) (by omega) (by omega) (by norm_num)

/-- Performance verification for `(79, 79 ^ 4, 79)` with `(w, α) = (5, 4 / 5)` and `γ v = 4`. -/
theorem reedSolomonZMod_performance_79_4 :
    IsFHSCode 79 (79 ^ 4) 79 76 (reedSolomonZMod 79 4) ∧
      (reedSolomonZMod 79 4).IsCoverFreeCode 5 (4 / 5) ∧
      (4 / 5 : ℝ) < worstSchemeThroughput 5 (reedSolomonZMod 79 4) ∧
      (∀ active ⊆ reedSolomonZMod 79 4, active.card = 6 →
        ∀ t < 4, ∀ c : Fin 79 → ZMod 79,
          1 < (jammerSearchSpace (reedSolomonZMod 79 4) active c t).card ∧
          ∀ X : Fin 79 → ZMod 79, ∃ active' ⊆ reedSolomonZMod 79 4,
            active'.card = 6 ∧ X ∉ active' ∧ ∀ s : Fin 79, s.1 < t →
              ((∃ Y ∈ active', Y s = c s) ↔ (∃ Y ∈ active, Y s = c s))) := by
  simpa using reedSolomon_prime_throughput_and_jamming (p := 79) (t' := 4) (w := 5)
    (α := 4 / 5) (by omega) (by omega) (by omega) (by norm_num)

end Papers.arxiv_1508_02570

