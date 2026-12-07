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

public import Papers.arxiv_1506_00740.LinearConstructions
public import PaperLib.InformationTheory.Coding.BinaryHamming

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Non-Linear Parity-Check Asymmetric Lee Distance Codes

This module formalizes the non-linear `λ = 1` ALD code constructions from Section 6
(`ALD-Olgica.tex` lines 1210–1338) of Gabrys–Kiah–Milenkovic
(`arXiv:1506.00740v5`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Distance-two optimal parity-check code `𝒞_p(n)` (Proposition 17)**: `codeCp`, exact minimum
   ALD `aldMinDist 1 (codeCp n) = 2`, cardinality `2 ^ (2 * n - 1) + 2 ^ (n - 1)`, converse
   optimality via `𝒞_{T, v}` coordinate projections, and `aldMaxSize 1 n 2` (`prop_d2`).
2. **Distance-three non-linear code `𝒞(2^v - 2)` (Lemma 18)**: `isP1`, `isP2`, `codeC1`, `codeC2`,
   `codeC`, and `lem_codeC_dist3` showing `IsALDCode 1 3 (codeC v CH u)` whenever every `CH i` has
   minimum Hamming distance at least `3`.
3. **Standard binary `d_H ≥ 3` subcodes `CH_std`**: length `1` (`{0}`), length `3`
   (`binaryHammingCode 2`), length `5` (two-bit shortened `binaryHammingCode 3`), and length `7`
   (`binaryHammingCode 3`), each achieving cardinality at least `2 ^ i / 8`.
4. **Averaging and size lower bound for `v ≥ 5` (`n = 2 ^ v - 2 ≥ 30`) (Lemma 19, Eq. (11))**:
   `card_codeC1_eq`, averaging `codeC2 v u` over syndromes `u`, the `B(n) ≥ n + 2` binomial
   inequality `polyB_ge_add_two`, and `lem_codeC_card_v5` proving
   `4 ^ n / (n + 2) + 2 ^ n ≤ aldMaxSize 1 n 3`.

## Main declarations

* `Papers.arxiv_1506_00740.codeCp`, `Papers.arxiv_1506_00740.prop_d2`.
* `Papers.arxiv_1506_00740.isP1`, `Papers.arxiv_1506_00740.isP2`,
  `Papers.arxiv_1506_00740.codeC1`, `Papers.arxiv_1506_00740.codeC2`,
  `Papers.arxiv_1506_00740.codeC`, `Papers.arxiv_1506_00740.lem_codeC_dist3`.
* `Papers.arxiv_1506_00740.CH_std`, `Papers.arxiv_1506_00740.CH_std_minDist`,
  `Papers.arxiv_1506_00740.CH_std_card_ge`.
* `Papers.arxiv_1506_00740.polyB_ge_add_two`,
  `Papers.arxiv_1506_00740.lem_codeC_card_v5`.

## Source correspondence

* `ALD-Olgica.tex` lines 1210–1338 (Section 6):
  - Lines 1219–1260 (Proposition 17): `codeCp`, `isALDCode_codeCp`, `aldMinDist_codeCp`,
    `card_codeCp`, `card_le_of_isALDCode_two`, `aldMaxSize_one_two`, `prop_d2`.
  - Lines 1264–1306 (Lemma 18): `isP1`, `isP2`, `codeC1`, `codeC2`, `codeC`, `lem_codeC_dist3`.
  - Lines 1310–1338 (Lemma 19, Eq. (11)): `CH_std`, `card_codeC1_CH_std_ge`,
    `exists_u_card_codeC2_ge`, `polyB_ge_add_two`, `lem_codeC_card_v5`.

## Formalization notes

All theorem statements (Proposition 17, Lemmas 18–19, and Eq. (11)) hold as stated; in the proof
of Lemma 19 (`ALD-Olgica.tex` line 1317), the text briefly sketches a coset partition bound
`|C_H(i)| ≥ 2^i / (i + 1)` (printed with `C(n, i)` in the numerator), which at `i = 5` gives
`32 / 6 > 4 = A_2(5, 3)`. Using a two-bit shortened `[7, 4, 3]` binary Hamming code gives
`|CH_std 5| = 4 = 2^5 / 8` directly, yielding the exact `2 ^ i / 8` bound required in Eq. (11).
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators

section DistanceTwoParityCode

private lemma zmod2_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_ne_iff_eq_add_one (a b : ZMod 2) : a ≠ b ↔ b = a + 1 := by
  revert a b; decide

private lemma pair_eq_of_forall_coord_ne_empty {n : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (h : (Finset.univ.filter fun i : Fin n ↦ (x.1 i, x.2 i) ≠ (y.1 i, y.2 i)) = ∅) :
    x = y := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · have hi : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
      by_contra hne
      have : i ∈ Finset.univ.filter fun j : Fin n ↦ (x.1 j, x.2 j) ≠ (y.1 j, y.2 j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [h] at this
      exact Finset.notMem_empty i this
    exact congrArg Prod.fst hi
  · have hi : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
      by_contra hne
      have : i ∈ Finset.univ.filter fun j : Fin n ↦ (x.1 j, x.2 j) ≠ (y.1 j, y.2 j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [h] at this
      exact Finset.notMem_empty i this
    exact congrArg Prod.snd hi

/-- Distance-two parity-check ALD code `𝒞_p(n)`: pairs `(a; b)` either with `w(a; b) ≥ 1` and
even parity `∑ i, a_i = 0`, or with `w(a; b) = 0` (`a = b`). -/
def codeCp (n : ℕ) : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Finset.univ.filter fun p ↦
    (1 ≤ hammingDist p.1 p.2 ∧ ∑ i : Fin n, p.1 i = 0) ∨ hammingDist p.1 p.2 = 0

theorem codeCp_def (n : ℕ) :
    codeCp n = Finset.univ.filter fun p ↦
      (1 ≤ hammingDist p.1 p.2 ∧ ∑ i : Fin n, p.1 i = 0) ∨ hammingDist p.1 p.2 = 0 := by
  rfl

@[simp]
theorem mem_codeCp {n : ℕ} {p : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    p ∈ codeCp n ↔
      (1 ≤ hammingDist p.1 p.2 ∧ ∑ i : Fin n, p.1 i = 0) ∨ hammingDist p.1 p.2 = 0 := by
  simp [codeCp_def]

private lemma aldCoord_one_pos_of_ne (p q : ZMod 2 × ZMod 2) (h : p ≠ q) :
    1 ≤ aldCoord 1 p q := by
  rw [aldCoord_eq_ite]
  revert p q h; decide

private lemma aldCoord_one_eq_one_iff (p q : ZMod 2 × ZMod 2) :
    aldCoord 1 p q = 1 ↔ p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ p.1 ≠ q.1 := by
  rw [aldCoord_eq_ite]
  revert p q; decide

/-- `𝒞_p(n)` has minimum ALD at least `2` for `λ = 1`. -/
theorem isALDCode_codeCp (n : ℕ) : IsALDCode 1 2 (codeCp n) := by
  rw [isALDCode_iff]
  intro x hx y hy hxy
  by_contra! hlt
  have hpos : 0 < aldDist 1 x y := (aldDist_pos_iff Nat.one_pos).mpr hxy
  have heq1 : aldDist 1 x y = 1 := by omega
  let S := Finset.univ.filter fun i : Fin n ↦ (x.1 i, x.2 i) ≠ (y.1 i, y.2 i)
  have hdist_S : aldDist 1 x y = ∑ i ∈ S, aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) := by
    rw [aldDist_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ (x.1 i, x.2 i) ≠ (y.1 i, y.2 i))]
    have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(x.1 i, x.2 i) ≠ (y.1 i, y.2 i)),
        aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [not_not.mp (Finset.mem_filter.mp hi).2, aldCoord_self]
    rw [hz, add_zero]
  have hS_le : S.card ≤ aldDist 1 x y := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) :=
          Finset.sum_le_sum fun i hi ↦ aldCoord_one_pos_of_ne _ _ (Finset.mem_filter.mp hi).2
      _ = aldDist 1 x y := hdist_S.symm
  have hS_pos : 0 < S.card := Finset.card_pos.mpr <| Finset.nonempty_iff_ne_empty.mpr fun h ↦
    hxy (pair_eq_of_forall_coord_ne_empty h)
  have hS1 : S.card = 1 := by omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS1
  have hj_coord : aldCoord 1 (x.1 j, x.2 j) (y.1 j, y.2 j) = 1 := by
    rw [hdist_S, hj, Finset.sum_singleton] at heq1; exact heq1
  obtain ⟨hxj, hyj, hxyj⟩ := (aldCoord_one_eq_one_iff _ _).mp hj_coord
  have hx_dist : 1 ≤ hammingDist x.1 x.2 := by
    rw [← card_suppPair]; exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j, mem_suppPair.mpr hxj⟩)
  have hy_dist : 1 ≤ hammingDist y.1 y.2 := by
    rw [← card_suppPair]; exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j, mem_suppPair.mpr hyj⟩)
  have hxsum : ∑ i : Fin n, x.1 i = 0 := by
    rcases mem_codeCp.mp hx with ⟨_, hs⟩ | h0
    · exact hs
    · omega
  have hysum : ∑ i : Fin n, y.1 i = 0 := by
    rcases mem_codeCp.mp hy with ⟨_, hs⟩ | h0
    · exact hs
    · omega
  have hoff : ∀ i ≠ j, x.1 i = y.1 i := fun i hij ↦ by
    by_contra hne
    have hiS : i ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h ↦ hne (congrArg Prod.fst h)⟩
    rw [hj, Finset.mem_singleton] at hiS
    exact hij hiS
  have hsum_diff : ∑ i : Fin n, y.1 i = (∑ i : Fin n, x.1 i) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, y.1 i = ∑ i ∈ Finset.univ.erase j, x.1 i :=
      Finset.sum_congr rfl fun i hi ↦ (hoff i (Finset.mem_erase.mp hi).1).symm
    rw [hrest, (zmod2_ne_iff_eq_add_one (x.1 j) (y.1 j)).mp hxyj]
    ring
  rw [hxsum, hysum, zero_add] at hsum_diff
  exact absurd hsum_diff (by decide)

/-- For `1 ≤ n`, the exact minimum ALD of `𝒞_p(n)` at `λ = 1` is `2`. -/
theorem aldMinDist_codeCp {n : ℕ} (hn : 1 ≤ n) : aldMinDist 1 (codeCp n) = 2 := by
  let k0 : Fin n := ⟨0, hn⟩
  let x : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (0, 0)
  let y : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (0, Pi.single k0 1)
  have hx : x ∈ codeCp n := mem_codeCp.mpr (Or.inr (hammingDist_self 0))
  have hy_dist : hammingDist y.1 y.2 = 1 := by
    rw [← card_suppPair]
    have hs : suppPair y.1 y.2 = {k0} := by
      ext i
      rw [mem_suppPair, Finset.mem_singleton]
      by_cases hi : i = k0
      · subst hi; simp [y]
      · simp [y, hi]
    rw [hs, Finset.card_singleton]
  have hy : y ∈ codeCp n := mem_codeCp.mpr (Or.inl ⟨by omega, by simp [y]⟩)
  have hxy : x ≠ y := fun h ↦ by
    have hk := congrFun (congrArg Prod.snd h) k0
    simp [x, y] at hk
  have hdist2 : aldDist 1 x y = 2 := by
    rw [aldDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have hk0 : aldCoord 1 (x.1 k0, x.2 k0) (y.1 k0, y.2 k0) = 2 := by
      simp [x, y, aldCoord_zero_zero_zero_one]
    have hrest : ∑ i ∈ Finset.univ.erase k0, aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [x, y, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    rw [hk0, hrest, add_zero]
  have hnt : (codeCp n : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2))).Nontrivial :=
    ⟨x, Finset.mem_coe.mpr hx, y, Finset.mem_coe.mpr hy, hxy⟩
  have hge : 2 ≤ aldMinDist 1 (codeCp n) := (le_aldMinDist_iff hnt).mpr (isALDCode_codeCp n)
  have hle : aldMinDist 1 (codeCp n) ≤ 2 := by
    rw [aldMinDist_def]; exact Nat.sInf_le ⟨x, hx, y, hy, hxy, hdist2⟩
  omega

private lemma card_evenParityVecs {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun a : Fin n → ZMod 2 ↦ ∑ i : Fin n, a i = 0).card = 2 ^ (n - 1) := by
  let E := Finset.univ.filter fun a : Fin n → ZMod 2 ↦ ∑ i : Fin n, a i = 0
  let O := Finset.univ.filter fun a : Fin n → ZMod 2 ↦ ∑ i : Fin n, a i ≠ 0
  let k0 : Fin n := ⟨0, hn⟩
  let e : Fin n → ZMod 2 := Pi.single k0 1
  have hflip : ∀ a : Fin n → ZMod 2, (∑ i : Fin n, (a + e) i) = (∑ i : Fin n, a i) + 1 :=
    fun a ↦ by simp [e, Finset.sum_add_distrib]
  have hcard_eq : E.card = O.card := by
    refine Finset.card_bij (fun a _ ↦ a + e) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip, ha.2]; decide
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨b + e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hflip]
        rcases zmod2_dichotomy (∑ i : Fin n, b i) with h0 | h1
        · exact absurd h0 hb.2
        · rw [h1]; decide
      · ext i
        by_cases hi : i = k0
        · subst hi
          simp only [Pi.add_apply, e, Pi.single_eq_same]
          rcases zmod2_dichotomy (b k0) with h0 | h0 <;> (rw [h0]; decide)
        · simp [e, Pi.single_eq_of_ne hi]
  have hpart : E.card + O.card = 2 ^ n := by
    have hdisj : Disjoint E O := Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ h2 h1
    have hunion : E ∪ O = Finset.univ := by
      ext a
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ']
  change E.card = 2 ^ (n - 1)
  omega

/-- Cardinality of `𝒞_p(n)` for `1 ≤ n`: `|𝒞_p(n)| = 2 ^ (2n - 1) + 2 ^ (n - 1)`. -/
theorem card_codeCp {n : ℕ} (hn : 1 ≤ n) :
    (codeCp n).card = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  let A := Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    1 ≤ hammingDist p.1 p.2 ∧ ∑ i : Fin n, p.1 i = 0
  let B := Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    hammingDist p.1 p.2 = 0
  have hunion : codeCp n = A ∪ B := by ext p; simp [codeCp_def, A, B]
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega
  have hB : B.card = 2 ^ n := by
    have hcard : B.card = Fintype.card (Fin n → ZMod 2) := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ hfst
        have hp1 := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp₁).2
        have hp2 := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp₂).2
        exact Prod.ext hfst (hp1.symm.trans (hfst.trans hp2))
      · intro a _
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingDist_self a⟩, rfl⟩
    rw [hcard, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let S0 := Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    ∑ i : Fin n, p.1 i = 0
  let D0 := Finset.univ.filter fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    hammingDist p.1 p.2 = 0 ∧ ∑ i : Fin n, p.1 i = 0
  have hAD : D0 ⊆ S0 := fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
  have hA_eq : A = S0 \ D0 := by
    ext p
    simp only [A, S0, D0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : hammingDist p.1 p.2 = 0 <;> simp [h0]
    omega
  have hS0 : S0.card = 2 ^ (2 * n - 1) := by
    let E := Finset.univ.filter fun a : Fin n → ZMod 2 ↦ ∑ i : Fin n, a i = 0
    have hprod : S0 = E ×ˢ Finset.univ := by ext p; simp [S0, E]
    rw [hprod, Finset.card_product, card_evenParityVecs hn, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, ← pow_add]
    congr 1; omega
  have hD0 : D0.card = 2 ^ (n - 1) := by
    rw [← card_evenParityVecs hn]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun _ hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hfst
      have hp1 := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp₁).2.1
      have hp2 := hammingDist_eq_zero.mp (Finset.mem_filter.mp hp₂).2.1
      exact Prod.ext hfst (hp1.symm.trans (hfst.trans hp2))
    · intro a ha
      exact ⟨(a, a), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hammingDist_self a, (Finset.mem_filter.mp ha).2⟩, rfl⟩
  have hpow_le : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ']
  rw [hunion, Finset.card_union_of_disjoint hdisj, hA_eq, Finset.card_sdiff_of_subset hAD,
    hS0, hD0, hB]
  omega

private lemma card_subcode_supp_eq {n : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hC : IsALDCode 1 2 C)
    {T : Finset (Fin n)} (hT : T.Nonempty) :
    (C.filter fun x ↦ suppPair x.1 x.2 = T).card ≤ 2 ^ (n - 1) := by
  let CT := C.filter fun x ↦ suppPair x.1 x.2 = T
  let V := (Finset.univ : Finset ({i : Fin n // i ∉ T} → ZMod 2))
  have hV : V.card = 2 ^ (n - T.card) := by
    have hc := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ T)
    rw [Fintype.card_fin] at hc
    have ht : Fintype.card {i : Fin n // i ∈ T} = T.card := Fintype.card_coe T
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card]
    congr 1; omega
  let fV : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ({i : Fin n // i ∉ T} → ZMod 2) :=
    fun x i ↦ x.1 i.1
  have hfib : CT.card = ∑ v ∈ V, (CT.filter fun x ↦ fV x = v).card :=
    Finset.card_eq_sum_card_fiberwise (s := CT) (t := V) (f := fV)
      fun _ _ ↦ Finset.mem_univ _
  obtain ⟨k, hk⟩ := hT
  have hW : (Finset.univ : Finset ({i : Fin n // i ∈ T \ {k}} → ZMod 2)).card =
      2 ^ (T.card - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hk), Finset.card_singleton]
  have hle_v : ∀ v ∈ V, (CT.filter fun x ↦ fV x = v).card ≤ 2 ^ (T.card - 1) := by
    intro v _
    rw [← hW]
    refine Finset.card_le_card_of_injOn (fun x i ↦ x.1 i.1) (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx hy
    have hxb : ∀ i, x.2 i = if i ∈ T then x.1 i + 1 else x.1 i := fun i ↦ by
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        exact (zmod2_ne_iff_eq_add_one (x.1 i) (x.2 i)).mp (mem_suppPair.mp (hx.1.2 ▸ hi))
      · simp only [hi, ↓reduceIte]
        exact (not_not.mp fun hne ↦ hi (hx.1.2 ▸ mem_suppPair.mpr hne)).symm
    have hyb : ∀ i, y.2 i = if i ∈ T then y.1 i + 1 else y.1 i := fun i ↦ by
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte]
        exact (zmod2_ne_iff_eq_add_one (y.1 i) (y.2 i)).mp (mem_suppPair.mp (hy.1.2 ▸ hi))
      · simp only [hi, ↓reduceIte]
        exact (not_not.mp fun hne ↦ hi (hy.1.2 ▸ mem_suppPair.mpr hne)).symm
    have hcoord_eq : ∀ i ≠ k, (x.1 i, x.2 i) = (y.1 i, y.2 i) := fun i hik ↦ by
      have h1 : x.1 i = y.1 i := by
        by_cases hi : i ∈ T
        · have hi' : i ∈ T \ {k} := Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_singleton.mpr hik⟩
          exact congrFun hxy ⟨i, hi'⟩
        · exact (congrFun hx.2 ⟨i, hi⟩).trans (congrFun hy.2 ⟨i, hi⟩).symm
      exact Prod.ext h1 (by rw [hxb i, hyb i, h1])
    by_contra hne
    have hxk_ne : x.1 k ≠ y.1 k := fun hk_eq ↦ hne <| Prod.ext
      (funext fun i ↦ if hik : i = k then hik ▸ hk_eq else congrArg Prod.fst (hcoord_eq i hik))
      (funext fun i ↦ if hik : i = k then by rw [hxb i, hyb i, hik, hk_eq]
        else congrArg Prod.snd (hcoord_eq i hik))
    have hdist : aldDist 1 x y = 1 := by
      rw [aldDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hk_val : aldCoord 1 (x.1 k, x.2 k) (y.1 k, y.2 k) = 1 := by
        rw [aldCoord_one_eq_one_iff]
        exact ⟨mem_suppPair.mp (hx.1.2 ▸ hk), mem_suppPair.mp (hy.1.2 ▸ hk), hxk_ne⟩
      have hrest : ∑ i ∈ Finset.univ.erase k, aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hcoord_eq i (Finset.mem_erase.mp hi).1, aldCoord_self]
      rw [hk_val, hrest, add_zero]
    have h2 := (isALDCode_iff.mp hC) x hx.1.1 y hy.1.1 hne
    omega
  have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨k, hk⟩
  have hT_le : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Finset.card_fin n)
  calc CT.card
      = ∑ v ∈ V, (CT.filter fun x ↦ fV x = v).card := hfib
    _ ≤ ∑ _ ∈ V, 2 ^ (T.card - 1) := Finset.sum_le_sum hle_v
    _ = 2 ^ (n - T.card) * 2 ^ (T.card - 1) := by rw [Finset.sum_const, smul_eq_mul, hV]
    _ = 2 ^ ((n - T.card) + (T.card - 1)) := (pow_add 2 _ _).symm
    _ = 2 ^ (n - 1) := by congr 1; omega

/-- Optimality converse for `d = 2, λ = 1` (Proposition 17): every code of length `n ≥ 1` with
minimum ALD at least `2` has cardinality at most `2 ^ (2n - 1) + 2 ^ (n - 1)`. -/
theorem card_le_of_isALDCode_two {n : ℕ} (hn : 1 ≤ n)
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (hC : IsALDCode 1 2 C) :
    C.card ≤ 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  have hfib : C.card =
      ∑ T : Finset (Fin n), (C.filter fun x ↦ suppPair x.1 x.2 = T).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hsplit : C.card =
      (C.filter fun x ↦ suppPair x.1 x.2 = ∅).card +
        ∑ T ∈ Finset.univ.erase ∅, (C.filter fun x ↦ suppPair x.1 x.2 = T).card := by
    rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  have hempty : (C.filter fun x ↦ suppPair x.1 x.2 = ∅).card ≤ 2 ^ n := by
    have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← hcard_univ]
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) ?_
    intro x hx y hy hfst
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hx_eq : x.1 = x.2 := by
      ext i; by_contra hne; exact Finset.notMem_empty i (hx.2 ▸ mem_suppPair.mpr hne)
    have hy_eq : y.1 = y.2 := by
      ext i; by_contra hne; exact Finset.notMem_empty i (hy.2 ▸ mem_suppPair.mpr hne)
    exact Prod.ext hfst (hx_eq.symm.trans (hfst.trans hy_eq))
  have hnonempty :
      ∑ T ∈ Finset.univ.erase ∅, (C.filter fun x ↦ suppPair x.1 x.2 = T).card ≤
        (2 ^ n - 1) * 2 ^ (n - 1) := by
    have hcard_erase : (Finset.univ.erase (∅ : Finset (Fin n))).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    calc ∑ T ∈ Finset.univ.erase ∅, (C.filter fun x ↦ suppPair x.1 x.2 = T).card
        ≤ ∑ _ ∈ Finset.univ.erase (∅ : Finset (Fin n)), 2 ^ (n - 1) :=
            Finset.sum_le_sum fun T hT ↦ card_subcode_supp_eq hC
              (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1)
      _ = (2 ^ n - 1) * 2 ^ (n - 1) := by rw [Finset.sum_const, smul_eq_mul, hcard_erase]
  have hmul : (2 ^ n - 1) * 2 ^ (n - 1) + 2 ^ n = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hmul_sub : (2 ^ n - 1) * 2 ^ (n - 1) = 2 ^ n * 2 ^ (n - 1) - 2 ^ (n - 1) := by
      rw [Nat.sub_mul, one_mul]
    have hpow1 : 2 ^ n * 2 ^ (n - 1) = 2 ^ (2 * n - 1) := by rw [← pow_add]; congr 1; omega
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn]
        _ = 2 * 2 ^ (n - 1) := by rw [pow_succ']
    have hle : 2 ^ (n - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

/-- Exact optimal code size `A_1(n, 2) = 2 ^ (2n - 1) + 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem aldMaxSize_one_two {n : ℕ} (hn : 1 ≤ n) :
    aldMaxSize 1 n 2 = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  refine le_antisymm (aldMaxSize_le_iff.mpr (card_le_of_isALDCode_two hn)) ?_
  rw [← card_codeCp hn]
  exact card_le_aldMaxSize (isALDCode_codeCp n)

/-- Proposition 17: for `1 ≤ n`, `𝒞_p(n)` has minimum ALD `2`, exact cardinality
`2 ^ (2n - 1) + 2 ^ (n - 1)`, and attains the maximum code size `A_1(n, 2)`. -/
theorem prop_d2 {n : ℕ} (hn : 1 ≤ n) :
    IsALDCode 1 2 (codeCp n) ∧
    aldMinDist 1 (codeCp n) = 2 ∧
    (codeCp n).card = 2 ^ (2 * n - 1) + 2 ^ (n - 1) ∧
    (∀ C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      IsALDCode 1 2 C → C.card ≤ 2 ^ (2 * n - 1) + 2 ^ (n - 1)) ∧
    aldMaxSize 1 n 2 = 2 ^ (2 * n - 1) + 2 ^ (n - 1) :=
  ⟨isALDCode_codeCp n, aldMinDist_codeCp hn, card_codeCp hn, card_le_of_isALDCode_two hn,
    aldMaxSize_one_two hn⟩

end DistanceTwoParityCode

section DistanceThreeNonlinearCode

/-- Partition predicate `𝒫_1`: odd Hamming weight `w(a; b) ≤ 7`. -/
def isP1 {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  hammingDist x.1 x.2 ≤ 7 ∧ hammingDist x.1 x.2 % 2 = 1

theorem isP1_def {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    isP1 x ↔ hammingDist x.1 x.2 ≤ 7 ∧ hammingDist x.1 x.2 % 2 = 1 := by
  rfl

@[simp]
theorem isP1_iff {n : ℕ} {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    isP1 x ↔ hammingDist x.1 x.2 ≤ 7 ∧ hammingDist x.1 x.2 % 2 = 1 := by
  rfl

instance instDecidablePredIsP1 (n : ℕ) : DecidablePred (@isP1 n) := fun x ↦
  decidable_of_iff (hammingDist x.1 x.2 ≤ 7 ∧ hammingDist x.1 x.2 % 2 = 1) (isP1_iff).symm

/-- Partition predicate `𝒫_2`: Hamming weight `w(a; b) ≥ 9`. -/
def isP2 {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Prop :=
  9 ≤ hammingDist x.1 x.2

theorem isP2_def {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    isP2 x ↔ 9 ≤ hammingDist x.1 x.2 := by
  rfl

@[simp]
theorem isP2_iff {n : ℕ} {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    isP2 x ↔ 9 ≤ hammingDist x.1 x.2 := by
  rfl

instance instDecidablePredIsP2 (n : ℕ) : DecidablePred (@isP2 n) := fun x ↦
  decidable_of_iff (9 ≤ hammingDist x.1 x.2) (isP2_iff).symm

/-- Low-weight nonlinear component `𝒞_1(n)` (`ALD-Olgica.tex`, line 1281): pairs `(a; b) ∈ 𝒫_1`
whose support subsequence `𝒮(a; b)` lies in `CH (w(a; b))`. -/
def codeC1 (n : ℕ) (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2)) :
    Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    if h : hammingDist x.1 x.2 ≤ 7 then
      hammingDist x.1 x.2 % 2 = 1 ∧ subseqPair x.1 x.2 ∈ CH ⟨hammingDist x.1 x.2, by omega⟩
    else False

theorem codeC1_def (n : ℕ) (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2)) :
    codeC1 n CH = Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
      if h : hammingDist x.1 x.2 ≤ 7 then
        hammingDist x.1 x.2 % 2 = 1 ∧ subseqPair x.1 x.2 ∈ CH ⟨hammingDist x.1 x.2, by omega⟩
      else False := by
  rfl

@[simp]
theorem mem_codeC1 {n : ℕ} {CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2)}
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    x ∈ codeC1 n CH ↔
      isP1 x ∧ ∃ h : hammingDist x.1 x.2 < 8,
        subseqPair x.1 x.2 ∈ CH ⟨hammingDist x.1 x.2, h⟩ := by
  rw [codeC1_def, Finset.mem_filter, isP1_iff]
  simp only [Finset.mem_univ, true_and]
  split_ifs with h7
  · exact ⟨fun ⟨hodd, hmem⟩ ↦ ⟨⟨h7, hodd⟩, Nat.lt_succ_of_le h7, hmem⟩,
      fun ⟨⟨_, hodd⟩, _, hmem⟩ ↦ ⟨hodd, hmem⟩⟩
  · exact ⟨False.elim, fun ⟨⟨h7', _⟩, _⟩ ↦ h7 h7'⟩

/-- High-weight coset component `𝒞_2(n) = 𝒫_2 ∩ 𝒞_{l, u}(n)` (`n = 2 ^ v - 2`). -/
noncomputable def codeC2 (v : ℕ) (u : Fin v → ZMod 2) :
    Finset ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) :=
  (codeClCoset v u).filter isP2

theorem codeC2_def (v : ℕ) (u : Fin v → ZMod 2) :
    codeC2 v u = (codeClCoset v u).filter isP2 := by rfl

@[simp]
theorem mem_codeC2 {v : ℕ} {u : Fin v → ZMod 2}
    {x : (Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)} :
    x ∈ codeC2 v u ↔ x ∈ codeClCoset v u ∧ isP2 x := by
  rw [codeC2_def, Finset.mem_filter]

/-- Combined distance-three non-linear code `𝒞(2^v - 2) = 𝒞_1(2^v - 2) ∪ 𝒞_2(2^v - 2)`. -/
noncomputable def codeC (v : ℕ) (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2))
    (u : Fin v → ZMod 2) :
    Finset ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) :=
  codeC1 (2 ^ v - 2) CH ∪ codeC2 v u

theorem codeC_def (v : ℕ) (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2))
    (u : Fin v → ZMod 2) :
    codeC v CH u = codeC1 (2 ^ v - 2) CH ∪ codeC2 v u := by rfl

@[simp]
theorem mem_codeC {v : ℕ} {CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2)}
    {u : Fin v → ZMod 2} {x : (Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)} :
    x ∈ codeC v CH u ↔ x ∈ codeC1 (2 ^ v - 2) CH ∨ x ∈ codeC2 v u := by
  rw [codeC_def, Finset.mem_union]

theorem disjoint_codeC1_codeC2 (v : ℕ) (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2))
    (u : Fin v → ZMod 2) :
    Disjoint (codeC1 (2 ^ v - 2) CH) (codeC2 v u) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_codeC1, isP1_iff] at hx1
  rw [mem_codeC2, isP2_iff] at hx2
  omega

theorem card_codeC (v : ℕ) (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2))
    (u : Fin v → ZMod 2) :
    (codeC v CH u).card = (codeC1 (2 ^ v - 2) CH).card + (codeC2 v u).card := by
  rw [codeC_def, Finset.card_union_of_disjoint (disjoint_codeC1_codeC2 v CH u)]

private lemma card_suppPair_add_eq_class2Count {n : ℕ}
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    hammingDist x.1 x.2 + hammingDist y.1 y.2 =
      2 * (suppPair x.1 x.2 ∩ suppPair y.1 y.2).card + class2Count x y := by
  let A := suppPair x.1 x.2
  let B := suppPair y.1 y.2
  have hc2 : class2Count x y = (A \ B).card + (B \ A).card := by
    rw [class2Count_def]
    have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      A, B, mem_suppPair, not_not]
    tauto
  have hA : A.card = (A ∩ B).card + (A \ B).card := (Finset.card_inter_add_card_sdiff A B).symm
  have hB : B.card = (A ∩ B).card + (B \ A).card := by
    rw [Finset.inter_comm A B, Finset.card_inter_add_card_sdiff B A]
  rw [← card_suppPair x.1 x.2, ← card_suppPair y.1 y.2]
  change A.card + B.card = 2 * (A ∩ B).card + class2Count x y
  omega

private lemma two_le_class2Count_of_diff_ge_two {n : ℕ}
    {x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)}
    (hdiff : hammingDist x.1 x.2 + 2 ≤ hammingDist y.1 y.2) :
    2 ≤ class2Count x y := by
  have hsum := card_suppPair_add_eq_class2Count x y
  have hle : (suppPair x.1 x.2 ∩ suppPair y.1 y.2).card ≤ hammingDist x.1 x.2 := by
    rw [← card_suppPair x.1 x.2]
    exact Finset.card_le_card Finset.inter_subset_left
  omega

private lemma subseqPair_comp_cast_mem {m₁ m₂ : ℕ} {CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2)}
    (hw : m₁ = m₂) (h₁ : m₁ < 8) (h₂ : m₂ < 8) {v : Fin m₂ → ZMod 2}
    (hv : v ∈ CH ⟨m₂, h₂⟩) :
    v ∘ Fin.cast hw ∈ CH ⟨m₁, h₁⟩ := by
  subst hw; exact hv

/-- Lemma (`ALD-Olgica.tex`, lines 1293–1306): if every component code `CH i` has minimum
Hamming distance at least `3`, then `codeC v CH u` has minimum ALD at least `3` for `λ = 1`. -/
theorem lem_codeC_dist3 {v : ℕ} (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2))
    (hCH : ∀ i : Fin 8, ∀ a ∈ CH i, ∀ b ∈ CH i, a ≠ b → 3 ≤ hammingDist a b)
    (u : Fin v → ZMod 2) :
    IsALDCode 1 3 (codeC v CH u) := by
  rw [isALDCode_iff]
  intro x hx y hy hxy
  rcases mem_codeC.mp hx with hx1 | hx2 <;> rcases mem_codeC.mp hy with hy1 | hy2
  · rw [mem_codeC1, isP1_iff] at hx1 hy1
    by_cases hs : suppPair x.1 x.2 = suppPair y.1 y.2
    · have hc2 : class2Count x y = 0 := by
        rw [class2Count_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h
        rcases h with ⟨hxe, hye⟩ | ⟨hxe, hye⟩
        · exact (mem_suppPair.mp (hs.symm ▸ mem_suppPair.mpr hye)) hxe
        · exact (mem_suppPair.mp (hs ▸ mem_suppPair.mpr hxe)) hye
      by_cases hc3 : 1 ≤ class3Count x y
      · have hd := aldDist_eq_class_counts 1 x y; omega
      · have htot := class1_add_class2_add_class3 x y
        have hpos : 0 < (Finset.univ.filter fun i : Fin (2 ^ v - 2) ↦
            (x.1 i, x.2 i) ≠ (y.1 i, y.2 i)).card :=
          Finset.card_pos.mpr <| Finset.nonempty_iff_ne_empty.mpr fun h ↦
            hxy (pair_eq_of_forall_coord_ne_empty h)
        have hc1_pos : 0 < class1Count x y := by omega
        obtain ⟨hx_lt, hx_mem⟩ := hx1.2
        obtain ⟨hy_lt, hy_mem⟩ := hy1.2
        have hcard_eq : hammingDist x.1 x.2 = hammingDist y.1 y.2 := by
          rw [← card_suppPair, ← card_suppPair, hs]
        let y_sub : Fin (hammingDist x.1 x.2) → ZMod 2 := subseqPair y.1 y.2 ∘ Fin.cast hcard_eq
        have hy_sub_mem : y_sub ∈ CH ⟨hammingDist x.1 x.2, hx_lt⟩ :=
          subseqPair_comp_cast_mem hcard_eq hx_lt hy_lt hy_mem
        have hdist_c1 : hammingDist (subseqPair x.1 x.2) y_sub = class1Count x y :=
          hammingDist_subseqPair_eq_class1Count hs
        have hsub_ne : subseqPair x.1 x.2 ≠ y_sub := fun heq ↦ by
          rw [heq, hammingDist_self] at hdist_c1; omega
        have h3 := hCH ⟨hammingDist x.1 x.2, hx_lt⟩ (subseqPair x.1 x.2) hx_mem y_sub hy_sub_mem
          hsub_ne
        have hd := aldDist_eq_class_counts 1 x y; omega
    · have hsum := card_suppPair_add_eq_class2Count x y
      have hc2_pos : 1 ≤ class2Count x y := by
        have hne : ∃ i, (i ∈ suppPair x.1 x.2 ∧ i ∉ suppPair y.1 y.2) ∨
            (i ∉ suppPair x.1 x.2 ∧ i ∈ suppPair y.1 y.2) := by
          by_contra hall
          apply hs; ext i
          by_cases h1 : i ∈ suppPair x.1 x.2 <;> by_cases h2 : i ∈ suppPair y.1 y.2 <;> simp_all
        obtain ⟨i, hi⟩ := hne
        refine Nat.succ_le_of_lt ?_
        rw [class2Count_def, Finset.card_pos]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨mem_suppPair.mp h1, not_not.mp fun h ↦ h2 (mem_suppPair.mpr h)⟩
        · exact Or.inl ⟨not_not.mp fun h ↦ h1 (mem_suppPair.mpr h), mem_suppPair.mp h2⟩
      have hxodd := hx1.1.2
      have hyodd := hy1.1.2
      have hc2_ge2 : 2 ≤ class2Count x y := by omega
      have hd := aldDist_eq_class_counts 1 x y; omega
  · rw [mem_codeC1, isP1_iff] at hx1
    rw [mem_codeC2, isP2_iff] at hy2
    have hc2 : 2 ≤ class2Count x y := two_le_class2Count_of_diff_ge_two (by omega)
    have hd := aldDist_eq_class_counts 1 x y; omega
  · rw [mem_codeC2, isP2_iff] at hx2
    rw [mem_codeC1, isP1_iff] at hy1
    have hc2 : 2 ≤ class2Count y x := two_le_class2Count_of_diff_ge_two (by omega)
    have hd := aldDist_eq_class_counts 1 y x
    rw [aldDist_comm]; omega
  · rw [mem_codeC2] at hx2 hy2
    exact (isALDCode_iff.mp (cor_construct1lc v u)) x hx2.1 y hy2.1 hxy

end DistanceThreeNonlinearCode

section StandardShortenedHamming

/-- Concrete family of binary `d_H ≥ 3` subcodes `CH_std i` for lengths `i ∈ {1, 3, 5, 7}`:
trivial zero code of length `1`, `binaryHammingCode 2` of length `3`, two-bit shortened
`binaryHammingCode 3` of length `5`, and `binaryHammingCode 3` of length `7`. -/
noncomputable def CH_std (i : Fin 8) : Finset (Fin i.1 → ZMod 2) :=
  if h1 : i.1 = 1 then ({0} : Finset (Fin 1 → ZMod 2)).image (· ∘ Fin.cast h1)
  else if h3 : i.1 = 3 then
    let e2 : Fin 3 ≃ TauCeti.NonzeroBitVec 2 :=
      (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
    (@Finset.filter _ (fun x : Fin 3 → ZMod 2 ↦ x ∘ e2.symm ∈ TauCeti.binaryHammingCode 2)
      (Classical.decPred _) Finset.univ).image (· ∘ Fin.cast h3)
  else if h5 : i.1 = 5 then
    let e3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3 :=
      (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
    let ext5 : (Fin 5 → ZMod 2) → (Fin 7 → ZMod 2) := fun y k ↦
      if hk : k.1 < 5 then y ⟨k.1, hk⟩ else 0
    (@Finset.filter _ (fun y : Fin 5 → ZMod 2 ↦ ext5 y ∘ e3.symm ∈ TauCeti.binaryHammingCode 3)
      (Classical.decPred _) Finset.univ).image (· ∘ Fin.cast h5)
  else if h7 : i.1 = 7 then
    let e3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3 :=
      (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
    (@Finset.filter _ (fun x : Fin 7 → ZMod 2 ↦ x ∘ e3.symm ∈ TauCeti.binaryHammingCode 3)
      (Classical.decPred _) Finset.univ).image (· ∘ Fin.cast h7)
  else ∅

theorem CH_std_def (i : Fin 8) :
    CH_std i =
      if h1 : i.1 = 1 then ({0} : Finset (Fin 1 → ZMod 2)).image (· ∘ Fin.cast h1)
      else if h3 : i.1 = 3 then
        let e2 : Fin 3 ≃ TauCeti.NonzeroBitVec 2 :=
          (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
        (@Finset.filter _ (fun x : Fin 3 → ZMod 2 ↦ x ∘ e2.symm ∈ TauCeti.binaryHammingCode 2)
          (Classical.decPred _) Finset.univ).image (· ∘ Fin.cast h3)
      else if h5 : i.1 = 5 then
        let e3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3 :=
          (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
        let ext5 : (Fin 5 → ZMod 2) → (Fin 7 → ZMod 2) := fun y k ↦
          if hk : k.1 < 5 then y ⟨k.1, hk⟩ else 0
        (@Finset.filter _ (fun y : Fin 5 → ZMod 2 ↦
          ext5 y ∘ e3.symm ∈ TauCeti.binaryHammingCode 3)
          (Classical.decPred _) Finset.univ).image (· ∘ Fin.cast h5)
      else if h7 : i.1 = 7 then
        let e3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3 :=
          (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
        (@Finset.filter _ (fun x : Fin 7 → ZMod 2 ↦ x ∘ e3.symm ∈ TauCeti.binaryHammingCode 3)
          (Classical.decPred _) Finset.univ).image (· ∘ Fin.cast h7)
      else ∅ := by
  rfl

private lemma card_image_cast {k m : ℕ} (h : m = k) (C : Finset (Fin k → ZMod 2)) :
    (C.image (· ∘ Fin.cast h)).card = C.card := by
  refine Finset.card_image_of_injective C fun f g hfg ↦ ?_
  ext j; simpa using congrFun hfg (Fin.cast h.symm j)

private lemma minDist_image_cast {k m : ℕ} (h : m = k) (C : Finset (Fin k → ZMod 2))
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 3 ≤ hammingDist a b) :
    ∀ a ∈ C.image (· ∘ Fin.cast h), ∀ b ∈ C.image (· ∘ Fin.cast h),
      a ≠ b → 3 ≤ hammingDist a b := by
  intro a ha b hb hab
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  have hd : hammingDist (a' ∘ Fin.cast h) (b' ∘ Fin.cast h) = hammingDist a' b' := by
    rw [TauCeti.hammingDist_eq_hammingNorm_sub, TauCeti.hammingDist_eq_hammingNorm_sub]
    exact Equiv.hammingNorm_comp (finCongr h) (a' - b')
  rw [hd]
  exact hC a' ha' b' hb' fun h0 ↦ hab (by rw [h0])

private lemma reindexed_hamming_card {m k : ℕ} (e : Fin k ≃ TauCeti.NonzeroBitVec m) :
    (@Finset.filter _ (fun x : Fin k → ZMod 2 ↦ x ∘ e.symm ∈ TauCeti.binaryHammingCode m)
      (Classical.decPred _) Finset.univ).card = 2 ^ (2 ^ m - 1 - m) := by
  classical
  let C := @Finset.filter _ (fun x : Fin k → ZMod 2 ↦ x ∘ e.symm ∈ TauCeti.binaryHammingCode m)
    (Classical.decPred _) Finset.univ
  have hcard : C.card = Nat.card (TauCeti.binaryHammingCode m) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe C]
    refine Fintype.card_of_bijective
      (f := fun x : C ↦ (⟨x.1 ∘ e.symm, (Finset.mem_filter.mp x.2).2⟩ :
        TauCeti.binaryHammingCode m)) ⟨?_, ?_⟩
    · rintro ⟨x, _⟩ ⟨y, _⟩ h
      ext i; simpa using congrFun (congrArg Subtype.val h) (e i)
    · rintro ⟨y, hy⟩
      refine ⟨⟨y ∘ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have heq : (y ∘ e) ∘ e.symm = y := by ext u; simp
           rwa [heq]⟩⟩, by ext u; simp⟩
  rw [hcard, TauCeti.natCard_binaryHammingCode]

private lemma reindexed_hamming_minDist {m k : ℕ} (e : Fin k ≃ TauCeti.NonzeroBitVec m) :
    ∀ a ∈ @Finset.filter _ (fun x : Fin k → ZMod 2 ↦ x ∘ e.symm ∈ TauCeti.binaryHammingCode m)
        (Classical.decPred _) Finset.univ,
      ∀ b ∈ @Finset.filter _ (fun x : Fin k → ZMod 2 ↦ x ∘ e.symm ∈ TauCeti.binaryHammingCode m)
          (Classical.decPred _) Finset.univ,
        a ≠ b → 3 ≤ hammingDist a b := by
  classical
  intro a ha b hb hab
  rw [Finset.mem_filter] at ha hb
  have hsub : (a - b) ∘ e.symm ∈ TauCeti.binaryHammingCode m :=
    (TauCeti.binaryHammingCode m).sub_mem ha.2 hb.2
  have hne : (a - b) ∘ e.symm ≠ 0 := fun h0 ↦ hab <| sub_eq_zero.mp <| by
    ext i; simpa using congrFun h0 (e i)
  have h3 := TauCeti.three_le_hammingNorm_of_mem_binaryHammingCode hsub hne
  rwa [Equiv.hammingNorm_comp, ← TauCeti.hammingDist_eq_hammingNorm_sub] at h3

private lemma shortened5_minDist_and_card (e3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3) :
    let ext5 : (Fin 5 → ZMod 2) → (Fin 7 → ZMod 2) := fun y k ↦
      if hk : k.1 < 5 then y ⟨k.1, hk⟩ else 0
    let C5 : Finset (Fin 5 → ZMod 2) :=
      @Finset.filter _ (fun y : Fin 5 → ZMod 2 ↦ ext5 y ∘ e3.symm ∈ TauCeti.binaryHammingCode 3)
        (Classical.decPred _) Finset.univ
    (∀ a ∈ C5, ∀ b ∈ C5, a ≠ b → 3 ≤ hammingDist a b) ∧ 4 ≤ C5.card := by
  classical
  intro ext5 C5
  let s5 : Set (TauCeti.NonzeroBitVec 3) := Set.range fun j : Fin 5 ↦ e3 ⟨j.1, by omega⟩
  let e5 : Fin 5 ≃ ↥s5 :=
    { toFun := fun j ↦ ⟨e3 ⟨j.1, by omega⟩, ⟨j, rfl⟩⟩
      invFun := fun u ↦ ⟨(e3.symm u.1).1, by
        rcases u.2 with ⟨j, hj⟩
        have hval : e3.symm u.1 = ⟨j.1, by omega⟩ := by rw [← hj, e3.symm_apply_apply]
        rw [hval]; exact j.2⟩
      left_inv := fun j ↦ by ext; simp [e3.symm_apply_apply]
      right_inv := fun u ↦ by
        ext1
        rcases u.2 with ⟨j, hj⟩
        have hval : e3.symm u.1 = ⟨j.1, by omega⟩ := by rw [← hj, e3.symm_apply_apply]
        simp [hval, hj] }
  let S5 := TauCeti.shorten (TauCeti.binaryHammingCode 3) s5
  have hmem_iff : ∀ y : Fin 5 → ZMod 2,
      y ∈ C5 ↔ y ∘ e5.symm ∈ S5 := fun y ↦ by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ y)]
    dsimp only [S5]
    rw [TauCeti.mem_shorten_iff_extend_mem]
    have hext_eq : Subtype.val.extend (y ∘ e5.symm) 0 = ext5 y ∘ e3.symm := by
      ext u
      by_cases hu : u ∈ s5
      · rcases hu with ⟨j, hj⟩
        have hu' : u = (e5 j).1 := hj.symm
        rw [hu']
        have h1 := Function.Injective.extend_apply Subtype.val_injective (y ∘ e5.symm) 0 (e5 j)
        rw [h1, Function.comp_apply, e5.symm_apply_apply]
        have hj' : (e3.symm (e5 j).1).1 = j.1 := by
          change (e3.symm (e3 ⟨j.1, by omega⟩)).1 = j.1
          simp [e3.symm_apply_apply]
        simp [ext5, hj', j.2]
      · rw [Function.extend_apply' (f := (Subtype.val : ↥s5 → TauCeti.NonzeroBitVec 3))
            (y ∘ e5.symm) 0 u fun ⟨u', hu'⟩ ↦ hu (hu' ▸ u'.2)]
        have hge : ¬(e3.symm u).1 < 5 := fun hlt ↦
          hu ⟨⟨(e3.symm u).1, hlt⟩, by simp [e3.apply_symm_apply]⟩
        simp [ext5, hge]
    rw [hext_eq]
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    have hsub : (a - b) ∘ e5.symm ∈ S5 := S5.sub_mem ((hmem_iff a).mp ha) ((hmem_iff b).mp hb)
    dsimp only [S5] at hsub
    rw [TauCeti.mem_shorten] at hsub
    rcases hsub with ⟨w, hw_mem, hw_zero, hw_eq⟩
    have hne : w ≠ 0 := fun hw0 ↦ hab <| sub_eq_zero.mp <| by
      ext i; have h1 := hw_eq (e5 i); simp [hw0] at h1; exact h1.symm
    have h3 := TauCeti.three_le_hammingNorm_of_mem_binaryHammingCode hw_mem hne
    have hnorm_eq : hammingNorm w = hammingDist a b := by
      rw [TauCeti.hammingDist_eq_hammingNorm_sub, ← Equiv.hammingNorm_comp e5.symm (a - b)]
      simp only [hammingNorm, Finset.card_filter]
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ s5)
        (fun u : TauCeti.NonzeroBitVec 3 ↦ if w u ≠ 0 then 1 else 0)).symm
      have hz : ∑ u ∈ Finset.univ.filter (· ∉ s5), (if w u ≠ 0 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by rw [hw_zero u (Finset.mem_filter.mp hu).2]; simp
      have heq_sub : ∑ u : ↥s5, (if ((a - b) ∘ e5.symm) u ≠ 0 then 1 else 0) =
          ∑ u : ↥s5, if w u.1 ≠ 0 then 1 else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hw_eq u]
      have hsub_eq : ∑ u : ↥s5, (if w u.1 ≠ 0 then 1 else 0) =
          ∑ u ∈ Finset.univ.filter (· ∈ s5), (if w u ≠ 0 then 1 else 0) :=
        (Finset.sum_subtype (Finset.univ.filter (· ∈ s5))
          (fun u ↦ by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ u)])
          (fun u ↦ if w u ≠ 0 then 1 else 0)).symm
      rw [hsplit, hz, add_zero, heq_sub, hsub_eq]
    omega
  · have hcard : C5.card = Nat.card S5 := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe C5]
      refine Fintype.card_of_bijective
        (f := fun x : C5 ↦ (⟨x.1 ∘ e5.symm, (hmem_iff x.1).mp x.2⟩ : S5)) ⟨?_, ?_⟩
      · rintro ⟨x, _⟩ ⟨y, _⟩ h; ext i; simpa using congrFun (congrArg Subtype.val h) (e5 i)
      · rintro ⟨y, hy⟩
        refine ⟨⟨y ∘ e5, (hmem_iff _).mpr (by have heq : (y ∘ e5) ∘ e5.symm = y := by ext u; simp
                                              rwa [heq])⟩, by ext u; simp⟩
    have hcompl : s5ᶜ = ({e3 ⟨5, by decide⟩, e3 ⟨6, by decide⟩} :
        Set (TauCeti.NonzeroBitVec 3)) := by
      ext u
      simp only [Set.mem_compl_iff, s5, Set.mem_range, not_exists, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hu
        let k := e3.symm u
        have hk : e3 k = u := e3.apply_symm_apply u
        have hk_ge : 5 ≤ k.1 := by
          by_contra hlt; exact hu ⟨k.1, by omega⟩ (by simpa using hk)
        have hk7 : k.1 < 7 := k.2
        interval_cases hkv : k.1
        · left; rw [← hk]; congr 1; exact Fin.ext hkv
        · right; rw [← hk]; congr 1; exact Fin.ext hkv
      · rintro (rfl | rfl) j hj <;>
          have := congrArg Fin.val (e3.injective hj) <;> simp at this <;> omega
    have hne : e3 ⟨5, by decide⟩ ≠ e3 ⟨6, by decide⟩ := fun h ↦ by
      have := congrArg Fin.val (e3.injective h); simp at this
    have hncard : s5ᶜ.ncard = 2 := by rw [hcompl, Set.ncard_pair hne]
    have hfin_le := TauCeti.finrank_le_finrank_shorten_add_ncard_compl
      (TauCeti.binaryHammingCode 3) s5
    change Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3) ≤
      Module.finrank (ZMod 2) S5 + s5ᶜ.ncard at hfin_le
    have hfin3 : Module.finrank (ZMod 2) (TauCeti.binaryHammingCode 3) = 4 := by
      rw [TauCeti.finrank_binaryHammingCode]; decide
    rw [hfin3, hncard] at hfin_le
    have hfin_ge2 : 2 ≤ Module.finrank (ZMod 2) S5 := by omega
    rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ Module.finrank (ZMod 2) S5 := Nat.pow_le_pow_right (by decide) hfin_ge2

/-- Every component code `CH_std i` has minimum Hamming distance at least `3`. -/
theorem CH_std_minDist (i : Fin 8) :
    ∀ a ∈ CH_std i, ∀ b ∈ CH_std i, a ≠ b → 3 ≤ hammingDist a b := by
  rw [CH_std_def]
  split_ifs with h1 h3 h5 h7
  · refine minDist_image_cast h1 _ fun a ha b hb hab ↦ ?_
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · exact minDist_image_cast h3 _ (reindexed_hamming_minDist _)
  · exact minDist_image_cast h5 _ (shortened5_minDist_and_card _).1
  · exact minDist_image_cast h7 _ (reindexed_hamming_minDist _)
  · intro a ha; simp at ha

/-- For every odd `i ∈ {1, 3, 5, 7}`, `|(CH_std i)| ≥ 2^i / 8`. -/
theorem CH_std_card_ge (i : Fin 8) (hi : i.1 % 2 = 1) :
    2 ^ i.1 ≤ 8 * (CH_std i).card := by
  rw [CH_std_def]
  split_ifs with h1 h3 h5 h7
  · rw [card_image_cast, Finset.card_singleton, h1]; decide
  · rw [card_image_cast, reindexed_hamming_card, h3]; decide
  · rw [card_image_cast, h5]
    let e3 : Fin 7 ≃ TauCeti.NonzeroBitVec 3 :=
      (Fintype.equivFinOfCardEq (by rw [TauCeti.card_nonzeroBitVec]; decide)).symm
    exact le_trans (by decide : 2 ^ 5 ≤ 8 * 4)
      (Nat.mul_le_mul_left 8 (shortened5_minDist_and_card e3).2)
  · rw [card_image_cast, reindexed_hamming_card, h7]; decide
  · have : i.1 < 8 := i.2
    omega

theorem CH_std_card_div_ge (i : Fin 8) (hi : i.1 % 2 = 1) :
    (2 ^ i.1 : ℝ) / 8 ≤ ((CH_std i).card : ℝ) := by
  have hnat : (2 ^ i.1 : ℝ) ≤ 8 * ((CH_std i).card : ℝ) := by
    exact_mod_cast CH_std_card_ge i hi
  linarith

end StandardShortenedHamming

section CodeCSizeBound

private lemma subseqPair_eq_of_suppPair {n k : ℕ} {a b : Fin n → ZMod 2}
    {T : Finset (Fin n)} (hsupp : suppPair a b = T) (hT : T.card = k)
    (hd : hammingDist a b = k) (j : Fin k) :
    subseqPair a b (Fin.cast hd.symm j) = a (T.orderEmbOfFin hT j) := by
  rw [subseqPair_apply]
  congr 1
  subst hsupp hd
  rfl

private lemma card_codeC1_fiber_eq {n k : ℕ} (hk8 : k < 8) (hk_odd : k % 2 = 1)
    (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2))
    {T : Finset (Fin n)} (hT : T.card = k) :
    (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card =
      (CH ⟨k, hk8⟩).card * 2 ^ (n - k) := by
  let S := Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T
  have hcard_prod : Fintype.card (↥(CH ⟨k, hk8⟩) × ({i : Fin n // i ∉ T} → ZMod 2)) =
      (CH ⟨k, hk8⟩).card * 2 ^ (n - k) := by
    have hcompl : Fintype.card {i : Fin n // i ∉ T} = n - k := by
      have h := Fintype.card_subtype_compl (fun i : Fin n ↦ i ∈ T)
      rw [Fintype.card_fin] at h
      have ht : Fintype.card {i : Fin n // i ∈ T} = T.card := Fintype.card_coe T
      omega
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, ZMod.card, hcompl]
  rw [← hcard_prod, ← Fintype.card_coe S]
  refine Fintype.card_of_bijective
    (f := fun x : S ↦
      have hx_mem := (Finset.mem_filter.mp x.2).2.1
      have hx_supp := (Finset.mem_filter.mp x.2).2.2
      have hdist : hammingDist x.1.1 x.1.2 = k := by rw [← card_suppPair, hx_supp, hT]
      have hx_sub : subseqPair x.1.1 x.1.2 ∘ Fin.cast hdist.symm ∈ CH ⟨k, hk8⟩ := by
        obtain ⟨_, h8, hch⟩ := mem_codeC1.mp hx_mem
        exact subseqPair_comp_cast_mem hdist.symm hk8 h8 hch
      (⟨subseqPair x.1.1 x.1.2 ∘ Fin.cast hdist.symm, hx_sub⟩,
        fun i : {i : Fin n // i ∉ T} ↦ x.1.1 i.1))
    ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hx_supp := (Finset.mem_filter.mp hx).2.2
    have hy_supp := (Finset.mem_filter.mp hy).2.2
    have hx_dist : hammingDist x.1 x.2 = k := by rw [← card_suppPair, hx_supp, hT]
    have hy_dist : hammingDist y.1 y.2 = k := by rw [← card_suppPair, hy_supp, hT]
    have h1 := congrArg (fun p ↦ p.1.1) hxy
    have h2 := congrArg Prod.snd hxy
    dsimp only at h1 h2
    have hfst : x.1 = y.1 := by
      ext i
      by_cases hi : i ∈ T
      · let j : Fin k := (T.orderIsoOfFin hT).symm ⟨i, hi⟩
        have hj_eq : T.orderEmbOfFin hT j = i := by
          change ((T.orderIsoOfFin hT) j).1 = i; simp [j]
        have hxj := subseqPair_eq_of_suppPair hx_supp hT hx_dist j
        have hyj := subseqPair_eq_of_suppPair hy_supp hT hy_dist j
        rw [hj_eq] at hxj hyj
        exact hxj.symm.trans ((congrFun h1 j).trans hyj)
      · exact congrFun h2 ⟨i, hi⟩
    have hsnd : x.2 = y.2 := by
      ext i
      by_cases hi : i ∈ T
      · rw [(zmod2_ne_iff_eq_add_one (x.1 i) (x.2 i)).mp (mem_suppPair.mp (hx_supp ▸ hi)),
          (zmod2_ne_iff_eq_add_one (y.1 i) (y.2 i)).mp (mem_suppPair.mp (hy_supp ▸ hi)), hfst]
      · have hxa := not_not.mp fun hne ↦ hi (hx_supp ▸ mem_suppPair.mpr hne)
        have hya := not_not.mp fun hne ↦ hi (hy_supp ▸ mem_suppPair.mpr hne)
        rw [← hxa, ← hya, hfst]
    exact Subtype.ext (Prod.ext hfst hsnd)
  · rintro ⟨⟨s, hs⟩, g⟩
    let a : Fin n → ZMod 2 := fun i ↦
      if hi : i ∈ T then s ((T.orderIsoOfFin hT).symm ⟨i, hi⟩) else g ⟨i, hi⟩
    let b : Fin n → ZMod 2 := fun i ↦ if i ∈ T then a i + 1 else a i
    have hsupp : suppPair a b = T := by
      ext i; rw [mem_suppPair]
      by_cases hi : i ∈ T <;> simp [b, hi]
    have hdist : hammingDist a b = k := by rw [← card_suppPair, hsupp, hT]
    have hsub_eq : subseqPair a b ∘ Fin.cast hdist.symm = s := by
      ext j
      rw [Function.comp_apply, subseqPair_eq_of_suppPair hsupp hT hdist j]
      dsimp only [a]
      simp only [Finset.orderEmbOfFin_mem T hT j, ↓reduceDIte]
      congr 1; exact (T.orderIsoOfFin hT).symm_apply_eq.mpr rfl
    have hmem_C1 : (a, b) ∈ codeC1 n CH := by
      rw [mem_codeC1, isP1_iff]
      refine ⟨⟨by dsimp only; omega, by dsimp only; rw [hdist]; exact hk_odd⟩, hdist ▸ hk8, ?_⟩
      have hs' : s ∘ Fin.cast hdist ∈ CH ⟨hammingDist a b, hdist ▸ hk8⟩ :=
        subseqPair_comp_cast_mem hdist (hdist ▸ hk8) hk8 hs
      have hcomp : s ∘ Fin.cast hdist = subseqPair a b := by
        ext j
        have h := congrFun hsub_eq (Fin.cast hdist j)
        simpa using h.symm
      rwa [← hcomp]
    refine ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_C1, hsupp⟩⟩, ?_⟩
    exact Prod.ext (Subtype.ext hsub_eq) (by ext ⟨i, hi⟩; simp [a, hi])

/-- Exact cardinality of `codeC1 n CH`. -/
theorem card_codeC1_eq {n : ℕ} (CH : ∀ i : Fin 8, Finset (Fin i.1 → ZMod 2)) :
    (codeC1 n CH).card =
      n.choose 1 * ((CH ⟨1, by decide⟩).card * 2 ^ (n - 1)) +
      n.choose 3 * ((CH ⟨3, by decide⟩).card * 2 ^ (n - 3)) +
      n.choose 5 * ((CH ⟨5, by decide⟩).card * 2 ^ (n - 5)) +
      n.choose 7 * ((CH ⟨7, by decide⟩).card * 2 ^ (n - 7)) := by
  have hfib : (codeC1 n CH).card =
      ∑ T : Finset (Fin n),
        (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
          x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := codeC1 n CH)
      (t := (Finset.univ : Finset (Finset (Fin n)))) (f := fun x ↦ suppPair x.1 x.2)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    congr 1; ext x; simp [and_comm]
  have hzero : ∀ T : Finset (Fin n), T.card ∉ ({1, 3, 5, 7} : Finset ℕ) →
      (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card = 0 := fun T hT ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ ⟨hx1, hxT⟩
    rw [mem_codeC1, isP1_iff] at hx1
    have hcard : hammingDist x.1 x.2 = T.card := by rw [← card_suppPair, hxT]
    rcases hx1 with ⟨⟨h7, hodd⟩, _⟩
    rw [hcard] at h7 hodd
    have hc : T.card ∈ ({1, 3, 5, 7} : Finset ℕ) := by interval_cases T.card <;> simp_all
    exact hT hc
  let P (k : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsplit : ∑ T : Finset (Fin n),
      (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card =
      ∑ k ∈ ({1, 3, 5, 7} : Finset ℕ), ∑ T ∈ P k,
        (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
          x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : Finset (Fin n) ↦ T.card ∈ ({1, 3, 5, 7} : Finset ℕ))]
    have hrest : ∑ T ∈ Finset.univ.filter
        (fun T : Finset (Fin n) ↦ T.card ∉ ({1, 3, 5, 7} : Finset ℕ)),
        (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
          x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card = 0 :=
      Finset.sum_eq_zero fun T hT ↦ hzero T (Finset.mem_filter.mp hT).2
    rw [hrest, add_zero]
    have hbi : Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ∈ ({1, 3, 5, 7} : Finset ℕ)) =
        ({1, 3, 5, 7} : Finset ℕ).biUnion P := by ext T; simp [P]
    rw [hbi, Finset.sum_biUnion]
    intro i _ j _ hij s hsi hsj T hT
    exact absurd ((Finset.mem_powersetCard.mp (hsi hT)).2.symm.trans
      (Finset.mem_powersetCard.mp (hsj hT)).2) hij
  have hsum_k : ∀ k : ℕ, (hk8 : k < 8) → k % 2 = 1 →
      (∑ T ∈ P k, (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card) =
        n.choose k * ((CH ⟨k, hk8⟩).card * 2 ^ (n - k)) := fun k hk8 hko ↦ by
    calc ∑ T ∈ P k, (Finset.univ.filter fun x ↦ x ∈ codeC1 n CH ∧ suppPair x.1 x.2 = T).card
        = ∑ _ ∈ P k, ((CH ⟨k, hk8⟩).card * 2 ^ (n - k)) :=
            Finset.sum_congr rfl fun T hT ↦
              card_codeC1_fiber_eq hk8 hko CH (Finset.mem_powersetCard.mp hT).2
      _ = (P k).card * ((CH ⟨k, hk8⟩).card * 2 ^ (n - k)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = n.choose k * ((CH ⟨k, hk8⟩).card * 2 ^ (n - k)) := by
            rw [Finset.card_powersetCard, Finset.card_fin]
  rw [hfib, hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hsum_k 1 (by decide) (by decide),
    hsum_k 3 (by decide) (by decide), hsum_k 5 (by decide) (by decide),
    hsum_k 7 (by decide) (by decide)]
  ring

/-- `8 * |𝒞_1(n)| ≥ 2^n * (C(n, 1) + C(n, 3) + C(n, 5) + C(n, 7))` for `n ≥ 7` (Eq. (11)). -/
theorem card_codeC1_CH_std_ge {n : ℕ} (hn : 7 ≤ n) :
    2 ^ n * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7) ≤
      8 * (codeC1 n CH_std).card := by
  have hterm : ∀ (k : ℕ) (hk8 : k < 8), k ≤ n → k % 2 = 1 →
      2 ^ n ≤ 8 * ((CH_std ⟨k, hk8⟩).card * 2 ^ (n - k)) := fun k hk8 hkn hko ↦ by
    calc 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
      _ ≤ (8 * (CH_std ⟨k, hk8⟩).card) * 2 ^ (n - k) :=
          Nat.mul_le_mul_right _ (CH_std_card_ge ⟨k, hk8⟩ hko)
      _ = 8 * ((CH_std ⟨k, hk8⟩).card * 2 ^ (n - k)) := by ring
  have h1 := Nat.mul_le_mul_left (n.choose 1) (hterm 1 (by decide) (by omega) (by decide))
  have h3 := Nat.mul_le_mul_left (n.choose 3) (hterm 3 (by decide) (by omega) (by decide))
  have h5 := Nat.mul_le_mul_left (n.choose 5) (hterm 5 (by decide) (by omega) (by decide))
  have h7 := Nat.mul_le_mul_left (n.choose 7) (hterm 7 (by decide) (by omega) (by decide))
  rw [card_codeC1_eq CH_std]
  calc 2 ^ n * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7)
      = n.choose 1 * 2 ^ n + n.choose 3 * 2 ^ n + n.choose 5 * 2 ^ n + n.choose 7 * 2 ^ n := by
          ring
    _ ≤ n.choose 1 * (8 * ((CH_std ⟨1, by decide⟩).card * 2 ^ (n - 1))) +
        n.choose 3 * (8 * ((CH_std ⟨3, by decide⟩).card * 2 ^ (n - 3))) +
        n.choose 5 * (8 * ((CH_std ⟨5, by decide⟩).card * 2 ^ (n - 5))) +
        n.choose 7 * (8 * ((CH_std ⟨7, by decide⟩).card * 2 ^ (n - 7))) := by omega
    _ = 8 * _ := by ring

private lemma card_pairs_hammingDist_eq (n k : ℕ) :
    (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        hammingDist x.1 x.2 = k).card = 2 ^ n * n.choose k := by
  let S := Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    hammingDist x.1 x.2 = k
  have hcard :
      Fintype.card ((Fin n → ZMod 2) × ↥((Finset.univ : Finset (Fin n)).powersetCard k)) =
      2 ^ n * n.choose k := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_fin]
  rw [← hcard, ← Fintype.card_coe S]
  refine Fintype.card_of_bijective
    (f := fun x : S ↦ (x.1.1,
      ⟨suppPair x.1.1 x.1.2, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (card_suppPair _ _).trans (Finset.mem_filter.mp x.2).2⟩⟩))
    ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨h1, hs_sub⟩ := Prod.ext_iff.mp hxy
    have hs : suppPair x.1 x.2 = suppPair y.1 y.2 := congrArg Subtype.val hs_sub
    have h2 : x.2 = y.2 := by
      ext i
      by_cases hi : i ∈ suppPair x.1 x.2
      · rw [(zmod2_ne_iff_eq_add_one (x.1 i) (x.2 i)).mp (mem_suppPair.mp hi),
          (zmod2_ne_iff_eq_add_one (y.1 i) (y.2 i)).mp (mem_suppPair.mp (hs ▸ hi)), h1]
      · have hxa := not_not.mp fun hne ↦ hi (mem_suppPair.mpr hne)
        have hya := not_not.mp fun hne ↦ hi (hs ▸ mem_suppPair.mpr hne)
        rw [← hxa, ← hya, h1]
    exact Subtype.ext (Prod.ext h1 h2)
  · rintro ⟨a, ⟨T, hT⟩⟩
    obtain ⟨_, hTk⟩ := Finset.mem_powersetCard.mp hT
    let b : Fin n → ZMod 2 := fun i ↦ if i ∈ T then a i + 1 else a i
    have hsupp : suppPair a b = T := by
      ext i; rw [mem_suppPair]
      by_cases hi : i ∈ T <;> simp [b, hi]
    have hdist : hammingDist a b = k := by rw [← card_suppPair, hsupp, hTk]
    exact ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩⟩, by simp [hsupp]⟩

/-- Total size of `codeC2 v u` summed over all syndromes `u : Fin v → ZMod 2`. -/
theorem sum_card_codeC2 (v : ℕ) :
    ∑ u : Fin v → ZMod 2, (codeC2 v u).card =
      2 ^ (2 ^ v - 2) * ∑ k ∈ Finset.Icc 9 (2 ^ v - 2), (2 ^ v - 2).choose k := by
  let n := 2 ^ v - 2
  let P2 := Finset.univ.filter (isP2 (n := n))
  have hfib : P2.card = ∑ u : Fin v → ZMod 2, (codeC2 v u).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P2) (t := (Finset.univ : Finset (Fin v → ZMod 2)))
      (f := codeClSyndrome v) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    congr 1; ext x; simp [P2, codeC2_def, mem_codeClCoset, and_comm]
  rw [← hfib]
  have hunion : P2 = (Finset.Icc 9 n).biUnion
      (fun k ↦ Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        hammingDist x.1 x.2 = k) := by
    ext x
    simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and, isP2_iff, Finset.mem_biUnion,
      Finset.mem_Icc]
    refine ⟨fun h9 ↦ ⟨hammingDist x.1 x.2, ⟨h9, ?_⟩, rfl⟩, ?_⟩
    · rw [← card_suppPair]; exact (Finset.card_le_univ _).trans_eq (Finset.card_fin n)
    · rintro ⟨k, ⟨h9, _⟩, rfl⟩; exact h9
  have hpart : P2.card = ∑ k ∈ Finset.Icc 9 n,
      (Finset.univ.filter fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
        hammingDist x.1 x.2 = k).card := by
    rw [hunion, Finset.card_biUnion]
    intro i _ j _ hij s hsi hsj x hx
    exact absurd ((Finset.mem_filter.mp (hsi hx)).2.symm.trans (Finset.mem_filter.mp (hsj hx)).2)
      hij
  rw [hpart, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ card_pairs_hammingDist_eq n k

/-- Averaging argument: for `v ≥ 2`, some coset `u` achieves at least the average size of
`codeC2 v u`. -/
theorem exists_u_card_codeC2_ge {v : ℕ} (hv : 2 ≤ v) :
    ∃ u : Fin v → ZMod 2,
      2 ^ (2 ^ v - 2) * ∑ k ∈ Finset.Icc 9 (2 ^ v - 2), (2 ^ v - 2).choose k ≤
        ((2 ^ v - 2) + 2) * (codeC2 v u).card := by
  have h2 : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv)
  rw [Nat.sub_add_cancel h2]
  by_contra! hall
  have hsum_lt : ∑ u : Fin v → ZMod 2, 2 ^ v * (codeC2 v u).card <
      ∑ _ : Fin v → ZMod 2,
        2 ^ (2 ^ v - 2) * ∑ k ∈ Finset.Icc 9 (2 ^ v - 2), (2 ^ v - 2).choose k :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hall u
  rw [← Finset.mul_sum, sum_card_codeC2 v, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, smul_eq_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma choose_succ_mul_eq (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]

private lemma choose_ineq_ge_30 {n : ℕ} (hn : 30 ≤ n) :
    8 * ∑ k ∈ Finset.range 9, n.choose k + 8 * (n + 2) ≤
      (n + 2) * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7) := by
  have hc0 : n.choose 0 = 1 := Nat.choose_zero_right n
  have hc1 : n.choose 1 = n := Nat.choose_one_right n
  have hc12 : n.choose 1 ≤ n.choose 2 := by
    have h : 2 * n.choose 2 = (n - 1) * n.choose 1 := choose_succ_mul_eq n 1
    have hmul : 2 * n.choose 1 ≤ (n - 1) * n.choose 1 :=
      Nat.mul_le_mul_right (n.choose 1) (by omega)
    omega
  have hc23 : n.choose 2 ≤ n.choose 3 := by
    have h : 3 * n.choose 3 = (n - 2) * n.choose 2 := choose_succ_mul_eq n 2
    have hmul : 3 * n.choose 2 ≤ (n - 2) * n.choose 2 :=
      Nat.mul_le_mul_right (n.choose 2) (by omega)
    omega
  have hc34 : 6 * n.choose 3 ≤ n.choose 4 := by
    have h : 4 * n.choose 4 = (n - 3) * n.choose 3 := choose_succ_mul_eq n 3
    have hmul : 24 * n.choose 3 ≤ (n - 3) * n.choose 3 :=
      Nat.mul_le_mul_right (n.choose 3) (by omega)
    omega
  have hlow : ∑ k ∈ Finset.range 5, n.choose k + (n + 2) ≤ 2 * n.choose 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    omega
  have hsum9 : ∑ k ∈ Finset.range 9, n.choose k =
      ∑ k ∈ Finset.range 5, n.choose k + n.choose 5 + n.choose 6 + n.choose 7 + n.choose 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
  have hc5 : 5 * n.choose 5 = (n - 4) * n.choose 4 := choose_succ_mul_eq n 4
  have hc6 : 6 * n.choose 6 = (n - 5) * n.choose 5 := choose_succ_mul_eq n 5
  have hc7 : 7 * n.choose 7 = (n - 6) * n.choose 6 := choose_succ_mul_eq n 6
  have hc8 : 8 * n.choose 8 = (n - 7) * n.choose 7 := choose_succ_mul_eq n 7
  have h210_5 : 210 * n.choose 5 = 42 * (n - 4) * n.choose 4 := by
    calc 210 * n.choose 5 = 42 * (5 * n.choose 5) := by ring
      _ = 42 * (n - 4) * n.choose 4 := by rw [hc5]; ring
  have h210_6 : 210 * n.choose 6 = 7 * (n - 5) * (n - 4) * n.choose 4 := by
    calc 210 * n.choose 6 = 35 * (6 * n.choose 6) := by ring
      _ = 7 * (n - 5) * (5 * n.choose 5) := by rw [hc6]; ring
      _ = 7 * (n - 5) * (n - 4) * n.choose 4 := by rw [hc5]; ring
  have h210_7 : 210 * n.choose 7 = (n - 6) * (n - 5) * (n - 4) * n.choose 4 := by
    calc 210 * n.choose 7 = 30 * (7 * n.choose 7) := by ring
      _ = 5 * (n - 6) * (6 * n.choose 6) := by rw [hc7]; ring
      _ = (n - 6) * (n - 5) * (5 * n.choose 5) := by rw [hc6]; ring
      _ = (n - 6) * (n - 5) * (n - 4) * n.choose 4 := by rw [hc5]; ring
  have hpoly : 3360 * n.choose 4 + 8 * (42 * (n - 4) * n.choose 4) +
      8 * (7 * (n - 5) * (n - 4) * n.choose 4) ≤
      (n + 2) * (42 * (n - 4) * n.choose 4) +
      ((n - 6) * (n - 5) * (n - 4) * n.choose 4) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h4 : m + 30 - 4 = m + 26 := by omega
    have h5 : m + 30 - 5 = m + 25 := by omega
    have h6 : m + 30 - 6 = m + 24 := by omega
    have hcoeff : 3360 + 8 * (42 * (m + 26)) + 8 * (7 * (m + 25) * (m + 26)) ≤
        (m + 30 + 2) * (42 * (m + 26)) + (m + 24) * (m + 25) * (m + 26) := by
      rw [show (m + 30 + 2) * (42 * (m + 26)) + (m + 24) * (m + 25) * (m + 26) =
          3360 + 8 * (42 * (m + 26)) + 8 * (7 * (m + 25) * (m + 26)) +
            (2048 + 1118 * m + 61 * m ^ 2 + m ^ 3) by ring]
      exact Nat.le_add_right _ _
    have hmul := Nat.mul_le_mul_right ((m + 30).choose 4) hcoeff
    rw [h4, h5, h6]
    calc 3360 * (m + 30).choose 4 + 8 * (42 * (m + 26) * (m + 30).choose 4) +
          8 * (7 * (m + 25) * (m + 26) * (m + 30).choose 4)
        = (3360 + 8 * (42 * (m + 26)) + 8 * (7 * (m + 25) * (m + 26))) *
            (m + 30).choose 4 := by ring
      _ ≤ ((m + 30 + 2) * (42 * (m + 26)) + (m + 24) * (m + 25) * (m + 26)) *
            (m + 30).choose 4 := hmul
      _ = (m + 30 + 2) * (42 * (m + 26) * (m + 30).choose 4) +
            (m + 24) * (m + 25) * (m + 26) * (m + 30).choose 4 := by ring
  have h210_ineq : 210 * (16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 +
      (n + 1) * n.choose 7) ≤
      210 * ((n + 2) * n.choose 5 + (n + 2) * n.choose 7) := by
    calc 210 * (16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 + (n + 1) * n.choose 7)
        = 3360 * n.choose 4 + 8 * (210 * n.choose 5) + 8 * (210 * n.choose 6) +
            (n + 1) * (210 * n.choose 7) := by ring
      _ = 3360 * n.choose 4 + 8 * (42 * (n - 4) * n.choose 4) +
            8 * (7 * (n - 5) * (n - 4) * n.choose 4) +
            (n + 1) * (210 * n.choose 7) := by rw [h210_5, h210_6]
      _ ≤ (n + 2) * (42 * (n - 4) * n.choose 4) +
            ((n - 6) * (n - 5) * (n - 4) * n.choose 4) +
            (n + 1) * (210 * n.choose 7) := by omega
      _ = (n + 2) * (210 * n.choose 5) + 210 * n.choose 7 +
            (n + 1) * (210 * n.choose 7) := by rw [← h210_5, ← h210_7]
      _ = 210 * ((n + 2) * n.choose 5 + (n + 2) * n.choose 7) := by ring
  have hstep : 16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 + (n + 1) * n.choose 7 ≤
      (n + 2) * n.choose 5 + (n + 2) * n.choose 7 := by omega
  have hlhs_le : 8 * ∑ k ∈ Finset.range 9, n.choose k + 8 * (n + 2) ≤
      16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 + (n + 1) * n.choose 7 := by
    have hn7 : 8 + (n - 7) = n + 1 := by omega
    calc 8 * ∑ k ∈ Finset.range 9, n.choose k + 8 * (n + 2)
        = 8 * (∑ k ∈ Finset.range 5, n.choose k + (n + 2)) + 8 * n.choose 5 + 8 * n.choose 6 +
            8 * n.choose 7 + 8 * n.choose 8 := by rw [hsum9]; ring
      _ ≤ 8 * (2 * n.choose 4) + 8 * n.choose 5 + 8 * n.choose 6 + 8 * n.choose 7 +
            (n - 7) * n.choose 7 := by rw [hc8]; omega
      _ = 16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 +
            (8 + (n - 7)) * n.choose 7 := by ring
      _ = 16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 + (n + 1) * n.choose 7 := by rw [hn7]
  calc 8 * ∑ k ∈ Finset.range 9, n.choose k + 8 * (n + 2)
      ≤ 16 * n.choose 4 + 8 * n.choose 5 + 8 * n.choose 6 + (n + 1) * n.choose 7 := hlhs_le
    _ ≤ (n + 2) * n.choose 5 + (n + 2) * n.choose 7 := hstep
    _ ≤ (n + 2) * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7) := by
          have : 0 ≤ (n + 2) * (n.choose 1 + n.choose 3) := Nat.zero_le _
          linarith

/-- For `n ≥ 30`, the correction term `B(n)` (`ALD-Olgica.tex`, line 1330) satisfies
`B(n) ≥ n + 2`. -/
theorem polyB_ge_add_two {n : ℕ} (hn : 30 ≤ n) :
    (n : ℝ) + 2 ≤
      ∑ k ∈ ({1, 3, 5, 7} : Finset ℕ), (((n : ℝ) + 2) * (n.choose k : ℝ)) / 8 -
        ∑ k ∈ Finset.range 9, (n.choose k : ℝ) := by
  have hineq : (8 : ℝ) * ∑ k ∈ Finset.range 9, (n.choose k : ℝ) + 8 * ((n : ℝ) + 2) ≤
      ((n : ℝ) + 2) *
        ((n.choose 1 : ℝ) + (n.choose 3 : ℝ) + (n.choose 5 : ℝ) + (n.choose 7 : ℝ)) := by
    exact_mod_cast choose_ineq_ge_30 hn
  have hsum : ∑ k ∈ ({1, 3, 5, 7} : Finset ℕ), (((n : ℝ) + 2) * (n.choose k : ℝ)) / 8 =
      ((n : ℝ) + 2) *
        ((n.choose 1 : ℝ) + (n.choose 3 : ℝ) + (n.choose 5 : ℝ) + (n.choose 7 : ℝ)) / 8 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsum]
  linarith

/-- Lower bound for `𝒞(2^v - 2)` at `v ≥ 5` (`ALD-Olgica.tex`, lines 1310–1332): there exists
a syndrome `u ∈ 𝔽_2^v` such that `𝒞(2^v - 2)` has minimum ALD at least `3` and cardinality at
least `4^n / (n + 2) + 2^n`, yielding `4^n / (n + 2) + 2^n ≤ A_1(n, 3)`. -/
theorem lem_codeC_card_v5 {v : ℕ} (hv : 5 ≤ v) :
    let n : ℕ := 2 ^ v - 2
    (∃ u : Fin v → ZMod 2,
      IsALDCode 1 3 (codeC v CH_std u) ∧
      (4 ^ n : ℝ) / ((n : ℝ) + 2) + (2 ^ n : ℝ) ≤ ((codeC v CH_std u).card : ℝ)) ∧
    (4 ^ n : ℝ) / ((n : ℝ) + 2) + (2 ^ n : ℝ) ≤ (aldMaxSize 1 n 3 : ℝ) := by
  intro n
  have h2pow : 2 ^ 5 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
  have hn30 : 30 ≤ n := by dsimp only [n]; omega
  obtain ⟨u, hu2⟩ := exists_u_card_codeC2_ge (by omega : 2 ≤ v)
  have hu1 : 2 ^ n * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7) ≤
      8 * (codeC1 n CH_std).card :=
    card_codeC1_CH_std_ge (by omega : 7 ≤ n)
  have hchoose_split : ∑ k ∈ Finset.range 9, n.choose k + ∑ k ∈ Finset.Icc 9 n, n.choose k =
      2 ^ n := by
    have hle9 : 9 ≤ n + 1 := by omega
    have hr := Nat.sum_range_choose n
    have hpart : Finset.range (n + 1) = Finset.range 9 ∪ Finset.Icc 9 n := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range 9) (Finset.Icc 9 n) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_range] at hk1; simp only [Finset.mem_Icc] at hk2; omega
    rw [hpart, Finset.sum_union hdisj] at hr
    exact hr
  have h4n : 4 ^ n = 2 ^ n * 2 ^ n := by
    calc 4 ^ n = (2 * 2) ^ n := rfl
      _ = 2 ^ n * 2 ^ n := mul_pow 2 2 n
  have hnat_bound : 8 * (4 ^ n + (n + 2) * 2 ^ n) ≤ 8 * ((n + 2) * (codeC v CH_std u).card) := by
    have hineq := choose_ineq_ge_30 hn30
    have ha := Nat.mul_le_mul_left (n + 2) hu1
    have hb : 8 * (2 ^ n * ∑ k ∈ Finset.Icc 9 n, n.choose k) ≤
        8 * ((n + 2) * (codeC2 v u).card) := Nat.mul_le_mul_left 8 hu2
    calc 8 * (4 ^ n + (n + 2) * 2 ^ n)
        = 2 ^ n * (8 * 2 ^ n + 8 * (n + 2)) := by rw [h4n]; ring
      _ = 2 ^ n * (8 * ∑ k ∈ Finset.range 9, n.choose k + 8 * (n + 2) +
            8 * ∑ k ∈ Finset.Icc 9 n, n.choose k) := by rw [← hchoose_split]; ring
      _ ≤ 2 ^ n * ((n + 2) * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7) +
            8 * ∑ k ∈ Finset.Icc 9 n, n.choose k) := Nat.mul_le_mul_left _ (by omega)
      _ = (n + 2) * (2 ^ n * (n.choose 1 + n.choose 3 + n.choose 5 + n.choose 7)) +
            8 * (2 ^ n * ∑ k ∈ Finset.Icc 9 n, n.choose k) := by ring
      _ ≤ (n + 2) * (8 * (codeC1 n CH_std).card) + 8 * ((n + 2) * (codeC2 v u).card) := by
          exact Nat.add_le_add ha hb
      _ = 8 * ((n + 2) * (codeC v CH_std u).card) := by rw [card_codeC v CH_std u]; ring
  have hreal : (4 ^ n : ℝ) / ((n : ℝ) + 2) + (2 ^ n : ℝ) ≤ ((codeC v CH_std u).card : ℝ) := by
    have hnat' : 4 ^ n + (n + 2) * 2 ^ n ≤ (n + 2) * (codeC v CH_std u).card :=
      Nat.le_of_mul_le_mul_left hnat_bound (by decide)
    have hcast : (4 ^ n : ℝ) + ((n : ℝ) + 2) * (2 ^ n : ℝ) ≤
        ((n : ℝ) + 2) * ((codeC v CH_std u).card : ℝ) := by exact_mod_cast hnat'
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_add' _ _ _ (ne_of_gt hpos), div_le_iff₀ hpos]
    linarith
  have hald : IsALDCode 1 3 (codeC v CH_std u) := lem_codeC_dist3 CH_std CH_std_minDist u
  have hmax : ((codeC v CH_std u).card : ℝ) ≤ (aldMaxSize 1 n 3 : ℝ) := by
    exact_mod_cast card_le_aldMaxSize hald
  exact ⟨⟨u, hald, hreal⟩, hreal.trans hmax⟩

end CodeCSizeBound

end Papers.arxiv_1506_00740
