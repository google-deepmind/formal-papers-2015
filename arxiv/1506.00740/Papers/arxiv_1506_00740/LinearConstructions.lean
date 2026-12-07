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
public import PaperLib.InformationTheory.Coding.BinaryBCH
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Asymmetric Lee Distance Lower Bounds from Linear Code Constructions

This module formalizes Section 5 of Gabrys–Kiah–Milenkovic
(`arXiv:1506.00740v5`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Distance-three linear code `𝒞_l(2^v - 2)` and cosets `𝒞_{l, u}(2^v - 2)`**:
   `colsH01`, `codeClSyndrome`, `codeClCoset`, `codeCl`, `lem_construct1` (Lemma 14),
   `cor_construct1lc` (Eq. (9), Corollary 15), `codeClSyndrome_surjective`, exact coset
   cardinality `(codeClCoset v u).card = 4 ^ (2 ^ v - 2) / 2 ^ v`, and the lower-and-upper
   sandwich against Proposition 8 (`prop_optimal1`).
2. **General linear construction `𝒞_L(n)` (Lemma 16, Eq. (10))**:
   `codeCL`, `mem_codeCL_iff_mulVec`, and `lem_d3linear` showing `IsALDCode 1 d (codeCL H)`
   whenever `ker H.mulVecLin` has minimum Hamming weight at least `d`.
3. **Shortened binary BCH `d = 5` codes and sphere-packing comparisons**:
   `exists_codeCL_bch_d5` (`v ≥ 2`, using `{0}` via `H = 1` at `v = 2` since `2^2 - 1 = 3 < 5`
   precludes nontrivial `d_H ≥ 5` codes per `bch_v2_length_lt_five`, and one-bit shortened
   primitive binary BCH codes for `v ≥ 3`), the binary length-`2n` `d_H ≥ 9` comparison across
   all `v ≥ 2` (`binary_d9_card_le_codeCL`, `binary_d9_sphere_packing_le_codeCL` for `v ≥ 4`, and
   `binary_d9_sphere_packing_intermediate_counterexample` at `v = 2, 3`), the Proposition 9
   sandwich (`v ≥ 3`), and the counterexample/repair on the quaternary sphere-packing comparison
   (`quaternary_sphere_packing_counterexample_v5` and `quaternary_sphere_packing_repaired_v6`).

## Main declarations

* `Papers.arxiv_1506_00740.colsH01`, `Papers.arxiv_1506_00740.codeClSyndrome`,
  `Papers.arxiv_1506_00740.codeClCoset`, `Papers.arxiv_1506_00740.codeCl`.
* `Papers.arxiv_1506_00740.lem_construct1`, `Papers.arxiv_1506_00740.cor_construct1lc`,
  `Papers.arxiv_1506_00740.codeClSyndrome_surjective`,
  `Papers.arxiv_1506_00740.card_codeClCoset`,
  `Papers.arxiv_1506_00740.aldMaxSize_d3_sandwich_prop_optimal1`.
* `Papers.arxiv_1506_00740.codeCL`, `Papers.arxiv_1506_00740.mem_codeCL_iff_mulVec`,
  `Papers.arxiv_1506_00740.lem_d3linear`.
* `Papers.arxiv_1506_00740.bch_v2_length_lt_five`,
  `Papers.arxiv_1506_00740.exists_codeCL_bch_d5`,
  `Papers.arxiv_1506_00740.binary_d9_sphere_packing`,
  `Papers.arxiv_1506_00740.binary_ballVolume_4_ge_sq`,
  `Papers.arxiv_1506_00740.binary_d9_sphere_packing_intermediate_counterexample`,
  `Papers.arxiv_1506_00740.binary_d9_sphere_packing_le_codeCL`,
  `Papers.arxiv_1506_00740.binary_d9_card_le_codeCL`,
  `Papers.arxiv_1506_00740.aldMaxSize_d5_sandwich_prop_simple`.
* `Papers.arxiv_1506_00740.quaternary_sphere_packing_counterexample_v5`,
  `Papers.arxiv_1506_00740.quaternary_sphere_packing_repaired_v6`.

## Source correspondence

* `ALD-Olgica.tex` lines 1113–1209 (Section 5):
  - Lines 1117–1124: `colsH01`, `codeClSyndrome`, `codeCl`.
  - Lines 1134–1147 (Lemma 14): `lem_construct1`.
  - Lines 1149–1159 (Eq. (9), Corollary 15): `codeClCoset`, `cor_construct1lc`,
    `codeClSyndrome_surjective`, `card_codeClCoset`.
  - Lines 1161–1162: `aldMaxSize_d3_sandwich_prop_optimal1`.
  - Lines 1166–1189 (Lemma 16, Eq. (10)): `codeCL`, `mem_codeCL_iff_mulVec`, `lem_d3linear`.
  - Lines 1191–1199: `bch_v2_length_lt_five`, `exists_codeCL_bch_d5`,
    `binary_d9_sphere_packing`, `binary_ballVolume_4_ge_sq`,
    `binary_d9_sphere_packing_intermediate_counterexample`, `binary_d9_sphere_packing_le_codeCL`,
    `binary_d9_card_le_codeCL`, `aldMaxSize_d5_sandwich_prop_simple`.
  - Lines 1201–1208: `quaternary_sphere_packing_counterexample_v5`,
    `quaternary_sphere_packing_repaired_v6`.

## Formalization notes

* **Binary BCH `d = 5` & sphere-packing comparison at `v = 2, 3` (`ALD-Olgica.tex`
  lines 1193–1198)**: at `v = 2`, primitive BCH length `2^2 - 1 = 3 < 5` precludes nontrivial
  `d_H ≥ 5` codes (`bch_v2_length_lt_five`), leaving only `{0}` of size `1 ≥ 1/4`
  (`exists_codeCL_bch_d5`); moreover, while the paper's cardinal conclusion
  `Nat.card C ≤ (codeCL H).card` holds for all `v ≥ 2` (`binary_d9_card_le_codeCL`), the direct
  real comparison `2^(2n) / V_2(2n, 4) ≤ 4^n / (2n + 2)^2` fails at `v = 2` (`1 > 1/4`) and
  `v = 3` (`64/57 > 1`) (`binary_d9_sphere_packing_intermediate_counterexample`) and holds for
  `v ≥ 4` (`binary_d9_sphere_packing_le_codeCL`).
* **Quaternary sphere-packing comparison (`ALD-Olgica.tex` line 1207)**: the paper asserts that
  `4^n / ∑_{j=0}^2 C(n, j) 3^j < 4^n / (2n + 2)^2` holds for all `v ≥ 5` (where
  `n = 2^(v - 1) - 1`). At `v = 5` (`n = 15`),
  `∑_{j=0}^2 C(15, j) 3^j = 991 < 1024 = (2 * 15 + 2)^2`, so the strict inequality reverses
  (`quaternary_sphere_packing_counterexample_v5`). The repaired threshold `v ≥ 6` (`n ≥ 31`)
  holds unconditionally (`quaternary_sphere_packing_repaired_v6`).
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators Matrix

section DistanceThreeLinear

private lemma zmod2_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Number of nonzero vectors in `𝔽_2^v` other than `1_v` is `2^v - 2`. -/
theorem card_ne_zero_ne_one (v : ℕ) :
    Fintype.card { u : Fin v → ZMod 2 // u ≠ 0 ∧ u ≠ 1 } = 2 ^ v - 2 := by
  by_cases hv : v < 2
  · have hemp : IsEmpty { u : Fin v → ZMod 2 // u ≠ 0 ∧ u ≠ 1 } := by
      refine ⟨fun ⟨u, hu0, hu1⟩ ↦ ?_⟩
      interval_cases v
      · exact hu0 (Subsingleton.elim u 0)
      · rcases zmod2_dichotomy (u 0) with h | h
        · exact hu0 (funext fun i ↦ by fin_cases i; exact h)
        · exact hu1 (funext fun i ↦ by fin_cases i; exact h)
    rw [Fintype.card_eq_zero]
    interval_cases v <;> decide
  · have hv2 : 2 ≤ v := Nat.le_of_not_lt hv
    have h01 : (0 : Fin v → ZMod 2) ≠ 1 := by
      intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp at h0
    have heqv : { u : Fin v → ZMod 2 // u ≠ 0 ∧ u ≠ 1 } ≃
        { u : Fin v → ZMod 2 // u ∉ ({0, 1} : Finset (Fin v → ZMod 2)) } :=
      Equiv.subtypeEquivRight fun u ↦ by simp [not_or]
    rw [Fintype.card_congr heqv, Fintype.card_subtype_compl, Fintype.card_coe,
      Finset.card_pair h01, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Columns of the parity-check matrix `H_{0,1} ∈ 𝔽_2^{v × (2^v - 2)}`, consisting of all
nonzero vectors in `𝔽_2^v` other than the all-ones vector `1_v`. -/
noncomputable def colsH01 (v : ℕ) : Fin (2 ^ v - 2) → (Fin v → ZMod 2) :=
  fun i ↦ ((Fintype.equivFinOfCardEq (card_ne_zero_ne_one v)).symm i).1

theorem colsH01_def (v : ℕ) :
    colsH01 v = fun i ↦ ((Fintype.equivFinOfCardEq (card_ne_zero_ne_one v)).symm i).1 := by
  rfl

theorem colsH01_injective (v : ℕ) : Function.Injective (colsH01 v) :=
  Subtype.val_injective.comp (Fintype.equivFinOfCardEq (card_ne_zero_ne_one v)).symm.injective

theorem colsH01_ne_zero (v : ℕ) (i : Fin (2 ^ v - 2)) : colsH01 v i ≠ 0 :=
  ((Fintype.equivFinOfCardEq (card_ne_zero_ne_one v)).symm i).2.1

theorem colsH01_ne_one (v : ℕ) (i : Fin (2 ^ v - 2)) : colsH01 v i ≠ 1 :=
  ((Fintype.equivFinOfCardEq (card_ne_zero_ne_one v)).symm i).2.2

theorem mem_range_colsH01_iff {v : ℕ} {u : Fin v → ZMod 2} :
    u ∈ Set.range (colsH01 v) ↔ u ≠ 0 ∧ u ≠ 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨colsH01_ne_zero v i, colsH01_ne_one v i⟩
  · intro hu
    let e := Fintype.equivFinOfCardEq (card_ne_zero_ne_one v)
    refine ⟨e ⟨u, hu⟩, ?_⟩
    rw [colsH01_def]
    dsimp only
    rw [e.symm_apply_apply]

/-- Syndrome linear map `s(a; b) = ∑ i, a_i • h_i + ∑ i, b_i • 1_v` defining `𝒞_l(2^v - 2)`
and its cosets `𝒞_{l, u}(2^v - 2)`. -/
noncomputable def codeClSyndrome (v : ℕ) :
    ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) →ₗ[ZMod 2] (Fin v → ZMod 2) where
  toFun x := ∑ i : Fin (2 ^ v - 2), x.1 i • colsH01 v i +
    ∑ i : Fin (2 ^ v - 2), x.2 i • (1 : Fin v → ZMod 2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum, smul_smul]

theorem codeClSyndrome_def (v : ℕ) :
    codeClSyndrome v =
      { toFun := fun x ↦ ∑ i : Fin (2 ^ v - 2), x.1 i • colsH01 v i +
          ∑ i : Fin (2 ^ v - 2), x.2 i • (1 : Fin v → ZMod 2)
        map_add' := fun x y ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        map_smul' := fun c x ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            smul_add, Finset.smul_sum, smul_smul] } := by rfl

@[simp]
theorem codeClSyndrome_apply (v : ℕ)
    (x : (Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) :
    codeClSyndrome v x = ∑ i : Fin (2 ^ v - 2), x.1 i • colsH01 v i +
      ∑ i : Fin (2 ^ v - 2), x.2 i • (1 : Fin v → ZMod 2) := by rfl

/-- Coset code `𝒞_{l, u}(2^v - 2)` with syndrome `u ∈ 𝔽_2^v`. -/
noncomputable def codeClCoset (v : ℕ) (u : Fin v → ZMod 2) :
    Finset ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) :=
  Finset.univ.filter fun x ↦ codeClSyndrome v x = u

theorem codeClCoset_def (v : ℕ) (u : Fin v → ZMod 2) :
    codeClCoset v u = Finset.univ.filter fun x ↦ codeClSyndrome v x = u := by rfl

@[simp]
theorem mem_codeClCoset {v : ℕ} {u : Fin v → ZMod 2}
    {x : (Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)} :
    x ∈ codeClCoset v u ↔ codeClSyndrome v x = u := by
  simp [codeClCoset_def]

/-- Linear distance-three code `𝒞_l(2^v - 2)` (`u = 0` coset). -/
noncomputable abbrev codeCl (v : ℕ) :
    Finset ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) :=
  codeClCoset v 0

theorem codeCl_def (v : ℕ) : codeCl v = codeClCoset v 0 := by rfl

theorem mem_codeCl {v : ℕ} {x : (Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)} :
    x ∈ codeCl v ↔ codeClSyndrome v x = 0 :=
  mem_codeClCoset

private lemma zmod2_vec_add_self (v : ℕ) (u : Fin v → ZMod 2) : u + u = 0 := by
  ext i
  have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
  exact hadd (u i)

private lemma zmod2_vec_add_eq_zero_iff (v : ℕ) (u w : Fin v → ZMod 2) : u + w = 0 ↔ u = w := by
  constructor
  · intro h
    calc u = u + (w + w) := by rw [zmod2_vec_add_self, add_zero]
      _ = (u + w) + w := by rw [add_assoc]
      _ = w := by rw [h, zero_add]
  · intro h
    subst h
    exact zmod2_vec_add_self v u

private lemma aldCoord_one_cases (p q : ZMod 2 × ZMod 2) :
    (p ≠ q → 1 ≤ aldCoord 1 p q) ∧
    (aldCoord 1 p q = 1 → p.1 - q.1 = 1 ∧ p.2 - q.2 = 1) ∧
    (aldCoord 1 p q = 2 →
      (p.1 - q.1 = 1 ∧ p.2 - q.2 = 0) ∨ (p.1 - q.1 = 0 ∧ p.2 - q.2 = 1)) := by
  rw [aldCoord_eq_ite]
  revert p q; decide

private lemma syndrome_single_coord {v : ℕ} (z : (Fin (2 ^ v - 2) → ZMod 2) ×
    (Fin (2 ^ v - 2) → ZMod 2)) (j : Fin (2 ^ v - 2))
    (hz : ∀ i ≠ j, z.1 i = 0 ∧ z.2 i = 0) :
    codeClSyndrome v z = z.1 j • colsH01 v j + z.2 j • (1 : Fin v → ZMod 2) := by
  rw [codeClSyndrome_apply]
  have h1 : ∑ i : Fin (2 ^ v - 2), z.1 i • colsH01 v i = z.1 j • colsH01 v j :=
    Finset.sum_eq_single j (fun i _ hij ↦ by rw [(hz i hij).1, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  have h2 : ∑ i : Fin (2 ^ v - 2), z.2 i • (1 : Fin v → ZMod 2) =
      z.2 j • (1 : Fin v → ZMod 2) :=
    Finset.sum_eq_single j (fun i _ hij ↦ by rw [(hz i hij).2, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)
  rw [h1, h2]

private lemma syndrome_two_coords {v : ℕ} (z : (Fin (2 ^ v - 2) → ZMod 2) ×
    (Fin (2 ^ v - 2) → ZMod 2)) {j k : Fin (2 ^ v - 2)} (hjk : j ≠ k)
    (hz : ∀ i, i ≠ j → i ≠ k → z.1 i = 0 ∧ z.2 i = 0) :
    codeClSyndrome v z =
      (z.1 j • colsH01 v j + z.1 k • colsH01 v k) +
      (z.2 j • (1 : Fin v → ZMod 2) + z.2 k • (1 : Fin v → ZMod 2)) := by
  rw [codeClSyndrome_apply]
  have h1 : ∑ i : Fin (2 ^ v - 2), z.1 i • colsH01 v i =
      z.1 j • colsH01 v j + z.1 k • colsH01 v k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hk' : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk']
    have hrest : ∑ i ∈ (Finset.univ.erase j).erase k, z.1 i • colsH01 v i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        rw [(hz i hi.2.1 hi.1).1, zero_smul]
    rw [hrest, add_zero]
  have h2 : ∑ i : Fin (2 ^ v - 2), z.2 i • (1 : Fin v → ZMod 2) =
      z.2 j • (1 : Fin v → ZMod 2) + z.2 k • (1 : Fin v → ZMod 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hk' : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hk']
    have hrest : ∑ i ∈ (Finset.univ.erase j).erase k, z.2 i • (1 : Fin v → ZMod 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        rw [(hz i hi.2.1 hi.1).2, zero_smul]
    rw [hrest, add_zero]
  rw [h1, h2]

/-- Every coset `𝒞_{l, u}(2^v - 2)` has minimum ALD at least `3` for `λ = 1`. -/
theorem cor_construct1lc (v : ℕ) (u : Fin v → ZMod 2) :
    IsALDCode 1 3 (codeClCoset v u) := by
  rw [isALDCode_iff]
  intro x hx y hy hxy
  rw [mem_codeClCoset] at hx hy
  have hsy : codeClSyndrome v (x - y) = 0 := by
    rw [map_sub, hx, hy, sub_self]
  by_contra! hlt
  have hle2 : aldDist 1 x y ≤ 2 := Nat.lt_succ_iff.mp hlt
  let S := Finset.univ.filter fun i : Fin (2 ^ v - 2) ↦ (x.1 i, x.2 i) ≠ (y.1 i, y.2 i)
  have hS_pos : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra hemp
    apply hxy
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hi : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
        by_contra hne
        exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      exact congrArg Prod.fst hi
    · have hi : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
        by_contra hne
        exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      exact congrArg Prod.snd hi
  have hdist_S : aldDist 1 x y = ∑ i ∈ S, aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) := by
    rw [aldDist_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ (x.1 i, x.2 i) ≠ (y.1 i, y.2 i))]
    have hz : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(x.1 i, x.2 i) ≠ (y.1 i, y.2 i)),
        aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have heq : (x.1 i, x.2 i) = (y.1 i, y.2 i) := not_not.mp (Finset.mem_filter.mp hi).2
        rw [heq, aldCoord_self]
    rw [hz, add_zero]
  have hge_one : ∀ i ∈ S, 1 ≤ aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) := fun i hi ↦
    (aldCoord_one_cases _ _).1 (Finset.mem_filter.mp hi).2
  have hS_le : S.card ≤ aldDist 1 x y := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, aldCoord 1 (x.1 i, x.2 i) (y.1 i, y.2 i) := Finset.sum_le_sum hge_one
      _ = aldDist 1 x y := hdist_S.symm
  have hS_cases : S.card = 1 ∨ S.card = 2 := by omega
  rcases hS_cases with hS1 | hS2
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hS1
    have hj_mem : j ∈ S := by rw [hj]; exact Finset.mem_singleton_self j
    have hz_off : ∀ i ≠ j, (x - y).1 i = 0 ∧ (x - y).2 i = 0 := fun i hij ↦ by
      have hi : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
        by_contra hne
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hj, Finset.mem_singleton] at this
        exact hij this
      exact ⟨sub_eq_zero.mpr (congrArg Prod.fst hi), sub_eq_zero.mpr (congrArg Prod.snd hi)⟩
    have hj_coord : aldCoord 1 (x.1 j, x.2 j) (y.1 j, y.2 j) = 1 ∨
        aldCoord 1 (x.1 j, x.2 j) (y.1 j, y.2 j) = 2 := by
      have h1 := hge_one j hj_mem
      have h2 : aldCoord 1 (x.1 j, x.2 j) (y.1 j, y.2 j) = aldDist 1 x y := by
        rw [hdist_S, hj, Finset.sum_singleton]
      omega
    rw [syndrome_single_coord (x - y) j hz_off] at hsy
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at hsy
    rcases hj_coord with h1 | h2
    · obtain ⟨ha, hb⟩ := (aldCoord_one_cases _ _).2.1 h1
      rw [ha, hb, one_smul, one_smul, zmod2_vec_add_eq_zero_iff] at hsy
      exact colsH01_ne_one v j hsy
    · rcases (aldCoord_one_cases _ _).2.2 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, one_smul, zero_smul, add_zero] at hsy
        exact colsH01_ne_zero v j hsy
      · rw [ha, hb, zero_smul, one_smul, zero_add] at hsy
        have hv_pos : 0 < v := by
          by_contra hv0
          have hvz : v = 0 := by omega
          have h0 : 2 ^ v - 2 = 0 := by rw [hvz]; decide
          exact absurd j.2 (by omega)
        have h10 : (1 : Fin v → ZMod 2) ⟨0, hv_pos⟩ ≠ 0 := by
          simp only [Pi.one_apply]
          decide
        exact h10 (congrFun hsy ⟨0, hv_pos⟩)
  · obtain ⟨j, k, hjk, hjk_eq⟩ := Finset.card_eq_two.mp hS2
    have hj_mem : j ∈ S := by rw [hjk_eq]; simp
    have hk_mem : k ∈ S := by rw [hjk_eq]; simp
    have hsum2 : aldCoord 1 (x.1 j, x.2 j) (y.1 j, y.2 j) +
        aldCoord 1 (x.1 k, x.2 k) (y.1 k, y.2 k) ≤ 2 := by
      rw [hdist_S, hjk_eq, Finset.sum_pair hjk] at hle2
      exact hle2
    have hj1 : aldCoord 1 (x.1 j, x.2 j) (y.1 j, y.2 j) = 1 := by
      have := hge_one j hj_mem; have := hge_one k hk_mem; omega
    have hk1 : aldCoord 1 (x.1 k, x.2 k) (y.1 k, y.2 k) = 1 := by
      have := hge_one j hj_mem; have := hge_one k hk_mem; omega
    have hz_off : ∀ i, i ≠ j → i ≠ k → (x - y).1 i = 0 ∧ (x - y).2 i = 0 := fun i hij hik ↦ by
      have hi : (x.1 i, x.2 i) = (y.1 i, y.2 i) := by
        by_contra hne
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hjk_eq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      exact ⟨sub_eq_zero.mpr (congrArg Prod.fst hi), sub_eq_zero.mpr (congrArg Prod.snd hi)⟩
    obtain ⟨hj_a, hj_b⟩ := (aldCoord_one_cases _ _).2.1 hj1
    obtain ⟨hk_a, hk_b⟩ := (aldCoord_one_cases _ _).2.1 hk1
    rw [syndrome_two_coords (x - y) hjk hz_off] at hsy
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at hsy
    simp only [hj_a, hj_b, hk_a, hk_b, one_smul] at hsy
    rw [zmod2_vec_add_self, add_zero, zmod2_vec_add_eq_zero_iff] at hsy
    exact hjk (colsH01_injective v hsy)

/-- Lemma 14: `𝒞_l(2^v - 2)` has minimum ALD at least `3` for `λ = 1`. -/
theorem lem_construct1 (v : ℕ) : IsALDCode 1 3 (codeCl v) :=
  cor_construct1lc v 0

/-- For `v ≥ 2`, the syndrome map `codeClSyndrome v` is surjective onto `𝔽_2^v`. -/
theorem codeClSyndrome_surjective {v : ℕ} (hv : 2 ≤ v) :
    Function.Surjective (codeClSyndrome v) := by
  have hsingle : ∀ k : Fin v,
      ∃ i : Fin (2 ^ v - 2), colsH01 v i = Pi.single k (1 : ZMod 2) := by
    intro k
    have h0 : (Pi.single k (1 : ZMod 2) : Fin v → ZMod 2) ≠ 0 := by
      intro h
      have hk := congrFun h k
      simp at hk
    have h1 : (Pi.single k (1 : ZMod 2) : Fin v → ZMod 2) ≠ 1 := by
      have hj : ∃ j : Fin v, j ≠ k := by
        rcases k with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hk0] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hk0 (congrArg Fin.val h).symm⟩
      obtain ⟨j, hjk⟩ := hj
      intro h
      have hjk' := congrFun h j
      simp [hjk] at hjk'
    exact (mem_range_colsH01_iff).mpr ⟨h0, h1⟩
  choose idx hidx using hsingle
  intro u
  let basisPair : Fin v → (Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2) :=
    fun k ↦ (Pi.single (idx k) (1 : ZMod 2), 0)
  refine ⟨∑ k : Fin v, u k • basisPair k, ?_⟩
  rw [map_sum]
  calc ∑ k : Fin v, codeClSyndrome v (u k • basisPair k)
      = ∑ k : Fin v, u k • codeClSyndrome v (basisPair k) := by
          refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    _ = ∑ k : Fin v, u k • (Pi.single k (1 : ZMod 2) : Fin v → ZMod 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          rw [codeClSyndrome_apply]
          simp [basisPair, hidx k]
    _ = u := by
          ext r
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
            mul_one, mul_zero]
          simp

private lemma card_codeClCoset_eq_card_codeCl {v : ℕ} (hv : 2 ≤ v) (u : Fin v → ZMod 2) :
    (codeClCoset v u).card = (codeCl v).card := by
  obtain ⟨x₀, hx₀⟩ := codeClSyndrome_surjective hv u
  refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
  · intro x hx
    rw [mem_codeCl, map_sub, mem_codeClCoset.mp hx, hx₀, sub_self]
  · intro x₁ _ x₂ _ h
    exact sub_left_injective h
  · intro y hy
    refine ⟨y + x₀, mem_codeClCoset.mpr ?_, add_sub_cancel_right y x₀⟩
    rw [map_add, mem_codeCl.mp hy, hx₀, zero_add]

theorem card_codeClCoset_mul {v : ℕ} (hv : 2 ≤ v) (u : Fin v → ZMod 2) :
    (codeClCoset v u).card * 2 ^ v = 4 ^ (2 ^ v - 2) := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2))))
    (t := (Finset.univ : Finset (Fin v → ZMod 2)))
    (f := codeClSyndrome v) (fun _ _ ↦ Finset.mem_univ _)
  have hsum : (∑ w : Fin v → ZMod 2, (Finset.univ.filter fun x ↦ codeClSyndrome v x = w).card) =
      2 ^ v * (codeCl v).card := by
    calc ∑ w : Fin v → ZMod 2, (Finset.univ.filter fun x ↦ codeClSyndrome v x = w).card
        = ∑ _ : Fin v → ZMod 2, (codeCl v).card := by
            refine Finset.sum_congr rfl fun w _ ↦ card_codeClCoset_eq_card_codeCl hv w
      _ = Fintype.card (Fin v → ZMod 2) * (codeCl v).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 ^ v * (codeCl v).card := by
            rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard : Fintype.card ((Fin (2 ^ v - 2) → ZMod 2) × (Fin (2 ^ v - 2) → ZMod 2)) =
      4 ^ (2 ^ v - 2) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
    rfl
  rw [Finset.card_univ, hcard] at hfib
  rw [card_codeClCoset_eq_card_codeCl hv u, mul_comm, ← hsum, ← hfib]

/-- Exact cardinality `|𝒞_{l, u}(2^v - 2)| = 4^(2^v - 2) / 2^v` for `v ≥ 2`. -/
theorem card_codeClCoset {v : ℕ} (hv : 2 ≤ v) (u : Fin v → ZMod 2) :
    (codeClCoset v u).card = 4 ^ (2 ^ v - 2) / 2 ^ v :=
  Nat.eq_div_of_mul_eq_right (by positivity)
    ((mul_comm _ _).trans (card_codeClCoset_mul hv u))

theorem card_codeClCoset_ge_real {v : ℕ} (hv : 2 ≤ v) (u : Fin v → ZMod 2) :
    (4 ^ (2 ^ v - 2) : ℝ) / ((2 ^ v - 2 : ℕ) + 2 : ℝ) ≤ ((codeClCoset v u).card : ℝ) := by
  have h2 : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv)
  have hden : ((2 ^ v - 2 : ℕ) + 2 : ℝ) = (2 ^ v : ℝ) := by
    have hnat : (2 ^ v - 2) + 2 = 2 ^ v := Nat.sub_add_cancel h2
    exact_mod_cast hnat
  have hmul : ((codeClCoset v u).card : ℝ) * (2 ^ v : ℝ) = (4 ^ (2 ^ v - 2) : ℝ) := by
    exact_mod_cast card_codeClCoset_mul hv u
  have hpos : (0 : ℝ) < (2 ^ v : ℝ) := by positivity
  rw [hden, div_le_iff₀ hpos, hmul]

/-- Distance-three lower and upper sandwich with `prop_optimal1`. -/
theorem aldMaxSize_d3_sandwich_prop_optimal1 {v : ℕ} (hv : 2 ≤ v) :
    (4 ^ (2 ^ v - 2) : ℝ) / ((2 ^ v - 2 : ℕ) + 2 : ℝ) ≤ (aldMaxSize 1 (2 ^ v - 2) 3 : ℝ) ∧
    (aldMaxSize 1 (2 ^ v - 2) 3 : ℝ) ≤
      (2 ^ (2 ^ v - 2) * (2 ^ ((2 ^ v - 2) + 1) - 1) : ℝ) / ((2 ^ v - 2 : ℕ) + 1 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hcard : ((codeCl v).card : ℝ) ≤ (aldMaxSize 1 (2 ^ v - 2) 3 : ℝ) := by
      exact_mod_cast card_le_aldMaxSize (lem_construct1 v)
    exact (card_codeClCoset_ge_real hv 0).trans hcard
  · simpa using prop_optimal1 (n := 2 ^ v - 2) (lam := 1) Nat.one_pos

end DistanceThreeLinear

section GeneralLinearCode

/-- General linear ALD code `𝒞_L(n)` constructed from a binary parity-check matrix
`H ∈ 𝔽_2^{s × 2n}`. -/
def codeCL {s n : ℕ} (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)) :
    Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  Finset.univ.filter fun x ↦
    (∑ i : Fin n, x.1 i • fun r ↦ H r ⟨i.1, by omega⟩) +
      (∑ i : Fin n, x.2 i • fun r ↦ H r ⟨i.1, by omega⟩ + H r ⟨n + i.1, by omega⟩) = 0

theorem codeCL_def {s n : ℕ} (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)) :
    codeCL H = Finset.univ.filter fun x ↦
      (∑ i : Fin n, x.1 i • fun r ↦ H r ⟨i.1, by omega⟩) +
        (∑ i : Fin n, x.2 i • fun r ↦ H r ⟨i.1, by omega⟩ + H r ⟨n + i.1, by omega⟩) = 0 := by
  rfl

@[simp]
theorem mem_codeCL {s n : ℕ} {H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)}
    {x : (Fin n → ZMod 2) × (Fin n → ZMod 2)} :
    x ∈ codeCL H ↔
      (∑ i : Fin n, x.1 i • fun r ↦ H r ⟨i.1, by omega⟩) +
        (∑ i : Fin n, x.2 i • fun r ↦ H r ⟨i.1, by omega⟩ + H r ⟨n + i.1, by omega⟩) = 0 := by
  simp [codeCL_def]

private lemma mulVec_append_eq {s n : ℕ} (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2))
    (a b : Fin n → ZMod 2) :
    H *ᵥ (Fin.append (a + b) b ∘ Fin.cast (two_mul n)) =
      (∑ i : Fin n, a i • fun r ↦ H r ⟨i.1, by omega⟩) +
        (∑ i : Fin n, b i • fun r ↦ H r ⟨i.1, by omega⟩ + H r ⟨n + i.1, by omega⟩) := by
  ext r
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  rw [Fintype.sum_equiv (finCongr (two_mul n)) _
    (fun k : Fin (n + n) ↦
      H r ((finCongr (two_mul n)).symm k) * Fin.append (a + b) b k)
    (fun j ↦ by simp)]
  rw [Fin.sum_univ_add]
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hL : (∑ i : Fin n, H r ((finCongr (two_mul n)).symm (Fin.castAdd n i)) *
      Fin.append (a + b) b (Fin.castAdd n i)) =
      ∑ i : Fin n, (a i + b i) * H r ⟨i.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.append_left, Pi.add_apply, mul_comm]
    rfl
  have hR : (∑ i : Fin n, H r ((finCongr (two_mul n)).symm (Fin.natAdd n i)) *
      Fin.append (a + b) b (Fin.natAdd n i)) =
      ∑ i : Fin n, b i * H r ⟨n + i.1, by omega⟩ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.append_right, mul_comm]
    rfl
  rw [hL, hR]
  have hsplit : (∑ i : Fin n, a i * H r ⟨i.1, by omega⟩) +
      (∑ i : Fin n, b i * (H r ⟨i.1, by omega⟩ + H r ⟨n + i.1, by omega⟩)) =
      (∑ i : Fin n, (a i + b i) * H r ⟨i.1, by omega⟩) +
      (∑ i : Fin n, b i * H r ⟨n + i.1, by omega⟩) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    abel
  exact hsplit.symm

/-- Membership in `codeCL H` in terms of `H *ᵥ Fin.append (a + b) b`
(reindexed to `Fin (2 * n)`). -/
theorem mem_codeCL_iff_mulVec {s n : ℕ} (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2))
    (a b : Fin n → ZMod 2) :
    (a, b) ∈ codeCL H ↔ H *ᵥ (Fin.append (a + b) b ∘ Fin.cast (two_mul n)) = 0 := by
  rw [mem_codeCL, mulVec_append_eq]

private lemma fin_cast_two_mul_castAdd {n : ℕ} (i : Fin n) :
    Fin.cast (two_mul n) ⟨i.1, by omega⟩ = Fin.castAdd n i :=
  Fin.ext rfl

private lemma fin_cast_two_mul_natAdd {n : ℕ} (i : Fin n) :
    Fin.cast (two_mul n) ⟨n + i.1, by omega⟩ = Fin.natAdd n i :=
  Fin.ext rfl

private def pairToDoubleEquiv (n : ℕ) :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ₗ[ZMod 2] (Fin (2 * n) → ZMod 2) where
  toFun x := Fin.append (x.1 + x.2) x.2 ∘ Fin.cast (two_mul n)
  invFun c := (fun i ↦ c ⟨i.1, by omega⟩ - c ⟨n + i.1, by omega⟩, fun i ↦ c ⟨n + i.1, by omega⟩)
  map_add' x y := by
    ext j
    by_cases hj : j.1 < n
    · have hcast : Fin.cast (two_mul n) j = Fin.castAdd n ⟨j.1, hj⟩ := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left, Prod.fst_add, Prod.snd_add,
        Pi.add_apply]
      ring
    · have hcast : Fin.cast (two_mul n) j = Fin.natAdd n ⟨j.1 - n, by omega⟩ := by
        ext; simp; omega
      simp only [Function.comp_apply, hcast, Fin.append_right, Prod.snd_add, Pi.add_apply]
  map_smul' a x := by
    ext j
    by_cases hj : j.1 < n
    · have hcast : Fin.cast (two_mul n) j = Fin.castAdd n ⟨j.1, hj⟩ := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply, RingHom.id_apply]
      ring
    · have hcast : Fin.cast (two_mul n) j = Fin.natAdd n ⟨j.1 - n, by omega⟩ := by
        ext; simp; omega
      simp only [Function.comp_apply, hcast, Fin.append_right, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
  left_inv x := by
    rcases x with ⟨a, b⟩
    ext i
    · change Fin.append (a + b) b (Fin.cast (two_mul n) ⟨i.1, by omega⟩) -
          Fin.append (a + b) b (Fin.cast (two_mul n) ⟨n + i.1, by omega⟩) = a i
      rw [fin_cast_two_mul_castAdd, fin_cast_two_mul_natAdd, Fin.append_left, Fin.append_right]
      simp
    · change Fin.append (a + b) b (Fin.cast (two_mul n) ⟨n + i.1, by omega⟩) = b i
      rw [fin_cast_two_mul_natAdd, Fin.append_right]
  right_inv c := by
    ext j
    by_cases hj : j.1 < n
    · let i : Fin n := ⟨j.1, hj⟩
      have hcast : Fin.cast (two_mul n) j = Fin.castAdd n i := Fin.ext rfl
      have hjeq : (⟨i.1, by omega⟩ : Fin (2 * n)) = j := Fin.ext rfl
      simp only [Function.comp_apply, hcast, Fin.append_left, Pi.add_apply, sub_add_cancel, hjeq]
    · let i : Fin n := ⟨j.1 - n, by omega⟩
      have hcast : Fin.cast (two_mul n) j = Fin.natAdd n i := by
        ext; simp [i]; omega
      have hjeq : (⟨n + i.1, by omega⟩ : Fin (2 * n)) = j := by
        ext; simp [i]; omega
      simp only [Function.comp_apply, hcast, Fin.append_right, hjeq]

private lemma hammingNorm_pairToDouble_coord (p q : ZMod 2 × ZMod 2) :
    (if (p.1 - q.1) + (p.2 - q.2) ≠ 0 then 1 else 0) + (if p.2 - q.2 ≠ 0 then 1 else 0) ≤
      aldCoord 1 p q := by
  rw [aldCoord_eq_ite]
  revert p q; decide

private lemma hammingNorm_pairToDouble_le_aldDist {n : ℕ}
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    hammingNorm (pairToDoubleEquiv n (x - y)) ≤ aldDist 1 x y := by
  have hcomp : hammingNorm (pairToDoubleEquiv n (x - y)) =
      hammingNorm (Fin.append ((x.1 - y.1) + (x.2 - y.2)) (x.2 - y.2)) :=
    Equiv.hammingNorm_comp (finCongr (two_mul n))
      (Fin.append ((x.1 - y.1) + (x.2 - y.2)) (x.2 - y.2))
  rw [hcomp]
  simp only [hammingNorm, Finset.card_filter]
  rw [Fin.sum_univ_add, aldDist_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Fin.append_left, Fin.append_right]
  simp only [Pi.add_apply, Pi.sub_apply]
  exact hammingNorm_pairToDouble_coord (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- Lemma 16: if the binary linear code with parity-check matrix `H` has minimum
Hamming distance at least `d`, then `codeCL H` has minimum ALD at least `d` for `λ = 1`. -/
theorem lem_d3linear {s n d : ℕ} (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2))
    (hH : ∀ c : Fin (2 * n) → ZMod 2, c ≠ 0 → H *ᵥ c = 0 → d ≤ hammingNorm c) :
    IsALDCode 1 d (codeCL H) := by
  rw [isALDCode_iff]
  rintro ⟨a, b⟩ hab ⟨c, d'⟩ hcd hne
  rw [mem_codeCL_iff_mulVec] at hab hcd
  let u : Fin (2 * n) → ZMod 2 := pairToDoubleEquiv n ((a, b) - (c, d'))
  have hu_eq : u = pairToDoubleEquiv n (a, b) - pairToDoubleEquiv n (c, d') :=
    map_sub (pairToDoubleEquiv n) (a, b) (c, d')
  have hu_mul : H *ᵥ u = 0 := by
    rw [hu_eq, Matrix.mulVec_sub]
    change H *ᵥ (Fin.append (a + b) b ∘ Fin.cast (two_mul n)) -
      H *ᵥ (Fin.append (c + d') d' ∘ Fin.cast (two_mul n)) = 0
    rw [hab, hcd, sub_self]
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hne
    have h0 : (pairToDoubleEquiv n) ((a, b) - (c, d')) = (pairToDoubleEquiv n) 0 := by
      rw [map_zero]
      exact hu0
    exact sub_eq_zero.mp ((pairToDoubleEquiv n).injective h0)
  exact (hH u hu_ne hu_mul).trans (hammingNorm_pairToDouble_le_aldDist (a, b) (c, d'))

end GeneralLinearCode

section ShortenedBCHAndComparisons

private lemma card_codeCL_eq_two_pow_finrank {s n : ℕ}
    (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)) (S : TauCeti.LinearCode (ZMod 2) (Fin (2 * n)))
    (hH : S.IsParityCheckMatrix H) :
    (codeCL H).card = 2 ^ Module.finrank (ZMod 2) S := by
  let _ := Fintype.ofFinite S
  have hmem : ∀ x, x ∈ codeCL H ↔ pairToDoubleEquiv n x ∈ S := by
    rintro ⟨a, b⟩
    rw [mem_codeCL_iff_mulVec, (TauCeti.LinearCode.isParityCheckMatrix_iff_mem).mp hH]
    rfl
  have hcard1 : (codeCL H).card = Fintype.card S := by
    rw [← Fintype.card_coe (codeCL H)]
    refine Fintype.card_of_bijective (f := fun x : codeCL H ↦
      (⟨pairToDoubleEquiv n x.1, (hmem x.1).mp x.2⟩ : S)) ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
      ext1
      exact (pairToDoubleEquiv n).injective (congrArg Subtype.val heq)
    · rintro ⟨c, hc⟩
      refine ⟨⟨(pairToDoubleEquiv n).symm c, (hmem _).mpr (by simpa using hc)⟩, ?_⟩
      ext1
      simp
  let b := Module.finBasis (ZMod 2) S
  have hcard2 : Fintype.card S = 2 ^ Module.finrank (ZMod 2) S := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact hcard1.trans hcard2

private lemma exists_primitive_unit_zmod2 {v : ℕ} (hv : v ≠ 0) :
    ∃ α : (GaloisField 2 v)ˣ, orderOf α = 2 ^ v - 1 := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (GaloisField 2 v)ˣ)
  refine ⟨α, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hα, Nat.card_units, GaloisField.card 2 v hv]

private lemma two_mul_pred_pow_eq {v : ℕ} (hv : 1 ≤ v) :
    2 * (2 ^ (v - 1) - 1) = 2 ^ v - 2 := by
  have hp : 2 ^ v = 2 * 2 ^ (v - 1) := by
    calc 2 ^ v = 2 ^ ((v - 1) + 1) := by rw [Nat.sub_add_cancel hv]
      _ = 2 * 2 ^ (v - 1) := by rw [pow_succ']
  have h1 : 1 ≤ 2 ^ (v - 1) := Nat.one_le_two_pow
  omega

private lemma two_mul_add_two_le_pow {v : ℕ} (hv : 3 ≤ v) : 2 * v + 2 ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ']
    omega

/-- At `v = 2`, a primitive binary BCH code has length `2 ^ 2 - 1 = 3 < 5`, so no binary code of
length `3` has minimum Hamming distance at least `5`, and any parity-check matrix of length
`2 * (2 ^ (2 - 1) - 1) = 2` with kernel minimum weight at least `5` forces `codeCL H = {0}` of
cardinality `1`. -/
theorem bch_v2_length_lt_five (C : Set (Fin (2 ^ 2 - 1) → ZMod 2)) :
    C.hammingMinDist < 5 ∧
      ∀ {s : ℕ} (H : Matrix (Fin s) (Fin (2 * (2 ^ (2 - 1) - 1))) (ZMod 2)),
        (∀ c : Fin (2 * (2 ^ (2 - 1) - 1)) → ZMod 2,
          c ≠ 0 → H *ᵥ c = 0 → 5 ≤ hammingNorm c) →
        codeCL H = {0} ∧ (codeCL H).card = 1 := by
  have hmin : C.hammingMinDist ≤ 3 := by
    simpa [Fintype.card_fin] using (Set.hammingMinDist_le_card (C := C))
  refine ⟨by omega, fun {s} H hH ↦ ?_⟩
  have h0_mem : (0 : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) ∈ codeCL H := by
    simp
  have hset : codeCL H = {0} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hx0
      have hc0 : pairToDoubleEquiv 1 x ≠ 0 := by
        intro h0
        apply hx0
        exact (pairToDoubleEquiv 1).injective (h0.trans (map_zero _).symm)
      have hmul : H *ᵥ pairToDoubleEquiv 1 x = 0 :=
        (mem_codeCL_iff_mulVec H x.1 x.2).mp hx
      have h5 : 5 ≤ hammingNorm (pairToDoubleEquiv 1 x) := hH _ hc0 hmul
      have hle2 : hammingNorm (pairToDoubleEquiv 1 x) ≤ 2 := by
        simpa [hammingNorm, Fintype.card_fin] using
          (Finset.card_le_univ (Finset.univ.filter fun i ↦ pairToDoubleEquiv 1 x i ≠ 0))
      omega
    · rintro rfl
      exact h0_mem
  refine ⟨hset, ?_⟩
  rw [hset, Finset.card_singleton]

/-- Shortened primitive binary BCH construction for `d = 5`, `λ = 1`: for every `v ≥ 2` with
`n = 2 ^ (v - 1) - 1` (`2 * n = 2 ^ v - 2`), there exists a binary parity-check matrix `H` whose
linear ALD code `codeCL H` has `d_1 ≥ 5` and cardinality at least `4 ^ n / (2 * n + 2) ^ 2`
(using `{0}` via `H = 1` at `v = 2`, since `2 ^ 2 - 1 = 3 < 5` precludes nontrivial `d_H ≥ 5`
BCH codes per `bch_v2_length_lt_five`, and one-bit shortened primitive binary BCH codes for
`v ≥ 3`). -/
theorem exists_codeCL_bch_d5 {v : ℕ} (hv : 2 ≤ v) :
    let n : ℕ := 2 ^ (v - 1) - 1
    ∃ (s : ℕ) (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)),
      IsALDCode 1 5 (codeCL H) ∧
      (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ≤ ((codeCL H).card : ℝ) := by
  classical
  rcases eq_or_lt_of_le hv with rfl | hv3
  · intro n
    have hn : n = 1 := rfl
    refine ⟨2, (1 : Matrix (Fin 2) (Fin (2 * n)) (ZMod 2)), ?_, ?_⟩
    · refine lem_d3linear (1 : Matrix (Fin 2) (Fin (2 * n)) (ZMod 2)) fun c hc0 hHc ↦ ?_
      rw [Matrix.one_mulVec] at hHc
      exact absurd hHc hc0
    · have h0 : (0 : (Fin n → ZMod 2) × (Fin n → ZMod 2)) ∈
          codeCL (1 : Matrix (Fin 2) (Fin (2 * n)) (ZMod 2)) := by
        simp
      have hpos :
          (1 : ℝ) ≤ ((codeCL (1 : Matrix (Fin 2) (Fin (2 * n)) (ZMod 2))).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
      have hval : (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) = 1 / 4 := by
        rw [hn]
        norm_num
      linarith
  · intro n
    have hv' : 3 ≤ v := hv3
    have hv1 : 1 ≤ v := by omega
    have hv0 : v ≠ 0 := by omega
    have h2n : 2 * n = 2 ^ v - 2 := two_mul_pred_pow_eq hv1
    have h2pow : 2 ^ 3 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv'
    have hlen : 2 * n + 1 = 2 ^ v - 1 := by omega
    have h5 : 2 * 2 + 1 ≤ 2 ^ v - 1 := by omega
    obtain ⟨α, hα⟩ := exists_primitive_unit_zmod2 hv0
    let C_BCH := TauCeti.binaryBCHCode α 2
    have hdim_bch : 2 ^ v - 1 - v * 2 ≤ Module.finrank (ZMod 2) C_BCH :=
      TauCeti.le_finrank_binaryBCHCode hv0 α 2
    let eLen : Fin (2 * n + 1) ≃ Fin (2 ^ v - 1) := finCongr hlen
    let C' : TauCeti.LinearCode (ZMod 2) (Fin (2 * n + 1)) :=
      C_BCH.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eLen).toLinearMap
    let S₀ : TauCeti.LinearCode (ZMod 2) (↥({Fin.last (2 * n)}ᶜ : Set (Fin (2 * n + 1)))) :=
      TauCeti.shortenAt C' (Fin.last (2 * n))
    let eSub : Fin (2 * n) ≃ ↥({Fin.last (2 * n)}ᶜ : Set (Fin (2 * n + 1))) :=
      { toFun := fun i ↦ ⟨i.castSucc, Fin.ne_of_lt (Fin.castSucc_lt_last i)⟩
        invFun := fun j ↦ ⟨j.1.1, by
          have hlt : j.1.1 < 2 * n + 1 := j.1.2
          have hne : j.1.1 ≠ 2 * n := fun h ↦ j.2 (Set.mem_singleton_iff.mpr (Fin.ext h))
          omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun ⟨⟨j, hj⟩, hne⟩ ↦ Subtype.ext (Fin.ext rfl) }
    let S : TauCeti.LinearCode (ZMod 2) (Fin (2 * n)) :=
      S₀.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eSub).toLinearMap
    have hdim_C' : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C_BCH :=
      LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eLen) C_BCH
    have hdim_S : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) S₀ :=
      LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eSub) S₀
    have hdim_S₀ : Module.finrank (ZMod 2) C' ≤ Module.finrank (ZMod 2) S₀ + 1 := by
      by_cases hex : ∃ x ∈ C', x (Fin.last (2 * n)) ≠ 0
      · rw [TauCeti.finrank_shortenAt_add_one_of_exists_ne_zero C' hex]
      · push Not at hex
        rw [TauCeti.finrank_shortenAt_of_forall_eq_zero C' hex]
        exact Nat.le_succ _
    have hv_bound : 2 * v ≤ 2 * n := by
      have := two_mul_add_two_le_pow hv'
      omega
    have hdim_S_ge : 2 * n - 2 * v ≤ Module.finrank (ZMod 2) S := by
      rw [hdim_S]
      omega
    have hdist_S : ∀ c : Fin (2 * n) → ZMod 2, c ∈ S → c ≠ 0 → 5 ≤ hammingNorm c := by
      intro c hc hc0
      rcases (Submodule.mem_map).mp hc with ⟨y, hyS₀, hyc⟩
      rw [TauCeti.mem_shortenAt] at hyS₀
      rcases hyS₀ with ⟨x, hxC', hxlast, hxy⟩
      rcases (Submodule.mem_map).mp hxC' with ⟨w, hw, hwx⟩
      have hx_eq : ∀ j : Fin (2 * n + 1), x j = w (eLen j) := fun j ↦ by
        rw [← hwx]
        rfl
      have hxc : ∀ i : Fin (2 * n), x i.castSucc = c i := fun i ↦ by
        have h1 : x i.castSucc = y (eSub i) := hxy (eSub i)
        have h2 : y (eSub i) = c i := by
          rw [← hyc]
          rfl
        exact h1.trans h2
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hc0
        ext i
        simp [← hxc i, hx_eq, hw0]
      have hnorm_eq : hammingNorm c = hammingNorm w := by
        have hnorm_x : hammingNorm x = hammingNorm w := by
          have hx_fun : x = w ∘ eLen := funext hx_eq
          rw [hx_fun]
          exact Equiv.hammingNorm_comp eLen w
        rw [← hnorm_x]
        simp only [hammingNorm, Finset.card_filter]
        rw [Fin.sum_univ_castSucc]
        have hlast0 : (if x (Fin.last (2 * n)) ≠ 0 then 1 else 0) = 0 := by
          rw [hxlast]
          simp
        rw [hlast0, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hxc i]
      rw [hnorm_eq]
      exact TauCeti.two_mul_add_one_le_hammingNorm_of_mem_binaryBCHCode hv0 hα h5 hw hw_ne
    obtain ⟨H, hH_pcm, -⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix S
    refine ⟨Fintype.card (Fin (2 * n)) - Module.finrank (ZMod 2) S, H, ?_, ?_⟩
    · refine lem_d3linear H fun c hc0 hHc ↦ ?_
      exact hdist_S c
        ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem).mp hH_pcm c |>.mpr hHc) hc0
    · have hcard := card_codeCL_eq_two_pow_finrank H S hH_pcm
      have hpow_le : 2 ^ (2 * n - 2 * v) ≤ (codeCL H).card := by
        rw [hcard]
        exact Nat.pow_le_pow_right (by decide) hdim_S_ge
      have h2n_add : 2 * n + 2 = 2 ^ v := by omega
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        calc (4 : ℝ) ^ n = ((2 : ℝ) ^ 2) ^ n := by norm_num
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul]
      have hden_eq : ((2 * n + 2 : ℝ) ^ 2) = (2 : ℝ) ^ (2 * v) := by
        have hcast : ((2 * n + 2 : ℝ)) = (2 : ℝ) ^ v := by exact_mod_cast h2n_add
        rw [hcast, ← pow_mul, mul_comm v 2]
      have hdiv_eq : (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) = (2 ^ (2 * n - 2 * v) : ℝ) := by
        rw [h4_eq, hden_eq]
        have hne : (2 : ℝ) ^ (2 * v) ≠ 0 := by positivity
        rw [div_eq_iff hne, ← pow_add, Nat.sub_add_cancel hv_bound]
      rw [hdiv_eq]
      exact_mod_cast hpow_le

/-- Binary sphere-packing bound for codes of length `m` and minimum Hamming distance
at least `9`. -/
theorem binary_d9_sphere_packing (m : ℕ) (C : Set (Fin m → ZMod 2))
    (hC : C.Subsingleton ∨ 9 ≤ C.hammingMinDist) :
    (Nat.card C : ℝ) ≤ (2 ^ m : ℝ) / (TauCeti.hammingBallVolume 2 m 4 : ℝ) := by
  have hsp := TauCeti.sphere_packing_bound (t := 4) hC
  rw [ZMod.card, Fintype.card_fin] at hsp
  have hpos : (0 : ℝ) < (TauCeti.hammingBallVolume 2 m 4 : ℝ) := by
    exact_mod_cast TauCeti.hammingBallVolume_pos 2 m 4
  rw [le_div_iff₀ hpos]
  exact_mod_cast hsp

/-- For `v ≥ 4` (`2 * n = 2 ^ v - 2 ≥ 14`), the binary radius-`4` Hamming ball volume exceeds
`(2 * n + 2) ^ 2 = (2 ^ v) ^ 2`. -/
theorem binary_ballVolume_4_ge_sq {v : ℕ} (hv : 4 ≤ v) :
    ((2 ^ v - 2 : ℕ) + 2 : ℝ) ^ 2 ≤ (TauCeti.hammingBallVolume 2 (2 ^ v - 2) 4 : ℝ) := by
  set m := 2 ^ v - 2
  have hm14 : 14 ≤ m := by
    have : 2 ^ 4 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv
    omega
  have hchoose3 : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose m 3
    have hfac : Nat.factorial 3 = 6 := by decide
    have hd : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hfac] at hdesc
    omega
  have hpoly : 6 * (m + 2) ^ 2 ≤ m * (m - 1) * (m - 2) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm14
    rw [hk]
    have hk1 : k + 14 - 1 = k + 13 := by omega
    have hk2 : k + 14 - 2 = k + 12 := by omega
    rw [hk1, hk2]
    nlinarith
  have hle_choose : (m + 2) ^ 2 ≤ m.choose 3 := by omega
  have hchoose_le_vol : m.choose 3 ≤ TauCeti.hammingBallVolume 2 m 4 := by
    rw [TauCeti.hammingBallVolume_def]
    calc m.choose 3 = m.choose 3 * (2 - 1) ^ 3 := by simp
      _ ≤ ∑ j ∈ Finset.range (4 + 1), m.choose j * (2 - 1) ^ j :=
          Finset.single_le_sum (f := fun j ↦ m.choose j * (2 - 1) ^ j)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by decide))
  exact_mod_cast hle_choose.trans hchoose_le_vol

/-- Counterexample showing why the intermediate real sphere-packing inequality
`2 ^ (2 * n) / V_2(2 * n, 4) ≤ 4 ^ n / (2 * n + 2) ^ 2` fails at `v = 2` (`n = 1`,
`4 / 4 = 1 > 1 / 4`) and `v = 3` (`n = 3`, `64 / 57 > 1`). -/
theorem binary_d9_sphere_packing_intermediate_counterexample :
    let n2 : ℕ := 2 ^ (2 - 1) - 1
    let n3 : ℕ := 2 ^ (3 - 1) - 1
    TauCeti.hammingBallVolume 2 (2 * n2) 4 = 4 ∧
    (4 ^ n2 : ℝ) / ((2 * n2 + 2 : ℝ) ^ 2) <
      (2 ^ (2 * n2) : ℝ) / (TauCeti.hammingBallVolume 2 (2 * n2) 4 : ℝ) ∧
    TauCeti.hammingBallVolume 2 (2 * n3) 4 = 57 ∧
    (4 ^ n3 : ℝ) / ((2 * n3 + 2 : ℝ) ^ 2) <
      (2 ^ (2 * n3) : ℝ) / (TauCeti.hammingBallVolume 2 (2 * n3) 4 : ℝ) := by
  intro n2 n3
  have hv2 : TauCeti.hammingBallVolume 2 (2 * n2) 4 = 4 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  have hv3 : TauCeti.hammingBallVolume 2 (2 * n3) 4 = 57 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  refine ⟨hv2, ?_, hv3, ?_⟩
  · rw [hv2]
    norm_num [n2]
  · rw [hv3]
    norm_num [n3]

/-- Binary sphere-packing real comparison chain for `v ≥ 4`: any binary `d_H ≥ 9` code of length
`2n = 2^v - 2` satisfies `|C| ≤ 2^(2n)/V_2(2n, 4) ≤ 4^n / (2n + 2)^2 ≤ |𝒞_L(n)|`. -/
theorem binary_d9_sphere_packing_le_codeCL {v : ℕ} (hv : 4 ≤ v)
    (C : Set (Fin (2 * (2 ^ (v - 1) - 1)) → ZMod 2))
    (hC : C.Subsingleton ∨ 9 ≤ C.hammingMinDist) :
    let n : ℕ := 2 ^ (v - 1) - 1
    ∃ (s : ℕ) (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)),
      IsALDCode 1 5 (codeCL H) ∧
      (Nat.card C : ℝ) ≤ (2 ^ (2 * n) : ℝ) / (TauCeti.hammingBallVolume 2 (2 * n) 4 : ℝ) ∧
      (2 ^ (2 * n) : ℝ) / (TauCeti.hammingBallVolume 2 (2 * n) 4 : ℝ) ≤
        (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ∧
      (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ≤ ((codeCL H).card : ℝ) := by
  intro n
  obtain ⟨s, H, hH_ald, hH_card⟩ := exists_codeCL_bch_d5 (by omega : 2 ≤ v)
  refine ⟨s, H, hH_ald, binary_d9_sphere_packing (2 * n) C hC, ?_, hH_card⟩
  have h2n : 2 * n = 2 ^ v - 2 := two_mul_pred_pow_eq (by omega)
  have hvol := binary_ballVolume_4_ge_sq hv
  rw [← h2n] at hvol
  push_cast at hvol
  have h4 : (2 ^ (2 * n) : ℝ) = (4 ^ n : ℝ) := by
    calc (2 ^ (2 * n) : ℝ) = ((2 : ℝ) ^ 2) ^ n := by rw [← pow_mul]
      _ = (4 ^ n : ℝ) := by norm_num
  have hpos_den : (0 : ℝ) < (2 * n + 2 : ℝ) ^ 2 := by positivity
  rw [h4]
  exact div_le_div_of_nonneg_left (by positivity) hpos_den hvol

/-- Full-domain (`v ≥ 2`) binary `d_H ≥ 9` comparison (`ALD-Olgica.tex:1195–1198`): for all
`v ≥ 2` and `n = 2 ^ (v - 1) - 1`, any binary code `C` of length `2 * n` with
`C.Subsingleton ∨ 9 ≤ C.hammingMinDist` satisfies `Nat.card C ≤ (codeCL H).card` for the
distance-5 `codeCL H` of `exists_codeCL_bch_d5`. At `v = 2, 3` (`2 * n ≤ 6 < 9`), `C` is forced
to be a subsingleton (`Nat.card C ≤ 1 ≤ (codeCL H).card`), whereas for `v ≥ 4` the bound passes
through the real sphere-packing chain `binary_d9_sphere_packing_le_codeCL`. -/
theorem binary_d9_card_le_codeCL {v : ℕ} (hv : 2 ≤ v)
    (C : Set (Fin (2 * (2 ^ (v - 1) - 1)) → ZMod 2))
    (hC : C.Subsingleton ∨ 9 ≤ C.hammingMinDist) :
    let n : ℕ := 2 ^ (v - 1) - 1
    ∃ (s : ℕ) (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)),
      IsALDCode 1 5 (codeCL H) ∧
      (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ≤ ((codeCL H).card : ℝ) ∧
      Nat.card C ≤ (codeCL H).card := by
  intro n
  rcases lt_or_ge v 4 with hv4 | hv4
  · obtain ⟨s, H, hH_ald, hH_card⟩ := exists_codeCL_bch_d5 hv
    refine ⟨s, H, hH_ald, hH_card, ?_⟩
    have hle6 : 2 * n ≤ 6 := by
      rcases (by omega : v = 2 ∨ v = 3) with rfl | rfl <;> norm_num [n]
    have hsub : C.Subsingleton := by
      rcases hC with h | h
      · exact h
      · have hmd : C.hammingMinDist ≤ 2 * n := by
          simpa [Fintype.card_fin] using (Set.hammingMinDist_le_card (C := C))
        omega
    have hcardC : Nat.card C ≤ 1 := by
      rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
    have h0 : (0 : (Fin n → ZMod 2) × (Fin n → ZMod 2)) ∈ codeCL H := by
      simp
    exact hcardC.trans (Finset.card_pos.mpr ⟨0, h0⟩)
  · obtain ⟨s, H, hH_ald, h1, h2, h3⟩ := binary_d9_sphere_packing_le_codeCL hv4 C hC
    refine ⟨s, H, hH_ald, h3, ?_⟩
    exact_mod_cast h1.trans (h2.trans h3)

private lemma two_mul_add_one_add_two_le (ℓ : ℕ) :
    2 * ((ℓ + 1) * (ℓ + 2)) ≤ 3 * (2 * ∑ j ∈ Finset.range 3, ℓ.choose j) := by
  have hsum : ∑ j ∈ Finset.range 3, ℓ.choose j = 1 + ℓ + ℓ.choose 2 := by
    simp [Finset.sum_range_succ]
  have hc2 : 2 * ℓ.choose 2 = ℓ * (ℓ - 1) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose ℓ 2
    have h2 : Nat.factorial 2 = 2 := by decide
    have hd2 : ℓ.descFactorial 2 = ℓ * (ℓ - 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [h2] at hd
    omega
  rw [hsum]
  have h2sum : 2 * (1 + ℓ + ℓ.choose 2) = 2 + 2 * ℓ + ℓ * (ℓ - 1) := by omega
  rw [h2sum]
  rcases ℓ with _ | k
  · decide
  · rcases k with _ | m
    · decide
    · have hm : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hm]
      nlinarith

private lemma sum_choose_div_add_one_add_two (n : ℕ) :
    ∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) =
      ((2 : ℝ) ^ (n + 2) - n - 3) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hden : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  calc (∑ ℓ ∈ Finset.range (n + 1), (n.choose ℓ : ℝ) / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))) *
        (((n : ℝ) + 1) * ((n : ℝ) + 2))
      = ∑ ℓ ∈ Finset.range (n + 1),
          ((n.choose ℓ : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2))) /
            (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
    _ = ∑ ℓ ∈ Finset.range (n + 1), ((n + 2).choose (ℓ + 2) : ℝ) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hℓ : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) ≠ 0 := by positivity
          have hid1 : n.choose ℓ * (n + 1) = (n + 1).choose (ℓ + 1) * (ℓ + 1) :=
            (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n ℓ)
          have hid2 : (n + 1).choose (ℓ + 1) * (n + 2) = (n + 2).choose (ℓ + 2) * (ℓ + 2) :=
            (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (n + 1) (ℓ + 1))
          have hnat : n.choose ℓ * ((n + 1) * (n + 2)) =
              (n + 2).choose (ℓ + 2) * ((ℓ + 1) * (ℓ + 2)) := by
            calc n.choose ℓ * ((n + 1) * (n + 2))
                = (n.choose ℓ * (n + 1)) * (n + 2) := by ring
              _ = ((n + 1).choose (ℓ + 1) * (ℓ + 1)) * (n + 2) := by rw [hid1]
              _ = ((n + 1).choose (ℓ + 1) * (n + 2)) * (ℓ + 1) := by ring
              _ = ((n + 2).choose (ℓ + 2) * (ℓ + 2)) * (ℓ + 1) := by rw [hid2]
              _ = (n + 2).choose (ℓ + 2) * ((ℓ + 1) * (ℓ + 2)) := by ring
          have hcast : (n.choose ℓ : ℝ) * (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
              ((n + 2).choose (ℓ + 2) : ℝ) * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) := by
            exact_mod_cast hnat
          rw [hcast, mul_div_cancel_right₀ _ hℓ]
    _ = (2 : ℝ) ^ (n + 2) - n - 3 := by
          have hsum := congrArg (Nat.cast (R := ℝ)) (Nat.sum_range_choose (n + 2))
          push_cast at hsum
          rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
          have hc1 : (n + 2).choose (0 + 1) = n + 2 := by simp
          rw [Nat.choose_zero_right, hc1] at hsum
          push_cast at hsum
          linarith

/-- Explicit upper bound from `prop_simple` at `d = 5, λ = 1`. -/
theorem aldMaxSize_d5_le_prop_simple_closed (n : ℕ) :
    (aldMaxSize 1 n 5 : ℝ) ≤
      (3 * 2 ^ n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (2 ^ (n + 2) - n - 3) := by
  have hps := prop_simple n 2 1
  have hterm : ∀ ℓ ∈ Finset.range (n + 1),
      (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ)) ≤
        3 * ((n.choose ℓ : ℝ) / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))) := by
    intro ℓ _
    have hnat : ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) ≤
        3 * ∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ) := by
      have h2 := two_mul_add_one_add_two_le ℓ
      have h2r : 2 * (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) ≤
          3 * (2 * ∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ)) := by
        exact_mod_cast h2
      linarith
    have hpos1 : (0 : ℝ) < ∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ) := by
      have h0 : (1 : ℝ) ≤ (ℓ.choose 0 : ℝ) := by simp
      exact zero_lt_one.trans_le <| h0.trans <|
        Finset.single_le_sum (f := fun j ↦ (ℓ.choose j : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hpos2 : (0 : ℝ) < ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos2]
    nlinarith
  have hsum_le : (∑ ℓ ∈ Finset.range (n + 1),
      (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ))) ≤
      3 * ∑ ℓ ∈ Finset.range (n + 1),
        (n.choose ℓ : ℝ) / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hps' : (aldMaxSize 1 n 5 : ℝ) ≤
      (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1),
        (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ)) := by
    simpa using hps
  refine hps'.trans ?_
  calc (2 ^ n : ℝ) * ∑ ℓ ∈ Finset.range (n + 1),
        (n.choose ℓ : ℝ) / (∑ j ∈ Finset.range 3, (ℓ.choose j : ℝ))
      ≤ (2 ^ n : ℝ) * (3 * ∑ ℓ ∈ Finset.range (n + 1),
          (n.choose ℓ : ℝ) / (((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (3 * 2 ^ n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (2 ^ (n + 2) - n - 3) := by
        rw [sum_choose_div_add_one_add_two]
        ring

/-- Distance-five lower and upper sandwich with `prop_simple` for `v ≥ 3`
(`n = 2 ^ (v - 1) - 1`). -/
theorem aldMaxSize_d5_sandwich_prop_simple {v : ℕ} (hv : 3 ≤ v) :
    let n : ℕ := 2 ^ (v - 1) - 1
    (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ≤ (aldMaxSize 1 n 5 : ℝ) ∧
    (aldMaxSize 1 n 5 : ℝ) ≤
      (3 * 2 ^ n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (2 ^ (n + 2) - n - 3) := by
  intro n
  obtain ⟨s, H, hH_ald, hH_card⟩ := exists_codeCL_bch_d5 (by omega : 2 ≤ v)
  have hle : ((codeCL H).card : ℝ) ≤ (aldMaxSize 1 n 5 : ℝ) := by
    exact_mod_cast card_le_aldMaxSize hH_ald
  exact ⟨hH_card.trans hle, aldMaxSize_d5_le_prop_simple_closed n⟩

/-- Counterexample to the quaternary sphere-packing comparison at `v = 5` (`n = 15`): the
radius-`2` quaternary Hamming ball volume is `991 < 1024 = (2n + 2)^2`, reversing the claimed
inequality. -/
theorem quaternary_sphere_packing_counterexample_v5 :
    TauCeti.hammingBallVolume 4 15 2 = 991 ∧
    (TauCeti.hammingBallVolume 4 15 2 : ℝ) < (2 * 15 + 2 : ℝ) ^ 2 ∧
    (4 ^ 15 : ℝ) / ((2 * 15 + 2 : ℝ) ^ 2) <
      (4 ^ 15 : ℝ) / (TauCeti.hammingBallVolume 4 15 2 : ℝ) := by
  have hvol : TauCeti.hammingBallVolume 4 15 2 = 991 := by
    rw [TauCeti.hammingBallVolume_def]
    decide
  refine ⟨hvol, ?_, ?_⟩
  · rw [hvol]
    norm_num
  · rw [hvol]
    norm_num

private lemma quaternary_ballVolume_2_gt_sq (n : ℕ) (hn : 31 ≤ n) :
    (2 * n + 2) ^ 2 < TauCeti.hammingBallVolume 4 n 2 := by
  have hvol : TauCeti.hammingBallVolume 4 n 2 = 1 + 3 * n + 9 * n.choose 2 := by
    rw [TauCeti.hammingBallVolume_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
    ring
  have hc2 : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1) := by
    intro m
    have hd := Nat.descFactorial_eq_factorial_mul_choose m 2
    have h2 : Nat.factorial 2 = 2 := by decide
    have hd2 : m.descFactorial 2 = m * (m - 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [h2] at hd
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : k + 31 - 1 = k + 30 := by omega
  have h2vol : 2 * TauCeti.hammingBallVolume 4 (k + 31) 2 =
      2 + 6 * (k + 31) + 9 * ((k + 31) * (k + 30)) := by
    rw [hvol]
    have hc2' := hc2 (k + 31)
    rw [hsub] at hc2'
    omega
  have hgt : 2 * (2 * (k + 31) + 2) ^ 2 <
      2 + 6 * (k + 31) + 9 * ((k + 31) * (k + 30)) := by
    nlinarith
  omega

/-- Repaired quaternary sphere-packing comparison for `v ≥ 6` (`n = 2 ^ (v - 1) - 1 ≥ 31`),
witnessing the shortened BCH construction `codeCL H` directly as well as `aldMaxSize 1 n 5`. -/
theorem quaternary_sphere_packing_repaired_v6 {v : ℕ} (hv : 6 ≤ v)
    (C : Set (Fin (2 ^ (v - 1) - 1) → Fin 4))
    (hC : C.Subsingleton ∨ 5 ≤ C.hammingMinDist) :
    let n : ℕ := 2 ^ (v - 1) - 1
    ∃ (s : ℕ) (H : Matrix (Fin s) (Fin (2 * n)) (ZMod 2)),
      IsALDCode 1 5 (codeCL H) ∧
      (Nat.card C : ℝ) ≤ (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n 2 : ℝ) ∧
      (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n 2 : ℝ) <
        (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ∧
      (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) ≤ ((codeCL H).card : ℝ) ∧
      ((codeCL H).card : ℝ) ≤ (aldMaxSize 1 n 5 : ℝ) := by
  intro n
  have hn31 : 31 ≤ n := by
    have : 2 ^ 5 ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsp := TauCeti.sphere_packing_bound (t := 2) hC
  rw [Fintype.card_fin, Fintype.card_fin] at hsp
  have hvol_pos : (0 : ℝ) < (TauCeti.hammingBallVolume 4 n 2 : ℝ) := by
    exact_mod_cast TauCeti.hammingBallVolume_pos 4 n 2
  have h1 : (Nat.card C : ℝ) ≤ (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n 2 : ℝ) := by
    rw [le_div_iff₀ hvol_pos]
    exact_mod_cast hsp
  have hvol_gt : (2 * n + 2) ^ 2 < TauCeti.hammingBallVolume 4 n 2 :=
    quaternary_ballVolume_2_gt_sq n hn31
  have h2 : (4 ^ n : ℝ) / (TauCeti.hammingBallVolume 4 n 2 : ℝ) <
      (4 ^ n : ℝ) / ((2 * n + 2 : ℝ) ^ 2) := by
    refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
    exact_mod_cast hvol_gt
  obtain ⟨s, H, hH_ald, hH_card⟩ := exists_codeCL_bch_d5 (by omega : 2 ≤ v)
  have hle : ((codeCL H).card : ℝ) ≤ (aldMaxSize 1 n 5 : ℝ) := by
    exact_mod_cast card_le_aldMaxSize hH_ald
  exact ⟨s, H, hH_ald, h1, h2, hH_card, hle⟩

end ShortenedBCHAndComparisons

end Papers.arxiv_1506_00740
