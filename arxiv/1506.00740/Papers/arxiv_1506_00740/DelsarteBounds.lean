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

public import Papers.arxiv_1506_00740.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Delsarte-Like Linear Programming Bounds via Alphabet Extension to `ℤ_10`

This module formalizes Section 4 (`ALD-Olgica.tex` lines 926–1057) of
Gabrys–Kiah–Milenkovic (`arXiv:1506.00740v5`):

1. **Alphabet embedding `φ^(10)` (`phi10Sym`, `phi10`) and distance profiles (`profile`,
   `profileSupport`, `completeDistWeight`, `completeDistEnum`)**: injective map from
   `𝔽_2^2` to `ℤ_10` capturing Class 1/2/3 ALD errors via `ℤ_10` differences (Figure 5).
2. **Enumerative properties (`claim_i`, `claim_ii`, `claim_iii`, `claim_iv_repaired`)**:
   Claim 1(i)–(iv): total weight, identity profile weight, absence of `±3` differences, and the
   repaired minimum-distance zero-weight condition (together with
   `claim_iv_unguarded_counterexample`).
3. **Additive characters and Delsarte switch identity (`chi10Sym`, `chi10`,
   `delsarteSwitchPoly`, `lemma_delswitch`)**: Lemma 12 and Eq. (8).
4. **Delsarte LP positivity and upper bound (`delsarteTransform`, `th_delsarte`,
   `IsDelsarteLPFeasible`, `delsarte_lp_bound`)**: Theorem 13 and companion LP bound.

## Source correspondence

* `ALD-Olgica.tex` lines 926–1057 (Section 4):
  - Lines 941–966 (Figure 5): `phi10Sym`, `phi10`, `zmod10_diff_ne_three`,
    `zmod10_diff_ne_seven`, `aldCoord_eq_of_phi10Sym_sub`.
  - Lines 972–986: `profile`, `profileSupport`, `completeDistWeight`, `completeDistEnum`.
  - Claim 1(i)–(iv) (lines 988–996): `claim_i`, `claim_ii`, `claim_iii`,
    `claim_iv_unguarded_counterexample`, `claim_iv_repaired`.
  - Lemma 12 & Eq. (8) (lines 998–1019): `chi10Sym`, `chi10`, `zMonom`, `delsarteSwitchPoly`,
    `lemma_delswitch`.
  - Theorem 13 & Delsarte LP (lines 1021–1057): `delsarteTransform`, `th_delsarte`,
    `IsDelsarteLPFeasible`, `delsarte_lp_bound`.

## Formalization notes

* Repair on Claim 1(iv) (`ALD-Olgica.tex` lines 993–995 and 1052–1054): the unguarded
  statement applies to the zero-difference profile `(n, 0, …, 0)` for any `d ≥ 1` and
  nonempty code (`claim_iv_unguarded_counterexample`); `claim_iv_repaired` and
  `IsDelsarteLPFeasible` include the off-diagonal condition `m 0 < n`.
-/

public section

namespace Papers.arxiv_1506_00740

open scoped BigOperators

section SymbolMapping

/-- Symbol mapping `φ^(10) : 𝔽_2 × 𝔽_2 → ℤ_10`: `(0,0) ↦ 0`, `(0,1) ↦ 1`, `(1,0) ↦ 9`,
`(1,1) ↦ 5`. -/
def phi10Sym (x : ZMod 2 × ZMod 2) : ZMod 10 :=
  if x.1 = 0 then (if x.2 = 0 then 0 else 1) else (if x.2 = 0 then 9 else 5)

theorem phi10Sym_def (x : ZMod 2 × ZMod 2) :
    phi10Sym x =
      if x.1 = 0 then (if x.2 = 0 then 0 else 1) else (if x.2 = 0 then 9 else 5) := by rfl

@[simp] theorem phi10Sym_zero_zero : phi10Sym (0, 0) = 0 := by rfl
@[simp] theorem phi10Sym_zero_one : phi10Sym (0, 1) = 1 := by decide
@[simp] theorem phi10Sym_one_zero : phi10Sym (1, 0) = 9 := by decide
@[simp] theorem phi10Sym_one_one : phi10Sym (1, 1) = 5 := by decide

theorem phi10Sym_injective : Function.Injective phi10Sym := by
  intro x y h
  revert x y h
  decide

/-- Coordinatewise alphabet embedding `φ^(10) : 𝔽_2^n × 𝔽_2^n → ℤ_10^n`. -/
def phi10 {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Fin n → ZMod 10 :=
  fun i ↦ phi10Sym (x.1 i, x.2 i)

theorem phi10_def {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    phi10 x = fun i ↦ phi10Sym (x.1 i, x.2 i) := by rfl

@[simp]
theorem phi10_apply {n : ℕ} (x : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (i : Fin n) :
    phi10 x i = phi10Sym (x.1 i, x.2 i) := by rfl

theorem phi10_injective {n : ℕ} : Function.Injective (phi10 (n := n)) := by
  intro x y h
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · exact congrArg Prod.fst (phi10Sym_injective (congrFun h i))
  · exact congrArg Prod.snd (phi10Sym_injective (congrFun h i))

theorem zmod10_diff_ne_three (x y : ZMod 2 × ZMod 2) :
    phi10Sym x - phi10Sym y ≠ 3 := by
  revert x y; decide

theorem zmod10_diff_ne_seven (x y : ZMod 2 × ZMod 2) :
    phi10Sym x - phi10Sym y ≠ 7 := by
  revert x y; decide

private lemma phi10Sym_sub_cases (x y : ZMod 2 × ZMod 2) :
    (phi10Sym x - phi10Sym y = 0 ↔ x = y) ∧
    ((phi10Sym x - phi10Sym y = 2 ∨ phi10Sym x - phi10Sym y = 8) ↔
      (x ≠ y ∧ x.1 ≠ x.2 ∧ y.1 ≠ y.2)) ∧
    (phi10Sym x - phi10Sym y = 5 ↔ (x ≠ y ∧ x.1 = x.2 ∧ y.1 = y.2)) := by
  revert x y; decide

theorem aldCoord_eq_of_phi10Sym_sub (lam : ℕ) (x y : ZMod 2 × ZMod 2) :
    aldCoord lam x y =
      if phi10Sym x - phi10Sym y = 0 then 0
      else if phi10Sym x - phi10Sym y = 2 ∨ phi10Sym x - phi10Sym y = 8 then lam
      else if phi10Sym x - phi10Sym y = 5 then 2 * (1 + lam)
      else 1 + lam := by
  obtain ⟨h0, h1, h2⟩ := phi10Sym_sub_cases x y
  rw [aldCoord_eq_ite]
  by_cases hxy : x = y
  · simp [hxy]
  · have hd0 : phi10Sym x - phi10Sym y ≠ 0 := mt h0.mp hxy
    simp only [hxy, hd0, ↓reduceIte]
    by_cases hc1 : x.1 ≠ x.2 ∧ y.1 ≠ y.2
    · have hd1 : phi10Sym x - phi10Sym y = 2 ∨ phi10Sym x - phi10Sym y = 8 :=
        h1.mpr ⟨hxy, hc1⟩
      simp [hc1, hd1]
    · have hd1 : ¬(phi10Sym x - phi10Sym y = 2 ∨ phi10Sym x - phi10Sym y = 8) :=
        fun h ↦ hc1 (h1.mp h).2
      simp only [hc1, hd1, ↓reduceIte]
      by_cases hc3 : x.1 = x.2 ∧ y.1 = y.2
      · have hd5 : phi10Sym x - phi10Sym y = 5 := h2.mpr ⟨hxy, hc3⟩
        simp [hc3, hd5]
      · have hd5 : phi10Sym x - phi10Sym y ≠ 5 := fun h ↦ hc3 (h2.mp h).2
        simp [hc3, hd5]

end SymbolMapping

section ProfileAndClaims

/-- Profile `P(x) = (m_0, …, m_9)` counting occurrences of each symbol in `ℤ_10`. -/
def profile {n : ℕ} (x : Fin n → ZMod 10) : Fin 10 → ℕ :=
  fun k ↦ (Finset.univ.filter fun i ↦ (x i).val = k.val).card

theorem profile_def {n : ℕ} (x : Fin n → ZMod 10) :
    profile x = fun k ↦ (Finset.univ.filter fun i ↦ (x i).val = k.val).card := by rfl

@[simp]
theorem profile_apply {n : ℕ} (x : Fin n → ZMod 10) (k : Fin 10) :
    profile x k = (Finset.univ.filter fun i ↦ (x i).val = k.val).card := by rfl

theorem sum_profile_eq {n : ℕ} (x : Fin n → ZMod 10) :
    ∑ k : Fin 10, profile x k = n := by
  simp only [profile_apply]
  rw [← Finset.card_biUnion]
  · have hu : (Finset.univ : Finset (Fin 10)).biUnion
        (fun k ↦ Finset.univ.filter fun i : Fin n ↦ (x i).val = k.val) = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨⟨(x i).val, ZMod.val_lt (x i)⟩, rfl⟩
    rw [hu, Finset.card_univ, Fintype.card_fin]
  · intro j _ k _ hjk
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hj hk
    exact hjk (Fin.ext (hj.symm.trans hk))

theorem profile_le {n : ℕ} (x : Fin n → ZMod 10) (k : Fin 10) :
    profile x k ≤ n := by
  rw [profile_apply]
  calc (Finset.univ.filter fun i : Fin n ↦ (x i).val = k.val).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

@[simp]
theorem profile_zero {n : ℕ} :
    profile (0 : Fin n → ZMod 10) = fun k ↦ if k = 0 then n else 0 := by
  ext k
  rw [profile_apply]
  by_cases hk : k = 0
  · subst hk
    simp [Finset.filter_true_of_mem]
  · have hkval : (0 : ℕ) ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    simp [hk, hkval]

theorem profile_eq_zero_profile_iff {n : ℕ} (x : Fin n → ZMod 10) :
    profile x = (fun k ↦ if k = 0 then n else 0) ↔ x = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [profile_apply, ↓reduceIte, Fin.val_zero] at h0
    have hsub : Finset.univ.filter (fun i : Fin n ↦ (x i).val = 0) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [h0, Fintype.card_fin]
    ext i
    have hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ (x i).val = 0) := by
      rw [hsub]; exact Finset.mem_univ i
    have hv : (x i).val = 0 := (Finset.mem_filter.mp hi).2
    exact (ZMod.val_eq_zero (x i)).mp hv
  · intro hx
    subst hx
    exact profile_zero

/-- Finite support of all valid length-`n` profiles `(m_0, …, m_9)` summing to `n`. -/
def profileSupport (n : ℕ) : Finset (Fin 10 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 10 ↦ Finset.range (n + 1)).filter
    fun m ↦ ∑ k : Fin 10, m k = n

theorem profileSupport_def (n : ℕ) :
    profileSupport n =
      (Fintype.piFinset fun _ : Fin 10 ↦ Finset.range (n + 1)).filter
        fun m ↦ ∑ k : Fin 10, m k = n := by rfl

@[simp]
theorem mem_profileSupport {n : ℕ} {m : Fin 10 → ℕ} :
    m ∈ profileSupport n ↔ ∑ k : Fin 10, m k = n := by
  rw [profileSupport_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun k ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have hle : m k ≤ ∑ j : Fin 10, m j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ k)
  omega

theorem profile_mem_profileSupport {n : ℕ} (x : Fin n → ZMod 10) :
    profile x ∈ profileSupport n :=
  mem_profileSupport.mpr (sum_profile_eq x)

private lemma phi10Sym_sub_c0_c1 (a b : ZMod 2 × ZMod 2) :
    (let d := phi10Sym a - phi10Sym b
     (if d = 0 then 0 else if d = 2 ∨ d = 8 then 0 else if d = 5 then 2 else 1) =
       ((if d.val = 1 then 1 else 0) + (if d.val = 4 then 1 else 0) +
         (if d.val = 6 then 1 else 0) + (if d.val = 9 then 1 else 0)) +
       2 * (if d.val = 5 then 1 else 0)) ∧
    (let d := phi10Sym a - phi10Sym b
     (if d = 0 then 0 else if d = 2 ∨ d = 8 then 1 else if d = 5 then 2 else 1) =
       ((if d.val = 1 then 1 else 0) + (if d.val = 4 then 1 else 0) +
         (if d.val = 6 then 1 else 0) + (if d.val = 9 then 1 else 0)) +
       ((if d.val = 2 then 1 else 0) + (if d.val = 8 then 1 else 0)) +
       2 * (if d.val = 5 then 1 else 0)) := by
  revert a b; decide

private lemma aldCoord_eq_phi10_indicators (lam : ℕ) (a b : ZMod 2 × ZMod 2) :
    let d := phi10Sym a - phi10Sym b
    aldCoord lam a b =
      (1 + lam) * ((if d.val = 1 then 1 else 0) + (if d.val = 4 then 1 else 0) +
        (if d.val = 6 then 1 else 0) + (if d.val = 9 then 1 else 0)) +
      lam * ((if d.val = 2 then 1 else 0) + (if d.val = 8 then 1 else 0)) +
      2 * (1 + lam) * (if d.val = 5 then 1 else 0) := by
  obtain ⟨h0, h1⟩ := phi10Sym_sub_c0_c1 a b
  have hid : aldCoord lam a b =
      (if phi10Sym a - phi10Sym b = 0 then 0
        else if phi10Sym a - phi10Sym b = 2 ∨ phi10Sym a - phi10Sym b = 8 then 0
        else if phi10Sym a - phi10Sym b = 5 then 2 else 1) +
      lam * (if phi10Sym a - phi10Sym b = 0 then 0
        else if phi10Sym a - phi10Sym b = 2 ∨ phi10Sym a - phi10Sym b = 8 then 1
        else if phi10Sym a - phi10Sym b = 5 then 2 else 1) := by
    rw [aldCoord_eq_of_phi10Sym_sub]
    split_ifs <;> ring
  dsimp only at h0 h1 ⊢
  rw [hid, h0, h1]
  ring

theorem aldDist_eq_profile_weight {n : ℕ} (lam : ℕ)
    (x y : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    aldDist lam x y =
      let m := profile (phi10 x - phi10 y)
      (1 + lam) * (m 1 + m 4 + m 6 + m 9) + lam * (m 2 + m 8) + 2 * (1 + lam) * m 5 := by
  have hv1 : (1 : Fin 10).val = 1 := rfl
  have hv2 : (2 : Fin 10).val = 2 := rfl
  have hv4 : (4 : Fin 10).val = 4 := rfl
  have hv5 : (5 : Fin 10).val = 5 := rfl
  have hv6 : (6 : Fin 10).val = 6 := rfl
  have hv8 : (8 : Fin 10).val = 8 := rfl
  have hv9 : (9 : Fin 10).val = 9 := rfl
  rw [aldDist_def]
  simp only [profile_apply, hv1, hv2, hv4, hv5, hv6, hv8, hv9, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [Pi.sub_apply, phi10_apply] using
    aldCoord_eq_phi10_indicators lam (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- Complete distance weight `w[m_0, …, m_9]` of a code `C ⊆ 𝔽_2^n × 𝔽_2^n`. -/
noncomputable def completeDistWeight {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (m : Fin 10 → ℕ) : ℝ :=
  (1 / (C.card : ℝ)) *
    (((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m).card : ℝ)

theorem completeDistWeight_def {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (m : Fin 10 → ℕ) :
    completeDistWeight C m =
      (1 / (C.card : ℝ)) *
        (((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m).card : ℝ) := by rfl

theorem completeDistWeight_nonneg {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (m : Fin 10 → ℕ) :
    0 ≤ completeDistWeight C m := by
  rw [completeDistWeight_def]
  positivity

theorem completeDistWeight_eq_zero_of_not_mem_profileSupport {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) {m : Fin 10 → ℕ}
    (hm : m ∉ profileSupport n) :
    completeDistWeight C m = 0 := by
  rw [completeDistWeight_def]
  have hfilt : ((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hpm
    exact hm (hpm ▸ profile_mem_profileSupport (phi10 p.1 - phi10 p.2))
  simp [hfilt]

/-- Complete distance enumerator `W_C(z_0, …, z_9)` as a multivariate polynomial over `ℝ`. -/
noncomputable def completeDistEnum {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : MvPolynomial (Fin 10) ℝ :=
  ∑ m ∈ profileSupport n,
    MvPolynomial.C (completeDistWeight C m) * ∏ k : Fin 10, MvPolynomial.X k ^ m k

theorem completeDistEnum_def {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    completeDistEnum C =
      ∑ m ∈ profileSupport n,
        MvPolynomial.C (completeDistWeight C m) * ∏ k : Fin 10, MvPolynomial.X k ^ m k := by
  rfl

/-- Claim (i) (`ALD-Olgica.tex`, line 990): sum of weights equals `|C|`, i.e., evaluating
`W_C` at `(1, …, 1)` recovers `|C|`. -/
theorem claim_i {n : ℕ} {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : C.Nonempty) :
    (C.card : ℝ) = ∑ m ∈ profileSupport n, completeDistWeight C m ∧
      MvPolynomial.eval (fun _ ↦ 1) (completeDistEnum C) = (C.card : ℝ) := by
  have hsum_card :
      ∑ m ∈ profileSupport n,
        ((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m).card =
        (C ×ˢ C).card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (fun p _ ↦ profile_mem_profileSupport (phi10 p.1 - phi10 p.2))
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have h1 : (C.card : ℝ) = ∑ m ∈ profileSupport n, completeDistWeight C m := by
    simp only [completeDistWeight_def, ← Finset.mul_sum, ← Nat.cast_sum, hsum_card,
      Finset.card_product, Nat.cast_mul]
    field_simp [hne]
  refine ⟨h1, ?_⟩
  rw [completeDistEnum_def, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, one_pow,
    Finset.prod_const_one, mul_one]
  exact h1.symm

/-- Claim (ii) (`ALD-Olgica.tex`, line 991): `w[n, 0, …, 0] = 1` for every nonempty code. -/
theorem claim_ii {n : ℕ} {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : C.Nonempty) :
    completeDistWeight C (fun k ↦ if k = 0 then n else 0) = 1 := by
  rw [completeDistWeight_def]
  have hfilt : ((C ×ˢ C).filter fun p ↦
      profile (phi10 p.1 - phi10 p.2) = fun k ↦ if k = 0 then n else 0) =
      C.image (fun x ↦ (x, x)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      profile_eq_zero_profile_iff, sub_eq_zero, phi10_injective.eq_iff]
    constructor
    · rintro ⟨⟨ha, _⟩, hab⟩
      exact ⟨a, ha, Prod.ext rfl hab⟩
    · rintro ⟨x, hx, hpair⟩
      have hxa : x = a := congrArg Prod.fst hpair
      have hxb : x = b := congrArg Prod.snd hpair
      subst hxa
      exact ⟨⟨hx, hxb ▸ hx⟩, hxb⟩
  have hinj : Function.Injective (fun x : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦ (x, x)) :=
    fun _ _ h ↦ congrArg Prod.fst h
  have hne : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  rw [hfilt, Finset.card_image_of_injective C hinj]
  exact one_div_mul_cancel hne

/-- Claim (iii) (`ALD-Olgica.tex`, line 992): `w[m_0, …, m_9] = 0` whenever `m_3 > 0` or
`m_7 > 0`. -/
theorem claim_iii {n : ℕ} (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    {m : Fin 10 → ℕ} (hm : m 3 > 0 ∨ m 7 > 0) :
    completeDistWeight C m = 0 := by
  rw [completeDistWeight_def]
  have hfilt : ((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hpm
    rcases hm with h3 | h7
    · have hpos : 0 < (profile (phi10 p.1 - phi10 p.2)) 3 := hpm ▸ h3
      rw [profile_apply, Finset.card_pos] at hpos
      obtain ⟨i, hi⟩ := hpos
      have hval := (Finset.mem_filter.mp hi).2
      have hd : phi10Sym (p.1.1 i, p.1.2 i) - phi10Sym (p.2.1 i, p.2.2 i) = 3 := by
        apply ZMod.val_injective
        have h3val : (3 : Fin 10).val = (3 : ZMod 10).val := by decide
        rw [← h3val]
        simpa [Pi.sub_apply, phi10_apply] using hval
      exact zmod10_diff_ne_three _ _ hd
    · have hpos : 0 < (profile (phi10 p.1 - phi10 p.2)) 7 := hpm ▸ h7
      rw [profile_apply, Finset.card_pos] at hpos
      obtain ⟨i, hi⟩ := hpos
      have hval := (Finset.mem_filter.mp hi).2
      have hd : phi10Sym (p.1.1 i, p.1.2 i) - phi10Sym (p.2.1 i, p.2.2 i) = 7 := by
        apply ZMod.val_injective
        have h7val : (7 : Fin 10).val = (7 : ZMod 10).val := by decide
        rw [← h7val]
        simpa [Pi.sub_apply, phi10_apply] using hval
      exact zmod10_diff_ne_seven _ _ hd
  simp [hfilt]

/-- Counterexample to unguarded Claim 1(iv) (`ALD-Olgica.tex`, lines 993–995):
without the off-diagonal condition `m 0 < n`, the nontrivial `(4, 1)`-code
`C = {((0); (0)), ((1); (1))}` of length `n = 1` violates the unguarded claim at
`m = (1, 0, …, 0)`. -/
theorem claim_iv_unguarded_counterexample :
    ∃ (C : Finset ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2))) (m : Fin 10 → ℕ),
      C.Nonempty ∧ C.card = 2 ∧ IsALDCode 1 4 C ∧ m ∈ profileSupport 1 ∧
      (1 + 1) * (m 1 + m 4 + m 6 + m 9) + 1 * (m 2 + m 8) + 2 * (1 + 1) * m 5 < 4 ∧
      completeDistWeight C m = 1 ∧ completeDistWeight C m ≠ 0 := by
  let x₀ : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) := (fun _ ↦ 0, fun _ ↦ 0)
  let x₁ : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) := (fun _ ↦ 1, fun _ ↦ 1)
  let C : Finset ((Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)) := {x₀, x₁}
  let m : Fin 10 → ℕ := fun k ↦ if k = 0 then 1 else 0
  have hne : x₀ ≠ x₁ := by
    intro h
    have h0 : (0 : ZMod 2) = 1 := congrFun (congrArg Prod.fst h) 0
    exact absurd h0 (by decide)
  have hCne : C.Nonempty := ⟨x₀, by simp [C]⟩
  have hcard : C.card = 2 := Finset.card_pair hne
  have hdist01 : aldDist 1 x₀ x₁ = 4 := by
    rw [aldDist_def]
    simp [x₀, x₁, aldCoord_zero_zero_one_one]
  have hcode : IsALDCode 1 4 C := by
    rw [isALDCode_iff]
    intro a ha b hb hab
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdist01.ge
    · rw [aldDist_comm]; exact hdist01.ge
    · exact absurd rfl hab
  have hm_supp : m ∈ profileSupport 1 := by
    have hm0 : m = profile (0 : Fin 1 → ZMod 10) := profile_zero.symm
    rw [hm0]
    exact profile_mem_profileSupport 0
  have hlt :
      (1 + 1) * (m 1 + m 4 + m 6 + m 9) + 1 * (m 2 + m 8) + 2 * (1 + 1) * m 5 < 4 := by
    simp [m]
  have hw : completeDistWeight C m = 1 := claim_ii hCne
  exact ⟨C, m, hCne, hcard, hcode, hm_supp, hlt, hw, hw ▸ one_ne_zero⟩

/-- Repaired Claim (iv) (`ALD-Olgica.tex`, lines 993–995) under the off-diagonal condition
`m ≠ (n, 0, …, 0)`. -/
theorem claim_iv_repaired_ne {n lam d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hC : IsALDCode lam d C)
    {m : Fin 10 → ℕ} (hm : m ≠ fun k ↦ if k = 0 then n else 0)
    (hlt : (1 + lam) * (m 1 + m 4 + m 6 + m 9) + lam * (m 2 + m 8) +
      2 * (1 + lam) * m 5 < d) :
    completeDistWeight C m = 0 := by
  rw [isALDCode_iff] at hC
  rw [completeDistWeight_def]
  have hfilt : ((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hpm
    rw [Finset.mem_product] at hp
    have hne_pair : p.1 ≠ p.2 := by
      intro heq
      apply hm
      rw [← hpm, heq, sub_self, profile_zero]
    have hd := hC p.1 hp.1 p.2 hp.2 hne_pair
    rw [aldDist_eq_profile_weight, hpm] at hd
    dsimp only at hd
    omega
  simp [hfilt]

/-- Repaired Claim (iv) (`ALD-Olgica.tex`, lines 993–995): adding `m 0 < n` excludes the
diagonal profile `(n, 0, …, 0)`. -/
theorem claim_iv_repaired {n lam d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hC : IsALDCode lam d C)
    {m : Fin 10 → ℕ} (hm : m 0 < n)
    (hlt : (1 + lam) * (m 1 + m 4 + m 6 + m 9) + lam * (m 2 + m 8) +
      2 * (1 + lam) * m 5 < d) :
    completeDistWeight C m = 0 := by
  refine claim_iv_repaired_ne hC ?_ hlt
  intro h
  have h0 := congrFun h 0
  simp only [↓reduceIte] at h0
  omega

end ProfileAndClaims

section CharactersAndSwitch

/-- Additive character `χ(a, b) = exp(-2πi a b / 10)` on `ℤ_10`. -/
noncomputable def chi10Sym (a b : ZMod 10) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / 10)

theorem chi10Sym_def (a b : ZMod 10) :
    chi10Sym a b =
      Complex.exp (-2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / 10) := by rfl

@[simp]
theorem chi10Sym_zero_left (b : ZMod 10) : chi10Sym 0 b = 1 := by
  simp [chi10Sym_def]

@[simp]
theorem chi10Sym_zero_right (a : ZMod 10) : chi10Sym a 0 = 1 := by
  simp [chi10Sym_def]

theorem chi10Sym_comm (a b : ZMod 10) : chi10Sym a b = chi10Sym b a := by
  simp only [chi10Sym_def, mul_comm a.val b.val]

private lemma chi10Sym_eq_of_intCast (a : ZMod 10) (k : ℤ) :
    chi10Sym a (k : ZMod 10) =
      Complex.exp (-2 * Real.pi * Complex.I * ((a.val : ℂ) * (k : ℂ)) / 10) := by
  rw [chi10Sym_def]
  have hk_mod : ((k : ZMod 10).val : ℤ) = k % 10 := ZMod.val_intCast k
  have hk_decomp : (k : ℤ) = 10 * (k / 10) + ((k : ZMod 10).val : ℤ) := by
    rw [hk_mod, Int.mul_ediv_add_emod]
  have hkC : (k : ℂ) = 10 * ((k / 10 : ℤ) : ℂ) + (((k : ZMod 10).val : ℕ) : ℂ) := by
    exact_mod_cast hk_decomp
  have hexp :
      -2 * Real.pi * Complex.I * ((a.val : ℂ) * (k : ℂ)) / 10 =
        -2 * Real.pi * Complex.I * ((a.val * (k : ZMod 10).val : ℕ) : ℂ) / 10 +
          ((-(a.val : ℤ) * (k / 10) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hkC]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem chi10Sym_add_right (a b c : ZMod 10) :
    chi10Sym a (b + c) = chi10Sym a b * chi10Sym a c := by
  have hbc : (((b.val : ℤ) + (c.val : ℤ) : ℤ) : ZMod 10) = b + c := by simp
  rw [← hbc, chi10Sym_eq_of_intCast, chi10Sym_def, chi10Sym_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chi10Sym_neg_right (a b : ZMod 10) :
    chi10Sym a (-b) = (chi10Sym a b)⁻¹ := by
  have hb : (((-(b.val : ℤ)) : ℤ) : ZMod 10) = -b := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hb, chi10Sym_eq_of_intCast, chi10Sym_def, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem chi10Sym_conj (a b : ZMod 10) :
    star (chi10Sym a b) = chi10Sym a (-b) := by
  rw [chi10Sym_neg_right, chi10Sym_def]
  have hconj : star (Complex.exp
      (-2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / 10)) =
      Complex.exp (star (-2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / 10)) := by
    simpa only [Complex.star_def] using
      (Complex.exp_conj (-2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / 10)).symm
  rw [hconj, ← Complex.exp_neg]
  congr 1
  simp only [Complex.star_def, map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_natCast]
  ring

theorem chi10Sym_mul_conj (a b : ZMod 10) :
    chi10Sym a b * star (chi10Sym a b) = 1 := by
  rw [chi10Sym_conj, chi10Sym_neg_right]
  exact mul_inv_cancel₀ (Complex.exp_ne_zero _)

private lemma chi10Sym_natCast_right (a : ZMod 10) (m : ℕ) :
    chi10Sym a (m : ZMod 10) = chi10Sym a 1 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, chi10Sym_add_right, ih, pow_succ]

private lemma chi10Sym_one_ne_one {j : ZMod 10} (hj : j ≠ 0) :
    chi10Sym j 1 ≠ 1 := by
  rw [chi10Sym_def, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1val : (1 : ZMod 10).val = 1 := by decide
  have hk' : -((j.val : ℂ) / 10) = (k : ℂ) := by
    apply mul_left_cancel₀ hpi
    calc (2 * Real.pi * Complex.I) * -((j.val : ℂ) / 10)
        = -2 * Real.pi * Complex.I * ((j.val * (1 : ZMod 10).val : ℕ) : ℂ) / 10 := by
            rw [h1val, mul_one]; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (k : ℂ) := mul_comm _ _
  have hZ : -(j.val : ℤ) = 10 * k := by
    have h10 : -(j.val : ℂ) = 10 * (k : ℂ) := by
      linear_combination 10 * hk'
    have hz : ((-(j.val : ℤ) : ℤ) : ℂ) = ((10 * k : ℤ) : ℂ) := by
      simpa only [Int.cast_neg, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat] using h10
    exact Int.cast_injective hz
  have hjpos : 0 < j.val :=
    Nat.pos_of_ne_zero fun h ↦ hj (ZMod.val_injective 10 (by simpa using h))
  have hjlt : j.val < 10 := ZMod.val_lt j
  omega

private lemma chi10Sym_sum_eq_zero {j : ZMod 10} (hj : j ≠ 0) :
    ∑ i : Fin 10, chi10Sym (i.val : ZMod 10) j = 0 := by
  have hcomm : ∑ i : Fin 10, chi10Sym (i.val : ZMod 10) j =
      ∑ i : Fin 10, chi10Sym j 1 ^ i.val := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [chi10Sym_comm, chi10Sym_natCast_right]
  rw [hcomm, Fin.sum_univ_eq_sum_range (fun k ↦ chi10Sym j 1 ^ k) 10]
  have hgeom := geom_sum_mul (chi10Sym j 1) 10
  have hpow : chi10Sym j 1 ^ 10 = 1 := by
    rw [← chi10Sym_natCast_right]
    have h10 : ((10 : ℕ) : ZMod 10) = 0 := by decide
    rw [h10, chi10Sym_zero_right]
  rw [hpow, sub_self] at hgeom
  have hne : chi10Sym j 1 - 1 ≠ 0 := sub_ne_zero.mpr (chi10Sym_one_ne_one hj)
  exact (mul_eq_zero.mp hgeom).resolve_right hne

/-- Multivariate additive character `χ(x, y) = exp(-2πi (x · y) / 10)` on `ℤ_10^n`. -/
noncomputable def chi10 {n : ℕ} (x y : Fin n → ZMod 10) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((∑ i : Fin n, (x i).val * (y i).val : ℕ) : ℂ) / 10)

theorem chi10_def {n : ℕ} (x y : Fin n → ZMod 10) :
    chi10 x y =
      Complex.exp
        (-2 * Real.pi * Complex.I * ((∑ i : Fin n, (x i).val * (y i).val : ℕ) : ℂ) / 10) := by
  rfl

theorem chi10_eq_prod {n : ℕ} (x y : Fin n → ZMod 10) :
    chi10 x y = ∏ i : Fin n, chi10Sym (x i) (y i) := by
  rw [chi10_def]
  simp only [chi10Sym_def, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

theorem chi10_comm {n : ℕ} (x y : Fin n → ZMod 10) :
    chi10 x y = chi10 y x := by
  rw [chi10_eq_prod, chi10_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ chi10Sym_comm (x i) (y i)

theorem chi10_add_right {n : ℕ} (x y z : Fin n → ZMod 10) :
    chi10 x (y + z) = chi10 x y * chi10 x z := by
  rw [chi10_eq_prod, chi10_eq_prod, chi10_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ chi10Sym_add_right (x i) (y i) (z i)

theorem chi10_neg_right {n : ℕ} (x y : Fin n → ZMod 10) :
    chi10 x (-y) = (chi10 x y)⁻¹ := by
  rw [chi10_eq_prod, chi10_eq_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ chi10Sym_neg_right (x i) (y i)

theorem chi10_conj {n : ℕ} (x y : Fin n → ZMod 10) :
    star (chi10 x y) = chi10 x (-y) := by
  rw [chi10_eq_prod, chi10_eq_prod, star_prod]
  exact Finset.prod_congr rfl fun i _ ↦ chi10Sym_conj (x i) (y i)

theorem chi10_sub_right {n : ℕ} (x y z : Fin n → ZMod 10) :
    chi10 x (y - z) = chi10 x y * star (chi10 x z) := by
  rw [sub_eq_add_neg, chi10_add_right, chi10_conj]

/-- Monomial `z(x) = ∏ k, z_k^{m_k}` associated to the profile of `x ∈ ℤ_10^n`. -/
noncomputable def zMonom {n : ℕ} (x : Fin n → ZMod 10) : MvPolynomial (Fin 10) ℂ :=
  ∏ k : Fin 10, MvPolynomial.X k ^ profile x k

theorem zMonom_def {n : ℕ} (x : Fin n → ZMod 10) :
    zMonom x = ∏ k : Fin 10, MvPolynomial.X k ^ profile x k := by rfl

/-- Delsarte switch polynomial `F_z(m_0, …, m_9)`. -/
noncomputable def delsarteSwitchPoly (m : Fin 10 → ℕ) : MvPolynomial (Fin 10) ℂ :=
  ∏ j : Fin 10,
    (∑ i : Fin 10,
      MvPolynomial.C (chi10Sym (i.val : ZMod 10) (j.val : ZMod 10)) *
        MvPolynomial.X i) ^ m j

theorem delsarteSwitchPoly_def (m : Fin 10 → ℕ) :
    delsarteSwitchPoly m =
      ∏ j : Fin 10,
        (∑ i : Fin 10,
          MvPolynomial.C (chi10Sym (i.val : ZMod 10) (j.val : ZMod 10)) *
            MvPolynomial.X i) ^ m j := by rfl

private def zmod10ToFin10 (a : ZMod 10) : Fin 10 :=
  ⟨a.val, ZMod.val_lt a⟩

private def fin10ToZMod10 (k : Fin 10) : ZMod 10 :=
  (k.val : ZMod 10)

private lemma zmod10ToFin10_fin10ToZMod10 (k : Fin 10) :
    zmod10ToFin10 (fin10ToZMod10 k) = k := by
  apply Fin.ext
  change ((k.val : ZMod 10).val) = k.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]

private lemma fin10ToZMod10_zmod10ToFin10 (a : ZMod 10) :
    fin10ToZMod10 (zmod10ToFin10 a) = a := by
  change (a.val : ZMod 10) = a
  exact ZMod.natCast_zmod_val a

private def fin10VecEquivZMod10Vec (n : ℕ) : (Fin n → Fin 10) ≃ (Fin n → ZMod 10) where
  toFun y r := fin10ToZMod10 (y r)
  invFun y r := zmod10ToFin10 (y r)
  left_inv y := funext fun r ↦ zmod10ToFin10_fin10ToZMod10 (y r)
  right_inv y := funext fun r ↦ fin10ToZMod10_zmod10ToFin10 (y r)

private lemma zMonom_eq_prod {n : ℕ} (y : Fin n → ZMod 10) :
    zMonom y = ∏ r : Fin n, MvPolynomial.X (zmod10ToFin10 (y r)) := by
  rw [zMonom_def]
  have hfib := Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 10)))
    (g := fun r ↦ zmod10ToFin10 (y r)) (fun _ _ ↦ Finset.mem_univ _)
    (fun r ↦ (MvPolynomial.X (zmod10ToFin10 (y r)) : MvPolynomial (Fin 10) ℂ))
  rw [← hfib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hset : (Finset.univ.filter fun r : Fin n ↦ zmod10ToFin10 (y r) = k) =
      Finset.univ.filter fun r : Fin n ↦ (y r).val = k.val := by
    ext r
    simp [zmod10ToFin10, Fin.ext_iff]
  have hconst :
      (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ zmod10ToFin10 (y r) = k),
        MvPolynomial.X (zmod10ToFin10 (y r)) : MvPolynomial (Fin 10) ℂ) =
      ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ zmod10ToFin10 (y r) = k),
        MvPolynomial.X k := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hconst, Finset.prod_const, hset, profile_apply]

/-- Lemma 12 (`ALD-Olgica.tex`, lines 1002–1009): switching character sum
against monomials `z(y)`. -/
theorem lemma_delswitch {n : ℕ} (x : Fin n → ZMod 10) :
    ∑ y : Fin n → ZMod 10, zMonom y * MvPolynomial.C (chi10 x y) =
      delsarteSwitchPoly (profile x) := by
  have hlhs :
      (∑ y : Fin n → ZMod 10, zMonom y * MvPolynomial.C (chi10 x y)) =
      ∑ y : Fin n → Fin 10,
        ∏ r : Fin n,
          MvPolynomial.C (chi10Sym (x r) (fin10ToZMod10 (y r))) * MvPolynomial.X (y r) := by
    rw [← (fin10VecEquivZMod10Vec n).sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [zMonom_eq_prod, chi10_eq_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    dsimp [fin10VecEquivZMod10Vec]
    rw [zmod10ToFin10_fin10ToZMod10, mul_comm]
  have hrhs :
      delsarteSwitchPoly (profile x) =
      ∏ r : Fin n,
        ∑ i : Fin 10,
          MvPolynomial.C (chi10Sym (x r) (fin10ToZMod10 i)) * MvPolynomial.X i := by
    rw [delsarteSwitchPoly_def]
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 10)))
      (g := fun r ↦ zmod10ToFin10 (x r)) (fun _ _ ↦ Finset.mem_univ _)
      (fun r ↦ ∑ i : Fin 10,
        MvPolynomial.C (chi10Sym (x r) (fin10ToZMod10 i)) * MvPolynomial.X i)
    rw [← hfib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hset : (Finset.univ.filter fun r : Fin n ↦ zmod10ToFin10 (x r) = j) =
        Finset.univ.filter fun r : Fin n ↦ (x r).val = j.val := by
      ext r
      simp [zmod10ToFin10, Fin.ext_iff]
    have hconst :
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ zmod10ToFin10 (x r) = j),
          ∑ i : Fin 10,
            MvPolynomial.C (chi10Sym (x r) (fin10ToZMod10 i)) * MvPolynomial.X i) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin n ↦ zmod10ToFin10 (x r) = j),
          ∑ i : Fin 10,
            MvPolynomial.C (chi10Sym (i.val : ZMod 10) (j.val : ZMod 10)) *
              MvPolynomial.X i := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxj : zmod10ToFin10 (x r) = j := (Finset.mem_filter.mp hr).2
      have hxr : x r = (j.val : ZMod 10) := by
        rw [← fin10ToZMod10_zmod10ToFin10 (x r), hxj]
        rfl
      rw [hxr, chi10Sym_comm]
      rfl
    rw [hconst, Finset.prod_const, hset, profile_apply]
  rw [hlhs, hrhs, Fintype.prod_sum]

end CharactersAndSwitch

section DelsarteTheoremAndLP

/-- Delsarte-transformed polynomial `∑ w[m] F_z(m)` (Theorem 13). -/
noncomputable def delsarteTransform {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : MvPolynomial (Fin 10) ℂ :=
  ∑ m ∈ profileSupport n,
    MvPolynomial.C (completeDistWeight C m : ℂ) * delsarteSwitchPoly m

theorem delsarteTransform_def {n : ℕ}
    (C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) :
    delsarteTransform C =
      ∑ m ∈ profileSupport n,
        MvPolynomial.C (completeDistWeight C m : ℂ) * delsarteSwitchPoly m := by rfl

/-- Exact squared-modulus identity underlying Theorem 13
(`ALD-Olgica.tex`, lines 1031–1045). -/
theorem delsarteTransform_eq_sum_normSq {n : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hC : C.Nonempty) :
    delsarteTransform C =
      ∑ u : Fin n → ZMod 10,
        MvPolynomial.C
          (((1 / (C.card : ℝ)) * ‖∑ x ∈ C, chi10 u (phi10 x)‖ ^ 2 : ℝ) : ℂ) * zMonom u := by
  have hneR : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hneC : (C.card : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneR
  have hCne : MvPolynomial.C (C.card : ℂ) ≠ (0 : MvPolynomial (Fin 10) ℂ) := by
    simp only [ne_eq, map_eq_zero]
    exact hneC
  apply mul_left_cancel₀ hCne
  have hlhs :
      MvPolynomial.C (C.card : ℂ) * delsarteTransform C =
        ∑ p ∈ C ×ˢ C, delsarteSwitchPoly (profile (phi10 p.1 - phi10 p.2)) := by
    rw [delsarteTransform_def, Finset.mul_sum]
    have hterm :
        (∑ m ∈ profileSupport n,
          MvPolynomial.C (C.card : ℂ) *
            (MvPolynomial.C (completeDistWeight C m : ℂ) * delsarteSwitchPoly m)) =
        ∑ m ∈ profileSupport n,
          ∑ p ∈ (C ×ˢ C).filter (fun p ↦ profile (phi10 p.1 - phi10 p.2) = m),
            delsarteSwitchPoly (profile (phi10 p.1 - phi10 p.2)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hcard_eq :
          (MvPolynomial.C (C.card : ℂ) * MvPolynomial.C (completeDistWeight C m : ℂ)) *
            delsarteSwitchPoly m =
          (((C ×ˢ C).filter fun p ↦ profile (phi10 p.1 - phi10 p.2) = m).card : ℕ) •
            delsarteSwitchPoly m := by
        rw [nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, ← map_mul]
        congr 2
        rw [completeDistWeight_def]
        push_cast
        field_simp [hneC]
      rw [← mul_assoc, hcard_eq, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hterm]
    exact Finset.sum_fiberwise_of_maps_to
      (s := C ×ˢ C) (t := profileSupport n)
      (g := fun p ↦ profile (phi10 p.1 - phi10 p.2))
      (fun p _ ↦ profile_mem_profileSupport (phi10 p.1 - phi10 p.2))
      (fun p ↦ delsarteSwitchPoly (profile (phi10 p.1 - phi10 p.2)))
  have hswitch :
      (∑ p ∈ C ×ˢ C, delsarteSwitchPoly (profile (phi10 p.1 - phi10 p.2))) =
        ∑ u : Fin n → ZMod 10,
          MvPolynomial.C ((‖∑ x ∈ C, chi10 u (phi10 x)‖ ^ 2 : ℝ) : ℂ) * zMonom u := by
    have h1 :
        (∑ p ∈ C ×ˢ C, delsarteSwitchPoly (profile (phi10 p.1 - phi10 p.2))) =
          ∑ p ∈ C ×ˢ C, ∑ u : Fin n → ZMod 10,
            zMonom u * MvPolynomial.C (chi10 (phi10 p.1 - phi10 p.2) u) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact (lemma_delswitch (phi10 p.1 - phi10 p.2)).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum]
    have hsum_chi :
        (∑ p ∈ C ×ˢ C, chi10 (phi10 p.1 - phi10 p.2) u) =
          (‖∑ x ∈ C, chi10 u (phi10 x)‖ ^ 2 : ℝ) := by
      rw [Finset.sum_product]
      have hfactor :
          (∑ x ∈ C, ∑ y ∈ C, chi10 (phi10 x - phi10 y) u) =
            (∑ x ∈ C, chi10 u (phi10 x)) * star (∑ y ∈ C, chi10 u (phi10 y)) := by
        rw [Finset.sum_mul, star_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [chi10_comm, chi10_sub_right]
      rw [hfactor]
      simpa only [Complex.star_def] using
        Complex.mul_conj (∑ x ∈ C, chi10 u (phi10 x)) |>.trans
          (by rw [Complex.normSq_eq_norm_sq])
    rw [hsum_chi, mul_comm]
  have hrhs :
      MvPolynomial.C (C.card : ℂ) *
        (∑ u : Fin n → ZMod 10,
          MvPolynomial.C
            (((1 / (C.card : ℝ)) * ‖∑ x ∈ C, chi10 u (phi10 x)‖ ^ 2 : ℝ) : ℂ) *
            zMonom u) =
        ∑ u : Fin n → ZMod 10,
          MvPolynomial.C ((‖∑ x ∈ C, chi10 u (phi10 x)‖ ^ 2 : ℝ) : ℂ) * zMonom u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    push_cast
    field_simp [hneC]
  rw [hlhs, hswitch, hrhs]

private lemma zMonom_coeff_real_nonneg {n : ℕ} (u : Fin n → ZMod 10) (α : Fin 10 →₀ ℕ) :
    ((zMonom u).coeff α).im = 0 ∧ 0 ≤ ((zMonom u).coeff α).re := by
  have hprod :
      zMonom u =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (profile u)) (1 : ℂ) := by
    rw [zMonom_def]
    have hpow : ∀ k : Fin 10,
        (MvPolynomial.X k : MvPolynomial (Fin 10) ℂ) ^ profile u k =
          MvPolynomial.monomial (Finsupp.single k (profile u k)) (1 : ℂ) := by
      intro k
      rw [MvPolynomial.X_pow_eq_monomial]
    simp_rw [hpow]
    have hfin : ∀ s : Finset (Fin 10),
        (∏ k ∈ s, MvPolynomial.monomial (Finsupp.single k (profile u k)) (1 : ℂ)) =
          MvPolynomial.monomial (∑ k ∈ s, Finsupp.single k (profile u k)) (1 : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert a s has ih =>
        rw [Finset.prod_insert has, ih, MvPolynomial.monomial_mul_monomial, mul_one,
          Finset.sum_insert has]
    have hsupp :
        (∑ k : Fin 10, Finsupp.single k (profile u k)) =
          Finsupp.equivFunOnFinite.symm (profile u) := by
      ext j
      have hsum_j : ∀ s : Finset (Fin 10),
          (∑ k ∈ s, Finsupp.single k (profile u k)) j =
            ∑ k ∈ s, (Finsupp.single k (profile u k)) j := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finsupp.add_apply, ih, Finset.sum_insert has]
      rw [hsum_j Finset.univ]
      simp [Finsupp.single_apply]
    rw [hfin Finset.univ, hsupp]
  rw [hprod, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

/-- Theorem 13 (`ALD-Olgica.tex`, lines 1021–1030): every coefficient `b[m]` of
`∑ w[m] F_z(m)` is real and nonnegative. -/
theorem th_delsarte {n : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hC : C.Nonempty)
    (α : Fin 10 →₀ ℕ) :
    ((delsarteTransform C).coeff α).im = 0 ∧
      0 ≤ ((delsarteTransform C).coeff α).re := by
  rw [delsarteTransform_eq_sum_normSq hC, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul, Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero fun u _ ↦ ?_, Finset.sum_nonneg fun u _ ↦ ?_⟩
  · obtain ⟨him, _⟩ := zMonom_coeff_real_nonneg u α
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_mul,
      add_zero]
  · obtain ⟨_, hre⟩ := zMonom_coeff_real_nonneg u α
    have hcoef : 0 ≤ (1 / (C.card : ℝ)) * ‖∑ x ∈ C, chi10 u (phi10 x)‖ ^ 2 := by positivity
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hcoef hre

/-- Feasibility predicate for the Delsarte linear program (`ALD-Olgica.tex`, lines 1047–1057,
with the repaired off-diagonal guard `m 0 < n` from Claim 1(iv)). -/
def IsDelsarteLPFeasible (n lam d : ℕ) (w : (Fin 10 → ℕ) → ℝ) : Prop :=
  w (fun k ↦ if k = 0 then n else 0) = 1 ∧
  (∀ m, m 3 > 0 ∨ m 7 > 0 → w m = 0) ∧
  (∀ m, m 0 < n →
    (1 + lam) * (m 1 + m 4 + m 6 + m 9) + lam * (m 2 + m 8) + 2 * (1 + lam) * m 5 < d →
      w m = 0) ∧
  (∀ α : Fin 10 →₀ ℕ,
    ((∑ m ∈ profileSupport n,
        MvPolynomial.C (w m : ℂ) * delsarteSwitchPoly m).coeff α).im = 0 ∧
    0 ≤ ((∑ m ∈ profileSupport n,
        MvPolynomial.C (w m : ℂ) * delsarteSwitchPoly m).coeff α).re)

theorem isDelsarteLPFeasible_def (n lam d : ℕ) (w : (Fin 10 → ℕ) → ℝ) :
    IsDelsarteLPFeasible n lam d w ↔
      w (fun k ↦ if k = 0 then n else 0) = 1 ∧
      (∀ m, m 3 > 0 ∨ m 7 > 0 → w m = 0) ∧
      (∀ m, m 0 < n →
        (1 + lam) * (m 1 + m 4 + m 6 + m 9) + lam * (m 2 + m 8) + 2 * (1 + lam) * m 5 < d →
          w m = 0) ∧
      (∀ α : Fin 10 →₀ ℕ,
        ((∑ m ∈ profileSupport n,
            MvPolynomial.C (w m : ℂ) * delsarteSwitchPoly m).coeff α).im = 0 ∧
        0 ≤ ((∑ m ∈ profileSupport n,
            MvPolynomial.C (w m : ℂ) * delsarteSwitchPoly m).coeff α).re) := by rfl

theorem completeDistWeight_isDelsarteLPFeasible {n lam d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : C.Nonempty) (hcode : IsALDCode lam d C) :
    IsDelsarteLPFeasible n lam d (completeDistWeight C) := by
  refine ⟨claim_ii hC, fun m hm ↦ claim_iii C hm, fun m hm hlt ↦ ?_, fun α ↦ ?_⟩
  · exact claim_iv_repaired hcode hm hlt
  · simpa only [← delsarteTransform_def] using th_delsarte hC α

private lemma eval_one_delsarteSwitchPoly {n : ℕ} {m : Fin 10 → ℕ}
    (hm : m ∈ profileSupport n) :
    MvPolynomial.eval (fun _ : Fin 10 ↦ (1 : ℂ)) (delsarteSwitchPoly m) =
      if m = (fun k ↦ if k = 0 then n else 0) then (10 : ℂ) ^ n else 0 := by
  rw [delsarteSwitchPoly_def, map_prod]
  simp only [map_sum, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one]
  by_cases h0 : m = fun k ↦ if k = 0 then n else 0
  · subst h0
    simp only [↓reduceIte]
    have hprod :
        (∏ j : Fin 10,
          (∑ i : Fin 10, chi10Sym (i.val : ZMod 10) (j.val : ZMod 10)) ^
            (if j = 0 then n else 0)) =
        (∑ i : Fin 10, chi10Sym (i.val : ZMod 10) 0) ^ n := by
      refine Finset.prod_eq_single (0 : Fin 10) ?_ ?_
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin 10)) hmem
    rw [hprod]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · simp only [h0, ↓reduceIte]
    have hex : ∃ j : Fin 10, j ≠ 0 ∧ 0 < m j := by
      by_contra hnone
      push Not at hnone
      apply h0
      ext j
      by_cases hj : j = 0
      · subst hj
        have hsum := mem_profileSupport.mp hm
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 10), m k = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
          exact Nat.eq_zero_of_le_zero (hnone k hk0)
        have hsplit := Finset.add_sum_erase Finset.univ m (Finset.mem_univ (0 : Fin 10))
        rw [hrest, add_zero] at hsplit
        simp [hsplit, hsum]
      · simp only [hj, ↓reduceIte]
        exact Nat.eq_zero_of_le_zero (hnone j hj)
    obtain ⟨j, hj, hmj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hjZ : (j.val : ZMod 10) ≠ 0 := by
      intro hz
      apply hj
      apply Fin.ext
      have hz' : (j.val : ZMod 10).val = 0 := by rw [hz]; rfl
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt] at hz'
      exact hz'
    rw [chi10Sym_sum_eq_zero hjZ, zero_pow hmj.ne']

private lemma eval_e0_delsarteSwitchPoly (m : Fin 10 → ℕ) :
    MvPolynomial.eval (fun k : Fin 10 ↦ if k = 0 then (1 : ℂ) else 0)
      (delsarteSwitchPoly m) = 1 := by
  rw [delsarteSwitchPoly_def, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp only [map_sum, map_pow, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hsum :
      (∑ i : Fin 10, chi10Sym (i.val : ZMod 10) (j.val : ZMod 10) *
        (if i = 0 then (1 : ℂ) else 0)) = 1 := by
    rw [Finset.sum_eq_single (0 : Fin 10)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin 10)) hmem
  rw [hsum, one_pow]

/-- Every Delsarte-LP feasible weight vector has objective value bounded by `10^n`. -/
theorem delsarteLP_obj_le_ten_pow {n lam d : ℕ} {w : (Fin 10 → ℕ) → ℝ}
    (hw : IsDelsarteLPFeasible n lam d w) :
    ∑ m ∈ profileSupport n, w m ≤ (10 : ℝ) ^ n := by
  rcases hw with ⟨hw0, -, -, hpos⟩
  let P : MvPolynomial (Fin 10) ℂ :=
    ∑ m ∈ profileSupport n, MvPolynomial.C (w m : ℂ) * delsarteSwitchPoly m
  have heval0 :
      (MvPolynomial.eval (fun k : Fin 10 ↦ if k = 0 then (1 : ℂ) else 0) P).re =
        ∑ m ∈ profileSupport n, w m := by
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, eval_e0_delsarteSwitchPoly, mul_one,
      Complex.re_sum, Complex.ofReal_re]
  have heval1 :
      (MvPolynomial.eval (fun _ : Fin 10 ↦ (1 : ℂ)) P).re = (10 : ℝ) ^ n := by
    have hsum1 :
        MvPolynomial.eval (fun _ : Fin 10 ↦ (1 : ℂ)) P = (10 : ℂ) ^ n := by
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C]
      have hcongr :
          (∑ m ∈ profileSupport n,
            (w m : ℂ) * MvPolynomial.eval (fun _ ↦ (1 : ℂ)) (delsarteSwitchPoly m)) =
          ∑ m ∈ profileSupport n,
            (if m = (fun k ↦ if k = 0 then n else 0) then (w m : ℂ) * (10 : ℂ) ^ n else 0) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [eval_one_delsarteSwitchPoly hm]
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq']
      have hmem : (fun k : Fin 10 ↦ if k = 0 then n else 0) ∈ profileSupport n := by
        rw [← profile_zero (n := n)]
        exact profile_mem_profileSupport 0
      simp [hmem, hw0]
    rw [hsum1]
    norm_cast
  rw [← heval0, ← heval1]
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  simp only [Complex.re_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have hprod0 :
      (∏ i : Fin 10, (if i = 0 then (1 : ℂ) else 0) ^ α i) =
        if ∀ i : Fin 10, i ≠ 0 → α i = 0 then (1 : ℂ) else 0 := by
    split_ifs with h
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, h i hi]
    · push Not at h
      obtain ⟨i, hi, hαpos⟩ := h
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi, zero_pow hαpos]
  have hprod1 : (∏ i : Fin 10, (1 : ℂ) ^ α i) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ one_pow _
  rw [hprod0, hprod1, mul_one]
  obtain ⟨him, hre⟩ := hpos α
  split_ifs
  · simp
  · rw [mul_zero, Complex.zero_re]
    exact hre

/-- Delsarte LP upper bound (`ALD-Olgica.tex`, lines 1047–1057): for any nonempty
`(d, λ)`-code `C`, `completeDistWeight C` is LP-feasible with objective `|C|`, so `|C|` is
bounded above by the LP supremum. -/
theorem delsarte_lp_bound {n lam d : ℕ}
    {C : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))}
    (hC : C.Nonempty) (hcode : IsALDCode lam d C) :
    IsDelsarteLPFeasible n lam d (completeDistWeight C) ∧
      (C.card : ℝ) = ∑ m ∈ profileSupport n, completeDistWeight C m ∧
      (C.card : ℝ) ≤
        sSup { v : ℝ | ∃ w, IsDelsarteLPFeasible n lam d w ∧
          v = ∑ m ∈ profileSupport n, w m } := by
  have hfeas := completeDistWeight_isDelsarteLPFeasible hC hcode
  have hcard := (claim_i hC).1
  have hbdd :
      BddAbove { v : ℝ | ∃ w, IsDelsarteLPFeasible n lam d w ∧
        v = ∑ m ∈ profileSupport n, w m } := by
    refine ⟨(10 : ℝ) ^ n, ?_⟩
    rintro v ⟨w, hw, rfl⟩
    exact delsarteLP_obj_le_ten_pow hw
  refine ⟨hfeas, hcard, ?_⟩
  rw [hcard]
  exact le_csSup hbdd ⟨completeDistWeight C, hfeas, rfl⟩

/-- Corollary for `A_λ(n, d)`: `aldMaxSize lam n d` is bounded by the Delsarte LP supremum. -/
theorem aldMaxSize_le_delsarte_lp_bound (lam n d : ℕ) :
    (aldMaxSize lam n d : ℝ) ≤
      sSup { v : ℝ | ∃ w, IsDelsarteLPFeasible n lam d w ∧
        v = ∑ m ∈ profileSupport n, w m } := by
  obtain ⟨C, hcode, hcard⟩ := exists_isALDCode_card_eq_aldMaxSize lam n d
  have hpos : 1 ≤ C.card := hcard ▸ one_le_aldMaxSize lam n d
  have hC : C.Nonempty := Finset.card_pos.mp hpos
  rw [← hcard]
  exact (delsarte_lp_bound hC hcode).2.2

end DelsarteTheoremAndLP

end Papers.arxiv_1506_00740
