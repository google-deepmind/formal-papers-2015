/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kim Morrison, "A Formula for the
Jones-Wenzl Projections", arXiv:1503.00384 (v1), https://arxiv.org/abs/1503.00384. Original
paper copyright (c) 2015 the author(s), licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/
module

public import Papers.arxiv_1503_00384.JonesWenzl

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Reduction Formula and Explicit Formula for Jones-Wenzl Coefficients

This module formalizes Sections 4 and 5 of Kim Morrison's *A Formula for the Jones-Wenzl
Projections* (arXiv:1503.00384), together with the worked 5-strand example.

## Main results

* `Papers.arxiv_1503_00384.innermostCaps`: the finset of innermost cap positions in the folded-down
  diagram `D_hat` (`0 ≤ i ≤ n` with `D(i) = i + 1`).
* `Papers.arxiv_1503_00384.reduction_formula`: **Proposition 4.1, Eq. (4.1)**, expressing
  `coeff_{n+1}(D)` as `∑_{i ∈ innermostCaps D} ([i+1] / [n+1]) * coeff_n(removeCap D i)`.
* `Papers.arxiv_1503_00384.IsValidCapSeq`, `indexSet`, `kappa`, `tau`, `tauProd`: the index set
  `S` of cap-removal sequences and the shifted-position map `tau(s)_i = s_i - 2 * kappa(s)_i`
  (in 1-indexed notation).
* `Papers.arxiv_1503_00384.explicit_formula`: **Proposition 5.1**, proving
  `coeff_n(D) = (1 / [n]!) * ∑_{s ∈ S} [tau(s)]`.
* `Papers.arxiv_1503_00384.jwCoeff_exampleFiveEight`: the worked example of Sections 4 and 5.
-/

public section

namespace Papers.arxiv_1503_00384

open TauCeti

/-! ### Section 4: The reduction formula (Proposition 4.1) -/

section Section4

variable {R : Type*} [CommRing R]

/-- The set of 0-indexed positions `i ∈ {0, ..., n}` of innermost caps in the folded-down
diagram `D_hat` of `D : PlanarMatching ((n + 1) + (n + 1))`. -/
def innermostCaps {n : ℕ} (D : PlanarMatching ((n + 1) + (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) => (D.val.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1

/-- A position `i : Fin (n + 1)` belongs to `innermostCaps D` iff `D` pairs `i` with `i + 1`. -/
@[simp]
theorem mem_innermostCaps_iff {n : ℕ} {D : PlanarMatching ((n + 1) + (n + 1))}
    {i : Fin (n + 1)} :
    i ∈ innermostCaps D ↔ (D.val.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1 := by
  simp [innermostCaps]

/-- Every `(n + 1)`-strand diagram has at least one innermost cap in its folded-down form. -/
theorem innermostCaps_nonempty {n : ℕ} (D : PlanarMatching ((n + 1) + (n + 1))) :
    (innermostCaps D).Nonempty := by
  obtain ⟨i, hi⟩ := exists_innermostCap D
  exact ⟨i, mem_innermostCaps_iff.mpr hi⟩

/-- **Proposition 4.1 (Reduction formula, Eq. (4.1))**:
`coeff_{n+1}(D) = ∑_{i ∈ innermostCaps D} ([i + 1] / [n + 1]) * coeff_n(removeCap D i)`. -/
theorem reduction_formula (δ : R) (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 (n + 1), IsUnit (qInt R δ k))
    (D : PlanarMatching ((n + 1) + (n + 1))) :
    jwCoeff δ (n + 1) D =
      ∑ i ∈ innermostCaps D,
        qInt R δ (i.val + 1) * Ring.inverse (qInt R δ (n + 1)) * jwCoeff δ n (removeCap D i) := by
  rw [jwCoeff_def, further_simplified_recurrence δ n h, DiagramTL.coeff_smul]
  rw [DiagramTL.eq_sum_basis (jwDiagram δ n), map_sum, Finset.sum_mul]
  simp only [map_smul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    diagStrandIncl_basis_mul_singleRightCup, smul_smul]
  rw [DiagramTL.coeff_sum]
  simp only [DiagramTL.coeff_sum, DiagramTL.coeff_smul, DiagramTL.coeff_basis, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold innermostCaps
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (D.val.val ⟨i.val, by omega⟩ : ℕ) = i.val + 1
  · rw [Finset.sum_eq_single (removeCap D i)]
    · rw [insertCap_removeCap hi, jwCoeff_def]
      simp only [↓reduceIte, hi]
      ring
    · intro H _ hne
      have : insertCap H i ≠ D := fun heq => hne ((insertCap_eq_iff.mp heq).right)
      simp [this]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · have hzero : ∑ H : PlanarMatching (n + n),
        (if insertCap H i = D then qInt R δ (i.val + 1) * (jwDiagram δ n).coeff H else 0) = 0 :=
      Finset.sum_eq_zero fun H _ => by
        have : insertCap H i ≠ D := fun heq => hi (insertCap_eq_iff.mp heq).left
        simp [this]
    rw [hzero, mul_zero]; simp only [hi, ↓reduceIte]

end Section4

/-! ### Section 5: Index set `S`, shifted positions `tau`, and Proposition 5.1 -/

section Section5

/-- The index set `S` of Section 5, as a predicate on sequences `s = (s_1, …, s_n)` of points of
the capform of a diagram `D` on `n` strands. Such a sequence records an order in which the `n`
caps of the capform can be removed, each being innermost and having its left end in the left half
of the capform at the moment it is removed. Points are numbered from `0` here, so `s i` is the
paper's `s_{i+1} - 1`. -/
structure IsValidCapSeq {n : ℕ} (D : PlanarMatching (n + n)) (s : Fin n → Fin (n + n)) :
    Prop where
  /-- The `s_i` are all distinct. -/
  injective : Function.Injective s
  /-- `1 ≤ s_i ≤ n + i - 1`. -/
  val_lt (i : Fin n) : (s i : ℕ) < n + i
  /-- `s_i` is the position of the left end of a cap. -/
  lt_apply (i : Fin n) : s i < D.val.val (s i)
  /-- If `i < j` and `s_i < s_j` then the right end of the cap at `s_i` is also to the left of
  `s_j`: no cap is removed before the caps nested inside it. -/
  apply_lt (i j : Fin n) : i < j → s i < s j → D.val.val (s i) < s j

/-- The first cap removed by a valid sequence on `n + 1` strands has its left end among the first
`n + 1` points. -/
theorem IsValidCapSeq.head_lt {n : ℕ} {D : PlanarMatching ((n + 1) + (n + 1))}
    {s : Fin (n + 1) → Fin ((n + 1) + (n + 1))} (hs : IsValidCapSeq D s) : (s 0 : ℕ) < n + 1 := by
  simpa using hs.val_lt 0

/-- The finite index set `S(D)` of valid cap-removal sequences for `D`. -/
noncomputable def indexSet {n : ℕ} (D : PlanarMatching (n + n)) :
    Finset (Fin n → Fin (n + n)) := by
  classical
  exact Finset.univ.filter (IsValidCapSeq D)

/-- A sequence `s` belongs to `indexSet D` iff it satisfies `IsValidCapSeq D s`. -/
@[simp]
theorem mem_indexSet_iff {n : ℕ} {D : PlanarMatching (n + n)} {s : Fin n → Fin (n + n)} :
    s ∈ indexSet D ↔ IsValidCapSeq D s := by
  classical
  simp [indexSet]

/-- Number of earlier caps in `s` strictly to the left of `s i`:
`kappa s i = #{j < i | s j < s i}`. -/
def kappa {n : ℕ} (s : Fin n → Fin (n + n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j < i ∧ s j < s i).card

/-- Definitional formula for `kappa s i` as the cardinality of `{j < i | s j < s i}`. -/
theorem kappa_def {n : ℕ} (s : Fin n → Fin (n + n)) (i : Fin n) :
    kappa s i = (Finset.univ.filter fun j : Fin n => j < i ∧ s j < s i).card := by
  rw [kappa]

/-- The 1-indexed shifted position `tau(s)_i = (s i + 1) - 2 * kappa(s)_i` of the `i`-th cap at
the moment it is removed. -/
def tau {n : ℕ} (s : Fin n → Fin (n + n)) (i : Fin n) : ℕ :=
  (s i : ℕ) + 1 - 2 * kappa s i

/-- Definitional formula for `tau s i = (s i + 1) - 2 * kappa s i`. -/
theorem tau_def {n : ℕ} (s : Fin n → Fin (n + n)) (i : Fin n) :
    tau s i = (s i : ℕ) + 1 - 2 * kappa s i := by
  rw [tau]

/-- The quantum-integer product `[tau(s)] = ∏_{i} [tau(s)_i]`. -/
noncomputable def tauProd {R : Type*} [CommRing R] (δ : R) {n : ℕ} (s : Fin n → Fin (n + n)) : R :=
  ∏ i : Fin n, qInt R δ (tau s i)

/-- Definitional formula for `tauProd δ s = ∏ i, [tau s i]`. -/
theorem tauProd_def {R : Type*} [CommRing R] (δ : R) {n : ℕ} (s : Fin n → Fin (n + n)) :
    tauProd δ s = ∏ i : Fin n, qInt R δ (tau s i) := by
  rw [tauProd]

/-- Every left endpoint of a cap in `D` is hit by any valid sequence `s ∈ S(D)`. -/
theorem exists_eq_of_isValidCapSeq {n : ℕ} {D : PlanarMatching (n + n)}
    {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s)
    {x : Fin (n + n)} (hx : x < D.val.val x) :
    ∃ i : Fin n, s i = x := by
  -- Count `L = {x | x < D x}`. The bijection `D` swaps `L` with `Lᶜ`, so `L.card = n`.
  let L : Finset (Fin (n + n)) := Finset.univ.filter fun y => y < D.val.val y
  have hL_card : L.card = n := by
    let Rset : Finset (Fin (n + n)) := Finset.univ.filter fun y => D.val.val y < y
    have hdisj : Disjoint L Rset := by
      rw [Finset.disjoint_left]
      intro y hyL hyR
      simp only [L, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hyL hyR
      exact lt_asymm hyL hyR
    have hunion : L ∪ Rset = Finset.univ := by
      ext y
      simp only [L, Rset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy y (D.val.val y) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact absurd heq.symm (D.val.apply_ne y)
      · exact Or.inr hgt
    have heq_card : L.card = Rset.card := by
      refine Finset.card_bij (fun y _ => D.val.val y) ?_ ?_ ?_
      · intro y hy
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [D.val.apply_apply]; exact hy
      · intro y₁ _ y₂ _ h; exact D.val.val.injective h
      · intro y hy
        simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨D.val.val y, ?_, D.val.apply_apply y⟩
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [D.val.apply_apply]; exact hy
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, ← heq_card] at htot
    omega
  have hsub : Finset.univ.image s ⊆ L := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs.lt_apply i
  have hcard_img : (Finset.univ.image s).card = L.card := by
    rw [Finset.card_image_of_injective _ hs.injective, Finset.card_univ, Fintype.card_fin, hL_card]
  have himg_eq : Finset.univ.image s = L := Finset.eq_of_subset_of_card_le hsub hcard_img.ge
  have hx_mem : x ∈ Finset.univ.image s := by
    rw [himg_eq]
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx
  rcases Finset.mem_image.mp hx_mem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- The first entry `s 0` of a valid cap-removal sequence for `D` on `n + 1` strands is an
innermost cap in `{0, ..., n}`. -/
theorem head_mem_innermostCaps_of_isValidCapSeq {n : ℕ}
    {D : PlanarMatching ((n + 1) + (n + 1))}
    {s : Fin (n + 1) → Fin ((n + 1) + (n + 1))} (hs : IsValidCapSeq D s) :
    (⟨(s 0).val, hs.head_lt⟩ :
        Fin (n + 1)) ∈ innermostCaps D := by
  rw [mem_innermostCaps_iff]
  have hlt : (s 0).val < (D.val.val (s 0)).val := hs.lt_apply 0
  have hfin : (⟨(s 0).val, by have := (s 0).isLt; omega⟩ : Fin ((n + 1) + (n + 1))) = s 0 :=
    Fin.ext rfl
  rw [hfin]
  by_contra hne
  have h1 : (s 0).val + 1 < (D.val.val (s 0)).val := by omega
  let x : Fin ((n + 1) + (n + 1)) := ⟨(s 0).val + 1, by have := (D.val.val (s 0)).isLt; omega⟩
  have hmem := D.val_apply_mem_Ioo (a := s 0) (b := x) (by simp [Fin.lt_def, x])
    (by simp only [Fin.lt_def, x]; omega)
  have hne_x : x ≠ D.val.val x := (D.val.apply_ne x).symm
  rcases lt_or_gt_of_ne hne_x with hlt_x | hgt_x
  · obtain ⟨j, hj⟩ := exists_eq_of_isValidCapSeq hs hlt_x
    have hj_pos : (0 : Fin (n + 1)) < j := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · have := congrArg Fin.val hj; simp [x] at this
      · exact Fin.succ_pos k
    have hs_lt : s 0 < s j := by rw [hj]; simp [Fin.lt_def, x]
    have hcontra := hs.apply_lt 0 j hj_pos hs_lt
    rw [hj] at hcontra
    simp only [Fin.lt_def, x] at hcontra
    omega
  · have hlt_y : D.val.val x < D.val.val (D.val.val x) := by rw [D.val.apply_apply]; exact hgt_x
    obtain ⟨j, hj⟩ := exists_eq_of_isValidCapSeq hs hlt_y
    have hj_pos : (0 : Fin (n + 1)) < j := by
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · have := hmem.left; rw [← hj] at this; exact absurd this (lt_irrefl _)
      · exact Fin.succ_pos k
    have hs_lt : s 0 < s j := by rw [hj]; exact hmem.left
    have hcontra := hs.apply_lt 0 j hj_pos hs_lt
    rw [hj] at hcontra
    exact lt_asymm hcontra hmem.right

/-- Deleting the first cap `a = s 0` from a valid cap sequence `s` produces the tail sequence
on `n` strands, shifting indices `≥ a + 2` down by `2`. -/
def tailSeq {n : ℕ} (a : Fin (n + 1)) (s : Fin (n + 1) → Fin ((n + 1) + (n + 1))) :
    Fin n → Fin (n + n) :=
  fun k =>
    if h : (s k.succ).val < a.val then ⟨(s k.succ).val, by have := k.isLt; omega⟩
    else ⟨(s k.succ).val - 2, by have := (s k.succ).isLt; have := k.isLt; omega⟩

/-- Prepending an innermost cap `a` to a sequence `s'` on `n` strands, shifting indices `≥ a`
up by `2`. -/
def consSeq {n : ℕ} (a : Fin (n + 1)) (s' : Fin n → Fin (n + n)) :
    Fin (n + 1) → Fin ((n + 1) + (n + 1)) :=
  Fin.cons ⟨a.val, by omega⟩ fun k =>
    if (s' k).val < a.val then ⟨(s' k).val, by omega⟩
    else ⟨(s' k).val + 2, by have := (s' k).isLt; omega⟩

private theorem tailSeq_isValidCapSeq {n : ℕ} {D : PlanarMatching ((n + 1) + (n + 1))}
    {s : Fin (n + 1) → Fin ((n + 1) + (n + 1))} (hs : IsValidCapSeq D s) :
    let a : Fin (n + 1) :=
      ⟨(s 0).val, hs.head_lt⟩
    IsValidCapSeq (removeCap D a) (tailSeq a s) := by
  intro a
  have ha : (D.val.val ⟨a.val, by omega⟩ : ℕ) = a.val + 1 :=
    mem_innermostCaps_iff.mp (head_mem_innermostCaps_of_isValidCapSeq hs)
  have hDa_eq : D.val.val ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩ := Fin.ext ha
  have hDa1_eq : D.val.val ⟨a.val + 1, by omega⟩ = ⟨a.val, by omega⟩ := by
    have := congrArg D.val.val hDa_eq; rw [D.val.apply_apply] at this; exact this.symm
  have hs_ne : ∀ k : Fin n, (s k.succ).val ≠ a.val ∧ (s k.succ).val ≠ a.val + 1 := by
    intro k
    constructor
    · intro h
      have heq : s k.succ = s 0 := Fin.ext h
      exact (Fin.succ_ne_zero k) (hs.injective heq)
    · intro h
      have h1 : s k.succ = ⟨a.val + 1, by omega⟩ := Fin.ext h
      have hlt := hs.lt_apply k.succ
      rw [h1, hDa1_eq] at hlt
      simp only [Fin.lt_def] at hlt
      omega
  have hskip_val : ∀ k : Fin n,
      ((s k.succ).val =
        if (tailSeq a s k).val < a.val then (tailSeq a s k).val else (tailSeq a s k).val + 2) := by
    intro k
    have ⟨h1, h2⟩ := hs_ne k
    unfold tailSeq
    split_ifs <;> dsimp at * <;> omega
  have hD_rel : ∀ k : Fin n,
      (D.val.val (s k.succ) : ℕ) =
        if ((removeCap D a).val.val (tailSeq a s k) : ℕ) < a.val then
          ((removeCap D a).val.val (tailSeq a s k) : ℕ)
        else ((removeCap D a).val.val (tailSeq a s k) : ℕ) + 2 := by
    intro k
    have ⟨h1, h2⟩ := hs_ne k
    by_cases hlt : (s k.succ).val < a.val
    · have hval := insertCap_val_apply_lt (removeCap D a) a (x := s k.succ) hlt
      rw [insertCap_removeCap ha] at hval
      have htk : tailSeq a s k = ⟨(s k.succ).val, by omega⟩ := by
        unfold tailSeq; simp only [hlt, ↓reduceDIte]
      rw [htk]; exact hval
    · have hge : a.val + 2 ≤ (s k.succ).val := by omega
      have hval := insertCap_val_apply_ge (removeCap D a) a (x := s k.succ) hge
      rw [insertCap_removeCap ha] at hval
      have htk : tailSeq a s k = ⟨(s k.succ).val - 2, by have := (s k.succ).isLt; omega⟩ := by
        unfold tailSeq; simp only [hlt, ↓reduceDIte]
      rw [htk]; exact hval
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ h
    have hv := congrArg Fin.val h
    have hs1 := hskip_val k₁
    have hs2 := hskip_val k₂
    rw [hv] at hs1
    exact Fin.succ_injective _ (hs.injective (Fin.ext (by omega)))
  · intro k
    have hbd := hs.val_lt k.succ
    simp only [Fin.val_succ] at hbd
    have ha_lt := a.isLt
    unfold tailSeq
    split_ifs <;> dsimp <;> omega
  · intro k
    have hlt : (s k.succ).val < (D.val.val (s k.succ)).val := hs.lt_apply k.succ
    have hs1 := hskip_val k
    have hd1 := hD_rel k
    simp only [Fin.lt_def]
    split_ifs at hs1 hd1 <;> omega
  · intro k₁ k₂ hk hlt
    have hs1 := hskip_val k₁
    have hs2 := hskip_val k₂
    have hd1 := hD_rel k₁
    have hlt_s : s k₁.succ < s k₂.succ := by
      simp only [Fin.lt_def] at hlt ⊢
      split_ifs at hs1 hs2 <;> omega
    have hDlt : (D.val.val (s k₁.succ)).val < (s k₂.succ).val :=
      hs.apply_lt k₁.succ k₂.succ (Fin.succ_lt_succ_iff.mpr hk) hlt_s
    simp only [Fin.lt_def]
    split_ifs at hs2 hd1 <;> omega

private theorem consSeq_isValidCapSeq {n : ℕ} {D : PlanarMatching ((n + 1) + (n + 1))}
    {a : Fin (n + 1)} (ha : a ∈ innermostCaps D)
    {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq (removeCap D a) s') :
    IsValidCapSeq D (consSeq a s') := by
  have ha_val : (D.val.val ⟨a.val, by omega⟩ : ℕ) = a.val + 1 := mem_innermostCaps_iff.mp ha
  have hcons_succ : ∀ k : Fin n,
      (consSeq a s' k.succ).val = if (s' k).val < a.val then (s' k).val else (s' k).val + 2 := by
    intro k; unfold consSeq; simp only [Fin.cons_succ]; split_ifs <;> rfl
  have hD_cons : ∀ k : Fin n,
      (D.val.val (consSeq a s' k.succ) : ℕ) =
        if ((removeCap D a).val.val (s' k) : ℕ) < a.val then ((removeCap D a).val.val (s' k) : ℕ)
        else ((removeCap D a).val.val (s' k) : ℕ) + 2 := by
    intro k
    by_cases hlt : (s' k).val < a.val
    · have hcx : (consSeq a s' k.succ).val < a.val := by
        rw [hcons_succ]; simp only [hlt, ↓reduceIte]
      have hval := insertCap_val_apply_lt (removeCap D a) a (x := consSeq a s' k.succ) hcx
      rw [insertCap_removeCap ha_val] at hval
      have hidx : (⟨(consSeq a s' k.succ).val, by omega⟩ : Fin (n + n)) = s' k := by
        ext; dsimp; rw [hcons_succ]; simp only [hlt, ↓reduceIte]
      rw [hidx] at hval; exact hval
    · have hcx : a.val + 2 ≤ (consSeq a s' k.succ).val := by
        rw [hcons_succ]; simp only [hlt, ↓reduceIte]; omega
      have hval := insertCap_val_apply_ge (removeCap D a) a (x := consSeq a s' k.succ) hcx
      rw [insertCap_removeCap ha_val] at hval
      have hidx : (⟨(consSeq a s' k.succ).val - 2, by omega⟩ : Fin (n + n)) = s' k := by
        ext; dsimp; rw [hcons_succ]; simp only [hlt, ↓reduceIte]; omega
      rw [hidx] at hval; exact hval
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
      · rfl
      · have hv := congrArg Fin.val hij
        rw [hcons_succ k₂] at hv
        simp only [consSeq, Fin.cons_zero] at hv
        split_ifs at hv <;> omega
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
      · have hv := congrArg Fin.val hij
        rw [hcons_succ k₁] at hv
        simp only [consSeq, Fin.cons_zero] at hv
        split_ifs at hv <;> omega
      · have hv := congrArg Fin.val hij
        have h1 := hcons_succ k₁
        have h2 := hcons_succ k₂
        have heq : s' k₁ = s' k₂ := Fin.ext (by split_ifs at h1 h2 <;> omega)
        exact congrArg Fin.succ (hs'.injective heq)
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp only [consSeq, Fin.cons_zero, Fin.val_zero, add_zero]; exact a.isLt
    · have hbd := hs'.val_lt k
      have h1 := hcons_succ k
      have ha_lt := a.isLt
      simp only [Fin.val_succ]
      split_ifs at h1 <;> omega
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp only [consSeq, Fin.cons_zero, Fin.lt_def, ha_val]; omega
    · have hlt : (s' k).val < ((removeCap D a).val.val (s' k)).val := hs'.lt_apply k
      have h1 := hcons_succ k
      have hd := hD_cons k
      simp only [Fin.lt_def]
      split_ifs at h1 hd <;> omega
  · intro i j hij hlt
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k₁, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
      · exact absurd hij (lt_irrefl _)
      · simp only [Fin.lt_def] at hlt ⊢
        rw [hcons_succ k₂] at hlt ⊢
        simp only [consSeq, Fin.cons_zero, ha_val] at hlt ⊢
        split_ifs at hlt ⊢ <;> omega
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k₂, rfl⟩
      · exact absurd hij (Fin.not_lt_zero _)
      · have h1 := hcons_succ k₁
        have h2 := hcons_succ k₂
        have hd := hD_cons k₁
        have hlt' : s' k₁ < s' k₂ := by
          simp only [Fin.lt_def] at hlt ⊢
          split_ifs at h1 h2 <;> omega
        have hDlt := hs'.apply_lt k₁ k₂ (Fin.succ_lt_succ_iff.mp hij) hlt'
        simp only [Fin.lt_def] at hDlt ⊢
        split_ifs at h2 hd <;> omega

/-- Exact bijection decomposing valid cap-removal sequences on `n + 1` strands by their first
innermost cap `a ∈ innermostCaps D`. -/
def indexSetEquiv {n : ℕ} (D : PlanarMatching ((n + 1) + (n + 1))) :
    {s : Fin (n + 1) → Fin ((n + 1) + (n + 1)) // IsValidCapSeq D s} ≃
      Σ a : {a : Fin (n + 1) // a ∈ innermostCaps D},
        {s' : Fin n → Fin (n + n) // IsValidCapSeq (removeCap D a.val) s'} where
  toFun s :=
    ⟨⟨⟨(s.val 0).val, s.property.head_lt⟩,
        head_mem_innermostCaps_of_isValidCapSeq s.property⟩,
      ⟨tailSeq ⟨(s.val 0).val, s.property.head_lt⟩ s.val,
        tailSeq_isValidCapSeq s.property⟩⟩
  invFun p := ⟨consSeq p.fst.val p.snd.val,
    consSeq_isValidCapSeq p.fst.property p.snd.property⟩
  left_inv s := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [consSeq]
    · simp only [consSeq, Fin.cons_succ, tailSeq]
      have ha : (D.val.val ⟨(s.val 0).val,
        by have := (s.val 0).isLt; omega⟩ : ℕ) = (s.val 0).val + 1 :=
        mem_innermostCaps_iff.mp (head_mem_innermostCaps_of_isValidCapSeq s.property)
      have hne1 : (s.val k.succ).val ≠ (s.val 0).val := fun h =>
        Fin.succ_ne_zero k (s.property.injective (Fin.ext h))
      have hne2 : (s.val k.succ).val ≠ (s.val 0).val + 1 := fun h => by
        have h1 : D.val.val (s.val 0) = ⟨(s.val 0).val + 1, by have := (s.val 0).isLt; omega⟩ := by
          ext; exact ha
        have h2 := congrArg D.val.val h1
        rw [D.val.apply_apply] at h2
        have hsk : s.val k.succ = ⟨(s.val 0).val + 1, by have := (s.val 0).isLt; omega⟩ := Fin.ext h
        have hlt := s.property.lt_apply k.succ
        rw [hsk, ← h2] at hlt
        simp only [Fin.lt_def] at hlt
        omega
      split_ifs <;> dsimp at * <;> omega
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨s', hs'⟩⟩
    refine Sigma.ext (Subtype.ext (Fin.ext (by simp [consSeq]))) ?_
    refine heq_of_eq (Subtype.ext (funext fun k => Fin.ext ?_))
    simp only [tailSeq, consSeq, Fin.cons_zero, Fin.cons_succ]
    by_cases hlt : (s' k).val < a.val
    · simp [hlt]
    · have hge : ¬ (s' k).val + 2 < a.val := by omega
      simp [hlt, hge]

/-- No cap is removed before the first entry `0`, so `kappa (consSeq a s') 0 = 0`. -/
theorem kappa_consSeq_zero {n : ℕ} (a : Fin (n + 1)) (s' : Fin n → Fin (n + n)) :
    kappa (consSeq a s') 0 = 0 := by
  simp [kappa]

/-- Prepending `a` increments `kappa` at position `k + 1` by `1` iff `a ≤ s' k`. -/
theorem kappa_consSeq_succ {n : ℕ} (a : Fin (n + 1)) (s' : Fin n → Fin (n + n)) (k : Fin n) :
    kappa (consSeq a s') k.succ = kappa s' k + if a.val ≤ (s' k).val then 1 else 0 := by
  unfold kappa
  have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
        j < k.succ ∧ consSeq a s' j < consSeq a s' k.succ) =
      (if a.val ≤ (s' k).val then {(0 : Fin (n + 1))} else ∅) ∪
        (Finset.univ.filter fun l : Fin n => l < k ∧ s' l < s' k).map
          ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.succ_pos, true_and, Fin.succ_ne_zero]
      unfold consSeq
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.lt_def]
      split_ifs <;> simp <;> omega
    · constructor
      · intro ⟨hlt1, hlt2⟩
        right
        refine ⟨l, ⟨Fin.succ_lt_succ_iff.mp hlt1, ?_⟩, rfl⟩
        unfold consSeq at hlt2
        simp only [Fin.cons_succ, Fin.lt_def] at hlt2 ⊢
        split_ifs at hlt2 <;> dsimp at hlt2 <;> omega
      · rintro (h0 | ⟨l', ⟨hlt1, hlt2⟩, heq⟩)
        · split_ifs at h0
          · simp at h0
          · simp at h0
        · have hl : l' = l := Fin.succ_injective n heq
          subst hl
          refine ⟨Fin.succ_lt_succ_iff.mpr hlt1, ?_⟩
          unfold consSeq
          simp only [Fin.cons_succ, Fin.lt_def] at hlt2 ⊢
          split_ifs <;> dsimp <;> omega
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map, add_comm]
  · congr 1; split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_map.mp hy with ⟨l, _, rfl⟩
    split_ifs at hx <;> simp at hx

/-- The shifted position of the first cap prepended by `consSeq a s'` is `a + 1`. -/
theorem tau_consSeq_zero {n : ℕ} (a : Fin (n + 1)) (s' : Fin n → Fin (n + n)) :
    tau (consSeq a s') 0 = a.val + 1 := by
  rw [tau, kappa_consSeq_zero]
  simp [consSeq]

/-- Shifted positions of subsequent caps are unchanged by prepending an innermost cap `a`. -/
theorem tau_consSeq_succ {n : ℕ} (a : Fin (n + 1)) (s' : Fin n → Fin (n + n)) (k : Fin n) :
    tau (consSeq a s') k.succ = tau s' k := by
  unfold tau
  rw [kappa_consSeq_succ]
  unfold consSeq
  simp only [Fin.cons_succ]
  split_ifs <;> dsimp <;> omega

/-- Prepending `a` multiplies `[tau(s')]` by `[a + 1]`. -/
theorem tauProd_consSeq {R : Type*} [CommRing R] (δ : R) {n : ℕ}
    (a : Fin (n + 1)) (s' : Fin n → Fin (n + n)) :
    tauProd δ (consSeq a s') = qInt R δ (a.val + 1) * tauProd δ s' := by
  unfold tauProd
  rw [Fin.prod_univ_succ, tau_consSeq_zero]
  congr 1
  refine Finset.prod_congr rfl fun k _ => by rw [tau_consSeq_succ]

/-- For every valid sequence `s ∈ S(D)`, `2 * kappa s i ≤ (s i).1`, so `tau s i ≥ 1` and the
natural subtraction `(s i).1 + 1 - 2 * kappa s i` never underflows. -/
theorem two_mul_kappa_le_of_isValidCapSeq :
    ∀ {n : ℕ} {D : PlanarMatching (n + n)} {s : Fin n → Fin (n + n)},
      IsValidCapSeq D s → ∀ i : Fin n, 2 * kappa s i ≤ (s i).val
  | 0, _, _, _, i => i.elim0
  | n + 1, D, s, hs, i => by
    have hbij := (indexSetEquiv D).left_inv ⟨s, hs⟩
    set p := indexSetEquiv D ⟨s, hs⟩
    have hs_eq : s = consSeq p.fst.val p.snd.val := (congrArg Subtype.val hbij).symm
    rw [hs_eq]
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [kappa_consSeq_zero]; omega
    · rw [kappa_consSeq_succ]
      have ih := two_mul_kappa_le_of_isValidCapSeq p.snd.property k
      unfold consSeq
      simp only [Fin.cons_succ]
      split_ifs <;> dsimp <;> omega

/-- **Proposition 5.1 (Explicit formula, `prop:formula`)**:
For any diagram `D` on `n` strands,
`coeff_n(D) = (1 / [n]!) * ∑_{s ∈ S(D)} [tau(s)]`. -/
theorem explicit_formula {R : Type*} [CommRing R] (δ : R) :
    ∀ (n : ℕ), (∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k)) →
      ∀ (D : PlanarMatching (n + n)),
        jwCoeff δ n D =
          Ring.inverse (qFactorial R δ n) * ∑ s ∈ indexSet D, tauProd δ s
  | 0, _, D => by
    have hD : D = PlanarMatching.nested 0 := PlanarMatching.ext fun i => i.elim0
    subst hD
    rw [jwCoeff_id, qFactorial_zero, Ring.inverse_one, one_mul]
    have hcard : indexSet (PlanarMatching.nested 0) = {Fin.elim0} := by
      ext s
      simp only [mem_indexSet_iff, Finset.mem_singleton]
      constructor
      · intro _; exact funext fun i => i.elim0
      · rintro rfl; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    rw [hcard, Finset.sum_singleton]
    simp [tauProd]
  | n + 1, h, D => by
    have hn : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k) :=
      fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
    rw [reduction_formula δ n h D]
    have hsum_eq :
        ∑ s ∈ indexSet D, tauProd δ s =
          ∑ a ∈ innermostCaps D, qInt R δ (a.val + 1) *
            ∑ s' ∈ indexSet (removeCap D a), tauProd δ s' := by
      classical
      rw [← Finset.sum_coe_sort (indexSet D)]
      have h1 : ∑ s : {s // s ∈ indexSet D}, tauProd δ s.val =
          ∑ s : {s // IsValidCapSeq D s}, tauProd δ s.val :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => mem_indexSet_iff) _ _ (fun _ => rfl)
      rw [h1, ← Fintype.sum_equiv (indexSetEquiv D).symm _ _ (fun _ => rfl),
        Fintype.sum_sigma]
      have h2 : ∀ a : {a : Fin (n + 1) // a ∈ innermostCaps D},
          ∑ s' : {s' // IsValidCapSeq (removeCap D a.val) s'}, tauProd δ (consSeq a.val s'.val) =
            qInt R δ (a.val.val + 1) * ∑ s' ∈ indexSet (removeCap D a.val), tauProd δ s' := by
        intro a
        simp_rw [tauProd_consSeq, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_coe_sort (indexSet (removeCap D a.val))]
        exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => mem_indexSet_iff.symm) _ _
          (fun _ => rfl)
      simp_rw [indexSetEquiv, Equiv.coe_fn_symm_mk]
      simp_rw [h2]
      exact Finset.sum_coe_sort (innermostCaps D)
        (fun a => qInt R δ (a.val + 1) * ∑ s' ∈ indexSet (removeCap D a), tauProd δ s')
    rw [hsum_eq, inverse_qFactorial_succ δ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [explicit_formula δ n hn (removeCap D a)]
    ring

end Section5

/-! ### The worked example of Sections 4 and 5 -/

section Examples

variable {R : Type*} [CommRing R]

/-- Helper constructing a `PlanarMatching k` from a decidable involution `f : Fin k → Fin k`
satisfying `f (f i) = i`, `f i ≠ i`, and the noncrossing condition `a < b < f a → ¬ f a < f b`. -/
private def mkPlanarMatching {k : ℕ} (f : Fin k → Fin k)
    (hinv : Function.Involutive f) (hne : ∀ i, f i ≠ i)
    (hnc : ∀ a b : Fin k, a < b → b < f a → ¬ f a < f b) :
    PlanarMatching k :=
  ⟨PerfectMatching.ofInvolutive hinv hne,
    Equiv.Perm.isNoncrossingMatching_iff.mpr fun a b hab hbf => by
      simpa [PerfectMatching.ofInvolutive_apply] using
        hnc a b hab (by simpa [PerfectMatching.ofInvolutive_apply] using hbf)⟩

/-- Evaluation of a planar matching constructed via `mkPlanarMatching`. -/
private theorem mkPlanarMatching_apply {k : ℕ} (f : Fin k → Fin k)
    (hinv : Function.Involutive f) (hne : ∀ i, f i ≠ i)
    (hnc : ∀ a b : Fin k, a < b → b < f a → ¬ f a < f b) (i : Fin k) :
    (mkPlanarMatching f hinv hne hnc).val.val i = f i :=
  PerfectMatching.ofInvolutive_apply hinv hne i

/-- The 5-strand diagram of the worked example in Sections 4 and 5, whose capform has
1-indexed arcs `(1,10), (2,3), (4,9), (5,6), (7,8)`
(0-indexed `(0,9), (1,2), (3,8), (4,5), (6,7)`). -/
def exampleFiveEight : PlanarMatching (5 + 5) :=
  mkPlanarMatching (k := 5 + 5) (fun i => ![9, 2, 1, 8, 5, 4, 7, 6, 3, 0] i)
    (by intro i; fin_cases i <;> rfl) (by decide) (by decide)

/-- Coordinate evaluation of the 5-strand worked example `exampleFiveEight`. -/
theorem exampleFiveEight_apply (x : Fin (5 + 5)) :
    (exampleFiveEight.val.val x : ℕ) =
      ((![9, 2, 1, 8, 5, 4, 7, 6, 3, 0] : Fin (5 + 5) → Fin (5 + 5)) x : ℕ) :=
  congrArg Fin.val (mkPlanarMatching_apply (k := 5 + 5)
    (fun i => ![9, 2, 1, 8, 5, 4, 7, 6, 3, 0] i) _ _ _ x)

/-- The innermost caps of `exampleFiveEight` in `{0, ..., 4}` are `{1, 4}` (1-indexed `{2, 5}`). -/
theorem innermostCaps_exampleFiveEight :
    innermostCaps exampleFiveEight = {1, 4} := by
  ext i
  rw [mem_innermostCaps_iff]
  have hev : (exampleFiveEight.val.val ⟨i.val, by omega⟩ : ℕ) =
      ((![9, 2, 1, 8, 5, 4, 7, 6, 3, 0] : Fin (5 + 5) → Fin (5 + 5)) ⟨i.val, by omega⟩ : ℕ) :=
    exampleFiveEight_apply ⟨i.val, by omega⟩
  rw [hev]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases i <;> decide

/-- **Worked example of Sections 4 and 5**: the coefficient of `exampleFiveEight` in `f^(5)` is
`([2][3] + [5][2]) / ([5][4])`. -/
theorem jwCoeff_exampleFiveEight (δ : R)
    (h : ∀ k ∈ Finset.Icc 1 5, IsUnit (qInt R δ k)) :
    jwCoeff δ 5 exampleFiveEight =
      (qInt R δ 2 * qInt R δ 3 + qInt R δ 5 * qInt R δ 2) *
        Ring.inverse (qInt R δ 5 * qInt R δ 4) := by
  have h4 : ∀ k ∈ Finset.Icc 1 4, IsUnit (qInt R δ k) :=
    fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  -- Define the two 4-strand intermediate diagrams directly via `insertCap`.
  let D4a : PlanarMatching (4 + 4) := insertCap (PlanarMatching.nested 3) 2
  let D4b : PlanarMatching (4 + 4) := insertCap (PlanarMatching.nested 3) 1
  have hev : ∀ x : Fin ((4 + 1) + (4 + 1)),
      (exampleFiveEight.val.val x : ℕ) =
        ((![9, 2, 1, 8, 5, 4, 7, 6, 3, 0] : Fin (5 + 5) → Fin (5 + 5)) x : ℕ) :=
    fun x => exampleFiveEight_apply x
  have hD4 (a : Fin 4) (y : Fin (4 + 4)) := coe_insertCap_val_apply (PlanarMatching.nested 3) a y
  have h5a : insertCap D4a 1 = exampleFiveEight := by
    refine PlanarMatching.ext fun x => Fin.ext ?_
    rw [hev, coe_insertCap_val_apply]
    fin_cases x <;> simp [D4a, hD4]
  have h5b : insertCap D4b 4 = exampleFiveEight := by
    refine PlanarMatching.ext fun x => Fin.ext ?_
    rw [hev, coe_insertCap_val_apply]
    fin_cases x <;> simp [D4b, hD4]
  have hrem1 : removeCap exampleFiveEight 1 = D4a := by
    rw [← h5a, removeCap_insertCap]
  have hrem4 : removeCap exampleFiveEight 4 = D4b := by
    rw [← h5b, removeCap_insertCap]
  have hc4a : jwCoeff δ 4 D4a = qInt R δ 3 * Ring.inverse (qInt R δ 4) := by
    have : D4a = singleRightCup 4 2 := (singleRightCup_eq_insertCap_nested 3 2).symm
    rw [this]
    simpa using jwCoeff_singleRightCup δ 3 h4 2
  have hc4b : jwCoeff δ 4 D4b = qInt R δ 2 * Ring.inverse (qInt R δ 4) := by
    have : D4b = singleRightCup 4 1 := (singleRightCup_eq_insertCap_nested 3 1).symm
    rw [this]
    simpa using jwCoeff_singleRightCup δ 3 h4 1
  rw [reduction_formula δ 4 h exampleFiveEight, innermostCaps_exampleFiveEight,
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 4), hrem1, hrem4, hc4a, hc4b,
    Ring.mul_inverse_rev (qInt R δ 5) (qInt R δ 4)]
  have h1v : ((1 : Fin 5) : ℕ) = 1 := rfl
  have h4v : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [h1v, h4v]
  ring

end Examples

end Papers.arxiv_1503_00384
