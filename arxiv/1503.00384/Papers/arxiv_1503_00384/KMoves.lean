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

public import Papers.arxiv_1503_00384.ExplicitFormula

import Mathlib.Tactic.Ring

/-!
# Section 6: `k`-Move Invariance of Jones-Wenzl Coefficients

This module formalizes Section 6 of Kim Morrison's *A Formula for the Jones-Wenzl Projections*
(arXiv:1503.00384):

* `Papers.arxiv_1503_00384.IsKMove`: a `k`-move transforming `k` nested caps on
  `{a, ..., a + 2k - 1}` (0-indexed) with centre strictly in the left half (`a + k < n`) into a
  single cap `(a, a + 1)` followed by `k - 1` nested caps on `{a + 2, ..., a + 2k - 1}`, leaving
  the rest of the diagram unchanged.
* `Papers.arxiv_1503_00384.kMoveSeq`: the map `(s, i) ↦ s^(i)` sending each sequence `s ∈ S(D)`
  and choice `i : Fin k` to a sequence in `S(D')`.
* `Papers.arxiv_1503_00384.indexSetKMoveEquiv`: **Lemma 6.2**, establishing the bijection
  `S(D) × Fin k ≃ S(D')` and the resulting coefficient sum formula.
* `Papers.arxiv_1503_00384.partial_sum_eq`: **Eq. (6.1)**, proved by downward induction using
  Lemma 1.1 (`qInt_lemma`).
* `Papers.arxiv_1503_00384.kMove_formula`: **Proposition 6.1**, proving
  `[k] * coeff_n(D) = coeff_n(D')`.
* `Papers.arxiv_1503_00384.kMove_reflect_formula`: the reflected corollary for `k`-moves acting on
  the right half of a capform (used in Section 8).
-/

public section

namespace Papers.arxiv_1503_00384

open TauCeti

/-! ### Definition of a `k`-move and the sequence map `s ↦ s^(i)` -/

section Definition

/-- `IsKMove D D' a k` holds when `D'` is obtained from `D` (on `n` strands) by a `k`-move at
0-indexed starting position `a`:
* `1 ≤ k` and `a + k < n` (the centre of the `k` nested caps lies strictly in the left half of
  the capform);
* on `{a, ..., a + 2k - 1}`, `D` consists of `k` nested caps `(a + r, a + 2k - 1 - r)`;
* on `{a, ..., a + 2k - 1}`, `D'` consists of a single cap `(a, a + 1)` to the left of `k - 1`
  nested caps `(a + 2 + r, a + 2k - 1 - r)`;
* outside `{a, ..., a + 2k - 1}`, `D'` agrees identically with `D`. -/
structure IsKMove {n : ℕ} (D D' : PlanarMatching (n + n)) (a k : ℕ) : Prop where
  /-- The number of nested caps involved in the `k`-move is at least `1`. -/
  hk : 1 ≤ k
  /-- The centre of the `k` nested caps lies strictly in the left half of the capform. -/
  hcentre : a + k < n
  /-- On `{a, ..., a + 2k - 1}`, `D` pairs `a + r` with `a + 2k - 1 - r` as `k` nested caps. -/
  hD_block : ∀ x : Fin (n + n), a ≤ x.val → x.val < a + 2 * k →
    (D.val.val x : ℕ) = a + (a + 2 * k - 1) - x.val
  /-- In `D'`, position `a` is paired with `a + 1`. -/
  hD'_cap : (D'.val.val ⟨a, by omega⟩ : ℕ) = a + 1
  /-- In `D'`, position `a + 1` is paired back with `a`. -/
  hD'_cap_symm : (D'.val.val ⟨a + 1, by omega⟩ : ℕ) = a
  /-- On `{a + 2, ..., a + 2k - 1}`, `D'` consists of `k - 1` nested caps. -/
  hD'_nested : ∀ x : Fin (n + n), a + 2 ≤ x.val → x.val < a + 2 * k →
    (D'.val.val x : ℕ) = (a + 2) + (a + 2 * k - 1) - x.val
  /-- Outside `{a, ..., a + 2k - 1}`, `D'` agrees pointwise with `D`. -/
  houtside : ∀ x : Fin (n + n), x.val < a ∨ a + 2 * k ≤ x.val → D'.val.val x = D.val.val x

/-- Pointwise coordinate transformation `phi a k i` mapping the `k` left endpoints
`{a, ..., a + k - 1}` of `D` onto `{a} ∪ {a + 2, ..., a + k}` of `D'`, inserting `a` at the
`i`-th position (counting from the innermost cap `a + k - 1` outward), and fixing all points
outside `{a, ..., a + k - 1}`. -/
def kMoveCoord {n : ℕ} (a k : ℕ) (hcentre : a + k < n) (i : Fin k)
    (x : Fin (n + n)) : Fin (n + n) :=
  if h : a ≤ x.val ∧ x.val < a + k then
    let r := a + k - 1 - x.val
    if r < i.val then ⟨x.val + 1, by omega⟩
    else if r = i.val then ⟨a, by omega⟩
    else ⟨x.val + 2, by omega⟩
  else x

/-- The sequence `s^(i)` associated to `s : Fin n → Fin (n + n)` and `i : Fin k` in Section 6. -/
def kMoveSeq {n : ℕ} (a k : ℕ) (hcentre : a + k < n) (s : Fin n → Fin (n + n)) (i : Fin k) :
    Fin n → Fin (n + n) :=
  fun t => kMoveCoord a k hcentre i (s t)

/-- Inverse coordinate transformation mapping `{a} ∪ {a + 2, ..., a + k}` back to
`{a, ..., a + k - 1}` given the insertion index `i : Fin k`. -/
def invKMoveCoord {n : ℕ} (a k : ℕ) (hcentre : a + k < n) (i : Fin k)
    (y : Fin (n + n)) : Fin (n + n) :=
  if y.val = a then ⟨a + k - 1 - i.val, by omega⟩
  else if a + 2 ≤ y.val ∧ y.val ≤ a + k - i.val then ⟨y.val - 2, by omega⟩
  else if a + k + 1 - i.val ≤ y.val ∧ y.val ≤ a + k then ⟨y.val - 1, by omega⟩
  else y

private theorem kMoveCoord_outside {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {x : Fin (n + n)} (hx : x.val < a ∨ a + k ≤ x.val) :
    kMoveCoord a k hcentre i x = x := by
  unfold kMoveCoord
  have hnot : ¬ (a ≤ x.val ∧ x.val < a + k) := by omega
  simp only [hnot, ↓reduceDIte]

private theorem kMoveCoord_marked_lt {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {x : Fin (n + n)} (hx1 : a ≤ x.val) (hx2 : x.val < a + k) (hr : a + k - 1 - x.val < i.val) :
    (kMoveCoord a k hcentre i x : ℕ) = x.val + 1 := by
  unfold kMoveCoord
  have hcond : a ≤ x.val ∧ x.val < a + k := ⟨hx1, hx2⟩
  simp only [hcond, and_self, ↓reduceDIte, hr, ↓reduceIte]

private theorem kMoveCoord_marked_eq {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {x : Fin (n + n)} (hx : x.val = a + k - 1 - i.val) :
    (kMoveCoord a k hcentre i x : ℕ) = a := by
  have hi := i.isLt
  unfold kMoveCoord
  have hcond : a ≤ x.val ∧ x.val < a + k := by omega
  have hr2 : a + k - 1 - x.val = i.val := by omega
  simp only [hcond, and_self, ↓reduceDIte, hr2, lt_irrefl, ↓reduceIte]

private theorem kMoveCoord_marked_gt {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {x : Fin (n + n)} (hx1 : a ≤ x.val) (hx2 : x.val < a + k) (hr : i.val < a + k - 1 - x.val) :
    (kMoveCoord a k hcentre i x : ℕ) = x.val + 2 := by
  unfold kMoveCoord
  have hcond : a ≤ x.val ∧ x.val < a + k := ⟨hx1, hx2⟩
  have hr1 : ¬ (a + k - 1 - x.val < i.val) := by omega
  have hr2 : a + k - 1 - x.val ≠ i.val := by omega
  simp only [hcond, and_self, ↓reduceDIte, hr1, hr2, ↓reduceIte]

private theorem kMoveCoord_marked_mem {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {x : Fin (n + n)} (hx : a ≤ x.val ∧ x.val < a + k) :
    (kMoveCoord a k hcentre i x).val = a ∨
      (a + 2 ≤ (kMoveCoord a k hcentre i x).val ∧ (kMoveCoord a k hcentre i x).val ≤ a + k) := by
  have hi := i.isLt
  rcases lt_trichotomy (a + k - 1 - x.val) i.val with hlt | heq | hgt
  · right; rw [kMoveCoord_marked_lt hcentre i hx.left hx.right hlt]; omega
  · left; rw [kMoveCoord_marked_eq hcentre i (by omega)]
  · right; rw [kMoveCoord_marked_gt hcentre i hx.left hx.right hgt]; omega

private theorem kMoveSeq_marked_mem {n : ℕ} {a k : ℕ} (hcentre : a + k < n)
    (s : Fin n → Fin (n + n)) (i : Fin k) {t : Fin n} (ht : a ≤ (s t).val ∧ (s t).val < a + k) :
    (kMoveSeq a k hcentre s i t).val = a ∨
      (a + 2 ≤ (kMoveSeq a k hcentre s i t).val ∧ (kMoveSeq a k hcentre s i t).val ≤ a + k) :=
  kMoveCoord_marked_mem hcentre i ht

private theorem invKMoveCoord_outside {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {y : Fin (n + n)} (hy : y.val < a ∨ a + 2 * k ≤ y.val) :
    invKMoveCoord a k hcentre i y = y := by
  have hi := i.isLt
  ext; unfold invKMoveCoord; split_ifs <;> omega

private theorem invKMoveCoord_marked_mem {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {y : Fin (n + n)} (hy : y.val = a ∨ (a + 2 ≤ y.val ∧ y.val ≤ a + k)) :
    a ≤ (invKMoveCoord a k hcentre i y).val ∧ (invKMoveCoord a k hcentre i y).val < a + k := by
  have hi := i.isLt
  unfold invKMoveCoord; split_ifs <;> (try dsimp only) <;> omega

private theorem invKMoveCoord_kMoveCoord {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {x : Fin (n + n)} (hx : x.val < a + k ∨ a + 2 * k ≤ x.val) :
    invKMoveCoord a k hcentre i (kMoveCoord a k hcentre i x) = x := by
  have hi := i.isLt
  ext
  by_cases hm : a ≤ x.val ∧ x.val < a + k
  · rcases lt_trichotomy (a + k - 1 - x.val) i.val with hlt | heq | hgt
    · have hk := kMoveCoord_marked_lt hcentre i hm.left hm.right hlt
      unfold invKMoveCoord; simp only [hk]
      split_ifs <;> (try dsimp only) <;> omega
    · have hk := kMoveCoord_marked_eq hcentre i (by omega : x.val = a + k - 1 - i.val)
      unfold invKMoveCoord; simp only [hk, ↓reduceIte]
      omega
    · have hk := kMoveCoord_marked_gt hcentre i hm.left hm.right hgt
      unfold invKMoveCoord; simp only [hk]
      split_ifs <;> (try dsimp only) <;> omega
  · rw [kMoveCoord_outside hcentre i (by omega), invKMoveCoord_outside hcentre i (by omega)]

private theorem kMoveCoord_invKMoveCoord {n : ℕ} {a k : ℕ} (hcentre : a + k < n) (i : Fin k)
    {y : Fin (n + n)} (hy : y.val ≤ a ∨ (a + 2 ≤ y.val ∧ y.val ≤ a + k) ∨ a + 2 * k ≤ y.val) :
    kMoveCoord a k hcentre i (invKMoveCoord a k hcentre i y) = y := by
  have hi := i.isLt
  ext
  unfold invKMoveCoord
  by_cases h1 : y.val = a
  · simp only [h1, ↓reduceIte]
    rw [kMoveCoord_marked_eq hcentre i rfl]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a + 2 ≤ y.val ∧ y.val ≤ a + k - i.val
    · simp only [h2, and_self, ↓reduceIte]
      rw [kMoveCoord_marked_gt hcentre i (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      dsimp; omega
    · simp only [h2, ↓reduceIte]
      by_cases h3 : a + k + 1 - i.val ≤ y.val ∧ y.val ≤ a + k
      · simp only [h3, and_self, ↓reduceIte]
        rw [kMoveCoord_marked_lt hcentre i (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        dsimp; omega
      · simp only [h3, ↓reduceIte]
        rw [kMoveCoord_outside hcentre i (by omega)]

end Definition

/-! ### Lemma 6.2: Bijection `S(D) × Fin k ≃ S(D')` -/

section Bijection

/-- Any left endpoint of `D` under `IsKMove D D' a k` lies outside `[a + k, a + 2k - 1]`. -/
private theorem left_endpoint_outside_right_half_D {n a k : ℕ}
    {D D' : PlanarMatching (n + n)} (hm : IsKMove D D' a k)
    {x : Fin (n + n)} (hx : x < D.val.val x) :
    x.val < a + k ∨ a + 2 * k ≤ x.val := by
  by_contra h
  have hd := hm.hD_block x (by omega) (by omega)
  simp only [Fin.lt_def] at hx
  omega

/-- Any left endpoint of `D'` under `IsKMove D D' a k` lies in
`{0..a} ∪ {a+2..a+k} ∪ {a+2k..2n-1}`. -/
private theorem left_endpoint_regions_D' {n a k : ℕ}
    {D D' : PlanarMatching (n + n)} (hm : IsKMove D D' a k)
    {y : Fin (n + n)} (hy : y < D'.val.val y) :
    y.val ≤ a ∨ (a + 2 ≤ y.val ∧ y.val ≤ a + k) ∨ a + 2 * k ≤ y.val := by
  by_contra h
  simp only [Fin.lt_def] at hy
  by_cases h1 : y.val = a + 1
  · have hy_eq : y = ⟨a + 1, by have := hm.hcentre; omega⟩ := Fin.ext h1
    rw [hy_eq, hm.hD'_cap_symm] at hy
    omega
  · have hd := hm.hD'_nested y (by have := hm.hk; omega) (by omega)
    omega

/-- Any point outside `{a, ..., a + 2k - 1}` is also mapped by `D` outside
`{a, ..., a + 2k - 1}`. -/
private theorem apply_outside_of_outside_D {n a k : ℕ}
    {D D' : PlanarMatching (n + n)} (hm : IsKMove D D' a k)
    {x : Fin (n + n)} (hx : x.val < a ∨ a + 2 * k ≤ x.val) :
    (D.val.val x : ℕ) < a ∨ a + 2 * k ≤ (D.val.val x : ℕ) := by
  by_contra h
  have hd := hm.hD_block (D.val.val x) (by omega) (by omega)
  rw [D.val.apply_apply] at hd
  omega

/-- In any valid sequence `s ∈ S(D)`, the `k` nested caps in `[a, a + k - 1]` are removed in
strictly decreasing order of left endpoint (innermost first). -/
private theorem marked_antitone_D {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s)
    {t₁ t₂ : Fin n} (ht : t₁ < t₂)
    (h1 : a ≤ (s t₁).val ∧ (s t₁).val < a + k) (h2 : a ≤ (s t₂).val ∧ (s t₂).val < a + k) :
    s t₂ < s t₁ := by
  rcases lt_trichotomy (s t₁) (s t₂) with hlt | heq | hgt
  · have hD := hs.apply_lt t₁ t₂ ht hlt
    have hd := hm.hD_block (s t₁) h1.left (by omega)
    simp only [Fin.lt_def] at hD
    omega
  · exact absurd (hs.injective heq) (ne_of_lt ht)
  · exact hgt

/-- In any valid sequence `s' ∈ S(D')`, the `k - 1` nested caps in `[a + 2, a + k]` are removed in
strictly decreasing order of left endpoint (innermost first). -/
private theorem nested_antitone_D' {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s')
    {t₁ t₂ : Fin n} (ht : t₁ < t₂)
    (h1 : a + 2 ≤ (s' t₁).val ∧ (s' t₁).val ≤ a + k)
    (h2 : a + 2 ≤ (s' t₂).val ∧ (s' t₂).val ≤ a + k) :
    s' t₂ < s' t₁ := by
  rcases lt_trichotomy (s' t₁) (s' t₂) with hlt | heq | hgt
  · have hD := hs'.apply_lt t₁ t₂ ht hlt
    have hd := hm.hD'_nested (s' t₁) h1.left (by omega)
    simp only [Fin.lt_def] at hD
    omega
  · exact absurd (hs'.injective heq) (ne_of_lt ht)
  · exact hgt

/-- Innermost removal condition for `kMoveSeq a k hm.hcentre s i` in `D'`. -/
private theorem kMoveSeq_apply_lt {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i : Fin k)
    {t₁ t₂ : Fin n} (ht : t₁ < t₂)
    (hlt : kMoveSeq a k hm.hcentre s i t₁ < kMoveSeq a k hm.hcentre s i t₂) :
    D'.val.val (kMoveSeq a k hm.hcentre s i t₁) < kMoveSeq a k hm.hcentre s i t₂ := by
  have hi := i.isLt
  have hcent := hm.hcentre
  have hreg : ∀ t : Fin n, (s t).val < a + k ∨ a + 2 * k ≤ (s t).val :=
    fun t => left_endpoint_outside_right_half_D hm (hs.lt_apply t)
  by_cases h1 : a ≤ (s t₁).val ∧ (s t₁).val < a + k
  · by_cases h2 : a ≤ (s t₂).val ∧ (s t₂).val < a + k
    · -- Both `t₁, t₂` are marked: `s t₂ < s t₁`, so `r₁ < r₂`.
      have hant : (s t₂).val < (s t₁).val := marked_antitone_D hm hs ht h1 h2
      rcases lt_trichotomy (a + k - 1 - (s t₁).val) i.val with hr1 | hr1 | hr1
      · have hv1 := kMoveCoord_marked_lt hcent i h1.left h1.right hr1
        simp only [kMoveSeq, Fin.lt_def, hv1] at hlt
        rcases lt_trichotomy (a + k - 1 - (s t₂).val) i.val with hr2 | hr2 | hr2
        · have hv2 := kMoveCoord_marked_lt hcent i h2.left h2.right hr2; omega
        · have hv2 := kMoveCoord_marked_eq hcent i (x := s t₂) (by omega); omega
        · have hv2 := kMoveCoord_marked_gt hcent i h2.left h2.right hr2; omega
      · have hv1 := kMoveCoord_marked_eq hcent i (x := s t₁) (by omega)
        have hteq : kMoveSeq a k hcent s i t₁ = ⟨a, by omega⟩ := Fin.ext hv1
        have hv2 := kMoveCoord_marked_gt hcent i h2.left h2.right (by omega)
        rw [hteq]
        simp only [Fin.lt_def, hm.hD'_cap, kMoveSeq, hv2]
        omega
      · have hv1 := kMoveCoord_marked_gt hcent i h1.left h1.right hr1
        have hv2 := kMoveCoord_marked_gt hcent i h2.left h2.right (by omega)
        simp only [kMoveSeq, Fin.lt_def, hv1, hv2] at hlt
        omega
    · -- `t₁` marked, `t₂` unmarked: `s(t₂) ≥ a + 2k` while `D'(s'(t₁)) < a + 2k`.
      have hout2 : (s t₂).val < a ∨ a + 2 * k ≤ (s t₂).val := by have := hreg t₂; omega
      have ht2_eq : kMoveSeq a k hcent s i t₂ = s t₂ := kMoveCoord_outside hcent i (by omega)
      rw [ht2_eq] at hlt ⊢
      rcases kMoveSeq_marked_mem hcent s i h1 with ha1 | ha1
      · have hteq : kMoveSeq a k hcent s i t₁ = ⟨a, by omega⟩ := Fin.ext ha1
        rw [hteq] at hlt ⊢
        simp only [Fin.lt_def, hm.hD'_cap] at hlt ⊢
        omega
      · have hd := hm.hD'_nested (kMoveSeq a k hcent s i t₁) ha1.left (by omega)
        simp only [Fin.lt_def, hd] at hlt ⊢
        omega
  · have hout1 : (s t₁).val < a ∨ a + 2 * k ≤ (s t₁).val := by have := hreg t₁; omega
    have hDout1 := apply_outside_of_outside_D hm hout1
    rw [kMoveSeq, kMoveCoord_outside hcent i (by omega)] at hlt ⊢
    rw [hm.houtside (s t₁) hout1]
    by_cases h2 : a ≤ (s t₂).val ∧ (s t₂).val < a + k
    · rcases kMoveSeq_marked_mem hcent s i h2 with ha2 | ha2 <;>
      · have hlt_s : s t₁ < s t₂ := by simp only [Fin.lt_def] at hlt ⊢; omega
        have hDlt := hs.apply_lt t₁ t₂ ht hlt_s
        simp only [Fin.lt_def] at hDlt ⊢; omega
    · have hout2 : (s t₂).val < a ∨ a + 2 * k ≤ (s t₂).val := by have := hreg t₂; omega
      rw [kMoveSeq, kMoveCoord_outside hcent i (by omega)] at hlt ⊢
      exact hs.apply_lt t₁ t₂ ht hlt

/-- Forward validity: for `s ∈ S(D)` and `i : Fin k`, `kMoveSeq a k hm.hcentre s i ∈ S(D')`. -/
theorem kMoveSeq_isValidCapSeq {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i : Fin k) :
    IsValidCapSeq D' (kMoveSeq a k hm.hcentre s i) := by
  have hcent := hm.hcentre
  have hreg : ∀ t : Fin n, (s t).val < a + k ∨ a + 2 * k ≤ (s t).val :=
    fun t => left_endpoint_outside_right_half_D hm (hs.lt_apply t)
  refine ⟨?_, ?_, ?_, fun _ _ ht hlt => kMoveSeq_apply_lt hm hs i ht hlt⟩
  · intro t₁ t₂ h
    have h' := congrArg (invKMoveCoord a k hcent i) h
    rw [kMoveSeq, kMoveSeq, invKMoveCoord_kMoveCoord hcent i (hreg t₁),
      invKMoveCoord_kMoveCoord hcent i (hreg t₂)] at h'
    exact hs.injective h'
  · intro t
    by_cases ht : a ≤ (s t).val ∧ (s t).val < a + k
    · rcases kMoveSeq_marked_mem hcent s i ht with h1 | h2 <;> omega
    · rw [kMoveSeq, kMoveCoord_outside hcent i (by omega)]
      exact hs.val_lt t
  · intro t
    by_cases ht : a ≤ (s t).val ∧ (s t).val < a + k
    · rcases kMoveSeq_marked_mem hcent s i ht with h1 | h2
      · have hteq : kMoveSeq a k hcent s i t = ⟨a, by omega⟩ := Fin.ext h1
        simp only [Fin.lt_def, hteq, hm.hD'_cap]; omega
      · have hd := hm.hD'_nested (kMoveSeq a k hcent s i t) h2.left (by omega)
        simp only [Fin.lt_def, hd]; omega
    · have hout : (s t).val < a ∨ a + 2 * k ≤ (s t).val := by have := hreg t; omega
      rw [kMoveSeq, kMoveCoord_outside hcent i (by omega), hm.houtside (s t) hout]
      exact hs.lt_apply t

/-- The unique step index in a valid sequence `s' ∈ S(D')` at which the single cap `(a, a + 1)`
is removed. -/
private noncomputable def singleCapPos {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s') : Fin n :=
  Classical.choose (exists_eq_of_isValidCapSeq hs' (x := ⟨a, by have := hm.hcentre; omega⟩)
    (by simp only [Fin.lt_def, hm.hD'_cap]; omega))

private theorem singleCapPos_spec {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s') :
    s' (singleCapPos hm hs') = ⟨a, by have := hm.hcentre; omega⟩ :=
  Classical.choose_spec (exists_eq_of_isValidCapSeq hs' (x := ⟨a, by have := hm.hcentre; omega⟩)
    (by simp only [Fin.lt_def, hm.hD'_cap]; omega))

/-- Given `s' ∈ S(D')`, the unique index `i : Fin k` counting how many of the `k - 1` nested caps
`{a + 2, ..., a + k}` in `D'` are removed strictly before the single cap `(a, a + 1)`. -/
noncomputable def extractKMoveIndex {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s') : Fin k :=
  ⟨(Finset.univ.filter fun t : Fin n =>
      t < singleCapPos hm hs' ∧ a + 2 ≤ (s' t).val ∧ (s' t).val ≤ a + k).card, by
    have hsub : (Finset.univ.filter fun t : Fin n =>
          t < singleCapPos hm hs' ∧ a + 2 ≤ (s' t).val ∧ (s' t).val ≤ a + k).image
          (fun t => (s' t).val) ⊆ Finset.Icc (a + 2) (a + k) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_Icc.mpr ht.right
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => hs'.injective (Fin.ext h)),
      Nat.card_Icc] at hcard
    have := hm.hk
    omega⟩

private theorem extractKMoveIndex_kMoveSeq {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i : Fin k) :
    extractKMoveIndex hm (kMoveSeq_isValidCapSeq hm hs i) = i := by
  have hi := i.isLt
  have hcent := hm.hcentre
  set hs' := kMoveSeq_isValidCapSeq hm hs i
  set t_a := singleCapPos hm hs'
  have ht_a : kMoveSeq a k hcent s i t_a = ⟨a, by omega⟩ := singleCapPos_spec hm hs'
  have hreg : ∀ t : Fin n, (s t).val < a + k ∨ a + 2 * k ≤ (s t).val :=
    fun t => left_endpoint_outside_right_half_D hm (hs.lt_apply t)
  have hsta : (s t_a).val = a + k - 1 - i.val := by
    have h := congrArg (invKMoveCoord a k hcent i) ht_a
    rw [kMoveSeq, invKMoveCoord_kMoveCoord hcent i (hreg t_a)] at h
    have hv := congrArg Fin.val h
    simp only [invKMoveCoord, ↓reduceIte] at hv
    exact hv
  have hmarked_of_in : ∀ t : Fin n,
      a + 2 ≤ (kMoveSeq a k hcent s i t).val ∧ (kMoveSeq a k hcent s i t).val ≤ a + k →
      a ≤ (s t).val ∧ (s t).val < a + k := by
    intro t ⟨hlo, hhi⟩
    by_contra hnot
    have hout := congrArg Fin.val (kMoveCoord_outside hcent i (x := s t)
      (by have := hreg t; omega))
    simp only [kMoveSeq] at hlo hhi; have := hreg t; omega
  ext
  -- Unfold `extractKMoveIndex` and fold `t_a = singleCapPos hm hs'`.
  change (Finset.univ.filter fun t : Fin n =>
    t < t_a ∧ a + 2 ≤ (kMoveSeq a k hcent s i t).val ∧
      (kMoveSeq a k hcent s i t).val ≤ a + k).card = i.val
  have himg : (Finset.univ.filter fun t : Fin n =>
      t < t_a ∧ a + 2 ≤ (kMoveSeq a k hcent s i t).val ∧
        (kMoveSeq a k hcent s i t).val ≤ a + k).image (fun t => a + k - 1 - (s t).val) =
      Finset.range i.val := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨t, ⟨hlt, hlo, hhi⟩, rfl⟩
      have hst_in := hmarked_of_in t ⟨hlo, hhi⟩
      have hant : (s t_a).val < (s t).val := marked_antitone_D hm hs hlt hst_in (by omega)
      omega
    · intro hr
      have hx_lt : (⟨a + k - 1 - r, by omega⟩ : Fin (n + n)) <
          D.val.val ⟨a + k - 1 - r, by omega⟩ := by
        have hd := hm.hD_block ⟨a + k - 1 - r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        simp only [Fin.lt_def, hd]; omega
      obtain ⟨t, ht⟩ := exists_eq_of_isValidCapSeq hs hx_lt
      have hst : (s t).val = a + k - 1 - r := congrArg Fin.val ht
      have ht_lt : t < t_a := by
        rcases lt_trichotomy t t_a with h1 | rfl | h2
        · exact h1
        · omega
        · have hant := marked_antitone_D hm hs h2 (by omega) (by omega)
          simp only [Fin.lt_def] at hant; omega
      have hk_val := kMoveCoord_marked_lt hcent i (x := s t) (by omega) (by omega) (by omega)
      refine ⟨t, ⟨ht_lt, ?_, ?_⟩, by omega⟩ <;> simp only [kMoveSeq, hk_val] <;> omega
  rw [← Finset.card_range i.val, ← himg, Finset.card_image_of_injOn]
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred] at ht₁ ht₂
  have h1 := hmarked_of_in t₁ ht₁.right
  have h2 := hmarked_of_in t₂ ht₂.right
  dsimp only at heq
  exact hs.injective (Fin.ext (by omega))

/-- Characterization of which nested caps in `[a + 2, a + k]` of `D'` are removed strictly before
the single cap `(a, a + 1)`: they are precisely the innermost `i` caps `[a + k + 1 - i, a + k]`. -/
private theorem invKMove_before_iff {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s')
    {t : Fin n} (hlo : a + 2 ≤ (s' t).val) (hhi : (s' t).val ≤ a + k) :
    t < singleCapPos hm hs' ↔ a + k + 1 - (extractKMoveIndex hm hs').val ≤ (s' t).val := by
  have hcent := hm.hcentre
  set i := extractKMoveIndex hm hs'
  have hi := i.isLt
  set t_a := singleCapPos hm hs'
  let A : Finset ℕ := (Finset.univ.filter fun u : Fin n =>
    u < t_a ∧ a + 2 ≤ (s' u).val ∧ (s' u).val ≤ a + k).image (fun u => (s' u).val)
  have hA_card : A.card = i.val := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => hs'.injective (Fin.ext h))]; rfl
  have hA_sub : A ⊆ Finset.Icc (a + 2) (a + k) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_Icc.mpr hu.right
  have hA_up : ∀ v ∈ A, ∀ w ∈ Finset.Icc (a + 2) (a + k), v < w → w ∈ A := by
    intro v hv w hw hvw
    rcases Finset.mem_image.mp hv with ⟨tv, htv, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htv
    simp only [Finset.mem_Icc] at hw
    have hw_lt : (⟨w, by omega⟩ : Fin (n + n)) < D'.val.val ⟨w, by omega⟩ := by
      have hd := hm.hD'_nested ⟨w, by omega⟩ hw.left (by dsimp; omega)
      simp only [Fin.lt_def, hd]; omega
    obtain ⟨tw, htw⟩ := exists_eq_of_isValidCapSeq hs' hw_lt
    have hsw : (s' tw).val = w := congrArg Fin.val htw
    have htw_lt : tw < tv := by
      rcases lt_trichotomy tw tv with h1 | rfl | h2
      · exact h1
      · omega
      · have hant := nested_antitone_D' hm hs' h2 htv.right (by omega)
        simp only [Fin.lt_def] at hant; omega
    exact Finset.mem_image.mpr ⟨tw, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨lt_trans htw_lt htv.left, by omega, by omega⟩, hsw⟩
  have hA_eq : A = Finset.Icc (a + k + 1 - i.val) (a + k) := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Nat.card_Icc, hA_card]; omega)
    intro v hv
    have hv_mem := Finset.mem_Icc.mp (hA_sub hv)
    refine Finset.mem_Icc.mpr ⟨?_, hv_mem.right⟩
    by_contra hlt
    have hsub_icc : Finset.Icc v (a + k) ⊆ A := by
      intro w hw
      simp only [Finset.mem_Icc] at hw
      rcases eq_or_lt_of_le hw.left with rfl | hvw
      · exact hv
      · exact hA_up v hv w (Finset.mem_Icc.mpr ⟨by omega, hw.right⟩) hvw
    have hc := Finset.card_le_card hsub_icc
    rw [Nat.card_Icc, hA_card] at hc
    omega
  constructor
  · intro hlt
    have hmem : (s' t).val ∈ A := Finset.mem_image.mpr ⟨t, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hlo, hhi⟩, rfl⟩
    exact (Finset.mem_Icc.mp (hA_eq ▸ hmem)).left
  · intro hge
    have hmem : (s' t).val ∈ A := hA_eq ▸ Finset.mem_Icc.mpr ⟨hge, hhi⟩
    rcases Finset.mem_image.mp hmem with ⟨t', ht', heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    have : t' = t := hs'.injective (Fin.ext heq)
    subst this; exact ht'.left

/-- On marked positions of `s' ∈ S(D')`, the inverse sequence `invKMoveCoord ... ∘ s'` is strictly
antitone. -/
private theorem invKMoveSeq_marked_antitone {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s')
    {t₁ t₂ : Fin n} (ht : t₁ < t₂)
    (h1 : (s' t₁).val = a ∨ (a + 2 ≤ (s' t₁).val ∧ (s' t₁).val ≤ a + k))
    (h2 : (s' t₂).val = a ∨ (a + 2 ≤ (s' t₂).val ∧ (s' t₂).val ≤ a + k)) :
    invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t₂) <
      invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t₁) := by
  set i := extractKMoveIndex hm hs'
  have hi := i.isLt
  have ht_a := singleCapPos_spec hm hs'
  simp only [Fin.lt_def, invKMoveCoord]
  rcases h1 with h1a | h1n <;> rcases h2 with h2a | h2n
  · exact absurd (hs'.injective (Fin.ext (by omega))) (ne_of_lt ht)
  · have ht1_eq : t₁ = singleCapPos hm hs' := hs'.injective (Fin.ext (by rw [h1a, ht_a]))
    have hnot_lt : ¬ t₂ < singleCapPos hm hs' := by rw [← ht1_eq]; exact not_lt_of_gt ht
    have hle : (s' t₂).val ≤ a + k - i.val := by
      have := (invKMove_before_iff hm hs' h2n.left h2n.right).not.mp hnot_lt; omega
    split_ifs <;> dsimp only <;> omega
  · have ht2_eq : t₂ = singleCapPos hm hs' := hs'.injective (Fin.ext (by rw [h2a, ht_a]))
    have hge : a + k + 1 - i.val ≤ (s' t₁).val :=
      (invKMove_before_iff hm hs' h1n.left h1n.right).mp (ht2_eq ▸ ht)
    split_ifs <;> dsimp only <;> omega
  · have hant : (s' t₂).val < (s' t₁).val := nested_antitone_D' hm hs' ht h1n h2n
    split_ifs <;> (try dsimp only) <;> omega

/-- Innermost removal condition for the inverse sequence `invKMoveCoord ... ∘ s'` in `D`. -/
private theorem invKMoveSeq_apply_lt {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s')
    {t₁ t₂ : Fin n} (ht : t₁ < t₂)
    (hlt : invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t₁) <
      invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t₂)) :
    D.val.val (invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t₁)) <
      invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t₂) := by
  have hcent := hm.hcentre
  set i := extractKMoveIndex hm hs'
  have hreg : ∀ t : Fin n, (s' t).val ≤ a ∨ (a + 2 ≤ (s' t).val ∧ (s' t).val ≤ a + k) ∨
      a + 2 * k ≤ (s' t).val := fun t => left_endpoint_regions_D' hm (hs'.lt_apply t)
  by_cases h1 : (s' t₁).val = a ∨ (a + 2 ≤ (s' t₁).val ∧ (s' t₁).val ≤ a + k)
  · by_cases h2 : (s' t₂).val = a ∨ (a + 2 ≤ (s' t₂).val ∧ (s' t₂).val ≤ a + k)
    · exact absurd (invKMoveSeq_marked_antitone hm hs' ht h1 h2) (lt_asymm hlt)
    · have hout2 : (s' t₂).val < a ∨ a + 2 * k ≤ (s' t₂).val := by have := hreg t₂; omega
      have hin1 := invKMoveCoord_marked_mem hcent i h1
      rw [invKMoveCoord_outside hcent i hout2] at hlt ⊢
      have hd := hm.hD_block (invKMoveCoord a k hcent i (s' t₁)) hin1.left (by omega)
      simp only [Fin.lt_def, hd] at hlt ⊢
      omega
  · have hout1 : (s' t₁).val < a ∨ a + 2 * k ≤ (s' t₁).val := by have := hreg t₁; omega
    have hDout1 := apply_outside_of_outside_D hm hout1
    rw [invKMoveCoord_outside hcent i hout1] at hlt ⊢
    by_cases h2 : (s' t₂).val = a ∨ (a + 2 ≤ (s' t₂).val ∧ (s' t₂).val ≤ a + k)
    · have hin2 := invKMoveCoord_marked_mem hcent i h2
      have hlt' : s' t₁ < s' t₂ := by
        simp only [Fin.lt_def] at hlt ⊢
        rcases h2 with h2a | h2n <;> omega
      have hD'lt := hs'.apply_lt t₁ t₂ ht hlt'
      rw [hm.houtside (s' t₁) hout1] at hD'lt
      simp only [Fin.lt_def] at hD'lt ⊢
      rcases h2 with h2a | h2n <;> omega
    · have hout2 : (s' t₂).val < a ∨ a + 2 * k ≤ (s' t₂).val := by have := hreg t₂; omega
      rw [invKMoveCoord_outside hcent i hout2] at hlt ⊢
      have hD'lt := hs'.apply_lt t₁ t₂ ht hlt
      rwa [hm.houtside (s' t₁) hout1] at hD'lt

/-- Backward validity: for `s' ∈ S(D')` and `i = extractKMoveIndex hm hs'`, the inverse sequence
`t ↦ invKMoveCoord a k hm.hcentre i (s' t)` belongs to `S(D)`. -/
private theorem invKMoveSeq_isValidCapSeq {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s' : Fin n → Fin (n + n)} (hs' : IsValidCapSeq D' s') :
    IsValidCapSeq D (fun t => invKMoveCoord a k hm.hcentre (extractKMoveIndex hm hs') (s' t)) := by
  have hcent := hm.hcentre
  set i := extractKMoveIndex hm hs'
  have hreg : ∀ t : Fin n, (s' t).val ≤ a ∨ (a + 2 ≤ (s' t).val ∧ (s' t).val ≤ a + k) ∨
      a + 2 * k ≤ (s' t).val := fun t => left_endpoint_regions_D' hm (hs'.lt_apply t)
  refine ⟨?_, ?_, ?_, fun _ _ ht hlt => invKMoveSeq_apply_lt hm hs' ht hlt⟩
  · intro t₁ t₂ h
    have h' := congrArg (kMoveCoord a k hcent i) h
    rw [kMoveCoord_invKMoveCoord hcent i (hreg t₁),
      kMoveCoord_invKMoveCoord hcent i (hreg t₂)] at h'
    exact hs'.injective h'
  · intro t
    by_cases ht : (s' t).val = a ∨ (a + 2 ≤ (s' t).val ∧ (s' t).val ≤ a + k)
    · have := invKMoveCoord_marked_mem hcent i ht; omega
    · rw [invKMoveCoord_outside hcent i (by have := hreg t; omega)]
      exact hs'.val_lt t
  · intro t
    by_cases ht : (s' t).val = a ∨ (a + 2 ≤ (s' t).val ∧ (s' t).val ≤ a + k)
    · have hin := invKMoveCoord_marked_mem hcent i ht
      have hd := hm.hD_block (invKMoveCoord a k hcent i (s' t)) hin.left (by omega)
      simp only [Fin.lt_def, hd]; omega
    · have hout : (s' t).val < a ∨ a + 2 * k ≤ (s' t).val := by have := hreg t; omega
      rw [invKMoveCoord_outside hcent i hout, ← hm.houtside (s' t) hout]
      exact hs'.lt_apply t

/-- **Lemma 6.2 (Bijection `S(D) × Fin k ≃ S(D')`)**:
Every valid cap-removal sequence in `S(D')` arises uniquely as `s^(i)` for `s ∈ S(D)` and
`i : Fin k`. -/
noncomputable def indexSetKMoveEquiv {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) :
    {s : Fin n → Fin (n + n) // IsValidCapSeq D s} × Fin k ≃
      {s' : Fin n → Fin (n + n) // IsValidCapSeq D' s'} where
  toFun p := ⟨kMoveSeq a k hm.hcentre p.fst.val p.snd,
    kMoveSeq_isValidCapSeq hm p.fst.property p.snd⟩
  invFun s' :=
    ⟨⟨fun t => invKMoveCoord a k hm.hcentre (extractKMoveIndex hm s'.property) (s'.val t),
        invKMoveSeq_isValidCapSeq hm s'.property⟩,
      extractKMoveIndex hm s'.property⟩
  left_inv p := by
    rcases p with ⟨⟨s, hs⟩, i⟩
    have hi_eq := extractKMoveIndex_kMoveSeq hm hs i
    apply Prod.ext
    · apply Subtype.ext
      funext t
      dsimp only
      rw [hi_eq, kMoveSeq,
        invKMoveCoord_kMoveCoord hm.hcentre i (left_endpoint_outside_right_half_D hm (hs.lt_apply
          t))]
    · exact hi_eq
  right_inv s' := by
    apply Subtype.ext
    funext t
    dsimp only
    rw [kMoveSeq, kMoveCoord_invKMoveCoord hm.hcentre (extractKMoveIndex hm s'.property)
      (left_endpoint_regions_D' hm (s'.property.lt_apply t))]

/-- **Lemma 6.2 (Sum formula)**:
`coeff_n(D') = (1 / [n]!) * ∑_{s ∈ S(D)} ∑_{i : Fin k} [tau(s^(i))]`. -/
theorem jwCoeff_kMove_sum {R : Type*} [CommRing R] (δ : R) {n a k : ℕ}
    (h : ∀ m ∈ Finset.Icc 1 n, IsUnit (qInt R δ m))
    {D D' : PlanarMatching (n + n)} (hm : IsKMove D D' a k) :
    jwCoeff δ n D' =
      Ring.inverse (qFactorial R δ n) *
        ∑ s ∈ indexSet D, ∑ i : Fin k, tauProd δ (kMoveSeq a k hm.hcentre s i) := by
  classical
  rw [explicit_formula δ n h D']
  congr 1
  rw [← Finset.sum_coe_sort (indexSet D')]
  have h1 : ∑ s' : {s' // s' ∈ indexSet D'}, tauProd δ s'.val =
      ∑ s' : {s' // IsValidCapSeq D' s'}, tauProd δ s'.val :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => mem_indexSet_iff) _ _ (fun _ => rfl)
  rw [h1, ← Fintype.sum_equiv (indexSetKMoveEquiv hm) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have h2 : ∑ s : {s // IsValidCapSeq D s}, ∑ i : Fin k,
    tauProd δ (kMoveSeq a k hm.hcentre s.val i) =
      ∑ s : {s // s ∈ indexSet D}, ∑ i : Fin k, tauProd δ (kMoveSeq a k hm.hcentre s.val i) :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => mem_indexSet_iff.symm) _ _ (fun _ => rfl)
  dsimp only [indexSetKMoveEquiv, Equiv.coe_fn_mk]
  rw [h2]
  exact Finset.sum_coe_sort (indexSet D)
    (fun s => ∑ i : Fin k, tauProd δ (kMoveSeq a k hm.hcentre s i))

end Bijection

/-! ### Proof of Proposition 6.1 via Eq. (6.1) and Lemma 1.1 -/

section ProofOfProp61

/-- Splitting the product term at index `fl : Fin k` into factors `< fl`, `= fl`, and `> fl`. -/
private theorem partial_sum_term_split {R : Type*} [CommRing R] (δ : R) {k : ℕ}
    (b : Fin k → ℕ) (fl : Fin k) :
    (∏ r : Fin k, if r < fl then qInt R δ (b r + 1)
        else if r = fl then qInt R δ (b r - (k - 1 - r.val))
        else qInt R δ (b r)) =
      (∏ r ∈ Finset.univ.filter fun r : Fin k => r.val < fl.val, qInt R δ (b r + 1)) *
        qInt R δ (b fl - (k - 1 - fl.val)) *
        (∏ r ∈ Finset.univ.filter fun r : Fin k => fl.val + 1 ≤ r.val, qInt R δ (b r)) := by
  have hunion : (Finset.univ : Finset (Fin k)) =
      (Finset.univ.filter fun r : Fin k => r.val < fl.val) ∪
        ({fl} ∪ (Finset.univ.filter fun r : Fin k => fl.val + 1 ≤ r.val)) := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      true_and, Fin.ext_iff, true_iff]
    omega
  have hdisj1 : Disjoint (Finset.univ.filter fun r : Fin k => r.val < fl.val)
      ({fl} ∪ (Finset.univ.filter fun r : Fin k => fl.val + 1 ≤ r.val)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Fin.ext_iff] at hr1 hr2; omega
  have hdisj2 : Disjoint ({fl} : Finset (Fin k))
      (Finset.univ.filter fun r : Fin k => fl.val + 1 ≤ r.val) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_singleton, Fin.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr1 hr2; omega
  conv_lhs => rw [hunion]
  rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton]
  have hp1 : ∏ r ∈ Finset.univ.filter fun r : Fin k => r.val < fl.val,
      (if r < fl then qInt R δ (b r + 1)
        else if r = fl then qInt R δ (b r - (k - 1 - r.val)) else qInt R δ (b r)) =
      ∏ r ∈ Finset.univ.filter fun r : Fin k => r.val < fl.val, qInt R δ (b r + 1) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hlt : r < fl := (Finset.mem_filter.mp hr).right
    simp only [hlt, ↓reduceIte]
  have hp3 : ∏ r ∈ Finset.univ.filter fun r : Fin k => fl.val + 1 ≤ r.val,
      (if r < fl then qInt R δ (b r + 1)
        else if r = fl then qInt R δ (b r - (k - 1 - r.val)) else qInt R δ (b r)) =
      ∏ r ∈ Finset.univ.filter fun r : Fin k => fl.val + 1 ≤ r.val, qInt R δ (b r) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hge : fl.val + 1 ≤ r.val := (Finset.mem_filter.mp hr).right
    have h1 : ¬ r < fl := by simp only [Fin.lt_def, not_lt]; omega
    have h2 : r ≠ fl := by intro h; have := congrArg Fin.val h; omega
    simp only [h1, h2, ↓reduceIte]
  rw [hp1, hp3]; simp only [lt_irrefl, ↓reduceIte, mul_assoc]

/-- **Equation (6.1)** (`eq:T-formula`): for any `k` natural numbers `b : Fin k → ℕ` with
`k - 1 - r ≤ b r` for all `r : Fin k`, the partial sum
`T_l = ∑_{i < l} (∏_{r < i} [b_r + 1]) * [b_i - (k - 1 - i)] * (∏_{r > i} [b_r])`
satisfies `T_k = T_l + (∏_{r < l} [b_r + 1]) * [k - l] * (∏_{r ≥ l} [b_r])`. -/
theorem partial_sum_eq {R : Type*} [CommRing R] (δ : R) {k : ℕ} (b : Fin k → ℕ)
    (hb : ∀ r : Fin k, k - 1 - r.val ≤ b r) :
    let term : Fin k → R := fun i =>
      (∏ r : Fin k, if r < i then qInt R δ (b r + 1)
        else if r = i then qInt R δ (b r - (k - 1 - r.val))
        else qInt R δ (b r))
    ∀ l ≤ k,
      (∑ i : Fin k, term i) =
        (∑ i ∈ Finset.univ.filter fun i : Fin k => i.val < l, term i) +
          (∏ r ∈ Finset.univ.filter fun r : Fin k => r.val < l, qInt R δ (b r + 1)) *
            qInt R δ (k - l) *
            (∏ r ∈ Finset.univ.filter fun r : Fin k => l ≤ r.val, qInt R δ (b r)) := by
  intro term l hl
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
  induction d generalizing l with
  | zero =>
    have hlk : l = k := by omega
    subst hlk
    simp only [Nat.sub_self, qInt_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i; simp
  | succ d ih =>
    rw [ih (l + 1) (by omega) (by omega)]
    set fl : Fin k := ⟨l, by omega⟩
    have hsplit_lt : (Finset.univ.filter fun i : Fin k => i.val < l + 1) =
        insert fl (Finset.univ.filter fun i : Fin k => i.val < l) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp [fl]; omega
    have hfl_not_lt : fl ∉ Finset.univ.filter fun i : Fin k => i.val < l := by simp [fl]
    have hsplit_ge : (Finset.univ.filter fun r : Fin k => l ≤ r.val) =
        insert fl (Finset.univ.filter fun r : Fin k => l + 1 ≤ r.val) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp [fl]; omega
    have hfl_not_ge : fl ∉ Finset.univ.filter fun r : Fin k => l + 1 ≤ r.val := by simp [fl]
    have hlem := qInt_lemma δ (m := b fl) (a := k - (l + 1))
      (by have := hb fl; change k - 1 - l ≤ b fl at this; omega)
    have hsub_eq : k - 1 - l = k - (l + 1) := by omega
    have hadd_eq : k - (l + 1) + 1 = k - l := by omega
    rw [hadd_eq] at hlem
    have hfl_val : fl.val = l := rfl
    rw [hsplit_lt, Finset.sum_insert hfl_not_lt, Finset.prod_insert hfl_not_lt,
      hsplit_ge, Finset.prod_insert hfl_not_ge]
    dsimp only [term]
    rw [partial_sum_term_split δ b fl, hfl_val, hsub_eq]
    linear_combination
      (∏ r ∈ Finset.univ.filter fun r : Fin k => r.val < l, qInt R δ (b r + 1)) *
        (∏ r ∈ Finset.univ.filter fun r : Fin k => l + 1 ≤ r.val, qInt R δ (b r)) * hlem

/-- Specializing Eq. (6.1) to `l = 0`: the sum over `i : Fin k` equals `[k] * ∏_r [b_r]`. -/
theorem sum_marked_tauProd_eq {R : Type*} [CommRing R] (δ : R) {k : ℕ} (b : Fin k → ℕ)
    (hb : ∀ r : Fin k, k - 1 - r.val ≤ b r) :
    (∑ i : Fin k, ∏ r : Fin k,
      if r < i then qInt R δ (b r + 1)
      else if r = i then qInt R δ (b r - (k - 1 - r.val))
      else qInt R δ (b r)) =
    qInt R δ k * ∏ r : Fin k, qInt R δ (b r) := by
  have h0 := partial_sum_eq δ b hb 0 (Nat.zero_le k)
  have hempty : (Finset.univ.filter fun i : Fin k => i.val < 0) = ∅ := by ext i; simp
  have hall : (Finset.univ.filter fun r : Fin k => 0 ≤ r.val) = Finset.univ := by ext r; simp
  rw [hempty, hall, Finset.sum_empty, Finset.prod_empty, zero_add, one_mul, Nat.sub_zero] at h0
  exact h0

/-- For any `s ∈ S(D)` and any marked position `t` (`a ≤ (s t).1 < a + k`), the earlier caps
strictly to the left of `s t` have both endpoints strictly below `a`, so `2 * kappa s t ≤ a`. -/
private theorem two_mul_kappa_le_a_of_marked {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s)
    {t : Fin n} (ht : a ≤ (s t).val ∧ (s t).val < a + k) :
    2 * kappa s t ≤ a := by
  let F : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u < t ∧ s u < s t
  have hF_lt_a : ∀ u ∈ F, (s u).val < a ∧ (D.val.val (s u) : ℕ) < a := by
    intro u hu
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hsu_lt_a : (s u).val < a := by
      by_contra hge
      have hsu_in : a ≤ (s u).val ∧ (s u).val < a + k := by
        have : (s u).val < (s t).val := hu.right; omega
      exact lt_asymm hu.right (marked_antitone_D hm hs hu.left hsu_in ht)
    have hDlt : (D.val.val (s u) : ℕ) < (s t).val := hs.apply_lt u t hu.left hu.right
    have hDout := apply_outside_of_outside_D hm (Or.inl hsu_lt_a)
    exact ⟨hsu_lt_a, by omega⟩
  let L : Finset (Fin (n + n)) := F.image s
  let Rset : Finset (Fin (n + n)) := F.image (fun u => D.val.val (s u))
  have hdisj : Disjoint L Rset := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨u₂, _, heq⟩
    have h1 := hs.lt_apply u₁
    have h2 := hs.lt_apply u₂
    rw [← heq, D.val.apply_apply] at h1
    exact lt_asymm h1 h2
  have hsub : (L ∪ Rset).image Fin.val ⊆ Finset.range a := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hxL | hxR
    · rcases Finset.mem_image.mp hxL with ⟨u, hu, rfl⟩; exact (hF_lt_a u hu).left
    · rcases Finset.mem_image.mp hxR with ⟨u, hu, rfl⟩; exact (hF_lt_a u hu).right
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hs.injective,
    Finset.card_image_of_injective _ (fun _ _ h => hs.injective (D.val.val.injective h)),
    Finset.card_range] at hcard
  rw [kappa_def]
  dsimp only [F] at hcard
  omega

/-- For `s ∈ S(D)` and `r : Fin k`, the unique step index at which the `r`-th innermost nested
cap `a + k - 1 - r` is removed. -/
private noncomputable def markedPos {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (r : Fin k) :
    Fin n :=
  Classical.choose (exists_eq_of_isValidCapSeq hs
    (x := ⟨a + k - 1 - r.val, by have := hm.hcentre; have := r.isLt; omega⟩) (by
      have := hm.hcentre; have := r.isLt
      have hd := hm.hD_block ⟨a + k - 1 - r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp only [Fin.lt_def, hd]; omega))

private theorem markedPos_val {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (r : Fin k) :
    (s (markedPos hm hs r)).val = a + k - 1 - r.val :=
  congrArg Fin.val (Classical.choose_spec (exists_eq_of_isValidCapSeq hs
    (x := ⟨a + k - 1 - r.val, by have := hm.hcentre; have := r.isLt; omega⟩) (by
      have := hm.hcentre; have := r.isLt
      have hd := hm.hD_block ⟨a + k - 1 - r.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      simp only [Fin.lt_def, hd]; omega)))

private theorem markedPos_strictMono {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) :
    StrictMono (markedPos hm hs) := by
  intro r₁ r₂ hr
  rcases lt_trichotomy (markedPos hm hs r₁) (markedPos hm hs r₂) with hlt | heq | hgt
  · exact hlt
  · have := congrArg (fun t => (s t).val) heq
    rw [markedPos_val, markedPos_val] at this; omega
  · have hant := marked_antitone_D hm hs hgt
      (by rw [markedPos_val]; have := r₂.isLt; omega)
      (by rw [markedPos_val]; have := r₁.isLt; omega)
    simp only [Fin.lt_def, markedPos_val] at hant; omega

private theorem mem_markedSet_iff {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (t : Fin n) :
    t ∈ Finset.univ.image (markedPos hm hs) ↔ a ≤ (s t).val ∧ (s t).val < a + k := by
  constructor
  · intro ht
    rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
    rw [markedPos_val]; have := r.isLt; omega
  · intro ⟨h1, h2⟩
    let r : Fin k := ⟨a + k - 1 - (s t).val, by omega⟩
    have heq : markedPos hm hs r = t :=
      hs.injective (Fin.ext (by rw [markedPos_val]; dsimp [r]; omega))
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, heq⟩

/-- Closed-form coordinate value of `kMoveSeq a k hm.hcentre s i` at the `x`-th marked position. -/
private theorem kMoveSeq_markedPos_val {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i x : Fin k) :
    (kMoveSeq a k hm.hcentre s i (markedPos hm hs x)).val =
      if x < i then a + k - x.val else if x = i then a else a + k + 1 - x.val := by
  have hx := x.isLt
  have hv := markedPos_val hm hs x
  unfold kMoveSeq
  rcases lt_trichotomy x i with hlt | heq | hgt
  · rw [kMoveCoord_marked_lt hm.hcentre i (by omega) (by omega)
      (by simp only [Fin.lt_def] at hlt; omega), hv]
    simp only [hlt, ↓reduceIte]; omega
  · subst heq
    rw [kMoveCoord_marked_eq hm.hcentre x hv]; simp
  · rw [kMoveCoord_marked_gt hm.hcentre i (by omega) (by omega)
      (by simp only [Fin.lt_def] at hgt; omega), hv]
    have h1 : ¬ x < i := not_lt_of_gt hgt
    have h2 : x ≠ i := ne_of_gt hgt
    simp only [h1, h2, ↓reduceIte]; omega

/-- Outside the `k` marked positions, `tau` is unchanged by `kMoveSeq`. -/
private theorem tau_kMoveSeq_unmarked {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i : Fin k)
    {t : Fin n} (ht : t ∉ Finset.univ.image (markedPos hm hs)) :
    tau (kMoveSeq a k hm.hcentre s i) t = tau s t := by
  have hcent := hm.hcentre
  have hreg : ∀ u : Fin n, (s u).val < a + k ∨ a + 2 * k ≤ (s u).val :=
    fun u => left_endpoint_outside_right_half_D hm (hs.lt_apply u)
  have hout : (s t).val < a ∨ a + 2 * k ≤ (s t).val := by
    have := hreg t; have := (mem_markedSet_iff hm hs t).not.mp ht; omega
  have hst_eq : kMoveSeq a k hcent s i t = s t := kMoveCoord_outside hcent i (by omega)
  have hkap : kappa (kMoveSeq a k hcent s i) t = kappa s t := by
    rw [kappa_def, kappa_def]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hst_eq]
    by_cases huM : u ∈ Finset.univ.image (markedPos hm hs)
    · have hu_in := (mem_markedSet_iff hm hs u).mp huM
      have hsu' : a ≤ (kMoveSeq a k hcent s i u).val ∧ (kMoveSeq a k hcent s i u).val ≤ a + k := by
        rcases kMoveSeq_marked_mem hcent s i hu_in with h | h <;> exact ⟨by omega, by omega⟩
      simp only [Fin.lt_def]
      constructor <;> rintro ⟨hu1, hu2⟩ <;> exact ⟨hu1, by omega⟩
    · have hu_out : (s u).val < a ∨ a + 2 * k ≤ (s u).val := by
        have := hreg u; have := (mem_markedSet_iff hm hs u).not.mp huM; omega
      rw [kMoveSeq, kMoveCoord_outside hcent i (by omega)]
  rw [tau_def, tau_def, hst_eq, hkap]

/-- At the `r`-th marked position, `kappa` increases by `1` iff `i < r` (because the single cap
`(a, a + 1)` at step `markedPos hm hs i` now sits to the left of `kMoveSeq s i (markedPos r)`). -/
private theorem kappa_kMoveSeq_marked {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i r : Fin k) :
    kappa (kMoveSeq a k hm.hcentre s i) (markedPos hm hs r) =
      kappa s (markedPos hm hs r) + if i < r then 1 else 0 := by
  have hcent := hm.hcentre
  have hr := r.isLt
  have hj_mono := markedPos_strictMono hm hs
  have hj_inj := hj_mono.injective
  have hreg : ∀ u : Fin n, (s u).val < a + k ∨ a + 2 * k ≤ (s u).val :=
    fun u => left_endpoint_outside_right_half_D hm (hs.lt_apply u)
  rw [kappa_def, kappa_def]
  have hset : (Finset.univ.filter fun u : Fin n =>
        u < markedPos hm hs r ∧
          kMoveSeq a k hcent s i u < kMoveSeq a k hcent s i (markedPos hm hs r)) =
      (Finset.univ.filter fun u : Fin n => u < markedPos hm hs r ∧ s u < s (markedPos hm hs r)) ∪
        (if i < r then {markedPos hm hs i} else ∅) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases huM : u ∈ Finset.univ.image (markedPos hm hs)
    · rcases Finset.mem_image.mp huM with ⟨m, _, rfl⟩
      have hm_lt := m.isLt
      have hnot_s : ¬ (markedPos hm hs m < markedPos hm hs r ∧
          s (markedPos hm hs m) < s (markedPos hm hs r)) := by
        rintro ⟨h1, h2⟩
        have hmr : m < r := hj_mono.lt_iff_lt.mp h1
        simp only [Fin.lt_def, markedPos_val] at h2; omega
      simp only [hnot_s, false_or]
      constructor
      · rintro ⟨h1, h2⟩
        have hmr : m < r := hj_mono.lt_iff_lt.mp h1
        simp only [Fin.lt_def, kMoveSeq_markedPos_val] at h2
        by_cases hir : i < r
        · simp only [hir, ↓reduceIte, Finset.mem_singleton]
          have hmi : m = i := by
            by_contra hne
            split_ifs at h2 <;> simp only [Fin.lt_def] at * <;> omega
          rw [hmi]
        · simp only [hir, ↓reduceIte, Finset.notMem_empty]
          split_ifs at h2 <;> simp only [Fin.lt_def] at * <;> omega
      · intro hmem
        by_cases hir : i < r
        · simp only [hir, ↓reduceIte, Finset.mem_singleton] at hmem
          have hmi : m = i := hj_inj hmem
          subst hmi
          refine ⟨hj_mono hir, ?_⟩
          have h1 : ¬ r < m := not_lt_of_gt hir
          have h2 : r ≠ m := ne_of_gt hir
          rw [Fin.lt_def, kMoveSeq_markedPos_val, kMoveSeq_markedPos_val]
          simp only [lt_irrefl, h1, h2, ↓reduceIte]; omega
        · simp only [hir, ↓reduceIte, Finset.notMem_empty] at hmem
    · have hu_out : (s u).val < a ∨ a + 2 * k ≤ (s u).val := by
        have := hreg u; have := (mem_markedSet_iff hm hs u).not.mp huM; omega
      have hu_ne : u ≠ markedPos hm hs i :=
        fun h => huM (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hnot_sing : u ∉ (if i < r then ({markedPos hm hs i} : Finset (Fin n)) else ∅) := by
        split_ifs <;> simp [hu_ne]
      simp only [hnot_sing, or_false]
      have hsu_eq : kMoveSeq a k hcent s i u = s u := kMoveCoord_outside hcent i (by omega)
      have hsr_in : a ≤ (kMoveSeq a k hcent s i (markedPos hm hs r)).val ∧
          (kMoveSeq a k hcent s i (markedPos hm hs r)).val ≤ a + k := by
        rcases kMoveSeq_marked_mem hcent s i
            (by rw [markedPos_val]; omega :
              a ≤ (s (markedPos hm hs r)).val ∧ (s (markedPos hm hs r)).val < a + k) with h | h <;>
          exact ⟨by omega, by omega⟩
      simp only [hsu_eq, Fin.lt_def, markedPos_val]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hset, Finset.card_union_of_disjoint]
  · congr 1; split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    split_ifs at hu2 with hir
    · simp only [Finset.mem_singleton] at hu2; subst hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, markedPos_val] at hu1
      have : i.val < r.val := hir; omega
    · simp at hu2

/-- At the `r`-th marked position, `tau` shifts by `+1` for `r < i`, drops by `k - 1 - r` at
`r = i`, and is unchanged for `r > i`. -/
private theorem tau_kMoveSeq_marked {n a k : ℕ} {D D' : PlanarMatching (n + n)}
    (hm : IsKMove D D' a k) {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) (i r : Fin k) :
    tau (kMoveSeq a k hm.hcentre s i) (markedPos hm hs r) =
      if r < i then tau s (markedPos hm hs r) + 1
      else if r = i then tau s (markedPos hm hs r) - (k - 1 - r.val)
      else tau s (markedPos hm hs r) := by
  have hr := r.isLt
  have h2k : 2 * kappa s (markedPos hm hs r) ≤ a :=
    two_mul_kappa_le_a_of_marked hm hs (by rw [markedPos_val]; omega)
  rw [tau_def, tau_def, kappa_kMoveSeq_marked, kMoveSeq_markedPos_val, markedPos_val]
  rcases lt_trichotomy r i with hlt | rfl | hgt
  · have h1 : ¬ i < r := not_lt_of_gt hlt
    simp only [hlt, h1, ↓reduceIte]; omega
  · simp only [lt_irrefl, ↓reduceIte]; omega
  · have h1 : ¬ r < i := not_lt_of_gt hgt
    have h2 : r ≠ i := ne_of_gt hgt
    simp only [h1, h2, hgt, ↓reduceIte]; omega

/-- For any `s ∈ S(D)`, summing `tauProd δ (s^(i))` over `i : Fin k` multiplies `tauProd δ s`
by `[k]`. -/
private theorem sum_tauProd_kMoveSeq {R : Type*} [CommRing R] (δ : R) {n a k : ℕ}
    {D D' : PlanarMatching (n + n)} (hm : IsKMove D D' a k)
    {s : Fin n → Fin (n + n)} (hs : IsValidCapSeq D s) :
    (∑ i : Fin k, tauProd δ (kMoveSeq a k hm.hcentre s i)) =
      qInt R δ k * tauProd δ s := by
  let M : Finset (Fin n) := Finset.univ.image (markedPos hm hs)
  let b : Fin k → ℕ := fun r => tau s (markedPos hm hs r)
  have hb : ∀ r : Fin k, k - 1 - r.val ≤ b r := by
    intro r
    have h2k := two_mul_kappa_le_a_of_marked hm hs (t := markedPos hm hs r)
      (by rw [markedPos_val]; have := r.isLt; omega)
    dsimp [b]
    rw [tau_def, markedPos_val]; have := r.isLt; omega
  have hsplit_prod : ∀ f : Fin n → R,
      (∏ t : Fin n, f t) = (∏ t ∈ Mᶜ, f t) * (∏ r : Fin k, f (markedPos hm hs r)) := fun f => by
    rw [← Finset.prod_compl_mul_prod M f,
      Finset.prod_image (fun x _ y _ h => (markedPos_strictMono hm hs).injective h)]
  have hterm_eq : ∀ i : Fin k,
      tauProd δ (kMoveSeq a k hm.hcentre s i) =
        (∏ t ∈ Mᶜ, qInt R δ (tau s t)) *
          (∏ r : Fin k,
            if r < i then qInt R δ (b r + 1)
            else if r = i then qInt R δ (b r - (k - 1 - r.val))
            else qInt R δ (b r)) := by
    intro i
    rw [tauProd_def, hsplit_prod]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      rw [tau_kMoveSeq_unmarked hm hs i (Finset.mem_compl.mp ht)]
    · refine Finset.prod_congr rfl fun r _ => ?_
      rw [tau_kMoveSeq_marked hm hs i r]
      split_ifs <;> rfl
  simp_rw [hterm_eq, ← Finset.mul_sum, sum_marked_tauProd_eq δ b hb]
  rw [tauProd_def, hsplit_prod]
  ring

/-- **Proposition 6.1 (`prop:k-move`, `k`-move invariance)**:
If `D'` is obtained from `D` (on `n` strands) by a `k`-move with centre strictly in the left half
of the capform, then `[k] * coeff_n(D) = coeff_n(D')`. -/
theorem kMove_formula {R : Type*} [CommRing R] (δ : R) {n a k : ℕ}
    (h : ∀ m ∈ Finset.Icc 1 n, IsUnit (qInt R δ m))
    {D D' : PlanarMatching (n + n)} (hm : IsKMove D D' a k) :
    qInt R δ k * jwCoeff δ n D = jwCoeff δ n D' := by
  rw [jwCoeff_kMove_sum δ h hm, explicit_formula δ n h D]
  have hsum :
      (∑ s ∈ indexSet D, ∑ i : Fin k, tauProd δ (kMoveSeq a k hm.hcentre s i)) =
        ∑ s ∈ indexSet D, qInt R δ k * tauProd δ s :=
    Finset.sum_congr rfl fun s hs => sum_tauProd_kMoveSeq δ hm (mem_indexSet_iff.mp hs)
  rw [hsum, ← Finset.mul_sum]
  ring

/-- **Reflected `k`-move corollary** (for `k`-moves acting on the right half of the capform, used
in Section 8): if the vertically reflected diagrams `reflect D` and `reflect D'` are related by a
left-half `k`-move, then `[k] * coeff_n(D) = coeff_n(D')`. -/
theorem kMove_reflect_formula {R : Type*} [CommRing R] (δ : R) {n a k : ℕ}
    (h : ∀ m ∈ Finset.Icc 1 n, IsUnit (qInt R δ m))
    {D D' : PlanarMatching (n + n)}
    (hm : IsKMove (PlanarMatching.reflect (n + n) D) (PlanarMatching.reflect (n + n) D') a k) :
    qInt R δ k * jwCoeff δ n D = jwCoeff δ n D' := by
  rw [← jwCoeff_verticalReflect δ n h D, ← jwCoeff_verticalReflect δ n h D']
  exact kMove_formula δ h hm

end ProofOfProp61

end Papers.arxiv_1503_00384
