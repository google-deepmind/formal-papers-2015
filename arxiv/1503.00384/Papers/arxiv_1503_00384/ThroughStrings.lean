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

public import Papers.arxiv_1503_00384.KMoves

import Mathlib.Tactic.Ring
import PaperLib.Algebra.TemperleyLieb.CellModule
import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue

/-!
# Diagrams with `n - 2` and `n - 4` through strings (Section 8)

Section 8 of the paper computes the coefficient in `f^(n)` of a diagram with exactly two caps
and two cups, none of them nested, by combining the reduction formula (Proposition 4.1) with
`k`-moves (Proposition 6.1). Along the way it uses the coefficient of a diagram with one cap and
one cup.

Positions are numbered from `1`, as in the paper: a cap "at position `b`" joins the bottom points
`b` and `b + 1`, and a cup "at position `t`" joins the top points `t` and `t + 1`. Internally,
diagrams are constructed by gluing `TauCeti.HalfDiagram`s via `TauCeti.HalfDiagram.glue`.

## Main definitions

* `oneCapOneCup n b t`: the diagram with a cap at `b`, a cup at `t`, and `n - 2` through strings.
* `twoCapTwoCup n b₁ b₂ t₁ t₂`: the diagram with caps at `b₁ < b₂`, cups at `t₁ < t₂`, and
  `n - 4` through strings.

## Main results

* `jwCoeff_oneCapOneCup`: for `b ≤ t`, the coefficient of `oneCapOneCup n b t` is
  `[b] [n - t] / [n]`.
* `jwCoeff_oneCapOneCup_ge`: for `t ≤ b`, the coefficient of `oneCapOneCup n b t` is
  `[t] [n - b] / [n]` (by vertical reflection).
* `jwCoeff_twoCapTwoCup_reduction`: the shared Section 8 reduction equation for `b₂ ≤ t₂`.
* `jwCoeff_twoCapTwoCup`: Reznikoff's "Style 3" (`b₂ - 2 ≤ t₁`, worked out in detail in Section 8):
  `[2] [b₁] [b₂ - 1] [n - 1 - t₁] [n - t₂] / ([n] [n - 1])`.
* `jwCoeff_twoCapTwoCup_style2`: the interleaved case (`b₁ ≤ t₁ ≤ b₂ - 2`):
  `[b₁] ([t₁] [n + 1 - b₂] + [b₂] [n - 1 - t₁]) [n - t₂] / ([n] [n - 1])`.
* `jwCoeff_twoCapTwoCup_style1`: the horizontally nested case (`t₁ ≤ b₁`):
  `[t₁] ([b₁] [n + 1 - b₂] + [b₂] [n - 1 - b₁]) [n - t₂] / ([n] [n - 1])`.
-/

public section

namespace Papers.arxiv_1503_00384

open TauCeti

/-! ### Half-diagrams with zero, one, or two adjacent caps -/

section HalfDiagramBuilders

/-- A single adjacent swap `(a, a + 1)` on `Fin n` is a half-diagram. -/
private theorem swapAdj_isHalfDiagram {n : ℕ} (a : ℕ) (ha : a + 1 < n) :
    (Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩).IsHalfDiagram := by
  refine Equiv.Perm.isHalfDiagram_iff.mpr
    ⟨fun x => Equiv.swap_apply_self _ _ x, Equiv.Perm.isNoncrossingMatching_iff.mpr ?_, ?_⟩
  · intro x y hxy hyx
    have hlt : x.val < (Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩ x).val := lt_trans hxy hyx
    simp only [Equiv.swap_apply_def] at hlt hyx
    split_ifs at hlt hyx <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
  · intro x y hxy hyx
    have hlt : x.val < (Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨a + 1, ha⟩ x).val := lt_trans hxy hyx
    simp only [Equiv.swap_apply_def] at hlt hyx
    split_ifs at hlt hyx <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

/-- A half-diagram on `n` points with a single cap at 1-indexed position `b` (`{b - 1, b}`) and
`n - 2` defects. -/
private def oneCapHalf (n b : ℕ) (hb1 : 1 ≤ b) (hbn : b + 1 ≤ n) : HalfDiagram n (n - 2) :=
  let u : Fin n := ⟨b - 1, by omega⟩
  let v : Fin n := ⟨b, by omega⟩
  ⟨Equiv.swap u v, by
    have hv : v = ⟨b - 1 + 1, by omega⟩ := Fin.ext (by dsimp [v]; omega)
    rw [hv]; exact swapAdj_isHalfDiagram (b - 1) (by omega), by
    have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
    have hset : (Finset.univ.filter fun x : Fin n => Equiv.swap u v x = x) =
        Finset.univ \ {u, v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : x = u
      · subst h1; simp [huv.symm]
      · by_cases h2 : x = v
        · subst h2; simp [huv]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair huv]⟩

private theorem oneCapHalf_apply {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b + 1 ≤ n) (x : Fin n) :
    ((oneCapHalf n b hb1 hbn).val x : ℕ) =
      if x.val = b - 1 then b else if x.val = b then b - 1 else x.val := by
  simp only [oneCapHalf, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- The permutation on `Fin n` swapping `b₁ - 1 ↔ b₁` and `b₂ - 1 ↔ b₂` for `b₁ + 2 ≤ b₂`. -/
private def twoCapPerm (n b₁ b₂ : ℕ) (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2n : b₂ + 1 ≤ n) :
    Equiv.Perm (Fin n) :=
  Equiv.swap ⟨b₁ - 1, by omega⟩ ⟨b₁, by omega⟩ * Equiv.swap ⟨b₂ - 1, by omega⟩ ⟨b₂, by omega⟩

private theorem twoCapPerm_apply {n b₁ b₂ : ℕ}
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2n : b₂ + 1 ≤ n) (x : Fin n) :
    (twoCapPerm n b₁ b₂ hb1 hb12 hb2n x : ℕ) =
      if x.val = b₁ - 1 then b₁
      else if x.val = b₁ then b₁ - 1
      else if x.val = b₂ - 1 then b₂
      else if x.val = b₂ then b₂ - 1
      else x.val := by
  simp only [twoCapPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def,
    Fin.ext_iff]
  split_ifs <;> dsimp only at * <;> omega

/-- A half-diagram on `n` points with two non-nested caps at 1-indexed positions `b₁ < b₂` and
`n - 4` defects. -/
private def twoCapHalf (n b₁ b₂ : ℕ) (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2n : b₂ + 1 ≤ n) :
    HalfDiagram n (n - 4) :=
  let p := twoCapPerm n b₁ b₂ hb1 hb12 hb2n
  ⟨p, Equiv.Perm.isHalfDiagram_iff.mpr
    ⟨fun x => by
        apply Fin.ext
        rw [twoCapPerm_apply, twoCapPerm_apply]
        split_ifs <;> omega,
      Equiv.Perm.isNoncrossingMatching_iff.mpr fun x y hxy hyx => by
        have hlt : x.val < (p x).val := lt_trans hxy hyx
        simp only [Fin.lt_def, p, twoCapPerm_apply] at hxy hyx hlt
        split_ifs at hlt hyx <;> omega,
      fun x y hxy hyx => by
        have hlt : x.val < (p x).val := lt_trans hxy hyx
        simp only [Fin.lt_def, p, twoCapPerm_apply] at hxy hyx hlt
        split_ifs at hlt hyx <;> omega⟩, by
    let S : Finset (Fin n) :=
      {⟨b₁ - 1, by omega⟩, ⟨b₁, by omega⟩, ⟨b₂ - 1, by omega⟩, ⟨b₂, by omega⟩}
    have hset : (Finset.univ.filter fun x : Fin n => p x = x) = Finset.univ \ S := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      rw [twoCapPerm_apply]
      split_ifs <;> omega
    have hcardS : S.card = 4 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [Fin.ext_iff] <;> omega
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcardS]⟩

private theorem twoCapHalf_apply {n b₁ b₂ : ℕ}
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2n : b₂ + 1 ≤ n) (x : Fin n) :
    ((twoCapHalf n b₁ b₂ hb1 hb12 hb2n).val x : ℕ) =
      if x.val = b₁ - 1 then b₁
      else if x.val = b₁ then b₁ - 1
      else if x.val = b₂ - 1 then b₂
      else if x.val = b₂ then b₂ - 1
      else x.val :=
  twoCapPerm_apply hb1 hb12 hb2n x

end HalfDiagramBuilders

/-! ### General lemmas for glued half-diagrams -/

section GlueHelpers

/-- Vertical reflection of a glued matching `B.glue T` swaps the bottom and top half-diagrams. -/
private theorem reflect_glue {n k : ℕ} (B T : HalfDiagram n k) :
    PlanarMatching.reflect (n + n) (B.glue T) = T.glue B := by
  have h := TLDiagram.matching_eq_of_halves
    (D := TLDiagram.verticalReflect n n (TLDiagram.mk (B.glue T) 0))
    (E := TLDiagram.mk (T.glue B) 0)
    (by simp [← TLDiagram.topHalf_val])
    (by simp [TLDiagram.topHalf_verticalReflect_val])
  simpa [TLDiagram.matching_verticalReflect, PlanarMatching.cast_refl] using h

/-- Gluing two trivial half-diagrams gives the identity (nested) matching. -/
private theorem trivialHalfDiagram_glue_self (n : ℕ) :
    (TemperleyLiebRep.trivialHalfDiagram n).glue (TemperleyLiebRep.trivialHalfDiagram n) =
      PlanarMatching.nested n := by
  refine TLDiagram.matching_eq_of_halves
    (D := TLDiagram.mk
      ((TemperleyLiebRep.trivialHalfDiagram n).glue (TemperleyLiebRep.trivialHalfDiagram n)) 0)
    (E := TLDiagram.mk (PlanarMatching.nested n) 0) ?_ ?_
  · ext i
    simp only [HalfDiagram.bottomHalf_glue_val, TemperleyLiebRep.trivialHalfDiagram_val,
      Equiv.Perm.coe_one, id_eq]
    have hval := congrArg Fin.val
      (TLDiagram.bottomHalf_apply (TLDiagram.mk (PlanarMatching.nested n) 0) i)
    rw [coe_nested_val_apply] at hval
    have := i.isLt
    simp only [Fin.val_castAdd] at hval
    split_ifs at hval <;> omega
  · ext j
    simp only [HalfDiagram.topHalf_glue_val, TemperleyLiebRep.trivialHalfDiagram_val,
      Equiv.Perm.coe_one, id_eq]
    have hval := congrArg Fin.val
      (TLDiagram.topHalf_apply (TLDiagram.mk (PlanarMatching.nested n) 0) j)
    dsimp only at hval
    set v := ((PlanarMatching.nested n).val.val ⟨n + n - 1 - j.val, by omega⟩ : ℕ)
    have hv : v = _ := coe_nested_val_apply n ⟨n + n - 1 - j.val, by omega⟩
    have := j.isLt
    split_ifs at hval <;> dsimp only at hv hval <;> omega

/-- If an order isomorphism between two subtypes of `Fin n` has `P` holding on all points strictly
above `x`, then `e x ≤ x`. -/
private theorem orderIso_le_of_upper_tail {n : ℕ} {P Q : Fin n → Prop}
    (e : {i : Fin n // P i} ≃o {j : Fin n // Q j})
    {x : Fin n} (hx : P x) (hP : ∀ y : Fin n, x < y → P y) :
    (e ⟨x, hx⟩).val ≤ x := by
  classical
  have hcard_gt : ∀ a : Fin n, (Finset.univ.filter fun y : Fin n => a < y).card = n - 1 - a.val :=
    fun a => by
      have himg : (Finset.univ.filter fun y : Fin n => a < y).image Fin.val =
          Finset.Ioo a.val n := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, h1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ioo]
      omega
  have hP_card : (Finset.univ.filter fun y : {i : Fin n // P i} => ⟨x, hx⟩ < y).card =
      n - 1 - x.val := by
    rw [← hcard_gt x, ← Finset.card_image_of_injective _ Subtype.coe_injective]
    congr 1; ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hy => ⟨⟨y, hP y hy⟩, hy, rfl⟩⟩
  have hQ_le : (Finset.univ.filter fun z : {j : Fin n // Q j} => e ⟨x, hx⟩ < z).card ≤
      n - 1 - (e ⟨x, hx⟩).val.val := by
    rw [← hcard_gt (e ⟨x, hx⟩).val, ← Finset.card_image_of_injective _ Subtype.coe_injective]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  have heq : (Finset.univ.filter fun y : {i : Fin n // P i} => ⟨x, hx⟩ < y).card =
      (Finset.univ.filter fun z : {j : Fin n // Q j} => e ⟨x, hx⟩ < z).card := by
    rw [← Finset.card_map e.toEquiv.toEmbedding]
    congr 1; ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact e.strictMono hy,
      fun hz => ⟨e.symm z, by simpa using e.symm.strictMono hz, e.apply_symm_apply z⟩⟩
  have hxlt := x.isLt
  have helt := (e ⟨x, hx⟩).val.isLt
  rw [Fin.le_def]; omega

/-- If two subtypes of `Fin n` share the full upper tail `{y | m ≤ y}`, then any order isomorphism
between them acts as the identity on `{y | m ≤ y}`. -/
private theorem orderIso_eq_self_of_upper_tail {n m : ℕ} {P Q : Fin n → Prop}
    (e : {i : Fin n // P i} ≃o {j : Fin n // Q j})
    (hP : ∀ y : Fin n, m ≤ y.val → P y) (hQ : ∀ y : Fin n, m ≤ y.val → Q y)
    {x : Fin n} (hx : m ≤ x.val) :
    (e ⟨x, hP x hx⟩).val = x := by
  have hle := orderIso_le_of_upper_tail e (hP x hx) (fun y hy => hP y (by omega))
  have hge_symm := orderIso_le_of_upper_tail e.symm (hQ x hx) (fun y hy => hQ y (by omega))
  have hge : x ≤ (e ⟨x, hP x hx⟩).val := by
    have : e.symm ⟨x, hQ x hx⟩ ≤ ⟨x, hP x hx⟩ := hge_symm
    have hmon := e.monotone this
    rwa [e.apply_symm_apply] at hmon
  exact le_antisymm hle hge

/-- When `m - 1` is a defect of both `B` and `T`, the rightmost through strand of `B.glue T`
connects bottom `m - 1` to top `m`. -/
private theorem glue_apply_last_defect {m k : ℕ} (hm : 1 ≤ m) (B T : HalfDiagram m k)
    (hB : B.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hT : T.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩) :
    ((B.glue T).val.val ⟨m - 1, by omega⟩ : ℕ) = m := by
  have hcast : (⟨m - 1, by omega⟩ : Fin (m + m)) = (⟨m - 1, by omega⟩ : Fin m).castAdd m := rfl
  rw [hcast, HalfDiagram.glue_apply_bottom]
  simp only [hB, ↓reduceDIte]
  have hfix : (B.defectOrderIso T ⟨⟨m - 1, by omega⟩, hB⟩).val = ⟨m - 1, by omega⟩ :=
    orderIso_eq_self_of_upper_tail (m := m - 1) (B.defectOrderIso T)
      (fun y hy => by
        have := y.isLt; have : y = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega); rwa [this])
      (fun y hy => by
        have := y.isLt; have : y = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega); rwa [this])
      (le_refl _)
  rw [hfix]; dsimp only; omega

/-- Bottom-half evaluation of `insertCap (B.glue T) c` when `c < m` and `m - 1` is a defect of
both `B` and `T`. -/
private theorem bottomHalf_insertCap_glue {m k k' : ℕ} (hm : 1 ≤ m)
    (B T : HalfDiagram m k) (B' : HalfDiagram (m + 1) k') (c : Fin (m + 1)) (hc : c.val < m)
    (hBm : B.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hB'_cap1 : (B'.val c : ℕ) = c.val + 1)
    (hB'_cap2 : (B'.val ⟨c.val + 1, by omega⟩ : ℕ) = c.val)
    (hB'_lt : ∀ i : Fin (m + 1), (hi : i.val < c.val) →
      (B'.val i : ℕ) = if (B.val ⟨i.val, by omega⟩ : ℕ) < c.val
        then (B.val ⟨i.val, by omega⟩ : ℕ) else (B.val ⟨i.val, by omega⟩ : ℕ) + 2)
    (hB'_ge : ∀ i : Fin (m + 1), (hi : c.val + 2 ≤ i.val) →
      (B'.val i : ℕ) = if (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) < c.val
        then (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ)
        else (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) + 2) :
    (TLDiagram.mk (insertCap (B.glue T) c) 0).bottomHalf.val = B'.val := by
  ext i
  set v := ((insertCap (B.glue T) c).val.val (i.castAdd (m + 1)) : ℕ)
  have hbot : ((TLDiagram.mk (insertCap (B.glue T) c) 0).bottomHalf.val i : ℕ) =
      if v < m + 1 then v else i.val := by
    have h := congrArg Fin.val
      (TLDiagram.bottomHalf_apply (TLDiagram.mk (insertCap (B.glue T) c) 0) i)
    dsimp only at h; rw [h]; split_ifs <;> rfl
  rw [hbot]
  have hv : v = _ := coe_insertCap_val_apply (B.glue T) c (i.castAdd (m + 1))
  simp only [Fin.val_castAdd] at hv
  by_cases h1 : i.val < c.val
  · simp only [h1, ↓reduceDIte] at hv
    have hg := congrArg Fin.val (HalfDiagram.glue_apply_bottom B T ⟨i.val, by omega⟩)
    conv_lhs at hg => dsimp only [Fin.castAdd, Fin.castLE]
    rw [hg] at hv
    rw [hB'_lt i h1]
    by_cases hi : B.val ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩
    · simp only [hi, ↓reduceDIte] at hv
      have := (B.defectOrderIso T ⟨⟨i.val, by omega⟩, hi⟩).val.isLt
      have hhi : (B.val ⟨i.val, by omega⟩ : ℕ) = i.val := congrArg Fin.val hi
      split_ifs at hv ⊢ <;> omega
    · simp only [hi, ↓reduceDIte, Fin.val_castAdd] at hv
      have hne : B.val ⟨i.val, by omega⟩ ≠ ⟨m - 1, by omega⟩ := fun h => by
        have := B.val.injective (h.trans hBm.symm)
        have := congrArg Fin.val this; dsimp at this; omega
      have hltm : (B.val ⟨i.val, by omega⟩ : ℕ) < m - 1 := by
        have := (B.val ⟨i.val, by omega⟩).isLt
        have : (B.val ⟨i.val, by omega⟩ : ℕ) ≠ m - 1 := fun h => hne (Fin.ext h)
        omega
      split_ifs at hv ⊢ <;> omega
  · by_cases h2 : i.val < c.val + 2
    · simp only [h1, h2, ↓reduceDIte] at hv
      by_cases heq : i.val = c.val
      · have hi : i = c := Fin.ext heq
        rw [hi, hB'_cap1]; simp only [heq, ↓reduceIte] at hv
        split_ifs <;> omega
      · have hi : i = ⟨c.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi, hB'_cap2]; simp only [heq, ↓reduceIte] at hv
        split_ifs <;> omega
    · simp only [h1, h2, ↓reduceDIte] at hv
      have hg := congrArg Fin.val
        (HalfDiagram.glue_apply_bottom B T ⟨i.val - 2, by have := i.isLt; omega⟩)
      conv_lhs at hg => dsimp only [Fin.castAdd, Fin.castLE]
      rw [hg] at hv
      rw [hB'_ge i (by omega)]
      by_cases hi : B.val ⟨i.val - 2, by have := i.isLt; omega⟩ =
          ⟨i.val - 2, by have := i.isLt; omega⟩
      · simp only [hi, ↓reduceDIte] at hv
        have := (B.defectOrderIso T ⟨⟨i.val - 2, by have := i.isLt; omega⟩, hi⟩).val.isLt
        have hhi : (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) = i.val - 2 :=
          congrArg Fin.val hi
        split_ifs at hv ⊢ <;> omega
      · simp only [hi, ↓reduceDIte, Fin.val_castAdd] at hv
        have hne : B.val ⟨i.val - 2, by have := i.isLt; omega⟩ ≠ ⟨m - 1, by omega⟩ := fun h => by
          have := B.val.injective (h.trans hBm.symm)
          have := congrArg Fin.val this; dsimp at this; have := i.isLt; omega
        have hltm : (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) < m - 1 := by
          have := (B.val ⟨i.val - 2, by have := i.isLt; omega⟩).isLt
          have : (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) ≠ m - 1 :=
            fun h => hne (Fin.ext h)
          omega
        split_ifs at hv ⊢ <;> omega

/-- Top-half evaluation of `insertCap (B.glue T) c` when `c < m` and `m - 1` is a defect of both
`B` and `T`: it adjoins the rightmost cup `(m - 1, m)` to `T`. -/
private theorem topHalf_insertCap_glue {m k k' : ℕ} (hm : 1 ≤ m)
    (B T : HalfDiagram m k) (T' : HalfDiagram (m + 1) k') (c : Fin (m + 1)) (hc : c.val < m)
    (hBm : B.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hTm : T.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hT'_lt : ∀ j : Fin (m + 1), (hj : j.val < m - 1) →
      (T'.val j : ℕ) = (T.val ⟨j.val, by omega⟩ : ℕ))
    (hT'_cup1 : (T'.val ⟨m - 1, by omega⟩ : ℕ) = m)
    (hT'_cup2 : (T'.val ⟨m, by omega⟩ : ℕ) = m - 1) :
    (TLDiagram.mk (insertCap (B.glue T) c) 0).topHalf.val = T'.val := by
  have hlast := glue_apply_last_defect hm B T hBm hTm
  have hlast' : ((B.glue T).val.val ⟨m, by omega⟩ : ℕ) = m - 1 := by
    have h1 : (B.glue T).val.val ⟨m - 1, by omega⟩ = ⟨m, by omega⟩ := Fin.ext hlast
    have h2 := congrArg (B.glue T).val.val h1
    rw [(B.glue T).val.apply_apply] at h2
    exact (congrArg Fin.val h2).symm
  ext j
  have hj := j.isLt
  set v := ((insertCap (B.glue T) c).val.val ⟨m + 1 + (m + 1) - 1 - j.val, by omega⟩ : ℕ)
  have htop : ((TLDiagram.mk (insertCap (B.glue T) c) 0).topHalf.val j : ℕ) =
      if m + 1 ≤ v then m + 1 + (m + 1) - 1 - v else j.val := by
    have h := congrArg Fin.val
      (TLDiagram.topHalf_apply (TLDiagram.mk (insertCap (B.glue T) c) 0) j)
    dsimp only at h; rw [h]; split_ifs <;> rfl
  rw [htop]
  have hv : v = _ := coe_insertCap_val_apply (B.glue T) c ⟨m + 1 + (m + 1) - 1 - j.val, by omega⟩
  have hnot1 : ¬ (m + 1 + (m + 1) - 1 - j.val < c.val) := by omega
  have hnot2 : ¬ (m + 1 + (m + 1) - 1 - j.val < c.val + 2) := by omega
  simp only [hnot1, hnot2, ↓reduceDIte] at hv
  by_cases hjm : j.val = m
  · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
    have harg : (⟨m + 1 + (m + 1) - 1 - j.val - 2, by omega⟩ : Fin (m + m)) =
        ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [harg, hlast] at hv
    rw [hj_eq, hT'_cup2]
    split_ifs at hv ⊢ <;> omega
  · by_cases hjm1 : j.val = m - 1
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext hjm1
      have harg : (⟨m + 1 + (m + 1) - 1 - j.val - 2, by omega⟩ : Fin (m + m)) =
          ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [harg, hlast'] at hv
      rw [hj_eq, hT'_cup1]
      split_ifs at hv ⊢ <;> omega
    · have harg : (⟨m + 1 + (m + 1) - 1 - j.val - 2, by omega⟩ : Fin (m + m)) =
          ⟨m + m - 1 - (⟨j.val, by omega⟩ : Fin m).val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hg := congrArg Fin.val (HalfDiagram.glue_apply_top B T ⟨j.val, by omega⟩)
      rw [harg, hg] at hv
      rw [hT'_lt j (by omega)]
      by_cases hjT : T.val ⟨j.val, by omega⟩ = ⟨j.val, by omega⟩
      · simp only [hjT, ↓reduceDIte, Fin.val_castAdd] at hv
        have hne : ((B.defectOrderIso T).symm ⟨⟨j.val, by omega⟩, hjT⟩).val ≠
            ⟨m - 1, by omega⟩ := fun h => by
          have h1 := congrArg (B.defectOrderIso T)
            (Subtype.ext h : (B.defectOrderIso T).symm ⟨⟨j.val, by omega⟩, hjT⟩ =
              ⟨⟨m - 1, by omega⟩, hBm⟩)
          rw [(B.defectOrderIso T).apply_symm_apply] at h1
          have hfix : (B.defectOrderIso T ⟨⟨m - 1, by omega⟩, hBm⟩).val = ⟨m - 1, by omega⟩ :=
            orderIso_eq_self_of_upper_tail (m := m - 1) (B.defectOrderIso T)
              (fun y hy => by
                have := y.isLt; have : y = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [this])
              (fun y hy => by
                have := y.isLt; have : y = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [this])
              (le_refl _)
          have := congrArg (fun u => u.val.val) h1
          rw [hfix] at this; dsimp at this; omega
        have hltm : ((B.defectOrderIso T).symm ⟨⟨j.val, by omega⟩, hjT⟩).val.val < m - 1 := by
          have := ((B.defectOrderIso T).symm ⟨⟨j.val, by omega⟩, hjT⟩).val.isLt
          have : ((B.defectOrderIso T).symm ⟨⟨j.val, by omega⟩, hjT⟩).val.val ≠ m - 1 :=
            fun h => hne (Fin.ext h)
          omega
        have hhj : (T.val ⟨j.val, by omega⟩ : ℕ) = j.val := congrArg Fin.val hjT
        split_ifs at hv ⊢ <;> omega
      · simp only [hjT, ↓reduceDIte] at hv
        have hne : T.val ⟨j.val, by omega⟩ ≠ ⟨m - 1, by omega⟩ := fun h => by
          have := T.val.injective (h.trans hTm.symm)
          have := congrArg Fin.val this; dsimp at this; omega
        have hltm : (T.val ⟨j.val, by omega⟩ : ℕ) < m - 1 := by
          have := (T.val ⟨j.val, by omega⟩).isLt
          have : (T.val ⟨j.val, by omega⟩ : ℕ) ≠ m - 1 := fun h => hne (Fin.ext h)
          omega
        split_ifs at hv ⊢ <;> omega

/-- Inserting a cap at position `c < m` into `B.glue T` (when `m - 1` is a defect of both `B`
and `T`) produces `B'.glue T'`, where `B'` inserts cap `(c, c + 1)` into `B` and `T'` adjoins
the rightmost cup `(m - 1, m)` to `T`. -/
private theorem insertCap_glue {m k k' : ℕ} (hm : 1 ≤ m)
    (B T : HalfDiagram m k) (B' T' : HalfDiagram (m + 1) k') (c : Fin (m + 1)) (hc : c.val < m)
    (hBm : B.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hTm : T.val ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hB'_cap1 : (B'.val c : ℕ) = c.val + 1)
    (hB'_cap2 : (B'.val ⟨c.val + 1, by omega⟩ : ℕ) = c.val)
    (hB'_lt : ∀ i : Fin (m + 1), (hi : i.val < c.val) →
      (B'.val i : ℕ) = if (B.val ⟨i.val, by omega⟩ : ℕ) < c.val
        then (B.val ⟨i.val, by omega⟩ : ℕ) else (B.val ⟨i.val, by omega⟩ : ℕ) + 2)
    (hB'_ge : ∀ i : Fin (m + 1), (hi : c.val + 2 ≤ i.val) →
      (B'.val i : ℕ) = if (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) < c.val
        then (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ)
        else (B.val ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) + 2)
    (hT'_lt : ∀ j : Fin (m + 1), (hj : j.val < m - 1) →
      (T'.val j : ℕ) = (T.val ⟨j.val, by omega⟩ : ℕ))
    (hT'_cup1 : (T'.val ⟨m - 1, by omega⟩ : ℕ) = m)
    (hT'_cup2 : (T'.val ⟨m, by omega⟩ : ℕ) = m - 1) :
    insertCap (B.glue T) c = B'.glue T' :=
  TLDiagram.matching_eq_of_halves
    (D := TLDiagram.mk (insertCap (B.glue T) c) 0)
    (E := TLDiagram.mk (B'.glue T') 0)
    (by rw [HalfDiagram.bottomHalf_glue_val]
        exact bottomHalf_insertCap_glue hm B T B' c hc hBm hB'_cap1 hB'_cap2 hB'_lt hB'_ge)
    (by rw [HalfDiagram.topHalf_glue_val]
        exact topHalf_insertCap_glue hm B T T' c hc hBm hTm hT'_lt hT'_cup1 hT'_cup2)

/-- Every half-diagram permutation is an involution: `T a = b` implies `T b = a`. -/
private theorem halfDiagram_apply_symm {n k : ℕ} (T : HalfDiagram n k) {a b : Fin n}
    (h : T.val a = b) : T.val b = a := by
  have hinv := (Equiv.Perm.isHalfDiagram_iff.mp T.property.left).left
  have := congrArg T.val h
  rw [hinv] at this
  exact this.symm

/-- Order isomorphism between the defects of `T_last` (which caps `(n - 2, n - 1)`) and `T`
(which caps `(t - 1, t)` and agrees with `T_last` below `t - 1`): fixes points `< t - 1` and
shifts `[t - 1, n - 3]` by `+2` onto `[t + 1, n - 1]`. -/
private def shiftRightCapDefectIso {n t k : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 ≤ n)
    (T_last T : HalfDiagram n k)
    (hTlast_lt : ∀ x : Fin n, x.val < t - 1 → T_last.val x = T.val x)
    (hTlast_mid : ∀ x : Fin n, t - 1 ≤ x.val → x.val < n - 2 → T_last.val x = x)
    (hTlast_cap : T_last.val ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩)
    (hT_cap : T.val ⟨t - 1, by omega⟩ = ⟨t, by omega⟩)
    (hT_hi : ∀ x : Fin n, t + 1 ≤ x.val → T.val x = x) :
    {i : Fin n // T_last.val i = i} ≃o {i : Fin n // T.val i = i} :=
  have hTlast_cap' : T_last.val ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ :=
    halfDiagram_apply_symm T_last hTlast_cap
  have hT_cap' : T.val ⟨t, by omega⟩ = ⟨t - 1, by omega⟩ :=
    halfDiagram_apply_symm T hT_cap
  { toFun := fun i =>
      if h : i.val.val < t - 1 then
        ⟨i.val, by rw [← hTlast_lt i.val h, i.property]⟩
      else
        ⟨⟨i.val.val + 2, by
            have hne1 : i.val.val ≠ n - 2 := fun heq => by
              have hi : i.val = ⟨n - 2, by omega⟩ := Fin.ext heq
              have := i.property; rw [hi, hTlast_cap] at this
              have := congrArg Fin.val this; dsimp at this; omega
            have hne2 : i.val.val ≠ n - 1 := fun heq => by
              have hi : i.val = ⟨n - 1, by omega⟩ := Fin.ext heq
              have := i.property; rw [hi, hTlast_cap'] at this
              have := congrArg Fin.val this; dsimp at this; omega
            have := i.val.isLt; omega⟩,
          hT_hi _ (by dsimp; omega)⟩
    invFun := fun j =>
      if h : j.val.val < t - 1 then
        ⟨j.val, by rw [hTlast_lt j.val h, j.property]⟩
      else
        have hne1 : j.val.val ≠ t - 1 := fun heq => by
          have hj : j.val = ⟨t - 1, by omega⟩ := Fin.ext heq
          have := j.property; rw [hj, hT_cap] at this
          have := congrArg Fin.val this; dsimp at this; omega
        have hne2 : j.val.val ≠ t := fun heq => by
          have hj : j.val = ⟨t, by omega⟩ := Fin.ext heq
          have := j.property; rw [hj, hT_cap'] at this
          have := congrArg Fin.val this; dsimp at this; omega
        ⟨⟨j.val.val - 2, by have := j.val.isLt; omega⟩,
          hTlast_mid _ (by dsimp; omega) (by have := j.val.isLt; dsimp; omega)⟩
    left_inv := fun i => by
      apply Subtype.ext; apply Fin.ext
      by_cases h : i.val.val < t - 1
      · simp [h]
      · simp only [h, ↓reduceDIte, show ¬ (i.val.val + 2 < t - 1) by omega]; omega
    right_inv := fun j => by
      apply Subtype.ext; apply Fin.ext
      by_cases h : j.val.val < t - 1
      · simp [h]
      · have hne1 : j.val.val ≠ t - 1 := fun heq => by
          have hj : j.val = ⟨t - 1, by omega⟩ := Fin.ext heq
          have := j.property; rw [hj, hT_cap] at this
          have := congrArg Fin.val this; dsimp at this; omega
        have hne2 : j.val.val ≠ t := fun heq => by
          have hj : j.val = ⟨t, by omega⟩ := Fin.ext heq
          have := j.property; rw [hj, hT_cap'] at this
          have := congrArg Fin.val this; dsimp at this; omega
        simp only [h, ↓reduceDIte, show ¬ (j.val.val - 2 < t - 1) by omega]; omega
    map_rel_iff' := fun {i₁ i₂} => by
      rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩
      simp only [Equiv.coe_fn_mk]
      split_ifs <;> simp only [Subtype.mk_le_mk, Fin.le_def] <;> constructor <;> intro _ <;> omega }

/-- Under the upper-tail hypotheses of `isKMove_glue_shiftRightCap`, any fixed point `j ≤ t` of
`B` maps under `(T.defectOrderIso B).symm` to a point strictly below `t - 1`. -/
private theorem defectOrderIso_symm_lt_of_cap {n t k : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 ≤ n)
    (B T : HalfDiagram n k)
    (hB : ∀ x : Fin n, t + 1 ≤ x.val → B.val x = x)
    (hT_cap : T.val ⟨t - 1, by omega⟩ = ⟨t, by omega⟩)
    (hT_hi : ∀ x : Fin n, t + 1 ≤ x.val → T.val x = x)
    {j : Fin n} (hj : B.val j = j) (hjt : j.val ≤ t) :
    ((T.defectOrderIso B).symm ⟨j, hj⟩).val.val < t - 1 := by
  have hT_cap' : T.val ⟨t, by omega⟩ = ⟨t - 1, by omega⟩ := halfDiagram_apply_symm T hT_cap
  by_contra hge
  set u := (T.defectOrderIso B).symm ⟨j, hj⟩
  have hne1 : u.val.val ≠ t - 1 := fun heq => by
    have hu : u.val = ⟨t - 1, by omega⟩ := Fin.ext heq
    have := u.property; rw [hu, hT_cap] at this
    have := congrArg Fin.val this; dsimp at this; omega
  have hne2 : u.val.val ≠ t := fun heq => by
    have hu : u.val = ⟨t, by omega⟩ := Fin.ext heq
    have := u.property; rw [hu, hT_cap'] at this
    have := congrArg Fin.val this; dsimp at this; omega
  have hgt : t + 1 ≤ u.val.val := by omega
  have h1 : T.defectOrderIso B u = ⟨j, hj⟩ := (T.defectOrderIso B).apply_symm_apply ⟨j, hj⟩
  have h2 : (T.defectOrderIso B u).val.val = u.val.val :=
    congrArg Fin.val (orderIso_eq_self_of_upper_tail (T.defectOrderIso B) hT_hi hB hgt)
  have h3 : (T.defectOrderIso B u).val.val = j.val := congrArg (fun z => z.val.val) h1
  omega

/-- Central-block matching identity (`hD_block`) for `isKMove_glue_shiftRightCap`. -/
private theorem isKMove_glue_shiftRightCap_block {n t k : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 ≤ n)
    (B T_last T : HalfDiagram n k)
    (hB : ∀ x : Fin n, t + 1 ≤ x.val → B.val x = x)
    (hTlast_lt : ∀ x : Fin n, x.val < t - 1 → T_last.val x = T.val x)
    (hTlast_mid : ∀ x : Fin n, t - 1 ≤ x.val → x.val < n - 2 → T_last.val x = x)
    (hTlast_cap : T_last.val ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩)
    (hT_cap : T.val ⟨t - 1, by omega⟩ = ⟨t, by omega⟩)
    (hT_hi : ∀ x : Fin n, t + 1 ≤ x.val → T.val x = x)
    {x : Fin (n + n)} (hx1 : t - 1 ≤ x.val) (hx2 : x.val < t - 1 + 2 * (n - t)) :
    ((T_last.glue B).val.val x : ℕ) = t - 1 + (t - 1 + 2 * (n - t) - 1) - x.val := by
  have hTlast_cap' : T_last.val ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ :=
    halfDiagram_apply_symm T_last hTlast_cap
  let e := shiftRightCapDefectIso ht1 htn T_last T hTlast_lt hTlast_mid hTlast_cap hT_cap hT_hi
  have hiso : T_last.defectOrderIso B = e.trans (T.defectOrderIso B) := Subsingleton.elim _ _
  have hiso_symm : (T_last.defectOrderIso B).symm = (T.defectOrderIso B).symm.trans e.symm := by
    rw [hiso]; rfl
  by_cases hxn : x.val < n
  · have hg := congrArg Fin.val (HalfDiagram.glue_apply_bottom T_last B ⟨x.val, hxn⟩)
    have hx_eq : (⟨x.val, hxn⟩ : Fin n).castAdd n = x := Fin.ext rfl
    rw [hx_eq] at hg; rw [hg]
    by_cases hmid : x.val < n - 2
    · have hfix := hTlast_mid ⟨x.val, hxn⟩ hx1 hmid
      simp only [hfix, ↓reduceDIte, hiso, OrderIso.trans_apply]
      have hnot : ¬ (x.val < t - 1) := by omega
      have he_val : e ⟨⟨x.val, hxn⟩, hfix⟩ =
          ⟨⟨x.val + 2, by omega⟩, hT_hi _ (by dsimp; omega)⟩ :=
        Subtype.ext (Fin.ext (by simp [e, shiftRightCapDefectIso, hnot]))
      rw [he_val,
        orderIso_eq_self_of_upper_tail (T.defectOrderIso B) hT_hi hB (by dsimp; omega)]
      dsimp; omega
    · by_cases h1 : x.val = n - 2
      · have hx' : (⟨x.val, hxn⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hne : T_last.val ⟨x.val, hxn⟩ ≠ ⟨x.val, hxn⟩ := by
          rw [hx', hTlast_cap]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceDIte, Fin.val_castAdd]; rw [hx', hTlast_cap]; dsimp; omega
      · have hx' : (⟨x.val, hxn⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hne : T_last.val ⟨x.val, hxn⟩ ≠ ⟨x.val, hxn⟩ := by
          rw [hx', hTlast_cap']; intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne, ↓reduceDIte, Fin.val_castAdd]; rw [hx', hTlast_cap']; dsimp; omega
  · let j : Fin n := ⟨n + n - 1 - x.val, by omega⟩
    have hg := congrArg Fin.val (HalfDiagram.glue_apply_top T_last B j)
    have hx_eq : (⟨n + n - 1 - j.val, by omega⟩ : Fin (n + n)) = x :=
      Fin.ext (by dsimp [j]; omega)
    have hjB : B.val j = j := hB j (by dsimp [j]; omega)
    rw [hx_eq] at hg; rw [hg]
    simp only [hjB, ↓reduceDIte, Fin.val_castAdd, hiso_symm, OrderIso.trans_apply]
    have hs : (T.defectOrderIso B).symm ⟨j, hjB⟩ = ⟨j, hT_hi j (by dsimp [j]; omega)⟩ :=
      Subtype.ext
        (orderIso_eq_self_of_upper_tail (T.defectOrderIso B).symm hB hT_hi (by dsimp [j]; omega))
    rw [hs]
    have hnot : ¬ (j.val < t - 1) := by dsimp [j]; omega
    have he_inv : (e.symm ⟨j, hT_hi j (by dsimp [j]; omega)⟩).val.val = j.val - 2 := by
      simp [e, shiftRightCapDefectIso, hnot]
    rw [he_inv]; dsimp [j]; omega

/-- Outside-block agreement (`houtside`) for `isKMove_glue_shiftRightCap`. -/
private theorem isKMove_glue_shiftRightCap_outside {n t k : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 ≤ n)
    (B T_last T : HalfDiagram n k)
    (hB : ∀ x : Fin n, t + 1 ≤ x.val → B.val x = x)
    (hTlast_lt : ∀ x : Fin n, x.val < t - 1 → T_last.val x = T.val x)
    (hTlast_mid : ∀ x : Fin n, t - 1 ≤ x.val → x.val < n - 2 → T_last.val x = x)
    (hTlast_cap : T_last.val ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩)
    (hT_cap : T.val ⟨t - 1, by omega⟩ = ⟨t, by omega⟩)
    (hT_hi : ∀ x : Fin n, t + 1 ≤ x.val → T.val x = x)
    {x : Fin (n + n)} (hx : x.val < t - 1 ∨ t - 1 + 2 * (n - t) ≤ x.val) :
    (T.glue B).val.val x = (T_last.glue B).val.val x := by
  let e := shiftRightCapDefectIso ht1 htn T_last T hTlast_lt hTlast_mid hTlast_cap hT_cap hT_hi
  have hiso : T_last.defectOrderIso B = e.trans (T.defectOrderIso B) := Subsingleton.elim _ _
  have hiso_symm : (T_last.defectOrderIso B).symm = (T.defectOrderIso B).symm.trans e.symm := by
    rw [hiso]; rfl
  rcases hx with hxlo | hxhi
  · have hcast : x = (⟨x.val, by omega⟩ : Fin n).castAdd n := Fin.ext rfl
    rw [hcast, HalfDiagram.glue_apply_bottom, HalfDiagram.glue_apply_bottom]
    have heq := hTlast_lt ⟨x.val, by omega⟩ hxlo
    by_cases hfix : T.val ⟨x.val, by omega⟩ = ⟨x.val, by omega⟩
    · have hfix' : T_last.val ⟨x.val, by omega⟩ = ⟨x.val, by omega⟩ := by rw [heq, hfix]
      simp only [hfix, hfix', ↓reduceDIte, hiso, OrderIso.trans_apply]
      have he_eq : e ⟨⟨x.val, by omega⟩, hfix'⟩ = ⟨⟨x.val, by omega⟩, hfix⟩ :=
        Subtype.ext (Fin.ext (by simp [e, shiftRightCapDefectIso, hxlo]))
      apply Fin.ext; dsimp only
      rw [congrArg (fun z => (T.defectOrderIso B z).val.val) he_eq]
    · simp only [hfix, ↓reduceDIte, heq]
  · let j : Fin n := ⟨n + n - 1 - x.val, by omega⟩
    have hx_eq : x = ⟨n + n - 1 - j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    rw [hx_eq, HalfDiagram.glue_apply_top, HalfDiagram.glue_apply_top]
    by_cases hjB : B.val j = j
    · simp only [hjB, ↓reduceDIte, hiso_symm, OrderIso.trans_apply]
      have hlt : ((T.defectOrderIso B).symm ⟨j, hjB⟩).val.val < t - 1 :=
        defectOrderIso_symm_lt_of_cap ht1 htn B T hB hT_cap hT_hi hjB (by dsimp [j]; omega)
      have he_eq : (e.symm ((T.defectOrderIso B).symm ⟨j, hjB⟩)).val =
          ((T.defectOrderIso B).symm ⟨j, hjB⟩).val :=
        Fin.ext (by simp [e, shiftRightCapDefectIso, hlt])
      rw [he_eq]
    · simp only [hjB, ↓reduceDIte]

/-- General `k`-move lemma for glued half-diagrams: if `B` fixes `[t + 1, n - 1]`, `T_last` agrees
with `T` below `t - 1`, fixes `[t - 1, n - 3]`, and caps `(n - 2, n - 1)`, while `T` caps
`(t - 1, t)` and fixes `[t + 1, n - 1]`, then `T.glue B` is obtained from `T_last.glue B` by an
`(n - t)`-move at `t - 1`. -/
private theorem isKMove_glue_shiftRightCap {n t k : ℕ} (ht1 : 1 ≤ t) (htn : t + 1 ≤ n)
    (B T_last T : HalfDiagram n k)
    (hB : ∀ x : Fin n, t + 1 ≤ x.val → B.val x = x)
    (hTlast_lt : ∀ x : Fin n, x.val < t - 1 → T_last.val x = T.val x)
    (hTlast_mid : ∀ x : Fin n, t - 1 ≤ x.val → x.val < n - 2 → T_last.val x = x)
    (hTlast_cap : T_last.val ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩)
    (hT_cap : T.val ⟨t - 1, by omega⟩ = ⟨t, by omega⟩)
    (hT_hi : ∀ x : Fin n, t + 1 ≤ x.val → T.val x = x) :
    IsKMove (T_last.glue B) (T.glue B) (t - 1) (n - t) := by
  have hT_cap' : T.val ⟨t, by omega⟩ = ⟨t - 1, by omega⟩ := halfDiagram_apply_symm T hT_cap
  refine ⟨by omega, by omega,
    fun x hx1 hx2 => isKMove_glue_shiftRightCap_block ht1 htn B T_last T
      hB hTlast_lt hTlast_mid hTlast_cap hT_cap hT_hi hx1 hx2,
    ?_, ?_, ?_,
    fun x hx => isKMove_glue_shiftRightCap_outside ht1 htn B T_last T
      hB hTlast_lt hTlast_mid hTlast_cap hT_cap hT_hi hx⟩
  · -- `hD'_cap`
    have hg := congrArg Fin.val (HalfDiagram.glue_apply_bottom T B ⟨t - 1, by omega⟩)
    have hne : T.val ⟨t - 1, by omega⟩ ≠ ⟨t - 1, by omega⟩ := by
      rw [hT_cap]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    conv_lhs at hg => dsimp only [Fin.castAdd, Fin.castLE]
    rw [hg]; simp only [hne, ↓reduceDIte, Fin.val_castAdd]; rw [hT_cap]; dsimp; omega
  · -- `hD'_cap_symm`
    have hg := congrArg Fin.val (HalfDiagram.glue_apply_bottom T B ⟨t, by omega⟩)
    have hx_eq : (⟨t, by omega⟩ : Fin n).castAdd n = ⟨t - 1 + 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castAdd]; omega)
    rw [hx_eq] at hg; rw [hg]
    have hne : T.val ⟨t, by omega⟩ ≠ ⟨t, by omega⟩ := by
      rw [hT_cap']; intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [hne, ↓reduceDIte, Fin.val_castAdd]; rw [hT_cap']
  · -- `hD'_nested`: `t + 1 ≤ x < 2n - t - 1`
    intro x hx1 hx2
    by_cases hxn : x.val < n
    · have hg := congrArg Fin.val (HalfDiagram.glue_apply_bottom T B ⟨x.val, hxn⟩)
      have hx_eq : (⟨x.val, hxn⟩ : Fin n).castAdd n = x := Fin.ext rfl
      rw [hx_eq] at hg; rw [hg]
      have hfix := hT_hi ⟨x.val, hxn⟩ (by dsimp; omega)
      simp only [hfix, ↓reduceDIte]
      rw [orderIso_eq_self_of_upper_tail (T.defectOrderIso B) hT_hi hB (by dsimp; omega)]
      dsimp; omega
    · let j : Fin n := ⟨n + n - 1 - x.val, by omega⟩
      have hg := congrArg Fin.val (HalfDiagram.glue_apply_top T B j)
      have hx_eq : (⟨n + n - 1 - j.val, by omega⟩ : Fin (n + n)) = x :=
        Fin.ext (by dsimp [j]; omega)
      have hjB : B.val j = j := hB j (by dsimp [j]; omega)
      rw [hx_eq] at hg; rw [hg]
      simp only [hjB, ↓reduceDIte, Fin.val_castAdd]
      rw [orderIso_eq_self_of_upper_tail (T.defectOrderIso B).symm hB hT_hi (by dsimp [j]; omega)]
      dsimp [j]; omega

end GlueHelpers

/-! ### Diagrams with `n - 2` through strings (1 cap, 1 cup) -/

section OneCapOneCup

/-- The diagram on `n` strands with a single cap at 1-indexed position `b` (`{b - 1, b}`), a
single cup at 1-indexed position `t` (`{t - 1, t}` on the top), and `n - 2` through strings. -/
def oneCapOneCup (n b t : ℕ) (hb1 : 1 ≤ b) (hbn : b + 1 ≤ n)
    (ht1 : 1 ≤ t) (htn : t + 1 ≤ n) : PlanarMatching (n + n) :=
  (oneCapHalf n b hb1 hbn).glue (oneCapHalf n t ht1 htn)

/-- Vertically reflecting `oneCapOneCup n b t` swaps the cap and cup positions `b` and `t`. -/
theorem reflect_oneCapOneCup (n b t : ℕ) (hb1 : 1 ≤ b) (hbn : b + 1 ≤ n)
    (ht1 : 1 ≤ t) (htn : t + 1 ≤ n) :
    PlanarMatching.reflect (n + n) (oneCapOneCup n b t hb1 hbn ht1 htn) =
      oneCapOneCup n t b ht1 htn hb1 hbn :=
  reflect_glue (oneCapHalf n b hb1 hbn) (oneCapHalf n t ht1 htn)

/-- When the cup is at the far right (`t = n - 1`), `oneCapOneCup (m + 1) b m` coincides with
`singleRightCup (m + 1) ⟨b - 1, _⟩`. -/
private theorem oneCapOneCup_eq_singleRightCup (m b : ℕ) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    oneCapOneCup (m + 1) b m hb1 (by omega) (by omega) (by omega) =
      singleRightCup (m + 1) ⟨b - 1, by omega⟩ := by
  rw [singleRightCup_eq_insertCap_nested, ← trivialHalfDiagram_glue_self m]
  exact (insertCap_glue (by omega)
    (TemperleyLiebRep.trivialHalfDiagram m) (TemperleyLiebRep.trivialHalfDiagram m)
    (oneCapHalf (m + 1) b hb1 (by omega)) (oneCapHalf (m + 1) m (by omega) (by omega))
    ⟨b - 1, by omega⟩ (by dsimp; omega) (by simp) (by simp)
    (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega)
    (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega)
    (fun i hi => by
      rw [oneCapHalf_apply]
      simp only [TemperleyLiebRep.trivialHalfDiagram_val, Equiv.Perm.coe_one, id_eq]
      dsimp only at hi ⊢
      simp only [hi, ↓reduceIte]; split_ifs <;> omega)
    (fun i hi => by
      rw [oneCapHalf_apply]
      simp only [TemperleyLiebRep.trivialHalfDiagram_val, Equiv.Perm.coe_one, id_eq]
      dsimp only at hi ⊢
      simp only [show ¬ (i.val - 2 < b - 1) by omega, ↓reduceIte]; split_ifs <;> omega)
    (fun j hj => by
      rw [oneCapHalf_apply]
      simp only [TemperleyLiebRep.trivialHalfDiagram_val, Equiv.Perm.coe_one, id_eq]
      split_ifs <;> omega)
    (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega)
    (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega)).symm

/-- For `b ≤ t` and `t + 1 ≤ n`, vertically reflecting `oneCapOneCup n b (n - 1)` and
`oneCapOneCup n b t` produces a left-half `(n - t)`-move at `a = t - 1`. -/
theorem isKMove_reflect_oneCapOneCup (n b t : ℕ) (hb1 : 1 ≤ b) (hbt : b ≤ t)
    (htn : t + 1 ≤ n) :
    IsKMove
      (PlanarMatching.reflect (n + n)
        (oneCapOneCup n b (n - 1) hb1 (by omega) (by omega) (by omega)))
      (PlanarMatching.reflect (n + n) (oneCapOneCup n b t hb1 (by omega) (by omega) htn))
      (t - 1) (n - t) := by
  rw [reflect_oneCapOneCup, reflect_oneCapOneCup]
  exact isKMove_glue_shiftRightCap (by omega) htn
    (oneCapHalf n b hb1 (by omega))
    (oneCapHalf n (n - 1) (by omega) (by omega))
    (oneCapHalf n t (by omega) htn)
    (fun x hx => Fin.ext (by rw [oneCapHalf_apply]; split_ifs <;> omega))
    (fun x hx => Fin.ext (by rw [oneCapHalf_apply, oneCapHalf_apply]; split_ifs <;> omega))
    (fun x hx1 hx2 => Fin.ext (by rw [oneCapHalf_apply]; split_ifs <;> omega))
    (Fin.ext (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega))
    (Fin.ext (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega))
    (fun x hx => Fin.ext (by rw [oneCapHalf_apply]; split_ifs <;> omega))

/-- **Coefficient of a diagram with `n - 2` through strings (`b ≤ t`)**:
For `1 ≤ b ≤ t` and `t + 1 ≤ n`,
`coeff_n(oneCapOneCup n b t) = ([b] * [n - t]) / [n]`. -/
theorem jwCoeff_oneCapOneCup {R : Type*} [CommRing R] (δ : R) {n b t : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (hb1 : 1 ≤ b) (hbt : b ≤ t) (htn : t + 1 ≤ n) :
    jwCoeff δ n (oneCapOneCup n b t hb1 (by omega) (by omega) htn) =
      qInt R δ b * qInt R δ (n - t) * Ring.inverse (qInt R δ n) := by
  have hk := kMove_reflect_formula δ h (isKMove_reflect_oneCapOneCup n b t hb1 hbt htn)
  rw [← hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have heq : oneCapOneCup (m + 1) b (m + 1 - 1) hb1 (by omega) (by omega) (by omega) =
      singleRightCup (m + 1) ⟨b - 1, by omega⟩ :=
    oneCapOneCup_eq_singleRightCup m b hb1 (by omega)
  rw [heq, jwCoeff_singleRightCup δ m h ⟨b - 1, by omega⟩]
  have hb_eq : (⟨b - 1, by omega⟩ : Fin (m + 1)).val + 1 = b := by dsimp; omega
  rw [hb_eq]
  ring

/-- **Coefficient of a diagram with `n - 2` through strings (`t ≤ b`)**:
For `1 ≤ t ≤ b` and `b + 1 ≤ n`,
`coeff_n(oneCapOneCup n b t) = ([t] * [n - b]) / [n]`, obtained from `jwCoeff_oneCapOneCup` by
vertical reflection. -/
theorem jwCoeff_oneCapOneCup_ge {R : Type*} [CommRing R] (δ : R) {n b t : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (ht1 : 1 ≤ t) (htb : t ≤ b) (hbn : b + 1 ≤ n) :
    jwCoeff δ n (oneCapOneCup n b t (by omega) hbn ht1 (by omega)) =
      qInt R δ t * qInt R δ (n - b) * Ring.inverse (qInt R δ n) := by
  rw [← jwCoeff_verticalReflect δ n h, reflect_oneCapOneCup]
  exact jwCoeff_oneCapOneCup δ h ht1 htb hbn

end OneCapOneCup

/-! ### Section 8: Diagrams with `n - 4` through strings (2 caps, 2 cups) -/

section Section8

/-- The diagram on `n` strands with two non-nested bottom caps at 1-indexed positions `b₁, b₂`
(`b₁ + 2 ≤ b₂`), two non-nested top cups at 1-indexed positions `t₁, t₂` (`t₁ + 2 ≤ t₂`), and
`n - 4` through strings. -/
def twoCapTwoCup (n b₁ b₂ t₁ t₂ : ℕ)
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2n : b₂ + 1 ≤ n)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n) : PlanarMatching (n + n) :=
  (twoCapHalf n b₁ b₂ hb1 hb12 hb2n).glue (twoCapHalf n t₁ t₂ ht1 ht12 ht2n)

/-- Vertically reflecting `twoCapTwoCup n b₁ b₂ t₁ t₂` swaps the bottom caps and top cups. -/
theorem reflect_twoCapTwoCup (n b₁ b₂ t₁ t₂ : ℕ)
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2n : b₂ + 1 ≤ n)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n) :
    PlanarMatching.reflect (n + n) (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 hb2n ht1 ht12 ht2n) =
      twoCapTwoCup n t₁ t₂ b₁ b₂ ht1 ht12 ht2n hb1 hb12 hb2n :=
  reflect_glue (twoCapHalf n b₁ b₂ hb1 hb12 hb2n) (twoCapHalf n t₁ t₂ ht1 ht12 ht2n)

/-- When `b₂ ≤ t₂`, vertically reflecting `twoCapTwoCup n b₁ b₂ t₁ (n - 1)` and
`twoCapTwoCup n b₁ b₂ t₁ t₂` produces a left-half `(n - t₂)`-move at `a = t₂ - 1`. -/
private theorem isKMove_reflect_twoCapTwoCup (n b₁ b₂ t₁ t₂ : ℕ)
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n) :
    IsKMove
      (PlanarMatching.reflect (n + n)
        (twoCapTwoCup n b₁ b₂ t₁ (n - 1) hb1 hb12 (by omega) ht1 (by omega) (by omega)))
      (PlanarMatching.reflect (n + n)
        (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n))
      (t₂ - 1) (n - t₂) := by
  rw [reflect_twoCapTwoCup, reflect_twoCapTwoCup]
  exact isKMove_glue_shiftRightCap (by omega) ht2n
    (twoCapHalf n b₁ b₂ hb1 hb12 (by omega))
    (twoCapHalf n t₁ (n - 1) ht1 (by omega) (by omega))
    (twoCapHalf n t₁ t₂ ht1 ht12 ht2n)
    (fun x hx => Fin.ext (by rw [twoCapHalf_apply]; split_ifs <;> omega))
    (fun x hx => Fin.ext (by rw [twoCapHalf_apply, twoCapHalf_apply]; split_ifs <;> omega))
    (fun x hx1 hx2 => Fin.ext (by rw [twoCapHalf_apply]; split_ifs <;> omega))
    (Fin.ext (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega))
    (Fin.ext (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega))
    (fun x hx => Fin.ext (by rw [twoCapHalf_apply]; split_ifs <;> omega))

/-- For `twoCapTwoCup (m + 1) b₁ b₂ t₁ m`, the innermost caps in `{0, ..., m}` are precisely
`b₁ - 1` and `b₂ - 1`. -/
private theorem innermostCaps_twoCapTwoCup_last (m b₁ b₂ t₁ : ℕ)
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2m : b₂ ≤ m)
    (ht1 : 1 ≤ t₁) (ht1m : t₁ + 2 ≤ m) :
    innermostCaps
      (twoCapTwoCup (m + 1) b₁ b₂ t₁ m hb1 hb12 (by omega) ht1 ht1m (by omega)) =
      {⟨b₁ - 1, by omega⟩, ⟨b₂ - 1, by omega⟩} := by
  ext a
  rw [mem_innermostCaps_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
  dsimp only [twoCapTwoCup]
  have hcast : (⟨a.val, by omega⟩ : Fin ((m + 1) + (m + 1))) = a.castAdd (m + 1) := rfl
  rw [hcast, HalfDiagram.glue_apply_bottom]
  by_cases ha : (twoCapHalf (m + 1) b₁ b₂ hb1 hb12 (by omega)).val a = a
  · simp only [ha, ↓reduceDIte]
    have hval := congrArg Fin.val ha
    rw [twoCapHalf_apply] at hval
    have hlt := ((twoCapHalf (m + 1) b₁ b₂ hb1 hb12 (by omega)).defectOrderIso
      (twoCapHalf (m + 1) t₁ m ht1 ht1m (by omega)) ⟨a, ha⟩).val.isLt
    have hne : ((twoCapHalf (m + 1) b₁ b₂ hb1 hb12 (by omega)).defectOrderIso
        (twoCapHalf (m + 1) t₁ m ht1 ht1m (by omega)) ⟨a, ha⟩).val.val ≠ m := fun heq => by
      have hfix := ((twoCapHalf (m + 1) b₁ b₂ hb1 hb12 (by omega)).defectOrderIso
        (twoCapHalf (m + 1) t₁ m ht1 ht1m (by omega)) ⟨a, ha⟩).property
      have hfv := congrArg Fin.val hfix
      rw [twoCapHalf_apply] at hfv; split_ifs at hfv <;> omega
    split_ifs at hval <;> omega
  · simp only [ha, ↓reduceDIte, Fin.val_castAdd, twoCapHalf_apply]
    split_ifs <;> omega

/-- Inserting the left cap `b₁ - 1` into `oneCapOneCup m (b₂ - 2) t₁` yields
`twoCapTwoCup (m + 1) b₁ b₂ t₁ m`. -/
private theorem insertCap_oneCapOneCup_left (m b₁ b₂ t₁ : ℕ)
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2m : b₂ ≤ m)
    (ht1 : 1 ≤ t₁) (ht1m : t₁ + 2 ≤ m) :
    insertCap (oneCapOneCup m (b₂ - 2) t₁ (by omega) (by omega) ht1 (by omega))
        ⟨b₁ - 1, by omega⟩ =
      twoCapTwoCup (m + 1) b₁ b₂ t₁ m hb1 hb12 (by omega) ht1 ht1m (by omega) :=
  insertCap_glue (by omega)
    (oneCapHalf m (b₂ - 2) (by omega) (by omega))
    (oneCapHalf m t₁ ht1 (by omega))
    (twoCapHalf (m + 1) b₁ b₂ hb1 hb12 (by omega))
    (twoCapHalf (m + 1) t₁ m ht1 ht1m (by omega))
    ⟨b₁ - 1, by omega⟩ (by dsimp; omega)
    (Fin.ext (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega))
    (Fin.ext (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega))
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)
    (fun i hi => by
      dsimp only at hi ⊢
      have hv : ((oneCapHalf m (b₂ - 2) (by omega) (by omega)).val ⟨i.val, by omega⟩ : ℕ) =
          i.val := by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega
      rw [hv]; simp only [hi, ↓reduceIte]; rw [twoCapHalf_apply]; split_ifs <;> omega)
    (fun i hi => by
      dsimp only at hi ⊢
      have hge : ¬ ((oneCapHalf m (b₂ - 2) (by omega) (by omega)).val
          ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) < b₁ - 1 := by
        rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega
      simp only [hge, ↓reduceIte]; rw [twoCapHalf_apply, oneCapHalf_apply]; dsimp
      split_ifs <;> omega)
    (fun j hj => by
      rw [twoCapHalf_apply, oneCapHalf_apply]; dsimp
      simp [show ¬ (j.val = m - 1) by omega, show ¬ (j.val = m) by omega])
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)

/-- Inserting the right cap `b₂ - 1` into `oneCapOneCup m b₁ t₁` yields
`twoCapTwoCup (m + 1) b₁ b₂ t₁ m`. -/
private theorem insertCap_oneCapOneCup_right (m b₁ b₂ t₁ : ℕ)
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2m : b₂ ≤ m)
    (ht1 : 1 ≤ t₁) (ht1m : t₁ + 2 ≤ m) :
    insertCap (oneCapOneCup m b₁ t₁ hb1 (by omega) ht1 (by omega))
        ⟨b₂ - 1, by omega⟩ =
      twoCapTwoCup (m + 1) b₁ b₂ t₁ m hb1 hb12 (by omega) ht1 ht1m (by omega) :=
  insertCap_glue (by omega)
    (oneCapHalf m b₁ hb1 (by omega))
    (oneCapHalf m t₁ ht1 (by omega))
    (twoCapHalf (m + 1) b₁ b₂ hb1 hb12 (by omega))
    (twoCapHalf (m + 1) t₁ m ht1 ht1m (by omega))
    ⟨b₂ - 1, by omega⟩ (by dsimp; omega)
    (Fin.ext (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega))
    (Fin.ext (by rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega))
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)
    (fun i hi => by
      dsimp only at hi ⊢
      have hlt : ((oneCapHalf m b₁ hb1 (by omega)).val ⟨i.val, by omega⟩ : ℕ) < b₂ - 1 := by
        rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega
      simp only [hlt, ↓reduceIte]; rw [twoCapHalf_apply, oneCapHalf_apply]; dsimp
      simp [show ¬ (i.val = b₂ - 1) by omega, show ¬ (i.val = b₂) by omega])
    (fun i hi => by
      dsimp only at hi ⊢
      have hv : ((oneCapHalf m b₁ hb1 (by omega)).val
          ⟨i.val - 2, by have := i.isLt; omega⟩ : ℕ) = i.val - 2 := by
        rw [oneCapHalf_apply]; dsimp; split_ifs <;> omega
      rw [hv]; simp only [show ¬ (i.val - 2 < b₂ - 1) by omega, ↓reduceIte]
      rw [twoCapHalf_apply]; split_ifs <;> omega)
    (fun j hj => by
      rw [twoCapHalf_apply, oneCapHalf_apply]; dsimp
      simp [show ¬ (j.val = m - 1) by omega, show ¬ (j.val = m) by omega])
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)
    (by rw [twoCapHalf_apply]; dsimp; split_ifs <;> omega)

/-- **Section 8 Reduction Equation**:
For `D = twoCapTwoCup n b₁ b₂ t₁ t₂` with `b₂ ≤ t₂`, combining a reflected `(n - t₂)`-move with
the reduction formula (Proposition 4.1) expresses `coeff_n(D)` in terms of two `(n - 1)`-strand
one-cap-one-cup coefficients:
`coeff_n(D) = ([n - t₂] / [n]) * ([b₁] * coeff_{n-1}(D'_{b₁}) + [b₂] * coeff_{n-1}(D'_{b₂}))`. -/
theorem jwCoeff_twoCapTwoCup_reduction {R : Type*} [CommRing R] (δ : R) {n b₁ b₂ t₁ t₂ : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n) :
    jwCoeff δ n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      qInt R δ (n - t₂) * Ring.inverse (qInt R δ n) *
        (qInt R δ b₁ *
            jwCoeff δ (n - 1) (oneCapOneCup (n - 1) (b₂ - 2) t₁
              (by omega) (by omega) ht1 (by omega)) +
          qInt R δ b₂ *
            jwCoeff δ (n - 1) (oneCapOneCup (n - 1) b₁ t₁
              hb1 (by omega) ht1 (by omega))) := by
  have hk := kMove_reflect_formula δ h
    (isKMove_reflect_twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 hb2t2 ht1 ht12 ht2n)
  rw [← hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hD'_eq :
      twoCapTwoCup (m + 1) b₁ b₂ t₁ (m + 1 - 1) hb1 hb12 (by omega) ht1 (by omega) (by omega) =
        twoCapTwoCup (m + 1) b₁ b₂ t₁ m hb1 hb12 (by omega) ht1 (by omega) (by omega) := rfl
  rw [hD'_eq, reduction_formula δ m h,
    innermostCaps_twoCapTwoCup_last m b₁ b₂ t₁ hb1 hb12 (by omega) ht1 (by omega),
    Finset.sum_pair (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)]
  have hrem1 : removeCap
      (twoCapTwoCup (m + 1) b₁ b₂ t₁ m hb1 hb12 (by omega) ht1 (by omega) (by omega))
      ⟨b₁ - 1, by omega⟩ =
      oneCapOneCup m (b₂ - 2) t₁ (by omega) (by omega) ht1 (by omega) := by
    rw [← insertCap_oneCapOneCup_left m b₁ b₂ t₁ hb1 hb12 (by omega) ht1 (by omega),
      removeCap_insertCap]
  have hrem2 : removeCap
      (twoCapTwoCup (m + 1) b₁ b₂ t₁ m hb1 hb12 (by omega) ht1 (by omega) (by omega))
      ⟨b₂ - 1, by omega⟩ =
      oneCapOneCup m b₁ t₁ hb1 (by omega) ht1 (by omega) := by
    rw [← insertCap_oneCapOneCup_right m b₁ b₂ t₁ hb1 hb12 (by omega) ht1 (by omega),
      removeCap_insertCap]
  rw [hrem1, hrem2]
  have hb1_val : (⟨b₁ - 1, by omega⟩ : Fin (m + 1)).val + 1 = b₁ := by dsimp; omega
  have hb2_val : (⟨b₂ - 1, by omega⟩ : Fin (m + 1)).val + 1 = b₂ := by dsimp; omega
  rw [hb1_val, hb2_val]
  -- Reduce `m + 1 - 1` to `m` definitionally on the RHS.
  change _ = qInt R δ (m + 1 - t₂) * Ring.inverse (qInt R δ (m + 1)) *
    (qInt R δ b₁ *
        jwCoeff δ m (oneCapOneCup m (b₂ - 2) t₁ (by omega) (by omega) ht1 (by omega)) +
      qInt R δ b₂ *
        jwCoeff δ m (oneCapOneCup m b₁ t₁ hb1 (by omega) ht1 (by omega)))
  ring

/-- **Section 8 Application (Style 3 diagrams with `n - 4` through strings)**:
For a diagram `D = twoCapTwoCup n b₁ b₂ t₁ t₂` with non-nested bottom caps at `(b₁, b₁ + 1)` and
`(b₂, b₂ + 1)` and non-nested top cups at `(t₁, t₁ + 1)` and `(t₂, t₂ + 1)` satisfying
`b₂ ≤ t₂` and `b₂ - 2 ≤ t₁`,
`coeff_n(D) = ([2][b₁][b₂ - 1][n - 1 - t₁][n - t₂]) / ([n][n - 1])`. -/
theorem jwCoeff_twoCapTwoCup {R : Type*} [CommRing R] (δ : R) {n b₁ b₂ t₁ t₂ : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n)
    (hstyle3 : b₂ - 2 ≤ t₁) :
    jwCoeff δ n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      (qInt R δ 2 * qInt R δ b₁ * qInt R δ (b₂ - 1) * qInt R δ (n - 1 - t₁) *
          qInt R δ (n - t₂)) *
        Ring.inverse (qInt R δ n * qInt R δ (n - 1)) := by
  have hm_unit : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k) :=
    fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hinv := Ring.mul_inverse_rev (qInt R δ n) (qInt R δ (n - 1))
  rw [jwCoeff_twoCapTwoCup_reduction δ h hb1 hb12 hb2t2 ht1 ht12 ht2n,
    jwCoeff_oneCapOneCup δ hm_unit (by omega) hstyle3 (by omega),
    jwCoeff_oneCapOneCup δ hm_unit hb1 (by omega) (by omega), hinv]
  have hsum_q := qInt_add_qInt_sub_two δ (m := b₂) (by omega)
  linear_combination
    qInt R δ (n - t₂) * qInt R δ b₁ * qInt R δ (n - 1 - t₁) *
      Ring.inverse (qInt R δ (n - 1)) * Ring.inverse (qInt R δ n) * hsum_q

/-- **Section 8 Application (Style 2 / interleaved diagrams with `n - 4` through strings)**:
For `D = twoCapTwoCup n b₁ b₂ t₁ t₂` satisfying `b₂ ≤ t₂` and `b₁ ≤ t₁ ≤ b₂ - 2`,
`coeff_n(D) = ([b₁] ([t₁][n + 1 - b₂] + [b₂][n - 1 - t₁]) [n - t₂]) / ([n][n - 1])`. -/
theorem jwCoeff_twoCapTwoCup_style2 {R : Type*} [CommRing R] (δ : R) {n b₁ b₂ t₁ t₂ : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n)
    (hlo : b₁ ≤ t₁) (hhi : t₁ ≤ b₂ - 2) :
    jwCoeff δ n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      (qInt R δ b₁ *
          (qInt R δ t₁ * qInt R δ (n + 1 - b₂) + qInt R δ b₂ * qInt R δ (n - 1 - t₁)) *
          qInt R δ (n - t₂)) *
        Ring.inverse (qInt R δ n * qInt R δ (n - 1)) := by
  have hm_unit : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k) :=
    fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hinv := Ring.mul_inverse_rev (qInt R δ n) (qInt R δ (n - 1))
  have hsub : n - 1 - (b₂ - 2) = n + 1 - b₂ := by omega
  rw [jwCoeff_twoCapTwoCup_reduction δ h hb1 hb12 hb2t2 ht1 ht12 ht2n,
    jwCoeff_oneCapOneCup_ge δ hm_unit ht1 hhi (by omega),
    jwCoeff_oneCapOneCup δ hm_unit hb1 hlo (by omega), hsub, hinv]
  ring

/-- **Section 8 Application (Style 1 / horizontally nested diagrams with `n - 4` through strings)**:
For `D = twoCapTwoCup n b₁ b₂ t₁ t₂` satisfying `b₂ ≤ t₂` and `t₁ ≤ b₁`,
`coeff_n(D) = ([t₁] ([b₁][n + 1 - b₂] + [b₂][n - 1 - b₁]) [n - t₂]) / ([n][n - 1])`. -/
theorem jwCoeff_twoCapTwoCup_style1 {R : Type*} [CommRing R] (δ : R) {n b₁ b₂ t₁ t₂ : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 n, IsUnit (qInt R δ k))
    (hb1 : 1 ≤ b₁) (hb12 : b₁ + 2 ≤ b₂) (hb2t2 : b₂ ≤ t₂)
    (ht1 : 1 ≤ t₁) (ht12 : t₁ + 2 ≤ t₂) (ht2n : t₂ + 1 ≤ n)
    (hstyle1 : t₁ ≤ b₁) :
    jwCoeff δ n (twoCapTwoCup n b₁ b₂ t₁ t₂ hb1 hb12 (by omega) ht1 ht12 ht2n) =
      (qInt R δ t₁ *
          (qInt R δ b₁ * qInt R δ (n + 1 - b₂) + qInt R δ b₂ * qInt R δ (n - 1 - b₁)) *
          qInt R δ (n - t₂)) *
        Ring.inverse (qInt R δ n * qInt R δ (n - 1)) := by
  have hm_unit : ∀ k ∈ Finset.Icc 1 (n - 1), IsUnit (qInt R δ k) :=
    fun k hk => h k (by simp only [Finset.mem_Icc] at hk ⊢; omega)
  have hinv := Ring.mul_inverse_rev (qInt R δ n) (qInt R δ (n - 1))
  have hsub : n - 1 - (b₂ - 2) = n + 1 - b₂ := by omega
  rw [jwCoeff_twoCapTwoCup_reduction δ h hb1 hb12 hb2t2 ht1 ht12 ht2n,
    jwCoeff_oneCapOneCup_ge δ hm_unit ht1 (by omega) (by omega),
    jwCoeff_oneCapOneCup_ge δ hm_unit ht1 hstyle1 (by omega), hsub, hinv]
  ring

end Section8

end Papers.arxiv_1503_00384
