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

public import TauCeti.Combinatorics.PlanarMatching.Tensor

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.PlanarMatching.Associativity
import TauCeti.Data.Fin.Basic

/-!
# Planar Matching and Diagram Operations

This module develops the combinatorial diagram operations on `TauCeti.PlanarMatching` and
`TauCeti.TLDiagram` needed to build the Temperley-Lieb diagram algebra:

* Coordinate evaluation lemmas (`coe_cast_val_apply`, `coe_reflect_val_apply`,
  `coe_append_val_apply`, `coe_insertBlock_val_apply`, `coe_contract_val_apply`) expressing the
  basic operations on planar matchings directly in terms of natural-number boundary coordinates.
* Vertical reflection reverses composition (`verticalReflect_comp`) and commutes with tensor
  product (`verticalReflect_tensor`).
* Corner-dragging via composition with `id p ⊗ cap` (`tensor_id_one_comp_id_tensor_cap`) and
  capform functoriality (`toCapform_comp`).
* Diagrammatic Temperley-Lieb generators `diagGenTL` and their three defining relations.
-/

public section

open Equiv TauCeti

namespace Papers.arxiv_1503_00384

/-! ### Transport and coordinate evaluation on planar matchings -/

section CastAndEval

/-- Transport commutes with diagram composition. -/
theorem tlDiagram_comp_cast_cast {a b c a' b' c' : ℕ}
    (ha : a = a') (hb : b = b') (hc : c = c') (f : TLDiagram a b) (g : TLDiagram b c) :
    (TLDiagram.cast ha hb f).comp (TLDiagram.cast hb hc g) =
      TLDiagram.cast ha hc (f.comp g) := by
  subst ha hb hc
  simp

/-- A transport of the middle boundary moves from the first factor of a composite to the second. -/
theorem tlDiagram_cast_comp {a₁ a₂ b₁ b₂ c : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : TLDiagram a₁ b₁) (g : TLDiagram b₂ c) :
    (TLDiagram.cast ha hb f).comp g =
      TLDiagram.cast ha rfl (f.comp (TLDiagram.cast hb.symm rfl g)) := by
  subst ha hb
  simp

/-- Transporting an identity diagram along an equality of strand counts yields an identity
diagram. -/
theorem tlDiagram_cast_id {a b : ℕ} (h : a = b) :
    TLDiagram.cast h h (TLDiagram.id a) = TLDiagram.id b := by
  subst h
  simp

/-- Transport commutes with contracting a pair of adjacent boundary points. -/
theorem planarMatching_cast_contract {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (y : PlanarMatching (k₁ + 2)) (idx : Fin (k₁ + 1)) (idx' : Fin (k₂ + 1))
    (hidx : (idx : ℕ) = (idx' : ℕ)) :
    PlanarMatching.cast h (y.contract idx) =
      (PlanarMatching.cast (by omega) y).contract idx' := by
  subst h
  obtain rfl : idx = idx' := Fin.ext hidx
  simp

/-- Skipping the adjacent pair `(a, a + 1)` via two applications of `Fin.succAbove` shifts
indices at or above `a` by `2`. -/
theorem fin_val_skip {k : ℕ} (a : Fin (k + 1)) (i : Fin k) :
    (a.castSucc.succAbove (a.succAbove i) : ℕ) =
      if (i : ℕ) < a.val then (i : ℕ) else (i : ℕ) + 2 := by
  rw [Fin.val_succAbove, Fin.val_succAbove]
  simp only [Fin.val_castSucc]
  split_ifs <;> omega

/-- Transporting a planar matching along an equality of sizes leaves the partner's natural-number
coordinate unchanged. -/
theorem coe_cast_val_apply {k k' : ℕ} (h : k = k') (x : PlanarMatching k) (i : Fin k') :
    ((PlanarMatching.cast h x).val.val i : ℕ) = (x.val.val ⟨i.val, by omega⟩ : ℕ) := by
  subst h
  simp

/-- Reflecting a planar matching on `k` points sends the partner of `i` to
`k - 1 - x (k - 1 - i)`. -/
theorem coe_reflect_val_apply {k : ℕ} (x : PlanarMatching k) (i : Fin k) :
    ((PlanarMatching.reflect k x).val.val i : ℕ) =
      k - 1 - (x.val.val ⟨k - 1 - i.val, by omega⟩ : ℕ) := by
  have h := PlanarMatching.reflect_apply_val_apply x i.rev
  rw [Fin.rev_rev] at h
  rw [h, Fin.val_rev]
  have : i.rev = ⟨k - 1 - i.val, by omega⟩ := by ext; simp only [Fin.val_rev]; omega
  rw [this]
  omega

/-- In the fully nested matching `PlanarMatching.nested n`, point `i` is matched with
`2n - 1 - i`. -/
theorem coe_nested_val_apply (n : ℕ) (i : Fin (n + n)) :
    ((PlanarMatching.nested n).val.val i : ℕ) = n + n - 1 - i.val := by
  rw [PlanarMatching.nested_val, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- Coordinate formula for the juxtaposition `x.append y` of two planar matchings. -/
theorem coe_append_val_apply {k l : ℕ} (x : PlanarMatching k) (y : PlanarMatching l)
    (i : Fin (k + l)) :
    ((x.append y).val.val i : ℕ) =
      if hi : i.val < k then (x.val.val ⟨i.val, hi⟩ : ℕ)
      else k + (y.val.val ⟨i.val - k, by omega⟩ : ℕ) := by
  split_ifs with hi
  · have heq : i = Fin.castAdd l ⟨i.val, hi⟩ := by ext; rfl
    conv_lhs => rw [heq, PlanarMatching.append_val_castAdd]
    rfl
  · have heq : i = Fin.natAdd k ⟨i.val - k, by omega⟩ := by ext; simp only [Fin.val_natAdd]; omega
    conv_lhs => rw [heq, PlanarMatching.append_val_natAdd]
    simp

/-- Coordinate formula for inserting a matching block `y` into `x` at position `a`. -/
theorem coe_insertBlock_val_apply {a b l : ℕ} (x : PlanarMatching (a + b))
    (y : PlanarMatching l) (i : Fin (a + l + b)) :
    ((x.insertBlock y).val.val i : ℕ) =
      if h1 : i.val < a then
        if (x.val.val ⟨i.val, by omega⟩ : ℕ) < a then (x.val.val ⟨i.val, by omega⟩ : ℕ)
        else (x.val.val ⟨i.val, by omega⟩ : ℕ) + l
      else if h2 : i.val < a + l then
        a + (y.val.val ⟨i.val - a, by omega⟩ : ℕ)
      else
        if (x.val.val ⟨i.val - l, by omega⟩ : ℕ) < a then (x.val.val ⟨i.val - l, by omega⟩ : ℕ)
        else (x.val.val ⟨i.val - l, by omega⟩ : ℕ) + l := by
  by_cases h1 : i.val < a
  · simp only [h1, ↓reduceDIte]
    have heq : i = Fin.castAdd b (Fin.castAdd l ⟨i.val, h1⟩) := by ext; rfl
    conv_lhs => rw [heq, PlanarMatching.coe_insertBlock_val_castAdd_castAdd]
    rfl
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i.val < a + l
    · simp only [h2, ↓reduceDIte]
      have heq : i = Fin.castAdd b (Fin.natAdd a ⟨i.val - a, by omega⟩) := by
        ext; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
      conv_lhs => rw [heq, PlanarMatching.insertBlock_val_castAdd_natAdd]
      simp
    · simp only [h2, ↓reduceDIte]
      have heq : i = Fin.natAdd (a + l) ⟨i.val - (a + l), by omega⟩ := by
        ext; simp only [Fin.val_natAdd]; omega
      conv_lhs => rw [heq, PlanarMatching.coe_insertBlock_val_natAdd]
      have harg : Fin.natAdd a ⟨i.val - (a + l), by omega⟩ =
          (⟨i.val - l, by omega⟩ : Fin (a + b)) := by
        ext; simp only [Fin.val_natAdd]; omega
      rw [harg]

/-- Coordinate formula for contracting the adjacent pair `(a, a + 1)` in a planar matching `x`. -/
theorem coe_contract_val_apply {k : ℕ} (x : PlanarMatching (k + 2)) (a : Fin (k + 1))
    (i : Fin k) :
    let idx : Fin (k + 2) := ⟨if i.val < a.val then i.val else i.val + 2, by split_ifs <;> omega⟩
    let w : ℕ :=
      if (x.val.val idx : ℕ) = a.val then (x.val.val ⟨a.val + 1, by omega⟩ : ℕ)
      else if (x.val.val idx : ℕ) = a.val + 1 then (x.val.val ⟨a.val, by omega⟩ : ℕ)
      else (x.val.val idx : ℕ)
    ((x.contract a).val.val i : ℕ) = if w < a.val then w else w - 2 := by
  intro idx w
  have hcon := congrArg Fin.val (PlanarMatching.succAbove_succAbove_contract_val x a i)
  have hidx : a.castSucc.succAbove (a.succAbove i) = idx := by
    ext; rw [fin_val_skip]
  rw [fin_val_skip, hidx] at hcon
  have hrhs : (if x.val.val idx = a.castSucc then x.val.val a.succ
      else if x.val.val idx = a.succ then x.val.val a.castSucc else x.val.val idx : Fin (k + 2)).val
      = w := by
    dsimp only [w]
    by_cases h1 : (x.val.val idx : ℕ) = a.val
    · have h1' : x.val.val idx = a.castSucc := Fin.ext h1
      conv_lhs => rw [h1']
      simp only [↓reduceIte, h1]; rfl
    · have h1' : x.val.val idx ≠ a.castSucc := fun h => h1 (congrArg Fin.val h)
      by_cases h2 : (x.val.val idx : ℕ) = a.val + 1
      · have h2' : x.val.val idx = a.succ := Fin.ext h2
        simp only [h1', h1, ↓reduceIte]
        conv_lhs => rw [h2']
        simp only [↓reduceIte, h2]; rfl
      · have h2' : x.val.val idx ≠ a.succ := fun h => h2 (congrArg Fin.val h)
        simp only [h1', h1, h2', h2, ↓reduceIte]
  rw [hrhs] at hcon
  split_ifs at hcon ⊢ <;> omega

end CastAndEval

/-! ### Vertical reflection and composition -/

section VerticalReflectComp

private theorem reflect_append {k l : ℕ} (x : PlanarMatching k) (y : PlanarMatching l) :
    PlanarMatching.reflect (k + l) (x.append y) =
      PlanarMatching.cast (Nat.add_comm l k)
        ((PlanarMatching.reflect l y).append (PlanarMatching.reflect k x)) := by
  refine PlanarMatching.ext fun a => Fin.ext ?_
  rw [coe_reflect_val_apply, coe_cast_val_apply, coe_append_val_apply, coe_append_val_apply]
  dsimp only
  split_ifs with h1 h2 h2 <;> simp only [coe_reflect_val_apply]
  · omega
  · have hx := (x.val.val ⟨k - 1 - (a.val - l), by omega⟩).isLt
    have harg : (⟨k + l - 1 - a.val, by omega⟩ : Fin k) = ⟨k - 1 - (a.val - l), by omega⟩ := by
      ext; dsimp; omega
    rw [harg]; omega
  · have hy := (y.val.val ⟨l - 1 - a.val, by omega⟩).isLt
    have harg : (⟨k + l - 1 - a.val - k, by omega⟩ : Fin l) = ⟨l - 1 - a.val, by omega⟩ := by
      ext; dsimp; omega
    rw [harg]; omega
  · omega

private theorem reflect_contract {k : ℕ} (x : PlanarMatching (k + 2)) (a : Fin (k + 1)) :
    PlanarMatching.reflect k (x.contract a) =
      (PlanarMatching.reflect (k + 2) x).contract a.rev := by
  refine PlanarMatching.ext fun i => Fin.ext ?_
  rw [coe_reflect_val_apply, coe_contract_val_apply, coe_contract_val_apply]
  dsimp only
  simp only [coe_reflect_val_apply]
  have hrev_a : a.rev.val = k - a.val := by rw [Fin.val_rev]; omega
  set j : Fin (k + 2) := ⟨if k - 1 - i.val < a.val then k - 1 - i.val else k - 1 - i.val + 2,
    by split_ifs <;> omega⟩
  have hidx_rev : (⟨k + 2 - 1 - (if i.val < a.rev.val then i.val else i.val + 2), by omega⟩ :
      Fin (k + 2)) = j := by
    ext; dsimp only [j]; split_ifs <;> omega
  have hxa : (⟨k + 2 - 1 - (a.rev.val + 1), by omega⟩ : Fin (k + 2)) = ⟨a.val, by omega⟩ := by
    ext; dsimp only; omega
  have hxa1 : (⟨k + 2 - 1 - a.rev.val, by omega⟩ : Fin (k + 2)) = ⟨a.val + 1, by omega⟩ := by
    ext; dsimp only; omega
  rw [hidx_rev, hxa, hxa1]
  have hxj := (x.val.val j).isLt
  have hx0 := (x.val.val ⟨a.val, by omega⟩).isLt
  have hx1 := (x.val.val ⟨a.val + 1, by omega⟩).isLt
  have ha := a.isLt
  have hj_ne0 : j.val ≠ a.val := by dsimp [j]; split_ifs <;> omega
  have hj_ne1 : j.val ≠ a.val + 1 := by dsimp [j]; split_ifs <;> omega
  by_cases hc1 : (x.val.val j : ℕ) = a.val
  · have hne : (x.val.val ⟨a.val + 1, by omega⟩ : ℕ) ≠ a.val ∧
        (x.val.val ⟨a.val + 1, by omega⟩ : ℕ) ≠ a.val + 1 := by
      refine ⟨fun h => ?_, fun h => x.val.apply_ne ⟨a.val + 1, by omega⟩ (Fin.ext h)⟩
      have h1 := congrArg x.val.val (Fin.ext hc1 : x.val.val j = ⟨a.val, by omega⟩)
      have h2 := congrArg x.val.val
        (Fin.ext h : x.val.val ⟨a.val + 1, by omega⟩ = ⟨a.val, by omega⟩)
      rw [x.val.apply_apply] at h1 h2
      exact hj_ne1 (congrArg Fin.val (h1.trans h2.symm))
    simp only [hc1, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hc2 : (x.val.val j : ℕ) = a.val + 1
    · have hne : (x.val.val ⟨a.val, by omega⟩ : ℕ) ≠ a.val ∧
          (x.val.val ⟨a.val, by omega⟩ : ℕ) ≠ a.val + 1 := by
        refine ⟨fun h => x.val.apply_ne ⟨a.val, by omega⟩ (Fin.ext h), fun h => ?_⟩
        have h1 := congrArg x.val.val (Fin.ext hc2 : x.val.val j = ⟨a.val + 1, by omega⟩)
        have h2 := congrArg x.val.val
          (Fin.ext h : x.val.val ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩)
        rw [x.val.apply_apply] at h1 h2
        exact hj_ne0 (congrArg Fin.val (h1.trans h2.symm))
      simp only [hc2, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hc1, hc2, ↓reduceIte]
      split_ifs <;> omega

private theorem reflect_glueMiddle :
    ∀ {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))),
      PlanarMatching.reflect (n + p) (PlanarMatching.glueMiddle m x) =
        PlanarMatching.cast (Nat.add_comm p n)
          (PlanarMatching.glueMiddle m
            (PlanarMatching.cast (by omega) (PlanarMatching.reflect (n + m + (m + p)) x)))
  | n, p, 0, x => by
    simp only [PlanarMatching.glueMiddle_zero, ← PlanarMatching.cast_reflect,
      PlanarMatching.cast_cast]
  | n, p, m + 1, x => by
    rw [PlanarMatching.glueMiddle_succ, reflect_glueMiddle m, PlanarMatching.glueMiddle_succ]
    congr 2
    rw [reflect_contract, ← PlanarMatching.cast_reflect]
    refine (planarMatching_cast_contract
      (h := (by omega : n + m + (m + p) = p + m + (m + n)))
      (y := PlanarMatching.cast (by omega) (PlanarMatching.reflect (n + (m + 1) + (m + 1 + p)) x))
      (idx := (⟨n + m, by omega⟩ : Fin (n + m + (m + p) + 1)).rev)
      (idx' := ⟨p + m, by omega⟩) (by
          simp only [Fin.val_rev, Nat.reduceSubDiff, add_tsub_cancel_left]
          omega)).trans ?_
    congr 1
    rw [PlanarMatching.cast_cast, PlanarMatching.cast_cast]

private theorem reflect_is_adjacent_iff {n p m : ℕ}
    (y : PlanarMatching (n + m + (m + p) + 2)) :
    (PlanarMatching.cast (by omega : n + m + (m + p) + 2 = p + m + (m + n) + 2)
      (PlanarMatching.reflect (n + m + (m + p) + 2) y)).val.val
      ⟨p + m, by omega⟩ = ⟨p + m + 1, by omega⟩ ↔
    y.val.val ⟨n + m, by omega⟩ = ⟨n + m + 1, by omega⟩ := by
  simp only [Fin.ext_iff, coe_cast_val_apply, coe_reflect_val_apply]
  have harg : (⟨n + m + (m + p) + 2 - 1 - (p + m), by omega⟩ : Fin (n + m + (m + p) + 2)) =
      ⟨n + m + 1, by omega⟩ := by ext; dsimp; omega
  rw [harg]
  have hlt := (y.val.val ⟨n + m + 1, by omega⟩).isLt
  constructor
  · intro h
    have h1 : y.val.val ⟨n + m + 1, by omega⟩ = ⟨n + m, by omega⟩ := by
      ext; dsimp only at h ⊢; omega
    have h2 := congrArg y.val.val h1
    rw [y.val.apply_apply] at h2
    exact congrArg Fin.val h2.symm
  · intro h
    have h1 : y.val.val ⟨n + m, by omega⟩ = ⟨n + m + 1, by omega⟩ := Fin.ext h
    have h2 := congrArg y.val.val h1
    rw [y.val.apply_apply] at h2
    have h3 : (y.val.val ⟨n + m + 1, by omega⟩ : ℕ) = n + m := (congrArg Fin.val h2).symm
    omega

private theorem reflect_glueMiddleCircles :
    ∀ {n p : ℕ} (m : ℕ) (x : PlanarMatching (n + m + (m + p))),
      PlanarMatching.glueMiddleCircles (n := p) (p := n) m
          (PlanarMatching.cast (by omega) (PlanarMatching.reflect (n + m + (m + p)) x)) =
        PlanarMatching.glueMiddleCircles (n := n) (p := p) m x
  | n, p, 0, _ => by simp
  | n, p, m + 1, x => by
    rw [PlanarMatching.glueMiddleCircles_succ, PlanarMatching.glueMiddleCircles_succ]
    have hcon :
        (PlanarMatching.cast (k' := p + m + (m + n) + 2) (by omega)
          (PlanarMatching.cast (k' := p + (m + 1) + (m + 1 + n)) (by omega)
            (PlanarMatching.reflect (n + (m + 1) + (m + 1 + p)) x))).contract
          ⟨p + m, by omega⟩ =
        PlanarMatching.cast (k' := p + m + (m + n)) (by omega)
          (PlanarMatching.reflect (n + m + (m + p))
            ((PlanarMatching.cast (k' := n + m + (m + p) + 2) (by omega) x).contract
              ⟨n + m, by omega⟩)) := by
      rw [reflect_contract, ← PlanarMatching.cast_reflect]
      refine Eq.symm ((planarMatching_cast_contract
        (h := (by omega : n + m + (m + p) = p + m + (m + n)))
        (y := PlanarMatching.cast (k' := n + m + (m + p) + 2) (by omega)
          (PlanarMatching.reflect (n + (m + 1) + (m + 1 + p)) x))
        (idx := (⟨n + m, by omega⟩ : Fin (n + m + (m + p) + 1)).rev)
        (idx' := ⟨p + m, by omega⟩) (by
            simp only [Fin.val_rev, Nat.reduceSubDiff, add_tsub_cancel_left]
            omega)).trans ?_)
      congr 1
      rw [PlanarMatching.cast_cast, PlanarMatching.cast_cast]
    rw [hcon, reflect_glueMiddleCircles m]
    congr 1
    set y := PlanarMatching.cast (k' := n + m + (m + p) + 2) (by omega) x
    have hleft :
        PlanarMatching.cast (k' := p + m + (m + n) + 2) (by omega)
          (PlanarMatching.cast (k' := p + (m + 1) + (m + 1 + n)) (by omega)
            (PlanarMatching.reflect (n + (m + 1) + (m + 1 + p)) x)) =
        PlanarMatching.cast (k' := p + m + (m + n) + 2) (by omega)
          (PlanarMatching.reflect (n + m + (m + p) + 2) y) := by
      rw [← PlanarMatching.cast_reflect, PlanarMatching.cast_cast, PlanarMatching.cast_cast]
    rw [hleft]
    simp only [reflect_is_adjacent_iff]

private theorem reflect_append_diag {n m p : ℕ} (f : TLDiagram n m) (g : TLDiagram m p) :
    PlanarMatching.cast (by omega)
        (PlanarMatching.reflect (n + m + (m + p)) (f.matching.append g.matching)) =
      (PlanarMatching.cast (Nat.add_comm m p) (PlanarMatching.reflect (m + p) g.matching)).append
        (PlanarMatching.cast (Nat.add_comm n m) (PlanarMatching.reflect (n + m) f.matching)) := by
  rw [reflect_append, PlanarMatching.cast_cast]
  refine PlanarMatching.ext fun a => Fin.ext ?_
  rw [coe_cast_val_apply, coe_append_val_apply, coe_append_val_apply]
  dsimp only
  split_ifs
  · rw [coe_cast_val_apply]
  · omega
  · omega
  · rw [coe_cast_val_apply]
    dsimp only
    have harg : (⟨a.val - (m + p), by omega⟩ : Fin (n + m)) =
        ⟨a.val - (p + m), by omega⟩ := by ext; dsimp; omega
    rw [harg]; omega

/-- **Vertical reflection is anti-multiplicative**: turning `f.comp g` upside down gives
`(verticalReflect g).comp (verticalReflect f)`. -/
theorem verticalReflect_comp {n m p : ℕ} (f : TLDiagram n m) (g : TLDiagram m p) :
    TLDiagram.verticalReflect n p (f.comp g) =
      (TLDiagram.verticalReflect m p g).comp (TLDiagram.verticalReflect n m f) := by
  ext : 1
  · simp only [TLDiagram.matching_verticalReflect, TLDiagram.matching_comp]
    rw [reflect_glueMiddle, reflect_append_diag, PlanarMatching.cast_cast,
      PlanarMatching.cast_refl, Equiv.refl_apply]
  · simp only [TLDiagram.circles_verticalReflect, TLDiagram.circles_comp,
      TLDiagram.matching_verticalReflect]
    rw [← reflect_glueMiddleCircles m (f.matching.append g.matching), reflect_append_diag]
    omega

end VerticalReflectComp

/-! ### Corner-dragging and capform functoriality -/

section Capform

private theorem cast_is_adjacent_iff {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : PlanarMatching k₁) {a₁ a₂ : ℕ} (ha₁ : a₁ + 1 < k₁) (ha₂ : a₂ + 1 < k₂)
    (ha : a₁ = a₂) :
    (PlanarMatching.cast h x).val.val ⟨a₂, by omega⟩ = ⟨a₂ + 1, ha₂⟩ ↔
      x.val.val ⟨a₁, by omega⟩ = ⟨a₁ + 1, ha₁⟩ := by
  subst h ha
  simp

private theorem glueMiddle_add_one_eq_contract {n p : ℕ} :
    ∀ (m : ℕ) (x : PlanarMatching (n + (m + 1) + (m + 1 + p))),
      PlanarMatching.glueMiddle (m + 1) x =
        (PlanarMatching.cast (by omega)
          (PlanarMatching.glueMiddle m
            (PlanarMatching.cast (k' := (n + 1) + m + (m + (p + 1))) (by omega) x))).contract
          ⟨n, by omega⟩
  | 0, x => by
    rw [PlanarMatching.glueMiddle_succ, PlanarMatching.glueMiddle_zero,
      PlanarMatching.glueMiddle_zero, PlanarMatching.cast_cast, PlanarMatching.cast_cast]
    refine (planarMatching_cast_contract
      (h := (by omega : n + 0 + (0 + p) = n + p))
      (y := PlanarMatching.cast (k' := n + 0 + (0 + p) + 2) (by omega) x)
      (idx := ⟨n + 0, by omega⟩) (idx' := ⟨n, by omega⟩) (by simp)).trans ?_
    congr 1
    rw [PlanarMatching.cast_cast]
  | m + 1, x => by
    rw [PlanarMatching.glueMiddle_succ, glueMiddle_add_one_eq_contract m,
      PlanarMatching.glueMiddle_succ]
    congr 3
    refine (planarMatching_cast_contract
      (h := (by omega : n + (m + 1) + (m + 1 + p) = (n + 1) + m + (m + (p + 1))))
      (y := PlanarMatching.cast (k' := n + (m + 1) + (m + 1 + p) + 2) (by omega) x)
      (idx := ⟨n + (m + 1), by omega⟩) (idx' := ⟨(n + 1) + m, by omega⟩) (by dsimp; omega)).trans ?_
    congr 1
    rw [PlanarMatching.cast_cast, PlanarMatching.cast_cast]

private theorem glueMiddleCircles_add_one_eq {n p : ℕ} :
    ∀ (m : ℕ) (x : PlanarMatching (n + (m + 1) + (m + 1 + p))),
      PlanarMatching.glueMiddleCircles (n := n) (p := p) (m + 1) x =
        PlanarMatching.glueMiddleCircles (n := n + 1) (p := p + 1) m
            (PlanarMatching.cast (k' := (n + 1) + m + (m + (p + 1))) (by omega) x) +
          if (PlanarMatching.cast (by omega : (n + 1) + (p + 1) = n + p + 2)
              (PlanarMatching.glueMiddle (n := n + 1) (p := p + 1) m
                (PlanarMatching.cast (k' := (n + 1) + m + (m + (p + 1))) (by omega) x))).val.val
              ⟨n, by omega⟩ = ⟨n + 1, by omega⟩ then 1 else 0
  | 0, x => by
    simp only [PlanarMatching.glueMiddleCircles_succ, PlanarMatching.glueMiddleCircles_zero,
      PlanarMatching.glueMiddle_zero, zero_add, PlanarMatching.cast_cast]
    have h1 := cast_is_adjacent_iff
      (by omega : n + (0 + 1) + (0 + 1 + p) = n + 0 + (0 + p) + 2) x
      (a₁ := n) (a₂ := n + 0) (by omega) (by omega) (by omega)
    have h2 := cast_is_adjacent_iff
      (by omega : n + (0 + 1) + (0 + 1 + p) = n + p + 2) x
      (a₁ := n) (a₂ := n) (by omega) (by omega) rfl
    simp only [h1, h2]
  | m + 1, x => by
    rw [PlanarMatching.glueMiddleCircles_succ, glueMiddleCircles_add_one_eq m,
      PlanarMatching.glueMiddleCircles_succ, PlanarMatching.glueMiddle_succ]
    have hc : PlanarMatching.cast (k' := (n + 1) + m + (m + (p + 1))) (by omega)
        ((PlanarMatching.cast (k' := n + (m + 1) + (m + 1 + p) + 2) (by omega) x).contract
          ⟨n + (m + 1), by omega⟩) =
        (PlanarMatching.cast (k' := (n + 1) + m + (m + (p + 1)) + 2) (by omega)
          (PlanarMatching.cast (k' := (n + 1) + (m + 1) + (m + 1 + (p + 1))) (by omega) x)).contract
          ⟨(n + 1) + m, by omega⟩ := by
      refine (planarMatching_cast_contract
        (h := (by omega : n + (m + 1) + (m + 1 + p) = (n + 1) + m + (m + (p + 1))))
        (y := PlanarMatching.cast (k' := n + (m + 1) + (m + 1 + p) + 2) (by omega) x)
        (idx := ⟨n + (m + 1), by omega⟩) (idx' := ⟨(n + 1) + m, by omega⟩)
        (by dsimp; omega)).trans ?_
      congr 1
      rw [PlanarMatching.cast_cast, PlanarMatching.cast_cast]
    rw [hc, PlanarMatching.cast_cast]
    have h1 := cast_is_adjacent_iff
      (by omega : n + (m + 1 + 1) + (m + 1 + 1 + p) = n + (m + 1) + (m + 1 + p) + 2) x
      (a₁ := n + (m + 1)) (a₂ := n + (m + 1)) (by omega) (by omega) rfl
    have h2 := cast_is_adjacent_iff
      (by omega : n + (m + 1 + 1) + (m + 1 + 1 + p) = (n + 1) + m + (m + (p + 1)) + 2) x
      (a₁ := n + (m + 1)) (a₂ := (n + 1) + m) (by omega) (by omega) (by omega)
    simp only [h1, h2]
    omega

private theorem id_tensor_cap_matching (p : ℕ) :
    ((TLDiagram.id p).tensor TLDiagram.cap).matching =
      PlanarMatching.cast (by omega) (PlanarMatching.nested (p + 1)) := by
  refine PlanarMatching.ext fun a => Fin.ext ?_
  rw [TLDiagram.matching_tensor, coe_cast_val_apply, coe_cast_val_apply,
    coe_insertBlock_val_apply, coe_nested_val_apply]
  dsimp only
  by_cases h1 : a.val < p
  · simp only [h1, ↓reduceDIte, TLDiagram.matching_id, coe_nested_val_apply]
    split_ifs <;> omega
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : a.val < p + (2 + 0)
    · simp only [h2, ↓reduceDIte, TLDiagram.cap_matching_val]
      have hcases : a.val = p ∨ a.val = p + 1 := by omega
      rcases hcases with ha | ha
      · have h0 : (⟨a.val - p, by omega⟩ : Fin 2) = 0 := by ext; simp [ha]
        rw [h0]; simp [ha]
      · have h1' : (⟨a.val - p, by omega⟩ : Fin 2) = 1 := by ext; simp [ha]
        rw [h1']; simp [ha]
    · simp only [h2, ↓reduceDIte, TLDiagram.matching_id, coe_nested_val_apply]
      split_ifs <;> omega

/-- Reindexing the juxtaposition of `g ⊗ id 1` with `id p ⊗ cap` exposes a fully nested block on
the right of size `p + 1`. -/
private theorem append_id_tensor_cap {m p : ℕ} (g : TLDiagram m (p + 1)) :
    PlanarMatching.cast (k' := (m + 2) + (p + 1) + (p + 1 + (p + 1))) (by omega)
        ((g.tensor (TLDiagram.id 1)).matching.append
          ((TLDiagram.id p).tensor TLDiagram.cap).matching) =
      (PlanarMatching.cast (by omega : m + 1 + (p + 1 + 1) = (m + 2) + (p + 1))
        (g.tensor (TLDiagram.id 1)).matching).append (PlanarMatching.nested (p + 1)) := by
  rw [id_tensor_cap_matching]
  refine PlanarMatching.ext fun a => Fin.ext ?_
  rw [coe_cast_val_apply, coe_append_val_apply, coe_append_val_apply]
  dsimp only
  split_ifs
  · rw [coe_cast_val_apply]
  · omega
  · omega
  · rw [coe_cast_val_apply, coe_nested_val_apply, coe_nested_val_apply]
    dsimp only; omega

/-- In `g ⊗ id 1`, the inserted straight strand pairs boundary positions `m` and `m + 1`. -/
private theorem insertBlock_id_one_pair {m p : ℕ} (g : TLDiagram m (p + 1)) :
    (PlanarMatching.cast (by omega : m + 1 + (p + 1 + 1) = m + 1 + p + 2)
      (g.tensor (TLDiagram.id 1)).matching).val.val ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := by
  apply Fin.ext
  rw [TLDiagram.matching_tensor, PlanarMatching.cast_cast, coe_cast_val_apply,
    coe_insertBlock_val_apply]
  dsimp only
  simp only [show ¬ (m + 1 < m) by omega, show m + 1 < m + (1 + 1) by omega, ↓reduceDIte,
    TLDiagram.matching_id, coe_nested_val_apply]
  omega

/-- Coordinate formula for `(g ⊗ id 1).matching` after casting to `m + 1 + p + 2`. -/
private theorem coe_tensor_id_one_val_apply {m p : ℕ} (g : TLDiagram m (p + 1))
    (u : Fin (m + 1 + p + 2)) :
    ((PlanarMatching.cast (by omega : m + (1 + 1) + (p + 1) = m + 1 + p + 2)
        (g.matching.insertBlock (TLDiagram.id 1).matching)).val.val u : ℕ) =
      if h1 : u.val < m then
        if (g.matching.val.val ⟨u.val, by omega⟩ : ℕ) < m then
          (g.matching.val.val ⟨u.val, by omega⟩ : ℕ)
        else (g.matching.val.val ⟨u.val, by omega⟩ : ℕ) + 2
      else if h2 : u.val < m + 2 then
        if u.val = m then m + 1 else m
      else
        if (g.matching.val.val ⟨u.val - 2, by omega⟩ : ℕ) < m then
          (g.matching.val.val ⟨u.val - 2, by omega⟩ : ℕ)
        else (g.matching.val.val ⟨u.val - 2, by omega⟩ : ℕ) + 2 := by
  rw [coe_cast_val_apply, coe_insertBlock_val_apply]
  dsimp only
  by_cases h1 : u.val < m
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : u.val < m + 2
    · simp only [h2, ↓reduceDIte, TLDiagram.matching_id, coe_nested_val_apply]
      split_ifs <;> omega
    · simp only [h2, ↓reduceDIte]

/-- Contracting the pair `(m + 1, m + 2)` in `g ⊗ id 1` recovers `g` (up to boundary cast),
implementing the zigzag isotopy that drags the top-right strand of `g` down to the bottom-right. -/
private theorem contract_insertBlock_id_one {m p : ℕ} (g : TLDiagram m (p + 1)) :
    (PlanarMatching.cast (by omega : m + 1 + (p + 1 + 1) = m + 1 + p + 2)
      (g.tensor (TLDiagram.id 1)).matching).contract ⟨m + 1, by omega⟩ =
      PlanarMatching.cast (Nat.add_right_comm m 1 p).symm g.matching := by
  have hy_eval := coe_tensor_id_one_val_apply g
  have hgm_ne : (g.matching.val.val ⟨m, by omega⟩ : ℕ) ≠ m := fun h =>
    g.matching.val.apply_ne ⟨m, by omega⟩ (Fin.ext h)
  refine PlanarMatching.ext fun a => Fin.ext ?_
  rw [TLDiagram.matching_tensor, PlanarMatching.cast_cast, coe_contract_val_apply]
  conv_rhs => rw [coe_cast_val_apply]
  set y := PlanarMatching.cast (by omega : m + (1 + 1) + (p + 1) = m + 1 + p + 2)
    (g.matching.insertBlock (TLDiagram.id 1).matching)
  have hy_m : (y.val.val ⟨m, by omega⟩ : ℕ) = m + 1 := by
    rw [hy_eval]; simp
  have hy_m1 : (y.val.val ⟨m + 1, by omega⟩ : ℕ) = m := by
    rw [hy_eval]; simp
  have hy_m2 : (y.val.val ⟨m + 1 + 1, by omega⟩ : ℕ) =
      if (g.matching.val.val ⟨m, by omega⟩ : ℕ) < m then
        (g.matching.val.val ⟨m, by omega⟩ : ℕ)
      else (g.matching.val.val ⟨m, by omega⟩ : ℕ) + 2 := by
    rw [hy_eval]
    simp only [show ¬ (m + 1 + 1 < m) by omega, show ¬ (m + 1 + 1 < m + 2) by omega, ↓reduceDIte]
    rfl
  set idx : Fin (m + 1 + p + 2) :=
      ⟨if a.val < m + 1 then a.val else a.val + 2, by split_ifs <;> omega⟩
  set w : ℕ :=
      if (y.val.val idx : ℕ) = m + 1 then (y.val.val ⟨m + 1 + 1, by omega⟩ : ℕ)
      else if (y.val.val idx : ℕ) = m + 1 + 1 then (y.val.val ⟨m + 1, by omega⟩ : ℕ)
      else (y.val.val idx : ℕ)
  -- Fold the let-bound contraction index and partner into `idx` and `w`.
  change (if w < m + 1 then w else w - 2) = (g.matching.val.val ⟨a.val, by omega⟩ : ℕ)
  have hw_eval : (if w < m + 1 then w else w - 2) = (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) := by
    by_cases ha_lt : a.val < m
    · have hidx : idx = ⟨a.val, by omega⟩ := by ext; dsimp [idx]; split_ifs <;> omega
      have hy_idx : (y.val.val idx : ℕ) =
          if (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) < m then
            (g.matching.val.val ⟨a.val, by omega⟩ : ℕ)
          else (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) + 2 := by
        rw [hidx, hy_eval]; simp [ha_lt]
      have hw : w = if (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) < m then
          (g.matching.val.val ⟨a.val, by omega⟩ : ℕ)
        else if (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) = m then m
        else (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) + 2 := by
        dsimp only [w]; simp only [hy_idx, hy_m1, hy_m2]; split_ifs <;> omega
      simp only [hw]; split_ifs <;> omega
    · by_cases ha_m : a.val = m
      · have hidx : idx = ⟨m, by omega⟩ := by ext; dsimp [idx]; split_ifs <;> omega
        have hga : (⟨a.val, by omega⟩ : Fin (m + (p + 1))) = ⟨m, by omega⟩ := Fin.ext ha_m
        have hw : w = if (g.matching.val.val ⟨m, by omega⟩ : ℕ) < m then
            (g.matching.val.val ⟨m, by omega⟩ : ℕ)
          else (g.matching.val.val ⟨m, by omega⟩ : ℕ) + 2 := by
          dsimp only [w]; simp only [hidx, hy_m, hy_m2, ↓reduceIte]
        simp only [hw, hga]; split_ifs <;> omega
      · have hidx : idx = ⟨a.val + 2, by omega⟩ := by ext; dsimp [idx]; split_ifs <;> omega
        have hy_idx : (y.val.val idx : ℕ) =
            if (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) < m then
              (g.matching.val.val ⟨a.val, by omega⟩ : ℕ)
            else (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) + 2 := by
          rw [hidx, hy_eval]
          simp only [show ¬ (a.val + 2 < m) by omega, show ¬ (a.val + 2 < m + 2) by omega,
            ↓reduceDIte]
          have harg : (⟨a.val + 2 - 2, by omega⟩ : Fin (m + (p + 1))) = ⟨a.val, by omega⟩ := by
            ext; dsimp; omega
          rw [harg]
        have hw : w = if (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) < m then
            (g.matching.val.val ⟨a.val, by omega⟩ : ℕ)
          else if (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) = m then m
          else (g.matching.val.val ⟨a.val, by omega⟩ : ℕ) + 2 := by
          dsimp only [w]; simp only [hy_idx, hy_m1, hy_m2]; split_ifs <;> omega
        simp only [hw]; split_ifs <;> omega
  exact hw_eval

/-- **Corner-dragging as composition**: tensoring `g : m → p + 1` with a straight strand on the
right and capping off the two rightmost top strands drags the top-right corner of `g` down to the
bottom-right (`(dragRight m p).symm g`). -/
theorem tensor_id_one_comp_id_tensor_cap {m p : ℕ} (g : TLDiagram m (p + 1)) :
    (g.tensor (TLDiagram.id 1)).comp ((TLDiagram.id p).tensor TLDiagram.cap) =
      (TLDiagram.dragRight m p).symm g := by
  ext : 1
  · simp only [TLDiagram.matching_comp, TLDiagram.matching_dragRight_symm]
    rw [glueMiddle_add_one_eq_contract (p + 1), append_id_tensor_cap,
      PlanarMatching.glueMiddle_append_nested, PlanarMatching.cast_cast]
    exact contract_insertBlock_id_one g
  · simp only [TLDiagram.circles_comp, TLDiagram.circles_tensor, TLDiagram.circles_id,
      TLDiagram.circles_cap, TLDiagram.circles_dragRight_symm, add_zero]
    rw [glueMiddleCircles_add_one_eq (p + 1), append_id_tensor_cap,
      PlanarMatching.glueMiddleCircles_append_nested, PlanarMatching.glueMiddle_append_nested,
      PlanarMatching.cast_cast, insertBlock_id_one_pair]
    have hne : (⟨m, by omega⟩ : Fin (m + 1 + p + 2)) ≠ ⟨m + 1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp only at this; omega
    simp [hne]

/-- The capform of a diagram `D : TLDiagram n m`, viewed as a diagram `n + m → 0` with the
exact same underlying planar matching and circle count. -/
def toCapform {n m : ℕ} (D : TLDiagram n m) : TLDiagram (n + m) 0 :=
  ⟨D.matching, D.circles⟩

/-- The underlying planar matching of `toCapform D` is the matching of `D`. -/
@[simp]
theorem matching_toCapform {n m : ℕ} (D : TLDiagram n m) :
    (toCapform D).matching = D.matching := by
  rw [toCapform]

/-- The number of closed circles of `toCapform D` is the circle count of `D`. -/
@[simp]
theorem circles_toCapform {n m : ℕ} (D : TLDiagram n m) :
    (toCapform D).circles = D.circles := by
  rw [toCapform]

/-- Passing to capform is injective on `TLDiagram n m`. -/
theorem toCapform_injective {n m : ℕ} : Function.Injective (@toCapform n m) := by
  intro x y h
  ext : 1
  · simpa [matching_toCapform] using congrArg TLDiagram.matching h
  · simpa [circles_toCapform] using congrArg TLDiagram.circles h

/-- **Functoriality of the capform**: folding all `p` top strands of `f.comp g` down to the right
gives `(f ⊗ id p).comp (toCapform g)`. -/
theorem toCapform_comp :
    ∀ {n m p : ℕ} (f : TLDiagram n m) (g : TLDiagram m p),
      toCapform (f.comp g) = (f.tensor (TLDiagram.id p)).comp (toCapform g)
  | n, m, 0, f, g => by
    rw [TLDiagram.tensor_id_zero]
    ext : 1 <;> simp [TLDiagram.matching_comp, TLDiagram.circles_comp]
  | n, m, p + 1, f, g => by
    have hdrag_fg : (TLDiagram.dragRight n p).symm (f.comp g) =
        (f.tensor (TLDiagram.id 1)).comp ((TLDiagram.dragRight m p).symm g) := by
      rw [← tensor_id_one_comp_id_tensor_cap, ← tensor_id_one_comp_id_tensor_cap,
        ← TLDiagram.comp_assoc, TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]
    have hcap_eq : toCapform (f.comp g) =
        TLDiagram.cast (by omega) rfl (toCapform ((TLDiagram.dragRight n p).symm (f.comp g))) := by
      ext : 1 <;> simp
    have hcap_g : toCapform ((TLDiagram.dragRight m p).symm g) =
        TLDiagram.cast (by omega) rfl (toCapform g) := by
      ext : 1 <;> simp
    rw [hcap_eq, hdrag_fg,
      toCapform_comp (f.tensor (TLDiagram.id 1)) ((TLDiagram.dragRight m p).symm g),
      hcap_g, TLDiagram.tensor_assoc, TLDiagram.id_tensor_id, tlDiagram_cast_comp,
      TLDiagram.cast_cast, TLDiagram.cast_cast]
    have hid : TLDiagram.id (1 + p) =
        TLDiagram.cast (by omega) (by omega) (TLDiagram.id (p + 1)) :=
      (tlDiagram_cast_id (by omega)).symm
    rw [hid, TLDiagram.tensor_cast, tlDiagram_cast_comp, TLDiagram.cast_cast,
      TLDiagram.cast_cast]
    simp only [TLDiagram.cast_refl, Equiv.refl_apply]

end Capform

/-! ### Diagrammatic generators and Temperley-Lieb relations -/

section Generators

/-- The basic 2-strand generator `e = cap ≫ cup : TLDiagram 2 2`. -/
def e2TL : TLDiagram 2 2 := TLDiagram.cap.comp TLDiagram.cup

/-- Definitional equation `e2TL = cap ≫ cup`. -/
theorem e2TL_def : e2TL = TLDiagram.cap.comp TLDiagram.cup := by rw [e2TL]

/-- The 2-strand generator `e2TL` contains no closed circles. -/
theorem circles_e2TL : e2TL.circles = 0 := by
  rw [e2TL, TLDiagram.circles_comp, TLDiagram.circles_cap, TLDiagram.circles_cup,
    PlanarMatching.glueMiddleCircles_zero]

/-- The `i`-th diagrammatic Temperley-Lieb generator on `n` strands (`0 ≤ i < n - 1`). -/
def diagGenTL (n : ℕ) (i : Fin (n - 1)) : TLDiagram n n :=
  TLDiagram.cast (by omega) (by omega)
    ((TLDiagram.id i.val).tensor (e2TL.tensor (TLDiagram.id (n - 2 - i.val))))

/-- Definitional tensor factorization of the `i`-th generator `diagGenTL n i`. -/
theorem diagGenTL_def (n : ℕ) (i : Fin (n - 1)) :
    diagGenTL n i = TLDiagram.cast (by omega) (by omega)
      ((TLDiagram.id i.val).tensor (e2TL.tensor (TLDiagram.id (n - 2 - i.val)))) := by
  rw [diagGenTL]

/-- The underlying planar matching of the `i`-th generator on `n` strands. -/
def diagGen (n : ℕ) (i : Fin (n - 1)) : PlanarMatching (n + n) :=
  (diagGenTL n i).matching

/-- Every diagrammatic generator `diagGenTL n i` has zero closed circles. -/
@[simp]
theorem circles_diagGenTL (n : ℕ) (i : Fin (n - 1)) : (diagGenTL n i).circles = 0 := by
  simp [diagGenTL, circles_e2TL]

/-- `diagGenTL n i` equals `TLDiagram.mk (diagGen n i) 0`. -/
theorem diagGenTL_eq_mk (n : ℕ) (i : Fin (n - 1)) :
    diagGenTL n i = ⟨diagGen n i, 0⟩ := by
  ext : 1
  · rfl
  · exact circles_diagGenTL n i

private theorem e2TL_comp_e2TL : e2TL.comp e2TL = ⟨e2TL.matching, 1⟩ := by
  unfold e2TL
  rw [TLDiagram.comp_assoc, ← TLDiagram.comp_assoc TLDiagram.cup, TLDiagram.cup_comp_cap]
  have h1 : (⟨(TLDiagram.id 0).matching, 1⟩ : TLDiagram 0 0).comp TLDiagram.cup =
      ⟨TLDiagram.cup.matching, 1⟩ := by
    ext : 1
    · rw [TLDiagram.matching_comp]
      simp
    · simp
  rw [h1]
  ext : 1 <;> simp [TLDiagram.matching_comp]

/-- Relation 1 on diagrams: `e_i ≫ e_i` has matching `e_i` and `1` closed loop. -/
theorem diagGenTL_comp_self (n : ℕ) (i : Fin (n - 1)) :
    (diagGenTL n i).comp (diagGenTL n i) = ⟨diagGen n i, 1⟩ := by
  unfold diagGenTL
  rw [tlDiagram_comp_cast_cast, TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.id_comp, TLDiagram.id_comp, e2TL_comp_e2TL]
  ext : 1 <;> simp [diagGen, diagGenTL]

/-- Vertical reflection fixes `e2TL`. -/
theorem verticalReflect_e2TL : TLDiagram.verticalReflect 2 2 e2TL = e2TL := by
  unfold e2TL
  rw [verticalReflect_comp, TLDiagram.verticalReflect_cup, TLDiagram.verticalReflect_cap]

/-- Vertical reflection commutes with tensor product. -/
theorem verticalReflect_tensor {n₁ m₁ n₂ m₂ : ℕ} (f : TLDiagram n₁ m₁) (g : TLDiagram n₂ m₂) :
    TLDiagram.verticalReflect (n₁ + n₂) (m₁ + m₂) (f.tensor g) =
      (TLDiagram.verticalReflect n₁ m₁ f).tensor (TLDiagram.verticalReflect n₂ m₂ g) := by
  ext : 1
  · refine PlanarMatching.ext fun a => Fin.ext ?_
    rw [TLDiagram.coe_verticalReflect_matching_val_apply, TLDiagram.matching_tensor,
      TLDiagram.matching_tensor, coe_cast_val_apply, coe_cast_val_apply,
      coe_insertBlock_val_apply, coe_insertBlock_val_apply]
    dsimp only
    by_cases ha1 : a.val < m₁
    · have hlt1 : ¬ (n₁ + n₂ + (m₁ + m₂) - 1 - a.val < n₁) := by omega
      have hlt2 : ¬ (n₁ + n₂ + (m₁ + m₂) - 1 - a.val < n₁ + (n₂ + m₂)) := by omega
      simp only [hlt1, hlt2, ha1, ↓reduceDIte, TLDiagram.coe_verticalReflect_matching_val_apply]
      have harg : (⟨n₁ + n₂ + (m₁ + m₂) - 1 - a.val - (n₂ + m₂), by omega⟩ : Fin (n₁ + m₁)) =
          ⟨n₁ + m₁ - 1 - a.val, by omega⟩ := by ext; dsimp; omega
      have hlt := (f.matching.val.val ⟨n₁ + m₁ - 1 - a.val, by omega⟩).isLt
      rw [harg]; split_ifs <;> omega
    · simp only [ha1, ↓reduceDIte]
      by_cases ha2 : a.val < m₁ + (m₂ + n₂)
      · have hlt1 : ¬ (n₁ + n₂ + (m₁ + m₂) - 1 - a.val < n₁) := by omega
        have hlt2 : n₁ + n₂ + (m₁ + m₂) - 1 - a.val < n₁ + (n₂ + m₂) := by omega
        simp only [hlt1, hlt2, ha2, ↓reduceDIte, TLDiagram.coe_verticalReflect_matching_val_apply]
        have harg : (⟨n₁ + n₂ + (m₁ + m₂) - 1 - a.val - n₁, by omega⟩ : Fin (n₂ + m₂)) =
            ⟨n₂ + m₂ - 1 - (a.val - m₁), by omega⟩ := by ext; dsimp; omega
        have hlt := (g.matching.val.val ⟨n₂ + m₂ - 1 - (a.val - m₁), by omega⟩).isLt
        rw [harg]; omega
      · simp only [show n₁ + n₂ + (m₁ + m₂) - 1 - a.val < n₁ by omega, ha2, ↓reduceDIte,
          TLDiagram.coe_verticalReflect_matching_val_apply]
        have harg : (⟨n₁ + n₂ + (m₁ + m₂) - 1 - a.val, by omega⟩ : Fin (n₁ + m₁)) =
            ⟨n₁ + m₁ - 1 - (a.val - (m₂ + n₂)), by omega⟩ := by ext; dsimp; omega
        have hlt := (f.matching.val.val ⟨n₁ + m₁ - 1 - (a.val - (m₂ + n₂)), by omega⟩).isLt
        rw [harg]; split_ifs <;> omega
  · simp

/-- Vertical reflection fixes every diagrammatic generator `diagGenTL n i`. -/
theorem verticalReflect_diagGenTL (n : ℕ) (i : Fin (n - 1)) :
    TLDiagram.verticalReflect n n (diagGenTL n i) = diagGenTL n i := by
  unfold diagGenTL
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : TLDiagram a a),
      TLDiagram.verticalReflect b b (TLDiagram.cast h h x) =
        TLDiagram.cast h h (TLDiagram.verticalReflect a a x) := by
    intro _ _ h x; subst h
    simp only [TLDiagram.cast_refl, Equiv.refl_apply]
  rw [hcast, verticalReflect_tensor, verticalReflect_tensor,
    TLDiagram.verticalReflect_id, TLDiagram.verticalReflect_id, verticalReflect_e2TL]

/-- Left zigzag identity: `(cup ⊗ id 1) ≫ (id 1 ⊗ cap) = id 1`. -/
theorem cup_tensor_id_comp_id_tensor_cap :
    (TLDiagram.cup.tensor (TLDiagram.id 1)).comp ((TLDiagram.id 1).tensor TLDiagram.cap) =
      TLDiagram.id 1 := by
  have h := tensor_id_one_comp_id_tensor_cap TLDiagram.cup
  have hdrag : (TLDiagram.dragRight 0 1).symm TLDiagram.cup = TLDiagram.id 1 := by
    rw [← TLDiagram.dragRight_id_one, Equiv.symm_apply_apply]
  exact h.trans hdrag

/-- Right zigzag identity: `(id 1 ⊗ cup) ≫ (cap ⊗ id 1) = id 1`. -/
theorem id_tensor_cup_comp_cap_tensor_id :
    ((TLDiagram.id 1).tensor TLDiagram.cup).comp (TLDiagram.cap.tensor (TLDiagram.id 1)) =
      TLDiagram.id 1 := by
  have h := congrArg (TLDiagram.verticalReflect 1 1) cup_tensor_id_comp_id_tensor_cap
  rw [verticalReflect_comp, TLDiagram.verticalReflect_id] at h
  have h1 : TLDiagram.verticalReflect 3 1 ((TLDiagram.id 1).tensor TLDiagram.cap) =
      (TLDiagram.id 1).tensor TLDiagram.cup := by
    have ht := verticalReflect_tensor (TLDiagram.id 1) TLDiagram.cap
    rw [TLDiagram.verticalReflect_id, TLDiagram.verticalReflect_cap] at ht
    exact ht
  have h2 : TLDiagram.verticalReflect 1 3 (TLDiagram.cup.tensor (TLDiagram.id 1)) =
      TLDiagram.cap.tensor (TLDiagram.id 1) := by
    have ht := verticalReflect_tensor TLDiagram.cup (TLDiagram.id 1)
    rw [TLDiagram.verticalReflect_cup, TLDiagram.verticalReflect_id] at ht
    exact ht
  rw [h1, h2] at h
  exact h

/-- Sliding a cap across the 2-strand generator: `(e ⊗ id 1) ≫ (id 1 ⊗ cap) = cap ⊗ id 1`. -/
theorem e2_tensor_id_comp_id_tensor_cap :
    (e2TL.tensor (TLDiagram.id 1)).comp ((TLDiagram.id 1).tensor TLDiagram.cap) =
      TLDiagram.cast (by omega) (by omega) (TLDiagram.cap.tensor (TLDiagram.id 1)) := by
  unfold e2TL
  have h1 : (TLDiagram.cap.comp TLDiagram.cup).tensor (TLDiagram.id 1) =
      (TLDiagram.cap.tensor (TLDiagram.id 1)).comp (TLDiagram.cup.tensor (TLDiagram.id 1)) := by
    rw [TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]
  rw [h1, TLDiagram.comp_assoc, cup_tensor_id_comp_id_tensor_cap, TLDiagram.comp_id,
    TLDiagram.cast_refl, Equiv.refl_apply]

/-- Composing `e2TL` with `cap` closes one loop and leaves `cap`. -/
theorem e2TL_comp_cap : e2TL.comp TLDiagram.cap = ⟨TLDiagram.cap.matching, 1⟩ := by
  rw [e2TL_def, TLDiagram.comp_assoc, TLDiagram.cup_comp_cap]
  ext : 1
  · rw [TLDiagram.matching_comp]
    simp
  · simp

private theorem zigzag_left :
    ((e2TL.tensor (TLDiagram.id 1)).comp ((TLDiagram.id 1).tensor e2TL)).comp
      (e2TL.tensor (TLDiagram.id 1)) = e2TL.tensor (TLDiagram.id 1) := by
  unfold e2TL
  have hL : (TLDiagram.cap.comp TLDiagram.cup).tensor (TLDiagram.id 1) =
      (TLDiagram.cap.tensor (TLDiagram.id 1)).comp (TLDiagram.cup.tensor (TLDiagram.id 1)) := by
    rw [TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]
  have hR : (TLDiagram.id 1).tensor (TLDiagram.cap.comp TLDiagram.cup) =
      ((TLDiagram.id 1).tensor TLDiagram.cap).comp ((TLDiagram.id 1).tensor TLDiagram.cup) := by
    rw [TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]
  rw [hL, hR]
  simp only [TLDiagram.comp_assoc]
  rw [← TLDiagram.comp_assoc (TLDiagram.cup.tensor (TLDiagram.id 1)),
    cup_tensor_id_comp_id_tensor_cap, TLDiagram.id_comp,
    ← TLDiagram.comp_assoc ((TLDiagram.id 1).tensor TLDiagram.cup),
    id_tensor_cup_comp_cap_tensor_id, TLDiagram.id_comp]

private theorem zigzag_right :
    (((TLDiagram.id 1).tensor e2TL).comp (e2TL.tensor (TLDiagram.id 1))).comp
      ((TLDiagram.id 1).tensor e2TL) = (TLDiagram.id 1).tensor e2TL := by
  unfold e2TL
  have hL : (TLDiagram.cap.comp TLDiagram.cup).tensor (TLDiagram.id 1) =
      (TLDiagram.cap.tensor (TLDiagram.id 1)).comp (TLDiagram.cup.tensor (TLDiagram.id 1)) := by
    rw [TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]
  have hR : (TLDiagram.id 1).tensor (TLDiagram.cap.comp TLDiagram.cup) =
      ((TLDiagram.id 1).tensor TLDiagram.cap).comp ((TLDiagram.id 1).tensor TLDiagram.cup) := by
    rw [TLDiagram.tensor_comp_tensor, TLDiagram.id_comp]
  rw [hL, hR]
  simp only [TLDiagram.comp_assoc]
  rw [← TLDiagram.comp_assoc ((TLDiagram.id 1).tensor TLDiagram.cup),
    id_tensor_cup_comp_cap_tensor_id, TLDiagram.id_comp,
    ← TLDiagram.comp_assoc (TLDiagram.cup.tensor (TLDiagram.id 1)),
    cup_tensor_id_comp_id_tensor_cap, TLDiagram.id_comp]

private theorem diagGenTL_factor_left (n i : ℕ) (hi : i + 2 < n) :
    diagGenTL n ⟨i, by omega⟩ = TLDiagram.cast (by omega) (by omega)
      ((TLDiagram.id i).tensor
        ((e2TL.tensor (TLDiagram.id 1)).tensor (TLDiagram.id (n - 3 - i)))) := by
  unfold diagGenTL
  have hid : TLDiagram.id (n - 2 - i) =
      TLDiagram.cast (by omega) (by omega)
        ((TLDiagram.id 1).tensor (TLDiagram.id (n - 3 - i))) := by
    rw [TLDiagram.id_tensor_id, tlDiagram_cast_id]
  rw [hid, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.cast_cast,
    TLDiagram.tensor_assoc, TLDiagram.tensor_cast, TLDiagram.cast_cast]

private theorem diagGenTL_factor_right (n i : ℕ) (hi : i + 2 < n) :
    diagGenTL n ⟨i + 1, by omega⟩ = TLDiagram.cast (by omega) (by omega)
      ((TLDiagram.id i).tensor
        (((TLDiagram.id 1).tensor e2TL).tensor (TLDiagram.id (n - 3 - i)))) := by
  unfold diagGenTL
  have hid : TLDiagram.id (i + 1) = (TLDiagram.id i).tensor (TLDiagram.id 1) :=
    (TLDiagram.id_tensor_id i 1).symm
  have hid2 : TLDiagram.id (n - 2 - (i + 1)) =
      TLDiagram.cast (by omega) (by omega) (TLDiagram.id (n - 3 - i)) :=
    (tlDiagram_cast_id (by omega)).symm
  dsimp only
  rw [hid, hid2, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.cast_cast,
    TLDiagram.tensor_assoc, TLDiagram.cast_cast, TLDiagram.tensor_assoc (TLDiagram.id 1),
    TLDiagram.tensor_cast, TLDiagram.cast_cast]

/-- Relation 2a on diagrams: `e_i ≫ e_{i+1} ≫ e_i = e_i`. -/
theorem diagGenTL_comp_succ_comp (n : ℕ) (i : ℕ) (hi : i + 2 < n) :
    ((diagGenTL n ⟨i, by omega⟩).comp (diagGenTL n ⟨i + 1, by omega⟩)).comp
      (diagGenTL n ⟨i, by omega⟩) = diagGenTL n ⟨i, by omega⟩ := by
  rw [diagGenTL_factor_left n i hi, diagGenTL_factor_right n i hi,
    tlDiagram_comp_cast_cast, tlDiagram_comp_cast_cast,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.id_comp, TLDiagram.id_comp, TLDiagram.id_comp, TLDiagram.id_comp, zigzag_left]

/-- Relation 2b on diagrams: `e_{i+1} ≫ e_i ≫ e_{i+1} = e_{i+1}`. -/
theorem diagGenTL_succ_comp_comp (n : ℕ) (i : ℕ) (hi : i + 2 < n) :
    ((diagGenTL n ⟨i + 1, by omega⟩).comp (diagGenTL n ⟨i, by omega⟩)).comp
      (diagGenTL n ⟨i + 1, by omega⟩) = diagGenTL n ⟨i + 1, by omega⟩ := by
  rw [diagGenTL_factor_left n i hi, diagGenTL_factor_right n i hi,
    tlDiagram_comp_cast_cast, tlDiagram_comp_cast_cast,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.id_comp, TLDiagram.id_comp, TLDiagram.id_comp, TLDiagram.id_comp, zigzag_right]

/-- Relation 3 on diagrams: disjoint generators commute (`i + 2 ≤ j`). -/
theorem diagGenTL_comp_comm (n : ℕ) {i j : Fin (n - 1)} (hij : i.val + 2 ≤ j.val) :
    (diagGenTL n i).comp (diagGenTL n j) = (diagGenTL n j).comp (diagGenTL n i) := by
  set m := j.val - (i.val + 2)
  set r := n - 2 - j.val
  have hdi : diagGenTL n i = TLDiagram.cast (by omega) (by omega)
      (((TLDiagram.id i.val).tensor e2TL).tensor
        ((TLDiagram.id m).tensor ((TLDiagram.id 2).tensor (TLDiagram.id r)))) := by
    unfold diagGenTL
    have hid : TLDiagram.id (n - 2 - i.val) = TLDiagram.cast (by omega) (by omega)
        ((TLDiagram.id m).tensor ((TLDiagram.id 2).tensor (TLDiagram.id r))) := by
      rw [TLDiagram.id_tensor_id, TLDiagram.id_tensor_id, tlDiagram_cast_id]
    rw [hid, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.cast_cast,
      TLDiagram.tensor_assoc, TLDiagram.cast_cast]
  have hdj : diagGenTL n j = TLDiagram.cast (by omega) (by omega)
      (((TLDiagram.id i.val).tensor (TLDiagram.id 2)).tensor
        ((TLDiagram.id m).tensor (e2TL.tensor (TLDiagram.id r)))) := by
    unfold diagGenTL
    have hid : TLDiagram.id j.val = TLDiagram.cast (by omega) (by omega)
        (((TLDiagram.id i.val).tensor (TLDiagram.id 2)).tensor (TLDiagram.id m)) := by
      rw [TLDiagram.id_tensor_id, TLDiagram.id_tensor_id, tlDiagram_cast_id]
    rw [hid, TLDiagram.cast_tensor, TLDiagram.cast_cast, TLDiagram.tensor_assoc,
      TLDiagram.cast_cast]
  rw [hdi, hdj, tlDiagram_comp_cast_cast, tlDiagram_comp_cast_cast,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.id_comp, TLDiagram.comp_id, TLDiagram.id_comp, TLDiagram.comp_id,
    TLDiagram.id_comp]

/-- Adding `k` vertical strands on the right of `diagGenTL n i` gives `diagGenTL (n + k) i`. -/
theorem diagGenTL_tensor_id (n k : ℕ) (i : Fin (n - 1)) :
    (diagGenTL n i).tensor (TLDiagram.id k) =
      diagGenTL (n + k) ⟨i.val, by omega⟩ := by
  unfold diagGenTL
  rw [TLDiagram.cast_tensor, TLDiagram.tensor_assoc, TLDiagram.tensor_assoc,
    TLDiagram.id_tensor_id]
  have hid : TLDiagram.id (n - 2 - i.val + k) =
      TLDiagram.cast (by omega) (by omega) (TLDiagram.id (n + k - 2 - i.val)) := by
    rw [tlDiagram_cast_id]
  rw [hid, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.tensor_cast,
    TLDiagram.cast_cast, TLDiagram.cast_cast, TLDiagram.cast_cast]

/-- Adding a vertical strand on the right of `diagGenTL n i` gives
`diagGenTL (n + 1) i.castSucc`. -/
theorem diagGenTL_tensor_id_one (n : ℕ) (i : Fin (n - 1)) :
    (diagGenTL n i).tensor (TLDiagram.id 1) =
      diagGenTL (n + 1) ⟨i.val, by omega⟩ :=
  diagGenTL_tensor_id n 1 i

end Generators

end Papers.arxiv_1503_00384
