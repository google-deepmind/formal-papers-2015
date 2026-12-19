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

public import Papers.arxiv_1503_00384.PlanarOps

import Mathlib.Tactic.WLOG
import TauCeti.Combinatorics.PlanarMatching.Associativity

/-!
# Cap Insertion, Cap Removal, and Single-Right-Cup Diagrams

This module defines cap insertion `insertCap`, cap removal `removeCap`, and the
single-right-cup diagrams `singleRightCupTL` / `singleRightCup` (`g_{n, i}` in arXiv:1503.00384),
and proves the key diagrammatic multiplication identity:
`(singleRightCupTL (n + 1) i).comp (H ⊗ id 1) = ⟨insertCap H i, 0⟩`.
-/

public section

open Equiv TauCeti

namespace Papers.arxiv_1503_00384

/-! ### Cap insertion and removal -/

/-- Inserting an innermost cap at boundary position `a` (`0 ≤ a ≤ n`) into a matching on `n + n`
points gives a matching on `(n + 1) + (n + 1)` points. -/
def insertCap {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    PlanarMatching ((n + 1) + (n + 1)) :=
  PlanarMatching.cast (by omega)
    ((PlanarMatching.cast (by omega : n + n = a.val + (n + n - a.val)) H).insertBlock
      TLDiagram.cap.matching)

/-- Removing the cap at boundary position `a` (`0 ≤ a ≤ n`) from a matching on `(n + 1) + (n + 1)`
points by contracting `(a, a + 1)`. -/
def removeCap {n : ℕ} (D : PlanarMatching ((n + 1) + (n + 1))) (a : Fin (n + 1)) :
    PlanarMatching (n + n) :=
  (PlanarMatching.cast (by omega : (n + 1) + (n + 1) = n + n + 2) D).contract ⟨a.val, by omega⟩

/-- Unified coordinate formula for `insertCap H a`: points `< a` and `≥ a + 2` follow `H`
(shifting targets `≥ a` by `+2`), while `a` and `a + 1` are paired with each other. -/
theorem coe_insertCap_val_apply {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1))
    (x : Fin ((n + 1) + (n + 1))) :
    ((insertCap H a).val.val x : ℕ) =
      if h1 : x.val < a.val then
        if (H.val.val ⟨x.val, by omega⟩ : ℕ) < a.val then (H.val.val ⟨x.val, by omega⟩ : ℕ)
        else (H.val.val ⟨x.val, by omega⟩ : ℕ) + 2
      else if h2 : x.val < a.val + 2 then
        if x.val = a.val then a.val + 1 else a.val
      else
        if (H.val.val ⟨x.val - 2, by omega⟩ : ℕ) < a.val then
          (H.val.val ⟨x.val - 2, by omega⟩ : ℕ)
        else (H.val.val ⟨x.val - 2, by omega⟩ : ℕ) + 2 := by
  unfold insertCap
  rw [coe_cast_val_apply, coe_insertBlock_val_apply]
  dsimp only
  by_cases h1 : x.val < a.val
  · simp only [h1, ↓reduceDIte, coe_cast_val_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : x.val < a.val + 2
    · simp only [h2, ↓reduceDIte, TLDiagram.cap_matching_val]
      have hcases : x.val = a.val ∨ x.val = a.val + 1 := by omega
      rcases hcases with hx | hx
      · have h0 : (⟨x.val - a.val, by omega⟩ : Fin 2) = 0 := by ext; simp [hx]
        rw [h0]; simp [hx]
      · have h1' : (⟨x.val - a.val, by omega⟩ : Fin 2) = 1 := by ext; simp [hx]
        rw [h1']; simp [hx]
    · simp only [h2, ↓reduceDIte, coe_cast_val_apply]

/-- The cap at `a` is an innermost cap of `insertCap H a`: `a` is paired with `a + 1`. -/
theorem insertCap_val_apply_self {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    ((insertCap H a).val.val ⟨a.val, by omega⟩ : ℕ) = a.val + 1 := by
  rw [coe_insertCap_val_apply]
  simp

/-- The right endpoint `a + 1` of the inserted cap is paired back with `a`. -/
theorem insertCap_val_apply_succ {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    ((insertCap H a).val.val ⟨a.val + 1, by omega⟩ : ℕ) = a.val := by
  rw [coe_insertCap_val_apply]
  simp

/-- Pointwise evaluation of `insertCap H a` at indices strictly before `a`. -/
theorem insertCap_val_apply_lt {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1))
    {x : Fin ((n + 1) + (n + 1))} (hx : (x : ℕ) < a.val) :
    ((insertCap H a).val.val x : ℕ) =
      if (H.val.val ⟨x.val, by omega⟩ : ℕ) < a.val then (H.val.val ⟨x.val, by omega⟩ : ℕ)
      else (H.val.val ⟨x.val, by omega⟩ : ℕ) + 2 := by
  rw [coe_insertCap_val_apply]
  simp only [hx, ↓reduceDIte]

/-- Pointwise evaluation of `insertCap H a` at indices `≥ a + 2`. -/
theorem insertCap_val_apply_ge {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1))
    {x : Fin ((n + 1) + (n + 1))} (hx : a.val + 2 ≤ (x : ℕ)) :
    ((insertCap H a).val.val x : ℕ) =
      if (H.val.val ⟨x.val - 2, by omega⟩ : ℕ) < a.val then (H.val.val ⟨x.val - 2, by omega⟩ : ℕ)
      else (H.val.val ⟨x.val - 2, by omega⟩ : ℕ) + 2 := by
  rw [coe_insertCap_val_apply]
  simp only [show ¬ (x.val < a.val) by omega, show ¬ (x.val < a.val + 2) by omega, ↓reduceDIte]

/-- Removing the cap just inserted at `a` recovers `H`. -/
theorem removeCap_insertCap {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    removeCap (insertCap H a) a = H := by
  refine PlanarMatching.ext fun i => Fin.ext ?_
  unfold removeCap
  rw [coe_contract_val_apply]
  dsimp only
  simp only [coe_cast_val_apply]
  by_cases hi : i.val < a.val
  · simp only [hi, ↓reduceIte]
    rw [insertCap_val_apply_lt H a hi]
    have harg : (⟨i.val, by omega⟩ : Fin (n + n)) = i := Fin.ext rfl
    rw [harg]; split_ifs <;> omega
  · simp only [hi, ↓reduceIte]
    rw [insertCap_val_apply_ge H a (by dsimp; omega)]
    have harg : (⟨i.val + 2 - 2, by omega⟩ : Fin (n + n)) = i := by ext; dsimp; omega
    rw [harg]; split_ifs <;> omega

/-- Reinserting an existing innermost cap `(a, a + 1)` into `removeCap D a` recovers `D`. -/
theorem insertCap_removeCap {n : ℕ} {D : PlanarMatching ((n + 1) + (n + 1))} {a : Fin (n + 1)}
    (ha : (D.val.val ⟨a.val, by omega⟩ : ℕ) = a.val + 1) :
    insertCap (removeCap D a) a = D := by
  have ha_succ : (D.val.val ⟨a.val + 1, by omega⟩ : ℕ) = a.val := by
    have h1 : D.val.val ⟨a.val, by omega⟩ = ⟨a.val + 1, by omega⟩ := Fin.ext ha
    have h2 := congrArg D.val.val h1
    rw [D.val.apply_apply] at h2
    exact (congrArg Fin.val h2).symm
  have hne_a : ∀ u : Fin ((n + 1) + (n + 1)), u.val ≠ a.val → u.val ≠ a.val + 1 →
      (D.val.val u : ℕ) ≠ a.val ∧ (D.val.val u : ℕ) ≠ a.val + 1 := fun u h1 h2 => by
    constructor
    · intro h
      have := congrArg D.val.val (Fin.ext h : D.val.val u = ⟨a.val, by omega⟩)
      rw [D.val.apply_apply] at this
      exact h2 (by rw [congrArg Fin.val this, ha])
    · intro h
      have := congrArg D.val.val (Fin.ext h : D.val.val u = ⟨a.val + 1, by omega⟩)
      rw [D.val.apply_apply] at this
      exact h1 (by rw [congrArg Fin.val this, ha_succ])
  refine PlanarMatching.ext fun x => Fin.ext ?_
  rw [coe_insertCap_val_apply]
  by_cases h1 : x.val < a.val
  · simp only [h1, ↓reduceDIte]
    unfold removeCap
    rw [coe_contract_val_apply]
    dsimp only
    simp only [h1, ↓reduceIte, coe_cast_val_apply]
    have harg : (⟨x.val, by omega⟩ : Fin ((n + 1) + (n + 1))) = x := Fin.ext rfl
    rw [harg]
    have ⟨hn1, hn2⟩ := hne_a x (by omega) (by omega)
    simp only [hn1, hn2, ↓reduceIte]
    split_ifs <;> omega
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : x.val < a.val + 2
    · simp only [h2, ↓reduceDIte]
      by_cases hx : x.val = a.val
      · simp only [hx, ↓reduceIte]
        rw [show x = ⟨a.val, by omega⟩ from Fin.ext hx, ha]
      · simp only [hx, ↓reduceIte]
        have hx' : x = ⟨a.val + 1, by omega⟩ := by ext; dsimp; omega
        rw [hx', ha_succ]
    · simp only [h2, ↓reduceDIte]
      unfold removeCap
      rw [coe_contract_val_apply]
      dsimp only
      simp only [show ¬ (x.val - 2 < a.val) by omega, ↓reduceIte, coe_cast_val_apply]
      have harg : (⟨x.val - 2 + 2, by omega⟩ : Fin ((n + 1) + (n + 1))) = x := by
        ext; dsimp; omega
      rw [harg]
      have ⟨hn1, hn2⟩ := hne_a x (by omega) (by omega)
      simp only [hn1, hn2, ↓reduceIte]
      split_ifs <;> omega

/-- Bijection characterization of `insertCap H a = D`. -/
theorem insertCap_eq_iff {n : ℕ} {H : PlanarMatching (n + n)} {a : Fin (n + 1)}
    {D : PlanarMatching ((n + 1) + (n + 1))} :
    insertCap H a = D ↔ (D.val.val ⟨a.val, by omega⟩ : ℕ) = a.val + 1 ∧ H = removeCap D a := by
  constructor
  · rintro rfl
    exact ⟨insertCap_val_apply_self H a, (removeCap_insertCap H a).symm⟩
  · rintro ⟨ha, rfl⟩
    exact insertCap_removeCap ha

/-- Inserting a cap at position `n` is literally tensoring `H` on the right with `id 1`. -/
theorem insertCap_last {n : ℕ} (H : PlanarMatching (n + n)) :
    insertCap H (Fin.last n) = ((TLDiagram.mk H 0).tensor (TLDiagram.id 1)).matching := by
  refine PlanarMatching.ext fun a => Fin.ext ?_
  rw [coe_insertCap_val_apply, TLDiagram.matching_tensor, coe_cast_val_apply,
    coe_insertBlock_val_apply]
  dsimp only [Fin.val_last]
  by_cases h1 : a.val < n
  · simp only [h1, ↓reduceDIte]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : a.val < n + 2
    · simp only [h2, ↓reduceDIte, TLDiagram.matching_id, coe_nested_val_apply]
      split_ifs <;> omega
    · simp only [h2, ↓reduceDIte]

/-- Capform factorization of `insertCap H a`: as a `2n + 2 → 0` diagram, `insertCap H a` is
`(id a ⊗ cap ⊗ id (2n - a)) ≫ toCapform H`. -/
theorem toCapform_insertCap {n : ℕ} (H : PlanarMatching (n + n)) (a : Fin (n + 1)) :
    (⟨insertCap H a, 0⟩ : TLDiagram ((n + 1) + (n + 1)) 0) =
      TLDiagram.cast (by omega) rfl
        (((TLDiagram.id a.val).tensor (TLDiagram.cap.tensor (TLDiagram.id (n + n - a.val)))).comp
          (TLDiagram.cast (by omega) rfl (⟨H, 0⟩ : TLDiagram (n + n) 0))) := by
  set H' : TLDiagram a.val (n + n - a.val) :=
    ⟨PlanarMatching.cast (by omega : n + n = a.val + (n + n - a.val)) H, 0⟩
  have h1 : H'.tensor TLDiagram.cap =
      ((TLDiagram.id a.val).tensor TLDiagram.cap).comp (H'.tensor (TLDiagram.id 0)) := by
    rw [TLDiagram.tensor_comp_tensor, TLDiagram.id_comp, TLDiagram.comp_id]
  rw [TLDiagram.tensor_id_zero] at h1
  have h2 := congrArg toCapform h1
  rw [toCapform_comp, TLDiagram.tensor_assoc, tlDiagram_cast_comp] at h2
  have hleft : (⟨insertCap H a, 0⟩ : TLDiagram ((n + 1) + (n + 1)) 0) =
      TLDiagram.cast (by omega) rfl (toCapform (H'.tensor TLDiagram.cap)) := by
    ext : 1
    · simp only [TLDiagram.matching_cast, matching_toCapform, TLDiagram.matching_tensor, insertCap,
        PlanarMatching.cast_cast]
      rfl
    · simp [H']
  have hcapH' : TLDiagram.cast (by omega : a.val + (n + n - a.val)
    = a.val + (0 + (n + n - a.val))) rfl
      (toCapform H') = TLDiagram.cast (by omega) rfl (⟨H, 0⟩ : TLDiagram (n + n) 0) := by
    ext : 1 <;> simp [H']
  rw [hleft, h2, TLDiagram.cast_cast, hcapH']
  rfl

/-- **Shifting an innermost cap one step to the left**: composing `e_k` below `insertCap H (k + 1)`
shifts the innermost cap from `k + 1` to `k`, closing zero circles. -/
theorem diagGenTL_comp_insertCap {n : ℕ} (H : PlanarMatching (n + n)) (k : Fin n) :
    (diagGenTL (n + 1) ⟨k.val, by omega⟩).comp ⟨insertCap H k.succ, 0⟩ =
      ⟨insertCap H k.castSucc, 0⟩ := by
  apply toCapform_injective
  rw [toCapform_comp]
  have hcap_succ : toCapform (⟨insertCap H k.succ, 0⟩ : TLDiagram (n + 1) (n + 1)) =
      ⟨insertCap H k.succ, 0⟩ := by ext : 1 <;> simp
  have hcap_cast : toCapform (⟨insertCap H k.castSucc, 0⟩ : TLDiagram (n + 1) (n + 1)) =
      ⟨insertCap H k.castSucc, 0⟩ := by ext : 1 <;> simp
  rw [hcap_succ, hcap_cast, toCapform_insertCap H k.succ, toCapform_insertCap H k.castSucc]
  set r := n + n - (k.val + 1)
  have hleft_gen : (diagGenTL (n + 1) ⟨k.val, by omega⟩).tensor (TLDiagram.id (n + 1)) =
      TLDiagram.cast (by omega) (by omega)
        ((TLDiagram.id k.val).tensor ((e2TL.tensor (TLDiagram.id 1)).tensor (TLDiagram.id r))) := by
    rw [diagGenTL_tensor_id, diagGenTL_def]
    have hid : TLDiagram.id (n + 1 + (n + 1) - 2 - k.val) =
        TLDiagram.cast (by omega) (by omega) ((TLDiagram.id 1).tensor (TLDiagram.id r)) := by
      rw [TLDiagram.id_tensor_id, tlDiagram_cast_id]
    rw [hid, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.cast_cast,
      TLDiagram.tensor_assoc e2TL, TLDiagram.tensor_cast, TLDiagram.cast_cast]
  have hmid_cap : (TLDiagram.id (k.val + 1)).tensor (TLDiagram.cap.tensor (TLDiagram.id r)) =
      TLDiagram.cast (by omega) (by omega)
        ((TLDiagram.id k.val).tensor
          (((TLDiagram.id 1).tensor TLDiagram.cap).tensor (TLDiagram.id r))) := by
    rw [← TLDiagram.id_tensor_id k.val 1, TLDiagram.tensor_assoc, TLDiagram.tensor_assoc,
      TLDiagram.tensor_cast, TLDiagram.cast_cast]
  rw [hleft_gen, tlDiagram_cast_comp]
  have hinner : TLDiagram.cast (by omega) rfl
      (TLDiagram.cast (by omega : k.succ.val + (2 + (n + n - k.succ.val)) = (n + 1) + (n + 1)) rfl
        (((TLDiagram.id k.succ.val).tensor
            (TLDiagram.cap.tensor (TLDiagram.id (n + n - k.succ.val)))).comp
          (TLDiagram.cast (by omega : n + n = k.succ.val + (0 + (n + n - k.succ.val))) rfl
            (⟨H, 0⟩ : TLDiagram (n + n) 0)))) =
      ((TLDiagram.id k.val).tensor
          (((TLDiagram.id 1).tensor TLDiagram.cap).tensor (TLDiagram.id r))).comp
        (TLDiagram.cast (by omega : n + n = k.val + (1 + 0 + r)) rfl
          (⟨H, 0⟩ : TLDiagram (n + n) 0)) := by
    -- Unfold `k.succ.val = k.val + 1` and fold `r = n + n - (k.val + 1)` definitionally.
    change TLDiagram.cast (by omega) rfl
      (TLDiagram.cast (by omega : k.val + 1 + (2 + r) = (n + 1) + (n + 1)) rfl
        (((TLDiagram.id (k.val + 1)).tensor (TLDiagram.cap.tensor (TLDiagram.id r))).comp
          (TLDiagram.cast (by omega : n + n = k.val + 1 + (0 + r)) rfl
            (⟨H, 0⟩ : TLDiagram (n + n) 0)))) = _
    rw [hmid_cap, tlDiagram_cast_comp, TLDiagram.cast_cast, TLDiagram.cast_cast,
      TLDiagram.cast_refl, Equiv.refl_apply, TLDiagram.cast_cast]
  rw [hinner, ← TLDiagram.comp_assoc, TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.id_comp, TLDiagram.id_comp, e2_tensor_id_comp_id_tensor_cap,
    TLDiagram.cast_tensor, TLDiagram.tensor_cast, tlDiagram_cast_comp, TLDiagram.cast_cast]
  have hright_fac : (TLDiagram.id k.val).tensor
        ((TLDiagram.cap.tensor (TLDiagram.id 1)).tensor (TLDiagram.id r)) =
      TLDiagram.cast (by omega) (by omega)
        ((TLDiagram.id k.castSucc.val).tensor
          (TLDiagram.cap.tensor (TLDiagram.id (n + n - k.castSucc.val)))) := by
    rw [TLDiagram.tensor_assoc, TLDiagram.id_tensor_id]
    have hid : TLDiagram.id (1 + r) =
        TLDiagram.cast (by simp only [Fin.val_castSucc, r]; omega)
          (by simp only [Fin.val_castSucc, r]; omega)
          (TLDiagram.id (n + n - k.castSucc.val)) := by
      rw [tlDiagram_cast_id]
    rw [hid, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.tensor_cast,
      TLDiagram.cast_cast]
    simp only [Fin.val_castSucc]
  rw [hright_fac, tlDiagram_cast_comp, TLDiagram.cast_cast, TLDiagram.cast_cast,
    TLDiagram.cast_cast]

/-- **Closing a loop on an existing bottom cap**: composing `e_i` below `insertCap H i` closes one
loop and leaves `insertCap H i` unchanged. -/
theorem diagGenTL_comp_insertCap_self {n : ℕ} (H : PlanarMatching (n + n)) (i : Fin (n + 1 - 1)) :
    let a : Fin (n + 1) := ⟨i.val, by omega⟩
    (diagGenTL (n + 1) i).comp ⟨insertCap H a, 0⟩ = ⟨insertCap H a, 1⟩ := by
  intro a
  apply toCapform_injective
  rw [toCapform_comp]
  have hcap : toCapform (⟨insertCap H a, 0⟩ : TLDiagram (n + 1) (n + 1)) = ⟨insertCap H a, 0⟩ := by
    ext : 1 <;> simp
  rw [hcap, toCapform_insertCap H a]
  set r := n + n - a.val
  have hgen : (diagGenTL (n + 1) i).tensor (TLDiagram.id (n + 1)) =
      TLDiagram.cast (by omega) (by omega)
        ((TLDiagram.id a.val).tensor (e2TL.tensor (TLDiagram.id r))) := by
    rw [diagGenTL_tensor_id, diagGenTL_def]
    have hid : TLDiagram.id (n + 1 + (n + 1) - 2 - i.val) =
        TLDiagram.cast (by dsimp [a, r]; omega) (by dsimp [a, r]; omega) (TLDiagram.id r) := by
      rw [tlDiagram_cast_id]
    rw [hid, TLDiagram.tensor_cast, TLDiagram.tensor_cast, TLDiagram.cast_cast]
  rw [hgen, tlDiagram_cast_comp, TLDiagram.cast_cast, TLDiagram.cast_refl, Equiv.refl_apply,
    ← TLDiagram.comp_assoc, TLDiagram.tensor_comp_tensor, TLDiagram.tensor_comp_tensor,
    TLDiagram.id_comp, TLDiagram.id_comp, e2TL_comp_cap]
  have hcirc : (TLDiagram.id a.val).tensor
      ((⟨TLDiagram.cap.matching, 1⟩ : TLDiagram 2 0).tensor (TLDiagram.id r)) =
      ⟨((TLDiagram.id a.val).tensor (TLDiagram.cap.tensor (TLDiagram.id r))).matching, 1⟩ := by
    ext : 1 <;> simp [TLDiagram.matching_tensor]
  rw [hcirc]
  ext : 1
  · have hm := congrArg TLDiagram.matching (toCapform_insertCap H a)
    simp only [TLDiagram.matching_cast, TLDiagram.matching_comp, matching_toCapform] at hm ⊢
    exact hm.symm
  · have hc := congrArg TLDiagram.circles (toCapform_insertCap H a)
    simp only [TLDiagram.circles_cast, TLDiagram.circles_comp, TLDiagram.circles_tensor,
      TLDiagram.circles_id, TLDiagram.circles_cap, circles_toCapform, zero_add, add_zero] at hc ⊢
    dsimp only [r]
    omega

/-! ### Single-right-cup diagrams `g_{n, i}` -/

/-- The single-right-cup diagram `g_{n, i+1}` (`0 ≤ i < n`) as a `TLDiagram n n`, defined
recursively via `g_{n, n} = id n` and `g_{n+1, j} = e_n ∘ (g_{n, j} ⊗ id 1)`. -/
def singleRightCupTL : (n : ℕ) → Fin n → TLDiagram n n
  | 0, i => i.elim0
  | 1, _ => TLDiagram.id 1
  | n + 2, i =>
    Fin.lastCases (TLDiagram.id (n + 2))
      (fun j => ((singleRightCupTL (n + 1) j).tensor (TLDiagram.id 1)).comp
        (diagGenTL (n + 2) (Fin.last n))) i

/-- The underlying planar matching of the single-right-cup diagram `g_{n, i+1}`. -/
def singleRightCup (n : ℕ) (i : Fin n) : PlanarMatching (n + n) :=
  (singleRightCupTL n i).matching

/-- The last single-right-cup diagram `g_{n + 1, n + 1}` is the identity diagram `id (n + 1)`. -/
@[simp]
theorem singleRightCupTL_last (n : ℕ) :
    singleRightCupTL (n + 1) (Fin.last n) = TLDiagram.id (n + 1) := by
  cases n <;> simp [singleRightCupTL]

/-- Inductive step for `singleRightCupTL`: `g_{n + 2, j + 1}` equals
`(g_{n + 1, j + 1} ⊗ id 1) ≫ e_{n + 1}`. -/
@[simp]
theorem singleRightCupTL_castSucc (n : ℕ) (j : Fin (n + 1)) :
    singleRightCupTL (n + 2) j.castSucc =
      ((singleRightCupTL (n + 1) j).tensor (TLDiagram.id 1)).comp
        (diagGenTL (n + 2) (Fin.last n)) := by
  simp [singleRightCupTL]

/-- Alternative left-to-right recursion: `g_{n+1, k+1} = e_{k+1} ≫ g_{n+1, k+2}` (i.e.
`g_{n+1, k+2} * e_{k+1}` in stacking order). -/
theorem diagGenTL_comp_singleRightCupTL_succ :
    ∀ (n : ℕ) (k : Fin n),
      (diagGenTL (n + 1) ⟨k.val, by omega⟩).comp (singleRightCupTL (n + 1) k.succ) =
        singleRightCupTL (n + 1) k.castSucc
  | 0, k => k.elim0
  | n + 1, k => by
    refine Fin.lastCases ?_ ?_ k
    · have h1 : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
      rw [h1, singleRightCupTL_last, TLDiagram.comp_id, singleRightCupTL_castSucc,
        singleRightCupTL_last, TLDiagram.id_tensor_id, TLDiagram.id_comp]
      rfl
    · intro j
      have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
      rw [hsucc, singleRightCupTL_castSucc, singleRightCupTL_castSucc, ← TLDiagram.comp_assoc]
      have hgen : diagGenTL (n + 2) ⟨j.castSucc.val, by omega⟩ =
          (diagGenTL (n + 1) ⟨j.val, by omega⟩).tensor (TLDiagram.id 1) :=
        (diagGenTL_tensor_id_one (n + 1) ⟨j.val, by omega⟩).symm
      rw [hgen, TLDiagram.tensor_comp_tensor, TLDiagram.id_comp,
        diagGenTL_comp_singleRightCupTL_succ n j]

/-- **Key diagrammatic multiplication theorem**: for every `n`-strand diagram `H` and every
`i : Fin (n + 1)`, stacking `H ⊗ id 1` on top of `g_{n+1, i+1}` equals `insertCap H i`
with zero closed loops. -/
theorem singleRightCupTL_comp_tensor_id_one {n : ℕ} (H : PlanarMatching (n + n))
    (i : Fin (n + 1)) :
    (singleRightCupTL (n + 1) i).comp ((TLDiagram.mk H 0).tensor (TLDiagram.id 1)) =
      ⟨insertCap H i, 0⟩ := by
  suffices ∀ d (hd : d ≤ n),
      (singleRightCupTL (n + 1) ⟨n - d, by omega⟩).comp
        ((TLDiagram.mk H 0).tensor (TLDiagram.id 1)) =
      ⟨insertCap H ⟨n - d, by omega⟩, 0⟩ by
    have h := this (n - i.val) (by omega)
    have hi : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := by ext; simp only; omega
    simpa [hi] using h
  intro d hd
  induction d with
  | zero =>
    have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
    rw [hlast, singleRightCupTL_last, TLDiagram.id_comp]
    ext : 1
    · exact (insertCap_last H).symm
    · simp
  | succ d ih =>
    have hih := ih (by omega)
    set k : Fin n := ⟨n - (d + 1), by omega⟩
    have hk_succ : k.succ = ⟨n - d, by omega⟩ := by ext; simp only [Fin.succ_mk, k]; omega
    have hk_cast : k.castSucc = ⟨n - (d + 1), by omega⟩ := rfl
    rw [← hk_cast, ← diagGenTL_comp_singleRightCupTL_succ n k, TLDiagram.comp_assoc,
      hk_succ, hih, ← hk_succ, diagGenTL_comp_insertCap H k]

/-- Every single-right-cup diagram `singleRightCupTL n i` has zero closed circles. -/
@[simp]
theorem circles_singleRightCupTL (n : ℕ) (i : Fin n) : (singleRightCupTL n i).circles = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h := singleRightCupTL_comp_tensor_id_one (PlanarMatching.nested n) i
    have hc := congrArg TLDiagram.circles h
    simp only [TLDiagram.circles_comp, TLDiagram.circles_tensor, TLDiagram.circles_id] at hc
    omega

/-- `singleRightCupTL n i` equals `TLDiagram.mk (singleRightCup n i) 0`. -/
theorem singleRightCupTL_eq_mk (n : ℕ) (i : Fin n) :
    singleRightCupTL n i = ⟨singleRightCup n i, 0⟩ := by
  ext : 1
  · rfl
  · exact circles_singleRightCupTL n i

/-- `g_{n, n} = id n` on planar matchings. -/
@[simp]
theorem singleRightCup_last (n : ℕ) :
    singleRightCup (n + 1) (Fin.last n) = PlanarMatching.nested (n + 1) := by
  simp [singleRightCup]

/-- `singleRightCup (n + 1) i` is `insertCap (PlanarMatching.nested n) i`. -/
theorem singleRightCup_eq_insertCap_nested (n : ℕ) (i : Fin (n + 1)) :
    singleRightCup (n + 1) i = insertCap (PlanarMatching.nested n) i := by
  have h := singleRightCupTL_comp_tensor_id_one (PlanarMatching.nested n) i
  have hid0 : (⟨PlanarMatching.nested n, 0⟩ : TLDiagram n n) = TLDiagram.id n := by
    ext : 1 <;> simp
  rw [hid0, TLDiagram.id_tensor_id, TLDiagram.comp_id, singleRightCupTL_eq_mk] at h
  exact congrArg TLDiagram.matching h

/-- `singleRightCup (n + 1) i` is injective in `i`. -/
theorem singleRightCup_injective (n : ℕ) : Function.Injective (singleRightCup (n + 1)) := by
  intro i j hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  rw [singleRightCup_eq_insertCap_nested, singleRightCup_eq_insertCap_nested] at hij
  have h1 := insertCap_val_apply_self (PlanarMatching.nested n) i
  rw [hij, insertCap_val_apply_lt (PlanarMatching.nested n) j hlt, coe_nested_val_apply] at h1
  dsimp only at h1
  split_ifs at h1 <;> omega

end Papers.arxiv_1503_00384
