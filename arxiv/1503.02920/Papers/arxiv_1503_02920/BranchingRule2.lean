module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianer Chen, Chao Xu, "Dealing With
   4-Variables by Resolution: An Improved MaxSAT Algorithm", arXiv:1503.02920,
   https://arxiv.org/abs/1503.02920. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1503_02920.BranchingRule2Helpers
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# B-Rule 2 (Lemma `br2`, Bliznets–Golovnev 2012): Soundness and Completeness

This module proves full soundness, vector-family bounds, `charSum` dominance, and `NoBRule2`
completeness for the executable 3-variable branching rule `bRule2Step`, establishing **Lemma `br2`**
of Section 4 of Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT
Algorithm* (`arXiv:1503.02920`).

## Main results

* `Papers.arxiv_1503_02920.bRule2OnLit_sound`, `bRule2Step_sound`, `bRule2Step_none_spec`:
  soundness and `NoBRule2` characterization of `bRule2Step`.
* `Papers.arxiv_1503_02920.lemma_br2`: Lemma `br2` (B-Rule 2).
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

/-- Executable Case 3b of B-Rule 2 (every literal in `pool` is a singleton). -/
@[expose] def bRule2Case3b (F rest : CNF ℕ) (k : ℕ) (z : Literal ℕ)
    (c₁' c₂' : Clause ℕ) : List (CNF ℕ × ℕ) :=
  match c₁'.find? (fun y => decide (y ∈ c₂' ∧ litOcc rest y = 0)) with
  | some y => [(assignLit F y.negate, k - 1)]
  | none =>
    if c₁'.length = 2 ∨ c₂'.length = 2 then
      match c₁'.find? (fun y => decide (y ∈ c₂')) with
      | some y =>
        [reduceOnce (assignLit F y) (k - litOcc F y),
         reduceOnce (assignLit F y.negate) (k - 1)]
      | none => []
    else
      -- Subcase 3b(iii): c₁' and c₂' are the same 3 singletons {y₁, y₂, y₃}
      let threes := c₁'.filter (fun y => decide (litOcc F y = 3))
      if 2 ≤ threes.length then
        let y₂ := threes.headD z
        let y₃ := (threes.filter (· ≠ y₂)).headD z
        let y₁ := (c₁'.filter (fun y => decide (y ≠ y₂ ∧ y ≠ y₃))).headD z
        let lits := [y₁, z.negate, y₂.negate, y₃.negate]
        [(assignLits F lits, k - satByLits F lits),
         (assignLit F y₁.negate, k - 1)]
      else
        let fours := c₁'.filter (fun y => decide (litOcc F y = 4))
        let y₁ := fours.headD z
        let y₂ := (fours.filter (· ≠ y₁)).headD z
        [(assignLits F [y₁, z.negate], k - satByLits F [y₁, z.negate]),
         (assignLits F [y₁.negate, y₂, z.negate],
           k - satByLits F [y₁.negate, y₂, z.negate]),
         reduceOnce (assignLits F [y₁.negate, y₂.negate]) (k - 2)]

/-- Executable B-Rule 2 branching on a `(2, 1)`-literal `z`. Returns a list of child instances
whose branching vector belongs to `{[1], [6, 1], [4, 2], [3, 3], [5, 6, 3]}`. -/
@[expose] def bRule2OnLit (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : List (CNF ℕ × ℕ) :=
  match extractClause (fun c => decide (z ∈ c)) F with
  | none => []
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z ∈ c)) rest1 with
    | none => []
    | some (c₂, rest2) =>
      match extractClause (fun c => decide (z.negate ∈ c)) rest2 with
      | none => []
      | some (c₃, rest) =>
        let c₁' := c₁.filter (· ≠ z)
        let c₂' := c₂.filter (· ≠ z)
        let c₃' := c₃.filter (· ≠ z.negate)
        let L := (c₁' ++ c₂' ++ c₃').eraseDups
        let S := rest.filter (fun c => L.any (fun y => decide (y.negate ∈ c)))
        let pool := (c₁' ++ c₂').eraseDups
        if 4 ≤ S.length then
          [(assignLits F (z :: L.map Std.Sat.Literal.negate), k - (2 + S.length)),
           (cleanCNF (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest), k - 1)]
        else
          -- Case 2: non-singleton (i, 1)-literal in c₁' ∪ c₂'
          match pool.find? (fun y => decide (litOcc F y.negate = 1 ∧ [y.negate] ∉ F)) with
          | some y =>
            match extractClause (fun c => decide (y.negate ∈ c)) F with
            | some (cNeg, _) =>
              let lits := y.negate :: (cNeg.filter (· ≠ y.negate)).map Std.Sat.Literal.negate
              [reduceOnce (assignLit F y) (k - litOcc F y),
               (assignLits F lits, k - satByLits F lits)]
            | none => []
          | none =>
            -- Case 3a vs Case 3b
            match pool.find? (fun y => decide (litOcc F y = 2 ∧ litOcc F y.negate = 2)) with
            | some y₁ => bRule2Case3a F rest k z y₁ c₁' c₂' pool
            | none => bRule2Case3b F rest k z c₁' c₂'

/-- Executable B-Rule 2 step: finds a `(2, 1)`-literal (any 3-variable) and applies `bRule2OnLit`.
-/
@[expose] def bRule2Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1)) with
  | some z => some (bRule2OnLit F k z)
  | none => none

private theorem ne_negate_self' (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem bRule2Case3b_sound {F rest : CNF ℕ} {k : ℕ} {z : Literal ℕ}
    {c₁ c₂ c₃ c₁' c₂' c₃' : Clause ℕ}
    (hF : IsR1to6Irreducible F) (hz : IsIJLiteral F z 2 1)
    (hperm0 : F.Perm (c₁ :: c₂ :: c₃ :: rest))
    (hcf : List.Forall₂ List.Perm (c₁ :: c₂ :: c₃ :: rest)
      ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest))
    (hc₃F : c₃ ∈ F) (hz3 : z.negate ∈ c₃) (hc₃'_eq : c₃' = c₃.filter (· ≠ z.negate))
    (hF'_irred : IsR1to6Irreducible ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest))
    (hF_iff_F' : ∀ m, YesInstance F m ↔
      YesInstance ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) m)
    (hF_litOcc_F' : ∀ l, litOcc F l =
      litOcc ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) l)
    (hF_satBy_F' : ∀ ls, satByLits F ls =
      satByLits ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) ls)
    (hF_assignLit_iff : ∀ l m, YesInstance (assignLit F l) (m - litOcc F l) ↔
      YesInstance (assignLit ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) l)
        (m - litOcc ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) l))
    (hF_assignLits_iff : ∀ {ls}, ConsistentLits ls → ∀ m,
      YesInstance (assignLits F ls) (m - satByLits F ls) ↔
      YesInstance (assignLits ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) ls)
        (m - satByLits ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) ls))
    (not_irred_F_of_F' : ∀ w,
      ¬ IsR1to6Irreducible
        (assignLit ((z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest) w) →
      ¬ IsR1to6Irreducible (assignLit F w))
    (hrest_z : litOcc rest z = 0) (hrest_zn : litOcc rest z.negate = 0)
    (hc₁'_z : z ∉ c₁' ∧ z.negate ∉ c₁') (hc₂'_z : z ∉ c₂' ∧ z.negate ∉ c₂')
    (hc₃'_z : z ∉ c₃' ∧ z.negate ∉ c₃')
    (hlen1_ge2 : 2 ≤ c₁'.length) (hlen2_ge2 : 2 ≤ c₂'.length)
    (hnd1' : c₁'.Nodup) (hnd2' : c₂'.Nodup)
    (hpool_neg_not_z : ∀ y ∈ (c₁' ++ c₂').eraseDups,
      y.negate ∉ c₁' ∧ y.negate ∉ c₂' ∧ y.negate ∉ c₃' ∧
      y.negate ∉ z :: c₁' ∧ y.negate ∉ z :: c₂' ∧ y.negate ∉ z.negate :: c₃')
    (hall_sing : ∀ y ∈ (c₁' ++ c₂').eraseDups,
      2 ≤ litOcc F y ∧ litOcc F y ≤ 4 ∧ litOcc F y.negate = 1 ∧ [y.negate] ∈ rest)
    (hpool_le3 : (c₁' ++ c₂').eraseDups.length ≤ 3) :
    ChildrenBounded F (bRule2Case3b F rest k z c₁' c₂') ∧
    ∃ vec, (vec = [1] ∨ vec = [6, 1] ∨ vec = [4, 2] ∨ vec = [3, 3] ∨ vec = [5, 6, 3]) ∧
      ValidBranching F k (bRule2Case3b F rest k z c₁' c₂') vec := by
  set F' : CNF ℕ := (z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest
  set pool := (c₁' ++ c₂').eraseDups
  have hnd_pool : pool.Nodup := List.nodup_eraseDups _
  have hmem_pool : ∀ y, y ∈ pool ↔ y ∈ c₁' ∨ y ∈ c₂' := fun y => by
    simp [pool, List.mem_eraseDups, List.mem_append]
  have cb_reduceOnce_lit : ∀ l m,
      WellFormedCNF (reduceOnce (assignLit F l) m).1 ∧
      (reduceOnce (assignLit F l) m).1.length ≤ F.length ∧
      ∀ v ∈ (reduceOnce (assignLit F l) m).1.vars, v ∈ F.vars := fun l m => by
    have hr := reduceOnce_sound (k := m) (wellFormedCNF_assignLit hF.wf l)
    exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F l)),
      fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
  have cb_assignLits : ∀ ls,
      WellFormedCNF (assignLits F ls) ∧
      (assignLits F ls).length ≤ F.length ∧
      ∀ v ∈ (assignLits F ls).vars, v ∈ F.vars := fun ls =>
    ⟨wellFormedCNF_assignLits hF.wf ls, length_assignLits_le F ls,
      fun _ hv => mem_vars_assignLits_subset hv⟩
  unfold bRule2Case3b
  cases hsub3bi : c₁'.find? (fun y => decide (y ∈ c₂' ∧ litOcc rest y = 0)) with
  | some y =>
    dsimp only
    have hy_c1 : y ∈ c₁' := List.mem_of_find?_eq_some hsub3bi
    have hy_prop := List.find?_some hsub3bi
    simp only [decide_eq_true_eq] at hy_prop
    have hy_p : y ∈ pool := (hmem_pool y).mpr (Or.inl hy_c1)
    have hsing := hall_sing y hy_p
    have hy_ne_z : y.1 ≠ z.1 := by
      intro he
      have hne1 : y ≠ z := fun e => hc₁'_z.1 (e ▸ hy_c1)
      have hne2 : y ≠ z.negate := fun e => hc₁'_z.2 (e ▸ hy_c1)
      rcases y with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only at he; subst he
      cases b₁ <;> cases b₂ <;> [exact hne1 rfl; exact hne2 rfl; exact hne2 rfl; exact hne1 rfl]
    have hiff_F' := bRule2_singleton_elim_safe (List.Perm.refl F') hrest_z hrest_zn
      hy_prop.2 hy_ne_z hsing.2.2.2 ((hF_litOcc_F' y.negate).symm.trans hsing.2.2.1) k
    have hcb : ChildrenBounded F [(assignLit F y.negate, k - 1)] := by
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact ⟨wellFormedCNF_assignLit hF.wf y.negate,
        Nat.le_of_add_right_le (length_assignLit_le F y.negate),
        fun _ hv => mem_vars_assignLit_subset hv⟩
    refine ⟨hcb, [1], Or.inl rfl, ⟨by simp, by simp⟩, ?_, .cons le_rfl .nil⟩
    simp only [List.mem_singleton, exists_eq_left]
    rw [hF_iff_F' k, hiff_F']
    have h1F : litOcc F y.negate = 1 := hsing.2.2.1
    have h1F' : litOcc F' y.negate = 1 := (hF_litOcc_F' y.negate).symm.trans h1F
    simpa [h1F, h1F'] using (hF_assignLit_iff y.negate k).symm
  | none =>
    dsimp only
    have hrest_y_pos : ∀ y ∈ c₁', y ∈ c₂' → 1 ≤ litOcc rest y := by
      intro y hy1 hy2
      by_contra h0
      have h0' : litOcc rest y = 0 := by omega
      have hf := List.find?_eq_none.mp hsub3bi y hy1
      simp [hy2, h0'] at hf
    have hnot_in_c3' : ∀ y ∈ pool, y ∉ c₃' := fun y hy hy3 => by
      have h1 := (hall_sing y hy).2.2.1
      have hy_ne_zn : y ≠ z.negate := fun e => hc₃'_z.2 (e ▸ hy3)
      have := hF.noR6 z (by rw [hz.1]; omega) hz.2 c₃ hc₃F hz3 y
        (List.mem_of_mem_filter (hc₃'_eq ▸ hy3)) hy_ne_zn
      omega
    have hnot_irred_y : ∀ y ∈ c₁', y ∈ c₂' → ¬ IsR1to6Irreducible (assignLit F y) := by
      intro y hy1 hy2
      apply not_irred_F_of_F' y
      intro hirred
      have hz0 : litOcc (assignLit F' y) z = 0 := by
        rw [litOcc_eq_zero_iff]
        intro c hc hzc
        obtain ⟨_, c₀, hc₀F', hyn, rfl⟩ := mem_assignLit_iff.mp hc
        have hzc0 : z ∈ c₀ := List.mem_of_mem_filter hzc
        simp only [F', List.mem_cons] at hc₀F'
        rcases hc₀F' with rfl | rfl | rfl | hr
        · exact hyn (List.mem_cons_of_mem z hy1)
        · exact hyn (List.mem_cons_of_mem z hy2)
        · simp only [List.mem_cons] at hzc0
          rcases hzc0 with h | h
          · exact ne_negate_self' z h
          · exact hc₃'_z.1 h
        · exact (litOcc_eq_zero_iff rest z).mp hrest_z c₀ hr hzc0
      have hzn_pos : 0 < litOcc (assignLit F' y) z.negate := by
        rw [litOcc_pos_iff]
        have hy_p : y ∈ pool := (hmem_pool y).mpr (Or.inl hy1)
        have hy_not3 : y ∉ z.negate :: c₃' := by
          simp only [List.mem_cons, not_or]
          exact ⟨fun e => hc₁'_z.2 (e ▸ hy1), hnot_in_c3' y hy_p⟩
        have hne : z.negate ≠ y.negate := fun e =>
          hc₁'_z.1 (by
            have := congrArg Std.Sat.Literal.negate e
            rw [negate_negate, negate_negate] at this; exact this ▸ hy1)
        have hmem : z.negate ∈ (z.negate :: c₃').filter (· ≠ y.negate) :=
          List.mem_filter.mpr ⟨List.mem_cons_self, by simp [hne]⟩
        exact ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, _,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hy_not3, rfl⟩,
          hmem⟩
      have := hirred.no_pure hzn_pos
      rw [negate_negate] at this; omega
    by_cases hlen2_or : c₁'.length = 2 ∨ c₂'.length = 2
    · simp only [hlen2_or, ↓reduceIte]
      obtain ⟨y₀, hy₀1, hy₀2⟩ := exists_common_of_length_two_pool_three hnd1' hnd2'
        hlen1_ge2 hlen2_ge2 hpool_le3 (fun x hx => (hmem_pool x).mpr (Or.inl hx))
        (fun x hx => (hmem_pool x).mpr (Or.inr hx))
      cases hfindy : c₁'.find? (fun y => decide (y ∈ c₂')) with
      | none =>
        have := List.find?_eq_none.mp hfindy y₀ hy₀1; simp [hy₀2] at this
      | some y =>
        dsimp only
        have hy1 : y ∈ c₁' := List.mem_of_find?_eq_some hfindy
        have hy2 : y ∈ c₂' := by have h := List.find?_some hfindy; simpa using h
        have hy_p : y ∈ pool := (hmem_pool y).mpr (Or.inl hy1)
        have hsing := hall_sing y hy_p
        have hy_ge3 : 3 ≤ litOcc F y := by
          have hr := hrest_y_pos y hy1 hy2
          rw [hF_litOcc_F', litOcc_cons, litOcc_cons, litOcc_cons]
          simp only [List.mem_cons_of_mem z hy1, List.mem_cons_of_mem z hy2, ↓reduceIte]
          omega
        have hd1 : (reduceOnce (assignLit F y) (k - litOcc F y)).2 ≤ k - 4 := by
          have hd := reduceOnce_drop_of_not_irred (k := k - litOcc F y)
            (wellFormedCNF_assignLit hF.wf y) (hnot_irred_y y hy1 hy2)
          omega
        have hn2' : ¬ IsR1to6Irreducible (assignLit F' y.negate) := by
          rcases hlen2_or with h12 | h22
          · exact not_irred_assignLit_r4 (hF'_irred.wf _ List.mem_cons_self).1
              (List.Perm.refl F') hrest_z hrest_zn hc₁'_z hc₂'_z hc₃'_z hy1 h12
              (hpool_neg_not_z y hy_p).1 (hpool_neg_not_z y hy_p).2.1
              (hpool_neg_not_z y hy_p).2.2.1
          · exact not_irred_assignLit_r4
              (hF'_irred.wf _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
              (List.Perm.swap _ _ _) hrest_z hrest_zn hc₂'_z hc₁'_z hc₃'_z hy2 h22
              (hpool_neg_not_z y hy_p).2.1 (hpool_neg_not_z y hy_p).1
              (hpool_neg_not_z y hy_p).2.2.1
        have hd2 : (reduceOnce (assignLit F y.negate) (k - 1)).2 ≤ k - 2 := by
          have hd := reduceOnce_drop_of_not_irred (k := k - 1)
            (wellFormedCNF_assignLit hF.wf y.negate) (not_irred_F_of_F' y.negate hn2')
          omega
        have hcb : ChildrenBounded F
            [reduceOnce (assignLit F y) (k - litOcc F y),
             reduceOnce (assignLit F y.negate) (k - 1)] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact cb_reduceOnce_lit y _
          · exact cb_reduceOnce_lit y.negate _
        refine ⟨hcb, [4, 2], Or.inr (Or.inr (Or.inl rfl)), validBranchVec_four_two,
          ?_, .cons hd1 (.cons hd2 .nil)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        have hbr := yesInstance_branchOnLit_iff F k y
        simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, hsing.2.2.1] at hbr
        rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf y)).2.1,
          (reduceOnce_sound (wellFormedCNF_assignLit hF.wf y.negate)).2.1]
    · simp only [hlen2_or, ↓reduceIte]
      have hc1_ge3 : 3 ≤ c₁'.length := by omega
      have hc2_ge3 : 3 ≤ c₂'.length := by omega
      have hc1_le_pool := length_le_of_nodup_subset hnd1'
        fun x hx => (hmem_pool x).mpr (Or.inl hx)
      have hc2_le_pool := length_le_of_nodup_subset hnd2'
        fun x hx => (hmem_pool x).mpr (Or.inr hx)
      have hpool_eq3 : pool.length = 3 := by omega
      have hc1_eq3 : c₁'.length = 3 := by omega
      have hc2_eq3 : c₂'.length = 3 := by omega
      have hc1_to_c2 : ∀ x ∈ c₁', x ∈ c₂' := fun x hx =>
        mem_of_nodup_subset_eq_len hnd2' hnd_pool (fun y hy => (hmem_pool y).mpr (Or.inr hy))
          (by omega) ((hmem_pool x).mpr (Or.inl hx))
      have hall_3or4 : ∀ x ∈ c₁', litOcc F x = 3 ∨ litOcc F x = 4 := by
        intro x hx
        have hx2 := hc1_to_c2 x hx
        have hr := hrest_y_pos x hx hx2
        have hge3 : 3 ≤ litOcc F x := by
          rw [hF_litOcc_F', litOcc_cons, litOcc_cons, litOcc_cons]
          simp only [List.mem_cons_of_mem z hx, List.mem_cons_of_mem z hx2, ↓reduceIte]; omega
        have hle4 := (hall_sing x ((hmem_pool x).mpr (Or.inl hx))).2.1
        omega
      set threes := c₁'.filter (fun y => decide (litOcc F y = 3))
      by_cases hthrees : 2 ≤ threes.length
      · simp only [hthrees, ↓reduceIte]
        have hth_nd : threes.Nodup := hnd1'.filter _
        obtain ⟨y₂', rest_t, hth_cons⟩ : ∃ a t, threes = a :: t := by
          rcases h : threes with _ | ⟨a, t⟩
          · rw [h] at hthrees; simp at hthrees
          · exact ⟨a, t, rfl⟩
        have hy2_def : threes.headD z = y₂' := by rw [hth_cons]; rfl
        have hrest_t_ne : rest_t ≠ [] := by
          intro hnil; rw [hth_cons, hnil] at hthrees; simp at hthrees
        have hfilt_eq : threes.filter (· ≠ y₂') = rest_t := by
          rw [hth_cons, List.filter_cons]
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hth_cons, List.nodup_cons] at hth_nd
          exact List.filter_eq_self.mpr fun x hx => by
            simp only [decide_eq_true_eq]
            rintro rfl; exact hth_nd.1 hx
        obtain ⟨y₃', _, hrt_cons⟩ := List.exists_cons_of_ne_nil hrest_t_ne
        have hy3_def : (threes.filter (· ≠ y₂')).headD z = y₃' := by
          rw [hfilt_eq, hrt_cons]; rfl
        have hy2_th : y₂' ∈ threes := by rw [hth_cons]; exact List.mem_cons_self
        have hy3_th : y₃' ∈ threes := by
          rw [hth_cons, hrt_cons]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hy2_ne_y3 : y₂' ≠ y₃' := by
          rw [hth_cons, hrt_cons, List.nodup_cons] at hth_nd
          exact fun e => hth_nd.1 (e ▸ List.mem_cons_self)
        have hy2_c1 : y₂' ∈ c₁' := List.mem_of_mem_filter hy2_th
        have hy3_c1 : y₃' ∈ c₁' := List.mem_of_mem_filter hy3_th
        have hy2_eq3 : litOcc F y₂' = 3 := decide_eq_true_eq.mp (List.mem_filter.mp hy2_th).2
        have hy3_eq3 : litOcc F y₃' = 3 := decide_eq_true_eq.mp (List.mem_filter.mp hy3_th).2
        set rem := c₁'.filter (fun y => decide (y ≠ y₂' ∧ y ≠ y₃'))
        have hrem_ne : rem ≠ [] := by
          intro hnil
          have hle := length_le_of_nodup_subset hnd1' (l₂ := [y₂', y₃']) fun x hx => by
            by_contra hnot
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
            have hmem : x ∈ rem := List.mem_filter.mpr ⟨hx, decide_eq_true hnot⟩
            rw [hnil] at hmem; cases hmem
          simp at hle; omega
        obtain ⟨y₁', _, hrem_cons⟩ := List.exists_cons_of_ne_nil hrem_ne
        have hy1_def : rem.headD z = y₁' := by rw [hrem_cons]; rfl
        have hy1_rem : y₁' ∈ rem := by rw [hrem_cons]; exact List.mem_cons_self
        have hy1_c1 : y₁' ∈ c₁' := List.mem_of_mem_filter hy1_rem
        have hy1_ne : y₁' ≠ y₂' ∧ y₁' ≠ y₃' :=
          decide_eq_true_eq.mp (List.mem_filter.mp hy1_rem).2
        have hnd_y : [y₁', y₂', y₃'].Nodup := by simp [hy1_ne.1, hy1_ne.2, hy2_ne_y3]
        have hy1_ge3 : 3 ≤ litOcc F' y₁' := by
          rw [← hF_litOcc_F']; rcases hall_3or4 y₁' hy1_c1 with h | h <;> omega
        have hs1 := hall_sing y₁' ((hmem_pool y₁').mpr (Or.inl hy1_c1))
        have hs2 := hall_sing y₂' ((hmem_pool y₂').mpr (Or.inl hy2_c1))
        have hs3 := hall_sing y₃' ((hmem_pool y₃').mpr (Or.inl hy3_c1))
        obtain ⟨hsat6, hiff_F'⟩ := bRule2_three_singletons_A hF'_irred (List.Perm.refl F')
          hrest_z hrest_zn hc₁'_z hc₃'_z hnd_y hy1_c1 (hc1_to_c2 y₁' hy1_c1)
          hy2_c1 (hc1_to_c2 y₂' hy2_c1) hy3_c1 (hc1_to_c2 y₃' hy3_c1)
          hy1_ge3 ((hF_litOcc_F' y₂').symm.trans hy2_eq3)
          ((hF_litOcc_F' y₃').symm.trans hy3_eq3)
          ((hF_litOcc_F' y₁'.negate).symm.trans hs1.2.2.1)
          hs2.2.2.2 hs3.2.2.2 k
        set lits := [y₁', z.negate, y₂'.negate, y₃'.negate]
        have hcons_lits : ConsistentLits lits := by
          have hcomp_c1 : ∀ a ∈ c₁', ∀ b ∈ c₁', a ≠ b.negate := fun a ha b hb e =>
            hF'_irred.no_taut_pair List.mem_cons_self (List.mem_cons_of_mem z hb)
              (List.mem_cons_of_mem z (e ▸ ha))
          intro l hl hln
          simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl hln
          rcases hl with rfl | rfl | rfl | rfl <;> rcases hln with h | h | h | h
          · exact (ne_negate_self' _).symm h
          · exact hc₁'_z.1 (by
              have := congrArg Std.Sat.Literal.negate h
              rw [negate_negate, negate_negate] at this; exact this ▸ hy1_c1)
          · exact hy1_ne.1 (by
              have := congrArg Std.Sat.Literal.negate h
              simpa [negate_negate] using this)
          · exact hy1_ne.2 (by
              have := congrArg Std.Sat.Literal.negate h
              simpa [negate_negate] using this)
          · rw [negate_negate] at h; exact hc₁'_z.1 (h.symm ▸ hy1_c1)
          · exact (ne_negate_self' _).symm h
          · rw [negate_negate] at h; exact hc₁'_z.2 (by rw [h, negate_negate]; exact hy2_c1)
          · rw [negate_negate] at h; exact hc₁'_z.2 (by rw [h, negate_negate]; exact hy3_c1)
          · rw [negate_negate] at h; exact hy1_ne.1 h.symm
          · rw [negate_negate] at h; exact hc₁'_z.2 (h.symm ▸ hy2_c1)
          · exact (ne_negate_self' _).symm h
          · rw [negate_negate] at h; exact hcomp_c1 y₂' hy2_c1 y₃' hy3_c1 h
          · rw [negate_negate] at h; exact hy1_ne.2 h.symm
          · rw [negate_negate] at h; exact hc₁'_z.2 (h.symm ▸ hy3_c1)
          · rw [negate_negate] at h; exact hcomp_c1 y₃' hy3_c1 y₂' hy2_c1 h
          · exact (ne_negate_self' _).symm h
        rw [hy2_def, hy3_def]
        change ChildrenBounded F
            [(assignLits F [rem.headD z, z.negate, y₂'.negate, y₃'.negate],
                k - satByLits F [rem.headD z, z.negate, y₂'.negate, y₃'.negate]),
             (assignLit F (rem.headD z).negate, k - 1)] ∧ _
        rw [hy1_def]
        have hcb : ChildrenBounded F
            [(assignLits F lits, k - satByLits F lits), (assignLit F y₁'.negate, k - 1)] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact cb_assignLits lits
          · exact ⟨wellFormedCNF_assignLit hF.wf y₁'.negate,
              Nat.le_of_add_right_le (length_assignLit_le F y₁'.negate),
              fun _ hv => mem_vars_assignLit_subset hv⟩
        refine ⟨hcb, [6, 1], Or.inr (Or.inl rfl), validBranchVec_six_one, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
            exists_eq_left]
          rw [hF_iff_F' k, hiff_F', ← hF_assignLits_iff hcons_lits k]
          have h1eq : YesInstance (assignLit F' y₁'.negate) (k - 1) ↔
              YesInstance (assignLit F y₁'.negate) (k - 1) := by
            have h1F : litOcc F y₁'.negate = 1 := hs1.2.2.1
            have h1F' : litOcc F' y₁'.negate = 1 := (hF_litOcc_F' y₁'.negate).symm.trans h1F
            simpa [h1F, h1F'] using (hF_assignLit_iff y₁'.negate k).symm
          rw [h1eq]
        · refine .cons ?_ (.cons le_rfl .nil)
          dsimp only; rw [hF_satBy_F']; dsimp only [lits] at hsat6; omega
      · simp only [hthrees, ↓reduceIte]
        set fours := c₁'.filter (fun y => decide (litOcc F y = 4))
        have hfours_ge2 : 2 ≤ fours.length := by
          have hpart : ∀ (l : List (Literal ℕ)) (p : Literal ℕ → Bool),
              (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
            intro l p
            induction l with
            | nil => simp
            | cons a t ih =>
              simp only [List.filter_cons, List.length_cons]
              cases p a <;> simp <;> omega
          have hp3 := hpart c₁' (fun y => decide (litOcc F y = 3))
          have heq_f : c₁'.filter (fun y => !decide (litOcc F y = 3)) = fours := by
            refine List.filter_congr fun y hy => ?_
            rcases hall_3or4 y hy with h3 | h4
            · simp [h3]
            · simp [h4]
          rw [heq_f] at hp3
          dsimp only [threes] at hthrees
          omega
        have hf_nd : fours.Nodup := hnd1'.filter _
        obtain ⟨y₁', rest_f, hf_cons⟩ : ∃ a t, fours = a :: t := by
          rcases h : fours with _ | ⟨a, t⟩
          · rw [h] at hfours_ge2; simp at hfours_ge2
          · exact ⟨a, t, rfl⟩
        have hy1_def : fours.headD z = y₁' := by rw [hf_cons]; rfl
        have hrest_f_ne : rest_f ≠ [] := by
          intro hnil; rw [hf_cons, hnil] at hfours_ge2; simp at hfours_ge2
        have hfilt_eq : fours.filter (· ≠ y₁') = rest_f := by
          rw [hf_cons, List.filter_cons]
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hf_cons, List.nodup_cons] at hf_nd
          exact List.filter_eq_self.mpr fun x hx => by
            simp only [decide_eq_true_eq]
            rintro rfl; exact hf_nd.1 hx
        obtain ⟨y₂', _, hrf_cons⟩ := List.exists_cons_of_ne_nil hrest_f_ne
        have hy2_def : (fours.filter (· ≠ y₁')).headD z = y₂' := by
          rw [hfilt_eq, hrf_cons]; rfl
        have hy1_f : y₁' ∈ fours := by rw [hf_cons]; exact List.mem_cons_self
        have hy2_f : y₂' ∈ fours := by
          rw [hf_cons, hrf_cons]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hy1_ne_y2 : y₁' ≠ y₂' := by
          rw [hf_cons, hrf_cons, List.nodup_cons] at hf_nd
          exact fun e => hf_nd.1 (e ▸ List.mem_cons_self)
        have hy1_c1 : y₁' ∈ c₁' := List.mem_of_mem_filter hy1_f
        have hy2_c1 : y₂' ∈ c₁' := List.mem_of_mem_filter hy2_f
        have hy1_eq4 : litOcc F y₁' = 4 := decide_eq_true_eq.mp (List.mem_filter.mp hy1_f).2
        have hy2_eq4 : litOcc F y₂' = 4 := decide_eq_true_eq.mp (List.mem_filter.mp hy2_f).2
        have hs1 := hall_sing y₁' ((hmem_pool y₁').mpr (Or.inl hy1_c1))
        have hs2 := hall_sing y₂' ((hmem_pool y₂').mpr (Or.inl hy2_c1))
        have hvb_F' := bRule2_three_singletons_B hF'_irred (List.Perm.refl F') hrest_z hrest_zn
          hc₁'_z hc₂'_z hc₃'_z hc1_eq3 hy1_ne_y2 hy1_c1 (hc1_to_c2 y₁' hy1_c1)
          hy2_c1 (hc1_to_c2 y₂' hy2_c1)
          ((hF_litOcc_F' y₁').symm.trans hy1_eq4) ((hF_litOcc_F' y₂').symm.trans hy2_eq4)
          ((hF_litOcc_F' y₁'.negate).symm.trans hs1.2.2.1)
          ((hF_litOcc_F' y₂'.negate).symm.trans hs2.2.2.1)
          hs1.2.2.2 hs2.2.2.2 k
        change ChildrenBounded F
            [(assignLits F [fours.headD z, z.negate],
                k - satByLits F [fours.headD z, z.negate]),
             (assignLits F [(fours.headD z).negate, (fours.filter (· ≠ fours.headD z)).headD z,
                z.negate],
              k - satByLits F [(fours.headD z).negate,
                (fours.filter (· ≠ fours.headD z)).headD z, z.negate]),
             reduceOnce (assignLits F [(fours.headD z).negate,
                (fours.filter (· ≠ fours.headD z)).headD z |>.negate]) (k - 2)] ∧ _
        rw [hy1_def, hy2_def]
        have hcomp_12 : y₁' ≠ y₂'.negate := fun e =>
          hF'_irred.no_taut_pair List.mem_cons_self (List.mem_cons_of_mem z hy2_c1)
            (List.mem_cons_of_mem z (e ▸ hy1_c1))
        have hcons1 : ConsistentLits [y₁', z.negate] := by
          intro l hl hln
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
          rcases hl with rfl | rfl <;> rcases hln with h | h
          · exact (ne_negate_self' _).symm h
          · exact hc₁'_z.1 (by
              have := congrArg Std.Sat.Literal.negate h
              rw [negate_negate, negate_negate] at this; exact this ▸ hy1_c1)
          · rw [negate_negate] at h; exact hc₁'_z.1 (h.symm ▸ hy1_c1)
          · exact (ne_negate_self' _).symm h
        have hcons2 : ConsistentLits [y₁'.negate, y₂', z.negate] := by
          intro l hl hln
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
          rcases hl with rfl | rfl | rfl <;> rcases hln with h | h | h
          · exact (ne_negate_self' _).symm h
          · rw [negate_negate] at h; exact hy1_ne_y2 h
          · rw [negate_negate] at h; exact hc₁'_z.2 (h ▸ hy1_c1)
          · exact hy1_ne_y2 (by
              have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this.symm)
          · exact (ne_negate_self' _).symm h
          · exact hc₁'_z.1 (by
              have := congrArg Std.Sat.Literal.negate h
              rw [negate_negate, negate_negate] at this; exact this ▸ hy2_c1)
          · rw [negate_negate] at h; exact hc₁'_z.2 (by rw [h, negate_negate]; exact hy1_c1)
          · rw [negate_negate] at h; exact hc₁'_z.1 (h.symm ▸ hy2_c1)
          · exact (ne_negate_self' _).symm h
        have hcons3 : ConsistentLits [y₁'.negate, y₂'.negate] := by
          intro l hl hln
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
          rcases hl with rfl | rfl <;> rcases hln with h | h
          · exact (ne_negate_self' _).symm h
          · rw [negate_negate] at h; exact hcomp_12 h
          · rw [negate_negate] at h; exact hcomp_12 (by
              have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this.symm)
          · exact (ne_negate_self' _).symm h
        have hsat3 : satByLits F [y₁'.negate, y₂'.negate] = 2 := by
          have hn : y₁'.negate.negate ∉ [y₂'.negate] := by
            rw [negate_negate]; simp [hcomp_12]
          rw [satByLits_cons_of_notMem hn, satByLits_cons_of_notMem (by simp), satByLits_nil,
            hs1.2.2.1]
          have hle : litOcc (assignLit F y₁'.negate) y₂'.negate ≤ 1 :=
            (litOcc_assignLit_le F y₁'.negate y₂'.negate).trans hs2.2.2.1.le
          have hu2F : [y₂'.negate] ∈ F := hperm0.symm.subset (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs2.2.2.2)))
          have hu2F' : [y₂'.negate] ∈ assignLit F y₁'.negate :=
            mem_assignLit_iff.mpr ⟨by simp, [y₂'.negate], hu2F,
              by simp only [List.mem_singleton]; intro e
                 exact hy1_ne_y2 (by
                   have := congrArg Std.Sat.Literal.negate e; simpa [negate_negate] using this),
              by rw [negate_negate]; simp [hcomp_12.symm]⟩
          have hpos : 0 < litOcc (assignLit F y₁'.negate) y₂'.negate :=
            (litOcc_pos_iff _ _).mpr ⟨_, hu2F', by simp⟩
          omega
        have hn3 : ¬ IsR1to6Irreducible (assignLits F [y₁'.negate, y₂'.negate]) := by
          have hF_irred3 : ¬ IsR1to6Irreducible (assignLits F' [y₁'.negate, y₂'.negate]) := by
            set F1' := assignLit F' y₁'.negate
            have hy1n_not_z : ∀ c ∈ [(z :: c₁'), (z :: c₂'), (z.negate :: c₃')],
                y₁'.negate ∉ c := fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl
              · exact (hpool_neg_not_z y₁' ((hmem_pool y₁').mpr (Or.inl hy1_c1))).2.2.2.1
              · exact (hpool_neg_not_z y₁' ((hmem_pool y₁').mpr (Or.inl hy1_c1))).2.2.2.2.1
              · exact (hpool_neg_not_z y₁' ((hmem_pool y₁').mpr (Or.inl hy1_c1))).2.2.2.2.2
            have hF1'_eq : F1' = (z :: c₁'.filter (· ≠ y₁')) :: (z :: c₂'.filter (· ≠ y₁')) ::
                (z.negate :: c₃'.filter (· ≠ y₁')) :: assignLit rest y₁'.negate := by
              have hfeq :
                  ∀ c : Clause ℕ, c.filter (· ≠ y₁'.negate.negate) = c.filter (· ≠ y₁') :=
                fun c => by congr 1; funext x; rw [negate_negate]
              have hz_ne : z ≠ y₁' := fun e => hc₁'_z.1 (e ▸ hy1_c1)
              have hzn_ne : z.negate ≠ y₁' := fun e => hc₁'_z.2 (e ▸ hy1_c1)
              have he1' :
                  (z :: c₁').filter (· ≠ y₁'.negate.negate) = z :: c₁'.filter (· ≠ y₁') := by
                rw [hfeq, List.filter_cons]; simp [hz_ne]
              have he2' :
                  (z :: c₂').filter (· ≠ y₁'.negate.negate) = z :: c₂'.filter (· ≠ y₁') := by
                rw [hfeq, List.filter_cons]; simp [hz_ne]
              have he3' : (z.negate :: c₃').filter (· ≠ y₁'.negate.negate) =
                  z.negate :: c₃'.filter (· ≠ y₁') := by
                rw [hfeq, List.filter_cons]; simp [hzn_ne]
              unfold F1' F'
              rw [assignLit_cons, assignLit_cons, assignLit_cons]
              simp only [hy1n_not_z (z :: c₁') (by simp), hy1n_not_z (z :: c₂') (by simp),
                hy1n_not_z (z.negate :: c₃') (by simp), he1', he2', he3', List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte]
            have hnd1'' : (z :: c₁'.filter (· ≠ y₁')).Nodup := by
              rw [List.nodup_cons]
              exact ⟨fun hm => hc₁'_z.1 (List.mem_of_mem_filter hm), hnd1'.filter _⟩
            have hlen1'' : (c₁'.filter (· ≠ y₁')).length = 2 := by
              have hp := clause_perm_cons_filter hnd1' hy1_c1
              have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
            exact not_irred_assignLit_r4 hnd1'' (List.Perm.of_eq hF1'_eq)
              (Nat.eq_zero_of_le_zero
                ((litOcc_assignLit_le rest y₁'.negate z).trans hrest_z.le))
              (Nat.eq_zero_of_le_zero
                ((litOcc_assignLit_le rest y₁'.negate z.negate).trans hrest_zn.le))
              ⟨fun hm => hc₁'_z.1 (List.mem_of_mem_filter hm),
               fun hm => hc₁'_z.2 (List.mem_of_mem_filter hm)⟩
              ⟨fun hm => hc₂'_z.1 (List.mem_of_mem_filter hm),
               fun hm => hc₂'_z.2 (List.mem_of_mem_filter hm)⟩
              ⟨fun hm => hc₃'_z.1 (List.mem_of_mem_filter hm),
               fun hm => hc₃'_z.2 (List.mem_of_mem_filter hm)⟩
              (List.mem_filter.mpr ⟨hy2_c1, by simp [hy1_ne_y2.symm]⟩) hlen1''
              (fun hm => (hpool_neg_not_z y₂' ((hmem_pool y₂').mpr (Or.inl hy2_c1))).1
                (List.mem_of_mem_filter hm))
              (fun hm => (hpool_neg_not_z y₂' ((hmem_pool y₂').mpr (Or.inl hy2_c1))).2.1
                (List.mem_of_mem_filter hm))
              (fun hm => (hpool_neg_not_z y₂' ((hmem_pool y₂').mpr (Or.inl hy2_c1))).2.2.1
                (List.mem_of_mem_filter hm))
          exact fun hirred => hF_irred3 (isR1to6Irreducible_of_perm_forall₂
            (perm_assignLit (perm_assignLit hperm0 y₁'.negate) y₂'.negate)
            (forall₂_perm_assignLit y₂'.negate (forall₂_perm_assignLit y₁'.negate hcf))
            hirred)
        have hwf3 := wellFormedCNF_assignLits hF.wf [y₁'.negate, y₂'.negate]
        have hd3 : (reduceOnce (assignLits F [y₁'.negate, y₂'.negate]) (k - 2)).2 ≤ k - 3 := by
          have hd := reduceOnce_drop_of_not_irred (k := k - 2) hwf3 hn3; omega
        have hcb : ChildrenBounded F
            [(assignLits F [y₁', z.negate], k - satByLits F [y₁', z.negate]),
             (assignLits F [y₁'.negate, y₂', z.negate],
                k - satByLits F [y₁'.negate, y₂', z.negate]),
             reduceOnce (assignLits F [y₁'.negate, y₂'.negate]) (k - 2)] := by
          intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact cb_assignLits _
          · exact cb_assignLits _
          · have hr := reduceOnce_sound (k := k - 2) hwf3
            exact ⟨hr.1, hr.2.2.2.1.trans (length_assignLits_le F _),
              fun v hv => mem_vars_assignLits_subset (hr.2.2.2.2 v hv)⟩
        have hvb_drops := hvb_F'.2.2
        cases hvb_drops with
        | cons hd1' hrest' =>
          cases hrest' with
          | cons hd2' _ =>
            refine ⟨hcb, [5, 6, 3], Or.inr (Or.inr (Or.inr (Or.inr rfl))),
              validBranchVec_five_six_three, ?_, ?_⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
                exists_eq_left]
              have hiff0 := hvb_F'.2.1
              simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
                exists_eq_left] at hiff0
              rw [hF_iff_F' k, hiff0, ← hF_assignLits_iff hcons1 k,
                ← hF_assignLits_iff hcons2 k,
                ← (reduceOnce_sound hwf3).2.1,
                ← (reduceOnce_sound (wellFormedCNF_assignLits hF'_irred.wf _)).2.1]
              have h3eq : YesInstance (assignLits F' [y₁'.negate, y₂'.negate]) (k - 2) ↔
                  YesInstance (assignLits F [y₁'.negate, y₂'.negate]) (k - 2) := by
                have hsat3' : satByLits F' [y₁'.negate, y₂'.negate] = 2 :=
                  (hF_satBy_F' _).symm.trans hsat3
                simpa [hsat3, hsat3'] using (hF_assignLits_iff hcons3 k).symm
              rw [h3eq]
            · refine .cons ?_ (.cons ?_ (.cons hd3 .nil))
              · dsimp only at hd1' ⊢; rw [hF_satBy_F']; exact hd1'
              · dsimp only at hd2' ⊢; rw [hF_satBy_F']; exact hd2'

/-- Core soundness theorem for `bRule2OnLit`: given `IsR1to6Irreducible F`, `NoBRule1 F`, and a
`(2, 1)`-literal `z`, `bRule2OnLit F k z` yields a sound, bounded branching with vector in
`{[1], [6, 1], [4, 2], [3, 3], [5, 6, 3]}`. -/
theorem bRule2OnLit_sound {F : CNF ℕ} {k : ℕ} {z : Literal ℕ}
    (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hz : IsIJLiteral F z 2 1) :
    ChildrenBounded F (bRule2OnLit F k z) ∧
    ∃ vec, (vec = [1] ∨ vec = [6, 1] ∨ vec = [4, 2] ∨ vec = [3, 3] ∨ vec = [5, 6, 3]) ∧
      ValidBranching F k (bRule2OnLit F k z) vec := by
  obtain ⟨c₁, rest1, c₂, rest2, c₃, rest, he1, he2, he3⟩ := extract_three_twoOne hF hz
  unfold bRule2OnLit
  rw [he1]; dsimp only; rw [he2]; dsimp only; rw [he3]; dsimp only
  obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff he1
  obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff he2
  obtain ⟨hz3, hp3⟩ := extractClause_eq_some_iff he3
  simp only [decide_eq_true_eq] at hz1 hz2 hz3
  have hperm0 : F.Perm (c₁ :: c₂ :: c₃ :: rest) := hp1.trans ((hp2.trans (hp3.cons c₂)).cons c₁)
  have hc₁F : c₁ ∈ F := hperm0.symm.subset List.mem_cons_self
  have hc₂F : c₂ ∈ F := hperm0.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc₃F : c₃ ∈ F :=
    hperm0.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hc₁_nneg : z.negate ∉ c₁ := hF.no_taut_pair hc₁F hz1
  have hc₂_nneg : z.negate ∉ c₂ := hF.no_taut_pair hc₂F hz2
  have hc₃_npos : z ∉ c₃ := by have := hF.no_taut_pair hc₃F hz3; rwa [negate_negate] at this
  have hrest_z : litOcc rest z = 0 := by
    have hlt := litOcc_perm hperm0 z
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hlt
    simp only [hz1, hz2, hc₃_npos, ↓reduceIte] at hlt; have := hz.1; omega
  have hrest_zn : litOcc rest z.negate = 0 := by
    have hlt := litOcc_perm hperm0 z.negate
    rw [litOcc_cons, litOcc_cons, litOcc_cons] at hlt
    simp only [hc₁_nneg, hc₂_nneg, hz3, ↓reduceIte] at hlt; have := hz.2; omega
  set c₁' := c₁.filter (· ≠ z)
  set c₂' := c₂.filter (· ≠ z)
  set c₃' := c₃.filter (· ≠ z.negate)
  set L := (c₁' ++ c₂' ++ c₃').eraseDups
  set S := rest.filter (fun c => L.any (fun y => decide (y.negate ∈ c)))
  set pool := (c₁' ++ c₂').eraseDups
  have hpc₁ : c₁.Perm (z :: c₁') := clause_perm_cons_filter (hF.wf c₁ hc₁F).1 hz1
  have hpc₂ : c₂.Perm (z :: c₂') := clause_perm_cons_filter (hF.wf c₂ hc₂F).1 hz2
  have hpc₃ : c₃.Perm (z.negate :: c₃') := clause_perm_cons_filter (hF.wf c₃ hc₃F).1 hz3
  -- Work on F* := (z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest (clausewise Perm of F!)
  set F' : CNF ℕ := (z :: c₁') :: (z :: c₂') :: (z.negate :: c₃') :: rest
  have hcf : List.Forall₂ List.Perm (c₁ :: c₂ :: c₃ :: rest) F' :=
    .cons hpc₁ (.cons hpc₂ (.cons hpc₃ (List.forall₂_same.mpr fun _ _ => .rfl)))
  have hF_iff_F' : ∀ m, YesInstance F m ↔ YesInstance F' m := fun m =>
    (yesInstance_perm hperm0 m).trans (yesInstance_congr_clauses hcf m)
  have hF_litOcc_F' : ∀ l, litOcc F l = litOcc F' l := fun l =>
    (litOcc_perm hperm0 l).trans (litOcc_congr_clauses hcf l)
  have hF_satBy_F' : ∀ ls, satByLits F ls = satByLits F' ls := fun ls => by
    rw [satByLits_eq_countP]
    rw [hperm0.countP_eq]
    have hstep : ∀ {A B : CNF ℕ}, List.Forall₂ List.Perm A B →
        A.countP (fun c => ls.any (fun l => decide (l ∈ c))) =
        B.countP (fun c => ls.any (fun l => decide (l ∈ c))) := by
      intro A B h
      induction h with
      | nil => rfl
      | @cons a b _ _ hp _ ih =>
        simp only [List.countP_cons, ih]
        have hany : ls.any (fun l => decide (l ∈ a)) = ls.any (fun l => decide (l ∈ b)) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          simp only [decide_eq_true_eq, hp.mem_iff]
        rw [hany]
    exact hstep hcf
  -- Helper: assignLits on F is clausewise perm of assignLits on F' (via satCount_assignLits!)
  have hF_assignLit_iff : ∀ (l : Literal ℕ) (m : ℕ),
      YesInstance (assignLit F l) (m - litOcc F l) ↔
      YesInstance (assignLit F' l) (m - litOcc F' l) := fun l m => by
    rw [yesInstance_assignLit_iff, yesInstance_assignLit_iff]
    constructor <;> rintro ⟨σ, hl, hσ⟩
    · exact ⟨σ, hl, by rwa [← satCount_congr_clauses hcf, ← satCount_perm hperm0]⟩
    · exact ⟨σ, hl, by rwa [satCount_perm hperm0, satCount_congr_clauses hcf]⟩
  have hF_assignLits_iff : ∀ {ls : List (Literal ℕ)}, ConsistentLits ls → ∀ m,
      YesInstance (assignLits F ls) (m - satByLits F ls) ↔
      YesInstance (assignLits F' ls) (m - satByLits F' ls) := fun hcons m => by
    rw [yesInstance_assignLits_iff F hcons, yesInstance_assignLits_iff F' hcons]
    constructor <;> rintro ⟨σ, hls, hσ⟩
    · exact ⟨σ, hls, by rwa [← satCount_congr_clauses hcf, ← satCount_perm hperm0]⟩
    · exact ⟨σ, hls, by rwa [satCount_perm hperm0, satCount_congr_clauses hcf]⟩
  have hF'_irred : IsR1to6Irreducible F' :=
    isR1to6Irreducible_of_perm_forall₂ hperm0 hcf hF
  -- Key structural facts about c₁', c₂', c₃'
  have hc₁'_z : z ∉ c₁' ∧ z.negate ∉ c₁' :=
    ⟨fun hm => by have := (List.mem_filter.mp hm).2; simp at this,
     fun hm => hc₁_nneg (List.mem_of_mem_filter hm)⟩
  have hc₂'_z : z ∉ c₂' ∧ z.negate ∉ c₂' :=
    ⟨fun hm => by have := (List.mem_filter.mp hm).2; simp at this,
     fun hm => hc₂_nneg (List.mem_of_mem_filter hm)⟩
  have hc₃'_z : z ∉ c₃' ∧ z.negate ∉ c₃' :=
    ⟨fun hm => hc₃_npos (List.mem_of_mem_filter hm),
     fun hm => by have := (List.mem_filter.mp hm).2; simp at this⟩
  have hlen1_ge2 : 2 ≤ c₁'.length := by
    have h3 := hF.noR4 z hz c₁ hc₁F hz1
    have hl := hpc₁.length_eq; simp only [List.length_cons] at hl; omega
  have hlen2_ge2 : 2 ≤ c₂'.length := by
    have h3 := hF.noR4 z hz c₂ hc₂F hz2
    have hl := hpc₂.length_eq; simp only [List.length_cons] at hl; omega
  have hnd1' : c₁'.Nodup := (hF.wf c₁ hc₁F).1.filter _
  have hnd2' : c₂'.Nodup := (hF.wf c₂ hc₂F).1.filter _
  have hnd_pool : pool.Nodup := List.nodup_eraseDups _
  have hmem_pool : ∀ y, y ∈ pool ↔ y ∈ c₁' ∨ y ∈ c₂' := fun y => by
    simp [pool, List.mem_eraseDups, List.mem_append]
  have hnoComp : ∀ y ∈ c₁' ++ c₂' ++ c₃', y.negate ∉ c₁' ++ c₂' ++ c₃' := by
    intro y hy hyn
    have get_clause : ∀ w ∈ c₁' ++ c₂' ++ c₃',
        ∃ c ∈ F, (z ∈ c ∨ z.negate ∈ c) ∧ w ∈ c ∧ w ≠ z ∧ w ≠ z.negate := by
      intro w hw
      simp only [List.mem_append] at hw
      rcases hw with (h | h) | h
      · exact ⟨c₁, hc₁F, Or.inl hz1, List.mem_of_mem_filter h,
          fun e => hc₁'_z.1 (e ▸ h), fun e => hc₁'_z.2 (e ▸ h)⟩
      · exact ⟨c₂, hc₂F, Or.inl hz2, List.mem_of_mem_filter h,
          fun e => hc₂'_z.1 (e ▸ h), fun e => hc₂'_z.2 (e ▸ h)⟩
      · exact ⟨c₃, hc₃F, Or.inr hz3, List.mem_of_mem_filter h,
          fun e => hc₃'_z.1 (e ▸ h), fun e => hc₃'_z.2 (e ▸ h)⟩
    obtain ⟨d₁, hd₁F, hdz₁, hyd₁, hyz, hyzn⟩ := get_clause y hy
    obtain ⟨d₂, hd₂F, hdz₂, hynd₂, _, _⟩ := get_clause y.negate hyn
    exact hF.noR5 z hz d₁ hd₁F d₂ hd₂F hdz₁ hdz₂ y hyd₁ hyz hyzn hynd₂
  -- Every y ∈ pool has litOcc F y ≥ 2 and litOcc F y.negate ∈ {1, 2}
  have hpool_deg : ∀ y ∈ pool,
      (litOcc F y = 2 ∧ litOcc F y.negate = 2) ∨
      (2 ≤ litOcc F y ∧ litOcc F y ≤ 4 ∧ litOcc F y.negate = 1) := by
    intro y hy
    have hy_in : y ∈ c₁' ∨ y ∈ c₂' := (hmem_pool y).mp hy
    have hy_pos : 0 < litOcc F y := by
      rw [litOcc_pos_iff]
      rcases hy_in with h | h
      · exact ⟨c₁, hc₁F, List.mem_of_mem_filter h⟩
      · exact ⟨c₂, hc₂F, List.mem_of_mem_filter h⟩
    have hy_ge2 : 2 ≤ litOcc F y := by
      by_contra hlt
      have hy1 : litOcc F y = 1 := by omega
      have hyn_pos : 0 < litOcc F y.negate := hF.no_pure hy_pos
      have hy_r6 : ∀ c ∈ F, y ∈ c → z ∈ c → z ≠ y → 2 ≤ litOcc F z.negate :=
        fun c hc hyc hzc hne => by
          have := hF.noR6 y.negate hyn_pos (by rw [negate_negate]; exact hy1) c hc
            (by rw [negate_negate]; exact hyc) z hzc (by rw [negate_negate]; exact hne)
          exact this
      rcases hy_in with h | h
      · have := hy_r6 c₁ hc₁F (List.mem_of_mem_filter h) hz1 (fun e => hc₁'_z.1 (e ▸ h))
        have := hz.2; omega
      · have := hy_r6 c₂ hc₂F (List.mem_of_mem_filter h) hz2 (fun e => hc₂'_z.1 (e ▸ h))
        have := hz.2; omega
    have hcases := lit_cases_of_noBRule1 hF hb1 hy_pos
    simp only [isIJLiteral_iff] at hcases
    omega
  -- Every y ∈ pool has y.negate absent from all three z-clauses.
  have hpool_neg_not_z : ∀ y ∈ pool,
      y.negate ∉ c₁' ∧ y.negate ∉ c₂' ∧ y.negate ∉ c₃' ∧
      y.negate ∉ z :: c₁' ∧ y.negate ∉ z :: c₂' ∧ y.negate ∉ z.negate :: c₃' := by
    intro y hy
    have hy_in : y ∈ c₁' ∨ y ∈ c₂' := (hmem_pool y).mp hy
    have hyL : y ∈ c₁' ++ c₂' ++ c₃' := by
      simp only [List.mem_append]; tauto
    have hynL := hnoComp y hyL
    simp only [List.mem_append, not_or] at hynL
    have hy_ne_z : y ≠ z ∧ y ≠ z.negate := by
      rcases hy_in with h | h
      · exact ⟨fun e => hc₁'_z.1 (e ▸ h), fun e => hc₁'_z.2 (e ▸ h)⟩
      · exact ⟨fun e => hc₂'_z.1 (e ▸ h), fun e => hc₂'_z.2 (e ▸ h)⟩
    have hyn_ne_z : y.negate ≠ z := fun e => hy_ne_z.2 (by rw [← negate_negate y, e])
    have hyn_ne_zn : y.negate ≠ z.negate := fun e =>
      hy_ne_z.1 (by rw [← negate_negate y, e, negate_negate])
    exact ⟨hynL.1.1, hynL.1.2, hynL.2,
      by simp [hyn_ne_z, hynL.1.1], by simp [hyn_ne_z, hynL.1.2], by simp [hyn_ne_zn, hynL.2]⟩
  have hpool_litOcc_rest : ∀ y ∈ pool, litOcc rest y.negate = litOcc F y.negate := by
    intro y hy
    have hn := hpool_neg_not_z y hy
    rw [hF_litOcc_F', litOcc_cons, litOcc_cons, litOcc_cons]
    simp only [hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2, ↓reduceIte]
    omega
  have hpool_litOcc_S : ∀ y ∈ pool, litOcc S y.negate = litOcc F y.negate := by
    intro y hy
    rw [← hpool_litOcc_rest y hy]
    have hmemL : y ∈ L := by
      simp only [L, List.mem_eraseDups, List.mem_append]
      rcases (hmem_pool y).mp hy with h | h <;> tauto
    have hsub : ∀ c ∈ rest, y.negate ∈ c → L.any (fun w => decide (w.negate ∈ c)) = true :=
      fun c _ h => List.any_eq_true.mpr ⟨y, hmemL, decide_eq_true h⟩
    have hfilt_occ : ∀ G : CNF ℕ,
        (∀ c ∈ G, y.negate ∈ c → L.any (fun w => decide (w.negate ∈ c)) = true) →
        litOcc (G.filter (fun c => L.any (fun w => decide (w.negate ∈ c)))) y.negate =
        litOcc G y.negate := by
      intro G hG
      induction G with
      | nil => simp [litOcc_nil]
      | cons c r ih =>
        simp only [List.filter_cons, litOcc_cons]
        by_cases hyn : y.negate ∈ c
        · have ha := hG c List.mem_cons_self hyn
          simp only [ha, ↓reduceIte, litOcc_cons, hyn]
          have := ih (fun d hd => hG d (List.mem_cons_of_mem _ hd)); omega
        · cases ha : L.any (fun w => decide (w.negate ∈ c))
          · simp only [Bool.false_eq_true, ↓reduceIte, hyn]
            have := ih (fun d hd => hG d (List.mem_cons_of_mem _ hd)); omega
          · simp only [↓reduceIte, litOcc_cons, hyn]
            have := ih (fun d hd => hG d (List.mem_cons_of_mem _ hd)); omega
    exact hfilt_occ rest hsub
  -- Helper: ¬ IsR1to6Irreducible (assignLit F' w) → ¬ IsR1to6Irreducible (assignLit F w)
  have not_irred_F_of_F' : ∀ w, ¬ IsR1to6Irreducible (assignLit F' w) →
      ¬ IsR1to6Irreducible (assignLit F w) := fun w hn hFw =>
    hn (isR1to6Irreducible_of_perm_forall₂ (perm_assignLit hperm0 w)
      (forall₂_perm_assignLit w hcf) hFw)
  -- Helper for ChildrenBounded of reduceOnce (assignLit F l) m
  have cb_reduceOnce_lit : ∀ l m,
      WellFormedCNF (reduceOnce (assignLit F l) m).1 ∧
      (reduceOnce (assignLit F l) m).1.length ≤ F.length ∧
      ∀ v ∈ (reduceOnce (assignLit F l) m).1.vars, v ∈ F.vars := fun l m => by
    have hr := reduceOnce_sound (k := m) (wellFormedCNF_assignLit hF.wf l)
    exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F l)),
      fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
  have cb_assignLits : ∀ ls,
      WellFormedCNF (assignLits F ls) ∧
      (assignLits F ls).length ≤ F.length ∧
      ∀ v ∈ (assignLits F ls).vars, v ∈ F.vars := fun ls =>
    ⟨wellFormedCNF_assignLits hF.wf ls, length_assignLits_le F ls,
      fun _ hv => mem_vars_assignLits_subset hv⟩
  -- NOW SPLIT ON THE 7 EXECUTABLE CASES OF bRule2OnLit!
  -- CASE 1: 4 ≤ S.length (resolution branching -> [6, 1])
  by_cases hS4 : 4 ≤ S.length
  · simp only [hS4, ↓reduceIte]
    obtain ⟨hcons, hsat_F', hiff_F'⟩ :=
      twoOne_res_branch_sound (List.Perm.refl F') hrest_z hrest_zn hc₁'_z hc₂'_z hc₃'_z hnoComp k
    have hcb : ChildrenBounded F
        [(assignLits F (z :: L.map Std.Sat.Literal.negate), k - (2 + S.length)),
         (cleanCNF (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest), k - 1)] := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact cb_assignLits _
      · refine ⟨wellFormedCNF_cleanCNF _, ?_, ?_⟩
        · have h1 := length_cleanCNF_le (resolvent c₁' c₃' :: resolvent c₂' c₃' :: rest)
          have h2 := hperm0.length_eq
          dsimp only; simp only [List.length_cons] at h1 h2; omega
        · intro v hv
          have hv' := mem_vars_cleanCNF hv
          rw [CNF.mem_vars] at hv' ⊢
          obtain ⟨d, hd, b, hlb⟩ := hv'
          simp only [List.mem_cons] at hd
          rcases hd with rfl | rfl | hr
          · simp only [resolvent_eq_eraseDups, List.mem_eraseDups, List.mem_append] at hlb
            rcases hlb with h | h
            · exact ⟨c₁, hc₁F, b, List.mem_of_mem_filter h⟩
            · exact ⟨c₃, hc₃F, b, List.mem_of_mem_filter h⟩
          · simp only [resolvent_eq_eraseDups, List.mem_eraseDups, List.mem_append] at hlb
            rcases hlb with h | h
            · exact ⟨c₂, hc₂F, b, List.mem_of_mem_filter h⟩
            · exact ⟨c₃, hc₃F, b, List.mem_of_mem_filter h⟩
          · exact ⟨d, hperm0.symm.subset (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))), b, hlb⟩
    refine ⟨hcb, [6, 1], Or.inr (Or.inl rfl), validBranchVec_six_one, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [hF_iff_F' k, hiff_F', ← hsat_F', ← hF_assignLits_iff hcons k, hF_satBy_F', hsat_F']
      tauto
    · exact .cons (by omega) (.cons le_rfl .nil)
  simp only [hS4, ↓reduceIte]
  -- Now S.length ≤ 3!
  have hS_le3 : S.length ≤ 3 := by omega
  -- CASE 2: non-singleton (i, 1)-literal y ∈ pool -> [3, 3]
  cases hcase2 : pool.find? (fun y => decide (litOcc F y.negate = 1 ∧ [y.negate] ∉ F)) with
  | some y =>
    dsimp only
    have hy_pool : y ∈ pool := List.mem_of_find?_eq_some hcase2
    have hy_prop := List.find?_some hcase2
    simp only [decide_eq_true_eq] at hy_prop
    have hex_neg : ∃ c ∈ F, decide (y.negate ∈ c) = true := by
      obtain ⟨c, hc, hmem⟩ := (litOcc_pos_iff F y.negate).mp (by omega)
      exact ⟨c, hc, decide_eq_true hmem⟩
    cases heNeg : extractClause (fun c => decide (y.negate ∈ c)) F with
    | none =>
      obtain ⟨c, hc, hpc⟩ := hex_neg
      have := (extractClause_eq_none_iff.mp heNeg) c hc
      rw [hpc] at this; cases this
    | some pNeg =>
      dsimp only
      rcases pNeg with ⟨cNeg, _⟩
      obtain ⟨hyn_in, hpNeg⟩ := extractClause_eq_some_iff heNeg
      simp only [decide_eq_true_eq] at hyn_in
      have hcNegF : cNeg ∈ F := hpNeg.symm.subset List.mem_cons_self
      obtain ⟨hcons, hiff⟩ := branch_iOne_nonUnit_sound hF hy_prop.1 hcNegF hyn_in k
      set lits := y.negate :: (cNeg.filter (· ≠ y.negate)).map Std.Sat.Literal.negate
      have hy_ge2 : 2 ≤ litOcc F y := by
        rcases hpool_deg y hy_pool with ⟨_, h⟩ | ⟨h, _, _⟩ <;> omega
      -- Branch 1 drops ≥ 3: if litOcc F y ≥ 3 done; if litOcc F y = 2 then reduceOnce drops +1!
      have hb1_drop : (reduceOnce (assignLit F y) (k - litOcc F y)).2 ≤ k - 3 := by
        by_cases hy3 : 3 ≤ litOcc F y
        · have hle := (reduceOnce_sound (k := k - litOcc F y)
            (wellFormedCNF_assignLit hF.wf y)).2.2.1
          omega
        · have hy2 : litOcc F y = 2 := by omega
          have hn' := not_irred_assignLit_of_two_occ (List.Perm.refl F') hrest_z hrest_zn
            hc₁'_z hc₂'_z hc₃'_z ((hmem_pool y).mp hy_pool) (by rw [← hF_litOcc_F', hy2])
          have hn := not_irred_F_of_F' y hn'
          have hd := reduceOnce_drop_of_not_irred (k := k - litOcc F y)
            (wellFormedCNF_assignLit hF.wf y) hn
          omega
      -- Branch 2 drops ≥ 3: cNeg is not unit, so ∃ w ∈ cNeg \ {y.negate}, and by R-Rule 6
      -- litOcc F w.negate ≥ 2, disjoint from cNeg (which contains y.negate)!
      have hb2_drop : 3 ≤ satByLits F lits := by
        have hne_others : cNeg.filter (· ≠ y.negate) ≠ [] := by
          intro hemp
          have hp := clause_perm_cons_filter (hF.wf cNeg hcNegF).1 hyn_in
          rw [hemp] at hp
          exact hy_prop.2 (List.perm_singleton.mp hp ▸ hcNegF)
        obtain ⟨w, hw_filt⟩ := List.exists_mem_of_ne_nil _ hne_others
        have hw_cNeg : w ∈ cNeg := List.mem_of_mem_filter hw_filt
        have hw_ne : w ≠ y.negate := by simpa using (List.mem_filter.mp hw_filt).2
        have hw_neg_ge2 : 2 ≤ litOcc F w.negate :=
          hF.noR6 y (by omega) hy_prop.1 cNeg hcNegF hyn_in w hw_cNeg hw_ne
        have hw_neg_not_cNeg : w.negate ∉ cNeg := hF.no_taut_pair hcNegF hw_cNeg
        have hw_neg_in_lits : w.negate ∈ lits :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw_filt, rfl⟩)
        have hyn_in_lits : y.negate ∈ lits := List.mem_cons_self
        -- Count clauses in F containing y.negate (at least cNeg) plus those containing w.negate
        obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hcNegF
        have hcount_ge : ∀ G : CNF ℕ, litOcc G w.negate ≤ satByLits G lits := fun G => by
          rw [litOcc_eq_countP, satByLits_eq_countP]
          apply List.countP_mono_left
          intro c _ hc
          simp only [decide_eq_true_eq] at hc
          exact List.any_eq_true.mpr ⟨w.negate, hw_neg_in_lits, decide_eq_true hc⟩
        have hcNeg_sat : lits.any (fun l => decide (l ∈ cNeg)) = true :=
          List.any_eq_true.mpr ⟨y.negate, hyn_in_lits, decide_eq_true hyn_in⟩
        rw [hsplit] at hw_neg_ge2 ⊢
        rw [litOcc_append, litOcc_cons] at hw_neg_ge2
        simp only [hw_neg_not_cNeg, ↓reduceIte, zero_add] at hw_neg_ge2
        have h1 := hcount_ge l₁
        have h2 := hcount_ge l₂
        simp only [satByLits_eq_countP, List.countP_append, List.countP_cons,
          hcNeg_sat, ↓reduceIte] at h1 h2 ⊢
        omega
      have hcb : ChildrenBounded F
          [reduceOnce (assignLit F y) (k - litOcc F y),
           (assignLits F lits, k - satByLits F lits)] := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact cb_reduceOnce_lit y _
        · exact cb_assignLits lits
      refine ⟨hcb, [3, 3], Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        validBranchVec_three_three, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        rw [hiff, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf y)).2.1]
      · exact .cons hb1_drop (.cons (by omega) .nil)
  | none =>
    dsimp only
    have hall_sing_if_one : ∀ y ∈ pool, litOcc F y.negate = 1 → [y.negate] ∈ F := by
      intro y hy h1
      by_contra hnot
      have hf := List.find?_eq_none.mp hcase2 y hy
      simp [h1, hnot] at hf
    -- Helper: if y ∈ pool has [y.negate] ∈ F then [y.negate] ∈ rest
    have unit_in_rest : ∀ y ∈ pool, [y.negate] ∈ F → [y.negate] ∈ rest := by
      intro y hy hmem
      have hcm := hperm0.subset hmem
      simp only [List.mem_cons] at hcm
      rcases hcm with h1 | h2 | h3 | hr
      · have hlen := hF.noR4 z hz c₁ hc₁F hz1; rw [← h1] at hlen; simp at hlen
      · have hlen := hF.noR4 z hz c₂ hc₂F hz2; rw [← h2] at hlen; simp at hlen
      · have hzn : z.negate ∈ [y.negate] := h3 ▸ hz3
        simp only [List.mem_singleton] at hzn
        have hyz : y = z := by
          have := congrArg Std.Sat.Literal.negate hzn; simpa [negate_negate] using this.symm
        exact absurd (hyz ▸ (hmem_pool y).mp hy) (by simp [hc₁'_z.1, hc₂'_z.1])
      · exact hr
    -- CASE 3a: some (2, 2)-literal y₁ ∈ pool
    cases hcase3a : pool.find? (fun y => decide (litOcc F y = 2 ∧ litOcc F y.negate = 2)) with
    | some y₁ =>
      dsimp only
      have hy1_pool : y₁ ∈ pool := List.mem_of_find?_eq_some hcase3a
      have hy1_ij : IsIJLiteral F y₁ 2 2 := by
        have h := List.find?_some hcase3a
        simp only [decide_eq_true_eq] at h
        exact ⟨h.1, h.2⟩
      exact bRule2Case3a_sound hF hF'_irred hF_iff_F' hF_litOcc_F' hF_satBy_F'
        hF_assignLit_iff hF_assignLits_iff not_irred_F_of_F' hrest_z hrest_zn
        hc₁'_z hc₂'_z hc₃'_z hlen1_ge2 hlen2_ge2 hnd1' hnd2'
        hpool_deg hpool_neg_not_z hpool_litOcc_rest hpool_litOcc_S hS_le3
        hall_sing_if_one unit_in_rest hy1_pool hy1_ij
    | none =>
      dsimp only
      -- CASE 3b: every literal in pool is a singleton!
      have hall_sing : ∀ y ∈ pool,
          2 ≤ litOcc F y ∧ litOcc F y ≤ 4 ∧ litOcc F y.negate = 1 ∧ [y.negate] ∈ rest := by
        intro y hy
        rcases hpool_deg y hy with h22 | ⟨hge, hle, h1⟩
        · exfalso
          have hf := List.find?_eq_none.mp hcase3a y hy
          simp [h22.1, h22.2] at hf
        · exact ⟨hge, hle, h1, unit_in_rest y hy (hall_sing_if_one y hy h1)⟩
      -- Map y ↦ [y.negate] injects pool into S, so pool.length ≤ S.length ≤ 3!
      have hpool_le3 : pool.length ≤ 3 := by
        have hmap_nd : (pool.map (fun y => [y.negate])).Nodup :=
          hnd_pool.map fun a b h => by
            simp only [List.cons.injEq, and_true] at h
            have := congrArg Std.Sat.Literal.negate h; simpa [negate_negate] using this
        have hmap_sub : ∀ c ∈ pool.map (fun y => [y.negate]), c ∈ S := by
          intro c hc
          obtain ⟨y, hy_p, rfl⟩ := List.mem_map.mp hc
          refine List.mem_filter.mpr
            ⟨(hall_sing y hy_p).2.2.2, List.any_eq_true.mpr ⟨y, ?_, by simp⟩⟩
          simp only [L, List.mem_eraseDups, List.mem_append]
          rcases (hmem_pool y).mp hy_p with h | h <;> tauto
        have hle := length_le_of_nodup_subset hmap_nd hmap_sub
        rw [List.length_map] at hle
        omega
      exact bRule2Case3b_sound hF hz hperm0 hcf hc₃F hz3 rfl hF'_irred hF_iff_F'
        hF_litOcc_F' hF_satBy_F' hF_assignLit_iff hF_assignLits_iff not_irred_F_of_F'
        hrest_z hrest_zn hc₁'_z hc₂'_z hc₃'_z hlen1_ge2 hlen2_ge2 hnd1' hnd2'
        hpool_neg_not_z hall_sing hpool_le3

/-- Soundness of `bRule2Step`: returns bounded children with vector in
`{[1], [6, 1], [4, 2], [3, 3], [5, 6, 3]}`, not inferior to `[6, 1]` and `[3, 2]`, and with
`charSum vec (ρ(3, 2)) ≤ charSum [6, 1] (ρ(3, 2))`. -/
theorem bRule2Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (h : bRule2Step F k = some bs) :
    ChildrenBounded F bs ∧
    ∃ vec,
      (vec = [1] ∨ vec = [6, 1] ∨ vec = [4, 2] ∨ vec = [3, 3] ∨ vec = [5, 6, 3]) ∧
      ValidBranching F k bs vec ∧
      NotInferior vec [6, 1] ∧
      NotInferior vec [3, 2] ∧
      charSum vec (branchingRoot [3, 2]) ≤ charSum [6, 1] (branchingRoot [3, 2]) := by
  unfold bRule2Step at h
  cases hf : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1)) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    obtain ⟨hcb, vec, hmem, hvb⟩ := bRule2OnLit_sound hF hb1 hpz
    have hle61 : NotInferior vec [6, 1] := by
      rw [notInferior_iff]
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · have h1 : branchingRoot [1] = 1 := by
          refine branchingRoot_eq_of_charSum_eq_one ⟨by simp, by simp⟩ le_rfl ?_
          rw [charSum_eq_sum_inv_pow [1] zero_le_one]; norm_num
        rw [h1]; exact one_le_branchingRoot [6, 1]
      · exact le_rfl
      · exact branchingRoot_four_two_lt_six_one.le
      · exact branchingRoot_three_three_lt_six_one.le
      · exact branchingRoot_five_six_three_lt_six_one.le
    have h61_32 : NotInferior [6, 1] [3, 2] := branchingRoot_six_one_lt_three_two.le
    exact ⟨hcb, vec, hmem, hvb, hle61, hle61.trans h61_32, charSum_le_six_one_at_three_two hmem⟩

theorem bRule2Step_none_spec {F : CNF ℕ} {k : ℕ} (hF : IsR1to6Irreducible F)
    (h : bRule2Step F k = none) : NoBRule2 F := by
  unfold bRule2Step at h
  cases hf : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 1)) with
  | some z => rw [hf] at h; cases h
  | none =>
    intro x hx3
    have hpos : 0 < litOcc F (x, true) ∨ 0 < litOcc F (x, false) := by
      rw [varDeg_eq_add] at hx3; omega
    have h1 : 0 < litOcc F (x, true) := hpos.elim id fun h => hF.no_pure h
    have h2 : 0 < litOcc F (x, false) := hF.no_pure h1
    rw [varDeg_eq_add] at hx3
    by_cases h12 : litOcc F (x, true) = 2
    · have hbad := findLit_eq_none hf (x, true) h1
      have hfn : litOcc F (Std.Sat.Literal.negate (x, true)) = 1 := by
        change litOcc F (x, false) = 1; omega
      simp [h12, hfn] at hbad
    · have hbad := findLit_eq_none hf (x, false) h2
      have hfn : litOcc F (Std.Sat.Literal.negate (x, false)) = 1 := by
        change litOcc F (x, true) = 1; omega
      simp [show litOcc F (x, false) = 2 by omega, hfn] at hbad

/-- **Lemma `br2` (B-Rule 2, Bliznets–Golovnev 2012)**: If an `R1–R6` irreducible formula `F`
without B-Rule 1 contains a 3-variable, then there is an executable branching that is not inferior
to the `(6, 1)`-branching (and hence not inferior to the `(3, 2)`-branching). -/
theorem lemma_br2 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F)
    {x : ℕ} (hx : IsDegVar F x 3) (k : ℕ) :
    ∃ bs vec, bRule2Step F k = some bs ∧ ChildrenBounded F bs ∧
      (vec = [1] ∨ vec = [6, 1] ∨ vec = [4, 2] ∨ vec = [3, 3] ∨ vec = [5, 6, 3]) ∧
      ValidBranching F k bs vec ∧ NotInferior vec [6, 1] ∧ NotInferior vec [3, 2] := by
  cases h : bRule2Step F k with
  | none => exact absurd hx (bRule2Step_none_spec hF h x)
  | some bs =>
    obtain ⟨hcb, vec, hmem, hvb, h61, h32, _⟩ := bRule2Step_sound hF hb1 h
    exact ⟨bs, vec, rfl, hcb, hmem, hvb, h61, h32⟩


theorem bRule2Case3b_length_le (F rest : CNF ℕ) (k : ℕ) (z : Literal ℕ)
    (c₁' c₂' : Clause ℕ) : (bRule2Case3b F rest k z c₁' c₂').length ≤ 3 := by
  unfold bRule2Case3b
  repeat' (first | split | (dsimp only; split))
  all_goals (simp only [List.length_cons, List.length_nil]; omega)

theorem bRule2OnLit_length_le (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) :
    (bRule2OnLit F k z).length ≤ 3 := by
  unfold bRule2OnLit
  repeat' (first | split | (dsimp only; split))
  all_goals first
    | (simp only [List.length_nil]; omega)
    | (simp only [List.length_cons, List.length_nil]; omega)
    | exact bRule2Case3a_length_le ..
    | exact bRule2Case3b_length_le ..

theorem bRule2Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule2Step F k = some bs) : bs.length ≤ 3 := by
  unfold bRule2Step at h
  split at h
  · cases h
    exact bRule2OnLit_length_le F k _
  · cases h

end Papers.arxiv_1503_02920
