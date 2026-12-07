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

public import Papers.arxiv_1503_02920.BranchingMid
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Branching Rules 7–8 and Definition 1 (Skewed and Evened `(2, 2)`-Literals)

This module formalizes Section 4's branching rules B-Rules 7–8 (Lemmas `br7`–`br8`) and
Definition 1 (`IsSkewed` and `IsEvened` `(2, 2)`-literals) of Jianer Chen and Chao Xu,
*Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm* (`arXiv:1503.02920`).

## Main definitions

* `Papers.arxiv_1503_02920.NoBRule7`, `Papers.arxiv_1503_02920.NoBRule8`: non-applicability
  predicates for B-Rules 7–8.
* `Papers.arxiv_1503_02920.bRule7Step`, `Papers.arxiv_1503_02920.bRule8Step`: executable
  branching steps.
* `Papers.arxiv_1503_02920.AllOthersSingleton`, `Papers.arxiv_1503_02920.AllOthersTwoTwo`,
  `Papers.arxiv_1503_02920.IsSkewed`, `Papers.arxiv_1503_02920.IsEvened`: Definition 1.

## Main results

* `Papers.arxiv_1503_02920.lemma_br7`, `Papers.arxiv_1503_02920.lemma_br8`: Lemmas `br7`–`br8`.
* `Papers.arxiv_1503_02920.bRule7Step_sound`, `Papers.arxiv_1503_02920.bRule8Step_sound`:
  executable soundness.
* `Papers.arxiv_1503_02920.skewed_or_evened_of_noBRule1to8`: classification after B-Rules 1–8.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

private theorem ne_negate_skew (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_inj_skew {a b : Literal ℕ} (h : a.negate = b.negate) : a = b := by
  have h' := congrArg Std.Sat.Literal.negate h
  rwa [negate_negate, negate_negate] at h'

/-! ### B-Rule 7 (Lemma `br7`) -/

/-- No B-Rule 7 applies to `F`: no `(2, 2)`-literal `z` has a unit clause `[z.negate] ∈ F`. -/
@[expose] def NoBRule7 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsIJLiteral F z 2 2 → [z.negate] ∉ F

/-- Executable B-Rule 7 step: finds a `(2, 2)`-literal `z` with `[z.negate] ∈ F`, extracts the two
`z`-clauses `c₁, c₂`, and branches with `(z = 1, C₁ C₂ = 0)` and `(z = 0)`. -/
@[expose] def bRule7Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2 ∧ [z.negate] ∈ F)) with
  | none => none
  | some z =>
    match extractClause (fun c => decide (z ∈ c)) F with
    | some (c₁, rest1) =>
      match extractClause (fun c => decide (z ∈ c)) rest1 with
      | some (c₂, _) =>
        let C := ((c₁.filter (· ≠ z)) ++ (c₂.filter (· ≠ z))).eraseDups
        let lits := z :: C.map Std.Sat.Literal.negate
        some [(assignLits F lits, k - satByLits F lits), (assignLit F z.negate, k - 2)]
      | none => none
    | none => none

theorem bRule7Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (h : bRule7Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule7Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2 ∧ [z.negate] ∈ F)) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    obtain ⟨hz1, hz2, hunit⟩ := hpz
    obtain ⟨c₁, rest1, c₂, rest, he1, he2, hzc1, hzc2, hperm, hrest_z⟩ := extract_two_clauses hz1
    rw [he1] at h; dsimp only at h
    rw [he2] at h; dsimp only at h
    simp only [Option.some.injEq] at h; subst h
    set c₁' := c₁.filter (· ≠ z)
    set c₂' := c₂.filter (· ≠ z)
    set C := (c₁' ++ c₂').eraseDups
    set lits := z :: C.map Std.Sat.Literal.negate
    have hc1F : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
    have hc2F : c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hmemC : ∀ w, w ∈ C ↔ w ∈ c₁' ∨ w ∈ c₂' := fun w => by
      simp [C, List.mem_eraseDups, List.mem_append]
    have hnot_z_C : ∀ w ∈ C, w ≠ z ∧ w ≠ z.negate := by
      intro w hw
      rcases (hmemC w).mp hw with h1 | h2
      · exact ⟨by simpa using (List.mem_filter.mp h1).2,
          fun e => hF.no_taut_pair hc1F hzc1 (e ▸ List.mem_of_mem_filter h1)⟩
      · exact ⟨by simpa using (List.mem_filter.mp h2).2,
          fun e => hF.no_taut_pair hc2F hzc2 (e ▸ List.mem_of_mem_filter h2)⟩
    have hnoComp : ∀ w ∈ C, w.negate ∉ C := by
      intro w hw hwn
      have hnot_both : ∀ d ∈ F, w ∈ d → w.negate ∉ d := fun d hd hwd => hF.no_taut_pair hd hwd
      have hcross : ∀ a b, a ∈ c₁' → b ∈ c₂' → a ≠ b.negate := by
        intro a b ha hb he
        have ha_c1 : a ∈ c₁ := List.mem_of_mem_filter ha
        have hb_c2 : b ∈ c₂ := List.mem_of_mem_filter hb
        have ha_ne_z : a ≠ z := by simpa using (List.mem_filter.mp ha).2
        have hc1_ge2 : 2 ≤ c₁.length := by
          have hp := clause_perm_cons_filter (hF.wf c₁ hc1F).1 hzc1
          have hl := hp.length_eq; simp only [List.length_cons] at hl
          have hpos : 0 < (c₁.filter (· ≠ z)).length := List.length_pos_of_mem ha
          omega
        have hc2_ge2 : 2 ≤ c₂.length := by
          have hp := clause_perm_cons_filter (hF.wf c₂ hc2F).1 hzc2
          have hl := hp.length_eq; simp only [List.length_cons] at hl
          have hpos : 0 < (c₂.filter (· ≠ z)).length := List.length_pos_of_mem hb
          omega
        have ha_cases := lit_in_ge2_clause_cases hF hb1 hb2 hb3 hc1F hc1_ge2 ha_c1
        have hb_cases := lit_in_ge2_clause_cases hF hb1 hb2 hb3 hc2F hc2_ge2 hb_c2
        have hvar : a.1 = b.1 := by rw [he]; rfl
        have hdeg_ne4 : varDeg F a.1 ≠ 4 :=
          hb5 z ⟨hz1, hz2⟩ c₁ c₂ rest hperm hzc1 hzc2 a ha_c1 b hb_c2 ha_ne_z hvar
        rw [varDeg_eq_litOcc_add_negate (z := a)] at hdeg_ne4
        rcases ha_cases with ⟨ha34, ha_s⟩ | ha22
        · have ha4 : litOcc F a = 4 := by have := ha_s.2.1; omega
          have hb_neg4 : litOcc F b.negate = 4 := by rwa [← he]
          rcases hb_cases with ⟨_, hb_s⟩ | hb22
          · have := hb_s.2.1; omega
          · have := hb22.2; omega
        · have := ha22.1; have := ha22.2; omega
      rcases (hmemC w).mp hw with h1 | h2 <;> rcases (hmemC w.negate).mp hwn with h1' | h2'
      · exact hnot_both c₁ hc1F (List.mem_of_mem_filter h1) (List.mem_of_mem_filter h1')
      · exact hcross w w.negate h1 h2' (by rw [negate_negate])
      · exact hcross w.negate w h1' h2 rfl
      · exact hnot_both c₂ hc2F (List.mem_of_mem_filter h2) (List.mem_of_mem_filter h2')
    have hcons : ConsistentLits lits := by
      intro l hl hln
      simp only [lits, List.mem_cons, List.mem_map] at hl hln
      rcases hl with rfl | ⟨w₁, hw₁, rfl⟩
      · rcases hln with e | ⟨w₂, hw₂, he⟩
        · exact (ne_negate_skew _).symm e
        · exact (hnot_z_C w₂ hw₂).1 (negate_inj_skew he)
      · rcases hln with e | ⟨w₂, hw₂, he⟩
        · rw [negate_negate] at e; exact (hnot_z_C w₁ hw₁).1 e
        · rw [negate_negate] at he; exact hnoComp w₂ hw₂ (he ▸ hw₁)
    -- At least one of c₁', c₂' is nonempty (else unitOcc F z = 2 = litOcc F z.negate).
    have hC_ne : C ≠ [] := by
      intro hnil
      have h1nil : c₁' = [] := by
        cases h : c₁' with
        | nil => rfl
        | cons a _ =>
          have ha : a ∈ C := (hmemC a).mpr (Or.inl (by rw [h]; exact List.mem_cons_self))
          rw [hnil] at ha; cases ha
      have h2nil : c₂' = [] := by
        cases h : c₂' with
        | nil => rfl
        | cons a _ =>
          have ha : a ∈ C := (hmemC a).mpr (Or.inr (by rw [h]; exact List.mem_cons_self))
          rw [hnil] at ha; cases ha
      have hc1_eq : c₁ = [z] := by
        have hp := clause_perm_cons_filter (hF.wf c₁ hc1F).1 hzc1
        change c₁.Perm (z :: c₁') at hp; rw [h1nil] at hp
        exact List.perm_singleton.mp hp
      have hc2_eq : c₂ = [z] := by
        have hp := clause_perm_cons_filter (hF.wf c₂ hc2F).1 hzc2
        change c₂.Perm (z :: c₂') at hp; rw [h2nil] at hp
        exact List.perm_singleton.mp hp
      have hu2 : 2 ≤ unitOcc F z := by
        rw [unitOcc_perm hperm, unitOcc_eq_countP, List.countP_cons, List.countP_cons, hc1_eq,
          hc2_eq]
        simp
      have hlt := hF.noR2 z (by omega)
      omega
    have hsat_ge3 : 3 ≤ satByLits F lits := by
      obtain ⟨w, hwC⟩ := List.exists_mem_of_ne_nil _ hC_ne
      have hw_pos : 0 < litOcc F w := by
        rw [litOcc_pos_iff]
        rcases (hmemC w).mp hwC with h1 | h2
        · exact ⟨c₁, hc1F, List.mem_of_mem_filter h1⟩
        · exact ⟨c₂, hc2F, List.mem_of_mem_filter h2⟩
      have hwn_pos : 0 < litOcc F w.negate := hF.no_pure hw_pos
      obtain ⟨d, hdF, hwnd⟩ := (litOcc_pos_iff F w.negate).mp hwn_pos
      have hwn_not1 : w.negate ∉ c₁ := fun hm => by
        by_cases he : w.negate = z
        · exact (hnot_z_C w hwC).2 (by rw [← negate_negate w, he])
        · exact hnoComp w hwC
            ((hmemC w.negate).mpr (Or.inl (List.mem_filter.mpr ⟨hm, by simp [he]⟩)))
      have hwn_not2 : w.negate ∉ c₂ := fun hm => by
        by_cases he : w.negate = z
        · exact (hnot_z_C w hwC).2 (by rw [← negate_negate w, he])
        · exact hnoComp w hwC
            ((hmemC w.negate).mpr (Or.inr (List.mem_filter.mpr ⟨hm, by simp [he]⟩)))
      have hd_rest : d ∈ rest := by
        have hcm := hperm.subset hdF
        simp only [List.mem_cons] at hcm
        rcases hcm with rfl | rfl | hr
        · exact absurd hwnd hwn_not1
        · exact absurd hwnd hwn_not2
        · exact hr
      have hrest_pos : 0 < satByLits rest lits := by
        rw [satByLits_eq_countP]
        rw [List.countP_pos_iff]
        exact ⟨d, hd_rest, List.any_eq_true.mpr
          ⟨w.negate, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hwC, rfl⟩), decide_eq_true hwnd⟩⟩
      have hsat_p : satByLits F lits = satByLits (c₁ :: c₂ :: rest) lits := hperm.countP_eq _
      rw [hsat_p]
      have hs1 : lits.any (fun l => decide (l ∈ c₁)) = true :=
        List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hzc1⟩
      have hs2 : lits.any (fun l => decide (l ∈ c₂)) = true :=
        List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hzc2⟩
      simp only [satByLits_eq_countP, List.countP_cons, hs1, hs2, ↓reduceIte] at hrest_pos ⊢
      omega
    refine ⟨?_, validBranchVec_three_two, ?_, .cons (by omega) (.cons le_rfl .nil)⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨wellFormedCNF_assignLits hF.wf lits, length_assignLits_le F lits,
          fun _ hv => mem_vars_assignLits_subset hv⟩
      · exact ⟨wellFormedCNF_assignLit hF.wf z.negate,
          Nat.le_of_add_right_le (length_assignLit_le F z.negate),
          fun _ hv => mem_vars_assignLit_subset hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      have hz2' : litOcc F z.negate = 2 := hz2
      rw [yesInstance_assignLits_iff F hcons, ← hz2', yesInstance_assignLit_iff]
      constructor
      · rintro ⟨σ, hσ⟩
        by_cases hzn_t : Literal.eval σ z.negate = true
        · exact Or.inr ⟨σ, hzn_t, hσ⟩
        · have hz_t : Literal.eval σ z = true := by
            rw [Literal.eval_negate] at hzn_t
            cases h : Literal.eval σ z <;> simp [h] at hzn_t ⊢
          by_cases hall : ∀ w ∈ C, Literal.eval σ w = false
          · left
            refine ⟨σ, fun l hl => ?_, hσ⟩
            simp only [lits, List.mem_cons, List.mem_map] at hl
            rcases hl with rfl | ⟨w, hw, rfl⟩
            · exact hz_t
            · rw [Literal.eval_negate, hall w hw]; rfl
          · push Not at hall
            obtain ⟨w, hwC, hwt'⟩ := hall
            have hwt : Literal.eval σ w = true := by cases h : Literal.eval σ w <;> simp_all
            right
            refine ⟨setLit σ z.negate, eval_setLit_self σ z.negate, hσ.trans ?_⟩
            have hw_ne_var : w.1 ≠ z.1 := by
              intro he
              have hnz := hnot_z_C w hwC
              rcases w with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only at he; subst he
              cases b₁ <;> cases b₂ <;> [exact hnz.1 rfl; exact hnz.2 rfl;
                exact hnz.2 rfl; exact hnz.1 rfl]
            have hu_rest : [z.negate] ∈ rest := by
              have hcm := hperm.subset hunit
              simp only [List.mem_cons] at hcm
              rcases hcm with h1 | h2 | hr
              · exact absurd (h1 ▸ hzc1) (by simp [ne_negate_skew z])
              · exact absurd (h2 ▸ hzc2) (by simp [ne_negate_skew z])
              · exact hr
            obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hu_rest
            have hperm' : F.Perm (c₁ :: c₂ :: [z.negate] :: (l₁ ++ l₂)) :=
              hperm.trans ((((List.perm_middle (l₁ := l₁) (l₂ := l₂) (a := [z.negate])).symm.trans
                (by rw [hsp])).symm.cons c₂).cons c₁)
            have hother_z : litOcc (l₁ ++ l₂) z = 0 := by
              rw [hsp, litOcc_append, litOcc_cons] at hrest_z
              rw [litOcc_append]; omega
            have hother_ge : satCount σ (l₁ ++ l₂) ≤ satCount (setLit σ z.negate) (l₁ ++ l₂) := by
              have := satCount_setLit_add_litOcc_negate σ (l₁ ++ l₂) z.negate
              rw [negate_negate, hother_z] at this; omega
            have hu_false : Clause.eval σ [z.negate] = false := by
              simp [Bool.eq_false_iff.mpr hzn_t]
            have hu_true : Clause.eval (setLit σ z.negate) [z.negate] = true := by
              simp [eval_setLit_self σ z.negate]
            have hw_sat : ∀ c : Clause ℕ, w ∈ c → Clause.eval (setLit σ z.negate) c = true :=
              fun c hwc => (Clause.eval_eq_true_iff _ _).mpr ⟨w, hwc, by
                rw [setLit_eq_of_ne σ (show w.1 ≠ z.negate.1 from hw_ne_var)]
                exact (Literal.eval_eq_true_iff σ w).mp hwt⟩
            rw [satCount_perm hperm' σ, satCount_perm hperm' (setLit σ z.negate),
              satCount_cons, satCount_cons, satCount_cons,
              satCount_cons, satCount_cons, satCount_cons, hu_false, hu_true]
            have hle1 : (if Clause.eval σ c₁ = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have hle2 : (if Clause.eval σ c₂ = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
            rcases (hmemC w).mp hwC with hw1 | hw2
            · have hc1_t := hw_sat c₁ (List.mem_of_mem_filter hw1)
              simp only [hc1_t, Bool.false_eq_true, ↓reduceIte]; omega
            · have hc2_t := hw_sat c₂ (List.mem_of_mem_filter hw2)
              simp only [hc2_t, Bool.false_eq_true, ↓reduceIte]; omega
      · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩

theorem bRule7Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule7Step F k = none) : NoBRule7 F := by
  unfold bRule7Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2 ∧ [z.negate] ∈ F)) with
  | none =>
    intro z hz hu
    have hbad := findLit_eq_none hf z (by have := hz.1; omega)
    simp [hz.1, hz.2, hu] at hbad
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    obtain ⟨c₁, rest1, c₂, _, he1, he2, _, _, _, _⟩ := extract_two_clauses hpz.1
    rw [he1] at h; dsimp only at h
    rw [he2] at h; simp at h

/-- **Lemma `br7` (B-Rule 7)**: If an `R1–R6` irreducible formula `F` (without B1–B3, B5) has a
`(2, 2)`-literal `z` with unit clause `[z.negate] ∈ F`, branching with `(z = 1, C₁ C₂ = 0)` and
`(z = 0)` is not inferior to the `(3, 2)`-branching. -/
theorem lemma_br7 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb5 : NoBRule5 F) {z : Literal ℕ} (hz : IsIJLiteral F z 2 2)
    (hu : [z.negate] ∈ F) (k : ℕ) :
    ∃ bs, bRule7Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule7Step F k with
  | none => exact absurd hu (bRule7Step_none_spec h z hz)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule7Step_sound hF hb1 hb2 hb3 hb5 h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-- After B-Rule 7, every clause containing a `(2, 2)`-literal has length `≥ 2`. -/
theorem twoTwo_clause_ge_two {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb7 : NoBRule7 F)
    {z : Literal ℕ} (hz : IsIJLiteral F z 2 2) {c : Clause ℕ} (hc : c ∈ F) (hzc : z ∈ c) :
    2 ≤ c.length := by
  have hne0 : c.length ≠ 0 := (List.length_pos_of_mem hzc).ne'
  have hne1 : c.length ≠ 1 := by
    intro hlen1
    have hpc := clause_perm_cons_filter (hF.wf c hc).1 hzc
    have hflen : (c.filter (· ≠ z)).length = 0 := by
      have hl := hpc.length_eq; simp only [List.length_cons] at hl; omega
    have hfnil : c.filter (· ≠ z) = [] := List.eq_nil_of_length_eq_zero hflen
    rw [hfnil] at hpc
    have hu : [z] ∈ F := List.perm_singleton.mp hpc ▸ hc
    have hzn : IsIJLiteral F z.negate 2 2 := ⟨hz.2, by rw [negate_negate]; exact hz.1⟩
    exact hb7 z.negate hzn (by rw [negate_negate]; exact hu)
  omega

/-! ### B-Rule 8 (Lemma `br8`) -/

/-- No B-Rule 8 applies to `F`: for any `(2, 2)`-literal `z`, the two clauses containing `z` do not
have one containing an `(i, 1)`-literal `y₁` and the other containing a `(2, 2)`-literal `y₂ ≠ z`.
-/
@[expose] def NoBRule8 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsIJLiteral F z 2 2 →
    ∀ c₁ c₂ rest, F.Perm (c₁ :: c₂ :: rest) → z ∈ c₁ → z ∈ c₂ →
      ∀ y₁ ∈ c₁, litOcc F y₁.negate = 1 →
        ∀ y₂ ∈ c₂, y₂ ≠ z → IsIJLiteral F y₂ 2 2 → False

/-- Executable B-Rule 8 step: finds a `(2, 2)`-literal `z` whose two `z`-clauses have one with an
`(i, 1)`-literal `y₁` and the other with a `(2, 2)`-literal `y₂ ≠ z`, and branches on `y₂` with
`reduceOnce` on `y₂ = 1`. -/
@[expose] def bRule8Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          (c₁.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2))) ||
          (c₂.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
            c₁.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)))
        | none => false
      | none => false) with
  | none => none
  | some z =>
    match extractClause (fun c => decide (z ∈ c)) F with
    | some (c₁, rest1) =>
      match extractClause (fun c => decide (z ∈ c)) rest1 with
      | some (c₂, _) =>
        let pick :=
          if c₁.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
             c₂.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)) then
            c₂.find? (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2))
          else
            c₁.find? (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2))
        match pick with
        | some y₂ => some [reduceOnce (assignLit F y₂) (k - 2), (assignLit F y₂.negate, k - 2)]
        | none => none
      | none => none
    | none => none

private theorem bRule8_not_irred {F rest : CNF ℕ} {z y₁ y₂ : Literal ℕ} {c₁ c₂ : Clause ℕ}
    (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hz : IsIJLiteral F z 2 2)
    (hperm : F.Perm (c₁ :: c₂ :: rest)) (hzc1 : z ∈ c₁) (hzc2 : z ∈ c₂)
    (hrest_z : litOcc rest z = 0)
    (hy1 : y₁ ∈ c₁) (hy1_neg : litOcc F y₁.negate = 1)
    (hy2 : y₂ ∈ c₂) (hy2_ne : y₂ ≠ z) (hy2_22 : IsIJLiteral F y₂ 2 2) :
    ¬ IsR1to6Irreducible (assignLit F y₂) := by
  intro hirred
  have hc1F : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
  have hc2F : c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hy2_deg4 : varDeg F y₂.1 = 4 := by
    rw [varDeg_eq_litOcc_add_negate (z := y₂), hy2_22.1, hy2_22.2]
  have hy2_not_c1 : y₂ ∉ c₁ := fun hm =>
    hb5 z hz c₁ c₂ rest hperm hzc1 hzc2 y₂ hm y₂ hy2 hy2_ne rfl hy2_deg4
  have hy2n_not_c1 : y₂.negate ∉ c₁ := fun hm =>
    hb5 z hz c₁ c₂ rest hperm hzc1 hzc2 y₂.negate hm y₂ hy2
      (fun e => hF.no_taut_pair hc2F hzc2 (by rw [← e, negate_negate]; exact hy2))
      rfl hy2_deg4
  have hc1_filt : c₁.filter (· ≠ y₂.negate) = c₁ :=
    List.filter_eq_self.mpr fun w hw => by
      simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hy2n_not_c1 hw
  have hc1_surv : c₁ ∈ assignLit F y₂ := mem_assignLit_iff.mpr
    ⟨(hF.wf c₁ hc1F).2, c₁, hc1F, hy2_not_c1, hc1_filt.symm⟩
  have hz_occ1 : litOcc (assignLit F y₂) z = 1 := by
    have hpa : (assignLit F y₂).Perm (assignLit (c₁ :: c₂ :: rest) y₂) := perm_assignLit hperm y₂
    rw [litOcc_perm hpa, assignLit_cons, assignLit_cons]
    have hne1 : c₁.isEmpty = false := List.isEmpty_eq_false_iff.mpr (hF.wf c₁ hc1F).2
    simp only [hy2_not_c1, hy2, hc1_filt, hne1, Bool.false_eq_true, ↓reduceIte, litOcc_cons, hzc1]
    have hrz : litOcc (assignLit rest y₂) z = 0 :=
      Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest y₂ z).trans hrest_z.le)
    omega
  have hzn_pos : 0 < litOcc (assignLit F y₂) z.negate := hirred.no_pure (by omega)
  have hy1_ne_z : y₁ ≠ z := fun e => by rw [e] at hy1_neg; have := hz.2; omega
  have hy1_pos : 0 < litOcc F y₁ := (litOcc_pos_iff F y₁).mpr ⟨c₁, hc1F, hy1⟩
  have hy1_ge3 : 3 ≤ litOcc F y₁ := by
    have hc := lit_cases_of_noBRule12 hF hb1 hb2 hy1_pos
    simp only [isIJLiteral_iff] at hc; omega
  have hy1_unit : [y₁.negate] ∈ F := hb3 y₁ hy1_ge3 hy1_neg
  have hy1n_ne_y2 : y₁.negate ≠ y₂ := fun e => by
    rw [e] at hy1_neg; have := hy2_22.1; omega
  have hy1n_ne_y2n : y₁.negate ≠ y₂.negate := fun e => by
    rw [e] at hy1_neg; have := hy2_22.2; omega
  have hy1_unit_surv : [y₁.negate] ∈ assignLit F y₂ := mem_assignLit_iff.mpr
    ⟨by simp, [y₁.negate], hy1_unit, by simp [hy1n_ne_y2.symm], by simp [hy1n_ne_y2n]⟩
  have hy1_neg_le1 : litOcc (assignLit F y₂) y₁.negate ≤ 1 :=
    (litOcc_assignLit_le F y₂ y₁.negate).trans hy1_neg.le
  have h2le := hirred.noR6 z.negate hzn_pos (by rw [negate_negate]; exact hz_occ1) c₁ hc1_surv
    (by rw [negate_negate]; exact hzc1) y₁ hy1 (by rw [negate_negate]; exact hy1_ne_z)
  omega

theorem bRule8Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (h : bRule8Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule8Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          (c₁.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2))) ||
          (c₂.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
            c₁.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)))
        | none => false
      | none => false) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
    obtain ⟨⟨hz1, hz2⟩, hmatch⟩ := hpz
    obtain ⟨c₁, rest1, c₂, rest, he1, he2, hzc1, hzc2, hperm, hrest_z⟩ := extract_two_clauses hz1
    rw [he1] at h hmatch; dsimp only at h hmatch
    rw [he2] at h hmatch; dsimp only at h hmatch
    have finish : ∀ y₂, IsIJLiteral F y₂ 2 2 → ¬ IsR1to6Irreducible (assignLit F y₂) →
        ChildrenBounded F
          [reduceOnce (assignLit F y₂) (k - 2), (assignLit F y₂.negate, k - 2)] ∧
        ValidBranching F k
          [reduceOnce (assignLit F y₂) (k - 2), (assignLit F y₂.negate, k - 2)] [3, 2] := by
      intro y₂ hy2_22 hn
      have hd1 : (reduceOnce (assignLit F y₂) (k - 2)).2 ≤ k - 3 := by
        have := reduceOnce_drop_of_not_irred (k := k - 2) (wellFormedCNF_assignLit hF.wf y₂) hn
        omega
      refine ⟨?_, validBranchVec_three_two, ?_, .cons hd1 (.cons le_rfl .nil)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · have hr := reduceOnce_sound (k := k - 2) (wellFormedCNF_assignLit hF.wf y₂)
          exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F y₂)),
            fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
        · exact ⟨wellFormedCNF_assignLit hF.wf y₂.negate,
            Nat.le_of_add_right_le (length_assignLit_le F y₂.negate),
            fun _ hv => mem_vars_assignLit_subset hv⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        have hbr := yesInstance_branchOnLit_iff F k y₂
        simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, hy2_22.1, hy2_22.2] at hbr
        rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf y₂)).2.1]
    split_ifs at h with hc1_any
    · cases hfy : c₂.find?
          (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)) with
      | none => rw [hfy] at h; cases h
      | some y₂ =>
        rw [hfy] at h; simp only [Option.some.injEq] at h; subst h
        have hy2_c2 : y₂ ∈ c₂ := List.mem_of_find?_eq_some hfy
        have hy2p := List.find?_some hfy
        simp only [decide_eq_true_eq] at hy2p
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc1_any
        obtain ⟨⟨y₁, hy1_c1, hy1_neg⟩, _⟩ := hc1_any
        exact finish y₂ ⟨hy2p.2.1, hy2p.2.2⟩
          (bRule8_not_irred hF hb1 hb2 hb3 hb5 ⟨hz1, hz2⟩ hperm hzc1 hzc2 hrest_z
            hy1_c1 hy1_neg hy2_c2 hy2p.1 ⟨hy2p.2.1, hy2p.2.2⟩)
    · cases hfy : c₁.find?
          (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)) with
      | none => rw [hfy] at h; cases h
      | some y₂ =>
        rw [hfy] at h; simp only [Option.some.injEq] at h; subst h
        have hy2_c1 : y₂ ∈ c₁ := List.mem_of_find?_eq_some hfy
        have hy2p := List.find?_some hfy
        simp only [decide_eq_true_eq] at hy2p
        simp only [Bool.or_eq_true] at hmatch
        have h2nd := hmatch.resolve_left hc1_any
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2nd
        obtain ⟨⟨y₁, hy1_c2, hy1_neg⟩, _⟩ := h2nd
        exact finish y₂ ⟨hy2p.2.1, hy2p.2.2⟩
          (bRule8_not_irred hF hb1 hb2 hb3 hb5 ⟨hz1, hz2⟩
            (hperm.trans (List.Perm.swap c₂ c₁ rest)) hzc2 hzc1 hrest_z
            hy1_c2 hy1_neg hy2_c1 hy2p.1 ⟨hy2p.2.1, hy2p.2.2⟩)

theorem bRule8Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule8Step F k = none) : NoBRule8 F := by
  unfold bRule8Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          (c₁.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2))) ||
          (c₂.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
            c₁.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)))
        | none => false
      | none => false) with
  | none =>
    intro z hz c₁ c₂ rest hperm hzc1 hzc2 y₁ hy1 hy1_neg y₂ hy2 hy2_ne hy2_22
    obtain ⟨d₁, rest1, d₂, restd, he1, he2, hzd1, hzd2, hpermd, hrestd⟩ :=
      extract_two_clauses hz.1
    have hbad : ¬ ((decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) F with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) =>
            (c₁.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
              c₂.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2))) ||
            (c₂.any (fun y₁ => decide (litOcc F y₁.negate = 1)) &&
              c₁.any (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)))
          | none => false
        | none => false) = true) := by
      rw [findLit_eq_none hf z (by have := hz.1; omega)]; decide
    rw [he1] at hbad; dsimp only at hbad
    rw [he2] at hbad; dsimp only at hbad
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hbad
    rcases two_clauses_eq_or_swap hpermd hzd1 hzd2 hrestd hperm hzc1 hzc2 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbad ⟨⟨hz.1, hz.2⟩, Or.inl ⟨⟨y₁, hy1, hy1_neg⟩,
        ⟨y₂, hy2, hy2_ne, hy2_22.1, hy2_22.2⟩⟩⟩
    · exact hbad ⟨⟨hz.1, hz.2⟩, Or.inr ⟨⟨y₁, hy1, hy1_neg⟩,
        ⟨y₂, hy2, hy2_ne, hy2_22.1, hy2_22.2⟩⟩⟩
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
    obtain ⟨⟨hz1, _⟩, hmatch⟩ := hpz
    obtain ⟨c₁, rest1, c₂, _, he1, he2, _, _, _, _⟩ := extract_two_clauses hz1
    rw [he1] at h hmatch; dsimp only at h hmatch
    rw [he2] at h hmatch; dsimp only at h hmatch
    split_ifs at h with hc1_any
    · cases hfy : c₂.find?
          (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)) with
      | some _ => rw [hfy] at h; simp at h
      | none =>
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc1_any
        obtain ⟨_, y₂, hy2, hprop⟩ := hc1_any
        have := List.find?_eq_none.mp hfy y₂ hy2
        simp [hprop] at this
    · cases hfy : c₁.find?
          (fun y₂ => decide (y₂ ≠ z ∧ litOcc F y₂ = 2 ∧ litOcc F y₂.negate = 2)) with
      | some _ => rw [hfy] at h; simp at h
      | none =>
        simp only [Bool.or_eq_true] at hmatch
        have h2nd := hmatch.resolve_left hc1_any
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2nd
        obtain ⟨_, y₂, hy2, hprop⟩ := h2nd
        have := List.find?_eq_none.mp hfy y₂ hy2
        simp [hprop] at this

/-- **Lemma `br8` (B-Rule 8)**: If for the two clauses containing a `(2, 2)`-literal `z` in an
`R1–R6` irreducible formula `F` (without B1–B3, B5), one contains an `(i, 1)`-literal `y₁` and the
other contains a `(2, 2)`-literal `y₂ ≠ z`, then branching on `y₂` and applying R-Rule 6 on
`y₂ = 1` is not inferior to the `(3, 2)`-branching. -/
theorem lemma_br8 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb5 : NoBRule5 F) {z y₁ y₂ : Literal ℕ} {c₁ c₂ : Clause ℕ} {rest : CNF ℕ}
    (hz : IsIJLiteral F z 2 2) (hperm : F.Perm (c₁ :: c₂ :: rest)) (hzc1 : z ∈ c₁)
    (hzc2 : z ∈ c₂) (hy1 : y₁ ∈ c₁) (hy1_neg : litOcc F y₁.negate = 1)
    (hy2 : y₂ ∈ c₂) (hy2_ne : y₂ ≠ z) (hy2_22 : IsIJLiteral F y₂ 2 2) (k : ℕ) :
    ∃ bs, bRule8Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule8Step F k with
  | none =>
    exact absurd (bRule8Step_none_spec h z hz c₁ c₂ rest hperm hzc1 hzc2
      y₁ hy1 hy1_neg y₂ hy2 hy2_ne hy2_22) id
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule8Step_sound hF hb1 hb2 hb3 hb5 h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-! ### Definition 1: Skewed and Evened `(2, 2)`-Literals -/

/-- Every literal other than `z` in every clause containing `z` is a singleton. -/
@[expose] def AllOthersSingleton (F : CNF ℕ) (z : Literal ℕ) : Prop :=
  ∀ c ∈ F, z ∈ c → ∀ y ∈ c, y ≠ z → IsSingleton F y

/-- Every literal other than `z` in every clause containing `z` is a `(2, 2)`-literal. -/
@[expose] def AllOthersTwoTwo (F : CNF ℕ) (z : Literal ℕ) : Prop :=
  ∀ c ∈ F, z ∈ c → ∀ y ∈ c, y ≠ z → IsIJLiteral F y 2 2

/-- **Definition 1 (Section 4)**: A `(2, 2)`-literal `z` is *skewed* if for one polarity
`z₁ ∈ {z, z.negate}`, all other literals in the two clauses containing `z₁` are singletons, and
all other literals in the two clauses containing `z₁.negate` are `(2, 2)`-literals. -/
@[expose] def IsSkewed (F : CNF ℕ) (z : Literal ℕ) : Prop :=
  IsIJLiteral F z 2 2 ∧
  ((AllOthersSingleton F z ∧ AllOthersTwoTwo F z.negate) ∨
   (AllOthersSingleton F z.negate ∧ AllOthersTwoTwo F z))

/-- **Definition 1 (Section 4)**: A `(2, 2)`-literal `z` is *evened* if all other literals in all
four clauses containing `z` or `z.negate` are `(2, 2)`-literals. -/
@[expose] def IsEvened (F : CNF ℕ) (z : Literal ℕ) : Prop :=
  IsIJLiteral F z 2 2 ∧ AllOthersTwoTwo F z ∧ AllOthersTwoTwo F z.negate

theorem isSkewed_negate {F : CNF ℕ} {z : Literal ℕ} (h : IsSkewed F z) :
    IsSkewed F z.negate := by
  refine ⟨⟨h.1.2, by rw [negate_negate]; exact h.1.1⟩, ?_⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by rw [negate_negate]; exact h1, h2⟩
  · exact Or.inl ⟨h1, by rw [negate_negate]; exact h2⟩

theorem isEvened_negate {F : CNF ℕ} {z : Literal ℕ} (h : IsEvened F z) :
    IsEvened F z.negate :=
  ⟨⟨h.1.2, by rw [negate_negate]; exact h.1.1⟩, h.2.2, by rw [negate_negate]; exact h.2.1⟩

/-- Helper: after R1–R6 and B1–B8, for any `(2, 2)`-literal `z`, all other literals in the two
clauses containing `z` are either all singletons or all `(2, 2)`-literals. -/
theorem allOthers_singleton_or_twoTwo {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) (hb3 : NoBRule3 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    {z : Literal ℕ} (hz : IsIJLiteral F z 2 2) :
    AllOthersSingleton F z ∨ AllOthersTwoTwo F z := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hns, hnt⟩ := hnot
  unfold AllOthersSingleton at hns; push Not at hns
  unfold AllOthersTwoTwo at hnt; push Not at hnt
  obtain ⟨cₐ, hcₐF, hzcₐ, yₐ, hyₐ_c, hyₐ_ne, hyₐ_ns⟩ := hns
  obtain ⟨c_b, hc_bF, hzc_b, y_b, hy_b_c, hy_b_ne, hy_b_nt⟩ := hnt
  have hyₐ_22 : IsIJLiteral F yₐ 2 2 := by
    have hge2 := twoTwo_clause_ge_two hF hb7 hz hcₐF hzcₐ
    rcases lit_in_ge2_clause_cases hF hb1 hb2 hb3 hcₐF hge2 hyₐ_c with ⟨_, hs⟩ | h22
    · exact absurd hs hyₐ_ns
    · exact h22
  have hy_b_sing : IsSingleton F y_b := by
    have hge2 := twoTwo_clause_ge_two hF hb7 hz hc_bF hzc_b
    rcases lit_in_ge2_clause_cases hF hb1 hb2 hb3 hc_bF hge2 hy_b_c with ⟨_, hs⟩ | h22
    · exact hs
    · exact absurd h22 hy_b_nt
  obtain ⟨c₁, _, c₂, rest, _, _, hzc1, hzc2, hperm, hrest_z⟩ := extract_two_clauses hz.1
  have hmem_pair : ∀ c ∈ F, z ∈ c → c = c₁ ∨ c = c₂ := fun c hc hzc => by
    have hcm := hperm.subset hc
    simp only [List.mem_cons] at hcm
    rcases hcm with rfl | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hzc ((litOcc_eq_zero_iff rest z).mp hrest_z c hr)
  have h_other_nonempty : ∀ c ∈ F, z ∈ c → ∃ w ∈ c, w ≠ z := fun c hc hzc => by
    have hge2 := twoTwo_clause_ge_two hF hb7 hz hc hzc
    have hp := clause_perm_cons_filter (hF.wf c hc).1 hzc
    have hflen : 0 < (c.filter (· ≠ z)).length := by
      have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hflen
    exact ⟨w, List.mem_of_mem_filter hw, by simpa using (List.mem_filter.mp hw).2⟩
  rcases hmem_pair cₐ hcₐF hzcₐ with hA | hA <;> rcases hmem_pair c_b hc_bF hzc_b with hB | hB
  · have hc2F : c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨w, hw_c2, hw_ne⟩ := h_other_nonempty c₂ hc2F hzc2
    rcases lit_in_ge2_clause_cases hF hb1 hb2 hb3 hc2F
        (twoTwo_clause_ge_two hF hb7 hz hc2F hzc2) hw_c2 with ⟨_, hws⟩ | hw22
    · exact hb8 z hz c₂ c₁ rest (hperm.trans (List.Perm.swap c₂ c₁ rest)) hzc2 hzc1
        w hw_c2 hws.2.1 yₐ (hA ▸ hyₐ_c) hyₐ_ne hyₐ_22
    · exact hb8 z hz c₁ c₂ rest hperm hzc1 hzc2
        y_b (hB ▸ hy_b_c) hy_b_sing.2.1 w hw_c2 hw_ne hw22
  · exact hb8 z hz c₂ c₁ rest (hperm.trans (List.Perm.swap c₂ c₁ rest)) hzc2 hzc1
      y_b (hB ▸ hy_b_c) hy_b_sing.2.1 yₐ (hA ▸ hyₐ_c) hyₐ_ne hyₐ_22
  · exact hb8 z hz c₁ c₂ rest hperm hzc1 hzc2
      y_b (hB ▸ hy_b_c) hy_b_sing.2.1 yₐ (hA ▸ hyₐ_c) hyₐ_ne hyₐ_22
  · have hc1F : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
    obtain ⟨w, hw_c1, hw_ne⟩ := h_other_nonempty c₁ hc1F hzc1
    rcases lit_in_ge2_clause_cases hF hb1 hb2 hb3 hc1F
        (twoTwo_clause_ge_two hF hb7 hz hc1F hzc1) hw_c1 with ⟨_, hws⟩ | hw22
    · exact hb8 z hz c₁ c₂ rest hperm hzc1 hzc2
        w hw_c1 hws.2.1 yₐ (hA ▸ hyₐ_c) hyₐ_ne hyₐ_22
    · exact hb8 z hz c₂ c₁ rest (hperm.trans (List.Perm.swap c₂ c₁ rest)) hzc2 hzc1
        y_b (hB ▸ hy_b_c) hy_b_sing.2.1 w hw_c1 hw_ne hw22

/-- Classification after R1–R7 and B1–B8 (Section 4, right after Definition 1): every
`(2, 2)`-literal in an irreducible formula without B-Rules 1–8 is either skewed or evened. -/
theorem skewed_or_evened_of_noBRule1to8 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) (hb3 : NoBRule3 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    {z : Literal ℕ} (hz : IsIJLiteral F z 2 2) : IsSkewed F z ∨ IsEvened F z := by
  have hzn : IsIJLiteral F z.negate 2 2 := ⟨hz.2, by rw [negate_negate]; exact hz.1⟩
  rcases allOthers_singleton_or_twoTwo hF.toIsR1to6Irreducible hb1 hb2 hb3 hb7 hb8 hz with
    hz_s | hz_22 <;>
  rcases allOthers_singleton_or_twoTwo hF.toIsR1to6Irreducible hb1 hb2 hb3 hb7 hb8 hzn with
    hzn_s | hzn_22
  · exfalso
    obtain ⟨c, hcF, hzc, hno_i1⟩ := hF.noR7 z hz
    rcases hzc with hzin | hznin
    · have hge2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hz hcF hzin
      have hp := clause_perm_cons_filter (hF.wf c hcF).1 hzin
      have hflen : 0 < (c.filter (· ≠ z)).length := by
        have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
      obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hflen
      have hw_c : w ∈ c := List.mem_of_mem_filter hw
      have hw_ne_z : w ≠ z := by simpa using (List.mem_filter.mp hw).2
      have hw_ne_zn : w ≠ z.negate := fun e => hF.no_taut_pair hcF hzin (e ▸ hw_c)
      have hws := hz_s c hcF hzin w hw_c hw_ne_z
      have := hno_i1 w hw_c hw_ne_z hw_ne_zn
      have := hws.2.1; omega
    · have hznin' : z.negate ∈ c := hznin
      have hge2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hzn hcF hznin'
      have hp := clause_perm_cons_filter (hF.wf c hcF).1 hznin'
      have hflen : 0 < (c.filter (· ≠ z.negate)).length := by
        have hl := hp.length_eq
        rw [List.length_cons] at hl
        rw [hl] at hge2
        exact Nat.le_of_succ_le_succ hge2
      obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hflen
      have hw_c : w ∈ c := List.mem_of_mem_filter hw
      have hw_ne_zn : w ≠ z.negate := by simpa using (List.mem_filter.mp hw).2
      have hw_ne_z : w ≠ z := fun e => by
        have := hF.no_taut_pair hcF hznin; rw [negate_negate] at this; exact this (e ▸ hw_c)
      have hws := hzn_s c hcF hznin w hw_c hw_ne_zn
      have := hno_i1 w hw_c hw_ne_z hw_ne_zn
      have := hws.2.1; omega
  · exact Or.inl ⟨hz, Or.inl ⟨hz_s, hzn_22⟩⟩
  · exact Or.inl ⟨hz, Or.inr ⟨hzn_s, hz_22⟩⟩
  · exact Or.inr ⟨hz, hz_22, hzn_22⟩


theorem allOthersSingleton_iff (F : CNF ℕ) (z : Literal ℕ) :
    AllOthersSingleton F z ↔ ∀ c ∈ F, z ∈ c → ∀ y ∈ c, y ≠ z → IsSingleton F y := Iff.rfl

theorem allOthersTwoTwo_iff (F : CNF ℕ) (z : Literal ℕ) :
    AllOthersTwoTwo F z ↔ ∀ c ∈ F, z ∈ c → ∀ y ∈ c, y ≠ z → IsIJLiteral F y 2 2 := Iff.rfl

theorem isSkewed_iff (F : CNF ℕ) (z : Literal ℕ) :
    IsSkewed F z ↔
      IsIJLiteral F z 2 2 ∧
      ((AllOthersSingleton F z ∧ AllOthersTwoTwo F z.negate) ∨
       (AllOthersSingleton F z.negate ∧ AllOthersTwoTwo F z)) := Iff.rfl

theorem isEvened_iff (F : CNF ℕ) (z : Literal ℕ) :
    IsEvened F z ↔ IsIJLiteral F z 2 2 ∧ AllOthersTwoTwo F z ∧ AllOthersTwoTwo F z.negate :=
  Iff.rfl

theorem bRule7Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule7Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule7Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule8Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule8Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule8Step at h
  repeat' (first | split at h | (dsimp only at h; split at h))
  all_goals cases h
  all_goals (simp only [List.length_cons, List.length_nil]; omega)

end Papers.arxiv_1503_02920
