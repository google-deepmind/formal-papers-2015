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

public import Papers.arxiv_1503_02920.BranchingRule2

/-!
# Branching Rules 3–6

This module formalizes Section 4's branching rules B-Rules 3–6 (Lemmas `br3`–`br6`) of Jianer Chen
and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
(`arXiv:1503.02920`).

## Main definitions

* `Papers.arxiv_1503_02920.IsSingleton`: an `(i, 1)`-literal whose negated clause is unit.
* `Papers.arxiv_1503_02920.NoBRule3` .. `NoBRule6`: non-applicability predicates for B-Rules 3–6.
* `Papers.arxiv_1503_02920.bRule3Step` .. `bRule6Step`: executable branching steps.

## Main results

* `Papers.arxiv_1503_02920.lemma_br3` .. `lemma_br6`: Lemmas `br3`–`br6`.
* `Papers.arxiv_1503_02920.bRule3Step_sound` .. `bRule6Step_sound`: executable soundness.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

private theorem ne_negate_mid (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_inj_mid {a b : Literal ℕ} (h : a.negate = b.negate) : a = b := by
  have h' := congrArg Std.Sat.Literal.negate h
  rwa [negate_negate, negate_negate] at h'

/-- Helper: extract the two clauses containing a literal `z` with `litOcc F z = 2`. -/
theorem extract_two_clauses {F : CNF ℕ} {z : Literal ℕ} (hz : litOcc F z = 2) :
    ∃ c₁ rest1 c₂ rest,
      extractClause (fun c => decide (z ∈ c)) F = some (c₁, rest1) ∧
      extractClause (fun c => decide (z ∈ c)) rest1 = some (c₂, rest) ∧
      z ∈ c₁ ∧ z ∈ c₂ ∧ F.Perm (c₁ :: c₂ :: rest) ∧ litOcc rest z = 0 := by
  have hex1 : ∃ c ∈ F, decide (z ∈ c) = true := by
    obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff F z).mp (by omega)
    exact ⟨c, hc, decide_eq_true hzc⟩
  cases h1 : extractClause (fun c => decide (z ∈ c)) F with
  | none =>
    obtain ⟨c, hc, hpc⟩ := hex1
    have := (extractClause_eq_none_iff.mp h1) c hc
    rw [hpc] at this; cases this
  | some p1 =>
    rcases p1 with ⟨c₁, rest1⟩
    obtain ⟨hz1, hp1⟩ := extractClause_eq_some_iff h1
    simp only [decide_eq_true_eq] at hz1
    have hr1 : litOcc rest1 z = 1 := by
      have := litOcc_perm hp1 z; rw [litOcc_cons] at this; simp [hz1] at this; omega
    have hex2 : ∃ c ∈ rest1, decide (z ∈ c) = true := by
      obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff rest1 z).mp (by omega)
      exact ⟨c, hc, decide_eq_true hzc⟩
    cases h2 : extractClause (fun c => decide (z ∈ c)) rest1 with
    | none =>
      obtain ⟨c, hc, hpc⟩ := hex2
      have := (extractClause_eq_none_iff.mp h2) c hc
      rw [hpc] at this; cases this
    | some p2 =>
      rcases p2 with ⟨c₂, rest⟩
      obtain ⟨hz2, hp2⟩ := extractClause_eq_some_iff h2
      simp only [decide_eq_true_eq] at hz2
      have hr : litOcc rest z = 0 := by
        have := litOcc_perm hp2 z; rw [litOcc_cons] at this; simp [hz2] at this; omega
      exact ⟨c₁, rest1, c₂, rest, rfl, h2, hz1, hz2, hp1.trans (hp2.cons c₁), hr⟩

/-- After R-Rules 1–6 and B-Rules 1–2, every occurring literal has occurrence counts in
`{(3,1), (1,3), (4,1), (1,4), (2,2)}`. -/
theorem lit_cases_of_noBRule12 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) {z : Literal ℕ} (hz : 0 < litOcc F z) :
    IsIJLiteral F z 3 1 ∨ IsIJLiteral F z 1 3 ∨
      IsIJLiteral F z 4 1 ∨ IsIJLiteral F z 1 4 ∨ IsIJLiteral F z 2 2 := by
  have hdeg3 : varDeg F z.1 ≠ 3 := hb2 z.1
  rw [varDeg_eq_litOcc_add_negate (z := z)] at hdeg3
  have hc := lit_cases_of_noBRule1 hF hb1 hz
  simp only [isIJLiteral_iff] at hc ⊢
  omega

/-! ### B-Rule 3 (Lemma `br3`) and singletons -/

/-- An `(i, 1)`-literal `z` is a *singleton* if the unique clause containing `z.negate` is the
unit clause `[z.negate]` (Section 4, right after Lemma `br3`). -/
@[expose] def IsSingleton (F : CNF ℕ) (z : Literal ℕ) : Prop :=
  0 < litOcc F z ∧ litOcc F z.negate = 1 ∧ [z.negate] ∈ F

/-- No B-Rule 3 applies to `F`: every `(i, 1)`-literal with `i ≥ 3` is a singleton. -/
@[expose] def NoBRule3 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, 3 ≤ litOcc F z → litOcc F z.negate = 1 → [z.negate] ∈ F

/-- Executable B-Rule 3 step: finds an `(i, 1)`-literal `z` (`i ≥ 3`) whose negated clause is not
unit, and branches with `(z = 1)` and `(z = y₁ = ⋯ = yₕ = 0)`. -/
@[expose] def bRule3Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1 ∧ [z.negate] ∉ F)) with
  | none => none
  | some z =>
    match extractClause (fun c => decide (z.negate ∈ c)) F with
    | none => none
    | some (cNeg, _) =>
      let lits := z.negate :: (cNeg.filter (· ≠ z.negate)).map Std.Sat.Literal.negate
      some [(assignLit F z, k - litOcc F z), (assignLits F lits, k - satByLits F lits)]

theorem bRule3Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (h : bRule3Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule3Step at h
  cases hf : findLit F
      (fun z => decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1 ∧ [z.negate] ∉ F)) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    cases he : extractClause (fun c => decide (z.negate ∈ c)) F with
    | none => rw [he] at h; cases h
    | some p =>
      rcases p with ⟨cNeg, _⟩
      rw [he] at h; dsimp only at h
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hzn_in, hpNeg⟩ := extractClause_eq_some_iff he
      simp only [decide_eq_true_eq] at hzn_in
      have hcNegF : cNeg ∈ F := hpNeg.symm.subset List.mem_cons_self
      obtain ⟨_, hiff⟩ := branch_iOne_nonUnit_sound hF hpz.2.1 hcNegF hzn_in k
      set lits := z.negate :: (cNeg.filter (· ≠ z.negate)).map Std.Sat.Literal.negate
      have hsat_ge2 : 2 ≤ satByLits F lits := by
        have hne_others : cNeg.filter (· ≠ z.negate) ≠ [] := by
          intro hemp
          have hp := clause_perm_cons_filter (hF.wf cNeg hcNegF).1 hzn_in
          rw [hemp] at hp
          exact hpz.2.2 (List.perm_singleton.mp hp ▸ hcNegF)
        obtain ⟨w, hw_filt⟩ := List.exists_mem_of_ne_nil _ hne_others
        have hw_cNeg : w ∈ cNeg := List.mem_of_mem_filter hw_filt
        have hw_ne : w ≠ z.negate := by simpa using (List.mem_filter.mp hw_filt).2
        have hw_neg_ge2 : 2 ≤ litOcc F w.negate :=
          hF.noR6 z (by omega) hpz.2.1 cNeg hcNegF hzn_in w hw_cNeg hw_ne
        have hw_neg_in_lits : w.negate ∈ lits :=
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw_filt, rfl⟩)
        have hle : litOcc F w.negate ≤ satByLits F lits := by
          rw [litOcc_eq_countP, satByLits_eq_countP]
          apply List.countP_mono_left
          intro c _ hc
          simp only [decide_eq_true_eq] at hc
          exact List.any_eq_true.mpr ⟨w.negate, hw_neg_in_lits, decide_eq_true hc⟩
        omega
      refine ⟨?_, validBranchVec_three_two, ?_, .cons (by omega) (.cons (by omega) .nil)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨wellFormedCNF_assignLit hF.wf z,
            Nat.le_of_add_right_le (length_assignLit_le F z),
            fun _ hv => mem_vars_assignLit_subset hv⟩
        · exact ⟨wellFormedCNF_assignLits hF.wf lits, length_assignLits_le F lits,
            fun _ hv => mem_vars_assignLits_subset hv⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        exact hiff

theorem bRule3Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule3Step F k = none) : NoBRule3 F := by
  unfold bRule3Step at h
  cases hf : findLit F
      (fun z => decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1 ∧ [z.negate] ∉ F)) with
  | none =>
    intro z h3 h1
    by_contra hnot
    have hbad := findLit_eq_none hf z (by omega)
    simp [h3, h1, hnot] at hbad
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    cases he : extractClause (fun c => decide (z.negate ∈ c)) F with
    | some _ => rw [he] at h; simp at h
    | none =>
      obtain ⟨c, hc, hzc⟩ := (litOcc_pos_iff F z.negate).mp (by omega)
      have := extractClause_eq_none_iff.mp he c hc
      simp [hzc] at this

/-- **Lemma `br3` (B-Rule 3)**: If an `R1–R6` irreducible formula `F` has an `(i, 1)`-literal `z`
(`i ≥ 3`) whose unique negated clause is not a unit clause, then branching with `z = 1` and
`z = y₁ = ⋯ = yₕ = 0` is not inferior to the `(3, 2)`-branching. -/
theorem lemma_br3 {F : CNF ℕ} (hF : IsR1to6Irreducible F) {z : Literal ℕ}
    (h3 : 3 ≤ litOcc F z) (h1 : litOcc F z.negate = 1) (hnu : [z.negate] ∉ F) (k : ℕ) :
    ∃ bs, bRule3Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule3Step F k with
  | none => exact absurd (bRule3Step_none_spec h z h3 h1) hnu
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule3Step_sound hF h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-- After R1–R6 and B1–B3, any literal `w` occurring in a `2⁺`-clause is either a `(3, 1)`- or
`(4, 1)`-singleton, or a `(2, 2)`-literal (never a `(1, 3)`- or `(1, 4)`-literal). -/
theorem lit_in_ge2_clause_cases {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) (hb3 : NoBRule3 F) {c : Clause ℕ} (hc : c ∈ F) (hlen : 2 ≤ c.length)
    {w : Literal ℕ} (hw : w ∈ c) :
    ((litOcc F w = 3 ∨ litOcc F w = 4) ∧ IsSingleton F w) ∨ IsIJLiteral F w 2 2 := by
  have hw_pos : 0 < litOcc F w := (litOcc_pos_iff F w).mpr ⟨c, hc, hw⟩
  have hnot_one : litOcc F w ≠ 1 := by
    intro hw1
    have hcases := lit_cases_of_noBRule12 hF hb1 hb2 hw_pos
    have hwn_ge3 : 3 ≤ litOcc F w.negate := by simp only [isIJLiteral_iff] at hcases; omega
    have hu : [w] ∈ F := by
      have := hb3 w.negate hwn_ge3 (by rw [negate_negate]; exact hw1)
      rwa [negate_negate] at this
    obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hu
    have hocc := hw1
    rw [hsp, litOcc_append, litOcc_cons] at hocc
    simp only [List.mem_singleton, ↓reduceIte] at hocc
    rw [hsp] at hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with h | rfl | h
    · exact absurd hw ((litOcc_eq_zero_iff l₁ w).mp (by omega) c h)
    · simp at hlen
    · exact absurd hw ((litOcc_eq_zero_iff l₂ w).mp (by omega) c h)
  rcases lit_cases_of_noBRule12 hF hb1 hb2 hw_pos with h31 | h13 | h41 | h14 | h22
  · have h3 := h31.1
    exact Or.inl ⟨Or.inl h3, by omega, h31.2, hb3 w (by omega) h31.2⟩
  · exact absurd h13.1 hnot_one
  · have h4 := h41.1
    exact Or.inl ⟨Or.inr h4, by omega, h41.2, hb3 w (by omega) h41.2⟩
  · exact absurd h14.1 hnot_one
  · exact Or.inr h22

/-! ### B-Rule 4 (Lemma `br4`) -/

/-- No B-Rule 4 applies to `F`: no `(i, 1)`-literal (`i ≥ 3`) appears in a 2-clause. -/
@[expose] def NoBRule4 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, 3 ≤ litOcc F z → litOcc F z.negate = 1 → ∀ c ∈ F, z ∈ c → c.length ≠ 2

/-- Executable B-Rule 4 step: finds an `(i, 1)`-literal `z` (`i ≥ 3`) in a 2-clause `[z, y]` and
branches with `(z = 1)` and `(z = 0, y = 1)`. -/
@[expose] def bRule4Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1) &&
      F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none => none
  | some z =>
    match F.find? (fun c => decide (c.length = 2 ∧ z ∈ c)) with
    | none => none
    | some c =>
      let y := (c.filter (· ≠ z)).headD z
      some [(assignLit F z, k - litOcc F z),
            (assignLits F [z.negate, y], k - satByLits F [z.negate, y])]

theorem bRule4Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (h : bRule4Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule4Step at h
  cases hf : findLit F (fun z => decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1) &&
      F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hpz
    cases hfc : F.find? (fun c => decide (c.length = 2 ∧ z ∈ c)) with
    | none => rw [hfc] at h; cases h
    | some c =>
      rw [hfc] at h; dsimp only at h
      simp only [Option.some.injEq] at h; subst h
      have hcF : c ∈ F := List.mem_of_find?_eq_some hfc
      have hcp := List.find?_some hfc
      simp only [decide_eq_true_eq] at hcp
      have hndc : c.Nodup := (hF.wf c hcF).1
      have hpc : c.Perm (z :: c.filter (· ≠ z)) := clause_perm_cons_filter hndc hcp.2
      have hflen : (c.filter (· ≠ z)).length = 1 := by
        have hl := hpc.length_eq; simp only [List.length_cons] at hl; omega
      obtain ⟨y, hy_eq⟩ : ∃ y, c.filter (· ≠ z) = [y] := by
        rcases h : c.filter (· ≠ z) with _ | ⟨y, _ | _⟩ <;> rw [h] at hflen <;> simp at hflen
        exact ⟨y, rfl⟩
      have hy_def : (c.filter (· ≠ z)).headD z = y := by rw [hy_eq]; rfl
      have hy_in_f : y ∈ c.filter (· ≠ z) := by rw [hy_eq]; simp
      have hy_c : y ∈ c := List.mem_of_mem_filter hy_in_f
      have hy_ne_z : y ≠ z := by simpa using (List.mem_filter.mp hy_in_f).2
      have hy_ne_zn : y ≠ z.negate := fun e => hF.no_taut_pair hcF hcp.2 (e ▸ hy_c)
      have hpc2 : c.Perm [z, y] := by rw [hy_eq] at hpc; exact hpc
      have hcons : ConsistentLits [z.negate, y] := by
        intro l hl hln
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
        rcases hl with rfl | rfl <;> rcases hln with e | e
        · exact (ne_negate_mid _).symm e
        · rw [negate_negate] at e; exact hy_ne_z e.symm
        · exact hy_ne_z (negate_inj_mid e)
        · exact (ne_negate_mid _).symm e
      have hsat_ge2 : 2 ≤ satByLits F [z.negate, y] := by
        obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hcF
        have hzn_not_c : z.negate ∉ c := hF.no_taut_pair hcF hcp.2
        have hzn1 := hpz.1.2
        rw [hsp, litOcc_append, litOcc_cons] at hzn1
        simp only [hzn_not_c, ↓reduceIte, zero_add] at hzn1
        have hle : ∀ G : CNF ℕ, litOcc G z.negate ≤ satByLits G [z.negate, y] := fun G => by
          rw [litOcc_eq_countP, satByLits_eq_countP]
          apply List.countP_mono_left
          intro d _ hd
          simp only [decide_eq_true_eq] at hd
          exact List.any_eq_true.mpr ⟨z.negate, List.mem_cons_self, decide_eq_true hd⟩
        have hc_sat : ([z.negate, y]).any (fun l => decide (l ∈ c)) = true :=
          List.any_eq_true.mpr ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hy_c⟩
        rw [hsp]
        have h1 := hle l₁
        have h2 := hle l₂
        simp only [satByLits_eq_countP, List.countP_append, List.countP_cons, hc_sat,
          ↓reduceIte] at h1 h2 ⊢
        omega
      rw [hy_def]
      refine ⟨?_, validBranchVec_three_two, ?_, .cons (by omega) (.cons (by omega) .nil)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨wellFormedCNF_assignLit hF.wf z,
            Nat.le_of_add_right_le (length_assignLit_le F z),
            fun _ hv => mem_vars_assignLit_subset hv⟩
        · exact ⟨wellFormedCNF_assignLits hF.wf [z.negate, y], length_assignLits_le F _,
            fun _ hv => mem_vars_assignLits_subset hv⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        rw [yesInstance_assignLit_iff, yesInstance_assignLits_iff F hcons]
        constructor
        · rintro ⟨σ, hσ⟩
          by_cases hz_t : Literal.eval σ z = true
          · exact Or.inl ⟨σ, hz_t, hσ⟩
          · by_cases hy_t : Literal.eval σ y = true
            · right
              refine ⟨σ, fun l hl => ?_, hσ⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl
              · rw [Literal.eval_negate, Bool.eq_false_iff.mpr hz_t]; rfl
              · exact hy_t
            · left
              refine ⟨setLit σ z, eval_setLit_self σ z, hσ.trans ?_⟩
              obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hcF
              have hzn_not_c : z.negate ∉ c := hF.no_taut_pair hcF hcp.2
              have hzn1 := hpz.1.2
              rw [hsp, litOcc_append, litOcc_cons] at hzn1
              simp only [hzn_not_c, ↓reduceIte, zero_add] at hzn1
              have h1 := satCount_setLit_add_litOcc_negate σ l₁ z
              have h2 := satCount_setLit_add_litOcc_negate σ l₂ z
              have hc_false : Clause.eval σ c = false := by
                rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
                rintro ⟨l, hlc, hlt⟩
                have hm := hpc2.subset hlc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl
                · exact hz_t ((Literal.eval_eq_true_iff σ _).mpr hlt)
                · exact hy_t ((Literal.eval_eq_true_iff σ _).mpr hlt)
              have hc_true : Clause.eval (setLit σ z) c = true := by
                rw [Clause.eval_eq_true_iff]
                exact ⟨z, hcp.2, (Literal.eval_eq_true_iff (setLit σ z) z).mp
                  (eval_setLit_self σ z)⟩
              rw [hsp, satCount_append, satCount_cons, satCount_append, satCount_cons,
                hc_false, hc_true]
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
        · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩

theorem bRule4Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule4Step F k = none) : NoBRule4 F := by
  unfold bRule4Step at h
  cases hf : findLit F (fun z => decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1) &&
      F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none =>
    intro z h3 h1 c hc hzc hlen
    have hbad : ¬ ((decide (3 ≤ litOcc F z ∧ litOcc F z.negate = 1) &&
        F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) = true) := by
      rw [findLit_eq_none hf z (by omega)]; decide
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hbad
    exact hbad ⟨⟨h3, h1⟩, c, hc, hlen, hzc⟩
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hpz
    cases hfc : F.find? (fun c => decide (c.length = 2 ∧ z ∈ c)) with
    | some _ => rw [hfc] at h; simp at h
    | none =>
      obtain ⟨c, hc, hlen, hzc⟩ := hpz.2
      have := List.find?_eq_none.mp hfc c hc
      simp [hlen, hzc] at this

/-- **Lemma `br4` (B-Rule 4)**: If an `R1–R6` irreducible formula `F` has an `(i, 1)`-literal `z`
(`i ≥ 3`) in a 2-clause `(z y)`, branching with `(z = 1)` and `(z = 0, y = 1)` is not inferior to
the `(3, 2)`-branching. -/
theorem lemma_br4 {F : CNF ℕ} (hF : IsR1to6Irreducible F) {z : Literal ℕ}
    (h3 : 3 ≤ litOcc F z) (h1 : litOcc F z.negate = 1) {c : Clause ℕ} (hc : c ∈ F)
    (hzc : z ∈ c) (hlen : c.length = 2) (k : ℕ) :
    ∃ bs, bRule4Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule4Step F k with
  | none => exact absurd hlen (bRule4Step_none_spec h z h3 h1 c hc hzc)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule4Step_sound hF h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-- After R-Rule 2 and B-Rule 4, every `(i, 1)`-literal (`i ≥ 3`) only appears in `3⁺`-clauses. -/
theorem singleton_clause_ge_three {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb4 : NoBRule4 F)
    {z : Literal ℕ} (h3 : 3 ≤ litOcc F z) (h1 : litOcc F z.negate = 1)
    {c : Clause ℕ} (hc : c ∈ F) (hzc : z ∈ c) : 3 ≤ c.length := by
  have hne0 : c.length ≠ 0 := List.length_pos_of_mem hzc |>.ne'
  have hne1 : c.length ≠ 1 := by
    intro hlen1
    have hpc := clause_perm_cons_filter (hF.wf c hc).1 hzc
    have hflen : (c.filter (· ≠ z)).length = 0 := by
      have hl := hpc.length_eq; simp only [List.length_cons] at hl; omega
    have hfnil : c.filter (· ≠ z) = [] := List.eq_nil_of_length_eq_zero hflen
    rw [hfnil] at hpc
    have hu : [z] ∈ F := List.perm_singleton.mp hpc ▸ hc
    have hpos : 0 < unitOcc F z := by
      simp only [unitOcc_eq_countP, List.countP_pos_iff, decide_eq_true_eq]
      exact ⟨_, hu, rfl⟩
    have hlt := hF.noR2 z (by omega)
    omega
  have hne2 : c.length ≠ 2 := hb4 z h3 h1 c hc hzc
  omega

/-! ### B-Rule 5 (Lemma `br5`) -/

/-- No B-Rule 5 applies to `F`: for any `(2, 2)`-literal `z`, the two clauses containing `z` do not
both contain literals of the same 4-variable (other than `z`). -/
@[expose] def NoBRule5 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsIJLiteral F z 2 2 →
    ∀ c₁ c₂ rest, F.Perm (c₁ :: c₂ :: rest) → z ∈ c₁ → z ∈ c₂ →
      ∀ y₁ ∈ c₁, ∀ y₂ ∈ c₂, y₁ ≠ z → y₁.1 = y₂.1 → varDeg F y₁.1 ≠ 4

/-- Executable B-Rule 5 step: finds a `(2, 2)`-literal `z` whose two `z`-clauses share a 4-variable
`y`, branches on `z`, and applies `reduceOnce` to the `z = 1` branch. -/
@[expose] def bRule5Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg F y₁.1 = 4) &&
            c₂.any (fun y₂ => decide (y₂.1 = y₁.1)))
        | none => false
      | none => false) with
  | none => none
  | some z => some [reduceOnce (assignLit F z) (k - 2), (assignLit F z.negate, k - 2)]

/-- Helper: if `F` is `R1–R6` irreducible, `z` is `(2, 2)` with `z`-clauses `c₁, c₂` both
containing a literal of the same 4-variable `x ≠ z.1`, then `varDeg (assignLit F z) x = 2`, so
`assignLit F z` is not `R1–R6` irreducible. -/
theorem not_irred_assignLit_of_shared_deg4 {F rest : CNF ℕ} {z y₁ y₂ : Literal ℕ}
    {c₁ c₂ : Clause ℕ} (hF : IsR1to6Irreducible F)
    (hperm : F.Perm (c₁ :: c₂ :: rest)) (hz1 : z ∈ c₁) (hz2 : z ∈ c₂) (hrest_z : litOcc rest z = 0)
    (hy1 : y₁ ∈ c₁) (hy2 : y₂ ∈ c₂) (hy1_ne : y₁ ≠ z) (hvar : y₁.1 = y₂.1)
    (hdeg4 : varDeg F y₁.1 = 4) : ¬ IsR1to6Irreducible (assignLit F z) := by
  intro hirred
  set x := y₁.1
  have hx_ne_z : x ≠ z.1 := by
    intro he
    have hc1F : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
    have hy1_ne_zn : y₁ ≠ z.negate := fun e => hF.no_taut_pair hc1F hz1 (e ▸ hy1)
    rcases y₁ with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only [x] at he; subst he
    cases b₁ <;> cases b₂ <;> [exact hy1_ne rfl; exact hy1_ne_zn rfl;
      exact hy1_ne_zn rfl; exact hy1_ne rfl]
  have hrest_deg : varDeg rest x = 2 := by
    have hdp := varDeg_perm hperm x
    rw [hdeg4] at hdp
    -- Each non-tautological clause contributes at most 1 to varDeg, and c₁, c₂ each contribute 1
    have hclause_one : ∀ c ∈ F, ∀ y ∈ c, y.1 = x →
        (if (x, true) ∈ c then 1 else 0) + (if (x, false) ∈ c then 1 else 0) = 1 := by
      intro c hc y hy hyx
      have hnt := hF.no_taut_pair hc hy
      rcases y with ⟨v, b⟩; simp only at hyx; subst hyx
      cases b
      · have hnt' : (x, true) ∉ c := hnt
        simp [hy, hnt']
      · have hnt' : (x, false) ∉ c := hnt
        simp [hy, hnt']
    have hc1F : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
    have hc2F : c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have h1 := hclause_one c₁ hc1F y₁ hy1 rfl
    have h2 := hclause_one c₂ hc2F y₂ hy2 hvar.symm
    rw [varDeg_eq_add] at hdp ⊢
    rw [litOcc_cons, litOcc_cons, litOcc_cons, litOcc_cons] at hdp
    omega
  -- On rest, z does not occur and z.negate has variable z.1 ≠ x, so varDeg (assignLit rest z) x = 2
  have hassign_perm : (assignLit F z).Perm (assignLit (c₁ :: c₂ :: rest) z) :=
    perm_assignLit hperm z
  have hassign_eq : assignLit (c₁ :: c₂ :: rest) z = assignLit rest z := by
    rw [assignLit_cons, assignLit_cons]; simp [hz1, hz2]
  have hdeg_rest_asgn : ∀ G : CNF ℕ, litOcc G z = 0 →
      ∀ l : Literal ℕ, l.1 = x → litOcc (assignLit G z) l = litOcc G l := by
    intro G hGz l hlx
    have hl_ne_zn : l ≠ z.negate := fun e => by
      have h1 : l.1 = z.1 := by
        have := congrArg Prod.fst e
        simp only [Std.Sat.Literal.negate] at this
        exact this
      exact hx_ne_z (hlx ▸ h1)
    induction G with
    | nil => simp [assignLit_nil, litOcc_nil]
    | cons c r ih =>
      rw [litOcc_cons] at hGz
      have hzc : z ∉ c := by by_contra hm; simp [hm] at hGz
      have hrz : litOcc r z = 0 := by simp only [hzc, ↓reduceIte, zero_add] at hGz; exact hGz
      rw [assignLit_cons, litOcc_cons]
      simp only [hzc, ↓reduceIte]
      by_cases hlc : l ∈ c
      · have hlf : l ∈ c.filter (· ≠ z.negate) :=
          List.mem_filter.mpr ⟨hlc, by simp [hl_ne_zn]⟩
        have hne : (c.filter (· ≠ z.negate)).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hlf)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, litOcc_cons, hlf, hlc]
        rw [ih hrz]
      · have hlf : l ∉ c.filter (· ≠ z.negate) := fun hm => hlc (List.mem_of_mem_filter hm)
        cases (c.filter (· ≠ z.negate)).isEmpty
        · simp only [Bool.false_eq_true, ↓reduceIte, litOcc_cons, hlf, hlc, zero_add]; exact ih hrz
        · simp only [↓reduceIte, hlc, zero_add]; exact ih hrz
  have hdeg2 : varDeg (assignLit F z) x = 2 := by
    rw [varDeg_perm hassign_perm, hassign_eq]
    rw [varDeg_eq_add] at hrest_deg ⊢
    rw [hdeg_rest_asgn rest hrest_z (x, true) rfl, hdeg_rest_asgn rest hrest_z (x, false) rfl]
    exact hrest_deg
  have hge3 := hirred.deg_ge_three (by rw [hdeg2]; omega)
  omega

theorem bRule5Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (h : bRule5Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule5Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg F y₁.1 = 4) &&
            c₂.any (fun y₂ => decide (y₂.1 = y₁.1)))
        | none => false
      | none => false) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
    obtain ⟨⟨hz1, hz2⟩, hmatch⟩ := hpz
    obtain ⟨c₁, rest1, c₂, rest, he1, he2, hzc1, hzc2, hperm, hrest_z⟩ := extract_two_clauses hz1
    rw [he1] at hmatch; dsimp only at hmatch
    rw [he2] at hmatch; dsimp only at hmatch
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmatch
    obtain ⟨y₁, hy1, ⟨hy1_ne, hdeg4⟩, y₂, hy2, hvar⟩ := hmatch
    have hn := not_irred_assignLit_of_shared_deg4 hF hperm hzc1 hzc2 hrest_z hy1 hy2 hy1_ne
      hvar.symm hdeg4
    have hd1 : (reduceOnce (assignLit F z) (k - 2)).2 ≤ k - 3 := by
      have := reduceOnce_drop_of_not_irred (k := k - 2) (wellFormedCNF_assignLit hF.wf z) hn
      omega
    refine ⟨?_, validBranchVec_three_two, ?_, .cons hd1 (.cons le_rfl .nil)⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · have hr := reduceOnce_sound (k := k - 2) (wellFormedCNF_assignLit hF.wf z)
        exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F z)),
          fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
      · exact ⟨wellFormedCNF_assignLit hF.wf z.negate,
          Nat.le_of_add_right_le (length_assignLit_le F z.negate),
          fun _ hv => mem_vars_assignLit_subset hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      have hbr := yesInstance_branchOnLit_iff F k z
      simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, hz1, hz2] at hbr
      rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf z)).2.1]

/-- Helper: any two clauses `c₁, c₂` containing `z` in `F` (when `litOcc F z = 2`) must be the
same unordered pair `{c₁, c₂}` returned by `extract_two_clauses`. -/
theorem two_clauses_eq_or_swap {F rest rest' : CNF ℕ} {z : Literal ℕ} {c₁ c₂ d₁ d₂ : Clause ℕ}
    (hp1 : F.Perm (c₁ :: c₂ :: rest)) (hz1 : z ∈ c₁) (hz2 : z ∈ c₂) (hr1 : litOcc rest z = 0)
    (hp2 : F.Perm (d₁ :: d₂ :: rest')) (hd1 : z ∈ d₁) (hd2 : z ∈ d₂) :
    (c₁ = d₁ ∧ c₂ = d₂) ∨ (c₁ = d₂ ∧ c₂ = d₁) := by
  have hp : (c₁ :: c₂ :: rest).Perm (d₁ :: d₂ :: rest') := hp1.symm.trans hp2
  have h1 : d₁ ∈ c₁ :: c₂ :: rest := hp.symm.subset List.mem_cons_self
  simp only [List.mem_cons] at h1
  rcases h1 with rfl | rfl | hr
  · have hp' : (c₂ :: rest).Perm (d₂ :: rest') := hp.cons_inv
    have h2 : d₂ ∈ c₂ :: rest := hp'.symm.subset List.mem_cons_self
    simp only [List.mem_cons] at h2
    rcases h2 with rfl | hr'
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd hd2 ((litOcc_eq_zero_iff rest z).mp hr1 d₂ hr')
  · have hp' : (c₁ :: rest).Perm (d₂ :: rest') :=
      ((List.Perm.swap d₁ c₁ rest).symm.trans hp).cons_inv
    have h2 : d₂ ∈ c₁ :: rest := hp'.symm.subset List.mem_cons_self
    simp only [List.mem_cons] at h2
    rcases h2 with rfl | hr'
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd hd2 ((litOcc_eq_zero_iff rest z).mp hr1 d₂ hr')
  · exact absurd hd1 ((litOcc_eq_zero_iff rest z).mp hr1 d₁ hr)

theorem bRule5Step_none_spec {F : CNF ℕ} {k : ℕ} (hF : IsR1to6Irreducible F)
    (h : bRule5Step F k = none) : NoBRule5 F := by
  unfold bRule5Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg F y₁.1 = 4) &&
            c₂.any (fun y₂ => decide (y₂.1 = y₁.1)))
        | none => false
      | none => false) with
  | some _ => rw [hf] at h; cases h
  | none =>
    intro z hz c₁ c₂ rest hperm hzc1 hzc2 y₁ hy1 y₂ hy2 hy1_ne hvar hdeg4
    obtain ⟨d₁, rest1, d₂, restd, he1, he2, hzd1, hzd2, hpermd, hrestd⟩ :=
      extract_two_clauses hz.1
    have hbad : ¬ ((decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) F with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) =>
            c₁.any (fun y₁ => decide (y₁ ≠ z ∧ varDeg F y₁.1 = 4) &&
              c₂.any (fun y₂ => decide (y₂.1 = y₁.1)))
          | none => false
        | none => false) = true) := by
      rw [findLit_eq_none hf z (by have := hz.1; omega)]; decide
    rw [he1] at hbad; dsimp only at hbad
    rw [he2] at hbad; dsimp only at hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, not_and, not_exists] at hbad
    have hnot := hbad ⟨hz.1, hz.2⟩
    rcases two_clauses_eq_or_swap hpermd hzd1 hzd2 hrestd hperm hzc1 hzc2 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot y₁ hy1 ⟨hy1_ne, hdeg4⟩ y₂ hy2 hvar.symm
    · have hy2_ne : y₂ ≠ z := by
        intro e
        rw [e] at hvar
        have hc1F : d₂ ∈ F := hpermd.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
        have hy1_ne_zn : y₁ ≠ z.negate := fun e' => hF.no_taut_pair hc1F hzc1 (e' ▸ hy1)
        rcases y₁ with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only at hvar; subst hvar
        cases b₁ <;> cases b₂ <;> [exact hy1_ne rfl; exact hy1_ne_zn rfl;
          exact hy1_ne_zn rfl; exact hy1_ne rfl]
      exact hnot y₂ hy2 ⟨hy2_ne, hvar ▸ hdeg4⟩ y₁ hy1 hvar

/-- **Lemma `br5` (B-Rule 5)**: If an `R1–R6` irreducible formula `F` contains a `(2, 2)`-literal
`z` whose two clauses both contain literals of the same 4-variable `y` (other than `z`), then
branching on `z` and applying a reduction rule on `z = 1` is not inferior to `(3, 2)`. -/
theorem lemma_br5 {F : CNF ℕ} (hF : IsR1to6Irreducible F) {z y₁ y₂ : Literal ℕ}
    {c₁ c₂ : Clause ℕ} {rest : CNF ℕ} (hz : IsIJLiteral F z 2 2)
    (hperm : F.Perm (c₁ :: c₂ :: rest)) (hzc1 : z ∈ c₁) (hzc2 : z ∈ c₂)
    (hy1 : y₁ ∈ c₁) (hy2 : y₂ ∈ c₂) (hy1_ne : y₁ ≠ z) (hvar : y₁.1 = y₂.1)
    (hdeg4 : varDeg F y₁.1 = 4) (k : ℕ) :
    ∃ bs, bRule5Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule5Step F k with
  | none =>
    exact absurd hdeg4 (bRule5Step_none_spec hF h z hz c₁ c₂ rest hperm hzc1 hzc2 y₁ hy1 y₂ hy2
      hy1_ne hvar)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule5Step_sound hF h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-! ### B-Rule 6 (Lemma `br6`) -/

/-- No B-Rule 6 applies to `F`: for any `(2, 2)`-literal `z`, the two clauses containing `z` share
no common literal other than `z`. -/
@[expose] def NoBRule6 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsIJLiteral F z 2 2 →
    ∀ c₁ c₂ rest, F.Perm (c₁ :: c₂ :: rest) → z ∈ c₁ → z ∈ c₂ →
      ∀ y ∈ c₁, y ≠ z → y ∉ c₂

/-- Executable B-Rule 6 step: finds a `(2, 2)`-literal `z` whose two `z`-clauses share a literal
`y ≠ z`, and branches with `(y = 1)` followed by `reduceOnce` (pure `z.negate`) and `(y = 0)`. -/
@[expose] def bRule6Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) => c₁.any (fun y => decide (y ≠ z ∧ y ∈ c₂))
        | none => false
      | none => false) with
  | none => none
  | some z =>
    match extractClause (fun c => decide (z ∈ c)) F with
    | some (c₁, rest1) =>
      match extractClause (fun c => decide (z ∈ c)) rest1 with
      | some (c₂, _) =>
        match c₁.find? (fun y => decide (y ≠ z ∧ y ∈ c₂)) with
        | some y => some [reduceOnce (assignLit F y) (k - 4), (assignLit F y.negate, k - 1)]
        | none => none
      | none => none
    | none => none

theorem bRule6Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb5 : NoBRule5 F)
    (h : bRule6Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [5, 1] := by
  unfold bRule6Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) => c₁.any (fun y => decide (y ≠ z ∧ y ∈ c₂))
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
    cases hfy : c₁.find? (fun y => decide (y ≠ z ∧ y ∈ c₂)) with
    | none => rw [hfy] at h; cases h
    | some y =>
      rw [hfy] at h; dsimp only at h
      simp only [Option.some.injEq] at h; subst h
      have hy_c1 : y ∈ c₁ := List.mem_of_find?_eq_some hfy
      have hyp := List.find?_some hfy
      simp only [decide_eq_true_eq] at hyp
      obtain ⟨hy_ne_z, hy_c2⟩ := hyp
      -- y has litOcc F y ≥ 2 and varDeg F y.1 ≠ 4 (by B-Rule 5), so y is (4, 1)!
      have hy_ge2 : 2 ≤ litOcc F y := by
        rw [litOcc_perm hperm, litOcc_cons, litOcc_cons]
        simp only [hy_c1, hy_c2, ↓reduceIte]; omega
      have hy_deg_ne4 : varDeg F y.1 ≠ 4 :=
        hb5 z ⟨hz1, hz2⟩ c₁ c₂ rest hperm hzc1 hzc2 y hy_c1 y hy_c2 hy_ne_z rfl
      have hy_41 : IsIJLiteral F y 4 1 := by
        have hc := lit_cases_of_noBRule12 hF.toIsR1to6Irreducible hb1 hb2 (z := y) (by omega)
        rw [varDeg_eq_litOcc_add_negate (z := y)] at hy_deg_ne4
        simp only [isIJLiteral_iff] at hc ⊢
        omega
      -- By R-Rule 7 (hF.noR7 z), there is a clause c ∈ F containing z or z.negate with no (i, 1)
      -- literal other than z, z.negate; hence y ∉ c, so c must contain z.negate and survives!
      have hn : ¬ IsR1to6Irreducible (assignLit F y) := by
        intro hirred
        have hz0 : litOcc (assignLit F y) z = 0 := by
          rw [litOcc_eq_zero_iff]
          intro c hc hzc
          obtain ⟨_, c₀, hc₀F, hyn, rfl⟩ := mem_assignLit_iff.mp hc
          have hzc0 : z ∈ c₀ := List.mem_of_mem_filter hzc
          have hcm := hperm.subset hc₀F
          simp only [List.mem_cons] at hcm
          rcases hcm with rfl | rfl | hr
          · exact hyn hy_c1
          · exact hyn hy_c2
          · exact (litOcc_eq_zero_iff rest z).mp hrest_z c₀ hr hzc0
        obtain ⟨c₀, hc₀F, hzc0, hno_i1⟩ := hF.noR7 z ⟨hz1, hz2⟩
        have hy_ne_zn : y ≠ z.negate := fun e =>
          hF.no_taut_pair (hperm.symm.subset List.mem_cons_self) hzc1 (e ▸ hy_c1)
        have hy_not_c0 : y ∉ c₀ := fun hyc0 => by
          have := hno_i1 y hyc0 hy_ne_z hy_ne_zn
          have := hy_41.2; omega
        have hzn_c0 : z.negate ∈ c₀ := by
          rcases hzc0 with hz_in | hzn_in
          · exfalso
            have hcm := hperm.subset hc₀F
            simp only [List.mem_cons] at hcm
            rcases hcm with rfl | rfl | hr
            · exact hy_not_c0 hy_c1
            · exact hy_not_c0 hy_c2
            · exact (litOcc_eq_zero_iff rest z).mp hrest_z c₀ hr hz_in
          · exact hzn_in
        have hzn_ne_yn : z.negate ≠ y.negate := fun e => hy_ne_z (negate_inj_mid e).symm
        have hmem : z.negate ∈ c₀.filter (· ≠ y.negate) :=
          List.mem_filter.mpr ⟨hzn_c0, by simp [hzn_ne_yn]⟩
        have hzn_pos : 0 < litOcc (assignLit F y) z.negate :=
          (litOcc_pos_iff _ _).mpr
            ⟨_, mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hmem, c₀, hc₀F, hy_not_c0, rfl⟩, hmem⟩
        have := hirred.no_pure hzn_pos
        rw [negate_negate] at this; omega
      have hd1 : (reduceOnce (assignLit F y) (k - 4)).2 ≤ k - 5 := by
        have := reduceOnce_drop_of_not_irred (k := k - 4) (wellFormedCNF_assignLit hF.wf y) hn
        omega
      refine ⟨?_, ⟨by simp, by simp⟩, ?_, .cons hd1 (.cons le_rfl .nil)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · have hr := reduceOnce_sound (k := k - 4) (wellFormedCNF_assignLit hF.wf y)
          exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F y)),
            fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
        · exact ⟨wellFormedCNF_assignLit hF.wf y.negate,
            Nat.le_of_add_right_le (length_assignLit_le F y.negate),
            fun _ hv => mem_vars_assignLit_subset hv⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        have hbr := yesInstance_branchOnLit_iff F k y
        simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, hy_41.1, hy_41.2] at hbr
        rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf y)).2.1]

theorem bRule6Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule6Step F k = none) : NoBRule6 F := by
  unfold bRule6Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) => c₁.any (fun y => decide (y ≠ z ∧ y ∈ c₂))
        | none => false
      | none => false) with
  | none =>
    intro z hz c₁ c₂ rest hperm hzc1 hzc2 y hy1 hy_ne hy2
    obtain ⟨d₁, rest1, d₂, restd, he1, he2, hzd1, hzd2, hpermd, hrestd⟩ :=
      extract_two_clauses hz.1
    have hbad : ¬ ((decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) F with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) => c₁.any (fun y => decide (y ≠ z ∧ y ∈ c₂))
          | none => false
        | none => false) = true) := by
      rw [findLit_eq_none hf z (by have := hz.1; omega)]; decide
    rw [he1] at hbad; dsimp only at hbad
    rw [he2] at hbad; dsimp only at hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hbad
    rcases two_clauses_eq_or_swap hpermd hzd1 hzd2 hrestd hperm hzc1 hzc2 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbad ⟨⟨hz.1, hz.2⟩, y, hy1, hy_ne, hy2⟩
    · exact hbad ⟨⟨hz.1, hz.2⟩, y, hy2, hy_ne, hy1⟩
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
    obtain ⟨⟨hz1, _⟩, hmatch⟩ := hpz
    obtain ⟨c₁, rest1, c₂, _, he1, he2, _, _, _, _⟩ := extract_two_clauses hz1
    rw [he1] at h hmatch; dsimp only at h hmatch
    rw [he2] at h hmatch; dsimp only at h hmatch
    simp only [List.any_eq_true, decide_eq_true_eq] at hmatch
    cases hfy : c₁.find? (fun y => decide (y ≠ z ∧ y ∈ c₂)) with
    | some _ => rw [hfy] at h; simp at h
    | none =>
      obtain ⟨y, hy1, hne, hy2⟩ := hmatch
      have := List.find?_eq_none.mp hfy y hy1
      simp [hne, hy2] at this

/-- **Lemma `br6` (B-Rule 6)**: If two clauses in an irreducible formula `F` (without B1, B2, B5)
both contain a `(2, 2)`-literal `z` and another literal `y ≠ z`, then branching with `(y = 1)`
followed by R-Rule 2 and `(y = 0)` is not inferior to the `(3, 2)`-branching. -/
theorem lemma_br6 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb5 : NoBRule5 F) {z y : Literal ℕ} {c₁ c₂ : Clause ℕ} {rest : CNF ℕ}
    (hz : IsIJLiteral F z 2 2) (hperm : F.Perm (c₁ :: c₂ :: rest)) (hzc1 : z ∈ c₁)
    (hzc2 : z ∈ c₂) (hy1 : y ∈ c₁) (hy_ne : y ≠ z) (hy2 : y ∈ c₂) (k : ℕ) :
    ∃ bs, bRule6Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [5, 1] ∧ NotInferior [5, 1] [3, 2] := by
  cases h : bRule6Step F k with
  | none => exact absurd hy2 (bRule6Step_none_spec h z hz c₁ c₂ rest hperm hzc1 hzc2 y hy1 hy_ne)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule6Step_sound hF hb1 hb2 hb5 h
    refine ⟨bs, rfl, hcb, hvb, ?_⟩
    rw [notInferior_iff, branchingRoot_five_one]


theorem isSingleton_iff (F : CNF ℕ) (z : Literal ℕ) :
    IsSingleton F z ↔ 0 < litOcc F z ∧ litOcc F z.negate = 1 ∧ [z.negate] ∈ F := Iff.rfl

theorem bRule3Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule3Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule3Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule4Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule4Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule4Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule5Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule5Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule5Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule6Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule6Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule6Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

end Papers.arxiv_1503_02920
