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

public import Papers.arxiv_1503_02920.BranchingHighA
import Mathlib.Tactic.Linarith

/-!
# Branching Rules B-12 to B-14 and Unified Branching Step

This module formalizes the final three branching rules of Section 4 of Jianer Chen and Chao Xu,
*Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm* (`arXiv:1503.02920`),
together with the unified executable branching step `branchStep` and the structural
characterization of irreducible formulas where none of B-Rules 1–14 apply:

* **B-Rule 12** (Lemma `br12`): eliminates configurations `(z y₁ C₁), (z y₂ C₂), (y₁ ȳ₂ C₃)` for
  an evened `(2, 2)`-literal `z`, yielding a `(3, 2)`-branching.
* **B-Rule 13** (Lemma `br13`): eliminates all remaining `(2, 2)`-literals via a 4-way split
  combining B-Rule 2 on `(z = 1, y₁ = 0)` and `(z = 0, y₂ = 0)` with 6-drop branches, achieving
  characteristic sum strictly below `1` at `ρ(3, 2)`.
* **B-Rule 14** (Lemma `br14`): eliminates all 3-clauses via a `(5, 4, 3)`-branching.
* **`branchStep`**: tries B-Rules 1–14 in order; when it returns `none` on an irreducible formula,
  every occurring variable is a `(3, 1)`- or `(4, 1)`-singleton (up to polarity) and every
  non-unit clause has length at least `4`.

## Main definitions

* `Papers.arxiv_1503_02920.NoBRule12`, `bRule12Step`: B-Rule 12.
* `Papers.arxiv_1503_02920.NoBRule13`, `bRule13Half`, `bRule13Step`: B-Rule 13.
* `Papers.arxiv_1503_02920.NoBRule14`, `bRule14Step`: B-Rule 14.
* `Papers.arxiv_1503_02920.branchStep`: unified executable branching step (B-Rules 1–14).

## Main results

* `Papers.arxiv_1503_02920.lemma_br12`, `lemma_br13`, `lemma_br14`: Lemmas `br12`–`br14`.
* `Papers.arxiv_1503_02920.branchStep_sound`, `branchStep_none_spec`: soundness and complete
  structural characterization of the unified branching step.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

private theorem ne_negate_hb (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_inj_hb {a b : Literal ℕ} (h : a.negate = b.negate) : a = b := by
  have := congrArg Std.Sat.Literal.negate h
  simpa [negate_negate] using this

private theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α}
    {r₁ r₂ : List β} (h₁ : List.Forall₂ R l₁ r₁) (h₂ : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

private theorem forall₂_shift4 {k k₁ : ℕ} {bs : List (CNF ℕ × ℕ)} {v : List ℕ}
    (hk : k₁ ≤ k - 4) (h : List.Forall₂ (fun b d => b.2 ≤ k₁ - d) bs v) :
    List.Forall₂ (fun b dd => b.2 ≤ k - dd) bs (v.map (· + 4)) := by
  induction h with
  | nil => exact .nil
  | cons hbd _ ih => exact .cons (by dsimp only; omega) ih

private theorem satByLits_perm {F G : CNF ℕ} (hp : F.Perm G) (ls : List (Literal ℕ)) :
    satByLits F ls = satByLits G ls :=
  hp.countP_eq _

private theorem orElse_some {α : Type} (a : α) (b : Option α) : (some a <|> b) = some a := rfl
private theorem orElse_none {α : Type} (b : Option α) : (none <|> b) = b := rfl

theorem noBRule1_assignLits {F : CNF ℕ} (hb1 : NoBRule1 F) (ls : List (Literal ℕ)) :
    NoBRule1 (assignLits F ls) := by
  refine ⟨fun x => ?_, fun w hw => ?_⟩
  · have h1 := litOcc_assignLits_le F ls (x, true)
    have h2 := litOcc_assignLits_le F ls (x, false)
    have h5 := hb1.1 x
    rw [varDeg_eq_add] at h5 ⊢; omega
  · have h1 := litOcc_assignLits_le F ls w
    have h2 := litOcc_assignLits_le F ls w.negate
    have h5 := hb1.1 w.1
    rw [varDeg_eq_litOcc_add_negate (z := w)] at h5
    have hw1 := hw.1; have hw2 := hw.2
    exact hb1.2 w ⟨by omega, by omega⟩

/-! ### B-Rule 12 (Lemma `br12`) -/

/-- No B-Rule 12 applies to `F`: for any `(2, 2)`-literal `z` with `z`-clauses `c₁, c₂`, there are
no `y₁ ∈ c₁ \ {z}` and `y₂ ∈ c₂ \ {z}` with a clause containing both `y₁` and `y₂.negate`. -/
@[expose] def NoBRule12 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsIJLiteral F z 2 2 →
    ∀ c₁ c₂ rest, F.Perm (c₁ :: c₂ :: rest) → z ∈ c₁ → z ∈ c₂ →
      ∀ y₁ ∈ c₁, y₁ ≠ z → ∀ y₂ ∈ c₂, y₂ ≠ z →
        ∀ c₃ ∈ F, y₁ ∈ c₃ → y₂.negate ∈ c₃ → False

/-- Executable B-Rule 12 step: finds a `(2, 2)`-literal `z` matching the B-Rule 12 pattern in
either orientation of its two `z`-clauses and branches on `z` with `reduceOnce` on `z = 1`. -/
@[expose] def bRule12Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z) &&
              F.any (fun c₃ =>
                decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))
        | none => false
      | none => false) with
  | none => none
  | some z => some [reduceOnce (assignLit F z) (k - 2), (assignLit F z.negate, k - 2)]

private theorem bRule12_not_irred_assignLit {F rest : CNF ℕ} {z y₁ y₂ : Literal ℕ}
    {c₁ c₂ c₃ : Clause ℕ}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb11 : NoBRule11 F) (hz : IsIJLiteral F z 2 2)
    (hperm : F.Perm (c₁ :: c₂ :: rest)) (hzc1 : z ∈ c₁) (hzc2 : z ∈ c₂)
    (hrest_z : litOcc rest z = 0)
    (hy1_c1 : y₁ ∈ c₁) (hy1_ne : y₁ ≠ z) (hy2_c2 : y₂ ∈ c₂) (hy2_ne : y₂ ≠ z)
    (hc3F : c₃ ∈ F) (hy1_c3 : y₁ ∈ c₃) (hy2n_c3 : y₂.negate ∈ c₃) :
    ¬ IsR1to6Irreducible (assignLit F z) := by
  intro hirred
  have hc1F : c₁ ∈ F := hperm.symm.subset List.mem_cons_self
  have hc2F : c₂ ∈ F := hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hev : IsEvened F z := evened_of_noBRule11 hF hb1 hb2 hb3 hb7 hb8 hb11 hz
  have hy1_22 : IsIJLiteral F y₁ 2 2 := hev.2.1 c₁ hc1F hzc1 y₁ hy1_c1 hy1_ne
  have hy2_22 : IsIJLiteral F y₂ 2 2 := hev.2.1 c₂ hc2F hzc2 y₂ hy2_c2 hy2_ne
  have hy1_deg4 : varDeg F y₁.1 = 4 := by
    rw [varDeg_eq_litOcc_add_negate (z := y₁), hy1_22.1, hy1_22.2]
  have hy2_deg4 : varDeg F y₂.1 = 4 := by
    rw [varDeg_eq_litOcc_add_negate (z := y₂), hy2_22.1, hy2_22.2]
  have hy1_not_c2 : y₁ ∉ c₂ := hb6 z hz c₁ c₂ rest hperm hzc1 hzc2 y₁ hy1_c1 hy1_ne
  have hy2n_not_c1 : y₂.negate ∉ c₁ := fun hm =>
    hb5 z hz c₁ c₂ rest hperm hzc1 hzc2 y₂.negate hm y₂ hy2_c2
      (fun e => hF.no_taut_pair hc2F hzc2 (by rw [← e, negate_negate]; exact hy2_c2))
      rfl hy2_deg4
  have hz_not_c3 : z ∉ c₃ := fun hzc3 => by
    have hcm := hperm.subset hc3F; simp only [List.mem_cons] at hcm
    rcases hcm with rfl | rfl | hr
    · exact hy2n_not_c1 hy2n_c3
    · exact hy1_not_c2 hy1_c3
    · exact (litOcc_eq_zero_iff rest z).mp hrest_z c₃ hr hzc3
  have hy1_ne_zn : y₁ ≠ z.negate := fun e => hF.no_taut_pair hc1F hzc1 (e ▸ hy1_c1)
  have hy2n_ne_zn : y₂.negate ≠ z.negate := fun e => hy2_ne (negate_inj_hb e)
  have hy1_ne_y2n : y₁ ≠ y₂.negate := fun e =>
    hb5 z hz c₁ c₂ rest hperm hzc1 hzc2 y₁ hy1_c1 y₂ hy2_c2 hy1_ne (by rw [e]; rfl) hy1_deg4
  set c₃' := c₃.filter (· ≠ z.negate)
  have hy1_c3' : y₁ ∈ c₃' := List.mem_filter.mpr ⟨hy1_c3, by simp [hy1_ne_zn]⟩
  have hy2n_c3' : y₂.negate ∈ c₃' := List.mem_filter.mpr ⟨hy2n_c3, by simp [hy2n_ne_zn]⟩
  have hc3'_in : c₃' ∈ assignLit F z :=
    mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hy1_c3', c₃, hc3F, hz_not_c3, rfl⟩
  have hassign_perm : (assignLit F z).Perm (assignLit rest z) := by
    have hp := perm_assignLit hperm z
    rw [assignLit_cons, assignLit_cons] at hp
    simpa [hzc1, hzc2] using hp
  have hy1_le1 : litOcc (assignLit F z) y₁ ≤ 1 := by
    rw [litOcc_perm hassign_perm]
    have h1 := litOcc_assignLit_le rest z y₁
    have h2 := litOcc_perm hperm y₁
    rw [litOcc_cons, litOcc_cons] at h2
    simp only [hy1_c1, hy1_not_c2, ↓reduceIte] at h2
    have := hy1_22.1; omega
  have hy1_pos : 0 < litOcc (assignLit F z) y₁ :=
    (litOcc_pos_iff _ _).mpr ⟨c₃', hc3'_in, hy1_c3'⟩
  have hy1_eq1 : litOcc (assignLit F z) y₁ = 1 := by omega
  have hy1n_pos : 0 < litOcc (assignLit F z) y₁.negate := hirred.no_pure hy1_pos
  have hy2_le1 : litOcc (assignLit F z) y₂ ≤ 1 := by
    rw [litOcc_perm hassign_perm]
    have h1 := litOcc_assignLit_le rest z y₂
    have h2 := litOcc_perm hperm y₂
    rw [litOcc_cons, litOcc_cons] at h2
    simp only [hy2_c2, ↓reduceIte] at h2
    have := hy2_22.1; split_ifs at h2 <;> omega
  have hr6 := hirred.noR6 y₁.negate hy1n_pos (by rw [negate_negate]; exact hy1_eq1)
    c₃' hc3'_in (by rw [negate_negate]; exact hy1_c3') y₂.negate hy2n_c3'
    (by rw [negate_negate]; exact hy1_ne_y2n.symm)
  rw [negate_negate] at hr6; omega

theorem bRule12Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb11 : NoBRule11 F) (h : bRule12Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule12Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z) &&
              F.any (fun c₃ =>
                decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))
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
    obtain ⟨y₁, hy1_c1, hy1_ne, y₂, hy2_c2, hy2_ne, c₃, hc3F, hdir⟩ := hmatch
    have hn : ¬ IsR1to6Irreducible (assignLit F z) := by
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact bRule12_not_irred_assignLit hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb11 ⟨hz1, hz2⟩
          hperm hzc1 hzc2 hrest_z hy1_c1 hy1_ne hy2_c2 hy2_ne hc3F h1 h2
      · exact bRule12_not_irred_assignLit hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb11 ⟨hz1, hz2⟩
          (hperm.trans (List.Perm.swap c₂ c₁ rest)) hzc2 hzc1 hrest_z
          hy2_c2 hy2_ne hy1_c1 hy1_ne hc3F h1 h2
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

theorem bRule12Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule12Step F k = none) : NoBRule12 F := by
  unfold bRule12Step at h
  cases hf : findLit F (fun z =>
      decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      match extractClause (fun c => decide (z ∈ c)) F with
      | some (c₁, rest1) =>
        match extractClause (fun c => decide (z ∈ c)) rest1 with
        | some (c₂, _) =>
          c₁.any (fun y₁ => decide (y₁ ≠ z) &&
            c₂.any (fun y₂ => decide (y₂ ≠ z) &&
              F.any (fun c₃ =>
                decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))
        | none => false
      | none => false) with
  | some _ => rw [hf] at h; cases h
  | none =>
    intro z hz c₁ c₂ rest hperm hzc1 hzc2 y₁ hy1 hy1_ne y₂ hy2 hy2_ne c₃ hc3 hy1_3 hy2n_3
    obtain ⟨d₁, rest1, d₂, restd, he1, he2, hzd1, hzd2, hpermd, hrestd⟩ :=
      extract_two_clauses hz.1
    have hbad : ¬ ((decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
        match extractClause (fun c => decide (z ∈ c)) F with
        | some (c₁, rest1) =>
          match extractClause (fun c => decide (z ∈ c)) rest1 with
          | some (c₂, _) =>
            c₁.any (fun y₁ => decide (y₁ ≠ z) &&
              c₂.any (fun y₂ => decide (y₂ ≠ z) &&
                F.any (fun c₃ =>
                  decide ((y₁ ∈ c₃ ∧ y₂.negate ∈ c₃) ∨ (y₂ ∈ c₃ ∧ y₁.negate ∈ c₃)))))
          | none => false
        | none => false) = true) := by
      rw [findLit_eq_none hf z (by have := hz.1; omega)]; decide
    rw [he1] at hbad; dsimp only at hbad
    rw [he2] at hbad; dsimp only at hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hbad
    rcases two_clauses_eq_or_swap hpermd hzd1 hzd2 hrestd hperm hzc1 hzc2 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbad ⟨⟨hz.1, hz.2⟩, y₁, hy1, hy1_ne, y₂, hy2, hy2_ne, c₃, hc3, Or.inl ⟨hy1_3, hy2n_3⟩⟩
    · exact hbad ⟨⟨hz.1, hz.2⟩, y₂, hy2, hy2_ne, y₁, hy1, hy1_ne, c₃, hc3, Or.inr ⟨hy1_3, hy2n_3⟩⟩

/-- **Lemma `br12` (B-Rule 12)**: If an irreducible formula `F` without B-Rules 1–8 and 11 has a
`(2, 2)`-literal `z` with `z`-clauses `(z y₁ C₁), (z y₂ C₂)` and a clause `(y₁ ȳ₂ C₃)`, then
branching on `z` with R-Rule 6 on `z = 1` is not inferior to `(3, 2)`. -/
theorem lemma_br12 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F)
    (hb8 : NoBRule8 F) (hb11 : NoBRule11 F) {z y₁ y₂ : Literal ℕ} {c₁ c₂ c₃ : Clause ℕ}
    {rest : CNF ℕ} (hz : IsIJLiteral F z 2 2) (hperm : F.Perm (c₁ :: c₂ :: rest))
    (hzc1 : z ∈ c₁) (hzc2 : z ∈ c₂) (hy1 : y₁ ∈ c₁) (hy1_ne : y₁ ≠ z)
    (hy2 : y₂ ∈ c₂) (hy2_ne : y₂ ≠ z) (hc3 : c₃ ∈ F) (hy1_3 : y₁ ∈ c₃) (hy2n_3 : y₂.negate ∈ c₃)
    (k : ℕ) :
    ∃ bs, bRule12Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule12Step F k with
  | none =>
    exact absurd hy2n_3 (bRule12Step_none_spec h z hz c₁ c₂ rest hperm hzc1 hzc2
      y₁ hy1 hy1_ne y₂ hy2 hy2_ne c₃ hc3 hy1_3)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule12Step_sound hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb11 h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-! ### B-Rule 13 (Lemma `br13`) and elimination of all `(2, 2)`-literals -/

/-- No B-Rule 13 applies to `F`: there are no `(2, 2)`-literals in `F`. -/
@[expose] def NoBRule13 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, ¬ IsIJLiteral F z 2 2

/-- One half (`z = 1`) of executable B-Rule 13: extracts the two `z`-clauses `c₁, c₁'`, picks
`y₁ ∈ c₁ \ {z}`, extracts the other `y₁`-clause `d`, and returns the branches for
`(B1)` `z = 1, y₁ = 0` (followed by R1–R6 or B-Rule 2) and `(B2)` `z = 1, y₁ = 1, D₁ = 0`. -/
@[expose] def bRule13Half (F : CNF ℕ) (k : ℕ) (z : Literal ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match extractClause (fun c => decide (z ∈ c)) F with
  | some (c₁, rest1) =>
    match extractClause (fun c => decide (z ∈ c)) rest1 with
    | some (_, rest_z) =>
      let y₁ := (c₁.filter (· ≠ z)).headD z
      match extractClause (fun c => decide (y₁ ∈ c)) rest_z with
      | some (d, _) =>
        let F₁ := assignLits F [z, y₁.negate]
        let k₁ := k - satByLits F [z, y₁.negate]
        let bs1 : List (CNF ℕ × ℕ) :=
          if k₁ = 0 then [(F₁, 0)]
          else match reduceR1to6Step F₁ k₁ with
            | some p => [p]
            | none =>
              match bRule2Step F₁ k₁ with
              | some bs => bs
              | none => [(F₁, k₁)]
        let lits2 := z :: y₁ :: (d.filter (· ≠ y₁)).map Std.Sat.Literal.negate
        some (bs1 ++ [(assignLits F lits2, k - satByLits F lits2)])
      | none => none
    | none => none
  | none => none

/-- Executable B-Rule 13 step: finds any `(2, 2)`-literal `z` and combines `bRule13Half` for `z`
and `z.negate`. -/
@[expose] def bRule13Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 2)) with
  | none => none
  | some z =>
    match bRule13Half F k z, bRule13Half F k z.negate with
    | some bs1, some bs2 => some (bs1 ++ bs2)
    | _, _ => none

/-- Helper: given `F.Perm (c₁ :: c₂ :: c₃ :: rest)` and two distinct `(2, 2)`-literals `u, v` whose
negations do not appear in `c₁, c₂, c₃`, if B-Rule 6 does not apply then at least 3 clauses in
`rest` contain `u.negate` or `v.negate`. -/
private theorem union_twoTwo_neg_ge_three_perm3 {F rest : CNF ℕ} {c₁ c₂ c₃ : Clause ℕ}
    {u v : Literal ℕ} (hb6 : NoBRule6 F) (hperm : F.Perm (c₁ :: c₂ :: c₃ :: rest))
    (hu : IsIJLiteral F u 2 2) (hv : IsIJLiteral F v 2 2) (huv : u ≠ v)
    (hu1 : u.negate ∉ c₁) (hu2 : u.negate ∉ c₂) (hu3 : u.negate ∉ c₃)
    (hv1 : v.negate ∉ c₁) (hv2 : v.negate ∉ c₂) (hv3 : v.negate ∉ c₃) :
    3 ≤ (rest.filter (fun d => decide (u.negate ∈ d ∨ v.negate ∈ d))).length := by
  have hur : litOcc rest u.negate = 2 := by
    have := litOcc_perm hperm u.negate; rw [litOcc_cons, litOcc_cons, litOcc_cons] at this
    simp only [hu1, hu2, hu3, ↓reduceIte] at this; have := hu.2; omega
  have hvr : litOcc rest v.negate = 2 := by
    have := litOcc_perm hperm v.negate; rw [litOcc_cons, litOcc_cons, litOcc_cons] at this
    simp only [hv1, hv2, hv3, ↓reduceIte] at this; have := hv.2; omega
  obtain ⟨e₁, _, e₂, rest_u, _, _, hue1, hue2, hpu, hru⟩ := extract_two_clauses hur
  have hperm_u : F.Perm (e₁ :: e₂ :: (c₁ :: c₂ :: c₃ :: rest_u)) := by
    have h1 : (c₁ :: c₂ :: c₃ :: rest).Perm (c₁ :: c₂ :: c₃ :: e₁ :: e₂ :: rest_u) :=
      ((hpu.cons c₃).cons c₂).cons c₁
    have h2 : (c₁ :: c₂ :: c₃ :: e₁ :: e₂ :: rest_u).Perm
        (e₁ :: e₂ :: c₁ :: c₂ :: c₃ :: rest_u) := by
      have s1 := List.perm_middle (l₁ := [c₁, c₂, c₃]) (l₂ := e₂ :: rest_u) (a := e₁)
      have s2 := List.perm_middle (l₁ := [c₁, c₂, c₃]) (l₂ := rest_u) (a := e₂)
      exact s1.trans (s2.cons e₁)
    exact hperm.trans (h1.trans h2)
  have hun : IsIJLiteral F u.negate 2 2 := ⟨hu.2, by rw [negate_negate]; exact hu.1⟩
  have hnot_both : ¬ (v.negate ∈ e₁ ∧ v.negate ∈ e₂) := fun ⟨h1, h2⟩ =>
    hb6 u.negate hun e₁ e₂ (c₁ :: c₂ :: c₃ :: rest_u) hperm_u hue1 hue2 v.negate h1
      (fun e => huv (negate_inj_hb e).symm) h2
  have hru_v_pos : 1 ≤ litOcc rest_u v.negate := by
    have := litOcc_perm hpu v.negate; rw [litOcc_cons, litOcc_cons] at this
    by_cases h1 : v.negate ∈ e₁ <;> by_cases h2 : v.negate ∈ e₂
    · exact absurd ⟨h1, h2⟩ hnot_both
    · simp only [h1, h2, ↓reduceIte] at this; omega
    · simp only [h1, h2, ↓reduceIte] at this; omega
    · simp only [h1, h2, ↓reduceIte] at this; omega
  have hfl : (rest.filter (fun d => decide (u.negate ∈ d ∨ v.negate ∈ d))).length =
      ((e₁ :: e₂ :: rest_u).filter (fun d => decide (u.negate ∈ d ∨ v.negate ∈ d))).length :=
    (hpu.filter _).length_eq
  rw [hfl, List.filter_cons, List.filter_cons]
  simp only [hue1, hue2, true_or, decide_true, ↓reduceIte, List.length_cons]
  have hle : litOcc rest_u v.negate ≤
      (rest_u.filter (fun d => decide (u.negate ∈ d ∨ v.negate ∈ d))).length := by
    rw [← List.countP_eq_length_filter]
    rw [litOcc_eq_countP]
    apply List.countP_mono_left
    intro d _ h; simp only [decide_eq_true_eq] at h ⊢; exact Or.inr h
  omega

/-- Half-step soundness for B-Rule 13: for any `(2, 2)`-literal `z` in an irreducible formula
without B-Rules 1–12, `bRule13Half F k z` succeeds and produces `bs` with a sub-vector `v`
such that `charSum v (ρ(3, 2)) ≤ charSum [6, 1] (ρ(3, 2))` covering all `z = 1` assignments. -/
theorem bRule13Half_sound {F : CNF ℕ} {k : ℕ} {z : Literal ℕ}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb10 : NoBRule10 F) (hb11 : NoBRule11 F) (hb12 : NoBRule12 F)
    (hz : IsIJLiteral F z 2 2) :
    ∃ bs v,
      bRule13Half F k z = some bs ∧
      ChildrenBounded F bs ∧
      ValidBranchVec v ∧
      (v = [1] ∨ v = [6, 1] ∨ v = [4, 2] ∨ v = [3, 3] ∨ v = [5, 6, 3]) ∧
      charSum v (branchingRoot [3, 2]) ≤ charSum [6, 1] (branchingRoot [3, 2]) ∧
      ((∃ σ, Literal.eval σ z = true ∧ k ≤ satCount σ F) →
        ∃ b ∈ bs, YesInstance b.1 b.2) ∧
      ((∃ b ∈ bs, YesInstance b.1 b.2) → YesInstance F k) ∧
      List.Forall₂ (fun b d => b.2 ≤ k - d) bs ((v.map (· + 4)) ++ [6]) := by
  have hev_z : IsEvened F z := evened_of_noBRule11 hF hb1 hb2 hb3 hb7 hb8 hb11 hz
  obtain ⟨c₁, rest1, c₁', rest_z, he1, he2, hzc1, hzc1', hperm_z, hrest_z⟩ :=
    extract_two_clauses hz.1
  have hc1F : c₁ ∈ F := hperm_z.symm.subset List.mem_cons_self
  have hc1'F : c₁' ∈ F := hperm_z.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc1_ge3 : 3 ≤ c₁.length := by
    have h2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hz hc1F hzc1
    have hne2 := hb10 c₁ hc1F; omega
  have hpc1 : c₁.Perm (z :: c₁.filter (· ≠ z)) := clause_perm_cons_filter (hF.wf c₁ hc1F).1 hzc1
  have hc1f_ge2 : 2 ≤ (c₁.filter (· ≠ z)).length := by
    have hl := hpc1.length_eq; rw [List.length_cons] at hl; omega
  rcases hf1 : c₁.filter (· ≠ z) with _ | ⟨y₁, _ | ⟨z₁, rest_c1⟩⟩
  · rw [hf1] at hc1f_ge2; simp at hc1f_ge2
  · rw [hf1] at hc1f_ge2; simp at hc1f_ge2
  have hy1_def : (c₁.filter (· ≠ z)).headD z = y₁ := by rw [hf1]; rfl
  have hy1_in_f : y₁ ∈ c₁.filter (· ≠ z) := by rw [hf1]; exact List.mem_cons_self
  have hz1_in_f : z₁ ∈ c₁.filter (· ≠ z) := by
    rw [hf1]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hy1_c1 : y₁ ∈ c₁ := List.mem_of_mem_filter hy1_in_f
  have hz1_c1 : z₁ ∈ c₁ := List.mem_of_mem_filter hz1_in_f
  have hy1_ne_z : y₁ ≠ z := by simpa using (List.mem_filter.mp hy1_in_f).2
  have hz1_ne_z : z₁ ≠ z := by simpa using (List.mem_filter.mp hz1_in_f).2
  have hy1_ne_z1 : y₁ ≠ z₁ := by
    have hnd : (c₁.filter (· ≠ z)).Nodup := (hF.wf c₁ hc1F).1.filter _
    rw [hf1, List.nodup_cons] at hnd
    exact fun e => hnd.1 (e ▸ List.mem_cons_self)
  have hy1_22 : IsIJLiteral F y₁ 2 2 := hev_z.2.1 c₁ hc1F hzc1 y₁ hy1_c1 hy1_ne_z
  have hz1_22 : IsIJLiteral F z₁ 2 2 := hev_z.2.1 c₁ hc1F hzc1 z₁ hz1_c1 hz1_ne_z
  have hev_y1 : IsEvened F y₁ := evened_of_noBRule11 hF hb1 hb2 hb3 hb7 hb8 hb11 hy1_22
  have hy1_deg4 : varDeg F y₁.1 = 4 := by
    rw [varDeg_eq_litOcc_add_negate (z := y₁), hy1_22.1, hy1_22.2]
  have hz1_deg4 : varDeg F z₁.1 = 4 := by
    rw [varDeg_eq_litOcc_add_negate (z := z₁), hz1_22.1, hz1_22.2]
  have hz_deg4 : varDeg F z.1 = 4 := by
    rw [varDeg_eq_litOcc_add_negate (z := z), hz.1, hz.2]
  have hy1_not_c1' : y₁ ∉ c₁' := hb6 z hz c₁ c₁' rest_z hperm_z hzc1 hzc1' y₁ hy1_c1 hy1_ne_z
  have hy1n_not_c1 : y₁.negate ∉ c₁ := hF.no_taut_pair hc1F hy1_c1
  have hy1n_not_c1' : y₁.negate ∉ c₁' := fun hm =>
    hb5 z hz c₁ c₁' rest_z hperm_z hzc1 hzc1' y₁ hy1_c1 y₁.negate hm hy1_ne_z rfl hy1_deg4
  -- Extract the unique other y₁-clause d from rest_z
  have hrest_z_y1 : litOcc rest_z y₁ = 1 := by
    have := litOcc_perm hperm_z y₁; rw [litOcc_cons, litOcc_cons] at this
    simp only [hy1_c1, hy1_not_c1', ↓reduceIte] at this; have := hy1_22.1; omega
  have hex_d : ∃ d rest_zd,
      extractClause (fun c => decide (y₁ ∈ c)) rest_z = some (d, rest_zd) := by
    cases hd : extractClause (fun c => decide (y₁ ∈ c)) rest_z with
    | some p => exact ⟨p.1, p.2, rfl⟩
    | none =>
      obtain ⟨c, hc, hyc⟩ := (litOcc_pos_iff rest_z y₁).mp (by omega)
      have := (extractClause_eq_none_iff.mp hd) c hc
      rw [decide_eq_true hyc] at this; cases this
  obtain ⟨d, rest_zd, hed⟩ := hex_d
  obtain ⟨hd_pred, hperm_d⟩ := extractClause_eq_some_iff hed
  have hy1_d : y₁ ∈ d := decide_eq_true_eq.mp hd_pred
  have hperm3 : F.Perm (c₁ :: c₁' :: d :: rest_zd) :=
    hperm_z.trans ((hperm_d.cons c₁').cons c₁)
  have hdF : d ∈ F := hperm3.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self))
  have hrest_zd_z : litOcc rest_zd z = 0 := by
    have := litOcc_perm hperm_d z; rw [litOcc_cons] at this; split_ifs at this <;> omega
  have hrest_zd_y1 : litOcc rest_zd y₁ = 0 := by
    have := litOcc_perm hperm_d y₁; rw [litOcc_cons] at this
    simp only [hy1_d, ↓reduceIte] at this; omega
  have hperm_y1 : F.Perm (c₁ :: d :: (c₁' :: rest_zd)) :=
    hperm3.trans ((List.Perm.swap d c₁' rest_zd).cons c₁)
  -- Observation 3: z, z.negate ∉ d
  have hz_not_d : z ∉ d := fun hzd => by
    have := litOcc_perm hperm_d z; rw [litOcc_cons] at this
    simp only [hzd, ↓reduceIte] at this; omega
  have hzn_not_d : z.negate ∉ d := fun hznd =>
    hb5 y₁ hy1_22 c₁ d (c₁' :: rest_zd) hperm_y1 hy1_c1 hy1_d z hzc1 z.negate hznd
      hy1_ne_z.symm rfl hz_deg4
  -- Consistency and drop ≥ 4 for [z, y₁.negate]
  have hy1_ne_zn : y₁ ≠ z.negate := fun e => hF.no_taut_pair hc1F hzc1 (e ▸ hy1_c1)
  have hcons1 : ConsistentLits [z, y₁.negate] := by
    intro l hl hln
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
    rcases hl with rfl | rfl <;> rcases hln with e | e
    · exact (ne_negate_hb _).symm e
    · exact hy1_ne_z (negate_inj_hb e).symm
    · rw [negate_negate] at e; exact hy1_ne_z e
    · exact (ne_negate_hb _).symm e
  have hsat1_ge4 : 4 ≤ satByLits F [z, y₁.negate] := by
    have hperm_sat := satByLits_perm hperm_z [z, y₁.negate]
    have hrz_yn : litOcc rest_z y₁.negate = 2 := by
      have := litOcc_perm hperm_z y₁.negate; rw [litOcc_cons, litOcc_cons] at this
      simp only [hy1n_not_c1, hy1n_not_c1', ↓reduceIte] at this; have := hy1_22.2; omega
    have hle_r : litOcc rest_z y₁.negate ≤ satByLits rest_z [z, y₁.negate] := by
      rw [litOcc_eq_countP, satByLits_eq_countP]
      apply List.countP_mono_left
      intro c _ hc; simp only [decide_eq_true_eq] at hc
      exact List.any_eq_true.mpr
        ⟨y₁.negate, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hc⟩
    rw [hperm_sat]
    simp only [satByLits_eq_countP, List.countP_cons, List.any_cons, List.any_nil, Bool.or_false,
      hzc1, hzc1', decide_true, Bool.true_or, ↓reduceIte] at hle_r ⊢
    omega
  set F₁ := assignLits F [z, y₁.negate]
  set D₁ := d.filter (· ≠ y₁)
  set lits2 := z :: y₁ :: D₁.map Std.Sat.Literal.negate
  -- Consistency and drop ≥ 6 for lits2
  have hD1_not_z : ∀ w ∈ D₁, w ≠ z ∧ w ≠ z.negate ∧ w ≠ y₁ ∧ w ≠ y₁.negate := fun w hw =>
    ⟨fun e => hz_not_d (e ▸ List.mem_of_mem_filter hw),
     fun e => hzn_not_d (e ▸ List.mem_of_mem_filter hw),
     by simpa using (List.mem_filter.mp hw).2,
     fun e => hF.no_taut_pair hdF hy1_d (e ▸ List.mem_of_mem_filter hw)⟩
  have hcons2 : ConsistentLits lits2 := by
    intro l hl hln
    simp only [lits2, List.mem_cons, List.mem_map] at hl hln
    rcases hl with rfl | rfl | ⟨w₁, hw₁, rfl⟩
    · rcases hln with e | e | ⟨w₂, hw₂, he⟩
      · exact (ne_negate_hb _).symm e
      · exact hy1_ne_zn e.symm
      · exact (hD1_not_z w₂ hw₂).1 (negate_inj_hb he)
    · rcases hln with e | e | ⟨w₂, hw₂, he⟩
      · exact hy1_ne_zn (by rw [← negate_negate l, e])
      · exact (ne_negate_hb _).symm e
      · exact (hD1_not_z w₂ hw₂).2.2.1 (negate_inj_hb he)
    · rcases hln with e | e | ⟨w₂, hw₂, he⟩
      · rw [negate_negate] at e; exact (hD1_not_z w₁ hw₁).1 e
      · rw [negate_negate] at e; exact (hD1_not_z w₁ hw₁).2.2.1 e
      · rw [negate_negate] at he
        exact hF.no_taut_pair hdF (List.mem_of_mem_filter hw₂)
          (he ▸ List.mem_of_mem_filter hw₁)
  have hsat2_ge6 : 6 ≤ satByLits F lits2 := by
    have hd_ge3 : 3 ≤ d.length := by
      have h2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hy1_22 hdF hy1_d
      have hne2 := hb10 d hdF; omega
    have hpd : d.Perm (y₁ :: D₁) := clause_perm_cons_filter (hF.wf d hdF).1 hy1_d
    have hD1_ge2 : 2 ≤ D₁.length := by
      have hl := hpd.length_eq; rw [List.length_cons] at hl; omega
    rcases hD1_eq : D₁ with _ | ⟨w₁, _ | ⟨w₂, _⟩⟩
    · rw [hD1_eq] at hD1_ge2; simp at hD1_ge2
    · rw [hD1_eq] at hD1_ge2; simp at hD1_ge2
    have hw1_D : w₁ ∈ D₁ := by rw [hD1_eq]; exact List.mem_cons_self
    have hw2_D : w₂ ∈ D₁ := by rw [hD1_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hw1_ne_w2 : w₁ ≠ w₂ := by
      have hnd : D₁.Nodup := (hF.wf d hdF).1.filter _
      rw [hD1_eq, List.nodup_cons] at hnd
      exact fun e => hnd.1 (e ▸ List.mem_cons_self)
    -- Observations 1–3 for w ∈ {w₁, w₂}: w is (2, 2) and w.negate ∉ c₁, c₁', d
    have hobs : ∀ w ∈ D₁, IsIJLiteral F w 2 2 ∧ w.negate ∉ c₁ ∧ w.negate ∉ c₁' ∧ w.negate ∉ d := by
      intro w hw
      have hw_d : w ∈ d := List.mem_of_mem_filter hw
      have hw_ne_y1 : w ≠ y₁ := (hD1_not_z w hw).2.2.1
      have hw22 : IsIJLiteral F w 2 2 := hev_y1.2.1 d hdF hy1_d w hw_d hw_ne_y1
      have hw_deg4 : varDeg F w.1 = 4 := by
        rw [varDeg_eq_litOcc_add_negate (z := w), hw22.1, hw22.2]
      refine ⟨hw22, ?_, ?_, hF.no_taut_pair hdF hw_d⟩
      · intro hmc1
        exact hb5 y₁ hy1_22 c₁ d (c₁' :: rest_zd) hperm_y1 hy1_c1 hy1_d
          w.negate hmc1 w hw_d (fun e => (hD1_not_z w hw).2.2.2 (by rw [← e, negate_negate]))
          rfl hw_deg4
      · intro hmc1'
        exact hb12 z hz c₁ c₁' rest_z hperm_z hzc1 hzc1' y₁ hy1_c1 hy1_ne_z w.negate hmc1'
          (fun e => (hD1_not_z w hw).2.1 (by rw [← e, negate_negate]))
          d hdF hy1_d (by rw [negate_negate]; exact hw_d)
    obtain ⟨hw1_22, hw1_c1, hw1_c1', hw1_d⟩ := hobs w₁ hw1_D
    obtain ⟨hw2_22, hw2_c1, hw2_c1', hw2_d⟩ := hobs w₂ hw2_D
    have h3rest := union_twoTwo_neg_ge_three_perm3 hb6 hperm3 hw1_22 hw2_22 hw1_ne_w2
      hw1_c1 hw1_c1' hw1_d hw2_c1 hw2_c1' hw2_d
    have hle_rest : (rest_zd.filter (fun c => decide (w₁.negate ∈ c ∨ w₂.negate ∈ c))).length ≤
        satByLits rest_zd lits2 := by
      rw [← List.countP_eq_length_filter]
      rw [satByLits_eq_countP]
      apply List.countP_mono_left
      intro c _ hc; simp only [decide_eq_true_eq] at hc
      rcases hc with h1 | h2
      · exact List.any_eq_true.mpr ⟨w₁.negate,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w₁, hw1_D, rfl⟩)),
          decide_eq_true h1⟩
      · exact List.any_eq_true.mpr ⟨w₂.negate,
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w₂, hw2_D, rfl⟩)),
          decide_eq_true h2⟩
    have hc1_s : lits2.any (fun l => decide (l ∈ c₁)) = true :=
      List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hzc1⟩
    have hc1'_s : lits2.any (fun l => decide (l ∈ c₁')) = true :=
      List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hzc1'⟩
    have hd_s : lits2.any (fun l => decide (l ∈ d)) = true :=
      List.any_eq_true.mpr ⟨y₁, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true hy1_d⟩
    rw [satByLits_perm hperm3]
    simp only [satByLits_eq_countP, List.countP_cons, hc1_s, hc1'_s, hd_s, ↓reduceIte] at hle_rest ⊢
    omega
  -- Construct bs1 and its vector v₁ with charSum v₁ ≤ charSum [6, 1]
  set k₁ := k - satByLits F [z, y₁.negate]
  have hk1_le : k₁ ≤ k - 4 := by omega
  have hF1_wf : WellFormedCNF F₁ := wellFormedCNF_assignLits hF.wf [z, y₁.negate]
  have hF1_len : F₁.length ≤ F.length := length_assignLits_le F [z, y₁.negate]
  have hF1_vars : ∀ v ∈ F₁.vars, v ∈ F.vars := fun _ hv => mem_vars_assignLits_subset hv
  have hbs1_spec :
      ∃ bs1 v₁,
        (if k₁ = 0 then [(F₁, 0)]
         else match reduceR1to6Step F₁ k₁ with
           | some p => [p]
           | none => match bRule2Step F₁ k₁ with
             | some bs => bs
             | none => [(F₁, k₁)]) = bs1 ∧
        ChildrenBounded F bs1 ∧
        ValidBranchVec v₁ ∧
        (v₁ = [1] ∨ v₁ = [6, 1] ∨ v₁ = [4, 2] ∨ v₁ = [3, 3] ∨ v₁ = [5, 6, 3]) ∧
        charSum v₁ (branchingRoot [3, 2]) ≤ charSum [6, 1] (branchingRoot [3, 2]) ∧
        (YesInstance F₁ k₁ ↔ ∃ b ∈ bs1, YesInstance b.1 b.2) ∧
        List.Forall₂ (fun b dd => b.2 ≤ k - dd) bs1 (v₁.map (· + 4)) := by
    by_cases hk0 : k₁ = 0
    · refine ⟨[(F₁, 0)], [1], by simp [hk0], ?_, ⟨by simp, by simp⟩, Or.inl rfl,
        charSum_le_six_one_at_three_two (Or.inl rfl), ?_,
        .cons (by dsimp only; omega) .nil⟩
      · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
        exact ⟨hF1_wf, hF1_len, hF1_vars⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, hk0]
    · simp only [hk0, ↓reduceIte]
      cases hred : reduceR1to6Step F₁ k₁ with
      | some p =>
        dsimp only
        rcases p with ⟨F', k'⟩
        obtain ⟨hwf', hiff', hlt', hlen', hsub'⟩ := reduceR1to6Step_sound hF1_wf hred
        refine ⟨[(F', k')], [1], rfl, ?_, ⟨by simp, by simp⟩, Or.inl rfl,
          charSum_le_six_one_at_three_two (Or.inl rfl), ?_,
          .cons (by dsimp only; omega) .nil⟩
        · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
          exact ⟨hwf', hlen'.trans hF1_len, fun v hv => hF1_vars v (hsub' v hv)⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]; exact hiff'
      | none =>
        dsimp only
        have hF1_irred : IsR1to6Irreducible F₁ :=
          (reduceR1to6Step_none_spec hF1_wf (by omega) hred).1
        have hF1_nb1 : NoBRule1 F₁ := noBRule1_assignLits hb1 [z, y₁.negate]
        -- Show varDeg F₁ z₁.1 = 3!
        have hz1_deg3 : varDeg F₁ z₁.1 = 3 := by
          -- Upper bound ≤ 3: c₁ (containing z and z₁) is deleted by assignLit F z
          have hle3 : varDeg F₁ z₁.1 ≤ 3 := by
            have h1 : litOcc F₁ z₁ ≤ litOcc (assignLit F z) z₁ :=
              litOcc_assignLit_le (assignLit F z) y₁.negate z₁
            have h2 : litOcc F₁ z₁.negate ≤ litOcc F z₁.negate :=
              litOcc_assignLits_le F [z, y₁.negate] z₁.negate
            have hpa : (assignLit F z).Perm (assignLit rest_z z) := by
              have hp := perm_assignLit hperm_z z
              rw [assignLit_cons, assignLit_cons] at hp; simpa [hzc1, hzc1'] using hp
            have h3 : litOcc (assignLit F z) z₁ ≤ litOcc rest_z z₁ := by
              rw [litOcc_perm hpa]; exact litOcc_assignLit_le rest_z z z₁
            have h4 := litOcc_perm hperm_z z₁; rw [litOcc_cons, litOcc_cons] at h4
            simp only [hz1_c1, ↓reduceIte] at h4
            rw [varDeg_eq_litOcc_add_negate (z := z₁)]
            have := hz1_22.1; have := hz1_22.2; split_ifs at h4 <;> omega
          -- Lower bound > 0: one of the two z₁.negate-clauses contains neither z nor y₁.negate!
          have hpos : 0 < varDeg F₁ z₁.1 := by
            obtain ⟨a, _, b, rest_z1n, _, _, hz1a, hz1b, hpz1, _⟩ := extract_two_clauses hz1_22.2
            have haF : a ∈ F := hpz1.symm.subset List.mem_cons_self
            have hbF : b ∈ F := hpz1.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
            have hz1n_not_c1 : z₁.negate ∉ c₁ := hF.no_taut_pair hc1F hz1_c1
            have hz1n_not_c1' : z₁.negate ∉ c₁' := fun hm =>
              hb5 z hz c₁ c₁' rest_z hperm_z hzc1 hzc1' z₁ hz1_c1 z₁.negate hm
                hz1_ne_z rfl hz1_deg4
            have hz_not_ab : ∀ e ∈ F, z₁.negate ∈ e → z ∉ e := fun e he hz1e hze => by
              have hcm := hperm_z.subset he; simp only [List.mem_cons] at hcm
              rcases hcm with rfl | rfl | hr
              · exact hz1n_not_c1 hz1e
              · exact hz1n_not_c1' hz1e
              · exact (litOcc_eq_zero_iff rest_z z).mp hrest_z e hr hze
            have hz1n_22 : IsIJLiteral F z₁.negate 2 2 :=
              ⟨hz1_22.2, by rw [negate_negate]; exact hz1_22.1⟩
            have hnot_both : ¬ (y₁.negate ∈ a ∧ y₁.negate ∈ b) := fun ⟨h1, h2⟩ =>
              hb6 z₁.negate hz1n_22 a b rest_z1n hpz1 hz1a hz1b y₁.negate h1
                (fun e => hy1_ne_z1 (negate_inj_hb e)) h2
            have hex_e : ∃ e ∈ F, z₁.negate ∈ e ∧ z ∉ e ∧ y₁.negate ∉ e := by
              by_cases h1 : y₁.negate ∈ a
              · exact ⟨b, hbF, hz1b, hz_not_ab b hbF hz1b, fun h2 => hnot_both ⟨h1, h2⟩⟩
              · exact ⟨a, haF, hz1a, hz_not_ab a haF hz1a, h1⟩
            obtain ⟨e, heF, hz1e, hze, hy1ne⟩ := hex_e
            have hz1n_ne_zn : z₁.negate ≠ z.negate := fun e => hz1_ne_z (negate_inj_hb e)
            have hz1n_ne_y1 : z₁.negate ≠ y₁ := fun e => hF.no_taut_pair hc1F hz1_c1 (e ▸ hy1_c1)
            set e1 := e.filter (· ≠ z.negate)
            have hz1_e1 : z₁.negate ∈ e1 := List.mem_filter.mpr ⟨hz1e, by simp [hz1n_ne_zn]⟩
            have he1_in : e1 ∈ assignLit F z :=
              mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hz1_e1, e, heF, hze, rfl⟩
            have hy1n_not_e1 : y₁.negate ∉ e1 := fun hm => hy1ne (List.mem_of_mem_filter hm)
            set e2 := e1.filter (· ≠ y₁)
            have hz1_e2 : z₁.negate ∈ e2 := List.mem_filter.mpr ⟨hz1_e1, by simp [hz1n_ne_y1]⟩
            have he2_in : e2 ∈ F₁ :=
              mem_assignLit_iff.mpr ⟨List.ne_nil_of_mem hz1_e2, e1, he1_in, hy1n_not_e1,
                by simp [e2, negate_negate]⟩
            have hocc_pos : 0 < litOcc F₁ z₁.negate :=
              (litOcc_pos_iff F₁ z₁.negate).mpr ⟨e2, he2_in, hz1_e2⟩
            rw [varDeg_eq_litOcc_add_negate (z := z₁)]; omega
          have hge3 := hF1_irred.deg_ge_three hpos
          omega
        cases hb2s : bRule2Step F₁ k₁ with
        | none =>
          exfalso; exact bRule2Step_none_spec hF1_irred hb2s z₁.1 hz1_deg3
        | some bs2 =>
          dsimp only
          obtain ⟨hcb2, v₁, hv1_fam, hvb2, _, _, hcs2⟩ := bRule2Step_sound hF1_irred hF1_nb1 hb2s
          refine ⟨bs2, v₁, rfl, fun b hb => ?_, hvb2.1, hv1_fam, hcs2, hvb2.2.1,
            forall₂_shift4 hk1_le hvb2.2.2⟩
          obtain ⟨hwfb, hlenb, hvarsb⟩ := hcb2 b hb
          exact ⟨hwfb, hlenb.trans hF1_len, fun v hv => hF1_vars v (hvarsb v hv)⟩
  obtain ⟨bs1, v₁, hbs1_eq, hcb1, hv1_valid, hv1_fam, hv1_cs, hbs1_iff, hbs1_drop⟩ := hbs1_spec
  set b2 : CNF ℕ × ℕ := (assignLits F lits2, k - satByLits F lits2)
  refine ⟨bs1 ++ [b2], v₁, ?_, ?_, hv1_valid, hv1_fam, hv1_cs, ?_, ?_, ?_⟩
  · unfold bRule13Half
    rw [he1]; dsimp only; rw [he2]; dsimp only
    rw [hy1_def, hed]; dsimp only
    rw [hbs1_eq]
  · intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h1 | rfl
    · exact hcb1 b h1
    · exact ⟨wellFormedCNF_assignLits hF.wf lits2, length_assignLits_le F lits2,
        fun _ hv => mem_vars_assignLits_subset hv⟩
  · -- Completeness for assignments with σ(z) = true
    rintro ⟨σ, hzt, hσ⟩
    by_cases hy1_t : Literal.eval σ y₁ = true
    · by_cases hall : ∀ w ∈ D₁, Literal.eval σ w = false
      · refine ⟨b2, List.mem_append_right _ List.mem_cons_self, ?_⟩
        rw [yesInstance_assignLits_iff F hcons2]
        refine ⟨σ, fun l hl => ?_, hσ.trans (by omega)⟩
        simp only [lits2, List.mem_cons, List.mem_map] at hl
        rcases hl with rfl | rfl | ⟨w, hw, rfl⟩
        · exact hzt
        · exact hy1_t
        · rw [Literal.eval_negate, hall w hw]; rfl
      · -- Some w ∈ D₁ is true: flip y₁ to false, keeping c₁ (via z) and d (via w) true!
        push Not at hall
        obtain ⟨w, hwD, hwt'⟩ := hall
        have hwt : Literal.eval σ w = true := by cases h : Literal.eval σ w <;> simp_all
        have hF1_yes : YesInstance F₁ k₁ := by
          have hy1_ne_var : y₁.1 ≠ z.1 := by
            intro he
            rcases y₁ with ⟨v₁', b₁'⟩; rcases z with ⟨v₂', b₂'⟩; simp only at he; subst he
            cases b₁' <;> cases b₂' <;> [exact hy1_ne_z rfl; exact hy1_ne_zn rfl;
              exact hy1_ne_zn rfl; exact hy1_ne_z rfl]
          have hw_ne_var : w.1 ≠ y₁.1 := by
            intro he
            have hne := hD1_not_z w hwD
            rcases w with ⟨v₁', b₁'⟩; rcases y₁ with ⟨v₂', b₂'⟩; simp only at he; subst he
            cases b₁' <;> cases b₂' <;> [exact hne.2.2.1 rfl; exact hne.2.2.2 rfl;
              exact hne.2.2.2 rfl; exact hne.2.2.1 rfl]
          rw [yesInstance_assignLits_iff F hcons1]
          refine ⟨setLit σ y₁.negate, fun l hl => ?_, hσ.trans ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · rw [Literal.eval_eq_true_iff,
                setLit_eq_of_ne σ (show l.1 ≠ y₁.negate.1 from hy1_ne_var.symm),
                ← Literal.eval_eq_true_iff]
              exact hzt
            · exact eval_setLit_self σ y₁.negate
          · have hc1_sat : Clause.eval (setLit σ y₁.negate) c₁ = true :=
              (Clause.eval_eq_true_iff _ _).mpr ⟨z, hzc1, by
                rw [setLit_eq_of_ne σ (show z.1 ≠ y₁.negate.1 from hy1_ne_var.symm)]
                exact (Literal.eval_eq_true_iff σ z).mp hzt⟩
            have hd_sat : Clause.eval (setLit σ y₁.negate) d = true :=
              (Clause.eval_eq_true_iff _ _).mpr ⟨w, List.mem_of_mem_filter hwD, by
                rw [setLit_eq_of_ne σ (show w.1 ≠ y₁.negate.1 from hw_ne_var)]
                exact (Literal.eval_eq_true_iff σ w).mp hwt⟩
            have hrest_y1 : litOcc (c₁' :: rest_zd) y₁ = 0 := by
              rw [litOcc_cons]; simp [hy1_not_c1', hrest_zd_y1]
            have hrest_ge : satCount σ (c₁' :: rest_zd) ≤
                satCount (setLit σ y₁.negate) (c₁' :: rest_zd) := by
              have := satCount_setLit_add_litOcc_negate σ (c₁' :: rest_zd) y₁.negate
              rw [negate_negate, hrest_y1] at this; omega
            rw [satCount_perm hperm_y1 σ, satCount_perm hperm_y1 (setLit σ y₁.negate),
              satCount_cons σ c₁, satCount_cons σ d,
              satCount_cons (setLit σ y₁.negate) c₁, satCount_cons (setLit σ y₁.negate) d,
              hc1_sat, hd_sat]
            have hle1 : (if Clause.eval σ c₁ = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have hle2 : (if Clause.eval σ d = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
            simp only [↓reduceIte]; omega
        obtain ⟨b, hb, hby⟩ := hbs1_iff.mp hF1_yes
        exact ⟨b, List.mem_append_left _ hb, hby⟩
    · have hF1_yes : YesInstance F₁ k₁ := by
        rw [yesInstance_assignLits_iff F hcons1]
        refine ⟨σ, fun l hl => ?_, hσ⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact hzt
        · rw [Literal.eval_negate, Bool.eq_false_iff.mpr hy1_t]; rfl
      obtain ⟨b, hb, hby⟩ := hbs1_iff.mp hF1_yes
      exact ⟨b, List.mem_append_left _ hb, hby⟩
  · -- Soundness: any child Yes implies parent Yes
    rintro ⟨b, hb, hby⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h1 | rfl
    · have hF1_yes : YesInstance F₁ k₁ := hbs1_iff.mpr ⟨b, h1, hby⟩
      obtain ⟨τ, _, hτ⟩ := (yesInstance_assignLits_iff F hcons1 k).mp hF1_yes
      exact ⟨τ, hτ⟩
    · obtain ⟨τ, _, hτ⟩ := (yesInstance_assignLits_iff F hcons2 k).mp hby
      exact ⟨τ, hτ⟩
  · exact forall₂_append hbs1_drop (.cons (by dsimp only [b2]; omega) .nil)

theorem bRule13Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb10 : NoBRule10 F) (hb11 : NoBRule11 F) (hb12 : NoBRule12 F)
    (h : bRule13Step F k = some bs) :
    ChildrenBounded F bs ∧
    ∃ vec, ValidBranching F k bs vec ∧
      NotInferior vec [10, 10, 6, 6, 5, 5] ∧
      NotInferior [10, 10, 6, 6, 5, 5] [3, 2] ∧
      charSum vec (branchingRoot [3, 2]) < 1 ∧ NotInferior vec [3, 2] := by
  unfold bRule13Step at h
  cases hf : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 2)) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    have hz : IsIJLiteral F z 2 2 := hpz
    have hzn : IsIJLiteral F z.negate 2 2 := ⟨hz.2, by rw [negate_negate]; exact hz.1⟩
    obtain ⟨bs1, v₁, h1eq, hcb1, hv1_val, hv1_fam, hv1_cs, h1_comp, h1_snd, h1_drop⟩ :=
      bRule13Half_sound (k := k) hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 hz
    obtain ⟨bs2, v₂, h2eq, hcb2, hv2_val, hv2_fam, hv2_cs, h2_comp, h2_snd, h2_drop⟩ :=
      bRule13Half_sound (k := k) hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 hzn
    rw [h1eq, h2eq] at h; simp only [Option.some.injEq] at h; subst h
    set vec := (v₁.map (· + 4)) ++ [6] ++ (v₂.map (· + 4)) ++ [6]
    have hvec_valid : ValidBranchVec vec := by
      refine ⟨by simp [vec], fun d hd => ?_⟩
      simp only [vec, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ((⟨a, _, rfl⟩ | rfl) | ⟨a, _, rfl⟩) | rfl <;> omega
    have hni_sorted : NotInferior vec [10, 10, 6, 6, 5, 5] := by
      rw [notInferior_iff]
      have hr0 : 0 < branchingRoot [10, 10, 6, 6, 5, 5] :=
        lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [10, 10, 6, 6, 5, 5])
      exact (branchingRoot_le_iff hvec_valid hr0).mpr
        (charSum_br13_combine_sorted (charSum_le_six_one_at_br13_sorted hv1_fam)
          (charSum_le_six_one_at_br13_sorted hv2_fam))
    have hni_mid : NotInferior [10, 10, 6, 6, 5, 5] [3, 2] := by
      rw [notInferior_iff]; exact branchingRoot_br13_sorted_lt_three_two.le
    have hcs_lt : charSum vec (branchingRoot [3, 2]) < 1 := charSum_br13_combine hv1_cs hv2_cs
    have hni : NotInferior vec [3, 2] := by
      rw [notInferior_iff]
      have hr0 : 0 < branchingRoot [3, 2] :=
        lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [3, 2])
      exact ((branchingRoot_lt_iff hvec_valid hr0).mpr hcs_lt).le
    refine ⟨fun b hb => ?_, vec, ⟨hvec_valid, ?_, ?_⟩, hni_sorted, hni_mid, hcs_lt, hni⟩
    · rcases List.mem_append.mp hb with h1 | h2
      · exact hcb1 b h1
      · exact hcb2 b h2
    · constructor
      · rintro ⟨σ, hσ⟩
        cases hz_ev : Literal.eval σ z
        · obtain ⟨b, hb, hby⟩ := h2_comp ⟨σ, by rw [Literal.eval_negate, hz_ev]; rfl, hσ⟩
          exact ⟨b, List.mem_append_right _ hb, hby⟩
        · obtain ⟨b, hb, hby⟩ := h1_comp ⟨σ, hz_ev, hσ⟩
          exact ⟨b, List.mem_append_left _ hb, hby⟩
      · rintro ⟨b, hb, hby⟩
        rcases List.mem_append.mp hb with h1 | h2
        · exact h1_snd ⟨b, h1, hby⟩
        · exact h2_snd ⟨b, h2, hby⟩
    · simpa [vec, List.append_assoc] using forall₂_append h1_drop h2_drop

theorem bRule13Step_none_spec {F : CNF ℕ} {k : ℕ}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb10 : NoBRule10 F) (hb11 : NoBRule11 F) (hb12 : NoBRule12 F)
    (h : bRule13Step F k = none) : NoBRule13 F := by
  unfold bRule13Step at h
  cases hf : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 2)) with
  | none =>
    intro z hz
    have hbad : ¬ (decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) = true) := by
      rw [findLit_eq_none hf z (by have := hz.1; omega)]; decide
    simp only [decide_eq_true_eq] at hbad
    exact hbad ⟨hz.1, hz.2⟩
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [decide_eq_true_eq] at hpz
    have hzn : IsIJLiteral F z.negate 2 2 := ⟨hpz.2, by rw [negate_negate]; exact hpz.1⟩
    obtain ⟨_, _, h1, _, _, _, _, _, _, _⟩ :=
      bRule13Half_sound (k := k) hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 hpz
    obtain ⟨_, _, h2, _, _, _, _, _, _, _⟩ :=
      bRule13Half_sound (k := k) hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 hzn
    rw [h1, h2] at h; cases h

/-- **Lemma `br13` (B-Rule 13)**: Any `(2, 2)`-literal in an irreducible formula `F` without
B-Rules 1–12 admits a branching not inferior to the `(10, 10, 6, 6, 5, 5)`-branching, which is
not inferior to the `(3, 2)`-branching. -/
theorem lemma_br13 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F)
    (hb8 : NoBRule8 F) (hb10 : NoBRule10 F) (hb11 : NoBRule11 F) (hb12 : NoBRule12 F)
    {z : Literal ℕ} (hz : IsIJLiteral F z 2 2) (k : ℕ) :
    ∃ bs vec, bRule13Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs vec ∧
      NotInferior vec [10, 10, 6, 6, 5, 5] ∧
      NotInferior [10, 10, 6, 6, 5, 5] [3, 2] ∧
      NotInferior vec [3, 2] := by
  cases h : bRule13Step F k with
  | none =>
    exact absurd hz (bRule13Step_none_spec hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 h z)
  | some bs =>
    obtain ⟨hcb, vec, hvb, hni_sorted, hni_mid, _, hni32⟩ :=
      bRule13Step_sound hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 h
    exact ⟨bs, vec, rfl, hcb, hvb, hni_sorted, hni_mid, hni32⟩

/-! ### B-Rule 14 (Lemma `br14`) and elimination of all 3-clauses -/

/-- No B-Rule 14 applies to `F`: there are no 3-clauses in `F`. -/
@[expose] def NoBRule14 (F : CNF ℕ) : Prop :=
  ∀ c ∈ F, c.length ≠ 3

/-- Executable B-Rule 14 step: finds a 3-clause `[z₁, z₂, z₃]` and branches with
`(z₁ = 0, z₂ = 0, z₃ = 1)`, `(z₁ = 0, z₂ = 1)`, and `(z₁ = 1)`. -/
@[expose] def bRule14Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match F.find? (fun c => decide (c.length = 3)) with
  | some [z₁, z₂, z₃] =>
    let lits3 := [z₁.negate, z₂.negate, z₃]
    let lits2 := [z₁.negate, z₂]
    some [(assignLits F lits3, k - satByLits F lits3),
          (assignLits F lits2, k - satByLits F lits2),
          (assignLit F z₁, k - litOcc F z₁)]
  | _ => none

theorem bRule14Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb4 : NoBRule4 F) (hb13 : NoBRule13 F) (h : bRule14Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [5, 4, 3] := by
  unfold bRule14Step at h
  cases hfc : F.find? (fun c => decide (c.length = 3)) with
  | none => rw [hfc] at h; cases h
  | some c =>
    rw [hfc] at h; dsimp only at h
    have hcF : c ∈ F := List.mem_of_find?_eq_some hfc
    have hclen : c.length = 3 := by
      have hs := List.find?_some hfc; simp only [decide_eq_true_eq] at hs; exact hs
    rcases c with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | _⟩⟩⟩ <;> simp at hclen
    dsimp only at h
    simp only [Option.some.injEq] at h; subst h
    have hsing : ∀ z ∈ ([z₁, z₂, z₃] : Clause ℕ),
        (litOcc F z = 3 ∨ litOcc F z = 4) ∧ IsSingleton F z := fun z hz => by
      rcases lit_in_ge2_clause_cases hF hb1 hb2 hb3 hcF (by simp) hz with h1 | h22
      · exact h1
      · exact absurd h22 (hb13 z)
    have h1 := hsing z₁ List.mem_cons_self
    have h2 := hsing z₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    have h3 := hsing z₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnd := (hF.wf [z₁, z₂, z₃] hcF).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h12 : z₁ ≠ z₂ := hnd.1.1
    have h13 : z₁ ≠ z₃ := hnd.1.2
    have h23 : z₂ ≠ z₃ := hnd.2.1
    have hnt12 : z₁.negate ≠ z₂ := fun e =>
      hF.no_taut_pair hcF List.mem_cons_self (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hnt13 : z₁.negate ≠ z₃ := fun e =>
      hF.no_taut_pair hcF List.mem_cons_self
        (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnt23 : z₂.negate ≠ z₃ := fun e =>
      hF.no_taut_pair hcF (List.mem_cons_of_mem _ List.mem_cons_self)
        (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hcons2 : ConsistentLits [z₁.negate, z₂] := by
      intro l hl hln
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
      rcases hl with rfl | rfl <;> rcases hln with e | e
      · exact (ne_negate_hb _).symm e
      · rw [negate_negate] at e; exact h12 e
      · exact h12 (negate_inj_hb e).symm
      · exact (ne_negate_hb _).symm e
    have hcons3 : ConsistentLits [z₁.negate, z₂.negate, z₃] := by
      intro l hl hln
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
      rcases hl with rfl | rfl | rfl <;> rcases hln with e | e | e
      · exact (ne_negate_hb _).symm e
      · rw [negate_negate] at e; exact hnt12 (by rw [e, negate_negate])
      · rw [negate_negate] at e; exact h13 e
      · rw [negate_negate] at e; exact hnt12 e.symm
      · exact (ne_negate_hb _).symm e
      · rw [negate_negate] at e; exact h23 e
      · exact h13 (negate_inj_hb e).symm
      · exact h23 (negate_inj_hb e).symm
      · exact (ne_negate_hb _).symm e
    -- Helper: split satByLits into unit clauses (len = 1) and non-unit clauses (len ≥ 3)
    have hsplit_len1 : ∀ (ls : List (Literal ℕ)) (G : CNF ℕ),
        (G.filter (fun d => decide (d.length = 1 ∧ ls.any (fun l => decide (l ∈ d))))).length +
        (G.filter (fun d => decide (d.length ≠ 1 ∧ ls.any (fun l => decide (l ∈ d))))).length =
        satByLits G ls := by
      intro ls G
      induction G with
      | nil => simp [satByLits_eq_countP]
      | cons d r ih =>
        simp only [satByLits_eq_countP, List.filter_cons, List.countP_cons] at ih ⊢
        by_cases ha : d.length = 1 <;> by_cases hb : ls.any (fun l => decide (l ∈ d)) = true
        · rw [decide_eq_true ⟨ha, hb⟩, decide_eq_false (fun hc => hc.1 ha), hb]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · rw [decide_eq_false (fun hc => hb hc.2), decide_eq_false (fun hc => hb hc.2),
            Bool.eq_false_iff.mpr hb]
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · rw [decide_eq_false (fun hc => ha hc.1), decide_eq_true ⟨ha, hb⟩, hb]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
        · rw [decide_eq_false (fun hc => hb hc.2), decide_eq_false (fun hc => hb hc.2),
            Bool.eq_false_iff.mpr hb]
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have hnonunit_ge : ∀ (ls : List (Literal ℕ)) (z : Literal ℕ),
        z ∈ ls → 3 ≤ litOcc F z → litOcc F z.negate = 1 →
        3 ≤ (F.filter (fun d =>
          decide (d.length ≠ 1 ∧ ls.any (fun l => decide (l ∈ d))))).length := by
      intro ls z hzls hz3 hz1
      have hcnt : ∀ G : CNF ℕ, (∀ d ∈ G, d ∈ F) → litOcc G z ≤
          (G.filter (fun d =>
            decide (d.length ≠ 1 ∧ ls.any (fun l => decide (l ∈ d))))).length := by
        intro G hGF
        induction G with
        | nil => simp [litOcc_nil]
        | cons d r ih =>
          have ihr := ih fun e he => hGF e (List.mem_cons_of_mem _ he)
          have hdF := hGF d List.mem_cons_self
          simp only [litOcc_eq_countP, List.countP_cons, List.filter_cons] at ihr ⊢
          by_cases hzd : z ∈ d
          · have hlen3 := singleton_clause_ge_three hF hb4 hz3 hz1 hdF hzd
            have hcond : decide (d.length ≠ 1 ∧ ls.any (fun l => decide (l ∈ d)) = true) = true :=
              decide_eq_true ⟨by omega, List.any_eq_true.mpr ⟨z, hzls, decide_eq_true hzd⟩⟩
            simp only [hzd, hcond, decide_true, ↓reduceIte, List.length_cons]; omega
          · simp only [hzd, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases decide (d.length ≠ 1 ∧ ls.any (fun l => decide (l ∈ d)) = true)
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte, List.length_cons]; omega
      exact hz3.trans (hcnt F fun _ hd => hd)
    set ls2 : List (Literal ℕ) := [z₁.negate, z₂]
    set ls3 : List (Literal ℕ) := [z₁.negate, z₂.negate, z₃]
    have hsat2_ge4 : 4 ≤ satByLits F ls2 := by
      have hu1 : [z₁.negate] ∈ F.filter (fun d =>
          decide (d.length = 1 ∧ ls2.any (fun l => decide (l ∈ d)))) :=
        List.mem_filter.mpr ⟨h1.2.2.2, decide_eq_true ⟨rfl,
          List.any_eq_true.mpr ⟨z₁.negate, List.mem_cons_self, by simp⟩⟩⟩
      have h1u : 1 ≤ (F.filter (fun d =>
          decide (d.length = 1 ∧ ls2.any (fun l => decide (l ∈ d))))).length :=
        List.length_pos_of_mem hu1
      have h3n := hnonunit_ge ls2 z₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        (by omega) h2.2.2.1
      have hsp := hsplit_len1 ls2 F; omega
    have hsat3_ge5 : 5 ≤ satByLits F ls3 := by
      have hnd_u : ([[z₁.negate], [z₂.negate]] : CNF ℕ).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true, List.cons.injEq]
        exact ⟨fun e => h12 (negate_inj_hb e), not_false⟩
      have hsub_u : ∀ d ∈ ([[z₁.negate], [z₂.negate]] : CNF ℕ),
          d ∈ F.filter (fun d =>
            decide (d.length = 1 ∧ ls3.any (fun l => decide (l ∈ d)))) := by
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact List.mem_filter.mpr ⟨h1.2.2.2, decide_eq_true ⟨rfl,
            List.any_eq_true.mpr ⟨z₁.negate, List.mem_cons_self, by simp⟩⟩⟩
        · exact List.mem_filter.mpr ⟨h2.2.2.2, decide_eq_true ⟨rfl,
            List.any_eq_true.mpr
              ⟨z₂.negate, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩⟩⟩
      have h2u : 2 ≤ (F.filter (fun d =>
          decide (d.length = 1 ∧ ls3.any (fun l => decide (l ∈ d))))).length := by
        have := length_le_of_nodup_subset hnd_u hsub_u; simpa using this
      have h3n := hnonunit_ge ls3 z₃
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by omega) h3.2.2.1
      have hsp := hsplit_len1 ls3 F; omega
    refine ⟨?_, validBranchVec_five_four_three, ?_,
      .cons (by omega) (.cons (by omega) (.cons (by omega) .nil))⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨wellFormedCNF_assignLits hF.wf _, length_assignLits_le F _,
          fun _ hv => mem_vars_assignLits_subset hv⟩
      · exact ⟨wellFormedCNF_assignLits hF.wf _, length_assignLits_le F _,
          fun _ hv => mem_vars_assignLits_subset hv⟩
      · exact ⟨wellFormedCNF_assignLit hF.wf z₁,
          Nat.le_of_add_right_le (length_assignLit_le F z₁),
          fun _ hv => mem_vars_assignLit_subset hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [yesInstance_assignLits_iff F hcons3, yesInstance_assignLits_iff F hcons2,
        yesInstance_assignLit_iff]
      constructor
      · rintro ⟨σ, hσ⟩
        by_cases h1t : Literal.eval σ z₁ = true
        · exact Or.inr (Or.inr ⟨σ, h1t, hσ⟩)
        · have h1nt : Literal.eval σ z₁.negate = true := by
            rw [Literal.eval_negate, Bool.eq_false_iff.mpr h1t]; rfl
          by_cases h2t : Literal.eval σ z₂ = true
          · right; left
            refine ⟨σ, fun l hl => ?_, hσ⟩
            simp only [ls2, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> assumption
          · have h2nt : Literal.eval σ z₂.negate = true := by
              rw [Literal.eval_negate, Bool.eq_false_iff.mpr h2t]; rfl
            by_cases h3t : Literal.eval σ z₃ = true
            · left
              refine ⟨σ, fun l hl => ?_, hσ⟩
              simp only [ls3, List.mem_cons, List.not_mem_nil, or_false] at hl
              rcases hl with rfl | rfl | rfl <;> assumption
            · -- All three literals z₁, z₂, z₃ are false; flip z₃ to true!
              left
              have hv13 : z₁.1 ≠ z₃.1 := by
                intro he
                rcases z₁ with ⟨v₁', b₁'⟩; rcases z₃ with ⟨v₃', b₃'⟩; simp only at he; subst he
                cases b₁' <;> cases b₃' <;> [exact h13 rfl; exact hnt13 rfl;
                  exact hnt13 rfl; exact h13 rfl]
              have hv23 : z₂.1 ≠ z₃.1 := by
                intro he
                rcases z₂ with ⟨v₂', b₂'⟩; rcases z₃ with ⟨v₃', b₃'⟩; simp only at he; subst he
                cases b₂' <;> cases b₃' <;> [exact h23 rfl; exact hnt23 rfl;
                  exact hnt23 rfl; exact h23 rfl]
              refine ⟨setLit σ z₃, fun l hl => ?_, hσ.trans ?_⟩
              · simp only [ls3, List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl | rfl
                · rw [Literal.eval_eq_true_iff,
                    setLit_eq_of_ne σ (show z₁.negate.1 ≠ z₃.1 from hv13),
                    ← Literal.eval_eq_true_iff]; exact h1nt
                · rw [Literal.eval_eq_true_iff,
                    setLit_eq_of_ne σ (show z₂.negate.1 ≠ z₃.1 from hv23),
                    ← Literal.eval_eq_true_iff]; exact h2nt
                · exact eval_setLit_self σ l
              · obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hcF
                have hz3n_not_c : z₃.negate ∉ ([z₁, z₂, z₃] : Clause ℕ) :=
                  hF.no_taut_pair hcF
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                have hz3n1 := h3.2.2.1
                rw [hsp, litOcc_append, litOcc_cons] at hz3n1
                simp only [hz3n_not_c, ↓reduceIte, zero_add] at hz3n1
                have ha1 := satCount_setLit_add_litOcc_negate σ l₁ z₃
                have ha2 := satCount_setLit_add_litOcc_negate σ l₂ z₃
                have hc_f : Clause.eval σ [z₁, z₂, z₃] = false := by
                  simp [Bool.eq_false_iff.mpr h1t, Bool.eq_false_iff.mpr h2t,
                    Bool.eq_false_iff.mpr h3t]
                have hc_t : Clause.eval (setLit σ z₃) [z₁, z₂, z₃] = true := by
                  simp [eval_setLit_self σ z₃]
                rw [hsp, satCount_append, satCount_cons, satCount_append, satCount_cons,
                  hc_f, hc_t]
                simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩

theorem bRule14Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule14Step F k = none) : NoBRule14 F := by
  unfold bRule14Step at h
  cases hfc : F.find? (fun c => decide (c.length = 3)) with
  | none =>
    intro c hc hlen
    have := List.find?_eq_none.mp hfc c hc
    simp [hlen] at this
  | some c =>
    rw [hfc] at h; dsimp only at h
    have hclen : c.length = 3 := by
      have hs := List.find?_some hfc; simp only [decide_eq_true_eq] at hs; exact hs
    rcases c with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, _ | _⟩⟩⟩ <;> simp at hclen h

/-- **Lemma `br14` (B-Rule 14)**: Any 3-clause in an `R1–R6` irreducible formula `F` without
B-Rules 1–4 and 13 admits a `(5, 4, 3)`-branching, which is not inferior to `(3, 2)`. -/
theorem lemma_br14 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb4 : NoBRule4 F) (hb13 : NoBRule13 F)
    {c : Clause ℕ} (hc : c ∈ F) (hlen : c.length = 3) (k : ℕ) :
    ∃ bs, bRule14Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [5, 4, 3] ∧ NotInferior [5, 4, 3] [3, 2] := by
  cases h : bRule14Step F k with
  | none => exact absurd hlen (bRule14Step_none_spec h c hc)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule14Step_sound hF hb1 hb2 hb3 hb4 hb13 h
    refine ⟨bs, rfl, hcb, hvb, ?_⟩
    rw [notInferior_iff, branchingRoot_five_four_three]

/-! ### Unified branching step `branchStep` (B-Rules 1–14) -/

/-- Unified executable branching step applying the first applicable rule among B-Rules 1–14. -/
@[expose] def branchStep (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  bRule1Step F k <|> bRule2Step F k <|> bRule3Step F k <|> bRule4Step F k <|>
  bRule5Step F k <|> bRule6Step F k <|> bRule7Step F k <|> bRule8Step F k <|>
  bRule9Step F k <|> bRule10Step F k <|> bRule11Step F k <|> bRule12Step F k <|>
  bRule13Step F k <|> bRule14Step F k

private theorem charSum_le_one_of_notInferior {vec : List ℕ}
    (hv : ValidBranchVec vec) (hni : NotInferior vec [3, 2]) :
    charSum vec (branchingRoot [3, 2]) ≤ 1 := by
  have hr0 : 0 < branchingRoot [3, 2] :=
    lt_of_lt_of_le zero_lt_one (one_le_branchingRoot [3, 2])
  exact (branchingRoot_le_iff hv hr0).mp hni

/-- Soundness of the unified branching step `branchStep`: on any irreducible formula `F`, if
`branchStep F k = some bs`, then all children satisfy the size/variable bounds and form a valid
branching with characteristic sum `≤ 1` at `ρ(3, 2)`. -/
theorem branchStep_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsIrreducible F) (h : branchStep F k = some bs) :
    ChildrenBounded F bs ∧
    ∃ vec, ValidBranching F k bs vec ∧ charSum vec (branchingRoot [3, 2]) ≤ 1 := by
  have h16 := hF.toIsR1to6Irreducible
  unfold branchStep at h
  cases h1 : bRule1Step F k with
  | some bs1 =>
    rw [h1, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
    obtain ⟨hcb, vec, hvb, hni⟩ := bRule1Step_sound h16 h1
    exact ⟨hcb, vec, hvb, charSum_le_one_of_notInferior hvb.1 hni⟩
  | none =>
    have hb1 := bRule1Step_none_spec h1
    rw [h1, orElse_none] at h
    cases h2 : bRule2Step F k with
    | some bs2 =>
      rw [h2, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
      obtain ⟨hcb, vec, _, hvb, _, hni, _⟩ := bRule2Step_sound h16 hb1 h2
      exact ⟨hcb, vec, hvb, charSum_le_one_of_notInferior hvb.1 hni⟩
    | none =>
      have hb2 := bRule2Step_none_spec h16 h2
      rw [h2, orElse_none] at h
      cases h3 : bRule3Step F k with
      | some bs3 =>
        rw [h3, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
        obtain ⟨hcb, hvb⟩ := bRule3Step_sound h16 h3
        exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
      | none =>
        have hb3 := bRule3Step_none_spec h3
        rw [h3, orElse_none] at h
        cases h4 : bRule4Step F k with
        | some bs4 =>
          rw [h4, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hcb, hvb⟩ := bRule4Step_sound h16 h4
          exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
        | none =>
          have hb4 := bRule4Step_none_spec h4
          rw [h4, orElse_none] at h
          cases h5 : bRule5Step F k with
          | some bs5 =>
            rw [h5, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
            obtain ⟨hcb, hvb⟩ := bRule5Step_sound h16 h5
            exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
          | none =>
            have hb5 := bRule5Step_none_spec h16 h5
            rw [h5, orElse_none] at h
            cases h6 : bRule6Step F k with
            | some bs6 =>
              rw [h6, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
              obtain ⟨hcb, hvb⟩ := bRule6Step_sound hF hb1 hb2 hb5 h6
              exact ⟨hcb, [5, 1], hvb, charSum_le_one_of_notInferior hvb.1
                (by rw [notInferior_iff, branchingRoot_five_one])⟩
            | none =>
              have hb6 := bRule6Step_none_spec h6
              rw [h6, orElse_none] at h
              cases h7 : bRule7Step F k with
              | some bs7 =>
                rw [h7, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                obtain ⟨hcb, hvb⟩ := bRule7Step_sound h16 hb1 hb2 hb3 hb5 h7
                exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
              | none =>
                have hb7 := bRule7Step_none_spec h7
                rw [h7, orElse_none] at h
                cases h8 : bRule8Step F k with
                | some bs8 =>
                  rw [h8, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                  obtain ⟨hcb, hvb⟩ := bRule8Step_sound h16 hb1 hb2 hb3 hb5 h8
                  exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
                | none =>
                  have hb8 := bRule8Step_none_spec h8
                  rw [h8, orElse_none] at h
                  cases h9 : bRule9Step F k with
                  | some bs9 =>
                    rw [h9, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                    obtain ⟨hcb, hvb⟩ := bRule9Step_sound h16 hb5 hb7 h9
                    exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
                  | none =>
                    have hb9 := bRule9Step_none_spec h9
                    rw [h9, orElse_none] at h
                    cases h10 : bRule10Step F k with
                    | some bs10 =>
                      rw [h10, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                      obtain ⟨hcb, hvb⟩ :=
                        bRule10Step_sound hF hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 h10
                      exact ⟨hcb, [8, 4, 2], hvb, charSum_le_one_of_notInferior hvb.1
                        (by rw [notInferior_iff, branchingRoot_eight_four_two])⟩
                    | none =>
                      have hb10 := bRule10Step_none_spec hF hb1 hb2 hb3 hb4 hb7 hb8 hb9 h10
                      rw [h10, orElse_none] at h
                      cases h11 : bRule11Step F k with
                      | some bs11 =>
                        rw [h11, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                        obtain ⟨hcb, hvb⟩ :=
                          bRule11Step_sound hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 h11
                        exact ⟨hcb, [6, 5, 2], hvb, charSum_le_one_of_notInferior hvb.1
                          (by rw [notInferior_iff, branchingRoot_six_five_two])⟩
                      | none =>
                        have hb11 := bRule11Step_none_spec h11
                        rw [h11, orElse_none] at h
                        cases h12 : bRule12Step F k with
                        | some bs12 =>
                          rw [h12, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                          obtain ⟨hcb, hvb⟩ :=
                            bRule12Step_sound hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb11 h12
                          exact ⟨hcb, [3, 2], hvb, charSum_le_one_of_notInferior hvb.1 le_rfl⟩
                        | none =>
                          have hb12 := bRule12Step_none_spec h12
                          rw [h12, orElse_none] at h
                          cases h13 : bRule13Step F k with
                          | some bs13 =>
                            rw [h13, orElse_some] at h; simp only [Option.some.injEq] at h; subst h
                            obtain ⟨hcb, vec, hvb, _, _, hlt, _⟩ :=
                              bRule13Step_sound hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 h13
                            exact ⟨hcb, vec, hvb, hlt.le⟩
                          | none =>
                            have hb13 := bRule13Step_none_spec hF hb1 hb2 hb3 hb5 hb6 hb7 hb8
                              hb10 hb11 hb12 h13
                            rw [h13, orElse_none] at h
                            obtain ⟨hcb, hvb⟩ := bRule14Step_sound h16 hb1 hb2 hb3 hb4 hb13 h
                            exact ⟨hcb, [5, 4, 3], hvb, charSum_le_one_of_notInferior hvb.1
                              (by rw [notInferior_iff, branchingRoot_five_four_three])⟩

/-- Structural characterization when `branchStep F k = none` on an irreducible formula `F`
(end of Section 4): every occurring variable has one polarity a `(3, 1)`- or `(4, 1)`-singleton,
and every clause is either a unit clause or a `4⁺`-clause. -/
theorem branchStep_none_spec {F : CNF ℕ} {k : ℕ}
    (hF : IsIrreducible F) (h : branchStep F k = none) :
    (∀ c ∈ F, c.length = 1 ∨ 4 ≤ c.length) ∧
    (∀ x : ℕ, 0 < varDeg F x →
      (((litOcc F (x, true) = 3 ∨ litOcc F (x, true) = 4) ∧ IsSingleton F (x, true)) ∨
       ((litOcc F (x, false) = 3 ∨ litOcc F (x, false) = 4) ∧ IsSingleton F (x, false)))) := by
  have h16 := hF.toIsR1to6Irreducible
  unfold branchStep at h
  have split_orElse : ∀ {α : Type} {a b : Option α}, (a <|> b) = none → a = none ∧ b = none := by
    intro α a b hab
    cases a with
    | none => exact ⟨rfl, hab⟩
    | some _ => cases hab
  obtain ⟨h1, h⟩ := split_orElse h
  obtain ⟨h2, h⟩ := split_orElse h
  obtain ⟨h3, h⟩ := split_orElse h
  obtain ⟨h4, h⟩ := split_orElse h
  obtain ⟨h5, h⟩ := split_orElse h
  obtain ⟨h6, h⟩ := split_orElse h
  obtain ⟨h7, h⟩ := split_orElse h
  obtain ⟨h8, h⟩ := split_orElse h
  obtain ⟨h9, h⟩ := split_orElse h
  obtain ⟨h10, h⟩ := split_orElse h
  obtain ⟨h11, h⟩ := split_orElse h
  obtain ⟨h12, h⟩ := split_orElse h
  obtain ⟨h13, h14⟩ := split_orElse h
  have hb1 := bRule1Step_none_spec h1
  have hb2 := bRule2Step_none_spec h16 h2
  have hb3 := bRule3Step_none_spec h3
  have hb4 := bRule4Step_none_spec h4
  have hb5 := bRule5Step_none_spec h16 h5
  have hb6 := bRule6Step_none_spec h6
  have hb7 := bRule7Step_none_spec h7
  have hb8 := bRule8Step_none_spec h8
  have hb9 := bRule9Step_none_spec h9
  have hb10 := bRule10Step_none_spec hF hb1 hb2 hb3 hb4 hb7 hb8 hb9 h10
  have hb11 := bRule11Step_none_spec h11
  have hb12 := bRule12Step_none_spec h12
  have hb13 := bRule13Step_none_spec hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 hb11 hb12 h13
  have hb14 := bRule14Step_none_spec h14
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · have hne0 : c.length ≠ 0 := (List.length_pos_iff.mpr (hF.wf c hc).2).ne'
    have hne2 := hb10 c hc
    have hne3 := hb14 c hc
    omega
  · have hpos_t : 0 < litOcc F (x, true) := by
      rw [varDeg_eq_add] at hx
      by_cases ht : 0 < litOcc F (x, true)
      · exact ht
      · have hf_pos : 0 < litOcc F (x, false) := by omega
        exact h16.no_pure hf_pos
    rcases lit_cases_of_noBRule12 h16 hb1 hb2 hpos_t with h31 | h13 | h41 | h14' | h22
    · exact Or.inl ⟨Or.inl h31.1, hpos_t, h31.2, hb3 (x, true) (by have := h31.1; omega) h31.2⟩
    · have hf3 : litOcc F (x, false) = 3 := h13.2
      have ht1 : litOcc F (Std.Sat.Literal.negate (x, false)) = 1 := h13.1
      exact Or.inr ⟨Or.inl hf3, by omega, ht1, hb3 (x, false) (by omega) ht1⟩
    · exact Or.inl ⟨Or.inr h41.1, hpos_t, h41.2, hb3 (x, true) (by have := h41.1; omega) h41.2⟩
    · have hf4 : litOcc F (x, false) = 4 := h14'.2
      have ht1 : litOcc F (Std.Sat.Literal.negate (x, false)) = 1 := h14'.1
      exact Or.inr ⟨Or.inr hf4, by omega, ht1, hb3 (x, false) (by omega) ht1⟩
    · exact absurd h22 (hb13 (x, true))


theorem bRule12Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule12Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule12Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule13Half_length_le {F : CNF ℕ} {k : ℕ} {z : Literal ℕ}
    {bs : List (CNF ℕ × ℕ)} (h : bRule13Half F k z = some bs) : bs.length ≤ 4 := by
  unfold bRule13Half at h
  repeat' (first | split at h | (dsimp only at h; split at h))
  all_goals cases h
  all_goals
    rw [List.length_append, List.length_singleton]
    first
      | (simp only [List.length_cons, List.length_nil]; omega)
      | (have := bRule2Step_length_le ‹bRule2Step _ _ = some _›; omega)

theorem bRule13Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule13Step F k = some bs) : bs.length ≤ 8 := by
  unfold bRule13Step at h
  split at h
  · cases h
  · rename_i z _
    cases hb1 : bRule13Half F k z with
    | none => rw [hb1] at h; cases h
    | some bs1 =>
      cases hb2 : bRule13Half F k z.negate with
      | none => rw [hb1, hb2] at h; cases h
      | some bs2 =>
        rw [hb1, hb2] at h; cases h
        have := bRule13Half_length_le hb1; have := bRule13Half_length_le hb2
        rw [List.length_append]; omega

theorem bRule14Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule14Step F k = some bs) : bs.length ≤ 3 := by
  unfold bRule14Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

/-- Branch-count upper bound: `branchStep` always produces at most `8` children. -/
theorem branchStep_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : branchStep F k = some bs) : bs.length ≤ 8 := by
  have orElse_cases : ∀ {α : Type} {a b : Option α} {x : α},
      (a <|> b) = some x → a = some x ∨ b = some x := fun {α a b x} hab => by
    cases a with
    | none => exact Or.inr hab
    | some y => exact Or.inl hab
  unfold branchStep at h
  rcases orElse_cases h with h1 | h
  · exact (bRule1Step_length_le h1).trans (by omega)
  rcases orElse_cases h with h2 | h
  · exact (bRule2Step_length_le h2).trans (by omega)
  rcases orElse_cases h with h3 | h
  · exact (bRule3Step_length_le h3).trans (by omega)
  rcases orElse_cases h with h4 | h
  · exact (bRule4Step_length_le h4).trans (by omega)
  rcases orElse_cases h with h5 | h
  · exact (bRule5Step_length_le h5).trans (by omega)
  rcases orElse_cases h with h6 | h
  · exact (bRule6Step_length_le h6).trans (by omega)
  rcases orElse_cases h with h7 | h
  · exact (bRule7Step_length_le h7).trans (by omega)
  rcases orElse_cases h with h8 | h
  · exact (bRule8Step_length_le h8).trans (by omega)
  rcases orElse_cases h with h9 | h
  · exact (bRule9Step_length_le h9).trans (by omega)
  rcases orElse_cases h with h10 | h
  · exact (bRule10Step_length_le h10).trans (by omega)
  rcases orElse_cases h with h11 | h
  · exact (bRule11Step_length_le h11).trans (by omega)
  rcases orElse_cases h with h12 | h
  · exact (bRule12Step_length_le h12).trans (by omega)
  rcases orElse_cases h with h13 | h14
  · exact bRule13Step_length_le h13
  · exact (bRule14Step_length_le h14).trans (by omega)

end Papers.arxiv_1503_02920
