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

public import Papers.arxiv_1503_02920.BranchingSkew
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Branching Rules 9–11 (Eliminating 2-Clauses and Skewed `(2, 2)`-Literals)

This module formalizes Section 4's branching rules B-Rules 9–11 (Lemmas `br9`–`br11`) of Jianer
Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
(`arXiv:1503.02920`), eliminating all 2-clauses and all skewed `(2, 2)`-literals.

## Main definitions

* `Papers.arxiv_1503_02920.isEvenedBool`, `Papers.arxiv_1503_02920.isSkewedBool`: executable
  decision procedures for Definition 1 (`IsEvened` and `IsSkewed`).
* `Papers.arxiv_1503_02920.NoBRule9`, `NoBRule10`, `NoBRule11`: non-applicability predicates.
* `Papers.arxiv_1503_02920.bRule9Step`, `bRule10Step`, `bRule11Step`: executable branching steps.

## Main results

* `Papers.arxiv_1503_02920.lemma_br9`, `lemma_br10`, `lemma_br11`: Lemmas `br9`–`br11`.
* `Papers.arxiv_1503_02920.twoClause_skewed_of_noBRule9`: literals in 2-clauses are skewed.
* `Papers.arxiv_1503_02920.no_skewed_of_noBRule11`: no skewed `(2, 2)`-literals remain.
-/

public section

namespace Papers.arxiv_1503_02920

open Cslib.Logic.PL Cslib.BranchingVector

private theorem ne_negate_ha (l : Literal ℕ) : l ≠ l.negate := by
  rcases l with ⟨v, b⟩; cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_inj_ha {a b : Literal ℕ} (h : a.negate = b.negate) : a = b := by
  have h' := congrArg Std.Sat.Literal.negate h
  rwa [negate_negate, negate_negate] at h'

/-! ### Executable Boolean testers for Definition 1 (`IsEvened` and `IsSkewed`) -/

/-- Executable Boolean test for `AllOthersTwoTwo F z`. -/
@[expose] def allOthersTwoTwoBool (F : CNF ℕ) (z : Literal ℕ) : Bool :=
  F.all fun c => !decide (z ∈ c) ||
    c.all fun w => decide (w = z ∨ (litOcc F w = 2 ∧ litOcc F w.negate = 2))

/-- Executable Boolean test for `AllOthersSingleton F z`. -/
@[expose] def allOthersSingletonBool (F : CNF ℕ) (z : Literal ℕ) : Bool :=
  F.all fun c => !decide (z ∈ c) ||
    c.all fun w => decide (w = z ∨ (0 < litOcc F w ∧ litOcc F w.negate = 1 ∧ [w.negate] ∈ F))

/-- Executable Boolean test for `IsEvened F z`. -/
@[expose] def isEvenedBool (F : CNF ℕ) (z : Literal ℕ) : Bool :=
  decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
    allOthersTwoTwoBool F z && allOthersTwoTwoBool F z.negate

/-- Executable Boolean test for `IsSkewed F z`. -/
@[expose] def isSkewedBool (F : CNF ℕ) (z : Literal ℕ) : Bool :=
  decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
    ((allOthersSingletonBool F z && allOthersTwoTwoBool F z.negate) ||
     (allOthersSingletonBool F z.negate && allOthersTwoTwoBool F z))

theorem allOthersTwoTwoBool_eq_true (F : CNF ℕ) (z : Literal ℕ) :
    allOthersTwoTwoBool F z = true ↔ AllOthersTwoTwo F z := by
  unfold allOthersTwoTwoBool
  simp only [allOthersTwoTwo_iff, isIJLiteral_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h c hc hzc w hwc hne
    exact ((h c hc).resolve_left (not_not.mpr hzc) w hwc).resolve_left hne
  · intro h c hc
    by_cases hzc : z ∈ c
    · right
      intro w hwc
      by_cases hne : w = z
      · exact Or.inl hne
      · exact Or.inr (h c hc hzc w hwc hne)
    · exact Or.inl hzc

theorem allOthersSingletonBool_eq_true (F : CNF ℕ) (z : Literal ℕ) :
    allOthersSingletonBool F z = true ↔ AllOthersSingleton F z := by
  unfold allOthersSingletonBool
  simp only [allOthersSingleton_iff, isSingleton_iff]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h c hc hzc w hwc hne
    exact ((h c hc).resolve_left (not_not.mpr hzc) w hwc).resolve_left hne
  · intro h c hc
    by_cases hzc : z ∈ c
    · right
      intro w hwc
      by_cases hne : w = z
      · exact Or.inl hne
      · exact Or.inr (h c hc hzc w hwc hne)
    · exact Or.inl hzc

theorem isEvenedBool_eq_true (F : CNF ℕ) (z : Literal ℕ) :
    isEvenedBool F z = true ↔ IsEvened F z := by
  unfold isEvenedBool
  simp only [isEvened_iff, isIJLiteral_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, allOthersTwoTwoBool_eq_true]
  tauto

theorem isSkewedBool_eq_true (F : CNF ℕ) (z : Literal ℕ) :
    isSkewedBool F z = true ↔ IsSkewed F z := by
  unfold isSkewedBool
  simp only [isSkewed_iff, isIJLiteral_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    allOthersSingletonBool_eq_true, allOthersTwoTwoBool_eq_true]

/-! ### B-Rule 9 (Lemma `br9`) -/

/-- No B-Rule 9 applies to `F`: no evened `(2, 2)`-literal appears in a 2-clause. -/
@[expose] def NoBRule9 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsEvened F z → ∀ c ∈ F, z ∈ c → c.length ≠ 2

/-- Executable B-Rule 9 step: finds an evened `(2, 2)`-literal `z` in a 2-clause, picks a literal
`y ≠ z.negate` in a clause containing `z.negate`, and branches on `y` with `reduceOnce` on `y = 1`.
-/
@[expose] def bRule9Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => isEvenedBool F z &&
      F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none => none
  | some z =>
    match F.find? (fun c => decide (z.negate ∈ c)) with
    | none => none
    | some cNeg =>
      let y := (cNeg.filter (· ≠ z.negate)).headD z
      some [reduceOnce (assignLit F y) (k - 2), (assignLit F y.negate, k - 2)]

theorem bRule9Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsR1to6Irreducible F) (hb5 : NoBRule5 F) (hb7 : NoBRule7 F)
    (h : bRule9Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [3, 2] := by
  unfold bRule9Step at h
  cases hf : findLit F (fun z => isEvenedBool F z &&
      F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, isEvenedBool_eq_true, List.any_eq_true, decide_eq_true_eq] at hpz
    obtain ⟨hev, c2cl, hc2clF, hc2cl_len, hzc2cl⟩ := hpz
    cases hfn : F.find? (fun c => decide (z.negate ∈ c)) with
    | none => rw [hfn] at h; cases h
    | some cNeg =>
      rw [hfn] at h; dsimp only at h
      simp only [Option.some.injEq] at h; subst h
      have hcNegF : cNeg ∈ F := List.mem_of_find?_eq_some hfn
      have hzn_in : z.negate ∈ cNeg := by
        have hs := List.find?_some hfn; simp only [decide_eq_true_eq] at hs; exact hs
      have hzn_22 : IsIJLiteral F z.negate 2 2 :=
        ⟨hev.1.2, by rw [negate_negate]; exact hev.1.1⟩
      have hcNeg_ge2 := twoTwo_clause_ge_two hF hb7 hzn_22 hcNegF hzn_in
      have hfilt_ne : cNeg.filter (· ≠ z.negate) ≠ [] := by
        intro hnil
        have hp := clause_perm_cons_filter (hF.wf cNeg hcNegF).1 hzn_in
        rw [hnil] at hp
        have hl := hp.length_eq; simp at hl; omega
      obtain ⟨y, yt, hy_eq⟩ := List.exists_cons_of_ne_nil hfilt_ne
      have hy_def : (cNeg.filter (· ≠ z.negate)).headD z = y := by rw [hy_eq]; rfl
      have hy_in_f : y ∈ cNeg.filter (· ≠ z.negate) := by rw [hy_eq]; exact List.mem_cons_self
      have hy_cNeg : y ∈ cNeg := List.mem_of_mem_filter hy_in_f
      have hy_ne_zn : y ≠ z.negate := by simpa using (List.mem_filter.mp hy_in_f).2
      have hy_ne_z : y ≠ z := fun e => by
        have := hF.no_taut_pair hcNegF hzn_in; rw [negate_negate] at this; exact this (e ▸ hy_cNeg)
      have hy_22 : IsIJLiteral F y 2 2 := hev.2.2 cNeg hcNegF hzn_in y hy_cNeg hy_ne_zn
      have hz_deg4 : varDeg F z.1 = 4 := by
        rw [varDeg_eq_litOcc_add_negate (z := z), hev.1.1, hev.1.2]
      -- By B-Rule 5 on y, the other y-clause contains neither z nor z.negate!
      have hy_unique_z : ∀ c ∈ F, y ∈ c → (z ∈ c ∨ z.negate ∈ c) → c = cNeg := by
        intro c hc hyc hzc
        obtain ⟨e₁, _, e₂, rest_y, _, _, hye1, hye2, hpy, hry⟩ := extract_two_clauses hy_22.1
        have hpair : ∀ d ∈ F, y ∈ d → d = e₁ ∨ d = e₂ := fun d hd hyd => by
          have hcm := hpy.subset hd; simp only [List.mem_cons] at hcm
          rcases hcm with rfl | rfl | hr
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hyd ((litOcc_eq_zero_iff rest_y y).mp hry d hr)
        have hno_other : ∀ d₁ d₂ rest', F.Perm (d₁ :: d₂ :: rest') → y ∈ d₁ → y ∈ d₂ →
            z.negate ∈ d₁ → ¬ (z ∈ d₂ ∨ z.negate ∈ d₂) := by
          intro d₁ d₂ rest' hp hd1 hd2 hzn1 hz2
          rcases hz2 with h | h
          · exact hb5 y hy_22 d₁ d₂ rest' hp hd1 hd2 z.negate hzn1 z h
              hy_ne_zn.symm rfl hz_deg4
          · exact hb5 y hy_22 d₁ d₂ rest' hp hd1 hd2 z.negate hzn1 z.negate h
              hy_ne_zn.symm rfl hz_deg4
        rcases hpair cNeg hcNegF hy_cNeg with h1 | h1 <;> rcases hpair c hc hyc with h2 | h2
        · rw [h1, h2]
        · exact absurd (h2 ▸ hzc) (hno_other e₁ e₂ rest_y hpy hye1 hye2 (h1 ▸ hzn_in))
        · exact absurd (h2 ▸ hzc)
            (hno_other e₂ e₁ rest_y (hpy.trans (List.Perm.swap e₂ e₁ rest_y))
              hye2 hye1 (h1 ▸ hzn_in))
        · rw [h1, h2]
      -- Therefore y ∉ c for every z-clause, and y ∈ cNeg only among the two z.negate-clauses!
      have hy_not_z_clause : ∀ c ∈ F, z ∈ c → y ∉ c := fun c hc hzc hyc => by
        have hEq := hy_unique_z c hc hyc (Or.inl hzc)
        subst hEq
        exact hF.no_taut_pair hc hzc hzn_in
      have hn : ¬ IsR1to6Irreducible (assignLit F y) := by
        intro hirred
        have hzn_le1 : litOcc (assignLit F y) z.negate ≤ 1 := by
          obtain ⟨d₁, _, d₂, rest_zn, _, _, hzd1, hzd2, hpzn, hrzn⟩ := extract_two_clauses hev.1.2
          have hpa := perm_assignLit hpzn y
          rw [litOcc_perm hpa]
          have hcm := hpzn.subset hcNegF; simp only [List.mem_cons] at hcm
          have hrz : litOcc (assignLit rest_zn y) z.negate = 0 :=
            Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest_zn y z.negate).trans hrzn.le)
          have hcons_le : ∀ (c : Clause ℕ) (G : CNF ℕ),
              litOcc (assignLit (c :: G) y) z.negate ≤ 1 + litOcc (assignLit G y) z.negate := by
            intro c G; rw [assignLit_cons]
            by_cases hyc : y ∈ c
            · simp only [hyc, ↓reduceIte]; omega
            · simp only [hyc, ↓reduceIte]
              cases (c.filter (· ≠ y.negate)).isEmpty
              · simp only [Bool.false_eq_true, ↓reduceIte, litOcc_cons]; split_ifs <;> omega
              · simp only [↓reduceIte]; omega
          rcases hcm with rfl | rfl | hr
          · rw [assignLit_cons]; simp only [hy_cNeg, ↓reduceIte]
            exact (hcons_le d₂ _).trans (by omega)
          · have h1 := hcons_le d₁ (cNeg :: rest_zn)
            have h2 : litOcc (assignLit (cNeg :: rest_zn) y) z.negate = 0 := by
              rw [assignLit_cons]; simp only [hy_cNeg, ↓reduceIte]; exact hrz
            omega
          · exact absurd hzn_in ((litOcc_eq_zero_iff rest_zn z.negate).mp hrzn cNeg hr)
        have hyn_ne_z : y.negate ≠ z := fun e => hy_ne_zn (by rw [← negate_negate y, e])
        have hyn_ne_zn : y.negate ≠ z.negate := fun e => hy_ne_z (negate_inj_ha e)
        by_cases hyn_in : y.negate ∈ c2cl
        · -- c2cl is a 2-clause containing z and y.negate, so filtering y.negate leaves [z]!
          have hc2cl_perm : c2cl.Perm [z, y.negate] := by
            have hp := clause_perm_cons_filter (hF.wf c2cl hc2clF).1 hzc2cl
            have hfl : (c2cl.filter (· ≠ z)).length = 1 := by
              have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
            have hmem : y.negate ∈ c2cl.filter (· ≠ z) :=
              List.mem_filter.mpr ⟨hyn_in, by simp [hyn_ne_z]⟩
            rcases h : c2cl.filter (· ≠ z) with _ | ⟨a, _ | _⟩ <;> rw [h] at hfl hmem hp
            · simp only [List.length_nil] at hfl; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              subst hmem; exact hp
            · simp only [List.length_cons] at hfl; omega
          have hfilt_eq : c2cl.filter (· ≠ y.negate) = [z] := by
            have hfp : (c2cl.filter (· ≠ y.negate)).Perm ([z, y.negate].filter (· ≠ y.negate)) :=
              hc2cl_perm.filter _
            simp only [List.filter_cons, ne_eq, decide_not, hyn_ne_z.symm, decide_false,
              Bool.not_false, ↓reduceIte, decide_true, Bool.not_true, List.filter_nil] at hfp
            exact List.perm_singleton.mp hfp
          have hunit_z : [z] ∈ assignLit F y := mem_assignLit_iff.mpr
            ⟨by simp, c2cl, hc2clF, hy_not_z_clause c2cl hc2clF hzc2cl, hfilt_eq.symm⟩
          have hz_pos : 0 < litOcc (assignLit F y) z :=
            (litOcc_pos_iff _ _).mpr ⟨[z], hunit_z, List.mem_cons_self⟩
          have hu_pos : 1 ≤ unitOcc (assignLit F y) z := by
            have : 0 < unitOcc (assignLit F y) z := by
              simp only [unitOcc_eq_countP, List.countP_pos_iff, decide_eq_true_eq]
              exact ⟨[z], hunit_z, rfl⟩
            omega
          have hlt := hirred.noR2 z hz_pos
          omega
        · -- y.negate ∉ c2cl, so c2cl survives unchanged as a 2-clause, and z becomes (2, 1)!
          have hc2cl_filt : c2cl.filter (· ≠ y.negate) = c2cl :=
            List.filter_eq_self.mpr fun w hw => by
              simp only [ne_eq, decide_eq_true_eq]; rintro rfl; exact hyn_in hw
          have hc2cl_surv : c2cl ∈ assignLit F y := mem_assignLit_iff.mpr
            ⟨(hF.wf c2cl hc2clF).2, c2cl, hc2clF, hy_not_z_clause c2cl hc2clF hzc2cl,
              hc2cl_filt.symm⟩
          have hz_occ2 : litOcc (assignLit F y) z = 2 := by
            obtain ⟨c₁, _, c₂, rest_z, _, _, hzc1, hzc2, hpz', hrz⟩ := extract_two_clauses hev.1.1
            have hpa := perm_assignLit hpz' y
            rw [litOcc_perm hpa, assignLit_cons, assignLit_cons]
            have hc1F : c₁ ∈ F := hpz'.symm.subset List.mem_cons_self
            have hc2F : c₂ ∈ F := hpz'.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
            have h1 : y ∉ c₁ := hy_not_z_clause c₁ hc1F hzc1
            have h2 : y ∉ c₂ := hy_not_z_clause c₂ hc2F hzc2
            have hz1' : z ∈ c₁.filter (· ≠ y.negate) :=
              List.mem_filter.mpr ⟨hzc1, by simp [hyn_ne_z.symm]⟩
            have hz2' : z ∈ c₂.filter (· ≠ y.negate) :=
              List.mem_filter.mpr ⟨hzc2, by simp [hyn_ne_z.symm]⟩
            have hne1 : (c₁.filter (· ≠ y.negate)).isEmpty = false :=
              List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hz1')
            have hne2 : (c₂.filter (· ≠ y.negate)).isEmpty = false :=
              List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hz2')
            simp only [h1, h2, hne1, hne2, Bool.false_eq_true, ↓reduceIte, litOcc_cons, hz1', hz2']
            have hrz' : litOcc (assignLit rest_z y) z = 0 :=
              Nat.eq_zero_of_le_zero ((litOcc_assignLit_le rest_z y z).trans hrz.le)
            omega
          have hzn_pos : 0 < litOcc (assignLit F y) z.negate := hirred.no_pure (by omega)
          have hz_21 : IsIJLiteral (assignLit F y) z 2 1 := ⟨hz_occ2, by omega⟩
          have hge3 := hirred.noR4 z hz_21 c2cl hc2cl_surv hzc2cl
          omega
      rw [hy_def]
      have hd1 : (reduceOnce (assignLit F y) (k - 2)).2 ≤ k - 3 := by
        have := reduceOnce_drop_of_not_irred (k := k - 2) (wellFormedCNF_assignLit hF.wf y) hn
        omega
      refine ⟨?_, validBranchVec_three_two, ?_, .cons hd1 (.cons le_rfl .nil)⟩
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · have hr := reduceOnce_sound (k := k - 2) (wellFormedCNF_assignLit hF.wf y)
          exact ⟨hr.1, hr.2.2.2.1.trans (Nat.le_of_add_right_le (length_assignLit_le F y)),
            fun v hv => mem_vars_assignLit_subset (hr.2.2.2.2 v hv)⟩
        · exact ⟨wellFormedCNF_assignLit hF.wf y.negate,
            Nat.le_of_add_right_le (length_assignLit_le F y.negate),
            fun _ hv => mem_vars_assignLit_subset hv⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        have hbr := yesInstance_branchOnLit_iff F k y
        simp only [branchOnLit_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, hy_22.1, hy_22.2] at hbr
        rw [hbr, (reduceOnce_sound (wellFormedCNF_assignLit hF.wf y)).2.1]

theorem bRule9Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule9Step F k = none) : NoBRule9 F := by
  unfold bRule9Step at h
  cases hf : findLit F (fun z => isEvenedBool F z &&
      F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) with
  | none =>
    intro z hev c hc hzc hlen
    have hbad : ¬ ((isEvenedBool F z &&
        F.any (fun c => decide (c.length = 2 ∧ z ∈ c))) = true) := by
      rw [findLit_eq_none hf z (by have := hev.1.1; omega)]; decide
    simp only [Bool.and_eq_true, isEvenedBool_eq_true, List.any_eq_true, decide_eq_true_eq] at hbad
    exact hbad ⟨hev, c, hc, hlen, hzc⟩
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, isEvenedBool_eq_true] at hpz
    cases hfn : F.find? (fun c => decide (z.negate ∈ c)) with
    | some _ => rw [hfn] at h; simp at h
    | none =>
      obtain ⟨c, hc, hzn⟩ := (litOcc_pos_iff F z.negate).mp (by have := hpz.1.1.2; omega)
      have := List.find?_eq_none.mp hfn c hc
      simp [hzn] at this

/-- **Lemma `br9` (B-Rule 9)**: If an evened `(2, 2)`-literal `z` appears in a 2-clause of an
`R1–R6` irreducible formula `F` (without B5, B7), then branching on a literal `y ≠ z.negate` in a
`z.negate`-clause is not inferior to the `(3, 2)`-branching. -/
theorem lemma_br9 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb5 : NoBRule5 F) (hb7 : NoBRule7 F)
    {z : Literal ℕ} (hev : IsEvened F z) {c : Clause ℕ} (hc : c ∈ F) (hzc : z ∈ c)
    (hlen : c.length = 2) (k : ℕ) :
    ∃ bs, bRule9Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [3, 2] ∧ NotInferior [3, 2] [3, 2] := by
  cases h : bRule9Step F k with
  | none => exact absurd hlen (bRule9Step_none_spec h z hev c hc hzc)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule9Step_sound hF hb5 hb7 h
    exact ⟨bs, rfl, hcb, hvb, le_rfl⟩

/-- After R1–R7 and B1–B9, every literal in a 2-clause is a skewed `(2, 2)`-literal. -/
theorem twoClause_skewed_of_noBRule9 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) (hb3 : NoBRule3 F) (hb4 : NoBRule4 F) (hb7 : NoBRule7 F)
    (hb8 : NoBRule8 F) (hb9 : NoBRule9 F) {c : Clause ℕ} (hc : c ∈ F) (hlen : c.length = 2)
    {z : Literal ℕ} (hzc : z ∈ c) : IsSkewed F z := by
  rcases lit_in_ge2_clause_cases hF.toIsR1to6Irreducible hb1 hb2 hb3 hc (by omega) hzc with
    ⟨h34, hs⟩ | h22
  · exact absurd hlen (hb4 z (by omega) hs.2.1 c hc hzc)
  · rcases skewed_or_evened_of_noBRule1to8 hF hb1 hb2 hb3 hb7 hb8 h22 with hsk | hev
    · exact hsk
    · exact absurd hlen (hb9 z hev c hc hzc)

/-! ### B-Rule 10 (Lemma `br10`) -/

/-- No B-Rule 10 applies to `F`: there are no 2-clauses in `F`. -/
@[expose] def NoBRule10 (F : CNF ℕ) : Prop :=
  ∀ c ∈ F, c.length ≠ 2

/-- Executable B-Rule 10 step: finds a 2-clause `[z, y]`, extracts the two `z.negate`-clauses
`(z̄ C₁), (z̄ C₂)`, and branches with `(y = z = C₁ = C₂ = 0)`, `(y = 0, z = 1)`, and `(y = 1)`. -/
@[expose] def bRule10Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match F.find? (fun c => decide (c.length = 2)) with
  | none => none
  | some [z, y] =>
    match extractClause (fun c => decide (z.negate ∈ c)) F with
    | some (d₁, rest1) =>
      match extractClause (fun c => decide (z.negate ∈ c)) rest1 with
      | some (d₂, _) =>
        let C := ((d₁.filter (· ≠ z.negate)) ++ (d₂.filter (· ≠ z.negate))).eraseDups
        let lits3 := y.negate :: z.negate :: C.map Std.Sat.Literal.negate
        some [(assignLits F lits3, k - satByLits F lits3),
              (assignLits F [y.negate, z], k - satByLits F [y.negate, z]),
              (assignLit F y, k - 2)]
      | none => none
    | none => none
  | some _ => none

theorem bRule10Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb4 : NoBRule4 F) (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F)
    (hb8 : NoBRule8 F) (hb9 : NoBRule9 F) (h : bRule10Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [8, 4, 2] := by
  unfold bRule10Step at h
  cases hfc : F.find? (fun c => decide (c.length = 2)) with
  | none => rw [hfc] at h; cases h
  | some c =>
    rw [hfc] at h; dsimp only at h
    have hcF : c ∈ F := List.mem_of_find?_eq_some hfc
    have hclen : c.length = 2 := by
      have hs := List.find?_some hfc; simp only [decide_eq_true_eq] at hs; exact hs
    rcases c with _ | ⟨z, _ | ⟨y, _ | _⟩⟩ <;> simp at hclen
    dsimp only at h
    have hz_sk : IsSkewed F z := twoClause_skewed_of_noBRule9 hF hb1 hb2 hb3 hb4 hb7 hb8 hb9
      hcF rfl List.mem_cons_self
    have hy_sk : IsSkewed F y := twoClause_skewed_of_noBRule9 hF hb1 hb2 hb3 hb4 hb7 hb8 hb9
      hcF rfl (List.mem_cons_of_mem _ List.mem_cons_self)
    have hzy_ne : z ≠ y := by
      have hnd := (hF.wf [z, y] hcF).1
      simp only [List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
    have hzy_nt : y ≠ z.negate := fun e =>
      hF.no_taut_pair hcF List.mem_cons_self (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨d₁, rest1, d₂, rest_zn, he1, he2, hzd1, hzd2, hpzn, hrzn⟩ :=
      extract_two_clauses hz_sk.1.2
    rw [he1] at h; dsimp only at h
    rw [he2] at h; dsimp only at h
    simp only [Option.some.injEq] at h; subst h
    have hd1F : d₁ ∈ F := hpzn.symm.subset List.mem_cons_self
    have hd2F : d₂ ∈ F := hpzn.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    -- Since y ∈ [z, y] is (2, 2), z's skewed side with singletons MUST be z.negate!
    have hzn_sing : AllOthersSingleton F z.negate := by
      rcases hz_sk.2 with ⟨hzs, _⟩ | ⟨hzns, _⟩
      · exfalso
        have hys := hzs [z, y] hcF List.mem_cons_self y
          (List.mem_cons_of_mem _ List.mem_cons_self) hzy_ne.symm
        have := hy_sk.1.2; have := hys.2.1; omega
      · exact hzns
    set C₁ := d₁.filter (· ≠ z.negate)
    set C₂ := d₂.filter (· ≠ z.negate)
    set C := (C₁ ++ C₂).eraseDups
    set lits3 := y.negate :: z.negate :: C.map Std.Sat.Literal.negate
    have hmemC : ∀ w, w ∈ C ↔ w ∈ C₁ ∨ w ∈ C₂ := fun w => by
      simp [C, List.mem_eraseDups, List.mem_append]
    have hC_sing : ∀ w ∈ C, (litOcc F w = 3 ∨ litOcc F w = 4) ∧ IsSingleton F w := by
      intro w hw
      have hws : IsSingleton F w := by
        rcases (hmemC w).mp hw with h1 | h2
        · exact hzn_sing d₁ hd1F hzd1 w (List.mem_of_mem_filter h1)
            (by simpa using (List.mem_filter.mp h1).2)
        · exact hzn_sing d₂ hd2F hzd2 w (List.mem_of_mem_filter h2)
            (by simpa using (List.mem_filter.mp h2).2)
      have hc := lit_cases_of_noBRule12 hF.toIsR1to6Irreducible hb1 hb2 hws.1
      simp only [isIJLiteral_iff] at hc
      exact ⟨by have := hws.2.1; omega, hws⟩
    have hcons2 : ConsistentLits [y.negate, z] := by
      intro l hl hln
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl hln
      rcases hl with rfl | rfl <;> rcases hln with e | e
      · exact (ne_negate_ha _).symm e
      · rw [negate_negate] at e; exact hzy_ne e.symm
      · exact hzy_ne (negate_inj_ha e)
      · exact (ne_negate_ha _).symm e
    have hC_ne_zy : ∀ w ∈ C, w ≠ z ∧ w ≠ z.negate ∧ w ≠ y ∧ w ≠ y.negate := by
      intro w hw
      have h1 := (hC_sing w hw).2.2.1
      refine ⟨fun e => by rw [e] at h1; have := hz_sk.1.2; omega,
        fun e => by rw [e, negate_negate] at h1; have := hz_sk.1.1; omega,
        fun e => by rw [e] at h1; have := hy_sk.1.2; omega,
        fun e => by rw [e, negate_negate] at h1; have := hy_sk.1.1; omega⟩
    have hC_noComp : ∀ w ∈ C, w.negate ∉ C := fun w hw hwn => by
      have h1 := (hC_sing w hw).1
      have h2 := (hC_sing w.negate hwn).2.2.1
      rw [negate_negate] at h2; omega
    have hcons3 : ConsistentLits lits3 := by
      intro l hl hln
      simp only [lits3, List.mem_cons, List.mem_map] at hl hln
      rcases hl with rfl | rfl | ⟨w₁, hw₁, rfl⟩
      · rcases hln with e | e | ⟨w₂, hw₂, he⟩
        · exact (ne_negate_ha _).symm e
        · rw [negate_negate] at e; exact hzy_nt e
        · rw [negate_negate] at he; exact (hC_ne_zy w₂ hw₂).2.2.2 (by rw [← he, negate_negate])
      · rcases hln with e | e | ⟨w₂, hw₂, he⟩
        · rw [negate_negate] at e; exact hzy_nt (by rw [e, negate_negate])
        · exact (ne_negate_ha _).symm e
        · rw [negate_negate] at he; exact (hC_ne_zy w₂ hw₂).2.1 (by rw [← he, negate_negate])
      · rcases hln with e | e | ⟨w₂, hw₂, he⟩
        · rw [negate_negate] at e; exact (hC_ne_zy w₁ hw₁).2.2.2 e
        · rw [negate_negate] at e; exact (hC_ne_zy w₁ hw₁).2.1 e
        · rw [negate_negate] at he; exact hC_noComp w₂ hw₂ (he ▸ hw₁)
    -- Drop for (B2): [y.negate, z] satisfies 4 clauses (no z-clause contains y.negate by B5!)
    have hsat2_ge4 : 4 ≤ satByLits F [y.negate, z] := by
      have hy_deg4 : varDeg F y.1 = 4 := by
        rw [varDeg_eq_litOcc_add_negate (z := y), hy_sk.1.1, hy_sk.1.2]
      have hdisj : ∀ d ∈ F, y.negate ∈ d → z ∉ d := by
        intro d hd hyd hzd
        obtain ⟨e₁, _, e₂, rest_z, _, _, hze1, hze2, hpz, hrz⟩ := extract_two_clauses hz_sk.1.1
        have hpair : ∀ c ∈ F, z ∈ c → c = e₁ ∨ c = e₂ := fun c hc hzc => by
          have hcm := hpz.subset hc; simp only [List.mem_cons] at hcm
          rcases hcm with rfl | rfl | hr
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hzc ((litOcc_eq_zero_iff rest_z z).mp hrz c hr)
        have hne_d : d ≠ [z, y] := fun e => by
          rw [e] at hyd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hyd
          rcases hyd with h | h
          · exact hzy_nt (by rw [← h, negate_negate])
          · exact (ne_negate_ha y).symm h
        rcases hpair [z, y] hcF List.mem_cons_self with heq1 | heq1 <;>
          rcases hpair d hd hzd with heq2 | heq2
        · exact hne_d (heq2.trans heq1.symm)
        · exact hb5 z hz_sk.1 e₁ e₂ rest_z hpz hze1 hze2 y
            (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self) y.negate (heq2 ▸ hyd)
            hzy_ne.symm rfl hy_deg4
        · exact hb5 z hz_sk.1 e₁ e₂ rest_z hpz hze1 hze2 y.negate (heq2 ▸ hyd) y
            (heq1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            (fun e => hzy_nt (by rw [← e, negate_negate])) rfl hy_deg4
        · exact hne_d (heq2.trans heq1.symm)
      have hsum : ∀ G : CNF ℕ, (∀ d ∈ G, y.negate ∈ d → z ∉ d) →
          satByLits G [y.negate, z] = litOcc G y.negate + litOcc G z := by
        intro G hG
        induction G with
        | nil => simp [satByLits_eq_countP, litOcc_nil]
        | cons d r ih =>
          have ihr := ih fun e he => hG e (List.mem_cons_of_mem _ he)
          simp only [satByLits_eq_countP, litOcc_eq_countP, List.countP_cons, List.any_cons,
            List.any_nil,
            Bool.or_false] at ihr ⊢
          by_cases h1 : y.negate ∈ d
          · have h2 : z ∉ d := hG d List.mem_cons_self h1
            simp only [h1, h2, decide_true, decide_false, Bool.true_or, ↓reduceIte,
              Bool.false_eq_true]; omega
          · by_cases h2 : z ∈ d
            · simp only [h1, h2, decide_false, decide_true, Bool.false_or, ↓reduceIte,
                Bool.false_eq_true]; omega
            · simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              omega
      rw [hsum F hdisj, hy_sk.1.2, hz_sk.1.1]
    -- Drop for (B3): 4 distinct singletons in C give ≥ 4 unit clauses, plus 4 non-unit clauses!
    have hsat3_ge8 : 8 ≤ satByLits F lits3 := by
      have hzn_22 : IsIJLiteral F z.negate 2 2 :=
        ⟨hz_sk.1.2, by rw [negate_negate]; exact hz_sk.1.1⟩
      have hlen_C1 : 2 ≤ C₁.length := by
        have hge2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hzn_22 hd1F hzd1
        have hp := clause_perm_cons_filter (hF.wf d₁ hd1F).1 hzd1
        have hfl_pos : 0 < C₁.length := by
          have hl := hp.length_eq; rw [List.length_cons] at hl
          change d₁.length = C₁.length + 1 at hl; omega
        obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hfl_pos
        have hws := hC_sing w ((hmemC w).mpr (Or.inl hw))
        have h3 := singleton_clause_ge_three hF.toIsR1to6Irreducible hb4 (by omega) hws.2.2.1
          hd1F (List.mem_of_mem_filter hw)
        have hl := hp.length_eq; rw [List.length_cons] at hl
        change d₁.length = C₁.length + 1 at hl; omega
      have hlen_C2 : 2 ≤ C₂.length := by
        have hge2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hzn_22 hd2F hzd2
        have hp := clause_perm_cons_filter (hF.wf d₂ hd2F).1 hzd2
        have hfl_pos : 0 < C₂.length := by
          have hl := hp.length_eq; rw [List.length_cons] at hl
          change d₂.length = C₂.length + 1 at hl; omega
        obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hfl_pos
        have hws := hC_sing w ((hmemC w).mpr (Or.inr hw))
        have h3 := singleton_clause_ge_three hF.toIsR1to6Irreducible hb4 (by omega) hws.2.2.1
          hd2F (List.mem_of_mem_filter hw)
        have hl := hp.length_eq; rw [List.length_cons] at hl
        change d₂.length = C₂.length + 1 at hl; omega
      have hC_ge4 : 4 ≤ C.length := by
        have hnd1 : C₁.Nodup := (hF.wf d₁ hd1F).1.filter _
        have hnd2 : C₂.Nodup := (hF.wf d₂ hd2F).1.filter _
        have hdisj12 : ∀ a ∈ C₁, ∀ b ∈ C₂, a ≠ b := fun a ha b hb e =>
          hb6 z.negate hzn_22 d₁ d₂ rest_zn hpzn hzd1 hzd2 a (List.mem_of_mem_filter ha)
            (by simpa using (List.mem_filter.mp ha).2) (List.mem_of_mem_filter (e ▸ hb))
        have hnd12 : (C₁ ++ C₂).Nodup := List.nodup_append.mpr ⟨hnd1, hnd2, hdisj12⟩
        have hle : (C₁ ++ C₂).length ≤ C.length := length_le_of_nodup_subset hnd12 fun x hx =>
          List.mem_eraseDups.mpr hx
        rw [List.length_append] at hle; omega
      -- Split F into unit clauses (length = 1) and non-unit clauses (length ≥ 2)
      have hsplit_sat : ∀ G : CNF ℕ,
          (G.filter (fun d => decide (d.length = 1 ∧ lits3.any (fun l => decide (l ∈ d))))).length +
          (G.filter (fun d => decide (d.length ≠ 1 ∧ lits3.any (fun l => decide (l ∈ d))))).length =
          satByLits G lits3 := by
        intro G
        induction G with
        | nil => simp [satByLits_eq_countP]
        | cons d r ih =>
          simp only [satByLits_eq_countP, List.filter_cons, List.countP_cons] at ih ⊢
          by_cases h1 : d.length = 1 <;> by_cases h2 : lits3.any (fun l => decide (l ∈ d)) = true
          · rw [decide_eq_true ⟨h1, h2⟩, decide_eq_false (fun hc => hc.1 h1), h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · rw [decide_eq_false (fun hc => h2 hc.2), decide_eq_false (fun hc => h2 hc.2),
              Bool.eq_false_iff.mpr h2]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · rw [decide_eq_false (fun hc => h1 hc.1), decide_eq_true ⟨h1, h2⟩, h2]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · rw [decide_eq_false (fun hc => h2 hc.2), decide_eq_false (fun hc => h2 hc.2),
              Bool.eq_false_iff.mpr h2]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hunits_ge4 : 4 ≤ (F.filter (fun d =>
          decide (d.length = 1 ∧ lits3.any (fun l => decide (l ∈ d))))).length := by
        have hnd_u : (C.map (fun w => [w.negate])).Nodup :=
          (List.nodup_eraseDups _).map fun a b h => by
            simp only [List.cons.injEq, and_true] at h; exact negate_inj_ha h
        have hsub_u : ∀ d ∈ C.map (fun w => [w.negate]),
            d ∈ F.filter (fun d =>
              decide (d.length = 1 ∧ lits3.any (fun l => decide (l ∈ d)))) := by
          intro d hd
          obtain ⟨w, hwC, rfl⟩ := List.mem_map.mp hd
          refine List.mem_filter.mpr ⟨(hC_sing w hwC).2.2.2, decide_eq_true ⟨rfl, ?_⟩⟩
          exact List.any_eq_true.mpr ⟨w.negate,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hwC, rfl⟩)),
            by simp⟩
        have hle := length_le_of_nodup_subset hnd_u hsub_u
        rw [List.length_map] at hle; omega
      have hnonunit_ge4 : 4 ≤ (F.filter (fun d =>
          decide (d.length ≠ 1 ∧ lits3.any (fun l => decide (l ∈ d))))).length := by
        -- All 2 y.negate-clauses and 2 z.negate-clauses are disjoint and have length ≥ 2!
        have hdisj_yn_zn : ∀ d ∈ F, y.negate ∈ d → z.negate ∉ d := fun d hd hyd hzd => by
          have hyns := hzn_sing d hd hzd y.negate hyd
            (fun e => hzy_ne (negate_inj_ha e).symm)
          have := hy_sk.1.1; have := hyns.2.1; rw [negate_negate] at this; omega
        have hyn_22 : IsIJLiteral F y.negate 2 2 :=
          ⟨hy_sk.1.2, by rw [negate_negate]; exact hy_sk.1.1⟩
        have hcnt : ∀ G : CNF ℕ, (∀ d ∈ G, d ∈ F) →
            litOcc G y.negate + litOcc G z.negate ≤
            (G.filter (fun d =>
              decide (d.length ≠ 1 ∧ lits3.any (fun l => decide (l ∈ d))))).length := by
          intro G hGF
          induction G with
          | nil => simp [litOcc_nil]
          | cons d r ih =>
            have ihr := ih fun e he => hGF e (List.mem_cons_of_mem _ he)
            have hdF : d ∈ F := hGF d List.mem_cons_self
            simp only [litOcc_eq_countP, List.countP_cons, List.filter_cons] at ihr ⊢
            by_cases h1 : y.negate ∈ d
            · have h2 : z.negate ∉ d := hdisj_yn_zn d hdF h1
              have hlen : d.length ≠ 1 := by
                have := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hyn_22 hdF h1; omega
              have hany : lits3.any (fun l => decide (l ∈ d)) = true :=
                List.any_eq_true.mpr ⟨y.negate, List.mem_cons_self, decide_eq_true h1⟩
              have hcond :
                  decide (d.length ≠ 1 ∧ lits3.any (fun l => decide (l ∈ d)) = true) = true :=
                decide_eq_true ⟨hlen, hany⟩
              simp only [h1, h2, hcond, decide_true, decide_false, ↓reduceIte,
                Bool.false_eq_true, List.length_cons]
              omega
            · by_cases h2 : z.negate ∈ d
              · have hlen : d.length ≠ 1 := by
                  have := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 hzn_22 hdF h2; omega
                have hany : lits3.any (fun l => decide (l ∈ d)) = true :=
                  List.any_eq_true.mpr
                    ⟨z.negate, List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true h2⟩
                have hcond :
                    decide (d.length ≠ 1 ∧ lits3.any (fun l => decide (l ∈ d)) = true) = true :=
                  decide_eq_true ⟨hlen, hany⟩
                simp only [h1, h2, hcond, decide_true, decide_false, ↓reduceIte,
                  Bool.false_eq_true, List.length_cons]
                omega
              · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
                cases decide (d.length ≠ 1 ∧ lits3.any (fun l => decide (l ∈ d)) = true)
                · simp only [Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [↓reduceIte, List.length_cons]; omega
        have h4 := hcnt F fun _ hd => hd
        rw [hy_sk.1.2, hz_sk.1.2] at h4; omega
      have hsp := hsplit_sat F; omega
    -- Assemble ChildrenBounded and ValidBranching [8, 4, 2]
    refine ⟨?_, validBranchVec_eight_four_two, ?_,
      .cons (by omega) (.cons (by omega) (.cons le_rfl .nil))⟩
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨wellFormedCNF_assignLits hF.wf lits3, length_assignLits_le F lits3,
          fun _ hv => mem_vars_assignLits_subset hv⟩
      · exact ⟨wellFormedCNF_assignLits hF.wf [y.negate, z], length_assignLits_le F _,
          fun _ hv => mem_vars_assignLits_subset hv⟩
      · exact ⟨wellFormedCNF_assignLit hF.wf y,
          Nat.le_of_add_right_le (length_assignLit_le F y),
          fun _ hv => mem_vars_assignLit_subset hv⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      have hy2 : litOcc F y = 2 := hy_sk.1.1
      rw [yesInstance_assignLits_iff F hcons3, yesInstance_assignLits_iff F hcons2, ← hy2,
        yesInstance_assignLit_iff]
      constructor
      · rintro ⟨σ, hσ⟩
        by_cases hy_t : Literal.eval σ y = true
        · exact Or.inr (Or.inr ⟨σ, hy_t, hσ⟩)
        · have hyn_t : Literal.eval σ y.negate = true := by
            rw [Literal.eval_negate, Bool.eq_false_iff.mpr hy_t]; rfl
          by_cases hz_t : Literal.eval σ z = true
          · right; left
            refine ⟨σ, fun l hl => ?_, hσ⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl <;> assumption
          · have hzn_t : Literal.eval σ z.negate = true := by
              rw [Literal.eval_negate, Bool.eq_false_iff.mpr hz_t]; rfl
            by_cases hall : ∀ w ∈ C, Literal.eval σ w = false
            · left
              refine ⟨σ, fun l hl => ?_, hσ⟩
              simp only [lits3, List.mem_cons, List.mem_map] at hl
              rcases hl with rfl | rfl | ⟨w, hw, rfl⟩
              · exact hyn_t
              · exact hzn_t
              · rw [Literal.eval_negate, hall w hw]; rfl
            · push Not at hall
              obtain ⟨w, hwC, hwt'⟩ := hall
              have hwt : Literal.eval σ w = true := by cases h : Literal.eval σ w <;> simp_all
              -- Flip z from 0 to 1: [z, y] becomes satisfied (+1), d₁ (or d₂) stays satisfied
              -- via w, and at most the other z.negate-clause becomes unsatisfied (-1)!
              right; left
              have hy_ne_var : y.1 ≠ z.1 := by
                intro he
                rcases y with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only at he; subst he
                cases b₁ <;> cases b₂ <;> [exact hzy_ne rfl; exact hzy_nt rfl;
                  exact hzy_nt rfl; exact hzy_ne rfl]
              have hw_ne_var : w.1 ≠ z.1 := by
                intro he
                have hnz := hC_ne_zy w hwC
                rcases w with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only at he; subst he
                cases b₁ <;> cases b₂ <;> [exact hnz.1 rfl; exact hnz.2.1 rfl;
                  exact hnz.2.1 rfl; exact hnz.1 rfl]
              refine ⟨setLit σ z, fun l hl => ?_, hσ.trans ?_⟩
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · rw [Literal.eval_eq_true_iff,
                    setLit_eq_of_ne σ (show y.negate.1 ≠ z.1 from hy_ne_var),
                    ← Literal.eval_eq_true_iff]
                  exact hyn_t
                · exact eval_setLit_self σ l
              · have hc_rest : [z, y] ∈ rest_zn := by
                  have hcm := hpzn.subset hcF; simp only [List.mem_cons] at hcm
                  rcases hcm with h1 | h2 | hr
                  · exact absurd (h1 ▸ hzd1) (by simp [ne_negate_ha z |>.symm, hzy_nt.symm])
                  · exact absurd (h2 ▸ hzd2) (by simp [ne_negate_ha z |>.symm, hzy_nt.symm])
                  · exact hr
                obtain ⟨l₁, l₂, hsp⟩ := List.append_of_mem hc_rest
                have hperm' : F.Perm (d₁ :: d₂ :: [z, y] :: (l₁ ++ l₂)) :=
                  hpzn.trans ((((List.perm_middle (l₁ := l₁) (l₂ := l₂) (a := [z, y])).symm.trans
                    (by rw [hsp])).symm.cons d₂).cons d₁)
                have hother_zn : litOcc (l₁ ++ l₂) z.negate = 0 := by
                  rw [hsp, litOcc_append, litOcc_cons] at hrzn
                  rw [litOcc_append]; omega
                have hother_ge : satCount σ (l₁ ++ l₂) ≤ satCount (setLit σ z) (l₁ ++ l₂) := by
                  have := satCount_setLit_add_litOcc_negate σ (l₁ ++ l₂) z
                  rw [hother_zn] at this; omega
                have hc_false : Clause.eval σ [z, y] = false := by
                  simp [Bool.eq_false_iff.mpr hz_t, Bool.eq_false_iff.mpr hy_t]
                have hc_true : Clause.eval (setLit σ z) [z, y] = true := by
                  simp [eval_setLit_self σ z]
                have hw_sat : ∀ d : Clause ℕ, w ∈ d → Clause.eval (setLit σ z) d = true :=
                  fun d hwd => (Clause.eval_eq_true_iff _ _).mpr ⟨w, hwd, by
                    rw [setLit_eq_of_ne σ hw_ne_var]
                    exact (Literal.eval_eq_true_iff σ w).mp hwt⟩
                rw [satCount_perm hperm' σ, satCount_perm hperm' (setLit σ z),
                  satCount_cons, satCount_cons, satCount_cons,
                  satCount_cons, satCount_cons, satCount_cons, hc_false, hc_true]
                have hle1 : (if Clause.eval σ d₁ = true then 1 else 0) ≤ 1 := by
                  split_ifs <;> omega
                have hle2 : (if Clause.eval σ d₂ = true then 1 else 0) ≤ 1 := by
                  split_ifs <;> omega
                rcases (hmemC w).mp hwC with hw1 | hw2
                · have hd1_t := hw_sat d₁ (List.mem_of_mem_filter hw1)
                  simp only [hd1_t, Bool.false_eq_true, ↓reduceIte]; omega
                · have hd2_t := hw_sat d₂ (List.mem_of_mem_filter hw2)
                  simp only [hd2_t, Bool.false_eq_true, ↓reduceIte]; omega
      · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩

theorem bRule10Step_none_spec {F : CNF ℕ} {k : ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) (hb3 : NoBRule3 F) (hb4 : NoBRule4 F) (hb7 : NoBRule7 F)
    (hb8 : NoBRule8 F) (hb9 : NoBRule9 F) (h : bRule10Step F k = none) : NoBRule10 F := by
  unfold bRule10Step at h
  cases hfc : F.find? (fun c => decide (c.length = 2)) with
  | none =>
    intro c hc hlen
    have := List.find?_eq_none.mp hfc c hc
    simp [hlen] at this
  | some c =>
    rw [hfc] at h; dsimp only at h
    have hcF : c ∈ F := List.mem_of_find?_eq_some hfc
    have hclen : c.length = 2 := by
      have hs := List.find?_some hfc; simp only [decide_eq_true_eq] at hs; exact hs
    rcases c with _ | ⟨z, _ | ⟨y, _ | _⟩⟩ <;> simp at hclen
    dsimp only at h
    have hz_sk := twoClause_skewed_of_noBRule9 hF hb1 hb2 hb3 hb4 hb7 hb8 hb9
      hcF rfl List.mem_cons_self
    obtain ⟨d₁, rest1, d₂, _, he1, he2, _, _, _, _⟩ := extract_two_clauses hz_sk.1.2
    rw [he1] at h; dsimp only at h
    rw [he2] at h; simp at h

/-- **Lemma `br10` (B-Rule 10)**: Any 2-clause in an irreducible formula `F` without B-Rules 1–9
admits an `(8, 4, 2)`-branching, which is not inferior to `(3, 2)`. -/
theorem lemma_br10 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb4 : NoBRule4 F) (hb5 : NoBRule5 F) (hb6 : NoBRule6 F)
    (hb7 : NoBRule7 F) (hb8 : NoBRule8 F) (hb9 : NoBRule9 F)
    {c : Clause ℕ} (hc : c ∈ F) (hlen : c.length = 2) (k : ℕ) :
    ∃ bs, bRule10Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [8, 4, 2] ∧ NotInferior [8, 4, 2] [3, 2] := by
  cases h : bRule10Step F k with
  | none =>
    exact absurd hlen (bRule10Step_none_spec hF hb1 hb2 hb3 hb4 hb7 hb8 hb9 h c hc)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule10Step_sound hF hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 h
    refine ⟨bs, rfl, hcb, hvb, ?_⟩
    rw [notInferior_iff, branchingRoot_eight_four_two]

/-! ### B-Rule 11 (Lemma `br11`) and elimination of all skewed `(2, 2)`-literals -/

/-- No B-Rule 11 applies to `F`: no clause contains a `(2, 2)`-literal `z` together with a skewed
`(2, 2)`-literal `y ≠ z`. -/
@[expose] def NoBRule11 (F : CNF ℕ) : Prop :=
  ∀ z : Literal ℕ, IsIJLiteral F z 2 2 → ∀ c ∈ F, z ∈ c → ∀ y ∈ c, y ≠ z → ¬ IsSkewed F y

/-- Executable B-Rule 11 step: finds a `(2, 2)`-literal `z` sharing a clause `(z y C₁)` with a
skewed `(2, 2)`-literal `y ≠ z`, and branches with `(z = 1, y C₁ = 0)`, `(z = 1, C₂ = 0)`, and
`(z = 0)`. -/
@[expose] def bRule11Step (F : CNF ℕ) (k : ℕ) : Option (List (CNF ℕ × ℕ)) :=
  match findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      F.any (fun c => decide (z ∈ c) &&
        c.any (fun y => decide (y ≠ z) && isSkewedBool F y))) with
  | none => none
  | some z =>
    match extractClause (fun c => decide (z ∈ c)) F with
    | some (c₁, rest1) =>
      match extractClause (fun c => decide (z ∈ c)) rest1 with
      | some (c₂, _) =>
        let (a, b) :=
          if c₁.any (fun y => decide (y ≠ z) && isSkewedBool F y) then (c₁, c₂) else (c₂, c₁)
        let lits2 := z :: (a.filter (· ≠ z)).map Std.Sat.Literal.negate
        let lits3 := z :: (b.filter (· ≠ z)).map Std.Sat.Literal.negate
        some [(assignLits F lits2, k - satByLits F lits2),
              (assignLits F lits3, k - satByLits F lits3),
              (assignLit F z.negate, k - 2)]
      | none => none
    | none => none

/-- Helper: given two distinct `(2, 2)`-literals `u, v` neither of whose negations appear in
`c₁` or `c₂` (with `F.Perm (c₁ :: c₂ :: rest)`), if B-Rule 6 does not apply then at least 3 clauses
in `rest` contain `u.negate` or `v.negate`. -/
theorem union_twoTwo_neg_ge_three {F rest : CNF ℕ} {c₁ c₂ : Clause ℕ} {u v : Literal ℕ}
    (hb6 : NoBRule6 F) (hperm : F.Perm (c₁ :: c₂ :: rest))
    (hu : IsIJLiteral F u 2 2) (hv : IsIJLiteral F v 2 2) (huv : u ≠ v)
    (hu1 : u.negate ∉ c₁) (hu2 : u.negate ∉ c₂) (hv1 : v.negate ∉ c₁) (hv2 : v.negate ∉ c₂) :
    3 ≤ (rest.filter (fun d => decide (u.negate ∈ d ∨ v.negate ∈ d))).length := by
  have hur : litOcc rest u.negate = 2 := by
    have := litOcc_perm hperm u.negate; rw [litOcc_cons, litOcc_cons] at this
    simp only [hu1, hu2, ↓reduceIte] at this; have := hu.2; omega
  have hvr : litOcc rest v.negate = 2 := by
    have := litOcc_perm hperm v.negate; rw [litOcc_cons, litOcc_cons] at this
    simp only [hv1, hv2, ↓reduceIte] at this; have := hv.2; omega
  obtain ⟨e₁, _, e₂, rest_u, _, _, hue1, hue2, hpu, hru⟩ := extract_two_clauses hur
  have hperm_u : F.Perm (e₁ :: e₂ :: (c₁ :: c₂ :: rest_u)) := by
    have h1 : (c₁ :: c₂ :: rest).Perm (c₁ :: c₂ :: e₁ :: e₂ :: rest_u) := (hpu.cons c₂).cons c₁
    have h2 : (c₁ :: c₂ :: e₁ :: e₂ :: rest_u).Perm (e₁ :: e₂ :: c₁ :: c₂ :: rest_u) := by
      have s1 := List.perm_middle (l₁ := [c₁, c₂]) (l₂ := e₂ :: rest_u) (a := e₁)
      have s2 := List.perm_middle (l₁ := [c₁, c₂]) (l₂ := rest_u) (a := e₂)
      exact s1.trans (s2.cons e₁)
    exact hperm.trans (h1.trans h2)
  have hun : IsIJLiteral F u.negate 2 2 := ⟨hu.2, by rw [negate_negate]; exact hu.1⟩
  have hnot_both : ¬ (v.negate ∈ e₁ ∧ v.negate ∈ e₂) := fun ⟨h1, h2⟩ =>
    hb6 u.negate hun e₁ e₂ (c₁ :: c₂ :: rest_u) hperm_u hue1 hue2 v.negate h1
      (fun e => huv (negate_inj_ha e).symm) h2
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

theorem bRule11Step_sound {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F) (hb3 : NoBRule3 F)
    (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb10 : NoBRule10 F) (h : bRule11Step F k = some bs) :
    ChildrenBounded F bs ∧ ValidBranching F k bs [6, 5, 2] := by
  unfold bRule11Step at h
  cases hf : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      F.any (fun c => decide (z ∈ c) &&
        c.any (fun y => decide (y ≠ z) && isSkewedBool F y))) with
  | none => rw [hf] at h; cases h
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, isSkewedBool_eq_true] at hpz
    obtain ⟨⟨hz1, hz2⟩, c_sk, hc_skF, hzc_sk, y₀, hy₀_c, hy₀_ne, hy₀_sk⟩ := hpz
    obtain ⟨c₁, rest1, c₂, rest, he1, he2, hzc1, hzc2, hperm, hrest_z⟩ := extract_two_clauses hz1
    rw [he1] at h; dsimp only at h
    rw [he2] at h; dsimp only at h
    -- Normalize to (a, b) where a contains a skewed y ≠ z
    have hcore : ∀ (a b : Clause ℕ), F.Perm (a :: b :: rest) → z ∈ a → z ∈ b →
        (∃ y ∈ a, y ≠ z ∧ IsSkewed F y) →
        let lits2 := z :: (a.filter (· ≠ z)).map Std.Sat.Literal.negate
        let lits3 := z :: (b.filter (· ≠ z)).map Std.Sat.Literal.negate
        ChildrenBounded F
          [(assignLits F lits2, k - satByLits F lits2),
           (assignLits F lits3, k - satByLits F lits3),
           (assignLit F z.negate, k - 2)] ∧
        ValidBranching F k
          [(assignLits F lits2, k - satByLits F lits2),
           (assignLits F lits3, k - satByLits F lits3),
           (assignLit F z.negate, k - 2)] [6, 5, 2] := by
      intro a b hpm hza hzb ⟨y, hya, hy_ne, hy_sk⟩
      set C₁ := a.filter (· ≠ z)
      set C₂ := b.filter (· ≠ z)
      set lits2 := z :: C₁.map Std.Sat.Literal.negate
      set lits3 := z :: C₂.map Std.Sat.Literal.negate
      have haF : a ∈ F := hpm.symm.subset List.mem_cons_self
      have hbF : b ∈ F := hpm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      have hz_all22 : AllOthersTwoTwo F z := by
        rcases allOthers_singleton_or_twoTwo hF.toIsR1to6Irreducible hb1 hb2 hb3 hb7 hb8
            ⟨hz1, hz2⟩ with hzs | hz22
        · exfalso
          have := (hzs a haF hza y hya hy_ne).2.1
          have := hy_sk.1.2; omega
        · exact hz22
      have hlen_a : 3 ≤ a.length := by
        have h2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 ⟨hz1, hz2⟩ haF hza
        have hne2 := hb10 a haF; omega
      have hlen_b : 3 ≤ b.length := by
        have h2 := twoTwo_clause_ge_two hF.toIsR1to6Irreducible hb7 ⟨hz1, hz2⟩ hbF hzb
        have hne2 := hb10 b hbF; omega
      have hlen_C1 : 2 ≤ C₁.length := by
        have hp := clause_perm_cons_filter (hF.wf a haF).1 hza
        have hl := hp.length_eq; rw [List.length_cons] at hl
        change a.length = C₁.length + 1 at hl; omega
      have hlen_C2 : 2 ≤ C₂.length := by
        have hp := clause_perm_cons_filter (hF.wf b hbF).1 hzb
        have hl := hp.length_eq; rw [List.length_cons] at hl
        change b.length = C₂.length + 1 at hl; omega
      have hcons_clause : ∀ d ∈ F, z ∈ d →
          ConsistentLits (z :: (d.filter (· ≠ z)).map Std.Sat.Literal.negate) := by
        intro d hd hzd l hl hln
        have hne : ∀ w ∈ d.filter (· ≠ z), w ≠ z := fun w hw => by
          simpa using (List.mem_filter.mp hw).2
        simp only [List.mem_cons, List.mem_map] at hl hln
        rcases hl with rfl | ⟨w₁, hw₁, rfl⟩
        · rcases hln with e | ⟨w₂, hw₂, he⟩
          · exact (ne_negate_ha _).symm e
          · exact hne w₂ hw₂ (negate_inj_ha he)
        · rcases hln with e | ⟨w₂, hw₂, he⟩
          · rw [negate_negate] at e
            exact hne w₁ hw₁ e
          · rw [negate_negate] at he
            exact hF.no_taut_pair hd (List.mem_of_mem_filter hw₂)
              (he ▸ List.mem_of_mem_filter hw₁)
      have hcons2 := hcons_clause a haF hza
      have hcons3 := hcons_clause b hbF hzb
      -- Helper: for any w ∈ C₁ ∪ C₂, w is (2, 2) and w.negate ∉ a and w.negate ∉ b
      have hneg_not_ab : ∀ w, (w ∈ C₁ ∨ w ∈ C₂) →
          IsIJLiteral F w 2 2 ∧ w.negate ∉ a ∧ w.negate ∉ b := by
        intro w hw
        have hw22 : IsIJLiteral F w 2 2 := by
          rcases hw with h1 | h2
          · exact hz_all22 a haF hza w (List.mem_of_mem_filter h1)
              (by simpa using (List.mem_filter.mp h1).2)
          · exact hz_all22 b hbF hzb w (List.mem_of_mem_filter h2)
              (by simpa using (List.mem_filter.mp h2).2)
        have hw_deg4 : varDeg F w.1 = 4 := by
          rw [varDeg_eq_litOcc_add_negate (z := w), hw22.1, hw22.2]
        refine ⟨hw22, ?_, ?_⟩
        · rcases hw with h1 | h2
          · exact hF.no_taut_pair haF (List.mem_of_mem_filter h1)
          · intro hma
            exact hb5 z ⟨hz1, hz2⟩ a b rest hpm hza hzb w.negate hma w
              (List.mem_of_mem_filter h2)
              (fun e => hF.no_taut_pair hbF hzb
                (by rw [← e, negate_negate]; exact List.mem_of_mem_filter h2))
              rfl hw_deg4
        · rcases hw with h1 | h2
          · intro hmb
            exact hb5 z ⟨hz1, hz2⟩ a b rest hpm hza hzb w (List.mem_of_mem_filter h1) w.negate hmb
              (by simpa using (List.mem_filter.mp h1).2) rfl hw_deg4
          · exact hF.no_taut_pair hbF (List.mem_of_mem_filter h2)
      -- Drop for (B2): 6 ≤ satByLits F lits2
      have hsat2_ge6 : 6 ≤ satByLits F lits2 := by
        have hy_C1 : y ∈ C₁ := List.mem_filter.mpr ⟨hya, by simp [hy_ne]⟩
        have hndC1 : C₁.Nodup := (hF.wf a haF).1.filter _
        have hex_y1 : ∃ y₁ ∈ C₁, y₁ ≠ y := by
          have hp := clause_perm_cons_filter hndC1 hy_C1
          have hfl : 0 < (C₁.filter (· ≠ y)).length := by
            have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
          obtain ⟨y₁, hy₁⟩ := List.exists_mem_of_length_pos hfl
          exact ⟨y₁, List.mem_of_mem_filter hy₁, by simpa using (List.mem_filter.mp hy₁).2⟩
        obtain ⟨y₁, hy1_C1, hy1_ne_y⟩ := hex_y1
        obtain ⟨hy1_22, hy1n_a, hy1n_b⟩ := hneg_not_ab y₁ (Or.inl hy1_C1)
        obtain ⟨_, hyn_a, hyn_b⟩ := hneg_not_ab y (Or.inl hy_C1)
        -- Since z ∈ a is (2, 2) and y is skewed, AllOthersSingleton F y.negate holds!
        have hyn_sing : AllOthersSingleton F y.negate := by
          rcases hy_sk.2 with ⟨hys, _⟩ | ⟨hyns, _⟩
          · exfalso
            have := (hys a haF hya z hza hy_ne.symm).2.1
            have := hz2; omega
          · exact hyns
        -- Therefore y.negate and y₁.negate never co-occur in any clause of F!
        have hdisj_yy1 : ∀ d ∈ rest, y.negate ∈ d → y₁.negate ∉ d := fun d hd hyd hy1d => by
          have hdF : d ∈ F :=
            hpm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd))
          have hne : y₁.negate ≠ y.negate := fun e => hy1_ne_y (negate_inj_ha e)
          have := (hyn_sing d hdF hyd y₁.negate hy1d hne).2.1
          rw [negate_negate] at this; have := hy1_22.1; omega
        have hr_yn : litOcc rest y.negate = 2 := by
          have := litOcc_perm hpm y.negate; rw [litOcc_cons, litOcc_cons] at this
          simp only [hyn_a, hyn_b, ↓reduceIte] at this; have := hy_sk.1.2; omega
        have hr_y1n : litOcc rest y₁.negate = 2 := by
          have := litOcc_perm hpm y₁.negate; rw [litOcc_cons, litOcc_cons] at this
          simp only [hy1n_a, hy1n_b, ↓reduceIte] at this; have := hy1_22.2; omega
        have hrest_ge4 : 4 ≤ satByLits rest lits2 := by
          have hle : ∀ G : CNF ℕ, (∀ d ∈ G, y.negate ∈ d → y₁.negate ∉ d) →
              litOcc G y.negate + litOcc G y₁.negate ≤ satByLits G lits2 := by
            intro G hG
            induction G with
            | nil => simp [litOcc_nil, satByLits_eq_countP]
            | cons d r ih =>
              have ihr := ih fun e he => hG e (List.mem_cons_of_mem _ he)
              simp only [litOcc_eq_countP, satByLits_eq_countP, List.countP_cons] at ihr ⊢
              by_cases h1 : y.negate ∈ d
              · have h2 : y₁.negate ∉ d := hG d List.mem_cons_self h1
                have ha : lits2.any (fun l => decide (l ∈ d)) = true :=
                  List.any_eq_true.mpr ⟨y.negate,
                    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy_C1, rfl⟩), decide_eq_true h1⟩
                simp only [h1, h2, ha, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
                omega
              · by_cases h2 : y₁.negate ∈ d
                · have ha : lits2.any (fun l => decide (l ∈ d)) = true :=
                    List.any_eq_true.mpr ⟨y₁.negate,
                      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y₁, hy1_C1, rfl⟩),
                      decide_eq_true h2⟩
                  simp only [h1, h2, ha, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]
                  omega
                · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
                  split_ifs <;> omega
          have := hle rest hdisj_yy1; omega
        have hsp : satByLits F lits2 = satByLits (a :: b :: rest) lits2 := hpm.countP_eq _
        rw [hsp]
        have hs1 : lits2.any (fun l => decide (l ∈ a)) = true :=
          List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hza⟩
        have hs2 : lits2.any (fun l => decide (l ∈ b)) = true :=
          List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hzb⟩
        simp only [satByLits_eq_countP, List.countP_cons, hs1, hs2, ↓reduceIte] at hrest_ge4 ⊢
        omega
      -- Drop for (B3): 5 ≤ satByLits F lits3 (via union_twoTwo_neg_ge_three!)
      have hsat3_ge5 : 5 ≤ satByLits F lits3 := by
        rcases hC2 : C₂ with _ | ⟨u, _ | ⟨v, t⟩⟩
        · rw [hC2] at hlen_C2; simp at hlen_C2
        · rw [hC2] at hlen_C2; simp at hlen_C2
        · have hu_C2 : u ∈ C₂ := by rw [hC2]; exact List.mem_cons_self
          have hv_C2 : v ∈ C₂ := by rw [hC2]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have huv : u ≠ v := by
            have hnd : C₂.Nodup := (hF.wf b hbF).1.filter _
            rw [hC2, List.nodup_cons] at hnd
            exact fun e => hnd.1 (e ▸ List.mem_cons_self)
          obtain ⟨hu22, hun_a, hun_b⟩ := hneg_not_ab u (Or.inr hu_C2)
          obtain ⟨hv22, hvn_a, hvn_b⟩ := hneg_not_ab v (Or.inr hv_C2)
          have h3 := union_twoTwo_neg_ge_three hb6 hpm hu22 hv22 huv hun_a hun_b hvn_a hvn_b
          have hrest_ge3 : 3 ≤ satByLits rest lits3 := by
            rw [← List.countP_eq_length_filter] at h3
            have hle : rest.countP (fun d => decide (u.negate ∈ d ∨ v.negate ∈ d)) ≤
                satByLits rest lits3 := by
              rw [satByLits_eq_countP]
              apply List.countP_mono_left
              intro d _ hd
              simp only [decide_eq_true_eq] at hd
              rw [List.any_eq_true]
              rcases hd with h1 | h2
              · exact ⟨u.negate, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, hu_C2, rfl⟩),
                  decide_eq_true h1⟩
              · exact ⟨v.negate, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv_C2, rfl⟩),
                  decide_eq_true h2⟩
            omega
          have hsp : satByLits F lits3 = satByLits (a :: b :: rest) lits3 := hpm.countP_eq _
          rw [hsp]
          have hs1 : lits3.any (fun l => decide (l ∈ a)) = true :=
            List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hza⟩
          have hs2 : lits3.any (fun l => decide (l ∈ b)) = true :=
            List.any_eq_true.mpr ⟨z, List.mem_cons_self, decide_eq_true hzb⟩
          simp only [satByLits_eq_countP, List.countP_cons, hs1, hs2, ↓reduceIte] at hrest_ge3 ⊢
          omega
      -- Assemble ChildrenBounded and ValidBranching [6, 5, 2]
      refine ⟨?_, validBranchVec_six_five_two, ?_,
        .cons (by omega) (.cons (by omega) (.cons le_rfl .nil))⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · exact ⟨wellFormedCNF_assignLits hF.wf lits2, length_assignLits_le F lits2,
            fun _ hv => mem_vars_assignLits_subset hv⟩
        · exact ⟨wellFormedCNF_assignLits hF.wf lits3, length_assignLits_le F lits3,
            fun _ hv => mem_vars_assignLits_subset hv⟩
        · exact ⟨wellFormedCNF_assignLit hF.wf z.negate,
            Nat.le_of_add_right_le (length_assignLit_le F z.negate),
            fun _ hv => mem_vars_assignLit_subset hv⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
        have hz2' : litOcc F z.negate = 2 := hz2
        rw [yesInstance_assignLits_iff F hcons2, yesInstance_assignLits_iff F hcons3, ← hz2',
          yesInstance_assignLit_iff]
        constructor
        · rintro ⟨σ, hσ⟩
          by_cases hzn_t : Literal.eval σ z.negate = true
          · exact Or.inr (Or.inr ⟨σ, hzn_t, hσ⟩)
          · have hz_t : Literal.eval σ z = true := by
              rw [Literal.eval_negate] at hzn_t
              cases h : Literal.eval σ z <;> simp [h] at hzn_t ⊢
            by_cases h1 : ∀ w ∈ C₁, Literal.eval σ w = false
            · left
              refine ⟨σ, fun l hl => ?_, hσ⟩
              simp only [List.mem_cons, List.mem_map] at hl
              rcases hl with rfl | ⟨w, hw, rfl⟩
              · exact hz_t
              · rw [Literal.eval_negate, h1 w hw]; rfl
            · by_cases h2 : ∀ w ∈ C₂, Literal.eval σ w = false
              · right; left
                refine ⟨σ, fun l hl => ?_, hσ⟩
                simp only [List.mem_cons, List.mem_map] at hl
                rcases hl with rfl | ⟨w, hw, rfl⟩
                · exact hz_t
                · rw [Literal.eval_negate, h2 w hw]; rfl
              · -- Both C₁ and C₂ have a true literal, so flipping z to 0 keeps a and b satisfied!
                push Not at h1 h2
                obtain ⟨w₁, hw1_C, hw1_t'⟩ := h1
                obtain ⟨w₂, hw2_C, hw2_t'⟩ := h2
                have hw1_t : Literal.eval σ w₁ = true := by cases h : Literal.eval σ w₁ <;> simp_all
                have hw2_t : Literal.eval σ w₂ = true := by cases h : Literal.eval σ w₂ <;> simp_all
                right; right
                refine ⟨setLit σ z.negate, eval_setLit_self σ z.negate, hσ.trans ?_⟩
                have hne_var : ∀ d ∈ F, z ∈ d → ∀ w ∈ d.filter (· ≠ z), w.1 ≠ z.1 := by
                  intro d hd hzd w hw he
                  have hne1 : w ≠ z := by simpa using (List.mem_filter.mp hw).2
                  have hne2 : w ≠ z.negate := fun e =>
                    hF.no_taut_pair hd hzd (e ▸ List.mem_of_mem_filter hw)
                  rcases w with ⟨v₁, b₁⟩; rcases z with ⟨v₂, b₂⟩; simp only at he; subst he
                  cases b₁ <;> cases b₂ <;> [exact hne1 rfl; exact hne2 rfl;
                    exact hne2 rfl; exact hne1 rfl]
                have ha_sat : Clause.eval (setLit σ z.negate) a = true :=
                  (Clause.eval_eq_true_iff _ _).mpr ⟨w₁, List.mem_of_mem_filter hw1_C, by
                    rw [setLit_eq_of_ne σ (show w₁.1 ≠ z.negate.1 from hne_var a haF hza w₁ hw1_C)]
                    exact (Literal.eval_eq_true_iff σ w₁).mp hw1_t⟩
                have hb_sat : Clause.eval (setLit σ z.negate) b = true :=
                  (Clause.eval_eq_true_iff _ _).mpr ⟨w₂, List.mem_of_mem_filter hw2_C, by
                    rw [setLit_eq_of_ne σ (show w₂.1 ≠ z.negate.1 from hne_var b hbF hzb w₂ hw2_C)]
                    exact (Literal.eval_eq_true_iff σ w₂).mp hw2_t⟩
                have hrest_ge : satCount σ rest ≤ satCount (setLit σ z.negate) rest := by
                  have := satCount_setLit_add_litOcc_negate σ rest z.negate
                  rw [negate_negate, hrest_z] at this; omega
                rw [satCount_perm hpm σ, satCount_perm hpm (setLit σ z.negate),
                  satCount_cons, satCount_cons, satCount_cons, satCount_cons, ha_sat, hb_sat]
                have hle1 : (if Clause.eval σ a = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
                have hle2 : (if Clause.eval σ b = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
                simp only [↓reduceIte]; omega
        · rintro (⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩) <;> exact ⟨σ, hσ⟩
    by_cases hpick : c₁.any (fun y => decide (y ≠ z) && isSkewedBool F y) = true
    · simp only [hpick, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        isSkewedBool_eq_true] at hpick
      exact hcore c₁ c₂ hperm hzc1 hzc2 hpick
    · simp only [Bool.eq_false_iff.mpr hpick, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h
      subst h
      have hcm := hperm.subset hc_skF; simp only [List.mem_cons] at hcm
      rcases hcm with h1 | h2 | hr
      · exfalso
        exact hpick (List.any_eq_true.mpr ⟨y₀, h1 ▸ hy₀_c, by
          simp [hy₀_ne, (isSkewedBool_eq_true F y₀).mpr hy₀_sk]⟩)
      · exact hcore c₂ c₁ (hperm.trans (List.Perm.swap c₂ c₁ rest)) hzc2 hzc1
          ⟨y₀, h2 ▸ hy₀_c, hy₀_ne, hy₀_sk⟩
      · exact absurd hzc_sk ((litOcc_eq_zero_iff rest z).mp hrest_z c_sk hr)

theorem bRule11Step_none_spec {F : CNF ℕ} {k : ℕ} (h : bRule11Step F k = none) : NoBRule11 F := by
  unfold bRule11Step at h
  cases hf : findLit F (fun z => decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
      F.any (fun c => decide (z ∈ c) &&
        c.any (fun y => decide (y ≠ z) && isSkewedBool F y))) with
  | none =>
    intro z hz c hc hzc y hyc hy_ne hsk
    have hbad : ¬ ((decide (litOcc F z = 2 ∧ litOcc F z.negate = 2) &&
        F.any (fun c => decide (z ∈ c) &&
          c.any (fun y => decide (y ≠ z) && isSkewedBool F y))) = true) := by
      rw [findLit_eq_none hf z (by have := hz.1; omega)]; decide
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      isSkewedBool_eq_true] at hbad
    exact hbad ⟨⟨hz.1, hz.2⟩, c, hc, hzc, y, hyc, hy_ne, hsk⟩
  | some z =>
    rw [hf] at h; dsimp only at h
    obtain ⟨_, hpz⟩ := findLit_eq_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpz
    obtain ⟨c₁, rest1, c₂, _, he1, he2, _, _, _, _⟩ := extract_two_clauses hpz.1.1
    rw [he1] at h; dsimp only at h
    rw [he2] at h; simp at h

/-- **Lemma `br11` (B-Rule 11)**: If a clause in an irreducible formula `F` (without B1–B10)
contains a `(2, 2)`-literal `z` and a skewed `(2, 2)`-literal `y ≠ z`, then branching with
`(z = 1, y C₁ = 0)`, `(z = 1, C₂ = 0)`, and `(z = 0)` is not inferior to `(3, 2)`. -/
theorem lemma_br11 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F) (hb2 : NoBRule2 F)
    (hb3 : NoBRule3 F) (hb5 : NoBRule5 F) (hb6 : NoBRule6 F) (hb7 : NoBRule7 F)
    (hb8 : NoBRule8 F) (hb10 : NoBRule10 F) {z y : Literal ℕ} {c : Clause ℕ}
    (hz : IsIJLiteral F z 2 2) (hc : c ∈ F) (hzc : z ∈ c) (hyc : y ∈ c) (hy_ne : y ≠ z)
    (hsk : IsSkewed F y) (k : ℕ) :
    ∃ bs, bRule11Step F k = some bs ∧ ChildrenBounded F bs ∧
      ValidBranching F k bs [6, 5, 2] ∧ NotInferior [6, 5, 2] [3, 2] := by
  cases h : bRule11Step F k with
  | none => exact absurd hsk (bRule11Step_none_spec h z hz c hc hzc y hyc hy_ne)
  | some bs =>
    obtain ⟨hcb, hvb⟩ := bRule11Step_sound hF hb1 hb2 hb3 hb5 hb6 hb7 hb8 hb10 h
    refine ⟨bs, rfl, hcb, hvb, ?_⟩
    rw [notInferior_iff, branchingRoot_six_five_two]

/-- After R1–R7 and B1–B11, no skewed `(2, 2)`-literals exist (every `(2, 2)`-literal is evened!).
-/
theorem no_skewed_of_noBRule11 {F : CNF ℕ} (hF : IsR1to6Irreducible F) (hb7 : NoBRule7 F)
    (hb11 : NoBRule11 F) {y : Literal ℕ} (hsk : IsSkewed F y) : False := by
  have hpick : ∀ u : Literal ℕ, IsSkewed F u → AllOthersTwoTwo F u → False := by
    intro u hus hu22
    obtain ⟨c, hcF, huc⟩ := (litOcc_pos_iff F u).mp (by have := hus.1.1; omega)
    have hge2 := twoTwo_clause_ge_two hF hb7 hus.1 hcF huc
    have hp := clause_perm_cons_filter (hF.wf c hcF).1 huc
    have hfl : 0 < (c.filter (· ≠ u)).length := by
      have hl := hp.length_eq; simp only [List.length_cons] at hl; omega
    obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos hfl
    have hzc : z ∈ c := List.mem_of_mem_filter hz
    have hz_ne : z ≠ u := by simpa using (List.mem_filter.mp hz).2
    exact hb11 z (hu22 c hcF huc z hzc hz_ne) c hcF hzc u huc hz_ne.symm hus
  rcases hsk.2 with ⟨_, hzn22⟩ | ⟨_, hz22⟩
  · exact hpick y.negate (isSkewed_negate hsk) hzn22
  · exact hpick y hsk hz22

/-- After R1–R7 and B1–B11, every `(2, 2)`-literal is evened. -/
theorem evened_of_noBRule11 {F : CNF ℕ} (hF : IsIrreducible F) (hb1 : NoBRule1 F)
    (hb2 : NoBRule2 F) (hb3 : NoBRule3 F) (hb7 : NoBRule7 F) (hb8 : NoBRule8 F)
    (hb11 : NoBRule11 F) {z : Literal ℕ} (hz : IsIJLiteral F z 2 2) : IsEvened F z := by
  rcases skewed_or_evened_of_noBRule1to8 hF hb1 hb2 hb3 hb7 hb8 hz with hsk | hev
  · exact absurd hsk (no_skewed_of_noBRule11 hF.toIsR1to6Irreducible hb7 hb11)
  · exact hev


theorem bRule9Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule9Step F k = some bs) : bs.length ≤ 2 := by
  unfold bRule9Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule10Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule10Step F k = some bs) : bs.length ≤ 3 := by
  unfold bRule10Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

theorem bRule11Step_length_le {F : CNF ℕ} {k : ℕ} {bs : List (CNF ℕ × ℕ)}
    (h : bRule11Step F k = some bs) : bs.length ≤ 3 := by
  unfold bRule11Step at h
  repeat' split at h
  all_goals cases h
  simp only [List.length_cons, List.length_nil]; omega

end Papers.arxiv_1503_02920
