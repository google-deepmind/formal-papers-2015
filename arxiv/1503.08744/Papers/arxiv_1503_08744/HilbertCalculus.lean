module

/- Source paper attribution (adapted work):
   Adapted from: Floris van Doorn, "Propositional Calculus in Coq",
   arXiv:1503.08744 (v2), https://arxiv.org/abs/1503.08744.
   Copyright (c) 2015 Floris van Doorn, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without
   warranties (Sections 5-6 disclaimer of warranties). Modifications:
   AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_1503_08744.Basic

/-!
# Propositional Calculus: Hilbert-Style Calculus and Equivalence with Natural Deduction

Formalization of the nine-axiom Hilbert-style propositional calculus (`AxiomH`, `Hc`), its
deduction theorem, its bidirectional equivalence with context-sharing classical natural deduction
(`Nc`), and a bridge to `PaperLib.ClassicIntProvable` from
`PaperLib.Logic.Intuitionistic.Lindenbaum`, following Floris van Doorn's *Propositional Calculus
in Coq* (`arXiv:1503.08744v2`, Section 4.1 and `d_hilbert_calculus`).

## Main declarations

- `Papers.arxiv_1503_08744.AxiomH`, `Papers.arxiv_1503_08744.Hc`: nine-schema classical Hilbert
  axiom predicate and Hilbert derivability relation `Γ ⊢H A`.
- `Papers.arxiv_1503_08744.hc_weakening`, `Papers.arxiv_1503_08744.hc_imp_refl`,
  `Papers.arxiv_1503_08744.hc_deduction`, `Papers.arxiv_1503_08744.hc_undeduction`,
  `Papers.arxiv_1503_08744.hc_deduction_iff`: structural weakening and the Deduction Theorem
  `Hc (A :: Γ) B ↔ Hc Γ (A.imp B)`.
- `Papers.arxiv_1503_08744.nc_to_hc`, `Papers.arxiv_1503_08744.hc_to_nc`,
  `Papers.arxiv_1503_08744.nc_equiv_hc`: equivalence between natural deduction `Nc` and Hilbert
  calculus `Hc`.
- `Papers.arxiv_1503_08744.hc_iff_classicIntProvable`: equivalence with
  `PaperLib.ClassicIntProvable {ψ | ψ ∈ Γ} A`.

## Source correspondence

- `paper.tex`, Section 4.1 (Hilbert-style calculus):
  - `AxiomH` (`AxiomH`, lines 381–401) and `Hc` (`Hc`, lines 403–411).
  - `nc_equiv_hc` (`Nc_equiv_Hc`, line 416).
  - `hc_deduction_iff` (Hilbert Deduction Theorem, line 419).
-/

public section

universe u

namespace Papers.arxiv_1503_08744

/-! ### Classical Hilbert Axioms and Derivability (`Hc`) -/

/-- The nine classical Hilbert axiom schemas over `IntFormula α` (`AxiomH`). -/
inductive AxiomH {α : Type u} : IntFormula α → Prop
  /-- Left disjunction introduction schema: `A → A ∨ B`. -/
  | hOrI1 (A B : IntFormula α) : AxiomH (A.imp (A.or B))
  /-- Right disjunction introduction schema: `B → A ∨ B`. -/
  | hOrI2 (A B : IntFormula α) : AxiomH (B.imp (A.or B))
  /-- Conjunction introduction schema: `A → B → A ∧ B`. -/
  | hAndI (A B : IntFormula α) : AxiomH (A.imp (B.imp (A.and B)))
  /-- Disjunction elimination schema: `A ∨ B → (A → C) → (B → C) → C`. -/
  | hOrE (A B C : IntFormula α) : AxiomH ((A.or B).imp ((A.imp C).imp ((B.imp C).imp C)))
  /-- Left conjunction elimination schema: `A ∧ B → A`. -/
  | hAndE1 (A B : IntFormula α) : AxiomH ((A.and B).imp A)
  /-- Right conjunction elimination schema: `A ∧ B → B`. -/
  | hAndE2 (A B : IntFormula α) : AxiomH ((A.and B).imp B)
  /-- Distribution combinator schema `S`: `(A → B → C) → (A → B) → A → C`. -/
  | hS (A B C : IntFormula α) : AxiomH ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- Weakening combinator schema `K`: `A → B → A`. -/
  | hK (A B : IntFormula α) : AxiomH (A.imp (B.imp A))
  /-- Classical double-negation elimination schema: `¬(¬A) → A`. -/
  | hClas (A : IntFormula α) : AxiomH (A.neg.neg.imp A)

/-- Hilbert-style classical propositional derivability `Γ ⊢H A` (`Hc Γ A`) over list contexts. -/
inductive Hc {α : Type u} : List (IntFormula α) → IntFormula α → Prop
  /-- Assumption rule: if `A ∈ Γ`, then `Γ ⊢H A`. -/
  | hass {A : IntFormula α} {Γ : List (IntFormula α)} : A ∈ Γ → Hc Γ A
  /-- Axiom rule: any instance of `AxiomH A` is derivable from `Γ`. -/
  | hax {A : IntFormula α} {Γ : List (IntFormula α)} : AxiomH A → Hc Γ A
  /-- Modus ponens: `Γ ⊢H A → B` and `Γ ⊢H A` imply `Γ ⊢H B`. -/
  | hImpE {Γ : List (IntFormula α)} {A B : IntFormula α} :
      Hc Γ (A.imp B) → Hc Γ A → Hc Γ B

section Hilbert

variable {α : Type u}

/-- Context-inclusion weakening for `Hc`. -/
theorem hc_weakening {Γ Γ' : List (IntFormula α)} {A : IntFormula α}
    (hsub : ∀ X ∈ Γ, X ∈ Γ') (h : Hc Γ A) : Hc Γ' A := by
  induction h with
  | hass hm => exact .hass (hsub _ hm)
  | hax ha => exact .hax ha
  | hImpE _ _ ih₁ ih₂ => exact .hImpE (ih₁ hsub) (ih₂ hsub)

/-- Single-hypothesis prepending weakening for `Hc`. -/
theorem hc_weak_cons (B : IntFormula α) {Γ : List (IntFormula α)} {A : IntFormula α}
    (h : Hc Γ A) : Hc (B :: Γ) A :=
  hc_weakening (fun _ hX ↦ List.mem_cons_of_mem B hX) h

/-- Identity theorem `Γ ⊢H A → A` derived from `hS` and `hK`. -/
theorem hc_imp_refl (Γ : List (IntFormula α)) (A : IntFormula α) : Hc Γ (A.imp A) :=
  .hImpE (.hImpE (.hax (.hS A (A.imp A) A)) (.hax (.hK A (A.imp A)))) (.hax (.hK A A))

private lemma hc_deduction_aux {Γ₀ : List (IntFormula α)} {B : IntFormula α} (h : Hc Γ₀ B) :
    ∀ {Γ : List (IntFormula α)} {A : IntFormula α}, Γ₀ = A :: Γ → Hc Γ (A.imp B) := by
  induction h with
  | @hass C _ hm =>
    intro Γ A hEq
    subst hEq
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hc_imp_refl Γ C
    · exact .hImpE (.hax (.hK C A)) (.hass hm')
  | hax ha =>
    intro Γ A _
    exact .hImpE (.hax (.hK _ A)) (.hax ha)
  | @hImpE _ X Y _ _ ih₁ ih₂ =>
    intro Γ A hEq
    exact .hImpE (.hImpE (.hax (.hS A X Y)) (ih₁ hEq)) (ih₂ hEq)

/-- Forward Deduction Theorem for `Hc`: `A :: Γ ⊢H B` implies `Γ ⊢H A → B`. -/
theorem hc_deduction {Γ : List (IntFormula α)} {A B : IntFormula α}
    (h : Hc (A :: Γ) B) : Hc Γ (A.imp B) :=
  hc_deduction_aux h rfl

/-- Converse Deduction Theorem for `Hc`: `Γ ⊢H A → B` implies `A :: Γ ⊢H B`. -/
theorem hc_undeduction {Γ : List (IntFormula α)} {A B : IntFormula α}
    (h : Hc Γ (A.imp B)) : Hc (A :: Γ) B :=
  .hImpE (hc_weak_cons A h) (.hass List.mem_cons_self)

/-- Deduction Theorem for `Hc`: `A :: Γ ⊢H B ↔ Γ ⊢H A → B`. -/
theorem hc_deduction_iff (Γ : List (IntFormula α)) (A B : IntFormula α) :
    Hc (A :: Γ) B ↔ Hc Γ (A.imp B) :=
  ⟨hc_deduction, hc_undeduction⟩

/-- Ex falso quodlibet `Γ ⊢H ⊥ → A` derived from `hK` and `hClas`. -/
theorem hc_efq (Γ : List (IntFormula α)) (A : IntFormula α) : Hc Γ (IntFormula.bot.imp A) := by
  refine hc_deduction (.hImpE (.hax (.hClas A)) ?_)
  rw [IntFormula.neg_def]
  exact .hImpE (.hax (.hK .bot A.neg)) (.hass List.mem_cons_self)

/-! ### Equivalence of `Nc` and `Hc` (`d_hilbert_calculus`) -/

/-- Every `Nc` derivation translates into an `Hc` derivation (`Nc → Hc`). -/
theorem nc_to_hc {Γ : List (IntFormula α)} {A : IntFormula α} (h : Nc Γ A) : Hc Γ A := by
  induction h with
  | nax hm => exact .hass hm
  | impI _ ih => exact hc_deduction ih
  | impE _ _ ih₁ ih₂ => exact .hImpE ih₁ ih₂
  | @botC Γ A _ ih =>
    have hnn : Hc Γ A.neg.neg := by
      rw [IntFormula.neg_def]
      exact hc_deduction ih
    exact .hImpE (.hax (.hClas A)) hnn
  | @andI Γ A B _ _ ih₁ ih₂ => exact .hImpE (.hImpE (.hax (.hAndI A B)) ih₁) ih₂
  | @andE1 Γ A B _ ih => exact .hImpE (.hax (.hAndE1 A B)) ih
  | @andE2 Γ A B _ ih => exact .hImpE (.hax (.hAndE2 A B)) ih
  | @orI1 Γ A B _ ih => exact .hImpE (.hax (.hOrI1 A B)) ih
  | @orI2 Γ A B _ ih => exact .hImpE (.hax (.hOrI2 A B)) ih
  | @orE Γ A B C _ _ _ ih₀ ih₁ ih₂ =>
    exact .hImpE (.hImpE (.hImpE (.hax (.hOrE A B C)) ih₀) (hc_deduction ih₁)) (hc_deduction ih₂)

private lemma axiomH_to_nc (Γ : List (IntFormula α)) {A : IntFormula α}
    (ha : AxiomH A) : Nc Γ A := by
  cases ha with
  | hOrI1 A B => exact .impI (.orI1 (.nax List.mem_cons_self))
  | hOrI2 A B => exact .impI (.orI2 (.nax List.mem_cons_self))
  | hAndI A B =>
    exact .impI (.impI (.andI (.nax (List.mem_cons_of_mem _ List.mem_cons_self))
      (.nax List.mem_cons_self)))
  | hOrE A B C =>
    refine .impI (.impI (.impI (.orE (.nax (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) ?_ ?_)))
    · exact .impE (.nax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.nax List.mem_cons_self)
    · exact .impE (.nax (List.mem_cons_of_mem _ List.mem_cons_self)) (.nax List.mem_cons_self)
  | hAndE1 A B => exact .impI (.andE1 (.nax List.mem_cons_self))
  | hAndE2 A B => exact .impI (.andE2 (.nax List.mem_cons_self))
  | hS A B C =>
    refine .impI (.impI (.impI ?_))
    have h1 : Nc (A :: A.imp B :: A.imp (B.imp C) :: Γ) (B.imp C) :=
      .impE (.nax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.nax List.mem_cons_self)
    have h2 : Nc (A :: A.imp B :: A.imp (B.imp C) :: Γ) B :=
      .impE (.nax (List.mem_cons_of_mem _ List.mem_cons_self)) (.nax List.mem_cons_self)
    exact .impE h1 h2
  | hK A B => exact .impI (.impI (.nax (List.mem_cons_of_mem _ List.mem_cons_self)))
  | hClas A => exact nc_dne Γ A

/-- Every `Hc` derivation translates into an `Nc` derivation (`Hc → Nc`). -/
theorem hc_to_nc {Γ : List (IntFormula α)} {A : IntFormula α} (h : Hc Γ A) : Nc Γ A := by
  induction h with
  | hass hm => exact .nax hm
  | @hax _ Γ ha => exact axiomH_to_nc Γ ha
  | hImpE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂

/-- Equivalence between classical natural deduction and Hilbert calculus (`Nc_equiv_Hc`). -/
theorem nc_equiv_hc (Γ : List (IntFormula α)) (A : IntFormula α) : Nc Γ A ↔ Hc Γ A :=
  ⟨nc_to_hc, hc_to_nc⟩

/-! ### Bridge to `ClassicIntProvable` -/

/-- Van Doorn's nine-axiom list-context Hilbert calculus `Hc` coincides with
`PaperLib.ClassicIntProvable` from `PaperLib.Logic.Intuitionistic.Lindenbaum`. -/
theorem hc_iff_classicIntProvable (Γ : List (IntFormula α)) (A : IntFormula α) :
    Hc Γ A ↔ ClassicIntProvable {ψ | ψ ∈ Γ} A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hass hm => exact .hyp hm
    | @hax _ Γ ha =>
      cases ha with
      | hOrI1 A B => exact .axD1 A B
      | hOrI2 A B => exact .axD2 A B
      | hAndI A B => exact .axC3 A B
      | hOrE A B C =>
        rw [← ClassicIntProvable.insert_iff, ← ClassicIntProvable.insert_iff,
          ← ClassicIntProvable.insert_iff]
        have hor : ClassicIntProvable (insert (B.imp C) (insert (A.imp C) (insert (A.or B)
            {ψ | ψ ∈ Γ}))) (A.or B) :=
          .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        have ha : ClassicIntProvable (insert (B.imp C) (insert (A.imp C) (insert (A.or B)
            {ψ | ψ ∈ Γ}))) (A.imp C) :=
          .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hb : ClassicIntProvable (insert (B.imp C) (insert (A.imp C) (insert (A.or B)
            {ψ | ψ ∈ Γ}))) (B.imp C) :=
          .hyp (Set.mem_insert _ _)
        rw [ClassicIntProvable.iff_intProvable_union_dne] at hor ha hb ⊢
        exact IntProvable.or_elim ha hb hor
      | hAndE1 A B => exact .axC1 A B
      | hAndE2 A B => exact .axC2 A B
      | hS A B C => exact .axI2 A B C
      | hK A B => exact .axI1 A B
      | hClas A => exact .axDNE A
    | hImpE _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · rw [ClassicIntProvable.iff_intProvable_union_dne] at h
    induction h with
    | hyp hm =>
      rcases hm with hΓ | ⟨B, rfl⟩
      · exact .hass hΓ
      · exact .hax (.hClas B)
    | mp _ _ ih₁ ih₂ => exact .hImpE ih₁ ih₂
    | axI1 A B => exact .hax (.hK A B)
    | axI2 A B C => exact .hax (.hS A B C)
    | axC1 A B => exact .hax (.hAndE1 A B)
    | axC2 A B => exact .hax (.hAndE2 A B)
    | axC3 A B => exact .hax (.hAndI A B)
    | axD1 A B => exact .hax (.hOrI1 A B)
    | axD2 A B => exact .hax (.hOrI2 A B)
    | axD3 A B C =>
      refine hc_deduction (hc_deduction (hc_deduction (.hImpE (.hImpE (.hImpE (.hax (.hOrE A B C))
        (.hass List.mem_cons_self)) (.hass (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
        (.hass (List.mem_cons_of_mem _ List.mem_cons_self)))))
    | axEFQ A => exact hc_efq Γ A

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness over `ℕ`: excluded middle is derivable in `Hc []`. -/
theorem exists_hc_provable_nat : ∃ A : IntFormula ℕ, Hc [] A :=
  ⟨(IntFormula.var 0).or (IntFormula.var 0).neg, nc_to_hc (nc_lem [] (.var 0))⟩

/-- Separation witness over `ℕ`: atomic variable `p₀` is not derivable in `Hc []`. -/
theorem exists_not_hc_provable_nat : ∃ A : IntFormula ℕ, ¬ Hc [] A :=
  ⟨IntFormula.var 0, fun h ↦ by
    have hv := (valid_iff.mp (nc_soundness (IntFormula.var 0) (hc_to_nc h))) (fun _ ↦ false)
    rw [IntFormula.eval_var] at hv
    exact Bool.false_ne_true hv⟩

end Hilbert

end Papers.arxiv_1503_08744
