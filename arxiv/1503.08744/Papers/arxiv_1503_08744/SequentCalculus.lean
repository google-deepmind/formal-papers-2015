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
# Propositional Calculus: Classical Sequent Calculus (`G`) and Equivalence with `Nc`

Formalization of Gentzen's classical sequent calculus with list-splitting connective rules and
`Cut` (`G`), structural weakening (`weakL`, `weakR`), and bidirectional equivalence with classical
natural deduction (`Nc`) from Floris van Doorn's *Propositional Calculus in Coq*
(`arXiv:1503.08744v2`, Section 4.2 and `e_sequent_calculus`).

## Main declarations

- `Papers.arxiv_1503_08744.G`: list-splitting classical sequent calculus (`Γ ⊃ Δ`) with `Cut`.
- `Papers.arxiv_1503_08744.bigOr`, `Papers.arxiv_1503_08744.negL`: right-associated disjunction
  `⋁ Δ` and element-wise negation `¬l Γ`.
- `Papers.arxiv_1503_08744.g_to_nc_neg`, `Papers.arxiv_1503_08744.g_to_nc`: translation from
  `G Γ Δ` to `Nc (Γ ++ negL Δ) ⊥` and `Nc Γ (bigOr Δ)`.
- `Papers.arxiv_1503_08744.weakL`, `Papers.arxiv_1503_08744.weakR`: left and right structural
  weakening anywhere in the list.
- `Papers.arxiv_1503_08744.nc_to_g`, `Papers.arxiv_1503_08744.nc_iff_g_singleton`,
  `Papers.arxiv_1503_08744.g_iff_nc_bigOr`: translation from `Nc Γ A` to `G Γ [A]` and
  bidirectional equivalence between `Nc` and `G`.

## Source correspondence

- `paper.tex`, Section 4.2 (Sequent Calculus):
  - `G` (`G`, lines 426–446), `bigOr` (`BigOr`, line 458), `negL` (line 461).
  - `g_to_nc_neg` (`G_to_Nc_Neg`, line 463), `g_to_nc` (`G_to_Nc`, line 464).
  - `weakL` (`WeakL`, line 469), `weakR` (`WeakR`, line 471), `nc_to_g` (`Nc_to_G`, line 473).
-/

public section

universe u

namespace Papers.arxiv_1503_08744

/-! ### Classical Sequent Calculus (`G`) -/

/-- List-splitting classical propositional sequent calculus `Γ ⊃ Δ` (`G Γ Δ`) with `Cut`. -/
inductive G {α : Type u} : List (IntFormula α) → List (IntFormula α) → Prop
  /-- Axiom rule: `A ∈ Γ` and `A ∈ Δ` imply `Γ ⊃ Δ`. -/
  | gax {A : IntFormula α} {Γ Δ : List (IntFormula α)} : A ∈ Γ → A ∈ Δ → G Γ Δ
  /-- Falsum left rule: `⊥ ∈ Γ` implies `Γ ⊃ Δ`. -/
  | gBot {Γ Δ : List (IntFormula α)} : .bot ∈ Γ → G Γ Δ
  /-- Conjunction left rule anywhere in the antecedent. -/
  | andL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)} :
      G (Γ₁ ++ A :: B :: Γ₂) Δ → G (Γ₁ ++ A.and B :: Γ₂) Δ
  /-- Conjunction right rule anywhere in the succedent. -/
  | andR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)} :
      G Γ (Δ₁ ++ A :: Δ₂) → G Γ (Δ₁ ++ B :: Δ₂) → G Γ (Δ₁ ++ A.and B :: Δ₂)
  /-- Disjunction left rule anywhere in the antecedent. -/
  | orL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)} :
      G (Γ₁ ++ A :: Γ₂) Δ → G (Γ₁ ++ B :: Γ₂) Δ → G (Γ₁ ++ A.or B :: Γ₂) Δ
  /-- Disjunction right rule anywhere in the succedent. -/
  | orR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)} :
      G Γ (Δ₁ ++ A :: B :: Δ₂) → G Γ (Δ₁ ++ A.or B :: Δ₂)
  /-- Implication left rule anywhere in the antecedent. -/
  | impL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)} :
      G (Γ₁ ++ B :: Γ₂) Δ → G (Γ₁ ++ Γ₂) (A :: Δ) → G (Γ₁ ++ A.imp B :: Γ₂) Δ
  /-- Implication right rule anywhere in the succedent. -/
  | impR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)} :
      G (A :: Γ) (Δ₁ ++ B :: Δ₂) → G Γ (Δ₁ ++ A.imp B :: Δ₂)
  /-- Cut rule on formula `A`. -/
  | cut {A : IntFormula α} {Γ Δ : List (IntFormula α)} :
      G Γ (A :: Δ) → G (A :: Γ) Δ → G Γ Δ

section Sequent

variable {α : Type u}

/-- Right-associated disjunction of a list of formulas `Δ`, with base `⊥` (`BigOr`). -/
@[expose]
def bigOr (Δ : List (IntFormula α)) : IntFormula α :=
  Δ.foldr .or .bot

/-- Definitional expansion of `bigOr`. -/
lemma bigOr_def (Δ : List (IntFormula α)) : bigOr Δ = Δ.foldr .or .bot := rfl

/-- `bigOr` of the empty list is `⊥`. -/
@[simp, grind =] theorem bigOr_nil : bigOr ([] : List (IntFormula α)) = .bot := rfl

/-- `bigOr` of `A :: Δ` is `A.or (bigOr Δ)`. -/
@[simp, grind =] theorem bigOr_cons (A : IntFormula α) (Δ : List (IntFormula α)) :
    bigOr (A :: Δ) = A.or (bigOr Δ) := rfl

/-- Element-wise negation of a list of formulas (`¬l Γ`). -/
@[expose]
def negL (Γ : List (IntFormula α)) : List (IntFormula α) :=
  Γ.map IntFormula.neg

/-- Definitional expansion of `negL`. -/
lemma negL_def (Γ : List (IntFormula α)) : negL Γ = Γ.map IntFormula.neg := rfl

/-- `negL` of the empty list is `[]`. -/
@[simp, grind =] theorem negL_nil : negL ([] : List (IntFormula α)) = [] := rfl

/-- `negL` distributes over cons. -/
@[simp, grind =] theorem negL_cons (A : IntFormula α) (Γ : List (IntFormula α)) :
    negL (A :: Γ) = A.neg :: negL Γ := rfl

/-- `negL` distributes over list append. -/
@[simp, grind =] theorem negL_append (Δ₁ Δ₂ : List (IntFormula α)) :
    negL (Δ₁ ++ Δ₂) = negL Δ₁ ++ negL Δ₂ := List.map_append

/-! ### Translation from `G` to `Nc` -/

private lemma mem_negL_of_mem {A : IntFormula α} {Δ : List (IntFormula α)} (h : A ∈ Δ) :
    A.neg ∈ negL Δ :=
  List.mem_map_of_mem h

private lemma nc_neg_and_of_neg_mem {Γ Δ₁ Δ₂ : List (IntFormula α)} {A B : IntFormula α}
    (h1 : Nc ((A.and B).neg :: (Γ ++ negL (Δ₁ ++ A :: Δ₂))) .bot)
    (h2 : Nc ((A.and B).neg :: (Γ ++ negL (Δ₁ ++ B :: Δ₂))) .bot) :
    Nc (Γ ++ negL (Δ₁ ++ (A.and B) :: Δ₂)) .bot := by
  have hm : (A.and B).neg ∈ Γ ++ negL (Δ₁ ++ (A.and B) :: Δ₂) :=
    List.mem_append_right Γ (mem_negL_of_mem (List.mem_append_right Δ₁ List.mem_cons_self))
  have hsub1 : ∀ X ∈ (A.and B).neg :: (Γ ++ negL (Δ₁ ++ A :: Δ₂)),
      X ∈ A.neg :: (Γ ++ negL (Δ₁ ++ (A.and B) :: Δ₂)) := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hrest
    · exact List.mem_cons_of_mem _ hm
    · simp only [List.mem_cons, List.mem_append, negL_append, negL_cons] at hrest ⊢
      rcases hrest with hΓ | hΔ₁ | rfl | hΔ₂
      · exact Or.inr (Or.inl hΓ)
      · exact Or.inr (Or.inr (Or.inl hΔ₁))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr hΔ₂)))
  have hsub2 : ∀ X ∈ (A.and B).neg :: (Γ ++ negL (Δ₁ ++ B :: Δ₂)),
      X ∈ B.neg :: (Γ ++ negL (Δ₁ ++ (A.and B) :: Δ₂)) := by
    intro X hX
    rcases List.mem_cons.mp hX with rfl | hrest
    · exact List.mem_cons_of_mem _ hm
    · simp only [List.mem_cons, List.mem_append, negL_append, negL_cons] at hrest ⊢
      rcases hrest with hΓ | hΔ₁ | rfl | hΔ₂
      · exact Or.inr (Or.inl hΓ)
      · exact Or.inr (Or.inr (Or.inl hΔ₁))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr hΔ₂)))
  exact .impE (.nax hm) (.andI (.botC (nc_weakening hsub1 h1)) (.botC (nc_weakening hsub2 h2)))

/-- Intermediate translation: `Γ ⊃ Δ` implies `Γ ++ negL Δ ⊢ ⊥` (`G_to_Nc_Neg`). -/
theorem g_to_nc_neg (Γ Δ : List (IntFormula α)) (h : G Γ Δ) : Nc (Γ ++ negL Δ) .bot := by
  induction h with
  | @gax A Γ Δ hL hR =>
    exact .impE (.nax (List.mem_append_right Γ (mem_negL_of_mem hR)))
      (.nax (List.mem_append_left _ hL))
  | @gBot Γ Δ hbot => exact .nax (List.mem_append_left _ hbot)
  | @andL A B Γ₁ Γ₂ Δ _ ih =>
    refine nc_cut (A := A) (.andE1 (.nax (List.mem_append_left _
      (List.mem_append_right Γ₁ List.mem_cons_self)))) ?_
    refine nc_cut (A := B) (.andE2 (.nax (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right Γ₁ List.mem_cons_self))))) ?_
    refine nc_weakening (fun X hX ↦ ?_) ih
    simp only [List.mem_append, List.mem_cons] at hX ⊢
    rcases hX with (hΓ₁ | rfl | rfl | hΓ₂) | hΔ
    · exact Or.inr (Or.inr (Or.inl (Or.inl hΓ₁)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr hΓ₂))))
    · exact Or.inr (Or.inr (Or.inr hΔ))
  | @andR A B Γ Δ₁ Δ₂ _ _ ih₁ ih₂ =>
    exact nc_neg_and_of_neg_mem (nc_weak_cons _ ih₁) (nc_weak_cons _ ih₂)
  | @orL A B Γ₁ Γ₂ Δ _ _ ih₁ ih₂ =>
    refine .orE (.nax (List.mem_append_left _ (List.mem_append_right Γ₁ List.mem_cons_self)))
      ?_ ?_
    · refine nc_weakening (fun X hX ↦ ?_) ih₁
      simp only [List.mem_append, List.mem_cons] at hX ⊢
      rcases hX with (hΓ₁ | rfl | hΓ₂) | hΔ
      · exact Or.inr (Or.inl (Or.inl hΓ₁))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (Or.inr hΓ₂)))
      · exact Or.inr (Or.inr hΔ)
    · refine nc_weakening (fun X hX ↦ ?_) ih₂
      simp only [List.mem_append, List.mem_cons] at hX ⊢
      rcases hX with (hΓ₁ | rfl | hΓ₂) | hΔ
      · exact Or.inr (Or.inl (Or.inl hΓ₁))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inr (Or.inr hΓ₂)))
      · exact Or.inr (Or.inr hΔ)
  | @orR A B Γ Δ₁ Δ₂ _ ih =>
    have hm : (A.or B).neg ∈ Γ ++ negL (Δ₁ ++ (A.or B) :: Δ₂) :=
      List.mem_append_right Γ (mem_negL_of_mem (List.mem_append_right Δ₁ List.mem_cons_self))
    have hna : Nc (Γ ++ negL (Δ₁ ++ (A.or B) :: Δ₂)) A.neg :=
      .impI (.impE (.nax (List.mem_cons_of_mem _ hm)) (.orI1 (.nax List.mem_cons_self)))
    have hnb : Nc (Γ ++ negL (Δ₁ ++ (A.or B) :: Δ₂)) B.neg :=
      .impI (.impE (.nax (List.mem_cons_of_mem _ hm)) (.orI2 (.nax List.mem_cons_self)))
    refine nc_cut hna (nc_cut (nc_weak_cons _ hnb) (nc_weakening (fun X hX ↦ ?_) ih))
    simp only [List.mem_append, negL_append, negL_cons, List.mem_cons] at hX ⊢
    rcases hX with hΓ | hΔ₁ | rfl | rfl | hΔ₂
    · exact Or.inr (Or.inr (Or.inl hΓ))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hΔ₁)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hΔ₂))))
  | @impL A B Γ₁ Γ₂ Δ _ _ ih₁ ih₂ =>
    have himp : Nc (Γ₁ ++ A.imp B :: Γ₂ ++ negL Δ) (A.imp B) :=
      .nax (List.mem_append_left _ (List.mem_append_right Γ₁ List.mem_cons_self))
    have ha : Nc (Γ₁ ++ A.imp B :: Γ₂ ++ negL Δ) A := by
      refine .botC (nc_weakening (fun X hX ↦ ?_) ih₂)
      simp only [List.mem_append, negL_cons, List.mem_cons] at hX ⊢
      rcases hX with (hΓ₁ | hΓ₂) | rfl | hΔ
      · exact Or.inr (Or.inl (Or.inl hΓ₁))
      · exact Or.inr (Or.inl (Or.inr (Or.inr hΓ₂)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hΔ)
    refine nc_cut (.impE himp ha) (nc_weakening (fun X hX ↦ ?_) ih₁)
    simp only [List.mem_append, List.mem_cons] at hX ⊢
    rcases hX with (hΓ₁ | rfl | hΓ₂) | hΔ
    · exact Or.inr (Or.inl (Or.inl hΓ₁))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr (Or.inr hΓ₂)))
    · exact Or.inr (Or.inr hΔ)
  | @impR A B Γ Δ₁ Δ₂ _ ih =>
    have hm : (A.imp B).neg ∈ Γ ++ negL (Δ₁ ++ (A.imp B) :: Δ₂) :=
      List.mem_append_right Γ (mem_negL_of_mem (List.mem_append_right Δ₁ List.mem_cons_self))
    have ha : Nc (Γ ++ negL (Δ₁ ++ (A.imp B) :: Δ₂)) A := by
      refine .botC (.impE (.nax (List.mem_cons_of_mem _ hm)) (.impI ?_))
      exact nc_efq _ B (.impE (.nax (List.mem_cons_of_mem _ List.mem_cons_self))
        (.nax List.mem_cons_self))
    have hnb : Nc (Γ ++ negL (Δ₁ ++ (A.imp B) :: Δ₂)) B.neg :=
      .impI (.impE (.nax (List.mem_cons_of_mem _ hm)) (.impI (.nax (List.mem_cons_of_mem _
        List.mem_cons_self))))
    refine nc_cut ha (nc_cut (nc_weak_cons _ hnb) (nc_weakening (fun X hX ↦ ?_) ih))
    simp only [List.mem_append, List.mem_cons, negL_append, negL_cons] at hX ⊢
    rcases hX with (rfl | hΓ) | hΔ₁ | rfl | hΔ₂
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl hΓ))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hΔ₁)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hΔ₂))))
  | @cut A Γ Δ _ _ ih₁ ih₂ =>
    have ha : Nc (Γ ++ negL Δ) A := by
      refine .botC (nc_weakening (fun X hX ↦ ?_) ih₁)
      simp only [List.mem_append, negL_cons, List.mem_cons] at hX ⊢
      rcases hX with hΓ | rfl | hΔ
      · exact Or.inr (Or.inl hΓ)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hΔ)
    refine nc_cut ha (nc_weakening (fun X hX ↦ ?_) ih₂)
    simp only [List.mem_append, List.mem_cons] at hX ⊢
    rcases hX with (rfl | hΓ) | hΔ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hΓ)
    · exact Or.inr (Or.inr hΔ)

private lemma nc_bigOr_of_nc_neg (Δ Γ : List (IntFormula α))
    (h : Nc (Γ ++ negL Δ) .bot) : Nc Γ (bigOr Δ) := by
  induction Δ generalizing Γ with
  | nil =>
    simp only [negL_nil, List.append_nil, bigOr_nil] at h ⊢
    exact h
  | cons A Δ ih =>
    refine .botC ?_
    have hna : Nc ((A.or (bigOr Δ)).neg :: Γ) A.neg :=
      .impI (.impE (.nax (List.mem_cons_of_mem _ List.mem_cons_self))
        (.orI1 (.nax List.mem_cons_self)))
    have hsub : Nc ((A.or (bigOr Δ)).neg :: Γ ++ negL Δ) .bot := by
      refine nc_cut (nc_weak_append_right _ hna) (nc_weakening (fun X hX ↦ ?_) h)
      simp only [List.mem_cons, List.mem_append, negL_cons] at hX ⊢
      rcases hX with hΓ | rfl | hΔ
      · exact Or.inr (Or.inl (Or.inr hΓ))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hΔ)
    have hbig : Nc ((A.or (bigOr Δ)).neg :: Γ) (bigOr Δ) := ih _ hsub
    exact .impE (.nax List.mem_cons_self) (.orI2 hbig)

/-- Every derivable sequent `Γ ⊃ Δ` translates to natural deduction `Γ ⊢ ⋁ Δ` (`G_to_Nc`). -/
theorem g_to_nc (Γ Δ : List (IntFormula α)) (h : G Γ Δ) : Nc Γ (bigOr Δ) :=
  nc_bigOr_of_nc_neg Δ Γ (g_to_nc_neg Γ Δ h)

/-! ### Structural Weakening for `G` and Translation from `Nc` to `G` -/

private lemma split_append_eq_append_cons {β : Type u} {Γ₁ Γ₂ Λ₁ Λ₂ : List β} {X : β}
    (h : Γ₁ ++ Γ₂ = Λ₁ ++ X :: Λ₂) :
    (∃ Γ₁', Γ₁ = Λ₁ ++ X :: Γ₁' ∧ Λ₂ = Γ₁' ++ Γ₂) ∨
      (∃ Γ₂', Λ₁ = Γ₁ ++ Γ₂' ∧ Γ₂ = Γ₂' ++ X :: Λ₂) := by
  induction Γ₁ generalizing Λ₁ with
  | nil =>
    simp only [List.nil_append] at h
    exact Or.inr ⟨Λ₁, rfl, h⟩
  | cons y Γ₁ ih =>
    cases Λ₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact Or.inl ⟨Γ₁, by simp [h.1], h.2.symm⟩
    | cons z Λ₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨Γ₁', h₁, h₂⟩ | ⟨Γ₂', h₁, h₂⟩
      · exact Or.inl ⟨Γ₁', by simp [h.1, h₁], h₂⟩
      · exact Or.inr ⟨Γ₂', by simp [h.1, h₁], h₂⟩

private lemma g_weakL_aux {Γ Δ : List (IntFormula α)} (h : G Γ Δ) :
    ∀ (Γ₁ Γ₂ : List (IntFormula α)) (A : IntFormula α),
      Γ = Γ₁ ++ Γ₂ → G (Γ₁ ++ A :: Γ₂) Δ := by
  induction h with
  | @gax X Γ Δ hL hR =>
    intro Γ₁ Γ₂ A hEq
    subst hEq
    refine .gax ?_ hR
    simp only [List.mem_append, List.mem_cons] at hL ⊢
    exact hL.imp_right Or.inr
  | @gBot Γ Δ hbot =>
    intro Γ₁ Γ₂ A hEq
    subst hEq
    refine .gBot ?_
    simp only [List.mem_append, List.mem_cons] at hbot ⊢
    exact hbot.imp_right Or.inr
  | @andL C D Λ₁ Λ₂ Δ _ ih =>
    intro Γ₁ Γ₂ A hEq
    rcases split_append_eq_append_cons hEq.symm with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
    · rw [List.append_assoc, List.cons_append]
      exact .andL (by simpa [List.append_assoc] using ih (Λ₁ ++ C :: D :: Γ₁') Γ₂ A (by simp))
    · simpa only [List.append_assoc, List.cons_append] using
        G.andL (Γ₁ := Γ₁ ++ A :: Γ₂') (Γ₂ := Λ₂)
          (by simpa [List.append_assoc] using ih Γ₁ (Γ₂' ++ C :: D :: Λ₂) A (by simp))
  | @andR C D Γ Δ₁ Δ₂ _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ A hEq
    exact .andR (ih₁ Γ₁ Γ₂ A hEq) (ih₂ Γ₁ Γ₂ A hEq)
  | @orL C D Λ₁ Λ₂ Δ _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ A hEq
    rcases split_append_eq_append_cons hEq.symm with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
    · rw [List.append_assoc, List.cons_append]
      exact .orL (by simpa [List.append_assoc] using ih₁ (Λ₁ ++ C :: Γ₁') Γ₂ A (by simp))
        (by simpa [List.append_assoc] using ih₂ (Λ₁ ++ D :: Γ₁') Γ₂ A (by simp))
    · simpa only [List.append_assoc, List.cons_append] using
        G.orL (Γ₁ := Γ₁ ++ A :: Γ₂') (Γ₂ := Λ₂)
          (by simpa [List.append_assoc] using ih₁ Γ₁ (Γ₂' ++ C :: Λ₂) A (by simp))
          (by simpa [List.append_assoc] using ih₂ Γ₁ (Γ₂' ++ D :: Λ₂) A (by simp))
  | @orR C D Γ Δ₁ Δ₂ _ ih =>
    intro Γ₁ Γ₂ A hEq
    exact .orR (ih Γ₁ Γ₂ A hEq)
  | @impL C D Λ₁ Λ₂ Δ _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ A hEq
    rcases split_append_eq_append_cons hEq.symm with ⟨Γ₁', rfl, rfl⟩ | ⟨Γ₂', rfl, rfl⟩
    · rw [List.append_assoc, List.cons_append]
      exact .impL (by simpa [List.append_assoc] using ih₁ (Λ₁ ++ D :: Γ₁') Γ₂ A (by simp))
        (by simpa [List.append_assoc] using ih₂ (Λ₁ ++ Γ₁') Γ₂ A (by simp))
    · simpa only [List.append_assoc, List.cons_append] using
        G.impL (Γ₁ := Γ₁ ++ A :: Γ₂') (Γ₂ := Λ₂)
          (by simpa [List.append_assoc] using ih₁ Γ₁ (Γ₂' ++ D :: Λ₂) A (by simp))
          (by simpa [List.append_assoc] using ih₂ Γ₁ (Γ₂' ++ Λ₂) A (by simp))
  | @impR C D Γ Δ₁ Δ₂ _ ih =>
    intro Γ₁ Γ₂ A hEq
    exact .impR (ih (C :: Γ₁) Γ₂ A (congrArg (C :: ·) hEq))
  | @cut C Γ Δ _ _ ih₁ ih₂ =>
    intro Γ₁ Γ₂ A hEq
    exact .cut (ih₁ Γ₁ Γ₂ A hEq) (ih₂ (C :: Γ₁) Γ₂ A (congrArg (C :: ·) hEq))

/-- Left structural weakening anywhere in the antecedent (`WeakL`). -/
theorem weakL (Γ₁ Γ₂ Δ : List (IntFormula α)) (A : IntFormula α)
    (h : G (Γ₁ ++ Γ₂) Δ) : G (Γ₁ ++ A :: Γ₂) Δ :=
  g_weakL_aux h Γ₁ Γ₂ A rfl

private lemma g_weakR_aux {Γ Δ : List (IntFormula α)} (h : G Γ Δ) :
    ∀ (Δ₁ Δ₂ : List (IntFormula α)) (A : IntFormula α),
      Δ = Δ₁ ++ Δ₂ → G Γ (Δ₁ ++ A :: Δ₂) := by
  induction h with
  | @gax X Γ Δ hL hR =>
    intro Δ₁ Δ₂ A hEq
    subst hEq
    refine .gax hL ?_
    simp only [List.mem_append, List.mem_cons] at hR ⊢
    exact hR.imp_right Or.inr
  | @gBot Γ Δ hbot =>
    intro Δ₁ Δ₂ _ _
    exact .gBot hbot
  | @andL C D Γ₁ Γ₂ Δ _ ih =>
    intro Δ₁ Δ₂ A hEq
    exact .andL (ih Δ₁ Δ₂ A hEq)
  | @andR C D Γ Λ₁ Λ₂ _ _ ih₁ ih₂ =>
    intro Δ₁ Δ₂ A hEq
    rcases split_append_eq_append_cons hEq.symm with ⟨Δ₁', rfl, rfl⟩ | ⟨Δ₂', rfl, rfl⟩
    · rw [List.append_assoc, List.cons_append]
      exact .andR (by simpa [List.append_assoc] using ih₁ (Λ₁ ++ C :: Δ₁') Δ₂ A (by simp))
        (by simpa [List.append_assoc] using ih₂ (Λ₁ ++ D :: Δ₁') Δ₂ A (by simp))
    · simpa only [List.append_assoc, List.cons_append] using
        G.andR (Δ₁ := Δ₁ ++ A :: Δ₂') (Δ₂ := Λ₂)
          (by simpa [List.append_assoc] using ih₁ Δ₁ (Δ₂' ++ C :: Λ₂) A (by simp))
          (by simpa [List.append_assoc] using ih₂ Δ₁ (Δ₂' ++ D :: Λ₂) A (by simp))
  | @orL C D Γ₁ Γ₂ Δ _ _ ih₁ ih₂ =>
    intro Δ₁ Δ₂ A hEq
    exact .orL (ih₁ Δ₁ Δ₂ A hEq) (ih₂ Δ₁ Δ₂ A hEq)
  | @orR C D Γ Λ₁ Λ₂ _ ih =>
    intro Δ₁ Δ₂ A hEq
    rcases split_append_eq_append_cons hEq.symm with ⟨Δ₁', rfl, rfl⟩ | ⟨Δ₂', rfl, rfl⟩
    · rw [List.append_assoc, List.cons_append]
      exact .orR (by simpa [List.append_assoc] using ih (Λ₁ ++ C :: D :: Δ₁') Δ₂ A (by simp))
    · simpa only [List.append_assoc, List.cons_append] using
        G.orR (Δ₁ := Δ₁ ++ A :: Δ₂') (Δ₂ := Λ₂)
          (by simpa [List.append_assoc] using ih Δ₁ (Δ₂' ++ C :: D :: Λ₂) A (by simp))
  | @impL C D Γ₁ Γ₂ Δ _ _ ih₁ ih₂ =>
    intro Δ₁ Δ₂ A hEq
    exact .impL (ih₁ Δ₁ Δ₂ A hEq) (ih₂ (C :: Δ₁) Δ₂ A (congrArg (C :: ·) hEq))
  | @impR C D Γ Λ₁ Λ₂ _ ih =>
    intro Δ₁ Δ₂ A hEq
    rcases split_append_eq_append_cons hEq.symm with ⟨Δ₁', rfl, rfl⟩ | ⟨Δ₂', rfl, rfl⟩
    · rw [List.append_assoc, List.cons_append]
      exact .impR (by simpa [List.append_assoc] using ih (Λ₁ ++ D :: Δ₁') Δ₂ A (by simp))
    · simpa only [List.append_assoc, List.cons_append] using
        G.impR (Δ₁ := Δ₁ ++ A :: Δ₂') (Δ₂ := Λ₂)
          (by simpa [List.append_assoc] using ih Δ₁ (Δ₂' ++ D :: Λ₂) A (by simp))
  | @cut C Γ Δ _ _ ih₁ ih₂ =>
    intro Δ₁ Δ₂ A hEq
    exact .cut (ih₁ (C :: Δ₁) Δ₂ A (congrArg (C :: ·) hEq)) (ih₂ Δ₁ Δ₂ A hEq)

/-- Right structural weakening anywhere in the succedent (`WeakR`). -/
theorem weakR (Γ Δ₁ Δ₂ : List (IntFormula α)) (A : IntFormula α)
    (h : G Γ (Δ₁ ++ Δ₂)) : G Γ (Δ₁ ++ A :: Δ₂) :=
  g_weakR_aux h Δ₁ Δ₂ A rfl

/-- Translation from classical natural deduction `Γ ⊢ A` to sequent calculus `Γ ⊃ [A]`
(`Nc_to_G`). -/
theorem nc_to_g (Γ : List (IntFormula α)) (A : IntFormula α) (h : Nc Γ A) : G Γ [A] := by
  induction h with
  | nax hm => exact .gax hm List.mem_cons_self
  | impI _ ih => exact .impR (Δ₁ := []) (Δ₂ := []) ih
  | @impE Γ A B _ _ ih₁ ih₂ =>
    refine .cut (A := A.imp B) (weakR Γ [A.imp B] [] B ih₁) ?_
    exact .impL (Γ₁ := []) (Γ₂ := Γ) (.gax List.mem_cons_self List.mem_cons_self)
      (weakR Γ [A] [] B ih₂)
  | @botC Γ A _ ih =>
    have hleft : G Γ [A.neg, A] := by
      rw [IntFormula.neg_def]
      exact .impR (Δ₁ := []) (Δ₂ := [A])
        (.gax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self))
    have hright : G (A.neg :: Γ) [A] :=
      .cut (A := .bot) (weakR (A.neg :: Γ) [.bot] [] A ih) (.gBot List.mem_cons_self)
    exact .cut hleft hright
  | andI _ _ ih₁ ih₂ => exact .andR (Δ₁ := []) (Δ₂ := []) ih₁ ih₂
  | @andE1 Γ A B _ ih =>
    exact .cut (A := A.and B) (weakR Γ [A.and B] [] A ih)
      (.andL (Γ₁ := []) (.gax List.mem_cons_self List.mem_cons_self))
  | @andE2 Γ A B _ ih =>
    exact .cut (A := A.and B) (weakR Γ [A.and B] [] B ih)
      (.andL (Γ₁ := []) (.gax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
  | @orI1 Γ A B _ ih => exact .orR (Δ₁ := []) (Δ₂ := []) (weakR Γ [A] [] B ih)
  | @orI2 Γ A B _ ih => exact .orR (Δ₁ := []) (Δ₂ := []) (weakR Γ [] [B] A ih)
  | @orE Γ A B C _ _ _ ih₀ ih₁ ih₂ =>
    exact .cut (A := A.or B) (weakR Γ [A.or B] [] C ih₀) (.orL (Γ₁ := []) ih₁ ih₂)

/-- Bidirectional equivalence between natural deduction `Nc Γ A` and singleton-succedent sequents
`G Γ [A]`. -/
theorem nc_iff_g_singleton (Γ : List (IntFormula α)) (A : IntFormula α) : Nc Γ A ↔ G Γ [A] := by
  refine ⟨nc_to_g Γ A, fun h ↦ ?_⟩
  have hdisj : Nc Γ (A.or .bot) := g_to_nc Γ [A] h
  exact .orE hdisj (.nax List.mem_cons_self) (nc_efq _ A (.nax List.mem_cons_self))

private lemma g_bigOr_self (Δ : List (IntFormula α)) : G [bigOr Δ] Δ := by
  induction Δ with
  | nil =>
    rw [bigOr_nil]
    exact .gBot List.mem_cons_self
  | cons A Δ ih =>
    rw [bigOr_cons]
    refine .orL (Γ₁ := []) (Γ₂ := []) (.gax List.mem_cons_self List.mem_cons_self) ?_
    exact weakR [bigOr Δ] [] Δ A ih

private lemma g_weakL_append_right {Γ₁ Δ : List (IntFormula α)} (Γ₂ : List (IntFormula α))
    (h : G Γ₁ Δ) : G (Γ₁ ++ Γ₂) Δ := by
  induction Γ₂ with
  | nil => simpa using h
  | cons B Γ₂ ih => exact weakL Γ₁ Γ₂ Δ B ih

private lemma g_weakR_append_right {Γ Δ₁ : List (IntFormula α)} (Δ₂ : List (IntFormula α))
    (h : G Γ Δ₁) : G Γ (Δ₁ ++ Δ₂) := by
  induction Δ₂ with
  | nil => simpa using h
  | cons B Δ₂ ih => exact weakR Γ Δ₁ Δ₂ B ih

/-- Bidirectional equivalence between sequent provability `G Γ Δ` and natural deduction
`Nc Γ (bigOr Δ)`. -/
theorem g_iff_nc_bigOr (Γ Δ : List (IntFormula α)) : G Γ Δ ↔ Nc Γ (bigOr Δ) :=
  ⟨g_to_nc Γ Δ, fun h ↦ .cut (A := bigOr Δ)
    (g_weakR_append_right Δ (nc_to_g Γ (bigOr Δ) h))
    (g_weakL_append_right Γ (g_bigOr_self Δ))⟩

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness over `ℕ`: excluded middle `[] ⊃ [p₀, ¬p₀]` is derivable in `G`. -/
theorem exists_g_nat : ∃ Γ Δ : List (IntFormula ℕ), G Γ Δ :=
  ⟨[], [.var 0, (IntFormula.var 0).neg], by
    rw [IntFormula.neg_def]
    exact .impR (Δ₁ := [.var 0]) (Δ₂ := [])
      (.gax List.mem_cons_self List.mem_cons_self)⟩

/-- Separation witness over `ℕ`: `[] ⊃ [p₀]` is not derivable in `G`. -/
theorem exists_not_g_nat : ∃ Γ Δ : List (IntFormula ℕ), ¬ G Γ Δ :=
  ⟨[], [.var 0], fun h ↦ by
    have hnc := (nc_iff_g_singleton [] (.var 0)).mpr h
    have hv := (valid_iff.mp (nc_soundness (.var 0) hnc)) (fun _ ↦ false)
    rw [IntFormula.eval_var] at hv
    exact Bool.false_ne_true hv⟩

end Sequent

end Papers.arxiv_1503_08744
