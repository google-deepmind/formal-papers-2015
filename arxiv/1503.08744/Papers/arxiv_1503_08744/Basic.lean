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

public import PaperLib.Logic.Intuitionistic.Lindenbaum

/-!
# Propositional Calculus: Syntax, Boolean Semantics, and Natural Deduction

Formalization of basic propositional syntax helpers, Boolean valuation semantics, and
context-sharing classical natural deduction (`Nc`) from Floris van Doorn's *Propositional Calculus
in Coq* (`arXiv:1503.08744v2`, Section 2 and `a_base` / `b_soundness`).

Propositional formulas with primitive variables, falsum, conjunction, disjunction, and implication
(with negation $\neg A \coloneqq A \to \bot$ and verum $\top \coloneqq \neg \bot$) are represented
by the canonical `PaperLib.IntFormula α` carrier from `PaperLib.Logic.Intuitionistic.Lindenbaum`,
and Boolean valuation semantics is given by `PaperLib.IntFormula.eval (H := Bool)`.

## Main declarations

- `Papers.arxiv_1503_08744.mapFoldRight`: right-associative mapped list fold (`a_base`).
- `Papers.arxiv_1503_08744.Satisfies`, `Papers.arxiv_1503_08744.Models`,
  `Papers.arxiv_1503_08744.Valid`: Boolean valuation satisfaction and validity for list-context
  propositional formulas (`b_soundness`).
- `Papers.arxiv_1503_08744.Nc`, `Papers.arxiv_1503_08744.Provable`,
  `Papers.arxiv_1503_08744.PropSoundness`, `Papers.arxiv_1503_08744.PropCompleteness`:
  context-sharing classical natural deduction calculus (`Γ ⊢ A`) and metatheory targets.
- `Papers.arxiv_1503_08744.nc_weakening`, `Papers.arxiv_1503_08744.nc_cut`,
  `Papers.arxiv_1503_08744.nc_efq`, `Papers.arxiv_1503_08744.nc_dne`,
  `Papers.arxiv_1503_08744.nc_lem`, `Papers.arxiv_1503_08744.nc_deduction_iff`: structural and
  classical derived rules for `Nc`.
- `Papers.arxiv_1503_08744.nc_soundness_general`, `Papers.arxiv_1503_08744.nc_soundness`: general
  and closed soundness theorems for classical natural deduction.

## Source correspondence

- `paper.tex`, Section 2 (Definitions and Soundness):
  - `a_base`: `Papers.arxiv_1503_08744.mapFoldRight` (line 296); `PropVars` generalized to
    arbitrary `α : Type u` (with classical decidable equality in proofs).
  - `b_soundness`: `PaperLib.IntFormula` (`PropF`), `PaperLib.IntFormula.neg` (`Neg`),
    `PaperLib.IntFormula.top` (`Top`), `PaperLib.IntFormula.eval` (`TrueQ`), `Satisfies`, `Models`,
    `Valid`, `Nc`, `Provable`, `PropSoundness`, `PropCompleteness`, `nc_soundness_general`
    (footnote 1), `nc_soundness` (`Soundness`).
-/

public section

universe u v

namespace Papers.arxiv_1503_08744

/-! ### List Folding Helper (`a_base`) -/

/-- Right-associative mapped list fold:
`mapFoldRight f g a [x₀, …, xₙ] = g (f x₀) (g (f x₁) … (g (f xₙ) a))`. -/
@[expose]
def mapFoldRight {A : Type u} {B : Type v} (f : B → A) (g : A → A → A) (a : A) : List B → A
  | [] => a
  | b :: l₂ => g (f b) (mapFoldRight f g a l₂)

/-- Definitional expansion of `Papers.arxiv_1503_08744.mapFoldRight`. -/
lemma mapFoldRight_def {A : Type u} {B : Type v} (f : B → A) (g : A → A → A) (a : A) :
    ∀ l : List B, mapFoldRight f g a l = match l with
      | [] => a
      | b :: l₂ => g (f b) (mapFoldRight f g a l₂)
  | [] => rfl
  | _ :: _ => rfl

/-- `mapFoldRight` on the empty list returns the base element `a`. -/
@[simp, grind =] theorem mapFoldRight_nil {A : Type u} {B : Type v} (f : B → A) (g : A → A → A)
    (a : A) : mapFoldRight f g a [] = a := rfl

/-- `mapFoldRight` on `b :: l₂` applies `g (f b)` to the recursive fold on `l₂`. -/
@[simp, grind =] theorem mapFoldRight_cons {A : Type u} {B : Type v} (f : B → A) (g : A → A → A)
    (a : A) (b : B) (l₂ : List B) :
    mapFoldRight f g a (b :: l₂) = g (f b) (mapFoldRight f g a l₂) := rfl

/-! ### Boolean Valuation Semantics (`b_soundness`) -/

section Semantics

variable {α : Type u}

/-- Boolean conjunction evaluation matches `&&`. -/
theorem eval_bool_and (v : α → Bool) (B C : IntFormula α) :
    (B.and C).eval v = (B.eval v && C.eval v) := by
  simp only [IntFormula.eval_and]
  cases B.eval v <;> cases C.eval v <;> rfl

/-- Boolean disjunction evaluation matches `||`. -/
theorem eval_bool_or (v : α → Bool) (B C : IntFormula α) :
    (B.or C).eval v = (B.eval v || C.eval v) := by
  simp only [IntFormula.eval_or]
  cases B.eval v <;> cases C.eval v <;> rfl

/-- Boolean implication evaluation matches `!B.eval v || C.eval v`. -/
theorem eval_bool_imp (v : α → Bool) (B C : IntFormula α) :
    (B.imp C).eval v = (!(B.eval v) || C.eval v) := by
  simp only [IntFormula.eval_imp]
  cases B.eval v <;> cases C.eval v <;> rfl

/-- Boolean negation evaluation matches `!(B.eval v)`. -/
theorem eval_bool_neg (v : α → Bool) (B : IntFormula α) :
    B.neg.eval v = !(B.eval v) := by
  simp only [IntFormula.eval_neg]
  cases B.eval v <;> rfl

/-- Boolean verum evaluates to `true`. -/
theorem eval_bool_top (v : α → Bool) :
    (IntFormula.top : IntFormula α).eval v = true := by
  simp only [IntFormula.eval_top]
  rfl

/-- Boolean implication `B.imp C` evaluates to `true` iff `B.eval v = true → C.eval v = true`. -/
theorem eval_imp_eq_true_iff (v : α → Bool) (B C : IntFormula α) :
    (B.imp C).eval v = true ↔ (B.eval v = true → C.eval v = true) := by
  rw [eval_bool_imp]
  cases B.eval v <;> cases C.eval v <;> simp

/-- Boolean conjunction `B.and C` evaluates to `true` iff both `B` and `C` evaluate to `true`. -/
theorem eval_and_eq_true_iff (v : α → Bool) (B C : IntFormula α) :
    (B.and C).eval v = true ↔ B.eval v = true ∧ C.eval v = true := by
  rw [eval_bool_and, Bool.and_eq_true]

/-- Boolean disjunction `B.or C` evaluates to `true` iff `B` or `C` evaluates to `true`. -/
theorem eval_or_eq_true_iff (v : α → Bool) (B C : IntFormula α) :
    (B.or C).eval v = true ↔ B.eval v = true ∨ C.eval v = true := by
  rw [eval_bool_or, Bool.or_eq_true]

/-- Boolean negation `B.neg` evaluates to `true` iff `B.eval v ≠ true`. -/
theorem eval_neg_eq_true_iff (v : α → Bool) (B : IntFormula α) :
    B.neg.eval v = true ↔ B.eval v ≠ true := by
  rw [eval_bool_neg]
  cases B.eval v <;> simp

/-- A Boolean valuation `v : α → Bool` satisfies a list context `Γ` if every formula `A ∈ Γ`
evaluates to `true` under `v`. -/
@[expose]
def Satisfies (v : α → Bool) (Γ : List (IntFormula α)) : Prop :=
  ∀ A ∈ Γ, A.eval v = true

/-- Definitional expansion of `Satisfies`. -/
lemma satisfies_def (v : α → Bool) (Γ : List (IntFormula α)) :
    Satisfies v Γ = ∀ A ∈ Γ, A.eval v = true := rfl

/-- Characterization of `Satisfies v Γ`. -/
@[grind =] theorem satisfies_iff {v : α → Bool} {Γ : List (IntFormula α)} :
    Satisfies v Γ ↔ ∀ A ∈ Γ, A.eval v = true := Iff.rfl

/-- Every valuation satisfies the empty context `[]`. -/
theorem satisfies_nil (v : α → Bool) : Satisfies v [] := fun _ h ↦ nomatch h

/-- Valuation satisfaction of `A :: Γ` splits into satisfaction of `A` and of `Γ`. -/
theorem satisfies_cons (v : α → Bool) (A : IntFormula α) (Γ : List (IntFormula α)) :
    Satisfies v (A :: Γ) ↔ A.eval v = true ∧ Satisfies v Γ := by
  simp only [satisfies_iff, List.mem_cons, forall_eq_or_imp]

/-- Valuation satisfaction of `Γ₁ ++ Γ₂` splits into satisfaction of `Γ₁` and of `Γ₂`. -/
theorem satisfies_append (v : α → Bool) (Γ₁ Γ₂ : List (IntFormula α)) :
    Satisfies v (Γ₁ ++ Γ₂) ↔ Satisfies v Γ₁ ∧ Satisfies v Γ₂ := by
  simp only [satisfies_iff, List.mem_append]
  exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun A hA ↦ h A (Or.inr hA)⟩,
    fun ⟨h₁, h₂⟩ A hA ↦ hA.elim (h₁ A) (h₂ A)⟩

/-- Satisfaction is antitone in list membership inclusion. -/
theorem Satisfies.mono {v : α → Bool} {Γ₁ Γ₂ : List (IntFormula α)}
    (hsub : ∀ A ∈ Γ₁, A ∈ Γ₂) (h : Satisfies v Γ₂) : Satisfies v Γ₁ :=
  fun A hA ↦ h A (hsub A hA)

/-- Semantic consequence `Γ ⊨ A`: every Boolean valuation satisfying `Γ` makes `A` true. -/
@[expose]
def Models (Γ : List (IntFormula α)) (A : IntFormula α) : Prop :=
  ∀ v : α → Bool, Satisfies v Γ → A.eval v = true

/-- Definitional expansion of `Models`. -/
lemma models_def (Γ : List (IntFormula α)) (A : IntFormula α) :
    Models Γ A = ∀ v : α → Bool, Satisfies v Γ → A.eval v = true := rfl

/-- Characterization of `Models Γ A`. -/
@[grind =] theorem models_iff {Γ : List (IntFormula α)} {A : IntFormula α} :
    Models Γ A ↔ ∀ v : α → Bool, Satisfies v Γ → A.eval v = true := Iff.rfl

/-- Classical propositional validity of `A`: `[] ⊨ A`. -/
@[expose]
def Valid (A : IntFormula α) : Prop := Models [] A

/-- Definitional expansion of `Valid`. -/
lemma valid_def (A : IntFormula α) : Valid A = Models [] A := rfl

/-- `Valid A` holds iff every Boolean valuation `v : α → Bool` evaluates `A` to `true`. -/
@[grind =] theorem valid_iff {A : IntFormula α} :
    Valid A ↔ ∀ v : α → Bool, A.eval v = true := by
  simp only [valid_def, models_iff]
  exact ⟨fun h v ↦ h v (satisfies_nil v), fun h v _ ↦ h v⟩

end Semantics

/-! ### Classical Natural Deduction Calculus (`Nc`) -/

/-- Context-sharing classical natural deduction `Γ ⊢ A` (`Nc Γ A`) over list contexts `Γ`. -/
inductive Nc {α : Type u} : List (IntFormula α) → IntFormula α → Prop
  /-- Assumption rule: if `A ∈ Γ`, then `Γ ⊢ A`. -/
  | nax {Γ : List (IntFormula α)} {A : IntFormula α} : A ∈ Γ → Nc Γ A
  /-- Implication introduction: `A :: Γ ⊢ B` implies `Γ ⊢ A → B`. -/
  | impI {Γ : List (IntFormula α)} {A B : IntFormula α} : Nc (A :: Γ) B → Nc Γ (A.imp B)
  /-- Implication elimination (modus ponens): `Γ ⊢ A → B` and `Γ ⊢ A` imply `Γ ⊢ B`. -/
  | impE {Γ : List (IntFormula α)} {A B : IntFormula α} :
      Nc Γ (A.imp B) → Nc Γ A → Nc Γ B
  /-- Classical reductio ad absurdum: `¬A :: Γ ⊢ ⊥` implies `Γ ⊢ A`. -/
  | botC {Γ : List (IntFormula α)} {A : IntFormula α} : Nc (A.neg :: Γ) .bot → Nc Γ A
  /-- Conjunction introduction: `Γ ⊢ A` and `Γ ⊢ B` imply `Γ ⊢ A ∧ B`. -/
  | andI {Γ : List (IntFormula α)} {A B : IntFormula α} : Nc Γ A → Nc Γ B → Nc Γ (A.and B)
  /-- Left conjunction elimination: `Γ ⊢ A ∧ B` implies `Γ ⊢ A`. -/
  | andE1 {Γ : List (IntFormula α)} {A B : IntFormula α} : Nc Γ (A.and B) → Nc Γ A
  /-- Right conjunction elimination: `Γ ⊢ A ∧ B` implies `Γ ⊢ B`. -/
  | andE2 {Γ : List (IntFormula α)} {A B : IntFormula α} : Nc Γ (A.and B) → Nc Γ B
  /-- Left disjunction introduction: `Γ ⊢ A` implies `Γ ⊢ A ∨ B`. -/
  | orI1 {Γ : List (IntFormula α)} {A B : IntFormula α} : Nc Γ A → Nc Γ (A.or B)
  /-- Right disjunction introduction: `Γ ⊢ B` implies `Γ ⊢ A ∨ B`. -/
  | orI2 {Γ : List (IntFormula α)} {A B : IntFormula α} : Nc Γ B → Nc Γ (A.or B)
  /-- Disjunction elimination: `Γ ⊢ A ∨ B`, `A :: Γ ⊢ C`, and `B :: Γ ⊢ C` imply `Γ ⊢ C`. -/
  | orE {Γ : List (IntFormula α)} {A B C : IntFormula α} :
      Nc Γ (A.or B) → Nc (A :: Γ) C → Nc (B :: Γ) C → Nc Γ C

section Calculus

variable {α : Type u}

/-- Closed natural-deduction provability: `[] ⊢ A`. -/
@[expose]
def Provable (A : IntFormula α) : Prop := Nc [] A

/-- Definitional expansion of `Provable`. -/
lemma provable_def (A : IntFormula α) : Provable A = Nc [] A := rfl

/-- Characterization of `Provable A` as `Nc [] A`. -/
@[simp, grind =] theorem provable_iff {A : IntFormula α} : Provable A ↔ Nc [] A := Iff.rfl

/-- Statement of soundness for classical natural deduction over variable type `α`. -/
@[expose]
def PropSoundness (α : Type u) : Prop := ∀ A : IntFormula α, Provable A → Valid A

/-- Definitional expansion of `PropSoundness`. -/
lemma propSoundness_def (α : Type u) :
    PropSoundness α = ∀ A : IntFormula α, Provable A → Valid A := rfl

/-- Characterization of `PropSoundness α`. -/
@[grind =] theorem propSoundness_iff (α : Type u) :
    PropSoundness α ↔ ∀ A : IntFormula α, Provable A → Valid A := Iff.rfl

/-- Statement of completeness for classical natural deduction over variable type `α`. -/
@[expose]
def PropCompleteness (α : Type u) : Prop := ∀ A : IntFormula α, Valid A → Provable A

/-- Definitional expansion of `PropCompleteness`. -/
lemma propCompleteness_def (α : Type u) :
    PropCompleteness α = ∀ A : IntFormula α, Valid A → Provable A := rfl

/-- Characterization of `PropCompleteness α`. -/
@[grind =] theorem propCompleteness_iff (α : Type u) :
    PropCompleteness α ↔ ∀ A : IntFormula α, Valid A → Provable A := Iff.rfl

/-- Context-inclusion weakening for `Nc`. -/
theorem nc_weakening {Γ Γ' : List (IntFormula α)} {A : IntFormula α}
    (hsub : ∀ X ∈ Γ, X ∈ Γ') (h : Nc Γ A) : Nc Γ' A := by
  induction h generalizing Γ' with
  | nax hm => exact .nax (hsub _ hm)
  | impI _ ih =>
    exact .impI (ih fun X hX ↦ (List.mem_cons.mp hX).elim
      (fun hEq ↦ hEq ▸ List.mem_cons_self) (fun hm ↦ List.mem_cons_of_mem _ (hsub X hm)))
  | impE _ _ ih₁ ih₂ => exact .impE (ih₁ hsub) (ih₂ hsub)
  | botC _ ih =>
    exact .botC (ih fun X hX ↦ (List.mem_cons.mp hX).elim
      (fun hEq ↦ hEq ▸ List.mem_cons_self) (fun hm ↦ List.mem_cons_of_mem _ (hsub X hm)))
  | andI _ _ ih₁ ih₂ => exact .andI (ih₁ hsub) (ih₂ hsub)
  | andE1 _ ih => exact .andE1 (ih hsub)
  | andE2 _ ih => exact .andE2 (ih hsub)
  | orI1 _ ih => exact .orI1 (ih hsub)
  | orI2 _ ih => exact .orI2 (ih hsub)
  | orE _ _ _ ih₀ ih₁ ih₂ =>
    refine .orE (ih₀ hsub) (ih₁ fun X hX ↦ ?_) (ih₂ fun X hX ↦ ?_)
    · exact (List.mem_cons.mp hX).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
        (fun hm ↦ List.mem_cons_of_mem _ (hsub X hm))
    · exact (List.mem_cons.mp hX).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
        (fun hm ↦ List.mem_cons_of_mem _ (hsub X hm))

/-- Single-hypothesis prepending weakening for `Nc`. -/
theorem nc_weak_cons (B : IntFormula α) {Γ : List (IntFormula α)} {A : IntFormula α}
    (h : Nc Γ A) : Nc (B :: Γ) A :=
  nc_weakening (fun _ hX ↦ List.mem_cons_of_mem B hX) h

/-- Left list-append weakening for `Nc`. -/
theorem nc_weak_append_left (Γ₁ : List (IntFormula α)) {Γ₂ : List (IntFormula α)}
    {A : IntFormula α} (h : Nc Γ₂ A) : Nc (Γ₁ ++ Γ₂) A :=
  nc_weakening (fun _ hX ↦ List.mem_append_right Γ₁ hX) h

/-- Right list-append weakening for `Nc`. -/
theorem nc_weak_append_right {Γ₁ : List (IntFormula α)} (Γ₂ : List (IntFormula α))
    {A : IntFormula α} (h : Nc Γ₁ A) : Nc (Γ₁ ++ Γ₂) A :=
  nc_weakening (fun _ hX ↦ List.mem_append_left Γ₂ hX) h

/-- Ex falso quodlibet in `Nc`: `Γ ⊢ ⊥` implies `Γ ⊢ A`. -/
theorem nc_efq (Γ : List (IntFormula α)) (A : IntFormula α) (h : Nc Γ .bot) : Nc Γ A :=
  .botC (nc_weak_cons A.neg h)

/-- Verum is derivable in `Nc` from any context. -/
theorem nc_top (Γ : List (IntFormula α)) : Nc Γ IntFormula.top := by
  rw [IntFormula.top_def]
  exact .impI (.nax List.mem_cons_self)

/-- Deduction characterization for `Nc`: `A :: Γ ⊢ B ↔ Γ ⊢ A → B`. -/
theorem nc_deduction_iff {Γ : List (IntFormula α)} {A B : IntFormula α} :
    Nc (A :: Γ) B ↔ Nc Γ (A.imp B) :=
  ⟨.impI, fun h ↦ .impE (nc_weak_cons A h) (.nax List.mem_cons_self)⟩

/-- Cut rule for `Nc`: `Γ ⊢ A` and `A :: Γ ⊢ B` imply `Γ ⊢ B`. -/
theorem nc_cut {Γ : List (IntFormula α)} {A B : IntFormula α}
    (hA : Nc Γ A) (hB : Nc (A :: Γ) B) : Nc Γ B :=
  .impE (.impI hB) hA

/-- Double-negation elimination theorem `Γ ⊢ ¬¬A → A` in `Nc`. -/
theorem nc_dne (Γ : List (IntFormula α)) (A : IntFormula α) : Nc Γ (A.neg.neg.imp A) := by
  refine .impI (.botC (.impE (.nax (List.mem_cons_of_mem _ List.mem_cons_self)) ?_))
  exact .nax List.mem_cons_self

/-- Law of excluded middle `Γ ⊢ A ∨ ¬A` in `Nc`. -/
theorem nc_lem (Γ : List (IntFormula α)) (A : IntFormula α) : Nc Γ (A.or A.neg) := by
  refine .botC (.impE (.nax List.mem_cons_self) (.orI2 (.impI ?_)))
  exact .impE (.nax (List.mem_cons_of_mem _ List.mem_cons_self))
    (.orI1 (.nax List.mem_cons_self))

/-- Transitivity of implication in `Nc`. -/
theorem nc_imp_trans {Γ : List (IntFormula α)} {A B C : IntFormula α}
    (h₁ : Nc Γ (A.imp B)) (h₂ : Nc Γ (B.imp C)) : Nc Γ (A.imp C) :=
  .impI (.impE (nc_weak_cons A h₂) (.impE (nc_weak_cons A h₁) (.nax List.mem_cons_self)))

/-! ### Soundness (`b_soundness`) -/

/-- General soundness of `Nc`: every derivable sequent `Γ ⊢ A` is semantically valid
(`Γ ⊨ A`). -/
theorem nc_soundness_general {Γ : List (IntFormula α)} {A : IntFormula α}
    (h : Nc Γ A) : Models Γ A := by
  rw [models_iff]
  intro v hv
  induction h with
  | nax hm => exact hv _ hm
  | impI _ ih =>
    rw [eval_imp_eq_true_iff]
    intro hA
    exact ih ((satisfies_cons v _ _).mpr ⟨hA, hv⟩)
  | impE _ _ ih₁ ih₂ =>
    exact (eval_imp_eq_true_iff v _ _).mp (ih₁ hv) (ih₂ hv)
  | botC _ ih =>
    by_contra hA
    have hbot := ih ((satisfies_cons v _ _).mpr ⟨(eval_neg_eq_true_iff v _).mpr hA, hv⟩)
    rw [IntFormula.eval_bot] at hbot
    exact Bool.false_ne_true hbot
  | andI _ _ ih₁ ih₂ =>
    exact (eval_and_eq_true_iff v _ _).mpr ⟨ih₁ hv, ih₂ hv⟩
  | andE1 _ ih =>
    exact ((eval_and_eq_true_iff v _ _).mp (ih hv)).1
  | andE2 _ ih =>
    exact ((eval_and_eq_true_iff v _ _).mp (ih hv)).2
  | orI1 _ ih =>
    exact (eval_or_eq_true_iff v _ _).mpr (Or.inl (ih hv))
  | orI2 _ ih =>
    exact (eval_or_eq_true_iff v _ _).mpr (Or.inr (ih hv))
  | orE _ _ _ ih₀ ih₁ ih₂ =>
    rcases (eval_or_eq_true_iff v _ _).mp (ih₀ hv) with hA | hB
    · exact ih₁ ((satisfies_cons v _ _).mpr ⟨hA, hv⟩)
    · exact ih₂ ((satisfies_cons v _ _).mpr ⟨hB, hv⟩)

/-- Soundness of classical natural deduction for closed provability (`Soundness`). -/
theorem nc_soundness : PropSoundness α :=
  fun _ h ↦ nc_soundness_general h

/-! ### Non-Vacuity and Separation Witnesses -/

/-- Non-vacuity witness over `ℕ`: excluded middle `p₀ ∨ ¬p₀` is provable in `Nc`. -/
theorem exists_nc_provable_nat : ∃ A : IntFormula ℕ, Provable A :=
  ⟨(IntFormula.var 0).or (IntFormula.var 0).neg, nc_lem [] (IntFormula.var 0)⟩

/-- Separation witness over `ℕ`: atomic variable `p₀` is not provable in `Nc`. -/
theorem exists_not_nc_provable_nat : ∃ A : IntFormula ℕ, ¬ Provable A :=
  ⟨IntFormula.var 0, fun h ↦ by
    have hv := (valid_iff.mp (nc_soundness (IntFormula.var 0) h)) (fun _ ↦ false)
    rw [IntFormula.eval_var] at hv
    exact Bool.false_ne_true hv⟩

/-- Non-vacuity witness over `Empty`: verum `⊤` is provable even with zero variables. -/
theorem exists_nc_provable_empty : ∃ A : IntFormula Empty, Provable A :=
  ⟨IntFormula.top, nc_top []⟩

/-- Consistency witness over `Empty`: falsum `⊥` is not provable. -/
theorem not_nc_provable_bot_empty : ¬ Provable (IntFormula.bot : IntFormula Empty) := fun h ↦ by
  have hv := (valid_iff.mp (nc_soundness IntFormula.bot h)) Empty.elim
  rw [IntFormula.eval_bot] at hv
  exact Bool.false_ne_true hv

end Calculus

end Papers.arxiv_1503_08744
