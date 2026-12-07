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

public import Papers.arxiv_1503_08744.SequentCalculus

/-!
# Propositional Calculus: Semantic Cut Elimination for Sequent Calculus

Formalization of the cut-free sequent calculus with atomic axiom rule (`Gcf`), sequent validity
(`Validates`, `SequentModels`), formula/sequent connective counts (`size`, `sizel`, `sizes`),
soundness of `G`, completeness of `Gcf` by induction on connective size (`gcf_complete_induction`),
and cut elimination (`cut_elimination`) from Floris van Doorn's *Propositional Calculus in Coq*
(`arXiv:1503.08744v2`, Section 5 and `f_cut_elimination`).

## Main declarations

- `Papers.arxiv_1503_08744.Gcf`: cut-free classical sequent calculus (`Γ ⊃c Δ`) with
  atomic-variable axioms.
- `Papers.arxiv_1503_08744.Validates`, `Papers.arxiv_1503_08744.SequentModels`: valuation
  validation and sequent validity (`Γ =⊃ Δ`).
- `Papers.arxiv_1503_08744.size`, `Papers.arxiv_1503_08744.sizel`,
  `Papers.arxiv_1503_08744.sizes`: connective-count complexity measures.
- `Papers.arxiv_1503_08744.g_soundness`: soundness of `G` with respect to `SequentModels`.
- `Papers.arxiv_1503_08744.gcf_complete_induction`: completeness of `Gcf` by induction on
  `sizes Γ Δ`.
- `Papers.arxiv_1503_08744.cut_elimination`, `Papers.arxiv_1503_08744.gcf_to_g`,
  `Papers.arxiv_1503_08744.g_iff_gcf`: cut elimination and equivalence of `G` and `Gcf`.

## Source correspondence

- `paper.tex`, Section 5 (Cut-Elimination):
  - `Gcf` (`⊃c`, line 479), `Validates` (`Validates`, line 489), `SequentModels` (`=⊃`, line 491).
  - `size` (lines 493–505), `sizel` (line 507), `sizes` (line 509).
  - `g_soundness` (Section 5 prose, line 483), `gcf_complete_induction` (`Gcf_complete_induction`,
    line 514), `cut_elimination` (`Cut_elimination`, line 519).
-/

public section

universe u

namespace Papers.arxiv_1503_08744

/-! ### Cut-Free Sequent Calculus (`Gcf`) and Sequent Validity -/

/-- Cut-free classical propositional sequent calculus `Γ ⊃c Δ` (`Gcf Γ Δ`), with the axiom rule
restricted to atomic propositional variables `IntFormula.var P`. -/
inductive Gcf {α : Type u} : List (IntFormula α) → List (IntFormula α) → Prop
  /-- Atomic axiom rule: `var P ∈ Γ` and `var P ∈ Δ` imply `Γ ⊃c Δ`. -/
  | gcfax {P : α} {Γ Δ : List (IntFormula α)} :
      IntFormula.var P ∈ Γ → IntFormula.var P ∈ Δ → Gcf Γ Δ
  /-- Falsum left rule: `⊥ ∈ Γ` implies `Γ ⊃c Δ`. -/
  | gcfBot {Γ Δ : List (IntFormula α)} : .bot ∈ Γ → Gcf Γ Δ
  /-- Conjunction left rule anywhere in the antecedent. -/
  | andL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)} :
      Gcf (Γ₁ ++ A :: B :: Γ₂) Δ → Gcf (Γ₁ ++ A.and B :: Γ₂) Δ
  /-- Conjunction right rule anywhere in the succedent. -/
  | andR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)} :
      Gcf Γ (Δ₁ ++ A :: Δ₂) → Gcf Γ (Δ₁ ++ B :: Δ₂) → Gcf Γ (Δ₁ ++ A.and B :: Δ₂)
  /-- Disjunction left rule anywhere in the antecedent. -/
  | orL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)} :
      Gcf (Γ₁ ++ A :: Γ₂) Δ → Gcf (Γ₁ ++ B :: Γ₂) Δ → Gcf (Γ₁ ++ A.or B :: Γ₂) Δ
  /-- Disjunction right rule anywhere in the succedent. -/
  | orR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)} :
      Gcf Γ (Δ₁ ++ A :: B :: Δ₂) → Gcf Γ (Δ₁ ++ A.or B :: Δ₂)
  /-- Implication left rule anywhere in the antecedent. -/
  | impL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)} :
      Gcf (Γ₁ ++ B :: Γ₂) Δ → Gcf (Γ₁ ++ Γ₂) (A :: Δ) → Gcf (Γ₁ ++ A.imp B :: Γ₂) Δ
  /-- Implication right rule anywhere in the succedent. -/
  | impR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)} :
      Gcf (A :: Γ) (Δ₁ ++ B :: Δ₂) → Gcf Γ (Δ₁ ++ A.imp B :: Δ₂)

section CutElim

variable {α : Type u}

/-- A Boolean valuation `v : α → Bool` validates a succedent list `Δ` if some formula `A ∈ Δ`
evaluates to `true` under `v`. -/
@[expose]
def Validates (v : α → Bool) (Δ : List (IntFormula α)) : Prop :=
  ∃ A ∈ Δ, A.eval v = true

/-- Definitional expansion of `Validates`. -/
lemma validates_def (v : α → Bool) (Δ : List (IntFormula α)) :
    Validates v Δ = ∃ A ∈ Δ, A.eval v = true := rfl

/-- Characterization of `Validates v Δ`. -/
@[grind =] theorem validates_iff {v : α → Bool} {Δ : List (IntFormula α)} :
    Validates v Δ ↔ ∃ A ∈ Δ, A.eval v = true := Iff.rfl

/-- No valuation validates the empty succedent `[]`. -/
theorem validates_nil (v : α → Bool) : ¬ Validates v [] := by
  simp only [validates_iff, List.not_mem_nil, false_and, exists_false, not_false_eq_true]

/-- Validation of `A :: Δ` splits into truth of `A` or validation of `Δ`. -/
theorem validates_cons (v : α → Bool) (A : IntFormula α)
    (Δ : List (IntFormula α)) : Validates v (A :: Δ) ↔ A.eval v = true ∨ Validates v Δ := by
  simp only [validates_iff, List.mem_cons, exists_eq_or_imp]

/-- Validation of `Δ₁ ++ Δ₂` splits into validation of `Δ₁` or `Δ₂`. -/
theorem validates_append (v : α → Bool) (Δ₁ Δ₂ : List (IntFormula α)) :
    Validates v (Δ₁ ++ Δ₂) ↔ Validates v Δ₁ ∨ Validates v Δ₂ := by
  simp only [validates_iff, List.mem_append, or_and_right, exists_or]

/-- Semantic sequent validity `Γ =⊃ Δ`: every valuation satisfying `Γ` validates `Δ`. -/
@[expose]
def SequentModels (Γ Δ : List (IntFormula α)) : Prop :=
  ∀ v : α → Bool, Satisfies v Γ → Validates v Δ

/-- Definitional expansion of `SequentModels`. -/
lemma sequentModels_def (Γ Δ : List (IntFormula α)) :
    SequentModels Γ Δ = ∀ v : α → Bool, Satisfies v Γ → Validates v Δ := rfl

/-- Characterization of `SequentModels Γ Δ`. -/
@[grind =] theorem sequentModels_iff {Γ Δ : List (IntFormula α)} :
    SequentModels Γ Δ ↔ ∀ v : α → Bool, Satisfies v Γ → Validates v Δ := Iff.rfl

/-! ### Connective Size Measures -/

/-- Number of binary logical connectives (`∨`, `∧`, `→`) in a propositional formula (`size`). -/
@[expose]
def size : IntFormula α → ℕ
  | .var _ => 0
  | .bot => 0
  | .or B C => size B + size C + 1
  | .and B C => size B + size C + 1
  | .imp B C => size B + size C + 1

/-- Definitional expansion of `size`. -/
lemma size_def : ∀ A : IntFormula α, size A = match A with
    | .var _ => 0
    | .bot => 0
    | .or B C => size B + size C + 1
    | .and B C => size B + size C + 1
    | .imp B C => size B + size C + 1
  | .var _ | .bot | .or _ _ | .and _ _ | .imp _ _ => rfl

/-- Atomic variables have size `0`. -/
@[simp, grind =] theorem size_var (P : α) : size (.var P) = 0 := rfl
/-- Falsum has size `0`. -/
@[simp, grind =] theorem size_bot : size (.bot : IntFormula α) = 0 := rfl
/-- Size of a disjunction is `size B + size C + 1`. -/
@[simp, grind =] theorem size_or (B C : IntFormula α) :
    size (B.or C) = size B + size C + 1 := rfl
/-- Size of a conjunction is `size B + size C + 1`. -/
@[simp, grind =] theorem size_and (B C : IntFormula α) :
    size (B.and C) = size B + size C + 1 := rfl
/-- Size of an implication is `size B + size C + 1`. -/
@[simp, grind =] theorem size_imp (B C : IntFormula α) :
    size (B.imp C) = size B + size C + 1 := rfl

/-- Total connective count of a formula list (`sizel`). -/
@[expose]
def sizel (Γ : List (IntFormula α)) : ℕ :=
  mapFoldRight size (· + ·) 0 Γ

/-- Definitional expansion of `sizel`. -/
lemma sizel_def (Γ : List (IntFormula α)) : sizel Γ = mapFoldRight size (· + ·) 0 Γ := rfl

/-- Connective count of the empty list is `0`. -/
@[simp, grind =] theorem sizel_nil : sizel ([] : List (IntFormula α)) = 0 := rfl

/-- Connective count of `A :: Γ` is `size A + sizel Γ`. -/
@[simp, grind =] theorem sizel_cons (A : IntFormula α) (Γ : List (IntFormula α)) :
    sizel (A :: Γ) = size A + sizel Γ := rfl

/-- Connective count distributes additively over list append. -/
@[simp, grind =] theorem sizel_append (Γ₁ Γ₂ : List (IntFormula α)) :
    sizel (Γ₁ ++ Γ₂) = sizel Γ₁ + sizel Γ₂ := by
  induction Γ₁ with
  | nil => simp
  | cons A Γ₁ ih => simp [ih, Nat.add_assoc]

/-- Total connective count of a sequent `Γ ⊃ Δ` (`sizes`). -/
@[expose]
def sizes (Γ Δ : List (IntFormula α)) : ℕ :=
  sizel Γ + sizel Δ

/-- Definitional expansion of `sizes`. -/
lemma sizes_def (Γ Δ : List (IntFormula α)) : sizes Γ Δ = sizel Γ + sizel Δ := rfl

/-- Characterization of `sizes Γ Δ`. -/
@[simp, grind =] theorem sizes_eq (Γ Δ : List (IntFormula α)) :
    sizes Γ Δ = sizel Γ + sizel Δ := rfl

/-! ### Soundness of `G` and Completeness of `Gcf` -/

private lemma validates_bigOr_iff (v : α → Bool) (Δ : List (IntFormula α)) :
    Validates v Δ ↔ (bigOr Δ).eval v = true := by
  induction Δ with
  | nil =>
    rw [bigOr_nil, IntFormula.eval_bot]
    simp [validates_iff]
  | cons A Δ ih =>
    rw [bigOr_cons, eval_or_eq_true_iff, validates_cons, ih]

/-- Soundness of the sequent calculus `G` with respect to `SequentModels` (`Γ ⊃ Δ → Γ =⊃ Δ`). -/
theorem g_soundness (Γ Δ : List (IntFormula α)) (h : G Γ Δ) : SequentModels Γ Δ := by
  rw [sequentModels_iff]
  intro v hv
  rw [validates_bigOr_iff]
  exact nc_soundness_general (g_to_nc Γ Δ h) v hv

private lemma exists_split_pos_size {L : List (IntFormula α)} (h : 0 < sizel L) :
    ∃ (L₁ : List (IntFormula α)) (A : IntFormula α) (L₂ : List (IntFormula α)),
      L = L₁ ++ A :: L₂ ∧ 0 < size A := by
  induction L with
  | nil => simp at h
  | cons A L ih =>
    by_cases hA : 0 < size A
    · exact ⟨[], A, L, rfl, hA⟩
    · have hA0 : size A = 0 := Nat.eq_zero_of_not_pos hA
      rw [sizel_cons, hA0, Nat.zero_add] at h
      obtain ⟨L₁, B, L₂, hEq, hB⟩ := ih h
      exact ⟨A :: L₁, B, L₂, congrArg (A :: ·) hEq, hB⟩

private lemma size_eq_zero_of_sizel_eq_zero {L : List (IntFormula α)} (h : sizel L = 0) :
    ∀ A ∈ L, size A = 0 := by
  intro A hA
  induction L with
  | nil => exact nomatch hA
  | cons B L ih =>
    rw [sizel_cons, Nat.add_eq_zero_iff] at h
    rcases List.mem_cons.mp hA with rfl | hA'
    · exact h.1
    · exact ih h.2 hA'

private lemma gcf_of_sizes_eq_zero {Γ Δ : List (IntFormula α)}
    (hΓ0 : sizel Γ = 0) (hΔ0 : sizel Δ = 0) (hval : SequentModels Γ Δ) : Gcf Γ Δ := by
  classical
  by_cases hbot : IntFormula.bot ∈ Γ
  · exact .gcfBot hbot
  · let v : α → Bool := fun P ↦ @decide (IntFormula.var P ∈ Γ) (Classical.propDecidable _)
    have hsat : Satisfies v Γ := by
      rw [satisfies_iff]
      intro A hA
      have hsz := size_eq_zero_of_sizel_eq_zero hΓ0 A hA
      cases A with
      | var P =>
        rw [IntFormula.eval_var]
        simp [v, hA]
      | bot => exact False.elim (hbot hA)
      | or _ _ | and _ _ | imp _ _ => simp at hsz
    obtain ⟨B, hBΔ, hBv⟩ := (sequentModels_iff.mp hval) v hsat
    have hBsz := size_eq_zero_of_sizel_eq_zero hΔ0 B hBΔ
    cases B with
    | var Q =>
      rw [IntFormula.eval_var] at hBv
      have hQΓ : IntFormula.var Q ∈ Γ := by
        simpa [v] using hBv
      exact .gcfax hQΓ hBΔ
    | bot =>
      rw [IntFormula.eval_bot] at hBv
      exact False.elim (Bool.false_ne_true hBv)
    | or _ _ | and _ _ | imp _ _ => simp at hBsz

private lemma sequentModels_andL {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)}
    (h : SequentModels (Γ₁ ++ A.and B :: Γ₂) Δ) :
    SequentModels (Γ₁ ++ A :: B :: Γ₂) Δ := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  refine h v ?_
  rw [satisfies_append, satisfies_cons, satisfies_cons] at hv
  rw [satisfies_append, satisfies_cons, eval_and_eq_true_iff]
  exact ⟨hv.1, ⟨hv.2.1, hv.2.2.1⟩, hv.2.2.2⟩

private lemma sequentModels_orL_left {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)}
    (h : SequentModels (Γ₁ ++ A.or B :: Γ₂) Δ) :
    SequentModels (Γ₁ ++ A :: Γ₂) Δ := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  refine h v ?_
  rw [satisfies_append, satisfies_cons] at hv ⊢
  rw [eval_or_eq_true_iff]
  exact ⟨hv.1, Or.inl hv.2.1, hv.2.2⟩

private lemma sequentModels_orL_right {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)}
    (h : SequentModels (Γ₁ ++ A.or B :: Γ₂) Δ) :
    SequentModels (Γ₁ ++ B :: Γ₂) Δ := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  refine h v ?_
  rw [satisfies_append, satisfies_cons] at hv ⊢
  rw [eval_or_eq_true_iff]
  exact ⟨hv.1, Or.inr hv.2.1, hv.2.2⟩

private lemma sequentModels_impL_right {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)}
    (h : SequentModels (Γ₁ ++ A.imp B :: Γ₂) Δ) :
    SequentModels (Γ₁ ++ B :: Γ₂) Δ := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  refine h v ?_
  rw [satisfies_append, satisfies_cons] at hv ⊢
  rw [eval_imp_eq_true_iff]
  exact ⟨hv.1, fun _ ↦ hv.2.1, hv.2.2⟩

private lemma sequentModels_impL_left {A B : IntFormula α} {Γ₁ Γ₂ Δ : List (IntFormula α)}
    (h : SequentModels (Γ₁ ++ A.imp B :: Γ₂) Δ) :
    SequentModels (Γ₁ ++ Γ₂) (A :: Δ) := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  rw [satisfies_append] at hv
  rw [validates_cons]
  by_cases hA : A.eval v = true
  · exact Or.inl hA
  · refine Or.inr (h v ?_)
    rw [satisfies_append, satisfies_cons, eval_imp_eq_true_iff]
    exact ⟨hv.1, fun hA' ↦ False.elim (hA hA'), hv.2⟩

private lemma sequentModels_andR_left {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)}
    (h : SequentModels Γ (Δ₁ ++ A.and B :: Δ₂)) :
    SequentModels Γ (Δ₁ ++ A :: Δ₂) := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  have hv' := h v hv
  rw [validates_append, validates_cons] at hv' ⊢
  rcases hv' with h1 | hAB | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl ((eval_and_eq_true_iff v A B).mp hAB).1)
  · exact Or.inr (Or.inr h2)

private lemma sequentModels_andR_right {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)}
    (h : SequentModels Γ (Δ₁ ++ A.and B :: Δ₂)) :
    SequentModels Γ (Δ₁ ++ B :: Δ₂) := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  have hv' := h v hv
  rw [validates_append, validates_cons] at hv' ⊢
  rcases hv' with h1 | hAB | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl ((eval_and_eq_true_iff v A B).mp hAB).2)
  · exact Or.inr (Or.inr h2)

private lemma sequentModels_orR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)}
    (h : SequentModels Γ (Δ₁ ++ A.or B :: Δ₂)) :
    SequentModels Γ (Δ₁ ++ A :: B :: Δ₂) := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  have hv' := h v hv
  rw [validates_append, validates_cons] at hv'
  rw [validates_append, validates_cons, validates_cons]
  rcases hv' with h1 | hAB | h2
  · exact Or.inl h1
  · rcases (eval_or_eq_true_iff v A B).mp hAB with hA | hB
    · exact Or.inr (Or.inl hA)
    · exact Or.inr (Or.inr (Or.inl hB))
  · exact Or.inr (Or.inr (Or.inr h2))

private lemma sequentModels_impR {A B : IntFormula α} {Γ Δ₁ Δ₂ : List (IntFormula α)}
    (h : SequentModels Γ (Δ₁ ++ A.imp B :: Δ₂)) :
    SequentModels (A :: Γ) (Δ₁ ++ B :: Δ₂) := by
  rw [sequentModels_iff] at h ⊢
  intro v hv
  rw [satisfies_cons] at hv
  have hv' := h v hv.2
  rw [validates_append, validates_cons] at hv' ⊢
  rcases hv' with h1 | hAB | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl ((eval_imp_eq_true_iff v A B).mp hAB hv.1))
  · exact Or.inr (Or.inr h2)

/-- Completeness of the cut-free sequent calculus `Gcf`, proved by induction on connective count
`n` (`Gcf_complete_induction`). -/
theorem gcf_complete_induction (n : ℕ) (Γ Δ : List (IntFormula α))
    (hsz : sizes Γ Δ ≤ n) (hval : SequentModels Γ Δ) : Gcf Γ Δ := by
  induction n generalizing Γ Δ with
  | zero =>
    rw [sizes_eq, Nat.le_zero, Nat.add_eq_zero_iff] at hsz
    exact gcf_of_sizes_eq_zero hsz.1 hsz.2 hval
  | succ k ih =>
    by_cases hΓ : 0 < sizel Γ
    · obtain ⟨Γ₁, A, Γ₂, rfl, hA⟩ := exists_split_pos_size hΓ
      cases A with
      | var _ | bot => simp at hA
      | and B C =>
        refine .andL (ih (Γ₁ ++ B :: C :: Γ₂) Δ ?_ (sequentModels_andL hval))
        simp only [sizes_eq, sizel_append, sizel_cons, size_and] at hsz ⊢
        omega
      | or B C =>
        refine .orL (ih (Γ₁ ++ B :: Γ₂) Δ ?_ (sequentModels_orL_left hval))
          (ih (Γ₁ ++ C :: Γ₂) Δ ?_ (sequentModels_orL_right hval))
        · simp only [sizes_eq, sizel_append, sizel_cons, size_or] at hsz ⊢; omega
        · simp only [sizes_eq, sizel_append, sizel_cons, size_or] at hsz ⊢; omega
      | imp B C =>
        refine .impL (ih (Γ₁ ++ C :: Γ₂) Δ ?_ (sequentModels_impL_right hval))
          (ih (Γ₁ ++ Γ₂) (B :: Δ) ?_ (sequentModels_impL_left hval))
        · simp only [sizes_eq, sizel_append, sizel_cons, size_imp] at hsz ⊢; omega
        · simp only [sizes_eq, sizel_append, sizel_cons, size_imp] at hsz ⊢; omega
    · have hΓ0 : sizel Γ = 0 := Nat.eq_zero_of_not_pos hΓ
      by_cases hΔ : 0 < sizel Δ
      · obtain ⟨Δ₁, A, Δ₂, rfl, hA⟩ := exists_split_pos_size hΔ
        cases A with
        | var _ | bot => simp at hA
        | and B C =>
          refine .andR (ih Γ (Δ₁ ++ B :: Δ₂) ?_ (sequentModels_andR_left hval))
            (ih Γ (Δ₁ ++ C :: Δ₂) ?_ (sequentModels_andR_right hval))
          · simp only [sizes_eq, sizel_append, sizel_cons, size_and] at hsz ⊢; omega
          · simp only [sizes_eq, sizel_append, sizel_cons, size_and] at hsz ⊢; omega
        | or B C =>
          refine .orR (ih Γ (Δ₁ ++ B :: C :: Δ₂) ?_ (sequentModels_orR hval))
          simp only [sizes_eq, sizel_append, sizel_cons, size_or] at hsz ⊢; omega
        | imp B C =>
          refine .impR (ih (B :: Γ) (Δ₁ ++ C :: Δ₂) ?_ (sequentModels_impR hval))
          simp only [sizes_eq, sizel_append, sizel_cons, size_imp] at hsz ⊢; omega
      · exact gcf_of_sizes_eq_zero hΓ0 (Nat.eq_zero_of_not_pos hΔ) hval

/-- Cut elimination for classical propositional sequent calculus: every derivation in `G` has a
cut-free derivation in `Gcf` with atomic axioms (`Cut_elimination`). -/
theorem cut_elimination (Γ Δ : List (IntFormula α)) (h : G Γ Δ) : Gcf Γ Δ :=
  gcf_complete_induction (sizes Γ Δ) Γ Δ le_rfl (g_soundness Γ Δ h)

/-- Every cut-free derivation `Gcf Γ Δ` embeds into `G Γ Δ`. -/
theorem gcf_to_g (Γ Δ : List (IntFormula α)) (h : Gcf Γ Δ) : G Γ Δ := by
  induction h with
  | gcfax hL hR => exact .gax hL hR
  | gcfBot hbot => exact .gBot hbot
  | andL _ ih => exact .andL ih
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact .orL ih₁ ih₂
  | orR _ ih => exact .orR ih
  | impL _ _ ih₁ ih₂ => exact .impL ih₁ ih₂
  | impR _ ih => exact .impR ih

/-- Bidirectional equivalence between `G Γ Δ` and cut-free `Gcf Γ Δ`. -/
theorem g_iff_gcf (Γ Δ : List (IntFormula α)) : G Γ Δ ↔ Gcf Γ Δ :=
  ⟨cut_elimination Γ Δ, gcf_to_g Γ Δ⟩

/-! ### Consistency and Non-Vacuity Witnesses -/

private lemma not_gcf_of_nil {Γ Δ : List (IntFormula α)} (h : Gcf Γ Δ) :
    Γ = [] → Δ = [] → False := by
  intro hΓ hΔ
  cases h with
  | gcfax hL _ =>
    rw [hΓ] at hL
    exact nomatch hL
  | gcfBot hbot =>
    rw [hΓ] at hbot
    exact nomatch hbot
  | andL _ | orL _ _ | impL _ _ =>
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hΓ
  | andR _ _ | orR _ | impR _ =>
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hΔ

/-- Syntactic consistency of `Gcf`: the empty sequent `[] ⊃c []` is not cut-free derivable. -/
theorem not_gcf_nil_nil : ¬ Gcf ([] : List (IntFormula α)) [] :=
  fun h ↦ not_gcf_of_nil h rfl rfl

/-- Syntactic consistency of `G`: the empty sequent `[] ⊃ []` is not derivable. -/
theorem not_g_nil_nil : ¬ G ([] : List (IntFormula α)) [] :=
  fun h ↦ not_gcf_nil_nil (cut_elimination [] [] h)

/-- Non-vacuity witness over `ℕ`: excluded middle `p₀ ∨ ¬p₀` is derivable in `G` and in `Gcf`
via `cut_elimination`. -/
theorem exists_gcf_cut_elimination_nat :
    G ([] : List (IntFormula ℕ)) [(IntFormula.var 0).or (IntFormula.var 0).neg] ∧
      Gcf ([] : List (IntFormula ℕ)) [(IntFormula.var 0).or (IntFormula.var 0).neg] := by
  have hg : G ([] : List (IntFormula ℕ)) [(IntFormula.var 0).or (IntFormula.var 0).neg] :=
    nc_to_g [] _ (nc_lem [] (.var 0))
  exact ⟨hg, cut_elimination [] _ hg⟩

end CutElim

end Papers.arxiv_1503_08744
