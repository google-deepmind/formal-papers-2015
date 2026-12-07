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

public import Papers.arxiv_1503_08744.Completeness

/-!
# Propositional Calculus: Section 3.1 Terminology Note and Counterexamples

Formal Lean counterexamples documenting the terminology inversion in the informal proof sketch of
Section 3.1 (`paper.tex:211, 216-217`) of Floris van Doorn's *Propositional Calculus in Coq*
(`arXiv:1503.08744v2`), together with the sharp equivalences matching Section 3.3
(`paper.tex:343-345`). See `README.md` (`## Formalization Notes`) for prose discussion.

## Main declarations

- `Papers.arxiv_1503_08744.LiteralInvalidClause`, `Papers.arxiv_1503_08744.LiteralValidCNF`:
  formalization of the literal prose wording at `paper.tex:211`.
- `Papers.arxiv_1503_08744.sec3_1_item3_counterexample`: counterexample showing literal statement
  (3) fails on `p₀ ∨ ¬p₀`.
- `Papers.arxiv_1503_08744.sec3_1_item4_counterexample`: counterexample showing literal statement
  (4) fails on `p₀`.
- `Papers.arxiv_1503_08744.valid_cnfToPropF_iff_validCNF`,
  `Papers.arxiv_1503_08744.provable_cnfToPropF_iff_validCNF`: sharp equivalences for the
  Section 3.3 definitions `ValidClause` and `ValidCNF`.

## Source correspondence

- `paper.tex`, Section 3.1 (Proof Sketch, lines 211, 216–217): prose definition and informal
  items (3)–(4) contrasted against `Valid_Clause` / `Valid_CNF` (Section 3.3, lines 343–345).
-/

public section

universe u

namespace Papers.arxiv_1503_08744

section TerminologyNote

variable {α : Type u}

/-- Literal wording of the first sentence of `paper.tex:211` (Section 3.1), which calls a clause
"syntactically invalid" when it contains both `p` and `¬p` or contains `¬⊥` (`Literal.lTop`). -/
@[expose]
def LiteralInvalidClause (l : Clause α) : Prop :=
  Literal.lTop ∈ l ∨ ∃ A : α, Literal.lPos A ∈ l ∧ Literal.lNeg A ∈ l

/-- Definitional expansion of `LiteralInvalidClause`. -/
lemma literalInvalidClause_def (l : Clause α) :
    LiteralInvalidClause l =
      (Literal.lTop ∈ l ∨ ∃ A : α, Literal.lPos A ∈ l ∧ Literal.lNeg A ∈ l) := rfl

/-- Characterization of `LiteralInvalidClause`. -/
@[grind =] theorem literalInvalidClause_iff {l : Clause α} :
    LiteralInvalidClause l ↔
      Literal.lTop ∈ l ∨ ∃ A : α, Literal.lPos A ∈ l ∧ Literal.lNeg A ∈ l := Iff.rfl

/-- Literal wording of the second sentence of `paper.tex:211`: a CNF is called "syntactically
valid" when it contains no `LiteralInvalidClause` clauses. -/
@[expose]
def LiteralValidCNF (ll : CNF α) : Prop :=
  ∀ l ∈ ll, ¬ LiteralInvalidClause l

/-- Definitional expansion of `LiteralValidCNF`. -/
lemma literalValidCNF_def (ll : CNF α) :
    LiteralValidCNF ll = ∀ l ∈ ll, ¬ LiteralInvalidClause l := rfl

/-- Characterization of `LiteralValidCNF`. -/
@[grind =] theorem literalValidCNF_iff {ll : CNF α} :
    LiteralValidCNF ll ↔ ∀ l ∈ ll, ¬ LiteralInvalidClause l := Iff.rfl

/-- Counterexample to literal item (3) (`paper.tex:211, 216`): for `A = p₀ ∨ ¬p₀`, its CNF
`makeCNF (makeNNF A)` is semantically valid yet fails `LiteralValidCNF`. -/
theorem sec3_1_item3_counterexample :
    let A : IntFormula ℕ := (IntFormula.var 0).or (IntFormula.var 0).neg
    let ll := makeCNF (makeNNF A)
    Valid (cnfToPropF ll) ∧ ¬ LiteralValidCNF ll := by
  intro A ll
  have hval : Valid (cnfToPropF ll) := by
    rw [valid_iff]
    intro v
    rw [cnf_equiv_valid v (makeNNF A), (nnf_equiv_valid v A).1]
    rw [eval_or_eq_true_iff, eval_neg_eq_true_iff]
    exact em (IntFormula.eval v (IntFormula.var 0) = true)
  refine ⟨hval, fun hlit ↦ ?_⟩
  have hmem : [Literal.lPos 0, Literal.lNeg 0, Literal.lBot] ∈ ll := by
    simp [ll, A, IntFormula.neg_def]
  exact hlit _ hmem (Or.inr ⟨0, List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self⟩)

/-- Counterexample to literal item (4) (`paper.tex:211, 217`): for `A = p₀`, its CNF
`makeCNF (makeNNF A)` satisfies `LiteralValidCNF` yet is not provable. -/
theorem sec3_1_item4_counterexample :
    let A : IntFormula ℕ := IntFormula.var 0
    let ll := makeCNF (makeNNF A)
    LiteralValidCNF ll ∧ ¬ Provable (cnfToPropF ll) := by
  intro A ll
  refine ⟨?_, fun hprov ↦ ?_⟩
  · intro l hl hinv
    have hlEq : l = [Literal.lPos 0] := by
      simpa [ll, A] using hl
    subst hlEq
    rcases hinv with htop | ⟨p, _, hneg⟩
    · simp at htop
    · simp at hneg
  · have hval := valid_iff.mp (nc_soundness _ hprov) (fun _ ↦ false)
    rw [cnf_equiv_valid _ (makeNNF A), (nnf_equiv_valid _ A).1, IntFormula.eval_var] at hval
    exact Bool.false_ne_true hval

/-- Sharp equivalence for Section 3.1(3) using `ValidCNF` (`paper.tex:343-345`):
`Valid (cnfToPropF ll) ↔ ValidCNF ll`. -/
theorem valid_cnfToPropF_iff_validCNF (ll : CNF α) : Valid (cnfToPropF ll) ↔ ValidCNF ll :=
  ⟨cnf_valid ll, fun h ↦ nc_soundness _ (cnf_provable ll h)⟩

/-- Sharp equivalence for Section 3.1(4) using `ValidCNF` (`paper.tex:343-345`):
`Provable (cnfToPropF ll) ↔ ValidCNF ll`. -/
theorem provable_cnfToPropF_iff_validCNF (ll : CNF α) :
    Provable (cnfToPropF ll) ↔ ValidCNF ll :=
  ⟨fun h ↦ cnf_valid ll (nc_soundness _ h), cnf_provable ll⟩

end TerminologyNote

end Papers.arxiv_1503_08744
