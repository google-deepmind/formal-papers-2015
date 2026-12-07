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
# Propositional Calculus: NNF, CNF, and Completeness of Natural Deduction

Formalization of negation normal form (`NNF`), conjunctive normal form (`CNF`), syntactic validity
of clauses and CNFs, and the completeness theorem for classical natural deduction (`Nc`) from
Floris van Doorn's *Propositional Calculus in Coq* (`arXiv:1503.08744v2`, Section 3 and
`c_completeness`).

## Main declarations

- `Papers.arxiv_1503_08744.NNF`, `Papers.arxiv_1503_08744.makeNNF`,
  `Papers.arxiv_1503_08744.makeNNFN`, `Papers.arxiv_1503_08744.nnfToPropF`: negation normal form
  formulas and positive/negative conversion from `PaperLib.IntFormula α`.
- `Papers.arxiv_1503_08744.Literal`, `Papers.arxiv_1503_08744.literalToPropF`,
  `Papers.arxiv_1503_08744.Clause`, `Papers.arxiv_1503_08744.clauseToPropF`,
  `Papers.arxiv_1503_08744.CNF`, `Papers.arxiv_1503_08744.cnfToPropF`,
  `Papers.arxiv_1503_08744.addClause`, `Papers.arxiv_1503_08744.disjunct`,
  `Papers.arxiv_1503_08744.makeCNF`: clauses, conjunctive normal forms, and CNF conversion.
- `Papers.arxiv_1503_08744.ValidClause`, `Papers.arxiv_1503_08744.ValidCNF`: syntactic validity
  predicates for clauses and CNFs.
- `Papers.arxiv_1503_08744.nnf_equiv_valid`, `Papers.arxiv_1503_08744.cnf_equiv_valid`,
  `Papers.arxiv_1503_08744.cnf_valid`, `Papers.arxiv_1503_08744.cnf_provable`,
  `Papers.arxiv_1503_08744.cnf_impl_prov`, `Papers.arxiv_1503_08744.nnf_impl_prov`,
  `Papers.arxiv_1503_08744.nc_completeness`: the six completeness steps and main completeness
  theorem.
- `Papers.arxiv_1503_08744.nc_provable_iff_valid`, `Papers.arxiv_1503_08744.nc_iff_models`:
  soundness-and-completeness equivalences for closed and open contexts.

## Source correspondence

- `paper.tex`, Section 3 (Completeness):
  - Section 3.3 (Definitions): `NNF`, `makeNNF`, `makeNNFN`, `nnfToPropF`, `Literal`,
    `literalToPropF`, `Clause`, `clauseToPropF`, `CNF`, `cnfToPropF`, `addClause`, `disjunct`,
    `makeCNF`, `ValidClause`, `ValidCNF`.
  - Section 3.4 (Proof of Completeness): `nnf_equiv_valid` (`NNF_equiv_valid`), `cnf_equiv_valid`
    (`CNF_equiv_valid`), `cnf_valid` (`CNF_valid`), `cnf_provable` (`CNF_provable`),
    `cnf_impl_prov` (`CNF_impl_prov`), `nnf_impl_prov` (`NNF_impl_prov`), `nc_completeness`
    (`Completeness`).
-/

public section

universe u

namespace Papers.arxiv_1503_08744

/-! ### Negation Normal Form (`NNF`) -/

/-- Formulas in negation normal form over variable type `α`, having positive and negative
atomic literals, falsum, verum, conjunction, and disjunction. -/
inductive NNF (α : Type u) : Type u
  /-- Positive literal `P`. -/
  | nPos (P : α) : NNF α
  /-- Negative literal `¬P`. -/
  | nNeg (P : α) : NNF α
  /-- Falsum `⊥`. -/
  | nBot : NNF α
  /-- Verum `⊤`. -/
  | nTop : NNF α
  /-- Conjunction `B ∧ C`. -/
  | nConj (B C : NNF α) : NNF α
  /-- Disjunction `B ∨ C`. -/
  | nDisj (B C : NNF α) : NNF α
  deriving DecidableEq

section NormalForms

variable {α : Type u}

mutual
  /-- Positive negation-normal-form translation of `A : IntFormula α`. -/
  @[expose]
  def makeNNF : IntFormula α → NNF α
    | .var P => .nPos P
    | .bot => .nBot
    | .or B C => .nDisj (makeNNF B) (makeNNF C)
    | .and B C => .nConj (makeNNF B) (makeNNF C)
    | .imp B C => .nDisj (makeNNFN B) (makeNNF C)

  /-- Negated negation-normal-form translation of `¬A` for `A : IntFormula α`. -/
  @[expose]
  def makeNNFN : IntFormula α → NNF α
    | .var P => .nNeg P
    | .bot => .nTop
    | .or B C => .nConj (makeNNFN B) (makeNNFN C)
    | .and B C => .nDisj (makeNNFN B) (makeNNFN C)
    | .imp B C => .nConj (makeNNF B) (makeNNFN C)
end

/-- Definitional expansion of `makeNNF` on an atomic variable. -/
@[simp, grind =] theorem makeNNF_var (P : α) : makeNNF (.var P) = .nPos P := rfl
/-- Definitional expansion of `makeNNF` on falsum. -/
@[simp, grind =] theorem makeNNF_bot : makeNNF (.bot : IntFormula α) = .nBot := rfl
/-- Definitional expansion of `makeNNF` on disjunction. -/
@[simp, grind =] theorem makeNNF_or (B C : IntFormula α) :
    makeNNF (B.or C) = .nDisj (makeNNF B) (makeNNF C) := rfl
/-- Definitional expansion of `makeNNF` on conjunction. -/
@[simp, grind =] theorem makeNNF_and (B C : IntFormula α) :
    makeNNF (B.and C) = .nConj (makeNNF B) (makeNNF C) := rfl
/-- Definitional expansion of `makeNNF` on implication. -/
@[simp, grind =] theorem makeNNF_imp (B C : IntFormula α) :
    makeNNF (B.imp C) = .nDisj (makeNNFN B) (makeNNF C) := rfl

/-- Definitional expansion of `makeNNFN` on an atomic variable. -/
@[simp, grind =] theorem makeNNFN_var (P : α) : makeNNFN (.var P) = .nNeg P := rfl
/-- Definitional expansion of `makeNNFN` on falsum. -/
@[simp, grind =] theorem makeNNFN_bot : makeNNFN (.bot : IntFormula α) = .nTop := rfl
/-- Definitional expansion of `makeNNFN` on disjunction. -/
@[simp, grind =] theorem makeNNFN_or (B C : IntFormula α) :
    makeNNFN (B.or C) = .nConj (makeNNFN B) (makeNNFN C) := rfl
/-- Definitional expansion of `makeNNFN` on conjunction. -/
@[simp, grind =] theorem makeNNFN_and (B C : IntFormula α) :
    makeNNFN (B.and C) = .nDisj (makeNNFN B) (makeNNFN C) := rfl
/-- Definitional expansion of `makeNNFN` on implication. -/
@[simp, grind =] theorem makeNNFN_imp (B C : IntFormula α) :
    makeNNFN (B.imp C) = .nConj (makeNNF B) (makeNNFN C) := rfl

/-- Embedding of `NNF α` back into propositional formulas `IntFormula α`. -/
@[expose]
def nnfToPropF : NNF α → IntFormula α
  | .nPos P => IntFormula.var P
  | .nNeg P => (IntFormula.var P).neg
  | .nBot => IntFormula.bot
  | .nTop => IntFormula.top
  | .nConj B C => (nnfToPropF B).and (nnfToPropF C)
  | .nDisj B C => (nnfToPropF B).or (nnfToPropF C)

/-- Definitional expansion of `nnfToPropF`. -/
lemma nnfToPropF_def : ∀ A : NNF α, nnfToPropF A = match A with
    | .nPos P => IntFormula.var P
    | .nNeg P => (IntFormula.var P).neg
    | .nBot => IntFormula.bot
    | .nTop => IntFormula.top
    | .nConj B C => (nnfToPropF B).and (nnfToPropF C)
    | .nDisj B C => (nnfToPropF B).or (nnfToPropF C)
  | .nPos _ | .nNeg _ | .nBot | .nTop | .nConj _ _ | .nDisj _ _ => rfl

/-- `nnfToPropF` sends `NNF.nPos P` to `IntFormula.var P`. -/
@[simp, grind =] theorem nnfToPropF_nPos (P : α) :
    nnfToPropF (.nPos P) = IntFormula.var P := rfl
/-- `nnfToPropF` sends `NNF.nNeg P` to `(IntFormula.var P).neg`. -/
@[simp, grind =] theorem nnfToPropF_nNeg (P : α) :
    nnfToPropF (.nNeg P) = (IntFormula.var P).neg := rfl
/-- `nnfToPropF` sends `NNF.nBot` to `IntFormula.bot`. -/
@[simp, grind =] theorem nnfToPropF_nBot : nnfToPropF (.nBot : NNF α) = IntFormula.bot := rfl
/-- `nnfToPropF` sends `NNF.nTop` to `IntFormula.top`. -/
@[simp, grind =] theorem nnfToPropF_nTop : nnfToPropF (.nTop : NNF α) = IntFormula.top := rfl
/-- `nnfToPropF` sends `NNF.nConj B C` to `(nnfToPropF B).and (nnfToPropF C)`. -/
@[simp, grind =] theorem nnfToPropF_nConj (B C : NNF α) :
    nnfToPropF (.nConj B C) = (nnfToPropF B).and (nnfToPropF C) := rfl
/-- `nnfToPropF` sends `NNF.nDisj B C` to `(nnfToPropF B).or (nnfToPropF C)`. -/
@[simp, grind =] theorem nnfToPropF_nDisj (B C : NNF α) :
    nnfToPropF (.nDisj B C) = (nnfToPropF B).or (nnfToPropF C) := rfl

/-! ### Literals, Clauses, and Conjunctive Normal Form (`CNF`) -/

/-- Atomic literals: positive variable, negated variable, falsum, and verum. -/
inductive Literal (α : Type u) : Type u
  /-- Positive atomic literal `P`. -/
  | lPos (P : α) : Literal α
  /-- Negative atomic literal `¬P`. -/
  | lNeg (P : α) : Literal α
  /-- Falsum literal `⊥`. -/
  | lBot : Literal α
  /-- Verum literal `⊤`. -/
  | lTop : Literal α
  deriving DecidableEq

/-- Embedding of `Literal α` into propositional formulas `IntFormula α`. -/
@[expose]
def literalToPropF : Literal α → IntFormula α
  | .lPos P => IntFormula.var P
  | .lNeg P => (IntFormula.var P).neg
  | .lBot => IntFormula.bot
  | .lTop => IntFormula.top

/-- Definitional expansion of `literalToPropF`. -/
lemma literalToPropF_def : ∀ l : Literal α, literalToPropF l = match l with
    | .lPos P => IntFormula.var P
    | .lNeg P => (IntFormula.var P).neg
    | .lBot => IntFormula.bot
    | .lTop => IntFormula.top
  | .lPos _ | .lNeg _ | .lBot | .lTop => rfl

/-- `literalToPropF` sends `Literal.lPos P` to `IntFormula.var P`. -/
@[simp, grind =] theorem literalToPropF_lPos (P : α) :
    literalToPropF (.lPos P) = IntFormula.var P := rfl
/-- `literalToPropF` sends `Literal.lNeg P` to `(IntFormula.var P).neg`. -/
@[simp, grind =] theorem literalToPropF_lNeg (P : α) :
    literalToPropF (.lNeg P) = (IntFormula.var P).neg := rfl
/-- `literalToPropF` sends `Literal.lBot` to `IntFormula.bot`. -/
@[simp, grind =] theorem literalToPropF_lBot :
    literalToPropF (.lBot : Literal α) = IntFormula.bot := rfl
/-- `literalToPropF` sends `Literal.lTop` to `IntFormula.top`. -/
@[simp, grind =] theorem literalToPropF_lTop :
    literalToPropF (.lTop : Literal α) = IntFormula.top := rfl

/-- A clause is a list of literals, interpreted disjunctively. -/
abbrev Clause (α : Type u) : Type u := List (Literal α)

/-- Embedding of a clause into `IntFormula α` as a right-associated disjunction terminated by
`⊥`. -/
@[expose]
def clauseToPropF (l : Clause α) : IntFormula α :=
  mapFoldRight literalToPropF .or .bot l

/-- Definitional expansion of `clauseToPropF`. -/
lemma clauseToPropF_def (l : Clause α) :
    clauseToPropF l = mapFoldRight literalToPropF .or .bot l := rfl

/-- The empty clause embeds as `⊥`. -/
@[simp, grind =] theorem clauseToPropF_nil : clauseToPropF ([] : Clause α) = .bot := rfl

/-- Prepending `x` to a clause `l` embeds as `(literalToPropF x).or (clauseToPropF l)`. -/
@[simp, grind =] theorem clauseToPropF_cons (x : Literal α) (l : Clause α) :
    clauseToPropF (x :: l) = (literalToPropF x).or (clauseToPropF l) := rfl

/-- A CNF formula is a list of clauses, interpreted conjunctively. -/
abbrev CNF (α : Type u) : Type u := List (Clause α)

/-- Embedding of a CNF into `IntFormula α` as a right-associated conjunction terminated by `⊤`. -/
@[expose]
def cnfToPropF (ll : CNF α) : IntFormula α :=
  mapFoldRight clauseToPropF .and IntFormula.top ll

/-- Definitional expansion of `cnfToPropF`. -/
lemma cnfToPropF_def (ll : CNF α) :
    cnfToPropF ll = mapFoldRight clauseToPropF .and IntFormula.top ll := rfl

/-- The empty CNF embeds as `⊤`. -/
@[simp, grind =] theorem cnfToPropF_nil : cnfToPropF ([] : CNF α) = IntFormula.top := rfl

/-- Prepending clause `c` to a CNF `ll` embeds as `(clauseToPropF c).and (cnfToPropF ll)`. -/
@[simp, grind =] theorem cnfToPropF_cons (c : Clause α) (ll : CNF α) :
    cnfToPropF (c :: ll) = (clauseToPropF c).and (cnfToPropF ll) := rfl

/-- Prepends clause `l` to every clause in `ll`. -/
@[expose]
def addClause (l : Clause α) (ll : CNF α) : CNF α :=
  ll.map (l ++ ·)

/-- Definitional expansion of `addClause`. -/
lemma addClause_def (l : Clause α) (ll : CNF α) : addClause l ll = ll.map (l ++ ·) := rfl

/-- `addClause` on the empty CNF returns `[]`. -/
@[simp, grind =] theorem addClause_nil (l : Clause α) : addClause l [] = [] := rfl

/-- `addClause` distributes over cons. -/
@[simp, grind =] theorem addClause_cons (l c : Clause α) (ll : CNF α) :
    addClause l (c :: ll) = (l ++ c) :: addClause l ll := rfl

/-- Disjunction of two CNFs `ll` and `ll₂` by distributing `addClause` over `ll`. -/
@[expose]
def disjunct (ll ll₂ : CNF α) : CNF α :=
  ll.flatMap (fun l ↦ addClause l ll₂)

/-- Definitional expansion of `disjunct`. -/
lemma disjunct_def (ll ll₂ : CNF α) :
    disjunct ll ll₂ = ll.flatMap (fun l ↦ addClause l ll₂) := rfl

/-- `disjunct` with empty left CNF returns `[]`. -/
@[simp, grind =] theorem disjunct_nil (ll₂ : CNF α) : disjunct [] ll₂ = [] := rfl

/-- `disjunct` distributes over cons on the left. -/
@[simp, grind =] theorem disjunct_cons (l : Clause α) (ll ll₂ : CNF α) :
    disjunct (l :: ll) ll₂ = addClause l ll₂ ++ disjunct ll ll₂ := rfl

/-- Converts an `NNF α` formula into an equivalent `CNF α`. -/
@[expose]
def makeCNF : NNF α → CNF α
  | .nPos P => [[.lPos P]]
  | .nNeg P => [[.lNeg P]]
  | .nBot => [[.lBot]]
  | .nTop => [[.lTop]]
  | .nConj B C => makeCNF B ++ makeCNF C
  | .nDisj B C => disjunct (makeCNF B) (makeCNF C)

/-- Definitional expansion of `makeCNF`. -/
lemma makeCNF_def : ∀ A : NNF α, makeCNF A = match A with
    | .nPos P => [[.lPos P]]
    | .nNeg P => [[.lNeg P]]
    | .nBot => [[.lBot]]
    | .nTop => [[.lTop]]
    | .nConj B C => makeCNF B ++ makeCNF C
    | .nDisj B C => disjunct (makeCNF B) (makeCNF C)
  | .nPos _ | .nNeg _ | .nBot | .nTop | .nConj _ _ | .nDisj _ _ => rfl

/-- `makeCNF` on `NNF.nPos P` yields `[[Literal.lPos P]]`. -/
@[simp, grind =] theorem makeCNF_nPos (P : α) : makeCNF (.nPos P) = [[.lPos P]] := rfl
/-- `makeCNF` on `NNF.nNeg P` yields `[[Literal.lNeg P]]`. -/
@[simp, grind =] theorem makeCNF_nNeg (P : α) : makeCNF (.nNeg P) = [[.lNeg P]] := rfl
/-- `makeCNF` on `NNF.nBot` yields `[[Literal.lBot]]`. -/
@[simp, grind =] theorem makeCNF_nBot : makeCNF (.nBot : NNF α) = [[.lBot]] := rfl
/-- `makeCNF` on `NNF.nTop` yields `[[Literal.lTop]]`. -/
@[simp, grind =] theorem makeCNF_nTop : makeCNF (.nTop : NNF α) = [[.lTop]] := rfl
/-- `makeCNF` on `NNF.nConj B C` appends `makeCNF B` and `makeCNF C`. -/
@[simp, grind =] theorem makeCNF_nConj (B C : NNF α) :
    makeCNF (.nConj B C) = makeCNF B ++ makeCNF C := rfl
/-- `makeCNF` on `NNF.nDisj B C` returns `disjunct (makeCNF B) (makeCNF C)`. -/
@[simp, grind =] theorem makeCNF_nDisj (B C : NNF α) :
    makeCNF (.nDisj B C) = disjunct (makeCNF B) (makeCNF C) := rfl

/-- Syntactic validity of a clause: it contains `⊤` (`Literal.lTop`), or it contains both
`Literal.lPos A` and `Literal.lNeg A` for some variable `A`. -/
@[expose]
def ValidClause (l : Clause α) : Prop :=
  .lTop ∈ l ∨ ∃ A : α, .lPos A ∈ l ∧ .lNeg A ∈ l

/-- Definitional expansion of `ValidClause`. -/
lemma validClause_def (l : Clause α) :
    ValidClause l = (.lTop ∈ l ∨ ∃ A : α, .lPos A ∈ l ∧ .lNeg A ∈ l) := rfl

/-- Characterization of `ValidClause l`. -/
@[grind =] theorem validClause_iff {l : Clause α} :
    ValidClause l ↔ .lTop ∈ l ∨ ∃ A : α, .lPos A ∈ l ∧ .lNeg A ∈ l := Iff.rfl

/-- Syntactic validity of a CNF: every clause `l ∈ ll` satisfies `ValidClause l`. -/
@[expose]
def ValidCNF (ll : CNF α) : Prop :=
  ∀ l ∈ ll, ValidClause l

/-- Definitional expansion of `ValidCNF`. -/
lemma validCNF_def (ll : CNF α) : ValidCNF ll = ∀ l ∈ ll, ValidClause l := rfl

/-- Characterization of `ValidCNF ll`. -/
@[grind =] theorem validCNF_iff {ll : CNF α} :
    ValidCNF ll ↔ ∀ l ∈ ll, ValidClause l := Iff.rfl

/-! ### Semantic Equivalence Steps for NNF and CNF -/

/-- Step (1): `makeNNF` and `makeNNFN` preserve Boolean truth values of `A` and `¬A`
(`NNF_equiv_valid`). -/
theorem nnf_equiv_valid (v : α → Bool) (A : IntFormula α) :
    (nnfToPropF (makeNNF A)).eval v = A.eval v ∧
      (nnfToPropF (makeNNFN A)).eval v = A.neg.eval v := by
  induction A with
  | var P => simp
  | bot => simp
  | or B C ihB ihC =>
    rcases ihB with ⟨ihB₁, ihB₂⟩
    rcases ihC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · simp only [makeNNF_or, nnfToPropF_nDisj, eval_bool_or, ihB₁, ihC₁]
    · simp only [makeNNFN_or, nnfToPropF_nConj, eval_bool_and, eval_bool_neg, eval_bool_or]
      rw [ihB₂, ihC₂, eval_bool_neg, eval_bool_neg]
      cases B.eval v <;> cases C.eval v <;> rfl
  | and B C ihB ihC =>
    rcases ihB with ⟨ihB₁, ihB₂⟩
    rcases ihC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · simp only [makeNNF_and, nnfToPropF_nConj, eval_bool_and, ihB₁, ihC₁]
    · simp only [makeNNFN_and, nnfToPropF_nDisj, eval_bool_or, eval_bool_neg, eval_bool_and]
      rw [ihB₂, ihC₂, eval_bool_neg, eval_bool_neg]
      cases B.eval v <;> cases C.eval v <;> rfl
  | imp B C ihB ihC =>
    rcases ihB with ⟨ihB₁, ihB₂⟩
    rcases ihC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · simp only [makeNNF_imp, nnfToPropF_nDisj, eval_bool_or, eval_bool_imp]
      rw [ihB₂, ihC₁, eval_bool_neg]
    · simp only [makeNNFN_imp, nnfToPropF_nConj, eval_bool_and, eval_bool_neg, eval_bool_imp]
      rw [ihB₁, ihC₂, eval_bool_neg]
      cases B.eval v <;> cases C.eval v <;> rfl

private lemma eval_clauseToPropF_append (v : α → Bool) (l₁ l₂ : Clause α) :
    (clauseToPropF (l₁ ++ l₂)).eval v =
      ((clauseToPropF l₁).eval v || (clauseToPropF l₂).eval v) := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    simp only [List.cons_append, clauseToPropF_cons, eval_bool_or, ih, Bool.or_assoc]

private lemma eval_cnfToPropF_append (v : α → Bool) (ll₁ ll₂ : CNF α) :
    (cnfToPropF (ll₁ ++ ll₂)).eval v = ((cnfToPropF ll₁).eval v && (cnfToPropF ll₂).eval v) := by
  induction ll₁ with
  | nil => simp
  | cons c ll₁ ih =>
    simp only [List.cons_append, cnfToPropF_cons, eval_bool_and, ih, Bool.and_assoc]

private lemma eval_cnfToPropF_addClause (v : α → Bool) (l : Clause α) (ll : CNF α) :
    (cnfToPropF (addClause l ll)).eval v =
      ((clauseToPropF l).eval v || (cnfToPropF ll).eval v) := by
  induction ll with
  | nil => simp
  | cons c ll ih =>
    simp only [addClause_cons, cnfToPropF_cons, eval_bool_and, eval_clauseToPropF_append, ih]
    cases (clauseToPropF l).eval v <;> cases (clauseToPropF c).eval v <;>
      cases (cnfToPropF ll).eval v <;> rfl

private lemma eval_cnfToPropF_disjunct (v : α → Bool) (ll ll₂ : CNF α) :
    (cnfToPropF (disjunct ll ll₂)).eval v =
      ((cnfToPropF ll).eval v || (cnfToPropF ll₂).eval v) := by
  induction ll with
  | nil => simp
  | cons c ll ih =>
    simp only [disjunct_cons, eval_cnfToPropF_append, eval_cnfToPropF_addClause, cnfToPropF_cons,
      eval_bool_and, ih]
    cases (clauseToPropF c).eval v <;> cases (cnfToPropF ll).eval v <;>
      cases (cnfToPropF ll₂).eval v <;> rfl

/-- Step (2): `makeCNF` preserves Boolean truth values for every `A : NNF α` (`CNF_equiv_valid`). -/
theorem cnf_equiv_valid (v : α → Bool) (A : NNF α) :
    (cnfToPropF (makeCNF A)).eval v = (nnfToPropF A).eval v := by
  induction A with
  | nPos P => simp
  | nNeg P => simp
  | nBot => simp
  | nTop => simp
  | nConj B C ihB ihC =>
    simp only [makeCNF_nConj, eval_cnfToPropF_append, nnfToPropF_nConj, eval_bool_and, ihB, ihC]
  | nDisj B C ihB ihC =>
    simp only [makeCNF_nDisj, eval_cnfToPropF_disjunct, nnfToPropF_nDisj, eval_bool_or, ihB, ihC]

private lemma eval_clauseToPropF_eq_false_of_forall (v : α → Bool) (l : Clause α)
    (hmem : ∀ lit ∈ l, (literalToPropF lit).eval v = false) :
    (clauseToPropF l).eval v = false := by
  induction l with
  | nil => simp
  | cons lit l ih =>
    simp only [clauseToPropF_cons, eval_bool_or]
    rw [hmem lit List.mem_cons_self, ih (fun x hx ↦ hmem x (List.mem_cons_of_mem lit hx))]
    rfl

private lemma eval_clauseToPropF_eq_false_of_not_valid (l : Clause α) (hnot : ¬ ValidClause l) :
    ∃ v : α → Bool, (clauseToPropF l).eval v = false := by
  classical
  let v : α → Bool := fun x ↦ @decide (Literal.lNeg x ∈ l) (Classical.propDecidable _)
  refine ⟨v, eval_clauseToPropF_eq_false_of_forall v l fun lit hlit ↦ ?_⟩
  cases lit with
  | lPos P =>
    rw [literalToPropF_lPos, IntFormula.eval_var]
    by_cases hneg : Literal.lNeg P ∈ l
    · exact False.elim (hnot (Or.inr ⟨P, hlit, hneg⟩))
    · simp [v, hneg]
  | lNeg P =>
    rw [literalToPropF_lNeg, eval_bool_neg, IntFormula.eval_var]
    simp [v, hlit]
  | lBot => simp
  | lTop => exact False.elim (hnot (Or.inl hlit))

private lemma eval_cnfToPropF_eq_false_of_mem {ll : CNF α} {l : Clause α} (hl : l ∈ ll)
    (v : α → Bool) (hf : (clauseToPropF l).eval v = false) :
    (cnfToPropF ll).eval v = false := by
  induction ll with
  | nil => exact nomatch hl
  | cons c ll ih =>
    simp only [cnfToPropF_cons, eval_bool_and]
    rcases List.mem_cons.mp hl with rfl | hl'
    · rw [hf, Bool.false_and]
    · rw [ih hl', Bool.and_false]

/-- Step (3): every semantically valid CNF is syntactically valid (`CNF_valid`). -/
theorem cnf_valid (ll : CNF α) (h : Valid (cnfToPropF ll)) : ValidCNF ll := by
  rw [valid_iff] at h
  rw [validCNF_iff]
  intro l hl
  by_contra hnot
  obtain ⟨v, hv⟩ := eval_clauseToPropF_eq_false_of_not_valid l hnot
  have hev := eval_cnfToPropF_eq_false_of_mem hl v hv
  exact Bool.false_ne_true (hev.symm.trans (h v))

/-! ### Proof-Theoretic Completeness Steps in `Nc` -/

private lemma nc_mem_clauseToPropF {Γ : List (IntFormula α)} {x : Literal α} {l : Clause α}
    (hx : x ∈ l) : Nc (literalToPropF x :: Γ) (clauseToPropF l) := by
  induction l with
  | nil => exact nomatch hx
  | cons y l ih =>
    simp only [clauseToPropF_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .orI1 (.nax List.mem_cons_self)
    · exact .orI2 (ih hx')

private lemma nc_clauseToPropF_of_validClause (Γ : List (IntFormula α)) {l : Clause α}
    (hl : ValidClause l) : Nc Γ (clauseToPropF l) := by
  rw [validClause_iff] at hl
  rcases hl with htop | ⟨A, hpos, hneg⟩
  · exact nc_cut (nc_top Γ) (by simpa only [literalToPropF_lTop] using nc_mem_clauseToPropF htop)
  · exact .orE (nc_lem Γ (.var A))
      (by simpa only [literalToPropF_lPos] using nc_mem_clauseToPropF hpos)
      (by simpa only [literalToPropF_lNeg] using nc_mem_clauseToPropF hneg)

private lemma nc_cnfToPropF_of_validCNF (Γ : List (IntFormula α)) {ll : CNF α}
    (hll : ValidCNF ll) : Nc Γ (cnfToPropF ll) := by
  rw [validCNF_iff] at hll
  induction ll with
  | nil =>
    rw [cnfToPropF_nil]
    exact nc_top Γ
  | cons c ll ih =>
    rw [cnfToPropF_cons]
    exact .andI (nc_clauseToPropF_of_validClause Γ (hll c List.mem_cons_self))
      (ih (fun l' hl' ↦ hll l' (List.mem_cons_of_mem c hl')))

/-- Step (4): every syntactically valid CNF is provable in `Nc` (`CNF_provable`). -/
theorem cnf_provable (ll : CNF α) (h : ValidCNF ll) : Provable (cnfToPropF ll) :=
  nc_cnfToPropF_of_validCNF [] h

private lemma nc_clause_append_impl (Γ : List (IntFormula α)) (l₁ l₂ : Clause α) :
    Nc Γ ((clauseToPropF (l₁ ++ l₂)).imp ((clauseToPropF l₁).or (clauseToPropF l₂))) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, clauseToPropF_nil]
    exact .impI (.orI2 (.nax List.mem_cons_self))
  | cons x l₁ ih =>
    simp only [List.cons_append, clauseToPropF_cons]
    refine .impI (.orE (.nax List.mem_cons_self) (.orI1 (.orI1 (.nax List.mem_cons_self))) ?_)
    have ih' := nc_weak_cons (clauseToPropF (l₁ ++ l₂))
      (nc_weak_cons ((literalToPropF x).or (clauseToPropF (l₁ ++ l₂))) ih)
    refine .orE (.impE ih' (.nax List.mem_cons_self)) ?_ ?_
    · exact .orI1 (.orI2 (.nax List.mem_cons_self))
    · exact .orI2 (.nax List.mem_cons_self)

private lemma nc_cnf_append_elim (Γ : List (IntFormula α)) (ll₁ ll₂ : CNF α) :
    Nc Γ ((cnfToPropF (ll₁ ++ ll₂)).imp ((cnfToPropF ll₁).and (cnfToPropF ll₂))) := by
  induction ll₁ with
  | nil =>
    simp only [List.nil_append, cnfToPropF_nil]
    exact .impI (.andI (nc_top _) (.nax List.mem_cons_self))
  | cons c ll₁ ih =>
    simp only [List.cons_append, cnfToPropF_cons]
    refine .impI ?_
    have ih' := nc_weak_cons (cnfToPropF (c :: (ll₁ ++ ll₂))) ih
    have hsplit : Nc ((clauseToPropF c).and (cnfToPropF (ll₁ ++ ll₂)) :: Γ)
        ((cnfToPropF ll₁).and (cnfToPropF ll₂)) :=
      .impE ih' (.andE2 (.nax List.mem_cons_self))
    exact .andI (.andI (.andE1 (.nax List.mem_cons_self)) (.andE1 hsplit)) (.andE2 hsplit)

private lemma nc_addClause_impl (Γ : List (IntFormula α)) (l : Clause α) (ll : CNF α) :
    Nc Γ ((cnfToPropF (addClause l ll)).imp ((clauseToPropF l).or (cnfToPropF ll))) := by
  induction ll with
  | nil =>
    simp only [addClause_nil, cnfToPropF_nil]
    exact .impI (.orI2 (nc_top _))
  | cons c ll ih =>
    simp only [addClause_cons, cnfToPropF_cons]
    refine .impI ?_
    have h1 : Nc ((clauseToPropF (l ++ c)).and (cnfToPropF (addClause l ll)) :: Γ)
        ((clauseToPropF l).or (clauseToPropF c)) :=
      .impE (nc_weak_cons _ (nc_clause_append_impl Γ l c)) (.andE1 (.nax List.mem_cons_self))
    have h2 : Nc ((clauseToPropF (l ++ c)).and (cnfToPropF (addClause l ll)) :: Γ)
        ((clauseToPropF l).or (cnfToPropF ll)) :=
      .impE (nc_weak_cons _ ih) (.andE2 (.nax List.mem_cons_self))
    refine .orE h1 (.orI1 (.nax List.mem_cons_self)) ?_
    refine .orE (nc_weak_cons (clauseToPropF c) h2) (.orI1 (.nax List.mem_cons_self)) ?_
    exact .orI2 (.andI (.nax (List.mem_cons_of_mem _ List.mem_cons_self)) (.nax List.mem_cons_self))

private lemma nc_disjunct_impl (Γ : List (IntFormula α)) (ll₁ ll₂ : CNF α) :
    Nc Γ ((cnfToPropF (disjunct ll₁ ll₂)).imp ((cnfToPropF ll₁).or (cnfToPropF ll₂))) := by
  induction ll₁ with
  | nil =>
    simp only [disjunct_nil, cnfToPropF_nil]
    exact .impI (.orI1 (nc_top _))
  | cons l ll₁ ih =>
    simp only [disjunct_cons]
    refine .impI ?_
    have hsplit := Nc.impE
      (nc_weak_cons _ (nc_cnf_append_elim Γ (addClause l ll₂) (disjunct ll₁ ll₂)))
      (.nax List.mem_cons_self)
    have h1 : Nc (cnfToPropF (addClause l ll₂ ++ disjunct ll₁ ll₂) :: Γ)
        ((clauseToPropF l).or (cnfToPropF ll₂)) :=
      .impE (nc_weak_cons _ (nc_addClause_impl Γ l ll₂)) (.andE1 hsplit)
    have h2 : Nc (cnfToPropF (addClause l ll₂ ++ disjunct ll₁ ll₂) :: Γ)
        ((cnfToPropF ll₁).or (cnfToPropF ll₂)) :=
      .impE (nc_weak_cons _ ih) (.andE2 hsplit)
    refine .orE h1 ?_ (.orI2 (.nax List.mem_cons_self))
    refine .orE (nc_weak_cons (clauseToPropF l) h2) ?_ (.orI2 (.nax List.mem_cons_self))
    exact .orI1 (.andI (.nax (List.mem_cons_of_mem _ List.mem_cons_self)) (.nax List.mem_cons_self))

private lemma nc_cnf_impl_prov (Γ : List (IntFormula α)) (A : NNF α) :
    Nc Γ ((cnfToPropF (makeCNF A)).imp (nnfToPropF A)) := by
  induction A with
  | nPos P =>
    simp only [makeCNF_nPos, cnfToPropF_cons, cnfToPropF_nil, clauseToPropF_cons,
      clauseToPropF_nil, literalToPropF_lPos, nnfToPropF_nPos]
    exact .impI (.orE (.andE1 (.nax List.mem_cons_self)) (.nax List.mem_cons_self)
      (nc_efq _ _ (.nax List.mem_cons_self)))
  | nNeg P =>
    simp only [makeCNF_nNeg, cnfToPropF_cons, cnfToPropF_nil, clauseToPropF_cons,
      clauseToPropF_nil, literalToPropF_lNeg, nnfToPropF_nNeg]
    exact .impI (.orE (.andE1 (.nax List.mem_cons_self)) (.nax List.mem_cons_self)
      (nc_efq _ _ (.nax List.mem_cons_self)))
  | nBot =>
    simp only [makeCNF_nBot, cnfToPropF_cons, cnfToPropF_nil, clauseToPropF_cons,
      clauseToPropF_nil, literalToPropF_lBot, nnfToPropF_nBot]
    exact .impI (.orE (.andE1 (.nax List.mem_cons_self)) (.nax List.mem_cons_self)
      (.nax List.mem_cons_self))
  | nTop =>
    simp only [makeCNF_nTop, cnfToPropF_cons, cnfToPropF_nil, clauseToPropF_cons,
      clauseToPropF_nil, literalToPropF_lTop, nnfToPropF_nTop]
    exact .impI (nc_top _)
  | nConj B C ihB ihC =>
    simp only [makeCNF_nConj, nnfToPropF_nConj]
    refine .impI ?_
    have hsplit := Nc.impE (nc_weak_cons _ (nc_cnf_append_elim Γ (makeCNF B) (makeCNF C)))
      (.nax List.mem_cons_self)
    exact .andI (.impE (nc_weak_cons _ ihB) (.andE1 hsplit))
      (.impE (nc_weak_cons _ ihC) (.andE2 hsplit))
  | nDisj B C ihB ihC =>
    simp only [makeCNF_nDisj, nnfToPropF_nDisj]
    refine .impI ?_
    have hdisj := Nc.impE (nc_weak_cons _ (nc_disjunct_impl Γ (makeCNF B) (makeCNF C)))
      (.nax List.mem_cons_self)
    refine .orE hdisj ?_ ?_
    · exact .orI1 (.impE (nc_weak_cons _ (nc_weak_cons _ ihB)) (.nax List.mem_cons_self))
    · exact .orI2 (.impE (nc_weak_cons _ (nc_weak_cons _ ihC)) (.nax List.mem_cons_self))

/-- Step (5): `makeCNF A` implies `A` in `Nc` (`CNF_impl_prov`). -/
theorem cnf_impl_prov (A : NNF α) :
    Provable ((cnfToPropF (makeCNF A)).imp (nnfToPropF A)) :=
  nc_cnf_impl_prov [] A

private lemma nc_nnf_impl_prov (Γ : List (IntFormula α)) (A : IntFormula α) :
    Nc Γ ((nnfToPropF (makeNNF A)).imp A) ∧ Nc Γ ((nnfToPropF (makeNNFN A)).imp A.neg) := by
  induction A with
  | var P =>
    simp only [makeNNF_var, nnfToPropF_nPos, makeNNFN_var, nnfToPropF_nNeg]
    exact ⟨.impI (.nax List.mem_cons_self), .impI (.nax List.mem_cons_self)⟩
  | bot =>
    simp only [makeNNF_bot, nnfToPropF_nBot, makeNNFN_bot, nnfToPropF_nTop]
    exact ⟨.impI (.nax List.mem_cons_self), .impI (.impI (.nax List.mem_cons_self))⟩
  | or B C ihB ihC =>
    rcases ihB with ⟨ihB₁, ihB₂⟩
    rcases ihC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · simp only [makeNNF_or, nnfToPropF_nDisj]
      refine .impI (.orE (.nax List.mem_cons_self) ?_ ?_)
      · exact .orI1 (.impE (nc_weak_cons _ (nc_weak_cons _ ihB₁)) (.nax List.mem_cons_self))
      · exact .orI2 (.impE (nc_weak_cons _ (nc_weak_cons _ ihC₁)) (.nax List.mem_cons_self))
    · simp only [makeNNFN_or, nnfToPropF_nConj, IntFormula.neg_def]
      refine .impI (.impI (.orE (.nax List.mem_cons_self) ?_ ?_))
      · have hb : Nc (B :: B.or C :: (nnfToPropF (makeNNFN B)).and (nnfToPropF (makeNNFN C)) :: Γ)
            B.neg :=
          .impE (nc_weak_cons _ (nc_weak_cons _ (nc_weak_cons _ ihB₂)))
            (.andE1 (.nax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        exact .impE hb (.nax List.mem_cons_self)
      · have hc : Nc (C :: B.or C :: (nnfToPropF (makeNNFN B)).and (nnfToPropF (makeNNFN C)) :: Γ)
            C.neg :=
          .impE (nc_weak_cons _ (nc_weak_cons _ (nc_weak_cons _ ihC₂)))
            (.andE2 (.nax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        exact .impE hc (.nax List.mem_cons_self)
  | and B C ihB ihC =>
    rcases ihB with ⟨ihB₁, ihB₂⟩
    rcases ihC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · simp only [makeNNF_and, nnfToPropF_nConj]
      exact .impI (.andI (.impE (nc_weak_cons _ ihB₁) (.andE1 (.nax List.mem_cons_self)))
        (.impE (nc_weak_cons _ ihC₁) (.andE2 (.nax List.mem_cons_self))))
    · simp only [makeNNFN_and, nnfToPropF_nDisj, IntFormula.neg_def]
      refine .impI (.impI (.orE (.nax (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_))
      · have hb : Nc (nnfToPropF (makeNNFN B) :: B.and C ::
            (nnfToPropF (makeNNFN B)).or (nnfToPropF (makeNNFN C)) :: Γ) B.neg :=
          .impE (nc_weak_cons _ (nc_weak_cons _ (nc_weak_cons _ ihB₂))) (.nax List.mem_cons_self)
        exact .impE hb (.andE1 (.nax (List.mem_cons_of_mem _ List.mem_cons_self)))
      · have hc : Nc (nnfToPropF (makeNNFN C) :: B.and C ::
            (nnfToPropF (makeNNFN B)).or (nnfToPropF (makeNNFN C)) :: Γ) C.neg :=
          .impE (nc_weak_cons _ (nc_weak_cons _ (nc_weak_cons _ ihC₂))) (.nax List.mem_cons_self)
        exact .impE hc (.andE2 (.nax (List.mem_cons_of_mem _ List.mem_cons_self)))
  | imp B C ihB ihC =>
    rcases ihB with ⟨ihB₁, ihB₂⟩
    rcases ihC with ⟨ihC₁, ihC₂⟩
    refine ⟨?_, ?_⟩
    · simp only [makeNNF_imp, nnfToPropF_nDisj]
      refine .impI (.orE (.nax List.mem_cons_self) ?_ ?_)
      · refine .impI ?_
        have hnb : Nc (B :: nnfToPropF (makeNNFN B) ::
            (nnfToPropF (makeNNFN B)).or (nnfToPropF (makeNNF C)) :: Γ) B.neg :=
          .impE (nc_weak_cons _ (nc_weak_cons _ (nc_weak_cons _ ihB₂)))
            (.nax (List.mem_cons_of_mem _ List.mem_cons_self))
        exact nc_efq _ C (.impE hnb (.nax List.mem_cons_self))
      · exact .impI (.impE (nc_weak_cons _ (nc_weak_cons _ (nc_weak_cons _ ihC₁)))
          (.nax (List.mem_cons_of_mem _ List.mem_cons_self)))
    · simp only [makeNNFN_imp, nnfToPropF_nConj, IntFormula.neg_def]
      refine .impI (.impI ?_)
      have hb : Nc (B.imp C :: (nnfToPropF (makeNNF B)).and (nnfToPropF (makeNNFN C)) :: Γ) B :=
        .impE (nc_weak_cons _ (nc_weak_cons _ ihB₁))
          (.andE1 (.nax (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hc : Nc (B.imp C :: (nnfToPropF (makeNNF B)).and (nnfToPropF (makeNNFN C)) :: Γ)
          C.neg :=
        .impE (nc_weak_cons _ (nc_weak_cons _ ihC₂))
          (.andE2 (.nax (List.mem_cons_of_mem _ List.mem_cons_self)))
      exact .impE hc (.impE (.nax List.mem_cons_self) hb)

/-- Step (6): `makeNNF A` implies `A` and `makeNNFN A` implies `¬A` in `Nc` (`NNF_impl_prov`). -/
theorem nnf_impl_prov (A : IntFormula α) :
    Provable ((nnfToPropF (makeNNF A)).imp A) ∧
      Provable ((nnfToPropF (makeNNFN A)).imp A.neg) :=
  nc_nnf_impl_prov [] A

/-- Completeness of classical natural deduction (`Completeness` / `Prop_Completeness`). -/
theorem nc_completeness : PropCompleteness α := by
  rw [propCompleteness_iff]
  intro A hvalid
  have hnnfValid : Valid (nnfToPropF (makeNNF A)) := by
    rw [valid_iff] at hvalid ⊢
    intro v
    rw [(nnf_equiv_valid v A).1]
    exact hvalid v
  have hcnfValid : Valid (cnfToPropF (makeCNF (makeNNF A))) := by
    rw [valid_iff] at hnnfValid ⊢
    intro v
    rw [cnf_equiv_valid v (makeNNF A)]
    exact hnnfValid v
  have hsValid : ValidCNF (makeCNF (makeNNF A)) := cnf_valid _ hcnfValid
  have hcnfProv : Provable (cnfToPropF (makeCNF (makeNNF A))) := cnf_provable _ hsValid
  have hnnfProv : Provable (nnfToPropF (makeNNF A)) :=
    .impE (cnf_impl_prov (makeNNF A)) hcnfProv
  exact .impE (nnf_impl_prov A).1 hnnfProv

/-- Soundness and completeness for closed natural-deduction provability: `Provable A ↔ Valid A`. -/
theorem nc_provable_iff_valid (A : IntFormula α) : Provable A ↔ Valid A :=
  ⟨nc_soundness A, nc_completeness A⟩

/-- Soundness and completeness for finite list-context natural deduction: `Nc Γ A ↔ Models Γ A`. -/
theorem nc_iff_models (Γ : List (IntFormula α)) (A : IntFormula α) : Nc Γ A ↔ Models Γ A := by
  refine ⟨nc_soundness_general, fun hm ↦ ?_⟩
  induction Γ generalizing A with
  | nil => exact nc_completeness A hm
  | cons B Γ ih =>
    refine (nc_deduction_iff).mpr (ih (B.imp A) ?_)
    rw [models_iff] at hm ⊢
    intro v hv
    rw [eval_imp_eq_true_iff]
    intro hB
    exact hm v ((satisfies_cons v B Γ).mpr ⟨hB, hv⟩)

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness: Peirce's law `((p₀ → p₁) → p₀) → p₀` is valid and hence provable
via `nc_completeness`. -/
theorem exists_nc_complete_peirce_nat :
    Provable ((((IntFormula.var (0 : ℕ)).imp (.var 1)).imp (.var 0)).imp (.var 0)) := by
  refine nc_completeness _ ?_
  rw [valid_iff]
  intro v
  rw [eval_imp_eq_true_iff, eval_imp_eq_true_iff, eval_imp_eq_true_iff]
  intro h
  cases hv0 : v 0
  · simp only [IntFormula.eval_var, hv0] at h ⊢
    exact h fun h0 ↦ False.elim (Bool.false_ne_true h0)
  · simp only [IntFormula.eval_var, hv0]

end NormalForms

end Papers.arxiv_1503_08744
