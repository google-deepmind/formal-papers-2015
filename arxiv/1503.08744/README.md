# Propositional Calculus in Coq (`arXiv:1503.08744v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Floris van Doorn's *Propositional Calculus in Coq* (`arXiv:1503.08744v2`).

## Formalization Notes

The notes below record minor statement discrepancies found while formalizing Floris van Doorn's *Propositional Calculus in Coq* (`arXiv:1503.08744v2`, `paper.tex`).

### 1. Section 3.1 (`paper.tex:211, 216–217, 221`): Polarity Inversion in Informal CNF Syntactic Validity

#### Source statement (`arXiv:1503.08744v2`)
In the informal proof sketch of Section 3.1 (`paper.tex:211`), the text defines:
> *"We say that a clause is **syntactically invalid** if either it contains both $p$ and $\neg p$ for some atomic formula $p$, or if it contains $\neg\bot$. We say that $A\cnf$ is **syntactically valid** if it contains no syntactically invalid clauses."*

It then lists:
- *(3)* (`paper.tex:216`): *"If $A\cnf$ is valid then $A\cnf$ is syntactically valid."*
- *(4)* (`paper.tex:217`): *"If $A\cnf$ is syntactically valid then $A\cnf$ is provable."*

#### Note
The prose at `paper.tex:211` inverts *"syntactically invalid"* and *"syntactically valid"*:
1. A clause containing both $p$ and $\neg p$ (or $\neg\bot \equiv \top$) is a tautological disjunction—i.e., **syntactically valid**—rather than syntactically invalid. Calling such a clause *"syntactically invalid"* and calling a CNF *"syntactically valid"* when it contains *no* such clauses characterizes CNFs consisting solely of **non-tautological** clauses (`Papers.arxiv_1503_08744.LiteralValidCNF` in `Papers/arxiv_1503_08744/Errata.lean`).
2. Under this literal prose definition, both statements *(3)* and *(4)* fail:
   - Statement *(3)* fails on the tautology $A = p_0 \vee \neg p_0$: its CNF `makeCNF (makeNNF A)` contains the clause `[Literal.lPos 0, Literal.lNeg 0, Literal.lBot]`, so `cnfToPropF (makeCNF (makeNNF A))` is semantically valid yet fails `LiteralValidCNF` (`Papers.arxiv_1503_08744.sec3_1_item3_counterexample`).
   - Statement *(4)* fails on the atomic formula $A = p_0$: its CNF `makeCNF (makeNNF A) = [[Literal.lPos 0]]` contains no tautological clause, so it satisfies `LiteralValidCNF` yet `cnfToPropF (makeCNF (makeNNF A))` is not provable (`Papers.arxiv_1503_08744.sec3_1_item4_counterexample`).
3. In the contraposition remark at `paper.tex:221`, the prose reverts to the intended sense: calling a non-tautological clause (one lacking $\top$ and any complementary pair $p, \neg p$) *"syntactically invalid"* so that the countervaluation $v(x) = \text{true} \iff \neg x \in C$ makes $C$ evaluate to `false`.

#### Formalized resolution
The Coq definitions in Section 3.3 (`paper.tex:343–345`, `Valid_Clause` and `Valid_CNF`) use the intended sense: a clause is syntactically valid (`Papers.arxiv_1503_08744.ValidClause`) if it contains `⊤` (`Literal.lTop`) or both `p` (`Literal.lPos A`) and `¬p` (`Literal.lNeg A`), and a CNF is syntactically valid (`Papers.arxiv_1503_08744.ValidCNF`) if every clause in it satisfies `ValidClause`. With those definitions, both implications and their converses hold (`Papers.arxiv_1503_08744.cnf_valid` and `Papers.arxiv_1503_08744.cnf_provable` in `Papers/arxiv_1503_08744/Completeness.lean`, and the sharp equivalences `Papers.arxiv_1503_08744.valid_cnfToPropF_iff_validCNF` and `Papers.arxiv_1503_08744.provable_cnfToPropF_iff_validCNF` in `Papers/arxiv_1503_08744/Errata.lean`).

## Source & Attribution

- **Title**: *Propositional Calculus in Coq*
- **Author**: Floris van Doorn
- **Source**: [arXiv:1503.08744](https://arxiv.org/abs/1503.08744) (`arXiv:1503.08744v2`, submitted 30 March 2015; manuscript dated 9 May 2014)
- **Copyright**: Copyright © 2015 Floris van Doorn, retained under the source license.
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/), legal code at [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode). Provided without warranties (Sections 5–6 disclaimer of warranties).
- **Adaptation & non-endorsement notice**: The Lean 4 modules in `Papers/arxiv_1503_08744/` and the accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by the original author is implied.

## Scope and Formalization Choices

All formal definitions, lemmas, and theorems from the compiled manuscript (`paper.tex`, Sections 2–5) are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or custom axioms. Sections 1 (Introduction) and 6 (Conclusion and Future work) contain only expository prose and references.

Key formalization choices:
- **Canonical formula carrier**: Propositional formulas with primitive variables, falsum (`⊥`), conjunction (`∧`), disjunction (`∨`), and implication (`→`)—together with defined negation (`¬A := A → ⊥`) and verum (`⊤ := ¬⊥`)—are represented by `PaperLib.IntFormula α` from `PaperLib.Logic.Intuitionistic.Lindenbaum`, with Boolean valuation semantics given by `PaperLib.IntFormula.eval (H := Bool)`.
- **Arbitrary variable types**: The source Coq development assumes a parameter `PropVars : Set` with constructive decidable equality (`Varseq_dec`). Here `PropVars` is generalized to an arbitrary universe-polymorphic type `α : Type u`, using Lean's classical decidability (`classical`) inside the completeness (`Papers.arxiv_1503_08744.cnf_valid`) and cut-elimination (`Papers.arxiv_1503_08744.gcf_complete_induction`) proofs so no `[DecidableEq α]` constraint appears in public theorem signatures.
- **Equivalence with standard Hilbert provability**: Alongside the bidirectional equivalence between natural deduction (`Papers.arxiv_1503_08744.Nc`) and van Doorn's nine-axiom Hilbert calculus (`Papers.arxiv_1503_08744.Hc`), `Papers.arxiv_1503_08744.hc_iff_classicIntProvable` bridges `Hc` to `PaperLib.ClassicIntProvable`.
- **Section 3.1 terminology note**: The informal proof sketch in Section 3.1 swaps the prose terms *"syntactically invalid"* and *"syntactically valid"* at `paper.tex:211`; `## Formalization Notes` and `Papers/arxiv_1503_08744/Errata.lean` document compiling counterexamples for the literal wording and state the sharp equivalences matching Section 3.3.

## Section-to-Module Map

| Source section / Coq file | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (`a_base`, `b_soundness`) | `Papers.arxiv_1503_08744.Basic` (`Basic.lean`) | `mapFoldRight`, `Satisfies`, `Models`, `Valid`, `Nc`, `Provable`, `nc_soundness_general`, `nc_soundness` |
| Section 3 (`c_completeness`) | `Papers.arxiv_1503_08744.Completeness` (`Completeness.lean`) | `NNF`, `makeNNF`, `makeNNFN`, `Literal`, `Clause`, `CNF`, `makeCNF`, `ValidClause`, `ValidCNF`, `nnf_equiv_valid`, `cnf_equiv_valid`, `cnf_valid`, `cnf_provable`, `cnf_impl_prov`, `nnf_impl_prov`, `nc_completeness` |
| Section 4.1 (`d_hilbert_calculus`) | `Papers.arxiv_1503_08744.HilbertCalculus` (`HilbertCalculus.lean`) | `AxiomH`, `Hc`, `hc_deduction_iff`, `nc_to_hc`, `hc_to_nc`, `nc_equiv_hc`, `hc_iff_classicIntProvable` |
| Section 4.2 (`e_sequent_calculus`) | `Papers.arxiv_1503_08744.SequentCalculus` (`SequentCalculus.lean`) | `G`, `bigOr`, `negL`, `g_to_nc_neg`, `g_to_nc`, `weakL`, `weakR`, `nc_to_g`, `nc_iff_g_singleton`, `g_iff_nc_bigOr` |
| Section 5 (`f_cut_elimination`) | `Papers.arxiv_1503_08744.CutElimination` (`CutElimination.lean`) | `Gcf`, `Validates`, `SequentModels`, `size`, `sizel`, `sizes`, `g_soundness`, `gcf_complete_induction`, `cut_elimination`, `g_iff_gcf` |
| Section 3.1 prose note | `Papers.arxiv_1503_08744.Errata` (`Errata.lean`) | `LiteralInvalidClause`, `LiteralValidCNF`, `sec3_1_item3_counterexample`, `sec3_1_item4_counterexample`, `valid_cnfToPropF_iff_validCNF`, `provable_cnfToPropF_iff_validCNF` |
