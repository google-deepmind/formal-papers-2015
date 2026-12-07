# A Logical Account of Quantum Superpositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Décio Krause and Jonas R. B. Arenhart, *"A logical account of quantum
superpositions"* (`arXiv:1510.08023v1`), inside `namespace Papers.arxiv_1510_08023`.

## Formalization Notes

The notes below record three statement discrepancies in the compiled LaTeX source of Décio Krause
and Jonas R. B. Arenhart, *"A logical account of quantum superpositions"*, `arXiv:1510.08023v1`
(`main.tex`), together with the compiling Lean 4 counterexamples, sharp characterizations, and
adjusted formulations in `namespace Papers.arxiv_1510_08023`.

### 1. Subformula Disjointness Proviso in Clause (ii) of Basic Formulas (`main.tex:85` vs `main.tex:89`)

- **Source location**: Section 2.1 (*Syntax*), `main.tex` lines 85 and 89 (see also lines
  140–143).
- **Note**: Clause (ii) of the inductive definition of basic formulas $\mathcal{B}$
  (line 85) states: *"If $\alpha$ and $\beta$ are basic formulas, so that $\alpha$ and $\beta$
  share no proper subformula, then $(\alpha \star \beta)$ is a basic formula."* Immediately below
  (line 89), the authors explain that this proviso is included *"in order to avoid things like
  $|\psi\rangle \star |\psi\rangle$ from being formulas. So one may formally write the
  superposition of many diverse states, but we shall not allow superposition of a state with
  itself."* As confirmed on line 143, the *proper* subformulas of a basic formula exclude the
  formula itself. Consequently, an atomic state formula $|\psi\rangle$ has an empty set of proper
  subformulas, so $(|\psi\rangle, |\psi\rangle)$ trivially shares no proper subformula and literal
  proper-subformula disjointness does not exclude $|\psi\rangle \star |\psi\rangle$.
- **Lean counterexample and repair** (`Papers/arxiv_1510_08023/Syntax.lean`):
  - Counterexample: `RawBasicFormula.disjoint_properSubformulas_atom_self` proves
    `Disjoint (RawBasicFormula.atom ψ).properSubformulas (RawBasicFormula.atom ψ).properSubformulas`
    for every state variable `ψ : V`.
  - Adjusted formulation: `RawBasicFormula.IsWellFormed` (and hence `BasicFormula V`) requires
    disjointness of reflexive `subformulas` (`Disjoint α.subformulas β.subformulas`, proved
    equivalent to `Disjoint α.atoms β.atoms` in
    `RawBasicFormula.disjoint_subformulas_iff_disjoint_atoms`). This excludes all
    self-superpositions (`RawBasicFormula.not_isWellFormed_sup_self`) and characterizes
    well-formed basic formulas precisely by pairwise-distinct leaf state variables
    (`RawBasicFormula.isWellFormed_iff_nodup_atomsList`).

### 2. Reflexive-World Edge Case in the Semantic Validity Argument for Postulate 4 (`main.tex:151`, `main.tex:163`, `main.tex:177`)

- **Source location**: Section 2.2 (*Semantics*), Definition 2.3(iii) (`main.tex` line 151)
  and semantic validity proof (`main.tex` line 163), paired with Section 2.3 (*Postulates*),
  Postulate 4 (`main.tex` line 177).
- **Note**: Line 163 claims that
  $M(|\psi_1\rangle \star |\psi_2\rangle) \to \neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$
  is semantically valid under Definition 2.3 and the Acceptability condition, arguing that if
  $\mu(\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle), w) = 1$ via an accessible world $w'$ with
  $w R w'$, then $\mu(M(|\psi_1\rangle \star |\psi_2\rangle), w) = 1$ entails
  $\mu(|\psi_1\rangle, w') \neq \mu(|\psi_2\rangle, w')$. However, Definition 2.3(iii) (line 151)
  imposes $\mu(\alpha, w') \neq \mu(\beta, w')$ only on accessible worlds $w' \neq w$, and (unlike
  Definition 2.3(ii) for atomic measurement $M|\psi_1\rangle$, which explicitly requires
  $\mu(|\psi_1\rangle, w) = 1$) does not require $\mu(\alpha \star \beta, w) = 1$ at $w$. On any
  reflexive (T or S4) Kripke frame, $(w, w) \in R$, so taking $w' = w$ with
  $\mu(|\psi_1\rangle \star |\psi_2\rangle, w) = 0$ and
  $\mu(|\psi_1\rangle, w) = \mu(|\psi_2\rangle, w) = 1$ (while assigning opposite truth values on
  strict successors $w' \neq w$) satisfies Acceptability and makes
  $M(|\psi_1\rangle \star |\psi_2\rangle)$ true and $\neg\Diamond(|\psi_1\rangle \wedge
  |\psi_2\rangle)$ false at $w$.
- **Lean counterexample and repairs** (`Papers/arxiv_1510_08023/CatModel.lean`):
  - Counterexample: `exists_s4_nonEuclidean_counterexample_postulate4` constructs an acceptable
    valuation on the three-world reflexive, transitive (S4), non-Euclidean branching frame `catRel`
    refuting validity of
    $M(|\mathrm{alive}\rangle \star |\mathrm{dead}\rangle) \to
    \neg\Diamond(|\mathrm{alive}\rangle \wedge |\mathrm{dead}\rangle)$ at `CatWorld.w0`.
  - Adjusted formulations:
    1. `validOnAcceptable_sup_conj_meas_imp_neg_dia_conj`: conjoining $|\psi_1\rangle \star
       |\psi_2\rangle$ in the antecedent (parallel to Postulate 3 on lines 165 and 176),
       $((|\psi_1\rangle \star |\psi_2\rangle) \wedge M(|\psi_1\rangle \star |\psi_2\rangle)) \to
       \neg\Diamond(|\psi_1\rangle \wedge |\psi_2\rangle)$, is valid on all frames for all
       acceptable valuations.
    2. `validInModel_postulate4_of_irrefl`: on any irreflexive frame ($(w, w) \notin R$), Postulate
       4 holds for all valuations.
    3. `validInModel_postulate4_of_isStateAnchored`: for state-anchored valuations
       (`BasicValuation.IsStateAnchored`, requiring $\mu(\alpha \star \beta, w) = 1$ whenever
       $M(\alpha \star \beta)$ holds at $w$, parallel to Definition 2.3(ii) and instantiated by
       `catValuation_isStateAnchored`), Postulate 4 as written is valid on all frames (including
       all S4 and S5 frames) for all acceptable valuations.
  - Note that in the syntactic Hilbert calculus (`Papers/arxiv_1510_08023/ProofSystem.lean`),
    Postulate 4 is included verbatim (`Thesis.postulate4`) and derives Theorem 3.3
    (`thm_meas_sup_imp_neg_conj`, `main.tex:230`) without modification.

### 3. Clause (1) Membership Guard for Non-Adjunctivity under Quantum Deduction (`main.tex:291`–`302`)

- **Source location**: Section 4 (*Many worlds and a new quantum logic*), Definition 4.1
  (*Quantum Deduction*, `main.tex` lines 291–298) and accompanying non-adjunctivity remark
  (`main.tex` line 302).
- **Note**: Immediately following Definition 4.1, line 302 states without restricting $\Gamma$ that
  *"we have neither $\Gamma \Vvdash |\psi\rangle \wedge \neg_2|\psi\rangle$ nor
  $\Gamma \Vvdash |\psi\rangle \wedge \neg_1|\psi\rangle$."* However, Clause (1) of Definition 4.1
  (line 294) includes $\Gamma$ directly ($\alpha \in \Gamma \implies \Gamma \Vvdash \alpha$), so
  whenever a contradictory conjunction $\varphi \wedge \neg_1\varphi$ (respectively
  $\varphi \wedge \neg_2\varphi$) is already an explicit member of $\Gamma$, Clause (1) yields
  $\Gamma \Vvdash \varphi \wedge \neg_1\varphi$ (respectively
  $\Gamma \Vvdash \varphi \wedge \neg_2\varphi$). Neither Clause (2) (theses) nor Clause (3)
  (non-trivial classical sub-deduction) can ever derive either conjunction, so the non-adjunctivity
  property holds if and only if $(\varphi \wedge \neg_1\varphi) \notin \Gamma$ and
  $(\varphi \wedge \neg_2\varphi) \notin \Gamma$; in particular, it holds unconditionally for
  split-world premise pairs such as $\{|\psi\rangle, \neg_1|\psi\rangle\}$ and
  $\{|\psi\rangle, \neg_2|\psi\rangle\}$.
- **Lean characterizations and non-adjunction results**
  (`Papers/arxiv_1510_08023/QuantumDeduction.lean`):
  - Exact iff characterizations: `quantumDerives_conj_neg_iff_mem` proves
    `QuantumDerives sys Γ (φ.conj φ.neg) ↔ φ.conj φ.neg ∈ Γ` and
    `quantumDerives_conj_contraryNeg_iff_mem` proves
    `QuantumDerives sys Γ (φ.conj φ.contraryNeg) ↔ φ.conj φ.contraryNeg ∈ Γ` across `T`, `S4`,
    and `S5`.
  - Split-world non-adjunction: `not_quantumDerives_conj_neg1_of_pair` and
    `not_quantumDerives_conj_contraryNeg_of_pair` prove that from
    $\Gamma = \{|\psi\rangle, \neg_1|\psi\rangle\}$ (respectively
    $\{|\psi\rangle, \neg_2|\psi\rangle\}$), each individual premise is quantum-deducible while
    their conjunction is not, keeping $\Gamma$ $\Vvdash$-non-trivial (`IsQuantumNontrivial`).

## Source & Attribution

- **Title**: *A logical account of quantum superpositions*
- **Author(s)**: Decio Krause, Jonas R. B. Arenhart
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1510.08023 (`arXiv:1510.08023v1`); DOI: https://doi.org/10.1142/9789813146280_0002; arXiv quant-ph (2015)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Basis

Every definition, postulate, semantic validity argument, syntactic theorem, corollary, branching
Kripke model, and Square-of-Opposition relation in `arXiv:1510.08023v1` is formalized and proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture hypotheses. Three statement notes on the compiled TeX
source (the proper-subformula wording in the inductive definition of basic formulas, the
reflexive-world edge case in the semantic argument for Postulate 4, and the Clause (1) membership
guard for the §4 non-adjunctivity remark) are documented with compiling counterexamples, sharp
characterizations, and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1510_08023/Syntax.lean` | Two-tiered syntax of basic formulas $\mathcal{B}$ (`RawBasicFormula`, `BasicFormula`) and general formulas (`Formula`), Sasaki-hook implication (`Formula.sasakiImp`) and its `Ortholattice.sasakiHook` / Boolean evaluation bridges, choice-negation pairings (`OrthogonalPairing`, `CatState`), and Hilbert-space subspace non-exhaustiveness (`hilbert_superposition_not_mem_subspace_or_orthogonal`, `qubit_superposition_not_mem_axis_or_orthogonal`). |
| `Papers/arxiv_1510_08023/Semantics.lean` | Basic valuations (`BasicValuation`), acceptability (`BasicValuation.IsAcceptable`), state-anchored measurement (`BasicValuation.IsStateAnchored`), recursive measurement and formula satisfaction (`BasicFormula.SatisfiesMeas`, `Formula.Satisfies`, `Formula.eval`) on `SetRel W W`, and semantic validity proofs for Postulates 1–3. |
| `Papers/arxiv_1510_08023/CatModel.lean` | Three-world reflexive, transitive, non-Euclidean branching Kripke model (`CatWorld`, `catRel`, `not_isEuclidean_catRel`, `catValuation`) for Schrödinger's cat (Figure 1), together with the Postulate 4 S4 counterexample (`exists_s4_nonEuclidean_counterexample_postulate4`) and three sharp semantic repairs. |
| `Papers/arxiv_1510_08023/ProofSystem.lean` | Hilbert modal superposition calculi (`ModalSystem` = `T`, `S4`, `S5`; `Thesis`; `Derives`) with Postulates 1–4, Kalmár propositional tautology lifting (`Thesis.of_tautology`), the local Deduction Theorem (`derives_insert_iff`), and all syntactic results of §3 (`thm_sup_imp_neg_conj_neg`, `thm_sup_imp_neg_conj`, `cor_sup_orth_imp_neg_conj`, `thm_meas_sup_imp_neg_conj`, `thm_state_derives_neg_sup`, `thm_conj_derives_neg_sup`). |
| `Papers/arxiv_1510_08023/QuantumDeduction.lean` | Kripke soundness (`Thesis.sound`, `Derives.sound`), consistency and $\vdash$-non-triviality (`IsConsistent`, `IsNontrivial`, `isConsistent_iff_isNontrivial`), quantum deduction $\Gamma \Vvdash \alpha$ (`QuantumDerives`, `IsQuantumNontrivial`), Béziau's modal paraconsistency of $\neg_3 \varphi := \neg\square\varphi$ (`paraconsistentNeg_non_explosive`), non-adjunctivity for $\neg_1$ and $\neg_2$, Theorem 4.1 (`thm_sup_imp_paraconsistentNeg_conj`, `sup_not_derives_contradictions`, `sup_not_quantumDerives_contradictions`), and the Square of Opposition interplay on the cat model (Figure 2, `catModel_square_of_opposition`, `catModel_neg1_alive_iff_neg3_neg1_dead`). |
