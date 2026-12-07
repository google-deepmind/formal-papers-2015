# Refined Dual Stable Grothendieck Polynomials and Generalized Bender-Knuth Involutions (`arXiv:1509.03803v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pavel Galashin, Darij Grinberg, and Gaku Liu,
*Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
(`arXiv:1509.03803v2`, DOI `10.37236/5737`, *The Electronic Journal of Combinatorics* 23 (3), 2016).

## Source & Attribution

- **Title**: *Refined dual stable Grothendieck polynomials and generalized Bender-Knuth involutions*
- **Author(s)**: Pavel Galashin, Darij Grinberg, Gaku Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1509.03803 (`arXiv:1509.03803v2`, submitted 2015-09-12, revised 2015-10-13); DOI: https://doi.org/10.37236/5737; *The Electronic Journal of Combinatorics* 23 (3), 2016
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Verification**: Every theorem in `Papers.arxiv_1509_03803` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or conditional hypotheses.
- **Compiled source**: Formalized from `groth1.tex` (`arXiv:1509.03803v2`), covering Sections 2–7 in full (all 21 numbered theorems, propositions, lemmas, and corollaries plus Example 3.1 and main worked examples).
- **Namespace & carriers**: All declarations live in `namespace Papers.arxiv_1509_03803`, stated on `YoungDiagram`, `MvPowerSeries`, `MvPolynomial`, `Finsupp`, `Equiv.Perm`, `TauCeti.SkewSemistandardYoungTableau`, `TauCeti.BoundedSkewSSYT`, `TauCeti.skewSchurPoly`, `SemistandardYoungTableau.benderKnuth`, and `SchurQ.IsConnectedDiagram`.
- **0-based indexing**: Rows, columns, and entries are indexed by `ℕ` starting at `0` (so 12-rpps take entries in `{0, 1}` corresponding to `{1, 2}` in the paper). For a 12-table `T` with mixed column `j`, `T.sep j ≥ 1` is the smallest skew row in column `j` with entry `1`, while `T.nrList` records the row indices `T.sep j - 1` of the cells in `NR(T)` (so `T.toTwelveTable.seplist = T.nrList.map (· + 1)`).

## Section-to-Module Map

| Paper section & results | Module | Key declarations |
|:--- |:--- |:--- |
| §§2.1, 2.2, 3.1 — Skew rpps, `ircont`, `ceq`, Eq. (1) | `ReversePlanePartition.lean` | `SkewReversePlanePartition`, `ofSkewSSYT`, `redundantCells`, `ceq`, `ircont`, `sum_ceq_add_sum_ircont`, `BoundedSkewRPP`, `finite_ircont_eq` |
| §§4, 5.1–5.3 — 12-tables, `flip` (Definition 4.1), benign tables (Definition 5.1, Eqs. (2)–(4), Remark 5.2), `ell`, `res_k`, Example 5.3, Proposition 5.4 | `TwelveTable.lean` | `TwelveTable`, `ColType`, `flip`, `IsDescent`, `IsBenign`, `BenignTable`, `sig`, `ell`, `BenignTable.res` |
| §§5.4–5.6, 3.3 — `Rrightarrow` (Definition 5.5), Lemma 5.6, Lemma 5.7, Lemma 5.8 (diamond lemma), Proposition 5.9 (normalization, Definition 5.10), Definition 5.11, Lemma 3.5 | `Normalization.lean` | `ResStepAt`, `ResStep`, `ResStar`, `ResStep.diamond`, `existsUnique_resStar_rpp`, `BenignTable.norm`, `BoundedSkewRPP.twelveBK`, `twelveBK_involutive`, `castCells` |
| §§3.2–3.3 — Two-letter strip reduction and Theorem 3.4 | `GeneralizedBK.lean` | `stripInner`, `stripOuter`, `extractStrip`, `genBK`, `genBK_involutive`, `ceq_genBK`, `ircont_genBK`, `exists_genBK_involution` |
| §6 — Classical Bender-Knuth involutions, Proposition 6.1 and Proposition 6.2 | `ClassicalBK.lean` | `skewBK`, `skewBK_involutive`, `content_skewBK`, `botEquiv_skewBK`, `ofSkewSSYT_skewBK` |
| §§2.2, 3.1–3.2 — Symmetric power series, `s_{λ/μ}`, `g_{λ/μ}`, `g̃_{λ/μ}`, Proposition 2.1, Proposition 2.2, Example 3.1, Proposition 3.2, Theorem 3.3 | `SymmetricSeries.lean` | `IsSymmetricFunction`, `symmetricFunctionSubring`, `skewSchurSeries`, `dualGrothendieckSeries`, `refinedDualGrothendieck`, `refinedDualGrothendieck_eval_one`, `refinedDualGrothendieck_eval_zero`, `refinedDualGrothendieck_isSymmetricFunction`, `refinedDualGrothendieck_singleRow`, `refinedDualGrothendieck_singleCol`, `killCompl_skewSchurSeries_eq_skewSchurPoly` |
| §7.1 — Row supports, column restrictions, Eqs. (10)–(11), Remark 7.1, tight-block decomposition, Lemma 7.2, Definition 7.3, Example 7.4 | `StructureComponents.lean` | `rowSupport`, `HasNoEmptyCols`, `isConnectedDiagram_sdiff_iff`, `restrictCols`, `IsAdmissibleSep`, `IsRepresentable`, `IsIrreducible`, `TightDecomp`, `tightDecomp`, `existsUnique_tightDecomp`, `tightDecomp_concat_eq`, `tightDecomp_component_isIrreducible`, `compDegree` |
| §§7.1, 7.3 — Separator fibers, tight-block rigidity, all-mixed existence, `P_n(x_1, x_2)` | `StructureFibers.lean` | `nrCells`, `nrList`, `RPP12Fiber`, `isRepresentable_nrList`, `isEmpty_rpp12Fiber_of_not_isRepresentable`, `TwelveTable.colType_and_sep_of_tight`, `existsUnique_rpp12_of_allMixed`, `symHomogTwo` |
| §§7.2–7.3 — Lemma 7.12, Theorem 7.5, Eq. (12) | `StructureTheorem.lean` | `pureZero_lt_pureOne_of_isIrreducible`, `glueCols`, `existsUnique_rpp12_of_isIrreducible`, `sum_ircont_rpp12Fiber_of_isIrreducible` |
| §7.2 — Corollary 7.7, Eq. (13), Eq. (9), Figure 3, Example 7.6 | `StructureCorollaries.lean` | `rpp12FiberEquivComponents`, `sum_ircont_rpp12Fiber_of_isRepresentable`, `ceq_eq_iff_nrList_eq`, `twoVarRefinedGrothendieck`, `twoVarCoeffQ`, `twoVarCoeffQ_eq_zero_or_prod`, `twoVarCoeffQ_isSymmetric`, `runningExample_rpp12Fiber_summary` |
| §7.2 — Corollary 7.9, Corollary 7.10, Corollary 7.11 | `StructureUniqueness.lean` | `existsUnique_ircont_swap_of_isIrreducible`, `involutive_of_ircont_swap_of_isIrreducible`, `eq_of_resStar_flip_of_isIrreducible`, `descent_mem_component_of_seplist`, `existsUnique_involution_interchanging_component_pureCols` |
| §§7.1–7.2 — Standing-assumption reductions and Corollary 7.8 (independent second proof of symmetry of `g̃_{λ/μ}`) | `StructureSymmetry.lean` | `trimCols_hasNoEmptyCols`, `splitSkewRPPEquiv`, `refinedDualGrothendieck_eq_mul_of_rowSupport_empty`, `twoVarCoeffQ_isSymmetric_general`, `refinedDualGrothendieck_isSymmetricFunction_via_structure` |
