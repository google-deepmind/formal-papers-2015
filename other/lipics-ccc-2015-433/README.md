# The Space Complexity of Cutting Planes Refutations

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2015.433`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nicola Galesi, Pavel Pudlák, and Neil Thapen, *"The Space Complexity of Cutting Planes Refutations"*, 30th Computational Complexity Conference (CCC 2015), LIPIcs Vol. 33, pp. 433–447, DOI: https://doi.org/10.4230/LIPIcs.CCC.2015.433.

Every compiled definition, lemma, proposition, theorem, and corollary from Sections 2–6 of the paper is formalized inside `namespace Papers.lipics_ccc_2015_433` on canonical `Papers.lipics_ccc_2015_433.Prerequisites.Logic.ProofComplexity.CuttingPlanesCalculus` and `PaperLib.Logic.ProofTheory.Resolution.Basic` carriers.

## Source & Attribution

- **Title**: *The Space Complexity of Cutting Planes Refutations*
- **Author(s)**: Nicola Galesi, Pavel Pudlák, Neil Thapen
- **Copyright**: Copyright © Nicola Galesi, Pavel Pudlák, Neil Thapen (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2015-433`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2015.433; LIPIcs CCC 2015
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/lipics_ccc_2015_433/Defs.lean`: Blackboard Cutting Planes derivations (`CPSpaceDeriv`), inference rules (`IsBoolAxiom`, `IsPosLinComb`, `IsCutRule`, `IsCPStep`), space and coefficient measures (`ineqSpace`, `varInstanceSpace`, `varSetSpace`, `totalSpace`, `CoeffBounded`, `DistinctCoeffBounded`), CNF translation (`clauseToCP`, `cnfToCP`), complete tree contradiction $\mathrm{CT}_n$ (`ctClause`, `ctCNF`, `ctIneq`, `ctCP`), `CPTrace` combinators (`frameWithAxioms`), and **Lemma 2.1**.
- `Papers/lipics_ccc_2015_433/SpaceUpperBoundHelpers.lean`: Combined coefficient/RHS bounds (`CoeffRhsBounded`), space-3 trace helpers (`addPosBoolAxioms`, `addNegBoolAxioms`, `cutSingleton`), and **Lemma 3.1** (`lemma_3_1_trace`, `lemma_3_1`).
- `Papers/lipics_ccc_2015_433/SpaceUpperBoundCT.lean`: Lexicographic threshold inequalities (`lexIneq`, `natToAssign`, `mIneq`, `lIneq`), Claims 1–3 (`lemma_3_2_claim_1`, `lemma_3_2_claim_2`, `lemma_3_2_claim_3`), and **Lemma 3.2** (`lemma_3_2_bounded`, `lemma_3_2`).
- `Papers/lipics_ccc_2015_433/SpaceUpperBound.lean`: Single-inequality $\mathrm{CT}_n$ clause derivation (`derive_ctIneq_from_ineq`), **Theorem 3.3** (`theorem_3_3`, `theorem_3_3_fintype`), and **Theorem 3.4** (`theorem_3_4_bounded`, `theorem_3_4`, `theorem_3_4_fintype`).
- `Papers/lipics_ccc_2015_433/VarSpaceWidth.lean`: CNF encoding of linear inequalities (`ineqCNF`) and Resolution simulation proving **Lemma 4.3** (`lemma_4_3_deriv_varSetSpace`, `lemma_4_3_varSetSpace`, `lemma_4_3`).
- `Papers/lipics_ccc_2015_433/RandomCNFWidth.lean`: Uniform random $k$-CNF probability space (`KClause`, `RandomKCNF`, `uniformProb`), unsatisfiability above $2^k \ln 2$, Hall's marriage and boundary expansion, and the Ben-Sasson–Wigderson linear Resolution width lower bound (`randomKCNF_unsat_and_linear_width`, `randomKCNF_unsat_and_linear_width_std`).
- `Papers/lipics_ccc_2015_433/Corollaries.lean`: **Corollary 4.1** (`corollary_4_1_explicit`, `corollary_4_1`), **Proposition 4.2** (`maxIneqWeight`, `proposition_4_2`), **Corollary 4.4** (`corollary_4_4`, `corollary_4_4_varSetSpace`, `corollary_4_4_std`), and concrete non-vacuity witnesses (`nonvacuity_cp_space_bounds`).
- `Papers/lipics_ccc_2015_433/PigeonholeSpace.lean`: **Lemma 5.2** (`lemma_5_2_trace`, `lemma_5_2`) and **Theorem 5.1** (`theorem_5_1`), constructing polynomial-size $\mathrm{CP}^2$ refutations of $\mathrm{PHP}_n$ in inequality space 5.
- `Papers/lipics_ccc_2015_433/SpaceLowerBound.lean`: **Definition 6.1** (`IsSSymmetric`), **Lemma 6.2** (`lemma_6_2_ineq`, `lemma_6_2_config`), **Lemma 6.3** (`lemma_6_3`), **Lemma 6.4** (`symmKCardSet`, `lemma_6_4`), **Theorem 6.5** (`theorem_6_5`), **Theorem 6.6** (`theorem_6_6`, `theorem_6_6_asymptotic`), and **Corollary 6.7** (`paddedCT`, `corollary_6_7`).
- `Papers/lipics_ccc_2015_433.lean`: Public umbrella re-exporting all modules above.

## Results Mapping

| Paper Result | Lean Declaration(s) | Module |
|---|---|---|
| Lemma 2.1 | `lemma_2_1_inPlace`, `lemma_2_1_add_axiom`, `lemma_2_1_add_axioms` | `Defs.lean` |
| Lemma 3.1 | `lemma_3_1_trace`, `lemma_3_1` | `SpaceUpperBoundHelpers.lean` |
| Lemma 3.2 (Claims 1–3) | `lemma_3_2_claim_1`, `lemma_3_2_claim_2`, `lemma_3_2_claim_3`, `lemma_3_2_bounded`, `lemma_3_2` | `SpaceUpperBoundCT.lean` |
| Theorem 3.3 | `theorem_3_3`, `theorem_3_3_fintype` | `SpaceUpperBound.lean` |
| Theorem 3.4 | `theorem_3_4_bounded`, `theorem_3_4`, `theorem_3_4_fintype` | `SpaceUpperBound.lean` |
| Corollary 4.1 | `corollary_4_1_explicit`, `corollary_4_1` | `Corollaries.lean` |
| Proposition 4.2 | `maxIneqWeight`, `proposition_4_2` | `Corollaries.lean` |
| Lemma 4.3 | `lemma_4_3_deriv_varSetSpace`, `lemma_4_3_varSetSpace`, `lemma_4_3` | `VarSpaceWidth.lean` |
| Corollary 4.4 | `corollary_4_4`, `corollary_4_4_varSetSpace`, `corollary_4_4_std` | `Corollaries.lean` |
| Theorem 5.1 | `theorem_5_1` | `PigeonholeSpace.lean` |
| Lemma 5.2 | `lemma_5_2_trace`, `lemma_5_2` | `PigeonholeSpace.lean` |
| Definition 6.1 | `IsSSymmetric` | `SpaceLowerBound.lean` |
| Lemma 6.2 | `lemma_6_2_ineq`, `lemma_6_2_config` | `SpaceLowerBound.lean` |
| Lemma 6.3 | `lemma_6_3` | `SpaceLowerBound.lean` |
| Lemma 6.4 | `symmKCardSet`, `lemma_6_4` | `SpaceLowerBound.lean` |
| Theorem 6.5 | `theorem_6_5` | `SpaceLowerBound.lean` |
| Theorem 6.6 | `theorem_6_6`, `theorem_6_6_asymptotic` | `SpaceLowerBound.lean` |
| Corollary 6.7 | `paddedCT`, `corollary_6_7` | `SpaceLowerBound.lean` |

## Formalization Notes

- **Lemma 6.4 (`lemma_6_4`)**: The formalized statement includes the explicit boundary hypotheses `2 ≤ n` and `1 ≤ k`, as the strict inequality `< n ^ s * 2 ^ (k ^ s)` fails at degenerate boundary values such as `(n = 1, s = 1, k = 1)`, `(n = 2, s = 1, k = 0)`, or `(n = 0, s ≥ 1)`. These hypotheses are automatically satisfied in Theorem 6.5, where `2 ≤ n` and `k = 2 ^ s ≥ 16`.
