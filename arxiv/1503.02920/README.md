# Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianer Chen and Chao Xu, *Dealing With 4-Variables by Resolution: An
Improved MaxSAT Algorithm* (`arXiv:1503.02920`), establishing the complete correctness and
multi-tape Turing-machine running-time bounds `O*(1.3226 ^ k)` for simplified MaxSAT and
`O*(1.3248 ^ k)` for general parameterized unweighted MaxSAT unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *Dealing With 4-Variables by Resolution: An Improved MaxSAT Algorithm*
- **Author(s)**: Jianer Chen, Chao Xu
- **Copyright**: Copyright © 2015 Jianer Chen, Chao Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1503.02920 (`arXiv:1503.02920v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reused Carriers

Every declaration in this package lives under `namespace Papers.arxiv_1503_02920` and is built
directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` definitions:

- **Propositional CNF & MaxSAT**: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause`,
  `Cslib.Logic.PL.Literal`, `Cslib.Complexity.MaxSATQuery`, `Cslib.Complexity.MaxSATThreshold`,
  `Cslib.Complexity.encMaxSATQuery`, `Cslib.Complexity.encCNF`.
- **Branching vectors**: `Cslib.BranchingVector.charSum`, `Cslib.BranchingVector.branchingRoot`,
  `Cslib.BranchingVector.charSum_antitone`.
- **Set Cover & polynomial-time base case**: `Cslib.Complexity.SetSystem`,
  `Cslib.Complexity.SetCover`, `Cslib.Complexity.encSetSystem`,
  `Cslib.Complexity.Graph.maximumMatching` (used to solve frequency-`≤ 2`, set-size-`≤ 2`
  reduced Set Cover instances in polynomial time via maximum matching).
- **Multi-tape Turing machine complexity & explicit-stack recursion**:
  `Cslib.Complexity.DecidableInTimeO`, `Cslib.Algorithms.StackRecursion.Scheme`,
  `Cslib.Algorithms.StackRecursion.Invariant`, `Turing.MultiTapeTM.ComputableInPolyTime`, and
  `Cslib.GenericRAM.NativeCertificate.FactorTimePolySpace`.

## Source-to-Lean Mapping

Every definition, reduction rule, branching lemma, and complexity theorem compiled from
`main.tex` is formalized 1:1 in `namespace Papers.arxiv_1503_02920`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 `O(k²)` kernelization | `yesInstance_of_two_mul_le_length`, `kernel_large_clause_safe` | `Reductions.lean` |
| Section 3 R-Rules 1–5 | `rRule1_taut_safe`, `rRule1_unit_safe`, `rRule2_safe`, `rRule3_safe`, `rRule4_safe`, `rRule5_safe` | `Reductions.lean` |
| Lemma 3.1 (line 354, R-Rule 6) | `lemma_lemchen1` (`rRule6_maxSatOpt`) | `Reductions.lean` |
| Lemma 3.2 (line 415, R-Rule 7) | `lemma_lemchen2` (`rRule7_maxSatOpt`) | `Reductions.lean` |
| Lemma 4.1 (line 504, B-Rule 1) | `lemma_br1_deg6`, `lemma_br1_three_two` | `BranchingLow.lean` |
| Lemma 4.2 (line 520, B-Rule 2) | `lemma_br2` (`bRule2Step`, `lemma_br2_polyTime`) | `BranchingRule2.lean`, `PolyTimeMaxSATBranchLow.lean` |
| Lemma 4.3 (line 538, B-Rule 3) | `lemma_br3` (`bRule3Step`, `lemma_br3_polyTime`) | `BranchingMid.lean`, `PolyTimeMaxSATBranchLow.lean` |
| Lemma 4.4 (line 567, B-Rule 4) | `lemma_br4` (`bRule4Step`, `lemma_br4_polyTime`) | `BranchingMid.lean`, `PolyTimeMaxSATBranchLow.lean` |
| Lemma 4.5 (line 596, B-Rule 5) | `lemma_br5` (`bRule5Step`, `lemma_br5_polyTime`) | `BranchingMid.lean`, `PolyTimeMaxSATBranchLow.lean` |
| Lemma 4.6 (line 610, B-Rule 6) | `lemma_br6` (`bRule6Step`, `lemma_br6_polyTime`) | `BranchingMid.lean`, `PolyTimeMaxSATBranchLow.lean` |
| Lemma 4.7 (line 627, B-Rule 7) | `lemma_br7` (`bRule7Step`, `lemma_br7_polyTime`) | `BranchingSkew.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 4.8 (line 656, B-Rule 8) | `lemma_br8` (`bRule8Step`, `lemma_br8_polyTime`) | `BranchingSkew.lean`, `PolyTimeMaxSATBranch.lean` |
| Definition 1 (line 691, skewed / evened `(2,2)`-literal) | `IsSkewed`, `IsEvened`, `skewed_or_evened_of_noBRule1to8` | `BranchingSkew.lean` |
| Lemma 4.9 (line 701, B-Rule 9) | `lemma_br9` (`bRule9Step`, `lemma_br9_polyTime`) | `BranchingHighA.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 4.10 (line 727, B-Rule 10) | `lemma_br10` (`bRule10Step`, `lemma_br10_polyTime`) | `BranchingHighA.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 4.11 (line 771, B-Rule 11) | `lemma_br11` (`bRule11Step`, `lemma_br11_polyTime`) | `BranchingHighA.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 4.12 (line 828, B-Rule 12) | `lemma_br12` (`bRule12Step`, `lemma_br12_polyTime`) | `BranchingHighB.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 4.13 (line 849, B-Rule 13) | `lemma_br13`, `bRule13Step_sound`, `bRule13Half_sound` (incl. `(10, 10, 6, 6, 5, 5)` vector), `lemma_br13_polyTime` | `BranchingHighB.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 4.14 (line 921, B-Rule 14) | `lemma_br14` (`bRule14Step`, `lemma_br14_polyTime`) | `BranchingHighB.lean`, `PolyTimeMaxSATBranch.lean` |
| Lemma 5.1 (line 986) | `lemma_yana`, `yanaAssign` (`lemma_yana_polyTime`) | `Simplified.lean`, `PolyTimeMaxSAT.lean` |
| Theorem 5.2 (line 1023, van Rooij–Bodlaender) | `theorem_rooij` (`scScheme_eval`), `theorem_rooij_search` (`scMinCover`) | `PolyTimeSetCover.lean`, `PolyTimeSetCoverSearch.lean` |
| Lemma 5.3 (line 1038) | `lemma_chennew`, `lemma_chennew_assoc`, `assignmentListOfCover` (`lemma_chennew_polyTime`), `maxSatOpt_eq_sub_optCoverSize` | `Simplified.lean`, `PolyTimeMaxSAT.lean` |
| Theorem 5.4 (line 1080, Simplified MaxSAT) | `theorem_chenthm1`, `theorem_chenthm1_search` (`simpSolve`) | `MaxSATEval.lean` |
| Figure 2 & Theorem 5.5 (lines 1108, 1131, General MaxSAT) | `theorem_mainthm`, `theorem_mainthm_search` (`maxSatSolve`, `maxSatScheme_eval`) | `MaxSATEval.lean`, `MainAlgorithm.lean` |

### Non-Vacuity Witnesses

Two concrete, non-degenerate joint non-vacuity theorems in `MainAlgorithm.lean` verify that the
paper's structural predicates and languages are jointly inhabited on intended-domain instances:

- `witness_simplified_and_irreducible`: exhibits a 4-variable, 7-clause CNF formula that is
  simultaneously `IsSimplified` and `IsIrreducible`, belongs to `SimplifiedMaxSAT` (and
  `MaxSATThreshold`) at target `6`, and fails `MaxSATThreshold` at target `7`.
- `witness_reduced_setCover`: exhibits a 6-element, 6-set 3-uniform Set Cover instance that is
  `IsSCReduced`, lies in `Bounded4SetCover` at budget `2`, and fails at budget `1`.

## Module Structure

- `Defs.lean`: CNF/MaxSAT semantics, `YesInstance`, `WellFormedCNF`, `cleanCNF`, `litOcc`,
  `unitOcc`, `varDeg`, `ValidBranching`, `mainBase := 21705 / 16384`, plastic-number bounds.
- `Reductions.lean`, `ReductionR1to6.lean`, `ReductionExec.lean`: kernelization, R-Rules 1–7
  (`lemma_lemchen1`, `lemma_lemchen2`), `IsIrreducible`, executable `reduceR1to6Step`, `reduceStep`,
  `reduceAll`, and their soundness/termination specifications.
- `BranchingLow.lean`, `BranchingRule2Helpers.lean`, `BranchingRule2.lean`, `BranchingMid.lean`,
  `BranchingSkew.lean`, `BranchingHighA.lean`, `BranchingHighB.lean`: Definition 1 (`IsSkewed`,
  `IsEvened`), B-Rules 1–14 (`lemma_br1_deg6`–`lemma_br14`), and unified `branchStep`.
- `SetCoverMeasure.lean`, `SetCoverReduce.lean`, `SetCoverBase.lean`,
  `SetCoverBranchHelpers.lean`, `SetCoverBranch.lean`: complete self-contained measure-and-conquer
  algorithm for bounded-4 Set Cover (`scBase := 394 / 393`, Rules 1–5, matching base case,
  branching analysis).
- `Simplified.lean`: `IsSimplified`, `SimplifiedMaxSAT`, `flipToSimplified`, `yanaAssign`,
  `lemma_yana`, `toSetSystem`, `assignmentOfCover`, `assignmentListOfCover`, and `lemma_chennew` /
  `lemma_chennew_assoc`.
- `PolyTimeSetCoverSteps.lean`, `PolyTimeSetCover.lean`, `PolyTimeSetCoverSearch.lean`:
  multi-tape polynomial-time step certificates, `scScheme`, `theorem_rooij`, and constructive
  minimum set cover solver `scMinCover` (`theorem_rooij_search`).
- `PolyTimeMaxSATReduce.lean`, `PolyTimeMaxSATBranchLow.lean`, `PolyTimeMaxSATBranch.lean`,
  `PolyTimeMaxSAT.lean`: multi-tape polynomial-time certificates for `reduceAll`, `branchStep`,
  `flipToSimplified`, `toSetSystem`, `maxSatScheme`, `yanaAssign` (`lemma_yana_polyTime`),
  `assignmentOfCover`, and `assignmentListOfCover` (`lemma_chennew_polyTime`).
- `MaxSATEval.lean`: `theorem_chenthm1`, `theorem_chenthm1_search` (`simpSolve`), and
  `maxSatScheme_eval`.
- `MainAlgorithm.lean`: encoding-length bounds, binary fuel, `maxSatDec`, `theorem_mainthm`,
  `maxSatSolve`, `theorem_mainthm_search`, and non-vacuity witnesses.

## Formalization Notes

- **Decision and Constructive Search Statements**: `theorem_rooij`, `theorem_chenthm1`, and
  `theorem_mainthm` formalize the threshold decision formulations (`Bounded4SetCover`,
  `SimplifiedMaxSAT`, `MaxSATThreshold`), while `theorem_rooij_search` (`scMinCover`),
  `theorem_chenthm1_search` (`simpSolve`), and `theorem_mainthm_search` (`maxSatSolve`) formalize
  the constructive witness-producing optimization/search formulations on multi-tape Turing machines
  within the same `O*` running times and polynomial space.
- **Polynomial-Time Assignment Constructions**: `lemma_yana_polyTime`,
  `computableInPolyTime_assignmentOfCover`, and `lemma_chennew_polyTime` certify `yanaAssign`,
  `assignmentOfCover`, and `assignmentListOfCover` as `ComputableInPolyTime` on multi-tape Turing
  machines.
- **Branching Vector Intermediate Step & Polynomial-Time Certificates**: `bRule13Step_sound` and
  `lemma_br13` both certify the executable branching `bRule13Step` against the intermediate
  `(10, 10, 6, 6, 5, 5)` branching vector and its dominance over `(3, 2)`; `lemma_br2`–`lemma_br14`
  all bind the executable polynomial-time steps `bRule2Step`–`bRule14Step`, paired with
  multi-tape `ComputableInPolyTime` certificates in `lemma_br2_polyTime`–`lemma_br14_polyTime`.
- All definitions and theorems compile `sorry`-free under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

