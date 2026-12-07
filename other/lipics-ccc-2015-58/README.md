# The List-Decoding Size of Fourier-Sparse Boolean Functions

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2015.58`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ishay Haviv and Oded Regev, *The List-Decoding Size of Fourier-Sparse Boolean Functions*, 30th Conference on Computational Complexity (CCC 2015), LIPIcs Vol. 33, pp. 58–71 ([doi:10.4230/LIPIcs.CCC.2015.58](https://doi.org/10.4230/LIPIcs.CCC.2015.58)).

## Source & Attribution

- **Title**: *The List-Decoding Size of Fourier-Sparse Boolean Functions*
- **Author(s)**: Ishay Haviv, Oded Regev
- **Copyright**: Copyright © Ishay Haviv, Oded Regev (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2015-58`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2015.58; URL: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2015.58; LIPIcs CCC 2015
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical definition, proposition, claim, lemma, theorem, and corollary in the paper is formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.lipics_ccc_2015_58` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Fin n → Bool`, `Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`, `PaperLib.BooleanFunction.fourierSparsity`, `PaperLib.BooleanFunction.spectralNorm`, `AffineSubspace (ZMod 2) (Fin n → ZMod 2)`, `MeasureTheory.Measure`, `PMF`).

## Modules

- `Papers/lipics-ccc-2015-58.lean` — Top-level umbrella re-export module.
- `Papers/lipics-ccc-2015-58/Defs.lean` — Core definitions (`IsBooleanValued`, `IsSignZeroValued`, `IsFourierSparse`, `funcSupport`, `funcDist`, `nonBooleanPoints`, `affineIndicator`, `listDecodingBall`, `sparseSignZeroBall`, `sparseBooleanFns`, `SampleLearner`, `NonAdaptiveTester`) and API lemmas.
- `Papers/lipics-ccc-2015-58/Prelims.lean` — Section 2 preliminaries: Fourier sparsity bounds, Proposition 2.1, Claims 2.2–2.4, and Theorem 2.5 (Chernoff–Hoeffding bound).
- `Papers/lipics-ccc-2015-58/ListDecoding.lean` — Section 3 and Section 1.1 tightness: Lemma 3.1, Corollaries 3.2–3.4, Theorem 1.1, and the subspace indicator tightness lower bound.
- `Papers/lipics-ccc-2015-58/Learning.lean` — Section 3.1 sample complexity of exact learning: Theorem 3.5, Corollary 3.6 / Corollary 1.2, and Theorem 3.7 (including a sharp boundary note at `k = 1`).
- `Papers/lipics-ccc-2015-58/SubspaceRestriction.lean` — Section 4.1 random subspace restriction lemma (Lemma 4.1).
- `Papers/lipics-ccc-2015-58/TestingUpper.lean` — Section 4.1 Booleanity testing query complexity upper bound (Theorem 1.3).
- `Papers/lipics-ccc-2015-58/TestingLower.lean` — Section 4.2 Booleanity testing query complexity lower bound (Lemmas 4.2–4.3, Theorem 1.4).

## Theorem Map

| Paper Result | Source Location | Lean Declaration (`Papers.lipics_ccc_2015_58.*`) |
| --- | --- | --- |
| Proposition 2.1 (Uncertainty Principle) | `paper.md:128` | `prop_2_1_uncertainty_principle` |
| Claim 2.2 (Distance between `k`-sparse functions) | `paper.md:134` | `claim_2_2_dist_mul_ge`, `claim_2_2_dist_ge` |
| Claim 2.3 (Non-Booleanity support lower bound) | `paper.md:138` | `claim_2_3_nonBoolean_card_ge` |
| Claim 2.4 (Codim-`k` affine subspace indicator) | `paper.md:153` | `claim_2_4_affineIndicator_fourierSparse` |
| Theorem 2.5 (Chernoff–Hoeffding bound) | `paper.md:165` | `thm_2_5_chernoff_hoeffding_explicit`, `thm_2_5_chernoff_hoeffding`, `thm_2_5_chernoff_hoeffding_pmf` |
| Lemma 3.1 (Spectral approximation) | `paper.md:177` | `lemma_3_1_spectral_approx_explicit`, `lemma_3_1_spectral_approx` |
| Corollary 3.2 (`{-1, 0, 1}` sparse approximation) | `paper.md:201` | `cor_3_2_sparse_signZero_approx_explicit`, `cor_3_2_sparse_signZero_approx` |
| Corollary 3.3 (`{-1, 0, 1}` sparse count) | `paper.md:215` | `cor_3_3_sparse_signZero_count_explicit`, `cor_3_3_sparse_signZero_count` |
| Corollary 3.4 (List-decoding around `k`-sparse Boolean) | `paper.md:221` | `cor_3_4_list_decoding_sparse_explicit`, `cor_3_4_list_decoding_sparse` |
| Theorem 1.1 (Main list-decoding bound) | `paper.md:48, 227` | `thm_1_1_list_decoding_explicit`, `thm_1_1_list_decoding` |
| Section 1.1 Tightness bound | `paper.md:50` | `listDecodingBall_subspace_lower_bound`, `thm_1_1_tightness_lower_bound` |
| Theorem 3.5 (Sample elimination error bound) | `paper.md:235` | `thm_3_5_learning_elimination_explicit`, `thm_3_5_learning_elimination` |
| Corollary 3.6 & Corollary 1.2 (Learning upper bound) | `paper.md:60, 247` | `cor_3_6_learning_upper_bound_explicit`, `cor_3_6_learning_upper_bound`, `cor_1_2_learning_sample_complexity` |
| Theorem 3.7 (Learning lower bound) | `paper.md:251` | `thm_3_7_counterexample_k_one`, `thm_3_7_learning_lower_bound_explicit`, `thm_3_7_learning_lower_bound` |
| Lemma 4.1 (Random subspace restriction) | `paper.md:284` | `lemma_4_1_random_subspace_nonBoolean` |
| Theorem 1.3 (Booleanity testing upper bound) | `paper.md:69, 295` | `thm_1_3_testing_upper_bound_explicit`, `thm_1_3_testing_upper_bound`, `thm_1_3_testing_upper_bound_all` |
| Lemma 4.2 (Disjoint query spans imply acceptance) | `paper.md:319` | `lemma_4_2_event_implies_accept` |
| Lemma 4.3 (Event probability lower bound) | `paper.md:323` | `lemma_4_3_event_prob_ge` |
| Theorem 1.4 (Booleanity testing lower bound) | `paper.md:75, 311` | `thm_1_4_testing_lower_bound_explicit`, `thm_1_4_testing_lower_bound` |

## Formalization Notes

- **Theorem 3.7 at `k = 1` (`paper.md:251`)**: Theorem 3.7 in the source states an `Ω(k · (n - log₂ k))` sample-complexity lower bound for `1 ≤ k ≤ 2 ^ n`, dividing by `log₂ k` in the proof (`paper.md:270`). When `k = 1`, `log₂ 1 = 0` and every `1`-Fourier-sparse Boolean function on `n` variables is constant (`Papers.lipics_ccc_2015_58.isConst_of_isFourierSparse_one`), so `q = 1` sample suffices for exact learning with probability `1` (`Papers.lipics_ccc_2015_58.thm_3_7_counterexample_k_one`), contradicting an `Ω(n)` lower bound at `k = 1`. The repaired lower bound `Papers.lipics_ccc_2015_58.thm_3_7_learning_lower_bound` (and `thm_3_7_learning_lower_bound_explicit`) holds for all `2 ≤ k ≤ 2 ^ n`.
- **Corollary 3.6 and Theorem 1.3 at `k ≤ 1` (`paper.md:69, 247`)**: At `k = 1`, `log₂ 1 = 0`, so Corollary 3.6 (`cor_3_6_learning_upper_bound`) holds trivially with `q = 0` samples since `1 - 2 ^ (-c · n · 0) = 0`, whereas Corollary 1.2's constant-success-probability (`2 / 3`) formulation (`cor_1_2_learning_sample_complexity`) assumes `2 ≤ k ≤ 2 ^ n`. Similarly, for Booleanity testing (Theorem 1.3), `1`-Fourier-sparse real functions include `±χ_S` for nonempty `S`, which take values in `{-1, 1}` and require `4` uniform queries for rejection probability `15 / 16 ≥ 9 / 10`; `thm_1_3_testing_upper_bound` proves `q ≤ C · k · log₂² k` for all `k ≥ 2`, and `thm_1_3_testing_upper_bound_all` covers all `k : ℕ` with `q ≤ C · k · log₂² k + 4`.
