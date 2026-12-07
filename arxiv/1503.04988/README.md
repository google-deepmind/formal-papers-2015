# Formalization of "Perfect Consistent Hashing" (`arXiv:1503.04988`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Perfect Consistent Hashing*
- **Author(s)**: Matthew Sackman
- **Copyright**: Copyright © 2015 Matthew Sackman (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1503.04988 (`arXiv:1503.04988v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Matthew Sackman's *"Perfect Consistent Hashing"* (`arXiv:1503.04988`) in Lean 4 (`v4.36.0`). All mathematical definitions, algorithms, concrete examples, Erlang implementations, asymptotic bounds, and theorems across Sections 1–5 of `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live inside `namespace Papers.arxiv_1503_04988` and are exported via `Papers/arxiv_1503_04988.lean`. Probability distributions and uniform pushforwards reuse `Cslib.Probability.PMF` (`uniformOfFintype`, `uniformOfFinset`, `uniformOfFintype_map_equiv`) and `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype_map_apply`) together with `Mathlib`.

## Module Structure

| Module | Paper Coverage | Summary |
|---|---|---|
| `Papers.arxiv_1503_04988.Defs` | Section 1 (`main.tex:92-177`) | Uniformity (`IsUniformHash`), minimal remapping (`PreservesExistingOnAdd`, `PreservesSurvivingOnRemove`), modular hashing retention `1 / (|C| + 1) → 0`, general conditional retention `|C| / |C'|` on addition, and equal `1 / |C|` redistribution on removal. |
| `Papers.arxiv_1503_04988.ClassicRing` | Section 2 (`main.tex:179-416`) | Classic circle hashing (`ringHash`), minimal remapping on single- and multi-point addition/removal, collision-resolution dilemma, opposite-point probability, exponential spacing median (`36 · ln 2 ∈ (24.9, 25.0)`), and full binary tree size/occupancy bounds. |
| `Papers.arxiv_1503_04988.UniversalCycle` | Section 3 (`main.tex:418-756, 928-949`) | Shorthand permutations (`n!` bijection), universal-cycle hashing, exact uniformity and equal redistribution on arbitrary removals, verification of the paper's 3- and 4-code cycles, `32`-bit (`12! < 2^32 < 13!`) and `512`-bit (`98! < 2^512 < 99!`) factorial bounds, superlinear `log_2(n!)` growth, and factorial vs. binary tree node ratio tending to `1 / 2`. |
| `Papers.arxiv_1503_04988.UniversalCycleExistence` | Section 3 (`main.tex:504-508`) | Unconditional existence of universal cycles of shorthand permutations for every `n ≥ 2` via a self-contained directed Hierholzer Eulerian-circuit theorem on the `(n - 2)`-permutation overlap digraph. |
| `Papers.arxiv_1503_04988.NewAlgorithm` | Section 4 (`main.tex:758-885, 963-1003`) | Strategy-parameterized factorial-tree permutation algorithm (`consistentHashPermWith`), exact equivalence with the Erlang listing (`fig:code:new`), verification of `fig:tree-3-table`, exact uniformity over all `|C|!` permutations and first elements, minimal remapping and `|C| / (|C| + 1)` retention on addition, and non-commutativity of addition. |
| `Papers.arxiv_1503_04988.MarkerState` | Section 4 & Section 5 (`main.tex:886-916, 1121-1134`) | Removed-code markers (`filteredHashPermWith`), trailing-marker trimming invariance (`trimTrailingNone`), exact uniformity over surviving permutations, heads, and top-`m` replication prefixes, slot removal/reuse, and the canonical `HashRingState` state machine. |
| `Papers.arxiv_1503_04988.SingleResult` | Section 4 & Section 5 (`main.tex:1004-1112`) | Exact correctness proofs for both `O(|C|)` single-result Erlang algorithms (`fig:code:new-one-result` and `fig:code:new-one-result-marker`), key-entropy exhaustion theorems, and unconditional non-degenerate joint non-vacuity witnesses. |

## Paper-to-Lean Result Index

### Section 1: Introduction & Consistent Hashing Foundations

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_1503_04988.*`) |
|---|---|
| Uniformity definition (`main.tex:94-101`) | `IsUniformHash`, `isUniformHash_iff`, `isUniformHash_iff_card` |
| Modular hashing `C[κ mod |C|]` uniformity (`main.tex:98-108`) | `modHash`, `modHash_uniform` |
| Unremapped keys `{δ + ι·|C|·|C'|}` under `modHash` (`main.tex:111-115`) | `modHash_unremapped_iff`, `modHash_unremapped_card_block` |
| Retention probability `1 / (|C| + 1) → 0` (`main.tex:115-122`) | `modHash_retention_prob`, `modHash_retention_tendsto_zero` |
| Minimal remapping on addition & removal (`main.tex:135-165`) | `PreservesExistingOnAdd`, `PreservesSurvivingOnRemove` |
| Conditional retention `|C| / |C'|` & donation `1 / |C'|` on addition (`main.tex:135-158`) | `consistent_add_fiber_eq_inter`, `consistent_add_conditional_retention` |
| Equal `1 / |C|` redistribution on removal (`main.tex:160-165`) | `consistent_remove_conditional_redistribution` |

### Section 2: The Classic Circle Algorithm

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_1503_04988.*`) |
|---|---|
| Circle / ring next-point consistent hashing (`main.tex:181-191`) | `ringDist`, `nextRingPoint`, `ringHash`, `ringHash_apply` |
| Minimal remapping on single- & multi-point addition (`main.tex:246-252`) | `ringHash_add_preserves_existing` |
| Minimal remapping on point removal (`main.tex:252-256`) | `ringHash_remove_preserves_surviving` |
| Collision-resolution dilemma: dropping breaks remapping, first-wins breaks commutativity (`main.tex:223-234`) | `ring_collision_drop_violates_remapping`, `ring_collision_first_wins_noncommutative` |
| Probability two points land opposite on a discrete ring (`main.tex:268-277`) | `two_points_opposite_prob` |
| Exponential spacing median `μ · ln 2` and 10-point circle median `36 · ln 2 ≈ 24.95°` (`main.tex:312-320`) | `exponential_median_eq`, `exponential_ten_points_median` |
| Full binary tree node count `2^(d+1) - 1` & 32-bit occupancy (`main.tex:370-405`) | `fullBinaryTree_nodes`, `classic_32bit_occupancy` |

### Section 3: Universal Cycles of Shorthand Permutations

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_1503_04988.*`) |
|---|---|
| Shorthand permutations in bijection with `S_n` (`|ShorthandPerm n| = n!`, `main.tex:494-504`) | `ShorthandPerm`, `shorthandPermEquivPerm`, `card_shorthandPerm` |
| Existence of universal cycles of shorthand permutations for all `n ≥ 2` (`main.tex:504-508`) | `exists_universalCycle` |
| Universal-cycle ring hashing equals first surviving element in permutation (`main.tex:508-555`) | `IsUniversalCycle`, `universalCycleHash`, `universalCycleHash_eq_firstInPerm` |
| Exact uniformity & equal redistribution under arbitrary removals (`main.tex:555-645`) | `universalCycleHash_uniform`, `universalCycleHash_preserves_surviving_on_remove`, `universalCycleHash_remove_redistribution` |
| Concrete 3- and 4-code universal cycles and removals (`main.tex:518-636`) | `isUniversalCycle_paperCycle3`, `paperCycle3_remove_gamma`, `isUniversalCycle_paperCycle4`, `paperCycle4_remove_gamma`, `paperCycle4_remove_gamma_delta` |
| Key-size factorial limits: `12! < 2^32 < 13!`, `98! < 2^512 < 99!`, non-divisibility of `2^b` by `n!` (`main.tex:660-715`) | `factorial_keySize_32bit`, `factorial_keySize_512bit`, `keySpace_card_ge_factorial_of_perm_surjective`, `factorial_dvd_keySpace_of_perm_uniform`, `not_perm_uniform_two_pow` |
| Superlinear growth `n = o(log_2(n!))` (`main.tex:705-720`) | `two_pow_lt_factorial_of_four_le`, `lt_logb_factorial_of_four_le`, `linear_isLittleO_logb_factorial`, `not_logb_factorial_isBigO_linear` |
| Factorial tree has fewer nodes than a binary tree of `n!` leaves, ratio `→ 1 / 2` (`main.tex:928-949`) | `factorialTree_nodes_lt_binaryTree`, `factorialTree_nodes_ratio_tendsto_half` |

### Section 4 & Section 5: The New Algorithm, Markers, Single-Result Variants & Evaluation

| Paper Claim (`main.tex`) | Lean Declaration (`Papers.arxiv_1503_04988.*`) |
|---|---|
| Strategy-parameterized factorial-tree algorithm & Erlang `fig:code:new` equivalence (`main.tex:767-868, 963-1003`) | `insertAt_eq_insertIdx`, `consistentHashPermWith`, `consistentHashErlang`, `consistentHashErlang_eq_permWith` |
| Exact verification of all rows of `fig:tree-3-table` (`main.tex:840-848`) | `fig_tree_3_table` |
| Exact uniformity over all `|C|!` permutations and first elements (`main.tex:767-885`) | `consistentHashPermWith_injective`, `consistentHashPermWith_uniform_perm`, `consistentHashPermWith_head_uniform` |
| Minimal remapping & exact `|C| / (|C| + 1)` retention on addition (`main.tex:854-885`) | `consistentHashPermWith_append`, `consistentHashPermWith_append_preserves_existing`, `consistentHashPermWith_append_conditional_retention` |
| Addition is non-commutative (`main.tex:899-903`) | `consistentHashPermWith_noncommutative` |
| Removed-code markers, trailing-marker trimming invariance, uniformity, slot removal & reuse (`main.tex:886-916`) | `filteredHashPermWith_trimTrailingNone`, `filteredHashPermWith_uniform_perm`, `filteredHashHeadWith_uniform`, `filteredHashPermWith_remove_slot`, `filteredHashPermWith_reuse_slot`, `filteredHashHeadWith_reuse_slot_preserves_existing` |
| Canonical marker-list state machine (`main.tex:908-916`) | `HashRingState`, `HashRingState.addCode`, `HashRingState.removeCode`, `HashRingState.filteredPerm_addCode`, `HashRingState.filteredPerm_removeCode`, `HashRingState.addCode_preserves_existing`, `HashRingState.removeCode_preserves_surviving` |
| Top-`m` replication / quorum prefix uniformity (`main.tex:1121-1134`) | `filteredHashPermWith_take_uniform` |
| `O(|C|)` single-result Erlang listing `fig:code:new-one-result` (`main.tex:1004-1033`) | `consistentHashSingle`, `singleLoopSteps_eq_length`, `consistentHashSingle_eq_head_erlang`, `consistentHashSingle_uniform`, `consistentHashSingle_append_preserves_existing` |
| `O(|C|)` marker-aware 10-branch Erlang listing `fig:code:new-one-result-marker` (`main.tex:1035-1099`) | `MarkerState`, `markerStep`, `consistentHashMarker`, `consistentHashMarker_eq_filteredHead?`, `consistentHashMarkerAux_ne_undefined`, `consistentHashMarker_eq_some_filteredHead`, `consistentHashMarker_trimTrailingNone`, `consistentHashMarker_uniform` |
| Entropy exhaustion leaves permutations & front codes unreached (`main.tex:1108-1112`) | `entropy_exhaustion_unreachable_perm`, `entropy_exhaustion_fromEnd_unreached_front`, `entropy_exhaustion_erlang_dominates_front` |
| Joint non-vacuity witnesses | `hashRingState_nonvacuous_witness`, `ringHash_nonvacuous_witness` |
