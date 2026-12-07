# Existence of k-ary Trees: Subtree Sizes, Heights and Depths (`arXiv:1510.00958`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Akshar Varma, *"Existence of k-ary Trees: Subtree Sizes, Heights and Depths"* (`arXiv:1510.00958`). All definitions, characterizations, multi-stage Strong NP-Completeness reductions, and polynomial-time algorithms are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1510_00958`, exported via `Papers/arxiv_1510_00958.lean`.

## Source & Attribution

- **Title**: *Existence of k-ary Trees: Subtree Sizes, Heights and Depths*
- **Author(s)**: Akshar Varma
- **Copyright**: Akshar Varma
- **Source**: https://arxiv.org/abs/1510.00958 (`arXiv:1510.00958v2`); arXiv:1510.00958
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **`Mathlib`**: `BinaryTree Unit` (`Mathlib.Data.Tree.Basic`), `List.Perm`, `Polynomial` (`Polynomial.eval`), `List.mergeSort`.
- **`Cslib`**: `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPComplete`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`.
- **`CslibFrontier`**: `Turing.MultiTapeTM.ComputableInPolyTime` and multi-tape binary/unary/list polynomial-time combinators, together with `CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction` (`PositiveOneInExactThreeSATThree_npHard`, used to prove 3-Dimensional Matching NP-Hardness and Garey–Johnson's Theorem 3.1 `NMTS_stronglyNPComplete` unconditionally under standard Lean axioms).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1510_00958/Defs.lean` | `RootedTree`, subtree size/height/depth/combined sequences, `completeKaryTree`, `binSizeItrList`, all 27 decision problems, canonical binary encodings |
| `Papers/arxiv_1510_00958/CompleteTree.lean` | Properties of complete `k`-ary trees (`completeKaryTree_isKary`, `completeKaryTree_full`, `numNodes_completeKaryTree`, `height_completeKaryTree_eq_iff`, descendant size bounds) |
| `Papers/arxiv_1510_00958/StrongNP.lean` | Definitions 2.8–2.11 and Remark 2.12 (`boundedSubproblem`, `StronglyNPComplete`, `PseudoPolyTransformation`, `StronglyNPComplete.of_pseudoPolyTransformation`) |
| `Papers/arxiv_1510_00958/ParentArray.lean` | Valid parent arrays, bijection with `RootedTree`, attribute preservation |
| `Papers/arxiv_1510_00958/TreeNP.lean` | Polynomial-time parent-array verifiers and `∈ NP` proofs for all 14 hard tree realization problems |
| `Papers/arxiv_1510_00958/ThreeDM.lean` | 3-Dimensional Matching (`ThreeDM`) and 1-in-3 SAT reduction `ThreeDM_npHard` |
| `Papers/arxiv_1510_00958/NMTSBase.lean` | `NMTSInstance`, `NMTS`, `NMTS_mem_NP`, base-`B` packing and forward reduction from `ThreeDM` |
| `Papers/arxiv_1510_00958/NMTS.lean` | Theorem 3.1 (`NMTS_stronglyNPComplete`, `NMTS_npComplete`) |
| `Papers/arxiv_1510_00958/NMTSK.lean` | Section 3.1.1 (`NMTSK_stronglyNPComplete`, `NMTSK_npComplete` for `k ≥ 2`) |
| `Papers/arxiv_1510_00958/KPwT.lean` | Section 3.1.2 (`KPwT_stronglyNPComplete`, `KPwT_npComplete` for `k ≥ 2`) |
| `Papers/arxiv_1510_00958/SubtreeSizeReduction.lean` | Unified `(size, (height, depth))` reduction `kpwtToTreeSHD` and forward proof `kpwtToTreeSHD_forward` |
| `Papers/arxiv_1510_00958/SubtreeSizeHardness.lean` | Downward-forcing converse `kpwtToTreeSHD_converse` for any `k`-ary tree |
| `Papers/arxiv_1510_00958/CombinedHardness.lean` | Section 3.1.3, Corollary 3.5, Corollaries 5.1–5.3: all 14 Strong NP-Complete and NP-Complete theorems |
| `Papers/arxiv_1510_00958/DepthPoly.lean` | Section 3.2 (`Complete`/`Degenerate` subtree sizes in `P`) and Section 4.1 (all 4 depth variants in `P`, merge-sort comparison bound, Case-1 note) |
| `Papers/arxiv_1510_00958/HeightPoly.lean` | Section 4.2 (all 4 height variants in `P`, strand-decomposition characterizations, Case-1 notes) |
| `Papers/arxiv_1510_00958/SyncHeightDepthPoly.lean` | Section 5.1 (`SyncHeightDepthRealizable`, `FullSyncHeightDepthRealizable`, `Complete`/`Degenerate` combined `(S, H, D)` in `P`) |
| `Papers/arxiv_1510_00958/SizeItrPoly.lean` | Section 5.2 Corollary 5.4 (`binSizeItrList_unique`, `SyncSizeItrRealizable_mem_P`) and concrete non-vacuity witnesses |
| `Papers/arxiv_1510_00958.lean` | Thin root export module |

## Correspondence Table

| Paper Reference (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, Example 1 (`L155–166`) | `example1_subtreeSizeRealizable_witness` |
| Definitions 2.1–2.7 (`L214–244`) | `RootedTree`, `RootedTree.IsKary`, `RootedTree.IsFullKary`, `RootedTree.IsDegenerate`, `completeKaryTree`, `RootedTree.IsCompleteKary`, `RootedTree.subtreeSizes`, `RootedTree.heights`, `RootedTree.depths` |
| Definitions 2.8–2.11, Remark 2.12 (`L245–281`) | `boundedSubproblem`, `StronglyNPComplete`, `PseudoPolyTransformation`, `StronglyNPComplete.of_pseudoPolyTransformation`, `StronglyNPComplete.npComplete` |
| Section 3.1, Theorem 3.1 (`theorem:nmts`, `L304–322`) | `NMTS_stronglyNPComplete`, `NMTS_npComplete` |
| Section 3.1.1 (`sect:prove-nmtsk`, `prob:nmtsk`, `L324–383`) | `NMTSK_stronglyNPComplete`, `NMTSK_npComplete` |
| Section 3.1.2 (`sect:prove-kpwt`, `L385–465`) | `KPwT_stronglyNPComplete`, `KPwT_npComplete` |
| Section 3.1.3 (`sect:prove-sssk`, `L467–613`) | `SubtreeSizeRealizable_stronglyNPComplete`, `SubtreeSizeRealizable_npComplete` |
| Corollary 3.5 (`coro:full-sssk`, `L615–626`) | `FullSubtreeSizeRealizable_stronglyNPComplete`, `FullSubtreeSizeRealizable_npComplete` |
| Section 3.2 (`sect:sssk-positive`, `L634–653`) | `CompleteSubtreeSizeRealizable_mem_P`, `DegenerateSubtreeSizeRealizable_mem_P` |
| Section 4.1 (`sect:depth`, `L666–695`) | `mem_depthRealizable_iff`, `DepthRealizable_mem_P`, `mem_fullDepthRealizable_iff`, `FullDepthRealizable_mem_P`, `mem_completeDepthRealizable_iff`, `CompleteDepthRealizable_mem_P`, `mem_degenerateDepthRealizable_iff`, `DegenerateDepthRealizable_mem_P`, `mergeSort_sequence_countQueries_le` |
| Section 4.2 (`sect:height`, `L697–755`) | `mem_heightRealizable_iff`, `HeightRealizable_mem_P`, `mem_fullHeightRealizable_iff`, `FullHeightRealizable_mem_P`, `mem_completeHeightRealizable_iff`, `CompleteHeightRealizable_mem_P`, `mem_degenerateHeightRealizable_iff`, `DegenerateHeightRealizable_mem_P` |
| Section 5.1 (`sect:combined`, `L762–792`) | `mem_syncHeightDepthRealizable_iff`, `SyncHeightDepthRealizable_mem_P`, `mem_fullSyncHeightDepthRealizable_iff`, `FullSyncHeightDepthRealizable_mem_P`, `CompleteSyncSizeHeightDepthRealizable_mem_P`, `DegenerateSyncSizeHeightDepthRealizable_mem_P` |
| Corollary 5.1 (`coro:SD`, `L794–811`) | `SyncSizeDepthRealizable_stronglyNPComplete`, `AsyncSizeDepthRealizable_stronglyNPComplete`, `FullSyncSizeDepthRealizable_stronglyNPComplete`, `FullAsyncSizeDepthRealizable_stronglyNPComplete` (and `_npComplete` companions) |
| Corollary 5.2 (`coro:HS`, `L814–834`) | `SyncSizeHeightRealizable_stronglyNPComplete`, `AsyncSizeHeightRealizable_stronglyNPComplete`, `FullSyncSizeHeightRealizable_stronglyNPComplete`, `FullAsyncSizeHeightRealizable_stronglyNPComplete` (and `_npComplete` companions) |
| Corollary 5.3 (`coro:HDS`, `L836–840`) | `SyncSizeHeightDepthRealizable_stronglyNPComplete`, `AsyncSizeHeightDepthRealizable_stronglyNPComplete`, `FullSyncSizeHeightDepthRealizable_stronglyNPComplete`, `FullAsyncSizeHeightDepthRealizable_stronglyNPComplete` (and `_npComplete` companions) |
| Section 5.2, Corollary 5.4 (`coro:itr`, `L842–880`) | `binSizeItrList_unique`, `SyncSizeItrRealizable_mem_P` |

## Formalization Notes

Three minor boundary/presentation clarifications in Sections 4.1 and 4.2 of `arXiv:1510.00958` (`main.tex`) are documented with compiling counterexample witnesses under standard Lean axioms and repaired with the sharp necessary-and-sufficient conditions:

1. **Full $K$-ary depth divisibility at depth $d = 0$ (`main.tex`, Section 4.1, `L685–687`, `arXiv:1510.00958`)**: The text states $K \mid C_d$ for all $d$, which literally includes the root depth $d = 0$. Every rooted tree has $C_0 = 1$, which is not divisible by $K$ when $K \ge 2$ (witnessed by `Papers.arxiv_1510_00958.depth_full_divisibility_at_zero_counterexample`). The sharp condition requires $C_0 = 1$, $C_{d+1} \le K C_d$, and $K \mid C_{d+1}$ for all $d \ge 0$, which is proved exact in `mem_fullDepthRealizable_iff` and decided in polynomial time in `FullDepthRealizable_mem_P`.

2. **Height pseudocode omitting the strand monotonicity check (`main.tex`, Section 4.2, `L730–738`, `arXiv:1510.00958`)**: While the surrounding prose explicitly constructs maximal strands (requiring $C_{i+1} \le C_i$ for every $0 \le i < h_{\max}$), the pseudocode block itself evaluates only the `places` inequalities (`places := places + K * count[i] - count[i - 1]`). Checking `places ≥ 0` without strand monotonicity accepts the sequence $H = [2, 1, 1, 0]$ for $K = 2$, even though no binary tree realizes $H$ (witnessed by `Papers.arxiv_1510_00958.height_pseudocode_without_strands_counterexample`). Combining strand monotonicity with the `places` inequalities yields the exact characterization proved in `mem_heightRealizable_iff` and decided in `HeightRealizable_mem_P`.

3. **Height pseudocode loop lower bound `i = 0` (`main.tex`, Section 4.2, `L733–737` and `L751–752`, `arXiv:1510.00958`)**: Running the loop down to `i = 0` (interpreting out-of-bounds `count[-1]` as `0`) adds $K \cdot \mathrm{count}[0] > 0$ child slots for height-$0$ leaves, whereas leaves have no children. Consequently, for any full $K$-ary tree (such as the 3-node full binary tree with $H = [1, 0, 0]$), `places` ends strictly positive rather than `0` (witnessed by `Papers.arxiv_1510_00958.height_pseudocode_zero_step_counterexample`). Stopping the loop at `i = 1` (checking `places ≥ 0` through `i = 1`, and `places = 0` after `i = 1` for full $K$-ary trees) is proved exact in `mem_heightRealizable_iff` and `mem_fullHeightRealizable_iff`, and decided in `HeightRealizable_mem_P` and `FullHeightRealizable_mem_P`.
