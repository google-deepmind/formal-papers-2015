# The Complexity of Parity Graph Homomorphism: An Initial Investigation

> This formalization is of the published version of the paper (DOI `10.4086/toc.2015.v011a002`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of John Faben and Mark Jerrum,
*The Complexity of Parity Graph Homomorphism: An Initial Investigation* (Theory of Computing,
2015, `doi:10.4086/toc.2015.v011a002`), proving every theorem, lemma, corollary, and example of
the paper under standard Lean axioms.

## Source & Attribution

- **Title**: *The Complexity of Parity Graph Homomorphism: An Initial Investigation*
- **Author(s)**: John Faben and Mark Jerrum
- **Copyright**: Copyright © John Faben and Mark Jerrum (retained under CC BY 3.0).
- **Source**: `toc-v011a002`; DOI: https://doi.org/10.4086/toc.2015.v011a002; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjectures**: The general dichotomy conjecture (`FabenJerrumConjecture`, Sections 1, 3,
  5, 6) is stated as a plain `Prop` definition without being assumed as an axiom.

## Module Overview

All declarations live in `namespace Papers.toc_v011a002` and are re-exported by
`Papers/toc-v011a002.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `LoopedGraph`, `Hom`, `Iso`, `Aut`, `IsInvolution`, `fixedSubgraph`, `ReducesStep`, `ReducesStar`, `IsReducedForm`, `RootedLoopedGraph`, `rootGlue`, `SharpModP`, `SharpHColoring`, `SharpModHColoring`, `ParityHColoring`, `SharpIndSet`, `ParityIndSet`, List 5.1 graphs, `FabenJerrumConjecture` |
| `ParityIndSet.lean` | `#IndSet ∈ #P`, `⊕IndSet ∈ ⊕P`, parity-preserving reduction `⊕SAT ≤_m^p ⊕IndSet`, `⊕P`-completeness of `⊕IndSet` |
| `ReductionSystem.lean` | Examples 1.2–1.3, `#H-Colouring ∈ #P`, `#_k H-Colouring ∈ #_k P`, `⊕H-Colouring ∈ ⊕P`, `#_k SAT` completeness, `#_2 P`/`⊕P` bridge, Lemma 3.3, Theorem 3.4, `K_5` mod-6 counterexample, Lemma 3.10, Theorem 3.7 |
| `Pinning.lean` | Lemmas 4.5–4.6, Definitions 4.8–4.13, Lemmas 4.11 and 4.14–4.17 (`implementable_orbitIndicator`) |
| `PinningReduction.lean` | Theorem 4.7 (1-vertex orbit pinning) and Corollary 4.18 (2-vertex orbit pinning) |
| `TrivialGraphs.lean` | Lemma 5.1, Corollary 5.2, complete looped and complete bipartite involution reductions |
| `TreeStructure.lean` | Closure of trees under involutions, Lemma 5.3, Lemma 5.4 |
| `WalkParityAndStretch.lean` | Lemma 5.5 (parity of walks across odd-degree vertices) and Lemma 5.8 (stretching gadget) |
| `TreeDichotomy.lean` | Theorem 5.6, Theorem 3.8 (tree dichotomy), and 7-vertex asymmetric tree witness `spiderTree7` |
| `DisconnectedTargets.lean` | Transitivity of `≤_tt^p` and Theorem 6.1 (connected component reduction for involution-free targets) |
| `ForestDichotomy.lean` | Section 6 forest dichotomy (`⊕P` and `#_2 P` views) and `disconnectedWitness` |

## Theorem Correspondence

| Paper Item | Lean Declaration (`Papers.toc_v011a002.*`) |
| :--- | :--- |
| Definition 1.1 (`H`-colouring, `hom(G, H)`) | `LoopedGraph.Hom`, `LoopedGraph.homCount`, `SharpHColoring`, `ParityHColoring` |
| Example 1.2 (`H_IS`, independent sets) | `indSetTarget`, `homCount_indSetTarget_eq_card_isIndepSet` |
| Example 1.3 (`K_q`, `q`-colourings) | `homCount_completeSimple_eq_card_coloring` |
| Definitions 2.1–2.3 (`#_k P`, `#_k P`-completeness) | `SharpModP`, `SharpModPHard`, `SharpModPComplete`, `SharpModSAT_complete`, `mem_SharpModP_two_iff` |
| Definitions 3.1–3.2 (`Aut(H)`, involutions, `H^σ`) | `LoopedGraph.Aut`, `LoopedGraph.IsInvolution`, `LoopedGraph.fixedSubgraph` |
| Lemma 3.3 & Theorem 3.4 (`hom(G, H) ≡ hom(G, H^σ) mod p`) | `homCount_modeq_fixedSubgraph_of_orderOf`, `homCount_modeq_of_reducesStar` |
| Remark after Theorem 3.4 (`K_5`, composite `k = 6`) | `composite_modulus_six_counterexample` |
| Definition 3.5 (`→_k`, `→_k^*`, reduced form) | `LoopedGraph.ReducesStep`, `LoopedGraph.ReducesStar`, `LoopedGraph.IsReducedForm`, `LoopedGraph.IsInvolutionFree` |
| Theorem 3.7 (existence & uniqueness of `→_p^*` reduced form) | `exists_reducedForm`, `unique_reducedForm` |
| Theorem 3.8 (complete dichotomy for finite trees) | `tree_parityHColoring_dichotomy`, `tree_sharpModHColoring_dichotomy`, `tree_parityHColoring_dichotomy_exists` |
| Lemma 3.10 (mod-`p` Lovász vector determines reduced `H`) | `iso_iff_sameModPLovaszVector`, `iso_of_homCount_modeq_le_max_card` |
| Definitions 4.1–4.3 (rooted graphs, homomorphisms, `Aut*`) | `RootedLoopedGraph`, `RootedHom`, `RootedIso`, `RootedAut`, `rootedHomCount`, `rootedInjCount` |
| Lemma 4.5 (rooted mod-`p` Lovász vector determines rooted `H`) | `rootedIso_iff_sameRootedModPLovaszVector` |
| Lemma 4.6 (distinguishing gadget for distinct `Aut(H)`-orbits) | `exists_distinguishing_gadget` |
| Theorem 4.7 (1-vertex orbit pinning reduction) | `parityPinnedHColoring_polyTimeTruthTableReducible`, `parityPinnedHColoring_polyTimeTuringReducible` |
| Definitions 4.8–4.13 (`v_H(Γ)`, `Γ · Q`, `Implementable`) | `gadgetVec`, `rootGlue`, `gadgetSumVec`, `Implementable` |
| Lemma 4.11 (`v_H(Γ · Q) = v_H(Γ) * v_H(Q)`) | `gadgetVec_rootGlue` |
| Lemma 4.14 (closure of `Implementable` under `+` and `*`) | `Implementable.add`, `Implementable.mul` |
| Lemma 4.15 (all-ones vector & orbit separation) | `implementable_one`, `exists_implementable_separating` |
| Lemma 4.16 (generating indicator vectors over `GF(2)`) | `mem_subring_closure_single_of_separating` |
| Lemma 4.17 (implementability of `Aut(H)`-orbit indicators) | `implementable_orbitIndicator` |
| Corollary 4.18 (2-vertex orbit pinning reduction) | `parityDoublePinnedHColoring_polyTimeTruthTableReducible`, `parityDoublePinnedHColoring_polyTimeTuringReducible` |
| List 5.1 & Lemma 5.1 (4 trivial involution-free graphs) | `IsTrivialInvolutionFree`, `trivialInvolutionFree_sharpHColoring_polyTime`, `trivialInvolutionFree_parityHColoring_mem_P` |
| Corollary 5.2 (tractability via reduction to List 5.1) | `parityHColoring_mem_P_of_reducesStar_trivial` |
| Remark after Corollary 5.2 (`K_n^∘` and `K_{a,b}`) | `reducesStar_completeLoopedGraph`, `reducesStar_completeBipartiteLoopedGraph` |
| Section 5.1 tree closure under involutions | `isLoopless_acyclic_preconnected_of_reducesStar_tree` |
| Lemma 5.3 (two degree-2 vertices adjacent to leaves) | `exists_two_deg_two_adj_leaf` |
| Lemma 5.4 (involution-free trees have trivial `Aut`) | `aut_eq_one_of_involutionFree_tree` |
| Lemma 5.5 (parity of walks across odd-degree vertices) | `even_card_neighbors_odd_walks` |
| Section 5.2 (`⊕IndSet` is `⊕P`-complete) | `ParityIndSet_parityPComplete`, `ParityIndSet_parityPTuringComplete` |
| Lemma 5.8 (stretching reduction preserves count mod 2) | `stretchPinGraph_homCount_mod_two`, `computableInPolyTime_stretchPinGraph` |
| Theorem 5.6 (`⊕H-Colouring` is `⊕P`-complete for nontrivial involution-free trees) | `involutionFree_tree_parityHColoring_complete`, `involutionFree_tree_sharpModHColoring_complete` |
| Theorem 6.1 (reduction from a connected component of an involution-free target) | `connectedComponent_polyTimeTruthTableReducible`, `connectedComponent_polyTimeTuringReducible`, `parityHColoring_hard_of_connectedComponent` |
| Section 6 (complete dichotomy for finite forests) | `forest_parityHColoring_dichotomy`, `forest_sharpModHColoring_dichotomy`, `forest_parityHColoring_dichotomy_exists` |
| General Dichotomy Conjecture (Sections 1, 3, 5, 6) | `FabenJerrumConjecture` |

## Formalization Notes

- **Encoding and complexity classes**: Input graphs use the canonical upstream encoding
  `Cslib.Complexity.Graph` (`encGraph`) from `CslibFrontier`, with `toLoopedGraph` preserving
  self-loops for looped targets. Complexity classes `P`, `SharpP`, `ParityP`, and reductions
  (`PolyTimeReducible`, `PolyTimeTruthTableReducible`, `PolyTimeTuringReducible`,
  `CountingTuringReducible`) come directly from `CslibFrontier`. Both the language view
  (`ParityPTuringComplete`) and the function view (`SharpModPComplete 2`) are proved for the main
  hardness and dichotomy theorems.
- **Non-degenerate joint-hypothesis witnesses**: `spiderTree7` (the smallest nontrivial asymmetric
  tree, on `7` vertices) and `disconnectedWitness` (the disjoint union of `spiderTree7` and a
  single looped vertex) provide unconditional concrete instantiations demonstrating that the
  hypotheses of Theorems 3.8, 5.6, and 6.1 are jointly satisfiable on non-degenerate targets.
- **Verification**: Verified with zero `sorry`, zero warnings (`--wfail`), clean `module-system`
  encapsulation, clean `runLinter`, and standard Lean axioms only.
