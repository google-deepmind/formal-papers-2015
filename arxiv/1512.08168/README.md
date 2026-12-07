# Quick Brown Fox in Formal Languages (`arXiv:1512.08168v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Kazuhiro Inaba, *"Quick Brown Fox in Formal Languages"*
(`arXiv:1512.08168v5`), proved in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero megatheorem axioms.

Every compiled definition, proposition, theorem, corollary, exact linear-time / `O(|Σ| · |g|)`
Word-RAM algorithm, and all 54 cells of Table 1 in `main.tex`
are formalized inside `namespace Papers.arxiv_1512_08168` and exported via
[Papers/arxiv_1512_08168/](Papers/arxiv_1512_08168/).

## Source & Attribution

- **Title**: *Quick Brown Fox in Formal Languages*
- **Author(s)**: Kazuhiro Inaba
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1512.08168v5 (`arXiv:1512.08168v5`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

The formalization builds directly on canonical upstream carriers and complexity/automata frameworks:

- **`Mathlib`**: `DFA`, `NFA`, `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Language`,
  `List.Sublist`, `Finset`, `Fintype`, `Primrec`, `ComputablePred`.
- **`Cslib`**: `Cslib.Automata.DA.FinAcc`, `Cslib.Automata.DA.Nerode`, `Cslib.Automata.DA.Minimal`,
  `Cslib.Computability.Complexity` (`P`, `NP`, `coNP`, `PSPACE`, `PolyTimeReducible`,
  `NPHard`, `NPComplete`, `coNPComplete`, `PSPACEComplete`).
- **`CslibFrontier`**: multi-tape Turing machine polynomial-time combinators (`ComputableInPolyTime`),
  `DirHamPathAny` NP-hardness (`DirHamPathAny_npHard`), `NAE3SAT` NP-hardness,
  `PostCorrespondenceProblem` undecidability, `PSPACE` bounded Turing machine / Savitch
  machinery, and the standard-basis Word-RAM framework (`Cslib.WordRAM`, `UniformLinearTime`,
  `UniformDecidableInTimeLogWord`, `UniformDecidableInO`, Kosaraju SCC & Kahn topological sort
  linear-time Word-RAM algorithms).

## Mapping of Paper Definitions and Results (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_1512_08168` | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`:45-50`) — Pangrams $P_\Sigma$ & perfect pangrams $E_\Sigma$ | `pangramLanguage`, `perfectPangramLanguage`, `mem_pangramLanguage_iff`, `mem_perfectPangramLanguage_iff_count` | `Defs.lean` |
| Definition 2.1 (`:73-77`) — Language acceptor class $X$ | `LanguageAcceptorClass`, `DFAInstance`, `FinDFA`, `CofinDFA`, `NFAInstance`, `CFGInstance`, `SLTInstance`, `SPTInstance` | `Defs.lean` |
| Definition 2.2 (`:87-91`) — (Perfect) Pangram problem | `HasPangram`, `HasPerfectPangram`, `DFAPangram`, `DFAPerfectPangram`, `CFGPangram`, `CFGPerfectPangram`, `SLTPangram`, `SPTPangram`, etc. | `Defs.lean` |
| Proposition 2.3 (`:99-102`) — $P_\Sigma$ regular, min DFA has $2^{\lvert\Sigma\rvert}$ states | `isRegular_pangramLanguage`, `card_nerodeQuotient_pangramLanguage`, `pangramDA_isMinimal`, `pangramLanguage_min_dfa_states`, `pangramLanguage_mathlib_dfa_states` | `StateComplexity.lean` |
| Proposition 2.4 (`:104-111`) — $E_\Sigma$ finite/regular, min DFA has $2^{\lvert\Sigma\rvert}+1$ states | `finite_perfectPangramLanguage`, `isRegular_perfectPangramLanguage`, `card_nerodeQuotient_perfectPangramLanguage`, `perfectPangramDA_isMinimal`, `perfectPangramLanguage_min_dfa_states`, `perfectPangramLanguage_mathlib_dfa_states` (empty-alphabet counterexample: `card_nerodeQuotient_perfectPangramLanguage_of_isEmpty`, `perfectPangramLanguage_min_dfa_states_empty_counterexample`) | `Defs.lean`, `StateComplexity.lean` |
| Theorem 3.1 (`:123-148`) — Perfect pangram for DFA is NP-hard | `hamPathToDFA`, `hamPathToDFA_mem_iff`, `dfaPerfectPangram_npHard` | `Hardness.lean` |
| Theorem 3.2 (`:150-166`) — Pangram for DFA is NP-hard | `lengthEqDFA`, `DFAInstance.product`, `dfaPangram_npHard` | `Hardness.lean` |
| Proposition 3.3 (`:172-175`) — (Perfect) Pangram for FinDFA is NP-hard | `finDFAPerfectPangram_npHard`, `finDFAPangram_npHard` | `Hardness.lean` |
| Proposition 3.4 (`:183-195`) — Perfect pangram for CofinDFA is NP-hard (and pangram trivial) | `cofinDFAPerfectPangram_npHard`, `cofinDFAPangram_of_pos` | `Hardness.lean` |
| Theorem 3.5 (`:200-208`) — Perfect pangram for CFG is in NP | `BinCFG`, `cfgMemBool`, `cfgMemBool_eq_true_iff`, `cfgPerfectPangram_mem_NP` | `CFGBinarize.lean`, `CFGMembership.lean` |
| Theorem 3.6 (`:239-248`) — Pangram for CFG is in NP | `CFGInstance.downwardClosure`, `downwardClosure_inter_perfectPangram_nonempty_iff`, `polyTimeReducible_cfgPangram_cfgPerfectPangram`, `cfgPangram_mem_NP` | `Defs.lean`, `CFGDownwardClosure.lean` |
| Corollary 3.7 (`:253-258`) — NP-completeness for FinDFA, CofinDFA, DFA, NFA, CFG | `finDFAPerfectPangram_npComplete`, `cofinDFAPerfectPangram_npComplete`, `dfaPerfectPangram_npComplete`, `nfaPerfectPangram_npComplete`, `cfgPerfectPangram_npComplete`, `finDFAPangram_npComplete`, `dfaPangram_npComplete`, `nfaPangram_npComplete`, `cfgPangram_npComplete` | `Hardness.lean` |
| Corollary 4.1 (`:268-282`) — $\mathcal{L}(g) \supseteq E_\Sigma$ is coNP-complete for FinDFA, CofinDFA, DFA, NFA, CFG | `finDFAPerfectPangramCover_coNPComplete`, `cofinDFAPerfectPangramCover_coNPComplete`, `dfaPerfectPangramCover_coNPComplete`, `nfaPerfectPangramCover_coNPComplete`, `cfgPerfectPangramCover_coNPComplete` | `DFAPangramCover.lean` |
| Theorem 4.2 (`:287-327`) — $\mathcal{L}(g) \supseteq P_\Sigma$: coNPc (CofinDFA, DFA), PSPACEc (NFA), undecidable (CFG) | `cofinDFAPangramCover_coNPComplete`, `dfaPangramCover_coNPComplete`, `nfaUniversality_pspaceComplete`, `nfaPangramCover_pspaceComplete`, `not_computablePred_cfgUniversality`, `not_computablePred_cfgPangramCover` | `DFAPangramCover.lean`, `NFAUnivPSPACE.lean`, `NFAHWordHardness.lean`, `NFACoverPSPACE.lean`, `CFGPCPUniv.lean`, `PangramCover.lean` |
| Proposition 5.1 (`:352-358`) — Perfect pangram for 2-SLT is NP-hard (and NP-complete) | `hamPathToSLT2`, `slt2PerfectPangram_npHard`, `slt2PerfectPangram_npComplete` | `StrictlyLocallyTestable.lean` |
| Theorem 5.2 (`:366-382`) — Pangram for 2-SLT in linear time | `slt2Pangram_iff_sccCondensation`, `slt2PangramCode_spec`, `slt2Pangram_uniformLinearTime` (exact `O(\lvert\Sigma\rvert + \lvert S\rvert + \lvert I\rvert + \lvert E\rvert)` Word RAM), `slt2Pangram_mem_P` | `SLT2Graph.lean`, `SLT2LinearTime.lean` |
| Theorem 5.3 (`:387-405`) — Pangram (and perfect pangram) for 3-SLT is NP-hard (and NP-complete) | `hamPathToSLT3`, `slt3Pangram_npHard`, `slt3Pangram_npComplete`, `slt3PerfectPangram_npHard`, `slt3PerfectPangram_npComplete` | `StrictlyLocallyTestable.lean` |
| Proposition 6.1 (`:425-445`) — (Perfect) Pangram for 2-SPT in linear time | `spt2PerfectPangram_iff_acyclic`, `spt2PangramCode_spec`, `spt2PerfectPangram_uniformLinearTime`, `spt2Pangram_uniformLinearTime` (exact `O(\lvert\Sigma\rvert + \lvert F\rvert)` Word RAM), `spt2PerfectPangram_mem_P`, `spt2Pangram_mem_P` | `SPT2LinearTime.lean` |
| Theorem 6.2 (`:450-467`) — (Perfect) Pangram for 3-SPT is NP-complete | `Betweenness`, `betweenness_npHard`, `betweenness_npComplete`, `betweennessToSPT3`, `spt3PerfectPangram_npHard`, `spt3PerfectPangram_npComplete`, `spt3Pangram_npComplete` | `StrictlyPiecewiseTestable.lean` |
| Theorem 7.1 (`:482-493`) — $\mathcal{L}(g) \subseteq P_\Sigma$ for CFG in $O(\lvert\Sigma\rvert \cdot \lvert g\rvert)$ time | `cfgAlwaysPangram_iff_dropTerminal_empty`, `cfgAlwaysPangram_mem_P`, `cfgAlwaysPangramCode_spec`, `cfgAlwaysPangram_uniformDecidableInTimeLogWord`, `cfgAlwaysPangram_uniformDecidableInO` | `AlwaysPangram.lean`, `CFGWordRAMEncoding.lean`, `CFGGenBFSBase.lean`, `CFGGenBFSWordRAM.lean`, `CFGAlwaysWordRAM.lean` |
| Corollary 7.2 (`:495-506`) — $\mathcal{L}(g) \subseteq E_\Sigma$ for CFG in $O(\lvert\Sigma\rvert \cdot \lvert g\rvert)$ time | `cfgAlwaysPerfectPangram_iff_uniqueLength`, `cfgAlwaysPerfectPangram_mem_P`, `cfgAlwaysPerfectPangramCode_spec`, `cfgAlwaysPerfectPangram_uniformDecidableInTimeLogWord`, `cfgAlwaysPerfectPangram_uniformDecidableInO` | `AlwaysPerfectPangram.lean`, `CFGReachBFSWordRAM.lean`, `CFGPerfectWordRAM.lean` |

## Complete Table 1 (`main.tex:524-555`) Coverage

All 54 cells (9 acceptor classes × 6 decision problems) are proved:

| Class | $\mathcal{L} \cap P_\Sigma \neq \emptyset$ | $\mathcal{L} \cap E_\Sigma \neq \emptyset$ | $\mathcal{L} \supseteq P_\Sigma$ | $\mathcal{L} \supseteq E_\Sigma$ | $\mathcal{L} \subseteq P_\Sigma$ | $\mathcal{L} \subseteq E_\Sigma$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **2-SLT** | **P** (`slt2Pangram_uniformLinearTime`, `slt2Pangram_mem_P`) | **NPc** (`slt2PerfectPangram_npComplete`) | **–** (`sltCoversPangrams_iff`, `sltCoversPangrams_of_all_factors`) | **–** (`sltCoversPerfectPangrams_iff`, `sltCoversPerfectPangrams_of_nodup_factors`) | **P** (`slt2AlwaysPangram_mem_P`) | **P** (`slt2AlwaysPerfectPangram_mem_P`) |
| **3-SLT** | **NPc** (`slt3Pangram_npComplete`) | **NPc** (`slt3PerfectPangram_npComplete`) | **–** (`sltCoversPangrams_iff`, `sltCoversPangrams_of_all_factors`) | **–** (`sltCoversPerfectPangrams_iff`, `sltCoversPerfectPangrams_of_nodup_factors`) | **P** (`slt3AlwaysPangram_mem_P`) | **P** (`slt3AlwaysPerfectPangram_mem_P`) |
| **2-SPT** | **P** (`spt2Pangram_uniformLinearTime`, `spt2Pangram_mem_P`) | **P** (`spt2PerfectPangram_uniformLinearTime`, `spt2PerfectPangram_mem_P`) | **–** (`sptCoversPangrams_iff_no_valid_forbidden`) | **–** (`sptCoversPerfectPangrams_iff_no_nodup_forbidden`) | **–** (`sptAlwaysPangram_iff_nil_mem`) | **–** (`sptAlwaysPerfectPangram_iff_nil_mem`) |
| **3-SPT** | **NPc** (`spt3Pangram_npComplete`) | **NPc** (`spt3PerfectPangram_npComplete`) | **–** (`sptCoversPangrams_iff_no_valid_forbidden`) | **–** (`sptCoversPerfectPangrams_iff_no_nodup_forbidden`) | **–** (`sptAlwaysPangram_iff_nil_mem`) | **–** (`sptAlwaysPerfectPangram_iff_nil_mem`) |
| **CofinDFA** | **–** (`cofinDFAPangram_of_pos`) | **NPc** (`cofinDFAPerfectPangram_npComplete`) | **coNPc** (`cofinDFAPangramCover_coNPComplete`) | **coNPc** (`cofinDFAPerfectPangramCover_coNPComplete`) | **–** (`cofinDFAAlwaysPangram_false_of_two_le`) | **–** (`cofinDFAAlwaysPerfectPangram_false_of_pos`) |
| **FinDFA** | **NPc** (`finDFAPangram_npComplete`) | **NPc** (`finDFAPerfectPangram_npComplete`) | **–** (`finDFAPangramCover_empty_of_pos`) | **coNPc** (`finDFAPerfectPangramCover_coNPComplete`) | **P** (`finDFAAlwaysPangram_mem_P`) | **P** (`finDFAAlwaysPerfectPangram_mem_P`) |
| **DFA** | **NPc** (`dfaPangram_npComplete`) | **NPc** (`dfaPerfectPangram_npComplete`) | **coNPc** (`dfaPangramCover_coNPComplete`) | **coNPc** (`dfaPerfectPangramCover_coNPComplete`) | **P** (`dfaAlwaysPangram_mem_P`) | **P** (`dfaAlwaysPerfectPangram_mem_P`) |
| **NFA** | **NPc** (`nfaPangram_npComplete`) | **NPc** (`nfaPerfectPangram_npComplete`) | **PSPACEc** (`nfaPangramCover_pspaceComplete`) | **coNPc** (`nfaPerfectPangramCover_coNPComplete`) | **P** (`nfaAlwaysPangram_mem_P`) | **P** (`nfaAlwaysPerfectPangram_mem_P`) |
| **CFG** | **NPc** (`cfgPangram_npComplete`) | **NPc** (`cfgPerfectPangram_npComplete`) | **Undec.** (`not_computablePred_cfgPangramCover`) | **coNPc** (`cfgPerfectPangramCover_coNPComplete`) | **P** / $O(\lvert\Sigma\rvert\lvert g\rvert)$ (`cfgAlwaysPangram_uniformDecidableInO`, `cfgAlwaysPangram_mem_P`) | **P** / $O(\lvert\Sigma\rvert\lvert g\rvert)$ (`cfgAlwaysPerfectPangram_uniformDecidableInO`, `cfgAlwaysPerfectPangram_mem_P`) |

## Non-Degenerate Witnesses

`Witnesses.lean` provides unconditional non-degenerate positive and negative witnesses on the
3-letter alphabet `Fin 3` (`fin3_w012_mem_perfectPangram`, `fin3_w0120_mem_pangram_not_perfect`,
`fin3_w010_not_mem_pangram`, `fin3_automata_nonvacuity`, `fin3_cfg_nonvacuity`, and
`fin3_subregular_and_betweenness_nonvacuity`), confirming joint non-vacuity across all acceptor
classes, encodings, and separations (including `CFGAlwaysPangram \ CFGAlwaysPerfectPangram`).

## Formalization Notes

- **Alphabet-nonemptiness condition in Proposition 2.4 (`main.tex:104-111`)**: Proposition 2.4
  states without explicit restriction that the minimal DFA recognizing $E_\Sigma$ has
  $2^{\lvert\Sigma\rvert} + 1$ states. For $\Sigma = \emptyset$, $E_\emptyset = \{\varepsilon\}$ has
  only $1$ Myhill–Nerode equivalence class (the dead sink state is unreachable), so the minimal
  DFA has $1 \neq 2^0 + 1 = 2$ states
  (`card_nerodeQuotient_perfectPangramLanguage_of_isEmpty`,
  `perfectPangramLanguage_min_dfa_states_empty_counterexample`). Under the intended nonemptiness
  hypothesis `[Nonempty α]` ($\lvert\Sigma\rvert \ge 1$), the exact $2^{\lvert\Sigma\rvert} + 1$
  state count holds (`card_nerodeQuotient_perfectPangramLanguage`, `perfectPangramDA_isMinimal`,
  `perfectPangramLanguage_min_dfa_states`, `perfectPangramLanguage_mathlib_dfa_states`).
- **Alphabet-size conditions on Section 3–4 remarks and Table 1 trivial cells (`main.tex:180-181`,
  `main.tex:524-555`)**:
  - `CofinDFA` pangram (`cofinDFAPangram_of_pos`), `FinDFA` pangram-cover
    (`finDFAPangramCover_empty_of_pos`), `CofinDFA` always-perfect-pangram
    (`cofinDFAAlwaysPerfectPangram_false_of_pos`), and `k-SPT` always-(perfect)-pangram
    (`sptAlwaysPangram_iff_nil_mem`, `sptAlwaysPerfectPangram_iff_nil_mem`) require
    `0 < alphaSize` ($\lvert\Sigma\rvert \ge 1$), because over $\Sigma = \emptyset$ one has
    $\emptyset^* = \{\varepsilon\} = P_\emptyset = E_\emptyset$ (witnessed by
    `cofinDFAPangram_empty_counterexample`, `finDFAPangramCover_empty_counterexample`,
    `cofinDFAAlwaysPerfectPangram_empty_counterexample`, and
    `sptAlwaysPangram_empty_counterexample`).
  - `CofinDFA` always-pangram (`cofinDFAAlwaysPangram_false_of_two_le`) requires
    `2 ≤ alphaSize` ($\lvert\Sigma\rvert \ge 2$), because over a $1$-letter alphabet the cofinite
    language $\{w \in \Sigma^* \mid \lvert w \rvert \ge 1\}$ satisfies $L \subseteq P_\Sigma$
    (`cofinDFAAlwaysPangram_singleton_counterexample`).
- **Word-RAM CSR input encodings (Theorem 5.2, `main.tex:366-382`; Proposition 6.1,
  `main.tex:425-445`; Theorem 7.1, `main.tex:482-493`; Corollary 7.2, `main.tex:495-506`)**:
  The standard-basis Word-RAM complexity certificates (`slt2Pangram_uniformLinearTime`,
  `spt2Pangram_uniformLinearTime`, `spt2PerfectPangram_uniformLinearTime`,
  `cfgAlwaysPangram_uniformDecidableInO`, `cfgAlwaysPerfectPangram_uniformDecidableInO`) take
  linear-size $O(\lvert x \rvert + \lvert \Sigma \rvert)$-word compressed-sparse-row (CSR) graph
  and grammar-incidence encodings (`encodeSLT2WordRAM`, `encodeSPT2WordRAM` including the
  length-$\le 1$ forbidden-string flag `spt2HasShortForb`, and `encodeCFGWordRAM`), while
  multi-tape Turing-machine `∈ P` membership is additionally proved directly on the un-indexed raw
  encodings `encSLT`, `encSPT`, and `encCFG` (`slt2Pangram_mem_P`, `spt2Pangram_mem_P`,
  `spt2PerfectPangram_mem_P`, `cfgAlwaysPangram_mem_P`, `cfgAlwaysPerfectPangram_mem_P`).
- **Table 1 `k-SLT` pangram-cover (`main.tex:535, 537`)**: `Witnesses.lean` formalizes both the
  exact necessary-and-sufficient characterizations (`sltCoversPangrams_iff`,
  `sltCoversPerfectPangrams_iff`) and the factor-completeness sufficient lemmas
  (`sltCoversPangrams_of_all_factors`, `sltCoversPerfectPangrams_of_nodup_factors`).
