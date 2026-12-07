# Conservativity of Embeddings in the `λΠ` Calculus Modulo Rewriting

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ali Assaf's *"Conservativity of embeddings in the lambda Pi
calculus modulo rewriting (long version)"* (`arXiv:1504.05038`), proving that Cousineau and
Dowek's embedding of any functional Pure Type System `λS` into the `λΠ` calculus modulo rewriting
`λΠ/S` is both complete and conservative, without requiring normalization of `λS`.

## Source & Attribution

- **Title**: *Conservativity of embeddings in the lambda Pi calculus modulo rewriting (long version)*
- **Author(s)**: Ali Assaf
- **Copyright**: \Copyright{Ali Assaf}
- **Source**: https://arxiv.org/abs/1504.05038 (`arXiv:1504.05038v2`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Dependencies

- `Cslib.Foundations.Relation.Defs` (`Relation.Confluent`, `Relation.Diamond`,
  `Relation.ChurchRosser`) and `Cslib.Foundations.Relation.Confluence`
  (`Relation.Diamond.to_confluent`, `Relation.confluent_iff_churchRosser`) for confluence and the
  Church–Rosser property via Takahashi parallel reduction in both `λS` and `λΠ/S`.
- `Mathlib.Logic.Relation` for reflexive-transitive and equivalence closures.

## Formalization Notes

- **Section 3 metatheory for arbitrary `(Σ, R)` (`main.tex:542-557`, `arXiv:1504.05038`)**:
  Section 3 recalls Product compatibility (`main.tex:544-547`), Subject reduction
  (`main.tex:549-552`), and Uniqueness of types (`main.tex:554-557`) for an arbitrary well-typed
  rewrite system `(Σ, R)` under the sole hypothesis that `⟶_{βR}` is confluent, omitting the
  syntactic side conditions from Blanqui (2005) (such as prohibiting root rewrites of products or
  sorts and requiring rewrite rules to preserve typing). Under confluence and well-typedness alone,
  all three general statements admit a counterexample: the empty signature `emptySig` together with
  the single well-typed, confluent rule `piEraseRule` (`[X : Type, Y : Type] (Π _ : X. Y) ⇝ X`).
  We formally verify the signature well-formedness (`emptySig_wf`), rule well-typedness
  (`piEraseRule_wellTyped`), confluence (`piEraseRules_confluent`), and explicit counterexamples:
  - `Papers.arxiv_1504_05038.lpimod_product_compatibility_counterexample`
  - `Papers.arxiv_1504_05038.lpimod_subject_reduction_counterexample`
  - `Papers.arxiv_1504_05038.lpimod_uniqueness_of_types_counterexample`

  We prove the sharp repaired Section 3 theorems in `LPiMod/MetaTheory.lean` under the exact
  hypotheses `NoPiRootRed R`, `NoSortRootRed R`, and `RulesPreserveTyping Sig R`
  (`lpimod_product_compatibility`, `lpimod_uniqueness_of_types`, `lpimod_subject_reduction`), and
  then verify all three hypotheses unconditionally for Cousineau–Dowek's system `(Σ_S, R_S)` in
  `Embedding/System.lean` (`embRules_noPiRootRed`, `embRules_noSortRootRed`,
  `embRules_preserveTyping`), yielding unconditional `lpis_product_compatibility`,
  `lpis_uniqueness_of_types`, and `lpis_subject_reduction`. All results of Sections 4 and 5
  (Completeness, `Kind`-redex elimination, minimal completion, Tait reducibility, and the main
  Conservativity Theorem) hold unconditionally as stated in the paper.

## Module Structure

| Module | Contents |
| --- | --- |
| `PTS/Syntax.lean` | `PTSSpec`, `IsFunctional`, `IsFull`, `IsTopSort`, `IsCompletion`, de Bruijn `PTSTerm`, `PTSBetaStep`, `pts_beta_confluent`, `pts_product_compatibility` |
| `PTS/Typing.lean` | `PTSWF`, `PTSHasType`, PTS metatheory (`pts_correctness_of_types`, `pts_top_sort_types`, `pts_subject_reduction`, `pts_uniqueness_of_types`), PTS examples (`stlcSpec`, `sysFSpec`, `lpiSpec`, `cocSpec`, `holSpec`, `uMinusSpec`, polymorphic identity) |
| `LPiMod/Syntax.lean` | `LPiSort`, `LPiTerm`, `LPiSig`, `RewriteRule`, `LPiStepBetaR`, `LPiModWF`, `LPiModHasType`, `LPiSigWF`, `WellTypedRule` |
| `LPiMod/MetaTheory.lean` | `lpimod_correctness_of_types`, `lpimod_top_sort_types`, sharp repaired `lpimod_product_compatibility`, `lpimod_uniqueness_of_types`, `lpimod_subject_reduction` |
| `LPiMod/Examples.lean` | Section 3 counterexamples (`piEraseRule` and the three counterexample theorems) and self-application example (`selfAppExample_typed`) |
| `Embedding/System.lean` | `EmbConst`, `embSig`, `embSortRule`, `embPiRule`, `embRules`, `embSig_wf`, `embRules_wellTyped`, `lpis_confluent`, unconditional `λΠ/S` metatheory |
| `Embedding/Completeness.lean` | `transTerm`, `transType`, `transCtx`, `eps_transTerm_red_transType`, `embedding_completeness` (`thm:completeness`), `λΠ/HOL` and `λΠ/C` examples |
| `Conservativity/KindRedex.lean` | `AtKindLevel`, `AtTypeLevel`, `NoKindRedex`, `IsLPiMinus`, `kind_redex_elimination` (`lem:kind-redex-elimination`), `IsObjectCtx`, `IsInvTerm`, `IsInvType`, `λΠ⁻/S` classification, `I₁`/`I₂` example |
| `Conservativity/MinimalCompletion.lean` | `MinimalSort`, `minimalCompletion` (`def:minimal-completion`), `holStar_polyId_typed`, `invTerm`, `invType`, `invCtx`, `invTerm_transTerm`, `invTerm_subst0`, `invTerm_red`, `invTerm_conv`, `inverse_completion_{wf,term,type}` (`lem:inverse-completion`) |
| `Conservativity/Reducibility.lean` | `tauHeight` (`def:height`), `tauHeight_subst0`, `Reducible` (`def:reducibility`), `reducible_term_equiv`, `reducible_type_equiv`, `completion_reducible` (`lem:completion-reducible`), `completion_conservativity` (`cor:completion-conservativity`), `conservativity` (`thm:conservativity`), non-vacuity witnesses |

## Paper-to-Lean Coverage Map

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_1504_05038.*`) |
| --- | --- |
| §1–2 Running PTS examples (`λ→`, `λ2`, `λP`, `λC`, `λHOL`, `λU⁻`, `I`) (`main.tex:157-199`, `337-360`) | `stlcSpec`, `sysFSpec`, `lpiSpec`, `cocSpec`, `holSpec`, `uMinusSpec`, `polyId_typed_coc`, `polyId_untypable_stlc`, `polyId_typed_uMinus`, `polyId_untypable_hol` |
| §2 PTS specification, syntax & typing (`fig:typing-rules-pts`, `main.tex:246-336`) | `PTSSpec`, `PTSTerm`, `PTSWF`, `PTSHasType`, `PTSIsGammaTerm`, `PTSIsGammaType` |
| §2 PTS Correctness of types (`main.tex:363-367`) | `pts_correctness_of_types` |
| §2 PTS Top-sort types (`thm:pts-top-sort-types`, `main.tex:378-382`) | `pts_top_sort_types` |
| §2 PTS Confluence & Product compatibility (`main.tex:386-393`) | `pts_beta_confluent`, `pts_beta_churchRosser`, `pts_product_compatibility` |
| §2 PTS Subject reduction (`main.tex:395-398`) | `pts_subject_reduction` |
| §2 PTS Uniqueness of types (`main.tex:401-404`) | `pts_uniqueness_of_types` |
| §3 `λΠ` modulo rewriting syntax, rules & typing (`fig:typing-rules-lpimod`, `main.tex:420-503`) | `LPiSort`, `LPiTerm`, `LPiSig`, `RewriteRule`, `LPiStepBetaR`, `LPiModWF`, `LPiModHasType`, `LPiSigWF`, `WellTypedRule` |
| §3 Self-application example `δ = λ x : f c. x c x` (`main.tex:505-525`) | `selfAppExample_typed` |
| §3 `λΠ/(Σ, R)` Correctness of types & Top-sort types (`main.tex:532-541`) | `lpimod_correctness_of_types`, `lpimod_top_sort_types` |
| §3 `λΠ/(Σ, R)` Product compatibility, Subject reduction & Uniqueness of types (`main.tex:544-557`, repaired; see Formalization Notes) | `lpimod_product_compatibility`, `lpimod_subject_reduction`, `lpimod_uniqueness_of_types` (+ 3 counterexamples in `LPiMod/Examples.lean`) |
| §4 Embedding system `λΠ/S` (`Σ_S`, `R_S`) (`main.tex:573-599`) | `EmbConst`, `embSig`, `embSortRule`, `embPiRule`, `embRules`, `embSig_wf`, `embRules_wellTyped`, `lpis_confluent`, `lpis_product_compatibility`, `lpis_uniqueness_of_types`, `lpis_subject_reduction` |
| §4 Forward translations `|M|_Γ`, `‖A‖_Γ`, `‖Γ‖` & `ε_s |A|_Γ ⟶* ‖A‖_Γ` (`main.tex:603-642`) | `transTerm`, `transType`, `transCtx`, `eps_transTerm_red_transType` |
| §4 Completeness (`thm:completeness`, `main.tex:666-669`) | `embedding_completeness`, `transCtx_wf`, `transType_hasType` |
| §4–5 `λΠ/HOL` & `λΠ/C` examples (`main.tex:187-194`, `643-663`, `690-702`) | `holPolyIdEmb_typed`, `holPolyIdEmb_app_nat`, `coc_polyId_selfApp_emb` |
| §5.1 `Kind`-level redexes & `λΠ⁻/S` (`main.tex:733-737`) | `AtKindLevel`, `AtTypeLevel`, `NoKindRedex`, `IsLPiMinus` |
| §5.1 `Kind`-level redex elimination (`lem:kind-redex-elimination`, `main.tex:738-741`) | `kind_redex_elimination` |
| §5.1 `I₁ ∈ λΠ⁻/HOL`, `I₂ ∉ λΠ⁻/HOL`, `I₂ ⟶_β |I|` (`main.tex:752-766`) | `holI1_in_lpiMinus`, `holI2_not_in_lpiMinus` |
| §5.2 Completion & Minimal completion `S*` (`def:completion`, `def:minimal-completion`, `main.tex:782-816`) | `PTSSpec.IsCompletion`, `MinimalSort`, `minimalCompletion`, `minimalCompletion_isCompletion`, `minimalCompletion_isFunctional`, `minimalCompletion_tau_topSort`, `pts_typing_to_completion` |
| §5.2 Polymorphic identity in `λHOL*` (`main.tex:817-826`) | `holStar_polyId_typed` |
| §5.2 Inverse translations `φ`, `ψ` (`def:inverse-translation`, `main.tex:829-850`) | `invTerm`, `invType` |
| §5.2 Left-inverse property (`lem:inverse-translation`, `main.tex:854-861`) | `invTerm_transTerm`, `invType_transType`, `invCtx_transCtx_conv` |
| §5.2 Inverse substitution (`lem:inverse-substitution`, `main.tex:876-882`) | `invTerm_subst`, `invType_subst`, `invTerm_subst0`, `invType_subst0` |
| §5.2 Inverse reduction (`lem:inverse-reduction`, `main.tex:897-903`) | `invTerm_red`, `invType_red`, `invTerm_redStar`, `invType_redStar` |
| §5.2 Inverse equivalence (`lem:inverse-equivalence`, `main.tex:925-931`) | `invTerm_conv`, `invType_conv` |
| §5.2 Object context & `ψ(Γ)` (`def:abstraction-context`, `main.tex:937-941`) | `IsObjectCtx`, `IsLPiMinusObjCtx`, `invCtx` |
| §5.2 & Appendix Inverse completion (`lem:inverse-completion`, `main.tex:942-951`, `1152-1274`) | `inverse_completion_wf`, `inverse_completion_term`, `inverse_completion_type`, `inverse_completion_from_trans` |
| §5.3 Tait reducibility & `τ`-height (`def:reducibility`, `def:height`, `main.tex:969-1004`) | `tauHeight`, `tauHeight_subst0`, `Reducible`, `reducible_base_iff`, `reducible_pi_tau_iff`, `reducible_pi_tau_app` |
| §5.3 Equivalence invariance (`lem:reducibility-term-equiv`, `lem:reducibility-type-equiv`, `main.tex:1006-1045`) | `reducible_term_equiv`, `reducible_type_equiv` |
| §5.3 & Appendix Completion reducibility (`lem:completion-reducible`, `main.tex:1049-1058`, `1275-1369`) | `ReducibleSubst`, `completion_reducible` |
| §5.3 Completion conservativity (`cor:completion-conservativity`, `main.tex:1062-1066`) | `completion_conservativity` |
| §5.3 **Conservativity** (`thm:conservativity`, `main.tex:1074-1077`) | `conservativity` (witnessed on `λΠ/HOL` and `λΠ/C` by `conservativity_witness_hol_nat`, `conservativity_witness_coc`) |

## Verification

Build and check the entire package with:

```bash
lake build
lake exe module-system Papers.arxiv_1504_05038
lake exe axioms --module Papers.arxiv_1504_05038
lake exe runLinter --no-build
```
