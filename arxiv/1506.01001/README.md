# Linear Types Can Change the Blockchain (`arXiv:1506.01001`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lucius Gregory Meredith, *"Linear Types Can Change the Blockchain"* (`arXiv:1506.01001`), built on `Cslib.Logics.LinearLogic.CLL.Basic`, `Cslib.Foundations.Relation.Termination`, and `Mathlib`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Linear Types Can Change the Blockchain*
- **Author(s)**: Lucius Gregory Meredith
- **Copyright**: Copyright © 2015 Lucius Gregory Meredith (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1506.01001 (`arXiv:1506.01001v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Structure

All declarations live inside `namespace Papers.arxiv_1506_01001` and are re-exported by `Papers/arxiv_1506_01001.lean`:

| Module | Paper Section (`main.tex`) | Summary |
| :--- | :--- | :--- |
| `BlockchainComposition.lean` | §2 (`467–692`), §3.1 (`754–858`) | CLL blockchain interpretation on `Cslib.Logic.CLL`; PoW block/chain tensor, isolation, commutation, height-2 counterexample, and disjoint-sum rewiring. |
| `Syntax.lean` | Appendix §4.1 (`860–945`) | Structured addresses `Addr α` with copy-renaming `(-)^l`/`(-)^r`, `Desc`, `PrefixFree`, `BoxSafe`, `Expr`, `Txn`, `Program`, polarity dual `e⊥`, and footprints. |
| `Semantics.lean` | Appendix §4.2 (`938–1070`) | Operational semantics `Step`, `ProgramStep`, `StepStar`, `ProgramStepStar`, frame & `BoxSafe`-invariance lemmas, genesis/burn states, and spending-from-genesis trace. |
| `Typing.lean` | Appendix §4.3 (`1071–1125`) | Type assignment `Typed` / `TypedProgram`, path-renaming invariance, exact Curry–Howard correspondence with `Cslib.Logic.CLL.Proof`, and genesis block typing. |
| `DiscrepancyWitnesses.lean` | Appendix §4.2–4.3 (`964`, `1104`, `1112`) | Semantic counterexamples for literal `[Replication]`, `[Disposal]`, and `[Read]` rules in `main.tex`. |
| `SNExpansion.lean` | Appendix §4.2–4.3 (termination) | Step inversion, disjoint-union SN preservation, fresh-variable splitting, and anti-reduction expansion lemmas for all 7 rules. |
| `Biorthogonality.lean` | Appendix §4 (termination) | Girard–Abramsky biorthogonal closure `orth`, coinductive `!`-candidates `BangGen` via `OrderHom.gfp`, and type interpretation `interp`. |
| `CompList.lean` | Appendix §4 (termination) | Component lists, permutation transport, multi-variable splitting `sn_split_var_list`, coinductive `[Copy]` list splitting, and biorthogonal peeling. |
| `SemTypedCore.lean` | Appendix §4 (termination) | `SemTyped` and semantic validity for `[Axiom]`, `[genesisCoin]`, `[Exchange]`, `[Cut]`, `[Tensor]`, `[Par]`, `[Left]`, `[Right]`. |
| `SemTypedBoxes.lean` | Appendix §4 (termination) | Semantic validity for `[With]`, `[Storage]`, `[Disposal]`, `[Contraction]`, and coinductive `[Replication]`. |
| `Termination.lean` | §1–§2 & Appendix §4 | Fundamental Theorem `Typed.semTyped`, strong normalization `well_typed_strongly_normalizing`, `Cslib.Foundations.Relation.Termination` corollaries, and end-to-end witnesses. |

## Key Formalized Results

### §2: Classical Linear Logic Blockchain Interpretation (`BlockchainComposition.lean`)
- `resourceTensor`, `lollipopLinkFormation`, `txnCutExecution`, `resourceTxnExecution`, `isolatedConcurrentTxn`: direct encoding of multi-coin resources `A^M`, lollipop link formation `A ⊸ B`, cut execution, and isolated concurrent transactions on `Cslib.Logic.CLL.Proof` (`main.tex:467–637`).
- `section2_nonvacuous`: unconditional inhabitation on concrete multi-coin obligations.

### §3.1: Proof-of-Work Blockchain Composition (`BlockchainComposition.lean`)
- `Transfer`, `Block`, `Blockchain`, `Block.tensor`, `Blockchain.tensor`, `BlockwiseIsolated`, `ChainIsolated`, and balance-checked option execution `Transfer.exec`, `Block.exec`, `Blockchain.exec` (`main.tex:754–845`).
- `chainTensor_exec_eq_compose`, `chainIsolated_exec_comm`, `chainTensor_exec_left_proj`, `chainTensor_exec_right_proj`: chain-isolated tensor execution equals sequential composition, commutes, and preserves per-chain ledger projections.
- `blockwise_isolation_not_implies_chain_isolation`: formalizes Meredith's height-2 counterexample (`main.tex:773–790`) showing blockwise isolation does not imply chain isolation and can diverge between interleaved and composed execution.
- `meredith_isolated_example_safe`: formalizes Meredith's isolated height-2 composition example (`main.tex:799–825`).
- `rewired_chains_isolated` & `rewired_counterexample_safe`: formalizes disjoint-sum address rewiring (`main.tex:827–845`) making any two chains safely composable.

### Appendix §4: Terminating Blockchain Scripting Language (`Syntax.lean`, `Semantics.lean`, `Typing.lean`, `Termination.lean`)
- **Syntax and semantics**: `Addr`, `Expr`, `Txn`, `Program`, `Expr.dual_dual`, `Step`, `ProgramStep`, `genesisProgram`, `burnProgram`, `spend_from_genesis_reduces` (`main.tex:980–1060`), and `ledger_normal_of_nodup`.
- **Curry–Howard correspondence with `Cslib.Logic.CLL`**:
  - `Typed.toCLLProof`: every pure well-typed judgment (`Typed false Γ S`) erases to a valid `Cslib.Logic.CLL.Proof` of its multiset sequent.
  - `cllProof_to_typed`: every unit-free `Cslib.Logic.CLL.Proof` extracts to a well-typed blockchain program (`TypedProgram false`).
  - `genesisProgram_typed`: Meredith's genesis block (`main.tex:918–927`) is well-typed under `TypedProgram true`.
- **Main strong normalization and termination theorems**:
  - `Typed.semTyped`: Fundamental Theorem of Logical Relations under arbitrary copy-path renamings.
  - `well_typed_strongly_normalizing`: every well-typed transaction multiset (`Typed g Γ S`) strongly normalizes (`Relation.SN Step S`) over any infinite address type `α`.
  - `well_typed_program_strongly_normalizing`, `well_typed_program_normalizable`, `well_typed_no_infinite_execution`, `well_typed_terminating`: program-level strong normalization, normalizability, absence of infinite reduction chains, and well-founded termination on `Cslib.Foundations.Relation.Termination`.
  - `genesisProgram_strongly_normalizing`: strong normalization of Meredith's genesis block.
  - `replicatedSpendProgram_typed` & `replicatedSpendProgram_reduces_and_sn`: non-degenerate witness exercising `[Replication]`, `[Contraction]` (`[Copy]`), `[Storage]` (`[Read]`), `[Disposal]` (`[Dispose]`), `[Cut]` (`[Transaction]`), and genesis currency.

## Formalization Notes

During formalization of the compiled preprint (`main.tex`, `arXiv:1506.01001`), the following transcription discrepancies relative to Abramsky's Classical Linear Logic proof expressions (Abramsky 1993, §7) were identified, witnessed unconditionally under standard Lean axioms, and repaired in `Typed` and `Step`:

1. **`[Replication]` stray unrestricted premise context (`main.tex:1112`)**: The displayed `[Replication]` rule carries an arbitrary side context `, Γ` in the premise `p = (t : A, \vec{t} : ?\vec{G}, Γ){\vec{txn}}` and silently drops `Γ` in the conclusion `(!( \vec{x} ){p} : !A, \vec{x} : ?\vec{G}){}`. Using a two-valued phase model (`evalBool`), `Papers.arxiv_1506_01001.literal_replication_unsound` proves that the literal rule derives `⊢ (!(){(x){}} : !(atom c)){}` from `[Axiom]`, even though `⊢ !(atom c)` is unprovable in `Cslib.Logic.CLL` (`Papers.arxiv_1506_01001.not_provable_bang_atom`). `Typed.replication` omits the stray `, Γ` from the premise following Abramsky's standard CLL promotion rule (Abramsky 1993, §7), restoring exact Curry–Howard soundness (`Typed.toCLLProof`) and strong normalization (`well_typed_strongly_normalizing`).
2. **`[Disposal]` extra premise `(t : A, Γ)` instead of weakening `(Γ)` (`main.tex:1104`)**: The displayed `[Disposal]` rule writes `⊢ (t : A, Γ){\vec{txn}}` as its premise rather than `⊢ (Γ){\vec{txn}}`, replacing `t : A` with `_ : ?A` instead of introducing a weakened `?A` port. Using a three-valued relevant phase model (`TriVal`, `evalTri`, `ValidTri`), `Papers.arxiv_1506_01001.literal_disposal_breaks_weakening` proves that for distinct coins `c ≠ d`, the CLL weakening sequent `⊢ ?(atom d), atom c, (atom c)⊥` is provable in `Cslib.Logic.CLL.Proof`, yet uninhabited under the literal rule (`TypedLiteralDisposal`). `Typed.disposal` uses Abramsky's standard CLL weakening premise `(Γ)` introducing `(_ : ?A, Γ)`.
3. **`[Read]` dropping internal box transactions (`main.tex:964`)**: The displayed `[Read]` reduction rule omits the box's internal transactions `\vec{t}` from the reduct (`txn(e, e'); txn(\vec{x}, \vec{e})` rather than `txn(e, e'); \vec{t}; txn(\vec{x}, \vec{e})`). `Papers.arxiv_1506_01001.literal_read_drops_internal_txns` exhibits a concrete well-typed genesis-backed replicated box where preserving `\vec{t}` (Abramsky 1993, §7) delivers the genesis coin to the reader address, whereas the literal reduct drops `txn(x, coin)` and reaches an inert normal form with no `currency coin` remaining. `Step.read` preserves `\vec{t}` following Abramsky's rule.
4. **Minor syntactic display discrepancies (`main.tex:956`, `960`, `648`, `654`, `660`, `1079–1113`)**:
   - In `[Left]` and `[Right]` (`main.tex:956, 960`), the binder list of `choose` is printed as `choose(x, \vec{x})` with an extra leading `x`, whereas the grammar and `[With]` rule (`main.tex:876, 1092`) write `choose(\vec{x})` matching the branch lists `\vec{e}`; `Step.left` and `Step.right` follow the uniform `choose(\vec{x})` binder list.
   - `[Cut]` (`main.tex:486, 531, 605`) is used throughout §2 and in the spending examples (`main.tex:980–1060`), though omitted from the summary table in §4.3 (`main.tex:1079–1113`); `Typed.cut` and `Typed.exchange` are included in `Typed` alongside the 10 displayed rules.
   - In the informal overview in §2.3 (`main.tex:648, 654, 660`), the additive rules are sketched in abbreviated form (a single premise for `&` and omitted `Γ` in the conclusions of `inl`/`inr`); the formalization uses the canonical `Cslib.Logic.CLL` rules in `BlockchainComposition.lean` and the Appendix §4.3 rules (`main.tex:1092–1099`) in `Typing.lean`.
