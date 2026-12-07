# The Steady States of Coupled Dynamical Systems Compose According to Matrix Arithmetic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David I. Spivak, *"The steady states of coupled dynamical systems compose according to matrix arithmetic"*, [`arXiv:1512.00802v2`](https://arxiv.org/abs/1512.00802v2) (`math.DS` / `math.CT`, CC BY 4.0; submitted 2015-12-02, sole revision `v1`, arXiv metadata updated 2016-02-23).

All declarations live strictly in `namespace Papers.arxiv_1512_00802`, build with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and use zero external megatheorem axioms.

> **Important scope & verification note:** Every compiled definition, lemma, proposition, theorem, corollary, construction, remark, and example in `arXiv:1512.00802v2` is faithfully formalized. In **Corollary 4.32**, the unconditioned statement over arbitrary uncountable output port spaces is refuted (`Papers.arxiv_1512_00802.cor_stst_compositional_MS_uncountable_counterexample`, with standing-hypothesis non-vacuity `Papers.arxiv_1512_00802.nonvacuity_cor_stst_compositional_MS`), and the sharp repaired theorem under countable output fibers and countable-port `CSMeas` boxes (`MeasurableSystem.steadyStatePortMatrix_wire_of_countable_fiber`, `ststMSCountable`, `instIsMonoidalStstMSCountable`) is proved; all downstream results (including **Corollary 4.33**) are formalized unconditionally. See [Formalization Notes](#formalization-notes) below.

## Modules

Lean module root: `Papers.arxiv_1512_00802`

| Module | Summary |
| :--- | :--- |
| [`TypedFinSet`](Papers/arxiv_1512_00802/TypedFinSet.lean) | `C`-typed finite sets `TFS_C`, coproducts, pushforward `P.map F`, categorical & `Type`-valued dependent products (Definitions 3.1, 3.3; Lemma 3.4) |
| [`WiringDiagrams`](Papers/arxiv_1512_00802/WiringDiagrams.lean) | Symmetric monoidal category `W_C` of boxes and wiring diagrams, plus pushforward `Box.mapFunctor` (Definitions 3.6, 3.8, 3.10) |
| [`WiringDepProd`](Papers/arxiv_1512_00802/WiringDepProd.lean) | Input/output dependent-product action `vinp`, `voutp` and categorical `catVin`, `catVout` composition laws (Lemma 3.12) |
| [`DiscreteSystems`](Papers/arxiv_1512_00802/DiscreteSystems.lean) | Open discrete dynamical systems, stream processors, steady states, and lax symmetric monoidal functor `DS` (Definitions 2.1, 2.4, 4.1, 4.6, 4.11; Theorem 4.12) |
| [`MeasurableSystems`](Papers/arxiv_1512_00802/MeasurableSystems.lean) | Countably-separated measurable spaces `CSMeasCat`, Proposition 2.12, Lemma 4.30, `MeasurableSystem` with `[SFinite]`, and functor `MS` (Definitions 2.11, 2.13, 4.2, 4.13; Remark 4.7; Theorem 4.14) |
| [`LinearSystems`](Papers/arxiv_1512_00802/LinearSystems.lean) | Open linear dynamical systems on `FGModuleCat ℝ`, block matrices, wiring diagram derivatives `Φ^in`, `Φ^mid`, `Φ^out`, and functor `LS` (Definitions 2.15, 4.3, 4.8, 4.15, 4.17; Lemma 4.16; Theorem 4.18) |
| [`SetMatrices`](Papers/arxiv_1512_00802/SetMatrices.lean) | Matrices of sets `MatS`, symmetric monoidal functor `MatSFunctor`, and monoidal steady state-set transformation `StstS : DS ⟶ MatS` (Definitions 4.34, 4.36, 4.37, 4.39; Theorems 4.38, 4.40) |
| [`PortMatrices`](Papers/arxiv_1512_00802/PortMatrices.lean) | `CompleteCommSemiring` (`ENat`, `ENNReal`), `PortMatrix`, Kronecker tensor, partial trace (`TauCeti.LinearAlgebra.Matrix.Trace.Partial`), `MatFunctor`, `# : MatS ⟶ Mat`, and `Stst : DS ⟶ Mat` (Section 2.5; Definitions 4.5, 4.10, 4.21, 4.28; Theorems 4.24, 4.29) |
| [`MeasurableSteadyStates`](Papers/arxiv_1512_00802/MeasurableSteadyStates.lean) | Steady-state measure matrices, countable-fiber compositionality, and sharp countable-port `ststMSCountable : MSCountableFunctor ⟶ MatCountableFunctor` (Definition 4.31; Corollary 4.32) |
| [`ContinuousSystems`](Papers/arxiv_1512_00802/ContinuousSystems.lean) | Category `Euc` (`EuclideanSpace ℝ (Fin n)` with `C^∞` maps), `ContinuousSystem`, `CSFunctor`, and monoidal Euler `ε`-approximation `Appx_ε : CS ⟶ DS` (Section 2.4; Definition 2.17; Construction 2.19; Definitions 2.20, 4.4, 4.9, 4.19, 4.25; Theorems 4.20, 4.26) |
| [`MeasurableEmbeddings`](Papers/arxiv_1512_00802/MeasurableEmbeddings.lean) | Embedding of countable discrete systems into `MS` via `Measure.count` (Remark 2.14) and measurable Euler approximation `Appx_ε : CS ⟶ MS` via Borel sets and Lebesgue `volume` (Remark 4.27) |
| [`SliceSetMatrices`](Papers/arxiv_1512_00802/SliceSetMatrices.lean) | Generic slice set matrices `MatS_Q` and symmetric monoidal functor `MatSQFunctor` (Definition 4.43; Theorem 4.44) |
| [`LinearStabilityBase`](Papers/arxiv_1512_00802/LinearStabilityBase.lean) | Continuous steady-state transformations `ststCS : CS ⟶ Mat` (Corollary 4.33), `ststSetCS : CS ⟶ MatS` (Theorem 4.40), and `eucToLin` compatibility infrastructure |
| [`LinearStability`](Papers/arxiv_1512_00802/LinearStability.lean) | Steady-state linearization functor `StLin : CS ⟶ MatS_LS` (Definition 4.45; Theorem 4.47) and feedback stabilization example (Examples 4.42, 4.46) |
| [`ExtendedExample`](Papers/arxiv_1512_00802/ExtendedExample.lean) | Eight-box coupled Boolean network `W ⊞ X^6 ⊞ Y ⟶ Z` (5832 states) and steady-state matrix verification (Section 4.5) |
| [`Examples`](Papers/arxiv_1512_00802/Examples.lean) | All Chapters 2–4 worked examples plus unconditional non-vacuity witnesses (`nonvacuity_*`) |
| [`SourceNotes`](Papers/arxiv_1512_00802/SourceNotes.lean) | Standard-Lean-axioms counterexamples and standing-hypothesis non-vacuity witnesses for verified source discrepancies |

## Source Correspondence

Every compiled numbered item, unnumbered statement, remark, construction, and example in `arXiv:1512.00802v2` (compiled `memoir` chapter.item numbering) is mapped below:

| Source Item (`arXiv:1512.00802v2`) | Lean 4 Declaration(s) (`Papers.arxiv_1512_00802.*`) |
| :--- | :--- |
| Section 1.1, unnumbered Theorem (compositional `Stst_X`) | Instantiated by `ststDS`, `ststCS`, `ststSetDS`, `ststSetCS`, `ststMSCountable`, `stLinNatTrans` |
| Definitions 2.1, 2.4 | `DiscreteSystem`, `DiscreteSystem.ofSingle`, `DiscreteSystem.steadyStateSet`, `steadyStateCount` |
| Example 2.5 | `ExState1`, `ExColor`, `exDiscreteSys1*` (`Examples.lean`) |
| Examples 2.6–2.9 | `exSerial_discrete*`, `exParallel_discrete*`, `exSplitAfter_discrete`, `exSplitBefore_discrete`, `exFeedback_discrete` |
| Example 2.10 | `InitializedDiscreteSystem`, `exInitDiscreteSys1`, `exStream*` |
| Definition 2.11; Proposition 2.12 (1)–(5) | `CSMeasCat`, `CSMeasHom`, `countablySeparated_of_secondCountable_t2`, `countablySeparated_{prod,pi}`, `measurableSet_{singleton,diagonal,fixedPoints}_of_countablySeparated` |
| Definition 2.13; Remark 2.14 | `MeasurableSystem`, `MeasurableSystem.ofSingle`, `boxOfCountable`, `discreteTopology_countable_borel`, `DiscreteSystem.toMeasurableSystem`, `steadyStateMeasure_toMeasurableSystem`, `DiscreteSystem.toMeasurableSystemWireIso` |
| Definition 2.15; Example 2.16 | `LinearSystem`, `LinearSystem.ofSingle`, `LinearSystem.blockMatrix`, `exSerial_linear_{maps,blockMatrix}` |
| Section 2.4; Eqs. (6)–(7); Definition 2.17; Example 2.18 | `EucObj`, `EucHom`, `ParamVectorField`, `paramVectorFieldEquiv`, `ContinuousSystem`, `exSerial_continuous_*` |
| Construction 2.19; Definition 2.20; Remark 2.21 | `ContinuousSystem.eulerApprox`, `ContinuousSystem.steadyStateSet`, `steadyStateCount_le_one_of_injective`, `steadyStateCount_ofSingle_id_le_one` |
| Section 2.5; Definition 2.22; Remark 2.23; Examples 2.24–2.27 | `CompleteCommSemiring`, `PortMatrix`, `exSerial_Mat`, `exParallel_mat`, `exSplitting_mat_{after,before}`, `exTrace_mat_{partialTrace,wire}` |
| Definition 2.28; Example 2.29 | `DiscreteSystem.steadyStatePortMatrix`, `exDiscreteSys12*`, `ex_series_DS_matrix_counts_not_transposed` |
| Definition 3.1; Example 3.2; Definition 3.3; Lemma 3.4; Example 3.5 | `TypedFinSet`, `TypedFinSetHom`, `depProdFunctor`, `depProdZeroIso`, `depProdSumIso`, `TypeProd`, `exTFS*` |
| Definition 3.6; Remark 3.7; Definition 3.8; Example 3.9; Definition 3.10; Remark 3.11; Lemma 3.12 | `Box`, `WiringDiagram`, `instSymmetricCategoryBox`, `vinp`, `voutp`, `vinp_comp`, `voutp_comp`, `catVin_comp`, `catVout_comp`, `exWDBox*`, `exWDPhi`, `exWD_phi_*` |
| Definitions 4.1–4.5 | `DiscreteSystem`, `MeasurableSystem`, `LinearSystem`, `ContinuousSystem`, `PortMatrix` |
| Definition 4.6; Remark 4.7; Definitions 4.8–4.10 | `*.par`, `*.unit` in `DiscreteSystems`, `MeasurableSystems`, `LinearSystems`, `ContinuousSystems`, `PortMatrices` |
| Definition 4.11; Theorem 4.12 | `DiscreteSystem.wire`, `DSQuot`, `DSFunctor`, `instLaxMonoidalDSFunctor`, `instLaxBraidedDSFunctor` |
| Definition 4.13; Theorem 4.14 | `MeasurableSystem.wire`, `MSQuot`, `MSFunctor`, `instLaxMonoidalMSFunctor`, `instLaxBraidedMSFunctor` |
| Definition 4.15; Lemma 4.16; Definition 4.17; Theorem 4.18 | `wireDeriv{In,Mid,Out}`, `wireDeriv*_comp`, `LinearSystem.wire`, `LSQuot`, `LSFunctor`, `instLaxBraidedLSFunctor` |
| Definition 4.19; Theorem 4.20 | `ContinuousSystem.wire`, `CSQuot`, `CSFunctor`, `instLaxMonoidalCSFunctor`, `instLaxBraidedCSFunctor` |
| Definition 4.21; Examples 4.22–4.23; Theorem 4.24 | `PortMatrix.wire`, `PortMatrix.serial_works*`, `PortMatrix.trace_works*`, `PortMatrix.partialTrace_eq_partialTraceLeft`, `MatFunctor`, `instLaxBraidedMatFunctor` |
| Definition 4.25; Theorem 4.26; Remark 4.27 | `appxMap`, `appxNatTrans`, `instIsMonoidalAppxNatTrans`, `appxNatTrans_isMonoidal_and_preserves_steadyStates`, `appxMSNatTrans`, `instIsMonoidalAppxMSNatTrans` |
| Definition 4.28; Theorem 4.29 | `ststDS`, `instIsMonoidalStstDS` |
| Lemma 4.30; Definition 4.31; Corollary 4.32 (countable repair) | `measurableSet_readout_eq_and_update_fixed`, `MeasurableSystem.steadyStatePortMatrix`, `steadyStatePortMatrix_wire_of_countable_fiber`, `CountableCSMeas`, `ststMSCountable`, `instIsMonoidalStstMSCountable` |
| Corollary 4.33 | `ContinuousSystem.steadyStatePortMatrix`, `ststCS`, `appxNatTrans_comp_ststDS`, `instIsMonoidalStstCS` |
| Definition 4.34; Remark 4.35; Definitions 4.36–4.37; Theorem 4.38 | `SetMatrix`, `SetMatrix.par`, `SetMatrix.wire`, `MatSQuot`, `MatSFunctor`, `instLaxBraidedMatSFunctor` |
| Definition 4.39; Theorem 4.40; Example 4.41 | `ststSetDS`, `instIsMonoidalStstSetDS`, `cardMatS`, `instIsMonoidalCardMatS`, `ststSetDS_comp_cardMatS`, `ststSetCS`, `instIsMonoidalStstSetCS`, `ststSetCS_comp_cardMatS`, `exSeries_DS_setMatrix` |
| Example 4.42; Definition 4.43; Theorem 4.44; Definition 4.45; Example 4.46; Theorem 4.47 | `SliceSetMatrix`, `MatSQFunctor`, `instLaxBraidedMatSQFunctor`, `ContinuousSystem.linearizationAt`, `ContinuousSystem.ststLinearization`, `stLinNatTrans`, `instIsMonoidalStLinNatTrans`, `stLinMap_forget`, `sysExX`, `sysExY`, `sysExX_linearizationAt_*`, `sysExY_linearizationAt_*`, `stLinMap_sysExY_eq_wire` |
| Section 4.5 (Eq. (30) through layer analysis) | `boxW`, `boxX`, `boxY`, `boxZ`, `sysW`, `sysX`, `sysY`, `sysX6`, `sysWX6Y`, `sysZ`, `extendedWD_eq_serialWD_comp_feedbackWD`, `steadyStateSet_sysZ_*`, `steadyStateCount_sysZ_*`, `sysZ_{readout,update}_mkZ`, `mem_steadyStateSet_sysZ_*` |
| Non-vacuity witnesses for local structures/hypotheses | `nonvacuity_{discreteSystem,measurableSystem,linearSystem,continuousSystem,portMatrix,setMatrix,sliceSetMatrix}` (`Examples.lean`), `nonvacuity_cor_stst_compositional_MS` (`SourceNotes.lean`) |

## Formalization Notes

1. **Uncountable output fibers in Corollary 4.32 (`arXiv:1512.00802v2`):**
   Over arbitrary countably-separated measurable spaces (`CSMeasCat`), the unconditioned equality `Stst(MS(φ)(F)) = Mat(φ)(Stst(F))` fails when an output fiber `v_out(φ)⁻¹(j)` is uncountable because countable σ-additivity of a measure does not apply to uncountable disjoint unions (`∑_{k ∈ ℝ} μ({k}) = 0 ≠ μ(ℝ) = ∞` for Lebesgue measure on `ℝ`, and similarly `0 ≠ 1` for Lebesgue measure restricted to `[0, 1]`). This is verified under standard Lean axioms in `Papers.arxiv_1512_00802.cor_stst_compositional_MS_uncountable_counterexample` together with the standing-hypothesis non-vacuity witness `Papers.arxiv_1512_00802.nonvacuity_cor_stst_compositional_MS`. Under the sharp condition that output fibers of `φ` are countable (`MeasurableSystem.steadyStatePortMatrix_wire_of_countable_fiber`) — and globally on the subcategory `CountableCSMeas` of countable-port `CSMeasCat` boxes (`CountableCSMeas`, `ststMSCountable`, `instIsMonoidalStstMSCountable`) — the theorem holds and is proved in full (`MeasurableSteadyStates.lean`).
2. **`[SFinite]` hypothesis on measurable system measures in Definition 2.13, Remark 4.7, and Theorem 4.14 (`arXiv:1512.00802v2`):**
   Parallel composition (Remark 4.7, Theorem 4.14) requires well-defined, associative, symmetric product measures `μ₁ × μ₂`. Without σ-/s-finiteness, countably-separated spaces (Definition 2.11) admit non-s-finite measures such as counting measure on `ℝ` (`Papers.arxiv_1512_00802.count_real_not_sfinite`), for which Tonelli/Fubini iterated-integral symmetry fails on `Set.diagonal ℝ` (`Papers.arxiv_1512_00802.non_sfinite_prod_measure_asymmetry`) and product measures fail uniqueness on measurable rectangles (`Papers.arxiv_1512_00802.non_sfinite_prod_measure_non_uniqueness`). `MeasurableSystem` accordingly requires `[MeasureTheory.SFinite measure]`, which holds for all σ-finite spaces (Lebesgue, Dirac, and counting measure on countable sets).
3. **Transposed summary prose in Example 2.29 (`arXiv:1512.00802v2`):**
   The matrix multiplication in Example 2.29 gives `[[1, 0], [4, 0]]` (`(T, Up) = 1`, `(T, Down) = 0`, `(F, Up) = 4`, `(F, Down) = 0`, agreeing with the set-matrix table in Example 4.41), whereas the concluding prose sentence swaps rows and columns ("4 steady states that output 'Down' ... 0 steady states when input 'F'"). Verified in `Papers.arxiv_1512_00802.ex_series_DS_matrix_counts_not_transposed` and `exSeries_DS_setMatrix`.
4. **Omitted readout condition in Example 4.46 (`arXiv:1512.00802v2`):**
   The prose formula `N_{a,b} = {s ∈ ℝ | -s + a = 0}` omits the readout constraint `s = b` required by Definition 2.20; for `(a, b) = (0, 1)`, `0 ∉ N(0, 1)` and `N(0, 1) = ∅`, formalized in `Papers.arxiv_1512_00802.stlin_example_N_omits_readout` and `mem_steadyStateSet_sysExY`.
5. **Minor typographical discrepancies in Section 4.5 (`arXiv:1512.00802v2`):**
   (a) The `StstS(x)^6` table prints `{3333333}` (7 digits) instead of the 6-layer state `333333` (`extended_example_sysX6_FF_six_digits`); (b) the final trace table heading prints `StstS(x)=` instead of `StstS(z)=` (`extended_example_sysZ_distinct_from_sysX6`); (c) the concluding paragraph lists `'a111223p'` as a steady state of `z` on input `T`, whereas the 4th `x`-layer in state `2` outputs `F`, driving the 5th `x`-layer from `2` to `3` (`sysZ_update_a111223p`, `not_mem_steadyStateSet_sysZ_a111223p`, `extended_example_sysZ_a111223p_not_steadyState`).
6. **Isometric symmetry quotient for measurable Euler approximation in Remark 4.27 (`DS--Invariant.tex:2180-2184`, `arXiv:1512.00802v2`):**
   Remark 4.27 equips each Euclidean state space with its canonical volume-form measure (Lebesgue `volume`). Because arbitrary linear equivalences (`≃ₗ[ℝ]`, used in `CSFunctor`) rescale Lebesgue `volume` by `|det|⁻¹` (`Papers.arxiv_1512_00802.eulerApproxMS_scaling_not_measurePreserving`), `appxMSNatTrans` (`instIsMonoidalAppxMSNatTrans`) is formalized on `CSIsoFunctor` (continuous systems modulo `LinearIsometryEquiv`, which preserves the Euclidean volume form).

All remaining claims, including Corollary 4.33 and every downstream result, are formalized unconditionally without omissions.

## Source & Attribution

- **Source paper:** David I. Spivak, *"The steady states of coupled dynamical systems compose according to matrix arithmetic"*, [`arXiv:1512.00802v2`](https://arxiv.org/abs/1512.00802v2) (`https://arxiv.org/abs/1512.00802v2`; submitted 2015-12-02, sole revision `v1`, arXiv metadata record updated 2016-02-23).
- **Original copyright & license:** Original work copyright (c) 2015 the author(s), licensed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of warranties (CC BY 4.0 §5):** The original work and this adapted work are offered as-is and as-available, without representations or warranties of any kind (express, implied, statutory, or otherwise).
- **Attribution & modifications (adapted work):** This Lean 4 formalization is an AI-generated adapted work translating the definitions, theorems, examples, and proofs of `arXiv:1512.00802v2` into Lean 4.
- **Non-endorsement:** The original author has not reviewed or endorsed this formalization; no endorsement by the original author is implied.
