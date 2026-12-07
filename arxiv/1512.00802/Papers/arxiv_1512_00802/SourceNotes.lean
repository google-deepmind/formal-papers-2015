module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, "The steady states of
   coupled dynamical systems compose according to matrix arithmetic", arXiv:1512.00802 (v2),
   https://arxiv.org/abs/1512.00802. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1512_00802.ContinuousSystems
public import Papers.arxiv_1512_00802.ExtendedExample
public import Papers.arxiv_1512_00802.MeasurableSteadyStates

import Mathlib.Analysis.Real.Cardinality

/-!
# Verified Source Discrepancies and Counterexamples (`arXiv:1512.00802v2`)

Formalizes standard-Lean-axioms counterexamples, refutations, and standing-hypothesis non-vacuity
witnesses for verified discrepancies in `DS--Invariant.tex` (`arXiv:1512.00802v2`):

1. **Note 1 (Corollary 4.32, `L2270-2279`)**: `Stst : MS ⟶ Mat` fails on an
   uncountable output fiber (`cor_stst_compositional_MS_uncountable_counterexample`).
2. **Note 2 (`L658-666`, `1775-1779`, `1876-1891`)**: Without `SFinite`, `Measure.count` on
   `ℝ` breaks Fubini symmetry and product uniqueness (`count_real_not_sfinite`,
   `non_sfinite_prod_measure_asymmetry`, `non_sfinite_prod_measure_non_uniqueness`).
3. **Note 3 (Example 2.29, `L1258-1259`)**: Counts `(1, 0; 4, 0)` refute the
   transposed prose at `L1259` (`ex_series_DS_matrix_counts_not_transposed`).
4. **Note 4 (Example 4.46, `L2511`)**: `G.steadyStateSet 0 1 = ∅`, refuting the prose
   omitting `s = b` (`stlin_example_N_omits_readout`).
5. **Note 5 (Section 4.5, `L2698`, `2735`, `2749`)**: `333333`, `z` vs `x`, and
   `'a111223p'` (`extended_example_*`).
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory MeasureTheory

/-! ### 1. Note 1: Uncountable Output-Fiber Counterexample (Corollary 4.32) -/

/-- Source box `X = (∅, ⟨ℝ⟩)` in `Box CSMeasCat.{0}` for Corollary 4.32. -/
@[expose] def uncountableFiberBoxX : Box CSMeasCat.{0} :=
  ⟨TypedFinSet.empty CSMeasCat.{0}, TypedFinSet.ofSingle (CSMeasCat.of ℝ)⟩

/-- Closed target box `Y = □` in `Box CSMeasCat.{0}`. -/
@[expose] def uncountableFiberBoxY : Box CSMeasCat.{0} := Box.closed CSMeasCat.{0}

/-- Wiring diagram `φ : uncountableFiberBoxX ⟶ uncountableFiberBoxY` hiding the `ℝ` output. -/
@[expose] def uncountableFiberPhi : uncountableFiberBoxX ⟶ uncountableFiberBoxY :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)

/-- Measurable system on `uncountableFiberBoxX` with `State := ℝ`, Lebesgue `volume`,
identity readout into the `ℝ` port, and trivial update `(a, s) ↦ s`. -/
@[expose] noncomputable def uncountableFiberMS : MeasurableSystem uncountableFiberBoxX where
  State := ℝ
  measure := (volume : Measure ℝ)
  readout s := (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm s
  measurable_readout := (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm.measurable
  update p := p.2
  measurable_update := measurable_snd

private lemma uncountableFiberMS_measure_eq (s : Set ℝ) :
    uncountableFiberMS.measure s = (volume : Measure ℝ) s := rfl

private lemma csMeasSingleReal_symm_inj {x y : ℝ}
    (h : (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm (x : (CSMeasCat.of ℝ).carrier) =
      (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm (y : (CSMeasCat.of ℝ).carrier)) : x = y := by
  have h1 := congrArg (csMeasSingleEquiv (CSMeasCat.of ℝ)) h
  exact ((csMeasSingleEquiv (CSMeasCat.of ℝ)).apply_symm_apply _).symm.trans
    (h1.trans ((csMeasSingleEquiv (CSMeasCat.of ℝ)).apply_symm_apply _))

/-- Note 1 (Corollary 4.32, `DS--Invariant.tex:2270-2279`):
on `uncountableFiberBoxX = (∅, ⟨ℝ⟩) ⟶ □` with `F = uncountableFiberMS`, wiring yields entry
`volume Set.univ = ⊤`, whereas matrix wiring sums `volume {k} = 0` over all `k : ℝ` to give `0`. -/
theorem cor_stst_compositional_MS_uncountable_counterexample :
    (∀ (i : csMeasBoxIn uncountableFiberBoxY) (j : csMeasBoxOut uncountableFiberBoxY),
      (uncountableFiberMS.wire uncountableFiberPhi).steadyStatePortMatrix (i, j) = ⊤ ∧
      (uncountableFiberMS.steadyStatePortMatrix.wire
        (WiringDiagram.map csMeasCarrier uncountableFiberPhi)) (i, j) = 0) ∧
    (uncountableFiberMS.wire uncountableFiberPhi).steadyStatePortMatrix ≠
      uncountableFiberMS.steadyStatePortMatrix.wire
        (WiringDiagram.map csMeasCarrier uncountableFiberPhi) := by
  have hentry :
      ∀ (i : csMeasBoxIn uncountableFiberBoxY) (j : csMeasBoxOut uncountableFiberBoxY),
        (uncountableFiberMS.wire uncountableFiberPhi).steadyStatePortMatrix (i, j) = ⊤ ∧
        (uncountableFiberMS.steadyStatePortMatrix.wire
          (WiringDiagram.map csMeasCarrier uncountableFiberPhi)) (i, j) = 0 := by
    intro i j
    constructor
    · rw [MeasurableSystem.steadyStatePortMatrix_apply, MeasurableSystem.steadyStateMeasure_def,
        MeasurableSystem.wire_measure]
      have hset : (uncountableFiberMS.wire uncountableFiberPhi).steadyStateSet i j = Set.univ := by
        ext s; simp only [MeasurableSystem.mem_steadyStateSet, Set.mem_univ, iff_true]
        exact ⟨funext fun e ↦ Empty.elim e, rfl⟩
      exact (congrArg uncountableFiberMS.measure hset).trans Real.volume_univ
    · rw [PortMatrix.wire_apply, CompleteCommSemiring.sSum_ennreal]
      have hterm : ∀ k : {k : (uncountableFiberBoxX.map csMeasCarrier).outVal //
          voutp (WiringDiagram.map csMeasCarrier uncountableFiberPhi) k = j},
          uncountableFiberMS.steadyStatePortMatrix
            (vinp (WiringDiagram.map csMeasCarrier uncountableFiberPhi) (i, k.1), k.1) = 0 := by
        intro ⟨k, _⟩
        rw [MeasurableSystem.steadyStatePortMatrix_apply, MeasurableSystem.steadyStateMeasure_def]
        let k₀ : ℝ := csMeasSingleEquiv (CSMeasCat.of ℝ) k
        have hset : uncountableFiberMS.steadyStateSet
            (vinp (WiringDiagram.map csMeasCarrier uncountableFiberPhi) (i, k)) k =
            ({k₀} : Set uncountableFiberMS.State) := by
          ext s; rw [MeasurableSystem.mem_steadyStateSet]
          change uncountableFiberMS.readout s = k ∧ _ ↔ s = k₀
          constructor
          · rintro ⟨hr, _⟩
            have hr' : (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm (s : (CSMeasCat.of ℝ).carrier) =
                (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm k₀ :=
              hr.trans ((csMeasSingleEquiv (CSMeasCat.of ℝ)).symm_apply_apply k).symm
            exact csMeasSingleReal_symm_inj hr'
          · rintro rfl; exact ⟨(csMeasSingleEquiv (CSMeasCat.of ℝ)).symm_apply_apply k, rfl⟩
        exact (congrArg uncountableFiberMS.measure hset).trans Real.volume_singleton
      simp_rw [hterm]; exact tsum_zero
  refine ⟨hentry, fun h ↦ ?_⟩
  have h0 := congrArg (fun M ↦ M (csMeasEmptyEquiv.symm PUnit.unit,
    csMeasEmptyEquiv.symm PUnit.unit)) h
  obtain ⟨hL, hR⟩ := hentry (csMeasEmptyEquiv.symm PUnit.unit) (csMeasEmptyEquiv.symm PUnit.unit)
  rw [hL, hR] at h0; exact ENNReal.top_ne_zero h0

/-- Standing-hypothesis non-vacuity witness showing `uncountableFiberBoxX`,
`uncountableFiberBoxY`, `uncountableFiberPhi`, and `uncountableFiberMS` satisfy every hypothesis
of `MeasurableSystem` (including `CountablySeparated` and `SFinite`). -/
theorem nonvacuity_cor_stst_compositional_MS :
    MeasurableSpace.CountablySeparated uncountableFiberMS.State ∧
    SFinite uncountableFiberMS.measure ∧
    Nontrivial uncountableFiberMS.State ∧
    (∃ s₁ s₂ : ℝ, uncountableFiberMS.readout s₁ ≠ uncountableFiberMS.readout s₂) ∧
    (0 < (uncountableFiberMS.measure (Set.Icc (0 : ℝ) 1 : Set ℝ)) ∧
      (uncountableFiberMS.measure (Set.Icc (0 : ℝ) 1 : Set ℝ)) < ⊤) := by
  refine ⟨uncountableFiberMS.countablySeparated, uncountableFiberMS.sFinite,
    inferInstanceAs (Nontrivial ℝ), ⟨0, 1, fun h ↦ zero_ne_one (csMeasSingleReal_symm_inj h)⟩,
    ?_, ?_⟩
  · rw [uncountableFiberMS_measure_eq, Real.volume_Icc]; norm_num
  · rw [uncountableFiberMS_measure_eq, Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-! ### 2. Note 2: Non-`SFinite` Product Measure Asymmetry (`L658, 1777, 1889`) -/

/-- Counting measure on `ℝ` is not `SFinite`, showing that countably-separated measure spaces
(Definition 2.11) include spaces outside Mathlib's `SFinite` product-measure domain. -/
theorem count_real_not_sfinite : ¬ SFinite (Measure.count : Measure ℝ) := by
  intro _
  have hcount : Set.Countable {x : ℝ | 0 < (Measure.count : Measure ℝ) {x}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun x ↦ measurableSet_singleton x)
      (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne)
  rw [show {x : ℝ | 0 < (Measure.count : Measure ℝ) {x}} = Set.univ from by ext x; simp] at hcount
  exact Cardinal.not_countable_real hcount

/-- Note 2 (`DS--Invariant.tex:658-666`, `1775-1779`, `1876-1891`):
without an `SFinite` restriction, `Measure.count` on `ℝ` violates Tonelli/Fubini
iterated-integral symmetry on `Set.diagonal ℝ` (`0 ≠ ⊤`). -/
theorem non_sfinite_prod_measure_asymmetry :
    ¬ SFinite (Measure.count : Measure ℝ) ∧
    (Measure.count.prod (volume : Measure ℝ)) (Set.diagonal ℝ) = 0 ∧
    (∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' Set.diagonal ℝ) ∂Measure.count) = 0 ∧
    (∫⁻ x : ℝ, Measure.count (Prod.mk x ⁻¹' Set.diagonal ℝ) ∂(volume : Measure ℝ)) = ⊤ ∧
    (∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' Set.diagonal ℝ) ∂Measure.count) ≠
      (∫⁻ x : ℝ, Measure.count (Prod.mk x ⁻¹' Set.diagonal ℝ) ∂(volume : Measure ℝ)) := by
  have hns : ¬ SFinite (Measure.count : Measure ℝ) := count_real_not_sfinite
  have hdiag_meas : MeasurableSet (Set.diagonal ℝ) :=
    measurableSet_diagonal_of_countablySeparated ℝ
  have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' Set.diagonal ℝ = ({x} : Set ℝ) := fun x ↦ by
    ext y; simp [Set.mem_diagonal_iff, eq_comm]
  have hint1 :
      (∫⁻ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' Set.diagonal ℝ) ∂Measure.count) = 0 := by
    simp_rw [hpre, Real.volume_singleton]; exact lintegral_zero
  have hprod1 : (Measure.count.prod (volume : Measure ℝ)) (Set.diagonal ℝ) = 0 :=
    (Measure.prod_apply hdiag_meas).trans hint1
  have hint2 :
      (∫⁻ x : ℝ, Measure.count (Prod.mk x ⁻¹' Set.diagonal ℝ) ∂(volume : Measure ℝ)) = ⊤ := by
    simp_rw [hpre, Measure.count_singleton]; rw [lintegral_one, Real.volume_univ]
  exact ⟨hns, hprod1, hint1, hint2, by rw [hint1, hint2]; exact ENNReal.zero_ne_top⟩

/-- Two genuine measures on `ℝ × ℝ` that agree with `volume A * Measure.count B` on all
measurable rectangles `A ×ˢ B` yet disagree on `Set.diagonal ℝ` (`0` vs `⊤`). -/
theorem non_sfinite_prod_measure_non_uniqueness :
    let ρ₁ : Measure (ℝ × ℝ) := Measure.map Prod.swap (Measure.count.prod (volume : Measure ℝ))
    let ρ₂ : Measure (ℝ × ℝ) := ρ₁ + Measure.map (fun x : ℝ ↦ (x, x)) (volume : Measure ℝ)
    (∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ρ₁ (A ×ˢ B) = (volume : Measure ℝ) A * Measure.count B ∧
      ρ₂ (A ×ˢ B) = (volume : Measure ℝ) A * Measure.count B) ∧
    ρ₁ (Set.diagonal ℝ) = 0 ∧ ρ₂ (Set.diagonal ℝ) = ⊤ ∧ ρ₁ ≠ ρ₂ := by
  intro ρ₁ ρ₂
  have hdiag_m : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  have hdiag_meas : MeasurableSet (Set.diagonal ℝ) :=
    measurableSet_diagonal_of_countablySeparated ℝ
  have hrect : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      ρ₁ (A ×ˢ B) = (volume : Measure ℝ) A * Measure.count B ∧
      ρ₂ (A ×ˢ B) = (volume : Measure ℝ) A * Measure.count B := by
    intro A B hA hB
    have hρ₁ : ρ₁ (A ×ˢ B) = (volume : Measure ℝ) A * Measure.count B := by
      dsimp only [ρ₁]; rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
        Measure.prod_prod, mul_comm]
    refine ⟨hρ₁, ?_⟩; dsimp only [ρ₂]
    have hpre : (fun x : ℝ ↦ (x, x)) ⁻¹' (A ×ˢ B) = A ∩ B := by ext x; simp
    rw [FunLike.coe_add, Pi.add_apply, hρ₁, Measure.map_apply hdiag_m (hA.prod hB), hpre]
    by_cases hBc : B.Countable
    · rw [(hBc.mono Set.inter_subset_right).measure_zero, add_zero]
    · rw [Measure.count_apply_infinite (fun hfin ↦ hBc hfin.countable)]
      by_cases hA0 : (volume : Measure ℝ) A = 0
      · rw [hA0, zero_mul, measure_mono_null Set.inter_subset_left hA0, add_zero]
      · rw [ENNReal.mul_top hA0, top_add]
  have hρ₁d : ρ₁ (Set.diagonal ℝ) = 0 := by
    dsimp only [ρ₁]
    have hswap : Prod.swap ⁻¹' Set.diagonal ℝ = Set.diagonal ℝ := by ext ⟨x, y⟩; simp [eq_comm]
    rw [Measure.map_apply measurable_swap hdiag_meas, hswap]
    exact non_sfinite_prod_measure_asymmetry.2.1
  have hρ₂d : ρ₂ (Set.diagonal ℝ) = ⊤ := by
    dsimp only [ρ₂]
    have hpre : (fun x : ℝ ↦ (x, x)) ⁻¹' Set.diagonal ℝ = Set.univ := by ext x; simp
    rw [FunLike.coe_add, Pi.add_apply, hρ₁d, zero_add, Measure.map_apply hdiag_m hdiag_meas,
      hpre, Real.volume_univ]
  refine ⟨hrect, hρ₁d, hρ₂d, fun h ↦ ?_⟩
  have h' := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ (Set.diagonal ℝ)) h
  rw [hρ₁d, hρ₂d] at h'; exact ENNReal.zero_ne_top h'

/-! ### 3. Note 3: Transposed Prose in Example 2.29 (`DS--Invariant.tex:1258-1259`) -/

/-- State space `{1, 2, 3, 4}` of the first discrete system in Example 2.5. -/
inductive SeriesNoteState1 : Type | s1 | s2 | s3 | s4 deriving DecidableEq, Repr
/-- Output alphabet `{Red, Green, Blue}` of the first discrete system. -/
inductive SeriesNoteColor : Type | red | green | blue deriving DecidableEq, Repr
/-- State space `{p, q, r}` of the second discrete system in Eq. (9). -/
inductive SeriesNoteState2 : Type | p | q | r deriving DecidableEq, Repr
/-- Output alphabet `{Up, Down}` of the second discrete system. -/
inductive SeriesNoteUpDown : Type | up | down deriving DecidableEq, Repr

/-- Readout function of `F₁` (Example 2.5, `DS--Invariant.tex:445-456`). -/
@[expose] def seriesNoteReadout1 : SeriesNoteState1 → SeriesNoteColor
  | .s1 => .blue | .s2 => .red | .s3 => .green | .s4 => .blue
/-- Update function of `F₁` (Example 2.5, `DS--Invariant.tex:445-456`). -/
@[expose] def seriesNoteUpdate1 : Bool × SeriesNoteState1 → SeriesNoteState1
  | (true, .s1) => .s2 | (false, .s1) => .s1 | (true, .s2) => .s2 | (false, .s2) => .s3
  | (true, .s3) => .s4 | (false, .s3) => .s4 | (true, .s4) => .s1 | (false, .s4) => .s4
/-- Readout function of `F₂` (Eq. (9), `DS--Invariant.tex:1151-1164`). -/
@[expose] def seriesNoteReadout2 : SeriesNoteState2 → SeriesNoteUpDown
  | .p => .up | .q => .down | .r => .up
/-- Update function of `F₂` (Eq. (9), `DS--Invariant.tex:1151-1164`). -/
@[expose] def seriesNoteUpdate2 : SeriesNoteColor × SeriesNoteState2 → SeriesNoteState2
  | (.red, .p) => .p | (.blue, .p) => .p | (.green, .p) => .q
  | (.red, .q) => .p | (.blue, .q) => .r | (.green, .q) => .q
  | (.red, .r) => .q | (.blue, .r) => .r | (.green, .r) => .p

/-- First system `F₁` in Example 2.29. -/
@[expose] def seriesNoteSys1 : DiscreteSystem (Box.ofSingle Bool SeriesNoteColor) :=
  DiscreteSystem.ofSingle SeriesNoteState1 seriesNoteReadout1 seriesNoteUpdate1
/-- Second system `F₂` in Example 2.29. -/
@[expose] def seriesNoteSys2 :
    DiscreteSystem (Box.ofSingle SeriesNoteColor SeriesNoteUpDown) :=
  DiscreteSystem.ofSingle SeriesNoteState2 seriesNoteReadout2 seriesNoteUpdate2
/-- Serial composite `F₁ ≫ F₂` along `serialBoxWD` (`DS--Invariant.tex:1132-1261`). -/
@[expose] def seriesNoteComposite : DiscreteSystem (Box.ofSingle Bool SeriesNoteUpDown) :=
  (seriesNoteSys1.par seriesNoteSys2).wire
    (serialBoxWD (TypedFinSet.ofSingle Bool) (TypedFinSet.ofSingle SeriesNoteColor)
      (TypedFinSet.ofSingle SeriesNoteUpDown))

private lemma seriesNoteComposite_steadyStateSet_eq (a : Bool) (c : SeriesNoteUpDown)
    (t : Set (SeriesNoteState1 × SeriesNoteState2))
    (h : ∀ (q₁ : SeriesNoteState1) (q₂ : SeriesNoteState2),
      (∃ m : SeriesNoteColor,
        (seriesNoteReadout1 q₁ = m ∧ seriesNoteUpdate1 (a, q₁) = q₁) ∧
        (seriesNoteReadout2 q₂ = c ∧ seriesNoteUpdate2 (m, q₂) = q₂)) ↔ (q₁, q₂) ∈ t) :
    (seriesNoteComposite.steadyStateSet ((typeProdSingleEquiv Bool).symm a)
      ((typeProdSingleEquiv SeriesNoteUpDown).symm c) :
        Set (SeriesNoteState1 × SeriesNoteState2)) = t := by
  ext ⟨q₁, q₂⟩
  refine (mem_steadyStateSet_wire_serialBoxWD seriesNoteSys1 seriesNoteSys2
    ((typeProdSingleEquiv Bool).symm a) ((typeProdSingleEquiv SeriesNoteUpDown).symm c)
    q₁ q₂).trans (Iff.trans ?_ (h q₁ q₂))
  have h₁ : ∀ m, q₁ ∈ seriesNoteSys1.steadyStateSet ((typeProdSingleEquiv Bool).symm a) m ↔
      seriesNoteReadout1 q₁ = typeProdSingleEquiv SeriesNoteColor m ∧
      seriesNoteUpdate1 (a, q₁) = q₁ := fun m ↦
    (DiscreteSystem.mem_steadyStateSet_ofSingle SeriesNoteState1 seriesNoteReadout1
      seriesNoteUpdate1 ((typeProdSingleEquiv Bool).symm a) m q₁).trans (by simp)
  have h₂ : ∀ m, q₂ ∈ seriesNoteSys2.steadyStateSet m
      ((typeProdSingleEquiv SeriesNoteUpDown).symm c) ↔ seriesNoteReadout2 q₂ = c ∧
      seriesNoteUpdate2 (typeProdSingleEquiv SeriesNoteColor m, q₂) = q₂ := fun m ↦
    (DiscreteSystem.mem_steadyStateSet_ofSingle SeriesNoteState2 seriesNoteReadout2
      seriesNoteUpdate2 m ((typeProdSingleEquiv SeriesNoteUpDown).symm c) q₂).trans (by simp)
  simp_rw [h₁, h₂]
  exact ⟨fun ⟨m, hm₁, hm₂⟩ ↦ ⟨typeProdSingleEquiv SeriesNoteColor m, hm₁, hm₂⟩,
    fun ⟨m, hm₁, hm₂⟩ ↦ ⟨(typeProdSingleEquiv SeriesNoteColor).symm m,
      by simpa using hm₁, by simpa using hm₂⟩⟩

/-- Note 3 (Example 2.29, `DS--Invariant.tex:1258-1259`):
the serial composite `seriesNoteComposite` has steady-state counts `(T, Up) = 1`,
`(T, Down) = 0`, `(F, Up) = 4`, `(F, Down) = 0`, refuting the transposed prose claim at `L1259`
that 4 steady states output `'Down'` and that input `'F'` has 0 steady states. -/
theorem ex_series_DS_matrix_counts_not_transposed :
    let valB (b : Bool) := (typeProdSingleEquiv Bool).symm b
    let valC (c : SeriesNoteUpDown) := (typeProdSingleEquiv SeriesNoteUpDown).symm c
    seriesNoteComposite.steadyStateCount (valB true) (valC .up) = 1 ∧
    seriesNoteComposite.steadyStateCount (valB true) (valC .down) = 0 ∧
    seriesNoteComposite.steadyStateCount (valB false) (valC .up) = 4 ∧
    seriesNoteComposite.steadyStateCount (valB false) (valC .down) = 0 ∧
    seriesNoteComposite.steadyStateCount (valB true) (valC .down) ≠ 4 ∧
    seriesNoteComposite.steadyStateCount (valB false) (valC .up) ≠ 0 := by
  intro valB valC
  have hex : ∀ P : SeriesNoteColor → Prop, (∃ m, P m) ↔ P .red ∨ P .blue ∨ P .green :=
    fun P ↦ ⟨fun ⟨m, hm⟩ ↦ by cases m <;> tauto,
      by rintro (h | h | h); exacts [⟨.red, h⟩, ⟨.blue, h⟩, ⟨.green, h⟩]⟩
  have hTU : (seriesNoteComposite.steadyStateSet (valB true) (valC .up) :
      Set (SeriesNoteState1 × SeriesNoteState2)) = {(.s2, .p)} := by
    refine seriesNoteComposite_steadyStateSet_eq true .up _ fun q₁ q₂ ↦ ?_
    rw [hex]; erw [Set.mem_singleton_iff, Prod.mk.injEq]
    cases q₁ <;> cases q₂ <;> simp [seriesNoteReadout1, seriesNoteUpdate1,
      seriesNoteReadout2, seriesNoteUpdate2]
  have hTD : (seriesNoteComposite.steadyStateSet (valB true) (valC .down) :
      Set (SeriesNoteState1 × SeriesNoteState2)) = ∅ := by
    refine seriesNoteComposite_steadyStateSet_eq true .down _ fun q₁ q₂ ↦ ?_
    rw [hex]; erw [Set.mem_empty_iff_false]
    cases q₁ <;> cases q₂ <;> simp [seriesNoteReadout1, seriesNoteUpdate1,
      seriesNoteReadout2, seriesNoteUpdate2]
  have hFU : (seriesNoteComposite.steadyStateSet (valB false) (valC .up) :
      Set (SeriesNoteState1 × SeriesNoteState2)) =
      {(.s1, .p), (.s1, .r), (.s4, .p), (.s4, .r)} := by
    refine seriesNoteComposite_steadyStateSet_eq false .up _ fun q₁ q₂ ↦ ?_
    rw [hex]; repeat (first | erw [Set.mem_insert_iff] | erw [Set.mem_singleton_iff] |
      erw [Prod.mk.injEq])
    cases q₁ <;> cases q₂ <;> simp [seriesNoteReadout1, seriesNoteUpdate1,
      seriesNoteReadout2, seriesNoteUpdate2]
  have hFD : (seriesNoteComposite.steadyStateSet (valB false) (valC .down) :
      Set (SeriesNoteState1 × SeriesNoteState2)) = ∅ := by
    refine seriesNoteComposite_steadyStateSet_eq false .down _ fun q₁ q₂ ↦ ?_
    rw [hex]; erw [Set.mem_empty_iff_false]
    cases q₁ <;> cases q₂ <;> simp [seriesNoteReadout1, seriesNoteUpdate1,
      seriesNoteReadout2, seriesNoteUpdate2]
  have cTU : seriesNoteComposite.steadyStateCount (valB true) (valC .up) = 1 :=
    (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hTU).trans (Set.encard_singleton _))
  have cTD : seriesNoteComposite.steadyStateCount (valB true) (valC .down) = 0 :=
    (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hTD).trans Set.encard_empty)
  have cFU : seriesNoteComposite.steadyStateCount (valB false) (valC .up) = 4 := by
    refine (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hFU).trans ?_)
    change ({(SeriesNoteState1.s1, SeriesNoteState2.p), (.s1, .r), (.s4, .p), (.s4, .r)} :
      Set (SeriesNoteState1 × SeriesNoteState2)).encard = 4
    rw [Set.encard_insert_of_notMem (by simp), Set.encard_insert_of_notMem (by simp),
      Set.encard_insert_of_notMem (by simp), Set.encard_singleton]; norm_num
  have cFD : seriesNoteComposite.steadyStateCount (valB false) (valC .down) = 0 :=
    (DiscreteSystem.steadyStateCount_eq_encard _ _ _).trans
      ((congrArg Set.encard hFD).trans Set.encard_empty)
  exact ⟨cTU, cTD, cFU, cFD, by rw [cTD]; decide, by rw [cFU]; decide⟩

/-! ### 4. Note 4: Example 4.46 Readout Omission (`DS--Invariant.tex:2511`) -/

/-- Interconnected continuous system `G` (`ẋ = -x + a`, `b = x`) on `Box.ofSingle ⟨1⟩ ⟨1⟩` from
`DS--Invariant.tex:2455, 2511`. -/
@[expose] noncomputable def stlinNoteSystem :
    ContinuousSystem (Box.ofSingle (⟨1⟩ : EucObj) ⟨1⟩) :=
  ContinuousSystem.ofSingle ⟨1⟩ id contDiff_id (fun p ↦ -p.2 + p.1)
    (contDiff_snd.neg.add contDiff_fst)

/-- Note 4 (Example 4.46, `DS--Invariant.tex:2511`): at `(a, b) = (0, 1)`, `0 ∉ stlinNoteSystem`
steady-state set at `(a, b)` and `stlinNoteSystem.steadyStateSet a b = ∅`, refuting the prose
formula `N_{a,b} = {s ∈ ℝ | -s + a = 0}` (which omits the readout condition `s = b`). -/
theorem stlin_example_N_omits_readout :
    let a : eucBoxIn (Box.ofSingle (⟨1⟩ : EucObj) ⟨1⟩) := 0
    let x1 : eucCarrier (⟨1⟩ : EucObj) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
    let b : eucBoxOut (Box.ofSingle (⟨1⟩ : EucObj) ⟨1⟩) :=
      (eucSingleOutCLE (⟨1⟩ : EucObj) ⟨1⟩).symm x1
    (0 : eucCarrier (⟨1⟩ : EucObj)) ∉
      (stlinNoteSystem.steadyStateSet a b : Set (eucCarrier (⟨1⟩ : EucObj))) ∧
    (stlinNoteSystem.steadyStateSet a b : Set (eucCarrier (⟨1⟩ : EucObj))) = ∅ ∧
    (stlinNoteSystem.steadyStateSet a b : Set (eucCarrier (⟨1⟩ : EucObj))) ≠
      {s : eucCarrier (⟨1⟩ : EucObj) | -s + eucSingleInCLE ⟨1⟩ ⟨1⟩ a = 0} := by
  intro a x1 b
  have h1 : x1 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v ↦ (EuclideanSpace.equiv (Fin 1) ℝ v) 0) h; simp [x1] at h0
  have ha0 : eucSingleInCLE (⟨1⟩ : EucObj) ⟨1⟩ a = 0 := map_zero _
  have hempty :
      (stlinNoteSystem.steadyStateSet a b : Set (eucCarrier (⟨1⟩ : EucObj))) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
    rw [ContinuousSystem.mem_steadyStateSet] at hs; obtain ⟨hr, hd⟩ := hs
    have hrs : (s : eucCarrier ⟨1⟩) = x1 := (eucSingleOutCLE (⟨1⟩ : EucObj) ⟨1⟩).symm.injective
      (hr : (eucSingleOutCLE (⟨1⟩ : EucObj) ⟨1⟩).symm (s : eucCarrier ⟨1⟩) =
        (eucSingleOutCLE (⟨1⟩ : EucObj) ⟨1⟩).symm x1)
    have hds : (s : eucCarrier ⟨1⟩) = 0 := by
      let s₀ : eucCarrier (⟨1⟩ : EucObj) := s
      have hd' : -s₀ + eucSingleInCLE (⟨1⟩ : EucObj) ⟨1⟩ a = 0 := hd
      rw [ha0, add_zero, neg_eq_zero] at hd'; exact hd'
    exact h1 (hrs.symm.trans hds)
  refine ⟨fun h ↦ by rw [hempty] at h; exact h, hempty, fun heq ↦ ?_⟩
  have h0in : (0 : eucCarrier (⟨1⟩ : EucObj)) ∈
      {s : eucCarrier (⟨1⟩ : EucObj) | -s + eucSingleInCLE ⟨1⟩ ⟨1⟩ a = 0} := by
    change -(0 : eucCarrier (⟨1⟩ : EucObj)) + eucSingleInCLE ⟨1⟩ ⟨1⟩ a = 0
    rw [ha0, neg_zero, add_zero]
  rw [← heq, hempty] at h0in; exact h0in

/-! ### 5. Note 5: Section 4.5 (`DS--Invariant.tex:2698, 2735, 2749`) -/

/-- Note 5a (`DS--Invariant.tex:2698`): `(sysX6.steadyStateSet (singleBoolVal false)
(singleBoolVal false))` is the singleton `{mkX6 .s3 .s3 .s3 .s3 .s3 .s3}` (`333333`),
correcting the seven-digit printout `{3333333}` at `L2698`. -/
theorem extended_example_sysX6_FF_six_digits :
    (sysX6.steadyStateSet (singleBoolVal false) (singleBoolVal false) : Set X6State) =
      {mkX6 .s3 .s3 .s3 .s3 .s3 .s3} ∧
    sysX6.steadyStateCount (singleBoolVal false) (singleBoolVal false) = 1 ∧
    Fintype.card X6State = 3 ^ 6 := by
  refine ⟨steadyStateSet_sysX6_FF, steadyStateCount_sysX6.2.2.2, ?_⟩
  change Fintype.card (XState × (XState × (XState × (XState × (XState × XState))))) = 3 ^ 6
  simp only [Fintype.card_prod, card_XState]; norm_num

/-- Note 5b (`DS--Invariant.tex:2749`): `'a111223p'` is not a steady state of `sysZ` for any
input-output pair `(i, j)` (one step on input `T` sends `a111223p` to `a111233p`), whereas
`a111123p` and `a111233p` are genuine `(T, T)`-steady states. -/
theorem extended_example_sysZ_a111223p_not_steadyState :
    (∀ (i : boxZ.inVal) (j : boxZ.outVal),
      mkZ .a .s1 .s1 .s1 .s2 .s2 .s3 .p ∉ (sysZ.steadyStateSet i j : Set ZState)) ∧
    sysZ.update (singleBoolVal true, mkZ .a .s1 .s1 .s1 .s2 .s2 .s3 .p) =
      mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p ∧
    mkZ .a .s1 .s1 .s1 .s1 .s2 .s3 .p ∈
      (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set ZState) ∧
    mkZ .a .s1 .s1 .s1 .s2 .s3 .s3 .p ∈
      (sysZ.steadyStateSet (singleBoolVal true) (singleBoolVal true) : Set ZState) :=
  ⟨not_mem_steadyStateSet_sysZ_a111223p, sysZ_update_a111223p,
    mem_steadyStateSet_sysZ_a111123p, mem_steadyStateSet_sysZ_a111233p⟩

/-- Note 5c (`DS--Invariant.tex:2735`): the final matrix prints `StstS(x)=` instead of
`StstS(z)=`; `sysX6` has `(T, T)`-steady-state count `1` whereas `sysZ` has count `9`. -/
theorem extended_example_sysZ_distinct_from_sysX6 :
    sysX6.steadyStateCount (singleBoolVal true) (singleBoolVal true) = 1 ∧
    sysZ.steadyStateCount (singleBoolVal true) (singleBoolVal true) = 9 ∧
    sysX6.steadyStateCount (singleBoolVal true) (singleBoolVal true) ≠
      sysZ.steadyStateCount (singleBoolVal true) (singleBoolVal true) :=
  ⟨steadyStateCount_sysX6.1, steadyStateCount_sysZ_TT,
    by rw [steadyStateCount_sysX6.1, steadyStateCount_sysZ_TT]; decide⟩

end Papers.arxiv_1512_00802
