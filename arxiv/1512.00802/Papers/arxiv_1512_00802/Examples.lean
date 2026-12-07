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

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1512_00802.ContinuousSystems
public import Papers.arxiv_1512_00802.ExtendedExample
public import Papers.arxiv_1512_00802.LinearSystems
public import Papers.arxiv_1512_00802.MeasurableSteadyStates
public import Papers.arxiv_1512_00802.SliceSetMatrices

/-!
# Worked Examples and Unconditional Non-Vacuity Witnesses

Worked examples from Chapters 2–3 (plus Chapter 4 set-matrix serial composition) of David I.
Spivak, *The steady states of coupled dynamical systems compose according to matrix arithmetic*
(`arXiv:1512.00802v2`), and unconditional non-degenerate joint-hypothesis witnesses
(`nonvacuity_*`).

## Source correspondence

- Example 2.5 (`440-489`), Example 2.6 (`491-524`),
  Example 2.7 (`526-554`), Example 2.8 (`556-601`), Example 2.9
  (`603-635`), Example 2.10 (`643-652`): `ExState1`, `ExColor`,
  `exDiscreteSys1*`, `exInitDiscreteSys1`, `exStream*`, `exSerial_discrete*`,
  `exParallel_discrete*`, `exSplit{After,Before}_discrete`, `exFeedback_discrete`.
- Example 2.16 (`737-766`), Example 2.18 (`810-844`):
  `exSerial_linear_{maps,blockMatrix}`, `exSerial_continuous_{readout,dynamics,ofSingle}`.
- Example 2.24 (`911-953`), Example 2.25 (`955-1005`),
  Example 2.26 (`1007-1071`), Example 2.27 (`1073-1111`): `exSerial_Mat`,
  `exParallel_mat`, `exSplitting_mat_{after,before}`, `exTrace_mat_{partialTrace,wire}`.
- Example 2.29 (`1132-1261`), Example 4.41 (`2380-2406`): `ExState2`,
  `ExUpDown`, `exDiscreteSys2*`, `exDiscreteSys12*`, `exSeries_DS_{prose_transpose_note,setMatrix}`.
- Example 3.2 (`1332-1389`), Example 3.5 (`1424-1430`), Example 3.9
  (`1475-1570`): `exTFSBox*`, `exTFSIsoSplit{1,2}`, `exTFSTypeProd`,
  `exTFSDepProd`, `exWDBox*`, `exWDPhi`, `exWD_phi_*`.
- Non-vacuity: `nonvacuity_{discrete,measurable,linear,continuous}System`,
  `nonvacuity_{port,set,sliceSet}Matrix`.

## Source note (Example 2.29, `DS--Invariant.tex:1259`)

The matrix product `[[1, 0, 0], [0, 2, 0]] * [[1, 0], [2, 0], [0, 1]] = [[1, 0], [4, 0]]`
(`L1252-1257`) and set product (`L2398-2403`) give `{(2, p)}` for `(T, Up)` and
`{(1, p), (1, r), (4, p), (4, r)}` for `(F, Up)` (empty for `Down`); `L1259` swaps rows/cols.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits MeasureTheory
open TypedFinSet (inlPort inrPort singlePort)
open scoped ContDiff

universe u v w

/-! ### 0. Shared Wiring Diagrams and Helpers -/

/-- Canonical dependent-product element for a single-port `Type`-set. -/
abbrev exVal {α : Type w} (x : α) : TypeProd (TypedFinSet.ofSingle α) :=
  (typeProdSingleEquiv α).symm x
lemma exVal_apply {α : Type w} (x : α) (p : (TypedFinSet.ofSingle α).ports) :
    exVal x p = x := typeProdSingleEquiv_symm_apply α x p
lemma typeProdSingleEquiv_exVal {α : Type w} (x : α) :
    typeProdSingleEquiv α (exVal x) = x := (typeProdSingleEquiv α).apply_symm_apply x
lemma exVal_typeProdSingleEquiv {α : Type w} (x : TypeProd (TypedFinSet.ofSingle α)) :
    exVal (typeProdSingleEquiv α x) = x := (typeProdSingleEquiv α).symm_apply_apply x
lemma exVal_inj {α : Type w} {x y : α} : exVal x = exVal y ↔ x = y :=
  (typeProdSingleEquiv α).symm.injective.eq_iff
private lemma cast_congr_heq {α β : Type w} {h : α = β} {a a' : α} (ha : a = a')
    {b : β} (hab : HEq a' b) : cast h a = b := by
  subst ha; exact eq_of_heq ((cast_heq h a).trans hab)
private lemma encard_pair {α : Type*} {a b : α} (hab : a ≠ b) : ({a, b} : Set α).encard = 2 := by
  rw [Set.encard_insert_of_notMem (by simp [hab]), Set.encard_singleton]; norm_num
private lemma encard_four {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set α).encard = 4 := by
  rw [Set.encard_insert_of_notMem (by simp [hab, hac, had]),
    Set.encard_insert_of_notMem (by simp [hbc, hbd]),
    Set.encard_insert_of_notMem (by simp [hcd]), Set.encard_singleton]; norm_num

/-- Serial, split-after, split-before, and feedback wiring diagrams. -/
def exSerialBoxWD {C : Type u} (A B D : TypedFinSet C) :
    (Box.mk A B).par (Box.mk B D) ⟶ Box.mk A D :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of (TypedFinSet.sumMatch inlPort (fun b ↦ inrPort (inlPort b)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (TypedFinSetHom.of inrPort (fun _ ↦ rfl))

/-- Serial single-port wiring diagram (Example 2.6). -/
abbrev exSerialSingleWD {C : Type u} (A B D : C) :
    (Box.ofSingle A B).par (Box.ofSingle B D) ⟶ Box.ofSingle A D :=
  exSerialBoxWD (TypedFinSet.ofSingle A) (TypedFinSet.ofSingle B) (TypedFinSet.ofSingle D)

/-- Split-after wiring diagram (Example 2.8). -/
def exSplitAfterWD {C : Type u} (A B : C) :
    Box.ofSingle A B ⟶ ⟨TypedFinSet.ofSingle A, (TypedFinSet.ofSingle B).sum (.ofSingle B)⟩ :=
  WiringDiagram.mkHom (TypedFinSetHom.inl (.ofSingle A) (.ofSingle B))
    (TypedFinSetHom.codiag (.ofSingle B))

/-- Split-before wiring diagram (Example 2.8). -/
def exSplitBeforeWD {C : Type u} (A B : C) :
    ⟨(TypedFinSet.ofSingle A).sum (.ofSingle A), TypedFinSet.ofSingle B⟩ ⟶ Box.ofSingle A B :=
  WiringDiagram.mkHom
    (TypedFinSetHom.codiag (.ofSingle A) ≫ TypedFinSetHom.inl (.ofSingle A) (.ofSingle B))
    (𝟙 (TypedFinSet.ofSingle B))

/-- Feedback wiring diagram (Example 2.9). -/
def exFeedbackWD {C : Type u} (K A B : C) :
    (Box.ofSingle K K).par (Box.ofSingle A B) ⟶ Box.ofSingle A B :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch (fun _ ↦ inrPort (inlPort (singlePort K)))
        (fun _ ↦ inlPort (singlePort A)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (TypedFinSetHom.of (fun _ ↦ inrPort (singlePort B)) (fun _ ↦ rfl))
private lemma vinp_exSplitAfterWD {A B : Type w} (a : TypeProd (.ofSingle A))
    (k : TypeProd (.ofSingle B)) : vinp (exSplitAfterWD A B) (a, k) = a := by
  funext p; rw [TypedFinSet.eq_singlePort A p]
  exact (vinp_apply_inlPort (exSplitAfterWD A B) a k (singlePort A) (q := singlePort A)
    (by simp [exSplitAfterWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)
private lemma voutp_exSplitAfterWD_iff {A B : Type w} (k : TypeProd (.ofSingle B))
    (j : TypeProd ((TypedFinSet.ofSingle B).sum (.ofSingle B))) :
    voutp (exSplitAfterWD A B) k = j ↔
      typeProdSingleEquiv B k = typeProdSingleEquiv B (typeProdSumEquiv _ _ j).1 ∧
      typeProdSingleEquiv B k = typeProdSingleEquiv B (typeProdSumEquiv _ _ j).2 := by
  have h1 := (voutp_apply_of_eq (exSplitAfterWD A B) k (inlPort (singlePort B))
    (q := singlePort B) (by simp [exSplitAfterWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)
  have h2 := (voutp_apply_of_eq (exSplitAfterWD A B) k (inrPort (singlePort B))
    (q := singlePort B) (by simp [exSplitAfterWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)
  have hf : (typeProdSumEquiv (.ofSingle B) (.ofSingle B) j).1 (singlePort B) =
      j (inlPort (singlePort B)) := congrFun (typeProdSumEquiv_apply_fst _ _ j) _
  have hs : (typeProdSumEquiv (.ofSingle B) (.ofSingle B) j).2 (singlePort B) =
      j (inrPort (singlePort B)) := congrFun (typeProdSumEquiv_apply_snd _ _ j) _
  refine ⟨fun hk ↦ ?_, fun ⟨hL, hR⟩ ↦ ?_⟩
  · have c1 := congrFun hk (inlPort (singlePort B)); have c2 := congrFun hk (inrPort (singlePort B))
    rw [h1] at c1; rw [h2] at c2
    exact ⟨by rw [typeProdSingleEquiv_apply, typeProdSingleEquiv_apply, hf, c1],
      by rw [typeProdSingleEquiv_apply, typeProdSingleEquiv_apply, hs, c2]⟩
  · rw [typeProdSingleEquiv_apply, typeProdSingleEquiv_apply, hf] at hL
    rw [typeProdSingleEquiv_apply, typeProdSingleEquiv_apply, hs] at hR
    funext p; exact TypedFinSet.sumCases
      (motive := fun p ↦ voutp (exSplitAfterWD A B) k p = j p)
      (fun p ↦ by rw [TypedFinSet.eq_singlePort B p]; exact h1.trans hL)
      (fun q ↦ by rw [TypedFinSet.eq_singlePort B q]; exact h2.trans hR) p
private lemma vinp_exSplitBeforeWD {A B : Type w} (a : TypeProd (.ofSingle A))
    (k : TypeProd (.ofSingle B)) :
    vinp (exSplitBeforeWD A B) (a, k) =
      (typeProdSumEquiv (.ofSingle A) (.ofSingle A)).symm (a, a) := by
  have h1 := (vinp_apply_inlPort (exSplitBeforeWD A B) a k (inlPort (singlePort A))
    (q := singlePort A) (by simp [exSplitBeforeWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)
  have h2 := (vinp_apply_inlPort (exSplitBeforeWD A B) a k (inrPort (singlePort A))
    (q := singlePort A) (by simp [exSplitBeforeWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)
  funext p; exact TypedFinSet.sumCases
    (motive := fun p ↦ vinp (exSplitBeforeWD A B) (a, k) p =
      (typeProdSumEquiv (.ofSingle A) (.ofSingle A)).symm (a, a) p)
    (fun p ↦ by rw [TypedFinSet.eq_singlePort A p, typeProdSumEquiv_symm_inlPort]; exact h1)
    (fun q ↦ by rw [TypedFinSet.eq_singlePort A q, typeProdSumEquiv_symm_inrPort]; exact h2) p
private lemma voutp_exSplitBeforeWD {A B : Type w} (k : TypeProd (.ofSingle B)) :
    voutp (exSplitBeforeWD A B) k = k := by
  funext p; rw [TypedFinSet.eq_singlePort B p]
  exact (voutp_apply_of_eq (exSplitBeforeWD A B) k (singlePort B) (q := singlePort B)
    (by simp [exSplitBeforeWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)

/-! ### 1. Chapter 2 Discrete Dynamical System Examples -/

/-- State set `{1, 2, 3, 4}` and output alphabet `{Red, Green, Blue}` for `F₁`
(Example 2.5). -/
inductive ExState1 : Type | s1 | s2 | s3 | s4 deriving DecidableEq, Repr
/-- Output colors `{Red, Green, Blue}` (Example 2.5). -/
inductive ExColor : Type | red | green | blue deriving DecidableEq, Repr
instance instFintypeExState1 : Fintype ExState1 where
  elems := {.s1, .s2, .s3, .s4}; complete x := by cases x <;> simp
instance instFintypeExColor : Fintype ExColor where
  elems := {.red, .green, .blue}; complete x := by cases x <;> simp

/-- Readout map for `exDiscreteSys1` (Example 2.5, Eq. (4)). -/
def exReadout1 : ExState1 → ExColor
  | .s1 => .blue | .s2 => .red | .s3 => .green | .s4 => .blue

/-- Update map for `exDiscreteSys1` (Example 2.5, Eq. (4)). -/
def exUpdate1 : Bool × ExState1 → ExState1
  | (true, .s1) => .s2 | (false, .s1) => .s1 | (true, .s2) => .s2 | (false, .s2) => .s3
  | (true, .s3) => .s4 | (false, .s3) => .s4 | (true, .s4) => .s1 | (false, .s4) => .s4

/-- Discrete system `F₁` (Example 2.5,
Eq. (4)). -/
@[expose] def exDiscreteSys1 : DiscreteSystem (Box.ofSingle Bool ExColor) :=
  DiscreteSystem.ofSingle ExState1 exReadout1 exUpdate1

/-- Initialized system `(F₁, s₁)` (Example 2.10). -/
@[expose] def exInitDiscreteSys1 : InitializedDiscreteSystem (Box.ofSingle Bool ExColor) :=
  InitializedDiscreteSystem.ofSingle ExState1 .s1 exReadout1 exUpdate1
private lemma mem_exSys1 (a : Bool) (b : ExColor) (s : ExState1) :
    s ∈ (exDiscreteSys1.steadyStateSet (exVal a) (exVal b) : Set ExState1) ↔
      exReadout1 s = b ∧ exUpdate1 (a, s) = s := by
  refine (DiscreteSystem.mem_steadyStateSet_ofSingle ExState1 exReadout1 exUpdate1
    (exVal a) (exVal b) s).trans ?_
  rw [typeProdSingleEquiv_exVal, typeProdSingleEquiv_exVal]
private lemma exSys1_eq_empty (a : Bool) (b : ExColor)
    (h : ∀ s : ExState1, ¬(exReadout1 s = b ∧ exUpdate1 (a, s) = s)) :
    (exDiscreteSys1.steadyStateSet (exVal a) (exVal b) : Set ExState1) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ h s ((mem_exSys1 a b s).mp hs)
private lemma exSys1_eq_singleton (a : Bool) (b : ExColor) (s₀ : ExState1)
    (h : ∀ s : ExState1, (exReadout1 s = b ∧ exUpdate1 (a, s) = s) ↔ s = s₀) :
    (exDiscreteSys1.steadyStateSet (exVal a) (exVal b) : Set ExState1) = {s₀} := by
  ext s; exact (mem_exSys1 a b s).trans ((h s).trans Set.mem_singleton_iff.symm)
private lemma exSys1_eq_pair (a : Bool) (b : ExColor) (s₁ s₂ : ExState1)
    (h : ∀ s : ExState1, (exReadout1 s = b ∧ exUpdate1 (a, s) = s) ↔ s = s₁ ∨ s = s₂) :
    (exDiscreteSys1.steadyStateSet (exVal a) (exVal b) : Set ExState1) = {s₁, s₂} := by
  ext s
  exact (mem_exSys1 a b s).trans
    ((h s).trans (Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)).symm)

/-- Steady-state sets, counts, and matrix of `exDiscreteSys1` (`[[1, 0, 0], [0, 2, 0]]`,
Example 2.5). -/
theorem exDiscreteSys1_steadyStateSets :
    (exDiscreteSys1.steadyStateSet (exVal true) (exVal .red) : Set ExState1) = {.s2} ∧
    (exDiscreteSys1.steadyStateSet (exVal true) (exVal .blue) : Set ExState1) = ∅ ∧
    (exDiscreteSys1.steadyStateSet (exVal true) (exVal .green) : Set ExState1) = ∅ ∧
    (exDiscreteSys1.steadyStateSet (exVal false) (exVal .red) : Set ExState1) = ∅ ∧
    (exDiscreteSys1.steadyStateSet (exVal false) (exVal .blue) : Set ExState1) = {.s1, .s4} ∧
    (exDiscreteSys1.steadyStateSet (exVal false) (exVal .green) : Set ExState1) = ∅ :=
  ⟨exSys1_eq_singleton _ _ _ fun s ↦ by cases s <;> decide,
   exSys1_eq_empty _ _ fun s ↦ by cases s <;> decide,
   exSys1_eq_empty _ _ fun s ↦ by cases s <;> decide,
   exSys1_eq_empty _ _ fun s ↦ by cases s <;> decide,
   exSys1_eq_pair _ _ _ _ fun s ↦ by cases s <;> decide,
   exSys1_eq_empty _ _ fun s ↦ by cases s <;> decide⟩

theorem exDiscreteSys1_steadyStateCounts :
    exDiscreteSys1.steadyStateCount (exVal true) (exVal .red) = 1 ∧
    exDiscreteSys1.steadyStateCount (exVal true) (exVal .blue) = 0 ∧
    exDiscreteSys1.steadyStateCount (exVal true) (exVal .green) = 0 ∧
    exDiscreteSys1.steadyStateCount (exVal false) (exVal .red) = 0 ∧
    exDiscreteSys1.steadyStateCount (exVal false) (exVal .blue) = 2 ∧
    exDiscreteSys1.steadyStateCount (exVal false) (exVal .green) = 0 := by
  obtain ⟨hTR, hTB, hTG, hFR, hFB, hFG⟩ := exDiscreteSys1_steadyStateSets
  simp only [DiscreteSystem.steadyStateCount_eq_encard]
  exact ⟨(congrArg (Set.encard (α := ExState1)) hTR).trans (Set.encard_singleton _),
    (congrArg (Set.encard (α := ExState1)) hTB).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState1)) hTG).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState1)) hFR).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState1)) hFB).trans
      (encard_pair (a := ExState1.s1) (b := .s4) (by decide)),
    (congrArg (Set.encard (α := ExState1)) hFG).trans Set.encard_empty⟩

/-- Row index map `Fin 2 → Bool` for `exDiscreteSys1`. -/
def exBoolOfFin2 : Fin 2 → Bool | 0 => true | 1 => false
/-- Column index map `Fin 3 → ExColor` for `exDiscreteSys1`. -/
def exColorOfFin3 : Fin 3 → ExColor | 0 => .red | 1 => .blue | 2 => .green

theorem exDiscreteSys1_steadyStateMatrix :
    Matrix.of (fun (i : Fin 2) (j : Fin 3) ↦
      exDiscreteSys1.steadyStatePortMatrix (exVal (exBoolOfFin2 i), exVal (exColorOfFin3 j))) =
      !![(1 : ENat), 0, 0; 0, 2, 0] := by
  obtain ⟨hTR, hTB, hTG, hFR, hFB, hFG⟩ := exDiscreteSys1_steadyStateCounts
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [DiscreteSystem.steadyStatePortMatrix_apply, exBoolOfFin2, exColorOfFin3,
      hTR, hTB, hTG, hFR, hFB, hFG]

/-- Sample input list `[T, T, F, T, F]` and stream-processor traces
(Example 2.10). -/
def exStreamInput : List (Box.ofSingle Bool ExColor).inVal :=
  [true, true, false, true, false].map exVal
private lemma exInitSys1_init : exInitDiscreteSys1.init = .s1 := rfl
private lemma exInitSys1_upd (a : Bool) (s : ExState1) :
    exInitDiscreteSys1.update (exVal a, s) = exUpdate1 (a, s) := by
  change exUpdate1 (typeProdSingleEquiv Bool (exVal a), s) = _
  rw [typeProdSingleEquiv_exVal]

theorem exStreamProcessor_runStates :
    exInitDiscreteSys1.runStates exStreamInput = [.s1, .s2, .s2, .s3, .s4, .s4] := by
  rw [exStreamInput, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_nil, InitializedDiscreteSystem.runStates_cons,
    DiscreteSystem.runStatesFrom_cons, DiscreteSystem.runStatesFrom_cons,
    DiscreteSystem.runStatesFrom_cons, DiscreteSystem.runStatesFrom_cons,
    DiscreteSystem.runStatesFrom_nil]
  simp only [exInitSys1_init, exInitSys1_upd, exUpdate1]

theorem exStreamProcessor_runOutputs :
    exInitDiscreteSys1.runOutputs exStreamInput =
      [.blue, .red, .red, .green, .blue, .blue].map exVal := by
  rw [InitializedDiscreteSystem.runOutputs_eq, exStreamProcessor_runStates]
  rfl

theorem exStreamProcessor_stream (inp : ℕ → (Box.ofSingle Bool ExColor).inVal)
    (h : ∀ (i : ℕ) (hi : i < exStreamInput.length), inp i = exStreamInput[i]) :
    List.ofFn (fun i : Fin 6 ↦ exInitDiscreteSys1.streamState inp i) =
      [.s1, .s2, .s2, .s3, .s4, .s4] ∧
    List.ofFn (fun i : Fin 6 ↦ exInitDiscreteSys1.streamOutput inp i) =
      [.blue, .red, .red, .green, .blue, .blue].map exVal := by
  have hlen1 : (List.ofFn fun i : Fin 6 ↦ exInitDiscreteSys1.streamState inp i).length =
      ([ExState1.s1, .s2, .s2, .s3, .s4, .s4] : List ExState1).length := by
    rw [List.length_ofFn]; rfl
  have hlen2 : (List.ofFn fun i : Fin 6 ↦ exInitDiscreteSys1.streamOutput inp i).length =
      ([ExColor.blue, .red, .red, .green, .blue, .blue].map exVal).length := by
    rw [List.length_ofFn, List.length_map]; rfl
  refine ⟨List.ext_getElem hlen1 fun i hi₁ _ ↦ ?_,
    List.ext_getElem hlen2 fun i hi₁ _ ↦ ?_⟩
  · rw [List.getElem_ofFn]
    have hi : i < (exInitDiscreteSys1.runStates exStreamInput).length := by
      rw [exStreamProcessor_runStates]
      exact lt_of_lt_of_eq hi₁ hlen1
    have hr := exInitDiscreteSys1.runStates_getElem_eq_streamState exStreamInput inp h i hi
    have heq : (exInitDiscreteSys1.runStates exStreamInput)[i] =
        ([ExState1.s1, .s2, .s2, .s3, .s4, .s4] : List ExState1)[i] :=
      List.getElem_of_eq exStreamProcessor_runStates hi
    exact hr.symm.trans heq
  · rw [List.getElem_ofFn]
    have hi : i < (exInitDiscreteSys1.runOutputs exStreamInput).length := by
      rw [exStreamProcessor_runOutputs]
      exact lt_of_lt_of_eq hi₁ hlen2
    have hr := exInitDiscreteSys1.runOutputs_getElem_eq_streamOutput exStreamInput inp h i hi
    have heq : (exInitDiscreteSys1.runOutputs exStreamInput)[i] =
        ([.blue, .red, .red, .green, .blue, .blue].map exVal)[i] :=
      List.getElem_of_eq exStreamProcessor_runOutputs hi
    exact hr.symm.trans heq

/-- Serial composition formula on `DiscreteSystem`
(Example 2.6, Eq. (5)). -/
theorem exSerial_discrete {A B D : Type w}
    (F₁ : DiscreteSystem (Box.ofSingle A B)) (F₂ : DiscreteSystem (Box.ofSingle B D))
    (a : (Box.ofSingle A D).inVal) (s₁ : F₁.State) (s₂ : F₂.State) :
    ((F₁.par F₂).wire (serialBoxWD (.ofSingle A) (.ofSingle B) (.ofSingle D))).readout
        (s₁, s₂) = F₂.readout s₂ ∧
    ((F₁.par F₂).wire (serialBoxWD (.ofSingle A) (.ofSingle B) (.ofSingle D))).update
        (a, (s₁, s₂)) =
      (F₁.update (a, s₁), F₂.update (F₁.readout s₁, s₂)) := by
  have hvin := vinp_serialBoxWD a ((F₁.par F₂).readout (s₁, s₂))
  simp only [DiscreteSystem.par_readout, Equiv.apply_symm_apply] at hvin
  refine ⟨(DiscreteSystem.wire_readout _ (F₁.par F₂) (s₁, s₂)).trans
      ((voutp_serialBoxWD ((F₁.par F₂).readout (s₁, s₂))).trans (by simp)),
    (DiscreteSystem.wire_update _ (F₁.par F₂) (a, (s₁, s₂))).trans
      (Prod.ext (congrArg (fun x ↦ F₁.update (x, s₁)) (congrArg Prod.fst hvin))
        (congrArg (fun x ↦ F₂.update (x, s₂)) (congrArg Prod.snd hvin)))⟩

theorem exSerial_discrete_ofSingle {A B D S₁ S₂ : Type w}
    (rdt₁ : S₁ → B) (upd₁ : A × S₁ → S₁) (rdt₂ : S₂ → D) (upd₂ : B × S₂ → S₂)
    (a : A) (s₁ : S₁) (s₂ : S₂) :
    let F₁ := DiscreteSystem.ofSingle S₁ rdt₁ upd₁
    let F₂ := DiscreteSystem.ofSingle S₂ rdt₂ upd₂
    let G := (F₁.par F₂).wire (serialBoxWD (.ofSingle A) (.ofSingle B) (.ofSingle D))
    typeProdSingleEquiv D (G.readout (s₁, s₂)) = rdt₂ s₂ ∧
    G.update (exVal a, (s₁, s₂)) = (upd₁ (a, s₁), upd₂ (rdt₁ s₁, s₂)) := by
  have h := exSerial_discrete (DiscreteSystem.ofSingle S₁ rdt₁ upd₁)
    (DiscreteSystem.ofSingle S₂ rdt₂ upd₂) (exVal a) s₁ s₂
  refine ⟨(congrArg (typeProdSingleEquiv D) h.1).trans (by simp), h.2.trans ?_⟩
  exact Prod.ext (by change upd₁ (typeProdSingleEquiv A (exVal a), s₁) = _; simp)
    (by change upd₂ (typeProdSingleEquiv B _, s₂) = _; simp)

/-- Parallel composition formula on `DiscreteSystem` (Example 2.7). -/
theorem exParallel_discrete {A₁ B₁ A₂ B₂ : Type w}
    (F₁ : DiscreteSystem (Box.ofSingle A₁ B₁)) (F₂ : DiscreteSystem (Box.ofSingle A₂ B₂))
    (a₁ : (Box.ofSingle A₁ B₁).inVal) (a₂ : (Box.ofSingle A₂ B₂).inVal)
    (s₁ : F₁.State) (s₂ : F₂.State) :
    (Box.ofSingle A₁ B₁).parOutEquiv (Box.ofSingle A₂ B₂) ((F₁.par F₂).readout (s₁, s₂)) =
      (F₁.readout s₁, F₂.readout s₂) ∧
    (F₁.par F₂).update (((Box.ofSingle A₁ B₁).parInEquiv (Box.ofSingle A₂ B₂)).symm (a₁, a₂),
      (s₁, s₂)) = (F₁.update (a₁, s₁), F₂.update (a₂, s₂)) :=
  ⟨by simp, Prod.ext
    (congrArg (fun x ↦ F₁.update (x, s₁))
      (congrArg Prod.fst (((Box.ofSingle A₁ B₁).parInEquiv (.ofSingle A₂ B₂)).apply_symm_apply _)))
    (congrArg (fun x ↦ F₂.update (x, s₂))
      (congrArg Prod.snd (((Box.ofSingle A₁ B₁).parInEquiv (.ofSingle A₂ B₂)).apply_symm_apply _)))⟩

theorem exParallel_discrete_ofSingle {A₁ B₁ A₂ B₂ S₁ S₂ : Type w}
    (rdt₁ : S₁ → B₁) (upd₁ : A₁ × S₁ → S₁) (rdt₂ : S₂ → B₂) (upd₂ : A₂ × S₂ → S₂)
    (a₁ : A₁) (a₂ : A₂) (s₁ : S₁) (s₂ : S₂) :
    let F₁ := DiscreteSystem.ofSingle S₁ rdt₁ upd₁
    let F₂ := DiscreteSystem.ofSingle S₂ rdt₂ upd₂
    let pOut := (Box.ofSingle A₁ B₁).parOutEquiv (.ofSingle A₂ B₂) ((F₁.par F₂).readout (s₁, s₂))
    (typeProdSingleEquiv B₁ pOut.1, typeProdSingleEquiv B₂ pOut.2) = (rdt₁ s₁, rdt₂ s₂) ∧
    (F₁.par F₂).update (((Box.ofSingle A₁ B₁).parInEquiv (.ofSingle A₂ B₂)).symm
      (exVal a₁, exVal a₂), (s₁, s₂)) = (upd₁ (a₁, s₁), upd₂ (a₂, s₂)) := by
  have h := exParallel_discrete (DiscreteSystem.ofSingle S₁ rdt₁ upd₁)
    (DiscreteSystem.ofSingle S₂ rdt₂ upd₂) (exVal a₁) (exVal a₂) s₁ s₂
  refine ⟨(congrArg (fun p ↦ (typeProdSingleEquiv B₁ p.1, typeProdSingleEquiv B₂ p.2)) h.1).trans
      (by simp), h.2.trans ?_⟩
  exact Prod.ext (by change upd₁ (typeProdSingleEquiv A₁ (exVal a₁), s₁) = _; simp)
    (by change upd₂ (typeProdSingleEquiv A₂ (exVal a₂), s₂) = _; simp)

/-- Output-splitting composition formula on `DiscreteSystem` (Example 2.8). -/
theorem exSplitAfter_discrete {A B S : Type w} (rdt : S → B) (upd : A × S → S) (a : A) (s : S) :
    let F := DiscreteSystem.ofSingle S rdt upd
    let G := F.wire (exSplitAfterWD A B)
    let out := typeProdSumEquiv (TypedFinSet.ofSingle B) (.ofSingle B) (G.readout s)
    (typeProdSingleEquiv B out.1, typeProdSingleEquiv B out.2) = (rdt s, rdt s) ∧
    G.update (exVal a, s) = upd (a, s) := by
  intro F G _
  have hv := (voutp_exSplitAfterWD_iff (A := A) (F.readout s) (G.readout s)).mp
    (DiscreteSystem.wire_readout (exSplitAfterWD A B) F s).symm
  simp only [F, DiscreteSystem.ofSingle_readout, typeProdSingleEquiv_exVal] at hv
  exact ⟨Prod.ext hv.1.symm hv.2.symm,
    (DiscreteSystem.wire_update (exSplitAfterWD A B) F (exVal a, s)).trans
      (by change F.update (vinp (exSplitAfterWD A B) (exVal a, F.readout s), s) = _
          rw [vinp_exSplitAfterWD]
          change upd (typeProdSingleEquiv A (exVal a), s) = _; simp)⟩

/-- Input-splitting composition formula on `DiscreteSystem` (Example 2.8). -/
theorem exSplitBefore_discrete {A B S : Type w}
    (rdt : S → B) (upd : (A × A) × S → S) (a : A) (s : S) :
    let F : DiscreteSystem ⟨(TypedFinSet.ofSingle A).sum (.ofSingle A), .ofSingle B⟩ :=
      { State := S, readout st := exVal (rdt st)
        update p := upd ((typeProdSingleEquiv A (typeProdSumEquiv _ _ p.1).1,
          typeProdSingleEquiv A (typeProdSumEquiv _ _ p.1).2), p.2) }
    typeProdSingleEquiv B ((F.wire (exSplitBeforeWD A B)).readout s) = rdt s ∧
    (F.wire (exSplitBeforeWD A B)).update (exVal a, s) = upd ((a, a), s) := by
  intro F
  exact ⟨by rw [DiscreteSystem.wire_readout, voutp_exSplitBeforeWD]; simp [F],
    (DiscreteSystem.wire_update (exSplitBeforeWD A B) F (exVal a, s)).trans
      (by change F.update (vinp (exSplitBeforeWD A B) (exVal a, F.readout s), s) = _
          rw [vinp_exSplitBeforeWD]; simp [F])⟩

/-- Feedback composition formula on `DiscreteSystem` (Example 2.9). -/
theorem exFeedback_discrete {K A B S : Type w}
    (rdtK : S → K) (rdtB : S → B) (upd : (K × A) × S → S) (a : A) (s : S) :
    let F : DiscreteSystem ((Box.ofSingle K K).par (Box.ofSingle A B)) :=
      { State := S
        readout st :=
          ((Box.ofSingle K K).parOutEquiv (.ofSingle A B)).symm (exVal (rdtK st), exVal (rdtB st))
        update p := upd ((typeProdSingleEquiv K ((Box.ofSingle K K).parInEquiv _ p.1).1,
          typeProdSingleEquiv A ((Box.ofSingle K K).parInEquiv _ p.1).2), p.2) }
    typeProdSingleEquiv B ((F.wire (exFeedbackWD K A B)).readout s) = rdtB s ∧
    (F.wire (exFeedbackWD K A B)).update (exVal a, s) = upd ((rdtK s, a), s) := by
  intro F
  have hK : ((Box.ofSingle K K).parInEquiv (.ofSingle A B)
      (vinp (exFeedbackWD K A B) (exVal a, F.readout s))).1 = exVal (rdtK s) := by
    funext p; rw [Box.parInEquiv_apply_fst, TypedFinSet.eq_singlePort K p]
    exact (vinp_apply_inrPort (exFeedbackWD K A B) (exVal a) (F.readout s)
      (inlPort (singlePort K)) (q := inlPort (singlePort K)) (by simp [exFeedbackWD]) rfl).trans
      (cast_congr_heq (by simp [F, Box.parOutEquiv_symm_inlPort]; rfl) HEq.rfl)
  have hA : ((Box.ofSingle K K).parInEquiv (.ofSingle A B)
      (vinp (exFeedbackWD K A B) (exVal a, F.readout s))).2 = exVal a := by
    funext q; rw [Box.parInEquiv_apply_snd, TypedFinSet.eq_singlePort A q]
    exact (vinp_apply_inlPort (exFeedbackWD K A B) (exVal a) (F.readout s)
      (inrPort (singlePort A)) (q := singlePort A) (by simp [exFeedbackWD]) rfl).trans
      (cast_congr_heq (by simp; rfl) HEq.rfl)
  constructor
  · rw [DiscreteSystem.wire_readout, typeProdSingleEquiv_apply]
    have hOut : WiringDiagram.outHom (exFeedbackWD K A B) (singlePort B) = inrPort (singlePort B) :=
      by erw [exFeedbackWD, WiringDiagram.outHom_mkHom, TypedFinSetHom.of_apply]
    exact (voutp_apply_of_eq (exFeedbackWD K A B) (F.readout s) (singlePort B)
      (q := inrPort (singlePort B)) hOut rfl).trans
      (cast_congr_heq (by simp [F, Box.parOutEquiv_symm_inrPort]; rfl) HEq.rfl)
  · exact (DiscreteSystem.wire_update (exFeedbackWD K A B) F (exVal a, s)).trans
      (by change upd ((typeProdSingleEquiv K ((Box.ofSingle K K).parInEquiv (.ofSingle A B)
            (vinp (exFeedbackWD K A B) (exVal a, F.readout s))).1,
            typeProdSingleEquiv A ((Box.ofSingle K K).parInEquiv (.ofSingle A B)
            (vinp (exFeedbackWD K A B) (exVal a, F.readout s))).2), s) = _
          rw [hK, hA, typeProdSingleEquiv_exVal, typeProdSingleEquiv_exVal])

/-! ### 2. Chapter 2 Linear and Continuous Examples -/
private lemma wireDerivIn_exSerial {A B D : TypedFinSet (FGModuleCat.{w} ℝ)}
    (a : linBoxIn ⟨A, D⟩) :
    parInLinearEquiv ⟨A, B⟩ ⟨B, D⟩ (wireDerivIn (exSerialBoxWD A B D) a) = (a, 0) := by
  ext p
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier A).surjective p
    rw [parInLinearEquiv_apply_fst]
    exact (wireDerivIn_apply_inlPort (exSerialBoxWD A B D) a (inlPort p) (q := p)
      (by simp [exSerialBoxWD]) rfl).trans (cast_congr_heq rfl HEq.rfl)
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier B).surjective p
    rw [parInLinearEquiv_apply_snd]
    exact wireDerivIn_apply_inrPort (exSerialBoxWD A B D) a (inrPort p)
      (q := inlPort p) (by simp [exSerialBoxWD])
private lemma wireDerivMid_exSerial {A B D : TypedFinSet (FGModuleCat.{w} ℝ)}
    (b : linBoxOut ⟨A, B⟩) (d : linBoxOut ⟨B, D⟩) :
    parInLinearEquiv ⟨A, B⟩ ⟨B, D⟩
      (wireDerivMid (exSerialBoxWD A B D) ((parOutLinearEquiv ⟨A, B⟩ ⟨B, D⟩).symm (b, d))) =
      (0, b) := by
  ext p
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier A).surjective p
    rw [parInLinearEquiv_apply_fst]
    exact wireDerivMid_apply_inlPort (exSerialBoxWD A B D) _ (inlPort p)
      (q := p) (by simp [exSerialBoxWD])
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier B).surjective p
    rw [parInLinearEquiv_apply_snd]
    exact (wireDerivMid_apply_inrPort (exSerialBoxWD A B D) _ (inrPort p)
      (q := inlPort p) (by simp [exSerialBoxWD]) rfl).trans
      (cast_congr_heq (parOutLinearEquiv_symm_inlPort ⟨A, B⟩ ⟨B, D⟩ b d p) HEq.rfl)
private lemma wireDerivOut_exSerial {A B D : TypedFinSet (FGModuleCat.{w} ℝ)}
    (b : linBoxOut ⟨A, B⟩) (d : linBoxOut ⟨B, D⟩) :
    wireDerivOut (exSerialBoxWD A B D) ((parOutLinearEquiv ⟨A, B⟩ ⟨B, D⟩).symm (b, d)) = d := by
  funext q; obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier D).surjective q
  refine (wireDerivOut_apply_port (exSerialBoxWD A B D) _ q).trans ?_
  have h : WiringDiagram.outHom (exSerialBoxWD A B D) q = inrPort q := by
    erw [exSerialBoxWD, WiringDiagram.outHom_mkHom, TypedFinSetHom.of_apply]
  have heq : ∀ r, r = inrPort q → HEq ((parOutLinearEquiv ⟨A, B⟩ ⟨B, D⟩).symm (b, d)
      (TypedFinSet.mapPortEquiv linCarrier (B.sum D) r))
      (d (TypedFinSet.mapPortEquiv linCarrier D q)) := by
    rintro _ rfl; exact heq_of_eq (parOutLinearEquiv_symm_inrPort ⟨A, B⟩ ⟨B, D⟩ b d q)
  exact cast_congr_heq rfl (heq _ h)

/-- Component maps and block matrix of serial composition
(Example 2.16). -/
theorem exSerial_linear_maps {A B D : TypedFinSet (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem ⟨A, B⟩) (M₂ : LinearSystem ⟨B, D⟩)
    (a : linBoxIn ⟨A, D⟩) (s₁ : M₁.State) (s₂ : M₂.State) :
    ((M₁.par M₂).wire (exSerialBoxWD A B D)).inMap a = (M₁.inMap a, (0 : M₂.State)) ∧
    ((M₁.par M₂).wire (exSerialBoxWD A B D)).midMap (s₁, s₂) =
      (M₁.midMap s₁, M₂.midMap s₂ + M₂.inMap (M₁.outMap s₁)) ∧
    ((M₁.par M₂).wire (exSerialBoxWD A B D)).outMap (s₁, s₂) = M₂.outMap s₂ := by
  refine ⟨?_, ?_, ?_⟩
  · change (M₁.inMap (parInLinearEquiv _ _ (wireDerivIn (exSerialBoxWD A B D) a)).1,
      M₂.inMap (parInLinearEquiv _ _ (wireDerivIn (exSerialBoxWD A B D) a)).2) = _
    rw [wireDerivIn_exSerial]; simp
  · change (M₁.midMap s₁, M₂.midMap s₂) +
      (M₁.inMap (parInLinearEquiv _ _ (wireDerivMid (exSerialBoxWD A B D)
        ((parOutLinearEquiv _ _).symm (M₁.outMap s₁, M₂.outMap s₂)))).1,
      M₂.inMap (parInLinearEquiv _ _ (wireDerivMid (exSerialBoxWD A B D)
        ((parOutLinearEquiv _ _).symm (M₁.outMap s₁, M₂.outMap s₂)))).2) = _
    rw [wireDerivMid_exSerial]; simp
  · change wireDerivOut (exSerialBoxWD A B D)
      ((parOutLinearEquiv _ _).symm (M₁.outMap s₁, M₂.outMap s₂)) = _
    exact wireDerivOut_exSerial _ _

theorem exSerial_linear_blockMatrix {A B D : TypedFinSet (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem ⟨A, B⟩) (M₂ : LinearSystem ⟨B, D⟩)
    {ιA ιB ιD ιS₁ ιS₂ : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Finite ιD]
    [Fintype ιS₁] [DecidableEq ιS₁] [Fintype ιS₂] [DecidableEq ιS₂]
    (bA : Module.Basis ιA ℝ (linBoxIn ⟨A, D⟩)) (bB : Module.Basis ιB ℝ (linBoxOut ⟨A, B⟩))
    (bD : Module.Basis ιD ℝ (linBoxOut ⟨B, D⟩))
    (bS₁ : Module.Basis ιS₁ ℝ M₁.State) (bS₂ : Module.Basis ιS₂ ℝ M₂.State) :
    let G := (M₁.par M₂).wire (exSerialBoxWD A B D)
    let BM := G.blockMatrix bA bD (bS₁.prod bS₂)
    BM.toBlocks₁₁ = Matrix.fromBlocks (LinearMap.toMatrix bS₁ bS₁ M₁.midMap) 0
      (LinearMap.toMatrix bB bS₂ M₂.inMap * LinearMap.toMatrix bS₁ bB M₁.outMap)
      (LinearMap.toMatrix bS₂ bS₂ M₂.midMap) ∧
    BM.toBlocks₁₂ = Matrix.of (fun (i : ιS₁ ⊕ ιS₂) (j : ιA) ↦
      Sum.elim (fun i₁ ↦ LinearMap.toMatrix bA bS₁ M₁.inMap i₁ j) (fun _ ↦ 0) i) ∧
    BM.toBlocks₂₁ = Matrix.of (fun (i : ιD) (j : ιS₁ ⊕ ιS₂) ↦
      Sum.elim (fun _ ↦ 0) (fun j₂ ↦ LinearMap.toMatrix bS₂ bD M₂.outMap i j₂) j) ∧
    BM.toBlocks₂₂ = 0 := by
  intro G BM
  have hG_in : ∀ a, G.inMap a = (M₁.inMap a, (0 : M₂.State)) :=
    fun a ↦ (exSerial_linear_maps M₁ M₂ a 0 0).1
  have hG_mid : ∀ s₁ s₂, G.midMap (s₁, s₂) =
      (M₁.midMap s₁, M₂.midMap s₂ + M₂.inMap (M₁.outMap s₁)) :=
    fun s₁ s₂ ↦ (exSerial_linear_maps M₁ M₂ 0 s₁ s₂).2.1
  have hG_out : ∀ s₁ s₂, G.outMap (s₁, s₂) = M₂.outMap s₂ :=
    fun s₁ s₂ ↦ (exSerial_linear_maps M₁ M₂ 0 s₁ s₂).2.2
  have hInl : ∀ j₁, ((bS₁.prod bS₂) (Sum.inl j₁) : G.State) =
      ((bS₁ j₁, (0 : M₂.State)) : G.State) := fun j₁ ↦ by
    rw [Module.Basis.prod_apply, Sum.elim_inl]
    rfl
  have hInr : ∀ j₂, ((bS₁.prod bS₂) (Sum.inr j₂) : G.State) =
      (((0 : M₁.State), bS₂ j₂) : G.State) := fun j₂ ↦ by
    rw [Module.Basis.prod_apply, Sum.elim_inr]
    rfl
  refine ⟨(LinearSystem.blockMatrix_toBlocks₁₁ G bA bD (bS₁.prod bS₂)).trans ?_,
    (LinearSystem.blockMatrix_toBlocks₁₂ G bA bD (bS₁.prod bS₂)).trans ?_,
    (LinearSystem.blockMatrix_toBlocks₂₁ G bA bD (bS₁.prod bS₂)).trans ?_,
    LinearSystem.blockMatrix_toBlocks₂₂ G bA bD (bS₁.prod bS₂)⟩
  · ext (i₁ | i₂) (j₁ | j₂)
    · refine (LinearMap.toMatrix_apply (bS₁.prod bS₂) (bS₁.prod bS₂) G.midMap
        (Sum.inl i₁) (Sum.inl j₁)).trans ?_
      refine (congrArg (fun v ↦ (bS₁.prod bS₂).repr v (Sum.inl i₁))
        ((congrArg G.midMap (hInl j₁)).trans (hG_mid (bS₁ j₁) 0))).trans ?_
      simp [LinearMap.toMatrix_apply]
    · refine (LinearMap.toMatrix_apply (bS₁.prod bS₂) (bS₁.prod bS₂) G.midMap
        (Sum.inl i₁) (Sum.inr j₂)).trans ?_
      refine (congrArg (fun v ↦ (bS₁.prod bS₂).repr v (Sum.inl i₁))
        ((congrArg G.midMap (hInr j₂)).trans (hG_mid 0 (bS₂ j₂)))).trans ?_
      simp
    · refine (LinearMap.toMatrix_apply (bS₁.prod bS₂) (bS₁.prod bS₂) G.midMap
        (Sum.inr i₂) (Sum.inl j₁)).trans ?_
      refine (congrArg (fun v ↦ (bS₁.prod bS₂).repr v (Sum.inr i₂))
        ((congrArg G.midMap (hInl j₁)).trans (hG_mid (bS₁ j₁) 0))).trans ?_
      simp only [Matrix.fromBlocks_apply₂₁, Module.Basis.prod_repr_inr, map_zero, zero_add]
      rw [← LinearMap.toMatrix_comp bS₁ bB bS₂ M₂.inMap M₁.outMap, LinearMap.toMatrix_apply]
      rfl
    · refine (LinearMap.toMatrix_apply (bS₁.prod bS₂) (bS₁.prod bS₂) G.midMap
        (Sum.inr i₂) (Sum.inr j₂)).trans ?_
      refine (congrArg (fun v ↦ (bS₁.prod bS₂).repr v (Sum.inr i₂))
        ((congrArg G.midMap (hInr j₂)).trans (hG_mid 0 (bS₂ j₂)))).trans ?_
      simp [LinearMap.toMatrix_apply]
  · ext (i₁ | i₂) j
    · refine (LinearMap.toMatrix_apply bA (bS₁.prod bS₂) G.inMap (Sum.inl i₁) j).trans ?_
      refine (congrArg (fun v ↦ (bS₁.prod bS₂).repr v (Sum.inl i₁)) (hG_in (bA j))).trans ?_
      simp [LinearMap.toMatrix_apply]
    · refine (LinearMap.toMatrix_apply bA (bS₁.prod bS₂) G.inMap (Sum.inr i₂) j).trans ?_
      refine (congrArg (fun v ↦ (bS₁.prod bS₂).repr v (Sum.inr i₂)) (hG_in (bA j))).trans ?_
      simp
  · ext i (j₁ | j₂)
    · refine (LinearMap.toMatrix_apply (bS₁.prod bS₂) bD G.outMap i (Sum.inl j₁)).trans ?_
      refine (congrArg (fun v ↦ bD.repr v i)
        ((congrArg G.outMap (hInl j₁)).trans (hG_out (bS₁ j₁) 0))).trans ?_
      simp
    · refine (LinearMap.toMatrix_apply (bS₁.prod bS₂) bD G.outMap i (Sum.inr j₂)).trans ?_
      refine (congrArg (fun v ↦ bD.repr v i)
        ((congrArg G.outMap (hInr j₂)).trans (hG_out 0 (bS₂ j₂)))).trans ?_
      simp [LinearMap.toMatrix_apply]
private lemma vinp_exSerialBoxWD_euc {A B D : TypedFinSet EucObj}
    (a : eucBoxIn ⟨A, D⟩) (b : eucBoxOut ⟨A, B⟩) (d : eucBoxOut ⟨B, D⟩) :
    eucParInCLE ⟨A, B⟩ ⟨B, D⟩
      (vinp ((exSerialBoxWD A B D).map eucCarrier)
        (a, (eucParOutCLE ⟨A, B⟩ ⟨B, D⟩).symm (b, d))) = (a, b) := by
  ext p
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv eucCarrier A).surjective p
    rw [eucParInCLE_apply_fst]
    have hm : WiringDiagram.inHom ((exSerialBoxWD A B D).map eucCarrier)
        (TypedFinSet.mapPortEquiv eucCarrier (A.sum B) (inlPort p)) =
        inlPort (TypedFinSet.mapPortEquiv eucCarrier A p) := by
      simp only [WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply,
        exSerialBoxWD, WiringDiagram.inHom_mkHom, TypedFinSetHom.of_apply,
          TypedFinSet.sumMatch_inlPort,
        TypedFinSetHom.mapSumIso_inv_inlPort]
    exact (vinp_apply_inlPort _ _ _ _ hm rfl).trans (cast_congr_heq rfl HEq.rfl)
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv eucCarrier B).surjective p
    rw [eucParInCLE_apply_snd]
    have hm : WiringDiagram.inHom ((exSerialBoxWD A B D).map eucCarrier)
        (TypedFinSet.mapPortEquiv eucCarrier (A.sum B) (inrPort p)) =
        inrPort (TypedFinSet.mapPortEquiv eucCarrier (B.sum D) (inlPort p)) := by
      simp only [WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply,
        exSerialBoxWD, WiringDiagram.inHom_mkHom, TypedFinSetHom.of_apply,
          TypedFinSet.sumMatch_inrPort,
        TypedFinSetHom.mapSumIso_inv_inrPort]
    exact (vinp_apply_inrPort _ _ _ _ hm rfl).trans
      (cast_congr_heq (eucParOutCLE_symm_inlPort ⟨A, B⟩ ⟨B, D⟩ b d p) HEq.rfl)
private lemma voutp_exSerialBoxWD_euc {A B D : TypedFinSet EucObj}
    (b : eucBoxOut ⟨A, B⟩) (d : eucBoxOut ⟨B, D⟩) :
    voutp ((exSerialBoxWD A B D).map eucCarrier)
      ((eucParOutCLE ⟨A, B⟩ ⟨B, D⟩).symm (b, d)) = d := by
  funext q; obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv eucCarrier D).surjective q
  have h : WiringDiagram.outHom (exSerialBoxWD A B D) q = inrPort q := by
    erw [exSerialBoxWD, WiringDiagram.outHom_mkHom, TypedFinSetHom.of_apply]
  have hm : WiringDiagram.outHom ((exSerialBoxWD A B D).map eucCarrier)
      (TypedFinSet.mapPortEquiv eucCarrier D q) =
      TypedFinSet.mapPortEquiv eucCarrier (B.sum D) (inrPort q) := by
    simp only [WiringDiagram.outHom_map, TypedFinSetHom.map_apply, h]
  exact (voutp_apply_of_eq _ _ _ hm rfl).trans
    (cast_congr_heq (eucParOutCLE_symm_inrPort ⟨A, B⟩ ⟨B, D⟩ b d q) HEq.rfl)

/-- Readout and dynamics of serial composition of two `ContinuousSystem`s along `exSerialBoxWD`. -/
theorem exSerial_continuous_readout {A B D : TypedFinSet EucObj}
    (F₁ : ContinuousSystem ⟨A, B⟩) (F₂ : ContinuousSystem ⟨B, D⟩)
    (x₁ : eucCarrier F₁.State) (x₂ : eucCarrier F₂.State) :
    ((F₁.par F₂).wire (exSerialBoxWD A B D)).readout
        (EuclideanSpace.finAddEquivProd.symm (x₁, x₂)) = F₂.readout x₂ := by
  refine (ContinuousSystem.wire_readout (exSerialBoxWD A B D) (F₁.par F₂) _).trans ?_
  rw [ContinuousSystem.par_readout, ContinuousLinearEquiv.apply_symm_apply]
  exact voutp_exSerialBoxWD_euc (F₁.readout x₁) (F₂.readout x₂)

theorem exSerial_continuous_dynamics {A B D : TypedFinSet EucObj}
    (F₁ : ContinuousSystem ⟨A, B⟩) (F₂ : ContinuousSystem ⟨B, D⟩)
    (a : eucBoxIn ⟨A, D⟩) (x₁ : eucCarrier F₁.State) (x₂ : eucCarrier F₂.State) :
    EuclideanSpace.finAddEquivProd
      (((F₁.par F₂).wire (exSerialBoxWD A B D)).dynamics
        (a, EuclideanSpace.finAddEquivProd.symm (x₁, x₂))) =
      (F₁.dynamics (a, x₁), F₂.dynamics (F₁.readout x₁, x₂)) := by
  have hd := ContinuousSystem.wire_dynamics (exSerialBoxWD A B D) (F₁.par F₂)
    (a, EuclideanSpace.finAddEquivProd.symm (x₁, x₂))
  have hr : (F₁.par F₂).readout (EuclideanSpace.finAddEquivProd.symm (x₁, x₂)) =
      (eucParOutCLE ⟨A, B⟩ ⟨B, D⟩).symm (F₁.readout x₁, F₂.readout x₂) := by
    rw [ContinuousSystem.par_readout, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only at hd
  rw [hr] at hd
  refine (congrArg EuclideanSpace.finAddEquivProd hd).trans ?_
  have hp := ContinuousSystem.par_dynamics F₁ F₂
    (vinp ((exSerialBoxWD A B D).map eucCarrier)
      (a, (F₁.par F₂).readout (EuclideanSpace.finAddEquivProd.symm (x₁, x₂))),
     EuclideanSpace.finAddEquivProd.symm (x₁, x₂))
  rw [hr, vinp_exSerialBoxWD_euc] at hp
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hp
  exact (congrArg EuclideanSpace.finAddEquivProd hp).trans
    (EuclideanSpace.finAddEquivProd.apply_symm_apply _)

theorem exSerial_continuous_ofSingle {A B D S₁ S₂ : EucObj}
    (rdt₁ : eucCarrier S₁ → eucCarrier B) (hrdt₁ : ContDiff ℝ ∞ rdt₁)
    (dyn₁ : eucCarrier A × eucCarrier S₁ → eucCarrier S₁) (hdyn₁ : ContDiff ℝ ∞ dyn₁)
    (rdt₂ : eucCarrier S₂ → eucCarrier D) (hrdt₂ : ContDiff ℝ ∞ rdt₂)
    (dyn₂ : eucCarrier B × eucCarrier S₂ → eucCarrier S₂) (hdyn₂ : ContDiff ℝ ∞ dyn₂)
    (a : eucCarrier A) (x₁ : eucCarrier S₁) (x₂ : eucCarrier S₂) :
    let F₁ := ContinuousSystem.ofSingle S₁ rdt₁ hrdt₁ dyn₁ hdyn₁
    let F₂ := ContinuousSystem.ofSingle S₂ rdt₂ hrdt₂ dyn₂ hdyn₂
    let G := (F₁.par F₂).wire (exSerialSingleWD A B D)
    eucSingleOutCLE A D (G.readout (EuclideanSpace.finAddEquivProd.symm (x₁, x₂))) = rdt₂ x₂ ∧
    EuclideanSpace.finAddEquivProd
      (G.dynamics ((eucSingleInCLE A D).symm a, EuclideanSpace.finAddEquivProd.symm (x₁, x₂))) =
      (dyn₁ (a, x₁), dyn₂ (rdt₁ x₁, x₂)) := by
  intro F₁ F₂ G
  have hr2 : eucSingleOutCLE A D (F₂.readout x₂) = rdt₂ x₂ := by
    have hF2 : F₂.readout x₂ = (eucSingleOutCLE B D).symm (rdt₂ x₂) :=
      ContinuousSystem.ofSingle_readout S₂ rdt₂ hrdt₂ dyn₂ hdyn₂ x₂
    rw [hF2, eucSingleOutCLE_apply,
      ← eucSingleOutCLE_apply B D ((eucSingleOutCLE B D).symm (rdt₂ x₂)),
      ContinuousLinearEquiv.apply_symm_apply]
  have hd1 : F₁.dynamics ((eucSingleInCLE A D).symm a, x₁) = dyn₁ (a, x₁) := by
    have hF1 : F₁.dynamics ((eucSingleInCLE A D).symm a, x₁) =
        dyn₁ (eucSingleInCLE A B ((eucSingleInCLE A D).symm a), x₁) :=
      ContinuousSystem.ofSingle_dynamics S₁ rdt₁ hrdt₁ dyn₁ hdyn₁ ((eucSingleInCLE A D).symm a, x₁)
    rw [hF1, eucSingleInCLE_apply, ← eucSingleInCLE_apply A D ((eucSingleInCLE A D).symm a),
      ContinuousLinearEquiv.apply_symm_apply]
  have hd2 : F₂.dynamics (F₁.readout x₁, x₂) = dyn₂ (rdt₁ x₁, x₂) := by
    have hF1 : F₁.readout x₁ = (eucSingleOutCLE A B).symm (rdt₁ x₁) :=
      ContinuousSystem.ofSingle_readout S₁ rdt₁ hrdt₁ dyn₁ hdyn₁ x₁
    have hF2 : F₂.dynamics ((eucSingleOutCLE A B).symm (rdt₁ x₁), x₂) =
        dyn₂ (eucSingleInCLE B D ((eucSingleOutCLE A B).symm (rdt₁ x₁)), x₂) :=
      ContinuousSystem.ofSingle_dynamics S₂ rdt₂ hrdt₂ dyn₂ hdyn₂
        ((eucSingleOutCLE A B).symm (rdt₁ x₁), x₂)
    rw [hF1, hF2, eucSingleInCLE_apply,
      ← eucSingleOutCLE_apply A B ((eucSingleOutCLE A B).symm (rdt₁ x₁)),
      ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨(congrArg (eucSingleOutCLE A D) (exSerial_continuous_readout F₁ F₂ x₁ x₂)).trans hr2,
    (exSerial_continuous_dynamics F₁ F₂ ((eucSingleInCLE A D).symm a) x₁ x₂).trans
      (Prod.ext hd1 hd2)⟩

/-! ### 3. Chapter 2 Matrix Examples (Examples 2.24–2.27) -/

/-- First matrix for Example 2.24. -/
def exSerialMat1 : Matrix (Fin 2) (Fin 2) ENat := !![1, 2; 3, 0]
/-- Second matrix for Example 2.24. -/
def exSerialMat2 : Matrix (Fin 2) (Fin 3) ENat := !![2, 2, 0; 3, 1, 1]
/-- Serial product matrix for Example 2.24. -/
def exSerialMatN : Matrix (Fin 2) (Fin 3) ENat := !![8, 4, 2; 6, 6, 0]
/-- Serial composition of `exSerialMat1` and `exSerialMat2`
(Example 2.24). -/
theorem exSerial_Mat (i : Fin 2) (k : Fin 3) :
    (((PortMatrix.ofSingle fun p : Fin 2 × Fin 2 ↦ exSerialMat1 p.1 p.2).par
        (PortMatrix.ofSingle fun p : Fin 2 × Fin 3 ↦ exSerialMat2 p.1 p.2)).wire
      (PortMatrix.serialWiring (Fin 2) (Fin 2) (Fin 3))) (exVal i, exVal k) = exSerialMatN i k := by
  rw [PortMatrix.serial_works_eq_matrix_mul]
  fin_cases i <;> fin_cases k <;>
    simp [exSerialMat1, exSerialMat2, exSerialMatN, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Second matrix for Example 2.25. -/
def exParallelMat2 : Matrix (Fin 3) (Fin 2) ENat := !![2, 2; 3, 1; 1, 0]
/-- Kronecker tensor product matrix for Example 2.25. -/
def exParallelMatN : Matrix (Fin 6) (Fin 4) ENat :=
  !![2, 2, 4, 4; 3, 1, 6, 2; 1, 0, 2, 0; 6, 6, 0, 0; 9, 3, 0, 0; 3, 0, 0, 0]

/-- Parallel composition `PortMatrix.par` of `exSerialMat1` and `exParallelMat2`
(Example 2.25). -/
theorem exParallel_mat (i₁ : Fin 2) (i₂ : Fin 3) (j₁ : Fin 2) (j₂ : Fin 2) :
    ((PortMatrix.ofSingle fun p : Fin 2 × Fin 2 ↦ exSerialMat1 p.1 p.2).par
      (PortMatrix.ofSingle fun p : Fin 3 × Fin 2 ↦ exParallelMat2 p.1 p.2))
      (((Box.ofSingle (Fin 2) (Fin 2)).parInEquiv (.ofSingle (Fin 3) (Fin 2))).symm
        (exVal i₁, exVal i₂),
       ((Box.ofSingle (Fin 2) (Fin 2)).parOutEquiv (.ofSingle (Fin 3) (Fin 2))).symm
        (exVal j₁, exVal j₂)) =
      exParallelMatN (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) := by
  rw [PortMatrix.par_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    PortMatrix.ofSingle_apply, PortMatrix.ofSingle_apply, typeProdSingleEquiv_exVal,
    typeProdSingleEquiv_exVal, typeProdSingleEquiv_exVal, typeProdSingleEquiv_exVal]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [exSerialMat1, exParallelMat2, exParallelMatN, finProdFinEquiv] <;> norm_num

/-- Split-after input matrix (Example 2.26). -/
def exSplitMat1 : Matrix (Fin 2) (Fin 3) ENat := !![1, 2, 4; 3, 1, 1]
/-- Split-after output matrix (Example 2.26). -/
def exSplitMat1Out : Matrix (Fin 2) (Fin 9) ENat :=
  !![1, 0, 0, 0, 2, 0, 0, 0, 4; 3, 0, 0, 0, 1, 0, 0, 0, 1]
/-- Split-before input matrix (Example 2.26). -/
def exSplitMat2 : Matrix (Fin 4) (Fin 3) ENat := !![1, 2, 1; 3, 0, 1; 2, 1, 2; 0, 1, 4]
/-- Split-before output matrix (Example 2.26). -/
def exSplitMat2Out : Matrix (Fin 2) (Fin 3) ENat := !![1, 2, 1; 0, 1, 4]
/-- Split-after and split-before matrix examples (Example 2.26). -/
theorem exSplitting_mat_after (a : Fin 2) (b₁ b₂ : Fin 3) :
    ((PortMatrix.ofSingle fun p : Fin 2 × Fin 3 ↦ exSplitMat1 p.1 p.2).wire
        (exSplitAfterWD (Fin 2) (Fin 3)))
      (exVal a, (typeProdSumEquiv (.ofSingle (Fin 3)) (.ofSingle (Fin 3))).symm
        (exVal b₁, exVal b₂)) = exSplitMat1Out a (finProdFinEquiv (b₁, b₂)) := by
  rw [PortMatrix.wire_apply]
  let jOut := (typeProdSumEquiv (.ofSingle (Fin 3)) (.ofSingle (Fin 3))).symm (exVal b₁, exVal b₂)
  have hv : ∀ k : TypeProd (.ofSingle (Fin 3)),
      voutp (exSplitAfterWD (Fin 2) (Fin 3)) k = jOut ↔
        typeProdSingleEquiv (Fin 3) k = b₁ ∧ typeProdSingleEquiv (Fin 3) k = b₂ := fun k ↦ by
    simpa [jOut] using voutp_exSplitAfterWD_iff (A := Fin 2) k jOut
  simp_rw [vinp_exSplitAfterWD, PortMatrix.ofSingle_apply, typeProdSingleEquiv_exVal]
  by_cases hbb : b₁ = b₂
  · subst hbb
    let _ : Unique {k : TypeProd (.ofSingle (Fin 3)) //
        voutp (exSplitAfterWD (Fin 2) (Fin 3)) k = jOut} :=
      { default := ⟨exVal b₁, (hv (exVal b₁)).mpr ⟨by simp, by simp⟩⟩
        uniq := fun ⟨k, hk⟩ ↦ Subtype.ext <|
          (exVal_typeProdSingleEquiv k).symm.trans (congrArg exVal ((hv k).mp hk).1) }
    rw [CompleteCommSemiring.sSum_unique]
    change exSplitMat1 a (typeProdSingleEquiv (Fin 3) (exVal b₁)) = _
    rw [typeProdSingleEquiv_exVal]
    fin_cases a <;> fin_cases b₁ <;> simp [exSplitMat1, exSplitMat1Out, finProdFinEquiv]
  · have _ : IsEmpty {k : TypeProd (.ofSingle (Fin 3)) //
        voutp (exSplitAfterWD (Fin 2) (Fin 3)) k = jOut} :=
      ⟨fun ⟨k, hk⟩ ↦ hbb (((hv k).mp hk).1.symm.trans ((hv k).mp hk).2)⟩
    rw [CompleteCommSemiring.sSum_empty]
    fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first | exact absurd rfl hbb | simp [exSplitMat1Out, finProdFinEquiv]

theorem exSplitting_mat_before (a : Fin 2) (b : Fin 3) :
    let M₂ : PortMatrix ENat
        ⟨(TypedFinSet.ofSingle (Fin 2)).sum (.ofSingle (Fin 2)), .ofSingle (Fin 3)⟩ :=
      fun p ↦
        let ap := typeProdSumEquiv (.ofSingle (Fin 2)) (.ofSingle (Fin 2)) p.1
        exSplitMat2 (finProdFinEquiv (typeProdSingleEquiv (Fin 2) ap.1,
          typeProdSingleEquiv (Fin 2) ap.2)) (typeProdSingleEquiv (Fin 3) p.2)
    (M₂.wire (exSplitBeforeWD (Fin 2) (Fin 3))) (exVal a, exVal b) = exSplitMat2Out a b := by
  intro M₂
  refine (PortMatrix.wire_of_bijection (exSplitBeforeWD (Fin 2) (Fin 3)) M₂
    (fun i ↦ (typeProdSumEquiv (.ofSingle (Fin 2)) (.ofSingle (Fin 2))).symm (i, i))
    (Equiv.refl _) vinp_exSplitBeforeWD voutp_exSplitBeforeWD (exVal a) (exVal b)).trans ?_
  simp only [M₂, Equiv.apply_symm_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  fin_cases a <;> fin_cases b <;> simp [exSplitMat2, exSplitMat2Out, finProdFinEquiv]

/-- Pre-trace matrix `M` (Example 2.27). -/
def exTraceMatM : Matrix (Fin 4) (Fin 6) ENat :=
  !![1, 2, 4, 1, 0, 3; 3, 1, 1, 2, 1, 0; 1, 2, 1, 0, 3, 2; 0, 1, 2, 3, 4, 2]
/-- Partial trace matrix `N` (Example 2.27). -/
def exTraceMatN : Matrix (Fin 2) (Fin 3) ENat := !![2, 6, 0; 2, 4, 5]
/-- Partial trace and feedback wiring of `exTraceMatM` equal `exTraceMatN`
(Example 2.27). -/
theorem exTrace_mat_partialTrace (a : Fin 2) (b : Fin 3) :
    PortMatrix.partialTrace (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 3) ↦
      exTraceMatM (finProdFinEquiv (p.1.2, p.1.1)) (finProdFinEquiv (p.2.2, p.2.1))) (a, b) =
      exTraceMatN a b := by
  rw [PortMatrix.partialTrace_apply, CompleteCommSemiring.sSum_eq_finset_sum]
  fin_cases a <;> fin_cases b <;>
    simp [exTraceMatM, exTraceMatN, Fin.sum_univ_two, finProdFinEquiv] <;> norm_num

theorem exTrace_mat_wire (a : Fin 2) (b : Fin 3) :
    let M : (Fin 2 × Fin 2) × (Fin 2 × Fin 3) → ENat :=
      fun p ↦ exTraceMatM (finProdFinEquiv (p.1.2, p.1.1)) (finProdFinEquiv (p.2.2, p.2.1))
    let Mbox : PortMatrix ENat ((Box.ofSingle (Fin 2) (Fin 2)).par (.ofSingle (Fin 2) (Fin 3))) :=
      fun p ↦ M
        ((typeProdSingleEquiv (Fin 2) ((Box.ofSingle (Fin 2) (Fin 2)).parInEquiv _ p.1).1,
          typeProdSingleEquiv (Fin 2) ((Box.ofSingle (Fin 2) (Fin 2)).parInEquiv _ p.1).2),
         (typeProdSingleEquiv (Fin 2) ((Box.ofSingle (Fin 2) (Fin 2)).parOutEquiv _ p.2).1,
          typeProdSingleEquiv (Fin 3) ((Box.ofSingle (Fin 2) (Fin 2)).parOutEquiv _ p.2).2))
    (Mbox.wire (PortMatrix.feedbackWiring (Fin 2) (Fin 2) (Fin 3))) (exVal a, exVal b) =
      exTraceMatN a b := by
  intro M _; exact (PortMatrix.trace_works M a b).trans (exTrace_mat_partialTrace a b)

/-! ### 4. Serial Discrete System & Set-Matrix Examples (Example 2.29, Example 4.41) -/

/-- State set `{p, q, r}` (Example 2.29). -/
inductive ExState2 : Type | p | q | r deriving DecidableEq, Repr
/-- Output alphabet `{Up, Down}` (Example 2.29). -/
inductive ExUpDown : Type | up | down deriving DecidableEq, Repr
instance instFintypeExState2 : Fintype ExState2 where
  elems := {.p, .q, .r}; complete x := by cases x <;> simp
instance instFintypeExUpDown : Fintype ExUpDown where
  elems := {.up, .down}; complete x := by cases x <;> simp

/-- Readout map for `exDiscreteSys2` (Example 2.29, Eq. (9)). -/
def exReadout2 : ExState2 → ExUpDown | .p => .up | .q => .down | .r => .up
/-- Update map for `exDiscreteSys2` (Example 2.29, Eq. (9)). -/
def exUpdate2 : ExColor × ExState2 → ExState2
  | (.red, .p) => .p | (.blue, .p) => .p | (.green, .p) => .q
  | (.red, .q) => .p | (.blue, .q) => .r | (.green, .q) => .q
  | (.red, .r) => .q | (.blue, .r) => .r | (.green, .r) => .p

/-- Second discrete system `F₂`
(Example 2.29, Eq. (9)). -/
@[expose] def exDiscreteSys2 : DiscreteSystem (Box.ofSingle ExColor ExUpDown) :=
  DiscreteSystem.ofSingle ExState2 exReadout2 exUpdate2

/-- Serial composite `F₁ ≫ F₂` (Example 2.29). -/
@[expose] def exDiscreteSys12 : DiscreteSystem (Box.ofSingle Bool ExUpDown) :=
  (exDiscreteSys1.par exDiscreteSys2).wire
    (serialBoxWD (.ofSingle Bool) (.ofSingle ExColor) (.ofSingle ExUpDown))
private lemma mem_exSys2 (b : ExColor) (c : ExUpDown) (s : ExState2) :
    s ∈ (exDiscreteSys2.steadyStateSet (exVal b) (exVal c) : Set ExState2) ↔
      exReadout2 s = c ∧ exUpdate2 (b, s) = s := by
  refine (DiscreteSystem.mem_steadyStateSet_ofSingle ExState2 exReadout2 exUpdate2
    (exVal b) (exVal c) s).trans ?_
  rw [typeProdSingleEquiv_exVal, typeProdSingleEquiv_exVal]
private lemma exSys2_eq_empty (b : ExColor) (c : ExUpDown)
    (h : ∀ s : ExState2, ¬(exReadout2 s = c ∧ exUpdate2 (b, s) = s)) :
    (exDiscreteSys2.steadyStateSet (exVal b) (exVal c) : Set ExState2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ h s ((mem_exSys2 b c s).mp hs)
private lemma exSys2_eq_singleton (b : ExColor) (c : ExUpDown) (s₀ : ExState2)
    (h : ∀ s : ExState2, (exReadout2 s = c ∧ exUpdate2 (b, s) = s) ↔ s = s₀) :
    (exDiscreteSys2.steadyStateSet (exVal b) (exVal c) : Set ExState2) = {s₀} := by
  ext s; exact (mem_exSys2 b c s).trans ((h s).trans Set.mem_singleton_iff.symm)
private lemma exSys2_eq_pair (b : ExColor) (c : ExUpDown) (s₁ s₂ : ExState2)
    (h : ∀ s : ExState2, (exReadout2 s = c ∧ exUpdate2 (b, s) = s) ↔ s = s₁ ∨ s = s₂) :
    (exDiscreteSys2.steadyStateSet (exVal b) (exVal c) : Set ExState2) = {s₁, s₂} := by
  ext s
  exact (mem_exSys2 b c s).trans
    ((h s).trans (Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)).symm)

/-- Steady-state sets and counts of `exDiscreteSys2` (`[[1, 0], [2, 0], [0, 1]]`). -/
theorem exDiscreteSys2_steadyStateSets :
    (exDiscreteSys2.steadyStateSet (exVal .red) (exVal .up) : Set ExState2) = {.p} ∧
    (exDiscreteSys2.steadyStateSet (exVal .red) (exVal .down) : Set ExState2) = ∅ ∧
    (exDiscreteSys2.steadyStateSet (exVal .blue) (exVal .up) : Set ExState2) = {.p, .r} ∧
    (exDiscreteSys2.steadyStateSet (exVal .blue) (exVal .down) : Set ExState2) = ∅ ∧
    (exDiscreteSys2.steadyStateSet (exVal .green) (exVal .up) : Set ExState2) = ∅ ∧
    (exDiscreteSys2.steadyStateSet (exVal .green) (exVal .down) : Set ExState2) = {.q} :=
  ⟨exSys2_eq_singleton _ _ _ fun s ↦ by cases s <;> decide,
   exSys2_eq_empty _ _ fun s ↦ by cases s <;> decide,
   exSys2_eq_pair _ _ _ _ fun s ↦ by cases s <;> decide,
   exSys2_eq_empty _ _ fun s ↦ by cases s <;> decide,
   exSys2_eq_empty _ _ fun s ↦ by cases s <;> decide,
   exSys2_eq_singleton _ _ _ fun s ↦ by cases s <;> decide⟩

theorem exDiscreteSys2_steadyStateCounts :
    exDiscreteSys2.steadyStateCount (exVal .red) (exVal .up) = 1 ∧
    exDiscreteSys2.steadyStateCount (exVal .red) (exVal .down) = 0 ∧
    exDiscreteSys2.steadyStateCount (exVal .blue) (exVal .up) = 2 ∧
    exDiscreteSys2.steadyStateCount (exVal .blue) (exVal .down) = 0 ∧
    exDiscreteSys2.steadyStateCount (exVal .green) (exVal .up) = 0 ∧
    exDiscreteSys2.steadyStateCount (exVal .green) (exVal .down) = 1 := by
  obtain ⟨hRU, hRD, hBU, hBD, hGU, hGD⟩ := exDiscreteSys2_steadyStateSets
  simp only [DiscreteSystem.steadyStateCount_eq_encard]
  exact ⟨(congrArg (Set.encard (α := ExState2)) hRU).trans (Set.encard_singleton _),
    (congrArg (Set.encard (α := ExState2)) hRD).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState2)) hBU).trans
      (encard_pair (a := ExState2.p) (b := .r) (by decide)),
    (congrArg (Set.encard (α := ExState2)) hBD).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState2)) hGU).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState2)) hGD).trans (Set.encard_singleton _)⟩
private lemma exSys12_set_eq (a : Bool) (c : ExUpDown) (t : Set (ExState1 × ExState2))
    (h : ∀ s₁ s₂, (exUpdate1 (a, s₁) = s₁ ∧ exReadout2 s₂ = c ∧
      exUpdate2 (exReadout1 s₁, s₂) = s₂) ↔ (s₁, s₂) ∈ t) :
    (exDiscreteSys12.steadyStateSet (exVal a) (exVal c) : Set (ExState1 × ExState2)) = t := by
  ext ⟨s₁, s₂⟩
  refine (mem_steadyStateSet_wire_serialBoxWD exDiscreteSys1 exDiscreteSys2
    (exVal a) (exVal c) s₁ s₂).trans ?_
  refine ⟨fun ⟨b, hb₁, hb₂⟩ ↦ ?_, fun hs ↦ ?_⟩
  · rw [← exVal_typeProdSingleEquiv b] at hb₁ hb₂
    obtain ⟨hb, h1⟩ := (mem_exSys1 a _ s₁).mp hb₁
    exact (h s₁ s₂).mp ⟨h1, by rw [hb]; exact (mem_exSys2 _ c s₂).mp hb₂⟩
  · obtain ⟨h1, h2, h3⟩ := (h s₁ s₂).mpr hs
    exact ⟨exVal (exReadout1 s₁), (mem_exSys1 a _ s₁).mpr ⟨rfl, h1⟩,
      (mem_exSys2 _ c s₂).mpr ⟨h2, h3⟩⟩

/-- Steady-state sets and counts of `exDiscreteSys12`. -/
theorem exDiscreteSys12_steadyStateSets :
    (exDiscreteSys12.steadyStateSet (exVal true) (exVal .up) : Set (ExState1 × ExState2)) =
      {(.s2, .p)} ∧
    (exDiscreteSys12.steadyStateSet (exVal true) (exVal .down) : Set (ExState1 × ExState2)) = ∅ ∧
    (exDiscreteSys12.steadyStateSet (exVal false) (exVal .up) : Set (ExState1 × ExState2)) =
      {(.s1, .p), (.s1, .r), (.s4, .p), (.s4, .r)} ∧
    (exDiscreteSys12.steadyStateSet (exVal false) (exVal .down) : Set (ExState1 × ExState2)) =
      ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine exSys12_set_eq _ _ _ fun s₁ s₂ ↦ ?_
    repeat (first | erw [Set.mem_insert_iff] | erw [Set.mem_singleton_iff] |
      erw [Set.mem_empty_iff_false] | erw [Prod.mk.injEq])
    cases s₁ <;> cases s₂ <;> simp [exReadout1, exUpdate1, exReadout2, exUpdate2]

theorem exDiscreteSys12_steadyStateCounts :
    exDiscreteSys12.steadyStateCount (exVal true) (exVal .up) = 1 ∧
    exDiscreteSys12.steadyStateCount (exVal true) (exVal .down) = 0 ∧
    exDiscreteSys12.steadyStateCount (exVal false) (exVal .up) = 4 ∧
    exDiscreteSys12.steadyStateCount (exVal false) (exVal .down) = 0 := by
  obtain ⟨hTU, hTD, hFU, hFD⟩ := exDiscreteSys12_steadyStateSets
  simp only [DiscreteSystem.steadyStateCount_eq_encard]
  exact ⟨(congrArg (Set.encard (α := ExState1 × ExState2)) hTU).trans (Set.encard_singleton _),
    (congrArg (Set.encard (α := ExState1 × ExState2)) hTD).trans Set.encard_empty,
    (congrArg (Set.encard (α := ExState1 × ExState2)) hFU).trans
      (encard_four (a := (ExState1.s1, ExState2.p)) (b := (.s1, .r)) (c := (.s4, .p))
        (d := (.s4, .r)) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)),
    (congrArg (Set.encard (α := ExState1 × ExState2)) hFD).trans Set.encard_empty⟩

/-- Column index map `Fin 2 → ExUpDown` for `exDiscreteSys12`. -/
def exUpDownOfFin2 : Fin 2 → ExUpDown | 0 => .up | 1 => .down
/-- Matrix equality confirming `Stst(F₁ ≫ F₂) = !![1, 0; 4, 0] = Stst(F₁) * Stst(F₂)`
(Example 2.29). -/
theorem exDiscreteSys12_steadyStateMatrix :
    Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦
      exDiscreteSys12.steadyStatePortMatrix (exVal (exBoolOfFin2 i), exVal (exUpDownOfFin2 j))) =
      !![(1 : ENat), 0; 4, 0] ∧
    (!![(1 : ENat), 0, 0; 0, 2, 0] : Matrix (Fin 2) (Fin 3) ENat) *
      (!![1, 0; 2, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ENat) = !![1, 0; 4, 0] := by
  obtain ⟨hTU, hTD, hFU, hFD⟩ := exDiscreteSys12_steadyStateCounts
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [DiscreteSystem.steadyStatePortMatrix_apply, exBoolOfFin2, exUpDownOfFin2,
        hTU, hTD, hFU, hFD]
  · (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    norm_num

theorem exSeries_DS_prose_transpose_note :
    exDiscreteSys12.steadyStateCount (exVal false) (exVal .up) ≠ 0 ∧
    exDiscreteSys12.steadyStateCount (exVal true) (exVal .down) ≠ 4 := by
  obtain ⟨_, hTD, hFU, _⟩ := exDiscreteSys12_steadyStateCounts
  rw [hTD, hFU]; exact ⟨by simp, by simp⟩

/-- Set-matrix composition `StstS(F₁ ≫ F₂) = StstS(F₁) ≫ StstS(F₂)` (`L2380-2406`). -/
theorem exSeries_DS_setMatrix :
    let wd := serialBoxWD (.ofSingle Bool) (.ofSingle ExColor) (.ofSingle ExUpDown)
    ststSetDSMap (DSQuot.mk exDiscreteSys12) =
      MatSQuot.wire wd (MatSQuot.par (ststSetDSMap (DSQuot.mk exDiscreteSys1))
        (ststSetDSMap (DSQuot.mk exDiscreteSys2))) ∧
    Nonempty (((exDiscreteSys1.steadyStateMatrix.par exDiscreteSys2.steadyStateMatrix).wire wd)
      (exVal true, exVal .up) ≃ ({(.s2, .p)} : Set (ExState1 × ExState2))) ∧
    Nonempty (((exDiscreteSys1.steadyStateMatrix.par exDiscreteSys2.steadyStateMatrix).wire wd)
      (exVal false, exVal .up) ≃
        ({(.s1, .p), (.s1, .r), (.s4, .p), (.s4, .r)} : Set (ExState1 × ExState2))) := by
  intro wd
  have eTU := ((DiscreteSystem.steadyStateMatrixParIso exDiscreteSys1 exDiscreteSys2).wire wd).equiv
    (exVal true) (exVal .up) |>.trans
    ((DiscreteSystem.steadyStateMatrixWireIso wd (exDiscreteSys1.par exDiscreteSys2)).equiv
      (exVal true) (exVal .up))
  have eFU := ((DiscreteSystem.steadyStateMatrixParIso exDiscreteSys1 exDiscreteSys2).wire wd).equiv
    (exVal false) (exVal .up) |>.trans
    ((DiscreteSystem.steadyStateMatrixWireIso wd (exDiscreteSys1.par exDiscreteSys2)).equiv
      (exVal false) (exVal .up))
  refine ⟨?_, ⟨eTU.trans ⟨fun x ↦ ⟨x.1, exDiscreteSys12_steadyStateSets.1 ▸ x.2⟩,
      fun x ↦ ⟨x.1, exDiscreteSys12_steadyStateSets.1.symm ▸ x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    ⟨eFU.trans ⟨fun x ↦ ⟨x.1, exDiscreteSys12_steadyStateSets.2.2.1 ▸ x.2⟩,
      fun x ↦ ⟨x.1, exDiscreteSys12_steadyStateSets.2.2.1.symm ▸ x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩⟩
  change ststSetDSMap (DSQuot.mk ((exDiscreteSys1.par exDiscreteSys2).wire wd)) = _
  rw [ststSetDSMap_mk, ststSetDSMap_mk, ststSetDSMap_mk, MatSQuot.par_mk, MatSQuot.wire_mk]
  exact MatSQuot.sound ((DiscreteSystem.steadyStateMatrixWireIso wd
    (exDiscreteSys1.par exDiscreteSys2)).symm.trans
    ((DiscreteSystem.steadyStateMatrixParIso exDiscreteSys1 exDiscreteSys2).symm.wire wd))

/-! ### 5. Chapter 3 Examples (Examples 3.2, 3.5, 3.9) -/

/-- Sample `2`-input, `3`-output box
(Example 3.2, Eq. (11)). -/
@[expose] def exTFSBox {C : Type u} (A₁ A₂ B₁ B₂ B₃ : C) : Box C :=
  ⟨TypedFinSet.ofVec ![A₁, A₂], TypedFinSet.ofVec ![B₁, B₂, B₃]⟩

/-- First summand box `X₁` (Example 3.2, Eq. (12)). -/
@[expose] def exTFSBoxSplit1A {C : Type u} (A₁ B₁ B₂ : C) : Box C :=
  ⟨TypedFinSet.ofSingle A₁, (TypedFinSet.ofSingle B₁).sum (.ofSingle B₂)⟩

/-- Second summand box `X₂` (Example 3.2, Eq. (12)). -/
@[expose] def exTFSBoxSplit1B {C : Type u} (A₂ B₃ : C) : Box C :=
  ⟨TypedFinSet.ofSingle A₂, TypedFinSet.ofSingle B₃⟩

/-- First summand box `X₁'` (Example 3.2, Eq. (12)). -/
@[expose] def exTFSBoxSplit2A {C : Type u} (B₁ : C) : Box C :=
  ⟨TypedFinSet.empty C, TypedFinSet.ofSingle B₁⟩

/-- Second summand box `X₂'` (Example 3.2, Eq. (12)). -/
@[expose] def exTFSBoxSplit2B {C : Type u} (A₁ A₂ B₂ B₃ : C) : Box C :=
  ⟨(TypedFinSet.ofSingle A₁).sum (.ofSingle A₂), (TypedFinSet.ofSingle B₂).sum (.ofSingle B₃)⟩
private def exTFS_split1InEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun | 0 => .inl () | 1 => .inr ()
  invFun | .inl _ => 0 | .inr _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv | .inl () => rfl | .inr () => rfl
private def exTFS_split1OutEquiv : (Unit ⊕ Unit) ⊕ Unit ≃ Fin 3 where
  toFun | .inl (.inl _) => 0 | .inl (.inr _) => 1 | .inr _ => 2
  invFun | 0 => .inl (.inl ()) | 1 => .inl (.inr ()) | 2 => .inr ()
  left_inv | .inl (.inl ()) => rfl | .inl (.inr ()) => rfl | .inr () => rfl
  right_inv i := by fin_cases i <;> rfl
private def exTFS_split2InEquiv : Fin 2 ≃ Empty ⊕ (Unit ⊕ Unit) where
  toFun | 0 => .inr (.inl ()) | 1 => .inr (.inr ())
  invFun | .inl e => Empty.elim e | .inr (.inl _) => 0 | .inr (.inr _) => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv | .inl e => Empty.elim e | .inr (.inl ()) => rfl | .inr (.inr ()) => rfl
private def exTFS_split2OutEquiv : Unit ⊕ (Unit ⊕ Unit) ≃ Fin 3 where
  toFun | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
  invFun | 0 => .inl () | 1 => .inr (.inl ()) | 2 => .inr (.inr ())
  left_inv | .inl () => rfl | .inr (.inl ()) => rfl | .inr (.inr ()) => rfl
  right_inv i := by fin_cases i <;> rfl

/-- Box decomposition `X ≅ X₁ ⊞ X₂`
(Example 3.2, Eq. (12)). -/
def exTFSIsoSplit1 {C : Type u} (A₁ A₂ B₁ B₂ B₃ : C) :
    exTFSBox A₁ A₂ B₁ B₂ B₃ ≅ (exTFSBoxSplit1A A₁ B₁ B₂).par (exTFSBoxSplit1B A₂ B₃) :=
  WiringDiagram.isoOfTypedIso
    (TypedFinSetHom.ofEquiv exTFS_split1InEquiv fun (i : Fin 2) ↦ by fin_cases i <;> rfl)
    (TypedFinSetHom.ofEquiv exTFS_split1OutEquiv fun (p : (Unit ⊕ Unit) ⊕ Unit) ↦
      match p with | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)

/-- Second box decomposition `X ≅ X₁' ⊞ X₂'`
(Example 3.2, Eq. (12)). -/
def exTFSIsoSplit2 {C : Type u} (A₁ A₂ B₁ B₂ B₃ : C) :
    exTFSBox A₁ A₂ B₁ B₂ B₃ ≅ (exTFSBoxSplit2A B₁).par (exTFSBoxSplit2B A₁ A₂ B₂ B₃) :=
  WiringDiagram.isoOfTypedIso
    (TypedFinSetHom.ofEquiv exTFS_split2InEquiv fun (i : Fin 2) ↦ by fin_cases i <;> rfl)
    (TypedFinSetHom.ofEquiv exTFS_split2OutEquiv fun (p : Unit ⊕ (Unit ⊕ Unit)) ↦
      match p with | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)

/-- Concrete dependent products (`Type w`) and categorical `depProdObj` splitting
(Example 3.2, Example 3.5). -/
def exTFSTypeProd (A₁ A₂ B₁ B₂ B₃ : Type w) :
    ((exTFSBox A₁ A₂ B₁ B₂ B₃).inVal ≃ A₁ × A₂) ×
    ((exTFSBox A₁ A₂ B₁ B₂ B₃).outVal ≃ B₁ × B₂ × B₃) ×
    (((exTFSBoxSplit1A A₁ B₁ B₂).par (exTFSBoxSplit1B A₂ B₃)).inVal ≃
      (exTFSBoxSplit1A A₁ B₁ B₂).inVal × (exTFSBoxSplit1B A₂ B₃).inVal) ×
    (((exTFSBoxSplit1A A₁ B₁ B₂).par (exTFSBoxSplit1B A₂ B₃)).outVal ≃
      (exTFSBoxSplit1A A₁ B₁ B₂).outVal × (exTFSBoxSplit1B A₂ B₃).outVal) :=
  (⟨fun x ↦ (x (TypedFinSet.ofVecEquiv ![A₁, A₂] 0), x (TypedFinSet.ofVecEquiv ![A₁, A₂] 1)),
      fun (a₁, a₂) (i : Fin 2) ↦ match i with | ⟨0, _⟩ => a₁ | ⟨1, _⟩ => a₂,
      fun x ↦ funext fun (i : Fin 2) ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩,
   ⟨fun y ↦ (y (TypedFinSet.ofVecEquiv ![B₁, B₂, B₃] 0),
        y (TypedFinSet.ofVecEquiv ![B₁, B₂, B₃] 1), y (TypedFinSet.ofVecEquiv ![B₁, B₂, B₃] 2)),
      fun (b₁, b₂, b₃) (i : Fin 3) ↦ match i with | ⟨0, _⟩ => b₁ | ⟨1, _⟩ => b₂ | ⟨2, _⟩ => b₃,
      fun y ↦ funext fun (i : Fin 3) ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩,
   Box.parInEquiv _ _, Box.parOutEquiv _ _)

/-- Categorical `depProdObj` splitting (Example 3.2). -/
noncomputable def exTFSDepProd {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (A₁ A₂ B₁ B₂ B₃ : C) :
    (depProdObj ((exTFSBoxSplit1A A₁ B₁ B₂).par (exTFSBoxSplit1B A₂ B₃)).inp ≅
      depProdObj (exTFSBoxSplit1A A₁ B₁ B₂).inp ⨯ depProdObj (exTFSBoxSplit1B A₂ B₃).inp) ×
    (depProdObj ((exTFSBoxSplit1A A₁ B₁ B₂).par (exTFSBoxSplit1B A₂ B₃)).outp ≅
      depProdObj (exTFSBoxSplit1A A₁ B₁ B₂).outp ⨯
        depProdObj (exTFSBoxSplit1B A₂ B₃).outp) :=
  (depProdSumIso _ _, depProdSumIso _ _)

/-- Inner box `X₁` (Example 3.9, Eq. (15)). -/
@[expose] def exWDBoxX1 {C : Type u} (Ah Ag Aj Af : C) : Box C :=
  ⟨(TypedFinSet.ofSingle Ah).sum (.ofSingle Ag), (TypedFinSet.ofSingle Aj).sum (.ofSingle Af)⟩

/-- Inner box `X₂` (Example 3.9, Eq. (15)). -/
@[expose] def exWDBoxX2 {C : Type u} (Af Ai Ag : C) : Box C :=
  ⟨(TypedFinSet.ofSingle Af).sum (.ofSingle Ai), TypedFinSet.ofSingle Ag⟩

/-- Outer box `Y` (Example 3.9, Eq. (15)). -/
@[expose] def exWDBoxY {C : Type u} (Ah Ai Aj Ag : C) : Box C :=
  ⟨(TypedFinSet.ofSingle Ah).sum (.ofSingle Ai), (TypedFinSet.ofSingle Aj).sum (.ofSingle Ag)⟩

/-- Explicit wiring diagram `φ : X₁ ⊞ X₂ ⟶ Y`
(Example 3.9, Eq. (15), Eq. (16)). -/
def exWDPhi {C : Type u} (Ah Ai Aj Af Ag : C) :
    (exWDBoxX1 Ah Ag Aj Af).par (exWDBoxX2 Af Ai Ag) ⟶ exWDBoxY Ah Ai Aj Ag :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (TypedFinSet.sumMatch
          (fun _ ↦ inlPort (inlPort (singlePort Ah)))
          (fun _ ↦ inrPort (inrPort (singlePort Ag))))
        (TypedFinSet.sumMatch
          (fun _ ↦ inrPort (inlPort (inrPort (singlePort Af))))
          (fun _ ↦ inlPort (inrPort (singlePort Ai)))))
      (TypedFinSet.sumCases
        (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl))
        (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl))))
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (fun _ ↦ inlPort (inlPort (singlePort Aj))) (fun _ ↦ inrPort (singlePort Ag)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))

/-- Wiring table for `exWDPhi` (Example 3.9, Eq. (16)). -/
theorem exWD_phi_tables {C : Type u} (Ah Ai Aj Af Ag : C) :
    let φ := exWDPhi Ah Ai Aj Af Ag
    WiringDiagram.inHom φ (inlPort (inlPort (singlePort Ah))) =
      inlPort (inlPort (singlePort Ah)) ∧
    WiringDiagram.inHom φ (inlPort (inrPort (singlePort Ag))) =
      inrPort (inrPort (singlePort Ag)) ∧
    WiringDiagram.inHom φ (inrPort (inlPort (singlePort Af))) =
      inrPort (inlPort (inrPort (singlePort Af))) ∧
    WiringDiagram.inHom φ (inrPort (inrPort (singlePort Ai))) =
      inlPort (inrPort (singlePort Ai)) ∧
    WiringDiagram.outHom φ (inlPort (singlePort Aj)) =
      inlPort (inlPort (singlePort Aj)) ∧
    WiringDiagram.outHom φ (inrPort (singlePort Ag)) =
      inrPort (singlePort Ag) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [exWDPhi, exWDBoxX1, exWDBoxX2, exWDBoxY, WiringDiagram.inHom_mkHom,
      WiringDiagram.outHom_mkHom, TypedFinSetHom.of_apply, TypedFinSet.sumMatch_inlPort,
      TypedFinSet.sumMatch_inrPort]

/-- Variablewise input/output formulas for `exWDPhi` (Example 3.9, Eq. (16)). -/
theorem exWD_phi_vinp_voutp {Ah Ai Aj Af Ag : Type w}
    (yh : Ah) (yi : Ai) (xe : Aj) (xf : Af) (xg : Ag) :
    let φ := exWDPhi Ah Ai Aj Af Ag
    let y : (exWDBoxY Ah Ai Aj Ag).inVal :=
      (typeProdSumEquiv (.ofSingle Ah) (.ofSingle Ai)).symm (exVal yh, exVal yi)
    let x1 : (exWDBoxX1 Ah Ag Aj Af).outVal :=
      (typeProdSumEquiv (.ofSingle Aj) (.ofSingle Af)).symm (exVal xe, exVal xf)
    let x : ((exWDBoxX1 Ah Ag Aj Af).par (exWDBoxX2 Af Ai Ag)).outVal :=
      ((exWDBoxX1 Ah Ag Aj Af).parOutEquiv (exWDBoxX2 Af Ai Ag)).symm (x1, exVal xg)
    let xin := ((exWDBoxX1 Ah Ag Aj Af).parInEquiv (exWDBoxX2 Af Ai Ag)) (vinp φ (y, x))
    let xin1 := typeProdSumEquiv (.ofSingle Ah) (.ofSingle Ag) xin.1
    let xin2 := typeProdSumEquiv (.ofSingle Af) (.ofSingle Ai) xin.2
    let yout := typeProdSumEquiv (.ofSingle Aj) (.ofSingle Ag) (voutp φ x)
    ((typeProdSingleEquiv Ah xin1.1, typeProdSingleEquiv Ag xin1.2),
     (typeProdSingleEquiv Af xin2.1, typeProdSingleEquiv Ai xin2.2)) = ((yh, xg), (xf, yi)) ∧
    (typeProdSingleEquiv Aj yout.1, typeProdSingleEquiv Ag yout.2) = (xe, xg) := by
  intro φ y x1 x xin xin1 xin2 yout
  obtain ⟨ha, hb, hc, hd, hj, hk⟩ := exWD_phi_tables Ah Ai Aj Af Ag
  have hxin1 : xin.1 = fun p ↦ vinp φ (y, x) (inlPort p) :=
    Box.parInEquiv_apply_fst (exWDBoxX1 Ah Ag Aj Af) (exWDBoxX2 Af Ai Ag) (vinp φ (y, x))
  have hxin2 : xin.2 = fun q ↦ vinp φ (y, x) (inrPort q) :=
    Box.parInEquiv_apply_snd (exWDBoxX1 Ah Ag Aj Af) (exWDBoxX2 Af Ai Ag) (vinp φ (y, x))
  have ea : typeProdSingleEquiv Ah xin1.1 = yh := by
    have h0 : typeProdSingleEquiv Ah xin1.1 = xin.1 (inlPort (singlePort Ah)) :=
      (typeProdSingleEquiv_apply Ah xin1.1).trans
        (congrFun (typeProdSumEquiv_apply_fst (.ofSingle Ah) (.ofSingle Ag) xin.1) (singlePort Ah))
    have h1 : xin.1 (inlPort (singlePort Ah)) = vinp φ (y, x) (inlPort (inlPort (singlePort Ah))) :=
      congrFun hxin1 (inlPort (singlePort Ah))
    have h2 : vinp φ (y, x) (inlPort (inlPort (singlePort Ah))) = y (inlPort (singlePort Ah)) :=
      (vinp_apply_inlPort φ y x _ ha rfl).trans (cast_eq rfl _)
    have h3 : y (inlPort (singlePort Ah)) = yh :=
      (typeProdSumEquiv_symm_inlPort (.ofSingle Ah) (.ofSingle Ai)
        (exVal yh) (exVal yi) _).trans (exVal_apply yh _)
    exact h0.trans (h1.trans (h2.trans h3))
  have eb : typeProdSingleEquiv Ag xin1.2 = xg := by
    have h0 : typeProdSingleEquiv Ag xin1.2 = xin.1 (inrPort (singlePort Ag)) :=
      (typeProdSingleEquiv_apply Ag xin1.2).trans
        (congrFun (typeProdSumEquiv_apply_snd (.ofSingle Ah) (.ofSingle Ag) xin.1) (singlePort Ag))
    have h1 : xin.1 (inrPort (singlePort Ag)) = vinp φ (y, x) (inlPort (inrPort (singlePort Ag))) :=
      congrFun hxin1 (inrPort (singlePort Ag))
    have h2 : vinp φ (y, x) (inlPort (inrPort (singlePort Ag))) = x (inrPort (singlePort Ag)) :=
      (vinp_apply_inrPort φ y x _ hb rfl).trans (cast_eq rfl _)
    have h3 : x (inrPort (singlePort Ag)) = xg :=
      (Box.parOutEquiv_symm_inrPort (exWDBoxX1 Ah Ag Aj Af) (exWDBoxX2 Af Ai Ag)
        x1 (exVal xg) _).trans (exVal_apply xg _)
    exact h0.trans (h1.trans (h2.trans h3))
  have ec : typeProdSingleEquiv Af xin2.1 = xf := by
    have h0 : typeProdSingleEquiv Af xin2.1 = xin.2 (inlPort (singlePort Af)) :=
      (typeProdSingleEquiv_apply Af xin2.1).trans
        (congrFun (typeProdSumEquiv_apply_fst (.ofSingle Af) (.ofSingle Ai) xin.2) (singlePort Af))
    have h1 : xin.2 (inlPort (singlePort Af)) = vinp φ (y, x) (inrPort (inlPort (singlePort Af))) :=
      congrFun hxin2 (inlPort (singlePort Af))
    have h2 : vinp φ (y, x) (inrPort (inlPort (singlePort Af))) =
        x (inlPort (inrPort (singlePort Af))) :=
      (vinp_apply_inrPort φ y x _ hc rfl).trans (cast_eq rfl _)
    have h3 : x (inlPort (inrPort (singlePort Af))) = xf :=
      (Box.parOutEquiv_symm_inlPort (exWDBoxX1 Ah Ag Aj Af) (exWDBoxX2 Af Ai Ag)
        x1 (exVal xg) _).trans <|
      (typeProdSumEquiv_symm_inrPort (.ofSingle Aj) (.ofSingle Af)
        (exVal xe) (exVal xf) _).trans (exVal_apply xf _)
    exact h0.trans (h1.trans (h2.trans h3))
  have ed : typeProdSingleEquiv Ai xin2.2 = yi := by
    have h0 : typeProdSingleEquiv Ai xin2.2 = xin.2 (inrPort (singlePort Ai)) :=
      (typeProdSingleEquiv_apply Ai xin2.2).trans
        (congrFun (typeProdSumEquiv_apply_snd (.ofSingle Af) (.ofSingle Ai) xin.2) (singlePort Ai))
    have h1 : xin.2 (inrPort (singlePort Ai)) = vinp φ (y, x) (inrPort (inrPort (singlePort Ai))) :=
      congrFun hxin2 (inrPort (singlePort Ai))
    have h2 : vinp φ (y, x) (inrPort (inrPort (singlePort Ai))) = y (inrPort (singlePort Ai)) :=
      (vinp_apply_inlPort φ y x _ hd rfl).trans (cast_eq rfl _)
    have h3 : y (inrPort (singlePort Ai)) = yi :=
      (typeProdSumEquiv_symm_inrPort (.ofSingle Ah) (.ofSingle Ai)
        (exVal yh) (exVal yi) _).trans (exVal_apply yi _)
    exact h0.trans (h1.trans (h2.trans h3))
  have ej : typeProdSingleEquiv Aj yout.1 = xe := by
    have h0 : typeProdSingleEquiv Aj yout.1 = voutp φ x (inlPort (singlePort Aj)) :=
      (typeProdSingleEquiv_apply Aj yout.1).trans
        (congrFun (typeProdSumEquiv_apply_fst (.ofSingle Aj) (.ofSingle Ag) (voutp φ x))
          (singlePort Aj))
    have h1 : voutp φ x (inlPort (singlePort Aj)) = x (inlPort (inlPort (singlePort Aj))) :=
      (voutp_apply_of_eq φ x _ hj rfl).trans (cast_eq rfl _)
    have h2 : x (inlPort (inlPort (singlePort Aj))) = xe :=
      (Box.parOutEquiv_symm_inlPort (exWDBoxX1 Ah Ag Aj Af) (exWDBoxX2 Af Ai Ag)
        x1 (exVal xg) _).trans <|
      (typeProdSumEquiv_symm_inlPort (.ofSingle Aj) (.ofSingle Af)
        (exVal xe) (exVal xf) _).trans (exVal_apply xe _)
    exact h0.trans (h1.trans h2)
  have ek : typeProdSingleEquiv Ag yout.2 = xg := by
    have h0 : typeProdSingleEquiv Ag yout.2 = voutp φ x (inrPort (singlePort Ag)) :=
      (typeProdSingleEquiv_apply Ag yout.2).trans
        (congrFun (typeProdSumEquiv_apply_snd (.ofSingle Aj) (.ofSingle Ag) (voutp φ x))
          (singlePort Ag))
    have h1 : voutp φ x (inrPort (singlePort Ag)) = x (inrPort (singlePort Ag)) :=
      (voutp_apply_of_eq φ x _ hk rfl).trans (cast_eq rfl _)
    have h2 : x (inrPort (singlePort Ag)) = xg :=
      (Box.parOutEquiv_symm_inrPort (exWDBoxX1 Ah Ag Aj Af) (exWDBoxX2 Af Ai Ag)
        x1 (exVal xg) _).trans (exVal_apply xg _)
    exact h0.trans (h1.trans h2)
  exact ⟨Prod.ext (Prod.ext ea eb) (Prod.ext ec ed), Prod.ext ej ek⟩

/-! ### 6. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witnesses for `DiscreteSystem`, `MeasurableSystem`, `LinearSystem`,
`ContinuousSystem`, `PortMatrix`, `SetMatrix`, and `SetSliceMatrix`. -/
theorem nonvacuity_discreteSystem :
    ∃ F : DiscreteSystem (Box.ofSingle Bool ExColor),
      Nontrivial F.State ∧ (∃ s₁ s₂, F.readout s₁ ≠ F.readout s₂) ∧
      (F.steadyStateSet (exVal true) (exVal .red)).Nonempty := by
  refine ⟨exDiscreteSys1, ⟨⟨ExState1.s1, ExState1.s2, ExState1.noConfusion⟩⟩,
    ⟨.s1, .s2, fun h ↦ ?_⟩, .s2, ?_⟩
  · have h' := congrArg (typeProdSingleEquiv ExColor) h
    simp [exDiscreteSys1, exReadout1] at h'
  · change ExState1.s2 ∈ (exDiscreteSys1.steadyStateSet (exVal true) (exVal .red) : Set ExState1)
    rw [exDiscreteSys1_steadyStateSets.1]; exact Set.mem_singleton _

theorem nonvacuity_measurableSystem :
    ∃ (F : MeasurableSystem (Box.ofSingle (CSMeasCat.of ℝ) (CSMeasCat.ofCountable Bool)))
      (S : Set F.State),
      Nontrivial F.State ∧ SFinite F.measure ∧ MeasurableSet S ∧
      0 < F.measure S ∧ F.measure S < ⊤ ∧ (∃ s₁ s₂, F.readout s₁ ≠ F.readout s₂) ∧
      (∃ a b, 0 < F.steadyStateMeasure a b ∧ F.steadyStateMeasure a b < ⊤) := by
  have : MeasurableSpace.CountablySeparated ℝ := countablySeparated_of_secondCountable_t2 ℝ
  let rdt : ℝ → Bool := fun s ↦ if 1 < s then true else false
  let upd : ℝ × ℝ → ℝ := fun p ↦ if p.2 ∈ Set.Icc (0 : ℝ) 1 then p.2 else p.1
  let F : MeasurableSystem (Box.ofSingle (CSMeasCat.of ℝ) (CSMeasCat.ofCountable Bool)) :=
    MeasurableSystem.ofSingle ℝ (volume : Measure ℝ) rdt
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
      upd (Measurable.ite (measurable_snd measurableSet_Icc) measurable_snd measurable_fst)
  let a : csMeasBoxIn (Box.ofSingle (CSMeasCat.of ℝ) (CSMeasCat.ofCountable Bool)) :=
    (csMeasSingleEquiv (CSMeasCat.of ℝ)).symm (2 : ℝ)
  let b : csMeasBoxOut (Box.ofSingle (CSMeasCat.of ℝ) (CSMeasCat.ofCountable Bool)) :=
    (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm false
  have hset : F.steadyStateSet a b = (Set.Icc (0 : ℝ) 1 : Set ℝ) := by
    ext s
    rw [MeasurableSystem.mem_steadyStateSet]
    let s' : ℝ := s
    have hr : F.readout s' = (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm (rdt s') := rfl
    have hu : F.update (a, s') = upd (2, s') := by
      have ha : csMeasSingleEquiv (CSMeasCat.of ℝ) a = ((2 : ℝ) : (CSMeasCat.of ℝ).carrier) :=
        (csMeasSingleEquiv (CSMeasCat.of ℝ)).apply_symm_apply _
      change upd (csMeasSingleEquiv (CSMeasCat.of ℝ) a, s') = _
      rw [ha]
    change F.readout s' = b ∧ F.update (a, s') = s' ↔ s' ∈ Set.Icc (0 : ℝ) 1
    rw [hr, hu]
    refine ⟨fun ⟨hr', hu'⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have hr'' : rdt s' = false := by
        have h' := congrArg (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)) hr'
        exact ((csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).apply_symm_apply _).symm.trans
          (h'.trans ((csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).apply_symm_apply _))
      by_cases hs : s' ∈ Set.Icc (0 : ℝ) 1
      · exact hs
      · have hupd : upd (2, s') = 2 := by
          dsimp only [upd]
          exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hs
        rw [hupd] at hu'
        subst hu'
        norm_num [rdt] at hr''
    · have hrdt : rdt s' = false := by
        dsimp only [rdt]
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_lt_of_ge hs.2)
      have hupd : upd (2, s') = s' := by
        dsimp only [upd]
        exact ite_eq_left_iff.mpr fun h' ↦ absurd hs h'
      exact ⟨congrArg (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm hrdt, hupd⟩
  refine ⟨F, (Set.Icc (0 : ℝ) 1 : Set ℝ), show Nontrivial ℝ from inferInstance, F.sFinite,
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1 : Set ℝ)),
    by change 0 < (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1); rw [Real.volume_Icc]; norm_num,
    by change (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ⊤; rw [Real.volume_Icc]
       exact ENNReal.ofReal_lt_top,
    ⟨(0 : ℝ), (2 : ℝ), fun h ↦ by
      have h0 : F.readout (0 : ℝ) =
          (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm false := by
        change (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm
          (if (1 : ℝ) < 0 then true else false) = _
        norm_num
      have h2 : F.readout (2 : ℝ) =
          (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm true := by
        change (csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm
          (if (1 : ℝ) < 2 then true else false) = _
        norm_num
      rw [h0, h2] at h
      exact Bool.false_ne_true
        ((csMeasSingleEquiv (CSMeasCat.ofCountable Bool)).symm.injective h)⟩,
    ⟨a, b, by
      rw [MeasurableSystem.steadyStateMeasure_def, hset]
      change 0 < (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ∧
        (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ⊤
      rw [Real.volume_Icc]
      exact ⟨by norm_num, ENNReal.ofReal_lt_top⟩⟩⟩

theorem nonvacuity_linearSystem :
    ∃ M : LinearSystem (Box.ofSingle (FGModuleCat.of ℝ ℝ) (FGModuleCat.of ℝ ℝ)),
      1 ≤ Module.finrank ℝ M.State ∧ M.inMap ≠ 0 ∧ M.midMap ≠ 0 ∧ M.outMap ≠ 0 := by
  let M : LinearSystem (Box.ofSingle (FGModuleCat.of ℝ ℝ) (FGModuleCat.of ℝ ℝ)) :=
    LinearSystem.ofSingle (FGModuleCat.of ℝ ℝ) LinearMap.id (-LinearMap.id) LinearMap.id
  refine ⟨M, by change 1 ≤ Module.finrank ℝ ℝ; rw [Module.finrank_self], ?_, ?_, ?_⟩
  · intro h
    have h' : LinearMap.id.comp
        (singleInLinearEquiv (FGModuleCat.of ℝ ℝ) (FGModuleCat.of ℝ ℝ)).toLinearMap = 0 := h
    have h1 := LinearMap.congr_fun h' ((singleInLinearEquiv _ _).symm (1 : ℝ))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h1
    exact one_ne_zero (by exact h1)
  · intro h
    have h' : (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = 0 := h
    have h1 := LinearMap.congr_fun h' (1 : ℝ)
    simp only [LinearMap.neg_apply, LinearMap.id_apply, LinearMap.zero_apply] at h1
    norm_num at h1
  · intro h
    have h' : (singleOutLinearEquiv (FGModuleCat.of ℝ ℝ)
        (FGModuleCat.of ℝ ℝ)).symm.toLinearMap.comp LinearMap.id = 0 := h
    have h1 := congrArg (singleOutLinearEquiv _ _) (LinearMap.congr_fun h' (1 : ℝ))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LinearMap.zero_apply, map_zero] at h1
    exact one_ne_zero (by exact h1)

theorem nonvacuity_continuousSystem :
    ∃ F : ContinuousSystem (Box.ofSingle ⟨1⟩ ⟨1⟩),
      1 ≤ F.State.dim ∧ Nontrivial (eucCarrier F.State) ∧
      (∃ s₁ s₂, F.readout s₁ ≠ F.readout s₂) ∧ (∃ a b, (F.steadyStateSet a b).Nonempty) := by
  let dyn : eucCarrier ⟨1⟩ × eucCarrier ⟨1⟩ → eucCarrier ⟨1⟩ := fun p ↦ p.1 - p.2
  let F : ContinuousSystem (Box.ofSingle ⟨1⟩ ⟨1⟩) :=
    ContinuousSystem.ofSingle ⟨1⟩ id contDiff_id dyn (contDiff_fst.sub contDiff_snd)
  have hnt : Nontrivial (eucCarrier F.State) :=
    inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 1)))
  have h0 : (0 : eucCarrier F.State) ∈ F.steadyStateSet 0 0 := by
    rw [ContinuousSystem.mem_steadyStateSet]
    have hr : F.readout (0 : eucCarrier F.State) = 0 := by
      change (eucSingleOutCLE ⟨1⟩ ⟨1⟩).symm (0 : eucCarrier ⟨1⟩) = 0
      exact map_zero _
    have hd : F.dynamics (0, (0 : eucCarrier F.State)) = 0 := by
      change dyn (eucSingleInCLE ⟨1⟩ ⟨1⟩ 0, 0) = 0
      simp [dyn, map_zero]
    exact ⟨hr, hd⟩
  refine ⟨F, le_rfl, hnt, ⟨0, (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1), fun h ↦ ?_⟩,
    ⟨0, 0, 0, h0⟩⟩
  have h1 : (eucSingleOutCLE ⟨1⟩ ⟨1⟩).symm (0 : eucCarrier ⟨1⟩) =
      (eucSingleOutCLE ⟨1⟩ ⟨1⟩).symm ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)) := h
  have h2 := congrArg (fun x ↦ (EuclideanSpace.equiv (Fin 1) ℝ (eucSingleOutCLE ⟨1⟩ ⟨1⟩ x)) 0) h1
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h2
  simp at h2

theorem nonvacuity_portMatrix :
    ∃ M : PortMatrix ENat (Box.ofSingle (Fin 2) (Fin 3)),
      Nontrivial (Box.ofSingle (Fin 2) (Fin 3)).inVal ∧
      Nontrivial (Box.ofSingle (Fin 2) (Fin 3)).outVal ∧ ∃ p q, M p ≠ M q ∧ M p ≠ 0 :=
  ⟨PortMatrix.ofSingle fun p ↦ exSerialMat2 p.1 p.2, ⟨⟨exVal 0, exVal 1, by simp⟩⟩,
    ⟨⟨exVal 0, exVal 1, by simp⟩⟩, (exVal 0, exVal 0), (exVal 0, exVal 2),
    by simp [exSerialMat2]⟩

theorem nonvacuity_setMatrix :
    ∃ M : SetMatrix (Box.ofSingle Bool ExColor),
      Nontrivial (Box.ofSingle Bool ExColor).inVal ∧
      Nontrivial (Box.ofSingle Bool ExColor).outVal ∧
      (∃ p, Nonempty (M p)) ∧ (∃ q, IsEmpty (M q)) := by
  refine ⟨exDiscreteSys1.steadyStateMatrix, ⟨⟨exVal true, exVal false, by simp⟩⟩,
    ⟨⟨exVal .red, exVal .blue, by simp⟩⟩,
    ⟨(exVal true, exVal .red), ⟨⟨.s2, ?_⟩⟩⟩, ⟨(exVal true, exVal .blue), ⟨fun ⟨_, hs⟩ ↦ ?_⟩⟩⟩
  · change ExState1.s2 ∈ (exDiscreteSys1.steadyStateSet (exVal true) (exVal .red) : Set ExState1)
    rw [exDiscreteSys1_steadyStateSets.1]; exact Set.mem_singleton _
  · change _ ∈ (exDiscreteSys1.steadyStateSet (exVal true) (exVal .blue) : Set ExState1) at hs
    rw [exDiscreteSys1_steadyStateSets.2.1] at hs; exact hs

theorem nonvacuity_sliceSetMatrix :
    ∃ M : SetSliceMatrix DSFunctor.{0} (Box.ofSingle Bool ExColor),
      Nontrivial (Box.ofSingle Bool ExColor).inVal ∧
      Nontrivial (Box.ofSingle Bool ExColor).outVal ∧
      (∃ p, Nonempty (M.sets p)) ∧ (∃ q, IsEmpty (M.sets q)) ∧
      (∃ (i₁ i₂ : (Box.ofSingle Bool ExColor).inVal) (j₁ j₂ : (Box.ofSingle Bool ExColor).outVal)
        (x₁ : M.sets (i₁, j₁)) (x₂ : M.sets (i₂, j₂)), M.assign i₁ j₁ x₁ ≠ M.assign i₂ j₂ x₂) := by
  classical
  let FAlt : DiscreteSystem (Box.ofSingle Bool ExColor) :=
    DiscreteSystem.ofSingle Bool (fun b ↦ cond b .green .blue) (fun p ↦ p.2)
  let M : SetSliceMatrix DSFunctor.{0} (Box.ofSingle Bool ExColor) :=
    { sets := exDiscreteSys1.steadyStateMatrix
      assign i _ _ := if i = exVal true then DSQuot.mk exDiscreteSys1 else DSQuot.mk FAlt }
  have hs1 : ExState1.s2 ∈ (exDiscreteSys1.steadyStateSet (exVal true) (exVal .red) : Set ExState1)
    :=
    by rw [exDiscreteSys1_steadyStateSets.1]; exact Set.mem_singleton _
  have hs2 :
      ExState1.s1 ∈ (exDiscreteSys1.steadyStateSet (exVal false) (exVal .blue) : Set ExState1) :=
    by rw [exDiscreteSys1_steadyStateSets.2.2.2.2.1]; exact Set.mem_insert _ _
  refine ⟨M, ⟨⟨exVal true, exVal false, by simp⟩⟩, ⟨⟨exVal .red, exVal .blue, by simp⟩⟩,
    ⟨(exVal true, exVal .red), ⟨⟨.s2, hs1⟩⟩⟩,
    ⟨(exVal true, exVal .blue), ⟨fun ⟨_, hs⟩ ↦ by
      change _ ∈ (exDiscreteSys1.steadyStateSet (exVal true) (exVal .blue) : Set ExState1) at hs
      rw [exDiscreteSys1_steadyStateSets.2.1] at hs; exact hs⟩⟩,
    exVal true, exVal false, exVal .red, exVal .blue, ⟨.s2, hs1⟩, ⟨.s1, hs2⟩, ?_⟩
  intro h
  have hneq : exVal false ≠ (exVal true : (Box.ofSingle Bool ExColor).inVal) := by simp
  have hl : M.assign (exVal true) (exVal .red) ⟨.s2, hs1⟩ = DSQuot.mk exDiscreteSys1 := by
    dsimp only [M]
    exact ite_eq_left_iff.mpr fun h' ↦ absurd rfl h'
  have hr : M.assign (exVal false) (exVal .blue) ⟨.s1, hs2⟩ = DSQuot.mk FAlt := by
    dsimp only [M]
    exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hneq
  have hq : DSQuot.mk exDiscreteSys1 = DSQuot.mk FAlt := hl.symm.trans (h.trans hr)
  have hcount := congrArg (fun q : DSQuot (Box.ofSingle Bool ExColor) ↦
    q.steadyStateCount (exVal true) (exVal .red)) hq
  simp only [DSQuot.steadyStateCount_mk, exDiscreteSys1_steadyStateCounts.1] at hcount
  have hAlt : FAlt.steadyStateCount (exVal true) (exVal .red) = 0 := by
    rw [DiscreteSystem.steadyStateCount_eq_encard]
    have hset : FAlt.steadyStateSet (exVal true) (exVal .red) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro s hs
      have hmem : FAlt.readout s = exVal .red :=
        ((DiscreteSystem.mem_steadyStateSet FAlt (exVal true) (exVal .red) s).mp hs).1
      have hcol := congrArg (typeProdSingleEquiv ExColor) hmem
      have hgr : typeProdSingleEquiv ExColor (FAlt.readout s) =
          cond (s : Bool) ExColor.green ExColor.blue := by
        change typeProdSingleEquiv ExColor
          ((typeProdSingleEquiv ExColor).symm (cond (s : Bool) ExColor.green ExColor.blue)) = _
        exact typeProdSingleEquiv_exVal _
      rw [hgr, typeProdSingleEquiv_exVal] at hcol
      cases (s : Bool) <;> exact ExColor.noConfusion hcol
    rw [hset, Set.encard_empty]
  rw [hAlt] at hcount
  exact one_ne_zero hcount

end Papers.arxiv_1512_00802
