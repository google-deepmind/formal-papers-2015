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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_1512_00802.ContinuousSystems
public import Papers.arxiv_1512_00802.MeasurableSteadyStates

/-!
# Measurable Embeddings of Discrete Systems and Continuous Euler Approximation

Formalizes the two measurable-system embedding remarks from David I. Spivak, *The steady states of
coupled dynamical systems compose according to matrix arithmetic* (`arXiv:1512.00802v2`), proved
under standard Lean axioms:

1. **Countable discrete systems as measurable systems** (Remark 2.14, `DS--Invariant.tex:706-710`):
   `DiscreteSystem.toMeasurableSystem` equips a countable-port, countable-state `DiscreteSystem`
   with the discrete σ-algebra `⊤` and counting measure `Measure.count`, preserving steady-state
   measures (`steadyStateMeasure_toMeasurableSystem`) and wiring (`toMeasurableSystemWireIso`).
2. **Euler `ε`-approximation into `MS`** (Remark 4.27, `DS--Invariant.tex:2180-2184`):
   `eucToCSMeas` sends each Euclidean space `ℝⁿ` to its Borel countably-separated measurable space;
   `ContinuousSystem.eulerApproxMS` pairs Euler `ε`-approximation with Lebesgue `volume`;
   `ContinuousSystem.IsometricIso`, `CSIsoQuot`, and `CSIsoFunctor` quotient continuous systems by
   linear isometries (`LinearIsometryEquiv`, preserving the canonical volume form); and
   `appxMSNatTrans : CSIsoFunctor ⟶ Box.mapFunctor eucToCSMeas ⋙ MSFunctor` is a monoidal
   natural transformation (`instIsMonoidalAppxMSNatTrans`).

## Main declarations

- `Papers.arxiv_1512_00802.DiscreteSystem.toMeasurableSystem`
- `Papers.arxiv_1512_00802.DiscreteSystem.steadyStateMeasure_toMeasurableSystem`
- `Papers.arxiv_1512_00802.wiringDiagramOfCountable`
- `Papers.arxiv_1512_00802.DiscreteSystem.toMeasurableSystemWireIso`
- `Papers.arxiv_1512_00802.eucToCSMeas`
- `Papers.arxiv_1512_00802.ContinuousSystem.eulerApproxMS`
- `Papers.arxiv_1512_00802.ContinuousSystem.eulerApproxMS_steadyStateSet`
- `Papers.arxiv_1512_00802.ContinuousSystem.eulerApproxMSWireIso`
- `Papers.arxiv_1512_00802.ContinuousSystem.IsometricIso`
- `Papers.arxiv_1512_00802.CSIsoQuot`, `Papers.arxiv_1512_00802.CSIsoFunctor`
- `Papers.arxiv_1512_00802.appxMSMap`, `Papers.arxiv_1512_00802.appxMSNatTrans`
- `Papers.arxiv_1512_00802.instIsMonoidalAppxMSNatTrans`
- `Papers.arxiv_1512_00802.eulerApproxMS_scaling_not_measurePreserving`

## Source correspondence

- Remark 2.14 (`DS--Invariant.tex:706-710`): `DiscreteSystem.toMeasurableSystem`,
  `steadyStateMeasure_toMeasurableSystem`, `wiringDiagramOfCountable`,
  `DiscreteSystem.toMeasurableSystemWireIso`.
- Remark 4.27 (`DS--Invariant.tex:2180-2184`): `eucToCSMeas`, `ContinuousSystem.eulerApproxMS`,
  `eulerApproxMS_steadyStateSet`, `ContinuousSystem.IsometricIso`, `CSIsoFunctor`,
  `appxMSNatTrans`, `instIsMonoidalAppxMSNatTrans`.

## Formalization notes

Because `ContinuousSystem.Iso` in `ContinuousSystems.lean` allows arbitrary linear equivalences
`≃ₗ[ℝ]`, a non-isometric scaling `s ↦ 2 • s` preserves `ContinuousSystem.Iso` while rescaling
Lebesgue `volume` by `2⁻¹` (`eulerApproxMS_scaling_not_measurePreserving`). Restricting
symmetries to linear isometries (`ContinuousSystem.IsometricIso` / `CSIsoFunctor`, matching the
oriented Euclidean volume form in Remark 4.27, `DS--Invariant.tex:2180-2184`) yields the monoidal
natural transformation `appxMSNatTrans : CSIsoFunctor ⟶ Box.mapFunctor eucToCSMeas ⋙ MSFunctor`.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory MeasureTheory
open TypedFinSet (inlPort inrPort mapPortEquiv sumCases emptyElim)
open WiringDiagram (inHom outHom)

universe w

/-! ### 1. Countable Discrete Systems as Measurable Systems (`DS--Invariant.tex:706-710`) -/

section DiscreteToMeasurable

lemma csMeas_ofCountable_congr {α β : Type w} (hα : Countable α) (hβ : Countable β)
    (h : α = β) : @CSMeasCat.ofCountable α hα = @CSMeasCat.ofCountable β hβ := by
  subst h; rfl

/-- Lift a countable-port, countable-state discrete dynamical system to a measurable dynamical
system via the discrete σ-algebra `⊤` and counting measure `Measure.count`
(Remark 2.14, `DS--Invariant.tex:706-710`). -/
@[expose] noncomputable def DiscreteSystem.toMeasurableSystem {X : Box (Type w)}
    (hIn : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOut : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (F : DiscreteSystem X) [Countable F.State] :
    MeasurableSystem (MeasurableSystem.boxOfCountable X hIn hOut) where
  State := F.State
  meas := ⊤
  countablySeparated := countablySeparated_top_of_countable F.State
  measure :=
    let : MeasurableSpace F.State := ⊤
    Measure.count
  sFinite := by
    let : MeasurableSpace F.State := ⊤
    have : MeasurableSpace.CountablySeparated F.State :=
      countablySeparated_top_of_countable F.State
    have : MeasurableSingletonClass F.State :=
      MeasurableSpace.measurableSingletonClass_of_countablySeparated
    infer_instance
  readout := (F.readout : F.State → csMeasBoxOut (MeasurableSystem.boxOfCountable X hIn hOut))
  measurable_readout := by
    let : MeasurableSpace F.State := ⊤
    intro s _; exact (Set.to_countable _).measurableSet
  update :=
    (F.update : csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut) × F.State → F.State)
  measurable_update := by
    let : MeasurableSpace F.State := ⊤
    have : MeasurableSpace.CountablySeparated
        (csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut) × F.State) :=
      countablySeparated_prod _ _
    have : MeasurableSingletonClass
        (csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut) × F.State) :=
      MeasurableSpace.measurableSingletonClass_of_countablySeparated
    have : Countable (csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut)) := by
      have : ∀ p : ((MeasurableSystem.boxOfCountable X hIn hOut).map csMeasCarrier).inp.ports,
          Countable
            (((MeasurableSystem.boxOfCountable X hIn hOut).map csMeasCarrier).inp.typeOf p) :=
        hIn
      infer_instance
    have : Countable (csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut) × F.State) :=
      inferInstance
    intro s _
    exact (Set.to_countable _).measurableSet

@[simp]
lemma DiscreteSystem.toMeasurableSystem_steadyStateSet {X : Box (Type w)}
    (hIn : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOut : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (F : DiscreteSystem X) [Countable F.State]
    (a : csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut))
    (b : csMeasBoxOut (MeasurableSystem.boxOfCountable X hIn hOut)) :
    (F.toMeasurableSystem hIn hOut).steadyStateSet a b =
      (F.steadyStateSet (a : X.inVal) (b : X.outVal) : Set F.State) := by
  let a' : X.inVal := a
  let b' : X.outVal := b
  ext s
  rw [@MeasurableSystem.mem_steadyStateSet (MeasurableSystem.boxOfCountable X hIn hOut)]
  change (F.readout s = b' ∧ F.update (a', s) = s) ↔ s ∈ F.steadyStateSet a' b'
  exact (@DiscreteSystem.mem_steadyStateSet X F a' b' s).symm

/-- The steady-state measure of `F.toMeasurableSystem` equals the `ENNReal` cardinality of
the discrete steady-state set (Remark 2.14, `DS--Invariant.tex:706-710`). -/
theorem DiscreteSystem.steadyStateMeasure_toMeasurableSystem {X : Box (Type w)}
    (hIn : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOut : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (F : DiscreteSystem X) [Countable F.State]
    (a : csMeasBoxIn (MeasurableSystem.boxOfCountable X hIn hOut))
    (b : csMeasBoxOut (MeasurableSystem.boxOfCountable X hIn hOut)) :
    (F.toMeasurableSystem hIn hOut).steadyStateMeasure a b =
      (F.steadyStateCount (a : X.inVal) (b : X.outVal)).toENNReal := by
  let : MeasurableSpace F.State := ⊤
  have : MeasurableSpace.CountablySeparated F.State :=
    countablySeparated_top_of_countable F.State
  have : MeasurableSingletonClass F.State :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  let a' : X.inVal := a
  let b' : X.outVal := b
  rw [@MeasurableSystem.steadyStateMeasure_def (MeasurableSystem.boxOfCountable X hIn hOut),
    DiscreteSystem.toMeasurableSystem_steadyStateSet]
  change (Measure.count : Measure F.State) (F.steadyStateSet a' b') =
    (F.steadyStateCount a' b').toENNReal
  rw [@DiscreteSystem.steadyStateCount_eq_encard X F a' b',
    Measure.count_apply (Set.to_countable _).measurableSet, Set.encard]

/-- Lift a `Type`-wiring diagram between countable-port boxes to `Box CSMeasCat`. -/
@[expose] def wiringDiagramOfCountable {X Y : Box (Type w)}
    (hInX : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOutX : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (hInY : ∀ p : Y.inp.ports, Countable (Y.inp.typeOf p))
    (hOutY : ∀ q : Y.outp.ports, Countable (Y.outp.typeOf q))
    (φ : X ⟶ Y) :
    MeasurableSystem.boxOfCountable X hInX hOutX ⟶
      MeasurableSystem.boxOfCountable Y hInY hOutY :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (fun p : (MeasurableSystem.boxOfCountable X hInX hOutX).inp.ports ↦
        (inHom φ p : ((MeasurableSystem.boxOfCountable Y hInY hOutY).inp.sum
          (MeasurableSystem.boxOfCountable X hInX hOutX).outp).ports))
      fun p ↦
        sumCases
          (motive := fun q ↦ q = inHom φ p →
            ((MeasurableSystem.boxOfCountable Y hInY hOutY).inp.sum
              (MeasurableSystem.boxOfCountable X hInX hOutX).outp).typeOf q =
              (MeasurableSystem.boxOfCountable X hInX hOutX).inp.typeOf p)
          (fun q hq ↦ csMeas_ofCountable_congr (hInY q) (hInX p)
            (by have ht := (inHom φ).type_eq_apply p; rw [← hq] at ht; exact ht))
          (fun q hq ↦ csMeas_ofCountable_congr (hOutX q) (hInX p)
            (by have ht := (inHom φ).type_eq_apply p; rw [← hq] at ht; exact ht))
          (inHom φ p) rfl)
    (TypedFinSetHom.of
      (fun q : (MeasurableSystem.boxOfCountable Y hInY hOutY).outp.ports ↦
        (outHom φ q : (MeasurableSystem.boxOfCountable X hInX hOutX).outp.ports))
      fun q ↦
        csMeas_ofCountable_congr (hOutX (outHom φ q)) (hOutY q) ((outHom φ).type_eq_apply q))

private lemma csMeasVoutp_ofCountable {X Y : Box (Type w)}
    (hInX : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOutX : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (hInY : ∀ p : Y.inp.ports, Countable (Y.inp.typeOf p))
    (hOutY : ∀ q : Y.outp.ports, Countable (Y.outp.typeOf q))
    (φ : X ⟶ Y) (x : X.outVal) :
    csMeasVoutp (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) x = voutp φ x := by
  funext q
  obtain ⟨q0, rfl⟩ :=
    (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable Y hInY hOutY).outp).surjective q
  let q' : Y.outp.ports := q0
  rw [csMeasVoutp_def]
  have hout : outHom (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) q0 = outHom φ q' := by
    dsimp only [wiringDiagramOfCountable]
    erw [WiringDiagram.outHom_mkHom, TypedFinSetHom.of_apply]
  have hm : outHom ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier)
      (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable Y hInY hOutY).outp q0) =
      mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable X hInX hOutX).outp
        (outHom φ q') := by
    rw [WiringDiagram.outHom_map, TypedFinSetHom.map_apply]
    exact congrArg _ hout
  refine (voutp_apply_of_eq
    ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier) x _ hm ?_).trans ?_
  · exact (outHom φ).type_eq_apply q'
  · have hR := voutp_apply_of_eq φ x q' rfl ((outHom φ).type_eq_apply q')
    exact hR.symm

private lemma csMeasVinp_ofCountable {X Y : Box (Type w)}
    (hInX : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOutX : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (hInY : ∀ p : Y.inp.ports, Countable (Y.inp.typeOf p))
    (hOutY : ∀ q : Y.outp.ports, Countable (Y.outp.typeOf q))
    (φ : X ⟶ Y) (y : Y.inVal) (x : X.outVal) :
    csMeasVinp (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) (y, x) = vinp φ (y, x) := by
  funext p
  obtain ⟨p0, rfl⟩ :=
    (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable X hInX hOutX).inp).surjective p
  let p' : X.inp.ports := p0
  rw [csMeasVinp_def]
  have hin : inHom (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) p0 = inHom φ p' := by
    dsimp only [wiringDiagramOfCountable]
    erw [WiringDiagram.inHom_mkHom, TypedFinSetHom.of_apply]
  refine sumCases
    (motive := fun q ↦ q = inHom φ p' →
      vinp ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier) (y, x)
          (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable X hInX hOutX).inp p0) =
        vinp φ (y, x) p')
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) (inHom φ p') rfl
  · let q0 : (MeasurableSystem.boxOfCountable Y hInY hOutY).inp.ports := q
    have hq' : inHom (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) p0 =
        @inlPort CSMeasCat (MeasurableSystem.boxOfCountable Y hInY hOutY).inp
          (MeasurableSystem.boxOfCountable X hInX hOutX).outp q0 :=
      hin.trans hq.symm
    have hm : inHom ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier)
        (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable X hInX hOutX).inp p0) =
        inlPort (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable Y hInY hOutY).inp q0)
      := by
      rw [WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply, hq',
        TypedFinSetHom.mapSumIso_inv_inlPort]
    have ht : Y.inp.typeOf q = X.inp.typeOf p' := by
      have ht0 := (inHom φ).type_eq_apply p'; rw [← hq] at ht0; exact ht0
    exact (vinp_apply_inlPort
      ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier) y x _ hm ht).trans
      (vinp_apply_inlPort φ y x p' hq.symm ht).symm
  · let q0 : (MeasurableSystem.boxOfCountable X hInX hOutX).outp.ports := q
    have hq' : inHom (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) p0 =
        @inrPort CSMeasCat (MeasurableSystem.boxOfCountable Y hInY hOutY).inp
          (MeasurableSystem.boxOfCountable X hInX hOutX).outp q0 :=
      hin.trans hq.symm
    have hm : inHom ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier)
        (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable X hInX hOutX).inp p0) =
        inrPort (mapPortEquiv csMeasCarrier (MeasurableSystem.boxOfCountable X hInX hOutX).outp q0)
      := by
      rw [WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply, hq',
        TypedFinSetHom.mapSumIso_inv_inrPort]
    have ht : X.outp.typeOf q = X.inp.typeOf p' := by
      have ht0 := (inHom φ).type_eq_apply p'; rw [← hq] at ht0; exact ht0
    exact (vinp_apply_inrPort
      ((wiringDiagramOfCountable hInX hOutX hInY hOutY φ).map csMeasCarrier) y x _ hm ht).trans
      (vinp_apply_inrPort φ y x p' hq.symm ht).symm

/-- Embedding countable discrete systems into `MeasurableSystem` commutes with wiring up to
`MeasurableSystem.Iso` (Remark 2.14, `DS--Invariant.tex:706-710`). -/
noncomputable def DiscreteSystem.toMeasurableSystemWireIso {X Y : Box (Type w)}
    (hInX : ∀ p : X.inp.ports, Countable (X.inp.typeOf p))
    (hOutX : ∀ q : X.outp.ports, Countable (X.outp.typeOf q))
    (hInY : ∀ p : Y.inp.ports, Countable (Y.inp.typeOf p))
    (hOutY : ∀ q : Y.outp.ports, Countable (Y.outp.typeOf q))
    (φ : X ⟶ Y) (F : DiscreteSystem X) (hS : Countable F.State) :
    let : Countable (F.wire φ).State := hS
    MeasurableSystem.Iso
      ((F.wire φ).toMeasurableSystem hInY hOutY)
      ((F.toMeasurableSystem hInX hOutX).wire
        (wiringDiagramOfCountable hInX hOutX hInY hOutY φ)) :=
  let : Countable (F.wire φ).State := hS
  { equiv :=
      { toEquiv := (Equiv.refl F.State : (F.wire φ).State ≃ F.State)
        measurable_toFun := by
          change @Measurable F.State F.State ⊤ ⊤ id
          exact measurable_id
        measurable_invFun := by
          change @Measurable F.State F.State ⊤ ⊤ id
          exact measurable_id }
    map_measure := Measure.map_id
    readout_eq := fun s ↦ (csMeasVoutp_ofCountable hInX hOutX hInY hOutY φ (F.readout s)).trans
      (DiscreteSystem.wire_readout φ F s).symm
    update_eq := fun y s ↦ by
      let s' : F.State := s
      change F.update
          (csMeasVinp (wiringDiagramOfCountable hInX hOutX hInY hOutY φ) (y, F.readout s'), s') =
        F.update (vinp φ (y, F.readout s'), s')
      exact congrArg (fun x ↦ F.update (x, s'))
        (csMeasVinp_ofCountable hInX hOutX hInY hOutY φ y (F.readout s')) }

end DiscreteToMeasurable

/-! ### 2. Euler `ε`-Approximation into `MS` (`DS--Invariant.tex:2180-2184`) -/

section ContinuousToMeasurable

/-- Underlying countably-separated Borel measurable space functor `U : Euc → CSMeas`
(Remark 4.27, `DS--Invariant.tex:2180-2184`). -/
@[expose] def eucToCSMeas (E : EucObj) : CSMeasCat.{0} :=
  @CSMeasCat.of (eucCarrier E) inferInstance
    (countablySeparated_of_secondCountable_t2 (eucCarrier E))

private abbrev eucPortPi (P : TypedFinSet EucObj) : Type :=
  ∀ q : P.ports, eucCarrier (P.typeOf q)

private noncomputable def eucTypeProdHomeo (P : TypedFinSet EucObj) :
    TypeProd (P.map eucCarrier) ≃ₜ eucPortPi P where
  toFun x q := x (mapPortEquiv eucCarrier P q)
  invFun y p := y p
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun q ↦ continuous_apply (mapPortEquiv eucCarrier P q)
  continuous_invFun := continuous_pi fun p ↦ continuous_apply p

private def csMeasToEucPortPi (P : TypedFinSet EucObj) :
    TypeProd ((P.map eucToCSMeas).map csMeasCarrier) → eucPortPi P :=
  fun x q ↦ x (mapPortEquiv csMeasCarrier (P.map eucToCSMeas) (mapPortEquiv eucToCSMeas P q))

private lemma measurable_csMeasToEucPortPi (P : TypedFinSet EucObj) :
    let : MeasurableSpace (eucPortPi P) := MeasurableSpace.pi
    Measurable (csMeasToEucPortPi P) := by
  let : MeasurableSpace (eucPortPi P) := MeasurableSpace.pi
  exact measurable_pi_iff.mpr fun q ↦
    measurable_pi_apply
      (mapPortEquiv csMeasCarrier (P.map eucToCSMeas) (mapPortEquiv eucToCSMeas P q))

/-- Convert output values on `X.map eucToCSMeas` to `eucBoxOut X`. -/
@[expose] def csMeasBoxOutToEuc {X : Box EucObj} :
    csMeasBoxOut (X.map eucToCSMeas) → eucBoxOut X :=
  fun y p ↦ y p

/-- Convert output values on `X` to `csMeasBoxOut (X.map eucToCSMeas)`. -/
@[expose] def eucToCsMeasBoxOut {X : Box EucObj} :
    eucBoxOut X → csMeasBoxOut (X.map eucToCSMeas) :=
  fun y p ↦ y p

/-- Convert input values on `X.map eucToCSMeas` to `eucBoxIn X`. -/
@[expose] def csMeasBoxInToEuc {X : Box EucObj} :
    csMeasBoxIn (X.map eucToCSMeas) → eucBoxIn X :=
  fun x p ↦ x p

/-- Convert input values on `X` to `csMeasBoxIn (X.map eucToCSMeas)`. -/
@[expose] def eucToCsMeasBoxIn {X : Box EucObj} :
    eucBoxIn X → csMeasBoxIn (X.map eucToCSMeas) :=
  fun x p ↦ x p

/-- Euler `ε`-approximation `Appx_ε(F) ∈ MS(X.map eucToCSMeas)` equipped with the canonical
Euclidean Lebesgue measure `volume` (`DS--Invariant.tex:2180-2184`). -/
@[expose] noncomputable def ContinuousSystem.eulerApproxMS {X : Box EucObj} (ε : ℝ)
    (F : ContinuousSystem X) : MeasurableSystem (X.map eucToCSMeas) where
  State := eucCarrier F.State
  meas := inferInstance
  countablySeparated := countablySeparated_of_secondCountable_t2 (eucCarrier F.State)
  measure := (volume : Measure (eucCarrier F.State))
  sFinite := inferInstance
  readout s := eucToCsMeasBoxOut (F.readout s)
  measurable_readout := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    obtain ⟨p1, rfl⟩ := (mapPortEquiv csMeasCarrier (X.map eucToCSMeas).outp).surjective p
    obtain ⟨q, rfl⟩ := (mapPortEquiv eucToCSMeas X.outp).surjective p1
    have hq : Continuous fun s : eucCarrier F.State ↦
        (F.readout s (mapPortEquiv eucCarrier X.outp q) : eucCarrier (X.outp.typeOf q)) :=
      (continuous_apply (mapPortEquiv eucCarrier X.outp q)).comp F.smooth_readout.continuous
    exact @Continuous.measurable (eucCarrier F.State) (eucCarrier (X.outp.typeOf q))
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance _ hq
  update p := p.2 + ε • F.dynamics (csMeasBoxInToEuc p.1, p.2)
  measurable_update := by
    let : MeasurableSpace (eucPortPi X.inp) := MeasurableSpace.pi
    have : BorelSpace (eucPortPi X.inp) := Pi.borelSpace
    have hc : Continuous fun p : eucPortPi X.inp × eucCarrier F.State ↦
        p.2 + ε • F.dynamics ((eucTypeProdHomeo X.inp).symm p.1, p.2) :=
      continuous_snd.add ((continuous_const (y := ε)).smul
        (F.smooth_dynamics.continuous.comp
          (((eucTypeProdHomeo X.inp).symm.continuous.comp continuous_fst).prodMk continuous_snd)))
    exact hc.measurable.comp
      (((measurable_csMeasToEucPortPi X.inp).comp measurable_fst).prodMk measurable_snd)

@[simp] lemma ContinuousSystem.eulerApproxMS_State {X : Box EucObj} (ε : ℝ)
    (F : ContinuousSystem X) :
    (F.eulerApproxMS ε).State = eucCarrier F.State := by rfl

@[simp] lemma ContinuousSystem.eulerApproxMS_readout {X : Box EucObj} (ε : ℝ)
    (F : ContinuousSystem X) (s : (F.eulerApproxMS ε).State) :
    (F.eulerApproxMS ε).readout s = eucToCsMeasBoxOut (F.readout (s : eucCarrier F.State)) := by rfl

lemma ContinuousSystem.eulerApproxMS_update {X : Box EucObj} (ε : ℝ)
    (F : ContinuousSystem X) (p : csMeasBoxIn (X.map eucToCSMeas) × (F.eulerApproxMS ε).State) :
    let s : eucCarrier F.State := p.2
    ((F.eulerApproxMS ε).update p : eucCarrier F.State) =
      s + ε • F.dynamics (csMeasBoxInToEuc p.1, s) := by rfl

@[simp] lemma ContinuousSystem.eulerApproxMS_measure {X : Box EucObj} (ε : ℝ)
    (F : ContinuousSystem X) :
    (F.eulerApproxMS ε).measure = (volume : Measure (eucCarrier F.State)) := by rfl

/-- For every `ε ≠ 0`, `F.eulerApproxMS ε` has the same `(a, b)`-steady-state set as `F`. -/
theorem ContinuousSystem.eulerApproxMS_steadyStateSet {X : Box EucObj} {ε : ℝ} (hε : ε ≠ 0)
    (F : ContinuousSystem X) (a : csMeasBoxIn (X.map eucToCSMeas))
    (b : csMeasBoxOut (X.map eucToCSMeas)) :
    (F.eulerApproxMS ε).steadyStateSet a b =
      F.steadyStateSet (csMeasBoxInToEuc a) (csMeasBoxOutToEuc b) := by
  ext s
  rw [@MeasurableSystem.mem_steadyStateSet (X.map eucToCSMeas)]
  let s' : eucCarrier F.State := s
  change (eucToCsMeasBoxOut (F.readout s') = b ∧
      s' + ε • F.dynamics (csMeasBoxInToEuc a, s') = s') ↔
    s' ∈ F.steadyStateSet (csMeasBoxInToEuc a) (csMeasBoxOutToEuc b)
  rw [ContinuousSystem.mem_steadyStateSet, add_eq_left, smul_eq_zero, or_iff_right hε]
  rfl

/-- Corollary for `0 < ε`: `F.eulerApproxMS ε` preserves steady-state sets. -/
theorem ContinuousSystem.eulerApproxMS_steadyStateSet_of_pos {X : Box EucObj} {ε : ℝ}
    (hε : 0 < ε) (F : ContinuousSystem X) (a : csMeasBoxIn (X.map eucToCSMeas))
    (b : csMeasBoxOut (X.map eucToCSMeas)) :
    (F.eulerApproxMS ε).steadyStateSet a b =
      F.steadyStateSet (csMeasBoxInToEuc a) (csMeasBoxOutToEuc b) :=
  F.eulerApproxMS_steadyStateSet hε.ne' a b

private lemma csMeasVoutp_eucToCSMeas {X Y : Box EucObj} (φ : X ⟶ Y) (x : eucBoxOut X) :
    csMeasVoutp (φ.map eucToCSMeas) (eucToCsMeasBoxOut x) =
      eucToCsMeasBoxOut (voutp (φ.map eucCarrier) x) := by
  funext q
  obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier Y.outp).surjective q
  rw [csMeasVoutp_def]
  have hm : outHom ((φ.map eucToCSMeas).map csMeasCarrier)
      (mapPortEquiv csMeasCarrier (Y.map eucToCSMeas).outp (mapPortEquiv eucToCSMeas Y.outp q)) =
      mapPortEquiv csMeasCarrier (X.map eucToCSMeas).outp
        (mapPortEquiv eucToCSMeas X.outp (outHom φ q)) := by
    simp
  have ht1 : ((X.map eucToCSMeas).map csMeasCarrier).outp.typeOf
      (mapPortEquiv csMeasCarrier (X.map eucToCSMeas).outp
        (mapPortEquiv eucToCSMeas X.outp (outHom φ q))) =
      ((Y.map eucToCSMeas).map csMeasCarrier).outp.typeOf
        (mapPortEquiv csMeasCarrier (Y.map eucToCSMeas).outp
          (mapPortEquiv eucToCSMeas Y.outp q)) :=
    congrArg eucCarrier ((outHom φ).type_eq_apply q)
  have hL := voutp_apply_of_eq ((φ.map eucToCSMeas).map csMeasCarrier) (eucToCsMeasBoxOut x)
    (mapPortEquiv csMeasCarrier (Y.map eucToCSMeas).outp (mapPortEquiv eucToCSMeas Y.outp q))
    hm ht1
  have hm2 : outHom (φ.map eucCarrier) (mapPortEquiv eucCarrier Y.outp q) =
      mapPortEquiv eucCarrier X.outp (outHom φ q) := by
    simp
  have ht2 : (X.map eucCarrier).outp.typeOf (mapPortEquiv eucCarrier X.outp (outHom φ q)) =
      (Y.map eucCarrier).outp.typeOf (mapPortEquiv eucCarrier Y.outp q) :=
    congrArg eucCarrier ((outHom φ).type_eq_apply q)
  have hR := voutp_apply_of_eq (φ.map eucCarrier) x (mapPortEquiv eucCarrier Y.outp q) hm2 ht2
  exact hL.trans hR.symm

private lemma csMeasVinp_eucToCSMeas {X Y : Box EucObj} (φ : X ⟶ Y)
    (y : csMeasBoxIn (Y.map eucToCSMeas)) (x : eucBoxOut X) :
    csMeasBoxInToEuc (csMeasVinp (φ.map eucToCSMeas) (y, eucToCsMeasBoxOut x)) =
      vinp (φ.map eucCarrier) (csMeasBoxInToEuc y, x) := by
  funext p
  obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X.inp).surjective p
  change csMeasVinp (φ.map eucToCSMeas) (y, eucToCsMeasBoxOut x) _ = _
  rw [csMeasVinp_def]
  refine sumCases
    (motive := fun q ↦ q = inHom φ p →
      vinp ((φ.map eucToCSMeas).map csMeasCarrier) (y, eucToCsMeasBoxOut x)
          (mapPortEquiv csMeasCarrier (X.map eucToCSMeas).inp (mapPortEquiv eucToCSMeas X.inp p)) =
        vinp (φ.map eucCarrier) (csMeasBoxInToEuc y, x) (mapPortEquiv eucCarrier X.inp p))
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) (inHom φ p) rfl
  · have ht : eucCarrier (Y.inp.typeOf q) = eucCarrier (X.inp.typeOf p) := by
      have ht0 := (inHom φ).type_eq_apply p; rw [← hq] at ht0; exact congrArg eucCarrier ht0
    have hm1 : inHom ((φ.map eucToCSMeas).map csMeasCarrier)
        (mapPortEquiv csMeasCarrier (X.map eucToCSMeas).inp (mapPortEquiv eucToCSMeas X.inp p)) =
        inlPort (mapPortEquiv csMeasCarrier (Y.map eucToCSMeas).inp
          (mapPortEquiv eucToCSMeas Y.inp q)) := by
      simp [← hq]
    have hm2 : inHom (φ.map eucCarrier) (mapPortEquiv eucCarrier X.inp p) =
        inlPort (mapPortEquiv eucCarrier Y.inp q) := by
      simp [← hq]
    exact (vinp_apply_inlPort ((φ.map eucToCSMeas).map csMeasCarrier) y
        (eucToCsMeasBoxOut x) _ hm1 ht).trans
      (vinp_apply_inlPort (φ.map eucCarrier) (csMeasBoxInToEuc y) x _ hm2 ht).symm
  · have ht : eucCarrier (X.outp.typeOf q) = eucCarrier (X.inp.typeOf p) := by
      have ht0 := (inHom φ).type_eq_apply p; rw [← hq] at ht0; exact congrArg eucCarrier ht0
    have hm1 : inHom ((φ.map eucToCSMeas).map csMeasCarrier)
        (mapPortEquiv csMeasCarrier (X.map eucToCSMeas).inp (mapPortEquiv eucToCSMeas X.inp p)) =
        inrPort (mapPortEquiv csMeasCarrier (X.map eucToCSMeas).outp
          (mapPortEquiv eucToCSMeas X.outp q)) := by
      simp [← hq]
    have hm2 : inHom (φ.map eucCarrier) (mapPortEquiv eucCarrier X.inp p) =
        inrPort (mapPortEquiv eucCarrier X.outp q) := by
      simp [← hq]
    exact (vinp_apply_inrPort ((φ.map eucToCSMeas).map csMeasCarrier) y
        (eucToCsMeasBoxOut x) _ hm1 ht).trans
      (vinp_apply_inrPort (φ.map eucCarrier) (csMeasBoxInToEuc y) x _ hm2 ht).symm

/-- Wiring commutes with `eulerApproxMS` up to `MeasurableSystem.Iso`. -/
noncomputable def ContinuousSystem.eulerApproxMSWireIso {X Y : Box EucObj} (ε : ℝ) (φ : X ⟶ Y)
    (F : ContinuousSystem X) :
    MeasurableSystem.Iso ((F.wire φ).eulerApproxMS ε)
      ((F.eulerApproxMS ε).wire (φ.map eucToCSMeas)) where
  equiv :=
    { toEquiv := (Equiv.refl (eucCarrier F.State) :
        ((F.wire φ).eulerApproxMS ε).State ≃ ((F.eulerApproxMS ε).wire (φ.map eucToCSMeas)).State)
      measurable_toFun := by
        change @Measurable (eucCarrier F.State) (eucCarrier F.State) inferInstance inferInstance id
        exact measurable_id
      measurable_invFun := by
        change @Measurable (eucCarrier F.State) (eucCarrier F.State) inferInstance inferInstance id
        exact measurable_id }
  map_measure := Measure.map_id
  readout_eq s := by
    let s' : eucCarrier F.State := s
    change csMeasVoutp (φ.map eucToCSMeas) (eucToCsMeasBoxOut (F.readout s')) =
      eucToCsMeasBoxOut ((F.wire φ).readout s')
    exact (csMeasVoutp_eucToCSMeas φ (F.readout s')).trans
      (congrArg eucToCsMeasBoxOut (ContinuousSystem.wire_readout φ F s')).symm
  update_eq y s := by
    let s' : eucCarrier F.State := s
    have hvin := csMeasVinp_eucToCSMeas φ y (F.readout s')
    change s' + ε • F.dynamics
        (csMeasBoxInToEuc (csMeasVinp (φ.map eucToCSMeas) (y, eucToCsMeasBoxOut (F.readout s'))),
          s') =
      s' + ε • F.dynamics (vinp (φ.map eucCarrier) (csMeasBoxInToEuc y, F.readout s'), s')
    exact congrArg (fun u ↦ s' + ε • F.dynamics (u, s')) hvin

/-- Isometric isomorphism between continuous systems `F₁` and `F₂`: a linear isometry
equivalence commuting with readout and dynamics (preserving Euclidean volume). -/
structure ContinuousSystem.IsometricIso {X : Box EucObj} (F₁ F₂ : ContinuousSystem X) where
  /-- Linear isometry equivalence between state spaces. -/
  equiv : eucCarrier F₁.State ≃ₗᵢ[ℝ] eucCarrier F₂.State
  /-- Compatibility with readout maps. -/
  readout_eq : ∀ s, F₂.readout (equiv s) = F₁.readout s
  /-- Compatibility with dynamics. -/
  dynamics_eq : ∀ a s, F₂.dynamics (a, equiv s) = equiv (F₁.dynamics (a, s))

namespace ContinuousSystem.IsometricIso

/-- Forget the isometry condition to obtain an ordinary `ContinuousSystem.Iso`. -/
noncomputable def toIso {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : IsometricIso F₁ F₂) :
    ContinuousSystem.Iso F₁ F₂ where
  equiv := e.equiv.toLinearEquiv
  readout_eq := e.readout_eq
  dynamics_eq := e.dynamics_eq

/-- Identity isometric isomorphism. -/
noncomputable def refl {X : Box EucObj} (F : ContinuousSystem X) : IsometricIso F F where
  equiv := LinearIsometryEquiv.refl ℝ (eucCarrier F.State)
  readout_eq _ := rfl
  dynamics_eq _ _ := rfl

/-- Inverse isometric isomorphism. -/
noncomputable def symm {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : IsometricIso F₁ F₂) :
    IsometricIso F₂ F₁ where
  equiv := e.equiv.symm
  readout_eq s := by rw [← e.readout_eq (e.equiv.symm s), e.equiv.apply_symm_apply]
  dynamics_eq a s := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply, ← e.dynamics_eq, e.equiv.apply_symm_apply]

/-- Composition of isometric isomorphisms. -/
noncomputable def trans {X : Box EucObj} {F₁ F₂ F₃ : ContinuousSystem X}
    (e₁ : IsometricIso F₁ F₂) (e₂ : IsometricIso F₂ F₃) : IsometricIso F₁ F₃ where
  equiv := e₁.equiv.trans e₂.equiv
  readout_eq s := by simp [e₂.readout_eq, e₁.readout_eq]
  dynamics_eq a s := by simp [e₂.dynamics_eq, e₁.dynamics_eq]

/-- Isometric isomorphism induced by wiring both sides along `φ : X ⟶ Y`. -/
noncomputable def wire {X Y : Box EucObj} (φ : X ⟶ Y) {F₁ F₂ : ContinuousSystem X}
    (e : IsometricIso F₁ F₂) : IsometricIso (F₁.wire φ) (F₂.wire φ) where
  equiv := e.equiv
  readout_eq s := congrArg (voutp (φ.map eucCarrier)) (e.readout_eq s)
  dynamics_eq y s := by
    let s' : eucCarrier F₁.State := s
    change F₂.dynamics (vinp (φ.map eucCarrier) (y, F₂.readout (e.equiv s')), e.equiv s') =
      e.equiv (F₁.dynamics (vinp (φ.map eucCarrier) (y, F₁.readout s'), s'))
    rw [e.readout_eq, e.dynamics_eq]

private noncomputable def parIsomEquiv {n₁ m₁ n₂ m₂ : ℕ}
    (e₁ : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₁))
    (e₂ : EuclideanSpace ℝ (Fin n₂) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₂)) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m₁ + m₂)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans <|
    (PiLp.sumPiLpEquivProdLpPiLp 2 _).trans <|
      (LinearIsometryEquiv.withLpProdCongr 2 e₁ e₂).trans <|
        (PiLp.sumPiLpEquivProdLpPiLp 2 _).symm.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

private lemma parIsomEquiv_apply {n₁ m₁ n₂ m₂ : ℕ}
    (e₁ : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₁))
    (e₂ : EuclideanSpace ℝ (Fin n₂) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₂))
    (s₁ : EuclideanSpace ℝ (Fin n₁)) (s₂ : EuclideanSpace ℝ (Fin n₂)) :
    parIsomEquiv e₁ e₂ (EuclideanSpace.finAddEquivProd.symm (s₁, s₂)) =
      EuclideanSpace.finAddEquivProd.symm (e₁ s₁, e₂ s₂) := by
  let A := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := n₁) (n := n₂)).symm
  let B : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 _
  let D := LinearIsometryEquiv.withLpProdCongr 2 e₁ e₂
  let E : WithLp 2 (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m₁ ⊕ Fin m₂ ↦ ℝ)).symm
  let F := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := m₁) (n := m₂))
  have hin : (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n₁) (m := n₂)).symm (s₁, s₂) =
      A.symm (B.symm (WithLp.toLp 2 (s₁, s₂))) := rfl
  have hout : (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m₁) (m := m₂)).symm (e₁ s₁, e₂ s₂) =
      F (E (WithLp.toLp 2 (e₁ s₁, e₂ s₂))) := by
    apply F.symm_apply_eq.mp
    ext j
    simp [F, LinearIsometryEquiv.piLpCongrLeft_apply]
    rfl
  rw [hin, hout]
  change F (E (D (B (A (A.symm (B.symm (WithLp.toLp 2 (s₁, s₂)))))))) =
    F (E (WithLp.toLp 2 (e₁ s₁, e₂ s₂)))
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Isometric isomorphism induced by parallel composition of two isometric isomorphisms. -/
noncomputable def par {X₁ X₂ : Box EucObj}
    {F₁ G₁ : ContinuousSystem X₁} {F₂ G₂ : ContinuousSystem X₂}
    (e₁ : IsometricIso F₁ G₁) (e₂ : IsometricIso F₂ G₂) :
    IsometricIso (F₁.par F₂) (G₁.par G₂) where
  equiv := parIsomEquiv e₁.equiv e₂.equiv
  readout_eq s := by
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective
      (s : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)))
    have h1 := parIsomEquiv_apply e₁.equiv e₂.equiv s₁ s₂
    change (G₁.par G₂).readout (parIsomEquiv e₁.equiv e₂.equiv
        (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))) = _
    rw [h1, ContinuousSystem.par_readout, ContinuousSystem.par_readout,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      e₁.readout_eq, e₂.readout_eq]
  dynamics_eq a s := by
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (eucParInCLE X₁ X₂).symm.surjective a
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective
      (s : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)))
    have h1 := parIsomEquiv_apply e₁.equiv e₂.equiv s₁ s₂
    let uF : eucCarrier (F₁.par F₂).State := EuclideanSpace.finAddEquivProd.symm (s₁, s₂)
    let uG : eucCarrier (G₁.par G₂).State :=
      EuclideanSpace.finAddEquivProd.symm (e₁.equiv s₁, e₂.equiv s₂)
    have hdG : (G₁.par G₂).dynamics ((eucParInCLE X₁ X₂).symm (a₁, a₂), uG) =
        EuclideanSpace.finAddEquivProd.symm
          (G₁.dynamics (a₁, e₁.equiv s₁), G₂.dynamics (a₂, e₂.equiv s₂)) := by
      have hp := ContinuousSystem.par_dynamics G₁ G₂ ((eucParInCLE X₁ X₂).symm (a₁, a₂), uG)
      simp only [uG, ContinuousLinearEquiv.apply_symm_apply] at hp
      exact hp
    have hdF : (F₁.par F₂).dynamics ((eucParInCLE X₁ X₂).symm (a₁, a₂), uF) =
        EuclideanSpace.finAddEquivProd.symm (F₁.dynamics (a₁, s₁), F₂.dynamics (a₂, s₂)) := by
      have hp := ContinuousSystem.par_dynamics F₁ F₂ ((eucParInCLE X₁ X₂).symm (a₁, a₂), uF)
      simp only [uF, ContinuousLinearEquiv.apply_symm_apply] at hp
      exact hp
    change (G₁.par G₂).dynamics ((eucParInCLE X₁ X₂).symm (a₁, a₂),
        parIsomEquiv e₁.equiv e₂.equiv uF) =
      parIsomEquiv e₁.equiv e₂.equiv ((F₁.par F₂).dynamics
        ((eucParInCLE X₁ X₂).symm (a₁, a₂), uF))
    rw [show parIsomEquiv e₁.equiv e₂.equiv uF = uG from h1, hdG, hdF,
      e₁.dynamics_eq, e₂.dynamics_eq]
    exact (parIsomEquiv_apply e₁.equiv e₂.equiv _ _).symm

/-- Every isometric isomorphism induces an isomorphism of `eulerApproxMS` measurable systems. -/
noncomputable def eulerApproxMS {X : Box EucObj} (ε : ℝ)
    {F₁ F₂ : ContinuousSystem X} (e : IsometricIso F₁ F₂) :
    MeasurableSystem.Iso (F₁.eulerApproxMS ε) (F₂.eulerApproxMS ε) where
  equiv :=
    { toEquiv := (e.equiv.toEquiv : (F₁.eulerApproxMS ε).State ≃ (F₂.eulerApproxMS ε).State)
      measurable_toFun := by
        change @Measurable (eucCarrier F₁.State) (eucCarrier F₂.State) inferInstance inferInstance
          e.equiv
        exact e.equiv.continuous.measurable
      measurable_invFun := by
        change @Measurable (eucCarrier F₂.State) (eucCarrier F₁.State) inferInstance inferInstance
          e.equiv.symm
        exact e.equiv.symm.continuous.measurable }
  map_measure := (LinearIsometryEquiv.measurePreserving e.equiv).map_eq
  readout_eq s := by
    let s' : eucCarrier F₁.State := s
    change eucToCsMeasBoxOut (F₂.readout (e.equiv s')) = eucToCsMeasBoxOut (F₁.readout s')
    exact congrArg eucToCsMeasBoxOut (e.readout_eq s')
  update_eq a s := by
    let a' : eucBoxIn X := csMeasBoxInToEuc a
    let s' : eucCarrier F₁.State := s
    have hd := e.dynamics_eq a' s'
    change e.equiv s' + ε • F₂.dynamics (a', e.equiv s') =
      e.equiv (s' + ε • F₁.dynamics (a', s'))
    rw [hd, map_add, map_smul]

end ContinuousSystem.IsometricIso

private lemma eucCarrier_zero_eq (s : eucCarrier ⟨0⟩) : s = 0 :=
  (EuclideanSpace.equiv (Fin 0) ℝ).injective (funext fun k ↦ Fin.elim0 k)

/-- Setoid of linear-isometry equivalence classes on `ContinuousSystem X`. -/
@[expose] def isomSetoid (X : Box EucObj) : Setoid (ContinuousSystem X) where
  r F₁ F₂ := Nonempty (ContinuousSystem.IsometricIso F₁ F₂)
  iseqv :=
    { refl := fun F ↦ ⟨ContinuousSystem.IsometricIso.refl F⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Isomorphism classes of continuous systems modulo linear isometries (`LinearIsometryEquiv`). -/
@[expose] def CSIsoQuot (X : Box EucObj) : Type := Quotient (isomSetoid X)

namespace CSIsoQuot

/-- Quotient projection onto `CSIsoQuot X`. -/
@[expose] def mk {X : Box EucObj} (F : ContinuousSystem X) : CSIsoQuot X :=
  Quotient.mk (isomSetoid X) F

@[elab_as_elim] private lemma ind {X : Box EucObj} {motive : CSIsoQuot X → Prop}
    (h : ∀ F, motive (mk F)) (q : CSIsoQuot X) : motive q := Quotient.ind h q

/-- Existence of a representative in `CSIsoQuot`. -/
lemma exists_mk {X : Box EucObj} (q : CSIsoQuot X) : ∃ F, mk F = q :=
  ind (fun F ↦ ⟨F, rfl⟩) q

/-- Lift a linear-isometry-invariant map from `ContinuousSystem X` to `CSIsoQuot X`. -/
@[expose] def lift {X : Box EucObj} {α : Sort*} (f : ContinuousSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (ContinuousSystem.IsometricIso F₁ F₂) → f F₁ = f F₂) :
    CSIsoQuot X → α :=
  Quotient.lift f hf

@[simp] lemma lift_mk {X : Box EucObj} {α : Sort*} (f : ContinuousSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (ContinuousSystem.IsometricIso F₁ F₂) → f F₁ = f F₂)
    (F : ContinuousSystem X) : lift f hf (mk F) = f F := by rfl

lemma sound {X : Box EucObj} {F₁ F₂ : ContinuousSystem X}
    (e : ContinuousSystem.IsometricIso F₁ F₂) : mk F₁ = mk F₂ :=
  Quotient.sound ⟨e⟩

lemma mk_eq_iff {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} :
    mk F₁ = mk F₂ ↔ Nonempty (ContinuousSystem.IsometricIso F₁ F₂) :=
  Quotient.eq (r := isomSetoid X)

/-- Unit object in `CSIsoQuot (Box.closed EucObj)`. -/
@[expose] def unit : CSIsoQuot (Box.closed EucObj) := mk ContinuousSystem.unit

/-- Wiring action on `CSIsoQuot`. -/
@[expose] def wire {X Y : Box EucObj} (φ : X ⟶ Y) : CSIsoQuot X → CSIsoQuot Y :=
  Quotient.map (ContinuousSystem.wire φ) fun _ _ ⟨e⟩ ↦ ⟨e.wire φ⟩

/-- Parallel composition on `CSIsoQuot`. -/
@[expose] noncomputable def par {X₁ X₂ : Box EucObj} :
    CSIsoQuot X₁ → CSIsoQuot X₂ → CSIsoQuot (X₁.par X₂) :=
  Quotient.map₂ ContinuousSystem.par fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.par e₂⟩

@[simp] lemma wire_mk {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X) :
    wire φ (mk F) = mk (F.wire φ) := rfl
@[simp] lemma par_mk {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    par (mk F₁) (mk F₂) = mk (F₁.par F₂) := rfl
@[simp] lemma wire_id {X : Box EucObj} (q : CSIsoQuot X) : wire (𝟙 X) q = q :=
  ind (fun _ ↦ by simp) q
lemma wire_comp {X Y Z : Box EucObj} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : CSIsoQuot X) :
    wire ψ (wire φ q) = wire (φ ≫ ψ) q := ind (fun _ ↦ by simp [ContinuousSystem.wire_comp]) q
lemma wire_par {X₁ Y₁ X₂ Y₂ : Box EucObj} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (q₁ : CSIsoQuot X₁) (q₂ : CSIsoQuot X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par q₁ q₂) = par (wire φ₁ q₁) (wire φ₂ q₂) :=
  ind (fun _ ↦ ind (fun _ ↦ by simp [ContinuousSystem.wire_par]) q₂) q₁

end CSIsoQuot

private lemma finAddEquivProd_symm_eq {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (k : Fin (m + n)) :
    (EuclideanSpace.finAddEquivProd.symm (x, y)).ofLp k =
      Fin.addCases (fun i ↦ x.ofLp i) (fun j ↦ y.ofLp j) k := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := m) (n := n)).symm
  let E : EuclideanSpace ℝ (Fin m ⊕ Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 _
  let v : EuclideanSpace ℝ (Fin m ⊕ Fin n) := E.symm (WithLp.toLp 2 (x, y))
  have hL : L (L.symm v) = v := L.apply_symm_apply v
  have hk0 : (L.symm v).ofLp k = v.ofLp ((finSumFinEquiv (m := m) (n := n)).symm k) := by
    have h1 := congrFun (congrArg WithLp.ofLp hL) ((finSumFinEquiv (m := m) (n := n)).symm k)
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply] at h1
    exact h1
  have hval : (EuclideanSpace.finAddEquivProd.symm (x, y)).ofLp k = (L.symm v).ofLp k := rfl
  rw [hval, hk0]
  cases hk : (finSumFinEquiv (m := m) (n := n)).symm k with
  | inl i =>
    have hk' : k = Fin.castAdd n i := by
      have := congrArg (finSumFinEquiv (m := m) (n := n)) hk
      rw [Equiv.apply_symm_apply] at this; exact this
    subst hk'; simp [v, E, Fin.addCases]
  | inr j =>
    have hk' : k = Fin.natAdd m j := by
      have := congrArg (finSumFinEquiv (m := m) (n := n)) hk
      rw [Equiv.apply_symm_apply] at this; exact this
    subst hk'; simp [v, E, Fin.addCases]

private noncomputable def csIsomParAssoc {X Y Z : Box EucObj}
    (F₁ : ContinuousSystem X) (F₂ : ContinuousSystem Y) (F₃ : ContinuousSystem Z) :
    ContinuousSystem.IsometricIso (((F₁.par F₂).par F₃).wire (α_ X Y Z).hom)
      (F₁.par (F₂.par F₃)) :=
  let n₁ := F₁.State.dim
  let n₂ := F₂.State.dim
  let n₃ := F₃.State.dim
  let eqv : EuclideanSpace ℝ (Fin (n₁ + n₂ + n₃)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n₁ + (n₂ + n₃))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_assoc n₁ n₂ n₃))
  have heqv : ∀ s : EuclideanSpace ℝ (Fin (n₁ + n₂ + n₃)),
      eqv s = (ContinuousSystem.isoParAssoc F₁ F₂ F₃).equiv s := by
    intro s
    obtain ⟨⟨s₁₂, s₃⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective s
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective s₁₂
    have hiso := ContinuousSystem.isoParAssoc_equiv_apply F₁ F₂ F₃ s₁ s₂ s₃
    have hmain : eqv (EuclideanSpace.finAddEquivProd.symm
        (EuclideanSpace.finAddEquivProd.symm (s₁, s₂), s₃)) =
        EuclideanSpace.finAddEquivProd.symm
          (s₁, EuclideanSpace.finAddEquivProd.symm (s₂, s₃)) := by
      ext k
      change (eqv (EuclideanSpace.finAddEquivProd.symm
        (EuclideanSpace.finAddEquivProd.symm (s₁, s₂), s₃))).ofLp k =
        (EuclideanSpace.finAddEquivProd.symm
          (s₁, EuclideanSpace.finAddEquivProd.symm (s₂, s₃))).ofLp k
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        finAddEquivProd_symm_eq]
      refine Fin.addCases (fun i ↦ ?_) (fun jk ↦ ?_) k
      · have hcast : (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm (Fin.castAdd (n₂ + n₃) i) =
            Fin.castAdd n₃ (Fin.castAdd n₂ i) := by
          ext; simp [Fin.castAdd]
        rw [hcast, Fin.addCases_left, finAddEquivProd_symm_eq, Fin.addCases_left,
          finAddEquivProd_symm_eq, Fin.addCases_left]
      · refine Fin.addCases (fun j ↦ ?_) (fun k' ↦ ?_) jk
        · have hcast : (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm
              (Fin.natAdd n₁ (Fin.castAdd n₃ j)) =
              Fin.castAdd n₃ (Fin.natAdd n₁ j) := by
            ext; simp [Fin.natAdd, Fin.castAdd]
          rw [hcast, Fin.addCases_left, finAddEquivProd_symm_eq, Fin.addCases_right,
            finAddEquivProd_symm_eq, Fin.addCases_right, finAddEquivProd_symm_eq,
            Fin.addCases_left]
        · have hcast : (finCongr (Nat.add_assoc n₁ n₂ n₃)).symm
              (Fin.natAdd n₁ (Fin.natAdd n₂ k')) =
              Fin.natAdd (n₁ + n₂) k' := by
            ext; simp [Fin.natAdd, Nat.add_assoc]
          rw [hcast, Fin.addCases_right, finAddEquivProd_symm_eq, Fin.addCases_right,
            finAddEquivProd_symm_eq, Fin.addCases_right]
    exact hmain.trans hiso.symm
  { equiv := eqv
    readout_eq := fun s ↦ by
      let s' : EuclideanSpace ℝ (Fin (n₁ + n₂ + n₃)) := s
      exact (congrArg (F₁.par (F₂.par F₃)).readout (heqv s')).trans
        ((ContinuousSystem.isoParAssoc F₁ F₂ F₃).readout_eq s')
    dynamics_eq := fun a s ↦ by
      let s' : EuclideanSpace ℝ (Fin (n₁ + n₂ + n₃)) := s
      exact (congrArg (fun x ↦ (F₁.par (F₂.par F₃)).dynamics (a, x)) (heqv s')).trans <|
        ((ContinuousSystem.isoParAssoc F₁ F₂ F₃).dynamics_eq a s').trans
          (heqv _).symm }

private noncomputable def csIsomLeftUnit {X : Box EucObj} (F : ContinuousSystem X) :
    ContinuousSystem.IsometricIso ((ContinuousSystem.unit.par F).wire (λ_ X).hom) F :=
  let eqv : EuclideanSpace ℝ (Fin (0 + F.State.dim)) ≃ₗᵢ[ℝ] eucCarrier F.State :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.zero_add F.State.dim))
  have heqv : ∀ s : EuclideanSpace ℝ (Fin (0 + F.State.dim)),
      eqv s = (ContinuousSystem.isoLeftUnit F).equiv s := by
    intro s
    obtain ⟨⟨s₀, s'⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective s
    have hiso := ContinuousSystem.isoLeftUnit_equiv_apply F s₀ s'
    have hmain : eqv (EuclideanSpace.finAddEquivProd.symm (s₀, s')) = s' := by
      ext k
      change (eqv (EuclideanSpace.finAddEquivProd.symm (s₀, s'))).ofLp k = s'.ofLp k
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        finAddEquivProd_symm_eq]
      have hcast : (finCongr (Nat.zero_add F.State.dim)).symm k = Fin.natAdd 0 k := by
        ext; simp [Fin.natAdd]
      rw [hcast, Fin.addCases_right]
    exact hmain.trans hiso.symm
  { equiv := eqv
    readout_eq := fun s ↦ by
      let s' : EuclideanSpace ℝ (Fin (0 + F.State.dim)) := s
      exact (congrArg F.readout (heqv s')).trans ((ContinuousSystem.isoLeftUnit F).readout_eq s')
    dynamics_eq := fun a s ↦ by
      let s' : EuclideanSpace ℝ (Fin (0 + F.State.dim)) := s
      exact (congrArg (fun x ↦ F.dynamics (a, x)) (heqv s')).trans <|
        ((ContinuousSystem.isoLeftUnit F).dynamics_eq a s').trans (heqv _).symm }

private noncomputable def csIsomRightUnit {X : Box EucObj} (F : ContinuousSystem X) :
    ContinuousSystem.IsometricIso ((F.par ContinuousSystem.unit).wire (ρ_ X).hom) F :=
  let eqv : EuclideanSpace ℝ (Fin (F.State.dim + 0)) ≃ₗᵢ[ℝ] eucCarrier F.State :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.add_zero F.State.dim))
  have heqv : ∀ s : EuclideanSpace ℝ (Fin (F.State.dim + 0)),
      eqv s = (ContinuousSystem.isoRightUnit F).equiv s := by
    intro s
    obtain ⟨⟨s', s₀⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective s
    have hiso := ContinuousSystem.isoRightUnit_equiv_apply F s' s₀
    have hmain : eqv (EuclideanSpace.finAddEquivProd.symm (s', s₀)) = s' := by
      ext k
      change (eqv (EuclideanSpace.finAddEquivProd.symm (s', s₀))).ofLp k = s'.ofLp k
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        finAddEquivProd_symm_eq]
      have hcast : (finCongr (Nat.add_zero F.State.dim)).symm k = Fin.castAdd 0 k := by
        ext; simp [Fin.castAdd]
      rw [hcast, Fin.addCases_left]
    exact hmain.trans hiso.symm
  { equiv := eqv
    readout_eq := fun s ↦ by
      let s' : EuclideanSpace ℝ (Fin (F.State.dim + 0)) := s
      exact (congrArg F.readout (heqv s')).trans ((ContinuousSystem.isoRightUnit F).readout_eq s')
    dynamics_eq := fun a s ↦ by
      let s' : EuclideanSpace ℝ (Fin (F.State.dim + 0)) := s
      exact (congrArg (fun x ↦ F.dynamics (a, x)) (heqv s')).trans <|
        ((ContinuousSystem.isoRightUnit F).dynamics_eq a s').trans (heqv _).symm }

private noncomputable def csIsomBraiding {X Y : Box EucObj}
    (F₁ : ContinuousSystem X) (F₂ : ContinuousSystem Y) :
    ContinuousSystem.IsometricIso ((F₁.par F₂).wire (β_ X Y).hom) (F₂.par F₁) :=
  let eFin : Fin (F₁.State.dim + F₂.State.dim) ≃ Fin (F₂.State.dim + F₁.State.dim) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let eqv : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (F₂.State.dim + F₁.State.dim)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eFin
  have heqv : ∀ s : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)),
      eqv s = (ContinuousSystem.isoBraiding F₁ F₂).equiv s := by
    intro s
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := EuclideanSpace.finAddEquivProd.symm.surjective s
    have hiso := ContinuousSystem.isoBraiding_equiv_apply F₁ F₂ s₁ s₂
    have hmain : eqv (EuclideanSpace.finAddEquivProd.symm (s₁, s₂)) =
        EuclideanSpace.finAddEquivProd.symm (s₂, s₁) := by
      ext k
      change (eqv (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))).ofLp k =
        (EuclideanSpace.finAddEquivProd.symm (s₂, s₁)).ofLp k
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        finAddEquivProd_symm_eq, finAddEquivProd_symm_eq]
      refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) k
      · have hcast : eFin.symm (Fin.castAdd F₁.State.dim j) = Fin.natAdd F₁.State.dim j := by
          simp [eFin, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
        rw [hcast, Fin.addCases_right, Fin.addCases_left]
      · have hcast : eFin.symm (Fin.natAdd F₂.State.dim i) = Fin.castAdd F₂.State.dim i := by
          simp [eFin, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
        rw [hcast, Fin.addCases_left, Fin.addCases_right]
    exact hmain.trans hiso.symm
  { equiv := eqv
    readout_eq := fun s ↦ by
      let s' : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)) := s
      exact (congrArg (F₂.par F₁).readout (heqv s')).trans
        ((ContinuousSystem.isoBraiding F₁ F₂).readout_eq s')
    dynamics_eq := fun a s ↦ by
      let s' : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)) := s
      exact (congrArg (fun x ↦ (F₂.par F₁).dynamics (a, x)) (heqv s')).trans <|
        ((ContinuousSystem.isoBraiding F₁ F₂).dynamics_eq a s').trans (heqv _).symm }

/-- Functor `CSIsoFunctor : Box EucObj ⥤ Type 1` of continuous dynamical systems modulo
linear isometries (oriented/volume-preserving symmetries). -/
@[expose] def CSIsoFunctor : Box EucObj ⥤ Type 1 where
  obj X := ULift.{1} (CSIsoQuot X)
  map φ := ↾fun q : ULift.{1} (CSIsoQuot _) ↦ ULift.up (CSIsoQuot.wire φ q.down)
  map_id X := by ext ⟨q⟩; exact CSIsoQuot.wire_id q
  map_comp φ ψ := by ext ⟨q⟩; exact (CSIsoQuot.wire_comp φ ψ q).symm

@[simp] lemma CSIsoFunctor_obj (X : Box EucObj) :
    CSIsoFunctor.obj X = ULift.{1} (CSIsoQuot X) := rfl
@[simp] lemma CSIsoFunctor_map {X Y : Box EucObj} (φ : X ⟶ Y) :
    CSIsoFunctor.map φ =
      ↾fun q : ULift.{1} (CSIsoQuot X) ↦ ULift.up (CSIsoQuot.wire φ q.down) :=
  rfl

noncomputable instance instLaxMonoidalCSIsoFunctor : CSIsoFunctor.LaxMonoidal where
  ε := ↾fun _ : PUnit.{2} ↦ ULift.up CSIsoQuot.unit
  μ X Y := ↾fun p : ULift.{1} (CSIsoQuot X) × ULift.{1} (CSIsoQuot Y) ↦
    ULift.up (CSIsoQuot.par p.1.down p.2.down)
  μ_natural_left {X Y} φ X' := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    exact congrArg ULift.up <| ((CSIsoQuot.wire_par φ (𝟙 X') q₁ q₂).trans
      (congrArg (CSIsoQuot.par (CSIsoQuot.wire φ q₁))
        (CSIsoQuot.wire_id q₂))).symm
  μ_natural_right {X' Y} Z φ := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    exact congrArg ULift.up <| ((CSIsoQuot.wire_par (𝟙 Z) φ q₁ q₂).trans
      (congrArg (fun x ↦ CSIsoQuot.par x (CSIsoQuot.wire φ q₂))
        (CSIsoQuot.wire_id q₁))).symm
  associativity X Y Z := by
    ext ⟨⟨⟨q₁⟩, ⟨q₂⟩⟩, ⟨q₃⟩⟩
    refine CSIsoQuot.ind (fun F₁ ↦ CSIsoQuot.ind (fun F₂ ↦ CSIsoQuot.ind (fun F₃ ↦ ?_)
      q₃) q₂) q₁
    exact congrArg ULift.up (CSIsoQuot.sound (csIsomParAssoc F₁ F₂ F₃))
  left_unitality X := by
    ext ⟨_, ⟨q⟩⟩
    refine CSIsoQuot.ind (fun F ↦ ?_) q
    exact (congrArg ULift.up (CSIsoQuot.sound (csIsomLeftUnit F))).symm
  right_unitality X := by
    ext ⟨⟨q⟩, _⟩
    refine CSIsoQuot.ind (fun F ↦ ?_) q
    exact (congrArg ULift.up (CSIsoQuot.sound (csIsomRightUnit F))).symm

/-- `CSIsoFunctor` is symmetric monoidal (lax braided). -/
noncomputable instance instLaxBraidedCSIsoFunctor : CSIsoFunctor.LaxBraided where
  braided X Y := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    refine CSIsoQuot.ind (fun F₁ ↦ CSIsoQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    exact congrArg ULift.up (CSIsoQuot.sound (csIsomBraiding F₁ F₂))

@[simp] lemma laxMonoidal_CSIsoFunctor_ε :
    Functor.LaxMonoidal.ε CSIsoFunctor = ↾fun _ : PUnit.{2} ↦ ULift.up CSIsoQuot.unit := rfl
@[simp] lemma laxMonoidal_CSIsoFunctor_μ (X Y : Box EucObj) :
    Functor.LaxMonoidal.μ CSIsoFunctor X Y =
      ↾fun p : ULift.{1} (CSIsoQuot X) × ULift.{1} (CSIsoQuot Y) ↦
        ULift.up (CSIsoQuot.par p.1.down p.2.down) := rfl

private lemma voutp_mapParIso_csMeas {X₁ X₂ : Box EucObj} (x₁ : eucBoxOut X₁) (x₂ : eucBoxOut X₂) :
    csMeasVoutp (Box.mapParIso eucToCSMeas X₁ X₂).hom
        ((csMeasParOutEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm
          (eucToCsMeasBoxOut x₁, eucToCsMeasBoxOut x₂)) =
      eucToCsMeasBoxOut ((eucParOutCLE X₁ X₂).symm (x₁, x₂)) := by
  funext q
  obtain ⟨q', rfl⟩ := (mapPortEquiv eucToCSMeas (X₁.outp.sum X₂.outp)).surjective q
  refine sumCases
    (motive := fun q' ↦
      csMeasVoutp (Box.mapParIso eucToCSMeas X₁ X₂).hom
          ((csMeasParOutEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm
            (eucToCsMeasBoxOut x₁, eucToCsMeasBoxOut x₂))
          (mapPortEquiv eucToCSMeas (X₁.outp.sum X₂.outp) q') =
        eucToCsMeasBoxOut ((eucParOutCLE X₁ X₂).symm (x₁, x₂))
          (mapPortEquiv eucToCSMeas (X₁.outp.sum X₂.outp) q'))
    (fun q₁ ↦ ?_) (fun q₂ ↦ ?_) q'
  · rw [csMeasVoutp_def]
    have h1 := outHom_mapParIso_inlPort eucToCSMeas X₁ X₂ q₁
    have hm : outHom ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
        (mapPortEquiv csMeasCarrier ((X₁.par X₂).map eucToCSMeas).outp
          (mapPortEquiv eucToCSMeas (X₁.outp.sum X₂.outp) (inlPort q₁))) =
        mapPortEquiv csMeasCarrier ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas)).outp
          (inlPort (mapPortEquiv eucToCSMeas X₁.outp q₁)) := by
      rw [WiringDiagram.outHom_map, TypedFinSetHom.map_apply]
      exact congrArg _ h1
    let x₁' : csMeasBoxOut (X₁.map eucToCSMeas) := eucToCsMeasBoxOut x₁
    let x₂' : csMeasBoxOut (X₂.map eucToCSMeas) := eucToCsMeasBoxOut x₂
    let x12 : csMeasBoxOut ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas)) :=
      (csMeasParOutEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm (x₁', x₂')
    have hv := voutp_apply_of_eq ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
      x12 _ hm (rfl : _ = eucCarrier (X₁.outp.typeOf q₁))
    have hcs := csMeasParOutEquiv_symm_inlPort (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)
      x₁' x₂' (mapPortEquiv eucToCSMeas X₁.outp q₁)
    have heuc := eucParOutCLE_symm_inlPort X₁ X₂ x₁ x₂ q₁
    exact hv.trans (hcs.trans heuc.symm)
  · rw [csMeasVoutp_def]
    have h2 := outHom_mapParIso_inrPort eucToCSMeas X₁ X₂ q₂
    have hm : outHom ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
        (mapPortEquiv csMeasCarrier ((X₁.par X₂).map eucToCSMeas).outp
          (mapPortEquiv eucToCSMeas (X₁.outp.sum X₂.outp) (inrPort q₂))) =
        mapPortEquiv csMeasCarrier ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas)).outp
          (inrPort (mapPortEquiv eucToCSMeas X₂.outp q₂)) := by
      rw [WiringDiagram.outHom_map, TypedFinSetHom.map_apply]
      exact congrArg _ h2
    let x₁' : csMeasBoxOut (X₁.map eucToCSMeas) := eucToCsMeasBoxOut x₁
    let x₂' : csMeasBoxOut (X₂.map eucToCSMeas) := eucToCsMeasBoxOut x₂
    let x12 : csMeasBoxOut ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas)) :=
      (csMeasParOutEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm (x₁', x₂')
    have hv := voutp_apply_of_eq ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
      x12 _ hm (rfl : _ = eucCarrier (X₂.outp.typeOf q₂))
    have hcs := csMeasParOutEquiv_symm_inrPort (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)
      x₁' x₂' (mapPortEquiv eucToCSMeas X₂.outp q₂)
    have heuc := eucParOutCLE_symm_inrPort X₁ X₂ x₁ x₂ q₂
    exact hv.trans (hcs.trans heuc.symm)

private lemma vinp_mapParIso_csMeas {X₁ X₂ : Box EucObj} (y₁ : eucBoxIn X₁) (y₂ : eucBoxIn X₂)
    (w : csMeasBoxOut ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas))) :
    csMeasVinp (Box.mapParIso eucToCSMeas X₁ X₂).hom
        (eucToCsMeasBoxIn ((eucParInCLE X₁ X₂).symm (y₁, y₂)), w) =
      (csMeasParInEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm
        (eucToCsMeasBoxIn y₁, eucToCsMeasBoxIn y₂) := by
  funext p
  refine sumCases
    (motive := fun p ↦
      csMeasVinp (Box.mapParIso eucToCSMeas X₁ X₂).hom
          (eucToCsMeasBoxIn ((eucParInCLE X₁ X₂).symm (y₁, y₂)), w) p =
        (csMeasParInEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm
          (eucToCsMeasBoxIn y₁, eucToCsMeasBoxIn y₂) p)
    (fun p₁ ↦ ?_) (fun p₂ ↦ ?_) p
  · obtain ⟨p₁', rfl⟩ := (mapPortEquiv eucToCSMeas X₁.inp).surjective p₁
    rw [csMeasVinp_def]
    have h1 := inHom_mapParIso_inlPort eucToCSMeas X₁ X₂ p₁'
    have hm : inHom ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
        (mapPortEquiv csMeasCarrier ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas)).inp
          (inlPort (mapPortEquiv eucToCSMeas X₁.inp p₁'))) =
        inlPort (mapPortEquiv csMeasCarrier ((X₁.par X₂).map eucToCSMeas).inp
          (mapPortEquiv eucToCSMeas (X₁.inp.sum X₂.inp) (inlPort p₁'))) := by
      rw [WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply, h1,
        TypedFinSetHom.mapSumIso_inv_inlPort]
    let y₁' : csMeasBoxIn (X₁.map eucToCSMeas) := eucToCsMeasBoxIn y₁
    let y₂' : csMeasBoxIn (X₂.map eucToCSMeas) := eucToCsMeasBoxIn y₂
    let y12 : csMeasBoxIn ((X₁.par X₂).map eucToCSMeas) :=
      eucToCsMeasBoxIn ((eucParInCLE X₁ X₂).symm (y₁, y₂))
    have hv := vinp_apply_inlPort ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
      y12 w _ hm (rfl : _ = eucCarrier (X₁.inp.typeOf p₁'))
    have heuc := eucParInCLE_symm_inlPort X₁ X₂ y₁ y₂ p₁'
    have hcs := csMeasParInEquiv_symm_inlPort (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)
      y₁' y₂' (mapPortEquiv eucToCSMeas X₁.inp p₁')
    exact hv.trans (heuc.trans hcs.symm)
  · obtain ⟨p₂', rfl⟩ := (mapPortEquiv eucToCSMeas X₂.inp).surjective p₂
    rw [csMeasVinp_def]
    have h2 := inHom_mapParIso_inrPort eucToCSMeas X₁ X₂ p₂'
    have hm : inHom ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
        (mapPortEquiv csMeasCarrier ((X₁.map eucToCSMeas).par (X₂.map eucToCSMeas)).inp
          (inrPort (mapPortEquiv eucToCSMeas X₂.inp p₂'))) =
        inlPort (mapPortEquiv csMeasCarrier ((X₁.par X₂).map eucToCSMeas).inp
          (mapPortEquiv eucToCSMeas (X₁.inp.sum X₂.inp) (inrPort p₂'))) := by
      rw [WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply, h2,
        TypedFinSetHom.mapSumIso_inv_inlPort]
    let y₁' : csMeasBoxIn (X₁.map eucToCSMeas) := eucToCsMeasBoxIn y₁
    let y₂' : csMeasBoxIn (X₂.map eucToCSMeas) := eucToCsMeasBoxIn y₂
    let y12 : csMeasBoxIn ((X₁.par X₂).map eucToCSMeas) :=
      eucToCsMeasBoxIn ((eucParInCLE X₁ X₂).symm (y₁, y₂))
    have hv := vinp_apply_inlPort ((Box.mapParIso eucToCSMeas X₁ X₂).hom.map csMeasCarrier)
      y12 w _ hm (rfl : _ = eucCarrier (X₂.inp.typeOf p₂'))
    have heuc := eucParInCLE_symm_inrPort X₁ X₂ y₁ y₂ p₂'
    have hcs := csMeasParInEquiv_symm_inrPort (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)
      y₁' y₂' (mapPortEquiv eucToCSMeas X₂.inp p₂')
    exact hv.trans (heuc.trans hcs.symm)

private noncomputable def punitMeasEquivEucZero : PUnit.{1} ≃ᵐ eucCarrier (⟨0⟩ : EucObj) where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv s := (eucCarrier_zero_eq s).symm
  measurable_toFun := measurable_const
  measurable_invFun := measurable_const

private noncomputable def eulerApproxMSUnitIso (ε : ℝ) :
    MeasurableSystem.Iso (MeasurableSystem.unit.{0}.wire (Box.mapClosedIso eucToCSMeas).hom)
      (ContinuousSystem.unit.eulerApproxMS ε) where
  equiv :=
    { toEquiv := (punitMeasEquivEucZero.toEquiv :
        (MeasurableSystem.unit.{0}.wire (Box.mapClosedIso eucToCSMeas).hom).State ≃
          (ContinuousSystem.unit.eulerApproxMS ε).State)
      measurable_toFun := by
        change @Measurable PUnit.{1} (eucCarrier { dim := 0 }) inferInstance inferInstance
          punitMeasEquivEucZero
        exact punitMeasEquivEucZero.measurable
      measurable_invFun := by
        change @Measurable (eucCarrier { dim := 0 }) PUnit.{1} inferInstance inferInstance
          punitMeasEquivEucZero.symm
        exact punitMeasEquivEucZero.symm.measurable }
  map_measure := by
    rw [MeasurableSystem.wire_measure, MeasurableSystem.unit_measure,
      ContinuousSystem.eulerApproxMS_measure]
    change Measure.map punitMeasEquivEucZero (Measure.dirac PUnit.unit) =
      (volume : Measure (EuclideanSpace ℝ (Fin 0)))
    rw [Measure.map_dirac]
    exact (volume_euclideanSpace_eq_dirac (Fin 0)).symm
  readout_eq _ := funext fun e ↦ emptyElim (C := EucObj) e
  update_eq _ _ := eucCarrier_zero_eq _

private lemma measurePreserving_finAddEquivProd_symm (m n : ℕ) :
    MeasurePreserving
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := m) (m := n)).symm
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin (m + n)))) := by
  have h1 : MeasurePreserving
      (WithLp.toLp 2 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → _)
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin n))))
      volume := by
    rw [← Measure.volume_eq_prod]
    exact WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))
  have h2 : MeasurePreserving
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin n ↦ ℝ)).symm :=
    LinearIsometryEquiv.measurePreserving _
  have h3 : MeasurePreserving
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := m) (n := n)).symm).symm :=
    LinearIsometryEquiv.measurePreserving _
  exact h3.comp (h2.comp h1)

private noncomputable def eulerApproxMSParIso {X₁ X₂ : Box EucObj} (ε : ℝ)
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    MeasurableSystem.Iso
      (((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).wire (Box.mapParIso eucToCSMeas X₁ X₂).hom)
      ((F₁.par F₂).eulerApproxMS ε) where
  equiv :=
    { toEquiv := ((EuclideanSpace.finAddEquivProd
          (𝕜 := ℝ) (n := F₁.State.dim) (m := F₂.State.dim)).symm.toEquiv :
        (((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).wire
          (Box.mapParIso eucToCSMeas X₁ X₂).hom).State ≃
          ((F₁.par F₂).eulerApproxMS ε).State)
      measurable_toFun := by
        change @Measurable
          (EuclideanSpace ℝ (Fin F₁.State.dim) × EuclideanSpace ℝ (Fin F₂.State.dim))
          (EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim))) inferInstance inferInstance
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := F₁.State.dim) (m := F₂.State.dim)).symm
        exact @Continuous.measurable
          (EuclideanSpace ℝ (Fin F₁.State.dim) × EuclideanSpace ℝ (Fin F₂.State.dim))
          (EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)))
          inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance _
          (EuclideanSpace.finAddEquivProd
            (𝕜 := ℝ) (n := F₁.State.dim) (m := F₂.State.dim)).symm.continuous
      measurable_invFun := by
        change @Measurable (EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)))
          (EuclideanSpace ℝ (Fin F₁.State.dim) × EuclideanSpace ℝ (Fin F₂.State.dim))
          inferInstance inferInstance
          (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := F₁.State.dim) (m := F₂.State.dim))
        exact @Continuous.measurable
          (EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)))
          (EuclideanSpace ℝ (Fin F₁.State.dim) × EuclideanSpace ℝ (Fin F₂.State.dim))
          inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance _
          (EuclideanSpace.finAddEquivProd
            (𝕜 := ℝ) (n := F₁.State.dim) (m := F₂.State.dim)).continuous }
  map_measure := by
    rw [MeasurableSystem.wire_measure, MeasurableSystem.par_measure,
      ContinuousSystem.eulerApproxMS_measure, ContinuousSystem.eulerApproxMS_measure,
      ContinuousSystem.eulerApproxMS_measure]
    exact (measurePreserving_finAddEquivProd_symm F₁.State.dim F₂.State.dim).map_eq
  readout_eq := fun ⟨s₁, s₂⟩ ↦ by
    let s₁' : eucCarrier F₁.State := s₁
    let s₂' : eucCarrier F₂.State := s₂
    have hp : (F₁.par F₂).readout (EuclideanSpace.finAddEquivProd.symm (s₁', s₂')) =
        (eucParOutCLE X₁ X₂).symm (F₁.readout s₁', F₂.readout s₂') := by
      rw [ContinuousSystem.par_readout, ContinuousLinearEquiv.apply_symm_apply]
    change eucToCsMeasBoxOut ((F₁.par F₂).readout (EuclideanSpace.finAddEquivProd.symm (s₁',
      s₂'))) =
      csMeasVoutp (Box.mapParIso eucToCSMeas X₁ X₂).hom
        ((csMeasParOutEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm
          (eucToCsMeasBoxOut (F₁.readout s₁'), eucToCsMeasBoxOut (F₂.readout s₂')))
    exact (congrArg eucToCsMeasBoxOut hp).trans
      (voutp_mapParIso_csMeas (F₁.readout s₁') (F₂.readout s₂')).symm
  update_eq := fun a ⟨s₁, s₂⟩ ↦ by
    let s₁' : eucCarrier F₁.State := s₁
    let s₂' : eucCarrier F₂.State := s₂
    obtain ⟨⟨a₁, a₂⟩, ha_eq⟩ := (eucParInCLE X₁ X₂).symm.surjective (csMeasBoxInToEuc a)
    have hvin := vinp_mapParIso_csMeas a₁ a₂
      (((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).readout (s₁, s₂))
    have hpar : ((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).update
        ((csMeasParInEquiv (X₁.map eucToCSMeas) (X₂.map eucToCSMeas)).symm
          (eucToCsMeasBoxIn a₁, eucToCsMeasBoxIn a₂), (s₁, s₂)) =
        (s₁' + ε • F₁.dynamics (a₁, s₁'), s₂' + ε • F₂.dynamics (a₂, s₂')) := by
      change ((F₁.eulerApproxMS ε).update (_, s₁'), (F₂.eulerApproxMS ε).update (_, s₂')) = _
      simp only [MeasurableEquiv.apply_symm_apply]
      rfl
    let u : EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim)) :=
      EuclideanSpace.finAddEquivProd.symm (s₁', s₂')
    have hd : (F₁.par F₂).dynamics ((eucParInCLE X₁ X₂).symm (a₁, a₂), u) =
        EuclideanSpace.finAddEquivProd.symm
          (F₁.dynamics (a₁, s₁'), F₂.dynamics (a₂, s₂')) := by
      have hp := ContinuousSystem.par_dynamics F₁ F₂ ((eucParInCLE X₁ X₂).symm (a₁, a₂), u)
      simp only [u, ContinuousLinearEquiv.apply_symm_apply] at hp
      exact hp
    have hupd : ((F₁.par F₂).eulerApproxMS ε).update
        (eucToCsMeasBoxIn ((eucParInCLE X₁ X₂).symm (a₁, a₂)), u) =
        EuclideanSpace.finAddEquivProd.symm
          (s₁' + ε • F₁.dynamics (a₁, s₁'), s₂' + ε • F₂.dynamics (a₂, s₂')) := by
      let d12 : eucCarrier F₁.State × eucCarrier F₂.State :=
        (F₁.dynamics (a₁, s₁'), F₂.dynamics (a₂, s₂'))
      let E := (EuclideanSpace.finAddEquivProd
        (𝕜 := ℝ) (n := F₁.State.dim) (m := F₂.State.dim)).symm
      have hsmul : ε • E d12 = E (ε • d12) := (map_smul E ε d12).symm
      have hadd : u + E (ε • d12) = E ((s₁', s₂') + ε • d12) :=
        (map_add E (s₁', s₂') (ε • d12)).symm
      have hdyn : ε • ((F₁.par F₂).dynamics ((eucParInCLE X₁ X₂).symm (a₁, a₂), u) :
          EuclideanSpace ℝ (Fin (F₁.State.dim + F₂.State.dim))) = E (ε • d12) :=
        (congrArg (ε • ·) hd).trans hsmul
      exact (congrArg (fun z ↦ u + z) hdyn).trans hadd
    have ha : a = eucToCsMeasBoxIn ((eucParInCLE X₁ X₂).symm (a₁, a₂)) := by
      funext p
      exact (congrFun ha_eq p).symm
    change ((F₁.par F₂).eulerApproxMS ε).update (a, u) =
      EuclideanSpace.finAddEquivProd.symm
        (((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).update
          (csMeasVinp (Box.mapParIso eucToCSMeas X₁ X₂).hom
            (a, ((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).readout (s₁, s₂)), (s₁, s₂)))
    rw [ha]
    refine hupd.trans (congrArg EuclideanSpace.finAddEquivProd.symm (hpar.symm.trans ?_))
    exact congrArg (fun x ↦ ((F₁.eulerApproxMS ε).par (F₂.eulerApproxMS ε)).update (x, (s₁, s₂)))
      hvin.symm

/-- Euler `ε`-approximation map `CSIsoQuot X → MSQuot (X.map eucToCSMeas)`
(Remark 4.27, `DS--Invariant.tex:2180-2184`). -/
@[expose] noncomputable def appxMSMap (ε : ℝ) {X : Box EucObj} :
    CSIsoQuot X → MSQuot (X.map eucToCSMeas) :=
  CSIsoQuot.lift (fun F ↦ MSQuot.mk (F.eulerApproxMS ε))
    fun _ _ ⟨e⟩ ↦ MSQuot.sound (e.eulerApproxMS ε)

@[simp] lemma appxMSMap_mk (ε : ℝ) {X : Box EucObj} (F : ContinuousSystem X) :
    appxMSMap ε (CSIsoQuot.mk F) = MSQuot.mk (F.eulerApproxMS ε) :=
  CSIsoQuot.lift_mk _ _ F

private lemma msQuot_unit_eq_local : MSQuot.unit.{0} = MSQuot.mk MeasurableSystem.unit.{0} := by
  have hlu := Functor.LaxMonoidal.left_unitality MSFunctor.{0} (Box.closed CSMeasCat.{0})
  rw [laxMonoidal_MSFunctor_ε, laxMonoidal_MSFunctor_μ, MSFunctor_map] at hlu
  have hunit : MSQuot.mk MeasurableSystem.unit.{0} =
      MSQuot.wire (λ_ (Box.closed CSMeasCat.{0})).hom
        (MSQuot.par MSQuot.unit.{0} (MSQuot.mk MeasurableSystem.unit.{0})) :=
    congrArg (fun f ↦ f (PUnit.unit, MSQuot.mk MeasurableSystem.unit.{0})) hlu
  have hlreq : (λ_ (Box.closed CSMeasCat.{0})).hom = (ρ_ (Box.closed CSMeasCat.{0})).hom := by
    apply WiringDiagram.hom_ext
    · ext p
      exact sumCases (motive := fun _ ↦ _) (fun e ↦ emptyElim e) (fun e ↦ emptyElim e) p
    · ext p; exact emptyElim p
  rw [hlreq] at hunit
  obtain ⟨G, hGq⟩ := MSQuot.exists_mk MSQuot.unit.{0}
  have hG := hunit
  rw [← hGq] at hG ⊢
  rw [MSQuot.par_mk, MSQuot.wire_mk] at hG
  exact (MSQuot.sound (MeasurableSystem.isoRightUnit G)).symm.trans hG.symm

/-- Natural transformation `Appx_ε : CSIsoFunctor ⟶ Box.mapFunctor eucToCSMeas ⋙ MSFunctor`
sending each continuous system (up to linear isometry) to its measurable Euler `ε`-approximation
equipped with Lebesgue `volume` (Remark 4.27, `DS--Invariant.tex:2180-2184`). -/
@[expose] noncomputable def appxMSNatTrans (ε : ℝ) :
    CSIsoFunctor ⟶ Box.mapFunctor eucToCSMeas ⋙ MSFunctor.{0} where
  app _ := ↾fun q : ULift.{1} (CSIsoQuot _) ↦ appxMSMap ε q.down
  naturality _ _ φ := by
    ext ⟨q⟩
    refine CSIsoQuot.ind (fun F ↦ ?_) q
    change appxMSMap ε (CSIsoQuot.wire φ (CSIsoQuot.mk F)) =
      MSQuot.wire (φ.map eucToCSMeas) (appxMSMap ε (CSIsoQuot.mk F))
    rw [CSIsoQuot.wire_mk, appxMSMap_mk, appxMSMap_mk, MSQuot.wire_mk]
    exact MSQuot.sound (F.eulerApproxMSWireIso ε φ)

lemma appxMSNatTrans_app (ε : ℝ) {X : Box EucObj} (q : ULift.{1} (CSIsoQuot X)) :
    (appxMSNatTrans ε).app X q = appxMSMap ε q.down := rfl

lemma appxMSNatTrans_app_mk (ε : ℝ) {X : Box EucObj} (F : ContinuousSystem X) :
    (appxMSNatTrans ε).app X (ULift.up (CSIsoQuot.mk F)) = MSQuot.mk (F.eulerApproxMS ε) :=
  appxMSMap_mk ε F

/-- Remark 4.27 (`DS--Invariant.tex:2180-2184`): `appxMSNatTrans ε : CSIsoFunctor ⟶ MSFunctor` is
a monoidal natural transformation for every `ε : ℝ`. -/
noncomputable instance instIsMonoidalAppxMSNatTrans (ε : ℝ) :
    NatTrans.IsMonoidal (appxMSNatTrans ε) where
  unit := by
    rw [Functor.LaxMonoidal.comp_ε, laxMonoidal_CSIsoFunctor_ε, laxMonoidal_MSFunctor_ε]
    ext _
    change appxMSMap ε CSIsoQuot.unit =
      MSQuot.wire (Box.mapClosedIso eucToCSMeas).hom MSQuot.unit.{0}
    change appxMSMap ε (CSIsoQuot.mk ContinuousSystem.unit) = _
    rw [appxMSMap_mk, msQuot_unit_eq_local, MSQuot.wire_mk]
    exact (MSQuot.sound (eulerApproxMSUnitIso ε)).symm
  tensor X₁ X₂ := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    refine CSIsoQuot.ind (fun F₁ ↦ CSIsoQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    change appxMSMap ε (CSIsoQuot.par (CSIsoQuot.mk F₁) (CSIsoQuot.mk F₂)) =
      MSQuot.wire (Box.mapParIso eucToCSMeas X₁ X₂).hom
        (MSQuot.par (appxMSMap ε (CSIsoQuot.mk F₁)) (appxMSMap ε (CSIsoQuot.mk F₂)))
    rw [CSIsoQuot.par_mk, appxMSMap_mk, appxMSMap_mk, appxMSMap_mk, MSQuot.par_mk, MSQuot.wire_mk]
    exact (MSQuot.sound (eulerApproxMSParIso ε F₁ F₂)).symm

/-- Non-isometric linear equivalences (`ContinuousSystem.Iso`) need not preserve Lebesgue `volume`:
scaling `x ↦ (2 : ℝ) • x` gives an isomorphism between 1D systems whose `eulerApproxMS`
steady-state measures differ by a factor of `2` (`2 ≠ 1`). -/
theorem eulerApproxMS_scaling_not_measurePreserving :
    let X : Box EucObj := Box.ofSingle ⟨1⟩ ⟨1⟩
    let F₁ : ContinuousSystem X :=
      { State := ⟨1⟩, readout := fun _ ↦ 0, smooth_readout := contDiff_const,
        dynamics := fun _ ↦ 0, smooth_dynamics := contDiff_const }
    let F₂ : ContinuousSystem X :=
      { State := ⟨1⟩, readout := fun _ ↦ 0, smooth_readout := contDiff_const,
        dynamics := fun _ ↦ 0, smooth_dynamics := contDiff_const }
    let scale : eucCarrier (⟨1⟩ : EucObj) ≃ₗ[ℝ] eucCarrier (⟨1⟩ : EucObj) :=
      { toFun := fun x ↦ (2 : ℝ) • x
        invFun := fun x ↦ (2 : ℝ)⁻¹ • x
        left_inv := fun x ↦ by dsimp; rw [← mul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        right_inv := fun x ↦ by dsimp; rw [← mul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun r x ↦ (smul_comm r (2 : ℝ) x).symm }
    Nonempty (ContinuousSystem.Iso F₁ F₂) ∧
      @Measure.map (eucCarrier (⟨1⟩ : EucObj))
        (eucCarrier (⟨1⟩ : EucObj)) inferInstance inferInstance
        (scale : eucCarrier (⟨1⟩ : EucObj) → eucCarrier (⟨1⟩ : EucObj))
        (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) ≠
          (F₂.eulerApproxMS 1).measure := by
  intro X F₁ F₂ scale
  refine ⟨⟨⟨scale, fun _ ↦ rfl, fun _ _ ↦ by simp [F₁, F₂]⟩⟩, fun h ↦ ?_⟩
  let S : Set (eucCarrier (⟨1⟩ : EucObj)) := Metric.ball 0 2
  have hm := congrArg (fun μ : Measure (eucCarrier (⟨1⟩ : EucObj)) ↦ μ S) h
  have hpre : scale ⁻¹' S = Metric.ball (0 : eucCarrier (⟨1⟩ : EucObj)) 1 := by
    ext x
    simp only [Set.mem_preimage, S, Metric.mem_ball, dist_zero_right]
    change ‖(2 : ℝ) • x‖ < 2 ↔ ‖x‖ < 1
    rw [norm_smul, Real.norm_ofNat]
    constructor <;> intro hx <;> linarith
  have hcont : Continuous (scale : eucCarrier (⟨1⟩ : EucObj) → eucCarrier (⟨1⟩ : EucObj)) :=
    continuous_const.smul continuous_id
  change (Measure.map scale (volume : Measure (eucCarrier (⟨1⟩ : EucObj)))) S =
    (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) S at hm
  rw [Measure.map_apply hcont.measurable measurableSet_ball, hpre] at hm
  have hnt : Nontrivial (eucCarrier (⟨1⟩ : EucObj)) := inferInstance
  have hball : (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) S =
      (2 : ENNReal) * (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) (Metric.ball 0 1) := by
    have ha := (volume : Measure (eucCarrier (⟨1⟩ : EucObj))).addHaar_ball
      (0 : eucCarrier (⟨1⟩ : EucObj)) (r := 2) zero_le_two
    have hfr : Module.finrank ℝ (eucCarrier (⟨1⟩ : EucObj)) = 1 :=
      finrank_euclideanSpace_fin
    simpa [S, hfr] using ha
  have hpos : (0 : ENNReal) <
      (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) (Metric.ball 0 1) :=
    Metric.measure_ball_pos _ _ one_pos
  have hlt : (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) (Metric.ball 0 1) < ⊤ :=
    measure_ball_lt_top
  rw [hball] at hm
  have hcancel : (1 : ENNReal) * (volume : Measure (eucCarrier (⟨1⟩ : EucObj)))
      (Metric.ball 0 1) =
      2 * (volume : Measure (eucCarrier (⟨1⟩ : EucObj))) (Metric.ball 0 1) := by
    simpa [one_mul] using hm
  have h12 : (1 : ENNReal) = 2 :=
    (ENNReal.mul_left_inj hpos.ne' hlt.ne).mp hcancel
  norm_num at h12

end ContinuousToMeasurable

end Papers.arxiv_1512_00802
