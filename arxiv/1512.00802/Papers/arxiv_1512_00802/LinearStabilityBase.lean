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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Papers.arxiv_1512_00802.ContinuousSystems
public import Papers.arxiv_1512_00802.LinearSystems
public import Papers.arxiv_1512_00802.PortMatrices
public import Papers.arxiv_1512_00802.SliceSetMatrices

/-!
# Continuous Steady-State Port/Set Matrices and Linearization Equivalences

Foundational half of Section 4.4 of David I. Spivak, *The steady states of coupled dynamical
systems compose according to matrix arithmetic* (`arXiv:1512.00802v2`), proved under standard
Lean axioms:

1. **Continuous steady-state port matrices** (Corollary 4.33, `DS--Invariant.tex:2283-2293`):
   `ContinuousSystem.steadyStatePortMatrix`, `CSQuot.steadyStatePortMatrix`, `ststCS`,
   `appxNatTrans_comp_ststDS`, `instIsMonoidalStstCS`.
2. **Continuous steady-state set matrices** (Theorem 4.40, `DS--Invariant.tex:2360-2378`):
   `ContinuousSystem.steadyStateMatrix`, `ststSetCS`, `appxNatTrans_comp_ststSetDS`,
   `instIsMonoidalStstSetCS`, `ststSetCS_comp_cardMatS`.
3. **Euclidean-to-linear box equivalences and unit identifications** (Definition 4.45
   infrastructure): `eucToLin`, `eucToLinCarrierEquiv`, `eucToLinInEquiv`, `eucToLinOutEquiv`,
   `Box.mapParIso eucToLin` port-compatibility lemmas, and `Quot.unit` identifications.

## Main declarations

- `ContinuousSystem.steadyStatePortMatrix`, `CSQuot.steadyStatePortMatrix`, `ststCS`,
  `appxNatTrans_comp_ststDS`, `instIsMonoidalStstCS`
- `ContinuousSystem.steadyStateMatrix`, `ststSetCS`, `instIsMonoidalStstSetCS`,
  `appxNatTrans_comp_ststSetDS`, `ststSetCS_comp_cardMatS`
- `eucToLin`, `eucToLinCarrierEquiv`, `eucToLinTypeProdEquiv`, `eucToLinInEquiv`,
  `eucToLinOutEquiv`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped ContDiff

/-! ### 1. Steady-State Port Matrices for Continuous Systems (Corollary 4.33) -/

namespace ContinuousSystem

/-- Steady-state port matrix `Stst(F) : PortMatrix ENat (X.map eucCarrier)` of `F`
(Corollary 4.33). -/
noncomputable def steadyStatePortMatrix {X : Box EucObj} (F : ContinuousSystem X) :
    PortMatrix ENat (X.map eucCarrier) :=
  fun p ↦ F.steadyStateCount p.1 p.2

@[simp] lemma steadyStatePortMatrix_apply {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (j : eucBoxOut X) :
    F.steadyStatePortMatrix (i, j) = F.steadyStateCount i j := by rfl

/-- For every `ε > 0`, Euler's `ε`-approximation has the same steady-state port matrix as `F`. -/
theorem eulerApprox_steadyStatePortMatrix {X : Box EucObj} {ε : ℝ} (hε : 0 < ε)
    (F : ContinuousSystem X) :
    (F.eulerApprox ε).steadyStatePortMatrix = F.steadyStatePortMatrix := by
  funext ⟨i, j⟩
  rw [DiscreteSystem.steadyStatePortMatrix_apply, steadyStatePortMatrix_apply]
  exact F.steadyStateCount_eulerApprox_of_pos hε i j

/-- Wiring commutes with taking steady-state port matrices of continuous systems. -/
theorem steadyStatePortMatrix_wire {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X) :
    (F.wire φ).steadyStatePortMatrix = F.steadyStatePortMatrix.wire (φ.map eucCarrier) := by
  rw [← (F.wire φ).eulerApprox_steadyStatePortMatrix zero_lt_one, eulerApprox_wire,
    DiscreteSystem.steadyStatePortMatrix_wire, F.eulerApprox_steadyStatePortMatrix zero_lt_one]

end ContinuousSystem

/-- Steady-state port matrix of an isomorphism class `q : CSQuot X`
(Corollary 4.33). -/
noncomputable def CSQuot.steadyStatePortMatrix {X : Box EucObj} (q : CSQuot X) :
    PortMatrix ENat (X.map eucCarrier) :=
  fun p ↦ q.steadyStateCount p.1 p.2

@[simp] lemma CSQuot.steadyStatePortMatrix_mk {X : Box EucObj} (F : ContinuousSystem X) :
    (CSQuot.mk F).steadyStatePortMatrix = F.steadyStatePortMatrix := by
  funext ⟨i, j⟩; exact CSQuot.steadyStateCount_mk F i j

/-- Natural transformation `Stst : CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ MatFunctor ENat`
(Corollary 4.33). -/
noncomputable def ststCS :
    CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ MatFunctor.{0, 0} ENat where
  app _ := ↾fun q ↦ ULift.up q.down.steadyStatePortMatrix
  naturality _ _ φ := by
    ext ⟨q⟩
    obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
    change ULift.up (CSQuot.wire φ (CSQuot.mk F)).steadyStatePortMatrix =
      ULift.up ((CSQuot.mk F).steadyStatePortMatrix.wire (φ.map eucCarrier))
    rw [CSQuot.wire_mk, CSQuot.steadyStatePortMatrix_mk, CSQuot.steadyStatePortMatrix_mk]
    exact congrArg ULift.up (ContinuousSystem.steadyStatePortMatrix_wire φ F)

@[simp] lemma ststCS_app (X : Box EucObj) :
    ststCS.app X = ↾fun q : ULift.{1} (CSQuot X) ↦ ULift.up q.down.steadyStatePortMatrix := by rfl

/-- Corollary 4.33: for every `ε > 0`, the triangle
`Appx_ε ≫ whiskerLeft (Box.mapFunctor eucCarrier) ststDS = ststCS` commutes. -/
theorem appxNatTrans_comp_ststDS {ε : ℝ} (hε : 0 < ε) :
    appxNatTrans ε ≫ Functor.whiskerLeft (Box.mapFunctor eucCarrier) ststDS.{0} = ststCS := by
  ext X ⟨q⟩
  rw [NatTrans.comp_app, Functor.whiskerLeft_app]
  obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
  change (ststDS.{0}.app (X.map eucCarrier)) ((appxNatTrans ε).app X ⟨CSQuot.mk F⟩) =
    (ststCS.app X) ⟨CSQuot.mk F⟩
  rw [appxNatTrans_app, appxMap_mk, ststDS_app, ststCS_app]
  change ULift.up (DSQuot.mk (F.eulerApprox ε)).steadyStatePortMatrix =
    ULift.up (CSQuot.mk F).steadyStatePortMatrix
  rw [DSQuot.steadyStatePortMatrix_mk, CSQuot.steadyStatePortMatrix_mk,
    F.eulerApprox_steadyStatePortMatrix hε]

/-- Corollary 4.33: `ststCS` is a monoidal natural
transformation. -/
noncomputable instance instIsMonoidalStstCS : NatTrans.IsMonoidal ststCS := by
  rw [← appxNatTrans_comp_ststDS zero_lt_one]; infer_instance

/-! ### 2. Steady-State Matrix of Sets for Continuous Systems (Theorem 4.40) -/

namespace ContinuousSystem

/-- Matrix of steady state-sets `StstS(F) : SetMatrix (X.map eucCarrier)` of `F`
(Theorem 4.40). -/
@[expose] def steadyStateMatrix {X : Box EucObj} (F : ContinuousSystem X) :
    SetMatrix (X.map eucCarrier) :=
  fun p ↦ ↥(F.steadyStateSet p.1 p.2)

@[simp] lemma steadyStateMatrix_apply {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (j : eucBoxOut X) :
    F.steadyStateMatrix (i, j) = ↥(F.steadyStateSet i j) := by rfl

/-- For every `ε > 0`, `F.eulerApprox ε` has the exact same matrix of steady state-sets as `F`. -/
theorem eulerApprox_steadyStateMatrix {X : Box EucObj} {ε : ℝ} (hε : 0 < ε)
    (F : ContinuousSystem X) :
    (F.eulerApprox ε).steadyStateMatrix = F.steadyStateMatrix := by
  funext ⟨i, j⟩
  rw [DiscreteSystem.steadyStateMatrix_apply, steadyStateMatrix_apply,
    F.steadyStateSet_eulerApprox_of_pos hε i j]; rfl

/-- Isomorphism of continuous systems induces an entrywise bijection on steady-state matrices. -/
def Iso.steadyStateMatrixIso {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : Iso F₁ F₂) :
    SetMatrix.Iso F₁.steadyStateMatrix F₂.steadyStateMatrix where
  equiv i j := e.steadyStateSetEquiv i j

lemma steadyStateMatrix_cardPortMatrix {X : Box EucObj} (F : ContinuousSystem X) :
    F.steadyStateMatrix.cardPortMatrix = F.steadyStatePortMatrix := by
  rw [← F.eulerApprox_steadyStateMatrix zero_lt_one,
    ← DiscreteSystem.steadyStatePortMatrix_eq_cardPortMatrix,
    F.eulerApprox_steadyStatePortMatrix zero_lt_one]

end ContinuousSystem

/-- Steady-state set matrix map `CSQuot X → MatSQuot (X.map eucCarrier)`
(Theorem 4.40). -/
noncomputable def ststSetCSMap {X : Box EucObj} : CSQuot X → MatSQuot (X.map eucCarrier) :=
  CSQuot.lift (fun F ↦ MatSQuot.mk F.steadyStateMatrix)
    fun _ _ ⟨e⟩ ↦ MatSQuot.sound e.steadyStateMatrixIso

@[simp] lemma ststSetCSMap_mk {X : Box EucObj} (F : ContinuousSystem X) :
    ststSetCSMap (CSQuot.mk F) = MatSQuot.mk F.steadyStateMatrix :=
  CSQuot.lift_mk _ _ F

/-- Natural transformation `StstS : CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ MatSFunctor`
(Theorem 4.40). -/
noncomputable def ststSetCS : CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ MatSFunctor.{0} where
  app _ := ↾fun q ↦ ststSetCSMap q.down
  naturality _ _ φ := by
    ext ⟨q⟩
    obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
    change ststSetCSMap (CSQuot.wire φ (CSQuot.mk F)) =
      MatSQuot.wire (φ.map eucCarrier) (ststSetCSMap (CSQuot.mk F))
    rw [CSQuot.wire_mk, ststSetCSMap_mk, ststSetCSMap_mk, MatSQuot.wire_mk,
      ← F.eulerApprox_steadyStateMatrix zero_lt_one,
      ← (F.wire φ).eulerApprox_steadyStateMatrix zero_lt_one, ContinuousSystem.eulerApprox_wire]
    exact (MatSQuot.sound (DiscreteSystem.steadyStateMatrixWireIso (φ.map eucCarrier)
      (F.eulerApprox 1))).symm

@[simp] lemma ststSetCS_app (X : Box EucObj) :
    ststSetCS.app X = ↾fun q : ULift.{1} (CSQuot X) ↦ ststSetCSMap q.down := by rfl

/-- Compatibility of `StstS` with Euler `ε`-approximation for every `ε > 0`. -/
theorem appxNatTrans_comp_ststSetDS {ε : ℝ} (hε : 0 < ε) :
    appxNatTrans ε ≫ Functor.whiskerLeft (Box.mapFunctor eucCarrier) ststSetDS.{0} =
      ststSetCS := by
  ext X ⟨q⟩
  rw [NatTrans.comp_app, Functor.whiskerLeft_app]
  obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
  change (ststSetDS.{0}.app (X.map eucCarrier)) ((appxNatTrans ε).app X ⟨CSQuot.mk F⟩) =
    (ststSetCS.app X) ⟨CSQuot.mk F⟩
  rw [appxNatTrans_app, appxMap_mk, ststSetDS_app, ststSetCS_app]
  change ststSetDSMap (DSQuot.mk (F.eulerApprox ε)) = ststSetCSMap (CSQuot.mk F)
  rw [ststSetDSMap_mk, ststSetCSMap_mk, F.eulerApprox_steadyStateMatrix hε]

/-- Theorem 4.40 (`CS → MatS` part):
`ststSetCS` is a monoidal natural transformation. -/
noncomputable instance instIsMonoidalStstSetCS : NatTrans.IsMonoidal ststSetCS := by
  rw [← appxNatTrans_comp_ststSetDS zero_lt_one]; infer_instance

/-- Theorem 4.40 (`CS` triangle):
`ststSetCS ≫ whiskerLeft (Box.mapFunctor eucCarrier) cardMatS = ststCS`. -/
theorem ststSetCS_comp_cardMatS :
    ststSetCS ≫ Functor.whiskerLeft (Box.mapFunctor eucCarrier) cardMatS.{0} = ststCS := by
  ext X ⟨q⟩
  rw [NatTrans.comp_app, Functor.whiskerLeft_app]
  obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
  change (cardMatS.{0}.app (X.map eucCarrier)) ((ststSetCS.app X) ⟨CSQuot.mk F⟩) =
    (ststCS.app X) ⟨CSQuot.mk F⟩
  rw [ststSetCS_app, cardMatS_app, ststCS_app]
  change cardMatSMap (ststSetCSMap (CSQuot.mk F)) = ULift.up (CSQuot.mk F).steadyStatePortMatrix
  rw [ststSetCSMap_mk, cardMatSMap_mk, CSQuot.steadyStatePortMatrix_mk,
    F.steadyStateMatrix_cardPortMatrix]

/-- Entrywise cardinality of `ststSetCSMap q` agrees with `CSQuot.steadyStateCount`. -/
theorem MatSQuot.encard_ststSetCS {X : Box EucObj} (q : CSQuot X)
    (i : eucBoxIn X) (j : eucBoxOut X) :
    (ststSetCSMap q).encard i j = q.steadyStateCount i j := by
  obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
  rw [ststSetCSMap_mk, MatSQuot.encard_mk, CSQuot.steadyStateCount_mk,
    ContinuousSystem.steadyStateCount_eq_encard, ContinuousSystem.steadyStateMatrix_apply,
    ENat.card_coe_set_eq]

/-! ### 3. Euclidean-to-Linear Equivalences and Wiring/Unit Lemmas -/

/-- Object map `Euc → Lin` sending `E` (`ℝⁿ`) to `FGModuleCat.of ℝ (eucCarrier E)`. -/
@[expose] noncomputable def eucToLin (E : EucObj) : FGModuleCat.{0} ℝ :=
  FGModuleCat.of ℝ (eucCarrier E)

/-- Canonical `ℝ`-linear equivalence `linCarrier (eucToLin E) ≃ₗ[ℝ] eucCarrier E`. -/
@[expose] noncomputable def eucToLinCarrierEquiv (E : EucObj) :
    linCarrier (eucToLin E) ≃ₗ[ℝ] eucCarrier E where
  toFun x := x; invFun x := x; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma eucToLinCarrierEquiv_apply (E : EucObj) (x : linCarrier (eucToLin E)) :
    eucToLinCarrierEquiv E x = x := by rfl

@[simp] lemma eucToLinCarrierEquiv_symm_apply (E : EucObj) (x : eucCarrier E) :
    (eucToLinCarrierEquiv E).symm x = x := by rfl

/-- Canonical `ℝ`-linear equivalence between dependent products over
`(P.map eucToLin).map linCarrier` and `P.map eucCarrier`. -/
@[expose] noncomputable def eucToLinTypeProdEquiv (P : TypedFinSet EucObj) :
    TypeProd ((P.map eucToLin).map linCarrier) ≃ₗ[ℝ] TypeProd (P.map eucCarrier) where
  toFun x p := eucToLinCarrierEquiv (P.typeOf p) (x p)
  invFun x p := (eucToLinCarrierEquiv (P.typeOf p)).symm (x p)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Canonical `ℝ`-linear equivalence `linBoxIn (X.map eucToLin) ≃ₗ[ℝ] eucBoxIn X`. -/
noncomputable abbrev eucToLinInEquiv (X : Box EucObj) :
    linBoxIn (X.map eucToLin) ≃ₗ[ℝ] eucBoxIn X :=
  eucToLinTypeProdEquiv X.inp

/-- Canonical `ℝ`-linear equivalence `linBoxOut (X.map eucToLin) ≃ₗ[ℝ] eucBoxOut X`. -/
noncomputable abbrev eucToLinOutEquiv (X : Box EucObj) :
    linBoxOut (X.map eucToLin) ≃ₗ[ℝ] eucBoxOut X :=
  eucToLinTypeProdEquiv X.outp

@[simp] lemma eucToLinInEquiv_apply (X : Box EucObj) (x : linBoxIn (X.map eucToLin))
    (p : (X.inp.map eucCarrier).ports) : eucToLinInEquiv X x p = x p := by rfl

@[simp] lemma eucToLinOutEquiv_apply (X : Box EucObj) (x : linBoxOut (X.map eucToLin))
    (q : (X.outp.map eucCarrier).ports) : eucToLinOutEquiv X x q = x q := by rfl

section LinearizationHelpers

open TypedFinSet (inlPort inrPort mapPortEquiv emptyElim)
open WiringDiagram (inHom outHom)
open TypedFinSetHom (comp_apply inl_apply inr_apply map_apply sumElim_inlPort
  sumElim_inrPort sumMap_inlPort sumMap_inrPort mapSumIso_inv_inlPort)

private lemma cast_euc_lin_eq {A B : EucObj} (h : A = B) (x : linCarrier (eucToLin A)) :
    cast (congrArg eucCarrier h) (eucToLinCarrierEquiv A x) =
      cast (congrArg (linCarrier ∘ eucToLin) h) x := by
  subst h; rfl

lemma mapParIn_eq_eucParIn (X₁ X₂ : Box EucObj) (x : eucBoxIn (X₁.par X₂)) :
    mapParInEquiv eucCarrier X₁ X₂ x = eucParInCLE X₁ X₂ x := by
  ext p <;> simp <;> rfl

lemma mapParOut_eq_eucParOut (X₁ X₂ : Box EucObj) (x : eucBoxOut (X₁.par X₂)) :
    mapParOutEquiv eucCarrier X₁ X₂ x = eucParOutCLE X₁ X₂ x := by
  ext p <;> simp <;> rfl

private lemma eucToLinInEquiv_vinp {X Y : Box EucObj} (φ : X ⟶ Y)
    (y : linBoxIn (Y.map eucToLin)) (x : linBoxOut (X.map eucToLin)) :
    eucToLinInEquiv X (vinp ((φ.map eucToLin).map linCarrier) (y, x)) =
      vinp (φ.map eucCarrier) (eucToLinInEquiv Y y, eucToLinOutEquiv X x) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X.inp).surjective p
  rw [eucToLinInEquiv_apply]
  rcases TypedFinSet.sumCases
    (motive := fun w ↦ (∃ q, w = inlPort q) ∨ (∃ q, w = inrPort q))
    (fun q ↦ Or.inl ⟨q, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) (inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have ht : Y.inp.typeOf q = X.inp.typeOf p := by simpa [hq] using (inHom φ).type_eq_apply p
    have hlin := vinp_apply_inlPort ((φ.map eucToLin).map linCarrier) y x
      (mapPortEquiv linCarrier (X.map eucToLin).inp (mapPortEquiv eucToLin X.inp p))
      (q := mapPortEquiv linCarrier (Y.map eucToLin).inp (mapPortEquiv eucToLin Y.inp q))
      (by simp [hq]) (congrArg (linCarrier ∘ eucToLin) ht)
    have heuc := vinp_apply_inlPort (φ.map eucCarrier)
      (eucToLinInEquiv Y y) (eucToLinOutEquiv X x) (mapPortEquiv eucCarrier X.inp p)
      (q := mapPortEquiv eucCarrier Y.inp q) (by simp [hq]) (congrArg eucCarrier ht)
    exact (congrArg (eucToLinCarrierEquiv _) hlin).trans (heuc ▸ (cast_euc_lin_eq ht _).symm)
  · have ht : X.outp.typeOf q = X.inp.typeOf p := by simpa [hq] using (inHom φ).type_eq_apply p
    have hlin := vinp_apply_inrPort ((φ.map eucToLin).map linCarrier) y x
      (mapPortEquiv linCarrier (X.map eucToLin).inp (mapPortEquiv eucToLin X.inp p))
      (q := mapPortEquiv linCarrier (X.map eucToLin).outp (mapPortEquiv eucToLin X.outp q))
      (by simp [hq]) (congrArg (linCarrier ∘ eucToLin) ht)
    have heuc := vinp_apply_inrPort (φ.map eucCarrier)
      (eucToLinInEquiv Y y) (eucToLinOutEquiv X x) (mapPortEquiv eucCarrier X.inp p)
      (q := mapPortEquiv eucCarrier X.outp q) (by simp [hq]) (congrArg eucCarrier ht)
    exact (congrArg (eucToLinCarrierEquiv _) hlin).trans (heuc ▸ (cast_euc_lin_eq ht _).symm)

lemma eucToLinInEquiv_wireDerivIn {X Y : Box EucObj} (φ : X ⟶ Y)
    (y : linBoxIn (Y.map eucToLin)) :
    eucToLinInEquiv X (wireDerivIn (φ.map eucToLin) y) =
      vinpEucCLM φ (eucToLinInEquiv Y y, 0) := by
  rw [wireDerivIn_apply, eucToLinInEquiv_vinp, map_zero, vinpEucCLM_apply]

lemma eucToLinInEquiv_wireDerivMid {X Y : Box EucObj} (φ : X ⟶ Y)
    (x : linBoxOut (X.map eucToLin)) :
    eucToLinInEquiv X (wireDerivMid (φ.map eucToLin) x) =
      vinpEucCLM φ (0, eucToLinOutEquiv X x) := by
  rw [wireDerivMid_apply, eucToLinInEquiv_vinp, map_zero, vinpEucCLM_apply]

lemma eucToLinOutEquiv_wireDerivOut {X Y : Box EucObj} (φ : X ⟶ Y)
    (x : linBoxOut (X.map eucToLin)) :
    eucToLinOutEquiv Y (wireDerivOut (φ.map eucToLin) x) =
      voutpEucCLM φ (eucToLinOutEquiv X x) := by
  funext q; obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier Y.outp).surjective q
  have ht := (outHom φ).type_eq_apply q
  rw [eucToLinOutEquiv_apply, wireDerivOut_apply, voutpEucCLM_apply]
  change eucToLinCarrierEquiv (Y.outp.typeOf q)
      (voutp ((φ.map eucToLin).map linCarrier) x
        (mapPortEquiv linCarrier (Y.map eucToLin).outp (mapPortEquiv eucToLin Y.outp q))) =
    voutp (φ.map eucCarrier) (eucToLinOutEquiv X x) (mapPortEquiv eucCarrier Y.outp q)
  have hlin := voutp_apply_of_eq ((φ.map eucToLin).map linCarrier) x
    (mapPortEquiv linCarrier (Y.map eucToLin).outp (mapPortEquiv eucToLin Y.outp q))
    (q := mapPortEquiv linCarrier (X.map eucToLin).outp
      (mapPortEquiv eucToLin X.outp (outHom φ q))) (by simp)
    (congrArg (linCarrier ∘ eucToLin) ht)
  have heuc := voutp_apply_of_eq (φ.map eucCarrier) (eucToLinOutEquiv X x)
    (mapPortEquiv eucCarrier Y.outp q)
    (q := mapPortEquiv eucCarrier X.outp (outHom φ q)) (by simp) (congrArg eucCarrier ht)
  rw [hlin, heuc]; exact (cast_euc_lin_eq ht _).symm

section MapParIsoLin

private noncomputable abbrev lPar (X₁ X₂ : Box EucObj) := (Box.mapParIso eucToLin X₁ X₂).hom
private noncomputable abbrev lmp (P : TypedFinSet EucObj) := mapPortEquiv eucToLin P
private abbrev lDropOut (X : Box EucObj) : Box EucObj := ⟨X.inp, TypedFinSet.empty EucObj⟩
private abbrev lDropIn (X : Box EucObj) : Box EucObj := ⟨TypedFinSet.empty EucObj, X.outp⟩
private noncomputable def lToDropOut (X : Box EucObj) : X ⟶ lDropOut X :=
  WiringDiagram.mkHom (TypedFinSetHom.inl X.inp X.outp) (TypedFinSetHom.ofEmpty X.outp)
private noncomputable def lFromClosedDropOut (X : Box EucObj) : Box.closed EucObj ⟶ lDropOut X :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)
private noncomputable def lFromDropIn (X : Box EucObj) : lDropIn X ⟶ X :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (𝟙 X.outp)
private noncomputable def lFromDropInClosed (X : Box EucObj) : lDropIn X ⟶ Box.closed EucObj :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)

private lemma lPort_cases {C : Type*} {P Q : TypedFinSet C} (x : (P.sum Q).ports) :
    (∃ p, x = inlPort p) ∨ (∃ q, x = inrPort q) :=
  TypedFinSet.sumCases (motive := fun x ↦ (∃ p, x = inlPort p) ∨ (∃ q, x = inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

private lemma linlPort_ne_inrPort {C : Type*} {P Q : TypedFinSet C} {p : P.ports} {q : Q.ports}
    (h : inlPort p = inrPort q) : False := by
  have h' := congrArg (TypedFinSet.sumEquiv P Q) h
  rw [TypedFinSet.sumEquiv_inlPort, TypedFinSet.sumEquiv_inrPort] at h'; cases h'

private lemma mapFunctor_ε_eq :
    Functor.LaxMonoidal.ε (Box.mapFunctor eucToLin) = (Box.mapClosedIso eucToLin).hom := rfl

private lemma inHom_lPar_dropOut_closed (X : Box EucObj) (p : X.inp.ports) :
    inHom (lPar (lDropOut X) (Box.closed EucObj)) (inlPort (lmp X.inp p)) =
      inlPort (lmp (X.inp.sum (TypedFinSet.empty EucObj)) (inlPort p)) := by
  have h := congrArg (fun f : ((lDropOut X).map eucToLin).par
      (Box.closed (FGModuleCat.{0} ℝ)) ⟶ _ ↦ inHom f (inlPort (lmp X.inp p)))
    (Functor.LaxMonoidal.right_unitality (Box.mapFunctor eucToLin) (lDropOut X))
  rw [mapFunctor_ε_eq] at h
  simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.laxMonoidal_mapFunctor_μ,
    Box.monoidal_rightUnitor, Box.monoidal_tensorObj, Box.monoidal_tensorUnit,
    Box.monoidal_whiskerLeft, WiringDiagram.inHom_boxRightUnitor_hom, comp_apply,
    TypedFinSetHom.sumEmpty_hom_inl, inl_apply, WiringDiagram.inHom_comp,
    WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_id, sumMap_inlPort,
    sumElim_inlPort] at h
  rcases lPort_cases (inHom (lPar (lDropOut X) (Box.closed EucObj))
      (inlPort (lmp X.inp p))) with ⟨y, hy⟩ | ⟨e, _⟩
  · rw [hy] at h ⊢
    obtain ⟨y', rfl⟩ := (lmp (X.inp.sum (TypedFinSet.empty EucObj))).surjective y
    rcases lPort_cases y' with ⟨p', rfl⟩ | ⟨e, rfl⟩
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_map,
        WiringDiagram.inHom_boxRightUnitor_hom, TypedFinSetHom.sumEmpty_hom_inl, inl_apply,
        map_apply, mapSumIso_inv_inlPort, sumMap_inlPort, TypedFinSetHom.id_apply] at h
      obtain rfl := (lmp X.inp).injective (TypedFinSet.inlPort_injective h.symm); rfl
    · exact emptyElim e
  · rcases lPort_cases e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact emptyElim ((lmp _).symm e)

private lemma inHom_lPar_inlPort (X₁ X₂ : Box EucObj) (p : X₁.inp.ports) :
    inHom (lPar X₁ X₂) (inlPort (lmp X₁.inp p)) =
      inlPort (lmp (X₁.inp.sum X₂.inp) (inlPort p)) := by
  have hdrop : inHom (lPar (lDropOut X₁) (lDropOut X₂)) (inlPort (lmp X₁.inp p)) =
      inlPort (lmp (X₁.inp.sum X₂.inp) (inlPort p)) := by
    have h := congrArg (fun f : ((lDropOut X₁).map eucToLin).par
        ((Box.closed EucObj).map eucToLin) ⟶ _ ↦ inHom f (inlPort (lmp X₁.inp p)))
      (Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucToLin)
        (𝟙 (lDropOut X₁)) (lFromClosedDropOut X₂))
    simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.monoidal_tensorObj,
      Box.monoidal_tensorHom, Box.laxMonoidal_mapFunctor_μ, WiringDiagram.inHom_comp, comp_apply,
      WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_map, WiringDiagram.inHom_id, inl_apply,
      map_apply, mapSumIso_inv_inlPort, sumElim_inlPort, sumMap_inlPort, TypedFinSetHom.id_apply,
      inHom_lPar_dropOut_closed X₁ p] at h
    rcases lPort_cases (inHom (lPar (lDropOut X₁) (lDropOut X₂)) (inlPort (lmp X₁.inp p))) with
      ⟨y, hy⟩ | ⟨e, _⟩
    · rw [hy] at h ⊢; simpa only [sumMap_inlPort, TypedFinSetHom.id_apply] using h
    · rcases lPort_cases e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact emptyElim ((lmp _).symm e)
  have h := congrArg (fun f : (X₁.map eucToLin).par (X₂.map eucToLin) ⟶ _ ↦
    inHom f (inlPort (lmp X₁.inp p)))
    (Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucToLin) (lToDropOut X₁) (lToDropOut X₂))
  simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.monoidal_tensorObj, Box.monoidal_tensorHom,
    Box.laxMonoidal_mapFunctor_μ, WiringDiagram.inHom_comp, comp_apply,
    WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_map, lToDropOut, WiringDiagram.inHom_mkHom,
    inl_apply, map_apply, mapSumIso_inv_inlPort, sumMap_inlPort, sumElim_inlPort,
    TypedFinSetHom.id_apply, hdrop] at h
  rcases lPort_cases (inHom (lPar X₁ X₂) (inlPort (lmp X₁.inp p))) with ⟨y, hy⟩ | ⟨w, hw⟩
  · rw [hy] at h ⊢
    obtain ⟨y', rfl⟩ := (lmp (X₁.inp.sum X₂.inp)).surjective y
    rcases lPort_cases y' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [sumElim_inlPort, comp_apply,
      WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_par_inrPort, WiringDiagram.inHom_mkHom,
      inl_apply, inr_apply, sumMap_inlPort, map_apply, mapSumIso_inv_inlPort,
      TypedFinSetHom.id_apply] at h
    · exact h.symm
    · exact h.symm
  · rw [hw] at h; simp only [sumElim_inrPort, inr_apply] at h
    exact False.elim (linlPort_ne_inrPort h)

private lemma inHom_lPar_inrPort (X₁ X₂ : Box EucObj) (q : X₂.inp.ports) :
    inHom (lPar X₁ X₂) (inrPort (lmp X₂.inp q)) =
      inlPort (lmp (X₁.inp.sum X₂.inp) (inrPort q)) := by
  have h := congrArg (fun f : (X₁.map eucToLin).par (X₂.map eucToLin) ⟶ _ ↦
    inHom f (inrPort (lmp X₂.inp q)))
    (Functor.LaxBraided.braided (F := Box.mapFunctor eucToLin) X₁ X₂)
  simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.monoidal_tensorObj, Box.monoidal_braiding,
    Box.laxMonoidal_mapFunctor_μ, WiringDiagram.inHom_comp, comp_apply,
    WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inr, inl_apply, sumElim_inlPort,
    sumMap_inlPort, TypedFinSetHom.id_apply, inHom_lPar_inlPort X₂ X₁ q] at h
  rcases lPort_cases (inHom (lPar X₁ X₂) (inrPort (lmp X₂.inp q))) with ⟨y, hy⟩ | ⟨w, hw⟩
  · rw [hy] at h ⊢
    obtain ⟨y', rfl⟩ := (lmp (X₁.inp.sum X₂.inp)).surjective y
    rcases lPort_cases y' with ⟨_, rfl⟩ | ⟨q', rfl⟩
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_map,
        WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inl, inl_apply, map_apply,
        mapSumIso_inv_inlPort, sumMap_inlPort, TypedFinSetHom.id_apply] at h
      exact False.elim <| linlPort_ne_inrPort <|
        ((lmp (X₂.inp.sum X₁.inp)).injective (TypedFinSet.inlPort_injective h)).symm
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_map,
        WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inr, inl_apply, map_apply,
        mapSumIso_inv_inlPort, sumMap_inlPort, TypedFinSetHom.id_apply] at h
      obtain rfl := TypedFinSet.inlPort_injective <|
        (lmp (X₂.inp.sum X₁.inp)).injective (TypedFinSet.inlPort_injective h)
      rfl
  · rw [hw] at h; simp only [sumElim_inrPort, inr_apply] at h
    exact False.elim (linlPort_ne_inrPort h.symm)

private lemma outHom_lPar_dropIn_closed (X : Box EucObj) (q : X.outp.ports) :
    outHom (lPar (lDropIn X) (Box.closed EucObj))
      (lmp (X.outp.sum (TypedFinSet.empty EucObj)) (inlPort q)) = inlPort (lmp X.outp q) := by
  have h := congrArg (fun f : ((lDropIn X).map eucToLin).par
      (Box.closed (FGModuleCat.{0} ℝ)) ⟶ _ ↦ outHom f (lmp X.outp q))
    (Functor.LaxMonoidal.right_unitality (Box.mapFunctor eucToLin) (lDropIn X))
  rw [mapFunctor_ε_eq] at h
  simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.laxMonoidal_mapFunctor_μ,
    Box.monoidal_rightUnitor, Box.monoidal_tensorObj, Box.monoidal_tensorUnit,
    Box.monoidal_whiskerLeft, WiringDiagram.outHom_boxRightUnitor_hom,
    TypedFinSetHom.sumEmpty_inv_apply, WiringDiagram.outHom_comp, comp_apply,
    WiringDiagram.outHom_map, map_apply] at h
  rcases lPort_cases (outHom (lPar (lDropIn X) (Box.closed EucObj))
      (lmp (X.outp.sum (TypedFinSet.empty EucObj)) (inlPort q))) with ⟨_, hq'⟩ | ⟨e, _⟩
  · rw [hq'] at h ⊢
    simp only [WiringDiagram.outHom_par, sumMap_inlPort, WiringDiagram.outHom_id,
      TypedFinSetHom.id_apply] at h
    exact h.symm
  · exact emptyElim ((lmp _).symm e)

private lemma outHom_lPar_inlPort (X₁ X₂ : Box EucObj) (q : X₁.outp.ports) :
    outHom (lPar X₁ X₂) (lmp (X₁.outp.sum X₂.outp) (inlPort q)) = inlPort (lmp X₁.outp q) := by
  have hdrop : outHom (lPar (lDropIn X₁) (lDropIn X₂)) (lmp (X₁.outp.sum X₂.outp) (inlPort q)) =
      inlPort (lmp X₁.outp q) := by
    have h := congrArg (fun f : _ ⟶ ((lDropIn X₁).par (Box.closed EucObj)).map eucToLin ↦
      outHom f (lmp (X₁.outp.sum (TypedFinSet.empty EucObj)) (inlPort q)))
      (Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucToLin)
        (𝟙 (lDropIn X₁)) (lFromDropInClosed X₂))
    simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.monoidal_tensorObj,
      Box.monoidal_tensorHom, Box.laxMonoidal_mapFunctor_μ, WiringDiagram.outHom_comp, comp_apply,
      WiringDiagram.outHom_map, WiringDiagram.outHom_par, sumMap_inlPort, WiringDiagram.outHom_id,
      TypedFinSetHom.id_apply, map_apply, outHom_lPar_dropIn_closed X₁ q] at h
    exact h.symm
  have h := congrArg (fun f : _ ⟶ (X₁.par X₂).map eucToLin ↦
    outHom f (lmp (X₁.outp.sum X₂.outp) (inlPort q)))
    (Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucToLin) (lFromDropIn X₁) (lFromDropIn X₂))
  simp only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.monoidal_tensorObj, Box.monoidal_tensorHom,
    Box.laxMonoidal_mapFunctor_μ, WiringDiagram.outHom_comp, comp_apply, WiringDiagram.outHom_map,
    WiringDiagram.outHom_par, sumMap_inlPort, lFromDropIn, WiringDiagram.outHom_mkHom,
    TypedFinSetHom.id_apply, map_apply, hdrop] at h
  rcases lPort_cases (outHom (lPar X₁ X₂) (lmp (X₁.outp.sum X₂.outp) (inlPort q))) with
    ⟨q', hq'⟩ | ⟨q', hq'⟩
  · rw [hq'] at h ⊢; obtain ⟨q'', rfl⟩ := (lmp X₁.outp).surjective q'
    simp only [sumMap_inlPort, map_apply, TypedFinSetHom.id_apply] at h; exact h
  · rw [hq'] at h; obtain ⟨q'', rfl⟩ := (lmp X₂.outp).surjective q'
    simp only [sumMap_inrPort, map_apply, TypedFinSetHom.id_apply] at h
    exact False.elim (linlPort_ne_inrPort h.symm)

private lemma outHom_lPar_inrPort (X₁ X₂ : Box EucObj) (q : X₂.outp.ports) :
    outHom (lPar X₁ X₂) (lmp (X₁.outp.sum X₂.outp) (inrPort q)) = inrPort (lmp X₂.outp q) := by
  have h := congrArg (fun f : _ ⟶ (X₂.par X₁).map eucToLin ↦
    outHom f (lmp (X₂.outp.sum X₁.outp) (inlPort q)))
    (Functor.LaxBraided.braided (F := Box.mapFunctor eucToLin) X₁ X₂)
  simpa only [Box.mapFunctor_obj, Box.mapFunctor_map, Box.monoidal_tensorObj, Box.monoidal_braiding,
    Box.laxMonoidal_mapFunctor_μ, WiringDiagram.outHom_comp, comp_apply, WiringDiagram.outHom_map,
    WiringDiagram.outHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inl, map_apply,
    outHom_lPar_inlPort X₂ X₁ q] using h

end MapParIsoLin

lemma wireDerivMid_mapParIso (X₁ X₂ : Box EucObj) :
    wireDerivMid (Box.mapParIso eucToLin X₁ X₂).hom = 0 := by
  apply LinearMap.ext; intro x; funext p
  rw [LinearMap.zero_apply, Pi.zero_apply]
  obtain ⟨p, rfl⟩ :=
    (mapPortEquiv linCarrier ((X₁.map eucToLin).par (X₂.map eucToLin)).inp).surjective p
  refine TypedFinSet.sumCases
    (motive := fun p ↦ wireDerivMid (Box.mapParIso eucToLin X₁ X₂).hom x
      (mapPortEquiv linCarrier ((X₁.map eucToLin).par (X₂.map eucToLin)).inp p) = 0)
    (fun p₁ ↦ ?_) (fun p₂ ↦ ?_) p
  · obtain ⟨q₁, rfl⟩ := (mapPortEquiv eucToLin X₁.inp).surjective p₁
    exact wireDerivMid_apply_inlPort (Box.mapParIso eucToLin X₁ X₂).hom x
      (inlPort (mapPortEquiv eucToLin X₁.inp q₁))
      (q := mapPortEquiv eucToLin (X₁.inp.sum X₂.inp) (inlPort q₁))
      (inHom_lPar_inlPort X₁ X₂ q₁)
  · obtain ⟨q₂, rfl⟩ := (mapPortEquiv eucToLin X₂.inp).surjective p₂
    exact wireDerivMid_apply_inlPort (Box.mapParIso eucToLin X₁ X₂).hom x
      (inrPort (mapPortEquiv eucToLin X₂.inp q₂))
      (q := mapPortEquiv eucToLin (X₁.inp.sum X₂.inp) (inrPort q₂))
      (inHom_lPar_inrPort X₁ X₂ q₂)

lemma parIn_wireDerivIn_mapParIso (X₁ X₂ : Box EucObj)
    (y : linBoxIn ((X₁.par X₂).map eucToLin)) :
    (eucToLinInEquiv X₁ (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
        (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom y)).1,
      eucToLinInEquiv X₂ (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
        (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom y)).2) =
      eucParInCLE X₁ X₂ (eucToLinInEquiv (X₁.par X₂) y) := by
  ext p
  · obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier X₁.inp).surjective p
    rw [eucParInCLE_apply_fst, parInLinearEquiv_apply_fst]
    dsimp only [eucToLinInEquiv, eucToLinTypeProdEquiv, eucToLinCarrierEquiv]
    change wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom y
        (mapPortEquiv linCarrier ((X₁.map eucToLin).par (X₂.map eucToLin)).inp
          (inlPort (mapPortEquiv eucToLin X₁.inp q))) =
      y (mapPortEquiv linCarrier ((X₁.par X₂).map eucToLin).inp
        (mapPortEquiv eucToLin (X₁.inp.sum X₂.inp) (inlPort q)))
    exact wireDerivIn_apply_inlPort (Box.mapParIso eucToLin X₁ X₂).hom y
      (inlPort (mapPortEquiv eucToLin X₁.inp q))
      (q := mapPortEquiv eucToLin (X₁.inp.sum X₂.inp) (inlPort q))
      (inHom_lPar_inlPort X₁ X₂ q) rfl
  · obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier X₂.inp).surjective p
    rw [eucParInCLE_apply_snd, parInLinearEquiv_apply_snd]
    dsimp only [eucToLinInEquiv, eucToLinTypeProdEquiv, eucToLinCarrierEquiv]
    change wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom y
        (mapPortEquiv linCarrier ((X₁.map eucToLin).par (X₂.map eucToLin)).inp
          (inrPort (mapPortEquiv eucToLin X₂.inp q))) =
      y (mapPortEquiv linCarrier ((X₁.par X₂).map eucToLin).inp
        (mapPortEquiv eucToLin (X₁.inp.sum X₂.inp) (inrPort q)))
    exact wireDerivIn_apply_inlPort (Box.mapParIso eucToLin X₁ X₂).hom y
      (inrPort (mapPortEquiv eucToLin X₂.inp q))
      (q := mapPortEquiv eucToLin (X₁.inp.sum X₂.inp) (inrPort q))
      (inHom_lPar_inrPort X₁ X₂ q) rfl

lemma out_wireDerivOut_mapParIso (X₁ X₂ : Box EucObj)
    (x₁ : linBoxOut (X₁.map eucToLin)) (x₂ : linBoxOut (X₂.map eucToLin)) :
    eucToLinOutEquiv (X₁.par X₂)
      (wireDerivOut (Box.mapParIso eucToLin X₁ X₂).hom
        ((parOutLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)).symm (x₁, x₂))) =
      (eucParOutCLE X₁ X₂).symm (eucToLinOutEquiv X₁ x₁, eucToLinOutEquiv X₂ x₂) := by
  funext q; obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier (X₁.outp.sum X₂.outp)).surjective q
  refine TypedFinSet.sumCases
    (motive := fun q ↦
      eucToLinOutEquiv (X₁.par X₂) (wireDerivOut (Box.mapParIso eucToLin X₁ X₂).hom
        ((parOutLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)).symm (x₁, x₂)))
        (mapPortEquiv eucCarrier (X₁.outp.sum X₂.outp) q) =
      (eucParOutCLE X₁ X₂).symm (eucToLinOutEquiv X₁ x₁, eucToLinOutEquiv X₂ x₂)
        (mapPortEquiv eucCarrier (X₁.outp.sum X₂.outp) q))
    (fun q₁ ↦ ?_) (fun q₂ ↦ ?_) q
  · rw [eucToLinOutEquiv_apply, wireDerivOut_apply, eucParOutCLE_symm_inlPort,
      eucToLinOutEquiv_apply]
    change voutp ((Box.mapParIso eucToLin X₁ X₂).hom.map linCarrier) _
        (mapPortEquiv linCarrier ((X₁.par X₂).map eucToLin).outp
          (mapPortEquiv eucToLin (X₁.outp.sum X₂.outp) (inlPort q₁))) = _
    refine (voutp_apply_of_eq ((Box.mapParIso eucToLin X₁ X₂).hom.map linCarrier) _ _
      (q := mapPortEquiv linCarrier ((X₁.map eucToLin).par (X₂.map eucToLin)).outp
        (inlPort (mapPortEquiv eucToLin X₁.outp q₁)))
      (by simp [outHom_lPar_inlPort X₁ X₂ q₁]) rfl).trans ?_
    exact parOutLinearEquiv_symm_inlPort (X₁.map eucToLin) (X₂.map eucToLin) x₁ x₂ _
  · rw [eucToLinOutEquiv_apply, wireDerivOut_apply, eucParOutCLE_symm_inrPort,
      eucToLinOutEquiv_apply]
    change voutp ((Box.mapParIso eucToLin X₁ X₂).hom.map linCarrier) _
        (mapPortEquiv linCarrier ((X₁.par X₂).map eucToLin).outp
          (mapPortEquiv eucToLin (X₁.outp.sum X₂.outp) (inrPort q₂))) = _
    refine (voutp_apply_of_eq ((Box.mapParIso eucToLin X₁ X₂).hom.map linCarrier) _ _
      (q := mapPortEquiv linCarrier ((X₁.map eucToLin).par (X₂.map eucToLin)).outp
        (inrPort (mapPortEquiv eucToLin X₂.outp q₂)))
      (by simp [outHom_lPar_inrPort X₁ X₂ q₂]) rfl).trans ?_
    exact parOutLinearEquiv_symm_inrPort (X₁.map eucToLin) (X₂.map eucToLin) x₁ x₂ _

lemma fderiv_prod_split {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {d : E₁ × E₂ → G} {a : E₁} {b : E₂} (hd : DifferentiableAt ℝ d (a, b))
    (v₁ : E₁) (v₂ : E₂) :
    fderiv ℝ d (a, b) (v₁, v₂) =
      fderiv ℝ (fun x ↦ d (x, b)) a v₁ + fderiv ℝ (fun y ↦ d (a, y)) b v₂ := by
  have h1 : fderiv ℝ (fun x ↦ d (x, b)) a =
      (fderiv ℝ d (a, b)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
    (hd.hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))).fderiv
  have h2 : fderiv ℝ (fun y ↦ d (a, y)) b =
      (fderiv ℝ d (a, b)).comp (ContinuousLinearMap.inr ℝ E₁ E₂) :=
    (hd.hasFDerivAt.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).fderiv
  have hsplit : (v₁, v₂) =
      ContinuousLinearMap.inl ℝ E₁ E₂ v₁ + ContinuousLinearMap.inr ℝ E₁ E₂ v₂ := by
    ext <;> simp
  rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add,
    ← hsplit]

lemma contDiff_dynamics_fst {X : Box EucObj} (F : ContinuousSystem X)
    (s₀ : eucCarrier F.State) : ContDiff ℝ ∞ (fun a ↦ F.dynamics (a, s₀)) :=
  F.smooth_dynamics.comp (contDiff_id.prodMk contDiff_const)

lemma contDiff_dynamics_snd {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) : ContDiff ℝ ∞ (fun s ↦ F.dynamics (i, s)) :=
  F.smooth_dynamics.comp (contDiff_const.prodMk contDiff_id)

lemma eucZero_eq_zero (s : eucCarrier ⟨0⟩) : s = 0 :=
  (EuclideanSpace.equiv (Fin 0) ℝ).injective (funext fun k ↦ Fin.elim0 k)

lemma lsQuot_unit_eq : LSQuot.unit.{0} = LSQuot.mk LinearSystem.unit.{0} := by
  have hlu := Functor.LaxMonoidal.left_unitality LSFunctor.{0} (Box.closed (FGModuleCat.{0} ℝ))
  rw [laxMonoidal_LSFunctor_ε, laxMonoidal_LSFunctor_μ, LSFunctor_map] at hlu
  have hunit : LSQuot.mk LinearSystem.unit.{0} =
      LSQuot.wire (λ_ (Box.closed (FGModuleCat.{0} ℝ))).hom
        (LSQuot.par LSQuot.unit.{0} (LSQuot.mk LinearSystem.unit.{0})) :=
    congrArg (fun f ↦ f (PUnit.unit, LSQuot.mk LinearSystem.unit.{0})) hlu
  obtain ⟨G, hGq⟩ := LSQuot.exists_mk LSQuot.unit.{0}
  have hG := hunit
  rw [← hGq] at hG ⊢
  rw [LSQuot.par_mk, LSQuot.wire_mk] at hG
  obtain ⟨e⟩ := LSQuot.mk_eq_iff.mp hG
  have hsub : ∀ x : G.State, x = 0 := fun x ↦ by
    obtain ⟨u, hu⟩ := e.equiv.surjective (x, PUnit.unit)
    have h0 : u = 0 := Subsingleton.elim (α := PUnit) u 0
    subst h0
    exact (congrArg Prod.fst hu).symm.trans (congrArg Prod.fst e.equiv.map_zero)
  exact LSQuot.mk_eq_iff.mpr ⟨{
    equiv :=
      { toFun := fun _ ↦ (0 : PUnit), invFun := fun _ ↦ (0 : G.State)
        left_inv := fun s ↦ (hsub s).symm
        right_inv := fun s ↦ (Subsingleton.elim (α := PUnit) s 0).symm
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    inMap_eq := LinearMap.ext fun _ ↦ Subsingleton.elim (α := PUnit) _ _
    midMap_eq := LinearMap.ext fun _ ↦ Subsingleton.elim (α := PUnit) _ _
    outMap_eq := LinearMap.ext fun _ ↦ funext fun p ↦
      emptyElim (C := FGModuleCat.{0} ℝ) (mapPortEquiv linCarrier _ |>.symm p) }⟩

lemma csQuot_unit_eq : CSQuot.unit = CSQuot.mk ContinuousSystem.unit := by
  have hlu := Functor.LaxMonoidal.left_unitality CSFunctor (Box.closed EucObj)
  rw [laxMonoidal_CSFunctor_ε, laxMonoidal_CSFunctor_μ, CSFunctor_map] at hlu
  have hunit : CSQuot.mk ContinuousSystem.unit =
      CSQuot.wire (λ_ (Box.closed EucObj)).hom
        (CSQuot.par CSQuot.unit (CSQuot.mk ContinuousSystem.unit)) :=
    congrArg (fun f ↦ (f (PUnit.unit, ULift.up (CSQuot.mk ContinuousSystem.unit))).down) hlu
  obtain ⟨G, hGq⟩ := CSQuot.exists_mk CSQuot.unit
  have hG := hunit
  rw [← hGq] at hG ⊢
  rw [CSQuot.par_mk, CSQuot.wire_mk] at hG
  obtain ⟨e⟩ := CSQuot.mk_eq_iff.mp hG
  have hsub : ∀ s : eucCarrier G.State, s = 0 := fun s ↦ by
    obtain ⟨u, hu⟩ := e.equiv.surjective
      (EuclideanSpace.finAddEquivProd.symm (s, (0 : eucCarrier ContinuousSystem.unit.State)))
    have hu0 : u = 0 := eucZero_eq_zero u
    rw [hu0, map_zero] at hu
    have hu' : (0 : eucCarrier ⟨G.State.dim + ContinuousSystem.unit.State.dim⟩) =
        EuclideanSpace.finAddEquivProd.symm (s, (0 : eucCarrier ContinuousSystem.unit.State)) :=
      hu
    have hf := congrArg (fun x ↦ (EuclideanSpace.finAddEquivProd x).1) hu'
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.map_zero] at hf
    exact hf.symm
  exact CSQuot.mk_eq_iff.mpr ⟨{
    equiv :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
        left_inv := fun s ↦ (hsub s).symm, right_inv := fun s ↦ (eucZero_eq_zero s).symm
        map_add' := fun _ _ ↦ (add_zero (0 : eucCarrier ContinuousSystem.unit.State)).symm
        map_smul' := fun _ _ ↦ (smul_zero _).symm }
    readout_eq := fun _ ↦ funext fun p ↦
      emptyElim (C := EucObj) (mapPortEquiv eucCarrier _ |>.symm p)
    dynamics_eq := fun _ _ ↦ rfl }⟩

private noncomputable def closedSliceCast {Q : Box EucObj ⥤ Type 1}
    (M : SliceSetMatrix eucCarrier Q (Box.closed EucObj))
    {i₁ i₂ : ((Box.closed EucObj).map eucCarrier).inVal}
    {j₁ j₂ : ((Box.closed EucObj).map eucCarrier).outVal}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (z : M.sets (i₁, j₁)) : M.sets (i₂, j₂) :=
  cast (congrArg M.sets (Prod.ext hi hj)) z

private lemma closedSliceCast_cancel {Q : Box EucObj ⥤ Type 1}
    (M : SliceSetMatrix eucCarrier Q (Box.closed EucObj))
    {i₁ i₂ : ((Box.closed EucObj).map eucCarrier).inVal}
    {j₁ j₂ : ((Box.closed EucObj).map eucCarrier).outVal}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (hi' : i₂ = i₁) (hj' : j₂ = j₁)
    (z : M.sets (i₁, j₁)) (w : M.sets (i₂, j₂)) (h : closedSliceCast M hi hj z = w) :
    closedSliceCast M hi' hj' w = z := by
  subst hi; subst hj; exact h.symm

private lemma closedSliceCast_assign {Q : Box EucObj ⥤ Type 1}
    (M : SliceSetMatrix eucCarrier Q (Box.closed EucObj))
    {i₁ i₂ : ((Box.closed EucObj).map eucCarrier).inVal}
    {j₁ j₂ : ((Box.closed EucObj).map eucCarrier).outVal}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (z : M.sets (i₁, j₁)) :
    M.assign i₂ j₂ (closedSliceCast M hi hj z) = M.assign i₁ j₁ z := by
  subst hi; subst hj; rfl

lemma matSQQuot_unit_eq :
    MatSQQuot.unit eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0}) =
      MatSQQuot.mk (SliceSetMatrix.unit eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0})) := by
  let Q := Box.mapFunctor eucToLin ⋙ LSFunctor.{0}
  have hlu := Functor.LaxMonoidal.left_unitality (MatSQFunctor eucCarrier Q) (Box.closed EucObj)
  rw [laxMonoidal_MatSQFunctor_ε, laxMonoidal_MatSQFunctor_μ, MatSQFunctor_map] at hlu
  have hunit : MatSQQuot.mk (SliceSetMatrix.unit eucCarrier Q) =
      MatSQQuot.wire (λ_ (Box.closed EucObj)).hom
        (MatSQQuot.par (MatSQQuot.unit eucCarrier Q)
          (MatSQQuot.mk (SliceSetMatrix.unit eucCarrier Q))) :=
    congrArg (fun f ↦ f (PUnit.unit, MatSQQuot.mk (SliceSetMatrix.unit eucCarrier Q))) hlu
  obtain ⟨M, hMq⟩ := MatSQQuot.exists_mk (MatSQQuot.unit eucCarrier Q)
  have hM := hunit
  rw [← hMq] at hM ⊢
  rw [MatSQQuot.par_mk, MatSQQuot.wire_mk] at hM
  simp only [Box.monoidal_tensorUnit] at hM
  obtain ⟨e⟩ := MatSQQuot.mk_eq_iff.mp hM
  have hclosedIn : ∀ a b : ((Box.closed EucObj).map eucCarrier).inVal, a = b :=
    fun _ _ ↦ funext fun p ↦ emptyElim (C := EucObj) (mapPortEquiv eucCarrier _ |>.symm p)
  have hclosedOut : ∀ a b : ((Box.closed EucObj).map eucCarrier).outVal, a = b :=
    fun _ _ ↦ funext fun p ↦ emptyElim (C := EucObj) (mapPortEquiv eucCarrier _ |>.symm p)
  have hlreq : (λ_ (Box.closed EucObj)).hom = (ρ_ (Box.closed EucObj)).hom := by
    apply WiringDiagram.hom_ext
    · ext p; rcases lPort_cases p with ⟨e, _⟩ | ⟨e, _⟩ <;> exact emptyElim (C := EucObj) e
    · ext p; exact emptyElim (C := EucObj) p
  refine MatSQQuot.sound
    { setsIso :=
        { equiv := fun i j ↦
            { toFun := fun _ ↦ PUnit.unit
              invFun := fun _ ↦
                closedSliceCast M (hclosedIn _ _) (hclosedOut _ _)
                  (e.setsIso.equiv i j PUnit.unit).2.1
              left_inv := fun x ↦ by
                let w := e.setsIso.equiv i j PUnit.unit
                let i' := (mapParInEquiv eucCarrier (Box.closed EucObj) (Box.closed EucObj)
                  (vinp (WiringDiagram.map eucCarrier (λ_ (Box.closed EucObj)).hom) (i, w.1.1))).1
                let j' := (mapParOutEquiv eucCarrier (Box.closed EucObj)
                  (Box.closed EucObj) w.1.1).1
                let a : ((M.par (SliceSetMatrix.unit eucCarrier Q)).wire
                    (λ_ (Box.closed EucObj)).hom).sets (i, j) :=
                  ⟨w.1, ⟨closedSliceCast M (hclosedIn i i') (hclosedOut j j') x, PUnit.unit⟩⟩
                have ha : a = w := (e.setsIso.equiv i j).symm.injective rfl
                exact closedSliceCast_cancel M (hclosedIn i i') (hclosedOut j j')
                  (hclosedIn i' i) (hclosedOut j' j) x w.2.1
                  (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp ha).2))
              right_inv := fun _ ↦ rfl } }
      assign_eq := fun i j x ↦ by
        let k₀ := (mapParOutEquiv eucCarrier (Box.closed EucObj) (Box.closed EucObj)).symm (j, j)
        let i' := (mapParInEquiv eucCarrier (Box.closed EucObj) (Box.closed EucObj)
          (vinp (WiringDiagram.map eucCarrier (λ_ (Box.closed EucObj)).hom) (i, k₀))).1
        let j' := (mapParOutEquiv eucCarrier (Box.closed EucObj) (Box.closed EucObj) k₀).1
        let x' : M.sets (i', j') := closedSliceCast M (hclosedIn i i') (hclosedOut j j') x
        let a : ((M.par (SliceSetMatrix.unit eucCarrier Q)).wire
            (λ_ (Box.closed EucObj)).hom).sets (i, j) := ⟨⟨k₀, hclosedOut _ _⟩, ⟨x', PUnit.unit⟩⟩
        have hea := e.assign_eq i j ((e.setsIso.equiv i j).symm a)
        rw [Equiv.apply_symm_apply] at hea
        let z := Functor.LaxMonoidal.μ Q (Box.closed EucObj) (Box.closed EucObj)
          (M.assign i' j' x', Functor.LaxMonoidal.ε Q PUnit.unit)
        have hwire : ((M.par (SliceSetMatrix.unit eucCarrier Q)).wire
            (λ_ (Box.closed EucObj)).hom).assign i j a = Q.map (ρ_ (Box.closed EucObj)).hom z :=
          congrArg (fun f ↦ Q.map f z) hlreq
        have hru : M.assign i' j' x' = Q.map (ρ_ (Box.closed EucObj)).hom z :=
          congrArg (fun f ↦ f (M.assign i' j' x', PUnit.unit))
            (Functor.LaxMonoidal.right_unitality Q (Box.closed EucObj))
        rw [hwire, ← hru] at hea
        exact (SliceSetMatrix.unit_assign eucCarrier Q i j PUnit.unit).trans
          (hea.symm.trans (closedSliceCast_assign M (hclosedIn i i') (hclosedOut j j') x)) }

end LinearizationHelpers

end Papers.arxiv_1512_00802
