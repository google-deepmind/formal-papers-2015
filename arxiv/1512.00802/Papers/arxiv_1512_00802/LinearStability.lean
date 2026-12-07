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
public import Papers.arxiv_1512_00802.LinearStabilityBase

/-!
# Steady-State Linearization and Linear Stability (Section 4.4.4)

Formalizes Section 4.4.4 (Examples 4.42, 4.46, Definition 4.45, and Theorem 4.47) of David I.
Spivak, *The steady states of coupled dynamical systems compose according to matrix arithmetic*
(`arXiv:1512.00802v2`), building on `LinearStabilityBase` (which formalizes Sections 4.4.2
Corollary 4.33 and 4.4.3 Theorem 4.40), proved under standard Lean axioms:

1. **Steady-state linearization** (`ContinuousSystem.linearizationAt`,
   `ContinuousSystem.ststLinearization`, `stLinMap`, `stLinNatTrans`,
   `instIsMonoidalStLinNatTrans`, `stLinMap_forget`): monoidal naturality of
   `StLin : CS → MatS_LS` assigning `(∂_{in} dyn, ∂_S dyn, ∂_S rdt)` to each steady state.
2. **Feedback stability example** (`boxExX`, `boxExY`, `feedbackExWD`, `sysExX`, `sysExY`):
   1D system `ẋ = 2x - 3b₁ + a`, `b₂ = x` with local Jacobian `(2)` stabilizing to `(-1)` under
   feedback `b₁ = b₂`, agreeing with `LS(φ)` on `StLin(sysExX)`.

## Main declarations

- `ContinuousSystem.linearizationAt`, `ContinuousSystem.ststLinearization`
- `ContinuousSystem.Iso.linearizationIso`, `ContinuousSystem.Iso.ststLinearizationIso`
- `ContinuousSystem.linearizationAt_wire`, `ContinuousSystem.linearizationAtPar`
- `stLinMap`, `stLinNatTrans`, `instIsMonoidalStLinNatTrans`, `stLinMap_forget`
- `boxExX`, `boxExY`, `feedbackExWD`, `sysExX`, `sysExY`
- `mem_steadyStateSet_sysExX`, `mem_steadyStateSet_sysExY`, `sysExX_linearizationAt_*`,
  `wireDeriv*_feedbackExWD`, `sysExY_linearizationAt_*`, `stLinMap_sysExY_eq_wire`

## Source correspondence

- Corollary 4.33 (`DS--Invariant.tex:2283-2293`): via `LinearStabilityBase`.
- Theorem 4.40 (`DS--Invariant.tex:2360-2378`): via `LinearStabilityBase`.
- Example 4.42 (`DS--Invariant.tex:2431-2459`), Example 4.46 (`2501-2532`):
  `boxExX`, `boxExY`, `feedbackExWD`, `sysExX`, `sysExY` and linearization theorems.
- Definition 4.45 (`DS--Invariant.tex:2490-2499`):
  `ContinuousSystem.linearizationAt`, `ContinuousSystem.ststLinearization`.
- Theorem 4.47 (`DS--Invariant.tex:2534-2553`): `stLinNatTrans`, `instIsMonoidalStLinNatTrans`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped ContDiff

/-! ### 1. Steady-State Linearization Functoriality and Monoidality (Definition 4.45,
  Theorem 4.47) -/

namespace ContinuousSystem

/-- Local linearization `(S, ∂_{in} dyn(i, s₀), ∂_S dyn(i, s₀), ∂_S rdt(s₀))` of `F` at `(i, s₀)`
(Definition 4.45, Eq. (29)). -/
@[expose] noncomputable def linearizationAt {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (s₀ : eucCarrier F.State) : LinearSystem (X.map eucToLin) where
  State := eucToLin F.State
  inMap := (eucToLinCarrierEquiv F.State).symm.toLinearMap.comp
    ((fderiv ℝ (fun a ↦ F.dynamics (a, s₀)) i).toLinearMap.comp (eucToLinInEquiv X).toLinearMap)
  midMap := (eucToLinCarrierEquiv F.State).symm.toLinearMap.comp
    ((fderiv ℝ (fun s ↦ F.dynamics (i, s)) s₀).toLinearMap.comp
      (eucToLinCarrierEquiv F.State).toLinearMap)
  outMap := (eucToLinOutEquiv X).symm.toLinearMap.comp
    ((fderiv ℝ F.readout s₀).toLinearMap.comp (eucToLinCarrierEquiv F.State).toLinearMap)

@[simp] lemma linearizationAt_State {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (s₀ : eucCarrier F.State) :
    (F.linearizationAt i s₀).State = eucToLin F.State := by rfl

@[simp] lemma linearizationAt_inMap_apply {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (s₀ : eucCarrier F.State) (a : linBoxIn (X.map eucToLin)) :
    eucToLinCarrierEquiv F.State ((F.linearizationAt i s₀).inMap a) =
      fderiv ℝ (fun x ↦ F.dynamics (x, s₀)) i (eucToLinInEquiv X a) := by rfl

@[simp] lemma linearizationAt_midMap_apply {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (s₀ : eucCarrier F.State) (v : eucToLin F.State) :
    eucToLinCarrierEquiv F.State ((F.linearizationAt i s₀).midMap v) =
      fderiv ℝ (fun s ↦ F.dynamics (i, s)) s₀ (eucToLinCarrierEquiv F.State v) := by rfl

@[simp] lemma linearizationAt_outMap_apply {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (s₀ : eucCarrier F.State) (v : eucToLin F.State) :
    eucToLinOutEquiv X ((F.linearizationAt i s₀).outMap v) =
      fderiv ℝ F.readout s₀ (eucToLinCarrierEquiv F.State v) := by rfl

/-- Steady-state linearization `StLin(F) : SliceSetMatrix eucCarrier (mapFunctor eucToLin ⋙ LS) X`
(Definition 4.45, Eq. (29)). -/
@[expose] noncomputable def ststLinearization {X : Box EucObj} (F : ContinuousSystem X) :
    SliceSetMatrix eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0}) X where
  sets := F.steadyStateMatrix
  assign i _ s := LSQuot.mk (F.linearizationAt i s.1)

@[simp] lemma ststLinearization_sets {X : Box EucObj} (F : ContinuousSystem X) :
    F.ststLinearization.sets = F.steadyStateMatrix := by rfl

@[simp] lemma ststLinearization_assign {X : Box EucObj} (F : ContinuousSystem X)
    (i : eucBoxIn X) (j : eucBoxOut X) (s : F.steadyStateMatrix (i, j)) :
    F.ststLinearization.assign i j s = LSQuot.mk (F.linearizationAt i s.1) := by rfl

/-- An isomorphism of continuous systems induces an isomorphism of local linearizations. -/
noncomputable def Iso.linearizationIso {X : Box EucObj} {F₁ F₂ : ContinuousSystem X}
    (e : Iso F₁ F₂) (i : eucBoxIn X) (s₀ : eucCarrier F₁.State) :
    LinearSystem.Iso (F₁.linearizationAt i s₀) (F₂.linearizationAt i (e.equiv s₀)) where
  equiv := (eucToLinCarrierEquiv F₁.State).trans
    (e.equiv.trans (eucToLinCarrierEquiv F₂.State).symm)
  inMap_eq := LinearMap.ext fun a ↦ by
    let eCLE := e.equiv.toContinuousLinearEquiv
    have hfun : (fun x ↦ F₂.dynamics (x, eCLE s₀)) = eCLE ∘ fun x ↦ F₁.dynamics (x, s₀) :=
      funext fun x ↦ e.dynamics_eq x s₀
    have hf := congrArg (fun f : eucBoxIn X → eucCarrier F₂.State ↦
      fderiv ℝ f i (eucToLinInEquiv X a)) hfun
    rw [eCLE.comp_fderiv] at hf; exact hf
  midMap_eq := LinearMap.ext fun v ↦ by
    let eCLE := e.equiv.toContinuousLinearEquiv
    have hfun : (fun s ↦ F₂.dynamics (i, s)) ∘ eCLE = eCLE ∘ fun s ↦ F₁.dynamics (i, s) :=
      funext fun s ↦ e.dynamics_eq i s
    have hd2 : DifferentiableAt ℝ (fun s ↦ F₂.dynamics (i, s)) (eCLE s₀) :=
      (contDiff_dynamics_snd F₂ i).differentiable (by simp) _
    have hf := congrArg (fun f : eucCarrier F₁.State → eucCarrier F₂.State ↦
      fderiv ℝ f s₀ (eucToLinCarrierEquiv F₁.State v)) hfun
    rw [fderiv_comp s₀ hd2 eCLE.differentiableAt, eCLE.fderiv, eCLE.comp_fderiv] at hf; exact hf
  outMap_eq := LinearMap.ext fun v ↦ by
    let eCLE := e.equiv.toContinuousLinearEquiv
    have hfun : F₂.readout ∘ eCLE = F₁.readout := funext e.readout_eq
    have hd2 : DifferentiableAt ℝ F₂.readout (eCLE s₀) :=
      F₂.smooth_readout.differentiable (by simp) _
    have hf := congrArg (fun f : eucCarrier F₁.State → eucBoxOut X ↦
      fderiv ℝ f s₀ (eucToLinCarrierEquiv F₁.State v)) hfun
    rw [fderiv_comp s₀ hd2 eCLE.differentiableAt, eCLE.fderiv] at hf; exact hf

/-- An isomorphism of continuous systems induces an isomorphism of steady-state linearizations. -/
noncomputable def Iso.ststLinearizationIso {X : Box EucObj} {F₁ F₂ : ContinuousSystem X}
    (e : Iso F₁ F₂) : SliceSetMatrix.Iso F₁.ststLinearization F₂.ststLinearization where
  setsIso :=
    { equiv := fun i j ↦
        { toFun := fun s ↦
            let hs := (F₁.mem_steadyStateSet i j s.1).mp s.2
            ⟨e.equiv s.1, (F₂.mem_steadyStateSet i j _).mpr
              ⟨(e.readout_eq s.1).trans hs.1, (e.dynamics_eq i s.1).trans (by rw [hs.2, map_zero])⟩⟩
          invFun := fun s ↦
            let hs := (F₂.mem_steadyStateSet i j s.1).mp s.2
            ⟨e.equiv.symm s.1, (F₁.mem_steadyStateSet i j _).mpr
              ⟨(e.readout_eq (e.equiv.symm s.1)).symm.trans (by rw [e.equiv.apply_symm_apply,
                hs.1]),
               e.equiv.injective (by rw [← e.dynamics_eq, e.equiv.apply_symm_apply, hs.2,
                 map_zero])⟩⟩
          left_inv := fun s ↦ Subtype.ext (e.equiv.symm_apply_apply s.1)
          right_inv := fun s ↦ Subtype.ext (e.equiv.apply_symm_apply s.1) } }
  assign_eq i j s := by
    change LSQuot.mk (F₂.linearizationAt i (e.equiv s.1)) = LSQuot.mk (F₁.linearizationAt i s.1)
    exact (LSQuot.mk_eq_iff.mpr ⟨e.linearizationIso i s.1⟩).symm

private lemma linearSystem_ext {X : Box (FGModuleCat.{0} ℝ)} {S : FGModuleCat.{0} ℝ}
    {in₁ in₂ : linBoxIn X →ₗ[ℝ] S} {mid₁ mid₂ : S →ₗ[ℝ] S} {out₁ out₂ : S →ₗ[ℝ] linBoxOut X}
    (hIn : in₁ = in₂) (hMid : mid₁ = mid₂) (hOut : out₁ = out₂) :
    LinearSystem.mk S in₁ mid₁ out₁ = LinearSystem.mk S in₂ mid₂ out₂ := by
  subst hIn; subst hMid; subst hOut; rfl

private lemma linearizationAt_wire_inMap {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X)
    (i : eucBoxIn Y) (s₀ : eucCarrier F.State) :
    ((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).wire
      (φ.map eucToLin)).inMap = ((F.wire φ).linearizationAt i s₀).inMap := by
  apply LinearMap.ext; intro y
  have hin : (fun z ↦ (F.wire φ).dynamics (z, s₀)) =
      (fun x ↦ F.dynamics (x, s₀)) ∘ fun z ↦ vinpEucCLM φ (z, F.readout s₀) :=
    funext fun z ↦ (ContinuousSystem.wire_dynamics φ F (z, s₀)).trans
      (congrArg (fun x ↦ F.dynamics (x, s₀)) (vinpEucCLM_apply φ (z, F.readout s₀)).symm)
  have hinner : HasFDerivAt (fun z ↦ vinpEucCLM φ (z, F.readout s₀))
      ((vinpEucCLM φ).comp (ContinuousLinearMap.inl ℝ (eucBoxIn Y) (eucBoxOut X))) i :=
    (vinpEucCLM φ).hasFDerivAt.comp i ((hasFDerivAt_id i).prodMk (hasFDerivAt_const _ i))
  have hd : DifferentiableAt ℝ (fun x ↦ F.dynamics (x, s₀))
      (vinpEucCLM φ (i, F.readout s₀)) := by
    rw [vinpEucCLM_apply]; exact (contDiff_dynamics_fst F s₀).differentiable (by simp) _
  have hc := fderiv_comp (f := fun z ↦ vinpEucCLM φ (z, F.readout s₀)) i hd hinner.differentiableAt
  rw [hinner.fderiv] at hc
  have hpt : vinpEucCLM φ (i, F.readout s₀) = vinp (φ.map eucCarrier) (i, F.readout s₀) :=
    vinpEucCLM_apply φ _
  have hf : fderiv ℝ (fun z ↦ (F.wire φ).dynamics (z, s₀)) i =
      (fderiv ℝ (fun x ↦ F.dynamics (x, s₀)) (vinp (φ.map eucCarrier) (i, F.readout s₀))).comp
        ((vinpEucCLM φ).comp (ContinuousLinearMap.inl ℝ (eucBoxIn Y) (eucBoxOut X))) :=
    (congrArg (fun f : eucBoxIn Y → eucCarrier F.State ↦ fderiv ℝ f i) hin).trans
      (hc.trans (by rw [hpt]))
  apply (eucToLinCarrierEquiv F.State).injective
  have hw := LinearMap.congr_fun (LinearSystem.wire_inMap (φ.map eucToLin)
    (F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀)) y
  have hL : eucToLinCarrierEquiv F.State
      (((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).wire
        (φ.map eucToLin)).inMap y) =
      fderiv ℝ (fun x ↦ F.dynamics (x, s₀)) (vinp (φ.map eucCarrier) (i, F.readout s₀))
        (vinpEucCLM φ (eucToLinInEquiv Y y, 0)) := by
    refine (congrArg (eucToLinCarrierEquiv F.State) hw).trans ?_
    change eucToLinCarrierEquiv F.State
      ((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).inMap
        (wireDerivIn (φ.map eucToLin) y)) = _
    rw [linearizationAt_inMap_apply, eucToLinInEquiv_wireDerivIn]
  have hM : fderiv ℝ (fun x ↦ F.dynamics (x, s₀)) (vinp (φ.map eucCarrier) (i, F.readout s₀))
      (vinpEucCLM φ (eucToLinInEquiv Y y, 0)) =
      fderiv ℝ (fun z ↦ (F.wire φ).dynamics (z, s₀)) i (eucToLinInEquiv Y y) :=
    congrArg (fun g ↦ g (eucToLinInEquiv Y y)) hf.symm
  exact hL.trans (hM.trans (linearizationAt_inMap_apply (F.wire φ) i s₀ y).symm)

private lemma linearizationAt_wire_midMap {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X)
    (i : eucBoxIn Y) (s₀ : eucCarrier F.State) :
    ((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).wire
      (φ.map eucToLin)).midMap = ((F.wire φ).linearizationAt i s₀).midMap := by
  apply LinearMap.ext; intro v
  let v' : eucToLin F.State := v
  let i' : eucBoxIn X := vinp (φ.map eucCarrier) (i, F.readout s₀)
  have hdDyn : DifferentiableAt ℝ F.dynamics (vinpEucCLM φ (i, F.readout s₀), s₀) := by
    rw [vinpEucCLM_apply]; exact F.smooth_dynamics.differentiable (by simp) _
  have hdRdt : DifferentiableAt ℝ F.readout s₀ := F.smooth_readout.differentiable (by simp) _
  have hu : HasFDerivAt (fun s ↦ (vinpEucCLM φ (i, F.readout s), s))
      ((((vinpEucCLM φ).comp (ContinuousLinearMap.inr ℝ (eucBoxIn Y) (eucBoxOut X))).comp
        (fderiv ℝ F.readout s₀)).prod (ContinuousLinearMap.id ℝ (eucCarrier F.State))) s₀ :=
    ((vinpEucCLM φ).hasFDerivAt.comp s₀
      ((hasFDerivAt_const i s₀).prodMk hdRdt.hasFDerivAt)).prodMk (hasFDerivAt_id s₀)
  have hwire : (fun s : eucCarrier F.State ↦ (F.wire φ).dynamics (i, s)) =
      F.dynamics ∘ fun s : eucCarrier F.State ↦ (vinpEucCLM φ (i, F.readout s), s) :=
    funext fun s ↦ (ContinuousSystem.wire_dynamics φ F (i, s)).trans
      (congrArg (fun x ↦ F.dynamics (x, s)) (vinpEucCLM_apply φ (i, F.readout s)).symm)
  have hc := fderiv_comp (f := fun s ↦ (vinpEucCLM φ (i, F.readout s), s)) s₀ hdDyn
    hu.differentiableAt
  rw [hu.fderiv] at hc
  have hf : fderiv ℝ (fun s : eucCarrier F.State ↦ (F.wire φ).dynamics (i, s)) s₀ =
      (fderiv ℝ F.dynamics (vinpEucCLM φ (i, F.readout s₀), s₀)).comp
        ((((vinpEucCLM φ).comp (ContinuousLinearMap.inr ℝ (eucBoxIn Y) (eucBoxOut X))).comp
          (fderiv ℝ F.readout s₀)).prod (ContinuousLinearMap.id ℝ (eucCarrier F.State))) :=
    (congrArg (fun f : eucCarrier F.State → eucCarrier F.State ↦ fderiv ℝ f s₀) hwire).trans hc
  apply (eucToLinCarrierEquiv F.State).injective
  have hw := LinearMap.congr_fun (LinearSystem.wire_midMap (φ.map eucToLin)
    (F.linearizationAt i' s₀)) v'
  have hL : eucToLinCarrierEquiv F.State
      (((F.linearizationAt i' s₀).wire (φ.map eucToLin)).midMap v) =
      eucToLinCarrierEquiv F.State
        ((F.linearizationAt i' s₀).midMap v' +
          (F.linearizationAt i' s₀).inMap
            (wireDerivMid (φ.map eucToLin) ((F.linearizationAt i' s₀).outMap v'))) :=
    congrArg (eucToLinCarrierEquiv F.State) hw
  have h1 : eucToLinCarrierEquiv F.State
      ((F.linearizationAt i' s₀).midMap v' +
        (F.linearizationAt i' s₀).inMap
          (wireDerivMid (φ.map eucToLin) ((F.linearizationAt i' s₀).outMap v'))) =
      eucToLinCarrierEquiv F.State ((F.linearizationAt i' s₀).midMap v') +
        eucToLinCarrierEquiv F.State ((F.linearizationAt i' s₀).inMap
          (wireDerivMid (φ.map eucToLin) ((F.linearizationAt i' s₀).outMap v'))) :=
    (eucToLinCarrierEquiv F.State).map_add _ _
  have h2 : eucToLinCarrierEquiv F.State ((F.linearizationAt i' s₀).midMap v') =
      fderiv ℝ (fun s ↦ F.dynamics (i', s)) s₀ (eucToLinCarrierEquiv F.State v') :=
    linearizationAt_midMap_apply F i' s₀ v'
  have h3 : eucToLinCarrierEquiv F.State
      ((F.linearizationAt i' s₀).inMap
        (wireDerivMid (φ.map eucToLin) ((F.linearizationAt i' s₀).outMap v'))) =
      fderiv ℝ (fun x ↦ F.dynamics (x, s₀)) i'
        (vinpEucCLM φ (0, fderiv ℝ F.readout s₀ (eucToLinCarrierEquiv F.State v'))) := by
    rw [linearizationAt_inMap_apply, eucToLinInEquiv_wireDerivMid, linearizationAt_outMap_apply]
  have hsplit := fderiv_prod_split hdDyn
    (vinpEucCLM φ (0, fderiv ℝ F.readout s₀ (eucToLinCarrierEquiv F.State v')))
    (eucToLinCarrierEquiv F.State v')
  rw [vinpEucCLM_apply] at hsplit
  have h4 : fderiv ℝ F.dynamics (i', s₀)
      (vinpEucCLM φ (0, fderiv ℝ F.readout s₀ (eucToLinCarrierEquiv F.State v')),
        eucToLinCarrierEquiv F.State v') =
      fderiv ℝ (fun s : eucCarrier F.State ↦ (F.wire φ).dynamics (i, s)) s₀
        (eucToLinCarrierEquiv F.State v') := by
    have hcf := DFunLike.congr_fun hf (eucToLinCarrierEquiv F.State v')
    simp only [vinpEucCLM_apply] at hcf
    exact hcf.symm
  have hR : eucToLinCarrierEquiv F.State (((F.wire φ).linearizationAt i s₀).midMap v) =
      fderiv ℝ (fun s ↦ (F.wire φ).dynamics (i, s)) s₀ (eucToLinCarrierEquiv F.State v') :=
    linearizationAt_midMap_apply (F.wire φ) i s₀ v'
  exact hL.trans (h1.trans ((congrArg₂ (· + ·) h2 h3).trans
    ((add_comm _ _).trans (hsplit.symm.trans (h4.trans hR.symm)))))

private lemma linearizationAt_wire_outMap {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X)
    (i : eucBoxIn Y) (s₀ : eucCarrier F.State) :
    ((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).wire
      (φ.map eucToLin)).outMap = ((F.wire φ).linearizationAt i s₀).outMap := by
  apply LinearMap.ext; intro v
  let v' : eucToLin F.State := v
  have hrout : (F.wire φ).readout = voutpEucCLM φ ∘ F.readout :=
    funext fun s ↦ (ContinuousSystem.wire_readout φ F s).trans
      (voutpEucCLM_apply φ (F.readout s)).symm
  have hdRdt : DifferentiableAt ℝ F.readout s₀ := F.smooth_readout.differentiable (by simp) _
  have hf : fderiv ℝ (F.wire φ).readout s₀ =
      (voutpEucCLM φ).comp (fderiv ℝ F.readout s₀) := by
    rw [hrout]; exact ((voutpEucCLM φ).hasFDerivAt.comp s₀ hdRdt.hasFDerivAt).fderiv
  apply (eucToLinOutEquiv Y).injective
  have hw := LinearMap.congr_fun (LinearSystem.wire_outMap (φ.map eucToLin)
    (F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀)) v'
  have hL : eucToLinOutEquiv Y
      (((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).wire
        (φ.map eucToLin)).outMap v) =
      eucToLinOutEquiv Y (wireDerivOut (φ.map eucToLin)
        ((F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).outMap v')) :=
    congrArg (eucToLinOutEquiv Y) hw
  have hR : eucToLinOutEquiv Y (((F.wire φ).linearizationAt i s₀).outMap v) =
      fderiv ℝ (F.wire φ).readout s₀ (eucToLinCarrierEquiv F.State v') :=
    linearizationAt_outMap_apply (F.wire φ) i s₀ v'
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [eucToLinOutEquiv_wireDerivOut, linearizationAt_outMap_apply, hf]; rfl

/-- Chain-rule identity for local linearization along a wiring diagram `φ : X ⟶ Y` (`StLin`). -/
theorem linearizationAt_wire {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X)
    (i : eucBoxIn Y) (s₀ : eucCarrier F.State) :
    (F.linearizationAt (vinp (φ.map eucCarrier) (i, F.readout s₀)) s₀).wire (φ.map eucToLin) =
      (F.wire φ).linearizationAt i s₀ :=
  linearSystem_ext (linearizationAt_wire_inMap φ F i s₀) (linearizationAt_wire_midMap φ F i s₀)
    (linearizationAt_wire_outMap φ F i s₀)

/-- Wiring commutes with steady-state linearization up to `SliceSetMatrix.Iso`. -/
noncomputable def ststLinearizationWireIso {X Y : Box EucObj} (φ : X ⟶ Y)
    (F : ContinuousSystem X) :
    SliceSetMatrix.Iso (F.ststLinearization.wire φ) (F.wire φ).ststLinearization where
  setsIso :=
    { equiv := fun i j ↦
        { toFun := fun ⟨⟨k, hk⟩, ⟨s, hs⟩⟩ ↦
            let ⟨hrdt, hdyn⟩ := (F.mem_steadyStateSet (vinp (φ.map eucCarrier) (i, k)) k s).mp hs
            ⟨s, ((F.wire φ).mem_steadyStateSet i j s).mpr
              ⟨(congrArg (voutp (φ.map eucCarrier)) hrdt).trans hk,
               (ContinuousSystem.wire_dynamics φ F (i, s)).trans (by rw [hrdt]; exact hdyn)⟩⟩
          invFun := fun ⟨s, hs⟩ ↦
            let ⟨hrdt, hdyn⟩ := ((F.wire φ).mem_steadyStateSet i j s).mp hs
            ⟨⟨F.readout s, hrdt⟩,
              ⟨s, (F.mem_steadyStateSet _ (F.readout s) s).mpr ⟨rfl, hdyn⟩⟩⟩
          left_inv := fun ⟨⟨k, _⟩, ⟨s, hs⟩⟩ ↦ by
            have hrdt : F.readout s = k := ((F.mem_steadyStateSet _ k s).mp hs).1
            subst hrdt; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } }
  assign_eq i j := by
    rintro ⟨⟨k, hk⟩, ⟨s, hs⟩⟩
    have hrdt : F.readout s = k := ((F.mem_steadyStateSet _ k s).mp hs).1
    subst hrdt
    dsimp only [SliceSetMatrix.wire_assign, ContinuousSystem.ststLinearization_assign,
      Functor.comp_map, Box.mapFunctor_map, LSFunctor_map, ConcreteCategory.hom_ofHom,
      TypeCat.Fun.toFun_apply]
    change LSQuot.mk ((F.wire φ).linearizationAt i s) =
      LSQuot.wire (φ.map eucToLin) (LSQuot.mk (F.linearizationAt _ s))
    rw [LSQuot.wire_mk]
    exact congrArg LSQuot.mk (F.linearizationAt_wire φ i s).symm

private noncomputable def unitLinIso (i : eucBoxIn (Box.closed EucObj)) :
    LinearSystem.Iso (LinearSystem.unit.{0}.wire (Box.mapClosedIso eucToLin).hom)
      (ContinuousSystem.unit.linearizationAt i 0) where
  equiv :=
    { toFun := fun _ ↦ (0 : eucToLin ⟨0⟩), invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ (eucZero_eq_zero s).symm
      map_add' := fun _ _ ↦ by
        change (0 : eucToLin ⟨0⟩) = (0 : eucToLin ⟨0⟩) + (0 : eucToLin ⟨0⟩)
        exact (add_zero (0 : eucToLin ⟨0⟩)).symm
      map_smul' := fun r _ ↦ by
        change (0 : eucToLin ⟨0⟩) = r • (0 : eucToLin ⟨0⟩)
        exact (smul_zero r).symm }
  inMap_eq := LinearMap.ext fun _ ↦ eucZero_eq_zero _
  midMap_eq := LinearMap.ext fun _ ↦ eucZero_eq_zero _
  outMap_eq := LinearMap.ext fun _ ↦ funext fun e ↦
    TypedFinSet.emptyElim (C := FGModuleCat.{0} ℝ) (TypedFinSet.mapPortEquiv linCarrier _ |>.symm e)

/-- `SliceSetMatrix.unit` is isomorphic to `ContinuousSystem.unit.ststLinearization`. -/
noncomputable def ststLinearizationUnitIso :
    SliceSetMatrix.Iso
      (SliceSetMatrix.unit eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0}))
      ContinuousSystem.unit.ststLinearization where
  setsIso :=
    { equiv := fun i j ↦
        { toFun := fun _ ↦ ⟨0, (ContinuousSystem.unit.mem_steadyStateSet i j 0).mpr
            ⟨funext fun e ↦ TypedFinSet.emptyElim (C := EucObj)
              (TypedFinSet.mapPortEquiv eucCarrier _ |>.symm e), rfl⟩⟩
          invFun := fun _ ↦ PUnit.unit
          left_inv := fun _ ↦ rfl
          right_inv := fun s ↦ Subtype.ext (eucZero_eq_zero s.1).symm } }
  assign_eq i _ _ := by
    change LSQuot.mk (ContinuousSystem.unit.linearizationAt i 0) =
      LSQuot.wire (Box.mapClosedIso eucToLin).hom LSQuot.unit.{0}
    rw [lsQuot_unit_eq, LSQuot.wire_mk]
    exact (LSQuot.mk_eq_iff.mpr ⟨unitLinIso i⟩).symm

private noncomputable def parStateEquiv {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (i : eucBoxIn (X₁.par X₂)) (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
      (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).wire
      (Box.mapParIso eucToLin X₁ X₂).hom).State ≃ₗ[ℝ]
      ((F₁.par F₂).linearizationAt i (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))).State :=
  ((eucToLinCarrierEquiv F₁.State).prodCongr (eucToLinCarrierEquiv F₂.State)).trans
    (EuclideanSpace.finAddEquivProd.symm.toLinearEquiv.trans
      (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩).symm)

private lemma linearizationAt_par_inMap {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (i : eucBoxIn (X₁.par X₂)) (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    ((F₁.par F₂).linearizationAt i (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))).inMap =
      (parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap.comp
        (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
          (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).wire
          (Box.mapParIso eucToLin X₁ X₂).hom).inMap := by
  apply LinearMap.ext; intro a
  let eState : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ≃L[ℝ]
      eucCarrier F₁.State × eucCarrier F₂.State := EuclideanSpace.finAddEquivProd
  let s : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ := eState.symm (s₁, s₂)
  let i' := eucParInCLE X₁ X₂ i
  have hpar : (fun x ↦ (F₁.par F₂).dynamics (x, s)) =
      eState.symm.toContinuousLinearMap ∘
        Prod.map (fun x₁ ↦ F₁.dynamics (x₁, s₁)) (fun x₂ ↦ F₂.dynamics (x₂, s₂)) ∘
        (eucParInCLE X₁ X₂).toContinuousLinearMap :=
    funext fun x ↦ (ContinuousSystem.par_dynamics F₁ F₂ (x, s)).trans (by
      simp only [s, eState, Function.comp_apply, ContinuousLinearEquiv.coe_coe, Prod.map,
        ContinuousLinearEquiv.apply_symm_apply]; rfl)
  have hd1 := ((contDiff_dynamics_fst F₁ s₁).differentiable (by simp) _).hasFDerivAt (x := i'.1)
  have hd2 := ((contDiff_dynamics_fst F₂ s₂).differentiable (by simp) _).hasFDerivAt (x := i'.2)
  have hcomp := (eState.symm.toContinuousLinearMap.hasFDerivAt.comp
    (i'.1, i'.2) (hd1.prodMap (p := (i'.1, i'.2)) hd2)).comp i
    (eucParInCLE X₁ X₂).toContinuousLinearMap.hasFDerivAt
  have hf : fderiv ℝ (fun x ↦ (F₁.par F₂).dynamics (x, s)) i =
      (eState.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun x₁ ↦ F₁.dynamics (x₁, s₁)) i'.1).prodMap
          (fderiv ℝ (fun x₂ ↦ F₂.dynamics (x₂, s₂)) i'.2))).comp
        (eucParInCLE X₁ X₂).toContinuousLinearMap :=
    (congrArg (fun f : eucBoxIn (X₁.par X₂) → eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ↦
      fderiv ℝ f i) hpar).trans hcomp.fderiv
  apply (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩).injective
  have hL : eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (((F₁.par F₂).linearizationAt i s).inMap a) =
      fderiv ℝ (fun x ↦ (F₁.par F₂).dynamics (x, s)) i (eucToLinInEquiv (X₁.par X₂) a) :=
    linearizationAt_inMap_apply (F₁.par F₂) i s a
  have hw := LinearMap.congr_fun (LinearSystem.wire_inMap (Box.mapParIso eucToLin X₁ X₂).hom
    ((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂))) a
  have hR : eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (((parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap.comp
        (((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).wire
          (Box.mapParIso eucToLin X₁ X₂).hom).inMap) a) =
      eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
        (parStateEquiv F₁ F₂ i s₁ s₂
          (((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).inMap
            (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a))) :=
    congrArg (eucToLinCarrierEquiv _) (congrArg (parStateEquiv F₁ F₂ i s₁ s₂) hw)
  have hp := parIn_wireDerivIn_mapParIso X₁ X₂ a
  have hM1 : fderiv ℝ (fun x ↦ (F₁.par F₂).dynamics (x, s)) i (eucToLinInEquiv (X₁.par X₂) a) =
      eState.symm
        (fderiv ℝ (fun x₁ ↦ F₁.dynamics (x₁, s₁)) i'.1
          (eucToLinInEquiv X₁ (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
            (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)).1),
         fderiv ℝ (fun x₂ ↦ F₂.dynamics (x₂, s₂)) i'.2
          (eucToLinInEquiv X₂ (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
            (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)).2)) := by
    refine (congrArg (fun g ↦ g (eucToLinInEquiv (X₁.par X₂) a)) hf).trans ?_
    change eState.symm
        (fderiv ℝ (fun x₁ ↦ F₁.dynamics (x₁, s₁)) i'.1
            (eucParInCLE X₁ X₂ (eucToLinInEquiv (X₁.par X₂) a)).1,
          fderiv ℝ (fun x₂ ↦ F₂.dynamics (x₂, s₂)) i'.2
            (eucParInCLE X₁ X₂ (eucToLinInEquiv (X₁.par X₂) a)).2) = _
    rw [← congrArg Prod.fst hp, ← congrArg Prod.snd hp]
  have hM2 : eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (parStateEquiv F₁ F₂ i s₁ s₂
        (((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).inMap
          (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a))) =
      eState.symm
        (fderiv ℝ (fun x₁ ↦ F₁.dynamics (x₁, s₁)) i'.1
          (eucToLinInEquiv X₁ (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
            (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)).1),
         fderiv ℝ (fun x₂ ↦ F₂.dynamics (x₂, s₂)) i'.2
          (eucToLinInEquiv X₂ (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
            (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)).2)) := by
    have hpi := LinearMap.congr_fun (LinearSystem.par_inMap
      (F₁.linearizationAt i'.1 s₁) (F₂.linearizationAt i'.2 s₂))
      (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)
    have h1 := congrArg (fun x ↦ eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (parStateEquiv F₁ F₂ i s₁ s₂ x)) hpi
    refine h1.trans ?_
    change eState.symm
        (eucToLinCarrierEquiv F₁.State ((F₁.linearizationAt i'.1 s₁).inMap
            (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
              (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)).1),
          eucToLinCarrierEquiv F₂.State ((F₂.linearizationAt i'.2 s₂).inMap
            (parInLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)
              (wireDerivIn (Box.mapParIso eucToLin X₁ X₂).hom a)).2)) = _
    rw [linearizationAt_inMap_apply, linearizationAt_inMap_apply]
  exact hL.trans (hM1.trans (hM2.symm.trans hR.symm))

private lemma linearizationAt_par_midMap {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (i : eucBoxIn (X₁.par X₂)) (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    ((F₁.par F₂).linearizationAt i (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))).midMap.comp
        (parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap =
      (parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap.comp
        (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
          (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).wire
          (Box.mapParIso eucToLin X₁ X₂).hom).midMap := by
  apply LinearMap.ext; rintro ⟨v₁, v₂⟩
  let eState : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ≃L[ℝ]
      eucCarrier F₁.State × eucCarrier F₂.State := EuclideanSpace.finAddEquivProd
  let s : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ := eState.symm (s₁, s₂)
  let i' := eucParInCLE X₁ X₂ i
  have hpar : (fun x : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ↦
        (F₁.par F₂).dynamics (i, x)) =
      eState.symm.toContinuousLinearMap ∘
        Prod.map (fun x₁ ↦ F₁.dynamics (i'.1, x₁)) (fun x₂ ↦ F₂.dynamics (i'.2, x₂)) ∘
        eState.toContinuousLinearMap :=
    funext fun x ↦ (ContinuousSystem.par_dynamics F₁ F₂ (i, x)).trans rfl
  have hd1 := ((contDiff_dynamics_snd F₁ i'.1).differentiable (by simp) _).hasFDerivAt (x := s₁)
  have hd2 := ((contDiff_dynamics_snd F₂ i'.2).differentiable (by simp) _).hasFDerivAt (x := s₂)
  have hpm : HasFDerivAt (Prod.map (fun x₁ ↦ F₁.dynamics (i'.1, x₁))
      (fun x₂ ↦ F₂.dynamics (i'.2, x₂)))
      ((fderiv ℝ (fun x₁ ↦ F₁.dynamics (i'.1, x₁)) s₁).prodMap
        (fderiv ℝ (fun x₂ ↦ F₂.dynamics (i'.2, x₂)) s₂))
      (eState s) := by
    simpa only [s, ContinuousLinearEquiv.apply_symm_apply] using hd1.prodMap (p := (s₁, s₂)) hd2
  have hf : fderiv ℝ (fun x : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ↦
        (F₁.par F₂).dynamics (i, x)) s =
      (eState.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun x₁ ↦ F₁.dynamics (i'.1, x₁)) s₁).prodMap
          (fderiv ℝ (fun x₂ ↦ F₂.dynamics (i'.2, x₂)) s₂))).comp
        eState.toContinuousLinearMap :=
    (congrArg (fun f : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ →
        eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ↦ fderiv ℝ f s) hpar).trans
      ((eState.symm.toContinuousLinearMap.hasFDerivAt.comp (eState s) hpm).comp s
        eState.toContinuousLinearMap.hasFDerivAt).fderiv
  apply (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩).injective
  have hL : eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      ((((F₁.par F₂).linearizationAt i s).midMap.comp (parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap)
        (v₁, v₂)) =
      fderiv ℝ (fun x ↦ (F₁.par F₂).dynamics (i, x)) s
        (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
          (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂))) :=
    linearizationAt_midMap_apply (F₁.par F₂) i s (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂))
  have hw := LinearMap.congr_fun (LinearSystem.wire_midMap (Box.mapParIso eucToLin X₁ X₂).hom
    ((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂))) (v₁, v₂)
  have hR : eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (((parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap.comp
        (((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).wire
          (Box.mapParIso eucToLin X₁ X₂).hom).midMap) (v₁, v₂)) =
      eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
        (parStateEquiv F₁ F₂ i s₁ s₂
          (((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).midMap (v₁, v₂) +
            ((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).inMap
              (wireDerivMid (Box.mapParIso eucToLin X₁ X₂).hom
                (((F₁.linearizationAt i'.1 s₁).par
                  (F₂.linearizationAt i'.2 s₂)).outMap (v₁, v₂))))) :=
    congrArg (eucToLinCarrierEquiv _) (congrArg (parStateEquiv F₁ F₂ i s₁ s₂) hw)
  have hM1 : fderiv ℝ (fun x ↦ (F₁.par F₂).dynamics (i, x)) s
      (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
        (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂))) =
      eState.symm
        (fderiv ℝ (fun x₁ ↦ F₁.dynamics (i'.1, x₁)) s₁ (eucToLinCarrierEquiv F₁.State v₁),
         fderiv ℝ (fun x₂ ↦ F₂.dynamics (i'.2, x₂)) s₂ (eucToLinCarrierEquiv F₂.State v₂)) := by
    refine (congrArg (fun g ↦ g (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂)))) hf).trans ?_
    change eState.symm
        (fderiv ℝ (fun x₁ ↦ F₁.dynamics (i'.1, x₁)) s₁
            (eState (eState.symm (eucToLinCarrierEquiv F₁.State v₁,
              eucToLinCarrierEquiv F₂.State v₂))).1,
          fderiv ℝ (fun x₂ ↦ F₂.dynamics (i'.2, x₂)) s₂
            (eState (eState.symm (eucToLinCarrierEquiv F₁.State v₁,
              eucToLinCarrierEquiv F₂.State v₂))).2) = _
    rw [eState.apply_symm_apply]
  have hM2 : eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (parStateEquiv F₁ F₂ i s₁ s₂
        (((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).midMap (v₁, v₂) +
          ((F₁.linearizationAt i'.1 s₁).par (F₂.linearizationAt i'.2 s₂)).inMap
            (wireDerivMid (Box.mapParIso eucToLin X₁ X₂).hom
              (((F₁.linearizationAt i'.1 s₁).par
                (F₂.linearizationAt i'.2 s₂)).outMap (v₁, v₂))))) =
      eState.symm
        (fderiv ℝ (fun x₁ ↦ F₁.dynamics (i'.1, x₁)) s₁ (eucToLinCarrierEquiv F₁.State v₁),
         fderiv ℝ (fun x₂ ↦ F₂.dynamics (i'.2, x₂)) s₂ (eucToLinCarrierEquiv F₂.State v₂)) := by
    have hpm := LinearMap.congr_fun (LinearSystem.par_midMap
      (F₁.linearizationAt i'.1 s₁) (F₂.linearizationAt i'.2 s₂)) (v₁, v₂)
    rw [wireDerivMid_mapParIso, LinearMap.zero_apply, map_zero, add_zero]
    have h1 := congrArg (fun x ↦ eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (parStateEquiv F₁ F₂ i s₁ s₂ x)) hpm
    refine h1.trans ?_
    change eState.symm
        (eucToLinCarrierEquiv F₁.State ((F₁.linearizationAt i'.1 s₁).midMap v₁),
          eucToLinCarrierEquiv F₂.State ((F₂.linearizationAt i'.2 s₂).midMap v₂)) = _
    exact congrArg eState.symm
      (Prod.ext (linearizationAt_midMap_apply F₁ i'.1 s₁ v₁)
        (linearizationAt_midMap_apply F₂ i'.2 s₂ v₂))
  exact hL.trans (hM1.trans (hM2.symm.trans hR.symm))

private lemma linearizationAt_par_outMap {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (i : eucBoxIn (X₁.par X₂)) (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    ((F₁.par F₂).linearizationAt i (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))).outMap.comp
        (parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap =
      (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
        (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).wire
        (Box.mapParIso eucToLin X₁ X₂).hom).outMap := by
  apply LinearMap.ext; rintro ⟨v₁, v₂⟩
  let eState : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ≃L[ℝ]
      eucCarrier F₁.State × eucCarrier F₂.State := EuclideanSpace.finAddEquivProd
  let s : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ := eState.symm (s₁, s₂)
  have hpar : (fun x : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ↦ (F₁.par F₂).readout x) =
      (eucParOutCLE X₁ X₂).symm.toContinuousLinearMap ∘ Prod.map F₁.readout F₂.readout ∘
        eState.toContinuousLinearMap :=
    funext fun x ↦ (ContinuousSystem.par_readout F₁ F₂ x).trans rfl
  have hd1 := (F₁.smooth_readout.differentiable (by simp) _).hasFDerivAt (x := s₁)
  have hd2 := (F₂.smooth_readout.differentiable (by simp) _).hasFDerivAt (x := s₂)
  have hpm : HasFDerivAt (Prod.map F₁.readout F₂.readout)
      ((fderiv ℝ F₁.readout s₁).prodMap (fderiv ℝ F₂.readout s₂)) (eState s) := by
    simpa only [s, ContinuousLinearEquiv.apply_symm_apply] using hd1.prodMap (p := (s₁, s₂)) hd2
  have hf : fderiv ℝ (fun x : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ ↦
        (F₁.par F₂).readout x) s =
      ((eucParOutCLE X₁ X₂).symm.toContinuousLinearMap.comp
        ((fderiv ℝ F₁.readout s₁).prodMap (fderiv ℝ F₂.readout s₂))).comp
        eState.toContinuousLinearMap :=
    (congrArg (fun f : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩ → eucBoxOut (X₁.par X₂) ↦
      fderiv ℝ f s) hpar).trans
      (((eucParOutCLE X₁ X₂).symm.toContinuousLinearMap.hasFDerivAt.comp (eState s) hpm).comp s
        eState.toContinuousLinearMap.hasFDerivAt).fderiv
  apply (eucToLinOutEquiv (X₁.par X₂)).injective
  have hL : eucToLinOutEquiv (X₁.par X₂)
      ((((F₁.par F₂).linearizationAt i s).outMap.comp (parStateEquiv F₁ F₂ i s₁ s₂).toLinearMap)
        (v₁, v₂)) =
      fderiv ℝ (F₁.par F₂).readout s
        (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
          (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂))) :=
    linearizationAt_outMap_apply (F₁.par F₂) i s (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂))
  have hw := LinearMap.congr_fun (LinearSystem.wire_outMap (Box.mapParIso eucToLin X₁ X₂).hom
    ((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
      (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂))) (v₁, v₂)
  have hR : eucToLinOutEquiv (X₁.par X₂)
      ((((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
        (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).wire
        (Box.mapParIso eucToLin X₁ X₂).hom).outMap (v₁, v₂)) =
      eucToLinOutEquiv (X₁.par X₂)
        (wireDerivOut (Box.mapParIso eucToLin X₁ X₂).hom
          (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
            (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).outMap (v₁, v₂))) :=
    congrArg (eucToLinOutEquiv (X₁.par X₂)) hw
  have hM1 : fderiv ℝ (F₁.par F₂).readout s
      (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
        (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂))) =
      (eucParOutCLE X₁ X₂).symm
        (fderiv ℝ F₁.readout s₁ (eucToLinCarrierEquiv F₁.State v₁),
         fderiv ℝ F₂.readout s₂ (eucToLinCarrierEquiv F₂.State v₂)) := by
    refine (congrArg (fun g ↦ g (eucToLinCarrierEquiv ⟨F₁.State.dim + F₂.State.dim⟩
      (parStateEquiv F₁ F₂ i s₁ s₂ (v₁, v₂)))) hf).trans ?_
    change (eucParOutCLE X₁ X₂).symm
        (fderiv ℝ F₁.readout s₁
            (eState (eState.symm (eucToLinCarrierEquiv F₁.State v₁,
              eucToLinCarrierEquiv F₂.State v₂))).1,
          fderiv ℝ F₂.readout s₂
            (eState (eState.symm (eucToLinCarrierEquiv F₁.State v₁,
              eucToLinCarrierEquiv F₂.State v₂))).2) = _
    rw [eState.apply_symm_apply]
  have hM2 : eucToLinOutEquiv (X₁.par X₂)
      (wireDerivOut (Box.mapParIso eucToLin X₁ X₂).hom
        (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
          (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).outMap (v₁, v₂))) =
      (eucParOutCLE X₁ X₂).symm
        (fderiv ℝ F₁.readout s₁ (eucToLinCarrierEquiv F₁.State v₁),
         fderiv ℝ F₂.readout s₂ (eucToLinCarrierEquiv F₂.State v₂)) := by
    change eucToLinOutEquiv (X₁.par X₂)
        (wireDerivOut (Box.mapParIso eucToLin X₁ X₂).hom
          ((parOutLinearEquiv (X₁.map eucToLin) (X₂.map eucToLin)).symm
            ((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).outMap v₁,
              (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂).outMap v₂))) = _
    rw [out_wireDerivOut_mapParIso]
    exact congrArg (eucParOutCLE X₁ X₂).symm
      (Prod.ext (linearizationAt_outMap_apply F₁ _ s₁ v₁)
        (linearizationAt_outMap_apply F₂ _ s₂ v₂))
  exact hL.trans (hM1.trans (hM2.symm.trans hR.symm))

/-- Parallel composition commutes with local linearization up to `LinearSystem.Iso`. -/
noncomputable def linearizationAtPar {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (i : eucBoxIn (X₁.par X₂)) (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    LinearSystem.Iso
      (((F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s₁).par
        (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s₂)).wire
        (Box.mapParIso eucToLin X₁ X₂).hom)
      ((F₁.par F₂).linearizationAt i (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))) where
  equiv := parStateEquiv F₁ F₂ i s₁ s₂
  inMap_eq := linearizationAt_par_inMap F₁ F₂ i s₁ s₂
  midMap_eq := linearizationAt_par_midMap F₁ F₂ i s₁ s₂
  outMap_eq := linearizationAt_par_outMap F₁ F₂ i s₁ s₂

private noncomputable def ststLinearizationParSetsIso {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    SetMatrix.Iso (F₁.ststLinearization.par F₂.ststLinearization).sets
      (F₁.par F₂).ststLinearization.sets where
  equiv := fun i j ↦
    { toFun := fun ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ ↦
        let ⟨hr₁, hd₁⟩ := (F₁.mem_steadyStateSet _ _ s₁).mp hs₁
        let ⟨hr₂, hd₂⟩ := (F₂.mem_steadyStateSet _ _ s₂).mp hs₂
        ⟨EuclideanSpace.finAddEquivProd.symm (s₁, s₂),
          ((F₁.par F₂).mem_steadyStateSet i j _).mpr
            ⟨by have hrp := ContinuousSystem.par_readout F₁ F₂
                  (EuclideanSpace.finAddEquivProd.symm (s₁, s₂))
                rw [hrp, ContinuousLinearEquiv.apply_symm_apply]
                exact (eucParOutCLE X₁ X₂).injective (by
                  rw [ContinuousLinearEquiv.apply_symm_apply]
                  rw [mapParOut_eq_eucParOut] at hr₁ hr₂
                  exact Prod.ext hr₁ hr₂),
             by refine (congrArg (· = 0) (ContinuousSystem.par_dynamics F₁ F₂
                  (i, EuclideanSpace.finAddEquivProd.symm (s₁, s₂)))).mpr ?_
                rw [ContinuousLinearEquiv.apply_symm_apply]
                rw [mapParIn_eq_eucParIn] at hd₁ hd₂
                rw [hd₁, hd₂]
                exact (ContinuousLinearEquiv.map_zero EuclideanSpace.finAddEquivProd.symm :
                  EuclideanSpace.finAddEquivProd.symm (0, 0) =
                    (0 : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩))⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        let ⟨hr, hd⟩ := ((F₁.par F₂).mem_steadyStateSet i j s).mp hs
        have hrp : (F₁.readout (EuclideanSpace.finAddEquivProd s).1,
            F₂.readout (EuclideanSpace.finAddEquivProd s).2) = eucParOutCLE X₁ X₂ j := by
          have hr' := (ContinuousSystem.par_readout F₁ F₂ s).symm.trans hr
          exact (congrArg (eucParOutCLE X₁ X₂) hr').symm.trans
            (ContinuousLinearEquiv.apply_symm_apply _ _) |>.symm
        have hdp : (F₁.dynamics ((eucParInCLE X₁ X₂ i).1, (EuclideanSpace.finAddEquivProd s).1),
            F₂.dynamics ((eucParInCLE X₁ X₂ i).2, (EuclideanSpace.finAddEquivProd s).2)) =
              0 := by
          have hd' := (ContinuousSystem.par_dynamics F₁ F₂ (i, s)).symm.trans hd
          have h0 : EuclideanSpace.finAddEquivProd (0 : eucCarrier (F₁.par F₂).State) = 0 :=
            ContinuousLinearEquiv.map_zero _
          have h := (congrArg EuclideanSpace.finAddEquivProd hd').trans h0
          rwa [ContinuousLinearEquiv.apply_symm_apply] at h
        (⟨(EuclideanSpace.finAddEquivProd s).1, (F₁.mem_steadyStateSet _ _ _).mpr
            ⟨by rw [mapParOut_eq_eucParOut]; exact congrArg Prod.fst hrp,
             by rw [mapParIn_eq_eucParIn]; exact congrArg Prod.fst hdp⟩⟩,
         ⟨(EuclideanSpace.finAddEquivProd s).2, (F₂.mem_steadyStateSet _ _ _).mpr
            ⟨by rw [mapParOut_eq_eucParOut]; exact congrArg Prod.snd hrp,
             by rw [mapParIn_eq_eucParIn]; exact congrArg Prod.snd hdp⟩⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp
      right_inv := fun ⟨s, _⟩ ↦
        Subtype.ext
          (ContinuousLinearEquiv.symm_apply_apply EuclideanSpace.finAddEquivProd s) }

private lemma ststLinearizationParIso_assign_eq {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (i : eucBoxIn (X₁.par X₂)) (j : eucBoxOut (X₁.par X₂))
    (s : (F₁.ststLinearization.par F₂.ststLinearization).sets (i, j)) :
    (F₁.par F₂).ststLinearization.assign i j ((ststLinearizationParSetsIso F₁ F₂).equiv i j s) =
      (F₁.ststLinearization.par F₂.ststLinearization).assign i j s := by
  have hL : (F₁.par F₂).ststLinearization.assign i j
      ((ststLinearizationParSetsIso F₁ F₂).equiv i j s) =
      LSQuot.mk ((F₁.par F₂).linearizationAt i
        (EuclideanSpace.finAddEquivProd.symm (s.1.1, s.2.1))) :=
    ContinuousSystem.ststLinearization_assign (F₁.par F₂) i j
      ((ststLinearizationParSetsIso F₁ F₂).equiv i j s)
  have hR : (F₁.ststLinearization.par F₂.ststLinearization).assign i j s =
      LSQuot.wire (Box.mapParIso eucToLin X₁ X₂).hom
        (LSQuot.par (LSQuot.mk (F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s.1.1))
          (LSQuot.mk (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s.2.1))) := by
    rw [SliceSetMatrix.par_assign, Functor.LaxMonoidal.comp_μ, Box.laxMonoidal_mapFunctor_μ,
      types_comp_apply, laxMonoidal_LSFunctor_μ]
    change LSQuot.wire (Box.mapParIso eucToLin X₁ X₂).hom
        (LSQuot.par
          (F₁.ststLinearization.assign (mapParInEquiv eucCarrier X₁ X₂ i).1
            (mapParOutEquiv eucCarrier X₁ X₂ j).1 s.1)
          (F₂.ststLinearization.assign (mapParInEquiv eucCarrier X₁ X₂ i).2
            (mapParOutEquiv eucCarrier X₁ X₂ j).2 s.2)) = _
    have hs1 : F₁.ststLinearization.assign (mapParInEquiv eucCarrier X₁ X₂ i).1
        (mapParOutEquiv eucCarrier X₁ X₂ j).1 s.1 =
        LSQuot.mk (F₁.linearizationAt (mapParInEquiv eucCarrier X₁ X₂ i).1 s.1.1) :=
      ContinuousSystem.ststLinearization_assign F₁ _ _ s.1
    have hs2 : F₂.ststLinearization.assign (mapParInEquiv eucCarrier X₁ X₂ i).2
        (mapParOutEquiv eucCarrier X₁ X₂ j).2 s.2 =
        LSQuot.mk (F₂.linearizationAt (mapParInEquiv eucCarrier X₁ X₂ i).2 s.2.1) :=
      ContinuousSystem.ststLinearization_assign F₂ _ _ s.2
    rw [hs1, hs2]
    exact congrArg (LSQuot.wire (Box.mapParIso eucToLin X₁ X₂).hom)
      (congrArg₂ LSQuot.par
        (congrArg (fun x ↦ LSQuot.mk (F₁.linearizationAt x s.1.1))
          (congrArg Prod.fst (mapParIn_eq_eucParIn X₁ X₂ i)))
        (congrArg (fun x ↦ LSQuot.mk (F₂.linearizationAt x s.2.1))
          (congrArg Prod.snd (mapParIn_eq_eucParIn X₁ X₂ i))))
  have hQ : LSQuot.mk ((F₁.par F₂).linearizationAt i
        (EuclideanSpace.finAddEquivProd.symm (s.1.1, s.2.1))) =
      LSQuot.wire (Box.mapParIso eucToLin X₁ X₂).hom
        (LSQuot.par (LSQuot.mk (F₁.linearizationAt (eucParInCLE X₁ X₂ i).1 s.1.1))
          (LSQuot.mk (F₂.linearizationAt (eucParInCLE X₁ X₂ i).2 s.2.1))) := by
    rw [LSQuot.par_mk, LSQuot.wire_mk]
    exact (LSQuot.mk_eq_iff.mpr ⟨linearizationAtPar F₁ F₂ i s.1.1 s.2.1⟩).symm
  exact hL.trans (hQ.trans hR.symm)

/-- Parallel composition commutes with `ststLinearization` up to `SliceSetMatrix.Iso`. -/
noncomputable def ststLinearizationParIso {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    SliceSetMatrix.Iso (F₁.ststLinearization.par F₂.ststLinearization)
      (F₁.par F₂).ststLinearization where
  setsIso := ststLinearizationParSetsIso F₁ F₂
  assign_eq := ststLinearizationParIso_assign_eq F₁ F₂

end ContinuousSystem

/-- Steady-state linearization map `CSQuot X → MatSQQuot eucCarrier (mapFunctor eucToLin ⋙ LS) X`
(Definition 4.45, Eq. (29)). -/
noncomputable def stLinMap {X : Box EucObj} :
    CSQuot X → MatSQQuot eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0}) X :=
  CSQuot.lift (fun F ↦ MatSQQuot.mk F.ststLinearization)
    fun _ _ ⟨e⟩ ↦ MatSQQuot.sound e.ststLinearizationIso

@[simp] lemma stLinMap_mk {X : Box EucObj} (F : ContinuousSystem X) :
    stLinMap (CSQuot.mk F) = MatSQQuot.mk F.ststLinearization :=
  CSQuot.lift_mk _ _ F

/-- Natural transformation
`StLin : CSFunctor ⟶ MatSQFunctor eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor)`
(Theorem 4.47, `DS--Invariant.tex:2534-2553`). -/
noncomputable def stLinNatTrans :
    CSFunctor ⟶ MatSQFunctor eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0}) where
  app _ := ↾fun q ↦ stLinMap q.down
  naturality _ _ φ := by
    ext ⟨q⟩
    obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
    change stLinMap (CSQuot.wire φ (CSQuot.mk F)) =
      MatSQQuot.wire φ (stLinMap (CSQuot.mk F))
    rw [CSQuot.wire_mk, stLinMap_mk, stLinMap_mk, MatSQQuot.wire_mk]
    exact (MatSQQuot.sound (F.ststLinearizationWireIso φ)).symm

@[simp] lemma stLinNatTrans_app (X : Box EucObj) :
    stLinNatTrans.app X = ↾fun q : ULift.{1} (CSQuot X) ↦ stLinMap q.down := by rfl

/-- Theorem 4.47 (`DS--Invariant.tex:2534-2553`):
`stLinNatTrans` is a monoidal natural transformation of wiring-diagram algebras. -/
noncomputable instance instIsMonoidalStLinNatTrans : NatTrans.IsMonoidal stLinNatTrans where
  unit := by
    rw [laxMonoidal_CSFunctor_ε, laxMonoidal_MatSQFunctor_ε, stLinNatTrans_app]
    ext _
    change stLinMap CSQuot.unit =
      MatSQQuot.unit eucCarrier (Box.mapFunctor eucToLin ⋙ LSFunctor.{0})
    rw [csQuot_unit_eq, matSQQuot_unit_eq, stLinMap_mk]
    exact (MatSQQuot.sound ContinuousSystem.ststLinearizationUnitIso).symm
  tensor X₁ X₂ := by
    rw [laxMonoidal_CSFunctor_μ, laxMonoidal_MatSQFunctor_μ, stLinNatTrans_app,
      stLinNatTrans_app, stLinNatTrans_app]
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    obtain ⟨F₁, rfl⟩ := CSQuot.exists_mk q₁
    obtain ⟨F₂, rfl⟩ := CSQuot.exists_mk q₂
    change stLinMap (CSQuot.par (CSQuot.mk F₁) (CSQuot.mk F₂)) =
      MatSQQuot.par (stLinMap (CSQuot.mk F₁)) (stLinMap (CSQuot.mk F₂))
    rw [CSQuot.par_mk, stLinMap_mk, stLinMap_mk, stLinMap_mk, MatSQQuot.par_mk]
    exact (MatSQQuot.sound (ContinuousSystem.ststLinearizationParIso F₁ F₂)).symm

/-- Forgetting the linearizations from `stLinMap` recovers `ststSetCSMap`. -/
theorem stLinMap_forget {X : Box EucObj} (q : CSQuot X) :
    (stLinMap q).forget = ststSetCSMap q := by
  obtain ⟨F, rfl⟩ := CSQuot.exists_mk q
  rw [stLinMap_mk, MatSQQuot.forget_mk, ststSetCSMap_mk]; rfl

/-! ### 2. Feedback Stability Example (Examples 4.42, 4.46,
  `DS--Invariant.tex:2431-2459`, `2501-2532`) -/

/-- One-dimensional Euclidean space `ℝ¹` as an object of `EucObj`. -/
abbrev eucR1 : EucObj := ⟨1⟩

/-- Canonical continuous linear equivalence `eucCarrier eucR1 ≃L[ℝ] ℝ`. -/
@[expose] noncomputable def eucR1CLE : eucCarrier eucR1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

@[simp] lemma eucR1CLE_apply (s : eucCarrier eucR1) : eucR1CLE s = s 0 := by rfl

@[simp] lemma eucR1CLE_symm_apply (r : ℝ) (i : Fin 1) : (eucR1CLE.symm r) i = r := by rfl

/-- Single `ℝ¹`-typed port. -/
abbrev oneR : TypedFinSet EucObj := TypedFinSet.ofSingle eucR1

/-- Two `ℝ¹`-typed ports (`inlPort` is `B₁`, `inrPort` is `A`). -/
abbrev twoR : TypedFinSet EucObj := oneR.sum oneR

/-- Box `X` from Example 4.42 (`2` inputs `B₁, A`, `1` output `B₂`). -/
abbrev boxExX : Box EucObj := ⟨twoR, oneR⟩

/-- Box `Y` from Example 4.42 (`1` input `A`, `1` output `B`). -/
abbrev boxExY : Box EucObj := Box.ofSingle eucR1 eucR1

/-- Feedback input port `B₁` of `boxExX`. -/
abbrev exPortB1 : (twoR.map eucCarrier).ports :=
  TypedFinSet.mapPortEquiv eucCarrier twoR (TypedFinSet.inlPort (TypedFinSet.singlePort eucR1))

/-- External input port `A` of `boxExX`. -/
abbrev exPortA : (twoR.map eucCarrier).ports :=
  TypedFinSet.mapPortEquiv eucCarrier twoR (TypedFinSet.inrPort (TypedFinSet.singlePort eucR1))

/-- Feedback wiring diagram `φ : X ⟶ Y` feeding `B₂` into `B₁` and passing `A` and `B`
(Eq. (28)). -/
@[expose] def feedbackExWD : boxExX ⟶ boxExY :=
  WiringDiagram.mkHom
    (TypedFinSetHom.of
      (TypedFinSet.sumMatch
        (fun _ ↦ TypedFinSet.inrPort (TypedFinSet.singlePort eucR1))
        (fun _ ↦ TypedFinSet.inlPort (TypedFinSet.singlePort eucR1)))
      (TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)))
    (𝟙 oneR)

/-- Input value `(b₁, a)` for `boxExX`. -/
@[expose] noncomputable def exInX (b₁ a : ℝ) : eucBoxIn boxExX :=
  TypedFinSet.sumCases (fun _ ↦ eucR1CLE.symm b₁) (fun _ ↦ eucR1CLE.symm a)

/-- Output value `b₂` for `boxExX`. -/
@[expose] noncomputable def exOutX (b₂ : ℝ) : eucBoxOut boxExX := fun _ ↦ eucR1CLE.symm b₂

/-- Input value `a` for `boxExY`. -/
@[expose] noncomputable def exInY (a : ℝ) : eucBoxIn boxExY :=
  (eucSingleInCLE eucR1 eucR1).symm (eucR1CLE.symm a)

/-- Output value `b` for `boxExY`. -/
@[expose] noncomputable def exOutY (b : ℝ) : eucBoxOut boxExY :=
  (eucSingleOutCLE eucR1 eucR1).symm (eucR1CLE.symm b)

private noncomputable def exB1LM : eucBoxIn boxExX →ₗ[ℝ] eucCarrier eucR1 where
  toFun i := i exPortB1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def exALM : eucBoxIn boxExX →ₗ[ℝ] eucCarrier eucR1 where
  toFun i := i exPortA
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Input continuous linear map `exXInCLM` for `sysExX`
(Example 4.42). -/
noncomputable def exXInCLM : eucBoxIn boxExX →L[ℝ] eucCarrier eucR1 :=
  ((-3 : ℝ) • exB1LM + exALM).toContinuousLinearMap

/-- State-update continuous linear map `exXMidCLM` for `sysExX`
(Example 4.42). -/
noncomputable def exXMidCLM : eucCarrier eucR1 →L[ℝ] eucCarrier eucR1 :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ (eucCarrier eucR1)

/-- Readout continuous linear map `exXOutCLM` for `sysExX`
(Example 4.42). -/
noncomputable def exXOutCLM : eucCarrier eucR1 →L[ℝ] eucBoxOut boxExX :=
  (eucSingleOutCLE eucR1 eucR1).symm.toContinuousLinearMap

/-- Continuous dynamical system `F ∈ CS(X)` with dynamics `ẋ = 2x - 3b₁ + a` and readout `b₂ = x`
(Example 4.42). -/
noncomputable abbrev sysExX : ContinuousSystem boxExX where
  State := eucR1
  readout s := exXOutCLM s
  smooth_readout := exXOutCLM.contDiff
  dynamics p := exXMidCLM p.2 + exXInCLM p.1
  smooth_dynamics :=
    (exXMidCLM.contDiff.comp contDiff_snd).add (exXInCLM.contDiff.comp contDiff_fst)

/-- Interconnected continuous system `G = CS(φ)(sysExX) ∈ CS(Y)` (`ẋ = -x + a`, `b = x`). -/
noncomputable abbrev sysExY : ContinuousSystem boxExY := sysExX.wire feedbackExWD

private lemma inHom_feedbackExWD_inl :
    WiringDiagram.inHom feedbackExWD (TypedFinSet.inlPort (TypedFinSet.singlePort eucR1)) =
      TypedFinSet.inrPort (TypedFinSet.singlePort eucR1) := by
  simp [feedbackExWD]

private lemma inHom_feedbackExWD_inr :
    WiringDiagram.inHom feedbackExWD (TypedFinSet.inrPort (TypedFinSet.singlePort eucR1)) =
      TypedFinSet.inlPort (TypedFinSet.singlePort eucR1) := by
  simp [feedbackExWD]

private lemma outHom_feedbackExWD :
    WiringDiagram.outHom feedbackExWD (TypedFinSet.singlePort eucR1) =
      TypedFinSet.singlePort eucR1 := by
  simp [feedbackExWD]

private lemma exXInCLM_apply (i : eucBoxIn boxExX) :
    eucR1CLE (exXInCLM i) = -3 * eucR1CLE (i exPortB1) + eucR1CLE (i exPortA) := by
  change eucR1CLE ((-3 : ℝ) • exB1LM i + exALM i) = _
  rw [map_add, map_smul, smul_eq_mul]; rfl

private lemma sysExY_readout_def (s : eucCarrier eucR1) :
    sysExY.readout s = voutp (feedbackExWD.map eucCarrier) (sysExX.readout s) := rfl

private lemma sysExY_dynamics_def (a : eucBoxIn boxExY) (s : eucCarrier eucR1) :
    sysExY.dynamics (a, s) =
      sysExX.dynamics (vinp (feedbackExWD.map eucCarrier) (a, sysExX.readout s), s) := rfl

private lemma sysExX_readout_apply (s : eucCarrier eucR1) :
    sysExX.readout s = exOutX (eucR1CLE s) := by
  apply (eucSingleOutCLE eucR1 eucR1).injective
  rw [show sysExX.readout s = (eucSingleOutCLE eucR1 eucR1).symm s from rfl,
    ContinuousLinearEquiv.apply_symm_apply, eucSingleOutCLE_apply]
  exact (eucR1CLE.symm_apply_apply s).symm

private lemma sysExX_dynamics_apply (i : eucBoxIn boxExX) (s : eucCarrier eucR1) :
    eucR1CLE (sysExX.dynamics (i, s)) =
      2 * eucR1CLE s - 3 * eucR1CLE (i exPortB1) + eucR1CLE (i exPortA) := by
  change eucR1CLE (exXMidCLM s + exXInCLM i) = _
  rw [map_add, exXInCLM_apply]
  have hmid : eucR1CLE (exXMidCLM s) = 2 * eucR1CLE s := by
    change eucR1CLE ((2 : ℝ) • s) = _; rw [map_smul, smul_eq_mul]
  rw [hmid]; ring

private lemma sysExY_readout_apply (s : eucCarrier eucR1) :
    sysExY.readout s = exOutY (eucR1CLE s) := by
  apply (eucSingleOutCLE eucR1 eucR1).injective
  rw [eucSingleOutCLE_apply]
  have hq : voutp (feedbackExWD.map eucCarrier) (sysExX.readout s)
      (TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1)) =
      sysExX.readout s
        (TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1)) :=
    voutp_apply_of_eq (feedbackExWD.map eucCarrier) (sysExX.readout s)
      (TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1))
      (q := TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.outHom_map, TypedFinSetHom.map_apply, outHom_feedbackExWD]) rfl
  rw [sysExY_readout_def]
  change voutp (feedbackExWD.map eucCarrier) (sysExX.readout s)
      (TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1)) =
    eucSingleOutCLE eucR1 eucR1 (exOutY (eucR1CLE s))
  rw [hq, sysExX_readout_apply]
  change eucR1CLE.symm (eucR1CLE s) =
    eucSingleOutCLE eucR1 eucR1 ((eucSingleOutCLE eucR1 eucR1).symm (eucR1CLE.symm (eucR1CLE s)))
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

private lemma sysExY_dynamics_apply (a s : eucCarrier eucR1) :
    eucR1CLE (sysExY.dynamics ((eucSingleInCLE eucR1 eucR1).symm a, s)) =
      -(eucR1CLE s) + eucR1CLE a := by
  rw [sysExY_dynamics_def, sysExX_dynamics_apply]
  have h1 : vinp (feedbackExWD.map eucCarrier)
      ((eucSingleInCLE eucR1 eucR1).symm a, sysExX.readout s) exPortB1 = s := by
    rw [vinp_apply_inrPort _ _ _ _
      (q := TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inl]) rfl,
      sysExX_readout_apply]
    exact eucR1CLE.symm_apply_apply s
  have h2 : vinp (feedbackExWD.map eucCarrier)
      ((eucSingleInCLE eucR1 eucR1).symm a, sysExX.readout s) exPortA = a := by
    have h2' := vinp_apply_inlPort (feedbackExWD.map eucCarrier)
      ((eucSingleInCLE eucR1 eucR1).symm a) (sysExX.readout s) exPortA
      (q := TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inr]) rfl
    refine h2'.trans ?_
    exact (eucSingleInCLE_apply eucR1 eucR1 ((eucSingleInCLE eucR1 eucR1).symm a)).symm.trans
      ((eucSingleInCLE eucR1 eucR1).apply_symm_apply a)
  rw [h1, h2]; ring

private lemma exInX_exPortB1 (b₁ a : ℝ) : exInX b₁ a exPortB1 = eucR1CLE.symm b₁ := rfl

private lemma exInX_exPortA (b₁ a : ℝ) : exInX b₁ a exPortA = eucR1CLE.symm a := rfl

/-- Exact steady-state set `M(b₁, a, b₂) = {s | 2s - 3b₁ + a = 0 ∧ s = b₂}` of `sysExX`
(`DS--Invariant.tex:2503`). -/
theorem mem_steadyStateSet_sysExX (b₁ a b₂ : ℝ) (s : eucCarrier eucR1) :
    s ∈ sysExX.steadyStateSet (exInX b₁ a) (exOutX b₂) ↔
      2 * eucR1CLE s - 3 * b₁ + a = 0 ∧ eucR1CLE s = b₂ := by
  rw [ContinuousSystem.mem_steadyStateSet sysExX (exInX b₁ a) (exOutX b₂) s]
  have hr : sysExX.readout s = exOutX b₂ ↔ eucR1CLE s = b₂ := by
    rw [sysExX_readout_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h' := congrArg (fun f : eucBoxOut boxExX ↦ eucR1CLE (eucSingleOutCLE eucR1 eucR1 f)) h
    change eucR1CLE (eucSingleOutCLE eucR1 eucR1 (exOutX (eucR1CLE s))) =
      eucR1CLE (eucSingleOutCLE eucR1 eucR1 (exOutX b₂)) at h'
    simpa only [eucSingleOutCLE_apply, exOutX, ContinuousLinearEquiv.apply_symm_apply] using h'
  have hd : sysExX.dynamics (exInX b₁ a, s) = 0 ↔ 2 * eucR1CLE s - 3 * b₁ + a = 0 := by
    constructor
    · intro h
      have h' := congrArg eucR1CLE h
      rw [sysExX_dynamics_apply, map_zero, exInX_exPortB1, exInX_exPortA,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h'
      exact h'
    · intro h; apply eucR1CLE.injective
      rw [sysExX_dynamics_apply, map_zero, exInX_exPortB1, exInX_exPortA,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      exact h
  exact (and_congr hr hd).trans and_comm

/-- Exact steady-state set `N(a, b) = {s | -s + a = 0 ∧ s = b}` of `sysExY`
(`DS--Invariant.tex:2511`). -/
theorem mem_steadyStateSet_sysExY (a b : ℝ) (s : eucCarrier eucR1) :
    s ∈ sysExY.steadyStateSet (exInY a) (exOutY b) ↔ -(eucR1CLE s) + a = 0 ∧ eucR1CLE s = b := by
  have hr : sysExY.readout s = exOutY b ↔ eucR1CLE s = b := by
    rw [sysExY_readout_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have h' := congrArg (fun f : eucBoxOut boxExY ↦ eucR1CLE (eucSingleOutCLE eucR1 eucR1 f)) h
    change eucR1CLE (eucSingleOutCLE eucR1 eucR1
        ((eucSingleOutCLE eucR1 eucR1).symm (eucR1CLE.symm (eucR1CLE s)))) =
      eucR1CLE (eucSingleOutCLE eucR1 eucR1
        ((eucSingleOutCLE eucR1 eucR1).symm (eucR1CLE.symm b))) at h'
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h'
  have hd : sysExY.dynamics (exInY a, s) = 0 ↔ -(eucR1CLE s) + a = 0 := by
    have hz : eucR1CLE (0 : eucCarrier sysExY.State) = 0 := map_zero _
    constructor
    · intro h
      have h' := (congrArg eucR1CLE h).trans hz
      rw [exInY, sysExY_dynamics_apply] at h'
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h'
    · intro h
      have h' : sysExY.dynamics (exInY a, s) = (0 : eucCarrier eucR1) := by
        apply eucR1CLE.injective
        rw [exInY, sysExY_dynamics_apply, map_zero]
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
      exact h'
  exact (ContinuousSystem.mem_steadyStateSet sysExY (exInY a) (exOutY b) s).trans
    ((and_congr hr hd).trans and_comm)

/-- Before feedback, the input linearization of `sysExX` is `(-3, 1)` (`DS--Invariant.tex:2505`). -/
theorem sysExX_linearizationAt_inMap (i : eucBoxIn boxExX) (s₀ : eucCarrier eucR1)
    (v : linBoxIn (boxExX.map eucToLin)) :
    eucR1CLE ((sysExX.linearizationAt i s₀).inMap v) =
      -3 * eucR1CLE (eucToLinInEquiv boxExX v exPortB1) +
        eucR1CLE (eucToLinInEquiv boxExX v exPortA) := by
  have hf : fderiv ℝ (fun x ↦ sysExX.dynamics (x, s₀)) i = exXInCLM := by
    have hfun : (fun x ↦ sysExX.dynamics (x, s₀)) =
        (fun _ ↦ exXMidCLM s₀) + (exXInCLM : eucBoxIn boxExX → eucCarrier eucR1) := rfl
    rw [hfun, ((hasFDerivAt_const (exXMidCLM s₀) i).add exXInCLM.hasFDerivAt).fderiv, zero_add]
  have h0 : eucR1CLE ((sysExX.linearizationAt i s₀).inMap v) =
      eucR1CLE (fderiv ℝ (fun x ↦ sysExX.dynamics (x, s₀)) i (eucToLinInEquiv boxExX v)) :=
    congrArg eucR1CLE (ContinuousSystem.linearizationAt_inMap_apply sysExX i s₀ v)
  rw [h0, hf, exXInCLM_apply]

/-- Before feedback, the state linearization of `sysExX` is `(2)`, with positive eigenvalue `2 > 0`
(Example 4.42). -/
theorem sysExX_linearizationAt_midMap (i : eucBoxIn boxExX) (s₀ : eucCarrier eucR1)
    (v : eucToLin eucR1) :
    (sysExX.linearizationAt i s₀).midMap v = (2 : ℝ) • v := by
  have hf : fderiv ℝ (fun s ↦ sysExX.dynamics (i, s)) s₀ = exXMidCLM := by
    have hfun : (fun s ↦ sysExX.dynamics (i, s)) =
        (exXMidCLM : eucCarrier eucR1 → eucCarrier eucR1) + fun _ ↦ exXInCLM i := rfl
    rw [hfun, (exXMidCLM.hasFDerivAt.add (hasFDerivAt_const (exXInCLM i) s₀)).fderiv, add_zero]
  apply (eucToLinCarrierEquiv eucR1).injective
  rw [ContinuousSystem.linearizationAt_midMap_apply sysExX i s₀ v, hf,
    eucToLinCarrierEquiv_apply, eucToLinCarrierEquiv_apply]; rfl

/-- Before feedback, the output linearization of `sysExX` is `(1)` (`DS--Invariant.tex:2507`). -/
theorem sysExX_linearizationAt_outMap (i : eucBoxIn boxExX) (s₀ : eucCarrier eucR1)
    (v : eucToLin eucR1) :
    eucR1CLE (eucToLinOutEquiv boxExX ((sysExX.linearizationAt i s₀).outMap v)
      (TypedFinSet.singlePort eucR1)) = eucR1CLE (eucToLinCarrierEquiv eucR1 v) := by
  have h0 : eucToLinOutEquiv boxExX ((sysExX.linearizationAt i s₀).outMap v) =
      fderiv ℝ sysExX.readout s₀ (eucToLinCarrierEquiv eucR1 v) :=
    ContinuousSystem.linearizationAt_outMap_apply sysExX i s₀ v
  have hf : fderiv ℝ sysExX.readout s₀ = exXOutCLM := exXOutCLM.fderiv
  have h1 : eucToLinOutEquiv boxExX ((sysExX.linearizationAt i s₀).outMap v)
      (TypedFinSet.singlePort eucR1) =
      eucToLinCarrierEquiv eucR1 v := by
    have h2 : eucToLinOutEquiv boxExX ((sysExX.linearizationAt i s₀).outMap v) =
        exXOutCLM (eucToLinCarrierEquiv eucR1 v) :=
      h0.trans (congrArg (fun f : eucCarrier eucR1 →L[ℝ] eucBoxOut boxExX ↦
        f (eucToLinCarrierEquiv eucR1 v)) hf)
    have h3 : exXOutCLM (eucToLinCarrierEquiv eucR1 v)
        (TypedFinSet.singlePort eucR1) = eucToLinCarrierEquiv eucR1 v := by
      have h' : eucSingleOutCLE eucR1 eucR1 (exXOutCLM (eucToLinCarrierEquiv eucR1 v)) =
          eucToLinCarrierEquiv eucR1 v :=
        (eucSingleOutCLE eucR1 eucR1).apply_symm_apply _
      exact (eucSingleOutCLE_apply eucR1 eucR1 _).symm.trans h'
    exact (congrFun h2 _).trans h3
  exact congrArg eucR1CLE h1

/-- Derivative of `feedbackExWD`: `Φ^in = (0, 1)^T` (`DS--Invariant.tex:2513`). -/
theorem wireDerivIn_feedbackExWD (y : linBoxIn (boxExY.map eucToLin)) :
    wireDerivIn (feedbackExWD.map eucToLin) y
        (TypedFinSet.mapPortEquiv linCarrier (boxExX.map eucToLin).inp
          (TypedFinSet.mapPortEquiv eucToLin twoR
            (TypedFinSet.inlPort (TypedFinSet.singlePort eucR1)))) = 0 ∧
      wireDerivIn (feedbackExWD.map eucToLin) y
        (TypedFinSet.mapPortEquiv linCarrier (boxExX.map eucToLin).inp
          (TypedFinSet.mapPortEquiv eucToLin twoR
            (TypedFinSet.inrPort (TypedFinSet.singlePort eucR1)))) =
        y (TypedFinSet.mapPortEquiv linCarrier (boxExY.map eucToLin).inp
          (TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))) :=
  ⟨wireDerivIn_apply_inrPort (feedbackExWD.map eucToLin) y _
      (q := TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inl]),
   (wireDerivIn_apply_inlPort (feedbackExWD.map eucToLin) y _
      (q := TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inr])
      rfl).trans rfl⟩

/-- Derivative of `feedbackExWD`: `Φ^mid = (1, 0)^T` (`DS--Invariant.tex:2514`). -/
theorem wireDerivMid_feedbackExWD (x : linBoxOut (boxExX.map eucToLin)) :
    wireDerivMid (feedbackExWD.map eucToLin) x
        (TypedFinSet.mapPortEquiv linCarrier (boxExX.map eucToLin).inp
          (TypedFinSet.mapPortEquiv eucToLin twoR
            (TypedFinSet.inlPort (TypedFinSet.singlePort eucR1)))) =
        x (TypedFinSet.mapPortEquiv linCarrier (boxExX.map eucToLin).outp
          (TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))) ∧
      wireDerivMid (feedbackExWD.map eucToLin) x
        (TypedFinSet.mapPortEquiv linCarrier (boxExX.map eucToLin).inp
          (TypedFinSet.mapPortEquiv eucToLin twoR
            (TypedFinSet.inrPort (TypedFinSet.singlePort eucR1)))) = 0 :=
  ⟨(wireDerivMid_apply_inrPort (feedbackExWD.map eucToLin) x _
      (q := TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inl])
      rfl).trans rfl,
   wireDerivMid_apply_inlPort (feedbackExWD.map eucToLin) x _
      (q := TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))
      (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inr])⟩

/-- Derivative of `feedbackExWD`: `Φ^out = (1)` (`DS--Invariant.tex:2515`). -/
theorem wireDerivOut_feedbackExWD (x : linBoxOut (boxExX.map eucToLin)) :
    wireDerivOut (feedbackExWD.map eucToLin) x
        (TypedFinSet.mapPortEquiv linCarrier (boxExY.map eucToLin).outp
          (TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))) =
      x (TypedFinSet.mapPortEquiv linCarrier (boxExX.map eucToLin).outp
        (TypedFinSet.mapPortEquiv eucToLin oneR (TypedFinSet.singlePort eucR1))) :=
  (wireDerivOut_apply_port (feedbackExWD.map eucToLin) x _).trans rfl

/-- Compositionality on the example at any steady state `(a, a, s₀)`
(`DS--Invariant.tex:2518-2529`). -/
theorem sysExY_linearizationAt_eq_wire (a : ℝ) (s₀ : eucCarrier eucR1) (hs₀ : eucR1CLE s₀ = a) :
    (sysExX.linearizationAt (exInX a a) s₀).wire (feedbackExWD.map eucToLin) =
      sysExY.linearizationAt (exInY a) s₀ := by
  have hvin : vinp (feedbackExWD.map eucCarrier) (exInY a, sysExX.readout s₀) = exInX a a := by
    funext p; obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv eucCarrier twoR).surjective p
    refine TypedFinSet.sumCases
      (motive := fun p ↦ vinp (feedbackExWD.map eucCarrier) (exInY a, sysExX.readout s₀)
        (TypedFinSet.mapPortEquiv eucCarrier twoR p) =
        exInX a a (TypedFinSet.mapPortEquiv eucCarrier twoR p))
      (fun p₁ ↦ ?_) (fun p₂ ↦ ?_) p
    · obtain rfl := TypedFinSet.eq_singlePort eucR1 p₁
      rw [vinp_apply_inrPort _ _ _ _
        (q := TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1))
        (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inl]) rfl,
        sysExX_readout_apply]
      apply eucR1CLE.injective
      change eucR1CLE (eucR1CLE.symm (eucR1CLE s₀)) = eucR1CLE (eucR1CLE.symm a)
      rw [hs₀]
    · obtain rfl := TypedFinSet.eq_singlePort eucR1 p₂
      have h2' := vinp_apply_inlPort (feedbackExWD.map eucCarrier) (exInY a) (sysExX.readout s₀)
        exPortA (q := TypedFinSet.mapPortEquiv eucCarrier oneR (TypedFinSet.singlePort eucR1))
        (by simp [WiringDiagram.inHom_map, TypedFinSetHom.map_apply, inHom_feedbackExWD_inr]) rfl
      refine h2'.trans ?_
      exact (eucSingleInCLE_apply eucR1 eucR1
        ((eucSingleInCLE eucR1 eucR1).symm (eucR1CLE.symm a))).symm.trans
        ((eucSingleInCLE eucR1 eucR1).apply_symm_apply (eucR1CLE.symm a))
  rw [← hvin]; exact sysExX.linearizationAt_wire feedbackExWD (exInY a) s₀

private lemma linearSystem_inMap_heq {X : Box (FGModuleCat.{0} ℝ)}
    {M₁ M₂ : LinearSystem X} (h : M₁ = M₂) (y : linBoxIn X) :
    HEq (M₁.inMap y) (M₂.inMap y) := by
  subst h; rfl

private lemma linearSystem_midMap_heq {X : Box (FGModuleCat.{0} ℝ)}
    {M₁ M₂ : LinearSystem X} (h : M₁ = M₂) {v₁ : M₁.State} {v₂ : M₂.State} (hv : HEq v₁ v₂) :
    HEq (M₁.midMap v₁) (M₂.midMap v₂) := by
  subst h; cases hv; rfl

private lemma linearSystem_outMap_eq {X : Box (FGModuleCat.{0} ℝ)}
    {M₁ M₂ : LinearSystem X} (h : M₁ = M₂) {v₁ : M₁.State} {v₂ : M₂.State} (hv : HEq v₁ v₂) :
    M₁.outMap v₁ = M₂.outMap v₂ := by
  subst h; cases hv; rfl

/-- After feedback, the composite linearization has `inMap = (1)`, `midMap = (-1)` (stable,
eigenvalue `-1 < 0`), and `outMap = (1)` (`DS--Invariant.tex:2518-2530`). -/
theorem sysExY_linearizationAt_matrices (i : eucBoxIn boxExY) (s₀ : eucCarrier eucR1) :
    (∀ y : linBoxIn (boxExY.map eucToLin),
      eucR1CLE ((sysExY.linearizationAt i s₀).inMap y) =
        eucR1CLE (eucToLinInEquiv boxExY y (TypedFinSet.singlePort eucR1))) ∧
    (∀ v : eucToLin eucR1, (sysExY.linearizationAt i s₀).midMap v = (-1 : ℝ) • v) ∧
    (∀ v : eucToLin eucR1,
      eucR1CLE (eucToLinOutEquiv boxExY ((sysExY.linearizationAt i s₀).outMap v)
        (TypedFinSet.singlePort eucR1)) = eucR1CLE (eucToLinCarrierEquiv eucR1 v)) := by
  let i' := vinp (feedbackExWD.map eucCarrier) (i, sysExX.readout s₀)
  have hwire := sysExX.linearizationAt_wire feedbackExWD i s₀
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have h1 : (sysExY.linearizationAt i s₀).inMap y =
        (sysExX.linearizationAt i' s₀).inMap (wireDerivIn (feedbackExWD.map eucToLin) y) :=
      (eq_of_heq (linearSystem_inMap_heq hwire.symm y)).trans
        (LinearMap.congr_fun
          (LinearSystem.wire_inMap (feedbackExWD.map eucToLin) (sysExX.linearizationAt i' s₀)) y)
    rw [h1, sysExX_linearizationAt_inMap]
    obtain ⟨h0, h1'⟩ := wireDerivIn_feedbackExWD y
    have hp0 : eucR1CLE (eucToLinInEquiv boxExX
        (wireDerivIn (feedbackExWD.map eucToLin) y) exPortB1) = 0 :=
      (congrArg eucR1CLE h0).trans (map_zero _)
    have hp1 : eucToLinInEquiv boxExX (wireDerivIn (feedbackExWD.map eucToLin) y) exPortA =
        eucToLinInEquiv boxExY y (TypedFinSet.singlePort eucR1) := h1'
    rw [hp0, hp1]; ring
  · intro v
    have h1 : (sysExY.linearizationAt i s₀).midMap v =
        (sysExX.linearizationAt i' s₀).midMap v +
          (sysExX.linearizationAt i' s₀).inMap
            (wireDerivMid (feedbackExWD.map eucToLin) ((sysExX.linearizationAt i' s₀).outMap v)) :=
      (eq_of_heq (linearSystem_midMap_heq hwire.symm (HEq.refl v))).trans
        (LinearMap.congr_fun
          (LinearSystem.wire_midMap (feedbackExWD.map eucToLin) (sysExX.linearizationAt i' s₀)) v)
    apply eucR1CLE.injective
    have h2 : eucR1CLE ((sysExY.linearizationAt i s₀).midMap v) =
        eucR1CLE ((sysExX.linearizationAt i' s₀).midMap v) +
          eucR1CLE ((sysExX.linearizationAt i' s₀).inMap
            (wireDerivMid (feedbackExWD.map eucToLin) ((sysExX.linearizationAt i' s₀).outMap v))) :=
      (congrArg eucR1CLE h1).trans (map_add eucR1CLE _ _)
    rw [h2, sysExX_linearizationAt_midMap, sysExX_linearizationAt_inMap]
    obtain ⟨h0, h1'⟩ := wireDerivMid_feedbackExWD ((sysExX.linearizationAt i' s₀).outMap v)
    have hp0 : eucToLinInEquiv boxExX (wireDerivMid (feedbackExWD.map eucToLin)
        ((sysExX.linearizationAt i' s₀).outMap v)) exPortB1 =
        eucToLinOutEquiv boxExX ((sysExX.linearizationAt i' s₀).outMap v)
          (TypedFinSet.singlePort eucR1) := h0
    have hp1 : eucR1CLE (eucToLinInEquiv boxExX (wireDerivMid (feedbackExWD.map eucToLin)
        ((sysExX.linearizationAt i' s₀).outMap v)) exPortA) = 0 :=
      (congrArg eucR1CLE h1').trans (map_zero _)
    rw [hp0, hp1, add_zero, sysExX_linearizationAt_outMap]
    change eucR1CLE ((2 : ℝ) • eucToLinCarrierEquiv eucR1 v) +
        (-3) * eucR1CLE (eucToLinCarrierEquiv eucR1 v) =
      eucR1CLE ((-1 : ℝ) • eucToLinCarrierEquiv eucR1 v)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  · intro v
    have h1 : (sysExY.linearizationAt i s₀).outMap v =
        wireDerivOut (feedbackExWD.map eucToLin) ((sysExX.linearizationAt i' s₀).outMap v) :=
      (linearSystem_outMap_eq hwire.symm (HEq.refl v)).trans
        (LinearMap.congr_fun
          (LinearSystem.wire_outMap (feedbackExWD.map eucToLin) (sysExX.linearizationAt i' s₀)) v)
    rw [h1]
    exact (congrArg eucR1CLE
      (wireDerivOut_feedbackExWD ((sysExX.linearizationAt i' s₀).outMap v))).trans
      (sysExX_linearizationAt_outMap i' s₀ v)

/-- Compositionality of `StLin` on Example 4.42:
`stLinMap (CSQuot.mk sysExY) = MatSQQuot.wire feedbackExWD (stLinMap (CSQuot.mk sysExX))`. -/
theorem stLinMap_sysExY_eq_wire :
    stLinMap (CSQuot.mk sysExY) = MatSQQuot.wire feedbackExWD (stLinMap (CSQuot.mk sysExX)) := by
  have hnat := congrArg (fun f ↦ f (ULift.up (CSQuot.mk sysExX)))
    (stLinNatTrans.naturality feedbackExWD)
  change stLinMap (CSQuot.wire feedbackExWD (CSQuot.mk sysExX)) =
    MatSQQuot.wire feedbackExWD (stLinMap (CSQuot.mk sysExX)) at hnat
  rw [CSQuot.wire_mk] at hnat; exact hnat

end Papers.arxiv_1512_00802
