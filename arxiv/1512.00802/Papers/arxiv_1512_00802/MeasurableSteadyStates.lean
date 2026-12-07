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

public import Papers.arxiv_1512_00802.MeasurableSystems
public import Papers.arxiv_1512_00802.PortMatrices

/-!
# Steady-State Measure Matrices for Measurable Dynamical Systems

Formalizes the steady-state measure transformation `Stst : MS ⟶ Mat_{ℝ≥0∞}` from Section 4.3
(Corollary 4.32) of David I. Spivak, *The steady states of coupled dynamical systems
compose according to matrix arithmetic* (`arXiv:1512.00802v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1512_00802.MeasurableSystem.steadyStatePortMatrix`
- `Papers.arxiv_1512_00802.MeasurableSystem.steadyStatePortMatrix_unit`
- `Papers.arxiv_1512_00802.MeasurableSystem.steadyStatePortMatrix_unit_wire`
- `Papers.arxiv_1512_00802.MeasurableSystem.steadyStatePortMatrix_par`
- `Papers.arxiv_1512_00802.MeasurableSystem.steadyStatePortMatrix_par_wire`
- `Papers.arxiv_1512_00802.MeasurableSystem.steadyStatePortMatrix_wire_of_countable_fiber`
- `Papers.arxiv_1512_00802.MSQuot.steadyStatePortMatrix`
- `Papers.arxiv_1512_00802.CountableCSMeas`,
  `Papers.arxiv_1512_00802.countable_csMeasBoxOut_of_countable`
- `Papers.arxiv_1512_00802.MSCountableFunctor`,
  `Papers.arxiv_1512_00802.MatCountableFunctor`
- `Papers.arxiv_1512_00802.ststMSCountable`,
  `Papers.arxiv_1512_00802.instIsMonoidalStstMSCountable`

## Source correspondence

- Definition 4.31, Corollary 4.32 (`DS--Invariant.tex:2259-2279`):
  `MeasurableSystem.steadyStatePortMatrix`, `steadyStatePortMatrix_unit`,
  `steadyStatePortMatrix_unit_wire`, `steadyStatePortMatrix_par`,
  `steadyStatePortMatrix_par_wire`, `steadyStatePortMatrix_wire_of_countable_fiber`,
  `MSQuot.steadyStatePortMatrix`, `CountableCSMeas`, `ststMSCountable`,
  `instIsMonoidalStstMSCountable`.

## Formalization notes

In Corollary 4.32 (`DS--Invariant.tex:2270-2279`), the unconditioned statement over
arbitrary uncountable port spaces fails because σ-additivity of a measure does not apply to
uncountable disjoint unions of fibers. Here we prove the sharp repaired form under countable
output fibers (`steadyStatePortMatrix_wire_of_countable_fiber`) and package the monoidal natural
transformation on countable-port `CSMeasCat` boxes (`ststMSCountable`).
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory MeasureTheory

universe w

/-! ### Steady-State Measure Matrices for Measurable Systems (Corollary 4.32) -/

section MapParIsoAction

private lemma sumMap_id_left_eq_inl {D : Type*} {P Q R : TypedFinSet D}
    (g : Q ⟶ R) (a : P.ports) (x : (P.sum Q).ports)
    (hx : TypedFinSetHom.sumMap (𝟙 P) g x = TypedFinSet.inlPort a) :
    x = TypedFinSet.inlPort a :=
  TypedFinSet.sumCases
    (motive := fun x ↦ TypedFinSetHom.sumMap (𝟙 P) g x = TypedFinSet.inlPort a →
      x = TypedFinSet.inlPort a)
    (fun _ h ↦ by
      simp only [TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.id_apply] at h
      exact congrArg TypedFinSet.inlPort (TypedFinSet.inlPort_injective h))
    (fun q h ↦ by
      have h' := congrArg (TypedFinSet.sumEquiv P R) h
      simp only [TypedFinSetHom.sumMap_inrPort, TypedFinSet.sumEquiv_inrPort,
        TypedFinSet.sumEquiv_inlPort, reduceCtorEq] at h')
    x hx

private lemma sumElim_eq_inl_imp {D : Type*} {A C E : TypedFinSet D}
    (f : A ⟶ C.sum E) (c : C.ports) (x : (A.sum E).ports)
    (hx : TypedFinSetHom.sumElim f (TypedFinSetHom.inr C E) x = TypedFinSet.inlPort c) :
    ∃ a : A.ports, x = TypedFinSet.inlPort a ∧ f a = TypedFinSet.inlPort c :=
  TypedFinSet.sumCases
    (motive := fun x ↦ TypedFinSetHom.sumElim f (TypedFinSetHom.inr C E) x =
      TypedFinSet.inlPort c →
      ∃ a : A.ports, x = TypedFinSet.inlPort a ∧ f a = TypedFinSet.inlPort c)
    (fun a ha ↦ ⟨a, rfl, by simpa only [TypedFinSetHom.sumElim_inlPort] using ha⟩)
    (fun _ hr ↦ by
      have h' := congrArg (TypedFinSet.sumEquiv C E) hr
      simp only [TypedFinSetHom.sumElim_inrPort, TypedFinSetHom.inr_apply,
        TypedFinSet.sumEquiv_inrPort, TypedFinSet.sumEquiv_inlPort, reduceCtorEq] at h')
    x hx

lemma outHom_mapParIso_inlPort {C D : Type*} (F : C → D) (X₁ X₂ : Box C)
    (q : X₁.outp.ports) :
    WiringDiagram.outHom (Box.mapParIso F X₁ X₂).hom
        (TypedFinSet.mapPortEquiv F (X₁.outp.sum X₂.outp) (TypedFinSet.inlPort q)) =
      TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.outp q) := by
  let εF : Box.closed D ⟶ (Box.closed C).map F := Functor.LaxMonoidal.ε (Box.mapFunctor F)
  let X₂' : Box C := ⟨X₂.inp, TypedFinSet.empty C⟩
  let ι₂ : Box.closed C ⟶ X₂' :=
    WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)
  let π₂ : X₂ ⟶ X₂' :=
    WiringDiagram.mkHom (TypedFinSetHom.inl X₂.inp X₂.outp) (TypedFinSetHom.ofEmpty _)
  have hru : (WiringDiagram.boxRightUnitor (X₁.map F)).hom =
      WiringDiagram.par (𝟙 (X₁.map F)) εF ≫ (Box.mapParIso F X₁ (Box.closed C)).hom ≫
        WiringDiagram.map F (WiringDiagram.boxRightUnitor X₁).hom :=
    Functor.LaxMonoidal.right_unitality (Box.mapFunctor F) X₁
  have hru_out := congrArg (fun φ : (X₁.map F).par (Box.closed D) ⟶ X₁.map F ↦
    WiringDiagram.outHom φ (TypedFinSet.mapPortEquiv F X₁.outp q)) hru
  simp only [WiringDiagram.outHom_comp, WiringDiagram.outHom_boxRightUnitor_hom,
    WiringDiagram.outHom_map, WiringDiagram.outHom_par, WiringDiagram.outHom_id,
    TypedFinSetHom.comp_apply, TypedFinSetHom.sumEmpty_inv_apply,
    TypedFinSetHom.map_apply] at hru_out
  have hbase := sumMap_id_left_eq_inl _ _ _ hru_out.symm
  have hnat1 : WiringDiagram.par (𝟙 (X₁.map F)) (WiringDiagram.map F ι₂) ≫
      (Box.mapParIso F X₁ X₂').hom =
      (Box.mapParIso F X₁ (Box.closed C)).hom ≫
        WiringDiagram.map F (WiringDiagram.par (𝟙 X₁) ι₂) :=
    Functor.LaxMonoidal.μ_natural_right (Box.mapFunctor F) X₁ ι₂
  have hnat1_out := congrArg
    (fun φ : (X₁.map F).par ((Box.closed C).map F) ⟶ (X₁.par X₂').map F ↦
      WiringDiagram.outHom φ
        (TypedFinSet.mapPortEquiv F (X₁.outp.sum X₂'.outp) (TypedFinSet.inlPort q))) hnat1
  simp only [WiringDiagram.outHom_comp, WiringDiagram.outHom_map, WiringDiagram.outHom_par,
    WiringDiagram.outHom_id, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply,
    TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.id_apply] at hnat1_out
  have hmid := sumMap_id_left_eq_inl _ _ _ (hnat1_out.trans hbase)
  have hnat2 : WiringDiagram.par (𝟙 (X₁.map F)) (WiringDiagram.map F π₂) ≫
      (Box.mapParIso F X₁ X₂').hom =
      (Box.mapParIso F X₁ X₂).hom ≫ WiringDiagram.map F (WiringDiagram.par (𝟙 X₁) π₂) :=
    Functor.LaxMonoidal.μ_natural_right (Box.mapFunctor F) X₁ π₂
  have hnat2_out := congrArg (fun φ : (X₁.map F).par (X₂.map F) ⟶ (X₁.par X₂').map F ↦
    WiringDiagram.outHom φ
      (TypedFinSet.mapPortEquiv F (X₁.outp.sum X₂'.outp) (TypedFinSet.inlPort q))) hnat2
  simp only [WiringDiagram.outHom_comp, WiringDiagram.outHom_map, WiringDiagram.outHom_par,
    WiringDiagram.outHom_id, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply,
    TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.id_apply, hmid] at hnat2_out
  exact hnat2_out.symm

lemma outHom_mapParIso_inrPort {C D : Type*} (F : C → D) (X₁ X₂ : Box C)
    (q : X₂.outp.ports) :
    WiringDiagram.outHom (Box.mapParIso F X₁ X₂).hom
        (TypedFinSet.mapPortEquiv F (X₁.outp.sum X₂.outp) (TypedFinSet.inrPort q)) =
      TypedFinSet.inrPort (TypedFinSet.mapPortEquiv F X₂.outp q) := by
  have hbr : (Box.mapParIso F X₂ X₁).hom ≫
        WiringDiagram.map F (WiringDiagram.boxBraiding X₂ X₁).hom =
      (WiringDiagram.boxBraiding (X₂.map F) (X₁.map F)).hom ≫ (Box.mapParIso F X₁ X₂).hom :=
    Functor.LaxBraided.braided (F := Box.mapFunctor F) X₂ X₁
  have hbr_out := congrArg (fun φ : (X₂.map F).par (X₁.map F) ⟶ (X₁.par X₂).map F ↦
    WiringDiagram.outHom φ
      (TypedFinSet.mapPortEquiv F (X₁.outp.sum X₂.outp) (TypedFinSet.inrPort q))) hbr
  simp only [WiringDiagram.outHom_comp, WiringDiagram.outHom_map,
    WiringDiagram.outHom_boxBraiding_hom, TypedFinSetHom.comp_apply, TypedFinSetHom.map_apply,
    TypedFinSetHom.sumComm_hom_inr, outHom_mapParIso_inlPort] at hbr_out
  have hinv := congrArg (TypedFinSetHom.sumComm (X₁.map F).outp (X₂.map F).outp).inv hbr_out.symm
  simpa only [TypedFinSetHom.iso_hom_inv_apply, TypedFinSetHom.sumComm_inv_inl] using hinv

lemma inHom_mapParIso_inlPort {C D : Type*} (F : C → D) (X₁ X₂ : Box C)
    (p : X₁.inp.ports) :
    WiringDiagram.inHom (Box.mapParIso F X₁ X₂).hom
        (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p)) =
      TypedFinSet.inlPort
        (TypedFinSet.mapPortEquiv F (X₁.inp.sum X₂.inp) (TypedFinSet.inlPort p)) := by
  let εF : Box.closed D ⟶ (Box.closed C).map F := Functor.LaxMonoidal.ε (Box.mapFunctor F)
  let X₂₀ : Box C := ⟨TypedFinSet.empty C, X₂.outp⟩
  let τ₂ : X₂₀ ⟶ Box.closed C :=
    WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)
  let σ₂ : X₂₀ ⟶ X₂ := WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (𝟙 X₂.outp)
  have hru : (WiringDiagram.boxRightUnitor (X₁.map F)).hom =
      (WiringDiagram.par (𝟙 (X₁.map F)) εF ≫ (Box.mapParIso F X₁ (Box.closed C)).hom) ≫
        WiringDiagram.map F (WiringDiagram.boxRightUnitor X₁).hom := by
    rw [Category.assoc]; exact Functor.LaxMonoidal.right_unitality (Box.mapFunctor F) X₁
  have hru_in := congrArg (fun φ : (X₁.map F).par (Box.closed D) ⟶ X₁.map F ↦
    WiringDiagram.inHom φ (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p))) hru
  simp only [WiringDiagram.inHom_comp, WiringDiagram.inHom_boxRightUnitor_hom,
    WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_id, TypedFinSetHom.comp_apply,
    TypedFinSetHom.sumEmpty_hom_inl, TypedFinSetHom.inl_apply, TypedFinSetHom.sumMap_inlPort,
    TypedFinSetHom.sumElim_inlPort] at hru_in
  obtain ⟨y, hy1, hy2⟩ := sumElim_eq_inl_imp _ _ _ hru_in.symm
  have hbase : WiringDiagram.inHom (Box.mapParIso F X₁ (Box.closed C)).hom
      (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p)) =
      TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F (X₁.inp.sum (Box.closed C).inp)
        (TypedFinSet.inlPort p)) := by
    obtain ⟨y', rfl⟩ := (TypedFinSet.mapPortEquiv F (X₁.inp.sum (Box.closed C).inp)).surjective y
    have hy' : ∀ y' : (X₁.inp.sum (Box.closed C).inp).ports,
        (WiringDiagram.inHom (WiringDiagram.map F (WiringDiagram.boxRightUnitor X₁).hom) ≫
          TypedFinSetHom.sumMap (𝟙 (TypedFinSet.map F X₁.inp))
            (WiringDiagram.outHom (WiringDiagram.par (𝟙 (X₁.map F)) εF ≫
              (Box.mapParIso F X₁ (Box.closed C)).hom)))
          (TypedFinSet.mapPortEquiv F (X₁.inp.sum (Box.closed C).inp) y') =
        TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p) →
        y' = TypedFinSet.inlPort p :=
      TypedFinSet.sumCases
        (fun a ha ↦ by
          simp only [TypedFinSetHom.comp_apply, WiringDiagram.inHom_map,
            WiringDiagram.inHom_boxRightUnitor_hom, TypedFinSetHom.map_apply,
            TypedFinSetHom.inl_apply, TypedFinSetHom.mapSumIso_inv_inlPort,
            TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.id_apply,
            TypedFinSetHom.sumEmpty_hom_inl] at ha
          exact congrArg TypedFinSet.inlPort
            ((TypedFinSet.mapPortEquiv F X₁.inp).injective (TypedFinSet.inlPort_injective ha)))
        (fun e _ ↦ TypedFinSet.emptyElim e)
    rw [hy' y' hy2] at hy1; exact sumMap_id_left_eq_inl _ _ _ hy1
  have hnat1 : WiringDiagram.par (𝟙 (X₁.map F)) (WiringDiagram.map F τ₂) ≫
      (Box.mapParIso F X₁ (Box.closed C)).hom =
      (Box.mapParIso F X₁ X₂₀).hom ≫ WiringDiagram.map F (WiringDiagram.par (𝟙 X₁) τ₂) :=
    Functor.LaxMonoidal.μ_natural_right (Box.mapFunctor F) X₁ τ₂
  have hnat1_in := congrArg (fun φ : (X₁.map F).par (X₂₀.map F) ⟶ (X₁.par (Box.closed C)).map F ↦
    WiringDiagram.inHom φ (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p))) hnat1
  simp only [WiringDiagram.inHom_comp, WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_id,
    TypedFinSetHom.comp_apply, TypedFinSetHom.inl_apply, TypedFinSetHom.sumMap_inlPort,
    TypedFinSetHom.sumElim_inlPort, hbase, TypedFinSetHom.id_apply] at hnat1_in
  obtain ⟨z, hz1, hz2⟩ := sumElim_eq_inl_imp _ _ _ hnat1_in.symm
  have hmid : WiringDiagram.inHom (Box.mapParIso F X₁ X₂₀).hom
      (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p)) =
      TypedFinSet.inlPort
        (TypedFinSet.mapPortEquiv F (X₁.inp.sum X₂₀.inp) (TypedFinSet.inlPort p)) := by
    obtain ⟨z', rfl⟩ := (TypedFinSet.mapPortEquiv F (X₁.inp.sum X₂₀.inp)).surjective z
    have hz' : ∀ z' : (X₁.inp.sum X₂₀.inp).ports,
        (WiringDiagram.inHom (WiringDiagram.map F (WiringDiagram.par (𝟙 X₁) τ₂)) ≫
          TypedFinSetHom.sumMap (𝟙 (TypedFinSet.map F (X₁.inp.sum (Box.closed C).inp)))
            (WiringDiagram.outHom (Box.mapParIso F X₁ X₂₀).hom))
          (TypedFinSet.mapPortEquiv F (X₁.inp.sum X₂₀.inp) z') =
        TypedFinSet.inlPort
          (TypedFinSet.mapPortEquiv F (X₁.inp.sum (Box.closed C).inp) (TypedFinSet.inlPort p)) →
        z' = TypedFinSet.inlPort p :=
      TypedFinSet.sumCases
        (fun a ha ↦ by
          simp only [TypedFinSetHom.comp_apply, WiringDiagram.inHom_map,
            WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_id, TypedFinSetHom.map_apply,
            TypedFinSetHom.inl_apply, TypedFinSetHom.sumMap_inlPort,
            TypedFinSetHom.mapSumIso_inv_inlPort, TypedFinSetHom.id_apply] at ha
          exact congrArg TypedFinSet.inlPort (TypedFinSet.inlPort_injective
            ((TypedFinSet.mapPortEquiv F (X₁.inp.sum (Box.closed C).inp)).injective
              (TypedFinSet.inlPort_injective ha))))
        (fun e _ ↦ TypedFinSet.emptyElim e)
    rwa [hz' z' hz2] at hz1
  have hnat2 : WiringDiagram.par (𝟙 (X₁.map F)) (WiringDiagram.map F σ₂) ≫
      (Box.mapParIso F X₁ X₂).hom =
      (Box.mapParIso F X₁ X₂₀).hom ≫ WiringDiagram.map F (WiringDiagram.par (𝟙 X₁) σ₂) :=
    Functor.LaxMonoidal.μ_natural_right (Box.mapFunctor F) X₁ σ₂
  have hnat2_in := congrArg (fun φ : (X₁.map F).par (X₂₀.map F) ⟶ (X₁.par X₂).map F ↦
    WiringDiagram.inHom φ (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₁.inp p))) hnat2
  simp only [WiringDiagram.inHom_comp, WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_id,
    WiringDiagram.inHom_map, TypedFinSetHom.comp_apply, TypedFinSetHom.inl_apply,
    TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.map_apply,
    TypedFinSetHom.mapSumIso_inv_inlPort, TypedFinSetHom.id_apply, hmid] at hnat2_in
  exact sumMap_id_left_eq_inl _ _ _ hnat2_in

lemma inHom_mapParIso_inrPort {C D : Type*} (F : C → D) (X₁ X₂ : Box C)
    (p : X₂.inp.ports) :
    WiringDiagram.inHom (Box.mapParIso F X₁ X₂).hom
        (TypedFinSet.inrPort (TypedFinSet.mapPortEquiv F X₂.inp p)) =
      TypedFinSet.inlPort
        (TypedFinSet.mapPortEquiv F (X₁.inp.sum X₂.inp) (TypedFinSet.inrPort p)) := by
  have hbr : (Box.mapParIso F X₂ X₁).hom ≫
        WiringDiagram.map F (WiringDiagram.boxBraiding X₂ X₁).hom =
      (WiringDiagram.boxBraiding (X₂.map F) (X₁.map F)).hom ≫ (Box.mapParIso F X₁ X₂).hom :=
    Functor.LaxBraided.braided (F := Box.mapFunctor F) X₂ X₁
  have hbr_in := congrArg (fun φ : (X₂.map F).par (X₁.map F) ⟶ (X₁.par X₂).map F ↦
    WiringDiagram.inHom φ (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F X₂.inp p))) hbr
  simp only [WiringDiagram.inHom_comp, WiringDiagram.inHom_map,
    WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.comp_apply, TypedFinSetHom.sumComm_hom_inl,
    TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort, inHom_mapParIso_inlPort,
    TypedFinSetHom.map_apply, TypedFinSetHom.mapSumIso_inv_inlPort,
    TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.id_apply] at hbr_in
  exact sumMap_id_left_eq_inl _ _ _ hbr_in.symm

end MapParIsoAction

namespace MeasurableSystem

/-- Steady-state measure matrix `Stst(F) : PortMatrix ENNReal (X.map csMeasCarrier)` of a
measurable system `F` (Definition 4.31, `DS--Invariant.tex:2259-2268`). -/
noncomputable def steadyStatePortMatrix {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) :
    PortMatrix ENNReal (X.map csMeasCarrier) :=
  fun p ↦ F.steadyStateMeasure p.1 p.2

@[simp]
lemma steadyStatePortMatrix_apply {X : Box CSMeasCat.{w}} (F : MeasurableSystem X)
    (i : csMeasBoxIn X) (j : csMeasBoxOut X) :
    F.steadyStatePortMatrix (i, j) = F.steadyStateMeasure i j := by rfl

/-- Entrywise unit law: every entry of `MeasurableSystem.unit.steadyStatePortMatrix` is `1`. -/
theorem steadyStatePortMatrix_unit
    (i : csMeasBoxIn (Box.closed CSMeasCat.{w}))
    (j : csMeasBoxOut (Box.closed CSMeasCat.{w})) :
    MeasurableSystem.unit.{w}.steadyStatePortMatrix (i, j) = 1 := by
  rw [steadyStatePortMatrix_apply, steadyStateMeasure_def]
  have hset : MeasurableSystem.unit.{w}.steadyStateSet i j = Set.univ := by
    ext u; simp only [mem_steadyStateSet, Set.mem_univ, iff_true]
    exact ⟨funext fun e ↦ Empty.elim e, rfl⟩
  rw [hset]; change (Measure.dirac PUnit.unit) Set.univ = 1
  rw [Measure.dirac_apply' _ MeasurableSet.univ]; simp

/-- Categorical unit law: wiring `PortMatrix.unit` along `Box.mapClosedIso csMeasCarrier` equals
`MeasurableSystem.unit.steadyStatePortMatrix`. -/
theorem steadyStatePortMatrix_unit_wire :
    PortMatrix.unit.{0, w}.wire (Box.mapClosedIso csMeasCarrier).hom =
      MeasurableSystem.unit.{w}.steadyStatePortMatrix := by
  funext ⟨i, j⟩
  let eOut : (Box.closed (Type w)).outVal ≃ csMeasBoxOut (Box.closed CSMeasCat.{w}) :=
    { toFun := fun _ e ↦ Empty.elim e, invFun := fun _ e ↦ Empty.elim e,
      left_inv := fun _ ↦ funext fun e ↦ Empty.elim e,
      right_inv := fun _ ↦ funext fun e ↦ Empty.elim e }
  rw [PortMatrix.wire_of_bijection (Box.mapClosedIso csMeasCarrier).hom PortMatrix.unit
    (fun _ e ↦ Empty.elim e) eOut (fun _ _ ↦ funext fun e ↦ Empty.elim e)
    (fun _ ↦ funext fun e ↦ Empty.elim e) i j,
    PortMatrix.unit_apply, steadyStatePortMatrix_unit]

/-- Unconditional entrywise parallel law for measurable steady-state matrices (via
`Measure.prod_prod`). -/
theorem steadyStatePortMatrix_par {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂)
    (i : csMeasBoxIn (X₁.par X₂)) (j : csMeasBoxOut (X₁.par X₂)) :
    (F₁.par F₂).steadyStatePortMatrix (i, j) =
      F₁.steadyStatePortMatrix ((csMeasParInEquiv X₁ X₂ i).1, (csMeasParOutEquiv X₁ X₂ j).1) *
        F₂.steadyStatePortMatrix ((csMeasParInEquiv X₁ X₂ i).2, (csMeasParOutEquiv X₁ X₂ j).2) := by
  rw [steadyStatePortMatrix_apply, steadyStatePortMatrix_apply, steadyStatePortMatrix_apply,
    steadyStateMeasure_def, steadyStateMeasure_def, steadyStateMeasure_def]
  have hset : (F₁.par F₂).steadyStateSet i j =
      F₁.steadyStateSet (csMeasParInEquiv X₁ X₂ i).1 (csMeasParOutEquiv X₁ X₂ j).1 ×ˢ
        F₂.steadyStateSet (csMeasParInEquiv X₁ X₂ i).2 (csMeasParOutEquiv X₁ X₂ j).2 := by
    refine Set.ext fun s ↦ ?_
    rcases s with ⟨s₁, s₂⟩
    have hs : (s₁, s₂) ∈ (F₁.par F₂).steadyStateSet i j ↔
        (F₁.par F₂).readout (s₁, s₂) = j ∧ (F₁.par F₂).update (i, (s₁, s₂)) = (s₁, s₂) :=
      (F₁.par F₂).mem_steadyStateSet i j (s₁, s₂)
    have hp : (s₁, s₂) ∈
          F₁.steadyStateSet (csMeasParInEquiv X₁ X₂ i).1 (csMeasParOutEquiv X₁ X₂ j).1 ×ˢ
          F₂.steadyStateSet (csMeasParInEquiv X₁ X₂ i).2 (csMeasParOutEquiv X₁ X₂ j).2 ↔
        s₁ ∈ F₁.steadyStateSet (csMeasParInEquiv X₁ X₂ i).1 (csMeasParOutEquiv X₁ X₂ j).1 ∧
          s₂ ∈ F₂.steadyStateSet (csMeasParInEquiv X₁ X₂ i).2 (csMeasParOutEquiv X₁ X₂ j).2 :=
      Set.mem_prod
    refine (hs.trans ?_).trans hp.symm
    change ((csMeasParOutEquiv X₁ X₂).symm (F₁.readout s₁, F₂.readout s₂) = j ∧
        (F₁.update ((csMeasParInEquiv X₁ X₂ i).1, s₁),
         F₂.update ((csMeasParInEquiv X₁ X₂ i).2, s₂)) = (s₁, s₂)) ↔
      s₁ ∈ F₁.steadyStateSet (csMeasParInEquiv X₁ X₂ i).1 (csMeasParOutEquiv X₁ X₂ j).1 ∧
        s₂ ∈ F₂.steadyStateSet (csMeasParInEquiv X₁ X₂ i).2 (csMeasParOutEquiv X₁ X₂ j).2
    rw [mem_steadyStateSet, mem_steadyStateSet]
    constructor
    · rintro ⟨hr, hu⟩
      have hr' : (F₁.readout s₁, F₂.readout s₂) = csMeasParOutEquiv X₁ X₂ j := by
        simpa only [MeasurableEquiv.apply_symm_apply] using congrArg (csMeasParOutEquiv X₁ X₂) hr
      exact ⟨⟨congrArg Prod.fst hr', congrArg Prod.fst hu⟩,
        ⟨congrArg Prod.snd hr', congrArg Prod.snd hu⟩⟩
    · rintro ⟨⟨hr₁, hu₁⟩, ⟨hr₂, hu₂⟩⟩
      refine ⟨(csMeasParOutEquiv X₁ X₂).injective ?_, Prod.ext hu₁ hu₂⟩
      rw [MeasurableEquiv.apply_symm_apply]
      exact Prod.ext hr₁ hr₂
  rw [hset]
  exact Measure.prod_prod _ _

private def csMeasMapParOutEquiv (X₁ X₂ : Box CSMeasCat.{w}) :
    ((X₁.map csMeasCarrier).par (X₂.map csMeasCarrier)).outVal ≃ csMeasBoxOut (X₁.par X₂) :=
  ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier)).trans
    (csMeasParOutEquiv X₁ X₂).symm.toEquiv

private def csMeasMapParInFun (X₁ X₂ : Box CSMeasCat.{w}) (i : csMeasBoxIn (X₁.par X₂)) :
    ((X₁.map csMeasCarrier).par (X₂.map csMeasCarrier)).inVal :=
  ((X₁.map csMeasCarrier).parInEquiv (X₂.map csMeasCarrier)).symm (csMeasParInEquiv X₁ X₂ i)

/-- Categorical parallel law: wiring `F₁.steadyStatePortMatrix.par F₂.steadyStatePortMatrix` along
`Box.mapParIso csMeasCarrier X₁ X₂` equals `(F₁.par F₂).steadyStatePortMatrix`. -/
theorem steadyStatePortMatrix_par_wire {X₁ X₂ : Box CSMeasCat.{w}}
    (F₁ : MeasurableSystem X₁) (F₂ : MeasurableSystem X₂) :
    (F₁.steadyStatePortMatrix.par F₂.steadyStatePortMatrix).wire
        (Box.mapParIso csMeasCarrier X₁ X₂).hom =
      (F₁.par F₂).steadyStatePortMatrix := by
  funext ⟨i, j⟩
  rw [PortMatrix.wire_of_bijection (Box.mapParIso csMeasCarrier X₁ X₂).hom
    (F₁.steadyStatePortMatrix.par F₂.steadyStatePortMatrix)
    (csMeasMapParInFun X₁ X₂) (csMeasMapParOutEquiv X₁ X₂)
    (fun i k ↦ by
      funext p
      refine TypedFinSet.sumCases
        (motive := fun p ↦ vinp (Box.mapParIso csMeasCarrier X₁ X₂).hom (i, k) p =
          csMeasMapParInFun X₁ X₂ i p) ?_ ?_ p
      · intro q
        obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv csMeasCarrier X₁.inp).surjective q
        have h := vinp_apply_inlPort (Box.mapParIso csMeasCarrier X₁ X₂).hom i k
          (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv csMeasCarrier X₁.inp q'))
          (q := TypedFinSet.mapPortEquiv csMeasCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inlPort q'))
          (inHom_mapParIso_inlPort csMeasCarrier X₁ X₂ q') rfl
        exact h.trans (by
          rw [csMeasMapParInFun, Box.parInEquiv_symm_inlPort, csMeasParInEquiv_apply_fst]; rfl)
      · intro q
        obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv csMeasCarrier X₂.inp).surjective q
        have h := vinp_apply_inlPort (Box.mapParIso csMeasCarrier X₁ X₂).hom i k
          (TypedFinSet.inrPort (TypedFinSet.mapPortEquiv csMeasCarrier X₂.inp q'))
          (q := TypedFinSet.mapPortEquiv csMeasCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inrPort q'))
          (inHom_mapParIso_inrPort csMeasCarrier X₁ X₂ q') rfl
        exact h.trans (by
          rw [csMeasMapParInFun, Box.parInEquiv_symm_inrPort, csMeasParInEquiv_apply_snd]; rfl))
    (fun k ↦ by
      funext p
      obtain ⟨p', rfl⟩ :=
        (TypedFinSet.mapPortEquiv csMeasCarrier (X₁.outp.sum X₂.outp)).surjective p
      refine TypedFinSet.sumCases
        (motive := fun p' ↦
          voutp (Box.mapParIso csMeasCarrier X₁ X₂).hom k
            (TypedFinSet.mapPortEquiv csMeasCarrier (X₁.outp.sum X₂.outp) p') =
          csMeasMapParOutEquiv X₁ X₂ k
            (TypedFinSet.mapPortEquiv csMeasCarrier (X₁.outp.sum X₂.outp) p')) ?_ ?_ p'
      · intro q
        have h := voutp_apply_of_eq (Box.mapParIso csMeasCarrier X₁ X₂).hom k
          (TypedFinSet.mapPortEquiv csMeasCarrier (X₁.outp.sum X₂.outp) (TypedFinSet.inlPort q))
          (q := TypedFinSet.inlPort (TypedFinSet.mapPortEquiv csMeasCarrier X₁.outp q))
          (outHom_mapParIso_inlPort csMeasCarrier X₁ X₂ q) rfl
        have h1 : k (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv csMeasCarrier X₁.outp q)) =
            ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier) k).1
              (TypedFinSet.mapPortEquiv csMeasCarrier X₁.outp q) :=
          (congrFun (Box.parOutEquiv_apply_fst (X₁.map csMeasCarrier) (X₂.map csMeasCarrier) k)
            (TypedFinSet.mapPortEquiv csMeasCarrier X₁.outp q)).symm
        have h2 := csMeasParOutEquiv_symm_inlPort X₁ X₂
          ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier) k).1
          ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier) k).2 q
        rw [Prod.mk.eta] at h2
        exact h.trans (h1.trans h2.symm)
      · intro q
        have h := voutp_apply_of_eq (Box.mapParIso csMeasCarrier X₁ X₂).hom k
          (TypedFinSet.mapPortEquiv csMeasCarrier (X₁.outp.sum X₂.outp) (TypedFinSet.inrPort q))
          (q := TypedFinSet.inrPort (TypedFinSet.mapPortEquiv csMeasCarrier X₂.outp q))
          (outHom_mapParIso_inrPort csMeasCarrier X₁ X₂ q) rfl
        have h1 : k (TypedFinSet.inrPort (TypedFinSet.mapPortEquiv csMeasCarrier X₂.outp q)) =
            ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier) k).2
              (TypedFinSet.mapPortEquiv csMeasCarrier X₂.outp q) :=
          (congrFun (Box.parOutEquiv_apply_snd (X₁.map csMeasCarrier) (X₂.map csMeasCarrier) k)
            (TypedFinSet.mapPortEquiv csMeasCarrier X₂.outp q)).symm
        have h2 := csMeasParOutEquiv_symm_inrPort X₁ X₂
          ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier) k).1
          ((X₁.map csMeasCarrier).parOutEquiv (X₂.map csMeasCarrier) k).2 q
        rw [Prod.mk.eta] at h2
        exact h.trans (h1.trans h2.symm)) i j]
  rw [PortMatrix.par_apply, steadyStatePortMatrix_par]
  simp [csMeasMapParInFun, csMeasMapParOutEquiv]

/-- Sharp repaired wiring law for Corollary 4.32: whenever
every output fiber of `φ : X ⟶ Y` is countable, wiring commutes with taking steady-state measure
matrices. -/
theorem steadyStatePortMatrix_wire_of_countable_fiber {X Y : Box CSMeasCat.{w}}
    (φ : X ⟶ Y) (F : MeasurableSystem X)
    (hcount : ∀ j : csMeasBoxOut Y,
      Countable {k : csMeasBoxOut X // voutp (WiringDiagram.map csMeasCarrier φ) k = j}) :
    (F.wire φ).steadyStatePortMatrix =
      F.steadyStatePortMatrix.wire (WiringDiagram.map csMeasCarrier φ) := by
  funext ⟨i, j⟩
  have : Countable {k : csMeasBoxOut X // voutp (WiringDiagram.map csMeasCarrier φ) k = j} :=
    hcount j
  rw [steadyStatePortMatrix_apply, steadyStateMeasure_def, PortMatrix.wire_apply,
    CompleteCommSemiring.sSum_ennreal]
  let A : {k : csMeasBoxOut X // voutp (WiringDiagram.map csMeasCarrier φ) k = j} → Set F.State :=
    fun k ↦ F.steadyStateSet (vinp (WiringDiagram.map csMeasCarrier φ) (i, k.1)) k.1
  have hUnion : (F.wire φ).steadyStateSet i j = ⋃ k, A k := by
    refine Set.ext fun (s : F.State) ↦ ?_
    have hs : s ∈ (F.wire φ).steadyStateSet i j ↔
        (F.wire φ).readout s = j ∧ (F.wire φ).update (i, s) = s :=
      (F.wire φ).mem_steadyStateSet i j s
    have hU : s ∈ ⋃ k, A k ↔ ∃ k, s ∈ A k := Set.mem_iUnion
    refine (hs.trans ?_).trans hU.symm
    change (csMeasVoutp φ (F.readout s) = j ∧
        F.update (csMeasVinp φ (i, F.readout s), s) = s) ↔ ∃ k, s ∈ A k
    rw [csMeasVoutp_def, csMeasVinp_def]
    simp only [A, mem_steadyStateSet]
    constructor
    · rintro ⟨hr, hu⟩
      exact ⟨⟨F.readout s, hr⟩, rfl, hu⟩
    · rintro ⟨⟨k, hk⟩, hr, hu⟩
      refine ⟨hr.symm ▸ hk, ?_⟩
      rw [hr]
      exact hu
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    intro s hs₁ hs₂
    rw [mem_steadyStateSet] at hs₁ hs₂
    exact hne (Subtype.ext (hs₁.1.symm.trans hs₂.1))
  have hmeas : ∀ k, MeasurableSet (A k) := fun k ↦ F.measurableSet_steadyStateSet _ _
  change F.measure ((F.wire φ).steadyStateSet i j) = _
  rw [hUnion, measure_iUnion hdisj hmeas]
  simp only [A, steadyStatePortMatrix_apply, steadyStateMeasure_def]

end MeasurableSystem

/-- Steady-state measure matrix of an isomorphism class `q : MSQuot X`. -/
noncomputable def MSQuot.steadyStatePortMatrix {X : Box CSMeasCat.{w}} (q : MSQuot X) :
    PortMatrix ENNReal (X.map csMeasCarrier) :=
  fun p ↦ q.steadyStateMeasure p.1 p.2

@[simp]
lemma MSQuot.steadyStatePortMatrix_mk {X : Box CSMeasCat.{w}} (F : MeasurableSystem X) :
    (MSQuot.mk F).steadyStatePortMatrix = F.steadyStatePortMatrix := by
  funext ⟨i, j⟩
  exact MSQuot.steadyStateMeasure_mk F i j

private lemma leftUnitor_eq_rightUnitor_closed (C : Type*) :
    (λ_ (Box.closed C)).hom = (ρ_ (Box.closed C)).hom := by
  apply WiringDiagram.hom_ext
  · ext p
    exact TypedFinSet.sumCases (motive := fun _ ↦ _)
      (fun e ↦ TypedFinSet.emptyElim e) (fun e ↦ TypedFinSet.emptyElim e) p
  · ext p; exact TypedFinSet.emptyElim p

private lemma msQuot_unit_eq : MSQuot.unit.{w} = MSQuot.mk MeasurableSystem.unit.{w} := by
  have hlu := Functor.LaxMonoidal.left_unitality MSFunctor.{w} (Box.closed CSMeasCat.{w})
  rw [laxMonoidal_MSFunctor_ε, laxMonoidal_MSFunctor_μ, MSFunctor_map] at hlu
  have hunit : MSQuot.mk MeasurableSystem.unit.{w} =
      MSQuot.wire (λ_ (Box.closed CSMeasCat.{w})).hom
        (MSQuot.par MSQuot.unit.{w} (MSQuot.mk MeasurableSystem.unit.{w})) :=
    congrArg (fun f ↦ f (PUnit.unit, MSQuot.mk MeasurableSystem.unit.{w})) hlu
  rw [leftUnitor_eq_rightUnitor_closed] at hunit
  obtain ⟨G, hGq⟩ := MSQuot.exists_mk MSQuot.unit.{w}
  have hG := hunit
  rw [← hGq] at hG ⊢
  rw [MSQuot.par_mk, MSQuot.wire_mk] at hG
  exact (MSQuot.sound (MeasurableSystem.isoRightUnit G)).symm.trans hG.symm

/-- Countably-separated measurable spaces whose underlying carrier is countable. -/
abbrev CountableCSMeas : Type (w + 1) :=
  {A : CSMeasCat.{w} // Countable A.carrier}

/-- Every `CountableCSMeas`-box has countable output product space. -/
theorem countable_csMeasBoxOut_of_countable (X : Box CountableCSMeas.{w}) :
    Countable (csMeasBoxOut (X.map Subtype.val)) := by
  have : ∀ p : ((X.map Subtype.val).map csMeasCarrier).outp.ports,
      Countable (((X.map Subtype.val).map csMeasCarrier).outp.typeOf p) := fun p ↦
    (X.outp.typeOf p).2
  infer_instance

/-- Restriction of `MSFunctor` to countable-port `CSMeasCat` boxes. -/
abbrev MSCountableFunctor : Box CountableCSMeas.{w} ⥤ Type (w + 1) :=
  Box.mapFunctor Subtype.val ⋙ MSFunctor.{w}

/-- Restriction of `MatFunctor ENNReal` to countable-port `CSMeasCat` boxes. -/
noncomputable abbrev MatCountableFunctor : Box CountableCSMeas.{w} ⥤ Type (w + 1) :=
  Box.mapFunctor Subtype.val ⋙ Box.mapFunctor csMeasCarrier ⋙ MatFunctor.{0, w} ENNReal

/-- Natural transformation `ststMSCountable : MSCountableFunctor ⟶ MatCountableFunctor` sending
each measurable system on a countable-port box to its steady-state measure matrix
(Corollary 4.32, sharp countable-port form). -/
noncomputable def ststMSCountable :
    MSCountableFunctor.{w} ⟶ MatCountableFunctor.{w} where
  app _ := ↾fun q ↦ ULift.up q.steadyStatePortMatrix
  naturality X Y φ := by
    have : Countable (csMeasBoxOut (X.map Subtype.val)) :=
      countable_csMeasBoxOut_of_countable X
    ext q
    obtain ⟨F, rfl⟩ := MSQuot.exists_mk (X := X.map Subtype.val) q
    change ULift.up
        (MSQuot.wire (WiringDiagram.map Subtype.val φ) (MSQuot.mk F)).steadyStatePortMatrix =
      ULift.up ((MSQuot.mk F).steadyStatePortMatrix.wire
        (WiringDiagram.map csMeasCarrier (WiringDiagram.map Subtype.val φ)))
    rw [MSQuot.wire_mk, MSQuot.steadyStatePortMatrix_mk, MSQuot.steadyStatePortMatrix_mk]
    exact congrArg ULift.up
      (MeasurableSystem.steadyStatePortMatrix_wire_of_countable_fiber
        (WiringDiagram.map Subtype.val φ) F (fun _ ↦ inferInstance))

@[simp]
lemma ststMSCountable_app (X : Box CountableCSMeas.{w}) :
    ststMSCountable.{w}.app X = ↾fun q : MSQuot (X.map Subtype.val) ↦
      ULift.up q.steadyStatePortMatrix := by rfl

/-- Corollary 4.32 (sharp repaired form): on countable-port
`CSMeasCat` boxes, `ststMSCountable : MSCountableFunctor ⟶ MatCountableFunctor` is a monoidal
natural transformation. -/
instance instIsMonoidalStstMSCountable : NatTrans.IsMonoidal ststMSCountable.{w} where
  unit := by
    have : Countable (csMeasBoxOut (Box.closed CSMeasCat.{w})) := by
      have : ∀ p : ((Box.closed CSMeasCat.{w}).map csMeasCarrier).outp.ports,
          Countable (((Box.closed CSMeasCat.{w}).map csMeasCarrier).outp.typeOf p) :=
        fun e ↦ Empty.elim e
      infer_instance
    ext _
    change ULift.up (MSQuot.wire (Functor.LaxMonoidal.ε (Box.mapFunctor Subtype.val))
        MSQuot.unit.{w}).steadyStatePortMatrix =
      ULift.up ((PortMatrix.unit.{0, w}.wire
        (Functor.LaxMonoidal.ε (Box.mapFunctor csMeasCarrier))).wire
          (WiringDiagram.map csMeasCarrier
            (Functor.LaxMonoidal.ε (Box.mapFunctor Subtype.val))))
    rw [msQuot_unit_eq, MSQuot.wire_mk, MSQuot.steadyStatePortMatrix_mk]
    have hε : PortMatrix.unit.{0, w}.wire (Functor.LaxMonoidal.ε (Box.mapFunctor csMeasCarrier)) =
        MeasurableSystem.unit.{w}.steadyStatePortMatrix := by
      have heq : Functor.LaxMonoidal.ε (Box.mapFunctor csMeasCarrier.{w}) =
          (Box.mapClosedIso csMeasCarrier.{w}).hom := by
        apply WiringDiagram.hom_ext
        · ext e; exact Empty.elim e
        · ext e; exact Empty.elim e
      exact (congrArg (fun φ ↦ PortMatrix.unit.{0, w}.wire φ) heq).trans
        MeasurableSystem.steadyStatePortMatrix_unit_wire
    rw [hε]
    exact congrArg ULift.up
      (MeasurableSystem.steadyStatePortMatrix_wire_of_countable_fiber
        (Functor.LaxMonoidal.ε (Box.mapFunctor Subtype.val)) MeasurableSystem.unit
        (fun _ ↦ inferInstance))
  tensor X₁ X₂ := by
    have : Countable (csMeasBoxOut ((X₁.map Subtype.val).par (X₂.map Subtype.val))) := by
      have : Countable (csMeasBoxOut (X₁.map Subtype.val)) :=
        countable_csMeasBoxOut_of_countable X₁
      have : Countable (csMeasBoxOut (X₂.map Subtype.val)) :=
        countable_csMeasBoxOut_of_countable X₂
      exact (csMeasParOutEquiv (X₁.map Subtype.val) (X₂.map Subtype.val)).toEquiv.countable_iff.mpr
        inferInstance
    ext ⟨q₁, q₂⟩
    obtain ⟨F₁, rfl⟩ := MSQuot.exists_mk (X := X₁.map Subtype.val) q₁
    obtain ⟨F₂, rfl⟩ := MSQuot.exists_mk (X := X₂.map Subtype.val) q₂
    change ULift.up (MSQuot.wire (Box.mapParIso Subtype.val X₁ X₂).hom
        (MSQuot.par (MSQuot.mk F₁) (MSQuot.mk F₂))).steadyStatePortMatrix =
      ULift.up ((((MSQuot.mk F₁).steadyStatePortMatrix.par
          (MSQuot.mk F₂).steadyStatePortMatrix).wire
        (Box.mapParIso csMeasCarrier (X₁.map Subtype.val) (X₂.map Subtype.val)).hom).wire
        (WiringDiagram.map csMeasCarrier (Box.mapParIso Subtype.val X₁ X₂).hom))
    rw [MSQuot.par_mk, MSQuot.wire_mk, MSQuot.steadyStatePortMatrix_mk,
      MSQuot.steadyStatePortMatrix_mk, MSQuot.steadyStatePortMatrix_mk,
      MeasurableSystem.steadyStatePortMatrix_par_wire]
    exact congrArg ULift.up
      (MeasurableSystem.steadyStatePortMatrix_wire_of_countable_fiber
        (Box.mapParIso Subtype.val X₁ X₂).hom (F₁.par F₂) (fun _ ↦ inferInstance))

end Papers.arxiv_1512_00802
