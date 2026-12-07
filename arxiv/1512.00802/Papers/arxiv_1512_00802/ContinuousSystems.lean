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

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_1512_00802.DiscreteSystems

/-!
# Open Continuous Dynamical Systems, Symmetric Monoidal Functor, and Euler Approximation

Formalizes Section 2.4 and the Chapter 4 continuous-system results of David I. Spivak,
*The steady states of coupled dynamical systems compose according to matrix arithmetic*
(`arXiv:1512.00802v2`), proved under standard Lean axioms.

## Main declarations

- `EucObj`, `eucCarrier`, `EucHom`, `instCategoryEucObj`, `eucBoxIn`, `eucBoxOut`, `eucParInCLE`,
  `eucParOutCLE`, `eucSingleInCLE`, `eucSingleOutCLE`, `vinpEucCLM`, `voutpEucCLM`,
  `contDiff_vinp_euc`, `contDiff_voutp_euc`, `ParamVectorField`, `paramVectorFieldEquiv`
- `ContinuousSystem`, `ContinuousSystem.ofSingle`, `ContinuousSystem.steadyStateSet`,
  `ContinuousSystem.steadyStateCount`, `ContinuousSystem.steadyStateCount_le_one_of_injective`,
  `ContinuousSystem.steadyStateCount_ofSingle_id_le_one`, `ContinuousSystem.eulerApprox`,
  `ContinuousSystem.steadyStateSet_eulerApprox`, `ContinuousSystem.steadyStateCount_eulerApprox`
- `ContinuousSystem.unit`, `ContinuousSystem.par`, `ContinuousSystem.wire`,
  `ContinuousSystem.wire_id`, `ContinuousSystem.wire_comp`, `ContinuousSystem.wire_par`,
  `ContinuousSystem.Iso`, `ContinuousSystem.isoParAssoc`, `ContinuousSystem.isoLeftUnit`,
  `ContinuousSystem.isoRightUnit`, `ContinuousSystem.isoBraiding`
- `CSQuot`, `CSFunctor`, `instLaxMonoidalCSFunctor`, `instLaxBraidedCSFunctor`, `appxMap`,
  `appxNatTrans`, `instIsMonoidalAppxNatTrans`, `appxNatTrans_isMonoidal_and_preserves_steadyStates`

## Source correspondence

- Section 2.4, Eq. (6) (`DS--Invariant.tex:770-795`): `EucObj`, `eucCarrier`, `EucHom`,
  `instCategoryEucObj`, `ParamVectorField`, `paramVectorFieldEquiv`.
- Definition 2.17, Definition 4.4 (`796-806`, `1733-1739`): `ContinuousSystem`, `ofSingle`.
- Construction 2.19, Definition 4.25 (`852-859`, `2130-2135`): `ContinuousSystem.eulerApprox`.
- Definition 2.20, Remark 2.21 (`861-875`): `steadyStateSet`, `steadyStateCount`,
  `steadyStateCount_le_one_of_injective`, `steadyStateCount_ofSingle_id_le_one`.
- Definition 4.9, Definition 4.19, Theorem 4.20 (`1792-1811`, `1948-1965`):
  `ContinuousSystem.{unit,par,wire,wire_id,wire_comp,wire_par}`, `CSQuot`, `CSFunctor`,
  `instLaxMonoidalCSFunctor`, `instLaxBraidedCSFunctor`.
- Theorem 4.26 (`2139-2178`): `appxNatTrans`, `instIsMonoidalAppxNatTrans`,
  `appxNatTrans_isMonoidal_and_preserves_steadyStates`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped ContDiff

/-! ### 1. Category `Euc` and Normed Port Spaces (Section 2.4) -/

/-- An object of the category `Euc` of finite-dimensional Euclidean spaces `ℝⁿ` (`n ∈ ℕ`). -/
@[ext]
structure EucObj where
  /-- Dimension `n` of the Euclidean space `ℝⁿ`. -/
  dim : ℕ

/-- Underlying Euclidean space `ℝⁿ` of an object `E : EucObj`. -/
abbrev eucCarrier (E : EucObj) : Type := EuclideanSpace ℝ (Fin E.dim)

/-- A morphism in `Euc` is a smooth (`C^∞`) map between finite-dimensional Euclidean spaces. -/
@[ext]
structure EucHom (A B : EucObj) where
  /-- The underlying function `ℝᵐ → ℝⁿ`. -/
  toFun : eucCarrier A → eucCarrier B
  /-- Smoothness (`C^∞`) of `toFun`. -/
  smooth_toFun : ContDiff ℝ ∞ toFun

/-- Category structure on `EucObj` with smooth (`C^∞`) maps as morphisms (Section 2.4). -/
instance instCategoryEucObj : Category EucObj where
  Hom := EucHom
  id A := ⟨id, contDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.smooth_toFun.comp f.smooth_toFun⟩
  id_comp _ := by cases ‹_›; rfl
  comp_id _ := by cases ‹_›; rfl
  assoc _ _ _ := by rfl

/-- Evaluate a morphism `f : A ⟶ B` in `EucObj`. -/
def EucHom.apply {A B : EucObj} (f : A ⟶ B) (a : eucCarrier A) : eucCarrier B := f.toFun a

/-- Function coercion for morphisms in `EucObj`. -/
instance instCoeFunEucHom (A B : EucObj) :
    CoeFun (A ⟶ B) (fun _ ↦ eucCarrier A → eucCarrier B) where
  coe := EucHom.apply

namespace EucHom
@[simp] lemma id_apply (A : EucObj) (a : eucCarrier A) : (𝟙 A : A ⟶ A) a = a := by rfl
@[simp] lemma comp_apply {A B C : EucObj} (f : A ⟶ B) (g : B ⟶ C) (a : eucCarrier A) :
    (f ≫ g) a = g (f a) := by rfl
lemma contDiff_apply {A B : EucObj} (f : A ⟶ B) : ContDiff ℝ ∞ (fun a ↦ f a) := f.smooth_toFun
end EucHom

/-- Dependent-product input space `v_in(X)` of a `Euc`-box `X`. -/
abbrev eucBoxIn (X : Box EucObj) : Type := (X.map eucCarrier).inVal

/-- Dependent-product output space `v_out(X)` of a `Euc`-box `X`. -/
abbrev eucBoxOut (X : Box EucObj) : Type := (X.map eucCarrier).outVal

/-- Normed additive group structure on each port space of `P.map eucCarrier`. -/
noncomputable instance instNormedAddCommGroupEucPort (P : TypedFinSet EucObj)
    (p : (P.map eucCarrier).ports) : NormedAddCommGroup ((P.map eucCarrier).typeOf p) :=
  inferInstanceAs
    (NormedAddCommGroup (eucCarrier (P.typeOf ((TypedFinSet.mapPortEquiv eucCarrier P).symm p))))

/-- Real normed space structure on each port space of `P.map eucCarrier`. -/
noncomputable instance instNormedSpaceEucPort (P : TypedFinSet EucObj)
    (p : (P.map eucCarrier).ports) : NormedSpace ℝ ((P.map eucCarrier).typeOf p) :=
  inferInstanceAs
    (NormedSpace ℝ (eucCarrier (P.typeOf ((TypedFinSet.mapPortEquiv eucCarrier P).symm p))))

/-- Finite-dimensionality on each port space of `P.map eucCarrier`. -/
instance instFiniteDimensionalEucPort (P : TypedFinSet EucObj)
    (p : (P.map eucCarrier).ports) : FiniteDimensional ℝ ((P.map eucCarrier).typeOf p) :=
  inferInstanceAs
    (FiniteDimensional ℝ (eucCarrier (P.typeOf ((TypedFinSet.mapPortEquiv eucCarrier P).symm p))))

/-- Finite-dimensionality of `TypeProd (P.map eucCarrier)`. -/
instance instFiniteDimensionalTypeProdEuc (P : TypedFinSet EucObj) :
    FiniteDimensional ℝ (TypeProd (P.map eucCarrier)) :=
  Module.Finite.pi

section EucBoxLinearEquivs
open TypedFinSet (inlPort inrPort mapPortEquiv sumCases emptyElim)
open WiringDiagram (inHom outHom)

private def eucTypeProdSumLinearEquiv (P Q : TypedFinSet EucObj) :
    TypeProd ((P.sum Q).map eucCarrier) ≃ₗ[ℝ]
      TypeProd (P.map eucCarrier) × TypeProd (Q.map eucCarrier) where
  toFun x := (fun p ↦ x (inlPort p), fun q ↦ x (inrPort q))
  invFun p := sumCases p.1 p.2
  left_inv _ := funext <| sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear equivalence `eucBoxIn (X₁ ⊞ X₂) ≃L[ℝ] eucBoxIn X₁ × eucBoxIn X₂`. -/
noncomputable def eucParInCLE (X₁ X₂ : Box EucObj) :
    eucBoxIn (X₁.par X₂) ≃L[ℝ] eucBoxIn X₁ × eucBoxIn X₂ :=
  (eucTypeProdSumLinearEquiv X₁.inp X₂.inp).toContinuousLinearEquiv

/-- Continuous linear equivalence `eucBoxOut (X₁ ⊞ X₂) ≃L[ℝ] eucBoxOut X₁ × eucBoxOut X₂`. -/
noncomputable def eucParOutCLE (X₁ X₂ : Box EucObj) :
    eucBoxOut (X₁.par X₂) ≃L[ℝ] eucBoxOut X₁ × eucBoxOut X₂ :=
  (eucTypeProdSumLinearEquiv X₁.outp X₂.outp).toContinuousLinearEquiv

@[simp] lemma eucParInCLE_apply_fst (X₁ X₂ : Box EucObj) (x : eucBoxIn (X₁.par X₂)) :
    (eucParInCLE X₁ X₂ x).1 = fun p ↦ x (inlPort p) := by rfl
@[simp] lemma eucParInCLE_apply_snd (X₁ X₂ : Box EucObj) (x : eucBoxIn (X₁.par X₂)) :
    (eucParInCLE X₁ X₂ x).2 = fun q ↦ x (inrPort q) := by rfl
@[simp] lemma eucParInCLE_symm_inlPort (X₁ X₂ : Box EucObj) (x₁ : eucBoxIn X₁) (x₂ : eucBoxIn X₂)
    (p : X₁.inp.ports) : (eucParInCLE X₁ X₂).symm (x₁, x₂)
      (mapPortEquiv eucCarrier (X₁.inp.sum X₂.inp) (inlPort p)) =
      x₁ (mapPortEquiv eucCarrier X₁.inp p) := by rfl
@[simp] lemma eucParInCLE_symm_inrPort (X₁ X₂ : Box EucObj) (x₁ : eucBoxIn X₁) (x₂ : eucBoxIn X₂)
    (q : X₂.inp.ports) : (eucParInCLE X₁ X₂).symm (x₁, x₂)
      (mapPortEquiv eucCarrier (X₁.inp.sum X₂.inp) (inrPort q)) =
      x₂ (mapPortEquiv eucCarrier X₂.inp q) := by rfl
@[simp] lemma eucParOutCLE_apply_fst (X₁ X₂ : Box EucObj) (x : eucBoxOut (X₁.par X₂)) :
    (eucParOutCLE X₁ X₂ x).1 = fun p ↦ x (inlPort p) := by rfl
@[simp] lemma eucParOutCLE_apply_snd (X₁ X₂ : Box EucObj) (x : eucBoxOut (X₁.par X₂)) :
    (eucParOutCLE X₁ X₂ x).2 = fun q ↦ x (inrPort q) := by rfl
@[simp] lemma eucParOutCLE_symm_inlPort (X₁ X₂ : Box EucObj)
    (x₁ : eucBoxOut X₁) (x₂ : eucBoxOut X₂) (p : X₁.outp.ports) :
    (eucParOutCLE X₁ X₂).symm (x₁, x₂)
      (mapPortEquiv eucCarrier (X₁.outp.sum X₂.outp) (inlPort p)) =
      x₁ (mapPortEquiv eucCarrier X₁.outp p) := by rfl
@[simp] lemma eucParOutCLE_symm_inrPort (X₁ X₂ : Box EucObj)
    (x₁ : eucBoxOut X₁) (x₂ : eucBoxOut X₂) (q : X₂.outp.ports) :
    (eucParOutCLE X₁ X₂).symm (x₁, x₂)
      (mapPortEquiv eucCarrier (X₁.outp.sum X₂.outp) (inrPort q)) =
      x₂ (mapPortEquiv eucCarrier X₂.outp q) := by rfl

private def eucSingleLinearEquiv (A : EucObj) :
    TypeProd ((TypedFinSet.ofSingle A).map eucCarrier) ≃ₗ[ℝ] eucCarrier A where
  toFun x := x (mapPortEquiv eucCarrier (TypedFinSet.ofSingle A) (TypedFinSet.singlePort A))
  invFun a _ := a
  left_inv x := funext fun p ↦ by
    obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier (TypedFinSet.ofSingle A)).surjective p
    rw [TypedFinSet.eq_singlePort A p]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear equivalence `eucBoxIn (Box.ofSingle A B) ≃L[ℝ] eucCarrier A`. -/
noncomputable def eucSingleInCLE (A B : EucObj) :
    eucBoxIn (Box.ofSingle A B) ≃L[ℝ] eucCarrier A :=
  (eucSingleLinearEquiv A).toContinuousLinearEquiv

/-- Continuous linear equivalence `eucBoxOut (Box.ofSingle A B) ≃L[ℝ] eucCarrier B`. -/
noncomputable def eucSingleOutCLE (A B : EucObj) :
    eucBoxOut (Box.ofSingle A B) ≃L[ℝ] eucCarrier B :=
  (eucSingleLinearEquiv B).toContinuousLinearEquiv

@[simp] lemma eucSingleInCLE_apply (A B : EucObj) (x : eucBoxIn (Box.ofSingle A B)) :
    eucSingleInCLE A B x = x (TypedFinSet.singlePort A) := by rfl
@[simp] lemma eucSingleOutCLE_apply (A B : EucObj) (x : eucBoxOut (Box.ofSingle A B)) :
    eucSingleOutCLE A B x = x (TypedFinSet.singlePort B) := by rfl

private lemma eucPort_cases {C : Type*} {P Q : TypedFinSet C} (x : (P.sum Q).ports) :
    (∃ p, x = inlPort p) ∨ (∃ q, x = inrPort q) :=
  sumCases (motive := fun x ↦ (∃ p, x = inlPort p) ∨ (∃ q, x = inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

private lemma cast_euc_add {A B : EucObj} (h : A = B) (x y : eucCarrier A) :
    cast (congrArg eucCarrier h) (x + y) =
      cast (congrArg eucCarrier h) x + cast (congrArg eucCarrier h) y := by subst h; rfl

private lemma cast_euc_smul {A B : EucObj} (h : A = B) (c : ℝ) (x : eucCarrier A) :
    cast (congrArg eucCarrier h) (c • x) = c • cast (congrArg eucCarrier h) x := by subst h; rfl

private lemma vinp_euc_apply_inlPort {X Y : Box EucObj} (φ : X ⟶ Y) (y : eucBoxIn Y)
    (x : eucBoxOut X) (p : X.inp.ports) {q : Y.inp.ports} (hq : inHom φ p = inlPort q)
    (ht : Y.inp.typeOf q = X.inp.typeOf p) :
    vinp (φ.map eucCarrier) (y, x) (mapPortEquiv eucCarrier X.inp p) =
      cast (congrArg eucCarrier ht) (y (mapPortEquiv eucCarrier Y.inp q)) := by
  have hm : inHom (φ.map eucCarrier) (mapPortEquiv eucCarrier X.inp p) =
      inlPort (mapPortEquiv eucCarrier Y.inp q) := by simp [hq]
  exact vinp_apply_inlPort (φ.map eucCarrier) y x _ hm (congrArg eucCarrier ht)

private lemma vinp_euc_apply_inrPort {X Y : Box EucObj} (φ : X ⟶ Y) (y : eucBoxIn Y)
    (x : eucBoxOut X) (p : X.inp.ports) {q : X.outp.ports} (hq : inHom φ p = inrPort q)
    (ht : X.outp.typeOf q = X.inp.typeOf p) :
    vinp (φ.map eucCarrier) (y, x) (mapPortEquiv eucCarrier X.inp p) =
      cast (congrArg eucCarrier ht) (x (mapPortEquiv eucCarrier X.outp q)) := by
  have hm : inHom (φ.map eucCarrier) (mapPortEquiv eucCarrier X.inp p) =
      inrPort (mapPortEquiv eucCarrier X.outp q) := by simp [hq]
  exact vinp_apply_inrPort (φ.map eucCarrier) y x _ hm (congrArg eucCarrier ht)

private lemma voutp_euc_apply_of_eq {X Y : Box EucObj} (φ : X ⟶ Y) (x : eucBoxOut X)
    (p : Y.outp.ports) {q : X.outp.ports} (hq : outHom φ p = q)
    (ht : X.outp.typeOf q = Y.outp.typeOf p) :
    voutp (φ.map eucCarrier) x (mapPortEquiv eucCarrier Y.outp p) =
      cast (congrArg eucCarrier ht) (x (mapPortEquiv eucCarrier X.outp q)) := by
  have hm : outHom (φ.map eucCarrier) (mapPortEquiv eucCarrier Y.outp p) =
      mapPortEquiv eucCarrier X.outp q := by simp [hq]
  exact voutp_apply_of_eq (φ.map eucCarrier) x _ hm (congrArg eucCarrier ht)

private def voutpEucLinearMap {X Y : Box EucObj} (φ : X ⟶ Y) : eucBoxOut X →ₗ[ℝ] eucBoxOut Y where
  toFun := voutp (φ.map eucCarrier)
  map_add' x₁ x₂ := by
    funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier Y.outp).surjective p
    have ht := (outHom φ).type_eq_apply p
    rw [Pi.add_apply, voutp_euc_apply_of_eq φ (x₁ + x₂) p rfl ht,
      voutp_euc_apply_of_eq φ x₁ p rfl ht, voutp_euc_apply_of_eq φ x₂ p rfl ht]
    exact cast_euc_add ht (x₁ _) (x₂ _)
  map_smul' c x := by
    funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier Y.outp).surjective p
    have ht := (outHom φ).type_eq_apply p
    rw [RingHom.id_apply, Pi.smul_apply, voutp_euc_apply_of_eq φ (c • x) p rfl ht,
      voutp_euc_apply_of_eq φ x p rfl ht]
    exact cast_euc_smul ht c (x _)

private def vinpEucLinearMap {X Y : Box EucObj} (φ : X ⟶ Y) :
    eucBoxIn Y × eucBoxOut X →ₗ[ℝ] eucBoxIn X where
  toFun := vinp (φ.map eucCarrier)
  map_add' := by
    rintro ⟨y₁, x₁⟩ ⟨y₂, x₂⟩; funext p
    obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X.inp).surjective p
    rcases eucPort_cases (inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y.inp.typeOf q = X.inp.typeOf p := by simpa [hq] using (inHom φ).type_eq_apply p
      rw [Prod.mk_add_mk, Pi.add_apply, vinp_euc_apply_inlPort φ (y₁ + y₂) (x₁ + x₂) p hq ht,
        vinp_euc_apply_inlPort φ y₁ x₁ p hq ht, vinp_euc_apply_inlPort φ y₂ x₂ p hq ht]
      exact cast_euc_add ht (y₁ _) (y₂ _)
    · have ht : X.outp.typeOf q = X.inp.typeOf p := by simpa [hq] using (inHom φ).type_eq_apply p
      rw [Prod.mk_add_mk, Pi.add_apply, vinp_euc_apply_inrPort φ (y₁ + y₂) (x₁ + x₂) p hq ht,
        vinp_euc_apply_inrPort φ y₁ x₁ p hq ht, vinp_euc_apply_inrPort φ y₂ x₂ p hq ht]
      exact cast_euc_add ht (x₁ _) (x₂ _)
  map_smul' := by
    rintro c ⟨y, x⟩; funext p
    obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X.inp).surjective p
    rcases eucPort_cases (inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y.inp.typeOf q = X.inp.typeOf p := by simpa [hq] using (inHom φ).type_eq_apply p
      rw [Prod.smul_mk, RingHom.id_apply, Pi.smul_apply,
        vinp_euc_apply_inlPort φ (c • y) (c • x) p hq ht, vinp_euc_apply_inlPort φ y x p hq ht]
      exact cast_euc_smul ht c (y _)
    · have ht : X.outp.typeOf q = X.inp.typeOf p := by simpa [hq] using (inHom φ).type_eq_apply p
      rw [Prod.smul_mk, RingHom.id_apply, Pi.smul_apply,
        vinp_euc_apply_inrPort φ (c • y) (c • x) p hq ht, vinp_euc_apply_inrPort φ y x p hq ht]
      exact cast_euc_smul ht c (x _)

/-- Continuous linear map realizing `voutp (φ.map eucCarrier) : eucBoxOut X →L[ℝ] eucBoxOut Y`. -/
noncomputable def voutpEucCLM {X Y : Box EucObj} (φ : X ⟶ Y) :
    eucBoxOut X →L[ℝ] eucBoxOut Y := (voutpEucLinearMap φ).toContinuousLinearMap

/-- Continuous linear map realizing `vinp (φ.map eucCarrier) :
eucBoxIn Y × eucBoxOut X →L[ℝ] eucBoxIn X`. -/
noncomputable def vinpEucCLM {X Y : Box EucObj} (φ : X ⟶ Y) :
    eucBoxIn Y × eucBoxOut X →L[ℝ] eucBoxIn X := (vinpEucLinearMap φ).toContinuousLinearMap

@[simp] lemma voutpEucCLM_apply {X Y : Box EucObj} (φ : X ⟶ Y) (x : eucBoxOut X) :
    voutpEucCLM φ x = voutp (φ.map eucCarrier) x := by rfl
@[simp] lemma vinpEucCLM_apply {X Y : Box EucObj} (φ : X ⟶ Y) (p : eucBoxIn Y × eucBoxOut X) :
    vinpEucCLM φ p = vinp (φ.map eucCarrier) p := by rfl

/-- Smoothness (`C^∞`) of `voutp (φ.map eucCarrier)` for any `Euc`-wiring diagram. -/
theorem contDiff_voutp_euc {X Y : Box EucObj} (φ : X ⟶ Y) :
    ContDiff ℝ ∞ (voutp (φ.map eucCarrier)) := (voutpEucCLM φ).contDiff

/-- Smoothness (`C^∞`) of `vinp (φ.map eucCarrier)` for any `Euc`-wiring diagram. -/
theorem contDiff_vinp_euc {X Y : Box EucObj} (φ : X ⟶ Y) :
    ContDiff ℝ ∞ (vinp (φ.map eucCarrier)) := (vinpEucCLM φ).contDiff

private lemma vinp_euc_par {X₁ Y₁ X₂ Y₂ : Box EucObj} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (y₁ : eucBoxIn Y₁) (y₂ : eucBoxIn Y₂) (x₁ : eucBoxOut X₁) (x₂ : eucBoxOut X₂) :
    eucParInCLE X₁ X₂ (vinp ((WiringDiagram.par φ₁ φ₂).map eucCarrier)
      ((eucParInCLE Y₁ Y₂).symm (y₁, y₂), (eucParOutCLE X₁ X₂).symm (x₁, x₂))) =
      (vinp (φ₁.map eucCarrier) (y₁, x₁), vinp (φ₂.map eucCarrier) (y₂, x₂)) := by
  ext p
  · obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X₁.inp).surjective p
    change vinp ((WiringDiagram.par φ₁ φ₂).map eucCarrier) _
      (mapPortEquiv eucCarrier (X₁.inp.sum X₂.inp) (inlPort p)) =
      vinp (φ₁.map eucCarrier) (y₁, x₁) (mapPortEquiv eucCarrier X₁.inp p)
    rcases eucPort_cases (inHom φ₁ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y₁.inp.typeOf q = X₁.inp.typeOf p := by simpa [hq] using (inHom φ₁).type_eq_apply p
      rw [vinp_euc_apply_inlPort (WiringDiagram.par φ₁ φ₂) _ _ (inlPort p) (q := inlPort q)
        (by simp [hq]) ht, eucParInCLE_symm_inlPort, vinp_euc_apply_inlPort φ₁ y₁ x₁ p hq ht]; rfl
    · have ht : X₁.outp.typeOf q = X₁.inp.typeOf p := by simpa [hq] using (inHom φ₁).type_eq_apply p
      rw [vinp_euc_apply_inrPort (WiringDiagram.par φ₁ φ₂) _ _ (inlPort p) (q := inlPort q)
        (by simp [hq]) ht, eucParOutCLE_symm_inlPort, vinp_euc_apply_inrPort φ₁ y₁ x₁ p hq ht]; rfl
  · obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X₂.inp).surjective p
    change vinp ((WiringDiagram.par φ₁ φ₂).map eucCarrier) _
      (mapPortEquiv eucCarrier (X₁.inp.sum X₂.inp) (inrPort p)) =
      vinp (φ₂.map eucCarrier) (y₂, x₂) (mapPortEquiv eucCarrier X₂.inp p)
    rcases eucPort_cases (inHom φ₂ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y₂.inp.typeOf q = X₂.inp.typeOf p := by simpa [hq] using (inHom φ₂).type_eq_apply p
      rw [vinp_euc_apply_inlPort (WiringDiagram.par φ₁ φ₂) _ _ (inrPort p) (q := inrPort q)
        (by simp [hq]) ht, eucParInCLE_symm_inrPort, vinp_euc_apply_inlPort φ₂ y₂ x₂ p hq ht]; rfl
    · have ht : X₂.outp.typeOf q = X₂.inp.typeOf p := by simpa [hq] using (inHom φ₂).type_eq_apply p
      rw [vinp_euc_apply_inrPort (WiringDiagram.par φ₁ φ₂) _ _ (inrPort p) (q := inrPort q)
        (by simp [hq]) ht, eucParOutCLE_symm_inrPort, vinp_euc_apply_inrPort φ₂ y₂ x₂ p hq ht]; rfl

private lemma voutp_euc_par {X₁ Y₁ X₂ Y₂ : Box EucObj} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (x₁ : eucBoxOut X₁) (x₂ : eucBoxOut X₂) :
    eucParOutCLE Y₁ Y₂ (voutp ((WiringDiagram.par φ₁ φ₂).map eucCarrier)
      ((eucParOutCLE X₁ X₂).symm (x₁, x₂))) =
      (voutp (φ₁.map eucCarrier) x₁, voutp (φ₂.map eucCarrier) x₂) := by
  ext q
  · obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier Y₁.outp).surjective q
    change voutp ((WiringDiagram.par φ₁ φ₂).map eucCarrier) _
      (mapPortEquiv eucCarrier (Y₁.outp.sum Y₂.outp) (inlPort q)) =
      voutp (φ₁.map eucCarrier) x₁ (mapPortEquiv eucCarrier Y₁.outp q)
    rw [voutp_euc_apply_of_eq (WiringDiagram.par φ₁ φ₂) _ (inlPort q) (q := inlPort (outHom φ₁ q))
        (by simp) ((outHom φ₁).type_eq_apply q), eucParOutCLE_symm_inlPort,
      voutp_euc_apply_of_eq φ₁ x₁ q rfl ((outHom φ₁).type_eq_apply q)]; rfl
  · obtain ⟨q, rfl⟩ := (mapPortEquiv eucCarrier Y₂.outp).surjective q
    change voutp ((WiringDiagram.par φ₁ φ₂).map eucCarrier) _
      (mapPortEquiv eucCarrier (Y₁.outp.sum Y₂.outp) (inrPort q)) =
      voutp (φ₂.map eucCarrier) x₂ (mapPortEquiv eucCarrier Y₂.outp q)
    rw [voutp_euc_apply_of_eq (WiringDiagram.par φ₁ φ₂) _ (inrPort q) (q := inrPort (outHom φ₂ q))
        (by simp) ((outHom φ₂).type_eq_apply q), eucParOutCLE_symm_inrPort,
      voutp_euc_apply_of_eq φ₂ x₂ q rfl ((outHom φ₂).type_eq_apply q)]; rfl

private lemma vinp_euc_associator_hom {X Y Z : Box EucObj} (x : eucBoxIn X) (y : eucBoxIn Y)
    (z : eucBoxIn Z) (w : eucBoxOut ((X ⊗ Y) ⊗ Z)) :
    vinp ((α_ X Y Z).hom.map eucCarrier)
      ((eucParInCLE X (Y ⊗ Z)).symm (x, (eucParInCLE Y Z).symm (y, z)), w) =
      (eucParInCLE (X ⊗ Y) Z).symm ((eucParInCLE X Y).symm (x, y), z) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier ((X ⊗ Y) ⊗ Z).inp).surjective p
  rcases eucPort_cases p with ⟨xy, rfl⟩ | ⟨p, rfl⟩
  · rcases eucPort_cases xy with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [vinp_euc_apply_inlPort (α_ X Y Z).hom _ w _ (q := inlPort p) (by simp) rfl]; rfl
    · rw [vinp_euc_apply_inlPort (α_ X Y Z).hom _ w _ (q := inrPort (inlPort p)) (by simp) rfl]; rfl
  · rw [vinp_euc_apply_inlPort (α_ X Y Z).hom _ w _ (q := inrPort (inrPort p)) (by simp) rfl]; rfl

private lemma voutp_euc_associator_hom {X Y Z : Box EucObj}
    (x : eucBoxOut X) (y : eucBoxOut Y) (z : eucBoxOut Z) :
    voutp ((α_ X Y Z).hom.map eucCarrier)
      ((eucParOutCLE (X ⊗ Y) Z).symm ((eucParOutCLE X Y).symm (x, y), z)) =
      (eucParOutCLE X (Y ⊗ Z)).symm (x, (eucParOutCLE Y Z).symm (y, z)) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier (X ⊗ (Y ⊗ Z)).outp).surjective p
  rcases eucPort_cases p with ⟨p, rfl⟩ | ⟨yz, rfl⟩
  · rw [voutp_euc_apply_of_eq (α_ X Y Z).hom _ _ (q := inlPort (inlPort p)) (by simp) rfl]; rfl
  · rcases eucPort_cases yz with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [voutp_euc_apply_of_eq (α_ X Y Z).hom _ _ (q := inlPort (inrPort p)) (by simp) rfl]; rfl
    · rw [voutp_euc_apply_of_eq (α_ X Y Z).hom _ _ (q := inrPort p) (by simp) rfl]; rfl

private lemma vinp_euc_leftUnitor_hom {X : Box EucObj} (x : eucBoxIn X)
    (w : eucBoxOut (𝟙_ (Box EucObj) ⊗ X)) :
    vinp ((λ_ X).hom.map eucCarrier) (x, w) = (eucParInCLE (Box.closed EucObj) X).symm (0, x) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier (𝟙_ _ ⊗ X).inp).surjective p
  rcases eucPort_cases p with ⟨e, rfl⟩ | ⟨p, rfl⟩
  · exact emptyElim e
  · rw [vinp_euc_apply_inlPort (λ_ X).hom x w _ (q := p) (by simp) rfl]; rfl

private lemma voutp_euc_leftUnitor_hom {X : Box EucObj} (u : eucBoxOut (Box.closed EucObj))
    (x : eucBoxOut X) :
    voutp ((λ_ X).hom.map eucCarrier) ((eucParOutCLE (Box.closed EucObj) X).symm (u, x)) = x := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X.outp).surjective p
  rw [voutp_euc_apply_of_eq (λ_ X).hom _ p (q := inrPort p) (by simp) rfl]; rfl

private lemma vinp_euc_rightUnitor_hom {X : Box EucObj} (x : eucBoxIn X)
    (w : eucBoxOut (X ⊗ 𝟙_ (Box EucObj))) :
    vinp ((ρ_ X).hom.map eucCarrier) (x, w) = (eucParInCLE X (Box.closed EucObj)).symm (x, 0) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier (X ⊗ 𝟙_ _).inp).surjective p
  rcases eucPort_cases p with ⟨p, rfl⟩ | ⟨e, rfl⟩
  · rw [vinp_euc_apply_inlPort (ρ_ X).hom x w _ (q := p) (by simp) rfl]; rfl
  · exact emptyElim e

private lemma voutp_euc_rightUnitor_hom {X : Box EucObj} (x : eucBoxOut X)
    (u : eucBoxOut (Box.closed EucObj)) :
    voutp ((ρ_ X).hom.map eucCarrier) ((eucParOutCLE X (Box.closed EucObj)).symm (x, u)) = x := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier X.outp).surjective p
  rw [voutp_euc_apply_of_eq (ρ_ X).hom _ p (q := inlPort p) (by simp) rfl]; rfl

private lemma vinp_euc_braiding_hom {X Y : Box EucObj} (x : eucBoxIn X) (y : eucBoxIn Y)
    (w : eucBoxOut (X ⊗ Y)) :
    vinp ((β_ X Y).hom.map eucCarrier) ((eucParInCLE Y X).symm (y, x), w) =
      (eucParInCLE X Y).symm (x, y) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier (X ⊗ Y).inp).surjective p
  rcases eucPort_cases p with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [vinp_euc_apply_inlPort (β_ X Y).hom _ w _ (q := inrPort p) (by simp) rfl]; rfl
  · rw [vinp_euc_apply_inlPort (β_ X Y).hom _ w _ (q := inlPort p) (by simp) rfl]; rfl

private lemma voutp_euc_braiding_hom {X Y : Box EucObj} (x : eucBoxOut X) (y : eucBoxOut Y) :
    voutp ((β_ X Y).hom.map eucCarrier) ((eucParOutCLE X Y).symm (x, y)) =
      (eucParOutCLE Y X).symm (y, x) := by
  funext p; obtain ⟨p, rfl⟩ := (mapPortEquiv eucCarrier (Y ⊗ X).outp).surjective p
  rcases eucPort_cases p with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [voutp_euc_apply_of_eq (β_ X Y).hom _ _ (q := inrPort p) (by simp) rfl]; rfl
  · rw [voutp_euc_apply_of_eq (β_ X Y).hom _ _ (q := inlPort p) (by simp) rfl]; rfl

end EucBoxLinearEquivs

/-! ### 2. Tangent-Bundle Slice Equivalence and Continuous Systems (Eq. (6)) -/

/-- An `A`-parameterized vector field on `S` (Eq. (6)): a smooth (`C^∞`)
map `f : A × S → TS ≅ S × S` satisfying the slice condition `π_S ∘ f = pr_S`. -/
@[ext]
structure ParamVectorField (A S : EucObj) where
  /-- The underlying smooth map into `TS ≅ S × S`. -/
  toFun : eucCarrier A × eucCarrier S → eucCarrier S × eucCarrier S
  /-- Smoothness (`C^∞`) of `toFun`. -/
  smooth_toFun : ContDiff ℝ ∞ toFun
  /-- Slice condition `π_S ∘ f = pr_S`. -/
  fst_comp_eq_snd : Prod.fst ∘ toFun = Prod.snd

/-- Canonical equivalence (Eqs. (6)–(7)) between
`A`-parameterized vector fields `f : A × S → TS` over `S` and smooth maps `A × S → S`. -/
def paramVectorFieldEquiv (A S : EucObj) :
    ParamVectorField A S ≃
      { g : eucCarrier A × eucCarrier S → eucCarrier S // ContDiff ℝ ∞ g } where
  toFun f := ⟨Prod.snd ∘ f.toFun, contDiff_snd.comp f.smooth_toFun⟩
  invFun g := ⟨fun p ↦ (p.2, g.1 p), contDiff_snd.prodMk g.2, rfl⟩
  left_inv f :=
    ParamVectorField.ext <| funext fun p ↦ Prod.ext (congrFun f.fst_comp_eq_snd p).symm rfl
  right_inv _ := rfl

@[simp] lemma paramVectorFieldEquiv_apply (A S : EucObj) (f : ParamVectorField A S)
    (p : eucCarrier A × eucCarrier S) : (paramVectorFieldEquiv A S f).1 p = (f.toFun p).2 := by rfl
@[simp] lemma paramVectorFieldEquiv_symm_apply (A S : EucObj)
    (g : { g : eucCarrier A × eucCarrier S → eucCarrier S // ContDiff ℝ ∞ g })
    (p : eucCarrier A × eucCarrier S) :
    ((paramVectorFieldEquiv A S).symm g).toFun p = (p.2, g.1 p) := by rfl

/-- An open continuous dynamical system `(S, readout, dynamics)` inhabiting a `Euc`-box `X`
(Definitions 2.17, 4.4). Under `paramVectorFieldEquiv`,
`dynamics : v_in(X) × S → S` corresponds canonically to a `v_in(X)`-parameterized vector field
`v_in(X) × S → TS`. -/
structure ContinuousSystem (X : Box EucObj) where
  /-- The Euclidean state space `S ∈ Euc`. -/
  State : EucObj
  /-- The readout map `rdt : S → v_out(X)`. -/
  readout : eucCarrier State → eucBoxOut X
  /-- Smoothness (`C^∞`) of the readout map. -/
  smooth_readout : ContDiff ℝ ∞ readout
  /-- The dynamics `dyn : v_in(X) × S → S`. -/
  dynamics : eucBoxIn X × eucCarrier State → eucCarrier State
  /-- Smoothness (`C^∞`) of the dynamics. -/
  smooth_dynamics : ContDiff ℝ ∞ dynamics

namespace ContinuousSystem

private lemma mk_eq_mk {X : Box EucObj} {S : EucObj}
    {r₁ r₂ : eucCarrier S → eucBoxOut X} {hr₁ : ContDiff ℝ ∞ r₁} {hr₂ : ContDiff ℝ ∞ r₂}
    {d₁ d₂ : eucBoxIn X × eucCarrier S → eucCarrier S}
    {hd₁ : ContDiff ℝ ∞ d₁} {hd₂ : ContDiff ℝ ∞ d₂}
    (hr : r₁ = r₂) (hd : d₁ = d₂) :
    ContinuousSystem.mk S r₁ hr₁ d₁ hd₁ = ContinuousSystem.mk S r₂ hr₂ d₂ hd₂ := by
  subst hr; subst hd; rfl

/-- Construct a continuous system on `Box.ofSingle A B` (Definition 2.17). -/
@[expose] noncomputable def ofSingle {A B : EucObj} (S : EucObj)
    (rdt : eucCarrier S → eucCarrier B) (hrdt : ContDiff ℝ ∞ rdt)
    (dyn : eucCarrier A × eucCarrier S → eucCarrier S) (hdyn : ContDiff ℝ ∞ dyn) :
    ContinuousSystem (Box.ofSingle A B) where
  State := S
  readout s := (eucSingleOutCLE A B).symm (rdt s)
  smooth_readout := (eucSingleOutCLE A B).symm.contDiff.comp hrdt
  dynamics p := dyn (eucSingleInCLE A B p.1, p.2)
  smooth_dynamics :=
    hdyn.comp (((eucSingleInCLE A B).contDiff.comp contDiff_fst).prodMk contDiff_snd)

@[simp] lemma ofSingle_readout {A B : EucObj} (S : EucObj)
    (rdt : eucCarrier S → eucCarrier B) (hrdt : ContDiff ℝ ∞ rdt)
    (dyn : eucCarrier A × eucCarrier S → eucCarrier S) (hdyn : ContDiff ℝ ∞ dyn)
    (s : eucCarrier S) :
    (ofSingle S rdt hrdt dyn hdyn).readout s = (eucSingleOutCLE A B).symm (rdt s) := by rfl
@[simp] lemma ofSingle_dynamics {A B : EucObj} (S : EucObj)
    (rdt : eucCarrier S → eucCarrier B) (hrdt : ContDiff ℝ ∞ rdt)
    (dyn : eucCarrier A × eucCarrier S → eucCarrier S) (hdyn : ContDiff ℝ ∞ dyn)
    (p : eucBoxIn (Box.ofSingle A B) × eucCarrier S) :
    (ofSingle S rdt hrdt dyn hdyn).dynamics p = dyn (eucSingleInCLE A B p.1, p.2) := by rfl

/-! ### 3. Steady States, Bifurcation Remark, and Euler `ε`-Approximation -/

/-- The set of `(a, b)`-steady states (equilibria) of `F`
(Definition 2.20). -/
def steadyStateSet {X : Box EucObj} (F : ContinuousSystem X)
    (a : eucBoxIn X) (b : eucBoxOut X) : Set (eucCarrier F.State) :=
  {s | F.readout s = b ∧ F.dynamics (a, s) = 0}

/-- The number of `(a, b)`-steady states of `F`, valued in `ℕ∞`
(Definition 2.20). -/
noncomputable def steadyStateCount {X : Box EucObj} (F : ContinuousSystem X)
    (a : eucBoxIn X) (b : eucBoxOut X) : ℕ∞ := (F.steadyStateSet a b).encard

@[simp] lemma mem_steadyStateSet {X : Box EucObj} (F : ContinuousSystem X)
    (a : eucBoxIn X) (b : eucBoxOut X) (s : eucCarrier F.State) :
    s ∈ F.steadyStateSet a b ↔ F.readout s = b ∧ F.dynamics (a, s) = 0 := by rfl

lemma steadyStateCount_eq_encard {X : Box EucObj} (F : ContinuousSystem X)
    (a : eucBoxIn X) (b : eucBoxOut X) :
    F.steadyStateCount a b = (F.steadyStateSet a b).encard := by rfl

/-- Remark 2.21: if `F.readout` is injective, there is at most one
`(a, b)`-steady state for every `(a, b)`. -/
theorem steadyStateSet_subsingleton_of_injective {X : Box EucObj} (F : ContinuousSystem X)
    (hinj : Function.Injective F.readout) (a : eucBoxIn X) (b : eucBoxOut X) :
    (F.steadyStateSet a b).Subsingleton :=
  fun (_ : eucCarrier F.State) hs₁ (_ : eucCarrier F.State) hs₂ ↦ hinj (hs₁.1.trans hs₂.1.symm)

/-- Remark 2.21: if `F.readout` is injective,
`F.steadyStateCount a b ≤ 1`. -/
theorem steadyStateCount_le_one_of_injective {X : Box EucObj} (F : ContinuousSystem X)
    (hinj : Function.Injective F.readout) (a : eucBoxIn X) (b : eucBoxOut X) :
    F.steadyStateCount a b ≤ 1 :=
  Set.encard_le_one_iff_subsingleton.mpr (F.steadyStateSet_subsingleton_of_injective hinj a b)

/-- Remark 2.21: when `B = S` and the readout is `id`,
`steadyStateCount ≤ 1`. -/
theorem steadyStateCount_ofSingle_id_le_one {A S : EucObj}
    (dyn : eucCarrier A × eucCarrier S → eucCarrier S) (hdyn : ContDiff ℝ ∞ dyn)
    (a : eucBoxIn (Box.ofSingle A S)) (b : eucBoxOut (Box.ofSingle A S)) :
    (ofSingle S id contDiff_id dyn hdyn).steadyStateCount a b ≤ 1 :=
  steadyStateCount_le_one_of_injective _ (eucSingleOutCLE A S).symm.injective a b

/-- The Euler `ε`-approximation `Appx_ε(F)` of `F` as a discrete dynamical system on
`X.map eucCarrier`, with update `(a, s) ↦ s + ε • F.dynamics (a, s)`
(Construction 2.19, Definition 4.25). -/
@[expose] def eulerApprox {X : Box EucObj} (ε : ℝ) (F : ContinuousSystem X) :
    DiscreteSystem (X.map eucCarrier) where
  State := eucCarrier F.State
  readout := F.readout
  update p := p.2 + ε • F.dynamics p

@[simp] lemma eulerApprox_readout {X : Box EucObj} (ε : ℝ) (F : ContinuousSystem X)
    (s : eucCarrier F.State) : (F.eulerApprox ε).readout s = F.readout s := by rfl
@[simp] lemma eulerApprox_update {X : Box EucObj} (ε : ℝ) (F : ContinuousSystem X)
    (p : eucBoxIn X × eucCarrier F.State) :
    (F.eulerApprox ε).update p = p.2 + ε • F.dynamics p := by rfl

/-- For any `ε ≠ 0`, `F.eulerApprox ε` has the same `(a, b)`-steady-state set as `F`. -/
theorem steadyStateSet_eulerApprox {X : Box EucObj} {ε : ℝ} (hε : ε ≠ 0)
    (F : ContinuousSystem X) (a : eucBoxIn X) (b : eucBoxOut X) :
    (F.eulerApprox ε).steadyStateSet a b = F.steadyStateSet a b := by
  ext s
  rw [DiscreteSystem.mem_steadyStateSet]
  let s' : eucCarrier F.State := s
  change F.readout s' = b ∧ s' + ε • F.dynamics (a, s') = s' ↔
    F.readout s' = b ∧ F.dynamics (a, s') = 0
  simp only [add_eq_left, smul_eq_zero, hε, false_or]

/-- Corollary for `0 < ε`: Euler `ε`-approximation preserves steady-state sets. -/
theorem steadyStateSet_eulerApprox_of_pos {X : Box EucObj} {ε : ℝ} (hε : 0 < ε)
    (F : ContinuousSystem X) (a : eucBoxIn X) (b : eucBoxOut X) :
    (F.eulerApprox ε).steadyStateSet a b = F.steadyStateSet a b :=
  F.steadyStateSet_eulerApprox hε.ne' a b

/-- For any `ε ≠ 0`, `F.eulerApprox ε` has the same `(a, b)`-steady-state count as `F`. -/
theorem steadyStateCount_eulerApprox {X : Box EucObj} {ε : ℝ} (hε : ε ≠ 0)
    (F : ContinuousSystem X) (a : eucBoxIn X) (b : eucBoxOut X) :
    (F.eulerApprox ε).steadyStateCount a b = F.steadyStateCount a b := by
  rw [DiscreteSystem.steadyStateCount_eq_encard, steadyStateCount_eq_encard,
    F.steadyStateSet_eulerApprox hε a b]; rfl

/-- Corollary for `0 < ε`: Euler `ε`-approximation preserves steady-state counts. -/
theorem steadyStateCount_eulerApprox_of_pos {X : Box EucObj} {ε : ℝ} (hε : 0 < ε)
    (F : ContinuousSystem X) (a : eucBoxIn X) (b : eucBoxOut X) :
    (F.eulerApprox ε).steadyStateCount a b = F.steadyStateCount a b :=
  F.steadyStateCount_eulerApprox hε.ne' a b

/-! ### 4. Unit, Parallel Composition, and Wiring (Definitions 4.9, 4.19) -/

/-- The trivial zero-dimensional continuous system on the closed box `□`, with state space `ℝ⁰`
(Definition 4.9). -/
@[expose] def unit : ContinuousSystem (Box.closed EucObj) where
  State := ⟨0⟩
  readout _ e := TypedFinSet.emptyElim (C := EucObj) e
  smooth_readout := contDiff_const
  dynamics _ := 0
  smooth_dynamics := contDiff_const

section ParAndIso

open EuclideanSpace (finAddEquivProd)

private abbrev EucFin (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Parallel composition `F₁ ⊠ F₂` of continuous systems on `X₁` and `X₂`, with state space
`ℝ^{n₁ + n₂} ≅ ℝ^{n₁} × ℝ^{n₂}` (Definition 4.9). -/
@[expose] noncomputable def par {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) : ContinuousSystem (X₁.par X₂) where
  State := ⟨F₁.State.dim + F₂.State.dim⟩
  readout s := (eucParOutCLE X₁ X₂).symm
    (F₁.readout (finAddEquivProd s).1, F₂.readout (finAddEquivProd s).2)
  smooth_readout := (eucParOutCLE X₁ X₂).symm.contDiff.comp <|
    (F₁.smooth_readout.comp (contDiff_fst.comp finAddEquivProd.contDiff)).prodMk
      (F₂.smooth_readout.comp (contDiff_snd.comp finAddEquivProd.contDiff))
  dynamics p := finAddEquivProd.symm
    (F₁.dynamics ((eucParInCLE X₁ X₂ p.1).1, (finAddEquivProd p.2).1),
      F₂.dynamics ((eucParInCLE X₁ X₂ p.1).2, (finAddEquivProd p.2).2))
  smooth_dynamics := finAddEquivProd.symm.contDiff.comp <|
    (F₁.smooth_dynamics.comp
        ((contDiff_fst.comp ((eucParInCLE X₁ X₂).contDiff.comp contDiff_fst)).prodMk
          (contDiff_fst.comp (finAddEquivProd.contDiff.comp contDiff_snd)))).prodMk
      (F₂.smooth_dynamics.comp
        ((contDiff_snd.comp ((eucParInCLE X₁ X₂).contDiff.comp contDiff_fst)).prodMk
          (contDiff_snd.comp (finAddEquivProd.contDiff.comp contDiff_snd))))

@[simp] lemma par_readout {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (s : eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩) :
    (F₁.par F₂).readout s = (eucParOutCLE X₁ X₂).symm
      (F₁.readout (finAddEquivProd s).1, F₂.readout (finAddEquivProd s).2) := by rfl

@[simp] lemma par_dynamics {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (p : eucBoxIn (X₁.par X₂) × eucCarrier ⟨F₁.State.dim + F₂.State.dim⟩) :
    (F₁.par F₂).dynamics p = finAddEquivProd.symm
      (F₁.dynamics ((eucParInCLE X₁ X₂ p.1).1, (finAddEquivProd p.2).1),
        F₂.dynamics ((eucParInCLE X₁ X₂ p.1).2, (finAddEquivProd p.2).2)) := by rfl

private lemma par_readout_symm {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    (F₁.par F₂).readout (finAddEquivProd.symm (s₁, s₂)) =
      (eucParOutCLE X₁ X₂).symm (F₁.readout s₁, F₂.readout s₂) := by
  change (eucParOutCLE X₁ X₂).symm
    (F₁.readout (finAddEquivProd (finAddEquivProd.symm (s₁, s₂))).1,
      F₂.readout (finAddEquivProd (finAddEquivProd.symm (s₁, s₂))).2) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma par_dynamics_symm {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂)
    (a₁ : eucBoxIn X₁) (a₂ : eucBoxIn X₂) (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    ((F₁.par F₂).dynamics ((eucParInCLE X₁ X₂).symm (a₁, a₂), finAddEquivProd.symm (s₁, s₂)) :
        EucFin (F₁.State.dim + F₂.State.dim)) =
      finAddEquivProd.symm (F₁.dynamics (a₁, s₁), F₂.dynamics (a₂, s₂)) := by
  change finAddEquivProd.symm
    (F₁.dynamics ((eucParInCLE X₁ X₂ ((eucParInCLE X₁ X₂).symm (a₁, a₂))).1,
        (finAddEquivProd (finAddEquivProd.symm (s₁, s₂))).1),
      F₂.dynamics ((eucParInCLE X₁ X₂ ((eucParInCLE X₁ X₂).symm (a₁, a₂))).2,
        (finAddEquivProd (finAddEquivProd.symm (s₁, s₂))).2)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Wiring application `CS(φ)(F)` of a `Euc`-wiring diagram `φ : X ⟶ Y` to `F`
(Definition 4.19, Eq. (22)). -/
@[expose] def wire {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X) :
    ContinuousSystem Y where
  State := F.State
  readout s := voutp (φ.map eucCarrier) (F.readout s)
  smooth_readout := (contDiff_voutp_euc φ).comp F.smooth_readout
  dynamics p := F.dynamics (vinp (φ.map eucCarrier) (p.1, F.readout p.2), p.2)
  smooth_dynamics := F.smooth_dynamics.comp <|
    ((contDiff_vinp_euc φ).comp
      (contDiff_fst.prodMk (F.smooth_readout.comp contDiff_snd))).prodMk contDiff_snd

@[simp] lemma wire_readout {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X)
    (s : eucCarrier F.State) :
    (F.wire φ).readout s = voutp (φ.map eucCarrier) (F.readout s) := by rfl
@[simp] lemma wire_dynamics {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X)
    (p : eucBoxIn Y × eucCarrier F.State) :
    (F.wire φ).dynamics p = F.dynamics (vinp (φ.map eucCarrier) (p.1, F.readout p.2), p.2) := by rfl

/-- Strict identity law for wiring continuous systems: `F.wire (𝟙 X) = F`. -/
@[simp] theorem wire_id {X : Box EucObj} (F : ContinuousSystem X) : F.wire (𝟙 X) = F := by
  have hmap : (𝟙 X : X ⟶ X).map eucCarrier = 𝟙 (X.map eucCarrier) :=
    (Box.mapFunctor eucCarrier).map_id X
  cases F with
  | mk S rdt hrdt dyn hdyn =>
    exact mk_eq_mk (funext fun _ ↦ by simp [hmap]) (funext fun ⟨_, _⟩ ↦ by simp [hmap])

/-- Strict composition law: `(F.wire φ).wire ψ = F.wire (φ ≫ ψ)`
(Theorem 4.20). -/
theorem wire_comp {X Y Z : Box EucObj} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (F : ContinuousSystem X) :
    (F.wire φ).wire ψ = F.wire (φ ≫ ψ) := by
  have hmap : (φ ≫ ψ).map eucCarrier = φ.map eucCarrier ≫ ψ.map eucCarrier :=
    (Box.mapFunctor eucCarrier).map_comp φ ψ
  cases F with
  | mk S rdt hrdt dyn hdyn =>
    exact mk_eq_mk (funext fun _ ↦ by simp [wire, hmap]) (funext fun ⟨_, _⟩ ↦ by simp [wire, hmap])

/-- Strict parallel compatibility for wiring continuous systems
(Theorem 4.20):
`(F₁.par F₂).wire (WiringDiagram.par φ₁ φ₂) = (F₁.wire φ₁).par (F₂.wire φ₂)`. -/
theorem wire_par {X₁ Y₁ X₂ Y₂ : Box EucObj} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    (F₁.par F₂).wire (WiringDiagram.par φ₁ φ₂) = (F₁.wire φ₁).par (F₂.wire φ₂) := by
  refine mk_eq_mk ?_ ?_
  · funext s
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim))
    apply (eucParOutCLE Y₁ Y₂).injective
    exact (congrArg
      (fun x ↦ eucParOutCLE Y₁ Y₂ (voutp ((WiringDiagram.par φ₁ φ₂).map eucCarrier) x))
      (par_readout_symm F₁ F₂ s₁ s₂)).trans <| (voutp_euc_par φ₁ φ₂ _ _).trans <|
      ((eucParOutCLE Y₁ Y₂).apply_symm_apply _).symm.trans <|
        congrArg (eucParOutCLE Y₁ Y₂) (par_readout_symm (F₁.wire φ₁) (F₂.wire φ₂) s₁ s₂).symm
  · funext ⟨y, s⟩
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (eucParInCLE Y₁ Y₂).symm.surjective y
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim))
    have hvin : vinp ((WiringDiagram.par φ₁ φ₂).map eucCarrier)
        ((eucParInCLE Y₁ Y₂).symm (y₁, y₂), (F₁.par F₂).readout (finAddEquivProd.symm (s₁, s₂))) =
        (eucParInCLE X₁ X₂).symm
          (vinp (φ₁.map eucCarrier) (y₁, F₁.readout s₁),
            vinp (φ₂.map eucCarrier) (y₂, F₂.readout s₂)) := by
      apply (eucParInCLE X₁ X₂).injective
      rw [par_readout_symm, vinp_euc_par, ContinuousLinearEquiv.apply_symm_apply]
    exact (congrArg (fun x ↦ (F₁.par F₂).dynamics (x, _)) hvin).trans <|
      (par_dynamics_symm F₁ F₂ _ _ s₁ s₂).trans
        (par_dynamics_symm (F₁.wire φ₁) (F₂.wire φ₂) y₁ y₂ s₁ s₂).symm

/-- Wiring commutes strictly with Euler's `ε`-approximation. -/
theorem eulerApprox_wire {X Y : Box EucObj} (ε : ℝ) (φ : X ⟶ Y) (F : ContinuousSystem X) :
    (F.wire φ).eulerApprox ε = (F.eulerApprox ε).wire (φ.map eucCarrier) := by rfl

/-! ### 5. Linear State-Space Isomorphisms and Coherence -/

/-- An isomorphism between two continuous systems on `X` is a linear equivalence between state
spaces commuting with readout and dynamics. -/
structure Iso {X : Box EucObj} (F₁ F₂ : ContinuousSystem X) where
  /-- Linear equivalence between state spaces. -/
  equiv : eucCarrier F₁.State ≃ₗ[ℝ] eucCarrier F₂.State
  /-- Compatibility with readout maps. -/
  readout_eq : ∀ s, F₂.readout (equiv s) = F₁.readout s
  /-- Compatibility with dynamics. -/
  dynamics_eq : ∀ a s, F₂.dynamics (a, equiv s) = equiv (F₁.dynamics (a, s))

namespace Iso

/-- Identity isomorphism of a continuous system. -/
def refl {X : Box EucObj} (F : ContinuousSystem X) : Iso F F where
  equiv := LinearEquiv.refl ℝ (eucCarrier F.State)
  readout_eq _ := rfl
  dynamics_eq _ _ := rfl

/-- Inverse of a continuous system isomorphism. -/
def symm {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : Iso F₁ F₂) : Iso F₂ F₁ where
  equiv := e.equiv.symm
  readout_eq s := by rw [← e.readout_eq (e.equiv.symm s), e.equiv.apply_symm_apply]
  dynamics_eq a s := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply, ← e.dynamics_eq, e.equiv.apply_symm_apply]

/-- Composition of continuous system isomorphisms. -/
def trans {X : Box EucObj} {F₁ F₂ F₃ : ContinuousSystem X}
    (e₁ : Iso F₁ F₂) (e₂ : Iso F₂ F₃) : Iso F₁ F₃ where
  equiv := e₁.equiv.trans e₂.equiv
  readout_eq s := by simp [e₂.readout_eq, e₁.readout_eq]
  dynamics_eq a s := by simp [e₂.dynamics_eq, e₁.dynamics_eq]

/-- Isomorphism induced by wiring both sides along `φ : X ⟶ Y`. -/
def wire {X Y : Box EucObj} (φ : X ⟶ Y) {F₁ F₂ : ContinuousSystem X}
    (e : Iso F₁ F₂) : Iso (F₁.wire φ) (F₂.wire φ) where
  equiv := e.equiv
  readout_eq s := congrArg (voutp (φ.map eucCarrier)) (e.readout_eq s)
  dynamics_eq y s := by
    let s' : eucCarrier F₁.State := s
    change F₂.dynamics (vinp (φ.map eucCarrier) (y, F₂.readout (e.equiv s')), e.equiv s') =
      e.equiv (F₁.dynamics (vinp (φ.map eucCarrier) (y, F₁.readout s'), s'))
    rw [e.readout_eq, e.dynamics_eq]

private noncomputable def parEquiv {n₁ m₁ n₂ m₂ : ℕ}
    (e₁ : EucFin n₁ ≃ₗ[ℝ] EucFin m₁) (e₂ : EucFin n₂ ≃ₗ[ℝ] EucFin m₂) :
    EucFin (n₁ + n₂) ≃ₗ[ℝ] EucFin (m₁ + m₂) :=
  finAddEquivProd.toLinearEquiv.trans <| (e₁.prodCongr e₂).trans finAddEquivProd.symm.toLinearEquiv

private lemma parEquiv_apply {n₁ m₁ n₂ m₂ : ℕ}
    (e₁ : EucFin n₁ ≃ₗ[ℝ] EucFin m₁) (e₂ : EucFin n₂ ≃ₗ[ℝ] EucFin m₂)
    (s₁ : EucFin n₁) (s₂ : EucFin n₂) :
    parEquiv e₁ e₂ (finAddEquivProd.symm (s₁, s₂)) = finAddEquivProd.symm (e₁ s₁, e₂ s₂) := by
  simp only [parEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply]

/-- Isomorphism induced by parallel composition of two continuous system isomorphisms. -/
noncomputable def par {X₁ X₂ : Box EucObj}
    {F₁ G₁ : ContinuousSystem X₁} {F₂ G₂ : ContinuousSystem X₂}
    (e₁ : Iso F₁ G₁) (e₂ : Iso F₂ G₂) : Iso (F₁.par F₂) (G₁.par G₂) where
  equiv := parEquiv e₁.equiv e₂.equiv
  readout_eq s := by
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim))
    exact (congrArg (G₁.par G₂).readout (parEquiv_apply e₁.equiv e₂.equiv s₁ s₂)).trans <|
      (par_readout_symm G₁ G₂ _ _).trans <|
        (congrArg (eucParOutCLE X₁ X₂).symm (Prod.ext (e₁.readout_eq s₁) (e₂.readout_eq s₂))).trans
          (par_readout_symm F₁ F₂ s₁ s₂).symm
  dynamics_eq a s := by
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (eucParInCLE X₁ X₂).symm.surjective a
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim))
    exact (congrArg (fun x ↦ (G₁.par G₂).dynamics (_, x))
      (parEquiv_apply e₁.equiv e₂.equiv s₁ s₂)).trans <|
      (par_dynamics_symm G₁ G₂ a₁ a₂ _ _).trans <|
        (congrArg finAddEquivProd.symm
          (Prod.ext (e₁.dynamics_eq a₁ s₁) (e₂.dynamics_eq a₂ s₂))).trans <|
          (parEquiv_apply e₁.equiv e₂.equiv _ _).symm.trans <|
            congrArg (parEquiv e₁.equiv e₂.equiv) (par_dynamics_symm F₁ F₂ a₁ a₂ s₁ s₂).symm

/-- Isomorphism of Euler `ε`-approximations induced by a linear isomorphism of continuous
systems. -/
def eulerApprox {X : Box EucObj} (ε : ℝ) {F₁ F₂ : ContinuousSystem X} (e : Iso F₁ F₂) :
    DiscreteSystem.Iso (F₁.eulerApprox ε) (F₂.eulerApprox ε) where
  equiv := e.equiv.toEquiv
  readout_eq s := e.readout_eq s
  update_eq a s := by
    let s' : eucCarrier F₁.State := s
    change e.equiv s' + ε • F₂.dynamics (a, e.equiv s') = e.equiv (s' + ε • F₁.dynamics (a, s'))
    rw [e.dynamics_eq, map_add, map_smul]

/-- Bijection between `(a, b)`-steady-state sets induced by a continuous system isomorphism. -/
def steadyStateSetEquiv {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : Iso F₁ F₂)
    (a : eucBoxIn X) (b : eucBoxOut X) : F₁.steadyStateSet a b ≃ F₂.steadyStateSet a b where
  toFun s := ⟨e.equiv s.1, (e.readout_eq s.1).trans s.2.1,
    (e.dynamics_eq a s.1).trans (by rw [s.2.2, map_zero])⟩
  invFun s := ⟨e.equiv.symm s.1, (e.symm.readout_eq s.1).trans s.2.1,
    (e.symm.dynamics_eq a s.1).trans (by rw [s.2.2, map_zero])⟩
  left_inv s := Subtype.ext (e.equiv.symm_apply_apply s.1)
  right_inv s := Subtype.ext (e.equiv.apply_symm_apply s.1)

/-- Isomorphic continuous systems have equal steady-state counts for every `(a, b)`. -/
theorem steadyStateCount_eq {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : Iso F₁ F₂)
    (a : eucBoxIn X) (b : eucBoxOut X) : F₁.steadyStateCount a b = F₂.steadyStateCount a b := by
  rw [steadyStateCount_eq_encard, steadyStateCount_eq_encard,
    ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_congr (e.steadyStateSetEquiv a b)

end Iso

private noncomputable def finAddAssocLE (n₁ n₂ n₃ : ℕ) :
    EucFin (n₁ + n₂ + n₃) ≃ₗ[ℝ] EucFin (n₁ + (n₂ + n₃)) :=
  finAddEquivProd.toLinearEquiv.trans <|
    (finAddEquivProd.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _)).trans <|
      (LinearEquiv.prodAssoc ℝ _ _ _).trans <|
        ((LinearEquiv.refl ℝ _).prodCongr finAddEquivProd.symm.toLinearEquiv).trans
          finAddEquivProd.symm.toLinearEquiv

private noncomputable def finZeroAddLE (n : ℕ) : EucFin (0 + n) ≃ₗ[ℝ] EucFin n where
  toFun s := (finAddEquivProd s).2
  invFun s := finAddEquivProd.symm (0, s)
  left_inv s := finAddEquivProd.injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact Prod.ext (Subsingleton.elim _ _) rfl
  right_inv s := congrArg Prod.snd (finAddEquivProd.apply_symm_apply (0, s))
  map_add' _ _ := by simp only [map_add, Prod.snd_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]; rfl

private noncomputable def finAddZeroLE (n : ℕ) : EucFin (n + 0) ≃ₗ[ℝ] EucFin n where
  toFun s := (finAddEquivProd s).1
  invFun s := finAddEquivProd.symm (s, 0)
  left_inv s := finAddEquivProd.injective <| by
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv s := congrArg Prod.fst (finAddEquivProd.apply_symm_apply (s, 0))
  map_add' _ _ := by simp only [map_add, Prod.fst_add]
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply]; rfl

private noncomputable def finAddCommLE (n₁ n₂ : ℕ) : EucFin (n₁ + n₂) ≃ₗ[ℝ] EucFin (n₂ + n₁) :=
  finAddEquivProd.toLinearEquiv.trans <|
    (LinearEquiv.prodComm ℝ _ _).trans finAddEquivProd.symm.toLinearEquiv

private lemma finAddAssoc_apply {n₁ n₂ n₃ : ℕ}
    (s₁ : EucFin n₁) (s₂ : EucFin n₂) (s₃ : EucFin n₃) :
    finAddAssocLE n₁ n₂ n₃ (finAddEquivProd.symm (finAddEquivProd.symm (s₁, s₂), s₃)) =
      finAddEquivProd.symm (s₁, finAddEquivProd.symm (s₂, s₃)) := by
  simp only [finAddAssocLE, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearEquiv.prodAssoc_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply]; rfl

private lemma finZeroAdd_apply {n : ℕ} (s₀ : EucFin 0) (s : EucFin n) :
    finZeroAddLE n (finAddEquivProd.symm (s₀, s)) = s := by
  change (finAddEquivProd (finAddEquivProd.symm (s₀, s))).2 = s
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma finAddZero_apply {n : ℕ} (s : EucFin n) (s₀ : EucFin 0) :
    finAddZeroLE n (finAddEquivProd.symm (s, s₀)) = s := by
  change (finAddEquivProd (finAddEquivProd.symm (s, s₀))).1 = s
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma finAddComm_apply {n₁ n₂ : ℕ} (s₁ : EucFin n₁) (s₂ : EucFin n₂) :
    finAddCommLE n₁ n₂ (finAddEquivProd.symm (s₁, s₂)) = finAddEquivProd.symm (s₂, s₁) := by
  simp only [finAddCommLE, LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, Prod.swap_prod_mk,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Associativity isomorphism `((F₁ ⊠ F₂) ⊠ F₃).wire (α_ X Y Z).hom ≅ F₁ ⊠ (F₂ ⊠ F₃)`. -/
noncomputable def isoParAssoc {X Y Z : Box EucObj}
    (F₁ : ContinuousSystem X) (F₂ : ContinuousSystem Y) (F₃ : ContinuousSystem Z) :
    Iso (((F₁.par F₂).par F₃).wire (α_ X Y Z).hom) (F₁.par (F₂.par F₃)) where
  equiv := finAddAssocLE F₁.State.dim F₂.State.dim F₃.State.dim
  readout_eq s := by
    obtain ⟨⟨s₁₂, s₃⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim + F₃.State.dim))
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective s₁₂
    exact (congrArg (F₁.par (F₂.par F₃)).readout (finAddAssoc_apply s₁ s₂ s₃)).trans <|
      (par_readout_symm F₁ (F₂.par F₃) s₁ (finAddEquivProd.symm (s₂, s₃))).trans <|
      (congrArg (fun x ↦ (eucParOutCLE X (Y.par Z)).symm (F₁.readout s₁, x))
        (par_readout_symm F₂ F₃ s₂ s₃)).trans <|
      (voutp_euc_associator_hom (F₁.readout s₁) (F₂.readout s₂) (F₃.readout s₃)).symm.trans <|
      congrArg (voutp ((α_ X Y Z).hom.map eucCarrier)) <|
        (congrArg (fun x ↦ (eucParOutCLE (X.par Y) Z).symm (x, F₃.readout s₃))
          (par_readout_symm F₁ F₂ s₁ s₂).symm).trans
        (par_readout_symm (F₁.par F₂) F₃ (finAddEquivProd.symm (s₁, s₂)) s₃).symm
  dynamics_eq a s := by
    obtain ⟨⟨s₁₂, s₃⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim + F₃.State.dim))
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective s₁₂
    obtain ⟨⟨ax, ayz⟩, rfl⟩ := (eucParInCLE X (Y.par Z)).symm.surjective a
    obtain ⟨⟨ay, az⟩, rfl⟩ := (eucParInCLE Y Z).symm.surjective ayz
    have hvin := vinp_euc_associator_hom ax ay az
      (((F₁.par F₂).par F₃).readout
        (finAddEquivProd.symm (finAddEquivProd.symm (s₁, s₂), s₃)))
    simp only [Box.monoidal_tensorObj] at hvin
    have hw : (((F₁.par F₂).par F₃).wire (α_ X Y Z).hom).dynamics
        ((eucParInCLE X (Y.par Z)).symm (ax, (eucParInCLE Y Z).symm (ay, az)),
          finAddEquivProd.symm (finAddEquivProd.symm (s₁, s₂), s₃)) =
        ((F₁.par F₂).par F₃).dynamics
          (vinp ((α_ X Y Z).hom.map eucCarrier)
            ((eucParInCLE X (Y.par Z)).symm (ax, (eucParInCLE Y Z).symm (ay, az)),
              ((F₁.par F₂).par F₃).readout
                (finAddEquivProd.symm (finAddEquivProd.symm (s₁, s₂), s₃))),
            finAddEquivProd.symm (finAddEquivProd.symm (s₁, s₂), s₃)) := rfl
    rw [hw, hvin]
    rw [par_dynamics_symm (F₁.par F₂) F₃ ((eucParInCLE X Y).symm (ax, ay)) az
      (finAddEquivProd.symm (s₁, s₂)) s₃, par_dynamics_symm F₁ F₂ ax ay s₁ s₂]
    erw [finAddAssoc_apply s₁ s₂ s₃,
      finAddAssoc_apply (F₁.dynamics (ax, s₁)) (F₂.dynamics (ay, s₂)) (F₃.dynamics (az, s₃))]
    exact (par_dynamics_symm F₁ (F₂.par F₃) ax _ s₁ (finAddEquivProd.symm (s₂, s₃))).trans
      (congrArg (fun x ↦ finAddEquivProd.symm (F₁.dynamics (ax, s₁), x))
        (par_dynamics_symm F₂ F₃ ay az s₂ s₃))

/-- Left unitor isomorphism `(unit ⊠ F).wire (λ_ X).hom ≅ F`. -/
noncomputable def isoLeftUnit {X : Box EucObj} (F : ContinuousSystem X) :
    Iso ((ContinuousSystem.unit.par F).wire (λ_ X).hom) F where
  equiv := finZeroAddLE F.State.dim
  readout_eq s := by
    obtain ⟨⟨s₀, s⟩, rfl⟩ := finAddEquivProd.symm.surjective (s : EucFin (0 + F.State.dim))
    exact (congrArg F.readout (finZeroAdd_apply s₀ s)).trans <|
      (voutp_euc_leftUnitor_hom (unit.readout s₀) (F.readout s)).symm.trans <|
        congrArg (voutp ((λ_ X).hom.map eucCarrier)) (par_readout_symm unit F s₀ s).symm
  dynamics_eq a s := by
    obtain ⟨⟨s₀, s⟩, rfl⟩ := finAddEquivProd.symm.surjective (s : EucFin (0 + F.State.dim))
    exact (congrArg (fun x ↦ F.dynamics (a, x)) (finZeroAdd_apply s₀ s)).trans <|
      (finZeroAdd_apply 0 _).symm.trans <| congrArg (finZeroAddLE F.State.dim) <|
        (par_dynamics_symm unit F 0 a s₀ s).symm.trans <|
          congrArg (fun x ↦ (unit.par F).dynamics (x, _)) (vinp_euc_leftUnitor_hom a _).symm

/-- Right unitor isomorphism `(F ⊠ unit).wire (ρ_ X).hom ≅ F`. -/
noncomputable def isoRightUnit {X : Box EucObj} (F : ContinuousSystem X) :
    Iso ((F.par ContinuousSystem.unit).wire (ρ_ X).hom) F where
  equiv := finAddZeroLE F.State.dim
  readout_eq s := by
    obtain ⟨⟨s, s₀⟩, rfl⟩ := finAddEquivProd.symm.surjective (s : EucFin (F.State.dim + 0))
    exact (congrArg F.readout (finAddZero_apply s s₀)).trans <|
      (voutp_euc_rightUnitor_hom (F.readout s) (unit.readout s₀)).symm.trans <|
        congrArg (voutp ((ρ_ X).hom.map eucCarrier)) (par_readout_symm F unit s s₀).symm
  dynamics_eq a s := by
    obtain ⟨⟨s, s₀⟩, rfl⟩ := finAddEquivProd.symm.surjective (s : EucFin (F.State.dim + 0))
    exact (congrArg (fun x ↦ F.dynamics (a, x)) (finAddZero_apply s s₀)).trans <|
      (finAddZero_apply _ 0).symm.trans <| congrArg (finAddZeroLE F.State.dim) <|
        (par_dynamics_symm F unit a 0 s s₀).symm.trans <|
          congrArg (fun x ↦ (F.par unit).dynamics (x, _)) (vinp_euc_rightUnitor_hom a _).symm

/-- Braiding isomorphism `(F₁ ⊠ F₂).wire (β_ X Y).hom ≅ F₂ ⊠ F₁`. -/
noncomputable def isoBraiding {X Y : Box EucObj}
    (F₁ : ContinuousSystem X) (F₂ : ContinuousSystem Y) :
    Iso ((F₁.par F₂).wire (β_ X Y).hom) (F₂.par F₁) where
  equiv := finAddCommLE F₁.State.dim F₂.State.dim
  readout_eq s := by
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim))
    exact (congrArg (F₂.par F₁).readout (finAddComm_apply s₁ s₂)).trans <|
      (par_readout_symm F₂ F₁ s₂ s₁).trans <|
        (voutp_euc_braiding_hom (F₁.readout s₁) (F₂.readout s₂)).symm.trans <|
          congrArg (voutp ((β_ X Y).hom.map eucCarrier)) (par_readout_symm F₁ F₂ s₁ s₂).symm
  dynamics_eq a s := by
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finAddEquivProd.symm.surjective
      (s : EucFin (F₁.State.dim + F₂.State.dim))
    obtain ⟨⟨ay, ax⟩, rfl⟩ := (eucParInCLE Y X).symm.surjective a
    exact (congrArg (fun x ↦ (F₂.par F₁).dynamics (_, x)) (finAddComm_apply s₁ s₂)).trans <|
      (par_dynamics_symm F₂ F₁ ay ax s₂ s₁).trans <| (finAddComm_apply _ _).symm.trans <|
        congrArg (finAddCommLE _ _) <| (par_dynamics_symm F₁ F₂ ax ay s₁ s₂).symm.trans <|
          congrArg (fun x ↦ (F₁.par F₂).dynamics (x, _)) (vinp_euc_braiding_hom ax ay _).symm

lemma isoParAssoc_equiv_apply {X Y Z : Box EucObj}
    (F₁ : ContinuousSystem X) (F₂ : ContinuousSystem Y) (F₃ : ContinuousSystem Z)
    (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) (s₃ : eucCarrier F₃.State) :
    (isoParAssoc F₁ F₂ F₃).equiv (finAddEquivProd.symm (finAddEquivProd.symm (s₁, s₂), s₃)) =
      finAddEquivProd.symm (s₁, finAddEquivProd.symm (s₂, s₃)) :=
  finAddAssoc_apply s₁ s₂ s₃

lemma isoLeftUnit_equiv_apply {X : Box EucObj} (F : ContinuousSystem X)
    (s₀ : eucCarrier ContinuousSystem.unit.State) (s : eucCarrier F.State) :
    (isoLeftUnit F).equiv (finAddEquivProd.symm (s₀, s)) = s :=
  (finZeroAdd_apply s₀ s : (isoLeftUnit F).equiv (finAddEquivProd.symm (s₀, s)) = s)

lemma isoRightUnit_equiv_apply {X : Box EucObj} (F : ContinuousSystem X)
    (s : eucCarrier F.State) (s₀ : eucCarrier ContinuousSystem.unit.State) :
    (isoRightUnit F).equiv (finAddEquivProd.symm (s, s₀)) = s :=
  (finAddZero_apply s s₀ : (isoRightUnit F).equiv (finAddEquivProd.symm (s, s₀)) = s)

lemma isoBraiding_equiv_apply {X Y : Box EucObj}
    (F₁ : ContinuousSystem X) (F₂ : ContinuousSystem Y)
    (s₁ : eucCarrier F₁.State) (s₂ : eucCarrier F₂.State) :
    (isoBraiding F₁ F₂).equiv (finAddEquivProd.symm (s₁, s₂)) = finAddEquivProd.symm (s₂, s₁) :=
  finAddComm_apply s₁ s₂

end ParAndIso

/-- Setoid of linear state-space isomorphism classes on `ContinuousSystem X`. -/
def isoSetoid (X : Box EucObj) : Setoid (ContinuousSystem X) where
  r F₁ F₂ := Nonempty (Iso F₁ F₂)
  iseqv :=
    { refl := fun F ↦ ⟨Iso.refl F⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end ContinuousSystem

/-! ### 6. Quotient by Isomorphism and Symmetric Monoidal Functor `CS` (Theorem 4.20) -/

/-- The type of linear isomorphism classes of open continuous dynamical systems on `X`. -/
abbrev CSQuot (X : Box EucObj) : Type := Quotient (ContinuousSystem.isoSetoid X)

namespace CSQuot

/-- Canonical projection of a continuous system to its isomorphism class. -/
def mk {X : Box EucObj} (F : ContinuousSystem X) : CSQuot X :=
  Quotient.mk (ContinuousSystem.isoSetoid X) F
/-- Equality in `CSQuot X` witnessed by a `ContinuousSystem.Iso`. -/
lemma sound {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} (e : ContinuousSystem.Iso F₁ F₂) :
    mk F₁ = mk F₂ := Quotient.sound ⟨e⟩
/-- Induction principle for `CSQuot X`. -/
@[elab_as_elim]
private lemma ind {X : Box EucObj} {motive : CSQuot X → Prop}
    (h : ∀ F, motive (mk F)) (q : CSQuot X) : motive q := Quotient.ind h q

/-- Existence of a representative in `CSQuot`. -/
lemma exists_mk {X : Box EucObj} (q : CSQuot X) : ∃ F, mk F = q :=
  ind (fun F ↦ ⟨F, rfl⟩) q
/-- Lift an isomorphism-invariant function on `ContinuousSystem X` to `CSQuot X`. -/
def lift {X : Box EucObj} {α : Sort*} (f : ContinuousSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (ContinuousSystem.Iso F₁ F₂) → f F₁ = f F₂) : CSQuot X → α :=
  Quotient.lift f hf
@[simp] lemma lift_mk {X : Box EucObj} {α : Sort*} (f : ContinuousSystem X → α)
    (hf : ∀ F₁ F₂, Nonempty (ContinuousSystem.Iso F₁ F₂) → f F₁ = f F₂)
    (F : ContinuousSystem X) : lift f hf (mk F) = f F := by rfl
@[simp] lemma mk_eq_iff {X : Box EucObj} {F₁ F₂ : ContinuousSystem X} :
    mk F₁ = mk F₂ ↔ Nonempty (ContinuousSystem.Iso F₁ F₂) :=
  Quotient.eq (r := ContinuousSystem.isoSetoid X)

/-- The unit isomorphism class on the closed box `□`. -/
def unit : CSQuot (Box.closed EucObj) := mk ContinuousSystem.unit

/-- Wiring action `CS(φ) : CSQuot X → CSQuot Y` on isomorphism classes of continuous systems. -/
def wire {X Y : Box EucObj} (φ : X ⟶ Y) : CSQuot X → CSQuot Y :=
  Quotient.map (ContinuousSystem.wire φ) fun _ _ ⟨e⟩ ↦ ⟨e.wire φ⟩

/-- Parallel composition `CSQuot X₁ → CSQuot X₂ → CSQuot (X₁ ⊞ X₂)` on isomorphism classes. -/
noncomputable def par {X₁ X₂ : Box EucObj} : CSQuot X₁ → CSQuot X₂ → CSQuot (X₁.par X₂) :=
  Quotient.map₂ ContinuousSystem.par fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.par e₂⟩

@[simp] lemma wire_mk {X Y : Box EucObj} (φ : X ⟶ Y) (F : ContinuousSystem X) :
    wire φ (mk F) = mk (F.wire φ) := by rfl
@[simp] lemma par_mk {X₁ X₂ : Box EucObj}
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    par (mk F₁) (mk F₂) = mk (F₁.par F₂) := by rfl
@[simp] lemma wire_id {X : Box EucObj} (q : CSQuot X) : wire (𝟙 X) q = q :=
  ind (fun _ ↦ by simp) q
lemma wire_comp {X Y Z : Box EucObj} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : CSQuot X) :
    wire ψ (wire φ q) = wire (φ ≫ ψ) q := ind (fun _ ↦ by simp [ContinuousSystem.wire_comp]) q
lemma wire_par {X₁ Y₁ X₂ Y₂ : Box EucObj} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (q₁ : CSQuot X₁) (q₂ : CSQuot X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par q₁ q₂) = par (wire φ₁ q₁) (wire φ₂ q₂) :=
  ind (fun _ ↦ ind (fun _ ↦ by simp [ContinuousSystem.wire_par]) q₂) q₁

/-- Steady-state count descended to isomorphism classes of continuous systems. -/
noncomputable def steadyStateCount {X : Box EucObj} (q : CSQuot X)
    (a : eucBoxIn X) (b : eucBoxOut X) : ℕ∞ :=
  lift (fun F ↦ F.steadyStateCount a b) (fun _ _ ⟨e⟩ ↦ e.steadyStateCount_eq a b) q

@[simp] lemma steadyStateCount_mk {X : Box EucObj} (F : ContinuousSystem X)
    (a : eucBoxIn X) (b : eucBoxOut X) :
    (mk F).steadyStateCount a b = F.steadyStateCount a b := by rfl

end CSQuot

/-- The functor `CS : Box EucObj ⥤ Type 1` sending each `Euc`-box to its (universe-lifted)
isomorphism classes of open continuous dynamical systems
(Theorem 4.20). -/
@[expose] def CSFunctor : Box EucObj ⥤ Type 1 where
  obj X := ULift.{1} (CSQuot X)
  map φ := ↾fun q : ULift.{1} (CSQuot _) ↦ ULift.up (CSQuot.wire φ q.down)
  map_id X := by ext ⟨q⟩; exact CSQuot.wire_id q
  map_comp φ ψ := by ext ⟨q⟩; exact (CSQuot.wire_comp φ ψ q).symm

@[simp] lemma CSFunctor_obj (X : Box EucObj) : CSFunctor.obj X = ULift.{1} (CSQuot X) := by rfl
@[simp] lemma CSFunctor_map {X Y : Box EucObj} (φ : X ⟶ Y) :
    CSFunctor.map φ = ↾fun q : ULift.{1} (CSQuot X) ↦ ULift.up (CSQuot.wire φ q.down) := by rfl

/-- Lax monoidal structure on `CSFunctor` given by `CSQuot.unit` and parallel composition
`CSQuot.par` (Theorem 4.20). -/
noncomputable instance instLaxMonoidalCSFunctor : CSFunctor.LaxMonoidal where
  ε := ↾fun _ : PUnit.{2} ↦ ULift.up CSQuot.unit
  μ X Y := ↾fun p : ULift.{1} (CSQuot X) × ULift.{1} (CSQuot Y) ↦
    ULift.up (CSQuot.par p.1.down p.2.down)
  μ_natural_left {X Y} φ X' := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    exact congrArg ULift.up <| ((CSQuot.wire_par φ (𝟙 X') q₁ q₂).trans
      (congrArg (CSQuot.par (CSQuot.wire φ q₁)) (CSQuot.wire_id q₂))).symm
  μ_natural_right {X' Y} Z φ := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    exact congrArg ULift.up <| ((CSQuot.wire_par (𝟙 Z) φ q₁ q₂).trans
      (congrArg (fun x ↦ CSQuot.par x (CSQuot.wire φ q₂)) (CSQuot.wire_id q₁))).symm
  associativity X Y Z := by
    ext ⟨⟨⟨q₁⟩, ⟨q₂⟩⟩, ⟨q₃⟩⟩
    refine CSQuot.ind (fun F₁ ↦ CSQuot.ind (fun F₂ ↦ CSQuot.ind (fun F₃ ↦ ?_) q₃) q₂) q₁
    exact congrArg ULift.up (CSQuot.sound (ContinuousSystem.isoParAssoc F₁ F₂ F₃))
  left_unitality X := by
    ext ⟨_, ⟨q⟩⟩
    refine CSQuot.ind (fun F ↦ ?_) q
    exact congrArg ULift.up (CSQuot.sound (ContinuousSystem.isoLeftUnit F)).symm
  right_unitality X := by
    ext ⟨⟨q⟩, _⟩
    refine CSQuot.ind (fun F ↦ ?_) q
    exact congrArg ULift.up (CSQuot.sound (ContinuousSystem.isoRightUnit F)).symm

/-- Theorem 4.20: `CSFunctor : Box EucObj ⥤ Type 1` is a
symmetric monoidal (lax braided) functor. -/
noncomputable instance instLaxBraidedCSFunctor : CSFunctor.LaxBraided where
  braided X Y := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    refine CSQuot.ind (fun F₁ ↦ CSQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    exact congrArg ULift.up (CSQuot.sound (ContinuousSystem.isoBraiding F₁ F₂))

@[simp] lemma laxMonoidal_CSFunctor_ε :
    Functor.LaxMonoidal.ε CSFunctor = ↾fun _ : PUnit.{2} ↦ ULift.up CSQuot.unit := by rfl
@[simp] lemma laxMonoidal_CSFunctor_μ (X Y : Box EucObj) :
    Functor.LaxMonoidal.μ CSFunctor X Y =
      ↾fun p : ULift.{1} (CSQuot X) × ULift.{1} (CSQuot Y) ↦
        ULift.up (CSQuot.par p.1.down p.2.down) := by rfl

/-! ### 7. Compositionality of Euler's `ε`-Approximation (Theorem 4.26) -/

private lemma dsQuot_unit_eq : DSQuot.unit.{0} = DSQuot.mk DiscreteSystem.unit.{0} := by
  have hlu := Functor.LaxMonoidal.left_unitality DSFunctor.{0} (Box.closed (Type 0))
  rw [laxMonoidal_DSFunctor_ε, laxMonoidal_DSFunctor_μ, DSFunctor_map] at hlu
  have happ := congrArg (fun f ↦ f (PUnit.unit, DSQuot.mk DiscreteSystem.unit.{0})) hlu
  have hunit : DSQuot.mk DiscreteSystem.unit.{0} =
      DSQuot.wire (λ_ (Box.closed (Type 0))).hom
        (DSQuot.par DSQuot.unit.{0} (DSQuot.mk DiscreteSystem.unit.{0})) := happ
  obtain ⟨G, hGq⟩ := DSQuot.exists_mk DSQuot.unit.{0}
  have hG := hunit
  rw [← hGq] at hG ⊢
  rw [DSQuot.par_mk, DSQuot.wire_mk] at hG
  obtain ⟨e⟩ := DSQuot.mk_eq_iff.mp hG.symm
  exact DSQuot.sound
    { equiv := (Equiv.prodPUnit G.State).symm.trans e.equiv
      readout_eq := fun _ ↦ funext fun p ↦ TypedFinSet.emptyElim p
      update_eq := fun _ _ ↦ rfl }

section MapParIsoProps
open TypedFinSet (inlPort inrPort mapPortEquiv emptyElim)
open WiringDiagram (inHom outHom)
open TypedFinSetHom (comp_apply inl_apply inr_apply id_apply map_apply sumElim_inlPort
  sumElim_inrPort sumMap_inlPort sumMap_inrPort mapSumIso_inv_inlPort)
open EuclideanSpace (finAddEquivProd)
private abbrev mPar (X₁ X₂ : Box EucObj) := (Box.mapParIso eucCarrier X₁ X₂).hom
private abbrev mp (P : TypedFinSet EucObj) := mapPortEquiv eucCarrier P
private abbrev dropOut (X : Box EucObj) : Box EucObj := ⟨X.inp, TypedFinSet.empty EucObj⟩
private abbrev dropIn (X : Box EucObj) : Box EucObj := ⟨TypedFinSet.empty EucObj, X.outp⟩
private def toDropOut (X : Box EucObj) : X ⟶ dropOut X :=
  WiringDiagram.mkHom (TypedFinSetHom.inl X.inp X.outp) (TypedFinSetHom.ofEmpty X.outp)
private def fromClosedToDropOut (X : Box EucObj) : Box.closed EucObj ⟶ dropOut X :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)
private def fromDropIn (X : Box EucObj) : dropIn X ⟶ X :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (𝟙 X.outp)
private def fromDropInToClosed (X : Box EucObj) : dropIn X ⟶ Box.closed EucObj :=
  WiringDiagram.mkHom (TypedFinSetHom.ofEmpty _) (TypedFinSetHom.ofEmpty _)
private lemma inlPort_ne_inrPort {C : Type*} {P Q : TypedFinSet C} {p : P.ports} {q : Q.ports}
    (h : inlPort p = inrPort q) : False := by
  have h' := congrArg (TypedFinSet.sumEquiv P Q) h
  rw [TypedFinSet.sumEquiv_inlPort, TypedFinSet.sumEquiv_inrPort] at h'; cases h'

private lemma inHom_mapParIso_dropOut_closed (X : Box EucObj) (p : X.inp.ports) :
    inHom (mPar (dropOut X) (Box.closed EucObj)) (inlPort (mp X.inp p)) =
      inlPort (mp (X.inp.sum (TypedFinSet.empty EucObj)) (inlPort p)) := by
  have hru : (WiringDiagram.boxRightUnitor ((dropOut X).map eucCarrier)).hom =
      WiringDiagram.par (𝟙 ((dropOut X).map eucCarrier)) (Box.mapClosedIso eucCarrier).hom ≫
        mPar (dropOut X) (Box.closed EucObj) ≫
        (WiringDiagram.boxRightUnitor (dropOut X)).hom.map eucCarrier :=
    Functor.LaxMonoidal.right_unitality (Box.mapFunctor eucCarrier) (dropOut X)
  have h := congrArg (fun f : ((dropOut X).map eucCarrier).par (Box.closed Type) ⟶ _ ↦
    inHom f (inlPort (mp X.inp p))) hru
  simp only [WiringDiagram.inHom_boxRightUnitor_hom, comp_apply, TypedFinSetHom.sumEmpty_hom_inl,
    inl_apply, WiringDiagram.inHom_comp, WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_id,
    sumMap_inlPort, sumElim_inlPort] at h
  rcases eucPort_cases (inHom (mPar (dropOut X) (Box.closed EucObj)) (inlPort (mp X.inp p))) with
    ⟨y, hy⟩ | ⟨e, _⟩
  · rw [hy] at h ⊢
    obtain ⟨y', rfl⟩ := (mp (X.inp.sum (TypedFinSet.empty EucObj))).surjective y
    rcases eucPort_cases y' with ⟨p', rfl⟩ | ⟨e, rfl⟩
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_map,
        WiringDiagram.inHom_boxRightUnitor_hom, TypedFinSetHom.sumEmpty_hom_inl, inl_apply,
        map_apply, mapSumIso_inv_inlPort, sumMap_inlPort, id_apply] at h
      have hp : p' = p := (mp X.inp).injective (TypedFinSet.inlPort_injective h.symm)
      subst hp; rfl
    · exact emptyElim e
  · rcases eucPort_cases e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact emptyElim ((mp _).symm e)

private lemma inHom_mapParIso_hom_inlPort (X₁ X₂ : Box EucObj) (p : X₁.inp.ports) :
    inHom (mPar X₁ X₂) (inlPort (mp X₁.inp p)) = inlPort (mp (X₁.inp.sum X₂.inp) (inlPort p)) := by
  have hdrop : inHom (mPar (dropOut X₁) (dropOut X₂)) (inlPort (mp X₁.inp p)) =
      inlPort (mp (X₁.inp.sum X₂.inp) (inlPort p)) := by
    have hnat : WiringDiagram.par (WiringDiagram.map eucCarrier (𝟙 (dropOut X₁)))
          ((fromClosedToDropOut X₂).map eucCarrier) ≫ mPar (dropOut X₁) (dropOut X₂) =
        mPar (dropOut X₁) (Box.closed EucObj) ≫
          (WiringDiagram.par (𝟙 (dropOut X₁)) (fromClosedToDropOut X₂)).map eucCarrier :=
      Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucCarrier)
        (𝟙 (dropOut X₁)) (fromClosedToDropOut X₂)
    have h := congrArg (fun f : ((dropOut X₁).map eucCarrier).par
        ((Box.closed EucObj).map eucCarrier) ⟶ _ ↦ inHom f (inlPort (mp X₁.inp p))) hnat
    simp only [WiringDiagram.inHom_comp, comp_apply, WiringDiagram.inHom_par_inlPort,
      WiringDiagram.inHom_map, WiringDiagram.inHom_id, inl_apply, map_apply, mapSumIso_inv_inlPort,
      sumElim_inlPort, sumMap_inlPort, id_apply, inHom_mapParIso_dropOut_closed X₁ p] at h
    rcases eucPort_cases (inHom (mPar (dropOut X₁) (dropOut X₂)) (inlPort (mp X₁.inp p))) with
      ⟨y, hy⟩ | ⟨e, _⟩
    · rw [hy] at h ⊢; simpa only [sumMap_inlPort, id_apply] using h
    · rcases eucPort_cases e with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> exact emptyElim ((mp _).symm e)
  have hnat : WiringDiagram.par ((toDropOut X₁).map eucCarrier) ((toDropOut X₂).map eucCarrier) ≫
        mPar (dropOut X₁) (dropOut X₂) =
      mPar X₁ X₂ ≫ (WiringDiagram.par (toDropOut X₁) (toDropOut X₂)).map eucCarrier :=
    Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucCarrier) (toDropOut X₁) (toDropOut X₂)
  have h := congrArg (fun f : (X₁.map eucCarrier).par (X₂.map eucCarrier) ⟶ _ ↦
    inHom f (inlPort (mp X₁.inp p))) hnat
  simp only [WiringDiagram.inHom_comp, comp_apply, WiringDiagram.inHom_par_inlPort,
    WiringDiagram.inHom_map, toDropOut, WiringDiagram.inHom_mkHom, inl_apply, map_apply,
    mapSumIso_inv_inlPort, sumMap_inlPort, sumElim_inlPort, id_apply, hdrop] at h
  rcases eucPort_cases (inHom (mPar X₁ X₂) (inlPort (mp X₁.inp p))) with ⟨y, hy⟩ | ⟨w, hw⟩
  · rw [hy] at h ⊢
    obtain ⟨y', rfl⟩ := (mp (X₁.inp.sum X₂.inp)).surjective y
    rcases eucPort_cases y' with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_par_inlPort,
        WiringDiagram.inHom_mkHom, inl_apply, sumMap_inlPort, map_apply, mapSumIso_inv_inlPort,
        id_apply] at h; exact h.symm
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_par_inrPort,
        WiringDiagram.inHom_mkHom, inl_apply, inr_apply, sumMap_inlPort, map_apply,
        mapSumIso_inv_inlPort, id_apply] at h; exact h.symm
  · rw [hw] at h; simp only [sumElim_inrPort, inr_apply] at h
    exact False.elim (inlPort_ne_inrPort h)

private lemma inHom_mapParIso_hom_inrPort (X₁ X₂ : Box EucObj) (q : X₂.inp.ports) :
    inHom (mPar X₁ X₂) (inrPort (mp X₂.inp q)) = inlPort (mp (X₁.inp.sum X₂.inp) (inrPort q)) := by
  have hbr : mPar X₁ X₂ ≫ (WiringDiagram.boxBraiding X₁ X₂).hom.map eucCarrier =
      (WiringDiagram.boxBraiding (X₁.map eucCarrier) (X₂.map eucCarrier)).hom ≫ mPar X₂ X₁ :=
    Functor.LaxBraided.braided (F := Box.mapFunctor eucCarrier) X₁ X₂
  have h := congrArg (fun f : (X₁.map eucCarrier).par (X₂.map eucCarrier) ⟶ _ ↦
    inHom f (inrPort (mp X₂.inp q))) hbr
  simp only [WiringDiagram.inHom_comp, comp_apply, WiringDiagram.inHom_boxBraiding_hom,
    TypedFinSetHom.sumComm_hom_inr, inl_apply, sumElim_inlPort, sumMap_inlPort, id_apply,
    inHom_mapParIso_hom_inlPort X₂ X₁ q] at h
  rcases eucPort_cases (inHom (mPar X₁ X₂) (inrPort (mp X₂.inp q))) with ⟨y, hy⟩ | ⟨w, hw⟩
  · rw [hy] at h ⊢
    obtain ⟨y', rfl⟩ := (mp (X₁.inp.sum X₂.inp)).surjective y
    rcases eucPort_cases y' with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_map,
        WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inl, inl_apply, map_apply,
        mapSumIso_inv_inlPort, sumMap_inlPort, id_apply] at h
      exact False.elim <| inlPort_ne_inrPort <|
        ((mp (X₂.inp.sum X₁.inp)).injective (TypedFinSet.inlPort_injective h)).symm
    · simp only [sumElim_inlPort, comp_apply, WiringDiagram.inHom_map,
        WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inr, inl_apply, map_apply,
        mapSumIso_inv_inlPort, sumMap_inlPort, id_apply] at h
      have h' : q' = q := TypedFinSet.inlPort_injective <|
        (mp (X₂.inp.sum X₁.inp)).injective (TypedFinSet.inlPort_injective h)
      subst h'; rfl
  · rw [hw] at h; simp only [sumElim_inrPort, inr_apply] at h
    exact False.elim (inlPort_ne_inrPort h.symm)

private lemma outHom_mapParIso_dropIn_closed (X : Box EucObj) (q : X.outp.ports) :
    outHom (mPar (dropIn X) (Box.closed EucObj))
      (mp (X.outp.sum (TypedFinSet.empty EucObj)) (inlPort q)) = inlPort (mp X.outp q) := by
  have hru : (WiringDiagram.boxRightUnitor ((dropIn X).map eucCarrier)).hom =
      WiringDiagram.par (𝟙 ((dropIn X).map eucCarrier)) (Box.mapClosedIso eucCarrier).hom ≫
        mPar (dropIn X) (Box.closed EucObj) ≫
        (WiringDiagram.boxRightUnitor (dropIn X)).hom.map eucCarrier :=
    Functor.LaxMonoidal.right_unitality (Box.mapFunctor eucCarrier) (dropIn X)
  have h := congrArg (fun f : ((dropIn X).map eucCarrier).par (Box.closed Type) ⟶ _ ↦
    outHom f (mp X.outp q)) hru
  simp only [WiringDiagram.outHom_boxRightUnitor_hom, TypedFinSetHom.sumEmpty_inv_apply,
    WiringDiagram.outHom_comp, comp_apply, WiringDiagram.outHom_map, map_apply] at h
  rcases eucPort_cases (outHom (mPar (dropIn X) (Box.closed EucObj))
      (mp (X.outp.sum (TypedFinSet.empty EucObj)) (inlPort q))) with ⟨q', hq'⟩ | ⟨e, _⟩
  · rw [hq'] at h ⊢
    simp only [WiringDiagram.outHom_par, sumMap_inlPort, WiringDiagram.outHom_id, id_apply] at h
    exact h.symm
  · exact emptyElim ((mp _).symm e)

private lemma outHom_mapParIso_hom_inlPort (X₁ X₂ : Box EucObj) (q : X₁.outp.ports) :
    outHom (mPar X₁ X₂) (mp (X₁.outp.sum X₂.outp) (inlPort q)) = inlPort (mp X₁.outp q) := by
  have hdrop : outHom (mPar (dropIn X₁) (dropIn X₂)) (mp (X₁.outp.sum X₂.outp) (inlPort q)) =
      inlPort (mp X₁.outp q) := by
    have hnat : WiringDiagram.par (WiringDiagram.map eucCarrier (𝟙 (dropIn X₁)))
          ((fromDropInToClosed X₂).map eucCarrier) ≫ mPar (dropIn X₁) (Box.closed EucObj) =
        mPar (dropIn X₁) (dropIn X₂) ≫
          (WiringDiagram.par (𝟙 (dropIn X₁)) (fromDropInToClosed X₂)).map eucCarrier :=
      Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucCarrier)
        (𝟙 (dropIn X₁)) (fromDropInToClosed X₂)
    have h := congrArg (fun f : _ ⟶ ((dropIn X₁).par (Box.closed EucObj)).map eucCarrier ↦
      outHom f (mp (X₁.outp.sum (TypedFinSet.empty EucObj)) (inlPort q))) hnat
    simp only [WiringDiagram.outHom_comp, comp_apply, WiringDiagram.outHom_map,
      WiringDiagram.outHom_par, sumMap_inlPort, WiringDiagram.outHom_id, id_apply, map_apply,
      outHom_mapParIso_dropIn_closed X₁ q] at h
    exact h.symm
  have hnat : WiringDiagram.par ((fromDropIn X₁).map eucCarrier) ((fromDropIn X₂).map eucCarrier) ≫
        mPar X₁ X₂ =
      mPar (dropIn X₁) (dropIn X₂) ≫
        (WiringDiagram.par (fromDropIn X₁) (fromDropIn X₂)).map eucCarrier :=
    Functor.LaxMonoidal.μ_natural (Box.mapFunctor eucCarrier) (fromDropIn X₁) (fromDropIn X₂)
  have h := congrArg (fun f : _ ⟶ (X₁.par X₂).map eucCarrier ↦
    outHom f (mp (X₁.outp.sum X₂.outp) (inlPort q))) hnat
  simp only [WiringDiagram.outHom_comp, comp_apply, WiringDiagram.outHom_map,
    WiringDiagram.outHom_par, sumMap_inlPort, fromDropIn, WiringDiagram.outHom_mkHom, id_apply,
    map_apply, hdrop] at h
  rcases eucPort_cases (outHom (mPar X₁ X₂) (mp (X₁.outp.sum X₂.outp) (inlPort q))) with
    ⟨q', hq'⟩ | ⟨q', hq'⟩
  · rw [hq'] at h ⊢; obtain ⟨q'', rfl⟩ := (mp X₁.outp).surjective q'
    simp only [sumMap_inlPort, map_apply, id_apply] at h; exact h
  · rw [hq'] at h; obtain ⟨q'', rfl⟩ := (mp X₂.outp).surjective q'
    simp only [sumMap_inrPort, map_apply, id_apply] at h
    exact False.elim (inlPort_ne_inrPort h.symm)

private lemma outHom_mapParIso_hom_inrPort (X₁ X₂ : Box EucObj) (q : X₂.outp.ports) :
    outHom (mPar X₁ X₂) (mp (X₁.outp.sum X₂.outp) (inrPort q)) = inrPort (mp X₂.outp q) := by
  have hbr : mPar X₁ X₂ ≫ (WiringDiagram.boxBraiding X₁ X₂).hom.map eucCarrier =
      (WiringDiagram.boxBraiding (X₁.map eucCarrier) (X₂.map eucCarrier)).hom ≫ mPar X₂ X₁ :=
    Functor.LaxBraided.braided (F := Box.mapFunctor eucCarrier) X₁ X₂
  have h := congrArg (fun f : _ ⟶ (X₂.par X₁).map eucCarrier ↦
    outHom f (mp (X₂.outp.sum X₁.outp) (inlPort q))) hbr
  simpa only [WiringDiagram.outHom_comp, comp_apply, WiringDiagram.outHom_map,
    WiringDiagram.outHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inl, map_apply,
    outHom_mapParIso_hom_inlPort X₂ X₁ q] using h

private lemma voutp_mapParIso_hom {X₁ X₂ : Box EucObj} (x₁ : eucBoxOut X₁) (x₂ : eucBoxOut X₂) :
    voutp (mPar X₁ X₂) (((X₁.map eucCarrier).parOutEquiv (X₂.map eucCarrier)).symm (x₁, x₂)) =
      (eucParOutCLE X₁ X₂).symm (x₁, x₂) := by
  funext q; obtain ⟨q, rfl⟩ := (mp (X₁.outp.sum X₂.outp)).surjective q
  rcases eucPort_cases q with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact (voutp_apply_of_eq (mPar X₁ X₂) _ _ (outHom_mapParIso_hom_inlPort X₁ X₂ q) rfl).trans
      (by rw [Box.parOutEquiv_symm_inlPort]; rfl)
  · exact (voutp_apply_of_eq (mPar X₁ X₂) _ _ (outHom_mapParIso_hom_inrPort X₁ X₂ q) rfl).trans
      (by rw [Box.parOutEquiv_symm_inrPort]; rfl)

private lemma vinp_mapParIso_hom {X₁ X₂ : Box EucObj} (y₁ : eucBoxIn X₁) (y₂ : eucBoxIn X₂)
    (w : ((X₁.map eucCarrier).par (X₂.map eucCarrier)).outVal) :
    vinp (mPar X₁ X₂) ((eucParInCLE X₁ X₂).symm (y₁, y₂), w) =
      ((X₁.map eucCarrier).parInEquiv (X₂.map eucCarrier)).symm (y₁, y₂) := by
  funext p
  rcases eucPort_cases p with ⟨p₁, rfl⟩ | ⟨p₂, rfl⟩
  · obtain ⟨p₁, rfl⟩ := (mp X₁.inp).surjective p₁
    exact (vinp_apply_inlPort (mPar X₁ X₂) _ w _ (inHom_mapParIso_hom_inlPort X₁ X₂ p₁) rfl).trans
      (by rw [eucParInCLE_symm_inlPort, Box.parInEquiv_symm_inlPort]; rfl)
  · obtain ⟨p₂, rfl⟩ := (mp X₂.inp).surjective p₂
    exact (vinp_apply_inlPort (mPar X₁ X₂) _ w _ (inHom_mapParIso_hom_inrPort X₁ X₂ p₂) rfl).trans
      (by rw [eucParInCLE_symm_inrPort, Box.parInEquiv_symm_inrPort]; rfl)

private def eulerApproxUnitIso (ε : ℝ) :
    DiscreteSystem.Iso (DiscreteSystem.unit.{0}.wire (Box.mapClosedIso eucCarrier).hom)
      (ContinuousSystem.unit.eulerApprox ε) where
  equiv :=
    { toFun := fun _ ↦ (0 : eucCarrier ⟨0⟩), invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl, right_inv := fun (s : eucCarrier ⟨0⟩) ↦ Subsingleton.elim _ s }
  readout_eq _ := funext fun e ↦ emptyElim (C := EucObj) e
  update_eq _ _ := Subsingleton.elim (α := eucCarrier ⟨0⟩) _ _

private noncomputable def eulerApproxParIso {X₁ X₂ : Box EucObj} (ε : ℝ)
    (F₁ : ContinuousSystem X₁) (F₂ : ContinuousSystem X₂) :
    DiscreteSystem.Iso
      (((F₁.eulerApprox ε).par (F₂.eulerApprox ε)).wire (mPar X₁ X₂)) ((F₁.par F₂).eulerApprox ε)
    where
  equiv := finAddEquivProd.symm.toEquiv
  readout_eq := fun ⟨s₁, s₂⟩ ↦
    (ContinuousSystem.par_readout_symm F₁ F₂ s₁ s₂).trans
      (voutp_mapParIso_hom (F₁.readout s₁) (F₂.readout s₂)).symm
  update_eq := fun a ⟨s₁, s₂⟩ ↦ by
    let s₁' : eucCarrier F₁.State := s₁; let s₂' : eucCarrier F₂.State := s₂
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := (eucParInCLE X₁ X₂).symm.surjective a
    have hvin := vinp_mapParIso_hom a₁ a₂
      (((F₁.eulerApprox ε).par (F₂.eulerApprox ε)).readout (s₁, s₂))
    have hpar : ((F₁.eulerApprox ε).par (F₂.eulerApprox ε)).update
        (((X₁.map eucCarrier).parInEquiv (X₂.map eucCarrier)).symm (a₁, a₂), (s₁, s₂)) =
        (s₁' + ε • F₁.dynamics (a₁, s₁'), s₂' + ε • F₂.dynamics (a₂, s₂')) :=
      (DiscreteSystem.par_update (F₁.eulerApprox ε) (F₂.eulerApprox ε) _).trans
        (by rw [Equiv.apply_symm_apply]; rfl)
    exact (congrArg (fun d ↦ finAddEquivProd.symm (s₁', s₂') + ε • d)
        (ContinuousSystem.par_dynamics_symm F₁ F₂ a₁ a₂ s₁' s₂')).trans <|
      (by rw [← map_smul, ← map_add]; rfl :
        finAddEquivProd.symm (s₁', s₂') +
          ε • finAddEquivProd.symm (F₁.dynamics (a₁, s₁'), F₂.dynamics (a₂, s₂')) =
        finAddEquivProd.symm (s₁' + ε • F₁.dynamics (a₁, s₁'), s₂' + ε • F₂.dynamics (a₂, s₂')))
      |>.trans <| congrArg finAddEquivProd.symm <| hpar.symm.trans <|
        congrArg (fun x ↦ ((F₁.eulerApprox ε).par (F₂.eulerApprox ε)).update (x, (s₁', s₂')))
          hvin.symm

end MapParIsoProps

/-- Euler `ε`-approximation map `CSQuot X → DSQuot (X.map eucCarrier)`
(Definition 4.25). -/
def appxMap (ε : ℝ) {X : Box EucObj} : CSQuot X → DSQuot (X.map eucCarrier) :=
  CSQuot.lift (fun F ↦ DSQuot.mk (F.eulerApprox ε))
    fun _ _ ⟨e⟩ ↦ DSQuot.sound (e.eulerApprox ε)

@[simp] lemma appxMap_mk (ε : ℝ) {X : Box EucObj} (F : ContinuousSystem X) :
    appxMap ε (CSQuot.mk F) = DSQuot.mk (F.eulerApprox ε) := by rfl

/-- Natural transformation `Appx_ε : CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ DSFunctor`
sending each continuous dynamical system to its Euler `ε`-approximation
(Theorem 4.26). -/
def appxNatTrans (ε : ℝ) : CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ DSFunctor.{0} where
  app _ := ↾fun q ↦ appxMap ε q.down
  naturality _ _ φ := by
    ext ⟨q⟩
    refine CSQuot.ind (fun F ↦ ?_) q
    change appxMap ε (CSQuot.wire φ (CSQuot.mk F)) =
      DSQuot.wire (φ.map eucCarrier) (appxMap ε (CSQuot.mk F))
    rw [CSQuot.wire_mk, appxMap_mk, appxMap_mk, DSQuot.wire_mk]; rfl

lemma appxNatTrans_app (ε : ℝ) (X : Box EucObj) (q : ULift.{1} (CSQuot X)) :
    ((appxNatTrans ε).app X q : DSFunctor.obj (X.map eucCarrier)) = appxMap ε q.down := by rfl

/-- Theorem 4.26: Euler's `ε`-approximation
`appxNatTrans ε : CSFunctor ⟶ Box.mapFunctor eucCarrier ⋙ DSFunctor` is a monoidal natural
transformation for every `ε : ℝ`. -/
instance instIsMonoidalAppxNatTrans (ε : ℝ) : NatTrans.IsMonoidal (appxNatTrans ε) where
  unit := by
    ext u
    change DSQuot.mk (ContinuousSystem.unit.eulerApprox ε) =
      DSQuot.wire (Box.mapClosedIso eucCarrier).hom DSQuot.unit.{0}
    rw [dsQuot_unit_eq, DSQuot.wire_mk]
    exact (DSQuot.sound (eulerApproxUnitIso ε)).symm
  tensor X₁ X₂ := by
    ext ⟨⟨q₁⟩, ⟨q₂⟩⟩
    refine CSQuot.ind (fun F₁ ↦ CSQuot.ind (fun F₂ ↦ ?_) q₂) q₁
    change DSQuot.mk ((F₁.par F₂).eulerApprox ε) =
      DSQuot.wire (Box.mapParIso eucCarrier X₁ X₂).hom
        (DSQuot.par (DSQuot.mk (F₁.eulerApprox ε)) (DSQuot.mk (F₂.eulerApprox ε)))
    rw [DSQuot.par_mk, DSQuot.wire_mk]
    exact (DSQuot.sound (eulerApproxParIso ε F₁ F₂)).symm

/-- Theorem 4.26 specialized to `0 < ε`: Euler's
`ε`-approximation is a monoidal natural transformation of wiring-diagram algebras and preserves
all steady-state sets. -/
theorem appxNatTrans_isMonoidal_and_preserves_steadyStates {ε : ℝ} (hε : 0 < ε) :
    NatTrans.IsMonoidal (appxNatTrans ε) ∧
      ∀ {X : Box EucObj} (F : ContinuousSystem X) (a : eucBoxIn X) (b : eucBoxOut X),
        (F.eulerApprox ε).steadyStateSet a b = F.steadyStateSet a b :=
  ⟨instIsMonoidalAppxNatTrans ε, fun F a b ↦ F.steadyStateSet_eulerApprox_of_pos hε a b⟩

end Papers.arxiv_1512_00802
