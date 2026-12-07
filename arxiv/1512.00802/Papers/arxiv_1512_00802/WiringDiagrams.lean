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

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Papers.arxiv_1512_00802.TypedFinSet

/-!
# The Symmetric Monoidal Category of Wiring Diagrams

Formalizes Section 3.3 of David I. Spivak, *The steady states of coupled dynamical systems compose
according to matrix arithmetic* (`arXiv:1512.00802v2`):

1. **Boxes** (`Box`, `Box.closed`, `Box.par`, `Box.map`): pairs `(inp, outp)` of `C`-typed finite
   sets, with closed box `□`, parallel sum `⊞`, and pushforward along maps `C → D`.
2. **Wiring diagrams** (`WiringDiagram`, `instCategoryBox`, `instMonoidalCategoryBox`,
   `instSymmetricCategoryBox`): morphisms `φ : X ⟶ Y` given by typed port assignments
   `inHom φ : X.inp ⟶ Y.inp + X.outp` and `outHom φ : Y.outp ⟶ X.outp`, composition `φ ≫ ψ`,
   parallel tensor `φ₁ ⊗ₘ φ₂`, symmetric monoidal coherence, and symmetric monoidal pushforward
   `Box.mapFunctor`.

## Main declarations

- `Papers.arxiv_1512_00802.Box`, `Papers.arxiv_1512_00802.WiringDiagram`
- `Papers.arxiv_1512_00802.instCategoryBox`, `Papers.arxiv_1512_00802.instMonoidalCategoryBox`
- `Papers.arxiv_1512_00802.instSymmetricCategoryBox`
- `Papers.arxiv_1512_00802.Box.mapFunctor`
- `Papers.arxiv_1512_00802.Box.instLaxMonoidalMapFunctor`
- `Papers.arxiv_1512_00802.Box.instLaxBraidedMapFunctor`

## Source correspondence

- Definition 3.6 (`DS--Invariant.tex:1434-1447`): `Box`, `Box.closed`, `Box.par`.
- Definition 3.8, Definition 3.10 (`DS--Invariant.tex:1457-1473`,
  `1626-1655`): `WiringDiagram`, `instCategoryBox`, `instMonoidalCategoryBox`,
  `instSymmetricCategoryBox`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w

/-! ### 1. Boxes (Definition 3.6) -/

/-- A `C`-box `X = (X.inp, X.outp)` is an ordered pair of `C`-typed finite sets of input and
output ports (Definition 3.6). -/
structure Box (C : Type u) where
  /-- Input typed finite set. -/
  inp : TypedFinSet C
  /-- Output typed finite set. -/
  outp : TypedFinSet C

namespace Box

variable {C : Type u} {D : Type v}

/-- The closed box `□ = (0, 0)` (Definition 3.6). -/
abbrev closed (C : Type u) : Box C where
  inp := TypedFinSet.empty C
  outp := TypedFinSet.empty C

/-- Parallel composition `X₁ ⊞ X₂` of two boxes (Definition 3.6). -/
abbrev par (X₁ X₂ : Box C) : Box C where
  inp := X₁.inp.sum X₂.inp
  outp := X₁.outp.sum X₂.outp

/-- A box with a single input port of type `A` and a single output port of type `B`. -/
abbrev ofSingle (A B : C) : Box C where
  inp := TypedFinSet.ofSingle A
  outp := TypedFinSet.ofSingle B

/-- Pushforward of a box along `F : C → D`. -/
abbrev map (F : C → D) (X : Box C) : Box D where
  inp := X.inp.map F
  outp := X.outp.map F

/-- Dependent product of inputs of a `Type`-box. -/
abbrev inVal (X : Box (Type w)) : Type w := TypeProd X.inp

/-- Dependent product of outputs of a `Type`-box. -/
abbrev outVal (X : Box (Type w)) : Type w := TypeProd X.outp

/-- Equivalence `(X₁ ⊞ X₂).inVal ≃ X₁.inVal × X₂.inVal`. -/
def parInEquiv (X₁ X₂ : Box (Type w)) : (par X₁ X₂).inVal ≃ X₁.inVal × X₂.inVal :=
  typeProdSumEquiv X₁.inp X₂.inp

/-- Equivalence `(X₁ ⊞ X₂).outVal ≃ X₁.outVal × X₂.outVal`. -/
def parOutEquiv (X₁ X₂ : Box (Type w)) : (par X₁ X₂).outVal ≃ X₁.outVal × X₂.outVal :=
  typeProdSumEquiv X₁.outp X₂.outp

@[simp]
lemma parInEquiv_apply_fst (X₁ X₂ : Box (Type w)) (x : (par X₁ X₂).inVal) :
    (parInEquiv X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) :=
  typeProdSumEquiv_apply_fst X₁.inp X₂.inp x

@[simp]
lemma parInEquiv_apply_snd (X₁ X₂ : Box (Type w)) (x : (par X₁ X₂).inVal) :
    (parInEquiv X₁ X₂ x).2 = fun p ↦ x (TypedFinSet.inrPort p) :=
  typeProdSumEquiv_apply_snd X₁.inp X₂.inp x

@[simp]
lemma parInEquiv_symm_inlPort (X₁ X₂ : Box (Type w)) (x₁ : X₁.inVal) (x₂ : X₂.inVal)
    (p : X₁.inp.ports) :
    (parInEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inlPort p) = x₁ p :=
  typeProdSumEquiv_symm_inlPort X₁.inp X₂.inp x₁ x₂ p

@[simp]
lemma parInEquiv_symm_inrPort (X₁ X₂ : Box (Type w)) (x₁ : X₁.inVal) (x₂ : X₂.inVal)
    (p : X₂.inp.ports) :
    (parInEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inrPort p) = x₂ p :=
  typeProdSumEquiv_symm_inrPort X₁.inp X₂.inp x₁ x₂ p

@[simp]
lemma parOutEquiv_apply_fst (X₁ X₂ : Box (Type w)) (x : (par X₁ X₂).outVal) :
    (parOutEquiv X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) :=
  typeProdSumEquiv_apply_fst X₁.outp X₂.outp x

@[simp]
lemma parOutEquiv_apply_snd (X₁ X₂ : Box (Type w)) (x : (par X₁ X₂).outVal) :
    (parOutEquiv X₁ X₂ x).2 = fun p ↦ x (TypedFinSet.inrPort p) :=
  typeProdSumEquiv_apply_snd X₁.outp X₂.outp x

@[simp]
lemma parOutEquiv_symm_inlPort (X₁ X₂ : Box (Type w)) (x₁ : X₁.outVal) (x₂ : X₂.outVal)
    (p : X₁.outp.ports) :
    (parOutEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inlPort p) = x₁ p :=
  typeProdSumEquiv_symm_inlPort X₁.outp X₂.outp x₁ x₂ p

@[simp]
lemma parOutEquiv_symm_inrPort (X₁ X₂ : Box (Type w)) (x₁ : X₁.outVal) (x₂ : X₂.outVal)
    (p : X₂.outp.ports) :
    (parOutEquiv X₁ X₂).symm (x₁, x₂) (TypedFinSet.inrPort p) = x₂ p :=
  typeProdSumEquiv_symm_inrPort X₁.outp X₂.outp x₁ x₂ p

end Box

/-! ### 2. Wiring Diagrams and Category `W_C` (Definitions 3.8, 3.10) -/

/-- A wiring diagram `φ : X ⟶ Y` consists of typed functions `inMap : X.inp ⟶ Y.inp + X.outp`
and `outMap : Y.outp ⟶ X.outp` (Definition 3.8, Eq. (14)). -/
@[ext]
structure WiringDiagram {C : Type u} (X Y : Box C) where
  /-- Assignment of each inner input port to either an outer input or an inner output. -/
  inMap : X.inp ⟶ Y.inp.sum X.outp
  /-- Assignment of each outer output port to an inner output port. -/
  outMap : Y.outp ⟶ X.outp

/-- Category `W_C` of `C`-boxes and wiring diagrams (Definition 3.10). -/
instance instCategoryBox {C : Type u} : Category (Box C) where
  Hom := WiringDiagram
  id X :=
    { inMap := TypedFinSetHom.inl X.inp X.outp
      outMap := 𝟙 X.outp }
  comp {X Y Z} φ ψ :=
    { inMap := φ.inMap ≫
        TypedFinSetHom.sumElim
          (ψ.inMap ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) φ.outMap)
          (TypedFinSetHom.inr Z.inp X.outp)
      outMap := ψ.outMap ≫ φ.outMap }
  id_comp {X Y} φ := by
    apply WiringDiagram.ext
    · ext p
      simp only [TypedFinSetHom.comp_apply, TypedFinSetHom.inl_apply,
        TypedFinSetHom.sumElim_inlPort]
      refine TypedFinSet.sumCases
        (motive := fun x ↦ TypedFinSetHom.sumMap (𝟙 Y.inp) (𝟙 X.outp) x = x)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (φ.inMap p)
    · ext q
      simp
  comp_id {X Y} φ := by
    apply WiringDiagram.ext
    · ext p
      simp only [TypedFinSetHom.comp_apply]
      refine TypedFinSet.sumCases
        (motive := fun x ↦ TypedFinSetHom.sumElim
          (TypedFinSetHom.inl Y.inp Y.outp ≫ TypedFinSetHom.sumMap (𝟙 Y.inp) φ.outMap)
          (TypedFinSetHom.inr Y.inp X.outp) x = x)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (φ.inMap p)
    · ext q
      simp
  assoc {W X Y Z} φ ψ χ := by
    apply WiringDiagram.ext
    · ext p
      simp only [TypedFinSetHom.comp_apply]
      refine TypedFinSet.sumCases
        (motive := fun x ↦
          TypedFinSetHom.sumElim
            (χ.inMap ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) (ψ.outMap ≫ φ.outMap))
            (TypedFinSetHom.inr Z.inp W.outp)
            (TypedFinSetHom.sumElim
              (ψ.inMap ≫ TypedFinSetHom.sumMap (𝟙 Y.inp) φ.outMap)
              (TypedFinSetHom.inr Y.inp W.outp) x) =
          TypedFinSetHom.sumElim
            ((ψ.inMap ≫ TypedFinSetHom.sumElim
              (χ.inMap ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) ψ.outMap)
              (TypedFinSetHom.inr Z.inp X.outp)) ≫
              TypedFinSetHom.sumMap (𝟙 Z.inp) φ.outMap)
            (TypedFinSetHom.inr Z.inp W.outp) x) ?_ (fun _ ↦ by simp) (φ.inMap p)
      intro y
      simp only [TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.comp_apply]
      refine TypedFinSet.sumCases
        (motive := fun z ↦
          TypedFinSetHom.sumElim
            (χ.inMap ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) (ψ.outMap ≫ φ.outMap))
            (TypedFinSetHom.inr Z.inp W.outp)
            (TypedFinSetHom.sumMap (𝟙 Y.inp) φ.outMap z) =
          TypedFinSetHom.sumMap (𝟙 Z.inp) φ.outMap
            (TypedFinSetHom.sumElim
              (χ.inMap ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) ψ.outMap)
              (TypedFinSetHom.inr Z.inp X.outp) z)) ?_ (fun _ ↦ by simp) (ψ.inMap y)
      intro z
      simp only [TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.id_apply,
        TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.comp_apply]
      refine TypedFinSet.sumCases
        (motive := fun w ↦
          TypedFinSetHom.sumMap (𝟙 Z.inp) (ψ.outMap ≫ φ.outMap) w =
          TypedFinSetHom.sumMap (𝟙 Z.inp) φ.outMap
            (TypedFinSetHom.sumMap (𝟙 Z.inp) ψ.outMap w))
        (fun _ ↦ by simp) (fun _ ↦ by simp) (χ.inMap z)
    · ext q
      simp

namespace WiringDiagram

variable {C : Type u} {D : Type v}

/-- Construct a morphism `X ⟶ Y` in `Box C` from `inMap` and `outMap`. -/
def mkHom {X Y : Box C} (inMap : X.inp ⟶ Y.inp.sum X.outp) (outMap : Y.outp ⟶ X.outp) : X ⟶ Y :=
  ⟨inMap, outMap⟩

/-- Input wiring map `inHom φ : X.inp ⟶ Y.inp + X.outp` of a morphism `φ : X ⟶ Y`. -/
def inHom {X Y : Box C} (φ : X ⟶ Y) : X.inp ⟶ Y.inp.sum X.outp :=
  φ.inMap

/-- Output wiring map `outHom φ : Y.outp ⟶ X.outp` of a morphism `φ : X ⟶ Y`. -/
def outHom {X Y : Box C} (φ : X ⟶ Y) : Y.outp ⟶ X.outp :=
  φ.outMap

@[simp]
lemma inHom_mkHom {X Y : Box C} (f : X.inp ⟶ Y.inp.sum X.outp) (g : Y.outp ⟶ X.outp) :
    inHom (mkHom f g) = f := by rfl

@[simp]
lemma outHom_mkHom {X Y : Box C} (f : X.inp ⟶ Y.inp.sum X.outp) (g : Y.outp ⟶ X.outp) :
    outHom (mkHom f g) = g := by rfl

@[ext]
lemma hom_ext {X Y : Box C} {φ ψ : X ⟶ Y}
    (hIn : inHom φ = inHom ψ) (hOut : outHom φ = outHom ψ) : φ = ψ :=
  WiringDiagram.ext hIn hOut

@[simp]
lemma inHom_id (X : Box C) : inHom (𝟙 X) = TypedFinSetHom.inl X.inp X.outp := by rfl

@[simp]
lemma outHom_id (X : Box C) : outHom (𝟙 X) = 𝟙 X.outp := by rfl

@[simp]
lemma outHom_comp {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    outHom (φ ≫ ψ) = outHom ψ ≫ outHom φ := by rfl

@[simp]
lemma inHom_comp {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    inHom (φ ≫ ψ) = inHom φ ≫
      TypedFinSetHom.sumElim
        (inHom ψ ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) (outHom φ))
        (TypedFinSetHom.inr Z.inp X.outp) := by rfl

/-- Agreement of wiring diagram composition with the categorical composition diagram in
Definition 3.10. -/
lemma inHom_comp_eq_diagram {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    inHom (φ ≫ ψ) =
      inHom φ ≫
        TypedFinSetHom.sumMap (inHom ψ) (𝟙 X.outp) ≫
          (TypedFinSetHom.sumAssoc Z.inp Y.outp X.outp).hom ≫
            TypedFinSetHom.sumMap (𝟙 Z.inp)
              (TypedFinSetHom.sumMap (outHom φ) (𝟙 X.outp) ≫ TypedFinSetHom.codiag X.outp) := by
  ext p
  rw [inHom_comp]
  simp only [TypedFinSetHom.comp_apply]
  refine TypedFinSet.sumCases
    (motive := fun x ↦
      TypedFinSetHom.sumElim (inHom ψ ≫ TypedFinSetHom.sumMap (𝟙 Z.inp) (outHom φ))
        (TypedFinSetHom.inr Z.inp X.outp) x =
      TypedFinSetHom.sumMap (𝟙 Z.inp)
        (TypedFinSetHom.sumMap (outHom φ) (𝟙 X.outp) ≫ TypedFinSetHom.codiag X.outp)
        ((TypedFinSetHom.sumAssoc Z.inp Y.outp X.outp).hom
          (TypedFinSetHom.sumMap (inHom ψ) (𝟙 X.outp) x))) ?_ (fun _ ↦ by simp) (inHom φ p)
  intro y
  simp only [TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.comp_apply,
    TypedFinSetHom.sumMap_inlPort]
  refine TypedFinSet.sumCases
    (motive := fun z ↦
      TypedFinSetHom.sumMap (𝟙 Z.inp) (outHom φ) z =
      TypedFinSetHom.sumMap (𝟙 Z.inp)
        (TypedFinSetHom.sumMap (outHom φ) (𝟙 X.outp) ≫ TypedFinSetHom.codiag X.outp)
        ((TypedFinSetHom.sumAssoc Z.inp Y.outp X.outp).hom (TypedFinSet.inlPort z)))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (inHom ψ y)

/-- Parallel composition `φ₁ ⊞ φ₂ : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂` of wiring diagrams. -/
def par {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) :
    X₁.par X₂ ⟶ Y₁.par Y₂ :=
  mkHom
    (TypedFinSetHom.sumMap (inHom φ₁) (inHom φ₂) ≫
      TypedFinSetHom.sumElim
        (TypedFinSetHom.sumMap
          (TypedFinSetHom.inl Y₁.inp Y₂.inp)
          (TypedFinSetHom.inl X₁.outp X₂.outp))
        (TypedFinSetHom.sumMap
          (TypedFinSetHom.inr Y₁.inp Y₂.inp)
          (TypedFinSetHom.inr X₁.outp X₂.outp)))
    (TypedFinSetHom.sumMap (outHom φ₁) (outHom φ₂))

@[simp]
lemma outHom_par {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) :
    outHom (par φ₁ φ₂) = TypedFinSetHom.sumMap (outHom φ₁) (outHom φ₂) := by rfl

@[simp]
lemma inHom_par_inlPort {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (p : X₁.inp.ports) :
    inHom (par φ₁ φ₂) (TypedFinSet.inlPort p) =
      TypedFinSetHom.sumMap
        (TypedFinSetHom.inl Y₁.inp Y₂.inp)
        (TypedFinSetHom.inl X₁.outp X₂.outp) (inHom φ₁ p) := by
  simp [par]

@[simp]
lemma inHom_par_inrPort {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (p : X₂.inp.ports) :
    inHom (par φ₁ φ₂) (TypedFinSet.inrPort p) =
      TypedFinSetHom.sumMap
        (TypedFinSetHom.inr Y₁.inp Y₂.inp)
        (TypedFinSetHom.inr X₁.outp X₂.outp) (inHom φ₂ p) := by
  simp [par]

/-- Lift a pair of typed-finite-set isomorphisms on input and output ports to an isomorphism
of boxes. -/
def isoOfTypedIso {X Y : Box C} (eIn : X.inp ≅ Y.inp) (eOut : Y.outp ≅ X.outp) : X ≅ Y where
  hom := mkHom (eIn.hom ≫ TypedFinSetHom.inl Y.inp X.outp) eOut.hom
  inv := mkHom (eIn.inv ≫ TypedFinSetHom.inl X.inp Y.outp) eOut.inv
  hom_inv_id := by
    apply hom_ext
    · ext p; simp
    · ext q; simp
  inv_hom_id := by
    apply hom_ext
    · ext q; simp
    · ext p; simp

@[simp]
lemma inHom_isoOfTypedIso_hom {X Y : Box C} (eIn : X.inp ≅ Y.inp) (eOut : Y.outp ≅ X.outp) :
    inHom (isoOfTypedIso eIn eOut).hom = eIn.hom ≫ TypedFinSetHom.inl Y.inp X.outp := by rfl

@[simp]
lemma outHom_isoOfTypedIso_hom {X Y : Box C} (eIn : X.inp ≅ Y.inp) (eOut : Y.outp ≅ X.outp) :
    outHom (isoOfTypedIso eIn eOut).hom = eOut.hom := by rfl

@[simp]
lemma inHom_isoOfTypedIso_inv {X Y : Box C} (eIn : X.inp ≅ Y.inp) (eOut : Y.outp ≅ X.outp) :
    inHom (isoOfTypedIso eIn eOut).inv = eIn.inv ≫ TypedFinSetHom.inl X.inp Y.outp := by rfl

@[simp]
lemma outHom_isoOfTypedIso_inv {X Y : Box C} (eIn : X.inp ≅ Y.inp) (eOut : Y.outp ≅ X.outp) :
    outHom (isoOfTypedIso eIn eOut).inv = eOut.inv := by rfl

lemma par_id_id (X₁ X₂ : Box C) : par (𝟙 X₁) (𝟙 X₂) = 𝟙 (X₁.par X₂) := by
  apply hom_ext
  · ext x
    refine TypedFinSet.sumCases
      (motive := fun x ↦ inHom (par (𝟙 X₁) (𝟙 X₂)) x = inHom (𝟙 (X₁.par X₂)) x)
      (fun _ ↦ by simp) (fun _ ↦ by simp) x
  · ext x
    refine TypedFinSet.sumCases
      (motive := fun x ↦ outHom (par (𝟙 X₁) (𝟙 X₂)) x = outHom (𝟙 (X₁.par X₂)) x)
      (fun _ ↦ by simp) (fun _ ↦ by simp) x

lemma par_comp_par {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Box C}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (ψ₁ : Y₁ ⟶ Z₁) (ψ₂ : Y₂ ⟶ Z₂) :
    par φ₁ φ₂ ≫ par ψ₁ ψ₂ = par (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂) := by
  apply hom_ext
  · ext x
    refine TypedFinSet.sumCases
      (motive := fun x ↦ inHom (par φ₁ φ₂ ≫ par ψ₁ ψ₂) x = inHom (par (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂)) x)
      ?_ ?_ x
    · intro p
      simp only [inHom_comp, TypedFinSetHom.comp_apply, inHom_par_inlPort]
      refine TypedFinSet.sumCases
        (motive := fun y ↦
          TypedFinSetHom.sumElim
            (inHom (par ψ₁ ψ₂) ≫ TypedFinSetHom.sumMap (𝟙 (Z₁.par Z₂).inp) (outHom (par φ₁ φ₂)))
            (TypedFinSetHom.inr (Z₁.par Z₂).inp (X₁.par X₂).outp)
            (TypedFinSetHom.sumMap (TypedFinSetHom.inl Y₁.inp Y₂.inp)
              (TypedFinSetHom.inl X₁.outp X₂.outp) y) =
          TypedFinSetHom.sumMap (TypedFinSetHom.inl Z₁.inp Z₂.inp)
            (TypedFinSetHom.inl X₁.outp X₂.outp)
            (TypedFinSetHom.sumElim
              (inHom ψ₁ ≫ TypedFinSetHom.sumMap (𝟙 Z₁.inp) (outHom φ₁))
              (TypedFinSetHom.inr Z₁.inp X₁.outp) y)) ?_ (fun _ ↦ by simp) (inHom φ₁ p)
      intro y
      simp only [TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.inl_apply,
        TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.comp_apply, inHom_par_inlPort]
      refine TypedFinSet.sumCases
        (motive := fun z ↦
          TypedFinSetHom.sumMap (𝟙 (Z₁.par Z₂).inp) (outHom (par φ₁ φ₂))
            (TypedFinSetHom.sumMap (TypedFinSetHom.inl Z₁.inp Z₂.inp)
              (TypedFinSetHom.inl Y₁.outp Y₂.outp) z) =
          TypedFinSetHom.sumMap (TypedFinSetHom.inl Z₁.inp Z₂.inp)
            (TypedFinSetHom.inl X₁.outp X₂.outp)
            (TypedFinSetHom.sumMap (𝟙 Z₁.inp) (outHom φ₁) z))
        (fun _ ↦ by simp) (fun _ ↦ by simp) (inHom ψ₁ y)
    · intro p
      simp only [inHom_comp, TypedFinSetHom.comp_apply, inHom_par_inrPort]
      refine TypedFinSet.sumCases
        (motive := fun y ↦
          TypedFinSetHom.sumElim
            (inHom (par ψ₁ ψ₂) ≫ TypedFinSetHom.sumMap (𝟙 (Z₁.par Z₂).inp) (outHom (par φ₁ φ₂)))
            (TypedFinSetHom.inr (Z₁.par Z₂).inp (X₁.par X₂).outp)
            (TypedFinSetHom.sumMap (TypedFinSetHom.inr Y₁.inp Y₂.inp)
              (TypedFinSetHom.inr X₁.outp X₂.outp) y) =
          TypedFinSetHom.sumMap (TypedFinSetHom.inr Z₁.inp Z₂.inp)
            (TypedFinSetHom.inr X₁.outp X₂.outp)
            (TypedFinSetHom.sumElim
              (inHom ψ₂ ≫ TypedFinSetHom.sumMap (𝟙 Z₂.inp) (outHom φ₂))
              (TypedFinSetHom.inr Z₂.inp X₂.outp) y)) ?_ (fun _ ↦ by simp) (inHom φ₂ p)
      intro y
      simp only [TypedFinSetHom.sumMap_inlPort, TypedFinSetHom.inr_apply,
        TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.comp_apply, inHom_par_inrPort]
      refine TypedFinSet.sumCases
        (motive := fun z ↦
          TypedFinSetHom.sumMap (𝟙 (Z₁.par Z₂).inp) (outHom (par φ₁ φ₂))
            (TypedFinSetHom.sumMap (TypedFinSetHom.inr Z₁.inp Z₂.inp)
              (TypedFinSetHom.inr Y₁.outp Y₂.outp) z) =
          TypedFinSetHom.sumMap (TypedFinSetHom.inr Z₁.inp Z₂.inp)
            (TypedFinSetHom.inr X₁.outp X₂.outp)
            (TypedFinSetHom.sumMap (𝟙 Z₂.inp) (outHom φ₂) z))
        (fun _ ↦ by simp) (fun _ ↦ by simp) (inHom ψ₂ y)
  · ext x
    refine TypedFinSet.sumCases
      (motive := fun x ↦ outHom (par φ₁ φ₂ ≫ par ψ₁ ψ₂) x = outHom (par (φ₁ ≫ ψ₁) (φ₂ ≫ ψ₂)) x)
      (fun _ ↦ by simp) (fun _ ↦ by simp) x

/-- Associator isomorphism `(X ⊞ Y) ⊞ Z ≅ X ⊞ (Y ⊞ Z)` in `W_C`. -/
def boxAssoc (X Y Z : Box C) : (X.par Y).par Z ≅ X.par (Y.par Z) :=
  isoOfTypedIso
    (TypedFinSetHom.sumAssoc X.inp Y.inp Z.inp)
    (TypedFinSetHom.sumAssoc X.outp Y.outp Z.outp).symm

/-- Left unitor isomorphism `□ ⊞ X ≅ X` in `W_C`. -/
def boxLeftUnitor (X : Box C) : (Box.closed C).par X ≅ X :=
  isoOfTypedIso
    (TypedFinSetHom.emptySum X.inp)
    (TypedFinSetHom.emptySum X.outp).symm

/-- Right unitor isomorphism `X ⊞ □ ≅ X` in `W_C`. -/
def boxRightUnitor (X : Box C) : X.par (Box.closed C) ≅ X :=
  isoOfTypedIso
    (TypedFinSetHom.sumEmpty X.inp)
    (TypedFinSetHom.sumEmpty X.outp).symm

/-- Braiding isomorphism `X ⊞ Y ≅ Y ⊞ X` in `W_C`. -/
def boxBraiding (X Y : Box C) : X.par Y ≅ Y.par X :=
  isoOfTypedIso
    (TypedFinSetHom.sumComm X.inp Y.inp)
    (TypedFinSetHom.sumComm Y.outp X.outp)

@[simp]
lemma inHom_boxAssoc_hom (X Y Z : Box C) :
    inHom (boxAssoc X Y Z).hom =
      (TypedFinSetHom.sumAssoc X.inp Y.inp Z.inp).hom ≫
        TypedFinSetHom.inl (X.par (Y.par Z)).inp ((X.par Y).par Z).outp := by rfl

@[simp]
lemma outHom_boxAssoc_hom (X Y Z : Box C) :
    outHom (boxAssoc X Y Z).hom = (TypedFinSetHom.sumAssoc X.outp Y.outp Z.outp).inv := by rfl

@[simp]
lemma inHom_boxAssoc_inv (X Y Z : Box C) :
    inHom (boxAssoc X Y Z).inv =
      (TypedFinSetHom.sumAssoc X.inp Y.inp Z.inp).inv ≫
        TypedFinSetHom.inl ((X.par Y).par Z).inp (X.par (Y.par Z)).outp := by rfl

@[simp]
lemma outHom_boxAssoc_inv (X Y Z : Box C) :
    outHom (boxAssoc X Y Z).inv = (TypedFinSetHom.sumAssoc X.outp Y.outp Z.outp).hom := by rfl

@[simp]
lemma inHom_boxLeftUnitor_hom (X : Box C) :
    inHom (boxLeftUnitor X).hom =
      (TypedFinSetHom.emptySum X.inp).hom ≫
        TypedFinSetHom.inl X.inp ((Box.closed C).par X).outp := by rfl

@[simp]
lemma outHom_boxLeftUnitor_hom (X : Box C) :
    outHom (boxLeftUnitor X).hom = (TypedFinSetHom.emptySum X.outp).inv := by rfl

@[simp]
lemma inHom_boxRightUnitor_hom (X : Box C) :
    inHom (boxRightUnitor X).hom =
      (TypedFinSetHom.sumEmpty X.inp).hom ≫
        TypedFinSetHom.inl X.inp (X.par (Box.closed C)).outp := by rfl

@[simp]
lemma outHom_boxRightUnitor_hom (X : Box C) :
    outHom (boxRightUnitor X).hom = (TypedFinSetHom.sumEmpty X.outp).inv := by rfl

@[simp]
lemma inHom_boxBraiding_hom (X Y : Box C) :
    inHom (boxBraiding X Y).hom =
      (TypedFinSetHom.sumComm X.inp Y.inp).hom ≫
        TypedFinSetHom.inl (Y.par X).inp (X.par Y).outp := by rfl

@[simp]
lemma outHom_boxBraiding_hom (X Y : Box C) :
    outHom (boxBraiding X Y).hom = (TypedFinSetHom.sumComm Y.outp X.outp).hom := by rfl

/-- Pushforward of a wiring diagram along `F : C → D`. -/
def map (F : C → D) {X Y : Box C} (φ : X ⟶ Y) : X.map F ⟶ Y.map F :=
  mkHom
    (TypedFinSetHom.map F (inHom φ) ≫ (TypedFinSetHom.mapSumIso F Y.inp X.outp).inv)
    (TypedFinSetHom.map F (outHom φ))

@[simp]
lemma inHom_map (F : C → D) {X Y : Box C} (φ : X ⟶ Y) :
    inHom (map F φ) =
      TypedFinSetHom.map F (inHom φ) ≫ (TypedFinSetHom.mapSumIso F Y.inp X.outp).inv := by rfl

@[simp]
lemma outHom_map (F : C → D) {X Y : Box C} (φ : X ⟶ Y) :
    outHom (map F φ) = TypedFinSetHom.map F (outHom φ) := by rfl

end WiringDiagram

/-! ### 3. Symmetric Monoidal Structure on `Box C` -/

/-- Monoidal structure data `(□, ⊞)` on `Box C` (Definitions 3.6, 3.10). -/
instance instMonoidalCategoryStructBox {C : Type u} :
    MonoidalCategoryStruct (Box C) where
  tensorObj := Box.par
  whiskerLeft X {_ _} f := WiringDiagram.par (𝟙 X) f
  whiskerRight f Y := WiringDiagram.par f (𝟙 Y)
  tensorHom f g := WiringDiagram.par f g
  tensorUnit := Box.closed C
  associator := WiringDiagram.boxAssoc
  leftUnitor := WiringDiagram.boxLeftUnitor
  rightUnitor := WiringDiagram.boxRightUnitor

namespace Box

variable {C : Type u}

@[simp]
lemma monoidal_tensorObj (X Y : Box C) : X ⊗ Y = X.par Y := rfl

@[simp]
lemma monoidal_tensorUnit : (𝟙_ (Box C)) = Box.closed C := rfl

@[simp]
lemma monoidal_tensorHom {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) :
    φ₁ ⊗ₘ φ₂ = WiringDiagram.par φ₁ φ₂ := rfl

@[simp]
lemma monoidal_whiskerLeft (X : Box C) {Y₁ Y₂ : Box C} (φ : Y₁ ⟶ Y₂) :
    X ◁ φ = WiringDiagram.par (𝟙 X) φ := rfl

@[simp]
lemma monoidal_whiskerRight {X₁ X₂ : Box C} (φ : X₁ ⟶ X₂) (Y : Box C) :
    φ ▷ Y = WiringDiagram.par φ (𝟙 Y) := rfl

@[simp]
lemma monoidal_associator (X Y Z : Box C) : α_ X Y Z = WiringDiagram.boxAssoc X Y Z := rfl

@[simp]
lemma monoidal_leftUnitor (X : Box C) : λ_ X = WiringDiagram.boxLeftUnitor X := rfl

@[simp]
lemma monoidal_rightUnitor (X : Box C) : ρ_ X = WiringDiagram.boxRightUnitor X := rfl

end Box

private lemma sumCases_eq {C : Type u} {P Q : TypedFinSet C} {α : Sort*}
    {f g : (P.sum Q).ports → α}
    (hl : ∀ p, f (TypedFinSet.inlPort p) = g (TypedFinSet.inlPort p))
    (hr : ∀ q, f (TypedFinSet.inrPort q) = g (TypedFinSet.inrPort q)) :
    ∀ x, f x = g x :=
  TypedFinSet.sumCases hl hr

private lemma sumPort_cases {C : Type u} {P Q : TypedFinSet C} (x : (P.sum Q).ports) :
    (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q) :=
  TypedFinSet.sumCases
    (motive := fun x ↦ (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

/-- Monoidal category `(□, ⊞)` on `Box C` (Definition 3.10). -/
instance instMonoidalCategoryBox {C : Type u} : MonoidalCategory (Box C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := WiringDiagram.par_id_id)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := WiringDiagram.par_comp_par)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      apply WiringDiagram.hom_ext
      · ext x
        refine sumCases_eq (sumCases_eq ?_ ?_) ?_ x
        · intro p
          simp only [Box.monoidal_associator, Box.monoidal_tensorHom, Box.monoidal_tensorObj,
            WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inlPort,
            WiringDiagram.inHom_boxAssoc_hom, TypedFinSetHom.sumAssoc_hom_inl_inl,
            TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort]
          rcases sumPort_cases (WiringDiagram.inHom f₁ p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
        · intro p
          simp only [Box.monoidal_associator, Box.monoidal_tensorHom, Box.monoidal_tensorObj,
            WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inlPort,
            WiringDiagram.inHom_par_inrPort, WiringDiagram.inHom_boxAssoc_hom,
            TypedFinSetHom.sumAssoc_hom_inl_inr, TypedFinSetHom.inl_apply,
            TypedFinSetHom.sumElim_inlPort]
          rcases sumPort_cases (WiringDiagram.inHom f₂ p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
        · intro p
          simp only [Box.monoidal_associator, Box.monoidal_tensorHom, Box.monoidal_tensorObj,
            WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inrPort,
            WiringDiagram.inHom_boxAssoc_hom, TypedFinSetHom.sumAssoc_hom_inr,
            TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort]
          rcases sumPort_cases (WiringDiagram.inHom f₃ p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      · ext x
        exact sumCases_eq (fun _ ↦ by simp) (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp)) x)
    (leftUnitor_naturality := fun {X Y} f ↦ by
      apply WiringDiagram.hom_ext
      · ext x
        refine sumCases_eq (fun e ↦ TypedFinSet.emptyElim e) (fun p ↦ ?_) x
        simp only [Box.monoidal_leftUnitor, Box.monoidal_tensorHom, Box.monoidal_tensorUnit,
          Box.monoidal_tensorObj, WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply,
          WiringDiagram.inHom_par_inrPort, WiringDiagram.inHom_boxLeftUnitor_hom,
          TypedFinSetHom.emptySum_hom_inr, TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort]
        rcases sumPort_cases (WiringDiagram.inHom f p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      · ext q; simp)
    (rightUnitor_naturality := fun {X Y} f ↦ by
      apply WiringDiagram.hom_ext
      · ext x
        refine sumCases_eq (fun p ↦ ?_) (fun e ↦ TypedFinSet.emptyElim e) x
        simp only [Box.monoidal_rightUnitor, Box.monoidal_tensorHom, Box.monoidal_tensorUnit,
          Box.monoidal_tensorObj, WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply,
          WiringDiagram.inHom_par_inlPort, WiringDiagram.inHom_boxRightUnitor_hom,
          TypedFinSetHom.sumEmpty_hom_inl, TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort]
        rcases sumPort_cases (WiringDiagram.inHom f p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      · ext q; simp)
    (pentagon := fun W X Y Z ↦ by
      apply WiringDiagram.hom_ext
      · ext x
        exact sumCases_eq (sumCases_eq (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp))
          (fun _ ↦ by simp)) (fun _ ↦ by simp) x
      · ext x
        exact sumCases_eq (fun _ ↦ by simp) (sumCases_eq (fun _ ↦ by simp)
          (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp))) x)
    (triangle := fun X Y ↦ by
      apply WiringDiagram.hom_ext
      · ext x
        exact sumCases_eq (sumCases_eq (fun _ ↦ by simp) (fun e ↦ TypedFinSet.emptyElim e))
          (fun _ ↦ by simp) x
      · ext x
        exact sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp) x)

/-- Symmetric braiding `β_ X Y : X ⊞ Y ≅ Y ⊞ X` on `Box C`
(Definition 3.10). -/
instance instSymmetricCategoryBox {C : Type u} : SymmetricCategory (Box C) where
  braiding := WiringDiagram.boxBraiding
  braiding_naturality_right X {Y Z} f := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun _ ↦ by simp) (fun p ↦ ?_) x
      simp only [Box.monoidal_whiskerLeft, Box.monoidal_whiskerRight, Box.monoidal_tensorObj,
        WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inrPort,
        WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inr,
        TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort, WiringDiagram.inHom_par_inlPort]
      rcases sumPort_cases (WiringDiagram.inHom f p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    · ext x; exact sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp) x
  braiding_naturality_left {X Y} f Z := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun p ↦ ?_) (fun _ ↦ by simp) x
      simp only [Box.monoidal_whiskerLeft, Box.monoidal_whiskerRight, Box.monoidal_tensorObj,
        WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inlPort,
        WiringDiagram.inHom_boxBraiding_hom, TypedFinSetHom.sumComm_hom_inl,
        TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort, WiringDiagram.inHom_par_inrPort]
      rcases sumPort_cases (WiringDiagram.inHom f p) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    · ext x; exact sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp) x
  hexagon_forward X Y Z := by
    apply WiringDiagram.hom_ext
    · ext x
      exact sumCases_eq (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp)) (fun _ ↦ by simp) x
    · ext x
      exact sumCases_eq (fun _ ↦ by simp) (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp)) x
  hexagon_reverse X Y Z := by
    apply WiringDiagram.hom_ext
    · ext x
      exact sumCases_eq (fun _ ↦ by simp) (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp)) x
    · ext x
      exact sumCases_eq (sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp)) (fun _ ↦ by simp) x
  symmetry X Y := by
    apply WiringDiagram.hom_ext
    · ext x; exact sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp) x
    · ext x; exact sumCases_eq (fun _ ↦ by simp) (fun _ ↦ by simp) x

/-! ### 4. Pushforward Functor `Box.mapFunctor` -/

namespace Box

variable {C : Type u} {D : Type v}

@[simp]
lemma monoidal_braiding (X Y : Box C) : β_ X Y = WiringDiagram.boxBraiding X Y := by rfl

/-- The functor `W_F : Box C ⥤ Box D` induced by any function `F : C → D`. -/
@[expose] def mapFunctor (F : C → D) : Box C ⥤ Box D where
  obj X := X.map F
  map φ := WiringDiagram.map F φ
  map_id X := by
    apply WiringDiagram.hom_ext
    · ext p
      obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p
      simp
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F X.outp).surjective q
      simp
  map_comp {X Y Z} φ ψ := by
    apply WiringDiagram.hom_ext
    · ext p
      obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p
      simp only [WiringDiagram.inHom_map, WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply,
        TypedFinSetHom.map_apply]
      rcases sumPort_cases (WiringDiagram.inHom φ p') with ⟨y, h1⟩ | ⟨x', h1⟩
      · rw [h1]
        simp only [TypedFinSetHom.sumElim_inlPort, TypedFinSetHom.comp_apply,
          TypedFinSetHom.mapSumIso_inv_inlPort, TypedFinSetHom.map_apply]
        rcases sumPort_cases (WiringDiagram.inHom ψ y) with ⟨z, h2⟩ | ⟨y', h2⟩ <;> simp [h2]
      · simp [h1]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F Z.outp).surjective q
      simp

@[simp]
lemma mapFunctor_obj (F : C → D) (X : Box C) : (mapFunctor F).obj X = X.map F := rfl

@[simp]
lemma mapFunctor_map (F : C → D) {X Y : Box C} (φ : X ⟶ Y) :
    (mapFunctor F).map φ = WiringDiagram.map F φ := rfl

/-- Unit isomorphism `□_D ≅ (□_C).map F` for `mapFunctor F`. -/
def mapClosedIso (F : C → D) : Box.closed D ≅ (Box.closed C).map F :=
  WiringDiagram.isoOfTypedIso
    (TypedFinSetHom.mapEmptyIso F)
    (TypedFinSetHom.mapEmptyIso F).symm

/-- Binary tensor isomorphism `(X.map F) ⊞ (Y.map F) ≅ (X ⊞ Y).map F` for `mapFunctor F`. -/
def mapParIso (F : C → D) (X Y : Box C) : (X.map F).par (Y.map F) ≅ (X.par Y).map F :=
  WiringDiagram.isoOfTypedIso
    (TypedFinSetHom.mapSumIso F X.inp Y.inp)
    (TypedFinSetHom.mapSumIso F X.outp Y.outp).symm

/-- `mapFunctor F` is lax (in fact strong) monoidal on `Box C`. -/
instance instLaxMonoidalMapFunctor (F : C → D) : (mapFunctor F).LaxMonoidal where
  ε := (mapClosedIso F).hom
  μ X Y := (mapParIso F X Y).hom
  μ_natural_left {X Y} φ X' := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun p ↦ ?_) (fun p ↦ ?_) x
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p
        simp only [mapFunctor_obj, mapFunctor_map, monoidal_whiskerRight, monoidal_tensorObj,
          WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inlPort,
          WiringDiagram.inHom_map, TypedFinSetHom.map_apply, mapParIso,
          WiringDiagram.inHom_isoOfTypedIso_hom, TypedFinSetHom.mapSumIso_hom_inlPort,
          TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort]
        rcases sumPort_cases (WiringDiagram.inHom φ p') with ⟨y, h⟩ | ⟨x', h⟩ <;> simp [h]
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X'.inp).surjective p
        simp [mapParIso]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F (Y.par X').outp).surjective q
      rcases sumPort_cases q' with ⟨y, rfl⟩ | ⟨x', rfl⟩ <;> simp [mapParIso]
  μ_natural_right {X' Y} Z φ := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun p ↦ ?_) (fun p ↦ ?_) x
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F Z.inp).surjective p
        simp [mapParIso]
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X'.inp).surjective p
        simp only [mapFunctor_obj, mapFunctor_map, monoidal_whiskerLeft, monoidal_tensorObj,
          WiringDiagram.inHom_comp, TypedFinSetHom.comp_apply, WiringDiagram.inHom_par_inrPort,
          WiringDiagram.inHom_map, TypedFinSetHom.map_apply, mapParIso,
          WiringDiagram.inHom_isoOfTypedIso_hom, TypedFinSetHom.mapSumIso_hom_inrPort,
          TypedFinSetHom.inl_apply, TypedFinSetHom.sumElim_inlPort]
        rcases sumPort_cases (WiringDiagram.inHom φ p') with ⟨y, h⟩ | ⟨x', h⟩ <;> simp [h]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F (Z.par Y).outp).surjective q
      rcases sumPort_cases q' with ⟨z, rfl⟩ | ⟨y, rfl⟩ <;> simp [mapParIso]
  associativity X Y Z := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (sumCases_eq (fun p ↦ ?_) (fun p ↦ ?_)) (fun p ↦ ?_) x
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p; simp [mapParIso]
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F Y.inp).surjective p; simp [mapParIso]
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F Z.inp).surjective p; simp [mapParIso]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F (X.par (Y.par Z)).outp).surjective q
      rcases sumPort_cases q' with ⟨x, rfl⟩ | ⟨yz, rfl⟩
      · simp [mapParIso]
      · rcases sumPort_cases yz with ⟨y, rfl⟩ | ⟨z, rfl⟩ <;> simp [mapParIso]
  left_unitality X := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun e ↦ TypedFinSet.emptyElim e) (fun p ↦ ?_) x
      obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p
      simp [mapParIso, mapClosedIso]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F X.outp).surjective q
      simp [mapParIso, mapClosedIso]
  right_unitality X := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun p ↦ ?_) (fun e ↦ TypedFinSet.emptyElim e) x
      obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p
      simp [mapParIso, mapClosedIso]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F X.outp).surjective q
      simp [mapParIso, mapClosedIso]

@[simp]
lemma laxMonoidal_mapFunctor_μ (F : C → D) (X Y : Box C) :
    Functor.LaxMonoidal.μ (mapFunctor F) X Y = (mapParIso F X Y).hom := rfl

/-- `mapFunctor F` is lax braided (symmetric monoidal) on `Box C`. -/
instance instLaxBraidedMapFunctor (F : C → D) : (mapFunctor F).LaxBraided where
  braided X Y := by
    apply WiringDiagram.hom_ext
    · ext x
      refine sumCases_eq (fun p ↦ ?_) (fun p ↦ ?_) x
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F X.inp).surjective p; simp [mapParIso]
      · obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F Y.inp).surjective p; simp [mapParIso]
    · ext q
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F (Y.par X).outp).surjective q
      rcases sumPort_cases q' with ⟨y, rfl⟩ | ⟨x, rfl⟩ <;> simp [mapParIso]

end Box

end Papers.arxiv_1512_00802
