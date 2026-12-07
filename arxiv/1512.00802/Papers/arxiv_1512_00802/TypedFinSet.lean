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

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.Data.Fintype.Sum

/-!
# Typed Finite Sets and Dependent Products

Formalizes Section 3.2 of David I. Spivak, *The steady states of coupled dynamical systems compose
according to matrix arithmetic* (`arXiv:1512.00802v2`):

1. **Typed finite sets** (`TypedFinSet`, `TypedFinSetHom`): for any type `C` of port types,
   objects `(P, τ)` with finite port type `P` and typing `τ : P → C`, type-preserving morphisms
   `γ : P ⟶ Q`, finite coproducts `(empty, sum)`, structural isomorphisms (`sumAssoc`, `emptySum`,
   `sumEmpty`, `sumComm`), and functorial pushforward along maps `C → D`.
2. **Categorical dependent products** (`depProdObj`, `depProdHom`, `depProdFunctor`,
   `depProdZeroIso`, `depProdSumIso`): for a finite-product category `C`, the contravariant
   dependent product functor `(TypedFinSet C)ᵒᵖ ⥤ C` sending finite coproducts in `TFS_C` to
   finite products in `C`.
3. **Concrete `Type`-valued dependent products** (`TypeProd`, `typeProdMap`, `typeProdSumEquiv`,
   `typeProdEmptyEquiv`, `depProdIsoTypeProd`): concrete dependent product evaluation and its
   natural isomorphism with the categorical product in `Type`.

## Main declarations

- `Papers.arxiv_1512_00802.TypedFinSet`
- `Papers.arxiv_1512_00802.TypedFinSetHom`
- `Papers.arxiv_1512_00802.depProdObj`, `Papers.arxiv_1512_00802.depProdFunctor`
- `Papers.arxiv_1512_00802.depProdSumIso`, `Papers.arxiv_1512_00802.depProdSumIso_natural`
- `Papers.arxiv_1512_00802.TypeProd`, `Papers.arxiv_1512_00802.typeProdMap`
- `Papers.arxiv_1512_00802.depProdIsoTypeProd`

## Source correspondence

- Definition 3.1 (`DS--Invariant.tex:1309-1328`): `TypedFinSet`, `TypedFinSetHom`, `empty`,
  `sum`, `ofVec`, `ofSingle`.
- Definition 3.3, Eq. (13) (`DS--Invariant.tex:1395-1415`):
  `depProdObj`, `depProdHom`, `depProdFunctor`, `TypeProd`, `typeProdMap`.
- Lemma 3.4 (`DS--Invariant.tex:1417-1422`): `depProdZeroIso`, `depProdSumIso`,
  `depProdSumIso_natural`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ### 1. Typed Finite Sets (Definition 3.1) -/

/-- A `C`-typed finite set `(P, τ)` consists of a finite set `ports` of port indices together
with a type assignment `typeOf : ports → C` (Definition 3.1). -/
structure TypedFinSet (C : Type u) where
  /-- The underlying finite type of ports. -/
  ports : Type
  /-- Finiteness witness on `ports`. -/
  [fintype : Fintype ports]
  /-- The type assigned to each port. -/
  typeOf : ports → C

instance TypedFinSet.instFintypePorts {C : Type u} (P : TypedFinSet C) : Fintype P.ports :=
  P.fintype

namespace TypedFinSet

variable {C : Type u} {D : Type v}

/-- The empty `C`-typed finite set `0 = ⟨ ⟩`. -/
@[expose] def empty (C : Type u) : TypedFinSet C where
  ports := Empty
  typeOf := Empty.elim

/-- Eliminate an impossible port of the empty typed finite set. -/
@[expose] def emptyElim {α : Sort*} (e : (empty C).ports) : α :=
  Empty.elim e

/-- A typed finite set given by a finite sequence `⟨τ(0), ..., τ(n-1)⟩`. -/
@[expose] def ofVec {n : ℕ} (τ : Fin n → C) : TypedFinSet C where
  ports := Fin n
  typeOf := τ

/-- Canonical equivalence `Fin n ≃ (ofVec τ).ports`. -/
@[expose] def ofVecEquiv {n : ℕ} (τ : Fin n → C) : Fin n ≃ (ofVec τ).ports :=
  Equiv.refl (Fin n)

@[simp]
lemma ofVec_typeOf {n : ℕ} (τ : Fin n → C) (i : Fin n) :
    (ofVec τ).typeOf (ofVecEquiv τ i) = τ i := by rfl

/-- A single-port typed finite set `⟨A⟩`. -/
@[expose] def ofSingle (A : C) : TypedFinSet C where
  ports := Unit
  typeOf := fun _ ↦ A

/-- The unique port of `ofSingle A`. -/
@[expose] def singlePort (A : C) : (ofSingle A).ports := Unit.unit

/-- Every port of `ofSingle A` equals `singlePort A`. -/
lemma eq_singlePort (A : C) (p : (ofSingle A).ports) : p = singlePort A := by
  cases p; rfl

@[simp]
lemma ofSingle_typeOf (A : C) (p : (ofSingle A).ports) : (ofSingle A).typeOf p = A := by rfl

/-- Disjoint union (coproduct) `P + Q` of two `C`-typed finite sets. -/
@[expose] def sum (P Q : TypedFinSet C) : TypedFinSet C where
  ports := P.ports ⊕ Q.ports
  typeOf := Sum.elim P.typeOf Q.typeOf

/-- Left port injection into `P.sum Q`. -/
@[expose] def inlPort {P Q : TypedFinSet C} (p : P.ports) : (P.sum Q).ports :=
  Sum.inl p

/-- Right port injection into `P.sum Q`. -/
@[expose] def inrPort {P Q : TypedFinSet C} (q : Q.ports) : (P.sum Q).ports :=
  Sum.inr q

/-- Case-analysis eliminator for `(P.sum Q).ports` in terms of `inlPort` and `inrPort`. -/
@[expose] def sumCases {P Q : TypedFinSet C} {motive : (P.sum Q).ports → Sort*}
    (inl : ∀ p : P.ports, motive (inlPort p)) (inr : ∀ q : Q.ports, motive (inrPort q)) :
    ∀ x : (P.sum Q).ports, motive x
  | Sum.inl p => inl p
  | Sum.inr q => inr q

@[simp]
lemma sumCases_inlPort {P Q : TypedFinSet C} {motive : (P.sum Q).ports → Sort*}
    (inl : ∀ p : P.ports, motive (inlPort p)) (inr : ∀ q : Q.ports, motive (inrPort q))
    (p : P.ports) :
    sumCases inl inr (inlPort p) = inl p := by rfl

@[simp]
lemma sumCases_inrPort {P Q : TypedFinSet C} {motive : (P.sum Q).ports → Sort*}
    (inl : ∀ p : P.ports, motive (inlPort p)) (inr : ∀ q : Q.ports, motive (inrPort q))
    (q : Q.ports) :
    sumCases inl inr (inrPort q) = inr q := by rfl

/-- Non-dependent case split on `(P.sum Q).ports`. -/
@[expose] def sumMatch {P Q : TypedFinSet C} {α : Sort*} (f : P.ports → α) (g : Q.ports → α)
    (x : (P.sum Q).ports) : α :=
  sumCases (motive := fun _ ↦ α) f g x

@[simp]
lemma sumMatch_inlPort {P Q : TypedFinSet C} {α : Sort*} (f : P.ports → α) (g : Q.ports → α)
    (p : P.ports) :
    sumMatch f g (inlPort p) = f p := by rfl

@[simp]
lemma sumMatch_inrPort {P Q : TypedFinSet C} {α : Sort*} (f : P.ports → α) (g : Q.ports → α)
    (q : Q.ports) :
    sumMatch f g (inrPort q) = g q := by rfl

/-- Equivalence `(P.sum Q).ports ≃ P.ports ⊕ Q.ports`. -/
@[expose] def sumEquiv (P Q : TypedFinSet C) : (P.sum Q).ports ≃ P.ports ⊕ Q.ports :=
  Equiv.refl (P.ports ⊕ Q.ports)

@[simp]
lemma sumEquiv_inlPort {P Q : TypedFinSet C} (p : P.ports) :
    sumEquiv P Q (inlPort p) = .inl p := by rfl

@[simp]
lemma sumEquiv_inrPort {P Q : TypedFinSet C} (q : Q.ports) :
    sumEquiv P Q (inrPort q) = .inr q := by rfl

@[simp]
lemma sumEquiv_symm_inl {P Q : TypedFinSet C} (p : P.ports) :
    (sumEquiv P Q).symm (.inl p) = inlPort p := by rfl

@[simp]
lemma sumEquiv_symm_inr {P Q : TypedFinSet C} (q : Q.ports) :
    (sumEquiv P Q).symm (.inr q) = inrPort q := by rfl

@[simp]
lemma sum_typeOf_inlPort (P Q : TypedFinSet C) (p : P.ports) :
    (P.sum Q).typeOf (inlPort p) = P.typeOf p := by rfl

@[simp]
lemma sum_typeOf_inrPort (P Q : TypedFinSet C) (q : Q.ports) :
    (P.sum Q).typeOf (inrPort q) = Q.typeOf q := by rfl

lemma inlPort_injective {P Q : TypedFinSet C} : Function.Injective (@inlPort C P Q) :=
  fun _ _ h ↦ Sum.inl.inj h

lemma inrPort_injective {P Q : TypedFinSet C} : Function.Injective (@inrPort C P Q) :=
  fun _ _ h ↦ Sum.inr.inj h

/-- Pushforward of a `C`-typed finite set along a map `F : C → D` on objects. -/
@[expose] def map (F : C → D) (P : TypedFinSet C) : TypedFinSet D where
  ports := P.ports
  typeOf := F ∘ P.typeOf

/-- Equivalence `P.ports ≃ (P.map F).ports` witnessing that pushforward preserves port indices. -/
@[expose] def mapPortEquiv (F : C → D) (P : TypedFinSet C) : P.ports ≃ (P.map F).ports :=
  Equiv.refl P.ports

lemma map_typeOf (F : C → D) (P : TypedFinSet C) (p : P.ports) :
    (P.map F).typeOf (mapPortEquiv F P p) = F (P.typeOf p) := by rfl

@[simp]
lemma map_typeOf_symm (F : C → D) (P : TypedFinSet C) (p : (P.map F).ports) :
    (P.map F).typeOf p = F (P.typeOf ((mapPortEquiv F P).symm p)) := by rfl

end TypedFinSet

/-- A morphism `γ : P ⟶ Q` of `C`-typed finite sets is a map `P.ports → Q.ports` preserving
port types (`Q.typeOf (toFun p) = P.typeOf p`) (Definition 3.1). -/
structure TypedFinSetHom {C : Type u} (P Q : TypedFinSet C) where
  /-- The underlying map on ports. -/
  toFun : P.ports → Q.ports
  /-- Type preservation for every port. -/
  type_eq : ∀ p : P.ports, Q.typeOf (toFun p) = P.typeOf p

/-- Category structure on `C`-typed finite sets and type-preserving port maps
(Definition 3.1). -/
instance instCategoryTypedFinSet {C : Type u} : Category (TypedFinSet C) where
  Hom := TypedFinSetHom
  id P := ⟨id, fun _ ↦ rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun p ↦ (g.type_eq (f.toFun p)).trans (f.type_eq p)⟩
  id_comp _ := by cases ‹_›; rfl
  comp_id _ := by cases ‹_›; rfl
  assoc _ _ _ := by rfl

/-- Evaluate a morphism `f : P ⟶ Q` in `TypedFinSet C` at a port `p : P.ports`. -/
def TypedFinSetHom.apply {C : Type u} {P Q : TypedFinSet C} (f : P ⟶ Q) (p : P.ports) : Q.ports :=
  f.toFun p

/-- Function coercion for morphisms of `C`-typed finite sets via `TypedFinSetHom.apply`. -/
instance instCoeFunTypedFinSetHom {C : Type u} (P Q : TypedFinSet C) :
    CoeFun (P ⟶ Q) (fun _ ↦ P.ports → Q.ports) where
  coe := TypedFinSetHom.apply

@[ext]
theorem TypedFinSetHom.ext {C : Type u} {P Q : TypedFinSet C} {f g : P ⟶ Q}
    (h : ∀ p, f p = g p) : f = g := by
  cases f; cases g; congr; funext p; exact h p

namespace TypedFinSetHom

variable {C : Type u} {D : Type v}

/-- Construct a morphism `P ⟶ Q` in `TypedFinSet C` from a type-preserving map on ports. -/
def of {P Q : TypedFinSet C} (f : P.ports → Q.ports)
    (hf : ∀ p, Q.typeOf (f p) = P.typeOf p) : P ⟶ Q :=
  ⟨f, hf⟩

@[simp]
lemma of_apply {P Q : TypedFinSet C} (f : P.ports → Q.ports)
    (hf : ∀ p, Q.typeOf (f p) = P.typeOf p) (p : P.ports) :
    of f hf p = f p := by rfl

lemma type_eq_apply {P Q : TypedFinSet C} (f : P ⟶ Q) (p : P.ports) :
    Q.typeOf (f p) = P.typeOf p :=
  f.type_eq p

@[simp]
lemma id_apply (P : TypedFinSet C) (p : P.ports) : (𝟙 P : P ⟶ P) p = p := by rfl

@[simp]
lemma comp_apply {P Q R : TypedFinSet C} (f : P ⟶ Q) (g : Q ⟶ R) (p : P.ports) :
    (f ≫ g) p = g (f p) := by rfl

@[simp]
lemma iso_hom_inv_apply {P Q : TypedFinSet C} (e : P ≅ Q) (p : P.ports) :
    e.inv (e.hom p) = p := by
  simp only [← comp_apply, Iso.hom_inv_id, id_apply]

@[simp]
lemma iso_inv_hom_apply {P Q : TypedFinSet C} (e : P ≅ Q) (q : Q.ports) :
    e.hom (e.inv q) = q := by
  simp only [← comp_apply, Iso.inv_hom_id, id_apply]

/-- Left coproduct inclusion `P ⟶ P + Q`. -/
def inl (P Q : TypedFinSet C) : P ⟶ P.sum Q :=
  of TypedFinSet.inlPort (TypedFinSet.sum_typeOf_inlPort P Q)

/-- Right coproduct inclusion `Q ⟶ P + Q`. -/
def inr (P Q : TypedFinSet C) : Q ⟶ P.sum Q :=
  of TypedFinSet.inrPort (TypedFinSet.sum_typeOf_inrPort P Q)

@[simp]
lemma inl_apply (P Q : TypedFinSet C) (p : P.ports) : inl P Q p = TypedFinSet.inlPort p := by rfl

@[simp]
lemma inr_apply (P Q : TypedFinSet C) (q : Q.ports) : inr P Q q = TypedFinSet.inrPort q := by rfl

/-- Copairing `P + Q ⟶ R` of typed functions. -/
def sumElim {P Q R : TypedFinSet C} (f : P ⟶ R) (g : Q ⟶ R) : P.sum Q ⟶ R :=
  of (TypedFinSet.sumMatch (fun p ↦ f p) (fun q ↦ g q))
    (TypedFinSet.sumCases (fun p ↦ f.type_eq_apply p) (fun q ↦ g.type_eq_apply q))

@[simp]
lemma sumElim_inlPort {P Q R : TypedFinSet C} (f : P ⟶ R) (g : Q ⟶ R) (p : P.ports) :
    sumElim f g (TypedFinSet.inlPort p) = f p := by rfl

@[simp]
lemma sumElim_inrPort {P Q R : TypedFinSet C} (f : P ⟶ R) (g : Q ⟶ R) (q : Q.ports) :
    sumElim f g (TypedFinSet.inrPort q) = g q := by rfl

/-- Codiagonal fold morphism `∇ : P + P ⟶ P`. -/
def codiag (P : TypedFinSet C) : P.sum P ⟶ P :=
  sumElim (𝟙 P) (𝟙 P)

@[simp]
lemma codiag_inlPort (P : TypedFinSet C) (p : P.ports) :
    codiag P (TypedFinSet.inlPort p) = p := by rfl

@[simp]
lemma codiag_inrPort (P : TypedFinSet C) (p : P.ports) :
    codiag P (TypedFinSet.inrPort p) = p := by rfl

/-- Coproduct functoriality on morphisms `(P₁ ⟶ Q₁) → (P₂ ⟶ Q₂) → (P₁ + P₂ ⟶ Q₁ + Q₂)`. -/
def sumMap {P₁ Q₁ P₂ Q₂ : TypedFinSet C} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    P₁.sum P₂ ⟶ Q₁.sum Q₂ :=
  sumElim (f ≫ inl Q₁ Q₂) (g ≫ inr Q₁ Q₂)

@[simp]
lemma sumMap_inlPort {P₁ Q₁ P₂ Q₂ : TypedFinSet C} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (p : P₁.ports) :
    sumMap f g (TypedFinSet.inlPort p) = TypedFinSet.inlPort (f p) := by rfl

@[simp]
lemma sumMap_inrPort {P₁ Q₁ P₂ Q₂ : TypedFinSet C} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) (q : P₂.ports) :
    sumMap f g (TypedFinSet.inrPort q) = TypedFinSet.inrPort (g q) := by rfl

/-- Unique morphism from the empty typed finite set `0 ⟶ P`. -/
def ofEmpty (P : TypedFinSet C) : TypedFinSet.empty C ⟶ P :=
  of TypedFinSet.emptyElim fun e ↦ TypedFinSet.emptyElim e

/-- Construct a `TypedFinSet` isomorphism from an equivalence of port types preserving `typeOf`. -/
def ofEquiv {P Q : TypedFinSet C} (e : P.ports ≃ Q.ports)
    (he : ∀ p, Q.typeOf (e p) = P.typeOf p) : P ≅ Q where
  hom := of e he
  inv := of e.symm fun q ↦ (he (e.symm q)).symm.trans (by simp)
  hom_inv_id := ext fun p ↦ e.symm_apply_apply p
  inv_hom_id := ext fun q ↦ e.apply_symm_apply q

@[simp]
lemma ofEquiv_hom_apply {P Q : TypedFinSet C} (e : P.ports ≃ Q.ports)
    (he : ∀ p, Q.typeOf (e p) = P.typeOf p) (p : P.ports) :
    (ofEquiv e he).hom p = e p := by rfl

@[simp]
lemma ofEquiv_inv_apply {P Q : TypedFinSet C} (e : P.ports ≃ Q.ports)
    (he : ∀ p, Q.typeOf (e p) = P.typeOf p) (q : Q.ports) :
    (ofEquiv e he).inv q = e.symm q := by rfl

/-- Associativity isomorphism `(P + Q) + R ≅ P + (Q + R)` of typed finite sets. -/
def sumAssoc (P Q R : TypedFinSet C) : (P.sum Q).sum R ≅ P.sum (Q.sum R) where
  hom := sumElim (sumElim (inl P (Q.sum R)) (inl Q R ≫ inr P (Q.sum R)))
    (inr Q R ≫ inr P (Q.sum R))
  inv := sumElim (inl P Q ≫ inl (P.sum Q) R)
    (sumElim (inr P Q ≫ inl (P.sum Q) R) (inr (P.sum Q) R))
  hom_inv_id := ext <| TypedFinSet.sumCases
    (TypedFinSet.sumCases (fun _ ↦ by simp) (fun _ ↦ by simp)) (fun _ ↦ by simp)
  inv_hom_id := ext <| TypedFinSet.sumCases
    (fun _ ↦ by simp) (TypedFinSet.sumCases (fun _ ↦ by simp) (fun _ ↦ by simp))

@[simp]
lemma sumAssoc_hom_inl_inl (P Q R : TypedFinSet C) (p : P.ports) :
    (sumAssoc P Q R).hom (TypedFinSet.inlPort (TypedFinSet.inlPort p)) =
      TypedFinSet.inlPort p := by simp [sumAssoc]

@[simp]
lemma sumAssoc_hom_inl_inr (P Q R : TypedFinSet C) (q : Q.ports) :
    (sumAssoc P Q R).hom (TypedFinSet.inlPort (TypedFinSet.inrPort q)) =
      TypedFinSet.inrPort (TypedFinSet.inlPort q) := by simp [sumAssoc]

@[simp]
lemma sumAssoc_hom_inr (P Q R : TypedFinSet C) (r : R.ports) :
    (sumAssoc P Q R).hom (TypedFinSet.inrPort r) =
      TypedFinSet.inrPort (TypedFinSet.inrPort r) := by simp [sumAssoc]

@[simp]
lemma sumAssoc_inv_inl (P Q R : TypedFinSet C) (p : P.ports) :
    (sumAssoc P Q R).inv (TypedFinSet.inlPort p) =
      TypedFinSet.inlPort (TypedFinSet.inlPort p) := by simp [sumAssoc]

@[simp]
lemma sumAssoc_inv_inr_inl (P Q R : TypedFinSet C) (q : Q.ports) :
    (sumAssoc P Q R).inv (TypedFinSet.inrPort (TypedFinSet.inlPort q)) =
      TypedFinSet.inlPort (TypedFinSet.inrPort q) := by simp [sumAssoc]

@[simp]
lemma sumAssoc_inv_inr_inr (P Q R : TypedFinSet C) (r : R.ports) :
    (sumAssoc P Q R).inv (TypedFinSet.inrPort (TypedFinSet.inrPort r)) =
      TypedFinSet.inrPort r := by simp [sumAssoc]

/-- Left unit isomorphism `0 + P ≅ P` of typed finite sets. -/
def emptySum (P : TypedFinSet C) : (TypedFinSet.empty C).sum P ≅ P where
  hom := sumElim (ofEmpty P) (𝟙 P)
  inv := inr (TypedFinSet.empty C) P
  hom_inv_id := ext <| TypedFinSet.sumCases (fun e ↦ TypedFinSet.emptyElim e) (fun _ ↦ by simp)
  inv_hom_id := ext fun _ ↦ by simp

@[simp]
lemma emptySum_hom_inr (P : TypedFinSet C) (p : P.ports) :
    (emptySum P).hom (TypedFinSet.inrPort p) = p := by
  exact (by simp [emptySum] : (emptySum P).hom (TypedFinSet.inrPort p) = p)

@[simp]
lemma emptySum_inv_apply (P : TypedFinSet C) (p : P.ports) :
    (emptySum P).inv p = TypedFinSet.inrPort p := by
  exact (by simp [emptySum] : (emptySum P).inv p = TypedFinSet.inrPort p)

/-- Right unit isomorphism `P + 0 ≅ P` of typed finite sets. -/
def sumEmpty (P : TypedFinSet C) : P.sum (TypedFinSet.empty C) ≅ P where
  hom := sumElim (𝟙 P) (ofEmpty P)
  inv := inl P (TypedFinSet.empty C)
  hom_inv_id := ext <| TypedFinSet.sumCases (fun _ ↦ by simp) (fun e ↦ TypedFinSet.emptyElim e)
  inv_hom_id := ext fun _ ↦ by simp

@[simp]
lemma sumEmpty_hom_inl (P : TypedFinSet C) (p : P.ports) :
    (sumEmpty P).hom (TypedFinSet.inlPort p) = p := by
  exact (by simp [sumEmpty] : (sumEmpty P).hom (TypedFinSet.inlPort p) = p)

@[simp]
lemma sumEmpty_inv_apply (P : TypedFinSet C) (p : P.ports) :
    (sumEmpty P).inv p = TypedFinSet.inlPort p := by
  exact (by simp [sumEmpty] : (sumEmpty P).inv p = TypedFinSet.inlPort p)

/-- Symmetry (swap) isomorphism `P + Q ≅ Q + P` of typed finite sets. -/
def sumComm (P Q : TypedFinSet C) : P.sum Q ≅ Q.sum P where
  hom := sumElim (inr Q P) (inl Q P)
  inv := sumElim (inr P Q) (inl P Q)
  hom_inv_id := ext <| TypedFinSet.sumCases (fun _ ↦ by simp) (fun _ ↦ by simp)
  inv_hom_id := ext <| TypedFinSet.sumCases (fun _ ↦ by simp) (fun _ ↦ by simp)

@[simp]
lemma sumComm_hom_inl (P Q : TypedFinSet C) (p : P.ports) :
    (sumComm P Q).hom (TypedFinSet.inlPort p) = TypedFinSet.inrPort p := by simp [sumComm]

@[simp]
lemma sumComm_hom_inr (P Q : TypedFinSet C) (q : Q.ports) :
    (sumComm P Q).hom (TypedFinSet.inrPort q) = TypedFinSet.inlPort q := by simp [sumComm]

@[simp]
lemma sumComm_inv_inl (P Q : TypedFinSet C) (q : Q.ports) :
    (sumComm P Q).inv (TypedFinSet.inlPort q) = TypedFinSet.inrPort q := by simp [sumComm]

@[simp]
lemma sumComm_inv_inr (P Q : TypedFinSet C) (p : P.ports) :
    (sumComm P Q).inv (TypedFinSet.inrPort p) = TypedFinSet.inlPort p := by simp [sumComm]

/-- Pushforward of a typed function along `F : C → D`. -/
def map (F : C → D) {P Q : TypedFinSet C} (γ : P ⟶ Q) : P.map F ⟶ Q.map F :=
  of (fun p ↦ TypedFinSet.mapPortEquiv F Q (γ ((TypedFinSet.mapPortEquiv F P).symm p))) fun p ↦ by
    rw [TypedFinSet.map_typeOf, TypedFinSet.map_typeOf_symm]
    exact congrArg F (γ.type_eq_apply ((TypedFinSet.mapPortEquiv F P).symm p))

@[simp]
lemma map_apply (F : C → D) {P Q : TypedFinSet C} (γ : P ⟶ Q) (p : P.ports) :
    map F γ (TypedFinSet.mapPortEquiv F P p) = TypedFinSet.mapPortEquiv F Q (γ p) := by
  simp [map]

/-- Pushforward preserves the empty typed finite set up to isomorphism. -/
def mapEmptyIso (F : C → D) : TypedFinSet.empty D ≅ (TypedFinSet.empty C).map F where
  hom := ofEmpty _
  inv := of (fun e ↦ TypedFinSet.emptyElim ((TypedFinSet.mapPortEquiv F _).symm e)) fun e ↦
    TypedFinSet.emptyElim ((TypedFinSet.mapPortEquiv F _).symm e)
  hom_inv_id := ext fun e ↦ TypedFinSet.emptyElim e
  inv_hom_id := ext fun e ↦ TypedFinSet.emptyElim ((TypedFinSet.mapPortEquiv F _).symm e)

private def mapSumInvFun (F : C → D) (P Q : TypedFinSet C) :
    ((P.sum Q).map F).ports → ((P.map F).sum (Q.map F)).ports :=
  fun x ↦ TypedFinSet.sumMatch
    (fun p ↦ TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F P p))
    (fun q ↦ TypedFinSet.inrPort (TypedFinSet.mapPortEquiv F Q q))
    ((TypedFinSet.mapPortEquiv F (P.sum Q)).symm x)

/-- Pushforward distributes over coproducts `(P.map F) + (Q.map F) ≅ (P + Q).map F`. -/
def mapSumIso (F : C → D) (P Q : TypedFinSet C) :
    (P.map F).sum (Q.map F) ≅ (P.sum Q).map F where
  hom := sumElim (map F (inl P Q)) (map F (inr P Q))
  inv := of (mapSumInvFun F P Q) fun x ↦ by
    dsimp only [mapSumInvFun]
    rw [TypedFinSet.map_typeOf_symm]
    refine TypedFinSet.sumCases
      (motive := fun y ↦
        ((P.map F).sum (Q.map F)).typeOf
          (TypedFinSet.sumMatch
            (fun p ↦ TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F P p))
            (fun q ↦ TypedFinSet.inrPort (TypedFinSet.mapPortEquiv F Q q)) y) =
          F ((P.sum Q).typeOf y))
      (fun _ ↦ by simp) (fun _ ↦ by simp) ((TypedFinSet.mapPortEquiv F (P.sum Q)).symm x)
  hom_inv_id := ext <| TypedFinSet.sumCases
    (fun p ↦ by
      obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv F P).surjective p
      simp [mapSumInvFun])
    (fun q ↦ by
      obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv F Q).surjective q
      simp [mapSumInvFun])
  inv_hom_id := ext fun x ↦ by
    obtain ⟨y, rfl⟩ := (TypedFinSet.mapPortEquiv F (P.sum Q)).surjective x
    refine TypedFinSet.sumCases
      (motive := fun y ↦
        (of (mapSumInvFun F P Q) _ ≫ sumElim (map F (inl P Q)) (map F (inr P Q)))
          (TypedFinSet.mapPortEquiv F (P.sum Q) y) =
          (𝟙 ((P.sum Q).map F)) (TypedFinSet.mapPortEquiv F (P.sum Q) y))
      (fun _ ↦ by simp [mapSumInvFun]) (fun _ ↦ by simp [mapSumInvFun]) y

@[simp]
lemma mapSumIso_hom_inlPort (F : C → D) (P Q : TypedFinSet C) (p : P.ports) :
    (mapSumIso F P Q).hom (TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F P p)) =
      TypedFinSet.mapPortEquiv F (P.sum Q) (TypedFinSet.inlPort p) := by
  simp [mapSumIso]

@[simp]
lemma mapSumIso_hom_inrPort (F : C → D) (P Q : TypedFinSet C) (q : Q.ports) :
    (mapSumIso F P Q).hom (TypedFinSet.inrPort (TypedFinSet.mapPortEquiv F Q q)) =
      TypedFinSet.mapPortEquiv F (P.sum Q) (TypedFinSet.inrPort q) := by
  simp [mapSumIso]

@[simp]
lemma mapSumIso_inv_inlPort (F : C → D) (P Q : TypedFinSet C) (p : P.ports) :
    (mapSumIso F P Q).inv (TypedFinSet.mapPortEquiv F (P.sum Q) (TypedFinSet.inlPort p)) =
      TypedFinSet.inlPort (TypedFinSet.mapPortEquiv F P p) := by
  simp [mapSumIso, mapSumInvFun]

@[simp]
lemma mapSumIso_inv_inrPort (F : C → D) (P Q : TypedFinSet C) (q : Q.ports) :
    (mapSumIso F P Q).inv (TypedFinSet.mapPortEquiv F (P.sum Q) (TypedFinSet.inrPort q)) =
      TypedFinSet.inrPort (TypedFinSet.mapPortEquiv F Q q) := by
  simp [mapSumIso, mapSumInvFun]

end TypedFinSetHom

/-! ### 2. Dependent Product Functor (Definition 3.3) -/

section CategoricalDepProd

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- The dependent product object `∏_{p ∈ P} τ(p)` in a finite-product category `C`
(Definition 3.3). -/
noncomputable abbrev depProdObj (P : TypedFinSet C) : C :=
  ∏ᶜ P.typeOf

/-- The contravariant dependent product morphism `∏_{q ∈ Q} τ'(q) ⟶ ∏_{p ∈ P} τ(p)` induced
by a typed function `γ : P ⟶ Q`. -/
noncomputable def depProdHom {P Q : TypedFinSet C} (γ : P ⟶ Q) :
    depProdObj Q ⟶ depProdObj P :=
  Pi.lift fun p ↦ Pi.π Q.typeOf (γ p) ≫ eqToHom (γ.type_eq_apply p)

omit [HasFiniteProducts C] in
@[reassoc]
private lemma pi_lift_π {ι : Type} {f : ι → C} [HasProduct f] {W : C}
    (g : ∀ i, W ⟶ f i) (i : ι) :
    Pi.lift g ≫ Pi.π f i = g i :=
  limit.lift_π (Fan.mk W g) (Discrete.mk i)

private lemma pi_eq_of_eq {Q : TypedFinSet C} {q₁ q₂ : Q.ports} (hq : q₁ = q₂)
    {T : C} (h₁ : Q.typeOf q₁ = T) (h₂ : Q.typeOf q₂ = T) :
    Pi.π Q.typeOf q₁ ≫ eqToHom h₁ = Pi.π Q.typeOf q₂ ≫ eqToHom h₂ := by
  subst hq; simp

@[reassoc (attr := simp)]
lemma depProdHom_π {P Q : TypedFinSet C} (γ : P ⟶ Q) (p : P.ports) :
    depProdHom γ ≫ Pi.π P.typeOf p = Pi.π Q.typeOf (γ p) ≫ eqToHom (γ.type_eq_apply p) := by
  dsimp only [depProdHom]
  exact pi_lift_π _ p

lemma depProdHom_id (P : TypedFinSet C) : depProdHom (𝟙 P) = 𝟙 (depProdObj P) := by
  apply Pi.hom_ext
  intro p
  rw [depProdHom_π, Category.id_comp]
  exact (pi_eq_of_eq (TypedFinSetHom.id_apply P p) (TypedFinSetHom.type_eq_apply (𝟙 P) p) rfl).trans
    (by simp)

lemma depProdHom_comp {P Q R : TypedFinSet C} (γ : P ⟶ Q) (δ : Q ⟶ R) :
    depProdHom (γ ≫ δ) = depProdHom δ ≫ depProdHom γ := by
  apply Pi.hom_ext
  intro p
  rw [depProdHom_π, Category.assoc, depProdHom_π, depProdHom_π_assoc, eqToHom_trans]
  exact pi_eq_of_eq (TypedFinSetHom.comp_apply γ δ p) (TypedFinSetHom.type_eq_apply (γ ≫ δ) p) _

end CategoricalDepProd

/-- The contravariant dependent product functor `(TypedFinSet C)ᵒᵖ ⥤ C`
(Definition 3.3, Eq. (13)). -/
noncomputable def depProdFunctor (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    (TypedFinSet C)ᵒᵖ ⥤ C where
  obj P := depProdObj P.unop
  map γ := depProdHom γ.unop
  map_id P := depProdHom_id P.unop
  map_comp γ δ := depProdHom_comp δ.unop γ.unop

/-- The dependent product of the empty typed finite set `0` is terminal in `C`. -/
noncomputable def depProdZeroIso (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    depProdObj (TypedFinSet.empty C) ≅ ⊤_ C where
  hom := terminal.from _
  inv := Pi.lift fun e ↦ TypedFinSet.emptyElim e
  hom_inv_id := by
    apply Pi.hom_ext
    intro e
    exact TypedFinSet.emptyElim e
  inv_hom_id := terminal.hom_ext _ _

section CategoricalDepProdSum

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

private noncomputable def depProdSumInvFun (P₁ P₂ : TypedFinSet C) :
    ∀ x : (P₁.sum P₂).ports, depProdObj P₁ ⨯ depProdObj P₂ ⟶ (P₁.sum P₂).typeOf x :=
  TypedFinSet.sumCases
    (fun p₁ ↦ prod.fst ≫ Pi.π P₁.typeOf p₁)
    (fun p₂ ↦ prod.snd ≫ Pi.π P₂.typeOf p₂)

/-- Dependent product sends coproducts in `TFS_C` to binary products in `C`, giving
`dProd(P₁ + P₂) ≅ dProd(P₁) × dProd(P₂)` (Lemma 3.4). -/
noncomputable def depProdSumIso (P₁ P₂ : TypedFinSet C) :
    depProdObj (P₁.sum P₂) ≅ depProdObj P₁ ⨯ depProdObj P₂ where
  hom := prod.lift
    (depProdHom (TypedFinSetHom.inl P₁ P₂))
    (depProdHom (TypedFinSetHom.inr P₁ P₂))
  inv := Pi.lift (depProdSumInvFun P₁ P₂)
  hom_inv_id := by
    apply Pi.hom_ext
    intro x
    rw [Category.assoc, pi_lift_π, Category.id_comp]
    refine TypedFinSet.sumCases (motive := fun x ↦
      prod.lift (depProdHom (TypedFinSetHom.inl P₁ P₂))
        (depProdHom (TypedFinSetHom.inr P₁ P₂)) ≫ depProdSumInvFun P₁ P₂ x =
        Pi.π (P₁.sum P₂).typeOf x) ?_ ?_ x
    · intro p₁
      change prod.lift _ _ ≫ prod.fst ≫ Pi.π P₁.typeOf p₁ =
        Pi.π (P₁.sum P₂).typeOf (TypedFinSetHom.inl P₁ P₂ p₁)
      rw [prod.lift_fst_assoc, depProdHom_π]
      change Pi.π (P₁.sum P₂).typeOf _ ≫ eqToHom rfl = _
      simp
    · intro p₂
      change prod.lift _ _ ≫ prod.snd ≫ Pi.π P₂.typeOf p₂ =
        Pi.π (P₁.sum P₂).typeOf (TypedFinSetHom.inr P₁ P₂ p₂)
      rw [prod.lift_snd_assoc, depProdHom_π]
      change Pi.π (P₁.sum P₂).typeOf _ ≫ eqToHom rfl = _
      simp
  inv_hom_id := by
    apply prod.hom_ext
    · apply Pi.hom_ext
      intro p₁
      simp only [Category.assoc, Category.id_comp]
      rw [prod.lift_fst_assoc, depProdHom_π, pi_lift_π_assoc]
      change (prod.fst ≫ Pi.π P₁.typeOf p₁) ≫ eqToHom rfl = prod.fst ≫ Pi.π P₁.typeOf p₁
      simp
    · apply Pi.hom_ext
      intro p₂
      simp only [Category.assoc, Category.id_comp]
      rw [prod.lift_snd_assoc, depProdHom_π, pi_lift_π_assoc]
      change (prod.snd ≫ Pi.π P₂.typeOf p₂) ≫ eqToHom rfl = prod.snd ≫ Pi.π P₂.typeOf p₂
      simp

@[reassoc (attr := simp)]
lemma depProdSumIso_hom_fst (P₁ P₂ : TypedFinSet C) :
    (depProdSumIso P₁ P₂).hom ≫ prod.fst = depProdHom (TypedFinSetHom.inl P₁ P₂) := by
  dsimp only [depProdSumIso]
  exact prod.lift_fst _ _

@[reassoc (attr := simp)]
lemma depProdSumIso_hom_snd (P₁ P₂ : TypedFinSet C) :
    (depProdSumIso P₁ P₂).hom ≫ prod.snd = depProdHom (TypedFinSetHom.inr P₁ P₂) := by
  dsimp only [depProdSumIso]
  exact prod.lift_snd _ _

@[reassoc (attr := simp)]
lemma depProdSumIso_inv_π_inlPort (P₁ P₂ : TypedFinSet C) (p₁ : P₁.ports) :
    (depProdSumIso P₁ P₂).inv ≫ Pi.π (P₁.sum P₂).typeOf (TypedFinSet.inlPort p₁) =
      prod.fst ≫ Pi.π P₁.typeOf p₁ := by
  dsimp only [depProdSumIso]
  exact pi_lift_π (f := (P₁.sum P₂).typeOf) (depProdSumInvFun P₁ P₂) (TypedFinSet.inlPort p₁)

@[reassoc (attr := simp)]
lemma depProdSumIso_inv_π_inrPort (P₁ P₂ : TypedFinSet C) (p₂ : P₂.ports) :
    (depProdSumIso P₁ P₂).inv ≫ Pi.π (P₁.sum P₂).typeOf (TypedFinSet.inrPort p₂) =
      prod.snd ≫ Pi.π P₂.typeOf p₂ := by
  dsimp only [depProdSumIso]
  exact pi_lift_π (f := (P₁.sum P₂).typeOf) (depProdSumInvFun P₁ P₂) (TypedFinSet.inrPort p₂)

lemma depProdSumIso_natural {P₁ Q₁ P₂ Q₂ : TypedFinSet C} (γ₁ : P₁ ⟶ Q₁) (γ₂ : P₂ ⟶ Q₂) :
    depProdHom (TypedFinSetHom.sumMap γ₁ γ₂) ≫ (depProdSumIso P₁ P₂).hom =
      (depProdSumIso Q₁ Q₂).hom ≫ prod.map (depProdHom γ₁) (depProdHom γ₂) := by
  apply prod.hom_ext
  · rw [Category.assoc, depProdSumIso_hom_fst, Category.assoc, prod.map_fst,
      depProdSumIso_hom_fst_assoc, ← depProdHom_comp, ← depProdHom_comp]
    congr 1
  · rw [Category.assoc, depProdSumIso_hom_snd, Category.assoc, prod.map_snd,
      depProdSumIso_hom_snd_assoc, ← depProdHom_comp, ← depProdHom_comp]
    congr 1

end CategoricalDepProdSum

/-! ### 3. Concrete `Type`-Valued Dependent Products (`TypeProd`) -/

/-- Concrete dependent product `(p : P.ports) → P.typeOf p` for `Type`-typed finite sets. -/
abbrev TypeProd (P : TypedFinSet (Type w)) : Type w :=
  ∀ p : P.ports, P.typeOf p

/-- Evaluation map `TypeProd Q → TypeProd P` induced by a typed function `γ : P ⟶ Q`. -/
def typeProdMap {P Q : TypedFinSet (Type w)} (γ : P ⟶ Q) (x : TypeProd Q) : TypeProd P :=
  fun p ↦ cast (γ.type_eq_apply p) (x (γ p))

lemma typeProdMap_apply {P Q : TypedFinSet (Type w)} (γ : P ⟶ Q) (x : TypeProd Q) (p : P.ports) :
    typeProdMap γ x p = cast (γ.type_eq_apply p) (x (γ p)) := by
  rfl

/-- Evaluate `typeProdMap γ x p` when `γ p = q` is known explicitly. -/
lemma typeProdMap_apply_of_eq {P Q : TypedFinSet (Type w)} (γ : P ⟶ Q) (x : TypeProd Q)
    (p : P.ports) {q : Q.ports} (hq : γ p = q) :
    typeProdMap γ x p = cast (hq ▸ γ.type_eq_apply p) (x q) := by
  rw [typeProdMap_apply]
  subst hq
  rfl

@[simp]
lemma typeProdMap_id (P : TypedFinSet (Type w)) (x : TypeProd P) :
    typeProdMap (𝟙 P) x = x := by rfl

@[simp]
lemma typeProdMap_comp {P Q R : TypedFinSet (Type w)} (γ : P ⟶ Q) (δ : Q ⟶ R)
    (x : TypeProd R) :
    typeProdMap (γ ≫ δ) x = typeProdMap γ (typeProdMap δ x) := by
  funext p
  simp only [typeProdMap_apply]
  have h1 := δ.type_eq_apply (γ p)
  have h2 := γ.type_eq_apply p
  have h3 : (γ ≫ δ).type_eq_apply p = h1.trans h2 := rfl
  rw [h3]
  exact (cast_cast h1 h2 (x (δ (γ p)))).symm

@[simp]
lemma typeProdMap_inl {P Q : TypedFinSet (Type w)} (x : TypeProd (P.sum Q)) (p : P.ports) :
    typeProdMap (TypedFinSetHom.inl P Q) x p = x (TypedFinSet.inlPort p) := by
  rfl

@[simp]
lemma typeProdMap_inr {P Q : TypedFinSet (Type w)} (x : TypeProd (P.sum Q)) (q : Q.ports) :
    typeProdMap (TypedFinSetHom.inr P Q) x q = x (TypedFinSet.inrPort q) := by
  rfl

/-- Equivalence `TypeProd (P + Q) ≃ TypeProd P × TypeProd Q`. -/
def typeProdSumEquiv (P Q : TypedFinSet (Type w)) :
    TypeProd (P.sum Q) ≃ TypeProd P × TypeProd Q where
  toFun x := (fun p ↦ x (TypedFinSet.inlPort p), fun q ↦ x (TypedFinSet.inrPort q))
  invFun p := TypedFinSet.sumCases p.1 p.2
  left_inv _ := funext <| TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl

@[simp]
lemma typeProdSumEquiv_apply_fst (P Q : TypedFinSet (Type w)) (x : TypeProd (P.sum Q)) :
    (typeProdSumEquiv P Q x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by
  rfl

@[simp]
lemma typeProdSumEquiv_apply_snd (P Q : TypedFinSet (Type w)) (x : TypeProd (P.sum Q)) :
    (typeProdSumEquiv P Q x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by
  rfl

@[simp]
lemma typeProdSumEquiv_symm_inlPort (P Q : TypedFinSet (Type w)) (x : TypeProd P) (y : TypeProd Q)
    (p : P.ports) :
    (typeProdSumEquiv P Q).symm (x, y) (TypedFinSet.inlPort p) = x p := by
  rfl

@[simp]
lemma typeProdSumEquiv_symm_inrPort (P Q : TypedFinSet (Type w)) (x : TypeProd P) (y : TypeProd Q)
    (q : Q.ports) :
    (typeProdSumEquiv P Q).symm (x, y) (TypedFinSet.inrPort q) = y q := by
  rfl

/-- Equivalence `TypeProd 0 ≃ PUnit`. -/
def typeProdEmptyEquiv : TypeProd (TypedFinSet.empty (Type w)) ≃ PUnit where
  toFun _ := .unit
  invFun _ e := TypedFinSet.emptyElim e
  left_inv _ := funext fun e ↦ TypedFinSet.emptyElim e
  right_inv _ := rfl

/-- Equivalence `TypeProd (ofSingle A) ≃ A`. -/
def typeProdSingleEquiv (A : Type w) : TypeProd (TypedFinSet.ofSingle A) ≃ A where
  toFun x := x (TypedFinSet.singlePort A)
  invFun a _ := a
  left_inv x := funext fun p ↦ by rw [TypedFinSet.eq_singlePort A p]
  right_inv _ := rfl

@[simp]
lemma typeProdSingleEquiv_apply (A : Type w) (x : TypeProd (TypedFinSet.ofSingle A)) :
    typeProdSingleEquiv A x = x (TypedFinSet.singlePort A) := by
  rfl

@[simp]
lemma typeProdSingleEquiv_symm_apply (A : Type w) (a : A) (p : (TypedFinSet.ofSingle A).ports) :
    (typeProdSingleEquiv A).symm a p = a := by
  rfl

/-- Canonical isomorphism in `Type w` between `depProdObj P` and `TypeProd P`. -/
noncomputable def depProdIsoTypeProd (P : TypedFinSet (Type w)) :
    depProdObj P ≅ TypeProd P :=
  Limits.Types.productIso P.typeOf

private lemma eqToHom_apply_eq_cast {α β : Type w} (h : α = β) (a : α) :
    (eqToHom h : α ⟶ β) a = cast h a := by
  subst h
  rfl

lemma depProdIsoTypeProd_natural {P Q : TypedFinSet (Type w)} (γ : P ⟶ Q) :
    depProdHom γ ≫ (depProdIsoTypeProd P).hom =
      (depProdIsoTypeProd Q).hom ≫ ↾typeProdMap γ := by
  ext x p
  change (depProdIsoTypeProd P).hom (depProdHom γ x) p =
    typeProdMap γ ((depProdIsoTypeProd Q).hom x) p
  rw [typeProdMap_apply]
  have hL : (depProdIsoTypeProd P).hom (depProdHom γ x) p =
      (depProdHom γ ≫ Pi.π P.typeOf p) x := by
    have h := Types.productIso_hom_comp_eval P.typeOf p
    exact ConcreteCategory.congr_hom h (depProdHom γ x)
  have hR : (depProdIsoTypeProd Q).hom x (γ p) = Pi.π Q.typeOf (γ p) x := by
    have h := Types.productIso_hom_comp_eval Q.typeOf (γ p)
    exact ConcreteCategory.congr_hom h x
  rw [hL, hR, depProdHom_π, types_comp_apply]
  exact eqToHom_apply_eq_cast (γ.type_eq_apply p) _

end Papers.arxiv_1512_00802
