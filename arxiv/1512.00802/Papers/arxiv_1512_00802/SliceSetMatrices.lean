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

public import Papers.arxiv_1512_00802.SetMatrices

/-!
# Matrices of Sets Over a Wiring Algebra (`MatS_Q`)

Formalizes the `Q`-slice matrices-of-sets wiring-diagram algebra `MatS_Q` from Section 4.4.4 of
David I. Spivak, *The steady states of coupled dynamical systems compose according to matrix
arithmetic* (`arXiv:1512.00802v2`), proved under standard Lean axioms:

1. **Port equivalences under box pushforward** (`mapParInEquiv`, `mapParOutEquiv`, `mapEmptyEquiv`):
   canonical dependent-product equivalences for `(X₁ ⊞ X₂).map U` and `(□).map U` together with
   evaluation formulas for `vinp` and `voutp` on pushed-forward parallel, associator, unitor, and
   braiding wiring diagrams.
2. **Slice matrices of sets** (`SliceSetMatrix`, `SetSliceMatrix`, `SliceSetMatrix.unit`,
   `SliceSetMatrix.par`, `SliceSetMatrix.wire`): pairs `(M, m)` consisting of an underlying matrix
   of sets `M : SetMatrix (X.map U)` and a `Q`-assignment `m_{i, j} : M_{i, j} → Q(X)` for an
   arbitrary port-type carrier `U : C → Type w` and lax braided functor `Q : Box C ⥤ Type v`.
3. **Isomorphisms and symmetric monoidal functor** (`SliceSetMatrix.Iso`, `MatSQQuot`,
   `MatSQFunctor`, `instLaxMonoidalMatSQFunctor`, `instLaxBraidedMatSQFunctor`): entrywise
   assignment-preserving bijections, coherence isomorphisms inherited from `Q`, quotient by
   isomorphism, forgetful map to `MatSQuot`, and the lax braided functor
   `MatS_Q : Box C ⥤ Type (max (w + 1) v)`.

## Main declarations

- `Papers.arxiv_1512_00802.mapParInEquiv`, `Papers.arxiv_1512_00802.mapParOutEquiv`
- `Papers.arxiv_1512_00802.SliceSetMatrix`, `Papers.arxiv_1512_00802.SetSliceMatrix`
- `Papers.arxiv_1512_00802.SliceSetMatrix.unit`, `Papers.arxiv_1512_00802.SliceSetMatrix.par`,
  `Papers.arxiv_1512_00802.SliceSetMatrix.wire`
- `Papers.arxiv_1512_00802.SliceSetMatrix.Iso`
- `Papers.arxiv_1512_00802.MatSQQuot`, `Papers.arxiv_1512_00802.MatSQQuot.forget`
- `Papers.arxiv_1512_00802.MatSQFunctor`
- `Papers.arxiv_1512_00802.instLaxMonoidalMatSQFunctor`
- `Papers.arxiv_1512_00802.instLaxBraidedMatSQFunctor`

## Source correspondence

- Definition 4.43 (`DS--Invariant.tex:2467-2479`): `SliceSetMatrix`, `SetSliceMatrix`,
  `SliceSetMatrix.unit`, `SliceSetMatrix.par`, `SliceSetMatrix.wire`.
- Theorem 4.44 (`DS--Invariant.tex:2482-2486`): `MatSQQuot`, `MatSQFunctor`,
  `instLaxMonoidalMatSQFunctor`, `instLaxBraidedMatSQFunctor`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory

universe u v w

/-! ### 1. Port Equivalences for `Box.map` -/

section MapPortEquivs

variable {C : Type u}

/-- Canonical equivalence `((X₁ ⊞ X₂).map U).inVal ≃ (X₁.map U).inVal × (X₂.map U).inVal`. -/
def mapParInEquiv (U : C → Type w) (X₁ X₂ : Box C) :
    ((X₁.par X₂).map U).inVal ≃ (X₁.map U).inVal × (X₂.map U).inVal where
  toFun x := (fun p ↦ x (TypedFinSet.inlPort p), fun q ↦ x (TypedFinSet.inrPort q))
  invFun p := TypedFinSet.sumCases p.1 p.2
  left_inv _ := funext <| TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl

/-- Canonical equivalence `((X₁ ⊞ X₂).map U).outVal ≃ (X₁.map U).outVal × (X₂.map U).outVal`. -/
def mapParOutEquiv (U : C → Type w) (X₁ X₂ : Box C) :
    ((X₁.par X₂).map U).outVal ≃ (X₁.map U).outVal × (X₂.map U).outVal where
  toFun x := (fun p ↦ x (TypedFinSet.inlPort p), fun q ↦ x (TypedFinSet.inrPort q))
  invFun p := TypedFinSet.sumCases p.1 p.2
  left_inv _ := funext <| TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl

/-- Canonical equivalence `TypeProd ((TypedFinSet.empty C).map U) ≃ PUnit`. -/
def mapEmptyEquiv (U : C → Type w) :
    TypeProd ((TypedFinSet.empty C).map U) ≃ PUnit.{w + 1} where
  toFun _ := .unit
  invFun _ e := TypedFinSet.emptyElim (C := C) e
  left_inv _ := funext fun e ↦ TypedFinSet.emptyElim (C := C) e
  right_inv _ := rfl

@[simp]
lemma mapParInEquiv_apply_fst (U : C → Type w) (X₁ X₂ : Box C) (x : ((X₁.par X₂).map U).inVal) :
    (mapParInEquiv U X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by
  rfl

@[simp]
lemma mapParInEquiv_apply_snd (U : C → Type w) (X₁ X₂ : Box C) (x : ((X₁.par X₂).map U).inVal) :
    (mapParInEquiv U X₁ X₂ x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by
  rfl

@[simp]
lemma mapParInEquiv_symm_inlPort (U : C → Type w) (X₁ X₂ : Box C)
    (x₁ : (X₁.map U).inVal) (x₂ : (X₂.map U).inVal) (p : (X₁.map U).inp.ports) :
    (mapParInEquiv U X₁ X₂).symm (x₁, x₂) (TypedFinSet.inlPort p) = x₁ p := by
  rfl

@[simp]
lemma mapParInEquiv_symm_inrPort (U : C → Type w) (X₁ X₂ : Box C)
    (x₁ : (X₁.map U).inVal) (x₂ : (X₂.map U).inVal) (q : (X₂.map U).inp.ports) :
    (mapParInEquiv U X₁ X₂).symm (x₁, x₂) (TypedFinSet.inrPort q) = x₂ q := by
  rfl

@[simp]
lemma mapParOutEquiv_apply_fst (U : C → Type w) (X₁ X₂ : Box C) (x : ((X₁.par X₂).map U).outVal) :
    (mapParOutEquiv U X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by
  rfl

@[simp]
lemma mapParOutEquiv_apply_snd (U : C → Type w) (X₁ X₂ : Box C) (x : ((X₁.par X₂).map U).outVal) :
    (mapParOutEquiv U X₁ X₂ x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by
  rfl

@[simp]
lemma mapParOutEquiv_symm_inlPort (U : C → Type w) (X₁ X₂ : Box C)
    (x₁ : (X₁.map U).outVal) (x₂ : (X₂.map U).outVal) (p : (X₁.map U).outp.ports) :
    (mapParOutEquiv U X₁ X₂).symm (x₁, x₂) (TypedFinSet.inlPort p) = x₁ p := by
  rfl

@[simp]
lemma mapParOutEquiv_symm_inrPort (U : C → Type w) (X₁ X₂ : Box C)
    (x₁ : (X₁.map U).outVal) (x₂ : (X₂.map U).outVal) (q : (X₂.map U).outp.ports) :
    (mapParOutEquiv U X₁ X₂).symm (x₁, x₂) (TypedFinSet.inrPort q) = x₂ q := by
  rfl

private lemma sumPort_cases_map {P Q : TypedFinSet C} (x : (P.sum Q).ports) :
    (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q) :=
  TypedFinSet.sumCases
    (motive := fun x ↦ (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

/-- Output evaluation of a pushed-forward parallel wiring diagram `(φ₁ ⊞ φ₂).map U`. -/
lemma voutp_map_par (U : C → Type w) {X₁ Y₁ X₂ Y₂ : Box C}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (k₁ : (X₁.map U).outVal) (k₂ : (X₂.map U).outVal) :
    mapParOutEquiv U Y₁ Y₂
        (voutp (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
          ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))) =
      (voutp (WiringDiagram.map U φ₁) k₁, voutp (WiringDiagram.map U φ₂) k₂) := by
  ext q
  · rw [mapParOutEquiv_apply_fst]
    obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv U Y₁.outp).surjective q
    have hq : WiringDiagram.outHom (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        (TypedFinSet.mapPortEquiv U (Y₁.par Y₂).outp (TypedFinSet.inlPort q')) =
        TypedFinSet.mapPortEquiv U (X₁.par X₂).outp
          (TypedFinSet.inlPort (WiringDiagram.outHom φ₁ q')) := by
      simp
    have hlhs := voutp_apply_of_eq (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
      ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))
      (TypedFinSet.mapPortEquiv U (Y₁.par Y₂).outp (TypedFinSet.inlPort q')) hq
      (congrArg U ((WiringDiagram.outHom φ₁).type_eq_apply q'))
    have hrhs := voutp_apply_of_eq (WiringDiagram.map U φ₁) k₁
      (TypedFinSet.mapPortEquiv U Y₁.outp q')
      (q := TypedFinSet.mapPortEquiv U X₁.outp (WiringDiagram.outHom φ₁ q'))
      (by simp) (congrArg U ((WiringDiagram.outHom φ₁).type_eq_apply q'))
    exact hlhs.trans hrhs.symm
  · rw [mapParOutEquiv_apply_snd]
    obtain ⟨q', rfl⟩ := (TypedFinSet.mapPortEquiv U Y₂.outp).surjective q
    have hq : WiringDiagram.outHom (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        (TypedFinSet.mapPortEquiv U (Y₁.par Y₂).outp (TypedFinSet.inrPort q')) =
        TypedFinSet.mapPortEquiv U (X₁.par X₂).outp
          (TypedFinSet.inrPort (WiringDiagram.outHom φ₂ q')) := by
      simp
    have hlhs := voutp_apply_of_eq (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
      ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))
      (TypedFinSet.mapPortEquiv U (Y₁.par Y₂).outp (TypedFinSet.inrPort q')) hq
      (congrArg U ((WiringDiagram.outHom φ₂).type_eq_apply q'))
    have hrhs := voutp_apply_of_eq (WiringDiagram.map U φ₂) k₂
      (TypedFinSet.mapPortEquiv U Y₂.outp q')
      (q := TypedFinSet.mapPortEquiv U X₂.outp (WiringDiagram.outHom φ₂ q'))
      (by simp) (congrArg U ((WiringDiagram.outHom φ₂).type_eq_apply q'))
    exact hlhs.trans hrhs.symm

/-- Input evaluation of a pushed-forward parallel wiring diagram `(φ₁ ⊞ φ₂).map U`. -/
lemma vinp_map_par (U : C → Type w) {X₁ Y₁ X₂ Y₂ : Box C}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (i₁ : (Y₁.map U).inVal) (i₂ : (Y₂.map U).inVal)
    (k₁ : (X₁.map U).outVal) (k₂ : (X₂.map U).outVal) :
    mapParInEquiv U X₁ X₂
        (vinp (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
          ((mapParInEquiv U Y₁ Y₂).symm (i₁, i₂), (mapParOutEquiv U X₁ X₂).symm (k₁, k₂))) =
      (vinp (WiringDiagram.map U φ₁) (i₁, k₁), vinp (WiringDiagram.map U φ₂) (i₂, k₂)) := by
  ext p
  · rw [mapParInEquiv_apply_fst]
    obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv U X₁.inp).surjective p
    rcases sumPort_cases_map (WiringDiagram.inHom φ₁ p') with ⟨y, h⟩ | ⟨x', h⟩
    · have ht : Y₁.inp.typeOf y = X₁.inp.typeOf p' := by
        have ht0 := (WiringDiagram.inHom φ₁).type_eq_apply p'; rw [h] at ht0; exact ht0
      have hlhs := vinp_apply_inlPort (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        ((mapParInEquiv U Y₁ Y₂).symm (i₁, i₂)) ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))
        (TypedFinSet.mapPortEquiv U (X₁.par X₂).inp (TypedFinSet.inlPort p'))
        (q := TypedFinSet.mapPortEquiv U (Y₁.par Y₂).inp (TypedFinSet.inlPort y))
        (by simp [h]) (congrArg U ht)
      have hrhs := vinp_apply_inlPort (WiringDiagram.map U φ₁) i₁ k₁
        (TypedFinSet.mapPortEquiv U X₁.inp p')
        (q := TypedFinSet.mapPortEquiv U Y₁.inp y) (by simp [h]) (congrArg U ht)
      exact hlhs.trans hrhs.symm
    · have ht : X₁.outp.typeOf x' = X₁.inp.typeOf p' := by
        have ht0 := (WiringDiagram.inHom φ₁).type_eq_apply p'; rw [h] at ht0; exact ht0
      have hlhs := vinp_apply_inrPort (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        ((mapParInEquiv U Y₁ Y₂).symm (i₁, i₂)) ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))
        (TypedFinSet.mapPortEquiv U (X₁.par X₂).inp (TypedFinSet.inlPort p'))
        (q := TypedFinSet.mapPortEquiv U (X₁.par X₂).outp (TypedFinSet.inlPort x'))
        (by simp [h]) (congrArg U ht)
      have hrhs := vinp_apply_inrPort (WiringDiagram.map U φ₁) i₁ k₁
        (TypedFinSet.mapPortEquiv U X₁.inp p')
        (q := TypedFinSet.mapPortEquiv U X₁.outp x') (by simp [h]) (congrArg U ht)
      exact hlhs.trans hrhs.symm
  · rw [mapParInEquiv_apply_snd]
    obtain ⟨p', rfl⟩ := (TypedFinSet.mapPortEquiv U X₂.inp).surjective p
    rcases sumPort_cases_map (WiringDiagram.inHom φ₂ p') with ⟨y, h⟩ | ⟨x', h⟩
    · have ht : Y₂.inp.typeOf y = X₂.inp.typeOf p' := by
        have ht0 := (WiringDiagram.inHom φ₂).type_eq_apply p'; rw [h] at ht0; exact ht0
      have hlhs := vinp_apply_inlPort (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        ((mapParInEquiv U Y₁ Y₂).symm (i₁, i₂)) ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))
        (TypedFinSet.mapPortEquiv U (X₁.par X₂).inp (TypedFinSet.inrPort p'))
        (q := TypedFinSet.mapPortEquiv U (Y₁.par Y₂).inp (TypedFinSet.inrPort y))
        (by simp [h]) (congrArg U ht)
      have hrhs := vinp_apply_inlPort (WiringDiagram.map U φ₂) i₂ k₂
        (TypedFinSet.mapPortEquiv U X₂.inp p')
        (q := TypedFinSet.mapPortEquiv U Y₂.inp y) (by simp [h]) (congrArg U ht)
      exact hlhs.trans hrhs.symm
    · have ht : X₂.outp.typeOf x' = X₂.inp.typeOf p' := by
        have ht0 := (WiringDiagram.inHom φ₂).type_eq_apply p'; rw [h] at ht0; exact ht0
      have hlhs := vinp_apply_inrPort (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        ((mapParInEquiv U Y₁ Y₂).symm (i₁, i₂)) ((mapParOutEquiv U X₁ X₂).symm (k₁, k₂))
        (TypedFinSet.mapPortEquiv U (X₁.par X₂).inp (TypedFinSet.inrPort p'))
        (q := TypedFinSet.mapPortEquiv U (X₁.par X₂).outp (TypedFinSet.inrPort x'))
        (by simp [h]) (congrArg U ht)
      have hrhs := vinp_apply_inrPort (WiringDiagram.map U φ₂) i₂ k₂
        (TypedFinSet.mapPortEquiv U X₂.inp p')
        (q := TypedFinSet.mapPortEquiv U X₂.outp x') (by simp [h]) (congrArg U ht)
      exact hlhs.trans hrhs.symm

private def mapAssocOutEquiv (U : C → Type w) (X Y Z : Box C) :
    (((X.par Y).par Z).map U).outVal ≃ ((X.par (Y.par Z)).map U).outVal :=
  ((mapParOutEquiv U (X.par Y) Z).trans
    (Equiv.prodCongr (mapParOutEquiv U X Y) (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (mapParOutEquiv U Y Z).symm).trans
        (mapParOutEquiv U X (Y.par Z)).symm))

private def mapAssocInFun (U : C → Type w) (X Y Z : Box C)
    (i : ((X.par (Y.par Z)).map U).inVal) : (((X.par Y).par Z).map U).inVal :=
  (mapParInEquiv U (X.par Y) Z).symm
    ((mapParInEquiv U X Y).symm
      ((mapParInEquiv U X (Y.par Z) i).1,
       (mapParInEquiv U Y Z (mapParInEquiv U X (Y.par Z) i).2).1),
     (mapParInEquiv U Y Z (mapParInEquiv U X (Y.par Z) i).2).2)

private lemma vinp_map_associator (U : C → Type w) (X Y Z : Box C)
    (i : ((X.par (Y.par Z)).map U).inVal) (k : (((X.par Y).par Z).map U).outVal) :
    vinp (WiringDiagram.map U (α_ X Y Z).hom) (i, k) = mapAssocInFun U X Y Z i := by
  funext p
  refine TypedFinSet.sumCases
    (motive := fun p ↦
      vinp (WiringDiagram.map U (α_ X Y Z).hom) (i, k) p = mapAssocInFun U X Y Z i p)
    (TypedFinSet.sumCases
      (fun p₁ ↦ by
        obtain ⟨q₁, rfl⟩ := (TypedFinSet.mapPortEquiv U X.inp).surjective p₁
        exact vinp_apply_inlPort (WiringDiagram.map U (α_ X Y Z).hom) i k
          (TypedFinSet.mapPortEquiv U ((X.par Y).par Z).inp
            (TypedFinSet.inlPort (TypedFinSet.inlPort q₁)))
          (q := TypedFinSet.mapPortEquiv U (X.par (Y.par Z)).inp (TypedFinSet.inlPort q₁))
          (by simp) rfl)
      (fun p₂ ↦ by
        obtain ⟨q₂, rfl⟩ := (TypedFinSet.mapPortEquiv U Y.inp).surjective p₂
        exact vinp_apply_inlPort (WiringDiagram.map U (α_ X Y Z).hom) i k
          (TypedFinSet.mapPortEquiv U ((X.par Y).par Z).inp
            (TypedFinSet.inlPort (TypedFinSet.inrPort q₂)))
          (q := TypedFinSet.mapPortEquiv U (X.par (Y.par Z)).inp
            (TypedFinSet.inrPort (TypedFinSet.inlPort q₂)))
          (by simp) rfl))
    (fun p₃ ↦ by
      obtain ⟨q₃, rfl⟩ := (TypedFinSet.mapPortEquiv U Z.inp).surjective p₃
      exact vinp_apply_inlPort (WiringDiagram.map U (α_ X Y Z).hom) i k
        (TypedFinSet.mapPortEquiv U ((X.par Y).par Z).inp (TypedFinSet.inrPort q₃))
        (q := TypedFinSet.mapPortEquiv U (X.par (Y.par Z)).inp
          (TypedFinSet.inrPort (TypedFinSet.inrPort q₃)))
        (by simp) rfl) p

private lemma voutp_map_associator (U : C → Type w) (X Y Z : Box C)
    (k : (((X.par Y).par Z).map U).outVal) :
    voutp (WiringDiagram.map U (α_ X Y Z).hom) k = mapAssocOutEquiv U X Y Z k := by
  funext p
  refine TypedFinSet.sumCases
    (motive := fun p ↦
      voutp (WiringDiagram.map U (α_ X Y Z).hom) k p = mapAssocOutEquiv U X Y Z k p)
    (fun p₁ ↦ by
      obtain ⟨q₁, rfl⟩ := (TypedFinSet.mapPortEquiv U X.outp).surjective p₁
      exact voutp_apply_of_eq (WiringDiagram.map U (α_ X Y Z).hom) k
        (TypedFinSet.mapPortEquiv U (X.par (Y.par Z)).outp (TypedFinSet.inlPort q₁))
        (q := TypedFinSet.mapPortEquiv U ((X.par Y).par Z).outp
          (TypedFinSet.inlPort (TypedFinSet.inlPort q₁)))
        (by simp) rfl)
    (TypedFinSet.sumCases
      (fun p₂ ↦ by
        obtain ⟨q₂, rfl⟩ := (TypedFinSet.mapPortEquiv U Y.outp).surjective p₂
        exact voutp_apply_of_eq (WiringDiagram.map U (α_ X Y Z).hom) k
          (TypedFinSet.mapPortEquiv U (X.par (Y.par Z)).outp
            (TypedFinSet.inrPort (TypedFinSet.inlPort q₂)))
          (q := TypedFinSet.mapPortEquiv U ((X.par Y).par Z).outp
            (TypedFinSet.inlPort (TypedFinSet.inrPort q₂)))
          (by simp) rfl)
      (fun p₃ ↦ by
        obtain ⟨q₃, rfl⟩ := (TypedFinSet.mapPortEquiv U Z.outp).surjective p₃
        exact voutp_apply_of_eq (WiringDiagram.map U (α_ X Y Z).hom) k
          (TypedFinSet.mapPortEquiv U (X.par (Y.par Z)).outp
            (TypedFinSet.inrPort (TypedFinSet.inrPort q₃)))
          (q := TypedFinSet.mapPortEquiv U ((X.par Y).par Z).outp (TypedFinSet.inrPort q₃))
          (by simp) rfl)) p

private def mapLeftUnitorOutEquiv (U : C → Type w) (X : Box C) :
    (((Box.closed C).par X).map U).outVal ≃ (X.map U).outVal :=
  (mapParOutEquiv U (Box.closed C) X).trans
    ((Equiv.prodCongr (mapEmptyEquiv U) (Equiv.refl _)).trans (Equiv.punitProd _))

private def mapLeftUnitorInFun (U : C → Type w) (X : Box C) (i : (X.map U).inVal) :
    (((Box.closed C).par X).map U).inVal :=
  (mapParInEquiv U (Box.closed C) X).symm ((mapEmptyEquiv U).symm PUnit.unit, i)

private lemma vinp_map_leftUnitor (U : C → Type w) (X : Box C)
    (i : (X.map U).inVal) (k : (((Box.closed C).par X).map U).outVal) :
    vinp (WiringDiagram.map U (λ_ X).hom) (i, k) = mapLeftUnitorInFun U X i := by
  funext p
  refine TypedFinSet.sumCases
    (motive := fun p ↦
      vinp (WiringDiagram.map U (λ_ X).hom) (i, k) p = mapLeftUnitorInFun U X i p)
    (fun e ↦ TypedFinSet.emptyElim (C := C) e)
    (fun p₁ ↦ by
      obtain ⟨q₁, rfl⟩ := (TypedFinSet.mapPortEquiv U X.inp).surjective p₁
      exact vinp_apply_inlPort (WiringDiagram.map U (λ_ X).hom) i k
        (TypedFinSet.mapPortEquiv U ((Box.closed C).par X).inp (TypedFinSet.inrPort q₁))
        (q := TypedFinSet.mapPortEquiv U X.inp q₁) (by simp) rfl) p

private lemma voutp_map_leftUnitor (U : C → Type w) (X : Box C)
    (k : (((Box.closed C).par X).map U).outVal) :
    voutp (WiringDiagram.map U (λ_ X).hom) k = mapLeftUnitorOutEquiv U X k := by
  funext p
  obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv U X.outp).surjective p
  exact voutp_apply_of_eq (WiringDiagram.map U (λ_ X).hom) k
    (TypedFinSet.mapPortEquiv U X.outp q)
    (q := TypedFinSet.mapPortEquiv U ((Box.closed C).par X).outp (TypedFinSet.inrPort q))
    (by simp) rfl

private def mapRightUnitorOutEquiv (U : C → Type w) (X : Box C) :
    ((X.par (Box.closed C)).map U).outVal ≃ (X.map U).outVal :=
  (mapParOutEquiv U X (Box.closed C)).trans
    ((Equiv.prodCongr (Equiv.refl _) (mapEmptyEquiv U)).trans (Equiv.prodPUnit _))

private def mapRightUnitorInFun (U : C → Type w) (X : Box C) (i : (X.map U).inVal) :
    ((X.par (Box.closed C)).map U).inVal :=
  (mapParInEquiv U X (Box.closed C)).symm (i, (mapEmptyEquiv U).symm PUnit.unit)

private lemma vinp_map_rightUnitor (U : C → Type w) (X : Box C)
    (i : (X.map U).inVal) (k : ((X.par (Box.closed C)).map U).outVal) :
    vinp (WiringDiagram.map U (ρ_ X).hom) (i, k) = mapRightUnitorInFun U X i := by
  funext p
  refine TypedFinSet.sumCases
    (motive := fun p ↦
      vinp (WiringDiagram.map U (ρ_ X).hom) (i, k) p = mapRightUnitorInFun U X i p)
    (fun p₁ ↦ by
      obtain ⟨q₁, rfl⟩ := (TypedFinSet.mapPortEquiv U X.inp).surjective p₁
      exact vinp_apply_inlPort (WiringDiagram.map U (ρ_ X).hom) i k
        (TypedFinSet.mapPortEquiv U (X.par (Box.closed C)).inp (TypedFinSet.inlPort q₁))
        (q := TypedFinSet.mapPortEquiv U X.inp q₁) (by simp) rfl)
    (fun e ↦ TypedFinSet.emptyElim (C := C) e) p

private lemma voutp_map_rightUnitor (U : C → Type w) (X : Box C)
    (k : ((X.par (Box.closed C)).map U).outVal) :
    voutp (WiringDiagram.map U (ρ_ X).hom) k = mapRightUnitorOutEquiv U X k := by
  funext p
  obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv U X.outp).surjective p
  exact voutp_apply_of_eq (WiringDiagram.map U (ρ_ X).hom) k
    (TypedFinSet.mapPortEquiv U X.outp q)
    (q := TypedFinSet.mapPortEquiv U (X.par (Box.closed C)).outp (TypedFinSet.inlPort q))
    (by simp) rfl

private def mapBraidingOutEquiv (U : C → Type w) (X Y : Box C) :
    ((X.par Y).map U).outVal ≃ ((Y.par X).map U).outVal :=
  (mapParOutEquiv U X Y).trans ((Equiv.prodComm _ _).trans (mapParOutEquiv U Y X).symm)

private def mapBraidingInFun (U : C → Type w) (X Y : Box C)
    (i : ((Y.par X).map U).inVal) : ((X.par Y).map U).inVal :=
  (mapParInEquiv U X Y).symm ((mapParInEquiv U Y X i).2, (mapParInEquiv U Y X i).1)

private lemma vinp_map_braiding (U : C → Type w) (X Y : Box C)
    (i : ((Y.par X).map U).inVal) (k : ((X.par Y).map U).outVal) :
    vinp (WiringDiagram.map U (β_ X Y).hom) (i, k) = mapBraidingInFun U X Y i := by
  funext p
  refine TypedFinSet.sumCases
    (motive := fun p ↦
      vinp (WiringDiagram.map U (β_ X Y).hom) (i, k) p = mapBraidingInFun U X Y i p)
    (fun p₁ ↦ by
      obtain ⟨q₁, rfl⟩ := (TypedFinSet.mapPortEquiv U X.inp).surjective p₁
      exact vinp_apply_inlPort (WiringDiagram.map U (β_ X Y).hom) i k
        (TypedFinSet.mapPortEquiv U (X.par Y).inp (TypedFinSet.inlPort q₁))
        (q := TypedFinSet.mapPortEquiv U (Y.par X).inp (TypedFinSet.inrPort q₁)) (by simp) rfl)
    (fun p₂ ↦ by
      obtain ⟨q₂, rfl⟩ := (TypedFinSet.mapPortEquiv U Y.inp).surjective p₂
      exact vinp_apply_inlPort (WiringDiagram.map U (β_ X Y).hom) i k
        (TypedFinSet.mapPortEquiv U (X.par Y).inp (TypedFinSet.inrPort q₂))
        (q := TypedFinSet.mapPortEquiv U (Y.par X).inp (TypedFinSet.inlPort q₂)) (by simp) rfl) p

private lemma voutp_map_braiding (U : C → Type w) (X Y : Box C)
    (k : ((X.par Y).map U).outVal) :
    voutp (WiringDiagram.map U (β_ X Y).hom) k = mapBraidingOutEquiv U X Y k := by
  funext p
  refine TypedFinSet.sumCases
    (motive := fun p ↦
      voutp (WiringDiagram.map U (β_ X Y).hom) k p = mapBraidingOutEquiv U X Y k p)
    (fun p₁ ↦ by
      obtain ⟨q₁, rfl⟩ := (TypedFinSet.mapPortEquiv U Y.outp).surjective p₁
      exact voutp_apply_of_eq (WiringDiagram.map U (β_ X Y).hom) k
        (TypedFinSet.mapPortEquiv U (Y.par X).outp (TypedFinSet.inlPort q₁))
        (q := TypedFinSet.mapPortEquiv U (X.par Y).outp (TypedFinSet.inrPort q₁)) (by simp) rfl)
    (fun p₂ ↦ by
      obtain ⟨q₂, rfl⟩ := (TypedFinSet.mapPortEquiv U X.outp).surjective p₂
      exact voutp_apply_of_eq (WiringDiagram.map U (β_ X Y).hom) k
        (TypedFinSet.mapPortEquiv U (Y.par X).outp (TypedFinSet.inrPort q₂))
        (q := TypedFinSet.mapPortEquiv U (X.par Y).outp (TypedFinSet.inlPort q₂)) (by simp) rfl) p

end MapPortEquivs

/-! ### 2. Slice Matrices of Sets (Definition 4.43) -/

/-- An `X`-matrix of sets equipped with a `Q`-assignment
(Definition 4.43). -/
structure SliceSetMatrix {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v) (X : Box C) :
    Type (max (w + 1) v) where
  /-- The underlying `(X.map U).inVal × (X.map U).outVal`-matrix of sets. -/
  sets : SetMatrix (X.map U)
  /-- The `Q`-assignment sending each entry element to an element of `Q.obj X`. -/
  assign : ∀ (i : (X.map U).inVal) (j : (X.map U).outVal), sets (i, j) → Q.obj X

/-- Specialization of `SliceSetMatrix` to `Type`-boxes (`U = id`). -/
abbrev SetSliceMatrix (Q : Box (Type w) ⥤ Type v) : Box (Type w) → Type (max (w + 1) v) :=
  SliceSetMatrix id Q

namespace SliceSetMatrix

variable {C : Type u}

/-- Unit slice matrix of sets on the closed box `□`, with constant assignment `ε_Q (⋆)`
(Definition 4.43). -/
@[expose] def unit (U : C → Type w) (Q : Box C ⥤ Type v) [Q.LaxMonoidal] :
    SliceSetMatrix U Q (Box.closed C) where
  sets _ := PUnit.{w + 1}
  assign _ _ _ := Functor.LaxMonoidal.ε Q PUnit.unit

/-- Parallel composition of slice matrices of sets
(Definition 4.43). -/
@[expose] def par {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X₁ X₂ : Box C} (M₁ : SliceSetMatrix U Q X₁) (M₂ : SliceSetMatrix U Q X₂) :
    SliceSetMatrix U Q (X₁.par X₂) where
  sets p :=
    M₁.sets ((mapParInEquiv U X₁ X₂ p.1).1, (mapParOutEquiv U X₁ X₂ p.2).1) ×
    M₂.sets ((mapParInEquiv U X₁ X₂ p.1).2, (mapParOutEquiv U X₁ X₂ p.2).2)
  assign i j x :=
    Functor.LaxMonoidal.μ Q X₁ X₂
      (M₁.assign (mapParInEquiv U X₁ X₂ i).1 (mapParOutEquiv U X₁ X₂ j).1 x.1,
       M₂.assign (mapParInEquiv U X₁ X₂ i).2 (mapParOutEquiv U X₁ X₂ j).2 x.2)

/-- Wiring action `MatS_Q(φ)(M, m)` along `φ : X ⟶ Y`
(Definition 4.43). -/
@[expose] def wire {U : C → Type w} {Q : Box C ⥤ Type v}
    {X Y : Box C} (φ : X ⟶ Y) (M : SliceSetMatrix U Q X) :
    SliceSetMatrix U Q Y where
  sets := M.sets.wire (WiringDiagram.map U φ)
  assign i _ s := Q.map φ (M.assign (vinp (WiringDiagram.map U φ) (i, s.1.1)) s.1.1 s.2)

@[simp]
lemma unit_sets (U : C → Type w) (Q : Box C ⥤ Type v) [Q.LaxMonoidal]
    (i : ((Box.closed C).map U).inVal) (j : ((Box.closed C).map U).outVal) :
    (unit U Q).sets (i, j) = PUnit.{w + 1} :=
  rfl

@[simp]
lemma unit_assign (U : C → Type w) (Q : Box C ⥤ Type v) [Q.LaxMonoidal]
    (i : ((Box.closed C).map U).inVal) (j : ((Box.closed C).map U).outVal)
    (x : (unit U Q).sets (i, j)) :
    (unit U Q).assign i j x = Functor.LaxMonoidal.ε Q PUnit.unit :=
  rfl

@[simp]
lemma par_sets {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X₁ X₂ : Box C} (M₁ : SliceSetMatrix U Q X₁) (M₂ : SliceSetMatrix U Q X₂)
    (i : ((X₁.par X₂).map U).inVal) (j : ((X₁.par X₂).map U).outVal) :
    (M₁.par M₂).sets (i, j) =
      (M₁.sets ((mapParInEquiv U X₁ X₂ i).1, (mapParOutEquiv U X₁ X₂ j).1) ×
       M₂.sets ((mapParInEquiv U X₁ X₂ i).2, (mapParOutEquiv U X₁ X₂ j).2)) :=
  rfl

@[simp]
lemma par_assign {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X₁ X₂ : Box C} (M₁ : SliceSetMatrix U Q X₁) (M₂ : SliceSetMatrix U Q X₂)
    (i : ((X₁.par X₂).map U).inVal) (j : ((X₁.par X₂).map U).outVal)
    (x : (M₁.par M₂).sets (i, j)) :
    (M₁.par M₂).assign i j x =
      Functor.LaxMonoidal.μ Q X₁ X₂
        (M₁.assign (mapParInEquiv U X₁ X₂ i).1 (mapParOutEquiv U X₁ X₂ j).1 x.1,
         M₂.assign (mapParInEquiv U X₁ X₂ i).2 (mapParOutEquiv U X₁ X₂ j).2 x.2) :=
  rfl

@[simp]
lemma wire_sets {U : C → Type w} {Q : Box C ⥤ Type v}
    {X Y : Box C} (φ : X ⟶ Y) (M : SliceSetMatrix U Q X) :
    (M.wire φ).sets = M.sets.wire (WiringDiagram.map U φ) :=
  rfl

@[simp]
lemma wire_assign {U : C → Type w} {Q : Box C ⥤ Type v}
    {X Y : Box C} (φ : X ⟶ Y) (M : SliceSetMatrix U Q X)
    (i : (Y.map U).inVal) (j : (Y.map U).outVal) (s : (M.wire φ).sets (i, j)) :
    (M.wire φ).assign i j s =
      Q.map φ (M.assign (vinp (WiringDiagram.map U φ) (i, s.1.1)) s.1.1 s.2) :=
  rfl

/-! ### 3. Isomorphisms and Coherence Isomorphisms -/

/-- Entrywise assignment-preserving isomorphism of `Q`-slice matrices of sets. -/
structure Iso {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    (M₁ M₂ : SliceSetMatrix U Q X) where
  /-- Entrywise bijection on the underlying matrices of sets. -/
  setsIso : M₁.sets.Iso M₂.sets
  /-- Preservation of the `Q`-assignment along `setsIso`. -/
  assign_eq : ∀ (i : (X.map U).inVal) (j : (X.map U).outVal) (x : M₁.sets (i, j)),
    M₂.assign i j (setsIso.equiv i j x) = M₁.assign i j x

namespace Iso

/-- Reflexive isomorphism of a slice matrix of sets. -/
def refl {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    (M : SliceSetMatrix U Q X) : Iso M M where
  setsIso := SetMatrix.Iso.refl M.sets
  assign_eq _ _ _ := by simp

/-- Inverse isomorphism of slice matrices of sets. -/
def symm {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {M₁ M₂ : SliceSetMatrix U Q X} (e : Iso M₁ M₂) : Iso M₂ M₁ where
  setsIso := e.setsIso.symm
  assign_eq i j x := by
    simp only [SetMatrix.Iso.symm_equiv]
    have h := e.assign_eq i j ((e.setsIso.equiv i j).symm x)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of isomorphisms of slice matrices of sets. -/
def trans {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {M₁ M₂ M₃ : SliceSetMatrix U Q X} (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) : Iso M₁ M₃ where
  setsIso := e₁.setsIso.trans e₂.setsIso
  assign_eq i j x := by
    simp only [SetMatrix.Iso.trans_equiv, Equiv.trans_apply]
    exact (e₂.assign_eq i j (e₁.setsIso.equiv i j x)).trans (e₁.assign_eq i j x)

/-- Functoriality of `SliceSetMatrix.wire` on isomorphisms. -/
def wire {U : C → Type w} {Q : Box C ⥤ Type v} {X Y : Box C} (φ : X ⟶ Y)
    {M₁ M₂ : SliceSetMatrix U Q X} (e : Iso M₁ M₂) : Iso (M₁.wire φ) (M₂.wire φ) where
  setsIso := e.setsIso.wire (WiringDiagram.map U φ)
  assign_eq i j s :=
    (congrArg (fun t : (M₂.sets.wire (WiringDiagram.map U φ)) (i, j) ↦
      Q.map φ (M₂.assign (vinp (WiringDiagram.map U φ) (i, t.1.1)) t.1.1 t.2))
      (SetMatrix.Iso.wire_equiv_apply (WiringDiagram.map U φ) e.setsIso i j s)).trans
    (congrArg (Q.map φ) (e.assign_eq (vinp (WiringDiagram.map U φ) (i, s.1.1)) s.1.1 s.2))

/-- Functoriality of `SliceSetMatrix.par` on isomorphisms. -/
def par {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X₁ X₂ : Box C} {M₁ N₁ : SliceSetMatrix U Q X₁} {M₂ N₂ : SliceSetMatrix U Q X₂}
    (e₁ : Iso M₁ N₁) (e₂ : Iso M₂ N₂) : Iso (M₁.par M₂) (N₁.par N₂) where
  setsIso :=
    { equiv := fun i j ↦ Equiv.prodCongr
        (e₁.setsIso.equiv (mapParInEquiv U X₁ X₂ i).1 (mapParOutEquiv U X₁ X₂ j).1)
        (e₂.setsIso.equiv (mapParInEquiv U X₁ X₂ i).2 (mapParOutEquiv U X₁ X₂ j).2) }
  assign_eq i j x := congrArg (Functor.LaxMonoidal.μ Q X₁ X₂)
    (Prod.ext
      (e₁.assign_eq (mapParInEquiv U X₁ X₂ i).1 (mapParOutEquiv U X₁ X₂ j).1 x.1)
      (e₂.assign_eq (mapParInEquiv U X₁ X₂ i).2 (mapParOutEquiv U X₁ X₂ j).2 x.2))

@[simp]
lemma refl_setsIso {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    (M : SliceSetMatrix U Q X) : (refl M).setsIso = SetMatrix.Iso.refl M.sets := by rfl

@[simp]
lemma symm_setsIso {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {M₁ M₂ : SliceSetMatrix U Q X} (e : Iso M₁ M₂) : e.symm.setsIso = e.setsIso.symm := by rfl

@[simp]
lemma trans_setsIso {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {M₁ M₂ M₃ : SliceSetMatrix U Q X} (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) :
    (e₁.trans e₂).setsIso = e₁.setsIso.trans e₂.setsIso := by
  rfl

@[simp]
lemma wire_setsIso {U : C → Type w} {Q : Box C ⥤ Type v} {X Y : Box C} (φ : X ⟶ Y)
    {M₁ M₂ : SliceSetMatrix U Q X} (e : Iso M₁ M₂) :
    (e.wire φ).setsIso = e.setsIso.wire (WiringDiagram.map U φ) := by rfl

end Iso

private lemma Q_map_id_apply (Q : Box C ⥤ Type v) (X : Box C) (q : Q.obj X) :
    Q.map (𝟙 X) q = q :=
  congrArg (fun f ↦ f q) (Q.map_id X)

private lemma Q_map_comp_apply (Q : Box C ⥤ Type v) {X Y Z : Box C}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : Q.obj X) :
    Q.map (φ ≫ ψ) q = Q.map ψ (Q.map φ q) :=
  congrArg (fun f ↦ f q) (Q.map_comp φ ψ)

private lemma Q_μ_natural_apply (Q : Box C ⥤ Type v) [Q.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (q₁ : Q.obj X₁) (q₂ : Q.obj X₂) :
    Functor.LaxMonoidal.μ Q Y₁ Y₂ (Q.map φ₁ q₁, Q.map φ₂ q₂) =
      Q.map (WiringDiagram.par φ₁ φ₂) (Functor.LaxMonoidal.μ Q X₁ X₂ (q₁, q₂)) :=
  congrArg (fun f ↦ f (q₁, q₂)) (Functor.LaxMonoidal.μ_natural Q φ₁ φ₂)

private lemma Q_associativity_apply (Q : Box C ⥤ Type v) [Q.LaxMonoidal]
    (X Y Z : Box C) (q₁ : Q.obj X) (q₂ : Q.obj Y) (q₃ : Q.obj Z) :
    Q.map (α_ X Y Z).hom
        (Functor.LaxMonoidal.μ Q (X.par Y) Z (Functor.LaxMonoidal.μ Q X Y (q₁, q₂), q₃)) =
      Functor.LaxMonoidal.μ Q X (Y.par Z) (q₁, Functor.LaxMonoidal.μ Q Y Z (q₂, q₃)) :=
  congrArg (fun f ↦ f ((q₁, q₂), q₃)) (Functor.LaxMonoidal.associativity Q X Y Z)

private lemma Q_left_unitality_apply (Q : Box C ⥤ Type v) [Q.LaxMonoidal]
    (X : Box C) (q : Q.obj X) :
    q = Q.map (λ_ X).hom
      (Functor.LaxMonoidal.μ Q (Box.closed C) X (Functor.LaxMonoidal.ε Q PUnit.unit, q)) :=
  congrArg (fun f ↦ f (PUnit.unit, q)) (Functor.LaxMonoidal.left_unitality Q X)

private lemma Q_right_unitality_apply (Q : Box C ⥤ Type v) [Q.LaxMonoidal]
    (X : Box C) (q : Q.obj X) :
    q = Q.map (ρ_ X).hom
      (Functor.LaxMonoidal.μ Q X (Box.closed C) (q, Functor.LaxMonoidal.ε Q PUnit.unit)) :=
  congrArg (fun f ↦ f (q, PUnit.unit)) (Functor.LaxMonoidal.right_unitality Q X)

private lemma Q_braided_apply (Q : Box C ⥤ Type v) [Q.LaxBraided]
    (X Y : Box C) (q₁ : Q.obj X) (q₂ : Q.obj Y) :
    Q.map (β_ X Y).hom (Functor.LaxMonoidal.μ Q X Y (q₁, q₂)) =
      Functor.LaxMonoidal.μ Q Y X (q₂, q₁) :=
  congrArg (fun f ↦ f (q₁, q₂)) (Functor.LaxBraided.braided (F := Q) X Y)

private lemma map_id_eq (U : C → Type w) (X : Box C) :
    WiringDiagram.map U (𝟙 X) = 𝟙 (X.map U) :=
  (Box.mapFunctor U).map_id X

private lemma voutp_map_comp (U : C → Type w) {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (k : (X.map U).outVal) :
    voutp (WiringDiagram.map U (φ ≫ ψ)) k =
      voutp (WiringDiagram.map U ψ) (voutp (WiringDiagram.map U φ) k) := by
  have hcomp : WiringDiagram.map U (φ ≫ ψ) = WiringDiagram.map U φ ≫ WiringDiagram.map U ψ :=
    (Box.mapFunctor U).map_comp φ ψ
  rw [hcomp, voutp_comp]

private lemma vinp_map_comp (U : C → Type w) {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (i : (Z.map U).inVal) (k : (X.map U).outVal) :
    vinp (WiringDiagram.map U (φ ≫ ψ)) (i, k) =
      vinp (WiringDiagram.map U φ)
        (vinp (WiringDiagram.map U ψ) (i, voutp (WiringDiagram.map U φ) k), k) := by
  have hcomp : WiringDiagram.map U (φ ≫ ψ) = WiringDiagram.map U φ ≫ WiringDiagram.map U ψ :=
    (Box.mapFunctor U).map_comp φ ψ
  rw [hcomp, vinp_comp]

/-- Wiring along the identity diagram preserves a slice matrix of sets up to isomorphism. -/
def wireIdIso {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    (M : SliceSetMatrix U Q X) : Iso (M.wire (𝟙 X)) M where
  setsIso :=
    { equiv := fun i j ↦ SetMatrix.wireEquivOfBijection (WiringDiagram.map U (𝟙 X)) M.sets id
        (Equiv.refl (X.map U).outVal)
        (fun i k ↦ by rw [map_id_eq, vinp_id]; rfl)
        (fun k ↦ by rw [map_id_eq, voutp_id]; rfl) i j }
  assign_eq i j s := by
    have hw := SetMatrix.wireEquivOfBijection_apply_assign (WiringDiagram.map U (𝟙 X))
      M.sets M.assign id (Equiv.refl (X.map U).outVal)
      (fun i k ↦ by rw [map_id_eq, vinp_id]; rfl)
      (fun k ↦ by rw [map_id_eq, voutp_id]; rfl) i j s
    exact hw.trans (Q_map_id_apply Q X _).symm

/-- Wiring distributes over composition of wiring diagrams up to isomorphism. -/
def wireCompIso {U : C → Type w} {Q : Box C ⥤ Type v} {X Y Z : Box C}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (M : SliceSetMatrix U Q X) :
    Iso ((M.wire φ).wire ψ) (M.wire (φ ≫ ψ)) where
  setsIso :=
    { equiv := fun i j ↦
        { toFun := fun ⟨⟨l, hl⟩, ⟨⟨k, hk⟩, x⟩⟩ ↦
            ⟨⟨k, (voutp_map_comp U φ ψ k).trans (hk.symm ▸ hl)⟩,
              SetMatrix.castEntry
                ((congrArg (fun l' ↦ vinp (WiringDiagram.map U φ)
                    (vinp (WiringDiagram.map U ψ) (i, l'), k)) hk.symm).trans
                  (vinp_map_comp U φ ψ i k).symm) rfl x⟩
          invFun := fun ⟨⟨k, hk⟩, x⟩ ↦
            ⟨⟨voutp (WiringDiagram.map U φ) k, (voutp_map_comp U φ ψ k).symm.trans hk⟩,
              ⟨⟨k, rfl⟩, SetMatrix.castEntry (vinp_map_comp U φ ψ i k) rfl x⟩⟩
          left_inv := by
            rintro ⟨⟨l, hl⟩, ⟨⟨k, hk⟩, x⟩⟩
            refine Sigma.ext (Subtype.ext hk) ?_
            have hgen : ∀ {l' : (Y.map U).outVal} (hl' : l' = l)
                (hk' : voutp (WiringDiagram.map U φ) k = l')
                (hi₁ : vinp (WiringDiagram.map U φ) (vinp (WiringDiagram.map U ψ) (i, l), k) =
                  vinp (WiringDiagram.map U (φ ≫ ψ)) (i, k))
                (hi₂ : vinp (WiringDiagram.map U (φ ≫ ψ)) (i, k) =
                  vinp (WiringDiagram.map U φ) (vinp (WiringDiagram.map U ψ) (i, l'), k)),
                HEq (⟨⟨k, hk'⟩, SetMatrix.castEntry hi₂ rfl (SetMatrix.castEntry hi₁ rfl x)⟩ :
                  Σ k : {k : (X.map U).outVal // voutp (WiringDiagram.map U φ) k = l'},
                    M.sets (vinp (WiringDiagram.map U φ)
                      (vinp (WiringDiagram.map U ψ) (i, l'), k.1), k.1))
                  (⟨⟨k, hk⟩, x⟩ :
                    Σ k : {k : (X.map U).outVal // voutp (WiringDiagram.map U φ) k = l},
                      M.sets (vinp (WiringDiagram.map U φ)
                        (vinp (WiringDiagram.map U ψ) (i, l), k.1), k.1)) := by
              intro l' hl'; subst hl'; intro _ hi₁ hi₂
              simp only [heq_eq_eq]
              refine Sigma.ext (Subtype.ext rfl) ?_
              simp only [heq_eq_eq, SetMatrix.castEntry_castEntry, SetMatrix.castEntry_rfl]
            exact hgen hk _ _ _
          right_inv := by
            rintro ⟨⟨k, hk⟩, x⟩
            refine Sigma.ext (Subtype.ext rfl) ?_
            simp only [heq_eq_eq, SetMatrix.castEntry_castEntry, SetMatrix.castEntry_rfl] } }
  assign_eq i j := by
    rintro ⟨⟨l, hl⟩, ⟨⟨k, hk⟩, x⟩⟩
    exact (congrArg (Q.map (φ ≫ ψ)) (SetMatrix.apply_castEntry M.assign _ rfl x)).trans
      (Q_map_comp_apply Q φ ψ _)

/-- Wiring commutes with parallel composition up to isomorphism. -/
def wireParIso {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (M₁ : SliceSetMatrix U Q X₁) (M₂ : SliceSetMatrix U Q X₂) :
    Iso ((M₁.par M₂).wire (WiringDiagram.par φ₁ φ₂)) ((M₁.wire φ₁).par (M₂.wire φ₂)) where
  setsIso :=
    { equiv := fun i j ↦ SetMatrix.wireParEquiv
        (WiringDiagram.map U φ₁) (WiringDiagram.map U φ₂)
        (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
        (mapParInEquiv U X₁ X₂) (mapParOutEquiv U X₁ X₂)
        (mapParInEquiv U Y₁ Y₂) (mapParOutEquiv U Y₁ Y₂)
        (fun i₁ i₂ k₁ k₂ ↦ vinp_map_par U φ₁ φ₂ i₁ i₂ k₁ k₂)
        (fun k₁ k₂ ↦ voutp_map_par U φ₁ φ₂ k₁ k₂)
        M₁.sets M₂.sets i j }
  assign_eq i j s := by
    have hpair := SetMatrix.wireParEquiv_apply_assign
      (WiringDiagram.map U φ₁) (WiringDiagram.map U φ₂)
      (WiringDiagram.map U (WiringDiagram.par φ₁ φ₂))
      (mapParInEquiv U X₁ X₂) (mapParOutEquiv U X₁ X₂)
      (mapParInEquiv U Y₁ Y₂) (mapParOutEquiv U Y₁ Y₂)
      (fun i₁ i₂ k₁ k₂ ↦ vinp_map_par U φ₁ φ₂ i₁ i₂ k₁ k₂)
      (fun k₁ k₂ ↦ voutp_map_par U φ₁ φ₂ k₁ k₂)
      M₁.sets M₂.sets M₁.assign M₂.assign i j s
    exact (congrArg (Functor.LaxMonoidal.μ Q Y₁ Y₂)
      (Prod.ext (congrArg (Q.map φ₁) (congrArg Prod.fst hpair))
        (congrArg (Q.map φ₂) (congrArg Prod.snd hpair)))).trans
      (Q_μ_natural_apply Q φ₁ φ₂ _ _)

/-- Associativity coherence isomorphism for parallel composition of slice matrices of sets. -/
def isoParAssoc {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X Y Z : Box C}
    (M₁ : SliceSetMatrix U Q X) (M₂ : SliceSetMatrix U Q Y) (M₃ : SliceSetMatrix U Q Z) :
    Iso (((M₁.par M₂).par M₃).wire (α_ X Y Z).hom) (M₁.par (M₂.par M₃)) where
  setsIso :=
    { equiv := fun i j ↦
        (SetMatrix.wireEquivOfBijection (WiringDiagram.map U (α_ X Y Z).hom)
          ((M₁.par M₂).par M₃).sets
          (mapAssocInFun U X Y Z) (mapAssocOutEquiv U X Y Z)
          (vinp_map_associator U X Y Z) (voutp_map_associator U X Y Z) i j).trans
          (Equiv.prodAssoc _ _ _) }
  assign_eq i j s := by
    have hw := SetMatrix.wireEquivOfBijection_apply_assign (WiringDiagram.map U (α_ X Y Z).hom)
      ((M₁.par M₂).par M₃).sets ((M₁.par M₂).par M₃).assign
      (mapAssocInFun U X Y Z) (mapAssocOutEquiv U X Y Z)
      (vinp_map_associator U X Y Z) (voutp_map_associator U X Y Z) i j s
    change (M₁.par (M₂.par M₃)).assign i j (Equiv.prodAssoc _ _ _ _) =
      Q.map (α_ X Y Z).hom (((M₁.par M₂).par M₃).assign _ _ s.2)
    rw [← hw]
    exact (Q_associativity_apply Q X Y Z _ _ _).symm

/-- Left unitor coherence isomorphism for slice matrices of sets. -/
def isoLeftUnit {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X : Box C} (M : SliceSetMatrix U Q X) :
    Iso (((unit U Q).par M).wire (λ_ X).hom) M where
  setsIso :=
    { equiv := fun i j ↦
        (SetMatrix.wireEquivOfBijection (WiringDiagram.map U (λ_ X).hom) ((unit U Q).par M).sets
          (mapLeftUnitorInFun U X) (mapLeftUnitorOutEquiv U X)
          (vinp_map_leftUnitor U X) (voutp_map_leftUnitor U X) i j).trans
          (Equiv.punitProd (M.sets (i, j))) }
  assign_eq i j s := by
    have hw := SetMatrix.wireEquivOfBijection_apply_assign (WiringDiagram.map U (λ_ X).hom)
      ((unit U Q).par M).sets ((unit U Q).par M).assign
      (mapLeftUnitorInFun U X) (mapLeftUnitorOutEquiv U X)
      (vinp_map_leftUnitor U X) (voutp_map_leftUnitor U X) i j s
    change M.assign i j (Equiv.punitProd (M.sets (i, j)) _) =
      Q.map (λ_ X).hom (((unit U Q).par M).assign _ _ s.2)
    rw [← hw]
    exact Q_left_unitality_apply Q X _

/-- Right unitor coherence isomorphism for slice matrices of sets. -/
def isoRightUnit {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X : Box C} (M : SliceSetMatrix U Q X) :
    Iso ((M.par (unit U Q)).wire (ρ_ X).hom) M where
  setsIso :=
    { equiv := fun i j ↦
        (SetMatrix.wireEquivOfBijection (WiringDiagram.map U (ρ_ X).hom) (M.par (unit U Q)).sets
          (mapRightUnitorInFun U X) (mapRightUnitorOutEquiv U X)
          (vinp_map_rightUnitor U X) (voutp_map_rightUnitor U X) i j).trans
          (Equiv.prodPUnit (M.sets (i, j))) }
  assign_eq i j s := by
    have hw := SetMatrix.wireEquivOfBijection_apply_assign (WiringDiagram.map U (ρ_ X).hom)
      (M.par (unit U Q)).sets (M.par (unit U Q)).assign
      (mapRightUnitorInFun U X) (mapRightUnitorOutEquiv U X)
      (vinp_map_rightUnitor U X) (voutp_map_rightUnitor U X) i j s
    change M.assign i j (Equiv.prodPUnit (M.sets (i, j)) _) =
      Q.map (ρ_ X).hom ((M.par (unit U Q)).assign _ _ s.2)
    rw [← hw]
    exact Q_right_unitality_apply Q X _

/-- Braiding coherence isomorphism for parallel composition of slice matrices of sets. -/
def isoBraiding {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxBraided]
    {X Y : Box C} (M₁ : SliceSetMatrix U Q X) (M₂ : SliceSetMatrix U Q Y) :
    Iso ((M₁.par M₂).wire (β_ X Y).hom) (M₂.par M₁) where
  setsIso :=
    { equiv := fun i j ↦
        (SetMatrix.wireEquivOfBijection (WiringDiagram.map U (β_ X Y).hom) (M₁.par M₂).sets
          (mapBraidingInFun U X Y) (mapBraidingOutEquiv U X Y)
          (vinp_map_braiding U X Y) (voutp_map_braiding U X Y) i j).trans
          (Equiv.prodComm _ _) }
  assign_eq i j s := by
    have hw := SetMatrix.wireEquivOfBijection_apply_assign (WiringDiagram.map U (β_ X Y).hom)
      (M₁.par M₂).sets (M₁.par M₂).assign
      (mapBraidingInFun U X Y) (mapBraidingOutEquiv U X Y)
      (vinp_map_braiding U X Y) (voutp_map_braiding U X Y) i j s
    change (M₂.par M₁).assign i j (Equiv.prodComm _ _ _) =
      Q.map (β_ X Y).hom ((M₁.par M₂).assign _ _ s.2)
    rw [← hw]
    exact (Q_braided_apply Q X Y _ _).symm

/-- Setoid of assignment-preserving entrywise isomorphism on `SliceSetMatrix U Q X`. -/
def isoSetoid (U : C → Type w) (Q : Box C ⥤ Type v) (X : Box C) :
    Setoid (SliceSetMatrix U Q X) where
  r M₁ M₂ := Nonempty (Iso M₁ M₂)
  iseqv :=
    { refl := fun M ↦ ⟨Iso.refl M⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end SliceSetMatrix

/-! ### 4. Quotient `MatS_Q` and Symmetric Monoidal Functor -/

/-- Quotient of `Q`-slice matrices of sets on `X` by assignment-preserving isomorphism
(`MatS_Q(X)`). -/
abbrev MatSQQuot {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v) (X : Box C) :
    Type (max (w + 1) v) :=
  Quotient (SliceSetMatrix.isoSetoid U Q X)

namespace MatSQQuot

variable {C : Type u}

/-- Quotient class of a slice matrix of sets. -/
def mk {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C} (M : SliceSetMatrix U Q X) :
    MatSQQuot U Q X :=
  Quotient.mk (SliceSetMatrix.isoSetoid U Q X) M

/-- Equality in `MatSQQuot U Q X` witnessed by an isomorphism `SliceSetMatrix.Iso`. -/
lemma sound {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {M₁ M₂ : SliceSetMatrix U Q X} (e : SliceSetMatrix.Iso M₁ M₂) :
    mk M₁ = mk M₂ :=
  Quotient.sound ⟨e⟩

/-- Induction principle for `MatSQQuot U Q X`. -/
@[elab_as_elim]
private lemma ind {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {motive : MatSQQuot U Q X → Prop} (h : ∀ M, motive (mk M)) (m : MatSQQuot U Q X) :
    motive m :=
  Quotient.ind h m

/-- Existence of a representative in `MatSQQuot`. -/
lemma exists_mk {U : C →
    Type w} {Q : Box C ⥤ Type v} {X : Box C} (q : MatSQQuot U Q X) : ∃ M, mk M = q :=
  ind (fun M ↦ ⟨M, rfl⟩) q


@[simp]
lemma mk_eq_iff {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    {M₁ M₂ : SliceSetMatrix U Q X} :
    mk M₁ = mk M₂ ↔ Nonempty (SliceSetMatrix.Iso M₁ M₂) :=
  Quotient.eq (r := SliceSetMatrix.isoSetoid U Q X)

/-- Unit class in `MatSQQuot U Q □`. -/
def unit (U : C → Type w) (Q : Box C ⥤ Type v) [Q.LaxMonoidal] :
    MatSQQuot U Q (Box.closed C) :=
  mk (SliceSetMatrix.unit U Q)

/-- Wiring diagram action on `MatSQQuot`. -/
def wire {U : C → Type w} {Q : Box C ⥤ Type v} {X Y : Box C} (φ : X ⟶ Y) :
    MatSQQuot U Q X → MatSQQuot U Q Y :=
  Quotient.lift (fun M ↦ mk (M.wire φ)) fun _ _ ⟨e⟩ ↦ sound (e.wire φ)

/-- Parallel composition on `MatSQQuot`. -/
def par {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal] {X₁ X₂ : Box C} :
    MatSQQuot U Q X₁ → MatSQQuot U Q X₂ → MatSQQuot U Q (X₁.par X₂) :=
  Quotient.lift₂ (fun M₁ M₂ ↦ mk (M₁.par M₂)) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ sound (e₁.par e₂)

/-- Forget the `Q`-assignment to recover the underlying matrix-of-sets class in `MatSQuot`. -/
def forget {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C} :
    MatSQQuot U Q X → MatSQuot (X.map U) :=
  Quotient.lift (fun M ↦ MatSQuot.mk M.sets) fun _ _ ⟨e⟩ ↦ MatSQuot.sound e.setsIso

@[simp]
lemma wire_mk {U : C → Type w} {Q : Box C ⥤ Type v} {X Y : Box C}
    (φ : X ⟶ Y) (M : SliceSetMatrix U Q X) :
    wire φ (mk M) = mk (M.wire φ) := by rfl

@[simp]
lemma par_mk {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal] {X₁ X₂ : Box C}
    (M₁ : SliceSetMatrix U Q X₁) (M₂ : SliceSetMatrix U Q X₂) :
    par (mk M₁) (mk M₂) = mk (M₁.par M₂) := by
  rfl

@[simp]
lemma forget_mk {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C}
    (M : SliceSetMatrix U Q X) :
    forget (mk M) = MatSQuot.mk M.sets := by rfl

@[simp]
lemma forget_wire {U : C → Type w} {Q : Box C ⥤ Type v} {X Y : Box C}
    (φ : X ⟶ Y) (m : MatSQQuot U Q X) :
    forget (wire φ m) = MatSQuot.wire (WiringDiagram.map U φ) (forget m) :=
  ind (fun M ↦ by rw [wire_mk, forget_mk, forget_mk, MatSQuot.wire_mk]; rfl) m

@[simp]
lemma wire_id {U : C → Type w} {Q : Box C ⥤ Type v} {X : Box C} (m : MatSQQuot U Q X) :
    wire (𝟙 X) m = m :=
  ind (fun M ↦ sound (SliceSetMatrix.wireIdIso M)) m

@[simp]
lemma wire_comp {U : C → Type w} {Q : Box C ⥤ Type v} {X Y Z : Box C}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (m : MatSQQuot U Q X) :
    wire (φ ≫ ψ) m = wire ψ (wire φ m) :=
  ind (fun M ↦ (sound (SliceSetMatrix.wireCompIso φ ψ M)).symm) m

@[simp]
lemma wire_par {U : C → Type w} {Q : Box C ⥤ Type v} [Q.LaxMonoidal]
    {X₁ Y₁ X₂ Y₂ : Box C} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (m₁ : MatSQQuot U Q X₁) (m₂ : MatSQQuot U Q X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par m₁ m₂) = par (wire φ₁ m₁) (wire φ₂ m₂) :=
  ind (fun M₁ ↦ ind (fun M₂ ↦ sound (SliceSetMatrix.wireParIso φ₁ φ₂ M₁ M₂)) m₂) m₁

end MatSQQuot

/-- The `Q`-slice matrices-of-sets functor `MatS_Q : Box C ⥤ Type (max (w + 1) v)`
(Theorem 4.44). -/
@[expose] def MatSQFunctor {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v) :
    Box C ⥤ Type (max (w + 1) v) where
  obj X := MatSQQuot U Q X
  map φ := ↾(MatSQQuot.wire φ)
  map_id X := by ext m; exact MatSQQuot.wire_id m
  map_comp φ ψ := by ext m; exact MatSQQuot.wire_comp φ ψ m

@[simp]
lemma MatSQFunctor_obj {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v) (X : Box C) :
    (MatSQFunctor U Q).obj X = MatSQQuot U Q X :=
  rfl

@[simp]
lemma MatSQFunctor_map {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v)
    {X Y : Box C} (φ : X ⟶ Y) :
    (MatSQFunctor U Q).map φ = ↾(MatSQQuot.wire φ) :=
  rfl

/-- Lax monoidal structure on `MatSQFunctor U Q` inherited from `[Q.LaxMonoidal]`
(Theorem 4.44). -/
instance instLaxMonoidalMatSQFunctor {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v)
    [Q.LaxMonoidal] : (MatSQFunctor U Q).LaxMonoidal where
  ε := ↾(fun _ ↦ MatSQQuot.unit U Q)
  μ _ _ := ↾(fun p ↦ p.1.par p.2)
  μ_natural_left {X Y} φ X' := by
    ext ⟨m₁, m₂⟩
    exact ((MatSQQuot.wire_par φ (𝟙 X') m₁ m₂).trans
      (congrArg (MatSQQuot.par (MatSQQuot.wire φ m₁)) (MatSQQuot.wire_id m₂))).symm
  μ_natural_right {X Y} X' φ := by
    ext ⟨m₁, m₂⟩
    exact ((MatSQQuot.wire_par (𝟙 X') φ m₁ m₂).trans
      (congrArg (fun x ↦ MatSQQuot.par x (MatSQQuot.wire φ m₂)) (MatSQQuot.wire_id m₁))).symm
  associativity X Y Z := by
    ext ⟨⟨m₁, m₂⟩, m₃⟩
    refine MatSQQuot.ind (fun M₁ ↦ MatSQQuot.ind (fun M₂ ↦ MatSQQuot.ind (fun M₃ ↦ ?_) m₃) m₂) m₁
    exact MatSQQuot.sound (SliceSetMatrix.isoParAssoc M₁ M₂ M₃)
  left_unitality X := by
    ext ⟨_, m⟩
    refine MatSQQuot.ind (fun M ↦ ?_) m
    exact (MatSQQuot.sound (SliceSetMatrix.isoLeftUnit M)).symm
  right_unitality X := by
    ext ⟨m, _⟩
    refine MatSQQuot.ind (fun M ↦ ?_) m
    exact (MatSQQuot.sound (SliceSetMatrix.isoRightUnit M)).symm

@[simp]
lemma laxMonoidal_MatSQFunctor_ε {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v)
    [Q.LaxMonoidal] :
    Functor.LaxMonoidal.ε (MatSQFunctor U Q) = ↾(fun _ ↦ MatSQQuot.unit U Q) := by rfl

@[simp]
lemma laxMonoidal_MatSQFunctor_μ {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v)
    [Q.LaxMonoidal] (X₁ X₂ : Box C) :
    Functor.LaxMonoidal.μ (MatSQFunctor U Q) X₁ X₂ =
      ↾(fun p : MatSQQuot U Q X₁ × MatSQQuot U Q X₂ ↦ p.1.par p.2) := by rfl

/-- Theorem 4.44 (`DS--Invariant.tex:2482-2486`): for any symmetric monoidal (lax braided) functor
`Q : Box C ⥤ Type v`, `MatS_Q : Box C ⥤ Type (max (w + 1) v)` is a symmetric monoidal (lax
braided) functor. -/
instance instLaxBraidedMatSQFunctor {C : Type u} (U : C → Type w) (Q : Box C ⥤ Type v)
    [Q.LaxBraided] : (MatSQFunctor U Q).LaxBraided where
  braided X Y := by
    ext ⟨m₁, m₂⟩
    refine MatSQQuot.ind (fun M₁ ↦ MatSQQuot.ind (fun M₂ ↦ ?_) m₂) m₁
    exact MatSQQuot.sound (SliceSetMatrix.isoBraiding M₁ M₂)

end Papers.arxiv_1512_00802
