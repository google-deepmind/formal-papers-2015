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

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Papers.arxiv_1512_00802.DiscreteSystems

/-!
# Matrices of Sets (`MatS`) and Steady-State Set Functoriality (`StstS`)

Formalizes the matrices-of-sets wiring-diagram algebra `MatS` and the steady-state-set monoidal
natural transformation `StstS : DS ⟶ MatS` from Section 4.4.3 of David I. Spivak, *The steady
states of coupled dynamical systems compose according to matrix arithmetic* (`arXiv:1512.00802v2`),
under standard Lean axioms:

1. **Matrices of sets** (`SetMatrix`, `SetMatrix.unit`, `SetMatrix.par`, `SetMatrix.wire`,
   `SetMatrix.Iso`, `MatSQuot`, `MatSFunctor`, `instLaxMonoidalMatSFunctor`,
   `instLaxBraidedMatSFunctor`): `(X.inVal, X.outVal)`-indexed families of sets with Cartesian
   parallel composition and disjoint-union (sigma) wiring, forming a symmetric monoidal (lax
   braided) functor `Box (Type w) ⥤ Type (w + 1)`.
2. **Steady-state set matrices for discrete systems** (`DiscreteSystem.steadyStateMatrix`,
   `ststSetDS`, `instIsMonoidalStstSetDS`): the compositional monoidal natural transformation
   `StstS : DSFunctor ⟶ MatSFunctor` and agreement of its entrywise cardinalities with
   `DSQuot.steadyStateCount`.

## Main declarations

- `Papers.arxiv_1512_00802.SetMatrix`, `Papers.arxiv_1512_00802.SetMatrix.unit`,
  `Papers.arxiv_1512_00802.SetMatrix.par`, `Papers.arxiv_1512_00802.SetMatrix.wire`
- `Papers.arxiv_1512_00802.SetMatrix.Iso`
- `Papers.arxiv_1512_00802.MatSQuot`, `Papers.arxiv_1512_00802.MatSFunctor`
- `Papers.arxiv_1512_00802.instLaxMonoidalMatSFunctor`
- `Papers.arxiv_1512_00802.instLaxBraidedMatSFunctor`
- `Papers.arxiv_1512_00802.DiscreteSystem.steadyStateMatrix`
- `Papers.arxiv_1512_00802.ststSetDS`, `Papers.arxiv_1512_00802.instIsMonoidalStstSetDS`

## Source correspondence

- Definition 4.34 (`DS--Invariant.tex:2306-2313`): `SetMatrix`.
- Definition 4.36 (`DS--Invariant.tex:2321-2327`): `SetMatrix.par`.
- Definition 4.37 (`DS--Invariant.tex:2329-2337`): `SetMatrix.wire`.
- Theorem 4.38 (`DS--Invariant.tex:2339-2348`): `MatSFunctor`,
  `instLaxMonoidalMatSFunctor`, `instLaxBraidedMatSFunctor`.
- Definition 4.39 (`DS--Invariant.tex:2350-2358`):
  `DiscreteSystem.steadyStateMatrix`.
- Theorem 4.40 (`DS--Invariant.tex:2360-2378`, `DS → MatS` part):
  `ststSetDS`, `instIsMonoidalStstSetDS`, `MatSQuot.encard_ststSetDS`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory

universe u v w

/-! ### 1. Matrices of Sets (`MatS`) -/

/-- A `(X.inVal, X.outVal)`-matrix of sets (Definition 4.34). -/
abbrev SetMatrix (X : Box (Type w)) : Type (w + 1) :=
  X.inVal × X.outVal → Type w

namespace SetMatrix

/-- The unit matrix of sets on the closed box `□`, assigning `PUnit` to the unique pair
(Definition 4.36). -/
@[expose] def unit : SetMatrix (Box.closed (Type w)) :=
  fun _ ↦ PUnit.{w + 1}

/-- Parallel composition `M₁ × M₂` of matrices of sets
(Definition 4.36). -/
@[expose] def par {X₁ X₂ : Box (Type w)} (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂) :
    SetMatrix (X₁.par X₂) :=
  fun p ↦ M₁ ((X₁.parInEquiv X₂ p.1).1, (X₁.parOutEquiv X₂ p.2).1) ×
    M₂ ((X₁.parInEquiv X₂ p.1).2, (X₁.parOutEquiv X₂ p.2).2)

/-- Application of a wiring diagram `φ : X ⟶ Y` to a matrix of sets
(Definition 4.37, Eq. (26)). -/
@[expose] def wire {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X) : SetMatrix Y :=
  fun p ↦ Σ k : {k : X.outVal // voutp φ k = p.2}, M (vinp φ (p.1, k.1), k.1)

@[simp]
lemma unit_apply (i : (Box.closed (Type w)).inVal) (j : (Box.closed (Type w)).outVal) :
    unit.{w} (i, j) = PUnit.{w + 1} :=
  rfl

@[simp]
lemma par_apply {X₁ X₂ : Box (Type w)} (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂)
    (i : (X₁.par X₂).inVal) (j : (X₁.par X₂).outVal) :
    (M₁.par M₂) (i, j) = (M₁ ((X₁.parInEquiv X₂ i).1, (X₁.parOutEquiv X₂ j).1) ×
      M₂ ((X₁.parInEquiv X₂ i).2, (X₁.parOutEquiv X₂ j).2)) :=
  rfl

@[simp]
lemma wire_apply {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X)
    (i : Y.inVal) (j : Y.outVal) :
    (M.wire φ) (i, j) =
      (Σ k : {k : X.outVal // voutp φ k = j}, M (vinp φ (i, k.1), k.1)) :=
  rfl

/-- Canonical equivalence exposing entries of `SetMatrix.unit`. -/
def unitEquiv (i : (Box.closed (Type w)).inVal) (j : (Box.closed (Type w)).outVal) :
    unit.{w} (i, j) ≃ PUnit.{w + 1} :=
  Equiv.refl _

/-- Canonical equivalence exposing entries of `SetMatrix.par`. -/
def parEquiv {X₁ X₂ : Box (Type w)} (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂)
    (i : (X₁.par X₂).inVal) (j : (X₁.par X₂).outVal) :
    (M₁.par M₂) (i, j) ≃ M₁ ((X₁.parInEquiv X₂ i).1, (X₁.parOutEquiv X₂ j).1) ×
      M₂ ((X₁.parInEquiv X₂ i).2, (X₁.parOutEquiv X₂ j).2) :=
  Equiv.refl _

/-- Canonical equivalence exposing entries of `SetMatrix.wire`. -/
def wireEquiv {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X)
    (i : Y.inVal) (j : Y.outVal) :
    (M.wire φ) (i, j) ≃ Σ k : {k : X.outVal // voutp φ k = j}, M (vinp φ (i, k.1), k.1) :=
  Equiv.refl _

/-- Transport an element of `M (i₁, j₁)` along index equalities `i₁ = i₂` and `j₁ = j₂`. -/
def castEntry {X : Box (Type w)} {M : SetMatrix X}
    {i₁ i₂ : X.inVal} {j₁ j₂ : X.outVal} (hi : i₁ = i₂) (hj : j₁ = j₂)
    (x : M (i₁, j₁)) : M (i₂, j₂) :=
  hi ▸ hj ▸ x

@[simp]
lemma castEntry_rfl {X : Box (Type w)} {M : SetMatrix X}
    {i : X.inVal} {j : X.outVal} (x : M (i, j)) :
    castEntry (M := M) (rfl : i = i) (rfl : j = j) x = x := by
  rfl

lemma castEntry_castEntry {X : Box (Type w)} {M : SetMatrix X}
    {i₁ i₂ i₃ : X.inVal} {j₁ j₂ j₃ : X.outVal}
    (hi₁ : i₁ = i₂) (hj₁ : j₁ = j₂) (hi₂ : i₂ = i₃) (hj₂ : j₂ = j₃) (x : M (i₁, j₁)) :
    castEntry hi₂ hj₂ (castEntry hi₁ hj₁ x) = castEntry (hi₁.trans hi₂) (hj₁.trans hj₂) x := by
  subst hi₁; subst hj₁; subst hi₂; subst hj₂; rfl

lemma apply_castEntry {X : Box (Type w)} {M : SetMatrix X} {α : Type*}
    (a : ∀ i j, M (i, j) → α) {i₁ i₂ : X.inVal} {j₁ j₂ : X.outVal}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (x : M (i₁, j₁)) :
    a i₂ j₂ (castEntry hi hj x) = a i₁ j₁ x := by
  subst hi; subst hj; rfl

/-- Entrywise isomorphism of matrices of sets on a box `X`. -/
structure Iso {X : Box (Type w)} (M₁ M₂ : SetMatrix X) where
  /-- Bijection between corresponding entries `(M₁)_{i, j} ≃ (M₂)_{i, j}`. -/
  equiv : ∀ i j, M₁ (i, j) ≃ M₂ (i, j)

namespace Iso

/-- Reflexive isomorphism of a matrix of sets. -/
def refl {X : Box (Type w)} (M : SetMatrix X) : Iso M M where
  equiv _ _ := Equiv.refl _

/-- Inverse isomorphism of matrices of sets. -/
def symm {X : Box (Type w)} {M₁ M₂ : SetMatrix X} (e : Iso M₁ M₂) : Iso M₂ M₁ where
  equiv i j := (e.equiv i j).symm

/-- Composition of isomorphisms of matrices of sets. -/
def trans {X : Box (Type w)} {M₁ M₂ M₃ : SetMatrix X}
    (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) : Iso M₁ M₃ where
  equiv i j := (e₁.equiv i j).trans (e₂.equiv i j)

/-- Functoriality of `SetMatrix.wire` on isomorphisms. -/
def wire {X Y : Box (Type w)} (φ : X ⟶ Y) {M₁ M₂ : SetMatrix X} (e : Iso M₁ M₂) :
    Iso (M₁.wire φ) (M₂.wire φ) where
  equiv i _ := Equiv.sigmaCongrRight fun k ↦ e.equiv (vinp φ (i, k.1)) k.1

/-- Functoriality of `SetMatrix.par` on isomorphisms. -/
def par {X₁ X₂ : Box (Type w)} {M₁ N₁ : SetMatrix X₁} {M₂ N₂ : SetMatrix X₂}
    (e₁ : Iso M₁ N₁) (e₂ : Iso M₂ N₂) : Iso (M₁.par M₂) (N₁.par N₂) where
  equiv i j := Equiv.prodCongr
    (e₁.equiv (X₁.parInEquiv X₂ i).1 (X₁.parOutEquiv X₂ j).1)
    (e₂.equiv (X₁.parInEquiv X₂ i).2 (X₁.parOutEquiv X₂ j).2)

@[simp]
lemma refl_equiv {X : Box (Type w)} (M : SetMatrix X) (i : X.inVal) (j : X.outVal) :
    (refl M).equiv i j = Equiv.refl _ := by
  rfl

@[simp]
lemma symm_equiv {X : Box (Type w)} {M₁ M₂ : SetMatrix X} (e : Iso M₁ M₂)
    (i : X.inVal) (j : X.outVal) :
    e.symm.equiv i j = (e.equiv i j).symm := by rfl

@[simp]
lemma trans_equiv {X : Box (Type w)} {M₁ M₂ M₃ : SetMatrix X}
    (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) (i : X.inVal) (j : X.outVal) :
    (e₁.trans e₂).equiv i j = (e₁.equiv i j).trans (e₂.equiv i j) := by
  rfl

lemma wire_equiv_apply {X Y : Box (Type w)} (φ : X ⟶ Y) {M₁ M₂ : SetMatrix X} (e : Iso M₁ M₂)
    (i : Y.inVal) (j : Y.outVal) (s : (M₁.wire φ) (i, j)) :
    (e.wire φ).equiv i j s = ⟨s.1, e.equiv (vinp φ (i, s.1.1)) s.1.1 s.2⟩ := by rfl

end Iso

/-- Entrywise bijection collapsing `M.wire φ` when `voutp φ` is a bijection and `vinp φ` depends
only on the outer input. -/
def wireEquivOfBijection {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X)
    (fIn : Y.inVal → X.inVal) (eOut : X.outVal ≃ Y.outVal)
    (hIn : ∀ i k, vinp φ (i, k) = fIn i) (hOut : ∀ k, voutp φ k = eOut k)
    (i : Y.inVal) (j : Y.outVal) :
    (M.wire φ) (i, j) ≃ M (fIn i, eOut.symm j) where
  toFun s := castEntry (hIn i s.1.1)
    (eOut.injective ((hOut s.1.1).symm.trans (s.1.2.trans (eOut.apply_symm_apply j).symm))) s.2
  invFun x :=
    ⟨⟨eOut.symm j, (hOut (eOut.symm j)).trans (eOut.apply_symm_apply j)⟩,
      castEntry (hIn i (eOut.symm j)).symm rfl x⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, x⟩
    have hkj : k = eOut.symm j :=
      eOut.injective ((hOut k).symm.trans (hk.trans (eOut.apply_symm_apply j).symm))
    subst hkj
    refine Sigma.ext (Subtype.ext rfl) ?_
    simp only [heq_eq_eq, castEntry_castEntry, castEntry_rfl]
  right_inv x := by
    simp only [castEntry_castEntry, castEntry_rfl]

/-- Any entrywise assignment is preserved by `wireEquivOfBijection`. -/
lemma wireEquivOfBijection_apply_assign {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X)
    {α : Type*} (a : ∀ i j, M (i, j) → α)
    (fIn : Y.inVal → X.inVal) (eOut : X.outVal ≃ Y.outVal)
    (hIn : ∀ i k, vinp φ (i, k) = fIn i) (hOut : ∀ k, voutp φ k = eOut k)
    (i : Y.inVal) (j : Y.outVal) (s : (M.wire φ) (i, j)) :
    a (fIn i) (eOut.symm j) (wireEquivOfBijection φ M fIn eOut hIn hOut i j s) =
      a (vinp φ (i, s.1.1)) s.1.1 s.2 :=
  apply_castEntry a _ _ s.2

/-- Entrywise bijection witnessing distributivity of wiring over parallel products along any
compatible port equivalences. -/
def wireParEquiv {X₁ Y₁ X₂ Y₂ XY₁ XY₂ : Box (Type w)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ : XY₁ ⟶ XY₂)
    (eInX : XY₁.inVal ≃ X₁.inVal × X₂.inVal) (eOutX : XY₁.outVal ≃ X₁.outVal × X₂.outVal)
    (eInY : XY₂.inVal ≃ Y₁.inVal × Y₂.inVal) (eOutY : XY₂.outVal ≃ Y₁.outVal × Y₂.outVal)
    (hIn : ∀ i₁ i₂ k₁ k₂,
      eInX (vinp φ (eInY.symm (i₁, i₂), eOutX.symm (k₁, k₂))) =
        (vinp φ₁ (i₁, k₁), vinp φ₂ (i₂, k₂)))
    (hOut : ∀ k₁ k₂, eOutY (voutp φ (eOutX.symm (k₁, k₂))) = (voutp φ₁ k₁, voutp φ₂ k₂))
    (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂) (i : XY₂.inVal) (j : XY₂.outVal) :
    (SetMatrix.wire φ fun p ↦ M₁ ((eInX p.1).1, (eOutX p.2).1) ×
      M₂ ((eInX p.1).2, (eOutX p.2).2)) (i, j) ≃
      (M₁.wire φ₁) ((eInY i).1, (eOutY j).1) × (M₂.wire φ₂) ((eInY i).2, (eOutY j).2) where
  toFun := fun ⟨⟨k, hk⟩, ⟨x₁, x₂⟩⟩ ↦
    have hout : (voutp φ₁ (eOutX k).1, voutp φ₂ (eOutX k).2) = eOutY j := by
      rw [← hOut, Prod.mk.eta, Equiv.symm_apply_apply, hk]
    have hin : eInX (vinp φ (i, k)) =
        (vinp φ₁ ((eInY i).1, (eOutX k).1), vinp φ₂ ((eInY i).2, (eOutX k).2)) := by
      have h := hIn (eInY i).1 (eInY i).2 (eOutX k).1 (eOutX k).2
      simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h
    (⟨⟨(eOutX k).1, congrArg Prod.fst hout⟩, castEntry (congrArg Prod.fst hin) rfl x₁⟩,
     ⟨⟨(eOutX k).2, congrArg Prod.snd hout⟩, castEntry (congrArg Prod.snd hin) rfl x₂⟩)
  invFun := fun ⟨⟨⟨k₁, hk₁⟩, x₁⟩, ⟨⟨k₂, hk₂⟩, x₂⟩⟩ ↦
    have hk : voutp φ (eOutX.symm (k₁, k₂)) = j := eOutY.injective <| by
      rw [hOut, hk₁, hk₂, Prod.mk.eta]
    have hin : eInX (vinp φ (i, eOutX.symm (k₁, k₂))) =
        (vinp φ₁ ((eInY i).1, k₁), vinp φ₂ ((eInY i).2, k₂)) := by
      have h := hIn (eInY i).1 (eInY i).2 k₁ k₂
      simpa only [Prod.mk.eta, Equiv.symm_apply_apply] using h
    ⟨⟨eOutX.symm (k₁, k₂), hk⟩,
      (castEntry (congrArg Prod.fst hin).symm (congrArg Prod.fst (eOutX.apply_symm_apply _)).symm
         x₁,
       castEntry (congrArg Prod.snd hin).symm (congrArg Prod.snd (eOutX.apply_symm_apply _)).symm
         x₂)⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, ⟨x₁, x₂⟩⟩
    have hpair : eOutX.symm ((eOutX k).1, (eOutX k).2) = k := by
      rw [Prod.mk.eta, Equiv.symm_apply_apply]
    refine Sigma.ext (Subtype.ext hpair) ?_
    have hgen : ∀ {k' : XY₁.outVal} (hk' : k' = k)
        (hi₁' : (eInX (vinp φ (i, k))).1 = vinp φ₁ ((eInY i).1, (eOutX k).1))
        (hi₂' : (eInX (vinp φ (i, k))).2 = vinp φ₂ ((eInY i).2, (eOutX k).2))
        (hi₁'' : vinp φ₁ ((eInY i).1, (eOutX k).1) = (eInX (vinp φ (i, k'))).1)
        (hj₁ : (eOutX k).1 = (eOutX k').1)
        (hi₂'' : vinp φ₂ ((eInY i).2, (eOutX k).2) = (eInX (vinp φ (i, k'))).2)
        (hj₂ : (eOutX k).2 = (eOutX k').2),
        HEq (castEntry hi₁'' hj₁ (castEntry hi₁' rfl x₁),
             castEntry hi₂'' hj₂ (castEntry hi₂' rfl x₂)) (x₁, x₂) := by
      intro k' hk'; subst hk'; intro hi₁' hi₂' hi₁'' hj₁ hi₂'' hj₂
      simp only [heq_eq_eq, castEntry_castEntry, castEntry_rfl]
    exact hgen hpair _ _ _ _ _ _
  right_inv := by
    rintro ⟨⟨⟨k₁, hk₁⟩, x₁⟩, ⟨⟨k₂, hk₂⟩, x₂⟩⟩
    have hk1 : (eOutX (eOutX.symm (k₁, k₂))).1 = k₁ := congrArg Prod.fst (eOutX.apply_symm_apply _)
    have hk2 : (eOutX (eOutX.symm (k₁, k₂))).2 = k₂ := congrArg Prod.snd (eOutX.apply_symm_apply _)
    ext
    · refine Sigma.ext (Subtype.ext hk1) ?_
      have h1 : ∀ {k₁' : X₁.outVal} (hk' : k₁' = k₁) (hj : k₁ = k₁')
          {a₁ : X₁.inVal} (hi1 : vinp φ₁ ((eInY i).1, k₁) = a₁)
          (hi2 : a₁ = vinp φ₁ ((eInY i).1, k₁')),
          HEq (castEntry hi2 rfl (castEntry hi1 hj x₁)) x₁ := by
        intro k₁' hk'; subst hk'; intro hj a₁ hi1 hi2
        simp only [heq_eq_eq, castEntry_castEntry, castEntry_rfl]
      exact h1 hk1 _ _ _
    · refine Sigma.ext (Subtype.ext hk2) ?_
      have h2 : ∀ {k₂' : X₂.outVal} (hk' : k₂' = k₂) (hj : k₂ = k₂')
          {a₁ : X₂.inVal} (hi1 : vinp φ₂ ((eInY i).2, k₂) = a₁)
          (hi2 : a₁ = vinp φ₂ ((eInY i).2, k₂')),
          HEq (castEntry hi2 rfl (castEntry hi1 hj x₂)) x₂ := by
        intro k₂' hk'; subst hk'; intro hj a₁ hi1 hi2
        simp only [heq_eq_eq, castEntry_castEntry, castEntry_rfl]
      exact h2 hk2 _ _ _

/-- Any pair of entrywise assignments is preserved by `wireParEquiv`. -/
lemma wireParEquiv_apply_assign {X₁ Y₁ X₂ Y₂ XY₁ XY₂ : Box (Type w)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (φ : XY₁ ⟶ XY₂)
    (eInX : XY₁.inVal ≃ X₁.inVal × X₂.inVal) (eOutX : XY₁.outVal ≃ X₁.outVal × X₂.outVal)
    (eInY : XY₂.inVal ≃ Y₁.inVal × Y₂.inVal) (eOutY : XY₂.outVal ≃ Y₁.outVal × Y₂.outVal)
    (hIn : ∀ i₁ i₂ k₁ k₂,
      eInX (vinp φ (eInY.symm (i₁, i₂), eOutX.symm (k₁, k₂))) =
        (vinp φ₁ (i₁, k₁), vinp φ₂ (i₂, k₂)))
    (hOut : ∀ k₁ k₂, eOutY (voutp φ (eOutX.symm (k₁, k₂))) = (voutp φ₁ k₁, voutp φ₂ k₂))
    (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂)
    {α β : Type*} (a₁ : ∀ i j, M₁ (i, j) → α) (a₂ : ∀ i j, M₂ (i, j) → β)
    (i : XY₂.inVal) (j : XY₂.outVal)
    (s : (SetMatrix.wire φ fun p ↦ M₁ ((eInX p.1).1, (eOutX p.2).1) ×
      M₂ ((eInX p.1).2, (eOutX p.2).2)) (i, j)) :
    let r := wireParEquiv φ₁ φ₂ φ eInX eOutX eInY eOutY hIn hOut M₁ M₂ i j s
    (a₁ (vinp φ₁ ((eInY i).1, r.1.1.1)) r.1.1.1 r.1.2,
     a₂ (vinp φ₂ ((eInY i).2, r.2.1.1)) r.2.1.1 r.2.2) =
    (a₁ (eInX (vinp φ (i, s.1.1))).1 (eOutX s.1.1).1 s.2.1,
     a₂ (eInX (vinp φ (i, s.1.1))).2 (eOutX s.1.1).2 s.2.2) := by
  rcases s with ⟨⟨k, hk⟩, ⟨x₁, x₂⟩⟩
  dsimp only [wireParEquiv, Equiv.coe_fn_mk]
  exact Prod.ext (apply_castEntry a₁ _ rfl x₁) (apply_castEntry a₂ _ rfl x₂)

/-- Wiring along the identity diagram preserves a matrix of sets up to isomorphism. -/
def wireIdIso {X : Box (Type w)} (M : SetMatrix X) : Iso (M.wire (𝟙 X)) M where
  equiv i j := wireEquivOfBijection (𝟙 X) M id (Equiv.refl X.outVal)
    (fun i k ↦ vinp_id X (i, k)) (fun k ↦ voutp_id X k) i j

/-- Wiring distributes over composition of wiring diagrams up to isomorphism. -/
def wireCompIso {X Y Z : Box (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (M : SetMatrix X) :
    Iso ((M.wire φ).wire ψ) (M.wire (φ ≫ ψ)) where
  equiv i j :=
    { toFun := fun ⟨⟨l, hl⟩, ⟨⟨k, hk⟩, x⟩⟩ ↦
        ⟨⟨k, (voutp_comp φ ψ k).trans (hk.symm ▸ hl)⟩,
          castEntry ((congrArg (fun l' ↦ vinp φ (vinp ψ (i, l'), k)) hk.symm).trans
            (vinp_comp φ ψ i k).symm) rfl x⟩
      invFun := fun ⟨⟨k, hk⟩, x⟩ ↦
        ⟨⟨voutp φ k, (voutp_comp φ ψ k).symm.trans hk⟩,
          ⟨⟨k, rfl⟩, castEntry (vinp_comp φ ψ i k) rfl x⟩⟩
      left_inv := by
        rintro ⟨⟨l, hl⟩, ⟨⟨k, hk⟩, x⟩⟩
        refine Sigma.ext (Subtype.ext hk) ?_
        have hgen : ∀ {l' : Y.outVal} (hl' : l' = l)
            (hk' : voutp φ k = l')
            (hi₁ : vinp φ (vinp ψ (i, l), k) = vinp (φ ≫ ψ) (i, k))
            (hi₂ : vinp (φ ≫ ψ) (i, k) = vinp φ (vinp ψ (i, l'), k)),
            HEq (⟨⟨k, hk'⟩, castEntry hi₂ rfl (castEntry hi₁ rfl x)⟩ :
              Σ k : {k : X.outVal // voutp φ k = l'}, M (vinp φ (vinp ψ (i, l'), k.1), k.1))
              (⟨⟨k, hk⟩, x⟩ :
                Σ k : {k : X.outVal // voutp φ k = l}, M (vinp φ (vinp ψ (i, l), k.1), k.1)) := by
          intro l' hl'; subst hl'; intro _ hi₁ hi₂
          simp only [heq_eq_eq]
          refine Sigma.ext (Subtype.ext rfl) ?_
          simp only [heq_eq_eq, castEntry_castEntry, castEntry_rfl]
        exact hgen hk _ _ _
      right_inv := by
        rintro ⟨⟨k, hk⟩, x⟩
        refine Sigma.ext (Subtype.ext rfl) ?_
        simp only [heq_eq_eq, castEntry_castEntry, castEntry_rfl] }

/-- Wiring commutes with parallel composition up to isomorphism. -/
def wireParIso {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂) :
    Iso ((M₁.par M₂).wire (WiringDiagram.par φ₁ φ₂)) ((M₁.wire φ₁).par (M₂.wire φ₂)) where
  equiv i j := wireParEquiv φ₁ φ₂ (WiringDiagram.par φ₁ φ₂)
    (X₁.parInEquiv X₂) (X₁.parOutEquiv X₂) (Y₁.parInEquiv Y₂) (Y₁.parOutEquiv Y₂)
    (fun i₁ i₂ k₁ k₂ ↦ vinp_par φ₁ φ₂ i₁ i₂ k₁ k₂)
    (fun k₁ k₂ ↦ voutp_par φ₁ φ₂ k₁ k₂) M₁ M₂ i j

private def assocOutEquiv (X Y Z : Box (Type w)) :
    ((X ⊗ Y) ⊗ Z).outVal ≃ (X ⊗ (Y ⊗ Z)).outVal :=
  ((Box.parOutEquiv (X ⊗ Y) Z).trans (Equiv.prodCongr (Box.parOutEquiv X Y) (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Box.parOutEquiv Y Z).symm).trans
        (Box.parOutEquiv X (Y ⊗ Z)).symm))

private def assocInFun (X Y Z : Box (Type w)) (i : (X ⊗ (Y ⊗ Z)).inVal) :
    ((X ⊗ Y) ⊗ Z).inVal :=
  (Box.parInEquiv (X ⊗ Y) Z).symm
    ((Box.parInEquiv X Y).symm ((Box.parInEquiv X (Y ⊗ Z) i).1,
      (Box.parInEquiv Y Z (Box.parInEquiv X (Y ⊗ Z) i).2).1),
     (Box.parInEquiv Y Z (Box.parInEquiv X (Y ⊗ Z) i).2).2)

/-- Associativity coherence isomorphism for parallel composition of matrices of sets. -/
def isoParAssoc {X Y Z : Box (Type w)} (M₁ : SetMatrix X) (M₂ : SetMatrix Y) (M₃ : SetMatrix Z) :
    Iso (((M₁.par M₂).par M₃).wire (α_ X Y Z).hom) (M₁.par (M₂.par M₃)) where
  equiv i j :=
    (wireEquivOfBijection (α_ X Y Z).hom ((M₁.par M₂).par M₃) (assocInFun X Y Z)
      (assocOutEquiv X Y Z)
      (fun i w ↦ by
        obtain ⟨⟨x, yz⟩, rfl⟩ := (Box.parInEquiv X (Y ⊗ Z)).symm.surjective i
        obtain ⟨⟨y, z⟩, rfl⟩ := (Box.parInEquiv Y Z).symm.surjective yz
        simpa [assocInFun] using vinp_associator_hom_apply x y z w)
      (fun k ↦ by
        obtain ⟨⟨xy, z⟩, rfl⟩ := (Box.parOutEquiv (X ⊗ Y) Z).symm.surjective k
        obtain ⟨⟨x, y⟩, rfl⟩ := (Box.parOutEquiv X Y).symm.surjective xy
        simpa [assocOutEquiv] using voutp_associator_hom x y z) i j).trans
      (by
        simpa [par, assocInFun, assocOutEquiv, id] using
          Equiv.prodAssoc
            (M₁ ((Box.parInEquiv X (Y ⊗ Z) i).1, (Box.parOutEquiv X (Y ⊗ Z) j).1))
            (M₂ ((Box.parInEquiv Y Z (Box.parInEquiv X (Y ⊗ Z) i).2).1,
                 (Box.parOutEquiv Y Z (Box.parOutEquiv X (Y ⊗ Z) j).2).1))
            (M₃ ((Box.parInEquiv Y Z (Box.parInEquiv X (Y ⊗ Z) i).2).2,
                 (Box.parOutEquiv Y Z (Box.parOutEquiv X (Y ⊗ Z) j).2).2)))

private def leftUnitorOutEquiv (X : Box (Type w)) :
    ((𝟙_ (Box (Type w))) ⊗ X).outVal ≃ X.outVal :=
  (Box.parOutEquiv (Box.closed (Type w)) X).trans
    ((Equiv.prodCongr typeProdEmptyEquiv.{w, 1} (Equiv.refl _)).trans (Equiv.punitProd _))

private def leftUnitorInFun (X : Box (Type w)) (i : X.inVal) :
    ((𝟙_ (Box (Type w))) ⊗ X).inVal :=
  (Box.parInEquiv (Box.closed (Type w)) X).symm
    (typeProdEmptyEquiv.{w, 1}.symm PUnit.unit, i)

/-- Left unitor coherence isomorphism for matrices of sets. -/
def isoLeftUnit {X : Box (Type w)} (M : SetMatrix X) :
    Iso ((SetMatrix.unit.par M).wire (λ_ X).hom) M where
  equiv i j :=
    (wireEquivOfBijection (λ_ X).hom (SetMatrix.unit.par M) (leftUnitorInFun X)
      (leftUnitorOutEquiv X)
      (fun i w ↦ vinp_leftUnitor_hom_apply i w)
      (fun k ↦ by
        obtain ⟨⟨e, x⟩, rfl⟩ := (Box.parOutEquiv (Box.closed (Type w)) X).symm.surjective k
        have he : e = typeProdEmptyEquiv.{w, 1}.symm PUnit.unit :=
          funext fun p ↦ TypedFinSet.emptyElim p
        subst he
        simpa [leftUnitorOutEquiv] using voutp_leftUnitor_hom_apply x) i j).trans
      (by simpa [par, unit, leftUnitorInFun, leftUnitorOutEquiv] using Equiv.punitProd (M (i, j)))

private def rightUnitorOutEquiv (X : Box (Type w)) :
    (X ⊗ (𝟙_ (Box (Type w)))).outVal ≃ X.outVal :=
  (Box.parOutEquiv X (Box.closed (Type w))).trans
    ((Equiv.prodCongr (Equiv.refl _) typeProdEmptyEquiv.{w, 1}).trans (Equiv.prodPUnit _))

private def rightUnitorInFun (X : Box (Type w)) (i : X.inVal) :
    (X ⊗ (𝟙_ (Box (Type w)))).inVal :=
  (Box.parInEquiv X (Box.closed (Type w))).symm
    (i, typeProdEmptyEquiv.{w, 1}.symm PUnit.unit)

/-- Right unitor coherence isomorphism for matrices of sets. -/
def isoRightUnit {X : Box (Type w)} (M : SetMatrix X) :
    Iso ((M.par SetMatrix.unit).wire (ρ_ X).hom) M where
  equiv i j :=
    (wireEquivOfBijection (ρ_ X).hom (M.par SetMatrix.unit) (rightUnitorInFun X)
      (rightUnitorOutEquiv X)
      (fun i w ↦ vinp_rightUnitor_hom_apply i w)
      (fun k ↦ by
        obtain ⟨⟨x, e⟩, rfl⟩ := (Box.parOutEquiv X (Box.closed (Type w))).symm.surjective k
        have he : e = typeProdEmptyEquiv.{w, 1}.symm PUnit.unit :=
          funext fun p ↦ TypedFinSet.emptyElim p
        subst he
        simpa [rightUnitorOutEquiv] using voutp_rightUnitor_hom_apply x) i j).trans
      (by simpa [par, unit, rightUnitorInFun, rightUnitorOutEquiv] using Equiv.prodPUnit (M (i, j)))

private def braidingOutEquiv (X Y : Box (Type w)) :
    (X ⊗ Y).outVal ≃ (Y ⊗ X).outVal :=
  (Box.parOutEquiv X Y).trans ((Equiv.prodComm _ _).trans (Box.parOutEquiv Y X).symm)

private def braidingInFun (X Y : Box (Type w)) (i : (Y ⊗ X).inVal) :
    (X ⊗ Y).inVal :=
  (Box.parInEquiv X Y).symm ((Box.parInEquiv Y X i).2, (Box.parInEquiv Y X i).1)

/-- Braiding coherence isomorphism for parallel composition of matrices of sets. -/
def isoBraiding {X Y : Box (Type w)} (M₁ : SetMatrix X) (M₂ : SetMatrix Y) :
    Iso ((M₁.par M₂).wire (β_ X Y).hom) (M₂.par M₁) where
  equiv i j :=
    (wireEquivOfBijection (β_ X Y).hom (M₁.par M₂) (braidingInFun X Y)
      (braidingOutEquiv X Y)
      (fun i w ↦ by
        obtain ⟨⟨y, x⟩, rfl⟩ := (Box.parInEquiv Y X).symm.surjective i
        simpa [braidingInFun] using vinp_braiding_hom_apply x y w)
      (fun k ↦ by
        obtain ⟨⟨x, y⟩, rfl⟩ := (Box.parOutEquiv X Y).symm.surjective k
        simpa [braidingOutEquiv] using voutp_braiding_hom_apply x y) i j).trans
      (by
        simpa [par, braidingInFun, braidingOutEquiv] using
          Equiv.prodComm
            (M₁ ((Box.parInEquiv Y X i).2, (Box.parOutEquiv Y X j).2))
            (M₂ ((Box.parInEquiv Y X i).1, (Box.parOutEquiv Y X j).1)))

/-- Setoid of entrywise isomorphism on `SetMatrix X`. -/
def isoSetoid (X : Box (Type w)) : Setoid (SetMatrix X) where
  r M₁ M₂ := Nonempty (Iso M₁ M₂)
  iseqv :=
    { refl := fun M ↦ ⟨Iso.refl M⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end SetMatrix

/-- Quotient of matrices of sets on `X` by entrywise isomorphism (`MatS(X)`). -/
abbrev MatSQuot (X : Box (Type w)) : Type (w + 1) :=
  Quotient (SetMatrix.isoSetoid X)

namespace MatSQuot

/-- Quotient class of a matrix of sets. -/
def mk {X : Box (Type w)} (M : SetMatrix X) : MatSQuot X :=
  Quotient.mk (SetMatrix.isoSetoid X) M

/-- Equality in `MatSQuot X` witnessed by an isomorphism `SetMatrix.Iso`. -/
lemma sound {X : Box (Type w)} {M₁ M₂ : SetMatrix X} (e : SetMatrix.Iso M₁ M₂) :
    mk M₁ = mk M₂ :=
  Quotient.sound ⟨e⟩

/-- Induction principle on `MatSQuot X`. -/
@[elab_as_elim]
private lemma ind {X : Box (Type w)} {motive : MatSQuot X → Prop}
    (h : ∀ M : SetMatrix X, motive (mk M)) (m : MatSQuot X) : motive m :=
  Quotient.ind h m

/-- Existence of a representative in `MatSQuot`. -/
lemma exists_mk {X : Box (Type w)} (q : MatSQuot X) : ∃ M, mk M = q :=
  ind (fun M ↦ ⟨M, rfl⟩) q


/-- Unit class in `MatSQuot □`. -/
def unit : MatSQuot (Box.closed (Type w)) :=
  mk SetMatrix.unit

/-- Wiring diagram action on `MatSQuot`. -/
def wire {X Y : Box (Type w)} (φ : X ⟶ Y) : MatSQuot X → MatSQuot Y :=
  Quotient.lift (fun M ↦ mk (M.wire φ)) fun _ _ ⟨e⟩ ↦ sound (e.wire φ)

/-- Parallel composition on `MatSQuot`. -/
def par {X₁ X₂ : Box (Type w)} : MatSQuot X₁ → MatSQuot X₂ → MatSQuot (X₁.par X₂) :=
  Quotient.lift₂ (fun M₁ M₂ ↦ mk (M₁.par M₂)) fun _ _ _ _ ⟨e₁⟩ ⟨e₂⟩ ↦ sound (e₁.par e₂)

/-- Entrywise cardinality `ℕ∞` of an isomorphism class of matrices of sets. -/
noncomputable def encard {X : Box (Type w)} (m : MatSQuot X) (i : X.inVal) (j : X.outVal) : ℕ∞ :=
  Quotient.lift (s := SetMatrix.isoSetoid X) (fun M : SetMatrix X ↦ ENat.card (M (i, j)))
    (fun _ _ ⟨e⟩ ↦ ENat.card_congr (e.equiv i j)) m

@[simp]
lemma wire_mk {X Y : Box (Type w)} (φ : X ⟶ Y) (M : SetMatrix X) :
    wire φ (mk M) = mk (M.wire φ) := by
  rfl

@[simp]
lemma par_mk {X₁ X₂ : Box (Type w)} (M₁ : SetMatrix X₁) (M₂ : SetMatrix X₂) :
    par (mk M₁) (mk M₂) = mk (M₁.par M₂) := by
  rfl

@[simp]
lemma encard_mk {X : Box (Type w)} (M : SetMatrix X) (i : X.inVal) (j : X.outVal) :
    (mk M).encard i j = ENat.card (M (i, j)) := by
  rfl

@[simp]
lemma wire_id {X : Box (Type w)} (m : MatSQuot X) : wire (𝟙 X) m = m :=
  Quotient.inductionOn m fun M ↦ sound (SetMatrix.wireIdIso M)

/-- Composition compatibility of wiring on `MatSQuot`
(Theorem 4.38). -/
@[simp]
lemma wire_comp {X Y Z : Box (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (m : MatSQuot X) :
    wire (φ ≫ ψ) m = wire ψ (wire φ m) :=
  Quotient.inductionOn m fun M ↦ (sound (SetMatrix.wireCompIso φ ψ M)).symm

/-- Parallel compatibility of wiring on `MatSQuot`
(Theorem 4.38). -/
@[simp]
lemma wire_par {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (m₁ : MatSQuot X₁) (m₂ : MatSQuot X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par m₁ m₂) = par (wire φ₁ m₁) (wire φ₂ m₂) :=
  Quotient.inductionOn₂ m₁ m₂ fun M₁ M₂ ↦ sound (SetMatrix.wireParIso φ₁ φ₂ M₁ M₂)

end MatSQuot

/-- The matrices-of-sets functor `MatS : Box (Type w) ⥤ Type (w + 1)`
(Theorem 4.38). -/
@[expose] def MatSFunctor : Box (Type w) ⥤ Type (w + 1) where
  obj X := MatSQuot X
  map φ := ↾(MatSQuot.wire φ)
  map_id X := by ext m; exact MatSQuot.wire_id m
  map_comp φ ψ := by ext m; exact MatSQuot.wire_comp φ ψ m

@[simp]
lemma MatSFunctor_obj (X : Box (Type w)) : MatSFunctor.{w}.obj X = MatSQuot X := by rfl

@[simp]
lemma MatSFunctor_map {X Y : Box (Type w)} (φ : X ⟶ Y) :
    MatSFunctor.{w}.map φ = ↾(MatSQuot.wire φ) := by
  rfl

/-- Lax monoidal structure on `MatSFunctor`
(Theorem 4.38). -/
instance instLaxMonoidalMatSFunctor : (MatSFunctor.{w}).LaxMonoidal where
  ε := ↾(fun _ ↦ MatSQuot.unit.{w})
  μ _ _ := ↾(fun p ↦ p.1.par p.2)
  μ_natural_left {X Y} φ X' := by
    ext ⟨m₁, m₂⟩
    exact ((MatSQuot.wire_par φ (𝟙 X') m₁ m₂).trans
      (congrArg (MatSQuot.par (MatSQuot.wire φ m₁)) (MatSQuot.wire_id m₂))).symm
  μ_natural_right {X Y} X' φ := by
    ext ⟨m₁, m₂⟩
    exact ((MatSQuot.wire_par (𝟙 X') φ m₁ m₂).trans
      (congrArg (fun x ↦ MatSQuot.par x (MatSQuot.wire φ m₂)) (MatSQuot.wire_id m₁))).symm
  associativity X Y Z := by
    ext ⟨⟨m₁, m₂⟩, m₃⟩
    refine Quotient.inductionOn₃ m₁ m₂ m₃ fun M₁ M₂ M₃ ↦ ?_
    exact MatSQuot.sound (SetMatrix.isoParAssoc M₁ M₂ M₃)
  left_unitality X := by
    ext ⟨_, m⟩
    refine Quotient.inductionOn m fun M ↦ ?_
    exact (MatSQuot.sound (SetMatrix.isoLeftUnit M)).symm
  right_unitality X := by
    ext ⟨m, _⟩
    refine Quotient.inductionOn m fun M ↦ ?_
    exact (MatSQuot.sound (SetMatrix.isoRightUnit M)).symm

@[simp]
lemma laxMonoidal_MatSFunctor_ε :
    Functor.LaxMonoidal.ε MatSFunctor.{w} = ↾(fun _ ↦ MatSQuot.unit.{w}) := by
  rfl

@[simp]
lemma laxMonoidal_MatSFunctor_μ (X₁ X₂ : Box (Type w)) :
    Functor.LaxMonoidal.μ MatSFunctor.{w} X₁ X₂ =
      ↾(fun p : MatSQuot X₁ × MatSQuot X₂ ↦ p.1.par p.2) := by
  rfl

/-- Theorem 4.38: `MatS : Box (Type w) ⥤ Type (w + 1)`
is a symmetric monoidal (lax braided) functor. -/
instance instLaxBraidedMatSFunctor : (MatSFunctor.{w}).LaxBraided where
  braided X Y := by
    ext ⟨m₁, m₂⟩
    refine Quotient.inductionOn₂ m₁ m₂ fun M₁ M₂ ↦ ?_
    exact MatSQuot.sound (SetMatrix.isoBraiding M₁ M₂)

/-! ### 2. Steady-State Set Matrices for Discrete Systems (`StstS : DS ⟶ MatS`) -/

namespace DiscreteSystem

/-- Matrix of steady state-sets `StstS(F)` of a discrete dynamical system `F`
(Definition 4.39,
Eq. (27)). -/
@[expose] def steadyStateMatrix {X : Box (Type w)} (F : DiscreteSystem X) : SetMatrix X :=
  fun p ↦ ↥(F.steadyStateSet p.1 p.2)

@[simp]
lemma steadyStateMatrix_apply {X : Box (Type w)} (F : DiscreteSystem X)
    (i : X.inVal) (j : X.outVal) :
    F.steadyStateMatrix (i, j) = ↥(F.steadyStateSet i j) :=
  rfl

/-- Isomorphism of steady-state matrices induced by an isomorphism of discrete systems. -/
def Iso.steadyStateMatrixIso {X : Box (Type w)} {F₁ F₂ : DiscreteSystem X} (e : Iso F₁ F₂) :
    SetMatrix.Iso F₁.steadyStateMatrix F₂.steadyStateMatrix where
  equiv i j := e.steadyStateSetEquiv i j

/-- Wiring commutes with taking matrices of steady state-sets up to entrywise bijection. -/
def steadyStateMatrixWireIso {X Y : Box (Type w)} (φ : X ⟶ Y) (F : DiscreteSystem X) :
    SetMatrix.Iso (F.steadyStateMatrix.wire φ) (F.wire φ).steadyStateMatrix where
  equiv i j :=
    { toFun := fun ⟨⟨k, hk⟩, ⟨s, hs⟩⟩ ↦
        let ⟨hrdt, hupd⟩ := (F.mem_steadyStateSet (vinp φ (i, k)) k s).mp hs
        ⟨s, ((F.wire φ).mem_steadyStateSet i j s).mpr
          ⟨(congrArg (voutp φ) hrdt).trans hk, by
            change F.update (vinp φ (i, F.readout s), s) = s
            rw [hrdt]; exact hupd⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        let ⟨hrdt, hupd⟩ := ((F.wire φ).mem_steadyStateSet i j s).mp hs
        ⟨⟨F.readout s, hrdt⟩,
          ⟨s, (F.mem_steadyStateSet (vinp φ (i, F.readout s)) (F.readout s) s).mpr ⟨rfl, hupd⟩⟩⟩
      left_inv := by
        rintro ⟨⟨k, hk⟩, ⟨s, hs⟩⟩
        have hrdt : F.readout s = k := ((F.mem_steadyStateSet _ k s).mp hs).1
        subst hrdt
        rfl
      right_inv := by
        rintro ⟨s, hs⟩
        rfl }

/-- The steady-state matrix of `DiscreteSystem.unit` is isomorphic to `SetMatrix.unit`. -/
def steadyStateMatrixUnitIso :
    SetMatrix.Iso SetMatrix.unit.{w} DiscreteSystem.unit.{w}.steadyStateMatrix where
  equiv i j :=
    { toFun := fun u ↦
        ⟨u, (DiscreteSystem.unit.mem_steadyStateSet i j u).mpr
          ⟨funext fun e ↦ TypedFinSet.emptyElim e, rfl⟩⟩
      invFun := fun s ↦ s.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Parallel composition commutes with taking matrices of steady state-sets up to entrywise
bijection. -/
def steadyStateMatrixParIso {X₁ X₂ : Box (Type w)}
    (F₁ : DiscreteSystem X₁) (F₂ : DiscreteSystem X₂) :
    SetMatrix.Iso (F₁.steadyStateMatrix.par F₂.steadyStateMatrix)
      (F₁.par F₂).steadyStateMatrix where
  equiv i j :=
    { toFun := fun ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ ↦
        let ⟨hr₁, hu₁⟩ := (F₁.mem_steadyStateSet _ _ s₁).mp hs₁
        let ⟨hr₂, hu₂⟩ := (F₂.mem_steadyStateSet _ _ s₂).mp hs₂
        ⟨(s₁, s₂),
          ((F₁.par F₂).mem_steadyStateSet i j (s₁, s₂)).mpr
            ⟨(X₁.parOutEquiv X₂).injective (by
              change (X₁.parOutEquiv X₂)
                ((X₁.parOutEquiv X₂).symm (F₁.readout s₁, F₂.readout s₂)) =
                (X₁.parOutEquiv X₂) j
              rw [Equiv.apply_symm_apply]
              exact Prod.ext hr₁ hr₂),
            Prod.ext hu₁ hu₂⟩⟩
      invFun := fun ⟨⟨s₁, s₂⟩, hs⟩ ↦
        let ⟨hr, hu⟩ := ((F₁.par F₂).mem_steadyStateSet i j (s₁, s₂)).mp hs
        have hrout : (F₁.readout s₁, F₂.readout s₂) = X₁.parOutEquiv X₂ j := by
          have h := congrArg (X₁.parOutEquiv X₂) hr
          change (X₁.parOutEquiv X₂)
            ((X₁.parOutEquiv X₂).symm (F₁.readout s₁, F₂.readout s₂)) =
            (X₁.parOutEquiv X₂) j at h
          rwa [Equiv.apply_symm_apply] at h
        (⟨s₁, (F₁.mem_steadyStateSet _ _ s₁).mpr ⟨congrArg Prod.fst hrout, congrArg Prod.fst hu⟩⟩,
         ⟨s₂, (F₂.mem_steadyStateSet _ _ s₂).mpr ⟨congrArg Prod.snd hrout, congrArg Prod.snd hu⟩⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

end DiscreteSystem

/-- Steady-state set matrix map `DSQuot X → MatSQuot X`
(Definition 4.39,
Eq. (27)). -/
def ststSetDSMap {X : Box (Type w)} : DSQuot X → MatSQuot X :=
  DSQuot.lift (fun F ↦ MatSQuot.mk F.steadyStateMatrix)
    fun _ _ ⟨e⟩ ↦ MatSQuot.sound e.steadyStateMatrixIso

@[simp]
lemma ststSetDSMap_mk {X : Box (Type w)} (F : DiscreteSystem X) :
    ststSetDSMap (DSQuot.mk F) = MatSQuot.mk F.steadyStateMatrix :=
  DSQuot.lift_mk _ _ F

/-- Natural transformation `StstS : DSFunctor ⟶ MatSFunctor` sending each discrete dynamical system
to its matrix of steady state-sets (Theorem 4.40). -/
def ststSetDS : DSFunctor.{w} ⟶ MatSFunctor.{w} where
  app _ := ↾ststSetDSMap
  naturality _ _ φ := by
    ext q
    obtain ⟨F, rfl⟩ := DSQuot.exists_mk q
    change ststSetDSMap (DSQuot.wire φ (DSQuot.mk F)) =
      MatSQuot.wire φ (ststSetDSMap (DSQuot.mk F))
    rw [DSQuot.wire_mk, ststSetDSMap_mk, ststSetDSMap_mk, MatSQuot.wire_mk]
    exact (MatSQuot.sound (DiscreteSystem.steadyStateMatrixWireIso φ F)).symm

@[simp]
lemma ststSetDS_app (X : Box (Type w)) :
    ststSetDS.{w}.app X = ↾ststSetDSMap := by rfl

private lemma dsQuot_unit_eq : DSQuot.unit.{w} = DSQuot.mk DiscreteSystem.unit.{w} := by
  have hlu := Functor.LaxMonoidal.left_unitality DSFunctor.{w} (Box.closed (Type w))
  rw [laxMonoidal_DSFunctor_ε, laxMonoidal_DSFunctor_μ, DSFunctor_map] at hlu
  have happ := congrArg (fun f ↦ f (PUnit.unit, DSQuot.mk DiscreteSystem.unit.{w})) hlu
  have hunit : DSQuot.mk DiscreteSystem.unit.{w} =
      DSQuot.wire (λ_ (Box.closed (Type w))).hom
        (DSQuot.par DSQuot.unit.{w} (DSQuot.mk DiscreteSystem.unit.{w})) := happ
  obtain ⟨G, hGq⟩ := DSQuot.exists_mk DSQuot.unit.{w}
  have hG := hunit
  rw [← hGq] at hG ⊢
  rw [DSQuot.par_mk, DSQuot.wire_mk] at hG
  obtain ⟨e⟩ := DSQuot.mk_eq_iff.mp hG.symm
  exact DSQuot.sound
    { equiv := (Equiv.prodPUnit G.State).symm.trans e.equiv
      readout_eq := fun _ ↦ funext fun p ↦ TypedFinSet.emptyElim p
      update_eq := fun _ _ ↦ rfl }

/-- Theorem 4.40 (`DS → MatS` part):
`ststSetDS : DSFunctor ⟶ MatSFunctor` is a monoidal natural transformation. -/
instance instIsMonoidalStstSetDS : NatTrans.IsMonoidal ststSetDS.{w} where
  unit := by
    rw [laxMonoidal_DSFunctor_ε, laxMonoidal_MatSFunctor_ε, ststSetDS_app]
    ext u
    change ststSetDSMap DSQuot.unit.{w} = MatSQuot.unit.{w}
    rw [dsQuot_unit_eq, ststSetDSMap_mk]
    exact (MatSQuot.sound DiscreteSystem.steadyStateMatrixUnitIso).symm
  tensor X₁ X₂ := by
    rw [laxMonoidal_DSFunctor_μ, laxMonoidal_MatSFunctor_μ, ststSetDS_app, ststSetDS_app,
      ststSetDS_app]
    ext ⟨q₁, q₂⟩
    obtain ⟨F₁, rfl⟩ := DSQuot.exists_mk q₁
    obtain ⟨F₂, rfl⟩ := DSQuot.exists_mk q₂
    change ststSetDSMap (DSQuot.par (DSQuot.mk F₁) (DSQuot.mk F₂)) =
      MatSQuot.par (ststSetDSMap (DSQuot.mk F₁)) (ststSetDSMap (DSQuot.mk F₂))
    rw [DSQuot.par_mk, ststSetDSMap_mk, ststSetDSMap_mk, ststSetDSMap_mk, MatSQuot.par_mk]
    exact (MatSQuot.sound (DiscreteSystem.steadyStateMatrixParIso F₁ F₂)).symm

/-- Entrywise cardinality of `ststSetDS` agrees with `DSQuot.steadyStateCount`. -/
theorem MatSQuot.encard_ststSetDS {X : Box (Type w)} (q : DSQuot X)
    (i : X.inVal) (j : X.outVal) :
    (ststSetDSMap q).encard i j = q.steadyStateCount i j := by
  obtain ⟨F, rfl⟩ := DSQuot.exists_mk q
  rw [ststSetDSMap_mk, MatSQuot.encard_mk, DSQuot.steadyStateCount_mk,
    DiscreteSystem.steadyStateCount_eq_encard, DiscreteSystem.steadyStateMatrix_apply,
    ENat.card_coe_set_eq]

end Papers.arxiv_1512_00802
