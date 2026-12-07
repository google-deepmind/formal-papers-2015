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

public import Papers.arxiv_1512_00802.WiringDiagrams

/-!
# Dependent-Product Evaluation of Wiring Diagrams (Lemma 3.12)

Formalizes the dependent-product maps `vinp`, `voutp` and the technical composition lemma
(Lemma 3.12) from Section 3.3 of David I. Spivak, *The steady states of coupled dynamical
systems compose according to matrix arithmetic* (`arXiv:1512.00802v2`):

1. **Concrete `Type`-valued evaluation** (`vinp`, `voutp`, `vinp_comp`, `voutp_comp`, `vinp_par`,
   `voutp_par`, and evaluation on the associator, unitors, and braiding).
2. **Categorical evaluation** (`catVin`, `catVout`, `catVin_comp`, `catVout_comp`) in any
   finite-product category `C`.

## Main declarations

- `Papers.arxiv_1512_00802.vinp`, `Papers.arxiv_1512_00802.voutp`
- `Papers.arxiv_1512_00802.vinp_comp`, `Papers.arxiv_1512_00802.voutp_comp`
- `Papers.arxiv_1512_00802.vinp_par`, `Papers.arxiv_1512_00802.voutp_par`
- `Papers.arxiv_1512_00802.catVin`, `Papers.arxiv_1512_00802.catVout`
- `Papers.arxiv_1512_00802.catVin_comp`, `Papers.arxiv_1512_00802.catVout_comp`

## Source correspondence

- Remark 3.11 (`DS--Invariant.tex:1657-1668`): `vinp`, `voutp`, `catVin`, `catVout`.
- Lemma 3.12 (`DS--Invariant.tex:1671-1679`): `vinp_comp`, `voutp_comp`, `catVin_comp`,
  `catVout_comp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v w

/-! ### 1. Concrete `Type`-Valued Evaluation Maps -/

section ConcreteDepProdMaps

/-- Dependent-product input map `vinp φ : Y.inVal × X.outVal → X.inVal` of a `Type`-wiring
diagram `φ : X ⟶ Y` (Remark 3.11). -/
def vinp {X Y : Box (Type w)} (φ : X ⟶ Y) (p : Y.inVal × X.outVal) : X.inVal :=
  typeProdMap (WiringDiagram.inHom φ) ((typeProdSumEquiv Y.inp X.outp).symm p)

/-- Dependent-product output map `voutp φ : X.outVal → Y.outVal` of a `Type`-wiring diagram
`φ : X ⟶ Y` (Remark 3.11). -/
def voutp {X Y : Box (Type w)} (φ : X ⟶ Y) (x : X.outVal) : Y.outVal :=
  typeProdMap (WiringDiagram.outHom φ) x

lemma vinp_def {X Y : Box (Type w)} (φ : X ⟶ Y) :
    vinp φ = fun p ↦ typeProdMap (WiringDiagram.inHom φ) ((typeProdSumEquiv Y.inp X.outp).symm p) :=
  by rfl

lemma voutp_def {X Y : Box (Type w)} (φ : X ⟶ Y) :
    voutp φ = typeProdMap (WiringDiagram.outHom φ) :=
  by rfl

lemma vinp_apply {X Y : Box (Type w)} (φ : X ⟶ Y) (y : Y.inVal) (x : X.outVal) (p : X.inp.ports) :
    vinp φ (y, x) p = cast ((WiringDiagram.inHom φ).type_eq_apply p)
      ((typeProdSumEquiv Y.inp X.outp).symm (y, x) (WiringDiagram.inHom φ p)) :=
  typeProdMap_apply (WiringDiagram.inHom φ) ((typeProdSumEquiv Y.inp X.outp).symm (y, x)) p

lemma voutp_apply {X Y : Box (Type w)} (φ : X ⟶ Y) (x : X.outVal) (q : Y.outp.ports) :
    voutp φ x q = cast ((WiringDiagram.outHom φ).type_eq_apply q)
      (x (WiringDiagram.outHom φ q)) :=
  typeProdMap_apply (WiringDiagram.outHom φ) x q

lemma vinp_apply_inlPort {X Y : Box (Type w)} (φ : X ⟶ Y) (y : Y.inVal) (x : X.outVal)
    (p : X.inp.ports) {q : Y.inp.ports} (hq : WiringDiagram.inHom φ p = TypedFinSet.inlPort q)
    (ht : Y.inp.typeOf q = X.inp.typeOf p) :
    vinp φ (y, x) p = cast ht (y q) := by
  have h := typeProdMap_apply_of_eq (WiringDiagram.inHom φ)
    ((typeProdSumEquiv Y.inp X.outp).symm (y, x)) p hq
  rw [vinp_def]
  exact h.trans (by rw [typeProdSumEquiv_symm_inlPort]; rfl)

lemma vinp_apply_inrPort {X Y : Box (Type w)} (φ : X ⟶ Y) (y : Y.inVal) (x : X.outVal)
    (p : X.inp.ports) {q : X.outp.ports} (hq : WiringDiagram.inHom φ p = TypedFinSet.inrPort q)
    (ht : X.outp.typeOf q = X.inp.typeOf p) :
    vinp φ (y, x) p = cast ht (x q) := by
  have h := typeProdMap_apply_of_eq (WiringDiagram.inHom φ)
    ((typeProdSumEquiv Y.inp X.outp).symm (y, x)) p hq
  rw [vinp_def]
  exact h.trans (by rw [typeProdSumEquiv_symm_inrPort]; rfl)

lemma voutp_apply_of_eq {X Y : Box (Type w)} (φ : X ⟶ Y) (x : X.outVal)
    (p : Y.outp.ports) {q : X.outp.ports} (hq : WiringDiagram.outHom φ p = q)
    (ht : X.outp.typeOf q = Y.outp.typeOf p) :
    voutp φ x p = cast ht (x q) :=
  typeProdMap_apply_of_eq (WiringDiagram.outHom φ) x p hq

@[simp]
lemma vinp_id (X : Box (Type w)) (p : X.inVal × X.outVal) : vinp (𝟙 X) p = p.1 := by
  funext i
  rw [vinp_apply_inlPort (𝟙 X) p.1 p.2 i (by simp) rfl]
  rfl

@[simp]
lemma voutp_id (X : Box (Type w)) (x : X.outVal) : voutp (𝟙 X) x = x := by
  funext i
  rw [voutp_apply_of_eq (𝟙 X) x i (by simp) rfl]
  rfl

/-- Technical lemma (Lemma 3.12), output component:
`voutp (φ ≫ ψ) = voutp ψ ∘ voutp φ`. -/
@[simp]
theorem voutp_comp {X Y Z : Box (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : X.outVal) :
    voutp (φ ≫ ψ) x = voutp ψ (voutp φ x) := by
  simp only [voutp_def, WiringDiagram.outHom_comp, typeProdMap_comp]

private lemma sumPort_cases_eq {C : Type u} {P Q : TypedFinSet C} (x : (P.sum Q).ports) :
    (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q) :=
  TypedFinSet.sumCases (motive := fun x ↦ (∃ p, x = TypedFinSet.inlPort p) ∨
    (∃ q, x = TypedFinSet.inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

/-- Technical lemma (Lemma 3.12), input component:
`vinp (φ ≫ ψ) (z, x) = vinp φ (vinp ψ (z, voutp φ x), x)`. -/
@[simp]
theorem vinp_comp {X Y Z : Box (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (z : Z.inVal) (x : X.outVal) :
    vinp (φ ≫ ψ) (z, x) = vinp φ (vinp ψ (z, voutp φ x), x) := by
  funext p
  rcases sumPort_cases_eq (WiringDiagram.inHom φ p) with ⟨y, h1⟩ | ⟨x', h1⟩
  · have hy : Y.inp.typeOf y = X.inp.typeOf p := by
      have ht := (WiringDiagram.inHom φ).type_eq_apply p; rw [h1] at ht; exact ht
    rw [vinp_apply_inlPort φ _ x p h1 hy]
    rcases sumPort_cases_eq (WiringDiagram.inHom ψ y) with ⟨z', h2⟩ | ⟨y', h2⟩
    · have hz' : Z.inp.typeOf z' = Y.inp.typeOf y := by
        have ht := (WiringDiagram.inHom ψ).type_eq_apply y; rw [h2] at ht; exact ht
      have hcomp : WiringDiagram.inHom (φ ≫ ψ) p = TypedFinSet.inlPort z' := by
        simp [h1, h2]
      rw [vinp_apply_inlPort (φ ≫ ψ) z x p hcomp (hz'.trans hy),
        vinp_apply_inlPort ψ z (voutp φ x) y h2 hz', cast_cast]
    · have hy' : Y.outp.typeOf y' = Y.inp.typeOf y := by
        have ht := (WiringDiagram.inHom ψ).type_eq_apply y; rw [h2] at ht; exact ht
      have hφy' : X.outp.typeOf (WiringDiagram.outHom φ y') = Y.outp.typeOf y' :=
        (WiringDiagram.outHom φ).type_eq_apply y'
      have hcomp : WiringDiagram.inHom (φ ≫ ψ) p =
          TypedFinSet.inrPort (WiringDiagram.outHom φ y') := by
        simp [h1, h2]
      rw [vinp_apply_inrPort (φ ≫ ψ) z x p hcomp ((hφy'.trans hy').trans hy),
        vinp_apply_inrPort ψ z (voutp φ x) y h2 hy', voutp_apply, cast_cast, cast_cast]
  · have hx' : X.outp.typeOf x' = X.inp.typeOf p := by
      have ht := (WiringDiagram.inHom φ).type_eq_apply p; rw [h1] at ht; exact ht
    have hcomp : WiringDiagram.inHom (φ ≫ ψ) p = TypedFinSet.inrPort x' := by
      simp [h1]
    rw [vinp_apply_inrPort (φ ≫ ψ) z x p hcomp hx', vinp_apply_inrPort φ _ x p h1 hx']

@[simp]
lemma vinp_par {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (y₁ : Y₁.inVal) (y₂ : Y₂.inVal) (x₁ : X₁.outVal) (x₂ : X₂.outVal) :
    (X₁.parInEquiv X₂) (vinp (WiringDiagram.par φ₁ φ₂)
      ((Y₁.parInEquiv Y₂).symm (y₁, y₂), (X₁.parOutEquiv X₂).symm (x₁, x₂))) =
      (vinp φ₁ (y₁, x₁), vinp φ₂ (y₂, x₂)) := by
  ext p
  · rw [Box.parInEquiv_apply_fst]
    rcases sumPort_cases_eq (WiringDiagram.inHom φ₁ p) with ⟨y, h⟩ | ⟨x', h⟩
    · have hy : Y₁.inp.typeOf y = X₁.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₁).type_eq_apply p; rw [h] at ht; exact ht
      have hpar : WiringDiagram.inHom (WiringDiagram.par φ₁ φ₂) (TypedFinSet.inlPort p) =
          TypedFinSet.inlPort (TypedFinSet.inlPort y) := by
        simp [h]
      have hlhs := vinp_apply_inlPort (WiringDiagram.par φ₁ φ₂)
        ((Y₁.parInEquiv Y₂).symm (y₁, y₂)) ((X₁.parOutEquiv X₂).symm (x₁, x₂))
        (TypedFinSet.inlPort p) hpar hy
      have hrhs := vinp_apply_inlPort φ₁ y₁ x₁ p h hy
      rw [Box.parInEquiv_symm_inlPort] at hlhs
      exact hlhs.trans hrhs.symm
    · have hx' : X₁.outp.typeOf x' = X₁.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₁).type_eq_apply p; rw [h] at ht; exact ht
      have hpar : WiringDiagram.inHom (WiringDiagram.par φ₁ φ₂) (TypedFinSet.inlPort p) =
          TypedFinSet.inrPort (TypedFinSet.inlPort x') := by
        simp [h]
      have hlhs := vinp_apply_inrPort (WiringDiagram.par φ₁ φ₂)
        ((Y₁.parInEquiv Y₂).symm (y₁, y₂)) ((X₁.parOutEquiv X₂).symm (x₁, x₂))
        (TypedFinSet.inlPort p) hpar hx'
      have hrhs := vinp_apply_inrPort φ₁ y₁ x₁ p h hx'
      rw [Box.parOutEquiv_symm_inlPort] at hlhs
      exact hlhs.trans hrhs.symm
  · rw [Box.parInEquiv_apply_snd]
    rcases sumPort_cases_eq (WiringDiagram.inHom φ₂ p) with ⟨y, h⟩ | ⟨x', h⟩
    · have hy : Y₂.inp.typeOf y = X₂.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₂).type_eq_apply p; rw [h] at ht; exact ht
      have hpar : WiringDiagram.inHom (WiringDiagram.par φ₁ φ₂) (TypedFinSet.inrPort p) =
          TypedFinSet.inlPort (TypedFinSet.inrPort y) := by
        simp [h]
      have hlhs := vinp_apply_inlPort (WiringDiagram.par φ₁ φ₂)
        ((Y₁.parInEquiv Y₂).symm (y₁, y₂)) ((X₁.parOutEquiv X₂).symm (x₁, x₂))
        (TypedFinSet.inrPort p) hpar hy
      have hrhs := vinp_apply_inlPort φ₂ y₂ x₂ p h hy
      rw [Box.parInEquiv_symm_inrPort] at hlhs
      exact hlhs.trans hrhs.symm
    · have hx' : X₂.outp.typeOf x' = X₂.inp.typeOf p := by
        have ht := (WiringDiagram.inHom φ₂).type_eq_apply p; rw [h] at ht; exact ht
      have hpar : WiringDiagram.inHom (WiringDiagram.par φ₁ φ₂) (TypedFinSet.inrPort p) =
          TypedFinSet.inrPort (TypedFinSet.inrPort x') := by
        simp [h]
      have hlhs := vinp_apply_inrPort (WiringDiagram.par φ₁ φ₂)
        ((Y₁.parInEquiv Y₂).symm (y₁, y₂)) ((X₁.parOutEquiv X₂).symm (x₁, x₂))
        (TypedFinSet.inrPort p) hpar hx'
      have hrhs := vinp_apply_inrPort φ₂ y₂ x₂ p h hx'
      rw [Box.parOutEquiv_symm_inrPort] at hlhs
      exact hlhs.trans hrhs.symm

@[simp]
lemma voutp_par {X₁ Y₁ X₂ Y₂ : Box (Type w)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (x₁ : X₁.outVal) (x₂ : X₂.outVal) :
    (Y₁.parOutEquiv Y₂) (voutp (WiringDiagram.par φ₁ φ₂) ((X₁.parOutEquiv X₂).symm (x₁, x₂))) =
      (voutp φ₁ x₁, voutp φ₂ x₂) := by
  ext q
  · rw [Box.parOutEquiv_apply_fst]
    have hpar : WiringDiagram.outHom (WiringDiagram.par φ₁ φ₂) (TypedFinSet.inlPort q) =
        TypedFinSet.inlPort (WiringDiagram.outHom φ₁ q) := by simp
    have hlhs := voutp_apply_of_eq (WiringDiagram.par φ₁ φ₂) ((X₁.parOutEquiv X₂).symm (x₁, x₂))
      (TypedFinSet.inlPort q) hpar ((WiringDiagram.outHom φ₁).type_eq_apply q)
    rw [Box.parOutEquiv_symm_inlPort] at hlhs
    exact hlhs.trans (voutp_apply φ₁ x₁ q).symm
  · rw [Box.parOutEquiv_apply_snd]
    have hpar : WiringDiagram.outHom (WiringDiagram.par φ₁ φ₂) (TypedFinSet.inrPort q) =
        TypedFinSet.inrPort (WiringDiagram.outHom φ₂ q) := by simp
    have hlhs := voutp_apply_of_eq (WiringDiagram.par φ₁ φ₂) ((X₁.parOutEquiv X₂).symm (x₁, x₂))
      (TypedFinSet.inrPort q) hpar ((WiringDiagram.outHom φ₂).type_eq_apply q)
    rw [Box.parOutEquiv_symm_inrPort] at hlhs
    exact hlhs.trans (voutp_apply φ₂ x₂ q).symm

lemma voutp_associator_hom {X Y Z : Box (Type w)}
    (x : X.outVal) (y : Y.outVal) (z : Z.outVal) :
    voutp (α_ X Y Z).hom ((Box.parOutEquiv (X ⊗ Y) Z).symm ((Box.parOutEquiv X Y).symm (x, y), z)) =
      (Box.parOutEquiv X (Y ⊗ Z)).symm (x, (Box.parOutEquiv Y Z).symm (y, z)) := by
  funext p
  rcases sumPort_cases_eq p with ⟨p, rfl⟩ | ⟨yz, rfl⟩
  · have h := voutp_apply_of_eq (α_ X Y Z).hom
      ((Box.parOutEquiv (X ⊗ Y) Z).symm ((Box.parOutEquiv X Y).symm (x, y), z))
      (TypedFinSet.inlPort p) (q := TypedFinSet.inlPort (TypedFinSet.inlPort p)) (by simp) rfl
    exact h.trans (by simp only [Box.parOutEquiv_symm_inlPort]; rfl)
  · rcases sumPort_cases_eq yz with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have h := voutp_apply_of_eq (α_ X Y Z).hom
        ((Box.parOutEquiv (X ⊗ Y) Z).symm ((Box.parOutEquiv X Y).symm (x, y), z))
        (TypedFinSet.inrPort (TypedFinSet.inlPort p))
        (q := TypedFinSet.inlPort (TypedFinSet.inrPort p)) (by simp) rfl
      exact h.trans (by simp only [Box.parOutEquiv_symm_inlPort, Box.parOutEquiv_symm_inrPort]; rfl)
    · have h := voutp_apply_of_eq (α_ X Y Z).hom
        ((Box.parOutEquiv (X ⊗ Y) Z).symm ((Box.parOutEquiv X Y).symm (x, y), z))
        (TypedFinSet.inrPort (TypedFinSet.inrPort p)) (q := TypedFinSet.inrPort p) (by simp) rfl
      exact h.trans (by simp only [Box.parOutEquiv_symm_inrPort]; rfl)

lemma vinp_associator_hom_apply {X Y Z : Box (Type w)}
    (x : X.inVal) (y : Y.inVal) (z : Z.inVal) (w : ((X ⊗ Y) ⊗ Z).outVal) :
    vinp (α_ X Y Z).hom ((Box.parInEquiv X (Y ⊗ Z)).symm (x, (Box.parInEquiv Y Z).symm (y, z)), w) =
      (Box.parInEquiv (X ⊗ Y) Z).symm ((Box.parInEquiv X Y).symm (x, y), z) := by
  funext p
  rcases sumPort_cases_eq p with ⟨xy, rfl⟩ | ⟨p, rfl⟩
  · rcases sumPort_cases_eq xy with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · have h := vinp_apply_inlPort (α_ X Y Z).hom
        ((Box.parInEquiv X (Y ⊗ Z)).symm (x, (Box.parInEquiv Y Z).symm (y, z))) w
        (TypedFinSet.inlPort (TypedFinSet.inlPort p)) (q := TypedFinSet.inlPort p) (by simp) rfl
      exact h.trans (by simp only [Box.parInEquiv_symm_inlPort]; rfl)
    · have h := vinp_apply_inlPort (α_ X Y Z).hom
        ((Box.parInEquiv X (Y ⊗ Z)).symm (x, (Box.parInEquiv Y Z).symm (y, z))) w
        (TypedFinSet.inlPort (TypedFinSet.inrPort p))
        (q := TypedFinSet.inrPort (TypedFinSet.inlPort p)) (by simp) rfl
      exact h.trans (by simp only [Box.parInEquiv_symm_inlPort, Box.parInEquiv_symm_inrPort]; rfl)
  · have h := vinp_apply_inlPort (α_ X Y Z).hom
      ((Box.parInEquiv X (Y ⊗ Z)).symm (x, (Box.parInEquiv Y Z).symm (y, z))) w
      (TypedFinSet.inrPort p) (q := TypedFinSet.inrPort (TypedFinSet.inrPort p)) (by simp) rfl
    exact h.trans (by simp only [Box.parInEquiv_symm_inrPort]; rfl)

lemma vinp_leftUnitor_hom_apply {X : Box (Type w)} (x : X.inVal)
    (w : ((𝟙_ (Box (Type w))) ⊗ X).outVal) :
    vinp (λ_ X).hom (x, w) =
      (Box.parInEquiv (Box.closed (Type w)) X).symm (typeProdEmptyEquiv.symm PUnit.unit, x) := by
  funext p
  rcases sumPort_cases_eq p with ⟨e, rfl⟩ | ⟨p, rfl⟩
  · exact TypedFinSet.emptyElim e
  · have h := vinp_apply_inlPort (λ_ X).hom x w (TypedFinSet.inrPort p) (q := p) (by simp) rfl
    exact h.trans (by simp only [Box.parInEquiv_symm_inrPort]; rfl)

lemma voutp_leftUnitor_hom_apply {X : Box (Type w)} (x : X.outVal) :
    voutp (λ_ X).hom
      ((Box.parOutEquiv (Box.closed (Type w)) X).symm
        (typeProdEmptyEquiv.symm PUnit.unit, x)) = x := by
  funext p
  have h := voutp_apply_of_eq (λ_ X).hom
    ((Box.parOutEquiv (Box.closed (Type w)) X).symm (typeProdEmptyEquiv.symm PUnit.unit, x))
    p (q := TypedFinSet.inrPort p) (by simp) rfl
  exact h.trans (by simp only [Box.parOutEquiv_symm_inrPort]; rfl)

lemma vinp_rightUnitor_hom_apply {X : Box (Type w)} (x : X.inVal)
    (w : (X ⊗ (𝟙_ (Box (Type w)))).outVal) :
    vinp (ρ_ X).hom (x, w) =
      (Box.parInEquiv X (Box.closed (Type w))).symm (x, typeProdEmptyEquiv.symm PUnit.unit) := by
  funext p
  rcases sumPort_cases_eq p with ⟨p, rfl⟩ | ⟨e, rfl⟩
  · have h := vinp_apply_inlPort (ρ_ X).hom x w (TypedFinSet.inlPort p) (q := p) (by simp) rfl
    exact h.trans (by simp only [Box.parInEquiv_symm_inlPort]; rfl)
  · exact TypedFinSet.emptyElim e

lemma voutp_rightUnitor_hom_apply {X : Box (Type w)} (x : X.outVal) :
    voutp (ρ_ X).hom
      ((Box.parOutEquiv X (Box.closed (Type w))).symm
        (x, typeProdEmptyEquiv.symm PUnit.unit)) = x := by
  funext p
  have h := voutp_apply_of_eq (ρ_ X).hom
    ((Box.parOutEquiv X (Box.closed (Type w))).symm (x, typeProdEmptyEquiv.symm PUnit.unit))
    p (q := TypedFinSet.inlPort p) (by simp) rfl
  exact h.trans (by simp only [Box.parOutEquiv_symm_inlPort]; rfl)

lemma vinp_braiding_hom_apply {X Y : Box (Type w)}
    (x : X.inVal) (y : Y.inVal) (w : (X ⊗ Y).outVal) :
    vinp (β_ X Y).hom ((Box.parInEquiv Y X).symm (y, x), w) =
      (Box.parInEquiv X Y).symm (x, y) := by
  funext p
  rcases sumPort_cases_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have h := vinp_apply_inlPort (β_ X Y).hom ((Box.parInEquiv Y X).symm (y, x)) w
      (TypedFinSet.inlPort p) (q := TypedFinSet.inrPort p) (by simp) rfl
    exact h.trans (by simp only [Box.parInEquiv_symm_inlPort, Box.parInEquiv_symm_inrPort]; rfl)
  · have h := vinp_apply_inlPort (β_ X Y).hom ((Box.parInEquiv Y X).symm (y, x)) w
      (TypedFinSet.inrPort p) (q := TypedFinSet.inlPort p) (by simp) rfl
    exact h.trans (by simp only [Box.parInEquiv_symm_inlPort, Box.parInEquiv_symm_inrPort]; rfl)

lemma voutp_braiding_hom_apply {X Y : Box (Type w)} (x : X.outVal) (y : Y.outVal) :
    voutp (β_ X Y).hom ((Box.parOutEquiv X Y).symm (x, y)) =
      (Box.parOutEquiv Y X).symm (y, x) := by
  funext p
  rcases sumPort_cases_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have h := voutp_apply_of_eq (β_ X Y).hom ((Box.parOutEquiv X Y).symm (x, y))
      (TypedFinSet.inlPort p) (q := TypedFinSet.inrPort p) (by simp) rfl
    exact h.trans (by simp only [Box.parOutEquiv_symm_inlPort, Box.parOutEquiv_symm_inrPort]; rfl)
  · have h := voutp_apply_of_eq (β_ X Y).hom ((Box.parOutEquiv X Y).symm (x, y))
      (TypedFinSet.inrPort p) (q := TypedFinSet.inlPort p) (by simp) rfl
    exact h.trans (by simp only [Box.parOutEquiv_symm_inlPort, Box.parOutEquiv_symm_inrPort]; rfl)

end ConcreteDepProdMaps

/-! ### 2. Categorical Evaluation Maps (Lemma 3.12) -/

section CategoricalTechnicalLemma

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- Categorical dependent-product input map `catVin φ : dProd(Y.in) × dProd(X.out) ⟶ dProd(X.in)`
for any finite-product category `C`. -/
noncomputable def catVin {X Y : Box C} (φ : X ⟶ Y) :
    depProdObj Y.inp ⨯ depProdObj X.outp ⟶ depProdObj X.inp :=
  (depProdSumIso Y.inp X.outp).inv ≫ depProdHom (WiringDiagram.inHom φ)

/-- Categorical dependent-product output map `catVout φ : dProd(X.out) ⟶ dProd(Y.out)`. -/
noncomputable def catVout {X Y : Box C} (φ : X ⟶ Y) :
    depProdObj X.outp ⟶ depProdObj Y.outp :=
  depProdHom (WiringDiagram.outHom φ)

/-- Lemma 3.12 in full categorical generality:
`catVout (φ ≫ ψ) = catVout φ ≫ catVout ψ`. -/
theorem catVout_comp {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    catVout (φ ≫ ψ) = catVout φ ≫ catVout ψ := by
  dsimp only [catVout]
  rw [WiringDiagram.outHom_comp, depProdHom_comp]

private lemma pi_eq_of_port_eq {Q : TypedFinSet C} {q₁ q₂ : Q.ports} (hq : q₁ = q₂)
    {T : C} (h₁ : Q.typeOf q₁ = T) (h₂ : Q.typeOf q₂ = T) :
    Pi.π Q.typeOf q₁ ≫ eqToHom h₁ = Pi.π Q.typeOf q₂ ≫ eqToHom h₂ := by
  subst hq; simp

/-- Lemma 3.12 in full categorical generality:
`catVin (φ ≫ ψ) = prod.lift (prod.map (𝟙 _) (catVout φ) ≫ catVin ψ) prod.snd ≫ catVin φ`. -/
theorem catVin_comp {X Y Z : Box C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    catVin (φ ≫ ψ) =
      prod.lift (prod.map (𝟙 (depProdObj Z.inp)) (catVout φ) ≫ catVin ψ) prod.snd ≫
        catVin φ := by
  dsimp only [catVin, catVout]
  apply Pi.hom_ext
  intro p
  simp only [Category.assoc, depProdHom_π]
  rcases sumPort_cases_eq (WiringDiagram.inHom φ p) with ⟨y, h1⟩ | ⟨x', h1⟩
  · have hy : Y.inp.typeOf y = X.inp.typeOf p := by
      have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [h1] at h; exact h
    rcases sumPort_cases_eq (WiringDiagram.inHom ψ y) with ⟨z, h2⟩ | ⟨y', h2⟩
    · have hz : Z.inp.typeOf z = Y.inp.typeOf y := by
        have h := (WiringDiagram.inHom ψ).type_eq_apply y; rw [h2] at h; exact h
      have hxy : WiringDiagram.inHom (φ ≫ ψ) p = TypedFinSet.inlPort z := by
        simp [h1, h2]
      rw [pi_eq_of_port_eq hxy ((WiringDiagram.inHom (φ ≫ ψ)).type_eq_apply p) (hz.trans hy)]
      rw [pi_eq_of_port_eq h1 ((WiringDiagram.inHom φ).type_eq_apply p) hy]
      rw [depProdSumIso_inv_π_inlPort_assoc, depProdSumIso_inv_π_inlPort_assoc]
      calc
        (prod.fst ≫ Pi.π Z.inp.typeOf z) ≫ eqToHom (hz.trans hy)
            = prod.fst ≫ Pi.π Z.inp.typeOf z ≫ eqToHom hz ≫ eqToHom hy := by
                simp [Category.assoc, eqToHom_trans]
        _ = (prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫ prod.fst) ≫
              Pi.π Z.inp.typeOf z ≫ eqToHom hz ≫ eqToHom hy := by
                rw [prod.map_fst, Category.comp_id]
        _ = prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
              ((depProdSumIso Z.inp Y.outp).inv ≫
                Pi.π (Z.inp.sum Y.outp).typeOf (TypedFinSet.inlPort z)) ≫
                eqToHom hz ≫ eqToHom hy := by
                rw [depProdSumIso_inv_π_inlPort, Category.assoc]
                exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
        _ = prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
              (depProdSumIso Z.inp Y.outp).inv ≫
                (Pi.π (Z.inp.sum Y.outp).typeOf (WiringDiagram.inHom ψ y) ≫
                  eqToHom ((WiringDiagram.inHom ψ).type_eq_apply y)) ≫ eqToHom hy := by
                rw [pi_eq_of_port_eq h2 ((WiringDiagram.inHom ψ).type_eq_apply y) hz]
                simp [Category.assoc]
        _ = (prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
              (depProdSumIso Z.inp Y.outp).inv ≫ depProdHom (WiringDiagram.inHom ψ)) ≫
              Pi.π Y.inp.typeOf y ≫ eqToHom hy := by
                simp only [Category.assoc, depProdHom_π_assoc]
        _ = prod.lift
              (prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
                (depProdSumIso Z.inp Y.outp).inv ≫ depProdHom (WiringDiagram.inHom ψ))
              prod.snd ≫
              (prod.fst ≫ Pi.π Y.inp.typeOf y) ≫ eqToHom hy := by
                simp only [← Category.assoc, prod.lift_fst]
    · have hy' : Y.outp.typeOf y' = Y.inp.typeOf y := by
        have h := (WiringDiagram.inHom ψ).type_eq_apply y; rw [h2] at h; exact h
      have hxy : WiringDiagram.inHom (φ ≫ ψ) p =
          TypedFinSet.inrPort (WiringDiagram.outHom φ y') := by
        simp [h1, h2]
      have hφy' : X.outp.typeOf (WiringDiagram.outHom φ y') = Y.outp.typeOf y' :=
        (WiringDiagram.outHom φ).type_eq_apply y'
      rw [pi_eq_of_port_eq hxy ((WiringDiagram.inHom (φ ≫ ψ)).type_eq_apply p)
        ((hφy'.trans hy').trans hy)]
      rw [pi_eq_of_port_eq h1 ((WiringDiagram.inHom φ).type_eq_apply p) hy]
      rw [depProdSumIso_inv_π_inrPort_assoc, depProdSumIso_inv_π_inlPort_assoc]
      calc
        (prod.snd ≫ Pi.π X.outp.typeOf (WiringDiagram.outHom φ y')) ≫
            eqToHom ((hφy'.trans hy').trans hy)
            = prod.snd ≫ (Pi.π X.outp.typeOf (WiringDiagram.outHom φ y') ≫ eqToHom hφy') ≫
                eqToHom hy' ≫ eqToHom hy := by
                simp [Category.assoc, eqToHom_trans]
        _ = (prod.snd ≫ depProdHom (WiringDiagram.outHom φ)) ≫
              Pi.π Y.outp.typeOf y' ≫ eqToHom hy' ≫ eqToHom hy := by
                rw [← depProdHom_π]; simp [Category.assoc]
        _ = (prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫ prod.snd) ≫
              Pi.π Y.outp.typeOf y' ≫ eqToHom hy' ≫ eqToHom hy := by
                rw [prod.map_snd]
        _ = prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
              ((depProdSumIso Z.inp Y.outp).inv ≫
                Pi.π (Z.inp.sum Y.outp).typeOf (TypedFinSet.inrPort y')) ≫
                eqToHom hy' ≫ eqToHom hy := by
                rw [depProdSumIso_inv_π_inrPort, Category.assoc]
                exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
        _ = prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
              (depProdSumIso Z.inp Y.outp).inv ≫
                (Pi.π (Z.inp.sum Y.outp).typeOf (WiringDiagram.inHom ψ y) ≫
                  eqToHom ((WiringDiagram.inHom ψ).type_eq_apply y)) ≫ eqToHom hy := by
                rw [pi_eq_of_port_eq h2 ((WiringDiagram.inHom ψ).type_eq_apply y) hy']
                simp [Category.assoc]
        _ = (prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
              (depProdSumIso Z.inp Y.outp).inv ≫ depProdHom (WiringDiagram.inHom ψ)) ≫
              Pi.π Y.inp.typeOf y ≫ eqToHom hy := by
                simp only [Category.assoc, depProdHom_π_assoc]
        _ = prod.lift
              (prod.map (𝟙 (depProdObj Z.inp)) (depProdHom (WiringDiagram.outHom φ)) ≫
                (depProdSumIso Z.inp Y.outp).inv ≫ depProdHom (WiringDiagram.inHom ψ))
              prod.snd ≫
              (prod.fst ≫ Pi.π Y.inp.typeOf y) ≫ eqToHom hy := by
                simp only [← Category.assoc, prod.lift_fst]
  · have hx' : X.outp.typeOf x' = X.inp.typeOf p := by
      have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [h1] at h; exact h
    have hxy : WiringDiagram.inHom (φ ≫ ψ) p = TypedFinSet.inrPort x' := by
      simp [h1]
    rw [pi_eq_of_port_eq hxy ((WiringDiagram.inHom (φ ≫ ψ)).type_eq_apply p) hx']
    rw [pi_eq_of_port_eq h1 ((WiringDiagram.inHom φ).type_eq_apply p) hx']
    rw [depProdSumIso_inv_π_inrPort_assoc, depProdSumIso_inv_π_inrPort_assoc]
    change (prod.snd ≫ Pi.π X.outp.typeOf x') ≫ eqToHom hx' =
      prod.lift _ prod.snd ≫ (prod.snd ≫ Pi.π X.outp.typeOf x') ≫ eqToHom hx'
    rw [← Category.assoc, ← Category.assoc, prod.lift_snd]

end CategoricalTechnicalLemma

end Papers.arxiv_1512_00802
