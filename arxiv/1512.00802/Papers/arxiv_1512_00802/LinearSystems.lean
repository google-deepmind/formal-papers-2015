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

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_1512_00802.WiringDepProd

/-!
# Open Linear Dynamical Systems and Symmetric Monoidal Wiring Functor

Formalizes Section 2.3 and Chapter 4 linear-system material of David I. Spivak,
*The steady states of coupled dynamical systems compose according to matrix arithmetic*
(`arXiv:1512.00802v2`), proved under standard Lean axioms:

1. **Finite-dimensional real port spaces** (`linCarrier`, `linBoxIn`, `linBoxOut`,
   `parInLinearEquiv`, `parOutLinearEquiv`, `closedInLinearEquiv`, `closedOutLinearEquiv`,
   `singleInLinearEquiv`, `singleOutLinearEquiv`): `AddCommGroup`, `Module ℝ`, and
   `FiniteDimensional ℝ` structure on dependent products over `FGModuleCat ℝ`-typed boxes and
   linear equivalences for parallel, closed, and single-port boxes.
2. **Open linear dynamical systems** (`LinearSystem`, `LinearSystem.ofSingle`,
   `LinearSystem.blockMatrix`): tuples `(S, inMap, midMap, outMap)` inhabiting a
   `FGModuleCat ℝ`-box `X`, together with the `(n + ℓ) × (n + k)` block-matrix representation
   with respect to chosen bases.
3. **Derivatives of wiring diagrams** (`wireDerivIn`, `wireDerivMid`, `wireDerivOut`,
   `vinp_lin_eq_add`, `wireDerivIn_comp`, `wireDerivMid_comp`, `wireDerivOut_comp`):
   the three linear maps `(Φ^in, Φ^mid, Φ^out)` induced by `φ : X ⟶ Y`, the linearity
   decomposition of `vinp`, 0-1 matrix characterization in port-adapted bases, and the chain-rule
   composition identities (Lemma 4.16).
4. **Unit, parallel composition, and wiring** (`LinearSystem.unit`, `LinearSystem.par`,
   `LinearSystem.wire`, `wire_id`, `wire_comp`, `wire_par`): direct-sum parallel composition,
   wiring application, and strict functoriality and parallel compatibility.
5. **Isomorphisms and symmetric monoidal functor** (`LinearSystem.Iso`, `LSQuot`, `LSFunctor`,
   `instLaxMonoidalLSFunctor`, `instLaxBraidedLSFunctor`): linear state-space isomorphisms,
   coherence isomorphisms, quotient by isomorphism, and the lax symmetric monoidal functor
   `LS : Box (FGModuleCat ℝ) ⥤ Type`.

## Main declarations

- `Papers.arxiv_1512_00802.linCarrier`, `Papers.arxiv_1512_00802.linBoxIn`,
  `Papers.arxiv_1512_00802.linBoxOut`
- `Papers.arxiv_1512_00802.LinearSystem`, `Papers.arxiv_1512_00802.LinearSystem.ofSingle`,
  `Papers.arxiv_1512_00802.LinearSystem.blockMatrix`
- `Papers.arxiv_1512_00802.wireDerivIn`, `Papers.arxiv_1512_00802.wireDerivMid`,
  `Papers.arxiv_1512_00802.wireDerivOut`
- `Papers.arxiv_1512_00802.wireDerivIn_comp`, `Papers.arxiv_1512_00802.wireDerivMid_comp`,
  `Papers.arxiv_1512_00802.wireDerivOut_comp`
- `Papers.arxiv_1512_00802.LinearSystem.par`, `Papers.arxiv_1512_00802.LinearSystem.wire`
- `Papers.arxiv_1512_00802.LinearSystem.wire_id`,
  `Papers.arxiv_1512_00802.LinearSystem.wire_comp`,
  `Papers.arxiv_1512_00802.LinearSystem.wire_par`
- `Papers.arxiv_1512_00802.LinearSystem.Iso`, `Papers.arxiv_1512_00802.LSQuot`
- `Papers.arxiv_1512_00802.LSFunctor`, `Papers.arxiv_1512_00802.instLaxMonoidalLSFunctor`,
  `Papers.arxiv_1512_00802.instLaxBraidedLSFunctor`

## Source correspondence

- Definition 2.15, Definition 4.3 (`DS--Invariant.tex:718-735`, `1716-1731`):
  `LinearSystem`, `LinearSystem.ofSingle`, `LinearSystem.blockMatrix`.
- Definition 4.8 (`DS--Invariant.tex:1781-1790`): `LinearSystem.unit`,
  `LinearSystem.par`.
- Definition 4.15 (`DS--Invariant.tex:1897-1909`): `wireDerivIn`, `wireDerivMid`,
  `wireDerivOut`, `vinp_lin_eq_add`, `wireDerivIn_toMatrix_mem_zero_one`,
  `wireDerivMid_toMatrix_mem_zero_one`, `wireDerivOut_toMatrix_mem_zero_one`.
- Lemma 4.16 (`DS--Invariant.tex:1911-1923`): `wireDerivIn_comp`,
  `wireDerivMid_comp`, `wireDerivOut_comp`.
- Definition 4.17 (`DS--Invariant.tex:1925-1934`): `LinearSystem.wire`.
- Theorem 4.18 (`DS--Invariant.tex:1936-1944`): `LinearSystem.wire_id`,
  `LinearSystem.wire_comp`, `LinearSystem.wire_par`, `LSFunctor`,
  `instLaxMonoidalLSFunctor`, `instLaxBraidedLSFunctor`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1512_00802

open CategoryTheory CategoryTheory.MonoidalCategory

universe w

/-! ### 1. Finite-Dimensional Real Vector Space Structure on `Lin`-Boxes -/

/-- Underlying real vector space of an object in `FGModuleCat ℝ` (`Lin`). -/
abbrev linCarrier (V : FGModuleCat.{w} ℝ) : Type w := V

/-- Dependent-product input space `v_in(X)` of a `Lin`-box `X`. -/
abbrev linBoxIn (X : Box (FGModuleCat.{w} ℝ)) : Type w :=
  (X.map linCarrier).inVal

/-- Dependent-product output space `v_out(X)` of a `Lin`-box `X`. -/
abbrev linBoxOut (X : Box (FGModuleCat.{w} ℝ)) : Type w :=
  (X.map linCarrier).outVal

/-- Additive group structure on each port space of `P.map linCarrier`. -/
instance instAddCommGroupLinPort (P : TypedFinSet (FGModuleCat.{w} ℝ))
    (p : (P.map linCarrier).ports) : AddCommGroup ((P.map linCarrier).typeOf p) :=
  inferInstanceAs (AddCommGroup (P.typeOf ((TypedFinSet.mapPortEquiv linCarrier P).symm p)))

/-- Real vector space structure on each port space of `P.map linCarrier`. -/
instance instModuleLinPort (P : TypedFinSet (FGModuleCat.{w} ℝ))
    (p : (P.map linCarrier).ports) : Module ℝ ((P.map linCarrier).typeOf p) :=
  inferInstanceAs (Module ℝ (P.typeOf ((TypedFinSet.mapPortEquiv linCarrier P).symm p)))

/-- Finite-dimensionality on each port space of `P.map linCarrier`. -/
instance instFiniteDimensionalLinPort (P : TypedFinSet (FGModuleCat.{w} ℝ))
    (p : (P.map linCarrier).ports) : FiniteDimensional ℝ ((P.map linCarrier).typeOf p) :=
  inferInstanceAs (Module.Finite ℝ (P.typeOf ((TypedFinSet.mapPortEquiv linCarrier P).symm p)))

/-- Finite-dimensionality of `TypeProd (P.map linCarrier)`. -/
instance instFiniteDimensionalTypeProdLin (P : TypedFinSet (FGModuleCat.{w} ℝ)) :
    FiniteDimensional ℝ (TypeProd (P.map linCarrier)) :=
  Module.Finite.pi

/-- The input space `linBoxIn X` packaged as an object of `FGModuleCat ℝ`. -/
noncomputable abbrev linBoxInObj (X : Box (FGModuleCat.{w} ℝ)) : FGModuleCat.{w} ℝ :=
  FGModuleCat.of ℝ (linBoxIn X)

/-- The output space `linBoxOut X` packaged as an object of `FGModuleCat ℝ`. -/
noncomputable abbrev linBoxOutObj (X : Box (FGModuleCat.{w} ℝ)) : FGModuleCat.{w} ℝ :=
  FGModuleCat.of ℝ (linBoxOut X)

/-- Linear equivalence `linBoxIn (X₁ ⊞ X₂) ≃ₗ[ℝ] linBoxIn X₁ × linBoxIn X₂`. -/
def parInLinearEquiv (X₁ X₂ : Box (FGModuleCat.{w} ℝ)) :
    linBoxIn (X₁.par X₂) ≃ₗ[ℝ] linBoxIn X₁ × linBoxIn X₂ where
  toFun x := (fun p ↦ x (TypedFinSet.inlPort p), fun q ↦ x (TypedFinSet.inrPort q))
  invFun p := TypedFinSet.sumCases p.1 p.2
  left_inv _ := funext <| TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence `linBoxOut (X₁ ⊞ X₂) ≃ₗ[ℝ] linBoxOut X₁ × linBoxOut X₂`. -/
def parOutLinearEquiv (X₁ X₂ : Box (FGModuleCat.{w} ℝ)) :
    linBoxOut (X₁.par X₂) ≃ₗ[ℝ] linBoxOut X₁ × linBoxOut X₂ where
  toFun x := (fun p ↦ x (TypedFinSet.inlPort p), fun q ↦ x (TypedFinSet.inrPort q))
  invFun p := TypedFinSet.sumCases p.1 p.2
  left_inv _ := funext <| TypedFinSet.sumCases (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma parInLinearEquiv_apply_fst (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x : linBoxIn (X₁.par X₂)) :
    (parInLinearEquiv X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by rfl

@[simp] lemma parInLinearEquiv_apply_snd (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x : linBoxIn (X₁.par X₂)) :
    (parInLinearEquiv X₁ X₂ x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by rfl

@[simp] lemma parInLinearEquiv_symm_inlPort (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x₁ : linBoxIn X₁) (x₂ : linBoxIn X₂) (p : X₁.inp.ports) :
    (parInLinearEquiv X₁ X₂).symm (x₁, x₂)
      (TypedFinSet.mapPortEquiv linCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inlPort p)) =
      x₁ (TypedFinSet.mapPortEquiv linCarrier X₁.inp p) := by rfl

@[simp] lemma parInLinearEquiv_symm_inrPort (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x₁ : linBoxIn X₁) (x₂ : linBoxIn X₂) (q : X₂.inp.ports) :
    (parInLinearEquiv X₁ X₂).symm (x₁, x₂)
      (TypedFinSet.mapPortEquiv linCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inrPort q)) =
      x₂ (TypedFinSet.mapPortEquiv linCarrier X₂.inp q) := by rfl

@[simp] lemma parOutLinearEquiv_apply_fst (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x : linBoxOut (X₁.par X₂)) :
    (parOutLinearEquiv X₁ X₂ x).1 = fun p ↦ x (TypedFinSet.inlPort p) := by rfl

@[simp] lemma parOutLinearEquiv_apply_snd (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x : linBoxOut (X₁.par X₂)) :
    (parOutLinearEquiv X₁ X₂ x).2 = fun q ↦ x (TypedFinSet.inrPort q) := by rfl

@[simp] lemma parOutLinearEquiv_symm_inlPort (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x₁ : linBoxOut X₁) (x₂ : linBoxOut X₂) (p : X₁.outp.ports) :
    (parOutLinearEquiv X₁ X₂).symm (x₁, x₂)
      (TypedFinSet.mapPortEquiv linCarrier (X₁.outp.sum X₂.outp) (TypedFinSet.inlPort p)) =
      x₁ (TypedFinSet.mapPortEquiv linCarrier X₁.outp p) := by rfl

@[simp] lemma parOutLinearEquiv_symm_inrPort (X₁ X₂ : Box (FGModuleCat.{w} ℝ))
    (x₁ : linBoxOut X₁) (x₂ : linBoxOut X₂) (q : X₂.outp.ports) :
    (parOutLinearEquiv X₁ X₂).symm (x₁, x₂)
      (TypedFinSet.mapPortEquiv linCarrier (X₁.outp.sum X₂.outp) (TypedFinSet.inrPort q)) =
      x₂ (TypedFinSet.mapPortEquiv linCarrier X₂.outp q) := by rfl

/-- Linear equivalence `linBoxIn □ ≃ₗ[ℝ] PUnit` on the closed box. -/
def closedInLinearEquiv : linBoxIn (Box.closed (FGModuleCat.{w} ℝ)) ≃ₗ[ℝ] PUnit.{w + 1} where
  toFun _ := .unit
  invFun _ e := TypedFinSet.emptyElim (C := FGModuleCat.{w} ℝ) e
  left_inv _ := funext fun e ↦ TypedFinSet.emptyElim (C := FGModuleCat.{w} ℝ) e
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence `linBoxOut □ ≃ₗ[ℝ] PUnit` on the closed box. -/
def closedOutLinearEquiv : linBoxOut (Box.closed (FGModuleCat.{w} ℝ)) ≃ₗ[ℝ] PUnit.{w + 1} where
  toFun _ := .unit
  invFun _ e := TypedFinSet.emptyElim (C := FGModuleCat.{w} ℝ) e
  left_inv _ := funext fun e ↦ TypedFinSet.emptyElim (C := FGModuleCat.{w} ℝ) e
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence `linBoxIn (Box.ofSingle A B) ≃ₗ[ℝ] A`. -/
def singleInLinearEquiv (A B : FGModuleCat.{w} ℝ) :
    linBoxIn (Box.ofSingle A B) ≃ₗ[ℝ] A where
  toFun x := x (TypedFinSet.singlePort A)
  invFun a _ := a
  left_inv x := funext fun p ↦ by
    change x p = x (TypedFinSet.singlePort A); rw [TypedFinSet.eq_singlePort A p]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence `linBoxOut (Box.ofSingle A B) ≃ₗ[ℝ] B`. -/
def singleOutLinearEquiv (A B : FGModuleCat.{w} ℝ) :
    linBoxOut (Box.ofSingle A B) ≃ₗ[ℝ] B where
  toFun x := x (TypedFinSet.singlePort B)
  invFun b _ := b
  left_inv x := funext fun p ↦ by
    change x p = x (TypedFinSet.singlePort B); rw [TypedFinSet.eq_singlePort B p]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma singleInLinearEquiv_apply (A B : FGModuleCat.{w} ℝ)
    (x : linBoxIn (Box.ofSingle A B)) :
    singleInLinearEquiv A B x = x (TypedFinSet.singlePort A) := by rfl

@[simp] lemma singleInLinearEquiv_symm_apply (A B : FGModuleCat.{w} ℝ) (a : A)
    (p : ((Box.ofSingle A B).inp.map linCarrier).ports) :
    (singleInLinearEquiv A B).symm a p = a := by rfl

@[simp] lemma singleOutLinearEquiv_apply (A B : FGModuleCat.{w} ℝ)
    (x : linBoxOut (Box.ofSingle A B)) :
    singleOutLinearEquiv A B x = x (TypedFinSet.singlePort B) := by rfl

@[simp] lemma singleOutLinearEquiv_symm_apply (A B : FGModuleCat.{w} ℝ) (b : B)
    (p : ((Box.ofSingle A B).outp.map linCarrier).ports) :
    (singleOutLinearEquiv A B).symm b p = b := by rfl

private def punitProdLinearEquiv (V : Type w) [AddCommGroup V] [Module ℝ V] :
    (PUnit.{w + 1} × V) ≃ₗ[ℝ] V where
  toFun p := p.2
  invFun v := (PUnit.unit, v)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def prodPUnitLinearEquiv (V : Type w) [AddCommGroup V] [Module ℝ V] :
    (V × PUnit.{w + 1}) ≃ₗ[ℝ] V where
  toFun p := p.1
  invFun v := (v, PUnit.unit)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### 2. Open Linear Dynamical Systems and Block Matrices (Definitions 2.15, 4.3) -/

/-- An open linear dynamical system `(S, inMap, midMap, outMap)` inhabiting a `Lin`-box `X`
(Definitions 2.15, 4.3). -/
structure LinearSystem (X : Box (FGModuleCat.{w} ℝ)) where
  /-- The finite-dimensional real state space `S`. -/
  State : FGModuleCat.{w} ℝ
  /-- Input-to-state linear map `M^in : linBoxIn X →ₗ[ℝ] S`. -/
  inMap : linBoxIn X →ₗ[ℝ] State
  /-- State-to-state linear map `M^mid : S →ₗ[ℝ] S`. -/
  midMap : State →ₗ[ℝ] State
  /-- State-to-output linear map `M^out : S →ₗ[ℝ] linBoxOut X`. -/
  outMap : State →ₗ[ℝ] linBoxOut X

namespace LinearSystem

private lemma mk_eq_mk {X : Box (FGModuleCat.{w} ℝ)} {S : FGModuleCat.{w} ℝ}
    {in₁ in₂ : linBoxIn X →ₗ[ℝ] S} {mid₁ mid₂ : S →ₗ[ℝ] S} {out₁ out₂ : S →ₗ[ℝ] linBoxOut X}
    (hIn : in₁ = in₂) (hMid : mid₁ = mid₂) (hOut : out₁ = out₂) :
    LinearSystem.mk S in₁ mid₁ out₁ = LinearSystem.mk S in₂ mid₂ out₂ := by
  subst hIn; subst hMid; subst hOut; rfl

/-- Construct an `(A, B)`-linear dynamical system on `Box.ofSingle A B`
(Definition 2.15). -/
@[expose] def ofSingle {A B : FGModuleCat.{w} ℝ} (S : FGModuleCat.{w} ℝ)
    (inM : A →ₗ[ℝ] S) (midM : S →ₗ[ℝ] S) (outM : S →ₗ[ℝ] B) :
    LinearSystem (Box.ofSingle A B) where
  State := S
  inMap := inM.comp (singleInLinearEquiv A B).toLinearMap
  midMap := midM
  outMap := (singleOutLinearEquiv A B).symm.toLinearMap.comp outM

@[simp] lemma ofSingle_inMap {A B : FGModuleCat.{w} ℝ} (S : FGModuleCat.{w} ℝ)
    (inM : A →ₗ[ℝ] S) (midM : S →ₗ[ℝ] S) (outM : S →ₗ[ℝ] B) :
    (ofSingle S inM midM outM).inMap = inM.comp (singleInLinearEquiv A B).toLinearMap := rfl

@[simp] lemma ofSingle_midMap {A B : FGModuleCat.{w} ℝ} (S : FGModuleCat.{w} ℝ)
    (inM : A →ₗ[ℝ] S) (midM : S →ₗ[ℝ] S) (outM : S →ₗ[ℝ] B) :
    (ofSingle S inM midM outM).midMap = midM := rfl

@[simp] lemma ofSingle_outMap {A B : FGModuleCat.{w} ℝ} (S : FGModuleCat.{w} ℝ)
    (inM : A →ₗ[ℝ] S) (midM : S →ₗ[ℝ] S) (outM : S →ₗ[ℝ] B) :
    (ofSingle S inM midM outM).outMap = (singleOutLinearEquiv A B).symm.toLinearMap.comp outM := rfl

section BlockMatrix

variable {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X)
variable {ιIn ιOut ιS : Type*} [Fintype ιIn] [DecidableEq ιIn] [Finite ιOut]
variable [Fintype ιS] [DecidableEq ιS]
variable (bIn : Module.Basis ιIn ℝ (linBoxIn X))
variable (bOut : Module.Basis ιOut ℝ (linBoxOut X))
variable (bS : Module.Basis ιS ℝ M.State)

/-- The `(n + ℓ) × (n + k)` block-matrix representation `[[M^mid, M^in], [M^out, 0]]` of `M`
with respect to chosen bases `bIn`, `bOut`, and `bS` (Definition 2.15). -/
noncomputable def blockMatrix : Matrix (ιS ⊕ ιOut) (ιS ⊕ ιIn) ℝ :=
  Matrix.fromBlocks
    (LinearMap.toMatrix bS bS M.midMap)
    (LinearMap.toMatrix bIn bS M.inMap)
    (LinearMap.toMatrix bS bOut M.outMap)
    0

@[simp] lemma blockMatrix_toBlocks₁₁ :
    (M.blockMatrix bIn bOut bS).toBlocks₁₁ = LinearMap.toMatrix bS bS M.midMap :=
  Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

@[simp] lemma blockMatrix_toBlocks₁₂ :
    (M.blockMatrix bIn bOut bS).toBlocks₁₂ = LinearMap.toMatrix bIn bS M.inMap :=
  Matrix.toBlocks_fromBlocks₁₂ _ _ _ _

@[simp] lemma blockMatrix_toBlocks₂₁ :
    (M.blockMatrix bIn bOut bS).toBlocks₂₁ = LinearMap.toMatrix bS bOut M.outMap :=
  Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

@[simp] lemma blockMatrix_toBlocks₂₂ : (M.blockMatrix bIn bOut bS).toBlocks₂₂ = 0 :=
  Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

@[simp] lemma blockMatrix_inl_inl (i j : ιS) :
    M.blockMatrix bIn bOut bS (Sum.inl i) (Sum.inl j) =
      LinearMap.toMatrix bS bS M.midMap i j := by rfl

@[simp] lemma blockMatrix_inl_inr (i : ιS) (j : ιIn) :
    M.blockMatrix bIn bOut bS (Sum.inl i) (Sum.inr j) =
      LinearMap.toMatrix bIn bS M.inMap i j := by rfl

@[simp] lemma blockMatrix_inr_inl (i : ιOut) (j : ιS) :
    M.blockMatrix bIn bOut bS (Sum.inr i) (Sum.inl j) =
      LinearMap.toMatrix bS bOut M.outMap i j := by rfl

@[simp] lemma blockMatrix_inr_inr (i : ιOut) (j : ιIn) :
    M.blockMatrix bIn bOut bS (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Multiplication by `M.blockMatrix` maps `(s, a)` in coordinates to
`(M.midMap s + M.inMap a, M.outMap s)`. -/
theorem blockMatrix_mulVec (s : M.State) (a : linBoxIn X) :
    Matrix.mulVec (M.blockMatrix bIn bOut bS) (Sum.elim (bS.repr s) (bIn.repr a)) =
      Sum.elim (bS.repr (M.midMap s + M.inMap a)) (bOut.repr (M.outMap s)) := by
  rw [blockMatrix, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i =>
    simp only [Sum.elim_inl, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr,
      LinearMap.toMatrix_mulVec_repr, map_add, Finsupp.add_apply]
  | inr i =>
    simp only [Sum.elim_inr, Sum.elim_comp_inl, LinearMap.toMatrix_mulVec_repr,
      Matrix.zero_mulVec, add_zero]

end BlockMatrix

end LinearSystem

/-! ### 3. Derivative of a Wiring Diagram (Definition 4.15) -/

section WiringDerivative

private lemma cast_zero_lin {U V : FGModuleCat.{w} ℝ} (h : U = V) :
    cast (congrArg linCarrier h) (0 : U) = (0 : V) := by subst h; rfl

private lemma cast_add_lin {U V : FGModuleCat.{w} ℝ} (h : U = V) (x y : U) :
    cast (congrArg linCarrier h) (x + y) =
      cast (congrArg linCarrier h) x + cast (congrArg linCarrier h) y := by subst h; rfl

private lemma cast_smul_lin {U V : FGModuleCat.{w} ℝ} (h : U = V) (r : ℝ) (x : U) :
    cast (congrArg linCarrier h) (r • x) = r • cast (congrArg linCarrier h) x := by subst h; rfl

private lemma linSumPort_cases {C : Type*} {P Q : TypedFinSet C} (x : (P.sum Q).ports) :
    (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q) :=
  TypedFinSet.sumCases
    (motive := fun x ↦ (∃ p, x = TypedFinSet.inlPort p) ∨ (∃ q, x = TypedFinSet.inrPort q))
    (fun p ↦ Or.inl ⟨p, rfl⟩) (fun q ↦ Or.inr ⟨q, rfl⟩) x

private lemma vinp_lin_apply_inlPort {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (y : linBoxIn Y) (x : linBoxOut X) (p : X.inp.ports) {q : Y.inp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inlPort q)
    (ht : Y.inp.typeOf q = X.inp.typeOf p) :
    vinp (WiringDiagram.map linCarrier φ) (y, x)
      (TypedFinSet.mapPortEquiv linCarrier X.inp p) =
      cast (congrArg linCarrier ht) (y (TypedFinSet.mapPortEquiv linCarrier Y.inp q)) :=
  vinp_apply_inlPort (WiringDiagram.map linCarrier φ) y x
    (TypedFinSet.mapPortEquiv linCarrier X.inp p)
    (q := TypedFinSet.mapPortEquiv linCarrier Y.inp q) (by simp [hq]) (congrArg linCarrier ht)

private lemma vinp_lin_apply_inrPort {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (y : linBoxIn Y) (x : linBoxOut X) (p : X.inp.ports) {q : X.outp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inrPort q)
    (ht : X.outp.typeOf q = X.inp.typeOf p) :
    vinp (WiringDiagram.map linCarrier φ) (y, x)
      (TypedFinSet.mapPortEquiv linCarrier X.inp p) =
      cast (congrArg linCarrier ht) (x (TypedFinSet.mapPortEquiv linCarrier X.outp q)) :=
  vinp_apply_inrPort (WiringDiagram.map linCarrier φ) y x
    (TypedFinSet.mapPortEquiv linCarrier X.inp p)
    (q := TypedFinSet.mapPortEquiv linCarrier X.outp q) (by simp [hq]) (congrArg linCarrier ht)

private lemma voutp_lin_apply_port {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (x : linBoxOut X) (q : Y.outp.ports) :
    voutp (WiringDiagram.map linCarrier φ) x (TypedFinSet.mapPortEquiv linCarrier Y.outp q) =
      cast (congrArg linCarrier ((WiringDiagram.outHom φ).type_eq_apply q))
        (x (TypedFinSet.mapPortEquiv linCarrier X.outp (WiringDiagram.outHom φ q))) :=
  voutp_apply_of_eq (WiringDiagram.map linCarrier φ) x
    (TypedFinSet.mapPortEquiv linCarrier Y.outp q)
    (q := TypedFinSet.mapPortEquiv linCarrier X.outp (WiringDiagram.outHom φ q)) (by simp)
    (congrArg linCarrier ((WiringDiagram.outHom φ).type_eq_apply q))

/-- Joint linearity of `vinp (φ.map linCarrier) : linBoxIn Y × linBoxOut X →ₗ[ℝ] linBoxIn X`. -/
def vinpLinearMap {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) :
    linBoxIn Y × linBoxOut X →ₗ[ℝ] linBoxIn X where
  toFun pair := vinp (WiringDiagram.map linCarrier φ) pair
  map_add' := fun ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ ↦ by
    funext p
    obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.inp).surjective p
    rcases linSumPort_cases (WiringDiagram.inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y.inp.typeOf q = X.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
      rw [Prod.mk_add_mk, Pi.add_apply, vinp_lin_apply_inlPort φ (y₁ + y₂) (x₁ + x₂) p hq ht,
        vinp_lin_apply_inlPort φ y₁ x₁ p hq ht, vinp_lin_apply_inlPort φ y₂ x₂ p hq ht]
      exact cast_add_lin ht _ _
    · have ht : X.outp.typeOf q = X.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
      rw [Prod.mk_add_mk, Pi.add_apply, vinp_lin_apply_inrPort φ (y₁ + y₂) (x₁ + x₂) p hq ht,
        vinp_lin_apply_inrPort φ y₁ x₁ p hq ht, vinp_lin_apply_inrPort φ y₂ x₂ p hq ht]
      exact cast_add_lin ht _ _
  map_smul' := fun r ⟨y, x⟩ ↦ by
    funext p
    obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.inp).surjective p
    simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_mk]
    rcases linSumPort_cases (WiringDiagram.inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y.inp.typeOf q = X.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
      rw [vinp_lin_apply_inlPort φ (r • y) (r • x) p hq ht, vinp_lin_apply_inlPort φ y x p hq ht]
      exact cast_smul_lin ht r _
    · have ht : X.outp.typeOf q = X.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
      rw [vinp_lin_apply_inrPort φ (r • y) (r • x) p hq ht, vinp_lin_apply_inrPort φ y x p hq ht]
      exact cast_smul_lin ht r _

/-- Input derivative `Φ^in = ∂_{Y^in} v_in(φ) : linBoxIn Y →ₗ[ℝ] linBoxIn X`
(Definition 4.15, Eq. (20)). -/
def wireDerivIn {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) : linBoxIn Y →ₗ[ℝ] linBoxIn X :=
  (vinpLinearMap φ).comp (LinearMap.inl ℝ (linBoxIn Y) (linBoxOut X))

/-- Feedback derivative `Φ^mid = ∂_{X^out} v_in(φ) : linBoxOut X →ₗ[ℝ] linBoxIn X`
(Definition 4.15, Eq. (20)). -/
def wireDerivMid {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) : linBoxOut X →ₗ[ℝ] linBoxIn X :=
  (vinpLinearMap φ).comp (LinearMap.inr ℝ (linBoxIn Y) (linBoxOut X))

/-- Output derivative `Φ^out = ∂_{X^out} v_out(φ) : linBoxOut X →ₗ[ℝ] linBoxOut Y`
(Definition 4.15, Eq. (20)). -/
def wireDerivOut {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) : linBoxOut X →ₗ[ℝ] linBoxOut Y where
  toFun x := voutp (WiringDiagram.map linCarrier φ) x
  map_add' x₁ x₂ := by
    funext q
    obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier Y.outp).surjective q
    rw [Pi.add_apply, voutp_lin_apply_port φ (x₁ + x₂) q, voutp_lin_apply_port φ x₁ q,
      voutp_lin_apply_port φ x₂ q]
    exact cast_add_lin ((WiringDiagram.outHom φ).type_eq_apply q) _ _
  map_smul' r x := by
    funext q
    obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier Y.outp).surjective q
    simp only [RingHom.id_apply, Pi.smul_apply]
    rw [voutp_lin_apply_port φ (r • x) q, voutp_lin_apply_port φ x q]
    exact cast_smul_lin ((WiringDiagram.outHom φ).type_eq_apply q) r _

@[simp] lemma vinpLinearMap_apply {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (pair : linBoxIn Y × linBoxOut X) :
    vinpLinearMap φ pair = vinp (WiringDiagram.map linCarrier φ) pair := by rfl

@[simp] lemma wireDerivIn_apply {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (y : linBoxIn Y) :
    wireDerivIn φ y = vinp (WiringDiagram.map linCarrier φ) (y, 0) := by rfl

@[simp] lemma wireDerivMid_apply {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (x : linBoxOut X) :
    wireDerivMid φ x = vinp (WiringDiagram.map linCarrier φ) (0, x) := by rfl

@[simp] lemma wireDerivOut_apply {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (x : linBoxOut X) :
    wireDerivOut φ x = voutp (WiringDiagram.map linCarrier φ) x := by rfl

/-- Linearity decomposition
`vinp (φ.map linCarrier) (y, x) = wireDerivIn φ y + wireDerivMid φ x`. -/
theorem vinp_lin_eq_add {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (y : linBoxIn Y) (x : linBoxOut X) :
    vinp (WiringDiagram.map linCarrier φ) (y, x) = wireDerivIn φ y + wireDerivMid φ x := by
  have h : (y, x) = (y, (0 : linBoxOut X)) + ((0 : linBoxIn Y), x) := by ext <;> simp
  calc
    vinp (WiringDiagram.map linCarrier φ) (y, x)
        = vinpLinearMap φ ((y, 0) + (0, x)) := by rw [vinpLinearMap_apply, ← h]
    _ = wireDerivIn φ y + wireDerivMid φ x := map_add (vinpLinearMap φ) (y, 0) (0, x)

/-- Identification `voutp (φ.map linCarrier) x = wireDerivOut φ x`. -/
theorem voutp_lin_eq {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (x : linBoxOut X) :
    voutp (WiringDiagram.map linCarrier φ) x = wireDerivOut φ x := by rfl

lemma wireDerivIn_apply_inlPort {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (y : linBoxIn Y) (p : X.inp.ports) {q : Y.inp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inlPort q)
    (ht : Y.inp.typeOf q = X.inp.typeOf p) :
    wireDerivIn φ y (TypedFinSet.mapPortEquiv linCarrier X.inp p) =
      cast (congrArg linCarrier ht) (y (TypedFinSet.mapPortEquiv linCarrier Y.inp q)) :=
  vinp_lin_apply_inlPort φ y 0 p hq ht

lemma wireDerivIn_apply_inrPort {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (y : linBoxIn Y) (p : X.inp.ports) {q : X.outp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inrPort q) :
    wireDerivIn φ y (TypedFinSet.mapPortEquiv linCarrier X.inp p) = 0 := by
  have ht : X.outp.typeOf q = X.inp.typeOf p := by
    have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
  rw [wireDerivIn_apply, vinp_lin_apply_inrPort φ y 0 p hq ht]
  exact cast_zero_lin ht

lemma wireDerivMid_apply_inlPort {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (x : linBoxOut X) (p : X.inp.ports) {q : Y.inp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inlPort q) :
    wireDerivMid φ x (TypedFinSet.mapPortEquiv linCarrier X.inp p) = 0 := by
  have ht : Y.inp.typeOf q = X.inp.typeOf p := by
    have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
  rw [wireDerivMid_apply, vinp_lin_apply_inlPort φ 0 x p hq ht]
  exact cast_zero_lin ht

lemma wireDerivMid_apply_inrPort {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (x : linBoxOut X) (p : X.inp.ports) {q : X.outp.ports}
    (hq : WiringDiagram.inHom φ p = TypedFinSet.inrPort q)
    (ht : X.outp.typeOf q = X.inp.typeOf p) :
    wireDerivMid φ x (TypedFinSet.mapPortEquiv linCarrier X.inp p) =
      cast (congrArg linCarrier ht) (x (TypedFinSet.mapPortEquiv linCarrier X.outp q)) :=
  vinp_lin_apply_inrPort φ 0 x p hq ht

lemma wireDerivOut_apply_port {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (x : linBoxOut X) (q : Y.outp.ports) :
    wireDerivOut φ x (TypedFinSet.mapPortEquiv linCarrier Y.outp q) =
      cast (congrArg linCarrier ((WiringDiagram.outHom φ).type_eq_apply q))
        (x (TypedFinSet.mapPortEquiv linCarrier X.outp (WiringDiagram.outHom φ q))) :=
  voutp_lin_apply_port φ x q

/-- Port-adapted finite basis on `TypeProd (P.map linCarrier)` built from `Module.finBasis`. -/
noncomputable def linPortBasis (P : TypedFinSet (FGModuleCat.{w} ℝ)) :
    Module.Basis (Σ p : (P.map linCarrier).ports,
      Fin (Module.finrank ℝ ((P.map linCarrier).typeOf p))) ℝ (TypeProd (P.map linCarrier)) :=
  Pi.basis fun p ↦ Module.finBasis ℝ ((P.map linCarrier).typeOf p)

private lemma finBasis_repr_cast_single_mem_zero_one
    {P Q : TypedFinSet (FGModuleCat.{w} ℝ)} [DecidableEq (Q.map linCarrier).ports]
    {p : P.ports} {q : Q.ports} (ht : Q.typeOf q = P.typeOf p)
    (i : Fin (Module.finrank ℝ ((P.map linCarrier).typeOf
      (TypedFinSet.mapPortEquiv linCarrier P p))))
    (j : Σ r : (Q.map linCarrier).ports, Fin (Module.finrank ℝ ((Q.map linCarrier).typeOf r))) :
    (Module.finBasis ℝ ((P.map linCarrier).typeOf (TypedFinSet.mapPortEquiv linCarrier P p))).repr
      (cast (congrArg linCarrier ht)
        (Pi.single (M := fun r : (Q.map linCarrier).ports ↦ (Q.map linCarrier).typeOf r)
          j.1 (Module.finBasis ℝ ((Q.map linCarrier).typeOf j.1) j.2)
          (TypedFinSet.mapPortEquiv linCarrier Q q))) i ∈ ({0, 1} : Set ℝ) := by
  by_cases hqj : TypedFinSet.mapPortEquiv linCarrier Q q = j.1
  · cases j with
    | mk r k =>
      dsimp only at hqj; subst hqj; rw [Pi.single_eq_same]
      have hcast : ∀ {U V : FGModuleCat.{w} ℝ} (h : U = V) (a : Fin (Module.finrank ℝ U))
          (b : Fin (Module.finrank ℝ V)),
          (Module.finBasis ℝ V).repr (cast (congrArg linCarrier h) (Module.finBasis ℝ U a)) b ∈
            ({0, 1} : Set ℝ) := by
        intro U V h a b; subst h
        simp only [cast_eq, Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      exact hcast ht k i
  · rw [Pi.single_eq_of_ne hqj]
    have hcast0 : ∀ {U V : FGModuleCat.{w} ℝ} (h : U = V) (b : Fin (Module.finrank ℝ V)),
        (Module.finBasis ℝ V).repr (cast (congrArg linCarrier h) (0 : U)) b ∈
          ({0, 1} : Set ℝ) := by
      intro U V h b; subst h
      simp only [cast_eq, map_zero, Finsupp.zero_apply]
      exact Or.inl rfl
    exact hcast0 ht i

/-- In port-adapted bases, every matrix entry of `wireDerivIn φ` is `0` or `1`
(`DS--Invariant.tex:1907`). -/
theorem wireDerivIn_toMatrix_mem_zero_one {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    [DecidableEq (Y.inp.map linCarrier).ports]
    (i : Σ p : (X.inp.map linCarrier).ports,
      Fin (Module.finrank ℝ ((X.inp.map linCarrier).typeOf p)))
    (j : Σ q : (Y.inp.map linCarrier).ports,
      Fin (Module.finrank ℝ ((Y.inp.map linCarrier).typeOf q))) :
    LinearMap.toMatrix (linPortBasis Y.inp) (linPortBasis X.inp) (wireDerivIn φ) i j ∈
      ({0, 1} : Set ℝ) := by
  rcases i with ⟨p, k⟩
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.inp).surjective p
  rw [LinearMap.toMatrix_apply, linPortBasis, Pi.basis_repr, linPortBasis, Pi.basis_apply]
  rcases linSumPort_cases (WiringDiagram.inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
  · have ht : Y.inp.typeOf q = X.inp.typeOf p := by
      have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
    rw [wireDerivIn_apply_inlPort φ _ p hq ht]
    exact finBasis_repr_cast_single_mem_zero_one ht k j
  · rw [wireDerivIn_apply_inrPort φ _ p hq, map_zero, Finsupp.zero_apply]; exact Or.inl rfl

/-- In port-adapted bases, every matrix entry of `wireDerivMid φ` is `0` or `1`
(`DS--Invariant.tex:1907`). -/
theorem wireDerivMid_toMatrix_mem_zero_one {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    [DecidableEq (X.outp.map linCarrier).ports]
    (i : Σ p : (X.inp.map linCarrier).ports,
      Fin (Module.finrank ℝ ((X.inp.map linCarrier).typeOf p)))
    (j : Σ q : (X.outp.map linCarrier).ports,
      Fin (Module.finrank ℝ ((X.outp.map linCarrier).typeOf q))) :
    LinearMap.toMatrix (linPortBasis X.outp) (linPortBasis X.inp) (wireDerivMid φ) i j ∈
      ({0, 1} : Set ℝ) := by
  rcases i with ⟨p, k⟩
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.inp).surjective p
  rw [LinearMap.toMatrix_apply, linPortBasis, Pi.basis_repr, linPortBasis, Pi.basis_apply]
  rcases linSumPort_cases (WiringDiagram.inHom φ p) with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [wireDerivMid_apply_inlPort φ _ p hq, map_zero, Finsupp.zero_apply]; exact Or.inl rfl
  · have ht : X.outp.typeOf q = X.inp.typeOf p := by
      have h := (WiringDiagram.inHom φ).type_eq_apply p; rw [hq] at h; exact h
    rw [wireDerivMid_apply_inrPort φ _ p hq ht]
    exact finBasis_repr_cast_single_mem_zero_one ht k j

/-- In port-adapted bases, every matrix entry of `wireDerivOut φ` is `0` or `1`
(`DS--Invariant.tex:1907`). -/
theorem wireDerivOut_toMatrix_mem_zero_one {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    [DecidableEq (X.outp.map linCarrier).ports]
    (i : Σ p : (Y.outp.map linCarrier).ports,
      Fin (Module.finrank ℝ ((Y.outp.map linCarrier).typeOf p)))
    (j : Σ q : (X.outp.map linCarrier).ports,
      Fin (Module.finrank ℝ ((X.outp.map linCarrier).typeOf q))) :
    LinearMap.toMatrix (linPortBasis X.outp) (linPortBasis Y.outp) (wireDerivOut φ) i j ∈
      ({0, 1} : Set ℝ) := by
  rcases i with ⟨p, k⟩
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier Y.outp).surjective p
  rw [LinearMap.toMatrix_apply, linPortBasis, Pi.basis_repr, linPortBasis, Pi.basis_apply,
    wireDerivOut_apply_port φ _ p]
  exact finBasis_repr_cast_single_mem_zero_one ((WiringDiagram.outHom φ).type_eq_apply p) k j

@[simp]
theorem wireDerivIn_id (X : Box (FGModuleCat.{w} ℝ)) : wireDerivIn (𝟙 X) = LinearMap.id := by
  ext y p
  have hmap : WiringDiagram.map linCarrier (𝟙 X) = 𝟙 (X.map linCarrier) :=
    (Box.mapFunctor linCarrier).map_id X
  simp [hmap]

@[simp]
theorem wireDerivMid_id (X : Box (FGModuleCat.{w} ℝ)) : wireDerivMid (𝟙 X) = 0 := by
  ext x p
  have hmap : WiringDiagram.map linCarrier (𝟙 X) = 𝟙 (X.map linCarrier) :=
    (Box.mapFunctor linCarrier).map_id X
  simp [hmap]

@[simp]
theorem wireDerivOut_id (X : Box (FGModuleCat.{w} ℝ)) : wireDerivOut (𝟙 X) = LinearMap.id := by
  ext x p
  have hmap : WiringDiagram.map linCarrier (𝟙 X) = 𝟙 (X.map linCarrier) :=
    (Box.mapFunctor linCarrier).map_id X
  simp [hmap]

/-- Chain rule for wiring diagram derivatives (Lemma 4.16),
input component: `Φ^in(φ ≫ ψ) = Φ^in(φ) ∘ Φ^in(ψ)`. -/
@[simp]
theorem wireDerivIn_comp {X Y Z : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    wireDerivIn (φ ≫ ψ) = (wireDerivIn φ).comp (wireDerivIn ψ) := by
  ext z p
  have hmap : WiringDiagram.map linCarrier (φ ≫ ψ) =
      WiringDiagram.map linCarrier φ ≫ WiringDiagram.map linCarrier ψ :=
    (Box.mapFunctor linCarrier).map_comp φ ψ
  have hv0 : voutp (WiringDiagram.map linCarrier φ) 0 = 0 := map_zero (wireDerivOut φ)
  simp only [wireDerivIn_apply, LinearMap.comp_apply, hmap, vinp_comp, hv0]

/-- Chain rule for wiring diagram derivatives (Lemma 4.16),
feedback component: `Φ^mid(φ ≫ ψ) = Φ^mid(φ) + Φ^in(φ) ∘ Φ^mid(ψ) ∘ Φ^out(φ)`. -/
theorem wireDerivMid_comp {X Y Z : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    wireDerivMid (φ ≫ ψ) =
      wireDerivMid φ + (wireDerivIn φ).comp ((wireDerivMid ψ).comp (wireDerivOut φ)) := by
  apply LinearMap.ext; intro x
  have hmap : WiringDiagram.map linCarrier (φ ≫ ψ) =
      WiringDiagram.map linCarrier φ ≫ WiringDiagram.map linCarrier ψ :=
    (Box.mapFunctor linCarrier).map_comp φ ψ
  rw [wireDerivMid_apply, hmap, vinp_comp, vinp_lin_eq_add, add_comm]
  rfl

/-- Chain rule for wiring diagram derivatives (Lemma 4.16),
output component: `Φ^out(φ ≫ ψ) = Φ^out(ψ) ∘ Φ^out(φ)`. -/
@[simp]
theorem wireDerivOut_comp {X Y Z : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    wireDerivOut (φ ≫ ψ) = (wireDerivOut ψ).comp (wireDerivOut φ) := by
  ext x p
  have hmap : WiringDiagram.map linCarrier (φ ≫ ψ) =
      WiringDiagram.map linCarrier φ ≫ WiringDiagram.map linCarrier ψ :=
    (Box.mapFunctor linCarrier).map_comp φ ψ
  simp only [wireDerivOut_apply, LinearMap.comp_apply, hmap, voutp_comp]

private lemma wireDerivOut_apply_of_eq {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (x : linBoxOut X) (q : Y.outp.ports) {p : X.outp.ports}
    (hp : WiringDiagram.outHom φ q = p) (ht : X.outp.typeOf p = Y.outp.typeOf q) :
    wireDerivOut φ x (TypedFinSet.mapPortEquiv linCarrier Y.outp q) =
      cast (congrArg linCarrier ht) (x (TypedFinSet.mapPortEquiv linCarrier X.outp p)) :=
  voutp_apply_of_eq (WiringDiagram.map linCarrier φ) x
    (TypedFinSet.mapPortEquiv linCarrier Y.outp q)
    (q := TypedFinSet.mapPortEquiv linCarrier X.outp p) (by simp [hp]) (congrArg linCarrier ht)

/-- Parallel compatibility of `wireDerivIn`. -/
theorem wireDerivIn_par_apply {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (y₁ : linBoxIn Y₁) (y₂ : linBoxIn Y₂) :
    parInLinearEquiv X₁ X₂
      (wireDerivIn (WiringDiagram.par φ₁ φ₂) ((parInLinearEquiv Y₁ Y₂).symm (y₁, y₂))) =
      (wireDerivIn φ₁ y₁, wireDerivIn φ₂ y₂) := by
  ext p
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X₁.inp).surjective p
    change wireDerivIn (WiringDiagram.par φ₁ φ₂) ((parInLinearEquiv Y₁ Y₂).symm (y₁, y₂))
      (TypedFinSet.mapPortEquiv linCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inlPort p)) =
      wireDerivIn φ₁ y₁ (TypedFinSet.mapPortEquiv linCarrier X₁.inp p)
    rcases linSumPort_cases (WiringDiagram.inHom φ₁ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y₁.inp.typeOf q = X₁.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ₁).type_eq_apply p; rw [hq] at h; exact h
      rw [wireDerivIn_apply_inlPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inlPort p)
        (q := TypedFinSet.inlPort q) (by simp [hq]) ht,
        parInLinearEquiv_symm_inlPort, wireDerivIn_apply_inlPort φ₁ y₁ p hq ht]
      rfl
    · rw [wireDerivIn_apply_inrPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inlPort p)
        (q := TypedFinSet.inlPort q) (by simp [hq]), wireDerivIn_apply_inrPort φ₁ y₁ p hq]
      rfl
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X₂.inp).surjective p
    change wireDerivIn (WiringDiagram.par φ₁ φ₂) ((parInLinearEquiv Y₁ Y₂).symm (y₁, y₂))
      (TypedFinSet.mapPortEquiv linCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inrPort p)) =
      wireDerivIn φ₂ y₂ (TypedFinSet.mapPortEquiv linCarrier X₂.inp p)
    rcases linSumPort_cases (WiringDiagram.inHom φ₂ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · have ht : Y₂.inp.typeOf q = X₂.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ₂).type_eq_apply p; rw [hq] at h; exact h
      rw [wireDerivIn_apply_inlPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inrPort p)
        (q := TypedFinSet.inrPort q) (by simp [hq]) ht,
        parInLinearEquiv_symm_inrPort, wireDerivIn_apply_inlPort φ₂ y₂ p hq ht]
      rfl
    · rw [wireDerivIn_apply_inrPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inrPort p)
        (q := TypedFinSet.inrPort q) (by simp [hq]), wireDerivIn_apply_inrPort φ₂ y₂ p hq]
      rfl

/-- Parallel compatibility of `wireDerivMid`. -/
theorem wireDerivMid_par_apply {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (x₁ : linBoxOut X₁) (x₂ : linBoxOut X₂) :
    parInLinearEquiv X₁ X₂
      (wireDerivMid (WiringDiagram.par φ₁ φ₂) ((parOutLinearEquiv X₁ X₂).symm (x₁, x₂))) =
      (wireDerivMid φ₁ x₁, wireDerivMid φ₂ x₂) := by
  ext p
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X₁.inp).surjective p
    change wireDerivMid (WiringDiagram.par φ₁ φ₂) ((parOutLinearEquiv X₁ X₂).symm (x₁, x₂))
      (TypedFinSet.mapPortEquiv linCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inlPort p)) =
      wireDerivMid φ₁ x₁ (TypedFinSet.mapPortEquiv linCarrier X₁.inp p)
    rcases linSumPort_cases (WiringDiagram.inHom φ₁ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [wireDerivMid_apply_inlPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inlPort p)
        (q := TypedFinSet.inlPort q) (by simp [hq]), wireDerivMid_apply_inlPort φ₁ x₁ p hq]
      rfl
    · have ht : X₁.outp.typeOf q = X₁.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ₁).type_eq_apply p; rw [hq] at h; exact h
      rw [wireDerivMid_apply_inrPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inlPort p)
        (q := TypedFinSet.inlPort q) (by simp [hq]) ht,
        parOutLinearEquiv_symm_inlPort, wireDerivMid_apply_inrPort φ₁ x₁ p hq ht]
      rfl
  · obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X₂.inp).surjective p
    change wireDerivMid (WiringDiagram.par φ₁ φ₂) ((parOutLinearEquiv X₁ X₂).symm (x₁, x₂))
      (TypedFinSet.mapPortEquiv linCarrier (X₁.inp.sum X₂.inp) (TypedFinSet.inrPort p)) =
      wireDerivMid φ₂ x₂ (TypedFinSet.mapPortEquiv linCarrier X₂.inp p)
    rcases linSumPort_cases (WiringDiagram.inHom φ₂ p) with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [wireDerivMid_apply_inlPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inrPort p)
        (q := TypedFinSet.inrPort q) (by simp [hq]), wireDerivMid_apply_inlPort φ₂ x₂ p hq]
      rfl
    · have ht : X₂.outp.typeOf q = X₂.inp.typeOf p := by
        have h := (WiringDiagram.inHom φ₂).type_eq_apply p; rw [hq] at h; exact h
      rw [wireDerivMid_apply_inrPort (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inrPort p)
        (q := TypedFinSet.inrPort q) (by simp [hq]) ht,
        parOutLinearEquiv_symm_inrPort, wireDerivMid_apply_inrPort φ₂ x₂ p hq ht]
      rfl

/-- Parallel compatibility of `wireDerivOut`. -/
theorem wireDerivOut_par_apply {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (x₁ : linBoxOut X₁) (x₂ : linBoxOut X₂) :
    parOutLinearEquiv Y₁ Y₂
      (wireDerivOut (WiringDiagram.par φ₁ φ₂) ((parOutLinearEquiv X₁ X₂).symm (x₁, x₂))) =
      (wireDerivOut φ₁ x₁, wireDerivOut φ₂ x₂) := by
  ext q
  · obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier Y₁.outp).surjective q
    change wireDerivOut (WiringDiagram.par φ₁ φ₂) ((parOutLinearEquiv X₁ X₂).symm (x₁, x₂))
      (TypedFinSet.mapPortEquiv linCarrier (Y₁.outp.sum Y₂.outp) (TypedFinSet.inlPort q)) =
      wireDerivOut φ₁ x₁ (TypedFinSet.mapPortEquiv linCarrier Y₁.outp q)
    rw [wireDerivOut_apply_of_eq (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inlPort q)
      (p := TypedFinSet.inlPort (WiringDiagram.outHom φ₁ q)) (by simp)
      ((WiringDiagram.outHom φ₁).type_eq_apply q),
      parOutLinearEquiv_symm_inlPort, wireDerivOut_apply_port]
    rfl
  · obtain ⟨q, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier Y₂.outp).surjective q
    change wireDerivOut (WiringDiagram.par φ₁ φ₂) ((parOutLinearEquiv X₁ X₂).symm (x₁, x₂))
      (TypedFinSet.mapPortEquiv linCarrier (Y₁.outp.sum Y₂.outp) (TypedFinSet.inrPort q)) =
      wireDerivOut φ₂ x₂ (TypedFinSet.mapPortEquiv linCarrier Y₂.outp q)
    rw [wireDerivOut_apply_of_eq (WiringDiagram.par φ₁ φ₂) _ (TypedFinSet.inrPort q)
      (p := TypedFinSet.inrPort (WiringDiagram.outHom φ₂ q)) (by simp)
      ((WiringDiagram.outHom φ₂).type_eq_apply q),
      parOutLinearEquiv_symm_inrPort, wireDerivOut_apply_port]
    rfl

theorem wireDerivIn_par {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) :
    (parInLinearEquiv X₁ X₂).toLinearMap.comp
      ((wireDerivIn (WiringDiagram.par φ₁ φ₂)).comp (parInLinearEquiv Y₁ Y₂).symm.toLinearMap) =
      LinearMap.prodMap (wireDerivIn φ₁) (wireDerivIn φ₂) :=
  LinearMap.ext fun ⟨y₁, y₂⟩ ↦ wireDerivIn_par_apply φ₁ φ₂ y₁ y₂

theorem wireDerivMid_par {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) :
    (parInLinearEquiv X₁ X₂).toLinearMap.comp
      ((wireDerivMid (WiringDiagram.par φ₁ φ₂)).comp (parOutLinearEquiv X₁ X₂).symm.toLinearMap) =
      LinearMap.prodMap (wireDerivMid φ₁) (wireDerivMid φ₂) :=
  LinearMap.ext fun ⟨x₁, x₂⟩ ↦ wireDerivMid_par_apply φ₁ φ₂ x₁ x₂

theorem wireDerivOut_par {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) :
    (parOutLinearEquiv Y₁ Y₂).toLinearMap.comp
      ((wireDerivOut (WiringDiagram.par φ₁ φ₂)).comp (parOutLinearEquiv X₁ X₂).symm.toLinearMap) =
      LinearMap.prodMap (wireDerivOut φ₁) (wireDerivOut φ₂) :=
  LinearMap.ext fun ⟨x₁, x₂⟩ ↦ wireDerivOut_par_apply φ₁ φ₂ x₁ x₂

private lemma wireDerivMid_eq_zero_of_inHom_inl {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y)
    (h : ∀ p : X.inp.ports, ∃ q : Y.inp.ports, WiringDiagram.inHom φ p = TypedFinSet.inlPort q) :
    wireDerivMid φ = 0 := by
  ext w p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.inp).surjective p
  obtain ⟨q, hq⟩ := h p
  exact wireDerivMid_apply_inlPort φ w p hq

private lemma wireDerivIn_associator_hom {X Y Z : Box (FGModuleCat.{w} ℝ)}
    (x : linBoxIn X) (y : linBoxIn Y) (z : linBoxIn Z) :
    wireDerivIn (α_ X Y Z).hom
      ((parInLinearEquiv X (Y ⊗ Z)).symm (x, (parInLinearEquiv Y Z).symm (y, z))) =
      (parInLinearEquiv (X ⊗ Y) Z).symm ((parInLinearEquiv X Y).symm (x, y), z) := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier ((X ⊗ Y) ⊗ Z).inp).surjective p
  rcases linSumPort_cases p with ⟨xy, rfl⟩ | ⟨p, rfl⟩
  · rcases linSumPort_cases xy with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [wireDerivIn_apply_inlPort (α_ X Y Z).hom _ _ (q := TypedFinSet.inlPort p) (by simp) rfl]
      rfl
    · rw [wireDerivIn_apply_inlPort (α_ X Y Z).hom _ _
        (q := TypedFinSet.inrPort (TypedFinSet.inlPort p)) (by simp) rfl]
      rfl
  · rw [wireDerivIn_apply_inlPort (α_ X Y Z).hom _ _
      (q := TypedFinSet.inrPort (TypedFinSet.inrPort p)) (by simp) rfl]
    rfl

private lemma wireDerivOut_associator_hom {X Y Z : Box (FGModuleCat.{w} ℝ)}
    (x : linBoxOut X) (y : linBoxOut Y) (z : linBoxOut Z) :
    wireDerivOut (α_ X Y Z).hom
      ((parOutLinearEquiv (X ⊗ Y) Z).symm ((parOutLinearEquiv X Y).symm (x, y), z)) =
      (parOutLinearEquiv X (Y ⊗ Z)).symm (x, (parOutLinearEquiv Y Z).symm (y, z)) := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier (X ⊗ (Y ⊗ Z)).outp).surjective p
  rcases linSumPort_cases p with ⟨p, rfl⟩ | ⟨yz, rfl⟩
  · rw [wireDerivOut_apply_of_eq (α_ X Y Z).hom _ _
      (p := TypedFinSet.inlPort (TypedFinSet.inlPort p)) (by simp) rfl]; rfl
  · rcases linSumPort_cases yz with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [wireDerivOut_apply_of_eq (α_ X Y Z).hom _ _
        (p := TypedFinSet.inlPort (TypedFinSet.inrPort p)) (by simp) rfl]; rfl
    · rw [wireDerivOut_apply_of_eq (α_ X Y Z).hom _ _
        (p := TypedFinSet.inrPort p) (by simp) rfl]; rfl

private lemma wireDerivIn_leftUnitor_hom {X : Box (FGModuleCat.{w} ℝ)} (x : linBoxIn X) :
    wireDerivIn (λ_ X).hom x =
      (parInLinearEquiv (Box.closed (FGModuleCat.{w} ℝ)) X).symm (0, x) := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier (𝟙_ _ ⊗ X).inp).surjective p
  rcases linSumPort_cases p with ⟨e, rfl⟩ | ⟨p, rfl⟩
  · exact TypedFinSet.emptyElim e
  · rw [wireDerivIn_apply_inlPort (λ_ X).hom x _ (q := p) (by simp) rfl]; rfl

private lemma wireDerivOut_leftUnitor_hom {X : Box (FGModuleCat.{w} ℝ)}
    (u : linBoxOut (Box.closed (FGModuleCat.{w} ℝ))) (x : linBoxOut X) :
    wireDerivOut (λ_ X).hom
      ((parOutLinearEquiv (Box.closed (FGModuleCat.{w} ℝ)) X).symm (u, x)) = x := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.outp).surjective p
  rw [wireDerivOut_apply_of_eq (λ_ X).hom _ p (p := TypedFinSet.inrPort p) (by simp) rfl]; rfl

private lemma wireDerivIn_rightUnitor_hom {X : Box (FGModuleCat.{w} ℝ)} (x : linBoxIn X) :
    wireDerivIn (ρ_ X).hom x =
      (parInLinearEquiv X (Box.closed (FGModuleCat.{w} ℝ))).symm (x, 0) := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier (X ⊗ 𝟙_ _).inp).surjective p
  rcases linSumPort_cases p with ⟨p, rfl⟩ | ⟨e, rfl⟩
  · rw [wireDerivIn_apply_inlPort (ρ_ X).hom x _ (q := p) (by simp) rfl]; rfl
  · exact TypedFinSet.emptyElim e

private lemma wireDerivOut_rightUnitor_hom {X : Box (FGModuleCat.{w} ℝ)}
    (x : linBoxOut X) (u : linBoxOut (Box.closed (FGModuleCat.{w} ℝ))) :
    wireDerivOut (ρ_ X).hom
      ((parOutLinearEquiv X (Box.closed (FGModuleCat.{w} ℝ))).symm (x, u)) = x := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier X.outp).surjective p
  rw [wireDerivOut_apply_of_eq (ρ_ X).hom _ p (p := TypedFinSet.inlPort p) (by simp) rfl]; rfl

private lemma wireDerivIn_braiding_hom {X Y : Box (FGModuleCat.{w} ℝ)}
    (x : linBoxIn X) (y : linBoxIn Y) :
    wireDerivIn (β_ X Y).hom ((parInLinearEquiv Y X).symm (y, x)) =
      (parInLinearEquiv X Y).symm (x, y) := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier (X ⊗ Y).inp).surjective p
  rcases linSumPort_cases p with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [wireDerivIn_apply_inlPort (β_ X Y).hom _ _ (q := TypedFinSet.inrPort p) (by simp) rfl]; rfl
  · rw [wireDerivIn_apply_inlPort (β_ X Y).hom _ _ (q := TypedFinSet.inlPort p) (by simp) rfl]; rfl

private lemma wireDerivOut_braiding_hom {X Y : Box (FGModuleCat.{w} ℝ)}
    (x : linBoxOut X) (y : linBoxOut Y) :
    wireDerivOut (β_ X Y).hom ((parOutLinearEquiv X Y).symm (x, y)) =
      (parOutLinearEquiv Y X).symm (y, x) := by
  funext p
  obtain ⟨p, rfl⟩ := (TypedFinSet.mapPortEquiv linCarrier (Y ⊗ X).outp).surjective p
  rcases linSumPort_cases p with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [wireDerivOut_apply_of_eq (β_ X Y).hom _ _ (p := TypedFinSet.inrPort p) (by simp) rfl]; rfl
  · rw [wireDerivOut_apply_of_eq (β_ X Y).hom _ _ (p := TypedFinSet.inlPort p) (by simp) rfl]; rfl

end WiringDerivative

/-! ### 4. Unit, Parallel Composition, and Wiring (Definitions 4.8, 4.17) -/

namespace LinearSystem

/-- The trivial zero-dimensional linear system on the closed box `□`
(Definition 4.8). -/
@[expose] noncomputable def unit : LinearSystem (Box.closed (FGModuleCat.{w} ℝ)) where
  State := FGModuleCat.of ℝ PUnit.{w + 1}
  inMap := 0
  midMap := 0
  outMap := 0

@[simp] lemma unit_inMap : (unit.{w}).inMap = 0 := rfl
@[simp] lemma unit_midMap : (unit.{w}).midMap = 0 := rfl
@[simp] lemma unit_outMap : (unit.{w}).outMap = 0 := rfl

/-- Parallel composition `M₁ ⊕ M₂` of linear systems by direct sum of state spaces and linear
maps (Definition 4.8). -/
@[expose] noncomputable def par {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X₁) (M₂ : LinearSystem X₂) : LinearSystem (X₁.par X₂) where
  State := FGModuleCat.of ℝ (M₁.State × M₂.State)
  inMap := (LinearMap.prodMap M₁.inMap M₂.inMap).comp (parInLinearEquiv X₁ X₂).toLinearMap
  midMap := LinearMap.prodMap M₁.midMap M₂.midMap
  outMap := (parOutLinearEquiv X₁ X₂).symm.toLinearMap.comp (LinearMap.prodMap M₁.outMap M₂.outMap)

@[simp] lemma par_inMap {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X₁) (M₂ : LinearSystem X₂) :
    (M₁.par M₂).inMap =
      (LinearMap.prodMap M₁.inMap M₂.inMap).comp (parInLinearEquiv X₁ X₂).toLinearMap := rfl

@[simp] lemma par_midMap {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X₁) (M₂ : LinearSystem X₂) :
    (M₁.par M₂).midMap = LinearMap.prodMap M₁.midMap M₂.midMap := rfl

@[simp] lemma par_outMap {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X₁) (M₂ : LinearSystem X₂) :
    (M₁.par M₂).outMap =
      (parOutLinearEquiv X₁ X₂).symm.toLinearMap.comp (LinearMap.prodMap M₁.outMap M₂.outMap) := rfl

/-- Wiring application `LS(φ)(M)` of a linear wiring diagram `φ : X ⟶ Y` to a linear system
`M` on `X` (Definition 4.17, Eq. (21)). -/
@[expose] def wire {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (M : LinearSystem X) :
    LinearSystem Y where
  State := M.State
  inMap := M.inMap.comp (wireDerivIn φ)
  midMap := M.midMap + M.inMap.comp ((wireDerivMid φ).comp M.outMap)
  outMap := (wireDerivOut φ).comp M.outMap

@[simp] lemma wire_inMap {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (M : LinearSystem X) :
    (M.wire φ).inMap = M.inMap.comp (wireDerivIn φ) := rfl

@[simp] lemma wire_midMap {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (M : LinearSystem X) :
    (M.wire φ).midMap = M.midMap + M.inMap.comp ((wireDerivMid φ).comp M.outMap) := rfl

@[simp] lemma wire_outMap {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (M : LinearSystem X) :
    (M.wire φ).outMap = (wireDerivOut φ).comp M.outMap := rfl

/-- Strict identity law for wiring linear systems: `M.wire (𝟙 X) = M`. -/
@[simp]
theorem wire_id {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X) : M.wire (𝟙 X) = M := by
  cases M with | mk S inM midM outM => refine mk_eq_mk ?_ ?_ ?_ <;> simp

/-- Strict composition law for wiring linear systems:
`(M.wire φ).wire ψ = M.wire (φ ≫ ψ)` (Theorem 4.18). -/
theorem wire_comp {X Y Z : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (M : LinearSystem X) : (M.wire φ).wire ψ = M.wire (φ ≫ ψ) := by
  refine mk_eq_mk ?_ ?_ ?_
  · apply LinearMap.ext; intro z
    change M.inMap (wireDerivIn φ (wireDerivIn ψ z)) = M.inMap (wireDerivIn (φ ≫ ψ) z)
    rw [wireDerivIn_comp]; rfl
  · apply LinearMap.ext; intro s
    change M.midMap s + M.inMap (wireDerivMid φ (M.outMap s)) +
      M.inMap (wireDerivIn φ (wireDerivMid ψ (wireDerivOut φ (M.outMap s)))) =
      M.midMap s + M.inMap (wireDerivMid (φ ≫ ψ) (M.outMap s))
    rw [wireDerivMid_comp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      map_add, add_assoc]
  · apply LinearMap.ext; intro s
    change wireDerivOut ψ (wireDerivOut φ (M.outMap s)) = wireDerivOut (φ ≫ ψ) (M.outMap s)
    rw [wireDerivOut_comp]; rfl

/-- Strict parallel compatibility for wiring linear systems (Theorem 4.18):
`(M₁.par M₂).wire (WiringDiagram.par φ₁ φ₂) = (M₁.wire φ₁).par (M₂.wire φ₂)`. -/
theorem wire_par {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)}
    (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂) (M₁ : LinearSystem X₁) (M₂ : LinearSystem X₂) :
    (M₁.par M₂).wire (WiringDiagram.par φ₁ φ₂) = (M₁.wire φ₁).par (M₂.wire φ₂) := by
  refine mk_eq_mk ?_ ?_ ?_
  · apply LinearMap.ext; intro y
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (parInLinearEquiv Y₁ Y₂).symm.surjective y
    change LinearMap.prodMap M₁.inMap M₂.inMap
      (parInLinearEquiv X₁ X₂ (wireDerivIn (WiringDiagram.par φ₁ φ₂)
        ((parInLinearEquiv Y₁ Y₂).symm (y₁, y₂)))) =
      LinearMap.prodMap (M₁.inMap.comp (wireDerivIn φ₁)) (M₂.inMap.comp (wireDerivIn φ₂))
        (parInLinearEquiv Y₁ Y₂ ((parInLinearEquiv Y₁ Y₂).symm (y₁, y₂)))
    rw [wireDerivIn_par_apply, LinearEquiv.apply_symm_apply]; rfl
  · apply LinearMap.ext; intro ⟨s₁, s₂⟩
    change (M₁.midMap s₁, M₂.midMap s₂) + LinearMap.prodMap M₁.inMap M₂.inMap
      (parInLinearEquiv X₁ X₂ (wireDerivMid (WiringDiagram.par φ₁ φ₂)
        ((parOutLinearEquiv X₁ X₂).symm (M₁.outMap s₁, M₂.outMap s₂)))) =
      (M₁.midMap s₁ + M₁.inMap (wireDerivMid φ₁ (M₁.outMap s₁)),
        M₂.midMap s₂ + M₂.inMap (wireDerivMid φ₂ (M₂.outMap s₂)))
    rw [wireDerivMid_par_apply]; rfl
  · apply LinearMap.ext; intro ⟨s₁, s₂⟩
    apply (parOutLinearEquiv Y₁ Y₂).injective
    change parOutLinearEquiv Y₁ Y₂ (wireDerivOut (WiringDiagram.par φ₁ φ₂)
      ((parOutLinearEquiv X₁ X₂).symm (M₁.outMap s₁, M₂.outMap s₂))) =
      parOutLinearEquiv Y₁ Y₂ ((parOutLinearEquiv Y₁ Y₂).symm
        (wireDerivOut φ₁ (M₁.outMap s₁), wireDerivOut φ₂ (M₂.outMap s₂)))
    rw [wireDerivOut_par_apply, LinearEquiv.apply_symm_apply]

/-! ### 5. Isomorphisms and Coherence -/

/-- An isomorphism between two linear systems on the same box `X` is a linear equivalence between
state spaces intertwining `inMap`, `midMap`, and `outMap`. -/
structure Iso {X : Box (FGModuleCat.{w} ℝ)} (M₁ M₂ : LinearSystem X) where
  /-- Linear isomorphism between state spaces. -/
  equiv : M₁.State ≃ₗ[ℝ] M₂.State
  /-- Compatibility with input maps. -/
  inMap_eq : M₂.inMap = equiv.toLinearMap.comp M₁.inMap
  /-- Compatibility with state transition maps. -/
  midMap_eq : M₂.midMap.comp equiv.toLinearMap = equiv.toLinearMap.comp M₁.midMap
  /-- Compatibility with output maps. -/
  outMap_eq : M₂.outMap.comp equiv.toLinearMap = M₁.outMap

namespace Iso

lemma inMap_apply {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ : LinearSystem X} (e : Iso M₁ M₂)
    (a : linBoxIn X) : M₂.inMap a = e.equiv (M₁.inMap a) := LinearMap.congr_fun e.inMap_eq a

lemma midMap_apply {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ : LinearSystem X} (e : Iso M₁ M₂)
    (s : M₁.State) : M₂.midMap (e.equiv s) = e.equiv (M₁.midMap s) :=
  LinearMap.congr_fun e.midMap_eq s

lemma outMap_apply {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ : LinearSystem X} (e : Iso M₁ M₂)
    (s : M₁.State) : M₂.outMap (e.equiv s) = M₁.outMap s := LinearMap.congr_fun e.outMap_eq s

/-- Identity isomorphism of a linear system. -/
def refl {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X) : Iso M M where
  equiv := LinearEquiv.refl ℝ M.State
  inMap_eq := by ext a; rfl
  midMap_eq := by ext s; rfl
  outMap_eq := by ext s; rfl

/-- Inverse of a linear system isomorphism. -/
def symm {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ : LinearSystem X} (e : Iso M₁ M₂) : Iso M₂ M₁ where
  equiv := e.equiv.symm
  inMap_eq := by apply LinearMap.ext; intro a; apply e.equiv.injective; simp [e.inMap_apply]
  midMap_eq := by apply LinearMap.ext; intro s; apply e.equiv.injective; simp [← e.midMap_apply]
  outMap_eq := by
    apply LinearMap.ext; intro s
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← e.outMap_apply (e.equiv.symm s),
      e.equiv.apply_symm_apply]

/-- Composition of linear system isomorphisms. -/
def trans {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ M₃ : LinearSystem X}
    (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) : Iso M₁ M₃ where
  equiv := e₁.equiv.trans e₂.equiv
  inMap_eq := by apply LinearMap.ext; intro a; simp [e₂.inMap_apply, e₁.inMap_apply]
  midMap_eq := by apply LinearMap.ext; intro s; simp [e₂.midMap_apply, e₁.midMap_apply]
  outMap_eq := by apply LinearMap.ext; intro s; simp [e₂.outMap_apply, e₁.outMap_apply]

/-- Isomorphism induced by wiring both sides along `φ : X ⟶ Y`. -/
def wire {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) {M₁ M₂ : LinearSystem X}
    (e : Iso M₁ M₂) : Iso (M₁.wire φ) (M₂.wire φ) where
  equiv := e.equiv
  inMap_eq := LinearMap.ext fun a ↦ by
    change M₂.inMap (wireDerivIn φ a) = e.equiv (M₁.inMap (wireDerivIn φ a))
    exact e.inMap_apply _
  midMap_eq := LinearMap.ext fun (s : M₁.State) ↦ by
    change M₂.midMap (e.equiv s) + M₂.inMap (wireDerivMid φ (M₂.outMap (e.equiv s))) =
      e.equiv (M₁.midMap s + M₁.inMap (wireDerivMid φ (M₁.outMap s)))
    rw [map_add, e.midMap_apply, e.outMap_apply, e.inMap_apply]
  outMap_eq := LinearMap.ext fun (s : M₁.State) ↦ by
    change wireDerivOut φ (M₂.outMap (e.equiv s)) = wireDerivOut φ (M₁.outMap s)
    rw [e.outMap_apply]

/-- Isomorphism induced by parallel composition of two isomorphisms. -/
def par {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    {M₁ N₁ : LinearSystem X₁} {M₂ N₂ : LinearSystem X₂}
    (e₁ : Iso M₁ N₁) (e₂ : Iso M₂ N₂) : Iso (M₁.par M₂) (N₁.par N₂) where
  equiv := LinearEquiv.prodCongr e₁.equiv e₂.equiv
  inMap_eq := LinearMap.ext fun a ↦
    Prod.ext (e₁.inMap_apply (parInLinearEquiv X₁ X₂ a).1)
      (e₂.inMap_apply (parInLinearEquiv X₁ X₂ a).2)
  midMap_eq := LinearMap.ext fun ⟨s₁, s₂⟩ ↦
    Prod.ext (e₁.midMap_apply s₁) (e₂.midMap_apply s₂)
  outMap_eq := LinearMap.ext fun ⟨s₁, s₂⟩ ↦
    congrArg (parOutLinearEquiv X₁ X₂).symm (Prod.ext (e₁.outMap_apply s₁) (e₂.outMap_apply s₂))

@[simp] lemma refl_equiv {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X) :
    (refl M).equiv = LinearEquiv.refl ℝ M.State := by rfl

@[simp] lemma symm_equiv {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ : LinearSystem X} (e : Iso M₁ M₂) :
    e.symm.equiv = e.equiv.symm := by rfl

@[simp] lemma trans_equiv {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ M₃ : LinearSystem X}
    (e₁ : Iso M₁ M₂) (e₂ : Iso M₂ M₃) : (e₁.trans e₂).equiv = e₁.equiv.trans e₂.equiv := by rfl

@[simp] lemma wire_equiv {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) {M₁ M₂ : LinearSystem X}
    (e : Iso M₁ M₂) : (e.wire φ).equiv = e.equiv := by rfl

@[simp] lemma par_equiv {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    {M₁ N₁ : LinearSystem X₁} {M₂ N₂ : LinearSystem X₂} (e₁ : Iso M₁ N₁) (e₂ : Iso M₂ N₂) :
    (e₁.par e₂).equiv = LinearEquiv.prodCongr e₁.equiv e₂.equiv := by rfl

end Iso

/-- Associativity isomorphism `((M₁ ⊕ M₂) ⊕ M₃).wire (α_ X Y Z).hom ≅ M₁ ⊕ (M₂ ⊕ M₃)`. -/
def isoParAssoc {X Y Z : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X) (M₂ : LinearSystem Y) (M₃ : LinearSystem Z) :
    Iso (((M₁.par M₂).par M₃).wire (α_ X Y Z).hom) (M₁.par (M₂.par M₃)) where
  equiv := LinearEquiv.prodAssoc ℝ M₁.State M₂.State M₃.State
  inMap_eq := by
    apply LinearMap.ext; intro a
    obtain ⟨⟨ax, ayz⟩, rfl⟩ := (parInLinearEquiv X (Y.par Z)).symm.surjective a
    obtain ⟨⟨ay, az⟩, rfl⟩ := (parInLinearEquiv Y Z).symm.surjective ayz
    have hin := wireDerivIn_associator_hom ax ay az
    simp only [Box.monoidal_tensorObj] at hin
    change (M₁.inMap (parInLinearEquiv X (Y.par Z)
        ((parInLinearEquiv X (Y.par Z)).symm (ax, (parInLinearEquiv Y Z).symm (ay, az)))).1,
      (M₂.inMap (parInLinearEquiv Y Z (parInLinearEquiv X (Y.par Z)
        ((parInLinearEquiv X (Y.par Z)).symm (ax, (parInLinearEquiv Y Z).symm (ay, az)))).2).1,
       M₃.inMap (parInLinearEquiv Y Z (parInLinearEquiv X (Y.par Z)
        ((parInLinearEquiv X (Y.par Z)).symm (ax, (parInLinearEquiv Y Z).symm (ay, az)))).2).2)) =
      (M₁.inMap (parInLinearEquiv X Y (parInLinearEquiv (X.par Y) Z
        (wireDerivIn (α_ X Y Z).hom
          ((parInLinearEquiv X (Y.par Z)).symm (ax, (parInLinearEquiv Y Z).symm (ay, az))))).1).1,
      (M₂.inMap (parInLinearEquiv X Y (parInLinearEquiv (X.par Y) Z
        (wireDerivIn (α_ X Y Z).hom
          ((parInLinearEquiv X (Y.par Z)).symm (ax, (parInLinearEquiv Y Z).symm (ay, az))))).1).2,
       M₃.inMap (parInLinearEquiv (X.par Y) Z
        (wireDerivIn (α_ X Y Z).hom
          ((parInLinearEquiv X (Y.par Z)).symm (ax, (parInLinearEquiv Y Z).symm (ay, az))))).2))
    rw [hin]; simp
  midMap_eq := by
    apply LinearMap.ext; intro ⟨⟨s₁, s₂⟩, s₃⟩
    have hmid : wireDerivMid (α_ X Y Z).hom = 0 :=
      wireDerivMid_eq_zero_of_inHom_inl _ fun p ↦
        ⟨(TypedFinSetHom.sumAssoc X.inp Y.inp Z.inp).hom p, by simp⟩
    change (M₁.midMap s₁, (M₂.midMap s₂, M₃.midMap s₃)) =
      LinearEquiv.prodAssoc ℝ M₁.State M₂.State M₃.State
        (((M₁.par M₂).par M₃).midMap ((s₁, s₂), s₃) +
          ((M₁.par M₂).par M₃).inMap
            (wireDerivMid (α_ X Y Z).hom (((M₁.par M₂).par M₃).outMap ((s₁, s₂), s₃))))
    rw [hmid, LinearMap.zero_apply, map_zero, add_zero]; rfl
  outMap_eq := LinearMap.ext fun ⟨⟨s₁, s₂⟩, s₃⟩ ↦
    (wireDerivOut_associator_hom (M₁.outMap s₁) (M₂.outMap s₂) (M₃.outMap s₃)).symm

/-- Left unitor isomorphism `(unit ⊕ M).wire (λ_ X).hom ≅ M`. -/
def isoLeftUnit {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X) :
    Iso ((LinearSystem.unit.par M).wire (λ_ X).hom) M where
  equiv := punitProdLinearEquiv M.State
  inMap_eq := by
    apply LinearMap.ext; intro a
    change M.inMap a = M.inMap (parInLinearEquiv (Box.closed (FGModuleCat.{w} ℝ)) X
      (wireDerivIn (λ_ X).hom a)).2
    rw [wireDerivIn_leftUnitor_hom, LinearEquiv.apply_symm_apply]
  midMap_eq := by
    apply LinearMap.ext; intro ⟨u, s⟩
    have hmid : wireDerivMid (λ_ X).hom = 0 :=
      wireDerivMid_eq_zero_of_inHom_inl _ fun p ↦
        ⟨(TypedFinSetHom.emptySum X.inp).hom p, by simp⟩
    change M.midMap s =
      (punitProdLinearEquiv M.State)
        ((LinearSystem.unit.par M).midMap (u, s) + (LinearSystem.unit.par M).inMap
          (wireDerivMid (λ_ X).hom ((LinearSystem.unit.par M).outMap (u, s))))
    rw [hmid, LinearMap.zero_apply, map_zero, add_zero]; rfl
  outMap_eq := LinearMap.ext fun ⟨u, s⟩ ↦
    (wireDerivOut_leftUnitor_hom (LinearSystem.unit.outMap u) (M.outMap s)).symm

/-- Right unitor isomorphism `(M ⊕ unit).wire (ρ_ X).hom ≅ M`. -/
def isoRightUnit {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X) :
    Iso ((M.par LinearSystem.unit).wire (ρ_ X).hom) M where
  equiv := prodPUnitLinearEquiv M.State
  inMap_eq := by
    apply LinearMap.ext; intro a
    change M.inMap a = M.inMap (parInLinearEquiv X (Box.closed (FGModuleCat.{w} ℝ))
      (wireDerivIn (ρ_ X).hom a)).1
    rw [wireDerivIn_rightUnitor_hom, LinearEquiv.apply_symm_apply]
  midMap_eq := by
    apply LinearMap.ext; intro ⟨s, u⟩
    have hmid : wireDerivMid (ρ_ X).hom = 0 :=
      wireDerivMid_eq_zero_of_inHom_inl _ fun p ↦
        ⟨(TypedFinSetHom.sumEmpty X.inp).hom p, by simp⟩
    change M.midMap s =
      (prodPUnitLinearEquiv M.State)
        ((M.par LinearSystem.unit).midMap (s, u) + (M.par LinearSystem.unit).inMap
          (wireDerivMid (ρ_ X).hom ((M.par LinearSystem.unit).outMap (s, u))))
    rw [hmid, LinearMap.zero_apply, map_zero, add_zero]; rfl
  outMap_eq := LinearMap.ext fun ⟨s, u⟩ ↦
    (wireDerivOut_rightUnitor_hom (M.outMap s) (LinearSystem.unit.outMap u)).symm

/-- Braiding isomorphism `(M₁ ⊕ M₂).wire (β_ X Y).hom ≅ M₂ ⊕ M₁`. -/
def isoBraiding {X Y : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X) (M₂ : LinearSystem Y) :
    Iso ((M₁.par M₂).wire (β_ X Y).hom) (M₂.par M₁) where
  equiv := LinearEquiv.prodComm ℝ M₁.State M₂.State
  inMap_eq := by
    apply LinearMap.ext; intro a
    obtain ⟨⟨ay, ax⟩, rfl⟩ := (parInLinearEquiv Y X).symm.surjective a
    have hin := wireDerivIn_braiding_hom ax ay
    change (M₂.inMap (parInLinearEquiv Y X ((parInLinearEquiv Y X).symm (ay, ax))).1,
      M₁.inMap (parInLinearEquiv Y X ((parInLinearEquiv Y X).symm (ay, ax))).2) =
      (M₂.inMap (parInLinearEquiv X Y (wireDerivIn (β_ X Y).hom
        ((parInLinearEquiv Y X).symm (ay, ax)))).2,
      M₁.inMap (parInLinearEquiv X Y (wireDerivIn (β_ X Y).hom
        ((parInLinearEquiv Y X).symm (ay, ax)))).1)
    rw [hin]; simp
  midMap_eq := by
    apply LinearMap.ext; intro ⟨s₁, s₂⟩
    have hmid : wireDerivMid (β_ X Y).hom = 0 :=
      wireDerivMid_eq_zero_of_inHom_inl _ fun p ↦
        ⟨(TypedFinSetHom.sumComm X.inp Y.inp).hom p, by simp⟩
    change (M₂.midMap s₂, M₁.midMap s₁) =
      LinearEquiv.prodComm ℝ M₁.State M₂.State
        ((M₁.par M₂).midMap (s₁, s₂) +
          (M₁.par M₂).inMap (wireDerivMid (β_ X Y).hom ((M₁.par M₂).outMap (s₁, s₂))))
    rw [hmid, LinearMap.zero_apply, map_zero, add_zero]; rfl
  outMap_eq := LinearMap.ext fun ⟨s₁, s₂⟩ ↦
    (wireDerivOut_braiding_hom (M₁.outMap s₁) (M₂.outMap s₂)).symm

/-- Setoid of isomorphism classes on `LinearSystem X`. -/
def isoSetoid (X : Box (FGModuleCat.{w} ℝ)) : Setoid (LinearSystem X) where
  r M₁ M₂ := Nonempty (Iso M₁ M₂)
  iseqv :=
    { refl := fun M ↦ ⟨Iso.refl M⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

end LinearSystem

/-! ### 6. Quotient by Isomorphism and Symmetric Monoidal Functor `LS` (Theorem 4.18) -/

/-- The type of isomorphism classes of open linear dynamical systems on a `Lin`-box `X`. -/
def LSQuot (X : Box (FGModuleCat.{w} ℝ)) : Type (w + 1) :=
  Quotient (LinearSystem.isoSetoid X)

namespace LSQuot

/-- Canonical projection of a linear system to its isomorphism class. -/
def mk {X : Box (FGModuleCat.{w} ℝ)} (M : LinearSystem X) : LSQuot X :=
  Quotient.mk (LinearSystem.isoSetoid X) M

/-- Induction principle for `LSQuot X`. -/
@[elab_as_elim]
private lemma ind {X : Box (FGModuleCat.{w} ℝ)} {motive : LSQuot X → Prop}
    (h : ∀ M, motive (mk M)) (q : LSQuot X) : motive q :=
  Quotient.ind h q

/-- Existence of a representative in `LSQuot`. -/
lemma exists_mk {X : Box (FGModuleCat.{w} ℝ)} (q : LSQuot X) : ∃ M, mk M = q :=
  ind (fun M ↦ ⟨M, rfl⟩) q


/-- Lift an isomorphism-invariant function on `LinearSystem X` to `LSQuot X`. -/
def lift {X : Box (FGModuleCat.{w} ℝ)} {α : Sort*} (f : LinearSystem X → α)
    (hf : ∀ M₁ M₂, Nonempty (LinearSystem.Iso M₁ M₂) → f M₁ = f M₂) : LSQuot X → α :=
  Quotient.lift f hf

@[simp] lemma lift_mk {X : Box (FGModuleCat.{w} ℝ)} {α : Sort*} (f : LinearSystem X → α)
    (hf : ∀ M₁ M₂, Nonempty (LinearSystem.Iso M₁ M₂) → f M₁ = f M₂) (M : LinearSystem X) :
    lift f hf (mk M) = f M := by rfl

@[simp] lemma mk_eq_iff {X : Box (FGModuleCat.{w} ℝ)} {M₁ M₂ : LinearSystem X} :
    mk M₁ = mk M₂ ↔ Nonempty (LinearSystem.Iso M₁ M₂) :=
  Quotient.eq (r := LinearSystem.isoSetoid X)

/-- The unit isomorphism class on the closed box `□`. -/
noncomputable def unit : LSQuot (Box.closed (FGModuleCat.{w} ℝ)) :=
  mk LinearSystem.unit

/-- Wiring action `LS(φ) : LSQuot X → LSQuot Y` on isomorphism classes of linear systems. -/
def wire {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) : LSQuot X → LSQuot Y :=
  Quotient.map (LinearSystem.wire φ) fun _ _ ⟨e⟩ ↦ ⟨e.wire φ⟩

/-- Parallel composition `LSQuot X₁ → LSQuot X₂ → LSQuot (X₁ ⊞ X₂)` on isomorphism classes. -/
noncomputable def par {X₁ X₂ : Box (FGModuleCat.{w} ℝ)} :
    LSQuot X₁ → LSQuot X₂ → LSQuot (X₁.par X₂) :=
  Quotient.map₂ LinearSystem.par fun _ _ ⟨e₁⟩ _ _ ⟨e₂⟩ ↦ ⟨e₁.par e₂⟩

@[simp] lemma wire_mk {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (M : LinearSystem X) :
    wire φ (mk M) = mk (M.wire φ) := by rfl

@[simp] lemma par_mk {X₁ X₂ : Box (FGModuleCat.{w} ℝ)}
    (M₁ : LinearSystem X₁) (M₂ : LinearSystem X₂) : par (mk M₁) (mk M₂) = mk (M₁.par M₂) := by rfl

@[simp] lemma wire_id {X : Box (FGModuleCat.{w} ℝ)} (q : LSQuot X) : wire (𝟙 X) q = q :=
  ind (fun _ ↦ by simp) q

lemma wire_comp {X Y Z : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (q : LSQuot X) :
    wire ψ (wire φ q) = wire (φ ≫ ψ) q :=
  ind (fun _ ↦ by simp [LinearSystem.wire_comp]) q

lemma wire_par {X₁ Y₁ X₂ Y₂ : Box (FGModuleCat.{w} ℝ)} (φ₁ : X₁ ⟶ Y₁) (φ₂ : X₂ ⟶ Y₂)
    (q₁ : LSQuot X₁) (q₂ : LSQuot X₂) :
    wire (WiringDiagram.par φ₁ φ₂) (par q₁ q₂) = par (wire φ₁ q₁) (wire φ₂ q₂) :=
  ind (fun _ ↦ ind (fun _ ↦ by simp [LinearSystem.wire_par]) q₂) q₁

end LSQuot

/-- The functor `LS : Box (FGModuleCat ℝ) ⥤ Type (w + 1)` sending each `Lin`-box to its
isomorphism classes of open linear dynamical systems and each wiring diagram to its wiring
action (Theorem 4.18). -/
@[expose] noncomputable def LSFunctor : Box (FGModuleCat.{w} ℝ) ⥤ Type (w + 1) where
  obj := LSQuot
  map φ := ↾LSQuot.wire φ
  map_id X := by ext q; exact LSQuot.wire_id q
  map_comp φ ψ := by ext q; exact (LSQuot.wire_comp φ ψ q).symm

@[simp] lemma LSFunctor_obj (X : Box (FGModuleCat.{w} ℝ)) : (LSFunctor.{w}).obj X = LSQuot X := rfl

@[simp] lemma LSFunctor_map {X Y : Box (FGModuleCat.{w} ℝ)} (φ : X ⟶ Y) :
    (LSFunctor.{w}).map φ = ↾LSQuot.wire φ := rfl

/-- Lax monoidal structure on `LSFunctor` given by `LSQuot.unit` and parallel composition
`LSQuot.par` (Theorem 4.18). -/
noncomputable instance instLaxMonoidalLSFunctor : (LSFunctor.{w}).LaxMonoidal where
  ε := ↾fun _ : PUnit.{w + 2} ↦ LSQuot.unit
  μ X Y := ↾fun p : LSQuot X × LSQuot Y ↦ LSQuot.par p.1 p.2
  μ_natural_left {X Y} φ X' := by
    ext ⟨q₁, q₂⟩
    refine LSQuot.ind (fun M₁ ↦ LSQuot.ind (fun M₂ ↦ ?_) q₂) q₁
    change LSQuot.mk ((M₁.wire φ).par M₂) =
      LSQuot.mk ((M₁.par M₂).wire (WiringDiagram.par φ (𝟙 X')))
    rw [LinearSystem.wire_par, LinearSystem.wire_id]
  μ_natural_right {X' Y} Z φ := by
    ext ⟨q₁, q₂⟩
    refine LSQuot.ind (fun M₁ ↦ LSQuot.ind (fun M₂ ↦ ?_) q₂) q₁
    change LSQuot.mk (M₁.par (M₂.wire φ)) =
      LSQuot.mk ((M₁.par M₂).wire (WiringDiagram.par (𝟙 Z) φ))
    rw [LinearSystem.wire_par, LinearSystem.wire_id]
  associativity X Y Z := by
    ext ⟨⟨q₁, q₂⟩, q₃⟩
    refine LSQuot.ind (fun M₁ ↦ LSQuot.ind (fun M₂ ↦ LSQuot.ind (fun M₃ ↦ ?_) q₃) q₂) q₁
    change LSQuot.mk (((M₁.par M₂).par M₃).wire (α_ X Y Z).hom) = LSQuot.mk (M₁.par (M₂.par M₃))
    exact LSQuot.mk_eq_iff.mpr ⟨LinearSystem.isoParAssoc M₁ M₂ M₃⟩
  left_unitality X := by
    ext ⟨u, q⟩
    refine LSQuot.ind (fun M ↦ ?_) q
    change LSQuot.mk M = LSQuot.mk ((LinearSystem.unit.par M).wire (λ_ X).hom)
    exact LSQuot.mk_eq_iff.mpr ⟨(LinearSystem.isoLeftUnit M).symm⟩
  right_unitality X := by
    ext ⟨q, u⟩
    refine LSQuot.ind (fun M ↦ ?_) q
    change LSQuot.mk M = LSQuot.mk ((M.par LinearSystem.unit).wire (ρ_ X).hom)
    exact LSQuot.mk_eq_iff.mpr ⟨(LinearSystem.isoRightUnit M).symm⟩

/-- Lax braided (symmetric monoidal) structure on `LSFunctor`
(Theorem 4.18). -/
noncomputable instance instLaxBraidedLSFunctor : (LSFunctor.{w}).LaxBraided where
  braided X Y := by
    ext ⟨q₁, q₂⟩
    refine LSQuot.ind (fun M₁ ↦ LSQuot.ind (fun M₂ ↦ ?_) q₂) q₁
    change LSQuot.mk ((M₁.par M₂).wire (β_ X Y).hom) = LSQuot.mk (M₂.par M₁)
    exact LSQuot.mk_eq_iff.mpr ⟨LinearSystem.isoBraiding M₁ M₂⟩

@[simp] lemma laxMonoidal_LSFunctor_ε :
    Functor.LaxMonoidal.ε LSFunctor.{w} = ↾fun _ : PUnit.{w + 2} ↦ LSQuot.unit := by rfl

@[simp] lemma laxMonoidal_LSFunctor_μ (X Y : Box (FGModuleCat.{w} ℝ)) :
    Functor.LaxMonoidal.μ LSFunctor.{w} X Y =
      ↾fun p : LSQuot X × LSQuot Y ↦ LSQuot.par p.1 p.2 := by rfl

lemma LSFunctor.ε_apply (u : PUnit.{w + 2}) :
    Functor.LaxMonoidal.ε LSFunctor.{w} u = LSQuot.unit := by rfl

lemma LSFunctor.μ_apply (X Y : Box (FGModuleCat.{w} ℝ)) (p : LSQuot X × LSQuot Y) :
    Functor.LaxMonoidal.μ LSFunctor.{w} X Y p = LSQuot.par p.1 p.2 := by rfl

end Papers.arxiv_1512_00802
