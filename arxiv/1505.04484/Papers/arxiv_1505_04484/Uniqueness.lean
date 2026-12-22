/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hilary Hunt, Hannah Keese, Anthony Licata,
   Kim Morrison, "Computing annular Khovanov homology", arXiv:1505.04484 (v1),
   https://arxiv.org/abs/1505.04484. Original paper copyright (c) 2015 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_1505_04484.HomogeneousCohom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the reduced normal form (Lemma 1.4) and the invariants `W_i`

By Corollary 1.3 a finite-rank complex `C` of free graded `K[β]`-modules over a field `K` is
homotopy equivalent to a direct sum
`W_0 ⊗ (0 → K[β] → 0) ⊕ ⨁_{i ≥ 1} W_i ⊗ (0 → K[β] --(β^i)--> K[β] → 0)`,
where the `W_i` are triply graded vector spaces. This module proves Lemma 1.4 of Hunt, Keese,
Licata and Morrison, *Computing annular Khovanov homology* (`arXiv:1505.04484v1`): the `W_i` are
determined by the homotopy type of `C`. It then defines them as invariants of `C`.

## Main results

* `GradedFreePolyComplex.reducedNormalForm_unique` (Lemma 1.4): two reduced normal forms with
  homotopy equivalent complexes have the same summands with the same multiplicities, in every
  tridegree.
* `GradedFreePolyComplex.dimW_eq_of_homotopyEquiv` and
  `GradedFreePolyComplex.wEquivOfHomotopyEquiv`: the `W_i` are invariants of the homotopy type.
* `GradedFreePolyComplex.dimW_eq_of_reducedNormalForm`: the dimensions of the `W_i` can be read
  off from any reduced normal form of `C`.

## Main definitions

* `GradedFreePolyComplex.dimW C i s q a` and `GradedFreePolyComplex.W C i s q a`: the dimension
  of `W_i` in tridegree `(s, q, a)`, and `W_i` itself in that tridegree.
* `GradedFreePolyComplex.maxTorsionOrder C`: the largest `i` with `W_i ≠ 0`.
* `GradedFreePolyComplex.freeDim` and `GradedFreePolyComplex.torsionStepDim`: the two numerical
  invariants of the homology used in the proof.
* `GradedFreePolyComplex.cohomDirectSumEquiv`: the homology of a direct sum is the direct sum of
  the homologies.

## The proof of Lemma 1.4

The paper compares the homology of `C` with coefficients in `K[β]/(β - 1)` and in `K[β]/(β^n)`
for all `n`, and solves for the graded dimensions of the `W_i`. The proof here uses instead the
homology `H` of `C` itself, as a triply graded `K[β]`-module, from `HomogeneousCohom.lean`. It is
a homotopy invariant, and all three gradings are kept throughout.

A summand `0 → K[β] → 0` in tridegree `(s, q, a₀)` contributes a free module `K[β]` to `H`, with
generator in tridegree `(s, q, a₀)`. A summand `0 → K[β] --(β^k)--> K[β] → 0` with source in
tridegree `(s, q, a₀)` contributes a torsion module `K[β]/(β^k)`, with generator in tridegree
`(s + 1, q, a₀ - 2 k)` and with `β^(k - 1)` times the generator in tridegree `(s + 1, q, a₀ - 2)`.

* `W_0` is read off the free part. For `M` at least the largest `k`, multiplication by `β^M`
  kills the torsion and is injective on the free part. So `freeDim C s q a M`, the rank of
  `β^M` on `H` in tridegree `(s, q, a)`, counts the free generators in tridegrees
  `(s, q, a - 2 d)` with `d ≥ 0` (`freeDim_normalFormComplex`). The difference of the counts for
  `a` and `a - 2` is the dimension of `W_0` in tridegree `(s, q, a)`
  (`freeDim_sub_eq_normalFormZeroCount`).
* `W_k` for `k ≥ 1` is read off the `β`-torsion. The classes in tridegree `(s + 1, q, a - 2)`
  that are killed by `β` and divisible by `β^r` are spanned by the classes `β^(k - 1) g`, where
  `g` generates a summand `K[β]/(β^k)` with source in tridegree `(s, q, a)` and `k > r`. So their
  dimension `torsionStepDim C r s q a` counts these summands
  (`torsionStepDim_normalFormComplex`), and the difference of the counts for `r` and `r + 1` is
  the dimension of `W_(r + 1)` in tridegree `(s, q, a)`
  (`torsionStepDim_sub_eq_normalFormStepCount`).

Both `freeDim` and `torsionStepDim` are invariant under homotopy equivalence, because a homotopy
equivalence induces an isomorphism on `H` that commutes with `β`, and both are additive in direct
sums. This reduces the two counts to the elementary summands, where they are computed directly.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484.GradedFreePolyComplex

open Polynomial Matrix

/-! ### Quotients of modules -/

section QuotientHelpers

variable {K : Type} [CommRing K]

/-- The quotient of a product of modules by a product of submodules is the product of the
quotients. -/
def quotProdEquivProdQuot {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (p₁ : Submodule K M₁) (p₂ : Submodule K M₂) :
    ((M₁ × M₂) ⧸ Submodule.prod p₁ p₂) ≃ₗ[K] ((M₁ ⧸ p₁) × (M₂ ⧸ p₂)) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (Submodule.prod p₁ p₂)
      ((p₁.mkQ.comp (LinearMap.fst K M₁ M₂)).prod (p₂.mkQ.comp (LinearMap.snd K M₁ M₂)))
      (by
        rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
        ext
        · exact (Submodule.Quotient.mk_eq_zero p₁).mpr hx₁
        · exact (Submodule.Quotient.mk_eq_zero p₂).mpr hx₂))
    ((Submodule.liftQ p₁ ((Submodule.prod p₁ p₂).mkQ.comp (LinearMap.inl K M₁ M₂)) fun x₁ hx₁ => by
        exact (Submodule.Quotient.mk_eq_zero (Submodule.prod p₁ p₂)).mpr ⟨hx₁, p₂.zero_mem⟩).coprod
      (Submodule.liftQ p₂ ((Submodule.prod p₁ p₂).mkQ.comp (LinearMap.inr K M₁ M₂)) fun x₂ hx₂ => by
        exact (Submodule.Quotient.mk_eq_zero (Submodule.prod p₁ p₂)).mpr ⟨p₁.zero_mem, hx₂⟩))
    (by
      apply LinearMap.ext; rintro ⟨x₁, x₂⟩
      induction x₁ using Quotient.inductionOn' with
      | h a₁ =>
        induction x₂ using Quotient.inductionOn' with
        | h a₂ =>
          -- Evaluate `liftQ` and `coprod` on quotient representatives `(a₁, a₂)`.
          change (Submodule.Quotient.mk (a₁ + 0), Submodule.Quotient.mk (0 + a₂)) =
            (Submodule.Quotient.mk a₁, Submodule.Quotient.mk a₂)
          simp)
    (by
      apply LinearMap.ext; intro x
      induction x using Quotient.inductionOn' with
      | h a =>
        rcases a with ⟨a₁, a₂⟩
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        -- Unfold `liftQ`, `coprod`, and `prod` on the representative `(a₁, a₂)`.
        change Submodule.Quotient.mk (p := Submodule.prod p₁ p₂) (a₁, (0 : M₂)) +
          Submodule.Quotient.mk (p := Submodule.prod p₁ p₂) ((0 : M₁), a₂) =
          Submodule.Quotient.mk (p := Submodule.prod p₁ p₂) (a₁, a₂)
        rw [← Submodule.Quotient.mk_add (p := Submodule.prod p₁ p₂)]
        simp)

/-- A quotient of a zero module is zero. -/
theorem subsingleton_quotient_of_subsingleton {M : Type*} [AddCommGroup M] [Module K M]
    [Subsingleton M] (p : Submodule K M) : Subsingleton (M ⧸ p) :=
  ⟨fun a b => Quotient.inductionOn₂' a b fun x y => by rw [Subsingleton.elim x y]⟩

end QuotientHelpers

section Invariants

variable {K : Type} [Field K]

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : Module.Finite K (C.Cycles s q a) :=
  inferInstance

instance (C : GradedFreePolyComplex K) (s q a : ℤ) : Module.Finite K (C.Cohom s q a) :=
  Module.Finite.of_surjective (C.BoundariesInCycles s q a).mkQ (Submodule.mkQ_surjective _)

/-! ### Two numerical invariants of the homology -/

/-- The rank of multiplication by `β^M` on the homology of `C` in tridegree `(s, q, a)`. For
large `M` it counts the free generators of the homology in tridegrees `(s, q, a - 2 d)` with
`d ≥ 0`. -/
def freeDim (C : GradedFreePolyComplex K) (s q a : ℤ) (M : ℕ) : ℕ :=
  Module.finrank K (LinearMap.range (C.cohomMulBetaPow s q a M))

/-- The dimension of the space of homology classes of tridegree `(s + 1, q, a - 2)` that are
killed by `β` and divisible by `β^r`. For a reduced normal form it counts the summands
`0 → K[β] --(β^k)--> K[β] → 0` with source in tridegree `(s, q, a)` and `k > r`. -/
def torsionStepDim (C : GradedFreePolyComplex K) (r : ℕ) (s q a : ℤ) : ℕ :=
  Module.finrank K
    ((LinearMap.ker (C.cohomMulBeta (s + 1) q (a - 2)) ⊓
      (LinearMap.range (C.cohomMulBetaPow (s + 1) q (a - 2 - 2 * (r : ℤ)) r)).map
        (C.cohomCast (s + 1) q (by omega)).toLinearMap) :
      Submodule K (C.Cohom (s + 1) q (a - 2)))

/-! The next lemmas are linear algebra: isomorphisms that commute with given linear maps carry
their kernels and ranges to each other, and kernels and ranges of products of maps are
products. -/

section LinearAlgebra

variable {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Type*}
  [AddCommGroup A₁] [Module K A₁] [AddCommGroup B₁] [Module K B₁]
  [AddCommGroup C₁] [Module K C₁] [AddCommGroup D₁] [Module K D₁]
  [AddCommGroup A₂] [Module K A₂] [AddCommGroup B₂] [Module K B₂]
  [AddCommGroup C₂] [Module K C₂] [AddCommGroup D₂] [Module K D₂]

private theorem map_range_eq_of_comm (eA : A₁ ≃ₗ[K] A₂) (eB : B₁ ≃ₗ[K] B₂)
    {f₁ : A₁ →ₗ[K] B₁} {f₂ : A₂ →ₗ[K] B₂} (h : ∀ x, eB (f₁ x) = f₂ (eA x)) :
    (LinearMap.range f₁).map eB.toLinearMap = LinearMap.range f₂ := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨eA x, (h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨f₁ (eA.symm x), ⟨_, rfl⟩, by rw [h, LinearEquiv.apply_symm_apply]⟩

private theorem map_ker_eq_of_comm (eA : A₁ ≃ₗ[K] A₂) (eB : B₁ ≃ₗ[K] B₂)
    {f₁ : A₁ →ₗ[K] B₁} {f₂ : A₂ →ₗ[K] B₂} (h : ∀ x, eB (f₁ x) = f₂ (eA x)) :
    (LinearMap.ker f₁).map eA.toLinearMap = LinearMap.ker f₂ := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← h, hx, map_zero]
  · intro hy
    refine ⟨eA.symm y, eB.injective ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [h, LinearEquiv.apply_symm_apply, hy, map_zero]

/-- Isomorphisms that commute with `β`, `p` and `c` carry the submodule `ker β ⊓ c (range p)` to
the corresponding submodule. -/
private theorem map_ker_inf_map_range_eq (eA : A₁ ≃ₗ[K] A₂) (eB : B₁ ≃ₗ[K] B₂)
    (eC : C₁ ≃ₗ[K] C₂) (eD : D₁ ≃ₗ[K] D₂)
    {β₁ : B₁ →ₗ[K] C₁} {β₂ : B₂ →ₗ[K] C₂} (hβ : ∀ x, eC (β₁ x) = β₂ (eB x))
    {p₁ : A₁ →ₗ[K] D₁} {p₂ : A₂ →ₗ[K] D₂} (hp : ∀ x, eD (p₁ x) = p₂ (eA x))
    {c₁ : D₁ ≃ₗ[K] B₁} {c₂ : D₂ ≃ₗ[K] B₂} (hc : ∀ x, eB (c₁ x) = c₂ (eD x)) :
    (LinearMap.ker β₁ ⊓ (LinearMap.range p₁).map c₁.toLinearMap).map eB.toLinearMap =
      LinearMap.ker β₂ ⊓ (LinearMap.range p₂).map c₂.toLinearMap := by
  have h₁ : (LinearMap.range p₁).map c₁.toLinearMap = LinearMap.range (c₁.toLinearMap ∘ₗ p₁) :=
    (LinearMap.range_comp p₁ c₁.toLinearMap).symm
  have h₂ : (LinearMap.range p₂).map c₂.toLinearMap = LinearMap.range (c₂.toLinearMap ∘ₗ p₂) :=
    (LinearMap.range_comp p₂ c₂.toLinearMap).symm
  have hcp : ∀ x, eB ((c₁.toLinearMap ∘ₗ p₁) x) = (c₂.toLinearMap ∘ₗ p₂) (eA x) :=
    fun x => (hc (p₁ x)).trans (congrArg c₂ (hp x))
  rw [Submodule.map_inf _ eB.injective, map_ker_eq_of_comm eB eC hβ, h₁, h₂,
    map_range_eq_of_comm eA eB hcp]

private theorem range_eq_bot_of_subsingleton [Subsingleton A₁] (f : A₁ →ₗ[K] B₁) :
    LinearMap.range f = ⊥ := by
  have h0 : f = 0 := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rw [h0, LinearMap.range_zero]

private theorem finrank_range_prodMap [Module.Finite K B₁] [Module.Finite K B₂]
    (f₁ : A₁ →ₗ[K] B₁) (f₂ : A₂ →ₗ[K] B₂) :
    Module.finrank K (LinearMap.range (f₁.prodMap f₂)) =
      Module.finrank K (LinearMap.range f₁) + Module.finrank K (LinearMap.range f₂) := by
  rw [LinearMap.range_prodMap, ← Module.finrank_prod]
  exact (Submodule.prodEquiv _ _).finrank_eq

/-- The submodule `ker β ⊓ c (range p)` of a product, for products of maps, is the product of
the corresponding submodules of the factors. -/
private theorem finrank_ker_inf_map_range_prodMap [Module.Finite K B₁] [Module.Finite K B₂]
    (β₁ : B₁ →ₗ[K] C₁) (β₂ : B₂ →ₗ[K] C₂) (p₁ : A₁ →ₗ[K] D₁) (p₂ : A₂ →ₗ[K] D₂)
    (c₁ : D₁ ≃ₗ[K] B₁) (c₂ : D₂ ≃ₗ[K] B₂) :
    Module.finrank K
        ((LinearMap.ker (β₁.prodMap β₂) ⊓
          (LinearMap.range (p₁.prodMap p₂)).map (c₁.prodCongr c₂).toLinearMap) :
          Submodule K (B₁ × B₂)) =
      Module.finrank K
          ((LinearMap.ker β₁ ⊓ (LinearMap.range p₁).map c₁.toLinearMap) : Submodule K B₁) +
        Module.finrank K
          ((LinearMap.ker β₂ ⊓ (LinearMap.range p₂).map c₂.toLinearMap) : Submodule K B₂) := by
  have hprod : (LinearMap.ker (β₁.prodMap β₂) ⊓
        (LinearMap.range (p₁.prodMap p₂)).map (c₁.prodCongr c₂).toLinearMap) =
      Submodule.prod (LinearMap.ker β₁ ⊓ (LinearMap.range p₁).map c₁.toLinearMap)
        (LinearMap.ker β₂ ⊓ (LinearMap.range p₂).map c₂.toLinearMap) := by
    ext ⟨y₁, y₂⟩
    simp only [Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_map, LinearMap.mem_ker,
      LinearMap.mem_range]
    constructor
    · rintro ⟨hk, _, ⟨w, rfl⟩, hz⟩
      have hk' : β₁ y₁ = 0 ∧ β₂ y₂ = 0 := Prod.ext_iff.mp hk
      have hz' : c₁ (p₁ w.fst) = y₁ ∧ c₂ (p₂ w.snd) = y₂ := Prod.ext_iff.mp hz
      exact ⟨⟨hk'.left, p₁ w.fst, ⟨w.fst, rfl⟩, hz'.left⟩,
        ⟨hk'.right, p₂ w.snd, ⟨w.snd, rfl⟩, hz'.right⟩⟩
    · rintro ⟨⟨hk₁, _, ⟨w₁, rfl⟩, hz₁⟩, ⟨hk₂, _, ⟨w₂, rfl⟩, hz₂⟩⟩
      exact ⟨Prod.ext hk₁ hk₂, (p₁ w₁, p₂ w₂), ⟨(w₁, w₂), rfl⟩, Prod.ext hz₁ hz₂⟩
  rw [hprod, ← Module.finrank_prod]
  exact (Submodule.prodEquiv _ _).finrank_eq

end LinearAlgebra

/-- `freeDim` is invariant under homotopy equivalence. -/
theorem freeDim_eq_of_homotopyEquiv {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (s q a : ℤ) (M : ℕ) :
    freeDim C₁ s q a M = freeDim C₂ s q a M := by
  rw [freeDim, freeDim, ← map_range_eq_of_comm (e.cohomEquiv s q a)
    (e.cohomEquiv s q (a + 2 * (M : ℤ))) (e.cohomEquiv_cohomMulBetaPow s q a M)]
  exact (LinearEquiv.finrank_map_eq _ _).symm

/-- `torsionStepDim` is invariant under homotopy equivalence. -/
theorem torsionStepDim_eq_of_homotopyEquiv {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (r : ℕ) (s q a : ℤ) :
    torsionStepDim C₁ r s q a = torsionStepDim C₂ r s q a := by
  have hmap := map_ker_inf_map_range_eq (e.cohomEquiv (s + 1) q (a - 2 - 2 * (r : ℤ)))
    (e.cohomEquiv (s + 1) q (a - 2)) (e.cohomEquiv (s + 1) q (a - 2 + 2))
    (e.cohomEquiv (s + 1) q (a - 2 - 2 * (r : ℤ) + 2 * (r : ℤ)))
    (e.cohomEquiv_cohomMulBeta (s + 1) q (a - 2))
    (e.cohomEquiv_cohomMulBetaPow (s + 1) q (a - 2 - 2 * (r : ℤ)) r)
    (e.cohomEquiv_cohomCast (s + 1) q (by omega : a - 2 - 2 * (r : ℤ) + 2 * (r : ℤ) = a - 2))
  rw [torsionStepDim, torsionStepDim, ← hmap]
  exact (LinearEquiv.finrank_map_eq _ _).symm

/-! ### The homology of a direct sum -/

/-- The homogeneous elements of `C₁ ⊕ C₂` are the pairs of homogeneous elements of `C₁` and of
`C₂`. -/
def pieceDirectSumEquiv (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ) :
    (C₁.directSum C₂).Piece s q a ≃ₗ[K] C₁.Piece s q a × C₂.Piece s q a where
  toFun v := (fun b => v ⟨Sum.inl b.val, b.property⟩, fun b => v ⟨Sum.inr b.val, b.property⟩)
  invFun p b := match b with
    | ⟨Sum.inl b₁, hb⟩ => p.fst ⟨b₁, hb⟩
    | ⟨Sum.inr b₂, hb⟩ => p.snd ⟨b₂, hb⟩
  left_inv v := by
    funext ⟨b, hb⟩
    cases b <;> rfl
  right_inv p := by
    rcases p with ⟨v₁, v₂⟩
    rfl
  map_add' u v := rfl
  map_smul' c v := rfl

/-- The basis elements of `C₁ ⊕ C₂` with a monomial in a given tridegree are those of `C₁`
and those of `C₂`. -/
private def pieceIdxSumEquiv (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ) :
    C₁.PieceIdx s q a ⊕ C₂.PieceIdx s q a ≃ (C₁.directSum C₂).PieceIdx s q a where
  toFun := Sum.elim (fun x => ⟨Sum.inl x.val, x.property⟩) (fun x => ⟨Sum.inr x.val, x.property⟩)
  invFun := fun ⟨b, hb⟩ => match b with
    | Sum.inl b₁ => Sum.inl ⟨b₁, hb⟩
    | Sum.inr b₂ => Sum.inr ⟨b₂, hb⟩
  left_inv := fun x => by rcases x with ⟨b₁, hb⟩ | ⟨b₂, hb⟩ <;> rfl
  right_inv := fun ⟨b, hb⟩ => by cases b <;> rfl

private theorem sum_pieceIdx_directSum (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (f : (C₁.directSum C₂).PieceIdx s q a → K) :
    ∑ x, f x = (∑ x : C₁.PieceIdx s q a, f ⟨Sum.inl x.val, x.property⟩) +
      ∑ x : C₂.PieceIdx s q a, f ⟨Sum.inr x.val, x.property⟩ := by
  rw [← Equiv.sum_comp (pieceIdxSumEquiv C₁ C₂ s q a), Fintype.sum_sum_type]
  rfl

private theorem pieceEntry_directSum_inl_inr (C₁ C₂ : GradedFreePolyComplex K) (b₂ : C₁.Basis)
    (b₁ : C₂.Basis) : pieceEntry (C₁.directSum C₂).d (Sum.inl b₂) (Sum.inr b₁) = 0 := by
  dsimp only [pieceEntry, directSum]
  split_ifs <;> simp

private theorem pieceEntry_directSum_inr_inl (C₁ C₂ : GradedFreePolyComplex K) (b₂ : C₂.Basis)
    (b₁ : C₁.Basis) : pieceEntry (C₁.directSum C₂).d (Sum.inr b₂) (Sum.inl b₁) = 0 := by
  dsimp only [pieceEntry, directSum]
  split_ifs <;> simp

/-- The differential of `C₁ ⊕ C₂` on homogeneous elements is the product of the differentials
of `C₁` and of `C₂`. -/
private theorem pieceDirectSumEquiv_pieceLin_d (C₁ C₂ : GradedFreePolyComplex K)
    (s₂ s₁ q a : ℤ) (v : (C₁.directSum C₂).Piece s₁ q a) :
    pieceDirectSumEquiv C₁ C₂ s₂ q a (pieceLin (C₁.directSum C₂).d s₂ s₁ q a v) =
      (pieceLin C₁.d s₂ s₁ q a (pieceDirectSumEquiv C₁ C₂ s₁ q a v).fst,
       pieceLin C₂.d s₂ s₁ q a (pieceDirectSumEquiv C₁ C₂ s₁ q a v).snd) := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · -- The component at a basis element `b` of `C₁`: the entries from `C₂` to `b` vanish.
    change pieceLin (C₁.directSum C₂).d s₂ s₁ q a v ⟨Sum.inl b.val, b.property⟩ =
      pieceLin C₁.d s₂ s₁ q a (pieceDirectSumEquiv C₁ C₂ s₁ q a v).fst b
    rw [pieceLin_apply, pieceLin_apply, sum_pieceIdx_directSum]
    simp only [pieceEntry_directSum_inl_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  · -- The component at a basis element `b` of `C₂`: the entries from `C₁` to `b` vanish.
    change pieceLin (C₁.directSum C₂).d s₂ s₁ q a v ⟨Sum.inr b.val, b.property⟩ =
      pieceLin C₂.d s₂ s₁ q a (pieceDirectSumEquiv C₁ C₂ s₁ q a v).snd b
    rw [pieceLin_apply, pieceLin_apply, sum_pieceIdx_directSum]
    simp only [pieceEntry_directSum_inr_inl, zero_mul, Finset.sum_const_zero, zero_add]
    rfl

/-- The differential of `C₁ ⊕ C₂` on homogeneous elements is the product of the differentials
of `C₁` and of `C₂`. -/
theorem pieceDirectSumEquiv_pieceD (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (v : (C₁.directSum C₂).Piece s q a) :
    pieceDirectSumEquiv C₁ C₂ (s + 1) q a ((C₁.directSum C₂).pieceD s q a v) =
      (C₁.pieceD s q a (pieceDirectSumEquiv C₁ C₂ s q a v).fst,
       C₂.pieceD s q a (pieceDirectSumEquiv C₁ C₂ s q a v).snd) :=
  pieceDirectSumEquiv_pieceLin_d C₁ C₂ (s + 1) s q a v

/-- The incoming differential of `C₁ ⊕ C₂` on homogeneous elements is the product of the
incoming differentials of `C₁` and of `C₂`. -/
theorem pieceDirectSumEquiv_pieceDPrev (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (v : (C₁.directSum C₂).Piece (s - 1) q a) :
    pieceDirectSumEquiv C₁ C₂ s q a ((C₁.directSum C₂).pieceDPrev s q a v) =
      (C₁.pieceDPrev s q a (pieceDirectSumEquiv C₁ C₂ (s - 1) q a v).fst,
       C₂.pieceDPrev s q a (pieceDirectSumEquiv C₁ C₂ (s - 1) q a v).snd) :=
  pieceDirectSumEquiv_pieceLin_d C₁ C₂ s (s - 1) q a v

/-- Multiplication by `β` on the homogeneous elements of `C₁ ⊕ C₂` is the product of the
multiplications by `β` on `C₁` and on `C₂`. -/
theorem pieceDirectSumEquiv_pieceMulBeta (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (v : (C₁.directSum C₂).Piece s q a) :
    pieceDirectSumEquiv C₁ C₂ s q (a + 2) ((C₁.directSum C₂).pieceMulBeta s q a v) =
      (C₁.pieceMulBeta s q a (pieceDirectSumEquiv C₁ C₂ s q a v).fst,
       C₂.pieceMulBeta s q a (pieceDirectSumEquiv C₁ C₂ s q a v).snd) := by
  rfl

/-- The homology of `C₁ ⊕ C₂` in each tridegree is the product of the homologies of `C₁` and of
`C₂`. -/
def cohomDirectSumEquiv (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ) :
    (C₁.directSum C₂).Cohom s q a ≃ₗ[K] C₁.Cohom s q a × C₂.Cohom s q a := by
  have hcyc : ∀ v : (C₁.directSum C₂).Piece s q a,
      v ∈ (C₁.directSum C₂).Cycles s q a ↔
        (pieceDirectSumEquiv C₁ C₂ s q a v).fst ∈ C₁.Cycles s q a ∧
        (pieceDirectSumEquiv C₁ C₂ s q a v).snd ∈ C₂.Cycles s q a := by
    intro v
    simp only [Cycles, LinearMap.mem_ker]
    constructor
    · intro hv
      have h := pieceDirectSumEquiv_pieceD C₁ C₂ s q a v
      rw [hv, map_zero] at h
      exact Prod.ext_iff.mp h.symm
    · rintro ⟨h1, h2⟩
      apply (pieceDirectSumEquiv C₁ C₂ (s + 1) q a).injective
      rw [pieceDirectSumEquiv_pieceD, h1, h2, map_zero]
      rfl
  let cycEquiv : (C₁.directSum C₂).Cycles s q a ≃ₗ[K] C₁.Cycles s q a × C₂.Cycles s q a :=
    { toFun := fun v =>
        (⟨(pieceDirectSumEquiv C₁ C₂ s q a v.val).fst, ((hcyc v.val).mp v.property).left⟩,
         ⟨(pieceDirectSumEquiv C₁ C₂ s q a v.val).snd, ((hcyc v.val).mp v.property).right⟩)
      invFun := fun p =>
        ⟨(pieceDirectSumEquiv C₁ C₂ s q a).symm (p.fst.val, p.snd.val),
          (hcyc _).mpr (by simp [p.fst.property, p.snd.property])⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun ⟨p₁, p₂⟩ => by ext <;> simp
      map_add' := fun u v => rfl
      map_smul' := fun c v => rfl }
  have hbnd : ∀ v : (C₁.directSum C₂).Cycles s q a,
      v ∈ (C₁.directSum C₂).BoundariesInCycles s q a ↔
        (cycEquiv v).fst ∈ C₁.BoundariesInCycles s q a ∧
        (cycEquiv v).snd ∈ C₂.BoundariesInCycles s q a := by
    intro v
    simp only [BoundariesInCycles, Submodule.mem_comap, LinearMap.mem_range, Submodule.coe_subtype]
    constructor
    · rintro ⟨u, hu⟩
      have h := pieceDirectSumEquiv_pieceDPrev C₁ C₂ s q a u
      rw [hu] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      exact ⟨⟨(pieceDirectSumEquiv C₁ C₂ (s - 1) q a u).fst, h1.symm⟩,
             ⟨(pieceDirectSumEquiv C₁ C₂ (s - 1) q a u).snd, h2.symm⟩⟩
    · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
      refine ⟨(pieceDirectSumEquiv C₁ C₂ (s - 1) q a).symm (u₁, u₂), ?_⟩
      apply (pieceDirectSumEquiv C₁ C₂ s q a).injective
      rw [pieceDirectSumEquiv_pieceDPrev]
      simp only [LinearEquiv.apply_symm_apply, hu₁, hu₂]
      rfl
  let quotProd : ((C₁.Cycles s q a × C₂.Cycles s q a) ⧸
      Submodule.prod (C₁.BoundariesInCycles s q a) (C₂.BoundariesInCycles s q a)) ≃ₗ[K]
      (C₁.Cohom s q a × C₂.Cohom s q a) :=
    quotProdEquivProdQuot (C₁.BoundariesInCycles s q a) (C₂.BoundariesInCycles s q a)
  refine (Submodule.quotEquivOfEq _ _ (rfl : _ = _) ≪≫ₗ
    Submodule.Quotient.equiv _ _ cycEquiv ?_).trans quotProd
  ext ⟨p₁, p₂⟩
  simp only [Submodule.mem_map, Submodule.mem_prod]
  constructor
  · rintro ⟨v, hv, hEq⟩
    have h1 := (hbnd v).mp hv
    rw [show cycEquiv v = (p₁, p₂) from hEq] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨cycEquiv.symm (p₁, p₂), ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [hbnd]
    simpa using And.intro h1 h2

/-- The splitting of the homology of a direct sum is compatible with the identification of
equal annular degrees. -/
theorem cohomDirectSumEquiv_cohomCast (C₁ C₂ : GradedFreePolyComplex K) (s q : ℤ)
    {a₁ a₂ : ℤ} (h : a₁ = a₂) (x : (C₁.directSum C₂).Cohom s q a₁) :
    cohomDirectSumEquiv C₁ C₂ s q a₂ ((C₁.directSum C₂).cohomCast s q h x) =
      (C₁.cohomCast s q h (cohomDirectSumEquiv C₁ C₂ s q a₁ x).fst,
       C₂.cohomCast s q h (cohomDirectSumEquiv C₁ C₂ s q a₁ x).snd) := by
  subst h
  rfl

/-- The splitting of the homology of a direct sum commutes with multiplication by `β`. -/
theorem cohomDirectSumEquiv_cohomMulBeta (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ)
    (x : (C₁.directSum C₂).Cohom s q a) :
    cohomDirectSumEquiv C₁ C₂ s q (a + 2) ((C₁.directSum C₂).cohomMulBeta s q a x) =
      (C₁.cohomMulBeta s q a (cohomDirectSumEquiv C₁ C₂ s q a x).fst,
       C₂.cohomMulBeta s q a (cohomDirectSumEquiv C₁ C₂ s q a x).snd) := by
  induction x using Quotient.inductionOn' with
  | h v => rfl

/-- The splitting of the homology of a direct sum commutes with multiplication by `β^r`. -/
theorem cohomDirectSumEquiv_cohomMulBetaPow (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ) (r : ℕ)
    (x : (C₁.directSum C₂).Cohom s q a) :
    cohomDirectSumEquiv C₁ C₂ s q (a + 2 * (r : ℤ))
        ((C₁.directSum C₂).cohomMulBetaPow s q a r x) =
      (C₁.cohomMulBetaPow s q a r (cohomDirectSumEquiv C₁ C₂ s q a x).fst,
       C₂.cohomMulBetaPow s q a r (cohomDirectSumEquiv C₁ C₂ s q a x).snd) := by
  induction r with
  | zero =>
    exact cohomDirectSumEquiv_cohomCast C₁ C₂ s q (by omega) x
  | succ r ih =>
    have h1 := cohomDirectSumEquiv_cohomMulBeta C₁ C₂ s q (a + 2 * (r : ℤ))
      ((C₁.directSum C₂).cohomMulBetaPow s q a r x)
    dsimp only [cohomMulBetaPow, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [cohomDirectSumEquiv_cohomCast C₁ C₂ s q (by omega), h1, ih]

/-- `freeDim` is additive in direct sums. -/
theorem freeDim_directSum (C₁ C₂ : GradedFreePolyComplex K) (s q a : ℤ) (M : ℕ) :
    freeDim (C₁.directSum C₂) s q a M = freeDim C₁ s q a M + freeDim C₂ s q a M := by
  have hmap := map_range_eq_of_comm (cohomDirectSumEquiv C₁ C₂ s q a)
    (cohomDirectSumEquiv C₁ C₂ s q (a + 2 * (M : ℤ)))
    (f₂ := (C₁.cohomMulBetaPow s q a M).prodMap (C₂.cohomMulBetaPow s q a M))
    (cohomDirectSumEquiv_cohomMulBetaPow C₁ C₂ s q a M)
  rw [freeDim, freeDim, freeDim, ← finrank_range_prodMap, ← hmap]
  exact (LinearEquiv.finrank_map_eq _ _).symm

/-- `torsionStepDim` is additive in direct sums. -/
theorem torsionStepDim_directSum (C₁ C₂ : GradedFreePolyComplex K) (r : ℕ) (s q a : ℤ) :
    torsionStepDim (C₁.directSum C₂) r s q a =
      torsionStepDim C₁ r s q a + torsionStepDim C₂ r s q a := by
  have ha : a - 2 - 2 * (r : ℤ) + 2 * (r : ℤ) = a - 2 := by omega
  have hmap := map_ker_inf_map_range_eq
    (cohomDirectSumEquiv C₁ C₂ (s + 1) q (a - 2 - 2 * (r : ℤ)))
    (cohomDirectSumEquiv C₁ C₂ (s + 1) q (a - 2))
    (cohomDirectSumEquiv C₁ C₂ (s + 1) q (a - 2 + 2))
    (cohomDirectSumEquiv C₁ C₂ (s + 1) q (a - 2 - 2 * (r : ℤ) + 2 * (r : ℤ)))
    (β₂ := (C₁.cohomMulBeta (s + 1) q (a - 2)).prodMap (C₂.cohomMulBeta (s + 1) q (a - 2)))
    (cohomDirectSumEquiv_cohomMulBeta C₁ C₂ (s + 1) q (a - 2))
    (p₂ := (C₁.cohomMulBetaPow (s + 1) q (a - 2 - 2 * (r : ℤ)) r).prodMap
      (C₂.cohomMulBetaPow (s + 1) q (a - 2 - 2 * (r : ℤ)) r))
    (cohomDirectSumEquiv_cohomMulBetaPow C₁ C₂ (s + 1) q (a - 2 - 2 * (r : ℤ)) r)
    (c₂ := (C₁.cohomCast (s + 1) q ha).prodCongr (C₂.cohomCast (s + 1) q ha))
    (cohomDirectSumEquiv_cohomCast C₁ C₂ (s + 1) q ha)
  rw [torsionStepDim, torsionStepDim, torsionStepDim, ← finrank_ker_inf_map_range_prodMap,
    ← hmap]
  exact (LinearEquiv.finrank_map_eq _ _).symm

/-! ### Complexes with no homogeneous elements in a tridegree -/

/-- If `C` has no homogeneous elements of tridegree `(s, q, a)`, its homology there is zero. -/
theorem subsingleton_cohom_of_isEmpty_pieceIdx (C : GradedFreePolyComplex K) (s q a : ℤ)
    (h : IsEmpty (C.PieceIdx s q a)) : Subsingleton (C.Cohom s q a) := by
  have : Subsingleton (C.Piece s q a) := inferInstance
  have : Subsingleton (C.Cycles s q a) := inferInstance
  exact subsingleton_quotient_of_subsingleton _

/-- `freeDim` vanishes where the homology in the target tridegree of `β^M` is zero. -/
theorem freeDim_eq_zero_of_subsingleton (C : GradedFreePolyComplex K) (s q a : ℤ) (M : ℕ)
    (h : Subsingleton (C.Cohom s q (a + 2 * (M : ℤ)))) : freeDim C s q a M = 0 := by
  rw [freeDim]
  exact Module.finrank_zero_of_subsingleton

/-- `torsionStepDim` vanishes where the homology in tridegree `(s + 1, q, a - 2)` is zero. -/
theorem torsionStepDim_eq_zero_of_subsingleton (C : GradedFreePolyComplex K) (r : ℕ)
    (s q a : ℤ) (h : Subsingleton (C.Cohom (s + 1) q (a - 2))) :
    torsionStepDim C r s q a = 0 := by
  rw [torsionStepDim]
  exact Module.finrank_zero_of_subsingleton

/-- The zero complex contributes nothing to `freeDim`. -/
theorem freeDim_zeroComplex (s q a : ℤ) (M : ℕ) :
    freeDim (zeroComplex (K := K)) s q a M = 0 :=
  freeDim_eq_zero_of_subsingleton _ s q a M
    (subsingleton_cohom_of_isEmpty_pieceIdx _ _ _ _ ⟨fun x => PEmpty.elim x.val⟩)

/-- The zero complex contributes nothing to `torsionStepDim`. -/
theorem torsionStepDim_zeroComplex (r : ℕ) (s q a : ℤ) :
    torsionStepDim (zeroComplex (K := K)) r s q a = 0 :=
  torsionStepDim_eq_zero_of_subsingleton _ r s q a
    (subsingleton_cohom_of_isEmpty_pieceIdx _ _ _ _ ⟨fun x => PEmpty.elim x.val⟩)

/-! ### Homology in a tridegree with empty neighbours

If `C` has no homogeneous elements of tridegrees `(s - 1, q, a)` and `(s + 1, q, a)`, then every
homogeneous element of tridegree `(s, q, a)` is a cycle and none is a boundary, so the homology
in that tridegree is the space of homogeneous elements. This applies to both kinds of elementary
summand. -/

private theorem cycles_eq_top_of_isEmpty (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hnext : IsEmpty (C.PieceIdx (s + 1) q a)) : C.Cycles s q a = ⊤ := by
  rw [Cycles, LinearMap.ker_eq_top]
  exact LinearMap.ext fun v => funext fun x => hnext.elim x

private theorem boundariesInCycles_eq_bot_of_isEmpty (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hprev : IsEmpty (C.PieceIdx (s - 1) q a)) : C.BoundariesInCycles s q a = ⊥ := by
  rw [BoundariesInCycles, range_eq_bot_of_subsingleton, Submodule.comap_bot,
    Submodule.ker_subtype]

/-- The homology in a tridegree with empty neighbours is the space of homogeneous elements. -/
private def cohomEquivPiece (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hprev : IsEmpty (C.PieceIdx (s - 1) q a)) (hnext : IsEmpty (C.PieceIdx (s + 1) q a)) :
    C.Cohom s q a ≃ₗ[K] C.Piece s q a :=
  (Submodule.quotEquivOfEqBot _ (C.boundariesInCycles_eq_bot_of_isEmpty s q a hprev)).trans
    ((LinearEquiv.ofEq _ _ (C.cycles_eq_top_of_isEmpty s q a hnext)).trans Submodule.topEquiv)

/-- Under `cohomEquivPiece`, multiplication by `β` on homology is multiplication by `β` on
homogeneous elements. -/
private theorem cohomEquivPiece_cohomMulBeta (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hprev : IsEmpty (C.PieceIdx (s - 1) q a)) (hnext : IsEmpty (C.PieceIdx (s + 1) q a))
    (hprev' : IsEmpty (C.PieceIdx (s - 1) q (a + 2)))
    (hnext' : IsEmpty (C.PieceIdx (s + 1) q (a + 2))) (x : C.Cohom s q a) :
    C.cohomEquivPiece s q (a + 2) hprev' hnext' (C.cohomMulBeta s q a x) =
      C.pieceMulBeta s q a (C.cohomEquivPiece s q a hprev hnext x) := by
  induction x using Quotient.inductionOn' with
  | h y => rfl

/-- Between tridegrees with empty neighbours, multiplication by `β` on homology is injective. -/
private theorem cohomMulBeta_injective_of_isEmpty (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hprev : IsEmpty (C.PieceIdx (s - 1) q a)) (hnext : IsEmpty (C.PieceIdx (s + 1) q a))
    (hprev' : IsEmpty (C.PieceIdx (s - 1) q (a + 2)))
    (hnext' : IsEmpty (C.PieceIdx (s + 1) q (a + 2))) :
    Function.Injective (C.cohomMulBeta s q a) := by
  intro x y h
  apply (C.cohomEquivPiece s q a hprev hnext).injective
  apply C.pieceMulBeta_injective s q a
  rw [← C.cohomEquivPiece_cohomMulBeta s q a hprev hnext hprev' hnext',
    ← C.cohomEquivPiece_cohomMulBeta s q a hprev hnext hprev' hnext', h]

/-- Between tridegrees with empty neighbours, multiplication by `β` on homology is surjective
if every monomial of the target tridegree is divisible by `β`. -/
private theorem cohomMulBeta_surjective_of_isEmpty (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hprev : IsEmpty (C.PieceIdx (s - 1) q a)) (hnext : IsEmpty (C.PieceIdx (s + 1) q a))
    (hprev' : IsEmpty (C.PieceIdx (s - 1) q (a + 2)))
    (hnext' : IsEmpty (C.PieceIdx (s + 1) q (a + 2)))
    (hdiv : ∀ b : C.PieceIdx s q (a + 2), C.aDeg b.val ≤ a) :
    Function.Surjective (C.cohomMulBeta s q a) := by
  intro y
  obtain ⟨v, hv⟩ := C.pieceMulBeta_surjective s q a hdiv
    (C.cohomEquivPiece s q (a + 2) hprev' hnext' y)
  refine ⟨(C.cohomEquivPiece s q a hprev hnext).symm v,
    (C.cohomEquivPiece s q (a + 2) hprev' hnext').injective ?_⟩
  rw [C.cohomEquivPiece_cohomMulBeta s q a hprev hnext hprev' hnext',
    LinearEquiv.apply_symm_apply, hv]

/-- The homology in a tridegree with empty neighbours and a single monomial is
one-dimensional. -/
private theorem finrank_cohom_of_unique (C : GradedFreePolyComplex K) (s q a : ℤ)
    (hprev : IsEmpty (C.PieceIdx (s - 1) q a)) (hnext : IsEmpty (C.PieceIdx (s + 1) q a))
    [Unique (C.PieceIdx s q a)] : Module.finrank K (C.Cohom s q a) = 1 := by
  rw [(C.cohomEquivPiece s q a hprev hnext).finrank_eq,
    (LinearEquiv.funUnique (C.PieceIdx s q a) K K).finrank_eq, Module.finrank_self]

/-- Multiplication by `β^r` on homology is surjective if each of the `r` multiplications by `β`
is. -/
private theorem cohomMulBetaPow_surjective (C : GradedFreePolyComplex K) (s q a : ℤ) (r : ℕ)
    (h : ∀ i : ℕ, i < r → Function.Surjective (C.cohomMulBeta s q (a + 2 * (i : ℤ)))) :
    Function.Surjective (C.cohomMulBetaPow s q a r) := by
  induction r with
  | zero => exact (C.cohomCast s q _).surjective
  | succ r ih =>
    exact ((C.cohomCast s q _).surjective.comp (h r (Nat.lt_succ_self r))).comp
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

/-! ### The summand `0 → K[β] → 0`

Its homology is the free module `K[β]` on a generator in tridegree `(s₀, q₀, a₀)`: it is
one-dimensional in the tridegrees `(s₀, q₀, a₀ + 2 d)` with `d ≥ 0` and zero elsewhere, and
multiplication by `β` is injective. -/

private theorem isEmpty_pieceIdx_elemZero (s₀ q₀ a₀ : ℤ) {s : ℤ} (hs : s ≠ s₀) (q a : ℤ) :
    IsEmpty ((elemZero (K := K) s₀ q₀ a₀).PieceIdx s q a) :=
  ⟨fun b => hs b.property.left.symm⟩

@[instance_reducible]
private def uniquePieceIdxElemZero (s₀ q₀ a₀ s q a : ℤ)
    (h : s = s₀ ∧ q = q₀ ∧ a₀ ≤ a ∧ 2 ∣ (a - a₀)) :
    Unique ((elemZero (K := K) s₀ q₀ a₀).PieceIdx s q a) where
  default := ⟨(), h.left.symm, h.right.left.symm, h.right.right⟩
  uniq := fun _ => Subtype.ext rfl

private theorem finrank_cohom_elemZero (s₀ q₀ a₀ s q a : ℤ)
    (h : s = s₀ ∧ q = q₀ ∧ a₀ ≤ a ∧ 2 ∣ (a - a₀)) :
    Module.finrank K ((elemZero (K := K) s₀ q₀ a₀).Cohom s q a) = 1 := by
  have := uniquePieceIdxElemZero (K := K) s₀ q₀ a₀ s q a h
  exact finrank_cohom_of_unique _ s q a
    (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q a)
    (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q a)

private theorem cohomMulBeta_injective_elemZero (s₀ q₀ a₀ s q a : ℤ) :
    Function.Injective ((elemZero (K := K) s₀ q₀ a₀).cohomMulBeta s q a) := by
  by_cases hs : s = s₀
  · exact cohomMulBeta_injective_of_isEmpty _ s q a
      (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q a)
      (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q a)
      (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q (a + 2))
      (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q (a + 2))
  · have := subsingleton_cohom_of_isEmpty_pieceIdx (elemZero (K := K) s₀ q₀ a₀) s q a
      (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ hs q a)
    exact Function.injective_of_subsingleton _

private theorem cohomMulBeta_surjective_elemZero (s₀ q₀ a₀ s q a : ℤ) (hs : s = s₀)
    (ha : a₀ ≤ a) : Function.Surjective ((elemZero (K := K) s₀ q₀ a₀).cohomMulBeta s q a) :=
  cohomMulBeta_surjective_of_isEmpty _ s q a
    (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q a)
    (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q a)
    (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q (a + 2))
    (isEmpty_pieceIdx_elemZero s₀ q₀ a₀ (by omega) q (a + 2)) fun _ => ha

/-- For `0 → K[β] → 0` in tridegree `(s₀, q₀, a₀)`, `freeDim` is `1` in the tridegrees
`(s₀, q₀, a₀ + 2 d)` with `d ≥ 0`, and `0` elsewhere. -/
theorem freeDim_elemZero (s₀ q₀ a₀ s q a : ℤ) (M : ℕ) :
    freeDim (elemZero (K := K) s₀ q₀ a₀) s q a M =
      if s = s₀ ∧ q = q₀ ∧ a₀ ≤ a ∧ 2 ∣ (a - a₀) then 1 else 0 := by
  rw [freeDim]
  split_ifs with h
  · -- Multiplication by `β^M` is surjective onto a one-dimensional space.
    have hsurj : Function.Surjective ((elemZero (K := K) s₀ q₀ a₀).cohomMulBetaPow s q a M) :=
      cohomMulBetaPow_surjective _ s q a M fun i _ =>
        cohomMulBeta_surjective_elemZero s₀ q₀ a₀ s q _ h.left (by omega)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    exact finrank_cohom_elemZero s₀ q₀ a₀ s q _ ⟨h.left, h.right.left, by omega, by omega⟩
  · -- The homology in tridegree `(s, q, a)` is zero.
    have := subsingleton_cohom_of_isEmpty_pieceIdx (elemZero (K := K) s₀ q₀ a₀) s q a
      ⟨fun b => h ⟨b.property.left.symm, b.property.right.left.symm, b.property.right.right⟩⟩
    rw [range_eq_bot_of_subsingleton, finrank_bot]

/-- The summand `0 → K[β] → 0` contributes nothing to `torsionStepDim`, because `β` acts
injectively on its homology. -/
theorem torsionStepDim_elemZero (s₀ q₀ a₀ : ℤ) (r : ℕ) (s q a : ℤ) :
    torsionStepDim (elemZero (K := K) s₀ q₀ a₀) r s q a = 0 := by
  rw [torsionStepDim, LinearMap.ker_eq_bot.mpr (cohomMulBeta_injective_elemZero s₀ q₀ a₀ _ _ _),
    bot_inf_eq, finrank_bot]

/-! ### The summand `0 → K[β] --(β^k)--> K[β] → 0`

With source in tridegree `(s₀, q₀, a₀)`, its homology is the torsion module `K[β]/(β^k)` on a
generator in tridegree `(s₀ + 1, q₀, a₀ - 2 k)`: it is one-dimensional in the tridegrees
`(s₀ + 1, q₀, a)` with `a₀ - 2 k ≤ a < a₀` and `a₀ - a` even, and zero elsewhere. -/

private theorem elemStep_pieceEntry_true_false (s₀ q₀ a₀ : ℤ) (k : ℕ) :
    pieceEntry (elemStep (K := K) s₀ q₀ a₀ k).d true false = 1 := by
  dsimp only [pieceEntry, elemStep, Matrix.of_apply]
  simp only [Bool.cond_true, Bool.cond_false, and_self, ↓reduceIte]
  have hcond : a₀ - 2 * (k : ℤ) ≤ a₀ ∧ 2 ∣ (a₀ - (a₀ - 2 * (k : ℤ))) :=
    ⟨by omega, ⟨k, by omega⟩⟩
  have hsub : ((a₀ - (a₀ - 2 * (k : ℤ))) / 2).toNat = k := by omega
  simp only [hcond, and_self, ↓reduceIte, hsub, Polynomial.coeff_X_pow_self]

/-- The differential of `0 → K[β] --(β^k)--> K[β] → 0` on homogeneous elements sends the
coefficient of the source monomial `x` to the coefficient of the target monomial `y`. -/
private theorem pieceLin_elemStep_true (s₀ q₀ a₀ : ℤ) (k : ℕ) {s₂ s₁ q a : ℤ}
    (x : (elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s₁ q a) (hx : x.val = false)
    (y : (elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s₂ q a) (hy : y.val = true)
    (w : (elemStep (K := K) s₀ q₀ a₀ k).Piece s₁ q a) :
    pieceLin (elemStep (K := K) s₀ q₀ a₀ k).d s₂ s₁ q a w y = w x := by
  obtain ⟨b, hb⟩ := x
  obtain ⟨c, hc⟩ := y
  obtain rfl : b = false := hx
  obtain rfl : c = true := hy
  rw [pieceLin_apply, Fintype.sum_eq_single ⟨false, hb⟩, elemStep_pieceEntry_true_false, one_mul]
  rintro ⟨b', hb'⟩ hne
  cases b' with
  | false => exact (hne rfl).elim
  | true =>
    have h₁ : s₀ + 1 = s₁ := hb'.left
    have h₂ : s₀ = s₁ := hb.left
    omega

/-- The differential of `0 → K[β] --(β^k)--> K[β] → 0` is injective, so there are no nonzero
cycles in homological degree `s₀`. -/
private theorem cycles_elemStep_eq_bot (s₀ q₀ a₀ : ℤ) (k : ℕ) (q a : ℤ) :
    (elemStep (K := K) s₀ q₀ a₀ k).Cycles s₀ q a = ⊥ := by
  rw [Cycles, LinearMap.ker_eq_bot']
  intro w hw
  funext ⟨b, hb⟩
  cases b with
  | true =>
    have hs : s₀ + 1 = s₀ := hb.left
    omega
  | false =>
    have hq : q₀ = q := hb.right.left
    have hle : a₀ ≤ a := hb.right.right.left
    have hdvd : 2 ∣ a - a₀ := hb.right.right.right
    exact (pieceLin_elemStep_true s₀ q₀ a₀ k ⟨false, hb⟩ rfl
      ⟨true, rfl, hq, (by omega : a₀ - 2 * (k : ℤ) ≤ a),
        (by omega : (2 : ℤ) ∣ a - (a₀ - 2 * (k : ℤ)))⟩ rfl w).symm.trans (congrFun hw _)

/-- In `0 → K[β] --(β^k)--> K[β] → 0`, a multiple `β^j` of the target generator with `j ≥ k`
is a boundary. Here `y` is the monomial and `a₀ ≤ a` expresses `j ≥ k`. -/
private theorem boundariesInCycles_elemStep_eq_top (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ)
    (y : (elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s q a) (hy : y.val = true) (ha : a₀ ≤ a) :
    (elemStep (K := K) s₀ q₀ a₀ k).BoundariesInCycles s q a = ⊤ := by
  obtain ⟨b, hb⟩ := y
  obtain rfl : b = true := hy
  have hs : s₀ + 1 = s := hb.left
  have hq : q₀ = q := hb.right.left
  have hdvd : 2 ∣ a - (a₀ - 2 * (k : ℤ)) := hb.right.right.right
  rw [eq_top_iff]
  intro v _
  rw [BoundariesInCycles, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
  refine ⟨fun _ => v.val ⟨true, hb⟩, funext fun ⟨c, hc⟩ => ?_⟩
  cases c with
  | false =>
    have hs' : s₀ = s := hc.left
    omega
  | true =>
    exact pieceLin_elemStep_true s₀ q₀ a₀ k
      ⟨false, (by omega : s₀ = s - 1), hq, ha, (by omega : (2 : ℤ) ∣ a - a₀)⟩ rfl
      ⟨true, hc⟩ rfl _

/-- The homology of `0 → K[β] --(β^k)--> K[β] → 0` is zero outside the tridegrees
`(s₀ + 1, q₀, a)` with `a₀ - 2 k ≤ a < a₀` and `a₀ - a` even. -/
private theorem subsingleton_cohom_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ)
    (h : ¬(s = s₀ + 1 ∧ q = q₀ ∧ a₀ - 2 * (k : ℤ) ≤ a ∧ a < a₀ ∧ 2 ∣ (a₀ - a))) :
    Subsingleton ((elemStep (K := K) s₀ q₀ a₀ k).Cohom s q a) := by
  by_cases hs : s = s₀
  · subst hs
    have : Subsingleton ((elemStep (K := K) s q₀ a₀ k).Cycles s q a) := by
      rw [cycles_elemStep_eq_bot]
      infer_instance
    exact subsingleton_quotient_of_subsingleton _
  · by_cases hempty : IsEmpty ((elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s q a)
    · exact subsingleton_cohom_of_isEmpty_pieceIdx _ s q a hempty
    · obtain ⟨⟨b, hb⟩⟩ := not_isEmpty_iff.mp hempty
      cases b with
      | false => exact (hs hb.left.symm).elim
      | true =>
        -- The monomial has annular degree at least `a₀`, so it is a boundary.
        have hs₁ : s₀ + 1 = s := hb.left
        have hq : q₀ = q := hb.right.left
        have hle : a₀ - 2 * (k : ℤ) ≤ a := hb.right.right.left
        have hdvd : 2 ∣ a - (a₀ - 2 * (k : ℤ)) := hb.right.right.right
        exact Submodule.Quotient.subsingleton_iff.mpr
          (boundariesInCycles_elemStep_eq_top s₀ q₀ a₀ k s q a ⟨true, hb⟩ rfl (by omega))

private theorem isEmpty_pieceIdx_elemStep_of_ne (s₀ q₀ a₀ : ℤ) (k : ℕ) {s : ℤ} (hs : s ≠ s₀)
    (hs1 : s ≠ s₀ + 1) (q a : ℤ) : IsEmpty ((elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s q a) :=
  ⟨fun ⟨b, hb⟩ => by
    cases b with
    | false => exact hs hb.left.symm
    | true => exact hs1 hb.left.symm⟩

private theorem isEmpty_pieceIdx_elemStep_of_lt (s₀ q₀ a₀ : ℤ) (k : ℕ) {s : ℤ}
    (hs1 : s ≠ s₀ + 1) (q : ℤ) {a : ℤ} (ha : a < a₀) :
    IsEmpty ((elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s q a) :=
  ⟨fun ⟨b, hb⟩ => by
    cases b with
    | false =>
      have hle : a₀ ≤ a := hb.right.right.left
      omega
    | true => exact hs1 hb.left.symm⟩

@[instance_reducible]
private def uniquePieceIdxElemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ)
    (h : s = s₀ + 1 ∧ q = q₀ ∧ a₀ - 2 * (k : ℤ) ≤ a ∧ a < a₀ ∧ 2 ∣ (a₀ - a)) :
    Unique ((elemStep (K := K) s₀ q₀ a₀ k).PieceIdx s q a) where
  default := ⟨true, h.left.symm, h.right.left.symm, h.right.right.left,
    (by omega : (2 : ℤ) ∣ a - (a₀ - 2 * (k : ℤ)))⟩
  uniq := fun ⟨b, hb⟩ => by
    cases b with
    | false =>
      have hs : s₀ = s := hb.left
      omega
    | true => rfl

private theorem finrank_cohom_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ)
    (h : s = s₀ + 1 ∧ q = q₀ ∧ a₀ - 2 * (k : ℤ) ≤ a ∧ a < a₀ ∧ 2 ∣ (a₀ - a)) :
    Module.finrank K ((elemStep (K := K) s₀ q₀ a₀ k).Cohom s q a) = 1 := by
  have := uniquePieceIdxElemStep (K := K) s₀ q₀ a₀ k s q a h
  exact finrank_cohom_of_unique _ s q a
    (isEmpty_pieceIdx_elemStep_of_lt s₀ q₀ a₀ k (by omega) q h.right.right.right.left)
    (isEmpty_pieceIdx_elemStep_of_ne s₀ q₀ a₀ k (by omega) (by omega) q a)

/-- Multiplication by `β` on the homology of `0 → K[β] --(β^k)--> K[β] → 0` is injective below
the top annular degree `a₀ - 2`. -/
private theorem cohomMulBeta_injective_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ)
    (hs : s = s₀ + 1) (ha : a + 2 < a₀) :
    Function.Injective ((elemStep (K := K) s₀ q₀ a₀ k).cohomMulBeta s q a) :=
  cohomMulBeta_injective_of_isEmpty _ s q a
    (isEmpty_pieceIdx_elemStep_of_lt s₀ q₀ a₀ k (by omega) q (by omega))
    (isEmpty_pieceIdx_elemStep_of_ne s₀ q₀ a₀ k (by omega) (by omega) q a)
    (isEmpty_pieceIdx_elemStep_of_lt s₀ q₀ a₀ k (by omega) q ha)
    (isEmpty_pieceIdx_elemStep_of_ne s₀ q₀ a₀ k (by omega) (by omega) q (a + 2))

/-- Multiplication by `β` on the homology of `0 → K[β] --(β^k)--> K[β] → 0` is surjective
between annular degrees `a` and `a + 2` in the range `a₀ - 2 k ≤ a` and `a + 2 < a₀`. -/
private theorem cohomMulBeta_surjective_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ)
    (hs : s = s₀ + 1) (hle : a₀ - 2 * (k : ℤ) ≤ a) (ha : a + 2 < a₀) :
    Function.Surjective ((elemStep (K := K) s₀ q₀ a₀ k).cohomMulBeta s q a) :=
  cohomMulBeta_surjective_of_isEmpty _ s q a
    (isEmpty_pieceIdx_elemStep_of_lt s₀ q₀ a₀ k (by omega) q (by omega))
    (isEmpty_pieceIdx_elemStep_of_ne s₀ q₀ a₀ k (by omega) (by omega) q a)
    (isEmpty_pieceIdx_elemStep_of_lt s₀ q₀ a₀ k (by omega) q ha)
    (isEmpty_pieceIdx_elemStep_of_ne s₀ q₀ a₀ k (by omega) (by omega) q (a + 2))
    fun ⟨b, hb⟩ => by
      cases b with
      | false =>
        have hs₀ : s₀ = s := hb.left
        omega
      | true => exact hle

/-- For `k ≤ M`, multiplication by `β^M` kills the homology of
`0 → K[β] --(β^k)--> K[β] → 0`. -/
theorem freeDim_elemStep_of_le (s₀ q₀ a₀ : ℤ) (k : ℕ) (s q a : ℤ) (M : ℕ) (hkM : k ≤ M) :
    freeDim (elemStep (K := K) s₀ q₀ a₀ k) s q a M = 0 := by
  by_cases hdom : s = s₀ + 1 ∧ q = q₀ ∧ a₀ - 2 * (k : ℤ) ≤ a ∧ a < a₀ ∧ 2 ∣ (a₀ - a)
  · -- The homology in the target tridegree `(s, q, a + 2 M)` is zero.
    exact freeDim_eq_zero_of_subsingleton _ s q a M
      (subsingleton_cohom_elemStep s₀ q₀ a₀ k s q (a + 2 * (M : ℤ)) (by omega))
  · -- The homology in the source tridegree `(s, q, a)` is zero.
    have := subsingleton_cohom_elemStep (K := K) s₀ q₀ a₀ k s q a hdom
    rw [freeDim, range_eq_bot_of_subsingleton, finrank_bot]

/-- For `0 → K[β] --(β^k)--> K[β] → 0` with source in tridegree `(s₀, q₀, a₀)` and `k > 0`,
`torsionStepDim` at `r` is `1` in tridegree `(s₀, q₀, a₀)` if `r < k`, and `0` otherwise: the
classes killed by `β` are the multiples of `β^(k - 1)` times the generator. -/
theorem torsionStepDim_elemStep (s₀ q₀ a₀ : ℤ) (k : ℕ) (_hk : 0 < k) (r : ℕ) (s q a : ℤ) :
    torsionStepDim (elemStep (K := K) s₀ q₀ a₀ k) r s q a =
      if s = s₀ ∧ q = q₀ ∧ a = a₀ ∧ r < k then 1 else 0 := by
  rw [torsionStepDim]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl, hrk⟩ := h
    -- The homology in the top tridegree `(s + 1, q, a - 2)` is one-dimensional. It is killed
    -- by `β`, whose target is zero.
    have : Subsingleton ((elemStep (K := K) s q a k).Cohom (s + 1) q (a - 2 + 2)) :=
      subsingleton_cohom_elemStep s q a k (s + 1) q (a - 2 + 2) (by omega)
    have hker : LinearMap.ker ((elemStep (K := K) s q a k).cohomMulBeta (s + 1) q (a - 2)) = ⊤ :=
      LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
    -- Since `r < k`, it consists of multiples of `β^r`.
    have hsurj : Function.Surjective
        ((elemStep (K := K) s q a k).cohomMulBetaPow (s + 1) q (a - 2 - 2 * (r : ℤ)) r) :=
      cohomMulBetaPow_surjective _ _ _ _ r fun i hi =>
        cohomMulBeta_surjective_elemStep s q a k (s + 1) q _ rfl (by omega) (by omega)
    rw [hker, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top, LinearEquiv.range, top_inf_eq,
      finrank_top]
    exact finrank_cohom_elemStep s q a k (s + 1) q (a - 2)
      ⟨rfl, rfl, by omega, by omega, by omega⟩
  · by_cases hbase : s + 1 = s₀ + 1 ∧ q = q₀ ∧ a₀ - 2 * (k : ℤ) ≤ a - 2 ∧ a - 2 < a₀ ∧
        2 ∣ (a₀ - (a - 2))
    · by_cases ha : a = a₀
      · -- Here `k ≤ r`, so the homology in tridegree `(s + 1, q, a - 2 - 2 r)` is zero and no
        -- nonzero class is divisible by `β^r`.
        have := subsingleton_cohom_elemStep (K := K) s₀ q₀ a₀ k (s + 1) q
          (a - 2 - 2 * (r : ℤ)) (by omega)
        rw [range_eq_bot_of_subsingleton, Submodule.map_bot, inf_bot_eq, finrank_bot]
      · -- Here `a < a₀`, so `β` is injective in tridegree `(s + 1, q, a - 2)`.
        rw [LinearMap.ker_eq_bot.mpr (cohomMulBeta_injective_elemStep s₀ q₀ a₀ k (s + 1) q
          (a - 2) (by omega) (by omega)), bot_inf_eq, finrank_bot]
    · -- The homology in tridegree `(s + 1, q, a - 2)` is zero.
      rw [← torsionStepDim]
      exact torsionStepDim_eq_zero_of_subsingleton _ r s q a
        (subsingleton_cohom_elemStep s₀ q₀ a₀ k (s + 1) q (a - 2) hbase)

/-! ### The invariants of a normal form, and Lemma 1.4

Both invariants are additive over the summands of a normal form `L`, so they count summands of
`L`. Taking differences in `a`, respectively in `r`, isolates the multiplicity of a single
summand. -/

/-- The largest exponent `k` of a summand `0 → K[β] --(β^k)--> K[β] → 0` of the normal form
`L`, and `0` if there is none. -/
@[expose] def maxStepDeg : List ElemSummand → ℕ
  | [] => 0
  | .zero _ _ _ :: L => maxStepDeg L
  | .step _ _ _ k :: L => max k (maxStepDeg L)

/-- For `M ≥ maxStepDeg L`, `freeDim (normalFormComplex L) s q a M` is the number of summands
`0 → K[β] → 0` of `L` in a tridegree `(s, q, a₀)` with `a₀ ≤ a` and `a - a₀` even. -/
theorem freeDim_normalFormComplex (L : List ElemSummand) (s q a : ℤ) (M : ℕ)
    (hM : maxStepDeg L ≤ M) :
    freeDim (normalFormComplex (K := K) L) s q a M =
      (L.filter fun e => match e with
        | .zero s₀ q₀ a₀ => decide (s = s₀ ∧ q = q₀ ∧ a₀ ≤ a ∧ 2 ∣ (a - a₀))
        | .step _ _ _ _ => false).length := by
  induction L with
  | nil =>
    rw [freeDim_eq_of_homotopyEquiv normalFormComplexNilIso.toHomotopyEquiv, freeDim_zeroComplex]
    rfl
  | cons e L ih =>
    rw [freeDim_eq_of_homotopyEquiv (normalFormComplexConsIso e L).toHomotopyEquiv,
      freeDim_directSum]
    cases e with
    | zero s₀ q₀ a₀ =>
      have hM' : maxStepDeg L ≤ M := hM
      rw [ih hM']
      dsimp only [ElemSummand.toComplex]
      rw [freeDim_elemZero]
      by_cases hc : s = s₀ ∧ q = q₀ ∧ a₀ ≤ a ∧ 2 ∣ (a - a₀)
      · simp [hc, add_comm]
      · simp [hc]
    | step s₀ q₀ a₀ k =>
      have hkM : k ≤ M := le_trans (le_max_left k (maxStepDeg L)) hM
      have hM' : maxStepDeg L ≤ M := le_trans (le_max_right k (maxStepDeg L)) hM
      rw [ih hM']
      dsimp only [ElemSummand.toComplex]
      rw [freeDim_elemStep_of_le s₀ q₀ a₀ k s q a M hkM, zero_add]
      rfl

/-- If `p` holds exactly for `x` and for the entries satisfying `p'`, and `p'` fails for `x`,
then the entries of a list satisfying `p` are the copies of `x` and the entries satisfying
`p'`. -/
private theorem length_filter_eq_count_add {α : Type} [DecidableEq α] (L : List α) (x : α)
    (p p' : α → Bool) (hx : p' x = false) (h : ∀ e, p e = true ↔ e = x ∨ p' e = true) :
    (L.filter p).length = L.count x + (L.filter p').length := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [List.filter_cons, List.filter_cons, List.count_cons]
    by_cases he : e = x
    · subst he
      have hp : p e = true := (h e).mpr (Or.inl rfl)
      simp only [hp, hx, List.length_cons, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · by_cases hp' : p' e = true
      · have hp : p e = true := (h e).mpr (Or.inr hp')
        simp only [hp, hp', List.length_cons, beq_iff_eq, he, ↓reduceIte]
        omega
      · have hp : ¬p e = true := fun hp => ((h e).mp hp).elim he hp'
        simp only [hp, hp', beq_iff_eq, he, ↓reduceIte, add_zero]
        exact ih

/-- The difference of `freeDim` at `a` and at `a - 2` is the multiplicity in `L` of the summand
`0 → K[β] → 0` in tridegree `(s, q, a)`. -/
theorem freeDim_sub_eq_normalFormZeroCount (L : List ElemSummand) (s q a : ℤ) (M : ℕ)
    (hM : maxStepDeg L ≤ M) :
    freeDim (normalFormComplex (K := K) L) s q a M =
      normalFormZeroCount L s q a +
        freeDim (normalFormComplex (K := K) L) s q (a - 2) M := by
  rw [freeDim_normalFormComplex L s q a M hM, freeDim_normalFormComplex L s q (a - 2) M hM]
  refine length_filter_eq_count_add L (.zero s q a) _ _ (decide_eq_false (by omega)) fun e => ?_
  cases e with
  | zero s₀ q₀ a₀ =>
    simp only [decide_eq_true_eq, ElemSummand.zero.injEq]
    omega
  | step s₀ q₀ a₀ k => simp

/-- For a reduced normal form `L`, `torsionStepDim (normalFormComplex L) r s q a` is the number
of summands `0 → K[β] --(β^k)--> K[β] → 0` of `L` with source in tridegree `(s, q, a)` and
`r < k`. -/
theorem torsionStepDim_normalFormComplex (L : List ElemSummand) (hL : IsReducedNormalForm L)
    (r : ℕ) (s q a : ℤ) :
    torsionStepDim (normalFormComplex (K := K) L) r s q a =
      (L.filter fun e => match e with
        | .zero _ _ _ => false
        | .step s₀ q₀ a₀ k => decide (s = s₀ ∧ q = q₀ ∧ a = a₀ ∧ r < k)).length := by
  induction L with
  | nil =>
    rw [torsionStepDim_eq_of_homotopyEquiv normalFormComplexNilIso.toHomotopyEquiv,
      torsionStepDim_zeroComplex]
    rfl
  | cons e L ih =>
    have hL' : IsReducedNormalForm L := fun x hx => hL x (List.mem_cons_of_mem e hx)
    rw [torsionStepDim_eq_of_homotopyEquiv (normalFormComplexConsIso e L).toHomotopyEquiv,
      torsionStepDim_directSum, ih hL']
    cases e with
    | zero s₀ q₀ a₀ =>
      dsimp only [ElemSummand.toComplex]
      rw [torsionStepDim_elemZero, zero_add]
      rfl
    | step s₀ q₀ a₀ k =>
      have hk : 0 < k := hL (.step s₀ q₀ a₀ k) (List.mem_cons_self)
      dsimp only [ElemSummand.toComplex]
      rw [torsionStepDim_elemStep s₀ q₀ a₀ k hk]
      by_cases hc : s = s₀ ∧ q = q₀ ∧ a = a₀ ∧ r < k
      · simp [hc, add_comm]
      · simp [hc]

/-- The difference of `torsionStepDim` at `r` and at `r + 1` is the multiplicity in `L` of the
summand `0 → K[β] --(β^(r + 1))--> K[β] → 0` with source in tridegree `(s, q, a)`. -/
theorem torsionStepDim_sub_eq_normalFormStepCount (L : List ElemSummand)
    (hL : IsReducedNormalForm L) (r : ℕ) (s q a : ℤ) :
    torsionStepDim (normalFormComplex (K := K) L) r s q a =
      normalFormStepCount L (r + 1) s q a +
        torsionStepDim (normalFormComplex (K := K) L) (r + 1) s q a := by
  rw [torsionStepDim_normalFormComplex L hL r s q a,
    torsionStepDim_normalFormComplex L hL (r + 1) s q a]
  refine length_filter_eq_count_add L (.step s q a (r + 1)) _ _ (decide_eq_false (by omega))
    fun e => ?_
  cases e with
  | zero s₀ q₀ a₀ => simp
  | step s₀ q₀ a₀ k =>
    simp only [decide_eq_true_eq, ElemSummand.step.injEq]
    omega

/-- A reduced normal form has no summand `0 → K[β] --(β^0)--> K[β] → 0`. -/
private theorem normalFormStepCount_zero {L : List ElemSummand} (hL : IsReducedNormalForm L)
    (s q a : ℤ) : normalFormStepCount L 0 s q a = 0 := by
  rw [normalFormStepCount, List.count_eq_zero]
  intro hmem
  exact Nat.lt_irrefl 0 (hL (.step s q a 0) hmem)

/-- **Lemma 1.4**: the up-to-homotopy representative of Corollary 1.3 is unique. Suppose that
`C = W_0 ⊗ (0 → K[β] → 0) ⊕ ⨁_{i ≥ 1} W_i ⊗ (0 → K[β] --(β^i)--> K[β] → 0)` and
`C' = W'_0 ⊗ (0 → K[β] → 0) ⊕ ⨁_{i ≥ 1} W'_i ⊗ (0 → K[β] --(β^i)--> K[β] → 0)` are homotopy
equivalent, where the `W_i` and `W'_i` are triply graded vector spaces. Then `W_i ≅ W'_i` for
each `i ≥ 0`.

Here `C` and `C'` are the complexes of two reduced normal forms `L₁` and `L₂`, and the conclusion
says that `W_i` and `W'_i` have the same dimension in every tridegree `(s, q, a)`: the
multiplicity of each summand `0 → K[β] → 0` and of each summand `0 → K[β] --(β^k)--> K[β] → 0`
is the same in `L₁` and in `L₂`. -/
theorem reducedNormalForm_unique {L₁ L₂ : List ElemSummand}
    (h₁ : IsReducedNormalForm L₁) (h₂ : IsReducedNormalForm L₂)
    (he : Nonempty (HomotopyEquiv (normalFormComplex (K := K) L₁)
      (normalFormComplex (K := K) L₂))) :
    (∀ s q a : ℤ, normalFormZeroCount L₁ s q a = normalFormZeroCount L₂ s q a) ∧
    (∀ (k : ℕ) (s q a : ℤ), normalFormStepCount L₁ k s q a = normalFormStepCount L₂ k s q a) := by
  obtain ⟨e⟩ := he
  constructor
  · intro s q a
    let M := max (maxStepDeg L₁) (maxStepDeg L₂)
    have hM₁ : maxStepDeg L₁ ≤ M := le_max_left _ _
    have hM₂ : maxStepDeg L₂ ≤ M := le_max_right _ _
    have hf1 := freeDim_sub_eq_normalFormZeroCount (K := K) L₁ s q a M hM₁
    have hf2 := freeDim_sub_eq_normalFormZeroCount (K := K) L₂ s q a M hM₂
    have he1 := freeDim_eq_of_homotopyEquiv e s q a M
    have he2 := freeDim_eq_of_homotopyEquiv e s q (a - 2) M
    omega
  · intro k s q a
    cases k with
    | zero => rw [normalFormStepCount_zero h₁, normalFormStepCount_zero h₂]
    | succ r =>
      have ht1 := torsionStepDim_sub_eq_normalFormStepCount (K := K) L₁ h₁ r s q a
      have ht2 := torsionStepDim_sub_eq_normalFormStepCount (K := K) L₂ h₂ r s q a
      have he1 := torsionStepDim_eq_of_homotopyEquiv e r s q a
      have he2 := torsionStepDim_eq_of_homotopyEquiv e (r + 1) s q a
      omega

/-! ### The triply graded vector spaces `W_i` -/

/-- A reduced normal form of `C`, chosen using Corollary 1.3
(`exists_homotopyEquiv_reducedNormalForm`). -/
def chosenReducedNormalForm (C : GradedFreePolyComplex K) : List ElemSummand :=
  Classical.choose (exists_homotopyEquiv_reducedNormalForm C)

/-- The chosen normal form of `C` is reduced. -/
theorem isReducedNormalForm_chosen (C : GradedFreePolyComplex K) :
    IsReducedNormalForm C.chosenReducedNormalForm :=
  (Classical.choose_spec (exists_homotopyEquiv_reducedNormalForm C)).left

/-- `C` is homotopy equivalent to the complex of its chosen reduced normal form. -/
theorem homotopyEquiv_chosenReducedNormalForm (C : GradedFreePolyComplex K) :
    Nonempty (HomotopyEquiv C (normalFormComplex C.chosenReducedNormalForm)) :=
  (Classical.choose_spec (exists_homotopyEquiv_reducedNormalForm C)).right

/-- The dimension of the triply graded vector space `W_i` of the paper in tridegree `(s, q, a)`:
for `i = 0` the multiplicity of `0 → K[β] → 0` in tridegree `(s, q, a)`, and for `i ≥ 1` the
multiplicity of `0 → K[β] --(β^i)--> K[β] → 0` with source in tridegree `(s, q, a)`, in a reduced
normal form of `C`. By Lemma 1.4 (`reducedNormalForm_unique`) this does not depend on the reduced
normal form (`dimW_eq_of_reducedNormalForm`), and it is an invariant of the homotopy type of `C`
(`dimW_eq_of_homotopyEquiv`). -/
@[expose] def dimW (C : GradedFreePolyComplex K) (i : ℕ) (s q a : ℤ) : ℕ :=
  match i with
  | 0 => normalFormZeroCount C.chosenReducedNormalForm s q a
  | k + 1 => normalFormStepCount C.chosenReducedNormalForm (k + 1) s q a

/-- The largest `k` such that `W_k ≠ 0` (and `0` if all `W_k` with `k ≥ 1` vanish): the largest
exponent `k` of a summand `0 → K[β] --(β^k)--> K[β] → 0` of the reduced normal form of `C`. Sums
over `i ≥ 1` in the statements below are finite sums over `1 ≤ i ≤ C.maxTorsionOrder`. -/
abbrev maxTorsionOrder (C : GradedFreePolyComplex K) : ℕ :=
  maxStepDeg C.chosenReducedNormalForm

/-- The triply graded vector space `W_i` of the paper in tridegree `(s, q, a)`, realized as the
standard `K`-vector space of dimension `C.dimW i s q a`. -/
abbrev W (C : GradedFreePolyComplex K) (i : ℕ) (s q a : ℤ) : Type :=
  Fin (C.dimW i s q a) → K

/-- The dimensions of the `W_i` are invariants of the homotopy type: homotopy equivalent
complexes have the same `dim W_i` in every tridegree `(s, q, a)`, for every `i ≥ 0`. -/
theorem dimW_eq_of_homotopyEquiv {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (i : ℕ) (s q a : ℤ) :
    C₁.dimW i s q a = C₂.dimW i s q a := by
  obtain ⟨e₁⟩ := C₁.homotopyEquiv_chosenReducedNormalForm
  obtain ⟨e₂⟩ := C₂.homotopyEquiv_chosenReducedNormalForm
  have huniq := reducedNormalForm_unique (K := K)
    C₁.isReducedNormalForm_chosen C₂.isReducedNormalForm_chosen
    ⟨(e₁.symm.trans e).trans e₂⟩
  cases i with
  | zero => exact huniq.left s q a
  | succ k => exact huniq.right (k + 1) s q a

/-- Homotopy equivalent complexes have isomorphic triply graded vector spaces `W_i`, for every
`i ≥ 0`. -/
def wEquivOfHomotopyEquiv {C₁ C₂ : GradedFreePolyComplex K}
    (e : HomotopyEquiv C₁ C₂) (i : ℕ) (s q a : ℤ) :
    C₁.W i s q a ≃ₗ[K] C₂.W i s q a :=
  LinearEquiv.funCongrLeft K K (finCongr (dimW_eq_of_homotopyEquiv e i s q a)).symm

/-- `dim W_i` can be read off from any reduced normal form homotopy equivalent to `C`. -/
theorem dimW_eq_of_reducedNormalForm {C : GradedFreePolyComplex K} {L : List ElemSummand}
    (hL : IsReducedNormalForm L) (he : Nonempty (HomotopyEquiv C (normalFormComplex L)))
    (i : ℕ) (s q a : ℤ) :
    C.dimW i s q a =
      match i with
      | 0 => normalFormZeroCount L s q a
      | k + 1 => normalFormStepCount L (k + 1) s q a := by
  obtain ⟨e⟩ := he
  obtain ⟨eC⟩ := C.homotopyEquiv_chosenReducedNormalForm
  have huniq := reducedNormalForm_unique (K := K) C.isReducedNormalForm_chosen hL
    ⟨eC.symm.trans e⟩
  cases i with
  | zero => exact huniq.left s q a
  | succ k => exact huniq.right (k + 1) s q a

end Invariants

end Papers.arxiv_1505_04484.GradedFreePolyComplex
