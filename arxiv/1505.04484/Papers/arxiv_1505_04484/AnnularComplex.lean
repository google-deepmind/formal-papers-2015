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

public import Papers.arxiv_1505_04484.AnnularCut
public import Papers.arxiv_1505_04484.ReesLifting
public import Papers.arxiv_1505_04484.SpectralSequence
public import TauCeti.KnotTheory.BraidWord.ClosingArcs
public import TauCeti.KnotTheory.Khovanov.Computational
public import TauCeti.KnotTheory.Khovanov.Homology
public import PaperLib.KnotTheory.BraidWord.Planarity
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# The annular Khovanov complex of a link diagram

Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) decomposes the Khovanov differential of a link diagram with a marked point
as `d_Kh = d_Kh^0 + d_Kh^{-2}`, where `d_Kh^0` preserves the annular grading and `d_Kh^{-2}` lowers
it by two. Lemma 1.1 then considers the Khovanov chain groups tensored with `K[β]`, with the
differential `d_Kh^0 + β d_Kh^{-2}`.

This module carries out that construction for a planar diagram `D : TauCeti.OrientedPDCode n` with
a marked point `cut : AnnularCut D.toPDCode`, starting from the Khovanov complex
`TauCeti.OrientedPDCode.khovanovComplex` of TauCeti, and states Theorem 1.5 for the result.

## Main definitions

* `enhancedStateVec`, `enhancedStateCoord` and `enhancedFunsEquivKhovanovX`: the basis of
  enhanced states of each chain group of TauCeti's Khovanov complex, the coordinates in that
  basis, and the resulting identification of the chain group with functions on enhanced states.
* `khovanovMatrix`: the Khovanov differential `d_Kh` as a single matrix indexed by all enhanced
  states of `D`.
* `annularFilteredComplex`: the enhanced states of `D` with their tridegrees `(s, q, a)` and the
  matrix `khovanovMatrix`, as an `AnnularFilteredComplex`.
* `annularDeformedComplex`: the complex of Lemma 1.1, a `GradedFreePolyComplex` over `K[β]`.
* `braidAnnularCut`, `braidAnnularFilteredComplex`, `braidAnnularDeformedComplex` and
  `braidDimW`: the same for the closure of a braid word `w : TauCeti.BraidWord n`, with the marked
  point on the braid axis. The closure of a braid word is planar by
  `PaperLib.KnotTheory.BraidWord.Planarity`.

## Main results

* `khovanovMatrix_apply_edge` and `khovanovMatrix_eq_zero_of_not_edge`: the entries of `d_Kh`.
  Along an edge of the cube of resolutions the entry is, up to the sign of the edge, a coefficient
  of the merge or split map `TauCeti.PDCode.resolutionEdgeMap`; all other entries vanish.
* `khovanovMatrix_mul_self`: `d_Kh ^ 2 = 0`.
* `khovanovMatrix_annular_shift`: every nonzero entry of `d_Kh` preserves the annular grading or
  lowers it by two. This is the decomposition `d_Kh = d_Kh^0 + d_Kh^{-2}`.
* `evalOneCohomEquivKhovanovHomology`: at `β = 1` the homology of `annularDeformedComplex` is the
  Khovanov homology `TauCeti.OrientedPDCode.khovanovHomology` of `D`.
* `finrank_khovanovHomology_eq_sum_dimW_zero`, `finrank_suturedAnnular_eq_dimW` and
  `finrank_annularSpectralPage_eq_dimW`: Theorem 1.5, and the description of the pages of the
  spectral sequence at the end of Section 1, for a planar diagram with a marked point.

## Outline of the proofs

TauCeti's chain group in bidegree `(s, q)` is a direct sum, over the vertices `S` of the cube of
resolutions with `|S| - n₋ = s`, of homogeneous pieces of the tensor power `V^{⊗ circles}`. The
differential restricted to the summand of `S` is the signed sum of the edge maps to the vertices
`S ∪ {a}`. `khovanovComplex_d_single_apply` reads this off in coordinates, and the entry formulas
for `khovanovMatrix` follow by writing an arbitrary state as the state of a vertex of the cube.

For `khovanovMatrix_annular_shift`, a nonzero entry lies along an edge, where it is a coefficient
of a merge or a split in the basis of labellings. The labellings that occur are described by
`TauCeti.PDCode.resolutionMergeMap_circleBasis` and `TauCeti.PDCode.resolutionSplitMap_circleBasis`,
and their annular gradings were computed in `AnnularCut.labelingAnnularDegree_merge_shift` and
`AnnularCut.labelingAnnularDegree_split_shift`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti CategoryTheory Finset Matrix Polynomial

/-! ### The basis of enhanced states of the Khovanov chain groups -/

section KhovanovMatrix

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
variable (K : Type) [CommRing K]

/-- The summand of the vertex `S` in quantum degree `j` of the Khovanov complex of `D` is the
homogeneous piece of degree `j - stateQuantumShift (cubeState S)` of the tensor product of the
copies of `V` on the circles of the resolution `cubeState S`. -/
def khovanovVertexEquiv (j : ℤ) (S : Finset (Fin n)) :
    (D.toPDCode.resolutionCube hD K
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S ≃ₗ[K]
      (Khovanov.circleQuantumGrading K
        (D.toPDCode.ResolvedCircle (PDCode.cubeState S))).piece
          (j - D.stateQuantumShift (PDCode.cubeState S)) :=
  (D.toPDCode.resolutionCubeVertexEquiv hD K
    (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) S).trans
    (LinearEquiv.ofEq _ _ (by
      rw [OrientedPDCode.stateQuantumShift_cubeState]
      congr 1; omega))

/-- Under `khovanovVertexEquiv`, an element of the summand of `S` corresponds to its image in the
tensor product of the copies of `V` on the circles. -/
theorem coe_khovanovVertexEquiv (j : ℤ) (S : Finset (Fin n))
    (x : (D.toPDCode.resolutionCube hD K
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S) :
    ((khovanovVertexEquiv D hD K j S x) : Khovanov.CircleTensor K _) =
      (D.toPDCode.resolutionCubeι hD K
        (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) S).hom x := by
  dsimp only [khovanovVertexEquiv, LinearEquiv.trans_apply]
  exact D.toPDCode.coe_resolutionCubeVertexEquiv hD K _ S x

/-- The inverse of `khovanovVertexEquiv` does not change the underlying tensor. -/
theorem resolutionCubeι_khovanovVertexEquiv_symm (j : ℤ) (S : Finset (Fin n))
    (y : (Khovanov.circleQuantumGrading K
      (D.toPDCode.ResolvedCircle (PDCode.cubeState S))).piece
        (j - D.stateQuantumShift (PDCode.cubeState S))) :
    (D.toPDCode.resolutionCubeι hD K
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) S).hom
        ((khovanovVertexEquiv D hD K j S).symm y) = y.val := by
  rw [← coe_khovanovVertexEquiv, LinearEquiv.apply_symm_apply]

/-- The basis vector of the chain group `(D.khovanovComplex hD K j).X i` given by an enhanced
state `e` of bidegree `(i, j)`: the tensor of the labels of `e`, in the summand of the vertex of
`e`. -/
def enhancedStateVec {i j : ℤ} (e : D.EnhancedStateAt i j) :
    (D.khovanovComplex hD K j).X i :=
  (D.khovanovComplexι hD K j e.fst).hom
    ((khovanovVertexEquiv D hD K j e.fst.val).symm
      (Khovanov.circlePieceBasis K _ _ e.snd))

/-- The coordinate of an element `x` of the chain group `(D.khovanovComplex hD K j).X i` at the
enhanced state `e`: the coefficient of the labelling of `e` in the component of `x` in the summand
of the vertex of `e`. -/
def enhancedStateCoord {i j : ℤ} (x : (D.khovanovComplex hD K j).X i)
    (e : D.EnhancedStateAt i j) : K :=
  (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle (PDCode.cubeState e.fst.val))).repr
    ((D.toPDCode.resolutionCubeι hD K
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) e.fst.val).hom
      ((D.khovanovComplexπ hD K j e.fst).hom x)) e.snd.val

/-- The coordinates are additive. -/
private lemma enhancedStateCoord_sum {i j : ℤ} {ι : Type*} (t : Finset ι)
    (f : ι → (D.khovanovComplex hD K j).X i) (e : D.EnhancedStateAt i j) :
    enhancedStateCoord D hD K (∑ a ∈ t, f a) e = ∑ a ∈ t, enhancedStateCoord D hD K (f a) e := by
  simp only [enhancedStateCoord, map_sum, Finsupp.finsetSum_apply]

/-- The coordinates are `K`-linear. -/
private lemma enhancedStateCoord_smul {i j : ℤ} (r : K) (x : (D.khovanovComplex hD K j).X i)
    (e : D.EnhancedStateAt i j) :
    enhancedStateCoord D hD K (r • x) e = r * enhancedStateCoord D hD K x e := by
  simp only [enhancedStateCoord, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The coordinates commute with multiplication by an integer. -/
private lemma enhancedStateCoord_zsmul {i j : ℤ} (m : ℤ) (x : (D.khovanovComplex hD K j).X i)
    (e : D.EnhancedStateAt i j) :
    enhancedStateCoord D hD K (m • x) e = m • enhancedStateCoord D hD K x e := by
  simp only [enhancedStateCoord, map_zsmul, Finsupp.smul_apply]

/-- The coordinates of an element `y` of the summand of the vertex `S`, at the enhanced states
over `S`, are the coefficients of `y` in the basis of labellings. -/
private lemma enhancedStateCoord_ι_self {i j : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount})
    (y : (D.toPDCode.resolutionCube hD K
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S.val)
    (l : {l : D.toPDCode.ResolvedCircle (PDCode.cubeState S.val) → Bool //
      Khovanov.labelingQuantumDegree _ l = j - D.stateQuantumShift (PDCode.cubeState S.val)}) :
    enhancedStateCoord D hD K ((D.khovanovComplexι hD K j S).hom y)
        (⟨S, l⟩ : D.EnhancedStateAt i j) =
      (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle (PDCode.cubeState S.val))).repr
        ((D.toPDCode.resolutionCubeι hD K
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount) S.val).hom y) l.val := by
  dsimp only [enhancedStateCoord]
  rw [← ModuleCat.comp_apply (D.khovanovComplexι hD K j S), D.khovanovComplexι_π_self,
    ModuleCat.id_apply]

/-- The coordinates of an element of the summand of the vertex `S` vanish at the enhanced states
over any other vertex. -/
private lemma enhancedStateCoord_ι_of_ne {i j : ℤ}
    {S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}}
    (y : (D.toPDCode.resolutionCube hD K
      (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).obj S.val)
    (e : D.EnhancedStateAt i j) (hne : S ≠ e.fst) :
    enhancedStateCoord D hD K ((D.khovanovComplexι hD K j S).hom y) e = 0 := by
  dsimp only [enhancedStateCoord]
  rw [← ModuleCat.comp_apply (D.khovanovComplexι hD K j S),
    D.khovanovComplexι_π_of_ne hD K j hne]
  simp

/-- The coordinate of the basis vector of `e₁` at `e₂` is `1` if `e₁ = e₂` and `0` otherwise. -/
theorem enhancedStateCoord_enhancedStateVec {i j : ℤ}
    (e₁ e₂ : D.EnhancedStateAt i j) :
    enhancedStateCoord D hD K (enhancedStateVec D hD K e₁) e₂ =
      if e₁ = e₂ then 1 else 0 := by
  classical
  by_cases hS : e₁.fst = e₂.fst
  · obtain ⟨S, l₁⟩ := e₁
    obtain ⟨S₂, l₂⟩ := e₂
    obtain rfl : S = S₂ := hS
    -- Over the same vertex, compare the two labellings in the basis of labellings.
    rw [enhancedStateVec, enhancedStateCoord_ι_self, resolutionCubeι_khovanovVertexEquiv_symm,
      Khovanov.coe_circlePieceBasis, Module.Basis.repr_self, Finsupp.single_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have hl : l₁ = l₂ := Subtype.ext h
      rw [hl]
    · exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).right)
  · rw [enhancedStateVec, enhancedStateCoord_ι_of_ne D hD K _ e₂ hS,
      ite_eq_right fun h => hS (congrArg Sigma.fst h)]

/-- The chain group `(D.khovanovComplex hD K j).X i` of TauCeti's Khovanov complex is the space of
functions on the enhanced states of bidegree `(i, j)`: a function `f` corresponds to
`∑ e, f e • enhancedStateVec e`, and an element to its coordinates `enhancedStateCoord`. -/
def enhancedFunsEquivKhovanovX (i j : ℤ) :
    (D.EnhancedStateAt i j → K) ≃ₗ[K] (D.khovanovComplex hD K j).X i where
  toFun f := ∑ e : D.EnhancedStateAt i j, f e • enhancedStateVec D hD K e
  invFun x e := enhancedStateCoord D hD K x e
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
  left_inv f := by
    classical
    funext e₂
    -- The coordinate at `e₂` of `∑ e, f e • enhancedStateVec e` is `f e₂`.
    simp [enhancedStateCoord_sum, enhancedStateCoord_smul, enhancedStateCoord_enhancedStateVec]
  right_inv x := by
    classical
    -- `x` is the sum of its components in the summands of the vertices `S`.
    have htot : x = ∑ S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount},
        (D.khovanovComplexι hD K j S).hom ((D.khovanovComplexπ hD K j S).hom x) := by
      have ht := congrArg (fun m => m.hom x) (D.khovanovComplex_total hD K j i)
      simpa only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using ht.symm
    conv_rhs => rw [htot]
    dsimp only
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    -- Expand the component `y` of `x` at `S` in the basis of labellings of its piece.
    let y := khovanovVertexEquiv D hD K j S.val ((D.khovanovComplexπ hD K j S).hom x)
    have hy : y = ∑ l : {l : D.toPDCode.ResolvedCircle (PDCode.cubeState S.val) → Bool //
          Khovanov.labelingQuantumDegree _ l = j - D.stateQuantumShift (PDCode.cubeState S.val)},
        (Khovanov.circlePieceBasis K _ _).repr y l • Khovanov.circlePieceBasis K _ _ l :=
      ((Khovanov.circlePieceBasis K _ _).sum_repr y).symm
    have hπ : (D.khovanovComplexπ hD K j S).hom x =
        (khovanovVertexEquiv D hD K j S.val).symm y :=
      ((khovanovVertexEquiv D hD K j S.val).symm_apply_apply _).symm
    rw [hπ, hy, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul]
    congr 1
    rw [Khovanov.circlePieceBasis_repr_apply, coe_khovanovVertexEquiv]
    rfl

/-- Every element of a chain group is the combination of the basis vectors of the enhanced states
with its coordinates as coefficients. -/
private lemma sum_enhancedStateCoord_smul_enhancedStateVec {i j : ℤ}
    (x : (D.khovanovComplex hD K j).X i) :
    ∑ e : D.EnhancedStateAt i j, enhancedStateCoord D hD K x e • enhancedStateVec D hD K e = x :=
  (enhancedFunsEquivKhovanovX D hD K i j).apply_symm_apply x

/-! ### The differential in the basis of enhanced states -/

/-- **The Khovanov differential on enhanced states.** The coordinate at `e₂` of the differential
of the basis vector of `e₁` is a sum over the crossings `a` that are not yet `B`-smoothed in
`e₁`. The term of `a` is zero unless adding `a` to the vertex of `e₁` gives the vertex of `e₂`.
In that case it is the coefficient of the labelling of `e₂` in the image of the labelling of `e₁`
under the edge map `TauCeti.PDCode.resolutionEdgeMap` at `a`, with the sign `(-1) ^ k`, where `k`
is the number of `B`-smoothed crossings of `e₁` before `a`. -/
theorem khovanovComplex_d_single_apply {i j : ℤ}
    (e₁ : D.EnhancedStateAt i j) (e₂ : D.EnhancedStateAt (i + 1) j) :
    enhancedStateCoord D hD K
        (((D.khovanovComplex hD K j).d i (i + 1)).hom (enhancedStateVec D hD K e₁)) e₂ =
      ∑ a : (e₁.fst.valᶜ : Finset (Fin n)),
        if hT : insert a.val e₁.fst.val = e₂.fst.val then
          ((-1 : ℤ) ^ #{b ∈ e₁.fst.val | b < a.val}) •
            (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle (PDCode.cubeState e₂.fst.val))).repr
              (D.toPDCode.resolutionEdgeMap
                (fun k hk => by
                  rw [← hT]
                  exact PDCode.cubeState_eq_of_covBy
                    (Finset.covBy_insert (Finset.mem_compl.mp a.property))
                    (Finset.mem_compl.mp a.property)
                    (Finset.mem_insert_self a.val e₁.fst.val) k hk)
                (by
                  rw [← hT]
                  exact PDCode.cubeState_ne_of_notMem_of_mem
                    (Finset.mem_compl.mp a.property) (Finset.mem_insert_self a.val e₁.fst.val))
                (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
                  (fun k hk => by
                    rw [← hT]
                    exact PDCode.cubeState_eq_of_covBy
                      (Finset.covBy_insert (Finset.mem_compl.mp a.property))
                      (Finset.mem_compl.mp a.property)
                      (Finset.mem_insert_self a.val e₁.fst.val) k hk)
                  (by
                    rw [← hT]
                    exact PDCode.cubeState_ne_of_notMem_of_mem
                      (Finset.mem_compl.mp a.property) (Finset.mem_insert_self a.val e₁.fst.val)))
                K (Khovanov.circleBasis K _ e₁.snd.val))
              e₂.snd.val
        else 0 := by
  classical
  obtain ⟨⟨S₂, hS₂⟩, l₂⟩ := e₂
  dsimp only
  let k : ℤ := j - D.positiveCrossingCount + 2 * D.negativeCrossingCount
  let x₁ : (D.toPDCode.resolutionCube hD K k).obj e₁.fst.val :=
    (khovanovVertexEquiv D hD K j e₁.fst.val).symm (Khovanov.circlePieceBasis K _ _ e₁.snd)
  have hx₁ : (D.toPDCode.resolutionCubeι hD K k e₁.fst.val).hom x₁ =
      Khovanov.circleBasis K _ e₁.snd.val := by
    rw [resolutionCubeι_khovanovVertexEquiv_symm, Khovanov.coe_circlePieceBasis]
  -- The differential of a vector in the summand of the vertex `S₁` of `e₁` is the signed sum of
  -- its images under the edges from `S₁` to `S₁ ∪ {a}` of the cube.
  have hd : ((D.khovanovComplex hD K j).d i (i + 1)).hom (enhancedStateVec D hD K e₁) =
      ∑ a : (e₁.fst.valᶜ : Finset (Fin n)), ((-1 : ℤ) ^ #{b ∈ e₁.fst.val | b < a.val}) •
        (D.khovanovComplexι hD K j ⟨insert a.val e₁.fst.val, by
          rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp a.property), Nat.cast_succ,
            e₁.fst.property]
          omega⟩).hom
          (((D.toPDCode.resolutionCube hD K k).map
            (homOfLE (e₁.fst.val.subset_insert a.val))).hom x₁) := by
    have h := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (D.ι_khovanovComplex_d hD K j e₁.fst)) x₁
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h
    exact h
  rw [hd, enhancedStateCoord_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : a.val ∉ e₁.fst.val := Finset.mem_compl.mp a.property
  rw [enhancedStateCoord_zsmul]
  by_cases hT : insert a.val e₁.fst.val = S₂
  · -- The term of `a` lies in the summand of `S₂`, where the cube acts by the edge map at `a`.
    subst hT
    rw [dite_eq_left rfl, enhancedStateCoord_ι_self, ← ModuleCat.comp_apply,
      D.toPDCode.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD K k ha,
      ModuleCat.comp_apply, hx₁]
    rfl
  · -- The term of `a` lies in the summand of another vertex.
    rw [dite_eq_right hT,
      enhancedStateCoord_ι_of_ne D hD K _ _ fun h => hT (congrArg Subtype.val h), smul_zero]

/-! ### The matrix of the Khovanov differential -/

/-- The Khovanov differential `d_Kh` of the diagram `D`, as a matrix indexed by all enhanced
states of `D`. The entry from `e₁` to `e₂` is zero unless `e₂` has homological degree one more
than `e₁` and the same quantum degree; in that case it is the coordinate at `e₂` of the
differential of the basis vector of `e₁` in TauCeti's Khovanov complex. -/
@[expose] def khovanovMatrix : Matrix D.toPDCode.EnhancedState D.toPDCode.EnhancedState K :=
  Matrix.of fun e₂ e₁ =>
    if h : D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst + 1 ∧
        D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ then
      let i := D.stateCochainDegree e₁.fst
      let j := D.enhancedQuantumDegree e₁
      let e₁' : D.EnhancedStateAt i j := (D.enhancedStateAtEquiv i j).symm ⟨e₁, rfl, rfl⟩
      let e₂' : D.EnhancedStateAt (i + 1) j :=
        (D.enhancedStateAtEquiv (i + 1) j).symm ⟨e₂, h.left, h.right⟩
      enhancedStateCoord D hD K
        (((D.khovanovComplex hD K j).d i (i + 1)).hom (enhancedStateVec D hD K e₁')) e₂'
    else 0

/-- A nonzero entry of `d_Kh` raises the homological degree by one. -/
theorem khovanovMatrix_hDeg {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : khovanovMatrix D hD K e₂ e₁ ≠ 0) :
    D.stateCochainDegree e₂.fst = D.stateCochainDegree e₁.fst + 1 := by
  dsimp only [khovanovMatrix, Matrix.of_apply] at hne
  split_ifs at hne with h
  · exact h.left
  · exact (hne rfl).elim

/-- A nonzero entry of `d_Kh` preserves the quantum degree. -/
theorem khovanovMatrix_qDeg {e₂ e₁ : D.toPDCode.EnhancedState}
    (hne : khovanovMatrix D hD K e₂ e₁ ≠ 0) :
    D.enhancedQuantumDegree e₂ = D.enhancedQuantumDegree e₁ := by
  dsimp only [khovanovMatrix, Matrix.of_apply] at hne
  split_ifs at hne with h
  · exact h.right
  · exact (hne rfl).elim

/-- The entry of `d_Kh` between two enhanced states of bidegrees `(i, j)` and `(i + 1, j)`. -/
private lemma khovanovMatrix_eq_of_deg {i j : ℤ} {e₁ e₂ : D.toPDCode.EnhancedState}
    (h₁ : D.stateCochainDegree e₁.fst = i ∧ D.enhancedQuantumDegree e₁ = j)
    (h₂ : D.stateCochainDegree e₂.fst = i + 1 ∧ D.enhancedQuantumDegree e₂ = j) :
    khovanovMatrix D hD K e₂ e₁ =
      enhancedStateCoord D hD K
        (((D.khovanovComplex hD K j).d i (i + 1)).hom
          (enhancedStateVec D hD K ((D.enhancedStateAtEquiv i j).symm ⟨e₁, h₁⟩)))
        ((D.enhancedStateAtEquiv (i + 1) j).symm ⟨e₂, h₂⟩) := by
  obtain ⟨rfl, rfl⟩ := h₁
  dsimp only [khovanovMatrix, Matrix.of_apply]
  rw [dite_eq_left h₂]

/-- The entry of `d_Kh` between the enhanced states underlying two enhanced states `e₁'` and `e₂'`
given with their bidegrees. -/
private lemma khovanovMatrix_apply_at {i₁ i₂ j : ℤ} (hi : i₂ = i₁ + 1)
    (e₁' : D.EnhancedStateAt i₁ j) (e₂' : D.EnhancedStateAt i₂ j) :
    khovanovMatrix D hD K (D.enhancedStateAtEquiv i₂ j e₂').val
      (D.enhancedStateAtEquiv i₁ j e₁').val =
    enhancedStateCoord D hD K
      (((D.khovanovComplex hD K j).d i₁ i₂).hom (enhancedStateVec D hD K e₁')) e₂' := by
  subst hi
  rw [khovanovMatrix_eq_of_deg D hD K (D.enhancedStateAtEquiv i₁ j e₁').property
    (D.enhancedStateAtEquiv (i₁ + 1) j e₂').property, Subtype.coe_eta, Subtype.coe_eta,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The enhanced state with vertex `S` and labelling `l`, placed in its bidegree. -/
private abbrev enhancedStateAtOfCube (S : Finset (Fin n))
    (l : D.toPDCode.ResolvedCircle (PDCode.cubeState S) → Bool) {i j : ℤ}
    (hi : D.stateCochainDegree (PDCode.cubeState S) = i)
    (hj : D.enhancedQuantumDegree ⟨PDCode.cubeState S, l⟩ = j) : D.EnhancedStateAt i j :=
  ⟨⟨S, by rw [← hi, D.stateCochainDegree_cubeState]; ring⟩,
    ⟨l, by rw [← hj, D.enhancedQuantumDegree_def]; ring⟩⟩

/-- The entries of `d_Kh` between enhanced states over vertices `S₁` and `S₂` of the cube whose
bidegrees allow a nonzero entry: the sum of `khovanovComplex_d_single_apply`. -/
private lemma khovanovMatrix_cubeState_apply {S₁ S₂ : Finset (Fin n)}
    (l₁ : D.toPDCode.ResolvedCircle (PDCode.cubeState S₁) → Bool)
    (l₂ : D.toPDCode.ResolvedCircle (PDCode.cubeState S₂) → Bool)
    (hi : D.stateCochainDegree (PDCode.cubeState S₂) =
      D.stateCochainDegree (PDCode.cubeState S₁) + 1)
    (hj : D.enhancedQuantumDegree ⟨PDCode.cubeState S₂, l₂⟩ =
      D.enhancedQuantumDegree ⟨PDCode.cubeState S₁, l₁⟩) :
    khovanovMatrix D hD K ⟨PDCode.cubeState S₂, l₂⟩ ⟨PDCode.cubeState S₁, l₁⟩ =
      enhancedStateCoord D hD K
        (((D.khovanovComplex hD K _).d _ _).hom
          (enhancedStateVec D hD K (enhancedStateAtOfCube D S₁ l₁ rfl rfl)))
        (enhancedStateAtOfCube D S₂ l₂ hi hj) := by
  have h := khovanovMatrix_apply_at D hD K rfl (enhancedStateAtOfCube D S₁ l₁ rfl rfl)
    (enhancedStateAtOfCube D S₂ l₂ hi hj)
  rwa [OrientedPDCode.enhancedStateAtEquiv_apply_val,
    OrientedPDCode.enhancedStateAtEquiv_apply_val,
    OrientedPDCode.EnhancedStateAt.toEnhancedState_def,
    OrientedPDCode.EnhancedStateAt.toEnhancedState_def] at h

/-- A labelling with a nonzero coefficient in a basis vector of labellings is that labelling. -/
private lemma eq_of_repr_circleBasis_ne_zero {s : Fin n → Bool}
    {l l' : D.toPDCode.ResolvedCircle s → Bool}
    (h : (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s)).repr
      (Khovanov.circleBasis K _ l) l' ≠ 0) : l = l' := by
  classical
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  exact by_contra fun hne => h (ite_eq_right hne)

/-- The edge maps lower the quantum grading of labellings by one: a labelling `l₂` with a nonzero
coefficient in the image of the labelling `l₁` has quantum degree one less than `l₁`. -/
private lemma labelingQuantumDegree_of_resolutionEdgeMap_ne_zero {s₁ s₂ : Fin n → Bool}
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool)
    {c : Fin n} (hst : ∀ k, k ≠ c → s₁ k = s₂ k) (hc : s₁ c ≠ s₂ c)
    (hsaddle : #(D.toPDCode.circlesAt s₁ c) = 2 ∨ #(D.toPDCode.circlesAt s₂ c) = 2)
    (hne : (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
      (D.toPDCode.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁)) l₂ ≠ 0) :
    Khovanov.labelingQuantumDegree _ l₂ = Khovanov.labelingQuantumDegree _ l₁ - 1 := by
  classical
  have hmem : D.toPDCode.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁) ∈
      (Khovanov.circleQuantumGrading K (D.toPDCode.ResolvedCircle s₂)).piece
        (Khovanov.labelingQuantumDegree _ l₁ - 1) := by
    have hmem0 : Khovanov.circleBasis K _ l₁ ∈
        (Khovanov.circleQuantumGrading K _).piece (Khovanov.labelingQuantumDegree _ l₁) := by
      rw [← Khovanov.coe_circlePieceBasis (R := K) (⟨l₁, rfl⟩ :
        {l : D.toPDCode.ResolvedCircle s₁ → Bool //
          Khovanov.labelingQuantumDegree _ l = Khovanov.labelingQuantumDegree _ l₁})]
      exact Submodule.coe_mem _
    have h1 := (D.toPDCode.isHomogeneous_resolutionEdgeMap hst hc hsaddle K).map_mem hmem0
    simpa [sub_eq_add_neg] using h1
  let y : (Khovanov.circleQuantumGrading K (D.toPDCode.ResolvedCircle s₂)).piece
      (Khovanov.labelingQuantumDegree _ l₁ - 1) := ⟨_, hmem⟩
  have hy : D.toPDCode.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁) =
      ∑ k : {k : D.toPDCode.ResolvedCircle s₂ → Bool //
          Khovanov.labelingQuantumDegree _ k = Khovanov.labelingQuantumDegree _ l₁ - 1},
        (Khovanov.circlePieceBasis K _ _).repr y k • Khovanov.circleBasis K _ k.val := by
    have hsum := ((Khovanov.circlePieceBasis K _ _).sum_repr y).symm
    have hval := congrArg Subtype.val hsum
    simpa [y, Submodule.coe_sum, Khovanov.coe_circlePieceBasis] using hval
  rw [hy, map_sum, Finsupp.finsetSum_apply] at hne
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply] at hk
  split_ifs at hk with hkl
  · rw [← hkl]; exact k.property
  · simp at hk

/-- The edge maps preserve the annular grading of labellings or lower it by two: a labelling `l₂`
with a nonzero coefficient in the image of the labelling `l₁` has the annular grading of `l₁`, or
two less. -/
private lemma labelingAnnularDegree_of_resolutionEdgeMap_ne_zero (cut : AnnularCut D.toPDCode)
    {s₁ s₂ : Fin n → Bool}
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool)
    {c : Fin n} (hst : ∀ k, k ≠ c → s₁ k = s₂ k) (hc : s₁ c ≠ s₂ c)
    (hsaddle : #(D.toPDCode.circlesAt s₁ c) = 2 ∨ #(D.toPDCode.circlesAt s₂ c) = 2)
    (hne : (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
      (D.toPDCode.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁)) l₂ ≠ 0) :
    cut.labelingAnnularDegree s₂ l₂ = cut.labelingAnnularDegree s₁ l₁ ∨
    cut.labelingAnnularDegree s₂ l₂ = cut.labelingAnnularDegree s₁ l₁ - 2 := by
  classical
  by_cases hmerge : #(D.toPDCode.circlesAt s₁ c) = 2
  · -- A merge sends `l₁` to zero or to a single labelling.
    rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ hst hc hsaddle K hmerge,
      AlgHom.toLinearMap_apply, PDCode.resolutionMergeMap_circleBasis] at hne
    split_ifs at hne with hboth
    · simp at hne
    · obtain rfl := eq_of_repr_circleBasis_ne_zero D K hne
      exact cut.labelingAnnularDegree_merge_shift hst hc hmerge l₁ hboth
  · -- A split sends `l₁` to a single labelling or to the sum of two labellings.
    have hsplit : #(D.toPDCode.circlesAt s₂ c) = 2 := hsaddle.resolve_left hmerge
    have hsh := cut.labelingAnnularDegree_split_shift hst hc hsplit l₁
    rw [PDCode.resolutionEdgeMap_eq_resolutionSplitMap _ hst hc hsaddle K hsplit,
      PDCode.resolutionSplitMap_circleBasis] at hne
    split_ifs at hne with hlT
    · obtain rfl := eq_of_repr_circleBasis_ne_zero D K hne
      exact hsh.left hlT
    · have hlF := Bool.eq_false_iff.mpr hlT
      have hterm : ∀ x y : K, x + y ≠ 0 → x ≠ 0 ∨ y ≠ 0 := fun x y h =>
        not_and_or.mp fun h' => h (by rw [h'.left, h'.right, add_zero])
      rw [map_add, Finsupp.add_apply] at hne
      rcases hterm _ _ hne with h | h
      · obtain rfl := eq_of_repr_circleBasis_ne_zero D K h
        exact (hsh.right hlF).left
      · obtain rfl := eq_of_repr_circleBasis_ne_zero D K h
        exact (hsh.right hlF).right

/-- **The entries of `d_Kh` along an edge of the cube.** Let the state `s₂` be obtained from `s₁`
by changing the crossing `c` from the `A`-smoothing (`true`) to the `B`-smoothing (`false`). The
entry of `d_Kh` from the labelling `l₁` of `s₁` to the labelling `l₂` of `s₂` is the coefficient
of `l₂` in the image of `l₁` under the edge map at `c`, with the sign `(-1) ^ k`, where `k` is the
number of `B`-smoothed crossings of `s₁` before `c`. -/
theorem khovanovMatrix_apply_edge {s₁ s₂ : Fin n → Bool}
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool)
    {c : Fin n} (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k) :
    khovanovMatrix D hD K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      ((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c}) •
        (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
          (D.toPDCode.resolutionEdgeMap hst (by rw [hc0, hc1]; decide)
            (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst (by rw [hc0, hc1]; decide))
            K (Khovanov.circleBasis K _ l₁)) l₂ := by
  classical
  have hc : s₁ c ≠ s₂ c := by rw [hc0, hc1]; decide
  have hsaddle := hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc
  -- Write the two states as the states of vertices `S₁` and `S₂ = S₁ ∪ {c}` of the cube.
  obtain ⟨S₁, rfl⟩ := PDCode.cubeState_bijective.surjective s₁
  obtain ⟨S₂, rfl⟩ := PDCode.cubeState_bijective.surjective s₂
  have hcS₁ : c ∉ S₁ := PDCode.cubeState_eq_true_iff.mp hc0
  obtain rfl : insert c S₁ = S₂ := by
    ext k
    rw [Finset.mem_insert, ← PDCode.cubeState_eq_false_iff (S := S₁),
      ← PDCode.cubeState_eq_false_iff (S := S₂)]
    by_cases hk : k = c
    · simp [hk, hc1]
    · simp [hk, hst k hk]
  have hcard : (#(insert c S₁) : ℤ) = #S₁ + 1 := by
    rw [Finset.card_insert_of_notMem hcS₁, Nat.cast_succ]
  have hi : D.stateCochainDegree (PDCode.cubeState (insert c S₁)) =
      D.stateCochainDegree (PDCode.cubeState S₁) + 1 := by
    rw [D.stateCochainDegree_cubeState, D.stateCochainDegree_cubeState, hcard]
    ring
  by_cases hj : D.enhancedQuantumDegree ⟨PDCode.cubeState (insert c S₁), l₂⟩ =
      D.enhancedQuantumDegree ⟨PDCode.cubeState S₁, l₁⟩
  · -- In the sum of `khovanovComplex_d_single_apply`, only the term of `c` contributes.
    rw [khovanovMatrix_cubeState_apply D hD K l₁ l₂ hi hj, khovanovComplex_d_single_apply]
    dsimp only [enhancedStateAtOfCube]
    rw [Finset.sum_eq_single (⟨c, Finset.mem_compl.mpr hcS₁⟩ : (S₁ᶜ : Finset (Fin n)))]
    · have hset : #{b ∈ S₁ | b < c} = #{b : Fin n | PDCode.cubeState S₁ b = false ∧ b < c} := by
        congr 1
        ext b
        simp
      rw [dite_eq_left (rfl : insert c S₁ = insert c S₁), hset]
    · intro a _ hac
      refine dite_eq_right fun hT => hac (Subtype.ext ?_)
      have hmem : a.val ∈ insert c S₁ := hT ▸ Finset.mem_insert_self a.val S₁
      exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_compl.mp a.property)
    · exact fun h => (h (Finset.mem_univ _)).elim
  · -- Otherwise both sides vanish: the entry of `d_Kh` because the quantum degrees differ, and
    -- the coefficient because the edge map lowers the quantum degree of labellings by one.
    have hshift : D.stateQuantumShift (PDCode.cubeState (insert c S₁)) =
        D.stateQuantumShift (PDCode.cubeState S₁) + 1 := by
      rw [D.stateQuantumShift_cubeState, D.stateQuantumShift_cubeState, hcard]
      ring
    have hM : khovanovMatrix D hD K ⟨PDCode.cubeState (insert c S₁), l₂⟩
        ⟨PDCode.cubeState S₁, l₁⟩ = 0 :=
      by_contra fun hne => hj (khovanovMatrix_qDeg D hD K hne)
    have hE : (Khovanov.circleBasis K _).repr
        (D.toPDCode.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁)) l₂ = 0 := by
      by_contra hne
      have hdeg := labelingQuantumDegree_of_resolutionEdgeMap_ne_zero D K l₁ l₂ hst hc hsaddle hne
      apply hj
      simp only [OrientedPDCode.enhancedQuantumDegree_def]
      omega
    rw [hM, hE, smul_zero]

/-- **The entries of `d_Kh` away from the edges of the cube vanish.** If the state `s₂` is not
obtained from `s₁` by changing a single crossing from the `A`-smoothing (`true`) to the
`B`-smoothing (`false`), then all entries of `d_Kh` from `s₁` to `s₂` are zero. -/
theorem khovanovMatrix_eq_zero_of_not_edge {s₁ s₂ : Fin n → Bool}
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool)
    (hnot : ¬ ∃ c : Fin n, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k) :
    khovanovMatrix D hD K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0 := by
  classical
  by_contra hne
  -- Write the two states as the states of vertices `S₁` and `S₂` of the cube.
  obtain ⟨S₁, rfl⟩ := PDCode.cubeState_bijective.surjective s₁
  obtain ⟨S₂, rfl⟩ := PDCode.cubeState_bijective.surjective s₂
  -- Some term of the sum of `khovanovComplex_d_single_apply` is nonzero, so `S₂ = S₁ ∪ {a}`.
  rw [khovanovMatrix_cubeState_apply D hD K l₁ l₂ (khovanovMatrix_hDeg D hD K hne)
    (khovanovMatrix_qDeg D hD K hne), khovanovComplex_d_single_apply] at hne
  dsimp only [enhancedStateAtOfCube] at hne
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have haS₁ : a.val ∉ S₁ := Finset.mem_compl.mp a.property
  obtain rfl : insert a.val S₁ = S₂ := by_contra fun hT => ha (dite_eq_right hT)
  exact hnot ⟨a.val, PDCode.cubeState_eq_true_iff.mpr haS₁,
    PDCode.cubeState_eq_false_iff.mpr (Finset.mem_insert_self a.val S₁),
    PDCode.cubeState_eq_of_covBy (Finset.covBy_insert haS₁) haS₁
      (Finset.mem_insert_self a.val S₁)⟩

/-- **The decomposition `d_Kh = d_Kh^0 + d_Kh^{-2}`** (Section 1). For a planar diagram `D` with a
marked point `cut`, every nonzero entry of the Khovanov differential preserves the annular grading
or lowers it by two. -/
theorem khovanovMatrix_annular_shift (cut : AnnularCut D.toPDCode)
    {e₂ e₁ : D.toPDCode.EnhancedState} (hne : khovanovMatrix D hD K e₂ e₁ ≠ 0) :
    cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ ∨
    cut.enhancedAnnularDegree e₂ = cut.enhancedAnnularDegree e₁ - 2 := by
  obtain ⟨s₁, l₁⟩ := e₁
  obtain ⟨s₂, l₂⟩ := e₂
  -- A nonzero entry lies along an edge of the cube, where it is a coefficient of the edge map.
  obtain ⟨c, hc0, hc1, hst⟩ :
      ∃ c : Fin n, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k :=
    by_contra fun h => hne (khovanovMatrix_eq_zero_of_not_edge D hD K l₁ l₂ h)
  rw [khovanovMatrix_apply_edge D hD K l₁ l₂ hc0 hc1 hst] at hne
  exact labelingAnnularDegree_of_resolutionEdgeMap_ne_zero D K cut l₁ l₂ hst _ _
    (right_ne_zero_of_smul hne)

/-- **The Khovanov differential squares to zero**: `d_Kh ^ 2 = 0` for the matrix `khovanovMatrix`
on all enhanced states. -/
theorem khovanovMatrix_mul_self :
    khovanovMatrix D hD K * khovanovMatrix D hD K = 0 := by
  classical
  ext e₃ e₁
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases h13 : D.stateCochainDegree e₃.fst = D.stateCochainDegree e₁.fst + 2 ∧
      D.enhancedQuantumDegree e₃ = D.enhancedQuantumDegree e₁
  · -- Place `e₁` and `e₃` in their bidegrees `(i, j)` and `(i + 2, j)`.
    obtain ⟨i, j, e₁', e₃', rfl, rfl⟩ : ∃ (i j : ℤ) (e₁' : D.EnhancedStateAt i j)
        (e₃' : D.EnhancedStateAt (i + 2) j), (D.enhancedStateAtEquiv i j e₁').val = e₁ ∧
          (D.enhancedStateAtEquiv (i + 2) j e₃').val = e₃ :=
      ⟨D.stateCochainDegree e₁.fst, D.enhancedQuantumDegree e₁,
        (D.enhancedStateAtEquiv _ _).symm ⟨e₁, rfl, rfl⟩,
        (D.enhancedStateAtEquiv _ _).symm ⟨e₃, h13⟩,
        by rw [Equiv.apply_symm_apply], by rw [Equiv.apply_symm_apply]⟩
    -- In TauCeti's complex `d ∘ d = 0`. Expand the coordinate at `e₃'` of `d (d e₁')` in the
    -- basis of enhanced states of the chain group in between.
    have hdd : ∑ e₂' : D.EnhancedStateAt (i + 1) j,
        enhancedStateCoord D hD K
          (((D.khovanovComplex hD K j).d (i + 1) (i + 2)).hom (enhancedStateVec D hD K e₂')) e₃' *
        enhancedStateCoord D hD K
          (((D.khovanovComplex hD K j).d i (i + 1)).hom (enhancedStateVec D hD K e₁')) e₂' =
        0 := by
      have h0 : enhancedStateCoord D hD K
          (((D.khovanovComplex hD K j).d (i + 1) (i + 2)).hom
            (((D.khovanovComplex hD K j).d i (i + 1)).hom (enhancedStateVec D hD K e₁'))) e₃' =
          0 := by
        rw [← ModuleCat.comp_apply, (D.khovanovComplex hD K j).d_comp_d]
        simp [enhancedStateCoord]
      rw [← sum_enhancedStateCoord_smul_enhancedStateVec D hD K
        (((D.khovanovComplex hD K j).d i (i + 1)).hom (enhancedStateVec D hD K e₁')),
        map_sum, enhancedStateCoord_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun e₂' _ => ?_
      rw [map_smul, enhancedStateCoord_smul, mul_comm]
    -- The entries of `d_Kh` in the sum vanish unless the middle state has bidegree `(i + 1, j)`,
    -- and then they are the coordinates above.
    rw [← hdd]
    symm
    refine Finset.sum_bij_ne_zero (fun e₂' _ _ => (D.enhancedStateAtEquiv (i + 1) j e₂').val)
      (fun _ _ _ => Finset.mem_univ _)
      (fun a₁ _ _ a₂ _ _ h => (D.enhancedStateAtEquiv (i + 1) j).injective (Subtype.ext h))
      ?_ ?_
    · intro e₂ _ hne
      have hne1 : khovanovMatrix D hD K e₂ (D.enhancedStateAtEquiv i j e₁').val ≠ 0 :=
        right_ne_zero_of_mul hne
      have h₂ : D.stateCochainDegree e₂.fst = i + 1 ∧ D.enhancedQuantumDegree e₂ = j :=
        ⟨by rw [khovanovMatrix_hDeg D hD K hne1, (D.enhancedStateAtEquiv i j e₁').property.left],
          by rw [khovanovMatrix_qDeg D hD K hne1, (D.enhancedStateAtEquiv i j e₁').property.right]⟩
      refine ⟨(D.enhancedStateAtEquiv (i + 1) j).symm ⟨e₂, h₂⟩, Finset.mem_univ _, ?_,
        by rw [Equiv.apply_symm_apply]⟩
      rw [← khovanovMatrix_apply_at D hD K (by omega) _ e₃',
        ← khovanovMatrix_apply_at D hD K rfl e₁' _, Equiv.apply_symm_apply]
      exact hne
    · intro e₂' _ _
      rw [khovanovMatrix_apply_at D hD K (by omega) e₂' e₃',
        khovanovMatrix_apply_at D hD K rfl e₁' e₂']
  · -- Otherwise each term of the sum vanishes for degree reasons.
    refine Finset.sum_eq_zero fun e₂ _ => ?_
    by_contra hne
    have h1 := right_ne_zero_of_mul hne
    have h2 := left_ne_zero_of_mul hne
    have hh1 := khovanovMatrix_hDeg D hD K h1
    have hq1 := khovanovMatrix_qDeg D hD K h1
    have hh2 := khovanovMatrix_hDeg D hD K h2
    have hq2 := khovanovMatrix_qDeg D hD K h2
    exact h13 ⟨by omega, by omega⟩

/-! ### The complex of Lemma 1.1 -/

/-- The Khovanov complex of a planar diagram `D` with a marked point `cut`, in the basis of
enhanced states: each enhanced state has a tridegree `(s, q, a)`, and the differential
`khovanovMatrix` raises `s` by one, preserves `q`, and preserves `a` or lowers it by two. -/
@[expose] def annularFilteredComplex (cut : AnnularCut D.toPDCode) :
    AnnularFilteredComplex K where
  Basis := D.toPDCode.EnhancedState
  fintypeBasis := inferInstance
  decEqBasis := inferInstance
  hDeg := fun e => D.stateCochainDegree e.fst
  qDeg := fun e => D.enhancedQuantumDegree e
  aDeg := fun e => cut.enhancedAnnularDegree e
  d := khovanovMatrix D hD K
  d_hDeg := fun _ _ h => khovanovMatrix_hDeg D hD K h
  d_qDeg := fun _ _ h => khovanovMatrix_qDeg D hD K h
  d_aDeg := fun _ _ h => khovanovMatrix_annular_shift D hD K cut h
  d_sq := khovanovMatrix_mul_self D hD K

/-- **Lemma 1.1, the complex**: the Khovanov chain groups of a planar diagram `D` with a marked
point `cut`, tensored with `K[β]`, with the differential `d̃ = d_Kh^0 + β d_Kh^{-2}`. This is a
graded complex of free `K[β]`-modules, where `β` has annular grading `+2`. -/
@[expose] def annularDeformedComplex (cut : AnnularCut D.toPDCode) :
    GradedFreePolyComplex K :=
  (annularFilteredComplex D hD K cut).deformToPolyComplex

end KhovanovMatrix

/-! ### Khovanov homology at `β = 1` -/

section HomologyComparison

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
variable (K : Type) [Field K] (cut : AnnularCut D.toPDCode)

/-- At `β = 1` the differential `d_Kh^0 + β d_Kh^{-2}` of `annularDeformedComplex` is the Khovanov
differential `d_Kh`. -/
theorem annularDeformedComplex_evalOne_d (e₂ e₁ : D.toPDCode.EnhancedState) :
    ((annularDeformedComplex D hD K cut).d e₂ e₁).eval 1 = khovanovMatrix D hD K e₂ e₁ :=
  (annularFilteredComplex D hD K cut).dDeformed_eval_one e₂ e₁

/-- At `β = 1`, the chain group of `annularDeformedComplex` in bidegree `(s, q)` is the chain
group `(D.khovanovComplex hD K q).X s` of TauCeti's Khovanov complex. -/
def evalOneGroupEquivKhovanovX (s q : ℤ) :
    (annularDeformedComplex D hD K cut).EvalOneGroup s q ≃ₗ[K] (D.khovanovComplex hD K q).X s :=
  (LinearEquiv.funCongrLeft K K (D.enhancedStateAtEquiv s q)).trans
    (enhancedFunsEquivKhovanovX D hD K s q)

/-- The identification `evalOneGroupEquivKhovanovX` of chain groups commutes with the
differentials from degree `s` to degree `s + 1`. -/
theorem evalOneGroupEquivKhovanovX_comm (s q : ℤ)
    (v : (annularDeformedComplex D hD K cut).EvalOneGroup s q) :
    evalOneGroupEquivKhovanovX D hD K cut (s + 1) q
        ((annularDeformedComplex D hD K cut).evalOneD s q v) =
      ((D.khovanovComplex hD K q).d s (s + 1)).hom
        (evalOneGroupEquivKhovanovX D hD K cut s q v) := by
  classical
  -- Compare the coordinates of both sides at an enhanced state `e₂'` of bidegree `(s + 1, q)`.
  apply (enhancedFunsEquivKhovanovX D hD K (s + 1) q).symm.injective
  funext e₂'
  have hlhs : (enhancedFunsEquivKhovanovX D hD K (s + 1) q).symm
      (evalOneGroupEquivKhovanovX D hD K cut (s + 1) q
        ((annularDeformedComplex D hD K cut).evalOneD s q v)) =
      fun e => ((annularDeformedComplex D hD K cut).evalOneD s q v)
        (D.enhancedStateAtEquiv (s + 1) q e) :=
    (enhancedFunsEquivKhovanovX D hD K (s + 1) q).symm_apply_apply _
  have hrhs : (enhancedFunsEquivKhovanovX D hD K (s + 1) q).symm
      (((D.khovanovComplex hD K q).d s (s + 1)).hom
        (evalOneGroupEquivKhovanovX D hD K cut s q v)) e₂' =
      ∑ e₁' : D.EnhancedStateAt s q, v (D.enhancedStateAtEquiv s q e₁') *
        enhancedStateCoord D hD K
          (((D.khovanovComplex hD K q).d s (s + 1)).hom (enhancedStateVec D hD K e₁')) e₂' := by
    -- Unfold the two identifications: `v` corresponds to `∑ e₁', v e₁' • enhancedStateVec e₁'`.
    change enhancedStateCoord D hD K
      (((D.khovanovComplex hD K q).d s (s + 1)).hom
        (∑ e₁' : D.EnhancedStateAt s q,
          v (D.enhancedStateAtEquiv s q e₁') • enhancedStateVec D hD K e₁')) e₂' = _
    simp only [map_sum, map_smul, enhancedStateCoord_sum, enhancedStateCoord_smul]
  rw [hlhs, hrhs]
  -- The left-hand side is a product of the matrix of `d_Kh` with the vector `v`.
  dsimp only [GradedFreePolyComplex.evalOneD, GradedFreePolyComplex.evalOneLin,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, GradedFreePolyComplex.evalOneMat]
  let eEquiv : D.EnhancedStateAt s q ≃ (annularDeformedComplex D hD K cut).BidegIdx s q :=
    D.enhancedStateAtEquiv s q
  rw [← Equiv.sum_comp eEquiv]
  refine Finset.sum_congr rfl fun e₁' _ => ?_
  -- Unfold `Matrix.of_apply` on the left and `enhancedStateCoord` on the right.
  change ((annularDeformedComplex D hD K cut).d (D.enhancedStateAtEquiv (s + 1) q e₂').val
      (eEquiv e₁').val).eval 1 * v (eEquiv e₁') =
    v (eEquiv e₁') * enhancedStateCoord D hD K
      (((D.khovanovComplex hD K q).d s (s + 1)).hom (enhancedStateVec D hD K e₁')) e₂'
  rw [mul_comm]
  congr 1
  exact (annularDeformedComplex_evalOne_d D hD K cut _ _).trans
    (khovanovMatrix_apply_at D hD K rfl e₁' e₂')

/-- The identification `evalOneGroupEquivKhovanovX` of chain groups commutes with the
differentials from degree `s - 1` to degree `s`. -/
theorem evalOneGroupEquivKhovanovX_comm_prev (s q : ℤ)
    (v : (annularDeformedComplex D hD K cut).EvalOneGroup (s - 1) q) :
    evalOneGroupEquivKhovanovX D hD K cut s q
        ((annularDeformedComplex D hD K cut).evalOneDPrev s q v) =
      ((D.khovanovComplex hD K q).d (s - 1) s).hom
        (evalOneGroupEquivKhovanovX D hD K cut (s - 1) q v) := by
  have h := evalOneGroupEquivKhovanovX_comm D hD K cut (s - 1) q v
  -- Replace the target degree `s - 1 + 1` of `h` by `s`.
  have hgen : ∀ (t : ℤ) (ht : s - 1 + 1 = t),
      evalOneGroupEquivKhovanovX D hD K cut t q
          (GradedFreePolyComplex.evalOneLin (annularDeformedComplex D hD K cut).d t (s - 1) q v) =
        ((D.khovanovComplex hD K q).d (s - 1) t).hom
          (evalOneGroupEquivKhovanovX D hD K cut (s - 1) q v) := by
    rintro _ rfl
    exact h
  exact hgen s (by omega)

/-- At `β = 1` the deformed complex is the Khovanov complex: the homology of
`annularDeformedComplex D hD K cut` at `β = 1` in bidegree `(s, q)` is isomorphic to the Khovanov
homology `TauCeti.OrientedPDCode.khovanovHomology D hD K s q`. -/
def evalOneCohomEquivKhovanovHomology (s q : ℤ) :
    (annularDeformedComplex D hD K cut).EvalOneCohom s q ≃ₗ[K]
      D.khovanovHomology hD K s q := by
  let C := annularDeformedComplex D hD K cut
  let Kx := D.khovanovComplex hD K q
  let S := Kx.sc' (s - 1) s (s + 1)
  let ePrev : C.EvalOneGroup (s - 1) q ≃ₗ[K] S.X₁ :=
    evalOneGroupEquivKhovanovX D hD K cut (s - 1) q
  let eCurr : C.EvalOneGroup s q ≃ₗ[K] S.X₂ :=
    evalOneGroupEquivKhovanovX D hD K cut s q
  let eNext : C.EvalOneGroup (s + 1) q ≃ₗ[K] S.X₃ :=
    evalOneGroupEquivKhovanovX D hD K cut (s + 1) q
  have hcomm_curr : ∀ v, eNext (C.evalOneD s q v) = S.g.hom (eCurr v) :=
    evalOneGroupEquivKhovanovX_comm D hD K cut s q
  have hcomm_prev : ∀ u, eCurr (C.evalOneDPrev s q u) = S.f.hom (ePrev u) :=
    evalOneGroupEquivKhovanovX_comm_prev D hD K cut s q
  have hcyc : ∀ v, v ∈ C.EvalOneCycles s q ↔ eCurr v ∈ LinearMap.ker S.g.hom := by
    intro v
    simp only [GradedFreePolyComplex.EvalOneCycles, LinearMap.mem_ker]
    rw [← hcomm_curr v]
    exact ⟨fun h => by rw [h, map_zero], fun h => eNext.injective (by rw [h, map_zero])⟩
  let cycEquiv : C.EvalOneCycles s q ≃ₗ[K] LinearMap.ker S.g.hom :=
    { toFun := fun v => ⟨eCurr v.val, (hcyc v.val).mp v.property⟩
      invFun := fun w => ⟨eCurr.symm w.val, (hcyc _).mpr (by simp [w.property])⟩
      left_inv := fun v => Subtype.ext (eCurr.symm_apply_apply v.val)
      right_inv := fun w => Subtype.ext (eCurr.apply_symm_apply w.val)
      map_add' := fun _ _ => Subtype.ext (map_add eCurr _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul eCurr _ _) }
  have hbnd : (C.EvalOneBoundaries s q).map cycEquiv.toLinearMap =
      LinearMap.range S.moduleCatToCycles := by
    ext ⟨w, hw⟩
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨v, hv⟩, ⟨u, hu⟩, hEq⟩
      refine ⟨ePrev u, Subtype.ext ?_⟩
      have hvw : eCurr v = w := congrArg Subtype.val hEq
      have hdu : C.evalOneDPrev s q u = v := hu
      -- `S.moduleCatToCycles` coerces to `S.f.hom` on underlying elements.
      change S.f.hom (ePrev u) = w
      rw [← hvw, ← hdu]
      exact (hcomm_prev u).symm
    · rintro ⟨u', hu'⟩
      refine ⟨cycEquiv.symm ⟨w, hw⟩, ?_, cycEquiv.apply_symm_apply _⟩
      refine ⟨ePrev.symm u', ?_⟩
      apply eCurr.injective
      rw [hcomm_prev, ePrev.apply_symm_apply]
      have hval : S.f.hom u' = w := congrArg Subtype.val hu'
      simpa [cycEquiv] using hval
  have h1 : C.EvalOneCohom s q ≃ₗ[K]
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    Submodule.Quotient.equiv _ _ cycEquiv hbnd
  have h2 : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[K]
      S.homology :=
    S.moduleCatLeftHomologyData.homologyIso.symm.toLinearEquiv
  have h3 : S.homology ≃ₗ[K] D.khovanovHomology hD K s q :=
    (HomologicalComplex.homologyIsoSc' Kx (s - 1) s (s + 1)
      (by simp) (by simp)).symm.toLinearEquiv
  exact h1.trans (h2.trans h3)

/-- **Theorem 1.5, first part, for a link diagram**: forgetting the annular grading of `W_0`
recovers the usual Khovanov homology of the link:
`dim Kh^{s, q}(D) = ∑_a dim W_0^{s, q, a}`.

Here `D` is a planar diagram with a marked point `cut`, the `W_i` are those of its deformed
complex `annularDeformedComplex D hD K cut`, and Khovanov homology is
`TauCeti.OrientedPDCode.khovanovHomology`. -/
theorem finrank_khovanovHomology_eq_sum_dimW_zero (s q : ℤ) :
    Module.finrank K (D.khovanovHomology hD K s q) =
      ∑ a ∈ (annularDeformedComplex D hD K cut).annularSupport,
        (annularDeformedComplex D hD K cut).dimW 0 s q a := by
  rw [← LinearEquiv.finrank_eq (evalOneCohomEquivKhovanovHomology D hD K cut s q)]
  exact (annularDeformedComplex D hD K cut).finrank_evalOneCohom_eq_sum_dimW_zero s q

/-- **Theorem 1.5, second part, for a link diagram**: the direct sum
`W_0 ⊕ ⨁_{i ≥ 1} (K ⊕ t z^{-2i} K) ⊗ W_i` recovers the triply graded sutured annular Khovanov
homology of the link, that is, the homology of `d_Kh^0`:
`dim SKh^{s, q, a}(D) = dim W_0^{s, q, a} + ∑_{i ≥ 1} (dim W_i^{s, q, a} +
dim W_i^{s - 1, q, a + 2i})`.

At `β = 0` the differential `d_Kh^0 + β d_Kh^{-2}` of `annularDeformedComplex D hD K cut` is
`d_Kh^0`, so its homology `EvalZeroCohom` is sutured annular Khovanov homology. -/
theorem finrank_suturedAnnular_eq_dimW (s q a : ℤ) :
    Module.finrank K ((annularDeformedComplex D hD K cut).EvalZeroCohom s q a) =
      (annularDeformedComplex D hD K cut).dimW 0 s q a +
        ∑ i ∈ Finset.Icc 1 (annularDeformedComplex D hD K cut).maxTorsionOrder,
          ((annularDeformedComplex D hD K cut).dimW i s q a +
           (annularDeformedComplex D hD K cut).dimW i (s - 1) q (a + 2 * (i : ℤ))) :=
  (annularDeformedComplex D hD K cut).finrank_evalZeroCohom_eq_dimW s q a

/-- **The pages of the spectral sequence, for a link diagram** (end of Section 1): for `j ≥ 1`
the page `E_j` of the spectral sequence from sutured annular Khovanov homology to Khovanov
homology is `W_0 ⊕ ⨁_{k ≥ j/2} (K ⊕ t z^{-2k} K) ⊗ W_k`. See
`GradedFreePolyComplex.finrank_spectralPage_eq_dimW`. -/
theorem finrank_annularSpectralPage_eq_dimW (r : ℕ) (s q p : ℤ) :
    Module.finrank K ((annularDeformedComplex D hD K cut).SpectralPage (r + 1) s q p) =
      (annularDeformedComplex D hD K cut).dimW 0 s q p +
        ∑ i ∈ (Finset.Icc 1 (annularDeformedComplex D hD K cut).maxTorsionOrder).filter
            (fun k => r + 1 ≤ 2 * k),
          ((annularDeformedComplex D hD K cut).dimW i s q p +
           (annularDeformedComplex D hD K cut).dimW i (s - 1) q (p + 2 * (i : ℤ))) :=
  (annularDeformedComplex D hD K cut).finrank_spectralPage_eq_dimW r s q p

end HomologyComparison

/-! ### Closed braids -/

section BraidClosure

variable {n : ℕ}

/-- The marked point on the braid axis of the closure of a braid word `w`. A ray from the axis
crosses the closing arc `TauCeti.BraidWord.closingHalfEdge` of every strand that meets a crossing,
and every strand that meets no crossing is a circle around the axis. -/
@[expose] def braidAnnularCut (w : BraidWord n) : AnnularCut w.closure.toPDCode where
  rayHalfEdges :=
    Finset.univ.biUnion fun p : Fin n =>
      if h : w.crossingsAt p ≠ [] then {w.closingHalfEdge p h} else ∅
  disjoint_edgePair := by
    intro h hh hpair
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hh hpair
    rcases hh with ⟨p, hp⟩
    rcases hpair with ⟨q, hq⟩
    split_ifs at hp with hpne
    · split_ifs at hq with hqne
      · simp only [Finset.mem_singleton] at hp hq
        subst hp
        exact w.closingHalfEdge_ne_edgePair_closingHalfEdge p q hpne hqne hq.symm
      · simp at hq
    · simp at hp
  circleWeight := fun _ => 1

/-- The Khovanov complex of the closure of a braid word `w`, in the basis of enhanced states with
their tridegrees `(s, q, a)`, the braid closing around the puncture. -/
@[expose] def braidAnnularFilteredComplex (w : BraidWord n) (K : Type) [CommRing K] :
    AnnularFilteredComplex K :=
  annularFilteredComplex w.closure w.isPlanar_closure K (braidAnnularCut w)

/-- The complex of Lemma 1.1 for the closure of a braid word `w`, the braid closing around the
puncture. -/
@[expose] def braidAnnularDeformedComplex (w : BraidWord n) (K : Type) [CommRing K] :
    GradedFreePolyComplex K :=
  annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)

/-- `dim W_i^{s, q, a}` for the closure of the braid word `w`, with the braid closing around the
puncture: the invariant `dimW` of the complex `braidAnnularDeformedComplex w K`. -/
@[expose] def braidDimW (w : BraidWord n) (K : Type) [Field K] (i : ℕ) (s q a : ℤ) : ℕ :=
  (braidAnnularDeformedComplex w K).dimW i s q a

end BraidClosure

end Papers.arxiv_1505_04484
