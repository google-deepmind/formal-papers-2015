module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen,
"An introduction to coding sequences of graphs", arXiv:1505.04602 (2015-05-18),
https://arxiv.org/abs/1505.04602v4. Copyright © 2015 Shamik Ghosh, Raibatak Sen Gupta, and M. K.
Sen.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or licensor is implied.
See README.md. -/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_1505_04602.BinaryMatroid
public import Papers.arxiv_1505_04602.Defs

import Papers.arxiv_1505_04602.GraphCharacterizations

/-!
# Segment Binary Matroids and Characterizations of Simple Graphic Matroids

This module formalizes the segment binary matroid theory and characterizations of simple graphic
matroids from Section 3 of Shamik Ghosh, Raibatak Sen Gupta, and M. K. Sen,
*An introduction to coding sequences of graphs* (`arXiv:1505.04602v4`), in Lean 4 under
standard Lean axioms:

1. **Segment binary matroids and consecutive-$1$'s columns**: matrices over $\mathbb{Z}_2$ whose
   columns satisfy the consecutive $1$'s property (`HasConsecutiveOnesCols`), simple segment
   matrices (`IsSimpleSegmentMatrix`), and equivalence between simple segment column matroids and
   set binary matroids $M[S]$ with $S \subseteq C(n - 1)$.
2. **Cycle matroid isomorphism $M[G] \cong M[\beta(G, n)]$**: every coding sequence $\beta(G, n)$
   of an $n$-vertex simple graph $G$ yields a canonical matroid isomorphism between the graphic
   matroid `G.graphicMatroid` and `setBinaryMatroid (codingFinset G σ)`.
3. **Characterization of simple graphic matroids**: a matroid is simple graphic (`IsSimpleGraphic`)
   if and only if it is isomorphic to a simple segment binary matroid, and for a simple binary
   column matroid $M[A]$ of order $(n - 1) \times m$, if and only if $m \le \binom{n}{2}$ and $P A$
   has consecutive $1$'s in every column for some nonsingular matrix $P$ (equivalently, via a
   finite sequence of elementary row operations).
4. **Sharpness and non-vacuity witnesses**: the Fano matroid $F_7 = M[\mathrm{fanoMatrix}]$ is a
   simple binary matroid that is not simple graphic ($m = 7 > \binom{4}{2}$), whereas row-scrambled
   coding matrices of non-tree simple graphs recover consecutive-$1$'s columns under elementary row
   operations.

## Main declarations

- `Papers.arxiv_1505_04602.HasConsecutiveOnesCols`,
  `Papers.arxiv_1505_04602.IsSimpleSegmentMatrix`,
  `Papers.arxiv_1505_04602.isSimpleSegmentMatrix_iff_injective_and_cols`,
  `Papers.arxiv_1505_04602.isSimpleSegmentMatrix_matrixOfFinset`,
  `Papers.arxiv_1505_04602.isSimpleSegmentMatrix_matrixOfFinset_codingFinset`,
  `Papers.arxiv_1505_04602.range_transpose_subset_consecutiveOnesSet_of_isSimpleSegmentMatrix`:
  consecutive-$1$'s column property, simple segment binary matroid representations, and $C(n - 1)$
  set correspondences.
- `Papers.arxiv_1505_04602.graphicMatroidIsoSetBinaryMatroid`,
  `Papers.arxiv_1505_04602.graphicMatroid_isIso_setBinaryMatroid`,
  `Papers.arxiv_1505_04602.graphicMatroid_isIso_of_isCodingSequence`,
  `Papers.arxiv_1505_04602.graphicMatroid_isIso_canonicalCodeFinset`:
  bundled and propositional matroid isomorphisms $M[G] \cong M[\beta(G, n)]$.
- `Papers.arxiv_1505_04602.IsSimpleGraphic`,
  `Papers.arxiv_1505_04602.graphicMatroid_simple`,
  `Papers.arxiv_1505_04602.IsSimpleGraphic.simple`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_iff_exists_isSimpleSegmentMatrix`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_iff_exists_subset_consecutiveOnesSet`:
  simple graphic matroids and their characterization via simple segment binary matroids.
- `Papers.arxiv_1505_04602.IsSimpleGraphic.exists_fin_of_rank_le`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_columnMatroid_iff`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_columnMatroid_iff_rowOpReachable`:
  rank-bounded vertex realization, nonsingular $P A$ characterization with column bound
  $m \le \binom{n}{2}$, and elementary row operation characterization.
- `Papers.arxiv_1505_04602.fanoMatrix`,
  `Papers.arxiv_1505_04602.not_isSimpleGraphic_columnMatroid_fanoMatrix`,
  `Papers.arxiv_1505_04602.pawScrambledMatrix`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_columnMatroid_pawScrambledMatrix`:
  Fano matroid $F_7$ non-graphicness witness and row-scrambled paw graph positive witness.

## Source correspondence

- Section 3, Definition 4 (segment binary matroid, line 350) and Remark 2
  (`code_sg_lncs.tex`, lines 350–356):
  `Papers.arxiv_1505_04602.HasConsecutiveOnesCols`,
  `Papers.arxiv_1505_04602.IsSimpleSegmentMatrix`,
  `Papers.arxiv_1505_04602.isSimpleSegmentMatrix_iff_injective_and_cols`,
  `Papers.arxiv_1505_04602.setBinaryMatroid_simple_of_subset_consecutiveOnesSet`,
  `Papers.arxiv_1505_04602.isSimpleSegmentMatrix_matrixOfFinset`,
  `Papers.arxiv_1505_04602.isSimpleSegmentMatrix_matrixOfFinset_codingFinset`,
  `Papers.arxiv_1505_04602.range_transpose_subset_consecutiveOnesSet_of_isSimpleSegmentMatrix`.
- Section 3, Lemma 2 (`code_sg_lncs.tex`, lines 394–400):
  `Papers.arxiv_1505_04602.graphicMatroidIsoSetBinaryMatroid`,
  `Papers.arxiv_1505_04602.graphicMatroid_isIso_setBinaryMatroid`,
  `Papers.arxiv_1505_04602.graphicMatroid_isIso_of_isCodingSequence`,
  `Papers.arxiv_1505_04602.graphicMatroid_isIso_canonicalCodeFinset`.
- Section 3, Theorem 3 (`code_sg_lncs.tex`, lines 345, 402–411):
  `Papers.arxiv_1505_04602.IsSimpleGraphic`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_iff_exists_fintype`,
  `Papers.arxiv_1505_04602.graphicMatroid_simple`,
  `Papers.arxiv_1505_04602.IsSimpleGraphic.simple`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_iff_exists_subset_consecutiveOnesSet`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_iff_exists_isSimpleSegmentMatrix`.
- Section 3, Corollary 8 (nonsingular $P A$ characterization, `code_sg_lncs.tex`, lines 413–419):
  `Papers.arxiv_1505_04602.IsSimpleGraphic.exists_fin_of_rank_le`,
  `Papers.arxiv_1505_04602.isSimpleGraphic_columnMatroid_iff`.
- Section 3, Remark 3 (elementary row operations, `code_sg_lncs.tex`, lines 421–423):
  `Papers.arxiv_1505_04602.isSimpleGraphic_columnMatroid_iff_rowOpReachable`.
-/

public section

namespace Papers.arxiv_1505_04602

open scoped Papers.arxiv_1505_04602
open Set Function Matrix

/-! ### 1. Segment Binary Matroids and Consecutive-1's Columns -/

section SegmentBinaryMatroids

/-- An $r \times m$ matrix $A$ over $\mathbb{Z}_2$ satisfies the *consecutive $1$'s property for
columns* if every column `A.transpose j` (`j : Fin m`) satisfies `HasConsecutiveOnes`. -/
@[expose] def HasConsecutiveOnesCols {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) : Prop :=
  ∀ j : Fin m, HasConsecutiveOnes (A.transpose j)

/-- Definitional unfolding of `HasConsecutiveOnesCols`. -/
theorem hasConsecutiveOnesCols_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) :
    HasConsecutiveOnesCols A ↔ ∀ j : Fin m, HasConsecutiveOnes (A.transpose j) := Iff.rfl

@[grind =]
theorem hasConsecutiveOnesCols_iff {r m : ℕ} {A : Matrix (Fin r) (Fin m) (ZMod 2)} :
    HasConsecutiveOnesCols A ↔ ∀ j : Fin m, HasConsecutiveOnes (A.transpose j) := Iff.rfl

/-- Decidable instance for `HasConsecutiveOnesCols`. -/
scoped instance instDecidableHasConsecutiveOnesCols {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 2)) : Decidable (HasConsecutiveOnesCols A) :=
  @decidable_of_iff (∀ j : Fin m, HasConsecutiveOnes (fun i ↦ A i j))
    (HasConsecutiveOnesCols A) Iff.rfl
    (@Nat.decidableForallFin m (fun j ↦ HasConsecutiveOnes (fun i ↦ A i j))
      (fun j ↦ instDecidableHasConsecutiveOnes (fun i ↦ A i j)))

/-- An $r \times m$ matrix $A$ over $\mathbb{Z}_2$ represents a *simple segment binary matroid* if
its column matroid `columnMatroid A` is simple and $A$ satisfies `HasConsecutiveOnesCols`. -/
def IsSimpleSegmentMatrix {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) : Prop :=
  (columnMatroid A).Simple ∧ HasConsecutiveOnesCols A

/-- Definitional unfolding of `IsSimpleSegmentMatrix`. -/
theorem isSimpleSegmentMatrix_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) :
    IsSimpleSegmentMatrix A ↔ (columnMatroid A).Simple ∧ HasConsecutiveOnesCols A := Iff.rfl

/-- Because every vector satisfying `HasConsecutiveOnes` is nonzero, `IsSimpleSegmentMatrix A`
holds if and only if the columns of $A$ are pairwise distinct (`Function.Injective A.transpose`)
and satisfy `HasConsecutiveOnesCols A`. -/
theorem isSimpleSegmentMatrix_iff_injective_and_cols {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) (ZMod 2)} :
    IsSimpleSegmentMatrix A ↔ Function.Injective A.transpose ∧ HasConsecutiveOnesCols A := by
  rw [isSimpleSegmentMatrix_def, columnMatroid_simple_iff]
  refine ⟨fun ⟨⟨_, hinj⟩, hcols⟩ ↦ ⟨hinj, hcols⟩, fun ⟨hinj, hcols⟩ ↦ ⟨⟨?_, hinj⟩, hcols⟩⟩
  intro j
  exact ((hasConsecutiveOnes_def _).mp (hcols j)).1

/-- Every subset $S \subseteq C(d)$ of consecutive-$1$'s vectors defines a simple set binary
matroid `setBinaryMatroid S`. -/
theorem setBinaryMatroid_simple_of_subset_consecutiveOnesSet {d : ℕ}
    {S : Set (Fin d → ZMod 2)} (hS : S ⊆ consecutiveOnesSet d) :
    (setBinaryMatroid S).Simple :=
  setBinaryMatroid_simple_iff.mpr fun h0 ↦
    not_hasConsecutiveOnes_zero d (mem_consecutiveOnesSet.mp (hS h0))

/-- For any finite subset $S \subseteq C(d)$, its canonical matrix `matrixOfFinset S` satisfies
`IsSimpleSegmentMatrix` and `setBinaryMatroid (S : Set _)` is simple. -/
theorem isSimpleSegmentMatrix_matrixOfFinset {d : ℕ} {S : Finset (Fin d → ZMod 2)}
    (hS : (S : Set (Fin d → ZMod 2)) ⊆ consecutiveOnesSet d) :
    IsSimpleSegmentMatrix (matrixOfFinset S) ∧
      (setBinaryMatroid (S : Set (Fin d → ZMod 2))).Simple := by
  refine ⟨isSimpleSegmentMatrix_iff_injective_and_cols.mpr
    ⟨injective_transpose_matrixOfFinset S, hasConsecutiveOnesCols_iff.mpr fun j ↦ ?_⟩,
    setBinaryMatroid_simple_of_subset_consecutiveOnesSet hS⟩
  rw [transpose_matrixOfFinset_apply]
  exact mem_consecutiveOnesSet.mp (hS (S.equivFin.symm j).2)

/-- For any finite simple graph $G$ and vertex labeling $\sigma : V \simeq \mathrm{Fin}\,n$, the
coding matrix `matrixOfFinset (codingFinset G σ)` satisfies `IsSimpleSegmentMatrix`. -/
theorem isSimpleSegmentMatrix_matrixOfFinset_codingFinset {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (σ : V ≃ Fin n) :
    IsSimpleSegmentMatrix (matrixOfFinset (codingFinset G σ)) :=
  (isSimpleSegmentMatrix_matrixOfFinset
    (coe_codingFinset G σ ▸ codingSet_subset_consecutiveOnesSet G σ)).1

/-- For any finite simple graph $G$ and vertex labeling $\sigma : V \simeq \mathrm{Fin}\,n$, the
set binary matroid `setBinaryMatroid (codingFinset G σ)` is simple. -/
theorem setBinaryMatroid_codingFinset_simple {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (σ : V ≃ Fin n) :
    (setBinaryMatroid (codingFinset G σ : Set (Fin (n - 1) → ZMod 2))).Simple :=
  (isSimpleSegmentMatrix_matrixOfFinset
    (coe_codingFinset G σ ▸ codingSet_subset_consecutiveOnesSet G σ)).2

/-- Conversely, for every matrix $A$ over $\mathbb{Z}_2$ satisfying `IsSimpleSegmentMatrix A`, the
set of columns `Set.range A.transpose` is contained in `consecutiveOnesSet r` and `columnMatroid A`
is isomorphic to `setBinaryMatroid (Set.range A.transpose)`. -/
theorem range_transpose_subset_consecutiveOnesSet_of_isSimpleSegmentMatrix {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) (ZMod 2)} (hA : IsSimpleSegmentMatrix A) :
    Set.range A.transpose ⊆ consecutiveOnesSet r ∧
      (columnMatroid A).IsIso (setBinaryMatroid (Set.range A.transpose)) := by
  obtain ⟨hsimple, hcols⟩ := (isSimpleSegmentMatrix_def A).mp hA
  refine ⟨?_, columnMatroid_isIso_setBinaryMatroid hsimple⟩
  rintro _ ⟨j, rfl⟩
  exact mem_consecutiveOnesSet.mpr (hasConsecutiveOnesCols_iff.mp hcols j)

end SegmentBinaryMatroids

/-! ### 2. Cycle Matroid Isomorphism $M[G] \cong M[\beta(G, n)]$ -/

section CycleMatroidIsomorphism

/-- Canonical bundled matroid isomorphism $M[G] \cong M[\beta(G, n)]$ between the cycle matroid
`G.graphicMatroid` of a simple graph $G$ with vertex labeling $\sigma : V \simeq \mathrm{Fin}\,n$
and the set binary matroid `setBinaryMatroid (codingSet G σ)`, sending each edge $e \in E(G)$ to
its coding vector `edgeCodeVec σ e`. -/
noncomputable def graphicMatroidIsoSetBinaryMatroid {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (σ : V ≃ Fin n) :
    G.graphicMatroid.Iso (setBinaryMatroid (codingSet G σ)) :=
  let f : G.graphicMatroid.E ≃ (setBinaryMatroid (codingSet G σ)).E :=
    (edgeCodeVec_injOn_edgeSet G σ).bijOn_image.equiv
  Matroid.Iso.ofForallIndep f fun I ↦ by
    let _ : Fintype V := Fintype.ofEquiv (Fin n) σ.symm
    let F : Set (Sym2 V) := (↑) '' I
    have hFG : F ⊆ G.edgeSet := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hF_edgeSet : (SimpleGraph.fromEdgeSet F).edgeSet = F := by
      ext e
      simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.not_isDiag_of_mem_edgeSet (hFG h)⟩⟩
    have himg : ((↑) '' (f '' I) : Set (Fin (n - 1) → ZMod 2)) = edgeCodeVec σ '' F := by
      ext v
      constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨f x, ⟨x, hxI, rfl⟩, rfl⟩
    have hsub_code : edgeCodeVec σ '' F ⊆ codingSet G σ := by
      rw [codingSet_def]
      exact Set.image_mono hFG
    have hcode_F : (codingFinset (SimpleGraph.fromEdgeSet F) σ : Set (Fin (n - 1) → ZMod 2)) =
        edgeCodeVec σ '' F := by
      rw [coe_codingFinset, codingSet_def, hF_edgeSet]
    rw [G.graphicMatroid_indep_iff, and_iff_right hFG, isAcyclic_iff_codingFinset σ,
      setBinaryMatroid_indep_iff, himg, and_iff_right hsub_code]
    let g : codingFinset (SimpleGraph.fromEdgeSet F) σ ≃
        (edgeCodeVec σ '' F : Set (Fin (n - 1) → ZMod 2)) :=
      { toFun := fun x ↦ ⟨x.1, hcode_F ▸ Finset.mem_coe.mpr x.2⟩
        invFun := fun y ↦ ⟨y.1, Finset.mem_coe.mp (hcode_F.symm ▸ y.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcomp : (Subtype.val : codingFinset (SimpleGraph.fromEdgeSet F) σ →
        (Fin (n - 1) → ZMod 2)) =
        (fun v : (edgeCodeVec σ '' F : Set (Fin (n - 1) → ZMod 2)) ↦ v.1) ∘ g := rfl
    rw [hcomp, linearIndependent_equiv g]

/-- `graphicMatroidIsoSetBinaryMatroid G σ` sends each edge `e : G.graphicMatroid.E` to
`edgeCodeVec σ e.1`. -/
@[grind =]
theorem graphicMatroidIsoSetBinaryMatroid_apply {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (σ : V ≃ Fin n) (e : G.graphicMatroid.E) :
    ((graphicMatroidIsoSetBinaryMatroid G σ).toEquiv e : Fin (n - 1) → ZMod 2) =
      edgeCodeVec σ e.1 := by rfl

/-- For any simple graph $G$ and bijection $\sigma : V \simeq \mathrm{Fin}\,n$, the cycle matroid
`G.graphicMatroid` is isomorphic to `setBinaryMatroid (codingSet G σ)`. -/
theorem graphicMatroid_isIso_setBinaryMatroid_codingSet {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (σ : V ≃ Fin n) :
    G.graphicMatroid.IsIso (setBinaryMatroid (codingSet G σ)) :=
  ⟨graphicMatroidIsoSetBinaryMatroid G σ⟩

/-- **Cycle Matroid Isomorphism $M[G] \cong M[\beta(G, n)]$**: for any finite simple graph $G$ and
vertex labeling $\sigma : V \simeq \mathrm{Fin}\,n$, the cycle matroid `G.graphicMatroid` is
isomorphic to `setBinaryMatroid (codingFinset G σ)`. -/
theorem graphicMatroid_isIso_setBinaryMatroid {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (σ : V ≃ Fin n) :
    G.graphicMatroid.IsIso (setBinaryMatroid (codingFinset G σ : Set (Fin (n - 1) → ZMod 2))) := by
  rw [coe_codingFinset]
  exact ⟨graphicMatroidIsoSetBinaryMatroid G σ⟩

/-- For any finite simple graph $G$ and any coding sequence $B$ satisfying `IsCodingSequence G n B`,
the cycle matroid `G.graphicMatroid` is isomorphic to `setBinaryMatroid B`. -/
theorem graphicMatroid_isIso_of_isCodingSequence {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} {B : Finset (Fin (n - 1) → ZMod 2)} (hB : IsCodingSequence G n B) :
    G.graphicMatroid.IsIso (setBinaryMatroid (B : Set (Fin (n - 1) → ZMod 2))) := by
  obtain ⟨σ, rfl⟩ := isCodingSequence_iff.mp hB
  exact graphicMatroid_isIso_setBinaryMatroid G σ

/-- For any $n$-vertex simple graph $G$ (`Fintype.card V = n`), `G.graphicMatroid` is isomorphic to
the set binary matroid of its canonical code `canonicalCodeFinset G hcard`. -/
theorem graphicMatroid_isIso_canonicalCodeFinset {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (hcard : Fintype.card V = n) :
    G.graphicMatroid.IsIso
      (setBinaryMatroid (canonicalCodeFinset G hcard : Set (Fin (n - 1) → ZMod 2))) :=
  graphicMatroid_isIso_of_isCodingSequence (canonicalCodeFinset_isCodingSequence G hcard)

end CycleMatroidIsomorphism

/-! ### 3. Characterization of Simple Graphic Matroids -/

section SimpleGraphicCharacterization

/-- A matroid `M` is *simple graphic* if it is isomorphic (`Matroid.IsIso`) to the cycle matroid
`G.graphicMatroid` of a finite simple graph `G : SimpleGraph (Fin n)`. -/
def IsSimpleGraphic {α : Type*} (M : Matroid α) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)), M.IsIso G.graphicMatroid

/-- Definitional unfolding of `IsSimpleGraphic`. -/
theorem isSimpleGraphic_def {α : Type*} (M : Matroid α) :
    IsSimpleGraphic M ↔ ∃ (n : ℕ) (G : SimpleGraph (Fin n)), M.IsIso G.graphicMatroid := Iff.rfl

/-- `IsSimpleGraphic` is closed under matroid isomorphism. -/
theorem IsSimpleGraphic.of_isIso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hM : IsSimpleGraphic M) (hIso : M.IsIso N) : IsSimpleGraphic N := by
  obtain ⟨n, G, hMG⟩ := (isSimpleGraphic_def M).mp hM
  exact ⟨n, G, hIso.symm.trans hMG⟩

/-- The cycle matroid `G.graphicMatroid` of any finite simple graph `G` on `[Finite V]` satisfies
`IsSimpleGraphic`. -/
theorem isSimpleGraphic_graphicMatroid {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsSimpleGraphic G.graphicMatroid := by
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  let σ : V ≃ Fin n := Fintype.equivFin V
  let H : SimpleGraph (Fin n) := graphOfCode n (codingSet G σ)
  have hcode : codingSet H (Equiv.refl (Fin n)) = codingSet G σ :=
    codingSet_graphOfCode (codingSet_subset_consecutiveOnesSet G σ)
  refine ⟨n, H, (graphicMatroid_isIso_setBinaryMatroid_codingSet G σ).trans ?_⟩
  rw [← hcode]
  exact (graphicMatroid_isIso_setBinaryMatroid_codingSet H (Equiv.refl (Fin n))).symm

/-- Finite-carrier characterization of `IsSimpleGraphic`: a matroid `M` is simple graphic if and
only if `M` is isomorphic to `G.graphicMatroid` for some finite type `V : Type` and simple graph
`G : SimpleGraph V`. -/
theorem isSimpleGraphic_iff_exists_fintype {α : Type*} {M : Matroid α} :
    IsSimpleGraphic M ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), M.IsIso G.graphicMatroid where
  mp := fun ⟨n, G, hIso⟩ ↦ ⟨Fin n, inferInstance, G, hIso⟩
  mpr := fun ⟨_, _, G, hIso⟩ ↦ (isSimpleGraphic_graphicMatroid G).of_isIso hIso.symm

/-- The cycle matroid `G.graphicMatroid` of every simple graph `G` (finite or infinite) is a simple
matroid: simple graphs have no loops and no parallel edges, so every cycle has at least $3$
edges. -/
theorem graphicMatroid_simple {V : Type*} (G : SimpleGraph V) : G.graphicMatroid.Simple := by
  rw [Matroid.simple_iff]
  intro I hIE hcard
  rw [G.graphicMatroid_ground] at hIE
  rw [G.graphicMatroid_indep_iff]
  refine ⟨hIE, fun u c hc ↦ ?_⟩
  classical
  have hc_sub : c.edgeSet ⊆ I :=
    c.edgeSet_subset_edgeSet.trans
      ((SimpleGraph.edgeSet_fromEdgeSet I).trans_subset Set.sdiff_subset)
  have hcoe : (c.edges.toFinset : Set (Sym2 V)) = c.edgeSet := by
    ext e
    simp [SimpleGraph.Walk.mem_edgeSet]
  have hfin_card : c.edges.toFinset.card = c.length :=
    c.length_edges ▸ List.toFinset_card_of_nodup hc.isTrail.edges_nodup
  have h3 : (3 : ℕ∞) ≤ c.edgeSet.encard := by
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, hfin_card]
    exact Nat.cast_le.mpr hc.three_le_length
  have hle2 : (3 : ℕ∞) ≤ 2 := h3.trans ((Set.encard_mono hc_sub).trans hcard)
  norm_num at hle2

private lemma matroid_simple_of_iso {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hN : N.Simple) : M.Simple := by
  rw [Matroid.simple_iff] at hN ⊢
  intro I hIE hcard
  exact (e.indep_image_iff hIE).mp
    (hN (e.image_subset_ground I) ((e.encard_image hIE).trans_le hcard))

/-- Every simple graphic matroid is a simple matroid. -/
theorem IsSimpleGraphic.simple {α : Type*} {M : Matroid α} (hM : IsSimpleGraphic M) : M.Simple := by
  obtain ⟨_, G, ⟨e⟩⟩ := (isSimpleGraphic_def M).mp hM
  exact matroid_simple_of_iso e (graphicMatroid_simple G)

/-- Every simple graphic matroid is a binary matroid. -/
theorem IsSimpleGraphic.isBinary {α : Type*} {M : Matroid α}
    (hM : IsSimpleGraphic M) : M.IsBinary := by
  obtain ⟨n, G, hMG⟩ := (isSimpleGraphic_def M).mp hM
  have hbin : (setBinaryMatroid (codingSet G (Equiv.refl (Fin n)))).IsBinary :=
    setBinaryMatroid_isBinary _
  rw [Matroid.isBinary_iff] at hbin ⊢
  exact (hMG.trans (graphicMatroid_isIso_setBinaryMatroid_codingSet G
    (Equiv.refl (Fin n)))).isRepresentableOver_iff.mpr hbin

/-- Set-level characterization of simple graphic matroids: a matroid `M` is simple graphic if and
only if it is isomorphic to `setBinaryMatroid S` for some $n \in \mathbb{N}$ and finite subset
$S \subseteq C(n - 1)$. -/
theorem isSimpleGraphic_iff_exists_subset_consecutiveOnesSet {α : Type*} {M : Matroid α} :
    IsSimpleGraphic M ↔
      ∃ (n : ℕ) (S : Finset (Fin (n - 1) → ZMod 2)),
        (S : Set (Fin (n - 1) → ZMod 2)) ⊆ consecutiveOnesSet (n - 1) ∧
          M.IsIso (setBinaryMatroid (S : Set (Fin (n - 1) → ZMod 2))) where
  mp := by
    rintro ⟨n, G, hMG⟩
    refine ⟨n, codingFinset G (Equiv.refl (Fin n)),
      coe_codingFinset G (Equiv.refl (Fin n)) ▸
        codingSet_subset_consecutiveOnesSet G (Equiv.refl (Fin n)),
      hMG.trans (graphicMatroid_isIso_setBinaryMatroid G (Equiv.refl (Fin n)))⟩
  mpr := by
    rintro ⟨n, S, hS, hMS⟩
    let G : SimpleGraph (Fin n) := graphOfCode n (S : Set (Fin (n - 1) → ZMod 2))
    have hcode : codingSet G (Equiv.refl (Fin n)) = (S : Set (Fin (n - 1) → ZMod 2)) :=
      codingSet_graphOfCode hS
    refine ⟨n, G, hMS.trans ?_⟩
    rw [← hcode]
    exact (graphicMatroid_isIso_setBinaryMatroid_codingSet G (Equiv.refl (Fin n))).symm

/-- **Characterization of Simple Graphic Matroids via Simple Segment Binary Matroids**: a matroid
`M` is simple graphic if and only if `M` is isomorphic to `columnMatroid A` for some matrix
`A : Matrix (Fin r) (Fin m) (ZMod 2)` satisfying `IsSimpleSegmentMatrix A`. -/
theorem isSimpleGraphic_iff_exists_isSimpleSegmentMatrix {α : Type*} {M : Matroid α} :
    IsSimpleGraphic M ↔
      ∃ (r m : ℕ) (A : Matrix (Fin r) (Fin m) (ZMod 2)),
        IsSimpleSegmentMatrix A ∧ M.IsIso (columnMatroid A) := by
  rw [isSimpleGraphic_iff_exists_subset_consecutiveOnesSet]
  constructor
  · rintro ⟨n, S, hS, hMS⟩
    exact ⟨n - 1, S.card, matrixOfFinset S,
      (isSimpleSegmentMatrix_matrixOfFinset hS).1,
      hMS.trans (setBinaryMatroid_isIso_columnMatroid S)⟩
  · rintro ⟨r, m, A, hA, hMA⟩
    classical
    let colFn : Fin m → Fin r → ZMod 2 := fun j ↦ A.transpose j
    let S : Finset (Fin r → ZMod 2) := Finset.univ.image colFn
    have hS_coe : (S : Set (Fin r → ZMod 2)) = Set.range A.transpose := by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    obtain ⟨hrange, hIsoSet⟩ :=
      range_transpose_subset_consecutiveOnesSet_of_isSimpleSegmentMatrix hA
    have hr : (r + 1) - 1 = r := Nat.add_sub_cancel r 1
    refine ⟨r + 1, ?_⟩
    rw [hr]
    exact ⟨S, hS_coe ▸ hrange, hMA.trans (hS_coe ▸ hIsoSet)⟩

end SimpleGraphicCharacterization

/-! ### 4. Nonsingular $P A$ and Elementary Row Operation Characterizations -/

section MatrixAndRowOpCharacterizations

private lemma setBinaryMatroid_isIso_of_linearMap_inj_on_span {d₁ d₂ : ℕ}
    {S : Set (Fin d₁ → ZMod 2)} (L : (Fin d₁ → ZMod 2) →ₗ[ZMod 2] (Fin d₂ → ZMod 2))
    (hinj : ∀ v ∈ Submodule.span (ZMod 2) S, L v = 0 → v = 0) :
    (setBinaryMatroid S).IsIso (setBinaryMatroid (L '' S)) := by
  let W : Submodule (ZMod 2) (Fin d₁ → ZMod 2) := Submodule.span (ZMod 2) S
  let LW : W →ₗ[ZMod 2] (Fin d₂ → ZMod 2) := L.domRestrict W
  have hLW_inj : Function.Injective LW := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hinj x.1 x.2 hx)
  have hS_inj : Set.InjOn L S := fun x hx y hy hxy ↦ by
    have hsub : x - y ∈ W := Submodule.sub_mem W (Submodule.subset_span hx)
      (Submodule.subset_span hy)
    exact sub_eq_zero.mp (hinj (x - y) hsub (by rw [map_sub, hxy, sub_self]))
  let f : (setBinaryMatroid S).E ≃ (setBinaryMatroid (L '' S)).E := hS_inj.bijOn_image.equiv
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub₁ : ((↑) '' I : Set (Fin d₁ → ZMod 2)) ⊆ S := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have himg : ((↑) '' (f '' I) : Set (Fin d₂ → ZMod 2)) =
      L '' ((↑) '' I : Set (Fin d₁ → ZMod 2)) := by
    ext w
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hxI, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hxI, rfl⟩, rfl⟩
  have hsub₂ : L '' ((↑) '' I : Set (Fin d₁ → ZMod 2)) ⊆ L '' S := Set.image_mono hsub₁
  rw [setBinaryMatroid_indep_iff, setBinaryMatroid_indep_iff, himg,
    and_iff_right hsub₁, and_iff_right hsub₂]
  let J : Set (Fin d₁ → ZMod 2) := (↑) '' I
  let toW : J → W := fun x ↦ ⟨x.1, Submodule.subset_span (hsub₁ x.2)⟩
  let gJ : J ≃ (L '' J) := (hS_inj.mono hsub₁).bijOn_image.equiv
  have hcomp₁ : (fun x : J ↦ x.1) = W.subtype ∘ toW := rfl
  have hcomp₂ : (fun y : (L '' J) ↦ y.1) ∘ gJ = LW ∘ toW := rfl
  rw [hcomp₁, LinearMap.linearIndependent_iff W.subtype W.ker_subtype,
    ← linearIndependent_equiv gJ, hcomp₂,
    LinearMap.linearIndependent_iff LW (LinearMap.ker_eq_bot.mpr hLW_inj)]

private lemma graphicMatroid_fin_zero_isIso_bot_fin_one (G : SimpleGraph (Fin 0)) :
    G.graphicMatroid.IsIso (⊥ : SimpleGraph (Fin 1)).graphicMatroid := by
  have hE₀ : G.graphicMatroid.E = ∅ := by
    rw [G.graphicMatroid_ground]
    ext e
    exact iff_of_false (fun _ ↦ Sym2.ind (fun u ↦ Fin.elim0 u) e) (fun h ↦ h.elim)
  have hE₁ : (⊥ : SimpleGraph (Fin 1)).graphicMatroid.E = ∅ := by
    rw [SimpleGraph.graphicMatroid_ground, SimpleGraph.edgeSet_bot]
  let f : G.graphicMatroid.E ≃ (⊥ : SimpleGraph (Fin 1)).graphicMatroid.E :=
    { toFun := fun x ↦ (hE₀ ▸ x.2 : x.1 ∈ (∅ : Set (Sym2 (Fin 0)))).elim
      invFun := fun y ↦ (hE₁ ▸ y.2 : y.1 ∈ (∅ : Set (Sym2 (Fin 1)))).elim
      left_inv := fun x ↦ (hE₀ ▸ x.2 : x.1 ∈ (∅ : Set (Sym2 (Fin 0)))).elim
      right_inv := fun y ↦ (hE₁ ▸ y.2 : y.1 ∈ (∅ : Set (Sym2 (Fin 1)))).elim }
  refine ⟨Matroid.Iso.ofForallIndep f fun I ↦ ?_⟩
  have hI₀ : ((↑) '' I : Set (Sym2 (Fin 0))) = ∅ := by
    ext x
    refine iff_of_false ?_ (fun h ↦ h.elim)
    rintro ⟨y, _, _⟩
    have hy : y.1 ∈ (∅ : Set (Sym2 (Fin 0))) := hE₀ ▸ y.2
    exact hy.elim
  have hI₁ : ((↑) '' (f '' I) : Set (Sym2 (Fin 1))) = ∅ := by
    ext x
    refine iff_of_false ?_ (fun h ↦ h.elim)
    rintro ⟨y, _, _⟩
    have hy : y.1 ∈ (∅ : Set (Sym2 (Fin 1))) := hE₁ ▸ y.2
    exact hy.elim
  rw [hI₀, hI₁]
  exact iff_of_true G.graphicMatroid.empty_indep
    (⊥ : SimpleGraph (Fin 1)).graphicMatroid.empty_indep

private lemma sum_reachable_toIncidenceVec_eq_zero {k : ℕ} (G : SimpleGraph (Fin k)) (u : Fin k)
    [DecidablePred (G.Reachable u)] {p : Fin (k - 1) → ZMod 2}
    (hp : p ∈ Submodule.span (ZMod 2) (codingSet G (Equiv.refl (Fin k)))) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ G.Reachable u x), toIncidenceVec k p x = 0 := by
  let U : Finset (Fin k) := Finset.univ.filter (fun x ↦ G.Reachable u x)
  let ψ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ ∑ x ∈ U, w x, map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  change ψ (toIncidenceVec k p) = 0
  refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [map_smul, map_smul, hx, smul_zero]) hp
  obtain ⟨e, heG, rfl⟩ := mem_codingSet.mp hz
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := heG
    have hab_ne : a ≠ b := G.ne_of_adj hab
    rw [← pairCodeVec_def]
    change ∑ x ∈ U, toIncidenceVec k (pairCodeVec k a b) x = 0
    simp only [toIncidenceVec_pairCodeVec hab_ne, ← Finset.sum_filter]
    by_cases hua : G.Reachable u a
    · have hub : G.Reachable u b := hua.trans hab.reachable
      have hpair : U.filter (fun x ↦ x = a ∨ x = b) = {a, b} := by
        ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro (rfl | rfl) <;> [exact ⟨hua, Or.inl rfl⟩;
          exact ⟨hub, Or.inr rfl⟩]⟩
      rw [hpair, Finset.sum_pair hab_ne]; decide
    · have hub : ¬ G.Reachable u b := fun h ↦ hua (h.trans hab.symm.reachable)
      have hemp : U.filter (fun x ↦ x = a ∨ x = b) = ∅ := by
        ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        rintro hr (rfl | rfl) <;> [exact hua hr; exact hub hr]
      rw [hemp, Finset.sum_empty]

private lemma exists_smaller_fin_of_not_connected {k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin k)} (hnc : ¬ G.Connected) :
    2 ≤ k ∧ ∃ G' : SimpleGraph (Fin (k - 1)), G.graphicMatroid.IsIso G'.graphicMatroid := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hex_unreach : ∃ u v : Fin k, ¬ G.Reachable u v := by
    by_contra! hall; exact hnc (SimpleGraph.Connected.mk hall)
  obtain ⟨u, v, hreach⟩ := hex_unreach
  have huv : u ≠ v := fun h ↦ hreach (h ▸ SimpleGraph.Reachable.refl u)
  have hk2 : 2 ≤ k := by
    have := u.isLt; have := v.isLt; have : u.val ≠ v.val := Fin.val_ne_of_ne huv; omega
  have hcard_compl : Fintype.card {x : Fin k // x ≠ v} = k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eFin : {x : Fin k // x ≠ v} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard_compl
  let q : Fin k → Fin (k - 1) := fun z ↦ if hzv : z = v then eFin ⟨u, huv⟩ else eFin ⟨z, hzv⟩
  have hq_iff : ∀ (z : Fin k) (y : Fin (k - 1)),
      y = q z ↔ (eFin.symm y).1 = z ∨ ((eFin.symm y).1 = u ∧ z = v) := by
    intro z y
    dsimp only [q]
    split_ifs with hzv
    · subst hzv
      constructor
      · intro hy; right; exact ⟨by rw [hy, eFin.symm_apply_apply], rfl⟩
      · rintro (h1 | ⟨h1, _⟩)
        · exact ((eFin.symm y).2 h1).elim
        · have hsub : ⟨u, huv⟩ = eFin.symm y := Subtype.ext h1.symm
          exact (eFin.eq_symm_apply.mp hsub).symm
    · constructor
      · intro hy; left; rw [hy, eFin.symm_apply_apply]
      · rintro (h1 | ⟨_, h2⟩)
        · have hsub : ⟨z, hzv⟩ = eFin.symm y := Subtype.ext h1.symm
          exact (eFin.eq_symm_apply.mp hsub).symm
        · exact (hzv h2).elim
  let L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (k - 1) → ZMod 2) :=
    { toFun := fun w y ↦ w (eFin.symm y).1 + if (eFin.symm y).1 = u then w v else 0
      map_add' := fun w₁ w₂ ↦ by ext y; dsimp; split_ifs <;> ring
      map_smul' := fun c w ↦ by ext y; dsimp; split_ifs <;> ring }
  have hL_sum : ∀ w : Fin k → ZMod 2, ∑ y : Fin (k - 1), L w y = ∑ x : Fin k, w x := by
    intro w
    change ∑ y : Fin (k - 1), (w (eFin.symm y).1 + if (eFin.symm y).1 = u then w v else 0) = _
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ y : Fin (k - 1), w (eFin.symm y).1 = ∑ x ∈ Finset.univ.erase v, w x := by
      rw [Equiv.sum_comp eFin.symm (fun x : {x : Fin k // x ≠ v} ↦ w x.1)]
      refine Finset.sum_bij (fun (x : {x : Fin k // x ≠ v}) _ ↦ x.1)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩)
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum2 : (∑ y : Fin (k - 1), if (eFin.symm y).1 = u then w v else 0) = w v := by
      rw [Finset.sum_eq_single (eFin ⟨u, huv⟩)]
      · simp
      · intro y _ hy
        have hne_u : (eFin.symm y).1 ≠ u := fun h ↦
          hy ((eFin.apply_symm_apply y).symm.trans (congr_arg eFin (Subtype.ext h)))
        simp [hne_u]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have herase : (∑ x ∈ Finset.univ.erase v, w x) + w v = ∑ x : Fin k, w x :=
      Finset.sum_erase_add Finset.univ w (Finset.mem_univ v)
    rw [hsum1, hsum2, herase]
  let R := LinearMap.range (toIncidenceVec (k - 1))
  have hk1' : 1 ≤ k - 1 := by omega
  have hmem_R : ∀ p : Fin (k - 1) → ZMod 2, L (toIncidenceVec k p) ∈ R := by
    intro p
    have h0 : ∑ y : Fin (k - 1), L (toIncidenceVec k p) y = 0 := by
      rw [hL_sum, sum_toIncidenceVec_eq_zero]
    have hr := range_toIncidenceVec hk1'
    exact SetLike.mem_coe.mp (hr ▸ h0)
  let E_inc : (Fin ((k - 1) - 1) → ZMod 2) ≃ₗ[ZMod 2] R :=
    LinearEquiv.ofInjective (toIncidenceVec (k - 1)) (toIncidenceVec_injective (k - 1))
  let M_glue : (Fin (k - 1) → ZMod 2) →ₗ[ZMod 2] (Fin ((k - 1) - 1) → ZMod 2) :=
    E_inc.symm.toLinearMap.comp ((L.comp (toIncidenceVec k)).codRestrict R hmem_R)
  have hM_inc : ∀ p : Fin (k - 1) → ZMod 2,
      toIncidenceVec (k - 1) (M_glue p) = L (toIncidenceVec k p) := by
    intro p
    change (E_inc (E_inc.symm ⟨L (toIncidenceVec k p), hmem_R p⟩)).1 = L (toIncidenceVec k p)
    rw [E_inc.apply_symm_apply]
  let S : Set (Fin (k - 1) → ZMod 2) := codingSet G (Equiv.refl (Fin k))
  have hM_edge : ∀ {a b : Fin k}, G.Adj a b →
      q a ≠ q b ∧ M_glue (pairCodeVec k a b) = pairCodeVec (k - 1) (q a) (q b) := by
    intro a b hab
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hnot_uv : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hreach hab.reachable
      · exact hreach hab.symm.reachable
    have hqa_ne : q a ≠ q b := by
      intro hqeq
      obtain h1 | ⟨h1, rfl⟩ := (hq_iff b (q a)).mp hqeq
      · dsimp only [q] at h1
        split_ifs at h1 with hav
        · subst hav
          rw [eFin.symm_apply_apply] at h1
          exact hnot_uv (Or.inr ⟨rfl, h1.symm⟩)
        · rw [eFin.symm_apply_apply] at h1
          exact hab_ne h1
      · dsimp only [q] at h1
        split_ifs at h1 with hav
        · exact hab_ne hav
        · rw [eFin.symm_apply_apply] at h1
          exact hnot_uv (Or.inl ⟨h1, rfl⟩)
    refine ⟨hqa_ne, toIncidenceVec_injective (k - 1) ?_⟩
    rw [hM_inc]
    ext y
    rw [toIncidenceVec_pairCodeVec hqa_ne]
    change toIncidenceVec k (pairCodeVec k a b) (eFin.symm y).1 +
        (if (eFin.symm y).1 = u then toIncidenceVec k (pairCodeVec k a b) v else 0) = _
    rw [toIncidenceVec_pairCodeVec hab_ne, toIncidenceVec_pairCodeVec hab_ne]
    simp only [hq_iff a y, hq_iff b y]
    by_cases hxu : (eFin.symm y).1 = u
    · rw [hxu]
      simp only [↓reduceIte, true_and]
      by_cases huab : u = a ∨ u = b <;> by_cases hvab : v = a ∨ v = b
      · exfalso
        rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl
        · exact huv rfl
        · exact hnot_uv (Or.inl ⟨rfl, rfl⟩)
        · exact hnot_uv (Or.inr ⟨rfl, rfl⟩)
        · exact huv rfl
      · have hor : ((u = a ∨ a = v) ∨ u = b ∨ b = v) := by tauto
        simp [huab, hvab, hor]
      · have hor : ((u = a ∨ a = v) ∨ u = b ∨ b = v) := by tauto
        simp [huab, hvab, hor]
      · have hnor : ¬ ((u = a ∨ a = v) ∨ u = b ∨ b = v) := by tauto
        simp [huab, hvab, hnor]
    · simp [hxu]
  have hM_sub : M_glue '' S ⊆ consecutiveOnesSet ((k - 1) - 1) := by
    rintro _ ⟨p, hpS, rfl⟩
    obtain ⟨e, heG, rfl⟩ := mem_codingSet.mp hpS
    induction e using Sym2.ind with
    | _ a b =>
      rw [← pairCodeVec_def]
      obtain ⟨hqab, hMeq⟩ := hM_edge heG
      rw [hMeq]
      exact pairCodeVec_mem_consecutiveOnesSet hqab
  let U : Finset (Fin k) := Finset.univ.filter (fun x ↦ G.Reachable u x)
  have hinj_span : ∀ p ∈ Submodule.span (ZMod 2) S, M_glue p = 0 → p = 0 := by
    intro p hp hMp
    let w := toIncidenceVec k p
    have hLw : L w = 0 := by rw [← hM_inc p, hMp, map_zero]
    have hw_other : ∀ x : Fin k, x ≠ u → x ≠ v → w x = 0 := fun x hxu hxv ↦ by
      have hy := congr_fun hLw (eFin ⟨x, hxv⟩)
      change w (eFin.symm (eFin ⟨x, hxv⟩)).1 +
        (if (eFin.symm (eFin ⟨x, hxv⟩)).1 = u then w v else 0) = 0 at hy
      rw [eFin.symm_apply_apply] at hy; simpa [hxu] using hy
    have hwu : w u = 0 := by
      have hψw : ∑ x ∈ U, w x = 0 := sum_reachable_toIncidenceVec_eq_zero G u hp
      rw [Finset.sum_eq_single u] at hψw
      · exact hψw
      · exact fun x hxU hxu ↦ hw_other x hxu fun h ↦ hreach (h ▸ (Finset.mem_filter.mp hxU).2)
      · exact fun huU ↦
          (huU (Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩)).elim
    have hwv : w v = 0 := by
      have hy := congr_fun hLw (eFin ⟨u, huv⟩)
      change w (eFin.symm (eFin ⟨u, huv⟩)).1 +
        (if (eFin.symm (eFin ⟨u, huv⟩)).1 = u then w v else 0) = 0 at hy
      rw [eFin.symm_apply_apply] at hy; simpa [hwu] using hy
    have hw0 : w = 0 := by
      ext x
      by_cases hxu : x = u; · exact hxu ▸ hwu
      by_cases hxv : x = v; · exact hxv ▸ hwv
      exact hw_other x hxu hxv
    exact toIncidenceVec_injective k (hw0.trans (map_zero _).symm)
  let G' : SimpleGraph (Fin (k - 1)) := graphOfCode (k - 1) (M_glue '' S)
  have hcode' : codingSet G' (Equiv.refl (Fin (k - 1))) = M_glue '' S :=
    codingSet_graphOfCode hM_sub
  refine ⟨hk2, G', (graphicMatroid_isIso_setBinaryMatroid_codingSet G (Equiv.refl (Fin k))).trans
    ((setBinaryMatroid_isIso_of_linearMap_inj_on_span M_glue hinj_span).trans ?_)⟩
  rw [← hcode']
  exact (graphicMatroid_isIso_setBinaryMatroid_codingSet G' (Equiv.refl (Fin (k - 1)))).symm

private lemma exists_fin_of_le {k n : ℕ} (hkn : k ≤ n) (G : SimpleGraph (Fin k)) :
    ∃ H : SimpleGraph (Fin n), G.graphicMatroid.IsIso H.graphicMatroid := by
  have hd_le : k - 1 ≤ n - 1 := by omega
  let pad : (Fin (k - 1) → ZMod 2) →ₗ[ZMod 2] (Fin (n - 1) → ZMod 2) :=
    { toFun := fun v t ↦ if ht : (t : ℕ) < k - 1 then v ⟨t, ht⟩ else 0
      map_add' := fun v₁ v₂ ↦ by ext t; dsimp; split_ifs <;> ring
      map_smul' := fun c v ↦ by ext t; dsimp; split_ifs <;> ring }
  have hpad_inj : Function.Injective pad := by
    intro v₁ v₂ h
    ext s
    have hs := congr_fun h ⟨s.val, lt_of_lt_of_le s.isLt hd_le⟩
    simpa [pad, s.isLt] using hs
  let S : Set (Fin (k - 1) → ZMod 2) := codingSet G (Equiv.refl (Fin k))
  have hpad_sub : pad '' S ⊆ consecutiveOnesSet (n - 1) := by
    rintro _ ⟨v, hvS, rfl⟩
    have hv_c1 : HasConsecutiveOnes v :=
      mem_consecutiveOnesSet.mp (codingSet_subset_consecutiveOnesSet G (Equiv.refl (Fin k)) hvS)
    obtain ⟨a, b, hab, hv_int⟩ := hasConsecutiveOnes_iff_exists_interval.mp hv_c1
    rw [mem_consecutiveOnesSet, hasConsecutiveOnes_iff_exists_interval]
    let a' : Fin (n - 1) := Fin.castLE hd_le a
    let b' : Fin (n - 1) := Fin.castLE hd_le b
    refine ⟨a', b', hab, fun t ↦ ?_⟩
    change (if ht : (t : ℕ) < k - 1 then v ⟨t, ht⟩ else 0) = if a' ≤ t ∧ t ≤ b' then 1 else 0
    split_ifs with ht hcond hcond
    · rw [hv_int ⟨t, ht⟩]
      exact ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim
    · rw [hv_int ⟨t, ht⟩]
      exact ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim
    · exfalso
      have htb : (t : ℕ) ≤ (b : ℕ) := hcond.2
      have := b.isLt; omega
    · rfl
  let H : SimpleGraph (Fin n) := graphOfCode n (pad '' S)
  have hcode : codingSet H (Equiv.refl (Fin n)) = pad '' S := codingSet_graphOfCode hpad_sub
  refine ⟨H, (graphicMatroid_isIso_setBinaryMatroid_codingSet G (Equiv.refl (Fin k))).trans
    ((setBinaryMatroid_isIso_of_linearMap_inj_on_span pad
      (fun v _ hv ↦ hpad_inj (hv.trans (map_zero pad).symm))).trans ?_)⟩
  rw [← hcode]
  exact (graphicMatroid_isIso_setBinaryMatroid_codingSet H (Equiv.refl (Fin n))).symm

/-- **Rank-Bounded Vertex Realization for Simple Graphic Matroids**: if a simple graphic matroid
`M` has matroid rank at most `n - 1` (with `1 ≤ n`), then `M` is isomorphic to the cycle matroid
`H.graphicMatroid` of some simple graph `H` on `Fin n`. -/
theorem IsSimpleGraphic.exists_fin_of_rank_le {α : Type*} {M : Matroid α}
    (hM : IsSimpleGraphic M) {n : ℕ} (hn : 1 ≤ n) (hrk : M.rank ≤ n - 1) :
    ∃ H : SimpleGraph (Fin n), M.IsIso H.graphicMatroid := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ G : SimpleGraph (Fin k), M.IsIso G.graphicMatroid := by
    obtain ⟨k₀, G₀, hMG₀⟩ := (isSimpleGraphic_def M).mp hM
    rcases Nat.eq_zero_or_pos k₀ with rfl | hk₀
    · exact ⟨1, le_rfl, ⊥, hMG₀.trans (graphicMatroid_fin_zero_isIso_bot_fin_one G₀)⟩
    · exact ⟨k₀, hk₀, G₀, hMG₀⟩
  let k := Nat.find hex
  obtain ⟨hk1, G, hMG⟩ := Nat.find_spec hex
  have hG_conn : G.Connected := by
    by_contra hnc
    obtain ⟨hk2, G', hGG'⟩ := exists_smaller_fin_of_not_connected hk1 hnc
    exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, G', hMG.trans hGG'⟩
  have hG_rank : G.graphicMatroid.rank = k - 1 := by
    have hfin := hG_conn.finsetRk_graphicMatroid_edgeFinset
    rw [Matroid.finsetRk_def, SimpleGraph.coe_edgeFinset, ← G.graphicMatroid_ground,
      ← Matroid.rk_def, Matroid.rk_ground, Fintype.card_fin] at hfin
    exact hfin
  have ⟨eMG⟩ := hMG
  have hkn : k ≤ n := by
    have hrk_eq : M.rank = k - 1 := eMG.rank_eq.trans hG_rank
    omega
  obtain ⟨H, hGH⟩ := exists_fin_of_le hkn G
  exact ⟨H, hMG.trans hGH⟩

private lemma injective_transpose_mul_of_isUnit_det {r m : ℕ}
    {P : Matrix (Fin r) (Fin r) (ZMod 2)} {A : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hP : IsUnit P.det) (hinj : Function.Injective A.transpose) :
    Function.Injective (P * A).transpose := by
  let bStd := Pi.basisFun (ZMod 2) (Fin r)
  let T : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2) := P.toLinearEquiv bStd hP
  have hT_apply (v : Fin r → ZMod 2) : T v = P.mulVec v := by
    change Matrix.toLin bStd bStd P v = P.mulVec v
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  intro j₁ j₂ h
  rw [transpose_mul_apply, transpose_mul_apply, ← hT_apply, ← hT_apply] at h
  exact hinj (T.injective h)

/-- **Corollary 8 (Nonsingular $P A$ Characterization of Simple Graphic Column Matroids)**
(`code_sg_lncs.tex`, lines 413–415): for a simple binary column matroid `columnMatroid A` where
`A : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)`, `columnMatroid A` is simple graphic if and only if
$m \le \binom{n}{2}$ and there exists a nonsingular $(n - 1) \times (n - 1)$ matrix $P$ over
$\mathbb{Z}_2$ such that $P A$ satisfies the consecutive $1$'s property for columns. -/
theorem isSimpleGraphic_columnMatroid_iff {n m : ℕ}
    {A : Matrix (Fin (n - 1)) (Fin m) (ZMod 2)} (hA : (columnMatroid A).Simple) :
    IsSimpleGraphic (columnMatroid A) ↔
      m ≤ n.choose 2 ∧
        ∃ P : Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod 2),
          IsUnit P.det ∧ HasConsecutiveOnesCols (P * A) := by
  constructor
  · intro hSG
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨hnz, _⟩ := columnMatroid_simple_iff.mp hA
      have hm0 : m = 0 := by
        by_contra hm
        refine hnz ⟨0, Nat.pos_of_ne_zero hm⟩ ?_
        ext i
        exact Fin.elim0 i
      subst hm0
      exact ⟨Nat.zero_le _, 1, by simp, hasConsecutiveOnesCols_iff.mpr fun j ↦ Fin.elim0 j⟩
    · obtain ⟨H, hIsoH⟩ := hSG.exists_fin_of_rank_le hn (columnMatroid_rank_le A)
      let S := codingFinset H (Equiv.refl (Fin n))
      have hIsoCol : (columnMatroid A).IsIso (columnMatroid (matrixOfFinset S)) :=
        hIsoH.trans ((graphicMatroid_isIso_setBinaryMatroid H (Equiv.refl (Fin n))).trans
          (setBinaryMatroid_isIso_columnMatroid S))
      have ⟨eIso⟩ := hIsoCol
      have hm_eq : m = S.card := by
        let eFinSet : Fin m ≃ Fin S.card :=
          (Equiv.Set.univ (Fin m)).symm.trans (eIso.toEquiv.trans (Equiv.Set.univ (Fin S.card)))
        simpa [Fintype.card_fin] using Fintype.card_congr eFinSet
      have hm_le : m ≤ n.choose 2 := by
        rw [hm_eq, ← card_consecutiveOnesFinset n]
        exact Finset.card_le_card (codingFinset_subset_consecutiveOnesFinset H (Equiv.refl (Fin n)))
      let eCol : Fin m ≃ Fin S.card := (Fin.castOrderIso hm_eq).toEquiv
      let A₁ : Matrix (Fin (n - 1)) (Fin m) (ZMod 2) := (matrixOfFinset S).submatrix id eCol
      have hA₁_col : ∀ j : Fin m, A₁.transpose j = (matrixOfFinset S).transpose (eCol j) :=
        fun _ ↦ rfl
      have hMS_seg : IsSimpleSegmentMatrix (matrixOfFinset S) :=
        isSimpleSegmentMatrix_matrixOfFinset_codingFinset H (Equiv.refl (Fin n))
      have hA₁_seg : IsSimpleSegmentMatrix A₁ := by
        rw [isSimpleSegmentMatrix_iff_injective_and_cols] at hMS_seg ⊢
        refine ⟨fun j₁ j₂ h ↦ eCol.injective (hMS_seg.1 h),
          hasConsecutiveOnesCols_iff.mpr fun j ↦ ?_⟩
        rw [hA₁_col j]
        exact hasConsecutiveOnesCols_iff.mp hMS_seg.2 (eCol j)
      have hA₁_simple : (columnMatroid A₁).Simple := ((isSimpleSegmentMatrix_def A₁).mp hA₁_seg).1
      have hS_iso_A₁ : (columnMatroid (matrixOfFinset S)).IsIso (columnMatroid A₁) := by
        have hrange_eq : Set.range A₁.transpose = Set.range (matrixOfFinset S).transpose := by
          ext v
          constructor
          · rintro ⟨j, rfl⟩
            exact ⟨eCol j, rfl⟩
          · rintro ⟨k, rfl⟩
            refine ⟨eCol.symm k, ?_⟩
            change (matrixOfFinset S).transpose (eCol (eCol.symm k)) =
              (matrixOfFinset S).transpose k
            rw [eCol.apply_symm_apply]
        exact (columnMatroid_isIso_setBinaryMatroid
          ((isSimpleSegmentMatrix_def _).mp hMS_seg).1).trans
          (hrange_eq ▸ (columnMatroid_isIso_setBinaryMatroid hA₁_simple).symm)
      obtain ⟨P, Q, hPdet, ⟨σ, rfl⟩, hPAQ⟩ :=
        (columnMatroid_isIso_iff_exists_nonsingular_and_perm hA hA₁_simple).mp
          (hIsoCol.trans hS_iso_A₁)
      refine ⟨hm_le, P, hPdet, hasConsecutiveOnesCols_iff.mpr fun j ↦ ?_⟩
      have hcol_eq : (P * A).transpose j = A₁.transpose (σ j) := by
        have h1 := transpose_mul_toPEquiv_toMatrix_apply (P * A) σ (σ j)
        rw [Equiv.symm_apply_apply, hPAQ] at h1
        exact h1.symm
      rw [hcol_eq]
      exact hasConsecutiveOnesCols_iff.mp ((isSimpleSegmentMatrix_def A₁).mp hA₁_seg).2 (σ j)
  · rintro ⟨_, P, hPdet, hPA_cols⟩
    have hinj_PA : Function.Injective (P * A).transpose :=
      injective_transpose_mul_of_isUnit_det hPdet (columnMatroid_simple_iff.mp hA).2
    have hPA_seg : IsSimpleSegmentMatrix (P * A) :=
      isSimpleSegmentMatrix_iff_injective_and_cols.mpr ⟨hinj_PA, hPA_cols⟩
    have hPA_simple : (columnMatroid (P * A)).Simple :=
      ((isSimpleSegmentMatrix_def (P * A)).mp hPA_seg).1
    have hIso : (columnMatroid A).IsIso (columnMatroid (P * A)) :=
      (columnMatroid_isIso_iff_exists_nonsingular_and_perm hA hPA_simple).mpr
        ⟨P, 1, hPdet, isPermutationMatrix_one, Matrix.mul_one (P * A)⟩
    exact isSimpleGraphic_iff_exists_isSimpleSegmentMatrix.mpr
      ⟨n - 1, m, P * A, hPA_seg, hIso⟩

/-- **Elementary Row Operation Characterization of Simple Graphic Column Matroids**: for a simple
binary column matroid `columnMatroid A` (`A : Matrix (Fin r) (Fin m) (ZMod 2)`), `columnMatroid A`
is simple graphic if and only if a matrix satisfying the consecutive $1$'s property for columns can
be obtained from $A$ by a finite sequence of elementary row operations (`RowOpReachable`). -/
theorem isSimpleGraphic_columnMatroid_iff_rowOpReachable {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) (ZMod 2)} (hA : (columnMatroid A).Simple) :
    IsSimpleGraphic (columnMatroid A) ↔
      ∃ B : Matrix (Fin r) (Fin m) (ZMod 2), RowOpReachable A B ∧ HasConsecutiveOnesCols B := by
  constructor
  · intro hSG
    have hiff : ∀ (d : ℕ), (r + 1) - 1 = d → ∀ (X : Matrix (Fin d) (Fin m) (ZMod 2)),
        (columnMatroid X).Simple → IsSimpleGraphic (columnMatroid X) →
        ∃ P : Matrix (Fin d) (Fin d) (ZMod 2),
          IsUnit P.det ∧ HasConsecutiveOnesCols (P * X) := by
      rintro _ rfl X hX hXSG
      exact ((isSimpleGraphic_columnMatroid_iff (n := r + 1) hX).mp hXSG).2
    obtain ⟨P, hPdet, hPA_cols⟩ := hiff r (Nat.add_sub_cancel r 1) A hA hSG
    exact ⟨P * A, rowOpReachable_iff_exists_nonsingular_mul.mpr ⟨P, hPdet, rfl⟩, hPA_cols⟩
  · rintro ⟨B, hAB, hB_cols⟩
    obtain ⟨P, hPdet, rfl⟩ := rowOpReachable_iff_exists_nonsingular_mul.mp hAB
    have hinj_PA : Function.Injective (P * A).transpose :=
      injective_transpose_mul_of_isUnit_det hPdet (columnMatroid_simple_iff.mp hA).2
    have hPA_seg : IsSimpleSegmentMatrix (P * A) :=
      isSimpleSegmentMatrix_iff_injective_and_cols.mpr ⟨hinj_PA, hB_cols⟩
    have hPA_simple : (columnMatroid (P * A)).Simple :=
      ((isSimpleSegmentMatrix_def (P * A)).mp hPA_seg).1
    have hIso : (columnMatroid A).IsIso (columnMatroid (P * A)) :=
      (columnMatroid_isIso_iff_exists_nonsingular_and_perm hA hPA_simple).mpr
        ⟨P, 1, hPdet, isPermutationMatrix_one, Matrix.mul_one (P * A)⟩
    exact isSimpleGraphic_iff_exists_isSimpleSegmentMatrix.mpr
      ⟨r, m, P * A, hPA_seg, hIso⟩

end MatrixAndRowOpCharacterizations

/-! ### 5. Non-Vacuity and Sharpness Witnesses: Fano Matroid $F_7$ and Scrambled Paw Matrix -/

section SharpnessAndNonVacuityWitnesses

/-- The $3 \times 7$ binary representation matrix of the Fano matroid $F_7$ over $\mathbb{Z}_2$,
whose $7$ columns enumerate all nonzero vectors in $\mathbb{Z}_2^3$ via binary digits of `j + 1`. -/
@[expose] def fanoMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ ((((j.val + 1) / 2 ^ i.val) % 2 : ℕ) : ZMod 2)

/-- Definitional unfolding of `fanoMatrix`. -/
theorem fanoMatrix_def :
    fanoMatrix = Matrix.of fun i j ↦ ((((j.val + 1) / 2 ^ i.val) % 2 : ℕ) : ZMod 2) := rfl

@[grind =]
theorem fanoMatrix_apply (i : Fin 3) (j : Fin 7) :
    fanoMatrix i j = ((((j.val + 1) / 2 ^ i.val) % 2 : ℕ) : ZMod 2) := rfl

/-- The Fano matroid `columnMatroid fanoMatrix` is a simple matroid. -/
theorem columnMatroid_fanoMatrix_simple : (columnMatroid fanoMatrix).Simple := by
  rw [columnMatroid_simple_iff]
  have hnz_aux : ∀ j : Fin 7, ∃ i : Fin 3, fanoMatrix i j = 1 := by decide
  have hinj_aux : ∀ j₁ j₂ : Fin 7,
      (∀ i : Fin 3, fanoMatrix i j₁ = fanoMatrix i j₂) → j₁ = j₂ := by decide
  refine ⟨fun j h0 ↦ ?_, fun j₁ j₂ h ↦ hinj_aux j₁ j₂ fun i ↦ congr_fun h i⟩
  obtain ⟨i, hi⟩ := hnz_aux j
  have h0i : fanoMatrix.transpose j i = 0 := congr_fun h0 i
  exact one_ne_zero (hi.symm.trans h0i)

/-- The Fano matroid `columnMatroid fanoMatrix` is a binary matroid. -/
theorem columnMatroid_fanoMatrix_isBinary : (columnMatroid fanoMatrix).IsBinary :=
  columnMatroid_isBinary fanoMatrix

/-- **Sharpness Witness ($F_7$ is Non-Graphic)**: the Fano matroid `columnMatroid fanoMatrix` is a
simple binary matroid that is not simple graphic ($m = 7 > \binom{4}{2} = 6$). -/
theorem not_isSimpleGraphic_columnMatroid_fanoMatrix :
    ¬ IsSimpleGraphic (columnMatroid fanoMatrix) := by
  intro hSG
  have hle : 7 ≤ (4 : ℕ).choose 2 :=
    ((isSimpleGraphic_columnMatroid_iff (n := 4) columnMatroid_fanoMatrix_simple).mp hSG).1
  exact absurd hle (by decide)

/-- A $3 \times 4$ binary matrix obtained by swapping rows $0$ and $1$ of the canonical coding
matrix of the $4$-vertex paw graph, breaking the consecutive-$1$'s column property (`![1, 0, 1]`)
while preserving graphicness of `columnMatroid pawScrambledMatrix`. -/
@[expose] def pawScrambledMatrix : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    match j with
    | 0 => (![0, 0, 1] : Fin 3 → ZMod 2) i
    | 1 => (![1, 0, 0] : Fin 3 → ZMod 2) i
    | 2 => (![1, 0, 1] : Fin 3 → ZMod 2) i
    | 3 => (![0, 1, 0] : Fin 3 → ZMod 2) i

/-- Definitional unfolding of `pawScrambledMatrix`. -/
theorem pawScrambledMatrix_def :
    pawScrambledMatrix = Matrix.of fun i j ↦
      match j with
      | 0 => (![0, 0, 1] : Fin 3 → ZMod 2) i
      | 1 => (![1, 0, 0] : Fin 3 → ZMod 2) i
      | 2 => (![1, 0, 1] : Fin 3 → ZMod 2) i
      | 3 => (![0, 1, 0] : Fin 3 → ZMod 2) i := rfl

/-- Positive intended-domain witness: `pawScrambledMatrix` has a simple column matroid, fails
`HasConsecutiveOnesCols` directly, yet satisfies
`IsSimpleGraphic (columnMatroid pawScrambledMatrix)` via a single row swap restoring consecutive
$1$'s. -/
theorem isSimpleGraphic_columnMatroid_pawScrambledMatrix :
    (columnMatroid pawScrambledMatrix).Simple ∧
      ¬ HasConsecutiveOnesCols pawScrambledMatrix ∧
      IsSimpleGraphic (columnMatroid pawScrambledMatrix) := by
  have hsimple : (columnMatroid pawScrambledMatrix).Simple := by
    rw [columnMatroid_simple_iff]
    have hnz : ∀ j : Fin 4, ∃ i : Fin 3, pawScrambledMatrix i j = 1 := by decide
    have hinj : ∀ j₁ j₂ : Fin 4,
        (∀ i : Fin 3, pawScrambledMatrix i j₁ = pawScrambledMatrix i j₂) → j₁ = j₂ := by decide
    refine ⟨fun j h0 ↦ ?_, fun j₁ j₂ h ↦ hinj j₁ j₂ fun i ↦ congr_fun h i⟩
    obtain ⟨i, hi⟩ := hnz j
    exact one_ne_zero (hi.symm.trans (congr_fun h0 i))
  have hnot_cols : ¬ HasConsecutiveOnesCols pawScrambledMatrix := by decide
  refine ⟨hsimple, hnot_cols, ?_⟩
  rw [isSimpleGraphic_columnMatroid_iff_rowOpReachable hsimple]
  refine ⟨pawScrambledMatrix.submatrix (Equiv.swap 0 1) id,
    (rowOpReachable_def _ _).mpr (Relation.ReflTransGen.single (ElementaryRowOp.swap 0 1)), ?_⟩
  decide

end SharpnessAndNonVacuityWitnesses

end Papers.arxiv_1505_04602
