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

public import TauCeti.KnotTheory.BraidWord.ClosingArcs
public import TauCeti.KnotTheory.Khovanov.Computational
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# The annular grading on Khovanov chain groups

Section 1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) starts from a link diagram with a marked point in its complement. In each
complete resolution a circle is *trivial* if it does not enclose the marked point and *nontrivial*
(here: *essential*) if it does. The generators `v_+` and `v_-` of a trivial circle have annular
grading `0`; on an essential circle they have annular gradings `+1` and `-1`.

This module sets up that grading on the enhanced states of a `TauCeti.PDCode`.

## Main definitions

* `AnnularCut D`: the combinatorial record of the marked point. It lists the arcs of `D` crossed
  by a ray from the marked point to infinity (one half-edge per arc) together with the winding
  parity of each crossing-free component.
* `AnnularCut.IsAnnularRay`: the condition that the listed arcs really are those met by a ray
  between two faces, so that the cut comes from a single puncture.
* `AnnularCut.circleEssential`: the parity (in `ZMod 2`) of the number of times a circle of a
  resolution meets the ray: `1` for an essential circle and `0` for a trivial one.
* `AnnularCut.labelingAnnularDegree` and `AnnularCut.enhancedAnnularDegree`: the annular grading
  of a labelling of the circles of a resolution, and of an enhanced state.

## Main results

* `AnnularCut.circleEssential_saddle_sum`: along a saddle, the parity of a circle is the sum of
  the parities of the circles it is made from. In particular a merged circle is essential exactly
  when one of the two merging circles is (`AnnularCut.circleEssential_merge_crossing`), and the
  circles away from the saddle are unaffected (`AnnularCut.circleEssential_saddle_of_ne`).
* `AnnularCut.labelingAnnularDegree_merge_shift` and
  `AnnularCut.labelingAnnularDegree_split_shift`: a merge or split of circles changes the annular
  grading by `0` or `-2`. This is the local computation behind the decomposition
  `d_Kh = d_Kh^0 + d_Kh^{-2}`. Since only the circles through the crossing change, it reduces to
  a check over the parities and labels of those circles
  (`AnnularCut.merge_annular_shift_zero_or_neg_two` and its two analogues for splits).
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti CategoryTheory Finset Matrix Polynomial

/-! ### Marked points and essential circles -/

/-- A marked point in the complement of a planar diagram `D`, recorded combinatorially: the set of
arcs of `D` crossed by a ray from the marked point to infinity (one half-edge for each such arc),
and for each crossing-free circle of `D` the parity of its winding number around the marked point.

The structure itself only asks for a set of arcs, that is, a mod 2 cochain on the arcs of `D`.
The condition that these arcs are the ones met by a ray from a single marked point is
`AnnularCut.IsAnnularRay`. -/
structure AnnularCut {n : ℕ} (D : PDCode n) where
  /-- One half-edge on each arc crossed by the ray from the marked point. -/
  rayHalfEdges : Finset (Fin (4 * n))
  /-- At most one half-edge of each arc lies in `rayHalfEdges`. -/
  disjoint_edgePair : ∀ h ∈ rayHalfEdges, D.edgePair.val h ∉ rayHalfEdges
  /-- The parity of the winding number of each crossing-free circle around the marked point: `1`
  for an essential circle and `0` for a trivial one. -/
  circleWeight : Fin D.crossinglessComponentCount → ZMod 2

namespace AnnularCut

variable {n : ℕ} {D : PDCode n}

/-- The connected component of the diagram `D` that contains the face `f`, as an orbit of the
monodromy group on half-edges. -/
def faceOrbit (D : PDCode n) (f : D.Face) : D.toPermutationTriple.MonodromyOrbit :=
  Quotient.mk _ (D.face_surjective f).choose

/-- The face through the half-edge `h` lies in the connected component of `h`. -/
theorem faceOrbit_face (D : PDCode n) (h : Fin (4 * n)) :
    faceOrbit D (D.face h) = Quotient.mk _ h :=
  Quotient.sound (D.mem_orbit_of_face_eq_face (D.face_surjective (D.face h)).choose_spec.symm)

/-- The two faces on either side of an arc lie in the same connected component. -/
theorem faceOrbit_face_edgePair (D : PDCode n) (h : Fin (4 * n)) :
    faceOrbit D (D.face (D.edgePair.val h)) = faceOrbit D (D.face h) := by
  rw [faceOrbit_face, faceOrbit_face]
  exact Quotient.sound (D.mem_orbit_of_face_edgePair_eq_face (h := h) (h' := D.edgePair.val h) rfl)

/-- The number, modulo 2, of times the boundary of the face `f` meets the ray: each arc of
`cut.rayHalfEdges` counts once for each of its two sides that is `f`. For a ray between two faces
this is `1` exactly at the two end faces. -/
def faceCoboundary (cut : AnnularCut D) (f : D.Face) : ZMod 2 := by
  classical
  exact ∑ h ∈ cut.rayHalfEdges,
    ((if D.face h = f then (1 : ZMod 2) else 0) +
     (if D.face (D.edgePair.val h) = f then (1 : ZMod 2) else 0))

/-- The defining sum of `AnnularCut.faceCoboundary`, for any decidable equality of faces. -/
theorem faceCoboundary_eq [DecidableEq D.Face] (cut : AnnularCut D) (f : D.Face) :
    cut.faceCoboundary f =
      ∑ h ∈ cut.rayHalfEdges,
        ((if D.face h = f then (1 : ZMod 2) else 0) +
         (if D.face (D.edgePair.val h) = f then (1 : ZMod 2) else 0)) := by
  unfold faceCoboundary
  refine Finset.sum_congr rfl fun h _ => ?_
  congr 1 <;> split_ifs <;> rfl

/-- The arcs of `cut` are those met by a ray from a single marked point: in each connected
component of `D` there are faces `f₀` and `f₁` (the face containing the marked point and the outer
face, which may coincide) such that the boundary of a face meets the ray an odd number of times
exactly when `f₀ ≠ f₁` and the face is `f₀` or `f₁`. -/
@[expose] def IsAnnularRay (cut : AnnularCut D) : Prop :=
  ∀ O : D.toPermutationTriple.MonodromyOrbit,
    ∃ f₀ f₁ : D.Face,
      faceOrbit D f₀ = O ∧ faceOrbit D f₁ = O ∧
      ∀ f : D.Face, faceOrbit D f = O →
        (cut.faceCoboundary f = 1 ↔ f₀ ≠ f₁ ∧ (f = f₀ ∨ f = f₁))

/-- The parity of the number of times a circle of the resolution `s` meets the ray: `1` if the
circle is essential (encloses the marked point) and `0` if it is trivial. -/
@[expose] def circleEssential (cut : AnnularCut D) (s : Fin n → Bool) :
    D.ResolvedCircle s → ZMod 2
  | .inl C =>
      ∑ h ∈ cut.rayHalfEdges,
        if (⟦h⟧ : D.CrossingCircle s) = C then (1 : ZMod 2) else 0
  | .inr i => cut.circleWeight i

/-- The annular grading of a generator on a single circle of parity `e`, where the label `b` is
`false` for `v_+` and `true` for `v_-`: `0` on a trivial circle, and `+1` for `v_+` and `-1` for
`v_-` on an essential circle. -/
@[expose] def circleWeightVal (e : ZMod 2) (b : Bool) : ℤ :=
  if e = 1 then (if b then -1 else 1) else 0

/-- The annular grading of a labelling `l` of the circles of the resolution `s`: the sum of the
annular gradings of the labels. -/
@[expose] def labelingAnnularDegree (cut : AnnularCut D) (s : Fin n → Bool)
    (l : D.ResolvedCircle s → Bool) : ℤ :=
  ∑ C : D.ResolvedCircle s, circleWeightVal (cut.circleEssential s C) (l C)

/-- The annular grading of an enhanced state. -/
@[expose] def enhancedAnnularDegree (cut : AnnularCut D) (e : D.EnhancedState) : ℤ :=
  cut.labelingAnnularDegree e.fst e.snd

/-- **Parity is additive along a saddle.** Along a saddle collapsing the circles of `s` onto the
circles of `t`, the parity of each circle of `t` is the sum in `ZMod 2` of the parities of the
circles of `s` that map to it. -/
theorem circleEssential_saddle_sum (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)
    (C' : D.ResolvedCircle t) :
    cut.circleEssential t C' =
      ∑ C ∈ Finset.univ.filter (fun C => D.saddleResolvedCircleMap hst ht C = C'),
        cut.circleEssential s C := by
  -- Sum over the crossing-bearing and the crossing-free circles of `s` separately.
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  cases C' with
  | inr i =>
    -- A crossing-free circle is its own fibre.
    simp [circleEssential]
  | inl cc =>
    -- A half-edge lies on `cc` exactly when its circle in `s` maps to `cc`.
    calc cut.circleEssential t (.inl cc)
        = ∑ h ∈ cut.rayHalfEdges, if (⟦h⟧ : D.CrossingCircle t) = cc then (1 : ZMod 2) else 0 :=
          rfl
      _ = ∑ h ∈ cut.rayHalfEdges, ∑ C : D.CrossingCircle s with D.saddleCircleMap hst ht C = cc,
            if (⟦h⟧ : D.CrossingCircle s) = C then (1 : ZMod 2) else 0 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PDCode.saddleCircleMap_mk]
      _ = ∑ C : D.CrossingCircle s with D.saddleCircleMap hst ht C = cc,
            cut.circleEssential s (.inl C) := Finset.sum_comm
      _ = _ := by simp [Finset.sum_filter]

/-- If two circles of `s` pass through the crossing `c`, then the circles through slots `0` and
`2` of `c` are distinct. -/
theorem crossing_zero_ne_two_of_card_eq_two {s : Fin n → Bool} {c : Fin n}
    (hs : #(D.circlesAt s c) = 2) :
    (⟦D.crossing c 0⟧ : D.CrossingCircle s) ≠ ⟦D.crossing c 2⟧ := by
  intro heq
  have hpair := D.circlesAt_eq_pair s c
  rw [heq, Finset.pair_eq_singleton] at hpair
  rw [hpair, Finset.card_singleton] at hs
  omega

/-- Along a merge, the parity of the merged circle is the sum of the parities of the two circles
of `s` through the crossing. -/
theorem circleEssential_merge_crossing (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2) :
    cut.circleEssential t (.inl ⟦D.crossing c 0⟧) =
      cut.circleEssential s (.inl ⟦D.crossing c 0⟧) +
      cut.circleEssential s (.inl ⟦D.crossing c 2⟧) := by
  have ht := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
  have hne : (.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle s) ≠ .inl ⟦D.crossing c 2⟧ :=
    fun h => crossing_zero_ne_two_of_card_eq_two hs (Sum.inl.inj h)
  rw [cut.circleEssential_saddle_sum hst ht, D.filter_saddleResolvedCircleMap_eq_crossing hst ht,
    Finset.sum_pair hne]

/-- A circle of `s` that does not pass through the changed crossing is the only circle with its
image under the saddle map. -/
theorem saddleResolvedCircleMap_eq_iff_of_ne {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)
    {C : D.ResolvedCircle s}
    (h0 : C ≠ .inl ⟦D.crossing c 0⟧) (h2 : C ≠ .inl ⟦D.crossing c 2⟧)
    (C' : D.ResolvedCircle s) :
    D.saddleResolvedCircleMap hst ht C' = D.saddleResolvedCircleMap hst ht C ↔ C' = C := by
  rw [D.saddleResolvedCircleMap_eq_iff hst ht]
  exact ⟨fun h => h.elim id fun h' => (h'.right.elim h0 h2).elim, Or.inl⟩

/-- A circle that does not pass through the changed crossing keeps its parity along a saddle. -/
theorem circleEssential_saddle_of_ne (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)
    {C : D.ResolvedCircle s}
    (h0 : C ≠ .inl ⟦D.crossing c 0⟧)
    (h2 : C ≠ .inl ⟦D.crossing c 2⟧) :
    cut.circleEssential t (D.saddleResolvedCircleMap hst ht C) = cut.circleEssential s C := by
  rw [cut.circleEssential_saddle_sum hst ht]
  simp only [saddleResolvedCircleMap_eq_iff_of_ne hst ht h0 h2, Finset.filter_eq',
    Finset.mem_univ, ite_true, Finset.sum_singleton]

/-- In the labelling produced by a merge, a circle that does not pass through the changed crossing
keeps its label. -/
theorem decide_exists_saddleResolvedCircleMap_eq_of_ne {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)
    (l : D.ResolvedCircle s → Bool) {C : D.ResolvedCircle s}
    (h0 : C ≠ .inl ⟦D.crossing c 0⟧) (h2 : C ≠ .inl ⟦D.crossing c 2⟧) :
    decide (∃ C', D.saddleResolvedCircleMap hst ht C' = D.saddleResolvedCircleMap hst ht C ∧
      l C' = true) = l C := by
  simp only [saddleResolvedCircleMap_eq_iff_of_ne hst ht h0 h2, exists_eq_left,
    Bool.decide_eq_true]

/-! ### The local computation for merges and splits

A merge replaces two circles of parities `e₀`, `e₂` by one circle of parity `e₀ + e₂`, and a split
does the reverse. The annular grading of all other circles is unchanged, so the change in annular
grading is a finite computation in the two parities and the labels involved. -/

/-- The merge `m : V ⊗ V → V` on two circles of parities `e₀`, `e₂` with labels `b₀`, `b₂`, not
both `v_-`, changes the annular grading by `0` or `-2`. -/
theorem merge_annular_shift_zero_or_neg_two (e₀ e₂ : ZMod 2) (b₀ b₂ : Bool)
    (hnot : ¬(b₀ = true ∧ b₂ = true)) :
    circleWeightVal (e₀ + e₂) (b₀ || b₂) -
        (circleWeightVal e₀ b₀ + circleWeightVal e₂ b₂) = 0 ∨
    circleWeightVal (e₀ + e₂) (b₀ || b₂) -
        (circleWeightVal e₀ b₀ + circleWeightVal e₂ b₂) = -2 := by
  revert e₀ e₂ b₀ b₂ hnot
  decide

/-- The split `Δ : V → V ⊗ V` applied to `v_-`, which is `v_- ↦ v_- ⊗ v_-`, changes the annular
grading by `0` or `-2`. -/
theorem split_true_annular_shift_zero_or_neg_two (e₀ e₂ : ZMod 2) :
    (circleWeightVal e₀ true + circleWeightVal e₂ true) -
        circleWeightVal (e₀ + e₂) true = 0 ∨
    (circleWeightVal e₀ true + circleWeightVal e₂ true) -
        circleWeightVal (e₀ + e₂) true = -2 := by
  revert e₀ e₂
  decide

/-- The split `Δ : V → V ⊗ V` applied to `v_+`, which is `v_+ ↦ v_- ⊗ v_+ + v_+ ⊗ v_-`: each of
the two terms changes the annular grading by `0` or `-2`. -/
theorem split_false_annular_shift_zero_or_neg_two (e₀ e₂ : ZMod 2) :
    ((circleWeightVal e₀ true + circleWeightVal e₂ false) -
        circleWeightVal (e₀ + e₂) false = 0 ∨
     (circleWeightVal e₀ true + circleWeightVal e₂ false) -
        circleWeightVal (e₀ + e₂) false = -2) ∧
    ((circleWeightVal e₀ false + circleWeightVal e₂ true) -
        circleWeightVal (e₀ + e₂) false = 0 ∨
     (circleWeightVal e₀ false + circleWeightVal e₂ true) -
        circleWeightVal (e₀ + e₂) false = -2) := by
  revert e₀ e₂
  decide

/-- The annular grading of a labelling, with the contribution of one circle `C₀` split off. -/
theorem labelingAnnularDegree_eq_add_sum_erase (cut : AnnularCut D) (s : Fin n → Bool)
    (l : D.ResolvedCircle s → Bool) (C₀ : D.ResolvedCircle s) :
    cut.labelingAnnularDegree s l =
      circleWeightVal (cut.circleEssential s C₀) (l C₀) +
        ∑ C ∈ Finset.univ.erase C₀, circleWeightVal (cut.circleEssential s C) (l C) :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ C₀)).symm

/-- The annular grading of a labelling, with the contributions of two distinct circles `C₀` and
`C₂` split off. -/
private theorem labelingAnnularDegree_eq_add_add_sum_erase (cut : AnnularCut D)
    (s : Fin n → Bool) (l : D.ResolvedCircle s → Bool) {C₀ C₂ : D.ResolvedCircle s}
    (hne : C₀ ≠ C₂) :
    cut.labelingAnnularDegree s l =
      (circleWeightVal (cut.circleEssential s C₀) (l C₀) +
        circleWeightVal (cut.circleEssential s C₂) (l C₂)) +
        ∑ C ∈ (Finset.univ.erase C₀).erase C₂,
          circleWeightVal (cut.circleEssential s C) (l C) := by
  rw [cut.labelingAnnularDegree_eq_add_sum_erase s l C₀,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ C₂⟩), add_assoc]

/-- Along a saddle collapsing the two circles of `s` through the crossing `c` into one circle of
`t`, the saddle map is a bijection between the remaining circles of `s` and the remaining circles
of `t`. Hence a sum over the former equals the corresponding sum over the latter. -/
lemma sum_erase_two_saddle_eq {α : Type*} [AddCommMonoid α]
    {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (ht : #(D.circlesAt t c) = 1)
    (g : D.ResolvedCircle s → α) (g' : D.ResolvedCircle t → α)
    (hfg : ∀ C, C ≠ .inl ⟦D.crossing c 0⟧ → C ≠ .inl ⟦D.crossing c 2⟧ →
      g' (D.saddleResolvedCircleMap hst ht C) = g C) :
    ∑ C ∈ (Finset.univ.erase (.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle s)).erase
        (.inl ⟦D.crossing c 2⟧), g C =
    ∑ C ∈ Finset.univ.erase (.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle t), g' C := by
  -- Membership in either index set says that the circle avoids the changed crossing.
  have hmem_s : ∀ C : D.ResolvedCircle s,
      C ∈ (Finset.univ.erase (.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle s)).erase
        (.inl ⟦D.crossing c 2⟧) ↔ C ≠ .inl ⟦D.crossing c 0⟧ ∧ C ≠ .inl ⟦D.crossing c 2⟧ :=
    fun C => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact and_comm
  have hmem_t : ∀ C : D.ResolvedCircle s,
      D.saddleResolvedCircleMap hst ht C ∈
        Finset.univ.erase (.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle t) ↔
      C ≠ .inl ⟦D.crossing c 0⟧ ∧ C ≠ .inl ⟦D.crossing c 2⟧ := fun C => by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq,
      D.saddleResolvedCircleMap_eq_crossing_iff hst ht, not_or]
  refine Finset.sum_bij (fun C _ => D.saddleResolvedCircleMap hst ht C) ?_ ?_ ?_ ?_
  · exact fun C hC => (hmem_t C).mpr ((hmem_s C).mp hC)
  · intro C₁ _ C₂ hC₂ heq
    obtain ⟨h0, h2⟩ := (hmem_s C₂).mp hC₂
    exact (saddleResolvedCircleMap_eq_iff_of_ne hst ht h0 h2 C₁).mp heq
  · intro C' hC'
    obtain ⟨C, rfl⟩ := D.saddleResolvedCircleMap_surjective hst ht C'
    exact ⟨C, (hmem_s C).mpr ((hmem_t C).mp hC'), rfl⟩
  · intro C hC
    obtain ⟨h0, h2⟩ := (hmem_s C).mp hC
    exact (hfg C h0 h2).symm

/-- **A merge changes the annular grading by `0` or `-2`.** Let two circles of `s` merge into one
circle of `t`, and let `l` be a labelling of the circles of `s` that does not label both merging
circles `v_-`. The merge sends `l` to the labelling `l'` of the circles of `t` in which the merged
circle is `v_-` if one of the two merging circles is, and every other circle keeps its label. The
annular grading of `l'` is that of `l`, or `2` less. -/
theorem labelingAnnularDegree_merge_shift (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (l : D.ResolvedCircle s → Bool)
    (hnot : ¬(l (.inl ⟦D.crossing c 0⟧) = true ∧ l (.inl ⟦D.crossing c 2⟧) = true)) :
    let ht := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
    let f := D.saddleResolvedCircleMap hst ht
    let l' : D.ResolvedCircle t → Bool := fun C => decide (∃ C', f C' = C ∧ l C' = true)
    cut.labelingAnnularDegree t l' = cut.labelingAnnularDegree s l ∨
    cut.labelingAnnularDegree t l' = cut.labelingAnnularDegree s l - 2 := by
  intro ht f l'
  let C₀ : D.ResolvedCircle s := .inl ⟦D.crossing c 0⟧
  let C₂ : D.ResolvedCircle s := .inl ⟦D.crossing c 2⟧
  let Ct : D.ResolvedCircle t := .inl ⟦D.crossing c 0⟧
  have hne : C₀ ≠ C₂ := fun h => crossing_zero_ne_two_of_card_eq_two hs (Sum.inl.inj h)
  -- The merged circle carries the sum of the two parities and the product of the two labels.
  have hess : cut.circleEssential t Ct = cut.circleEssential s C₀ + cut.circleEssential s C₂ :=
    cut.circleEssential_merge_crossing hst hc hs
  have hlab : l' Ct = (l C₀ || l C₂) :=
    D.decide_exists_saddleResolvedCircleMap_eq_crossing hst ht l
  -- Every other circle keeps its parity and its label.
  have hrest : ∑ C ∈ (Finset.univ.erase C₀).erase C₂,
        circleWeightVal (cut.circleEssential s C) (l C) =
      ∑ C ∈ Finset.univ.erase Ct, circleWeightVal (cut.circleEssential t C) (l' C) :=
    sum_erase_two_saddle_eq hst ht _ _ fun C h0 h2 => by
      rw [cut.circleEssential_saddle_of_ne hst ht h0 h2]
      exact congrArg _ (decide_exists_saddleResolvedCircleMap_eq_of_ne hst ht l h0 h2)
  have hloc := merge_annular_shift_zero_or_neg_two
    (cut.circleEssential s C₀) (cut.circleEssential s C₂) (l C₀) (l C₂) hnot
  rw [cut.labelingAnnularDegree_eq_add_sum_erase t l' Ct,
    cut.labelingAnnularDegree_eq_add_add_sum_erase s l hne, hrest, hess, hlab]
  omega

/-- **A split changes the annular grading by `0` or `-2`.** Let one circle of `s` split into two
circles of `t`, and let `l` be a labelling of the circles of `s`. Write `lPull` for the labelling
of the circles of `t` in which both new circles inherit the label of the circle that splits.

* If the splitting circle is labelled `v_-`, the split sends `l` to `lPull` (`v_- ↦ v_- ⊗ v_-`).
* If it is labelled `v_+`, the split sends `l` to the sum of the two labellings obtained from
  `lPull` by relabelling one of the two new circles `v_-` (`v_+ ↦ v_- ⊗ v_+ + v_+ ⊗ v_-`).

Each labelling that occurs has the annular grading of `l`, or `2` less. -/
theorem labelingAnnularDegree_split_shift (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (ht : #(D.circlesAt t c) = 2)
    (l : D.ResolvedCircle s → Bool) :
    let hs := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two (fun j hj => (hst j hj).symm)
      hc.symm ht
    let f := D.saddleResolvedCircleMap (fun j hj => (hst j hj).symm) hs
    let lPull : D.ResolvedCircle t → Bool := fun C => l (f C)
    (l (.inl ⟦D.crossing c 0⟧) = true →
      cut.labelingAnnularDegree t lPull = cut.labelingAnnularDegree s l ∨
      cut.labelingAnnularDegree t lPull = cut.labelingAnnularDegree s l - 2) ∧
    (l (.inl ⟦D.crossing c 0⟧) = false →
      (cut.labelingAnnularDegree t (Function.update lPull (.inl ⟦D.crossing c 0⟧) true) =
          cut.labelingAnnularDegree s l ∨
       cut.labelingAnnularDegree t (Function.update lPull (.inl ⟦D.crossing c 0⟧) true) =
          cut.labelingAnnularDegree s l - 2) ∧
      (cut.labelingAnnularDegree t (Function.update lPull (.inl ⟦D.crossing c 2⟧) true) =
          cut.labelingAnnularDegree s l ∨
       cut.labelingAnnularDegree t (Function.update lPull (.inl ⟦D.crossing c 2⟧) true) =
          cut.labelingAnnularDegree s l - 2)) := by
  intro hs f lPull
  let C₀ : D.ResolvedCircle t := .inl ⟦D.crossing c 0⟧
  let C₂ : D.ResolvedCircle t := .inl ⟦D.crossing c 2⟧
  let Cs : D.ResolvedCircle s := .inl ⟦D.crossing c 0⟧
  have hts : ∀ j, j ≠ c → t j = s j := fun j hj => (hst j hj).symm
  have hne : C₀ ≠ C₂ := fun h => crossing_zero_ne_two_of_card_eq_two ht (Sum.inl.inj h)
  -- Both new circles come from the splitting circle, whose parity is the sum of theirs.
  have hf0 : f C₀ = Cs := (D.saddleResolvedCircleMap_eq_crossing_iff hts hs C₀).mpr (Or.inl rfl)
  have hf2 : f C₂ = Cs := (D.saddleResolvedCircleMap_eq_crossing_iff hts hs C₂).mpr (Or.inr rfl)
  have hess : cut.circleEssential s Cs = cut.circleEssential t C₀ + cut.circleEssential t C₂ :=
    cut.circleEssential_merge_crossing hts hc.symm ht
  -- For a labelling `lt` of the circles of `t` that agrees with `lPull` away from the two new
  -- circles, the difference of annular gradings only involves the circles through the crossing.
  have hdiff : ∀ lt : D.ResolvedCircle t → Bool, (∀ C, C ≠ C₀ → C ≠ C₂ → lt C = lPull C) →
      cut.labelingAnnularDegree t lt - cut.labelingAnnularDegree s l =
        (circleWeightVal (cut.circleEssential t C₀) (lt C₀) +
          circleWeightVal (cut.circleEssential t C₂) (lt C₂)) -
        circleWeightVal (cut.circleEssential t C₀ + cut.circleEssential t C₂) (l Cs) := by
    intro lt hlt
    have hrest : ∑ C ∈ (Finset.univ.erase C₀).erase C₂,
          circleWeightVal (cut.circleEssential t C) (lt C) =
        ∑ C ∈ Finset.univ.erase Cs, circleWeightVal (cut.circleEssential s C) (l C) :=
      sum_erase_two_saddle_eq hts hs _ _ fun C h0 h2 => by
        rw [hlt C h0 h2, cut.circleEssential_saddle_of_ne hts hs h0 h2]
    rw [cut.labelingAnnularDegree_eq_add_add_sum_erase t lt hne,
      cut.labelingAnnularDegree_eq_add_sum_erase s l Cs, hrest, hess]
    ring
  have h0 : lPull C₀ = l Cs := congrArg l hf0
  have h2 : lPull C₂ = l Cs := congrArg l hf2
  refine ⟨fun hlT => ?_, fun hlF => ⟨?_, ?_⟩⟩
  · have h := hdiff lPull fun _ _ _ => rfl
    have hloc := split_true_annular_shift_zero_or_neg_two
      (cut.circleEssential t C₀) (cut.circleEssential t C₂)
    rw [h0, h2, hlT] at h
    omega
  · have h := hdiff (Function.update lPull (.inl ⟦D.crossing c 0⟧) true)
      fun C hC0 _ => Function.update_of_ne hC0 _ _
    have hloc := (split_false_annular_shift_zero_or_neg_two
      (cut.circleEssential t C₀) (cut.circleEssential t C₂)).left
    rw [Function.update_self, Function.update_of_ne hne.symm, h2, hlF] at h
    omega
  · have h := hdiff (Function.update lPull (.inl ⟦D.crossing c 2⟧) true)
      fun C _ hC2 => Function.update_of_ne hC2 _ _
    have hloc := (split_false_annular_shift_zero_or_neg_two
      (cut.circleEssential t C₀) (cut.circleEssential t C₂)).right
    rw [Function.update_self, Function.update_of_ne hne, h0, hlF] at h
    omega

end AnnularCut

end Papers.arxiv_1505_04484
