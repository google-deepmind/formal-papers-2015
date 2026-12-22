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

public import Papers.arxiv_1505_04484.GaussianElim
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# Independence of the numbering of the crossings

A planar diagram code `TauCeti.OrientedPDCode n` numbers the crossings and the half-edges of a
link diagram. Lemma 1.1 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov homology*
(`arXiv:1505.04484v1`) asserts that the homotopy type of the complex with differential
`d_Kh^0 + β d_Kh^{-2}` is an invariant of the annular link, so it cannot depend on these
numberings. This module proves that renumbering the crossings and the half-edges of a diagram
(`TauCeti.OrientedPDCode.relabel`) changes `annularDeformedComplex` by an isomorphism of triply
graded complexes over `K[β]`.

## Main definitions

* `relabelCrossingCircleEquiv`, `relabelResolvedCircleEquiv` and
  `orientedRelabelResolvedCircleEquiv`: the bijection between the circles of a resolution of a
  diagram and the circles of the corresponding resolution of the renumbered diagram.
* `stateInvCount`: the number of pairs of `B`-smoothed crossings of a state whose order is
  reversed by the renumbering.
* `annularDeformedComplexRelabelIso`: the isomorphism between the complexes of Lemma 1.1 of a
  diagram and of the renumbered diagram.

## Main results

* `resolutionEdgeMap_entry_congr`: two edge maps have the same coefficients in the bases of
  labellings as soon as there are bijections between their source circles and between their
  target circles that are compatible with the two saddles.
* `annularDeformedComplex_d_apply`: the entries of the differential `d_Kh^0 + β d_Kh^{-2}`.

## Outline of the proof

The renumbering gives a bijection between the enhanced states of the two diagrams, which
preserves the tridegree `(s, q, a)` when the two marked points give the same parity to
corresponding circles. By `resolutionEdgeMap_entry_congr` the merge and split maps of the two
diagrams have the same coefficients. The Khovanov differentials still differ, because the sign of
an edge of the cube of resolutions counts the `B`-smoothed crossings that come before the changed
crossing, and this depends on the numbering. Along an edge, the two signs differ by the parity of
the change of `stateInvCount`. Hence multiplying each enhanced state `(s, l)` by
`(-1) ^ stateInvCount cross s` turns one differential into the other, and
`GradedFreePolyComplex.isoOfSignedBasisEquiv` gives the isomorphism.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

/-! ### Edge maps and bijections of circles -/

section ResolutionEdgeCongr

variable {K : Type} [CommRing K]

/-- The coefficients of a merge map in the bases of labellings. The coefficient of `l₂` in the
image of `l₁` is `1` if `l₁` does not label both merging circles `v_-`, the label of `l₂` on the
merged circle is `v_-` exactly when one of the merging circles is labelled `v_-`, and `l₂` agrees
with `l₁` on all other circles. Otherwise it is `0`. -/
private theorem resolutionMergeMap_entry_eq {n : ℕ} (D : PDCode n)
    {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (l₁ : D.ResolvedCircle s → Bool) (l₂ : D.ResolvedCircle t → Bool) :
    let ht : #(D.circlesAt t c) = 1 :=
      D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
    (Khovanov.circleBasis K (D.ResolvedCircle t)).repr
        ((D.resolutionMergeMap hst hc hs K).toLinearMap (Khovanov.circleBasis K _ l₁)) l₂ =
      if ¬ (l₁ (.inl ⟦D.crossing c 0⟧) = true ∧ l₁ (.inl ⟦D.crossing c 2⟧) = true) ∧
          l₂ (.inl ⟦D.crossing c 0⟧) =
            (l₁ (.inl ⟦D.crossing c 0⟧) || l₁ (.inl ⟦D.crossing c 2⟧)) ∧
          (∀ C : D.ResolvedCircle s,
            C ≠ .inl ⟦D.crossing c 0⟧ → C ≠ .inl ⟦D.crossing c 2⟧ →
            l₂ (D.saddleResolvedCircleMap hst ht C) = l₁ C)
      then (1 : K) else 0 := by
  classical
  intro ht
  rw [AlgHom.toLinearMap_apply, PDCode.resolutionMergeMap_circleBasis]
  -- `lM` is the labelling produced by the merge when `l₁` does not label both circles `v_-`.
  set lM : D.ResolvedCircle t → Bool := fun C' =>
    decide (∃ C : D.ResolvedCircle s, D.saddleResolvedCircleMap hst ht C = C' ∧ l₁ C = true)
  have h0 : lM (.inl ⟦D.crossing c 0⟧) =
      (l₁ (.inl ⟦D.crossing c 0⟧) || l₁ (.inl ⟦D.crossing c 2⟧)) :=
    D.decide_exists_saddleResolvedCircleMap_eq_crossing hst ht l₁
  have hother : ∀ C : D.ResolvedCircle s,
      C ≠ .inl ⟦D.crossing c 0⟧ → C ≠ .inl ⟦D.crossing c 2⟧ →
      lM (D.saddleResolvedCircleMap hst ht C) = l₁ C := fun C hC0 hC2 =>
    AnnularCut.decide_exists_saddleResolvedCircleMap_eq_of_ne hst ht l₁ hC0 hC2
  -- A labelling `l₂` equals `lM` as soon as it agrees with it on the merged circle and on the
  -- images of the other circles, since the saddle map is surjective.
  have hiff : lM = l₂ ↔
      l₂ (.inl ⟦D.crossing c 0⟧) =
        (l₁ (.inl ⟦D.crossing c 0⟧) || l₁ (.inl ⟦D.crossing c 2⟧)) ∧
      (∀ C : D.ResolvedCircle s,
        C ≠ .inl ⟦D.crossing c 0⟧ → C ≠ .inl ⟦D.crossing c 2⟧ →
        l₂ (D.saddleResolvedCircleMap hst ht C) = l₁ C) := by
    constructor
    · rintro rfl
      exact ⟨h0, hother⟩
    · rintro ⟨hl0, hlrest⟩
      funext C'
      obtain ⟨C, rfl⟩ := D.saddleResolvedCircleMap_surjective hst ht C'
      by_cases hC : C = .inl ⟦D.crossing c 0⟧ ∨ C = .inl ⟦D.crossing c 2⟧
      · rw [(D.saddleResolvedCircleMap_eq_crossing_iff hst ht C).mpr hC, h0, hl0]
      · rw [not_or] at hC
        rw [hother C hC.left hC.right, hlrest C hC.left hC.right]
  by_cases hboth : l₁ (.inl ⟦D.crossing c 0⟧) = true ∧ l₁ (.inl ⟦D.crossing c 2⟧) = true
  · rw [ite_eq_left hboth, map_zero, Finsupp.zero_apply, ite_eq_right (fun h => h.left hboth)]
  · rw [ite_eq_right hboth, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr (hiff.trans (and_iff_right hboth).symm) rfl rfl

/-- The coefficient of `l₂` in the image of `l₁` under an edge map equals the coefficient of the
complementary labelling of `l₁` in the image of the complementary labelling of `l₂` under the edge
map in the opposite direction. This exchanges merges and splits, and holds because the two edge
maps are adjoint for the Frobenius pairing. -/
private theorem resolutionEdgeMap_split_entry_eq_merge {n : ℕ} (D : PDCode n)
    {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
    (hsaddle : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2)
    (l₁ : D.ResolvedCircle s → Bool) (l₂ : D.ResolvedCircle t → Bool) :
    (Khovanov.circleBasis K (D.ResolvedCircle t)).repr
        (D.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁)) l₂ =
      (Khovanov.circleBasis K (D.ResolvedCircle s)).repr
        (D.resolutionEdgeMap (fun j hj => (hst j hj).symm) hc.symm hsaddle.symm K
          (Khovanov.circleBasis K _ (fun C => !l₂ C))) (fun C => !l₁ C) := by
  have h1 := Khovanov.circleDuality_apply_circleBasis
    (D.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁)) (fun C => !l₂ C)
  have h2 := Khovanov.circleDuality_apply_circleBasis
    (D.resolutionEdgeMap (fun j hj => (hst j hj).symm) hc.symm hsaddle.symm K
      (Khovanov.circleBasis K _ (fun C => !l₂ C))) l₁
  have hnot2 : (fun C => !(!l₂ C)) = l₂ := by funext C; simp
  rw [hnot2] at h1
  rw [← h1, PDCode.circleDuality_resolutionEdgeMap, Khovanov.circleDuality_comm, h2]

/-- Two merge maps have the same coefficients in the bases of labellings if bijections `es` of
their source circles and `et` of their target circles match the two pairs of merging circles, the
two merged circles, and the two saddle maps on all other circles. -/
private theorem resolutionMergeMap_entry_congr {n₁ n₂ : ℕ} {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    {s₁ t₁ : Fin n₁ → Bool} {c₁ : Fin n₁}
    (hst₁ : ∀ j, j ≠ c₁ → s₁ j = t₁ j) (hc₁ : s₁ c₁ ≠ t₁ c₁)
    (hs₁ : #(D₁.circlesAt s₁ c₁) = 2)
    {s₂ t₂ : Fin n₂ → Bool} {c₂ : Fin n₂}
    (hst₂ : ∀ j, j ≠ c₂ → s₂ j = t₂ j) (hc₂ : s₂ c₂ ≠ t₂ c₂)
    (hs₂ : #(D₂.circlesAt s₂ c₂) = 2)
    (es : D₁.ResolvedCircle s₁ ≃ D₂.ResolvedCircle s₂)
    (et : D₁.ResolvedCircle t₁ ≃ D₂.ResolvedCircle t₂)
    (hpair : (es (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
          es (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 2⟧) ∨
       (es (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 2⟧ ∧
          es (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 0⟧))
    (ht_eq : et (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧)
    (hrest : ∀ C : D₁.ResolvedCircle s₁,
      C ≠ .inl ⟦D₁.crossing c₁ 0⟧ → C ≠ .inl ⟦D₁.crossing c₁ 2⟧ →
      et (D₁.saddleResolvedCircleMap hst₁
          (D₁.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hc₁ hs₁) C) =
        D₂.saddleResolvedCircleMap hst₂
          (D₂.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hc₂ hs₂) (es C))
    (l₁ : D₂.ResolvedCircle s₂ → Bool) (l₂ : D₂.ResolvedCircle t₂ → Bool) :
    (Khovanov.circleBasis K (D₁.ResolvedCircle t₁)).repr
        ((D₁.resolutionMergeMap hst₁ hc₁ hs₁ K).toLinearMap
          (Khovanov.circleBasis K _ (l₁ ∘ es))) (l₂ ∘ et) =
      (Khovanov.circleBasis K (D₂.ResolvedCircle t₂)).repr
        ((D₂.resolutionMergeMap hst₂ hc₂ hs₂ K).toLinearMap
          (Khovanov.circleBasis K _ l₁)) l₂ := by
  rw [resolutionMergeMap_entry_eq, resolutionMergeMap_entry_eq]
  refine if_congr ?_ rfl rfl
  let ht₁ := D₁.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hc₁ hs₁
  let ht₂ := D₂.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hc₂ hs₂
  -- The three conditions of `resolutionMergeMap_entry_eq` correspond under `es` and `et`.
  have hcomp_and :
      (l₁ (es (.inl ⟦D₁.crossing c₁ 0⟧)) = true ∧ l₁ (es (.inl ⟦D₁.crossing c₁ 2⟧)) = true) ↔
      (l₁ (.inl ⟦D₂.crossing c₂ 0⟧) = true ∧ l₁ (.inl ⟦D₂.crossing c₂ 2⟧) = true) := by
    rcases hpair with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rw [h0, h2]
    · rw [h0, h2]; exact and_comm
  have hcomp_or :
      (l₁ (es (.inl ⟦D₁.crossing c₁ 0⟧)) || l₁ (es (.inl ⟦D₁.crossing c₁ 2⟧))) =
      (l₁ (.inl ⟦D₂.crossing c₂ 0⟧) || l₁ (.inl ⟦D₂.crossing c₂ 2⟧)) := by
    rcases hpair with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rw [h0, h2]
    · rw [h0, h2]; exact Bool.or_comm _ _
  -- A circle is one of the merging circles of `D₁` exactly when its image under `es` is one of
  -- the merging circles of `D₂`.
  have hcross : ∀ C : D₁.ResolvedCircle s₁,
      (es C ≠ .inl ⟦D₂.crossing c₂ 0⟧ ∧ es C ≠ .inl ⟦D₂.crossing c₂ 2⟧) ↔
      (C ≠ .inl ⟦D₁.crossing c₁ 0⟧ ∧ C ≠ .inl ⟦D₁.crossing c₁ 2⟧) := by
    intro C
    rcases hpair with ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rw [← h0, ← h2, es.injective.ne_iff, es.injective.ne_iff]
    · rw [← h0, ← h2, es.injective.ne_iff, es.injective.ne_iff, and_comm]
  have hrest_iff :
      (∀ C : D₁.ResolvedCircle s₁,
        C ≠ .inl ⟦D₁.crossing c₁ 0⟧ → C ≠ .inl ⟦D₁.crossing c₁ 2⟧ →
        l₂ (et (D₁.saddleResolvedCircleMap hst₁ ht₁ C)) = l₁ (es C)) ↔
      (∀ C : D₂.ResolvedCircle s₂,
        C ≠ .inl ⟦D₂.crossing c₂ 0⟧ → C ≠ .inl ⟦D₂.crossing c₂ 2⟧ →
        l₂ (D₂.saddleResolvedCircleMap hst₂ ht₂ C) = l₁ C) := by
    -- Reindex the circles of `D₂` along `es`.
    refine Iff.trans (forall_congr' fun C => ?_) es.forall_congr_right
    constructor
    · intro H hC0 hC2
      obtain ⟨hC0', hC2'⟩ := (hcross C).mp ⟨hC0, hC2⟩
      rw [← hrest C hC0' hC2']
      exact H hC0' hC2'
    · intro H hC0 hC2
      obtain ⟨hC0', hC2'⟩ := (hcross C).mpr ⟨hC0, hC2⟩
      rw [hrest C hC0 hC2]
      exact H hC0' hC2'
  simp only [Function.comp_apply, ht_eq, hcomp_and, hcomp_or, hrest_iff]

/-- **Edge maps only depend on the combinatorics of the saddle.** Consider an edge of the cube of
resolutions of `D₁`, from `s₁` to `t₁` at the crossing `c₁`, and an edge of the cube of `D₂`, from
`s₂` to `t₂` at `c₂`. Let `es` and `et` be bijections between the circles of the two source
resolutions and of the two target resolutions. Suppose that both edges are merges or both are
splits, and that the bijections match the circles through the two crossings (the two circles on
the side with two circles may be exchanged) and commute with the saddle maps on all other circles.
Then the two edge maps have the same coefficients in the bases of labellings: the coefficient of
`l₂ ∘ et` in the image of `l₁ ∘ es` for `D₁` is the coefficient of `l₂` in the image of `l₁` for
`D₂`. -/
theorem resolutionEdgeMap_entry_congr {n₁ n₂ : ℕ} {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    {s₁ t₁ : Fin n₁ → Bool} {c₁ : Fin n₁}
    (hst₁ : ∀ j, j ≠ c₁ → s₁ j = t₁ j) (hc₁ : s₁ c₁ ≠ t₁ c₁)
    (hsaddle₁ : #(D₁.circlesAt s₁ c₁) = 2 ∨ #(D₁.circlesAt t₁ c₁) = 2)
    {s₂ t₂ : Fin n₂ → Bool} {c₂ : Fin n₂}
    (hst₂ : ∀ j, j ≠ c₂ → s₂ j = t₂ j) (hc₂ : s₂ c₂ ≠ t₂ c₂)
    (hsaddle₂ : #(D₂.circlesAt s₂ c₂) = 2 ∨ #(D₂.circlesAt t₂ c₂) = 2)
    (es : D₁.ResolvedCircle s₁ ≃ D₂.ResolvedCircle s₂)
    (et : D₁.ResolvedCircle t₁ ≃ D₂.ResolvedCircle t₂)
    (hmerge_iff : #(D₁.circlesAt s₁ c₁) = 2 ↔ #(D₂.circlesAt s₂ c₂) = 2)
    (hact_m : ∀ (hs₁ : #(D₁.circlesAt s₁ c₁) = 2),
      let ht₁ := D₁.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hc₁ hs₁
      let ht₂ := D₂.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hc₂ (hmerge_iff.mp hs₁)
      ((es (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
          es (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 2⟧) ∨
       (es (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 2⟧ ∧
          es (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 0⟧)) ∧
      et (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
      ∀ C : D₁.ResolvedCircle s₁,
        C ≠ .inl ⟦D₁.crossing c₁ 0⟧ → C ≠ .inl ⟦D₁.crossing c₁ 2⟧ →
        et (D₁.saddleResolvedCircleMap hst₁ ht₁ C) =
          D₂.saddleResolvedCircleMap hst₂ ht₂ (es C))
    (hact_s : ∀ (ht₁ : #(D₁.circlesAt t₁ c₁) = 2),
      let hs₁ := D₁.card_circlesAt_eq_one_of_card_circlesAt_eq_two
        (fun j hj => (hst₁ j hj).symm) hc₁.symm ht₁
      let ht₂ : #(D₂.circlesAt t₂ c₂) = 2 := hsaddle₂.resolve_left (fun h => by
        have := hmerge_iff.mpr h; omega)
      let hs₂ := D₂.card_circlesAt_eq_one_of_card_circlesAt_eq_two
        (fun j hj => (hst₂ j hj).symm) hc₂.symm ht₂
      ((et (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
          et (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 2⟧) ∨
       (et (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 2⟧ ∧
          et (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 0⟧)) ∧
      es (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
      ∀ C : D₁.ResolvedCircle t₁,
        C ≠ .inl ⟦D₁.crossing c₁ 0⟧ → C ≠ .inl ⟦D₁.crossing c₁ 2⟧ →
        es (D₁.saddleResolvedCircleMap (fun j hj => (hst₁ j hj).symm) hs₁ C) =
          D₂.saddleResolvedCircleMap (fun j hj => (hst₂ j hj).symm) hs₂ (et C))
    (l₁ : D₂.ResolvedCircle s₂ → Bool) (l₂ : D₂.ResolvedCircle t₂ → Bool) :
    (Khovanov.circleBasis K (D₁.ResolvedCircle t₁)).repr
        (D₁.resolutionEdgeMap hst₁ hc₁ hsaddle₁ K (Khovanov.circleBasis K _ (l₁ ∘ es)))
        (l₂ ∘ et) =
      (Khovanov.circleBasis K (D₂.ResolvedCircle t₂)).repr
        (D₂.resolutionEdgeMap hst₂ hc₂ hsaddle₂ K (Khovanov.circleBasis K _ l₁)) l₂ := by
  by_cases hs₁ : #(D₁.circlesAt s₁ c₁) = 2
  · have hs₂ : #(D₂.circlesAt s₂ c₂) = 2 := hmerge_iff.mp hs₁
    rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs₁,
      PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs₂]
    obtain ⟨hpair, ht_eq, hrest⟩ := hact_m hs₁
    exact resolutionMergeMap_entry_congr (K := K) hst₁ hc₁ hs₁ hst₂ hc₂ hs₂ es et hpair ht_eq
      hrest l₁ l₂
  · have ht₁ : #(D₁.circlesAt t₁ c₁) = 2 := hsaddle₁.resolve_left hs₁
    have hs₂ : #(D₂.circlesAt s₂ c₂) ≠ 2 := fun h => hs₁ (hmerge_iff.mpr h)
    have ht₂ : #(D₂.circlesAt t₂ c₂) = 2 := hsaddle₂.resolve_left hs₂
    rw [resolutionEdgeMap_split_entry_eq_merge D₁, resolutionEdgeMap_split_entry_eq_merge D₂]
    rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ ht₁,
      PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ ht₂]
    obtain ⟨hpair, hs_eq, hrest⟩ := hact_s ht₁
    exact resolutionMergeMap_entry_congr (K := K) (fun j hj => (hst₁ j hj).symm) hc₁.symm ht₁
      (fun j hj => (hst₂ j hj).symm) hc₂.symm ht₂ et es hpair hs_eq hrest
      (fun C => !l₂ C) (fun C => !l₁ C)

end ResolutionEdgeCongr

/-! ### The sign of a renumbering -/

section RelabelIso

variable {K : Type} [CommRing K]

/-- The number of inversions of the renumbering `cross` among the `B`-smoothed crossings of the
state `s`: the pairs of crossings `b < b'`, both `B`-smoothed (`false`) in `s`, with
`cross b' < cross b`. -/
def stateInvCount {n m : ℕ} (cross : Fin n ≃ Fin m) (s : Fin n → Bool) : ℕ :=
  #{p : Fin n × Fin n |
    s p.fst = false ∧ s p.snd = false ∧ p.fst < p.snd ∧ cross p.snd < cross p.fst}

/-- Along an edge of the cube that changes the crossing `c` to the `B`-smoothing, the new
inversions are the pairs formed by `c` and a `B`-smoothed crossing `b` of `s₁` on the other side
of `c` after the renumbering. -/
private theorem stateInvCount_step_diff {n m : ℕ} (cross : Fin n ≃ Fin m)
    {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k) :
    stateInvCount cross s₂ = stateInvCount cross s₁ +
      #{b : Fin n | s₁ b = false ∧ b < c ∧ cross c < cross b} +
      #{b : Fin n | s₁ b = false ∧ c < b ∧ cross b < cross c} := by
  classical
  -- `B` and `C` are the crossings that form a new inversion with `c`, before and after `c`;
  -- `S₁` and `S₂` are the sets of inversions of the two states.
  let B : Finset (Fin n) := Finset.univ.filter fun b =>
    s₁ b = false ∧ b < c ∧ cross c < cross b
  let C : Finset (Fin n) := Finset.univ.filter fun b =>
    s₁ b = false ∧ c < b ∧ cross b < cross c
  let S₁ := Finset.univ.filter fun p : Fin n × Fin n =>
    s₁ p.fst = false ∧ s₁ p.snd = false ∧ p.fst < p.snd ∧ cross p.snd < cross p.fst
  let S₂ := Finset.univ.filter fun p : Fin n × Fin n =>
    s₂ p.fst = false ∧ s₂ p.snd = false ∧ p.fst < p.snd ∧ cross p.snd < cross p.fst
  have hSsub : S₁ ⊆ S₂ := by
    intro p hp
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2, hlt, hclt⟩
    refine ⟨?_, ?_, hlt, hclt⟩
    · by_cases h1 : p.fst = c
      · rw [h1, hc0] at hp1; exact absurd hp1 (by decide)
      · rw [← hst p.fst h1]; exact hp1
    · by_cases h2 : p.snd = c
      · rw [h2, hc0] at hp2; exact absurd hp2 (by decide)
      · rw [← hst p.snd h2]; exact hp2
  -- The new inversions are the pairs `(b, c)` with `b ∈ B` and `(c, b)` with `b ∈ C`.
  let PB := B.image fun b => (b, c)
  let PC := C.image fun b => (c, b)
  have hPB_card : PB.card = B.card :=
    Finset.card_image_of_injective B fun _ _ h => (Prod.mk.inj h).left
  have hPC_card : PC.card = C.card :=
    Finset.card_image_of_injective C fun _ _ h => (Prod.mk.inj h).right
  have hPBPC_disj : Disjoint PB PC := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨b₂, _, heq⟩ := Finset.mem_image.mp hp2
    have hlt := (Finset.mem_filter.mp hb₁).right.right.left
    rw [(Prod.mk.inj heq).left] at hlt
    exact lt_irrefl _ hlt
  have hsdiff : S₂ \ S₁ = PB ∪ PC := by
    ext ⟨x, y⟩
    simp only [S₁, S₂, PB, PC, B, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx2, hy2, hlt, hclt⟩, hnot1⟩
      by_cases hyc : y = c
      · subst hyc
        left
        have hxc : x ≠ y := ne_of_lt hlt
        refine ⟨x, ⟨?_, hlt, hclt⟩, rfl⟩
        rw [hst x hxc]; exact hx2
      · by_cases hxc : x = c
        · subst hxc
          right
          refine ⟨y, ⟨?_, hlt, hclt⟩, rfl⟩
          rw [hst y hyc]; exact hy2
        · exfalso; apply hnot1
          exact ⟨by rw [hst x hxc]; exact hx2, by rw [hst y hyc]; exact hy2, hlt, hclt⟩
    · rintro (⟨b, ⟨hb1, hlt, hclt⟩, heq⟩ | ⟨b, ⟨hb1, hlt, hclt⟩, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hne : b ≠ c := ne_of_lt hlt
        refine ⟨⟨by rw [← hst b hne]; exact hb1, hc1, hlt, hclt⟩, fun h => ?_⟩
        rw [hc0] at h; exact absurd h.right.left (by decide)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hne : b ≠ c := ne_of_gt hlt
        refine ⟨⟨hc1, by rw [← hst b hne]; exact hb1, hlt, hclt⟩, fun h => ?_⟩
        rw [hc0] at h; exact absurd h.left (by decide)
  -- unfold `stateInvCount` and filter cardinalities to `S₁`, `S₂`, `B`, `C`
  change S₂.card = S₁.card + B.card + C.card
  have h1 := Finset.card_sdiff_add_card_eq_card hSsub
  rw [hsdiff, Finset.card_union_of_disjoint hPBPC_disj, hPB_card, hPC_card] at h1
  omega

/-- **The signs of an edge before and after a renumbering.** Along an edge of the cube that
changes the crossing `c` to the `B`-smoothing, the sign of the edge in the renumbered diagram (the
parity of the number of `B`-smoothed crossings before `cross c`) is the sign of the edge in the
original diagram times the parity of the change of `stateInvCount`. -/
private theorem stateInvCount_step_parity {n m : ℕ} (cross : Fin n ≃ Fin m)
    {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k) :
    ((-1 : ℤ) ^ #{b' : Fin m | s₁ (cross.symm b') = false ∧ b' < cross c}) =
      ((-1 : ℤ) ^ stateInvCount cross s₂) * ((-1 : ℤ) ^ stateInvCount cross s₁) *
        ((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c}) := by
  classical
  -- Sort the `B`-smoothed crossings `b` of `s₁` by their position relative to `c` before and
  -- after the renumbering: `A` before and before, `B` before and after, `C` after and before.
  let A : Finset (Fin n) := Finset.univ.filter fun b =>
    s₁ b = false ∧ b < c ∧ cross b < cross c
  let B : Finset (Fin n) := Finset.univ.filter fun b =>
    s₁ b = false ∧ b < c ∧ cross c < cross b
  let C : Finset (Fin n) := Finset.univ.filter fun b =>
    s₁ b = false ∧ c < b ∧ cross b < cross c
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun b _ h1 h2 =>
    lt_asymm h1.right.right h2.right.right
  have hAC_disj : Disjoint A C := Finset.disjoint_filter.mpr fun b _ h1 h2 =>
    lt_asymm h1.right.left h2.right.left
  -- The crossings before `c` in the original numbering are those of `A` and `B`.
  have hk1 : #{b : Fin n | s₁ b = false ∧ b < c} = A.card + B.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj]
    congr 1; ext b
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hlt⟩
      have hne : cross b ≠ cross c := fun h => (ne_of_lt hlt) (cross.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hs, hlt, h⟩
      · exact Or.inr ⟨hs, hlt, h⟩
    · rintro (⟨hs, hlt, _⟩ | ⟨hs, hlt, _⟩) <;> exact ⟨hs, hlt⟩
  -- The crossings before `cross c` in the new numbering are those of `A` and `C`.
  have hk2 : #{b' : Fin m | s₁ (cross.symm b') = false ∧ b' < cross c} = A.card + C.card := by
    have hbij : #{b' : Fin m | s₁ (cross.symm b') = false ∧ b' < cross c} =
        #{b : Fin n | s₁ b = false ∧ cross b < cross c} :=
      Finset.card_equiv cross.symm fun b' => by simp
    rw [hbij, ← Finset.card_union_of_disjoint hAC_disj]
    congr 1; ext b
    simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs, hlt⟩
      have hne : b ≠ c := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hs, h, hlt⟩
      · exact Or.inr ⟨hs, h, hlt⟩
    · rintro (⟨hs, _, hlt⟩ | ⟨hs, _, hlt⟩) <;> exact ⟨hs, hlt⟩
  have hinv_diff : stateInvCount cross s₂ = stateInvCount cross s₁ + B.card + C.card :=
    stateInvCount_step_diff cross hc0 hc1 hst
  -- The exponents `|A| + |C|` and `(inv s₁ + |B| + |C|) + inv s₁ + (|A| + |B|)` have the same
  -- parity.
  rw [hk1, hk2, hinv_diff]
  have hpow : ∀ a b : ℕ, (-1 : ℤ) ^ (a + b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := pow_add _
  have hsq : ∀ k : ℕ, (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := fun k => by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ (A.card + C.card)
      = (-1 : ℤ) ^ A.card * (-1 : ℤ) ^ C.card := hpow _ _
    _ = ((-1 : ℤ) ^ stateInvCount cross s₁ * (-1 : ℤ) ^ stateInvCount cross s₁) *
        ((-1 : ℤ) ^ B.card * (-1 : ℤ) ^ B.card) *
        ((-1 : ℤ) ^ A.card * (-1 : ℤ) ^ C.card) := by rw [hsq, hsq, one_mul, one_mul]
    _ = (-1 : ℤ) ^ (stateInvCount cross s₁ + B.card + C.card) *
        (-1 : ℤ) ^ stateInvCount cross s₁ *
        (-1 : ℤ) ^ (A.card + B.card) := by simp only [hpow]; ring

/-! ### Renumbering circles and enhanced states -/

/-- The bijection between the crossing-bearing circles of the resolution `s` of `D` and those of
the corresponding resolution of the renumbered diagram: the circle through the half-edge `h`
corresponds to the circle through `half h`. -/
def relabelCrossingCircleEquiv {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (s : Fin n → Bool) :
    D.CrossingCircle s ≃ (D.relabel half cross).CrossingCircle (s ∘ cross.symm) := by
  have hsm_comp : (s ∘ cross.symm) ∘ cross = s := by funext i; simp
  have hturn : ∀ h : Fin (4 * n),
      (D.relabel half cross).smoothingTurn
        ((D.relabel half cross).smoothingChoice (s ∘ cross.symm)) (half h) =
        half (D.smoothingTurn (D.smoothingChoice s) h) := by
    intro h
    have hch : ((D.relabel half cross).smoothingChoice (s ∘ cross.symm)) ∘ cross =
        D.smoothingChoice s := by
      rw [PDCode.smoothingChoice_relabel, hsm_comp]
      funext i; simp
    rw [PDCode.smoothingTurn_relabel, hch, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  let fwd : D.CrossingCircle s → (D.relabel half cross).CrossingCircle (s ∘ cross.symm) :=
    Quotient.lift (fun h => ⟦half h⟧) fun h₁ h₂ hrel => by
      apply Quotient.sound
      induction hrel with
      | rel x y h =>
        apply Relation.EqvGen.rel
        rcases h with rfl | rfl
        · left; simp [PDCode.relabel_edgePair]
        · right; exact (hturn x).symm
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  let bwd : (D.relabel half cross).CrossingCircle (s ∘ cross.symm) → D.CrossingCircle s :=
    Quotient.lift (fun h => ⟦half.symm h⟧) fun h₁ h₂ hrel => by
      apply Quotient.sound
      induction hrel with
      | rel x y h =>
        apply Relation.EqvGen.rel
        rcases h with rfl | rfl
        · left; simp [PDCode.relabel_edgePair]
        · right
          have h1 := hturn (half.symm x)
          rw [Equiv.apply_symm_apply] at h1
          exact (Equiv.symm_apply_eq half).mpr h1
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun C => Quotient.inductionOn C fun h => by
        -- reduce `bwd (fwd ⟦h⟧)` on quotient representatives
        change (⟦half.symm (half h)⟧ : D.CrossingCircle s) = ⟦h⟧
        rw [Equiv.symm_apply_apply]
      right_inv := fun C => Quotient.inductionOn C fun h => by
        -- reduce `fwd (bwd ⟦h⟧)` on quotient representatives
        change (⟦half (half.symm h)⟧ : (D.relabel half cross).CrossingCircle _) = ⟦h⟧
        rw [Equiv.apply_symm_apply] }

/-- The bijection between all circles of the resolution `s` of `D` and those of the corresponding
resolution of the renumbered diagram, extending `relabelCrossingCircleEquiv` by the identification
of the crossing-free circles. -/
def relabelResolvedCircleEquiv {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (s : Fin n → Bool) :
    D.ResolvedCircle s ≃ (D.relabel half cross).ResolvedCircle (s ∘ cross.symm) :=
  Equiv.sumCongr (relabelCrossingCircleEquiv D half cross s)
    (finCongr (D.relabel_crossinglessComponentCount half cross).symm)

/-- The bijection `relabelResolvedCircleEquiv` for an oriented diagram. -/
def orientedRelabelResolvedCircleEquiv {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (s : Fin n → Bool) :
    D.toPDCode.ResolvedCircle s ≃
      (D.relabel half cross).toPDCode.ResolvedCircle (s ∘ cross.symm) :=
  (relabelResolvedCircleEquiv D.toPDCode half cross s).trans
    (Equiv.cast (by rw [OrientedPDCode.relabel_toPDCode]))

/-- The bijection `orientedRelabelResolvedCircleEquiv` sends the circle through the half-edge `h`
to the circle through `half h`. Here the renumbered diagram is any `D₂` equal to
`D₁.relabel half cross`. -/
theorem orientedRelabelResolvedCircleEquiv_inl_mk {n m : ℕ} (D₁ : OrientedPDCode n)
    (D₂ : OrientedPDCode m) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hEq : D₂ = D₁.relabel half cross) (s : Fin n → Bool) (h : Fin (4 * n)) :
    ((orientedRelabelResolvedCircleEquiv D₁ half cross s).trans
        (Equiv.cast (congrArg (fun D : OrientedPDCode m =>
          D.toPDCode.ResolvedCircle (s ∘ cross.symm)) hEq.symm))) (Sum.inl ⟦h⟧) =
      (Sum.inl (⟦half h⟧ : D₂.toPDCode.CrossingCircle (s ∘ cross.symm))) := by
  subst hEq
  simp only [orientedRelabelResolvedCircleEquiv, Equiv.trans_apply, Equiv.cast_refl,
    Equiv.refl_apply]
  have h1 : D₁.toPDCode.relabel half cross = (D₁.relabel half cross).toPDCode :=
    (D₁.relabel_toPDCode half cross).symm
  -- unfold `relabelResolvedCircleEquiv` on `Sum.inl ⟦h⟧`
  change (Equiv.cast (congrArg (fun P : PDCode m => P.ResolvedCircle (s ∘ cross.symm)) h1))
      (Sum.inl (⟦half h⟧ : (D₁.toPDCode.relabel half cross).CrossingCircle _)) = _
  generalize (D₁.relabel half cross).toPDCode = P at h1 ⊢
  subst h1
  rfl

/-- The bijection `orientedRelabelResolvedCircleEquiv` sends crossing-free circles to
crossing-free circles. -/
theorem orientedRelabelResolvedCircleEquiv_inr {n m : ℕ} (D₁ : OrientedPDCode n)
    (D₂ : OrientedPDCode m) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hEq : D₂ = D₁.relabel half cross) (s : Fin n → Bool)
    (k : Fin D₁.toPDCode.crossinglessComponentCount) :
    ∃ k' : Fin D₂.toPDCode.crossinglessComponentCount,
      ((orientedRelabelResolvedCircleEquiv D₁ half cross s).trans
          (Equiv.cast (congrArg (fun D : OrientedPDCode m =>
            D.toPDCode.ResolvedCircle (s ∘ cross.symm)) hEq.symm))) (Sum.inr k) = Sum.inr k' := by
  subst hEq
  simp only [orientedRelabelResolvedCircleEquiv, Equiv.trans_apply, Equiv.cast_refl,
    Equiv.refl_apply]
  have h1 : D₁.toPDCode.relabel half cross = (D₁.relabel half cross).toPDCode :=
    (D₁.relabel_toPDCode half cross).symm
  -- unfold `relabelResolvedCircleEquiv` on `Sum.inr k`
  change ∃ k' : Fin (D₁.relabel half cross).toPDCode.crossinglessComponentCount,
    (Equiv.cast (congrArg (fun P : PDCode m => P.ResolvedCircle (s ∘ cross.symm)) h1))
      (Sum.inr (finCongr (D₁.toPDCode.relabel_crossinglessComponentCount half cross).symm k)) =
      Sum.inr k'
  generalize (D₁.relabel half cross).toPDCode = P at h1 ⊢
  subst h1
  exact ⟨finCongr (D₁.toPDCode.relabel_crossinglessComponentCount half cross).symm k, rfl⟩

/-- The circle through a slot of the crossing `c` corresponds to the circle through the same slot
of the crossing `cross c` of the renumbered diagram. -/
private theorem relabelResolvedCircleEquiv_inl_crossing {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (s : Fin n → Bool) (c : Fin n)
    (sl : Fin 4) :
    relabelResolvedCircleEquiv D half cross s (.inl ⟦D.crossing c sl⟧) =
      .inl ⟦(D.relabel half cross).crossing (cross c) sl⟧ := by
  -- unfold `relabelResolvedCircleEquiv` on `Sum.inl`
  change Sum.inl (⟦half (D.crossing c sl)⟧ : (D.relabel half cross).CrossingCircle _) = _
  rw [PDCode.crossing_relabel, Equiv.symm_apply_apply]

/-- A crossing meets the same number of circles before and after the renumbering. -/
private theorem card_circlesAt_relabel {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (s : Fin n → Bool) (c : Fin n) :
    #((D.relabel half cross).circlesAt (s ∘ cross.symm) (cross c)) = #(D.circlesAt s c) := by
  have h : ∀ sl : Fin 4, relabelCrossingCircleEquiv D half cross s ⟦D.crossing c sl⟧ =
      ⟦(D.relabel half cross).crossing (cross c) sl⟧ := fun sl =>
    Sum.inl_injective (relabelResolvedCircleEquiv_inl_crossing D half cross s c sl)
  calc #((D.relabel half cross).circlesAt (s ∘ cross.symm) (cross c))
      = #((D.circlesAt s c).map (relabelCrossingCircleEquiv D half cross s).toEmbedding) := by
        rw [(D.relabel half cross).circlesAt_eq_pair, D.circlesAt_eq_pair, Finset.map_insert,
          Finset.map_singleton, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, h 0, h 2]
    _ = #(D.circlesAt s c) := Finset.card_map _

/-- The bijections of circles commute with the saddle maps of the two diagrams. -/
private theorem relabelResolvedCircleEquiv_saddle {n m : ℕ} (D : PDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) {sa sb : Fin n → Bool} {c : Fin n}
    (hsab : ∀ k, k ≠ c → sa k = sb k) (hb : #(D.circlesAt sb c) = 1)
    (hsab' : ∀ j, j ≠ cross c → (sa ∘ cross.symm) j = (sb ∘ cross.symm) j)
    (hb' : #((D.relabel half cross).circlesAt (sb ∘ cross.symm) (cross c)) = 1)
    (C : D.ResolvedCircle sa) :
    relabelResolvedCircleEquiv D half cross sb (D.saddleResolvedCircleMap hsab hb C) =
      (D.relabel half cross).saddleResolvedCircleMap hsab' hb'
        (relabelResolvedCircleEquiv D half cross sa C) := by
  cases C with
  | inr i =>
    simp only [PDCode.saddleResolvedCircleMap_inr, relabelResolvedCircleEquiv,
      Equiv.sumCongr_apply, Sum.map_inr]
  | inl C =>
    refine Quotient.inductionOn C fun h => ?_
    simp only [PDCode.saddleResolvedCircleMap_inl, relabelResolvedCircleEquiv,
      Equiv.sumCongr_apply, Sum.map_inl]
    -- reduce `relabelCrossingCircleEquiv` on `⟦h⟧` on the right-hand side
    change Sum.inl (relabelCrossingCircleEquiv D half cross sb
        (D.saddleCircleMap hsab hb ⟦h⟧)) =
      Sum.inl ((D.relabel half cross).saddleCircleMap _ _ ⟦half h⟧)
    rw [PDCode.saddleCircleMap_mk, PDCode.saddleCircleMap_mk]
    rfl

/-- The edge maps of a diagram and of the renumbered diagram have the same coefficients in the
bases of labellings, when labellings are transported along `relabelResolvedCircleEquiv`. Here the
renumbered diagram is any `P'` equal to `D.relabel half cross`. -/
private theorem resolutionEdgeMap_relabel_entry {n m : ℕ} (D : PDCode n) (P' : PDCode m)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hP : P' = D.relabel half cross)
    {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (hD : D.IsPlanar) (hP' : P'.IsPlanar)
    (l₁ : D.ResolvedCircle s₁ → Bool) (l₂ : D.ResolvedCircle s₂ → Bool) :
    let e₁ : D.ResolvedCircle s₁ ≃ P'.ResolvedCircle (s₁ ∘ cross.symm) :=
      (relabelResolvedCircleEquiv D half cross s₁).trans (Equiv.cast (by rw [hP]))
    let e₂ : D.ResolvedCircle s₂ ≃ P'.ResolvedCircle (s₂ ∘ cross.symm) :=
      (relabelResolvedCircleEquiv D half cross s₂).trans (Equiv.cast (by rw [hP]))
    let hst' : ∀ j : Fin m, j ≠ cross c → (s₁ ∘ cross.symm) j = (s₂ ∘ cross.symm) j :=
      fun j hj => hst (cross.symm j) (fun h => hj (by rw [← h, Equiv.apply_symm_apply]))
    let hc' : (s₁ ∘ cross.symm) (cross c) ≠ (s₂ ∘ cross.symm) (cross c) := by
      simp [hc0, hc1]
    (Khovanov.circleBasis K (P'.ResolvedCircle (s₂ ∘ cross.symm))).repr
        (P'.resolutionEdgeMap hst' hc'
          (hP'.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst' hc') K
          (Khovanov.circleBasis K _ (l₁ ∘ e₁.symm)))
        (l₂ ∘ e₂.symm) =
      (Khovanov.circleBasis K (D.ResolvedCircle s₂)).repr
        (D.resolutionEdgeMap hst (by rw [hc0, hc1]; decide)
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst (by rw [hc0, hc1]; decide)) K
          (Khovanov.circleBasis K _ l₁)) l₂ := by
  subst hP
  intro e₁ e₂ hst' hc'
  -- The casts in `e₁` and `e₂` are now trivial.
  have he₁ : e₁ = relabelResolvedCircleEquiv D half cross s₁ := by ext C; rfl
  have he₂ : e₂ = relabelResolvedCircleEquiv D half cross s₂ := by ext C; rfl
  rw [he₁, he₂]
  -- Apply `resolutionEdgeMap_entry_congr` to the bijections of circles, which respect the slots
  -- of the crossing and commute with the saddle maps.
  have hentry := resolutionEdgeMap_entry_congr (K := K) hst (by rw [hc0, hc1]; decide)
    (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst (by rw [hc0, hc1]; decide))
    hst' hc' (hP'.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst' hc')
    (relabelResolvedCircleEquiv D half cross s₁)
    (relabelResolvedCircleEquiv D half cross s₂)
    (by rw [card_circlesAt_relabel])
    (fun _ => ⟨Or.inl ⟨relabelResolvedCircleEquiv_inl_crossing D half cross s₁ c 0,
        relabelResolvedCircleEquiv_inl_crossing D half cross s₁ c 2⟩,
      relabelResolvedCircleEquiv_inl_crossing D half cross s₂ c 0,
      fun C _ _ => relabelResolvedCircleEquiv_saddle D half cross hst _ _ _ C⟩)
    (fun _ => ⟨Or.inl ⟨relabelResolvedCircleEquiv_inl_crossing D half cross s₂ c 0,
        relabelResolvedCircleEquiv_inl_crossing D half cross s₂ c 2⟩,
      relabelResolvedCircleEquiv_inl_crossing D half cross s₁ c 0,
      fun C _ _ =>
        relabelResolvedCircleEquiv_saddle D half cross (fun j hj => (hst j hj).symm) _ _ _ C⟩)
    (l₁ ∘ (relabelResolvedCircleEquiv D half cross s₁).symm)
    (l₂ ∘ (relabelResolvedCircleEquiv D half cross s₂).symm)
  have hl : ∀ {s : Fin n → Bool} (l : D.ResolvedCircle s → Bool),
      (l ∘ (relabelResolvedCircleEquiv D half cross s).symm) ∘
        relabelResolvedCircleEquiv D half cross s = l := fun l => by funext C; simp
  rw [hl l₁, hl l₂] at hentry
  exact hentry.symm

/-! ### The isomorphism of complexes -/

/-- The entries of the differential `d_Kh^0 + β d_Kh^{-2}` of `annularDeformedComplex`: the entry
of `d_Kh` between two enhanced states of the same annular grading, plus `β` times the entry of
`d_Kh` between two enhanced states whose annular gradings differ by two. Here `β` is the
polynomial variable `X`. -/
theorem annularDeformedComplex_d_apply {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (cut : AnnularCut D.toPDCode)
    (b₂ b₁ : D.toPDCode.EnhancedState) :
    (annularDeformedComplex D hD K cut).d b₂ b₁ =
      Polynomial.C (if cut.enhancedAnnularDegree b₂ = cut.enhancedAnnularDegree b₁
        then khovanovMatrix D hD K b₂ b₁ else 0) +
      Polynomial.X * Polynomial.C
        (if cut.enhancedAnnularDegree b₂ = cut.enhancedAnnularDegree b₁ - 2
         then khovanovMatrix D hD K b₂ b₁ else 0) := rfl

/-- A cast along an equality `a = b` of indices sends `x` to any `y` that is heterogeneously equal
to it. -/
private theorem equiv_cast_congr_heq {α : Type*} {F : α → Type*} {a b : α} (h : a = b)
    {x : F a} {y : F b} (hxy : HEq x y) :
    Equiv.cast (congrArg F h) x = y := by
  subst h; exact eq_of_heq hxy

/-- The bijection between the enhanced states of a diagram and of the renumbered diagram: the
state `s` corresponds to `s ∘ cross.symm`, and labellings are transported along
`orientedRelabelResolvedCircleEquiv`. -/
private def relabelEnhancedStateEquiv {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) :
    D.toPDCode.EnhancedState ≃ (D.relabel half cross).toPDCode.EnhancedState :=
  let D' := D.relabel half cross
  let rE (s : Fin n → Bool) :
      D.toPDCode.ResolvedCircle s ≃ D'.toPDCode.ResolvedCircle (s ∘ cross.symm) :=
    orientedRelabelResolvedCircleEquiv D half cross s
  have hrE_heq : ∀ {s₁ s₂ : Fin n → Bool} (hs : s₁ = s₂)
      {C₁ : D.toPDCode.ResolvedCircle s₁} {C₂ : D.toPDCode.ResolvedCircle s₂},
      HEq C₁ C₂ → HEq (rE s₁ C₁) (rE s₂ C₂) := by
    intro s₁ s₂ hs C₁ C₂ hC
    subst hs; cases eq_of_heq hC; exact HEq.rfl
  { toFun := fun ⟨s, l⟩ => ⟨s ∘ cross.symm, l ∘ (rE s).symm⟩
    invFun := fun ⟨s', l'⟩ =>
      ⟨s' ∘ cross, fun C =>
        l' (Equiv.cast (congrArg D'.toPDCode.ResolvedCircle (by funext j; simp))
          (rE (s' ∘ cross) C))⟩
    left_inv := fun ⟨s, l⟩ => by
      have hcomp : s ∘ cross.symm ∘ cross = s := by funext i; simp
      refine Sigma.ext hcomp ?_
      refine Function.hfunext (congrArg D.toPDCode.ResolvedCircle hcomp) fun C₁ C₂ hC => ?_
      apply heq_of_eq
      dsimp only [Function.comp_apply]
      have heq : Equiv.cast
          (congrArg D'.toPDCode.ResolvedCircle (by funext j; simp))
          (rE ((s ∘ cross.symm) ∘ cross) C₁) = rE s C₂ :=
        equiv_cast_congr_heq (F := D'.toPDCode.ResolvedCircle) (by funext j; simp)
          (hrE_heq hcomp hC)
      rw [heq, Equiv.symm_apply_apply]
    right_inv := fun ⟨s', l'⟩ => by
      have hcomp : (s' ∘ cross) ∘ cross.symm = s' := by funext j; simp
      refine Sigma.ext hcomp ?_
      refine Function.hfunext (congrArg D'.toPDCode.ResolvedCircle hcomp) fun C₁ C₂ hC => ?_
      apply heq_of_eq
      dsimp only [Function.comp_apply]
      have h1 : (rE (s' ∘ cross)) ((rE (s' ∘ cross)).symm C₁) = C₁ := Equiv.apply_symm_apply _ _
      rw [h1]
      exact congrArg l' (equiv_cast_congr_heq (F := D'.toPDCode.ResolvedCircle) hcomp hC) }

/-- **The Khovanov differential of the renumbered diagram.** Under the bijection
`relabelEnhancedStateEquiv` of enhanced states, each entry of `d_Kh` for the renumbered diagram is
the corresponding entry for the original diagram, multiplied by the signs
`(-1) ^ stateInvCount cross s` of its source and target states. -/
private theorem khovanovMatrix_relabel_apply {n m : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hD' : (D.relabel half cross).toPDCode.IsPlanar)
    (x₂ x₁ : D.toPDCode.EnhancedState) :
    khovanovMatrix (D.relabel half cross) hD' K
        (relabelEnhancedStateEquiv D half cross x₂)
        (relabelEnhancedStateEquiv D half cross x₁) =
      ((((-1 : ℤ) ^ stateInvCount cross x₂.fst *
          (-1 : ℤ) ^ stateInvCount cross x₁.fst : ℤ) : K) *
        khovanovMatrix D hD K x₂ x₁) := by
  let D' := D.relabel half cross
  let rE (s : Fin n → Bool) :
      D.toPDCode.ResolvedCircle s ≃ D'.toPDCode.ResolvedCircle (s ∘ cross.symm) :=
    orientedRelabelResolvedCircleEquiv D half cross s
  rcases x₂ with ⟨s₂, l₂⟩
  rcases x₁ with ⟨s₁, l₁⟩
  -- unfold `relabelEnhancedStateEquiv` on enhanced-state pairs
  change khovanovMatrix D' hD' K ⟨s₂ ∘ cross.symm, l₂ ∘ (rE s₂).symm⟩
      ⟨s₁ ∘ cross.symm, l₁ ∘ (rE s₁).symm⟩ = _
  by_cases hedge : ∃ c : Fin n, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k
  · rcases hedge with ⟨c, hc0, hc1, hst⟩
    have hst' : ∀ j : Fin m, j ≠ cross c → (s₁ ∘ cross.symm) j = (s₂ ∘ cross.symm) j := by
      intro j hj
      exact hst (cross.symm j) (fun h => hj (by rw [← h, Equiv.apply_symm_apply]))
    have hc0' : (s₁ ∘ cross.symm) (cross c) = true := by simpa using hc0
    have hc1' : (s₂ ∘ cross.symm) (cross c) = false := by simpa using hc1
    rw [khovanovMatrix_apply_edge D' hD' K (l₁ ∘ (rE s₁).symm) (l₂ ∘ (rE s₂).symm)
        hc0' hc1' hst',
      khovanovMatrix_apply_edge D hD K l₁ l₂ hc0 hc1 hst]
    have hentry :
        (Khovanov.circleBasis K (D'.toPDCode.ResolvedCircle (s₂ ∘ cross.symm))).repr
            (D'.toPDCode.resolutionEdgeMap hst' (by rw [hc0', hc1']; decide)
              (hD'.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst'
                (by rw [hc0', hc1']; decide)) K
              (Khovanov.circleBasis K _ (l₁ ∘ (rE s₁).symm)))
            (l₂ ∘ (rE s₂).symm) =
          (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
            (D.toPDCode.resolutionEdgeMap hst (by rw [hc0, hc1]; decide)
              (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst (by rw [hc0, hc1]; decide)) K
              (Khovanov.circleBasis K _ l₁)) l₂ :=
      resolutionEdgeMap_relabel_entry (K := K) D.toPDCode D'.toPDCode
        half cross (D.relabel_toPDCode half cross) hc0 hc1 hst hD hD' l₁ l₂
    rw [hentry]
    have hpar := stateInvCount_step_parity cross hc0 hc1 hst
    -- unfold function composition in the edge-sign exponent
    change ((-1 : ℤ) ^ #{b' : Fin m | s₁ (cross.symm b') = false ∧ b' < cross c}) • _ = _
    rw [hpar, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  · have hedge' : ¬ ∃ c' : Fin m, (s₁ ∘ cross.symm) c' = true ∧ (s₂ ∘ cross.symm) c' = false ∧
        ∀ j, j ≠ c' → (s₁ ∘ cross.symm) j = (s₂ ∘ cross.symm) j := by
      rintro ⟨c', h0, h1, hst'⟩
      refine hedge ⟨cross.symm c', h0, h1, fun k hk => ?_⟩
      have := hst' (cross k) (fun h => hk (by rw [← h, Equiv.symm_apply_apply]))
      simpa using this
    rw [khovanovMatrix_eq_zero_of_not_edge D' hD' K _ _ hedge',
      khovanovMatrix_eq_zero_of_not_edge D hD K _ _ hedge, mul_zero]

/-- A renumbering of the crossings preserves the number of `B`-smoothed crossings of a state. -/
private theorem card_filter_comp_symm_eq_false {n m : ℕ} (cross : Fin n ≃ Fin m)
    (s : Fin n → Bool) :
    #{j : Fin m | (s ∘ cross.symm) j = false} = #{i : Fin n | s i = false} :=
  Finset.card_equiv cross.symm fun j => by simp

/-- A renumbering preserves the quantum grading of a labelling. -/
private theorem labelingQuantumDegree_relabel {n m : ℕ} (D : OrientedPDCode n)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m) (s : Fin n → Bool)
    (l : D.toPDCode.ResolvedCircle s → Bool) :
    Khovanov.labelingQuantumDegree
        ((D.relabel half cross).toPDCode.ResolvedCircle (s ∘ cross.symm))
        (l ∘ (orientedRelabelResolvedCircleEquiv D half cross s).symm) =
      Khovanov.labelingQuantumDegree (D.toPDCode.ResolvedCircle s) l := by
  rw [Khovanov.labelingQuantumDegree_def, Khovanov.labelingQuantumDegree_def]
  exact (Fintype.sum_equiv (orientedRelabelResolvedCircleEquiv D half cross s) _ _
    fun C => by simp).symm

/-- **Lemma 1.1, independence of the numbering.** Let `D` be a planar diagram and let
`D.relabel half cross` be the diagram obtained by renumbering its half-edges by `half` and its
crossings by `cross`. Let `cut₁` and `cut₂` be marked points for the two diagrams which give the
same parity to corresponding circles of every resolution. Then the complexes of Lemma 1.1 of the
two diagrams are isomorphic as triply graded complexes over `K[β]`. -/
def annularDeformedComplexRelabelIso {n m : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hD' : (D.relabel half cross).toPDCode.IsPlanar)
    (cut₁ : AnnularCut D.toPDCode) (cut₂ : AnnularCut (D.relabel half cross).toPDCode)
    (hcut : ∀ (s : Fin n → Bool) (C : D.toPDCode.ResolvedCircle s),
      cut₂.circleEssential (s ∘ cross.symm)
        (orientedRelabelResolvedCircleEquiv D half cross s C) =
      cut₁.circleEssential s C) :
    GradedFreePolyComplex.Iso
      (annularDeformedComplex D hD K cut₁)
      (annularDeformedComplex (D.relabel half cross) hD' K cut₂) := by
  let D' := D.relabel half cross
  let rE (s : Fin n → Bool) :
      D.toPDCode.ResolvedCircle s ≃ D'.toPDCode.ResolvedCircle (s ∘ cross.symm) :=
    orientedRelabelResolvedCircleEquiv D half cross s
  let e : D.toPDCode.EnhancedState ≃ D'.toPDCode.EnhancedState :=
    relabelEnhancedStateEquiv D half cross
  have hpos : D'.positiveCrossingCount = D.positiveCrossingCount :=
    OrientedPDCode.positiveCrossingCount_relabel D half cross
  have hneg : D'.negativeCrossingCount = D.negativeCrossingCount :=
    OrientedPDCode.negativeCrossingCount_relabel D half cross
  -- The bijection `e` of enhanced states preserves the three gradings.
  have hhDeg : ∀ x : D.toPDCode.EnhancedState,
      (annularDeformedComplex D' hD' K cut₂).hDeg (e x) =
        (annularDeformedComplex D hD K cut₁).hDeg x := by
    rintro ⟨s, l⟩
    -- unfold `annularDeformedComplex.hDeg` and `e`
    change D'.stateCochainDegree (s ∘ cross.symm) = D.stateCochainDegree s
    simp only [OrientedPDCode.stateCochainDegree_def, hneg, card_filter_comp_symm_eq_false]
  have hqDeg : ∀ x : D.toPDCode.EnhancedState,
      (annularDeformedComplex D' hD' K cut₂).qDeg (e x) =
        (annularDeformedComplex D hD K cut₁).qDeg x := by
    rintro ⟨s, l⟩
    -- unfold `annularDeformedComplex.qDeg` and `e`
    change D'.enhancedQuantumDegree ⟨s ∘ cross.symm, l ∘ (rE s).symm⟩ =
      D.enhancedQuantumDegree ⟨s, l⟩
    simp only [OrientedPDCode.enhancedQuantumDegree_def, OrientedPDCode.stateQuantumShift_def,
      hpos, hneg, card_filter_comp_symm_eq_false]
    exact congrArg _ (labelingQuantumDegree_relabel D half cross s l)
  have haDeg : ∀ x : D.toPDCode.EnhancedState,
      (annularDeformedComplex D' hD' K cut₂).aDeg (e x) =
        (annularDeformedComplex D hD K cut₁).aDeg x := by
    rintro ⟨s, l⟩
    -- unfold `annularDeformedComplex.aDeg` and `e` to sums over circles
    change ∑ C, AnnularCut.circleWeightVal (cut₂.circleEssential (s ∘ cross.symm) C)
        ((l ∘ (rE s).symm) C) =
      ∑ C, AnnularCut.circleWeightVal (cut₁.circleEssential s C) (l C)
    exact (Fintype.sum_equiv (rE s) _ _ fun C => by simp [rE, hcut s C]).symm
  -- Multiplying each enhanced state by the sign `σ` intertwines the two differentials.
  let σ : D.toPDCode.EnhancedState → ℤ := fun x => (-1 : ℤ) ^ stateInvCount cross x.fst
  have hσ_sq : ∀ x, σ x * σ x = 1 := fun x => by
    dsimp only [σ]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  refine GradedFreePolyComplex.isoOfSignedBasisEquiv e σ hσ_sq hhDeg hqDeg haDeg ?_
  rintro ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  have hkh := khovanovMatrix_relabel_apply (K := K) D hD half cross hD' ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  -- unfold `GradedFreePolyComplex.isoOfSignedBasisEquiv` differential obligation
  change (annularDeformedComplex D' hD' K cut₂).d (e ⟨s₂, l₂⟩) (e ⟨s₁, l₁⟩) =
    ((σ ⟨s₂, l₂⟩ * σ ⟨s₁, l₁⟩ : ℤ) : K[X]) *
      (annularDeformedComplex D hD K cut₁).d ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  rw [annularDeformedComplex_d_apply, annularDeformedComplex_d_apply]
  have ha1 : cut₂.enhancedAnnularDegree (e ⟨s₁, l₁⟩) = cut₁.enhancedAnnularDegree ⟨s₁, l₁⟩ :=
    haDeg ⟨s₁, l₁⟩
  have ha2 : cut₂.enhancedAnnularDegree (e ⟨s₂, l₂⟩) = cut₁.enhancedAnnularDegree ⟨s₂, l₂⟩ :=
    haDeg ⟨s₂, l₂⟩
  rw [ha1, ha2, hkh]
  dsimp only [σ]
  split_ifs <;> simp [Polynomial.C_mul] <;> ring

end RelabelIso

end Papers.arxiv_1505_04484
