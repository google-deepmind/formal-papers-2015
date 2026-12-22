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

public import Papers.arxiv_1505_04484.BraidMoves
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# Reidemeister II: circles in the resolutions of `(i, ε) :: (i, -ε) :: v`

This file contains the planar combinatorics behind the invariance of the homology of `d_Kh^0`
under free cancellation, the Reidemeister II move for closed braids (part of Lemma 1.1). The
algebra, two Gaussian eliminations followed by an identification of complexes, is in
`BraidR2.lean`.

## The local picture

Let `w = r2Word i ε v = (i, ε) :: (i, -ε) :: v` be a braid word `v` with an inverse pair
prepended, and draw the closure of `w` with the braid running upwards, so that the two new
crossings `0` and `1` sit at the bottom on the strand positions `i` and `i + 1`. Each of them
has two smoothings:

* `V` (`smoothingChoice = true`): the two strands run straight through;
* `H` (`smoothingChoice = false`): a cap closing off the two incoming strands, below a cup
  from which the two outgoing strands leave.

Because the two crossings have opposite signs, the same cube coordinate gives `V` at one of them
and `H` at the other. Two of the four resolutions of the pair matter here.

```
        (H, H)                      (V, V)

        \     /                     |     |
         \___/     cup of 1         |     |
          ___                       |     |
         /   \     cap of 1         |     |
         \___/     cup of 0         |     |
          ___                       |     |
         /   \     cap of 0         |     |
```

* In `(H, H)` the cup of crossing `0` and the cap of crossing `1` close up to a small circle
  `T`, the bigon between the two crossings. It consists of the four half-edges `r2BigonSet`,
  it does not meet the seam of the annulus, so it is inessential
  (`r2Bigon_circleEssential_zero`), and it is distinct from the other circle through either
  crossing (`r2Bigon_circlesAt_two`). The edges of the cube into and out of an `(H, H)`
  resolution split off and merge `T`; these are the entries cancelled by Gaussian elimination.
* In `(V, V)` the two crossings disappear, and the resolution is isotopic to the resolution of
  `v` with the same state on the remaining crossings. The bijection of circles is
  `r2VVResolvedCircleEquiv`; it preserves essential circles
  (`r2VVResolvedCircleEquiv_circleEssential`) and commutes with the saddles at the crossings of
  `v` (`r2VVResolvedCircleEquiv_saddle`). This is why the complex that survives the two
  eliminations is the complex of the shorter word `v`.

## Main definitions and results

* `khovanovMatrix_eq_zero_of_fixed_circle_label_ne`: a saddle at a crossing `c` does not change
  the label of a circle away from `c`.
* `braid_smoothingTurn_crossing`: the smoothing arcs of a braid closure in terms of crossing
  slots.
* `r2Word`, `r2ExtendVV`, `r2BigonSet`: the word, the extension of a state of `v` by `(V, V)`,
  and the half-edges of the bigon.
* `r2Bigon_mem_iff`, `r2Bigon_mk_crossing_eq_iff`: the half-edges of the bigon circle `T`.
* `r2VVResolvedCircleEquiv`: the circles of a resolution of `v` are the circles of its `(V, V)`
  extension.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

/-! ### Saddles fix the labels of circles away from the crossing -/

section DisjointCircleLabel

variable {K : Type} [CommRing K]

/-- A merge at the crossing `c` does not change the label of a circle away from `c`: the matrix
entry of the merge map between the labelings `la` and `lb` vanishes when they differ on a
circle `⟦h⟧` that is neither of the two circles through `c`. -/
private theorem resolutionMergeMap_repr_eq_zero_of_label_ne {n : ℕ} (D : PDCode n)
    {sa sb : Fin n → Bool} {c : Fin n} (hsab : ∀ k, k ≠ c → sa k = sb k) (hcab : sa c ≠ sb c)
    (hsa : #(D.circlesAt sa c) = 2)
    (la : D.ResolvedCircle sa → Bool) (lb : D.ResolvedCircle sb → Bool) (h : Fin (4 * n))
    (ha0 : (⟦h⟧ : D.CrossingCircle sa) ≠ ⟦D.crossing c 0⟧)
    (ha2 : (⟦h⟧ : D.CrossingCircle sa) ≠ ⟦D.crossing c 2⟧)
    (hlab : la (.inl ⟦h⟧) ≠ lb (.inl ⟦h⟧)) :
    (Khovanov.circleBasis K (D.ResolvedCircle sb)).repr
      ((D.resolutionMergeMap hsab hcab hsa K).toLinearMap (Khovanov.circleBasis K _ la)) lb =
        0 := by
  classical
  let hsb := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hsab hcab hsa
  rw [AlgHom.toLinearMap_apply, PDCode.resolutionMergeMap_circleBasis]
  split_ifs with hboth
  · simp
  · rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
    intro heq
    -- The merged labeling is `v_-` on the image of `⟦h⟧` exactly when `la` is `v_-` on `⟦h⟧`,
    -- because no other circle is sent to the image of `⟦h⟧`.
    have hex : (∃ C, D.saddleResolvedCircleMap hsab hsb C = .inl ⟦h⟧ ∧ la C = true) ↔
        la (.inl ⟦h⟧) = true := by
      constructor
      · rintro ⟨C, hCs, hCl⟩
        have hCeq : D.saddleResolvedCircleMap hsab hsb C =
            D.saddleResolvedCircleMap hsab hsb (.inl ⟦h⟧) := by
          rw [hCs, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]
        rcases (D.saddleResolvedCircleMap_eq_iff hsab hsb C (.inl ⟦h⟧)).mp hCeq with
          rfl | ⟨_, hC0 | hC2⟩
        · exact hCl
        · exact (ha0 (Sum.inl.inj hC0)).elim
        · exact (ha2 (Sum.inl.inj hC2)).elim
      · intro htrue
        exact ⟨.inl ⟦h⟧, by rw [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk],
          htrue⟩
    have hval : decide (la (.inl ⟦h⟧) = true) = lb (.inl ⟦h⟧) :=
      (decide_eq_decide.mpr hex).symm.trans (congrFun heq (.inl ⟦h⟧))
    rw [Bool.decide_eq_true] at hval
    exact hlab hval

/-- A saddle fixes the labels of the circles it does not touch. If `s₁ → s₂` is an edge of the
cube at the crossing `c`, and the circle `⟦h⟧` passes through `c` in neither resolution, then
the `khovanovMatrix` entry between two labelings that differ on `⟦h⟧` is zero. -/
theorem khovanovMatrix_eq_zero_of_fixed_circle_label_ne {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool)
    (h : Fin (4 * n))
    (h1_0 : (⟦h⟧ : D.toPDCode.CrossingCircle s₁) ≠ ⟦D.toPDCode.crossing c 0⟧)
    (h1_2 : (⟦h⟧ : D.toPDCode.CrossingCircle s₁) ≠ ⟦D.toPDCode.crossing c 2⟧)
    (h2_0 : (⟦h⟧ : D.toPDCode.CrossingCircle s₂) ≠ ⟦D.toPDCode.crossing c 0⟧)
    (h2_2 : (⟦h⟧ : D.toPDCode.CrossingCircle s₂) ≠ ⟦D.toPDCode.crossing c 2⟧)
    (hne : l₁ (.inl ⟦h⟧) ≠ l₂ (.inl ⟦h⟧)) :
    khovanovMatrix D hD K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0 := by
  rw [khovanovMatrix_apply_edge D hD K l₁ l₂ hc0 hc1 hst]
  have hc : s₁ c ≠ s₂ c := by rw [hc0, hc1]; decide
  have hsaddle := hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc
  suffices hzero : (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
      (D.toPDCode.resolutionEdgeMap hst hc hsaddle K (Khovanov.circleBasis K _ l₁)) l₂ = 0 by
    rw [hzero, smul_zero]
  by_cases hs1 : #(D.toPDCode.circlesAt s₁ c) = 2
  · -- The saddle merges two circles of `s₁`.
    rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs1]
    exact resolutionMergeMap_repr_eq_zero_of_label_ne D.toPDCode hst hc hs1 l₁ l₂ h h1_0 h1_2 hne
  · -- The saddle splits a circle of `s₁`, so its transpose merges two circles of `s₂`.
    have hs2 : #(D.toPDCode.circlesAt s₂ c) = 2 := hsaddle.resolve_left hs1
    rw [resolutionEdgeMap_repr_circleBasis_dual,
      PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs2]
    exact resolutionMergeMap_repr_eq_zero_of_label_ne D.toPDCode (fun k hk => (hst k hk).symm)
      hc.symm hs2 (fun C => !l₂ C) (fun C => !l₁ C) h h2_0 h2_2
      fun hEq => hne (Bool.not_inj hEq).symm

end DisjointCircleLabel

/-! ### The word `(i, ε) :: (i, -ε) :: v` and its bigon -/

section FreeCancel

/-- The braid word `v` with an inverse pair `(i, ε) :: (i, -ε)` prepended at the bottom. -/
abbrev r2Word {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : BraidWord n :=
  (i, ε) :: (i, -ε) :: v

/-- Extend a state `s` of the cube of `v` to the state of the cube of `r2Word i ε v` that
smooths both new crossings vertically (`V`). Since the two crossings have opposite signs, this
is the coordinate `decide (ε = 1)` at crossing `0` and its negation at crossing `1`. -/
@[expose] def r2ExtendVV {n : ℕ} {i : Fin (n - 1)} {ε : ℤˣ} {v : BraidWord n}
    (s : Fin v.length → Bool) : Fin (r2Word i ε v).length → Bool :=
  Fin.cases (decide (ε = 1)) (Fin.cases (!decide (ε = 1)) s)

/-- The four half-edges of the bigon between the two new crossings of `r2Word i ε v`: the two
outgoing half-edges of crossing `0` and the two incoming half-edges of crossing `1`. In an
`(H, H)` resolution they form a circle. -/
@[expose] def r2BigonSet {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    Finset (Fin (4 * (r2Word i ε v).length)) :=
  {(r2Word i ε v).closure.crossing 0 1, (r2Word i ε v).closure.crossing 0 2,
   (r2Word i ε v).closure.crossing 1 0, (r2Word i ε v).closure.crossing 1 3}

/-- The arc of strand position `i` between the two new crossings. -/
private theorem r2_edgePair_zero_two {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2Word i ε v).closure.edgePair.val ((r2Word i ε v).closure.crossing 0 2) =
      (r2Word i ε v).closure.crossing 1 3 := by
  rw [BraidWord.crossing_closure, BraidWord.crossing_closure]
  exact BraidWord.edgePair_closure_cons_cons_two v i ε (-ε)

/-- The arc of strand position `i + 1` between the two new crossings. -/
private theorem r2_edgePair_zero_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2Word i ε v).closure.edgePair.val ((r2Word i ε v).closure.crossing 0 1) =
      (r2Word i ε v).closure.crossing 1 0 := by
  rw [BraidWord.crossing_closure, BraidWord.crossing_closure]
  exact BraidWord.edgePair_closure_cons_cons_one v i ε (-ε)

private theorem r2_edgePair_one_three {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2Word i ε v).closure.edgePair.val ((r2Word i ε v).closure.crossing 1 3) =
      (r2Word i ε v).closure.crossing 0 2 := by
  rw [← r2_edgePair_zero_two i ε v, PerfectMatching.apply_apply]

private theorem r2_edgePair_one_zero {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2Word i ε v).closure.edgePair.val ((r2Word i ε v).closure.crossing 1 0) =
      (r2Word i ε v).closure.crossing 0 1 := by
  rw [← r2_edgePair_zero_one i ε v, PerfectMatching.apply_apply]

/-- In every resolution of `r2Word i ε v`, the two arcs between the new crossings put each
incoming half-edge of crossing `1` on the circle of the outgoing half-edge of crossing `0` on
the same strand position. -/
private theorem r2_mk_crossing_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin (r2Word i ε v).length → Bool) :
    (⟦(r2Word i ε v).closure.crossing 1 3⟧ : (r2Word i ε v).closure.toPDCode.CrossingCircle s) =
        ⟦(r2Word i ε v).closure.crossing 0 2⟧ ∧
      (⟦(r2Word i ε v).closure.crossing 1 0⟧ :
          (r2Word i ε v).closure.toPDCode.CrossingCircle s) =
        ⟦(r2Word i ε v).closure.crossing 0 1⟧ := by
  refine ⟨?_, ?_⟩
  · rw [← r2_edgePair_zero_two i ε v]; exact PDCode.CrossingCircle.mk_edgePair _
  · rw [← r2_edgePair_zero_one i ε v]; exact PDCode.CrossingCircle.mk_edgePair _

/-- The smoothing arc at a half-edge of a braid closure, in terms of crossing slots: it stays at
the same crossing and moves to the slot paired with it by the chosen smoothing. -/
theorem braid_smoothingTurn_crossing {n : ℕ} (w : BraidWord n)
    (s : Fin w.length → Bool) (k : Fin w.length) (sl : Fin 4) :
    w.closure.toPDCode.smoothingTurn (w.closure.toPDCode.smoothingChoice s)
        (w.closure.crossing k sl) =
      w.closure.crossing k
        (PDCode.slotSmoothing (w.closure.toPDCode.smoothingChoice s k) sl) := by
  have hcr : w.closure.crossing k sl =
      w.closure.toPDCode.halfEdge (PDCode.crossingSlotEquiv w.length (k, sl)) := by
    simp [BraidWord.halfEdge_closure]
  rw [hcr]
  exact w.closure.toPDCode.smoothingTurn_crossing (w.closure.toPDCode.smoothingChoice s) k sl

/-- A set of half-edges closed under the arcs of the diagram and under the smoothing arcs of
the state `s` is a union of circles of the resolution `s`. -/
private theorem mem_iff_mem_of_crossingCircle_eq {n : ℕ} (D : PDCode n) {s : Fin n → Bool}
    (S : Finset (Fin (4 * n))) (hedge : ∀ z ∈ S, D.edgePair.val z ∈ S)
    (hturn : ∀ z ∈ S, D.smoothingTurn (D.smoothingChoice s) z ∈ S) {x y : Fin (4 * n)}
    (hxy : (⟦x⟧ : D.CrossingCircle s) = ⟦y⟧) : x ∈ S ↔ y ∈ S := by
  have hinv : ∀ a b, Relation.EqvGen (D.CircleStep s) a b → (a ∈ S ↔ b ∈ S) := by
    intro a b hrel
    induction hrel with
    | rel x y hstep =>
      rcases hstep with rfl | rfl
      · refine ⟨hedge x, fun hy => ?_⟩
        have hx := hedge _ hy
        rwa [PerfectMatching.apply_apply] at hx
      · refine ⟨hturn x, fun hy => ?_⟩
        have hx := hturn _ hy
        rwa [PDCode.smoothingTurn_apply_apply] at hx
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hinv x y (Quotient.exact hxy)

/-- In a resolution of `r2Word i ε v` that smooths both new crossings horizontally, the circle
through the half-edge `(0, 2)` is the bigon: it consists of exactly the four half-edges of
`r2BigonSet`. -/
theorem r2Bigon_mem_iff {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {s : Fin (r2Word i ε v).length → Bool}
    (h0 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 1 = false)
    (h : Fin (4 * (r2Word i ε v).length)) :
    (⟦h⟧ : (r2Word i ε v).closure.toPDCode.CrossingCircle s) =
        ⟦(r2Word i ε v).closure.crossing 0 2⟧ ↔
      h ∈ r2BigonSet i ε v := by
  let w := r2Word i ε v
  obtain ⟨hsf0, hsf1, hsf2, hsf3⟩ : PDCode.slotSmoothing false 0 = 3 ∧
      PDCode.slotSmoothing false 1 = 2 ∧ PDCode.slotSmoothing false 2 = 1 ∧
      PDCode.slotSmoothing false 3 = 0 := by
    rw [PDCode.slotSmoothing_false]; decide
  constructor
  · -- The four half-edges are closed under the arcs and under the two horizontal smoothings.
    intro heq
    refine (mem_iff_mem_of_crossingCircle_eq w.closure.toPDCode (r2BigonSet i ε v) ?_ ?_
      heq).mpr (by simp [r2BigonSet])
    · intro z hz
      simp only [r2BigonSet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · exact .inr (.inr (.inl (r2_edgePair_zero_one i ε v)))
      · exact .inr (.inr (.inr (r2_edgePair_zero_two i ε v)))
      · exact .inl (r2_edgePair_one_zero i ε v)
      · exact .inr (.inl (r2_edgePair_one_three i ε v))
    · intro z hz
      simp only [r2BigonSet, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl
      · rw [braid_smoothingTurn_crossing, h0, hsf1]; exact .inr (.inl rfl)
      · rw [braid_smoothingTurn_crossing, h0, hsf2]; exact .inl rfl
      · rw [braid_smoothingTurn_crossing, h1, hsf0]; exact .inr (.inr (.inr rfl))
      · rw [braid_smoothingTurn_crossing, h1, hsf3]; exact .inr (.inr (.inl rfl))
  · -- Walk around the bigon: `(1, 0) ~ (0, 1) ~ (0, 2) ~ (1, 3)`.
    intro hmem
    obtain ⟨h13, h10⟩ := r2_mk_crossing_one i ε v s
    obtain ⟨h02, _⟩ := crossingCircle_mk_of_smoothingChoice_false w.closure.toPDCode h0
    simp only [r2BigonSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact h02.symm
    · rfl
    · exact h10.trans h02.symm
    · exact h13

/-- The half-edges of the bigon circle, by crossing and slot: `(0, 1)`, `(0, 2)`, `(1, 0)` and
`(1, 3)`. -/
theorem r2Bigon_mk_crossing_eq_iff {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {s : Fin (r2Word i ε v).length → Bool}
    (h0 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 1 = false)
    (c : Fin (r2Word i ε v).length) (sl : Fin 4) :
    (⟦(r2Word i ε v).closure.crossing c sl⟧ :
          (r2Word i ε v).closure.toPDCode.CrossingCircle s) =
        ⟦(r2Word i ε v).closure.crossing 0 2⟧ ↔
      (c = 0 ∧ sl = 1) ∨ (c = 0 ∧ sl = 2) ∨ (c = 1 ∧ sl = 0) ∨ (c = 1 ∧ sl = 3) := by
  rw [r2Bigon_mem_iff i ε v h0 h1]
  simp only [r2BigonSet, Finset.mem_insert, Finset.mem_singleton, BraidWord.crossing_closure,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-- The bigon circle of an `(H, H)` resolution of `r2Word i ε v` is inessential: it does not
contain the closing arc of any strand position, because the last crossing on a strand through
crossing `0` is not crossing `0`, and the closing arc starts at an outgoing slot. -/
theorem r2Bigon_circleEssential_zero {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {s : Fin (r2Word i ε v).length → Bool}
    (h0 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 1 = false) :
    (braidAnnularCut (r2Word i ε v)).circleEssential s
        (.inl ⟦(r2Word i ε v).closure.crossing 0 2⟧) = 0 := by
  let w := r2Word i ε v
  rw [braidAnnularCut_circleEssential_inl w]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : w.crossingsAt p ≠ []
  · rw [dite_eq_left hp]
    refine ite_eq_right fun heq => ?_
    rw [BraidWord.closingHalfEdge_def] at heq
    have hout := w.outgoingSlot_eq_one_or_two ((w.crossingsAt p).getLast hp) p
    have hnot0 : (w.crossingsAt p).getLast hp ≠ 0 := by
      intro hlast
      have hmem0 : (0 : Fin w.length) ∈ w.crossingsAt p := hlast ▸ List.getLast_mem hp
      rw [BraidWord.mem_crossingsAt] at hmem0
      have hmem1 : (1 : Fin w.length) ∈ w.crossingsAt p := by
        rw [BraidWord.mem_crossingsAt]; simpa [w] using hmem0
      have hle : (1 : Fin w.length) ≤ (w.crossingsAt p).getLast hp :=
        (w.sortedLT_crossingsAt p).sortedLE.pairwise.rel_getLast hmem1
      exact Fin.zero_ne_one (le_antisymm (Fin.zero_le _) (hle.trans_eq hlast))
    rcases (r2Bigon_mk_crossing_eq_iff i ε v h0 h1 _ _).mp heq with
      ⟨hlast, _⟩ | ⟨hlast, _⟩ | ⟨_, hsl⟩ | ⟨_, hsl⟩
    · exact hnot0 hlast
    · exact hnot0 hlast
    · rcases hout with h | h <;> rw [h] at hsl <;> exact absurd hsl (by decide)
    · rcases hout with h | h <;> rw [h] at hsl <;> exact absurd hsl (by decide)
  · exact dite_eq_right (fun h => absurd h hp)

/-- In an `(H, H)` resolution of `r2Word i ε v`, each of the two new crossings touches two
distinct circles: the bigon and one other. So every edge of the cube out of such a resolution
at one of these crossings is a merge, and every edge into it is a split. -/
theorem r2Bigon_circlesAt_two {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {s : Fin (r2Word i ε v).length → Bool}
    (h0 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 0 = false)
    (h1 : (r2Word i ε v).closure.toPDCode.smoothingChoice s 1 = false) :
    #((r2Word i ε v).closure.toPDCode.circlesAt s 0) = 2 ∧
    #((r2Word i ε v).closure.toPDCode.circlesAt s 1) = 2 := by
  let w := r2Word i ε v
  have h01 : (0 : Fin w.length) ≠ 1 := Fin.zero_ne_one
  have hbigon := r2Bigon_mk_crossing_eq_iff i ε v h0 h1
  constructor
  · -- At crossing `0`, the slot `2` is on the bigon and the slot `0` is not.
    rw [w.closure.toPDCode.circlesAt_eq_pair]
    refine Finset.card_pair fun heq => ?_
    rcases (hbigon 0 0).mp heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact h01 h
    · exact h01 h
  · -- At crossing `1`, the slot `0` is on the bigon and the slot `2` is not.
    rw [w.closure.toPDCode.circlesAt_eq_pair]
    refine Finset.card_pair fun heq => ?_
    have h10 := (hbigon 1 0).mpr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    rcases (hbigon 1 2).mp (heq.symm.trans h10) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact h01 h.symm
    · exact h01 h.symm
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-! ### The `(V, V)` resolution

In the resolution of `r2Word i ε v` given by `r2ExtendVV s`, the strands `i` and `i + 1` run
straight through the two new crossings, so its circles are those of the resolution `s` of `v`.
The bijection is built in both directions on half-edges. Forwards, a half-edge of `v` is
shifted past the two new crossings (`r2VV_shiftHE`). Backwards, a half-edge at a crossing of `v`
is kept, and a half-edge of a new crossing is sent to the circle of `v` through its strand
position (`r2VV_bwdHE`). -/

/-- The state `r2ExtendVV s` smooths both new crossings vertically, and smooths each crossing of
`v` as `s` does. -/
private theorem r2VV_smoothingChoice {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    let w := r2Word i ε v
    let s_w : Fin w.length → Bool := r2ExtendVV (i := i) (ε := ε) s_v
    w.closure.toPDCode.smoothingChoice s_w 0 = true ∧
    w.closure.toPDCode.smoothingChoice s_w 1 = true ∧
    ∀ j : Fin v.length,
      w.closure.toPDCode.smoothingChoice s_w j.succ.succ =
        v.closure.toPDCode.smoothingChoice s_v j := by
  intro w s_w
  have hε_cases : ε = 1 ∨ ε = -1 := Int.units_eq_one_or ε
  have hov0 : w.closure.overPair 0 = decide (ε = 1) := by
    rw [BraidWord.overPair_closure]; rfl
  have hov1 : w.closure.overPair 1 = !decide (ε = 1) := by
    rw [BraidWord.overPair_closure]
    have h1 : w[(1 : Fin w.length).val].snd = -ε := rfl
    rw [h1]
    rcases hε_cases with rfl | rfl <;> decide
  have hov_succ : ∀ j : Fin v.length, w.closure.overPair j.succ.succ = v.closure.overPair j := by
    intro j; rw [BraidWord.overPair_closure, BraidWord.overPair_closure]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rcases hε_cases with rfl | rfl
    · have hs0 : s_w 0 = true := rfl
      rw [PDCode.smoothingChoice_of_true _ hs0, hov0]; decide
    · have hs0 : s_w 0 = false := rfl
      rw [PDCode.smoothingChoice_of_false _ hs0, hov0]; decide
  · rcases hε_cases with rfl | rfl
    · have hs1 : s_w 1 = false := rfl
      rw [PDCode.smoothingChoice_of_false _ hs1, hov1]; decide
    · have hs1 : s_w 1 = true := rfl
      rw [PDCode.smoothingChoice_of_true _ hs1, hov1]; decide
  · intro j
    have hs : s_w j.succ.succ = s_v j := rfl
    cases h : s_v j
    · rw [PDCode.smoothingChoice_of_false _ (hs.trans h), PDCode.smoothingChoice_of_false _ h,
        hov_succ]
    · rw [PDCode.smoothingChoice_of_true _ (hs.trans h), PDCode.smoothingChoice_of_true _ h,
        hov_succ]

/-- The strand position through a slot of a crossing `σ_i^{±1}` of a braid: the slots `2` and
`3` are on the position `i`, the slots `0` and `1` on the position `i + 1`. -/
private def strandOfSlot {n : ℕ} (i : Fin (n - 1)) (sl : Fin 4) : Fin n :=
  if sl = 2 ∨ sl = 3 then BraidGroup.strand i else BraidGroup.strandSucc i

private theorem strandOfSlot_incomingSlot {n : ℕ} (w : BraidWord n) {k : Fin w.length}
    {p : Fin n} (hk : k ∈ w.crossingsAt p) :
    strandOfSlot w[k.val].fst (w.incomingSlot k p) = p := by
  rw [BraidWord.mem_crossingsAt] at hk
  rcases hk with rfl | rfl
  · rw [w.incomingSlot_strand k]; simp [strandOfSlot]
  · rw [w.incomingSlot_strandSucc k]; simp [strandOfSlot]

private theorem strandOfSlot_outgoingSlot {n : ℕ} (w : BraidWord n) {k : Fin w.length}
    {p : Fin n} (hk : k ∈ w.crossingsAt p) :
    strandOfSlot w[k.val].fst (w.outgoingSlot k p) = p := by
  rw [BraidWord.mem_crossingsAt] at hk
  rcases hk with rfl | rfl
  · rw [w.outgoingSlot_strand k]; simp [strandOfSlot]
  · rw [w.outgoingSlot_strandSucc k]; simp [strandOfSlot]

/-- The slots at which the strand positions `i` and `i + 1` enter and leave the two new
crossings of `r2Word i ε v` lie on those positions. -/
private theorem r2_strandOfSlot {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) {p : Fin n}
    (hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i) :
    let w := r2Word i ε v
    strandOfSlot i (w.incomingSlot 0 p) = p ∧ strandOfSlot i (w.outgoingSlot 0 p) = p ∧
      strandOfSlot i (w.incomingSlot 1 p) = p ∧ strandOfSlot i (w.outgoingSlot 1 p) = p := by
  intro w
  have h0 : (0 : Fin w.length) ∈ w.crossingsAt p := by rw [BraidWord.mem_crossingsAt]; exact hp
  have h1 : (1 : Fin w.length) ∈ w.crossingsAt p := by rw [BraidWord.mem_crossingsAt]; exact hp
  exact ⟨strandOfSlot_incomingSlot w h0, strandOfSlot_outgoingSlot w h0,
    strandOfSlot_incomingSlot w h1, strandOfSlot_outgoingSlot w h1⟩

/-- In the `(V, V)` resolution, every half-edge of the two new crossings lies on the circle of
the half-edge at which its strand position enters crossing `0`: the strand runs straight
through both crossings. -/
private theorem r2VV_mk_crossing_eq {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (sl : Fin 4) :
    let w := r2Word i ε v
    let s_w : Fin w.length → Bool := r2ExtendVV (i := i) (ε := ε) s_v
    (⟦w.closure.crossing 0 sl⟧ : w.closure.toPDCode.CrossingCircle s_w) =
        ⟦w.closure.crossing 0 (w.incomingSlot 0 (strandOfSlot i sl))⟧ ∧
      (⟦w.closure.crossing 1 sl⟧ : w.closure.toPDCode.CrossingCircle s_w) =
        ⟦w.closure.crossing 0 (w.incomingSlot 0 (strandOfSlot i sl))⟧ := by
  intro w s_w
  obtain ⟨hsm0, hsm1, _⟩ := r2VV_smoothingChoice i ε v s_v
  -- The vertical smoothings join the slots `2 ~ 3` and `1 ~ 0` at each of the two crossings,
  -- and the arcs between the crossings join `(1, 3) ~ (0, 2)` and `(1, 0) ~ (0, 1)`.
  obtain ⟨h02, h01⟩ := crossingCircle_mk_of_smoothingChoice_true w.closure.toPDCode hsm0
  obtain ⟨h12, h11⟩ := crossingCircle_mk_of_smoothingChoice_true w.closure.toPDCode hsm1
  obtain ⟨h13, h10⟩ := r2_mk_crossing_one i ε v s_w
  have hin3 : w.incomingSlot 0 (BraidGroup.strand i) = 3 := w.incomingSlot_strand 0
  have hin0 : w.incomingSlot 0 (BraidGroup.strandSucc i) = 0 := w.incomingSlot_strandSucc 0
  have hpos : strandOfSlot i 0 = BraidGroup.strandSucc i ∧
      strandOfSlot i 1 = BraidGroup.strandSucc i ∧ strandOfSlot i 2 = BraidGroup.strand i ∧
      strandOfSlot i 3 = BraidGroup.strand i := by
    simp [strandOfSlot]
  obtain ⟨hpos0, hpos1, hpos2, hpos3⟩ := hpos
  have hsl : sl = 0 ∨ sl = 1 ∨ sl = 2 ∨ sl = 3 := by revert sl; decide
  rcases hsl with rfl | rfl | rfl | rfl
  · rw [hpos0, hin0]; exact ⟨rfl, h10.trans h01⟩
  · rw [hpos1, hin0]; exact ⟨h01, h11.trans (h10.trans h01)⟩
  · rw [hpos2, hin3]; exact ⟨h02, h12.trans (h13.trans h02)⟩
  · rw [hpos3, hin3]; exact ⟨rfl, h13.trans h02⟩

/-- In the `(V, V)` resolution, if the strand position `p` is `i` or `i + 1` and meets a
crossing of `v`, then the half-edge at which `p` enters crossing `0` lies on the circle of the
half-edge at which `p` enters its first crossing of `v`. -/
private theorem r2VV_connect_head {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) {p : Fin n}
    (hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i)
    (hv : v.crossingsAt p ≠ []) :
    let w := r2Word i ε v
    let s_w : Fin w.length → Bool := r2ExtendVV (i := i) (ε := ε) s_v
    (⟦w.closure.crossing 0 (w.incomingSlot 0 p)⟧ : w.closure.toPDCode.CrossingCircle s_w) =
      ⟦w.closure.crossing ((v.crossingsAt p).head hv).succ.succ
        (v.incomingSlot ((v.crossingsAt p).head hv) p)⟧ := by
  intro w s_w
  -- The arc leaving crossing `1` along `p` ends at the first crossing of `v` on `p`.
  have harc : w.closure.edgePair.val (w.closure.crossing 1 (w.outgoingSlot 1 p)) =
      w.closure.crossing ((v.crossingsAt p).head hv).succ.succ
        (v.incomingSlot ((v.crossingsAt p).head hv) p) := by
    have hmem1 : (1 : Fin w.length) ∈ w.crossingsAt p := by
      rw [BraidWord.mem_crossingsAt]; exact hp
    rw [w.edgePair_closure_outgoingSlot hmem1,
      BraidWord.nextCrossing_cons_cons_one_of_ne_nil v i ε (-ε) hp hv]
    congr 1
    exact BraidWord.incomingSlot_congr (by rfl) p
  obtain ⟨_, _, _, hpos⟩ := r2_strandOfSlot i ε v hp
  have hthrough := (r2VV_mk_crossing_eq i ε v s_v (w.outgoingSlot 1 p)).right
  rw [hpos] at hthrough
  rw [← harc]
  exact hthrough.symm.trans (PDCode.CrossingCircle.mk_edgePair _).symm

/-- To check that a function on the half-edges of a braid closure is constant along the arcs of
the diagram, it is enough to check the arcs leaving each crossing upwards: every arc joins an
outgoing half-edge to an incoming one. -/
private theorem eq_edgePair_of_outgoing {n : ℕ} (w : BraidWord n) {α : Type*}
    (f : Fin (4 * w.length) → α)
    (hout : ∀ (p : Fin n) (k : Fin w.length), k ∈ w.crossingsAt p →
      f (w.closure.crossing k (w.outgoingSlot k p)) =
        f (w.closure.edgePair.val (w.closure.crossing k (w.outgoingSlot k p))))
    (x : Fin (4 * w.length)) : f x = f (w.closure.edgePair.val x) := by
  have hslot : ∀ (k : Fin w.length) (sl : Fin 4), sl = 1 ∨ sl = 2 →
      f (w.closure.crossing k sl) = f (w.closure.edgePair.val (w.closure.crossing k sl)) := by
    intro k sl hsl
    rcases hsl with rfl | rfl
    · have h := hout _ k (w.mem_crossingsAt_strandSucc k)
      rwa [w.outgoingSlot_strandSucc k] at h
    · have h := hout _ k (w.mem_crossingsAt_strand k)
      rwa [w.outgoingSlot_strand k] at h
  obtain ⟨⟨k, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv w.length).surjective x
  have hx : PDCode.crossingSlotEquiv w.length (k, sl) = w.closure.crossing k sl :=
    (w.crossing_closure k sl).symm
  by_cases hsl : sl = 1 ∨ sl = 2
  · rw [hx]; exact hslot k sl hsl
  · -- An incoming half-edge is the far end of the arc leaving its partner `y'`.
    let y' := w.closure.edgePair.val (PDCode.crossingSlotEquiv w.length (k, sl))
    obtain ⟨⟨k', sl'⟩, hy'⟩ := (PDCode.crossingSlotEquiv w.length).surjective y'
    have hori : w.closure.orientation y' = true := by
      have h1 := w.closure.orientation_edgePair (PDCode.crossingSlotEquiv w.length (k, sl))
      have h2 : w.closure.orientation (PDCode.crossingSlotEquiv w.length (k, sl)) = false := by
        rw [BraidWord.orientation_closure]; exact decide_eq_false hsl
      rw [h2] at h1; exact h1
    rw [← hy', BraidWord.orientation_closure] at hori
    have hsl' : sl' = 1 ∨ sl' = 2 := of_decide_eq_true hori
    have hback : w.closure.edgePair.val (w.closure.crossing k' sl') =
        PDCode.crossingSlotEquiv w.length (k, sl) := by
      rw [w.crossing_closure, hy', PerfectMatching.apply_apply]
    have heq := hslot k' sl' hsl'
    rw [hback, w.crossing_closure, hy'] at heq
    exact heq.symm

/-- Shift a half-edge of the closure of `v` past the two new crossings of `r2Word i ε v`. -/
private def r2VV_shiftHE {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (h : Fin (4 * v.length)) : Fin (4 * (r2Word i ε v).length) :=
  let pr := (PDCode.crossingSlotEquiv v.length).symm h
  (r2Word i ε v).closure.crossing pr.fst.succ.succ pr.snd

private theorem r2VV_shiftHE_crossing {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (j : Fin v.length) (sl : Fin 4) :
    r2VV_shiftHE i ε v (v.closure.crossing j sl) =
      (r2Word i ε v).closure.crossing j.succ.succ sl := by
  simp [r2VV_shiftHE]

/-- The shifts of the two ends of an arc of `v` leaving a crossing upwards lie on the same
circle of the `(V, V)` resolution. The arc of `r2Word i ε v` leaving the shifted crossing ends
either at the shift of the other end, or, if the arc of `v` closes up around the braid on the
position `i` or `i + 1`, at crossing `0`, from where the strand runs straight through the two
new crossings to the shift of the other end. -/
private theorem r2VV_shiftHE_outgoing {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) {j : Fin v.length} {p : Fin n} (hj : j ∈ v.crossingsAt p) :
    let w := r2Word i ε v
    let s_w : Fin w.length → Bool := r2ExtendVV (i := i) (ε := ε) s_v
    (⟦w.closure.crossing j.succ.succ (v.outgoingSlot j p)⟧ :
        w.closure.toPDCode.CrossingCircle s_w) =
      ⟦w.closure.crossing (v.nextCrossing p j).succ.succ
        (v.incomingSlot (v.nextCrossing p j) p)⟧ := by
  intro w s_w
  have he := BraidWord.edgePair_closure_cons_cons_of_mem v (i := i) (ε := ε) (η := -ε) hj
  dsimp only at he
  have hstep : (⟦w.closure.crossing j.succ.succ (v.outgoingSlot j p)⟧ :
      w.closure.toPDCode.CrossingCircle s_w) =
      ⟦w.closure.edgePair.val (w.closure.crossing j.succ.succ (v.outgoingSlot j p))⟧ :=
    (PDCode.CrossingCircle.mk_edgePair _).symm
  rw [hstep, he]
  split_ifs with hcond
  · rw [hcond.right]
    exact r2VV_connect_head i ε v s_v hcond.left (List.ne_nil_of_mem hj)
  · rfl

/-- Shifting half-edges sends each step along a circle of the resolution `s_v` of `v` to two
half-edges on the same circle of the `(V, V)` resolution of `r2Word i ε v`. -/
private theorem r2VV_shiftHE_step {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (x y : Fin (4 * v.length))
    (hstep : v.closure.toPDCode.CircleStep s_v x y) :
    (⟦r2VV_shiftHE i ε v x⟧ : (r2Word i ε v).closure.toPDCode.CrossingCircle
        (r2ExtendVV (i := i) (ε := ε) s_v)) = ⟦r2VV_shiftHE i ε v y⟧ := by
  let w := r2Word i ε v
  let s_w : Fin w.length → Bool := r2ExtendVV (i := i) (ε := ε) s_v
  rcases hstep with rfl | rfl
  · have hout : ∀ (p : Fin n) (j : Fin v.length), j ∈ v.crossingsAt p →
        (⟦r2VV_shiftHE i ε v (v.closure.crossing j (v.outgoingSlot j p))⟧ :
            w.closure.toPDCode.CrossingCircle s_w) =
          ⟦r2VV_shiftHE i ε v
            (v.closure.edgePair.val (v.closure.crossing j (v.outgoingSlot j p)))⟧ := by
      intro p j hj
      rw [v.edgePair_closure_outgoingSlot hj, r2VV_shiftHE_crossing, r2VV_shiftHE_crossing]
      exact r2VV_shiftHE_outgoing i ε v s_v hj
    exact eq_edgePair_of_outgoing v
      (fun h => (⟦r2VV_shiftHE i ε v h⟧ : w.closure.toPDCode.CrossingCircle s_w)) hout x
  · obtain ⟨_, _, hsm_succ⟩ := r2VV_smoothingChoice i ε v s_v
    obtain ⟨⟨j, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv v.length).surjective x
    have hx : PDCode.crossingSlotEquiv v.length (j, sl) = v.closure.crossing j sl :=
      (v.crossing_closure j sl).symm
    rw [hx, r2VV_shiftHE_crossing, braid_smoothingTurn_crossing, r2VV_shiftHE_crossing,
      ← hsm_succ j, ← braid_smoothingTurn_crossing]
    exact (PDCode.CrossingCircle.mk_smoothingTurn _).symm

/-- The forward map on circles through crossings of `v`, induced by `r2VV_shiftHE`. -/
private def r2VV_fwdInl {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    v.closure.toPDCode.CrossingCircle s_v →
      (r2Word i ε v).closure.toPDCode.CrossingCircle (r2ExtendVV (i := i) (ε := ε) s_v) :=
  Quotient.lift (fun h => ⟦r2VV_shiftHE i ε v h⟧) fun _ _ hrel => by
    induction hrel with
    | rel x y hxy => exact r2VV_shiftHE_step i ε v s_v x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The forward map on circles. A circle through a crossing of `v` is shifted. A crossingless
strand circle of `v` on the position `i` or `i + 1` becomes the circle through the two new
crossings on that position; any other crossingless circle stays crossingless. -/
private def r2VV_fwd {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    v.closure.toPDCode.ResolvedCircle s_v →
      (r2Word i ε v).closure.toPDCode.ResolvedCircle (r2ExtendVV (i := i) (ε := ε) s_v)
  | .inl K => .inl (r2VV_fwdInl i ε v s_v K)
  | .inr c =>
    let w := r2Word i ε v
    let p := v.crossinglessPosition c
    if hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i then
      .inl ⟦w.closure.crossing 0 (w.incomingSlot 0 p)⟧
    else
      .inr (w.crossinglessIndex (p := p) (by
        push Not at hp
        rw [BraidWord.crossingsAt_cons_eq_nil_iff, BraidWord.crossingsAt_cons_eq_nil_iff]
        exact ⟨⟨v.crossingsAt_crossinglessPosition c, hp.left, hp.right⟩, hp.left, hp.right⟩))

/-- The circle of the resolution `s_v` of `v` through the strand position `p` at the bottom of
the braid: the circle of the first crossing of `v` on `p`, or the crossingless circle on `p`. -/
private def r2VV_bwdStrand {n : ℕ} (v : BraidWord n) (s_v : Fin v.length → Bool) (p : Fin n) :
    v.closure.toPDCode.ResolvedCircle s_v :=
  if hv : v.crossingsAt p ≠ [] then
    .inl ⟦v.closure.crossing ((v.crossingsAt p).head hv)
      (v.incomingSlot ((v.crossingsAt p).head hv) p)⟧
  else
    .inr (v.crossinglessIndex (not_not.mp hv))

/-- The backward map on half-edges of `r2Word i ε v`. A half-edge of one of the two new
crossings goes to the circle of `v` through its strand position; a half-edge of a crossing of
`v` goes to its circle in `v`. -/
private def r2VV_bwdHE {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (h : Fin (4 * (r2Word i ε v).length)) :
    v.closure.toPDCode.ResolvedCircle s_v :=
  let pr := (PDCode.crossingSlotEquiv (r2Word i ε v).length).symm h
  Fin.cases
    (r2VV_bwdStrand v s_v (strandOfSlot i pr.snd))
    (Fin.cases
      (r2VV_bwdStrand v s_v (strandOfSlot i pr.snd))
      (fun j => .inl ⟦v.closure.crossing j pr.snd⟧))
    pr.fst

private theorem r2VV_bwdHE_zero {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (sl : Fin 4) :
    r2VV_bwdHE i ε v s_v ((r2Word i ε v).closure.crossing 0 sl) =
      r2VV_bwdStrand v s_v (strandOfSlot i sl) := by
  simp [r2VV_bwdHE]

private theorem r2VV_bwdHE_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (sl : Fin 4) :
    r2VV_bwdHE i ε v s_v ((r2Word i ε v).closure.crossing 1 sl) =
      r2VV_bwdStrand v s_v (strandOfSlot i sl) := by
  let w := r2Word i ε v
  have h1_succ : (1 : Fin w.length) = Fin.succ 0 := Fin.succ_zero_eq_one.symm
  rw [h1_succ]
  dsimp only [r2VV_bwdHE]
  rw [w.crossing_closure, Equiv.symm_apply_apply]
  rfl

private theorem r2VV_bwdHE_succ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (j : Fin v.length) (sl : Fin 4) :
    r2VV_bwdHE i ε v s_v ((r2Word i ε v).closure.crossing j.succ.succ sl) =
      .inl ⟦v.closure.crossing j sl⟧ := by
  simp [r2VV_bwdHE]

/-- `r2VV_bwdHE` takes the same value at the two ends of an arc of `r2Word i ε v` leaving a
crossing upwards. There are three kinds of arc: from crossing `0` to crossing `1`; from crossing
`1` to the first crossing of `v` on the same position, or around the braid back to crossing `0`;
and from a crossing of `v` to the next one, or around the braid to crossing `0`. -/
private theorem r2VV_bwdHE_edge_out {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (p : Fin n) (k : Fin (r2Word i ε v).length)
    (hk : k ∈ (r2Word i ε v).crossingsAt p) :
    r2VV_bwdHE i ε v s_v
        ((r2Word i ε v).closure.crossing k ((r2Word i ε v).outgoingSlot k p)) =
      r2VV_bwdHE i ε v s_v ((r2Word i ε v).closure.edgePair.val
        ((r2Word i ε v).closure.crossing k ((r2Word i ε v).outgoingSlot k p))) := by
  let w := r2Word i ε v
  have h1_succ : (1 : Fin w.length) = Fin.succ 0 := Fin.succ_zero_eq_one.symm
  revert hk
  refine Fin.cases ?_ (Fin.cases ?_ ?_) k
  · intro hk
    have hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i := by
      rw [BraidWord.mem_crossingsAt] at hk; exact hk
    obtain ⟨_, hout0, hin1, _⟩ := r2_strandOfSlot i ε v hp
    rw [w.edgePair_closure_outgoingSlot hk,
      BraidWord.nextCrossing_cons_cons_zero v i ε (-ε) hp, r2VV_bwdHE_zero, r2VV_bwdHE_one,
      hout0, hin1]
  · rw [← h1_succ]
    intro hk
    have hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i := by
      rw [BraidWord.mem_crossingsAt] at hk; exact hk
    obtain ⟨hin0, _, _, hout1⟩ := r2_strandOfSlot i ε v hp
    rw [w.edgePair_closure_outgoingSlot hk, r2VV_bwdHE_one, hout1]
    by_cases hv : v.crossingsAt p = []
    · rw [BraidWord.nextCrossing_cons_cons_one_of_nil v i ε (-ε) hp hv, r2VV_bwdHE_zero, hin0]
    · rw [BraidWord.nextCrossing_cons_cons_one_of_ne_nil v i ε (-ε) hp hv]
      have hin : w.incomingSlot ((v.crossingsAt p).head hv).succ.succ p =
          v.incomingSlot ((v.crossingsAt p).head hv) p :=
        BraidWord.incomingSlot_congr (w := v) (w' := w) rfl _
      rw [hin, r2VV_bwdHE_succ]
      simp [r2VV_bwdStrand, hv]
  · intro j hk
    have hj : j ∈ v.crossingsAt p := by
      rw [BraidWord.mem_crossingsAt] at hk ⊢; exact hk
    have hout : w.outgoingSlot j.succ.succ p = v.outgoingSlot j p :=
      BraidWord.outgoingSlot_congr (w := v) (w' := w) rfl p
    have he := BraidWord.edgePair_closure_cons_cons_of_mem v (i := i) (ε := ε) (η := -ε) hj
    dsimp only at he
    rw [hout, r2VV_bwdHE_succ, he]
    split_ifs with hcond
    · obtain ⟨hin0, _, _, _⟩ := r2_strandOfSlot i ε v hcond.left
      rw [r2VV_bwdHE_zero, hin0]
      dsimp only [r2VV_bwdStrand]
      rw [dite_eq_left (List.ne_nil_of_mem hj)]
      congr 1
      have hve := v.edgePair_closure_outgoingSlot hj
      rw [hcond.right] at hve; rw [← hve]
      exact (PDCode.CrossingCircle.mk_edgePair _).symm
    · rw [r2VV_bwdHE_succ]
      congr 1
      rw [← v.edgePair_closure_outgoingSlot hj]
      exact (PDCode.CrossingCircle.mk_edgePair _).symm

/-- `r2VV_bwdHE` takes the same value on two half-edges joined by a step along a circle of the
`(V, V)` resolution. -/
private theorem r2VV_bwdHE_step {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (x y : Fin (4 * (r2Word i ε v).length))
    (hstep : (r2Word i ε v).closure.toPDCode.CircleStep (r2ExtendVV (i := i) (ε := ε) s_v) x y) :
    r2VV_bwdHE i ε v s_v x = r2VV_bwdHE i ε v s_v y := by
  let w := r2Word i ε v
  rcases hstep with rfl | rfl
  · exact eq_edgePair_of_outgoing w (r2VV_bwdHE i ε v s_v) (r2VV_bwdHE_edge_out i ε v s_v) x
  · obtain ⟨hsm0, hsm1, hsm_succ⟩ := r2VV_smoothingChoice i ε v s_v
    have h1_succ : (1 : Fin w.length) = Fin.succ 0 := Fin.succ_zero_eq_one.symm
    obtain ⟨⟨k, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv w.length).surjective x
    have hx : PDCode.crossingSlotEquiv w.length (k, sl) = w.closure.crossing k sl :=
      (w.crossing_closure k sl).symm
    rw [hx, braid_smoothingTurn_crossing]
    -- A vertical smoothing joins two slots on the same strand position.
    have hpres : ∀ sl' : Fin 4,
        strandOfSlot i (PDCode.slotSmoothing true sl') = strandOfSlot i sl' := by
      intro sl'
      have hiff : (PDCode.slotSmoothing true sl' = 2 ∨ PDCode.slotSmoothing true sl' = 3) ↔
          (sl' = 2 ∨ sl' = 3) := by
        rw [PDCode.slotSmoothing_true]; fin_cases sl' <;> decide
      exact if_congr hiff rfl rfl
    refine Fin.cases ?_ (Fin.cases ?_ ?_) k
    · rw [hsm0, r2VV_bwdHE_zero, r2VV_bwdHE_zero, hpres]
    · rw [← h1_succ, hsm1, r2VV_bwdHE_one, r2VV_bwdHE_one, hpres]
    · intro j
      rw [hsm_succ j, r2VV_bwdHE_succ, r2VV_bwdHE_succ]
      congr 1
      rw [← braid_smoothingTurn_crossing]
      exact (PDCode.CrossingCircle.mk_smoothingTurn _).symm

/-- The backward map on circles through crossings of `r2Word i ε v`, induced by `r2VV_bwdHE`. -/
private def r2VV_bwdInl {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    (r2Word i ε v).closure.toPDCode.CrossingCircle (r2ExtendVV (i := i) (ε := ε) s_v) →
      v.closure.toPDCode.ResolvedCircle s_v :=
  Quotient.lift (r2VV_bwdHE i ε v s_v) fun _ _ hrel => by
    induction hrel with
    | rel x y hxy => exact r2VV_bwdHE_step i ε v s_v x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The backward map on circles. A crossingless circle of `r2Word i ε v` is a crossingless
circle of `v` on the same strand position. -/
private def r2VV_bwd {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    (r2Word i ε v).closure.toPDCode.ResolvedCircle (r2ExtendVV (i := i) (ε := ε) s_v) →
      v.closure.toPDCode.ResolvedCircle s_v
  | .inl K => r2VV_bwdInl i ε v s_v K
  | .inr c =>
    let w := r2Word i ε v
    let p := w.crossinglessPosition c
    have hnil : v.crossingsAt p = [] := by
      have hw_nil := w.crossingsAt_crossinglessPosition c
      rw [BraidWord.crossingsAt_cons_eq_nil_iff,
        BraidWord.crossingsAt_cons_eq_nil_iff] at hw_nil
      exact hw_nil.left.left
    .inr (v.crossinglessIndex hnil)

private theorem r2VV_left_inv {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) (C : v.closure.toPDCode.ResolvedCircle s_v) :
    r2VV_bwd i ε v s_v (r2VV_fwd i ε v s_v C) = C := by
  let w := r2Word i ε v
  cases C with
  | inl K =>
    refine Quotient.inductionOn K fun h => ?_
    obtain ⟨⟨j, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv v.length).surjective h
    -- reduce `r2VV_bwd (r2VV_fwd (.inl ⟦h⟧))` on quotient representatives
    change r2VV_bwdInl i ε v s_v ⟦r2VV_shiftHE i ε v (PDCode.crossingSlotEquiv v.length (j, sl))⟧ =
      .inl ⟦PDCode.crossingSlotEquiv v.length (j, sl)⟧
    have hx : PDCode.crossingSlotEquiv v.length (j, sl) = v.closure.crossing j sl :=
      (v.crossing_closure j sl).symm
    rw [hx, r2VV_shiftHE_crossing]
    exact r2VV_bwdHE_succ i ε v s_v j sl
  | inr c =>
    dsimp only [r2VV_fwd]
    split_ifs with hp
    · -- reduce `r2VV_bwd` on `Sum.inl ⟦w.closure.crossing 0 _⟧`
      change r2VV_bwdHE i ε v s_v
        (w.closure.crossing 0 (w.incomingSlot 0 (v.crossinglessPosition c))) = .inr c
      obtain ⟨hin0, _, _, _⟩ := r2_strandOfSlot i ε v hp
      rw [r2VV_bwdHE_zero, hin0]
      dsimp only [r2VV_bwdStrand]
      rw [dite_eq_right (not_not.mpr (v.crossingsAt_crossinglessPosition c))]
      congr 1
      apply v.crossinglessPosition_strictMono.injective
      simp
    · -- reduce `r2VV_bwd` on `Sum.inr`
      change Sum.inr (v.crossinglessIndex _) = Sum.inr c
      congr 1
      apply v.crossinglessPosition_strictMono.injective
      simp

/-- The forward map sends the circle of `v` through the bottom of the strand position `i` or
`i + 1` to the circle through the two new crossings on that position. -/
private theorem r2VV_right_inv_strand {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) {p : Fin n}
    (hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i) :
    let w := r2Word i ε v
    r2VV_fwd i ε v s_v (r2VV_bwdStrand v s_v p) =
      .inl ⟦w.closure.crossing 0 (w.incomingSlot 0 p)⟧ := by
  intro w
  by_cases hv : v.crossingsAt p ≠ []
  · dsimp only [r2VV_bwdStrand]
    rw [dite_eq_left hv]
    -- reduce `r2VV_fwd` on `Sum.inl ⟦v.closure.crossing _ _⟧`
    change Sum.inl (⟦r2VV_shiftHE i ε v _⟧) = _
    rw [r2VV_shiftHE_crossing]
    congr 1
    exact (r2VV_connect_head i ε v s_v hp hv).symm
  · dsimp only [r2VV_bwdStrand]
    rw [dite_eq_right hv]
    dsimp only [r2VV_fwd]
    have hpos : v.crossinglessPosition (v.crossinglessIndex (not_not.mp hv)) = p :=
      BraidWord.crossinglessPosition_crossinglessIndex _ _
    rw [dite_eq_left (by rw [hpos]; exact hp), hpos]

private theorem r2VV_right_inv {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool)
    (C : (r2Word i ε v).closure.toPDCode.ResolvedCircle (r2ExtendVV (i := i) (ε := ε) s_v)) :
    r2VV_fwd i ε v s_v (r2VV_bwd i ε v s_v C) = C := by
  let w := r2Word i ε v
  let s_w : Fin w.length → Bool := r2ExtendVV (i := i) (ε := ε) s_v
  have h1_succ : (1 : Fin w.length) = Fin.succ 0 := Fin.succ_zero_eq_one.symm
  have hpos : ∀ sl : Fin 4, strandOfSlot i sl = BraidGroup.strand i ∨
      strandOfSlot i sl = BraidGroup.strandSucc i := fun _ => ite_eq_or_eq _ _ _
  cases C with
  | inr c =>
    dsimp only [r2VV_bwd, r2VV_fwd]
    have hw_nil := w.crossingsAt_crossinglessPosition c
    rw [BraidWord.crossingsAt_cons_eq_nil_iff,
      BraidWord.crossingsAt_cons_eq_nil_iff] at hw_nil
    have hnot : ¬ (v.crossinglessPosition (v.crossinglessIndex hw_nil.left.left) =
        BraidGroup.strand i ∨
        v.crossinglessPosition (v.crossinglessIndex hw_nil.left.left) =
        BraidGroup.strandSucc i) := by
      simp [hw_nil.right.left, hw_nil.right.right]
    rw [dite_eq_right (fun h => absurd h hnot)]
    congr 1
    apply w.crossinglessPosition_strictMono.injective
    simp [w]
  | inl K =>
    refine Quotient.inductionOn K fun h => ?_
    obtain ⟨⟨k, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv w.length).surjective h
    have hx : PDCode.crossingSlotEquiv w.length (k, sl) = w.closure.crossing k sl :=
      (w.crossing_closure k sl).symm
    -- reduce `r2VV_bwd` on `Sum.inl ⟦h⟧` to `r2VV_bwdHE`
    change r2VV_fwd i ε v s_v (r2VV_bwdHE i ε v s_v (PDCode.crossingSlotEquiv w.length (k, sl))) =
      .inl ⟦PDCode.crossingSlotEquiv w.length (k, sl)⟧
    rw [hx]
    refine Fin.cases ?_ (Fin.cases ?_ ?_) k
    · rw [r2VV_bwdHE_zero, r2VV_right_inv_strand i ε v s_v (hpos sl)]
      exact congrArg Sum.inl (r2VV_mk_crossing_eq i ε v s_v sl).left.symm
    · rw [← h1_succ, r2VV_bwdHE_one, r2VV_right_inv_strand i ε v s_v (hpos sl)]
      exact congrArg Sum.inl (r2VV_mk_crossing_eq i ε v s_v sl).right.symm
    · intro j
      rw [r2VV_bwdHE_succ]
      -- reduce `r2VV_fwd` on `Sum.inl ⟦v.closure.crossing j sl⟧`
      change Sum.inl (⟦r2VV_shiftHE i ε v (v.closure.crossing j sl)⟧) =
        (Sum.inl (⟦w.closure.crossing j.succ.succ sl⟧) : w.closure.toPDCode.ResolvedCircle s_w)
      rw [r2VV_shiftHE_crossing]

/-- The circles of the resolution `s_v` of `v` are the circles of the `(V, V)` resolution
`r2ExtendVV s_v` of `r2Word i ε v`: with both new crossings smoothed vertically, the two
diagrams are isotopic. -/
def r2VVResolvedCircleEquiv {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    v.closure.toPDCode.ResolvedCircle s_v ≃
      (r2Word i ε v).closure.toPDCode.ResolvedCircle (r2ExtendVV (i := i) (ε := ε) s_v) where
  toFun := r2VV_fwd i ε v s_v
  invFun := r2VV_bwd i ε v s_v
  left_inv := r2VV_left_inv i ε v s_v
  right_inv := r2VV_right_inv i ε v s_v

/-- `r2VVResolvedCircleEquiv` sends the circle through a half-edge of `v` to the circle through
the same slot of the same crossing, which has moved up by two in `r2Word i ε v`. -/
theorem r2VVResolvedCircleEquiv_inl_mk {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool) (j : Fin v.length) (sl : Fin 4) :
    r2VVResolvedCircleEquiv i ε v s_v (.inl ⟦v.closure.crossing j sl⟧) =
      .inl ⟦(r2Word i ε v).closure.crossing j.succ.succ sl⟧ := by
  dsimp only [r2VVResolvedCircleEquiv]
  -- unfold `r2VV_fwd` and `r2VV_fwdInl` on a crossing circle representative
  change Sum.inl (⟦r2VV_shiftHE i ε v (v.closure.crossing j sl)⟧) = _
  rw [r2VV_shiftHE_crossing]

/-- `r2VVResolvedCircleEquiv` on a crossingless strand circle of `v`. On the strand position `i`
or `i + 1` it becomes the circle through the two new crossings on that position; on any other
position it stays crossingless. -/
theorem r2VVResolvedCircleEquiv_inr {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool)
    (c : Fin v.closure.toPDCode.crossinglessComponentCount) :
    let w := r2Word i ε v
    let p := v.crossinglessPosition c
    r2VVResolvedCircleEquiv i ε v s_v (.inr c) =
      if hp : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i then
        .inl ⟦w.closure.crossing 0 (w.incomingSlot 0 p)⟧
      else
        .inr (w.crossinglessIndex (p := p) (by
          push Not at hp
          rw [BraidWord.crossingsAt_cons_eq_nil_iff, BraidWord.crossingsAt_cons_eq_nil_iff]
          exact ⟨⟨v.crossingsAt_crossinglessPosition c, hp.left, hp.right⟩,
            hp.left, hp.right⟩)) := by
  rfl

/-- The closing arc of a strand position `p` in `r2Word i ε v` lies on the image under
`r2VVResolvedCircleEquiv` of the circle of `v` through the top of the position `p`: the circle
of the closing arc of `p` in `v`, or the crossingless circle on `p`. -/
private theorem r2VV_closingHalfEdge_eq {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool)
    (p : Fin n) (hpw : (r2Word i ε v).crossingsAt p ≠ []) :
    (Sum.inl (⟦(r2Word i ε v).closingHalfEdge p hpw⟧) :
        (r2Word i ε v).closure.toPDCode.ResolvedCircle (r2ExtendVV (i := i) (ε := ε) s_v)) =
      if hpv : v.crossingsAt p ≠ [] then
        r2VVResolvedCircleEquiv i ε v s_v (.inl ⟦v.closingHalfEdge p hpv⟧)
      else
        r2VVResolvedCircleEquiv i ε v s_v (.inr (v.crossinglessIndex (not_not.mp hpv))) := by
  let w := r2Word i ε v
  let s_w := r2ExtendVV (i := i) (ε := ε) s_v
  have hlist := BraidWord.crossingsAt_cons_cons_same_index v i ε (-ε) p
  by_cases hpv : v.crossingsAt p ≠ []
  · -- The last crossing on `p` is the same crossing of `v` in both words.
    rw [dite_eq_left hpv]
    have hlast : (w.crossingsAt p).getLast hpw = ((v.crossingsAt p).getLast hpv).succ.succ := by
      have hmap_ne : ((v.crossingsAt p).map fun j => j.succ.succ) ≠ [] := by simp [hpv]
      have hget := List.getLast_append_of_ne_nil
        (l := if p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i then [0, 1] else [])
        (h₁ := List.append_ne_nil_of_right_ne_nil _ hmap_ne) hmap_ne
      have hlast_map : ((v.crossingsAt p).map fun j => j.succ.succ).getLast hmap_ne =
          ((v.crossingsAt p).getLast hpv).succ.succ := List.getLast_map _
      simpa [w, hlist, hlast_map] using hget
    rw [BraidWord.closingHalfEdge_def, BraidWord.closingHalfEdge_def, hlast,
      BraidWord.outgoingSlot_congr (w := v) (w' := w) rfl p]
    exact (r2VVResolvedCircleEquiv_inl_mk i ε v s_v _ _).symm
  · -- The only crossings on `p` are the two new ones, and the closing arc of `p` runs from
    -- crossing `1` around the braid to crossing `0`.
    rw [dite_eq_right hpv]
    have hnil_v : v.crossingsAt p = [] := not_not.mp hpv
    have hp_in : p = BraidGroup.strand i ∨ p = BraidGroup.strandSucc i := by
      by_contra hnot
      push Not at hnot
      apply hpw
      rw [BraidWord.crossingsAt_cons_eq_nil_iff, BraidWord.crossingsAt_cons_eq_nil_iff]
      exact ⟨⟨hnil_v, hnot.left, hnot.right⟩, hnot.left, hnot.right⟩
    have hlist' : w.crossingsAt p = [0, 1] := by simpa [w, hnil_v, hp_in] using hlist
    have hhead : (w.crossingsAt p).head hpw = 0 := by simp [hlist']
    rw [r2VVResolvedCircleEquiv_inr]
    simp only [BraidWord.crossinglessPosition_crossinglessIndex, hp_in, ↓reduceDIte]
    congr 1
    have h1 : (⟦w.closingHalfEdge p hpw⟧ : w.closure.toPDCode.CrossingCircle s_w) =
        ⟦w.closure.edgePair.val (w.closingHalfEdge p hpw)⟧ :=
      (PDCode.CrossingCircle.mk_edgePair _).symm
    rw [h1, w.edgePair_closingHalfEdge p hpw, hhead]

/-- The closing arc of the strand position `p` in `r2Word i ε v` lies on the image of a circle
`C` of `v` exactly when `C` is the circle of `v` through the top of the position `p`. -/
private theorem r2VV_closingHalfEdge_eq_iff {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool)
    (p : Fin n) (hpw : (r2Word i ε v).crossingsAt p ≠ [])
    (C : v.closure.toPDCode.ResolvedCircle s_v) :
    (Sum.inl (⟦(r2Word i ε v).closingHalfEdge p hpw⟧) :
        (r2Word i ε v).closure.toPDCode.ResolvedCircle (r2ExtendVV (i := i) (ε := ε) s_v)) =
        r2VVResolvedCircleEquiv i ε v s_v C ↔
      (if hpv : v.crossingsAt p ≠ [] then .inl ⟦v.closingHalfEdge p hpv⟧
        else .inr (v.crossinglessIndex (not_not.mp hpv))) = C := by
  rw [r2VV_closingHalfEdge_eq i ε v s_v p hpw]
  split_ifs <;> exact (r2VVResolvedCircleEquiv i ε v s_v).apply_eq_iff_eq

/-- `r2VVResolvedCircleEquiv` preserves essential circles, for a circle through a crossing of
`v`: the closing arcs on it are the same in `v` and in `r2Word i ε v`. -/
private theorem r2VV_circleEssential_inl_mk {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool) (j : Fin v.length) (sl : Fin 4) :
    (braidAnnularCut (r2Word i ε v)).circleEssential (r2ExtendVV (i := i) (ε := ε) s_v)
        (r2VVResolvedCircleEquiv i ε v s_v (.inl ⟦v.closure.crossing j sl⟧)) =
      (braidAnnularCut v).circleEssential s_v (.inl ⟦v.closure.crossing j sl⟧) := by
  let w := r2Word i ε v
  rw [r2VVResolvedCircleEquiv_inl_mk, braidAnnularCut_circleEssential_inl w,
    braidAnnularCut_circleEssential_inl v]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpw : w.crossingsAt p ≠ []
  · rw [dite_eq_left hpw]
    have hiff := r2VV_closingHalfEdge_eq_iff i ε v s_v p hpw (.inl ⟦v.closure.crossing j sl⟧)
    rw [r2VVResolvedCircleEquiv_inl_mk, Sum.inl_injective.eq_iff] at hiff
    by_cases hpv : v.crossingsAt p ≠ []
    · rw [dite_eq_left hpv] at hiff ⊢
      rw [Sum.inl_injective.eq_iff] at hiff
      exact if_congr hiff rfl rfl
    · rw [dite_eq_right hpv] at hiff ⊢
      exact ite_eq_right fun heq => (Sum.inr_ne_inl (hiff.mp heq)).elim
  · rw [dite_eq_right hpw]
    have hnil : (r2Word i ε v).crossingsAt p = [] := not_not.mp hpw
    rw [BraidWord.crossingsAt_cons_eq_nil_iff, BraidWord.crossingsAt_cons_eq_nil_iff] at hnil
    rw [dite_eq_right (not_not.mpr hnil.left.left)]

/-- `r2VVResolvedCircleEquiv` preserves essential circles, for a crossingless strand circle of
`v` on the position `i` or `i + 1`: its image is the circle through the two new crossings on
that position, which contains the closing arc of that position and no other. -/
private theorem r2VV_circleEssential_inr {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool)
    (c : Fin v.closure.toPDCode.crossinglessComponentCount)
    (hp : v.crossinglessPosition c = BraidGroup.strand i ∨
      v.crossinglessPosition c = BraidGroup.strandSucc i) :
    (braidAnnularCut (r2Word i ε v)).circleEssential (r2ExtendVV (i := i) (ε := ε) s_v)
        (.inl ⟦(r2Word i ε v).closure.crossing 0
          ((r2Word i ε v).incomingSlot 0 (v.crossinglessPosition c))⟧) =
      (braidAnnularCut v).circleEssential s_v (.inr c) := by
  let w := r2Word i ε v
  let s_w := r2ExtendVV (i := i) (ε := ε) s_v
  let p₀ := v.crossinglessPosition c
  have htarget : r2VVResolvedCircleEquiv i ε v s_v (.inr c) =
      .inl ⟦w.closure.crossing 0 (w.incomingSlot 0 p₀)⟧ := by
    rw [r2VVResolvedCircleEquiv_inr, dite_eq_left hp]
  -- The closing arc of `p` lies on this circle exactly when `p = p₀`.
  have hiff : ∀ (p : Fin n) (hpw : w.crossingsAt p ≠ []),
      (⟦w.closingHalfEdge p hpw⟧ : w.closure.toPDCode.CrossingCircle s_w) =
        ⟦w.closure.crossing 0 (w.incomingSlot 0 p₀)⟧ ↔ p = p₀ := by
    intro p hpw
    have hsum : (⟦w.closingHalfEdge p hpw⟧ : w.closure.toPDCode.CrossingCircle s_w) =
          ⟦w.closure.crossing 0 (w.incomingSlot 0 p₀)⟧ ↔
        (Sum.inl ⟦w.closingHalfEdge p hpw⟧ : w.closure.toPDCode.ResolvedCircle s_w) =
          r2VVResolvedCircleEquiv i ε v s_v (.inr c) := by
      rw [htarget]; exact Sum.inl_injective.eq_iff.symm
    refine hsum.trans ((r2VV_closingHalfEdge_eq_iff i ε v s_v p hpw (.inr c)).trans ?_)
    by_cases hpv : v.crossingsAt p ≠ []
    · rw [dite_eq_left hpv]
      exact ⟨fun h => (Sum.inl_ne_inr h).elim, fun h =>
        (hpv (by rw [h]; exact v.crossingsAt_crossinglessPosition c)).elim⟩
    · rw [dite_eq_right hpv]
      constructor
      · intro h
        exact (BraidWord.crossinglessPosition_crossinglessIndex _ _).symm.trans
          (congrArg v.crossinglessPosition (Sum.inr.inj h))
      · intro h
        refine congrArg Sum.inr (v.crossinglessPosition_strictMono.injective ?_)
        rw [BraidWord.crossinglessPosition_crossinglessIndex]
        exact h
  have hp0_w : w.crossingsAt p₀ ≠ [] := by
    intro hnil
    rw [BraidWord.crossingsAt_cons_eq_nil_iff] at hnil
    rcases hp with h | h <;> [exact hnil.right.left h; exact hnil.right.right h]
  rw [braidAnnularCut_circleEssential_inl w, Finset.sum_eq_single p₀]
  · rw [dite_eq_left hp0_w, ite_eq_left ((hiff p₀ hp0_w).mpr rfl)]; rfl
  · intro p _ hne
    by_cases hpw : w.crossingsAt p ≠ []
    · rw [dite_eq_left hpw]
      exact ite_eq_right fun heq => (hne ((hiff p hpw).mp heq)).elim
    · exact dite_eq_right (fun h => absurd h hpw)
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `r2VVResolvedCircleEquiv` preserves essential circles: a circle of the resolution `s_v` of
`v` winds around the annulus exactly when the corresponding circle of the `(V, V)` resolution
of `r2Word i ε v` does. -/
theorem r2VVResolvedCircleEquiv_circleEssential {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s_v : Fin v.length → Bool) (C : v.closure.toPDCode.ResolvedCircle s_v) :
    (braidAnnularCut (r2Word i ε v)).circleEssential (r2ExtendVV (i := i) (ε := ε) s_v)
        (r2VVResolvedCircleEquiv i ε v s_v C) =
      (braidAnnularCut v).circleEssential s_v C := by
  cases C with
  | inl K =>
    refine Quotient.inductionOn K fun h => ?_
    obtain ⟨⟨j, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv v.length).surjective h
    have hx : PDCode.crossingSlotEquiv v.length (j, sl) = v.closure.crossing j sl :=
      (v.crossing_closure j sl).symm
    rw [hx]
    exact r2VV_circleEssential_inl_mk i ε v s_v j sl
  | inr c =>
    rw [r2VVResolvedCircleEquiv_inr]
    split_ifs with hp
    · exact r2VV_circleEssential_inr i ε v s_v c hp
    · rfl

/-- `r2VVResolvedCircleEquiv` commutes with the saddle maps on circles at the crossings of `v`:
a saddle at the crossing `c` of `v` corresponds to the saddle at the crossing `c + 2` of
`r2Word i ε v`. -/
theorem r2VVResolvedCircleEquiv_saddle {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) {sa sb : Fin v.length → Bool} {c : Fin v.length}
    (hsab : ∀ k, k ≠ c → sa k = sb k) (hb : #(v.closure.toPDCode.circlesAt sb c) = 1)
    (hb' : #((r2Word i ε v).closure.toPDCode.circlesAt
      (r2ExtendVV (i := i) (ε := ε) sb) c.succ.succ) = 1)
    (C : v.closure.toPDCode.ResolvedCircle sa) :
    r2VVResolvedCircleEquiv i ε v sb (v.closure.toPDCode.saddleResolvedCircleMap hsab hb C) =
      (r2Word i ε v).closure.toPDCode.saddleResolvedCircleMap (c := c.succ.succ)
        (fun k hk => by
          refine Fin.cases (fun _ => rfl) (Fin.cases (fun _ => rfl) (fun j hj => ?_)) k hk
          exact hsab j (fun h => hj (by rw [h])))
        hb' (r2VVResolvedCircleEquiv i ε v sa C) := by
  cases C with
  | inl K =>
    refine Quotient.inductionOn K fun h => ?_
    obtain ⟨⟨j, sl⟩, rfl⟩ := (PDCode.crossingSlotEquiv v.length).surjective h
    have hx : PDCode.crossingSlotEquiv v.length (j, sl) = v.closure.crossing j sl :=
      (v.crossing_closure j sl).symm
    rw [hx, PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk,
      r2VVResolvedCircleEquiv_inl_mk, r2VVResolvedCircleEquiv_inl_mk,
      PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]
  | inr k =>
    rw [PDCode.saddleResolvedCircleMap_inr, r2VVResolvedCircleEquiv_inr,
      r2VVResolvedCircleEquiv_inr]
    split_ifs with hp
    · rw [PDCode.saddleResolvedCircleMap_inl, PDCode.saddleCircleMap_mk]
    · rw [PDCode.saddleResolvedCircleMap_inr]

end FreeCancel

end Papers.arxiv_1505_04484
