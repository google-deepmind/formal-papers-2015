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

public import Papers.arxiv_1505_04484.BraidR2Circles
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# Reidemeister II: invariance of the deformed complex under free cancellation

This file proves that the `K[β]`-deformed annular Khovanov complex of a closed braid does not
change, up to triply graded homotopy equivalence, when an inverse pair of crossings is removed
from the bottom of the braid word: for `w = (i, ε) :: (i, -ε) :: v`, the complexes
`braidAnnularDeformedComplex w K` and `braidAnnularDeformedComplex v K` are homotopy
equivalent. This is the Reidemeister II part of the invariance statement of Lemma 1.1, in the
form needed for closed braids. The planar combinatorics is in `BraidR2Circles.lean`.

## The local picture

Each of the two new crossings can be smoothed vertically (`V`, the strands run straight
through) or horizontally (`H`, a cap below a cup). Let `c₁` be the new crossing whose smoothing
at the cube coordinate `true` (the source end of the differential) is `V`, and `c₂` the other
one, whose smoothing at `true` is `H`; which of them is crossing `0` depends on the sign `ε`.
Writing a pair of cube coordinates as `(s c₁, s c₂)`, the generators of the complex of `w` fall
into four blocks, and the differential runs downwards:

```
                  (true, true) = (V, H)
                 /                     \
    (false, true) = (H, H)        (true, false) = (V, V)
                 \                     /
                  (false, false) = (H, V)
```

The `(H, H)` resolutions contain the small circle `T` between the two crossings
(`r2Bigon_mem_iff`). The edge `(V, H) → (H, H)` splits `T` off, and the edge `(H, H) → (H, V)`
merges it back. Divide the `(H, H)` block according to the label of `T`.

* Step 1 (`r2Step1`). The component of the differential from `(V, H)` to the generators of
  `(H, H)` with `T` labelled `v_-` is a bijection on generators with coefficient `1`: splitting
  off a circle labelled `v_-` does not change the other labels. Gaussian elimination
  (`gaussianElimOfSignedEquiv`) cancels these two blocks. The correction to the differential on
  the remaining generators is zero, because every arrow into `(H, H)` comes from `(V, H)`.
* Step 2 (`r2Step2`). In what is left, the component from the generators of `(H, H)` with `T`
  labelled `v_+` to `(H, V)` is again a bijection on generators, with coefficient `-1` if
  `ε = 1` and `1` otherwise: merging a circle labelled `v_+` does not change the other labels.
  Gaussian elimination cancels these two blocks, and the correction is zero because every arrow
  out of `(H, H)` goes to `(H, V)`.
* Step 3 (`r2Step3`). The surviving block `(V, V)` is the complex of `v`. Its resolutions are
  those of `v`, with the same circles (`r2VVResolvedCircleEquiv`) and the same saddles, and the
  tridegrees `(s, q, a)` agree because `w` has one more positive and one more negative crossing
  than `v`. The identification multiplies the generators over a state `s` by
  `(-1) ^ #{j | s j = false}`, which absorbs the change in the edge signs of the cube.

## Main result

* `braidAnnularDeformedComplexFreeCancelHomotopyEquiv`: the composite of the three steps.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

section FreeCancel

variable {K : Type} [CommRing K]

/-! ### The two new crossings and the blocks of generators -/

/-- The new crossing of `r2Word i ε v` that is smoothed vertically at the cube coordinate
`true`: crossing `0` if `ε = 1`, crossing `1` otherwise. -/
private abbrev r2c₁ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    Fin (r2Word i ε v).length :=
  if decide (ε = 1) then 0 else 1

/-- The new crossing of `r2Word i ε v` that is smoothed horizontally at the cube coordinate
`true`: crossing `1` if `ε = 1`, crossing `0` otherwise. -/
private abbrev r2c₂ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    Fin (r2Word i ε v).length :=
  if decide (ε = 1) then 1 else 0

private theorem r2c₁_ne_r2c₂ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    r2c₁ i ε v ≠ r2c₂ i ε v := by
  have h01 : (0 : Fin (r2Word i ε v).length) ≠ 1 := Fin.zero_ne_one
  dsimp only [r2c₁, r2c₂]
  cases decide (ε = 1)
  · exact h01.symm
  · exact h01

private theorem r2c₁_eq_zero_or_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    r2c₁ i ε v = 0 ∨ r2c₁ i ε v = 1 := by
  dsimp only [r2c₁]; cases decide (ε = 1) <;> [exact Or.inr rfl; exact Or.inl rfl]

private theorem r2c₂_eq_zero_or_one {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    r2c₂ i ε v = 0 ∨ r2c₂ i ε v = 1 := by
  dsimp only [r2c₂]; cases decide (ε = 1) <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Each of the crossings `0` and `1` is `c₁` or `c₂`. -/
private theorem r2_eq_c₁_or_eq_c₂ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {c : Fin (r2Word i ε v).length} (hc : c = 0 ∨ c = 1) :
    c = r2c₁ i ε v ∨ c = r2c₂ i ε v := by
  dsimp only [r2c₁, r2c₂]
  cases decide (ε = 1) <;> rcases hc with rfl | rfl <;>
    [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl]

/-- A state that is `false` at `c₁` and `true` at `c₂` smooths both new crossings
horizontally. -/
private theorem r2_HH_smoothing {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin (r2Word i ε v).length → Bool)
    (hs1 : s (r2c₁ i ε v) = false) (hs2 : s (r2c₂ i ε v) = true) :
    (r2Word i ε v).closure.toPDCode.smoothingChoice s 0 = false ∧
    (r2Word i ε v).closure.toPDCode.smoothingChoice s 1 = false := by
  let w := r2Word i ε v
  have hov0 : w.closure.overPair 0 = decide (ε = 1) := by rw [BraidWord.overPair_closure]; rfl
  have hov1 : w.closure.overPair 1 = !decide (ε = 1) := by
    rw [BraidWord.overPair_closure]
    have h1 : w[(1 : Fin w.length).val].snd = -ε := rfl
    rw [h1]; rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h0 : s 0 = false := by simpa [r2c₁] using hs1
    have h1 : s 1 = true := by simpa [r2c₂] using hs2
    rw [PDCode.smoothingChoice_of_false _ h0, PDCode.smoothingChoice_of_true _ h1, hov0, hov1]
    exact ⟨rfl, rfl⟩
  · have h0 : s 0 = true := by simpa [r2c₂] using hs2
    have h1 : s 1 = false := by simpa [r2c₁] using hs1
    rw [PDCode.smoothingChoice_of_true _ h0, PDCode.smoothingChoice_of_false _ h1, hov0, hov1]
    exact ⟨rfl, rfl⟩

/-- In an `(H, H)` resolution, the small circle `T` through the half-edge `(0, 2)` is one of the
two circles through each of the new crossings. -/
private theorem r2_T_at {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin (r2Word i ε v).length → Bool)
    (hs1 : s (r2c₁ i ε v) = false) (hs2 : s (r2c₂ i ε v) = true)
    (c : Fin (r2Word i ε v).length) (hc : c = 0 ∨ c = 1) :
    ((Sum.inl ⟦(r2Word i ε v).closure.crossing 0 2⟧ :
        (r2Word i ε v).closure.toPDCode.ResolvedCircle s) =
      .inl ⟦(r2Word i ε v).closure.crossing c 0⟧ ∨
    (Sum.inl ⟦(r2Word i ε v).closure.crossing 0 2⟧ :
        (r2Word i ε v).closure.toPDCode.ResolvedCircle s) =
      .inl ⟦(r2Word i ε v).closure.crossing c 2⟧) := by
  obtain ⟨hsm0, hsm1⟩ := r2_HH_smoothing i ε v s hs1 hs2
  rcases hc with rfl | rfl
  · exact Or.inr rfl
  · left; congr 1
    exact ((r2Bigon_mem_iff i ε v hsm0 hsm1 _).mpr (by simp [r2BigonSet])).symm

/-- The block `A₁` of generators over `(V, H)` states, eliminated in Step 1. -/
private abbrev r2pA1 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (x : (r2Word i ε v).closure.toPDCode.EnhancedState) : Prop :=
  x.fst (r2c₁ i ε v) = true ∧ x.fst (r2c₂ i ε v) = true

/-- The block `B₁` of generators over `(H, H)` states with the small circle `T` labelled `v_-`,
eliminated in Step 1. -/
private abbrev r2pB1 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (x : (r2Word i ε v).closure.toPDCode.EnhancedState) : Prop :=
  x.fst (r2c₁ i ε v) = false ∧ x.fst (r2c₂ i ε v) = true ∧
    x.snd (.inl ⟦(r2Word i ε v).closure.crossing 0 2⟧) = true

/-- The generators that survive Step 1. -/
private abbrev r2R1 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : Type :=
  {x : (r2Word i ε v).closure.toPDCode.EnhancedState // ¬r2pA1 i ε v x ∧ ¬r2pB1 i ε v x}

/-- The generators over `(V, V)` states, which survive Step 2. -/
private abbrev r2R2 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : Type :=
  {x : (r2Word i ε v).closure.toPDCode.EnhancedState //
    x.fst (r2c₁ i ε v) = true ∧ x.fst (r2c₂ i ε v) = false}

/-! ### Vanishing components of the differential -/

/-- The only arrows into the block `B₁` come from `A₁`. An edge of the cube into an `(H, H)`
state from another `(H, H)` state is at a crossing of `v`, so its saddle does not touch the
small circle `T` and cannot change its label from `v_+` to `v_-`. -/
private theorem r2_d_R1_to_B1_zero {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (x₂ : (r2Word i ε v).closure.toPDCode.EnhancedState) (hx₂ : r2pB1 i ε v x₂)
    (x₁ : (r2Word i ε v).closure.toPDCode.EnhancedState)
    (hnotA : ¬r2pA1 i ε v x₁) (hnotB : ¬r2pB1 i ε v x₁) :
    (braidAnnularDeformedComplex (r2Word i ε v) K).d x₂ x₁ = 0 := by
  let w := r2Word i ε v
  rcases x₂ with ⟨s₂, l₂⟩
  rcases x₁ with ⟨s₁, l₁⟩
  rcases hx₂ with ⟨hs2_1, hs2_2, hl2T⟩
  dsimp only at hs2_1 hs2_2 hl2T
  -- unfold braidAnnularDeformedComplex to annularDeformedComplex
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
    ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0
  rw [annularDeformedComplex_d_apply]
  suffices hkh : khovanovMatrix w.closure w.isPlanar_closure K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0 by
    rw [hkh]; split_ifs <;> simp
  by_cases hedge : ∃ c : Fin w.length, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k
  · rcases hedge with ⟨c, hc0, hc1, hst⟩
    -- The edge is at neither `c₂` nor `c₁`, so the source is an `(H, H)` state with `T`
    -- labelled `v_+`.
    have hne_c2 : c ≠ r2c₂ i ε v := fun h => by
      rw [h, hs2_2] at hc1; exact absurd hc1 (by decide)
    have hs1_2 : s₁ (r2c₂ i ε v) = true := (hst (r2c₂ i ε v) hne_c2.symm).trans hs2_2
    have hne_c1 : c ≠ r2c₁ i ε v := fun h => hnotA ⟨by simpa [h] using hc0, hs1_2⟩
    have hs1_1 : s₁ (r2c₁ i ε v) = false := (hst (r2c₁ i ε v) hne_c1.symm).trans hs2_1
    have hl1T : l₁ (.inl ⟦w.closure.crossing 0 2⟧) = false := by
      cases h : l₁ (.inl ⟦w.closure.crossing 0 2⟧) with
      | false => rfl
      | true => exact (hnotB ⟨hs1_1, hs1_2, h⟩).elim
    have hc_new : ¬(c = 0 ∨ c = 1) := fun h =>
      (r2_eq_c₁_or_eq_c₂ i ε v h).elim hne_c1 hne_c2
    obtain ⟨h1sm0, h1sm1⟩ := r2_HH_smoothing i ε v s₁ hs1_1 hs1_2
    obtain ⟨h2sm0, h2sm1⟩ := r2_HH_smoothing i ε v s₂ hs2_1 hs2_2
    -- The circle `T` does not pass through the crossing `c`.
    have hdisj : ∀ (s : Fin w.length → Bool),
        w.closure.toPDCode.smoothingChoice s 0 = false →
        w.closure.toPDCode.smoothingChoice s 1 = false →
        ∀ sl : Fin 4, (⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.CrossingCircle s) ≠
          ⟦w.closure.crossing c sl⟧ := by
      intro s hsm0 hsm1 sl heq
      rcases (r2Bigon_mk_crossing_eq_iff i ε v hsm0 hsm1 c sl).mp heq.symm with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hc_new (.inl h)
      · exact hc_new (.inl h)
      · exact hc_new (.inr h)
      · exact hc_new (.inr h)
    exact khovanovMatrix_eq_zero_of_fixed_circle_label_ne w.closure w.isPlanar_closure
      hc0 hc1 hst l₁ l₂ (w.closure.crossing 0 2)
      (hdisj s₁ h1sm0 h1sm1 0) (hdisj s₁ h1sm0 h1sm1 2)
      (hdisj s₂ h2sm0 h2sm1 0) (hdisj s₂ h2sm0 h2sm1 2)
      (by rw [hl1T, hl2T]; decide)
  · exact khovanovMatrix_eq_zero_of_not_edge w.closure w.isPlanar_closure K _ _ hedge

/-- There are no arrows into the block `A₁` from outside it: the `(V, H)` states are the top of
the square of the two new crossings. -/
private theorem r2_d_R1_to_A1_zero {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (x₂ : (r2Word i ε v).closure.toPDCode.EnhancedState) (hx₂ : r2pA1 i ε v x₂)
    (x₁ : (r2Word i ε v).closure.toPDCode.EnhancedState) (hnotA : ¬r2pA1 i ε v x₁) :
    (braidAnnularDeformedComplex (r2Word i ε v) K).d x₂ x₁ = 0 := by
  refine braidAnnularDeformedComplex_d_eq_zero_of_not_edge _ (x₂ := x₂) (x₁ := x₁) ?_
  rintro ⟨c, hc0, hc1, hst⟩
  have h1 : x₁.fst (r2c₁ i ε v) = true := by
    by_cases h : r2c₁ i ε v = c
    · exact h ▸ hc0
    · exact (hst _ h).trans hx₂.left
  have h2 : x₁.fst (r2c₂ i ε v) = true := by
    by_cases h : r2c₂ i ε v = c
    · exact h ▸ hc0
    · exact (hst _ h).trans hx₂.right
  exact hnotA ⟨h1, h2⟩

/-! ### The intermediate complexes -/

/-- The differential of a complex restricts to a set `p` of generators, provided no composite of
two arrows between generators in `p` passes through a generator outside `p`. -/
private theorem restrict_d_sq (C : GradedFreePolyComplex K) (p : C.Basis → Prop)
    [Fintype (Subtype p)]
    (hpath : ∀ (r₃ r₁ : Subtype p) (x : C.Basis), ¬p x → C.d r₃.val x * C.d x r₁.val = 0) :
    (Matrix.of fun r₂ r₁ : Subtype p => C.d r₂.val r₁.val) *
      (Matrix.of fun r₂ r₁ : Subtype p => C.d r₂.val r₁.val) = 0 := by
  classical
  apply Matrix.ext; intro r₃ r₁
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum : (∑ r₂ : Subtype p, C.d r₃.val r₂.val * C.d r₂.val r₁.val) =
      ∑ x : C.Basis, C.d r₃.val x * C.d x r₁.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp)
      (fun x => C.d r₃.val x * C.d x r₁.val)]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_
    exact hpath r₃ r₁ x fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  have h0 : (C.d * C.d) r₃.val r₁.val = 0 := congrFun (congrFun C.d_sq r₃.val) r₁.val
  rw [Matrix.mul_apply] at h0
  simpa [Matrix.of_apply, hsum] using h0

/-- The complex `C₁` left after Step 1: the generators outside `A₁` and `B₁`, with the
restriction of the differential of `braidAnnularDeformedComplex (r2Word i ε v) K`. -/
private def r2C1 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    GradedFreePolyComplex K := by
  classical
  let C0 := braidAnnularDeformedComplex (r2Word i ε v) K
  exact
    { Basis := r2R1 i ε v
      hDeg := fun r => C0.hDeg r.val
      qDeg := fun r => C0.qDeg r.val
      aDeg := fun r => C0.aDeg r.val
      d := Matrix.of fun r₂ r₁ => C0.d r₂.val r₁.val
      d_hDeg := fun r₂ r₁ h => C0.d_hDeg r₂.val r₁.val h
      d_homog := fun r₂ r₁ => C0.d_homog r₂.val r₁.val
      d_sq := restrict_d_sq C0 (fun x => ¬r2pA1 i ε v x ∧ ¬r2pB1 i ε v x) fun r₃ r₁
          (x : (r2Word i ε v).closure.toPDCode.EnhancedState) hx => by
        -- A generator outside `r2R1` has no arrow to a generator in `r2R1`.
        by_cases hA : r2pA1 i ε v x
        · rw [show C0.d x r₁.val = 0 from r2_d_R1_to_A1_zero i ε v x hA r₁.val r₁.property.left,
            mul_zero]
        · have hB : r2pB1 i ε v x := by
            by_contra hB; exact hx ⟨hA, hB⟩
          rw [show C0.d x r₁.val = 0 from
            r2_d_R1_to_B1_zero i ε v x hB r₁.val r₁.property.left r₁.property.right, mul_zero] }

/-- The complex `C₂` left after Step 2: the generators over `(V, V)` states, with the
restriction of the differential of `braidAnnularDeformedComplex (r2Word i ε v) K`. -/
private def r2C2 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    GradedFreePolyComplex K := by
  classical
  let C0 := braidAnnularDeformedComplex (r2Word i ε v) K
  exact
    { Basis := r2R2 i ε v
      hDeg := fun r => C0.hDeg r.val
      qDeg := fun r => C0.qDeg r.val
      aDeg := fun r => C0.aDeg r.val
      d := Matrix.of fun r₂ r₁ => C0.d r₂.val r₁.val
      d_hDeg := fun r₂ r₁ h => C0.d_hDeg r₂.val r₁.val h
      d_homog := fun r₂ r₁ => C0.d_homog r₂.val r₁.val
      d_sq := restrict_d_sq C0
          (fun x => x.fst (r2c₁ i ε v) = true ∧ x.fst (r2c₂ i ε v) = false) fun r₃ r₁
          (x : (r2Word i ε v).closure.toPDCode.EnhancedState) hx => by
        by_cases hx1 : x.fst (r2c₁ i ε v) = true
        · -- A `(V, H)` state receives no arrow from a `(V, V)` state.
          have hx2 : x.fst (r2c₂ i ε v) = true := by
            cases h : x.fst (r2c₂ i ε v)
            · exact (hx ⟨hx1, h⟩).elim
            · rfl
          have hnotA1 : ¬r2pA1 i ε v r₁.val := fun h => by
            dsimp only [r2pA1] at h; rw [r₁.property.right] at h
            exact absurd h.right (by decide)
          rw [show C0.d x r₁.val = 0 from r2_d_R1_to_A1_zero i ε v x ⟨hx1, hx2⟩ r₁.val hnotA1,
            mul_zero]
        · -- A state with `c₁` coordinate `false` has no arrow to a `(V, V)` state.
          have hx1' : x.fst (r2c₁ i ε v) = false := Bool.eq_false_iff.mpr hx1
          have hnotedge : ¬ ∃ c : Fin (r2Word i ε v).length,
              x.fst c = true ∧ r₃.val.fst c = false ∧ ∀ k, k ≠ c → x.fst k = r₃.val.fst k := by
            rintro ⟨c, hc0, hc1, hst⟩
            have hne : c ≠ r2c₁ i ε v := fun h => by
              rw [h, hx1'] at hc0; exact absurd hc0 (by decide)
            have := hst (r2c₁ i ε v) hne.symm
            rw [hx1', r₃.property.left] at this; exact absurd this (by decide)
          rw [show C0.d r₃.val x = 0 from
            braidAnnularDeformedComplex_d_eq_zero_of_not_edge _ (x₂ := r₃.val) (x₁ := x) hnotedge,
            zero_mul] }

/-! ### Labelings and degrees across the saddles at the small circle -/

/-- In an `(H, H)` resolution, each of the two new crossings touches two circles. -/
private theorem r2_circlesAt_HH {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {s : Fin (r2Word i ε v).length → Bool}
    (hs1 : s (r2c₁ i ε v) = false) (hs2 : s (r2c₂ i ε v) = true)
    {c : Fin (r2Word i ε v).length} (hc : c = 0 ∨ c = 1) :
    #((r2Word i ε v).closure.toPDCode.circlesAt s c) = 2 := by
  obtain ⟨hsm0, hsm1⟩ := r2_HH_smoothing i ε v s hs1 hs2
  rcases hc with rfl | rfl
  · exact (r2Bigon_circlesAt_two i ε v hsm0 hsm1).left
  · exact (r2Bigon_circlesAt_two i ε v hsm0 hsm1).right

/-- Removing the small circle from a labeling that was extended over it gives back the original
labeling. The states `sa` and `sb` are equal, but not syntactically. -/
private theorem r2_liftTrivialLabel_saddleEquiv_symm {m : ℕ} (D : PDCode m) {c : Fin m}
    {s₀ sa sb : Fin m → Bool} (hEq : sa = sb)
    {Ca : D.ResolvedCircle sa} {Cb : D.ResolvedCircle sb} (hCab : HEq Ca Cb)
    (hst1 : ∀ k, k ≠ c → s₀ k = sa k) (hc1' : s₀ c ≠ sa c)
    (hst2 : ∀ k, k ≠ c → s₀ k = sb k) (hc2' : s₀ c ≠ sb c)
    (hs : #(D.circlesAt s₀ c) = 2) {T : D.ResolvedCircle s₀}
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (lb : D.ResolvedCircle sb → Bool) :
    liftTrivialLabel D hst2 hc2' hs T hT bT lb
      ((trivialCircleSaddleEquiv D hst1 hc1' hs T hT).symm Ca).val = lb Cb := by
  subst hEq; cases eq_of_heq hCab
  have hne := ((trivialCircleSaddleEquiv D hst1 hc1' hs T hT).symm Ca).property
  rw [liftTrivialLabel_ne _ hst2 hc2' hs _ hT bT lb hne, Equiv.apply_symm_apply]

/-- Extending over the small circle, with its original label, a labeling from which the small
circle was removed gives back the original labeling. The states `sa` and `sb` are equal, but not
syntactically. -/
private theorem r2_liftTrivialLabel_of_saddleEquiv_symm {m : ℕ} (D : PDCode m) {c : Fin m}
    {s₀ sa sb : Fin m → Bool} (hEq : sa = sb)
    {Ca : D.ResolvedCircle sa} {Cb : D.ResolvedCircle sb} (hCab : HEq Ca Cb)
    (h0 : Fin (4 * m))
    (hst1 : ∀ k, k ≠ c → sa k = s₀ k) (hc1' : sa c ≠ s₀ c) (hs1' : #(D.circlesAt sa c) = 2)
    (hT1 : (.inl ⟦h0⟧ : D.ResolvedCircle sa) = .inl ⟦D.crossing c 0⟧ ∨
      (.inl ⟦h0⟧ : D.ResolvedCircle sa) = .inl ⟦D.crossing c 2⟧)
    (hst2 : ∀ k, k ≠ c → sb k = s₀ k) (hc2' : sb c ≠ s₀ c) (hs2' : #(D.circlesAt sb c) = 2)
    (hT2 : (.inl ⟦h0⟧ : D.ResolvedCircle sb) = .inl ⟦D.crossing c 0⟧ ∨
      (.inl ⟦h0⟧ : D.ResolvedCircle sb) = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (lb : D.ResolvedCircle sb → Bool)
    (hlb : lb (.inl ⟦h0⟧) = bT) :
    liftTrivialLabel D hst1 hc1' hs1' (.inl ⟦h0⟧) hT1 bT
      (fun C => lb ((trivialCircleSaddleEquiv D hst2 hc2' hs2' (.inl ⟦h0⟧) hT2).symm C).val) Ca =
      lb Cb := by
  subst hEq; cases eq_of_heq hCab
  by_cases hCT : Ca = .inl ⟦h0⟧
  · rw [hCT, liftTrivialLabel_self, hlb]
  · rw [liftTrivialLabel_ne _ _ _ _ _ _ _ _ hCT, Equiv.symm_apply_apply]

/-- Switching a coordinate of a state from `true` to `false` adds one `false` coordinate. -/
private theorem r2_card_false_update_false {m : ℕ} {s : Fin m → Bool} {c : Fin m}
    (hc : s c = true) :
    #{k : Fin m | Function.update s c false k = false} = #{k : Fin m | s k = false} + 1 := by
  have hnotmem : c ∉ Finset.univ.filter (fun k : Fin m => s k = false) := by simp [hc]
  have hins : Finset.univ.filter (fun k : Fin m => Function.update s c false k = false) =
      insert c (Finset.univ.filter (fun k : Fin m => s k = false)) := by
    ext k; by_cases hk : k = c <;> simp [hk]
  rw [hins, Finset.card_insert_of_notMem hnotmem]

/-- Switching a coordinate of a state from `true` to `false` raises the quantum shift by one. -/
private theorem r2_stateQuantumShift_update_false {n : ℕ} (w : BraidWord n)
    {s : Fin w.length → Bool} {c : Fin w.length} (hc : s c = true) :
    w.closure.stateQuantumShift (Function.update s c false) =
      w.closure.stateQuantumShift s + 1 := by
  obtain ⟨S, hS⟩ := PDCode.cubeState_bijective.surjective s
  have hc_notS : c ∉ S := by
    have := congrFun hS c; rw [PDCode.cubeState_apply] at this
    simp only [hc, decide_eq_true_eq] at this; exact this
  have hS₂ : PDCode.cubeState (insert c S) = Function.update s c false := by
    funext k; rw [PDCode.cubeState_apply]
    by_cases hk : k = c
    · subst hk; simp
    · have := congrFun hS k; rw [PDCode.cubeState_apply] at this
      simp [hk, ← this]
  rw [← hS₂, ← hS, OrientedPDCode.stateQuantumShift_cubeState,
    OrientedPDCode.stateQuantumShift_cubeState, Finset.card_insert_of_notMem hc_notS]
  push_cast; ring

/-! ### Step 1: cancelling `(V, H)` against `(H, H)` with `T` labelled `v_-` -/

private abbrev r2A1 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : Type :=
  {x : (r2Word i ε v).closure.toPDCode.EnhancedState // r2pA1 i ε v x}

private abbrev r2B1 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : Type :=
  {x : (r2Word i ε v).closure.toPDCode.EnhancedState // r2pB1 i ε v x}

/-- The generators of the complex of `r2Word i ε v`, divided into the blocks `A₁`, `B₁` and the
rest. -/
private def r2E1 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (braidAnnularDeformedComplex (r2Word i ε v) K).Basis ≃
      (r2A1 i ε v ⊕ r2B1 i ε v) ⊕ r2R1 i ε v := by
  classical
  exact
    { toFun := fun x =>
        if hA : r2pA1 i ε v x then .inl (.inl ⟨x, hA⟩)
        else if hB : r2pB1 i ε v x then .inl (.inr ⟨x, hB⟩)
        else .inr ⟨x, hA, hB⟩
      invFun := fun u => match u with
        | .inl (.inl a) => a.val
        | .inl (.inr b) => b.val
        | .inr r => r.val
      left_inv := fun x => by
        dsimp only
        by_cases hA : r2pA1 i ε v x
        · rw [dite_eq_left hA]
        · by_cases hB : r2pB1 i ε v x
          · rw [dite_eq_right hA, dite_eq_left hB]
          · rw [dite_eq_right hA, dite_eq_right hB]
      right_inv := fun u => by
        dsimp only
        rcases u with (⟨x, hA⟩ | ⟨x, hB⟩) | ⟨x, hA, hB⟩
        · rw [dite_eq_left hA]
        · have hnotA : ¬ r2pA1 i ε v x := fun h => by
            dsimp only [r2pA1, r2pB1] at h hB
            rw [h.left] at hB; exact absurd hB.left (by decide)
          rw [dite_eq_right hnotA, dite_eq_left hB]
        · rw [dite_eq_right hA, dite_eq_right hB] }

/-- The bijection `A₁ ≃ B₁` given by the split at `c₁`: switch the coordinate at `c₁` to
`false`, keep the labels, and label the new small circle `T` by `v_-`. -/
private def r2Phi1 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    r2A1 i ε v ≃ r2B1 i ε v := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  have hc12 : c₁ ≠ c₂ := r2c₁_ne_r2c₂ i ε v
  have hc1_01 : c₁ = 0 ∨ c₁ = 1 := r2c₁_eq_zero_or_one i ε v
  let toF (a : r2A1 i ε v) : r2B1 i ε v :=
    let s₂ := Function.update a.val.fst c₁ false
    have h1 : s₂ c₁ = false := Function.update_self _ _ _
    have h2 : s₂ c₂ = true := by
      dsimp only [s₂]; rw [Function.update_of_ne hc12.symm]; exact a.property.right
    have hcard := r2_circlesAt_HH i ε v h1 h2 hc1_01
    let l₂ := liftTrivialLabel w.closure.toPDCode (fun k hk => Function.update_of_ne hk _ _)
      (by rw [h1, a.property.left]; decide) hcard (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v s₂ h1 h2 c₁ hc1_01) true a.val.snd
    ⟨⟨s₂, l₂⟩, h1, h2, liftTrivialLabel_self ..⟩
  let invF (b : r2B1 i ε v) : r2A1 i ε v :=
    let s₁ := Function.update b.val.fst c₁ true
    have h1 : s₁ c₁ = true := Function.update_self _ _ _
    have h2 : s₁ c₂ = true := by
      dsimp only [s₁]; rw [Function.update_of_ne hc12.symm]; exact b.property.right.left
    have hcard := r2_circlesAt_HH i ε v b.property.left b.property.right.left hc1_01
    let f := trivialCircleSaddleEquiv w.closure.toPDCode
      (fun k hk => (Function.update_of_ne hk _ _).symm)
      (by rw [Function.update_self, b.property.left]; decide) hcard (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v b.val.fst b.property.left b.property.right.left c₁ hc1_01)
    ⟨⟨s₁, fun C => b.val.snd (f.symm C).val⟩, h1, h2⟩
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨⟨s, l⟩, hs1, hs2⟩ => by
        dsimp only at hs1 hs2
        apply Subtype.ext
        have hupd : Function.update (Function.update s c₁ false) c₁ true = s := by
          funext k; by_cases hk : k = c₁ <;> simp [hk, c₁, hs1]
        refine Sigma.ext hupd ?_
        refine Function.hfunext (congrArg w.closure.toPDCode.ResolvedCircle hupd) fun _ _ hC => ?_
        apply heq_of_eq; dsimp only [invF, toF]
        exact r2_liftTrivialLabel_saddleEquiv_symm w.closure.toPDCode hupd hC _ _ _ _ _ _ true l
      right_inv := fun ⟨⟨s, l⟩, hs1, hs2, hlT⟩ => by
        dsimp only at hs1 hs2 hlT
        apply Subtype.ext
        have hupd : Function.update (Function.update s c₁ true) c₁ false = s := by
          funext k; by_cases hk : k = c₁ <;> simp [hk, c₁, hs1]
        refine Sigma.ext hupd ?_
        refine Function.hfunext (congrArg w.closure.toPDCode.ResolvedCircle hupd) fun _ _ hC => ?_
        apply heq_of_eq; dsimp only [invF, toF]
        exact r2_liftTrivialLabel_of_saddleEquiv_symm w.closure.toPDCode hupd hC
          (w.closure.crossing 0 2) _ _ _ _ _ _ _ _ true l hlT }

/-- No crossing below `c₁` has coordinate `false` in a state that is `true` at `c₂`, because the
only crossing that can lie below `c₁` is `c₂`. So the edge of the cube at `c₁` out of a
`(V, H)` state has sign `+1`. -/
private theorem r2_card_false_lt_c₁ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin (r2Word i ε v).length → Bool) (hs2 : s (r2c₂ i ε v) = true) :
    #{k : Fin (r2Word i ε v).length | s k = false ∧ k < r2c₁ i ε v} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ ⟨hkf, hklt⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact absurd hklt (Fin.not_lt_zero k)
  · have hlt : k < (1 : Fin (r2Word i (-1) v).length) := hklt
    have hk0 : k = 0 := (Fin.lt_one_iff k).mp hlt
    have h0 : s 0 = true := hs2
    rw [hk0, h0] at hkf
    exact absurd hkf (by decide)

/-- If two states differ at the crossing `c`, an edge of the cube between them is at `c`. -/
private theorem not_edge_of_ne_at {m : ℕ} {s₁ s₂ : Fin m → Bool} {c : Fin m} (hc : s₁ c ≠ s₂ c)
    (hst : ¬ ∀ k, k ≠ c → s₁ k = s₂ k) :
    ¬ ∃ c' : Fin m, s₁ c' = true ∧ s₂ c' = false ∧ ∀ k, k ≠ c' → s₁ k = s₂ k := by
  rintro ⟨c', _, _, hstk⟩
  have hcc : c' = c := by
    by_contra hne
    exact hc (hstk c (Ne.symm hne))
  subst hcc; exact hst hstk

/-- The component of the differential from `A₁` to `B₁` is the permutation matrix of
`r2Phi1`. -/
private theorem r2Step1_dBA (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (b : r2B1 i ε v) (a : r2A1 i ε v) :
    (braidAnnularDeformedComplex (r2Word i ε v) K).d
      ((r2E1 K i ε v).symm (GradedFreePolyComplex.elimInB b))
      ((r2E1 K i ε v).symm (GradedFreePolyComplex.elimInA a)) =
      if r2Phi1 i ε v a = b then Polynomial.C ((1 : ℤ) : K) else 0 := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  have hc1_01 : c₁ = 0 ∨ c₁ = 1 := r2c₁_eq_zero_or_one i ε v
  rcases b with ⟨⟨s₂, l₂⟩, hs2_1, hs2_2, hl₂T⟩
  rcases a with ⟨⟨s₁, l₁⟩, hs1_1, hs1_2⟩
  dsimp only at hs1_1 hs1_2 hs2_1 hs2_2 hl₂T
  -- unfold r2E1.symm and braidAnnularDeformedComplex.d
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
    ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = _
  by_cases hst : ∀ k, k ≠ c₁ → s₁ k = s₂ k
  · -- The states are joined by the edge at `c₁`, which splits off the small circle.
    have hs2_eq : s₂ = Function.update s₁ c₁ false := by
      funext k; by_cases hk : k = c₁
      · subst hk; rw [Function.update_self, hs2_1]
      · rw [Function.update_of_ne hk, hst k hk]
    obtain ⟨hsm0, hsm1⟩ := r2_HH_smoothing i ε v s₂ hs2_1 hs2_2
    have ht := r2_circlesAt_HH i ε v hs2_1 hs2_2 hc1_01
    have hts := trivialSplit_d_entry (K := K) w.closure w.isPlanar_closure (braidAnnularCut w)
      hs1_1 hs2_1 hst ht (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v s₂ hs2_1 hs2_2 c₁ hc1_01)
      (r2Bigon_circleEssential_zero i ε v hsm0 hsm1) l₁ l₂ hl₂T
    have hcnt : #{b : Fin w.length | s₁ b = false ∧ b < c₁} = 0 :=
      r2_card_false_lt_c₁ i ε v s₁ hs1_2
    rw [hcnt, pow_zero] at hts
    rw [hts]
    have hiff : (l₂ = liftTrivialLabel w.closure.toPDCode (fun k hk => (hst k hk).symm)
        (by rw [hs1_1, hs2_1]; decide) ht (.inl ⟦w.closure.crossing 0 2⟧)
        (r2_T_at i ε v s₂ hs2_1 hs2_2 c₁ hc1_01) true l₁) ↔
        r2Phi1 i ε v ⟨⟨s₁, l₁⟩, hs1_1, hs1_2⟩ = ⟨⟨s₂, l₂⟩, hs2_1, hs2_2, hl₂T⟩ := by
      constructor
      · intro hl; apply Subtype.ext; refine Sigma.ext hs2_eq.symm ?_
        subst hs2_eq; exact heq_of_eq hl.symm
      · intro hφ
        have hσ := congrArg Subtype.val hφ
        have hσ' := Sigma.mk.inj_iff.mp hσ
        subst hs2_eq; exact (eq_of_heq hσ'.right).symm
    simp only [hiff]
  · -- The states are not joined by an edge at `c₁`, so both sides vanish.
    have hne_φ : r2Phi1 i ε v ⟨⟨s₁, l₁⟩, hs1_1, hs1_2⟩ ≠ ⟨⟨s₂, l₂⟩, hs2_1, hs2_2, hl₂T⟩ := by
      intro hφ
      have hs_eq : Function.update s₁ c₁ false = s₂ :=
        congrArg (fun x : r2B1 i ε v => x.val.fst) hφ
      exact hst fun k hk => by rw [← hs_eq, Function.update_of_ne hk]
    rw [ite_eq_right hne_φ]
    exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w (x₂ := ⟨s₂, l₂⟩) (x₁ := ⟨s₁, l₁⟩)
      (not_edge_of_ne_at (fun h => absurd (hs1_1.symm.trans (h.trans hs2_1)) (by decide)) hst)

/-- `r2Phi1` raises the homological degree by one and preserves the `q`- and `a`-degrees. -/
private theorem r2Step1_deg (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (a : r2A1 i ε v) :
    let C0 := braidAnnularDeformedComplex (r2Word i ε v) K
    let e1 := r2E1 K i ε v
    C0.hDeg (e1.symm (GradedFreePolyComplex.elimInB (r2Phi1 i ε v a))) =
      C0.hDeg (e1.symm (GradedFreePolyComplex.elimInA a)) + 1 ∧
    C0.qDeg (e1.symm (GradedFreePolyComplex.elimInB (r2Phi1 i ε v a))) =
      C0.qDeg (e1.symm (GradedFreePolyComplex.elimInA a)) ∧
    C0.aDeg (e1.symm (GradedFreePolyComplex.elimInB (r2Phi1 i ε v a))) =
      C0.aDeg (e1.symm (GradedFreePolyComplex.elimInA a)) := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  have hc12 : c₁ ≠ c₂ := r2c₁_ne_r2c₂ i ε v
  have hc1_01 : c₁ = 0 ∨ c₁ = 1 := r2c₁_eq_zero_or_one i ε v
  rcases a with ⟨⟨s, l⟩, hs1, hs2⟩
  dsimp only at hs1 hs2
  let s₂ := Function.update s c₁ false
  have h1 : s₂ c₁ = false := Function.update_self _ _ _
  have h2 : s₂ c₂ = true := by dsimp only [s₂]; rw [Function.update_of_ne hc12.symm]; exact hs2
  obtain ⟨hsm0, hsm1⟩ := r2_HH_smoothing i ε v s₂ h1 h2
  have hcard_f := r2_card_false_update_false hs1
  refine ⟨?_, ?_, ?_⟩
  · -- unfold C0.hDeg on e1.symm
    change w.closure.stateCochainDegree s₂ = w.closure.stateCochainDegree s + 1
    simp only [OrientedPDCode.stateCochainDegree_def, s₂, c₁, w, hcard_f]; push_cast; ring
  · -- unfold C0.qDeg on e1.symm
    change w.closure.enhancedQuantumDegree ⟨s₂, _⟩ = w.closure.enhancedQuantumDegree ⟨s, l⟩
    simp only [OrientedPDCode.enhancedQuantumDegree_def]
    rw [r2_stateQuantumShift_update_false w hs1, labelingQuantumDegree_liftTrivialLabel]
    simp only [↓reduceIte]; ring
  · exact enhancedAnnularDegree_liftTrivialLabel (braidAnnularCut w)
      (fun k hk => Function.update_of_ne hk _ _) (by rw [h1, hs1]; decide)
      (r2_circlesAt_HH i ε v h1 h2 hc1_01) (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v s₂ h1 h2 c₁ hc1_01) (r2Bigon_circleEssential_zero i ε v hsm0 hsm1) true l

/-- Step 1: Gaussian elimination of `A₁`, the generators over `(V, H)` states, against `B₁`,
the generators over `(H, H)` states with `T` labelled `v_-`. The correction to the differential
of the remaining generators vanishes because there are no arrows into `B₁` from outside `A₁`. -/
private def r2Step1 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    GradedFreePolyComplex.HomotopyEquiv
      (braidAnnularDeformedComplex (r2Word i ε v) K) (r2C1 K i ε v) := by
  classical
  let C0 := braidAnnularDeformedComplex (r2Word i ε v) K
  let e1 := r2E1 K i ε v
  let φ1 := r2Phi1 i ε v
  have hdBR1 :
      C0.elimBlockMat e1 GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR = 0 := by
    apply Matrix.ext; intro b r
    exact r2_d_R1_to_B1_zero i ε v b.val b.property r.val r.property.left r.property.right
  have heq := gaussianElimOfSignedEquiv C0 e1 φ1 (fun _ => 1) (fun _ => rfl)
    (r2Step1_dBA K i ε v) (fun a => (r2Step1_deg K i ε v a).left)
    (fun a => (r2Step1_deg K i ε v a).right.left)
    (fun a => (r2Step1_deg K i ε v a).right.right)
  refine heq.trans (GradedFreePolyComplex.isoOfSignedBasisEquiv (Equiv.refl (r2R1 i ε v))
    (fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).toHomotopyEquiv
  intro r₂ r₁
  -- unfold Schur complement differential in eliminated complex
  change (r2C1 K i ε v).d r₂ r₁ =
    ((1 * 1 : ℤ) : K[X]) * ((C0.elimBlockMat e1 GradedFreePolyComplex.elimInR
      GradedFreePolyComplex.elimInR -
      C0.elimBlockMat e1 GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
      signedEquivInvMat φ1 (fun _ => 1) *
      C0.elimBlockMat e1 GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR :
      Matrix (r2R1 i ε v) (r2R1 i ε v) K[X]) r₂ r₁)
  rw [hdBR1, Matrix.mul_zero, sub_zero]
  simp only [r2C1, GradedFreePolyComplex.elimBlockMat, e1, r2E1, C0, mul_one, Int.cast_one,
    one_mul, Equiv.coe_fn_symm_mk]
  rfl

/-! ### Step 2: cancelling `(H, H)` with `T` labelled `v_+` against `(H, V)` -/

/-- The block `A₂` of generators over `(H, H)` states, eliminated in Step 2. Being in `r2R1`,
they have the small circle `T` labelled `v_+`. -/
private abbrev r2pA2 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (r : r2R1 i ε v) : Prop :=
  r.val.fst (r2c₁ i ε v) = false ∧ r.val.fst (r2c₂ i ε v) = true

/-- The block `B₂` of generators over `(H, V)` states, eliminated in Step 2. -/
private abbrev r2pB2 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (r : r2R1 i ε v) : Prop :=
  r.val.fst (r2c₁ i ε v) = false ∧ r.val.fst (r2c₂ i ε v) = false

private abbrev r2A2 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : Type :=
  {r : r2R1 i ε v // r2pA2 i ε v r}

private abbrev r2B2 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) : Type :=
  {r : r2R1 i ε v // r2pB2 i ε v r}

/-- The small circle `T` is labelled `v_+` in every generator of `A₂`. -/
private theorem r2A2_lT {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (a : r2A2 i ε v) :
    a.val.val.snd (.inl ⟦(r2Word i ε v).closure.crossing 0 2⟧) = false := by
  rcases a with ⟨⟨⟨s, l⟩, _, hnotB1⟩, hs1, hs2⟩
  dsimp only [r2pA2] at hs1 hs2
  cases h : l (.inl ⟦(r2Word i ε v).closure.crossing 0 2⟧) with
  | false => exact h
  | true => exact (hnotB1 ⟨hs1, hs2, h⟩).elim

/-- The generators of `C₁`, divided into the blocks `A₂`, `B₂` and the generators over `(V, V)`
states. -/
private def r2E2 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2C1 K i ε v).Basis ≃ (r2A2 i ε v ⊕ r2B2 i ε v) ⊕ r2R2 i ε v := by
  classical
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  exact
    { toFun := fun r =>
        if hA : r2pA2 i ε v r then .inl (.inl ⟨r, hA⟩)
        else if hB : r2pB2 i ε v r then .inl (.inr ⟨r, hB⟩)
        else .inr ⟨r.val, by
          cases h1 : r.val.fst c₁ <;> cases h2 : r.val.fst c₂
          · exact (hB ⟨h1, h2⟩).elim
          · exact (hA ⟨h1, h2⟩).elim
          · exact ⟨rfl, rfl⟩
          · exact (r.property.left ⟨h1, h2⟩).elim⟩
      invFun := fun u => match u with
        | .inl (.inl a) => a.val
        | .inl (.inr b) => b.val
        | .inr r => ⟨r.val,
            fun h => by
              dsimp only [r2pA1] at h; rw [r.property.right] at h
              exact absurd h.right (by decide),
            fun h => by
              dsimp only [r2pB1] at h; rw [r.property.left] at h
              exact absurd h.left (by decide)⟩
      left_inv := fun r => by
        dsimp only
        by_cases hA : r2pA2 i ε v r
        · rw [dite_eq_left hA]
        · by_cases hB : r2pB2 i ε v r
          · rw [dite_eq_right hA, dite_eq_left hB]
          · rw [dite_eq_right hA, dite_eq_right hB]; rfl
      right_inv := fun u => by
        dsimp only
        rcases u with (⟨r, hA⟩ | ⟨r, hB⟩) | ⟨x, hx1, hx2⟩
        · rw [dite_eq_left hA]
        · have hnotA : ¬ r2pA2 i ε v r := fun h => by
            dsimp only [r2pA2, r2pB2] at h hB
            rw [h.right] at hB; exact absurd hB.right (by decide)
          rw [dite_eq_right hnotA, dite_eq_left hB]
        · have hnotA : ¬ r2pA2 i ε v ⟨x,
              fun h => by
                dsimp only [r2pA1] at h; rw [hx2] at h; exact absurd h.right (by decide),
              fun h => by
                dsimp only [r2pB1] at h; rw [hx1] at h; exact absurd h.left (by decide)⟩ :=
            fun h => by dsimp only [r2pA2] at h; rw [hx1] at h; exact absurd h.left (by decide)
          have hnotB : ¬ r2pB2 i ε v ⟨x,
              fun h => by
                dsimp only [r2pA1] at h; rw [hx2] at h; exact absurd h.right (by decide),
              fun h => by
                dsimp only [r2pB1] at h; rw [hx1] at h; exact absurd h.left (by decide)⟩ :=
            fun h => by dsimp only [r2pB2] at h; rw [hx1] at h; exact absurd h.left (by decide)
          rw [dite_eq_right hnotA, dite_eq_right hnotB] }

/-- The bijection `A₂ ≃ B₂` given by the merge at `c₂`: switch the coordinate at `c₂` to
`false`, forget the small circle `T` (labelled `v_+`) and keep the other labels. -/
private def r2Phi2 {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    r2A2 i ε v ≃ r2B2 i ε v := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  have hc12 : c₁ ≠ c₂ := r2c₁_ne_r2c₂ i ε v
  have hc2_01 : c₂ = 0 ∨ c₂ = 1 := r2c₂_eq_zero_or_one i ε v
  let toF (a : r2A2 i ε v) : r2B2 i ε v :=
    let s₂ := Function.update a.val.val.fst c₂ false
    have h1 : s₂ c₁ = false := by
      dsimp only [s₂]; rw [Function.update_of_ne hc12]; exact a.property.left
    have h2 : s₂ c₂ = false := Function.update_self _ _ _
    have hcard := r2_circlesAt_HH i ε v a.property.left a.property.right hc2_01
    let f := trivialCircleSaddleEquiv w.closure.toPDCode
      (fun k hk => (Function.update_of_ne hk _ _).symm)
      (by rw [Function.update_self, a.property.right]; decide) hcard
      (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v a.val.val.fst a.property.left a.property.right c₂ hc2_01)
    ⟨⟨⟨s₂, fun C => a.val.val.snd (f.symm C).val⟩,
      fun h => by have h1' : s₂ c₁ = true := h.left; rw [h1] at h1'; exact absurd h1' (by decide),
      fun h => by
        have h2' : s₂ c₂ = true := h.right.left; rw [h2] at h2'; exact absurd h2' (by decide)⟩,
      h1, h2⟩
  let invF (b : r2B2 i ε v) : r2A2 i ε v :=
    let s₁ := Function.update b.val.val.fst c₂ true
    have h1 : s₁ c₁ = false := by
      dsimp only [s₁]; rw [Function.update_of_ne hc12]; exact b.property.left
    have h2 : s₁ c₂ = true := Function.update_self _ _ _
    have hcard := r2_circlesAt_HH i ε v h1 h2 hc2_01
    let l₁ := liftTrivialLabel w.closure.toPDCode (fun k hk => Function.update_of_ne hk _ _)
      (by rw [h2, b.property.right]; decide) hcard (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v s₁ h1 h2 c₂ hc2_01) false b.val.val.snd
    ⟨⟨⟨s₁, l₁⟩,
      fun h => by have h1' : s₁ c₁ = true := h.left; rw [h1] at h1'; exact absurd h1' (by decide),
      fun h => by
        have hT := h.right.right; dsimp only [l₁] at hT; rw [liftTrivialLabel_self] at hT
        exact absurd hT (by decide)⟩, h1, h2⟩
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun a => by
        have hlT := r2A2_lT i ε v a
        rcases a with ⟨⟨⟨s, l⟩, hnotA1, hnotB1⟩, hs1, hs2⟩
        dsimp only [r2pA2] at hs1 hs2
        apply Subtype.ext; apply Subtype.ext
        have hupd : Function.update (Function.update s c₂ false) c₂ true = s := by
          funext k; by_cases hk : k = c₂ <;> simp [hk, c₂, hs2]
        refine Sigma.ext hupd ?_
        refine Function.hfunext (congrArg w.closure.toPDCode.ResolvedCircle hupd) fun _ _ hC => ?_
        apply heq_of_eq; dsimp only [invF, toF]
        exact r2_liftTrivialLabel_of_saddleEquiv_symm w.closure.toPDCode hupd hC
          (w.closure.crossing 0 2) _ _ _ _ _ _ _ _ false l hlT
      right_inv := fun ⟨⟨⟨s, l⟩, hnotA1, hnotB1⟩, hs1, hs2⟩ => by
        dsimp only [r2pB2] at hs1 hs2
        apply Subtype.ext; apply Subtype.ext
        have hupd : Function.update (Function.update s c₂ true) c₂ false = s := by
          funext k; by_cases hk : k = c₂ <;> simp [hk, c₂, hs2]
        refine Sigma.ext hupd ?_
        refine Function.hfunext (congrArg w.closure.toPDCode.ResolvedCircle hupd) fun _ _ hC => ?_
        apply heq_of_eq; dsimp only [toF, invF]
        exact r2_liftTrivialLabel_saddleEquiv_symm w.closure.toPDCode hupd hC _ _ _ _ _ _ false l }

/-- The sign of the edge of the cube at `c₂` out of a state that is `false` at `c₁`: the
crossing `c₁` lies below `c₂` exactly when `ε = 1`. -/
private theorem r2_neg_one_pow_card_false_lt_c₂ {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (s : Fin (r2Word i ε v).length → Bool) (hs1 : s (r2c₁ i ε v) = false) :
    (-1 : ℤ) ^ #{k : Fin (r2Word i ε v).length | s k = false ∧ k < r2c₂ i ε v} =
      if decide (ε = 1) then -1 else 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have hfilt : Finset.univ.filter
        (fun k : Fin (r2Word i 1 v).length => s k = false ∧ k < r2c₂ i 1 v) = {0} := by
      ext k
      have h0 : s 0 = false := hs1
      have hlt : k < r2c₂ i 1 v ↔ k = 0 := Fin.lt_one_iff k
      rw [Finset.mem_filter, Finset.mem_singleton, hlt]
      exact ⟨fun h => h.right.right, fun h => ⟨Finset.mem_univ _, by rw [h]; exact h0, h⟩⟩
    rw [hfilt, Finset.card_singleton]; rfl
  · have hfilt : Finset.univ.filter
        (fun k : Fin (r2Word i (-1) v).length => s k = false ∧ k < r2c₂ i (-1) v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ ⟨_, hlt⟩
      exact absurd hlt (Fin.not_lt_zero k)
    rw [hfilt, Finset.card_empty]; rfl

/-- The component of the differential of `C₁` from `A₂` to `B₂` is the permutation matrix of
`r2Phi2`, up to the sign `-1` if `ε = 1` and `1` otherwise. -/
private theorem r2Step2_dBA (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (b : r2B2 i ε v) (a : r2A2 i ε v) :
    (r2C1 K i ε v).d ((r2E2 K i ε v).symm (GradedFreePolyComplex.elimInB b))
      ((r2E2 K i ε v).symm (GradedFreePolyComplex.elimInA a)) =
      if r2Phi2 i ε v a = b then Polynomial.C (((if decide (ε = 1) then -1 else 1) : ℤ) : K)
      else 0 := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  have hc2_01 : c₂ = 0 ∨ c₂ = 1 := r2c₂_eq_zero_or_one i ε v
  have hl1T := r2A2_lT i ε v a
  rcases b with ⟨⟨⟨s₂, l₂⟩, hb_nA, hb_nB⟩, hs2_1, hs2_2⟩
  rcases a with ⟨⟨⟨s₁, l₁⟩, ha_nA, ha_nB⟩, hs1_1, hs1_2⟩
  dsimp only [r2pA2, r2pB2] at hs1_1 hs1_2 hs2_1 hs2_2 hl1T
  -- unfold r2E2.symm and r2C1.d
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
    ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = _
  by_cases hst : ∀ k, k ≠ c₂ → s₁ k = s₂ k
  · -- The states are joined by the edge at `c₂`, which merges the small circle.
    have hs1_eq : s₁ = Function.update s₂ c₂ true := by
      funext k; by_cases hk : k = c₂
      · subst hk; rw [Function.update_self, hs1_2]
      · rw [Function.update_of_ne hk, hst k hk]
    obtain ⟨hsm0, hsm1⟩ := r2_HH_smoothing i ε v s₁ hs1_1 hs1_2
    have hs := r2_circlesAt_HH i ε v hs1_1 hs1_2 hc2_01
    have htm := trivialMerge_d_entry (K := K) w.closure w.isPlanar_closure (braidAnnularCut w)
      hs1_2 hs2_2 hst hs (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v s₁ hs1_1 hs1_2 c₂ hc2_01)
      (r2Bigon_circleEssential_zero i ε v hsm0 hsm1) l₁ hl1T l₂
    have hsign : (-1 : ℤ) ^ #{k : Fin w.length | s₁ k = false ∧ k < c₂} =
        if decide (ε = 1) then -1 else 1 :=
      r2_neg_one_pow_card_false_lt_c₂ i ε v s₁ hs1_1
    rw [hsign] at htm; rw [htm]
    have hiff : (l₁ = liftTrivialLabel w.closure.toPDCode hst (by rw [hs1_2, hs2_2]; decide)
        hs (.inl ⟦w.closure.crossing 0 2⟧) (r2_T_at i ε v s₁ hs1_1 hs1_2 c₂ hc2_01) false l₂) ↔
        r2Phi2 i ε v ⟨⟨⟨s₁, l₁⟩, ha_nA, ha_nB⟩, hs1_1, hs1_2⟩ =
          ⟨⟨⟨s₂, l₂⟩, hb_nA, hb_nB⟩, hs2_1, hs2_2⟩ := by
      constructor
      · intro hl
        have hupd : Function.update s₂ c₂ true = s₁ := hs1_eq.symm
        have hinv : (r2Phi2 i ε v).symm ⟨⟨⟨s₂, l₂⟩, hb_nA, hb_nB⟩, hs2_1, hs2_2⟩ =
            ⟨⟨⟨s₁, l₁⟩, ha_nA, ha_nB⟩, hs1_1, hs1_2⟩ := by
          apply Subtype.ext; apply Subtype.ext; refine Sigma.ext hupd ?_
          subst hupd; exact heq_of_eq hl.symm
        rw [← hinv, Equiv.apply_symm_apply]
      · intro hφ
        have hinv := congrArg (r2Phi2 i ε v).symm hφ
        rw [Equiv.symm_apply_apply] at hinv
        have hσ := congrArg (fun x : r2A2 i ε v => x.val.val) hinv
        have hσ' := Sigma.mk.inj_iff.mp hσ
        have hupd : Function.update s₂ c₂ true = s₁ := hs1_eq.symm
        subst hupd; exact eq_of_heq hσ'.right
    simp only [hiff]
  · -- The states are not joined by an edge at `c₂`, so both sides vanish.
    have hne_φ : r2Phi2 i ε v ⟨⟨⟨s₁, l₁⟩, ha_nA, ha_nB⟩, hs1_1, hs1_2⟩ ≠
        ⟨⟨⟨s₂, l₂⟩, hb_nA, hb_nB⟩, hs2_1, hs2_2⟩ := by
      intro hφ
      have hs_eq : Function.update s₁ c₂ false = s₂ :=
        congrArg (fun x : r2B2 i ε v => x.val.val.fst) hφ
      exact hst fun k hk => by rw [← hs_eq, Function.update_of_ne hk]
    rw [ite_eq_right hne_φ]
    exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w (x₂ := ⟨s₂, l₂⟩) (x₁ := ⟨s₁, l₁⟩)
      (not_edge_of_ne_at (fun h => absurd (hs1_2.symm.trans (h.trans hs2_2)) (by decide)) hst)

/-- `r2Phi2` raises the homological degree by one and preserves the `q`- and `a`-degrees. -/
private theorem r2Step2_deg (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (a : r2A2 i ε v) :
    let C1 := r2C1 K i ε v
    let e2 := r2E2 K i ε v
    C1.hDeg (e2.symm (GradedFreePolyComplex.elimInB (r2Phi2 i ε v a))) =
      C1.hDeg (e2.symm (GradedFreePolyComplex.elimInA a)) + 1 ∧
    C1.qDeg (e2.symm (GradedFreePolyComplex.elimInB (r2Phi2 i ε v a))) =
      C1.qDeg (e2.symm (GradedFreePolyComplex.elimInA a)) ∧
    C1.aDeg (e2.symm (GradedFreePolyComplex.elimInB (r2Phi2 i ε v a))) =
      C1.aDeg (e2.symm (GradedFreePolyComplex.elimInA a)) := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  let c₂ := r2c₂ i ε v
  have hc12 : c₁ ≠ c₂ := r2c₁_ne_r2c₂ i ε v
  have hc2_01 : c₂ = 0 ∨ c₂ = 1 := r2c₂_eq_zero_or_one i ε v
  generalize hb : r2Phi2 i ε v a = b
  have ha_eq : a = (r2Phi2 i ε v).symm b := by rw [← hb, Equiv.symm_apply_apply]
  rcases b with ⟨⟨⟨s₂, l₂⟩, hb_nA, hb_nB⟩, hs2_1, hs2_2⟩
  dsimp only [r2pB2] at hs2_1 hs2_2
  let s₁ := Function.update s₂ c₂ true
  have hs1_1 : s₁ c₁ = false := by dsimp only [s₁]; rw [Function.update_of_ne hc12]; exact hs2_1
  have hs1_2 : s₁ c₂ = true := Function.update_self _ _ _
  have hs2_upd : Function.update s₁ c₂ false = s₂ := by
    funext k; by_cases hk : k = c₂ <;> simp [s₁, hk, c₂, hs2_2]
  obtain ⟨hsm0, hsm1⟩ := r2_HH_smoothing i ε v s₁ hs1_1 hs1_2
  have hcard_f : #{k : Fin w.length | s₂ k = false} = #{k : Fin w.length | s₁ k = false} + 1 := by
    rw [← hs2_upd]; exact r2_card_false_update_false hs1_2
  -- unfold C1 degrees on e2.symm to C0 degrees
  change (braidAnnularDeformedComplex w K).hDeg ⟨s₂, l₂⟩ =
      (braidAnnularDeformedComplex w K).hDeg a.val.val + 1 ∧
    (braidAnnularDeformedComplex w K).qDeg ⟨s₂, l₂⟩ =
      (braidAnnularDeformedComplex w K).qDeg a.val.val ∧
    (braidAnnularDeformedComplex w K).aDeg ⟨s₂, l₂⟩ =
      (braidAnnularDeformedComplex w K).aDeg a.val.val
  rw [ha_eq]
  refine ⟨?_, ?_, ?_⟩
  · -- unfold hDeg to stateCochainDegree
    change w.closure.stateCochainDegree s₂ = w.closure.stateCochainDegree s₁ + 1
    simp only [OrientedPDCode.stateCochainDegree_def, hcard_f]; push_cast; ring
  · -- unfold qDeg to enhancedQuantumDegree
    change w.closure.enhancedQuantumDegree ⟨s₂, l₂⟩ = w.closure.enhancedQuantumDegree ⟨s₁, _⟩
    simp only [OrientedPDCode.enhancedQuantumDegree_def]
    have hq_shift : w.closure.stateQuantumShift s₂ = w.closure.stateQuantumShift s₁ + 1 := by
      rw [← hs2_upd]; exact r2_stateQuantumShift_update_false w hs1_2
    rw [hq_shift, labelingQuantumDegree_liftTrivialLabel]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · exact (enhancedAnnularDegree_liftTrivialLabel (braidAnnularCut w)
      (fun k hk => Function.update_of_ne hk _ _) (by rw [hs1_2, hs2_2]; decide)
      (r2_circlesAt_HH i ε v hs1_1 hs1_2 hc2_01) (.inl ⟦w.closure.crossing 0 2⟧)
      (r2_T_at i ε v s₁ hs1_1 hs1_2 c₂ hc2_01)
      (r2Bigon_circleEssential_zero i ε v hsm0 hsm1) false l₂).symm

/-- There are no arrows from `A₂` to the generators over `(V, V)` states: an edge of the cube
never switches the coordinate at `c₁` from `false` to `true`. -/
private theorem r2Step2_dRA (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) :
    (r2C1 K i ε v).elimBlockMat (r2E2 K i ε v)
      GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA = 0 := by
  let w := r2Word i ε v
  let c₁ := r2c₁ i ε v
  apply Matrix.ext; intro r a
  refine braidAnnularDeformedComplex_d_eq_zero_of_not_edge w (x₂ := r.val) (x₁ := a.val.val) ?_
  rintro ⟨c, hc0, hc1, hstk⟩
  have hne : c ≠ c₁ := fun h => by rw [h, a.property.left] at hc0; exact absurd hc0 (by decide)
  have := hstk c₁ hne.symm
  rw [a.property.left, r.property.left] at this; exact absurd this (by decide)

/-- Step 2: Gaussian elimination in `C₁` of `A₂`, the generators over `(H, H)` states (with `T`
labelled `v_+`), against `B₂`, the generators over `(H, V)` states. The correction to the
differential of the remaining generators vanishes because there are no arrows out of `A₂` to
generators outside `B₂`. -/
private def r2Step2 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    GradedFreePolyComplex.HomotopyEquiv (r2C1 K i ε v) (r2C2 K i ε v) := by
  classical
  let C1 := r2C1 K i ε v
  let e2 := r2E2 K i ε v
  let φ2 := r2Phi2 i ε v
  let σ2_val : ℤ := if decide (ε = 1) then -1 else 1
  have hσ2_sq : σ2_val * σ2_val = 1 := by dsimp only [σ2_val]; cases decide (ε = 1) <;> decide
  have heq := gaussianElimOfSignedEquiv C1 e2 φ2 (fun _ => σ2_val) (fun _ => hσ2_sq)
    (r2Step2_dBA K i ε v) (fun a => (r2Step2_deg K i ε v a).left)
    (fun a => (r2Step2_deg K i ε v a).right.left)
    (fun a => (r2Step2_deg K i ε v a).right.right)
  refine heq.trans (GradedFreePolyComplex.isoOfSignedBasisEquiv (Equiv.refl (r2R2 i ε v))
    (fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).toHomotopyEquiv
  intro r₂ r₁
  -- unfold Schur complement differential in eliminated complex
  change (r2C2 K i ε v).d r₂ r₁ =
    ((1 * 1 : ℤ) : K[X]) * ((C1.elimBlockMat e2 GradedFreePolyComplex.elimInR
      GradedFreePolyComplex.elimInR -
      C1.elimBlockMat e2 GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
      signedEquivInvMat φ2 (fun _ => σ2_val) *
      C1.elimBlockMat e2 GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR :
      Matrix (r2R2 i ε v) (r2R2 i ε v) K[X]) r₂ r₁)
  rw [r2Step2_dRA, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  simp only [r2C2, r2C1, GradedFreePolyComplex.elimBlockMat, e2, r2E2, C1, mul_one, Int.cast_one,
    one_mul, Matrix.of_apply]
  rfl

/-! ### Step 3: the `(V, V)` block is the complex of `v` -/

private theorem r2ExtendVV_mem {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    r2ExtendVV (i := i) (ε := ε) s_v (r2c₁ i ε v) = true ∧
      r2ExtendVV (i := i) (ε := ε) s_v (r2c₂ i ε v) = false := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Every `(V, V)` state of `r2Word i ε v` is the extension of its restriction to the crossings
of `v`. -/
private theorem r2ExtendVV_eq {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin (r2Word i ε v).length → Bool)
    (hs1 : s (r2c₁ i ε v) = true) (hs2 : s (r2c₂ i ε v) = false) :
    r2ExtendVV (i := i) (ε := ε) (fun j => s j.succ.succ) = s := by
  funext k
  refine Fin.cases ?_ (Fin.cases ?_ (fun _ => rfl)) k
  · rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [r2ExtendVV, r2c₁] using hs1.symm
    · simpa [r2ExtendVV, r2c₂] using hs2.symm
  · have h1_succ : Fin.succ (0 : Fin (v.length + 1)) = (1 : Fin (r2Word i ε v).length) :=
      Fin.succ_zero_eq_one
    simp only [r2ExtendVV, Fin.cases_succ, Fin.cases_zero]
    rw [h1_succ]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [r2c₂] using hs2.symm
    · simpa [r2c₁] using hs1.symm

/-- The generators of the complex of `v` are the generators over `(V, V)` states of the complex
of `r2Word i ε v`: extend the state by `r2ExtendVV` and transport the labeling along
`r2VVResolvedCircleEquiv`. -/
private def r2E3 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (braidAnnularDeformedComplex v K).Basis ≃ (r2C2 K i ε v).Basis := by
  let w := r2Word i ε v
  exact
    { toFun := fun ⟨s_v, l_v⟩ =>
        ⟨⟨r2ExtendVV (i := i) (ε := ε) s_v, l_v ∘ (r2VVResolvedCircleEquiv i ε v s_v).symm⟩,
          r2ExtendVV_mem i ε v s_v⟩
      invFun := fun r =>
        let s_v : Fin v.length → Bool := fun j => r.val.fst j.succ.succ
        let heq : r2ExtendVV (i := i) (ε := ε) s_v = r.val.fst :=
          r2ExtendVV_eq i ε v r.val.fst r.property.left r.property.right
        ⟨s_v, fun C => r.val.snd (Equiv.cast (congrArg w.closure.toPDCode.ResolvedCircle heq)
          (r2VVResolvedCircleEquiv i ε v s_v C))⟩
      left_inv := fun ⟨s_v, l_v⟩ => by
        refine Sigma.ext rfl ?_
        apply heq_of_eq; funext C
        dsimp only [Function.comp_apply]
        congr 1; exact Equiv.symm_apply_apply _ _
      right_inv := fun r => by
        apply Subtype.ext
        let s_v : Fin v.length → Bool := fun j => r.val.fst j.succ.succ
        have heq : r2ExtendVV (i := i) (ε := ε) s_v = r.val.fst :=
          r2ExtendVV_eq i ε v r.val.fst r.property.left r.property.right
        refine Sigma.ext heq ?_
        refine Function.hfunext (congrArg w.closure.toPDCode.ResolvedCircle heq) fun C₁ C₂ hC => ?_
        apply heq_of_eq
        dsimp only [Function.comp_apply]
        rw [Equiv.apply_symm_apply]
        have hcast : ∀ {sa sb : Fin w.length → Bool} (h : sa = sb)
            {Ca : w.closure.toPDCode.ResolvedCircle sa} {Cb : w.closure.toPDCode.ResolvedCircle sb},
            HEq Ca Cb → Equiv.cast (congrArg w.closure.toPDCode.ResolvedCircle h) Ca = Cb := by
          intro sa sb h Ca Cb hCab; subst h; exact eq_of_heq hCab
        exact congrArg r.val.snd (hcast heq hC) }

/-- The inverse pair adds one positive crossing. -/
private theorem r2Word_positiveCrossingCount {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2Word i ε v).closure.positiveCrossingCount = v.closure.positiveCrossingCount + 1 := by
  let w := r2Word i ε v
  rw [OrientedPDCode.positiveCrossingCount_def, OrientedPDCode.positiveCrossingCount_def]
  have hsplit : (Finset.univ.filter fun k : Fin w.length => w.closure.crossingSign k = 1).card =
      (if w.closure.crossingSign 0 = 1 then 1 else 0) +
      (if w.closure.crossingSign 1 = 1 then 1 else 0) +
      (Finset.univ.filter fun j : Fin v.length => v.closure.crossingSign j = 1).card := by
    rw [Finset.card_filter, Finset.card_filter]
    -- unfold w.length = v.length + 1 + 1 to split the Fin sum
    change (∑ k : Fin (v.length + 1 + 1), _) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h1s : (Fin.succ (0 : Fin (v.length + 1)) : Fin w.length) = 1 := Fin.succ_zero_eq_one
    rw [h1s]
    have hrest : ∀ j : Fin v.length,
        w.closure.crossingSign j.succ.succ = v.closure.crossingSign j := fun j => by
      rw [BraidWord.crossingSign_closure, BraidWord.crossingSign_closure]; rfl
    simp only [hrest]; ring
  rw [hsplit, BraidWord.crossingSign_closure, BraidWord.crossingSign_closure]
  have h0s : w[(0 : Fin w.length).val].snd = ε := rfl
  have h1s : w[(1 : Fin w.length).val].snd = -ε := rfl
  rw [h0s, h1s]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num <;> omega

/-- The inverse pair adds one negative crossing. -/
private theorem r2Word_negativeCrossingCount {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    (r2Word i ε v).closure.negativeCrossingCount = v.closure.negativeCrossingCount + 1 := by
  have hpos := r2Word_positiveCrossingCount i ε v
  have htot_w := (r2Word i ε v).closure.positiveCrossingCount_add_negativeCrossingCount
  have htot_v := v.closure.positiveCrossingCount_add_negativeCrossingCount
  have hlen : (r2Word i ε v).length = v.length + 2 := rfl
  omega

/-- The `(V, V)` extension of a state has one more `false` coordinate. -/
private theorem r2ExtendVV_card_false {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s_v : Fin v.length → Bool) :
    #{k : Fin (r2Word i ε v).length | r2ExtendVV (i := i) (ε := ε) s_v k = false} =
      #{j : Fin v.length | s_v j = false} + 1 := by
  rw [Finset.card_filter]
  -- unfold (r2Word i ε v).length = v.length + 1 + 1 to split the Fin sum
  change (∑ k : Fin (v.length + 1 + 1), _) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [r2ExtendVV, Fin.cases_zero, Fin.cases_succ]
  have hsum_v : (∑ j : Fin v.length, if s_v j = false then 1 else 0) =
      #{j : Fin v.length | s_v j = false} := (Finset.card_filter _ _).symm
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [decide_true, Bool.true_eq_false, ↓reduceIte, Bool.not_true, zero_add, add_comm]
    exact congrArg (1 + ·) (by convert hsum_v; rfl)
  · simp only [neg_units_ne_self, decide_false, ↓reduceIte, Bool.not_false, Bool.true_eq_false,
      zero_add, add_comm]
    exact congrArg (1 + ·) (by convert hsum_v; rfl)

/-- `r2E3` preserves the tridegree `(s, q, a)`. -/
private theorem r2Step3_deg (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ)
    (v : BraidWord n) (x : (braidAnnularDeformedComplex v K).Basis) :
    (r2C2 K i ε v).hDeg (r2E3 K i ε v x) = (braidAnnularDeformedComplex v K).hDeg x ∧
    (r2C2 K i ε v).qDeg (r2E3 K i ε v x) = (braidAnnularDeformedComplex v K).qDeg x ∧
    (r2C2 K i ε v).aDeg (r2E3 K i ε v x) = (braidAnnularDeformedComplex v K).aDeg x := by
  let w := r2Word i ε v
  rcases x with ⟨s_v, l_v⟩
  refine ⟨?_, ?_, ?_⟩
  · -- unfold hDeg to stateCochainDegree
    change w.closure.stateCochainDegree (r2ExtendVV (i := i) (ε := ε) s_v) =
      v.closure.stateCochainDegree s_v
    simp only [OrientedPDCode.stateCochainDegree_def, w, r2Word_negativeCrossingCount,
      r2ExtendVV_card_false]
    push_cast; ring
  · -- unfold qDeg to enhancedQuantumDegree
    change w.closure.enhancedQuantumDegree
        ⟨r2ExtendVV (i := i) (ε := ε) s_v, l_v ∘ (r2VVResolvedCircleEquiv i ε v s_v).symm⟩ =
      v.closure.enhancedQuantumDegree ⟨s_v, l_v⟩
    simp only [OrientedPDCode.enhancedQuantumDegree_def]
    have hqLab : Khovanov.labelingQuantumDegree _
        (l_v ∘ (r2VVResolvedCircleEquiv i ε v s_v).symm) =
        Khovanov.labelingQuantumDegree _ l_v := by
      rw [Khovanov.labelingQuantumDegree_def, Khovanov.labelingQuantumDegree_def]
      exact (Fintype.sum_equiv (r2VVResolvedCircleEquiv i ε v s_v) _ _ fun _ => by simp).symm
    have hq_shift : w.closure.stateQuantumShift (r2ExtendVV (i := i) (ε := ε) s_v) =
        v.closure.stateQuantumShift s_v := by
      obtain ⟨S, hS⟩ := PDCode.cubeState_bijective.surjective s_v
      obtain ⟨Sw, hSw⟩ := PDCode.cubeState_bijective.surjective (r2ExtendVV (i := i) (ε := ε) s_v)
      have hcard_Sw : #Sw = #S + 1 := by
        have h1 : #Sw = #{k : Fin w.length | r2ExtendVV (i := i) (ε := ε) s_v k = false} := by
          rw [← hSw]; congr 1; ext k; simp [PDCode.cubeState_apply]
        have h2 : #S = #{j : Fin v.length | s_v j = false} := by
          rw [← hS]; congr 1; ext j; simp [PDCode.cubeState_apply]
        rw [h1, h2, r2ExtendVV_card_false]
      rw [← hSw, ← hS, OrientedPDCode.stateQuantumShift_cubeState,
        OrientedPDCode.stateQuantumShift_cubeState, hcard_Sw,
        r2Word_positiveCrossingCount, r2Word_negativeCrossingCount]
      push_cast; ring
    rw [hqLab, hq_shift]
  · -- unfold aDeg to labelingAnnularDegree
    change (braidAnnularCut w).labelingAnnularDegree (r2ExtendVV (i := i) (ε := ε) s_v)
        (l_v ∘ (r2VVResolvedCircleEquiv i ε v s_v).symm) =
      (braidAnnularCut v).labelingAnnularDegree s_v l_v
    unfold AnnularCut.labelingAnnularDegree
    refine (Fintype.sum_equiv (r2VVResolvedCircleEquiv i ε v s_v) _ _ fun C => ?_).symm
    dsimp only [Function.comp_apply]
    rw [Equiv.symm_apply_apply, r2VVResolvedCircleEquiv_circleEssential]

/-- A crossing of `v` touches the same number of circles in a resolution of `v` and in its
`(V, V)` extension. -/
private theorem r2VV_card_circlesAt {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin v.length → Bool) (c : Fin v.length) :
    #((r2Word i ε v).closure.toPDCode.circlesAt (r2ExtendVV (i := i) (ε := ε) s) c.succ.succ) =
      #(v.closure.toPDCode.circlesAt s c) := by
  let w := r2Word i ε v
  rw [w.closure.toPDCode.circlesAt_eq_pair, v.closure.toPDCode.circlesAt_eq_pair]
  by_cases hEq : (⟦v.closure.crossing c 0⟧ : v.closure.toPDCode.CrossingCircle s) =
      ⟦v.closure.crossing c 2⟧
  · have hEq' : (⟦w.closure.crossing c.succ.succ 0⟧ :
        w.closure.toPDCode.CrossingCircle (r2ExtendVV (i := i) (ε := ε) s)) =
        ⟦w.closure.crossing c.succ.succ 2⟧ := by
      apply Sum.inl.inj
      rw [← r2VVResolvedCircleEquiv_inl_mk, ← r2VVResolvedCircleEquiv_inl_mk, hEq]
    rw [hEq, hEq']; simp
  · have hEq' : (⟦w.closure.crossing c.succ.succ 0⟧ :
        w.closure.toPDCode.CrossingCircle (r2ExtendVV (i := i) (ε := ε) s)) ≠
        ⟦w.closure.crossing c.succ.succ 2⟧ := fun h => by
      apply hEq; apply Sum.inl.inj
      apply (r2VVResolvedCircleEquiv i ε v s).injective
      rw [r2VVResolvedCircleEquiv_inl_mk, r2VVResolvedCircleEquiv_inl_mk]
      exact congrArg Sum.inl h
    rw [Finset.card_pair hEq, Finset.card_pair hEq']

/-- Below a crossing of `v`, the `(V, V)` extension of a state has one more `false` coordinate
than the state itself. So the edge signs of the two cubes differ by `-1`. -/
private theorem r2ExtendVV_card_false_lt {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    (s : Fin v.length → Bool) (c : Fin v.length) :
    #{k : Fin (r2Word i ε v).length |
        r2ExtendVV (i := i) (ε := ε) s k = false ∧ k < c.succ.succ} =
      #{j : Fin v.length | s j = false ∧ j < c} + 1 := by
  rw [Finset.card_filter, Finset.card_filter]
  -- unfold (r2Word i ε v).length = v.length + 1 + 1 to split the Fin sum
  change (∑ k : Fin (v.length + 1 + 1), _) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hlt0 : (0 : Fin (r2Word i ε v).length) < c.succ.succ := Fin.lt_def.mpr (by simp)
  have hlt1 : Fin.succ (0 : Fin (v.length + 1)) < c.succ.succ := Fin.lt_def.mpr (by simp)
  have hltj : ∀ j : Fin v.length, (j.succ.succ < c.succ.succ) ↔ (j < c) := fun j =>
    Fin.succ_lt_succ_iff.trans Fin.succ_lt_succ_iff
  simp only [r2ExtendVV, Fin.cases_zero, Fin.cases_succ, hlt0, hlt1, hltj, and_true]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [add_comm]

/-- The `(V, V)` extensions of two states of `v` are joined by an edge of the cube only if the
two states are. -/
private theorem r2ExtendVV_not_edge {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n)
    {s₁ s₂ : Fin v.length → Bool}
    (hedge : ¬ ∃ c : Fin v.length, s₁ c = true ∧ s₂ c = false ∧ ∀ j, j ≠ c → s₁ j = s₂ j) :
    ¬ ∃ k : Fin (r2Word i ε v).length, r2ExtendVV (i := i) (ε := ε) s₁ k = true ∧
      r2ExtendVV (i := i) (ε := ε) s₂ k = false ∧
      ∀ m, m ≠ k → r2ExtendVV (i := i) (ε := ε) s₁ m = r2ExtendVV (i := i) (ε := ε) s₂ m := by
  rintro ⟨k, hk0, hk1, hstk⟩
  refine Fin.cases (fun hk0 hk1 _ => ?_)
    (Fin.cases (fun hk0 hk1 _ => ?_) (fun j hk0 hk1 hstk => ?_)) k hk0 hk1 hstk
  · -- unfold `r2ExtendVV` at 0
    change decide (ε = 1) = true at hk0; change decide (ε = 1) = false at hk1
    rw [hk0] at hk1; exact absurd hk1 (by decide)
  · -- unfold `r2ExtendVV` at 1
    change (!decide (ε = 1)) = true at hk0; change (!decide (ε = 1)) = false at hk1
    rw [hk0] at hk1; exact absurd hk1 (by decide)
  · exact hedge ⟨j, hk0, hk1, fun m hm => hstk m.succ.succ (fun h => hm
      (Fin.succ_injective _ (Fin.succ_injective _ h)))⟩

/-- The matrix entries of the Khovanov differential between `(V, V)` generators of
`r2Word i ε v` are those of `v`, up to the sign `(-1) ^ #{j | s j = false}` at each end. The edge
maps agree because `r2VVResolvedCircleEquiv` commutes with the saddles, and the signs account
for the extra `false` coordinate below every crossing of `v`. -/
private theorem r2Step3_khovanovMatrix (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1))
    (ε : ℤˣ) (v : BraidWord n) (s₂ s₁ : Fin v.length → Bool)
    (l₂ : v.closure.toPDCode.ResolvedCircle s₂ → Bool)
    (l₁ : v.closure.toPDCode.ResolvedCircle s₁ → Bool) :
    khovanovMatrix (r2Word i ε v).closure (r2Word i ε v).isPlanar_closure K
      ⟨r2ExtendVV (i := i) (ε := ε) s₂, l₂ ∘ (r2VVResolvedCircleEquiv i ε v s₂).symm⟩
      ⟨r2ExtendVV (i := i) (ε := ε) s₁, l₁ ∘ (r2VVResolvedCircleEquiv i ε v s₁).symm⟩ =
      ((((-1 : ℤ) ^ #{j : Fin v.length | s₂ j = false} *
          (-1 : ℤ) ^ #{j : Fin v.length | s₁ j = false} : ℤ)) : K) *
        khovanovMatrix v.closure v.isPlanar_closure K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ := by
  let w := r2Word i ε v
  let sw₁ := r2ExtendVV (i := i) (ε := ε) s₁
  let sw₂ := r2ExtendVV (i := i) (ε := ε) s₂
  -- align goal with local abbreviations w, sw₁, sw₂
  change khovanovMatrix w.closure w.isPlanar_closure K
      ⟨sw₂, l₂ ∘ (r2VVResolvedCircleEquiv i ε v s₂).symm⟩
      ⟨sw₁, l₁ ∘ (r2VVResolvedCircleEquiv i ε v s₁).symm⟩ = _
  by_cases hedge : ∃ c : Fin v.length, s₁ c = true ∧ s₂ c = false ∧ ∀ j, j ≠ c → s₁ j = s₂ j
  · rcases hedge with ⟨c, hc0, hc1, hst⟩
    have hst_w : ∀ k : Fin w.length, k ≠ c.succ.succ → sw₁ k = sw₂ k := by
      intro k hk
      refine Fin.cases (fun _ => rfl) (Fin.cases (fun _ => rfl) (fun j hj => ?_)) k hk
      exact hst j (fun h => hj (by rw [h]))
    rw [khovanovMatrix_apply_edge w.closure w.isPlanar_closure K _ _ hc0 hc1 hst_w,
      khovanovMatrix_apply_edge v.closure v.isPlanar_closure K l₁ l₂ hc0 hc1 hst]
    -- The edge maps of the two cubes have the same matrix entries.
    have hentry := resolutionEdgeMap_entry_congr (K := K) hst (by rw [hc0, hc1]; decide)
      (v.isPlanar_closure.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst
        (by rw [hc0, hc1]; decide))
      hst_w (by change s₁ c ≠ s₂ c; rw [hc0, hc1]; decide) -- unfold sw₁, sw₂ at c.succ.succ
      (w.isPlanar_closure.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst_w
        (by change s₁ c ≠ s₂ c; rw [hc0, hc1]; decide)) -- unfold sw₁, sw₂ at c.succ.succ
      (r2VVResolvedCircleEquiv i ε v s₁) (r2VVResolvedCircleEquiv i ε v s₂)
      (by rw [r2VV_card_circlesAt])
      (fun hs₁ => ⟨Or.inl ⟨r2VVResolvedCircleEquiv_inl_mk i ε v s₁ c 0,
        r2VVResolvedCircleEquiv_inl_mk i ε v s₁ c 2⟩,
        r2VVResolvedCircleEquiv_inl_mk i ε v s₂ c 0,
        fun C _ _ => r2VVResolvedCircleEquiv_saddle i ε v hst _ _ C⟩)
      (fun ht₁ => ⟨Or.inl ⟨r2VVResolvedCircleEquiv_inl_mk i ε v s₂ c 0,
        r2VVResolvedCircleEquiv_inl_mk i ε v s₂ c 2⟩,
        r2VVResolvedCircleEquiv_inl_mk i ε v s₁ c 0,
        fun C _ _ => r2VVResolvedCircleEquiv_saddle i ε v (fun j hj => (hst j hj).symm) _ _ C⟩)
      (l₁ ∘ (r2VVResolvedCircleEquiv i ε v s₁).symm)
      (l₂ ∘ (r2VVResolvedCircleEquiv i ε v s₂).symm)
    have hl1 : (l₁ ∘ (r2VVResolvedCircleEquiv i ε v s₁).symm) ∘
        r2VVResolvedCircleEquiv i ε v s₁ = l₁ := by funext C; simp
    have hl2 : (l₂ ∘ (r2VVResolvedCircleEquiv i ε v s₂).symm) ∘
        r2VVResolvedCircleEquiv i ε v s₂ = l₂ := by funext C; simp
    rw [hl1, hl2] at hentry; rw [← hentry]
    -- The edge signs of the two cubes differ by `-1`, which is the product of the two signs
    -- in the statement.
    have hcnt_w : #{k : Fin w.length | sw₁ k = false ∧ k < c.succ.succ} =
        #{j : Fin v.length | s₁ j = false ∧ j < c} + 1 := r2ExtendVV_card_false_lt i ε v s₁ c
    have hcard_s2 : #{j : Fin v.length | s₂ j = false} =
        #{j : Fin v.length | s₁ j = false} + 1 := by
      have hs2_upd : Function.update s₁ c false = s₂ := by
        funext j; by_cases hj : j = c
        · subst hj; rw [Function.update_self, hc1]
        · rw [Function.update_of_ne hj, hst j hj]
      rw [← hs2_upd]; exact r2_card_false_update_false hc0
    have hsign_eq : ((-1 : ℤ) ^ #{k : Fin w.length | sw₁ k = false ∧ k < c.succ.succ}) =
        ((-1 : ℤ) ^ #{j : Fin v.length | s₂ j = false} *
          (-1 : ℤ) ^ #{j : Fin v.length | s₁ j = false}) *
          ((-1 : ℤ) ^ #{j : Fin v.length | s₁ j = false ∧ j < c}) := by
      rw [hcnt_w, hcard_s2, pow_succ, pow_succ]
      have hsq : (-1 : ℤ) ^ (#{j : Fin v.length | s₁ j = false} * 2) = 1 := by
        rw [mul_comm, pow_mul]; norm_num
      ring_nf; rw [hsq]; ring
    rw [hsign_eq, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  · rw [khovanovMatrix_eq_zero_of_not_edge w.closure w.isPlanar_closure K _ _
        (r2ExtendVV_not_edge i ε v hedge),
      khovanovMatrix_eq_zero_of_not_edge v.closure v.isPlanar_closure K _ _ hedge, mul_zero]

/-- Step 3: the complex of `v` is isomorphic to the `(V, V)` block `C₂`, by `r2E3` on generators
with the generators over a state `s` multiplied by `(-1) ^ #{j | s j = false}`. -/
private def r2Step3 (K : Type) [CommRing K] {n : ℕ} (i : Fin (n - 1)) (ε : ℤˣ) (v : BraidWord n) :
    GradedFreePolyComplex.Iso (braidAnnularDeformedComplex v K) (r2C2 K i ε v) := by
  classical
  let w := r2Word i ε v
  let e3 := r2E3 K i ε v
  let σ3 : (braidAnnularDeformedComplex v K).Basis → ℤ :=
    fun x => (-1 : ℤ) ^ #{j : Fin v.length | x.fst j = false}
  have hσ3_sq : ∀ x, σ3 x * σ3 x = 1 := fun x => by
    dsimp only [σ3]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  refine GradedFreePolyComplex.isoOfSignedBasisEquiv e3 σ3 hσ3_sq
    (fun x => (r2Step3_deg K i ε v x).left)
    (fun x => (r2Step3_deg K i ε v x).right.left)
    (fun x => (r2Step3_deg K i ε v x).right.right) ?_
  rintro ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  let sw₁ := r2ExtendVV (i := i) (ε := ε) s₁
  let sw₂ := r2ExtendVV (i := i) (ε := ε) s₂
  -- unfold r2C2.d and braidAnnularDeformedComplex.d to annularDeformedComplex.d
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
      ⟨sw₂, l₂ ∘ (r2VVResolvedCircleEquiv i ε v s₂).symm⟩
      ⟨sw₁, l₁ ∘ (r2VVResolvedCircleEquiv i ε v s₁).symm⟩ =
    ((σ3 ⟨s₂, l₂⟩ * σ3 ⟨s₁, l₁⟩ : ℤ) : K[X]) *
      (annularDeformedComplex v.closure v.isPlanar_closure K (braidAnnularCut v)).d
        ⟨s₂, l₂⟩ ⟨s₁, l₁⟩
  have hkh := r2Step3_khovanovMatrix K i ε v s₂ s₁ l₂ l₁
  rw [annularDeformedComplex_d_apply, annularDeformedComplex_d_apply]
  have ha1 : (braidAnnularCut w).enhancedAnnularDegree (e3 ⟨s₁, l₁⟩).val =
      (braidAnnularCut v).enhancedAnnularDegree ⟨s₁, l₁⟩ :=
    (r2Step3_deg K i ε v ⟨s₁, l₁⟩).right.right
  have ha2 : (braidAnnularCut w).enhancedAnnularDegree (e3 ⟨s₂, l₂⟩).val =
      (braidAnnularCut v).enhancedAnnularDegree ⟨s₂, l₂⟩ :=
    (r2Step3_deg K i ε v ⟨s₂, l₂⟩).right.right
  -- rewrite annular degree predicates via e3.val
  change Polynomial.C (if (braidAnnularCut w).enhancedAnnularDegree (e3 ⟨s₂, l₂⟩).val =
      (braidAnnularCut w).enhancedAnnularDegree (e3 ⟨s₁, l₁⟩).val then _ else 0) +
    Polynomial.X * Polynomial.C (if (braidAnnularCut w).enhancedAnnularDegree (e3 ⟨s₂, l₂⟩).val =
      (braidAnnularCut w).enhancedAnnularDegree (e3 ⟨s₁, l₁⟩).val - 2 then _ else 0) = _
  rw [ha1, ha2, hkh]
  split_ifs <;> simp [σ3, Polynomial.C_mul] <;> ring

/-- Free cancellation, the Reidemeister II move for closed braids (part of Lemma 1.1): inserting
an inverse pair of crossings `(i, ε) :: (i, -ε)` at the bottom of a braid word `v` does not
change `braidAnnularDeformedComplex` up to triply graded homotopy equivalence. The equivalence
is the composite of two Gaussian eliminations, which cancel the generators over the `(V, H)`,
`(H, H)` and `(H, V)` resolutions of the pair, with the identification of the generators over
the `(V, V)` resolutions with the generators of the complex of `v`. -/
def braidAnnularDeformedComplexFreeCancelHomotopyEquiv {n : ℕ} (i : Fin (n - 1))
    (ε : ℤˣ) (v : BraidWord n) :
    GradedFreePolyComplex.HomotopyEquiv
      (braidAnnularDeformedComplex ((i, ε) :: (i, -ε) :: v) K)
      (braidAnnularDeformedComplex v K) :=
  (r2Step1 K i ε v).trans ((r2Step2 K i ε v).trans (r2Step3 K i ε v).symm.toHomotopyEquiv)

end FreeCancel

end Papers.arxiv_1505_04484
