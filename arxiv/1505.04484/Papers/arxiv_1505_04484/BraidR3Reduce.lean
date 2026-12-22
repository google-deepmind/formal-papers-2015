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

public import Papers.arxiv_1505_04484.BraidR3Circles
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge

/-!
# The braid relation: cancelling the resolutions that contain a small circle

Let `w` be a braid word that begins with the three crossings of one side of the braid relation
`σ_i σ_j σ_i = σ_j σ_i σ_j`, `j = i + 1`. This module simplifies the complex
`braidAnnularDeformedComplex w K` of Section 1 by two Gaussian eliminations. `BraidR3.lean` then
compares the simplified complexes of the two sides, which proves the Reidemeister III case of the
invariance statement in Lemma 1.1 for closed braids. The argument is Bar-Natan's proof of
Reidemeister III invariance, carried out for the differential `d_Kh^0 + β d_Kh^{-2}`.

## The argument

The cube of resolutions over the three crossings has eight vertices. We write a vertex as a
triple such as `(f, t, f)`, recording the Boolean resolution of the crossings `0`, `1`, `2`; the
differential goes from `t` to `f`. When the three crossings are positive, the resolution
`(f, t, f)` contains a small circle `T` that meets only these three crossings, so `T` is trivial
in the annulus. The structure `R3BigonSpec` records exactly this, so that both sides of the braid
relation (`r3BigonSpecL`, `r3BigonSpecR`) are treated at once. Delooping is implicit in the basis
of enhanced states: the states over `(f, t, f)` are sorted by the label of `T`.

1. The edge `(f, t, t) → (f, t, f)` splits off `T`. It maps the states over `(f, t, t)`
   bijectively, with coefficient `±1`, onto the states over `(f, t, f)` in which `T` is labelled
   `v_-`. Cancelling these two families adds one induced (Schur complement) component to the
   differential: a state over `(t, t, f)` now also maps to the targets of the state over
   `(f, t, t)` that has the same image in `(f, t, f)`. This state is `r3Transport42`.
2. The edge `(f, t, f) → (f, f, f)` merges `T` into another circle. It maps the remaining states
   over `(f, t, f)`, in which `T` is labelled `v_+`, bijectively onto the states over
   `(f, f, f)`. No differential leaves these states towards the surviving ones, so this
   cancellation does not change the differential.

Five vertices survive: `(t, t, t)`, `(t, f, t)`, `(t, t, f)`, `(t, f, f)` and `(f, f, t)`.

## Main definitions and results

* `R3BigonSpec`, `r3BigonSpecL`, `r3BigonSpecR`: the hypotheses on the small circle `T`, and
  their verification for the two sides of the braid relation.
* `r3Transport42Equiv`, `r3Transport42`: the identification of the circles, and of the enhanced
  states, of the resolutions `(t, t, f)` and `(f, t, t)`.
* `r3PosSurv`, `r3PosR2`, `r3PosDiff`: the surviving enhanced states and the differential of the
  reduced complex.
* `r3PosReduceBundle`: the reduced complex, with its homotopy equivalence to
  `braidAnnularDeformedComplex w K`.
* `annularDeformedComplex_d_eq_of_circleEquiv`: two entries of the differential, possibly for
  different diagrams, agree up to a sign as soon as the circles of the two source resolutions and
  of the two target resolutions are matched compatibly with the saddles.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

section R3BigonSpecification

/-- A braid word whose first three crossings all have `overPair = bV` and bound a small circle
`T`, trivial in the annulus, in the resolution that smooths them as `(H, V, H)`. The circle is
given by its set `bigonSet` of half-edges and is represented by the half-edge `(0, 2)`. -/
structure R3BigonSpec {n : ℕ} (w : BraidWord n) [NeZero w.length] (bV : Bool) where
  /-- The word has at least three crossings. -/
  hw : 3 ≤ w.length
  /-- Crossing `0` has `overPair = bV`. -/
  h0 : w.closure.overPair 0 = bV
  /-- Crossing `1` has `overPair = bV`. -/
  h1 : w.closure.overPair 1 = bV
  /-- Crossing `2` has `overPair = bV`. -/
  h2 : w.closure.overPair 2 = bV
  /-- The 6 internal half-edges forming the trivial circle in the `(H, V, H)` smoothing. -/
  bigonSet : Finset (Fin (4 * w.length))
  /-- Characterization of the bigon circle in the `(H, V, H)` smoothing. -/
  hmem_iff : ∀ {s : Fin w.length → Bool},
    w.closure.toPDCode.smoothingChoice s 0 = false →
    w.closure.toPDCode.smoothingChoice s 1 = true →
    w.closure.toPDCode.smoothingChoice s 2 = false →
    ∀ h, (⟦h⟧ : w.closure.toPDCode.CrossingCircle s) = ⟦w.closure.crossing 0 2⟧ ↔ h ∈ bigonSet
  /-- The bigon circle is trivial in the annulus (`circleEssential = 0`). -/
  hess_zero : ∀ {s : Fin w.length → Bool},
    w.closure.toPDCode.smoothingChoice s 0 = false →
    w.closure.toPDCode.smoothingChoice s 1 = true →
    w.closure.toPDCode.smoothingChoice s 2 = false →
    (braidAnnularCut w).circleEssential s (.inl ⟦w.closure.crossing 0 2⟧) = 0
  /-- All three bottom crossings touch two distinct circles in the `(H, V, H)` smoothing. -/
  hcards_two : ∀ {s : Fin w.length → Bool},
    w.closure.toPDCode.smoothingChoice s 0 = false →
    w.closure.toPDCode.smoothingChoice s 1 = true →
    w.closure.toPDCode.smoothingChoice s 2 = false →
    #(w.closure.toPDCode.circlesAt s 0) = 2 ∧
    #(w.closure.toPDCode.circlesAt s 1) = 2 ∧
    #(w.closure.toPDCode.circlesAt s 2) = 2
  /-- Half-edge `(0, 2)` belongs to `bigonSet`. -/
  hT_in_0 : w.closure.crossing 0 2 ∈ bigonSet
  /-- Either `(1, 0)` or `(1, 2)` belongs to `bigonSet`. -/
  hT_in_1 : w.closure.crossing 1 0 ∈ bigonSet ∨ w.closure.crossing 1 2 ∈ bigonSet
  /-- Half-edge `(2, 0)` belongs to `bigonSet`. -/
  hT_in_2 : w.closure.crossing 2 0 ∈ bigonSet
  /-- Every half-edge at a crossing `k ≥ 3` lies outside `bigonSet`. -/
  hdisj : ∀ (k : Fin w.length) (sl : Fin 4), 3 ≤ k.val → w.closure.crossing k sl ∉ bigonSet

private lemma r3Spec_val_zero {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (_spec : R3BigonSpec w bV) :
    ((0 : Fin w.length) : ℕ) = 0 :=
  Fin.val_zero w.length

private lemma r3Spec_val_one {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) :
    ((1 : Fin w.length) : ℕ) = 1 := by
  have := spec.hw; change 1 % w.length = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma r3Spec_val_two {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) :
    ((2 : Fin w.length) : ℕ) = 2 := by
  have := spec.hw; change 2 % w.length = 2; exact Nat.mod_eq_of_lt (by omega)

private lemma r3Spec_ne_01 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) :
    (0 : Fin w.length) ≠ 1 := fun h => by
  have := congrArg Fin.val h; rw [r3Spec_val_zero spec, r3Spec_val_one spec] at this; omega

private lemma r3Spec_ne_02 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) :
    (0 : Fin w.length) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [r3Spec_val_zero spec, r3Spec_val_two spec] at this; omega

private lemma r3Spec_ne_12 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) :
    (1 : Fin w.length) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [r3Spec_val_one spec, r3Spec_val_two spec] at this; omega

private lemma r3Spec_lt_one_iff {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV)
    (k : Fin w.length) : k < (1 : Fin w.length) ↔ k = 0 := by
  rw [Fin.lt_def, r3Spec_val_one spec, Fin.ext_iff, r3Spec_val_zero spec]; omega

private lemma r3Spec_lt_two_iff {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV)
    (k : Fin w.length) : k < (2 : Fin w.length) ↔ k = 0 ∨ k = 1 := by
  rw [Fin.lt_def, r3Spec_val_two spec, Fin.ext_iff, Fin.ext_iff, r3Spec_val_zero spec,
    r3Spec_val_one spec]
  omega

/-- No crossing precedes the crossing `0`. -/
private lemma r3Spec_card_false_lt_zero {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) (s : Fin w.length → Bool) :
    #{k : Fin w.length | s k = false ∧ k < 0} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _ ⟨_, hlt⟩
  rw [Fin.lt_def, r3Spec_val_zero spec] at hlt; omega

/-- If the crossing `0` is resolved as `false`, one `false` crossing precedes the crossing `1`. -/
private lemma r3Spec_card_false_lt_one {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s : Fin w.length → Bool} (h0 : s 0 = false) :
    #{k : Fin w.length | s k = false ∧ k < 1} = 1 := by
  have hfilt : Finset.univ.filter (fun k : Fin w.length => s k = false ∧ k < 1) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      r3Spec_lt_one_iff spec]
    exact ⟨fun h => h.right, fun h => ⟨h ▸ h0, h⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- If the crossings `0` and `1` are resolved as `false` and `true`, one `false` crossing precedes
the crossing `2`. -/
private lemma r3Spec_card_false_lt_two {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s : Fin w.length → Bool} (h0 : s 0 = false) (h1 : s 1 = true) :
    #{k : Fin w.length | s k = false ∧ k < 2} = 1 := by
  have hfilt : Finset.univ.filter (fun k : Fin w.length => s k = false ∧ k < 2) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      r3Spec_lt_two_iff spec]
    constructor
    · rintro ⟨hkf, rfl | rfl⟩
      · rfl
      · rw [h1] at hkf; exact absurd hkf (by decide)
    · rintro rfl; exact ⟨h0, Or.inl rfl⟩
  rw [hfilt, Finset.card_singleton]

private lemma r3Spec_bigon_smoothing {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s : Fin w.length → Bool}
    (hs0 : s 0 = !bV) (hs1 : s 1 = bV) (hs2 : s 2 = !bV) :
    w.closure.toPDCode.smoothingChoice s 0 = false ∧
    w.closure.toPDCode.smoothingChoice s 1 = true ∧
    w.closure.toPDCode.smoothingChoice s 2 = false := by
  cases bV
  · exact ⟨by rw [PDCode.smoothingChoice_of_true _ hs0, spec.h0],
      by rw [PDCode.smoothingChoice_of_false _ hs1, spec.h1]; rfl,
      by rw [PDCode.smoothingChoice_of_true _ hs2, spec.h2]⟩
  · exact ⟨by rw [PDCode.smoothingChoice_of_false _ hs0, spec.h0]; rfl,
      by rw [PDCode.smoothingChoice_of_true _ hs1, spec.h1],
      by rw [PDCode.smoothingChoice_of_false _ hs2, spec.h2]; rfl⟩

private lemma r3Spec_hT_at_0 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (_spec : R3BigonSpec w bV) (s : Fin w.length → Bool) :
    ((.inl ⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.ResolvedCircle s) =
        .inl ⟦w.closure.crossing 0 0⟧ ∨
      (.inl ⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.ResolvedCircle s) =
        .inl ⟦w.closure.crossing 0 2⟧) :=
  Or.inr rfl

private lemma r3Spec_hT_at_1 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s : Fin w.length → Bool}
    (hs0 : s 0 = !bV) (hs1 : s 1 = bV) (hs2 : s 2 = !bV) :
    ((.inl ⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.ResolvedCircle s) =
        .inl ⟦w.closure.crossing 1 0⟧ ∨
      (.inl ⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.ResolvedCircle s) =
        .inl ⟦w.closure.crossing 1 2⟧) := by
  obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs0 hs1 hs2
  rcases spec.hT_in_1 with h | h
  · exact Or.inl (congrArg Sum.inl ((spec.hmem_iff hsm0 hsm1 hsm2 _).mpr h).symm)
  · exact Or.inr (congrArg Sum.inl ((spec.hmem_iff hsm0 hsm1 hsm2 _).mpr h).symm)

private lemma r3Spec_hT_at_2 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s : Fin w.length → Bool}
    (hs0 : s 0 = !bV) (hs1 : s 1 = bV) (hs2 : s 2 = !bV) :
    ((.inl ⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.ResolvedCircle s) =
        .inl ⟦w.closure.crossing 2 0⟧ ∨
      (.inl ⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.ResolvedCircle s) =
        .inl ⟦w.closure.crossing 2 2⟧) := by
  obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs0 hs1 hs2
  exact Or.inl (congrArg Sum.inl ((spec.hmem_iff hsm0 hsm1 hsm2 _).mpr spec.hT_in_2).symm)

/-- If the source and the target both have the small circle `T` (local resolution `(H, V, H)`) and
label it differently, the entry of the differential vanishes: an edge between two such
resolutions changes a crossing of `v`, away from `T`, and a saddle away from `T` preserves the
label of `T`. -/
private lemma r3Spec_d_bigon_label_ne_zero {K : Type} [CommRing K] {n : ℕ} {w : BraidWord n}
    [NeZero w.length] {bV : Bool} (spec : R3BigonSpec w bV)
    {x₁ x₂ : w.closure.toPDCode.EnhancedState}
    (h10 : x₁.fst 0 = !bV) (h11 : x₁.fst 1 = bV) (h12 : x₁.fst 2 = !bV)
    (h20 : x₂.fst 0 = !bV) (h21 : x₂.fst 1 = bV) (h22 : x₂.fst 2 = !bV)
    (hl : x₁.snd (.inl ⟦w.closure.crossing 0 2⟧) ≠ x₂.snd (.inl ⟦w.closure.crossing 0 2⟧)) :
    (braidAnnularDeformedComplex w K).d x₂ x₁ = 0 := by
  by_cases hedge : ∃ c : Fin w.length, x₁.fst c = true ∧ x₂.fst c = false ∧
      ∀ k, k ≠ c → x₁.fst k = x₂.fst k
  swap
  · exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w hedge
  obtain ⟨c, hc0, hc1, hst⟩ := hedge
  rcases x₁ with ⟨s₁, l₁⟩; rcases x₂ with ⟨s₂, l₂⟩
  dsimp only at h10 h11 h12 h20 h21 h22 hl hc0 hc1 hst
  -- The two resolutions agree at the three local crossings, so the edge is at a crossing of `v`.
  have hne : ∀ k, s₁ k = s₂ k → c ≠ k := fun k hk hck => by
    subst hck; rw [hc0, hc1] at hk; exact absurd hk (by decide)
  have hc3 : 3 ≤ c.val := by
    have h0 := Fin.val_ne_of_ne (hne 0 (h10.trans h20.symm))
    have h1 := Fin.val_ne_of_ne (hne 1 (h11.trans h21.symm))
    have h2 := Fin.val_ne_of_ne (hne 2 (h12.trans h22.symm))
    rw [r3Spec_val_zero spec] at h0; rw [r3Spec_val_one spec] at h1
    rw [r3Spec_val_two spec] at h2
    omega
  -- Hence `T` does not pass through the crossing `c`, in either resolution.
  have hdisj : ∀ {s : Fin w.length → Bool}, s 0 = !bV → s 1 = bV → s 2 = !bV → ∀ sl : Fin 4,
      (⟦w.closure.crossing 0 2⟧ : w.closure.toPDCode.CrossingCircle s) ≠
        ⟦w.closure.crossing c sl⟧ := fun hs0 hs1 hs2 sl heq => by
    obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs0 hs1 hs2
    exact spec.hdisj c sl hc3 ((spec.hmem_iff hsm0 hsm1 hsm2 _).mp heq.symm)
  have hkh := khovanovMatrix_eq_zero_of_fixed_circle_label_ne (K := K) w.closure
    w.isPlanar_closure hc0 hc1 hst l₁ l₂ (w.closure.crossing 0 2)
    (hdisj h10 h11 h12 0) (hdisj h10 h11 h12 2) (hdisj h20 h21 h22 0) (hdisj h20 h21 h22 2) hl
  -- Unfold `braidAnnularDeformedComplex`.
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
    ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0
  rw [annularDeformedComplex_d_apply, hkh]
  simp

/-- The word `r3WordL i j ε v` (the left side of the braid relation) satisfies `R3BigonSpec`. -/
def r3BigonSpecL {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    R3BigonSpec (r3WordL i j ε v) (decide (ε = 1)) where
  hw := by simp [r3WordL]
  h0 := by
    rw [BraidWord.overPair_closure]
    change decide ((r3WordL i j ε v)[0].snd = 1) = decide (ε = 1); rfl -- unfold crossing 0
  h1 := by rw [BraidWord.overPair_closure, r3_getElem_one]
  h2 := by rw [BraidWord.overPair_closure, r3_getElem_two]
  bigonSet := r3BigonSetL i j ε v
  hmem_iff := r3BigonL_mem_iff hij ε v
  hess_zero := r3BigonL_circleEssential_zero hij ε v
  hcards_two := r3BigonL_circlesAt_two hij ε v
  hT_in_0 := by simp [r3BigonSetL]
  hT_in_1 := Or.inr (by simp [r3BigonSetL])
  hT_in_2 := by simp [r3BigonSetL]
  hdisj := fun k sl hk hmem => by
    simp only [r3BigonSetL, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hcr := fun (c : Fin (r3WordL i j ε v).length) (sl' : Fin 4)
        (h : (r3WordL i j ε v).closure.crossing k sl = (r3WordL i j ε v).closure.crossing c sl') =>
      (Prod.mk.inj ((PDCode.crossingSlotEquiv _).injective
        (by simpa [BraidWord.crossing_closure] using h))).left
    rcases hmem with h | h | h | h | h | h <;> have := congrArg Fin.val (hcr _ _ h) <;>
      (first | rw [r3_val_zero] at this | rw [r3_val_one] at this | rw [r3_val_two] at this) <;>
      omega

/-- The word `r3WordR i j ε v` (the right side of the braid relation) satisfies `R3BigonSpec`. -/
def r3BigonSpecR {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    R3BigonSpec (r3WordR i j ε v) (decide (ε = 1)) where
  hw := by simp [r3WordR]
  h0 := by
    rw [BraidWord.overPair_closure]
    change decide ((r3WordR i j ε v)[0].snd = 1) = decide (ε = 1); rfl -- unfold crossing 0
  h1 := by rw [BraidWord.overPair_closure, r3_getElem_one]
  h2 := by rw [BraidWord.overPair_closure, r3_getElem_two]
  bigonSet := r3BigonSetR i j ε v
  hmem_iff := r3BigonR_mem_iff hij ε v
  hess_zero := r3BigonR_circleEssential_zero hij ε v
  hcards_two := r3BigonR_circlesAt_two hij ε v
  hT_in_0 := by simp [r3BigonSetR]
  hT_in_1 := Or.inl (by simp [r3BigonSetR])
  hT_in_2 := by simp [r3BigonSetR]
  hdisj := fun k sl hk hmem => by
    simp only [r3BigonSetR, Finset.mem_insert, Finset.mem_singleton] at hmem
    have hcr := fun (c : Fin (r3WordR i j ε v).length) (sl' : Fin 4)
        (h : (r3WordR i j ε v).closure.crossing k sl = (r3WordR i j ε v).closure.crossing c sl') =>
      (Prod.mk.inj ((PDCode.crossingSlotEquiv _).injective
        (by simpa [BraidWord.crossing_closure] using h))).left
    rcases hmem with h | h | h | h | h | h <;> have := congrArg Fin.val (hcr _ _ h) <;>
      (first | rw [r3_val_zero] at this | rw [r3_val_one] at this | rw [r3_val_two] at this) <;>
      omega

/-- The small circle of `r3BigonSpecL` consists of the half-edges `r3BigonSetL`. -/
theorem r3BigonSpecL_bigonSet {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3BigonSpecL hij ε v).bigonSet = r3BigonSetL i j ε v := by
  simp [r3BigonSpecL]

/-- The small circle of `r3BigonSpecR` consists of the half-edges `r3BigonSetR`. -/
theorem r3BigonSpecR_bigonSet {n : ℕ} {i j : Fin (n - 1)} (hij : (j : ℕ) = i + 1)
    (ε : ℤˣ) (v : BraidWord n) :
    (r3BigonSpecR hij ε v).bigonSet = r3BigonSetR i j ε v := by
  simp [r3BigonSpecR]

/-! ### Saddles at the small circle and the transport from `(t, t, f)` to `(f, t, t)` -/

/-- Changing one crossing from `true` to `false` adds one `false` crossing. -/
private lemma r3_card_false_update_false {n : ℕ} (s : Fin n → Bool) (c : Fin n)
    (hc : s c = true) :
    #{k : Fin n | Function.update s c false k = false} = #{k : Fin n | s k = false} + 1 := by
  have hins : Finset.univ.filter (fun k : Fin n => Function.update s c false k = false) =
      insert c (Finset.univ.filter (fun k : Fin n => s k = false)) := by
    ext k; by_cases hk : k = c <;> simp [hk]
  rw [hins, Finset.card_insert_of_notMem (by simp [hc])]

/-- An edge of the cube of resolutions raises the homological degree by one. -/
private lemma r3_stateCochainDegree_update_false {n : ℕ} (D : OrientedPDCode n)
    (s : Fin n → Bool) (c : Fin n) (hc : s c = true) :
    D.stateCochainDegree (Function.update s c false) = D.stateCochainDegree s + 1 := by
  simp only [OrientedPDCode.stateCochainDegree_def]
  rw [r3_card_false_update_false s c hc]; push_cast; ring

/-- An edge of the cube of resolutions raises the quantum shift by one. -/
private lemma r3_stateQuantumShift_update_false {n : ℕ} (D : OrientedPDCode n)
    (s : Fin n → Bool) (c : Fin n) (hc : s c = true) :
    D.stateQuantumShift (Function.update s c false) = D.stateQuantumShift s + 1 := by
  obtain ⟨S₁, hS₁⟩ := PDCode.cubeState_bijective.surjective s
  obtain ⟨S₂, hS₂⟩ := PDCode.cubeState_bijective.surjective (Function.update s c false)
  have hcard : #S₂ = #S₁ + 1 := by
    have h1 : #S₁ = #{k : Fin n | s k = false} := by
      rw [← hS₁]; congr 1; ext k; simp [PDCode.cubeState_apply]
    have h2 : #S₂ = #{k : Fin n | Function.update s c false k = false} := by
      rw [← hS₂]; congr 1; ext k; simp [PDCode.cubeState_apply]
    rw [h1, h2, r3_card_false_update_false s c hc]
  rw [← hS₂, ← hS₁, OrientedPDCode.stateQuantumShift_cubeState,
    OrientedPDCode.stateQuantumShift_cubeState, hcard]
  push_cast; ring

/-- Let `T` be a circle of the resolution `s'` obtained from `s` by changing the crossing `c`, and
suppose the saddle at `c` merges `T` into another circle. Extending a labelling `l` of `s` to
`s'` by any label on `T` and restricting it back to `s` returns `l`. -/
private lemma r3_unlift_lift {n : ℕ} (D : PDCode n) {s : Fin n → Bool} {c : Fin n} {b : Bool}
    (hs : s c = b) (bT : Bool)
    (hst1 : ∀ k, k ≠ c →
      Function.update s c (!b) k = Function.update (Function.update s c (!b)) c b k)
    (hc1 : Function.update s c (!b) c ≠ Function.update (Function.update s c (!b)) c b c)
    (hst2 : ∀ k, k ≠ c → Function.update s c (!b) k = s k)
    (hc2 : Function.update s c (!b) c ≠ s c)
    (hcard : #(D.circlesAt (Function.update s c (!b)) c) = 2)
    (T : D.ResolvedCircle (Function.update s c (!b)))
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (l : D.ResolvedCircle s → Bool) :
    (⟨Function.update (Function.update s c (!b)) c b,
      fun C => liftTrivialLabel D hst2 hc2 hcard T hT bT l
        ((trivialCircleSaddleEquiv D hst1 hc1 hcard T hT).symm C).val⟩ : D.EnhancedState) =
      ⟨s, l⟩ := by
  have hupd : Function.update (Function.update s c (!b)) c b = s := by
    rw [Function.update_idem, ← hs, Function.update_eq_self]
  refine Sigma.ext hupd ?_
  refine Function.hfunext (congrArg D.ResolvedCircle hupd) fun Ca Cb hCab => heq_of_eq ?_
  have hsad : ∀ {sa sb : Fin n → Bool} (hEq : sa = sb)
      (Ca : D.ResolvedCircle sa) (Cb : D.ResolvedCircle sb), HEq Ca Cb →
      (∀ (h1 : ∀ k, k ≠ c → Function.update s c (!b) k = sa k)
         (h1' : Function.update s c (!b) c ≠ sa c)
         (h2 : ∀ k, k ≠ c → Function.update s c (!b) k = sb k)
         (h2' : Function.update s c (!b) c ≠ sb c)
         (lb : D.ResolvedCircle sb → Bool),
        liftTrivialLabel D h2 h2' hcard T hT bT lb
          ((trivialCircleSaddleEquiv D h1 h1' hcard T hT).symm Ca).val = lb Cb) := by
    intro sa sb hEq Ca Cb hCab; subst hEq; cases eq_of_heq hCab
    intro h1 h1' h2 h2' lb
    have hne := ((trivialCircleSaddleEquiv D h1 h1' hcard T hT).symm Ca).property
    rw [liftTrivialLabel_ne _ h2 h2' hcard _ hT bT lb hne, Equiv.apply_symm_apply]
  exact hsad hupd Ca Cb hCab hst1 hc1 hst2 hc2 l

/-- In the situation of `r3_unlift_lift`, with `T` the circle through the half-edge `(0, 2)`:
restricting a labelling of the resolution containing `T` to the other resolution and extending it
back by the original label of `T` returns the original labelling. -/
private lemma r3_lift_unlift {n : ℕ} [NeZero n] (D : PDCode n) {s : Fin n → Bool} {c : Fin n}
    {b : Bool} (hs : s c = b) (bT : Bool)
    (hst1 : ∀ k, k ≠ c →
      Function.update (Function.update s c (!b)) c b k = Function.update s c (!b) k)
    (hc1 : Function.update (Function.update s c (!b)) c b c ≠ Function.update s c (!b) c)
    (hst2 : ∀ k, k ≠ c → s k = Function.update s c (!b) k)
    (hc2 : s c ≠ Function.update s c (!b) c)
    (hcard1 : #(D.circlesAt (Function.update (Function.update s c (!b)) c b) c) = 2)
    (hcard2 : #(D.circlesAt s c) = 2)
    (hT1 : (.inl ⟦D.crossing 0 2⟧ :
          D.ResolvedCircle (Function.update (Function.update s c (!b)) c b)) =
        .inl ⟦D.crossing c 0⟧ ∨
      (.inl ⟦D.crossing 0 2⟧ :
          D.ResolvedCircle (Function.update (Function.update s c (!b)) c b)) =
        .inl ⟦D.crossing c 2⟧)
    (hT2 : (.inl ⟦D.crossing 0 2⟧ : D.ResolvedCircle s) = .inl ⟦D.crossing c 0⟧ ∨
      (.inl ⟦D.crossing 0 2⟧ : D.ResolvedCircle s) = .inl ⟦D.crossing c 2⟧)
    (l : D.ResolvedCircle s → Bool) (hlT : l (.inl ⟦D.crossing 0 2⟧) = bT) :
    (⟨Function.update (Function.update s c (!b)) c b,
      liftTrivialLabel D hst1 hc1 hcard1 (.inl ⟦D.crossing 0 2⟧) hT1 bT
        (fun D' => l ((trivialCircleSaddleEquiv D hst2 hc2 hcard2
          (.inl ⟦D.crossing 0 2⟧) hT2).symm D').val)⟩ : D.EnhancedState) =
      ⟨s, l⟩ := by
  have hupd : Function.update (Function.update s c (!b)) c b = s := by
    rw [Function.update_idem, ← hs, Function.update_eq_self]
  refine Sigma.ext hupd ?_
  refine Function.hfunext (congrArg D.ResolvedCircle hupd) fun Ca Cb hCab => heq_of_eq ?_
  have hsad : ∀ {sa sb : Fin n → Bool} (hEq : sa = sb)
      (Ca : D.ResolvedCircle sa) (Cb : D.ResolvedCircle sb), HEq Ca Cb →
      (∀ (h1 : ∀ k, k ≠ c → sa k = Function.update s c (!b) k)
         (h1' : sa c ≠ Function.update s c (!b) c)
         (h2 : ∀ k, k ≠ c → sb k = Function.update s c (!b) k)
         (h2' : sb c ≠ Function.update s c (!b) c)
         (hc1' : #(D.circlesAt sa c) = 2) (hc2' : #(D.circlesAt sb c) = 2)
         (ht1 : _) (ht2 : _) (lb : D.ResolvedCircle sb → Bool),
        lb (.inl ⟦D.crossing 0 2⟧) = bT →
        liftTrivialLabel D h1 h1' hc1' (.inl ⟦D.crossing 0 2⟧) ht1 bT
          (fun D' => lb ((trivialCircleSaddleEquiv D h2 h2' hc2'
            (.inl ⟦D.crossing 0 2⟧) ht2).symm D').val) Ca = lb Cb) := by
    intro sa sb hEq Ca Cb hCab; subst hEq; cases eq_of_heq hCab
    intro h1 h1' h2 h2' hc1' hc2' ht1 ht2 lb hlb
    by_cases hCT : Ca = .inl ⟦D.crossing 0 2⟧
    · subst hCT; rw [liftTrivialLabel_self, hlb]
    · rw [liftTrivialLabel_ne _ h1 h1' hc1' _ ht1 bT _ hCT]
      have := Equiv.symm_apply_apply (trivialCircleSaddleEquiv D h1 h1' hc1'
        (.inl ⟦D.crossing 0 2⟧) ht1) ⟨Ca, hCT⟩
      exact congrArg (fun u : {D' // D' ≠ .inl ⟦D.crossing 0 2⟧} => lb u.val) this
  exact hsad hupd Ca Cb hCab hst1 hc1 hst2 hc2 hcard1 hcard2 hT1 hT2 l hlT

/-- The resolution `(H, V, H)`, which contains the small circle, obtained from a resolution `s₄`
with local resolution `(bV, bV, !bV)` by changing the crossing `0`. -/
abbrev r3State7 {n : ℕ} {w : BraidWord n} [NeZero w.length] (bV : Bool)
    (s₄ : Fin w.length → Bool) :
    Fin w.length → Bool :=
  Function.update s₄ 0 (!bV)

/-- The resolution with local resolution `(!bV, bV, bV)` obtained from a resolution `s₄` with
local resolution `(bV, bV, !bV)` by changing the crossings `0` and `2`. -/
abbrev r3State2 {n : ℕ} {w : BraidWord n} [NeZero w.length] (bV : Bool)
    (s₄ : Fin w.length → Bool) :
    Fin w.length → Bool :=
  Function.update (Function.update s₄ 0 (!bV)) 2 bV

/-- The bijection between the circles of a resolution `s₄` with local resolution `(bV, bV, !bV)`
and the circles of `r3State2 bV s₄`. Both resolutions are obtained from `r3State7 bV s₄` by a
saddle that merges the small circle `T` into another circle, at the crossing `0` and at the
crossing `2` respectively, so the circles of both are the circles of `r3State7 bV s₄` other than
`T`. -/
def r3Transport42Equiv {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV)
    {s₄ : Fin w.length → Bool} (h0 : s₄ 0 = bV) (h1 : s₄ 1 = bV) (h2 : s₄ 2 = !bV) :
    w.closure.toPDCode.ResolvedCircle s₄ ≃ w.closure.toPDCode.ResolvedCircle (r3State2 bV s₄) := by
  let s₇ := r3State7 bV s₄
  let s₂ := r3State2 bV s₄
  have hs7_0 : s₇ 0 = !bV := Function.update_self _ _ _
  have hs7_1 : s₇ 1 = bV := by
    dsimp only [s₇, r3State7]; rw [Function.update_of_ne (r3Spec_ne_01 spec).symm, h1]
  have hs7_2 : s₇ 2 = !bV := by
    dsimp only [s₇, r3State7]; rw [Function.update_of_ne (r3Spec_ne_02 spec).symm, h2]
  obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs7_0 hs7_1 hs7_2
  obtain ⟨hc0, _, hc2⟩ := spec.hcards_two hsm0 hsm1 hsm2
  have hst0 : ∀ k, k ≠ 0 → s₇ k = s₄ k := fun k hk => Function.update_of_ne hk _ _
  have hne0 : s₇ 0 ≠ s₄ 0 := by rw [hs7_0, h0]; cases bV <;> decide
  have hst2 : ∀ k, k ≠ 2 → s₇ k = s₂ k := fun k hk => (Function.update_of_ne hk _ _).symm
  have hne2 : s₇ 2 ≠ s₂ 2 := by
    dsimp only [s₂, r3State2]; rw [Function.update_self, hs7_2]; cases bV <;> decide
  let f₀ := trivialCircleSaddleEquiv w.closure.toPDCode hst0 hne0 hc0
    (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_0 spec s₇)
  let f₂ := trivialCircleSaddleEquiv w.closure.toPDCode hst2 hne2 hc2
    (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_2 spec hs7_0 hs7_1 hs7_2)
  exact f₀.symm.trans f₂

/-- The intermediate resolution `r3State7 bV s₄` has local resolution `(H, V, H)`. -/
private lemma r3State7_local {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s₄ : Fin w.length → Bool} (h1 : s₄ 1 = bV) (h2 : s₄ 2 = !bV) :
    r3State7 bV s₄ 0 = !bV ∧ r3State7 bV s₄ 1 = bV ∧ r3State7 bV s₄ 2 = !bV :=
  ⟨Function.update_self _ _ _,
    (Function.update_of_ne (r3Spec_ne_01 spec).symm _ _).trans h1,
    (Function.update_of_ne (r3Spec_ne_02 spec).symm _ _).trans h2⟩

/-- Description of `r3Transport42Equiv`. In the intermediate resolution `r3State7 bV s₄` the small
circle `T` is present and trivial, and the transport sends the image of a circle `C ≠ T` under
the saddle at crossing `0` to its image under the saddle at crossing `2`. -/
private lemma r3Transport42Equiv_spec {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s₄ : Fin w.length → Bool}
    (h0 : s₄ 0 = bV) (h1 : s₄ 1 = bV) (h2 : s₄ 2 = !bV) :
    (∀ h, (⟦h⟧ : w.closure.toPDCode.CrossingCircle (r3State7 bV s₄)) =
      ⟦w.closure.crossing 0 2⟧ ↔ h ∈ spec.bigonSet) ∧
    (braidAnnularCut w).circleEssential (r3State7 bV s₄) (.inl ⟦w.closure.crossing 0 2⟧) = 0 ∧
    ∃ (hst0 : ∀ k, k ≠ 0 → r3State7 bV s₄ k = s₄ k) (hne0 : r3State7 bV s₄ 0 ≠ s₄ 0)
      (hc0 : #(w.closure.toPDCode.circlesAt (r3State7 bV s₄) 0) = 2) (hT0 : _)
      (hst2 : ∀ k, k ≠ 2 → r3State7 bV s₄ k = r3State2 bV s₄ k)
      (hne2 : r3State7 bV s₄ 2 ≠ r3State2 bV s₄ 2)
      (hc2 : #(w.closure.toPDCode.circlesAt (r3State7 bV s₄) 2) = 2) (hT2 : _),
      ∀ C, r3Transport42Equiv spec h0 h1 h2
          (trivialCircleSaddleEquiv w.closure.toPDCode hst0 hne0 hc0
            (.inl ⟦w.closure.crossing 0 2⟧) hT0 C) =
        trivialCircleSaddleEquiv w.closure.toPDCode hst2 hne2 hc2
          (.inl ⟦w.closure.crossing 0 2⟧) hT2 C := by
  obtain ⟨hs7_0, hs7_1, hs7_2⟩ := r3State7_local spec h1 h2
  obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs7_0 hs7_1 hs7_2
  obtain ⟨hc0, -, hc2⟩ := spec.hcards_two hsm0 hsm1 hsm2
  refine ⟨spec.hmem_iff hsm0 hsm1 hsm2, spec.hess_zero hsm0 hsm1 hsm2,
    fun k hk => Function.update_of_ne hk _ _, by rw [hs7_0, h0]; cases bV <;> decide, hc0,
    r3Spec_hT_at_0 spec _, fun k hk => (Function.update_of_ne hk _ _).symm,
    by rw [show r3State2 bV s₄ 2 = bV from Function.update_self _ _ _, hs7_2]
       cases bV <;> decide,
    hc2, r3Spec_hT_at_2 spec hs7_0 hs7_1 hs7_2, fun C => ?_⟩
  -- Unfold `r3Transport42Equiv` as the composite of the two saddle bijections.
  dsimp only [r3Transport42Equiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]

/-- `r3Transport42Equiv` fixes every half-edge outside `spec.bigonSet`. -/
theorem r3Transport42Equiv_inl_of_not_mem {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s₄ : Fin w.length → Bool}
    (h0 : s₄ 0 = bV) (h1 : s₄ 1 = bV) (h2 : s₄ 2 = !bV)
    {h : Fin (4 * w.length)} (hh : h ∉ spec.bigonSet) :
    r3Transport42Equiv spec h0 h1 h2 (.inl ⟦h⟧) = .inl ⟦h⟧ := by
  obtain ⟨hmem, -, hst0, hne0, hc0, hT0, hst2, hne2, hc2, hT2, key⟩ :=
    r3Transport42Equiv_spec spec h0 h1 h2
  have hneT : (.inl ⟦h⟧ : w.closure.toPDCode.ResolvedCircle (r3State7 bV s₄)) ≠
      .inl ⟦w.closure.crossing 0 2⟧ := fun heq => hh ((hmem h).mp (Sum.inl.inj heq))
  simpa only [trivialCircleSaddleEquiv_apply, PDCode.saddleResolvedCircleMap_inl,
    PDCode.saddleCircleMap_mk] using key ⟨.inl ⟦h⟧, hneT⟩

/-- `r3Transport42Equiv` fixes every crossingless component circle. -/
theorem r3Transport42Equiv_inr {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s₄ : Fin w.length → Bool}
    (h0 : s₄ 0 = bV) (h1 : s₄ 1 = bV) (h2 : s₄ 2 = !bV)
    (c : Fin w.closure.toPDCode.crossinglessComponentCount) :
    r3Transport42Equiv spec h0 h1 h2 (.inr c) = .inr c := by
  obtain ⟨-, -, hst0, hne0, hc0, hT0, hst2, hne2, hc2, hT2, key⟩ :=
    r3Transport42Equiv_spec spec h0 h1 h2
  simpa only [trivialCircleSaddleEquiv_apply, PDCode.saddleResolvedCircleMap_inr] using
    key ⟨.inr c, Sum.inr_ne_inl⟩

/-- `r3Transport42Equiv` preserves `circleEssential`. -/
theorem r3Transport42Equiv_circleEssential {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s₄ : Fin w.length → Bool}
    (h0 : s₄ 0 = bV) (h1 : s₄ 1 = bV) (h2 : s₄ 2 = !bV)
    (C : w.closure.toPDCode.ResolvedCircle s₄) :
    (braidAnnularCut w).circleEssential (r3State2 bV s₄) (r3Transport42Equiv spec h0 h1 h2 C) =
      (braidAnnularCut w).circleEssential s₄ C := by
  obtain ⟨-, hess, hst0, hne0, hc0, hT0, hst2, hne2, hc2, hT2, key⟩ :=
    r3Transport42Equiv_spec spec h0 h1 h2
  -- Every circle of `s₄` is the image of a circle `C' ≠ T` under the saddle at crossing `0`.
  obtain ⟨C', rfl⟩ :=
    (trivialCircleSaddleEquiv w.closure.toPDCode hst0 hne0 hc0 _ hT0).surjective C
  rw [key, trivialCircleSaddleEquiv_circleEssential (braidAnnularCut w) _ _ _ _ _ hess,
    trivialCircleSaddleEquiv_circleEssential (braidAnnularCut w) _ _ _ _ _ hess]

/-- The enhanced state over `(!bV, bV, bV)` with the same labels as an enhanced state `x` over
`(bV, bV, !bV)`, under the bijection of circles `r3Transport42Equiv`. For positive crossings this
is the state over `(f, t, t)` that has the same image as `x` among the states over `(f, t, f)`
in which the small circle is labelled `v_-`. -/
@[expose] def r3Transport42 {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV)
    (x : w.closure.toPDCode.EnhancedState)
    (h4 : x.fst 0 = bV ∧ x.fst 1 = bV ∧ x.fst 2 = !bV) :
    w.closure.toPDCode.EnhancedState :=
  ⟨r3State2 bV x.fst, x.snd ∘ (r3Transport42Equiv spec h4.left h4.right.left h4.right.right).symm⟩

/-- A labelling `l₄` of a resolution over `(bV, bV, !bV)` and its transport to `(!bV, bV, bV)`
extend to the same labelling of the intermediate resolution `(H, V, H)`, for any label on the
small circle. -/
private lemma r3Transport42_lift_eq {n : ℕ} {w : BraidWord n} [NeZero w.length] {bV : Bool}
    (spec : R3BigonSpec w bV) {s₄ s₇ : Fin w.length → Bool}
    (h40 : s₄ 0 = bV) (h41 : s₄ 1 = bV) (h42 : s₄ 2 = !bV)
    (hs7 : s₇ = r3State7 bV s₄)
    (hst0 : ∀ k, k ≠ 0 → s₇ k = s₄ k) (hc0 : s₇ 0 ≠ s₄ 0)
    (hst2 : ∀ k, k ≠ 2 → s₇ k = r3State2 bV s₄ k) (hc2 : s₇ 2 ≠ r3State2 bV s₄ 2)
    (hcard0 : #(w.closure.toPDCode.circlesAt s₇ 0) = 2)
    (hcard2 : #(w.closure.toPDCode.circlesAt s₇ 2) = 2)
    (hT0 : _) (hT2 : _) (bT : Bool)
    (l₄ : w.closure.toPDCode.ResolvedCircle s₄ → Bool) :
    (⟨s₇, liftTrivialLabel w.closure.toPDCode hst2 hc2 hcard2 (.inl ⟦w.closure.crossing 0 2⟧)
        hT2 bT (l₄ ∘ (r3Transport42Equiv spec h40 h41 h42).symm)⟩ :
      w.closure.toPDCode.EnhancedState) =
    ⟨s₇, liftTrivialLabel w.closure.toPDCode hst0 hc0 hcard0 (.inl ⟦w.closure.crossing 0 2⟧)
      hT0 bT l₄⟩ := by
  subst hs7
  refine Sigma.ext rfl (heq_of_eq (funext fun C => ?_))
  dsimp only
  by_cases hCT : C = .inl ⟦w.closure.crossing 0 2⟧
  · subst hCT; simp
  · rw [liftTrivialLabel_ne _ _ _ _ _ _ _ _ hCT, liftTrivialLabel_ne _ _ _ _ _ _ _ _ hCT]
    dsimp only [Function.comp_apply, r3Transport42Equiv, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.trans_apply]
    have hEq := Equiv.symm_apply_apply (trivialCircleSaddleEquiv w.closure.toPDCode hst2 hc2
      hcard2 (.inl ⟦w.closure.crossing 0 2⟧) hT2) ⟨C, hCT⟩
    rw [hEq]

end R3BigonSpecification

/-! ### Comparing two entries of the differential along a bijection of circles -/

section SaddleComparison

/-- A bijection of circles that matches the two arcs at `c₁` with the two arcs at `c₂` preserves
the number of circles through the crossing. -/
private lemma r3_circlesAt_card_eq_of_match {n₁ n₂ : ℕ} {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    {s₁ : Fin n₁ → Bool} {c₁ : Fin n₁} {s₂ : Fin n₂ → Bool} {c₂ : Fin n₂}
    (e : D₁.ResolvedCircle s₁ ≃ D₂.ResolvedCircle s₂)
    (hm : (e (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
        e (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 2⟧) ∨
      (e (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 2⟧ ∧
        e (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 0⟧)) :
    #(D₁.circlesAt s₁ c₁) = #(D₂.circlesAt s₂ c₂) := by
  rw [D₁.circlesAt_eq_pair, D₂.circlesAt_eq_pair]
  by_cases hEq : (⟦D₁.crossing c₁ 0⟧ : D₁.CrossingCircle s₁) = ⟦D₁.crossing c₁ 2⟧
  · have hEq' : (⟦D₂.crossing c₂ 0⟧ : D₂.CrossingCircle s₂) = ⟦D₂.crossing c₂ 2⟧ := by
      have h := congrArg e (congrArg Sum.inl hEq)
      rcases hm with ⟨h0, h2⟩ | ⟨h0, h2⟩
      · rw [h0, h2] at h; exact Sum.inl.inj h
      · rw [h0, h2] at h; exact (Sum.inl.inj h).symm
    rw [hEq, hEq']; simp
  · have hEq' : (⟦D₂.crossing c₂ 0⟧ : D₂.CrossingCircle s₂) ≠ ⟦D₂.crossing c₂ 2⟧ := fun h => by
      apply hEq; apply Sum.inl.inj; apply e.injective
      rcases hm with ⟨h0, h2⟩ | ⟨h0, h2⟩
      · rw [h0, h2]; exact congrArg Sum.inl h
      · rw [h0, h2]; exact congrArg Sum.inl h.symm
    rw [Finset.card_pair hEq, Finset.card_pair hEq']

/-- If only one circle passes through `c₂`, a bijection matching the arcs at `c₁` and `c₂` in
either order matches the arcs `0`. -/
private lemma r3_circle_match_zero_of_card_one {n₁ n₂ : ℕ} {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    {s₁ : Fin n₁ → Bool} {c₁ : Fin n₁} {s₂ : Fin n₂ → Bool} {c₂ : Fin n₂}
    (e : D₁.ResolvedCircle s₁ ≃ D₂.ResolvedCircle s₂)
    (hm : (e (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ ∧
        e (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 2⟧) ∨
      (e (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 2⟧ ∧
        e (.inl ⟦D₁.crossing c₁ 2⟧) = .inl ⟦D₂.crossing c₂ 0⟧))
    (h2 : #(D₂.circlesAt s₂ c₂) = 1) :
    e (.inl ⟦D₁.crossing c₁ 0⟧) = .inl ⟦D₂.crossing c₂ 0⟧ := by
  rcases hm with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact h0
  · have hpair := congrArg Finset.card (D₂.circlesAt_eq_pair s₂ c₂)
    rw [h2] at hpair
    have h02 : (⟦D₂.crossing c₂ 0⟧ : D₂.CrossingCircle s₂) = ⟦D₂.crossing c₂ 2⟧ := by
      by_contra hne; rw [Finset.card_pair hne] at hpair; omega
    rw [h0, h02]

/-- Transporting a labelling along a bijection of circles that preserves essentiality preserves
the annular degree. -/
private lemma r3_enhancedAnnularDegree_comp_symm {n₁ n₂ : ℕ} {D₁ : PDCode n₁} {D₂ : PDCode n₂}
    (cut₁ : AnnularCut D₁) (cut₂ : AnnularCut D₂) {s₁ : Fin n₁ → Bool} {s₂ : Fin n₂ → Bool}
    (e : D₁.ResolvedCircle s₁ ≃ D₂.ResolvedCircle s₂)
    (hess : ∀ C, cut₂.circleEssential s₂ (e C) = cut₁.circleEssential s₁ C)
    (l : D₁.ResolvedCircle s₁ → Bool) :
    cut₂.enhancedAnnularDegree ⟨s₂, l ∘ e.symm⟩ = cut₁.enhancedAnnularDegree ⟨s₁, l⟩ := by
  -- Unfold `enhancedAnnularDegree` to `labelingAnnularDegree`.
  change cut₂.labelingAnnularDegree s₂ (l ∘ e.symm) = cut₁.labelingAnnularDegree s₁ l
  unfold AnnularCut.labelingAnnularDegree
  refine (Fintype.sum_equiv e _ _ fun C => ?_).symm
  dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply, hess]

/-- Comparison of two entries of the differential. Let `s₁ → t₁` be an edge of the cube of `D₁` at
the crossing `c₁` and `s₂ → t₂` an edge of the cube of `D₂` at `c₂`. Suppose that bijections `es`
and `et` between the circles of the source resolutions and of the target resolutions preserve
essentiality, match the two arcs at `c₁` with the two arcs at `c₂` (in either order), and commute
with the saddle maps on circles. If the signs of the two edges differ by `σ`, then the entry of
the differential of `D₂` between the transported labellings is `σ` times the entry for `D₁`. -/
theorem annularDeformedComplex_d_eq_of_circleEquiv {K : Type} [CommRing K]
    {n₁ n₂ : ℕ} (D₁ : OrientedPDCode n₁) (hD₁ : D₁.toPDCode.IsPlanar)
    (cut₁ : AnnularCut D₁.toPDCode)
    (D₂ : OrientedPDCode n₂) (hD₂ : D₂.toPDCode.IsPlanar)
    (cut₂ : AnnularCut D₂.toPDCode)
    {s₁ t₁ : Fin n₁ → Bool} {c₁ : Fin n₁}
    (hc10 : s₁ c₁ = true) (hc11 : t₁ c₁ = false) (hst₁ : ∀ k, k ≠ c₁ → s₁ k = t₁ k)
    {s₂ t₂ : Fin n₂ → Bool} {c₂ : Fin n₂}
    (hc20 : s₂ c₂ = true) (hc21 : t₂ c₂ = false) (hst₂ : ∀ k, k ≠ c₂ → s₂ k = t₂ k)
    (es : D₁.toPDCode.ResolvedCircle s₁ ≃ D₂.toPDCode.ResolvedCircle s₂)
    (et : D₁.toPDCode.ResolvedCircle t₁ ≃ D₂.toPDCode.ResolvedCircle t₂)
    (hess_s : ∀ C, cut₂.circleEssential s₂ (es C) = cut₁.circleEssential s₁ C)
    (hess_t : ∀ C, cut₂.circleEssential t₂ (et C) = cut₁.circleEssential t₁ C)
    (hs_match : (es (.inl ⟦D₁.toPDCode.crossing c₁ 0⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 0⟧ ∧
        es (.inl ⟦D₁.toPDCode.crossing c₁ 2⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 2⟧) ∨
      (es (.inl ⟦D₁.toPDCode.crossing c₁ 0⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 2⟧ ∧
        es (.inl ⟦D₁.toPDCode.crossing c₁ 2⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 0⟧))
    (ht_match : (et (.inl ⟦D₁.toPDCode.crossing c₁ 0⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 0⟧ ∧
        et (.inl ⟦D₁.toPDCode.crossing c₁ 2⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 2⟧) ∨
      (et (.inl ⟦D₁.toPDCode.crossing c₁ 0⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 2⟧ ∧
        et (.inl ⟦D₁.toPDCode.crossing c₁ 2⟧) = .inl ⟦D₂.toPDCode.crossing c₂ 0⟧))
    (hsad_fwd : ∀ (h1 : #(D₁.toPDCode.circlesAt t₁ c₁) = 1)
        (h2 : #(D₂.toPDCode.circlesAt t₂ c₂) = 1) (C : D₁.toPDCode.ResolvedCircle s₁),
      et (D₁.toPDCode.saddleResolvedCircleMap hst₁ h1 C) =
        D₂.toPDCode.saddleResolvedCircleMap hst₂ h2 (es C))
    (hsad_bwd : ∀ (h1 : #(D₁.toPDCode.circlesAt s₁ c₁) = 1)
        (h2 : #(D₂.toPDCode.circlesAt s₂ c₂) = 1) (C : D₁.toPDCode.ResolvedCircle t₁),
      es (D₁.toPDCode.saddleResolvedCircleMap (fun k hk => (hst₁ k hk).symm) h1 C) =
        D₂.toPDCode.saddleResolvedCircleMap (fun k hk => (hst₂ k hk).symm) h2 (et C))
    (σ : ℤ)
    (hsign : (-1 : ℤ) ^ #{k : Fin n₂ | s₂ k = false ∧ k < c₂} =
      σ * (-1 : ℤ) ^ #{k : Fin n₁ | s₁ k = false ∧ k < c₁})
    (ls : D₁.toPDCode.ResolvedCircle s₁ → Bool)
    (lt : D₁.toPDCode.ResolvedCircle t₁ → Bool) :
    (annularDeformedComplex D₂ hD₂ K cut₂).d ⟨t₂, lt ∘ et.symm⟩ ⟨s₂, ls ∘ es.symm⟩ =
      ((σ : ℤ) : K[X]) * (annularDeformedComplex D₁ hD₁ K cut₁).d ⟨t₁, lt⟩ ⟨s₁, ls⟩ := by
  have hne1 : s₁ c₁ ≠ t₁ c₁ := by rw [hc10, hc11]; decide
  have hne2 : s₂ c₂ ≠ t₂ c₂ := by rw [hc20, hc21]; decide
  have hst₁' : ∀ k, k ≠ c₁ → t₁ k = s₁ k := fun k hk => (hst₁ k hk).symm
  have hst₂' : ∀ k, k ≠ c₂ → t₂ k = s₂ k := fun k hk => (hst₂ k hk).symm
  -- A merge corresponds to a merge, and a split to a split.
  have hcard_s := r3_circlesAt_card_eq_of_match es hs_match
  have hcard_t := r3_circlesAt_card_eq_of_match et ht_match
  -- Hence the two edge maps have the same entries in the bases of labellings.
  have hentry := resolutionEdgeMap_entry_congr (K := K) hst₁ hne1
    (hD₁.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₁ hne1)
    hst₂ hne2 (hD₂.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst₂ hne2)
    es et (by rw [hcard_s])
    (fun hs₁ =>
      let h1 := D₁.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁ hne1 hs₁
      let h2 := D₂.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂ hne2
        (hcard_s.symm.trans hs₁)
      ⟨hs_match, r3_circle_match_zero_of_card_one et ht_match h2, fun C _ _ => hsad_fwd h1 h2 C⟩)
    (fun ht₁ =>
      let h1 := D₁.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₁' hne1.symm ht₁
      let h2 := D₂.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst₂' hne2.symm
        (hcard_t.symm.trans ht₁)
      ⟨ht_match, r3_circle_match_zero_of_card_one es hs_match h2, fun C _ _ => hsad_bwd h1 h2 C⟩)
    (ls ∘ es.symm) (lt ∘ et.symm)
  rw [show (ls ∘ es.symm) ∘ es = ls from funext fun C => congrArg ls (es.symm_apply_apply C),
    show (lt ∘ et.symm) ∘ et = lt from funext fun C => congrArg lt (et.symm_apply_apply C)]
    at hentry
  -- The Khovanov matrix entries are these entries times the signs of the two edges.
  have hkh : khovanovMatrix D₂ hD₂ K ⟨t₂, lt ∘ et.symm⟩ ⟨s₂, ls ∘ es.symm⟩ =
      ((σ : ℤ) : K) * khovanovMatrix D₁ hD₁ K ⟨t₁, lt⟩ ⟨s₁, ls⟩ := by
    rw [khovanovMatrix_apply_edge D₂ hD₂ K _ _ hc20 hc21 hst₂,
      khovanovMatrix_apply_edge D₁ hD₁ K ls lt hc10 hc11 hst₁,
      ← hentry, hsign, zsmul_eq_mul, zsmul_eq_mul]
    push_cast; ring
  -- The annular degrees agree, so the two entries have the same power of `β`.
  have ha_s := r3_enhancedAnnularDegree_comp_symm cut₁ cut₂ es hess_s ls
  have ha_t := r3_enhancedAnnularDegree_comp_symm cut₁ cut₂ et hess_t lt
  rw [annularDeformedComplex_d_apply, annularDeformedComplex_d_apply, ha_s, ha_t, hkh]
  split_ifs <;> simp [Polynomial.C_mul, map_intCast] <;> ring

end SaddleComparison

/-! ### The two Gaussian eliminations for positive crossings -/

section R3PosReduce

variable {K : Type} [CommRing K]

/-- The enhanced states over `(f, t, t)`: the sources of the first cancellation. -/
private abbrev r3PosPA1 {n : ℕ} (w : BraidWord n) [NeZero w.length]
    (x : w.closure.toPDCode.EnhancedState) : Prop :=
  x.fst 0 = false ∧ x.fst 1 = true ∧ x.fst 2 = true

/-- The enhanced states over `(f, t, f)` in which the small circle is labelled `v_-`: the targets
of the first cancellation. -/
private abbrev r3PosPB1 {n : ℕ} (w : BraidWord n) [NeZero w.length]
    (x : w.closure.toPDCode.EnhancedState) : Prop :=
  x.fst 0 = false ∧ x.fst 1 = true ∧ x.fst 2 = false ∧ x.snd (.inl ⟦w.closure.crossing 0 2⟧) = true

/-- The enhanced states that remain after the first cancellation. -/
private abbrev r3PosR1 {n : ℕ} (w : BraidWord n) [NeZero w.length] : Type :=
  {x : w.closure.toPDCode.EnhancedState // ¬r3PosPA1 w x ∧ ¬r3PosPB1 w x}

/-- The enhanced states that remain after both cancellations: those whose local resolution is not
`(f, t, t)`, `(f, t, f)` or `(f, f, f)`. The five surviving local resolutions are `(t, t, t)`,
`(t, f, t)`, `(t, t, f)`, `(t, f, f)` and `(f, f, t)`. -/
@[expose] def r3PosSurv {n : ℕ} (w : BraidWord n) [NeZero w.length]
    (x : w.closure.toPDCode.EnhancedState) : Prop :=
  ¬(x.fst 0 = false ∧ x.fst 1 = true ∧ x.fst 2 = true) ∧
  ¬(x.fst 0 = false ∧ x.fst 1 = true ∧ x.fst 2 = false) ∧
  ¬(x.fst 0 = false ∧ x.fst 1 = false ∧ x.fst 2 = false)

/-- The basis of the reduced complex: the surviving enhanced states. -/
abbrev r3PosR2 {n : ℕ} (w : BraidWord n) [NeZero w.length] : Type :=
  {x : w.closure.toPDCode.EnhancedState // r3PosSurv w x}

/-- The differential after the first cancellation: the original differential plus, for a source
`x` over `(t, t, f)`, the induced component through `r3Transport42 spec x`. -/
private def r3PosDiff1 (K : Type) [CommRing K] {n : ℕ} {w : BraidWord n} [NeZero w.length]
    (spec : R3BigonSpec w true) : Matrix (r3PosR1 w) (r3PosR1 w) K[X] := by
  classical
  exact Matrix.of fun r₂ r₁ =>
    (braidAnnularDeformedComplex w K).d r₂.val r₁.val +
      if h : r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false then
        (braidAnnularDeformedComplex w K).d r₂.val (r3Transport42 spec r₁.val h)
      else 0

/-- The differential of the reduced complex: the original differential plus, for a source `x`
over `(t, t, f)`, the induced component through `r3Transport42 spec x`. -/
@[expose] def r3PosDiff (K : Type) [CommRing K] {n : ℕ} {w : BraidWord n} [NeZero w.length]
    (spec : R3BigonSpec w true) : Matrix (r3PosR2 w) (r3PosR2 w) K[X] := by
  classical
  exact Matrix.of fun r₂ r₁ =>
    (braidAnnularDeformedComplex w K).d r₂.val r₁.val +
      if h : r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false then
        (braidAnnularDeformedComplex w K).d r₂.val (r3Transport42 spec r₁.val h)
      else 0

/-- The type of sources of the first cancellation. -/
private abbrev r3PosA1 {n : ℕ} (w : BraidWord n) [NeZero w.length] : Type :=
  {x : w.closure.toPDCode.EnhancedState // r3PosPA1 w x}

/-- The type of targets of the first cancellation. -/
private abbrev r3PosB1 {n : ℕ} (w : BraidWord n) [NeZero w.length] : Type :=
  {x : w.closure.toPDCode.EnhancedState // r3PosPB1 w x}

/-- The decomposition of the basis for the first cancellation: sources, targets, and the rest. -/
private def r3PosStep1E {n : ℕ} (w : BraidWord n) [NeZero w.length] :
    w.closure.toPDCode.EnhancedState ≃ (r3PosA1 w ⊕ r3PosB1 w) ⊕ r3PosR1 w := by
  classical
  exact
    { toFun := fun x =>
        if hA : r3PosPA1 w x then .inl (.inl ⟨x, hA⟩)
        else if hB : r3PosPB1 w x then .inl (.inr ⟨x, hB⟩)
        else .inr ⟨x, hA, hB⟩
      invFun := fun
        | .inl (.inl a) => a.val
        | .inl (.inr b) => b.val
        | .inr r => r.val
      left_inv := fun x => by dsimp only; split_ifs <;> rfl
      right_inv := fun u => by
        dsimp only
        rcases u with (⟨x, hA⟩ | ⟨x, hB⟩) | ⟨x, hnotA, hnotB⟩
        · rw [dite_eq_left hA]
        · have hnotA : ¬ r3PosPA1 w x := fun h => by
            have := h.right.right; rw [hB.right.right.left] at this; exact absurd this (by decide)
          rw [dite_eq_right hnotA, dite_eq_left hB]
        · rw [dite_eq_right hnotA, dite_eq_right hnotB] }

section R3PosHelpers

variable {n : ℕ} {w : BraidWord n} [NeZero w.length]

/-- An edge between two resolutions that differ at the crossing `a` is an edge at `a`. -/
private lemma r3_not_edge_of_ne {m : ℕ} {s₁ s₂ : Fin m → Bool} {a : Fin m} (ha : s₁ a ≠ s₂ a)
    (hst : ¬ ∀ k, k ≠ a → s₁ k = s₂ k) :
    ¬ ∃ c : Fin m, s₁ c = true ∧ s₂ c = false ∧ ∀ k, k ≠ c → s₁ k = s₂ k := by
  rintro ⟨c, _, _, hstc⟩
  by_cases hca : c = a
  · subst hca; exact hst hstc
  · exact ha (hstc a (Ne.symm hca))

/-- The bijection cancelled first: the edge `(f, t, t) → (f, t, f)` at the crossing `2` splits off
the small circle, and a state over `(f, t, t)` goes to the state with the same labels and the
small circle labelled `v_-`. -/
private def r3PosStep1Phi (spec : R3BigonSpec w true) : r3PosA1 w ≃ r3PosB1 w where
  toFun := fun ⟨⟨s, l⟩, hs0, hs1, hs2⟩ =>
    let s₂ := Function.update s 2 false
    have h0 : s₂ 0 = false := (Function.update_of_ne (r3Spec_ne_02 spec) _ _).trans hs0
    have h1 : s₂ 1 = true := (Function.update_of_ne (r3Spec_ne_12 spec) _ _).trans hs1
    have h2 : s₂ 2 = false := Function.update_self _ _ _
    have hcard : #(w.closure.toPDCode.circlesAt s₂ 2) = 2 := by
      obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec h0 h1 h2
      exact (spec.hcards_two hsm0 hsm1 hsm2).right.right
    let l₂ := liftTrivialLabel w.closure.toPDCode (fun k hk => Function.update_of_ne hk _ _)
      (by dsimp only [s₂]; rw [Function.update_self]; dsimp only at hs2; rw [hs2]; decide) hcard
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_2 spec h0 h1 h2) true l
    ⟨⟨s₂, l₂⟩, h0, h1, h2, liftTrivialLabel_self _ _ _ _ _ _ _ _⟩
  invFun := fun ⟨⟨s, l⟩, hs0, hs1, hs2, _⟩ =>
    let s₁ := Function.update s 2 true
    have h0 : s₁ 0 = false := (Function.update_of_ne (r3Spec_ne_02 spec) _ _).trans hs0
    have h1 : s₁ 1 = true := (Function.update_of_ne (r3Spec_ne_12 spec) _ _).trans hs1
    have h2 : s₁ 2 = true := Function.update_self _ _ _
    have hcard : #(w.closure.toPDCode.circlesAt s 2) = 2 := by
      obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs0 hs1 hs2
      exact (spec.hcards_two hsm0 hsm1 hsm2).right.right
    let f := trivialCircleSaddleEquiv w.closure.toPDCode
      (fun k hk => (Function.update_of_ne hk _ _).symm)
      (by dsimp only at hs2; rw [hs2, Function.update_self]; decide) hcard
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_2 spec hs0 hs1 hs2)
    ⟨⟨s₁, fun C => l (f.symm C).val⟩, h0, h1, h2⟩
  left_inv := fun ⟨⟨s, l⟩, hs0, hs1, hs2⟩ => Subtype.ext <|
    r3_unlift_lift w.closure.toPDCode hs2 true _ _ _ _ _ _ _ l
  right_inv := fun ⟨⟨s, l⟩, hs0, hs1, hs2, hlT⟩ => Subtype.ext <|
    r3_lift_unlift w.closure.toPDCode hs2 true _ _ _ _ _ _ _ _ l hlT

/-- The component of the differential from the states over `(f, t, t)` to the states over
`(f, t, f)` with the small circle labelled `v_-` is `-1` times the bijection `r3PosStep1Phi`. -/
private lemma r3PosStep1_dBA (spec : R3BigonSpec w true) (b : r3PosB1 w) (a : r3PosA1 w) :
    (braidAnnularDeformedComplex w K).d b.val a.val =
      if r3PosStep1Phi spec a = b then Polynomial.C (((-1 : ℤ) : K)) else 0 := by
  rcases b with ⟨⟨s₂, l₂⟩, hs2_0, hs2_1, hs2_2, hl2T⟩
  rcases a with ⟨⟨s₁, l₁⟩, hs1_0, hs1_1, hs1_2⟩
  dsimp only at hs2_0 hs2_1 hs2_2 hl2T hs1_0 hs1_1 hs1_2
  -- Unfold `braidAnnularDeformedComplex`.
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
    ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = _
  by_cases hst : ∀ k, k ≠ 2 → s₁ k = s₂ k
  · have hs2_eq : s₂ = Function.update s₁ 2 false := by
      funext k; by_cases hk : k = 2
      · subst hk; rw [Function.update_self, hs2_2]
      · rw [Function.update_of_ne hk, (hst k hk).symm]
    obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs2_0 hs2_1 hs2_2
    have hts := trivialSplit_d_entry (K := K) w.closure w.isPlanar_closure (braidAnnularCut w)
      hs1_2 hs2_2 hst (spec.hcards_two hsm0 hsm1 hsm2).right.right
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_2 spec hs2_0 hs2_1 hs2_2)
      (spec.hess_zero hsm0 hsm1 hsm2) l₁ l₂ hl2T
    rw [r3Spec_card_false_lt_two spec hs1_0 hs1_1, pow_one] at hts
    rw [hts]
    have hiff : (l₂ = liftTrivialLabel w.closure.toPDCode (fun k hk => (hst k hk).symm)
        (by rw [hs1_2, hs2_2]; decide) (spec.hcards_two hsm0 hsm1 hsm2).right.right
        (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_2 spec hs2_0 hs2_1 hs2_2) true l₁) ↔
        r3PosStep1Phi spec ⟨⟨s₁, l₁⟩, hs1_0, hs1_1, hs1_2⟩ =
          ⟨⟨s₂, l₂⟩, hs2_0, hs2_1, hs2_2, hl2T⟩ := by
      constructor
      · intro hl; apply Subtype.ext; refine Sigma.ext hs2_eq.symm ?_
        subst hs2_eq; exact heq_of_eq hl.symm
      · intro hEq; have h := congrArg Subtype.val hEq
        have h2 : HEq (r3PosStep1Phi spec ⟨⟨s₁, l₁⟩, hs1_0, hs1_1, hs1_2⟩).val.snd l₂ := by
          cases h; exact HEq.rfl
        have : Function.update s₁ 2 false = s₂ := hs2_eq.symm
        subst this; exact (eq_of_heq h2).symm
    simp only [hiff]
  · have hnotedge := r3_not_edge_of_ne (a := 2) (by rw [hs1_2, hs2_2]; decide) hst
    have hne : r3PosStep1Phi spec ⟨⟨s₁, l₁⟩, hs1_0, hs1_1, hs1_2⟩ ≠
        ⟨⟨s₂, l₂⟩, hs2_0, hs2_1, hs2_2, hl2T⟩ := by
      intro hEq; apply hst; intro k hk
      have h := congrFun (congrArg (fun u : r3PosB1 w => u.val.fst) hEq) k
      change Function.update s₁ 2 false k = s₂ k at h -- unfold `r3PosStep1Phi` state
      rw [Function.update_of_ne hk] at h; exact h
    rw [ite_eq_right hne]
    exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w hnotedge

/-- The transport of a state over `(t, t, f)`, as a source of the first cancellation. -/
private def r3PosStep1A0 (spec : R3BigonSpec w true) (r₁ : r3PosR1 w)
    (h4 : r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false) : r3PosA1 w :=
  ⟨r3Transport42 spec r₁.val h4,
    by
      change Function.update (Function.update r₁.val.fst 0 (!true)) 2 true 0 = false -- r3State2
      rw [Function.update_of_ne (r3Spec_ne_02 spec), Function.update_self]; rfl,
    by
      change Function.update (Function.update r₁.val.fst 0 (!true)) 2 true 1 = true -- r3State2
      rw [Function.update_of_ne (r3Spec_ne_12 spec),
        Function.update_of_ne (r3Spec_ne_01 spec).symm, h4.right.left],
    by
      change Function.update (Function.update r₁.val.fst 0 (!true)) 2 true 2 = true -- r3State2
      rw [Function.update_self]⟩

/-- A state `r₁` over `(t, t, f)` maps to exactly one target of the first cancellation, with
coefficient `1`: the edge at the crossing `0` splits off the small circle, and the state reached
is the image under `r3PosStep1Phi` of the transport of `r₁`. -/
private lemma r3PosStep1_dBR_of_4 (spec : R3BigonSpec w true) (r₁ : r3PosR1 w)
    (h4 : r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false) (b : r3PosB1 w) :
    (braidAnnularDeformedComplex w K).d b.val r₁.val =
      if b = r3PosStep1Phi spec (r3PosStep1A0 spec r₁ h4) then 1 else 0 := by
  let a₀ := r3PosStep1A0 spec r₁ h4
  let b₀ := r3PosStep1Phi spec a₀
  -- The candidate target `b₀` lies over the resolution `r3State7 true r₁.val.fst`.
  have hb₀_s : b₀.val.fst = r3State7 true r₁.val.fst := by
    funext k
    -- Unfold `r3PosStep1Phi` and `r3State2` updates.
    change Function.update (Function.update
        (Function.update r₁.val.fst 0 (!true)) 2 true) 2 false k =
      Function.update r₁.val.fst 0 (!true) k
    by_cases hk2 : k = 2
    · subst hk2
      rw [Function.update_self, Function.update_of_ne (r3Spec_ne_02 spec).symm, h4.right.right]
    · rw [Function.update_of_ne hk2, Function.update_of_ne hk2]
  rcases b with ⟨⟨sb, lb⟩, hsb0, hsb1, hsb2, hlbT⟩
  dsimp only at hsb0 hsb1 hsb2 hlbT
  by_cases hst : ∀ k, k ≠ 0 → r₁.val.fst k = sb k
  · -- `b` lies over the same resolution: the edge at the crossing `0` splits off the small circle.
    have hsb_eq : sb = r3State7 true r₁.val.fst := by
      funext k; by_cases hk0 : k = 0
      · subst hk0; simp [r3State7, hsb0]
      · simp [r3State7, hk0, (hst k hk0).symm]
    obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hsb0 hsb1 hsb2
    have hts := trivialSplit_d_entry (K := K) w.closure w.isPlanar_closure
      (braidAnnularCut w) h4.left hsb0 hst (spec.hcards_two hsm0 hsm1 hsm2).left
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_0 spec sb)
      (spec.hess_zero hsm0 hsm1 hsm2) r₁.val.snd lb hlbT
    rw [r3Spec_card_false_lt_zero spec, pow_zero] at hts
    -- Unfold `braidAnnularDeformedComplex`.
    change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
      ⟨sb, lb⟩ ⟨r₁.val.fst, r₁.val.snd⟩ = _
    rw [hts]
    -- By `r3Transport42_lift_eq`, `b₀` is the extension of the labelling of `r₁` by `v_-`.
    have hb₀_eq : (b₀.val : w.closure.toPDCode.EnhancedState) =
        ⟨sb, liftTrivialLabel w.closure.toPDCode (fun k hk => (hst k hk).symm)
          (by rw [h4.left, hsb0]; decide) (spec.hcards_two hsm0 hsm1 hsm2).left
          (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_0 spec sb) true r₁.val.snd⟩ := by
      obtain ⟨ha0, ha1, ha2⟩ :=
        r3Spec_bigon_smoothing spec b₀.property.left b₀.property.right.left
          b₀.property.right.right.left
      have h1 := r3Transport42_lift_eq spec h4.left h4.right.left h4.right.right hb₀_s
        (fun k hk => by rw [hb₀_s]; exact Function.update_of_ne hk _ _)
        (by rw [hb₀_s]; simp [r3State7, h4.left])
        (fun k hk => Function.update_of_ne hk _ _)
        (by change Function.update a₀.val.fst 2 false 2 ≠ a₀.val.fst 2 -- unfold `r3PosStep1Phi`
            rw [Function.update_self, a₀.property.right.right]; decide)
        (spec.hcards_two ha0 ha1 ha2).left (spec.hcards_two ha0 ha1 ha2).right.right
        (r3Spec_hT_at_0 spec b₀.val.fst)
        (r3Spec_hT_at_2 spec b₀.property.left b₀.property.right.left
          b₀.property.right.right.left) true r₁.val.snd
      have h2 : b₀.val = ⟨b₀.val.fst, liftTrivialLabel w.closure.toPDCode
          (fun k hk => Function.update_of_ne hk _ _)
          (by change Function.update a₀.val.fst 2 false 2 ≠ a₀.val.fst 2 -- unfold `r3PosStep1Phi`
              rw [Function.update_self, a₀.property.right.right]; decide)
          (spec.hcards_two ha0 ha1 ha2).right.right (.inl ⟦w.closure.crossing 0 2⟧)
          (r3Spec_hT_at_2 spec b₀.property.left b₀.property.right.left
            b₀.property.right.right.left)
          true (r₁.val.snd ∘ (r3Transport42Equiv spec h4.left h4.right.left
            h4.right.right).symm)⟩ := rfl
      exact h2.trans (h1.trans (by
        have hsb_b0 : sb = b₀.val.fst := hsb_eq.trans hb₀_s.symm
        subst hsb_b0; rfl))
    have hiff : (lb = liftTrivialLabel w.closure.toPDCode (fun k hk => (hst k hk).symm)
        (by rw [h4.left, hsb0]; decide) (spec.hcards_two hsm0 hsm1 hsm2).left
        (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_0 spec sb) true r₁.val.snd) ↔
        (⟨⟨sb, lb⟩, hsb0, hsb1, hsb2, hlbT⟩ : r3PosB1 w) = b₀ := by
      constructor
      · intro hl; apply Subtype.ext; exact (hb₀_eq.trans (by rw [← hl])).symm
      · intro hEq; have h := (congrArg Subtype.val hEq).trans hb₀_eq
        exact eq_of_heq (Sigma.mk.inj_iff.mp h).right
    simp [hiff, b₀, a₀]
  · -- `b` lies over another resolution: there is no edge from `r₁` to `b`, and `b ≠ b₀`.
    have hne : (⟨⟨sb, lb⟩, hsb0, hsb1, hsb2, hlbT⟩ : r3PosB1 w) ≠ b₀ := fun hEq => by
      apply hst; intro k hk
      have h := congrFun (congrArg (fun u : r3PosB1 w => u.val.fst) hEq) k
      rw [hb₀_s] at h; dsimp only [r3State7] at h; rw [Function.update_of_ne hk] at h
      exact h.symm
    have hnotedge := r3_not_edge_of_ne (a := 0) (by rw [h4.left, hsb0]; decide) hst
    rw [ite_eq_right hne]
    exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w hnotedge

/-- A remaining state that is not over `(t, t, f)` does not map to any target of the first
cancellation. -/
private lemma r3PosStep1_dBR_zero (spec : R3BigonSpec w true) (r₁ : r3PosR1 w)
    (h4 : ¬(r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false)) (b : r3PosB1 w) :
    (braidAnnularDeformedComplex w K).d b.val r₁.val = 0 := by
  rcases b with ⟨⟨sb, lb⟩, hsb0, hsb1, hsb2, hlbT⟩
  dsimp only at hsb0 hsb1 hsb2 hlbT
  by_cases h1 : r₁.val.fst 0 = false ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false
  · have hne_l : r₁.val.snd (.inl ⟦w.closure.crossing 0 2⟧) ≠
        lb (.inl ⟦w.closure.crossing 0 2⟧) := by
      rw [hlbT]; intro hl; exact r₁.property.right ⟨h1.left, h1.right.left, h1.right.right, hl⟩
    exact r3Spec_d_bigon_label_ne_zero spec h1.left h1.right.left h1.right.right
      hsb0 hsb1 hsb2 hne_l
  · have hnotedge : ¬ ∃ c : Fin w.length, r₁.val.fst c = true ∧ sb c = false ∧
        ∀ k, k ≠ c → r₁.val.fst k = sb k := by
      rintro ⟨c, hc0, hc1, hstc⟩
      by_cases h0 : c = 0
      · subst h0
        exact h4 ⟨hc0, (hstc 1 (r3Spec_ne_01 spec).symm).trans hsb1,
          (hstc 2 (r3Spec_ne_02 spec).symm).trans hsb2⟩
      · by_cases h1' : c = 1
        · subst h1'; rw [hsb1] at hc1; exact absurd hc1 (by decide)
        · by_cases h2 : c = 2
          · subst h2
            exact r₁.property.left ⟨(hstc 0 (r3Spec_ne_02 spec)).trans hsb0,
              (hstc 1 (r3Spec_ne_12 spec)).trans hsb1, hc0⟩
          · exact h1 ⟨(hstc 0 (Ne.symm h0)).trans hsb0,
              (hstc 1 (Ne.symm h1')).trans hsb1, (hstc 2 (Ne.symm h2)).trans hsb2⟩
    exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w hnotedge

/-- The differential `r3PosDiff1` is the Schur complement of the first cancellation. -/
private lemma r3PosStep1_d_eq (spec : R3BigonSpec w true) :
    r3PosDiff1 K spec =
      (braidAnnularDeformedComplex w K).elimBlockMat (r3PosStep1E w)
        GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInR -
      (braidAnnularDeformedComplex w K).elimBlockMat (r3PosStep1E w)
        GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
      signedEquivInvMat (r3PosStep1Phi spec) (fun _ => -1) *
      (braidAnnularDeformedComplex w K).elimBlockMat (r3PosStep1E w)
        GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR := by
  let C0 := braidAnnularDeformedComplex w K
  let φ1 := r3PosStep1Phi spec
  apply Matrix.ext; intro r₂ r₁
  simp only [r3PosDiff1, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    GradedFreePolyComplex.elimBlockMat, signedEquivInvMat_apply]
  have hinner : ∀ b : r3PosB1 w,
      (∑ a : r3PosA1 w, C0.d r₂.val a.val *
          (if φ1 a = b then Polynomial.C ((-1 : ℤ) : K) else 0)) =
        C0.d r₂.val (φ1.symm b).val * Polynomial.C ((-1 : ℤ) : K) := fun b => by
    rw [Finset.sum_eq_single (φ1.symm b)]
    · simp
    · intro a _ hne
      rw [ite_eq_right (fun h => hne (by rw [← h, Equiv.symm_apply_apply])), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hschur : (∑ b : r3PosB1 w,
      (∑ a : r3PosA1 w, C0.d r₂.val a.val *
          (if φ1 a = b then Polynomial.C ((-1 : ℤ) : K) else 0)) *
        C0.d b.val r₁.val) =
      ∑ b : r3PosB1 w, C0.d r₂.val (φ1.symm b).val *
        Polynomial.C ((-1 : ℤ) : K) * C0.d b.val r₁.val :=
    Finset.sum_congr rfl fun b _ => by rw [hinner b]
  -- Simplify `elimBlockMat` applications on `r3PosStep1E`.
  change C0.d r₂.val r₁.val + _ = C0.d r₂.val r₁.val -
    ∑ b : r3PosB1 w,
      (∑ a : r3PosA1 w, C0.d r₂.val a.val *
          (if φ1 a = b then Polynomial.C ((-1 : ℤ) : K) else 0)) *
        C0.d b.val r₁.val
  rw [hschur]
  by_cases h4 : r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false
  · rw [dite_eq_left h4]
    let b₀ := φ1 (r3PosStep1A0 spec r₁ h4)
    rw [Finset.sum_eq_single b₀]
    · rw [r3PosStep1_dBR_of_4 spec r₁ h4 b₀, ite_eq_left rfl, Equiv.symm_apply_apply]
      simp only [Int.cast_neg, Int.cast_one, map_neg, map_one, mul_one, mul_neg, sub_neg_eq_add]
      rfl
    · intro b _ hne; rw [r3PosStep1_dBR_of_4 spec r₁ h4 b, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right h4]
    have hsum0 : (∑ b : r3PosB1 w,
        C0.d r₂.val (φ1.symm b).val * Polynomial.C ((-1 : ℤ) : K) * C0.d b.val r₁.val) = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [r3PosStep1_dBR_zero spec r₁ h4 b, mul_zero]
    rw [hsum0, add_zero, sub_zero]

/-- The complex after the first cancellation, with its homotopy equivalence to the original
complex. -/
private def r3PosStep1Bundle (K : Type) [CommRing K] (spec : R3BigonSpec w true) :
    Σ' (C1 : GradedFreePolyComplex K)
       (_ : GradedFreePolyComplex.HomotopyEquiv (braidAnnularDeformedComplex w K) C1)
       (e : C1.Basis ≃ r3PosR1 w),
      (∀ r, C1.hDeg (e.symm r) = (braidAnnularDeformedComplex w K).hDeg r.val) ∧
      (∀ r, C1.qDeg (e.symm r) = (braidAnnularDeformedComplex w K).qDeg r.val) ∧
      (∀ r, C1.aDeg (e.symm r) = (braidAnnularDeformedComplex w K).aDeg r.val) ∧
      (∀ r₂ r₁, C1.d (e.symm r₂) (e.symm r₁) = r3PosDiff1 K spec r₂ r₁) := by
  classical
  let C0 := braidAnnularDeformedComplex w K
  let e1 : C0.Basis ≃ (r3PosA1 w ⊕ r3PosB1 w) ⊕ r3PosR1 w := r3PosStep1E w
  let φ1 := r3PosStep1Phi spec
  have hhDeg1 : ∀ a : r3PosA1 w,
      C0.hDeg (e1.symm (GradedFreePolyComplex.elimInB (φ1 a))) =
        C0.hDeg (e1.symm (GradedFreePolyComplex.elimInA a)) + 1 := fun a =>
    r3_stateCochainDegree_update_false w.closure a.val.fst 2 a.property.right.right
  have hqDeg1 : ∀ a : r3PosA1 w,
      C0.qDeg (e1.symm (GradedFreePolyComplex.elimInB (φ1 a))) =
        C0.qDeg (e1.symm (GradedFreePolyComplex.elimInA a)) := fun ⟨⟨s, l⟩, hs0, hs1, hs2⟩ => by
    -- Unfold `qDeg` to `enhancedQuantumDegree`.
    change w.closure.enhancedQuantumDegree (φ1 ⟨⟨s, l⟩, hs0, hs1, hs2⟩).val =
      w.closure.enhancedQuantumDegree ⟨s, l⟩
    simp only [OrientedPDCode.enhancedQuantumDegree_def, φ1, r3PosStep1Phi, Equiv.coe_fn_mk]
    rw [labelingQuantumDegree_liftTrivialLabel, r3_stateQuantumShift_update_false _ _ _ hs2]
    simp only [↓reduceIte]; ring
  have haDeg1 : ∀ a : r3PosA1 w,
      C0.aDeg (e1.symm (GradedFreePolyComplex.elimInB (φ1 a))) =
        C0.aDeg (e1.symm (GradedFreePolyComplex.elimInA a)) := fun ⟨⟨s, l⟩, hs0, hs1, hs2⟩ => by
    let b := φ1 ⟨⟨s, l⟩, hs0, hs1, hs2⟩
    obtain ⟨hsm0, hsm1, hsm2⟩ :=
      r3Spec_bigon_smoothing spec b.property.left b.property.right.left b.property.right.right.left
    exact enhancedAnnularDegree_liftTrivialLabel (braidAnnularCut w)
      (fun k hk => Function.update_of_ne hk _ _)
      (by rw [b.property.right.right.left]; dsimp only at hs2; rw [hs2]; decide)
      (spec.hcards_two hsm0 hsm1 hsm2).right.right (.inl ⟦w.closure.crossing 0 2⟧)
      (r3Spec_hT_at_2 spec b.property.left b.property.right.left b.property.right.right.left)
      (spec.hess_zero hsm0 hsm1 hsm2) true l
  let C1 := gaussianElimSubComplex C0 e1 φ1 (fun _ => -1) (fun _ => by decide)
    (r3PosStep1_dBA spec) hhDeg1 hqDeg1 haDeg1 Subtype.val (fun _ => rfl)
    (r3PosDiff1 K spec) (r3PosStep1_d_eq spec)
  exact ⟨C1,
    gaussianElimOfSignedEquivSubComplex C0 e1 φ1 (fun _ => -1) (fun _ => by decide)
      (r3PosStep1_dBA spec) hhDeg1 hqDeg1 haDeg1 Subtype.val (fun _ => rfl)
      (r3PosDiff1 K spec) (r3PosStep1_d_eq spec),
    Equiv.refl (r3PosR1 w), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end R3PosHelpers

/-- The remaining states over `(f, t, f)`: the sources of the second cancellation. In these the
small circle is labelled `v_+`. -/
private abbrev r3PosPA2 {n : ℕ} {w : BraidWord n} [NeZero w.length] (r : r3PosR1 w) : Prop :=
  r.val.fst 0 = false ∧ r.val.fst 1 = true ∧ r.val.fst 2 = false

/-- The states over `(f, f, f)`: the targets of the second cancellation. -/
private abbrev r3PosPB2 {n : ℕ} {w : BraidWord n} [NeZero w.length] (r : r3PosR1 w) : Prop :=
  r.val.fst 0 = false ∧ r.val.fst 1 = false ∧ r.val.fst 2 = false

/-- The type of sources of the second cancellation. -/
private abbrev r3PosA2 {n : ℕ} (w : BraidWord n) [NeZero w.length] : Type :=
  {r : r3PosR1 w // r3PosPA2 r}

/-- The type of targets of the second cancellation. -/
private abbrev r3PosB2 {n : ℕ} (w : BraidWord n) [NeZero w.length] : Type :=
  {r : r3PosR1 w // r3PosPB2 r}

/-- A surviving state, as a state remaining after the first cancellation. -/
private def r3PosR2ToR1 {n : ℕ} {w : BraidWord n} [NeZero w.length] (r : r3PosR2 w) : r3PosR1 w :=
  ⟨r.val, r.property.left, fun h =>
    r.property.right.left ⟨h.left, h.right.left, h.right.right.left⟩⟩

/-- The decomposition of the basis for the second cancellation: sources, targets, and the rest. -/
private def r3PosStep2E1 {n : ℕ} (w : BraidWord n) [NeZero w.length] :
    r3PosR1 w ≃ (r3PosA2 w ⊕ r3PosB2 w) ⊕ r3PosR2 w := by
  classical
  exact
    { toFun := fun r =>
        if hA : r3PosPA2 r then .inl (.inl ⟨r, hA⟩)
        else if hB : r3PosPB2 r then .inl (.inr ⟨r, hB⟩)
        else .inr ⟨r.val, r.property.left, hA, hB⟩
      invFun := fun
        | .inl (.inl a) => a.val
        | .inl (.inr b) => b.val
        | .inr r => r3PosR2ToR1 r
      left_inv := fun r => by dsimp only; split_ifs <;> rfl
      right_inv := fun u => by
        dsimp only
        rcases u with (⟨r, hA⟩ | ⟨r, hB⟩) | ⟨x, hx1, hx2, hx3⟩
        · rw [dite_eq_left hA]
        · have hnotA : ¬ r3PosPA2 r := fun h => by
            have := h.right.left; rw [hB.right.left] at this; exact absurd this (by decide)
          rw [dite_eq_right hnotA, dite_eq_left hB]
        · rw [dite_eq_right (show ¬r3PosPA2 (r3PosR2ToR1 ⟨x, hx1, hx2, hx3⟩) from hx2),
            dite_eq_right (show ¬r3PosPB2 (r3PosR2ToR1 ⟨x, hx1, hx2, hx3⟩) from hx3)]; rfl }

section R3PosStep2Helpers

variable {n : ℕ} {w : BraidWord n} [NeZero w.length]

/-- In a source of the second cancellation the small circle is labelled `v_+`. -/
private lemma r3PosA2_lT (a : r3PosA2 w) :
    a.val.val.snd (.inl ⟦w.closure.crossing 0 2⟧) = false := by
  cases h : a.val.val.snd (.inl ⟦w.closure.crossing 0 2⟧)
  · exact rfl
  · exact (a.val.property.right ⟨a.property.left, a.property.right.left,
      a.property.right.right, h⟩).elim

/-- The bijection cancelled second: the edge `(f, t, f) → (f, f, f)` at the crossing `1` merges
the small circle, labelled `v_+`, into another circle and keeps all other labels. -/
private def r3PosStep2Phi (spec : R3BigonSpec w true) : r3PosA2 w ≃ r3PosB2 w where
  toFun := fun ⟨⟨⟨s, l⟩, _⟩, hs0, hs1, hs2⟩ =>
    let s₂ := Function.update s 1 false
    have h0 : s₂ 0 = false := (Function.update_of_ne (r3Spec_ne_01 spec) _ _).trans hs0
    have h1 : s₂ 1 = false := Function.update_self _ _ _
    have h2 : s₂ 2 = false := (Function.update_of_ne (r3Spec_ne_12 spec).symm _ _).trans hs2
    have hcard : #(w.closure.toPDCode.circlesAt s 1) = 2 := by
      obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs0 hs1 hs2
      exact (spec.hcards_two hsm0 hsm1 hsm2).right.left
    let f := trivialCircleSaddleEquiv w.closure.toPDCode
      (fun k hk => (Function.update_of_ne hk _ _).symm)
      (by dsimp only at hs1; rw [hs1, Function.update_self]; decide) hcard
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_1 spec hs0 hs1 hs2)
    ⟨⟨⟨s₂, fun C => l (f.symm C).val⟩,
      fun h => absurd (h1.symm.trans h.right.left) (by decide),
      fun h => absurd (h1.symm.trans h.right.left) (by decide)⟩,
      h0, h1, h2⟩
  invFun := fun ⟨⟨⟨s, l⟩, _⟩, hs0, hs1, hs2⟩ =>
    let s₁ := Function.update s 1 true
    have h0 : s₁ 0 = false := (Function.update_of_ne (r3Spec_ne_01 spec) _ _).trans hs0
    have h1 : s₁ 1 = true := Function.update_self _ _ _
    have h2 : s₁ 2 = false := (Function.update_of_ne (r3Spec_ne_12 spec).symm _ _).trans hs2
    have hcard : #(w.closure.toPDCode.circlesAt s₁ 1) = 2 := by
      obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec h0 h1 h2
      exact (spec.hcards_two hsm0 hsm1 hsm2).right.left
    let l₁ := liftTrivialLabel w.closure.toPDCode (fun k hk => Function.update_of_ne hk _ _)
      (by dsimp only [s₁]; rw [Function.update_self]; dsimp only at hs1; rw [hs1]; decide) hcard
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_1 spec h0 h1 h2) false l
    ⟨⟨⟨s₁, l₁⟩,
      fun h => absurd (h2.symm.trans h.right.right) (by decide),
      fun h => by
        have hself : l₁ (.inl ⟦w.closure.crossing 0 2⟧) = false :=
          liftTrivialLabel_self _ _ _ _ _ _ _ _
        exact absurd (hself.symm.trans h.right.right.right) (by decide)⟩,
      h0, h1, h2⟩
  left_inv := fun a => Subtype.ext (Subtype.ext <|
    r3_lift_unlift w.closure.toPDCode (s := a.val.val.fst) (c := 1) (b := true)
      a.property.right.left false _ _ _ _ _ _ _ _ a.val.val.snd (r3PosA2_lT a))
  right_inv := fun b => Subtype.ext (Subtype.ext <|
    r3_unlift_lift w.closure.toPDCode (s := b.val.val.fst) (c := 1) (b := false)
      b.property.right.left false _ _ _ _ _ _ _ b.val.val.snd)

/-- The component of the differential from the remaining states over `(f, t, f)` to the states
over `(f, f, f)` is `-1` times the bijection `r3PosStep2Phi`. -/
private lemma r3PosStep2_dBA (spec : R3BigonSpec w true) (b : r3PosB2 w) (a : r3PosA2 w) :
    (braidAnnularDeformedComplex w K).d b.val.val a.val.val =
      if r3PosStep2Phi spec a = b then Polynomial.C (((-1 : ℤ) : K)) else 0 := by
  have hl1T := r3PosA2_lT a
  rcases a with ⟨⟨⟨s₁, l₁⟩, haR⟩, hs1_0, hs1_1, hs1_2⟩
  rcases b with ⟨⟨⟨s₂, l₂⟩, hbR⟩, hs2_0, hs2_1, hs2_2⟩
  dsimp only at hs1_0 hs1_1 hs1_2 hs2_0 hs2_1 hs2_2 hl1T
  -- Unfold `braidAnnularDeformedComplex`.
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d
    ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = _
  by_cases hst : ∀ k, k ≠ 1 → s₁ k = s₂ k
  · have hs1_eq : s₁ = Function.update s₂ 1 true := by
      funext k; by_cases hk : k = 1
      · subst hk; rw [Function.update_self, hs1_1]
      · rw [Function.update_of_ne hk, hst k hk]
    obtain ⟨hsm0, hsm1, hsm2⟩ := r3Spec_bigon_smoothing spec hs1_0 hs1_1 hs1_2
    have htm := trivialMerge_d_entry (K := K) w.closure w.isPlanar_closure (braidAnnularCut w)
      hs1_1 hs2_1 hst (spec.hcards_two hsm0 hsm1 hsm2).right.left
      (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_1 spec hs1_0 hs1_1 hs1_2)
      (spec.hess_zero hsm0 hsm1 hsm2) l₁ hl1T l₂
    rw [r3Spec_card_false_lt_one spec hs1_0, pow_one] at htm
    rw [htm]
    have hiff : (l₁ = liftTrivialLabel w.closure.toPDCode hst
        (by rw [hs1_1, hs2_1]; decide) (spec.hcards_two hsm0 hsm1 hsm2).right.left
        (.inl ⟦w.closure.crossing 0 2⟧) (r3Spec_hT_at_1 spec hs1_0 hs1_1 hs1_2) false l₂) ↔
        r3PosStep2Phi spec ⟨⟨⟨s₁, l₁⟩, haR⟩, hs1_0, hs1_1, hs1_2⟩ =
          ⟨⟨⟨s₂, l₂⟩, hbR⟩, hs2_0, hs2_1, hs2_2⟩ := by
      rw [← Equiv.eq_symm_apply]
      constructor
      · intro hl; apply Subtype.ext; apply Subtype.ext
        refine Sigma.ext hs1_eq ?_
        subst hs1_eq; exact heq_of_eq hl
      · intro hEq
        have h := congrArg (fun u : r3PosA2 w => u.val.val) hEq
        have h2 : HEq l₁ ((r3PosStep2Phi spec).symm
            ⟨⟨⟨s₂, l₂⟩, hbR⟩, hs2_0, hs2_1, hs2_2⟩).val.val.snd := by
          cases h; exact HEq.rfl
        have : Function.update s₂ 1 true = s₁ := hs1_eq.symm
        subst this; exact eq_of_heq h2
    simp only [hiff]
  · have hnotedge := r3_not_edge_of_ne (a := 1) (by rw [hs1_1, hs2_1]; decide) hst
    have hne : r3PosStep2Phi spec ⟨⟨⟨s₁, l₁⟩, haR⟩, hs1_0, hs1_1, hs1_2⟩ ≠
        ⟨⟨⟨s₂, l₂⟩, hbR⟩, hs2_0, hs2_1, hs2_2⟩ := by
      intro hEq; apply hst; intro k hk
      have h := congrFun (congrArg (fun u : r3PosB2 w => u.val.val.fst) hEq) k
      change Function.update s₁ 1 false k = s₂ k at h -- unfold `r3PosStep2Phi` state
      rw [Function.update_of_ne hk] at h; exact h
    rw [ite_eq_right hne]
    exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w hnotedge

/-- No differential goes from a source of the second cancellation to a surviving state, so the
second cancellation does not change the differential on the surviving states. -/
private lemma r3PosStep2_dRA_zero (spec : R3BigonSpec w true) (r : r3PosR2 w) (a : r3PosA2 w) :
    (braidAnnularDeformedComplex w K).d r.val a.val.val = 0 := by
  have hnotedge : ¬ ∃ c : Fin w.length, a.val.val.fst c = true ∧ r.val.fst c = false ∧
      ∀ k, k ≠ c → a.val.val.fst k = r.val.fst k := by
    rintro ⟨c, hc0, hc1, hstc⟩
    by_cases h0 : c = 0
    · subst h0; rw [a.property.left] at hc0; exact absurd hc0 (by decide)
    · by_cases h1 : c = 1
      · subst h1
        exact r.property.right.right ⟨(hstc 0 (r3Spec_ne_01 spec)).symm.trans a.property.left, hc1,
          (hstc 2 (r3Spec_ne_12 spec).symm).symm.trans a.property.right.right⟩
      · by_cases h2 : c = 2
        · subst h2; rw [a.property.right.right] at hc0; exact absurd hc0 (by decide)
        · exact r.property.right.left ⟨(hstc 0 (Ne.symm h0)).symm.trans a.property.left,
            (hstc 1 (Ne.symm h1)).symm.trans a.property.right.left,
            (hstc 2 (Ne.symm h2)).symm.trans a.property.right.right⟩
  exact braidAnnularDeformedComplex_d_eq_zero_of_not_edge w hnotedge

end R3PosStep2Helpers

/-- The reduced complex of a braid word `w` satisfying `R3BigonSpec w true`: a complex `C2`
homotopy equivalent to `braidAnnularDeformedComplex w K`, whose basis is identified with the
surviving enhanced states `r3PosR2 w`, with the gradings of the original complex and with
differential `r3PosDiff K spec`. It is obtained by the two Gaussian eliminations described in the
module docstring. -/
def r3PosReduceBundle (K : Type) [CommRing K] {n : ℕ} {w : BraidWord n} [NeZero w.length]
    (spec : R3BigonSpec w true) :
    Σ' (C2 : GradedFreePolyComplex K)
       (_ : GradedFreePolyComplex.HomotopyEquiv (braidAnnularDeformedComplex w K) C2)
       (e : C2.Basis ≃ r3PosR2 w),
      (∀ r, C2.hDeg (e.symm r) = (braidAnnularDeformedComplex w K).hDeg r.val) ∧
      (∀ r, C2.qDeg (e.symm r) = (braidAnnularDeformedComplex w K).qDeg r.val) ∧
      (∀ r, C2.aDeg (e.symm r) = (braidAnnularDeformedComplex w K).aDeg r.val) ∧
      (∀ r₂ r₁, C2.d (e.symm r₂) (e.symm r₁) = r3PosDiff K spec r₂ r₁) := by
  classical
  let C0 := braidAnnularDeformedComplex w K
  obtain ⟨C1, he1, eC1, hC1h, hC1q, hC1a, hC1d⟩ := r3PosStep1Bundle K spec
  let e2 : C1.Basis ≃ (r3PosA2 w ⊕ r3PosB2 w) ⊕ r3PosR2 w := eC1.trans (r3PosStep2E1 w)
  let φ2 := r3PosStep2Phi spec
  have he2_A : ∀ a : r3PosA2 w, e2.symm (GradedFreePolyComplex.elimInA a) = eC1.symm a.val :=
    fun _ => rfl
  have he2_B : ∀ b : r3PosB2 w, e2.symm (GradedFreePolyComplex.elimInB b) = eC1.symm b.val :=
    fun _ => rfl
  have he2_R : ∀ r : r3PosR2 w,
      e2.symm (GradedFreePolyComplex.elimInR r) = eC1.symm (r3PosR2ToR1 r) := fun _ => rfl
  have hC1d_not4 : ∀ (r₂ r₁ : r3PosR1 w), r₁.val.fst 0 = false →
      C1.d (eC1.symm r₂) (eC1.symm r₁) = C0.d r₂.val r₁.val := fun r₂ r₁ h0 => by
    rw [hC1d]
    change C0.d r₂.val r₁.val + _ = _ -- unfold `r3PosDiff1`
    have hnot4 : ¬ (r₁.val.fst 0 = true ∧ r₁.val.fst 1 = true ∧ r₁.val.fst 2 = false) := fun h => by
      rw [h0] at h; exact absurd h.left (by decide)
    rw [dite_eq_right hnot4, add_zero]
  have hdBA2 : ∀ (b : r3PosB2 w) (a : r3PosA2 w),
      C1.d (e2.symm (GradedFreePolyComplex.elimInB b))
        (e2.symm (GradedFreePolyComplex.elimInA a)) =
      if φ2 a = b then Polynomial.C (((-1 : ℤ) : K)) else 0 := fun b a => by
    rw [he2_B, he2_A, hC1d_not4 b.val a.val a.property.left]; exact r3PosStep2_dBA spec b a
  have hhDeg2 : ∀ a : r3PosA2 w,
      C1.hDeg (e2.symm (GradedFreePolyComplex.elimInB (φ2 a))) =
        C1.hDeg (e2.symm (GradedFreePolyComplex.elimInA a)) + 1 := fun a => by
    rw [he2_B, he2_A, hC1h, hC1h]
    exact r3_stateCochainDegree_update_false w.closure a.val.val.fst 1 a.property.right.left
  have hq_inv : ∀ b : r3PosB2 w, C0.qDeg (φ2.symm b).val.val = C0.qDeg b.val.val :=
    fun ⟨⟨⟨s, l⟩, _⟩, hs0, hs1, hs2⟩ => by
      dsimp only at hs0 hs1 hs2
      -- Unfold `qDeg` to `enhancedQuantumDegree`.
      change w.closure.enhancedQuantumDegree (φ2.symm ⟨⟨⟨s, l⟩, _⟩, hs0, hs1, hs2⟩).val.val =
        w.closure.enhancedQuantumDegree ⟨s, l⟩
      simp only [OrientedPDCode.enhancedQuantumDegree_def, φ2, r3PosStep2Phi, Equiv.coe_fn_symm_mk]
      rw [labelingQuantumDegree_liftTrivialLabel]
      have hupd : Function.update (Function.update s 1 true) 1 false = s := by
        rw [Function.update_idem, ← hs1, Function.update_eq_self]
      have hshift := r3_stateQuantumShift_update_false w.closure
        (Function.update s 1 true) 1 (Function.update_self _ _ _)
      rw [hupd] at hshift
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  have hqDeg2 : ∀ a : r3PosA2 w,
      C1.qDeg (e2.symm (GradedFreePolyComplex.elimInB (φ2 a))) =
        C1.qDeg (e2.symm (GradedFreePolyComplex.elimInA a)) := fun a => by
    rw [he2_B, he2_A, hC1q, hC1q, ← hq_inv (φ2 a), Equiv.symm_apply_apply]
  have ha_inv : ∀ b : r3PosB2 w, C0.aDeg (φ2.symm b).val.val = C0.aDeg b.val.val :=
    fun ⟨⟨⟨s, l⟩, _⟩, hs0, hs1, hs2⟩ => by
      let a := φ2.symm ⟨⟨⟨s, l⟩, _⟩, hs0, hs1, hs2⟩
      obtain ⟨hsm0, hsm1, hsm2⟩ :=
        r3Spec_bigon_smoothing spec a.property.left a.property.right.left a.property.right.right
      exact enhancedAnnularDegree_liftTrivialLabel (braidAnnularCut w)
        (fun k hk => Function.update_of_ne hk _ _)
        (by rw [a.property.right.left]; dsimp only at hs1; rw [hs1]; decide)
        (spec.hcards_two hsm0 hsm1 hsm2).right.left (.inl ⟦w.closure.crossing 0 2⟧)
        (r3Spec_hT_at_1 spec a.property.left a.property.right.left a.property.right.right)
        (spec.hess_zero hsm0 hsm1 hsm2) false l
  have haDeg2 : ∀ a : r3PosA2 w,
      C1.aDeg (e2.symm (GradedFreePolyComplex.elimInB (φ2 a))) =
        C1.aDeg (e2.symm (GradedFreePolyComplex.elimInA a)) := fun a => by
    rw [he2_B, he2_A, hC1a, hC1a, ← ha_inv (φ2 a), Equiv.symm_apply_apply]
  have hd2_eq : r3PosDiff K spec =
      C1.elimBlockMat e2 GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInR -
      C1.elimBlockMat e2 GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
      signedEquivInvMat φ2 (fun _ => -1) *
      C1.elimBlockMat e2 GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR := by
    apply Matrix.ext; intro r₂ r₁
    simp only [Matrix.sub_apply, Matrix.mul_apply, GradedFreePolyComplex.elimBlockMat,
      Matrix.of_apply]
    have hzero : (∑ b : r3PosB2 w,
        (∑ a : r3PosA2 w, C1.d (e2.symm (GradedFreePolyComplex.elimInR r₂))
            (e2.symm (GradedFreePolyComplex.elimInA a)) * signedEquivInvMat φ2 (fun _ => -1) a b) *
          C1.d (e2.symm (GradedFreePolyComplex.elimInB b))
            (e2.symm (GradedFreePolyComplex.elimInR r₁))) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        rw [Finset.sum_eq_zero fun a _ => by
          rw [he2_R, he2_A, hC1d_not4 (r3PosR2ToR1 r₂) a.val a.property.left]
          dsimp only [r3PosR2ToR1]
          rw [r3PosStep2_dRA_zero spec r₂ a, zero_mul], zero_mul]
    rw [hzero, sub_zero, he2_R, he2_R, hC1d]
    rfl
  let C2 := gaussianElimSubComplex C1 e2 φ2 (fun _ => -1) (fun _ => by decide)
    hdBA2 hhDeg2 hqDeg2 haDeg2 (fun r => eC1.symm (r3PosR2ToR1 r)) (fun _ => rfl)
    (r3PosDiff K spec) hd2_eq
  exact ⟨C2,
    he1.trans (gaussianElimOfSignedEquivSubComplex C1 e2 φ2 (fun _ => -1) (fun _ => by decide)
      hdBA2 hhDeg2 hqDeg2 haDeg2 (fun r => eC1.symm (r3PosR2ToR1 r)) (fun _ => rfl)
      (r3PosDiff K spec) hd2_eq),
    Equiv.refl (r3PosR2 w),
    fun r => by change C1.hDeg (eC1.symm (r3PosR2ToR1 r)) = _; exact hC1h (r3PosR2ToR1 r), -- hDeg
    fun r => by change C1.qDeg (eC1.symm (r3PosR2ToR1 r)) = _; exact hC1q (r3PosR2ToR1 r), -- qDeg
    fun r => by change C1.aDeg (eC1.symm (r3PosR2ToR1 r)) = _; exact hC1a (r3PosR2ToR1 r), -- aDeg
    fun _ _ => rfl⟩

end R3PosReduce

end Papers.arxiv_1505_04484
