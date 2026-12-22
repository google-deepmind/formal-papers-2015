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

public import Papers.arxiv_1505_04484.Examples
public import TauCeti.KnotTheory.BraidWord.Stabilization
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge

/-!
# The conjectures of Section 4

This module states the two conjectures that close Hunt, Keese, Licata and Morrison, *Computing
annular Khovanov homology* (`arXiv:1505.04484v1`). They are open, so each is a `Prop`, not a
theorem.

* `Conjecture_4_1`: the stabilized unknot `σ_n^{ε_n} ⋯ σ_1^{ε_1}` (`stabilizedUnknot`) has
  `dim W_0 = z^{-∑ ε_i} (q z + q^{-1} z^{-1})`.
* `Conjecture_4_2`: the spectral sequence from sutured annular Khovanov homology to Khovanov
  homology collapses immediately, that is, `W_k = 0` for all `k ≥ 2`.

Conjecture 4.2 is stated for all annular link diagrams, so it quantifies over planar diagrams
with an `AnnularCut` satisfying `AnnularCut.IsAnnularRay`. We prove that the closure of every
braid word, with its standard cut, is such a diagram (`braidAnnularCut_isAnnularRay`), which gives
the specialization `Conjecture_4_2.braid` to closed braids.

The base cases of both conjectures, for the 1-strand unknot, are proved in `Unknot.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

section Conjectures

/-! ### The stabilized unknot and Conjecture 4.1 -/

/-- The stabilized unknot `σ_n^{ε_n} σ_{n-1}^{ε_{n-1}} ⋯ σ_1^{ε_1}` on `n + 1` strands, built by
iterating `TauCeti.BraidWord.stabilize` on the 1-strand unknot `[] : BraidWord 1`. For
`εs = [ε_n, ..., ε_1]`, the rightmost stabilization `ε_1` is applied first (`σ_1^{ε_1}`) and
`ε_n` is applied last (`σ_n^{ε_n}`). -/
@[expose] def stabilizedUnknot : (εs : List ℤˣ) → BraidWord (εs.length + 1)
  | [] => []
  | ε :: εs => (stabilizedUnknot εs).stabilize ε

/-- The Section 3 stabilized unknot example `Stabilization[BR[1, {}], {-1, -1, 1, -1}]` agrees
with `stabilizedUnknot [-1, 1, -1, -1]`. -/
theorem stabilizedUnknot_example_eq :
    stabilizedUnknot [-1, 1, -1, -1] = stabUnknotEx := by
  simp [stabilizedUnknot, stabUnknotEx, BraidWord.stabilize_def, BraidWord.strandIncl_def]

/-- Sum of stabilization signs `∑ ε_i` for a sign list `εs : List ℤˣ`. -/
@[expose] def signSum (εs : List ℤˣ) : ℤ :=
  (εs.map fun u : ℤˣ => (u : ℤ)).sum

/-- **Conjecture 4.1**: the stabilized unknot `σ_n^{ε_n} σ_{n-1}^{ε_{n-1}} ⋯ σ_1^{ε_1}`, where
`ε_i = ±1`, has `dim W_0 = z^{-∑ ε_i} (q z + q^{-1} z^{-1})`.

That is, `W_0` is one-dimensional in the tridegrees `(0, 1, 1 - ∑ ε_i)` and
`(0, -1, -1 - ∑ ε_i)` and zero in all others. As in the paper, the ground field is `ℚ`. -/
def Conjecture_4_1 : Prop :=
  ∀ (εs : List ℤˣ) (s q a : ℤ),
    braidDimW (stabilizedUnknot εs) ℚ 0 s q a =
      if s = 0 ∧ ((q = 1 ∧ a = 1 - signSum εs) ∨ (q = -1 ∧ a = -1 - signSum εs)) then 1 else 0

/-! ### The standard cut of a braid closure is an annular ray

Conjecture 4.2 concerns annular link diagrams, that is, planar diagrams with a cut satisfying
`AnnularCut.IsAnnularRay`. This part shows that the closure of a braid word `w`, with the cut
`braidAnnularCut w` crossing the closing arcs of all strands, is such a diagram.

A connected component `O` of the closure occupies a set of consecutive strands `a, ..., b + 1`
(`OccupiesStrands`, `exists_occupiesStrands`). The cut crosses `O` in the closing arcs of these
strands, and the closing arcs of two adjacent strands joined by a crossing border a common face.
So in the mod 2 count of the cut arcs on the boundary of a face of `O`, the contributions of
adjacent closing arcs cancel, and only the face to the left of strand `a` and the face to the
right of strand `b + 1` remain (`OccupiesStrands.faceCoboundary_eq_one_iff`). -/

/-- Telescoping sum in `ZMod 2`: for `fL, fR : ℕ → ZMod 2` with `fR k = fL (k + 1)` on `[a, b]`,
`∑ k ∈ Icc a (b + 1), (fL k + fR k) = fL a + fR (b + 1)`. -/
private theorem zmod2_telescope_Icc (a b : ℕ) (hab : a ≤ b) (fL fR : ℕ → ZMod 2)
    (hstep : ∀ k, a ≤ k → k ≤ b → fR k = fL (k + 1)) :
    ∑ k ∈ Finset.Icc a (b + 1), (fL k + fR k) = fL a + fR (b + 1) := by
  have hself : ∀ x : ZMod 2, x + x = 0 := by decide
  induction b, hab using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc a (a + 1) = {a, a + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_pair (by omega), hstep a le_rfl le_rfl]
    linear_combination hself (fL (a + 1))
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc a (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp),
      ih fun k hk1 hk2 => hstep k hk1 (Nat.le_succ_of_le hk2),
      hstep (m + 1) (Nat.le_succ_of_le hm) le_rfl]
    linear_combination hself (fL (m + 1 + 1))

/-- A level is used by `w` when it is the level of some letter of `w`. -/
private theorem mem_usedLevels_iff_exists_getElem {n : ℕ} (w : BraidWord n) (r : Fin (n - 1)) :
    r ∈ w.usedLevels ↔ ∃ j : Fin w.length, w[j.val].fst = r := by
  rw [BraidWord.mem_usedLevels]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨w[j.val], List.getElem_mem j.isLt, rfl⟩

/-- The connected component of the closure of `w` containing the half-edge `h`. -/
private abbrev orbitOf {n : ℕ} (w : BraidWord n) (h : Fin (4 * w.length)) :
    w.closure.toPDCode.toPermutationTriple.MonodromyOrbit :=
  Quotient.mk _ h

/-- The four half-edges at a crossing lie in the same connected component. -/
private theorem orbitOf_crossingSlot {n : ℕ} (w : BraidWord n) (j : Fin w.length) (s : Fin 4) :
    orbitOf w (PDCode.crossingSlotEquiv w.length (j, s)) =
      orbitOf w (PDCode.crossingSlotEquiv w.length (j, 0)) := by
  refine Quotient.sound ((BraidWord.mem_orbit_monodromyGroup_closure_iff w j j 0 s).mpr ?_)
  intro r hr1 hr2
  have hr : r = w[j.val].fst := le_antisymm (by simpa using hr2) (by simpa using hr1)
  exact hr ▸ (mem_usedLevels_iff_exists_getElem w _).mpr ⟨j, rfl⟩

/-- The connected component `O` of the closure of `w` occupies the strands `a, ..., b + 1`: every
level from `a` to `b` carries a crossing, and the closing arc of a strand `p` lies on `O` exactly
when `a ≤ p ≤ b + 1`. -/
private structure OccupiesStrands {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) (a b : Fin (n - 1)) : Prop where
  le : a ≤ b
  used : ∀ r : Fin (n - 1), a ≤ r → r ≤ b → r ∈ w.usedLevels
  orbitOf_closingHalfEdge_eq_iff : ∀ (p : Fin n) (hp : w.crossingsAt p ≠ []),
    orbitOf w (w.closingHalfEdge p hp) = O ↔ a.val ≤ p.val ∧ p.val ≤ b.val + 1

/-- If the levels from `a` to `b` are the levels of the crossings of the component `O`, then the
closing arc of a strand `p` lies on `O` exactly when `a ≤ p ≤ b + 1`. -/
private theorem orbitOf_closingHalfEdge_eq_iff {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit)
    {a b : Fin (n - 1)} (hab : a ≤ b) {ja : Fin w.length}
    (hja_O : orbitOf w (PDCode.crossingSlotEquiv w.length (ja, 0)) = O)
    (hja_a : w[ja.val].fst = a)
    (hused : ∀ r : Fin (n - 1), a ≤ r → r ≤ b → r ∈ w.usedLevels)
    (hbounds : ∀ {j : Fin w.length},
      orbitOf w (PDCode.crossingSlotEquiv w.length (j, 0)) = O →
        a ≤ w[j.val].fst ∧ w[j.val].fst ≤ b)
    (p : Fin n) (hp : w.crossingsAt p ≠ []) :
    orbitOf w (w.closingHalfEdge p hp) = O ↔ a.val ≤ p.val ∧ p.val ≤ b.val + 1 := by
  -- The closing arc of the strand `p` starts at the last crossing `j` on that strand, and `p` is
  -- the left or the right strand of `j`.
  set j := (w.crossingsAt p).getLast hp
  have hclosing : orbitOf w (w.closingHalfEdge p hp) =
      orbitOf w (PDCode.crossingSlotEquiv w.length (j, 0)) := by
    rw [BraidWord.closingHalfEdge_def, w.crossing_closure]
    exact orbitOf_crossingSlot w j _
  have hj_mem : j ∈ w.crossingsAt p := List.getLast_mem hp
  have hp_cases : p.val = w[j.val].fst.val ∨ p.val = w[j.val].fst.val + 1 := by
    rcases w.mem_crossingsAt.mp hj_mem with hp1 | hp2
    · left; simp [hp1]
    · right; simp [hp2]
  have hab' : a.val ≤ b.val := Fin.le_def.mp hab
  rw [hclosing]
  constructor
  · intro hO
    obtain ⟨h1, h2⟩ := hbounds hO
    have h1' : a.val ≤ w[j.val].fst.val := Fin.le_def.mp h1
    have h2' : w[j.val].fst.val ≤ b.val := Fin.le_def.mp h2
    omega
  · rintro ⟨h1, h2⟩
    rw [← hja_O]
    refine Quotient.sound
      ((BraidWord.mem_orbit_monodromyGroup_closure_iff w ja j 0 0).mpr fun r hr1 hr2 => ?_)
    -- A level `r` between the levels of `ja` and `j` is the level of `j` or lies in `[a, b]`.
    rw [hja_a] at hr1 hr2
    by_cases hr : r = w[j.val].fst
    · exact hr ▸ (mem_usedLevels_iff_exists_getElem w _).mpr ⟨j, rfl⟩
    · have hne : r.val ≠ w[j.val].fst.val := fun h => hr (Fin.ext h)
      have hlo : a.val ≤ r.val ∨ w[j.val].fst.val ≤ r.val :=
        (min_le_iff.mp hr1).imp Fin.le_def.mp Fin.le_def.mp
      have hhi : r.val ≤ a.val ∨ r.val ≤ w[j.val].fst.val :=
        (le_max_iff.mp hr2).imp Fin.le_def.mp Fin.le_def.mp
      exact hused r (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega))

/-- Every connected component of the closure of a braid word occupies a set of consecutive
strands: `a` and `b` are the least and the greatest level of a crossing of the component. -/
private theorem exists_occupiesStrands {n : ℕ} (w : BraidWord n)
    (O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit) :
    ∃ a b : Fin (n - 1), OccupiesStrands w O a b := by
  classical
  obtain ⟨h0, hO0⟩ := Quotient.exists_rep O
  obtain ⟨⟨j₀, s₀⟩, rfl⟩ := (PDCode.crossingSlotEquiv w.length).surjective h0
  -- The set `L` of levels of the crossings of `O` is nonempty.
  let L : Finset (Fin (n - 1)) :=
    (Finset.univ.filter fun j : Fin w.length =>
      orbitOf w (PDCode.crossingSlotEquiv w.length (j, 0)) = O).image fun j => w[j.val].fst
  have hmem : ∀ {j : Fin w.length},
      orbitOf w (PDCode.crossingSlotEquiv w.length (j, 0)) = O → w[j.val].fst ∈ L := fun hj =>
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have hL : L.Nonempty := ⟨_, hmem ((orbitOf_crossingSlot w j₀ s₀).symm.trans hO0)⟩
  -- Its minimum `a` and maximum `b` are attained at crossings `ja` and `jb` of `O`.
  obtain ⟨ja, hja_mem, hja_a⟩ := Finset.mem_image.mp (L.min'_mem hL)
  obtain ⟨jb, hjb_mem, hjb_b⟩ := Finset.mem_image.mp (L.max'_mem hL)
  have hja_O := (Finset.mem_filter.mp hja_mem).right
  have hjb_O := (Finset.mem_filter.mp hjb_mem).right
  have hab : L.min' hL ≤ L.max' hL := L.min'_le _ (L.max'_mem hL)
  -- Since `ja` and `jb` lie on the same component, every level between them is used.
  have hused : ∀ r : Fin (n - 1), L.min' hL ≤ r → r ≤ L.max' hL → r ∈ w.usedLevels := by
    have h := (BraidWord.mem_orbit_monodromyGroup_closure_iff w ja jb 0 0).mp
      (Quotient.exact (hjb_O.trans hja_O.symm))
    rwa [hja_a, hjb_b, min_eq_left hab, max_eq_right hab] at h
  exact ⟨L.min' hL, L.max' hL, hab, hused,
    orbitOf_closingHalfEdge_eq_iff w O hab hja_O hja_a hused fun hj =>
      ⟨L.min'_le _ (hmem hj), L.le_max' _ (hmem hj)⟩⟩

namespace OccupiesStrands

variable {n : ℕ} {w : BraidWord n} {O : w.closure.toPDCode.toPermutationTriple.MonodromyOrbit}
  {a b : Fin (n - 1)}

/-- Each of the strands `a, ..., b + 1` passes through a crossing. -/
private theorem crossingsAt_ne_nil (h : OccupiesStrands w O a b) (k : ℕ)
    (hk : a.val ≤ k ∧ k ≤ b.val + 1) : w.crossingsAt ⟨k, by omega⟩ ≠ [] := by
  have hab : a.val ≤ b.val := Fin.le_def.mp h.le
  -- The strand `k` is the left strand of a crossing at level `k`, or `k = b + 1` is the right
  -- strand of a crossing at level `b`.
  obtain ⟨r, hr, hkr⟩ : ∃ r : Fin (n - 1), r ∈ w.usedLevels ∧ (k = r.val ∨ k = r.val + 1) := by
    by_cases hkb : k ≤ b.val
    · exact ⟨⟨k, by omega⟩, h.used _ (Fin.le_def.mpr hk.left) (Fin.le_def.mpr hkb), Or.inl rfl⟩
    · exact ⟨b, h.used b h.le le_rfl, Or.inr (by omega)⟩
  obtain ⟨j, rfl⟩ := (mem_usedLevels_iff_exists_getElem w r).mp hr
  refine List.ne_nil_of_mem ((w.mem_crossingsAt (j := j)).mpr ?_)
  rcases hkr with hk0 | hk1
  · exact Or.inl (Fin.ext (by simp [hk0]))
  · exact Or.inr (Fin.ext (by simp [hk1]))

private theorem left_mem (h : OccupiesStrands w O a b) : a.val ≤ a.val ∧ a.val ≤ b.val + 1 :=
  ⟨le_rfl, (Fin.le_def.mp h.le).trans (Nat.le_succ _)⟩

private theorem right_mem (h : OccupiesStrands w O a b) :
    a.val ≤ b.val + 1 ∧ b.val + 1 ≤ b.val + 1 :=
  ⟨(Fin.le_def.mp h.le).trans (Nat.le_succ _), le_rfl⟩

/-- The half-edge of the closing arc of the strand `k`, for `a ≤ k ≤ b + 1`, crossed by the
cut. -/
private def closing (h : OccupiesStrands w O a b) (k : ℕ) (hk : a.val ≤ k ∧ k ≤ b.val + 1) :
    Fin (4 * w.length) :=
  w.closingHalfEdge ⟨k, by omega⟩ (h.crossingsAt_ne_nil k hk)

/-- The face to the left of the closing arc of the strand `k`. -/
private def leftFace (h : OccupiesStrands w O a b) (k : ℕ) (hk : a.val ≤ k ∧ k ≤ b.val + 1) :
    w.closure.toPDCode.Face :=
  w.closure.toPDCode.face (h.closing k hk)

/-- The face to the right of the closing arc of the strand `k`. -/
private def rightFace (h : OccupiesStrands w O a b) (k : ℕ) (hk : a.val ≤ k ∧ k ≤ b.val + 1) :
    w.closure.toPDCode.Face :=
  w.closure.toPDCode.face (w.closure.toPDCode.edgePair.val (h.closing k hk))

private theorem faceOrbit_leftFace (h : OccupiesStrands w O a b) (k : ℕ)
    (hk : a.val ≤ k ∧ k ≤ b.val + 1) :
    AnnularCut.faceOrbit w.closure.toPDCode (h.leftFace k hk) = O := by
  rw [leftFace, AnnularCut.faceOrbit_face]
  exact (h.orbitOf_closingHalfEdge_eq_iff _ _).mpr hk

private theorem faceOrbit_rightFace (h : OccupiesStrands w O a b) (k : ℕ)
    (hk : a.val ≤ k ∧ k ≤ b.val + 1) :
    AnnularCut.faceOrbit w.closure.toPDCode (h.rightFace k hk) = O := by
  rw [rightFace, AnnularCut.faceOrbit_face_edgePair]
  exact h.faceOrbit_leftFace k hk

/-- The closing arcs of two adjacent strands `k` and `k + 1`, with `a ≤ k ≤ b`, border a common
face: the face to the right of the first is the face to the left of the second. -/
private theorem rightFace_eq_leftFace_succ (h : OccupiesStrands w O a b) {k : ℕ}
    (hk1 : a.val ≤ k) (hk2 : k ≤ b.val) :
    h.rightFace k ⟨hk1, by omega⟩ = h.leftFace (k + 1) ⟨by omega, by omega⟩ := by
  obtain ⟨j, hj⟩ := (mem_usedLevels_iff_exists_getElem w ⟨k, by omega⟩).mp
    (h.used ⟨k, by omega⟩ (Fin.le_def.mpr hk1) (Fin.le_def.mpr hk2))
  have hs1 : BraidGroup.strand (⟨k, by omega⟩ : Fin (n - 1)) = ⟨k, by omega⟩ :=
    Fin.ext (by simp)
  have hs2 : BraidGroup.strandSucc (⟨k, by omega⟩ : Fin (n - 1)) = ⟨k + 1, by omega⟩ :=
    Fin.ext (by simp)
  have hface := w.face_edgePair_closingHalfEdge_eq_of_exists ⟨k, by omega⟩
    (hs1 ▸ h.crossingsAt_ne_nil k ⟨hk1, by omega⟩)
    (hs2 ▸ h.crossingsAt_ne_nil (k + 1) ⟨by omega, by omega⟩) ⟨j, hj⟩
  simp only [hs1, hs2] at hface
  exact hface

/-- The half-edges of the cut on the component `O` are the closing half-edges of the strands
`a, ..., b + 1`. -/
private theorem sum_rayHalfEdges_eq (h : OccupiesStrands w O a b)
    [DecidablePred fun x => orbitOf w x = O] (g : Fin (4 * w.length) → ZMod 2) :
    ∑ x ∈ (braidAnnularCut w).rayHalfEdges with orbitOf w x = O, g x =
      ∑ k ∈ Finset.Icc a.val (b.val + 1),
        if hk : a.val ≤ k ∧ k ≤ b.val + 1 then g (h.closing k hk) else 0 := by
  symm
  refine Finset.sum_bij (fun k hk => h.closing k (Finset.mem_Icc.mp hk)) ?_ ?_ ?_ ?_
  · intro k hk
    have hkm := Finset.mem_Icc.mp hk
    refine Finset.mem_filter.mpr ⟨?_, (h.orbitOf_closingHalfEdge_eq_iff _ _).mpr hkm⟩
    simp only [braidAnnularCut, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨⟨k, by omega⟩, by simp [closing, h.crossingsAt_ne_nil k hkm]⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    exact w.closingHalfEdge_ne (h.crossingsAt_ne_nil k₁ (Finset.mem_Icc.mp hk₁))
      (h.crossingsAt_ne_nil k₂ (Finset.mem_Icc.mp hk₂)) (fun h' => hne (congrArg Fin.val h')) heq
  · intro x hx
    obtain ⟨hmem, hO⟩ := Finset.mem_filter.mp hx
    simp only [braidAnnularCut, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
    obtain ⟨p, hp⟩ := hmem
    split_ifs at hp with hpne
    · rw [Finset.mem_singleton] at hp
      subst hp
      exact ⟨p.val, Finset.mem_Icc.mpr ((h.orbitOf_closingHalfEdge_eq_iff p hpne).mp hO), rfl⟩
    · simp at hp
  · intro k hk
    rw [dite_eq_left (Finset.mem_Icc.mp hk)]

/-- On the component `O`, the mod 2 count of cut arcs on the boundary of a face `f` is `1` exactly
for the face to the left of the strand `a` and the face to the right of the strand `b + 1`, when
these two faces are distinct. -/
private theorem faceCoboundary_eq_one_iff (h : OccupiesStrands w O a b)
    {f : w.closure.toPDCode.Face} (hfO : AnnularCut.faceOrbit w.closure.toPDCode f = O) :
    (braidAnnularCut w).faceCoboundary f = 1 ↔
      h.leftFace a.val h.left_mem ≠ h.rightFace (b.val + 1) h.right_mem ∧
        (f = h.leftFace a.val h.left_mem ∨ f = h.rightFace (b.val + 1) h.right_mem) := by
  classical
  have hab : a.val ≤ b.val := Fin.le_def.mp h.le
  -- The contribution of a half-edge `x` of the cut to the count at `f`.
  let term : Fin (4 * w.length) → ZMod 2 := fun x =>
    (if w.closure.toPDCode.face x = f then (1 : ZMod 2) else 0) +
    (if w.closure.toPDCode.face (w.closure.toPDCode.edgePair.val x) = f then (1 : ZMod 2) else 0)
  -- Half-edges on other components do not contribute.
  have hterm : ∀ x ∈ (braidAnnularCut w).rayHalfEdges, term x ≠ 0 → orbitOf w x = O := by
    intro x _ hx
    by_contra hne
    have h1 : w.closure.toPDCode.face x ≠ f := fun heq =>
      hne (by rw [← hfO, ← heq, AnnularCut.faceOrbit_face])
    have h2 : w.closure.toPDCode.face (w.closure.toPDCode.edgePair.val x) ≠ f := fun heq =>
      hne (by rw [← hfO, ← heq, AnnularCut.faceOrbit_face_edgePair, AnnularCut.faceOrbit_face])
    exact hx (by simp [term, h1, h2])
  -- The contributions of the closing arc of the strand `k` from its left and right faces.
  let fL : ℕ → ZMod 2 := fun k =>
    if hk : a.val ≤ k ∧ k ≤ b.val + 1 then (if h.leftFace k hk = f then 1 else 0) else 0
  let fR : ℕ → ZMod 2 := fun k =>
    if hk : a.val ≤ k ∧ k ≤ b.val + 1 then (if h.rightFace k hk = f then 1 else 0) else 0
  have hsum : (braidAnnularCut w).faceCoboundary f =
      ∑ k ∈ Finset.Icc a.val (b.val + 1), (fL k + fR k) := by
    rw [AnnularCut.faceCoboundary_eq, ← Finset.sum_filter_of_ne hterm, h.sum_rayHalfEdges_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [fL, fR, Finset.mem_Icc.mp hk, and_self, ↓reduceDIte]
    rfl
  -- Adjacent closing arcs share a face, so the sum telescopes.
  rw [hsum, zmod2_telescope_Icc a.val b.val hab fL fR fun k hk1 hk2 => by
    have hk : a.val ≤ k ∧ k ≤ b.val + 1 := ⟨hk1, by omega⟩
    have hk' : a.val ≤ k + 1 ∧ k + 1 ≤ b.val + 1 := ⟨by omega, by omega⟩
    simp only [fL, fR, hk, hk', and_self, ↓reduceDIte, h.rightFace_eq_leftFace_succ hk1 hk2]]
  simp only [fL, fR, le_rfl, show a.val ≤ b.val + 1 by omega, and_self, ↓reduceDIte]
  generalize h.leftFace a.val _ = f₀
  generalize h.rightFace (b.val + 1) _ = f₁
  by_cases hf0 : f = f₀ <;> by_cases hf1 : f = f₁
  · subst hf0; simp [hf1.symm]
  · subst hf0; simp [hf1, Ne.symm hf1]
  · subst hf1; simp [hf0, Ne.symm hf0]
  · simp [Ne.symm hf0, Ne.symm hf1, hf0, hf1]

end OccupiesStrands

/-- The standard cut `braidAnnularCut w` of the closure of a braid word `w` satisfies
`AnnularCut.IsAnnularRay`: on each connected component, the cut is a path in the dual graph
between two faces. So the closure of a braid word is an annular link diagram. -/
theorem braidAnnularCut_isAnnularRay {n : ℕ} (w : BraidWord n) :
    (braidAnnularCut w).IsAnnularRay := by
  intro O
  obtain ⟨a, b, h⟩ := exists_occupiesStrands w O
  exact ⟨h.leftFace a.val h.left_mem, h.rightFace (b.val + 1) h.right_mem,
    h.faceOrbit_leftFace _ _, h.faceOrbit_rightFace _ _, fun _ hfO =>
      h.faceCoboundary_eq_one_iff hfO⟩

/-! ### Conjecture 4.2 -/

/-- **Conjecture 4.2**: the spectral sequence from sutured annular Khovanov homology to Khovanov
homology collapses immediately. In the notation of Theorem 1.5, all the invariants `W_k` for
`k ≥ 2` vanish.

An annular link diagram is a planar diagram `D` with a marked point, recorded by a cut
satisfying `cut.IsAnnularRay`. As in the paper, the ground field is `ℚ`. -/
def Conjecture_4_2 : Prop :=
  ∀ {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar) (cut : AnnularCut D.toPDCode),
    cut.IsAnnularRay → ∀ (k : ℕ), 2 ≤ k → ∀ s q a : ℤ,
      (annularDeformedComplex D hD ℚ cut).dimW k s q a = 0

/-- Conjecture 4.2 for closed braids: if `Conjecture_4_2` holds then `W_k = 0` for `k ≥ 2` for
the closure of every braid word. -/
theorem Conjecture_4_2.braid (h : Conjecture_4_2) {n : ℕ} (w : BraidWord n)
    (k : ℕ) (hk : 2 ≤ k) (s q a : ℤ) :
    braidDimW w ℚ k s q a = 0 :=
  h w.closure w.isPlanar_closure (braidAnnularCut w) (braidAnnularCut_isAnnularRay w) k hk s q a

end Conjectures

end Papers.arxiv_1505_04484
