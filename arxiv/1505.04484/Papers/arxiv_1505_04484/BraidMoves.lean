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

public import Papers.arxiv_1505_04484.DiagramRelabel
public import TauCeti.KnotTheory.BraidWord.Cyclic
public import TauCeti.KnotTheory.BraidWord.Commute
public import TauCeti.KnotTheory.BraidWord.DoubleCrossing.Basic
import Mathlib.Tactic.Ring
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# Braid moves that relabel the closure: cyclic rotation and distant commutation

Lemma 1.1 of the paper asserts that the homotopy type of the complex with differential
`d_Kh^0 + β d_Kh^{-2}` is an annular link invariant. For closed braids this module treats the two
moves on braid words that change the closure diagram only by renaming its crossings, and it
collects two tools used by the Reidemeister II and III modules.

## The two relabelling moves

* Cyclic rotation `w ↦ w.rotate k` moves the bottom letters of the braid to the top. The closure
  is the same annular diagram with its crossings renumbered
  (`TauCeti.BraidWord.closure_rotate`).
* Distant commutation `u ++ a :: b :: v ↦ u ++ b :: a :: v`, for letters `a`, `b` on disjoint
  pairs of strands, exchanges the names of two crossings
  (`TauCeti.BraidWord.closure_append_cons_cons_comm`).

In both cases `annularDeformedComplexIsoOfEqRelabel` produces an isomorphism of triply graded
complexes as soon as the renaming preserves the essentiality of every circle of every resolution.
The annular cut of a braid closure crosses exactly the closing arcs, one for each strand position
that meets a crossing, so by `braidAnnularCut_circleEssential_inl` a circle is essential exactly
when it contains an odd number of closing arcs. For a strand position whose list of crossings is
carried to itself by the renaming, the closing arc is carried to the closing arc. This covers
every position for the commutation move. For rotation by one letter `σ_i^{±1}` it covers every
position except `i` and `i + 1`: there the closing arcs enter the first crossing before the
rotation and leave it afterwards. The four half-edges involved are joined in pairs by the
smoothing of that crossing, either each old closing arc to a new one, or the two old ones to
each other and the two new ones to each other. In both cases the parities agree.

## Main results

* `braidAnnularDeformedComplexRotateIso`: invariance under cyclic rotation.
* `braidAnnularDeformedComplexCommuteIso`: invariance under commutation of distant generators.

## Tools for Gaussian elimination

* `gaussianElimOfSignedEquiv` and `gaussianElimOfSignedEquivSubComplex`: Gaussian elimination
  (`GradedFreePolyComplex.gaussianElimHomotopyEquiv`) along a block of the differential that is
  a signed bijection `±1` between two sets of generators.
* `trivialMerge_d_entry` and `trivialSplit_d_entry`: at an edge of the cube of resolutions where
  an inessential circle `T` merges into, or splits off from, another circle, the entries of the
  differential out of the states with `v_+` on `T`, respectively into the states with `v_-` on
  `T`, form such a signed bijection. Here `liftTrivialLabel` extends a labelling of the circles
  on the far side of the saddle by a prescribed label on `T`, using the bijection
  `trivialCircleSaddleEquiv` between the remaining circles.
* `resolutionEdgeMap_repr_circleBasis_dual`: Frobenius duality between the matrix entries of a
  merge and of the opposite split.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open TauCeti Finset Matrix Polynomial

/-! ### Gaussian elimination along a signed bijection -/

section SignedElim

variable {K : Type} [CommRing K]

/-- The matrix with entry `σ a` in position `(a, φ a)` and `0` elsewhere. When `σ` takes values
in `±1` it is the inverse of the signed permutation matrix with entry `σ a` in position
`(φ a, a)`. -/
def signedEquivInvMat {A B : Type} [DecidableEq B] (φ : A ≃ B) (σ : A → ℤ) :
    Matrix A B K[X] :=
  Matrix.of fun a b => if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0

/-- The entries of `signedEquivInvMat`. -/
theorem signedEquivInvMat_apply {A B : Type} [DecidableEq B] (φ : A ≃ B) (σ : A → ℤ)
    (a : A) (b : B) :
    signedEquivInvMat (K := K) φ σ a b =
      if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0 := by
  simp [signedEquivInvMat]

private theorem C_intCast_mul_self {σ : ℤ} (hσ : σ * σ = 1) :
    (Polynomial.C ((σ : ℤ) : K) * Polynomial.C ((σ : ℤ) : K) : K[X]) = 1 := by
  rw [← Polynomial.C_mul, ← Int.cast_mul, hσ, Int.cast_one, map_one]

/-- `signedEquivInvMat φ σ` is a left inverse of the signed permutation matrix `dBA` with entry
`σ a = ±1` in position `(φ a, a)`. -/
theorem signedEquivInvMat_mul_left {A B : Type} [Fintype B]
    [DecidableEq A] [DecidableEq B] (φ : A ≃ B) (σ : A → ℤ) (hσ : ∀ a, σ a * σ a = 1)
    (dBA : Matrix B A K[X])
    (hdBA : ∀ b a, dBA b a = if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0) :
    signedEquivInvMat (K := K) φ σ * dBA = 1 := by
  ext a₂ a₁
  -- only the column `φ a₂` of row `a₂` of `signedEquivInvMat φ σ` is nonzero
  rw [Matrix.mul_apply, Finset.sum_eq_single (φ a₂)]
  · simp only [signedEquivInvMat, Matrix.of_apply, hdBA, ite_true]
    by_cases h : a₁ = a₂
    · subst h
      rw [ite_eq_left rfl, Matrix.one_apply_eq, C_intCast_mul_self (hσ a₁)]
    · have hne : φ a₁ ≠ φ a₂ := fun heq => h (φ.injective heq)
      rw [ite_eq_right hne, mul_zero, Matrix.one_apply_ne (Ne.symm h)]
  · intro b _ hne
    simp [signedEquivInvMat, Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `signedEquivInvMat φ σ` is a right inverse of the signed permutation matrix `dBA` with entry
`σ a = ±1` in position `(φ a, a)`. -/
theorem signedEquivInvMat_mul_right {A B : Type} [Fintype A]
    [DecidableEq B] (φ : A ≃ B) (σ : A → ℤ) (hσ : ∀ a, σ a * σ a = 1)
    (dBA : Matrix B A K[X])
    (hdBA : ∀ b a, dBA b a = if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0) :
    dBA * signedEquivInvMat (K := K) φ σ = 1 := by
  ext b₂ b₁
  -- only the column `φ.symm b₂` of row `b₂` of `dBA` is nonzero
  rw [Matrix.mul_apply, Finset.sum_eq_single (φ.symm b₂)]
  · simp only [signedEquivInvMat, Matrix.of_apply, hdBA, Equiv.apply_symm_apply, ite_true]
    by_cases h : b₂ = b₁
    · subst h
      rw [ite_eq_left rfl, Matrix.one_apply_eq, C_intCast_mul_self (hσ (φ.symm b₂))]
    · rw [ite_eq_right h, mul_zero, Matrix.one_apply_ne h]
  · intro a _ hne
    have hne' : φ a ≠ b₂ := fun heq => hne (by rw [← heq, Equiv.symm_apply_apply])
    simp [hdBA, hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The complex obtained by Gaussian elimination when the block `dBA` of the differential is a
signed bijection: its entry from `a` to `b` is `σ a = ±1`, of `β`-degree `0`, if `b = φ a` and
vanishes otherwise. The basis is `R` and the differential is the Schur complement
`dRR - dRA * dBA⁻¹ * dBR`. -/
@[expose] def gaussianElimSignedComplex (C : GradedFreePolyComplex K)
    {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (φ : A ≃ B) (σ : A → ℤ) (hσ : ∀ a, σ a * σ a = 1)
    (hdBA : ∀ b a,
      C.d (e.symm (GradedFreePolyComplex.elimInB b))
        (e.symm (GradedFreePolyComplex.elimInA a)) =
      if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0)
    (hhDeg : ∀ a,
      C.hDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.hDeg (e.symm (GradedFreePolyComplex.elimInA a)) + 1)
    (hqDeg : ∀ a,
      C.qDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.qDeg (e.symm (GradedFreePolyComplex.elimInA a)))
    (haDeg : ∀ a,
      C.aDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.aDeg (e.symm (GradedFreePolyComplex.elimInA a))) :
    GradedFreePolyComplex K :=
  C.gaussianElimComplex e (signedEquivInvMat φ σ)
    (signedEquivInvMat_mul_left φ σ hσ _ hdBA)
    (signedEquivInvMat_mul_right φ σ hσ _ hdBA)
    (fun a b hne => by
      simp only [signedEquivInvMat, Matrix.of_apply] at hne
      split_ifs at hne with h
      · subst h; have := hhDeg a; omega
      · exact absurd rfl hne)
    (fun a b => by
      simp only [signedEquivInvMat, Matrix.of_apply]
      split_ifs with h
      · subst h
        have hhom := isHomogEntry_C_mul_X_pow (K := K)
          (q₁ := C.qDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))))
          (a₁ := C.aDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))))
          (q₂ := C.qDeg (e.symm (GradedFreePolyComplex.elimInA a)))
          (a₂ := C.aDeg (e.symm (GradedFreePolyComplex.elimInA a)))
          ((σ a : ℤ) : K) 0 (hqDeg a) (by simp [haDeg a])
        simpa using hhom
      · exact isHomogEntry_zero _ _ _ _)


/-- Gaussian elimination along a signed bijection `dBA`: the complex `C` is homotopy equivalent
to `gaussianElimSignedComplex`. -/
def gaussianElimOfSignedEquiv (C : GradedFreePolyComplex K)
    {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (φ : A ≃ B) (σ : A → ℤ) (hσ : ∀ a, σ a * σ a = 1)
    (hdBA : ∀ b a,
      C.d (e.symm (GradedFreePolyComplex.elimInB b))
        (e.symm (GradedFreePolyComplex.elimInA a)) =
      if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0)
    (hhDeg : ∀ a,
      C.hDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.hDeg (e.symm (GradedFreePolyComplex.elimInA a)) + 1)
    (hqDeg : ∀ a,
      C.qDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.qDeg (e.symm (GradedFreePolyComplex.elimInA a)))
    (haDeg : ∀ a,
      C.aDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.aDeg (e.symm (GradedFreePolyComplex.elimInA a))) :
    GradedFreePolyComplex.HomotopyEquiv C
      (gaussianElimSignedComplex C e φ σ hσ hdBA hhDeg hqDeg haDeg) :=
  C.gaussianElimHomotopyEquiv e (signedEquivInvMat φ σ) _ _ _ _

/-- The complex `gaussianElimSignedComplex` presented on the generators `ι r` of `C` themselves,
with a differential `d'` supplied by the caller together with a proof that it equals the Schur
complement. Gradings are read off from `C` along `ι`. -/
@[expose] def gaussianElimSubComplex (C : GradedFreePolyComplex K)
    {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (φ : A ≃ B) (σ : A → ℤ) (hσ : ∀ a, σ a * σ a = 1)
    (hdBA : ∀ b a,
      C.d (e.symm (GradedFreePolyComplex.elimInB b))
        (e.symm (GradedFreePolyComplex.elimInA a)) =
      if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0)
    (hhDeg : ∀ a,
      C.hDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.hDeg (e.symm (GradedFreePolyComplex.elimInA a)) + 1)
    (hqDeg : ∀ a,
      C.qDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.qDeg (e.symm (GradedFreePolyComplex.elimInA a)))
    (haDeg : ∀ a,
      C.aDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.aDeg (e.symm (GradedFreePolyComplex.elimInA a)))
    (ι : R → C.Basis) (hι : ∀ r, ι r = e.symm (GradedFreePolyComplex.elimInR r))
    (d' : Matrix R R K[X])
    (hd' : d' = C.elimBlockMat e GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInR -
      C.elimBlockMat e GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
      signedEquivInvMat φ σ *
      C.elimBlockMat e GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR) :
    GradedFreePolyComplex K where
  Basis := R
  hDeg r := C.hDeg (ι r)
  qDeg r := C.qDeg (ι r)
  aDeg r := C.aDeg (ι r)
  d := d'
  d_hDeg r₂ r₁ hne := by
    rw [hι r₂, hι r₁]
    have hne' : ((C.elimBlockMat e GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInR -
        C.elimBlockMat e GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
        signedEquivInvMat φ σ *
        C.elimBlockMat e GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR :
        Matrix R R K[X]) r₂ r₁) ≠ 0 := by rwa [← hd']
    exact (gaussianElimSignedComplex C e φ σ hσ hdBA hhDeg hqDeg haDeg).d_hDeg r₂ r₁ hne'
  d_homog r₂ r₁ := by
    rw [hι r₂, hι r₁, hd']
    exact (gaussianElimSignedComplex C e φ σ hσ hdBA hhDeg hqDeg haDeg).d_homog r₂ r₁
  d_sq := by
    rw [hd']
    exact (gaussianElimSignedComplex C e φ σ hσ hdBA hhDeg hqDeg haDeg).d_sq

/-- Gaussian elimination along a signed bijection, with target the complex
`gaussianElimSubComplex` on the surviving generators of `C`. -/
def gaussianElimOfSignedEquivSubComplex (C : GradedFreePolyComplex K)
    {A B R : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (e : C.Basis ≃ (A ⊕ B) ⊕ R) (φ : A ≃ B) (σ : A → ℤ) (hσ : ∀ a, σ a * σ a = 1)
    (hdBA : ∀ b a,
      C.d (e.symm (GradedFreePolyComplex.elimInB b))
        (e.symm (GradedFreePolyComplex.elimInA a)) =
      if φ a = b then Polynomial.C ((σ a : ℤ) : K) else 0)
    (hhDeg : ∀ a,
      C.hDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.hDeg (e.symm (GradedFreePolyComplex.elimInA a)) + 1)
    (hqDeg : ∀ a,
      C.qDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.qDeg (e.symm (GradedFreePolyComplex.elimInA a)))
    (haDeg : ∀ a,
      C.aDeg (e.symm (GradedFreePolyComplex.elimInB (φ a))) =
        C.aDeg (e.symm (GradedFreePolyComplex.elimInA a)))
    (ι : R → C.Basis) (hι : ∀ r, ι r = e.symm (GradedFreePolyComplex.elimInR r))
    (d' : Matrix R R K[X])
    (hd' : d' = C.elimBlockMat e GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInR -
      C.elimBlockMat e GradedFreePolyComplex.elimInR GradedFreePolyComplex.elimInA *
      signedEquivInvMat φ σ *
      C.elimBlockMat e GradedFreePolyComplex.elimInB GradedFreePolyComplex.elimInR) :
    GradedFreePolyComplex.HomotopyEquiv C
      (gaussianElimSubComplex C e φ σ hσ hdBA hhDeg hqDeg haDeg ι hι d' hd') :=
  (gaussianElimOfSignedEquiv C e φ σ hσ hdBA hhDeg hqDeg haDeg).trans
    (GradedFreePolyComplex.isoOfSignedBasisEquiv (Equiv.refl R) (fun _ => 1) (fun _ => rfl)
      (fun r => by change C.hDeg (ι r) = _; rw [hι r]; rfl)
      (fun r => by change C.qDeg (ι r) = _; rw [hι r]; rfl)
      (fun r => by change C.aDeg (ι r) = _; rw [hι r]; rfl)
      (fun r₂ r₁ => by
        -- unfold differential of `gaussianElimSubComplex`
        change d' r₂ r₁ = _
        rw [hd']; simp only [mul_one, Int.cast_one, one_mul]; rfl)).toHomotopyEquiv

end SignedElim

/-! ### Saddles involving an inessential circle

Throughout this section `s` and `t` are two states that differ exactly at the crossing `c`, two
circles of the resolution `s` pass through `c`, and `T` is one of them. Passing from `s` to `t`
merges `T` into the other circle through `c`; passing from `t` to `s` splits it off. -/

section TrivialCircleSaddle

variable {K : Type} [CommRing K]

/-- The circles of the resolution `s` other than `T` correspond bijectively to the circles of the
resolution `t`: the circle that `T` merges into goes to the merged circle, and every other circle
goes to itself. The bijection is the restriction of `saddleResolvedCircleMap`. -/
def trivialCircleSaddleEquiv {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧) :
    {C : D.ResolvedCircle s // C ≠ T} ≃ D.ResolvedCircle t := by
  let ht := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
  have h02 : (.inl ⟦D.crossing c 0⟧ : D.ResolvedCircle s) ≠ .inl ⟦D.crossing c 2⟧ := by
    intro h
    have heq := Sum.inl.inj h
    have hcard := congrArg Finset.card (D.circlesAt_eq_pair s c)
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  refine Equiv.ofBijective (fun C => D.saddleResolvedCircleMap hst ht C.val) ⟨?_, ?_⟩
  · rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ hEq
    apply Subtype.ext
    rcases (D.saddleResolvedCircleMap_eq_iff hst ht C₁ C₂).mp hEq with rfl | ⟨h1, h2⟩
    · rfl
    · rcases hT with rfl | rfl
      · rcases h1 with rfl | rfl
        · exact (hC₁ rfl).elim
        · rcases h2 with rfl | rfl
          · exact (hC₂ rfl).elim
          · rfl
      · rcases h1 with rfl | rfl
        · rcases h2 with rfl | rfl
          · rfl
          · exact (hC₂ rfl).elim
        · exact (hC₁ rfl).elim
  · intro C'
    obtain ⟨C, rfl⟩ := D.saddleResolvedCircleMap_surjective hst ht C'
    by_cases hCT : C = T
    · subst hCT
      rcases hT with rfl | rfl
      · refine ⟨⟨.inl ⟦D.crossing c 2⟧, h02.symm⟩, ?_⟩
        dsimp only
        rw [(D.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inr rfl),
          (D.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inl rfl)]
      · refine ⟨⟨.inl ⟦D.crossing c 0⟧, h02⟩, ?_⟩
        dsimp only
        rw [(D.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inl rfl),
          (D.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inr rfl)]
    · exact ⟨⟨C, hCT⟩, rfl⟩

/-- `trivialCircleSaddleEquiv` is the restriction of `saddleResolvedCircleMap` to the circles
other than `T`. -/
theorem trivialCircleSaddleEquiv_apply {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (C : {C : D.ResolvedCircle s // C ≠ T}) :
    trivialCircleSaddleEquiv D hst hc hs T hT C =
      D.saddleResolvedCircleMap hst (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs)
        C.val := by
  rfl

/-- If `T` is inessential, the bijection `trivialCircleSaddleEquiv` preserves essentiality:
merging an inessential circle into a circle does not change the parity of the number of times
the latter meets the cut. -/
theorem trivialCircleSaddleEquiv_circleEssential {n : ℕ} {D : PDCode n}
    (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (hT_triv : cut.circleEssential s T = 0)
    (C : {C : D.ResolvedCircle s // C ≠ T}) :
    cut.circleEssential t (trivialCircleSaddleEquiv D hst hc hs T hT C) =
      cut.circleEssential s C.val := by
  let ht := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
  -- unfold `trivialCircleSaddleEquiv` to `saddleResolvedCircleMap`
  change cut.circleEssential t (D.saddleResolvedCircleMap hst ht C.val) =
    cut.circleEssential s C.val
  by_cases h0 : C.val = .inl ⟦D.crossing c 0⟧
  · rw [h0, (D.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inl rfl),
      cut.circleEssential_merge_crossing hst hc hs]
    rcases hT with rfl | rfl
    · exact (C.property h0).elim
    · rw [hT_triv, add_zero]
  · by_cases h2 : C.val = .inl ⟦D.crossing c 2⟧
    · rw [h2, (D.saddleResolvedCircleMap_eq_crossing_iff hst ht _).mpr (Or.inr rfl),
        cut.circleEssential_merge_crossing hst hc hs]
      rcases hT with rfl | rfl
      · rw [hT_triv, zero_add]
      · exact (C.property h2).elim
    · exact cut.circleEssential_saddle_of_ne hst ht h0 h2

/-- Extend a labelling `l` of the circles of the resolution `t` to the circles of the resolution
`s`: the circle `T` gets the label `bT` (`false` for `v_+`, `true` for `v_-`), and every other
circle gets the label of the corresponding circle under `trivialCircleSaddleEquiv`. -/
def liftTrivialLabel {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (l : D.ResolvedCircle t → Bool) : D.ResolvedCircle s → Bool :=
  fun C => if h : C = T then bT else l (trivialCircleSaddleEquiv D hst hc hs T hT ⟨C, h⟩)

/-- The extended labelling has the prescribed label on `T`. -/
@[simp]
theorem liftTrivialLabel_self {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (l : D.ResolvedCircle t → Bool) :
    liftTrivialLabel D hst hc hs T hT bT l T = bT := by
  simp [liftTrivialLabel]

/-- Away from `T`, the extended labelling is `l` transported along
`trivialCircleSaddleEquiv`. -/
theorem liftTrivialLabel_ne {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (l : D.ResolvedCircle t → Bool) {C : D.ResolvedCircle s} (hC : C ≠ T) :
    liftTrivialLabel D hst hc hs T hT bT l C =
      l (trivialCircleSaddleEquiv D hst hc hs T hT ⟨C, hC⟩) := by
  simp [liftTrivialLabel, hC]

/-- The extended labelling, evaluated on the circle of `s` corresponding to a circle `C'` of `t`,
is the label of `C'`. -/
private theorem liftTrivialLabel_symm_apply {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (l : D.ResolvedCircle t → Bool) (C' : D.ResolvedCircle t) :
    liftTrivialLabel D hst hc hs T hT bT l
      ((trivialCircleSaddleEquiv D hst hc hs T hT).symm C').val = l C' := by
  rw [liftTrivialLabel_ne D hst hc hs T hT bT l
    ((trivialCircleSaddleEquiv D hst hc hs T hT).symm C').property, Equiv.apply_symm_apply]

/-- A labelling of the circles of `s` has `v_-` on `T` and restricts to `l'` exactly when the
complementary labelling has `v_+` on `T` and restricts to the complement of `l'`. -/
private theorem not_eq_liftTrivialLabel_false_iff {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (l : D.ResolvedCircle s → Bool) (l' : D.ResolvedCircle t → Bool) :
    (fun C => !l C) = liftTrivialLabel D hst hc hs T hT false (fun C => !l' C) ↔
      l = liftTrivialLabel D hst hc hs T hT true l' := by
  simp only [funext_iff]
  refine forall_congr' fun C => ?_
  by_cases hCT : C = T
  · rw [hCT, liftTrivialLabel_self, liftTrivialLabel_self]
    cases l T <;> decide
  · rw [liftTrivialLabel_ne D hst hc hs T hT false _ hCT,
      liftTrivialLabel_ne D hst hc hs T hT true l' hCT]
    exact Bool.not_inj_iff

/-- A sum over the circles of the resolution `s` is the term of `T` plus a sum over the circles
of the resolution `t`, matched with the remaining circles by `trivialCircleSaddleEquiv`. -/
private theorem sum_resolvedCircle_eq_add_sum_saddle {M : Type*} [AddCommMonoid M] {n : ℕ}
    (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (g : D.ResolvedCircle s → M) :
    ∑ C, g C =
      g T + ∑ C' : D.ResolvedCircle t,
        g ((trivialCircleSaddleEquiv D hst hc hs T hT).symm C').val := by
  classical
  have hsub : ∑ C ∈ Finset.univ.erase T, g C =
      ∑ C : {C : D.ResolvedCircle s // C ≠ T}, g C.val :=
    Finset.sum_subtype (Finset.univ.erase T) (fun C => by simp) g
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ T), hsub]
  refine congrArg (g T + ·) ?_
  exact Fintype.sum_equiv (trivialCircleSaddleEquiv D hst hc hs T hT) _ _
    fun C => by rw [Equiv.symm_apply_apply]

/-- Extending a labelling across the saddle by a label on an inessential circle `T` does not
change the annular degree, because both `v_+` and `v_-` have annular degree `0` on `T`. -/
theorem enhancedAnnularDegree_liftTrivialLabel {n : ℕ} {D : PDCode n}
    (cut : AnnularCut D) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (hT_triv : cut.circleEssential s T = 0) (bT : Bool) (l : D.ResolvedCircle t → Bool) :
    cut.enhancedAnnularDegree ⟨s, liftTrivialLabel D hst hc hs T hT bT l⟩ =
      cut.enhancedAnnularDegree ⟨t, l⟩ := by
  -- unfold `enhancedAnnularDegree` to `labelingAnnularDegree`
  change cut.labelingAnnularDegree s (liftTrivialLabel D hst hc hs T hT bT l) =
    cut.labelingAnnularDegree t l
  unfold AnnularCut.labelingAnnularDegree
  have hT0 : AnnularCut.circleWeightVal (cut.circleEssential s T)
      (liftTrivialLabel D hst hc hs T hT bT l T) = 0 := by
    simp [AnnularCut.circleWeightVal, hT_triv]
  rw [sum_resolvedCircle_eq_add_sum_saddle D hst hc hs T hT, hT0, zero_add]
  refine Finset.sum_congr rfl fun C' _ => ?_
  rw [liftTrivialLabel_symm_apply,
    ← trivialCircleSaddleEquiv_circleEssential cut hst hc hs T hT hT_triv,
    Equiv.apply_symm_apply]

/-- Extending a labelling across the saddle by a label on `T` changes the quantum degree of the
labelling by the degree of that label: `+1` for `v_+` (`bT = false`) and `-1` for `v_-`
(`bT = true`). -/
theorem labelingQuantumDegree_liftTrivialLabel {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (bT : Bool) (l : D.ResolvedCircle t → Bool) :
    Khovanov.labelingQuantumDegree (D.ResolvedCircle s)
        (liftTrivialLabel D hst hc hs T hT bT l) =
      Khovanov.labelingQuantumDegree (D.ResolvedCircle t) l + (if bT then -1 else 1) := by
  rw [Khovanov.labelingQuantumDegree_def, Khovanov.labelingQuantumDegree_def,
    sum_resolvedCircle_eq_add_sum_saddle D hst hc hs T hT, liftTrivialLabel_self]
  simp only [liftTrivialLabel_symm_apply]
  cases bT <;> exact add_comm _ _

/-- **Frobenius duality for edge maps.** The coefficient of the labelling `l₂` in the image of
the labelling `l₁` under the edge map from `s` to `t` equals the coefficient of the complement
of `l₁` in the image of the complement of `l₂` under the edge map from `t` to `s`. In particular
every matrix entry of a split is a matrix entry of the opposite merge. -/
theorem resolutionEdgeMap_repr_circleBasis_dual {n : ℕ} (D : PDCode n) {s t : Fin n → Bool}
    {c : Fin n} (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c)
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

/-- Merging the circles through `c` with `v_+` on `T` sends the labelling `l` to the labelling
of the resolution `t` that it extends: the merged label at a circle `C'` is the label of the
unique circle other than `T` lying over `C'`. -/
private theorem mergedLabel_eq_iff {n : ℕ} (D : PDCode n) {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (l : D.ResolvedCircle s → Bool) (hlT : l T = false) (l' : D.ResolvedCircle t → Bool) :
    (fun C' => decide (∃ C, D.saddleResolvedCircleMap hst
        (D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs) C = C' ∧ l C = true)) = l' ↔
      l = liftTrivialLabel D hst hc hs T hT false l' := by
  let ht := D.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc hs
  let f := trivialCircleSaddleEquiv D hst hc hs T hT
  -- the merged label at `f C` is the label of `C`, because the label of `T` is `false`
  have hval : ∀ C : {C : D.ResolvedCircle s // C ≠ T},
      decide (∃ C₁, D.saddleResolvedCircleMap hst ht C₁ = f C ∧ l C₁ = true) = l C.val := by
    intro C
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨C₁, hEq, htrue⟩
      by_cases hC₁T : C₁ = T
      · rw [hC₁T, hlT] at htrue; exact absurd htrue (by decide)
      · have hC₁ : (⟨C₁, hC₁T⟩ : {C // C ≠ T}) = C := f.injective hEq
        rw [← hC₁]; exact htrue
    · exact fun htrue => ⟨C.val, rfl, htrue⟩
  constructor
  · intro heq
    funext C
    by_cases hCT : C = T
    · rw [hCT, liftTrivialLabel_self, hlT]
    · rw [liftTrivialLabel_ne D hst hc hs T hT false l' hCT]
      exact (hval ⟨C, hCT⟩).symm.trans (congrFun heq (f ⟨C, hCT⟩))
  · intro heq
    funext C'
    obtain ⟨C, rfl⟩ := f.surjective C'
    rw [hval C, heq]
    exact liftTrivialLabel_ne D hst hc hs T hT false l' C.property

/-- Matrix entries of a merge out of a labelling with `v_+` on `T`: the image of `l` is the basis
vector of the unique labelling `l'` of the resolution `t` that `l` extends. -/
private theorem resolutionMergeMap_repr_of_label_false {n : ℕ} (D : PDCode n)
    {s t : Fin n → Bool} {c : Fin n}
    (hst : ∀ j, j ≠ c → s j = t j) (hc : s c ≠ t c) (hs : #(D.circlesAt s c) = 2)
    (T : D.ResolvedCircle s)
    (hT : T = .inl ⟦D.crossing c 0⟧ ∨ T = .inl ⟦D.crossing c 2⟧)
    (l : D.ResolvedCircle s → Bool) (hlT : l T = false) (l' : D.ResolvedCircle t → Bool) :
    (Khovanov.circleBasis K (D.ResolvedCircle t)).repr
        (D.resolutionMergeMap hst hc hs K (Khovanov.circleBasis K _ l)) l' =
      if l = liftTrivialLabel D hst hc hs T hT false l' then (1 : K) else 0 := by
  classical
  -- the two merged circles do not both carry `v_-`, so the merge does not vanish
  have hnotboth : ¬(l (.inl ⟦D.crossing c 0⟧) = true ∧ l (.inl ⟦D.crossing c 2⟧) = true) := by
    rintro ⟨h0, h2⟩
    rcases hT with rfl | rfl
    · rw [hlT] at h0; exact absurd h0 (by decide)
    · rw [hlT] at h2; exact absurd h2 (by decide)
  rw [PDCode.resolutionMergeMap_circleBasis, ite_eq_right hnotboth, Module.Basis.repr_self,
    Finsupp.single_apply]
  exact if_congr (mergedLabel_eq_iff D hst hc hs T hT l hlT l') rfl rfl

/-- An entry of the deformed differential along an edge of the cube of resolutions at which the
edge map sends the labelling `l₁` to a single basis vector. If the coefficient of `l₂` is `1`
when `P` holds and `0` otherwise, and `P` forces `l₁` and `l₂` to have the same annular degree,
then the entry is the sign of the edge, in `β`-degree `0`, when `P` holds and `0` otherwise. -/
private theorem annularDeformedComplex_d_of_edge_indicator {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (cut : AnnularCut D.toPDCode) {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool)
    (P : Prop) [Decidable P]
    (hentry : (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
        (D.toPDCode.resolutionEdgeMap hst (by rw [hc0, hc1]; decide)
          (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst (by rw [hc0, hc1]; decide)) K
          (Khovanov.circleBasis K _ l₁)) l₂ = if P then (1 : K) else 0)
    (ha : P → cut.enhancedAnnularDegree ⟨s₂, l₂⟩ = cut.enhancedAnnularDegree ⟨s₁, l₁⟩) :
    (annularDeformedComplex D hD K cut).d ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      if P then
        Polynomial.C ((((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c} : ℤ)) : K)
      else 0 := by
  rw [annularDeformedComplex_d_apply]
  by_cases h : P
  · have ha' := ha h
    have hkh : khovanovMatrix D hD K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
        ((((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c} : ℤ)) : K) := by
      rw [khovanovMatrix_apply_edge D hD K l₁ l₂ hc0 hc1 hst, hentry, ite_eq_left h,
        zsmul_eq_mul, mul_one]
    rw [ite_eq_left h, ite_eq_left ha', ite_eq_right (by omega), hkh, map_zero, mul_zero,
      add_zero]
  · have hkh : khovanovMatrix D hD K ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ = 0 := by
      rw [khovanovMatrix_apply_edge D hD K l₁ l₂ hc0 hc1 hst, hentry, ite_eq_right h, smul_zero]
    rw [ite_eq_right h, hkh]
    split_ifs <;> simp

/-- **Merging an inessential circle.** Let `s₁ → s₂` be an edge of the cube at the crossing `c`
along which an inessential circle `T` merges into another circle. On the states with `v_+` on
`T` the deformed differential is, up to the sign of the edge, the bijection that forgets `T`:
the entry from `l₁` to `l₂` is `±1`, in `β`-degree `0`, when `l₁` extends `l₂` by `v_+` on `T`,
and it vanishes otherwise. -/
theorem trivialMerge_d_entry {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
    (cut : AnnularCut D.toPDCode) {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (hs : #(D.toPDCode.circlesAt s₁ c) = 2)
    (T : D.toPDCode.ResolvedCircle s₁)
    (hT : T = .inl ⟦D.toPDCode.crossing c 0⟧ ∨ T = .inl ⟦D.toPDCode.crossing c 2⟧)
    (hT_triv : cut.circleEssential s₁ T = 0)
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool) (hlT : l₁ T = false)
    (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool) :
    let hc : s₁ c ≠ s₂ c := by rw [hc0, hc1]; decide
    (annularDeformedComplex D hD K cut).d ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      if l₁ = liftTrivialLabel D.toPDCode hst hc hs T hT false l₂ then
        Polynomial.C ((((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c} : ℤ)) : K)
      else 0 := by
  classical
  intro hc
  refine annularDeformedComplex_d_of_edge_indicator D hD cut hc0 hc1 hst l₁ l₂ _ ?_ fun h => ?_
  · rw [PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hs, AlgHom.toLinearMap_apply]
    exact resolutionMergeMap_repr_of_label_false D.toPDCode hst hc hs T hT l₁ hlT l₂
  · rw [h]
    exact (enhancedAnnularDegree_liftTrivialLabel cut hst hc hs T hT hT_triv false l₂).symm

/-- **Splitting off an inessential circle.** Let `s₁ → s₂` be an edge of the cube at the crossing
`c` along which an inessential circle `T` splits off from another circle. Onto the states with
`v_-` on `T` the deformed differential is, up to the sign of the edge, the bijection that adds
`T`: the entry from `l₁` to `l₂` is `±1`, in `β`-degree `0`, when `l₂` extends `l₁` by `v_-` on
`T`, and it vanishes otherwise. -/
theorem trivialSplit_d_entry {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
    (cut : AnnularCut D.toPDCode) {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (ht : #(D.toPDCode.circlesAt s₂ c) = 2)
    (T : D.toPDCode.ResolvedCircle s₂)
    (hT : T = .inl ⟦D.toPDCode.crossing c 0⟧ ∨ T = .inl ⟦D.toPDCode.crossing c 2⟧)
    (hT_triv : cut.circleEssential s₂ T = 0)
    (l₁ : D.toPDCode.ResolvedCircle s₁ → Bool)
    (l₂ : D.toPDCode.ResolvedCircle s₂ → Bool) (hlT : l₂ T = true) :
    let hst' : ∀ k, k ≠ c → s₂ k = s₁ k := fun k hk => (hst k hk).symm
    let hc' : s₂ c ≠ s₁ c := by rw [hc0, hc1]; decide
    (annularDeformedComplex D hD K cut).d ⟨s₂, l₂⟩ ⟨s₁, l₁⟩ =
      if l₂ = liftTrivialLabel D.toPDCode hst' hc' ht T hT true l₁ then
        Polynomial.C ((((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c} : ℤ)) : K)
      else 0 := by
  classical
  intro hst' hc'
  refine annularDeformedComplex_d_of_edge_indicator D hD cut hc0 hc1 hst l₁ l₂ _ ?_ fun h => ?_
  · -- by Frobenius duality this is an entry of the merge from `s₂` to `s₁`, out of the
    -- complement of `l₂`, which has `v_+` on `T`
    rw [resolutionEdgeMap_repr_circleBasis_dual,
      PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ ht, AlgHom.toLinearMap_apply,
      resolutionMergeMap_repr_of_label_false D.toPDCode hst' hc' ht T hT (fun C => !l₂ C)
        (by simp [hlT]) (fun C => !l₁ C)]
    exact if_congr (not_eq_liftTrivialLabel_false_iff D.toPDCode hst' hc' ht T hT l₂ l₁) rfl rfl
  · rw [h]
    exact enhancedAnnularDegree_liftTrivialLabel cut hst' hc' ht T hT hT_triv true l₁

end TrivialCircleSaddle

/-! ### Circles through a smoothed crossing -/

section SmoothedCrossing

/-- At a crossing `k` with `smoothingChoice s k = true`, the smoothing joins slot `2` to slot `3`
and slot `1` to slot `0`. At a crossing of a braid closure this is the smoothing in which both
strands pass straight through. -/
theorem crossingCircle_mk_of_smoothingChoice_true {n : ℕ} (D : PDCode n) {s : Fin n → Bool}
    {k : Fin n} (hk : D.smoothingChoice s k = true) :
    (⟦D.crossing k 2⟧ : D.CrossingCircle s) = ⟦D.crossing k 3⟧ ∧
      (⟦D.crossing k 1⟧ : D.CrossingCircle s) = ⟦D.crossing k 0⟧ := by
  have hturn := fun sl => PDCode.CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := s) k sl
  have hs2 : PDCode.slotSmoothing true 2 = 3 := by rw [PDCode.slotSmoothing_true]; decide
  have hs1 : PDCode.slotSmoothing true 1 = 0 := by rw [PDCode.slotSmoothing_true]; decide
  refine ⟨?_, ?_⟩
  · have h := hturn 2; rw [hk, hs2] at h; exact h.symm
  · have h := hturn 1; rw [hk, hs1] at h; exact h.symm

/-- At a crossing `k` with `smoothingChoice s k = false`, the smoothing joins slot `2` to slot `1`
and slot `3` to slot `0`. At a crossing of a braid closure this is the smoothing that replaces
the crossing by a cap below a cup. -/
theorem crossingCircle_mk_of_smoothingChoice_false {n : ℕ} (D : PDCode n) {s : Fin n → Bool}
    {k : Fin n} (hk : D.smoothingChoice s k = false) :
    (⟦D.crossing k 2⟧ : D.CrossingCircle s) = ⟦D.crossing k 1⟧ ∧
      (⟦D.crossing k 3⟧ : D.CrossingCircle s) = ⟦D.crossing k 0⟧ := by
  have hturn := fun sl => PDCode.CrossingCircle.mk_crossing_slotSmoothing (D := D) (s := s) k sl
  have hs2 : PDCode.slotSmoothing false 2 = 1 := by rw [PDCode.slotSmoothing_false]; decide
  have hs3 : PDCode.slotSmoothing false 3 = 0 := by rw [PDCode.slotSmoothing_false]; decide
  refine ⟨?_, ?_⟩
  · have h := hturn 2; rw [hk, hs2] at h; exact h.symm
  · have h := hturn 3; rw [hk, hs3] at h; exact h.symm

end SmoothedCrossing

/-! ### Essential circles of a braid closure under relabelling -/

section BraidRelabelHelpers

variable {K : Type} [CommRing K]

/-- If a planar diagram `D₂` is obtained from `D₁` by renaming half-edges and crossings, and the
renaming carries essential circles to essential circles in every resolution, then the two
deformed annular complexes are isomorphic as triply graded complexes. This is
`annularDeformedComplexRelabelIso` transported along the equation `D₂ = D₁.relabel half cross`. -/
def annularDeformedComplexIsoOfEqRelabel {n m : ℕ}
    (D₁ : OrientedPDCode n) (hD₁ : D₁.toPDCode.IsPlanar)
    (D₂ : OrientedPDCode m) (hD₂ : D₂.toPDCode.IsPlanar)
    (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hEq : D₂ = D₁.relabel half cross)
    (cut₁ : AnnularCut D₁.toPDCode) (cut₂ : AnnularCut D₂.toPDCode)
    (hcut : ∀ (s : Fin n → Bool) (C : D₁.toPDCode.ResolvedCircle s),
      cut₂.circleEssential (s ∘ cross.symm)
        ((orientedRelabelResolvedCircleEquiv D₁ half cross s).trans
          (Equiv.cast (congrArg (fun D : OrientedPDCode m =>
            D.toPDCode.ResolvedCircle (s ∘ cross.symm)) hEq.symm)) C) =
      cut₁.circleEssential s C) :
    GradedFreePolyComplex.Iso
      (annularDeformedComplex D₁ hD₁ K cut₁)
      (annularDeformedComplex D₂ hD₂ K cut₂) := by
  subst hEq
  exact annularDeformedComplexRelabelIso D₁ hD₁ half cross hD₂ cut₁ cut₂
    (fun s C => by simpa using hcut s C)

/-- The essentiality of a circle of a resolution of a braid closure is the number, modulo `2`,
of closing arcs that it contains. There is one closing arc for each strand position `p` that
meets a crossing, represented by the half-edge `w.closingHalfEdge p`. -/
theorem braidAnnularCut_circleEssential_inl {n : ℕ} (w : BraidWord n)
    (s : Fin w.length → Bool) (C : w.closure.toPDCode.CrossingCircle s) :
    (braidAnnularCut w).circleEssential s (.inl C) =
      ∑ p : Fin n,
        if hp : w.crossingsAt p ≠ [] then
          if (⟦w.closingHalfEdge p hp⟧ : w.closure.toPDCode.CrossingCircle s) = C
          then (1 : ZMod 2) else 0
        else 0 := by
  classical
  -- unfold `AnnularCut.circleEssential` on `Sum.inl C`
  change ∑ h ∈ (braidAnnularCut w).rayHalfEdges,
      (if (⟦h⟧ : w.closure.toPDCode.CrossingCircle s) = C then (1 : ZMod 2) else 0) = _
  dsimp only [braidAnnularCut]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp heq
    · rw [Finset.sum_singleton, ite_eq_left heq]
    · rw [Finset.sum_singleton, ite_eq_right heq]
    · simp
  · intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h h1 h2
    split_ifs at h1 with hp
    · split_ifs at h2 with hq
      · simp only [Finset.mem_singleton] at h1 h2
        rw [h1] at h2
        exact w.closingHalfEdge_ne hp hq hpq h2
      · simp at h2
    · simp at h1

/-- A renaming of half-edges and crossings identifies the circles of corresponding resolutions:
two half-edges lie on the same circle before the renaming exactly when their images do
afterwards. -/
private theorem relabel_crossingCircle_mk_eq_iff {n m : ℕ} (D₁ : OrientedPDCode n)
    (D₂ : OrientedPDCode m) (half : Fin (4 * n) ≃ Fin (4 * m)) (cross : Fin n ≃ Fin m)
    (hEq : D₂ = D₁.relabel half cross) (s : Fin n → Bool) (h₀ h : Fin (4 * n)) :
    ((⟦half h⟧ : D₂.toPDCode.CrossingCircle (s ∘ cross.symm)) = ⟦half h₀⟧) ↔
      ((⟦h⟧ : D₁.toPDCode.CrossingCircle s) = ⟦h₀⟧) := by
  let eqv := (orientedRelabelResolvedCircleEquiv D₁ half cross s).trans
    (Equiv.cast (congrArg (fun D : OrientedPDCode m =>
      D.toPDCode.ResolvedCircle (s ∘ cross.symm)) hEq.symm))
  have hL := orientedRelabelResolvedCircleEquiv_inl_mk D₁ D₂ half cross hEq s h
  have hR := orientedRelabelResolvedCircleEquiv_inl_mk D₁ D₂ half cross hEq s h₀
  constructor
  · intro H
    have : eqv (.inl ⟦h⟧) = eqv (.inl ⟦h₀⟧) := by rw [hL, hR, H]
    exact Sum.inl.inj (eqv.injective this)
  · intro H
    have : eqv (.inl ⟦h⟧) = eqv (.inl ⟦h₀⟧) := congrArg (fun x => eqv (.inl x)) H
    rw [hL, hR] at this
    exact Sum.inl.inj this

/-- Let `cross` be a renaming of the crossings of `w₁` into those of `w₂` that preserves letters.
If it carries the crossings on the strand position `p`, in order, to the crossings of `w₂` on
`p`, then it carries the closing arc of `p` to the closing arc of `p`. -/
private theorem closingHalfEdge_eq_of_crossingsAt_eq_map {n : ℕ} {w₁ w₂ : BraidWord n}
    (cross : Fin w₁.length ≃ Fin w₂.length)
    (hget : ∀ j : Fin w₁.length, w₂[(cross j).val] = w₁[j.val]) {p : Fin n}
    (hlist : w₂.crossingsAt p = (w₁.crossingsAt p).map cross)
    (hp₁ : w₁.crossingsAt p ≠ []) (hp₂ : w₂.crossingsAt p ≠ []) :
    w₂.closingHalfEdge p hp₂ = PDCode.crossingBlockEquiv cross (w₁.closingHalfEdge p hp₁) := by
  have hlast : (w₂.crossingsAt p).getLast hp₂ = cross ((w₁.crossingsAt p).getLast hp₁) := by
    simp [hlist]
  rw [BraidWord.closingHalfEdge_def, BraidWord.closingHalfEdge_def, hlast,
    BraidWord.crossing_closure, BraidWord.crossing_closure,
    BraidWord.outgoingSlot_congr (hget _) p]
  exact (PDCode.crossingBlockEquiv_apply_crossingSlotEquiv cross _ _).symm

/-- Under the hypotheses of `closingHalfEdge_eq_of_crossingsAt_eq_map`, and for a renaming that
identifies the circles of corresponding resolutions (hypothesis `hmk`), the strand position `p`
contributes equally to the essentiality of a circle and of its image. -/
private theorem closingArc_indicator_eq_of_crossingsAt_eq_map {n : ℕ} {w₁ w₂ : BraidWord n}
    (cross : Fin w₁.length ≃ Fin w₂.length)
    (hget : ∀ j : Fin w₁.length, w₂[(cross j).val] = w₁[j.val])
    {s : Fin w₁.length → Bool} {h₀ : Fin (4 * w₁.length)}
    (hmk : ∀ h : Fin (4 * w₁.length),
      ((⟦PDCode.crossingBlockEquiv cross h⟧ :
          w₂.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) =
        ⟦PDCode.crossingBlockEquiv cross h₀⟧) ↔
      ((⟦h⟧ : w₁.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧))
    {p : Fin n} (hlist : w₂.crossingsAt p = (w₁.crossingsAt p).map cross) :
    (if hp : w₂.crossingsAt p ≠ [] then
      if (⟦w₂.closingHalfEdge p hp⟧ : w₂.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) =
          ⟦PDCode.crossingBlockEquiv cross h₀⟧
      then (1 : ZMod 2) else 0
    else 0) =
    (if hp : w₁.crossingsAt p ≠ [] then
      if (⟦w₁.closingHalfEdge p hp⟧ : w₁.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧
      then (1 : ZMod 2) else 0
    else 0) := by
  by_cases hnil : w₁.crossingsAt p = []
  · have hnil' : w₂.crossingsAt p = [] := by rw [hlist, hnil]; rfl
    simp [hnil, hnil']
  · have hnil' : w₂.crossingsAt p ≠ [] := by rw [hlist]; simp [hnil]
    rw [dite_eq_left hnil', dite_eq_left hnil,
      closingHalfEdge_eq_of_crossingsAt_eq_map cross hget hlist hnil hnil']
    simp only [hmk]

/-- **Criterion for a relabelling of braid closures to preserve essential circles.** Suppose the
closure of `w₂` is the closure of `w₁` with its crossings renamed by `cross`. If, for every
circle of every resolution of `w₁`, the number of closing arcs on the circle has the same parity
as the number of closing arcs on its image (hypothesis `hsum`, which may use that the renaming
identifies circles), then the renaming preserves essentiality. -/
private theorem braidAnnularCut_circleEssential_of_relabel {n : ℕ} {w₁ w₂ : BraidWord n}
    (cross : Fin w₁.length ≃ Fin w₂.length)
    (hEq : w₂.closure = w₁.closure.relabel (PDCode.crossingBlockEquiv cross) cross)
    (hsum : ∀ (s : Fin w₁.length → Bool) (h₀ : Fin (4 * w₁.length)),
      (∀ h : Fin (4 * w₁.length),
        ((⟦PDCode.crossingBlockEquiv cross h⟧ :
            w₂.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) =
          ⟦PDCode.crossingBlockEquiv cross h₀⟧) ↔
        ((⟦h⟧ : w₁.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧)) →
      (∑ p : Fin n,
        if hp : w₂.crossingsAt p ≠ [] then
          if (⟦w₂.closingHalfEdge p hp⟧ :
              w₂.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) =
            ⟦PDCode.crossingBlockEquiv cross h₀⟧
          then (1 : ZMod 2) else 0
        else 0) =
      ∑ p : Fin n,
        if hp : w₁.crossingsAt p ≠ [] then
          if (⟦w₁.closingHalfEdge p hp⟧ : w₁.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧
          then (1 : ZMod 2) else 0
        else 0)
    (s : Fin w₁.length → Bool) (C : w₁.closure.toPDCode.ResolvedCircle s) :
    (braidAnnularCut w₂).circleEssential (s ∘ cross.symm)
        (((orientedRelabelResolvedCircleEquiv w₁.closure (PDCode.crossingBlockEquiv cross)
            cross s).trans
          (Equiv.cast (congrArg (fun D : OrientedPDCode w₂.length =>
            D.toPDCode.ResolvedCircle (s ∘ cross.symm)) hEq.symm))) C) =
      (braidAnnularCut w₁).circleEssential s C := by
  cases C with
  | inr k =>
    -- a circle without crossings keeps its strand position, hence its essentiality
    obtain ⟨k', hk'⟩ := orientedRelabelResolvedCircleEquiv_inr w₁.closure w₂.closure
      (PDCode.crossingBlockEquiv cross) cross hEq s k
    rw [hk']
    rfl
  | inl C =>
    refine Quotient.inductionOn C fun h₀ => ?_
    rw [orientedRelabelResolvedCircleEquiv_inl_mk w₁.closure w₂.closure
      (PDCode.crossingBlockEquiv cross) cross hEq s h₀,
      braidAnnularCut_circleEssential_inl w₂, braidAnnularCut_circleEssential_inl w₁]
    exact hsum s h₀ (relabel_crossingCircle_mk_eq_iff w₁.closure w₂.closure
      (PDCode.crossingBlockEquiv cross) cross hEq s h₀)

end BraidRelabelHelpers

/-! ### Vanishing of the differential away from the edges of the cube -/

/-- The differential of `braidAnnularDeformedComplex w K` has no entry between two enhanced states
whose resolutions are not joined by an edge of the cube of resolutions. -/
theorem braidAnnularDeformedComplex_d_eq_zero_of_not_edge {K : Type} [CommRing K] {n : ℕ}
    (w : BraidWord n) {x₁ x₂ : w.closure.toPDCode.EnhancedState}
    (h : ¬ ∃ c : Fin w.length, x₁.fst c = true ∧ x₂.fst c = false ∧
      ∀ k, k ≠ c → x₁.fst k = x₂.fst k) :
    (braidAnnularDeformedComplex w K).d x₂ x₁ = 0 := by
  -- Unfold `braidAnnularDeformedComplex`.
  change (annularDeformedComplex w.closure w.isPlanar_closure K (braidAnnularCut w)).d x₂ x₁ = 0
  rw [annularDeformedComplex_d_apply,
    khovanovMatrix_eq_zero_of_not_edge w.closure w.isPlanar_closure K _ _ h]
  simp

/-! ### Cyclic rotation

Throughout, `w = x :: v` is a nonempty braid word, `w' = w.rotate 1 = v ++ [x]` is its rotation
by one letter, and `cross = (w.rotateIndexEquiv 1).symm` sends the index of a letter of `w` to
its index in `w'`: the first crossing goes to the last position and every other crossing moves
down by one. -/

section Move1Rotate

variable {K : Type} [CommRing K]

/-- The indices of `w'`, listed in order and read in `w`, are `1, 2, …, |v|, 0`. -/
private theorem rotateOne_map_finRange {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) :
    (List.finRange ((x :: v).rotate 1).length).map ((x :: v).rotateIndexEquiv 1) =
      (List.finRange v.length).map Fin.succ ++ [0] := by
  refine (List.map_finRange_rotateIndexEquiv (x :: v) 1).trans ?_
  have hcons : List.finRange (x :: v).length = 0 :: (List.finRange v.length).map Fin.succ :=
    List.finRange_succ
  rw [hcons, List.rotate_cons_succ, List.rotate_zero]

/-- The first crossing of `w` becomes the last crossing of `w'`. -/
private theorem rotateOne_cross_val_zero {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) :
    (((x :: v).rotateIndexEquiv 1).symm 0 : ℕ) = v.length := by
  let w : BraidWord n := x :: v
  let w' : BraidWord n := w.rotate 1
  let cross : Fin w.length ≃ Fin w'.length := (w.rotateIndexEquiv 1).symm
  have hlen : w'.length = v.length + 1 := by simp [w', w]
  let jlast : Fin w'.length := ⟨v.length, by omega⟩
  have hget := congrArg (fun l => l[v.length]?) (rotateOne_map_finRange x v)
  rw [List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hlen] : v.length < (List.finRange w'.length).length),
    List.getElem_finRange, List.getElem?_append_right (by simp)] at hget
  simp only [Option.map_some, List.length_map, List.length_finRange, Nat.sub_self,
    List.getElem?_cons_zero, Option.some.injEq] at hget
  have hj : cross 0 = jlast := by
    apply (w.rotateIndexEquiv 1).injective
    simp only [cross, Equiv.apply_symm_apply]
    exact hget.symm
  rw [hj]

/-- Every crossing of `w` other than the first moves down by one position in `w'`. -/
private theorem rotateOne_cross_val_pos {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) {j : Fin (x :: v).length} (hj : j ≠ 0) :
    (((x :: v).rotateIndexEquiv 1).symm j : ℕ) = j.val - 1 := by
  let w : BraidWord n := x :: v
  let w' : BraidWord n := w.rotate 1
  let cross : Fin w.length ≃ Fin w'.length := (w.rotateIndexEquiv 1).symm
  have hlt : j.val - 1 < v.length := by
    have h1 := j.isLt
    have h2 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [List.length_cons] at h1
    omega
  have hlen : w'.length = v.length + 1 := by simp [w', w]
  have hget := congrArg (fun l => l[j.val - 1]?) (rotateOne_map_finRange x v)
  rw [List.getElem?_map,
    List.getElem?_eq_getElem
      (by simp only [List.length_finRange, hlen]; omega :
        j.val - 1 < (List.finRange w'.length).length),
    List.getElem_finRange,
    List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
    List.getElem?_eq_getElem (by simp [hlt] : j.val - 1 < (List.finRange v.length).length),
    List.getElem_finRange] at hget
  simp only [Option.map_some, Option.some.injEq, Fin.cast_mk] at hget
  have hj_eq : (⟨j.val - 1, hlt⟩ : Fin v.length).succ = j := by
    ext
    have h2 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [Fin.val_succ]
    omega
  rw [hj_eq] at hget
  have hc : cross j = ⟨j.val - 1, by omega⟩ := by
    apply (w.rotateIndexEquiv 1).injective
    simp only [cross, Equiv.apply_symm_apply]
    exact hget.symm
  rw [hc]

/-- The renaming `cross` preserves letters. -/
private theorem getElem_rotateOne_cross {n : ℕ} (x : Fin (n - 1) × ℤˣ) (v : BraidWord n) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    ∀ j : Fin w.length, w'[((w.rotateIndexEquiv 1).symm j).val] = w[j.val] := by
  intro w w' j
  have := List.getElem_rotateIndexEquiv w 1 ((w.rotateIndexEquiv 1).symm j)
  simpa [w'] using this

/-- On a strand position that the first letter `x` does not involve, the crossings of `w'` are
the crossings of `w`, in the same order. -/
private theorem crossingsAt_rotateOne_of_ne {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) {p : Fin n}
    (hp0 : p ≠ BraidGroup.strand x.fst) (hp1 : p ≠ BraidGroup.strandSucc x.fst) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    w'.crossingsAt p = (w.crossingsAt p).map (w.rotateIndexEquiv 1).symm := by
  intro w w'
  let cross : Fin w.length ≃ Fin w'.length := (w.rotateIndexEquiv 1).symm
  -- no crossing on `p` is the first crossing, so `cross` is increasing on them
  have hne0 : ∀ j ∈ w.crossingsAt p, j ≠ (0 : Fin w.length) := by
    intro j hj h0
    rw [h0, BraidWord.mem_crossingsAt] at hj
    rcases hj with h | h <;> [exact hp0 h; exact hp1 h]
  have hpw : ((w.crossingsAt p).map cross).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (w.sortedLT_crossingsAt p).pairwise.imp_of_mem fun {j₁ j₂} hj₁ hj₂ hlt => ?_
    have h1 : j₁.val ≠ 0 := fun h => hne0 j₁ hj₁ (Fin.ext h)
    rw [Fin.lt_def, rotateOne_cross_val_pos x v (hne0 j₁ hj₁),
      rotateOne_cross_val_pos x v (hne0 j₂ hj₂)]
    rw [Fin.lt_def] at hlt
    omega
  -- both lists are increasing, so it suffices to compare their members
  refine (w'.sortedLT_crossingsAt p).pairwise.eq_of_mem_iff hpw fun k => ?_
  rw [BraidWord.mem_crossingsAt, List.mem_map]
  constructor
  · intro hk
    refine ⟨cross.symm k, ?_, Equiv.apply_symm_apply _ _⟩
    rw [BraidWord.mem_crossingsAt]
    have hget : w'[k.val] = w[(cross.symm k).val] := List.getElem_rotateIndexEquiv w 1 k
    rwa [← hget]
  · rintro ⟨j, hj, rfl⟩
    rw [BraidWord.mem_crossingsAt] at hj
    rwa [getElem_rotateOne_cross x v j]

/-- On each of the two strand positions through the first letter `x`, the image of the first
crossing is a crossing of `w'`. -/
private theorem rotateOne_cross_zero_mem_crossingsAt {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) {p : Fin n}
    (hp : p = BraidGroup.strand x.fst ∨ p = BraidGroup.strandSucc x.fst) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    (w.rotateIndexEquiv 1).symm 0 ∈ w'.crossingsAt p := by
  intro w w'
  rw [BraidWord.mem_crossingsAt, getElem_rotateOne_cross x v 0]
  exact hp

/-- On each of the two strand positions through the first letter `x`, the last crossing of `w'`
is the image of the first crossing of `w`. -/
private theorem getLast_crossingsAt_rotateOne {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) {p : Fin n}
    (hp : p = BraidGroup.strand x.fst ∨ p = BraidGroup.strandSucc x.fst) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    ∀ (hne : w'.crossingsAt p ≠ []),
      (w'.crossingsAt p).getLast hne = (w.rotateIndexEquiv 1).symm 0 := by
  intro w w' hne
  let cross : Fin w.length ≃ Fin w'.length := (w.rotateIndexEquiv 1).symm
  refine le_antisymm ?_ ?_
  · -- `cross 0` is the last index of `w'`
    rw [Fin.le_def, rotateOne_cross_val_zero x v]
    have hlen : w'.length = v.length + 1 := by simp [w', w]
    have hlt := ((w'.crossingsAt p).getLast hne).isLt
    omega
  · -- the last entry of an increasing list is its largest
    exact (w'.sortedLT_crossingsAt p).sortedLE.pairwise.rel_getLast
      (rotateOne_cross_zero_mem_crossingsAt x v hp)

/-- In `w = x :: v`, the closing arc of a strand position through `x` ends at the first
crossing, in the incoming slot of that position. -/
private theorem mk_closingHalfEdge_cons {n : ℕ} (x : Fin (n - 1) × ℤˣ) (v : BraidWord n)
    {p : Fin n} (hp : p = BraidGroup.strand x.fst ∨ p = BraidGroup.strandSucc x.fst)
    (s : Fin (x :: v).length → Bool) :
    let w : BraidWord n := x :: v
    ∀ (hne : w.crossingsAt p ≠ []),
      (⟦w.closingHalfEdge p hne⟧ : w.closure.toPDCode.CrossingCircle s) =
        ⟦w.closure.crossing 0 (w.incomingSlot 0 p)⟧ := by
  intro w hne
  have hhead : (w.crossingsAt p).head hne = 0 := by
    have hcons := BraidWord.crossingsAt_cons x v p
    rw [ite_eq_left hp] at hcons
    simp [w, hcons]
  rw [← PDCode.CrossingCircle.mk_edgePair (D := w.closure.toPDCode) (s := s)
    (w.closingHalfEdge p hne), w.edgePair_closingHalfEdge p hne, hhead]

/-- In `w'`, the closing arc of a strand position through `x` starts at the image of the first
crossing of `w`, in the outgoing slot of that position. -/
private theorem closingHalfEdge_rotateOne {n : ℕ} (x : Fin (n - 1) × ℤˣ) (v : BraidWord n)
    {p : Fin n} (hp : p = BraidGroup.strand x.fst ∨ p = BraidGroup.strandSucc x.fst) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    ∀ (hne : w'.crossingsAt p ≠ []),
      w'.closingHalfEdge p hne =
        PDCode.crossingBlockEquiv (w.rotateIndexEquiv 1).symm
          (w.closure.crossing 0 (w.outgoingSlot 0 p)) := by
  intro w w' hne
  rw [BraidWord.closingHalfEdge_def, getLast_crossingsAt_rotateOne x v hp,
    BraidWord.crossing_closure, BraidWord.crossing_closure,
    BraidWord.outgoingSlot_congr (getElem_rotateOne_cross x v 0) p]
  exact (PDCode.crossingBlockEquiv_apply_crossingSlotEquiv _ 0 _).symm

/-- **The two strands through the rotated letter.** Let `p₀`, `p₁` be the strand positions
through the first letter of `w`. Their closing arcs enter the first crossing at slots `3` and
`0` in `w`, and leave its image from slots `2` and `1` in `w'`. The smoothing of that crossing
joins either slot `2` to `3` and `1` to `0`, or slot `2` to `1` and `3` to `0`. In the first
case each strand contributes equally before and after the rotation; in the second case both
contributions cancel modulo `2` on each side. -/
private theorem rotateOne_active_pair_sum {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    let cross : Fin w.length ≃ Fin w'.length := (w.rotateIndexEquiv 1).symm
    let half : Fin (4 * w.length) ≃ Fin (4 * w'.length) := PDCode.crossingBlockEquiv cross
    let p₀ : Fin n := BraidGroup.strand x.fst
    let p₁ : Fin n := BraidGroup.strandSucc x.fst
    ∀ (s : Fin w.length → Bool) (h₀ : Fin (4 * w.length)),
    (∀ h : Fin (4 * w.length),
      ((⟦half h⟧ : w'.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) = ⟦half h₀⟧) ↔
      ((⟦h⟧ : w.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧)) →
    (if hp : w'.crossingsAt p₀ ≠ [] then
      if (⟦w'.closingHalfEdge p₀ hp⟧ :
          w'.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) = ⟦half h₀⟧
      then (1 : ZMod 2) else 0 else 0) +
    (if hp : w'.crossingsAt p₁ ≠ [] then
      if (⟦w'.closingHalfEdge p₁ hp⟧ :
          w'.closure.toPDCode.CrossingCircle (s ∘ cross.symm)) = ⟦half h₀⟧
      then (1 : ZMod 2) else 0 else 0) =
    (if hp : w.crossingsAt p₀ ≠ [] then
      if (⟦w.closingHalfEdge p₀ hp⟧ : w.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧
      then (1 : ZMod 2) else 0 else 0) +
    (if hp : w.crossingsAt p₁ ≠ [] then
      if (⟦w.closingHalfEdge p₁ hp⟧ : w.closure.toPDCode.CrossingCircle s) = ⟦h₀⟧
      then (1 : ZMod 2) else 0 else 0) := by
  intro w w' cross half p₀ p₁ s h₀ hmk
  have hp₀ : p₀ = BraidGroup.strand x.fst ∨ p₀ = BraidGroup.strandSucc x.fst := Or.inl rfl
  have hp₁ : p₁ = BraidGroup.strand x.fst ∨ p₁ = BraidGroup.strandSucc x.fst := Or.inr rfl
  -- both positions meet a crossing, before and after the rotation
  have hw₀ : w.crossingsAt p₀ ≠ [] := by simp [w, p₀, BraidWord.crossingsAt_cons]
  have hw₁ : w.crossingsAt p₁ ≠ [] := by simp [w, p₁, BraidWord.crossingsAt_cons]
  have hw'₀ : w'.crossingsAt p₀ ≠ [] :=
    List.ne_nil_of_mem (rotateOne_cross_zero_mem_crossingsAt x v hp₀)
  have hw'₁ : w'.crossingsAt p₁ ≠ [] :=
    List.ne_nil_of_mem (rotateOne_cross_zero_mem_crossingsAt x v hp₁)
  -- the closing arcs end at slots `3`, `0` of the first crossing of `w`
  have hin₀ : (⟦w.closingHalfEdge p₀ hw₀⟧ : w.closure.toPDCode.CrossingCircle s) =
      ⟦w.closure.crossing 0 3⟧ := by
    rw [mk_closingHalfEdge_cons x v hp₀ s hw₀, show w.incomingSlot 0 p₀ = 3 from
      w.incomingSlot_strand 0]
  have hin₁ : (⟦w.closingHalfEdge p₁ hw₁⟧ : w.closure.toPDCode.CrossingCircle s) =
      ⟦w.closure.crossing 0 0⟧ := by
    rw [mk_closingHalfEdge_cons x v hp₁ s hw₁, show w.incomingSlot 0 p₁ = 0 from
      w.incomingSlot_strandSucc 0]
  -- and start at slots `2`, `1` of its image in `w'`
  have hout₀ : w'.closingHalfEdge p₀ hw'₀ = half (w.closure.crossing 0 2) := by
    rw [← show w.outgoingSlot 0 p₀ = 2 from w.outgoingSlot_strand 0]
    exact closingHalfEdge_rotateOne x v hp₀ hw'₀
  have hout₁ : w'.closingHalfEdge p₁ hw'₁ = half (w.closure.crossing 0 1) := by
    rw [← show w.outgoingSlot 0 p₁ = 1 from w.outgoingSlot_strandSucc 0]
    exact closingHalfEdge_rotateOne x v hp₁ hw'₁
  rw [dite_eq_left hw'₀, dite_eq_left hw'₁, dite_eq_left hw₀, dite_eq_left hw₁,
    hout₀, hout₁, hin₀, hin₁]
  simp only [hmk]
  -- the smoothing of the first crossing joins its slots in pairs
  cases hch : w.closure.toPDCode.smoothingChoice s 0 with
  | true =>
    -- slots `2`, `3` are joined, and so are slots `1`, `0`
    obtain ⟨h23, h10⟩ := crossingCircle_mk_of_smoothingChoice_true w.closure.toPDCode hch
    rw [h23, h10]
  | false =>
    -- slots `2`, `1` are joined, and so are slots `3`, `0`
    obtain ⟨h21, h30⟩ := crossingCircle_mk_of_smoothingChoice_false w.closure.toPDCode hch
    have h2zero : ∀ a : ZMod 2, a + a = 0 := fun a => by fin_cases a <;> decide
    rw [h21, h30, h2zero, h2zero]

/-- Rotation by one letter preserves the essentiality of every circle of every resolution. -/
private theorem braidAnnularCut_circleEssential_rotateOne {n : ℕ} (x : Fin (n - 1) × ℤˣ)
    (v : BraidWord n) :
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    let cross : Fin w.length ≃ Fin w'.length := (w.rotateIndexEquiv 1).symm
    let half : Fin (4 * w.length) ≃ Fin (4 * w'.length) :=
      PDCode.crossingBlockEquiv cross
    ∀ (s : Fin w.length → Bool) (C : w.closure.toPDCode.ResolvedCircle s),
      (braidAnnularCut w').circleEssential (s ∘ cross.symm)
        (((orientedRelabelResolvedCircleEquiv w.closure half cross s).trans
            (Equiv.cast (congrArg (fun D : OrientedPDCode w'.length =>
              D.toPDCode.ResolvedCircle (s ∘ cross.symm))
              (BraidWord.closure_rotate w 1).symm))) C) =
      (braidAnnularCut w).circleEssential s C := by
  intro w w' cross half
  refine braidAnnularCut_circleEssential_of_relabel (w₁ := w) (w₂ := w') cross
    (BraidWord.closure_rotate w 1) fun s h₀ hmk => ?_
  -- separate the two strand positions through the first letter from the others
  let p₀ : Fin n := BraidGroup.strand x.fst
  let p₁ : Fin n := BraidGroup.strandSucc x.fst
  have hp01 : p₀ ≠ p₁ := BraidGroup.strand_ne_strandSucc x.fst
  have hsplit : ∀ f : Fin n → ZMod 2,
      ∑ p : Fin n, f p = f p₀ + f p₁ + ∑ p ∈ (Finset.univ.erase p₀).erase p₁, f p := by
    intro f
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ p₀)
    have h2 := Finset.add_sum_erase (Finset.univ.erase p₀) f
      (Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_univ p₁⟩)
    rw [← h1, ← h2, add_assoc]
  rw [hsplit, hsplit, rotateOne_active_pair_sum x v s h₀ hmk]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p ≠ p₁ := (Finset.mem_erase.mp hp).left
  have hp0 : p ≠ p₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).right).left
  exact closingArc_indicator_eq_of_crossingsAt_eq_map cross (getElem_rotateOne_cross x v) hmk
    (crossingsAt_rotateOne_of_ne x v hp0 hp1)

/-- Rotating a braid word by one letter gives an isomorphic triply graded deformed complex. -/
def braidAnnularDeformedComplexRotateOneIso {n : ℕ} (w : BraidWord n) :
    GradedFreePolyComplex.Iso
      (braidAnnularDeformedComplex w K)
      (braidAnnularDeformedComplex (w.rotate 1) K) := by
  cases w with
  | nil => exact GradedFreePolyComplex.Iso.refl _
  | cons x v =>
    let w : BraidWord n := x :: v
    let w' : BraidWord n := w.rotate 1
    exact annularDeformedComplexIsoOfEqRelabel
      w.closure w.isPlanar_closure
      w'.closure w'.isPlanar_closure
      (PDCode.crossingBlockEquiv (w.rotateIndexEquiv 1).symm)
      (w.rotateIndexEquiv 1).symm
      (BraidWord.closure_rotate w 1)
      (braidAnnularCut w) (braidAnnularCut w')
      (braidAnnularCut_circleEssential_rotateOne x v)

/-- **Invariance under cyclic rotation.** For every braid word `w` and every `k`, the deformed
annular complexes of `w` and of `w.rotate k` are isomorphic as triply graded complexes. Together
with the braid relations this gives invariance under conjugation in the braid group, which is
part of the invariance statement of Lemma 1.1 for closed braids. -/
def braidAnnularDeformedComplexRotateIso {n : ℕ} (w : BraidWord n) (k : ℕ) :
    GradedFreePolyComplex.Iso
      (braidAnnularDeformedComplex w K)
      (braidAnnularDeformedComplex (w.rotate k) K) := by
  induction k generalizing w with
  | zero =>
    simpa [List.rotate_zero] using
      GradedFreePolyComplex.Iso.refl (braidAnnularDeformedComplex w K)
  | succ k ih =>
    have hrot : w.rotate (k + 1) = (w.rotate 1).rotate k := by
      rw [List.rotate_rotate, Nat.add_comm]
    have hstep := (braidAnnularDeformedComplexRotateOneIso (K := K) w).trans
      (ih (w.rotate 1))
    rw [hrot]
    exact hstep

end Move1Rotate

/-! ### Commutation of distant generators

Throughout, `w₁ = u ++ a :: b :: v` and `w₂ = u ++ b :: a :: v`, where the letters `a` and `b`
involve disjoint pairs of strand positions, and `cross = List.swapIndexEquiv u v b a` exchanges
the indices of the two letters. -/

section Move2Commute

variable {K : Type} [CommRing K]

/-- On every strand position, the crossings of `w₂` are the crossings of `w₁`, in the same order:
the only two crossings whose order is exchanged do not lie on a common strand position. -/
private theorem crossingsAt_commute {n : ℕ} (u v : BraidWord n)
    {a b : Fin (n - 1) × ℤˣ} (h : (a.fst : ℕ) + 2 ≤ b.fst ∨ (b.fst : ℕ) + 2 ≤ a.fst)
    (p : Fin n) :
    (u ++ b :: a :: v).crossingsAt p =
      ((u ++ a :: b :: v).crossingsAt p).map (List.swapIndexEquiv u v b a) := by
  let w₁ : BraidWord n := u ++ a :: b :: v
  let w₂ : BraidWord n := u ++ b :: a :: v
  let cross : Fin w₁.length ≃ Fin w₂.length := List.swapIndexEquiv u v b a
  -- the position `p` does not lie on both letters
  have hnotboth : ¬ ((p = BraidGroup.strand a.fst ∨ p = BraidGroup.strandSucc a.fst) ∧
      (p = BraidGroup.strand b.fst ∨ p = BraidGroup.strandSucc b.fst)) := by
    rintro ⟨ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
      have := congrArg Fin.val hb <;>
      simp only [BraidGroup.val_strand, BraidGroup.val_strandSucc] at this <;> omega
  -- hence `cross` is increasing on the crossings of `p`
  have hstrict : ∀ j₁ j₂ : Fin w₁.length,
      j₁ ∈ w₁.crossingsAt p → j₂ ∈ w₁.crossingsAt p → j₁ < j₂ → cross j₁ < cross j₂ := by
    intro j₁ j₂ hj₁ hj₂ hlt
    have hpair : ¬((j₁ : ℕ) = u.length ∧ (j₂ : ℕ) = u.length + 1) := by
      rintro ⟨h1, h2⟩
      rw [BraidWord.mem_crossingsAt] at hj₁ hj₂
      have ha_get : w₁[j₁.val] = a := by simp [w₁, h1]
      have hb_get : w₁[j₂.val] = b := by simp [w₁, h2]
      rw [ha_get] at hj₁; rw [hb_get] at hj₂
      exact hnotboth ⟨hj₁, hj₂⟩
    rw [Fin.lt_def] at hlt
    rw [Fin.lt_def, List.val_swapIndexEquiv, List.val_swapIndexEquiv, Equiv.swap_apply_def,
      Equiv.swap_apply_def]
    split_ifs <;> omega
  have hpw : ((w₁.crossingsAt p).map cross).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact ((w₁.sortedLT_crossingsAt p).pairwise.imp_of_mem fun hj₁ hj₂ hlt =>
      hstrict _ _ hj₁ hj₂ hlt)
  -- both lists are increasing, so it suffices to compare their members
  refine (w₂.sortedLT_crossingsAt p).pairwise.eq_of_mem_iff hpw fun k => ?_
  rw [BraidWord.mem_crossingsAt, List.mem_map]
  constructor
  · intro hk
    refine ⟨cross.symm k, ?_, Equiv.apply_symm_apply _ _⟩
    rw [BraidWord.mem_crossingsAt]
    have hget : w₂[k.val] = w₁[(cross.symm k).val] := by
      simpa [cross, w₁, w₂] using List.getElem_swapIndexEquiv u v a b k
    rwa [← hget]
  · rintro ⟨j, hj, rfl⟩
    rw [BraidWord.mem_crossingsAt] at hj
    have hget : w₁[j.val] = w₂[(cross j).val] := by
      simpa [cross, w₁, w₂] using List.getElem_swapIndexEquiv u v b a j
    rwa [← hget]

/-- Exchanging two adjacent letters on disjoint strands preserves the essentiality of every
circle of every resolution: every closing arc is carried to a closing arc. -/
private theorem braidAnnularCut_circleEssential_commute {n : ℕ} (u v : BraidWord n)
    {a b : Fin (n - 1) × ℤˣ} (h : (a.fst : ℕ) + 2 ≤ b.fst ∨ (b.fst : ℕ) + 2 ≤ a.fst) :
    let w₁ : BraidWord n := u ++ a :: b :: v
    let w₂ : BraidWord n := u ++ b :: a :: v
    let cross : Fin w₁.length ≃ Fin w₂.length := List.swapIndexEquiv u v b a
    let half : Fin (4 * w₁.length) ≃ Fin (4 * w₂.length) := PDCode.crossingBlockEquiv cross
    ∀ (s : Fin w₁.length → Bool) (C : w₁.closure.toPDCode.ResolvedCircle s),
      (braidAnnularCut w₂).circleEssential (s ∘ cross.symm)
        (((orientedRelabelResolvedCircleEquiv w₁.closure half cross s).trans
            (Equiv.cast (congrArg (fun D : OrientedPDCode w₂.length =>
              D.toPDCode.ResolvedCircle (s ∘ cross.symm))
              (BraidWord.closure_append_cons_cons_comm u v h).symm))) C) =
      (braidAnnularCut w₁).circleEssential s C := by
  intro w₁ w₂ cross half
  refine braidAnnularCut_circleEssential_of_relabel (w₁ := w₁) (w₂ := w₂) cross
    (BraidWord.closure_append_cons_cons_comm u v h) fun s h₀ hmk => ?_
  exact Finset.sum_congr rfl fun p _ =>
    closingArc_indicator_eq_of_crossingsAt_eq_map cross
      (fun j => (List.getElem_swapIndexEquiv u v b a j).symm) hmk (crossingsAt_commute u v h p)

/-- **Invariance under commutation of distant generators.** If the letters `a` and `b` involve
disjoint pairs of strands, the deformed annular complexes of `u ++ a :: b :: v` and of
`u ++ b :: a :: v` are isomorphic as triply graded complexes. This is the braid relation
`σ_i σ_j = σ_j σ_i` for `|i - j| ≥ 2`, part of the invariance statement of Lemma 1.1 for closed
braids. -/
def braidAnnularDeformedComplexCommuteIso {n : ℕ} (u v : BraidWord n)
    {a b : Fin (n - 1) × ℤˣ} (h : (a.fst : ℕ) + 2 ≤ b.fst ∨ (b.fst : ℕ) + 2 ≤ a.fst) :
    GradedFreePolyComplex.Iso
      (braidAnnularDeformedComplex (u ++ a :: b :: v) K)
      (braidAnnularDeformedComplex (u ++ b :: a :: v) K) := by
  let w₁ : BraidWord n := u ++ a :: b :: v
  let w₂ : BraidWord n := u ++ b :: a :: v
  let cross : Fin w₁.length ≃ Fin w₂.length := List.swapIndexEquiv u v b a
  let half : Fin (4 * w₁.length) ≃ Fin (4 * w₂.length) := PDCode.crossingBlockEquiv cross
  refine annularDeformedComplexIsoOfEqRelabel
    w₁.closure w₁.isPlanar_closure w₂.closure w₂.isPlanar_closure
    half cross (BraidWord.closure_append_cons_cons_comm u v h)
    (braidAnnularCut w₁) (braidAnnularCut w₂) ?_
  exact braidAnnularCut_circleEssential_commute u v h

end Move2Commute

end Papers.arxiv_1505_04484
