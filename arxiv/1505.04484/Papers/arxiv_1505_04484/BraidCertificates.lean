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

public import Papers.arxiv_1505_04484.AnnularComplex
import TauCeti.KnotTheory.Khovanov.Merge
import TauCeti.KnotTheory.Khovanov.Resolution.Edge
import TauCeti.KnotTheory.Khovanov.Resolution.Split

/-!
# Certificates for computing with braid closures

The examples of Section 3 of Hunt, Keese, Licata and Morrison, *Computing annular Khovanov
homology* (`arXiv:1505.04484v1`) were computed by machine. To reproduce parts of them inside the
kernel (no `native_decide`) we need to know, for a concrete braid closure and a concrete
resolution, how many circles there are and which of them are essential, without unfolding the
quotient types that define the circles. This module provides the tools.

* **Planar monotonicity** (`maxQDeg_mono_cubeState`): on a planar diagram, the largest quantum
  degree `maxQDeg` occurring in a vertex of the cube of resolutions does not decrease as more
  crossings are given their `1`-smoothing. So a top quantum degree is supported on very few
  vertices of the cube.
* **Circle certificates** (`CircleCert`): a table assigning a circle index to every half-edge,
  with a representative for each index, whose correctness is checked by finitely many decidable
  equations. A certificate yields an explicit equivalence `D.CrossingCircle s ≃ Fin k`.
* **Tables for braid closures** (`braidEP`, `braidSP`, `braidCircleCert`): computable
  descriptions of the arc pairing and smoothing pairing of the closure of a braid word, for use in
  certificates, with proofs that they agree with the pairings of the closure (`braidEP_eq`,
  `braidSP_eq`).
* **Quantities read off from a certificate**: the number of circles
  (`CircleCert.card_resolvedCircle`), whether a crossing meets two distinct circles
  (`CircleCert.card_circlesAt_eq_two_braid`), and the annular degree of the generator with every
  circle labelled `v_+`, which is the number of essential circles
  (`CircleCert.labelingAnnularDegree_const_false_braid`, in terms of the computable test
  `braidIsRay` for the half-edges crossed by the ray from the braid axis). The crossing counts of a
  braid closure are likewise given by computable formulas
  (`positiveCrossingCount_closure_eq`, `negativeCrossingCount_closure_eq`,
  `crossinglessComponentCount_closure_eq`).

Throughout, a vertex of the cube of resolutions is a function `s : Fin n → Bool`, where `false`
stands for the `1`-smoothing of a crossing, and a labelling of the circles is a function to
`Bool`, where `false` stands for `v_+`.
-/

public section

noncomputable section

namespace Papers.arxiv_1505_04484

open Polynomial Matrix Finset TauCeti

/-! ### Planar monotonicity of the maximal quantum degree -/

section PlanarMonotonicity

variable {n : ℕ} (D : OrientedPDCode n)

/-- The largest quantum degree of an enhanced state over the vertex `s`: the quantum shift of `s`
plus its number of circles. -/
@[expose] def maxQDeg (s : Fin n → Bool) : ℤ :=
  D.stateQuantumShift s + (Fintype.card (D.toPDCode.ResolvedCircle s) : ℤ)

/-- Every enhanced state over `s` has quantum degree at most `maxQDeg D s`. -/
theorem enhancedQuantumDegree_le_maxQDeg (e : D.toPDCode.EnhancedState) :
    D.enhancedQuantumDegree e ≤ maxQDeg D e.fst := by
  rw [OrientedPDCode.enhancedQuantumDegree_def, maxQDeg, Khovanov.labelingQuantumDegree_def]
  have hle : ∑ C : D.toPDCode.ResolvedCircle e.fst, (bif e.snd C then (-1 : ℤ) else 1) ≤
      ∑ _C : D.toPDCode.ResolvedCircle e.fst, (1 : ℤ) := by
    refine Finset.sum_le_sum fun C _ => ?_
    cases e.snd C <;> decide
  simpa using hle

/-- An enhanced state over `s` of quantum degree `maxQDeg D s` has every circle labelled `v_+`. -/
theorem eq_const_false_of_enhancedQuantumDegree_eq_maxQDeg {s : Fin n → Bool}
    {l : D.toPDCode.ResolvedCircle s → Bool}
    (h : D.enhancedQuantumDegree ⟨s, l⟩ = maxQDeg D s) :
    l = fun _ => false := by
  rw [OrientedPDCode.enhancedQuantumDegree_def, maxQDeg, Khovanov.labelingQuantumDegree_def] at h
  have hsum : ∑ C : D.toPDCode.ResolvedCircle s, (bif l C then (-1 : ℤ) else 1) =
      ∑ _C : D.toPDCode.ResolvedCircle s, (1 : ℤ) := by
    simpa using (add_left_cancel h)
  funext C
  by_contra hne
  have hlC : l C = true := by cases hl : l C <;> simp_all
  have hlt : ∑ C' : D.toPDCode.ResolvedCircle s, (bif l C' then (-1 : ℤ) else 1) <
      ∑ _C' : D.toPDCode.ResolvedCircle s, (1 : ℤ) := by
    refine Finset.sum_lt_sum (fun C' _ => by cases l C' <;> decide)
      ⟨C, Finset.mem_univ C, by simp [hlC]⟩
  omega

/-- The smallest quantum degree of an enhanced state over the vertex `s`: the quantum shift of
`s` minus its number of circles. -/
@[expose] def minQDeg (s : Fin n → Bool) : ℤ :=
  D.stateQuantumShift s - (Fintype.card (D.toPDCode.ResolvedCircle s) : ℤ)

/-- Every enhanced state over `s` has quantum degree at least `minQDeg D s`. -/
theorem minQDeg_le_enhancedQuantumDegree (e : D.toPDCode.EnhancedState) :
    minQDeg D e.fst ≤ D.enhancedQuantumDegree e := by
  rw [OrientedPDCode.enhancedQuantumDegree_def, minQDeg, Khovanov.labelingQuantumDegree_def]
  have hge : ∑ _C : D.toPDCode.ResolvedCircle e.fst, (-1 : ℤ) ≤
      ∑ C : D.toPDCode.ResolvedCircle e.fst, (bif e.snd C then (-1 : ℤ) else 1) := by
    refine Finset.sum_le_sum fun C _ => ?_
    cases e.snd C <;> decide
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at hge
  omega

/-- The quantum degree of an enhanced state over `s` is congruent to `maxQDeg D s` modulo `2`. -/
theorem enhancedQuantumDegree_sub_maxQDeg_even (e : D.toPDCode.EnhancedState) :
    2 ∣ (maxQDeg D e.fst - D.enhancedQuantumDegree e) := by
  rw [OrientedPDCode.enhancedQuantumDegree_def, maxQDeg, Khovanov.labelingQuantumDegree_def]
  -- The difference is the sum over the circles of `1 - (±1)`, and each term is `0` or `2`.
  have h : D.stateQuantumShift e.fst + (Fintype.card (D.toPDCode.ResolvedCircle e.fst) : ℤ) -
      (D.stateQuantumShift e.fst +
        ∑ C : D.toPDCode.ResolvedCircle e.fst, (bif e.snd C then (-1 : ℤ) else 1)) =
      ∑ C : D.toPDCode.ResolvedCircle e.fst, ((1 : ℤ) - (bif e.snd C then (-1 : ℤ) else 1)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [h]
  refine Finset.dvd_sum fun C _ => ?_
  cases e.snd C <;> decide

/-- **Planar monotonicity of `maxQDeg`**: on a planar diagram, `maxQDeg` does not decrease when
more crossings are given their `1`-smoothing. Changing one crossing from its `0`-smoothing to its
`1`-smoothing raises the quantum shift by `1` and changes the number of circles by `±1`. -/
theorem maxQDeg_mono_cubeState (hD : D.toPDCode.IsPlanar) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    maxQDeg D (PDCode.cubeState S) ≤ maxQDeg D (PDCode.cubeState T) := by
  classical
  -- One step: the `1`-smoothing of one more crossing `c` is a saddle.
  have hstep : ∀ (R : Finset (Fin n)) (c : Fin n), c ∉ R →
      maxQDeg D (PDCode.cubeState R) ≤ maxQDeg D (PDCode.cubeState (insert c R)) := by
    intro R c hc
    have hst : ∀ k, k ≠ c → PDCode.cubeState R k = PDCode.cubeState (insert c R) k :=
      fun k hk => PDCode.cubeState_eq_of_covBy (Finset.covBy_insert hc) hc
        (Finset.mem_insert_self c R) k hk
    have hcne : PDCode.cubeState R c ≠ PDCode.cubeState (insert c R) c :=
      PDCode.cubeState_ne_of_notMem_of_mem hc (Finset.mem_insert_self c R)
    have hsad := hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hcne
    have hcard := D.toPDCode.card_resolvedCircle_of_saddle hst hcne hsad
    dsimp only [maxQDeg]
    rw [OrientedPDCode.stateQuantumShift_cubeState, OrientedPDCode.stateQuantumShift_cubeState,
      Finset.card_insert_of_notMem hc]
    rcases hcard with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
  -- Induction on the set `R` of crossings added to `S`.
  have hdiff : ∀ (R : Finset (Fin n)), Disjoint S R →
      maxQDeg D (PDCode.cubeState S) ≤ maxQDeg D (PDCode.cubeState (S ∪ R)) := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; simp
    | insert c R hc ih =>
      intro hdisj
      have hdisjR : Disjoint S R := hdisj.mono_right (Finset.subset_insert c R)
      have hcS : c ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self c R)
      rw [union_insert_eq_insert_union]
      exact (ih hdisjR).trans (hstep (S ∪ R) c (by simp [hcS, hc]))
  have h := hdiff (T \ S) Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hST] at h
where
  union_insert_eq_insert_union (A : Finset (Fin n)) (c : Fin n) (B : Finset (Fin n)) :
      A ∪ insert c B = insert c (A ∪ B) := by
    ext x; simp

/-- Along an edge `s₁ → s₂` of the cube that merges two circles at the crossing `c`, the matrix
entry of the Khovanov differential between the generators with every circle labelled `v_+` is the
sign `(-1)^m` of the edge, where `m` is the number of `1`-smoothed crossings of `s₁` before
`c`. -/
theorem khovanovMatrix_const_false_merge (hD : D.toPDCode.IsPlanar) (K : Type) [CommRing K]
    {s₁ s₂ : Fin n → Bool} {c : Fin n}
    (hc0 : s₁ c = true) (hc1 : s₂ c = false) (hst : ∀ k, k ≠ c → s₁ k = s₂ k)
    (hmerge : #(D.toPDCode.circlesAt s₁ c) = 2) :
    khovanovMatrix D hD K ⟨s₂, fun _ => false⟩ ⟨s₁, fun _ => false⟩ =
      ((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c} : K) := by
  classical
  rw [khovanovMatrix_apply_edge D hD K _ _ hc0 hc1 hst,
    PDCode.resolutionEdgeMap_eq_resolutionMergeMap _ _ _ _ _ hmerge]
  -- Normalize the `s₁ c ≠ s₂ c` proof argument inside `resolutionMergeMap` by proof irrelevance.
  change ((-1 : ℤ) ^ #{b : Fin n | s₁ b = false ∧ b < c}) •
      (Khovanov.circleBasis K (D.toPDCode.ResolvedCircle s₂)).repr
        (D.toPDCode.resolutionMergeMap hst (by rw [hc0, hc1]; decide) hmerge K
          (Khovanov.circleBasis K _ (fun _ => false))) (fun _ => false) = _
  rw [PDCode.resolutionMergeMap_circleBasis]
  simp only [Bool.false_eq_true, and_self, ↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply,
    and_false, exists_false, decide_false, zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

end PlanarMonotonicity

/-! ### Circle certificates -/

section CircleCert

/-- Walk from the half-edge `x`, alternately applying the smoothing pairing `sp` and the arc
pairing `ep`, and test whether `y` is reached within `fuel` pairs of steps. -/
@[expose] def walkEdge {N : ℕ} (ep sp : Fin N → Fin N) : ℕ → Fin N → Fin N → Bool
  | 0, x, y => x == y
  | fuel + 1, x, y =>
      x == y || (sp x == y) || walkEdge ep sp fuel (ep (sp x)) y

/-- Soundness of `walkEdge`: if the walk along the arc pairing and the smoothing pairing of
`(D, s)` reaches `y` from `x`, then `x` and `y` lie on the same circle of the resolution `s`. -/
theorem walkEdge_sound {n : ℕ} (D : PDCode n) (s : Fin n → Bool)
    {ep sp : Fin (4 * n) → Fin (4 * n)}
    (hep : ∀ x, D.edgePair.val x = ep x)
    (hsp : ∀ x, D.smoothingTurn (D.smoothingChoice s) x = sp x) :
    ∀ (fuel : ℕ) (x y : Fin (4 * n)),
      walkEdge ep sp fuel x y = true →
      (⟦x⟧ : D.CrossingCircle s) = ⟦y⟧
  | 0, x, y, h => by
      dsimp only [walkEdge] at h
      rw [beq_iff_eq.mp h]
  | fuel + 1, x, y, h => by
      dsimp only [walkEdge] at h
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (rfl | h1) | h2
      · rfl
      · subst h1
        apply Quotient.sound
        exact Relation.EqvGen.rel _ _ (Or.inr (hsp x).symm)
      · have hstep1 : (⟦x⟧ : D.CrossingCircle s) = ⟦sp x⟧ :=
          Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (hsp x).symm))
        have hstep2 : (⟦sp x⟧ : D.CrossingCircle s) = ⟦ep (sp x)⟧ :=
          Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl (hep (sp x)).symm))
        exact hstep1.trans (hstep2.trans (walkEdge_sound D s hep hsp fuel (ep (sp x)) y h2))

/-- A circle certificate for the resolution `s` of the diagram `D`: a partition of the `4 * n`
half-edges into `k` classes, given by a labelling `cid` with a representative `rep` of each class,
together with decidable checks that the classes are exactly the circles through crossings. -/
structure CircleCert {n : ℕ} (D : PDCode n) (s : Fin n → Bool) (k : ℕ) where
  /-- A table of the arc pairing `D.edgePair`. -/
  ep : Fin (4 * n) → Fin (4 * n)
  /-- A table of the smoothing pairing `D.smoothingTurn (D.smoothingChoice s)`. -/
  sp : Fin (4 * n) → Fin (4 * n)
  /-- The table `ep` is the arc pairing. -/
  hep : ∀ x, D.edgePair.val x = ep x
  /-- The table `sp` is the smoothing pairing. -/
  hsp : ∀ x, D.smoothingTurn (D.smoothingChoice s) x = sp x
  /-- The circle on which each half-edge lies. -/
  cid : Fin (4 * n) → Fin k
  /-- A half-edge on each circle. -/
  rep : Fin k → Fin (4 * n)
  /-- The labelling is constant along the arc pairing. -/
  hcid_ep : ∀ x, cid (ep x) = cid x
  /-- The labelling is constant along the smoothing pairing. -/
  hcid_sp : ∀ x, cid (sp x) = cid x
  /-- The representative of the circle `i` lies on the circle `i`. -/
  hcid_rep : ∀ i, cid (rep i) = i
  /-- Every half-edge is joined to the representative of its circle by a walk. -/
  hwalk : ∀ x, walkEdge ep sp (2 * n) x (rep (cid x)) = true

/-- A circle certificate numbers the circles through crossings of the resolution `s`: it gives a
bijection `D.CrossingCircle s ≃ Fin k`. -/
@[expose] def CircleCert.equiv {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) : D.CrossingCircle s ≃ Fin k where
  toFun := Quotient.lift cert.cid fun x y h => by
    induction h with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · rw [cert.hep, cert.hcid_ep]
      · rw [cert.hsp, cert.hcid_sp]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  invFun i := ⟦cert.rep i⟧
  left_inv := Quotient.ind fun x =>
    (walkEdge_sound D s cert.hep cert.hsp (2 * n) x (cert.rep (cert.cid x)) (cert.hwalk x)).symm
  right_inv i := cert.hcid_rep i

/-- The number of the circle through the half-edge `x` is `cert.cid x`. -/
theorem CircleCert.equiv_mk {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) (x : Fin (4 * n)) :
    cert.equiv ⟦x⟧ = cert.cid x := rfl

/-- A certificate with `k` classes certifies that there are `k` circles through crossings. -/
theorem CircleCert.card_crossingCircle {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) :
    Fintype.card (D.CrossingCircle s) = k := by
  rw [Fintype.card_congr cert.equiv, Fintype.card_fin]

/-- The number of circles of the resolution `s`: the `k` circles through crossings and the
components of the diagram without crossings. -/
theorem CircleCert.card_resolvedCircle {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) :
    Fintype.card (D.ResolvedCircle s) = k + D.crossinglessComponentCount := by
  dsimp only [PDCode.ResolvedCircle]
  rw [Fintype.card_sum, cert.card_crossingCircle, Fintype.card_fin]

/-- The circle numbered `i` is essential exactly when it contains an odd number of the half-edges
crossed by the ray of the annular cut. -/
theorem CircleCert.circleEssential_symm {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) (cut : AnnularCut D) (i : Fin k) :
    cut.circleEssential s (.inl (cert.equiv.symm i)) =
      ∑ x : Fin (4 * n), if cert.cid x = i ∧ x ∈ cut.rayHalfEdges then (1 : ZMod 2) else 0 := by
  dsimp only [AnnularCut.circleEssential]
  rw [← Finset.sum_subset (Finset.subset_univ cut.rayHalfEdges)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hiff : ((⟦x⟧ : D.CrossingCircle s) = cert.equiv.symm i) ↔ cert.cid x = i := by
      rw [← cert.equiv.apply_eq_iff_eq, Equiv.apply_symm_apply, cert.equiv_mk]
    by_cases h1 : cert.cid x = i
    · simp [hiff.mpr h1, h1, hx]
    · simp [mt hiff.mp h1, h1]
  · intro x _ hx
    simp [hx]

/-- The annular degree of the generator over `s` with every circle labelled `v_+` is the number
of essential circles, here computed from a circle certificate (for a diagram all of whose
components have crossings). -/
theorem CircleCert.labelingAnnularDegree_const_false {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) (cut : AnnularCut D) (h0 : D.crossinglessComponentCount = 0) :
    cut.labelingAnnularDegree s (fun _ => false) =
      ∑ i : Fin k,
        if (∑ x : Fin (4 * n),
            if cert.cid x = i ∧ x ∈ cut.rayHalfEdges then (1 : ZMod 2) else 0) = 1
        then (1 : ℤ) else 0 := by
  dsimp only [AnnularCut.labelingAnnularDegree]
  rw [Fintype.sum_sum_type]
  have hfin0 : (∑ j : Fin D.crossinglessComponentCount,
      AnnularCut.circleWeightVal (cut.circleEssential s (.inr j)) false) = 0 := by
    rw [Finset.sum_eq_zero]
    intro j _
    exact (Nat.not_lt_zero j.val (h0 ▸ j.isLt)).elim
  rw [hfin0, add_zero, ← Equiv.sum_comp cert.equiv.symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cert.circleEssential_symm cut i]
  rfl

/-- The crossing `c` meets two distinct circles of the resolution `s` as soon as the certificate
puts the half-edges in slots `0` and `2` of `c` on different circles. -/
theorem CircleCert.card_circlesAt_eq_two {n k : ℕ} {D : PDCode n} {s : Fin n → Bool}
    (cert : CircleCert D s k) {c : Fin n}
    (hne : cert.cid (D.crossing c 0) ≠ cert.cid (D.crossing c 2)) :
    #(D.circlesAt s c) = 2 := by
  rw [D.circlesAt_eq_pair s c, Finset.card_pair]
  intro heq
  apply hne
  have := congrArg cert.equiv heq
  simpa [CircleCert.equiv_mk] using this

end CircleCert

/-! ### Computable tables for braid closures -/

section BraidCert

open BraidGroup

private theorem fin_eq_strand_iff {n : ℕ} (p : Fin n) (i : Fin (n - 1)) :
    p = BraidGroup.strand i ↔ p.val = i.val := by
  rw [Fin.ext_iff, BraidGroup.val_strand]

private theorem fin_eq_strandSucc_iff {n : ℕ} (p : Fin n) (i : Fin (n - 1)) :
    p = BraidGroup.strandSucc i ↔ p.val = i.val + 1 := by
  rw [Fin.ext_iff, BraidGroup.val_strandSucc]

private theorem strand_eq_mk {n : ℕ} (i : Fin (n - 1)) :
    BraidGroup.strand i = (⟨i.val, by have := i.isLt; omega⟩ : Fin n) :=
  Fin.ext (BraidGroup.val_strand i)

private theorem strandSucc_eq_mk {n : ℕ} (i : Fin (n - 1)) :
    BraidGroup.strandSucc i = (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin n) :=
  Fin.ext (BraidGroup.val_strandSucc i)

/-- The crossings of `w` that involve the strand position `p`, in order along the braid: a
computable form of `w.crossingsAt p`. -/
@[expose] def braidCrossingsAt {n : ℕ} (w : BraidWord n) (p : Fin n) : List (Fin w.length) :=
  (List.finRange w.length).filter fun j =>
    decide (p.val = w[j.val].fst.val ∨ p.val = w[j.val].fst.val + 1)

/-- `braidCrossingsAt w p` is the list `w.crossingsAt p`. -/
theorem braidCrossingsAt_eq {n : ℕ} (w : BraidWord n) (p : Fin n) :
    w.crossingsAt p = braidCrossingsAt w p := by
  rw [BraidWord.crossingsAt_def]
  dsimp only [braidCrossingsAt]
  congr 1
  funext j
  simp [fin_eq_strand_iff, fin_eq_strandSucc_iff]

/-- The cyclic successor of `a` in a list `L` without duplicates. Elements outside `L` are
fixed. -/
@[expose] def listNext {α : Type*} [DecidableEq α] (L : List α) (a : α) : α :=
  match L.idxOf? a with
  | none => a
  | some k =>
    if h : 0 < L.length then L[(k + 1) % L.length]'(Nat.mod_lt _ h) else a

/-- The cyclic predecessor of `a` in a list `L` without duplicates. Elements outside `L` are
fixed. -/
@[expose] def listPrev {α : Type*} [DecidableEq α] (L : List α) (a : α) : α :=
  match L.idxOf? a with
  | none => a
  | some k =>
    if h : 0 < L.length then L[(k + L.length - 1) % L.length]'(Nat.mod_lt _ h) else a

/-- In a list without duplicates, the entry at position `k` is first found at position `k`. -/
private theorem idxOf?_getElem {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup) (k : ℕ)
    (hk : k < L.length) : L.idxOf? L[k] = some k :=
  List.idxOf?_eq_some_iff.mpr ⟨hk, rfl, fun j hj heq => by
    have := hnd.getElem_inj_iff.mp heq
    omega⟩

private theorem idxOf?_eq_some_idxOf {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) : L.idxOf? a = some (L.idxOf a) := by
  have hlt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
  have h := idxOf?_getElem hnd (L.idxOf a) hlt
  rwa [List.getElem_idxOf hlt] at h

/-- `listNext L` is the cyclic permutation `L.formPerm`. -/
private theorem listNext_eq_formPerm {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (a : α) : L.formPerm a = listNext L a := by
  dsimp only [listNext]
  by_cases ha : a ∈ L
  · have hlt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
    have hpos : 0 < L.length := by omega
    rw [idxOf?_eq_some_idxOf hnd ha]; dsimp only; rw [dite_eq_left hpos]
    conv_lhs => rw [← List.getElem_idxOf hlt]
    exact List.formPerm_apply_getElem L hnd (L.idxOf a) hlt
  · rw [List.idxOf?_eq_none_iff.mpr ha, List.formPerm_apply_of_notMem ha]

/-- `listPrev L` is the inverse of the cyclic permutation `L.formPerm`. -/
private theorem listPrev_eq_formPerm_symm {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (a : α) : L.formPerm.symm a = listPrev L a := by
  -- It suffices to check that `listNext L (listPrev L a) = a`.
  apply L.formPerm.injective
  rw [Equiv.apply_symm_apply, listNext_eq_formPerm hnd]
  dsimp only [listPrev, listNext]
  by_cases ha : a ∈ L
  · have hlt : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
    have hpos : 0 < L.length := by omega
    rw [idxOf?_eq_some_idxOf hnd ha]; dsimp only; rw [dite_eq_left hpos]
    -- The predecessor sits at position `k'`, and the successor of position `k'` is `idxOf a`.
    let k' := (L.idxOf a + L.length - 1) % L.length
    have hk'lt : k' < L.length := Nat.mod_lt _ hpos
    rw [idxOf?_getElem hnd k' hk'lt]; dsimp only; rw [dite_eq_left hpos]
    have hmod : (k' + 1) % L.length = L.idxOf a := by
      dsimp only [k']
      rw [Nat.mod_add_mod]
      have h1 : L.idxOf a + L.length - 1 + 1 = L.idxOf a + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    simp_rw [hmod]
    exact (List.getElem_idxOf hlt).symm
  · rw [List.idxOf?_eq_none_iff.mpr ha, List.idxOf?_eq_none_iff.mpr ha]

/-- The slot of the crossing `j` through which the strand at position `p` enters it. -/
@[expose] def braidInSlot {n : ℕ} (w : BraidWord n) (j : Fin w.length) (p : Fin n) : Fin 4 :=
  if p.val = w[j.val].fst.val then 3 else 0

/-- The slot of the crossing `j` through which the strand at position `p` leaves it. -/
@[expose] def braidOutSlot {n : ℕ} (w : BraidWord n) (j : Fin w.length) (p : Fin n) : Fin 4 :=
  if p.val = w[j.val].fst.val then 2 else 1

/-- The arc pairing of the closure of `w`, as a computable table. The half-edge `x = 4 j + t` is
slot `t` of the crossing `j`. It is joined to a half-edge of the next crossing (for an outgoing
slot) or of the previous crossing (for an incoming slot) on the same strand position, in the
cyclic order of the closed braid. -/
@[expose] def braidEP {n : ℕ} (w : BraidWord n) (x : Fin (4 * w.length)) : Fin (4 * w.length) :=
  let j : Fin w.length := ⟨x.val / 4, by omega⟩
  let slot : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  match slot.val with
  | 0 =>
      let p : Fin n := ⟨w[j.val].fst.val + 1, by have := w[j.val].fst.isLt; omega⟩
      let j' := listPrev (braidCrossingsAt w p) j
      ⟨4 * j'.val + (braidOutSlot w j' p).val, by omega⟩
  | 1 =>
      let p : Fin n := ⟨w[j.val].fst.val + 1, by have := w[j.val].fst.isLt; omega⟩
      let j' := listNext (braidCrossingsAt w p) j
      ⟨4 * j'.val + (braidInSlot w j' p).val, by omega⟩
  | 2 =>
      let p : Fin n := ⟨w[j.val].fst.val, by have := w[j.val].fst.isLt; omega⟩
      let j' := listNext (braidCrossingsAt w p) j
      ⟨4 * j'.val + (braidInSlot w j' p).val, by omega⟩
  | _ =>
      let p : Fin n := ⟨w[j.val].fst.val, by have := w[j.val].fst.isLt; omega⟩
      let j' := listPrev (braidCrossingsAt w p) j
      ⟨4 * j'.val + (braidOutSlot w j' p).val, by omega⟩

/-- The smoothing pairing of the resolution `s` of the closure of `w`, as a computable table: it
pairs the four slots of each crossing in the way prescribed by the smoothing `s` and the sign of
the crossing. -/
@[expose] def braidSP {n : ℕ} (w : BraidWord n) (s : Fin w.length → Bool)
    (x : Fin (4 * w.length)) : Fin (4 * w.length) :=
  let j : Fin w.length := ⟨x.val / 4, by omega⟩
  let slot : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  let b : Bool := if s j then decide (w[j.val].snd = 1) else !decide (w[j.val].snd = 1)
  let slot' : Fin 4 :=
    if b then
      match slot.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
    else
      match slot.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
  ⟨4 * j.val + slot'.val, by omega⟩

private theorem crossingSlotEquiv_val {m : ℕ} (j : Fin m) (slot : Fin 4) :
    (PDCode.crossingSlotEquiv m (j, slot)).val = 4 * j.val + slot.val := by
  have h := PDCode.crossingSlotEquiv_apply_val j slot
  omega

private theorem crossingSlotEquiv_of_div_mod {m : ℕ} (x : Fin (4 * m)) :
    PDCode.crossingSlotEquiv m (⟨x.val / 4, by omega⟩, ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩) =
      x := by
  apply Fin.ext
  rw [crossingSlotEquiv_val]
  dsimp only
  omega

private theorem incomingSlot_eq_braidInSlot {n : ℕ} (w : BraidWord n) {j : Fin w.length}
    {p : Fin n} (hj : j ∈ w.crossingsAt p) : w.incomingSlot j p = braidInSlot w j p := by
  rcases w.mem_crossingsAt.mp hj with rfl | rfl
  · simp [braidInSlot]
  · simp [braidInSlot]

private theorem outgoingSlot_eq_braidOutSlot {n : ℕ} (w : BraidWord n) {j : Fin w.length}
    {p : Fin n} (hj : j ∈ w.crossingsAt p) : w.outgoingSlot j p = braidOutSlot w j p := by
  rcases w.mem_crossingsAt.mp hj with rfl | rfl
  · simp [braidOutSlot]
  · simp [braidOutSlot]

/-- `braidEP w` agrees with `w.closure.edgePair.val` on every half-edge. -/
theorem braidEP_eq {n : ℕ} (w : BraidWord n) (x : Fin (4 * w.length)) :
    w.closure.edgePair.val x = braidEP w x := by
  let j : Fin w.length := ⟨x.val / 4, by omega⟩
  let slot : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  have hx : x = PDCode.crossingSlotEquiv w.length (j, slot) :=
    (crossingSlotEquiv_of_div_mod x).symm
  have hslot_lt : slot.val < 4 := slot.isLt
  have hnext : ∀ p, w.nextCrossing p j = listNext (braidCrossingsAt w p) j := fun p => by
    rw [BraidWord.nextCrossing_def, listNext_eq_formPerm (w.sortedLT_crossingsAt p).nodup,
      braidCrossingsAt_eq]
  have hprev : ∀ p, (w.nextCrossing p).symm j = listPrev (braidCrossingsAt w p) j := fun p => by
    rw [BraidWord.nextCrossing_def, listPrev_eq_formPerm_symm (w.sortedLT_crossingsAt p).nodup,
      braidCrossingsAt_eq]
  match hval : x.val % 4 with
  | 0 =>
    have hs0 : slot = 0 := Fin.ext hval
    have hmem : (w.nextCrossing (BraidGroup.strandSucc w[j.val].fst)).symm j ∈
        w.crossingsAt (BraidGroup.strandSucc w[j.val].fst) :=
      w.nextCrossing_symm_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strandSucc j)
    conv_lhs => rw [hx, hs0, w.edgePair_closure_crossingSlotEquiv_zero j,
      outgoingSlot_eq_braidOutSlot w hmem]
    apply Fin.ext; rw [crossingSlotEquiv_val]
    dsimp only [braidEP]; rw [hval, hprev, strandSucc_eq_mk]; rfl
  | 1 =>
    have hs1 : slot = 1 := Fin.ext hval
    have hmem : w.nextCrossing (BraidGroup.strandSucc w[j.val].fst) j ∈
        w.crossingsAt (BraidGroup.strandSucc w[j.val].fst) :=
      w.nextCrossing_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strandSucc j)
    conv_lhs => rw [hx, hs1, w.edgePair_closure_crossingSlotEquiv_one j,
      incomingSlot_eq_braidInSlot w hmem]
    apply Fin.ext; rw [crossingSlotEquiv_val]
    dsimp only [braidEP]; rw [hval, hnext, strandSucc_eq_mk]; rfl
  | 2 =>
    have hs2 : slot = 2 := Fin.ext hval
    have hmem : w.nextCrossing (BraidGroup.strand w[j.val].fst) j ∈
        w.crossingsAt (BraidGroup.strand w[j.val].fst) :=
      w.nextCrossing_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strand j)
    conv_lhs => rw [hx, hs2, w.edgePair_closure_crossingSlotEquiv_two j,
      incomingSlot_eq_braidInSlot w hmem]
    apply Fin.ext; rw [crossingSlotEquiv_val]
    dsimp only [braidEP]; rw [hval, hnext, strand_eq_mk]; rfl
  | 3 =>
    have hs3 : slot = 3 := Fin.ext hval
    have hmem : (w.nextCrossing (BraidGroup.strand w[j.val].fst)).symm j ∈
        w.crossingsAt (BraidGroup.strand w[j.val].fst) :=
      w.nextCrossing_symm_mem_crossingsAt_iff.mpr (w.mem_crossingsAt_strand j)
    conv_lhs => rw [hx, hs3, w.edgePair_closure_crossingSlotEquiv_three j,
      outgoingSlot_eq_braidOutSlot w hmem]
    apply Fin.ext; rw [crossingSlotEquiv_val]
    dsimp only [braidEP]; rw [hval, hprev, strand_eq_mk]; rfl
  | k + 4 => omega

/-- `braidSP w s` agrees with `w.closure.smoothingTurn (w.closure.smoothingChoice s)` on every
half-edge. -/
theorem braidSP_eq {n : ℕ} (w : BraidWord n) (s : Fin w.length → Bool)
    (x : Fin (4 * w.length)) :
    w.closure.toPDCode.smoothingTurn (w.closure.toPDCode.smoothingChoice s) x = braidSP w s x := by
  let j : Fin w.length := ⟨x.val / 4, by omega⟩
  let slot : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  have hx : x = w.closure.toPDCode.halfEdge (PDCode.crossingSlotEquiv w.length (j, slot)) := by
    rw [w.halfEdge_closure]; exact (crossingSlotEquiv_of_div_mod x).symm
  conv_lhs => rw [hx]
  rw [PDCode.smoothingTurn_crossing, w.crossing_closure]
  apply Fin.ext
  rw [crossingSlotEquiv_val]
  have hch : w.closure.toPDCode.smoothingChoice s j =
      if s j then decide (w[j.val].snd = 1) else !decide (w[j.val].snd = 1) := by
    cases hs : s j
    · rw [PDCode.smoothingChoice_of_false _ hs, w.overPair_closure]; simp
    · rw [PDCode.smoothingChoice_of_true _ hs, w.overPair_closure]; simp
  rw [hch]
  have hslot : ∀ (b : Bool) (t : Fin 4),
      (PDCode.slotSmoothing b t).val =
        (if b then
          (match t.val with | 0 => (1 : Fin 4) | 1 => 0 | 2 => 3 | _ => 2)
        else
          (match t.val with | 0 => (3 : Fin 4) | 1 => 2 | 2 => 1 | _ => 0)).val := by
    intro b t
    cases b
    · rw [PDCode.slotSmoothing_false]; fin_cases t <;> decide
    · rw [PDCode.slotSmoothing_true]; fin_cases t <;> decide
  dsimp only [braidSP]
  congr 1
  exact hslot _ slot

/-- A circle certificate for a resolution `s` of the closure of `w`, from a labelling `cid` and
representatives `rep`. Only the four decidable checks on `cid` and `rep` remain, stated in terms
of the computable tables `braidEP w` and `braidSP w s`. -/
def braidCircleCert {n k : ℕ} (w : BraidWord n) (s : Fin w.length → Bool)
    (cid : Fin (4 * w.length) → Fin k) (rep : Fin k → Fin (4 * w.length))
    (hcid_ep : ∀ x, cid (braidEP w x) = cid x)
    (hcid_sp : ∀ x, cid (braidSP w s x) = cid x)
    (hcid_rep : ∀ i, cid (rep i) = i)
    (hwalk : ∀ x, walkEdge (braidEP w) (braidSP w s) (2 * w.length) x (rep (cid x)) = true) :
    CircleCert w.closure.toPDCode s k where
  ep := braidEP w
  sp := braidSP w s
  hep := braidEP_eq w
  hsp := braidSP_eq w s
  cid := cid
  rep := rep
  hcid_ep := hcid_ep
  hcid_sp := hcid_sp
  hcid_rep := hcid_rep
  hwalk := hwalk

/-- A computable test for whether the half-edge `x` is one of the closing half-edges crossed by
the ray of `braidAnnularCut w`: the outgoing half-edge of the last crossing on some strand
position. -/
@[expose] def braidIsRay {n : ℕ} (w : BraidWord n) (x : Fin (4 * w.length)) : Bool :=
  let j : Fin w.length := ⟨x.val / 4, by omega⟩
  let slot : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩
  (List.finRange n).any fun p =>
    match (braidCrossingsAt w p).getLast? with
    | none => false
    | some jlast => decide (j = jlast ∧ slot = braidOutSlot w jlast p)

/-- The closing half-edge of the strand position `p`, in terms of the computable tables. -/
private theorem closingHalfEdge_val {n : ℕ} (w : BraidWord n) (p : Fin n)
    (h : w.crossingsAt p ≠ []) (h' : braidCrossingsAt w p ≠ []) :
    (w.closingHalfEdge p h).val = 4 * ((braidCrossingsAt w p).getLast h').val +
      (braidOutSlot w ((braidCrossingsAt w p).getLast h') p).val := by
  have hlast : (braidCrossingsAt w p).getLast h' = (w.crossingsAt p).getLast h := by
    simp only [braidCrossingsAt_eq]
  rw [BraidWord.closingHalfEdge_def, w.crossing_closure, crossingSlotEquiv_val,
    outgoingSlot_eq_braidOutSlot w (List.getLast_mem h), hlast]

/-- `braidIsRay w` tests membership in the set of half-edges crossed by the ray of
`braidAnnularCut w`. -/
theorem mem_braidAnnularCut_rayHalfEdges_iff {n : ℕ} (w : BraidWord n)
    (x : Fin (4 * w.length)) :
    x ∈ (braidAnnularCut w).rayHalfEdges ↔ braidIsRay w x = true := by
  dsimp only [braidAnnularCut, braidIsRay]
  rw [Finset.mem_biUnion, List.any_eq_true]
  -- Both sides are unions over the strand positions `p`. Compare them for each `p`.
  refine exists_congr fun p => ?_
  rw [and_iff_right (Finset.mem_univ p), and_iff_right (List.mem_finRange p)]
  by_cases hne : w.crossingsAt p ≠ []
  · -- The strand position `p` meets a crossing: `x = 4 j + t` is its closing half-edge exactly
    -- when `j` is the last crossing on `p` and `t` is the outgoing slot.
    have hne' : braidCrossingsAt w p ≠ [] := by rwa [← braidCrossingsAt_eq]
    have hval := closingHalfEdge_val w p hne hne'
    have hlt := (braidOutSlot w ((braidCrossingsAt w p).getLast hne') p).isLt
    rw [dite_eq_left hne, Finset.mem_singleton, List.getLast?_eq_some_getLast hne']
    simp only [decide_eq_true_eq, Fin.ext_iff]
    omega
  · -- The strand position `p` meets no crossing, and contributes nothing to either side.
    have hnil : braidCrossingsAt w p = [] := by
      rw [← braidCrossingsAt_eq]; exact not_not.mp hne
    rw [dite_eq_right hne, hnil]
    simp

/-- The number of `i : Fin m` satisfying `p`, as a `List.countP` over `List.finRange m`. In this
form `decide` can evaluate it. -/
theorem card_fin_filter_eq_countP {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (List.finRange m).countP fun i => decide (p i) := by
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  have hto : (List.finRange m).toFinset = Finset.univ := by
    ext i; simp
  have hfil : Finset.univ.filter p = Finset.univ.filter fun i => decide (p i) = true := by
    ext i; simp
  rw [hfil, ← hto, ← List.toFinset_filter, List.toFinset_card_of_nodup (hnd.filter _),
    List.countP_eq_length_filter]

/-- In a resolution `s` of the closure of `w`, the crossing `c` meets two distinct circles as
soon as the certificate puts the half-edges `4 c` and `4 c + 2` on different circles. -/
theorem CircleCert.card_circlesAt_eq_two_braid {n k : ℕ} (w : BraidWord n)
    {s : Fin w.length → Bool} (cert : CircleCert w.closure.toPDCode s k) {c : Fin w.length}
    (hne : cert.cid ⟨4 * c.val, by omega⟩ ≠ cert.cid ⟨4 * c.val + 2, by omega⟩) :
    #(w.closure.toPDCode.circlesAt s c) = 2 := by
  apply cert.card_circlesAt_eq_two
  have h0 : w.closure.toPDCode.crossing c 0 = ⟨4 * c.val, by omega⟩ := by
    rw [w.crossing_closure]; apply Fin.ext; rw [crossingSlotEquiv_val]; simp
  have h2 : w.closure.toPDCode.crossing c 2 = ⟨4 * c.val + 2, by omega⟩ := by
    rw [w.crossing_closure]; apply Fin.ext; rw [crossingSlotEquiv_val]; simp
  rw [h0, h2]; exact hne

/-- The annular degree of the generator over `s` with every circle labelled `v_+`, for the closure
of `w` around the braid axis: the number of circles of the certificate that contain an odd number
of closing half-edges. It is stated with `List.countP` so that `decide` can evaluate it. -/
theorem CircleCert.labelingAnnularDegree_const_false_braid {n k : ℕ} (w : BraidWord n)
    {s : Fin w.length → Bool} (cert : CircleCert w.closure.toPDCode s k)
    (h0 : w.closure.crossinglessComponentCount = 0) :
    (braidAnnularCut w).labelingAnnularDegree s (fun _ => false) =
      (((List.finRange k).countP fun i =>
        decide (((List.finRange (4 * w.length)).countP fun x =>
          decide (cert.cid x = i ∧ braidIsRay w x = true)) % 2 = 1)) : ℤ) := by
  rw [cert.labelingAnnularDegree_const_false (braidAnnularCut w) h0]
  have hinner : ∀ i : Fin k,
      ((∑ x : Fin (4 * w.length),
          if cert.cid x = i ∧ x ∈ (braidAnnularCut w).rayHalfEdges then (1 : ZMod 2) else 0) = 1) ↔
      ((List.finRange (4 * w.length)).countP fun x =>
          decide (cert.cid x = i ∧ braidIsRay w x = true)) % 2 = 1 := by
    intro i
    have hsum1 : (∑ x : Fin (4 * w.length),
          if cert.cid x = i ∧ x ∈ (braidAnnularCut w).rayHalfEdges then (1 : ZMod 2) else 0) =
        (((Finset.univ.filter fun x : Fin (4 * w.length) =>
            decide (cert.cid x = i ∧ braidIsRay w x = true) = true).card : ℕ) : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [mem_braidAnnularCut_rayHalfEdges_iff]
    rw [hsum1, card_fin_filter_eq_countP]
    simp only [Bool.decide_eq_true]
    set cnt := (List.finRange (4 * w.length)).countP fun x =>
      decide (cert.cid x = i ∧ braidIsRay w x = true)
    have h2 : (cnt : ZMod 2) = ((cnt % 2 : ℕ) : ZMod 2) := by
      rw [← ZMod.natCast_mod]
    rw [h2]
    rcases Nat.mod_two_eq_zero_or_one cnt with h | h <;> rw [h] <;> decide
  have hsum2 : (∑ i : Fin k,
      if (∑ x : Fin (4 * w.length),
          if cert.cid x = i ∧ x ∈ (braidAnnularCut w).rayHalfEdges then (1 : ZMod 2) else 0) = 1
      then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun i : Fin k =>
        decide (((List.finRange (4 * w.length)).countP fun x =>
          decide (cert.cid x = i ∧ braidIsRay w x = true)) % 2 = 1) = true).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [decide_eq_true_eq, hinner i, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum2, card_fin_filter_eq_countP]
  simp only [Bool.decide_eq_true]

/-- The number of positive crossings of the closure of `w` is the number of positive letters of
`w`. -/
theorem positiveCrossingCount_closure_eq {n : ℕ} (w : BraidWord n) :
    w.closure.positiveCrossingCount =
      (List.finRange w.length).countP fun j => decide (w[j.val].snd = 1) := by
  rw [OrientedPDCode.positiveCrossingCount_def, card_fin_filter_eq_countP]
  congr 1; funext j
  simp only [w.crossingSign_closure, Units.ext_iff, Units.val_one]

/-- The number of negative crossings of the closure of `w` is the number of negative letters of
`w`. -/
theorem negativeCrossingCount_closure_eq {n : ℕ} (w : BraidWord n) :
    w.closure.negativeCrossingCount =
      (List.finRange w.length).countP fun j => decide (w[j.val].snd = -1) := by
  rw [OrientedPDCode.negativeCrossingCount_def, card_fin_filter_eq_countP]
  congr 1; funext j
  simp only [w.crossingSign_closure, Units.ext_iff, Units.val_neg, Units.val_one]

/-- The number of components of the closure of `w` without crossings is the number of strand
positions that no letter of `w` involves. -/
theorem crossinglessComponentCount_closure_eq {n : ℕ} (w : BraidWord n) :
    w.closure.crossinglessComponentCount =
      (List.finRange n).countP fun p => decide (braidCrossingsAt w p = []) := by
  rw [w.crossinglessComponentCount_closure, card_fin_filter_eq_countP]
  congr 1; funext p; simp [braidCrossingsAt_eq]

end BraidCert

end Papers.arxiv_1505_04484
